//! The LLVM backend: the module as textual LLVM IR, compiled to an
//! object file by `clang`. Typed entries push no activation (see
//! `gen::Target::lazy_act`): every function carries unwind information
//! and line numbers (the QIR line, as the DWARF line), and the runtime
//! walks the native stack for backtraces (`quarz_vm::native_bt`).

use std::collections::HashMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::{FileGroups, Platform};

use quarz_ir::*;
use quarz_vm::layout as L;

use crate::builder::{Builder, FloatCC, IdKind, IntCC, Ty};
use crate::gen::{self, Helpers};
use crate::unbox;

/// A declared function: its name and signature.
struct FnDecl {
    name: String,
    params: Vec<Ty>,
    rets: Vec<Ty>,
}

/// A signature for indirect calls.
struct SigDecl {
    params: Vec<Ty>,
    rets: Vec<Ty>,
}

/// Where a value comes from: an instruction result (`%vN`) or a
/// constant (written inline).
#[derive(Clone)]
struct Val {
    text: String,
    ty: Ty,
}

/// Where a conditional branch's weights go (see `Ll::branch_weights`).
const PROF_MARK: &str = "\u{1}prof:";

struct BlockData {
    /// The parameters: the values phis define.
    params: Vec<(u32, Ty)>,
    /// `(predecessor, arguments)` of each edge into the block.
    incoming: Vec<(u32, Vec<u32>)>,
    body: String,
    terminated: bool,
    /// Rarely run: a branch to it from a hot block gets branch weights.
    cold: bool,
}

/// The builder of one function, emitting text.
struct Ll<'a> {
    /// A pointer's bytes on the target (`platform_ptr_bytes`).
    ptr_bytes: u32,
    decls: &'a [FnDecl],
    sigs: &'a [SigDecl],
    nparams: u32,
    rets: Vec<Ty>,
    vals: Vec<Val>,
    blocks: Vec<BlockData>,
    cur: u32,
    /// Allocas, at the top of the entry block.
    prologue: String,
    nvars: u32,
    nslots: u32,
    ntmp: u32,
    /// The metadata node of this function's subprogram, and of each
    /// line's location: local ids (`meta_base` and up), written as
    /// `meta_ref`s and numbered in their partition by `relocate_meta`.
    meta_base: u32,
    lines: Vec<u32>,
    line: Option<u32>,
    /// Intrinsics used (declared by the module).
    intrinsics: Vec<&'static str>,
    /// The definitions of the function's data (`data_bytes`,
    /// `data_cell`), named by `data_ref`s.
    data: Vec<String>,
    /// The function these entries belong to, which makes the names of
    /// its data and descriptors distinct in the module.
    owner: FuncId,
    /// The data named so far by the function's entries (`data_ref`).
    ndata: u32,
    /// The function's descriptors (`data_words`), by their number after
    /// `desc_base`: defined outside the partition (`localize`).
    descs: Vec<Vec<u32>>,
    desc_base: u32,
}

/// Where a body's `define` linkage goes: `internal` in a program of one
/// partition, `hidden` when the tables are in a partition of their own
/// and name every body (#786).
const LINKAGE: &str = "\x03";

/// Where a typed or early entry's `define` linkage goes: `hidden` when a
/// function of another partition calls it, else `internal`, so that clang
/// may still delete an entry it inlined into all its callers (as `hidden`,
/// bezel's CLI kept 62 such entries, 69 KB of code at `-O2`).
const ENTRY_LINKAGE: &str = "\x04";

/// A reference to a function's metadata node by its local id, which the
/// function's partition numbers (`relocate_meta`). The markers are control
/// characters, which IR text has nowhere else: string constants escape
/// them (`\01`).
fn meta_ref(local: u32) -> String {
    format!("!\x01{local}\x02")
}

/// A marker of the IR text (#1182): `kind` and its operand between
/// `\x05` and `\x06`, which `localize` replaces in each partition by
/// what is local to it. The kinds:
/// - `F`, `T`, `E` and a function id: the name of its body, its typed
///   entry, its early entry;
/// - an `IdKind`'s letter and an id: the address of that number, a
///   constant of the partition's own (`@qz_i_<key>_<k>`);
/// - `W` and `owner.n`: the name of a descriptor (`data_words`);
/// - `D` and `owner.n`: the name of a datum (`data_bytes`, `data_cell`).
fn marker(kind: char, operand: &str) -> String {
    format!("\x05{kind}{operand}\x06")
}

/// `text` with each `meta_ref` numbered from `base`, each `LINKAGE`
/// replaced by `linkage` and each `ENTRY_LINKAGE` by `entry_linkage`.
fn relocate_meta(text: &str, base: u32, linkage: &str, entry_linkage: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find(['\x01', '\x03', '\x04']) {
        out.push_str(&rest[..at]);
        match rest.as_bytes()[at] {
            3 => {
                out.push_str(linkage);
                rest = &rest[at + 1..];
                continue;
            }
            4 => {
                out.push_str(entry_linkage);
                rest = &rest[at + 1..];
                continue;
            }
            _ => {}
        }
        let tail = &rest[at + 1..];
        let end = tail.find('\x02').expect("a metadata marker's end");
        let local: u32 = tail[..end].parse().expect("a metadata marker's id");
        let _ = write!(out, "{}", base + local);
        rest = &tail[end + 1..];
    }
    out.push_str(rest);
    out
}

fn ty_str(ty: Ty) -> &'static str {
    match ty {
        Ty::I8 => "i8",
        Ty::I32 => "i32",
        Ty::I64 => "i64",
        Ty::F64 => "double",
        Ty::Ptr => "ptr",
    }
}

/// A type's alignment, a pointer's being the target's (`ptr_bytes`: 4
/// on wasm32, #1680).
fn align_of(ty: Ty, ptr_bytes: u32) -> u32 {
    match ty {
        Ty::I8 => 1,
        Ty::I32 => 4,
        Ty::I64 | Ty::F64 => 8,
        Ty::Ptr => ptr_bytes,
    }
}

fn ret_type(rets: &[Ty]) -> String {
    match rets {
        [] => "void".to_string(),
        [r] => ty_str(*r).to_string(),
        rs => {
            let ts: Vec<&str> = rs.iter().map(|t| ty_str(*t)).collect();
            format!("{{ {} }}", ts.join(", "))
        }
    }
}

impl<'a> Ll<'a> {
    fn new(
        decls: &'a [FnDecl],
        sigs: &'a [SigDecl],
        params: &[Ty],
        rets: &[Ty],
        meta_base: u32,
        ptr_bytes: u32,
    ) -> Ll<'a> {
        let mut ll = Ll {
            ptr_bytes,
            decls,
            sigs,
            nparams: params.len() as u32,
            rets: rets.to_vec(),
            vals: Vec::new(),
            blocks: Vec::new(),
            cur: 0,
            prologue: String::new(),
            nvars: 0,
            nslots: 0,
            ntmp: 0,
            meta_base,
            lines: Vec::new(),
            line: None,
            intrinsics: Vec::new(),
            data: Vec::new(),
            owner: 0,
            ndata: 0,
            descs: Vec::new(),
            desc_base: 0,
        };
        for (i, p) in params.iter().enumerate() {
            ll.vals.push(Val {
                text: format!("%a{i}"),
                ty: *p,
            });
        }
        ll
    }

    fn t(&self, ty: Ty) -> &'static str {
        ty_str(ty)
    }

    /// A pointer (to a value of any type: opaque, #1580).
    fn pt(&self) -> &'static str {
        "ptr"
    }

    fn val(&self, v: u32) -> &Val {
        &self.vals[v as usize]
    }

    fn new_val(&mut self, text: String, ty: Ty) -> u32 {
        self.vals.push(Val { text, ty });
        (self.vals.len() - 1) as u32
    }

    /// Emit an instruction defining a new value.
    fn def(&mut self, ty: Ty, inst: String) -> u32 {
        let id = self.vals.len() as u32;
        let text = format!("%v{id}");
        self.vals.push(Val {
            text: text.clone(),
            ty,
        });
        let body = &mut self.blocks[self.cur as usize].body;
        let _ = writeln!(body, "  {text} = {inst}");
        id
    }

    /// Emit an instruction with no result.
    fn emit(&mut self, inst: &str) {
        let body = &mut self.blocks[self.cur as usize].body;
        let _ = writeln!(body, "  {inst}");
    }

    /// A temporary name for an intermediate (an `i1` or a cast).
    fn tmp(&mut self) -> String {
        self.ntmp += 1;
        format!("%t{}", self.ntmp)
    }

    fn emit_tmp(&mut self, inst: String) -> String {
        let name = self.tmp();
        let body = &mut self.blocks[self.cur as usize].body;
        let _ = writeln!(body, "  {name} = {inst}");
        name
    }

    /// `ty %text` of a value.
    fn tv(&self, v: u32) -> String {
        let val = self.val(v);
        format!("{} {}", self.t(val.ty), val.text)
    }

    /// The value as `ty`, cast if needed.
    fn coerce(&mut self, v: u32, ty: Ty) -> u32 {
        let from = self.val(v).ty;
        if from == ty {
            return v;
        }
        let tv = self.tv(v);
        let to = self.t(ty);
        let inst = match (from, ty) {
            (Ty::Ptr, Ty::I64) => format!("ptrtoint {tv} to {to}"),
            (Ty::I64, Ty::Ptr) => format!("inttoptr {tv} to {to}"),
            (Ty::Ptr, Ty::I32 | Ty::I8) => {
                let w = self.emit_tmp(format!("ptrtoint {tv} to i64"));
                format!("trunc i64 {w} to {to}")
            }
            (Ty::I32 | Ty::I8, Ty::Ptr) => {
                let w = self.emit_tmp(format!("zext {tv} to i64"));
                format!("inttoptr i64 {w} to {to}")
            }
            (Ty::I8, Ty::I32 | Ty::I64) | (Ty::I32, Ty::I64) => format!("zext {tv} to {to}"),
            (Ty::I64, Ty::I32 | Ty::I8) | (Ty::I32, Ty::I8) => format!("trunc {tv} to {to}"),
            (Ty::F64, Ty::I64) | (Ty::I64, Ty::F64) => format!("bitcast {tv} to {to}"),
            (Ty::F64, _) | (_, Ty::F64) => {
                let w = self.emit_tmp(format!("bitcast {tv} to i64"));
                let w = self.new_val(w, Ty::I64);
                return self.coerce(w, ty);
            }
            _ => unreachable!("coerce {from:?} to {ty:?}"),
        };
        self.def(ty, inst)
    }

    /// The address `p + off`.
    fn addr(&mut self, p: u32, off: i32) -> String {
        let p = self.coerce(p, Ty::Ptr);
        let mut text = self.val(p).text.clone();
        if off != 0 {
            let pt = self.t(Ty::Ptr);
            text = self.emit_tmp(format!("getelementptr i8, {pt} {text}, i64 {off}"));
        }
        text
    }

    /// An `i1` from an `I8` (0 or 1).
    fn i1(&mut self, c: u32) -> String {
        let c = self.coerce(c, Ty::I8);
        let text = self.val(c).text.clone();
        self.emit_tmp(format!("icmp ne i8 {text}, 0"))
    }

    /// An `I8` value from an `i1` temporary.
    fn widen_i1(&mut self, t: &str) -> u32 {
        self.def(Ty::I8, format!("zext i1 {t} to i8"))
    }

    fn binop(&mut self, op: &str, a: u32, b: u32) -> u32 {
        let ty = self.val(a).ty;
        let b = self.coerce(b, ty);
        let (at, bt) = (self.val(a).text.clone(), self.val(b).text.clone());
        self.def(ty, format!("{op} {} {at}, {bt}", self.t(ty)))
    }

    fn fbinop(&mut self, op: &str, a: u32, b: u32) -> u32 {
        let a = self.coerce(a, Ty::F64);
        let b = self.coerce(b, Ty::F64);
        let (at, bt) = (self.val(a).text.clone(), self.val(b).text.clone());
        self.def(Ty::F64, format!("{op} double {at}, {bt}"))
    }

    fn dbg(&mut self) -> String {
        match self.line {
            Some(line) => {
                let k = match self.lines.iter().position(|l| *l == line) {
                    Some(k) => k,
                    None => {
                        self.lines.push(line);
                        self.lines.len() - 1
                    }
                };
                format!(", !dbg {}", meta_ref(self.meta_base + 1 + k as u32))
            }
            None => String::new(),
        }
    }

    fn intrinsic(&mut self, decl: &'static str) {
        if !self.intrinsics.contains(&decl) {
            self.intrinsics.push(decl);
        }
    }

    fn overflow(&mut self, name: &str, a: u32, b: u32) -> (u32, u32) {
        let a = self.coerce(a, Ty::I64);
        let b = self.coerce(b, Ty::I64);
        let (at, bt) = (self.val(a).text.clone(), self.val(b).text.clone());
        let pair = self.emit_tmp(format!(
            "call {{ i64, i1 }} @llvm.{name}.with.overflow.i64(i64 {at}, i64 {bt})"
        ));
        let r = self.def(Ty::I64, format!("extractvalue {{ i64, i1 }} {pair}, 0"));
        let o = self.emit_tmp(format!("extractvalue {{ i64, i1 }} {pair}, 1"));
        let o = self.widen_i1(&o);
        (r, o)
    }

    /// `body` with each conditional branch's mark replaced by its weights:
    /// `!prof` when exactly one side is cold (the module's nodes !6 and !7).
    fn branch_weights(&self, body: &str) -> String {
        let mut out = String::with_capacity(body.len());
        let mut rest = body;
        while let Some(at) = rest.find(PROF_MARK) {
            out.push_str(&rest[..at]);
            let tail = &rest[at + PROF_MARK.len()..];
            let end = tail.find(';').unwrap_or(tail.len());
            let (t, e) = tail[..end].split_once(',').unwrap_or(("0", "0"));
            let cold = |b: &str| {
                b.parse::<usize>()
                    .ok()
                    .and_then(|b| self.blocks.get(b))
                    .is_some_and(|b| b.cold)
            };
            match (cold(t), cold(e)) {
                (true, false) => out.push_str(", !prof !6"),
                (false, true) => out.push_str(", !prof !7"),
                _ => {}
            }
            rest = &tail[(end + 1).min(tail.len())..];
        }
        out.push_str(rest);
        out
    }

    /// The text of the function: `define`, the allocas, the blocks with
    /// their phis, and the function's metadata nodes.
    fn finish(mut self, name: &str, attrs: &str, params: &[Ty]) -> (String, Vec<String>) {
        let mut out = String::new();
        let ps: Vec<String> = params
            .iter()
            .enumerate()
            .map(|(i, p)| format!("{} %a{i}", self.t(*p)))
            .collect();
        let _ = writeln!(
            out,
            "define {LINKAGE} {} @{name}({}) {attrs} !dbg {} {{",
            ret_type(&self.rets),
            ps.join(", "),
            meta_ref(self.meta_base)
        );
        let nblocks = self.blocks.len();
        for i in 0..nblocks {
            let _ = writeln!(out, "b{i}:");
            if i == 0 {
                out.push_str(&self.prologue);
            }
            // The phis.
            let params = self.blocks[i].params.clone();
            let incoming = self.blocks[i].incoming.clone();
            for (k, (v, ty)) in params.iter().enumerate() {
                let text = self.val(*v).text.clone();
                let t = self.t(*ty);
                if incoming.is_empty() {
                    let _ = writeln!(out, "  {text} = select i1 true, {t} undef, {t} undef");
                    continue;
                }
                let entries: Vec<String> = incoming
                    .iter()
                    .map(|(pred, args)| {
                        let arg = self.val(args[k]);
                        format!("[ {}, %b{pred} ]", arg.text)
                    })
                    .collect();
                let _ = writeln!(out, "  {text} = phi {t} {}", entries.join(", "));
            }
            let body = self.blocks[i].body.clone();
            out.push_str(&self.branch_weights(&body));
            if !self.blocks[i].terminated {
                out.push_str("  unreachable\n");
            }
        }
        out.push_str("}\n");
        for d in &self.data {
            out.push_str(d);
            out.push('\n');
        }
        let mut meta = vec![format!(
            "{} = distinct !DISubprogram(name: \"{name}\", scope: !3, file: !3, line: 1, type: !4, spFlags: DISPFlagDefinition, unit: !0)",
            meta_ref(self.meta_base)
        )];
        for (k, line) in self.lines.iter().enumerate() {
            meta.push(format!(
                "{} = !DILocation(line: {line}, scope: {})",
                meta_ref(self.meta_base + 1 + k as u32),
                meta_ref(self.meta_base)
            ));
        }
        let _ = std::mem::take(&mut self.intrinsics);
        (out, meta)
    }
}

impl Ll<'_> {
    /// A new datum of the function, defined by `def` given its name, as a
    /// pointer value.
    fn datum(&mut self, def: impl FnOnce(&str) -> String) -> u32 {
        // (Numbered in its partition by `localize`.)
        let name = format!(
            "@{}",
            marker('D', &format!("{}.{}", self.owner, self.ndata))
        );
        self.ndata += 1;
        self.data.push(def(&name));
        self.new_val(name, Ty::Ptr)
    }
}

impl Builder for Ll<'_> {
    fn data_words(&mut self, words: &[u32]) -> u32 {
        if words.is_empty() {
            return self.iconst(Ty::Ptr, 0);
        }
        // A descriptor: defined outside the partition, as it may hold
        // numbers of the world (`localize`).
        let n = self.desc_base + self.descs.len() as u32;
        self.descs.push(words.to_vec());
        let name = format!("@{}", marker('W', &format!("{}.{n}", self.owner)));
        self.new_val(name, Ty::Ptr)
    }

    fn world_id(&mut self, kind: IdKind, id: u32) -> u32 {
        if id == u32::MAX {
            return self.iconst(Ty::I32, -1);
        }
        let at = marker(kind.letter(), &id.to_string());
        let pt = "ptr";
        self.def(Ty::I32, format!("load i32, {pt} {at}, align 4"))
    }

    fn data_bytes(&mut self, bytes: &[u8]) -> u32 {
        if bytes.is_empty() {
            return self.iconst(Ty::Ptr, 0);
        }
        let mut text = String::with_capacity(bytes.len() * 3);
        for b in bytes {
            let _ = write!(text, "\\{b:02X}");
        }
        let ty = format!("[{} x i8]", bytes.len());
        self.datum(move |name| {
            format!("{name} = private unnamed_addr constant {ty} c\"{text}\", align 1")
        })
    }

    fn data_cell(&mut self) -> u32 {
        let ptr = self.t(Ty::Ptr);
        self.datum(move |name| format!("{name} = private global {ptr} null, align 8"))
    }

    type Value = u32;
    type Block = u32;
    type Var = u32;
    type Func = u32;
    type Sig = u32;

    fn entry_block(&mut self) -> (u32, Vec<u32>) {
        let b = self.create_block();
        // The parameters are the first values (variables may follow).
        let params: Vec<u32> = (0..self.nparams).collect();
        (b, params)
    }

    fn create_block(&mut self) -> u32 {
        self.blocks.push(BlockData {
            params: Vec::new(),
            incoming: Vec::new(),
            body: String::new(),
            terminated: false,
            cold: false,
        });
        (self.blocks.len() - 1) as u32
    }

    fn switch_to_block(&mut self, block: u32) {
        self.cur = block;
    }

    fn append_block_param(&mut self, block: u32, ty: Ty) -> u32 {
        let id = self.vals.len() as u32;
        self.vals.push(Val {
            text: format!("%v{id}"),
            ty,
        });
        self.blocks[block as usize].params.push((id, ty));
        id
    }

    fn block_params(&self, block: u32) -> Vec<u32> {
        self.blocks[block as usize]
            .params
            .iter()
            .map(|(v, _)| *v)
            .collect()
    }

    fn declare_var(&mut self, ty: Ty) -> u32 {
        let id = self.nvars;
        self.nvars += 1;
        let t = self.t(ty);
        let _ = writeln!(
            self.prologue,
            "  %var{id} = alloca {t}, align {}",
            align_of(ty, self.ptr_bytes)
        );
        // The type is kept in a value slot (the variable's address).
        self.vals.push(Val {
            text: format!("%var{id}"),
            ty,
        });
        (self.vals.len() - 1) as u32
    }

    fn def_var(&mut self, var: u32, v: u32) {
        let ty = self.val(var).ty;
        let v = self.coerce(v, ty);
        let (vt, name) = (self.tv(v), self.val(var).text.clone());
        let pt = self.pt();
        self.emit(&format!(
            "store {vt}, {pt} {name}, align {}",
            align_of(ty, self.ptr_bytes)
        ));
    }

    fn use_var(&mut self, var: u32) -> u32 {
        let ty = self.val(var).ty;
        let name = self.val(var).text.clone();
        let (t, pt) = (self.t(ty), self.pt());
        self.def(
            ty,
            format!(
                "load {t}, {pt} {name}, align {}",
                align_of(ty, self.ptr_bytes)
            ),
        )
    }

    fn stack_slot(&mut self, size: u32, align_log2: u8) -> u32 {
        let id = self.nslots;
        self.nslots += 1;
        let align = 1u32 << align_log2;
        let _ = writeln!(
            self.prologue,
            "  %slot{id} = alloca [{size} x i8], align {}",
            align.max(8)
        );
        self.new_val(format!("%slot{id}"), Ty::Ptr)
    }

    fn get_stack_pointer(&mut self) -> u32 {
        let pt = self.t(Ty::Ptr);
        self.intrinsic("stacksave");
        self.def(Ty::Ptr, format!("call {pt} @llvm.stacksave()"))
    }

    fn iconst(&mut self, ty: Ty, v: i64) -> u32 {
        match ty {
            Ty::Ptr => {
                if v == 0 {
                    self.new_val("null".to_string(), Ty::Ptr)
                } else {
                    let pt = self.t(Ty::Ptr);
                    self.def(Ty::Ptr, format!("inttoptr i64 {v} to {pt}"))
                }
            }
            Ty::I8 => self.new_val((v as i8).to_string(), ty),
            Ty::I32 => self.new_val((v as i32).to_string(), ty),
            _ => self.new_val(v.to_string(), ty),
        }
    }

    fn f64const(&mut self, v: f64) -> u32 {
        self.new_val(format!("0x{:016X}", v.to_bits()), Ty::F64)
    }

    fn iadd(&mut self, a: u32, b: u32) -> u32 {
        let (ta, tb) = (self.val(a).ty, self.val(b).ty);
        if ta == Ty::Ptr || tb == Ty::Ptr {
            let (p, i) = if ta == Ty::Ptr { (a, b) } else { (b, a) };
            let i = self.coerce(i, Ty::I64);
            let (pt, it) = (self.val(p).text.clone(), self.val(i).text.clone());
            let ptr = self.t(Ty::Ptr);
            return self.def(Ty::Ptr, format!("getelementptr i8, {ptr} {pt}, i64 {it}"));
        }
        self.binop("add", a, b)
    }

    fn isub(&mut self, a: u32, b: u32) -> u32 {
        if self.val(a).ty == Ty::Ptr {
            let b = self.coerce(b, Ty::I64);
            let bt = self.val(b).text.clone();
            let neg = self.def(Ty::I64, format!("sub i64 0, {bt}"));
            return self.iadd(a, neg);
        }
        self.binop("sub", a, b)
    }

    fn imul(&mut self, a: u32, b: u32) -> u32 {
        self.binop("mul", a, b)
    }

    fn smulhi(&mut self, a: u32, b: u32) -> u32 {
        let a = self.coerce(a, Ty::I64);
        let b = self.coerce(b, Ty::I64);
        let (at, bt) = (self.val(a).text.clone(), self.val(b).text.clone());
        let wa = self.emit_tmp(format!("sext i64 {at} to i128"));
        let wb = self.emit_tmp(format!("sext i64 {bt} to i128"));
        let m = self.emit_tmp(format!("mul i128 {wa}, {wb}"));
        let hi = self.emit_tmp(format!("lshr i128 {m}, 64"));
        self.def(Ty::I64, format!("trunc i128 {hi} to i64"))
    }

    fn sdiv(&mut self, a: u32, b: u32) -> u32 {
        self.binop("sdiv", a, b)
    }

    fn srem(&mut self, a: u32, b: u32) -> u32 {
        self.binop("srem", a, b)
    }

    fn band(&mut self, a: u32, b: u32) -> u32 {
        self.binop("and", a, b)
    }

    fn ishl(&mut self, a: u32, b: u32) -> u32 {
        self.binop("shl", a, b)
    }

    fn sshr(&mut self, a: u32, b: u32) -> u32 {
        self.binop("ashr", a, b)
    }

    fn bor(&mut self, a: u32, b: u32) -> u32 {
        self.binop("or", a, b)
    }

    fn bxor(&mut self, a: u32, b: u32) -> u32 {
        self.binop("xor", a, b)
    }

    fn bnot(&mut self, a: u32) -> u32 {
        let ty = self.val(a).ty;
        let at = self.val(a).text.clone();
        self.def(ty, format!("xor {} {at}, -1", self.t(ty)))
    }

    fn iadd_imm(&mut self, a: u32, imm: i64) -> u32 {
        let ty = self.val(a).ty;
        let i = self.iconst(if ty == Ty::Ptr { Ty::I64 } else { ty }, imm);
        self.iadd(a, i)
    }

    fn imul_imm(&mut self, a: u32, imm: i64) -> u32 {
        let ty = self.val(a).ty;
        let i = self.iconst(ty, imm);
        self.binop("mul", a, i)
    }

    fn ishl_imm(&mut self, a: u32, imm: i64) -> u32 {
        let ty = self.val(a).ty;
        let at = self.val(a).text.clone();
        self.def(ty, format!("shl {} {at}, {imm}", self.t(ty)))
    }

    fn sshr_imm(&mut self, a: u32, imm: i64) -> u32 {
        let ty = self.val(a).ty;
        let at = self.val(a).text.clone();
        self.def(ty, format!("ashr {} {at}, {imm}", self.t(ty)))
    }

    fn sadd_overflow(&mut self, a: u32, b: u32) -> (u32, u32) {
        self.intrinsic("sadd");
        self.overflow("sadd", a, b)
    }

    fn ssub_overflow(&mut self, a: u32, b: u32) -> (u32, u32) {
        self.intrinsic("ssub");
        self.overflow("ssub", a, b)
    }

    fn smul_overflow(&mut self, a: u32, b: u32) -> (u32, u32) {
        self.intrinsic("smul");
        self.overflow("smul", a, b)
    }

    fn icmp(&mut self, cc: IntCC, a: u32, b: u32) -> u32 {
        let (ta, tb) = (self.val(a).ty, self.val(b).ty);
        let (a, b) = if ta == tb {
            (a, b)
        } else if ta == Ty::Ptr {
            (self.coerce(a, Ty::I64), self.coerce(b, Ty::I64))
        } else {
            (a, self.coerce(b, ta))
        };
        let pred = match cc {
            IntCC::Equal => "eq",
            IntCC::NotEqual => "ne",
            IntCC::SignedLessThan => "slt",
            IntCC::SignedLessThanOrEqual => "sle",
            IntCC::SignedGreaterThan => "sgt",
            IntCC::SignedGreaterThanOrEqual => "sge",
            IntCC::UnsignedLessThan => "ult",
            IntCC::UnsignedGreaterThan => "ugt",
            IntCC::UnsignedGreaterThanOrEqual => "uge",
        };
        let (at, bt) = (self.tv(a), self.val(b).text.clone());
        let t = self.emit_tmp(format!("icmp {pred} {at}, {bt}"));
        self.widen_i1(&t)
    }

    fn icmp_imm(&mut self, cc: IntCC, a: u32, imm: i64) -> u32 {
        let ty = self.val(a).ty;
        if ty == Ty::Ptr && imm == 0 {
            let pred = match cc {
                IntCC::Equal => "eq",
                IntCC::NotEqual => "ne",
                _ => unreachable!("pointer compared with null"),
            };
            let at = self.tv(a);
            let t = self.emit_tmp(format!("icmp {pred} {at}, null"));
            return self.widen_i1(&t);
        }
        let i = self.iconst(if ty == Ty::Ptr { Ty::I64 } else { ty }, imm);
        self.icmp(cc, a, i)
    }

    fn fcmp(&mut self, cc: FloatCC, a: u32, b: u32) -> u32 {
        let a = self.coerce(a, Ty::F64);
        let b = self.coerce(b, Ty::F64);
        let pred = match cc {
            FloatCC::Equal => "oeq",
            FloatCC::NotEqual => "une",
            FloatCC::LessThan => "olt",
            FloatCC::LessThanOrEqual => "ole",
            FloatCC::GreaterThan => "ogt",
            FloatCC::GreaterThanOrEqual => "oge",
        };
        let (at, bt) = (self.val(a).text.clone(), self.val(b).text.clone());
        let t = self.emit_tmp(format!("fcmp {pred} double {at}, {bt}"));
        self.widen_i1(&t)
    }

    fn fadd(&mut self, a: u32, b: u32) -> u32 {
        self.fbinop("fadd", a, b)
    }

    fn fsub(&mut self, a: u32, b: u32) -> u32 {
        self.fbinop("fsub", a, b)
    }

    fn fmul(&mut self, a: u32, b: u32) -> u32 {
        self.fbinop("fmul", a, b)
    }

    fn fdiv(&mut self, a: u32, b: u32) -> u32 {
        self.fbinop("fdiv", a, b)
    }

    fn fcvt_from_sint(&mut self, a: u32) -> u32 {
        let a = self.coerce(a, Ty::I64);
        let at = self.tv(a);
        self.def(Ty::F64, format!("sitofp {at} to double"))
    }

    fn f64_to_f32_bits(&mut self, a: u32) -> u32 {
        let a = self.coerce(a, Ty::F64);
        let at = self.tv(a);
        let f = self.emit_tmp(format!("fptrunc {at} to float"));
        let b = self.emit_tmp(format!("bitcast float {f} to i32"));
        self.def(Ty::I64, format!("zext i32 {b} to i64"))
    }

    fn f32_bits_to_f64(&mut self, a: u32) -> u32 {
        let a = self.coerce(a, Ty::I64);
        let at = self.tv(a);
        let w = self.emit_tmp(format!("trunc {at} to i32"));
        let f = self.emit_tmp(format!("bitcast i32 {w} to float"));
        self.def(Ty::F64, format!("fpext float {f} to double"))
    }

    fn bitcast(&mut self, ty: Ty, a: u32) -> u32 {
        self.coerce(a, ty)
    }

    fn uextend(&mut self, ty: Ty, a: u32) -> u32 {
        self.coerce(a, ty)
    }

    fn ireduce(&mut self, ty: Ty, a: u32) -> u32 {
        self.coerce(a, ty)
    }

    fn select(&mut self, c: u32, a: u32, b: u32) -> u32 {
        let ty = self.val(a).ty;
        let b = self.coerce(b, ty);
        let c1 = self.i1(c);
        let (at, bt) = (self.tv(a), self.tv(b));
        self.def(ty, format!("select i1 {c1}, {at}, {bt}"))
    }

    fn load(&mut self, ty: Ty, p: u32, off: i32) -> u32 {
        let addr = self.addr(p, off);
        let (t, pt) = (self.t(ty), self.pt());
        self.def(
            ty,
            format!(
                "load {t}, {pt} {addr}, align {}",
                align_of(ty, self.ptr_bytes)
            ),
        )
    }

    fn load_relaxed(&mut self, ty: Ty, p: u32, off: i32) -> u32 {
        let addr = self.addr(p, off);
        let (t, pt) = (self.t(ty), self.pt());
        self.def(
            ty,
            format!(
                "load atomic {t}, {pt} {addr} monotonic, align {}",
                align_of(ty, self.ptr_bytes)
            ),
        )
    }

    fn load_acquire(&mut self, ty: Ty, p: u32, off: i32) -> u32 {
        let addr = self.addr(p, off);
        let (t, pt) = (self.t(ty), self.pt());
        self.def(
            ty,
            format!(
                "load atomic {t}, {pt} {addr} acquire, align {}",
                align_of(ty, self.ptr_bytes)
            ),
        )
    }

    fn uload8(&mut self, p: u32, off: i32) -> u32 {
        let v = self.load(Ty::I8, p, off);
        self.coerce(v, Ty::I64)
    }

    fn uload32(&mut self, p: u32, off: i32) -> u32 {
        let v = self.load(Ty::I32, p, off);
        self.coerce(v, Ty::I64)
    }

    fn store(&mut self, v: u32, p: u32, off: i32) {
        let ty = self.val(v).ty;
        let addr = self.addr(p, off);
        let (vt, pt) = (self.tv(v), self.pt());
        self.emit(&format!(
            "store {vt}, {pt} {addr}, align {}",
            align_of(ty, self.ptr_bytes)
        ));
    }

    fn jump(&mut self, block: u32, args: &[u32]) {
        let cur = self.cur;
        let args: Vec<u32> = args
            .iter()
            .zip(self.blocks[block as usize].params.clone())
            .map(|(a, (_, ty))| self.coerce(*a, ty))
            .collect();
        self.blocks[block as usize].incoming.push((cur, args));
        self.emit(&format!("br label %b{block}"));
        self.blocks[cur as usize].terminated = true;
    }

    fn brif(&mut self, c: u32, then: u32, then_args: &[u32], els: u32, els_args: &[u32]) {
        if then == els {
            // A phi takes one entry per predecessor: go through two.
            let (t, e) = (self.create_block(), self.create_block());
            self.brif(c, t, &[], e, &[]);
            self.switch_to_block(t);
            self.jump(then, then_args);
            self.switch_to_block(e);
            self.jump(els, els_args);
            return;
        }
        let cur = self.cur;
        let c1 = self.i1(c);
        for (block, args) in [(then, then_args), (els, els_args)] {
            let args: Vec<u32> = args
                .iter()
                .zip(self.blocks[block as usize].params.clone())
                .map(|(a, (_, ty))| self.coerce(*a, ty))
                .collect();
            self.blocks[block as usize].incoming.push((cur, args));
        }
        // The weights, if one side is cold, are decided when the function
        // is written out (a block is marked as it is filled).
        self.emit(&format!(
            "br i1 {c1}, label %b{then}, label %b{els}{PROF_MARK}{then},{els};"
        ));
        self.blocks[cur as usize].terminated = true;
    }

    fn set_cold(&mut self, block: u32) {
        self.blocks[block as usize].cold = true;
    }

    fn current_block(&self) -> u32 {
        self.cur
    }

    fn return_(&mut self, vals: &[u32]) {
        let rets = self.rets.clone();
        let vals: Vec<u32> = vals
            .iter()
            .zip(&rets)
            .map(|(v, ty)| self.coerce(*v, *ty))
            .collect();
        match vals.as_slice() {
            [] => self.emit("ret void"),
            [v] => {
                let vt = self.tv(*v);
                self.emit(&format!("ret {vt}"));
            }
            vs => {
                let st = ret_type(&rets);
                let mut agg = "undef".to_string();
                for (k, v) in vs.iter().enumerate() {
                    let vt = self.tv(*v);
                    agg = self.emit_tmp(format!("insertvalue {st} {agg}, {vt}, {k}"));
                }
                self.emit(&format!("ret {st} {agg}"));
            }
        }
        self.blocks[self.cur as usize].terminated = true;
    }

    fn call(&mut self, f: u32, args: &[u32]) -> Vec<u32> {
        let decl = &self.decls[f as usize];
        let (name, params, rets) = (decl.name.clone(), decl.params.clone(), decl.rets.clone());
        let callee = format!("@{name}");
        self.call_text(&callee, &params, &rets, args)
    }

    fn call_unmerged(&mut self, f: u32, args: &[u32]) {
        let decl = &self.decls[f as usize];
        let (name, params) = (decl.name.clone(), decl.params.clone());
        assert!(decl.rets.is_empty(), "{name} has a result");
        let args = self.call_args(&name, &params, args);
        let dbg = self.dbg();
        self.emit(&format!("call void @{name}({args}) nomerge{dbg}"));
    }

    fn call_indirect(&mut self, sig: u32, callee: u32, args: &[u32]) -> Vec<u32> {
        let (params, rets) = (
            self.sigs[sig as usize].params.clone(),
            self.sigs[sig as usize].rets.clone(),
        );
        let callee = self.coerce(callee, Ty::Ptr);
        let text = self.val(callee).text.clone();
        self.call_text(&text, &params, &rets, args)
    }

    fn set_line(&mut self, line: u32) {
        self.line = Some(line);
    }
}

impl Ll<'_> {
    /// The arguments of a call of `callee`, each with its type.
    fn call_args(&mut self, callee: &str, params: &[Ty], args: &[u32]) -> String {
        assert_eq!(args.len(), params.len(), "arguments of {callee}");
        let args: Vec<String> = args
            .iter()
            .zip(params)
            .map(|(a, ty)| {
                let a = self.coerce(*a, *ty);
                self.tv(a)
            })
            .collect();
        args.join(", ")
    }

    fn call_text(&mut self, callee: &str, params: &[Ty], rets: &[Ty], args: &[u32]) -> Vec<u32> {
        let args = self.call_args(callee, params, args);
        let dbg = self.dbg();
        let rt = ret_type(rets);
        let call = format!("call {rt} {callee}({args}){dbg}");
        match rets {
            [] => {
                self.emit(&call);
                Vec::new()
            }
            [r] => vec![self.def(*r, call)],
            rs => {
                let agg = self.emit_tmp(call);
                rs.iter()
                    .enumerate()
                    .map(|(k, r)| self.def(*r, format!("extractvalue {rt} {agg}, {k}")))
                    .collect()
            }
        }
    }
}

// ----- the module -----------------------------------------------------------------------

/// The triple of a wasm32-wasip1 build (#1680), given to clang (the IR
/// names none: clang's target gives the data layout).
pub const WASM_TRIPLE: &str = "wasm32-wasip1";

/// A pointer's bytes on `platform`.
fn platform_ptr_bytes(platform: Platform) -> u32 {
    if platform.is_wasm() {
        4
    } else {
        8
    }
}

/// wasi-sdk's clang, which a wasm32-wasip1 build compiles and links
/// with (it brings WASI's libc and wasm-ld), with its `--version` text:
/// `$QUARZ_WASI_SDK/bin/clang`, else `$WASI_SDK_PATH/bin/clang`, else
/// `/opt/wasi-sdk/bin/clang`.
pub(crate) fn wasi_clang() -> Result<(String, String), String> {
    let root = std::env::var("QUARZ_WASI_SDK")
        .or_else(|_| std::env::var("WASI_SDK_PATH"))
        .unwrap_or_else(|_| "/opt/wasi-sdk".to_string());
    let clang = std::path::Path::new(&root).join("bin").join("clang");
    let clang = clang.to_string_lossy().into_owned();
    match Command::new(&clang).arg("--version").output() {
        Ok(out) if out.status.success() => {
            Ok((clang, String::from_utf8_lossy(&out.stdout).into_owned()))
        }
        _ => Err(format!(
            "cannot run wasi-sdk's clang ({clang}): `quarz build --target wasm32-wasip1` needs wasi-sdk (set QUARZ_WASI_SDK to its directory)"
        )),
    }
}

/// The `clang` to compile with: `$QUARZ_CLANG`, or the first of `clang`
/// and the versioned names on `PATH`; with its major version.
/// The clang to compile with and its `--version` text: clang 15 or later,
/// whose IR has opaque pointers (`ptr`), the only form emitted (#1580). An
/// older one is refused before anything is compiled.
fn find_clang() -> Result<(String, String), String> {
    let candidates: Vec<String> = match std::env::var("QUARZ_CLANG") {
        Ok(c) => vec![c],
        Err(_) => std::iter::once("clang".to_string())
            .chain((15..=22).rev().map(|v| format!("clang-{v}")))
            .collect(),
    };
    for c in &candidates {
        let Ok(out) = Command::new(c).arg("--version").output() else {
            continue;
        };
        if !out.status.success() {
            continue;
        }
        let text = String::from_utf8_lossy(&out.stdout);
        // "... clang version 14.0.6 ..."
        let major = text
            .split("clang version ")
            .nth(1)
            .and_then(|rest| rest.split(['.', ' ']).next())
            .and_then(|v| v.parse::<u32>().ok())
            .unwrap_or(0);
        if major < 15 {
            let found = text.lines().next().unwrap_or("").trim();
            return Err(format!(
                "`quarz build` needs clang 15 or later; {c} is clang {major} ({found})"
            ));
        }
        return Ok((c.clone(), text.into_owned()));
    }
    Err("cannot find clang (install clang 15 or later, or set QUARZ_CLANG)".to_string())
}

/// The signature of a typed entry: the interpreter, the caller's
/// activation, the address of `self`, the parameters as machine values,
/// then the address of a `Value` for a result that does not fit; returns
/// the status and the result's bits.
fn typed_signature(sig: &unbox::TypedSig) -> (Vec<Ty>, Vec<Ty>) {
    let mut params = vec![Ty::Ptr, Ty::Ptr, Ty::Ptr];
    for p in &sig.params {
        params.push(match p {
            unbox::Mach::Float => Ty::F64,
            unbox::Mach::Bool => Ty::I8,
            unbox::Mach::Boxed => Ty::Ptr,
            _ => Ty::I64,
        });
    }
    params.push(Ty::Ptr);
    (params, vec![Ty::I64])
}

/// clang's optimization level: `QUARZ_AOT_OPT` (0 to 3) when set, else 2.
/// `.cargo/config.toml` sets 0 for the tests, whose time the optimizer
/// would dominate; CI sets 2.
pub(crate) fn opt_level() -> Result<&'static str, String> {
    match std::env::var_os("QUARZ_AOT_OPT") {
        None => Ok("-O2"),
        Some(v) => match v.to_str() {
            Some("0") => Ok("-O0"),
            Some("1") => Ok("-O1"),
            Some("2") => Ok("-O2"),
            Some("3") => Ok("-O3"),
            _ => Err(format!(
                "QUARZ_AOT_OPT must be 0, 1, 2 or 3, not {:?}",
                v.to_string_lossy()
            )),
        },
    }
}

/// Compile a module to object files in the directory `dir`, one per
/// partition, by at most `jobs` clang processes at once (#786); the
/// objects in partition order. Partition `p`'s IR is written as
/// `p<NNN>/<key>.ll` and compiled to `<key>.o` beside it, `key` being
/// its object's key (`objcache::key`): clang records the input's file
/// name in the object, so the name is the key's, and the object is the
/// same wherever it is made. With `cache` (the objects' cache,
/// `objcache`), a partition whose object the cache holds is not
/// compiled, and each one compiled is kept there, but for the tables'
/// partition of a program of several, always compiled. The IR is removed
/// after, unless `QUARZ_KEEP_IR` is set. When a clang fails, the ones
/// running are waited for, no other starts, and every failure is
/// reported. With the objects: what `link` needs of the names
/// (`Compiled`).
pub fn compile(
    module: &Module,
    groups: &FileGroups,
    dir: &Path,
    jobs: usize,
    cache: Option<&Path>,
    platform: Platform,
) -> Result<Compiled, String> {
    let opt = opt_level()?;
    // (`find_clang` runs `clang --version`: a process of its own.)
    let start = std::time::Instant::now();
    let (clang, version) = if platform.is_wasm() {
        wasi_clang()?
    } else {
        find_clang()?
    };
    crate::report("clang_version", start, &[]);
    let start = std::time::Instant::now();
    let Emitted {
        parts,
        map,
        typed_names,
    } = emit(module, groups, platform)?;
    let wasm_target = format!("--target={WASM_TRIPLE}");
    let mut flags = vec![opt, "-c", "-x", "ir", "-Wno-override-module"];
    if platform.is_wasm() {
        flags.push(&wasm_target);
    }
    let identity = crate::objcache::clang_identity(&clang, &version);
    let cache = cache.map(crate::objcache::Cache::new);
    let mut lls: Vec<PathBuf> = Vec::with_capacity(parts.len());
    let mut keys: Vec<String> = Vec::with_capacity(parts.len());
    for (p, ir) in parts.iter().enumerate() {
        let key = crate::objcache::key(&identity, &flags.join(" "), ir);
        let sub = dir.join(format!("p{p:03}"));
        std::fs::create_dir_all(&sub).map_err(|e| format!("{}: {e}", sub.display()))?;
        let ll = sub.join(format!("{key}.ll"));
        std::fs::write(&ll, ir).map_err(|e| format!("{}: {e}", ll.display()))?;
        lls.push(ll);
        keys.push(key);
    }
    crate::report(
        "emit",
        start,
        &[
            (
                "bytes",
                parts.iter().map(String::len).sum::<usize>().to_string(),
            ),
            ("functions", module.functions.len().to_string()),
        ],
    );
    drop(parts);
    let start = std::time::Instant::now();
    let cpu_before = children_cpu_ms();
    let objects: Vec<PathBuf> = lls.iter().map(|ll| ll.with_extension("o")).collect();
    // The partitions the cache holds, their objects written in place. (The
    // tables' partition of a program of several, last, is always compiled
    // and never kept: its text, which holds every number and the embedded
    // module, changes with nearly every edit, and it compiles in a few
    // hundredths of a second; kept, it would be most of what each build
    // adds to the cache.)
    let tables = (lls.len() > 1).then(|| lls.len() - 1);
    let cached = |p: usize| cache.as_ref().filter(|_| Some(p) != tables);
    let mut todo: Vec<usize> = Vec::with_capacity(lls.len());
    for p in 0..lls.len() {
        match cached(p).and_then(|c| c.fetch(&keys[p])) {
            Some(bytes) if std::fs::write(&objects[p], &bytes).is_ok() => {}
            _ => todo.push(p),
        }
    }
    let hits = lls.len() - todo.len();
    // (A queue of partitions taken by `jobs` threads, each running one
    // clang at a time; the failures by partition.)
    let next = std::sync::atomic::AtomicUsize::new(0);
    let failed = std::sync::atomic::AtomicBool::new(false);
    let errors: std::sync::Mutex<Vec<(usize, String)>> = std::sync::Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..jobs.clamp(1, todo.len().max(1)) {
            s.spawn(|| loop {
                if failed.load(std::sync::atomic::Ordering::Relaxed) {
                    break;
                }
                let at = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(&p) = todo.get(at) else { break };
                let result = Command::new(&clang)
                    .args(&flags)
                    .arg("-o")
                    .arg(&objects[p])
                    .arg(&lls[p])
                    .output();
                let error = match result {
                    Err(e) => Some(format!("cannot run {clang}: {e}")),
                    Ok(o) if !o.status.success() => Some(format!(
                        "{clang} failed on partition {p} ({}):\n{}",
                        o.status,
                        String::from_utf8_lossy(&o.stderr)
                    )),
                    Ok(_) => None,
                };
                if let Some(e) = error {
                    failed.store(true, std::sync::atomic::Ordering::Relaxed);
                    errors.lock().expect("the errors").push((p, e));
                } else if let Some(c) = cached(p) {
                    if let Ok(bytes) = std::fs::read(&objects[p]) {
                        c.store(&keys[p], &bytes);
                    }
                }
            });
        }
    });
    if std::env::var_os("QUARZ_KEEP_IR").is_none() {
        for ll in &lls {
            let _ = std::fs::remove_file(ll);
        }
    }
    let mut errors = errors.into_inner().expect("the errors");
    if !errors.is_empty() {
        errors.sort_by_key(|(p, _)| *p);
        return Err(errors
            .into_iter()
            .map(|(_, e)| e)
            .collect::<Vec<_>>()
            .join("\n"));
    }
    if let Some(c) = &cache {
        if todo.iter().any(|&p| Some(p) != tables) {
            c.sweep(crate::objcache::bound());
        }
    }
    crate::report(
        "clang",
        start,
        &[
            ("cpu_ms", format!("{:.3}", children_cpu_ms() - cpu_before)),
            ("partitions", objects.len().to_string()),
            ("cached", hits.to_string()),
            ("jobs", jobs.clamp(1, todo.len().max(1)).to_string()),
            ("level", opt.trim_start_matches("-O").to_string()),
        ],
    );
    Ok(Compiled {
        objects,
        map,
        typed_names,
    })
}

/// A compiled program before linking: its objects in partition order; the
/// names one partition calls another's functions by, each with the name
/// the function is defined by, which the linker equates (`--defsym`); and
/// each typed entry's name with its function, which backtraces map an
/// address by (`quarz_vm::native_bt::table`). The names are made by
/// `localize` alone (`qz_x_`/`qz_d_`, a key in hexadecimal, numbers):
/// nothing of the program's text reaches them.
pub struct Compiled {
    pub objects: Vec<PathBuf>,
    pub map: Vec<(String, String)>,
    pub typed_names: Vec<(String, FuncId)>,
}

/// The user and system time of this process's waited-for children, in
/// milliseconds (`getrusage(RUSAGE_CHILDREN)`): the clang processes' summed
/// time for `QUARZ_BUILD_TIMINGS`.
#[cfg(not(unix))]
fn children_cpu_ms() -> f64 {
    0.0
}

/// (As above, on hosts with `getrusage`.)
#[cfg(unix)]
fn children_cpu_ms() -> f64 {
    // SAFETY: `rusage` is plain integers, for which all zeroes is a value;
    // `getrusage` writes the struct it is given and nothing else.
    let mut u: libc::rusage = unsafe { std::mem::zeroed() };
    // SAFETY: as above.
    if unsafe { libc::getrusage(libc::RUSAGE_CHILDREN, &mut u) } != 0 {
        return 0.0;
    }
    let ms = |t: libc::timeval| t.tv_sec as f64 * 1000.0 + t.tv_usec as f64 / 1000.0;
    ms(u.ru_utime) + ms(u.ru_stime)
}

/// Index of each runtime function in the declaration table.
struct RtIdx {
    h: Helpers<u32>,
    main: u32,
}

/// `qz_main`'s parameters, as quarz-vm's `ffi::qz_main` takes them (blob,
/// len, methods, len, table, n, natives, natives_len, cogs, n_cogs, argc,
/// argv, layout, vec_layout, flags): its declaration and the call `main`
/// makes are both built from this list, which a call of another length
/// does not compile against (#1572).
const QZ_MAIN_PARAMS: [Ty; 15] = [
    Ty::Ptr,
    Ty::I64,
    Ty::Ptr,
    Ty::I64,
    Ty::Ptr,
    Ty::I64,
    Ty::Ptr,
    Ty::Ptr,
    Ty::Ptr,
    Ty::I64,
    Ty::I32,
    Ty::Ptr,
    Ty::I64,
    Ty::I64,
    Ty::I64,
];

/// Where `argc` is in `QZ_MAIN_PARAMS` (`argv` follows): what `qz_start`
/// does without.
const QZ_MAIN_ARGC: usize = 10;

/// The module as LLVM IR text.
fn emit(module: &Module, groups: &FileGroups, platform: Platform) -> Result<Emitted, String> {
    let (p, i32_, i64_) = (Ty::Ptr, Ty::I32, Ty::I64);
    let mut decls: Vec<FnDecl> = Vec::new();
    fn push(decls: &mut Vec<FnDecl>, name: &str, params: &[Ty], rets: &[Ty]) -> u32 {
        decls.push(FnDecl {
            name: name.to_string(),
            params: params.to_vec(),
            rets: rets.to_vec(),
        });
        (decls.len() - 1) as u32
    }
    let mut declare = |name: &str, params: &[Ty], rets: &[Ty]| push(&mut decls, name, params, rets);
    // The `qzfc.` entries of the natives with a by-reference twin that the
    // program's methods name (#795), by method: the twin's symbol `qzf.K`
    // gives the entry's `qzfc.K` (one `fast!` line makes both).
    let fast_symbols = &quarz_vm::natives::symbols()[1];
    let mut fast_by_symbol: HashMap<&str, u32> = HashMap::new();
    let mut fast_entries: HashMap<quarz_ir::MethodId, u32> = HashMap::new();
    for (mid, m) in module.world.methods.iter().enumerate() {
        let Some(sym) = m.native_key.as_deref().and_then(|k| fast_symbols.get(k)) else {
            continue;
        };
        // (Their signature is `fast_call::Entry`'s, read through
        // `ENTRY_PARAMS`; the answer is two words, `FastOut`, #1227.)
        let entry = *fast_by_symbol.entry(sym).or_insert_with(|| {
            let name = format!("\"qzfc.{}\"", sym.trim_start_matches("qzf."));
            let params: Vec<Ty> = quarz_vm::natives::fast_call::ENTRY_PARAMS
                .iter()
                .map(|k| match k {
                    quarz_vm::natives::fast_call::Param::Ptr => p,
                    quarz_vm::natives::fast_call::Param::I32 => i32_,
                })
                .collect();
            declare(&name, &params, &[i64_, i64_])
        });
        fast_entries.insert(mid as quarz_ir::MethodId, entry);
    }
    let ops: Vec<u32> = gen::OPS
        .iter()
        .map(|(name, extra)| {
            let mut params = vec![p, p, i32_, i32_, p];
            params.extend_from_slice(extra);
            declare(name, &params, &[i32_])
        })
        .collect();
    let rt = RtIdx {
        h: Helpers {
            ops,
            block_param: declare("qz_block_param", &[p, p, i32_], &[]),
            frame_get: declare("qz_frame_get", &[p, i32_, i32_, p, i32_], &[]),
            frame_set: declare("qz_frame_set", &[p, i32_, i32_, p, i32_], &[]),
            load_const: declare("qz_load_const", &[p, i32_, i32_, p, i32_], &[]),
            field_get: declare("qz_field_get", &[p, p, i32_, i32_, i32_], &[i32_]),
            verify_field_class: quarz_vm::verify::enabled()
                .then(|| declare("qz_verify_field_class", &[p, p, i32_, i32_, i32_, p], &[])),
            field_set: declare("qz_field_set", &[p, p, i32_, i32_, i32_], &[i32_]),
            raise: declare("qz_raise", &[p, p, i32_, i32_, i32_], &[i32_]),
            enter_virtual: declare(
                "qz_enter_virtual",
                &[p, p, p, i32_, p, i32_, p, i32_, i32_, i64_, p, i32_],
                &[i32_],
            ),
            enter: declare(
                "qz_enter",
                &[
                    p, p, p, i32_, i32_, p, i32_, p, i32_, i32_, i32_, i32_, i64_,
                ],
                &[i32_],
            ),
            leave: declare("qz_leave", &[p, p, i32_, p, p, i32_, i32_], &[i32_]),
            push_call: declare("qz_push_call", &[p, p], &[]),
            pop_call: declare("qz_pop_call", &[p, p], &[]),
            stack_overflow: declare("qz_stack_overflow", &[p], &[i32_]),
            drop_value: declare("qz_drop_value", &[p], &[]),
            finalize: Some(declare("qz_finalize", &[p], &[])),
            own: declare("qz_own", &[p], &[]),
            disown: declare("qz_disown", &[p], &[]),
            clone_ptr: declare("qz_clone_ptr", &[p, p], &[]),
            call_static: declare(
                "qz_call_static",
                &[p, p, i32_, p, i32_, p, i32_, i32_, i32_],
                &[i32_],
            ),
            yield_: declare("qz_yield", &[p, p, p, p, i32_, i32_], &[i32_]),
            owned_call: declare(
                "qz_owned_call",
                &[p, p, i32_, p, i32_, i32_, i32_, p, i32_, i32_],
                &[i32_],
            ),
            hash_put_int: declare("qz_hash_put_int", &[p, i64_, i64_], &[i32_]),
            cmp_int_float: declare("qz_cmp_int_float", &[i64_, Ty::F64, i32_], &[i32_]),
            alloc_data: declare("qz_alloc_data", &[p, i32_, p, i32_, i32_], &[]),
            alloc_object: declare("qz_alloc_object", &[p, p, i32_, i32_], &[i32_]),
            ivar_set: declare("qz_ivar_set", &[p, p, i32_, i32_, p], &[i32_]),
            construct: declare("qz_construct", &[p, p, i32_, i32_, p, i32_, i32_], &[i32_]),
        },
        main: declare("qz_main", &QZ_MAIN_PARAMS, &[i32_]),
    };
    let body_params = [p, p, p];
    let funcs: Vec<u32> = (0..module.functions.len())
        .map(|i| declare(&marker('F', &i.to_string()), &body_params, &[i32_]))
        .collect();
    let typed = unbox::typed_sigs(&module.functions, &module.world.methods);
    let typed_funcs: Vec<Option<u32>> = typed
        .iter()
        .enumerate()
        .map(|(i, t)| {
            t.as_ref().map(|sig| {
                let (params, rets) = typed_signature(sig);
                declare(&marker('T', &i.to_string()), &params, &rets)
            })
        })
        .collect();
    // A typed function that may return before it needs a frame gets a
    // separate entry, which callers call (see `gen::Target::entry_of`).
    let entry_funcs: Vec<Option<u32>> = typed
        .iter()
        .enumerate()
        .map(|(i, t)| {
            let sig = t.as_ref()?;
            gen::typed_entry_region(
                &module.functions[i],
                &module.world.methods,
                &module.world.classes,
                &module.world.builtin,
                &typed,
                sig,
            )?;
            let (params, rets) = typed_signature(sig);
            Some(declare(&marker('E', &i.to_string()), &params, &rets))
        })
        .collect();
    let nrt = rt.main as usize + 1;
    let sigs = vec![SigDecl {
        params: body_params.to_vec(),
        rets: vec![i32_],
    }];
    // A function's declaration, for a partition that calls it in another.
    let declare_text = |d: &FnDecl| -> String {
        let ps: Vec<&str> = d.params.iter().map(|t| ty_str(*t)).collect();
        format!(
            "declare hidden {} @{}({})\n",
            ret_type(&d.rets),
            d.name,
            ps.join(", ")
        )
    };
    let ptr = ty_str(Ty::Ptr);
    // What every partition declares: the runtime's entries and the
    // intrinsics.
    let mut prelude = String::new();
    prelude.push_str("; generated by quarz\n");
    for d in &decls[..nrt] {
        let ps: Vec<&str> = d.params.iter().map(|t| ty_str(*t)).collect();
        let _ = writeln!(
            prelude,
            "declare {} @{}({})",
            ret_type(&d.rets),
            d.name,
            ps.join(", ")
        );
    }
    let _ = writeln!(prelude, "declare {ptr} @llvm.stacksave()");
    for name in ["sadd", "ssub", "smul"] {
        let _ = writeln!(
            prelude,
            "declare {{ i64, i1 }} @llvm.{name}.with.overflow.i64(i64, i64)"
        );
    }
    prelude.push('\n');
    // !0-!5 describe the unit, !6 and !7 are the branch weights: in every
    // partition; a partition's functions number theirs from !8 on.
    // (The unit's file name is the one `native_bt::table` reads the line
    // tables of: `UNIT_NAME`, written once.)
    let meta_head = format!(
        "\n!llvm.dbg.cu = !{{!0}}\n!llvm.module.flags = !{{!1, !2}}\n!0 = distinct !DICompileUnit(language: DW_LANG_C, file: !3, producer: \"quarz\", isOptimized: true, runtimeVersion: 0, emissionKind: LineTablesOnly)\n!1 = !{{i32 2, !\"Debug Info Version\", i32 3}}\n!2 = !{{i32 2, !\"Dwarf Version\", i32 4}}\n!3 = !DIFile(filename: \"{unit}\", directory: \"/\")\n!4 = !DISubroutineType(types: !5)\n!5 = !{{}}\n!6 = !{{!\"branch_weights\", i32 1, i32 2000}}\n!7 = !{{!\"branch_weights\", i32 2000, i32 1}}\n",
        unit = quarz_vm::native_bt::UNIT_NAME
    );

    let methods = &module.world.methods;
    // A `Release` runs deinitializers only in a program that has some.
    let has_deinit = methods
        .iter()
        .any(|m| m.name == "deinitialize" && m.func.is_some());
    // Each function's text (its entries: the body, the typed entry, the
    // early entry), with its metadata numbered locally and its linkage
    // left to the partition (`relocate_meta`); and the functions it calls
    // directly.
    struct Gen {
        text: String,
        meta: Vec<String>,
        nmeta: u32,
        calls: Vec<FuncId>,
        /// The function's descriptors (`Ll::descs`) and the number of its
        /// data.
        descs: Vec<Vec<u32>>,
        ndata: u32,
    }
    let mut gens: Vec<Gen> = Vec::with_capacity(module.functions.len());
    for (i, f) in module.functions.iter().enumerate() {
        let mut g = Gen {
            text: String::new(),
            meta: Vec::new(),
            nmeta: 0,
            calls: gen::direct_callees(f, methods, &module.world.classes)
                .into_iter()
                .collect(),
            descs: Vec::new(),
            ndata: 0,
        };
        let mut entries = vec![(None, funcs[i], None)];
        if let (Some(sig), Some(tf)) = (&typed[i], typed_funcs[i]) {
            entries.push((Some(sig.clone()), tf, None));
            if let Some(ef) = entry_funcs[i] {
                entries.push((Some(sig.clone()), ef, Some(tf)));
            }
        }
        for (sig, target, entry_of) in entries {
            let (params, rets) = match &sig {
                Some(s) => typed_signature(s),
                None => (body_params.to_vec(), vec![i32_]),
            };
            let mut b = Ll::new(
                &decls,
                &sigs,
                &params,
                &rets,
                g.nmeta,
                platform_ptr_bytes(platform),
            );
            // (The function's data and descriptors so far, numbered on.)
            b.owner = i as FuncId;
            b.ndata = g.ndata;
            b.desc_base = g.descs.len() as u32;
            let mut callees: HashMap<FuncId, u32> = HashMap::new();
            let mut callees_typed: HashMap<FuncId, u32> = HashMap::new();
            for &c in &g.calls {
                callees.insert(c, funcs[c as usize]);
                if let Some(tf) = entry_funcs[c as usize].or(typed_funcs[c as usize]) {
                    callees_typed.insert(c, tf);
                }
            }
            let h = Helpers {
                ops: rt.h.ops.clone(),
                raise: rt.h.raise,
                enter: rt.h.enter,
                enter_virtual: rt.h.enter_virtual,
                leave: rt.h.leave,
                push_call: rt.h.push_call,
                pop_call: rt.h.pop_call,
                stack_overflow: rt.h.stack_overflow,
                drop_value: rt.h.drop_value,
                finalize: rt.h.finalize.filter(|_| has_deinit),
                own: rt.h.own,
                disown: rt.h.disown,
                clone_ptr: rt.h.clone_ptr,
                block_param: rt.h.block_param,
                frame_get: rt.h.frame_get,
                frame_set: rt.h.frame_set,
                field_get: rt.h.field_get,
                verify_field_class: rt.h.verify_field_class,
                load_const: rt.h.load_const,
                field_set: rt.h.field_set,
                call_static: rt.h.call_static,
                yield_: rt.h.yield_,
                construct: rt.h.construct,
                alloc_data: rt.h.alloc_data,
                alloc_object: rt.h.alloc_object,
                ivar_set: rt.h.ivar_set,
                owned_call: rt.h.owned_call,
                hash_put_int: rt.h.hash_put_int,
                cmp_int_float: rt.h.cmp_int_float,
            };
            gen::gen_function(
                gen::Target {
                    b: &mut b,
                    h,
                    callees,
                    callees_typed,
                    fast_entries: fast_entries.clone(),
                    body_sig: 0,
                    // (No native backtraces on wasm: every activation is
                    // pushed, #1680.)
                    lazy_act: !platform.is_wasm(),
                    word: if platform.is_wasm() { Ty::I32 } else { Ty::I64 },
                    entry_of,
                },
                i as FuncId,
                f,
                methods,
                &module.functions,
                &module.world.classes,
                &module.world.builtin,
                sig.clone(),
                &typed,
            );
            // A typed entry's frame is found on the native stack: it must
            // stay one (no inlining, no tail calls).
            // An entry never shows in a backtrace (it calls the body to
            // do anything that could raise): it may be inlined into its
            // callers, and call the body as a tail call.
            let attrs = if entry_of.is_some() {
                "uwtable"
            } else if sig.is_some() {
                "noinline uwtable \"disable-tail-calls\"=\"true\""
            } else {
                "uwtable \"disable-tail-calls\"=\"true\""
            };
            let name = decls[target as usize].name.clone();
            g.descs.append(&mut b.descs);
            g.ndata = b.ndata;
            let (mut fn_text, fn_meta) = b.finish(&name, attrs, &params);
            if sig.is_some() {
                // (A typed or early entry: its own linkage, `ENTRY_LINKAGE`.)
                fn_text = fn_text.replacen(LINKAGE, ENTRY_LINKAGE, 1);
            }
            g.nmeta += fn_meta.len() as u32;
            g.meta.extend(fn_meta);
            g.text.push_str(&fn_text);
            g.text.push('\n');
        }
        gens.push(g);
    }

    // The partitions (#786, tmp/plan-786.md §1): the functions by their
    // file's group (the application, each cog, the standard library with
    // the prelude: `FileGroups`), then in id order within a group. A group
    // is cut into partitions of about `PARTITION_BYTES` of IR: a new one
    // starts at a method of another class once the current one holds that
    // much, or at a method of the same class once that class's part of it
    // does (a large class spans partitions, a small one never does); never
    // at a block, which stays with what precedes it. A program under
    // `PARTITION_BYTES` in all is one partition, with the tables.
    let group = |i: usize| -> u64 {
        groups
            .get(&module.functions[i].file)
            .copied()
            .unwrap_or(u64::MAX)
    };
    let owner = |i: usize| -> Option<u32> {
        match module.functions[i].kind {
            quarz_ir::FuncKind::Method(m) => methods.get(m as usize).map(|m| m.owner),
            _ => None,
        }
    };
    // (Sizes that do not depend on the numbers in markers: a partition's
    // cuts must not move when functions elsewhere are renumbered.)
    let sizes: Vec<usize> = gens.iter().map(|g| stable_len(&g.text)).collect();
    let total: usize = sizes.iter().sum();
    // (One partition on wasm: wasm-ld equates no names, `link_wasm`.)
    let target = if platform.is_wasm() {
        usize::MAX
    } else {
        partition_bytes()
    };
    let mut order: Vec<usize> = (0..gens.len()).collect();
    let mut parts: Vec<Vec<usize>> = Vec::new();
    if total < target {
        parts.push(order);
    } else {
        order.sort_by_key(|&i| (group(i), i));
        // (The bytes of the current partition, and of its last class's
        // methods in it; the last group and class seen.)
        let mut acc = 0usize;
        let mut class_acc = 0usize;
        let mut prev: Option<(u64, Option<u32>)> = None;
        for i in order {
            let (g, o) = (group(i), owner(i));
            let cut = match prev {
                None => true,
                Some((pg, po)) => {
                    pg != g
                        || (o.is_some()
                            && if o != po {
                                acc >= target
                            } else {
                                class_acc >= target
                            })
                }
            };
            if cut {
                parts.push(Vec::new());
                acc = 0;
                class_acc = 0;
            }
            if o.is_some() && prev.is_some_and(|(_, po)| po != o) {
                class_acc = 0;
            }
            parts.last_mut().expect("a partition").push(i);
            acc += sizes[i];
            class_acc += sizes[i];
            prev = Some((g, o.or(prev.and_then(|(_, po)| po))));
        }
    }
    let one = parts.len() == 1;
    let linkage = if one { "internal" } else { "hidden" };
    let mut part_of = vec![0usize; gens.len()];
    for (p, fs) in parts.iter().enumerate() {
        for &i in fs {
            part_of[i] = p;
        }
    }
    // The functions some other partition calls: their typed and early
    // entries are `hidden` too.
    let mut crossing = vec![false; gens.len()];
    for (i, g) in gens.iter().enumerate() {
        for &c in &g.calls {
            if part_of[c as usize] != part_of[i] {
                crossing[c as usize] = true;
            }
        }
    }
    let descs_of =
        |owner: FuncId, n: u32| -> Vec<u32> { gens[owner as usize].descs[n as usize].clone() };
    let mut keys: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut locals: Vec<Local> = Vec::with_capacity(parts.len());
    for (p, fs) in parts.iter().enumerate() {
        let mut out = prelude.clone();
        // The functions of other partitions this one calls (each of its
        // entries: an unused declaration costs nothing).
        let mut foreign: Vec<FuncId> = fs
            .iter()
            .flat_map(|&i| gens[i].calls.iter().copied())
            .filter(|&c| part_of[c as usize] != p)
            .collect();
        foreign.sort_unstable();
        foreign.dedup();
        for &c in &foreign {
            let c = c as usize;
            for d in [Some(funcs[c]), typed_funcs[c], entry_funcs[c]]
                .into_iter()
                .flatten()
            {
                out.push_str(&declare_text(&decls[d as usize]));
            }
        }
        if !foreign.is_empty() {
            out.push('\n');
        }
        let mut base = 8u32;
        let mut meta = String::new();
        for &i in fs {
            let entry_linkage = if crossing[i] { "hidden" } else { "internal" };
            out.push_str(&relocate_meta(&gens[i].text, base, linkage, entry_linkage));
            for m in &gens[i].meta {
                meta.push_str(&relocate_meta(m, base, linkage, "internal"));
                meta.push('\n');
            }
            base += gens[i].nmeta;
        }
        out.push_str(&meta_head);
        out.push_str(&meta);
        locals.push(localize(&out, p, &part_of, &descs_of, one, &mut keys));
    }
    // Each function's names: its partition's key and its number there.
    let mut def_of: Vec<Option<(String, usize)>> = vec![None; gens.len()];
    for (p, loc) in locals.iter().enumerate() {
        for (k, &f) in loc.funcs.iter().enumerate() {
            if part_of[f as usize] == p {
                def_of[f as usize] = Some((loc.key.clone(), k));
            }
        }
    }
    let def_name = |f: usize, sfx: &str| -> String {
        let (key, k) = def_of[f]
            .as_ref()
            .expect("every function is defined in a partition");
        format!("qz_d_{key}_{k}{sfx}")
    };
    // The calls between partitions, for the linker (`Emitted::map`), and
    // the typed entries' names, for backtraces.
    let mut map: Vec<(String, String)> = Vec::new();
    for loc in &locals {
        for &(k, sfx) in &loc.foreign {
            let f = loc.funcs[k] as usize;
            map.push((format!("qz_x_{}_{k}{sfx}", loc.key), def_name(f, sfx)));
        }
    }
    let typed_names: Vec<(String, FuncId)> = (0..gens.len())
        .filter(|&f| typed_funcs[f].is_some())
        .map(|f| (def_name(f, "_t"), f as FuncId))
        .collect();
    let body_names: Vec<String> = (0..gens.len()).map(|f| def_name(f, "")).collect();
    let mut outs: Vec<String> = locals.iter().map(|l| l.text.clone()).collect();
    if one {
        let mut t = String::new();
        tables(&mut t, module, &body_names, platform);
        let at = outs[0].find(META_START).expect("the metadata");
        outs[0].insert_str(at, &t);
    } else {
        // The tables, the blobs and `main`: a partition of their own,
        // last, declaring every function the table names, and defining
        // each partition's ids and descriptors (#1182).
        let mut out = prelude.clone();
        let ptr = ty_str(Ty::Ptr);
        for name in &body_names {
            let _ = writeln!(out, "declare hidden i32 @{name}({ptr}, {ptr}, {ptr})");
        }
        for loc in &locals {
            for (k, &(_, v)) in loc.ids.iter().enumerate() {
                let _ = writeln!(
                    out,
                    "@qz_i_{}_{k} = hidden constant i32 {}, align 4",
                    loc.key, v as i32
                );
            }
            for (k, &(owner, n)) in loc.descs.iter().enumerate() {
                let words = descs_of(owner, n);
                let items: Vec<String> =
                    words.iter().map(|w| format!("i32 {}", *w as i32)).collect();
                let _ = writeln!(
                    out,
                    "@qz_dd_{}_{k} = hidden constant [{} x i32] [{}], align 4",
                    loc.key,
                    items.len(),
                    items.join(", ")
                );
            }
        }
        tables(&mut out, module, &body_names, platform);
        outs.push(out);
    }
    Ok(Emitted {
        parts: outs,
        map,
        typed_names,
    })
}

/// What `emit` makes: the partitions' IR (the tables last, when there are
/// several), the names one partition calls another's functions by, with
/// the names they are defined by (given to the linker: `link`), and each
/// typed entry's name with its function, for backtraces.
pub(crate) struct Emitted {
    pub(crate) parts: Vec<String>,
    pub(crate) map: Vec<(String, String)>,
    pub(crate) typed_names: Vec<(String, FuncId)>,
}

/// Where a partition's metadata starts: what `localize` defines goes
/// before it.
const META_START: &str = "\n!llvm.dbg.cu";

/// The length of `text` with each `marker` counted as 8 bytes, whatever
/// its numbers.
fn stable_len(text: &str) -> usize {
    let mut n = 0;
    let mut rest = text;
    while let Some(at) = rest.find('\x05') {
        let end = rest[at..].find('\x06').expect("a marker's end") + at;
        n += at + 8;
        rest = &rest[end + 1..];
    }
    n + rest.len()
}

/// A partition's text with its markers made local (#1182): its key (the
/// hash of that text, `key`), which names what it defines and declares;
/// the numbers of the world it reads, by their place in its table of ids
/// (`@qz_i_<key>_<k>`); its functions, defined (`qz_d_<key>_<k>`) or of
/// another partition (`qz_x_<key>_<k>`), by their place in `funcs`; its
/// descriptors (`@qz_dd_<key>_<k>`) and data (`@qz_data_<k>`). Nothing in
/// the text depends on how the rest of the program is numbered: a
/// partition whose functions did not change keeps its text.
struct Local {
    text: String,
    key: String,
    ids: Vec<(IdKind, u32)>,
    descs: Vec<(FuncId, u32)>,
    funcs: Vec<FuncId>,
    /// The names of other partitions' functions used, by `k` and suffix.
    foreign: Vec<(usize, &'static str)>,
}

/// The `Local` of partition `p`'s text (`text`, with markers): with
/// `one` (a program of one partition) its ids and descriptors are defined
/// in it, else declared (the tables' partition defines them). `keys`
/// holds the keys of the partitions made so far: two partitions with the
/// same text are told apart by a comment, which keeps each key a function
/// of its text alone.
fn localize(
    text: &str,
    p: usize,
    part_of: &[usize],
    descs_of: &dyn Fn(FuncId, u32) -> Vec<u32>,
    one: bool,
    keys: &mut std::collections::HashSet<String>,
) -> Local {
    // The markers, in order: (start, end, kind, operand).
    let mut marks: Vec<(usize, usize, char, &str)> = Vec::new();
    let mut from = 0;
    while let Some(at) = text[from..].find('\x05') {
        let at = from + at;
        let end = at + text[at..].find('\x06').expect("a marker's end");
        let kind = text[at + 1..].chars().next().expect("a marker's kind");
        marks.push((at, end + 1, kind, &text[at + 1 + kind.len_utf8()..end]));
        from = end + 1;
    }
    let pair = |s: &str| -> (u32, u32) {
        let (a, b) = s.split_once('.').expect("a marker's pair");
        (a.parse().expect("a number"), b.parse().expect("a number"))
    };
    let mut ids: Vec<(IdKind, u32)> = Vec::new();
    let mut id_k: HashMap<(IdKind, u32), usize> = HashMap::new();
    let mut funcs: Vec<FuncId> = Vec::new();
    let mut func_k: HashMap<FuncId, usize> = HashMap::new();
    let mut descs: Vec<(FuncId, u32)> = Vec::new();
    let mut desc_k: HashMap<(FuncId, u32), usize> = HashMap::new();
    let mut data_k: HashMap<(FuncId, u32), usize> = HashMap::new();
    let mut foreign: Vec<(usize, &'static str)> = Vec::new();
    let mut out = String::with_capacity(text.len());
    let mut last = 0;
    for &(at, end, kind, operand) in &marks {
        out.push_str(&text[last..at]);
        last = end;
        match kind {
            'F' | 'T' | 'E' => {
                let f: FuncId = operand.parse().expect("a function id");
                let k = *func_k.entry(f).or_insert_with(|| {
                    funcs.push(f);
                    funcs.len() - 1
                });
                let sfx = match kind {
                    'F' => "",
                    'T' => "_t",
                    _ => "_e",
                };
                if part_of[f as usize] == p {
                    let _ = write!(out, "qz_d_\x07_{k}{sfx}");
                } else {
                    if !foreign.contains(&(k, sfx)) {
                        foreign.push((k, sfx));
                    }
                    let _ = write!(out, "qz_x_\x07_{k}{sfx}");
                }
            }
            'W' => {
                let key = pair(operand);
                let k = *desc_k.entry(key).or_insert_with(|| {
                    descs.push(key);
                    descs.len() - 1
                });
                let _ = write!(out, "qz_dd_\x07_{k}");
            }
            'D' => {
                let key = pair(operand);
                let n = data_k.len();
                let k = *data_k.entry(key).or_insert(n);
                let _ = write!(out, "qz_data_{k}");
            }
            c => {
                let kind = IdKind::from_letter(c).expect("a marker's kind");
                let id: u32 = operand.parse().expect("an id");
                let k = *id_k.entry((kind, id)).or_insert_with(|| {
                    ids.push((kind, id));
                    ids.len() - 1
                });
                let _ = write!(out, "@qz_i_\x07_{k}");
            }
        }
    }
    out.push_str(&text[last..]);
    // What the partition reads: defined here in a program of one
    // partition (each id then folds into the code), else declared.
    let mut globals = String::new();
    for (k, &(_, v)) in ids.iter().enumerate() {
        if one {
            let _ = writeln!(
                globals,
                "@qz_i_\x07_{k} = internal constant i32 {}, align 4",
                v as i32
            );
        } else {
            let _ = writeln!(
                globals,
                "@qz_i_\x07_{k} = external hidden constant i32, align 4"
            );
        }
    }
    for (k, &(owner, d)) in descs.iter().enumerate() {
        let words = descs_of(owner, d);
        if one {
            let items: Vec<String> = words.iter().map(|w| format!("i32 {}", *w as i32)).collect();
            let _ = writeln!(
                globals,
                "@qz_dd_\x07_{k} = private unnamed_addr constant [{} x i32] [{}], align 4",
                words.len(),
                items.join(", ")
            );
        } else {
            let _ = writeln!(
                globals,
                "@qz_dd_\x07_{k} = external hidden constant [{} x i32], align 4",
                words.len()
            );
        }
    }
    if !globals.is_empty() {
        let at = out.find(META_START).expect("the metadata");
        out.insert_str(at, &format!("\n{globals}"));
    }
    // The key: the hash of the text with `\x07` for itself.
    let mut copy = 0;
    let key = loop {
        use sha2::Digest as _;
        let digest = sha2::Sha256::digest(out.as_bytes());
        let key: String = digest[..8].iter().map(|b| format!("{b:02x}")).collect();
        if keys.insert(key.clone()) {
            break key;
        }
        copy += 1;
        let _ = writeln!(out, "; copy {copy}");
    };
    Local {
        text: out.replace('\x07', &key),
        key,
        ids,
        descs,
        funcs,
        foreign,
    }
}

/// The IR of one partition's functions above which a program is split
/// (#786): about 2 MB, a clang process's work of 0.15 s at `-O0` and 1 s
/// at `-O2` on the machine of tmp/plan-786.md.
const PARTITION_BYTES: usize = 2_000_000;

/// The partition size `emit` cuts at: `PARTITION_BYTES`, or
/// `QUARZ_BUILD_PARTITION_BYTES` (for tests and measurements: a small value
/// splits even a small program at every method).
fn partition_bytes() -> usize {
    std::env::var("QUARZ_BUILD_PARTITION_BYTES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(PARTITION_BYTES)
}

/// The serialized program, the natives' and the compiled bodies' tables and
/// `main`, appended to `out` (`declared`: the bodies are declared, in a
/// partition of their own).
fn tables(out: &mut String, module: &Module, body_names: &[String], platform: Platform) {
    let ptr = ty_str(Ty::Ptr);
    // The serialized program (the functions without their bodies, which
    // the machine code replaces) and the table of compiled bodies.
    let mut kept = quarz_ir::Image {
        world: module.world.clone(),
        functions: module
            .functions
            .iter()
            .map(|f| f.clone().split().0)
            .collect(),
        units: module.units.clone(),
    };
    // The methods apart, decoded when first needed, with what the runtime
    // derives from them, and the tables of the natives they use (by their
    // symbols: the compiler links the same runtime crate), so that the
    // linker leaves the others out.
    let methods = std::mem::take(&mut kept.world.methods);
    let symbols = quarz_vm::natives::symbols();
    let mut positions: [quarz_ir::HashMap<&str, u32>; 3] = Default::default();
    let mut tables: [Vec<&'static str>; 3] = Default::default();
    // (A cog's native is bound to its module's entry, never to a
    // standard native of its key: `native_ext::bind`, #677.)
    for key in methods
        .iter()
        .filter(|m| m.ext.is_none())
        .filter_map(|m| m.native_key.as_deref())
    {
        for k in 0..3 {
            let Some(&sym) = symbols[k].get(key) else {
                continue;
            };
            if positions[k].contains_key(key) {
                continue;
            }
            let at = match tables[k].iter().position(|s| *s == sym) {
                Some(at) => at,
                None => {
                    tables[k].push(sym);
                    tables[k].len() - 1
                }
            };
            positions[k].insert(key, at as u32);
        }
    }
    let method_bytes = quarz_vm::methods::encode(&methods, &positions);
    // `@"qzn.Array#size"`: the natives' symbols, quoted.
    let quoted = |sym: &str| -> String {
        let mut q = String::from("@\"");
        for b in sym.bytes() {
            if b == b'"' || b == b'\\' || !(0x20..0x7f).contains(&b) {
                let _ = write!(q, "\\{b:02X}");
            } else {
                q.push(b as char);
            }
        }
        q.push('"');
        q
    };
    let all_natives: Vec<&str> = tables.iter().flatten().copied().collect();
    for sym in &all_natives {
        let _ = writeln!(out, "declare void {}()", quoted(sym));
    }
    let native_entries: Vec<String> = all_natives
        .iter()
        .map(|sym| format!("ptr {}", quoted(sym)))
        .collect();
    let _ = writeln!(
        out,
        "@qz_natives = internal constant [{} x {ptr}] [{}], align 8",
        native_entries.len(),
        native_entries.join(", ")
    );
    let _ = writeln!(
        out,
        "@qz_natives_len = internal constant [3 x i64] [i64 {}, i64 {}, i64 {}], align 8",
        tables[0].len(),
        tables[1].len(),
        tables[2].len()
    );
    // The cogs that bring native code: each one's name and init
    // (`qz_cog_init_<cog>`, in its archive), which `qz_main` registers
    // (`native_ext::register`) before the program runs.
    let mut cog_entries = Vec::new();
    for (i, cog) in kept.world.native_cogs.iter().enumerate() {
        let init = quarz_ext::sys::init_symbol(&cog.name);
        let _ = writeln!(out, "declare {ptr} @{init}({ptr})");
        let name = cog.name.as_bytes();
        let mut lit = String::new();
        for b in name {
            let _ = write!(lit, "\\{b:02X}");
        }
        let _ = writeln!(
            out,
            "@qz_cog_name_{i} = private constant [{} x i8] c\"{lit}\", align 1",
            name.len()
        );
        let name_ptr = format!("ptr @qz_cog_name_{i}");
        let init_ptr = format!("ptr @{init}");
        cog_entries.push(format!(
            "{{ {ptr}, i64, {ptr} }} {{ {name_ptr}, i64 {}, {init_ptr} }}",
            name.len()
        ));
    }
    let _ = writeln!(
        out,
        "@qz_cogs = internal constant [{} x {{ {ptr}, i64, {ptr} }}] [{}], align 8",
        cog_entries.len(),
        cog_entries.join(", ")
    );
    let cogs_ptr = "ptr @qz_cogs".to_string();
    let n_cogs = cog_entries.len();
    let bytes = quarz_ir::encode_image(&kept);
    let mut blob = String::with_capacity(bytes.len() * 4);
    for byte in &bytes {
        let _ = write!(blob, "\\{byte:02X}");
    }
    let _ = writeln!(
        out,
        "@qz_module_blob = internal constant [{} x i8] c\"{blob}\", align 8",
        bytes.len()
    );
    let mut mblob = String::with_capacity(method_bytes.len() * 4);
    for byte in &method_bytes {
        let _ = write!(mblob, "\\{byte:02X}");
    }
    let _ = writeln!(
        out,
        "@qz_methods_blob = internal constant [{} x i8] c\"{mblob}\", align 8",
        method_bytes.len()
    );
    let n = module.functions.len();
    let entries: Vec<String> = (0..n)
        .map(|i| {
            let name = &body_names[i];
            format!("ptr @{name}")
        })
        .collect();
    let _ = writeln!(
        out,
        "@qz_fn_table = internal constant [{n} x {ptr}] [{}], align 8",
        entries.join(", ")
    );
    // main(argc, argv) -> qz_main(blob, len, methods, len, table, n,
    // natives, natives_len, cogs, n_cogs, argc, argv, layout, vec_layout,
    // flags): `QZ_MAIN_PARAMS`.
    let methods_ptr = "ptr @qz_methods_blob".to_string();
    let blob_ptr = "ptr @qz_module_blob".to_string();
    let table_ptr = "ptr @qz_fn_table".to_string();
    let (natives_ptr, natives_len_ptr) = (
        "ptr @qz_natives".to_string(),
        "ptr @qz_natives_len".to_string(),
    );
    let args: [String; QZ_MAIN_PARAMS.len()] = [
        blob_ptr,
        format!("i64 {}", bytes.len()),
        methods_ptr,
        format!("i64 {}", method_bytes.len()),
        table_ptr,
        format!("i64 {n}"),
        natives_ptr,
        natives_len_ptr,
        cogs_ptr,
        format!("i64 {n_cogs}"),
        "i32 %argc".to_string(),
        format!("{ptr} %argv"),
        format!("i64 {}", L::SIGNATURE as i64),
        format!(
            "i64 {}",
            L::vec_layout_packed_at(platform_ptr_bytes(platform) as usize) as i64
        ),
        // Bit 0: compiled frames are found by the native unwinder, where
        // typed entries push no activation (`lazy_act`); not on wasm.
        // Bit 1: built at -O1 or above, whose frames fit a smaller
        // Asyncify buffer (wasm, #1727: measured at -O1, -O2 and -O3;
        // -O0's need several times more).
        format!(
            "i64 {}",
            u8::from(!platform.is_wasm()) | (u8::from(opt_level().is_ok_and(|o| o != "-O0")) << 1)
        ),
    ];
    if platform.is_reactor() {
        // A reactor (`--js`): `quarz_start()`, which the glue calls, starts
        // the program by `qz_start`, `qz_main`'s parameters but `argc` and
        // `argv` (the arguments are WASI's), and returns `quarz_run`'s
        // result.
        let start: Vec<&String> = args
            .iter()
            .enumerate()
            .filter(|&(k, _)| k != QZ_MAIN_ARGC && k != QZ_MAIN_ARGC + 1)
            .map(|(_, a)| a)
            .collect();
        let types: Vec<&str> = QZ_MAIN_PARAMS
            .iter()
            .enumerate()
            .filter(|&(k, _)| k != QZ_MAIN_ARGC && k != QZ_MAIN_ARGC + 1)
            .map(|(_, t)| ty_str(*t))
            .collect();
        let _ = writeln!(
            out,
            "declare i64 @qz_start({})\ndefine i64 @quarz_start() {{\n  %r = call i64 @qz_start({})\n  ret i64 %r\n}}",
            types.join(", "),
            start.iter().map(|a| a.as_str()).collect::<Vec<_>>().join(", ")
        );
        return;
    }
    // (WASI's libc calls `main(argc, argv)` by this name, as clang names
    // a C `main` with parameters there.)
    let main = if platform.is_wasm() {
        "__main_argc_argv"
    } else {
        "main"
    };
    let _ = writeln!(
        out,
        "define i32 @{main}(i32 %argc, {ptr} %argv) {{\n  %code = call i32 @qz_main({})\n  ret i32 %code\n}}",
        args.join(", ")
    );
}
