//! What code generation needs from a backend: the instructions of one
//! function, in SSA form with block parameters (which the LLVM backend
//! turns into phis). The generator in `gen` is written against this
//! trait, which `llvm` implements.

/// A machine type. `Ptr` is an address (a pointer for LLVM, so that its
/// alias analysis sees through the register file and the activation).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ty {
    I8,
    I32,
    I64,
    F64,
    Ptr,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IntCC {
    Equal,
    NotEqual,
    SignedLessThan,
    SignedLessThanOrEqual,
    SignedGreaterThan,
    SignedGreaterThanOrEqual,
    UnsignedLessThan,
    UnsignedGreaterThan,
    UnsignedGreaterThanOrEqual,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FloatCC {
    Equal,
    NotEqual,
    LessThan,
    LessThanOrEqual,
    GreaterThan,
    GreaterThanOrEqual,
}

/// What a number of the program's world names: a function, a method, a
/// class, a constant of the program or a source file. Code takes these
/// through `Builder::world_id`, never as constants: adding a class or a
/// function renumbers those after it, and a partition whose own code did
/// not change must keep its text (#1182).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IdKind {
    Func,
    Method,
    Class,
    Const,
    File,
}

impl IdKind {
    /// The letter of the kind in a marker of the IR text.
    pub fn letter(self) -> char {
        match self {
            IdKind::Func => 'f',
            IdKind::Method => 'm',
            IdKind::Class => 'c',
            IdKind::Const => 'k',
            IdKind::File => 's',
        }
    }

    pub fn from_letter(c: char) -> Option<IdKind> {
        Some(match c {
            'f' => IdKind::Func,
            'm' => IdKind::Method,
            'c' => IdKind::Class,
            'k' => IdKind::Const,
            's' => IdKind::File,
            _ => return None,
        })
    }
}

/// The instruction builder of one function. Blocks take parameters;
/// variables are mutable locals the backend turns into SSA values.
pub trait Builder {
    type Value: Copy + std::fmt::Debug;
    type Block: Copy + PartialEq + std::fmt::Debug;
    type Var: Copy;
    /// A callable: a runtime function or a compiled body.
    type Func: Copy;
    /// The signature of an indirect call.
    type Sig: Copy;

    /// The entry block, with the function's parameters as its values.
    fn entry_block(&mut self) -> (Self::Block, Vec<Self::Value>);
    fn create_block(&mut self) -> Self::Block;
    fn switch_to_block(&mut self, block: Self::Block);
    fn append_block_param(&mut self, block: Self::Block, ty: Ty) -> Self::Value;
    fn block_params(&self, block: Self::Block) -> Vec<Self::Value>;

    fn declare_var(&mut self, ty: Ty) -> Self::Var;
    fn def_var(&mut self, var: Self::Var, v: Self::Value);
    fn use_var(&mut self, var: Self::Var) -> Self::Value;

    /// The address of `size` bytes of this frame, aligned to
    /// `2^align_log2`.
    fn stack_slot(&mut self, size: u32, align_log2: u8) -> Self::Value;
    /// The native stack pointer.
    fn get_stack_pointer(&mut self) -> Self::Value;

    fn iconst(&mut self, ty: Ty, v: i64) -> Self::Value;
    fn f64const(&mut self, v: f64) -> Self::Value;

    fn iadd(&mut self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn isub(&mut self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn imul(&mut self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn smulhi(&mut self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn sdiv(&mut self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn srem(&mut self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn band(&mut self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn bor(&mut self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn bxor(&mut self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn bnot(&mut self, a: Self::Value) -> Self::Value;
    fn iadd_imm(&mut self, a: Self::Value, imm: i64) -> Self::Value;
    fn imul_imm(&mut self, a: Self::Value, imm: i64) -> Self::Value;
    fn ishl_imm(&mut self, a: Self::Value, imm: i64) -> Self::Value;
    fn sshr_imm(&mut self, a: Self::Value, imm: i64) -> Self::Value;
    /// `a << b` and `a >> b` (arithmetic) by a count the caller has
    /// clamped to 0..63: a count out of that range is poison in LLVM.
    fn ishl(&mut self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn sshr(&mut self, a: Self::Value, b: Self::Value) -> Self::Value;
    /// `(result, overflowed)`.
    fn sadd_overflow(&mut self, a: Self::Value, b: Self::Value) -> (Self::Value, Self::Value);
    fn ssub_overflow(&mut self, a: Self::Value, b: Self::Value) -> (Self::Value, Self::Value);
    fn smul_overflow(&mut self, a: Self::Value, b: Self::Value) -> (Self::Value, Self::Value);

    /// Comparisons produce an `I8` (0 or 1).
    fn icmp(&mut self, cc: IntCC, a: Self::Value, b: Self::Value) -> Self::Value;
    fn icmp_imm(&mut self, cc: IntCC, a: Self::Value, imm: i64) -> Self::Value;
    fn fcmp(&mut self, cc: FloatCC, a: Self::Value, b: Self::Value) -> Self::Value;

    fn fadd(&mut self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn fsub(&mut self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn fmul(&mut self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn fdiv(&mut self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn fcvt_from_sint(&mut self, a: Self::Value) -> Self::Value;
    /// An `F64` rounded to binary32 (to nearest, ties to even), its bits
    /// zero-extended to an `I64`; a NaN's are not specified (the caller
    /// makes a NaN's itself).
    fn f64_to_f32_bits(&mut self, a: Self::Value) -> Self::Value;
    /// The low 32 bits of an `I64` as a binary32, widened exactly to an
    /// `F64`; a NaN's payload is not specified (as above).
    fn f32_bits_to_f64(&mut self, a: Self::Value) -> Self::Value;

    /// Reinterpret the bits (`I64` <-> `F64`).
    fn bitcast(&mut self, ty: Ty, a: Self::Value) -> Self::Value;
    fn uextend(&mut self, ty: Ty, a: Self::Value) -> Self::Value;
    fn ireduce(&mut self, ty: Ty, a: Self::Value) -> Self::Value;
    fn select(&mut self, c: Self::Value, a: Self::Value, b: Self::Value) -> Self::Value;

    fn load(&mut self, ty: Ty, p: Self::Value, off: i32) -> Self::Value;
    /// A byte, zero-extended to `I64`.
    fn uload8(&mut self, p: Self::Value, off: i32) -> Self::Value;
    /// A 32-bit word, zero-extended to `I64`.
    fn uload32(&mut self, p: Self::Value, off: i32) -> Self::Value;
    /// A load another thread may store to at once (an atomic load with no
    /// ordering): a site's cell the runtime writes (`data_cell`).
    fn load_relaxed(&mut self, ty: Ty, p: Self::Value, off: i32) -> Self::Value;
    /// A load that sees what another thread wrote before its `Release`
    /// store of this word (an atomic `acquire` load): a constant's
    /// published value (`quarz_vm::interp::Program::const_ready`).
    fn load_acquire(&mut self, ty: Ty, p: Self::Value, off: i32) -> Self::Value;
    fn store(&mut self, v: Self::Value, p: Self::Value, off: i32);

    fn jump(&mut self, block: Self::Block, args: &[Self::Value]);
    fn brif(
        &mut self,
        c: Self::Value,
        then: Self::Block,
        then_args: &[Self::Value],
        els: Self::Block,
        els_args: &[Self::Value],
    );
    fn return_(&mut self, vals: &[Self::Value]);
    /// `call` of a function without a result, which the optimizer does not
    /// merge with the same call elsewhere: merged, it would have line 0
    /// (`set_line`), and a backtrace taken inside would say so. (For a
    /// frame the native unwinder reports, so native targets only: clang
    /// still merges such calls on wasm.)
    fn call_unmerged(&mut self, f: Self::Func, args: &[Self::Value]);
    /// Mark `block` as rarely run (an error, an unwinding or a stack
    /// overflow), so that the code generator lays the hot path out and
    /// allocates its registers first.
    fn set_cold(&mut self, block: Self::Block);
    /// The block being filled.
    fn current_block(&self) -> Self::Block;

    /// Call, returning the results.
    fn call(&mut self, f: Self::Func, args: &[Self::Value]) -> Vec<Self::Value>;
    fn call_indirect(
        &mut self,
        sig: Self::Sig,
        callee: Self::Value,
        args: &[Self::Value],
    ) -> Vec<Self::Value>;

    /// The source line of what is emitted next, for backtraces that walk
    /// the native stack (a backend without them ignores it).
    fn set_line(&mut self, _line: u32) {}

    /// The `i32` value of `id`, a number of kind `kind` of the program's
    /// world (`u32::MAX`, "none", is a constant).
    fn world_id(&mut self, kind: IdKind, id: u32) -> Self::Value;

    /// The address of `words`, constant data of the executable (null
    /// when there are none). The words may hold numbers of the world
    /// (`IdKind`): the data is kept outside the function's partition.
    fn data_words(&mut self, words: &[u32]) -> Self::Value;
    /// The address of `bytes`, constant data (null when empty).
    fn data_bytes(&mut self, bytes: &[u8]) -> Self::Value;
    /// The address of a pointer-sized variable of the executable, null
    /// at start (what the runtime keeps for one site).
    fn data_cell(&mut self) -> Self::Value;
}
