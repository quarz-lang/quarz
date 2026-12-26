//! `verify::released_at_exits` on small programs.
use super::*;
use quarz_syntax::{parse, parse_with_bases};
use quarz_types::load::unit_base;
use quarz_types::{check, PRELUDE_SOURCE};

const SRC: &str = r#"class Res
  @name: String
  def initialize(@name: String); end
  def name -> String = @name
  def deinitialize
    print " ~#{@name}"
  end
end
class K
  def holding(l: Res, &blk: () -> Int) -> Int
    yield
  end
  def run(&blk: () -> Int) -> Int
    yield
  end
  def mk(s: String) -> Array[Res]
    [Res.new(s + "0"), Res.new(s + "1")]
  end
  def made(s: String, &blk: (Int) -> Int) -> Int
    mk(s).each { |x| yield 1 }
    yield 2
  end
end
def loop_array(k: K, n: Int) -> Int
  [Res.new("e")].each do |x|
    k.run { return 5 } if n == 1
  end
  0
end
def loop_variable(k: K, n: Int) -> Int
  xs = [Res.new("e")]
  xs.each do |x|
    k.run { return 5 } if n == 1
  end
  0
end
def return_under_rescue(k: K, n: Int) -> Int
  [1].map do |x|
    w = Res.new("w")
    begin
      k.run { return 7 + x } if n == 1
    rescue ArgumentError
      print w.name
    end
    x
  end
  0
end
def return_under_ensure(k: K, n: Int) -> Int
  [1].map do |x|
    w = Res.new("w")
    begin
      k.run { return 7 + x } if n == 1
    ensure
      print w.name
    end
    x
  end
  0
end
def return_in_clause(k: K, n: Int) -> Int
  [1].map do |x|
    w = Res.new("w")
    begin
      begin
        risky(n == 1)
      rescue => e
        k.run { return 7 + x }
      end
    ensure
      print " ensure"
    end
    x
  end
  0
end
def return_beside_variable(k: K, n: Int) -> Int
  w = Res.new("w")
  k.run { return 5 } if n == 1
  0
end
def two_exits(c: Bool) -> Int
  r = Res.new("r")
  return 1 if c
  print r.name
  2
end
def reassigned(c: Bool) -> Int
  r = Res.new("a")
  r = Res.new("b") if c
  print r.name
  2
end
def passed_on -> Res
  r = Res.new("a")
  r
end
def pass_variable(n: Int) -> Int
  t = 0
  [1, 2].each do |x|
    w = Res.new("w")
    t += x + w.name.size
  end
  t
end
def copied_return(k: K, n: Int) -> Int
  k.holding(Res.new("arg")) { print " in#{n + 1}"; return 7 }
  0
end
def copied_break(k: K, n: Int) -> Int
  v = k.holding(Res.new("arg")) { print " in#{n + 1}"; break 7 }
  print " after"
  v
end
def jump_at_first_yield(k: K) -> Int
  k.made("m") { |i| print " body#{i}"; return 7 }
end
def jump_at_second_yield(k: K) -> Int
  v = k.made("m") { |i| print " body#{i}"; break 7 if i == 2; i }
  print " after"
  v
end
def copied_return_under_ensure(k: K, n: Int) -> Int
  [1].map do |x|
    begin
      k.holding(Res.new("arg")) { print " in#{n + 1}"; return 7 + x }
    ensure
      print " ensure"
    end
  end
  0
end
def jump_past_inner_ensure(k: K, n: Int) -> Int
  [1].map do |x|
    k.run { x }
    begin
      return 7 + x
    ensure
      begin
        begin
          w = Res.new("w")
          raise "x"
        ensure
          print " inner"
        end
      rescue => e
        print " rescued"
      end
    end
  end
  0
end
def each2(&blk: (Int) -> Nil) -> Nil
  yield 1
  nil
end
def run2(&blk: (Int) -> Nil) -> Nil
  each2(&blk)
end
def jump_under_rescue(n: Int) -> Int
  run2 do |x|
    b = Res.new("b")
    begin
      begin
        return x
      ensure
        print " ensure"
      end
    rescue => e
      print " rescued"
    end
    nil
  end
  0
end
def retried_under_rescue(n: Int) -> Int
  j = 0
  run2 do |x|
    begin
      begin
        j += 1
        risky(j < 2)
        return x
      ensure
        print " ensure"
      end
    rescue => e
      retry
    end
    nil
  end
  0
end
def take(r: Res, n: Int) -> Int = n + r.name.size
def pending_argument(n: Int) -> Int
  run2 do |x|
    take(Res.new("t"), begin
        return x
      ensure
        print " ensure"
      end)
    nil
  end
  0
end
class Plain
  @n: Int
  def initialize(@n: Int); end
  def with(m: Int) -> Plain = self
end
class P2
  def run(&blk: () -> Int) -> Int
    yield
  end
  def two(a: Object, b: Int) -> Int = b + 1
  def pickr(a: Res, b: Int) -> Res = a
end
def pending_receiver(k: P2, n: Int) -> Int
  v = Plain.new(1).with(k.run { return 5 if n == 1; 6 })
  3
end
def pending_res(k: P2, n: Int) -> Int
  k.two(Res.new("t"), k.run { return 5 if n == 1; 6 })
end
def pending_string(k: P2, n: Int) -> Int
  k.two("s#{n}", k.run { return 5 if n == 1; 6 })
end
def pending_chain(k: P2, n: Int) -> Int
  v = k.pickr(k.pickr(Res.new("c"), 1), k.run { return 5 if n == 1; 6 })
  print v.name
  3
end
def pending_under_ensure(k: P2, n: Int) -> Int
  [1, 2].map do |i|
    w = Res.new("w")
    begin
      k.two(Res.new("t"), k.run { return 5 if i == n; 6 })
    ensure
      print " ens"
    end
    i
  end
  0
end
def shared(r: Res) -> Int = r.name.size
def lends(n: Int) -> Int
  r = Res.new("lent")
  shared(r) + shared(r) + n
end
def written_in_ensure(n: Int) -> Int
  [1].each do |i|
    j = 0
    while j < n
      begin
        j += 1
      ensure
        return 5 if j == 2
        t = Res.new("t")
      end
    end
  end
  0
end
def jump_past_inner_rescue(k: K, n: Int) -> Int
  [1].map do |x|
    k.run { x }
    v = Res.new("v")
    begin
      return 7 + x
    ensure
      begin
        w = Res.new("w")
        risky(n == 0)
        return 3
      rescue => e
        print " rescued"
      end
    end
  end
  0
end
def elements(rs: Array[Res], n: Int) -> Int
  rs.each do |r|
    return 1 if r.name.size == n
  end
  0
end
def risky(c: Bool) -> Int
  raise "boom" if c
  1
end
def in_rescue(c: Bool) -> Int
  begin
    x = Res.new("x")
    risky(c)
  rescue => e
    y = Res.new("y")
    print " rescued"
    return 1
  end
  print " tail #{x.name}"
  0
end
def reassigned_under_begin(c: Bool) -> Int
  x = Res.new("first")
  print " start #{x.name}"
  begin
    x = Res.new("second") if c
    risky(c)
  rescue => e
    print " rescued"
    return 1
  end
  print " tail"
  0
end
def jump_from_rescue(k: K, n: Int) -> Int
  [1].map do |x|
    k.run { x }
    w = Res.new("blockvar")
    begin
      begin
        risky(n == 1)
      rescue => e
        print " in#{n + 1}"
        return 7 + x
      end
    ensure
      print " ensure"
    end
  end
  0
end
def strings_early(c: Bool, also: Array[String] = []) -> Bool
  return false if c
  also.each do |s|
    return true if s.size == 3
  end
  false
end
def strings(also: Array[String] = []) -> Bool
  also.each do |s|
    return true if s.size == 3
  end
  false
end
def mk_or(c: Bool) -> Array[String] | Res = c ? ["a", "b"] : Res.new("u")
def narrowed(c: Bool) -> Int
  xs = mk_or(c)
  return 7 if xs.is_a?(Res)
  t = 0
  xs.each { |x| t += x.size }
  t
end
def maybe(c: Bool) -> Res? = c ? Res.new("m") : nil
def falsy(c: Bool) -> Int
  r = maybe(c)
  return 0 unless r
  print r.name
  1
end
def first_of(xs: Array[Res]) -> Res? = xs.size > 5 ? xs[0] : nil
def or_return(xs: Array[Res]) -> Res
  kept = Res.new("kept")
  row = first_of(xs) || return kept
  print " not here"
  row
end
def mixed(also: Array[String | Regexp] = []) -> Bool
  also.each do |s|
    return true if s.is_a?(String)
  end
  false
end
k = K.new
rs: Array[Result[Res, String]] = [Result.ok(Res.new("ok"))]
p Result.all(rs).ok?, or_return([Res.new("o")]).name, mixed
p in_rescue(true), reassigned_under_begin(true), jump_from_rescue(k, 1), strings_early(true)
p two_exits(true), reassigned(true), passed_on.name, pass_variable(1)
p copied_return(k, 1), copied_break(k, 1), copied_return_under_ensure(k, 1)
p jump_at_first_yield(k), jump_at_second_yield(k)
p jump_past_inner_rescue(k, 0), written_in_ensure(3), lends(1), jump_past_inner_ensure(k, 0), jump_under_rescue(1)
p retried_under_rescue(1), pending_argument(1)
p loop_array(k, 1), loop_variable(k, 1), return_under_rescue(k, 1), return_beside_variable(k, 1)
p return_under_ensure(k, 1), return_in_clause(k, 1)
p elements([Res.new("e")], 1), strings(["abc"]), strings, narrowed(true), falsy(true)
"#;

struct Staged {
    functions: Vec<Function>,
    world: std::sync::Arc<quarz_ir::RtWorld>,
    observable: Vec<bool>,
}

impl Staged {
    fn tables(&self) -> inline::Tables<'_> {
        inline::Tables {
            methods: &self.world.methods,
            classes: &self.world.classes,
            observable: &self.observable,
        }
    }
    fn f(&self, name: &str) -> &Function {
        (self.functions.iter())
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("no function {name}"))
    }
}

/// `SRC` where the rule reads it: lowered and through copy propagation.
fn staged() -> Staged {
    let prelude = parse(PRELUDE_SOURCE);
    let base = unit_base(0);
    let parsed = parse_with_bases(SRC, base, base);
    let (checked, diags) = check(&prelude.program, &parsed.program);
    assert!(diags.iter().all(|(_, d)| !d.is_error()), "{diags:?}");
    let checked = checked.expect("checked");
    let max_file = checked.units.iter().map(|u| u.file).max().unwrap_or(0);
    let files = (0..=max_file)
        .map(|_| SourceFile::new(String::new(), ""))
        .collect();
    let inputs: Vec<UnitInput> = checked
        .units
        .iter()
        .map(|u| UnitInput {
            file: u.file,
            name: u.name.clone(),
            main_class: u.main_class,
            body: &u.body,
            repl: false,
        })
        .collect();
    let mut lw = Lowerer::new();
    lw.quoted_once = true;
    let delta = lw.lower(&checked.world, &checked.output, &inputs, files);
    let mut functions = std::mem::take(&mut lw.done);
    functions.extend(delta.functions);
    cha::rewrite(&mut functions, &delta.world);
    devirt::devirtualize(&mut functions, &delta.world);
    devirt::negate_eq(&mut functions, &delta.world);
    let observable = observable::observable_classes(&checked.world, &delta.world);
    inline::inline_calls(
        &mut functions,
        &delta.world.methods,
        &delta.world.classes,
        &observable,
        2,
    );
    demote::demote_frames(&mut functions);
    sroa::scalar_replace(&mut functions, &delta.world.methods, &delta.world.classes);
    copyprop::propagate_copies(&mut functions);
    Staged {
        functions,
        world: delta.world,
        observable: observable.classes,
    }
}

/// What the rule says of `f` with one block's `Release`s of one watched
/// register taken out, and with each made a `ClearRegs`.
struct Dropped {
    /// The block the releases were in.
    from: usize,
    reg: Reg,
    /// The blocks the rule then reports, for each change.
    removed: Vec<BlockId>,
    cleared: Vec<BlockId>,
}

fn dropped(s: &Staged, f: &Function) -> Vec<Dropped> {
    let t = s.tables();
    let watched = verify::watched(f, &t);
    let at = |g: &Function| -> Vec<BlockId> {
        (verify::released_at_exits(g, &t).iter())
            .map(|v| v.block)
            .collect()
    };
    assert_eq!(at(f), [], "{}: reported as lowered", f.name);
    let mut out = Vec::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        let mut regs: Vec<Reg> = (b.insts.iter())
            .filter_map(|i| match i {
                Inst::Release { src } if watched[*src as usize] => Some(*src),
                _ => None,
            })
            .collect();
        regs.dedup();
        for reg in regs {
            let named = |i: &Inst| matches!(i, Inst::Release { src } if *src == reg);
            let mut removed = f.clone();
            removed.blocks[bi].insts.retain(|i| !named(i));
            let mut cleared = f.clone();
            for i in (cleared.blocks[bi].insts.iter_mut()).filter(|i| named(i)) {
                *i = Inst::ClearRegs {
                    from: reg,
                    to: reg + 1,
                };
            }
            out.push(Dropped {
                from: bi,
                reg,
                removed: at(&removed),
                cleared: at(&cleared),
            });
        }
    }
    out
}

fn exits(f: &Function, by: impl Fn(&Term) -> bool) -> Vec<usize> {
    (0..f.blocks.len())
        .filter(|b| by(&f.blocks[*b].term))
        .collect()
}

#[test]
fn what_the_lowering_makes_is_accepted() {
    let s = staged();
    let t = s.tables();
    for f in &s.functions {
        let found = verify::released_at_exits(f, &t);
        let what: Vec<&String> = found.iter().map(|v| &v.what).collect();
        assert!(what.is_empty(), "{}: {what:?}", f.name);
    }
    // (Among them the shapes where a register holds nothing on a road
    // with no `Release` of it: the left side of `|| return`, nil there,
    // and the field a pattern did not find.)
    let by_name = (s.f("block in Result.all").blocks.iter())
        .flat_map(|b| &b.insts)
        .filter(|i| matches!(i, Inst::FieldGetByName { .. }))
        .count();
    assert!(by_name > 0);
    s.f("main#or_return");
}

#[test]
fn a_variable_is_released_at_each_exit() {
    let s = staged();
    // Each `Return` has the variable's `Release`; without it, or with a
    // clear in its place, that exit is reported.
    let f = s.f("main#two_exits");
    let d = dropped(&s, f);
    let returns = exits(f, |t| matches!(t, Term::Return(_)));
    assert_eq!(returns.len(), 2);
    assert_eq!(d.len(), 2);
    for x in &d {
        assert!(returns.contains(&x.from));
        assert_eq!(x.removed, [x.from as BlockId]);
        assert_eq!(x.cleared, [x.from as BlockId]);
    }
    // A variable given back: the one release it has is needed.
    let d = dropped(&s, s.f("main#passed_on"));
    assert!(d.iter().all(|x| !x.removed.is_empty()) && !d.is_empty());
    // The release of a reassigned variable's last value, and of a pass's
    // variable (reported at the method's end, which the loop leads to).
    for name in ["main#reassigned", "main#pass_variable", "main#falsy"] {
        let d = dropped(&s, s.f(name));
        assert!(d.iter().any(|x| !x.removed.is_empty()), "{name}");
    }
}

#[test]
fn a_copied_return_releases_what_the_callee_holds() {
    let s = staged();
    // #2117: the copied `return` is a `Return` of the caller, which
    // releases the callee's parameter beside the caller's own variable.
    let f = s.f("main#copied_return");
    let d = dropped(&s, f);
    let at_one: Vec<&Dropped> = (d.iter())
        .filter(|x| x.removed == [x.from as BlockId])
        .collect();
    assert_eq!(at_one.len(), 2, "the caller's and the callee's");
    assert_eq!(at_one[0].from, at_one[1].from);
    assert!(matches!(f.blocks[at_one[0].from].term, Term::Return(_)));
    assert!(at_one.iter().all(|x| x.cleared == x.removed));
}

#[test]
fn a_copied_return_under_the_blocks_ensure_is_checked_after_it() {
    let s = staged();
    // The copied `return` is a `ReturnOut` that the block's `ensure`
    // takes: what it left held is reported where the handler passes the
    // jump on. (The block holds nothing the rule watches at the call,
    // or the call would stay one: `held_at_returns`.)
    let f = s.f("block in main#copied_return_under_ensure");
    let d = dropped(&s, f);
    let resumes = exits(f, |t| matches!(t, Term::Resume(_)));
    let found = d.iter().any(|x| {
        let b = &f.blocks[x.from];
        matches!(b.term, Term::ReturnOut(_))
            && quarz_ir::flow_handler(&f.blocks, b).is_some()
            && x.removed.len() == 1
            && resumes.contains(&(x.removed[0] as usize))
            && x.cleared == x.removed
    });
    assert!(found, "no release before the jump that the rule asks for");
}

#[test]
fn a_jump_from_a_rescue_clause_brings_what_the_exception_left() {
    let s = staged();
    // The copied `return` is in a `rescue` clause under the block's
    // `ensure`: the block's variable, held on the exception's road, is
    // still asked for where the `ensure` passes the jump on.
    let f = s.f("block in main#jump_from_rescue");
    let d = dropped(&s, f);
    // (The block's variable, the clause's exception and the block's
    // parameter at least: each release at that `Resume` is asked for.)
    let found = exits(f, |t| matches!(t, Term::Resume(_)))
        .into_iter()
        .any(|b| {
            let here: Vec<&Dropped> = d.iter().filter(|x| x.from == b).collect();
            here.len() >= 3 && here.iter().all(|x| x.removed == [b as BlockId])
        });
    assert!(found);
}

#[test]
fn a_pass_variable_an_ensure_body_writes_is_released_at_an_earlier_jump() {
    let s = staged();
    // #2137: the `return` is written before the variable's first use and
    // taken in a later round. Its `Release` at that `Return` is asked
    // for: a clear in its place is reported there.
    let f = s.f("main#written_in_ensure");
    let returns = exits(f, |t| matches!(t, Term::Return(_)));
    let d = dropped(&s, f);
    let asked = d
        .iter()
        .filter(|x| returns.contains(&x.from) && x.removed == [x.from as BlockId])
        .filter(|x| x.cleared == x.removed)
        .count();
    // (At the early `return`: the pass's parameter and `t`.)
    assert!(asked >= 2, "{asked}");
}

#[test]
fn a_jump_goes_on_through_a_rescue_clause_of_the_ensure_body() {
    let s = staged();
    // The first `return` enters the block's `ensure`, whose body holds
    // a `begin` that never ends normally: the only road to the `Resume`
    // that passes the jump on is an exception into the inner `rescue`
    // clause. The block's variable, the body's, the clause's exception
    // and the block's parameter are each asked for there.
    let f = s.f("block in main#jump_past_inner_rescue");
    let d = dropped(&s, f);
    let found = exits(f, |t| matches!(t, Term::Resume(_)))
        .into_iter()
        .any(|b| {
            let here: Vec<&Dropped> = d.iter().filter(|x| x.from == b).collect();
            here.len() >= 4 && here.iter().all(|x| x.removed == [b as BlockId])
        });
    assert!(found);
}

#[test]
fn a_variable_that_lives_on_in_a_rescue_is_released_at_its_return() {
    let s = staged();
    // Written under the `begin` (so not "what the covered code does not
    // write") and open in the handler: the `return` in the clause needs
    // its `Release` as the method's end does.
    for name in ["main#in_rescue", "main#reassigned_under_begin"] {
        let f = s.f(name);
        let d = dropped(&s, f);
        let returns = exits(f, |t| matches!(t, Term::Return(_)));
        assert!(returns.len() >= 2, "{name}");
        for b in returns {
            let here: Vec<&Dropped> = d.iter().filter(|x| x.from == b).collect();
            // (The clause's own variables hold nothing at the method's
            // end: only what was written on the road is asked for.)
            let asked = here.iter().filter(|x| x.removed == [b as BlockId]);
            assert!(asked.count() >= 1, "{name}: block {b}");
            assert!(here
                .iter()
                .all(|x| x.removed.is_empty() || x.removed == [b as BlockId]));
        }
        // The clause's `return`: every release there is asked for, the
        // variable written under the `begin` among them.
        let whole = exits(f, |t| matches!(t, Term::Return(_)))
            .into_iter()
            .any(|b| {
                let here: Vec<&Dropped> = d.iter().filter(|x| x.from == b).collect();
                here.len() >= 2 && here.iter().all(|x| x.removed == [b as BlockId])
            });
        assert!(whole, "{name}");
    }
}

#[test]
fn a_copied_break_releases_what_the_callee_holds() {
    let s = staged();
    // #2102: the copied `break` goes on in the caller, so the callee's
    // parameter is released where it jumps; left held, it is reported at
    // the method's end.
    let f = s.f("main#copied_break");
    let d = dropped(&s, f);
    let found = d.iter().any(|x| {
        matches!(f.blocks[x.from].term, Term::Jump(_))
            && x.removed.len() == 1
            && matches!(f.blocks[x.removed[0] as usize].term, Term::Return(_))
            && x.cleared == x.removed
    });
    assert!(found);
}

#[test]
fn a_jump_from_a_yield_releases_what_the_callee_holds_there() {
    let s = staged();
    // #2121: the callee's loop is lowered in place and its array, a
    // temporary, is released after the loop, before a second `yield`.
    // A block that jumps out at the `yield` in the loop leaves the array
    // held: the copied `return` releases it, and a clear in that
    // `Release`'s place is reported there.
    let array_of = |f: &Function| {
        (f.blocks.iter().flat_map(|b| &b.insts))
            .find_map(|i| match i {
                Inst::ArrayGetReg { arr, .. } => Some(*arr),
                _ => None,
            })
            .expect("a loop in place")
    };
    let f = s.f("main#jump_at_first_yield");
    let array = array_of(f);
    let d = dropped(&s, f);
    let found = d.iter().any(|x| {
        x.reg == array
            && matches!(f.blocks[x.from].term, Term::Return(_))
            && x.removed == [x.from as BlockId]
            && x.cleared == x.removed
    });
    assert!(found, "no release of the array at the copied `return`");
    // The block is copied at each `yield`. At the one after the loop the
    // array is released already: the copied `break` there has no second
    // `Release` of it, the one in the loop has. (The count alone does not
    // say which copy has it: a `Release` at the second would be C9's to
    // report, a use after the loop's own.) The function is accepted as
    // lowered.
    let f = s.f("main#jump_at_second_yield");
    let array = array_of(f);
    let releases = (f.blocks.iter().flat_map(|b| &b.insts))
        .filter(|i| matches!(i, Inst::Release { src } if *src == array))
        .count();
    assert_eq!(releases, 2, "the loop's own and the first copy's");
    dropped(&s, f);
}

#[test]
fn a_loops_element_ends_with_its_array() {
    let s = staged();
    let f = s.f("main#elements");
    let element = (f.blocks.iter().flat_map(|b| &b.insts))
        .find_map(|i| match i {
            Inst::ArrayGetReg { dst, .. } => Some(*dst),
            _ => None,
        })
        .expect("a loop in place");
    let d = dropped(&s, f);
    // The array holds the element: with the array watched, a clear ends
    // the element's register, and no release of it is asked for.
    assert!(d.iter().any(|x| x.reg == element));
    for x in &d {
        assert_eq!(x.reg == element, x.removed.is_empty(), "r{}", x.reg);
    }
}

#[test]
fn a_resume_under_a_rescue_is_no_exit_for_what_is_live_into_the_handler() {
    let s = staged();
    let t = s.tables();
    // The block stays a function; its `return` leaves through an
    // `ensure` inside a `begin` with a `rescue`. The `Resume` that
    // passes the jump out is under the `rescue` handler and has no
    // `Release` of the block's variable, which is live into the handler.
    let f = s.f("block in main#jump_under_rescue");
    assert!(verify::released_at_exits(f, &t).is_empty());
    let under: Vec<usize> = exits(f, |t| matches!(t, Term::Resume(_)))
        .into_iter()
        .filter(|b| {
            let blk = &f.blocks[*b];
            blk.handler
                .is_some_and(|h| h.kind == quarz_ir::HandlerKind::Rescue)
                && quarz_ir::flow_handler(&f.blocks, blk).is_none()
        })
        .collect();
    assert!(!under.is_empty());
    // The same `Resume` under no handler is an exit like any other: the
    // variable is asked for there.
    let mut g = f.clone();
    for b in &under {
        g.blocks[*b].handler = None;
    }
    let found = verify::released_at_exits(&g, &t);
    assert!(found.iter().any(|v| under.contains(&(v.block as usize))));
    // And one that is not live into the handler: with every `Release`
    // of the variable gone, nothing reads it.
    let reported: Vec<Reg> = found
        .iter()
        .filter_map(|v| v.what.strip_prefix('r')?.split(' ').next()?.parse().ok())
        .collect();
    let mut g = f.clone();
    for b in &mut g.blocks {
        let keep: Vec<bool> = (b.insts.iter())
            .map(|i| !matches!(i, Inst::Release { src } if reported.contains(src)))
            .collect();
        let mut k = keep.iter();
        b.insts.retain(|_| *k.next().unwrap());
        let mut k = keep.iter();
        b.lines.retain(|_| *k.next().unwrap());
    }
    // (Register sharing would still keep it, `scope::held`: asked
    // without that table, to see the liveness alone.)
    let found = verify::released_at_exits(&g, &t);
    assert!(!found.iter().any(|v| under.contains(&(v.block as usize))));
    let none: crate::scope::Held = vec![Vec::new(); g.blocks.len()];
    let found = verify::released_of(&g, &verify::watched(&g, &t), &none);
    assert!(found.iter().any(|v| under.contains(&(v.block as usize))));
}

#[test]
fn a_clause_variable_kept_by_register_sharing_is_not_asked_for_there() {
    let s = staged();
    let t = s.tables();
    // The `rescue` clause's exception, carried round by `retry` to the
    // `Resume` under the `rescue` that passes the `return` out: written
    // before any read in the clause, so not live there, and kept by
    // `scope::held`, which is what register sharing goes by.
    let f = s.f("block in main#retried_under_rescue");
    assert!(verify::released_at_exits(f, &t).is_empty());
    let watched = verify::watched(f, &t);
    let none: crate::scope::Held = vec![Vec::new(); f.blocks.len()];
    let found = verify::released_of(f, &watched, &none);
    assert!(!found.is_empty());
    for v in &found {
        let blk = &f.blocks[v.block as usize];
        assert!(matches!(blk.term, Term::Resume(_)));
        assert!(blk
            .handler
            .is_some_and(|h| h.kind == quarz_ir::HandlerKind::Rescue));
        assert!(quarz_ir::flow_handler(&f.blocks, blk).is_none());
    }
}

fn makes_a_block(f: &Function) -> bool {
    (f.blocks.iter())
        .flat_map(|b| &b.insts)
        .any(|i| matches!(i, Inst::MakeBlock { .. }))
}

#[test]
fn a_call_stays_where_a_copied_return_would_leave_a_watched_register_held() {
    let s = staged();
    let t = s.tables();
    // #2142: the array of a loop lowered in place is a temporary with a
    // `Release` of its own after the loop, which the copied `return`
    // would not reach. A loop over a variable has the same temporary:
    // the loop reads its array into one.
    assert!(makes_a_block(s.f("main#loop_array")));
    assert!(makes_a_block(s.f("main#loop_variable")));
    // A block caller under a handler of its own: the rewrite releases
    // none of its variables there. Under its `rescue` alone the jump
    // leaves at once; under its `ensure`, or in a `rescue` clause under
    // one, the handler's paths release the variables the lowering made,
    // not those of a callee copied into the block before (#2060's
    // decision of 2026-12-26: nothing counts as released there).
    assert!(makes_a_block(s.f("block in main#return_under_rescue")));
    assert!(makes_a_block(s.f("block in main#return_under_ensure")));
    assert!(makes_a_block(s.f("block in main#return_in_clause")));
    // A variable the rewrite releases, and a pending receiver that is a
    // temporary where the jump leaves it (#2140): copied.
    assert!(!makes_a_block(s.f("main#return_beside_variable")));
    assert!(!makes_a_block(s.f("main#pending_receiver")));
    // And the rule finds nothing in any of them.
    for name in [
        "main#loop_array",
        "main#loop_variable",
        "block in main#return_under_rescue",
        "block in main#return_under_ensure",
        "block in main#return_in_clause",
        "main#return_beside_variable",
    ] {
        assert!(
            verify::released_at_exits(s.f(name), &t).is_empty(),
            "{name}"
        );
    }
}

/// `f`'s scopes without the places of their `renamed` registers: the
/// registers are then the scopes' own, as before #2140's fix.
fn without_places(f: &Function) -> Function {
    let mut g = f.clone();
    for sc in &mut g.scopes {
        sc.renamed.clear();
    }
    g
}

#[test]
fn a_pending_argument_of_a_copied_callee_is_a_temporary_before_the_copy() {
    let s = staged();
    let t = s.tables();
    // #2140: `take` is copied, and its parameter's register is the
    // argument's temporary, which the `return` leaves before the
    // copy's code is reached: it goes as a temporary does, with no
    // `Release`. The scope has it `renamed` at the place the copy
    // stood, and no road from the temporary's write to that exit
    // passes the place.
    let f = s.f("block in main#pending_argument");
    let renamed: Vec<Reg> = (f.scopes.iter())
        .flat_map(|sc| sc.renamed.iter().map(|(r, ..)| *r))
        .collect();
    assert_eq!(renamed.len(), 1, "{:?}", f.scopes);
    assert!(verify::released_at_exits(f, &t).is_empty());
    // Without the place it is the scope's own on every road: the
    // report the rule made before.
    let found = verify::released_at_exits(&without_places(f), &t);
    assert_eq!(found.len(), 1, "{found:?}");
    let blk = &f.blocks[found[0].block as usize];
    assert!(matches!(blk.term, Term::Resume(_)) && blk.handler.is_none());
}

#[test]
fn past_the_copys_place_a_renamed_register_is_asked_for() {
    let s = staged();
    let t = s.tables();
    // The argument's temporary of `pending_res` is the copied
    // parameter's register: with the copy's `Release` (which names it
    // now) taken out, the road that passed the copy's place and ends
    // normally is reported, as for any variable.
    let f = s.f("main#pending_res");
    let renamed: Vec<Reg> = (f.scopes.iter())
        .flat_map(|sc| sc.renamed.iter().map(|(r, ..)| *r))
        .collect();
    assert!(!renamed.is_empty(), "{:?}", f.scopes);
    let mut reported = false;
    for r in renamed {
        // (Made a clear, which is no release: the places stay where
        // they are.)
        let mut g = f.clone();
        let mut taken = 0;
        for i in g.blocks.iter_mut().flat_map(|b| &mut b.insts) {
            if matches!(i, Inst::Release { src } if *src == r) {
                *i = Inst::ClearRegs { from: r, to: r + 1 };
                taken += 1;
            }
        }
        let found = verify::released_at_exits(&g, &t);
        reported |= taken > 0
            && (found.iter()).any(|v| {
                matches!(g.blocks[v.block as usize].term, Term::Return(_))
                    && v.what.starts_with(&format!("r{r} "))
            });
    }
    assert!(reported);
}

#[test]
fn the_places_decide_the_pending_arguments() {
    let s = staged();
    let t = s.tables();
    // Each of these holds, at a copied `return`, a value made for a
    // call it cuts short, in a register that is a variable through a
    // removed copy alone: accepted (`what_the_lowering_makes_is_accepted`
    // has them), and reported once the places are taken away. A
    // receiver of a class with no observable release, an argument with
    // one, a string and a chain of two copied callees. (Under a block's
    // `ensure`, `pending_under_ensure`, the call stays a call since
    // #2060's decision of 2026-12-26: accepted, with no place to take
    // away.)
    for name in [
        "main#pending_receiver",
        "main#pending_res",
        "main#pending_string",
        "main#pending_chain",
    ] {
        let f = s.f(name);
        assert!(verify::released_at_exits(f, &t).is_empty(), "{name}");
        let found = verify::released_at_exits(&without_places(f), &t);
        assert!(
            !found.is_empty(),
            "{name}: nothing reported without the places"
        );
    }
}

#[test]
fn a_jump_through_an_inner_ensure_of_the_ensure_body_is_not_followed() {
    let s = staged();
    // #2139, "Not checked": the exception passes an `ensure` handler
    // inside the outer `ensure` body before the body's `rescue` clause
    // takes it, and the inner `begin` never ends normally. Whatever
    // `Release` is taken out, nothing is reported where the outer
    // `ensure` passes the jump on. (A rule that follows this road fails
    // here: turn the row around then.)
    let f = s.f("block in main#jump_past_inner_ensure");
    let d = dropped(&s, f);
    // The outer `ensure`'s `Resume`: under no handler, its flow caught
    // in another block.
    let outer: Vec<usize> = exits(f, |t| matches!(t, Term::Resume(_)))
        .into_iter()
        .filter(|b| {
            let blk = &f.blocks[*b];
            blk.handler.is_none() && !blk.insts.iter().any(|i| matches!(i, Inst::CatchAny { .. }))
        })
        .collect();
    assert_eq!(outer.len(), 1);
    let here: Vec<&Dropped> = d.iter().filter(|x| x.from == outer[0]).collect();
    // (The block's parameter, the body's variable and the clause's
    // exception are released there; only the last, written on the part
    // of the road the rule does follow, is asked for.)
    assert_eq!(here.len(), 3);
    let asked = here.iter().filter(|x| !x.removed.is_empty()).count();
    assert_eq!(asked, 1, "the road is followed now: #2139");
}

#[test]
fn a_lent_register_is_not_watched_through_that_scope_alone() {
    // (Copy propagation records `lent` only where the verifier runs.)
    if !verify::enabled() {
        return;
    }
    let s = staged();
    let t = s.tables();
    // `shared(r)` copied twice into `lends`: the parameter stays in the
    // caller's register, and each copy's `Release` of it went with the
    // copy, the caller's variable holding the value on. The caller's own
    // scope lists the register too: it stays watched.
    let f = s.f("main#lends");
    let lent: Vec<Reg> = (f.scopes.iter())
        .flat_map(|sc| sc.lent.iter().copied())
        .collect();
    assert!(!lent.is_empty(), "nothing lent: {:?}", f.scopes);
    let r = lent[0];
    let own = (f.scopes.iter()).any(|sc| sc.vars.contains(&r) && !sc.lent.contains(&r));
    assert!(own, "{:?}", f.scopes);
    assert!(verify::watched(f, &t)[r as usize]);
    // Through the lending scopes alone it is not, unless a `Release`
    // names it (the caller's own, here).
    let mut g = f.clone();
    g.scopes.retain(|sc| sc.lent.contains(&r));
    let named = (g.blocks.iter().flat_map(|b| &b.insts))
        .any(|i| matches!(i, Inst::Release { src } if *src == r));
    assert!(named);
    assert!(verify::watched(&g, &t)[r as usize]);
    for b in &mut g.blocks {
        let keep: Vec<bool> = (b.insts.iter())
            .map(|i| !matches!(i, Inst::Release { src } if *src == r))
            .collect();
        let mut k = keep.iter();
        b.insts.retain(|_| *k.next().unwrap());
        let mut k = keep.iter();
        b.lines.retain(|_| *k.next().unwrap());
    }
    assert!(!verify::watched(&g, &t)[r as usize]);
    // The same scopes with the register not lent: watched.
    for sc in &mut g.scopes {
        sc.lent.clear();
    }
    assert!(verify::watched(&g, &t)[r as usize]);
}

#[test]
fn only_a_copy_whose_releases_all_went_is_lent() {
    use crate::scope::{after_copies, released_with_copy};
    let s = staged();
    let mut f = s.f("main#lends").clone();
    let (d, src, other) = (f.nregs, f.nregs + 1, f.nregs + 2);
    f.nregs += 3;
    let b = &mut f.blocks[0];
    let at = b.insts.len();
    b.insts.push(Inst::Move { dst: d, src });
    b.insts.push(Inst::Release { src: d });
    b.insts.push(Inst::Release { src: d });
    b.insts.push(Inst::Move { dst: other, src });
    b.lines.resize(b.insts.len(), 0);
    // Both releases go with the copy: lent.
    assert_eq!(
        released_with_copy(&f, &[(0, at), (0, at + 1), (0, at + 2)]),
        [d]
    );
    // One stays (it releases the source instead): not lent.
    assert!(released_with_copy(&f, &[(0, at), (0, at + 1)]).is_empty());
    // A copy with no release at all (a callee that never ends normally,
    // #2117): not lent.
    assert!(released_with_copy(&f, &[(0, at + 3)]).is_empty());
    // Per scope: lent where the copy was the scope's variable; a scope
    // that gets the source from a copy that is not keeps it its own.
    let scope = |vars: &[Reg]| quarz_ir::Scope {
        from: 0,
        to: 1,
        vars: vars.to_vec(),
        lent: Vec::new(),
        renamed: Vec::new(),
    };
    let out = after_copies(
        &[scope(&[d]), scope(&[other])],
        &[(d, src), (other, src)],
        &[d],
        None,
    );
    assert_eq!((&out[0].vars, &out[0].lent), (&vec![d, src], &vec![src]));
    assert_eq!((&out[1].vars, &out[1].lent), (&vec![other, src], &vec![]));
    // One scope with both: the copy that is not lent keeps it watched,
    // in either order.
    for moves in [[(d, src), (other, src)], [(other, src), (d, src)]] {
        let out = after_copies(&[scope(&[d, other])], &moves, &[d], None);
        assert!(out[0].lent.is_empty(), "{:?}", out[0]);
    }
    // #2140, `renamed`: recorded with the places (`None` above: where
    // the verifier is off, nothing). The copies stand at (0, 2) and
    // (1, 1), and the round also deletes (0, 0) and (1, 3).
    let sites = [(0usize, 2usize), (1, 1)];
    let deleted = [(0usize, 0usize), (0, 2), (1, 1), (1, 3)];
    let with = |scopes: &[quarz_ir::Scope], gone: &[Reg], released: &[Reg]| {
        after_copies(
            scopes,
            &[(d, src), (other, src)],
            gone,
            Some(crate::scope::Places {
                sites: &sites,
                deleted: &deleted,
                released,
            }),
        )
    };
    // A source the scope gets from a copy: at the copy's place in the
    // round's result; from two copies: at both.
    let out = with(&[scope(&[d]), scope(&[d, other])], &[], &[]);
    assert_eq!(out[0].renamed, [(src, 0, 1)]);
    assert_eq!(out[1].renamed, [(src, 0, 1), (src, 1, 1)]);
    // Not a source that is lent, nor one the scope had, nor one with a
    // `Release` of its own before the round.
    assert!(with(&[scope(&[d])], &[d], &[])[0].renamed.is_empty());
    assert!(with(&[scope(&[d, src])], &[], &[])[0].renamed.is_empty());
    assert!(with(&[scope(&[d])], &[], &[src])[0].renamed.is_empty());
    // Whatever the order of a lent copy and one that is not, the
    // source has the place of the one that is not (the lent one alone
    // leaves it lent, with none).
    let both = [scope(&[d, other])];
    assert_eq!(with(&both, &[d], &[])[0].renamed, [(src, 1, 1)]);
    let turned = after_copies(
        &both,
        &[(other, src), (d, src)],
        &[d],
        Some(crate::scope::Places {
            sites: &[(1, 1), (0, 2)],
            deleted: &deleted,
            released: &[],
        }),
    );
    assert_eq!(turned[0].renamed, [(src, 1, 1)]);
    assert!(turned[0].lent.is_empty());
    // A source that is `renamed` gets the place of another copy though a
    // `Release` names it now (an earlier copy's); one that is not stays
    // the scope's own.
    let mut again = scope(&[d, src, other]);
    again.renamed = vec![(src, 0, 5)];
    let out = after_copies(
        &[again],
        &[(other, src)],
        &[],
        Some(crate::scope::Places {
            sites: &[(1, 1)],
            deleted: &[(1, 1)],
            released: &[src],
        }),
    );
    assert_eq!(out[0].renamed, [(src, 0, 5), (src, 1, 1)]);
    // So for a register an earlier round left lent, which a later
    // round's copy makes the scope's: that copy's place, or none where
    // a `Release` names the register in that round's input.
    let mut earlier = scope(&[d, src, other]);
    earlier.lent = vec![src];
    for (released, places) in [(&[][..], vec![(src, 1, 1)]), (&[src][..], vec![])] {
        let out = after_copies(
            std::slice::from_ref(&earlier),
            &[(other, src)],
            &[],
            Some(crate::scope::Places {
                sites: &[(1, 1)],
                deleted: &[(1, 1)],
                released,
            }),
        );
        assert!(out[0].lent.is_empty());
        assert_eq!(out[0].renamed, places);
    }
    // A chain: the next round's source takes the places of the register
    // it was copied into, moved as that round moves them, and not the
    // place of its own copy.
    let mut first = scope(&[d, src]);
    first.renamed = vec![(src, 1, 4)];
    let out = after_copies(
        &[first],
        &[(src, other)],
        &[],
        Some(crate::scope::Places {
            sites: &[(0, 1)],
            deleted: &[(0, 1), (1, 2)],
            released: &[],
        }),
    );
    assert_eq!(out[0].vars, [d, src, other]);
    assert_eq!(out[0].renamed, [(src, 1, 3), (other, 1, 3)]);
    // A lent register's own source is lent too.
    let mut lent = scope(&[d, src]);
    lent.lent = vec![src];
    let out = after_copies(&[lent], &[(src, other)], &[], None);
    assert_eq!(out[0].lent, [src, other]);
}

#[test]
fn an_array_read_plain_is_watched_only_as_a_variable() {
    let s = staged();
    let t = s.tables();
    let plain_arrays = |f: &Function| -> Vec<Reg> {
        (f.blocks.iter().flat_map(|b| &b.insts))
            .filter_map(|i| match i {
                Inst::ArrayGetReg {
                    arr, plain: true, ..
                } => Some(*arr),
                _ => None,
            })
            .collect()
    };
    // A parameter the checker releases unobservably, which is the loop's
    // array after copy propagation: the loop's `Release` names it and
    // the instructions alone have it observable, but its elements are
    // read plain.
    for name in ["main#strings", "main#mixed"] {
        let f = s.f(name);
        let arrays = plain_arrays(f);
        assert_eq!(arrays.len(), 1, "{name}");
        let a = arrays[0] as usize;
        assert!(inline::observable_regs(f, &t, false)[a], "{name}");
        let released = (f.blocks.iter().flat_map(|b| &b.insts))
            .any(|i| matches!(i, Inst::Release { src } if *src as usize == a));
        assert!(released, "{name}");
        assert!(!verify::watched(f, &t)[a], "{name}");
    }
    // The clause is what keeps the rule silent where a `return` comes
    // before the loop: with the array watched, that exit is reported.
    let f = s.f("main#strings_early");
    let a = plain_arrays(f)[0] as usize;
    let mut watched = verify::watched(f, &t);
    assert!(!watched[a]);
    assert!(verify::released_of(f, &watched, &crate::regshare::held_on(f, &t)).is_empty());
    watched[a] = true;
    assert!(!verify::released_of(f, &watched, &crate::regshare::held_on(f, &t)).is_empty());
    // A variable of a union type, narrowed before the loop: read plain
    // too, and still watched as its scope's variable, at the early
    // `return` as at the end.
    let f = s.f("main#narrowed");
    let arrays = plain_arrays(f);
    assert_eq!(arrays.len(), 1);
    assert!(verify::watched(f, &t)[arrays[0] as usize]);
    let d = dropped(&s, f);
    assert_eq!(d.len(), 2);
    for x in &d {
        assert_eq!(x.reg, arrays[0]);
        assert_eq!(x.removed, [x.from as BlockId]);
    }
}
