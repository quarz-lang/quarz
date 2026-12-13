/-
`Self` occurs only covariantly (docs/02; the checker's rule since
quarz#1767: `World::self_occurs_contravariantly`, which is
`World::variance_walk` with `Self` as one more `out` entry).

The model has no `Self` type. The conformance translator writes a method
whose signature mentions `Self` once per class that has it, with `Self`
read as that class. Here a signature is written with `.param n` for
`Self`, after the `n` parameters in scope, and read by substitution
(`Method.readSelf`). The theorem: where `Self` stands only as the rule
allows, in a method without a block or type parameters of its own, the
signature read at a type overrides (`Program.overrides`) the one read
at a type above; so the copy in a class overrides the copy in the
declaring class as `Program.wfMethod` compares them
(`Program.overrides_selfCopy`). That is the override conjunct of
`Program.check`, on which `run_sound` rests; a copy's other checks are
`Program.check`'s on the program the translator writes.

Nothing here decides a verdict: `Program.check` does not read these
definitions.
-/

import QuarzCore.LeLemmas
import QuarzCore.Program
import QuarzCore.Lemmas

set_option linter.deprecated false

namespace QuarzCore

variable {ct : ClassTable} {κ : List Ty}

/-- The variances that read `.param n` as `Self`: the `n` parameters in
scope are free here (their own variance is the class's check,
`Program.methodPosOk`), and `Self` is covariant. -/
def selfVariances (n : Nat) : List Variance := List.replicate n .inv ++ [.co]

/-- `Self` (`.param n`) stands in `t` only where the position `pos`
allows: an `out` argument keeps the position, an `in` one flips it, an
unmarked one is both (`Ty.posOk`). -/
def Ty.selfCovariant (ct : ClassTable) (n : Nat) (pos : Bool) (t : Ty) : Bool :=
  t.posOk ct (selfVariances n) pos

/-- The rule for the signature of a method that takes no block and has
no type parameters of its own: parameters are negative positions, the
result a positive one. (A method that takes a block is not covered: the
model's override rule asks for equal block signatures, and the copies'
differ as soon as the block names `Self` or a parameter the subclass
gives an argument for. `n` counts the class's parameters; a method with
its own, numbered from `n` too, is not covered either.) A parameter
above `n` is not asked about, and reads as `Object` in both copies. -/
def Method.selfCovariant (ct : ClassTable) (n : Nat) (mt : Method) : Bool :=
  mt.block.isNone && mt.tparams.isEmpty &&
  mt.params.all (fun p => p.2.selfCovariant ct n false) && mt.ret.selfCovariant ct n true

/-- A signature read in class `o` with `as` for the parameters in scope
and `s` for `Self`. -/
def Method.readSelf (o : Nat) (as : List Ty) (s : Ty) (mt : Method) : Method :=
  { mt with
    owner := o
    params := mt.params.map fun p => (p.1, p.2.subst (as ++ [s]))
    ret := mt.ret.subst (as ++ [s]) }

theorem argsLeWith_self (hwf : WfClasses ct) {a b : Ty} (hab : Ty.le ct κ a b = true) :
    ∀ as : List Ty,
      argsLeWith (Atom.le ct κ) (selfVariances as.length) (as ++ [a]) (as ++ [b]) = true
  | [] => by simp [selfVariances, argsLeWith, Variance.leWith, Ty.leWith_le, hab]
  | t :: as => by
    have ih := argsLeWith_self hwf hab as
    simp only [selfVariances] at ih ⊢
    simp [List.replicate_succ, argsLeWith, Variance.leWith, Ty.leWith_le, Ty.le_refl hwf, ih]

/-- A type where `Self` stands only covariantly, read at `a ≤ b`: below
in a positive position, above in a negative one. -/
theorem Ty.subst_self (hwf : WfClasses ct) {a b : Ty} (hab : Ty.le ct κ a b = true)
    (as : List Ty) (t : Ty) (pos : Bool) (h : t.selfCovariant ct as.length pos = true) :
    Ty.le ct κ (t.subst (if pos then as ++ [a] else as ++ [b]))
      (t.subst (if pos then as ++ [b] else as ++ [a])) = true :=
  Ty.subst_var hwf (argsLeWith_self hwf hab as) t pos h

theorem params_readSelf (hwf : WfClasses ct) {a b : Ty} (hab : Ty.le ct κ a b = true)
    (as : List Ty) : ∀ ps : List (String × Ty),
      ps.all (fun p => p.2.selfCovariant ct as.length false) = true →
      ((ps.map fun p => (p.1, p.2.subst (as ++ [b]))).zip
        (ps.map fun p => (p.1, p.2.subst (as ++ [a])))).all
        (fun x => x.1.2.le ct κ x.2.2) = true
  | [], _ => by simp
  | p :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨by simpa using Ty.subst_self hwf hab as p.2 false h.1, params_readSelf hwf hab as ps h.2⟩

/-- **`Self` only covariantly gives an override.** A signature the rule
accepts, read with `Self := a` in class `o`, overrides the same
signature read with `Self := b` in class `o'`, whenever `a ≤ b` (under
any bounds: a class against one of its ancestors). -/
theorem Program.overrides_readSelf (P : Program) (hwf : WfClasses P.classes) (mt : Method)
    (o o' : Nat) (as : List Ty) {a b : Ty} (hab : ∀ κ, Ty.le P.classes κ a b = true)
    (h : mt.selfCovariant P.classes as.length = true) :
    P.overrides (mt.readSelf o as a) (mt.readSelf o' as b) = true := by
  simp only [Method.selfCovariant, Bool.and_eq_true] at h
  obtain ⟨⟨_, h1⟩, h2⟩ := h
  have h : _ ∧ _ := ⟨h1, h2⟩
  simp only [Program.overrides, Method.readSelf, List.length_map, beq_self_eq_true, Bool.true_and,
    Bool.and_true, Bool.and_eq_true]
  exact ⟨by simpa using params_readSelf (κ := _) hwf (hab _) as mt.params h.1,
    by simpa using Ty.subst_self (κ := _) hwf (hab _) as mt.ret true h.2⟩

/-- A class at any arguments is below its ancestor at the arguments it
gives it from them, under any bounds. -/
theorem Ty.le_ancestor (hwf : WfClasses ct) (o o' : Nat) (xs as : List Ty)
    (h : ct.ancestorArgs o xs o' = some as) :
    ∀ κ, Ty.le ct κ [.cls o xs] [.cls o' as] = true := by
  intro κ
  rw [Ty.le_singleton]
  exact (Atom.le_cls_iff hwf o _ o' _).mpr (.inr ⟨as, h,
    argsLeWith_refl_of _ _ (fun a _ => by simpa [Ty.le_singleton] using Ty.le_refl (κ := κ) hwf [a])⟩)

/-- A copy seen from below (`Method.inst`, as `Program.lookupAtWith`
reads an ancestor's method) is the signature read with the arguments
and `Self` substituted. -/
theorem Method.readSelf_inst (mt : Method) (o : Nat) (as : List Ty) (s : Ty) (σ : List Ty)
    (hb : mt.block = none) :
    (mt.readSelf o as s).inst σ = mt.readSelf o (Ty.substArgs σ as) (s.subst σ) := by
  have e : Ty.substArgs σ (as ++ [s]) = Ty.substArgs σ as ++ [s.subst σ] := by
    simp [Ty.substArgs_eq_map]
  simp [Method.readSelf, Method.inst, hb, List.map_map, Function.comp_def, Ty.subst_comp, e]

/-- **The copies of a method the rule accepts.** `mt` is the signature
as its declaring class `o'` writes it, with `.param n` for `Self`, `n`
the number of `o'`'s parameters (nothing here checks that `mt` is that
signature: it is what the theorem is about); `o` is a class below `o'`,
giving it the arguments `as`.
The copy in `o` (`Self` the class `o` at its own parameters, `o'`'s
parameters read through `as`) overrides the copy in `o'` (`Self` the
class `o'` at its own parameters) as `o` sees it: the comparison
`Program.wfMethod` makes between a method and the declaring class's.
(A copy in a class between the two is compared too: where neither
class gives the other arguments, that pair is `overrides_readSelf` with
`Ty.le_ancestor`; otherwise it is left to `Program.check`.) -/
theorem Program.overrides_selfCopy (P : Program) (hwf : WfClasses P.classes) (mt : Method)
    (o o' : Nat) (as : List Ty)
    (h : P.classes.ancestorArgs o (P.classes.selfArgs o) o' = some as)
    (hs : mt.selfCovariant P.classes as.length = true) :
    P.overrides (mt.readSelf o as [.cls o (P.classes.selfArgs o)])
      ((mt.readSelf o' (P.classes.selfArgs o') [.cls o' (P.classes.selfArgs o')]).inst as) = true := by
  have hl : as.length = (((P.classes[o']?).map (·.params)).getD []).length :=
    ClassTable.ancestorArgs_length hwf o _ o' as h (by simp [ClassTable.selfArgs])
  have hb : mt.block = none := by
    simp only [Method.selfCovariant, Bool.and_eq_true] at hs
    simpa using hs.1.1.1
  rw [Method.readSelf_inst mt o' _ _ as hb, substArgs_selfArgs P.classes hl]
  have e : Ty.subst as [Atom.cls o' (P.classes.selfArgs o')] = [.cls o' as] := by
    simp [Ty.subst, Atom.subst, substArgs_selfArgs P.classes hl]
  rw [e]
  exact Program.overrides_readSelf P hwf mt o o' as (Ty.le_ancestor hwf o o' _ as h) hs

/-! ### The decided cells

The rule's answers on the cells of quarz#1767 and quarz#1769, with
`Self` as `.param 0` in a class without parameters: `Cell[T]` unmarked,
`Box[out T]`, `FnSink[in T]`, and a procedure type of one parameter as
the translator writes it, a class `Proc1[in A, out R]`. -/

/-- `Object`, `Cell[T]`, `Box[out T]`, `FnSink[in T]`, `Proc1[in A, out R]`. -/
def selfCells : ClassTable :=
  [⟨"Object", none, [], [], [], [], .cls⟩,
   ⟨"Cell", some 0, [], [.inv], [], [], .cls⟩,
   ⟨"Box", some 0, [], [.co], [], [], .cls⟩,
   ⟨"FnSink", some 0, [], [.contra], [], [], .cls⟩,
   ⟨"Proc1", some 0, [], [.contra, .co], [], [], .cls⟩]

-- A result: `Self`, `Self?`, `Box[Self]`, `Box[Box[Self]]`, `FnSink[FnSink[Self]]`.
example : Ty.selfCovariant selfCells 0 true [.param 0] = true := by decide
example : Ty.selfCovariant selfCells 0 true [.param 0, .nil] = true := by decide
example : Ty.selfCovariant selfCells 0 true [.cls 2 [[.param 0]]] = true := by decide
example : Ty.selfCovariant selfCells 0 true [.cls 2 [[.cls 2 [[.param 0]]]]] = true := by decide
example : Ty.selfCovariant selfCells 0 true [.cls 3 [[.cls 3 [[.param 0]]]]] = true := by decide
-- A result, refused: `Cell[Self]`, `FnSink[Self]`, `Box[Cell[Self]]`.
example : Ty.selfCovariant selfCells 0 true [.cls 1 [[.param 0]]] = false := by decide
example : Ty.selfCovariant selfCells 0 true [.cls 3 [[.param 0]]] = false := by decide
example : Ty.selfCovariant selfCells 0 true [.cls 2 [[.cls 1 [[.param 0]]]]] = false := by decide
-- A parameter: `FnSink[Self]` accepted; `Self`, `Box[Self]`, `Cell[Self]` refused.
example : Ty.selfCovariant selfCells 0 false [.cls 3 [[.param 0]]] = true := by decide
example : Ty.selfCovariant selfCells 0 false [.param 0] = false := by decide
example : Ty.selfCovariant selfCells 0 false [.cls 2 [[.param 0]]] = false := by decide
example : Ty.selfCovariant selfCells 0 false [.cls 1 [[.param 0]]] = false := by decide
-- A procedure's parameters flip the position. As a result: `(Int) -> Self`
-- and `((Self) -> Int) -> Int` accepted, `(Self) -> Int` refused; as a
-- parameter: `(Self) -> Int` accepted, `(Int) -> Self` refused.
example : Ty.selfCovariant selfCells 0 true [.cls 4 [[.int], [.param 0]]] = true := by decide
example : Ty.selfCovariant selfCells 0 true [.cls 4 [[.cls 4 [[.param 0], [.int]]], [.int]]] = true := by decide
example : Ty.selfCovariant selfCells 0 true [.cls 4 [[.param 0], [.int]]] = false := by decide
example : Ty.selfCovariant selfCells 0 false [.cls 4 [[.param 0], [.int]]] = true := by decide
example : Ty.selfCovariant selfCells 0 false [.cls 4 [[.int], [.param 0]]] = false := by decide
-- With one class parameter, `Self` is `.param 1`; the class's own
-- parameter (`.param 0`) is free here.
example : Ty.selfCovariant selfCells 1 false [.param 0, .cls 1 [[.param 0]]] = true := by decide
example : Ty.selfCovariant selfCells 1 false [.param 1] = false := by decide

end QuarzCore
