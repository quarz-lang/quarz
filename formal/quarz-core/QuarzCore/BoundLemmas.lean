/-
A method with bounds of its own (`Method.bounds`): what a call's check
of them (`Program.boundsOkAt`) gives once the caller's arguments are
substituted, and what `Program.wfBounds` says of such a method.
-/

import QuarzCore.InheritLemmas

set_option linter.deprecated false

namespace QuarzCore

open ClassTable

/-- A method without bounds of its own is checked with its class's. -/
theorem Ctx.bounds_of_none {c : Ctx} (h : c.meth.bounds = none) (ht : c.meth.tparams = []) :
    c.bounds = c.ct.boundsOf c.meth.owner := by
  simp [Ctx.bounds, h, ht]

theorem Ctx.bounds_of_some {c : Ctx} {bs : List Ty} (h : c.meth.bounds = some bs) (ht : c.meth.tparams = []) :
    c.bounds = bs := by
  simp [Ctx.bounds, h, ht]

/-- A method without own type parameters, called without type
arguments: the call asks nothing more. -/
theorem Program.lookupAtT_nil {P : Program} (κ : List Ty) (c : Nat) (as : List Ty) (m : String)
    (h : ∀ mt, P.lookup c m = some mt → mt.tparams = []) :
    P.lookupAtT κ c as m [] = P.lookupAt c as m := by
  unfold Program.lookupAtT Program.lookupAt
  cases hl : P.lookup c m with
  | none => rfl
  | some mt => simp [h mt hl]

/-- Past the bounds' end, `Object`. -/
theorem Ty.boundOf_ge {κ : List Ty} {i : Nat} (h : κ.length ≤ i) : Ty.boundOf κ i = [.cls 0 []] := by
  have hg : κ.getD i [.cls 0 []] = [.cls 0 []] := by simp [List.getD, List.getElem?_eq_none h]
  unfold Ty.boundOf
  rw [hg]; simp

/-- Arguments within given bounds, from the check of the bounds'
positions. -/
theorem argsIn_of_range {ct : ClassTable} (hwf : WfClasses ct) {bs σ : List Ty}
    (h : ((List.range bs.length).all fun i =>
      Ty.le ct [] ((σ[i]?).getD [.cls 0 []]) (Ty.boundOf bs i)) = true) : ArgsIn ct bs σ := by
  intro i
  by_cases hi : i < bs.length
  · exact List.all_eq_true.mp h i (List.mem_range.mpr hi)
  · rw [Ty.boundOf_ge (Nat.le_of_not_lt hi)]; exact Ty.le_top hwf _

/-- Arguments compared by invariant parameters: each below the other's. -/
theorem argsLe_inv_get {ct : ClassTable} (hwf : WfClasses ct) : ∀ (vs : List Variance) (xs ys : List Ty),
    (∀ v ∈ vs, v = Variance.inv) → argsLeWith (Atom.le ct []) vs xs ys = true →
    ∀ i : Nat, Ty.le ct [] ((xs[i]?).getD [.cls 0 []]) ((ys[i]?).getD [.cls 0 []]) = true
  | _, [], [], _, _, i => by simp; exact Ty.le_top hwf _
  | vs, x :: xs, y :: ys, hv, h, i => by
    simp only [argsLeWith, Bool.and_eq_true] at h
    cases i with
    | zero =>
      have hh : vs.headD .inv = .inv := by
        cases vs with
        | nil => rfl
        | cons v _ => exact hv v (by simp)
      rw [hh] at h
      simp only [Variance.leWith, Bool.and_eq_true] at h
      simpa [Ty.leWith_le] using h.1.1
    | succ i =>
      simpa using argsLe_inv_get hwf vs.tail xs ys (fun v hv' => hv v (List.mem_of_mem_tail hv')) h.2 i
  | _, [], _ :: _, _, h, _ => by simp [argsLeWith] at h
  | _, _ :: _, [], _, h, _ => by simp [argsLeWith] at h

variable {P : Program}

/-- A method with bounds of its own belongs to a class whose parameters
are invariant. -/
theorem Program.wfBounds_len {mt : Method} {bs : List Ty} (hw : P.wfBounds mt = true)
    (hb : mt.bounds = some bs) : bs.length ≤ (P.classes.variances mt.owner).length := by
  simp only [Program.wfBounds, hb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  exact hw.1.1.1.1

theorem Program.wfBounds_inv {mt : Method} {bs : List Ty} (hw : P.wfBounds mt = true)
    (hb : mt.bounds = some bs) : ∀ v ∈ P.classes.variances mt.owner, v = Variance.inv := by
  simp only [Program.wfBounds, hb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  intro v hv
  have := hw.1.1.1.2 v hv
  cases v <;> simp_all

/-- The call's check, for the method the class finds and the arguments
its owner gets. -/
theorem Program.boundsOkAt_spec {κ : List Ty} {k : Nat} {as : List Ty} {m : String} {mt : Method}
    {bds as' : List Ty} (h : P.boundsOkAt κ k as m = true) (hl : P.lookup k m = some mt)
    (hb : mt.bounds = some bds) (ha : P.classes.ancestorArgs k as mt.owner = some as') :
    ((List.range bds.length).all fun i =>
      Ty.le P.classes κ ((as'[i]?).getD [.cls 0 []]) (Ty.boundOf bds i)) = true := by
  simpa [Program.boundsOkAt, hl, hb, ha] using h

/-- A method without bounds of its own passes the call's check. -/
theorem Program.boundsOkAt_of_none {κ : List Ty} {k : Nat} {as : List Ty} {m : String} {mt : Method}
    (hl : P.lookup k m = some mt) (hb : mt.bounds = none) : P.boundsOkAt κ k as m = true := by
  simp [Program.boundsOkAt, hl, hb]

/-- The call's check of a method's bounds, with the caller's arguments
(within the caller's bounds) substituted. -/
theorem Program.boundsOkAt_subst (hwf : WfClasses P.classes) {κ σ : List Ty}
    (hσ : ArgsIn P.classes κ σ) {k : Nat} {as : List Ty} {m : String}
    (h : P.boundsOkAt κ k as m = true) : P.boundsOkAt [] k (Ty.substArgs σ as) m = true := by
  unfold Program.boundsOkAt at h ⊢
  cases hl : P.lookup k m with
  | none => rfl
  | some mt =>
    simp only [hl] at h ⊢
    cases hb : mt.bounds with
    | none => rfl
    | some bs =>
      simp only [hb] at h ⊢
      cases ha : P.classes.ancestorArgs k as mt.owner with
      | none => simp [ha] at h
      | some as' =>
        simp only [ha] at h
        rw [ClassTable.ancestorArgs_subst P.classes σ ha]
        simp only
        apply List.all_eq_true.mpr
        intro i hi
        have h1 := List.all_eq_true.mp h i hi
        have h2 := Ty.subst_leK hwf σ (κ' := []) hσ h1
        rw [Ty.subst_closed_id σ _ (Ty.boundOf_closed bs i)] at h2
        have h3 : ((Ty.substArgs σ as')[i]?).getD [.cls 0 []] = Ty.subst σ ((as'[i]?).getD [.cls 0 []]) := by
          rw [Ty.substArgs_eq_map]
          cases hx : as'[i]? with
          | none => simp [hx, Ty.subst, Atom.subst]
          | some t => simp [hx]
        rw [h3]; exact h2

/-- A method with bounds of its own is the only one of its name. -/
theorem Program.wfBounds_unique {mt mt' : Method} {bs : List Ty} (hw : P.wfBounds mt = true)
    (hb : mt.bounds = some bs) (hm : mt ∈ P.methods) (hm' : mt' ∈ P.methods)
    (hn : mt'.name = mt.name) : mt' = mt := by
  simp only [Program.wfBounds, hb, Bool.and_eq_true, decide_eq_true_eq] at hw
  have hlen := hw.2
  have h1 : mt ∈ P.methods.filter (·.name == mt.name) := List.mem_filter.mpr ⟨hm, by simp⟩
  have h2 : mt' ∈ P.methods.filter (·.name == mt.name) := List.mem_filter.mpr ⟨hm', by simp [hn]⟩
  generalize P.methods.filter (·.name == mt.name) = l at hlen h1 h2
  match l, hlen, h1, h2 with
  | [x], _, h1, h2 =>
    rw [List.mem_singleton] at h1 h2; rw [h1, h2]
  | _ :: _ :: _, hlen, _, _ => simp at hlen

/-- A method with bounds of its own is neither `initialize` nor `==`. -/
theorem Program.wfBounds_name {mt : Method} {bs : List Ty} (hw : P.wfBounds mt = true)
    (hb : mt.bounds = some bs) : mt.name ≠ "initialize" ∧ mt.name ≠ "==" := by
  simp only [Program.wfBounds, hb, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hw
  exact ⟨hw.1.1.2, hw.1.2⟩

theorem Program.wfBounds_none_of_init {mt : Method} (hw : P.wfBounds mt = true)
    (hn : mt.name = "initialize" ∨ mt.name = "==") : mt.bounds = none := by
  cases hb : mt.bounds with
  | none => rfl
  | some bs =>
    have := Program.wfBounds_name hw hb
    rcases hn with h | h
    · exact absurd h this.1
    · exact absurd h this.2

/-- The bounds of a method's own type parameters are closed. -/
theorem Program.wfTparams_closed {mt : Method} (h : P.wfTparams mt = true) :
    ∀ b ∈ mt.tparams, Ty.closed b = true := by
  intro b hb
  simp only [Program.wfTparams, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  rcases h.2 with h0 | h0
  · rw [h0] at hb; cases hb
  · exact h0.1.1 b hb

/-- A method with own type parameters is not `initialize` nor `==`. -/
theorem Program.wfTparams_nil {mt : Method} (h : P.wfTparams mt = true)
    (hn : mt.name = "initialize" ∨ mt.name = "==") : mt.tparams = [] := by
  simp only [Program.wfTparams, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, bne_iff_ne] at h
  rcases h.2 with h0 | h0
  · exact h0
  · rcases hn with hn | hn
    · exact absurd hn h0.1.2
    · exact absurd hn h0.2

/-- The method a call finds, its type arguments given, seen through a
substitution of the view's and the call's arguments: the type arguments
are within the (closed) bounds still. -/
theorem Program.lookupAtT_subst (hwf : WfClasses P.classes) (htp : ∀ mt ∈ P.methods, P.wfTparams mt = true)
    {κ σ : List Ty} (hσ : ArgsIn P.classes κ σ) {k : Nat} {as targs : List Ty} {m : String} {mt : Method}
    (h : P.lookupAtT κ k as m targs = some mt) :
    P.lookupAtT [] k (Ty.substArgs σ as) m (Ty.substArgs σ targs) = some (mt.inst σ) := by
  unfold Program.lookupAtT at h ⊢
  cases hl : P.lookup k m with
  | none => simp [hl] at h
  | some mt0 =>
    simp only [hl, Option.bind_some] at h ⊢
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨as', ha, rfl⟩ := h
      have hcl := Program.wfTparams_closed (htp mt0 (Program.lookup_spec hl).1)
      have hchk : (Ty.substArgs σ targs).length = mt0.tparams.length ∧
          ∀ x ∈ (Ty.substArgs σ targs).zip mt0.tparams, x.1.le P.classes [] x.2 = true := by
        refine ⟨by rw [Ty.substArgs_eq_map, List.length_map]; exact hc.1, ?_⟩
        intro x hx
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
        rw [List.getElem?_zip_eq_some] at hi
        obtain ⟨h1, h2⟩ := hi
        rw [Ty.substArgs_eq_map, List.getElem?_map] at h1
        obtain ⟨t, ht, ht'⟩ := Option.map_eq_some_iff.mp h1
        have hle := hc.2 (t, x.2) (List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_zip_eq_some]; exact ⟨ht, h2⟩⟩)
        have h3 := Ty.subst_leK hwf σ (κ' := []) hσ hle
        rw [Ty.subst_closed_id σ _ (hcl _ (List.mem_of_getElem? h2))] at h3
        rw [← ht']; exact h3
      rw [if_pos (by
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
        exact ⟨hchk.1, fun x hx => hchk.2 x hx⟩)]
      rw [ClassTable.ancestorArgs_subst P.classes σ ha]
      simp only [Option.map_some, Option.some.injEq]
      rw [Method.inst_inst]; simp [Ty.substArgs_eq_map]
    · cases h

/-- `lookupAtT` is `lookup` instantiated, the type arguments as many as
the method's own parameters and within their bounds. -/
theorem Program.lookupAtT_spec {P : Program} {κ : List Ty} {k : Nat} {as targs : List Ty} {m : String}
    {mt : Method} (h : P.lookupAtT κ k as m targs = some mt) :
    ∃ mt0 bs, P.lookup k m = some mt0 ∧ P.classes.ancestorArgs k as mt0.owner = some bs ∧
      mt = mt0.inst (bs ++ targs) ∧ targs.length = mt0.tparams.length ∧
      ∀ x ∈ targs.zip mt0.tparams, x.1.le P.classes κ x.2 = true := by
  unfold Program.lookupAtT at h
  cases hl : P.lookup k m with
  | none => simp [hl] at h
  | some mt0 =>
    simp only [hl, Option.bind_some] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨bs, hbs, rfl⟩ := h
      exact ⟨mt0, bs, rfl, hbs, rfl, hc.1, fun x hx => hc.2 x hx⟩
    · cases h

theorem Ty.closedArgs_append : ∀ (as bs : List Ty), Ty.closedArgs as = true → Ty.closedArgs bs = true →
    Ty.closedArgs (as ++ bs) = true
  | [], _, _, h => h
  | a :: as, bs, h1, h2 => by
    simp only [List.cons_append, Ty.closedArgs, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, Ty.closedArgs_append as bs h1.2 h2⟩

/-- Below what the bounds hold at a position: below the bound used. -/
theorem Ty.le_boundOf {ct : ClassTable} (hwf : WfClasses ct) {t : Ty} {κ : List Ty} {i : Nat}
    (h : t.le ct [] (κ.getD i [.cls 0 []]) = true) : t.le ct [] (Ty.boundOf κ i) = true := by
  unfold Ty.boundOf
  split
  · exact h
  · exact Ty.le_top hwf _

theorem Ty.boundOf_congr {κ κ' : List Ty} {i j : Nat}
    (h : κ.getD i [.cls 0 []] = κ'.getD j [.cls 0 []]) : Ty.boundOf κ i = Ty.boundOf κ' j := by
  unfold Ty.boundOf; rw [h]

/-- A frame's arguments within its bounds: the class's (`σ`, as many as
the class has parameters, within `cb`), then the types of the method's
own type parameters, each within its bound. -/
theorem argsIn_tparams {ct : ClassTable} (hwf : WfClasses ct) {cb σ targs tps : List Ty} {n : Nat}
    (hσ : ArgsIn ct cb σ) (hσlen : σ.length = n) (hcb : cb.length ≤ n)
    (ht : ∀ j, Ty.le ct [] ((targs[j]?).getD [.cls 0 []]) (Ty.boundOf tps j) = true) :
    ArgsIn ct (cb ++ List.replicate (n - cb.length) [.cls 0 []] ++ tps) (σ ++ targs) := by
  intro i
  have hlen : (cb ++ List.replicate (n - cb.length) ([.cls 0 []] : Ty)).length = n := by simp; omega
  by_cases hi : i < n
  · rw [List.getElem?_append_left (by omega)]
    by_cases hi' : i < cb.length
    · rw [Ty.boundOf_congr (κ' := cb) (j := i) (by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hi', show i < cb.length + (n - cb.length) by omega])]
      exact hσ i
    · rw [Ty.boundOf_congr (κ' := []) (j := 0) (by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, show i < cb.length + (n - cb.length) by omega,
          List.getElem?_append_right (Nat.le_of_not_lt hi'), List.getElem?_replicate, show i - cb.length < n - cb.length by omega])]
      rw [Ty.boundOf_nil]; exact Ty.le_top hwf _
  · rw [List.getElem?_append_right (by omega)]
    rw [Ty.boundOf_congr (κ' := tps) (j := i - n) (by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hlen])]
    rw [hσlen]; exact ht (i - n)

/-! ### A program without such methods is checked as before

`Method.bounds` enters the check in three places: the bounds a body is
checked with (`Ctx.bounds`), the methods a call may run
(`Program.resolve`) and `Program.wfBounds`. For a program none of whose
methods has bounds of its own, each is what it was before the field
existed: the class's bounds (`Ctx.bounds_of_none`), the resolution
without the call's check (`resolveNoBounds`, kept here only to say so),
and nothing asked. -/

/-- `Program.resolve` as it was before methods had bounds of their own. -/
def Program.resolveNoBounds (P : Program) (κ : List Ty) (t : Ty) (m : String) : Option (List Method) :=
  if m == "initialize" then none else
  (Ty.expand κ t).mapM fun
    | .cls c as => if c == 0 || P.classes.kindOf c == .proc || P.classes.kindOf c == .builtin then none
      else P.lookupAt c as m
    | _ => none

theorem Program.boundsOkAt_of_no_bounds (h : ∀ mt ∈ P.methods, mt.bounds = none) (κ : List Ty) (c : Nat)
    (as : List Ty) (m : String) : P.boundsOkAt κ c as m = true := by
  cases hl : P.lookup c m with
  | none => simp [Program.boundsOkAt, hl]
  | some mt => exact Program.boundsOkAt_of_none hl (h mt (Program.lookup_spec hl).1)

theorem Program.resolve_of_no_bounds (h : ∀ mt ∈ P.methods, mt.bounds = none)
    (ht : ∀ mt ∈ P.methods, mt.tparams = []) (κ : List Ty) (t : Ty)
    (m : String) : P.resolve κ t m = P.resolveNoBounds κ t m := by
  unfold Program.resolve Program.resolveNoBounds
  split
  · rfl
  · congr 1
    funext a
    cases a <;> simp [Program.boundsOkAt_of_no_bounds h,
      Program.lookupAtT_nil _ _ _ _ fun mt hl => ht mt (Program.lookup_spec hl).1]

/-- A program none of whose methods has type parameters of its own asks
nothing of them. -/
theorem Program.wfTparams_of_nil (ht : ∀ mt ∈ P.methods, mt.tparams = []) {mt : Method}
    (h : mt.tparams = []) : P.wfTparams mt = true := by
  simp only [Program.wfTparams, h, List.isEmpty_nil, Bool.true_or, Bool.and_true, Bool.or_eq_true,
    List.all_eq_true]
  refine Or.inr fun d _ => ?_
  cases hl : P.lookup d mt.name with
  | none => rfl
  | some sup => simp [ht sup (Program.lookup_spec hl).1]

/-- Nor has its context more parameters than the class's. -/
theorem Ctx.nparams_of_nil {c : Ctx} (h : c.meth.tparams = []) :
    c.nparams = (c.ct.selfArgs c.meth.owner).length := by
  simp [Ctx.nparams, h]

theorem Program.wfBounds_of_none {mt : Method} (h : mt.bounds = none) : P.wfBounds mt = true := by
  simp [Program.wfBounds, h]

end QuarzCore
