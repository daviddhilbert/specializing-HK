import SpecializingHK.PaperI.Section4.Borel

/-!
# Paper I, Convention 4.2 and Definition 4.10: codes of disjoint unions and products

The codes below implement disjoint unions and products by combining formulas (Convention 4.2).
In a binary disjoint union (`RVCode.sum`, `VFCode.sum`), the two RV coordinate blocks are
concatenated (padding the unused block with `1`) and the last RV coordinate carries the `RV_∞` tag
`1` or `∞` (which are distinct in every `L ∈ 𝔏`; Convention 4.2 gives tags in `RV`, e.g.
`1, rv(ϖ), …`, as examples). Forms and `f` are combined as in Convention 4.2, so evaluation and
volume are additive and multiplicative in every `L ∈ 𝔏` as in Definition 4.10.
Multiplicativity of volume uses Tonelli's theorem, with `0 · ∞ = 0`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

variable {p q k k' : ℕ}

/-! ## Code operations -/

private def rvMap {P : Type} {m n : ℕ} (g : Fin m → Fin n) : P ⊕ Fin m → P ⊕ Fin n :=
  Sum.map id g

private def vfMap {P : Type} {a b m n : ℕ} (f : Fin a → Fin b) (g : Fin m → Fin n) :
    P ⊕ (Fin a ⊕ Fin m) → P ⊕ (Fin b ⊕ Fin n) :=
  Sum.map id (Sum.map f g)

private def leftWithTag {m n : ℕ} (i : Fin m) : Fin (m + n + 1) :=
  Fin.castAdd 1 (Fin.castAdd n i)

private def rightWithTag {m n : ℕ} (i : Fin n) : Fin (m + n + 1) :=
  Fin.castAdd 1 (Fin.natAdd m i)

private def tagIndex (m n : ℕ) : Fin (m + n + 1) :=
  Fin.natAdd (m + n) (0 : Fin 1)

private def isOne {α : Type} (i : α) : LRVpt.Formula α :=
  (Term.var i).equal PtTerm.rvOne

private def isZero {α : Type} (i : α) : LRVpt.Formula α :=
  (Term.var i).equal PtTerm.rvZero

private def padded {α β : Type} [Finite β] (g : β → α) : LRVpt.Formula α :=
  Formula.iInf fun i => isOne (g i)

private def branches {α : Type} (on off φ ψ : LRVpt.Formula α) : LRVpt.Formula α :=
  (on ⊓ φ) ⊔ (off ⊓ ψ)

private def FormCode.join {α : Type} (ω η : FormCode α) : FormCode α :=
  ⟨ω.r + η.r, Fin.append ω.pres η.pres⟩

private def FormCode.guard {α : Type} (ω : FormCode α)
    (on off : LRVpt.Formula α) : FormCode α :=
  ⟨ω.r, fun j =>
    ⟨(ω.pres j).n, (ω.pres j).pos,
      branches (on.relabel Sum.inl) (off.relabel Sum.inl)
        (ω.pres j).graph (isOne (Sum.inr 0))⟩⟩

/-- The disjoint union `𝐔 ⊎ 𝐕` of two objects of `μRV[k]`. -/
def RVCode.sum (U V : RVCode p q k) : RVCode p q k :=
  let l := rvMap (leftWithTag (n := V.m))
  let r := rvMap (rightWithTag (m := U.m))
  let τ := Sum.inr (tagIndex U.m V.m)
  { m := U.m + V.m + 1
    dom := branches (isOne τ) (isZero τ)
      (U.dom.relabel l ⊓ padded (Sum.inr ∘ rightWithTag (m := U.m)))
      (V.dom.relabel r ⊓ padded (Sum.inr ∘ leftWithTag (n := V.m)))
    graph := branches (isOne (Sum.inl τ)) (isZero (Sum.inl τ))
      (U.graph.relabel (Sum.map l id)) (V.graph.relabel (Sum.map r id))
    form := ((U.form.relabel l).guard (isOne τ) (isZero τ)).join
      ((V.form.relabel r).guard (isZero τ) (isOne τ)) }

/-- The product `𝐔 × 𝐕` of objects of `μRV[k]` and `μRV[k']`. -/
def RVCode.prod (U : RVCode p q k) (V : RVCode p q k') : RVCode p q (k + k') :=
  let l := rvMap (Fin.castAdd V.m)
  let r := rvMap (Fin.natAdd U.m)
  { m := U.m + V.m
    dom := U.dom.relabel l ⊓ V.dom.relabel r
    graph := U.graph.relabel (Sum.map l (Fin.castAdd k')) ⊓
      V.graph.relabel (Sum.map r (Fin.natAdd k))
    form := (U.form.relabel l).join (V.form.relabel r) }

/-- The disjoint union `𝐀 ⊎ 𝐁` of two objects of `μVF[k]`. -/
def VFCode.sum (A B : VFCode p q k) : VFCode p q k :=
  let l := vfMap id (leftWithTag (n := B.m))
  let r := vfMap id (rightWithTag (m := A.m))
  let τ := Sum.inr (Sum.inr (tagIndex A.m B.m))
  { m := A.m + B.m + 1
    dom := branches (isOne τ) (isZero τ)
      (A.dom.relabel l ⊓ padded (Sum.inr ∘ Sum.inr ∘ rightWithTag (m := A.m)))
      (B.dom.relabel r ⊓ padded (Sum.inr ∘ Sum.inr ∘ leftWithTag (n := B.m)))
    form := ((A.form.relabel l).guard (isOne τ) (isZero τ)).join
      ((B.form.relabel r).guard (isZero τ) (isOne τ)) }

/-- The product `𝐀 × 𝐁` of objects of `μVF[k]` and `μVF[k']`. -/
def VFCode.prod (A : VFCode p q k) (B : VFCode p q k') : VFCode p q (k + k') :=
  let l := vfMap (Fin.castAdd k') (Fin.castAdd B.m)
  let r := vfMap (Fin.natAdd k) (Fin.natAdd A.m)
  { m := A.m + B.m
    dom := A.dom.relabel l ⊓ B.dom.relabel r
    form := (A.form.relabel l).join (B.form.relabel r) }

private theorem isOne_qf {α : Type} (i : α) : (isOne i).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

private theorem isZero_qf {α : Type} (i : α) : (isZero i).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

private theorem padded_qf {α β : Type} [Finite β] (g : β → α) : (padded g).IsQF := by
  have fold (xs : List β) : ((xs.map fun i => isOne (g i)).foldr (· ⊓ ·) ⊤).IsQF := by
    induction xs with
    | nil => exact BoundedFormula.IsQF.top
    | cons i xs ih => exact (isOne_qf (g i)).inf ih
  exact fold _

private theorem branches_qf {α : Type} {on off φ ψ : LRVpt.Formula α}
    (hon : on.IsQF) (hoff : off.IsQF) (hφ : φ.IsQF) (hψ : ψ.IsQF) :
    (branches on off φ ψ).IsQF :=
  (hon.inf hφ).sup (hoff.inf hψ)

private theorem form_relabel_qf {α β : Type} {ω : FormCode α} (h : ω.IsQF) (g : α → β) :
    (ω.relabel g).IsQF :=
  fun j => (h j).relabel (Sum.inl ∘ Sum.map g id)

private theorem form_join_qf {α : Type} {ω η : FormCode α} (hω : ω.IsQF) (hη : η.IsQF) :
    (ω.join η).IsQF := by
  intro j
  change (Fin.append ω.pres η.pres j).IsQF
  refine Fin.addCases ?_ ?_ j
  · intro i
    rw [Fin.append_left]
    exact hω i
  · intro i
    rw [Fin.append_right]
    exact hη i

private theorem form_guard_qf {α : Type} {ω : FormCode α} {on off : LRVpt.Formula α}
    (h : ω.IsQF) (hon : on.IsQF) (hoff : off.IsQF) : (ω.guard on off).IsQF :=
  fun j => branches_qf (hon.relabel (Sum.inl ∘ Sum.inl))
    (hoff.relabel (Sum.inl ∘ Sum.inl)) (h j) (isOne_qf _)

theorem RVCode.sum_isQF {U V : RVCode p q k} (hU : U.IsQF) (hV : V.IsQF) : (U.sum V).IsQF :=
  ⟨branches_qf (isOne_qf _) (isZero_qf _)
    ((hU.1.relabel (Sum.inl ∘ _)).inf (padded_qf _))
    ((hV.1.relabel (Sum.inl ∘ _)).inf (padded_qf _)),
    branches_qf (isOne_qf _) (isZero_qf _)
      (hU.2.1.relabel (Sum.inl ∘ _)) (hV.2.1.relabel (Sum.inl ∘ _)),
    form_join_qf (form_guard_qf (form_relabel_qf hU.2.2 _) (isOne_qf _) (isZero_qf _))
      (form_guard_qf (form_relabel_qf hV.2.2 _) (isZero_qf _) (isOne_qf _))⟩

theorem RVCode.prod_isQF {U : RVCode p q k} {V : RVCode p q k'} (hU : U.IsQF) (hV : V.IsQF) :
    (U.prod V).IsQF :=
  ⟨(hU.1.relabel (Sum.inl ∘ _)).inf (hV.1.relabel (Sum.inl ∘ _)),
    (hU.2.1.relabel (Sum.inl ∘ _)).inf (hV.2.1.relabel (Sum.inl ∘ _)),
    form_join_qf (form_relabel_qf hU.2.2 _) (form_relabel_qf hV.2.2 _)⟩

theorem VFCode.sum_isQF {A B : VFCode p q k} (hA : A.IsQF) (hB : B.IsQF) : (A.sum B).IsQF :=
  ⟨branches_qf (isOne_qf _) (isZero_qf _)
    ((hA.1.relabel (Sum.inl ∘ _)).inf (padded_qf _))
    ((hB.1.relabel (Sum.inl ∘ _)).inf (padded_qf _)),
    form_join_qf (form_guard_qf (form_relabel_qf hA.2 _) (isOne_qf _) (isZero_qf _))
      (form_guard_qf (form_relabel_qf hB.2 _) (isZero_qf _) (isOne_qf _))⟩

theorem VFCode.prod_isQF {A : VFCode p q k} {B : VFCode p q k'} (hA : A.IsQF) (hB : B.IsQF) :
    (A.prod B).IsQF :=
  ⟨(hA.1.relabel (Sum.inl ∘ _)).inf (hB.1.relabel (Sum.inl ∘ _)),
    form_join_qf (form_relabel_qf hA.2 _) (form_relabel_qf hB.2 _)⟩

/-! ## Semantics of relabeling and guards -/

private theorem holds_relabel {α β : Type} (L : PointedLocalField) (φ : LRVpt.Formula α)
    (g : α → β) (a : β → L.K) :
    Holds L.pt (φ.relabel g) a ↔ Holds L.pt φ (a ∘ g) :=
  Formula.realize_relabel (M := Pointed L.K L.pt)

private theorem holds_inf {α : Type} (L : PointedLocalField) (φ ψ : LRVpt.Formula α)
    (a : α → L.K) :
    Holds L.pt (φ ⊓ ψ) a ↔ Holds L.pt φ a ∧ Holds L.pt ψ a :=
  Formula.realize_inf (M := Pointed L.K L.pt)

private theorem holds_branches {α : Type} (L : PointedLocalField)
    (on off φ ψ : LRVpt.Formula α) (a : α → L.K) :
    Holds L.pt (branches on off φ ψ) a ↔
      (Holds L.pt on a ∧ Holds L.pt φ a) ∨ (Holds L.pt off a ∧ Holds L.pt ψ a) := by
  exact (Formula.realize_sup (M := Pointed L.K L.pt)).trans
    (or_congr (holds_inf L on φ a) (holds_inf L off ψ a))

private theorem holds_isOne {α : Type} (L : PointedLocalField) (a : α → L.K) (i : α) :
    Holds L.pt (isOne i) a ↔ a i = Sum.inr (some 1) :=
  Formula.realize_equal (M := Pointed L.K L.pt)

private theorem holds_isZero {α : Type} (L : PointedLocalField) (a : α → L.K) (i : α) :
    Holds L.pt (isZero i) a ↔ a i = Sum.inr none :=
  Formula.realize_equal (M := Pointed L.K L.pt)

private theorem holds_padded {α β : Type} [Finite β] (L : PointedLocalField) (g : β → α)
    (a : α → L.K) :
    Holds L.pt (padded g) a ↔ ∀ i, a (g i) = Sum.inr (some 1) := by
  exact (Formula.realize_iInf (M := Pointed L.K L.pt)).trans
    (forall_congr' fun i => holds_isOne L a (g i))

private theorem sumElim_comp_map {α β γ δ X : Type} (a : γ → X) (b : δ → X)
    (f : α → γ) (g : β → δ) :
    Sum.elim a b ∘ Sum.map f g = Sum.elim (a ∘ f) (b ∘ g) := by
  funext i
  cases i <;> rfl

private theorem form_relabel_value {α β : Type} (ω : FormCode α) (g : α → β)
    (L : PointedLocalField) (a : β → L.K) :
    (ω.relabel g).valueL L a = ω.valueL L (a ∘ g) := by
  apply Finset.sum_congr rfl
  intro j _
  have h : ((ω.pres j).relabel g).HoldsL L a = (ω.pres j).HoldsL L (a ∘ g) := by
    funext t
    apply propext
    simp only [PresCode.HoldsL, PresCode.relabel, holds_relabel, sumElim_comp_map,
      Function.comp_id]
  change ((ω.pres j).relabel g).valueL L a = _
  rw [PresCode.valueL, PresCode.valueL, h]
  rfl

private theorem form_join_value {α : Type} (ω η : FormCode α) (L : PointedLocalField)
    (a : α → L.K) :
    (ω.join η).valueL L a = ω.valueL L a + η.valueL L a := by
  change (∑ j : Fin (ω.r + η.r), (Fin.append ω.pres η.pres j).valueL L a) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, FormCode.valueL]

private theorem holds_guard {α : Type} (ω : FormCode α) (on off : LRVpt.Formula α)
    (L : PointedLocalField) (a : α → L.K) (j : Fin ω.r) (t : RVLUnit L.carrier) :
    ((ω.guard on off).pres j).HoldsL L a t ↔
      (Holds L.pt on a ∧ (ω.pres j).HoldsL L a t) ∨ (Holds L.pt off a ∧ t = 1) := by
  change Holds L.pt (branches _ _ _ _) _ ↔ _
  simp only [holds_branches, holds_relabel, Sum.elim_comp_inl, holds_isOne, Sum.elim_inr,
    PointedLocalField.rvPt, Sum.inr.injEq, Option.some.injEq, PresCode.HoldsL]

private theorem form_guard_on {α : Type} (ω : FormCode α) (on off : LRVpt.Formula α)
    (L : PointedLocalField) (a : α → L.K)
    (hon : Holds L.pt on a) (hoff : ¬ Holds L.pt off a) :
    (ω.guard on off).valueL L a = ω.valueL L a := by
  apply Finset.sum_congr rfl
  intro j _
  change Fin ω.r at j
  have h : ((ω.guard on off).pres j).HoldsL L a = (ω.pres j).HoldsL L a := by
    funext t
    apply propext
    simp only [holds_guard, hon, hoff, true_and, false_and, or_false]
  rw [PresCode.valueL, PresCode.valueL, h]
  rfl

private theorem form_guard_off {α : Type} (ω : FormCode α) (on off : LRVpt.Formula α)
    (L : PointedLocalField) (a : α → L.K)
    (hon : ¬ Holds L.pt on a) (hoff : Holds L.pt off a) :
    (ω.guard on off).valueL L a = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  change Fin ω.r at j
  have h : ∃! t : RVLUnit L.carrier, ((ω.guard on off).pres j).HoldsL L a t := by
    simp only [holds_guard, hon, hoff, false_and, true_and, false_or, existsUnique_eq]
  have he : h.choose = 1 := by
    simpa only [holds_guard, hon, hoff, false_and, true_and, false_or] using h.choose_spec.1
  rw [PresCode.valueL, dite_eq_left h, he]
  rw [vrvZ_rv one_ne_zero (ACVFQE.Models.ConcreteValued.rv_one (vL L.carrier)), ordZ_one]
  simp only [Int.cast_zero, zero_div, WithTop.coe_zero]

private theorem qpowQ_add (L : PointedLocalField) (a b : WithTop ℚ) :
    qpowQ L.carrier (a + b) = qpowQ L.carrier a * qpowQ L.carrier b := by
  have hq : (Section2.q L.carrier : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;>
    simp only [WithTop.top_add, WithTop.add_top, ← WithTop.coe_add, qpowQ, zero_mul, mul_zero]
  rw [Rat.cast_add, neg_add, ENNReal.rpow_add _ _ hq (ENNReal.natCast_ne_top _)]

/-! ## Domains, forms, and graph values -/

private def taggedTuple {α : Type} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) (r : α) :
    Fin (m + n + 1) → α :=
  Fin.append (Fin.append u v) (fun _ => r)

private theorem taggedTuple_left {α : Type} {m n : ℕ}
    (u : Fin m → α) (v : Fin n → α) (r : α) :
    taggedTuple u v r ∘ leftWithTag = u := by
  funext i
  simp only [Function.comp_apply, taggedTuple, leftWithTag, Fin.append_left]

private theorem taggedTuple_right {α : Type} {m n : ℕ}
    (u : Fin m → α) (v : Fin n → α) (r : α) :
    taggedTuple u v r ∘ rightWithTag = v := by
  funext i
  simp only [Function.comp_apply, taggedTuple, rightWithTag, Fin.append_left, Fin.append_right]

private theorem taggedTuple_tag {α : Type} {m n : ℕ}
    (u : Fin m → α) (v : Fin n → α) (r : α) :
    taggedTuple u v r (tagIndex m n) = r := by
  simp only [taggedTuple, tagIndex, Fin.append_right]

private theorem rv_assign_relabel (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) {m n : ℕ}
    (u : Fin m → L.RV) (g : Fin n → Fin m) :
    Sum.elim (L.assign b c) (L.rvAssign u) ∘ rvMap g =
      Sum.elim (L.assign b c) (L.rvAssign (u ∘ g)) := by
  funext i
  cases i <;> rfl

private theorem vf_assign_relabel (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) {a d m n : ℕ}
    (x : Fin a → L.carrier) (u : Fin m → L.RV) (f : Fin d → Fin a) (g : Fin n → Fin m) :
    Sum.elim (L.assign b c) (L.assign x u) ∘ vfMap f g =
      Sum.elim (L.assign b c) (L.assign (x ∘ f) (u ∘ g)) := by
  funext i
  rcases i with i | (i | i) <;> rfl

private theorem append_comp_left {α : Type} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    Fin.append u v ∘ Fin.castAdd n = u := by
  funext i
  exact Fin.append_left u v i

private theorem append_comp_right {α : Type} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    Fin.append u v ∘ Fin.natAdd m = v := by
  funext i
  exact Fin.append_right u v i

private theorem rv_sum_mem (U V : RVCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (u : Fin U.m → L.RV) (v : Fin V.m → L.RV) (r : L.RV) :
    taggedTuple u v r ∈ (U.sum V).pointsL L b c ↔
      (r = some 1 ∧ u ∈ U.pointsL L b c ∧ v = fun _ => some 1) ∨
      (r = none ∧ v ∈ V.pointsL L b c ∧ u = fun _ => some 1) := by
  change Holds L.pt (U.sum V).dom ((U.sum V).assignL L b c (taggedTuple u v r)) ↔ _
  simp only [RVCode.pointsL, Set.mem_ofPred_eq, RVCode.sum, holds_branches, holds_inf,
    holds_relabel, holds_padded, holds_isOne, holds_isZero, RVCode.assignL,
    rv_assign_relabel, taggedTuple_left, taggedTuple_right]
  simp only [Function.comp_apply, Sum.elim_inr, PointedLocalField.rvAssign, Sum.inr.injEq,
    taggedTuple_tag, funext_iff]
  simp only [taggedTuple, leftWithTag, rightWithTag, Fin.append_left, Fin.append_right]

private theorem vf_sum_mem (A B : VFCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (x : Fin k → L.carrier)
    (u : Fin A.m → L.RV) (v : Fin B.m → L.RV) (r : L.RV) :
    x ∈ (A.sum B).fibreL L b c (taggedTuple u v r) ↔
      (r = some 1 ∧ x ∈ A.fibreL L b c u ∧ v = fun _ => some 1) ∨
      (r = none ∧ x ∈ B.fibreL L b c v ∧ u = fun _ => some 1) := by
  change Holds L.pt (A.sum B).dom ((A.sum B).assignL L b c x (taggedTuple u v r)) ↔ _
  simp only [VFCode.fibreL, Set.mem_ofPred_eq, VFCode.sum, holds_branches, holds_inf,
    holds_relabel, holds_padded, holds_isOne, holds_isZero, VFCode.assignL,
    vf_assign_relabel, taggedTuple_left, taggedTuple_right, Function.comp_id]
  simp only [Function.comp_apply, Sum.elim_inr, PointedLocalField.assign, mixedAssign,
    Sum.inr.injEq, taggedTuple_tag, funext_iff]
  simp only [taggedTuple, leftWithTag, rightWithTag, Fin.append_left, Fin.append_right]

private theorem rv_prod_mem (U : RVCode p q k) (V : RVCode p q k') (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin U.m → L.RV) (v : Fin V.m → L.RV) :
    Fin.append u v ∈ (U.prod V).pointsL L b c ↔
      u ∈ U.pointsL L b c ∧ v ∈ V.pointsL L b c := by
  change Holds L.pt (U.prod V).dom ((U.prod V).assignL L b c (Fin.append u v)) ↔ _
  simp only [RVCode.pointsL, Set.mem_ofPred_eq, RVCode.prod, holds_inf, holds_relabel,
    RVCode.assignL, rv_assign_relabel, append_comp_left, append_comp_right]

private theorem vf_prod_mem (A : VFCode p q k) (B : VFCode p q k') (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (x : Fin k → L.carrier)
    (y : Fin k' → L.carrier) (u : Fin A.m → L.RV) (v : Fin B.m → L.RV) :
    Fin.append x y ∈ (A.prod B).fibreL L b c (Fin.append u v) ↔
      x ∈ A.fibreL L b c u ∧ y ∈ B.fibreL L b c v := by
  simp only [VFCode.fibreL, Set.mem_ofPred_eq, VFCode.prod, holds_inf, holds_relabel,
    VFCode.assignL, vf_assign_relabel, append_comp_left, append_comp_right]

private theorem rv_prod_form (U : RVCode p q k) (V : RVCode p q k') (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin U.m → L.RV) (v : Fin V.m → L.RV) :
    (U.prod V).formL L b c (Fin.append u v) = U.formL L b c u + V.formL L b c v := by
  simp only [RVCode.formL, RVCode.prod, form_join_value, form_relabel_value, RVCode.assignL,
    rv_assign_relabel, append_comp_left, append_comp_right]

private theorem vf_prod_form (A : VFCode p q k) (B : VFCode p q k') (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (x : Fin k → L.carrier)
    (y : Fin k' → L.carrier) (u : Fin A.m → L.RV) (v : Fin B.m → L.RV) :
    (A.prod B).formL L b c (Fin.append x y) (Fin.append u v) =
      A.formL L b c x u + B.formL L b c y v := by
  simp only [VFCode.formL, VFCode.prod, form_join_value, form_relabel_value, VFCode.assignL,
    vf_assign_relabel, append_comp_left, append_comp_right]

private theorem sum_form_values {α : Type} (ω η : FormCode α) (i : α)
    (L : PointedLocalField) (a : α → L.K) :
    let form := (ω.guard (isOne i) (isZero i)).join (η.guard (isZero i) (isOne i))
    (a i = Sum.inr (some 1) → form.valueL L a = ω.valueL L a) ∧
      (a i = Sum.inr none → form.valueL L a = η.valueL L a) := by
  dsimp only
  rw [form_join_value]
  constructor
  · intro h
    have hon := (holds_isOne L a i).2 h
    have hoff : ¬ Holds L.pt (isZero i) a := by
      rw [holds_isZero, h]
      exact fun h' => Option.some_ne_none _ (Sum.inr.inj h')
    rw [form_guard_on ω _ _ L a hon hoff, form_guard_off η _ _ L a hoff hon, add_zero]
  · intro h
    have hon := (holds_isZero L a i).2 h
    have hoff : ¬ Holds L.pt (isOne i) a := by
      rw [holds_isOne, h]
      exact fun h' => Option.some_ne_none _ (Sum.inr.inj h').symm
    rw [form_guard_off ω _ _ L a hoff hon, form_guard_on η _ _ L a hon hoff, zero_add]

private theorem rv_sum_form (U V : RVCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin U.m → L.RV) (v : Fin V.m → L.RV) :
    (U.sum V).formL L b c (taggedTuple u v (some 1)) = U.formL L b c u ∧
    (U.sum V).formL L b c (taggedTuple u v none) = V.formL L b c v := by
  let l := rvMap (P := Fin p ⊕ Fin q) (leftWithTag (m := U.m) (n := V.m))
  let r := rvMap (P := Fin p ⊕ Fin q) (rightWithTag (m := U.m) (n := V.m))
  let τ : (Fin p ⊕ Fin q) ⊕ Fin (U.m + V.m + 1) := Sum.inr (tagIndex U.m V.m)
  have h (t : L.RV) := sum_form_values (U.form.relabel l) (V.form.relabel r) τ L
    ((U.sum V).assignL L b c (taggedTuple u v t))
  have ht (t : L.RV) : (U.sum V).assignL L b c (taggedTuple u v t) τ = Sum.inr t :=
    congrArg Sum.inr (taggedTuple_tag u v t)
  constructor
  · refine ((h (some 1)).1 (ht _)).trans ((form_relabel_value U.form l L _).trans ?_)
    change U.form.valueL L
      (Sum.elim (L.assign b c) (L.rvAssign (taggedTuple u v (some 1))) ∘ l) = _
    simp only [l, RVCode.formL, RVCode.assignL, rv_assign_relabel, taggedTuple_left]
  · refine ((h none).2 (ht _)).trans ((form_relabel_value V.form r L _).trans ?_)
    change V.form.valueL L
      (Sum.elim (L.assign b c) (L.rvAssign (taggedTuple u v none)) ∘ r) = _
    simp only [r, RVCode.formL, RVCode.assignL, rv_assign_relabel, taggedTuple_right]

private theorem vf_sum_form (A B : VFCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (x : Fin k → L.carrier)
    (u : Fin A.m → L.RV) (v : Fin B.m → L.RV) :
    (A.sum B).formL L b c x (taggedTuple u v (some 1)) = A.formL L b c x u ∧
    (A.sum B).formL L b c x (taggedTuple u v none) = B.formL L b c x v := by
  let l := vfMap (P := Fin p ⊕ Fin q) (id : Fin k → Fin k)
    (leftWithTag (m := A.m) (n := B.m))
  let r := vfMap (P := Fin p ⊕ Fin q) (id : Fin k → Fin k)
    (rightWithTag (m := A.m) (n := B.m))
  let τ : (Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (A.m + B.m + 1)) :=
    Sum.inr (Sum.inr (tagIndex A.m B.m))
  have h (t : L.RV) := sum_form_values (A.form.relabel l) (B.form.relabel r) τ L
    ((A.sum B).assignL L b c x (taggedTuple u v t))
  have ht (t : L.RV) : (A.sum B).assignL L b c x (taggedTuple u v t) τ = Sum.inr t :=
    congrArg Sum.inr (taggedTuple_tag u v t)
  constructor
  · refine ((h (some 1)).1 (ht _)).trans ((form_relabel_value A.form l L _).trans ?_)
    change A.form.valueL L
      (Sum.elim (L.assign b c) (L.assign x (taggedTuple u v (some 1))) ∘ l) = _
    simp only [l, VFCode.formL, VFCode.assignL, vf_assign_relabel, Function.comp_id,
      taggedTuple_left]
  · refine ((h none).2 (ht _)).trans ((form_relabel_value B.form r L _).trans ?_)
    change B.form.valueL L
      (Sum.elim (L.assign b c) (L.assign x (taggedTuple u v none)) ∘ r) = _
    simp only [r, VFCode.formL, VFCode.assignL, vf_assign_relabel, Function.comp_id,
      taggedTuple_right]

private theorem rv_sum_graph (U V : RVCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin U.m → L.RV) (v : Fin V.m → L.RV)
    (r : L.RV) (s : Fin k → RVLUnit L.carrier) :
    Holds L.pt (U.sum V).graph
        (Sum.elim ((U.sum V).assignL L b c (taggedTuple u v r)) (fun i => L.rvPt (s i))) ↔
      (r = some 1 ∧ Holds L.pt U.graph
        (Sum.elim (U.assignL L b c u) (fun i => L.rvPt (s i)))) ∨
      (r = none ∧ Holds L.pt V.graph
        (Sum.elim (V.assignL L b c v) (fun i => L.rvPt (s i)))) := by
  simp only [RVCode.sum, holds_branches, holds_relabel, holds_isOne, holds_isZero,
    sumElim_comp_map, Function.comp_id, RVCode.assignL, rv_assign_relabel, taggedTuple_left,
    taggedTuple_right, Sum.elim_inl, Sum.elim_inr, PointedLocalField.rvAssign, taggedTuple_tag,
    Sum.inr.injEq]

private theorem rv_prod_graph (U : RVCode p q k) (V : RVCode p q k') (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin U.m → L.RV) (v : Fin V.m → L.RV)
    (s : Fin k → RVLUnit L.carrier) (t : Fin k' → RVLUnit L.carrier) :
    Holds L.pt (U.prod V).graph
        (Sum.elim ((U.prod V).assignL L b c (Fin.append u v))
          (fun i => L.rvPt (Fin.append s t i))) ↔
      Holds L.pt U.graph (Sum.elim (U.assignL L b c u) (fun i => L.rvPt (s i))) ∧
      Holds L.pt V.graph (Sum.elim (V.assignL L b c v) (fun i => L.rvPt (t i))) := by
  simp only [RVCode.prod, holds_inf, holds_relabel, sumElim_comp_map, RVCode.assignL,
    rv_assign_relabel, append_comp_left, append_comp_right]
  simp only [Function.comp_def, Fin.append_left, Fin.append_right]

private theorem graphValue_some {α : Type} {n : ℕ}
    (φ : LRVpt.Formula (α ⊕ Fin n)) (L : PointedLocalField) (a : α → L.K)
    (s : Fin n → RVLUnit L.carrier) :
    graphValueL φ L a = some s ↔ ∀ t : Fin n → RVLUnit L.carrier,
      Holds L.pt φ (Sum.elim a (fun i => L.rvPt (t i))) ↔ t = s := by
  classical
  let P (t : Fin n → RVLUnit L.carrier) :=
    Holds L.pt φ (Sum.elim a (fun i => L.rvPt (t i)))
  change (if h : ∃! t, P t then some h.choose else none) = some s ↔ ∀ t, P t ↔ t = s
  by_cases h : ∃! t, P t
  · rw [dite_eq_left h, Option.some.injEq]
    refine ⟨?_, fun hs => (hs h.choose).1 h.choose_spec.1⟩
    rintro rfl t
    exact ⟨h.choose_spec.2 t, fun ht => ht ▸ h.choose_spec.1⟩
  · rw [dite_eq_right h]
    exact ⟨nofun, fun hs => (h ⟨s, (hs s).2 rfl, fun t => (hs t).1⟩).elim⟩

private theorem graphValue_congr {α β : Type} {n : ℕ}
    (φ : LRVpt.Formula (α ⊕ Fin n)) (ψ : LRVpt.Formula (β ⊕ Fin n))
    (L : PointedLocalField) (a : α → L.K) (b : β → L.K)
    (h : ∀ s : Fin n → RVLUnit L.carrier,
      Holds L.pt φ (Sum.elim a (fun i => L.rvPt (s i))) ↔
      Holds L.pt ψ (Sum.elim b (fun i => L.rvPt (s i)))) :
    graphValueL φ L a = graphValueL ψ L b := by
  apply Option.ext
  intro s
  rw [graphValue_some, graphValue_some]
  exact forall_congr' fun t => iff_congr (h t) Iff.rfl

private theorem rv_sum_weight (U V : RVCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin U.m → L.RV) (v : Fin V.m → L.RV) :
    (U.sum V).weightL L b c (taggedTuple u v (some 1)) = U.weightL L b c u ∧
    (U.sum V).weightL L b c (taggedTuple u v none) = V.weightL L b c v := by
  have hl : (U.sum V).fL L b c (taggedTuple u v (some 1)) = U.fL L b c u := by
    apply graphValue_congr
    intro s
    rw [rv_sum_graph]
    simp only [Option.some_ne_none, false_and, or_false, true_and]
  have hr : (U.sum V).fL L b c (taggedTuple u v none) = V.fL L b c v := by
    apply graphValue_congr
    intro s
    rw [rv_sum_graph]
    simp only [Ne.symm (Option.some_ne_none (1 : RVLUnit L.carrier)), false_and, false_or,
      true_and]
  have hf := rv_sum_form U V L b c u v
  constructor
  · unfold RVCode.weightL
    rw [hl, hf.1]
  · unfold RVCode.weightL
    rw [hr, hf.2]

private theorem unique_pair {X Y : Type} (P : X → Prop) (Q : Y → Prop)
    (x : X) (y : Y) :
    (∀ z : X × Y, (P z.1 ∧ Q z.2) ↔ z = (x, y)) ↔
      (∀ a, P a ↔ a = x) ∧ (∀ b, Q b ↔ b = y) := by
  constructor
  · intro h
    have hpq := (h (x, y)).2 rfl
    exact ⟨fun a => ⟨fun ha => congrArg Prod.fst ((h (a, y)).1 ⟨ha, hpq.2⟩),
        fun ha => ha.symm ▸ hpq.1⟩,
      fun b => ⟨fun hb => congrArg Prod.snd ((h (x, b)).1 ⟨hpq.1, hb⟩),
        fun hb => hb.symm ▸ hpq.2⟩⟩
  · rintro ⟨hp, hq⟩ ⟨a, b⟩
    rw [hp a, hq b, Prod.mk.injEq]

private theorem rv_prod_fL (U : RVCode p q k) (V : RVCode p q k') (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin U.m → L.RV) (v : Fin V.m → L.RV) :
    (U.prod V).fL L b c (Fin.append u v) =
      Option.map₂ Fin.append (U.fL L b c u) (V.fL L b c v) := by
  let e := Fin.appendEquiv (α := RVLUnit L.carrier) k k'
  apply Option.ext
  intro z
  obtain ⟨⟨s, t⟩, rfl⟩ := e.surjective z
  have hm :
      Option.map₂ Fin.append (U.fL L b c u) (V.fL L b c v) = some (Fin.append s t) ↔
        U.fL L b c u = some s ∧ V.fL L b c v = some t := by
    rw [Option.map₂_eq_some_iff]
    constructor
    · rintro ⟨s', t', hs, ht, he⟩
      have he' : (s', t') = (s, t) := e.injective he
      rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
      exact ⟨hs, ht⟩
    · exact fun h => ⟨s, t, h.1, h.2, rfl⟩
  change (U.prod V).fL L b c (Fin.append u v) = some (Fin.append s t) ↔
    Option.map₂ Fin.append (U.fL L b c u) (V.fL L b c v) = some (Fin.append s t)
  rw [hm]
  unfold RVCode.fL
  rw [graphValue_some, graphValue_some, graphValue_some, e.surjective.forall]
  refine (forall_congr' fun z => ?_).trans (unique_pair _ _ s t)
  change (Holds L.pt (U.prod V).graph
      (Sum.elim ((U.prod V).assignL L b c (Fin.append u v))
        (fun i => L.rvPt (Fin.append z.1 z.2 i))) ↔ e z = e (s, t)) ↔ _
  rw [rv_prod_graph, e.injective.eq_iff]

private theorem rv_prod_weight (U : RVCode p q k) (V : RVCode p q k') (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin U.m → L.RV) (v : Fin V.m → L.RV) :
    (U.prod V).weightL L b c (Fin.append u v) = U.weightL L b c u + V.weightL L b c v := by
  unfold RVCode.weightL
  rw [rv_prod_fL, rv_prod_form]
  cases U.fL L b c u with
  | none => simp only [Option.map₂_none_left, WithTop.top_add]
  | some s =>
    cases V.fL L b c v with
    | none => simp only [Option.map₂_none_right, WithTop.add_top]
    | some t =>
      simp only [Option.map₂_some_some]
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      exact add_add_add_comm _ _ _ _

/-! ## Evaluation and volume -/

private theorem tsum_append_mul {α : Type} {m n : ℕ} (H : (Fin (m + n) → α) → ℝ≥0∞)
    (f : (Fin m → α) → ℝ≥0∞) (g : (Fin n → α) → ℝ≥0∞)
    (h : ∀ u v, H (Fin.append u v) = f u * g v) :
    (∑' w, H w) = (∑' u, f u) * ∑' v, g v := by
  rw [← (Fin.appendEquiv m n).tsum_eq H, ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro u
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr (h u)

private theorem tsum_single_if {α : Type} [DecidableEq α] (a : α) (x : ℝ≥0∞) :
    (∑' i : α, if i = a then x else 0) = x := by
  rw [tsum_eq_single a]
  · exact ite_eq_left rfl
  · exact fun _ hi => ite_eq_right hi

open Classical in
/-- Only the tuples with the matching tag and padding contribute to each summand. -/
private theorem tsum_tagged {α : Type} {m n : ℕ} (one zero : α)
    (H : (Fin (m + n + 1) → α) → ℝ≥0∞)
    (f : (Fin m → α) → ℝ≥0∞) (g : (Fin n → α) → ℝ≥0∞)
    (hne : one ≠ zero)
    (hl : ∀ u, H (taggedTuple u (fun _ => one) one) = f u)
    (hr : ∀ v, H (taggedTuple (fun _ => one) v zero) = g v)
    (hz : ∀ u v r, ¬ (v = (fun _ => one) ∧ r = one) →
      ¬ (u = (fun _ => one) ∧ r = zero) → H (taggedTuple u v r) = 0) :
    (∑' w, H w) = (∑' u, f u) + ∑' v, g v := by
  have h (u : Fin m → α) (v : Fin n → α) (r : α) :
      H (taggedTuple u v r) =
        (if v = (fun _ => one) then (if r = one then f u else 0) else 0) +
        (if u = (fun _ => one) then (if r = zero then g v else 0) else 0) := by
    rw [← ite_and, ← ite_and]
    by_cases h₁ : v = (fun _ => one) ∧ r = one
    · rcases h₁ with ⟨rfl, rfl⟩
      simpa only [true_and, ite_true, hne, and_false, ite_false, add_zero] using hl u
    · by_cases h₂ : u = (fun _ => one) ∧ r = zero
      · rcases h₂ with ⟨rfl, rfl⟩
        simpa only [h₁, ite_false, true_and, ite_true, zero_add] using hr v
      · simpa only [h₁, h₂, ite_false, add_zero] using hz u v r h₁ h₂
  let e := (Equiv.prodCongr (Fin.appendEquiv (α := α) m n) (Equiv.refl α)).trans
    (Fin.succFunEquiv α (m + n)).symm
  rw [← e.tsum_eq H, ENNReal.tsum_prod', ENNReal.tsum_prod']
  have hs (u : Fin m → α) (v : Fin n → α) :
      (∑' r : α, H (taggedTuple u v r)) =
        (if v = (fun _ => one) then f u else 0) +
        (if u = (fun _ => one) then g v else 0) := by
    simp only [h, ENNReal.tsum_add]
    congr 1
    · by_cases hv : v = fun _ => one
      · simp only [hv, ite_true, tsum_single_if]
      · simp only [hv, ite_false, tsum_zero]
    · by_cases hu : u = fun _ => one
      · simp only [hu, ite_true, tsum_single_if]
      · simp only [hu, ite_false, tsum_zero]
  change (∑' u, ∑' v, ∑' r : α, H (taggedTuple u v r)) = _
  simp only [hs, ENNReal.tsum_add, tsum_single_if]
  congr 1
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun v => tsum_single_if _ (g v)

private theorem tagged_mem_left {X Y : Type} {z : X} {one zero : Y} (hne : one ≠ zero)
    {P Q : Prop} :
    ((one = one ∧ P ∧ z = z) ∨ (one = zero ∧ Q)) ↔ P := by
  simp only [hne, false_and, or_false, true_and, and_true]

private theorem tagged_mem_right {X Y : Type} {z : X} {one zero : Y} (hne : one ≠ zero)
    {P Q : Prop} :
    ((zero = one ∧ Q) ∨ (zero = zero ∧ P ∧ z = z)) ↔ P := by
  simp only [hne.symm, false_and, false_or, true_and, and_true]

private theorem tagged_mem_other {P Q a b c d : Prop}
    (hl : ¬ (c ∧ a)) (hr : ¬ (d ∧ b)) :
    ¬ ((a ∧ P ∧ c) ∨ (b ∧ Q ∧ d)) :=
  fun h => h.elim (fun h' => hl ⟨h'.2.2, h'.1⟩) (fun h' => hr ⟨h'.2.2, h'.1⟩)

private theorem indicator_congr_at {X Y : Type} {S : Set X} {T : Set Y} {x : X} {y : Y}
    {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞} (hm : x ∈ S ↔ y ∈ T) (hv : f x = g y) :
    S.indicator f x = T.indicator g y := by
  classical
  simp only [Set.indicator, hm, hv]

private theorem indicator_mul_at {X Y Z : Type} {S : Set X} {T : Set Y} {R : Set Z}
    {x : X} {y : Y} {z : Z} {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞} {H : Z → ℝ≥0∞}
    (hm : z ∈ R ↔ x ∈ S ∧ y ∈ T) (hv : H z = f x * g y) :
    R.indicator H z = S.indicator f x * T.indicator g y := by
  classical
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;>
    simp only [Set.indicator, hm, hx, hy, true_and, false_and, and_false, ite_false, ite_true,
      hv, zero_mul, mul_zero]

private theorem rv_ev_indicator (U : RVCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) :
    U.evL L b c = ∑' u : Fin U.m → L.RV,
      (U.pointsL L b c).indicator (fun t => qpowQ L.carrier (U.weightL L b c t)) u :=
  tsum_subtype (U.pointsL L b c) (fun t => qpowQ L.carrier (U.weightL L b c t))

/-- `ev_L` is additive on disjoint unions. -/
theorem evL_sum (U V : RVCode p q k) (L : PointedLocalField) (b : Fin p → L.carrier)
    (c : Fin q → L.RV) : (U.sum V).evL L b c = U.evL L b c + V.evL L b c := by
  classical
  rw [rv_ev_indicator, rv_ev_indicator, rv_ev_indicator]
  have hne : (some 1 : L.RV) ≠ none := Option.some_ne_none _
  apply tsum_tagged (some 1) none _ _ _ hne
  · intro u
    have hmem := (rv_sum_mem U V L b c u (fun _ => some 1) (some 1)).trans
      (tagged_mem_left hne)
    have hw := (rv_sum_weight U V L b c u (fun _ => some 1)).1
    exact indicator_congr_at hmem (congrArg (qpowQ L.carrier) hw)
  · intro v
    have hmem := (rv_sum_mem U V L b c (fun _ => some 1) v none).trans
      (tagged_mem_right hne)
    have hw := (rv_sum_weight U V L b c (fun _ => some 1) v).2
    exact indicator_congr_at hmem (congrArg (qpowQ L.carrier) hw)
  · intro u v r hl hr
    exact Set.indicator_of_notMem (tagged_mem_other hl hr ∘ (rv_sum_mem U V L b c u v r).1) _

/-- `ev_L` is multiplicative on products. -/
theorem evL_prod (U : RVCode p q k) (V : RVCode p q k') (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) :
    (U.prod V).evL L b c = U.evL L b c * V.evL L b c := by
  classical
  rw [rv_ev_indicator, rv_ev_indicator, rv_ev_indicator]
  apply tsum_append_mul
  intro u v
  exact indicator_mul_at (rv_prod_mem U V L b c u v)
    ((congrArg (qpowQ L.carrier) (rv_prod_weight U V L b c u v)).trans (qpowQ_add L _ _))

/-- `vol_L` is additive on disjoint unions. -/
theorem volL_sum (A B : VFCode p q k) (L : PointedLocalField) (b : Fin p → L.carrier)
    (c : Fin q → L.RV) : (A.sum B).volL L b c = A.volL L b c + B.volL L b c := by
  unfold VFCode.volL
  have hne : (some 1 : L.RV) ≠ none := Option.some_ne_none _
  apply tsum_tagged (some 1) none _ _ _ hne
  · intro u
    have hf : (A.sum B).fibreL L b c (taggedTuple u (fun _ => some 1) (some 1)) =
        A.fibreL L b c u :=
      Set.ext fun x => (vf_sum_mem A B L b c x u (fun _ => some 1) (some 1)).trans
        (tagged_mem_left hne)
    rw [hf]
    exact lintegral_congr fun x => congrArg (qpowQ L.carrier)
      (vf_sum_form A B L b c x u (fun _ => some 1)).1
  · intro v
    have hf : (A.sum B).fibreL L b c (taggedTuple (fun _ => some 1) v none) =
        B.fibreL L b c v :=
      Set.ext fun x => (vf_sum_mem A B L b c x (fun _ => some 1) v none).trans
        (tagged_mem_right hne)
    rw [hf]
    exact lintegral_congr fun x => congrArg (qpowQ L.carrier)
      (vf_sum_form A B L b c x (fun _ => some 1) v).2
  · intro u v r hl hr
    have hf : (A.sum B).fibreL L b c (taggedTuple u v r) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x =>
        tagged_mem_other hl hr ∘ (vf_sum_mem A B L b c x u v r).1
    rw [hf, setLIntegral_empty]

/-- Concatenating VF tuples identifies the product of the two Haar measures with Haar
on the concatenated coordinates. -/
private def haarAppend (L : PointedLocalField) (k k' : ℕ) :
    ((Fin k → L.carrier) × (Fin k' → L.carrier)) ≃ᵐ (Fin (k + k') → L.carrier) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k' => L.carrier)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + k') => L.carrier) finSumFinEquiv)

private theorem haarAppend_apply (L : PointedLocalField) (k k' : ℕ)
    (z : (Fin k → L.carrier) × (Fin k' → L.carrier)) :
    haarAppend L k k' z = Fin.append z.1 z.2 := by
  funext i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin k ⊕ Fin k' ≃ Fin (k + k')).surjective i
  change MeasurableEquiv.piCongrLeft (fun _ : Fin (k + k') => L.carrier) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k' => L.carrier)).symm z)
    (finSumFinEquiv j) = Fin.append z.1 z.2 (finSumFinEquiv j)
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases j with
  | inl i => exact (Fin.append_left z.1 z.2 i).symm
  | inr i => exact (Fin.append_right z.1 z.2 i).symm

private theorem measurePreserving_haarAppend (L : PointedLocalField) (k k' : ℕ) :
    MeasurePreserving (haarAppend L k k')
      ((haarPi L.carrier k).prod (haarPi L.carrier k')) (haarPi L.carrier (k + k')) := by
  exact (measurePreserving_piCongrLeft (fun _ : Fin (k + k') => haar L.carrier)
    (finSumFinEquiv : Fin k ⊕ Fin k' ≃ Fin (k + k'))).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin k' => haar L.carrier))

private theorem vol_prod_fibre (A : VFCode p q k) (B : VFCode p q k') (hA : A.IsQF)
    (hB : B.IsQF) (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (u : Fin A.m → L.RV) (v : Fin B.m → L.RV) :
    (∫⁻ z in (A.prod B).fibreL L b c (Fin.append u v),
        qpowQ L.carrier ((A.prod B).formL L b c z (Fin.append u v))
        ∂(haarPi L.carrier (k + k'))) =
      (∫⁻ x in A.fibreL L b c u, qpowQ L.carrier (A.formL L b c x u) ∂(haarPi L.carrier k)) *
      (∫⁻ y in B.fibreL L b c v,
        qpowQ L.carrier (B.formL L b c y v) ∂(haarPi L.carrier k')) := by
  let f (x : Fin k → L.carrier) := qpowQ L.carrier (A.formL L b c x u)
  let g (y : Fin k' → L.carrier) := qpowQ L.carrier (B.formL L b c y v)
  have hAs : MeasurableSet (A.fibreL L b c u) := borel L A.dom hA.1 b c u
  have hBs : MeasurableSet (B.fibreL L b c v) := borel L B.dom hB.1 b c v
  have hABs : MeasurableSet ((A.prod B).fibreL L b c (Fin.append u v)) :=
    borel L (A.prod B).dom (VFCode.prod_isQF hA hB).1 b c (Fin.append u v)
  change _ = (∫⁻ x in A.fibreL L b c u, f x ∂(haarPi L.carrier k)) *
    ∫⁻ y in B.fibreL L b c v, g y ∂(haarPi L.carrier k')
  rw [← lintegral_indicator hABs, ← lintegral_indicator hAs, ← lintegral_indicator hBs,
    ← (measurePreserving_haarAppend L k k').lintegral_comp_emb
      (haarAppend L k k').measurableEmbedding]
  have hf : AEMeasurable ((A.fibreL L b c u).indicator f) (haarPi L.carrier k) :=
    ((measurable_qpow_formL A hA L b c u).indicator hAs).aemeasurable
  have hg : AEMeasurable ((B.fibreL L b c v).indicator g) (haarPi L.carrier k') :=
    ((measurable_qpow_formL B hB L b c v).indicator hBs).aemeasurable
  refine (lintegral_congr ?_).trans (lintegral_prod_mul hf hg)
  intro z
  rw [haarAppend_apply]
  exact indicator_mul_at (vf_prod_mem A B L b c z.1 z.2 u v)
    ((congrArg (qpowQ L.carrier) (vf_prod_form A B L b c z.1 z.2 u v)).trans (qpowQ_add L _ _))

/-- `vol_L` is multiplicative on products (Tonelli). -/
theorem volL_prod (A : VFCode p q k) (B : VFCode p q k') (hA : A.IsQF) (hB : B.IsQF)
    (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV) :
    (A.prod B).volL L b c = A.volL L b c * B.volL L b c := by
  unfold VFCode.volL
  exact tsum_append_mul _ _ _ (vol_prod_fibre A B hA hB L b c)

end SpecializingHK.PaperI.Section4
