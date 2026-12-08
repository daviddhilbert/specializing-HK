import SpecializingHK.PaperI.Section4.Extraction
import SpecializingHK.PaperI.Section4.FormulaKit
import SpecializingHK.PaperI.Section4.Realize
import SpecializingHK.PaperI.Section4.Volumes

/-!
# Paper I, Theorem 4.11: specializing the RV side

* `ev_isp_certifiedAt` (the proof of Theorem 4.11): over a henselian realization, if codes `U`, `V`
  at parameters `s`, `s'` in `𝕄` define objects `U'`, `V'` of `μRV[k]_𝕄` with congruent classes
  modulo `μI_sp`, then the property `ev_L(U_{b}) = ev_L(V_{b'})` is certified at `(𝕄, (s, s'))`.
* `ev_isp` (**Theorem 4.11**): for definable families `𝐔`, `𝐕` of objects of `μRV[k]` over `B`, if
  `[𝐔_b] ≡ [𝐕_b]` modulo `μI_sp` in `K₊ μRV[k]_𝕄` for every `𝕄 ⊨ HEN₀` and every `b ∈ B(𝕄)`, then
  `ev_L(𝐔_b) = ev_L(𝐕_b)` for all `L ∈ 𝔏` with `p_L > N` and all `b ∈ B(L)`.

"For every `𝕄 ⊨ HEN₀` and every `b ∈ B(𝕄)`" is read, as in the paper (Lemma 4.1 and the replacement
of `𝕌`), over the henselian realizations `R` of the models of `HEN₀`; "the classes `[𝐔_b]`,
`[𝐕_b]`" are the classes of the objects `U'`, `V'` of `μRV[k]_𝕄` that the codes define at `b`
(`RVCode.Realizes`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section3
open SpecialTransformations.Section3
open scoped ENNReal

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

/-! ## Sorted RV quantification -/

private theorem holds_relabel {K α β : Type} [LRV.Structure K] (pt : K)
    (φ : LRVpt.Formula α) (g : α → β) (a : β → K) :
    Holds pt (φ.relabel g) a ↔ Holds pt φ (a ∘ g) :=
  Formula.realize_relabel

private theorem holds_inf {K α : Type} [LRV.Structure K] (pt : K)
    (φ ψ : LRVpt.Formula α) (a : α → K) :
    Holds pt (φ ⊓ ψ) a ↔ Holds pt φ a ∧ Holds pt ψ a :=
  Formula.realize_inf

private theorem holds_imp {K α : Type} [LRV.Structure K] (pt : K)
    (φ ψ : LRVpt.Formula α) (a : α → K) :
    Holds pt (φ.imp ψ) a ↔ (Holds pt φ a → Holds pt ψ a) :=
  Formula.realize_imp

private theorem holds_not {K α : Type} [LRV.Structure K] (pt : K)
    (φ : LRVpt.Formula α) (a : α → K) :
    Holds pt (∼φ) a ↔ ¬ Holds pt φ a :=
  Formula.realize_not

private theorem holds_le {K α : Type} [LRV.Structure K] (pt : K)
    (t u : LRVpt.Term α) (a : α → K) :
    Holds pt (PtTerm.le t u) a ↔
      iLe (M := K) (t.realize (M := Pointed K pt) a) (u.realize (M := Pointed K pt) a) :=
  Formula.realize_rel₂ (L := LRVpt) (R := Sum.inl Rel.rvLe)

private theorem holds_iInf {K α ι : Type} [LRV.Structure K] [Finite ι] (pt : K)
    (φ : ι → LRVpt.Formula α) (a : α → K) :
    Holds pt (Formula.iInf φ) a ↔ ∀ i, Holds pt (φ i) a :=
  Formula.realize_iInf

private theorem qf_iInf {α ι : Type} [Finite ι] (φ : ι → LRVpt.Formula α)
    (h : ∀ i, (φ i).IsQF) : (Formula.iInf φ).IsQF := by
  classical
  unfold Formula.iInf BoundedFormula.iInf
  let _ := Fintype.ofFinite ι
  let I := (Finset.univ : Finset ι).toList
  change (I.map φ |>.foldr (· ⊓ ·) ⊤).IsQF
  induction I with
  | nil => exact BoundedFormula.isQF_bot.not
  | cons i l ih => exact (h i).inf ih

private def rvBlock {α : Type} {n : ℕ} :
    α ⊕ Fin n → α ⊕ (Fin 0 ⊕ Fin n) := Sum.map id Sum.inr

private def rvGuard {α : Type} {n : ℕ} (φ : LRVpt.Formula (α ⊕ Fin n)) :
    LRVpt.Formula (α ⊕ Fin n) :=
  (Formula.iInf fun i : Fin n =>
    ∼((Term.var (Sum.inr i)).equal PtTerm.rvZero)) ⊓ φ

private def allRV {α : Type} {n : ℕ} (φ : LRVpt.Formula (α ⊕ Fin n)) :
    LRVpt.Formula α := allT (φ.relabel rvBlock)

private def uniqueRV {α : Type} {n : ℕ} (φ : LRVpt.Formula (α ⊕ Fin n)) :
    LRVpt.Formula α := exUniqueT (φ.relabel rvBlock)

private theorem downward_allRV {α : Type} {n : ℕ} {φ : LRVpt.Formula (α ⊕ Fin n)}
    (h : φ.IsQF) : Downward (allRV φ) :=
  (downward_of_isQF (isQF_relabel h rvBlock)).allT

private theorem downward_uniqueRV {α : Type} {n : ℕ} {φ : LRVpt.Formula (α ⊕ Fin n)}
    (h : φ.IsQF) : Downward (uniqueRV φ) :=
  downward_exUniqueT (isQF_relabel h rvBlock)

private theorem downward_allRV_of_downward {α : Type} {n : ℕ}
    {φ : LRVpt.Formula (α ⊕ Fin n)} (hφ : Downward φ) : Downward (allRV φ) := by
  apply Downward.allT
  intro M _ _ hc h00 N hN pt hpt a h
  exact (holds_relabel _ _ _ _).mpr
    (hφ M hc h00 N hN pt hpt (a ∘ rvBlock)
      ((holds_relabel pt φ rvBlock (Subtype.val ∘ a)).mp h))

private theorem downward_allRV_imp {α : Type} {n : ℕ}
    {φ ψ : LRVpt.Formula (α ⊕ Fin n)} (hφ : φ.IsQF)
    (hψ : Downward ψ) : Downward (allRV (φ.imp ψ)) := by
  apply Downward.allT
  intro M iM mACVF hc h00 N hN pt hpt a h
  have he : Holds pt (φ.imp ψ) ((Subtype.val ∘ a) ∘ rvBlock) :=
    (holds_relabel pt _ _ _).mp h
  exact (holds_relabel _ _ _ _).mpr
    ((Downward.imp_of_isQF hφ hψ) M hc h00 N hN pt hpt (a ∘ rvBlock) he)

private def rvTupleEquiv {K A : Type} [LRV.Structure K] (enc : A → K)
    (hinj : Function.Injective enc) (hRV : ∀ x, iRV x ↔ ∃ t, enc t = x) (n : ℕ) :
    (Fin n → A) ≃ {x : Fin 0 ⊕ Fin n → K // IsSorted x} :=
  Equiv.ofBijective (fun x => ⟨Sum.elim Fin.elim0 (enc ∘ x),
    fun j => j.elim0, fun j => (hRV _).mpr ⟨x j, rfl⟩⟩) (by
      constructor
      · intro x y h
        exact funext fun i => hinj (congrArg (fun t => t.val (Sum.inr i)) h)
      · intro x
        choose t ht using fun j => (hRV _).mp (x.property.2 j)
        refine ⟨t, Subtype.ext (funext ?_)⟩
        rintro (i | j)
        · exact i.elim0
        · exact ht j)

private theorem holds_rvBlock {K A α : Type} [LRV.Structure K] (pt : K)
    (enc : A → K) (hinj : Function.Injective enc) (hRV : ∀ x, iRV x ↔ ∃ t, enc t = x)
    {n : ℕ} (φ : LRVpt.Formula (α ⊕ Fin n)) (a : α → K) (x : Fin n → A) :
    Holds pt (φ.relabel rvBlock) (Sum.elim a (rvTupleEquiv enc hinj hRV n x).val) ↔
      Holds pt φ (Sum.elim a (enc ∘ x)) := by
  rw [holds_relabel]
  exact (congrArg (Holds pt φ) (by funext i; cases i <;> rfl)).to_iff

private theorem holds_allRV {K A α : Type} [LRV.Structure K] (pt : K)
    (enc : A → K) (hinj : Function.Injective enc) (hRV : ∀ x, iRV x ↔ ∃ t, enc t = x)
    {n : ℕ} (φ : LRVpt.Formula (α ⊕ Fin n)) (a : α → K) :
    Holds pt (allRV φ) a ↔ ∀ x : Fin n → A, Holds pt φ (Sum.elim a (enc ∘ x)) := by
  rw [allRV, holds_allT]
  let e := rvTupleEquiv enc hinj hRV n
  constructor
  · intro h x
    exact (holds_rvBlock pt enc hinj hRV φ a x).mp (h (e x).val (e x).property)
  · intro h x hx
    obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
    have he := (holds_rvBlock pt enc hinj hRV φ a y).mpr (h y)
    rw [hy] at he
    exact he

private theorem holds_uniqueRV {K A α : Type} [LRV.Structure K] (pt : K)
    (enc : A → K) (hinj : Function.Injective enc) (hRV : ∀ x, iRV x ↔ ∃ t, enc t = x)
    {n : ℕ} (φ : LRVpt.Formula (α ⊕ Fin n)) (a : α → K) :
    Holds pt (uniqueRV φ) a ↔ ∃! x : Fin n → A, Holds pt φ (Sum.elim a (enc ∘ x)) := by
  rw [uniqueRV, holds_exUniqueT]
  exact (rvTupleEquiv enc hinj hRV n).existsUnique_congr_right.symm.trans
    (existsUnique_congr fun x => holds_rvBlock pt enc hinj hRV φ a x)

/-! ## RV multiplication terms and their interpretations -/

private def rvMul {α : Type} (t u : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.rvMul) ![t, u]

private def rvPow {α : Type} (t : LRVpt.Term α) : ℕ → LRVpt.Term α
  | 0 => PtTerm.rvOne
  | n + 1 => rvMul (rvPow t n) t

private def rvProd {α : Type} : (n : ℕ) → (Fin n → LRVpt.Term α) → LRVpt.Term α
  | 0, _ => PtTerm.rvOne
  | n + 1, t => rvMul (t 0) (rvProd n (t ∘ Fin.succ))

private theorem realize_rvOne {K α : Type} [LRV.Structure K] (pt : K) (a : α → K) :
    PtTerm.rvOne.realize (M := Pointed K pt) a = iRVOne := by
  refine (Term.realize_func (L := LRVpt) (M := Pointed K pt)
    (Section2.Pointed.mk pt ∘ a) (Sum.inl Fn.rvOne) Fin.elim0).trans ?_
  exact congrArg (Structure.funMap (L := LRV) (M := K) Fn.rvOne) (Subsingleton.elim _ _)

private theorem realize_rvZero {K α : Type} [LRV.Structure K] (pt : K) (a : α → K) :
    PtTerm.rvZero.realize (M := Pointed K pt) a = iRVZero := by
  refine (Term.realize_func (L := LRVpt) (M := Pointed K pt)
    (Section2.Pointed.mk pt ∘ a) (Sum.inl Fn.rvZero) Fin.elim0).trans ?_
  exact congrArg (Structure.funMap (L := LRV) (M := K) Fn.rvZero) (Subsingleton.elim _ _)

private theorem realize_rvMul {K α : Type} [LRV.Structure K] (pt : K) (a : α → K)
    (t u : LRVpt.Term α) :
    (rvMul t u).realize (M := Pointed K pt) a =
      iRVMul (t.realize (M := Pointed K pt) a) (u.realize (M := Pointed K pt) a) :=
  Term.realize_functions_apply₂ (L := LRVpt) (f := Sum.inl Fn.rvMul) (t₁ := t) (t₂ := u)

private structure RVView (K A : Type) [LRV.Structure K] [CommMonoidWithZero A] where
  enc : A → K
  injective : Function.Injective enc
  sorted : ∀ x : K, iRV x ↔ ∃ t, enc t = x
  zero : enc 0 = iRVZero
  one : enc 1 = iRVOne
  mul : ∀ x y, enc (x * y) = iRVMul (enc x) (enc y)

private theorem RVView.all {K A α : Type} [LRV.Structure K] [CommMonoidWithZero A]
    (J : RVView K A) (pt : K) {n : ℕ} (φ : LRVpt.Formula (α ⊕ Fin n)) (s : α → K) :
    Holds pt (allRV φ) s ↔ ∀ x : Fin n → A, Holds pt φ (Sum.elim s (J.enc ∘ x)) :=
  holds_allRV pt J.enc J.injective J.sorted φ s

private theorem RVView.unique {K A α : Type} [LRV.Structure K] [CommMonoidWithZero A]
    (J : RVView K A) (pt : K) {n : ℕ} (φ : LRVpt.Formula (α ⊕ Fin n)) (s : α → K) :
    Holds pt (uniqueRV φ) s ↔ ∃! x : Fin n → A, Holds pt φ (Sum.elim s (J.enc ∘ x)) :=
  holds_uniqueRV pt J.enc J.injective J.sorted φ s

private theorem RVView.guard {K A α : Type} [LRV.Structure K] [CommMonoidWithZero A]
    (J : RVView K A) (pt : K) {n : ℕ} (φ : LRVpt.Formula (α ⊕ Fin n))
    (s : α → K) (x : Fin n → A) :
    Holds pt (rvGuard φ) (Sum.elim s (J.enc ∘ x)) ↔
      (∀ i, x i ≠ 0) ∧ Holds pt φ (Sum.elim s (J.enc ∘ x)) := by
  refine (holds_inf _ _ _ _).trans (and_congr ?_ Iff.rfl)
  rw [holds_iInf]
  apply forall_congr'
  intro i
  change (show LRVpt.Formula _ from ∼((Term.var (Sum.inr i)).equal PtTerm.rvZero)).Realize
    (M := Pointed K pt) (Sum.elim s (J.enc ∘ x)) ↔ _
  rw [Formula.realize_not, Formula.realize_equal]
  change (J.enc (x i) ≠ PtTerm.rvZero.realize (M := Pointed K pt)
    (Sum.elim s (J.enc ∘ x))) ↔ _
  have h := realize_rvZero pt (Sum.elim s (J.enc ∘ x))
  exact not_congr ((congrArg (J.enc (x i) = ·) (h.trans J.zero.symm)).to_iff.trans
    J.injective.eq_iff)

private theorem qf_guard {α : Type} {n : ℕ} {φ : LRVpt.Formula (α ⊕ Fin n)}
    (h : φ.IsQF) : (rvGuard φ).IsQF :=
  (qf_iInf _ fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf h

private theorem RVView.powTerm {K A α : Type} [LRV.Structure K] [CommMonoidWithZero A]
    (J : RVView K A) (pt : K) (s : α → K) (t : LRVpt.Term α) {x : A}
    (h : t.realize (M := Pointed K pt) s = J.enc x) (n : ℕ) :
    (rvPow t n).realize (M := Pointed K pt) s = J.enc (x ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (realize_rvOne pt s).trans J.one.symm
  | succ n ih =>
    rw [rvPow, pow_succ]
    exact (realize_rvMul pt s _ _).trans (by rw [ih, h]; exact (J.mul _ _).symm)

private theorem RVView.prodTerm {K A α : Type} [LRV.Structure K] [CommMonoidWithZero A]
    (J : RVView K A) (pt : K) (s : α → K) {n : ℕ} (t : Fin n → LRVpt.Term α)
    (x : Fin n → A) (h : ∀ i, (t i).realize (M := Pointed K pt) s = J.enc (x i)) :
    (rvProd n t).realize (M := Pointed K pt) s = J.enc (∏ i, x i) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact (realize_rvOne pt s).trans J.one.symm
  | succ n ih =>
    rw [rvProd, Fin.prod_univ_succ, realize_rvMul, h 0, ih (t ∘ Fin.succ) (x ∘ Fin.succ)
      (fun i => h i.succ), J.mul]
    rfl

private abbrev localView (L : PointedLocalField) : RVView L.K (WithZero (RVLUnit L.carrier)) where
  enc := Sum.inr
  injective := Sum.inr_injective
  sorted z := ⟨fun h => (ACVFQE.Models.ConcreteValued.of_rv (vL L.carrier) z h).imp
    (fun _ e => e.symm),
    fun ⟨t, h⟩ => h ▸ ACVFQE.Models.ConcreteValued.rv_inr (vL L.carrier) t⟩
  zero := (ACVFQE.Models.ConcreteValued.rvZero_eq (vL L.carrier)).symm
  one := (ACVFQE.Models.ConcreteValued.rvOne_eq (vL L.carrier)).symm
  mul x y := by
    refine Eq.trans ?_ (ACVFQE.Models.ConcreteValued.rvMul_eq (vL L.carrier) x y).symm
    cases x <;> cases y <;> rfl

private abbrev modelView (R : HenRealization) : RVView R.M (CanonicalRV.RVSort R.M) where
  enc := Subtype.val
  injective := Subtype.val_injective
  sorted z := ⟨fun h => ⟨⟨z, h⟩, rfl⟩, fun ⟨t, h⟩ => h ▸ t.property⟩
  zero := SpecialTransformations.Section3.RVOperations.zero_val
  one := SpecialTransformations.Section3.RVOperations.one_val
  mul := SpecialTransformations.Section3.RVOperations.mul_val

/-! ## Domains and presentations of combined weights -/

/-- A domain with one graph for all RV witnesses to its combined weight. The denominator
for an RV label is one; each form coordinate retains the denominator of its presentation. -/
private structure WeightChart (α : Type) where
  m : ℕ
  r : ℕ
  dom : LRVpt.Formula (α ⊕ Fin m)
  graph : LRVpt.Formula ((α ⊕ Fin m) ⊕ Fin r)
  denom : Fin r → ℕ
  denom_pos : ∀ i, 0 < denom i

private def WeightChart.IsQF {α : Type} (C : WeightChart α) : Prop :=
  C.dom.IsQF ∧ C.graph.IsQF

private def WeightChart.points {K A α : Type} [LRV.Structure K] [CommMonoidWithZero A]
    (C : WeightChart α) (J : RVView K A) (pt : K) (s : α → K) :=
  {x : Fin C.m → A // Holds pt C.dom (Sum.elim s (J.enc ∘ x))}

private def WeightChart.witness {K A α : Type} [LRV.Structure K] [CommMonoidWithZero A]
    (C : WeightChart α) (J : RVView K A) (pt : K) (s : α → K)
    (x : Fin C.m → A) (w : Fin C.r → A) : Prop :=
  (∀ j, w j ≠ 0) ∧ Holds pt C.graph (Sum.elim (Sum.elim s (J.enc ∘ x)) (J.enc ∘ w))

private def WeightChart.functional {α : Type} (C : WeightChart α) : LRVpt.Formula α :=
  allRV (C.dom.imp (uniqueRV (rvGuard C.graph)))

private theorem WeightChart.functional_down {α : Type} {C : WeightChart α} (h : C.IsQF) :
    Downward C.functional :=
  downward_allRV_imp h.1 (downward_uniqueRV (qf_guard h.2))

private theorem WeightChart.holds_functional {K A α : Type}
    [LRV.Structure K] [CommMonoidWithZero A] (C : WeightChart α) (J : RVView K A)
    (pt : K) (s : α → K) :
    Holds pt C.functional s ↔ ∀ x : C.points J pt s, ∃! w, C.witness J pt s x.val w := by
  unfold WeightChart.functional
  rw [J.all]
  constructor
  · intro h x
    have he := Formula.realize_imp.mp (h x.val) x.property
    exact (existsUnique_congr fun w => J.guard pt C.graph _ w).mp ((J.unique pt _ _).mp he)
  · intro h x
    apply Formula.realize_imp.mpr
    intro hx
    exact (J.unique pt _ _).mpr ((existsUnique_congr fun w => J.guard pt C.graph _ w).mpr
      (h ⟨x, hx⟩))

private abbrev chartOf {p q k : ℕ} (U : RVCode p q k) : WeightChart (Fin p ⊕ Fin q) where
  m := U.m
  r := k + U.form.r
  dom := U.dom
  graph :=
    U.graph.relabel (Sum.map id (Fin.castAdd U.form.r)) ⊓
      Formula.iInf fun j : Fin U.form.r =>
        (U.form.pres j).graph.relabel (Sum.map id fun _ => Fin.natAdd k j)
  denom := Fin.addCases (fun _ => 1) (fun j => (U.form.pres j).n)
  denom_pos := Fin.addCases
    (fun i => by rw [Fin.addCases_left]; exact Nat.one_pos)
    (fun j => by rw [Fin.addCases_right]; exact (U.form.pres j).pos)

private theorem chartOf_qf {p q k : ℕ} {U : RVCode p q k} (h : U.IsQF) :
    (chartOf U).IsQF :=
  ⟨h.1, (isQF_relabel h.2.1 _).inf (qf_iInf _ fun j => isQF_relabel (h.2.2 j) _)⟩

private theorem chartOf_graph {K : Type} [LRV.Structure K] (pt : K)
    {p q k : ℕ} (U : RVCode p q k) (a : (Fin p ⊕ Fin q) ⊕ Fin U.m → K)
    (w : Fin (k + U.form.r) → K) :
    Holds pt (chartOf U).graph (Sum.elim a w) ↔
      Holds pt U.graph (Sum.elim a (leftBlock w)) ∧
        ∀ j, Holds pt (U.form.pres j).graph (Sum.elim a (fun _ => rightBlock w j)) := by
  have he {n : ℕ} (f : Fin n → Fin (k + U.form.r)) :
      Sum.elim a w ∘ Sum.map id f = Sum.elim a (w ∘ f) := by
    funext i
    cases i <;> rfl
  simp only [chartOf, holds_inf, holds_iInf, holds_relabel, he]
  rfl

private abbrev WeightChart.relabel {α β : Type} (C : WeightChart α) (g : α → β) :
    WeightChart β :=
  { C with
    dom := C.dom.relabel (Sum.map g id)
    graph := C.graph.relabel (Sum.map (Sum.map g id) id) }

private theorem WeightChart.relabel_qf {α β : Type} {C : WeightChart α} (h : C.IsQF)
    (g : α → β) : (C.relabel g).IsQF :=
  ⟨isQF_relabel h.1 _, isQF_relabel h.2 _⟩

private theorem WeightChart.relabel_dom {K α β : Type} [LRV.Structure K] (pt : K)
    (C : WeightChart α) (g : α → β) (s : β → K) (x : Fin C.m → K) :
    Holds pt (C.relabel g).dom (Sum.elim s x) ↔ Holds pt C.dom (Sum.elim (s ∘ g) x) := by
  refine (holds_relabel pt C.dom (Sum.map g id) (Sum.elim s x)).trans ?_
  exact (congrArg (Holds pt C.dom) (by funext i; cases i <;> rfl)).to_iff

private theorem WeightChart.relabel_witness {K A α β : Type} [LRV.Structure K]
    [CommMonoidWithZero A] (C : WeightChart α) (J : RVView K A) (pt : K) (g : α → β)
    (s : β → K) (x : Fin C.m → A) (w : Fin C.r → A) :
    (C.relabel g).witness J pt s x w ↔ C.witness J pt (s ∘ g) x w := by
  unfold WeightChart.witness
  apply and_congr_right
  intro _
  refine (holds_relabel pt C.graph (Sum.map (Sum.map g id) id)
    (Sum.elim (Sum.elim s (J.enc ∘ x)) (J.enc ∘ w))).trans ?_
  exact (congrArg (Holds pt C.graph) (by
    funext i
    rcases i with (i | i) | i <;> rfl)).to_iff

/-! ## The weighted bijection formula -/

private def pairSwap {α : Type} {m n : ℕ} :
    (α ⊕ Fin m) ⊕ Fin n → (α ⊕ Fin n) ⊕ Fin m :=
  Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)

private def pairTarget {α : Type} {m n : ℕ} : α ⊕ Fin n → (α ⊕ Fin m) ⊕ Fin n :=
  Sum.map Sum.inl id

private def mapsTo {α : Type} {m n : ℕ} (D : LRVpt.Formula (α ⊕ Fin m))
    (E : LRVpt.Formula (α ⊕ Fin n)) (G : LRVpt.Formula ((α ⊕ Fin m) ⊕ Fin n)) :
    LRVpt.Formula α :=
  allRV (D.imp (uniqueRV (E.relabel pairTarget ⊓ G)))

private theorem downward_mapsTo {α : Type} {m n : ℕ} {D : LRVpt.Formula (α ⊕ Fin m)}
    {E : LRVpt.Formula (α ⊕ Fin n)} {G : LRVpt.Formula ((α ⊕ Fin m) ⊕ Fin n)}
    (hD : D.IsQF) (hE : E.IsQF) (hG : G.IsQF) : Downward (mapsTo D E G) :=
  downward_allRV_imp hD (downward_uniqueRV ((isQF_relabel hE _).inf hG))

private theorem holds_mapsTo {K A α : Type} [LRV.Structure K] [CommMonoidWithZero A]
    (J : RVView K A) (pt : K) (s : α → K) (C D : WeightChart α)
    (G : LRVpt.Formula ((α ⊕ Fin C.m) ⊕ Fin D.m)) :
    Holds pt (mapsTo C.dom D.dom G) s ↔
      ∀ x : C.points J pt s, ∃! y : D.points J pt s,
        Holds pt G (Sum.elim (Sum.elim s (J.enc ∘ x.val)) (J.enc ∘ y.val)) := by
  unfold mapsTo
  rw [J.all]
  have he (x : Fin C.m → A) (y : Fin D.m → A) :
      Sum.elim (Sum.elim s (J.enc ∘ x)) (J.enc ∘ y) ∘ pairTarget =
        Sum.elim s (J.enc ∘ y) := by
    funext i
    cases i <;> rfl
  constructor
  · intro h x
    have hx := Formula.realize_imp.mp (h x.val) x.property
    have hY := (J.unique pt _ _).mp hx
    simp only [holds_inf, holds_relabel, he] at hY
    obtain ⟨y, hy, huniq⟩ := hY
    exact ⟨⟨y, hy.1⟩, hy.2, fun z hz => Subtype.ext (huniq z.val ⟨z.property, hz⟩)⟩
  · intro h x
    apply Formula.realize_imp.mpr
    intro hx
    apply (J.unique pt _ _).mpr
    simp only [holds_inf, holds_relabel, he]
    obtain ⟨y, hy, huniq⟩ := h ⟨x, hx⟩
    exact ⟨y.val, ⟨y.property, hy⟩,
      fun z hz => congrArg Subtype.val (huniq ⟨z, hz.1⟩ hz.2)⟩

private theorem holds_pairSwap {K α : Type} [LRV.Structure K] (pt : K) (s : α → K)
    {m n : ℕ} (G : LRVpt.Formula ((α ⊕ Fin m) ⊕ Fin n))
    (x : Fin m → K) (y : Fin n → K) :
    Holds pt (G.relabel pairSwap) (Sum.elim (Sum.elim s y) x) ↔
      Holds pt G (Sum.elim (Sum.elim s x) y) := by
  rw [holds_relabel]
  exact (congrArg (Holds pt G) (by funext i; rcases i with (i | i) | i <;> rfl)).to_iff

private theorem equiv_of_relation {X Y : Type} (P : X → Y → Prop)
    (hf : ∀ x, ∃! y, P x y) (hg : ∀ y, ∃! x, P x y) :
    ∃ e : X ≃ Y, ∀ x y, P x y ↔ e x = y := by
  let f x := (hf x).choose
  have hh (x : X) : P x (f x) := (hf x).choose_spec.1
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun x y => ?_⟩
  · intro x y h
    exact ((hg (f x)).choose_spec.2 x (hh x)).trans
      (((hg (f x)).choose_spec.2 y (h ▸ hh y)).symm)
  · intro y
    let x := (hg y).choose
    exact ⟨x, ((hf x).choose_spec.2 y (hg y).choose_spec.1).symm⟩
  · exact ⟨fun h => ((hf x).choose_spec.2 y h).symm, fun h => h ▸ hh x⟩

private def blockL {α : Type} {m n : ℕ} : α ⊕ Fin m → α ⊕ Fin (m + n) :=
  Sum.map id (Fin.castAdd n)

private def blockR {α : Type} {m n : ℕ} : α ⊕ Fin n → α ⊕ Fin (m + n) :=
  Sum.map id (Fin.natAdd m)

private def packPair {α : Type} {m n : ℕ} : (α ⊕ Fin m) ⊕ Fin n → α ⊕ Fin (m + n) :=
  Sum.elim blockL (Sum.inr ∘ Fin.natAdd m)

private theorem packPair_assign {K α : Type} {m n : ℕ} (s : α → K)
    (x : Fin m → K) (y : Fin n → K) :
    Sum.elim s (Fin.append x y) ∘ packPair = Sum.elim (Sum.elim s x) y := by
  funext i
  rcases i with (i | i) | i <;>
    simp only [packPair, blockL, Sum.map_inl, Sum.map_inr, id_eq, Function.comp_apply,
      Sum.elim_inl, Sum.elim_inr, Fin.append_left, Fin.append_right]

private def weightScale {α : Type} (C D : WeightChart α) : ℕ :=
  (∏ i, C.denom i) * ∏ j, D.denom j

private theorem weightScale_pos {α : Type} (C D : WeightChart α) :
    0 < weightScale C D :=
  Nat.mul_pos (Finset.prod_pos fun i _ => C.denom_pos i)
    (Finset.prod_pos fun i _ => D.denom_pos i)

private theorem weightScale_dvd {α : Type} (C D : WeightChart α) :
    (∀ i, C.denom i ∣ weightScale C D) ∧ (∀ j, D.denom j ∣ weightScale C D) :=
  ⟨fun i => (Finset.dvd_prod_of_mem C.denom (Finset.mem_univ i)).trans (dvd_mul_right _ _),
    fun j => (Finset.dvd_prod_of_mem D.denom (Finset.mem_univ j)).trans (dvd_mul_left _ _)⟩

private def monomial {α : Type} {n : ℕ} (d : Fin n → ℕ) (N : ℕ)
    (f : Fin n → α) : LRVpt.Term α :=
  rvProd n fun j => rvPow (Term.var (f j)) (N / d j)

private theorem realize_monomial {K A α : Type} [LRV.Structure K] [CommMonoidWithZero A]
    (J : RVView K A) (pt : K) (s : α → K) {n : ℕ} (d : Fin n → ℕ)
    (N : ℕ) (f : Fin n → α) (x : Fin n → A) (h : s ∘ f = J.enc ∘ x) :
    (monomial d N f).realize (M := Pointed K pt) s = J.enc (∏ j, x j ^ (N / d j)) := by
  exact J.prodTerm pt s _ _ fun j => J.powTerm pt s (Term.var (f j)) (congrFun h j) _

/-- Compare the two products after clearing denominators in the combined weights. -/
private def compareWeights {α : Type} (C D : WeightChart α)
    (G : LRVpt.Formula ((α ⊕ Fin C.m) ⊕ Fin D.m)) : LRVpt.Formula α :=
  let N := weightScale C D
  let t := monomial C.denom N (Sum.inr ∘ Fin.castAdd D.r)
  let u := monomial D.denom N (Sum.inr ∘ Fin.natAdd C.r)
  let wC := (rvGuard C.graph).relabel (Sum.map blockL (Fin.castAdd D.r))
  let wD := (rvGuard D.graph).relabel (Sum.map blockR (Fin.natAdd C.r))
  allRV (allRV (((G.relabel (Sum.inl ∘ packPair) ⊓ wC) ⊓ wD).imp
    (PtTerm.le t u ⊓ PtTerm.le u t)))

private theorem compareWeights_down {α : Type} {C D : WeightChart α}
    (hC : C.IsQF) (hD : D.IsQF) {G : LRVpt.Formula ((α ⊕ Fin C.m) ⊕ Fin D.m)}
    (hG : G.IsQF) : Downward (compareWeights C D G) := by
  apply downward_allRV_of_downward
  apply downward_allRV
  exact (((isQF_relabel hG _).inf (isQF_relabel (qf_guard hC.2) _)).inf
    (isQF_relabel (qf_guard hD.2) _)).imp
      ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF)

private theorem comp_finAppend {A B : Type} {m n : ℕ} (f : A → B)
    (x : Fin m → A) (y : Fin n → A) :
    f ∘ Fin.append x y = Fin.append (f ∘ x) (f ∘ y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.append_left]
  · simp only [Function.comp_apply, Fin.append_right]

private theorem finAppend_blocks {A : Type} {m n : ℕ} (x : Fin (m + n) → A) :
    Fin.append (leftBlock x) (rightBlock x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

private theorem holds_compareWeights {K A T α : Type} [LRV.Structure K] [CommMonoidWithZero A]
    [CommMonoid T] (J : RVView K A) (ν : A →* T)
    (hν : ∀ x y, (iLe (J.enc x) (J.enc y) ∧ iLe (J.enc y) (J.enc x)) ↔ ν x = ν y)
    (pt : K) (s : α → K) (C D : WeightChart α)
    (G : LRVpt.Formula ((α ⊕ Fin C.m) ⊕ Fin D.m)) :
    Holds pt (compareWeights C D G) s ↔
      ∀ (x : Fin C.m → A) (y : Fin D.m → A) (u : Fin C.r → A) (v : Fin D.r → A),
        Holds pt G (Sum.elim (Sum.elim s (J.enc ∘ x)) (J.enc ∘ y)) →
        C.witness J pt s x u → D.witness J pt s y v →
        (∏ i, ν (u i) ^ (weightScale C D / C.denom i)) =
          ∏ j, ν (v j) ^ (weightScale C D / D.denom j) := by
  unfold compareWeights
  rw [J.all]
  simp only [J.all]
  let φ := (G.relabel (Sum.inl ∘ packPair) ⊓
      (rvGuard C.graph).relabel (Sum.map blockL (Fin.castAdd D.r))) ⊓
      (rvGuard D.graph).relabel (Sum.map blockR (Fin.natAdd C.r))
  let N := weightScale C D
  let t : LRVpt.Term ((α ⊕ Fin (C.m + D.m)) ⊕ Fin (C.r + D.r)) :=
    monomial C.denom N (Sum.inr ∘ Fin.castAdd D.r)
  let r : LRVpt.Term ((α ⊕ Fin (C.m + D.m)) ⊕ Fin (C.r + D.r)) :=
    monomial D.denom N (Sum.inr ∘ Fin.natAdd C.r)
  have hbody (x : Fin C.m → A) (y : Fin D.m → A) (u : Fin C.r → A) (v : Fin D.r → A) :
      Holds pt (φ.imp (PtTerm.le t r ⊓ PtTerm.le r t))
        (Sum.elim (Sum.elim s (J.enc ∘ Fin.append x y)) (J.enc ∘ Fin.append u v)) ↔
        (Holds pt G (Sum.elim (Sum.elim s (J.enc ∘ x)) (J.enc ∘ y)) →
          C.witness J pt s x u → D.witness J pt s y v →
          (∏ i, ν (u i) ^ (N / C.denom i)) = ∏ j, ν (v j) ^ (N / D.denom j)) := by
    let a := Sum.elim (Sum.elim s (J.enc ∘ Fin.append x y)) (J.enc ∘ Fin.append u v)
    have hG : a ∘ (Sum.inl ∘ packPair) =
        Sum.elim (Sum.elim s (J.enc ∘ x)) (J.enc ∘ y) := by
      change Sum.elim s (J.enc ∘ Fin.append x y) ∘ packPair = _
      rw [comp_finAppend, packPair_assign]
    have hC : a ∘ Sum.map blockL (Fin.castAdd D.r) =
        Sum.elim (Sum.elim s (J.enc ∘ x)) (J.enc ∘ u) := by
      funext i
      rcases i with (i | i) | i <;>
        simp only [a, blockL, Sum.map_inl, Sum.map_inr, id_eq, Function.comp_apply,
          Sum.elim_inl, Sum.elim_inr, Fin.append_left]
    have hD : a ∘ Sum.map blockR (Fin.natAdd C.r) =
        Sum.elim (Sum.elim s (J.enc ∘ y)) (J.enc ∘ v) := by
      funext i
      rcases i with (i | i) | i <;>
        simp only [a, blockR, Sum.map_inl, Sum.map_inr, id_eq, Function.comp_apply,
          Sum.elim_inl, Sum.elim_inr, Fin.append_right]
    have ht := realize_monomial J pt a C.denom N (Sum.inr ∘ Fin.castAdd D.r) u
      (funext fun i => congrArg J.enc (Fin.append_left u v i))
    have hr := realize_monomial J pt a D.denom N (Sum.inr ∘ Fin.natAdd C.r) v
      (funext fun i => congrArg J.enc (Fin.append_right u v i))
    change Holds pt (φ.imp (PtTerm.le t r ⊓ PtTerm.le r t)) a ↔ _
    rw [holds_imp]
    simp only [φ, holds_inf, holds_relabel, hG, hC, hD, J.guard,
      WeightChart.witness]
    have hw : (Holds pt (PtTerm.le t r) a ∧ Holds pt (PtTerm.le r t) a) ↔
        (∏ i, ν (u i) ^ (N / C.denom i)) = ∏ j, ν (v j) ^ (N / D.denom j) := by
      simp only [holds_le, t, r, ht, hr, hν, map_prod, map_pow]
    rw [hw]
    exact ⟨fun h hg hc hd => h ⟨⟨hg, hc⟩, hd⟩, fun h ⟨⟨hg, hc⟩, hd⟩ => h hg hc hd⟩
  constructor
  · intro h x y u v
    exact (hbody x y u v).mp (h (Fin.append x y) (Fin.append u v))
  · intro h x u
    rw [← finAppend_blocks x, ← finAppend_blocks u]
    exact (hbody _ _ _ _).mpr (h _ _ _ _)

private def linkFormula {α : Type} (C D : WeightChart α)
    (G : LRVpt.Formula ((α ⊕ Fin C.m) ⊕ Fin D.m)) : LRVpt.Formula α :=
  (C.functional ⊓ D.functional) ⊓
    ((mapsTo C.dom D.dom G ⊓ mapsTo D.dom C.dom (G.relabel pairSwap)) ⊓ compareWeights C D G)

private theorem linkFormula_down {α : Type} {C D : WeightChart α}
    (hC : C.IsQF) (hD : D.IsQF) {G : LRVpt.Formula ((α ⊕ Fin C.m) ⊕ Fin D.m)}
    (hG : G.IsQF) : Downward (linkFormula C D G) :=
  ((WeightChart.functional_down hC).inf (WeightChart.functional_down hD)).inf
    (((downward_mapsTo hC.1 hD.1 hG).inf
      (downward_mapsTo hD.1 hC.1 (isQF_relabel hG pairSwap))).inf
      (compareWeights_down hC hD hG))

/-! ## Evaluation in the two kinds of structure -/

private theorem model_sameValue (R : HenRealization) (x y : CanonicalRV.RVSort R.M) :
    (iLe ((modelView R).enc x) ((modelView R).enc y) ∧
      iLe ((modelView R).enc y) ((modelView R).enc x)) ↔
        RVOperations.vrvHom x = RVOperations.vrvHom y := by
  change (iLe x.val y.val ∧ iLe y.val x.val) ↔ Values.vrv x = Values.vrv y
  rw [← Values.vrv_le_iff, ← Values.vrv_le_iff, le_antisymm_iff]

private def localRat (L : PointedLocalField) (x : WithZero (RVLUnit L.carrier)) : ℚ :=
  x.elim 0 (fun t => vrvZ L.carrier t)

private def localValue (L : PointedLocalField) :
    WithZero (RVLUnit L.carrier) →* WithZero (Multiplicative ℚ) where
  toFun x := x.elim 0 fun t => (Multiplicative.ofAdd (vrvZ L.carrier t : ℚ) :
    Multiplicative ℚ)
  map_one' := by
    have he := vrvZ_rv (L := L.carrier) one_ne_zero
      (ACVFQE.Models.ConcreteValued.rv_one (vL L.carrier))
    change (some (Multiplicative.ofAdd (vrvZ L.carrier 1 : ℚ)) :
      WithZero (Multiplicative ℚ)) = some (Multiplicative.ofAdd (0 : ℚ))
    rw [he, ordZ_one, Int.cast_zero]
  map_mul' := by
    intro x y
    cases x with
    | zero => exact (zero_mul _).symm
    | coe x =>
      cases y with
      | zero => exact (mul_zero _).symm
      | coe y =>
        change (some (Multiplicative.ofAdd (vrvZ L.carrier (x * y) : ℚ)) :
          WithZero (Multiplicative ℚ)) =
            some (Multiplicative.ofAdd ((vrvZ L.carrier x : ℚ) + (vrvZ L.carrier y : ℚ)))
        rw [vrvZ_mul, Int.cast_add]

private theorem localValue_nonzero (L : PointedLocalField) {x : WithZero (RVLUnit L.carrier)}
    (hx : x ≠ 0) :
    localValue L x = (Multiplicative.ofAdd (localRat L x) : Multiplicative ℚ) := by
  cases x with
  | zero => exact (hx rfl).elim
  | coe x => rfl

private theorem local_sameValue (L : PointedLocalField) (x y : WithZero (RVLUnit L.carrier)) :
    (iLe ((localView L).enc x) ((localView L).enc y) ∧
      iLe ((localView L).enc y) ((localView L).enc x)) ↔ localValue L x = localValue L y := by
  have he :
      (iLe ((localView L).enc x) ((localView L).enc y) ∧
        iLe ((localView L).enc y) ((localView L).enc x)) ↔
        RVCalc.vrv (vL L.carrier) x = RVCalc.vrv (vL L.carrier) y :=
    ((ACVFQE.Models.ConcreteValued.le_inr (vL L.carrier) x y).and
      (ACVFQE.Models.ConcreteValued.le_inr (vL L.carrier) y x)).trans
        (and_comm.trans le_antisymm_iff.symm)
  rw [he]
  cases x with
  | zero =>
    cases y with
    | zero => exact iff_of_true rfl rfl
    | coe y =>
      obtain ⟨a, ha, hr⟩ := RVCalc.rv_surjective (vL L.carrier) y
      refine iff_of_false ?_ (by intro h; exact WithZero.coe_ne_zero h.symm)
      change RVCalc.vrv (vL L.carrier) none ≠ RVCalc.vrv (vL L.carrier) (some y)
      rw [← hr, RVCalc.vrv_rv]
      exact ((vL L.carrier).ne_zero_iff.mpr ha).symm
  | coe x =>
    cases y with
    | zero =>
      obtain ⟨a, ha, hr⟩ := RVCalc.rv_surjective (vL L.carrier) x
      refine iff_of_false ?_ (by intro h; exact WithZero.coe_ne_zero h)
      change RVCalc.vrv (vL L.carrier) (some x) ≠ RVCalc.vrv (vL L.carrier) none
      rw [← hr, RVCalc.vrv_rv]
      exact (vL L.carrier).ne_zero_iff.mpr ha
    | coe y =>
      obtain ⟨a, ha, hr⟩ := RVCalc.rv_surjective (vL L.carrier) x
      obtain ⟨b, hb, hs⟩ := RVCalc.rv_surjective (vL L.carrier) y
      change RVCalc.vrv (vL L.carrier) (some x) = RVCalc.vrv (vL L.carrier) (some y) ↔ _
      rw [← hr, ← hs, RVCalc.vrv_rv, RVCalc.vrv_rv, vL_eq_iff ha hb]
      change _ ↔ some (Multiplicative.ofAdd (vrvZ L.carrier x : ℚ)) =
        some (Multiplicative.ofAdd (vrvZ L.carrier y : ℚ))
      rw [vrvZ_rv ha hr, vrvZ_rv hb hs, Option.some.injEq]
      exact (Int.cast_inj (α := ℚ)).symm

private theorem product_weight_pow {T : Type} [CommMonoid T] {r : ℕ}
    (v γ : Fin r → T) (d : Fin r → ℕ) (N : ℕ)
    (hv : ∀ i, γ i ^ d i = v i) (hd : ∀ i, d i ∣ N) :
    (∏ i, v i ^ (N / d i)) = (∏ i, γ i) ^ N := by
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [← hv, ← pow_mul, Nat.mul_div_cancel' (hd j)]

private def localWeight {α : Type} (L : PointedLocalField) (C : WeightChart α)
    (w : Fin C.r → WithZero (RVLUnit L.carrier)) : ℚ :=
  ∑ j, localRat L (w j) / (C.denom j : ℚ)

private theorem localWeight_pow {α : Type} (L : PointedLocalField) (C : WeightChart α)
    (w : Fin C.r → WithZero (RVLUnit L.carrier)) (hw : ∀ j, w j ≠ 0)
    (N : ℕ) (hN : ∀ j, C.denom j ∣ N) :
    (∏ j, localValue L (w j) ^ (N / C.denom j)) =
      (↑(Multiplicative.ofAdd (localWeight L C w)) : WithZero (Multiplicative ℚ)) ^ N := by
  let γ (i : Fin C.r) : Multiplicative ℚ :=
    Multiplicative.ofAdd (localRat L (w i) / (C.denom i : ℚ))
  have hpow (i : Fin C.r) : (↑(γ i) : WithZero (Multiplicative ℚ)) ^ C.denom i =
      localValue L (w i) := by
    rw [localValue_nonzero L (hw i), ← WithZero.coe_pow]
    apply congrArg (fun z : Multiplicative ℚ => (z : WithZero (Multiplicative ℚ)))
    change (C.denom i : ℚ) * (localRat L (w i) / (C.denom i : ℚ)) = _
    exact mul_div_cancel₀ _ (by exact_mod_cast (C.denom_pos i).ne')
  rw [product_weight_pow _ _ _ N hpow hN]
  have hp := map_prod (WithZero.coeMonoidHom (α := Multiplicative ℚ)) γ Finset.univ
  change (↑(∏ i, γ i) : WithZero (Multiplicative ℚ)) =
    ∏ i, (↑(γ i) : WithZero (Multiplicative ℚ)) at hp
  rw [← hp, ← ofAdd_sum]
  rfl

private theorem localWeight_eq_of_pow {x y : ℚ} {N : ℕ}
    (hN : 0 < N)
    (he : (↑(Multiplicative.ofAdd x) : WithZero (Multiplicative ℚ)) ^ N =
      (↑(Multiplicative.ofAdd y) : WithZero (Multiplicative ℚ)) ^ N) : x = y := by
  rw [← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_inj] at he
  change (N : ℚ) * x = (N : ℚ) * y at he
  exact mul_left_cancel₀ (by exact_mod_cast hN.ne') he

private def chartValid {α : Type} (C : WeightChart α) (L : PointedLocalField) (s : α → L.K) :=
  ∀ x : C.points (localView L) L.pt s, ∃! w, C.witness (localView L) L.pt s x.val w

open Classical in
private def chartWeightL {α : Type} (C : WeightChart α) (L : PointedLocalField) (s : α → L.K)
    (x : C.points (localView L) L.pt s) : WithTop ℚ :=
  if h : ∃! w, C.witness (localView L) L.pt s x.val w then
    localWeight L C h.choose
  else ⊤

private theorem chartWeightL_eq {α : Type} (C : WeightChart α) (L : PointedLocalField)
    (s : α → L.K) (h : chartValid C L s) (x : C.points (localView L) L.pt s)
    (w : Fin C.r → WithZero (RVLUnit L.carrier))
    (hw : C.witness (localView L) L.pt s x.val w) :
    chartWeightL C L s x = (localWeight L C w : WithTop ℚ) := by
  rw [chartWeightL, dite_eq_left (h x)]
  exact congrArg (fun z => (localWeight L C z : WithTop ℚ)) ((h x).choose_spec.2 w hw).symm

private def chartEval {α : Type} (C : WeightChart α) (L : PointedLocalField) (s : α → L.K) :=
  ∑' x : C.points (localView L) L.pt s, qpowQ L.carrier (chartWeightL C L s x)

private theorem linkFormula_local {α : Type} (L : PointedLocalField) (s : α → L.K)
    (C D : WeightChart α) (G : LRVpt.Formula ((α ⊕ Fin C.m) ⊕ Fin D.m))
    (h : Holds L.pt (linkFormula C D G) s) :
    chartValid C L s ∧ chartValid D L s ∧ chartEval C L s = chartEval D L s := by
  simp only [linkFormula, holds_inf] at h
  let J := localView L
  have hc := (C.holds_functional J L.pt s).mp h.1.1
  have hd := (D.holds_functional J L.pt s).mp h.1.2
  obtain ⟨e, he⟩ := equiv_of_relation
    (fun x : C.points J L.pt s => fun y : D.points J L.pt s =>
      Holds L.pt G (Sum.elim (Sum.elim s (J.enc ∘ x.val)) (J.enc ∘ y.val)))
    ((holds_mapsTo J L.pt s C D G).mp h.2.1.1) (by
      intro y
      have hh := (holds_mapsTo J L.pt s D C (G.relabel pairSwap)).mp h.2.1.2 y
      exact (existsUnique_congr fun x => holds_pairSwap L.pt s G _ _).mp hh)
  have hw := (holds_compareWeights J (localValue L) (local_sameValue L) L.pt s C D G).mp h.2.2
  refine ⟨hc, hd, ?_⟩
  unfold chartEval
  rw [← e.tsum_eq (fun y => qpowQ L.carrier (chartWeightL D L s y))]
  apply tsum_congr
  intro x
  obtain ⟨u, hu, _⟩ := hc x
  obtain ⟨v, hv, _⟩ := hd (e x)
  have hp := hw x.val (e x).val u v ((he x _).mpr rfl) hu hv
  rw [localWeight_pow L C u hu.1 _ (weightScale_dvd C D).1,
    localWeight_pow L D v hv.1 _ (weightScale_dvd C D).2] at hp
  rw [chartWeightL_eq C L s hc x u hu, chartWeightL_eq D L s hd (e x) v hv,
    localWeight_eq_of_pow (weightScale_pos C D) hp]

/-! ## Realizing weighted domains -/

/-- The ambient domain and combined weight represented by a weighted domain formula. -/
private structure ChartModel (R : HenRealization) {α : Type} (C : WeightChart α)
    (s : α → R.M) {k : ℕ} (W : RVCode.Obj R k) where
  arity : W.underlying.arity = C.m
  dom : ∀ x : Fin C.m → CanonicalRV.RVSort R.M,
    (fun j => x (Fin.cast arity j)) ∈ W.underlying.domain.carrier ↔
      Holds R.ϖ C.dom (Sum.elim s (Subtype.val ∘ x))
  witness : ∀ w : W.underlying.domain,
    ∃! t, C.witness (modelView R) R.ϖ s (fun j => w.val (Fin.cast arity.symm j)) t
  weight : ∀ (w : W.underlying.domain) (t : Fin C.r → CanonicalRV.RVSort R.M),
    C.witness (modelView R) R.ϖ s (fun j => w.val (Fin.cast arity.symm j)) t →
    ∀ N, (∀ j, C.denom j ∣ N) →
      (∏ j, RVOperations.vrvHom (t j) ^ (N / C.denom j)) =
        ((W.combinedWeight w).val) ^ N

private def ChartModel.points {R : HenRealization} {α : Type} {C : WeightChart α}
    {s : α → R.M} {k : ℕ} {W : RVCode.Obj R k} (H : ChartModel R C s W) :
    C.points (modelView R) R.ϖ s ≃ W.underlying.domain where
  toFun x := ⟨fun j => x.val (Fin.cast H.arity j), (H.dom x.val).mpr x.property⟩
  invFun w := ⟨fun j => w.val (Fin.cast H.arity.symm j), (H.dom _).mp (by
    have he : (fun j => w.val (Fin.cast H.arity.symm (Fin.cast H.arity j))) = w.val := by
      funext j
      rw [Fin.cast_cast, Fin.cast_eq_self]
    rw [he]
    exact w.property)⟩
  left_inv x := Subtype.ext (by funext i; simp only [Fin.cast_cast, Fin.cast_eq_self])
  right_inv w := Subtype.ext (by funext i; simp only [Fin.cast_cast, Fin.cast_eq_self])

private theorem code_model {R : HenRealization} {p q k : ℕ} {U : RVCode p q k}
    {s : Fin p ⊕ Fin q → R.M} {W : RVCode.Obj R k} (H : U.Realizes R s W) :
    ChartModel R (chartOf U) s W := by
  refine ⟨H.arity, H.dom, ?_, ?_⟩
  all_goals
    intro w
    obtain ⟨δ, hδ, hform⟩ := H.form w
    choose v hvgraph hvpow using hδ
    let t := Fin.append (fun i => (W.underlying.target w i).val) (fun j => (v j).val)
    have ht (z : Fin (chartOf U).r → CanonicalRV.RVSort R.M) :
        (chartOf U).witness (modelView R) R.ϖ s
          (fun j => w.val (Fin.cast H.arity.symm j)) z ↔ z = t := by
      unfold WeightChart.witness
      rw [chartOf_graph]
      rw (config := { transparency := .default })
        [H.graph w (fun i => (leftBlock z i).val) (fun i => (leftBlock z i).property)]
      have hpres (j : Fin U.form.r) :
          Holds R.ϖ (U.form.pres j).graph
            (Sum.elim (Sum.elim s (fun i => (w.val (Fin.cast H.arity.symm i)).val))
              (fun _ => (rightBlock z j).val)) ↔ (rightBlock z j).val = (v j).val.val :=
        hvgraph j _ (rightBlock z j).property
      change ((∀ i, z i ≠ 0) ∧
        ((fun i => (leftBlock z i).val) = fun i => ((W.underlying.volume w).val i).val) ∧
        (∀ j, Holds R.ϖ (U.form.pres j).graph
          (Sum.elim (Sum.elim s (fun i => (w.val (Fin.cast H.arity.symm i)).val))
            (fun _ => (rightBlock z j).val)))) ↔ _
      simp only [hpres]
      constructor
      · rintro ⟨_, hleft, hright⟩
        funext j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp only [t, Fin.append_left]
          exact Subtype.ext (congrFun hleft i)
        · simp only [t, Fin.append_right]
          exact Subtype.ext (hright i)
      · rintro rfl
        refine ⟨?_, ?_, ?_⟩
        · intro i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp only [t, Fin.append_left]
            intro hz
            exact (W.underlying.target w j).property (Subtype.ext
              ((congrArg Subtype.val hz).trans RVOperations.zero_val))
          · simp only [t, Fin.append_right]
            intro hz
            exact (v j).property (Subtype.ext
              ((congrArg Subtype.val hz).trans RVOperations.zero_val))
        · funext i
          exact congrArg Subtype.val (Fin.append_left _ _ i)
        · intro j
          exact congrArg Subtype.val (Fin.append_right _ _ j)
  · exact ⟨t, (ht t).mpr rfl, fun z hz => (ht z).mp hz⟩
  · intro z hz N hN
    have he := (ht z).mp hz
    subst z
    let γ := Fin.append
      (fun i => DiamondIntegral.Section2.rvFiniteValue (W.underlying.target w i)) δ
    have hγ (i : Fin (chartOf U).r) :
        (Values.gammaValHom (γ i ^ (chartOf U).denom i)) =
          RVOperations.vrvHom (t i) := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · change ((γ (Fin.castAdd U.form.r j) ^
            (chartOf U).denom (Fin.castAdd U.form.r j)).val) = _
        simp only [Fin.addCases_left, γ, t, Fin.append_left, pow_one,
          DiamondIntegral.Section2.rvFiniteValue_val]
        rfl
      · change ((γ (Fin.natAdd k j) ^ (chartOf U).denom (Fin.natAdd k j)).val) = _
        simp only [Fin.addCases_right, γ, t, Fin.append_right, hvpow,
          DiamondIntegral.Section2.rvFiniteValue_val]
        rfl
    have hp (i : Fin (chartOf U).r) :
        Values.gammaValHom (γ i) ^ (chartOf U).denom i = RVOperations.vrvHom (t i) :=
      (map_pow Values.gammaValHom _ _).symm.trans (hγ i)
    rw [product_weight_pow _ _ _ N hp hN, ← map_prod]
    have hew : (∏ i, γ i) = W.combinedWeight w := by
      rw [GammaGroundMeasuredRVObject.combinedWeight, hform, Fin.prod_univ_add]
      simp only [γ, Fin.append_left, Fin.append_right, mul_comm]
    rw [hew]
    rfl

private theorem chartOf_localWitness {p q k : ℕ} (U : RVCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (x : Fin U.m → L.RV)
    (f : Fin k → RVLUnit L.carrier) (v : Fin U.form.r → RVLUnit L.carrier) :
    (chartOf U).witness (localView L) L.pt (L.assign b c) x
        (fun i => some (Fin.append f v i)) ↔
      Holds L.pt U.graph (Sum.elim (U.assignL L b c x) (fun i => L.rvPt (f i))) ∧
        ∀ j, (U.form.pres j).HoldsL L (U.assignL L b c x) (v j) := by
  unfold WeightChart.witness
  change ((∀ i, (↑(Fin.append f v i) : WithZero (RVLUnit L.carrier)) ≠ 0) ∧
    Holds L.pt (chartOf U).graph
      (Sum.elim (U.assignL L b c x) (fun i => L.rvPt (Fin.append f v i)))) ↔ _
  rw [and_iff_right (fun _ => WithZero.coe_ne_zero), chartOf_graph]
  have hf : leftBlock (fun i => L.rvPt (Fin.append f v i)) = fun i => L.rvPt (f i) :=
    funext fun i => congrArg L.rvPt (Fin.append_left f v i)
  rw [hf]
  simp only [rightBlock, Fin.append_right, PresCode.HoldsL]

private theorem coe_tuple {A : Type} [One A] {n : ℕ} (x : Fin n → WithZero A)
    (hx : ∀ i, x i ≠ 0) : ∃ y : Fin n → A, x = fun i => some (y i) := by
  have he (i : Fin n) : ∃ y : A, x i = some y := by
    cases h : x i with
    | zero => exact (hx i h).elim
    | coe y => exact ⟨y, rfl⟩
  choose y hy using he
  exact ⟨y, funext hy⟩

private theorem chartOf_eval {p q k : ℕ} (U : RVCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (h : chartValid (chartOf U) L (L.assign b c)) :
    chartEval (chartOf U) L (L.assign b c) = U.evL L b c := by
  unfold chartEval RVCode.evL
  apply tsum_congr
  intro x
  obtain ⟨w, hw, hu⟩ := h x
  obtain ⟨a, rfl⟩ := coe_tuple w hw.1
  let f := leftBlock (p := k) a
  let v := rightBlock (p := k) a
  have haw : Fin.append f v = a := finAppend_blocks a
  rw [← haw] at hw hu
  obtain ⟨hf, hv⟩ := (chartOf_localWitness U L b c x.val f v).mp hw
  have hf' : ∃! y : Fin k → RVLUnit L.carrier,
      Holds L.pt U.graph (Sum.elim (U.assignL L b c x.val) (fun i => L.rvPt (y i))) := by
    refine ⟨f, hf, fun y hy => ?_⟩
    have he := hu _ ((chartOf_localWitness U L b c x.val y v).mpr ⟨hy, hv⟩)
    exact funext fun i => Option.some.inj (by
      simpa only [Fin.append_left] using congrFun he (Fin.castAdd U.form.r i))
  have hv' (j : Fin U.form.r) : ∃! t, (U.form.pres j).HoldsL L (U.assignL L b c x.val) t := by
    classical
    refine ⟨v j, hv j, fun t ht => ?_⟩
    let z := Function.update v j t
    have hz (i : Fin U.form.r) : (U.form.pres i).HoldsL L (U.assignL L b c x.val) (z i) := by
      by_cases he : i = j
      · subst i
        simpa only [z, Function.update_self] using ht
      · simpa only [z, Function.update_of_ne he] using hv i
    have he := hu _ ((chartOf_localWitness U L b c x.val f z).mpr ⟨hf, hz⟩)
    exact Option.some.inj (by
      simpa only [Fin.append_right, z, Function.update_self] using congrFun he (Fin.natAdd k j))
  apply congrArg (qpowQ L.carrier)
  rw [chartWeightL_eq _ _ _ h x _ hw]
  have hgraph : U.fL L b c x.val = some f := by
    unfold RVCode.fL graphValueL
    rw [dite_eq_left hf', hf'.choose_spec.2 f hf]
  have hform : U.formL L b c x.val =
      (↑(∑ j : Fin U.form.r, (vrvZ L.carrier (v j) : ℚ) /
        ((U.form.pres j).n : ℚ)) : WithTop ℚ) := by
    unfold RVCode.formL FormCode.valueL
    rw [WithTop.coe_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold PresCode.valueL
    rw [dite_eq_left (hv' j), (hv' j).choose_spec.2 _ (hv j)]
  rw [RVCode.weightL, hgraph]
  change _ = U.formL L b c x.val + ∑ i, ((vrvZ L.carrier (f i) : ℚ) : WithTop ℚ)
  have he : ((↑(∑ i : Fin k, (vrvZ L.carrier (f i) : ℚ))) : WithTop ℚ) =
      ∑ i : Fin k, ((vrvZ L.carrier (f i) : ℚ) : WithTop ℚ) :=
    WithTop.coe_sum _ _
  refine Eq.trans ?_ ((WithTop.coe_add _ _).trans (congrArg₂ (· + ·) hform.symm he))
  apply congrArg (fun z : ℚ => (z : WithTop ℚ))
  rw [localWeight, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
    localRat, Option.elim_some, Nat.cast_one, div_one, add_comm]

private theorem WeightChart.valid_relabel {α β : Type} (C : WeightChart α) (g : α → β)
    (L : PointedLocalField) (s : β → L.K) :
    chartValid (C.relabel g) L s ↔ chartValid C L (s ∘ g) := by
  let e : (C.relabel g).points (localView L) L.pt s ≃ C.points (localView L) L.pt (s ∘ g) :=
    Equiv.subtypeEquivRight fun x => C.relabel_dom L.pt g s (Sum.inr ∘ x)
  unfold chartValid
  refine e.forall_congr' fun x => ?_
  exact existsUnique_congr fun w => C.relabel_witness (localView L) L.pt g s x.val w

private theorem WeightChart.eval_relabel {α β : Type} (C : WeightChart α) (g : α → β)
    (L : PointedLocalField) (s : β → L.K) (h : chartValid (C.relabel g) L s) :
    chartEval (C.relabel g) L s = chartEval C L (s ∘ g) := by
  let e : (C.relabel g).points (localView L) L.pt s ≃ C.points (localView L) L.pt (s ∘ g) :=
    Equiv.subtypeEquivRight fun x => C.relabel_dom L.pt g s (Sum.inr ∘ x)
  unfold chartEval
  rw [← e.tsum_eq (fun x => qpowQ L.carrier (chartWeightL C L (s ∘ g) x))]
  apply tsum_congr
  intro x
  obtain ⟨w, hw, _⟩ := h x
  rw [chartWeightL_eq _ _ _ h x w hw,
    chartWeightL_eq _ _ _ ((C.valid_relabel g L s).mp h) (e x) w
      ((C.relabel_witness (localView L) L.pt g s x.val w).mp hw)]
  rfl

private theorem ChartModel.relabel {R : HenRealization} {α β : Type} {C : WeightChart α}
    (g : α → β) (s : β → R.M) {k : ℕ} {W : RVCode.Obj R k}
    (H : ChartModel R C (s ∘ g) W) : ChartModel R (C.relabel g) s W :=
  ⟨H.arity, fun x => (H.dom x).trans (C.relabel_dom R.ϖ g s (Subtype.val ∘ x)).symm,
    fun w => (existsUnique_congr fun t => C.relabel_witness (modelView R) R.ϖ g s _ t).mpr
      (H.witness w),
    fun w t ht => H.weight w t ((C.relabel_witness (modelView R) R.ϖ g s _ t).mp ht)⟩

/-! ## Certificates from measured isomorphisms -/

private theorem exists_mapFormula (R : HenRealization) {m n : ℕ}
    {A : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base
      (SpecialTransformations.Section4.rawRVSpace m)}
    {D : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base
      (SpecialTransformations.Section4.rawRVSpace n)}
    (f : GammaGroundMap A D) :
    ∃ (p q : ℕ) (s : Fin p ⊕ Fin q → R.base)
      (G : LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ Fin m) ⊕ Fin n)),
      IsSorted s ∧ G.IsQF ∧ ∀ (x : A) (y : D),
        Holds R.ϖ G (Sum.elim (Sum.elim (Subtype.val ∘ s) (Subtype.val ∘ x.val))
          (Subtype.val ∘ y.val)) ↔ f x = y := by
  open SpecialTransformations.Section4 in
  let F := GammaGroundMap.ofGlobal f.graphSet
    (GammaGroundDefSet.univ R.hc R.S.toGammaGroundContext.base (rawRVSpace (m + n)))
    (rvAppendMap R.S.toGammaGroundContext.base.real m n) (fun _ => Set.mem_univ _)
  obtain ⟨p, q, s, φ, hs, hφ, hp⟩ := exists_code_of_rv R F.image
  let g : (Fin p ⊕ Fin q) ⊕ Fin (m + n) → ((Fin p ⊕ Fin q) ⊕ Fin m) ⊕ Fin n :=
    Sum.elim (Sum.inl ∘ Sum.inl) (Fin.addCases (Sum.inl ∘ Sum.inr) Sum.inr)
  refine ⟨p, q, s, φ.relabel g, hs, isQF_relabel hφ g, ?_⟩
  intro x y
  have he :
      Sum.elim (Sum.elim (Subtype.val ∘ s) (Subtype.val ∘ x.val)) (Subtype.val ∘ y.val) ∘ g =
        Sum.elim (Subtype.val ∘ s)
          (SpecialTransformations.Section4.rvValues (Fin.append x.val y.val)) := by
    funext i
    rcases i with i | i
    · rfl
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [g, Function.comp_apply, Sum.elim_inr, Sum.elim_inl, Fin.addCases_left,
          SpecialTransformations.Section4.rvValues]
        exact congrArg Subtype.val (Fin.append_left x.val y.val j).symm
      · simp only [g, Function.comp_apply, Sum.elim_inr, Fin.addCases_right,
          SpecialTransformations.Section4.rvValues]
        exact congrArg Subtype.val (Fin.append_right x.val y.val j).symm
  rw [holds_relabel, he]
  refine (hp (Fin.append x.val y.val)).symm.trans ?_
  constructor
  · rintro ⟨z, hz⟩
    have he' : z.val = (x.val, y.val) :=
      SpecialTransformations.Section4.rvAppend_injective hz
    obtain ⟨a, ha, hv⟩ := z.property
    rw [he'] at ha hv
    have hx : a = x := Subtype.ext ha
    exact Subtype.ext (hx ▸ hv)
  · intro h
    refine ⟨⟨(x.val, y.val), x, rfl, congrArg Subtype.val h⟩, rfl⟩

private theorem holds_link_model (R : HenRealization) {α : Type} (C D : WeightChart α)
    (s : α → R.M) {k : ℕ} {U V : RVCode.Obj R k}
    (hC : ChartModel R C s U) (hD : ChartModel R D s V)
    (f : GammaGroundMeasuredRVHom U V) (G : LRVpt.Formula ((α ⊕ Fin C.m) ⊕ Fin D.m))
    (hG : ∀ (x : C.points (modelView R) R.ϖ s) (y : D.points (modelView R) R.ϖ s),
      Holds R.ϖ G (Sum.elim (Sum.elim s (Subtype.val ∘ x.val)) (Subtype.val ∘ y.val)) ↔
        f.bijection.map (hC.points x) = hD.points y)
    (hG' : ∀ (x : Fin C.m → CanonicalRV.RVSort R.M) (y : Fin D.m → CanonicalRV.RVSort R.M),
      Holds R.ϖ G (Sum.elim (Sum.elim s (Subtype.val ∘ x)) (Subtype.val ∘ y)) →
        (Holds R.ϖ C.dom (Sum.elim s (Subtype.val ∘ x)) ∧
          Holds R.ϖ D.dom (Sum.elim s (Subtype.val ∘ y)))) :
    Holds R.ϖ (linkFormula C D G) s := by
  let J := modelView R
  let e := hC.points.trans ((Equiv.ofBijective f.bijection.map f.bijection.bijective).trans
    hD.points.symm)
  unfold linkFormula
  simp only [holds_inf]
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · apply (C.holds_functional J R.ϖ s).mpr
    intro x
    exact hC.witness (hC.points x)
  · apply (D.holds_functional J R.ϖ s).mpr
    intro x
    exact hD.witness (hD.points x)
  · apply (holds_mapsTo J R.ϖ s C D G).mpr
    intro x
    refine ⟨e x, (hG x _).mpr ?_, fun y hy => ?_⟩
    · exact (hD.points.apply_symm_apply _).symm
    · apply hD.points.injective
      exact ((hG x y).mp hy).symm.trans (hD.points.apply_symm_apply _).symm
  · apply (holds_mapsTo J R.ϖ s D C _).mpr
    intro y
    have hiff (x : C.points J R.ϖ s) :
        Holds R.ϖ (G.relabel pairSwap)
            (Sum.elim (Sum.elim s (J.enc ∘ y.val)) (J.enc ∘ x.val)) ↔ e x = y :=
      (holds_pairSwap R.ϖ s G _ _).trans ((hG x y).trans
        ⟨fun h => hD.points.injective ((hD.points.apply_symm_apply _).trans h),
          fun h => (hD.points.apply_symm_apply _).symm.trans (congrArg hD.points h)⟩)
    rw [existsUnique_congr hiff]
    exact ⟨e.symm y, e.apply_symm_apply _, fun x hx => e.injective (hx.trans
      (e.apply_symm_apply _).symm)⟩
  · apply (holds_compareWeights J RVOperations.vrvHom.toMonoidHom (model_sameValue R)
      R.ϖ s C D G).mpr
    intro x y u v hg hu hv
    obtain ⟨hx, hy⟩ := hG' x y hg
    let x' : C.points J R.ϖ s := ⟨x, hx⟩
    let y' : D.points J R.ϖ s := ⟨y, hy⟩
    have hf := f.preserves (hC.points x')
    have he := (hG x' y').mp hg
    rw [he] at hf
    have hc := hC.weight (hC.points x') u hu _ (weightScale_dvd C D).1
    have hd := hD.weight (hD.points y') v hv _ (weightScale_dvd C D).2
    exact hc.trans ((congrArg (fun z : Γ R.M => z.val ^ weightScale C D) hf).trans hd.symm)

/-- Certificates with an arbitrary common index type for the free parameters. -/
private def ScopedCert (R : HenRealization) {α : Type} (a : α → R.base)
    (P : ∀ L : PointedLocalField, (α → L.K) → Prop) : Prop :=
  ∃ φ : LRVpt.Formula α, Holds R.basePt φ a ∧
    ∀ (L : PointedLocalField) (s : α → L.K), Holds L.pt φ s → P L s

private theorem ScopedCert.mono {R : HenRealization} {α : Type} {a : α → R.base}
    {P Q : ∀ L : PointedLocalField, (α → L.K) → Prop} (h : ScopedCert R a P)
    (hPQ : ∀ L s, P L s → Q L s) : ScopedCert R a Q := by
  obtain ⟨φ, ha, hl⟩ := h
  exact ⟨φ, ha, fun L s hs => hPQ L s (hl L s hs)⟩

private theorem ScopedCert.and {R : HenRealization} {α : Type} {a : α → R.base}
    {P Q : ∀ L : PointedLocalField, (α → L.K) → Prop} (hP : ScopedCert R a P)
    (hQ : ScopedCert R a Q) : ScopedCert R a (fun L s => P L s ∧ Q L s) := by
  obtain ⟨φ, hφ, hlφ⟩ := hP
  obtain ⟨ψ, hψ, hlψ⟩ := hQ
  refine ⟨φ ⊓ ψ, (holds_inf _ _ _ _).mpr ⟨hφ, hψ⟩, ?_⟩
  intro L s h
  exact ⟨hlφ L s ((holds_inf _ _ _ _).mp h).1, hlψ L s ((holds_inf _ _ _ _).mp h).2⟩

private theorem ScopedCert.ex {R : HenRealization} {α : Type} {a : α → R.base} {p q : ℕ}
    {b : Fin p ⊕ Fin q → R.base} (hb : IsSorted b)
    {P : ∀ L : PointedLocalField, ((α ⊕ (Fin p ⊕ Fin q)) → L.K) → Prop}
    (h : ScopedCert R (Sum.elim a b) P) :
    ScopedCert R a (fun L s => ∃ t : Fin p ⊕ Fin q → L.K, P L (Sum.elim s t)) := by
  obtain ⟨φ, hφ, hl⟩ := h
  refine ⟨exT φ, (holds_exT _ _ _).mpr ⟨b, hb, hφ⟩, ?_⟩
  intro L s hLs
  obtain ⟨t, _, ht⟩ := (holds_exT _ _ _).mp hLs
  exact ⟨t, hl L _ ht⟩

private def chartEq {α : Type} (C D : WeightChart α) (L : PointedLocalField)
    (s : α → L.K) : Prop :=
  chartValid C L s ∧ chartValid D L s ∧ chartEval C L s = chartEval D L s

private theorem certified_iso (R : HenRealization) {α : Type} (a : α → R.base)
    {C D : WeightChart α} (hC : C.IsQF) (hD : D.IsQF) {k : ℕ} {U V : RVCode.Obj R k}
    (HC : ChartModel R C (Subtype.val ∘ a) U) (HD : ChartModel R D (Subtype.val ∘ a) V)
    (f : GammaGroundMeasuredRVHom U V) :
    ScopedCert R a (chartEq C D) := by
  obtain ⟨p, q, b, G, hb, hf, hG⟩ := exists_mapFormula R f.bijection.map
  let s := Sum.elim a b
  let C' := C.relabel (β := α ⊕ (Fin p ⊕ Fin q)) Sum.inl
  let D' := D.relabel (β := α ⊕ (Fin p ⊕ Fin q)) Sum.inl
  let g := Sum.map (Sum.map (Sum.inr : Fin p ⊕ Fin q → α ⊕ (Fin p ⊕ Fin q))
    (Fin.cast HC.arity)) (Fin.cast HD.arity)
  let G' := (C'.dom.relabel Sum.inl ⊓ D'.dom.relabel pairTarget) ⊓ G.relabel g
  have hC' : ChartModel R C' (Subtype.val ∘ s) U :=
    ChartModel.relabel Sum.inl (Subtype.val ∘ s) HC
  have hD' : ChartModel R D' (Subtype.val ∘ s) V :=
    ChartModel.relabel Sum.inl (Subtype.val ∘ s) HD
  have hq : G'.IsQF := ((isQF_relabel (C.relabel_qf hC (β := α ⊕ (Fin p ⊕ Fin q))
    Sum.inl).1 _).inf (isQF_relabel (D.relabel_qf hD (β := α ⊕ (Fin p ⊕ Fin q))
    Sum.inl).1 _)).inf (isQF_relabel hf g)
  have hholds : Holds R.ϖ (linkFormula C' D' G') (Subtype.val ∘ s) := by
    apply holds_link_model R C' D' _ hC' hD' f G'
    · intro x y
      have heC :
          Sum.elim (Sum.elim (Subtype.val ∘ s) (Subtype.val ∘ x.val))
            (Subtype.val ∘ y.val) ∘ Sum.inl =
            Sum.elim (Subtype.val ∘ s) (Subtype.val ∘ x.val) := rfl
      have heD :
          Sum.elim (Sum.elim (Subtype.val ∘ s) (Subtype.val ∘ x.val))
            (Subtype.val ∘ y.val) ∘ pairTarget =
            Sum.elim (Subtype.val ∘ s) (Subtype.val ∘ y.val) := by
        funext j
        cases j <;> rfl
      have heG :
          Sum.elim (Sum.elim (Subtype.val ∘ s) (Subtype.val ∘ x.val))
            (Subtype.val ∘ y.val) ∘ g =
            Sum.elim (Sum.elim (Subtype.val ∘ b) (Subtype.val ∘ (hC'.points x).val))
              (Subtype.val ∘ (hD'.points y).val) := by
        funext j
        rcases j with (j | j) | j <;> rfl
      simp only [G', holds_inf, holds_relabel, heC, heD, heG, hG]
      exact and_iff_right ⟨x.property, y.property⟩
    · intro x y h
      obtain ⟨hh, _⟩ := (holds_inf _ _ _ _).mp h
      obtain ⟨hx, hy⟩ := (holds_inf _ _ _ _).mp hh
      have he : Sum.elim (Sum.elim (Subtype.val ∘ s) (Subtype.val ∘ x))
          (Subtype.val ∘ y) ∘ pairTarget =
          Sum.elim (Subtype.val ∘ s) (Subtype.val ∘ y) := by
        funext j
        cases j <;> rfl
      exact ⟨(holds_relabel R.ϖ C'.dom Sum.inl _).mp hx,
        he ▸ (holds_relabel R.ϖ D'.dom pairTarget _).mp hy⟩
  have HH : ScopedCert R s (chartEq C' D') :=
    ⟨_, R.holds_base_of_downward
      (linkFormula_down (C.relabel_qf hC _) (D.relabel_qf hD _) hq) s hholds,
      fun L t ht => linkFormula_local L t C' D' G' ht⟩
  apply (HH.ex hb).mono
  rintro L t ⟨u, h₁, h₂, he⟩
  exact ⟨(C.valid_relabel Sum.inl L (Sum.elim t u)).mp h₁,
    (D.valid_relabel Sum.inl L (Sum.elim t u)).mp h₂,
    (C.eval_relabel Sum.inl L (Sum.elim t u) h₁).symm.trans
      (he.trans (D.eval_relabel Sum.inl L (Sum.elim t u) h₂))⟩

private theorem certified_class (R : HenRealization) {α : Type} (a : α → R.base)
    {C D : WeightChart α} (hC : C.IsQF) (hD : D.IsQF) {k : ℕ} {U V : RVCode.Obj R k}
    (HC : ChartModel R C (Subtype.val ∘ a) U) (HD : ChartModel R D (Subtype.val ∘ a) V)
    (he : gammaGroundMeasuredRVClass U = gammaGroundMeasuredRVClass V) :
    ScopedCert R a (chartEq C D) := by
  obtain ⟨e⟩ := gammaGroundMeasuredRVClass_eq_iff_iso.mp he
  exact certified_iso R a hC hD HC HD e.hom

/-! ## Products and tagged disjoint unions -/

private abbrev WeightChart.product {α : Type} (C D : WeightChart α) : WeightChart α where
  m := C.m + D.m
  r := C.r + D.r
  dom := C.dom.relabel blockL ⊓ D.dom.relabel blockR
  graph := C.graph.relabel (Sum.map blockL (Fin.castAdd D.r)) ⊓
    D.graph.relabel (Sum.map blockR (Fin.natAdd C.r))
  denom := Fin.addCases C.denom D.denom
  denom_pos := Fin.addCases
    (fun j => by rw [Fin.addCases_left]; exact C.denom_pos j)
    (fun j => by rw [Fin.addCases_right]; exact D.denom_pos j)

private theorem WeightChart.product_qf {α : Type} {C D : WeightChart α}
    (hC : C.IsQF) (hD : D.IsQF) : (C.product D).IsQF :=
  ⟨(isQF_relabel hC.1 _).inf (isQF_relabel hD.1 _),
    (isQF_relabel hC.2 _).inf (isQF_relabel hD.2 _)⟩

private theorem WeightChart.product_dom {K α : Type} [LRV.Structure K]
    (C D : WeightChart α) (pt : K) (s : α → K) (x : Fin (C.m + D.m) → K) :
    Holds pt (C.product D).dom (Sum.elim s x) ↔
      Holds pt C.dom (Sum.elim s (leftBlock x)) ∧ Holds pt D.dom (Sum.elim s (rightBlock x)) := by
  simp only [WeightChart.product, holds_inf, holds_relabel]
  exact and_congr
    ((congrArg (Holds pt C.dom) (by funext i; cases i <;> rfl)).to_iff)
    ((congrArg (Holds pt D.dom) (by funext i; cases i <;> rfl)).to_iff)

private theorem WeightChart.product_witness {K A α : Type} [LRV.Structure K]
    [CommMonoidWithZero A] (C D : WeightChart α) (J : RVView K A) (pt : K)
    (s : α → K) (x : Fin (C.m + D.m) → A) (z : Fin (C.r + D.r) → A) :
    (C.product D).witness J pt s x z ↔
      C.witness J pt s (leftBlock x) (leftBlock z) ∧
        D.witness J pt s (rightBlock x) (rightBlock z) := by
  unfold WeightChart.witness
  let a := Sum.elim (Sum.elim s (J.enc ∘ x)) (J.enc ∘ z)
  have he₁ : a ∘ Sum.map blockL (Fin.castAdd D.r) =
      Sum.elim (Sum.elim s (J.enc ∘ leftBlock x)) (J.enc ∘ leftBlock z) := by
    funext i
    rcases i with (i | i) | i <;> rfl
  have he₂ : a ∘ Sum.map blockR (Fin.natAdd C.r) =
      Sum.elim (Sum.elim s (J.enc ∘ rightBlock x)) (J.enc ∘ rightBlock z) := by
    funext i
    rcases i with (i | i) | i <;> rfl
  change ((∀ i, z i ≠ 0) ∧ Holds pt ((C.product D).graph) a) ↔ _
  simp only [WeightChart.product, holds_inf, holds_relabel, he₁, he₂]
  exact ⟨fun ⟨h, hc, hd⟩ => ⟨⟨fun i => h _, hc⟩, ⟨fun i => h _, hd⟩⟩,
    fun ⟨⟨hc, hgc⟩, ⟨hd, hgd⟩⟩ => ⟨Fin.addCases hc hd, hgc, hgd⟩⟩

private theorem product_valid_at {K A α : Type} [LRV.Structure K] [CommMonoidWithZero A]
    (C D : WeightChart α) (J : RVView K A) (pt : K) (s : α → K)
    (x : Fin (C.m + D.m) → A)
    (hC : ∃! u, C.witness J pt s (leftBlock x) u)
    (hD : ∃! v, D.witness J pt s (rightBlock x) v) :
    ∃! w, (C.product D).witness J pt s x w := by
  obtain ⟨u, hu, huf⟩ := hC
  obtain ⟨v, hv, hvf⟩ := hD
  have hl {m n : ℕ} (a : Fin m → A) (b : Fin n → A) : leftBlock (Fin.append a b) = a :=
    funext (Fin.append_left a b)
  have hr {m n : ℕ} (a : Fin m → A) (b : Fin n → A) : rightBlock (Fin.append a b) = b :=
    funext (Fin.append_right a b)
  refine ⟨Fin.append u v, (C.product_witness D J pt s x _).mpr ?_, fun w hw => ?_⟩
  · rw [hl, hr]
    exact ⟨hu, hv⟩
  · obtain ⟨hwc, hwd⟩ := (C.product_witness D J pt s x w).mp hw
    rw [← huf _ hwc, ← hvf _ hwd, finAppend_blocks]

private theorem cast_add_left {a b c d : ℕ} (ha : a = b) (hc : c = d) (i : Fin a) :
    Fin.cast (congrArg₂ (· + ·) ha hc) (Fin.castAdd c i) = Fin.castAdd d (Fin.cast ha i) := by
  subst b
  subst d
  rfl

private theorem cast_add_right {a b c d : ℕ} (ha : a = b) (hc : c = d) (i : Fin c) :
    Fin.cast (congrArg₂ (· + ·) ha hc) (Fin.natAdd a i) = Fin.natAdd b (Fin.cast hc i) := by
  subst b
  subst d
  rfl

private theorem model_product {R : HenRealization} {α : Type} {C D : WeightChart α}
    {s : α → R.M} {k l : ℕ} {U : RVCode.Obj R k} {V : RVCode.Obj R l}
    (HC : ChartModel R C s U) (HD : ChartModel R D s V) :
    ChartModel R (C.product D) s (U.product V) := by
  let h := congrArg₂ (· + ·) HC.arity HD.arity
  -- Packing the product coordinates is the inverse of the provider's unpacking map.
  have hleft (w : (U.product V).underlying.domain) :
      leftBlock (fun i => w.val (Fin.cast h.symm i)) =
        fun i => (gammaGroundMeasuredRVProductLeft U V w).val (Fin.cast HC.arity.symm i) := by
    have hp := GammaGroundMap.apply_inverse
      (gammaGroundRVPack U.underlying.domain V.underlying.domain).toImage
      ((gammaGroundRVPack U.underlying.domain V.underlying.domain).toImage_bijective
        (gammaGroundRVPack_injective _ _)) w
    have he := congrArg Subtype.val hp
    funext i
    have hi := congrFun he (Fin.castAdd V.underlying.arity (Fin.cast HC.arity.symm i))
    simp only [leftBlock, cast_add_left HC.arity.symm HD.arity.symm]
    exact hi.symm.trans (Fin.append_left _ _ _)
  have hright (w : (U.product V).underlying.domain) :
      rightBlock (fun i => w.val (Fin.cast h.symm i)) =
        fun i => (gammaGroundMeasuredRVProductRight U V w).val (Fin.cast HD.arity.symm i) := by
    have hp := GammaGroundMap.apply_inverse
      (gammaGroundRVPack U.underlying.domain V.underlying.domain).toImage
      ((gammaGroundRVPack U.underlying.domain V.underlying.domain).toImage_bijective
        (gammaGroundRVPack_injective _ _)) w
    have he := congrArg Subtype.val hp
    funext i
    have hi := congrFun he (Fin.natAdd U.underlying.arity (Fin.cast HD.arity.symm i))
    simp only [rightBlock, cast_add_right HC.arity.symm HD.arity.symm]
    exact hi.symm.trans (Fin.append_right _ _ _)
  refine ⟨h, ?_, ?_, ?_⟩
  · intro x
    rw [C.product_dom D R.ϖ s (Subtype.val ∘ x)]
    change _ ↔ Holds R.ϖ C.dom (Sum.elim s (Subtype.val ∘ leftBlock x)) ∧
      Holds R.ϖ D.dom (Sum.elim s (Subtype.val ∘ rightBlock x))
    rw (config := { transparency := .default }) [← HC.dom, ← HD.dom]
    let u := fun i => leftBlock x (Fin.cast HC.arity i)
    let v := fun i => rightBlock x (Fin.cast HD.arity i)
    have he : (fun j => x (Fin.cast h j)) = Fin.append u v := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact congrArg x (cast_add_left HC.arity HD.arity j)
      · rw [Fin.append_right]
        exact congrArg x (cast_add_right HC.arity HD.arity j)
    rw (config := { transparency := .default }) [he]
    constructor
    · rintro ⟨t, ht⟩
      have e : t.val = (u, v) := SpecialTransformations.Section4.rvAppend_injective ht
      have hm : t.val.1 ∈ U.underlying.domain.carrier ∧ t.val.2 ∈ V.underlying.domain.carrier :=
        t.property
      rw [e] at hm
      exact hm
    · rintro ⟨hu, hv⟩
      exact ⟨⟨(u, v), hu, hv⟩, rfl⟩
  · intro w
    apply product_valid_at
    · rw [hleft]
      exact HC.witness _
    · rw [hright]
      exact HD.witness _
  · intro w t ht N hN
    obtain ⟨hc, hd⟩ := (C.product_witness D (modelView R) R.ϖ s _ t).mp ht
    rw [hleft] at hc
    rw [hright] at hd
    have hu := HC.weight _ _ hc N (fun i => by
      simpa only [WeightChart.product, Fin.addCases_left] using hN (Fin.castAdd D.r i))
    have hv := HD.weight _ _ hd N (fun j => by
      simpa only [WeightChart.product, Fin.addCases_right] using hN (Fin.natAdd C.r j))
    rw [U.product_combined V w, Values.gamma_val_mul, mul_pow, Fin.prod_univ_add]
    simpa only [WeightChart.product, Fin.addCases_left, Fin.addCases_right,
      leftBlock, rightBlock] using congrArg₂ (· * ·) hu hv

private theorem qpowQ_coe_add (L : PointedLocalField) (x y : ℚ) :
    qpowQ L.carrier (↑(x + y)) = qpowQ L.carrier (↑x) * qpowQ L.carrier (↑y) := by
  have hq : (Section2.q L.carrier : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
  change (Section2.q L.carrier : ℝ≥0∞) ^ (-((x + y : ℚ) : ℝ)) =
    (Section2.q L.carrier : ℝ≥0∞) ^ (-(x : ℝ)) *
      (Section2.q L.carrier : ℝ≥0∞) ^ (-(y : ℝ))
  rw [Rat.cast_add, neg_add, ENNReal.rpow_add _ _ hq (ENNReal.natCast_ne_top _)]

private theorem chartEval_product {α : Type} (C D : WeightChart α) (L : PointedLocalField)
    (s : α → L.K) (hC : chartValid C L s) (hD : chartValid D L s)
    (hCD : chartValid (C.product D) L s) :
    chartEval (C.product D) L s = chartEval C L s * chartEval D L s := by
  let J := localView L
  let e : (C.product D).points J L.pt s ≃ C.points J L.pt s × D.points J L.pt s :=
    { toFun := fun x =>
        let h := (C.product_dom D L.pt s (J.enc ∘ x.val)).mp x.property
        (⟨leftBlock x.val, h.1⟩, ⟨rightBlock x.val, h.2⟩)
      invFun := fun xy => ⟨Fin.append xy.1.val xy.2.val,
        (C.product_dom D L.pt s _).mpr (by
          rw [comp_finAppend]
          have hl : leftBlock (Fin.append (J.enc ∘ xy.1.val) (J.enc ∘ xy.2.val)) =
              J.enc ∘ xy.1.val := funext (Fin.append_left _ _)
          have hr : rightBlock (Fin.append (J.enc ∘ xy.1.val) (J.enc ∘ xy.2.val)) =
              J.enc ∘ xy.2.val := funext (Fin.append_right _ _)
          rw [hl, hr]
          exact ⟨xy.1.property, xy.2.property⟩)⟩
      left_inv := fun x => Subtype.ext (finAppend_blocks x.val)
      right_inv := fun xy => Prod.ext (Subtype.ext (funext (Fin.append_left _ _)))
        (Subtype.ext (funext (Fin.append_right _ _))) }
  unfold chartEval
  rw [← e.symm.tsum_eq (fun x => qpowQ L.carrier (chartWeightL (C.product D) L s x)),
    ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro x
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro y
  obtain ⟨u, hu, _⟩ := hC x
  obtain ⟨v, hv, _⟩ := hD y
  have hxy : (C.product D).witness J L.pt s (e.symm (x, y)).val (Fin.append u v) := by
    apply (C.product_witness D J L.pt s _ _).mpr
    exact ⟨(show leftBlock (Fin.append x.val y.val) = x.val from funext
      (Fin.append_left _ _)).symm ▸ (show leftBlock (Fin.append u v) = u from funext
      (Fin.append_left _ _)).symm ▸ hu,
      (show rightBlock (Fin.append x.val y.val) = y.val from funext
      (Fin.append_right _ _)).symm ▸ (show rightBlock (Fin.append u v) = v from funext
      (Fin.append_right _ _)).symm ▸ hv⟩
  rw [chartWeightL_eq _ _ _ hCD _ _ hxy, chartWeightL_eq _ _ _ hC _ _ hu,
    chartWeightL_eq _ _ _ hD _ _ hv, ← qpowQ_coe_add]
  congr 2
  simp only [localWeight, Fin.sum_univ_add, WeightChart.product, Fin.addCases_left,
    Fin.addCases_right, Fin.append_left, Fin.append_right]

private abbrev WeightChart.cut {α : Type} (C : WeightChart α)
    (φ : LRVpt.Formula (α ⊕ Fin C.m)) : WeightChart α :=
  { C with dom := C.dom ⊓ φ }

private theorem WeightChart.cut_qf {α : Type} {C : WeightChart α} (hC : C.IsQF)
    {φ : LRVpt.Formula (α ⊕ Fin C.m)} (hφ : φ.IsQF) : (C.cut φ).IsQF :=
  ⟨hC.1.inf hφ, hC.2⟩

private theorem chartEval_cut {α : Type} (C : WeightChart α) (L : PointedLocalField)
    (s : α → L.K) (φ : LRVpt.Formula (α ⊕ Fin C.m)) :
    chartEval C L s = chartEval (C.cut φ) L s + chartEval (C.cut (∼φ)) L s := by
  classical
  let J := localView L
  let P (x : C.points J L.pt s) := Holds L.pt φ (Sum.elim s (J.enc ∘ x.val))
  let e₁ : {x // P x} ≃ (C.cut φ).points J L.pt s :=
    { toFun := fun x => ⟨x.val.val, (holds_inf _ _ _ _).mpr ⟨x.val.property, x.property⟩⟩
      invFun := fun x => let z := (holds_inf _ _ _ _).mp x.property
        ⟨⟨x.val, z.1⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : {x // ¬P x} ≃ (C.cut (∼φ)).points J L.pt s :=
    { toFun := fun x => ⟨x.val.val,
        (holds_inf _ _ _ _).mpr ⟨x.val.property, Formula.realize_not.mpr x.property⟩⟩
      invFun := fun x => let z := (holds_inf _ _ _ _).mp x.property
        ⟨⟨x.val, z.1⟩, Formula.realize_not.mp z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := (Equiv.sumCongr e₁.symm e₂.symm).trans (Equiv.sumCompl P)
  unfold chartEval
  rw [← e.tsum_eq (fun x => qpowQ L.carrier (chartWeightL C L s x)),
    Summable.tsum_sum ENNReal.summable ENNReal.summable]
  rfl

private theorem model_cut {R : HenRealization} {α : Type} {C : WeightChart α}
    {s : α → R.M} {k : ℕ} {U : RVCode.Obj R k} (H : ChartModel R C s U)
    (X : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base
      (SpecialTransformations.Section4.rawRVSpace U.underlying.arity))
    (hX : X.carrier ⊆ U.underlying.domain.carrier)
    (φ : LRVpt.Formula (α ⊕ Fin C.m))
    (hφ : ∀ x : Fin C.m → CanonicalRV.RVSort R.M,
      Holds R.ϖ C.dom (Sum.elim s (Subtype.val ∘ x)) →
      ((fun i => x (Fin.cast H.arity i)) ∈ X.carrier ↔
        Holds R.ϖ φ (Sum.elim s (Subtype.val ∘ x)))) :
    ChartModel R (C.cut φ) s (U.restrict X hX) := by
  refine ⟨H.arity, ?_, fun w => H.witness ⟨w.val, hX w.property⟩,
    fun w t ht => H.weight ⟨w.val, hX w.property⟩ t ht⟩
  intro x
  refine ((holds_inf R.ϖ C.dom φ (Sum.elim s (Subtype.val ∘ x))).trans ?_).symm
  constructor
  · rintro ⟨hx, hf⟩
    exact (hφ x hx).mpr hf
  · intro hx
    have hd := (H.dom x).mp (hX hx)
    exact ⟨hd, (hφ x hd).mp hx⟩

private theorem certified_valid (R : HenRealization) {α : Type} (a : α → R.base)
    {C : WeightChart α} (hC : C.IsQF) {k : ℕ} {U : RVCode.Obj R k}
    (HC : ChartModel R C (Subtype.val ∘ a) U) :
    ScopedCert R a (chartValid C) := by
  refine ⟨C.functional, R.holds_base_of_downward (WeightChart.functional_down hC) a ?_,
    fun L s hs => (C.holds_functional (localView L) L.pt s).mp hs⟩
  apply (C.holds_functional (modelView R) R.ϖ (Subtype.val ∘ a)).mpr
  intro x
  exact HC.witness (HC.points x)

private theorem certified_sum (R : HenRealization) {α : Type} (a : α → R.base)
    {C D W : WeightChart α} (hC : C.IsQF) (hD : D.IsQF) (hW : W.IsQF)
    {k : ℕ} {U V : RVCode.Obj R k}
    (HC : ChartModel R C (Subtype.val ∘ a) U) (HD : ChartModel R D (Subtype.val ∘ a) V)
    (HW : ChartModel R W (Subtype.val ∘ a) (U.coprod V)) :
    ScopedCert R a (fun L s => chartValid W L s ∧ chartValid D L s ∧
      chartEval W L s = chartEval C L s + chartEval D L s) := by
  -- Extract the left tag image once. Its complement in the coproduct is the right image.
  let S := U.coprod V
  let X := (gammaGroundRVLeftTag U.underlying.domain V.underlying.arity).image
  let Z := S.underlying.domain.sdiff X
  have hX : X.carrier ⊆ S.underlying.domain.carrier := fun _ h => Or.inl h
  let hZ : Z.carrier ⊆ S.underlying.domain.carrier := fun _ h => h.1
  let Y := (gammaGroundRVRightTag V.underlying.domain U.underlying.arity).image
  have hZY : Z.carrier = Y.carrier := by
    ext t
    constructor
    · rintro ⟨ht, hn⟩
      exact ht.resolve_left hn
    · intro ht
      exact ⟨Or.inr ht, fun hx => Set.disjoint_left.mp
        (gammaGroundRVTaggedImages_disjoint U.underlying.domain V.underlying.domain) hx ht⟩
  let f : GammaGroundMeasuredRVHom U (S.restrict X hX) :=
    { bijection := ⟨(gammaGroundRVLeftTag U.underlying.domain V.underlying.arity).toImage,
        (gammaGroundRVLeftTag U.underlying.domain V.underlying.arity).toImage_bijective
          (gammaGroundRVLeftTag_injective _ _)⟩
      preserves u := (gammaGroundMeasuredRVCoprod_combined_left U V u).symm }
  let g₀ := (gammaGroundRVRightTag V.underlying.domain U.underlying.arity).toImage
  let g₁ : GammaGroundMap V.underlying.domain Z :=
    g₀.corestrict (fun v => hZY.ge (g₀ v).property)
  have hg : Function.Bijective g₁ :=
    ⟨fun v w e => ((gammaGroundRVRightTag V.underlying.domain U.underlying.arity
      ).toImage_bijective (gammaGroundRVRightTag_injective _ _)).injective
        (Subtype.ext (congrArg (fun t : Z => t.val) e)),
      fun z => by
        obtain ⟨v, hv⟩ := hZY.le z.property
        exact ⟨v, Subtype.ext hv⟩⟩
  let g : GammaGroundMeasuredRVHom V (S.restrict Z hZ) :=
    ⟨⟨g₁, hg⟩, fun v => (gammaGroundMeasuredRVCoprod_combined_right U V v).symm⟩
  obtain ⟨p, q, b, φ₀, hb, hq, hφ₀⟩ := exists_code_of_rv R X
  let σ := Sum.elim a b
  let β := α ⊕ (Fin p ⊕ Fin q)
  let W' := W.relabel (β := β) Sum.inl
  let C' := C.relabel (β := β) Sum.inl
  let D' := D.relabel (β := β) Sum.inl
  let φ := φ₀.relabel (Sum.map (Sum.inr : _ → β) (Fin.cast HW.arity))
  have H₀ : ChartModel R W' (Subtype.val ∘ σ) S :=
    ChartModel.relabel Sum.inl (Subtype.val ∘ σ) HW
  have hqφ : φ.IsQF := isQF_relabel hq _
  have hmem (x : Fin W.m → CanonicalRV.RVSort R.M) :
      (fun i => x (Fin.cast HW.arity i)) ∈ X.carrier ↔
        Holds R.ϖ φ (Sum.elim (Subtype.val ∘ σ) (Subtype.val ∘ x)) := by
    refine (hφ₀ _).trans ((holds_relabel R.ϖ φ₀ _ _).trans ?_).symm
    exact (congrArg (Holds R.ϖ φ₀) (by funext j; cases j <;> rfl)).to_iff
  have HX : ChartModel R (W'.cut φ) (Subtype.val ∘ σ) (S.restrict X hX) :=
    model_cut H₀ X hX φ (fun x _ => hmem x)
  have HZ : ChartModel R (W'.cut (∼φ)) (Subtype.val ∘ σ) (S.restrict Z hZ) :=
    model_cut H₀ Z hZ (∼φ) fun x hx => by
      have hd := (H₀.dom x).mpr hx
      exact (and_iff_right hd).trans ((not_congr (hmem x)).trans Formula.realize_not.symm)
  have hl : ScopedCert R σ (chartEq C' (W'.cut φ)) :=
    certified_iso R σ (C.relabel_qf hC _) (WeightChart.cut_qf (W.relabel_qf hW _) hqφ)
      (ChartModel.relabel Sum.inl (Subtype.val ∘ σ) HC) HX f
  have hr : ScopedCert R σ (chartEq D' (W'.cut (∼φ))) :=
    certified_iso R σ (D.relabel_qf hD _) (WeightChart.cut_qf (W.relabel_qf hW _) hqφ.not)
      (ChartModel.relabel Sum.inl (Subtype.val ∘ σ) HD) HZ g
  have hw := certified_valid R σ (W.relabel_qf hW Sum.inl) H₀
  apply (((hw.and hl).and hr).ex hb).mono
  rintro L t ⟨u, ⟨hv, h₁, _, he₁⟩, h₂, _, he₂⟩
  let z := Sum.elim t u
  refine ⟨(W.valid_relabel Sum.inl L z).mp hv, (D.valid_relabel Sum.inl L z).mp h₂, ?_⟩
  calc
    chartEval W L t = chartEval W' L z := (W.eval_relabel Sum.inl L z hv).symm
    _ = chartEval (W'.cut φ) L z + chartEval (W'.cut (∼φ)) L z := chartEval_cut W' L z φ
    _ = chartEval C' L z + chartEval D' L z := congrArg₂ (· + ·) he₁.symm he₂.symm
    _ = _ := congrArg₂ (· + ·) (C.eval_relabel Sum.inl L z h₁) (D.eval_relabel Sum.inl L z h₂)

/-! ## Generators of the special congruence -/

private theorem generator_graph {p q : ℕ} (R : HenRealization)
    (s : Fin p ⊕ Fin q → R.M) (x : Fin 1 → CanonicalRV.RVSort R.M) (t : Fin 1 → R.M) :
    Holds R.ϖ (RVCode.one : RVCode p q 1).graph
      (Sum.elim (Sum.elim s (Subtype.val ∘ x)) t) ↔ t = Subtype.val ∘ x := by
  change Formula.Realize (M := Pointed R.M R.ϖ)
    (Term.equal (Term.var (Sum.inr (0 : Fin 1)))
      (Term.var (Sum.inl (Sum.inr (0 : Fin 1)))))
      (Section2.Pointed.mk R.ϖ ∘ Sum.elim (Sum.elim s (Subtype.val ∘ x)) t) ↔ _
  rw [Formula.realize_equal]
  exact ⟨fun h => funext fun i => (Fin.fin_one_eq_zero i) ▸ h, fun h => congrFun h 0⟩

private theorem one_realizes {p q : ℕ} (R : HenRealization) (s : Fin p ⊕ Fin q → R.M) :
    (RVCode.one : RVCode p q 1).Realizes R s
      (gammaGroundMeasuredRVOne R.hc R.S.toGammaGroundContext.base) := by
  refine ⟨rfl, ?_, ?_, fun _ => ⟨Fin.elim0,
    fun j => Fin.elim0 (show Fin 0 from j), (Fin.prod_univ_zero _).symm⟩⟩
  · intro x
    change (Fin 1 → CanonicalRV.RVSort R.M) at x
    let B := R.S.toGammaGroundContext.base.real
    change x ∈ (rvOneDomain B).carrier ↔ _
    have he : Holds R.ϖ (RVCode.one : RVCode p q 1).dom (Sum.elim s (Subtype.val ∘ x)) ↔
        (x 0).val = iRVOne := by
      refine Formula.realize_equal.trans ?_
      exact (congrArg ((x 0).val = ·) (realize_rvOne R.ϖ _)).to_iff
    refine Iff.trans ?_ he.symm
    constructor
    · rintro ⟨y, hy⟩
      exact (congrArg (fun t : Fin 1 → CanonicalRV.RVSort R.M => (t 0).val) hy).symm
    · intro hx
      refine ⟨⟨Fin.elim0, Set.mem_univ _⟩, funext fun i => ?_⟩
      rw [Fin.fin_one_eq_zero i]
      exact Subtype.ext hx.symm
  · intro w t _
    exact generator_graph R s w.val t

private theorem posR_realizes {p q : ℕ} (R : HenRealization) (s : Fin p ⊕ Fin q → R.M) :
    (RVCode.posR : RVCode p q 1).Realizes R s
      (gammaGroundMeasuredRVPositive R.hc R.S.toGammaGroundContext.base) := by
  refine ⟨rfl, ?_, ?_, fun _ => ⟨Fin.elim0,
    fun j => Fin.elim0 (show Fin 0 from j), (Fin.prod_univ_zero _).symm⟩⟩
  · intro x
    change (Fin 1 → CanonicalRV.RVSort R.M) at x
    let a := Sum.elim s (Subtype.val ∘ x)
    change ((x 0).val ≠ iRVZero ∧ GammaParameters.EndpointLogic.codeLt iRVOne (x 0).val) ↔
      Holds R.ϖ (RVCode.posR : RVCode p q 1).dom a
    have hz : Holds R.ϖ ((Term.var (Sum.inr (0 : Fin 1))).equal PtTerm.rvZero) a ↔
        (x 0).val = iRVZero :=
      Formula.realize_equal.trans ((congrArg ((x 0).val = ·) (realize_rvZero R.ϖ a)).to_iff)
    have hle₁ : Holds R.ϖ (PtTerm.le PtTerm.rvOne (Term.var (Sum.inr 0))) a ↔
        iLe iRVOne (x 0).val :=
      (holds_le _ _ _ _).trans (by
        exact (congrArg (fun z => iLe z (x 0).val) (realize_rvOne R.ϖ a)).to_iff)
    have hle₂ : Holds R.ϖ (PtTerm.le (Term.var (Sum.inr 0)) PtTerm.rvOne) a ↔
        iLe (x 0).val iRVOne :=
      (holds_le _ _ _ _).trans (by
        exact (congrArg (iLe (x 0).val) (realize_rvOne R.ϖ a)).to_iff)
    change _ ↔ Holds R.ϖ
      (∼((Term.var (Sum.inr 0)).equal PtTerm.rvZero) ⊓
        (PtTerm.le PtTerm.rvOne (Term.var (Sum.inr 0)) ⊓
          ∼(PtTerm.le (Term.var (Sum.inr 0)) PtTerm.rvOne))) a
    have hle (u v : R.M) : GammaParameters.EndpointLogic.codeLe u v ↔ iLe u v :=
      (congrArg (fun I : LRV.Structure R.M => @iLe R.M I u v)
        (SpecialTransformations.Section8.normalize_eq_of_isCanonical R.hc)).to_iff
    simp only [holds_inf, holds_not, hz, hle₁, hle₂, GammaParameters.EndpointLogic.codeLt, hle]
  · intro w t _
    exact generator_graph R s w.val t

private theorem one_qf {p q : ℕ} : (RVCode.one : RVCode p q 1).IsQF :=
  ⟨(BoundedFormula.IsAtomic.equal _ _).isQF, (BoundedFormula.IsAtomic.equal _ _).isQF,
    fun j => Fin.elim0 (show Fin 0 from j)⟩

private theorem posR_qf {p q : ℕ} : (RVCode.posR : RVCode p q 1).IsQF :=
  ⟨(BoundedFormula.IsAtomic.equal _ _).isQF.not.inf
    ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF.not),
    (BoundedFormula.IsAtomic.equal _ _).isQF, fun j => Fin.elim0 (show Fin 0 from j)⟩

private abbrev generator (R : HenRealization) (positive : Bool) : RVCode.Obj R 1 :=
  if positive then gammaGroundMeasuredRVPositive R.hc R.S.toGammaGroundContext.base
  else gammaGroundMeasuredRVOne R.hc R.S.toGammaGroundContext.base

private abbrev generatorCode (positive : Bool) : RVCode 0 0 1 :=
  if positive then RVCode.posR else RVCode.one

private def emptyParams {α : Type} : Fin 0 ⊕ Fin 0 → α :=
  Sum.elim Fin.elim0 Fin.elim0

private abbrev generatorChart (α : Type) (positive : Bool) : WeightChart α :=
  (chartOf (generatorCode positive)).relabel emptyParams

private theorem generator_qf (α : Type) (b : Bool) : (generatorChart α b).IsQF := by
  apply WeightChart.relabel_qf
  apply chartOf_qf
  cases b
  · exact one_qf
  · exact posR_qf

private theorem generator_model (R : HenRealization) {α : Type} (s : α → R.M) (b : Bool) :
    ChartModel R (generatorChart α b) s (generator R b) := by
  apply ChartModel.relabel
  apply code_model
  cases b
  · exact one_realizes R _
  · exact posR_realizes R _

private theorem generator_eval {α : Type} (L : PointedLocalField) (s : α → L.K) (b : Bool)
    (h : chartValid (generatorChart α b) L s) : chartEval (generatorChart α b) L s = 1 := by
  rw [(chartOf (generatorCode b)).eval_relabel emptyParams L s h]
  let x : Fin 0 → L.carrier := Fin.elim0
  let y : Fin 0 → L.RV := Fin.elim0
  have he : s ∘ emptyParams = L.assign x y := Subsingleton.elim _ _
  rw [he, chartOf_eval _ L x y (he ▸ ((chartOf (generatorCode b)).valid_relabel
    emptyParams L s).mp h)]
  cases b
  · exact evL_one L x y
  · exact evL_posR L x y

/-! ## Composition along special-congruence moves -/

private theorem certified_move_side (R : HenRealization) {α : Type} (a : α → R.base)
    {C D W : WeightChart α} (hC : C.IsQF) (hD : D.IsQF) (hW : W.IsQF)
    {k : ℕ} {U : RVCode.Obj R (k + 1)} {V : RVCode.Obj R k} {Z : RVCode.Obj R (k + 1)}
    (HC : ChartModel R C (Subtype.val ∘ a) U) (HD : ChartModel R D (Subtype.val ∘ a) V)
    (HW : ChartModel R W (Subtype.val ∘ a) Z) (b : Bool)
    (he : gammaGroundMeasuredRVClass Z = gammaGroundMeasuredRVClass U +
      gammaGroundMeasuredRVClassMul (gammaGroundMeasuredRVClass V)
        (gammaGroundMeasuredRVClass (generator R b))) :
    ScopedCert R a (fun L s => chartValid W L s ∧
      chartEval W L s = chartEval C L s + chartEval D L s) := by
  let P := generatorChart α b
  let Q := U.coprod (V.product (generator R b))
  have hQ : gammaGroundMeasuredRVClass Z = gammaGroundMeasuredRVClass Q := by
    rw [gammaGroundMeasuredRVClass_coprod, gammaGroundMeasuredRVClassMul_class] at *
    exact he
  obtain ⟨p, q, s, A, hs, hA, HA⟩ := exists_rvCode_realizing R Q
  let β := α ⊕ (Fin p ⊕ Fin q)
  let z := Sum.elim a s
  let A' := (chartOf A).relabel (β := β) Sum.inr
  let C' := C.relabel (β := β) Sum.inl
  let D' := D.relabel (β := β) Sum.inl
  let W' := W.relabel (β := β) Sum.inl
  let P' := P.relabel (β := β) Sum.inl
  have HA' : ChartModel R A' (Subtype.val ∘ z) Q :=
    ChartModel.relabel Sum.inr (Subtype.val ∘ z) (code_model HA)
  have HC' : ChartModel R C' (Subtype.val ∘ z) U :=
    ChartModel.relabel Sum.inl (Subtype.val ∘ z) HC
  have HD' : ChartModel R D' (Subtype.val ∘ z) V :=
    ChartModel.relabel Sum.inl (Subtype.val ∘ z) HD
  have HP' : ChartModel R P' (Subtype.val ∘ z) (generator R b) :=
    ChartModel.relabel Sum.inl (Subtype.val ∘ z) (generator_model R _ b)
  have hA' : A'.IsQF := WeightChart.relabel_qf (chartOf_qf hA) _
  have hC' : C'.IsQF := WeightChart.relabel_qf hC _
  have hD' : D'.IsQF := WeightChart.relabel_qf hD _
  have hP' : P'.IsQF := WeightChart.relabel_qf (generator_qf α b) _
  have h₁ : ScopedCert R z (chartEq W' A') :=
    certified_class R z (WeightChart.relabel_qf hW _) hA'
      (ChartModel.relabel Sum.inl (Subtype.val ∘ z) HW) HA' hQ
  have h₂ := certified_sum R z hC' (WeightChart.product_qf hD' hP') hA'
    HC' (model_product HD' HP') HA'
  have h₃ := (certified_valid R z hC' HC').and
    ((certified_valid R z hD' HD').and (certified_valid R z hP' HP'))
  apply (((h₁.and h₂).and h₃).ex hs).mono
  rintro L t ⟨u, ⟨⟨hw, _, hew⟩, _, hp, hsum⟩, hc, hd, hg⟩
  let a' := Sum.elim t u
  have hg1 : chartEval P' L a' = 1 :=
    (P.eval_relabel Sum.inl L a' hg).trans (generator_eval L t b ((P.valid_relabel
      Sum.inl L a').mp hg))
  refine ⟨(W.valid_relabel Sum.inl L a').mp hw, ?_⟩
  calc
    chartEval W L t = chartEval W' L a' := (W.eval_relabel Sum.inl L a' hw).symm
    _ = chartEval A' L a' := hew
    _ = chartEval C' L a' + chartEval (D'.product P') L a' := hsum
    _ = chartEval C' L a' + chartEval D' L a' := by
      rw [chartEval_product D' P' L a' hd hg hp, hg1, mul_one]
    _ = _ := congrArg₂ (· + ·) (C.eval_relabel Sum.inl L a' hc) (D.eval_relabel Sum.inl L a' hd)

private theorem certified_move (R : HenRealization) {α : Type} (a : α → R.base)
    {C D : WeightChart α} (hC : C.IsQF) (hD : D.IsQF) {k : ℕ} {U V : RVCode.Obj R k}
    (HC : ChartModel R C (Subtype.val ∘ a) U) (HD : ChartModel R D (Subtype.val ∘ a) V)
    (h : IspMove R.S R.hc k (gammaGroundMeasuredRVClass U) (gammaGroundMeasuredRVClass V)) :
    ScopedCert R a (chartEq C D) := by
  cases k with
  | zero => exact h.elim
  | succ k =>
    obtain ⟨c, d, hc, hd⟩ := h
    obtain ⟨A, hA⟩ := gammaGroundMeasuredRVClass_surjective c
    obtain ⟨B, hB⟩ := gammaGroundMeasuredRVClass_surjective d
    rw [← hA, ← hB] at hc hd
    obtain ⟨p, q, s, X, hs, hX, HX⟩ := exists_rvCode_realizing R A
    obtain ⟨p', q', t, Y, ht, hY, HY⟩ := exists_rvCode_realizing R B
    let β := α ⊕ (Fin p ⊕ Fin q)
    let γ := β ⊕ (Fin p' ⊕ Fin q')
    let z := Sum.elim (Sum.elim a s) t
    let i : α → γ := Sum.inl ∘ Sum.inl
    let j : Fin p ⊕ Fin q → γ := Sum.inl ∘ Sum.inr
    let C' := C.relabel i
    let D' := D.relabel i
    let X' := (chartOf X).relabel j
    let Y' := (chartOf Y).relabel (β := γ) Sum.inr
    have H₁ : ChartModel R X' (Subtype.val ∘ z) A :=
      ChartModel.relabel j (Subtype.val ∘ z) (code_model HX)
    have H₂ : ChartModel R Y' (Subtype.val ∘ z) B :=
      ChartModel.relabel Sum.inr (Subtype.val ∘ z) (code_model HY)
    have hl := certified_move_side R z (WeightChart.relabel_qf (chartOf_qf hX) j)
      (WeightChart.relabel_qf (chartOf_qf hY) (β := γ) Sum.inr)
      (WeightChart.relabel_qf hC i) H₁ H₂
      (ChartModel.relabel i (Subtype.val ∘ z) HC) false hc
    have hr := certified_move_side R z (WeightChart.relabel_qf (chartOf_qf hX) j)
      (WeightChart.relabel_qf (chartOf_qf hY) (β := γ) Sum.inr)
      (WeightChart.relabel_qf hD i) H₁ H₂
      (ChartModel.relabel i (Subtype.val ∘ z) HD) true hd
    apply (((hl.and hr).ex ht).ex hs).mono
    rintro L r ⟨u, v, ⟨hcl, hl'⟩, ⟨hdr, hr'⟩⟩
    let a' := Sum.elim (Sum.elim r u) v
    exact ⟨(C.valid_relabel i L a').mp hcl, (D.valid_relabel i L a').mp hdr,
      (C.eval_relabel i L a' hcl).symm.trans ((hl'.trans hr'.symm).trans
        (D.eval_relabel i L a' hdr))⟩

private theorem certified_moves (R : HenRealization) {k : ℕ}
    {x y : GammaGroundMeasuredRVKPlus R.hc R.S.toGammaGroundContext.base k}
    (h : Relation.EqvGen (IspMove R.S R.hc k) x y) :
    ∀ {α : Type} (a : α → R.base) {C D : WeightChart α}, C.IsQF → D.IsQF →
      ∀ {U V : RVCode.Obj R k}, ChartModel R C (Subtype.val ∘ a) U →
        ChartModel R D (Subtype.val ∘ a) V →
        gammaGroundMeasuredRVClass U = x → gammaGroundMeasuredRVClass V = y →
        ScopedCert R a (chartEq C D) := by
  induction h with
  | rel x y h =>
    intro α a C D hC hD U V HC HD hx hy
    exact certified_move R a hC hD HC HD (hx ▸ hy ▸ h)
  | refl x =>
    intro α a C D hC hD U V HC HD hx hy
    exact certified_class R a hC hD HC HD (hx.trans hy.symm)
  | symm x y _ ih =>
    intro α a C D hC hD U V HC HD hx hy
    exact (ih a hD hC HD HC hy hx).mono fun _ _ ⟨hD', hC', he⟩ => ⟨hC', hD', he.symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    intro α a C D hC hD U V HC HD hx hz
    obtain ⟨W, hW⟩ := gammaGroundMeasuredRVClass_surjective y
    obtain ⟨p, q, s, A, hs, hA, HA⟩ := exists_rvCode_realizing R W
    let β := α ⊕ (Fin p ⊕ Fin q)
    let b := Sum.elim a s
    let C' := C.relabel (β := β) Sum.inl
    let D' := D.relabel (β := β) Sum.inl
    let A' := (chartOf A).relabel (β := β) Sum.inr
    have HC' : ChartModel R C' (Subtype.val ∘ b) U :=
      ChartModel.relabel Sum.inl (Subtype.val ∘ b) HC
    have HD' : ChartModel R D' (Subtype.val ∘ b) V :=
      ChartModel.relabel Sum.inl (Subtype.val ∘ b) HD
    have HA' : ChartModel R A' (Subtype.val ∘ b) W :=
      ChartModel.relabel Sum.inr (Subtype.val ∘ b) (code_model HA)
    have hC' : C'.IsQF := WeightChart.relabel_qf hC _
    have hD' : D'.IsQF := WeightChart.relabel_qf hD _
    have hA' : A'.IsQF := WeightChart.relabel_qf (chartOf_qf hA) _
    apply (((ih₁ b hC' hA' HC' HA' hx hW).and (ih₂ b hA' hD' HA' HD' hW hz)).ex hs).mono
    rintro L r ⟨t, ⟨hc, _, he₁⟩, ⟨_, hd, he₂⟩⟩
    let a' := Sum.elim r t
    exact ⟨(C.valid_relabel Sum.inl L a').mp hc, (D.valid_relabel Sum.inl L a').mp hd,
      (C.eval_relabel Sum.inl L a' hc).symm.trans (he₁.trans
        (he₂.trans (D.eval_relabel Sum.inl L a' hd)))⟩

/-! ## Specialization and the diagonal -/

private def leftIndex {p q p' q' : ℕ} : Fin p ⊕ Fin q → Fin (p + p') ⊕ Fin (q + q') :=
  Sum.map (Fin.castAdd p') (Fin.castAdd q')

private def rightIndex {p q p' q' : ℕ} : Fin p' ⊕ Fin q' → Fin (p + p') ⊕ Fin (q + q') :=
  Sum.map (Fin.natAdd p) (Fin.natAdd q)

private def splitIndex {p q p' q' : ℕ} :
    Fin (p + p') ⊕ Fin (q + q') → (Fin p ⊕ Fin q) ⊕ (Fin p' ⊕ Fin q') :=
  Sum.elim (Fin.addCases (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
    (Fin.addCases (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr))

private theorem append_split {K : Type} {p q p' q' : ℕ}
    (s : Fin p ⊕ Fin q → K) (t : Fin p' ⊕ Fin q' → K) :
    Sum.elim s t ∘ splitIndex = appendAssign s t := by
  funext i
  rcases i with i | i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [splitIndex, appendAssign, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
      Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]

private theorem assign_left (L : PointedLocalField) {p q p' q' : ℕ}
    (b : Fin (p + p') → L.carrier) (c : Fin (q + q') → L.RV) :
    L.assign b c ∘ leftIndex = L.assign (leftBlock b) (leftBlock c) := by
  funext i
  cases i <;> rfl

private theorem assign_right (L : PointedLocalField) {p q p' q' : ℕ}
    (b : Fin (p + p') → L.carrier) (c : Fin (q + q') → L.RV) :
    L.assign b c ∘ rightIndex = L.assign (rightBlock b) (rightBlock c) := by
  funext i
  cases i <;> rfl

-- The two sort hypotheses are retained in the statement. The proof binds only auxiliary tuples.
set_option linter.unusedVariables false in
/-- **Proof of Theorem 4.11**: over a henselian realization `R`, let the quantifier-free codes `U`
at `s` and `V` at `s'` (tuples of `𝕄`) define objects `U'`, `V'` of `μRV[k]_𝕄` with
`[U'] ≡ [V']` modulo `μI_sp`. Then the property `ev_L(U_{b}) = ev_L(V_{b'})` of `(L, (b, b'))` is
certified at `(𝕄, (s, s'))`. -/
theorem ev_isp_certifiedAt (R : HenRealization) {p q p' q' k : ℕ} (U : RVCode p q k)
    (V : RVCode p' q' k) (hU : U.IsQF) (hV : V.IsQF) (s : Fin p ⊕ Fin q → R.base)
    (s' : Fin p' ⊕ Fin q' → R.base) (hs : IsSorted s) (hs' : IsSorted s')
    (U' V' : RVCode.Obj R k) (hU' : U.Realizes R (Subtype.val ∘ s) U')
    (hV' : V.Realizes R (Subtype.val ∘ s') V')
    (hcong : gammaGroundMeasuredRVFixedSpecialCongruence R.S.toGammaGroundContext R.hc k
      (gammaGroundMeasuredRVClass U') (gammaGroundMeasuredRVClass V')) :
    CertifiedAt (fun L b c => U.evL L (leftBlock b) (leftBlock c) =
        V.evL L (rightBlock b) (rightBlock c)) R.basePt (appendAssign s s') := by
  let a := appendAssign s s'
  have hl : a ∘ leftIndex = s := by
    funext i
    cases i <;>
      simp only [a, appendAssign, leftIndex, Sum.map_inl, Sum.map_inr,
        Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Fin.append_left]
  have hr : a ∘ rightIndex = s' := by
    funext i
    cases i <;>
      simp only [a, appendAssign, rightIndex, Sum.map_inl, Sum.map_inr,
        Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Fin.append_right]
  let C := (chartOf U).relabel (β := Fin (p + p') ⊕ Fin (q + q')) leftIndex
  let D := (chartOf V).relabel (β := Fin (p + p') ⊕ Fin (q + q')) rightIndex
  have HC : ChartModel R C (Subtype.val ∘ a) U' :=
    ChartModel.relabel leftIndex (Subtype.val ∘ a)
      (show ChartModel R (chartOf U) (Subtype.val ∘ a ∘ leftIndex) U' from hl ▸ code_model hU')
  have HD : ChartModel R D (Subtype.val ∘ a) V' :=
    ChartModel.relabel rightIndex (Subtype.val ∘ a)
      (show ChartModel R (chartOf V) (Subtype.val ∘ a ∘ rightIndex) V' from hr ▸ code_model hV')
  have move := (fixedSpecialCongruence_iff_ispMoves R.S R.hc _ _).mp hcong
  obtain ⟨φ, hφ, ht⟩ := certified_moves R move a
    (show C.IsQF from WeightChart.relabel_qf (chartOf_qf hU) _)
    (show D.IsQF from WeightChart.relabel_qf (chartOf_qf hV) _) HC HD rfl rfl
  refine ⟨φ, ?_, hφ⟩
  intro L b c hb
  obtain ⟨hc, hd, he⟩ := ht L (L.assign b c) hb
  rw [(chartOf U).eval_relabel leftIndex L _ hc, (chartOf V).eval_relabel rightIndex L _ hd,
    assign_left, assign_right] at he
  have hUL := ((chartOf U).valid_relabel leftIndex L (L.assign b c)).mp hc
  have hVL := ((chartOf V).valid_relabel rightIndex L (L.assign b c)).mp hd
  rw [assign_left] at hUL
  rw [assign_right] at hVL
  rwa [chartOf_eval U L _ _ hUL, chartOf_eval V L _ _ hVL] at he

/-- **Theorem 4.11.** Let `𝐔`, `𝐕` be definable families of objects of `μRV[k]` over a definable
set `B`, given by quantifier-free codes. Suppose that, for every `𝕄 ⊨ HEN₀` and every `b ∈ B(𝕄)`,
the classes `[𝐔_b]` and `[𝐕_b]` are congruent modulo `μI_sp` in `K₊ μRV[k]_𝕄`. Then there is an `N`
such that `ev_L(𝐔_b) = ev_L(𝐕_b)` for all `L ∈ 𝔏` with `p_L > N` and all `b ∈ B(L)`. -/
theorem ev_isp {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF) (U V : RVCode p q k) (hU : U.IsQF)
    (hV : V.IsQF)
    (h : ∀ (R : HenRealization) (s : Fin p ⊕ Fin q → R.M), IsSorted s → (∀ a, s a ∈ R.S.base) →
      Holds R.ϖ B s →
      ∃ U' V' : RVCode.Obj R k, U.Realizes R s U' ∧ V.Realizes R s V' ∧
        gammaGroundMeasuredRVFixedSpecialCongruence R.S.toGammaGroundContext R.hc k
          (gammaGroundMeasuredRVClass U') (gammaGroundMeasuredRVClass V')) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c → U.evL L b c = V.evL L b c := by
  apply certified_eventually_of_realizations (fun L b c => U.evL L b c = V.evL L b c) B
  intro R s hs hBs
  have hrel (r : LRV.Relations 1) (z : R.base) :
      Structure.RelMap r ![z.val] ↔ Structure.RelMap r ![z] := by
    have he : R.S.base.subtype ∘ ![z] = ![z.val] :=
      funext fun i => Fin.eq_zero i ▸ rfl
    rw [← he]
    exact R.S.base.subtype.map_rel r ![z]
  have hsM : IsSorted (Subtype.val ∘ s) :=
    ⟨fun i => (hrel Rel.memVF _).mpr (hs.1 i), fun j => (hrel Rel.memRV _).mpr (hs.2 j)⟩
  have hBsM := (holds_substructure_iff_of_isQF R.S.base R.mem hB s).mp hBs
  obtain ⟨U', V', hU', hV', he⟩ := h R (Subtype.val ∘ s) hsM (fun i => (s i).property) hBsM
  obtain ⟨Θ, hΘ, ht⟩ := ev_isp_certifiedAt R U V hU hV s s hs hs U' V' hU' hV' he
  let g : Fin (p + p) ⊕ Fin (q + q) → Fin p ⊕ Fin q := Sum.elim id id ∘ splitIndex
  refine ⟨Θ.relabel g, ?_, (holds_relabel _ _ _ _).mpr ?_⟩
  · intro L b c hb
    have ha : L.assign b c ∘ g = L.assign (Fin.append b b) (Fin.append c c) := by
      funext i
      rcases i with i | i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [g, splitIndex, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
          Fin.addCases_left, Fin.addCases_right, PointedLocalField.assign, mixedAssign,
          Fin.append_left, Fin.append_right, id_eq]
    have hdiag := (holds_relabel L.pt Θ g (L.assign b c)).mp hb
    rw [ha] at hdiag
    have hl {A : Type} {n : ℕ} (x : Fin n → A) : leftBlock (Fin.append x x) = x :=
      funext (Fin.append_left x x)
    have hr {A : Type} {n : ℕ} (x : Fin n → A) : rightBlock (Fin.append x x) = x :=
      funext (Fin.append_right x x)
    simpa only [hl, hr] using hΘ L (Fin.append b b) (Fin.append c c) hdiag
  · have ha : s ∘ g = appendAssign s s := by
      rw [← append_split]
      have he : s ∘ Sum.elim id id = Sum.elim s s := by
        funext i
        cases i <;> rfl
      exact congrArg (fun f => f ∘ splitIndex) he
    exact ha ▸ ht

end SpecializingHK.PaperI.Section4
