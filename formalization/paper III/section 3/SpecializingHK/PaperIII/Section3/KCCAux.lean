import SpecializingHK.PaperIII.Section3.Fn
import SpecializingHK.PaperIII.Section3.Spec32

/-!
# Auxiliary lemmas for Paper III, Proposition 3.5 (`KCC.lean`)

Model-theoretic, code-level and bridge helpers for `KCC.lean`:
* representative-independence and basic arithmetic of `repLocal`;
* specializations of `0`, `1`, `-1`, transvections and `Setting.Fun.unary`;
* Archimedean bound on `VF(𝕊_ϖ)` in powers of `ϖ` via completeness of `ACVFpt` and the Puiseux model;
* `bridge_rep`, `support_radius_spec` and `vanishOff_spec`;
* `repLocal` for `pullRep`, `prodRep`, scalar multiplication (`repLocal_smul`), `mmRep` and `ooRep`;
* invariance transfer (`firstInv_mm_spec`, `firstInv_oo_spec`);
* integrability of `a ↦ repLocal R L (Fin.append ![d] a)` via Tonelli and `bridge_fixed`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal Matrix
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecialTransformations.Section4 (mixedProductDomain mem_mixedProductDomain vfValues)
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5.CertificateCodes

namespace KCCAux

private theorem holds_relabel' {K α β : Type} [LRV.Structure K] (p : K)
    (φ : LRVpt.Formula α) (f : α → β) (s : β → K) :
    Holds p (φ.relabel f) s ↔ Holds p φ (s ∘ f) :=
  Formula.realize_relabel

private theorem holds_ptLe {K α : Type} [LRV.Structure K] (p : K)
    (a b : LRVpt.Term α) (s : α → K) :
    Holds p (PtTerm.le a b) s ↔
      iLe (a.realize (M := Pointed K p) s : K) (b.realize (M := Pointed K p) s : K) :=
  Formula.realize_rel₂ (L := LRVpt) (M := Pointed K p) (R := Sum.inl Rel.rvLe) (t₁ := a) (t₂ := b)

private theorem holds_not' {K α : Type} [LRV.Structure K] (p : K)
    (φ : LRVpt.Formula α) (s : α → K) :
    Holds p (∼φ) s ↔ ¬ Holds p φ s :=
  Formula.realize_not

private theorem models_iff_holds_elim {K : Type} [LRV.Structure K] (p : K) (σ : LRVpt.Sentence) :
    Models p σ ↔ Holds p σ Empty.elim := by
  change Formula.Realize (M := Pointed K p) σ default ↔ Formula.Realize (M := Pointed K p) σ Empty.elim
  rw [Subsingleton.elim (default : Empty → Pointed K p) Empty.elim]

private theorem fibreVars_assignL {p k m : ℕ} (L : PointedLocalField)
    (b : Fin p → L.carrier) (x : Fin k → L.carrier) (t : Fin m → L.RV) :
    Sum.elim (L.assign b Fin.elim0) (L.assign x t) ∘ fibreVars p k m =
      Sum.elim (L.assign Fin.elim0 Fin.elim0) (L.assign (Fin.append b x) t) := by
  funext u
  rcases u with (i | i) | (i | j)
  · exact i.elim0
  · exact i.elim0
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [fibreVars, PointedLocalField.assign, mixedAssign, Function.comp_apply,
        Sum.elim_inl, Sum.elim_inr, Fin.addCases_left, Fin.addCases_right,
        Fin.append_left, Fin.append_right]
  · rfl

private theorem fibreCode_assignL_comp {p k : ℕ} (c : VFCode 0 0 (p + k)) (L : PointedLocalField)
    (b : Fin p → L.carrier) (x : Fin k → L.carrier) (t : Fin c.m → L.RV) :
    (fibreCode c).assignL L b Fin.elim0 x t ∘ fibreVars p k c.m =
      c.assignL L Fin.elim0 Fin.elim0 (Fin.append b x) t :=
  fibreVars_assignL L b x t

private theorem countable_rvLUnit' (L : PointedLocalField) : Countable (RVLUnit L.carrier) := by
  let f (u : RVLUnit L.carrier) := rvL L.carrier ⁻¹' {some u}
  have hdisj : Pairwise (fun u w => Disjoint (f u) (f w)) := by
    intro u w hne
    refine Set.disjoint_left.2 fun x hx hy => hne (Option.some.inj ?_)
    exact (show rvL L.carrier x = some u from hx).symm.trans hy
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := haar L.carrier)
    (fun u => measurableSet_rvL_fibre L.carrier (some u)) hdisj
  have hq : (SpecializingHK.PaperI.Section2.q L.carrier : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
  have hpos (u : RVLUnit L.carrier) : 0 < haar L.carrier (f u) := by
    change 0 < haar L.carrier (rvL L.carrier ⁻¹' {some u})
    rw [haar_rvL_fibre]
    exact ENNReal.zpow_pos hq (ENNReal.natCast_ne_top _) _
  have he : {u | 0 < haar L.carrier (rvL L.carrier ⁻¹' {some u})} = Set.univ :=
    Set.eq_univ_of_forall hpos
  exact Set.countable_univ_iff.mp (he ▸ h)

private theorem iInf_isQF' {α ι : Type} [Finite ι] (f : ι → LRVpt.Formula α)
    (hf : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  have fold (l : List ι) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons a l ih => exact (hf a).inf ih
  exact fold _

private theorem realize_const_local {α : Type} (L : PointedLocalField) (f : LRV.Functions 0)
    (v : α → Pointed L.K L.pt) :
    ((Term.func (L := LRVpt) (Sum.inl f) Fin.elim0).realize (M := Pointed L.K L.pt) v : L.K) =
      Structure.funMap (L := LRV) (M := L.K) f Fin.elim0 :=
  congrArg (Structure.funMap (L := LRV) (M := L.K) f)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → L.K))

/-! ### Basic `repLocal` lemmas, constants and transvections -/

section BasicRepLocal

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

theorem repLocal_zero {n : ℕ} (L : PointedLocalField) (a : Fin n → L.carrier) :
    repLocal hc ϖ hU S hS (Bounded.Rep.zero (M := M) (S := (S.base : Set M)) (n := n)) L a = 0 := by
  simp [repLocal, Bounded.Rep.zero]

theorem repLocal_add {n : ℕ} (R R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (L : PointedLocalField) (a : Fin n → L.carrier) :
    repLocal hc ϖ hU S hS (R.add R') L a =
      repLocal hc ϖ hU S hS R L a + repLocal hc ϖ hU S hS R' L a := by
  simp only [repLocal, Bounded.Rep.add, List.map_append, List.sum_append]
  ring

theorem repLocal_opp {n : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) n)
    (L : PointedLocalField) (a : Fin n → L.carrier) :
    repLocal hc ϖ hU S hS R.opp L a = -repLocal hc ϖ hU S hS R L a := by
  simp only [repLocal, Bounded.Rep.opp]
  ring

/-- Two representatives of the same function on `VFⁿ` give the same `repLocal` for `p_L` large,
uniformly in `a ∈ L^n`. -/
theorem repLocal_eq_of_mk_eq {n : ℕ} (R R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (h : (Quotient.mk _ R : (fourierSetting hc S).Fun n) = Quotient.mk _ R') :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
      repLocal hc ϖ hU S hS R L a = repLocal hc ϖ hU S hS R' L a := by
  have hA : (Set.univ : Set (Fin n → VF M)) =
      {a | Holds ϖ (⊤ : LRVpt.Formula (Fin n ⊕ Fin 0)) (vfAssign a)} := by
    ext a
    simp [Holds]
  obtain ⟨Φ, hΦ⟩ := corollary_3_4_1 hc ϖ hU S hS
    (⊤ : LRVpt.Formula (Fin n ⊕ Fin 0)) BoundedFormula.IsQF.top Set.univ hA
  have hin : Bounded.Rep.Inside (Set.univ : Set (Fin n → VF M)) R :=
    ⟨fun _ _ _ h => (h trivial).elim, fun _ _ _ h => (h trivial).elim⟩
  have hin' : Bounded.Rep.Inside (Set.univ : Set (Fin n → VF M)) R' :=
    ⟨fun _ _ _ h => (h trivial).elim, fun _ _ _ h => (h trivial).elim⟩
  let f : funOnSubring hc S (Set.univ : Set (Fin n → VF M)) :=
    ⟨Quotient.mk _ R, ⟨R, hin, rfl⟩⟩
  have h1 := hΦ f R hin rfl
  have h2 := hΦ f R' hin' h.symm
  have heq : (↑(fun x : PtsA (⊤ : LRVpt.Formula (Fin n ⊕ Fin 0)) =>
        repLocal hc ϖ hU S hS R x.1.1 x.1.2) :
        Filter.Germ (largePA (⊤ : LRVpt.Formula (Fin n ⊕ Fin 0))) ℝ) =
      ↑(fun x : PtsA (⊤ : LRVpt.Formula (Fin n ⊕ Fin 0)) =>
        repLocal hc ϖ hU S hS R' x.1.1 x.1.2) := h1.symm.trans h2
  have hev : ∀ᶠ x in largePA (⊤ : LRVpt.Formula (Fin n ⊕ Fin 0)),
      repLocal hc ϖ hU S hS R x.1.1 x.1.2 = repLocal hc ϖ hU S hS R' x.1.1 x.1.2 :=
    Filter.Germ.coe_eq.mp heq
  rw [largePA, Filter.eventually_comap, eventually_largeP_iff] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun L hL a => ?_⟩
  let x : PtsA (⊤ : LRVpt.Formula (Fin n ⊕ Fin 0)) :=
    ⟨⟨L, a⟩, by simp [PointedLocalField.HoldsAt, Holds]⟩
  exact hN L hL x rfl

private def vfZeroTerm {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfZero) Fin.elim0
private def vfOneTerm {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfOne) Fin.elim0
private def vfNegTerm {α : Type} (t : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfNeg) ![t]

omit [CharZero (VF M)] in
theorem isSpecOf_zero : IsSpecOf ϖ (0 : VF M) (fun _ => 0) := by
  let φ : LRVpt.Formula (Fin 1 ⊕ Fin 0) := Term.equal (Term.var (Sum.inl 0)) vfZeroTerm
  refine ⟨φ, (BoundedFormula.IsAtomic.equal _ _).isQF, fun y => ?_,
    Filter.Eventually.of_forall fun L y => ?_⟩
  · change (Term.equal (Term.var (Sum.inl 0)) vfZeroTerm).Realize (M := Pointed M ϖ) (vfAssign ![y]) ↔
      y = 0
    rw [Formula.realize_equal]
    have h0 : (vfZeroTerm : LRVpt.Term (Fin 1 ⊕ Fin 0)).realize (M := Pointed M ϖ) (vfAssign ![y]) =
        (0 : VF M).val := by
      change Structure.funMap (L := LRV) (M := M) Fn.vfZero _ = iVFZero
      exact congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfZero)
        (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))
    rw [h0]
    exact Subtype.ext_iff.symm
  · change (Term.equal (Term.var (Sum.inl 0)) vfZeroTerm).Realize (M := Pointed L.K L.pt)
        (L.assign ![y] Fin.elim0) ↔ y = 0
    rw [Formula.realize_equal]
    have h0 : (vfZeroTerm : LRVpt.Term (Fin 1 ⊕ Fin 0)).realize (M := Pointed L.K L.pt)
        (L.assign ![y] Fin.elim0) = Sum.inl (0 : L.carrier) :=
      (realize_const_local L Fn.vfZero _).trans (ACVFQE.Models.ConcreteValued.vfZero_eq (vL L.carrier))
    rw [h0]
    change (Sum.inl y : L.K) = Sum.inl 0 ↔ y = 0
    exact (Sum.inl.injEq y 0).to_iff

omit [CharZero (VF M)] in
theorem isSpecOf_one : IsSpecOf ϖ (1 : VF M) (fun _ => 1) := by
  let φ : LRVpt.Formula (Fin 1 ⊕ Fin 0) := Term.equal (Term.var (Sum.inl 0)) vfOneTerm
  refine ⟨φ, (BoundedFormula.IsAtomic.equal _ _).isQF, fun y => ?_,
    Filter.Eventually.of_forall fun L y => ?_⟩
  · change (Term.equal (Term.var (Sum.inl 0)) vfOneTerm).Realize (M := Pointed M ϖ) (vfAssign ![y]) ↔
      y = 1
    rw [Formula.realize_equal]
    have h1 : (vfOneTerm : LRVpt.Term (Fin 1 ⊕ Fin 0)).realize (M := Pointed M ϖ) (vfAssign ![y]) =
        (1 : VF M).val := by
      change Structure.funMap (L := LRV) (M := M) Fn.vfOne _ = iVFOne
      exact congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfOne)
        (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))
    rw [h1]
    exact Subtype.ext_iff.symm
  · change (Term.equal (Term.var (Sum.inl 0)) vfOneTerm).Realize (M := Pointed L.K L.pt)
        (L.assign ![y] Fin.elim0) ↔ y = 1
    rw [Formula.realize_equal]
    have h1 : (vfOneTerm : LRVpt.Term (Fin 1 ⊕ Fin 0)).realize (M := Pointed L.K L.pt)
        (L.assign ![y] Fin.elim0) = Sum.inl (1 : L.carrier) :=
      (realize_const_local L Fn.vfOne _).trans (ACVFQE.Models.ConcreteValued.vfOne_eq (vL L.carrier))
    rw [h1]
    change (Sum.inl y : L.K) = Sum.inl 1 ↔ y = 1
    exact (Sum.inl.injEq y 1).to_iff

omit [CharZero (VF M)] in
theorem isSpecOf_neg_one : IsSpecOf ϖ (-1 : VF M) (fun _ => -1) := by
  let φ : LRVpt.Formula (Fin 1 ⊕ Fin 0) := Term.equal (Term.var (Sum.inl 0)) (vfNegTerm vfOneTerm)
  refine ⟨φ, (BoundedFormula.IsAtomic.equal _ _).isQF, fun y => ?_,
    Filter.Eventually.of_forall fun L y => ?_⟩
  · change (Term.equal (Term.var (Sum.inl 0)) (vfNegTerm vfOneTerm)).Realize (M := Pointed M ϖ)
        (vfAssign ![y]) ↔ y = -1
    rw [Formula.realize_equal]
    have h1 : (vfOneTerm : LRVpt.Term (Fin 1 ⊕ Fin 0)).realize (M := Pointed M ϖ) (vfAssign ![y]) =
        (1 : VF M).val := by
      change Structure.funMap (L := LRV) (M := M) Fn.vfOne _ = iVFOne
      exact congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfOne)
        (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))
    have hn : (vfNegTerm vfOneTerm : LRVpt.Term (Fin 1 ⊕ Fin 0)).realize (M := Pointed M ϖ)
        (vfAssign ![y]) = (-1 : VF M).val := by
      refine (Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed M ϖ) (f := Sum.inl Fn.vfNeg)
        (t := vfOneTerm) (v := vfAssign ![y])).trans ?_
      change iVFNeg ((vfOneTerm : LRVpt.Term (Fin 1 ⊕ Fin 0)).realize (M := Pointed M ϖ) (vfAssign ![y])) =
        iVFNeg (1 : VF M).val
      rw [h1]
    rw [hn]
    exact Subtype.ext_iff.symm
  · change (Term.equal (Term.var (Sum.inl 0)) (vfNegTerm vfOneTerm)).Realize (M := Pointed L.K L.pt)
        (L.assign ![y] Fin.elim0) ↔ y = -1
    rw [Formula.realize_equal]
    have h1 : (vfOneTerm : LRVpt.Term (Fin 1 ⊕ Fin 0)).realize (M := Pointed L.K L.pt)
        (L.assign ![y] Fin.elim0) = Sum.inl (1 : L.carrier) :=
      (realize_const_local L Fn.vfOne _).trans (ACVFQE.Models.ConcreteValued.vfOne_eq (vL L.carrier))
    have hn : (vfNegTerm vfOneTerm : LRVpt.Term (Fin 1 ⊕ Fin 0)).realize (M := Pointed L.K L.pt)
        (L.assign ![y] Fin.elim0) = Sum.inl (-1 : L.carrier) := by
      refine (Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed L.K L.pt) (f := Sum.inl Fn.vfNeg)
        (t := vfOneTerm) (v := L.assign ![y] Fin.elim0)).trans ?_
      change iVFNeg ((vfOneTerm : LRVpt.Term (Fin 1 ⊕ Fin 0)).realize (M := Pointed L.K L.pt)
        (L.assign ![y] Fin.elim0)) = Sum.inl (-1 : L.carrier)
      rw [h1]
      exact ACVFQE.Models.ConcreteValued.vfNeg_eq (vL L.carrier) 1
    rw [hn]
    change (Sum.inl y : L.K) = Sum.inl (-1) ↔ y = -1
    exact (Sum.inl.injEq y (-1)).to_iff

end BasicRepLocal

/-! ### Archimedean bound on `VF(𝕊_ϖ)` in powers of `ϖ` -/

section PuiseuxBound

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

private def vfZeroT {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfZero) Fin.elim0
private def vfOneT {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfOne) Fin.elim0
private def vfMulT {α : Type} (a b : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfMul) ![a, b]
private def vfPowT {α : Type} (a : LRVpt.Term α) : ℕ → LRVpt.Term α
  | 0 => vfOneT
  | n + 1 => vfMulT (vfPowT a n) a

private theorem realize_vfZeroT {K α : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF] (p : K) (s : α → K) :
    (vfZeroT : LRVpt.Term α).realize (M := Pointed K p) s = (0 : VFType (M := K)).val := by
  change Structure.funMap (L := LRV) (M := K) Fn.vfZero _ = iVFZero
  exact congrArg (Structure.funMap (L := LRV) (M := K) Fn.vfZero)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → K))

private theorem realize_vfOneT {K α : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF] (p : K) (s : α → K) :
    (vfOneT : LRVpt.Term α).realize (M := Pointed K p) s = (1 : VFType (M := K)).val := by
  change Structure.funMap (L := LRV) (M := K) Fn.vfOne _ = iVFOne
  exact congrArg (Structure.funMap (L := LRV) (M := K) Fn.vfOne)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → K))

private theorem realize_vfMulT {K α : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF] (p : K) (s : α → K)
    (a b : LRVpt.Term α) (x y : VFType (M := K))
    (ha : a.realize (M := Pointed K p) s = x.val) (hb : b.realize (M := Pointed K p) s = y.val) :
    (vfMulT a b).realize (M := Pointed K p) s = (x * y).val := by
  refine (Term.realize_functions_apply₂ (L := LRVpt) (M := Pointed K p) (f := Sum.inl Fn.vfMul)
    (t₁ := a) (t₂ := b) (v := s)).trans ?_
  change iVFMul (a.realize (M := Pointed K p) s) (b.realize (M := Pointed K p) s) = iVFMul x.val y.val
  rw [ha, hb]

private theorem realize_vfPowT {K α : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF] (p : K) (s : α → K)
    (a : LRVpt.Term α) (x : VFType (M := K)) (ha : a.realize (M := Pointed K p) s = x.val) :
    ∀ k : ℕ, (vfPowT a k).realize (M := Pointed K p) s = (x ^ k).val
  | 0 => by rw [vfPowT, pow_zero]; exact realize_vfOneT p s
  | k + 1 => by
      rw [vfPowT, pow_succ]
      exact realize_vfMulT p s _ _ _ _ (realize_vfPowT p s a x ha k) ha

/-- The point `ϖ ∈ VF M` from `ModelsTheory ϖ ACVFpt`. -/
def pointVF : VF M := ⟨ϖ, iVF_of_modelsTheory_ACVFpt hU⟩

include hU in
theorem pointVF_ne_zero : pointVF ϖ hU ≠ 0 := by
  have hp := ((modelsTheory_ACVFpt_iff ϖ).mp hU).2.2
  have he := Formula.realize_not.mp (Formula.realize_inf.mp (Formula.realize_inf.mp hp).1).2
  intro hz
  apply he
  apply Formula.realize_equal.mpr
  let s : Empty → Pointed M ϖ := default
  have hrv : (PtTerm.rv tPt : LRVpt.Term Empty).realize s = iRv ϖ :=
    Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvMap) (t := tPt) (v := s)
  have hzero : (PtTerm.rvZero : LRVpt.Term Empty).realize s = (iRVZero : M) := by
    change Structure.funMap (L := LRV) (M := M) Fn.rvZero _ = _
    exact congrArg (Structure.funMap (L := LRV) (M := M) Fn.rvZero)
      (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))
  change (PtTerm.rv tPt : LRVpt.Term Empty).realize s = PtTerm.rvZero.realize s
  rw [hrv, hzero]
  exact (congrArg (fun x : VFType (M := M) => iRv x.val) hz).trans (RVCalc.rv_zero_eq inferInstance)

include hU hS in
/-- Every nonzero `e ∈ VF(𝕊_ϖ)` is bounded in valuation by some negative power `ϖ ^ (-k)` of `ϖ`:
`Valued.v e ≤ Valued.v (ϖ ^ (-(k : ℤ)))`. Proved via completeness of `ACVFpt` (`models_iff_of_ACVFpt`)
and the concrete Puiseux model `PuiseuxOriginal.Carrier` whose value group is `ℚ`. -/
theorem exists_zpow_bound_of_mem_pointedBase (e : VF M) (he0 : e ≠ 0) (heS : e.val ∈ (S.base : Set M)) :
    ∃ k : ℕ, Valued.v e ≤ Valued.v (pointVF ϖ hU ^ (-(k : ℤ))) := by
  obtain ⟨φ, -, hφe, -⟩ := base_spec_1 hc hU e.val (hS ▸ heS) e.property
  let P := DiamondIntegral.Section5.PuiseuxOriginal.Carrier
  let : LRV.Structure P := DiamondIntegral.Section5.PuiseuxOriginal.canonicalInterpret
  have : P ⊨ Axioms.ACVF := DiamondIntegral.Section5.PuiseuxOriginal.canonical_model_ACVF
  have hP00 : P ⊨ Axioms.ACVF00 := DiamondIntegral.Section5.PuiseuxOriginal.canonical_model_ACVF00
  have hcP : CanonicalStructure.IsCanonical (M := P) :=
    DiamondIntegral.Section5.PuiseuxOriginal.canonicalInterpret_isCanonical
  let t1 : DiamondIntegral.Section5.PuiseuxSeries ℂ :=
    DiamondIntegral.Section5.puiseuxMonomial 1 1
  let ϖ₀v : VFType (M := P) := DiamondIntegral.Section5.PuiseuxOriginal.taggedFieldEquiv.symm t1
  let ϖ₀ : P := ϖ₀v.val
  have ht1_ne : t1 ≠ 0 := by
    intro h
    have he : (t1 : HahnSeries ℚ ℂ) = 0 := congrArg Subtype.val h
    exact HahnSeries.single_ne_zero (one_ne_zero : (1 : ℂ) ≠ 0) he
  have hϖ₀_ne : ϖ₀v ≠ 0 := fun h => ht1_ne (by
    have := congrArg DiamondIntegral.Section5.PuiseuxOriginal.taggedFieldEquiv h
    simpa [ϖ₀v] using this)
  have hϖ₀_lt : SpecializingHK.PaperI.Section3.ambientValuation ϖ₀v < 1 := by
    rw [← not_le]
    intro hle
    have hpred : VFValued.predV (1 : VFType (M := P)) ϖ₀v :=
      (Values.presentation_compatible (1 : VFType (M := P)) ϖ₀v).mpr (by simpa using hle)
    have hpv := (DiamondIntegral.Section5.PuiseuxOriginal.taggedFieldEquiv_valuation 1 ϖ₀v).mp hpred
    simp only [map_one, ϖ₀v, RingEquiv.apply_symm_apply] at hpv
    have hlt : DiamondIntegral.Section5.puiseuxValuation ℂ t1 < 1 := by
      change (0 : WithTop ℚ) < (HahnSeries.single (1 : ℚ) (1 : ℂ)).orderTop
      simp [HahnSeries.orderTop_single]
    exact (not_le_of_gt hlt) hpv
  have hUP : ModelsTheory ϖ₀ ACVFpt := modelsTheory_ACVFpt_of_pointed hcP hP00 hϖ₀_ne hϖ₀_lt
  -- Step 1: transfer `∃ y ∈ VF, φ(y) ∧ y ≠ 0` from `M` to `P`.
  let var0 : LRVpt.Term (Empty ⊕ (Fin 1 ⊕ Fin 0)) := Term.var (Sum.inr (Sum.inl 0))
  let σ_ex : LRVpt.Sentence := exT (φ.relabel Sum.inr ⊓ ∼(var0.equal vfZeroT))
  have hσM : Models ϖ σ_ex := by
    rw [models_iff_holds_elim]
    rw [holds_exT]
    refine ⟨vfAssign ![e], ⟨fun i => by fin_cases i; exact e.property, fun j => j.elim0⟩, ?_⟩
    rw [Holds, Formula.realize_inf, Formula.realize_not, Formula.realize_equal]
    constructor
    · refine (holds_relabel' ϖ φ Sum.inr (Sum.elim Empty.elim (vfAssign ![e]))).mpr ?_
      rw [Sum.elim_comp_inr]
      have heq : vfAssign ![e] = Sum.elim ![e.val] Fin.elim0 := by
        funext u
        rcases u with i | j
        · rw [Fin.eq_zero i]; rfl
        · exact j.elim0
      rw [heq]
      exact (hφe e.val e.property).mpr rfl
    · rw [realize_vfZeroT]
      intro h0
      exact he0 (Subtype.ext h0)
  have hσP : Models ϖ₀ σ_ex := (models_iff_of_ACVFpt hU hUP σ_ex).mp hσM
  rw [models_iff_holds_elim, holds_exT] at hσP
  obtain ⟨s₀, hs₀, hbodyP⟩ := hσP
  rw [Holds, Formula.realize_inf, Formula.realize_not, Formula.realize_equal] at hbodyP
  let e₀v : VFType (M := P) := ⟨s₀ (Sum.inl 0), hs₀.1 0⟩
  have he₀_ne : e₀v ≠ 0 := by
    intro h0
    apply hbodyP.2
    rw [realize_vfZeroT]
    exact congrArg Subtype.val h0
  have hφP : Holds ϖ₀ φ (Sum.elim ![e₀v.val] Fin.elim0) := by
    have h1 : Holds ϖ₀ φ (Sum.elim (Empty.elim : Empty → P) s₀ ∘ Sum.inr) :=
      (holds_relabel' ϖ₀ φ Sum.inr (Sum.elim Empty.elim s₀)).mp hbodyP.1
    rw [Sum.elim_comp_inr] at h1
    have hs_eq : s₀ = Sum.elim ![e₀v.val] Fin.elim0 := by
      funext u
      rcases u with i | j
      · rw [Fin.eq_zero i]; rfl
      · exact j.elim0
    rwa [← hs_eq]
  -- Step 2: find `k : ℕ` in `P` with `v(e₀ * ϖ₀ ^ k) ≤ 1`.
  let f₀ : DiamondIntegral.Section5.PuiseuxSeries ℂ :=
    DiamondIntegral.Section5.PuiseuxOriginal.taggedFieldEquiv e₀v
  have hf₀_ne : f₀ ≠ 0 := fun h => he₀_ne (DiamondIntegral.Section5.PuiseuxOriginal.taggedFieldEquiv.injective
    (h.trans (map_zero _).symm))
  have hf₀_hahn_ne : (f₀ : HahnSeries ℚ ℂ) ≠ 0 := fun h => hf₀_ne (Subtype.ext h)
  let r : ℚ := (f₀ : HahnSeries ℚ ℂ).order
  let k : ℕ := (-⌊r⌋).toNat
  have hk_ge : (0 : ℚ) ≤ r + (k : ℚ) := by
    have h1 : -⌊r⌋ ≤ (k : ℤ) := Int.self_le_toNat (-⌊r⌋)
    have h2 : -(⌊r⌋ : ℚ) ≤ (k : ℚ) := by exact_mod_cast h1
    have h3 : (⌊r⌋ : ℚ) ≤ r := Int.floor_le r
    linarith
  have hord_pow : ∀ n : ℕ, ((t1 ^ n : DiamondIntegral.Section5.PuiseuxSeries ℂ) : HahnSeries ℚ ℂ).orderTop =
      ((n : ℚ) : WithTop ℚ) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      change (1 : HahnSeries ℚ ℂ).orderTop = ((0 : ℚ) : WithTop ℚ)
      simp
    | succ n ih =>
      rw [pow_succ]
      change (((t1 ^ n : DiamondIntegral.Section5.PuiseuxSeries ℂ) : HahnSeries ℚ ℂ) *
          (t1 : HahnSeries ℚ ℂ)).orderTop = _
      rw [HahnSeries.orderTop_mul, ih]
      have ht1_ord : (t1 : HahnSeries ℚ ℂ).orderTop = ((1 : ℚ) : WithTop ℚ) := by
        change (HahnSeries.single (1 : ℚ) (1 : ℂ)).orderTop = _
        simp [HahnSeries.orderTop_single]
      rw [ht1_ord, ← WithTop.coe_add, Nat.cast_succ]
  have hpv_le : DiamondIntegral.Section5.puiseuxValuation ℂ (f₀ * t1 ^ k) ≤
      DiamondIntegral.Section5.puiseuxValuation ℂ 1 := by
    change (1 : HahnSeries ℚ ℂ).orderTop ≤
      ((f₀ * t1 ^ k : DiamondIntegral.Section5.PuiseuxSeries ℂ) : HahnSeries ℚ ℂ).orderTop
    have hmul : ((f₀ * t1 ^ k : DiamondIntegral.Section5.PuiseuxSeries ℂ) : HahnSeries ℚ ℂ) =
        (f₀ : HahnSeries ℚ ℂ) * ((t1 ^ k : DiamondIntegral.Section5.PuiseuxSeries ℂ) : HahnSeries ℚ ℂ) := rfl
    rw [hmul, HahnSeries.orderTop_mul, hord_pow k,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hf₀_hahn_ne, ← WithTop.coe_add,
      HahnSeries.orderTop_one]
    exact WithTop.coe_le_coe.mpr hk_ge
  have hpredP : VFValued.predV (e₀v * ϖ₀v ^ k) (1 : VFType (M := P)) := by
    refine (DiamondIntegral.Section5.PuiseuxOriginal.taggedFieldEquiv_valuation _ _).mpr ?_
    rw [map_mul, map_pow, map_one]
    simpa only [f₀, ϖ₀v, RingEquiv.apply_symm_apply] using hpv_le
  -- Step 3: transfer `∃ y ∈ VF, φ(y) ∧ iLe (iRv 1) (iRv (y * ϖ^k))` back from `P` to `M`.
  let cond : LRVpt.Formula (Empty ⊕ (Fin 1 ⊕ Fin 0)) :=
    PtTerm.le (PtTerm.rv vfOneT) (PtTerm.rv (vfMulT var0 (vfPowT tPt k)))
  let σ_bd : LRVpt.Sentence := exT (φ.relabel Sum.inr ⊓ cond)
  have hcond_real {K : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF] (p : K) (pv : VFType (M := K))
      (hpv : pv.val = p) (s : Fin 1 ⊕ Fin 0 → K) (yv : VFType (M := K)) (hyv : yv.val = s (Sum.inl 0)) :
      Holds p cond (Sum.elim Empty.elim s) ↔
        VFValued.predV (yv * pv ^ k) (1 : VFType (M := K)) := by
    rw [holds_ptLe]
    have hL : ((PtTerm.rv vfOneT : LRVpt.Term _).realize (M := Pointed K p) (Sum.elim Empty.elim s) : K) =
        iRv (1 : VFType (M := K)).val := by
      refine (Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed K p) (f := Sum.inl Fn.rvMap)
        (t := vfOneT) (v := Sum.elim Empty.elim s)).trans ?_
      exact congrArg (iRv (M := K)) (realize_vfOneT p (Sum.elim Empty.elim s))
    have hR : ((PtTerm.rv (vfMulT var0 (vfPowT tPt k)) : LRVpt.Term _).realize
        (M := Pointed K p) (Sum.elim Empty.elim s) : K) =
        iRv (yv * pv ^ k).val := by
      refine (Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed K p) (f := Sum.inl Fn.rvMap)
        (t := vfMulT var0 (vfPowT tPt k)) (v := Sum.elim Empty.elim s)).trans ?_
      exact congrArg (iRv (M := K))
        (realize_vfMulT p _ _ _ yv (pv ^ k) hyv.symm
          (realize_vfPowT p _ tPt pv hpv.symm k))
    rw [hL, hR]
    rfl
  have hbdP : Models ϖ₀ σ_bd := by
    rw [models_iff_holds_elim, holds_exT]
    refine ⟨Sum.elim ![e₀v.val] Fin.elim0,
      ⟨fun i => by rw [Fin.eq_zero i]; exact e₀v.property, fun j => j.elim0⟩, ?_⟩
    rw [Holds, Formula.realize_inf]
    refine ⟨?_, (hcond_real ϖ₀ ϖ₀v rfl (Sum.elim ![e₀v.val] Fin.elim0) e₀v rfl).mpr hpredP⟩
    exact (holds_relabel' ϖ₀ φ Sum.inr _).mpr (by rw [Sum.elim_comp_inr]; exact hφP)
  have hbdM : Models ϖ σ_bd := (models_iff_of_ACVFpt hU hUP σ_bd).mpr hbdP
  rw [models_iff_holds_elim, holds_exT] at hbdM
  obtain ⟨sM, hsM, hbodyM⟩ := hbdM
  rw [Holds, Formula.realize_inf] at hbodyM
  have hsM_eq : sM = Sum.elim ![sM (Sum.inl 0)] Fin.elim0 := by
    funext u
    rcases u with i | j
    · rw [Fin.eq_zero i]; rfl
    · exact j.elim0
  have hφM : Holds ϖ φ (Sum.elim ![sM (Sum.inl 0)] Fin.elim0) := by
    have h1 := (holds_relabel' ϖ φ Sum.inr (Sum.elim Empty.elim sM)).mp hbodyM.1
    rw [Sum.elim_comp_inr, hsM_eq] at h1
    exact h1
  have hy_eq : sM (Sum.inl 0) = e.val := (hφe _ (hsM.1 0)).mp hφM
  have hpredM : VFValued.predV (e * pointVF ϖ hU ^ k) (1 : VF M) :=
    (hcond_real ϖ (pointVF ϖ hU) rfl sM e hy_eq.symm).mp hbodyM.2
  have hv_le : Valued.v (e * pointVF ϖ hU ^ k) ≤ (1 : ModelValueGroup M) := by
    have h := (modelValued_compatible (M := M) (e * pointVF ϖ hU ^ k) 1).mp hpredM
    rwa [map_one] at h
  refine ⟨k, ?_⟩
  rw [map_mul, map_pow] at hv_le
  rw [map_zpow₀, zpow_neg, zpow_natCast]
  have hϖne : (Valued.v (pointVF ϖ hU) ^ k : ModelValueGroup M) ≠ 0 :=
    pow_ne_zero k ((Valued.v.ne_zero_iff).mpr (pointVF_ne_zero ϖ hU))
  calc Valued.v e
      = Valued.v e * (Valued.v (pointVF ϖ hU) ^ k * (Valued.v (pointVF ϖ hU) ^ k)⁻¹) := by
          rw [mul_inv_cancel₀ hϖne, mul_one]
    _ = (Valued.v e * Valued.v (pointVF ϖ hU) ^ k) * (Valued.v (pointVF ϖ hU) ^ k)⁻¹ := by
          rw [mul_assoc]
    _ ≤ 1 * (Valued.v (pointVF ϖ hU) ^ k)⁻¹ := mul_le_mul_left hv_le _
    _ = (Valued.v (pointVF ϖ hU) ^ k)⁻¹ := one_mul _

end PuiseuxBound

/-! ### `bridge_rep`, `support_radius_spec` and `vanishOff_spec` -/

section BridgeHelpers

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

private theorem sum_get_eq_map_sum {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → β) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs _ => simp [Fin.sum_univ_succ]

include hU hS in
/-- `bridge_fixed` packaged for a `Bounded.Rep`: if `R.value b = 0` for all `b ∈ β(M)`, then
`repLocal R L b = 0` for `p_L` large and all `b ∈ β(L)`. -/
theorem bridge_rep {p : ℕ} (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (R : Bounded.Rep (M := M) (S.base : Set M) p)
    (hrel : ∀ b : Fin p → VF M, Holds ϖ β (vfAssign b) →
      R.value hc (ModelValueGroup M) b = 0) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ b : Fin p → L.carrier,
      L.HoldsAt β b Fin.elim0 → repLocal hc ϖ hU S hS R L b = 0 := by
  let r := R.pos.length + R.neg.length
  let term : Fin r → Bounded.HomRep (M := M) (S.base : Set M) p :=
    Fin.addCases (fun i => R.pos.get i) (fun j => R.neg.get j)
  let k : Fin r → ℕ := fun i => (term i).1
  let ε : Fin r → ℤ := Fin.addCases (fun _ => 1) (fun _ => -1)
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i =>
    Fin.addCases (fun _ => Or.inl (by simp [ε])) (fun _ => Or.inr (by simp [ε])) i
  let X : (i : Fin r) → DiamondCategory.VFObject (S.base : Set M) (p + k i) := fun i => (term i).2
  let c : (i : Fin r) → VFCode 0 0 (p + k i) := fun i => codeOf hc ϖ hU S hS (X i)
  have hcq : ∀ i, (c i).IsQF := fun i => (codeOf_spec hc ϖ hU S hS (X i)).1
  have hcX : ∀ i, (c i).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc (X i)) :=
    fun i => (codeOf_spec hc ϖ hU S hS (X i)).2
  have hrel' : ∀ b : Fin p → VF M, Holds ϖ β (vfAssign b) →
      ∑ i : Fin r, (ε i : KRC hc (Bounded.adjoinPt (S.base : Set M) b)) *
        Bounded.valueAt hc (ModelValueGroup M) (X i) b = 0 := by
    intro b hb
    rw [Fin.sum_univ_add]
    have hpos : ∑ i : Fin R.pos.length,
        (ε (Fin.castAdd R.neg.length i) : KRC hc (Bounded.adjoinPt (S.base : Set M) b)) *
          Bounded.valueAt hc (ModelValueGroup M) (X (Fin.castAdd R.neg.length i)) b =
        (R.pos.map fun Y => Bounded.valueAt hc (ModelValueGroup M) Y.2 b).sum := by
      refine (Finset.sum_congr rfl fun i _ => ?_).trans
        (sum_get_eq_map_sum R.pos (fun Y => Bounded.valueAt hc (ModelValueGroup M) Y.2 b))
      have hεi : ε (Fin.castAdd R.neg.length i) = 1 := by simp [ε]
      have hti : term (Fin.castAdd R.neg.length i) = R.pos.get i := by simp [term]
      rw [hεi, Int.cast_one, one_mul]
      exact congrArg (fun Y : Bounded.HomRep (M := M) (S.base : Set M) p =>
        Bounded.valueAt hc (ModelValueGroup M) Y.2 b) hti
    have hneg : ∑ j : Fin R.neg.length,
        (ε (Fin.natAdd R.pos.length j) : KRC hc (Bounded.adjoinPt (S.base : Set M) b)) *
          Bounded.valueAt hc (ModelValueGroup M) (X (Fin.natAdd R.pos.length j)) b =
        -(R.neg.map fun Y => Bounded.valueAt hc (ModelValueGroup M) Y.2 b).sum := by
      have hsum : ∑ j : Fin R.neg.length,
          (ε (Fin.natAdd R.pos.length j) : KRC hc (Bounded.adjoinPt (S.base : Set M) b)) *
            Bounded.valueAt hc (ModelValueGroup M) (X (Fin.natAdd R.pos.length j)) b =
          ∑ j : Fin R.neg.length, -Bounded.valueAt hc (ModelValueGroup M) (R.neg.get j).2 b := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hεj : ε (Fin.natAdd R.pos.length j) = -1 := by simp [ε]
        have htj : term (Fin.natAdd R.pos.length j) = R.neg.get j := by simp [term]
        rw [hεj, Int.cast_neg, Int.cast_one, neg_one_mul]
        exact congrArg (fun Y : Bounded.HomRep (M := M) (S.base : Set M) p =>
          -Bounded.valueAt hc (ModelValueGroup M) Y.2 b) htj
      rw [hsum, Finset.sum_neg_distrib]
      exact congrArg Neg.neg (sum_get_eq_map_sum R.neg (fun Y => Bounded.valueAt hc (ModelValueGroup M) Y.2 b))
    rw [hpos, hneg, ← sub_eq_add_neg]
    exact hrel b hb
  obtain ⟨N, hN⟩ := bridge_fixed hc ϖ hU S hS β hβ k ε hε X c hcq hcX hrel'
  refine ⟨N, fun L hL b hb => ?_⟩
  have hid := (hN L hL b hb).2
  rw [Fin.sum_univ_add] at hid
  have hpos : ∑ i : Fin R.pos.length,
      (ε (Fin.castAdd R.neg.length i) : ℝ) * qInvSqrt L.carrier ^ (k (Fin.castAdd R.neg.length i)) *
        ((fibreCode (c (Fin.castAdd R.neg.length i))).volL L b Fin.elim0).toReal =
      (R.pos.map fun Y => homLocal hc ϖ hU S hS Y L b).sum := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (sum_get_eq_map_sum R.pos (fun Y => homLocal hc ϖ hU S hS Y L b))
    have hεi : ε (Fin.castAdd R.neg.length i) = 1 := by simp [ε]
    have hti : term (Fin.castAdd R.neg.length i) = R.pos.get i := by simp [term]
    rw [hεi, Int.cast_one, one_mul]
    exact congrArg (fun Y : Bounded.HomRep (M := M) (S.base : Set M) p =>
      homLocal hc ϖ hU S hS Y L b) hti
  have hneg : ∑ j : Fin R.neg.length,
      (ε (Fin.natAdd R.pos.length j) : ℝ) * qInvSqrt L.carrier ^ (k (Fin.natAdd R.pos.length j)) *
        ((fibreCode (c (Fin.natAdd R.pos.length j))).volL L b Fin.elim0).toReal =
      -(R.neg.map fun Y => homLocal hc ϖ hU S hS Y L b).sum := by
    have hsum : ∑ j : Fin R.neg.length,
        (ε (Fin.natAdd R.pos.length j) : ℝ) * qInvSqrt L.carrier ^ (k (Fin.natAdd R.pos.length j)) *
          ((fibreCode (c (Fin.natAdd R.pos.length j))).volL L b Fin.elim0).toReal =
        ∑ j : Fin R.neg.length, -(homLocal hc ϖ hU S hS (R.neg.get j) L b) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hεj : ε (Fin.natAdd R.pos.length j) = -1 := by simp [ε]
      have htj : term (Fin.natAdd R.pos.length j) = R.neg.get j := by simp [term]
      rw [hεj, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_mul]
      exact congrArg (fun Y : Bounded.HomRep (M := M) (S.base : Set M) p =>
        -homLocal hc ϖ hU S hS Y L b) htj
    rw [hsum, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (sum_get_eq_map_sum R.neg (fun Y => homLocal hc ϖ hU S hS Y L b))
  rw [hpos, hneg, ← sub_eq_add_neg] at hid
  exact hid

omit [CharZero (VF M)] in
private theorem holds_ptRVZPow_model {α : Type} (z : α → Pointed M ϖ) (m : ℤ) :
    ((ptRVZPow (PtTerm.rv tPt) m).realize (M := Pointed M ϖ) z : M) =
      ((DiamondIntegral.Section2.rv M (pointVF ϖ hU)) ^ m).val := by
  have hrv : ((PtTerm.rv tPt : LRVpt.Term α).realize (M := Pointed M ϖ) z : M) =
      (DiamondIntegral.Section2.rv M (pointVF ϖ hU)).val :=
    Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed M ϖ)
      (f := Sum.inl Fn.rvMap) (t := tPt) (v := z)
  have hpow : ∀ n : ℕ, ((ptRVPow (PtTerm.rv tPt) n).realize (M := Pointed M ϖ) z : M) =
      ((DiamondIntegral.Section2.rv M (pointVF ϖ hU)) ^ n).val := by
    intro n
    induction n with
    | zero =>
      rw [ptRVPow, pow_zero, RVOperations.one_val]
      change Structure.funMap (L := LRV) (M := M) Fn.rvOne _ = iRVOne
      exact congrArg (Structure.funMap (L := LRV) (M := M) Fn.rvOne)
        (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))
    | succ n ih =>
      rw [ptRVPow, pow_succ, RVOperations.mul_val]
      refine (Term.realize_functions_apply₂ (L := LRVpt) (M := Pointed M ϖ)
        (f := Sum.inl Fn.rvMul) (t₁ := ptRVPow (PtTerm.rv tPt) n) (t₂ := PtTerm.rv tPt) (v := z)).trans ?_
      change iRVMul _ _ = _
      rw [ih, hrv]
  cases m with
  | ofNat n =>
    rw [ptRVZPow, Int.ofNat_eq_natCast, zpow_natCast]
    exact hpow n
  | negSucc n =>
    rw [ptRVZPow, zpow_negSucc, RVOperations.inv_val]
    refine (Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed M ϖ)
      (f := Sum.inl Fn.rvInv) (t := ptRVPow (PtTerm.rv tPt) (n + 1)) (v := z)).trans ?_
    change iRVInvFn _ = _
    rw [hpow (n + 1)]

private theorem holds_ptRVZPow_local {α : Type} (L : PointedLocalField)
    (z : α → Pointed L.K L.pt) (m : ℤ) :
    ((ptRVZPow (PtTerm.rv tPt) m).realize (M := Pointed L.K L.pt) z : L.K) =
      Sum.inr (some ((QuotientGroup.mk' (_root_.RVCalc.principalUnits (vL L.carrier))
        (Units.mk0 L.point L.isPoint.1)) ^ m)) := by
  let u₀ : RVLUnit L.carrier :=
    QuotientGroup.mk' (_root_.RVCalc.principalUnits (vL L.carrier)) (Units.mk0 L.point L.isPoint.1)
  have hu₀ : _root_.RVCalc.rv (vL L.carrier) L.point = some u₀ := _root_.RVCalc.rv_of_ne L.isPoint.1
  have hrv : ((PtTerm.rv tPt : LRVpt.Term α).realize (M := Pointed L.K L.pt) z : L.K) =
      Sum.inr (some u₀) := by
    refine (Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed L.K L.pt)
      (f := Sum.inl Fn.rvMap) (t := tPt) (v := z)).trans ?_
    change iRv (Sum.inl L.point : L.K) = Sum.inr (some u₀)
    rw [ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) L.point, hu₀]
  have hpow : ∀ n : ℕ, ((ptRVPow (PtTerm.rv tPt) n).realize (M := Pointed L.K L.pt) z : L.K) =
      Sum.inr (some (u₀ ^ n)) := by
    intro n
    induction n with
    | zero =>
      rw [ptRVPow, pow_zero]
      exact (realize_const_local L Fn.rvOne _).trans
        (ACVFQE.Models.ConcreteValued.rvOne_eq (vL L.carrier))
    | succ n ih =>
      rw [ptRVPow, pow_succ]
      refine (Term.realize_functions_apply₂ (L := LRVpt) (M := Pointed L.K L.pt)
        (f := Sum.inl Fn.rvMul) (t₁ := ptRVPow (PtTerm.rv tPt) n) (t₂ := PtTerm.rv tPt) (v := z)).trans ?_
      change iRVMul _ _ = _
      rw [ih, hrv, ACVFQE.Models.ConcreteValued.rvMul_eq (vL L.carrier), _root_.RVCalc.rvMul_some]
  cases m with
  | ofNat n =>
    rw [ptRVZPow, Int.ofNat_eq_natCast, zpow_natCast]
    exact hpow n
  | negSucc n =>
    rw [ptRVZPow, zpow_negSucc]
    refine (Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed L.K L.pt)
      (f := Sum.inl Fn.rvInv) (t := ptRVPow (PtTerm.rv tPt) (n + 1)) (v := z)).trans ?_
    change iRVInvFn _ = _
    rw [hpow (n + 1), ACVFQE.Models.ConcreteValued.rvInv_eq (vL L.carrier), Option.map_some]

include hU hS in
/-- Every representative `R` on `VF^{N_dim}` over `𝕊_ϖ` vanishes outside an open polydisc of
radius `m * eL L` (with one `m ≤ 0` for all `L`), for `p_L` large. -/
theorem support_radius_spec {N_dim : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) N_dim) :
    ∃ m : ℤ, ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin N_dim → L.carrier,
      (∃ j : Fin N_dim, ¬ (((m * eL L : ℤ) : WithTop ℤ) < ord L.carrier (a j))) →
      repLocal hc ϖ hU S hS R L a = 0 := by
  let Sf := fourierSetting hc S
  obtain ⟨e, he0, heS, he⟩ := FourierSection4.Bdd.exists_support_radius (S := Sf) (Quotient.mk _ R)
  obtain ⟨k, hk⟩ := exists_zpow_bound_of_mem_pointedBase hc ϖ hU S hS e he0 heS
  let m : ℤ := -(k : ℤ)
  let atom (j : Fin N_dim) : LRVpt.Formula (Fin N_dim ⊕ Fin 0) :=
    PtTerm.le (PtTerm.rv (Term.var (Sum.inl j))) (ptRVZPow (PtTerm.rv tPt) m)
  let β : LRVpt.Formula (Fin N_dim ⊕ Fin 0) := ∼(Formula.iInf fun j => ∼(atom j))
  have hβ : β.IsQF := (iInf_isQF' _ fun j => (BoundedFormula.IsAtomic.rel _ _).isQF.not).not
  have hrel : ∀ a : Fin N_dim → VF M, Holds ϖ β (vfAssign a) →
      R.value hc (ModelValueGroup M) a = 0 := by
    intro a ha
    have hex : ∃ j : Fin N_dim, Holds ϖ (atom j) (vfAssign a) := by
      change ¬ (Formula.iInf fun j => ∼(atom j)).Realize (M := Pointed M ϖ) (vfAssign a) at ha
      rw [Formula.realize_iInf] at ha
      push Not at ha
      obtain ⟨j, hj⟩ := ha
      exact ⟨j, not_not.mp (fun h => hj (Formula.realize_not.mpr h))⟩
    obtain ⟨j, hj⟩ := hex
    apply he a
    refine ⟨j, hk.trans ?_⟩
    rw [holds_ptLe] at hj
    have hL : ((PtTerm.rv (Term.var (Sum.inl j)) : LRVpt.Term (Fin N_dim ⊕ Fin 0)).realize
        (M := Pointed M ϖ) (vfAssign a) : M) = (DiamondIntegral.Section2.rv M (a j)).val :=
      Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed M ϖ)
        (f := Sum.inl Fn.rvMap) (t := Term.var (Sum.inl j)) (v := vfAssign a)
    have hR := holds_ptRVZPow_model ϖ hU (vfAssign a) m
    rw [hL, hR] at hj
    have hrv : DiamondIntegral.Section2.rv M (pointVF ϖ hU ^ m) =
        (DiamondIntegral.Section2.rv M (pointVF ϖ hU)) ^ m := by
      cases m with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]
        exact map_pow RVOperations.rvHom _ n
      | negSucc n =>
        rw [zpow_negSucc, zpow_negSucc]
        have h1 : DiamondIntegral.Section2.rv M ((pointVF ϖ hU ^ (n + 1))⁻¹) =
            (DiamondIntegral.Section2.rv M (pointVF ϖ hU ^ (n + 1)))⁻¹ :=
          map_inv₀ RVOperations.rvHom _
        rw [h1]
        exact congrArg Inv.inv (map_pow RVOperations.rvHom _ (n + 1))
    rw [← hrv] at hj
    exact (FourierSection4.Bdd.v_le_iff_iLe (a j) (pointVF ϖ hU ^ m)).mpr hj
  obtain ⟨N, hN⟩ := bridge_rep hc ϖ hU S hS β hβ R hrel
  refine ⟨m, N, fun L hL a ha => hN L hL a ?_⟩
  obtain ⟨j, hj⟩ := ha
  change ¬ (Formula.iInf fun i => ∼(atom i)).Realize (M := Pointed L.K L.pt) (L.assign a Fin.elim0)
  rw [Formula.realize_iInf]
  push Not
  refine ⟨j, fun hnot => Formula.realize_not.mp hnot ?_⟩
  change Holds L.pt (atom j) (L.assign a Fin.elim0)
  rw [holds_ptLe]
  have hL_rv : ((PtTerm.rv (Term.var (Sum.inl j)) : LRVpt.Term (Fin N_dim ⊕ Fin 0)).realize
      (M := Pointed L.K L.pt) (L.assign a Fin.elim0) : L.K) = Sum.inr (rvL L.carrier (a j)) := by
    refine (Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed L.K L.pt)
      (f := Sum.inl Fn.rvMap) (t := Term.var (Sum.inl j)) (v := L.assign a Fin.elim0)).trans ?_
    exact ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) (a j)
  let u₀ : RVLUnit L.carrier :=
    QuotientGroup.mk' (_root_.RVCalc.principalUnits (vL L.carrier)) (Units.mk0 L.point L.isPoint.1)
  have hu₀ : rvL L.carrier L.point = some u₀ := _root_.RVCalc.rv_of_ne L.isPoint.1
  have hR_rv := holds_ptRVZPow_local L (L.assign a Fin.elim0) m
  rw [hL_rv, hR_rv, ACVFQE.Models.ConcreteValued.le_inr, _root_.RVCalc.vrv_rv]
  have hvu₀ : _root_.RVCalc.vrv (vL L.carrier) (some (u₀ ^ m)) = vL L.carrier L.point ^ m := by
    have hinv : ∀ u : RVLUnit L.carrier,
        _root_.RVCalc.vrvUnit (vL L.carrier) u⁻¹ = (_root_.RVCalc.vrvUnit (vL L.carrier) u)⁻¹ := by
      intro u
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← map_mul, mul_inv_cancel, map_one]
    have hpow : _root_.RVCalc.vrv (vL L.carrier) (some (u₀ ^ m)) =
        (_root_.RVCalc.vrv (vL L.carrier) (some u₀)) ^ m := by
      rw [_root_.RVCalc.vrv_some, _root_.RVCalc.vrv_some]
      cases m with
      | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, map_pow]
      | negSucc n => rw [zpow_negSucc, zpow_negSucc, hinv, map_pow]
    rw [hpow, ← hu₀, _root_.RVCalc.vrv_rv]
  rw [hvu₀]
  by_cases haj : a j = 0
  · exfalso; apply hj; rw [haj, ord_zero]; exact WithTop.coe_lt_top _
  · rw [ord_of_ne_zero haj, WithTop.coe_lt_coe, not_lt] at hj
    rw [← map_zpow₀, vL_le_iff (zpow_ne_zero m L.isPoint.1) haj]
    have hord_zpow : ordZ L.carrier (L.point ^ m) = m * eL L := by
      cases m with
      | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, ordZ_pow]; rfl
      | negSucc n =>
        rw [zpow_negSucc, ordZ_inv, ordZ_pow]
        simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one, neg_mul, eL]
    rwa [hord_zpow]

include hU hS in
/-- If `R` represents a function vanishing off `A = {a | Holds ϖ α (vfAssign a)}`, then for `p_L`
large, `repLocal R L (d, a) = 0` whenever `¬ L.HoldsAt α a Fin.elim0`. -/
theorem vanishOff_spec {n : ℕ} (α : LRVpt.Formula (Fin n ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin n → VF M)) (hA : A = {a | Holds ϖ α (vfAssign a)})
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hV : VanishOff (S := fourierSetting hc S) A (Quotient.mk _ R)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (d : L.carrier) (a : Fin n → L.carrier),
      ¬ L.HoldsAt α a Fin.elim0 →
      repLocal hc ϖ hU S hS R L (Fin.append ![d] a) = 0 := by
  let g : Fin n ⊕ Fin 0 → Fin (1 + n) ⊕ Fin 0 := Sum.map (Fin.natAdd 1) id
  let β : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0) := ∼(α.relabel g)
  have hβ : β.IsQF := (isQF_relabel hα g).not
  have hrel : ∀ b : Fin (1 + n) → VF M, Holds ϖ β (vfAssign b) →
      R.value hc (ModelValueGroup M) b = 0 := by
    intro b hb
    let d : Fin 1 → VF M := b ∘ Fin.castAdd n
    let a : Fin n → VF M := b ∘ Fin.natAdd 1
    have hbe : b = Fin.append d a := (Fin.append_castAdd_natAdd (f := b)).symm
    have hcomp : vfAssign b ∘ g = vfAssign a := by
      funext u
      rcases u with i | j
      · rfl
      · exact j.elim0
    have hna : a ∉ A := by
      rw [hA]
      intro ha
      apply Formula.realize_not.mp hb
      exact (holds_relabel' ϖ α g (vfAssign b)).mpr (by rw [hcomp]; exact ha)
    rw [hbe]
    exact hV d a hna
  obtain ⟨N, hN⟩ := bridge_rep hc ϖ hU S hS β hβ R hrel
  refine ⟨N, fun L hL d a hna => hN L hL (Fin.append ![d] a) ?_⟩
  change ¬ Holds L.pt (α.relabel g) (L.assign (Fin.append ![d] a) Fin.elim0)
  rw [holds_relabel']
  have hcomp : L.assign (Fin.append ![d] a) Fin.elim0 ∘ g = L.assign a Fin.elim0 := by
    funext u
    rcases u with i | j
    · simp [g, PointedLocalField.assign, mixedAssign, Fin.append_right]
    · exact j.elim0
  rw [hcomp]
  exact hna

end BridgeHelpers

/-! ### Codes for `pullObj`, `permObj`, `prodObj`, `smulHom`, `maxObj`, `intObj` -/

section CodeOps

private def pullVFCode {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (c : VFCode 0 0 k₁) : VFCode 0 0 k₂ where
  m := c.m
  dom := c.dom.relabel (Sum.map id (Sum.map f id))
  form := c.form.relabel (Sum.map id (Sum.map f id))

private theorem pullVFCode_isQF {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) {c : VFCode 0 0 k₁}
    (hc : c.IsQF) : (pullVFCode f c).IsQF :=
  ⟨isQF_relabel hc.1 _, fun j => isQF_relabel (hc.2 j) _⟩

private theorem presCode_relabel_valueL {α β : Type} (τ : PresCode α) (g : α → β)
    (L : PointedLocalField) (a : β → L.K) :
    (τ.relabel g).valueL L a = τ.valueL L (a ∘ g) := by
  have hH (u : RVLUnit L.carrier) :
      (τ.relabel g).HoldsL L a u ↔ τ.HoldsL L (a ∘ g) u := by
    change Holds L.pt (τ.graph.relabel (Sum.map g id)) (Sum.elim a (fun _ : Fin 1 => L.rvPt u)) ↔ _
    rw [holds_relabel']
    have he : Sum.elim a (fun _ : Fin 1 => L.rvPt u) ∘ Sum.map g id =
        Sum.elim (a ∘ g) (fun _ : Fin 1 => L.rvPt u) := by
      funext x; cases x <;> rfl
    rw [he]
    rfl
  unfold PresCode.valueL
  by_cases h : ∃! u : RVLUnit L.carrier, τ.HoldsL L (a ∘ g) u
  · have h' : ∃! u : RVLUnit L.carrier, (τ.relabel g).HoldsL L a u :=
      (existsUnique_congr hH).mpr h
    simp only [h', h, ↓reduceDIte]
    have hch : h'.choose = h.choose := h.choose_spec.2 h'.choose ((hH _).mp h'.choose_spec.1)
    rw [hch]
    rfl
  · have h' : ¬ ∃! u : RVLUnit L.carrier, (τ.relabel g).HoldsL L a u :=
      fun h' => h ((existsUnique_congr hH).mp h')
    simp only [h', h, ↓reduceDIte]

private theorem formCode_relabel_valueL {α β : Type} (ω : FormCode α) (g : α → β)
    (L : PointedLocalField) (a : β → L.K) :
    (ω.relabel g).valueL L a = ω.valueL L (a ∘ g) := by
  unfold FormCode.valueL FormCode.relabel
  exact Finset.sum_congr rfl fun j _ => presCode_relabel_valueL (ω.pres j) g L a

private theorem vfCode_prod_formL_eq {p q k k' : ℕ} (A : VFCode p q k) (B : VFCode p q k')
    (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (z : Fin (k + k') → L.carrier) (t : Fin (A.m + B.m) → L.RV) :
    (A.prod B).formL L b c z t =
      A.formL L b c (z ∘ Fin.castAdd k') (t ∘ Fin.castAdd B.m) +
        B.formL L b c (z ∘ Fin.natAdd k) (t ∘ Fin.natAdd A.m) := by
  unfold VFCode.formL FormCode.valueL VFCode.prod
  dsimp only
  change (∑ j : Fin (A.form.r + B.form.r), _) = _
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hpres : (A.prod B).form.pres (Fin.castAdd B.form.r j) =
        (A.form.pres j).relabel (Sum.map id (Sum.map (Fin.castAdd k') (Fin.castAdd B.m))) :=
      Fin.append_left _ _ j
    change ((A.prod B).form.pres (Fin.castAdd B.form.r j)).valueL L _ = _
    rw [hpres, presCode_relabel_valueL]
    congr 1
    funext u; rcases u with u | (u | u) <;> rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hpres : (A.prod B).form.pres (Fin.natAdd A.form.r j) =
        (B.form.pres j).relabel (Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd A.m))) :=
      Fin.append_right _ _ j
    change ((A.prod B).form.pres (Fin.natAdd A.form.r j)).valueL L _ = _
    rw [hpres, presCode_relabel_valueL]
    congr 1
    funext u; rcases u with u | (u | u) <;> rfl

private theorem fibreCode_pullVFCode_assignL {p k k' : ℕ} (f : Fin k' → Fin (p + k))
    (c : VFCode 0 0 k') (L : PointedLocalField) (a : Fin p → L.carrier)
    (z : Fin k → L.carrier) (t : Fin c.m → L.RV) :
    ((fibreCode (pullVFCode f c)).assignL L a Fin.elim0 z t ∘ fibreVars p k (pullVFCode f c).m) ∘
        Sum.map id (Sum.map f id) =
      c.assignL L Fin.elim0 Fin.elim0 (Fin.append a z ∘ f) t := by
  have h1 : (fibreCode (pullVFCode f c)).assignL L a Fin.elim0 z t ∘ fibreVars p k (pullVFCode f c).m =
      Sum.elim (L.assign Fin.elim0 Fin.elim0) (L.assign (Fin.append a z) t) :=
    fibreVars_assignL L a z t
  rw [h1]
  funext u
  rcases u with (i | i) | (i | j)
  · exact i.elim0
  · exact i.elim0
  · rfl
  · rfl

private theorem fibreCode_pullVFCode_liftC_volL {k n m : ℕ} (c : Fin k → Fin n)
    (cX : VFCode 0 0 (k + m)) (L : PointedLocalField) (a : Fin n → L.carrier) :
    (fibreCode (pullVFCode (FourierSection4.Bdd.liftC c m) cX)).volL L a Fin.elim0 =
      (fibreCode cX).volL L (a ∘ c) Fin.elim0 := by
  unfold VFCode.volL
  refine tsum_congr fun t => ?_
  have hcomp (z : Fin m → L.carrier) :
      Fin.append a z ∘ FourierSection4.Bdd.liftC c m = Fin.append (a ∘ c) z := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i <;>
      simp [FourierSection4.Bdd.liftC, Fin.append_left, Fin.append_right]
  have hass (z : Fin m → L.carrier) :
      ((fibreCode (pullVFCode (FourierSection4.Bdd.liftC c m) cX)).assignL L a Fin.elim0 z t ∘
          fibreVars n m (pullVFCode (FourierSection4.Bdd.liftC c m) cX).m) ∘
        Sum.map id (Sum.map (FourierSection4.Bdd.liftC c m) id) =
        (fibreCode cX).assignL L (a ∘ c) Fin.elim0 z t ∘ fibreVars k m cX.m := by
    rw [fibreCode_pullVFCode_assignL, hcomp z]
    exact (fibreVars_assignL L (a ∘ c) z t).symm
  have hset : (fibreCode (pullVFCode (FourierSection4.Bdd.liftC c m) cX)).fibreL L a Fin.elim0 t =
      (fibreCode cX).fibreL L (a ∘ c) Fin.elim0 t := by
    ext z
    change Holds L.pt ((cX.dom.relabel _).relabel _) _ ↔ Holds L.pt (cX.dom.relabel _) _
    rw [holds_relabel', holds_relabel', holds_relabel']
    exact (congrArg (Holds L.pt cX.dom) (hass z)).to_iff
  rw [hset]
  refine lintegral_congr fun z => congrArg (qpowQ L.carrier) ?_
  change ((cX.form.relabel _).relabel _).valueL L _ = (cX.form.relabel _).valueL L _
  rw [formCode_relabel_valueL, formCode_relabel_valueL, formCode_relabel_valueL]
  exact congrArg (cX.form.valueL L) (hass z)

private theorem fibreCode_prodObj_volL {n k m l : ℕ} (cX : VFCode 0 0 (n + k))
    (cY : VFCode 0 0 (m + l)) (hcX : cX.IsQF) (hcY : cY.IsQF)
    (L : PointedLocalField) (a : Fin n → L.carrier) (b : Fin m → L.carrier) :
    (fibreCode (pullVFCode (shuffle n k m l) (cX.prod cY))).volL L (Fin.append a b) Fin.elim0 =
      (fibreCode cX).volL L a Fin.elim0 * (fibreCode cY).volL L b Fin.elim0 := by
  let cA : VFCode (n + m) 0 k := relabelParams (fibreCode cX) (Sum.map (Fin.castAdd m) id)
  let cB : VFCode (n + m) 0 l := relabelParams (fibreCode cY) (Sum.map (Fin.natAdd n) id)
  have hcA : cA.IsQF := relabelParams_qf (fibreCode_isQF cX hcX) _
  have hcB : cB.IsQF := relabelParams_qf (fibreCode_isQF cY hcY) _
  have hbase (z : Fin (k + l) → L.carrier) (t : Fin (cX.m + cY.m) → L.RV) :
      ((fibreCode (pullVFCode (shuffle n k m l) (cX.prod cY))).assignL L (Fin.append a b) Fin.elim0 z t ∘
          fibreVars (n + m) (k + l) (pullVFCode (shuffle n k m l) (cX.prod cY)).m) ∘
        Sum.map id (Sum.map (shuffle n k m l) id) =
      (cX.prod cY).assignL L Fin.elim0 Fin.elim0 (Fin.append (Fin.append a b) z ∘ shuffle n k m l) t :=
    fibreCode_pullVFCode_assignL (shuffle n k m l) (cX.prod cY) L (Fin.append a b) z t
  have hcompL (z : Fin (k + l) → L.carrier) (t : Fin (cX.m + cY.m) → L.RV) :
      (cX.prod cY).assignL L Fin.elim0 Fin.elim0 (Fin.append (Fin.append a b) z ∘ shuffle n k m l) t ∘
        Sum.map id (Sum.map (Fin.castAdd (m + l)) (Fin.castAdd cY.m)) =
      (fibreCode cX).assignL L a Fin.elim0 (z ∘ Fin.castAdd l) (t ∘ Fin.castAdd cY.m) ∘
        fibreVars n k cX.m := by
    rw [fibreCode_assignL_comp]
    funext u
    rcases u with (i | i) | (i | j)
    · exact i.elim0
    · exact i.elim0
    · have h := congrFun (shuffle_left a b z) i
      exact congrArg Sum.inl h
    · rfl
  have hcompR (z : Fin (k + l) → L.carrier) (t : Fin (cX.m + cY.m) → L.RV) :
      (cX.prod cY).assignL L Fin.elim0 Fin.elim0 (Fin.append (Fin.append a b) z ∘ shuffle n k m l) t ∘
        Sum.map id (Sum.map (Fin.natAdd (n + k)) (Fin.natAdd cX.m)) =
      (fibreCode cY).assignL L b Fin.elim0 (z ∘ Fin.natAdd k) (t ∘ Fin.natAdd cX.m) ∘
        fibreVars m l cY.m := by
    rw [fibreCode_assignL_comp]
    funext u
    rcases u with (i | i) | (i | j)
    · exact i.elim0
    · exact i.elim0
    · have h := congrFun (shuffle_right a b z) i
      exact congrArg Sum.inl h
    · rfl
  have hvol_eq :
      (fibreCode (pullVFCode (shuffle n k m l) (cX.prod cY))).volL L (Fin.append a b) Fin.elim0 =
        (cA.prod cB).volL L (Fin.append a b) Fin.elim0 := by
    unfold VFCode.volL
    refine tsum_congr fun t => ?_
    have hset : (fibreCode (pullVFCode (shuffle n k m l) (cX.prod cY))).fibreL L (Fin.append a b) Fin.elim0 t =
        (cA.prod cB).fibreL L (Fin.append a b) Fin.elim0 t := by
      ext z
      change Holds L.pt (((cX.prod cY).dom.relabel _).relabel _) _ ↔
        Holds L.pt (cA.dom.relabel _ ⊓ cB.dom.relabel _) _
      rw [holds_relabel', holds_relabel', hbase z t]
      change Holds L.pt (cX.dom.relabel _ ⊓ cY.dom.relabel _) _ ↔ _
      rw [Holds, Formula.realize_inf, Holds, Formula.realize_inf]
      refine and_congr ?_ ?_
      · change Holds L.pt (cX.dom.relabel _) _ ↔ Holds L.pt (((cX.dom.relabel _).relabel _).relabel _) _
        rw [holds_relabel', holds_relabel', holds_relabel', holds_relabel']
        refine (congrArg (Holds L.pt cX.dom) ?_).to_iff
        have hrhs :
            (((cA.prod cB).assignL L (Fin.append a b) Fin.elim0 z t ∘
                Sum.map id (Sum.map (Fin.castAdd l) (Fin.castAdd cB.m))) ∘
              Sum.map (Sum.map (Fin.castAdd m) id) id) ∘ fibreVars n k cX.m =
            (fibreCode cX).assignL L a Fin.elim0 (z ∘ Fin.castAdd l) (t ∘ Fin.castAdd cY.m) ∘
              fibreVars n k cX.m := by
          funext u
          rcases u with (i | i) | (i | j)
          · exact i.elim0
          · exact i.elim0
          · refine Fin.addCases (fun r => ?_) (fun r => ?_) i <;>
              simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, fibreVars, Fin.append_left]
          · rfl
        exact (hcompL z t).trans hrhs.symm
      · change Holds L.pt (cY.dom.relabel _) _ ↔ Holds L.pt (((cY.dom.relabel _).relabel _).relabel _) _
        rw [holds_relabel', holds_relabel', holds_relabel', holds_relabel']
        refine (congrArg (Holds L.pt cY.dom) ?_).to_iff
        have hrhs :
            (((cA.prod cB).assignL L (Fin.append a b) Fin.elim0 z t ∘
                Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd cA.m))) ∘
              Sum.map (Sum.map (Fin.natAdd n) id) id) ∘ fibreVars m l cY.m =
            (fibreCode cY).assignL L b Fin.elim0 (z ∘ Fin.natAdd k) (t ∘ Fin.natAdd cX.m) ∘
              fibreVars m l cY.m := by
          funext u
          rcases u with (i | i) | (i | j)
          · exact i.elim0
          · exact i.elim0
          · refine Fin.addCases (fun r => ?_) (fun r => ?_) i <;>
              simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, fibreVars, Fin.append_right]
          · rfl
        exact (hcompR z t).trans hrhs.symm
    rw [hset]
    refine lintegral_congr fun z => congrArg (qpowQ L.carrier) ?_
    rw [vfCode_prod_formL_eq]
    have hL_form :
        cA.formL L (Fin.append a b) Fin.elim0 (z ∘ Fin.castAdd l) (t ∘ Fin.castAdd cB.m) =
          (fibreCode cX).formL L a Fin.elim0 (z ∘ Fin.castAdd l) (t ∘ Fin.castAdd cY.m) := by
      change ((fibreCode cX).form.relabel _).valueL L _ = _
      rw [formCode_relabel_valueL]
      congr 1
      funext u
      rcases u with (i | i) | (i | j)
      · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_left]
      · exact i.elim0
      · rfl
      · rfl
    have hR_form :
        cB.formL L (Fin.append a b) Fin.elim0 (z ∘ Fin.natAdd k) (t ∘ Fin.natAdd cA.m) =
          (fibreCode cY).formL L b Fin.elim0 (z ∘ Fin.natAdd k) (t ∘ Fin.natAdd cX.m) := by
      change ((fibreCode cY).form.relabel _).valueL L _ = _
      rw [formCode_relabel_valueL]
      congr 1
      funext u
      rcases u with (i | i) | (i | j)
      · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_right]
      · exact i.elim0
      · rfl
      · rfl
    rw [hL_form, hR_form]
    change (((cX.prod cY).form.relabel _).relabel _).valueL L _ = _
    rw [formCode_relabel_valueL, formCode_relabel_valueL, hbase z t]
    change (cX.prod cY).formL L Fin.elim0 Fin.elim0 (Fin.append (Fin.append a b) z ∘ shuffle n k m l) t = _
    rw [vfCode_prod_formL_eq]
    congr 1
    · change cX.form.valueL L _ = (cX.form.relabel _).valueL L _
      rw [formCode_relabel_valueL]
      refine congrArg (cX.form.valueL L) ?_
      refine (?_ : _ = _).trans (hcompL z t)
      funext u; rcases u with (i | i) | (i | j)
      · exact i.elim0
      · exact i.elim0
      · rfl
      · rfl
    · change cY.form.valueL L _ = (cY.form.relabel _).valueL L _
      rw [formCode_relabel_valueL]
      refine congrArg (cY.form.valueL L) ?_
      refine (?_ : _ = _).trans (hcompR z t)
      funext u; rcases u with (i | i) | (i | j)
      · exact i.elim0
      · exact i.elim0
      · rfl
      · rfl
  rw [hvol_eq, volL_prod cA cB hcA hcB]
  congr 1
  · exact relabelParams_vol (fibreCode cX) (Sum.map (Fin.castAdd m) id) L (Fin.append a b) Fin.elim0
      a Fin.elim0 (funext fun u => by
        rcases u with i | j
        · simp [PointedLocalField.assign, mixedAssign, Fin.append_left]
        · exact j.elim0)
  · exact relabelParams_vol (fibreCode cY) (Sum.map (Fin.natAdd n) id) L (Fin.append a b) Fin.elim0
      b Fin.elim0 (funext fun u => by
        rcases u with i | j
        · simp [PointedLocalField.assign, mixedAssign, Fin.append_right]
        · exact j.elim0)

private theorem fibreCode_smulObj_volL {n k d : ℕ} (cX : VFCode 0 0 (n + k))
    (cU : VFCode 0 0 d) (hcX : cX.IsQF) (hcU : cU.IsQF)
    (L : PointedLocalField) (a : Fin n → L.carrier) :
    (fibreCode (pullVFCode (finCongr (Nat.add_assoc n k d)) (cX.prod cU))).volL L a Fin.elim0 =
      (fibreCode cX).volL L a Fin.elim0 * cU.volL L Fin.elim0 Fin.elim0 := by
  let cB : VFCode n 0 d := relabelParams cU (Sum.elim Fin.elim0 Fin.elim0)
  have hcA : (fibreCode cX).IsQF := fibreCode_isQF cX hcX
  have hcB : cB.IsQF := relabelParams_qf hcU _
  have hbase (z : Fin (k + d) → L.carrier) (t : Fin (cX.m + cU.m) → L.RV) :
      ((fibreCode (pullVFCode (finCongr (Nat.add_assoc n k d)) (cX.prod cU))).assignL L a Fin.elim0 z t ∘
          fibreVars n (k + d) (pullVFCode (finCongr (Nat.add_assoc n k d)) (cX.prod cU)).m) ∘
        Sum.map id (Sum.map (finCongr (Nat.add_assoc n k d)) id) =
      (cX.prod cU).assignL L Fin.elim0 Fin.elim0 (Fin.append a z ∘ finCongr (Nat.add_assoc n k d)) t :=
    fibreCode_pullVFCode_assignL (finCongr (Nat.add_assoc n k d)) (cX.prod cU) L a z t
  have hleft (z : Fin (k + d) → L.carrier) :
      (Fin.append a z ∘ finCongr (Nat.add_assoc n k d)) ∘ Fin.castAdd d =
        Fin.append a (z ∘ Fin.castAdd d) := by
    funext i
    refine Fin.addCases (fun r => ?_) (fun r => ?_) i
    · have hidx : finCongr (Nat.add_assoc n k d) (Fin.castAdd d (Fin.castAdd k r)) =
          Fin.castAdd (k + d) r := Fin.ext rfl
      simp only [Function.comp_apply, hidx, Fin.append_left]
    · have hidx : finCongr (Nat.add_assoc n k d) (Fin.castAdd d (Fin.natAdd n r)) =
          Fin.natAdd n (Fin.castAdd d r) := Fin.ext rfl
      simp only [Function.comp_apply, hidx, Fin.append_right]
  have hright (z : Fin (k + d) → L.carrier) :
      (Fin.append a z ∘ finCongr (Nat.add_assoc n k d)) ∘ Fin.natAdd (n + k) =
        z ∘ Fin.natAdd k := by
    funext i
    have hidx : finCongr (Nat.add_assoc n k d) (Fin.natAdd (n + k) i) =
        Fin.natAdd n (Fin.natAdd k i) := Fin.ext (by simp [Nat.add_assoc])
    simp only [Function.comp_apply, hidx, Fin.append_right]
  have hcompL (z : Fin (k + d) → L.carrier) (t : Fin (cX.m + cU.m) → L.RV) :
      (cX.prod cU).assignL L Fin.elim0 Fin.elim0 (Fin.append a z ∘ finCongr (Nat.add_assoc n k d)) t ∘
        Sum.map id (Sum.map (Fin.castAdd d) (Fin.castAdd cU.m)) =
      (fibreCode cX).assignL L a Fin.elim0 (z ∘ Fin.castAdd d) (t ∘ Fin.castAdd cU.m) ∘
        fibreVars n k cX.m := by
    rw [fibreCode_assignL_comp]
    funext u
    rcases u with (i | i) | (i | j)
    · exact i.elim0
    · exact i.elim0
    · exact congrArg Sum.inl (congrFun (hleft z) i)
    · rfl
  have hcompR (z : Fin (k + d) → L.carrier) (t : Fin (cX.m + cU.m) → L.RV) :
      (cX.prod cU).assignL L Fin.elim0 Fin.elim0 (Fin.append a z ∘ finCongr (Nat.add_assoc n k d)) t ∘
        Sum.map id (Sum.map (Fin.natAdd (n + k)) (Fin.natAdd cX.m)) =
      cU.assignL L Fin.elim0 Fin.elim0 (z ∘ Fin.natAdd k) (t ∘ Fin.natAdd cX.m) := by
    funext u
    rcases u with (i | i) | (i | j)
    · exact i.elim0
    · exact i.elim0
    · exact congrArg Sum.inl (congrFun (hright z) i)
    · rfl
  have hvol_eq :
      (fibreCode (pullVFCode (finCongr (Nat.add_assoc n k d)) (cX.prod cU))).volL L a Fin.elim0 =
        ((fibreCode cX).prod cB).volL L a Fin.elim0 := by
    unfold VFCode.volL
    refine tsum_congr fun t => ?_
    have hset : (fibreCode (pullVFCode (finCongr (Nat.add_assoc n k d)) (cX.prod cU))).fibreL L a Fin.elim0 t =
        ((fibreCode cX).prod cB).fibreL L a Fin.elim0 t := by
      ext z
      change Holds L.pt (((cX.prod cU).dom.relabel _).relabel _) _ ↔
        Holds L.pt ((fibreCode cX).dom.relabel _ ⊓ cB.dom.relabel _) _
      rw [holds_relabel', holds_relabel', hbase z t]
      change Holds L.pt (cX.dom.relabel _ ⊓ cU.dom.relabel _) _ ↔ _
      rw [Holds, Formula.realize_inf, Holds, Formula.realize_inf]
      refine and_congr ?_ ?_
      · change Holds L.pt (cX.dom.relabel _) _ ↔ Holds L.pt ((cX.dom.relabel _).relabel _) _
        rw [holds_relabel', holds_relabel', holds_relabel']
        refine (congrArg (Holds L.pt cX.dom) ?_).to_iff
        have hrhs :
            (((fibreCode cX).prod cB).assignL L a Fin.elim0 z t ∘
                Sum.map id (Sum.map (Fin.castAdd d) (Fin.castAdd cB.m))) ∘ fibreVars n k cX.m =
            (fibreCode cX).assignL L a Fin.elim0 (z ∘ Fin.castAdd d) (t ∘ Fin.castAdd cU.m) ∘
              fibreVars n k cX.m := by
          funext u
          rcases u with (i | i) | (i | j)
          · exact i.elim0
          · exact i.elim0
          · refine Fin.addCases (fun r => ?_) (fun r => ?_) i <;>
              simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, fibreVars]
          · rfl
        exact (hcompL z t).trans hrhs.symm
      · change Holds L.pt (cU.dom.relabel _) _ ↔ Holds L.pt ((cU.dom.relabel _).relabel _) _
        rw [holds_relabel', holds_relabel', holds_relabel']
        refine (congrArg (Holds L.pt cU.dom) ?_).to_iff
        refine (hcompR z t).trans ?_
        funext u
        rcases u with (i | i) | (i | j)
        · exact i.elim0
        · exact i.elim0
        · rfl
        · rfl
    rw [hset]
    refine lintegral_congr fun z => congrArg (qpowQ L.carrier) ?_
    rw [vfCode_prod_formL_eq]
    have hR_form :
        cB.formL L a Fin.elim0 (z ∘ Fin.natAdd k) (t ∘ Fin.natAdd (fibreCode cX).m) =
          cU.formL L Fin.elim0 Fin.elim0 (z ∘ Fin.natAdd k) (t ∘ Fin.natAdd cX.m) := by
      change (cU.form.relabel _).valueL L _ = _
      rw [formCode_relabel_valueL]
      congr 1
      funext u; rcases u with (i | i) | (i | j)
      · exact i.elim0
      · exact i.elim0
      · rfl
      · rfl
    rw [hR_form]
    change (((cX.prod cU).form.relabel _).relabel _).valueL L _ = _
    rw [formCode_relabel_valueL, formCode_relabel_valueL, hbase z t]
    change (cX.prod cU).formL L Fin.elim0 Fin.elim0 (Fin.append a z ∘ finCongr (Nat.add_assoc n k d)) t = _
    rw [vfCode_prod_formL_eq]
    congr 1
    · change cX.form.valueL L _ = (cX.form.relabel _).valueL L _
      rw [formCode_relabel_valueL]
      refine congrArg (cX.form.valueL L) ?_
      refine (?_ : _ = _).trans (hcompL z t)
      funext u; rcases u with (i | i) | (i | j)
      · exact i.elim0
      · exact i.elim0
      · rfl
      · rfl
    · refine congrArg (cU.form.valueL L) ?_
      refine (?_ : _ = _).trans (hcompR z t)
      funext u; rcases u with (i | i) | (i | j)
      · exact i.elim0
      · exact i.elim0
      · rfl
      · rfl
  rw [hvol_eq, volL_prod (fibreCode cX) cB hcA hcB]
  congr 1
  exact relabelParams_vol cU (Sum.elim Fin.elim0 Fin.elim0) L a Fin.elim0 Fin.elim0 Fin.elim0
    (funext fun u => by rcases u with i | i <;> exact i.elim0)

end CodeOps

section RepLocalOps

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

omit [CharZero (VF M)] in
private theorem pullVFCode_realizes_permObj {k₁ k₂ : ℕ} (σ : Fin k₁ ≃ Fin k₂)
    (X : DiamondCategory.VFObject (S.base : Set M) k₁) (c : VFCode 0 0 k₁)
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    (pullVFCode σ c).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc (Bounded.permObj σ X)) := by
  refine ⟨hcX.arity, ?_, ?_⟩
  · intro x t
    refine (hcX.dom (x ∘ σ) t).trans ?_
    refine (congrArg (Holds ϖ c.dom) ?_).to_iff.trans
      (holds_relabel' ϖ c.dom (Sum.map id (Sum.map σ id)) _).symm
    funext u; rcases u with (i | i) | (i | j) <;> rfl
  · intro w
    let wX : (Corollary727.forgetMVF S.toGammaGroundContext hc X).domain :=
      ⟨(w.val.1 ∘ σ, w.val.2), w.property⟩
    obtain ⟨γ, hγ, hform⟩ := hcX.form wX
    refine ⟨γ, fun j => ?_, hform⟩
    obtain ⟨t, ht, hγj⟩ := hγ j
    refine ⟨t, fun t' ht' => ?_, hγj⟩
    refine (holds_relabel' ϖ (c.form.pres j).graph
      (Sum.map (Sum.map id (Sum.map σ id)) id) _).trans ?_
    refine (congrArg (Holds ϖ (c.form.pres j).graph) ?_).to_iff.trans (ht t' ht')
    funext u; rcases u with ((i | i) | (i | j)) | i <;> rfl

omit [CharZero (VF M)] in
private theorem pullVFCode_realizes_pullObj {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂)
    (hsurj : Function.Surjective f) (X : DiamondCategory.VFObject (S.base : Set M) k₁)
    (c : VFCode 0 0 k₁)
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    (pullVFCode f c).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc
        (Bounded.pullObj (fourierSetting hc S).C.model00 hc (fourierSetting hc S).C.uncountable
          (fourierSetting hc S).C.saturated modelValued_compatible f hsurj X)) := by
  refine ⟨hcX.arity, ?_, ?_⟩
  · intro x t
    refine (hcX.dom (x ∘ f) t).trans ?_
    refine (congrArg (Holds ϖ c.dom) ?_).to_iff.trans
      (holds_relabel' ϖ c.dom (Sum.map id (Sum.map f id)) _).symm
    funext u; rcases u with (i | i) | (i | j) <;> rfl
  · intro w
    let wX : (Corollary727.forgetMVF S.toGammaGroundContext hc X).domain :=
      ⟨(w.val.1 ∘ f, w.val.2), w.property⟩
    obtain ⟨γ, hγ, hform⟩ := hcX.form wX
    refine ⟨γ, fun j => ?_, hform⟩
    obtain ⟨t, ht, hγj⟩ := hγ j
    refine ⟨t, fun t' ht' => ?_, hγj⟩
    refine (holds_relabel' ϖ (c.form.pres j).graph
      (Sum.map (Sum.map id (Sum.map f id)) id) _).trans ?_
    refine (congrArg (Holds ϖ (c.form.pres j).graph) ?_).to_iff.trans (ht t' ht')
    funext u; rcases u with ((i | i) | (i | j)) | i <;> rfl

omit [CharZero (VF M)] in
private theorem prodVFCode_realizes {k₁ k₂ : ℕ}
    (X : DiamondCategory.VFObject (S.base : Set M) k₁)
    (Y : DiamondCategory.VFObject (S.base : Set M) k₂)
    (cX : VFCode 0 0 k₁) (cY : VFCode 0 0 k₂)
    (hcX : cX.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc X))
    (hcY : cY.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc Y)) :
    (cX.prod cY).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc
        (DiamondProduct.VFObject.product hc X Y)) := by
  have hAr : X.labels = cX.m := hcX.arity
  have hBr : Y.labels = cY.m := hcY.arity
  have hPr : (DiamondProduct.VFObject.product hc X Y).labels = (cX.prod cY).m :=
    congrArg₂ (· + ·) hAr hBr
  refine ⟨hPr, ?_, ?_⟩
  · intro x t
    change (x, t ∘ Fin.cast hPr) ∈ (mixedProductDomain X.carrier Y.carrier).carrier ↔ _
    rw [mem_mixedProductDomain]
    have hl : (t ∘ Fin.cast hPr) ∘ Fin.castAdd Y.labels =
        (t ∘ Fin.castAdd cY.m) ∘ Fin.cast hAr := funext fun i => rfl
    have hr : (t ∘ Fin.cast hPr) ∘ Fin.natAdd X.labels =
        (t ∘ Fin.natAdd cX.m) ∘ Fin.cast hBr := funext fun i => congrArg t (Fin.ext (by simp [hAr]))
    rw [hl, hr]
    change _ ↔ Holds ϖ (cX.dom.relabel _ ⊓ cY.dom.relabel _) _
    rw [Holds, Formula.realize_inf]
    refine and_congr ?_ ?_
    · refine (hcX.dom (x ∘ Fin.castAdd k₂) (t ∘ Fin.castAdd cY.m)).trans ?_
      refine (congrArg (Holds ϖ cX.dom) ?_).to_iff.trans (holds_relabel' ϖ cX.dom _ _).symm
      funext u; rcases u with (i | i) | (i | j) <;> rfl
    · refine (hcY.dom (x ∘ Fin.natAdd k₁) (t ∘ Fin.natAdd cX.m)).trans ?_
      refine (congrArg (Holds ϖ cY.dom) ?_).to_iff.trans (holds_relabel' ϖ cY.dom _ _).symm
      funext u; rcases u with (i | i) | (i | j) <;> rfl
  · intro w
    have hw_mem : w.val ∈ (mixedProductDomain X.carrier Y.carrier).carrier := w.property
    have hmem := (mem_mixedProductDomain X.carrier Y.carrier w.val).mp hw_mem
    let wX : (Corollary727.forgetMVF S.toGammaGroundContext hc X).domain :=
      ⟨(w.val.1 ∘ Fin.castAdd k₂, w.val.2 ∘ Fin.castAdd Y.labels), hmem.1⟩
    let wY : (Corollary727.forgetMVF S.toGammaGroundContext hc Y).domain :=
      ⟨(w.val.1 ∘ Fin.natAdd k₁, w.val.2 ∘ Fin.natAdd X.labels), hmem.2⟩
    obtain ⟨γX, hγX, hformX⟩ := hcX.form wX
    obtain ⟨γY, hγY, hformY⟩ := hcY.form wY
    refine ⟨Fin.append γX γY, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · obtain ⟨t, ht, hγi⟩ := hγX i
        have hpres : (cX.prod cY).form.pres (Fin.castAdd (FormCode.relabel _ cY.form).r i) =
            (cX.form.pres i).relabel (Sum.map id (Sum.map (Fin.castAdd k₂) (Fin.castAdd cY.m))) :=
          Fin.append_left _ _ i
        refine ⟨t, fun t' ht' => ?_, ?_⟩
        · rw [hpres]
          change Holds ϖ ((cX.form.pres i).graph.relabel _) _ ↔ _
          rw [holds_relabel']
          refine (congrArg (Holds ϖ (cX.form.pres i).graph) ?_).to_iff.trans (ht t' ht')
          funext u
          rcases u with ((u | u) | (u | u)) | u
          · exact u.elim0
          · exact u.elim0
          · rfl
          · exact congrArg (fun a : DiamondIntegral.Section2.RVInfinity M => a.val)
              (congrArg w.val.2 (Fin.ext rfl))
          · rfl
        · rw [hpres]
          simpa only [Fin.append_left, PresCode.relabel] using hγi
      · obtain ⟨t, ht, hγi⟩ := hγY i
        have hpres : (cX.prod cY).form.pres (Fin.natAdd (FormCode.relabel _ cX.form).r i) =
            (cY.form.pres i).relabel (Sum.map id (Sum.map (Fin.natAdd k₁) (Fin.natAdd cX.m))) :=
          Fin.append_right _ _ i
        refine ⟨t, fun t' ht' => ?_, ?_⟩
        · rw [hpres]
          change Holds ϖ ((cY.form.pres i).graph.relabel _) _ ↔ _
          rw [holds_relabel']
          refine (congrArg (Holds ϖ (cY.form.pres i).graph) ?_).to_iff.trans (ht t' ht')
          funext u
          rcases u with ((u | u) | (u | u)) | u
          · exact u.elim0
          · exact u.elim0
          · rfl
          · exact congrArg (fun a : DiamondIntegral.Section2.RVInfinity M => a.val)
              (congrArg w.val.2 (Fin.ext (by simp [hAr])))
          · rfl
        · rw [hpres]
          simpa only [Fin.append_right, PresCode.relabel] using hγi
    · have hprod_val :
          DiamondIntegral.Section3.gammaGroundFormValue
              (Corollary727.forgetMVF S.toGammaGroundContext hc
                (DiamondProduct.VFObject.product hc X Y)).form w =
            DiamondIntegral.Section3.gammaGroundFormValue
                (Corollary727.forgetMVF S.toGammaGroundContext hc X).form wX *
              DiamondIntegral.Section3.gammaGroundFormValue
                (Corollary727.forgetMVF S.toGammaGroundContext hc Y).form wY :=
        DiamondProduct.productForm_value hc X Y w.val.1 w.val.2 hw_mem
      rw [hprod_val, hformX, hformY]
      change _ = ∏ j : Fin (cX.form.r + cY.form.r), Fin.append γX γY j
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]

include hU hS in
/-- `repLocal` of `pullRep c hsurj Sf R` is `a ↦ repLocal R L (a ∘ c)` for `p_L` large. -/
theorem repLocal_pullRep {k n : ℕ} (c : Fin k → Fin n) (hsurj : Function.Surjective c)
    (R : Bounded.Rep (M := M) (S.base : Set M) k) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
      repLocal hc ϖ hU S hS (FourierSection4.Bdd.pullRep c hsurj (fourierSetting hc S) R) L a =
        repLocal hc ϖ hU S hS R L (a ∘ c) := by
  have hhom : ∀ X : Bounded.HomRep (M := M) (S.base : Set M) k,
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
        homLocal hc ϖ hU S hS (FourierSection4.Bdd.pullHom c hsurj (fourierSetting hc S) X) L a =
          homLocal hc ϖ hU S hS X L (a ∘ c) := by
    intro X
    let cX := codeOf hc ϖ hU S hS X.2
    let hcX := codeOf_spec hc ϖ hU S hS X.2
    let cP := pullVFCode (FourierSection4.Bdd.liftC c X.1) cX
    obtain ⟨N, hN⟩ := fibre_volL_code_indep hc ϖ hU S hS
      (FourierSection4.Bdd.pullHom c hsurj (fourierSetting hc S) X).2
      (codeOf hc ϖ hU S hS (FourierSection4.Bdd.pullHom c hsurj (fourierSetting hc S) X).2)
      cP (codeOf_spec hc ϖ hU S hS _).1 (pullVFCode_isQF _ hcX.1)
      (codeOf_spec hc ϖ hU S hS _).2
      (pullVFCode_realizes_pullObj hc ϖ S (FourierSection4.Bdd.liftC c X.1)
        (FourierSection4.Bdd.liftC_surjective c hsurj X.1) X.2 cX hcX.2)
    refine ⟨N, fun L hL a => ?_⟩
    unfold homLocal
    rw [hN L hL a]
    change qInvSqrt L.carrier ^ X.1 *
        ((fibreCode (pullVFCode (FourierSection4.Bdd.liftC c X.1) cX)).volL L a Fin.elim0).toReal = _
    rw [fibreCode_pullVFCode_liftC_volL]
  have hlist : ∀ L₀ : List (Bounded.HomRep (M := M) (S.base : Set M) k),
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
        ((L₀.map (FourierSection4.Bdd.pullHom c hsurj (fourierSetting hc S))).map
            fun Y => homLocal hc ϖ hU S hS Y L a).sum =
          (L₀.map fun X => homLocal hc ϖ hU S hS X L (a ∘ c)).sum := by
    intro L₀
    induction L₀ with
    | nil => exact ⟨0, fun _ _ _ => rfl⟩
    | cons X L₀ ih =>
      obtain ⟨N₁, hN₁⟩ := hhom X
      obtain ⟨N₂, hN₂⟩ := ih
      refine ⟨max N₁ N₂, fun L hL a => ?_⟩
      simp only [List.map_cons, List.sum_cons]
      rw [hN₁ L ((le_max_left _ _).trans_lt hL) a, hN₂ L ((le_max_right _ _).trans_lt hL) a]
  obtain ⟨N₁, hN₁⟩ := hlist R.pos
  obtain ⟨N₂, hN₂⟩ := hlist R.neg
  refine ⟨max N₁ N₂, fun L hL a => ?_⟩
  unfold repLocal FourierSection4.Bdd.pullRep
  rw [hN₁ L ((le_max_left _ _).trans_lt hL) a, hN₂ L ((le_max_right _ _).trans_lt hL) a]

include hU hS in
/-- `repLocal` of `prodRep Sf R R'` is `(a, b) ↦ repLocal R L a * repLocal R' L b` for `p_L` large. -/
theorem repLocal_prodRep {n m : ℕ}
    (R : Bounded.Rep (M := M) (S.base : Set M) n)
    (R' : Bounded.Rep (M := M) (S.base : Set M) m) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (a : Fin n → L.carrier) (b : Fin m → L.carrier),
        repLocal hc ϖ hU S hS (prodRep (fourierSetting hc S) R R') L (Fin.append a b) =
          repLocal hc ϖ hU S hS R L a * repLocal hc ϖ hU S hS R' L b := by
  have hhom : ∀ (X : Bounded.HomRep (M := M) (S.base : Set M) n)
      (Y : Bounded.HomRep (M := M) (S.base : Set M) m),
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
        ∀ (a : Fin n → L.carrier) (b : Fin m → L.carrier),
          homLocal hc ϖ hU S hS (prodHom (fourierSetting hc S) X Y) L (Fin.append a b) =
            homLocal hc ϖ hU S hS X L a * homLocal hc ϖ hU S hS Y L b := by
    intro X Y
    let cX := codeOf hc ϖ hU S hS X.2
    let cY := codeOf hc ϖ hU S hS Y.2
    let hcX := codeOf_spec hc ϖ hU S hS X.2
    let hcY := codeOf_spec hc ϖ hU S hS Y.2
    let cP := pullVFCode (shuffle n X.1 m Y.1) (cX.prod cY)
    obtain ⟨N, hN⟩ := fibre_volL_code_indep hc ϖ hU S hS
      (prodHom (fourierSetting hc S) X Y).2
      (codeOf hc ϖ hU S hS (prodHom (fourierSetting hc S) X Y).2) cP
      (codeOf_spec hc ϖ hU S hS _).1 (pullVFCode_isQF _ (VFCode.prod_isQF hcX.1 hcY.1))
      (codeOf_spec hc ϖ hU S hS _).2
      (pullVFCode_realizes_permObj hc ϖ S _ _ _ (prodVFCode_realizes hc ϖ S X.2 Y.2 cX cY hcX.2 hcY.2))
    refine ⟨N, fun L hL a b => ?_⟩
    unfold homLocal
    rw [hN L hL (Fin.append a b), fibreCode_prodObj_volL cX cY hcX.1 hcY.1 L a b,
      ENNReal.toReal_mul]
    change qInvSqrt L.carrier ^ (X.1 + Y.1) * _ = _
    rw [pow_add]
    ring
  have hlist : ∀ (L₁ : List (Bounded.HomRep (M := M) (S.base : Set M) n))
      (L₂ : List (Bounded.HomRep (M := M) (S.base : Set M) m)),
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
        ∀ (a : Fin n → L.carrier) (b : Fin m → L.carrier),
          ((prodList (fourierSetting hc S) L₁ L₂).map
              fun Z => homLocal hc ϖ hU S hS Z L (Fin.append a b)).sum =
            (L₁.map fun X => homLocal hc ϖ hU S hS X L a).sum *
              (L₂.map fun Y => homLocal hc ϖ hU S hS Y L b).sum := by
    intro L₁ L₂
    induction L₁ with
    | nil => exact ⟨0, fun _ _ _ _ => by simp [prodList]⟩
    | cons X L₁ ih₁ =>
      obtain ⟨N₁, hN₁⟩ := ih₁
      have hrow : ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
          ∀ (a : Fin n → L.carrier) (b : Fin m → L.carrier),
            ((L₂.map fun Y => prodHom (fourierSetting hc S) X Y).map
                fun Z => homLocal hc ϖ hU S hS Z L (Fin.append a b)).sum =
              homLocal hc ϖ hU S hS X L a * (L₂.map fun Y => homLocal hc ϖ hU S hS Y L b).sum := by
        clear N₁ hN₁
        induction L₂ with
        | nil => exact ⟨0, fun _ _ _ _ => by simp⟩
        | cons Y L₂ ih₂ =>
          obtain ⟨M₁, hM₁⟩ := hhom X Y
          obtain ⟨M₂, hM₂⟩ := ih₂
          refine ⟨max M₁ M₂, fun L hL a b => ?_⟩
          simp only [List.map_cons, List.sum_cons]
          rw [hM₁ L ((le_max_left _ _).trans_lt hL) a b,
            hM₂ L ((le_max_right _ _).trans_lt hL) a b, mul_add]
      obtain ⟨N₂, hN₂⟩ := hrow
      refine ⟨max N₁ N₂, fun L hL a b => ?_⟩
      have he : prodList (fourierSetting hc S) (X :: L₁) L₂ =
          L₂.map (fun Y => prodHom (fourierSetting hc S) X Y) ++
            prodList (fourierSetting hc S) L₁ L₂ := by simp [prodList]
      rw [he, List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_mul,
        hN₂ L ((le_max_right _ _).trans_lt hL) a b,
        hN₁ L ((le_max_left _ _).trans_lt hL) a b]
  obtain ⟨Npp, hpp⟩ := hlist R.pos R'.pos
  obtain ⟨Nnn, hnn⟩ := hlist R.neg R'.neg
  obtain ⟨Npn, hpn⟩ := hlist R.pos R'.neg
  obtain ⟨Nnp, hnp⟩ := hlist R.neg R'.pos
  refine ⟨max (max Npp Nnn) (max Npn Nnp), fun L hL a b => ?_⟩
  unfold repLocal prodRep
  simp only [List.map_append, List.sum_append]
  rw [hpp L (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hL) a b,
    hnn L (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hL) a b,
    hpn L (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL) a b,
    hnp L (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL) a b]
  ring

include hU hS in
private theorem repLocal_smulObj {n d : ℕ}
    (U : DiamondCategory.VFObject (S.base : Set M) d)
    (cU : VFCode 0 0 d) (hcU_qf : cU.IsQF)
    (hcU_real : cU.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc U))
    (R : Bounded.Rep (M := M) (S.base : Set M) n) :
    (Quotient.mk _ (smulRep (fourierSetting hc S) U R) : (fourierSetting hc S).Fun n) =
      smulFun (fourierSetting hc S)
        (Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M) (Bounded.cls hc U))
        (Quotient.mk _ R) ∧
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
      repLocal hc ϖ hU S hS (smulRep (fourierSetting hc S) U R) L a =
        (qInvSqrt L.carrier ^ d * (cU.volL L Fin.elim0 Fin.elim0).toReal) *
          repLocal hc ϖ hU S hS R L a := by
  let Sf := fourierSetting hc S
  let f : Sf.Fun n := Quotient.mk _ R
  let cL₀ : PointedLocalField → ℝ := fun L =>
    qInvSqrt L.carrier ^ d * (cU.volL L Fin.elim0 Fin.elim0).toReal
  refine ⟨?_, ?_⟩
  · refine Setting.Fun.ext fun a => ?_
    change Setting.Fun.value Sf _ a = Setting.Fun.value Sf ((_ : KR Sf) • f) a
    rw [smul_value]
    exact smulRep_value Sf U R a
  · have hhom : ∀ X : Bounded.HomRep (M := M) (S.base : Set M) n,
        ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
          homLocal hc ϖ hU S hS (smulHom Sf U X) L a = cL₀ L * homLocal hc ϖ hU S hS X L a := by
      intro X
      let cX := codeOf hc ϖ hU S hS X.2
      let hcX := codeOf_spec hc ϖ hU S hS X.2
      let cS := pullVFCode (finCongr (Nat.add_assoc n X.1 d)) (cX.prod cU)
      obtain ⟨N, hN⟩ := fibre_volL_code_indep hc ϖ hU S hS
        (smulHom Sf U X).2 (codeOf hc ϖ hU S hS (smulHom Sf U X).2) cS
        (codeOf_spec hc ϖ hU S hS _).1 (pullVFCode_isQF _ (VFCode.prod_isQF hcX.1 hcU_qf))
        (codeOf_spec hc ϖ hU S hS _).2
        (pullVFCode_realizes_permObj hc ϖ S _ _ _
          (prodVFCode_realizes hc ϖ S X.2 U cX cU hcX.2 hcU_real))
      refine ⟨N, fun L hL a => ?_⟩
      unfold homLocal
      rw [hN L hL a, fibreCode_smulObj_volL cX cU hcX.1 hcU_qf L a, ENNReal.toReal_mul]
      change qInvSqrt L.carrier ^ (X.1 + d) * _ = _
      rw [pow_add]
      dsimp only [cL₀]
      ring
    have hlist : ∀ L₀ : List (Bounded.HomRep (M := M) (S.base : Set M) n),
        ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
          ((L₀.map (smulHom Sf U)).map fun Y => homLocal hc ϖ hU S hS Y L a).sum =
            cL₀ L * (L₀.map fun X => homLocal hc ϖ hU S hS X L a).sum := by
      intro L₀
      induction L₀ with
      | nil => exact ⟨0, fun _ _ _ => by simp⟩
      | cons X L₀ ih =>
        obtain ⟨N₁, hN₁⟩ := hhom X
        obtain ⟨N₂, hN₂⟩ := ih
        refine ⟨max N₁ N₂, fun L hL a => ?_⟩
        simp only [List.map_cons, List.sum_cons]
        rw [hN₁ L ((le_max_left _ _).trans_lt hL) a,
          hN₂ L ((le_max_right _ _).trans_lt hL) a, mul_add]
    obtain ⟨N₁, hN₁⟩ := hlist R.pos
    obtain ⟨N₂, hN₂⟩ := hlist R.neg
    refine ⟨max N₁ N₂, fun L hL a => ?_⟩
    unfold repLocal smulRep
    rw [hN₁ L ((le_max_left _ _).trans_lt hL) a,
      hN₂ L ((le_max_right _ _).trans_lt hL) a, mul_sub]

include hU hS in
/-- Scalar multiplication by `𝐪 = qS Sf` specializes to multiplication by `q_L^{1/2}`
for `p_L` large, uniformly in `a ∈ L^n` (without needing `hhens`). -/
theorem repLocal_smul_q {n : ℕ}
    (R R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (hR' : (Quotient.mk _ R' : (fourierSetting hc S).Fun n) =
      smulFun (fourierSetting hc S) (qS (fourierSetting hc S)) (Quotient.mk _ R)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
      repLocal hc ϖ hU S hS R' L a =
        ((L.q : ℕ) : ℝ) ^ (1 / 2 : ℝ) * repLocal hc ϖ hU S hS R L a := by
  let U := Bounded.closedDiscObject hc (Bounded.gammaNamed_one hc (S.base : Set M))
  have hO_real : codeO.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc U) := by
    have h := codeO_realizes hc S ϖ
    exact ⟨rfl, h.dom, fun _ => ⟨Fin.elim0, fun j => j.elim0,
      (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩
  obtain ⟨hmk, N₁, hN₁⟩ := repLocal_smulObj hc ϖ hU S hS U codeO codeO_isQF hO_real R
  obtain ⟨N₂, hN₂⟩ := repLocal_eq_of_mk_eq hc ϖ hU S hS R' (smulRep (fourierSetting hc S) U R)
    (hR'.trans hmk.symm)
  refine ⟨max N₁ N₂, fun L hL a => ?_⟩
  rw [hN₂ L ((le_max_right _ _).trans_lt hL) a, hN₁ L ((le_max_left _ _).trans_lt hL) a]
  congr 1
  have hO_vol : codeO.volL L Fin.elim0 Fin.elim0 = (L.q : ℝ≥0∞) := by
    have h := codeOM_volL L
    rw [volL_prod codeO codeM codeO_isQF codeM_isQF, codeM_volL, mul_one] at h
    exact h
  have hqpos : (0 : ℝ) < (L.q : ℕ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  rw [pow_one, hO_vol, ENNReal.toReal_natCast, qInvSqrt]
  change ((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((L.q : ℕ) : ℝ) = ((L.q : ℕ) : ℝ) ^ (1 / 2 : ℝ)
  calc ((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((L.q : ℕ) : ℝ)
      = ((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((L.q : ℕ) : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = ((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hqpos _ _).symm
    _ = ((L.q : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by norm_num

include hU hS hhens in
/-- Scalar multiplication of a function by `c ∈ KRC_{𝕊_ϖ}` specializes to multiplication by `sp(c)`
for `p_L` large, uniformly in `a ∈ L^n`. -/
theorem repLocal_smul {n : ℕ} (c : KRC hc (S.base : Set M)) (cL : PointedLocalField → ℝ)
    (hcL : sp hc ϖ hU S hS hhens c = ↑cL)
    (R R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (hR' : (Quotient.mk _ R' : (fourierSetting hc S).Fun n) =
      smulFun (fourierSetting hc S) c (Quotient.mk _ R)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
      repLocal hc ϖ hU S hS R' L a = cL L * repLocal hc ϖ hU S hS R L a := by
  let Sf := fourierSetting hc S
  let f : Sf.Fun n := Quotient.mk _ R
  -- First prove existence of some `(cL₀, R₀)` for every `c` by induction on `AddSubgroup.closure`.
  have hex : ∀ x : KD hc (S.base : Set M),
      ∃ (cL₀ : PointedLocalField → ℝ) (R₀ : Bounded.Rep (M := M) (S.base : Set M) n),
        sp hc ϖ hU S hS hhens (Bounded.toKRC hc (ModelValueGroup M) _ x) = ↑cL₀ ∧
        (Quotient.mk _ R₀ : Sf.Fun n) =
          smulFun Sf (Bounded.toKRC hc (ModelValueGroup M) _ x) f ∧
        ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
          repLocal hc ϖ hU S hS R₀ L a = cL₀ L * repLocal hc ϖ hU S hS R L a := by
    intro x
    have hx := Bounded.mem_closure_classSet hc (ModelValueGroup M) x
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨d, U, rfl⟩ := hy
      let cU := codeOf hc ϖ hU S hS U
      let hcU := codeOf_spec hc ϖ hU S hS U
      let cL₀ : PointedLocalField → ℝ := fun L =>
        qInvSqrt L.carrier ^ d * (cU.volL L Fin.elim0 Fin.elim0).toReal
      obtain ⟨hmk, N, hN⟩ := repLocal_smulObj hc ϖ hU S hS U cU hcU.1 hcU.2 R
      exact ⟨cL₀, smulRep Sf U R, (sp_cls hc ϖ hU S hS hhens U cU hcU.1 hcU.2).2, hmk, N, hN⟩
    | zero =>
      refine ⟨0, Bounded.Rep.zero, by rw [map_zero, map_zero]; rfl, ?_,
        ⟨0, fun L _ a => by rw [repLocal_zero]; simp⟩⟩
      change (0 : Sf.Fun n) = (Bounded.toKRC hc (ModelValueGroup M) _ 0 : KR Sf) • f
      rw [map_zero, zero_smul]
    | add y z _ _ ihy ihz =>
      obtain ⟨cL₁, R₁, hsp₁, hmk₁, N₁, hN₁⟩ := ihy
      obtain ⟨cL₂, R₂, hsp₂, hmk₂, N₂, hN₂⟩ := ihz
      refine ⟨cL₁ + cL₂, R₁.add R₂, ?_, ?_, ⟨max N₁ N₂, fun L hL a => ?_⟩⟩
      · rw [map_add, map_add, hsp₁, hsp₂]; rfl
      · let f₁ : Sf.Fun n := Quotient.mk _ R₁
        let f₂ : Sf.Fun n := Quotient.mk _ R₂
        change f₁ + f₂ = (Bounded.toKRC hc (ModelValueGroup M) _ (y + z) : KR Sf) • f
        rw [map_add, add_smul]
        exact congrArg₂ (· + ·) hmk₁ hmk₂
      · rw [repLocal_add, hN₁ L ((le_max_left _ _).trans_lt hL) a,
          hN₂ L ((le_max_right _ _).trans_lt hL) a, Pi.add_apply, add_mul]
    | neg y _ ihy =>
      obtain ⟨cL₁, R₁, hsp₁, hmk₁, N₁, hN₁⟩ := ihy
      refine ⟨-cL₁, R₁.opp, ?_, ?_, ⟨N₁, fun L hL a => ?_⟩⟩
      · rw [map_neg, map_neg, hsp₁]; rfl
      · let f₁ : Sf.Fun n := Quotient.mk _ R₁
        change -f₁ = (Bounded.toKRC hc (ModelValueGroup M) _ (-y) : KR Sf) • f
        rw [map_neg, neg_smul]
        exact congrArg Neg.neg hmk₁
      · rw [repLocal_opp, hN₁ L hL a, Pi.neg_apply, neg_mul]
  obtain ⟨x, rfl⟩ := Bounded.dehom_surjective _ c
  obtain ⟨cL₀, R₀, hsp₀, hmk₀, N₀, hN₀⟩ := hex x
  obtain ⟨N₁, hN₁⟩ := repLocal_eq_of_mk_eq hc ϖ hU S hS R' R₀ (hR'.trans hmk₀.symm)
  have hcEq : (↑cL₀ : Filter.Germ largeP ℝ) = ↑cL := hsp₀.symm.trans hcL
  obtain ⟨N₂, hN₂⟩ := (eventually_largeP_iff _).mp (Filter.Germ.coe_eq.mp hcEq)
  refine ⟨max N₀ (max N₁ N₂), fun L hL a => ?_⟩
  rw [hN₁ L ((le_max_left _ _).trans (le_max_right _ _) |>.trans_lt hL) a,
    hN₀ L ((le_max_left _ _).trans_lt hL) a,
    hN₂ L ((le_max_right _ _).trans (le_max_right _ _) |>.trans_lt hL)]

/-- The standard 1-term representative of `𝟙_𝔐` (`mmFun`). -/
def mmRep : Bounded.Rep (M := M) (S.base : Set M) 1 :=
  ⟨[⟨0, Bounded.maxObj hc (S.base : Set M)⟩], []⟩

/-- The standard 1-term representative of `𝟙_𝒪` (`ooFun`). -/
def ooRep : Bounded.Rep (M := M) (S.base : Set M) 1 :=
  ⟨[⟨0, Bounded.intObj hc (S.base : Set M)⟩], []⟩

omit [CharZero (VF M)] in
theorem mk_mmRep :
    (Quotient.mk _ (mmRep hc S) : (fourierSetting hc S).Fun 1) = mmFun (fourierSetting hc S) := rfl

omit [CharZero (VF M)] in
theorem mk_ooRep :
    (Quotient.mk _ (ooRep hc S) : (fourierSetting hc S).Fun 1) = ooFun (fourierSetting hc S) := rfl

private def myCodeM : VFCode 0 0 1 :=
  ⟨0, ∼(PtTerm.le (PtTerm.rv (Term.var (Sum.inr (Sum.inl 0)))) PtTerm.rvOne), FormCode.zero⟩

private def myCodeO : VFCode 0 0 1 :=
  ⟨0, PtTerm.le PtTerm.rvOne (PtTerm.rv (Term.var (Sum.inr (Sum.inl 0)))), FormCode.zero⟩

private theorem myCodeM_isQF : myCodeM.IsQF :=
  ⟨(BoundedFormula.IsAtomic.rel _ _).isQF.not, fun j => j.elim0⟩

private theorem myCodeO_isQF : myCodeO.IsQF :=
  ⟨(BoundedFormula.IsAtomic.rel _ _).isQF, fun j => j.elim0⟩

private theorem fibreCode_myCodeM_volL (L : PointedLocalField) (d : L.carrier) :
    (fibreCode (p := 1) (k := 0) myCodeM).volL L ![d] Fin.elim0 =
      if d ∈ maxIdeal L.carrier then 1 else 0 := by
  let cF : VFCode 1 0 0 := fibreCode (p := 1) (k := 0) myCodeM
  let t0 : Fin cF.m → L.RV := Fin.elim0
  unfold VFCode.volL
  rw [tsum_eq_single t0 (fun t ht => (ht (funext fun i => i.elim0)).elim)]
  have hform : ∀ x : Fin 0 → L.carrier, cF.formL L ![d] Fin.elim0 x t0 = 0 := by
    intro x
    change (∑ j : Fin 0, (cF.form.pres j).valueL L (cF.assignL L ![d] Fin.elim0 x t0)) = 0
    exact Finset.sum_of_isEmpty _
  have hq : qpowQ L.carrier 0 = 1 := (qpowQ_coe_int (L := L.carrier) 0).trans qpow_zero
  simp only [cF, hform, hq, setLIntegral_one]
  have hmem : ∀ x : Fin 0 → L.carrier,
      x ∈ cF.fibreL L ![d] Fin.elim0 t0 ↔ d ∈ maxIdeal L.carrier := by
    intro x
    change Holds L.pt (myCodeM.dom.relabel (fibreVars 1 0 0)) _ ↔ _
    rw [holds_relabel']
    have he : (cF.assignL L ![d] Fin.elim0 x t0) ∘ fibreVars 1 0 0 =
        myCodeM.assignL L Fin.elim0 Fin.elim0 ![d] Fin.elim0 := by
      funext u
      rcases u with (i | i) | (i | j)
      · exact i.elim0
      · exact i.elim0
      · rw [Fin.eq_zero i]; rfl
      · exact j.elim0
    rw [he]
    change ¬ Holds L.pt (PtTerm.le (PtTerm.rv (Term.var (Sum.inr (Sum.inl 0)))) PtTerm.rvOne)
        (myCodeM.assignL L Fin.elim0 Fin.elim0 ![d] Fin.elim0) ↔ _
    rw [holds_ptLe]
    have hL : ((PtTerm.rv (Term.var (Sum.inr (Sum.inl 0))) : LRVpt.Term _).realize
        (M := Pointed L.K L.pt) (myCodeM.assignL L Fin.elim0 Fin.elim0 ![d] Fin.elim0) : L.K) =
        Sum.inr (rvL L.carrier d) :=
      (Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed L.K L.pt)
        (f := Sum.inl Fn.rvMap) (t := Term.var (Sum.inr (Sum.inl 0)))
        (v := myCodeM.assignL L Fin.elim0 Fin.elim0 ![d] Fin.elim0)).trans
        (ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) d)
    have hR : ((PtTerm.rvOne : LRVpt.Term _).realize (M := Pointed L.K L.pt)
        (myCodeM.assignL L Fin.elim0 Fin.elim0 ![d] Fin.elim0) : L.K) = Sum.inr (some 1) :=
      (realize_const_local L Fn.rvOne _).trans (ACVFQE.Models.ConcreteValued.rvOne_eq (vL L.carrier))
    rw [hL, hR, ACVFQE.Models.ConcreteValued.le_inr, _root_.RVCalc.vrv_rv,
      ACVFQE.Models.ConcreteValued.value_one, not_le]
    rfl
  by_cases hd : d ∈ maxIdeal L.carrier
  · simp only [hd, ↓reduceIte]
    have hset : cF.fibreL L ![d] Fin.elim0 t0 = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x => (hmem x).mpr hd
    rw [hset, haarPi_univ_zero]
  · simp only [hd, ↓reduceIte]
    have hset : cF.fibreL L ![d] Fin.elim0 t0 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => hd ((hmem x).mp hx)
    rw [hset, measure_empty]

private theorem fibreCode_myCodeO_volL (L : PointedLocalField) (d : L.carrier) :
    (fibreCode (p := 1) (k := 0) myCodeO).volL L ![d] Fin.elim0 =
      if d ∈ integers L.carrier then 1 else 0 := by
  let cF : VFCode 1 0 0 := fibreCode (p := 1) (k := 0) myCodeO
  let t0 : Fin cF.m → L.RV := Fin.elim0
  unfold VFCode.volL
  rw [tsum_eq_single t0 (fun t ht => (ht (funext fun i => i.elim0)).elim)]
  have hform : ∀ x : Fin 0 → L.carrier, cF.formL L ![d] Fin.elim0 x t0 = 0 := by
    intro x
    change (∑ j : Fin 0, (cF.form.pres j).valueL L (cF.assignL L ![d] Fin.elim0 x t0)) = 0
    exact Finset.sum_of_isEmpty _
  have hq : qpowQ L.carrier 0 = 1 := (qpowQ_coe_int (L := L.carrier) 0).trans qpow_zero
  simp only [cF, hform, hq, setLIntegral_one]
  have hmem : ∀ x : Fin 0 → L.carrier,
      x ∈ cF.fibreL L ![d] Fin.elim0 t0 ↔ d ∈ integers L.carrier := by
    intro x
    change Holds L.pt (myCodeO.dom.relabel (fibreVars 1 0 0)) _ ↔ _
    rw [holds_relabel']
    have he : (cF.assignL L ![d] Fin.elim0 x t0) ∘ fibreVars 1 0 0 =
        myCodeO.assignL L Fin.elim0 Fin.elim0 ![d] Fin.elim0 := by
      funext u
      rcases u with (i | i) | (i | j)
      · exact i.elim0
      · exact i.elim0
      · rw [Fin.eq_zero i]; rfl
      · exact j.elim0
    rw [he]
    change Holds L.pt (PtTerm.le PtTerm.rvOne (PtTerm.rv (Term.var (Sum.inr (Sum.inl 0)))))
        (myCodeO.assignL L Fin.elim0 Fin.elim0 ![d] Fin.elim0) ↔ _
    rw [holds_ptLe]
    have hL : ((PtTerm.rvOne : LRVpt.Term _).realize (M := Pointed L.K L.pt)
        (myCodeO.assignL L Fin.elim0 Fin.elim0 ![d] Fin.elim0) : L.K) = Sum.inr (some 1) :=
      (realize_const_local L Fn.rvOne _).trans (ACVFQE.Models.ConcreteValued.rvOne_eq (vL L.carrier))
    have hR : ((PtTerm.rv (Term.var (Sum.inr (Sum.inl 0))) : LRVpt.Term _).realize
        (M := Pointed L.K L.pt) (myCodeO.assignL L Fin.elim0 Fin.elim0 ![d] Fin.elim0) : L.K) =
        Sum.inr (rvL L.carrier d) :=
      (Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed L.K L.pt)
        (f := Sum.inl Fn.rvMap) (t := Term.var (Sum.inr (Sum.inl 0)))
        (v := myCodeO.assignL L Fin.elim0 Fin.elim0 ![d] Fin.elim0)).trans
        (ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) d)
    rw [hL, hR, ACVFQE.Models.ConcreteValued.le_inr, _root_.RVCalc.vrv_rv,
      ACVFQE.Models.ConcreteValued.value_one]
    rfl
  by_cases hd : d ∈ integers L.carrier
  · simp only [hd, ↓reduceIte]
    have hset : cF.fibreL L ![d] Fin.elim0 t0 = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x => (hmem x).mpr hd
    rw [hset, haarPi_univ_zero]
  · simp only [hd, ↓reduceIte]
    have hset : cF.fibreL L ![d] Fin.elim0 t0 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => hd ((hmem x).mp hx)
    rw [hset, measure_empty]

include hU hS in
theorem repLocal_mmRep :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ d : L.carrier,
      repLocal hc ϖ hU S hS (mmRep hc S) L ![d] = if d ∈ maxIdeal L.carrier then 1 else 0 := by
  have hM_real : myCodeM.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc (Bounded.maxObj hc (S.base : Set M))) := by
    refine ⟨rfl, fun x t => ?_, fun _ => ⟨Fin.elim0, fun j => j.elim0,
      (show (∏ j : Fin 0, Fin.elim0 j : Gamma M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩
    refine (objM_mem hc S (x, t)).trans ?_
    let s : (Fin 0 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0) → M :=
      Sum.elim noParams (Sum.elim (fun i => (x i).val) (fun j => (t j).val))
    change (1 : Gamma M).val < vfValue (x 0) ↔
      Holds ϖ (∼(PtTerm.le (PtTerm.rv (Term.var (Sum.inr (Sum.inl 0)))) PtTerm.rvOne)) s
    rw [holds_not', holds_ptLe]
    have hL : ((PtTerm.rv (Term.var (Sum.inr (Sum.inl 0))) :
          LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0))).realize (M := Pointed M ϖ) s : M) =
        (DiamondIntegral.Section2.rv M (x 0)).val :=
      Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed M ϖ)
        (f := Sum.inl Fn.rvMap) (t := Term.var (Sum.inr (Sum.inl 0))) (v := s)
    have hR : ((PtTerm.rvOne : LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0))).realize
        (M := Pointed M ϖ) s : M) = (1 : DiamondIntegral.Section2.RVInfinity M).val := by
      rw [RVOperations.one_val]
      change Structure.funMap (L := LRV) (M := M) Fn.rvOne _ = iRVOne
      exact congrArg (Structure.funMap (L := LRV) (M := M) Fn.rvOne)
        (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))
    rw [hL, hR]
    change (1 : Gamma M).val < vfValue (x 0) ↔
      ¬ iLe (M := M) (DiamondIntegral.Section2.rv M (x 0)).val
        (1 : DiamondIntegral.Section2.RVInfinity M).val
    rw [← Values.vrv_le_iff, RVOperations.vrv_one, Values.gamma_val_one, not_le]
    rfl
  obtain ⟨N, hN⟩ := fibre_volL_code_indep hc ϖ hU S hS
    (n := 1) (k := 0) (Bounded.maxObj hc (S.base : Set M))
    (codeOf hc ϖ hU S hS (Bounded.maxObj hc (S.base : Set M))) myCodeM
    (codeOf_spec hc ϖ hU S hS _).1 myCodeM_isQF (codeOf_spec hc ϖ hU S hS _).2 hM_real
  refine ⟨N, fun L hL d => ?_⟩
  simp only [repLocal, mmRep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, sub_zero, homLocal, pow_zero, one_mul]
  rw [hN L hL ![d], fibreCode_myCodeM_volL]
  split_ifs <;> simp

include hU hS in
theorem repLocal_ooRep :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ d : L.carrier,
      repLocal hc ϖ hU S hS (ooRep hc S) L ![d] = if d ∈ integers L.carrier then 1 else 0 := by
  have hO_real : myCodeO.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc (Bounded.intObj hc (S.base : Set M))) := by
    refine ⟨rfl, fun x t => ?_, fun _ => ⟨Fin.elim0, fun j => j.elim0,
      (show (∏ j : Fin 0, Fin.elim0 j : Gamma M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩
    refine (objO_mem hc S (x, t)).trans ?_
    let s : (Fin 0 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0) → M :=
      Sum.elim noParams (Sum.elim (fun i => (x i).val) (fun j => (t j).val))
    change (1 : Gamma M).val ≤ vfValue (x 0) ↔
      Holds ϖ (PtTerm.le PtTerm.rvOne (PtTerm.rv (Term.var (Sum.inr (Sum.inl 0))))) s
    rw [holds_ptLe]
    have hL : ((PtTerm.rvOne : LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0))).realize
        (M := Pointed M ϖ) s : M) = (1 : DiamondIntegral.Section2.RVInfinity M).val := by
      rw [RVOperations.one_val]
      change Structure.funMap (L := LRV) (M := M) Fn.rvOne _ = iRVOne
      exact congrArg (Structure.funMap (L := LRV) (M := M) Fn.rvOne)
        (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))
    have hR : ((PtTerm.rv (Term.var (Sum.inr (Sum.inl 0))) :
          LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0))).realize (M := Pointed M ϖ) s : M) =
        (DiamondIntegral.Section2.rv M (x 0)).val :=
      Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed M ϖ)
        (f := Sum.inl Fn.rvMap) (t := Term.var (Sum.inr (Sum.inl 0))) (v := s)
    rw [hL, hR]
    change (1 : Gamma M).val ≤ vfValue (x 0) ↔
      iLe (M := M) (1 : DiamondIntegral.Section2.RVInfinity M).val
        (DiamondIntegral.Section2.rv M (x 0)).val
    rw [← Values.vrv_le_iff, RVOperations.vrv_one, Values.gamma_val_one]
    rfl
  obtain ⟨N, hN⟩ := fibre_volL_code_indep hc ϖ hU S hS
    (n := 1) (k := 0) (Bounded.intObj hc (S.base : Set M))
    (codeOf hc ϖ hU S hS (Bounded.intObj hc (S.base : Set M))) myCodeO
    (codeOf_spec hc ϖ hU S hS _).1 myCodeO_isQF (codeOf_spec hc ϖ hU S hS _).2 hO_real
  refine ⟨N, fun L hL d => ?_⟩
  simp only [repLocal, ooRep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, sub_zero, homLocal, pow_zero, one_mul]
  rw [hN L hL ![d], fibreCode_myCodeO_volL]
  split_ifs <;> simp

end RepLocalOps

/-! ### Shear codes and `repLocal_unary_one_one` (without `hhens`) -/

private theorem holds_subst' {K α β : Type} [LRV.Structure K] (p : K)
    (φ : LRVpt.Formula α) (f : α → LRVpt.Term β) (s : β → K) :
    Holds p (φ.subst f) s ↔ Holds p φ (fun a => (f a).realize (M := Pointed K p) s) := by
  change Formula.Realize (M := Pointed K p) (BoundedFormula.subst φ f) s ↔ _
  rw [Formula.Realize, BoundedFormula.realize_subst]
  rfl

private theorem isQF_subst {α β : Type} {n : ℕ} {φ : LRVpt.BoundedFormula α n}
    (hφ : φ.IsQF) (f : α → LRVpt.Term β) : (φ.subst f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel R _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private def vfSubTerm {α : Type} (t₁ t₂ : LRVpt.Term α) : LRVpt.Term α :=
  Functions.apply₂ (L := LRVpt) (Sum.inl Fn.vfAdd) t₁
    (Functions.apply₁ (L := LRVpt) (Sum.inl Fn.vfNeg) t₂)

private theorem vfSubTerm_realize_M {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (ϖ : M)
    (v : α → M) (t₁ t₂ : LRVpt.Term α) (x₁ x₂ : VF M)
    (h1 : t₁.realize (M := Pointed M ϖ) v = x₁.val)
    (h2 : t₂.realize (M := Pointed M ϖ) v = x₂.val) :
    (vfSubTerm t₁ t₂).realize (M := Pointed M ϖ) v = (x₁ - x₂).val := by
  refine (Term.realize_functions_apply₂ (L := LRVpt) (M := Pointed M ϖ)
    (f := Sum.inl Fn.vfAdd) (t₁ := t₁) (t₂ := Functions.apply₁ (L := LRVpt) (Sum.inl Fn.vfNeg) t₂)
    (v := v)).trans ?_
  have hneg : (Functions.apply₁ (L := LRVpt) (Sum.inl Fn.vfNeg) t₂).realize (M := Pointed M ϖ) v =
      (-x₂ : VF M).val := by
    refine (Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed M ϖ)
      (f := Sum.inl Fn.vfNeg) (t := t₂) (v := v)).trans ?_
    change iVFNeg (t₂.realize (M := Pointed M ϖ) v) = iVFNeg x₂.val
    rw [h2]
  change iVFAdd (t₁.realize (M := Pointed M ϖ) v)
    ((Functions.apply₁ (L := LRVpt) (Sum.inl Fn.vfNeg) t₂).realize (M := Pointed M ϖ) v) = _
  rw [h1, hneg]
  change (x₁ + -x₂ : VF M).val = (x₁ - x₂).val
  rw [sub_eq_add_neg]

private theorem vfSubTerm_realize_L {α : Type} (L : PointedLocalField)
    (v : α → L.K) (t₁ t₂ : LRVpt.Term α) (x₁ x₂ : L.carrier)
    (h1 : t₁.realize (M := Pointed L.K L.pt) v = Sum.inl x₁)
    (h2 : t₂.realize (M := Pointed L.K L.pt) v = Sum.inl x₂) :
    (vfSubTerm t₁ t₂).realize (M := Pointed L.K L.pt) v = Sum.inl (x₁ - x₂) := by
  refine (Term.realize_functions_apply₂ (L := LRVpt) (M := Pointed L.K L.pt)
    (f := Sum.inl Fn.vfAdd) (t₁ := t₁) (t₂ := Functions.apply₁ (L := LRVpt) (Sum.inl Fn.vfNeg) t₂)
    (v := v)).trans ?_
  have hneg : (Functions.apply₁ (L := LRVpt) (Sum.inl Fn.vfNeg) t₂).realize (M := Pointed L.K L.pt) v =
      Sum.inl (-x₂) := by
    refine (Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed L.K L.pt)
      (f := Sum.inl Fn.vfNeg) (t := t₂) (v := v)).trans ?_
    change iVFNeg (t₂.realize (M := Pointed L.K L.pt) v) = Sum.inl (-x₂)
    rw [h2]
    exact ACVFQE.Models.ConcreteValued.vfNeg_eq (vL L.carrier) x₂
  change iVFAdd (t₁.realize (M := Pointed L.K L.pt) v)
    ((Functions.apply₁ (L := LRVpt) (Sum.inl Fn.vfNeg) t₂).realize (M := Pointed L.K L.pt) v) = _
  rw [h1, hneg, ACVFQE.Models.ConcreteValued.vfAdd_eq (vL L.carrier) x₁ (-x₂), sub_eq_add_neg]

private def shearSub {N k m : ℕ} (i j : Fin N) :
    (Fin 0 ⊕ Fin 0) ⊕ (Fin (N + k) ⊕ Fin m) →
      LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ (Fin (N + k) ⊕ Fin m))
  | Sum.inl p => Term.var (Sum.inl p)
  | Sum.inr (Sum.inl l) =>
    if l = Fin.castAdd k i then
      vfSubTerm (Term.var (Sum.inr (Sum.inl (Fin.castAdd k i))))
        (Term.var (Sum.inr (Sum.inl (Fin.castAdd k j))))
    else Term.var (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr r) => Term.var (Sum.inr (Sum.inr r))

private def shearPresCode {N k m : ℕ} (i j : Fin N)
    (τ : PresCode ((Fin 0 ⊕ Fin 0) ⊕ (Fin (N + k) ⊕ Fin m))) :
    PresCode ((Fin 0 ⊕ Fin 0) ⊕ (Fin (N + k) ⊕ Fin m)) where
  n := τ.n
  pos := τ.pos
  graph := τ.graph.subst
    (Sum.elim (fun a => (shearSub i j a).relabel Sum.inl) (fun t => Term.var (Sum.inr t)))

private def shearFormCode {N k m : ℕ} (i j : Fin N)
    (ω : FormCode ((Fin 0 ⊕ Fin 0) ⊕ (Fin (N + k) ⊕ Fin m))) :
    FormCode ((Fin 0 ⊕ Fin 0) ⊕ (Fin (N + k) ⊕ Fin m)) where
  r := ω.r
  pres s := shearPresCode i j (ω.pres s)

private def shearVFCode {N k : ℕ} (i j : Fin N) (c : VFCode 0 0 (N + k)) : VFCode 0 0 (N + k) where
  m := c.m
  dom := c.dom.subst (shearSub i j)
  form := shearFormCode i j c.form

private theorem shearVFCode_isQF {N k : ℕ} (i j : Fin N) {c : VFCode 0 0 (N + k)}
    (hcq : c.IsQF) : (shearVFCode i j c).IsQF :=
  ⟨isQF_subst hcq.1 _, fun s => isQF_subst (hcq.2 s) _⟩

private theorem shearSub_realize_M {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (ϖ : M)
    {N k m : ℕ} (i j : Fin N) (x : Fin (N + k) → VF M) (t : Fin m → DiamondIntegral.Section2.RVInfinity M) :
    (fun u => (shearSub (k := k) (m := m) i j u).realize (M := Pointed M ϖ)
        (Sum.elim (noParams (K := M)) (SpecialTransformations.Section4.mixedValues (x, t)))) =
      Sum.elim (noParams (K := M))
        (SpecialTransformations.Section4.mixedValues (Function.update x (Fin.castAdd k i)
          (x (Fin.castAdd k i) - x (Fin.castAdd k j)), t)) := by
  funext u
  rcases u with p | (l | r)
  · rfl
  · simp only [shearSub]
    by_cases hl : l = Fin.castAdd k i
    · subst hl
      simp only [↓reduceIte]
      refine (vfSubTerm_realize_M ϖ _ _ _ (x (Fin.castAdd k i)) (x (Fin.castAdd k j)) rfl rfl).trans ?_
      simp [SpecialTransformations.Section4.mixedValues, vfValues, Function.update_self]
    · simp only [hl, ↓reduceIte]
      change (x l).val = (Function.update x (Fin.castAdd k i) _ l).val
      rw [Function.update_of_ne hl]
  · rfl

private theorem shearSub_realize_L {N k m : ℕ} (i j : Fin N) (L : PointedLocalField)
    (y : Fin N → L.carrier) (z : Fin k → L.carrier) (t : Fin m → L.RV) :
    (fun u => (shearSub (k := k) (m := m) i j u).realize (M := Pointed L.K L.pt)
        (Sum.elim (L.assign Fin.elim0 Fin.elim0) (L.assign (Fin.append y z) t))) =
      Sum.elim (L.assign Fin.elim0 Fin.elim0)
        (L.assign (Fin.append (Function.update y i (y i - y j)) z) t) := by
  funext u
  rcases u with p | (l | r)
  · rfl
  · simp only [shearSub]
    by_cases hl : l = Fin.castAdd k i
    · subst hl
      simp only [↓reduceIte]
      have h1 : (Term.var (Sum.inr (Sum.inl (Fin.castAdd k i))) :
            LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ (Fin (N + k) ⊕ Fin m))).realize (M := Pointed L.K L.pt)
            (Sum.elim (L.assign Fin.elim0 Fin.elim0) (L.assign (Fin.append y z) t)) =
          Sum.inl (y i) := by
        simp [PointedLocalField.assign, mixedAssign, Fin.append_left]
      have h2 : (Term.var (Sum.inr (Sum.inl (Fin.castAdd k j))) :
            LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ (Fin (N + k) ⊕ Fin m))).realize (M := Pointed L.K L.pt)
            (Sum.elim (L.assign Fin.elim0 Fin.elim0) (L.assign (Fin.append y z) t)) =
          Sum.inl (y j) := by
        simp [PointedLocalField.assign, mixedAssign, Fin.append_left]
      refine (vfSubTerm_realize_L L _ _ _ (y i) (y j) h1 h2).trans ?_
      simp [PointedLocalField.assign, mixedAssign, Fin.append_left, Function.update_self]
    · simp only [hl, ↓reduceIte]
      change Sum.inl (Fin.append y z l) =
        Sum.inl (Fin.append (Function.update y i (y i - y j)) z l)
      congr 1
      revert hl
      refine Fin.addCases (fun a hl => ?_) (fun b _ => ?_) l
      · have ha : a ≠ i := fun h => hl (by rw [h])
        simp [Fin.append_left, Function.update_of_ne ha]
      · simp [Fin.append_right]
  · rfl

private theorem fibreCode_shearVFCode_volL {N k : ℕ} (i j : Fin N) (c : VFCode 0 0 (N + k))
    (L : PointedLocalField) (y : Fin N → L.carrier) :
    (fibreCode (shearVFCode i j c)).volL L y Fin.elim0 =
      (fibreCode c).volL L (Function.update y i (y i - y j)) Fin.elim0 := by
  let y' : Fin N → L.carrier := Function.update y i (y i - y j)
  change (fibreCode (shearVFCode i j c)).volL L y Fin.elim0 = (fibreCode c).volL L y' Fin.elim0
  unfold VFCode.volL
  refine tsum_congr fun t => ?_
  have hass (z : Fin k → L.carrier) :
      (fun u => (shearSub (k := k) (m := c.m) i j u).realize (M := Pointed L.K L.pt)
          ((fibreCode (shearVFCode i j c)).assignL L y Fin.elim0 z t ∘ fibreVars N k c.m)) =
        (fibreCode c).assignL L y' Fin.elim0 z t ∘ fibreVars N k c.m := by
    have h1 : (fibreCode (shearVFCode i j c)).assignL L y Fin.elim0 z t ∘ fibreVars N k c.m =
        Sum.elim (L.assign Fin.elim0 Fin.elim0) (L.assign (Fin.append y z) t) :=
      fibreCode_assignL_comp (shearVFCode i j c) L y z t
    have h2 : (fibreCode c).assignL L y' Fin.elim0 z t ∘ fibreVars N k c.m =
        Sum.elim (L.assign Fin.elim0 Fin.elim0) (L.assign (Fin.append y' z) t) :=
      fibreCode_assignL_comp c L y' z t
    rw [h2, ← shearSub_realize_L i j L y z t]
    exact congrArg (fun (s : _ → L.K) => fun u => (shearSub (k := k) (m := c.m) i j u).realize
      (M := Pointed L.K L.pt) s) h1
  have hset : (fibreCode (shearVFCode i j c)).fibreL L y Fin.elim0 t =
      (fibreCode c).fibreL L y' Fin.elim0 t := by
    ext z
    change Holds L.pt (Formula.relabel (fibreVars N k c.m) (c.dom.subst (shearSub i j))) _ ↔
      Holds L.pt (Formula.relabel (fibreVars N k c.m) c.dom) _
    rw [holds_relabel', holds_relabel', holds_subst']
    exact (congrArg (Holds L.pt c.dom) (hass z)).to_iff
  rw [hset]
  refine lintegral_congr fun z => congrArg (qpowQ L.carrier) ?_
  change ((shearFormCode i j c.form).relabel (fibreVars N k c.m)).valueL L _ =
    (c.form.relabel (fibreVars N k c.m)).valueL L _
  rw [formCode_relabel_valueL, formCode_relabel_valueL]
  unfold FormCode.valueL shearFormCode
  refine Finset.sum_congr rfl fun s _ => ?_
  have hH : ∀ u : RVLUnit L.carrier,
      (shearPresCode i j (c.form.pres s)).HoldsL L
          ((fibreCode (shearVFCode i j c)).assignL L y Fin.elim0 z t ∘ fibreVars N k c.m) u ↔
        (c.form.pres s).HoldsL L ((fibreCode c).assignL L y' Fin.elim0 z t ∘ fibreVars N k c.m) u := by
    intro u
    unfold PresCode.HoldsL shearPresCode
    dsimp only
    rw [holds_subst']
    refine (congrArg (Holds L.pt (c.form.pres s).graph) ?_).to_iff
    funext w
    rcases w with a | b
    · simp only [Sum.elim_inl, Term.realize_relabel]
      exact congrFun (hass z) a
    · rfl
  unfold PresCode.valueL
  by_cases h : ∃! u : RVLUnit L.carrier,
      (c.form.pres s).HoldsL L ((fibreCode c).assignL L y' Fin.elim0 z t ∘ fibreVars N k c.m) u
  · have h' : ∃! u : RVLUnit L.carrier,
        (shearPresCode i j (c.form.pres s)).HoldsL L
          ((fibreCode (shearVFCode i j c)).assignL L y Fin.elim0 z t ∘ fibreVars N k c.m) u :=
      (existsUnique_congr hH).mpr h
    simp only [h', h, ↓reduceDIte]
    have hch : h'.choose = h.choose := h.choose_spec.2 h'.choose ((hH _).mp h'.choose_spec.1)
    rw [hch]
    rfl
  · have h' : ¬ ∃! u : RVLUnit L.carrier,
        (shearPresCode i j (c.form.pres s)).HoldsL L
          ((fibreCode (shearVFCode i j c)).assignL L y Fin.elim0 z t ∘ fibreVars N k c.m) u :=
      fun h' => h ((existsUnique_congr hH).mp h')
    simp only [h', h, ↓reduceDIte]

section UnaryLocal

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

private theorem shearVFCode_realizes_unary {N k : ℕ} (i j : Fin N) (hij : j ≠ i)
    (U : DiamondCategory.VFObject (S.base : Set M) (N + k)) (c : VFCode 0 0 (N + k))
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc U)) :
    (shearVFCode i j c).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc
        (((fourierSetting hc S).unaryTransport i j hij 1 1 one_ne_zero
          (fourierSetting hc S).one_mem_base (fourierSetting hc S).one_mem_base).push k U)) := by
  let Sf := fourierSetting hc S
  let U' := (Sf.unaryTransport i j hij 1 1 one_ne_zero Sf.one_mem_base Sf.one_mem_base).push k U
  let x' : (Fin (N + k) → VF M) → (Fin (N + k) → VF M) := fun x =>
    Function.update x (Fin.castAdd k i) (x (Fin.castAdd k i) - x (Fin.castAdd k j))
  have hx'_eq : ∀ x : Fin (N + k) → VF M,
      Function.update x (Fin.castAdd k i)
          ((1 : VF M)⁻¹ * (x (Fin.castAdd k i) - 1 * x (Fin.castAdd k j))) = x' x := by
    intro x
    simp only [x', inv_one, one_mul]
  have hmem : ∀ (x : Fin (N + k) → VF M) (t : Fin U.labels → DiamondIntegral.Section2.RVInfinity M),
      (x, t) ∈ U'.carrier.carrier ↔ (x' x, t) ∈ U.carrier.carrier := by
    intro x t
    have h := Bounded.mem_unaryTarget (Fin.castAdd k i) (Fin.castAdd k j) (Bounded.castAdd_ne i j hij k)
      (1 : VF M) 1 one_ne_zero U Sf.one_mem_base Sf.one_mem_base
      (finiteValue (1 : VF M) one_ne_zero) (Sf.value_named 1 one_ne_zero Sf.one_mem_base) rfl x t
    rwa [hx'_eq x] at h
  refine ⟨hcX.arity, ?_, ?_⟩
  · intro x t
    refine (hmem x (t ∘ Fin.cast hcX.arity)).trans ?_
    refine (hcX.dom (x' x) t).trans ?_
    change Holds ϖ c.dom _ ↔ Holds ϖ (c.dom.subst (shearSub i j)) _
    rw [holds_subst']
    exact (congrArg (Holds ϖ c.dom) (shearSub_realize_M ϖ i j x t).symm).to_iff
  · intro w
    have hw' : (x' w.val.1, w.val.2) ∈ U.carrier.carrier := (hmem w.val.1 w.val.2).mp w.property
    let wU : (Corollary727.forgetMVF S.toGammaGroundContext hc U).domain :=
      ⟨(x' w.val.1, w.val.2), hw'⟩
    let U_raw := Bounded.unaryTarget (Fin.castAdd k i) (Fin.castAdd k j)
      (Bounded.castAdd_ne i j hij k) (1 : VF M) 1 one_ne_zero U Sf.one_mem_base Sf.one_mem_base
      (finiteValue (1 : VF M) one_ne_zero) (Sf.value_named 1 one_ne_zero Sf.one_mem_base) rfl
      (ModelValueGroup M) Sf.C.model00 hc Sf.C.uncountable Sf.C.saturated modelValued_compatible
      Sf.C.small Sf.nontrivialGamma
    have hform_eq :
        DiamondIntegral.Section3.gammaGroundFormValue
            (Corollary727.forgetMVF S.toGammaGroundContext hc U').form w =
          DiamondIntegral.Section3.gammaGroundFormValue
            (Corollary727.forgetMVF S.toGammaGroundContext hc U).form wU := by
      have h1 := Bounded.unaryTarget_form' (Fin.castAdd k i) (Fin.castAdd k j)
        (Bounded.castAdd_ne i j hij k) (1 : VF M) 1 one_ne_zero U Sf.one_mem_base Sf.one_mem_base
        (finiteValue (1 : VF M) one_ne_zero) (Sf.value_named 1 one_ne_zero Sf.one_mem_base) rfl
        (ModelValueGroup M) Sf.C.model00 hc Sf.C.uncountable Sf.C.saturated modelValued_compatible
        Sf.C.small Sf.nontrivialGamma w.val.1 w.val.2 w.property
      have h2 : DiamondIntegral.Section3.gammaGroundFormValue
            (Corollary727.forgetMVF S.toGammaGroundContext hc U').form w =
          gammaMapValue U_raw.form ⟨(w.val.1, w.val.2), w.property⟩ *
            finiteValue (1 : VF M) one_ne_zero :=
        Bounded.scaleObj_form hc (Sf.value_named 1 one_ne_zero Sf.one_mem_base) U_raw
          (w.val.1, w.val.2) w.property
      refine h2.trans ?_
      rw [h1, div_mul_cancel]
      exact congrArg (gammaMapValue U.form) (Subtype.ext (Prod.ext (hx'_eq w.val.1) rfl))
    obtain ⟨γ, hγ, hform⟩ := hcX.form wU
    refine ⟨γ, fun s => ?_, hform_eq.trans hform⟩
    obtain ⟨tv, htv, hγs⟩ := hγ s
    refine ⟨tv, fun t' ht' => ?_, hγs⟩
    change Holds ϖ ((c.form.pres s).graph.subst _) _ ↔ t' = tv
    rw [holds_subst']
    refine (congrArg (Holds ϖ (c.form.pres s).graph) ?_).to_iff.trans (htv t' ht')
    funext u
    rcases u with a | b
    · simp only [Sum.elim_inl, Term.realize_relabel]
      exact congrFun (shearSub_realize_M ϖ i j w.val.1 (w.val.2 ∘ Fin.cast hcX.arity.symm)) a
    · rfl

include hU hS in
/-- `repLocal` of `Setting.Fun.unary Sf i j hij 1 1` (shear `y ↦ y[i := y i - y j]`),
proved directly via `shearVFCode` and `fibre_volL_code_indep` without needing `hhens`. -/
theorem repLocal_unary_one_one {N : ℕ} (i j : Fin N) (hij : j ≠ i)
    (R R' : Bounded.Rep (M := M) (S.base : Set M) N)
    (hR' : (Quotient.mk _ R' : (fourierSetting hc S).Fun N) =
      Setting.Fun.unary (fourierSetting hc S) i j hij 1 1 one_ne_zero
        (fourierSetting hc S).one_mem_base (fourierSetting hc S).one_mem_base (Quotient.mk _ R)) :
    ∃ B : ℕ, ∀ L : PointedLocalField, B < L.p → ∀ y : Fin N → L.carrier,
      repLocal hc ϖ hU S hS R' L y = repLocal hc ϖ hU S hS R L (Function.update y i (y i - y j)) := by
  let Sf := fourierSetting hc S
  let T : Bounded.Transport (M := M) (S.base : Set M) N :=
    Sf.unaryTransport i j hij 1 1 one_ne_zero Sf.one_mem_base Sf.one_mem_base
  let R_u := Bounded.Rep.push T R
  have hmk_u : (Quotient.mk _ R_u : Sf.Fun N) =
      Setting.Fun.unary Sf i j hij 1 1 one_ne_zero Sf.one_mem_base Sf.one_mem_base (Quotient.mk _ R) :=
    rfl
  obtain ⟨B₁, hB₁⟩ := repLocal_eq_of_mk_eq hc ϖ hU S hS R' R_u (hR'.trans hmk_u.symm)
  have hhom : ∀ X : Bounded.HomRep (M := M) (S.base : Set M) N,
      ∃ B : ℕ, ∀ L : PointedLocalField, B < L.p → ∀ y : Fin N → L.carrier,
        homLocal hc ϖ hU S hS ⟨X.1, T.push X.1 X.2⟩ L y =
          homLocal hc ϖ hU S hS X L (Function.update y i (y i - y j)) := by
    intro X
    let cX := codeOf hc ϖ hU S hS X.2
    let hcX := codeOf_spec hc ϖ hU S hS X.2
    let cS := shearVFCode i j cX
    obtain ⟨B, hB⟩ := fibre_volL_code_indep hc ϖ hU S hS
      (T.push X.1 X.2) (codeOf hc ϖ hU S hS (T.push X.1 X.2)) cS
      (codeOf_spec hc ϖ hU S hS _).1 (shearVFCode_isQF i j hcX.1)
      (codeOf_spec hc ϖ hU S hS _).2 (shearVFCode_realizes_unary hc ϖ S i j hij X.2 cX hcX.2)
    refine ⟨B, fun L hL y => ?_⟩
    unfold homLocal
    rw [hB L hL y, fibreCode_shearVFCode_volL i j cX L y]
  have hlist : ∀ L₀ : List (Bounded.HomRep (M := M) (S.base : Set M) N),
      ∃ B : ℕ, ∀ L : PointedLocalField, B < L.p → ∀ y : Fin N → L.carrier,
        ((L₀.map fun X => (⟨X.1, T.push X.1 X.2⟩ : Bounded.HomRep (M := M) (S.base : Set M) N)).map
            fun Y => homLocal hc ϖ hU S hS Y L y).sum =
          (L₀.map fun X => homLocal hc ϖ hU S hS X L (Function.update y i (y i - y j))).sum := by
    intro L₀
    induction L₀ with
    | nil => exact ⟨0, fun _ _ _ => by simp⟩
    | cons X L₀ ih =>
      obtain ⟨M₁, hM₁⟩ := hhom X
      obtain ⟨M₂, hM₂⟩ := ih
      refine ⟨max M₁ M₂, fun L hL y => ?_⟩
      simp only [List.map_cons, List.sum_cons]
      rw [hM₁ L ((le_max_left _ _).trans_lt hL) y, hM₂ L ((le_max_right _ _).trans_lt hL) y]
  obtain ⟨B₂, hB₂⟩ := hlist R.pos
  obtain ⟨B₃, hB₃⟩ := hlist R.neg
  refine ⟨max B₁ (max B₂ B₃), fun L hL y => ?_⟩
  rw [hB₁ L ((le_max_left _ _).trans_lt hL) y]
  unfold repLocal
  change ((R.pos.map fun X => (⟨X.1, T.push X.1 X.2⟩ : Bounded.HomRep (M := M) (S.base : Set M) N)).map
        fun Y => homLocal hc ϖ hU S hS Y L y).sum -
      ((R.neg.map fun X => (⟨X.1, T.push X.1 X.2⟩ : Bounded.HomRep (M := M) (S.base : Set M) N)).map
        fun Y => homLocal hc ϖ hU S hS Y L y).sum = _
  rw [hB₂ L ((le_max_left _ _).trans (le_max_right _ _) |>.trans_lt hL) y,
    hB₃ L ((le_max_right _ _).trans (le_max_right _ _) |>.trans_lt hL) y]

end UnaryLocal

/-! ### Invariance transfer (`firstInv_mm_spec`, `firstInv_oo_spec`) -/

section InvarianceTransfer

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

include hU hS in
private theorem firstInv_transfer {n : ℕ} (W : Set (VF M))
    (W_L : ∀ L : PointedLocalField, Set L.carrier)
    (R_W : Bounded.Rep (M := M) (S.base : Set M) 1)
    (hW_mem : ∀ e : Fin 1 → VF M, e 0 ∈ W →
      Setting.Fun.value (fourierSetting hc S) (Quotient.mk _ R_W) e = 1)
    (hW_not : ∀ e : Fin 1 → VF M, e 0 ∉ W →
      Setting.Fun.value (fourierSetting hc S) (Quotient.mk _ R_W) e = 0)
    (hW_loc : ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ e : L.carrier,
      repLocal hc ϖ hU S hS R_W L ![e] = if e ∈ W_L L then 1 else 0)
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hinv : FirstInv (fourierSetting hc S) W (Quotient.mk _ R)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (d e : L.carrier) (a : Fin n → L.carrier), e ∈ W_L L →
        repLocal hc ϖ hU S hS R L (Fin.append ![d + e] a) =
          repLocal hc ϖ hU S hS R L (Fin.append ![d] a) := by
  let Sf := fourierSetting hc S
  let R₁ := prodRep Sf R R_W
  let i0 : Fin ((1 + n) + 1) := Fin.castAdd 1 (Fin.castAdd n 0)
  let j0 : Fin ((1 + n) + 1) := Fin.natAdd (1 + n) 0
  have hij : j0 ≠ i0 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, j0] at this
  let F₁ : Sf.Fun ((1 + n) + 1) := Quotient.mk _ R₁
  let F₂ : Sf.Fun ((1 + n) + 1) :=
    Setting.Fun.unary Sf i0 j0 hij 1 1 one_ne_zero Sf.one_mem_base Sf.one_mem_base F₁
  have hF_eq : F₂ = F₁ := by
    refine Setting.Fun.ext fun p => ?_
    obtain ⟨da, e, rfl⟩ := exists_append p
    obtain ⟨d, a, rfl⟩ := exists_append da
    have hpt : Bounded.unaryPt i0 j0 (1 : VF M) 1 (Fin.append (Fin.append d a) e) =
        Fin.append (Fin.append (d - e) a) e := by
      funext l
      refine Fin.addCases (fun r => ?_) (fun r => ?_) l
      · refine Fin.addCases (fun q => ?_) (fun q => ?_) r
        · rw [Subsingleton.elim q 0]
          simp only [Bounded.unaryPt, i0, j0, Function.update_self, Fin.append_left, Fin.append_right,
            inv_one, one_mul, Pi.sub_apply]
        · have hne : (Fin.castAdd 1 (Fin.natAdd 1 q) : Fin ((1 + n) + 1)) ≠ i0 := by
            intro h; have := congrArg Fin.val h; simp [i0] at this
          simp only [Bounded.unaryPt, Function.update_of_ne hne, Fin.append_left, Fin.append_right]
      · have hne : (Fin.natAdd (1 + n) r : Fin ((1 + n) + 1)) ≠ i0 := by
          intro h; have := congrArg Fin.val h; simp [i0] at this
        simp only [Bounded.unaryPt, Function.update_of_ne hne, Fin.append_right]
    have hu : Agr hc (Setting.Fun.value Sf F₂ (Fin.append (Fin.append d a) e))
        (Setting.Fun.value Sf F₁ (Fin.append (Fin.append (d - e) a) e)) := by
      have h := Setting.Fun.unary_value (S := Sf) i0 j0 hij 1 1 one_ne_zero Sf.one_mem_base
        Sf.one_mem_base F₁ (Fin.append (Fin.append d a) e)
      rwa [hpt] at h
    have hdef : ∀ b ∈ Bounded.adjoinPt (S.base : Set M) (Fin.append (Fin.append (d - e) a) e),
        (Bounded.adjoinPt (S.base : Set M) (Fin.append (Fin.append d a) e)).Definable₁ LRV {b} := by
      refine adjoinPt_definable (Bounded.subset_adjoinPt _ _) _ (fun l => ?_)
      refine Fin.addCases (fun r => ?_) (fun r => ?_) l
      · refine Fin.addCases (fun q => ?_) (fun q => ?_) r
        · rw [Subsingleton.elim q 0]
          simp only [Fin.append_left, Pi.sub_apply]
          exact vf_sub_mem_closure'
            (mem_closure_of_mem (Or.inr ⟨i0, by simp [vfValues, i0, Fin.append_left]⟩))
            (mem_closure_of_mem (Or.inr ⟨j0, by simp [vfValues, j0, Fin.append_right]⟩))
        · simp only [Fin.append_left, Fin.append_right]
          exact mem_closure_of_mem (Or.inr ⟨Fin.castAdd 1 (Fin.natAdd 1 q),
            by simp [vfValues, Fin.append_left, Fin.append_right]⟩)
      · simp only [Fin.append_right]
        exact mem_closure_of_mem (Or.inr ⟨Fin.natAdd (1 + n) r, by simp [vfValues, Fin.append_right]⟩)
    have hv1 : Setting.Fun.value Sf F₁ (Fin.append (Fin.append d a) e) =
        Bounded.baseChangeKRC hc (ModelValueGroup M) (adjoinPt_append_left (Fin.append d a) e)
            (Setting.Fun.value Sf (Quotient.mk _ R) (Fin.append d a)) *
          Bounded.baseChangeKRC hc (ModelValueGroup M) (adjoinPt_append_right (Fin.append d a) e)
            (Setting.Fun.value Sf (Quotient.mk _ R_W) e) :=
      prodRep_value Sf R R_W (Fin.append d a) e
    have hv2 : Setting.Fun.value Sf F₁ (Fin.append (Fin.append (d - e) a) e) =
        Bounded.baseChangeKRC hc (ModelValueGroup M) (adjoinPt_append_left (Fin.append (d - e) a) e)
            (Setting.Fun.value Sf (Quotient.mk _ R) (Fin.append (d - e) a)) *
          Bounded.baseChangeKRC hc (ModelValueGroup M) (adjoinPt_append_right (Fin.append (d - e) a) e)
            (Setting.Fun.value Sf (Quotient.mk _ R_W) e) :=
      prodRep_value Sf R R_W (Fin.append (d - e) a) e
    by_cases heW : e 0 ∈ W
    · rw [hW_mem e heW, map_one, mul_one] at hv1 hv2
      rw [hv1]
      rw [hv2] at hu
      have hagree : Agr hc (Setting.Fun.value Sf (Quotient.mk _ R) (Fin.append d a))
          (Setting.Fun.value Sf (Quotient.mk _ R) (Fin.append (d - e) a)) :=
        hinv d (d - e) a (by simpa using heW)
      have hagree' : Agr hc
          (Bounded.baseChangeKRC hc (ModelValueGroup M) (adjoinPt_append_left (Fin.append d a) e)
            (Setting.Fun.value Sf (Quotient.mk _ R) (Fin.append d a)))
          (Bounded.baseChangeKRC hc (ModelValueGroup M) (adjoinPt_append_left (Fin.append (d - e) a) e)
            (Setting.Fun.value Sf (Quotient.mk _ R) (Fin.append (d - e) a))) :=
        hagree.mono _ _
      exact Agr.eq_of_def hu hagree' hdef
    · rw [hW_not e heW, map_zero, mul_zero] at hv1 hv2
      rw [hv1]
      rw [hv2] at hu
      exact Agr.eq_of_def hu Agr.zero hdef
  obtain ⟨N₁, hN₁⟩ := repLocal_unary_one_one hc ϖ hU S hS i0 j0 hij R₁ R₁ hF_eq.symm
  obtain ⟨N₂, hN₂⟩ := repLocal_prodRep hc ϖ hU S hS R R_W
  obtain ⟨N₃, hN₃⟩ := hW_loc
  refine ⟨max N₁ (max N₂ N₃), fun L hL d e a he => ?_⟩
  let y : Fin ((1 + n) + 1) → L.carrier := Fin.append (Fin.append ![d + e] a) ![e]
  have hy_upd : Function.update y i0 (y i0 - y j0) = Fin.append (Fin.append ![d] a) ![e] := by
    funext l
    refine Fin.addCases (fun r => ?_) (fun r => ?_) l
    · refine Fin.addCases (fun q => ?_) (fun q => ?_) r
      · rw [Subsingleton.elim q 0]
        simp only [y, i0, j0, Function.update_self, Fin.append_left, Fin.append_right,
          Matrix.cons_val_zero, add_sub_cancel_right]
      · have hne : (Fin.castAdd 1 (Fin.natAdd 1 q) : Fin ((1 + n) + 1)) ≠ i0 := by
          intro h; have := congrArg Fin.val h; simp [i0] at this
        simp only [y, Function.update_of_ne hne, Fin.append_left, Fin.append_right]
    · have hne : (Fin.natAdd (1 + n) r : Fin ((1 + n) + 1)) ≠ i0 := by
        intro h; have := congrArg Fin.val h; simp [i0] at this
      simp only [y, Function.update_of_ne hne, Fin.append_right]
  have h1 := hN₁ L ((le_max_left _ _).trans_lt hL) y
  rw [hy_upd] at h1
  have h2L := hN₂ L ((le_max_left _ _).trans (le_max_right _ _) |>.trans_lt hL)
    (Fin.append ![d + e] a) ![e]
  have h2R := hN₂ L ((le_max_left _ _).trans (le_max_right _ _) |>.trans_lt hL)
    (Fin.append ![d] a) ![e]
  have h3 := hN₃ L ((le_max_right _ _).trans (le_max_right _ _) |>.trans_lt hL) e
  simp only [he, ↓reduceIte] at h3
  rw [h2L, h2R, h3, mul_one, mul_one] at h1
  exact h1

include hU hS in
/-- `FirstInv mmSet` transfers to `maxIdeal L.carrier`-invariance in the first coordinate,
uniformly in `a ∈ L^n`, for `p_L` large. -/
theorem firstInv_mm_spec {n : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hinv : FirstInv (fourierSetting hc S) mmSet (Quotient.mk _ R)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (d e : L.carrier) (a : Fin n → L.carrier), e ∈ maxIdeal L.carrier →
        repLocal hc ϖ hU S hS R L (Fin.append ![d + e] a) =
          repLocal hc ϖ hU S hS R L (Fin.append ![d] a) :=
  firstInv_transfer hc ϖ hU S hS mmSet (fun L => maxIdeal L.carrier) (mmRep hc S)
    (fun e he => mmFun_value_mem e he) (fun e he => mmFun_value_not_mem e he)
    (repLocal_mmRep hc ϖ hU S hS) R hinv

include hU hS in
/-- `FirstInv ooSet` transfers to `integers L.carrier`-invariance in the first coordinate,
uniformly in `a ∈ L^n`, for `p_L` large. -/
theorem firstInv_oo_spec {n : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hinv : FirstInv (fourierSetting hc S) ooSet (Quotient.mk _ R)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (d e : L.carrier) (a : Fin n → L.carrier), e ∈ integers L.carrier →
        repLocal hc ϖ hU S hS R L (Fin.append ![d + e] a) =
          repLocal hc ϖ hU S hS R L (Fin.append ![d] a) :=
  firstInv_transfer hc ϖ hU S hS ooSet (fun L => integers L.carrier) (ooRep hc S)
    (fun e he => ooFun_value_mem e he) (fun e he => ooFun_value_not_mem e he)
    (repLocal_ooRep hc ϖ hU S hS) R hinv

omit [CharZero (VF M)] in
private theorem firstInv_of_inv {W : Set (VF M)} {F : (fourierSetting hc S).Fun 1}
    (h : Inv (fourierSetting hc S) W F) :
    FirstInv (n := 0) (fourierSetting hc S) W F := by
  intro d d' a hd
  have h1 : Fin.append d a = d := funext fun i => by rw [Fin.eq_zero i]; exact Fin.append_left d a 0
  have h2 : Fin.append d' a = d' := funext fun i => by rw [Fin.eq_zero i]; exact Fin.append_left d' a 0
  rw [h1, h2]
  exact h d d' hd

include hU hS in
theorem inv_mm_spec (R : Bounded.Rep (M := M) (S.base : Set M) 1)
    (hinv : Inv (fourierSetting hc S) mmSet (Quotient.mk _ R)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (d e : L.carrier), e ∈ maxIdeal L.carrier →
        repLocal hc ϖ hU S hS R L ![d + e] = repLocal hc ϖ hU S hS R L ![d] := by
  obtain ⟨N, hN⟩ := firstInv_mm_spec hc ϖ hU S hS (n := 0) R (firstInv_of_inv hc S hinv)
  refine ⟨N, fun L hL d e he => ?_⟩
  have h := hN L hL d e Fin.elim0 he
  have ha1 : Fin.append ![d + e] (Fin.elim0 : Fin 0 → L.carrier) = ![d + e] :=
    funext fun i => by rw [Fin.eq_zero i]; exact Fin.append_left ![d + e] Fin.elim0 0
  have ha2 : Fin.append ![d] (Fin.elim0 : Fin 0 → L.carrier) = ![d] :=
    funext fun i => by rw [Fin.eq_zero i]; exact Fin.append_left ![d] Fin.elim0 0
  rwa [ha1, ha2] at h

include hU hS in
theorem inv_oo_spec (R : Bounded.Rep (M := M) (S.base : Set M) 1)
    (hinv : Inv (fourierSetting hc S) ooSet (Quotient.mk _ R)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (d e : L.carrier), e ∈ integers L.carrier →
        repLocal hc ϖ hU S hS R L ![d + e] = repLocal hc ϖ hU S hS R L ![d] := by
  obtain ⟨N, hN⟩ := firstInv_oo_spec hc ϖ hU S hS (n := 0) R (firstInv_of_inv hc S hinv)
  refine ⟨N, fun L hL d e he => ?_⟩
  have h := hN L hL d e Fin.elim0 he
  have ha1 : Fin.append ![d + e] (Fin.elim0 : Fin 0 → L.carrier) = ![d + e] :=
    funext fun i => by rw [Fin.eq_zero i]; exact Fin.append_left ![d + e] Fin.elim0 0
  have ha2 : Fin.append ![d] (Fin.elim0 : Fin 0 → L.carrier) = ![d] :=
    funext fun i => by rw [Fin.eq_zero i]; exact Fin.append_left ![d] Fin.elim0 0
  rwa [ha1, ha2] at h

include hU hS hhens in
theorem repLocal_ecFun (a : VF M) (ha : a.val ∈ (S.base : Set M))
    (aL : ∀ L : PointedLocalField, L.carrier) (haL : IsSpecOf ϖ a aL)
    (R : Bounded.Rep (M := M) (S.base : Set M) 1)
    (hR : (Quotient.mk _ R : (fourierSetting hc S).Fun 1) = ecFun (fourierSetting hc S) a ha) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ d : L.carrier,
      repLocal hc ϖ hU S hS R L ![d] = if d - aL L ∈ maxIdeal L.carrier then 1 else 0 := by
  let Sf := fourierSetting hc S
  let Mat : Matrix (Fin 1) (Fin 1) (VF M) := 1
  have hMat : ∀ i j, (Mat i j).val ∈ (S.base : Set M) := by
    intro i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    exact Sf.one_mem_base
  have hdet : Mat.det ≠ 0 := by simp [Mat]
  let w : Fin 1 → VF M := cst a
  have hw : ∀ j, (w j).val ∈ (S.base : Set M) := fun _ => ha
  let R_aff := Bounded.Rep.push (Sf.affineTransport Mat hMat hdet w hw) (mmRep hc S)
  have hmk_aff : (Quotient.mk _ R_aff : Sf.Fun 1) = ecFun Sf a ha := by
    refine Setting.Fun.ext fun y => ?_
    have hxy : Mat *ᵥ (y - w) + w = y := by
      simp only [Mat, Matrix.one_mulVec, sub_add_cancel]
    have h1 : Agr hc (Setting.Fun.value Sf (Quotient.mk _ R_aff) y)
        (Setting.Fun.value Sf (mmFun Sf) (y - w)) :=
      Setting.Fun.affine_value (S := Sf) Mat hMat hdet w hw (mmFun Sf) (y - w) y hxy
    have hdef : ∀ b ∈ Bounded.adjoinPt (S.base : Set M) (y - w),
        (Bounded.adjoinPt (S.base : Set M) y).Definable₁ LRV {b} :=
      sub_cst_def (T := Sf) ha y
    by_cases hy : y 0 - a ∈ mmSet
    · rw [ecFun_value_mem a ha y hy]
      rw [mmFun_value_mem (y - w) (by simpa [w, cst] using hy)] at h1
      exact Agr.eq_of_def h1 Agr.one hdef
    · rw [ecFun_value_not_mem a ha y hy]
      rw [mmFun_value_not_mem (y - w) (by simpa [w, cst] using hy)] at h1
      exact Agr.eq_of_def h1 Agr.zero hdef
  obtain ⟨N₁, hN₁⟩ := repLocal_eq_of_mk_eq hc ϖ hU S hS R R_aff (hR.trans hmk_aff.symm)
  let ML : ∀ L : PointedLocalField, Matrix (Fin 1) (Fin 1) L.carrier := fun _ => 1
  have hML : ∀ i j, IsSpecOf ϖ (Mat i j) (fun L => ML L i j) := by
    intro i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    exact isSpecOf_one ϖ
  have hwL : ∀ j, IsSpecOf ϖ (w j) (fun L => ![aL L] j) := by
    intro j
    rw [Fin.eq_zero j]
    exact haL
  obtain ⟨⟨N₂, hN₂⟩, -⟩ := corollary_3_4_3 hc ϖ hU S hS hhens Mat hMat hdet w hw ML hML
    (fun L => ![aL L]) hwL (mmRep hc S)
  obtain ⟨N₃, hN₃⟩ := repLocal_mmRep hc ϖ hU S hS
  refine ⟨max N₁ (max N₂ N₃), fun L hL d => ?_⟩
  rw [hN₁ L ((le_max_left _ _).trans_lt hL) (![d])]
  have h2 := hN₂ L ((le_max_left _ _).trans (le_max_right _ _) |>.trans_lt hL) (![d - aL L])
  have hvec : ML L *ᵥ ![d - aL L] + ![aL L] = ![d] := by
    funext i
    rw [Fin.eq_zero i]
    simp [ML]
  rw [hvec] at h2
  rw [h2, hN₃ L ((le_max_right _ _).trans (le_max_right _ _) |>.trans_lt hL) (d - aL L)]

end InvarianceTransfer

/-! ### Integrability of `a ↦ repLocal R L (Fin.append ![d] a)` -/

section Integrability

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

private def haarAppend' (L : PointedLocalField) (n k : ℕ) :
    ((Fin n → L.carrier) × (Fin k → L.carrier)) ≃ᵐ (Fin (n + k) → L.carrier) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => L.carrier)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + k) => L.carrier) finSumFinEquiv)

private theorem haarAppend'_apply (L : PointedLocalField) (n k : ℕ)
    (z : (Fin n → L.carrier) × (Fin k → L.carrier)) :
    haarAppend' L n k z = Fin.append z.1 z.2 := by
  funext i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin k ≃ Fin (n + k)).surjective i
  change MeasurableEquiv.piCongrLeft (fun _ : Fin (n + k) => L.carrier) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => L.carrier)).symm z)
    (finSumFinEquiv j) = Fin.append z.1 z.2 (finSumFinEquiv j)
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases j with
  | inl i => exact (Fin.append_left z.1 z.2 i).symm
  | inr i => exact (Fin.append_right z.1 z.2 i).symm

private theorem measurePreserving_haarAppend' (L : PointedLocalField) (n k : ℕ) :
    MeasurePreserving (haarAppend' L n k)
      ((haarPi L.carrier n).prod (haarPi L.carrier k)) (haarPi L.carrier (n + k)) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (n + k) => haar L.carrier)
    (finSumFinEquiv : Fin n ⊕ Fin k ≃ Fin (n + k))).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin k => haar L.carrier))

private theorem lintegral_fibreCode_volL {n k : ℕ} (c : VFCode 0 0 ((1 + n) + k)) (hcq : c.IsQF)
    (L : PointedLocalField) (d : L.carrier) :
    Measurable (fun a : Fin n → L.carrier => (fibreCode c).volL L (Fin.append ![d] a) Fin.elim0) ∧
      ∫⁻ a : Fin n → L.carrier,
          (fibreCode c).volL L (Fin.append ![d] a) Fin.elim0 ∂(haarPi L.carrier n) =
        (fibreCode (pullVFCode (finCongr (Nat.add_assoc 1 n k)) c)).volL L ![d] Fin.elim0 := by
  let c' : VFCode 1 0 (n + k) := fibreCode (pullVFCode (finCongr (Nat.add_assoc 1 n k)) c)
  have hc' : c'.IsQF := fibreCode_isQF _ (pullVFCode_isQF _ hcq)
  let F (t : Fin c.m → L.RV) (p : (Fin n → L.carrier) × (Fin k → L.carrier)) : ℝ≥0∞ :=
    (c'.fibreL L ![d] Fin.elim0 t).indicator
      (fun z => qpowQ L.carrier (c'.formL L ![d] Fin.elim0 z t)) (haarAppend' L n k p)
  have hF_meas (t : Fin c.m → L.RV) : Measurable (F t) := by
    have hset : MeasurableSet (c'.fibreL L ![d] Fin.elim0 t) :=
      borel L c'.dom hc'.1 ![d] Fin.elim0 t
    have hf : Measurable (fun z => qpowQ L.carrier (c'.formL L ![d] Fin.elim0 z t)) :=
      measurable_qpow_formL c' hc' L ![d] Fin.elim0 t
    exact (hf.indicator hset).comp (haarAppend' L n k).measurable
  have hslice (t : Fin c.m → L.RV) (a : Fin n → L.carrier) :
      ∫⁻ y : Fin k → L.carrier, F t (a, y) ∂(haarPi L.carrier k) =
        ∫⁻ y in (fibreCode c).fibreL L (Fin.append ![d] a) Fin.elim0 t,
          qpowQ L.carrier ((fibreCode c).formL L (Fin.append ![d] a) Fin.elim0 y t)
          ∂(haarPi L.carrier k) := by
    have hsetA : MeasurableSet ((fibreCode c).fibreL L (Fin.append ![d] a) Fin.elim0 t) :=
      borel L (fibreCode c).dom (fibreCode_isQF c hcq).1 (Fin.append ![d] a) Fin.elim0 t
    rw [← lintegral_indicator hsetA]
    refine lintegral_congr fun y => ?_
    have hass :
        ((c'.assignL L ![d] Fin.elim0 (Fin.append a y) t ∘
            fibreVars 1 (n + k) (pullVFCode (finCongr (Nat.add_assoc 1 n k)) c).m) ∘
            Sum.map id (Sum.map (finCongr (Nat.add_assoc 1 n k)) id)) =
          (fibreCode c).assignL L (Fin.append ![d] a) Fin.elim0 y t ∘ fibreVars (1 + n) k c.m := by
      refine (fibreCode_pullVFCode_assignL (finCongr (Nat.add_assoc 1 n k)) c L ![d]
        (Fin.append a y) t).trans ?_
      rw [append_assoc_cast]
      exact (fibreVars_assignL L (Fin.append ![d] a) y t).symm
    have hmem : Fin.append a y ∈ c'.fibreL L ![d] Fin.elim0 t ↔
        y ∈ (fibreCode c).fibreL L (Fin.append ![d] a) Fin.elim0 t := by
      change Holds L.pt ((c.dom.relabel _).relabel _) _ ↔ Holds L.pt (c.dom.relabel _) _
      rw [holds_relabel', holds_relabel', holds_relabel']
      exact (congrArg (Holds L.pt c.dom) hass).to_iff
    have hform : c'.formL L ![d] Fin.elim0 (Fin.append a y) t =
        (fibreCode c).formL L (Fin.append ![d] a) Fin.elim0 y t := by
      change ((c.form.relabel _).relabel _).valueL L _ = (c.form.relabel _).valueL L _
      rw [formCode_relabel_valueL, formCode_relabel_valueL, formCode_relabel_valueL]
      exact congrArg (c.form.valueL L) hass
    dsimp only [F]
    rw [haarAppend'_apply]
    by_cases hy : y ∈ (fibreCode c).fibreL L (Fin.append ![d] a) Fin.elim0 t
    · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy, hform]
    · rw [Set.indicator_of_notMem (fun h => hy (hmem.mp h)), Set.indicator_of_notMem hy]
  have hvol_eq (a : Fin n → L.carrier) :
      (fibreCode c).volL L (Fin.append ![d] a) Fin.elim0 =
        ∑' t : Fin c.m → L.RV, ∫⁻ y : Fin k → L.carrier, F t (a, y) ∂(haarPi L.carrier k) :=
    tsum_congr fun t => (hslice t a).symm
  have hmeas_t (t : Fin c.m → L.RV) :
      Measurable fun a : Fin n → L.carrier =>
        ∫⁻ y : Fin k → L.carrier, F t (a, y) ∂(haarPi L.carrier k) :=
    (hF_meas t).lintegral_prod_right'
  let _ : Countable (RVLUnit L.carrier) := countable_rvLUnit' L
  let _ : Countable L.RV := inferInstanceAs (Countable (Option (RVLUnit L.carrier)))
  have hmeas : Measurable fun a : Fin n → L.carrier =>
      (fibreCode c).volL L (Fin.append ![d] a) Fin.elim0 := by
    simp_rw [hvol_eq]
    exact Measurable.tsum hmeas_t
  refine ⟨hmeas, ?_⟩
  simp_rw [hvol_eq]
  rw [lintegral_tsum (fun t => (hmeas_t t).aemeasurable)]
  refine tsum_congr fun t => ?_
  rw [← lintegral_prod (F t) (hF_meas t).aemeasurable]
  have hset : MeasurableSet (c'.fibreL L ![d] Fin.elim0 t) :=
    borel L c'.dom hc'.1 ![d] Fin.elim0 t
  rw [← lintegral_indicator hset]
  exact (measurePreserving_haarAppend' L n k).lintegral_comp_emb
    (haarAppend' L n k).measurableEmbedding
    (fun z => (c'.fibreL L ![d] Fin.elim0 t).indicator
      (fun x => qpowQ L.carrier (c'.formL L ![d] Fin.elim0 x t)) z)

include hU hS in
/-- For `p_L` large and every `d : L.carrier`, `a ↦ repLocal R L (Fin.append ![d] a)` is integrable
with respect to `dxMeasure L.carrier n`. -/
theorem integrable_repLocal {n : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ d : L.carrier,
      Integrable (fun a : Fin n → L.carrier => repLocal hc ϖ hU S hS R L (Fin.append ![d] a))
        (dxMeasure L.carrier n) := by
  have hhom : ∀ X : Bounded.HomRep (M := M) (S.base : Set M) (1 + n),
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ d : L.carrier,
        Integrable (fun a : Fin n → L.carrier => homLocal hc ϖ hU S hS X L (Fin.append ![d] a))
          (dxMeasure L.carrier n) := by
    intro X
    let cX := codeOf hc ϖ hU S hS X.2
    let hcX := codeOf_spec hc ϖ hU S hS X.2
    let Xp : DiamondCategory.VFObject (S.base : Set M) (1 + (n + X.1)) :=
      Bounded.permObj (finCongr (Nat.add_assoc 1 n X.1)) X.2
    let cXp := pullVFCode (finCongr (Nat.add_assoc 1 n X.1)) cX
    have hcXp_qf : cXp.IsQF := pullVFCode_isQF _ hcX.1
    have hcXp_real : cXp.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
        (Corollary727.forgetMVF S.toGammaGroundContext hc Xp) :=
      pullVFCode_realizes_permObj hc ϖ S _ X.2 cX hcX.2
    -- Apply `bridge_fixed` to `Xp - Xp = 0` to get finiteness of `(fibreCode cXp).volL L ![d]`.
    obtain ⟨N, hN⟩ := bridge_fixed hc ϖ hU S hS (p := 1) (r := 2)
      (⊤ : LRVpt.Formula (Fin 1 ⊕ Fin 0)) BoundedFormula.IsQF.top
      (fun _ => n + X.1) (![1, -1]) (fun i => by fin_cases i <;> simp)
      (fun _ => Xp) (fun _ => cXp) (fun _ => hcXp_qf) (fun _ => hcXp_real)
      (fun b _ => by simp [Fin.sum_univ_two])
    refine ⟨N, fun L hL d => ?_⟩
    have hfin : (fibreCode cXp).volL L ![d] Fin.elim0 < ⊤ :=
      (hN L hL ![d] (by simp [PointedLocalField.HoldsAt, Holds])).1 0
    obtain ⟨hmeas, hlint⟩ := lintegral_fibreCode_volL cX hcX.1 L d
    have hf_meas : Measurable fun a : Fin n → L.carrier =>
        ((fibreCode cX).volL L (Fin.append ![d] a) Fin.elim0).toReal :=
      ENNReal.measurable_toReal.comp hmeas
    have hf_int : Integrable (fun a : Fin n → L.carrier =>
        ((fibreCode cX).volL L (Fin.append ![d] a) Fin.elim0).toReal) (dxMeasure L.carrier n) := by
      refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
      unfold dxMeasure
      rw [lintegral_smul_measure]
      have hle : ∫⁻ a : Fin n → L.carrier,
          ENNReal.ofReal ((fibreCode cX).volL L (Fin.append ![d] a) Fin.elim0).toReal
          ∂(haarPi L.carrier n) ≤
          ∫⁻ a : Fin n → L.carrier,
            (fibreCode cX).volL L (Fin.append ![d] a) Fin.elim0 ∂(haarPi L.carrier n) :=
        lintegral_mono fun _ => ENNReal.ofReal_toReal_le
      calc ENNReal.ofReal (qInvSqrt L.carrier ^ n) * _
          ≤ ENNReal.ofReal (qInvSqrt L.carrier ^ n) *
              (fibreCode cXp).volL L ![d] Fin.elim0 :=
            mul_le_mul_right (hle.trans hlint.le) _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    exact hf_int.const_mul (qInvSqrt L.carrier ^ X.1)
  have hlist : ∀ L₀ : List (Bounded.HomRep (M := M) (S.base : Set M) (1 + n)),
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ d : L.carrier,
        Integrable (fun a : Fin n → L.carrier =>
          (L₀.map fun X => homLocal hc ϖ hU S hS X L (Fin.append ![d] a)).sum)
          (dxMeasure L.carrier n) := by
    intro L₀
    induction L₀ with
    | nil => exact ⟨0, fun _ _ _ => by simp⟩
    | cons X L₀ ih =>
      obtain ⟨N₁, hN₁⟩ := hhom X
      obtain ⟨N₂, hN₂⟩ := ih
      refine ⟨max N₁ N₂, fun L hL d => ?_⟩
      simp only [List.map_cons, List.sum_cons]
      exact (hN₁ L ((le_max_left _ _).trans_lt hL) d).add
        (hN₂ L ((le_max_right _ _).trans_lt hL) d)
  obtain ⟨N₁, hN₁⟩ := hlist R.pos
  obtain ⟨N₂, hN₂⟩ := hlist R.neg
  refine ⟨max N₁ N₂, fun L hL d => ?_⟩
  exact (hN₁ L ((le_max_left _ _).trans_lt hL) d).sub (hN₂ L ((le_max_right _ _).trans_lt hL) d)

end Integrability

end KCCAux

end SpecializingHK.PaperIII.Section3
