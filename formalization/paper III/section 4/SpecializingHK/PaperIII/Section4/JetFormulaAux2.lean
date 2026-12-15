import SpecializingHK.PaperIII.Section4.Realization
import SpecializingHK.PaperIII.Section4.CoefficientLociAux1

/-! The realization of a literal measured lift and the powers of the affine-line class
that occur in the jet calculation. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open DiamondIntegral.Section2
open DiamondIntegral.Section4 DiamondIntegral.Section4.RVBoundedCharts
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondLift DiamondIntegral.Section7
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3 SpecializingHK.PaperI.Section5
open FourierSection2

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem ratValue_pow_of_num_eq (r : ℚ) (d : ℕ) (j : ℤ)
    (h : r * (d : ℚ) = j) : L.ratValue r ^ d = L.vt ^ j := by
  have hr : (r.num : ℚ) = r * ↑r.den :=
    (div_eq_iff (by exact_mod_cast r.den_nz)).mp r.num_div_den
  have hmul : (r.num : ℚ) * (d : ℚ) = (j : ℚ) * (r.den : ℚ) := by
    rw [hr, mul_assoc, mul_comm (r.den : ℚ) (d : ℚ), ← mul_assoc, h]
  have hmulInt : r.num * (d : ℤ) = j * (r.den : ℤ) := by exact_mod_cast hmul
  apply (pow_left_strictMono (Nat.ne_of_gt r.den_pos)).injective
  calc
    (L.ratValue r ^ d) ^ r.den = (L.ratValue r ^ r.den) ^ d := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = L.vt ^ (r.num * (d : ℤ)) := by
      rw [L.ratValue_spec, ← zpow_natCast, ← zpow_mul]
    _ = (L.vt ^ j) ^ r.den := by
      rw [hmulInt, zpow_mul, zpow_natCast]

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- An integer weight is represented by the corresponding power of the value of the uniformizer. -/
theorem ratValue_intCast (j : ℤ) : L.ratValue (j : ℚ) = L.vt ^ j := by
  simpa only [Nat.cast_one, mul_one, pow_one] using
    L.ratValue_pow_of_num_eq (j : ℚ) 1 j (by simp)

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- Adding rational weights corresponds to multiplying their values in the value group. -/
theorem ratValue_add (a b : ℚ) : L.ratValue (a + b) = L.ratValue a * L.ratValue b := by
  have ha : (a.num : ℚ) = a * ↑a.den :=
    (div_eq_iff (by exact_mod_cast a.den_nz)).mp a.num_div_den
  have hb : (b.num : ℚ) = b * ↑b.den :=
    (div_eq_iff (by exact_mod_cast b.den_nz)).mp b.num_div_den
  have hsum : (a + b) * (↑(a.den * b.den) : ℚ) =
      ↑(a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) := by
    push_cast
    rw [ha, hb]
    ring
  apply (pow_left_strictMono (Nat.mul_ne_zero a.den_nz b.den_nz)).injective
  change L.ratValue (a + b) ^ (a.den * b.den) = (L.ratValue a * L.ratValue b) ^ (a.den * b.den)
  rw [L.ratValue_pow_of_num_eq _ _ _ hsum, mul_pow, zpow_add,
    pow_mul, Nat.mul_comm a.den b.den, pow_mul, L.ratValue_spec, L.ratValue_spec,
    zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- A nonzero Laurent series represents the product of the uniformizer power determined by
its order and the residue of its leading coefficient. -/
theorem encodedRv_ι_eq_leading (a : LaurentSeries k) (ha : a ≠ 0) :
    CanonicalRV.encodedRv (L.ι a) = CanonicalRV.encodedRv L.t ^ a.order *
      residueRV (L.residueHom a.leadingCoeff) := by
  rw [CoefficientLoci.encodedRv_laurentLeadingMonomial L.ι
    L.ambientValuation_t_lt_one L.val_ι a ha]
  exact CoefficientLoci.encodedRv_laurentSingle L.ι a.order _
    (L.ambientValuation_const (HahnSeries.leadingCoeff_ne_zero.mpr ha))

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- Fixing the nonzero RV class of a Laurent series fixes its order and its leading coefficient. -/
theorem encodedRv_ι_eq_monomial_iff (a : LaurentSeries k) (j : ℤ) {c : k} (hc : c ≠ 0) :
    CanonicalRV.encodedRv (L.ι a) = CanonicalRV.encodedRv L.t ^ j * residueRV (L.residueHom c) ↔
      a.orderTop = j ∧ a.coeff j = c := by
  let b : LaurentSeries k := HahnSeries.single j c
  have hb : b ≠ 0 := HahnSeries.single_ne_zero hc
  have hbrv : CanonicalRV.encodedRv (L.ι b) =
      CanonicalRV.encodedRv L.t ^ j * residueRV (L.residueHom c) :=
    CoefficientLoci.encodedRv_laurentSingle L.ι j c (L.ambientValuation_const hc)
  constructor
  · intro h
    have hab : CanonicalRV.encodedRv (L.ι a) = CanonicalRV.encodedRv (L.ι b) := h.trans hbrv.symm
    have ha : a ≠ 0 := by
      intro ha
      apply (RVOperations.rv_ne_zero _).mpr ((map_ne_zero L.ι).mpr hb)
      rw [← hab, ha, map_zero, RVOperations.rv_zero]
    have hvalues := congrArg RVOperations.absoluteHom hab
    rw [RVOperations.absolute_rv, RVOperations.absolute_rv] at hvalues
    have hv : ambientValuation (L.ι a) = ambientValuation (L.ι b) := by
      simpa only [Valuation.embedding_restrict] using
        congrArg MonoidWithZeroHom.ValueGroup₀.embedding hvalues
    rw [L.val_ι _ ha, L.val_ι _ hb, show b.order = j from HahnSeries.order_single hc] at hv
    have hvt0 : 0 < ambientValuation L.t :=
      pos_iff_ne_zero.mpr (ambientValuation.ne_zero_iff.mpr L.t_ne_zero)
    have hj : a.order = j := (zpow_right_strictAnti₀ hvt0 L.ambientValuation_t_lt_one).injective hv
    refine ⟨(HahnSeries.order_eq_orderTop_of_ne_zero ha).symm.trans (congrArg _ hj), ?_⟩
    rw [L.encodedRv_ι_eq_leading a ha, hj, HahnSeries.leadingCoeff_eq, hj] at h
    apply L.residueHom.injective
    apply residueRV_injective
    exact mul_left_cancel₀ (zpow_ne_zero _ ((RVOperations.rv_ne_zero _).mpr L.t_ne_zero)) h
  · rintro ⟨hj, hc'⟩
    have ha : a ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (hc'.symm ▸ hc)
    have hj' : a.order = j := WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero ha).trans hj)
    rw [L.encodedRv_ι_eq_leading a ha, HahnSeries.leadingCoeff_eq, hj', hc']

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- A point lies in a literal lift precisely when its label belongs to the measured chart and
the chart coordinate of that label is the tuple of leading terms of the valued-field point. -/
theorem literalLift_mem_chart {n : ℕ} (U : MeasuredRVObject (M := M) (L.S.base : Set M) n)
    (x : Fin n → VF M) (t : Fin U.object.arity → RVInfinity M) :
    (x, t) ∈ (rvLift U.object).carrier ↔
      rvValues t ∈ (ChartOfMeasured.chartOf L.hc U).domain ∧
        (ChartOfMeasured.chartOf L.hc U).coordinate (rvValues t) = rvValues (tupleRV x) := by
  constructor
  · rintro ⟨u, rfl, hcoord⟩
    exact ⟨ChartOfMeasured.mem_rawDom U u,
      (ChartOfMeasured.rawCoord_of U u).trans (congrArg rvValues hcoord)⟩
  · rintro ⟨⟨s, hs, he⟩, hcoord⟩
    have he' : s = t := rvValues_injective he
    subst s
    let u : U.object.domain := ⟨t, hs⟩
    refine ⟨u, rfl, rvValues_injective ?_⟩
    exact (ChartOfMeasured.rawCoord_of U u).symm.trans hcoord

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- The form on a literal lift is the volume of the label in its measured chart. -/
theorem literalLift_form_chart {n : ℕ} (U : MeasuredRVObject (M := M) (L.S.base : Set M) n)
    (hP : ProperInvariant (L.S.base : Set M) (rvLift U.object).carrier)
    (p : (liftObject U hP).carrier) :
    gammaMapValue (liftObject U hP).form p = (ChartOfMeasured.chartOf L.hc U).volume (rvValues p.val.2) :=
  (liftForm_value U p).trans
    (ChartOfMeasured.rawVol_of U (SpecialTransformations.Section9.liftLabelMap U.object p)).symm

/-- Theorem 4.5 applied to the literal lift of a doubly bounded measured RV object. -/
theorem muK_literalLift {n : ℕ} (U : MeasuredRVObject (M := M) (L.S.base : Set M) n)
    (hU : U.doublyBounded) (hP : ProperInvariant (L.S.base : Set M) (rvLift U.object).carrier) :
    L.muK (Bounded.cls L.hc (liftObject U hP)) =
      KL _ false (-(n : ℚ) / 2) * L.evZ (ChartOfMeasured.objOf L.hc L.S.base U hU) := by
  let a := ChartOfMeasured.objOf L.hc L.S.base U hU
  have hcompat := ChartOfMeasured.liftCls_objOf (G := ModelValueGroup M) L.hc L.S.model00
    L.S.uncountable L.S.saturated L.S.base L.S.small L.S.nontrivialDefinableGamma
    modelValued_compatible L.S.fieldBase (L.S.fieldBase_nontrivial modelValued_compatible) U hU
  have hclass : DiamondGrothendieck.vfClass (ModelValueGroup M) L.hc (liftObject U hP) =
      DiamondGrothendieck.vfClass (ModelValueGroup M) L.hc
        (diamondLiftObject L.hc modelValued_compatible L.S a) :=
    hcompat.symm.trans (LiftClasses.liftCls_cls (G := ModelValueGroup M) (k := n)
      L.hc L.S.model00 L.S.uncountable L.S.saturated L.S.base L.S.small L.S.nontrivialDefinableGamma
      modelValued_compatible L.S.fieldBase (L.S.fieldBase_nontrivial modelValued_compatible) a)
  rw [muK, RingHom.comp_apply, Bounded.toKVF_cls, ← DiamondRing.degreeHom_vfClass, hclass]
  rw [((theorem_5_6 L.hc modelValued_compatible L.S).2.2.1 a).symm]
  exact L.theorem_4_5.1 n a

end SpecializingHK.PaperIII.Section4.LaurentSetting

namespace SpecializingHK.PaperIII.Section4

/-- In a lift stratum, the affine space of coefficients above the leading terms cancels
all cutoff and leading-order factors from the weighted contribution. -/
theorem jetLift_stratum_weight {k : Type} [Field k] {n : ℕ} {N : ℤ}
    (α : Fin n → ℤ) (hα : ∀ i, α i < N) (r : ℚ) (x : K0Var (ConsSet.pt k)) :
    KL _ false ((n : ℚ) / 2) *
        (Kι _ false x * KL _ false (↑(∑ i, (N - α i - 1).toNat : ℕ)) *
          KL _ false (-((n : ℚ) * N) - r)) =
      KL _ false (-(n : ℚ) / 2) *
        (Kι _ false x * KL _ false (-(r + ∑ i, (α i : ℚ)))) := by
  have hcoeff : (↑(∑ i, (N - α i - 1).toNat : ℕ) : ℚ) =
      (n : ℚ) * N - ∑ i, (α i : ℚ) - n := by
    rw [Nat.cast_sum]
    have hterm (i : Fin n) : (↑(N - α i - 1).toNat : ℚ) = (N : ℚ) - α i - 1 := by
      have h := Int.toNat_of_nonneg (show 0 ≤ N - α i - 1 by have := hα i; omega)
      exact_mod_cast h
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  calc
    _ = Kι _ false x * KL _ false ((n : ℚ) / 2 +
        (↑(∑ i, (N - α i - 1).toNat : ℕ) : ℚ) + (-((n : ℚ) * N) - r)) := by
      simp only [KL, KR.L_add]
      ring
    _ = Kι _ false x * KL _ false (-(n : ℚ) / 2 + -(r + ∑ i, (α i : ℚ))) := by
      rw [hcoeff]
      congr 2
      ring
    _ = _ := by
      simp only [KL, KR.L_add]
      ring

end SpecializingHK.PaperIII.Section4
