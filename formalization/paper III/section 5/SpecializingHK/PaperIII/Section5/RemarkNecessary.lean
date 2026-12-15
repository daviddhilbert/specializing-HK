import SpecializingHK.PaperIII.Section5.Remarks

/-!
# Paper III, Section 5: the condition on `ϖ` in Proposition 5.1 (2) cannot be dropped

The paragraph after Proposition 5.1: "if `b_2² = ϖ` and `φ` contains the equation `y_2² = ϖ`, then
`v_L(ϖ_L)` is even at every such point". With `b = (-1, √ϖ)` and `φ(y_1, y_2) = (y_2² = ϖ)`, all the
hypotheses of Proposition 5.1 (2) hold except `v(ϖ) ∉ 2Γ_F`: `b_1 = -1` is a unit whose residue is not a
square in `k_F = ℚ` (`F = VF(𝕊_ϖ⟨b⟩) = VF(dcl(√ϖ))`, whose residue field is `ℚ` by paper I), while
`v(ϖ) = 2 v(√ϖ) ∈ 2Γ_F`. By `remark_5_1_condition_necessary`, at every point `b'` of a local field
satisfying `φ`, `v_L(ϖ_L) = 2 v_L(b'_2)` is even, so the conclusion of (2) fails.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

namespace SpecializingHK.PaperIII

open Section5

private lemma exists_sqrt_valued {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {x : K}
    (hx0 : x ≠ 0) (hx1 : v x < 1) :
    ∃ r : K, r ^ 2 = x ∧ r ≠ 0 ∧ v r < 1 := by
  let p : Polynomial K := Polynomial.X ^ 2 - Polynomial.C x
  have hdeg : p.degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2) x]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg
  have hr2 : r ^ 2 = x := by
    rw [Polynomial.IsRoot.def] at hr
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hr
    exact sub_eq_zero.mp hr
  have hr0 : r ≠ 0 := fun h0 => hx0 (hr2.symm.trans (by rw [h0, zero_pow (by decide)]))
  have hr1 : v r < 1 := by
    by_contra h
    have hge : 1 ≤ v r := not_lt.mp h
    have hge2 : 1 ≤ v x := by
      rw [← hr2, map_pow, pow_two]
      calc (1 : Γ) = 1 * 1 := (mul_one 1).symm
        _ ≤ v r * v r := mul_le_mul' hge hge
    exact not_lt_of_ge hge2 hx1
  exact ⟨r, hr2, hr0, hr1⟩

private lemma valuation_neg_one {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) : v (-1) = 1 := by
  rw [Valuation.map_neg, map_one]

private lemma not_sq_sub_neg_one_lt_one {K Γ : Type*} [Field K] [CharZero K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    (hQ : ∀ q : ℚ, q ≠ 0 → v (q : K) = 1) {y : K}
    (hres : v y ≤ 1 → ∃ q : ℚ, v (y - q) < 1) :
    ¬ v (y ^ 2 - (-1)) < 1 := by
  intro hlt
  rw [sub_neg_eq_add] at hlt
  have hy2_le : v (y ^ 2) ≤ 1 := by
    calc v (y ^ 2) = v ((y ^ 2 + 1) - 1) := by rw [add_sub_cancel_right]
      _ ≤ max (v (y ^ 2 + 1)) (v 1) := v.map_sub _ _
      _ ≤ 1 := max_le hlt.le (by rw [map_one])
  have hy_le : v y ≤ 1 := by
    by_contra h
    have hgt : 1 < v y := not_le.mp h
    have hgt2 : 1 < v (y ^ 2) := by
      rw [map_pow, pow_two]
      calc (1 : Γ) < v y := hgt
        _ = v y * 1 := (mul_one (v y)).symm
        _ ≤ v y * v y := mul_le_mul_of_nonneg_left hgt.le zero_le
    exact not_lt_of_ge hy2_le hgt2
  obtain ⟨q, hq⟩ := hres hy_le
  have hq_le : v (q : K) ≤ 1 := by
    calc v (q : K) = v (y - (y - (q : K))) := by rw [sub_sub_cancel]
      _ ≤ max (v y) (v (y - (q : K))) := v.map_sub _ _
      _ ≤ 1 := max_le hy_le hq.le
  have hsum_le : v (y + (q : K)) ≤ 1 :=
    (v.map_add _ _).trans (max_le hy_le hq_le)
  have hprod_lt : v ((y - (q : K)) * (y + (q : K))) < 1 := by
    rw [map_mul]
    calc v (y - (q : K)) * v (y + (q : K))
        ≤ v (y - (q : K)) * 1 := mul_le_mul_of_nonneg_left hsum_le zero_le
      _ = v (y - (q : K)) := mul_one _
      _ < 1 := hq
  have hq2_lt : v ((q : K) ^ 2 + 1) < 1 := by
    have hid : (q : K) ^ 2 + 1 = (y ^ 2 + 1) - (y - (q : K)) * (y + (q : K)) := by ring
    rw [hid]
    exact (v.map_sub _ _).trans_lt (max_lt hlt hprod_lt)
  have hq2_ne : (q ^ 2 + 1 : ℚ) ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg q) zero_lt_one)
  have hq2_eq : v ((q : K) ^ 2 + 1) = 1 := by
    have hcast : ((q ^ 2 + 1 : ℚ) : K) = (q : K) ^ 2 + 1 := by
      push_cast
      rfl
    rw [← hcast]
    exact hQ (q ^ 2 + 1) hq2_ne
  exact lt_irrefl (1 : Γ) (hq2_eq ▸ hq2_lt)

/-- **After Proposition 5.1: an instance showing that the condition on `ϖ` cannot be dropped.**
There are a model `𝕌` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` and `b = (b_1, b_2)` with `b_2² = ϖ` (so `b` satisfies
`φ = sqEqPt 1`, the formula `y_2² = ϖ`) such that `b_1` is a unit whose residue is not a square in `k_F`
(the hypotheses `hb1`, `hb2` of `proposition_5_1_2`) while `v(ϖ) ∈ 2Γ_F` (the hypothesis `hϖ2` fails),
`F = VF(𝕊_ϖ⟨b⟩)`. Under the henselization input (which gives `k_F = ℚ` through paper I). -/
theorem remark_5_1_condition_necessary_instance (hH : HenselizationInput) :
    ∃ (U : Type) (_ : LRV.Structure U) (_ : U ⊨ Axioms.ACVF)
      (hc : CanonicalStructure.IsCanonical (M := U)) (ϖ : VFType (M := U))
      (b : Fin 2 → VFType (M := U)),
      ModelsTheory ϖ.val ACVFpt ∧ Holds ϖ.val (sqEqPt 1) (fun i => (b i).val) ∧
      SpecializingHK.PaperI.Section3.ambientValuation (b 0) = 1 ∧
      (∀ y : VFType (M := U), y.val ∈ generatedBase hc ϖ.val (fun i => (b i).val) →
        ¬ SpecializingHK.PaperI.Section3.ambientValuation (y ^ 2 - b 0) < 1) ∧
      ∃ y : VFType (M := U), y.val ∈ generatedBase hc ϖ.val (fun i => (b i).val) ∧ y ≠ 0 ∧
        SpecializingHK.PaperI.Section3.ambientValuation ϖ =
          SpecializingHK.PaperI.Section3.ambientValuation y ^ 2 := by
  obtain ⟨M, sM, hM00⟩ := ACVFQE.Models.exists_model_ACVF00
  have := model_acvf_of_model00 hM00
  have hnorm := SpecialTransformations.Section3.normalized_model00 hM00
  let : LRV.Structure M := CanonicalStructure.normalize (M := M)
  have := model_acvf_of_model00 hnorm
  have hMcan := native_of_canonical (@CanonicalStructure.normalize_isCanonical M sM)
  have : Nonempty M := ⟨iVFZero⟩
  let κ : Cardinal := Order.succ Cardinal.aleph0
  have hreg : κ.IsRegular := Cardinal.isRegular_succ le_rfl
  have hκ : Cardinal.aleph0 < κ := Order.lt_succ Cardinal.aleph0
  obtain ⟨U, sU, g, hsat, _⟩ :=
    DiamondIntegral.Section5.MonsterModels.exists_saturated_homogeneous_extension (L := LRV)
      M κ hreg
  have hU00 : U ⊨ Axioms.ACVF00 := (g.theory_model_iff Axioms.ACVF00).mp hnorm
  have hU : U ⊨ Axioms.ACVF := model_acvf_of_model00 hU00
  have hUcan : U ⊨ SpecialTransformations.Section6.HenselianTheory.canonicalNative :=
    (g.theory_model_iff SpecialTransformations.Section6.HenselianTheory.canonicalNative).mp hMcan
  have hc : CanonicalStructure.IsCanonical (M := U) := canonical_of_native hUcan
  have : U ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField :=
    valuedField_of_acvf
  have : IsAlgClosed (VFType (M := U)) := VFAlgClosed.isAlgClosed_vfType
  have : CharZero (VFType (M := U)) := vfCharZero hU00
  have hv_compat (x y : SpecialTransformations.Section6.NativeField.VF U) :
      SpecialTransformations.Section6.NativeValuation.predV x y ↔
        nativeValuation U x ≤ nativeValuation U y :=
    SpecialTransformations.Section3.Values.presentation_compatible
      (nativeVFEquiv U x) (nativeVFEquiv U y)
  obtain ⟨a, ha0, ha1⟩ := SpecialTransformations.Section6.NativeValuation.nontrivial
    (nativeValuation U) hv_compat
  let ϖ : VFType (M := U) := nativeVFEquiv U a
  have hϖ0 : ϖ ≠ 0 := fun h0 =>
    ha0 ((nativeVFEquiv U).injective (h0.trans (nativeVFEquiv U).map_zero.symm))
  have hϖ1 : SpecializingHK.PaperI.Section3.ambientValuation ϖ < 1 := ha1
  have hUpt : ModelsTheory ϖ.val ACVFpt :=
    modelsTheory_ACVFpt_of_pointed hc hU00 hϖ0 hϖ1
  let v := SpecializingHK.PaperI.Section3.ambientValuation (M := U)
  obtain ⟨r, hr2, hr0, hr1⟩ := exists_sqrt_valued v hϖ0 hϖ1
  let b : Fin 2 → VFType (M := U) := ![-1, r]
  refine ⟨U, sU, hU, hc, ϖ, b, hUpt, ?_, ?_, ?_, ?_⟩
  · let w : Fin 2 → PaperI.Section2.Pointed U ϖ.val :=
      PaperI.Section2.Pointed.mk ϖ.val ∘ (fun i => (b i).val)
    refine (Formula.realize_equal (L := LRVpt) (M := PaperI.Section2.Pointed U ϖ.val)
      (t₁ := Term.func (Sum.inl Fn.vfMul) ![Term.var 1, Term.var 1]) (t₂ := tPt) (x := w)).mpr ?_
    have hmul : (Term.func (L := LRVpt) (Sum.inl Fn.vfMul) ![Term.var 1, Term.var 1]).realize
        (M := PaperI.Section2.Pointed U ϖ.val) w =
        PaperI.Section2.Pointed.mk ϖ.val (iVFMul (b 1).val (b 1).val) :=
      Term.realize_functions_apply₂ (L := LRVpt) (M := PaperI.Section2.Pointed U ϖ.val)
        (f := Sum.inl Fn.vfMul) (t₁ := Term.var 1) (t₂ := Term.var 1) (v := w)
    rw [hmul]
    change iVFMul r.val r.val = ϖ.val
    exact congrArg Subtype.val ((pow_two r).symm.trans hr2)
  · exact valuation_neg_one v
  · intro y hy
    let D := SpecialTransformations.Section3.vfDefinableClosureField (M := U) {r.val}
    have hr_dcl : r ∈ D :=
      SpecialTransformations.Section3.definableClosureAt_of_mem (Set.mem_singleton r.val) r.property
    have hm1_dcl : (-1 : VFType (M := U)) ∈ D := D.neg_mem D.one_mem
    have hS : insert ϖ.val (Set.range fun i => (b i).val) ⊆
        SpecialTransformations.Section3.definableClosure {r.val} := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
      · exact ⟨.vf, hr2 ▸ pow_mem hr_dcl 2⟩
      · fin_cases i
        · exact ⟨.vf, hm1_dcl⟩
        · exact ⟨.vf, hr_dcl⟩
    have hy_r : y.val ∈ pointedBase hc r.val := by
      have hy' := SpecialTransformations.Section3.definableClosure_mono hS hy
      rwa [SpecialTransformations.Section3.definableClosure_idempotent] at hy'
    have hHinFor := hH U hU00 (ratField r)
    have hHin : SpecializingHK.PaperI.Section4.HenselizationInput r :=
      ⟨hHinFor.henselian, hHinFor.immediate_value, hHinFor.immediate_residue, hHinFor.conjugate⟩
    exact not_sq_sub_neg_one_lt_one v (ratCast_value_one hU00)
      (pointedBase_residue hc r hU00 hκ hsat hr0 hr1 hHin y hy_r)
  · refine ⟨r, ?_, hr0, ?_⟩
    · exact SpecialTransformations.Section3.subset_definableClosure
        (insert ϖ.val (Set.range fun i => (b i).val))
        (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
    · rw [← hr2, map_pow]

end SpecializingHK.PaperIII
