import SpecializingHK.PaperIII.Section5.Core
import SpecializingHK.PaperIII.Section5.Reduction

/-!
# Paper III, Section 5: the statements in the paper's numbering

Proposition 5.1 of `paper/motivic-fourier.tex`, "Points with large residue characteristic".

Encodings (those of paper I, §4.1):
* `𝕌` is a model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` (`ACVFpt`), given as an `L_RV`-structure with the point `ϖ`;
  `VFType (M := 𝕌)` is its sort `VF` and `Section3.ambientValuation` the valuation compatible with
  the language;
* a quantifier-free `L_RV(ϖ)`-formula `φ(y)` in `n` variables of sort `VF` is an
  `LRVpt.Formula (Fin n)` with `IsQF`, and `𝕌 ⊨ φ(b)` is `Holds ϖ φ b`;
* `𝔏` is paper I's `PointedLocalField`, with `p_L = L.p`, the valuation `vL L.carrier` and the point
  `L.point = ϖ_L`;
* `𝕊_ϖ⟨b⟩ = dcl(ϖ, b)` is paper I's `generatedBase hc ϖ b`, and `F = VF(𝕊_ϖ⟨b⟩)` its elements of sort
  `VF`. Valuations are Mathlib's multiplicative ones (`v x < 1` is the paper's `v(x) > 0`):
  "`v(ϖ) ∉ 2Γ_F`" says that `v(ϖ)` is not the square of the value of a nonzero element of `F`, and
  "the residue of `b_1` is not a square in `k_F`" that no `y ∈ F` has `v(y² - b_1) < 1`.

The literature inputs are explicit hypotheses (`Hypotheses.lean`): the henselization input
(Engler–Prestel) for both items, and for (2) the Lang–Weil estimate, EGA IV₃ 9.7.7 and the
Chebotarev density theorem in its quadratic case.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section6
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4
open SpecializingHK.PaperI.Section3 (ambientValuation)

namespace SpecializingHK.PaperIII

open Section5

private theorem native_point {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (ϖ : VFType (M := U)) (hϖ : Models ϖ.val pointAxiom) :
    (nativeVFEquiv U).symm ϖ ≠ 0 ∧ nativeValuation U ((nativeVFEquiv U).symm ϖ) < 1 := by
  have hv (x y : NativeField.VF U) :
      NativeValuation.predV x y ↔ nativeValuation U x ≤ nativeValuation U y :=
    SpecialTransformations.Section3.Values.presentation_compatible
      (nativeVFEquiv U x) (nativeVFEquiv U y)
  obtain ⟨a, ha, ha0, ha1⟩ := (models_point_iff_native (nativeValuation U) hv ϖ.val).mp hϖ
  have he : a = (nativeVFEquiv U).symm ϖ :=
    Subtype.ext (ha.trans (nativeVFEquiv_symm_val ϖ).symm)
  exact he ▸ ⟨ha0, ha1⟩

private theorem native_closure_mem_generatedBase
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) (ϖ : VFType (M := U)) {r : ℕ}
    (b : Fin r → VFType (M := U)) {y : NativeField.VF U}
    (hy : y ∈ Subfield.closure (insert ((nativeVFEquiv U).symm ϖ)
      (Set.range fun i => (nativeVFEquiv U).symm (b i)))) :
    (nativeVFEquiv U y).val ∈ generatedBase hc ϖ.val (fun i => (b i).val) := by
  let e := nativeVFEquiv U
  have hclosure : Subfield.closure (insert (e.symm ϖ) (Set.range fun i => e.symm (b i))) ≤
      (Subfield.closure (insert ϖ (Set.range b))).comap e.toRingHom := by
    apply Subfield.closure_le.mpr
    intro x hx
    apply Subfield.mem_comap.mpr
    apply Subfield.subset_closure
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
    · exact Set.mem_insert_iff.mpr (Or.inl (e.apply_symm_apply ϖ))
    · exact Set.mem_insert_of_mem _ ⟨i, (e.apply_symm_apply (b i)).symm⟩
  have hdcl : Subfield.closure (insert ϖ (Set.range b)) ≤
      SpecialTransformations.Section3.vfDefinableClosureField
        (insert ϖ.val (Set.range fun i => (b i).val)) :=
    subfieldClosure_le_dclField fun x hx => by
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
  exact ⟨.vf, hdcl (Subfield.mem_comap.mp (hclosure hy))⟩

private theorem exists_uniformizer_odd_point (L : PointedLocalField)
    (hns : ∀ y : L.carrier, vL L.carrier L.point ≠ vL L.carrier y ^ 2) :
    ∃ (π : L.carrier) (k : ℤ), vL L.carrier π < 1 ∧
      (∀ x : L.carrier, x ≠ 0 → ∃ m : ℤ, vL L.carrier x = vL L.carrier π ^ m) ∧
      Odd k ∧ vL L.carrier L.point = vL L.carrier π ^ k := by
  obtain ⟨π, hπ0, hπ⟩ := exists_uniformizer (L := L.carrier)
  have hπ1 : vL L.carrier π < 1 := (vL_lt_one_iff hπ0).mpr (hπ ▸ Int.zero_lt_one)
  have hpow (x : L.carrier) (hx : x ≠ 0) :
      vL L.carrier x = vL L.carrier π ^ ordZ L.carrier x := by
    rw [← map_zpow₀]
    apply (vL_eq_iff hx (zpow_ne_zero _ hπ0)).mpr
    have horder (m : ℤ) : ordZ L.carrier (π ^ m) = m * ordZ L.carrier π := by
      simp only [ordZ, map_zpow₀, WithZero.log_zpow, Int.zsmul_eq_mul, mul_neg]
    rw [horder, hπ, mul_one]
  have hk : Odd (ordZ L.carrier L.point) := by
    by_contra h
    obtain ⟨m, hm⟩ := Int.not_odd_iff_even.mp h
    apply hns (π ^ m)
    rw [hpow L.point L.isPoint.1, hm, map_zpow₀,
      zpow_add₀ ((vL L.carrier).ne_zero_iff.mpr hπ0), pow_two]
  exact ⟨π, ordZ L.carrier L.point, hπ1, fun x hx => ⟨_, hpow x hx⟩,
    hk, hpow L.point L.isPoint.1⟩

/-- **Proposition 5.1 (1).** Let `φ(y)` be a quantifier-free `L_RV(ϖ)`-formula in variables of sort
`VF` and `b` a tuple in `𝕌` with `𝕌 ⊨ φ(b)`. For every `N` there are `L ∈ 𝔏` with `p_L > N` and a
tuple `b'` in `L` with `L ⊨ φ(b')`. -/
theorem proposition_5_1_1 (hH : HenselizationInput)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] (ϖ : VFType (M := U))
    (hU : ModelsTheory ϖ.val ACVFpt) {n : ℕ} (φ : LRVpt.Formula (Fin n)) (hφ : φ.IsQF)
    (b : Fin n → VFType (M := U)) (hφb : Holds ϖ.val φ (fun i => (b i).val)) (N : ℕ) :
    ∃ L : PointedLocalField, N < L.p ∧
      ∃ b' : Fin n → L.carrier, Holds L.pt φ (fun i => (Sum.inl (b' i) : L.K)) := by
  obtain ⟨h00, hnat, hpoint⟩ := (modelsTheory_ACVFpt_iff ϖ.val).mp hU
  obtain ⟨hϖ0, hϖ1⟩ := native_point ϖ hpoint
  let := isAlgClosed_nativeVF (U := U)
  exact core_one (nativeValuation U) hH (nativeValuation_natCast h00)
    ((nativeVFEquiv U).symm ϖ) hϖ0 hϖ1 φ hφ (fun i => (nativeVFEquiv U).symm (b i))
    ((holds_vfrv_iff hnat ϖ φ b).mpr hφb) N

/-- **Proposition 5.1 (2).** Suppose in addition that `v(ϖ) ∉ 2Γ_F` and that the first coordinate
`b_1` of `b` is a unit whose residue is not a square in `k_F`, where `F = VF(𝕊_ϖ⟨b⟩)`. Then in (1) one
can moreover require that `v_L(ϖ_L)` is odd (in terms of a uniformizer `π` of `L`:
`v_L(ϖ_L) = v_L(π)^k` with `k` odd) and that `b'_1` is a unit whose residue is not a square in the
residue field of `L`. -/
theorem proposition_5_1_2 (hH : HenselizationInput) (hLW : LangWeil)
    (hEGA : GeometricIntegralityOfFibres) (hC : ChebotarevQuadratic)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] (hc : CanonicalStructure.IsCanonical (M := U))
    (ϖ : VFType (M := U)) (hU : ModelsTheory ϖ.val ACVFpt) {n : ℕ}
    (φ : LRVpt.Formula (Fin (n + 1))) (hφ : φ.IsQF) (b : Fin (n + 1) → VFType (M := U))
    (hφb : Holds ϖ.val φ (fun i => (b i).val))
    (hϖ2 : ∀ y : VFType (M := U), y.val ∈ generatedBase hc ϖ.val (fun i => (b i).val) → y ≠ 0 →
      SpecializingHK.PaperI.Section3.ambientValuation ϖ ≠
        SpecializingHK.PaperI.Section3.ambientValuation y ^ 2)
    (hb1 : SpecializingHK.PaperI.Section3.ambientValuation (b 0) = 1)
    (hb2 : ∀ y : VFType (M := U), y.val ∈ generatedBase hc ϖ.val (fun i => (b i).val) →
      ¬ SpecializingHK.PaperI.Section3.ambientValuation (y ^ 2 - b 0) < 1) (N : ℕ) :
    ∃ L : PointedLocalField, N < L.p ∧
      (∃ (π : L.carrier) (k : ℤ), vL L.carrier π < 1 ∧
        (∀ x : L.carrier, x ≠ 0 → ∃ m : ℤ, vL L.carrier x = vL L.carrier π ^ m) ∧
        Odd k ∧ vL L.carrier L.point = vL L.carrier π ^ k) ∧
      ∃ b' : Fin (n + 1) → L.carrier, Holds L.pt φ (fun i => (Sum.inl (b' i) : L.K)) ∧
        vL L.carrier (b' 0) = 1 ∧ ∀ z : L.carrier, ¬ vL L.carrier (z ^ 2 - b' 0) < 1 := by
  obtain ⟨h00, hnat, hpoint⟩ := (modelsTheory_ACVFpt_iff ϖ.val).mp hU
  obtain ⟨hϖ0, hϖ1⟩ := native_point ϖ hpoint
  let := isAlgClosed_nativeVF (U := U)
  let e := nativeVFEquiv U
  let ϖK := e.symm ϖ
  let bK := fun i => e.symm (b i)
  have hϖK : nativeValuation U ϖK = ambientValuation ϖ :=
    congrArg ambientValuation (e.apply_symm_apply ϖ)
  have hbK (i : Fin (n + 1)) : e (bK i) = b i := e.apply_symm_apply (b i)
  have hϖ2K : ∀ y ∈ Subfield.closure (insert ϖK (Set.range bK)),
      nativeValuation U ϖK ≠ nativeValuation U y ^ 2 := by
    intro y hy
    by_cases hy0 : y = 0
    · subst y
      have hz : nativeValuation U (0 : NativeField.VF U) ^ 2 = 0 :=
        (congrArg (fun a => a ^ (2 : ℕ)) (nativeValuation U).map_zero).trans
          (zero_pow (by decide))
      exact fun h => ((nativeValuation U).ne_zero_iff.mpr hϖ0) (h.trans hz)
    · rw [hϖK]
      have hey : e y ≠ 0 := fun h => hy0 (e.injective (h.trans e.map_zero.symm))
      exact hϖ2 (e y) (native_closure_mem_generatedBase hc ϖ b hy) hey
  have hb1K : nativeValuation U (bK 0) = 1 := by
    change ambientValuation (e (bK 0)) = 1
    rwa [hbK]
  have hb2K : ∀ y ∈ Subfield.closure (insert ϖK (Set.range bK)),
      ¬ nativeValuation U (y ^ 2 - bK 0) < 1 := by
    intro y hy
    change ¬ ambientValuation (e (y ^ 2 - bK 0)) < 1
    have heq : e (y ^ 2 - bK 0) = e y ^ 2 - b 0 :=
      (e.map_sub (y ^ 2) (bK 0)).trans (congrArg₂ (· - ·) (e.map_pow y 2) (hbK 0))
    exact heq.symm ▸ hb2 (e y) (native_closure_mem_generatedBase hc ϖ b hy)
  obtain ⟨L, hLp, hLns, hLb⟩ := core_two (nativeValuation U) hH
    (residueChoiceTwo hLW hEGA hC) (nativeValuation_natCast h00) ϖK hϖ0 hϖ1 φ hφ bK
    ((holds_vfrv_iff hnat ϖ φ b).mpr hφb) hϖ2K hb1K hb2K N
  exact ⟨L, hLp, exists_uniformizer_odd_point L hLns, hLb⟩

/-- **Proposition 5.1**, items (1) and (2). -/
theorem proposition_5_1 :
    (type_of% @proposition_5_1_1) ∧ (type_of% @proposition_5_1_2) :=
  ⟨@proposition_5_1_1, @proposition_5_1_2⟩

end SpecializingHK.PaperIII
