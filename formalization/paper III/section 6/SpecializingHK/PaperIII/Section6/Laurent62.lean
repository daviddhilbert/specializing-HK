import SpecializingHK.PaperIII.Section4.Paper
import SpecializingHK.PaperIII.Section5.ResidueMaps
import SpecializingHK.PaperI.Section6.FixedRootAmbient

/-!
# Paper III, Section 6: Remark 6.1 (2) — realizations over `k((t))` and other embeddings

Formalization of Remark 6.1 (2) of paper III (`paper/motivic-fourier.tex`):

* For an embedding `E = ℚ(ϑ) ⊆ k` and the transports `ϖ ↦ α t^m` (`α ∈ k^×`, `m ≥ 1`), the
  realizations over `k((t))` of classes over `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` are given by Corollary 4.16
  (`remark_6_1_2_transports`).
* On `k((t))` (and through `LaurentSetting.ctK` on `VF(K) ⊆ VF(𝕌)`),
  ```
  ct((t + t²)⁻¹) = -1,    ct((α t^m)⁻¹) = 0   (α ≠ 0, m ≥ 1)
  ```
  (`ct_inv_tPlusSq`, `ct_inv_atm`, `ctK_inv_tPlusSq`, `ctK_inv_atm`).
* In the setting of Corollary 4.16 (1), there is an automorphism `τ` of `𝕌` with `τ(ϑ) = ϑ` and
  `τ(ϖ) = t + t²`; its restriction to `𝕊_{E,ϖ}` does not depend on `τ`, fixes `E`, and maps
  `𝕊_{E,ϖ}` onto `dcl(ϑ, t + t²) ⊆ K`. Under `τ`, the phase of `exp(1/ϖ)` is
  `ct(τ(1/ϖ)) = -1`, whereas for every transport `σ` sending `ϖ ↦ α t^m` (`α ≠ 0`, `m ≥ 1`)
  it is `ct(σ(1/ϖ)) = 0` (`remark_6_1_2_other_embedding`).
* Under the induced exponential realizations `μ^exp : KCC_{𝕊_{E,ϖ}} → 𝐊^exp_k` (built from
  `transportKCC`, base change to `K`, and `μ^exp_K`), the class `exp(1/ϖ)` maps to `[Spec k, -1]`
  and `[Spec k, 0]` respectively (`remark_6_1_2_phase`), which are distinct in `𝐊^exp_k`
  (`expPoint_neg_one_ne_zero`, proved via `ExpModel.T_eq_of_cls_eq`).

## Encodings

The encodings of Section 4 (`LaurentSetting`, `ct`, `ctK`, `expPoint`, `autVF`, `transportKRC`,
`transportKCC`, `muExpK`) and paper I, Section 6 (`PrimitivePolynomial`, `rootBase`, `rootField`,
`rootBaseVF`) are used unchanged. The paper's `t + t²` in `k((t))` and `VF(K)` is written
`tPlusSq k = laurentT k + laurentT k ^ 2` and `tPlusSqK L = L.t + L.t ^ 2`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open AlgebraicGeometry CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3
open FourierSection2 FourierSection3 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section6

/-! ## First sentence: restatement of Corollary 4.16 -/

/-- **Remark 6.1 (2), first sentence.** For an embedding `E = ℚ(ϑ) ⊆ k` and the transports
`ϖ ↦ α t^m` (`α ∈ k^×`, `m ≥ 1`), the realizations over `k((t))` of classes over
`𝕊_{E,ϖ} = dcl(ϑ, ϖ)` are given by Corollary 4.16 (`SpecializingHK.PaperIII.corollary_4_16`),
bundling `LaurentSetting.corollary_4_16_1`, `corollary_4_16_2`, `corollary_4_16_bases`,
`corollary_4_16_3`, and the transport properties of `KRC` and `KCC`, with the same hypotheses. -/
theorem remark_6_1_2_transports :
    (type_of% @Section4.LaurentSetting.corollary_4_16_1) ∧
      (type_of% @Section4.LaurentSetting.corollary_4_16_2) ∧
      (type_of% @Section4.LaurentSetting.corollary_4_16_bases) ∧
      (type_of% @Section4.LaurentSetting.corollary_4_16_3) ∧
      (type_of% @Section4.transportKRC_cls) ∧ (type_of% @Section4.transportKRC_congr) ∧
      (type_of% @Section4.transportFn_value) ∧ (type_of% @Section4.transportFn_mem_fnVOIdeal) ∧
      (type_of% @Section4.transportKCC_mk) ∧
      (type_of% @Section4.transportKCC_toKCC) ∧ (type_of% @Section4.transportKCC_exp) ∧
      (type_of% @Section4.transportKCC_congr) :=
  SpecializingHK.PaperIII.corollary_4_16

/-! ## Constant-term computations on `k((t))` and `VF(K)` -/

section ConstantTerm

variable {k : Type} [Field k]

/-- The element `t + t² ∈ k((t))`. -/
abbrev tPlusSq (k : Type) [Field k] : LaurentSeries k :=
  Section4.laurentT k + Section4.laurentT k ^ 2

private theorem laurentT_pow (m : ℕ) :
    (Section4.laurentT k) ^ m = HahnSeries.single (m : ℤ) (1 : k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Section4.laurentT, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]

private theorem laurentC_mul_laurentT_pow (α : k) (m : ℕ) :
    HahnSeries.C α * (Section4.laurentT k) ^ m = HahnSeries.single (m : ℤ) α := by
  rw [laurentT_pow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

private theorem ofPowerSeries_X :
    HahnSeries.ofPowerSeries ℤ k (PowerSeries.X : PowerSeries k) = Section4.laurentT k :=
  HahnSeries.ofPowerSeries_X (Γ := ℤ) (R := k)

private theorem one_add_laurentT_ne_zero : (1 : LaurentSeries k) + Section4.laurentT k ≠ 0 := by
  apply HahnSeries.ne_zero_of_coeff_ne_zero (g := (0 : ℤ))
  simp [Section4.laurentT, HahnSeries.coeff_single_of_ne (show (0 : ℤ) ≠ 1 by decide)]

/-- `t + t² ≠ 0` in `k((t))`. -/
theorem tPlusSq_ne_zero : tPlusSq k ≠ 0 := by
  have hfac : tPlusSq k = Section4.laurentT k * (1 + Section4.laurentT k) := by
    unfold tPlusSq; ring
  rw [hfac]
  exact mul_ne_zero (HahnSeries.single_ne_zero one_ne_zero) one_add_laurentT_ne_zero

/-- The order of `t + t²` in `k((t))` is `1`. -/
theorem tPlusSq_order : (tPlusSq k).order = 1 := by
  have hsq : (Section4.laurentT k) ^ 2 = HahnSeries.single (2 : ℤ) (1 : k) := laurentT_pow 2
  have hcoeff1 : (tPlusSq k).coeff 1 = 1 := by
    rw [tPlusSq, hsq, Section4.laurentT, HahnSeries.coeff_add, HahnSeries.coeff_single_same,
      HahnSeries.coeff_single_of_ne (show (1 : ℤ) ≠ 2 by decide), add_zero]
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [hcoeff1]; exact one_ne_zero)
  · by_contra hlt
    push Not at hlt
    let n : ℤ := (tPlusSq k).order
    have hzero : (tPlusSq k).coeff n = 0 := by
      rw [tPlusSq, hsq, Section4.laurentT, HahnSeries.coeff_add,
        HahnSeries.coeff_single_of_ne (ne_of_lt hlt),
        HahnSeries.coeff_single_of_ne (ne_of_lt (lt_trans hlt (by decide : (1 : ℤ) < 2))),
        add_zero]
    exact (HahnSeries.coeff_order_eq_zero.not.mpr tPlusSq_ne_zero) hzero

private theorem ct_inv_one_add_laurentT :
    Section4.ct (((1 : LaurentSeries k) + Section4.laurentT k)⁻¹) = 1 := by
  let u : PowerSeries k := 1 + PowerSeries.X
  have hu0 : PowerSeries.constantCoeff u = 1 := by
    simp [u, map_add, PowerSeries.constantCoeff_X]
  have hu : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (hu0.symm ▸ isUnit_one)
  let v : PowerSeries k := ↑hu.unit⁻¹
  have huv : u * v = 1 := hu.unit.mul_inv
  have hv0 : PowerSeries.constantCoeff v = 1 := by
    have h := congrArg (PowerSeries.constantCoeff (R := k)) huv
    rw [map_mul, map_one, hu0, one_mul] at h
    exact h
  have hof_u : HahnSeries.ofPowerSeries ℤ k u = 1 + Section4.laurentT k := by
    simp only [u, map_add, map_one, ofPowerSeries_X]
  have hmul : (1 + Section4.laurentT k) * HahnSeries.ofPowerSeries ℤ k v = 1 := by
    rw [← hof_u, ← map_mul, huv, map_one]
  have hinv : ((1 : LaurentSeries k) + Section4.laurentT k)⁻¹ = HahnSeries.ofPowerSeries ℤ k v :=
    inv_eq_of_mul_eq_one_right hmul
  rw [hinv, Section4.ct_eq_constantCoeff, hv0]

/-- **Remark 6.1 (2), constant term of `1/(t + t²)`.** On `k((t))`,
```
  ct((t + t²)⁻¹) = -1.
```
-/
theorem ct_inv_tPlusSq : Section4.ct ((tPlusSq k)⁻¹) = -1 := by
  have ht0 : Section4.laurentT k ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have h1t0 : (1 : LaurentSeries k) + Section4.laurentT k ≠ 0 := one_add_laurentT_ne_zero
  have hpf : (tPlusSq k)⁻¹ = (Section4.laurentT k)⁻¹ + -((1 + Section4.laurentT k)⁻¹) := by
    apply inv_eq_of_mul_eq_one_right
    have hfac : tPlusSq k = Section4.laurentT k * (1 + Section4.laurentT k) := by
      unfold tPlusSq; ring
    rw [hfac, mul_add, mul_neg]
    have h1 : Section4.laurentT k * (1 + Section4.laurentT k) * (Section4.laurentT k)⁻¹ =
        1 + Section4.laurentT k := by
      rw [mul_right_comm, mul_inv_cancel₀ ht0, one_mul]
    have h2 : Section4.laurentT k * (1 + Section4.laurentT k) * (1 + Section4.laurentT k)⁻¹ =
        Section4.laurentT k := by
      rw [mul_assoc, mul_inv_cancel₀ h1t0, mul_one]
    rw [h1, h2]
    ring
  have hct_tinv : Section4.ct ((Section4.laurentT k)⁻¹) = 0 := by
    rw [Section4.ct, Section4.laurentT, HahnSeries.inv_single, inv_one,
      HahnSeries.coeff_single_of_ne (by decide)]
  rw [hpf, Section4.ct_add, hct_tinv, zero_add]
  change (-((1 : LaurentSeries k) + Section4.laurentT k)⁻¹).coeff 0 = -1
  rw [HahnSeries.coeff_neg]
  exact congrArg (-·) ct_inv_one_add_laurentT

/-- **Remark 6.1 (2), constant term of `1/(α t^m)`.** For `α ∈ k^×` and `m ≥ 1`, on `k((t))`,
```
  ct((α t^m)⁻¹) = 0.
```
-/
theorem ct_inv_atm {α : k} (_hα : α ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    Section4.ct ((HahnSeries.C α * Section4.laurentT k ^ m)⁻¹) = 0 := by
  rw [laurentC_mul_laurentT_pow, Section4.ct, HahnSeries.inv_single,
    HahnSeries.coeff_single_of_ne (by omega)]

end ConstantTerm

section ConstantTermK

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : Section4.LaurentSetting k M)

/-- The image `t + t² ∈ VF(K) ⊆ VF(𝕌)`. -/
abbrev tPlusSqK : VFType (M := M) := L.t + L.t ^ 2

theorem tPlusSqK_eq_ι : tPlusSqK L = L.ι (tPlusSq k) := by
  unfold tPlusSqK tPlusSq Section4.LaurentSetting.t
  rw [map_add, map_pow]

theorem tPlusSqK_ne_zero : tPlusSqK L ≠ 0 := by
  rw [tPlusSqK_eq_ι]
  exact (map_ne_zero L.ι).mpr tPlusSq_ne_zero

theorem ambientValuation_tPlusSqK :
    PaperI.Section3.ambientValuation (tPlusSqK L) = PaperI.Section3.ambientValuation L.t := by
  rw [tPlusSqK_eq_ι, L.val_ι (tPlusSq k) tPlusSq_ne_zero, tPlusSq_order, zpow_one]
  rfl

theorem ambientValuation_tPlusSqK_lt_one :
    PaperI.Section3.ambientValuation (tPlusSqK L) < 1 := by
  rw [ambientValuation_tPlusSqK]
  exact L.ambientValuation_t_lt_one

theorem inv_tPlusSqK_mem : ((tPlusSqK L)⁻¹).val ∈ (L.S.base : Set M) := by
  refine (L.base_vf (tPlusSqK L)⁻¹).mpr ⟨(tPlusSq k)⁻¹, ?_⟩
  rw [map_inv₀, tPlusSqK_eq_ι]

theorem inv_atm_mem (α : k) (m : ℕ) : ((L.atm α m)⁻¹).val ∈ (L.S.base : Set M) := by
  refine (L.base_vf (L.atm α m)⁻¹).mpr ⟨(HahnSeries.C α * Section4.laurentT k ^ m)⁻¹, ?_⟩
  rw [map_inv₀, map_mul, map_pow]
  rfl

private theorem ctK_congr {a b : VFType (M := M)} (hab : a = b)
    (ha : a.val ∈ (L.S.base : Set M)) (hb : b.val ∈ (L.S.base : Set M)) :
    L.ctK a ha = L.ctK b hb := by
  subst hab
  rfl

private theorem ctK_ι_apply (a : LaurentSeries k) (ha : (L.ι a).val ∈ (L.S.base : Set M)) :
    L.ctK (L.ι a) ha = Section4.ct a := by
  unfold Section4.LaurentSetting.ctK
  exact congrArg Section4.ct (L.ι.injective ((L.base_vf (L.ι a)).mp ha).choose_spec)

/-- **Remark 6.1 (2), `ctK` at `(t + t²)⁻¹`.** Through `LaurentSetting.ctK`, the constant term of
`(t + t²)⁻¹ ∈ VF(K)` is `-1`. -/
theorem ctK_inv_tPlusSq (hmem : ((tPlusSqK L)⁻¹).val ∈ (L.S.base : Set M)) :
    L.ctK (tPlusSqK L)⁻¹ hmem = -1 := by
  have heq : (tPlusSqK L)⁻¹ = L.ι ((tPlusSq k)⁻¹) := by
    rw [map_inv₀, tPlusSqK_eq_ι]
  have hmem' : (L.ι ((tPlusSq k)⁻¹)).val ∈ (L.S.base : Set M) := by
    rwa [← heq]
  rw [ctK_congr L heq hmem hmem', ctK_ι_apply, ct_inv_tPlusSq]

/-- **Remark 6.1 (2), `ctK` at `(α t^m)⁻¹`.** For `α ≠ 0` and `m ≥ 1`, through
`LaurentSetting.ctK`, the constant term of `(α t^m)⁻¹ ∈ VF(K)` is `0`. -/
theorem ctK_inv_atm {α : k} (hα : α ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (hmem : ((L.atm α m)⁻¹).val ∈ (L.S.base : Set M)) :
    L.ctK (L.atm α m)⁻¹ hmem = 0 := by
  have heq : (L.atm α m)⁻¹ = L.ι ((HahnSeries.C α * Section4.laurentT k ^ m)⁻¹) := by
    rw [map_inv₀, map_mul, map_pow]
    rfl
  have hmem' : (L.ι ((HahnSeries.C α * Section4.laurentT k ^ m)⁻¹)).val ∈ (L.S.base : Set M) := by
    rwa [← heq]
  rw [ctK_congr L heq hmem hmem', ctK_ι_apply, ct_inv_atm hα hm]

end ConstantTermK

/-! ## Second sentence: the embedding `ϖ ↦ t + t²` and comparison of phases -/

section OtherEmbedding

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : Section4.LaurentSetting k M)

private theorem inv_mem_rootBase (ϖ θ : VFType (M := M)) :
    (ϖ⁻¹).val ∈ (PaperI.Section6.rootBase L.hc ϖ.val θ.val : Set M) :=
  (PaperI.Section6.rootBaseVF L.hc ϖ.val θ.val).inv_mem
    (PaperI.Section6.mem_rootBaseVF_left L.hc ϖ θ)

/-- **Remark 6.1 (2), second sentence (`ϖ ↦ t + t²` vs `ϖ ↦ α t^m`).**
In the setting of Corollary 4.16 (1):

(i) `D` is a primitive polynomial with irreducible `ℚ`-lift defining `E = ℚ(ϑ)` and `θ ∈ k`
    satisfies `D.P(ϑ) = 0` for `ϑ = L.constK θ`;
(ii) `ϖ ∈ VF(𝕌)` satisfies `ϖ ≠ 0` and `v(ϖ) < 1` (multiplicative valuation, i.e. `ϖ ∈ 𝔪 \ 0`).

Then:

1. There exists an automorphism `τ : 𝕌 ≃[LRV] 𝕌` with `τ(ϑ) = ϑ` and `τ(ϖ) = t + t²` (where
   `t + t² = L.t + L.t ^ 2` is the image of `t + t² ∈ k((t))` in `VF(𝕌)`).
2. The restriction of `τ` to `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` (`PaperI.Section6.rootBase`) does not depend on
   the choice of `τ`.
3. Any such `τ` fixes `E = ℚ(ϑ)`, maps `𝕊_{E,ϖ}` onto `dcl(ϑ, t + t²) ⊆ K`, and sends `ϖ⁻¹` into
   `VF(K)` with constant term `ct(τ(ϖ⁻¹)) = -1`.
4. By contrast, for every `α ∈ k^×` and `m ≥ 1`, there exists an automorphism `σ` with `σ(ϑ) = ϑ`
   and `σ(ϖ) = α t^m`, and every such `σ` sends `ϖ⁻¹` into `VF(K)` with constant term
   `ct(σ(ϖ⁻¹)) = 0` (`≠ -1`).

No henselization input beyond the ambient `LaurentSetting` is needed. -/
theorem remark_6_1_2_other_embedding
    (D : PaperI.Section6.PrimitivePolynomial) (θ : k)
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) (L.constK θ) = 0)
    (ϖ : VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : PaperI.Section3.ambientValuation ϖ < 1) :
    (∃ τ : M ≃[LRV] M,
      τ (L.constK θ).val = (L.constK θ).val ∧ τ ϖ.val = (tPlusSqK L).val) ∧
    (∀ τ τ' : M ≃[LRV] M,
      τ (L.constK θ).val = (L.constK θ).val → τ ϖ.val = (tPlusSqK L).val →
      τ' (L.constK θ).val = (L.constK θ).val → τ' ϖ.val = (tPlusSqK L).val →
      ∀ s ∈ (PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val : Set M), τ s = τ' s) ∧
    (∀ τ : M ≃[LRV] M,
      τ (L.constK θ).val = (L.constK θ).val → τ ϖ.val = (tPlusSqK L).val →
      (∀ x ∈ PaperI.Section6.rootField (L.constK θ), Section4.autVF τ x = x) ∧
      τ '' (PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val : Set M) =
        (PaperI.Section6.rootBase L.hc (tPlusSqK L).val (L.constK θ).val : Set M) ∧
      PaperI.Section6.rootBase L.hc (tPlusSqK L).val (L.constK θ).val ≤ L.S.base ∧
      ∃ hmem : (Section4.autVF τ ϖ⁻¹).val ∈ (L.S.base : Set M),
        L.ctK (Section4.autVF τ ϖ⁻¹) hmem = -1) ∧
    (∀ (α : k), α ≠ 0 → ∀ (m : ℕ), 1 ≤ m →
      (∃ σ : M ≃[LRV] M,
        σ (L.constK θ).val = (L.constK θ).val ∧ σ ϖ.val = (L.atm α m).val) ∧
      ∀ σ : M ≃[LRV] M,
        σ (L.constK θ).val = (L.constK θ).val → σ ϖ.val = (L.atm α m).val →
        ∃ hmem : (Section4.autVF σ ϖ⁻¹).val ∈ (L.S.base : Set M),
          L.ctK (Section4.autVF σ ϖ⁻¹) hmem = 0) := by
  have hM_ϖ := Section4.TransportsAux.modelsTheory_ACVFpt_of_lt_one L.hc L.S.model00 ϖ hϖ hϖ1
  have hM_tp := Section4.TransportsAux.modelsTheory_ACVFpt_of_lt_one L.hc L.S.model00
    (tPlusSqK L) (tPlusSqK_ne_zero L) (ambientValuation_tPlusSqK_lt_one L)
  have hroot : PaperI.Section6.IsVFRoot D.P (L.constK θ).val :=
    (PaperI.Section6.isVFRoot_vfType_iff D.P (L.constK θ)).mpr hθ
  have hcard : Cardinal.mk (Fin 2) < L.S.κ :=
    (Cardinal.lt_aleph0_of_finite (Fin 2)).trans L.S.uncountable
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpe : PartialElementary ![ϖ.val, (L.constK θ).val] ![(tPlusSqK L).val, (L.constK θ).val] :=
      fun φ a => PaperI.Section6.realize_boundedFormula_iff_of_root D.P D.irrQ hM_ϖ hM_tp
        hroot hroot φ a
    obtain ⟨τ, hτ⟩ := L.S.homogeneous (Fin 2)
      ![ϖ.val, (L.constK θ).val] ![(tPlusSqK L).val, (L.constK θ).val] hcard hpe
    exact ⟨τ, hτ 1, hτ 0⟩
  · intro τ τ' hτθ hτϖ hτ'θ hτ'ϖ s hs
    refine Section4.TransportsAux.eqOn_definableClosure L.hc τ τ'
      (S := {ϖ.val, (L.constK θ).val}) ?_ s hs
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hτϖ.trans hτ'ϖ.symm
    · rw [Set.mem_singleton_iff.mp hx]
      exact hτθ.trans hτ'θ.symm
  · intro τ hτθ hτϖ
    have hfixE : ∀ x ∈ PaperI.Section6.rootField (L.constK θ), Section4.autVF τ x = x := by
      let Efix : Subfield (VFType (M := M)) :=
        { carrier := {x | Section4.autVF τ x = x}
          mul_mem' := fun {a b} ha hb => by
            change Section4.TransportsAux.autVF' τ (a * b) = a * b
            rw [Section4.TransportsAux.autVF'_mul]; exact congrArg₂ (· * ·) ha hb
          one_mem' := Section4.TransportsAux.autVF'_one τ
          add_mem' := fun {a b} ha hb => by
            change Section4.TransportsAux.autVF' τ (a + b) = a + b
            rw [Section4.TransportsAux.autVF'_add]; exact congrArg₂ (· + ·) ha hb
          zero_mem' := Section4.TransportsAux.autVF'_zero τ
          neg_mem' := fun {a} ha => by
            change Section4.TransportsAux.autVF' τ (-a) = -a
            rw [Section4.TransportsAux.autVF'_neg]; exact congrArg (-·) ha
          inv_mem' := fun a ha => by
            change Section4.TransportsAux.autVF' τ a⁻¹ = a⁻¹
            rw [Section4.TransportsAux.autVF'_inv]
            exact congrArg (·⁻¹) ha }
      have hle : PaperI.Section6.rootField (L.constK θ) ≤ Efix := by
        apply Subfield.closure_le.mpr
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact Subtype.ext hτθ
      exact fun x hx => hle hx
    have hpair : τ '' ({ϖ.val, (L.constK θ).val} : Set M) = {(tPlusSqK L).val, (L.constK θ).val} := by
      simp [hτϖ, hτθ]
    have himg : τ '' (PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val : Set M) =
        (PaperI.Section6.rootBase L.hc (tPlusSqK L).val (L.constK θ).val : Set M) :=
      Section4.TransportsAux.image_definableClosure L.hc τ hpair
    have hleK : PaperI.Section6.rootBase L.hc (tPlusSqK L).val (L.constK θ).val ≤ L.S.base := by
      have htp_mem : (tPlusSqK L).val ∈ L.S.base :=
        (L.base_vf (tPlusSqK L)).mpr ⟨tPlusSq k, (tPlusSqK_eq_ι L).symm⟩
      have hθ_mem : (L.constK θ).val ∈ L.S.base :=
        (L.base_vf (L.constK θ)).mpr ⟨HahnSeries.C θ, rfl⟩
      exact PaperI.Section6.rootBase_le_of_isHenselian L.hc L.S.model00 L.henselian htp_mem hθ_mem
    have hτinv : Section4.autVF τ ϖ⁻¹ = (tPlusSqK L)⁻¹ := by
      change Section4.TransportsAux.autVF' τ ϖ⁻¹ = (tPlusSqK L)⁻¹
      rw [Section4.TransportsAux.autVF'_inv]
      exact congrArg (·⁻¹) (Subtype.ext hτϖ)
    have hmem : (Section4.autVF τ ϖ⁻¹).val ∈ (L.S.base : Set M) := by
      rw [hτinv]
      exact inv_tPlusSqK_mem L
    refine ⟨hfixE, himg, hleK, hmem, ?_⟩
    rw [ctK_congr L hτinv hmem (inv_tPlusSqK_mem L), ctK_inv_tPlusSq]
  · intro α hα m hm
    have hatm_eq : L.atm α m = L.ι (HahnSeries.C α * Section4.laurentT k ^ m) := by
      unfold Section4.LaurentSetting.atm Section4.LaurentSetting.t
      rw [map_mul, map_pow]
    have hatm0 : L.atm α m ≠ 0 := by
      rw [hatm_eq]
      exact (map_ne_zero L.ι).mpr (mul_ne_zero (HahnSeries.C_ne_zero hα)
        (pow_ne_zero m (HahnSeries.single_ne_zero one_ne_zero)))
    have hatm1 : PaperI.Section3.ambientValuation (L.atm α m) < 1 := by
      unfold Section4.LaurentSetting.atm
      rw [map_mul, map_pow, L.ambientValuation_const hα, one_mul]
      exact pow_lt_one₀ zero_le L.ambientValuation_t_lt_one (by omega)
    have hM_atm := Section4.TransportsAux.modelsTheory_ACVFpt_of_lt_one L.hc L.S.model00
      (L.atm α m) hatm0 hatm1
    refine ⟨?_, ?_⟩
    · have hpe : PartialElementary ![ϖ.val, (L.constK θ).val] ![(L.atm α m).val, (L.constK θ).val] :=
        fun φ a => PaperI.Section6.realize_boundedFormula_iff_of_root D.P D.irrQ hM_ϖ hM_atm
          hroot hroot φ a
      obtain ⟨σ, hσ⟩ := L.S.homogeneous (Fin 2)
        ![ϖ.val, (L.constK θ).val] ![(L.atm α m).val, (L.constK θ).val] hcard hpe
      exact ⟨σ, hσ 1, hσ 0⟩
    · intro σ _ hσϖ
      have hσinv : Section4.autVF σ ϖ⁻¹ = (L.atm α m)⁻¹ := by
        change Section4.TransportsAux.autVF' σ ϖ⁻¹ = (L.atm α m)⁻¹
        rw [Section4.TransportsAux.autVF'_inv]
        exact congrArg (·⁻¹) (Subtype.ext hσϖ)
      have hmem : (Section4.autVF σ ϖ⁻¹).val ∈ (L.S.base : Set M) := by
        rw [hσinv]
        exact inv_atm_mem L α m
      refine ⟨hmem, ?_⟩
      rw [ctK_congr L hσinv hmem (inv_atm_mem L α m), ctK_inv_atm L hα hm]

end OtherEmbedding

/-! ## Distinctness of `[Spec k, -1]` and `[Spec k, 0]` and the classes `μ^exp(exp(1/ϖ))` -/

section ExpClasses

private def ptPresModel {k : Type} [Field k] [CharZero k] (R : Subring k) (c : R) :
    Section4.PresModel R 0 where
  N := 0
  pieces := [⟨[], 1⟩]
  phase := MvPolynomial.C c

private def ptExpModel {k : Type} [Field k] [CharZero k] (R : Subring k) (c : R) :
    Section4.ExpModel R 0 :=
  ⟨[(1, 0, ptPresModel R c)]⟩

private theorem push_id_K0 {k : Type} [Field k] {D : Section4.ConsSet k} {e : Bool}
    (a : Section4.K0 D e) :
    Section4.K0.push (Section4.ConsSet.Hom.id D) a = a := by
  induction a using Section4.K0.induction_on with
  | zero => exact map_zero _
  | add a b ha hb => rw [map_add, ha, hb]
  | neg a ha => rw [map_neg, ha]
  | cls Y =>
    rw [Section4.K0.push_cls]
    apply Section4.K0.cls_iso
    exact ⟨Iso.refl _, by change 𝟙 _ ≫ Y.1.map = Y.1.map ≫ 𝟙 _; simp, rfl⟩

private theorem ptPresModel_carrier {k : Type} [Field k] [CharZero k] (R : Subring k) (c : R) :
    (ptPresModel R c).carrier = Set.univ := by
  ext x
  simp only [Section4.PresModel.carrier, ptPresModel, List.mem_singleton, exists_eq_left,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and, Set.mem_univ, iff_true]
  change MvPolynomial.map R.subtype 1 ∉ x.asIdeal
  rw [map_one]
  exact x.isPrime.one_notMem

private theorem consPres_cls_pt_const {k : Type} [Field k] [CharZero k]
    (P : Section4.ConsPres (Section4.ConsSet.pt k) true)
    (hN : P.N = 0) (hZ : P.Z = Set.univ) (a : k)
    (hphase : P.phase = MvPolynomial.C a) :
    P.cls = Section4.K0.phased (Section4.ConsSet.pt k) (MvPolynomial.C a)
      (fun h => absurd h (by simp)) := by
  obtain ⟨N, Z, hZc, hZover, phase, hPhaseZero⟩ := P
  cases hN
  change Z = Set.univ at hZ
  change phase = MvPolynomial.C a at hphase
  subst Z
  subst phase
  let P : Section4.ConsPres (Section4.ConsSet.pt k) true :=
    ⟨0, Set.univ, hZc, hZover, MvPolynomial.C a, hPhaseZero⟩
  have hproj : P.proj = Section4.ConsSet.Hom.id (Section4.ConsSet.pt k) := by
    have haff : Section4.affProj (k := k) 0 0 = 𝟙 (Section4.Aff k 0) := by
      rw [Section4.affProj, ← Spec.map_id]
      congr 1
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro x; simp
      · intro i; exact i.elim0
    change @Section4.ConsSet.Hom.mk k _ (Section4.ConsSet.pt k) (Section4.ConsSet.pt k)
      (Section4.affProj 0 0) _ _ =
      @Section4.ConsSet.Hom.mk k _ (Section4.ConsSet.pt k) (Section4.ConsSet.pt k)
        (𝟙 (Section4.Aff k 0)) _ _
    congr 1
  change Section4.K0.push P.proj (Section4.K0.phased (Section4.ConsSet.pt k) (MvPolynomial.C a) _) = _
  rw [hproj]
  exact push_id_K0 _

private theorem ptExpModel_cls {k : Type} [Field k] [CharZero k] (R : Subring k) (c : R) :
    (ptExpModel R c).cls = Section4.expPoint (c : k) := by
  have hpres : (ptPresModel R c).cls =
      Section4.K0.phased (Section4.ConsSet.pt k) (MvPolynomial.C (c : k))
        (fun h => absurd h (by simp)) :=
    consPres_cls_pt_const (ptPresModel R c).toConsPres rfl (ptPresModel_carrier R c) (c : k)
      (MvPolynomial.map_C R.subtype c)
  simp only [ptExpModel, Section4.ExpModel.cls, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Int.cast_one, one_mul, Section4.KL, Section4.KR.L_zero_eq_one,
    hpres, Section4.expPoint]

private theorem ptExpModel_T {k : Type} [Field k] [CharZero k] (R : Subring k) (c : R)
    {F : Type} [Field F] [Fintype F] (φ : R →+* F) (ψ : AddChar F ℂ) :
    (ptExpModel R c).T φ ψ Fin.elim0 = ψ (φ c) := by
  have hpt : ∀ x : Fin 0 → F, Fin.append Fin.elim0 x ∈ (ptPresModel R c).points φ := by
    intro x
    refine ⟨⟨[], 1⟩, List.mem_singleton_self _, (fun _ h => by cases h), ?_⟩
    simp
  simp only [ptExpModel, Section4.ExpModel.T, Section4.PresModel.T, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, Int.cast_one, one_mul, Rat.cast_zero, Real.rpow_zero,
    Complex.ofReal_one, hpt, ↓reduceIte]
  simp only [ptPresModel, MvPolynomial.eval₂_C, Fintype.sum_unique]

private theorem exists_addChar_apply_ne_one (F : Type) [Field F] [Fintype F]
    {a : F} (ha : a ≠ 0) :
    ∃ ψ : AddChar F ℂ, ψ ≠ 1 ∧ ψ a ≠ 1 := by
  have hchar0 : ringChar F ≠ 0 := by
    intro h0
    have : CharZero F := (CharP.ringChar_zero_iff_CharZero (R := F)).mp h0
    exact not_finite F
  let p := ringChar F
  have hp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hchar0
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let b := Module.Basis.ofVectorSpace (ZMod p) F
  have hrepr : b.repr a ≠ 0 := fun h => ha (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
  let c : ZMod p := b.repr a i
  have hc : c ≠ 0 := hi
  let ℓ : F →ₗ[ZMod p] ZMod p := c⁻¹ • b.coord i
  have hℓa : ℓ a = 1 := by
    simp only [ℓ, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hc
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let ψ₀ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hζ.pow_eq_one
  let ψ : AddChar F ℂ := ψ₀.compAddMonoidHom ℓ.toAddMonoidHom
  have hψa : ψ a ≠ 1 := by
    change ψ₀ (ℓ a) ≠ 1
    rw [hℓa]
    change Complex.exp (2 * Real.pi * Complex.I / p) ^ (1 : ZMod p).val ≠ 1
    have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    rw [hval1, pow_one]
    exact hζ.ne_one hp.one_lt
  refine ⟨ψ, fun h1 => hψa (by rw [h1]; rfl), hψa⟩

/-- Distinct constants `a ≠ b` in a field `k` of characteristic zero determine distinct exponential
point classes `[Spec k, a] ≠ [Spec k, b]` in `𝐊^exp_k`. -/
theorem expPoint_injective {k : Type} [Field k] [CharZero k] :
    Function.Injective (Section4.expPoint (k := k)) := by
  classical
  intro a b hab
  by_contra hne
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
  let R : Subring k := Subring.closure ({a, b} : Set k)
  let aR : R := ⟨a, Subring.subset_closure (by simp)⟩
  let bR : R := ⟨b, Subring.subset_closure (by simp)⟩
  have hcls : (ptExpModel R aR).cls = (ptExpModel R bR).cls := by
    rw [ptExpModel_cls, ptExpModel_cls]
    exact hab
  obtain ⟨s, f, hf, hT⟩ := Section4.ExpModel.T_eq_of_cls_eq (ptExpModel R aR) (ptExpModel R bR) hcls
  have hf0 : (f : k) ≠ 0 := fun h0 => hf (Subtype.ext h0)
  let gen : Finset k := insert (a - b)⁻¹ (insert (f : k)⁻¹ (insert a (insert b s)))
  let R' : Subring k := Subring.closure (gen : Set k)
  have hR_le : R ≤ R' := by
    apply Subring.closure_le.mpr
    intro x hx
    apply Subring.subset_closure
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [gen]
  have hle : Section4.Subring.extend R s ≤ R' := by
    apply Subring.closure_le.mpr
    rintro x (hx | hx)
    · exact hR_le hx
    · apply Subring.subset_closure
      simp [gen, hx]
  obtain ⟨F, _, hfinF, _, ⟨φ'⟩⟩ := Section5.exists_ringHom_finiteField R' ⟨gen, rfl⟩ 0
  let _ : Fintype F := Fintype.ofFinite F
  let φ : Section4.Subring.extend R s →+* F := φ'.comp (Subring.inclusion hle)
  have hφf : φ f ≠ 0 := by
    let g : R' := ⟨(f : k)⁻¹, Subring.subset_closure (by simp [gen])⟩
    have hmul : Subring.inclusion hle f * g = 1 := Subtype.ext (mul_inv_cancel₀ hf0)
    have h1 : φ f * φ' g = 1 := by
      change φ' (Subring.inclusion hle f) * φ' g = 1
      rw [← map_mul, hmul, map_one]
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  let φR : R →+* F := φ.comp (Subring.inclusion (Section4.Subring.le_extend R s))
  have hφsub : φR aR - φR bR ≠ 0 := by
    let invSub : R' := ⟨(a - b)⁻¹, Subring.subset_closure (by simp [gen])⟩
    have hdiff : (Subring.inclusion hle (Subring.inclusion (Section4.Subring.le_extend R s) aR) -
        Subring.inclusion hle (Subring.inclusion (Section4.Subring.le_extend R s) bR)) *
        invSub = 1 := Subtype.ext (mul_inv_cancel₀ hsub)
    have h1 : (φR aR - φR bR) * φ' invSub = 1 := by
      change (φ' _ - φ' _) * φ' invSub = 1
      rw [← map_sub, ← map_mul, hdiff, map_one]
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  obtain ⟨ψ, hψ1, hψsub⟩ := exists_addChar_apply_ne_one F hφsub
  have heqT := hT F φ hφf ψ hψ1 Fin.elim0
  rw [ptExpModel_T, ptExpModel_T] at heqT
  apply hψsub
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
  change ψ (φR aR) * ψ (-(φR bR)) = 1
  rw [heqT, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

/-- In `𝐊^exp_k` (for a field `k` of characteristic zero), `[Spec k, -1] ≠ [Spec k, 0]`. -/
theorem expPoint_neg_one_ne_zero {k : Type} [Field k] [CharZero k] :
    Section4.expPoint (-1 : k) ≠ Section4.expPoint (0 : k) :=
  fun h => neg_ne_zero.mpr one_ne_zero (expPoint_injective h)

/-- Unconditional construction of a `PaperBase M` with underlying substructure `dcl(w, θ)` for any
nonzero element `w ∈ 𝔪` and any `θ ∈ k`, requiring no henselization input. -/
private def rootBasePaperBaseOf {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {k : Type} [Field k] [CharZero k] (L : Section4.LaurentSetting k M)
    (θ : k) (w : VFType (M := M)) (hw : w ≠ 0)
    (hw1 : PaperI.Section3.ambientValuation w < 1) :
    { S : PaperBase M // S.base = PaperI.Section6.rootBase L.hc w.val (L.constK θ).val } := by
  have hM_w := Section4.TransportsAux.modelsTheory_ACVFpt_of_lt_one L.hc L.S.model00 w hw hw1
  have hpt : PaperI.Section4.Models w.val pointAxiom :=
    ((PaperI.Section4.modelsTheory_ACVFpt_iff w.val).mp hM_w).2.2
  let U := PaperI.Section6.PointedAmbient.ofModel00 L.hc L.S.model00 L.S.uncountable
    L.S.saturated L.S.homogeneous w.val hpt
  let emptyC : PaperI.Section6.Params 0 0 → M := Sum.elim Fin.elim0 Fin.elim0
  have hsort : PaperI.Section4.IsSorted emptyC := ⟨fun i => i.elim0, fun j => j.elim0⟩
  let S : PaperBase M := PaperI.Section6.ambientGeneratedPaperBase U (L.constK θ).val emptyC
    (L.constK θ).property hsort
  refine ⟨S, ?_⟩
  ext x
  change x ∈ definableClosure ({w.val, (L.constK θ).val} ∪ Set.range emptyC) ↔
    x ∈ definableClosure {w.val, (L.constK θ).val}
  have hempty : Set.range emptyC = ∅ := by
    ext z
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    rintro (i | j)
    · exact i.elim0
    · exact j.elim0
  rw [hempty, Set.union_empty]

/-- Unconditional existence of the `PaperBase M` instances for `𝕊_{E,ϖ}`, `dcl(ϑ, t + t²) ⊆ K`,
and `dcl(ϑ, α t^m) ⊆ K`. -/
theorem remark_6_1_2_bases_exists
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {k : Type} [Field k] [CharZero k] (L : Section4.LaurentSetting k M)
    (θ : k) (ϖ : VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : PaperI.Section3.ambientValuation ϖ < 1)
    (α : k) (hα : α ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    ∃ S₀ S₁ S₂ : PaperBase M,
      S₀.base = PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val ∧
      S₁.base = PaperI.Section6.rootBase L.hc (tPlusSqK L).val (L.constK θ).val ∧
      S₂.base = PaperI.Section6.rootBase L.hc (L.atm α m).val (L.constK θ).val ∧
      S₁.base ≤ L.S.base ∧
      S₂.base ≤ L.S.base := by
  have hatm_eq : L.atm α m = L.ι (HahnSeries.C α * Section4.laurentT k ^ m) := by
    unfold Section4.LaurentSetting.atm Section4.LaurentSetting.t
    rw [map_mul, map_pow]
  have hatm0 : L.atm α m ≠ 0 := by
    rw [hatm_eq]
    exact (map_ne_zero L.ι).mpr (mul_ne_zero (HahnSeries.C_ne_zero hα)
      (pow_ne_zero m (HahnSeries.single_ne_zero one_ne_zero)))
  have hatm1 : PaperI.Section3.ambientValuation (L.atm α m) < 1 := by
    unfold Section4.LaurentSetting.atm
    rw [map_mul, map_pow, L.ambientValuation_const hα, one_mul]
    exact pow_lt_one₀ zero_le L.ambientValuation_t_lt_one (by omega)
  obtain ⟨S₀, hS₀⟩ := rootBasePaperBaseOf L θ ϖ hϖ hϖ1
  obtain ⟨S₁, hS₁⟩ := rootBasePaperBaseOf L θ (tPlusSqK L) (tPlusSqK_ne_zero L)
    (ambientValuation_tPlusSqK_lt_one L)
  obtain ⟨S₂, hS₂⟩ := rootBasePaperBaseOf L θ (L.atm α m) hatm0 hatm1
  have hθ_mem : (L.constK θ).val ∈ L.S.base :=
    (L.base_vf (L.constK θ)).mpr ⟨HahnSeries.C θ, rfl⟩
  have htp_mem : (tPlusSqK L).val ∈ L.S.base :=
    (L.base_vf (tPlusSqK L)).mpr ⟨tPlusSq k, (tPlusSqK_eq_ι L).symm⟩
  have hatm_mem : (L.atm α m).val ∈ L.S.base :=
    (L.base_vf (L.atm α m)).mpr ⟨HahnSeries.C α * Section4.laurentT k ^ m, hatm_eq.symm⟩
  refine ⟨S₀, S₁, S₂, hS₀, hS₁, hS₂, ?_, ?_⟩
  · rw [hS₁]
    exact PaperI.Section6.rootBase_le_of_isHenselian L.hc L.S.model00 L.henselian htp_mem hθ_mem
  · rw [hS₂]
    exact PaperI.Section6.rootBase_le_of_isHenselian L.hc L.S.model00 L.henselian hatm_mem hθ_mem

/-- **Remark 6.1 (2), exponential classes of `exp(1/ϖ)`.**
For paper-I bases `S₀`, `S₁`, `S₂` with underlying substructures `𝕊_{E,ϖ}`, `dcl(ϑ, t + t²)`,
and `dcl(ϑ, α t^m)`, and automorphisms `τ₁` (`ϖ ↦ t + t²`) and `τ₂` (`ϖ ↦ α t^m`) fixing `ϑ`:

1. `S₁.base ≤ K`, `S₂.base ≤ K`, `τ₁ '' S₀.base = S₁.base`, and `τ₂ '' S₀.base = S₂.base`;
2. `μ^exp₁(exp(ϖ⁻¹)) = [Spec k, -1]`, where `μ^exp₁` is `μ^exp_K ∘ kccBc ∘ transportKCC τ₁`;
3. `μ^exp₂(exp(ϖ⁻¹)) = [Spec k, 0]`, where `μ^exp₂` is `μ^exp_K ∘ kccBc ∘ transportKCC τ₂`;
4. these two realizations of `exp(ϖ⁻¹)` are distinct in `𝐊^exp_k`. -/
theorem remark_6_1_2_phase
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
    {k : Type} [Field k] [CharZero k] (L : Section4.LaurentSetting k M)
    (θ : k) (ϖ : VFType (M := M))
    (α : k) (hα : α ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    (S₀ S₁ S₂ : PaperBase M)
    (hS₀ : S₀.base = PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val)
    (hS₁ : S₁.base = PaperI.Section6.rootBase L.hc (tPlusSqK L).val (L.constK θ).val)
    (hS₂ : S₂.base = PaperI.Section6.rootBase L.hc (L.atm α m).val (L.constK θ).val)
    (τ₁ : M ≃[LRV] M)
    (hτ₁θ : τ₁ (L.constK θ).val = (L.constK θ).val)
    (hτ₁ϖ : τ₁ ϖ.val = (tPlusSqK L).val)
    (τ₂ : M ≃[LRV] M)
    (hτ₂θ : τ₂ (L.constK θ).val = (L.constK θ).val)
    (hτ₂ϖ : τ₂ ϖ.val = (L.atm α m).val) :
    let FS₀ := Section3.fourierSetting L.hc S₀
    let FS₁ := Section3.fourierSetting L.hc S₁
    let FS₂ := Section3.fourierSetting L.hc S₂
    let hϖ_inv : (ϖ⁻¹).val ∈ (S₀.base : Set M) := hS₀ ▸ inv_mem_rootBase L ϖ (L.constK θ)
    ∃ (hK₁ : S₁.base ≤ L.S.base) (hK₂ : S₂.base ≤ L.S.base)
      (hτ₁S : τ₁ '' (S₀.base : Set M) = (S₁.base : Set M))
      (hτ₂S : τ₂ '' (S₀.base : Set M) = (S₂.base : Set M)),
      let μ₁ : KCC FS₀ →+* Section4.KExpPt k :=
        (L.muExpK.comp (FourierSection5.Bdd.kccBc (S := FS₁) (T := L.SetK) hK₁)).comp
          (Section4.transportKCC (S := FS₀) (S' := FS₁) τ₁ hτ₁S).toRingHom
      let μ₂ : KCC FS₀ →+* Section4.KExpPt k :=
        (L.muExpK.comp (FourierSection5.Bdd.kccBc (S := FS₂) (T := L.SetK) hK₂)).comp
          (Section4.transportKCC (S := FS₀) (S' := FS₂) τ₂ hτ₂S).toRingHom
      μ₁ (kccExp FS₀ ϖ⁻¹ hϖ_inv) = Section4.expPoint (-1 : k) ∧
      μ₂ (kccExp FS₀ ϖ⁻¹ hϖ_inv) = Section4.expPoint (0 : k) ∧
      μ₁ (kccExp FS₀ ϖ⁻¹ hϖ_inv) ≠ μ₂ (kccExp FS₀ ϖ⁻¹ hϖ_inv) := by
  intro FS₀ FS₁ FS₂ hϖ_inv
  have hθ_mem : (L.constK θ).val ∈ L.S.base :=
    (L.base_vf (L.constK θ)).mpr ⟨HahnSeries.C θ, rfl⟩
  have htp_mem : (tPlusSqK L).val ∈ L.S.base :=
    (L.base_vf (tPlusSqK L)).mpr ⟨tPlusSq k, (tPlusSqK_eq_ι L).symm⟩
  have hatm_mem : (L.atm α m).val ∈ L.S.base := by
    refine (L.base_vf (L.atm α m)).mpr ⟨HahnSeries.C α * Section4.laurentT k ^ m, ?_⟩
    unfold Section4.LaurentSetting.atm Section4.LaurentSetting.t
    rw [map_mul, map_pow]
  have hK₁ : S₁.base ≤ L.S.base := by
    rw [hS₁]
    exact PaperI.Section6.rootBase_le_of_isHenselian L.hc L.S.model00 L.henselian htp_mem hθ_mem
  have hK₂ : S₂.base ≤ L.S.base := by
    rw [hS₂]
    exact PaperI.Section6.rootBase_le_of_isHenselian L.hc L.S.model00 L.henselian hatm_mem hθ_mem
  have hτ₁S : τ₁ '' (S₀.base : Set M) = (S₁.base : Set M) := by
    rw [hS₀, hS₁]
    exact Section4.TransportsAux.image_definableClosure L.hc τ₁ (by simp [hτ₁ϖ, hτ₁θ])
  have hτ₂S : τ₂ '' (S₀.base : Set M) = (S₂.base : Set M) := by
    rw [hS₀, hS₂]
    exact Section4.TransportsAux.image_definableClosure L.hc τ₂ (by simp [hτ₂ϖ, hτ₂θ])
  refine ⟨hK₁, hK₂, hτ₁S, hτ₂S, ?_⟩
  intro μ₁ μ₂
  have h1 : μ₁ (kccExp FS₀ ϖ⁻¹ hϖ_inv) = Section4.expPoint (-1 : k) := by
    have hτ₁inv : Section4.autVF τ₁ ϖ⁻¹ = (tPlusSqK L)⁻¹ := by
      change Section4.TransportsAux.autVF' τ₁ ϖ⁻¹ = (tPlusSqK L)⁻¹
      rw [Section4.TransportsAux.autVF'_inv]
      exact congrArg (·⁻¹) (Subtype.ext hτ₁ϖ)
    change L.muExpK (FourierSection5.Bdd.kccBc (S := FS₁) (T := L.SetK) hK₁
      (Section4.transportKCC (S := FS₀) (S' := FS₁) τ₁ hτ₁S (kccExp FS₀ ϖ⁻¹ hϖ_inv))) = _
    rw [Section4.transportKCC_exp (S := FS₀) (S' := FS₁) τ₁ hτ₁S ϖ⁻¹ hϖ_inv]
    obtain ⟨μ₁', hμ₁'_eq, _, hμ₁'_exp⟩ := L.theorem_4_11_baseChange S₁ hK₁
    rw [← hμ₁'_eq, hμ₁'_exp]
    congr 1
    have hmem₁ : (Section4.autVF τ₁ ϖ⁻¹).val ∈ (S₁.base : Set M) :=
      hτ₁S ▸ Set.mem_image_of_mem τ₁ hϖ_inv
    have hmem : (Section4.autVF τ₁ ϖ⁻¹).val ∈ (L.S.base : Set M) := hK₁ hmem₁
    rw [ctK_congr L hτ₁inv hmem (inv_tPlusSqK_mem L), ctK_inv_tPlusSq]
  have h2 : μ₂ (kccExp FS₀ ϖ⁻¹ hϖ_inv) = Section4.expPoint (0 : k) := by
    have hτ₂inv : Section4.autVF τ₂ ϖ⁻¹ = (L.atm α m)⁻¹ := by
      change Section4.TransportsAux.autVF' τ₂ ϖ⁻¹ = (L.atm α m)⁻¹
      rw [Section4.TransportsAux.autVF'_inv]
      exact congrArg (·⁻¹) (Subtype.ext hτ₂ϖ)
    change L.muExpK (FourierSection5.Bdd.kccBc (S := FS₂) (T := L.SetK) hK₂
      (Section4.transportKCC (S := FS₀) (S' := FS₂) τ₂ hτ₂S (kccExp FS₀ ϖ⁻¹ hϖ_inv))) = _
    rw [Section4.transportKCC_exp (S := FS₀) (S' := FS₂) τ₂ hτ₂S ϖ⁻¹ hϖ_inv]
    obtain ⟨μ₂', hμ₂'_eq, _, hμ₂'_exp⟩ := L.theorem_4_11_baseChange S₂ hK₂
    rw [← hμ₂'_eq, hμ₂'_exp]
    congr 1
    have hmem₂ : (Section4.autVF τ₂ ϖ⁻¹).val ∈ (S₂.base : Set M) :=
      hτ₂S ▸ Set.mem_image_of_mem τ₂ hϖ_inv
    have hmem : (Section4.autVF τ₂ ϖ⁻¹).val ∈ (L.S.base : Set M) := hK₂ hmem₂
    rw [ctK_congr L hτ₂inv hmem (inv_atm_mem L α m), ctK_inv_atm L hα hm]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  exact expPoint_neg_one_ne_zero

end ExpClasses

end SpecializingHK.PaperIII.Section6
