import SpecializingHK.PaperI.Section4.FormulaKit
import RVLeadingSums
import Mathlib.NumberTheory.Padics.LocalField
import Mathlib.RingTheory.Congruence.Defs

/-!
# Paper I, §4.1 and Lemma 4.7: the pointed base `𝕊_ϖ` and its specialization to local fields

## The pointed base (§4.1, blueprint node setup-local)

In a canonical model `𝕌 = M` of `ACVF(0,0)` with a point `ϖ ∈ 𝔪 \ 0`, `𝕊_ϖ = dcl(ϖ)`
(`pointedBase`). Let `F = ℚ(ϖ) ⊆ VF(𝕌)` (`ratField`), `F^a` the algebraic closure of `F` in `VF(𝕌)`
(`algClosure`), `D` the decomposition group of the valuation on `F^a` over `F` (`decomposition`)
and `F^h` its fixed field (`henselization`). The field-theoretic core (`algClosureFor`, `decompositionFor`, `henselizationFor`,
`HenselizationInputFor`) and the definability core (`singleton_definable_of_type`,
`henselizationFor_type_unique`, `definableClosure_vf_eq_henselizationFor`,
`definableClosure_isHenselian_of_henselizationFor`) are proved for an arbitrary subfield
`F ⊆ VF(𝕌)` and small parameter set `A ⊆ 𝕌`, then specialized to `F = ℚ(ϖ)` (`ratField`) and
`A = {ϖ}`. The paper cites Engler–Prestel, *Valued Fields*, Theorems 5.2.2 and 5.2.5 and §3.2,
for the henselian immediacy of `F^h/F` and the conjugacy of valuation extensions to a normal
algebraic extension. These enter as the explicit hypothesis `HenselizationInputFor F`. The pointed
input `HenselizationInput ϖ` provides this hypothesis for `F = ℚ(ϖ)` via `HenselizationInput.toFor`
(the same premise as special-transformations' assumption "Immediate henselization", Engler–Prestel 4.1.3, 5.2.2, 5.2.5).
From it (and Fact 3.2), as in the paper: `VF(𝕊_ϖ) = F^h` (`pointedBase_vf`), `𝕊_ϖ` is a henselian
substructure and a `PaperBase` (`pointedBase_isHenselian`, `pointedPaperBase`), `Γ(𝕊_ϖ) = ℤ vv(ϖ)`
as an equality (`pointedBase_valueGroup`, `pointedBase_valueGroup_eq`,
`pointedBase_ambientValueGroup_eq`), and its residue field is canonically isomorphic to `ℚ`
(`pointedBase_residue`, `pointedBase_residueEquiv`, `pointedBase_residueField`).

The valuation of `F` is the `ϖ`-adic one (`ratField_valuation`), and the leading-term identity
`rv(P(ϖ)) = rv(a_j) · rv(ϖ)^j` holds for nonzero polynomials over any trivially valued coefficient
field (`valuation_aeval_eq_leading`, `rv_aeval_eq_leading`, `encodedRv_aeval_eq_leading`) and in
particular over `ℤ` and `ℚ` (`rv_aeval_int_eq_leading`, `rv_aeval_rat_eq_leading`, `intPoly_rv`,
`ratField_rv`, no input needed). In any henselian realization, `𝕊_ϖ ≤ 𝕄` (`pointedBase_le_base`,
`exists_henRealization_pointed`).

## Lemma 4.7

* (1) `base_spec_1`: every `a ∈ VF(𝕊_ϖ)` is defined in `𝕌` by a quantifier-free formula `φ_a` with
  `HEN₀ ⊨ ∃! y φ_a(y)`. In `base_spec_1_local`, for a suitable `N_a`, each `L` with `p_L > N_a`
  has a unique `a_L` with `L ⊨ φ_a(a_L)`. By `base_spec_1_indep`, the class of `(a_L)_L` in
  `(∏_{L ∈ 𝔏} L)/𝔉` does not depend on `φ_a`.
* (2) `base_spec_2`: `a ↦ (a_L)_L` is an injective ring homomorphism `VF(𝕊_ϖ) → (∏_L L)/𝔉`
  (`LocalGerm`); valuations (including `a_L ≠ 0`) and residues specialize (`base_spec_2_residue`
  for the residue-field form `a_L ∈ 𝒪[L]` and `residue(a_L) = (r : 𝓀[L])` for `p_L > r.den`).
* (3) `base_spec_3` and `base_spec_3_graph`: a definable family of functions between quantifier-free
  sets of `VF` and `RV` tuples, given by a quantifier-free graph, defines functions (and graphs of
  functions `X_b(L) → Y_b(L)`) in every `L` with `p_L` large, uniformly in the parameters.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open scoped ValuativeRel
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open SpecialTransformations.Milestone0.Transfer

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

/-! ## The ring `(∏_{L ∈ 𝔏} L)/𝔉` -/

/-- `(∏_{L ∈ 𝔏} L)/𝔉`: families `(a_L)_{L ∈ 𝔏}` modulo agreement on a member of `𝔉`. -/
def LocalGerm : Type 1 :=
  Quotient (Filter.productSetoid largeP (fun L : PointedLocalField => L.carrier))

private def localRingCon : RingCon (∀ L : PointedLocalField, L.carrier) where
  toSetoid := Filter.productSetoid largeP _
  add' h₁ h₂ := (h₁.and h₂).mono fun _ ⟨e₁, e₂⟩ => congrArg₂ (· + ·) e₁ e₂
  mul' h₁ h₂ := (h₁.and h₂).mono fun _ ⟨e₁, e₂⟩ => congrArg₂ (· * ·) e₁ e₂

/-- The ring structure of `(∏_{L ∈ 𝔏} L)/𝔉` (pointwise operations). -/
instance : CommRing LocalGerm := by
  exact inferInstanceAs (CommRing localRingCon.Quotient)

/-- The class of a family `(a_L)_L`. -/
def LocalGerm.mk (a : ∀ L : PointedLocalField, L.carrier) : LocalGerm :=
  Quotient.mk _ a

theorem LocalGerm.mk_eq_mk_iff (a b : ∀ L : PointedLocalField, L.carrier) :
    LocalGerm.mk a = LocalGerm.mk b ↔ ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → a L = b L := by
  exact Quotient.eq.trans (eventually_largeP_iff fun L => a L = b L)

/-! ## Leading-term identity for polynomials in `ϖ` -/

/-- The leading-term map `rv : K → RV(K) ∪ {0}` viewed in `WithZero (RVUnit v)`, carrying the
multiplicative `CommGroupWithZero` structure on `RV`. -/
def rvWithZero {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (x : K) : WithZero (_root_.RVCalc.RVUnit v) :=
  _root_.RVCalc.rv v x

/-- The leading term of zero is zero. -/
theorem rvWithZero_zero {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) : rvWithZero v 0 = 0 :=
  _root_.RVCalc.rv_zero

/-- The leading term of a nonzero element is its class in the multiplicative RV group. -/
theorem rvWithZero_of_ne {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {x : K} (hx : x ≠ 0) :
    rvWithZero v x = WithZero.coe (QuotientGroup.mk (Units.mk0 x hx)) :=
  _root_.RVCalc.rv_of_ne hx

/-- The leading-term map preserves multiplication. -/
theorem rvWithZero_mul {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (x y : K) :
    rvWithZero v (x * y) = rvWithZero v x * rvWithZero v y := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_mul, rvWithZero_zero]
    exact (zero_mul (rvWithZero v y)).symm
  · by_cases hy : y = 0
    · subst hy
      rw [mul_zero, rvWithZero_zero]
      exact (mul_zero (rvWithZero v x)).symm
    · rw [rvWithZero_of_ne v (mul_ne_zero hx hy), rvWithZero_of_ne v hx, rvWithZero_of_ne v hy,
        ← WithZero.coe_mul, ← QuotientGroup.mk_mul]
      exact congrArg (fun u => WithZero.coe (QuotientGroup.mk u)) (Units.ext rfl)

/-- The leading-term map preserves natural powers. -/
theorem rvWithZero_pow {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (x : K) (n : ℕ) :
    rvWithZero v (x ^ n) = rvWithZero v x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero (rvWithZero v x), rvWithZero_of_ne v one_ne_zero]
    simp only [Units.mk0_one, QuotientGroup.mk_one]
    rfl
  | succ n ih =>
    rw [pow_succ, pow_succ (rvWithZero v x), rvWithZero_mul, ih]

/-- In a valued field with `ϖ ∈ 𝔪 \ 0`, if the valuation is trivial on a coefficient field `E`,
then for any nonzero polynomial `P = ∑ a_i x^i ∈ E[x]` with lowest nonzero coefficient `a_j`,
`v(P(ϖ)) = v(ϖ)^j`. -/
theorem valuation_aeval_eq_leading {E K Γ₀ : Type*} [Field E] [Field K] [Algebra E K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (hres : ∀ c : E, c ≠ 0 → v (algebraMap E K c) = 1)
    {ϖ : K} (hϖ : ϖ ≠ 0) (hϖ1 : v ϖ < 1) (P : Polynomial E) (hP : P ≠ 0) :
    v (Polynomial.aeval ϖ P) = v ϖ ^ P.natTrailingDegree := by
  classical
  let j := P.natTrailingDegree
  have hj : j ∈ P.support := Polynomial.mem_support_iff.mpr
    (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP)
  have hterm (i : ℕ) (hi : i ∈ P.support) :
      v (algebraMap E K (P.coeff i) * ϖ ^ i) = v ϖ ^ i := by
    rw [map_mul, map_pow, hres _ (Polynomial.mem_support_iff.mp hi), one_mul]
  have hlt (i : ℕ) (hi : i ∈ P.support \ {j}) :
      v (algebraMap E K (P.coeff i) * ϖ ^ i) < v (algebraMap E K (P.coeff j) * ϖ ^ j) := by
    obtain ⟨his, hij⟩ := Finset.mem_sdiff.mp hi
    rw [hterm i his, hterm j hj]
    exact pow_lt_pow_right_of_lt_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hϖ)) hϖ1
      (lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_ne_zero
        (Polynomial.mem_support_iff.mp his)) (Ne.symm (Finset.notMem_singleton.mp hij)))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum,
    Valuation.map_sum_eq_of_lt v hj hlt, hterm j hj]

/-- Over a trivially valued coefficient field `E`, an integral fraction of polynomials in
`ϖ ∈ 𝔪 \ 0` has the same residue as a coefficient in `E`. -/
theorem residue_of_aeval_div {E K Γ₀ : Type*} [Field E] [Field K] [Algebra E K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (hres : ∀ c : E, c ≠ 0 → v (algebraMap E K c) = 1)
    {ϖ : K} (hϖ : ϖ ≠ 0) (hϖ1 : v ϖ < 1) {x : K} {P Q : Polynomial E}
    (he : x = Polynomial.aeval ϖ P / Polynomial.aeval ϖ Q) (hx1 : v x ≤ 1) :
    ∃ r : E, v (x - algebraMap E K r) < 1 := by
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [hx0, map_zero, sub_zero, map_zero]; exact zero_lt_one⟩
  have hP : P ≠ 0 := fun hp => hx0 (by simp only [he, hp, map_zero, zero_div])
  have hQ : Q ≠ 0 := fun hq => hx0 (by simp only [he, hq, map_zero, div_zero])
  have hvP := valuation_aeval_eq_leading v hres hϖ hϖ1 P hP
  have hvQ := valuation_aeval_eq_leading v hres hϖ hϖ1 Q hQ
  have hp0 := v.ne_zero_iff.mpr hϖ
  have hQ0 : v (Polynomial.aeval ϖ Q) ≠ 0 := hvQ.symm ▸ pow_ne_zero _ hp0
  let j := Q.natTrailingDegree
  have hj : j ≤ P.natTrailingDegree := by
    have hv : v (Polynomial.aeval ϖ P) ≤ v (Polynomial.aeval ϖ Q) := by
      rw [he, map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr hQ0)] at hx1
      exact hx1
    rw [hvP, hvQ] at hv
    exact (pow_le_pow_iff_right_of_lt_one₀ (pos_iff_ne_zero.mpr hp0) hϖ1).mp hv
  let r := P.coeff j / Q.coeff j
  let R := P - Polynomial.C r * Q
  have hc (i : ℕ) (hi : i < j + 1) : R.coeff i = 0 := by
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hlt.trans_le hj),
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, mul_zero, sub_zero]
    · change P.coeff j - (P.coeff j / Q.coeff j) * Q.coeff j = 0
      rw [div_mul_cancel₀ _ (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQ), sub_self]
  have hsmall : v (Polynomial.aeval ϖ R) < v (Polynomial.aeval ϖ Q) := by
    by_cases hr : R = 0
    · simp only [hr, map_zero]
      exact pos_iff_ne_zero.mpr hQ0
    · rw [valuation_aeval_eq_leading v hres hϖ hϖ1 R hr, hvQ]
      exact pow_lt_pow_right_of_lt_one₀ (pos_iff_ne_zero.mpr hp0) hϖ1
        (Polynomial.le_natTrailingDegree hr hc)
  refine ⟨r, ?_⟩
  have hQeval : Polynomial.aeval ϖ Q ≠ 0 := v.ne_zero_iff.mp hQ0
  have e : x - algebraMap E K r = Polynomial.aeval ϖ R / Polynomial.aeval ϖ Q := by
    rw [he]
    change _ = Polynomial.aeval ϖ (P - Polynomial.C r * Q) / Polynomial.aeval ϖ Q
    simp only [map_sub, map_mul, Polynomial.aeval_C, sub_div,
      mul_div_cancel_right₀ _ hQeval]
  rw [e, map_div₀, div_lt_one₀ (pos_iff_ne_zero.mpr hQ0)]
  exact hsmall

/-- In a valued field with `ϖ ∈ 𝔪 \ 0`, if the valuation is trivial on a coefficient field `E`,
then for any nonzero polynomial `P = ∑ a_i x^i ∈ E[x]` with lowest nonzero coefficient `a_j`,
`rv(P(ϖ)) = rv(a_j) · rv(ϖ)^j`. -/
theorem rv_aeval_eq_leading {E K Γ₀ : Type*} [Field E] [Field K] [Algebra E K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (hres : ∀ c : E, c ≠ 0 → v (algebraMap E K c) = 1)
    {ϖ : K} (hϖ : ϖ ≠ 0) (hϖ1 : v ϖ < 1) (P : Polynomial E) (hP : P ≠ 0) :
    rvWithZero v (Polynomial.aeval ϖ P) =
      rvWithZero v (algebraMap E K (P.coeff P.natTrailingDegree)) *
        rvWithZero v ϖ ^ P.natTrailingDegree := by
  classical
  let j := P.natTrailingDegree
  have hj : j ∈ P.support := Polynomial.mem_support_iff.mpr
    (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP)
  have hterm (i : ℕ) (hi : i ∈ P.support) :
      v (algebraMap E K (P.coeff i) * ϖ ^ i) = v ϖ ^ i := by
    rw [map_mul, map_pow, hres _ (Polynomial.mem_support_iff.mp hi), one_mul]
  have hj0 : v (algebraMap E K (P.coeff j) * ϖ ^ j) ≠ 0 := by
    rw [hterm j hj]
    exact pow_ne_zero _ (v.ne_zero_iff.mpr hϖ)
  have hlt (i : ℕ) (hi : i ∈ P.support \ {j}) :
      v (algebraMap E K (P.coeff i) * ϖ ^ i) < v (algebraMap E K (P.coeff j) * ϖ ^ j) := by
    obtain ⟨his, hij⟩ := Finset.mem_sdiff.mp hi
    rw [hterm i his, hterm j hj]
    exact pow_lt_pow_right_of_lt_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hϖ)) hϖ1
      (lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_ne_zero
        (Polynomial.mem_support_iff.mp his)) (Ne.symm (Finset.notMem_singleton.mp hij)))
  have hsum : Polynomial.aeval ϖ P = ∑ i ∈ P.support, algebraMap E K (P.coeff i) * ϖ ^ i := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum]
  rw [← rvWithZero_pow, ← rvWithZero_mul]
  change _root_.RVCalc.rv v (Polynomial.aeval ϖ P) = _
  rw [hsum, _root_.RVCalc.rv_sum_eq_of_lt hj hj0 hlt]
  rfl

/-- In a valued field of residue characteristic zero with `ϖ ∈ 𝔪 \ 0`, for any nonzero polynomial
`P = ∑ a_i x^i ∈ ℤ[x]` with lowest nonzero coefficient `a_j`, `rv(P(ϖ)) = rv(a_j) · rv(ϖ)^j`
(paper I, §4.1, proof of Lemma 4.1). -/
theorem rv_aeval_int_eq_leading {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (hres : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1)
    {ϖ : K} (hϖ : ϖ ≠ 0) (hϖ1 : v ϖ < 1) (P : Polynomial ℤ) (hP : P ≠ 0) :
    rvWithZero v (Polynomial.aeval ϖ P) =
      rvWithZero v (P.coeff P.natTrailingDegree : K) * rvWithZero v ϖ ^ P.natTrailingDegree := by
  classical
  have hint (n : ℤ) (hn : n ≠ 0) : v (n : K) = 1 := by
    cases n with
    | ofNat k =>
      simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using
        hres k (fun hk => hn (congrArg Int.ofNat hk))
    | negSucc k =>
      rw [Int.cast_negSucc, Valuation.map_neg]
      exact hres (k + 1) (Nat.succ_ne_zero k)
  let j := P.natTrailingDegree
  have hj : j ∈ P.support := Polynomial.mem_support_iff.mpr
    (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP)
  have hterm (i : ℕ) (hi : i ∈ P.support) :
      v ((P.coeff i : K) * ϖ ^ i) = v ϖ ^ i := by
    rw [map_mul, map_pow, hint _ (Polynomial.mem_support_iff.mp hi), one_mul]
  have hj0 : v ((P.coeff j : K) * ϖ ^ j) ≠ 0 := by
    rw [hterm j hj]
    exact pow_ne_zero _ (v.ne_zero_iff.mpr hϖ)
  have hlt (i : ℕ) (hi : i ∈ P.support \ {j}) :
      v ((P.coeff i : K) * ϖ ^ i) < v ((P.coeff j : K) * ϖ ^ j) := by
    obtain ⟨his, hij⟩ := Finset.mem_sdiff.mp hi
    rw [hterm i his, hterm j hj]
    exact pow_lt_pow_right_of_lt_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hϖ)) hϖ1
      (lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_ne_zero
        (Polynomial.mem_support_iff.mp his)) (Ne.symm (Finset.notMem_singleton.mp hij)))
  have hsum : Polynomial.aeval ϖ P = ∑ i ∈ P.support, (P.coeff i : K) * ϖ ^ i := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum]
    rfl
  rw [← rvWithZero_pow, ← rvWithZero_mul]
  change _root_.RVCalc.rv v (Polynomial.aeval ϖ P) = _
  rw [hsum, _root_.RVCalc.rv_sum_eq_of_lt hj hj0 hlt]
  rfl

/-- In a valued field of residue characteristic zero with `ϖ ∈ 𝔪 \ 0`, for any nonzero polynomial
`P = ∑ a_i x^i ∈ ℚ[x]` with lowest nonzero coefficient `a_j`, `rv(P(ϖ)) = rv(a_j) · rv(ϖ)^j`. -/
theorem rv_aeval_rat_eq_leading {K Γ₀ : Type*} [Field K] [Algebra ℚ K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (hres : ∀ r : ℚ, r ≠ 0 → v (r : K) = 1)
    {ϖ : K} (hϖ : ϖ ≠ 0) (hϖ1 : v ϖ < 1) (P : Polynomial ℚ) (hP : P ≠ 0) :
    rvWithZero v (Polynomial.aeval ϖ P) =
      rvWithZero v (P.coeff P.natTrailingDegree : K) * rvWithZero v ϖ ^ P.natTrailingDegree := by
  simpa only [eq_ratCast] using
    rv_aeval_eq_leading v (fun r hr => by rw [eq_ratCast]; exact hres r hr) hϖ hϖ1 P hP

/-! ## The pointed base -/

/-- The value `vv(x) ∈ Γ(𝕌)` of a nonzero VF element `x`. -/
def vfFiniteValue {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x : VFType (M := M)) (hx : x ≠ 0) : Γ M :=
  DiamondIntegral.Section2.rvFiniteValue
    ⟨CanonicalRV.encodedRv x, fun h =>
      hx ((CanonicalRV.encodedRv_zero_iff x).mp (congrArg Subtype.val h))⟩

private def gammaToPresentation {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] :
    Γ M →* Values.presentationType (M := M) where
  toFun γ := MonoidWithZeroHom.ValueGroup₀.embedding
    (OrderDual.ofDual (Values.paperValueEquiv (M := M) γ.val))
  map_one' := by
    rw [Values.gamma_val_one, Values.paperValue_one]
    exact map_one _
  map_mul' x y := by
    rw [Values.gamma_val_mul, Values.paperValue_mul]
    exact map_mul _ _ _

private theorem gammaToPresentation_injective {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] :
    Function.Injective (gammaToPresentation (M := M)) :=
  MonoidWithZeroHom.ValueGroup₀.embedding_injective.comp
    (OrderDual.ofDual.injective.comp
      ((Values.paperValueEquiv (M := M)).injective.comp Subtype.val_injective))

private theorem gammaToPresentation_apply_vf {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x : VFType (M := M)) (hx : x ≠ 0) :
    gammaToPresentation (vfFiniteValue x hx) = Section3.ambientValuation x := by
  change MonoidWithZeroHom.ValueGroup₀.embedding
    (OrderDual.ofDual (Values.paperValueEquiv (M := M) (vfFiniteValue x hx).val)) = _
  rw [vfFiniteValue, DiamondIntegral.Section2.rvFiniteValue_val]
  change MonoidWithZeroHom.ValueGroup₀.embedding
    (OrderDual.ofDual (Values.valueEquiv Section3.ambientValuation Values.presentation_compatible
      (Values.vrv (CanonicalRV.encodedRv x)))) = _
  rw [Values.valueEquiv_apply_vf]
  exact Valuation.embedding_restrict Section3.ambientValuation x

private theorem gammaToPresentation_zpow {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (γ : Γ M) (n : ℤ) :
    gammaToPresentation (γ ^ n) = gammaToPresentation γ ^ n := by
  have hinv (a : Γ M) : gammaToPresentation a⁻¹ = (gammaToPresentation a)⁻¹ := by
    change MonoidWithZeroHom.ValueGroup₀.embedding
      (OrderDual.ofDual (Values.paperValueEquiv (M := M) (a⁻¹).val)) = _
    rw [Values.gamma_val_inv, Values.paperValue_inv]
    exact map_inv₀ _ _
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using map_pow gammaToPresentation γ k
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, hinv, map_pow]

/-- Equality of finite values up to an integer power agrees with the ambient valuation equation. -/
theorem vfFiniteValue_eq_zpow_iff {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {x y : VFType (M := M)} (hx : x ≠ 0) (hy : y ≠ 0) (n : ℤ) :
    vfFiniteValue x hx = vfFiniteValue y hy ^ n ↔
      Section3.ambientValuation x = Section3.ambientValuation y ^ n := by
  rw [← (gammaToPresentation_injective (M := M)).eq_iff, gammaToPresentation_zpow,
    gammaToPresentation_apply_vf, gammaToPresentation_apply_vf]

/-! ## Henselization of an arbitrary subfield `F ⊆ VF(𝕌)` -/

section GeneralHenselization

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- In a model of `ACVF(0,0)`, the `VF` field has characteristic zero. -/
theorem vfCharZero (h00 : M ⊨ Axioms.ACVF00) : CharZero (VFType (M := M)) := by
  apply charZero_of_inj_zero
  intro n hn
  by_contra hn0
  exact one_ne_zero ((Barycentre.natCast_value_one Section3.ambientValuation
    Values.presentation_compatible h00 n hn0).symm.trans (hn ▸ map_zero _))

/-- In a model of `ACVF(0,0)`, every nonzero rational number has ambient valuation `1`. -/
theorem ratCast_value_one (h00 : M ⊨ Axioms.ACVF00) (r : ℚ) (hr : r ≠ 0) :
    Section3.ambientValuation (r : VFType (M := M)) = 1 := by
  let := vfCharZero h00
  let v := Section3.ambientValuation (M := M)
  have hn (n : ℕ) (hn : n ≠ 0) : v (n : VFType (M := M)) = 1 :=
    Barycentre.natCast_value_one v Values.presentation_compatible h00 n hn
  have hi (n : ℤ) (hne : n ≠ 0) : v (n : VFType (M := M)) = 1 := by
    cases n with
    | ofNat n => exact hn n (fun he => hne (congrArg Int.ofNat he))
    | negSucc n =>
      rw [Int.cast_negSucc, Valuation.map_neg]
      exact hn (n + 1) (Nat.succ_ne_zero n)
  rw [Rat.cast_def, map_div₀, hi _ (Rat.num_ne_zero.mpr hr), hn _ r.den_nz, div_one]

/-- Leading-term identity in `𝕌` over a trivially valued coefficient field `E`: for any nonzero
polynomial `P = ∑ a_i x^i ∈ E[x]` with lowest nonzero coefficient `a_j`,
`rv(P(ϖ)) = rv(a_j) · rv(ϖ)^j`. -/
theorem encodedRv_aeval_eq_leading {E : Type*} [Field E] [Algebra E (VFType (M := M))]
    (hres : ∀ c : E, c ≠ 0 → Section3.ambientValuation (algebraMap E (VFType (M := M)) c) = 1)
    {ϖ : VFType (M := M)} (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
    (P : Polynomial E) (hP : P ≠ 0) :
    CanonicalRV.encodedRv (Polynomial.aeval ϖ P) =
      CanonicalRV.encodedRv (algebraMap E (VFType (M := M)) (P.coeff P.natTrailingDegree)) *
        CanonicalRV.encodedRv ϖ ^ P.natTrailingDegree := by
  let v := Section3.ambientValuation (M := M)
  have hrv : _root_.RVCalc.rv v (Polynomial.aeval ϖ P) =
      _root_.RVCalc.rv v (algebraMap E (VFType (M := M)) (P.coeff P.natTrailingDegree) *
        ϖ ^ P.natTrailingDegree) := by
    change rvWithZero v (Polynomial.aeval ϖ P) = rvWithZero v _
    rw [rvWithZero_mul, rvWithZero_pow]
    exact rv_aeval_eq_leading v hres hϖ hϖ1 P hP
  have heq := (CanonicalRV.same_fibers v Values.presentation_compatible _ _).mp hrv
  rw [heq]
  exact (RVOperations.rv_mul _ _).trans (congrArg _ (map_pow RVOperations.rvHom ϖ _))

/-- A nonzero algebraic element has a positive power of its value in the base value group. -/
theorem algebraic_value_power {F K Γ : Type*} [Field F] [Field K] [Algebra F K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {x : K}
    (hx : x ≠ 0) (halg : IsAlgebraic F x) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ c : F, v x ^ n = v (algebraMap F K c) := by
  classical
  obtain ⟨P, hP, hroot⟩ := halg
  let t (i : ℕ) := algebraMap F K (P.coeff i) * x ^ i
  have hsum : ∑ i ∈ P.support, t i = 0 := by
    simpa only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum] using hroot
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image P.support (fun i => v (t i))
    (Polynomial.support_nonempty.mpr hP)
  have hne (i : ℕ) (hi : i ∈ P.support) : v (t i) ≠ 0 := v.ne_zero_iff.mpr
    (mul_ne_zero ((map_ne_zero (algebraMap F K)).mpr (Polynomial.mem_support_iff.mp hi))
      (pow_ne_zero _ hx))
  have hpair : ∃ i ∈ P.support \ {j}, v (t i) = v (t j) := by
    by_contra! h
    have he := v.map_sum_eq_of_lt hj (fun i hi =>
      lt_of_le_of_ne (hmax i (Finset.mem_sdiff.mp hi).1) (h i hi))
    rw [hsum, map_zero] at he
    exact hne j hj he.symm
  obtain ⟨i, hi, hij⟩ := hpair
  have and_of_lt (a b : ℕ) (ha : a ∈ P.support) (hab : a < b)
      (he : v (t a) = v (t b)) :
      ∃ n : ℕ, n ≠ 0 ∧ ∃ c : F, v x ^ n = v (algebraMap F K c) := by
    refine ⟨b - a, Nat.sub_ne_zero_of_lt hab, P.coeff a / P.coeff b, ?_⟩
    have hb : b ∈ P.support := by
      apply Polynomial.mem_support_iff.mpr
      intro hz
      exact hne a ha (by simpa only [t, hz, map_zero, zero_mul] using he)
    have hbv : v (algebraMap F K (P.coeff b)) ≠ 0 :=
      v.ne_zero_iff.mpr ((map_ne_zero _).mpr (Polynomial.mem_support_iff.mp hb))
    rw [map_div₀, map_div₀, eq_div_iff hbv]
    apply mul_right_cancel₀ (pow_ne_zero a (v.ne_zero_iff.mpr hx))
    calc
      v x ^ (b - a) * v (algebraMap F K (P.coeff b)) * v x ^ a =
          v (algebraMap F K (P.coeff b)) * (v x ^ (b - a) * v x ^ a) := by ac_rfl
      _ = v (t b) := by
        simp only [t, map_mul, map_pow, ← pow_add, Nat.sub_add_cancel hab.le]
      _ = v (t a) := he.symm
      _ = _ := by simp only [t, map_mul, map_pow]
  rcases lt_or_gt_of_ne (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hi).2) with h | h
  · exact and_of_lt i j (Finset.mem_sdiff.mp hi).1 h hij
  · exact and_of_lt j i hj h hij.symm

/-- Two equivalent valuations into a torsion-free ordered group that agree on a base field `F`
agree on every element algebraic over `F`. -/
theorem algebraic_valuation_eq {F K Γ : Type*} [Field F] [Field K] [Algebra F K]
    [LinearOrderedCommGroupWithZero Γ] (v w : Valuation K Γ) (h : v.IsEquiv w)
    (hbase : ∀ c : F, v (algebraMap F K c) = w (algebraMap F K c))
    {x : K} (hx : IsAlgebraic F x) : v x = w x := by
  by_cases hz : x = 0
  · rw [hz, map_zero, map_zero]
  obtain ⟨n, hn, c, hc⟩ := algebraic_value_power v hz hx
  have he : w (x ^ n) = w (algebraMap F K c) :=
    (h.eq_iff (r := x ^ n) (s := algebraMap F K c)).mp ((v.map_pow x n).trans hc)
  apply (pow_left_inj₀ zero_le zero_le hn).mp
  rw [hc, hbase, ← he, map_pow]

/-- `F^a`: the elements of `VF(𝕌)` algebraic over a subfield `F ⊆ VF(𝕌)`. -/
def algClosureFor (F : Subfield (VFType (M := M))) : Subfield (VFType (M := M)) :=
  (algebraicClosure F (VFType (M := M))).toSubfield

/-- The decomposition group `D(F^a/F)`: the automorphisms of `F^a` over `F` that preserve the
canonical compatible valuation `Section3.ambientValuation`. -/
def decompositionFor (F : Subfield (VFType (M := M))) :
    Subgroup ((algClosureFor F) ≃+* (algClosureFor F)) where
  carrier := {σ | (∀ x : algClosureFor F, x.val ∈ F → σ x = x) ∧
    ∀ x : algClosureFor F, Section3.ambientValuation (σ x).val = Section3.ambientValuation x.val}
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' := fun {σ ρ} hσ hρ => ⟨fun x hx => by
    change σ (ρ x) = x
    rw [hρ.1 x hx, hσ.1 x hx], fun x => (hσ.2 _).trans (hρ.2 x)⟩
  inv_mem' := fun {σ} hσ => ⟨fun x hx => σ.injective (by
    change σ (σ.symm x) = σ x
    rw [σ.apply_symm_apply, hσ.1 x hx]), fun x => by
      change Section3.ambientValuation (σ.symm x).val = Section3.ambientValuation x.val
      rw [← hσ.2 (σ.symm x), σ.apply_symm_apply]⟩

/-- `F^h`: the fixed field of the decomposition group `D(F^a/F)` in `F^a`. -/
def henselizationFor (F : Subfield (VFType (M := M))) : Subfield (VFType (M := M)) :=
  (FixedPoints.subfield (decompositionFor F) (algClosureFor F)).map (algClosureFor F).subtype

/-- Membership in the henselization is algebraicity and invariance under the decomposition group. -/
theorem mem_henselizationFor_iff (F : Subfield (VFType (M := M))) (x : VFType (M := M)) :
    x ∈ henselizationFor F ↔ ∃ hx : x ∈ algClosureFor F,
      ∀ σ ∈ decompositionFor F, σ ⟨x, hx⟩ = ⟨x, hx⟩ := by
  constructor
  · rintro ⟨⟨y, hy⟩, hf, rfl⟩
    exact ⟨hy, fun σ hσ => hf ⟨σ, hσ⟩⟩
  · rintro ⟨hx, hf⟩
    exact ⟨⟨x, hx⟩, fun σ => hf σ.val σ.property, rfl⟩

/-- The relative algebraic closure contains the base field. -/
theorem le_algClosureFor (F : Subfield (VFType (M := M))) : F ≤ algClosureFor F := by
  intro x hx
  exact (algebraicClosure F (VFType (M := M))).algebraMap_mem ⟨x, hx⟩

/-- The henselization contains the base field. -/
theorem le_henselizationFor (F : Subfield (VFType (M := M))) : F ≤ henselizationFor F := by
  intro x hx
  exact (mem_henselizationFor_iff F x).mpr
    ⟨le_algClosureFor F hx, fun σ hσ => hσ.1 _ hx⟩

/-- The henselization lies in the relative algebraic closure. -/
theorem henselizationFor_le_algClosureFor (F : Subfield (VFType (M := M))) :
    henselizationFor F ≤ algClosureFor F :=
  fun x hx => ((mem_henselizationFor_iff F x).mp hx).choose

/-- **Input** (Engler–Prestel, *Valued Fields*, Theorems 5.2.2 and 5.2.5: the fixed field of the
decomposition group is a henselian immediate extension; §3.2: the extensions of a valuation to a
normal algebraic extension are conjugate), for an arbitrary subfield `F ⊆ VF(𝕌)`. -/
structure HenselizationInputFor (F : Subfield (VFType (M := M))) : Prop where
  /-- `F^h` is henselian -/
  henselian : HenselianLocalRing
    ((Section3.ambientValuation (M := M)).comap (henselizationFor F).subtype).valuationSubring
  /-- `F^h` has the value group of `F` -/
  immediate_value : ∀ x ∈ henselizationFor F, x ≠ 0 →
    ∃ y ∈ F, Section3.ambientValuation x = Section3.ambientValuation y
  /-- `F^h` has the residue field of `F` -/
  immediate_residue : ∀ x ∈ henselizationFor F, Section3.ambientValuation x ≤ 1 →
    ∃ y ∈ F, Section3.ambientValuation (x - y) < 1
  /-- conjugacy: if `σ ∈ Aut(F^a/F)` and `v ∘ σ`, `v` agree on an intermediate field `E`, then
  `v ∘ σ` and `v ∘ ρ` are equivalent for some `ρ ∈ Aut(F^a/E)` -/
  conjugate : ∀ (E : Subfield (VFType (M := M))), F ≤ E → E ≤ algClosureFor F →
    ∀ σ : (algClosureFor F) ≃+* (algClosureFor F), (∀ x : algClosureFor F, x.val ∈ F → σ x = x) →
      (∀ x : algClosureFor F, x.val ∈ E →
        Section3.ambientValuation (σ x).val = Section3.ambientValuation x.val) →
      ∃ ρ : (algClosureFor F) ≃+* (algClosureFor F), (∀ x : algClosureFor F, x.val ∈ E → ρ x = x) ∧
        ∀ x y : algClosureFor F,
          (Section3.ambientValuation (σ x).val ≤ Section3.ambientValuation (σ y).val ↔
            Section3.ambientValuation (ρ x).val ≤ Section3.ambientValuation (ρ y).val)

/-- Under `HenselizationInputFor F`, if `F` contains a nonzero element of the maximal ideal,
the henselization `F^h` is the `VF` part of a henselian substructure of `𝕌`. -/
theorem exists_henselizationFor_substructure (F : Subfield (VFType (M := M)))
    (hin : HenselizationInputFor F) (hc : CanonicalStructure.IsCanonical (M := M))
    {ϖ : VFType (M := M)} (hϖF : ϖ ∈ F) (hϖ : ϖ ≠ 0)
    (hϖ1 : Section3.ambientValuation ϖ < 1) :
    ∃ N : LRV.Substructure M, Section3.IsHenselian N ∧
      ∀ x : VFType (M := M), x ∈ henselizationFor F ↔ x.val ∈ N := by
  let H := henselizationFor F
  let A := algClosureFor F
  let v := Section3.ambientValuation (M := M)
  let w := v.comap A.subtype
  let u := v.comap H.subtype
  let f := Subfield.inclusion (henselizationFor_le_algClosureFor F)
  let : Algebra H A := f.toAlgebra
  have : u.HasExtension w := ⟨fun _ _ => Iff.rfl⟩
  let : IsAlgClosed (VFType (M := M)) := VFAlgClosed.isAlgClosed_vfType
  let : IsAlgClosed A := IsAlgClosure.isAlgClosed F
    (K := algebraicClosure F (VFType (M := M)))
  let a : H := ⟨ϖ, le_henselizationFor F hϖF⟩
  have ha : a ≠ 0 := fun h => hϖ (congrArg Subtype.val h)
  let : VFRV w ⊨ Axioms.ACVF := vfrv_model_ACVF w
    ⟨f a, (map_ne_zero f).mpr ha, hϖ1⟩
  let θ := ACVFQE.Models.ConcreteValued.fieldEquiv w
  let K := A.subtype.comp θ.symm.toRingHom
  have hK (x y : VFType (M := VFRV w)) :
      VFValued.predV (K x) (K y) ↔ VFValued.predV x y :=
    (Values.presentation_compatible _ _).trans
      (ACVFQE.Models.ConcreteValued.fieldEquiv_valuation w x y).symm
  have hwc : CanonicalStructure.IsCanonical (M := VFRV w) :=
    ACVFQE.Models.ConcreteValued.canonical w
  let e := (ValuedModelMap.toSortedEmbedding K hK).toLRVEmbedding
    inferInstance inferInstance hwc hc
  let g := e.comp (ACVFQE.Models.ConcreteValued.extension u w)
  let N := g.toHom.range
  have hVF (x : H) : g (Sum.inl x) = x.val.val := by
    change (ValuedModelMap.components K hK).carrierMap (θ (f x)).val = x.val.val
    rw [(ValuedModelMap.components K hK).carrierMap_vf (θ (f x)).property]
    exact congrArg (fun y : A => y.val.val) (θ.symm_apply_apply (f x))
  have hRV (x : H) : g (Sum.inr (RVCalc.rv u x)) = iRv x.val.val := by
    have hm := g.map_fun Fn.rvMap (![Sum.inl x] : Fin 1 → VFRV u)
    have he : g ∘ (![Sum.inl x] : Fin 1 → VFRV u) = ![x.val.val] := by
      funext i
      rw [Fin.eq_zero i]
      exact hVF x
    rw [he] at hm
    exact (congrArg g (ACVFQE.Models.ConcreteValued.rvMap_eq u x)).symm.trans hm
  have hRVsort (x : H) : iRV (g (Sum.inr (RVCalc.rv u x))) := by
    rw [hRV]
    exact rv_mem inferInstance x.val.property
  have hmem (x : VFType (M := M)) : x ∈ H ↔ x.val ∈ N := by
    constructor
    · intro hx
      exact ⟨Sum.inl ⟨x, hx⟩, hVF ⟨x, hx⟩⟩
    · rintro ⟨t, ht⟩
      rcases t with y | y
      · change g (Sum.inl y) = x.val at ht
        rw [hVF] at ht
        exact (Subtype.ext ht : y.val = x) ▸ y.property
      · obtain ⟨y, rfl⟩ := ACVFQE.Models.ConcreteValued.rv_surjective u y
        exact (TypedModelMap.not_rv_of_vf x.property (ht ▸ hRVsort y)).elim
  have hfield : Section3.IsVFField N := fun x hx =>
    (hmem _).mp (H.inv_mem ((hmem x).mpr hx))
  refine ⟨N, ⟨?_, hfield, ?_, ⟨ϖ, (hmem _).mp a.property, hϖ, ne_of_lt hϖ1⟩⟩, hmem⟩
  · rintro _ ⟨t, rfl⟩ ht
    rcases t with y | y
    · change iRV (g (Sum.inl y)) at ht
      rw [hVF] at ht
      exact (TypedModelMap.not_rv_of_vf y.val.property ht).elim
    · obtain ⟨y, rfl⟩ := ACVFQE.Models.ConcreteValued.rv_surjective u y
      exact ⟨y.val.val, (hmem y.val).mp y.property, y.val.property, (hRV y).symm⟩
  · have he : henselizationFor F = Section3.vfSubfield N hfield := Subfield.ext hmem
    change HenselianLocalRing (v.comap (Section3.vfSubfield N hfield).subtype).valuationSubring
    rw [← he]
    exact hin.henselian

/-- The subfield generated by a set of `VF` elements whose tags lie in `A` is contained in
`VF(dcl(A))`. -/
theorem subfieldClosure_le_dclField {A : Set M} {S : Set (VFType (M := M))}
    (hSA : ∀ x ∈ S, x.val ∈ A) :
    Subfield.closure S ≤ vfDefinableClosureField A :=
  Subfield.closure_le.mpr fun x hx => definableClosureAt_of_mem (hSA x hx) x.property

/-- Valuation comparison of polynomials over a subfield `F ≤ VF(dcl(A))` is `A`-definable. -/
theorem polynomial_comparison_definable_of (hc : CanonicalStructure.IsCanonical (M := M))
    {A : Set M} {F : Subfield (VFType (M := M))} (hF : F ≤ vfDefinableClosureField A)
    (P Q : Polynomial F) :
    A.Definable₁ LRV
      {z | ∃ hz : iVF z, Section3.ambientValuation (Polynomial.aeval ⟨z, hz⟩ P) ≤
        Section3.ambientValuation (Polynomial.aeval ⟨z, hz⟩ Q)} := by
  let D := definableClosure A
  let B : Set M := {z | ∃ hz : iVF z, Section3.ambientValuation (Polynomial.aeval ⟨z, hz⟩ P) ≤
    Section3.ambientValuation (Polynomial.aeval ⟨z, hz⟩ Q)}
  have hD (c : F) : c.val.val ∈ D :=
    ⟨.vf, hF c.property⟩
  have defD : D.Definable₁ LRV B := by
    unfold Set.Definable₁
    apply Set.definable_iff_exists_formula_sum.mpr
    let f (R : Polynomial F) : Fin (R.natDegree + 1) ⊕ Fin 1 → D ⊕ Fin 1 :=
      Sum.map (fun i => ⟨(R.coeff i.val).val.val, hD _⟩) id
    let t (R : Polynomial F) : LRV.Term (D ⊕ Fin 1) :=
      (PolynomialRoots.term (R.natDegree + 1)).relabel (f R)
    refine ⟨Relations.formula₁ (L := LRV) Rel.memVF (Term.var (Sum.inr 0)) ⊓
      Relations.formula₂ Rel.rvLe (Term.func Fn.rvMap ![t Q]) (Term.func Fn.rvMap ![t P]), ?_⟩
    ext s
    let z : D ⊕ Fin 1 → M := Sum.elim Subtype.val s
    have hsort : (Relations.formula₁ (L := LRV) Rel.memVF (Term.var (Sum.inr 0))).Realize z ↔
        iVF (s 0) := Formula.realize_rel₁ (L := LRV) (R := Rel.memVF)
      (t := Term.var (Sum.inr 0)) (v := z)
    have hrv (R : Polynomial F) :
        (Term.func Fn.rvMap ![t R]).realize z = iRv ((t R).realize z) :=
      Term.realize_functions_apply₁ (L := LRV) (f := Fn.rvMap) (t := t R) (v := z)
    have hle : (Relations.formula₂ Rel.rvLe (Term.func Fn.rvMap ![t Q])
        (Term.func Fn.rvMap ![t P])).Realize z ↔
        iLe (iRv ((t Q).realize z)) (iRv ((t P).realize z)) := by
      refine (Formula.realize_rel₂ (L := LRV) (R := Rel.rvLe) (v := z)).trans ?_
      change iLe ((Term.func Fn.rvMap ![t Q]).realize z)
        ((Term.func Fn.rvMap ![t P]).realize z) ↔ _
      rw [hrv, hrv]
    change s 0 ∈ B ↔ (_ ⊓ _ : LRV.Formula _).Realize z
    rw [Formula.realize_inf, hsort, hle]
    change (∃ hz : iVF (s 0), Section3.ambientValuation (Polynomial.aeval ⟨s 0, hz⟩ P) ≤
      Section3.ambientValuation (Polynomial.aeval ⟨s 0, hz⟩ Q)) ↔ iVF (s 0) ∧
      iLe (iRv ((t Q).realize (Sum.elim Subtype.val s)))
        (iRv ((t P).realize (Sum.elim Subtype.val s)))
    have ht (R : Polynomial F) (hz : iVF (s 0)) :
        (t R).realize (Sum.elim Subtype.val s) =
          (Polynomial.aeval (A := VFType (M := M)) ⟨s 0, hz⟩ R).val := by
      let x : VFType (M := M) := ⟨s 0, hz⟩
      change ((PolynomialRoots.term (R.natDegree + 1)).relabel (f R)).realize
        (Sum.elim Subtype.val s) = (Polynomial.aeval x R).val
      rw [Term.realize_relabel]
      have h : Sum.elim (Subtype.val : D → M) s ∘ f R =
          Sum.elim (fun i : Fin (R.natDegree + 1) => (R.coeff i.val).val.val) ![s 0] := by
        funext i
        rcases i with i | i
        · rfl
        · rw [Fin.eq_zero i]; rfl
      rw [h]
      exact (PolynomialRoots.term_realize (R.natDegree + 1)
        (fun i => (R.coeff i.val).val) x).trans
        (congrArg Subtype.val (PolynomialRoots.eval₂_eq_sum F R x).symm)
    constructor
    · rintro ⟨hz, hv⟩
      refine ⟨hz, ?_⟩
      rw [ht P hz, ht Q hz]
      exact (Values.presentation_compatible _ _).mpr hv
    · rintro ⟨hz, hv⟩
      rw [ht P hz, ht Q hz] at hv
      exact ⟨hz, (Values.presentation_compatible _ _).mp hv⟩
  exact SpecialTransformations.DefinableConstants.eliminate_parameters _
    (fun z hz => (mem_definableClosure_iff_raw hc _ z).mp hz) defD

omit [M ⊨ Axioms.ACVF] in
/-- In a `κ`-saturated structure, if `x` is the unique realization of its complete type over a
small set `S`, then `{x}` is `S`-definable. -/
theorem singleton_definable_of_type (S : Set M) {κ : Cardinal} (hsat : Saturated M κ)
    (hκ : Cardinal.aleph0 ≤ κ) (hS : Cardinal.mk S < κ) (x : M)
    (h : ∀ y : M, (∀ B : Set M, S.Definable₁ LRV B → (x ∈ B ↔ y ∈ B)) → y = x) :
    S.Definable₁ LRV {x} := by
  classical
  let T := insert x S
  let j : S → T := fun a => ⟨a.val, Set.mem_insert_of_mem _ a.property⟩
  let lift (φ : LRV.BoundedFormula S 1) : LRV.BoundedFormula T 1 :=
    BoundedFormula.relabelEquiv (Equiv.refl _) (φ.relabel (Sum.inl ∘ j))
  let sep : LRV.BoundedFormula T 1 :=
    (BoundedFormula.equal (.var (.inr 0)) (.var (.inl ⟨x, Set.mem_insert x S⟩))).not
  let p : Set (LRV.BoundedFormula S 1) := {φ | φ.Realize Subtype.val ![x]}
  have hlift (φ : LRV.BoundedFormula S 1) (z : Fin 1 → M) :
      (lift φ).Realize Subtype.val z ↔ φ.Realize Subtype.val z := by
    simp only [lift, BoundedFormula.realize_relabelEquiv, Equiv.coe_refl,
      Function.comp_id, BoundedFormula.realize_relabel, Fin.natAdd_zero]
    rfl
  have hsep (z : Fin 1 → M) : sep.Realize Subtype.val z ↔ z 0 ≠ x := by
    rfl
  have hone (z : Fin 1 → M) : ![z 0] = z := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  have hbad : ¬ ∃ z : Fin 1 → M, ∀ φ ∈ insert sep (lift '' p), φ.Realize Subtype.val z := by
    rintro ⟨z, hz⟩
    have hzall (φ : LRV.BoundedFormula S 1) (hφ : φ ∈ p) : φ.Realize Subtype.val z :=
      (hlift φ z).mp (hz _ (Set.mem_insert_of_mem _ ⟨φ, hφ, rfl⟩))
    apply (hsep z).mp (hz sep (Set.mem_insert _ _))
    apply h (z 0)
    intro B hB
    obtain ⟨φ, hφ⟩ := raw_definable_formula hB
    rw [← hφ x, ← hφ (z 0), hone z]
    refine ⟨hzall φ, fun hb => ?_⟩
    by_contra hx
    exact (BoundedFormula.realize_not.mp (hzall φ.not (BoundedFormula.realize_not.mpr hx))) hb
  obtain ⟨l, hl, hno⟩ := hsat.finite_inconsistent (Subtype.val : T → M)
    (small_insert hκ S hS x) _ hbad
  let pick (φ : LRV.BoundedFormula T 1) : LRV.BoundedFormula S 1 :=
    if h : φ ∈ lift '' p then h.choose else ⊤
  let ψ := (l.map pick).foldr (· ⊓ ·) ⊤
  have hp (φ : LRV.BoundedFormula T 1) : pick φ ∈ p := by
    unfold pick
    split
    · rename_i hf
      exact hf.choose_spec.1
    · exact BoundedFormula.realize_top.mpr trivial
  have hreal (l' : List (LRV.BoundedFormula T 1)) (z : Fin 1 → M) :
      ((l'.map pick).foldr (· ⊓ ·) ⊤).Realize Subtype.val z ↔
        ∀ φ ∈ l', (pick φ).Realize Subtype.val z := by
    induction l' with
    | nil => simp only [List.map_nil, List.foldr_nil, BoundedFormula.realize_top,
        List.not_mem_nil, false_implies, implies_true]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, BoundedFormula.realize_inf, ih,
        List.forall_mem_cons]
  have hsingle (z : Fin 1 → M) : ψ.Realize Subtype.val z ↔ z 0 = x := by
    constructor
    · intro hz
      by_contra hx
      apply hno
      refine ⟨z, fun φ hφ => ?_⟩
      rcases hl φ hφ with rfl | hf
      · exact (hsep z).mpr hx
      · rw [← hf.choose_spec.2]
        apply (hlift _ z).mpr
        simpa only [pick, dite_eq_left hf] using (hreal l z).mp hz φ hφ
    · intro he
      rw [← hone z, he]
      exact (hreal l _).mpr (fun φ _ => hp φ)
  unfold Set.Definable₁
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨ψ.toFormula, ?_⟩
  ext z
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    BoundedFormula.realize_toFormula]
  simpa only [Sum.elim_comp_inl, Sum.elim_comp_inr] using (hsingle z).symm

/-- Every element of `F^h` is the unique realization of its complete type over any parameter set
`A` with `F ≤ VF(dcl(A))`, under `HenselizationInputFor F`. -/
theorem henselizationFor_type_unique (hc : CanonicalStructure.IsCanonical (M := M))
    {A : Set M} {F : Subfield (VFType (M := M))} (hF : F ≤ vfDefinableClosureField A)
    (hin : HenselizationInputFor F)
    (x : VFType (M := M)) (hx : x ∈ henselizationFor F) (y : M)
    (ht : ∀ B : Set M, A.Definable₁ LRV B → (x.val ∈ B ↔ y ∈ B)) :
    y = x.val := by
  let A' := algebraicClosure F (VFType (M := M))
  let : IsAlgClosed (VFType (M := M)) := VFAlgClosed.isAlgClosed_vfType
  let j : A' →ₐ[F] VFType (M := M) := A'.val
  let v := Section3.ambientValuation (M := M)
  let w := v.comap A'.toSubfield.subtype
  obtain ⟨hxA, hxfix⟩ := (mem_henselizationFor_iff F x).mp hx
  let a : A' := ⟨x, hxA⟩
  let P := minpoly F a
  have ha : IsIntegral F a := Algebra.IsIntegral.isIntegral a
  let D := {z : M | DefinableClosureAt A .vf z}
  have hD (c : F) : c.val.val ∈ D := hF c.property
  have hroot_def : A.Definable₁ LRV (PolynomialRoots.rootSet F P) :=
    ((PolynomialRoots.rootSet_definable D F hD P).eliminate_sorted_definable_params
      (fun z hz => ⟨.vf, hz⟩)).raw_definable
  have hroot_x : x.val ∈ PolynomialRoots.rootSet F P := by
    refine ⟨x.property, ?_⟩
    change Polynomial.aeval (j a) P = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨hy, hroot_y⟩ := (ht _ hroot_def).mp hroot_x
  let yVF : VFType (M := M) := ⟨y, hy⟩
  have hyA : yVF ∈ A' := (mem_algebraicClosure_iff (F := F)).mpr
    ⟨P, minpoly.ne_zero ha, hroot_y⟩
  let b : A' := ⟨yVF, hyA⟩
  have hb : Polynomial.aeval b P = 0 := by
    apply j.injective
    change j (Polynomial.aeval b P) = j 0
    rw [← Polynomial.aeval_algHom_apply (f := j), map_zero]
    exact hroot_y
  obtain ⟨s, hsa⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (normal_iff.mp (inferInstance : Normal F A')) hb
  let σ := (AlgEquiv.ofBijective s (s.normal_bijective F A' A')).toRingEquiv
  have hσa : σ a = b := hsa
  have hσF (c : A') (hcF : c.val ∈ F) : σ c = c := s.commutes (⟨c.val, hcF⟩ : F)
  let E := IntermediateField.adjoin F ({a} : Set A')
  let k : E →ₐ[F] VFType (M := M) := j.comp E.val
  let l : E →ₐ[F] VFType (M := M) := j.comp (s.comp E.val)
  have hE : (v.comap k.toRingHom).IsEquiv (v.comap l.toRingHom) := by
    intro z z'
    obtain ⟨R, rfl⟩ := (IntermediateField.adjoin.powerBasis ha).exists_eq_aeval' z
    obtain ⟨T, rfl⟩ := (IntermediateField.adjoin.powerBasis ha).exists_eq_aeval' z'
    change v (k (Polynomial.aeval _ R)) ≤ v (k (Polynomial.aeval _ T)) ↔
      v (l (Polynomial.aeval _ R)) ≤ v (l (Polynomial.aeval _ T))
    simp only [← Polynomial.aeval_algHom_apply]
    change v (Polynomial.aeval x R) ≤ v (Polynomial.aeval x T) ↔
      v (Polynomial.aeval (j (σ a)) R) ≤ v (Polynomial.aeval (j (σ a)) T)
    rw [hσa]
    have he := ht _ (polynomial_comparison_definable_of hc hF R T)
    exact ⟨fun h => ((he.mp ⟨x.property, h⟩).choose_spec),
      fun h => ((he.mpr ⟨hy, h⟩).choose_spec)⟩
  let E' := E.toSubfield.map A'.toSubfield.subtype
  have hFE : F ≤ E' := fun c hcF => ⟨algebraMap F A' ⟨c, hcF⟩, E.algebraMap_mem _, rfl⟩
  have hEA : E' ≤ algClosureFor F := by rintro _ ⟨c, _, rfl⟩; exact c.property
  have hσE (c : A') (hcE : c.val ∈ E') : v (σ c).val = v c.val := by
    obtain ⟨d, hd, hdc⟩ := hcE
    have he : d = c := Subtype.ext hdc
    subst c
    let : Algebra.IsAlgebraic F E := IntermediateField.isAlgebraic_adjoin_simple ha
    exact (algebraic_valuation_eq (v.comap k.toRingHom) (v.comap l.toRingHom) hE
      (fun c => congrArg v ((k.commutes c).trans (l.commutes c).symm))
      (Algebra.IsAlgebraic.isAlgebraic (⟨d, hd⟩ : E))).symm
  obtain ⟨ρ, hρE, hconj⟩ := hin.conjugate E' hFE hEA σ hσF hσE
  have hsame (c : A') : v (σ c).val = v (ρ c).val :=
    algebraic_valuation_eq (F := F) (w.comap σ.toRingHom) (w.comap ρ.toRingHom) hconj
      (fun d : F => congrArg (fun z : A' => v z.val)
        ((hσF _ d.property).trans (hρE _ (hFE d.property)).symm))
      (Algebra.IsAlgebraic.isAlgebraic c)
  let ρ' : A' ≃+* A' := ρ
  let τ : A' ≃+* A' := ρ'.symm.trans σ
  have hτ : τ ∈ decompositionFor F := by
    refine ⟨fun c hcF => ?_, fun c => ?_⟩
    · change σ (ρ.symm c) = c
      have he : ρ.symm c = c := ρ.injective ((ρ.apply_symm_apply c).trans
        (hρE c (hFE hcF)).symm)
      rw [he, hσF c hcF]
    · change v (σ (ρ.symm c)).val = v c.val
      rw [hsame, ρ.apply_symm_apply]
  have haE₀ : a ∈ E := IntermediateField.subset_adjoin F ({a} : Set A') (Set.mem_singleton _)
  have haE : a.val ∈ E' := ⟨a, haE₀, rfl⟩
  have he : τ a = b := by
    change σ (ρ.symm a) = b
    rw [show ρ.symm a = a from ρ.injective ((ρ.apply_symm_apply a).trans (hρE a haE).symm), hσa]
  exact congrArg (fun z : A' => z.val.val) (he.symm.trans (hxfix τ hτ))

/-- For a small set `A` of `VF` generators generating a subfield `F ⊆ VF(𝕌)` with a point
`ϖ ∈ F` (`ϖ ≠ 0`, `v(ϖ) < 1`), under `HenselizationInputFor F`, `VF(dcl(A)) = F^h`. -/
theorem definableClosure_vf_eq_henselizationFor
    (hc : CanonicalStructure.IsCanonical (M := M))
    {A : Set M} {F : Subfield (VFType (M := M))}
    {κ : Cardinal} (h00 : M ⊨ Axioms.ACVF00) (hκ : Cardinal.aleph0 < κ)
    (hsat : Saturated M κ) (hA : Cardinal.mk A < κ)
    (hAF : ∀ a ∈ A, ∃ x : VFType (M := M), x ∈ F ∧ x.val = a)
    (hFdcl : F ≤ vfDefinableClosureField A)
    {ϖ : VFType (M := M)} (hϖF : ϖ ∈ F) (hϖ : ϖ ≠ 0)
    (hϖ1 : Section3.ambientValuation ϖ < 1)
    (hin : HenselizationInputFor F) (x : VFType (M := M)) :
    x.val ∈ definableClosureSubstructure hc A ↔ x ∈ henselizationFor F := by
  obtain ⟨N, hN, hmem⟩ := exists_henselizationFor_substructure F hin hc hϖF hϖ hϖ1
  have hAN : A ⊆ (N : Set M) := by
    intro a ha
    obtain ⟨y, hyF, rfl⟩ := hAF a ha
    exact (hmem y).mp (le_henselizationFor F hyF)
  constructor
  · intro hx
    exact (hmem x).mpr (hN.definableClosure_subset hc h00 (definableClosure_mono hAN hx))
  · intro hx
    change x.val ∈ definableClosure A
    apply (mem_definableClosure_iff_raw hc _ _).mpr
    apply singleton_definable_of_type A hsat hκ.le hA
    exact henselizationFor_type_unique hc hFdcl hin x hx

/-- For a small set `A` of `VF` generators generating a subfield `F ⊆ VF(𝕌)` with a point
`ϖ ∈ F` (`ϖ ≠ 0`, `v(ϖ) < 1`), under `HenselizationInputFor F`, `dcl(A)` is a henselian
substructure of `𝕌`. -/
theorem definableClosure_isHenselian_of_henselizationFor
    (hc : CanonicalStructure.IsCanonical (M := M))
    {A : Set M} {F : Subfield (VFType (M := M))}
    {κ : Cardinal} (h00 : M ⊨ Axioms.ACVF00) (hκ : Cardinal.aleph0 < κ)
    (hsat : Saturated M κ) (hA : Cardinal.mk A < κ)
    (hAF : ∀ a ∈ A, ∃ x : VFType (M := M), x ∈ F ∧ x.val = a)
    (hFdcl : F ≤ vfDefinableClosureField A)
    {ϖ : VFType (M := M)} (hϖF : ϖ ∈ F) (hϖ : ϖ ≠ 0)
    (hϖ1 : Section3.ambientValuation ϖ < 1)
    (hin : HenselizationInputFor F) :
    Section3.IsHenselian (definableClosureSubstructure hc A) := by
  obtain ⟨N, hN, hmem⟩ := exists_henselizationFor_substructure F hin hc hϖF hϖ hϖ1
  have hVF (x : VFType (M := M)) : x.val ∈ definableClosureSubstructure hc A ↔ x.val ∈ N :=
    (definableClosure_vf_eq_henselizationFor hc h00 hκ hsat hA hAF hFdcl hϖF hϖ hϖ1 hin x).trans
      (hmem x)
  have hAN : A ⊆ (N : Set M) := by
    intro a ha
    obtain ⟨y, hyF, rfl⟩ := hAF a ha
    exact (hmem y).mp (le_henselizationFor F hyF)
  have hle : definableClosureSubstructure hc A ≤ N := fun z hz =>
    hN.definableClosure_subset hc h00 (definableClosure_mono hAN hz)
  have he : definableClosureSubstructure hc A = N := by
    apply le_antisymm hle
    intro z hz
    rcases TypedModelMap.sort_cover z with hv | hr
    · exact (hVF ⟨z, hv⟩).mpr hz
    · obtain ⟨x, hx, hxVF, rfl⟩ := hN.vfGenerated z hz hr
      exact (definableClosureSubstructure hc A).fun_mem Fn.rvMap ![x] (fun i => by
        rw [Fin.eq_zero i]
        exact (hVF ⟨x, hxVF⟩).mpr hx)
  rw [he]
  exact hN

/-- `VF(dcl(A))` is a field for every parameter set `A` (inverses are definable). -/
theorem definableClosureSubstructure_isVFField
    (hc : CanonicalStructure.IsCanonical (M := M)) (A : Set M) :
    Section3.IsVFField (definableClosureSubstructure hc A) := by
  intro x hx
  change x.val ∈ definableClosure A at hx
  change (x⁻¹).val ∈ definableClosure A
  rw [mem_definableClosure_iff_raw hc] at hx ⊢
  exact (definableClosureAt_vf_inv A x
    ((definableClosureAt_iff_raw hc A .vf x.val).mpr ⟨hx, x.property⟩)).raw_definable

/-- In a model of `ACVF(0,0)`, the residue field of any subfield `F ⊆ VF(𝕌)` has characteristic
zero. -/
theorem subfield_residueField_charZero (h00 : M ⊨ Axioms.ACVF00)
    (F : Subfield (VFType (M := M))) :
    CharZero (IsLocalRing.ResidueField
      ((Section3.ambientValuation (M := M)).comap F.subtype).valuationSubring) := by
  let R := ((Section3.ambientValuation (M := M)).comap F.subtype).valuationSubring
  apply charZero_of_inj_zero
  intro n hn
  by_contra hn0
  have hmem : (n : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact hn
  have hlt : Section3.ambientValuation (n : VFType (M := M)) < 1 := by
    have hv := (Valuation.mem_maximalIdeal_iff F
      ((Section3.ambientValuation (M := M)).comap F.subtype)).mp hmem
    have hcoe : F.subtype (R.subtype (n : R)) = (n : VFType (M := M)) := by
      rw [map_natCast, map_natCast]
    exact hcoe ▸ hv
  have heq : Section3.ambientValuation (n : VFType (M := M)) = 1 :=
    Barycentre.natCast_value_one Section3.ambientValuation Values.presentation_compatible h00 n hn0
  exact (ne_of_lt hlt) heq

end GeneralHenselization

section PointedBase

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))

/-- `𝕊_ϖ = dcl(ϖ)`. -/
def pointedBase (ϖ : M) : LRV.Substructure M :=
  definableClosureSubstructure hc {ϖ}

variable (ϖ : VFType (M := M))

/-- `F = ℚ(ϖ) ⊆ VF(𝕌)`. -/
def ratField : Subfield (VFType (M := M)) := Subfield.closure {ϖ}

/-- `F^a`: the elements of `VF(𝕌)` algebraic over `F`. -/
def algClosure (ϖ : VFType (M := M)) : Subfield (VFType (M := M)) :=
  algClosureFor (ratField ϖ)

/-- The decomposition group `D`: the automorphisms of `F^a` over `F` that preserve the valuation
(for the canonical compatible valuation `Section3.ambientValuation`). -/
def decomposition : Subgroup ((algClosure ϖ) ≃+* (algClosure ϖ)) :=
  decompositionFor (ratField ϖ)

/-- `F^h`: the fixed field of `D` in `F^a`. -/
def henselization (ϖ : VFType (M := M)) : Subfield (VFType (M := M)) :=
  henselizationFor (ratField ϖ)

/-- **Input** (Engler–Prestel, *Valued Fields*, Theorems 5.2.2 and 5.2.5: the fixed field of the
decomposition group is a henselian immediate extension; §3.2: the extensions of a valuation to a
normal algebraic extension are conjugate), for `F = ℚ(ϖ)` inside `VF(𝕌)`. -/
structure HenselizationInput : Prop where
  /-- `F^h` is henselian -/
  henselian : HenselianLocalRing
    ((Section3.ambientValuation (M := M)).comap (henselization ϖ).subtype).valuationSubring
  /-- `F^h` has the value group of `F` -/
  immediate_value : ∀ x ∈ henselization ϖ, x ≠ 0 →
    ∃ y ∈ ratField ϖ, Section3.ambientValuation x = Section3.ambientValuation y
  /-- `F^h` has the residue field of `F` -/
  immediate_residue : ∀ x ∈ henselization ϖ, Section3.ambientValuation x ≤ 1 →
    ∃ y ∈ ratField ϖ, Section3.ambientValuation (x - y) < 1
  /-- conjugacy: if `σ ∈ Aut(F^a/F)` and `v ∘ σ`, `v` agree on an intermediate field `E`, then
  `v ∘ σ` and `v ∘ ρ` are equivalent for some `ρ ∈ Aut(F^a/E)` -/
  conjugate : ∀ (E : Subfield (VFType (M := M))), ratField ϖ ≤ E → E ≤ algClosure ϖ →
    ∀ σ : (algClosure ϖ) ≃+* (algClosure ϖ), (∀ x : algClosure ϖ, x.val ∈ ratField ϖ → σ x = x) →
      (∀ x : algClosure ϖ, x.val ∈ E →
        Section3.ambientValuation (σ x).val = Section3.ambientValuation x.val) →
      ∃ ρ : (algClosure ϖ) ≃+* (algClosure ϖ), (∀ x : algClosure ϖ, x.val ∈ E → ρ x = x) ∧
        ∀ x y : algClosure ϖ,
          (Section3.ambientValuation (σ x).val ≤ Section3.ambientValuation (σ y).val ↔
            Section3.ambientValuation (ρ x).val ≤ Section3.ambientValuation (ρ y).val)

/-- The pointed henselization input gives the subfield-parametric input for `ℚ(ϖ)`. -/
theorem HenselizationInput.toFor {ϖ : VFType (M := M)} (hin : HenselizationInput ϖ) :
    HenselizationInputFor (ratField ϖ) :=
  ⟨hin.henselian, hin.immediate_value, hin.immediate_residue, hin.conjugate⟩

/-- The valuation of `F = ℚ(ϖ)` is the `ϖ`-adic one. If the least nonzero coefficient of
`P ∈ ℚ[x]` is that of `x^j`, then `vv(P(ϖ)) = j vv(ϖ)`. -/
theorem ratField_valuation (h00 : M ⊨ Axioms.ACVF00) (hϖ : ϖ ≠ 0)
    (hϖ1 : Section3.ambientValuation ϖ < 1) (P : Polynomial ℚ) (hP : P ≠ 0) :
    (letI := vfCharZero h00; Section3.ambientValuation (Polynomial.aeval ϖ P)) =
      Section3.ambientValuation ϖ ^ P.natTrailingDegree := by
  let := vfCharZero h00
  exact valuation_aeval_eq_leading Section3.ambientValuation
    (fun r hr => by rw [eq_ratCast]; exact ratCast_value_one h00 r hr) hϖ hϖ1 P hP

/-- Leading-term identity in `𝕌`: for a nonzero polynomial `P = ∑ a_i x^i ∈ ℚ[x]` with lowest
nonzero coefficient `a_j`, `rv(P(ϖ)) = rv(a_j) · rv(ϖ)^j`. -/
theorem ratField_rv (h00 : M ⊨ Axioms.ACVF00) (hϖ : ϖ ≠ 0)
    (hϖ1 : Section3.ambientValuation ϖ < 1) (P : Polynomial ℚ) (hP : P ≠ 0) :
    (letI := vfCharZero h00; CanonicalRV.encodedRv (Polynomial.aeval ϖ P)) =
      CanonicalRV.encodedRv (P.coeff P.natTrailingDegree : VFType (M := M)) *
        CanonicalRV.encodedRv ϖ ^ P.natTrailingDegree := by
  let := vfCharZero h00
  simpa only [eq_ratCast] using encodedRv_aeval_eq_leading
    (fun r hr => by rw [eq_ratCast]; exact ratCast_value_one h00 r hr) hϖ hϖ1 P hP

/-- Leading-term identity in `𝕌` for integer polynomials (paper I, proof of Lemma 4.1): for a
nonzero polynomial `P = ∑ a_i x^i ∈ ℤ[x]` with lowest nonzero coefficient `a_j`,
`rv(P(ϖ)) = rv(a_j) · rv(ϖ)^j`. -/
theorem intPoly_rv (h00 : M ⊨ Axioms.ACVF00) (hϖ : ϖ ≠ 0)
    (hϖ1 : Section3.ambientValuation ϖ < 1) (P : Polynomial ℤ) (hP : P ≠ 0) :
    CanonicalRV.encodedRv (Polynomial.aeval ϖ P) =
      CanonicalRV.encodedRv (P.coeff P.natTrailingDegree : VFType (M := M)) *
        CanonicalRV.encodedRv ϖ ^ P.natTrailingDegree := by
  let v := Section3.ambientValuation (M := M)
  have hres (n : ℕ) (hn : n ≠ 0) : v (n : VFType (M := M)) = 1 :=
    Barycentre.natCast_value_one v Values.presentation_compatible h00 n hn
  have hrv : _root_.RVCalc.rv v (Polynomial.aeval ϖ P) =
      _root_.RVCalc.rv v ((P.coeff P.natTrailingDegree : VFType (M := M)) *
        ϖ ^ P.natTrailingDegree) := by
    change rvWithZero v (Polynomial.aeval ϖ P) = rvWithZero v _
    rw [rvWithZero_mul, rvWithZero_pow]
    exact rv_aeval_int_eq_leading v hres hϖ hϖ1 P hP
  have heq := (CanonicalRV.same_fibers v Values.presentation_compatible _ _).mp hrv
  rw [heq]
  exact (RVOperations.rv_mul _ _).trans (congrArg _ (map_pow RVOperations.rvHom ϖ _))

private theorem ratField_representation (h00 : M ⊨ Axioms.ACVF00) {x : VFType (M := M)}
    (hx : x ∈ ratField ϖ) :
    let := vfCharZero h00
    ∃ P Q : Polynomial ℚ, x = Polynomial.aeval ϖ P / Polynomial.aeval ϖ Q := by
  let := vfCharZero h00
  let E := IntermediateField.adjoin ℚ ({ϖ} : Set (VFType (M := M)))
  have hE : ratField ϖ ≤ E.toSubfield :=
    Subfield.closure_le.mpr (IntermediateField.subset_adjoin ℚ {ϖ})
  exact (IntermediateField.mem_adjoin_simple_iff ℚ x).mp (hE hx)

private theorem ratField_residue (h00 : M ⊨ Axioms.ACVF00) (hϖ : ϖ ≠ 0)
    (hϖ1 : Section3.ambientValuation ϖ < 1) (x : VFType (M := M))
    (hx : x ∈ ratField ϖ) (hx1 : Section3.ambientValuation x ≤ 1) :
    ∃ r : ℚ, Section3.ambientValuation (x - (r : VFType (M := M))) < 1 := by
  let := vfCharZero h00
  let v := Section3.ambientValuation (M := M)
  obtain ⟨P, Q, he⟩ := ratField_representation ϖ h00 hx
  exact residue_of_aeval_div v (ratCast_value_one h00) hϖ hϖ1 he hx1

/-- The value group of `F = ℚ(ϖ)` under `Section3.ambientValuation` is the integer powers of
`ambientValuation ϖ`, before passing to the henselization (no `HenselizationInput` needed). -/
theorem ratField_ambientValueGroup_eq (h00 : M ⊨ Axioms.ACVF00) (hϖ : ϖ ≠ 0)
    (hϖ1 : Section3.ambientValuation ϖ < 1) :
    {γ | ∃ x : VFType (M := M), x ∈ ratField ϖ ∧ x ≠ 0 ∧
        Section3.ambientValuation x = γ} =
      {γ | ∃ n : ℤ, Section3.ambientValuation ϖ ^ n = γ} := by
  let := vfCharZero h00
  ext γ
  constructor
  · rintro ⟨x, hx, hx0, rfl⟩
    obtain ⟨P, Q, hPQ⟩ := ratField_representation ϖ h00 hx
    have hP : P ≠ 0 := fun h => hx0 (by simp only [hPQ, h, map_zero, zero_div])
    have hQ : Q ≠ 0 := fun h => hx0 (by simp only [hPQ, h, map_zero, div_zero])
    refine ⟨(P.natTrailingDegree : ℤ) - Q.natTrailingDegree, ?_⟩
    rw [hPQ, map_div₀, ratField_valuation ϖ h00 hϖ hϖ1 P hP,
      ratField_valuation ϖ h00 hϖ hϖ1 Q hQ,
      zpow_sub₀ (Section3.ambientValuation.ne_zero_iff.mpr hϖ), zpow_natCast, zpow_natCast]
  · rintro ⟨n, rfl⟩
    have hϖF : ϖ ∈ ratField ϖ := Subfield.subset_closure (Set.mem_singleton ϖ)
    exact ⟨ϖ ^ n, (ratField ϖ).zpow_mem hϖF n, zpow_ne_zero n hϖ,
      map_zpow₀ Section3.ambientValuation ϖ n⟩

/-- The value group of `F = ℚ(ϖ)` is `ℤ vv(ϖ)` as an equality of subsets of `Γ(𝕌)` (written
multiplicatively: the cyclic subgroup generated by `vv(ϖ)`), before passing to the henselization
(no `HenselizationInput` needed). -/
theorem ratField_valueGroup_eq (h00 : M ⊨ Axioms.ACVF00) (hϖ : ϖ ≠ 0)
    (hϖ1 : Section3.ambientValuation ϖ < 1) :
    {γ : Γ M | ∃ (x : VFType (M := M)) (hx0 : x ≠ 0),
        x ∈ ratField ϖ ∧ vfFiniteValue x hx0 = γ} =
      (Subgroup.zpowers (vfFiniteValue ϖ hϖ) : Set (Γ M)) := by
  ext γ
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨x, hx0, hx, rfl⟩
    have hmem : Section3.ambientValuation x ∈
        {δ | ∃ n : ℤ, Section3.ambientValuation ϖ ^ n = δ} := by
      rw [← ratField_ambientValueGroup_eq ϖ h00 hϖ hϖ1]
      exact ⟨x, hx, hx0, rfl⟩
    obtain ⟨n, hn⟩ := hmem
    exact ⟨n, ((vfFiniteValue_eq_zpow_iff hx0 hϖ n).mpr hn.symm).symm⟩
  · rintro ⟨n, rfl⟩
    have hϖF : ϖ ∈ ratField ϖ := Subfield.subset_closure (Set.mem_singleton ϖ)
    exact ⟨ϖ ^ n, zpow_ne_zero n hϖ, (ratField ϖ).zpow_mem hϖF n,
      (vfFiniteValue_eq_zpow_iff (zpow_ne_zero n hϖ) hϖ n).mpr
        (map_zpow₀ Section3.ambientValuation ϖ n)⟩

/-- The residue field of `F = ℚ(ϖ)` has characteristic zero. -/
theorem ratField_residueField_charZero (h00 : M ⊨ Axioms.ACVF00) :
    CharZero (IsLocalRing.ResidueField
      ((Section3.ambientValuation (M := M)).comap (ratField ϖ).subtype).valuationSubring) :=
  subfield_residueField_charZero h00 (ratField ϖ)

/-- The residue field of `F = ℚ(ϖ)` is canonically isomorphic to `ℚ` as a field, before passing
to the henselization (no `HenselizationInput` needed). -/
def ratField_residueEquiv (h00 : M ⊨ Axioms.ACVF00) (hϖ : ϖ ≠ 0)
    (hϖ1 : Section3.ambientValuation ϖ < 1) :
    ℚ ≃+* IsLocalRing.ResidueField
      ((Section3.ambientValuation (M := M)).comap (ratField ϖ).subtype).valuationSubring := by
  let R := ((Section3.ambientValuation (M := M)).comap (ratField ϖ).subtype).valuationSubring
  letI : CharZero (IsLocalRing.ResidueField R) := ratField_residueField_charZero ϖ h00
  letI : CharZero (VFType (M := M)) := vfCharZero h00
  refine RingEquiv.ofBijective (Rat.castHom (IsLocalRing.ResidueField R))
    ⟨(Rat.castHom _).injective, fun k => ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := R) k
  obtain ⟨r, hr⟩ := ratField_residue ϖ h00 hϖ hϖ1 x.val.val x.val.property x.property
  refine ⟨r, ?_⟩
  have hr_coe : ((r : ratField ϖ) : VFType (M := M)) = (r : VFType (M := M)) :=
    map_ratCast (ratField ϖ).subtype r
  have hrR : (r : ratField ϖ) ∈ R := by
    change Section3.ambientValuation ((r : ratField ϖ) : VFType (M := M)) ≤ 1
    rw [hr_coe]
    by_cases hr0 : r = 0
    · rw [hr0, Rat.cast_zero, map_zero]; exact zero_le_one
    · rw [ratCast_value_one h00 r hr0]
  let rR : R := ⟨(r : ratField ϖ), hrR⟩
  have hres_r : IsLocalRing.residue R rR = Rat.castHom (IsLocalRing.ResidueField R) r := by
    have hmul : (r.den : R) * rR = (r.num : R) := by
      apply Subtype.ext
      apply Subtype.ext
      change (ratField ϖ).subtype (R.subtype ((r.den : R) * rR)) =
        (ratField ϖ).subtype (R.subtype (r.num : R))
      rw [map_mul, map_mul, map_natCast, map_natCast, map_intCast, map_intCast]
      change (r.den : VFType (M := M)) * ((r : ratField ϖ) : VFType (M := M)) =
        (r.num : VFType (M := M))
      rw [hr_coe, Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)]
    have hmul' := congrArg (IsLocalRing.residue R) hmul
    rw [map_mul, map_natCast, map_intCast] at hmul'
    change IsLocalRing.residue R rR = (r : IsLocalRing.ResidueField R)
    rw [Rat.cast_def, eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz), mul_comm]
    exact hmul'
  have hdiff : x - rR ∈ IsLocalRing.maximalIdeal R := by
    apply (Valuation.mem_maximalIdeal_iff (ratField ϖ)
      ((Section3.ambientValuation (M := M)).comap (ratField ϖ).subtype)).mpr
    change Section3.ambientValuation (x.val.val - ((r : ratField ϖ) : VFType (M := M))) < 1
    rwa [hr_coe]
  have hsub0 : IsLocalRing.residue R x - IsLocalRing.residue R rR = 0 := by
    rw [← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hdiff
  exact hres_r.symm.trans (sub_eq_zero.mp hsub0).symm

@[simp] theorem ratField_residueEquiv_apply (h00 : M ⊨ Axioms.ACVF00) (hϖ : ϖ ≠ 0)
    (hϖ1 : Section3.ambientValuation ϖ < 1) (r : ℚ) :
    ratField_residueEquiv ϖ h00 hϖ hϖ1 r =
      (r : IsLocalRing.ResidueField
        ((Section3.ambientValuation (M := M)).comap (ratField ϖ).subtype).valuationSubring) :=
  rfl

variable {κ : Cardinal} (h00 : M ⊨ Axioms.ACVF00) (hκ : Cardinal.aleph0 < κ)
  (hsat : Saturated M κ) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)

include hc h00 hκ hsat hϖ hϖ1 in
/-- `VF(𝕊_ϖ) = F^h`. -/
theorem pointedBase_vf (hin : HenselizationInput ϖ) (x : VFType (M := M)) :
    x.val ∈ pointedBase hc ϖ.val ↔ x ∈ henselization ϖ :=
  definableClosure_vf_eq_henselizationFor hc h00 hκ hsat
    ((Set.finite_singleton ϖ.val).lt_aleph0.trans hκ)
    (fun _ ha => ⟨ϖ, Subfield.subset_closure (Set.mem_singleton ϖ),
      (Set.mem_singleton_iff.mp ha).symm⟩)
    (subfieldClosure_le_dclField fun _ hx => by
      rw [Set.mem_singleton_iff.mp hx]; exact Set.mem_singleton _)
    (Subfield.subset_closure (Set.mem_singleton ϖ)) hϖ hϖ1 hin.toFor x

include hc h00 hκ hsat hϖ hϖ1 in
/-- `𝕊_ϖ` is a henselian substructure (hence a base, Fact 3.2). -/
theorem pointedBase_isHenselian (hin : HenselizationInput ϖ) :
    Section3.IsHenselian (pointedBase hc ϖ.val) :=
  definableClosure_isHenselian_of_henselizationFor hc h00 hκ hsat
    ((Set.finite_singleton ϖ.val).lt_aleph0.trans hκ)
    (fun _ ha => ⟨ϖ, Subfield.subset_closure (Set.mem_singleton ϖ),
      (Set.mem_singleton_iff.mp ha).symm⟩)
    (subfieldClosure_le_dclField fun _ hx => by
      rw [Set.mem_singleton_iff.mp hx]; exact Set.mem_singleton _)
    (Subfield.subset_closure (Set.mem_singleton ϖ)) hϖ hϖ1 hin.toFor

include hc h00 hκ hsat hϖ hϖ1 in
/-- `Γ(𝕊_ϖ) = ℤ vv(ϖ)` (multiplicatively: the powers of `vv(ϖ)`). -/
theorem pointedBase_valueGroup (hin : HenselizationInput ϖ) (x : VFType (M := M))
    (hx : x.val ∈ pointedBase hc ϖ.val) (hx0 : x ≠ 0) :
    ∃ n : ℤ, Section3.ambientValuation x = Section3.ambientValuation ϖ ^ n := by
  let := vfCharZero h00
  obtain ⟨y, hy, he⟩ := hin.immediate_value x
    ((pointedBase_vf hc ϖ h00 hκ hsat hϖ hϖ1 hin x).mp hx) hx0
  have hy0 : y ≠ 0 := fun h => (Section3.ambientValuation.ne_zero_iff.mpr hx0)
    (he.trans (by rw [h, map_zero]))
  obtain ⟨P, Q, hPQ⟩ := ratField_representation ϖ h00 hy
  have hP : P ≠ 0 := fun h => hy0 (by simp only [hPQ, h, map_zero, zero_div])
  have hQ : Q ≠ 0 := fun h => hy0 (by simp only [hPQ, h, map_zero, div_zero])
  refine ⟨(P.natTrailingDegree : ℤ) - Q.natTrailingDegree, ?_⟩
  rw [he, hPQ, map_div₀, ratField_valuation ϖ h00 hϖ hϖ1 P hP,
    ratField_valuation ϖ h00 hϖ hϖ1 Q hQ,
    zpow_sub₀ (Section3.ambientValuation.ne_zero_iff.mpr hϖ), zpow_natCast, zpow_natCast]

include hc h00 hκ hsat hϖ hϖ1 in
/-- The residue field of `𝕊_ϖ` is `ℚ`. -/
theorem pointedBase_residue (hin : HenselizationInput ϖ) (x : VFType (M := M))
    (hx : x.val ∈ pointedBase hc ϖ.val) (hx1 : Section3.ambientValuation x ≤ 1) :
    ∃ r : ℚ, Section3.ambientValuation (x - (r : VFType (M := M))) < 1 := by
  let v := Section3.ambientValuation (M := M)
  obtain ⟨y, hy, hxy⟩ := hin.immediate_residue x
    ((pointedBase_vf hc ϖ h00 hκ hsat hϖ hϖ1 hin x).mp hx) hx1
  have hy1 : v y ≤ 1 := by
    calc
      v y = v (x - (x - y)) := by rw [sub_sub_cancel]
      _ ≤ max (v x) (v (x - y)) := v.map_sub _ _
      _ ≤ 1 := max_le hx1 hxy.le
  obtain ⟨r, hr⟩ := ratField_residue ϖ h00 hϖ hϖ1 y hy hy1
  refine ⟨r, ?_⟩
  calc
    v (x - (r : VFType (M := M))) = v ((x - y) + (y - (r : VFType (M := M)))) :=
      congrArg v (sub_add_sub_cancel x y _).symm
    _ ≤ max (v (x - y)) (v (y - (r : VFType (M := M)))) := v.map_add _ _
    _ < 1 := max_lt hxy hr

end PointedBase

/-- `VF(𝕊_ϖ)` is a field (inverses are definable). -/
theorem pointedBase_isVFField {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) :
    Section3.IsVFField (pointedBase hc ϖ) :=
  definableClosureSubstructure_isVFField hc {ϖ}

/-- The field `VF(𝕊_ϖ)`. -/
def pointedBaseVF {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) : Subfield (VFType (M := M)) :=
  Section3.vfSubfield (pointedBase hc ϖ) (pointedBase_isVFField hc ϖ)

/-! ## Value group, residue field, and `PaperBase` of `𝕊_ϖ` -/

/-- The residue field of `𝕊_ϖ` has characteristic zero. -/
theorem pointedBase_residueField_charZero {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00) (ϖ₀ : M) :
    CharZero (IsLocalRing.ResidueField
      (Section3.valuationRing (pointedBase hc ϖ₀) (pointedBase_isVFField hc ϖ₀))) :=
  subfield_residueField_charZero h00 (pointedBaseVF hc ϖ₀)

section PointedBaseProperties

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : VFType (M := M))
  {κ : Cardinal} (h00 : M ⊨ Axioms.ACVF00) (hκ : Cardinal.aleph0 < κ)
  (hsat : Saturated M κ) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)

include hc h00 hκ hsat hϖ hϖ1 in
/-- `Γ(𝕊_ϖ) = ℤ vv(ϖ)` as an equality of subsets of `Γ(𝕌)` (written multiplicatively: the cyclic
subgroup generated by `vv(ϖ)`). -/
theorem pointedBase_valueGroup_eq (hin : HenselizationInput ϖ) :
    Section2.valueGroup (pointedBase hc ϖ.val : Set M) =
      (Subgroup.zpowers (vfFiniteValue ϖ hϖ) : Set (Γ M)) := by
  ext γ
  simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hhens := pointedBase_isHenselian hc ϖ h00 hκ hsat hϖ hϖ1 hin
    obtain ⟨a, ha, haVF, hrv⟩ := hhens.vfGenerated t.val.val ht t.val.property
    let x : VFType (M := M) := ⟨a, haVF⟩
    have hx0 : x ≠ 0 := fun h => t.property (Subtype.ext (by
      rw [← hrv]
      exact (congrArg (fun z : VFType (M := M) => iRv z.val) h).trans
        (RVCalc.rv_zero_eq inferInstance)))
    obtain ⟨n, hn⟩ := pointedBase_valueGroup hc ϖ h00 hκ hsat hϖ hϖ1 hin x ha hx0
    refine ⟨n, ?_⟩
    have htv : DiamondIntegral.Section2.rvFiniteValue t = vfFiniteValue x hx0 := by
      apply Subtype.ext
      rw [vfFiniteValue, DiamondIntegral.Section2.rvFiniteValue_val,
        DiamondIntegral.Section2.rvFiniteValue_val]
      congr 1
      exact Subtype.ext hrv.symm
    exact ((vfFiniteValue_eq_zpow_iff hx0 hϖ n).mpr hn).symm.trans htv.symm
  · rintro ⟨n, rfl⟩
    let B := pointedBaseVF hc ϖ.val
    have hϖB : ϖ ∈ B :=
      subset_definableClosure ({ϖ.val} : Set M) (Set.mem_singleton ϖ.val)
    have hpowB : ϖ ^ n ∈ B := B.zpow_mem hϖB n
    have hpow0 : ϖ ^ n ≠ 0 := zpow_ne_zero n hϖ
    let t : DiamondIntegral.Section2.RV M := ⟨CanonicalRV.encodedRv (ϖ ^ n), fun h =>
      hpow0 ((CanonicalRV.encodedRv_zero_iff (ϖ ^ n)).mp (congrArg Subtype.val h))⟩
    refine ⟨t, ?_, ?_⟩
    · exact (pointedBase hc ϖ.val).fun_mem Fn.rvMap ![(ϖ ^ n).val] (fun i => by
        rw [Fin.eq_zero i]
        exact hpowB)
    · exact (vfFiniteValue_eq_zpow_iff hpow0 hϖ n).mpr (map_zpow₀ Section3.ambientValuation ϖ n)

include hc h00 hκ hsat hϖ hϖ1 in
/-- The value group of `𝕊_ϖ` under `Section3.ambientValuation` is exactly the integer powers of
`ambientValuation ϖ`. -/
theorem pointedBase_ambientValueGroup_eq (hin : HenselizationInput ϖ) :
    {γ | ∃ x : VFType (M := M), x.val ∈ pointedBase hc ϖ.val ∧ x ≠ 0 ∧
        Section3.ambientValuation x = γ} =
      {γ | ∃ n : ℤ, Section3.ambientValuation ϖ ^ n = γ} := by
  ext γ
  constructor
  · rintro ⟨x, hx, hx0, rfl⟩
    obtain ⟨n, hn⟩ := pointedBase_valueGroup hc ϖ h00 hκ hsat hϖ hϖ1 hin x hx hx0
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, rfl⟩
    have hϖB : ϖ ∈ pointedBaseVF hc ϖ.val :=
      subset_definableClosure ({ϖ.val} : Set M) (Set.mem_singleton ϖ.val)
    exact ⟨ϖ ^ n, (pointedBaseVF hc ϖ.val).zpow_mem hϖB n, zpow_ne_zero n hϖ,
      map_zpow₀ Section3.ambientValuation ϖ n⟩

include hc h00 hκ hsat hϖ hϖ1 in
/-- The residue field of `𝕊_ϖ` is canonically isomorphic to `ℚ` as a field. -/
def pointedBase_residueEquiv (hin : HenselizationInput ϖ) :
    ℚ ≃+* IsLocalRing.ResidueField
      (Section3.valuationRing (pointedBase hc ϖ.val) (pointedBase_isVFField hc ϖ.val)) := by
  let R := Section3.valuationRing (pointedBase hc ϖ.val) (pointedBase_isVFField hc ϖ.val)
  letI : CharZero (IsLocalRing.ResidueField R) := pointedBase_residueField_charZero hc h00 ϖ.val
  letI : CharZero (VFType (M := M)) := vfCharZero h00
  refine RingEquiv.ofBijective (Rat.castHom (IsLocalRing.ResidueField R))
    ⟨(Rat.castHom _).injective, fun k => ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := R) k
  obtain ⟨r, hr⟩ := pointedBase_residue hc ϖ h00 hκ hsat hϖ hϖ1 hin x.val.val x.val.property
    x.property
  refine ⟨r, ?_⟩
  have hr_coe : ((r : pointedBaseVF hc ϖ.val) : VFType (M := M)) = (r : VFType (M := M)) :=
    map_ratCast (pointedBaseVF hc ϖ.val).subtype r
  have hrR : (r : pointedBaseVF hc ϖ.val) ∈ R := by
    change Section3.ambientValuation ((r : pointedBaseVF hc ϖ.val) : VFType (M := M)) ≤ 1
    rw [hr_coe]
    by_cases hr0 : r = 0
    · rw [hr0, Rat.cast_zero, map_zero]; exact zero_le_one
    · rw [ratCast_value_one h00 r hr0]
  let rR : R := ⟨(r : pointedBaseVF hc ϖ.val), hrR⟩
  have hres_r : IsLocalRing.residue R rR = Rat.castHom (IsLocalRing.ResidueField R) r := by
    have hmul : (r.den : R) * rR = (r.num : R) := by
      apply Subtype.ext
      apply Subtype.ext
      change (pointedBaseVF hc ϖ.val).subtype (R.subtype ((r.den : R) * rR)) =
        (pointedBaseVF hc ϖ.val).subtype (R.subtype (r.num : R))
      rw [map_mul, map_mul, map_natCast, map_natCast, map_intCast, map_intCast]
      change (r.den : VFType (M := M)) * ((r : pointedBaseVF hc ϖ.val) : VFType (M := M)) =
        (r.num : VFType (M := M))
      rw [hr_coe, Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)]
    have hmul' := congrArg (IsLocalRing.residue R) hmul
    rw [map_mul, map_natCast, map_intCast] at hmul'
    change IsLocalRing.residue R rR = (r : IsLocalRing.ResidueField R)
    rw [Rat.cast_def, eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz), mul_comm]
    exact hmul'
  have hdiff : x - rR ∈ IsLocalRing.maximalIdeal R := by
    apply (Valuation.mem_maximalIdeal_iff (pointedBaseVF hc ϖ.val)
      ((Section3.ambientValuation (M := M)).comap (pointedBaseVF hc ϖ.val).subtype)).mpr
    change Section3.ambientValuation (x.val.val - ((r : pointedBaseVF hc ϖ.val) : VFType (M := M))) < 1
    rwa [hr_coe]
  have hsub0 : IsLocalRing.residue R x - IsLocalRing.residue R rR = 0 := by
    rw [← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hdiff
  exact hres_r.symm.trans (sub_eq_zero.mp hsub0).symm

include hc h00 hκ hsat hϖ hϖ1 in
@[simp] theorem pointedBase_residueEquiv_apply (hin : HenselizationInput ϖ) (r : ℚ) :
    pointedBase_residueEquiv hc ϖ h00 hκ hsat hϖ hϖ1 hin r =
      (r : IsLocalRing.ResidueField
        (Section3.valuationRing (pointedBase hc ϖ.val) (pointedBase_isVFField hc ϖ.val))) :=
  rfl

include hc h00 hκ hsat hϖ hϖ1 in
/-- The residue field of `𝕊_ϖ` is isomorphic to `ℚ` via the canonical map `r ↦ (r : k(𝕊_ϖ))`. -/
theorem pointedBase_residueField (hin : HenselizationInput ϖ) :
    ∃ e : ℚ ≃+* IsLocalRing.ResidueField
        (Section3.valuationRing (pointedBase hc ϖ.val) (pointedBase_isVFField hc ϖ.val)),
      ∀ r : ℚ, e r = (r : IsLocalRing.ResidueField
        (Section3.valuationRing (pointedBase hc ϖ.val) (pointedBase_isVFField hc ϖ.val))) :=
  ⟨pointedBase_residueEquiv hc ϖ h00 hκ hsat hϖ hϖ1 hin,
    pointedBase_residueEquiv_apply hc ϖ h00 hκ hsat hϖ hϖ1 hin⟩

/-- `𝕊_ϖ = dcl(ϖ)` is a `PaperBase` (constructed from the primitive pointed setting and the
Engler–Prestel henselization input alone). -/
def pointedPaperBase (hhom : StronglyHomogeneous M κ) (hin : HenselizationInput ϖ) :
    PaperBase M :=
  Section3.PaperBase.ofHenselian hc h00 κ hκ hsat hhom (pointedBase hc ϖ.val)
    (IntegrationInACVF.Section7.small_definable_closure hc hκ {ϖ.val}
      ((Set.finite_singleton ϖ.val).lt_aleph0.trans hκ))
    (pointedBase_isHenselian hc ϖ h00 hκ hsat hϖ hϖ1 hin)

@[simp] theorem pointedPaperBase_base (hhom : StronglyHomogeneous M κ)
    (hin : HenselizationInput ϖ) :
    (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin).base = pointedBase hc ϖ.val :=
  rfl

theorem pointedPaperBase_valueSubgroup (hhom : StronglyHomogeneous M κ)
    (hin : HenselizationInput ϖ) :
    (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin).valueSubgroup =
      Subgroup.zpowers (vfFiniteValue ϖ hϖ) :=
  Subgroup.ext fun _ => Set.ext_iff.mp (pointedBase_valueGroup_eq hc ϖ h00 hκ hsat hϖ hϖ1 hin) _

end PointedBaseProperties

/-- In any henselian realization, `𝕊_ϖ = dcl(ϖ)` is contained in the henselian base `𝕄`. -/
theorem pointedBase_le_base (R : HenRealization) :
    pointedBase R.hc R.ϖ ≤ R.S.base :=
  R.dcl_point_le

/-- **After Lemma 4.1** (blueprint setup-replace-U): every model of `HEN₀` is isomorphic, as an
`L_RV(ϖ)`-structure, to the henselian base `𝕄 = R.S.base` of a henselian realization, and the
pointed base `𝕊_ϖ = dcl(ϖ)` of the new ambient model is contained in `𝕄`. -/
theorem exists_henRealization_pointed {K : Type}
    [LRV.Structure K] (ϖ : K) (hK : ModelsTheory ϖ HEN0) :
    ∃ (R : HenRealization) (e : K ≃[LRV] R.base),
      e ϖ = R.basePt ∧ pointedBase R.hc R.ϖ ≤ R.S.base :=
  exists_henRealization_with_dcl ϖ hK

/-! ## Lemma 4.7 -/

section BaseSpec

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := U)) {ϖU : U} (hU : ModelsTheory ϖU ACVFpt)

private theorem holds_relabel {K α β : Type} [LRV.Structure K] (ϖ : K)
    (φ : LRVpt.Formula α) (f : α → β) (s : β → K) :
    Holds ϖ (φ.relabel f) s ↔ Holds ϖ φ (s ∘ f) :=
  Formula.realize_relabel

private def oneVF {K : Type} [LRV.Structure K] :
    {y : K // iVF y} ≃ {s : Fin 1 ⊕ Fin 0 → K // IsSorted s} where
  toFun y := ⟨Sum.elim ![y.val] Fin.elim0,
    fun i => by rw [Fin.eq_zero i]; exact y.property, fun j => j.elim0⟩
  invFun s := ⟨s.val (Sum.inl 0), s.property.1 0⟩
  left_inv _ := rfl
  right_inv s := Subtype.ext (funext fun i => by
    rcases i with i | j
    · rw [Fin.eq_zero i]; rfl
    · exact j.elim0)

private def oneQuantBody (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)) :
    LRVpt.Formula (Empty ⊕ (Fin 1 ⊕ Fin 0)) := φ.relabel Sum.inr

private theorem realize_oneUnique {K : Type} [LRV.Structure K] (ϖ : K)
    (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)) :
    Models ϖ (exUniqueT (oneQuantBody φ)) ↔
      ∃! y : {y : K // iVF y}, Holds ϖ φ (Sum.elim ![y.val] Fin.elim0) := by
  change Holds ϖ (exUniqueT (oneQuantBody φ)) default ↔ _
  rw [holds_exUniqueT]
  simp only [oneQuantBody, holds_relabel, Sum.elim_comp_inr]
  exact (oneVF (K := K)).existsUnique_congr_right.symm

private theorem realize_oneAll {K : Type} [LRV.Structure K] (ϖ : K)
    (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)) :
    Models ϖ (allT (oneQuantBody φ)) ↔
      ∀ y : {y : K // iVF y}, Holds ϖ φ (Sum.elim ![y.val] Fin.elim0) := by
  change Holds ϖ (allT (oneQuantBody φ)) default ↔ _
  rw [holds_allT]
  simp only [oneQuantBody, holds_relabel, Sum.elim_comp_inr]
  refine ⟨fun h y => h (oneVF y).val (oneVF y).property, fun h s hs => ?_⟩
  have he : (oneVF ((oneVF (K := K)).symm ⟨s, hs⟩)).val = s :=
    congrArg Subtype.val ((oneVF (K := K)).apply_symm_apply ⟨s, hs⟩)
  rw [← he]
  exact h (oneVF.symm ⟨s, hs⟩)

private def localVF (L : PointedLocalField) : L.carrier ≃ {y : L.K // iVF y} where
  toFun y := ⟨Sum.inl y, ACVFQE.Models.ConcreteValued.vf_inl (vL L.carrier) y⟩
  invFun y := y.val.elim id (fun _ => 0)
  left_inv _ := rfl
  right_inv y := by
    obtain ⟨x, hx⟩ := ACVFQE.Models.ConcreteValued.of_vf (vL L.carrier) _ y.property
    apply Subtype.ext
    change Sum.inl (y.val.elim id (fun _ => 0)) = y.val
    rw [hx]
    rfl

private theorem holds_localVF (L : PointedLocalField) (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0))
    (x : L.carrier) : Holds L.pt φ (Sum.elim ![(localVF L x).val] Fin.elim0) ↔
      L.HoldsAt φ ![x] Fin.elim0 := by
  unfold PointedLocalField.HoldsAt
  have he : Sum.elim ![(localVF L x).val] Fin.elim0 = L.assign ![x] Fin.elim0 := by
    funext i
    rcases i with i | j
    · rw [Fin.eq_zero i]; rfl
    · exact j.elim0
  rw [he]

/-- The value in `L` of a formula `φ(y)` in one VF variable: the unique `y` with `L ⊨ φ(y)`, and
`0` if there is none or more than one. -/
def localValue (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)) (L : PointedLocalField) : L.carrier := by
  classical
  exact if h : ∃! y : L.carrier, L.HoldsAt φ ![y] Fin.elim0 then h.choose else 0

private theorem localValue_holds {φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)} {L : PointedLocalField}
    (h : ∃! y : L.carrier, L.HoldsAt φ ![y] Fin.elim0) :
    L.HoldsAt φ ![localValue φ L] Fin.elim0 := by
  rw [localValue, dite_eq_left h]
  exact h.choose_spec.1

private theorem localValue_eq {φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)} {L : PointedLocalField}
    (h : ∃! y : L.carrier, L.HoldsAt φ ![y] Fin.elim0) {y : L.carrier}
    (hy : L.HoldsAt φ ![y] Fin.elim0) : localValue φ L = y := by
  rw [localValue, dite_eq_left h]
  exact (h.choose_spec.2 y hy).symm

private theorem point_subst_isQF {α β : Type} {n : ℕ} {ψ : LRV.BoundedFormula α n}
    (hψ : ψ.IsQF) (f : α ⊕ Fin n → LRVpt.Term β) :
    ((incl.onFormula ψ.toFormula).subst f).IsQF := by
  induction hψ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ h₁ h₂ => exact h₁.imp h₂

include hU in
/-- **Lemma 4.7 (1).** Every `a ∈ VF(𝕊_ϖ)` is defined in `𝕌` by a quantifier-free formula `φ_a`
with `HEN₀ ⊨ ∃! y φ_a(y)`. -/
theorem base_spec_1 (a : U) (ha : a ∈ pointedBase hc ϖU) (haVF : iVF a) :
    ∃ φ : LRVpt.Formula (Fin 1 ⊕ Fin 0), φ.IsQF ∧
      (∀ y : U, iVF y → (Holds ϖU φ (Sum.elim ![y] Fin.elim0) ↔ y = a)) ∧
      ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
        ∃! y : {y : K // iVF y}, Holds ϖ φ (Sum.elim ![y.val] Fin.elim0) := by
  have hdef := (mem_definableClosure_iff_raw hc {ϖU} a).mp ha
  obtain ⟨⟨p, θ, hθ, hsingle⟩, _⟩ :=
    (definableClosureAt_iff_raw hc {ϖU} .vf a).mpr ⟨hdef, haVF⟩
  obtain ⟨ψ, hψ, _, hqe⟩ := SpecializingHK.PaperI.input_acvf_qe
    (Fin p.length) p.sorts 1 (fun _ => .vf) θ hθ
  let f : Fin p.length ⊕ Fin 1 → LRVpt.Term (Fin 1 ⊕ Fin 0) :=
    Sum.elim (fun _ => tPt) (Term.var ∘ Sum.inl)
  let φ : LRVpt.Formula (Fin 1 ⊕ Fin 0) := (incl.onFormula ψ.toFormula).subst f
  have hφ : φ.IsQF := point_subst_isQF hψ f
  have hs (y : U) (hy : iVF y) : Holds ϖU φ (Sum.elim ![y] Fin.elim0) ↔ y = a := by
    let s : Fin 1 ⊕ Fin 0 → Pointed U ϖU := Sum.elim ![Section2.Pointed.mk ϖU y] Fin.elim0
    change ((incl.onBoundedFormula ψ.toFormula).subst f).Realize s default ↔ _
    rw [BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
    have he : (fun i => (f i).realize s) =
        Section2.Pointed.mk ϖU ∘ Sum.elim p.values ![y] := by
      funext i
      rcases i with i | i
      · exact (Set.mem_singleton_iff.mp (p.mem_base i)).symm
      · rfl
    rw [he]
    change ψ.toFormula.Realize (Sum.elim p.values ![y]) ↔ _
    rw [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hsort (i : Fin 1) : sortEval .vf (![y] i) := by
      rw [Fin.eq_zero i]
      exact hy
    rw [← hqe U inferInstance p.values ![y] p.sorted hsort]
    have h := Set.ext_iff.mp hsingle (![y] : Fin 1 → U)
    exact ((and_iff_right hsort).symm.trans h.symm)
  refine ⟨φ, hφ, hs, fun K _ ϖ hK => (realize_oneUnique ϖ φ).mp ?_⟩
  apply models_HEN0_of_downward (downward_exUniqueT (isQF_relabel hφ Sum.inr)) hU _ K ϖ hK
  apply (realize_oneUnique ϖU φ).mpr
  exact ⟨⟨a, haVF⟩, (hs a haVF).mpr rfl, fun y hy => Subtype.ext ((hs y.val y.property).mp hy)⟩

/-- **Lemma 4.7 (1)**, in the local fields: if `HEN₀ ⊨ ∃! y φ(y)`, there is `N` such that every
`L ∈ 𝔏` with `p_L > N` has a unique `a_L ∈ L` with `L ⊨ φ(a_L)`. -/
theorem base_spec_1_local (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0))
    (h : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
      ∃! y : {y : K // iVF y}, Holds ϖ φ (Sum.elim ![y.val] Fin.elim0)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∃! y : L.carrier, L.HoldsAt φ ![y] Fin.elim0 := by
  obtain ⟨N, hN⟩ := eventually_models_of_HEN0 (fun K _ ϖ hK =>
    (realize_oneUnique ϖ φ).mpr (h K ϖ hK))
  refine ⟨N, fun L hL => ?_⟩
  exact (existsUnique_congr (holds_localVF L φ)).mp
    ((localVF L).existsUnique_congr_right.symm.mp ((realize_oneUnique L.pt φ).mp (hN L hL)))

set_option linter.unusedSectionVars false in
include hU in
/-- **Lemma 4.7 (1)**. Two quantifier-free formulas defining the same `a` in `𝕌`, each with a
unique solution in every model of `HEN₀`, give the same class of local values in `(∏_L L)/𝔉`. -/
theorem base_spec_1_indep (a : U) (φ φ' : LRVpt.Formula (Fin 1 ⊕ Fin 0)) (hφ : φ.IsQF)
    (hφ' : φ'.IsQF) (hφa : ∀ y : U, iVF y → (Holds ϖU φ (Sum.elim ![y] Fin.elim0) ↔ y = a))
    (hφ'a : ∀ y : U, iVF y → (Holds ϖU φ' (Sum.elim ![y] Fin.elim0) ↔ y = a))
    (hφu : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
      ∃! y : {y : K // iVF y}, Holds ϖ φ (Sum.elim ![y.val] Fin.elim0))
    (hφ'u : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
      ∃! y : {y : K // iVF y}, Holds ϖ φ' (Sum.elim ![y.val] Fin.elim0)) :
    LocalGerm.mk (localValue φ) = LocalGerm.mk (localValue φ') := by
  have hbody : ((φ.imp φ') ⊓ (φ'.imp φ)).IsQF := (hφ.imp hφ').inf (hφ'.imp hφ)
  have hσ : Models ϖU (allT (oneQuantBody ((φ.imp φ') ⊓ (φ'.imp φ)))) := by
    apply (realize_oneAll _ _).mpr
    intro y
    have he := (hφa y.val y.property).trans (hφ'a y.val y.property).symm
    exact Formula.realize_inf.mpr
      ⟨Formula.realize_imp.mpr he.mp, Formula.realize_imp.mpr he.mpr⟩
  obtain ⟨N, hN⟩ := eventually_of_downward
    ((downward_of_isQF (isQF_relabel hbody Sum.inr)).allT) hU hσ
  obtain ⟨N₁, hN₁⟩ := base_spec_1_local φ hφu
  obtain ⟨N₂, hN₂⟩ := base_spec_1_local φ' hφ'u
  apply (LocalGerm.mk_eq_mk_iff _ _).mpr
  refine ⟨max N (max N₁ N₂), fun L hL => ?_⟩
  have h₁ := hN₁ L ((le_max_left N₁ N₂).trans (le_max_right N _ ) |>.trans_lt hL)
  have h₂ := hN₂ L ((le_max_right N₁ N₂).trans (le_max_right N _ ) |>.trans_lt hL)
  have he := (realize_oneAll _ _).mp (hN L ((le_max_left N _).trans_lt hL))
    (localVF L (localValue φ L))
  exact (localValue_eq h₂ ((holds_localVF L _ _).mp
    ((Formula.realize_imp.mp (Formula.realize_inf.mp he).1)
      ((holds_localVF L _ _).mpr (localValue_holds h₁))))).symm

private theorem iInf_isQF {α β : Type} [Finite β] (f : β → LRVpt.Formula α)
    (hf : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  have fold (l : List β) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons a l ih => exact (hf a).inf ih
  unfold Formula.iInf BoundedFormula.iInf
  exact fold _

omit [U ⊨ Axioms.ACVF] in
/-- Transfer a quantifier-free formula evaluated at finitely many uniquely defined VF elements. -/
private theorem specialize_formula {n : ℕ} (hU : ModelsTheory ϖU ACVFpt)
    (a : Fin n → {y : U // iVF y}) (φ : Fin n → LRVpt.Formula (Fin 1 ⊕ Fin 0))
    (hq : ∀ i, (φ i).IsQF)
    (ha : ∀ i (y : U), iVF y → (Holds ϖU (φ i) (Sum.elim ![y] Fin.elim0) ↔ y = (a i).val))
    (hu : ∀ i (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
      ∃! y : {y : K // iVF y}, Holds ϖ (φ i) (Sum.elim ![y.val] Fin.elim0))
    (ψ : LRVpt.Formula (Fin n ⊕ Fin 0)) (hψ : ψ.IsQF)
    (h : Holds ϖU ψ (Sum.elim (Subtype.val ∘ a) Fin.elim0)) :
    ∀ᶠ L in largeP, L.HoldsAt ψ (fun i => localValue (φ i) L) Fin.elim0 := by
  let f (i : Fin n) : Fin 1 ⊕ Fin 0 → Fin n ⊕ Fin 0 := Sum.map (fun _ => i) id
  let prem := Formula.iInf fun i => (φ i).relabel (f i)
  let body := (prem.imp ψ).relabel (α := Fin n ⊕ Fin 0) (β := Empty ⊕ _) Sum.inr
  have hp : prem.IsQF := iInf_isQF _ (fun i => isQF_relabel (hq i) (f i))
  have hb : body.IsQF := isQF_relabel (hp.imp hψ) Sum.inr
  have he {K : Type} (s : Fin n ⊕ Fin 0 → K) (i : Fin n) :
      s ∘ f i = Sum.elim ![s (Sum.inl i)] Fin.elim0 := by
    funext z
    rcases z with z | z
    · rw [Fin.eq_zero z]; rfl
    · exact z.elim0
  have hbody {K : Type} [LRV.Structure K] (ϖ : K) (e : Empty → K) (s : Fin n ⊕ Fin 0 → K) :
      Holds ϖ body (Sum.elim e s) ↔
        (∀ i, Holds ϖ (φ i) (Sum.elim ![s (Sum.inl i)] Fin.elim0)) → Holds ϖ ψ s := by
    change Holds ϖ ((prem.imp ψ).relabel Sum.inr) (Sum.elim e s) ↔ _
    rw [holds_relabel, Sum.elim_comp_inr]
    refine (Formula.realize_imp (φ := prem) (ψ := ψ)).trans ?_
    have hpre : Holds ϖ prem s ↔ ∀ i, Holds ϖ (φ i) (Sum.elim ![s (Sum.inl i)] Fin.elim0) := by
      change (Formula.iInf _).Realize (M := Pointed K ϖ) s ↔ _
      rw [Formula.realize_iInf]
      exact forall_congr' fun i => (holds_relabel ϖ (φ i) (f i) s).trans (by rw [he])
    exact imp_congr hpre Iff.rfl
  have hU' : Models ϖU (allT body) := by
    apply (holds_allT ϖU body default).mpr
    intro s hs
    apply (hbody ϖU _ s).mpr
    intro hf
    have eq : s = Sum.elim (Subtype.val ∘ a) Fin.elim0 := by
      funext i
      rcases i with i | i
      · exact (ha i _ (hs.1 i)).mp (hf i)
      · exact i.elim0
    rwa [eq]
  have hlocal : ∀ᶠ L in largeP, L.Models (allT body) :=
    (eventually_largeP_iff _).mpr (eventually_of_downward (downward_of_isQF hb).allT hU hU')
  have hval : ∀ᶠ L in largeP, ∀ i, L.HoldsAt (φ i) ![localValue (φ i) L] Fin.elim0 :=
    Filter.eventually_all.mpr (fun i =>
      ((eventually_largeP_iff _).mpr (base_spec_1_local (φ i) (hu i))).mono
        (fun _ h => localValue_holds h))
  exact (hlocal.and hval).mono fun L ⟨hL, hvals⟩ => by
    let x (i : Fin n) := localValue (φ i) L
    have hh : Holds L.pt (allT body) (Empty.elim : Empty → L.K) := by
      change (allT body).Realize (M := Pointed L.K L.pt) _
      change (allT body).Realize (M := Pointed L.K L.pt) _ at hL
      exact (congrArg ((allT body).Realize (M := Pointed L.K L.pt))
        (Subsingleton.elim _ _)).mp hL
    have hr := (PointedLocalField.holds_allT L body Empty.elim).mp hh x Fin.elim0
    apply (hbody L.pt _ (L.assign x Fin.elim0)).mp hr
    exact fun i => (holds_localVF L (φ i) (x i)).mpr (hvals i)

private theorem exists_large_local (N : ℕ) : ∃ L : PointedLocalField, N < L.p := by
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
  let : Fact p.Prime := ⟨hp⟩
  let w := vL ℚ_[p]
  let L : PointedLocalField := ⟨ℚ_[p], p,
    Nat.cast_ne_zero.mpr hp.ne_zero, Padic.valuation_p_lt_one w⟩
  have hmem : (p : w.valuationSubring) ∈ IsLocalRing.maximalIdeal w.valuationSubring := by
    apply (Valuation.mem_maximalIdeal_iff _ w).mpr
    change w (w.valuationSubring.subtype (p : w.valuationSubring)) < 1
    rw [map_natCast]
    exact L.isPoint.2
  have hz := (IsLocalRing.residue_eq_zero_iff (p : w.valuationSubring)).mpr hmem
  rw [map_natCast] at hz
  have hdvd : L.p ∣ p := (CharP.cast_eq_zero_iff _ L.p p).mp hz
  have he := (hp.dvd_iff_eq (p_prime L.carrier).ne_one).mp hdvd
  exact ⟨L, (show p = L.p from he) ▸ hpN⟩

open ACVFQE.Models.HenselianTheory (FieldInterpretation)

/-- The canonical `FieldInterpretation` of `VFType` with `Section3.ambientValuation` inside a
model of `ACVF`. -/
def ambientField {K : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF] :
    FieldInterpretation (M := K) (Section3.ambientValuation (M := K)) where
  pack := Subtype.val
  injective := Subtype.val_injective
  sort z := ⟨fun h => ⟨⟨z, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.property⟩
  zero := rfl
  one := rfl
  add _ _ := rfl
  neg _ := rfl
  mul _ _ := rfl
  rvOne := RVCalc.rv_one inferInstance
  compare := Values.presentation_compatible

section PointedTerms

variable {α : Type}

private def vfZeroT : LRVpt.Term α := Term.func (Sum.inl Fn.vfZero) Fin.elim0
private def vfOneT : LRVpt.Term α := Term.func (Sum.inl Fn.vfOne) Fin.elim0
private def vfAddT (a b : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfAdd) ![a, b]
private def vfMulT (a b : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfMul) ![a, b]
private def vfNegT (a : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfNeg) ![a]

private def vfPowT (a : LRVpt.Term α) : ℕ → LRVpt.Term α
  | 0 => vfOneT
  | n + 1 => vfMulT (vfPowT a n) a

private def vfNatT : ℕ → LRVpt.Term α
  | 0 => vfZeroT
  | n + 1 => vfAddT (vfNatT n) vfOneT

private def vfIntT : ℤ → LRVpt.Term α
  | .ofNat n => vfNatT n
  | .negSucc n => vfNegT (vfNatT (n + 1))

private def valueLeT (a b : LRVpt.Term α) : LRVpt.Formula α :=
  PtTerm.le (PtTerm.rv b) (PtTerm.rv a)

private def valueEqT (a b : LRVpt.Term α) : LRVpt.Formula α := valueLeT a b ⊓ valueLeT b a

variable {K Γ M : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure M]
  {v : Valuation K Γ} (F : FieldInterpretation (M := M) v) (ϖ : M) (s : α → M)

private theorem realize_zeroT : (vfZeroT : LRVpt.Term α).realize
    (M := Pointed M ϖ) s = F.pack 0 := by
  change Structure.funMap (L := LRV) (M := M) Fn.vfZero _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfZero)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))).trans F.zero.symm

private theorem realize_oneT : (vfOneT : LRVpt.Term α).realize
    (M := Pointed M ϖ) s = F.pack 1 := by
  change Structure.funMap (L := LRV) (M := M) Fn.vfOne _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfOne)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))).trans F.one.symm

private theorem realize_addT (a b : LRVpt.Term α) (x y : K)
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x)
    (hb : b.realize (M := Pointed M ϖ) s = F.pack y) :
    (vfAddT a b).realize (M := Pointed M ϖ) s = F.pack (x + y) := by
  refine (Term.realize_functions_apply₂ (M := Pointed M ϖ) (f := Sum.inl Fn.vfAdd)
    (t₁ := a) (t₂ := b) (v := s)).trans ?_
  change iVFAdd (a.realize (M := Pointed M ϖ) s) (b.realize (M := Pointed M ϖ) s) = _
  exact (congrArg₂ iVFAdd ha hb).trans (F.add x y).symm

private theorem realize_mulT (a b : LRVpt.Term α) (x y : K)
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x)
    (hb : b.realize (M := Pointed M ϖ) s = F.pack y) :
    (vfMulT a b).realize (M := Pointed M ϖ) s = F.pack (x * y) := by
  refine (Term.realize_functions_apply₂ (M := Pointed M ϖ) (f := Sum.inl Fn.vfMul)
    (t₁ := a) (t₂ := b) (v := s)).trans ?_
  change iVFMul (a.realize (M := Pointed M ϖ) s) (b.realize (M := Pointed M ϖ) s) = _
  exact (congrArg₂ iVFMul ha hb).trans (F.mul x y).symm

private theorem realize_negT (a : LRVpt.Term α) (x : K)
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x) :
    (vfNegT a).realize (M := Pointed M ϖ) s = F.pack (-x) := by
  refine (Term.realize_functions_apply₁ (M := Pointed M ϖ) (f := Sum.inl Fn.vfNeg)
    (t := a) (v := s)).trans ?_
  change iVFNeg (a.realize (M := Pointed M ϖ) s) = _
  exact (congrArg iVFNeg ha).trans (F.neg x).symm

private theorem realize_powT (a : LRVpt.Term α) (x : K)
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x) (n : ℕ) :
    (vfPowT a n).realize (M := Pointed M ϖ) s = F.pack (x ^ n) := by
  induction n with
  | zero => rw [vfPowT, pow_zero, realize_oneT F]
  | succ n ih => rw [vfPowT, pow_succ, realize_mulT F _ _ _ _ _ _ ih ha]

private theorem realize_natT (n : ℕ) :
    (vfNatT n : LRVpt.Term α).realize (M := Pointed M ϖ) s = F.pack (n : K) := by
  induction n with
  | zero => rw [vfNatT, Nat.cast_zero, realize_zeroT F]
  | succ n ih => rw [vfNatT, Nat.cast_succ, realize_addT F _ _ _ _ _ _ ih (realize_oneT F _ _)]

private theorem realize_intT (n : ℤ) :
    (vfIntT n : LRVpt.Term α).realize (M := Pointed M ϖ) s = F.pack (n : K) := by
  cases n with
  | ofNat n =>
    simpa only [vfIntT, Int.ofNat_eq_natCast, Int.cast_natCast] using realize_natT F ϖ s n
  | negSucc n =>
    rw [vfIntT, Int.cast_negSucc, realize_negT F _ _ _ _ (realize_natT F _ _ (n + 1))]

private theorem holds_eqT {a b : LRVpt.Term α} {x y : K}
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x)
    (hb : b.realize (M := Pointed M ϖ) s = F.pack y) :
    Holds ϖ (a.equal b) s ↔ x = y := by
  change (a.equal b).Realize (M := Pointed M ϖ) s ↔ _
  exact Formula.realize_equal.trans ((congrArg₂ Eq ha hb).to_iff.trans F.injective.eq_iff)

private theorem holds_valueLeT {a b : LRVpt.Term α} {x y : K}
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x)
    (hb : b.realize (M := Pointed M ϖ) s = F.pack y) : Holds ϖ (valueLeT a b) s ↔ v x ≤ v y := by
  change (valueLeT a b).Realize (M := Pointed M ϖ) s ↔ _
  refine (Formula.realize_rel₂ (M := Pointed M ϖ) (R := Sum.inl Rel.rvLe)
    (t₁ := PtTerm.rv b) (t₂ := PtTerm.rv a) (v := s)).trans ?_
  have ra := Term.realize_functions_apply₁ (M := Pointed M ϖ) (f := Sum.inl Fn.rvMap)
    (t := a) (v := s)
  have rb := Term.realize_functions_apply₁ (M := Pointed M ϖ) (f := Sum.inl Fn.rvMap)
    (t := b) (v := s)
  change iLe ((PtTerm.rv b).realize (M := Pointed M ϖ) s)
    ((PtTerm.rv a).realize (M := Pointed M ϖ) s) ↔ _
  exact (congrArg₂ iLe (rb.trans (congrArg iRv hb)) (ra.trans (congrArg iRv ha))).to_iff.trans
    (F.compare x y)

private theorem holds_valueEqT {a b : LRVpt.Term α} {x y : K}
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x)
    (hb : b.realize (M := Pointed M ϖ) s = F.pack y) : Holds ϖ (valueEqT a b) s ↔ v x = v y := by
  change (valueEqT a b).Realize (M := Pointed M ϖ) s ↔ _
  rw [valueEqT, Formula.realize_inf, ← Holds, ← Holds,
    holds_valueLeT F ϖ s ha hb, holds_valueLeT F ϖ s hb ha, le_antisymm_iff]

end PointedTerms

private def vfCoord {n : ℕ} (i : Fin n) : LRVpt.Term (Fin n ⊕ Fin 0) := Term.var (Sum.inl i)

private theorem point_ne_zero (hU : ModelsTheory ϖU ACVFpt) (hϖ : iVF ϖU) :
    (⟨ϖU, hϖ⟩ : VFType (M := U)) ≠ (0 : VFType (M := U)) := by
  have hp := ((modelsTheory_ACVFpt_iff ϖU).mp hU).2.2
  have he := Formula.realize_not.mp (Formula.realize_inf.mp (Formula.realize_inf.mp hp).1).2
  intro hz
  apply he
  apply Formula.realize_equal.mpr
  let s : Empty → Pointed U ϖU := default
  have hrv : (PtTerm.rv tPt : LRVpt.Term Empty).realize s = iRv ϖU :=
    Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvMap) (t := tPt) (v := s)
  have hzero : (PtTerm.rvZero : LRVpt.Term Empty).realize s = (iRVZero : U) := by
    change Structure.funMap (L := LRV) (M := U) Fn.rvZero _ = _
    exact congrArg (Structure.funMap (L := LRV) (M := U) Fn.rvZero)
      (Subsingleton.elim _ (Fin.elim0 : Fin 0 → U))
  change (PtTerm.rv tPt : LRVpt.Term Empty).realize s = PtTerm.rvZero.realize s
  rw [hrv, hzero]
  exact (congrArg (fun x : VFType (M := U) => iRv x.val) hz).trans
    (RVCalc.rv_zero_eq inferInstance)

private theorem vec_one {K : Type} (x : K) : (fun _ : Fin 1 => x) = ![x] := by
  funext i
  rw [Fin.eq_zero i]
  rfl

omit [U ⊨ Axioms.ACVF] in
private theorem specialize_one (hU : ModelsTheory ϖU ACVFpt)
    (a : {y : U // iVF y}) (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)) (hφ : φ.IsQF)
    (ha : ∀ y : U, iVF y → (Holds ϖU φ (Sum.elim ![y] Fin.elim0) ↔ y = a.val))
    (hu : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
      ∃! y : {y : K // iVF y}, Holds ϖ φ (Sum.elim ![y.val] Fin.elim0))
    {ψ : LRVpt.Formula (Fin 1 ⊕ Fin 0)} (hq : ψ.IsQF)
    (hs : Holds ϖU ψ (Sum.elim ![a.val] Fin.elim0)) :
    ∀ᶠ L in largeP, L.HoldsAt ψ ![localValue φ L] Fin.elim0 := by
  have hx : Holds ϖU ψ (Sum.elim (Subtype.val ∘ fun _ : Fin 1 => a) Fin.elim0) := by
    change Holds ϖU ψ (Sum.elim (fun _ : Fin 1 => a.val) Fin.elim0)
    rwa [vec_one]
  simpa only [vec_one] using specialize_formula hU (fun _ : Fin 1 => a) (fun _ => φ)
    (fun _ => hφ) (fun _ => ha) (fun _ => hu) ψ hq hx

include hU in
private theorem transfer_int_residue
    (a : pointedBaseVF hc ϖU) (θ : LRVpt.Formula (Fin 1 ⊕ Fin 0)) (c d : ℤ)
    (hθ : θ.IsQF)
    (hθa : ∀ y : U, iVF y → (Holds ϖU θ (Sum.elim ![y] Fin.elim0) ↔ y = a.val.val))
    (hθu : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
      ∃! y : {y : K // iVF y}, Holds ϖ θ (Sum.elim ![y.val] Fin.elim0))
    (hres : Section3.ambientValuation ((d : VFType (M := U)) * a.val - (c : VFType)) < 1) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      vL L.carrier ((d : L.carrier) * localValue θ L - (c : L.carrier)) < 1 := by
  let F := ambientField (K := U)
  let T : LRVpt.Term (Fin 1 ⊕ Fin 0) :=
    vfAddT (vfMulT (vfIntT d) (vfCoord 0)) (vfNegT (vfIntT c))
  let ψ := ∼(valueLeT vfOneT T)
  have hT {K Γ W : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure W]
      {v : Valuation K Γ} (F : FieldInterpretation (M := W) v)
      (p : W) (s : Fin 1 ⊕ Fin 0 → W) (x : K) (hx : s (Sum.inl 0) = F.pack x) :
      T.realize (M := Pointed W p) s = F.pack ((d : K) * x - (c : K)) := by
    rw [sub_eq_add_neg]
    exact realize_addT F p s _ _ _ _
      (realize_mulT F p s _ _ _ _ (realize_intT F p s d) hx)
      (realize_negT F p s _ _ (realize_intT F p s c))
  have ht : Holds ϖU ψ (Sum.elim ![a.val.val] Fin.elim0) := by
    apply Formula.realize_not.mpr
    rw [← Holds, holds_valueLeT F ϖU _ (realize_oneT F ϖU _) (hT F ϖU _ a.val rfl),
      map_one, not_le]
    exact hres
  apply (eventually_largeP_iff _).mp
  refine (specialize_one hU a.val θ hθ hθa hθu
    (BoundedFormula.IsAtomic.rel _ _ |>.isQF.not) ht).mono ?_
  intro L hL
  let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
  let s := L.assign ![localValue θ L] Fin.elim0
  have hn : ¬ Holds L.pt (valueLeT vfOneT T) s := Formula.realize_not.mp hL
  apply not_le.mp
  intro hge
  exact hn ((holds_valueLeT FL L.pt s (realize_oneT FL L.pt s)
    (hT FL L.pt s (localValue θ L) rfl)).mpr (by simpa only [map_one] using hge))

include hU in
/-- **Lemma 4.7 (2)**, residue-field form: if `a ∈ 𝒪(𝕊_ϖ)` has residue `r ∈ ℚ`, then for all
`L ∈ 𝔏` with `p_L` large (in particular `p_L > r.den`, so `r` has a well-defined image in
`𝓀[L]`), `a_L ∈ 𝒪[L]` and the residue of `a_L` in `𝓀[L]` is the image of `r`. -/
theorem base_spec_2_residue
    (a : pointedBaseVF hc ϖU) (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)) (r : ℚ)
    (hφ : φ.IsQF)
    (hφa : ∀ y : U, iVF y → (Holds ϖU φ (Sum.elim ![y] Fin.elim0) ↔ y = a.val.val))
    (hφu : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
      ∃! y : {y : K // iVF y}, Holds ϖ φ (Sum.elim ![y.val] Fin.elim0))
    (ha : a ∈ Section3.valuationRing (pointedBase hc ϖU) (pointedBase_isVFField hc ϖU))
    (hres : IsLocalRing.residue _ ⟨a, ha⟩ =
      (r : IsLocalRing.ResidueField
        (Section3.valuationRing (pointedBase hc ϖU) (pointedBase_isVFField hc ϖU)))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∃ hmem : localValue φ L ∈ 𝒪[L.carrier],
        (r.den : 𝓀[L.carrier]) ≠ 0 ∧
        IsLocalRing.residue 𝒪[L.carrier] ⟨localValue φ L, hmem⟩ = (r : 𝓀[L.carrier]) := by
  let h00 : U ⊨ Axioms.ACVF00 := ((modelsTheory_ACVFpt_iff ϖU).mp hU).1
  let R := Section3.valuationRing (pointedBase hc ϖU) (pointedBase_isVFField hc ϖU)
  let : CharZero (IsLocalRing.ResidueField R) := pointedBase_residueField_charZero hc h00 ϖU
  have hdenR : (r.den : IsLocalRing.ResidueField R) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hres0 : IsLocalRing.residue R ((r.den : R) * ⟨a, ha⟩ - (r.num : R)) = 0 := by
    rw [map_sub, map_mul, map_natCast, map_intCast, hres, Rat.cast_def,
      mul_div_cancel₀ _ hdenR, sub_self]
  have hmemR : (r.den : R) * ⟨a, ha⟩ - (r.num : R) ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.residue_eq_zero_iff _).mp hres0
  have hltU : Section3.ambientValuation
      (((r.den : ℤ) : VFType (M := U)) * a.val - (r.num : VFType (M := U))) < 1 := by
    have hv := (Valuation.mem_maximalIdeal_iff (pointedBaseVF hc ϖU)
      ((Section3.ambientValuation (M := U)).comap (pointedBaseVF hc ϖU).subtype)).mp hmemR
    have hcoe : (pointedBaseVF hc ϖU).subtype (R.subtype ((r.den : R) * ⟨a, ha⟩ - (r.num : R))) =
        (((r.den : ℤ) : VFType (M := U)) * a.val - (r.num : VFType (M := U))) := by
      rw [map_sub, map_sub, map_mul, map_mul, map_natCast, map_natCast, map_intCast, map_intCast,
        Int.cast_natCast]
      rfl
    exact hcoe ▸ hv
  obtain ⟨N₀, hN₀⟩ := transfer_int_residue hc hU a φ r.num (r.den : ℤ) hφ hφa hφu hltU
  refine ⟨max N₀ r.den, fun L hL => ?_⟩
  have hltL : vL L.carrier ((r.den : L.carrier) * localValue φ L - (r.num : L.carrier)) < 1 := by
    simpa only [Int.cast_natCast] using hN₀ L ((le_max_left _ _).trans_lt hL)
  have hden_lt : r.den < L.p := (le_max_right _ _).trans_lt hL
  have hnotdvd : ¬ L.p ∣ r.den := Nat.not_dvd_of_pos_of_lt r.pos hden_lt
  have hden_ne : (r.den : 𝓀[L.carrier]) ≠ 0 := by
    intro hzero
    exact hnotdvd ((CharP.cast_eq_zero_iff 𝓀[L.carrier] L.p r.den).mp hzero)
  have hden_val : vL L.carrier (r.den : L.carrier) = 1 := by
    have hle : vL L.carrier (r.den : L.carrier) ≤ 1 := by
      have hm : ((r.den : 𝒪[L.carrier]) : L.carrier) = (r.den : L.carrier) :=
        map_natCast (𝒪[L.carrier]).subtype r.den
      exact hm ▸ (r.den : 𝒪[L.carrier]).property
    apply le_antisymm hle
    by_contra hlt
    have hmemd : (r.den : 𝒪[L.carrier]) ∈ IsLocalRing.maximalIdeal 𝒪[L.carrier] := by
      apply Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr
      have hm : ((r.den : 𝒪[L.carrier]) : L.carrier) = (r.den : L.carrier) :=
        map_natCast (𝒪[L.carrier]).subtype r.den
      exact hm.symm ▸ not_le.mp hlt
    have hz := (IsLocalRing.residue_eq_zero_iff (r.den : 𝒪[L.carrier])).mpr hmemd
    rw [map_natCast] at hz
    exact hden_ne hz
  have hnum_le : vL L.carrier (r.num : L.carrier) ≤ 1 := by
    have hm : ((r.num : 𝒪[L.carrier]) : L.carrier) = (r.num : L.carrier) :=
      map_intCast (𝒪[L.carrier]).subtype r.num
    exact hm ▸ (r.num : 𝒪[L.carrier]).property
  have hmem : localValue φ L ∈ 𝒪[L.carrier] := by
    change vL L.carrier (localValue φ L) ≤ 1
    calc
      vL L.carrier (localValue φ L)
          = vL L.carrier (r.den : L.carrier) * vL L.carrier (localValue φ L) := by
            rw [hden_val, one_mul]
      _ = vL L.carrier ((r.den : L.carrier) * localValue φ L) := (map_mul _ _ _).symm
      _ = vL L.carrier (((r.den : L.carrier) * localValue φ L - (r.num : L.carrier)) +
            (r.num : L.carrier)) := by rw [sub_add_cancel]
      _ ≤ max (vL L.carrier ((r.den : L.carrier) * localValue φ L - (r.num : L.carrier)))
            (vL L.carrier (r.num : L.carrier)) := (vL L.carrier).map_add _ _
      _ ≤ 1 := max_le hltL.le hnum_le
  refine ⟨hmem, hden_ne, ?_⟩
  have hdiff : (r.den : 𝒪[L.carrier]) * ⟨localValue φ L, hmem⟩ - (r.num : 𝒪[L.carrier]) ∈
      IsLocalRing.maximalIdeal 𝒪[L.carrier] := by
    apply Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr
    have hcoe : (((r.den : 𝒪[L.carrier]) * ⟨localValue φ L, hmem⟩ - (r.num : 𝒪[L.carrier]) :
        𝒪[L.carrier]) : L.carrier) =
        (r.den : L.carrier) * localValue φ L - (r.num : L.carrier) := by
      push_cast
      rfl
    exact hcoe.symm ▸ hltL
  have hresL := (IsLocalRing.residue_eq_zero_iff _).mpr hdiff
  rw [map_sub, map_mul, map_natCast, map_intCast, sub_eq_zero] at hresL
  rw [Rat.cast_def, eq_div_iff hden_ne, mul_comm]
  exact hresL

/-- The point axiom of `ACVFpt` implies that the distinguished element `ϖ` lies in the `VF`
sort. -/
theorem iVF_of_modelsTheory_ACVFpt {U : Type} [LRV.Structure U] {ϖU : U}
    (hU : ModelsTheory ϖU ACVFpt) : iVF ϖU := by
  have hp := ((modelsTheory_ACVFpt_iff ϖU).mp hU).2.2
  have hvf := (Formula.realize_inf.mp (Formula.realize_inf.mp hp).1).1
  exact (Formula.realize_rel₁ (L := LRVpt) (M := Pointed U ϖU)
    (R := Sum.inl Rel.memVF) (t := tPt)
    (v := Section2.Pointed.mk ϖU ∘ (default : Empty → U))).mp hvf

include hU in
/-- **Lemma 4.7 (2).** The map `a ↦ (a_L)_L` is an injective ring homomorphism
`VF(𝕊_ϖ) → (∏_L L)/𝔉`. If `vv(a) = m vv(ϖ)` then `a_L ≠ 0` and `vv_L(a_L) = m vv_L(ϖ_L)` for
`p_L` large. If moreover `a ∈ 𝒪(𝕊_ϖ)` has residue `r ∈ ℚ`, then for `p_L` large (excluding
divisors of `r.den`), `a_L ∈ 𝒪_L` and the residue of `a_L` in `𝓀[L]` is the image of `r`. -/
theorem base_spec_2 :
    ∃ ι : (pointedBaseVF hc ϖU) →+* LocalGerm, Function.Injective ι ∧
      (∀ (a : pointedBaseVF hc ϖU) (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)),
        φ.IsQF → (∀ y : U, iVF y → (Holds ϖU φ (Sum.elim ![y] Fin.elim0) ↔ y = a.val.val)) →
        (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
          ∃! y : {y : K // iVF y}, Holds ϖ φ (Sum.elim ![y.val] Fin.elim0)) →
        ι a = LocalGerm.mk (localValue φ)) ∧
      (∀ (a : pointedBaseVF hc ϖU) (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)) (m : ℤ),
        φ.IsQF → (∀ y : U, iVF y → (Holds ϖU φ (Sum.elim ![y] Fin.elim0) ↔ y = a.val.val)) →
        (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
          ∃! y : {y : K // iVF y}, Holds ϖ φ (Sum.elim ![y.val] Fin.elim0)) →
        Section3.ambientValuation a.val =
          Section3.ambientValuation (⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩ : VFType (M := U)) ^ m →
        ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
          localValue φ L ≠ 0 ∧ ordZ L.carrier (localValue φ L) = m * ordZ L.carrier L.point) ∧
      (∀ (a : pointedBaseVF hc ϖU) (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)) (c d : ℤ),
        φ.IsQF → (∀ y : U, iVF y → (Holds ϖU φ (Sum.elim ![y] Fin.elim0) ↔ y = a.val.val)) →
        (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
          ∃! y : {y : K // iVF y}, Holds ϖ φ (Sum.elim ![y.val] Fin.elim0)) →
        d ≠ 0 → Section3.ambientValuation ((d : VFType (M := U)) * a.val - (c : VFType)) < 1 →
        ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
          vL L.carrier ((d : L.carrier) * localValue φ L - (c : L.carrier)) < 1) ∧
      (∀ (a : pointedBaseVF hc ϖU) (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)) (r : ℚ),
        φ.IsQF → (∀ y : U, iVF y → (Holds ϖU φ (Sum.elim ![y] Fin.elim0) ↔ y = a.val.val)) →
        (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
          ∃! y : {y : K // iVF y}, Holds ϖ φ (Sum.elim ![y.val] Fin.elim0)) →
        ∀ ha : a ∈ Section3.valuationRing (pointedBase hc ϖU) (pointedBase_isVFField hc ϖU),
          IsLocalRing.residue _ ⟨a, ha⟩ =
            (r : IsLocalRing.ResidueField
              (Section3.valuationRing (pointedBase hc ϖU) (pointedBase_isVFField hc ϖU))) →
          ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
            ∃ hmem : localValue φ L ∈ 𝒪[L.carrier],
              (r.den : 𝓀[L.carrier]) ≠ 0 ∧
              IsLocalRing.residue 𝒪[L.carrier] ⟨localValue φ L, hmem⟩ = (r : 𝓀[L.carrier])) := by
  classical
  let B := pointedBaseVF hc ϖU
  let u := Section3.ambientValuation (M := U)
  let F := ambientField (K := U)
  let hϖ : iVF ϖU := iVF_of_modelsTheory_ACVFpt hU
  let pt : VFType (M := U) := ⟨ϖU, hϖ⟩
  have hp0 : pt ≠ 0 := point_ne_zero hU hϖ
  have hchoice (a : B) := base_spec_1 hc hU a.val.val a.property a.val.property
  choose φ hφ hdef hu using hchoice
  let value (a : B) (L : PointedLocalField) := localValue (φ a) L
  let transfer {n : ℕ} (a : Fin n → B) (ψ : LRVpt.Formula (Fin n ⊕ Fin 0)) (hψ : ψ.IsQF)
      (h : Holds ϖU ψ (Sum.elim (fun i => (a i).val.val) Fin.elim0)) :=
    specialize_formula hU (fun i => (a i).val) (φ ∘ a)
      (fun i => hφ (a i)) (fun i => hdef (a i)) (fun i => hu (a i)) ψ hψ h
  have hconst (a : B) (T : LRVpt.Term (Fin 1 ⊕ Fin 0)) (z : ∀ L : PointedLocalField, L.carrier)
      (hT : T.realize (M := Pointed U ϖU) (Sum.elim ![a.val.val] Fin.elim0) = a.val.val)
      (hL : ∀ L : PointedLocalField,
        T.realize (M := Pointed L.K L.pt) (L.assign ![value a L] Fin.elim0) = Sum.inl (z L)) :
      LocalGerm.mk (value a) = LocalGerm.mk z := by
    let ψ := (vfCoord 0).equal T
    have ht : Holds ϖU ψ (Sum.elim ![a.val.val] Fin.elim0) := Formula.realize_equal.mpr hT.symm
    apply (LocalGerm.mk_eq_mk_iff _ _).mpr
    apply (eventually_largeP_iff _).mp
    exact (specialize_one hU a.val (φ a) (hφ a) (hdef a) (hu a)
      (BoundedFormula.IsAtomic.equal _ _ |>.isQF) ht).mono fun L hl =>
      Sum.inl.inj ((Formula.realize_equal.mp hl).trans (hL L))
  have hadd (a b : B) : LocalGerm.mk (value (a + b)) =
      LocalGerm.mk (fun L => value a L + value b L) := by
    let ψ := (vfCoord (2 : Fin 3)).equal (vfAddT (vfCoord 0) (vfCoord 1))
    have hr : Holds ϖU ψ (Sum.elim (fun i => (![a, b, a + b] i).val.val) Fin.elim0) := by
      apply Formula.realize_equal.mpr
      exact (realize_addT F ϖU _ _ _ a.val b.val rfl rfl).symm
    apply (LocalGerm.mk_eq_mk_iff _ _).mpr
    apply (eventually_largeP_iff _).mp
    refine (transfer ![a, b, a + b] ψ (BoundedFormula.IsAtomic.equal _ _ |>.isQF) hr).mono ?_
    intro L hL
    let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
    exact Sum.inl.inj ((Formula.realize_equal.mp hL).trans
      (realize_addT FL L.pt _ _ _ (value a L) (value b L) rfl rfl))
  have hmul (a b : B) : LocalGerm.mk (value (a * b)) =
      LocalGerm.mk (fun L => value a L * value b L) := by
    let ψ := (vfCoord (2 : Fin 3)).equal (vfMulT (vfCoord 0) (vfCoord 1))
    have hr : Holds ϖU ψ (Sum.elim (fun i => (![a, b, a * b] i).val.val) Fin.elim0) := by
      apply Formula.realize_equal.mpr
      exact (realize_mulT F ϖU _ _ _ a.val b.val rfl rfl).symm
    apply (LocalGerm.mk_eq_mk_iff _ _).mpr
    apply (eventually_largeP_iff _).mp
    refine (transfer ![a, b, a * b] ψ (BoundedFormula.IsAtomic.equal _ _ |>.isQF) hr).mono ?_
    intro L hL
    let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
    exact Sum.inl.inj ((Formula.realize_equal.mp hL).trans
      (realize_mulT FL L.pt _ _ _ (value a L) (value b L) rfl rfl))
  let ι : B →+* LocalGerm :=
    { toFun := fun a => LocalGerm.mk (value a)
      map_zero' := hconst 0 vfZeroT (fun _ => 0) (realize_zeroT F ϖU _)
        (fun L => realize_zeroT (ACVFQE.Models.ConcreteValued.fieldInterpretation _) L.pt _)
      map_one' := hconst 1 vfOneT (fun _ => 1) (realize_oneT F ϖU _)
        (fun L => realize_oneT (ACVFQE.Models.ConcreteValued.fieldInterpretation _) L.pt _)
      map_add' := hadd
      map_mul' := hmul }
  have hinj : Function.Injective ι := by
    intro a b hab
    by_contra hne
    let ψ := ∼((vfCoord (0 : Fin 2)).equal (vfCoord 1))
    have ht : Holds ϖU ψ (Sum.elim (fun i => (![a, b] i).val.val) Fin.elim0) :=
      Formula.realize_not.mpr (fun e => hne (Subtype.ext (Subtype.ext e)))
    obtain ⟨N, hN⟩ := (eventually_largeP_iff _).mp
      (transfer ![a, b] ψ (BoundedFormula.IsAtomic.equal _ _ |>.isQF.not) ht)
    obtain ⟨N', hN'⟩ := (LocalGerm.mk_eq_mk_iff _ _).mp hab
    obtain ⟨L, hL⟩ := exists_large_local (max N N')
    exact (Formula.realize_not.mp (hN L ((le_max_left _ _).trans_lt hL)))
      (Formula.realize_equal.mpr (congrArg Sum.inl (hN' L ((le_max_right _ _).trans_lt hL))))
  refine ⟨ι, hinj, ?_, ?_, ?_, ?_⟩
  · intro a θ hθ hθa hθu
    exact base_spec_1_indep hU _ _ θ (hφ a) hθ (hdef a) hθa (hu a) hθu
  · intro a θ m hθ hθa hθu hm
    have one {ψ : LRVpt.Formula (Fin 1 ⊕ Fin 0)} (hq : ψ.IsQF)
        (hs : Holds ϖU ψ (Sum.elim ![a.val.val] Fin.elim0)) :
        ∀ᶠ L in largeP, L.HoldsAt ψ ![localValue θ L] Fin.elim0 :=
      specialize_one hU a.val θ hθ hθa hθu hq hs
    apply (eventually_largeP_iff _).mp
    cases m with
    | ofNat n =>
      let T : LRVpt.Term (Fin 1 ⊕ Fin 0) := vfPowT tPt n
      let ψ := valueEqT (vfCoord 0) T
      have hs : Holds ϖU ψ (Sum.elim ![a.val.val] Fin.elim0) := by
        apply (holds_valueEqT F ϖU _ (a := vfCoord 0) (b := T) (x := a.val) rfl
          (realize_powT F ϖU _ tPt pt rfl n)).mpr
        rw [map_pow]
        simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hm
      refine (one ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
        (BoundedFormula.IsAtomic.rel _ _).isQF) hs).mono ?_
      intro L hL
      let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
      have he := (holds_valueEqT FL L.pt (L.assign ![localValue θ L] Fin.elim0)
        (a := vfCoord 0) (b := T) (x := localValue θ L) rfl
        (realize_powT FL L.pt _ tPt L.point rfl n)).mp hL
      have hpow := pow_ne_zero n L.isPoint.1
      have hne := (vL L.carrier).ne_zero_iff.mp (he.trans_ne ((vL L.carrier).ne_zero_iff.mpr hpow))
      exact ⟨hne, by rw [(vL_eq_iff hne hpow).mp he, ordZ_pow, Int.ofNat_eq_natCast]⟩
    | negSucc n =>
      let T : LRVpt.Term (Fin 1 ⊕ Fin 0) := vfMulT (vfCoord 0) (vfPowT tPt (n + 1))
      let ψ := valueEqT T vfOneT
      have hs : Holds ϖU ψ (Sum.elim ![a.val.val] Fin.elim0) := by
        apply (holds_valueEqT F ϖU _ (a := T) (b := vfOneT)
          (realize_mulT F ϖU _ _ _ a.val (pt ^ (n + 1)) rfl
            (realize_powT F ϖU _ tPt pt rfl (n + 1))) (realize_oneT F ϖU _)).mpr
        rw [map_mul, map_pow, map_one]
        change u a.val = u pt ^ (Int.negSucc n) at hm
        rw [hm, zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero _ (u.ne_zero_iff.mpr hp0))]
      refine (one ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
        (BoundedFormula.IsAtomic.rel _ _).isQF) hs).mono ?_
      intro L hL
      let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
      let s := L.assign ![localValue θ L] Fin.elim0
      have he := (holds_valueEqT FL L.pt s (a := T) (b := vfOneT)
        (realize_mulT FL L.pt s _ _ (localValue θ L) (L.point ^ (n + 1)) rfl
          (realize_powT FL L.pt s tPt L.point rfl (n + 1))) (realize_oneT FL L.pt s)).mp hL
      rw [map_one] at he
      have hn := (vL L.carrier).ne_zero_iff.mp (he.trans_ne one_ne_zero)
      have hne := left_ne_zero_of_mul hn
      have horder := (vL_eq_one_iff hn).mp he
      rw [ordZ_mul hne (pow_ne_zero _ L.isPoint.1), ordZ_pow] at horder
      refine ⟨hne, ?_⟩
      rw [Int.negSucc_eq, neg_mul]
      exact eq_neg_of_add_eq_zero_left horder
  · intro a θ c d hθ hθa hθu _ hres
    exact transfer_int_residue hc hU a θ c d hθ hθa hθu hres
  · intro a θ r hθ hθa hθu ha hres
    exact base_spec_2_residue hc hU a θ r hθ hθa hθu ha hres

set_option linter.unusedSectionVars false in
include hU in
/-- **Lemma 4.7 (3).** Let `B ⊆ VF^p × RV_∞^q` and a family over `B` of functions `g_b : X_b → Y_b`
between sets in `VF^n × RV_∞^m` and `VF^{n'} × RV_∞^{m'}` be given by quantifier-free formulas, so that
in `𝕌` the graph of `g_b` defines a function `X_b → Y_b` for every `b ∈ B` (each `x ∈ X_b` has exactly
one `y` with `G(b, x, y)`, and it lies in `Y_b`). Then there is `N` such that for all `L ∈ 𝔏` with
`p_L > N` and all `b ∈ B(L)` the formula for `g` defines a function from `X_b(L)` into `Y_b(L)`. -/
theorem base_spec_3 {p q n m n' m' : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF)
    (X : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m))) (hX : X.IsQF)
    (Y : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin n' ⊕ Fin m'))) (hY : Y.IsQF)
    (G : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ ((Fin n ⊕ Fin m) ⊕ (Fin n' ⊕ Fin m')))) (hG : G.IsQF)
    (hfun : ∀ b : Fin p ⊕ Fin q → U, IsSorted b → Holds ϖU B b →
      ∀ x : Fin n ⊕ Fin m → U, IsSorted x → Holds ϖU X (Sum.elim b x) →
        (∃! y : {y : Fin n' ⊕ Fin m' → U // IsSorted y},
          Holds ϖU G (Sum.elim b (Sum.elim x y.val))) ∧
        ∀ y : Fin n' ⊕ Fin m' → U, IsSorted y → Holds ϖU G (Sum.elim b (Sum.elim x y)) →
          Holds ϖU Y (Sum.elim b y)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
        ∀ (x : Fin n → L.carrier) (t : Fin m → L.RV), L.HoldsAt₂ X b c x t →
          (∃! yu : (Fin n' → L.carrier) × (Fin m' → L.RV),
            Holds L.pt G (Sum.elim (L.assign b c) (Sum.elim (L.assign x t) (L.assign yu.1 yu.2)))) ∧
          ∀ yu : (Fin n' → L.carrier) × (Fin m' → L.RV),
            Holds L.pt G (Sum.elim (L.assign b c) (Sum.elim (L.assign x t) (L.assign yu.1 yu.2))) →
              L.HoldsAt₂ Y b c yu.1 yu.2 := by
  let α := Fin p ⊕ Fin q
  let β := Fin n ⊕ Fin m
  let γ := Fin n' ⊕ Fin m'
  let fB : α → Empty ⊕ α := Sum.inr
  let fX : α ⊕ β → (Empty ⊕ α) ⊕ β := Sum.map fB id
  let fY : α ⊕ γ → ((Empty ⊕ α) ⊕ β) ⊕ γ := Sum.map (Sum.inl ∘ fB) id
  let fG : α ⊕ (β ⊕ γ) → ((Empty ⊕ α) ⊕ β) ⊕ γ :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ fB) (Sum.map Sum.inr id)
  let G' := G.relabel fG
  let Y' := Y.relabel fY
  let ψ := exUniqueT G' ⊓ allT (G'.imp Y')
  let ξ := (X.relabel fX).imp ψ
  let θ := (B.relabel fB).imp (allT ξ)
  let τ := allT θ
  have hG' : G'.IsQF := isQF_relabel hG fG
  have hψ : Downward ψ := (downward_exUniqueT hG').inf
    (Downward.imp_of_isQF hG' (downward_of_isQF (isQF_relabel hY fY))).allT
  have hξ : Downward ξ := Downward.imp_of_isQF (isQF_relabel hX fX) hψ
  have hθ : Downward θ := Downward.imp_of_isQF (isQF_relabel hB fB) hξ.allT
  have relabelB {K : Type} [LRV.Structure K] (ϖ : K) (e : Empty → K) (b : α → K) :
      Holds ϖ (B.relabel fB) (Sum.elim e b) ↔ Holds ϖ B b :=
    holds_relabel ϖ B fB _
  have relabelX {K : Type} [LRV.Structure K] (ϖ : K) (e : Empty → K)
      (b : α → K) (x : β → K) :
      Holds ϖ (X.relabel fX) (Sum.elim (Sum.elim e b) x) ↔
        Holds ϖ X (Sum.elim b x) := by
    rw [holds_relabel, show Sum.elim (Sum.elim e b) x ∘ fX = Sum.elim b x by
      funext i
      rcases i with i | i <;> rfl]
  have relabelG {K : Type} [LRV.Structure K] (ϖ : K) (e : Empty → K)
      (b : α → K) (x : β → K) (y : γ → K) :
      Holds ϖ G' (Sum.elim (Sum.elim (Sum.elim e b) x) y) ↔
        Holds ϖ G (Sum.elim b (Sum.elim x y)) := by
    change Holds ϖ (G.relabel fG) _ ↔ _
    rw [holds_relabel, show Sum.elim (Sum.elim (Sum.elim e b) x) y ∘ fG =
        Sum.elim b (Sum.elim x y) by
      funext i
      rcases i with i | (i | i) <;> rfl]
  have relabelY {K : Type} [LRV.Structure K] (ϖ : K) (e : Empty → K)
      (b : α → K) (x : β → K) (y : γ → K) :
      Holds ϖ Y' (Sum.elim (Sum.elim (Sum.elim e b) x) y) ↔
        Holds ϖ Y (Sum.elim b y) := by
    change Holds ϖ (Y.relabel fY) _ ↔ _
    rw [holds_relabel, show Sum.elim (Sum.elim (Sum.elim e b) x) y ∘ fY =
        Sum.elim b y by
      funext i
      rcases i with i | i <;> rfl]
  have hτU : Models ϖU τ := by
    change Holds ϖU (allT θ) default
    apply (holds_allT ϖU θ default).mpr
    intro b hbS
    apply Formula.realize_imp.mpr
    intro hb
    apply (holds_allT ϖU ξ _).mpr
    intro x hxS
    apply Formula.realize_imp.mpr
    intro hx
    obtain ⟨hu, hy⟩ := hfun b hbS ((relabelB ϖU default b).mp hb) x hxS
      ((relabelX ϖU default b x).mp hx)
    apply Formula.realize_inf.mpr
    constructor
    · apply (holds_exUniqueT ϖU G' _).mpr
      exact (existsUnique_congr fun y : {y : γ → U // IsSorted y} =>
        relabelG ϖU default b x y.val).mpr hu
    · apply (holds_allT ϖU (G'.imp Y') _).mpr
      intro y hyS
      apply Formula.realize_imp.mpr
      intro hg
      exact (relabelY ϖU default b x y).mpr (hy y hyS ((relabelG ϖU default b x y).mp hg))
  obtain ⟨N, hN⟩ := eventually_of_downward hθ.allT hU hτU
  refine ⟨N, fun L hL b c hb x t hx => ?_⟩
  let bL := L.assign b c
  let xL := L.assign x t
  let e : Empty → Pointed L.K L.pt := default
  let a := Sum.elim e bL
  let ax := Sum.elim a xL
  have hτL : Holds L.pt (allT θ) e := hN L hL
  have hb' := (PointedLocalField.holds_allT L θ e).mp hτL b c
  have hall : Holds L.pt (allT ξ) a := Formula.realize_imp.mp hb' ((relabelB L.pt e bL).mpr hb)
  have hx' := (PointedLocalField.holds_allT L ξ a).mp hall x t
  have hlocal : Holds L.pt ψ ax := Formula.realize_imp.mp hx' ((relabelX L.pt e bL xL).mpr hx)
  obtain ⟨hu, hy⟩ := Formula.realize_inf.mp hlocal
  constructor
  · exact (existsUnique_congr fun y : (Fin n' → L.carrier) × (Fin m' → L.RV) =>
      relabelG L.pt e bL xL (L.assign y.1 y.2)).mp
      ((PointedLocalField.holds_exUniqueT L G' ax).mp hu)
  · intro y hg
    let yL := L.assign y.1 y.2
    have hy' := (PointedLocalField.holds_allT L (G'.imp Y') ax).mp hy y.1 y.2
    exact (relabelY L.pt e bL xL yL).mp
      (Formula.realize_imp.mp hy' ((relabelG L.pt e bL xL yL).mpr hg))

set_option linter.unusedSectionVars false in
include hU in
/-- **Lemma 4.7 (3)**, graph form: when `G(b, x, y)` defines the graph of a function `X_b → Y_b`
in `𝕌` for every `b ∈ B` (each `x ∈ X_b` has a unique `y` with `G(b, x, y)`, and conversely
`G(b, x, y)` implies `x ∈ X_b` and `y ∈ Y_b`), then there is `N` such that for all `L ∈ 𝔏` with
`p_L > N` and all `b ∈ B(L)`, `G` defines the graph of a function `X_b(L) → Y_b(L)`. -/
theorem base_spec_3_graph {p q n m n' m' : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF)
    (X : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m))) (hX : X.IsQF)
    (Y : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin n' ⊕ Fin m'))) (hY : Y.IsQF)
    (G : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ ((Fin n ⊕ Fin m) ⊕ (Fin n' ⊕ Fin m')))) (hG : G.IsQF)
    (hfun : ∀ b : Fin p ⊕ Fin q → U, IsSorted b → Holds ϖU B b →
      (∀ x : Fin n ⊕ Fin m → U, IsSorted x → Holds ϖU X (Sum.elim b x) →
        ∃! y : {y : Fin n' ⊕ Fin m' → U // IsSorted y},
          Holds ϖU G (Sum.elim b (Sum.elim x y.val))) ∧
      ∀ (x : Fin n ⊕ Fin m → U) (y : Fin n' ⊕ Fin m' → U),
        IsSorted x → IsSorted y → Holds ϖU G (Sum.elim b (Sum.elim x y)) →
          Holds ϖU X (Sum.elim b x) ∧ Holds ϖU Y (Sum.elim b y)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
        (∀ (x : Fin n → L.carrier) (t : Fin m → L.RV), L.HoldsAt₂ X b c x t →
          ∃! yu : (Fin n' → L.carrier) × (Fin m' → L.RV),
            Holds L.pt G (Sum.elim (L.assign b c) (Sum.elim (L.assign x t) (L.assign yu.1 yu.2)))) ∧
        ∀ (x : Fin n → L.carrier) (t : Fin m → L.RV)
          (yu : (Fin n' → L.carrier) × (Fin m' → L.RV)),
          Holds L.pt G (Sum.elim (L.assign b c) (Sum.elim (L.assign x t) (L.assign yu.1 yu.2))) →
            L.HoldsAt₂ X b c x t ∧ L.HoldsAt₂ Y b c yu.1 yu.2 := by
  obtain ⟨N₁, hN₁⟩ := base_spec_3 hU B hB X hX Y hY G hG fun b hbS hb x hxS hx =>
    ⟨(hfun b hbS hb).1 x hxS hx, fun y hyS hg => ((hfun b hbS hb).2 x y hxS hyS hg).2⟩
  let α := Fin p ⊕ Fin q
  let β := Fin n ⊕ Fin m
  let γ := Fin n' ⊕ Fin m'
  let fB : α → Empty ⊕ α := Sum.inr
  let fX : α ⊕ β → ((Empty ⊕ α) ⊕ β) ⊕ γ :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ fB) (Sum.inl ∘ Sum.inr)
  let fY : α ⊕ γ → ((Empty ⊕ α) ⊕ β) ⊕ γ := Sum.map (Sum.inl ∘ fB) id
  let fG : α ⊕ (β ⊕ γ) → ((Empty ⊕ α) ⊕ β) ⊕ γ :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ fB) (Sum.map Sum.inr id)
  let X' := X.relabel fX
  let Y' := Y.relabel fY
  let G' := G.relabel fG
  let θ := (B.relabel fB).imp (allT (allT (G'.imp (X' ⊓ Y'))))
  let τ := allT θ
  have hθ : Downward θ :=
    Downward.imp_of_isQF (isQF_relabel hB fB)
      ((downward_of_isQF ((isQF_relabel hG fG).imp
        ((isQF_relabel hX fX).inf (isQF_relabel hY fY)))).allT.allT)
  have relabelB {K : Type} [LRV.Structure K] (ϖ : K) (e : Empty → K) (b : α → K) :
      Holds ϖ (B.relabel fB) (Sum.elim e b) ↔ Holds ϖ B b :=
    holds_relabel ϖ B fB _
  have relabelX {K : Type} [LRV.Structure K] (ϖ : K) (e : Empty → K)
      (b : α → K) (x : β → K) (y : γ → K) :
      Holds ϖ X' (Sum.elim (Sum.elim (Sum.elim e b) x) y) ↔
        Holds ϖ X (Sum.elim b x) := by
    change Holds ϖ (X.relabel fX) _ ↔ _
    rw [holds_relabel, show Sum.elim (Sum.elim (Sum.elim e b) x) y ∘ fX =
        Sum.elim b x by
      funext i
      rcases i with i | i <;> rfl]
  have relabelY {K : Type} [LRV.Structure K] (ϖ : K) (e : Empty → K)
      (b : α → K) (x : β → K) (y : γ → K) :
      Holds ϖ Y' (Sum.elim (Sum.elim (Sum.elim e b) x) y) ↔
        Holds ϖ Y (Sum.elim b y) := by
    change Holds ϖ (Y.relabel fY) _ ↔ _
    rw [holds_relabel, show Sum.elim (Sum.elim (Sum.elim e b) x) y ∘ fY =
        Sum.elim b y by
      funext i
      rcases i with i | i <;> rfl]
  have relabelG {K : Type} [LRV.Structure K] (ϖ : K) (e : Empty → K)
      (b : α → K) (x : β → K) (y : γ → K) :
      Holds ϖ G' (Sum.elim (Sum.elim (Sum.elim e b) x) y) ↔
        Holds ϖ G (Sum.elim b (Sum.elim x y)) := by
    change Holds ϖ (G.relabel fG) _ ↔ _
    rw [holds_relabel, show Sum.elim (Sum.elim (Sum.elim e b) x) y ∘ fG =
        Sum.elim b (Sum.elim x y) by
      funext i
      rcases i with i | (i | i) <;> rfl]
  have hτU : Models ϖU τ := by
    change Holds ϖU (allT θ) default
    apply (holds_allT ϖU θ default).mpr
    intro b hbS
    apply Formula.realize_imp.mpr
    intro hb
    apply (holds_allT ϖU _ _).mpr
    intro x hxS
    apply (holds_allT ϖU _ _).mpr
    intro y hyS
    apply Formula.realize_imp.mpr
    intro hg
    obtain ⟨hx, hy⟩ := (hfun b hbS ((relabelB ϖU default b).mp hb)).2 x y hxS hyS
      ((relabelG ϖU default b x y).mp hg)
    exact Formula.realize_inf.mpr
      ⟨(relabelX ϖU default b x y).mpr hx, (relabelY ϖU default b x y).mpr hy⟩
  obtain ⟨N₂, hN₂⟩ := eventually_of_downward hθ.allT hU hτU
  refine ⟨max N₁ N₂, fun L hL b c hb => ⟨fun x t hx =>
    (hN₁ L ((le_max_left _ _).trans_lt hL) b c hb x t hx).1, fun x t yu hg => ?_⟩⟩
  let bL := L.assign b c
  let xL := L.assign x t
  let yL := L.assign yu.1 yu.2
  let e : Empty → Pointed L.K L.pt := default
  have hτL : Holds L.pt (allT θ) e := hN₂ L ((le_max_right _ _).trans_lt hL)
  have hb' := (PointedLocalField.holds_allT L θ e).mp hτL b c
  have hall₁ := Formula.realize_imp.mp hb' ((relabelB L.pt e bL).mpr hb)
  have hall₂ := (PointedLocalField.holds_allT L _ _).mp hall₁ x t
  have himp := (PointedLocalField.holds_allT L _ _).mp hall₂ yu.1 yu.2
  obtain ⟨hxL, hyL⟩ := Formula.realize_inf.mp
    (Formula.realize_imp.mp himp ((relabelG L.pt e bL xL yL).mpr hg))
  exact ⟨(relabelX L.pt e bL xL yL).mp hxL, (relabelY L.pt e bL xL yL).mp hyL⟩

end BaseSpec

end SpecializingHK.PaperI.Section4
