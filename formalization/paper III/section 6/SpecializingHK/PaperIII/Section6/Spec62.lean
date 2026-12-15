import SpecializingHK.PaperIII.Section6.Spec61
import SpecializingHK.PaperIII.Section3.Residue

/-!
# Paper III, Remark 6.1 (1): Proposition 3.2 and parity non-injectivity over `𝕊_{E,ϖ}`

Extension of Proposition 3.2 (`\label{sp:values}`) and the parity non-injectivity sentence after
Proposition 3.5 to the number-field base `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` and the class `𝔏_E`
(`RootedLocalField D.P`) with the cutoff filter `𝔉_E` (`largePE D.P`).

As Remark 6.1 (1) notes, `Γ(𝕊_{E,ϖ}) = ℤ v(ϖ)` (paper I, Lemma 6.1 (3)), so radii in
`Γ(𝕊_{E,ϖ})` and `ℚ v(ϖ)` are read in `T ∈ 𝔏_E` through `v(ϖ) ↦ v_T(ϖ_T) = eT T`. In Lean `Γ` is
multiplicative: `v(ϖ)` is `vϖ = finiteValue ϖv hϖ0`, `m v(ϖ)` is `vϖ ^ m`, and `δ = (r/s) v(ϖ)`
is an element with `δ ^ s = vϖ ^ r`.

* **Proposition 3.2 (1) over `𝕊_{E,ϖ}`** (`proposition_3_2_1_values_E`, `proposition_3_2_1_q_E`):
  for `γ = m v(ϖ)`, the values of `spE` on `𝐨_γ √u⁻¹`, `𝐜_γ √u⁻¹`, `𝐚_γ √u⁻¹`, `[γ]_0`, and in
  particular on `𝐪 = 𝐜₀ √u⁻¹` (a unit of `KRC`, inverse to `qInvUnit hc S = 𝐨₀ √u⁻¹`) and
  `𝐜₀ 𝐨₀⁻¹`.
* **Proposition 3.2 (2) over `𝕊_{E,ϖ}`** (`gammaNamed_ratRadius_E`, `proposition_3_2_2_E`,
  `proposition_3_2_2_half_E`): every rational multiple `δ = (r/s) v(ϖ)` (`s ≥ 1`) is named over
  `𝕊_{E,ϖ}`, the classes `𝐨_δ √u⁻¹` and `𝐜_δ √u⁻¹` are units of `KRC_{𝕊_{E,ϖ}}`, the values of
  `spE` on `𝐨_δ √u⁻¹`, `𝐜_δ √u⁻¹`, and `𝐜_δ 𝐨_δ⁻¹`, and the case `δ = -v(ϖ)/2`.
* **Proposition 3.2 (3) over `𝕊_{E,ϖ}`** (`redObjectE`, `resClassE`, `spE_redObjectE`,
  `proposition_3_2_3_E`): by paper I, Lemma 6.1 (3), the residue field of `𝕊_{E,ϖ}` is `E = ℚ(ϑ)`.
  Every quantifier-free ring formula over `E` in `n` variables can be brought, after clearing
  integer denominators in each polynomial equation (since every element of `E` has the form
  `g(ϑ)/d` with `g ∈ ℤ[X]` and `d ∈ ℤ \ {0}`), to a quantifier-free ring formula with coefficients
  in `ℤ[ϑ]`, encoded as a `RingQF (1 + n)` formula `φ` of Section 3 whose coordinate `0` is read at
  `res ϑ`. In a rooted local field `T ∈ 𝔏_E`, the residue `res ϑ_T ∈ 𝕜_T` is defined once
  `ϑ_T ∈ 𝒪_T`, which holds for all `p_T > |D.P.leadingCoeff|` (paper I's
  `theta_mem_integers_of_leadingCoeff_lt`, hence on a member of `𝔉_E`:
  `theta_mem_integers_eventually`). The germ along `𝔉_E` is represented by the total function
  `resCardE φ T` (equal to `|Ȳ(𝕜_T)|` when `ϑ_T ∈ 𝒪_T` and `0` otherwise), yielding
  `spE([red⁻¹(Ȳ)] √u⁻ⁿ) = (q_T^{-n/2} |Ȳ(𝕜_T)|)_T` and `spE(⟦Ȳ⟧) = (|Ȳ(𝕜_T)|)_T`.
* **After Proposition 3.5, parity non-injectivity** (`spE_not_injective_odd`,
  `spE_not_injective_even`): `spE` restricted to the points of `𝔏_E` with `v_T(ϖ_T)` odd (resp.
  even) is not injective, witnessed by `𝐜_δ 𝐨_δ⁻¹ - 1` (resp. `𝐜_δ 𝐨_δ⁻¹ - 𝐪²`) for
  `δ = -v(ϖ)/2`. As in Section 3, unrestricted non-injectivity of `spE` remains open.
* **Bundled statement**: `proposition_3_2_E`.

No literature hypothesis is required: as in Section 3 and `Spec61`, the base `S` is taken as a
henselian `PaperBase` with `S.base = rootBase hc ϖ θ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory ValuativeRel
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2

namespace SpecializingHK.PaperIII.Section6

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperIII.Section3

/-! ### Local quantities and germs over `𝔏_E` -/

/-- `e_T = v_T(ϖ_T)` for `T ∈ 𝔏_E`. -/
def eT {P : Polynomial ℤ} (T : RootedLocalField P) : ℤ :=
  eL T.toPointedLocalField

/-- The germ of `T ↦ q_T ^ t(T)` in `ℝ^{𝔏_E}/𝔉_E` for a real exponent `t`. -/
def qGermE (P : Polynomial ℤ) (t : RootedLocalField P → ℝ) : Filter.Germ (largePE P) ℝ :=
  ↑(fun T : RootedLocalField P => ((T.toPointedLocalField.q : ℕ) : ℝ) ^ t T)

/-- Total point-count function `T ↦ |Ȳ(𝕜_T)|` for a quantifier-free residue formula
`φ : RingQF (1 + n)` with coefficients in `ℤ[ϑ]` (coordinate `0` read at `res ϑ_T`): equals
`Nat.card {y : Fin n → 𝕜_T // φ.Holds (Fin.append ![res ϑ_T] y)}` when `ϑ_T ∈ 𝒪_T`, and `0`
otherwise. For `p_T > |D.P.leadingCoeff|`, `ϑ_T ∈ 𝒪_T` holds automatically
(`theta_mem_integers_eventually`). -/
def resCardE {P : Polynomial ℤ} {n : ℕ} (φ : RingQF (1 + n)) (T : RootedLocalField P) : ℕ :=
  if h : T.theta ∈ 𝒪[T.toPointedLocalField.carrier] then
    Nat.card {y : Fin n → 𝓀[T.toPointedLocalField.carrier] //
      φ.Holds (Fin.append ![IsLocalRing.residue 𝒪[T.toPointedLocalField.carrier] ⟨T.theta, h⟩] y)}
  else 0

theorem resCardE_of_mem {P : Polynomial ℤ} {n : ℕ} (φ : RingQF (1 + n))
    (T : RootedLocalField P) (h : T.theta ∈ 𝒪[T.toPointedLocalField.carrier]) :
    resCardE φ T =
      Nat.card {y : Fin n → 𝓀[T.toPointedLocalField.carrier] //
        φ.Holds (Fin.append ![IsLocalRing.residue 𝒪[T.toPointedLocalField.carrier] ⟨T.theta, h⟩] y)} :=
  dite_eq_left h

/-- For `p_T > |D.P.leadingCoeff|`, the chosen root `ϑ_T` lies in `𝒪_T`, so `res ϑ_T ∈ 𝕜_T` is
defined along a member of `𝔉_E` (uniformly in the choice of root `ϑ_T`). -/
theorem theta_mem_integers_eventually (D : PrimitivePolynomial) :
    ∀ᶠ T in largePE D.P, T.theta ∈ 𝒪[T.toPointedLocalField.carrier] :=
  (eventually_largePE_iff _).mpr ⟨D.P.leadingCoeff.natAbs, fun T hT =>
    theta_mem_integers_of_leadingCoeff_lt D.lead_pos.ne' T hT⟩

theorem resCardE_eq_of_leadingCoeff_lt (D : PrimitivePolynomial) {n : ℕ} (φ : RingQF (1 + n))
    (T : RootedLocalField D.P) (hp : D.P.leadingCoeff.natAbs < T.toPointedLocalField.p) :
    ∃ h : T.theta ∈ 𝒪[T.toPointedLocalField.carrier],
      resCardE φ T =
        Nat.card {y : Fin n → 𝓀[T.toPointedLocalField.carrier] //
          φ.Holds (Fin.append ![IsLocalRing.residue 𝒪[T.toPointedLocalField.carrier] ⟨T.theta, h⟩] y)} :=
  let h := theta_mem_integers_of_leadingCoeff_lt D.lead_pos.ne' T hp
  ⟨h, resCardE_of_mem φ T h⟩

/-! ### Rational radii named over `𝕊_{E,ϖ}` -/

section NamedRadii

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  (ϖ θ : M) (hU : ModelsTheory ϖ ACVFpt)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)
  (ϖv : VF M) (hϖv : ϖv.val = ϖ) (hϖ0 : ϖv ≠ 0)

include hU hS hϖv in
/-- **Remark 6.1 (1), Proposition 3.2 (2) (radii named over `𝕊_{E,ϖ}`)**: every rational multiple
`δ = (r/s) v(ϖ)` (`δ ^ s = v(ϖ) ^ r`, `s ≥ 1`) is `Bounded.GammaNamed` over `𝕊_{E,ϖ}`, so
`𝔬(0, δ)` and `𝔠(0, δ)` with the form `0` are objects of `μVF^⋄[1]` over `𝕊_{E,ϖ}`. -/
theorem gammaNamed_ratRadius_E (r : ℤ) (s : ℕ) (hs : 1 ≤ s) (δ : Gamma M)
    (hδ : δ ^ (s : ℤ) = vϖ ϖv hϖ0 ^ r) :
    Bounded.GammaNamed (S.base : Set M) δ :=
  (gammaNamed_ratRadius_aux hc ϖ (pointedBaseOf hc ϖ hU S) (pointedBaseOf_base hc ϖ hU S)
    ϖv hϖv hϖ0 r s hs δ hδ).mono (pointedBaseOf_le_rootBase hc ϖ θ hU S hS)

include hU hS hϖv in
/-- Every integer multiple `m v(ϖ)` (`v(ϖ) ^ m`) is `Bounded.GammaNamed` over `𝕊_{E,ϖ}`. -/
theorem gammaNamed_zpow_E (m : ℤ) :
    Bounded.GammaNamed (S.base : Set M) (vϖ ϖv hϖ0 ^ m) :=
  gammaNamed_ratRadius_E hc ϖ θ hU S hS ϖv hϖv hϖ0 m 1 le_rfl (vϖ ϖv hϖ0 ^ m) (zpow_one _)

end NamedRadii

/-! ### Proposition 3.2 (1) and (2) over `𝕊_{E,ϖ}` -/

section DiscValues

private theorem toReal_q_zpow_E (L : PointedLocalField) (n : ℤ) :
    ((L.q : ℝ≥0∞) ^ n).toReal = ((L.q : ℕ) : ℝ) ^ (n : ℝ) := by
  cases n with
  | ofNat k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast,
        Int.cast_natCast, Real.rpow_natCast]
  | negSucc k =>
      rw [zpow_negSucc, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
        Int.cast_negSucc, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]

private theorem qInvSqrt_mul_q_zpow_E (L : PointedLocalField) (n : ℤ) :
    qInvSqrt L.carrier ^ 1 * ((L.q : ℝ≥0∞) ^ n).toReal =
      ((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + (n : ℝ)) := by
  have hqpos : (0 : ℝ) < (L.q : ℕ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  rw [pow_one, toReal_q_zpow_E, qInvSqrt]
  exact (Real.rpow_add hqpos _ _).symm

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial)
  (ϖ θ : M) (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

/-- **Remark 6.1 (1), Proposition 3.2 (1) (the two particular values)**:
```
  spE(𝐪) = (q_T^{1/2})_T,     spE(𝐜₀ 𝐨₀⁻¹) = (q_T)_T,
```
where `𝐪 = 𝐜₀ √u⁻¹` is a unit of `KRC_{𝕊_{E,ϖ}}`, inverse to `qInvUnit hc S = 𝐨₀ √u⁻¹`. -/
theorem proposition_3_2_1_q_E :
    spE hc D ϖ θ hU hθ S hS hhens (Bounded.qD hc (ModelValueGroup M) (S.base : Set M)) =
        qGermE D.P (fun _ => 1 / 2) ∧
      spE hc D ϖ θ hU hθ S hS hhens (Bounded.qD hc (ModelValueGroup M) (S.base : Set M) *
        ↑(qInvUnit hc S)⁻¹) = qGermE D.P (fun _ => 1) := by
  have hO_real0 : codeO.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc
        (Bounded.closedDiscObject hc (Bounded.gammaNamed_one hc (S.base : Set M)))) := by
    have h := codeO_realizes hc S ϖ
    exact ⟨rfl, h.dom, fun _ => ⟨Fin.elim0, fun j => j.elim0,
      (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩
  have hO_real := codeO.addDummyParam_realizesIn hc S.toGammaGroundContext.base ϖ θ hO_real0
  have hO_vol (L : PointedLocalField) : codeO.volL L Fin.elim0 Fin.elim0 = (L.q : ℝ≥0∞) := by
    have h := codeOM_volL L
    rw [volL_prod codeO codeM codeO_isQF codeM_isQF, codeM_volL, mul_one] at h
    exact h
  have hqD : spE hc D ϖ θ hU hθ S hS hhens (Bounded.qD hc (ModelValueGroup M) (S.base : Set M)) =
      qGermE D.P (fun _ => 1 / 2) := by
    refine (spE_cls hc D ϖ θ hU hθ S hS hhens
      (Bounded.closedDiscObject hc (Bounded.gammaNamed_one hc (S.base : Set M)))
      codeO.addDummyParam (codeO.addDummyParam_isQF codeO_isQF) hO_real).2.trans ?_
    apply congrArg (fun f : RootedLocalField D.P → ℝ => (f : Filter.Germ (largePE D.P) ℝ))
    funext T
    let L := T.toPointedLocalField
    have hqpos : (0 : ℝ) < (L.q : ℕ) := by
      exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
    rw [codeO.addDummyParam_volL L T.theta, pow_one, hO_vol L, ENNReal.toReal_natCast, qInvSqrt]
    change ((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((L.q : ℕ) : ℝ) = ((L.q : ℕ) : ℝ) ^ (1 / 2 : ℝ)
    calc ((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((L.q : ℕ) : ℝ)
        = ((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((L.q : ℕ) : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hqpos _ _).symm
      _ = ((L.q : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by norm_num
  refine ⟨hqD, ?_⟩
  rw [map_mul]
  change spE hc D ϖ θ hU hθ S hS hhens (Bounded.qD hc (ModelValueGroup M) (S.base : Set M)) *
      spE hc D ϖ θ hU hθ S hS hhens (Bounded.qD hc (ModelValueGroup M) (S.base : Set M)) = _
  rw [hqD]
  apply congrArg (fun f : RootedLocalField D.P → ℝ => (f : Filter.Germ (largePE D.P) ℝ))
  funext T
  let L := T.toPointedLocalField
  have hqpos : (0 : ℝ) < (L.q : ℕ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  change ((L.q : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((L.q : ℕ) : ℝ) ^ (1 / 2 : ℝ) =
      ((L.q : ℕ) : ℝ) ^ (1 : ℝ)
  rw [← Real.rpow_add hqpos]
  norm_num

section WithUniformizer

variable (ϖv : VF M) (hϖv : ϖv.val = ϖ) (hϖ0 : ϖv ≠ 0)

include hϖv in
private theorem spE_openDisc_rat (r : ℤ) (s : ℕ) (hs : 1 ≤ s) (δ : Gamma M)
    (hδ : δ ^ (s : ℤ) = vϖ ϖv hϖ0 ^ r) (hδN : Bounded.GammaNamed (S.base : Set M) δ) :
    spE hc D ϖ θ hU hθ S hS hhens
        (Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M)
          (Bounded.oD hc (ModelValueGroup M) hδN)) =
      qGermE D.P (fun T => -1 / 2 - (⌊(r * eT T : ℚ) / s⌋ : ℝ)) := by
  have hreal0 := codeOpenDisc_realizes hc ϖ S ϖv hϖv hϖ0 r s hs δ hδ hδN
  have hreal := (codeOpenDisc r s).addDummyParam_realizesIn hc S.toGammaGroundContext.base ϖ θ hreal0
  refine (spE_cls hc D ϖ θ hU hθ S hS hhens (Bounded.openDiscObject hc hδN)
    (codeOpenDisc r s).addDummyParam ((codeOpenDisc r s).addDummyParam_isQF (codeOpenDisc_isQF r s))
    hreal).2.trans ?_
  apply congrArg (fun f : RootedLocalField D.P → ℝ => (f : Filter.Germ (largePE D.P) ℝ))
  funext T
  rw [(codeOpenDisc r s).addDummyParam_volL T.toPointedLocalField T.theta,
    codeOpenDisc_volL T.toPointedLocalField r s hs, qInvSqrt_mul_q_zpow_E]
  congr 1
  dsimp only [eT, eL]
  push_cast
  ring

include hϖv in
private theorem spE_closedDisc_rat (r : ℤ) (s : ℕ) (hs : 1 ≤ s) (δ : Gamma M)
    (hδ : δ ^ (s : ℤ) = vϖ ϖv hϖ0 ^ r) (hδN : Bounded.GammaNamed (S.base : Set M) δ) :
    spE hc D ϖ θ hU hθ S hS hhens
        (Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M)
          (Bounded.cD hc (ModelValueGroup M) hδN)) =
      qGermE D.P (fun T => 1 / 2 - (⌈(r * eT T : ℚ) / s⌉ : ℝ)) := by
  have hreal0 := codeClosedDisc_realizes hc ϖ S ϖv hϖv hϖ0 r s hs δ hδ hδN
  have hreal := (codeClosedDisc r s).addDummyParam_realizesIn hc S.toGammaGroundContext.base ϖ θ hreal0
  refine (spE_cls hc D ϖ θ hU hθ S hS hhens (Bounded.closedDiscObject hc hδN)
    (codeClosedDisc r s).addDummyParam
    ((codeClosedDisc r s).addDummyParam_isQF (codeClosedDisc_isQF r s)) hreal).2.trans ?_
  apply congrArg (fun f : RootedLocalField D.P → ℝ => (f : Filter.Germ (largePE D.P) ℝ))
  funext T
  rw [(codeClosedDisc r s).addDummyParam_volL T.toPointedLocalField T.theta,
    codeClosedDisc_volL T.toPointedLocalField r s hs, qInvSqrt_mul_q_zpow_E]
  congr 1
  dsimp only [eT, eL]
  push_cast
  ring

/-- **Remark 6.1 (1), Proposition 3.2 (1)**: for `γ = m v(ϖ)` (`m ∈ ℤ`), with `e_T = v_T(ϖ_T)`
read via `v(ϖ) ↦ v_T(ϖ_T)` (`Γ(𝕊_{E,ϖ}) = ℤ v(ϖ)`, paper I, Lemma 6.1 (3)):
```
  spE(𝐨_γ √u⁻¹) = (q_T^{-1/2 - m e_T})_T,
  spE(𝐜_γ √u⁻¹) = (q_T^{1/2 - m e_T})_T,
  spE(𝐚_γ √u⁻¹) = ((q_T - 1) q_T^{-1/2 - m e_T})_T,
  spE([γ]_0)    = (q_T^{-m e_T})_T.
``` -/
theorem proposition_3_2_1_values_E (m : ℤ) :
    let hγ := gammaNamed_zpow_E hc ϖ θ hU S hS ϖv hϖv hϖ0 m
    let sp' := spE hc D ϖ θ hU hθ S hS hhens
    let toK := Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M)
    sp' (toK (Bounded.oD hc (ModelValueGroup M) hγ)) =
        qGermE D.P (fun T => -1 / 2 - (m * eT T : ℝ)) ∧
      sp' (toK (Bounded.cD hc (ModelValueGroup M) hγ)) =
        qGermE D.P (fun T => 1 / 2 - (m * eT T : ℝ)) ∧
      sp' (toK (Bounded.aD hc (ModelValueGroup M) hγ)) =
        ↑(fun T : RootedLocalField D.P => (((T.toPointedLocalField.q : ℕ) : ℝ) - 1) *
          ((T.toPointedLocalField.q : ℕ) : ℝ) ^ (-1 / 2 - (m * eT T : ℝ))) ∧
      sp' (toK (Bounded.jD hc hγ (ModelValueGroup M))) =
        qGermE D.P (fun T => -(m * eT T : ℝ)) := by
  intro hγ sp' toK
  have ho : sp' (toK (Bounded.oD hc (ModelValueGroup M) hγ)) =
      qGermE D.P (fun T => -1 / 2 - (m * eT T : ℝ)) := by
    refine (spE_openDisc_rat hc D ϖ θ hU hθ S hS hhens ϖv hϖv hϖ0 m 1 le_rfl
      (vϖ ϖv hϖ0 ^ m) (zpow_one _) hγ).trans ?_
    apply congrArg (fun f : RootedLocalField D.P → ℝ => (f : Filter.Germ (largePE D.P) ℝ))
    funext T
    congr 1
    have hfl : ⌊(m * eT T : ℚ) / (1 : ℕ)⌋ = m * eT T := by
      rw [Nat.cast_one, div_one, ← Int.cast_mul, Int.floor_intCast]
    dsimp only
    rw [hfl]
    push_cast
    ring
  have hcD : sp' (toK (Bounded.cD hc (ModelValueGroup M) hγ)) =
      qGermE D.P (fun T => 1 / 2 - (m * eT T : ℝ)) := by
    refine (spE_closedDisc_rat hc D ϖ θ hU hθ S hS hhens ϖv hϖv hϖ0 m 1 le_rfl
      (vϖ ϖv hϖ0 ^ m) (zpow_one _) hγ).trans ?_
    apply congrArg (fun f : RootedLocalField D.P → ℝ => (f : Filter.Germ (largePE D.P) ℝ))
    funext T
    congr 1
    have hcl : ⌈(m * eT T : ℚ) / (1 : ℕ)⌉ = m * eT T := by
      rw [Nat.cast_one, div_one, ← Int.cast_mul, Int.ceil_intCast]
    dsimp only
    rw [hcl]
    push_cast
    ring
  have ha : sp' (toK (Bounded.aD hc (ModelValueGroup M) hγ)) =
      ↑(fun T : RootedLocalField D.P => (((T.toPointedLocalField.q : ℕ) : ℝ) - 1) *
        ((T.toPointedLocalField.q : ℕ) : ℝ) ^ (-1 / 2 - (m * eT T : ℝ))) := by
    have hsub : Bounded.aD hc (ModelValueGroup M) hγ =
        Bounded.cD hc (ModelValueGroup M) hγ - Bounded.oD hc (ModelValueGroup M) hγ :=
      eq_sub_of_add_eq' (Bounded.cD_eq hc (ModelValueGroup M) hγ).symm
    rw [hsub, map_sub, map_sub, hcD, ho]
    apply congrArg (fun f : RootedLocalField D.P → ℝ => (f : Filter.Germ (largePE D.P) ℝ))
    funext T
    let L := T.toPointedLocalField
    have hqpos : (0 : ℝ) < (L.q : ℕ) := by
      exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
    have hmul : ((L.q : ℕ) : ℝ) * ((L.q : ℕ) : ℝ) ^ (-1 / 2 - (m * eT T : ℝ)) =
        ((L.q : ℕ) : ℝ) ^ (1 / 2 - (m * eT T : ℝ)) := by
      calc ((L.q : ℕ) : ℝ) * ((L.q : ℕ) : ℝ) ^ (-1 / 2 - (m * eT T : ℝ))
          = ((L.q : ℕ) : ℝ) ^ (1 : ℝ) * ((L.q : ℕ) : ℝ) ^ (-1 / 2 - (m * eT T : ℝ)) := by
              rw [Real.rpow_one]
        _ = ((L.q : ℕ) : ℝ) ^ (1 + (-1 / 2 - (m * eT T : ℝ))) := (Real.rpow_add hqpos _ _).symm
        _ = ((L.q : ℕ) : ℝ) ^ (1 / 2 - (m * eT T : ℝ)) := by congr 1; ring
    rw [sub_mul, one_mul, hmul]
  have hj : sp' (toK (Bounded.jD hc hγ (ModelValueGroup M))) =
      qGermE D.P (fun T => -(m * eT T : ℝ)) := by
    have hreal0 := codePtZPow_realizes hc ϖ S ϖv hϖv hϖ0 m hγ
    have hreal := (codePtZPow m).addDummyParam_realizesIn hc S.toGammaGroundContext.base ϖ θ hreal0
    refine (spE_cls hc D ϖ θ hU hθ S hS hhens (Bounded.ptObj hc hγ)
      (codePtZPow m).addDummyParam ((codePtZPow m).addDummyParam_isQF (codePtZPow_isQF m))
      hreal).2.trans ?_
    apply congrArg (fun f : RootedLocalField D.P → ℝ => (f : Filter.Germ (largePE D.P) ℝ))
    funext T
    rw [(codePtZPow m).addDummyParam_volL T.toPointedLocalField T.theta,
      pow_zero, one_mul, codePtZPow_volL T.toPointedLocalField m, toReal_q_zpow_E]
    congr 1
    dsimp only [eT, eL]
    push_cast
    ring
  exact ⟨ho, hcD, ha, hj⟩

/-- **Remark 6.1 (1), Proposition 3.2 (2)**: for `δ = (r/s) v(ϖ)` (`δ ^ s = v(ϖ) ^ r`, `s ≥ 1`):
```
  spE(𝐨_δ √u⁻¹) = (q_T^{-1/2 - ⌊r e_T / s⌋})_T,
  spE(𝐜_δ √u⁻¹) = (q_T^{1/2 - ⌈r e_T / s⌉})_T,
```
both `𝐨_δ √u⁻¹` and `𝐜_δ √u⁻¹` are units of `KRC_{𝕊_{E,ϖ}}`, and
```
  spE(𝐜_δ 𝐨_δ⁻¹) = (if s ∣ r e_T then q_T else 1)_T.
``` -/
theorem proposition_3_2_2_E (r : ℤ) (s : ℕ) (hs : 1 ≤ s) (δ : Gamma M)
    (hδ : δ ^ (s : ℤ) = vϖ ϖv hϖ0 ^ r) :
    let hδN := gammaNamed_ratRadius_E hc ϖ θ hU S hS ϖv hϖv hϖ0 r s hs δ hδ
    let sp' := spE hc D ϖ θ hU hθ S hS hhens
    let toK := Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M)
    sp' (toK (Bounded.oD hc (ModelValueGroup M) hδN)) =
        qGermE D.P (fun T => -1 / 2 - (⌊(r * eT T : ℚ) / s⌋ : ℝ)) ∧
      sp' (toK (Bounded.cD hc (ModelValueGroup M) hδN)) =
        qGermE D.P (fun T => 1 / 2 - (⌈(r * eT T : ℚ) / s⌉ : ℝ)) ∧
      ∃ (ho : IsUnit (toK (Bounded.oD hc (ModelValueGroup M) hδN)))
        (_ : IsUnit (toK (Bounded.cD hc (ModelValueGroup M) hδN))),
        sp' (toK (Bounded.cD hc (ModelValueGroup M) hδN) * ↑ho.unit⁻¹) =
          ↑(fun T : RootedLocalField D.P =>
            if (s : ℤ) ∣ r * eT T then ((T.toPointedLocalField.q : ℕ) : ℝ) else 1) := by
  intro hδN sp' toK
  have ho_sp : sp' (toK (Bounded.oD hc (ModelValueGroup M) hδN)) =
      qGermE D.P (fun T => -1 / 2 - (⌊(r * eT T : ℚ) / s⌋ : ℝ)) :=
    spE_openDisc_rat hc D ϖ θ hU hθ S hS hhens ϖv hϖv hϖ0 r s hs δ hδ hδN
  have hc_sp : sp' (toK (Bounded.cD hc (ModelValueGroup M) hδN)) =
      qGermE D.P (fun T => 1 / 2 - (⌈(r * eT T : ℚ) / s⌉ : ℝ)) :=
    spE_closedDisc_rat hc D ϖ θ hU hθ S hS hhens ϖv hϖv hϖ0 r s hs δ hδ hδN
  have hδInvEq : (δ⁻¹) ^ (s : ℤ) = vϖ ϖv hϖ0 ^ (-r) := by
    rw [inv_zpow, hδ, zpow_neg]
  have hδInvN : Bounded.GammaNamed (S.base : Set M) δ⁻¹ :=
    gammaNamed_ratRadius_E hc ϖ θ hU S hS ϖv hϖv hϖ0 (-r) s hs δ⁻¹ hδInvEq
  have h1 : toK (Bounded.oD hc (ModelValueGroup M) hδN) *
      toK (Bounded.cD hc (ModelValueGroup M) hδInvN) = 1 :=
    FourierSection3.Bdd.oD_mul_cD_named (fourierSetting hc S) hδN hδInvN
  have ho : IsUnit (toK (Bounded.oD hc (ModelValueGroup M) hδN)) :=
    ⟨⟨toK (Bounded.oD hc (ModelValueGroup M) hδN), toK (Bounded.cD hc (ModelValueGroup M) hδInvN),
      h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  have hδInvInvN : Bounded.GammaNamed (S.base : Set M) (δ⁻¹)⁻¹ := by
    rwa [inv_inv]
  have h2 : toK (Bounded.oD hc (ModelValueGroup M) hδInvN) *
      toK (Bounded.cD hc (ModelValueGroup M) hδN) = 1 := by
    have h2' := FourierSection3.Bdd.oD_mul_cD_named (fourierSetting hc S) hδInvN hδInvInvN
    rwa [FourierSection3.Bdd.cD_congr (fourierSetting hc S) (inv_inv δ) hδInvInvN hδN] at h2'
  have hcU : IsUnit (toK (Bounded.cD hc (ModelValueGroup M) hδN)) :=
    ⟨⟨toK (Bounded.cD hc (ModelValueGroup M) hδN), toK (Bounded.oD hc (ModelValueGroup M) hδInvN),
      by rw [mul_comm]; exact h2, h2⟩, rfl⟩
  refine ⟨ho_sp, hc_sp, ho, hcU, ?_⟩
  let f : RootedLocalField D.P → ℝ :=
    fun T => ((T.toPointedLocalField.q : ℕ) : ℝ) ^ (-1 / 2 - (⌊(r * eT T : ℚ) / s⌋ : ℝ))
  let g : RootedLocalField D.P → ℝ :=
    fun T => ((T.toPointedLocalField.q : ℕ) : ℝ) ^ (1 / 2 - (⌈(r * eT T : ℚ) / s⌉ : ℝ))
  have ho_sp' : sp' (toK (Bounded.oD hc (ModelValueGroup M) hδN)) =
      (f : Filter.Germ (largePE D.P) ℝ) := ho_sp
  have hf_inv : (f : Filter.Germ (largePE D.P) ℝ) *
      ((fun T => (f T)⁻¹) : Filter.Germ (largePE D.P) ℝ) = 1 := by
    have hfun : (fun T : RootedLocalField D.P => f T * (f T)⁻¹) = fun _ => (1 : ℝ) := by
      funext T
      have hqpos : (0 : ℝ) < (T.toPointedLocalField.q : ℕ) := by
        exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q T.toPointedLocalField.carrier))
      exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hqpos _).ne'
    exact congrArg (fun h : RootedLocalField D.P → ℝ => (h : Filter.Germ (largePE D.P) ℝ)) hfun
  have hsp_inv : sp' (toK (Bounded.oD hc (ModelValueGroup M) hδN)) * sp' (↑ho.unit⁻¹) = 1 := by
    rw [← map_mul]
    have hmul : toK (Bounded.oD hc (ModelValueGroup M) hδN) * ↑ho.unit⁻¹ = 1 :=
      (congrArg (fun x => x * (↑ho.unit⁻¹ : KRC hc (S.base : Set M))) ho.unit_spec.symm).trans
        ho.unit.val_inv
    rw [hmul, map_one]
  have hinv_eq : sp' (↑ho.unit⁻¹) = ((fun T => (f T)⁻¹) : Filter.Germ (largePE D.P) ℝ) := by
    calc sp' (↑ho.unit⁻¹)
        = sp' (↑ho.unit⁻¹) * ((f : Filter.Germ (largePE D.P) ℝ) *
            ((fun T => (f T)⁻¹) : Filter.Germ (largePE D.P) ℝ)) := by rw [hf_inv, mul_one]
      _ = ((f : Filter.Germ (largePE D.P) ℝ) * sp' (↑ho.unit⁻¹)) *
            ((fun T => (f T)⁻¹) : Filter.Germ (largePE D.P) ℝ) := by ring
      _ = ((fun T => (f T)⁻¹) : Filter.Germ (largePE D.P) ℝ) := by
            rw [← ho_sp', hsp_inv, one_mul]
  rw [map_mul, hc_sp, hinv_eq]
  apply congrArg (fun h : RootedLocalField D.P → ℝ => (h : Filter.Germ (largePE D.P) ℝ))
  funext T
  let L := T.toPointedLocalField
  change g T * (f T)⁻¹ = if (s : ℤ) ∣ r * eT T then ((L.q : ℕ) : ℝ) else 1
  have hqpos : (0 : ℝ) < (L.q : ℕ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hs).ne'
  let a : ℚ := (r * eT T : ℚ) / s
  have hdiv : g T * (f T)⁻¹ = ((L.q : ℕ) : ℝ) ^ (1 + (⌊a⌋ : ℝ) - (⌈a⌉ : ℝ)) := by
    dsimp only [g, f, a, L]
    rw [← div_eq_mul_inv, ← Real.rpow_sub hqpos]
    congr 1
    ring
  rw [hdiv]
  split_ifs with hdvd
  · obtain ⟨k, hk⟩ := hdvd
    have ha : a = (k : ℚ) := by
      dsimp only [a]
      rw [div_eq_iff hs0]
      exact_mod_cast (show r * eT T = k * (s : ℤ) by rw [hk, mul_comm])
    rw [ha, Int.floor_intCast, Int.ceil_intCast]
    have hexp : (1 : ℝ) + (k : ℝ) - (k : ℝ) = 1 := by ring
    rw [hexp, Real.rpow_one]
  · have hce : ⌈a⌉ = ⌊a⌋ + 1 := by
      apply le_antisymm
      · exact Int.ceil_le.mpr (by
          rw [Int.cast_add, Int.cast_one]
          exact (Int.lt_floor_add_one a).le)
      · have hne : a ≠ (⌊a⌋ : ℚ) := by
          intro heq
          apply hdvd
          refine ⟨⌊a⌋, ?_⟩
          have hmul : (r * eT T : ℚ) = (⌊a⌋ : ℚ) * (s : ℚ) := (div_eq_iff hs0).mp heq
          have hmul' : r * eT T = ⌊a⌋ * (s : ℤ) := by exact_mod_cast hmul
          rw [hmul', mul_comm]
        have hlt : (⌊a⌋ : ℚ) < (⌈a⌉ : ℚ) :=
          lt_of_lt_of_le (lt_of_le_of_ne (Int.floor_le a) hne.symm) (Int.le_ceil a)
        have hltZ : ⌊a⌋ < ⌈a⌉ := Int.cast_lt.mp hlt
        omega
    rw [hce]
    push_cast
    have hexp : (1 : ℝ) + (⌊a⌋ : ℝ) - ((⌊a⌋ : ℝ) + 1) = 0 := by ring
    rw [hexp, Real.rpow_zero]

/-- **Remark 6.1 (1), Proposition 3.2 (2), `δ = -v(ϖ)/2`**:
```
  spE(𝐜_δ 𝐨_δ⁻¹) = (if Even (e_T) then q_T else 1)_T,
```
i.e., `1` if `e_T = v_T(ϖ_T)` is odd and `q_T` if `e_T` is even. -/
theorem proposition_3_2_2_half_E (δ : Gamma M) (hδ : δ ^ (2 : ℤ) = vϖ ϖv hϖ0 ^ (-1 : ℤ)) :
    let hδN := gammaNamed_ratRadius_E hc ϖ θ hU S hS ϖv hϖv hϖ0 (-1) 2 (by norm_num) δ
      (by exact_mod_cast hδ)
    let toK := Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M)
    ∃ ho : IsUnit (toK (Bounded.oD hc (ModelValueGroup M) hδN)),
      spE hc D ϖ θ hU hθ S hS hhens (toK (Bounded.cD hc (ModelValueGroup M) hδN) * ↑ho.unit⁻¹) =
        ↑(fun T : RootedLocalField D.P =>
          if Even (eT T) then ((T.toPointedLocalField.q : ℕ) : ℝ) else 1) := by
  obtain ⟨_, _, ho, _, h⟩ :=
    proposition_3_2_2_E hc D ϖ θ hU hθ S hS hhens ϖv hϖv hϖ0 (-1) 2 (by norm_num) δ
      (by exact_mod_cast hδ)
  refine ⟨ho, h.trans ?_⟩
  apply congrArg (fun f : RootedLocalField D.P → ℝ => (f : Filter.Germ (largePE D.P) ℝ))
  funext T
  have hEven : ((2 : ℕ) : ℤ) ∣ (-1 : ℤ) * eT T ↔ Even (eT T) := by
    change (2 : ℤ) ∣ (-1 : ℤ) * eT T ↔ Even (eT T)
    rw [neg_one_mul, dvd_neg, even_iff_two_dvd]
  simp only [hEven]

end WithUniformizer

end DiscValues

/-! ### Proposition 3.2 (3) over `𝕊_{E,ϖ}`: residue sets over `E` -/

section LRVResidueE

private def lrvVFZeroE {α : Type} : LRV.Term α := Term.func Fn.vfZero Fin.elim0
private def lrvVFOneE {α : Type} : LRV.Term α := Term.func Fn.vfOne Fin.elim0
private def lrvVFAddE {α : Type} (a b : LRV.Term α) : LRV.Term α := Term.func Fn.vfAdd ![a, b]
private def lrvVFNegE {α : Type} (a : LRV.Term α) : LRV.Term α := Term.func Fn.vfNeg ![a]
private def lrvVFMulE {α : Type} (a b : LRV.Term α) : LRV.Term α := Term.func Fn.vfMul ![a, b]
private def lrvRvE {α : Type} (a : LRV.Term α) : LRV.Term α := Term.func Fn.rvMap ![a]
private def lrvRVOneE {α : Type} : LRV.Term α := Term.func Fn.rvOne Fin.elim0

private def lrvLeE {α : Type} (a b : LRV.Term α) : LRV.Formula α :=
  Relations.formula₂ Rel.rvLe a b

private def lrvMemVFE {α : Type} (a : LRV.Term α) : LRV.Formula α :=
  Relations.formula₁ Rel.memVF a

private def lrvNatE {α : Type} : ℕ → LRV.Term α
  | 0 => lrvVFZeroE
  | n + 1 => lrvVFAddE (lrvNatE n) lrvVFOneE

private def lrvIntE {α : Type} : ℤ → LRV.Term α
  | Int.ofNat n => lrvNatE n
  | Int.negSucc n => lrvVFNegE (lrvNatE (n + 1))

private def lrvPowE {α : Type} (t : LRV.Term α) : ℕ → LRV.Term α
  | 0 => lrvVFOneE
  | n + 1 => lrvVFMulE (lrvPowE t n) t

private def lrvProdListE {α : Type} : List (LRV.Term α) → LRV.Term α
  | [] => lrvVFOneE
  | t :: ts => lrvVFMulE t (lrvProdListE ts)

private def lrvSumListE {α : Type} : List (LRV.Term α) → LRV.Term α
  | [] => lrvVFZeroE
  | t :: ts => lrvVFAddE t (lrvSumListE ts)

private def lrvMonomE {α : Type} {n : ℕ} (v : Fin n → LRV.Term α) (d : Fin n →₀ ℕ) : LRV.Term α :=
  lrvProdListE ((List.finRange n).map fun i => lrvPowE (v i) (d i))

private def lrvPolyE {α : Type} {n : ℕ} (v : Fin n → LRV.Term α) (P : MvPolynomial (Fin n) ℤ) :
    LRV.Term α :=
  lrvSumListE (P.support.toList.map fun d => lrvVFMulE (lrvIntE (P.coeff d)) (lrvMonomE v d))

private def lrvFinAndE {α : Type} : ∀ {n : ℕ}, (Fin n → LRV.Formula α) → LRV.Formula α
  | 0, _ => ⊤
  | _ + 1, f => f 0 ⊓ lrvFinAndE (fun i => f i.succ)

private def lrvAllVFE (n : ℕ) : LRV.Formula (Fin n) :=
  lrvFinAndE fun i => lrvMemVFE (Term.var i)

private def lrvAllIntegersE (n : ℕ) : LRV.Formula (Fin n) :=
  lrvFinAndE fun i => lrvLeE lrvRVOneE (lrvRvE (Term.var i))

private def lrvHoldsResE {n : ℕ} : RingQF n → LRV.Formula (Fin n)
  | .eq P => ∼(lrvLeE (lrvRvE (lrvPolyE Term.var P)) lrvRVOneE)
  | .not φ => ∼(lrvHoldsResE φ)
  | .and φ ψ => lrvHoldsResE φ ⊓ lrvHoldsResE ψ
  | .or φ ψ => lrvHoldsResE φ ⊔ lrvHoldsResE ψ

private def lrvRedInnerE {n : ℕ} (φ : RingQF n) : LRV.Formula (Fin n) :=
  lrvAllIntegersE n ⊓ lrvHoldsResE φ

private def lrvRedFormulaE {n : ℕ} (φ : RingQF n) : LRV.Formula (Fin n) :=
  lrvAllVFE n ⊓ lrvRedInnerE φ

private theorem isQF_lrvFinAndE {α : Type} :
    ∀ {n : ℕ} {f : Fin n → LRV.Formula α}, (∀ i, (f i).IsQF) → (lrvFinAndE f).IsQF
  | 0, _, _ => BoundedFormula.IsQF.top
  | _ + 1, _, hf => (hf 0).inf (isQF_lrvFinAndE fun i => hf i.succ)

private theorem isQF_lrvHoldsResE {n : ℕ} (φ : RingQF n) : (lrvHoldsResE φ).IsQF := by
  induction φ with
  | eq P => exact (BoundedFormula.IsAtomic.rel _ _).isQF.not
  | not _ ih => exact ih.not
  | and _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | or _ _ ih₁ ih₂ => exact ih₁.sup ih₂

private theorem isQF_lrvRedInnerE {n : ℕ} (φ : RingQF n) : (lrvRedInnerE φ).IsQF :=
  (isQF_lrvFinAndE fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF).inf (isQF_lrvHoldsResE φ)

private theorem isQF_onBoundedFormulaE {L₁ L₂ : Language} (f : L₁ →ᴸ L₂) {α : Type*} {k : ℕ}
    {φ : L₁.BoundedFormula α k} (h : φ.IsQF) : (f.onBoundedFormula φ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h =>
      cases h with
      | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
      | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

section GenericSemanticsE

variable {K α : Type} [LRV.Structure K] (z : α → K)

private theorem realize_lrvVFZeroE :
    (lrvVFZeroE : LRV.Term α).realize z = Transfer.iVFZero (M := K) := by
  change Structure.funMap (L := LRV) Fn.vfZero _ = Structure.funMap (L := LRV) Fn.vfZero _
  congr; funext i; exact i.elim0

private theorem realize_lrvVFOneE :
    (lrvVFOneE : LRV.Term α).realize z = Transfer.iVFOne (M := K) := by
  change Structure.funMap (L := LRV) Fn.vfOne _ = Structure.funMap (L := LRV) Fn.vfOne _
  congr; funext i; exact i.elim0

private theorem realize_lrvVFAddE (a b : LRV.Term α) :
    (lrvVFAddE a b).realize z = iVFAdd (a.realize z) (b.realize z) :=
  Term.realize_functions_apply₂ (L := LRV) (f := Fn.vfAdd) (t₁ := a) (t₂ := b) (v := z)

private theorem realize_lrvVFNegE (a : LRV.Term α) :
    (lrvVFNegE a).realize z = iVFNeg (a.realize z) :=
  Term.realize_functions_apply₁ (L := LRV) (f := Fn.vfNeg) (t := a) (v := z)

private theorem realize_lrvVFMulE (a b : LRV.Term α) :
    (lrvVFMulE a b).realize z = iVFMul (a.realize z) (b.realize z) :=
  Term.realize_functions_apply₂ (L := LRV) (f := Fn.vfMul) (t₁ := a) (t₂ := b) (v := z)

private theorem realize_lrvRvE (a : LRV.Term α) :
    (lrvRvE a).realize z = iRv (a.realize z) :=
  Term.realize_functions_apply₁ (L := LRV) (f := Fn.rvMap) (t := a) (v := z)

private theorem realize_lrvRVOneE :
    (lrvRVOneE : LRV.Term α).realize z = iRVOne := by
  change Structure.funMap (L := LRV) Fn.rvOne _ = Structure.funMap (L := LRV) Fn.rvOne _
  congr; funext i; exact i.elim0

private theorem realize_lrvLeE (a b : LRV.Term α) :
    (lrvLeE a b).Realize z ↔ iLe (a.realize z) (b.realize z) :=
  Formula.realize_rel₂ (L := LRV) (R := Rel.rvLe) (t₁ := a) (t₂ := b) (v := z)

private theorem realize_lrvMemVFE (a : LRV.Term α) :
    (lrvMemVFE a).Realize z ↔ iVF (a.realize z) :=
  Formula.realize_rel₁ (L := LRV) (R := Rel.memVF) (t := a) (v := z)

private theorem realize_lrvFinAndE :
    ∀ {n : ℕ} (f : Fin n → LRV.Formula α), (lrvFinAndE f).Realize z ↔ ∀ i, (f i).Realize z
  | 0, _ => ⟨fun _ i => i.elim0, fun _ => Formula.realize_top.mpr trivial⟩
  | _ + 1, f => by
      rw [lrvFinAndE, Formula.realize_inf, realize_lrvFinAndE (fun i => f i.succ),
        Fin.forall_fin_succ]

variable {R : Type} [CommRing R] (emb : R → K)
  (h0 : emb 0 = Transfer.iVFZero (M := K))
  (h1 : emb 1 = Transfer.iVFOne (M := K))
  (hadd : ∀ a b : R, emb (a + b) = iVFAdd (emb a) (emb b))
  (hneg : ∀ a : R, emb (-a) = iVFNeg (emb a))
  (hmul : ∀ a b : R, emb (a * b) = iVFMul (emb a) (emb b))

include h0 h1 hadd in
private theorem realize_lrvNatE_emb :
    ∀ k : ℕ, (lrvNatE k : LRV.Term α).realize z = emb (k : R)
  | 0 => by rw [lrvNatE, realize_lrvVFZeroE, Nat.cast_zero, h0]
  | k + 1 => by
      rw [lrvNatE, realize_lrvVFAddE, realize_lrvNatE_emb k, realize_lrvVFOneE,
        Nat.cast_succ, hadd, h1]

include h0 h1 hadd hneg in
private theorem realize_lrvIntE_emb (c : ℤ) :
    (lrvIntE c : LRV.Term α).realize z = emb (c : R) := by
  cases c with
  | ofNat k =>
      rw [lrvIntE, Int.ofNat_eq_natCast, Int.cast_natCast]
      exact realize_lrvNatE_emb z emb h0 h1 hadd k
  | negSucc k =>
      rw [lrvIntE, realize_lrvVFNegE, realize_lrvNatE_emb z emb h0 h1 hadd (k + 1),
        Int.cast_negSucc, ← hneg, Nat.cast_succ]

include h1 hmul in
private theorem realize_lrvPowE_emb (t : LRV.Term α) (a : R) (ht : t.realize z = emb a) :
    ∀ e : ℕ, (lrvPowE t e).realize z = emb (a ^ e)
  | 0 => by rw [lrvPowE, realize_lrvVFOneE, pow_zero, h1]
  | e + 1 => by
      rw [lrvPowE, realize_lrvVFMulE, realize_lrvPowE_emb t a ht e, ht, pow_succ, hmul]

include h1 hmul in
private theorem realize_lrvProdListE_emb {β : Type*} (f : β → LRV.Term α) (g : β → R)
    (l : List β) (hl : ∀ b ∈ l, (f b).realize z = emb (g b)) :
    (lrvProdListE (l.map f)).realize z = emb (l.map g).prod := by
  induction l with
  | nil => rw [List.map_nil, List.map_nil, lrvProdListE, realize_lrvVFOneE, List.prod_nil, h1]
  | cons b bs ih =>
      rw [List.map_cons, List.map_cons, lrvProdListE, realize_lrvVFMulE, List.prod_cons,
        hl b List.mem_cons_self, ih (fun x hx => hl x (List.mem_cons_of_mem b hx)), hmul]

include h0 hadd in
private theorem realize_lrvSumListE_emb {β : Type*} (f : β → LRV.Term α) (g : β → R)
    (l : List β) (hl : ∀ b ∈ l, (f b).realize z = emb (g b)) :
    (lrvSumListE (l.map f)).realize z = emb (l.map g).sum := by
  induction l with
  | nil => rw [List.map_nil, List.map_nil, lrvSumListE, realize_lrvVFZeroE, List.sum_nil, h0]
  | cons b bs ih =>
      rw [List.map_cons, List.map_cons, lrvSumListE, realize_lrvVFAddE, List.sum_cons,
        hl b List.mem_cons_self, ih (fun x hx => hl x (List.mem_cons_of_mem b hx)), hadd]

include h1 hmul in
private theorem realize_lrvMonomE_emb {n : ℕ} (v : Fin n → LRV.Term α) (x : Fin n → R)
    (hv : ∀ i, (v i).realize z = emb (x i)) (d : Fin n →₀ ℕ) :
    (lrvMonomE v d).realize z = emb (d.prod fun i e => x i ^ e) := by
  rw [lrvMonomE, realize_lrvProdListE_emb z emb h1 hmul
    (fun i => lrvPowE (v i) (d i)) (fun i => x i ^ d i) (List.finRange n)
    (fun i _ => realize_lrvPowE_emb z emb h1 hmul (v i) (x i) (hv i) (d i))]
  congr 1
  rw [Finsupp.prod_fintype d (fun i e => x i ^ e) (fun _ => pow_zero _), Fin.prod_univ_def]

include h0 h1 hadd hneg hmul in
private theorem realize_lrvPolyE_emb {n : ℕ} (v : Fin n → LRV.Term α) (x : Fin n → R)
    (hv : ∀ i, (v i).realize z = emb (x i)) (P : MvPolynomial (Fin n) ℤ) :
    (lrvPolyE v P).realize z = emb (MvPolynomial.eval₂ (Int.castRingHom R) x P) := by
  rw [lrvPolyE, realize_lrvSumListE_emb z emb h0 hadd
    (fun d => lrvVFMulE (lrvIntE (P.coeff d)) (lrvMonomE v d))
    (fun d => (P.coeff d : R) * (d.prod fun i e => x i ^ e))
    P.support.toList
    (fun d _ => by
      rw [realize_lrvVFMulE, realize_lrvIntE_emb z emb h0 h1 hadd hneg (P.coeff d),
        realize_lrvMonomE_emb z emb h1 hmul v x hv d, hmul])]
  congr 1
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  change ∑ d ∈ P.support, (P.coeff d : R) * (d.prod fun i e => x i ^ e) = _
  rw [MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Int.coe_castRingHom, Finsupp.prod_fintype d (fun i e => x i ^ e) (fun _ => pow_zero _)]

end GenericSemanticsE

section ModelSemanticsE

open SpecialTransformations.Section4 (vfValues)

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem realize_lrvPolyE_model {n : ℕ} (x : Fin n → VF M) (P : MvPolynomial (Fin n) ℤ) :
    (lrvPolyE Term.var P).realize (vfValues x) =
      (MvPolynomial.eval₂ (Int.castRingHom (VF M)) x P).val :=
  realize_lrvPolyE_emb (R := VF M) (vfValues x) Subtype.val rfl rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    Term.var x (fun _ => rfl) P

private theorem realize_lrvAllIntegersE_model {n : ℕ} (x : Fin n → VF M) :
    (lrvAllIntegersE n).Realize (vfValues x) ↔ ∀ i, (1 : Gamma M).val ≤ vfValue (x i) := by
  rw [lrvAllIntegersE, realize_lrvFinAndE]
  refine forall_congr' fun i => ?_
  rw [realize_lrvLeE, realize_lrvRVOneE, realize_lrvRvE, Term.realize_var, ← RVOperations.one_val]
  change iLe (1 : CanonicalRV.RVSort M).val (DiamondIntegral.Section2.rv M (x i)).val ↔ _
  rw [← Values.vrv_le_iff 1 (DiamondIntegral.Section2.rv M (x i)), RVOperations.vrv_one,
    ← Values.gamma_val_one]
  rfl

private theorem realize_lrvHoldsResE_model {n : ℕ} (φ : RingQF n) (x : Fin n → VF M) :
    (lrvHoldsResE φ).Realize (vfValues x) ↔ φ.HoldsRes x := by
  induction φ with
  | eq P =>
      rw [lrvHoldsResE, Formula.realize_not, realize_lrvLeE, realize_lrvRvE, realize_lrvRVOneE,
        realize_lrvPolyE_model, ← RVOperations.one_val]
      change ¬ iLe (DiamondIntegral.Section2.rv M
          (MvPolynomial.eval₂ (Int.castRingHom (VF M)) x P)).val
          (1 : CanonicalRV.RVSort M).val ↔ _
      rw [← Values.vrv_le_iff _ 1, RVOperations.vrv_one, ← Values.gamma_val_one, not_le]
      rfl
  | not φ ih =>
      rw [lrvHoldsResE, Formula.realize_not, ih, RingQF.HoldsRes]
  | and φ ψ ih₁ ih₂ =>
      rw [lrvHoldsResE, Formula.realize_inf, ih₁, ih₂, RingQF.HoldsRes]
  | or φ ψ ih₁ ih₂ =>
      rw [lrvHoldsResE, Formula.realize_sup, ih₁, ih₂, RingQF.HoldsRes]

private theorem realize_lrvRedInnerE_model {n : ℕ} (φ : RingQF n) (x : Fin n → VF M) :
    (lrvRedInnerE φ).Realize (vfValues x) ↔
      (∀ i, (1 : Gamma M).val ≤ vfValue (x i)) ∧ φ.HoldsRes x := by
  rw [lrvRedInnerE, Formula.realize_inf, realize_lrvAllIntegersE_model, realize_lrvHoldsResE_model]

/-- In a model `M ⊨ ACVF(0,0)`, every root `θ` of `D.P` is integral: `v(θ) ≥ 0` in `Gamma`. -/
private theorem theta_one_le_vfValue (D : PrimitivePolynomial) (ϖ θ : M)
    (hθ : IsRootAt ϖ D.P θ) (S : PaperBase M) :
    (1 : Gamma M).val ≤ vfValue (⟨θ, hθ.iVF⟩ : VF M) := by
  let θv : VF M := ⟨θ, hθ.iVF⟩
  have hθ_eval : D.P.eval₂ (Int.castRingHom (VF M)) θv = 0 :=
    (isRootAt_vf_iff ϖ D.P θv).mp hθ
  have hθ_le : SpecializingHK.PaperI.Section3.ambientValuation θv ≤ 1 :=
    rootField_valuation_le_one D S.model00 hθ_eval (mem_rootField_self θv)
  have hpred : VFValued.predV θv 1 :=
    (Values.presentation_compatible θv 1).mpr
      (by simpa only [(SpecializingHK.PaperI.Section3.ambientValuation (M := M)).map_one] using hθ_le)
  rw [Values.gamma_val_one, ← Values.vf_value_one]
  exact (Values.vrv_le_iff (CanonicalRV.encodedRv (1 : VF M)) (CanonicalRV.encodedRv θv)).mpr hpred

private theorem forall_append_one_le {n : ℕ} {θv : VF M}
    (hθint : (1 : Gamma M).val ≤ vfValue θv) (x : Fin n → VF M) :
    (∀ j : Fin (1 + n), (1 : Gamma M).val ≤ vfValue (Fin.append ![θv] x j)) ↔
      ∀ i : Fin n, (1 : Gamma M).val ≤ vfValue (x i) := by
  constructor
  · intro h i
    simpa only [Fin.append_right] using h (Fin.natAdd 1 i)
  · intro h j
    refine Fin.addCases (fun k => ?_) (fun i => ?_) j
    · rw [Fin.append_left, Fin.eq_zero k]
      exact hθint
    · rw [Fin.append_right]
      exact h i

private def redSetE (θv : VF M) {n : ℕ} (φ : RingQF (1 + n)) : Set (Fin n → VF M) :=
  {x | (∀ i, (1 : Gamma M).val ≤ vfValue (x i)) ∧ φ.HoldsRes (Fin.append ![θv] x)}

private theorem redSetE_definable (T : Set M) (θv : VF M) (hθT : θv.val ∈ T)
    (hθint : (1 : Gamma M).val ≤ vfValue θv) {n : ℕ} (φ : RingQF (1 + n)) :
    T.Definable LRV (vfValues '' redSetE (M := M) θv φ) := by
  have hdef : T.Definable LRV {w : Fin (1 + n) → M | (lrvRedFormulaE φ).Realize w} :=
    (Set.empty_definable_iff.mpr ⟨lrvRedFormulaE φ, rfl⟩).mono (Set.empty_subset _)
  have hmap : T.DefinableMap LRV (fun z : Fin n → M => Fin.append ![θv.val] z) := by
    intro j
    refine Fin.addCases (fun k => ?_) (fun i => ?_) j
    · simp only [Fin.append_left, Fin.eq_zero k, Matrix.cons_val_zero]
      exact LRV.definableFun_const _ hθT
    · simp only [Fin.append_right]
      exact Set.DefinableFun.proj LRV
  convert hdef.preimage_map hmap using 1
  ext z
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, lrvRedFormulaE,
    Formula.realize_inf, lrvAllVFE, realize_lrvFinAndE, realize_lrvMemVFE, Term.realize_var]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have happ : Fin.append ![θv.val] (vfValues x) = vfValues (Fin.append ![θv] x) := by
      funext j
      refine Fin.addCases (fun k => ?_) (fun i => ?_) j
      · simp only [vfValues, Fin.append_left, Fin.eq_zero k, Matrix.cons_val_zero]
      · simp only [vfValues, Fin.append_right]
    rw [happ]
    refine ⟨fun j => (Fin.append ![θv] x j).property, (realize_lrvRedInnerE_model φ _).mpr ?_⟩
    exact ⟨(forall_append_one_le hθint x).mpr hx.1, hx.2⟩
  · rintro ⟨hVF, hinner⟩
    let x : Fin n → VF M := fun i =>
      ⟨z i, by simpa only [Fin.append_right] using hVF (Fin.natAdd 1 i)⟩
    have hxz : vfValues x = z := rfl
    have happ : Fin.append ![θv.val] z = vfValues (Fin.append ![θv] x) := by
      funext j
      refine Fin.addCases (fun k => ?_) (fun i => ?_) j
      · simp only [vfValues, Fin.append_left, Fin.eq_zero k, Matrix.cons_val_zero]
      · simp only [vfValues, Fin.append_right, x]
    rw [happ] at hinner
    have hr := (realize_lrvRedInnerE_model φ (Fin.append ![θv] x)).mp hinner
    exact ⟨x, ⟨(forall_append_one_le hθint x).mp hr.1, hr.2⟩, hxz⟩

private theorem redSetE_proper (S : PaperBase M) (θv : VF M) (hθS : θv.val ∈ (S.base : Set M))
    (hθint : (1 : Gamma M).val ≤ vfValue θv) {n : ℕ} (φ : RingQF (1 + n)) :
    ProperInvariant (S.base : Set M)
      {p : DiamondIntegral.Section2.Mixed M n 0 | p.1 ∈ redSetE θv φ} := by
  refine ⟨Bounded.mixed_vf_definable (redSetE_definable (S.base : Set M) θv hθS hθint φ),
    ⟨1, fun _ hp i => hp.1 i⟩,
    ⟨1, fun _ _ i => i.elim0⟩,
    fun t => ?_⟩
  have ht : t = Fin.elim0 := Subsingleton.elim _ _
  subst ht
  obtain ⟨α, hαN, hαInv⟩ := (redObject S φ).proper.radii (fun j => j.elim0)
  refine ⟨fun i => α (Fin.natAdd 1 i), fun i => hαN (Fin.natAdd 1 i), ?_⟩
  intro a b hab
  have hcong : Congruent α (Fin.append ![θv] a) (Fin.append ![θv] b) := by
    intro j
    refine Fin.addCases (fun k => ?_) (fun i => ?_) j
    · rw [Fin.append_left, Fin.append_left, Fin.eq_zero k, sub_self]
      exact SpecialTransformations.Section9.gamma_lt_value_zero _
    · rw [Fin.append_right, Fin.append_right]
      exact hab i
  have hiff := hαInv (Fin.append ![θv] a) (Fin.append ![θv] b) hcong
  change ((∀ j, (1 : Gamma M).val ≤ vfValue (Fin.append ![θv] a j)) ∧
      φ.HoldsRes (Fin.append ![θv] a)) ↔
    ((∀ j, (1 : Gamma M).val ≤ vfValue (Fin.append ![θv] b j)) ∧
      φ.HoldsRes (Fin.append ![θv] b)) at hiff
  rw [forall_append_one_le hθint a, forall_append_one_le hθint b] at hiff
  exact hiff

private def redDefSetE (S : PaperBase M) (θv : VF M) (hθS : θv.val ∈ (S.base : Set M))
    (hθint : (1 : Gamma M).val ≤ vfValue θv) {n : ℕ} (φ : RingQF (1 + n)) :
    SpecialTransformations.DefinableGeometry.DefSet
      (SpecialTransformations.Section4.rawMixedSpace (M := M) n 0) (S.base : Set M) :=
  ⟨{p | p.1 ∈ redSetE θv φ},
    Bounded.mixed_vf_definable (redSetE_definable (S.base : Set M) θv hθS hθint φ)⟩

end ModelSemanticsE

section CodeAndVolumeE

private def redEVars (n : ℕ) : Fin (1 + n) → (Fin 1 ⊕ Fin 0) ⊕ (Fin n ⊕ Fin 0) :=
  Fin.addCases (m := 1) (n := n) (fun _ => Sum.inl (Sum.inl 0)) (fun i => Sum.inr (Sum.inl i))

/-- One-parameter quantifier-free code of `red⁻¹(Ȳ) ⊆ 𝒪^n` with form `0`, where parameter `0` is
read at `ϑ`. -/
private def codeRedE {n : ℕ} (φ : RingQF (1 + n)) : VFCode 1 0 n where
  m := 0
  dom := LHom.sumInl.onFormula ((lrvRedInnerE φ).relabel (redEVars n))
  form := FormCode.zero

private theorem codeRedE_isQF {n : ℕ} (φ : RingQF (1 + n)) : (codeRedE φ).IsQF :=
  ⟨isQF_onBoundedFormulaE LHom.sumInl ((isQF_lrvRedInnerE φ).relabel (Sum.inl ∘ redEVars n)),
    fun j => j.elim0⟩

private theorem codeRedE_realizes {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) (S : PaperBase M)
    (θv : VF M) (hθint : (1 : Gamma M).val ≤ vfValue θv)
    {n : ℕ} (φ : RingQF (1 + n))
    (X : DiamondCategory.VFObject (S.base : Set M) n)
    (hl : X.labels = 0)
    (hmem : ∀ (x : Fin n → VF M) (t : Fin X.labels → CanonicalRV.RVSort M),
      (x, t) ∈ X.carrier.carrier ↔
        (∀ i, (1 : Gamma M).val ≤ vfValue (x i)) ∧ φ.HoldsRes (Fin.append ![θv] x))
    (hform : ∀ z : X.carrier, gammaMapValue X.form z = 1) :
    (codeRedE φ).RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θv.val] Fin.elim0)
      (Corollary727.forgetMVF S.toGammaGroundContext hc X) := by
  refine ⟨hl, fun x t => ?_, fun w => ⟨Fin.elim0, fun j => j.elim0, ?_⟩⟩
  · change (x, fun j => t (Fin.cast hl j)) ∈ X.carrier.carrier ↔ _
    rw [hmem x (fun j => t (Fin.cast hl j))]
    change _ ↔ (LHom.sumInl.onFormula ((lrvRedInnerE φ).relabel (redEVars n))).Realize
      (M := PaperI.Section2.Pointed M ϖ) _
    rw [LHom.realize_onFormula, Formula.realize_relabel]
    have hcomp :
        (Sum.elim (Sum.elim ![θv.val] Fin.elim0)
          (Sum.elim (fun i => (x i).val) (fun j => (t j).val))) ∘ redEVars n =
        SpecialTransformations.Section4.vfValues (Fin.append ![θv] x) := by
      funext j
      refine Fin.addCases (fun k => ?_) (fun i => ?_) j
      · simp only [Function.comp_apply, redEVars, Fin.addCases_left, Sum.elim_inl,
          SpecialTransformations.Section4.vfValues, Fin.append_left, Fin.eq_zero k,
          Matrix.cons_val_zero]
      · simp only [Function.comp_apply, redEVars, Fin.addCases_right, Sum.elim_inr,
          Sum.elim_inl, SpecialTransformations.Section4.vfValues, Fin.append_right]
    change _ ↔ (lrvRedInnerE φ).Realize
      ((Sum.elim (Sum.elim ![θv.val] Fin.elim0)
        (Sum.elim (fun i => (x i).val) (fun j => (t j).val))) ∘ redEVars n)
    rw [hcomp, realize_lrvRedInnerE_model φ (Fin.append ![θv] x), forall_append_one_le hθint x]
  · have h1 : DiamondIntegral.Section3.gammaGroundFormValue
        (Corollary727.forgetMVF S.toGammaGroundContext hc X).form w =
        gammaMapValue X.form w := rfl
    rw [h1, hform w]
    exact (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm

private theorem realize_lrvPolyE_local (L : PointedLocalField) {n : ℕ}
    (x : Fin n → L.carrier) (P : MvPolynomial (Fin n) ℤ) :
    (lrvPolyE Term.var P).realize (M := L.K) (fun i => Sum.inl (x i)) =
      Sum.inl (MvPolynomial.eval₂ (Int.castRingHom L.carrier) x P) :=
  realize_lrvPolyE_emb (fun i => (Sum.inl (x i) : L.K)) (Sum.inl : L.carrier → L.K)
    (ACVFQE.Models.ConcreteValued.vfZero_eq (vL L.carrier)).symm
    (ACVFQE.Models.ConcreteValued.vfOne_eq (vL L.carrier)).symm
    (fun a b => (ACVFQE.Models.ConcreteValued.vfAdd_eq (vL L.carrier) a b).symm)
    (fun a => (ACVFQE.Models.ConcreteValued.vfNeg_eq (vL L.carrier) a).symm)
    (fun a b => (ACVFQE.Models.ConcreteValued.vfMul_eq (vL L.carrier) a b).symm)
    Term.var x (fun _ => rfl) P

private theorem realize_lrvAllIntegersE_local (L : PointedLocalField) {n : ℕ}
    (x : Fin n → L.carrier) :
    (lrvAllIntegersE n).Realize (M := L.K) (fun i => Sum.inl (x i)) ↔
      ∀ i, x i ∈ integers L.carrier := by
  rw [lrvAllIntegersE, realize_lrvFinAndE]
  refine forall_congr' fun i => ?_
  rw [realize_lrvLeE, realize_lrvRVOneE, realize_lrvRvE, Term.realize_var,
    ACVFQE.Models.ConcreteValued.rvOne_eq, ACVFQE.Models.ConcreteValued.rvMap_eq,
    ACVFQE.Models.ConcreteValued.le_inr, _root_.RVCalc.vrv_rv,
    ACVFQE.Models.ConcreteValued.value_one]
  rfl

private theorem eval₂_integers_coe_E (L : PointedLocalField) {n : ℕ}
    (x : Fin n → 𝒪[L.carrier]) (P : MvPolynomial (Fin n) ℤ) :
    ((MvPolynomial.eval₂ (Int.castRingHom 𝒪[L.carrier]) x P : 𝒪[L.carrier]) : L.carrier) =
      MvPolynomial.eval₂ (Int.castRingHom L.carrier) (fun i => (x i : L.carrier)) P := by
  let emb : 𝒪[L.carrier] →+* L.carrier := algebraMap 𝒪[L.carrier] L.carrier
  change emb (MvPolynomial.eval₂ (Int.castRingHom 𝒪[L.carrier]) x P) = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp : emb.comp (Int.castRingHom 𝒪[L.carrier]) = Int.castRingHom L.carrier :=
    Subsingleton.elim _ _
  rw [hcomp]
  rfl

private theorem residue_eval₂_integers_E (L : PointedLocalField) {n : ℕ}
    (x : Fin n → 𝒪[L.carrier]) (P : MvPolynomial (Fin n) ℤ) :
    IsLocalRing.residue 𝒪[L.carrier] (MvPolynomial.eval₂ (Int.castRingHom 𝒪[L.carrier]) x P) =
      MvPolynomial.eval₂ (Int.castRingHom 𝓀[L.carrier])
        (fun i => IsLocalRing.residue 𝒪[L.carrier] (x i)) P := by
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (IsLocalRing.residue 𝒪[L.carrier]).comp (Int.castRingHom 𝒪[L.carrier]) =
      Int.castRingHom 𝓀[L.carrier] := Subsingleton.elim _ _
  rw [hcomp]

private theorem realize_lrvHoldsResE_local (L : PointedLocalField) {n : ℕ}
    (φ : RingQF n) (x : Fin n → 𝒪[L.carrier]) :
    (lrvHoldsResE φ).Realize (M := L.K) (fun i => Sum.inl (x i : L.carrier)) ↔
      φ.Holds (fun i => IsLocalRing.residue 𝒪[L.carrier] (x i)) := by
  induction φ with
  | eq P =>
      rw [lrvHoldsResE, Formula.realize_not, realize_lrvLeE, realize_lrvRvE, realize_lrvRVOneE,
        realize_lrvPolyE_local, ACVFQE.Models.ConcreteValued.rvMap_eq,
        ACVFQE.Models.ConcreteValued.rvOne_eq, ACVFQE.Models.ConcreteValued.le_inr,
        _root_.RVCalc.vrv_rv, ACVFQE.Models.ConcreteValued.value_one, not_le,
        ← eval₂_integers_coe_E L x P, ← Valuation.mem_maximalIdeal_iff,
        ← IsLocalRing.residue_eq_zero_iff]
      change IsLocalRing.residue 𝒪[L.carrier]
        (MvPolynomial.eval₂ (Int.castRingHom 𝒪[L.carrier]) x P) = 0 ↔ _
      rw [residue_eval₂_integers_E L x P, RingQF.Holds]
  | not φ ih =>
      rw [lrvHoldsResE, Formula.realize_not, ih, RingQF.Holds]
  | and φ ψ ih₁ ih₂ =>
      rw [lrvHoldsResE, Formula.realize_inf, ih₁, ih₂, RingQF.Holds]
  | or φ ψ ih₁ ih₂ =>
      rw [lrvHoldsResE, Formula.realize_sup, ih₁, ih₂, RingQF.Holds]

open scoped Pointwise in
private theorem codeRedE_volL {P : Polynomial ℤ} (T : RootedLocalField P) {n : ℕ}
    (φ : RingQF (1 + n)) :
    (codeRedE φ).volL T.toPointedLocalField ![T.theta] Fin.elim0 = (resCardE φ T : ℝ≥0∞) := by
  let L := T.toPointedLocalField
  let : Unique (Fin (codeRedE φ).m → L.RV) := by
    change Unique (Fin 0 → L.RV)
    infer_instance
  change (codeRedE φ).volL L ![T.theta] Fin.elim0 = _
  rw [VFCode.volL, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  have hw (x : Fin n → L.carrier) (t : Fin (codeRedE φ).m → L.RV) :
      (codeRedE φ).formL L ![T.theta] Fin.elim0 x t = 0 := by
    change (∑ j : Fin 0,
      ((codeRedE φ).form.pres j).valueL L ((codeRedE φ).assignL L ![T.theta] Fin.elim0 x t)) = 0
    exact Finset.sum_of_isEmpty _
  have hq : qpowQ L.carrier 0 = 1 :=
    (qpowQ_coe_int (L := L.carrier) 0).trans qpow_zero
  simp only [hw, hq, setLIntegral_one]
  have hfib_iff (t : Fin (codeRedE φ).m → L.RV) (x : Fin n → L.carrier) :
      x ∈ (codeRedE φ).fibreL L ![T.theta] Fin.elim0 t ↔
        (lrvRedInnerE φ).Realize (M := L.K) (fun j => Sum.inl (Fin.append ![T.theta] x j)) := by
    change (LHom.sumInl.onFormula ((lrvRedInnerE φ).relabel (redEVars n))).Realize
      (M := PaperI.Section2.Pointed L.K L.pt) _ ↔ _
    rw [LHom.realize_onFormula, Formula.realize_relabel]
    have hcomp :
        (fun u => ((codeRedE φ).assignL L ![T.theta] Fin.elim0 x t u : L.K)) ∘ redEVars n =
          fun j => Sum.inl (Fin.append ![T.theta] x j) := by
      funext j
      refine Fin.addCases (fun k => ?_) (fun i => ?_) j
      · simp only [Function.comp_apply, redEVars, Fin.addCases_left, Fin.eq_zero k,
          Fin.append_left, Matrix.cons_val_zero]
        rfl
      · simp only [Function.comp_apply, redEVars, Fin.addCases_right, Fin.append_right]
        rfl
    exact Iff.of_eq (congrArg (lrvRedInnerE φ).Realize hcomp)
  by_cases hθT : T.theta ∈ 𝒪[L.carrier]
  · rw [resCardE_of_mem φ T hθT]
    let rθ : 𝓀[L.carrier] := IsLocalRing.residue 𝒪[L.carrier] ⟨T.theta, hθT⟩
    -- Decompose the fibre into cosets of `𝔪_L^n` indexed by `Ȳ(𝕜_T)`.
    choose rep hrep using (IsLocalRing.residue_surjective (R := 𝒪[L.carrier]))
    let coset1 (c : 𝓀[L.carrier]) : Set L.carrier := (rep c : L.carrier) +ᵥ maxIdeal L.carrier
    have hcoset1 (c : 𝓀[L.carrier]) (a : 𝒪[L.carrier]) :
        (a : L.carrier) ∈ coset1 c ↔ IsLocalRing.residue 𝒪[L.carrier] a = c := by
      change _ ∈ (rep c : L.carrier) +ᵥ _ ↔ _
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
      change vL L.carrier (↑(a - rep c) : L.carrier) < 1 ↔ _
      rw [← Valuation.mem_maximalIdeal_iff, ← IsLocalRing.residue_eq_zero_iff,
        map_sub, sub_eq_zero]
      change IsLocalRing.residue 𝒪[L.carrier] a = IsLocalRing.residue 𝒪[L.carrier] (rep c) ↔ _
      rw [hrep]
    have hsub1 (c : 𝓀[L.carrier]) : coset1 c ⊆ integers L.carrier := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Set.mem_vadd_set.mp ha
      change vL L.carrier u < 1 at hu
      exact (rep c + (⟨u, hu.le⟩ : 𝒪[L.carrier])).property
    let coset (y : Fin n → 𝓀[L.carrier]) : Set (Fin n → L.carrier) :=
      Set.univ.pi fun i => coset1 (y i)
    have hfib_mem (t : Fin (codeRedE φ).m → L.RV) (x : Fin n → L.carrier) :
        x ∈ (codeRedE φ).fibreL L ![T.theta] Fin.elim0 t ↔
          ∃ hx : ∀ i, x i ∈ integers L.carrier,
            φ.Holds (Fin.append ![rθ] (fun i => IsLocalRing.residue 𝒪[L.carrier] ⟨x i, hx i⟩)) := by
      rw [hfib_iff, lrvRedInnerE, Formula.realize_inf, realize_lrvAllIntegersE_local]
      have hall : (∀ j : Fin (1 + n), Fin.append ![T.theta] x j ∈ integers L.carrier) ↔
          ∀ i : Fin n, x i ∈ integers L.carrier := by
        constructor
        · intro h i; simpa only [Fin.append_right] using h (Fin.natAdd 1 i)
        · intro h j
          refine Fin.addCases (fun k => ?_) (fun i => ?_) j
          · rw [Fin.append_left, Fin.eq_zero k]; exact hθT
          · rw [Fin.append_right]; exact h i
      rw [hall]
      constructor
      · rintro ⟨hx, hφ⟩
        refine ⟨hx, ?_⟩
        let xO : Fin (1 + n) → 𝒪[L.carrier] := Fin.append ![⟨T.theta, hθT⟩] (fun i => ⟨x i, hx i⟩)
        have hxO : (fun j => (Sum.inl (Fin.append ![T.theta] x j) : L.K)) =
            fun j => Sum.inl (xO j : L.carrier) := by
          funext j
          refine Fin.addCases (fun k => ?_) (fun i => ?_) j
          · simp only [xO, Fin.append_left, Fin.eq_zero k, Matrix.cons_val_zero]
          · simp only [xO, Fin.append_right]
        rw [hxO, realize_lrvHoldsResE_local L φ xO] at hφ
        have hres : (fun j => IsLocalRing.residue 𝒪[L.carrier] (xO j)) =
            Fin.append ![rθ] (fun i => IsLocalRing.residue 𝒪[L.carrier] ⟨x i, hx i⟩) := by
          funext j
          refine Fin.addCases (fun k => ?_) (fun i => ?_) j
          · simp only [xO, rθ, Fin.append_left, Fin.eq_zero k, Matrix.cons_val_zero]
          · simp only [xO, Fin.append_right]
        rwa [← hres]
      · rintro ⟨hx, hφ⟩
        refine ⟨hx, ?_⟩
        let xO : Fin (1 + n) → 𝒪[L.carrier] := Fin.append ![⟨T.theta, hθT⟩] (fun i => ⟨x i, hx i⟩)
        have hxO : (fun j => (Sum.inl (Fin.append ![T.theta] x j) : L.K)) =
            fun j => Sum.inl (xO j : L.carrier) := by
          funext j
          refine Fin.addCases (fun k => ?_) (fun i => ?_) j
          · simp only [xO, Fin.append_left, Fin.eq_zero k, Matrix.cons_val_zero]
          · simp only [xO, Fin.append_right]
        have hres : (fun j => IsLocalRing.residue 𝒪[L.carrier] (xO j)) =
            Fin.append ![rθ] (fun i => IsLocalRing.residue 𝒪[L.carrier] ⟨x i, hx i⟩) := by
          funext j
          refine Fin.addCases (fun k => ?_) (fun i => ?_) j
          · simp only [xO, rθ, Fin.append_left, Fin.eq_zero k, Matrix.cons_val_zero]
          · simp only [xO, Fin.append_right]
        rw [hxO, realize_lrvHoldsResE_local L φ xO, hres]
        exact hφ
    have hcover (t : Fin (codeRedE φ).m → L.RV) : (codeRedE φ).fibreL L ![T.theta] Fin.elim0 t =
        ⋃ y : {y : Fin n → 𝓀[L.carrier] // φ.Holds (Fin.append ![rθ] y)}, coset y.val := by
      ext x
      rw [hfib_mem t, Set.mem_iUnion]
      constructor
      · rintro ⟨hx, hφ⟩
        refine ⟨⟨fun i => IsLocalRing.residue 𝒪[L.carrier] ⟨x i, hx i⟩, hφ⟩, ?_⟩
        intro i _
        exact (hcoset1 _ ⟨x i, hx i⟩).mpr rfl
      · rintro ⟨⟨y, hy⟩, hx⟩
        have hxint : ∀ i, x i ∈ integers L.carrier := fun i => hsub1 (y i) (hx i trivial)
        refine ⟨hxint, ?_⟩
        have hres : (fun i => IsLocalRing.residue 𝒪[L.carrier] ⟨x i, hxint i⟩) = y :=
          funext fun i => (hcoset1 (y i) ⟨x i, hxint i⟩).mp (hx i trivial)
        rwa [hres]
    have hdisj : Pairwise fun y₁ y₂ : {y : Fin n → 𝓀[L.carrier] // φ.Holds (Fin.append ![rθ] y)} =>
        Disjoint (coset y₁.val) (coset y₂.val) := by
      intro y₁ y₂ hne
      refine Set.disjoint_left.2 fun {x} hx₁ hx₂ => hne ?_
      apply Subtype.ext
      funext i
      have hi : x i ∈ integers L.carrier := hsub1 (y₁.val i) (hx₁ i trivial)
      exact ((hcoset1 (y₁.val i) ⟨x i, hi⟩).mp (hx₁ i trivial)).symm.trans
        ((hcoset1 (y₂.val i) ⟨x i, hi⟩).mp (hx₂ i trivial))
    have hmeas (y : {y : Fin n → 𝓀[L.carrier] // φ.Holds (Fin.append ![rθ] y)}) :
        MeasurableSet (coset y.val) :=
      MeasurableSet.univ_pi fun i =>
        ((isOpen_maxIdeal L.carrier).vadd (rep (y.val i) : L.carrier)).measurableSet
    rw [hcover, measure_iUnion hdisj hmeas]
    have hvol (y : {y : Fin n → 𝓀[L.carrier] // φ.Holds (Fin.append ![rθ] y)}) :
        haarPi L.carrier n (coset y.val) = 1 := by
      rw [haarPi_pi]
      simp only [coset1, haar_vadd, haar_maxIdeal, Finset.prod_const_one]
    simp only [hvol]
    let _ := Fintype.ofFinite {y : Fin n → 𝓀[L.carrier] // φ.Holds (Fin.append ![rθ] y)}
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card]
  · have hEmpty (t : Fin (codeRedE φ).m → L.RV) : (codeRedE φ).fibreL L ![T.theta] Fin.elim0 t = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hr := (hfib_iff t x).mp hx
      rw [lrvRedInnerE, Formula.realize_inf, realize_lrvAllIntegersE_local] at hr
      have h0 := hr.1 (Fin.castAdd n 0)
      simp only [Fin.append_left, Matrix.cons_val_zero] at h0
      exact hθT h0
    rw [hEmpty, measure_empty, resCardE, dite_eq_right hθT, Nat.cast_zero]

end CodeAndVolumeE

end LRVResidueE

section ResidueE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial)
  (ϖ θ : M) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

omit [CharZero (VF M)] in
include hc ϖ hS in
private theorem theta_mem_rootBase_S : θ ∈ (S.base : Set M) := by
  rw [hS]
  exact subset_definableClosure ({ϖ, θ} : Set M) (Set.mem_insert_of_mem ϖ (Set.mem_singleton θ))

omit [CharZero (VF M)] in
/-- **`red⁻¹(Ȳ) ⊆ 𝒪^n`** with the form `0`, an object of `μVF^⋄[n]` over `𝕊_{E,ϖ}`, for a residue
set `Ȳ ⊆ 𝕂^n` over `E` given by a quantifier-free ring formula `φ : RingQF (1 + n)` with
coefficients in `ℤ[ϑ]` (coordinate `0` read at `res ϑ`). -/
def redObjectE {n : ℕ} (φ : RingQF (1 + n)) : DiamondCategory.VFObject (S.base : Set M) n where
  labels := 0
  carrier := redDefSetE S ⟨θ, hθ.iVF⟩ (theta_mem_rootBase_S hc ϖ θ S hS)
    (theta_one_le_vfValue D ϖ θ hθ S) φ
  form := constantPresentedMap
    (redDefSetE S ⟨θ, hθ.iVF⟩ (theta_mem_rootBase_S hc ϖ θ S hS)
      (theta_one_le_vfValue D ϖ θ hθ S) φ)
    (1 : Gamma M)
    (gamma_named_singleton 1 (Bounded.gammaNamed_one hc (S.base : Set M)))
  proper := redSetE_proper S ⟨θ, hθ.iVF⟩ (theta_mem_rootBase_S hc ϖ θ S hS)
    (theta_one_le_vfValue D ϖ θ hθ S) φ
  formCovariant _ := ⟨fun _ => 1,
    fun _ => (Bounded.gammaNamed_one hc (S.base : Set M)).mono Set.subset_union_left,
    fun _ _ _ _ _ => rfl⟩
  finiteRV _ := Set.toFinite _

omit [CharZero (VF M)] in
theorem redObjectE_labels {n : ℕ} (φ : RingQF (1 + n)) :
    (redObjectE hc D ϖ θ hθ S hS φ).labels = 0 :=
  rfl

omit [CharZero (VF M)] in
theorem redObjectE_mem {n : ℕ} (φ : RingQF (1 + n)) (x : Fin n → VF M)
    (t : Fin (redObjectE hc D ϖ θ hθ S hS φ).labels → CanonicalRV.RVSort M) :
    (x, t) ∈ (redObjectE hc D ϖ θ hθ S hS φ).carrier.carrier ↔
      (∀ i, (1 : Gamma M).val ≤ vfValue (x i)) ∧ φ.HoldsRes (Fin.append ![⟨θ, hθ.iVF⟩] x) :=
  Iff.rfl

omit [CharZero (VF M)] in
theorem redObjectE_form {n : ℕ} (φ : RingQF (1 + n))
    (z : (redObjectE hc D ϖ θ hθ S hS φ).carrier) :
    gammaMapValue (redObjectE hc D ϖ θ hθ S hS φ).form z = 1 :=
  rfl

omit [CharZero (VF M)] in
/-- `⟦Ȳ⟧ = 𝐨₀⁻ⁿ [red⁻¹(Ȳ)] = (𝐨₀ √u⁻¹)⁻ⁿ · [red⁻¹(Ȳ)] √u⁻ⁿ` in `KRC_{𝕊_{E,ϖ}}`. -/
def resClassE {n : ℕ} (φ : RingQF (1 + n)) : KRC hc (S.base : Set M) :=
  ((qInvUnit hc S)⁻¹ : (KRC hc (S.base : Set M))ˣ) ^ n *
    Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (redObjectE hc D ϖ θ hθ S hS φ))

end ResidueE

section ResidueSpecE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial)
  (ϖ θ : M) (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

/-- **Remark 6.1 (1), Proposition 3.2 (3) (value on `[red⁻¹(Ȳ)] √u⁻ⁿ`)**: for a residue set
`Ȳ ⊆ 𝕂^n` over `E` given by a quantifier-free ring formula `φ : RingQF (1 + n)` with coefficients
in `ℤ[ϑ]` (coordinate `0` read at `res ϑ`; every quantifier-free set over `E` has this form after
clearing integer denominators):
```
  spE([red⁻¹(Ȳ)] √u⁻ⁿ) = (q_T^{-n/2} |Ȳ(𝕜_T)|)_T
```
in `ℝ^{𝔏_E}/𝔉_E`, where `|Ȳ(𝕜_T)|` is represented by the total function `resCardE φ T` (equal to
`Nat.card {y : Fin n → 𝕜_T // φ.Holds (Fin.append ![res ϑ_T] y)}` whenever `ϑ_T ∈ 𝒪_T`, in
particular for all `p_T > |D.P.leadingCoeff|`, and `0` otherwise). -/
theorem spE_redObjectE {n : ℕ} (φ : RingQF (1 + n)) :
    spE hc D ϖ θ hU hθ S hS hhens
        (Bounded.toKRC hc (ModelValueGroup M) _
          (Bounded.cls hc (redObjectE hc D ϖ θ hθ S hS φ))) =
      ↑(fun T : RootedLocalField D.P =>
        ((T.toPointedLocalField.q : ℕ) : ℝ) ^ (-(n : ℝ) / 2) * (resCardE φ T : ℝ)) := by
  have hreal := codeRedE_realizes hc ϖ S ⟨θ, hθ.iVF⟩ (theta_one_le_vfValue D ϖ θ hθ S) φ
    (redObjectE hc D ϖ θ hθ S hS φ) (redObjectE_labels hc D ϖ θ hθ S hS φ)
    (redObjectE_mem hc D ϖ θ hθ S hS φ) (redObjectE_form hc D ϖ θ hθ S hS φ)
  refine (spE_cls hc D ϖ θ hU hθ S hS hhens (redObjectE hc D ϖ θ hθ S hS φ) (codeRedE φ)
    (codeRedE_isQF φ) hreal).2.trans ?_
  apply congrArg (fun f : RootedLocalField D.P → ℝ => (f : Filter.Germ (largePE D.P) ℝ))
  funext T
  let L := T.toPointedLocalField
  rw [codeRedE_volL T φ, ENNReal.toReal_natCast, qInvSqrt]
  congr 1
  change (((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ n = ((L.q : ℕ) : ℝ) ^ (-(n : ℝ) / 2)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-- **Remark 6.1 (1), Proposition 3.2 (3)**: for a residue set `Ȳ ⊆ 𝕂^n` over `E` given by a
quantifier-free ring formula `φ : RingQF (1 + n)` with coefficients in `ℤ[ϑ]` (coordinate `0` read
at `res ϑ`; every quantifier-free set over `E` has this form after clearing denominators):
```
  spE(⟦Ȳ⟧) = (|Ȳ(𝕜_T)|)_T
```
in `ℝ^{𝔏_E}/𝔉_E`, where `⟦Ȳ⟧ = 𝐨₀⁻ⁿ [red⁻¹(Ȳ)]` (`resClassE`) and `|Ȳ(𝕜_T)|` is represented by
`resCardE φ T` (defined with `res ϑ_T` whenever `ϑ_T ∈ 𝒪_T`, in particular for all
`p_T > |D.P.leadingCoeff|`, and `0` otherwise). -/
theorem proposition_3_2_3_E {n : ℕ} (φ : RingQF (1 + n)) :
    spE hc D ϖ θ hU hθ S hS hhens (resClassE hc D ϖ θ hθ S hS φ) =
      ↑(fun T : RootedLocalField D.P => (resCardE φ T : ℝ)) := by
  have hred := spE_redObjectE hc D ϖ θ hU hθ S hS hhens φ
  have hqD : spE hc D ϖ θ hU hθ S hS hhens (Bounded.qD hc (ModelValueGroup M) (S.base : Set M)) =
      qGermE D.P (fun _ => 1 / 2) :=
    (proposition_3_2_1_q_E hc D ϖ θ hU hθ S hS hhens).1
  unfold resClassE
  rw [map_mul, map_pow]
  change (spE hc D ϖ θ hU hθ S hS hhens (Bounded.qD hc (ModelValueGroup M) (S.base : Set M))) ^ n *
      spE hc D ϖ θ hU hθ S hS hhens
        (Bounded.toKRC hc (ModelValueGroup M) _
          (Bounded.cls hc (redObjectE hc D ϖ θ hθ S hS φ))) = _
  rw [hqD, hred]
  apply congrArg (fun f : RootedLocalField D.P → ℝ => (f : Filter.Germ (largePE D.P) ℝ))
  funext T
  let L := T.toPointedLocalField
  have hqpos : (0 : ℝ) < (L.q : ℕ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  change (((L.q : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ n *
      (((L.q : ℕ) : ℝ) ^ (-(n : ℝ) / 2) * (resCardE φ T : ℝ)) = (resCardE φ T : ℝ)
  rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_add hqpos]
  have hexp : (1 / 2 : ℝ) * (n : ℝ) + -(n : ℝ) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, one_mul]

end ResidueSpecE

/-! ### After Proposition 3.5: non-injectivity of `spE` restricted to a given parity -/

section ParityE

private theorem exists_largePE_order (D : PrimitivePolynomial) (N : ℕ) (n : ℤ) (hn : 0 < n) :
    ∃ T : RootedLocalField D.P, N < T.toPointedLocalField.p ∧ eT T = n := by
  obtain ⟨T, hT⟩ := exists_rootedLocalField_gt D N
  let L := T.toPointedLocalField
  obtain ⟨a, ha, horder⟩ := ordZ_surjective (L := L.carrier) n
  let L' : PointedLocalField :=
    { L with point := a, isPoint := ⟨ha, (vL_lt_one_iff ha).2 (horder.symm ▸ hn)⟩ }
  let T' : RootedLocalField D.P :=
    { toPointedLocalField := L', theta := T.theta, root_eq := T.root_eq }
  exact ⟨T', hT, horder⟩

private theorem germE_ne_zero_of_order (D : PrimitivePolynomial) (f : RootedLocalField D.P → ℝ)
    (n : ℤ) (hn : 0 < n) (hf : ∀ T, eT T = n → f T ≠ 0) :
    (f : Filter.Germ (largePE D.P) ℝ) ≠ 0 := by
  intro hzero
  change (f : Filter.Germ (largePE D.P) ℝ) = ↑(0 : RootedLocalField D.P → ℝ) at hzero
  obtain ⟨N, hN⟩ := (eventually_largePE_iff _).mp (Filter.Germ.coe_eq.mp hzero)
  obtain ⟨T, hT, horder⟩ := exists_largePE_order D N n hn
  exact hf T horder (hN T hT)

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial)
  (ϖ θ : M) (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

private theorem exists_halfDisc_ratio_E :
    ∃ y : KRC hc (S.base : Set M), spE hc D ϖ θ hU hθ S hS hhens y =
      ↑(fun T : RootedLocalField D.P =>
        if Even (eT T) then ((T.toPointedLocalField.q : ℕ) : ℝ) else 1) := by
  let ϖv := SchwartzAux.ptVF ϖ hU
  have hϖ0 : ϖv ≠ 0 := SchwartzAux.ptVF_ne_zero ϖ hU
  obtain ⟨δ, hδ⟩ := Values.gamma_pow_surjective (M := M) 2 (by decide) (vϖ ϖv hϖ0 ^ (-1 : ℤ))
  obtain ⟨_, hsp⟩ := proposition_3_2_2_half_E hc D ϖ θ hU hθ S hS hhens ϖv
    (SchwartzAux.ptVF_val ϖ hU) hϖ0 δ (by exact_mod_cast hδ)
  exact ⟨_, hsp⟩

/-- **Remark 6.1 (1), after Proposition 3.5 (odd valuations)**: `spE` restricted to the points
`T ∈ 𝔏_E` with `v_T(ϖ_T)` odd is not injective: there is a nonzero `x ∈ KRC_{𝕊_{E,ϖ}}` (namely
`𝐜_δ 𝐨_δ⁻¹ - 1` with `δ = -v(ϖ)/2`) whose specialization vanishes at every `T` with `v_T(ϖ_T)` odd.
(Unrestricted non-injectivity stays open, as in Section 3.) -/
theorem spE_not_injective_odd :
    ∃ x : KRC hc (S.base : Set M), x ≠ 0 ∧
      ∃ f : RootedLocalField D.P → ℝ, spE hc D ϖ θ hU hθ S hS hhens x = ↑f ∧
        ∀ T, Odd (eT T) → f T = 0 := by
  obtain ⟨y, hy⟩ := exists_halfDisc_ratio_E hc D ϖ θ hU hθ S hS hhens
  let f (T : RootedLocalField D.P) : ℝ :=
    (if Even (eT T) then ((T.toPointedLocalField.q : ℕ) : ℝ) else 1) - 1
  have hf : spE hc D ϖ θ hU hθ S hS hhens (y - 1) = ↑f := by
    rw [map_sub, hy, map_one]
    rfl
  refine ⟨y - 1, ?_, f, hf, ?_⟩
  · have hnonzero := germE_ne_zero_of_order D f 2 (by decide) (by
      intro T hT
      have hEven : Even (eT T) := by rw [hT]; decide
      have hq : (1 : ℝ) < (T.toPointedLocalField.q : ℕ) := by
        exact_mod_cast (one_lt_q T.toPointedLocalField.carrier)
      simpa only [f, ite_eq_left hEven] using sub_ne_zero.mpr (ne_of_gt hq))
    intro hx
    exact hnonzero (by rw [← hf, hx, map_zero])
  · intro T hT
    simp only [f, ite_eq_right (Int.not_even_iff_odd.mpr hT), sub_self]

/-- **Remark 6.1 (1), after Proposition 3.5 (even valuations)**: `spE` restricted to the points
`T ∈ 𝔏_E` with `v_T(ϖ_T)` even is not injective: there is a nonzero `x ∈ KRC_{𝕊_{E,ϖ}}` (namely
`𝐜_δ 𝐨_δ⁻¹ - 𝐪²` with `δ = -v(ϖ)/2`) whose specialization vanishes at every `T` with `v_T(ϖ_T)`
even. (Unrestricted non-injectivity stays open, as in Section 3.) -/
theorem spE_not_injective_even :
    ∃ x : KRC hc (S.base : Set M), x ≠ 0 ∧
      ∃ f : RootedLocalField D.P → ℝ, spE hc D ϖ θ hU hθ S hS hhens x = ↑f ∧
        ∀ T, Even (eT T) → f T = 0 := by
  obtain ⟨y, hy⟩ := exists_halfDisc_ratio_E hc D ϖ θ hU hθ S hS hhens
  let q := Bounded.qD hc (ModelValueGroup M) (S.base : Set M)
  have hq : spE hc D ϖ θ hU hθ S hS hhens (q * q) =
      ↑(fun T : RootedLocalField D.P => ((T.toPointedLocalField.q : ℕ) : ℝ)) := by
    have h := (proposition_3_2_1_q_E hc D ϖ θ hU hθ S hS hhens).2
    change spE hc D ϖ θ hU hθ S hS hhens (q * q) = qGermE D.P (fun _ => 1) at h
    simpa only [qGermE, Real.rpow_one] using h
  let f (T : RootedLocalField D.P) : ℝ :=
    (if Even (eT T) then ((T.toPointedLocalField.q : ℕ) : ℝ) else 1) -
      ((T.toPointedLocalField.q : ℕ) : ℝ)
  have hf : spE hc D ϖ θ hU hθ S hS hhens (y - q * q) = ↑f := by
    rw [map_sub, hy, hq]
    rfl
  refine ⟨y - q * q, ?_, f, hf, ?_⟩
  · have hnonzero := germE_ne_zero_of_order D f 1 (by decide) (by
      intro T hT
      have hOdd : Odd (eT T) := by rw [hT]; decide
      have hqT : (1 : ℝ) < (T.toPointedLocalField.q : ℕ) := by
        exact_mod_cast (one_lt_q T.toPointedLocalField.carrier)
      simpa only [f, ite_eq_right (Int.not_even_iff_odd.mpr hOdd)] using
        sub_ne_zero.mpr (ne_of_lt hqT))
    intro hx
    exact hnonzero (by rw [← hf, hx, map_zero])
  · intro T hT
    simp only [f, ite_eq_left hT, sub_self]

end ParityE

/-! ### Bundled Proposition 3.2 over `𝕊_{E,ϖ}` -/

section Bundled

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial)
  (ϖ θ : M) (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)
  (ϖv : VF M) (hϖv : ϖv.val = ϖ) (hϖ0 : ϖv ≠ 0)

/-- **Remark 6.1 (1), Proposition 3.2 (bundled)** over `𝕊_{E,ϖ} = dcl(ϑ, ϖ)`:
for a henselian `PaperBase` `S` with `S.base = rootBase hc ϖ θ`, with `v(ϖ)` read in `T ∈ 𝔏_E`
through `v(ϖ) ↦ e_T = v_T(ϖ_T)` (`Γ(𝕊_{E,ϖ}) = ℤ v(ϖ)`, paper I, Lemma 6.1 (3)):

(i) Proposition 3.2 (1): values of `spE` on `𝐨_γ √u⁻¹`, `𝐜_γ √u⁻¹`, `𝐚_γ √u⁻¹`, `[γ]_0` for
`γ = m v(ϖ)`, and on `𝐪` and `𝐜₀ 𝐨₀⁻¹`;
(ii) Proposition 3.2 (2): rational radii `δ = (r/s) v(ϖ)` (`s ≥ 1`) are named over `𝕊_{E,ϖ}`,
`𝐨_δ √u⁻¹` and `𝐜_δ √u⁻¹` are units of `KRC_{𝕊_{E,ϖ}}`, values of `spE` on them and on
`𝐜_δ 𝐨_δ⁻¹`, and the case `δ = -v(ϖ)/2`;
(iii) Proposition 3.2 (3): for every residue set `Ȳ ⊆ 𝕂^n` over `E` given by a quantifier-free
ring formula `φ : RingQF (1 + n)` with coefficients in `ℤ[ϑ]` (coordinate `0` read at `res ϑ`),
`spE([red⁻¹(Ȳ)] √u⁻ⁿ) = (q_T^{-n/2} |Ȳ(𝕜_T)|)_T` and `spE(⟦Ȳ⟧) = (|Ȳ(𝕜_T)|)_T`, where `ϑ_T ∈ 𝒪_T`
holds eventually along `𝔉_E` (for `p_T > |D.P.leadingCoeff|`);
(iv) After Proposition 3.5 (parity restriction): `spE` is not injective when restricted to the
points with `v_T(ϖ_T)` odd, nor when restricted to the points with `v_T(ϖ_T)` even. -/
theorem proposition_3_2_E :
    (type_of% (proposition_3_2_1_values_E hc D ϖ θ hU hθ S hS hhens ϖv hϖv hϖ0)) ∧
    (type_of% (proposition_3_2_1_q_E hc D ϖ θ hU hθ S hS hhens)) ∧
    (type_of% (gammaNamed_ratRadius_E hc ϖ θ hU S hS ϖv hϖv hϖ0)) ∧
    (type_of% (proposition_3_2_2_E hc D ϖ θ hU hθ S hS hhens ϖv hϖv hϖ0)) ∧
    (type_of% (proposition_3_2_2_half_E hc D ϖ θ hU hθ S hS hhens ϖv hϖv hϖ0)) ∧
    (∀ {n : ℕ}, type_of% (@spE_redObjectE M _ _ hc _ D ϖ θ hU hθ S hS hhens n)) ∧
    (∀ {n : ℕ}, type_of% (@proposition_3_2_3_E M _ _ hc _ D ϖ θ hU hθ S hS hhens n)) ∧
    (type_of% (theta_mem_integers_eventually D)) ∧
    (type_of% (spE_not_injective_odd hc D ϖ θ hU hθ S hS hhens)) ∧
    (type_of% (spE_not_injective_even hc D ϖ θ hU hθ S hS hhens)) :=
  ⟨proposition_3_2_1_values_E hc D ϖ θ hU hθ S hS hhens ϖv hϖv hϖ0,
   proposition_3_2_1_q_E hc D ϖ θ hU hθ S hS hhens,
   gammaNamed_ratRadius_E hc ϖ θ hU S hS ϖv hϖv hϖ0,
   proposition_3_2_2_E hc D ϖ θ hU hθ S hS hhens ϖv hϖv hϖ0,
   proposition_3_2_2_half_E hc D ϖ θ hU hθ S hS hhens ϖv hϖv hϖ0,
   fun {n} => @spE_redObjectE M _ _ hc _ D ϖ θ hU hθ S hS hhens n,
   fun {n} => @proposition_3_2_3_E M _ _ hc _ D ϖ θ hU hθ S hS hhens n,
   theta_mem_integers_eventually D,
   spE_not_injective_odd hc D ϖ θ hU hθ S hS hhens,
   spE_not_injective_even hc D ϖ θ hU hθ S hS hhens⟩

end Bundled

end SpecializingHK.PaperIII.Section6
