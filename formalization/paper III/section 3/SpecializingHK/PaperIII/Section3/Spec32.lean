import SpecializingHK.PaperIII.Section3.Spec31
import SpecializingHK.PaperIII.Section3.Discs

/-!
# Paper III, Proposition 3.2: values of `sp`

Let `e = v_L(ϖ_L)` (`eL L`). Values in `Γ(𝕊_ϖ) = ℤ v(ϖ)` and in `ℚ v(ϖ)` are read in `L` by
`v(ϖ) ↦ e`. In Lean `Γ` is multiplicative: `v(ϖ)` is `vϖ = finiteValue ϖ`, `m v(ϖ)` is `vϖ ^ m`,
and `δ = (r/s) v(ϖ)` is the element `δ` with `δ ^ s = vϖ ^ r` (`Γ` is divisible and torsion-free).

1. For `γ = m v(ϖ)`: `sp(𝐨_γ √u⁻¹) = q_L^{-1/2 - m e}`, `sp(𝐜_γ √u⁻¹) = q_L^{1/2 - m e}`,
   `sp(𝐚_γ √u⁻¹) = (q_L - 1) q_L^{-1/2 - m e}`, `sp([γ]_0) = q_L^{-m e}`; in particular
   `sp(𝐪) = q_L^{1/2}` and `sp(𝐜₀ 𝐨₀⁻¹) = q_L` (`proposition_3_2_1`).
2. For `δ = (r/s) v(ϖ)`, `s ≥ 1`: the discs `𝐨_δ`, `𝐜_δ` are objects over `𝕊_ϖ` (`δ` is named over
   `𝕊_ϖ`, `gammaNamed_ratRadius`); `sp(𝐨_δ √u⁻¹) = q_L^{-1/2 - ⌊r e / s⌋}`,
   `sp(𝐜_δ √u⁻¹) = q_L^{1/2 - ⌈r e / s⌉}`; `𝐨_δ √u⁻¹` and `𝐜_δ √u⁻¹` are units of `KRC`, and
   `sp(𝐜_δ 𝐨_δ⁻¹)` is `q_L` if `s ∣ r e` and `1` otherwise (`proposition_3_2_2`); for
   `δ = -v(ϖ)/2` it is `1` if `e` is odd and `q_L` if `e` is even.
3. The residue sets: `Section3.Residue`.

The radii of the discs are named over the base by real parameters (`Bounded.GammaNamed`), as
Fourier-ACVF's objects require.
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

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

/-- `e_L = v_L(ϖ_L)`. -/
def eL (L : PointedLocalField) : ℤ := ordZ L.carrier L.point

/-- The germ of `L ↦ q_L ^ t` for a real exponent `t` depending on `L`. -/
def qGerm (t : PointedLocalField → ℝ) : Filter.Germ largeP ℝ :=
  ↑(fun L : PointedLocalField => ((L.q : ℕ) : ℝ) ^ t L)

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)
  (ϖv : VF M) (hϖv : ϖv.val = ϖ) (hϖ0 : ϖv ≠ 0)

/-- `v(ϖ) ∈ Γ`. -/
def vϖ : Gamma M := finiteValue ϖv hϖ0

include hU hS hϖv in
/-- `m v(ϖ)` is named over `𝕊_ϖ`. -/
theorem gammaNamed_zpow (m : ℤ) :
    Bounded.GammaNamed (S.base : Set M) (vϖ ϖv hϖ0 ^ m) := by
  have _ := (inferInstance : CharZero (VF M))
  have _ := hU
  exact gammaNamed_ratRadius_aux hc ϖ S hS ϖv hϖv hϖ0 m 1 le_rfl (vϖ ϖv hϖ0 ^ m) (zpow_one _)

include hU hS hϖv in
/-- **The radii of Proposition 3.2 (2)**: `δ = (r/s) v(ϖ)` (`δ ^ s = v(ϖ) ^ r`, `s ≥ 1`) is named over
`𝕊_ϖ`, so that `𝔬(0, δ)` and `𝔠(0, δ)` with the form `0` are objects of `μVF^⋄[1]` over `𝕊_ϖ`. -/
theorem gammaNamed_ratRadius (r : ℤ) (s : ℕ) (hs : 1 ≤ s) (δ : Gamma M)
    (hδ : δ ^ (s : ℤ) = vϖ ϖv hϖ0 ^ r) :
    Bounded.GammaNamed (S.base : Set M) δ := by
  have _ := (inferInstance : CharZero (VF M))
  have _ := hU
  exact gammaNamed_ratRadius_aux hc ϖ S hS ϖv hϖv hϖ0 r s hs δ hδ

private theorem toReal_q_zpow (L : PointedLocalField) (n : ℤ) :
    ((L.q : ℝ≥0∞) ^ n).toReal = ((L.q : ℕ) : ℝ) ^ (n : ℝ) := by
  cases n with
  | ofNat k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast,
        Int.cast_natCast, Real.rpow_natCast]
  | negSucc k =>
      rw [zpow_negSucc, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
        Int.cast_negSucc, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]

private theorem qInvSqrt_mul_q_zpow (L : PointedLocalField) (n : ℤ) :
    qInvSqrt L.carrier ^ 1 * ((L.q : ℝ≥0∞) ^ n).toReal =
      ((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + (n : ℝ)) := by
  have hqpos : (0 : ℝ) < (L.q : ℕ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  rw [pow_one, toReal_q_zpow, qInvSqrt]
  exact (Real.rpow_add hqpos _ _).symm

include hϖv in
private theorem sp_openDisc_rat (r : ℤ) (s : ℕ) (hs : 1 ≤ s) (δ : Gamma M)
    (hδ : δ ^ (s : ℤ) = vϖ ϖv hϖ0 ^ r) (hδN : Bounded.GammaNamed (S.base : Set M) δ) :
    sp hc ϖ hU S hS hhens
        (Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M)
          (Bounded.oD hc (ModelValueGroup M) hδN)) =
      qGerm (fun L => -1 / 2 - (⌊(r * eL L : ℚ) / s⌋ : ℝ)) := by
  refine (sp_cls hc ϖ hU S hS hhens (Bounded.openDiscObject hc hδN) (codeOpenDisc r s)
    (codeOpenDisc_isQF r s)
    (codeOpenDisc_realizes hc ϖ S ϖv hϖv hϖ0 r s hs δ hδ hδN)).2.trans ?_
  apply congrArg (fun f : PointedLocalField → ℝ => (f : Filter.Germ largeP ℝ))
  funext L
  rw [codeOpenDisc_volL L r s hs, qInvSqrt_mul_q_zpow]
  congr 1
  dsimp only [eL]
  push_cast
  ring

include hϖv in
private theorem sp_closedDisc_rat (r : ℤ) (s : ℕ) (hs : 1 ≤ s) (δ : Gamma M)
    (hδ : δ ^ (s : ℤ) = vϖ ϖv hϖ0 ^ r) (hδN : Bounded.GammaNamed (S.base : Set M) δ) :
    sp hc ϖ hU S hS hhens
        (Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M)
          (Bounded.cD hc (ModelValueGroup M) hδN)) =
      qGerm (fun L => 1 / 2 - (⌈(r * eL L : ℚ) / s⌉ : ℝ)) := by
  refine (sp_cls hc ϖ hU S hS hhens (Bounded.closedDiscObject hc hδN) (codeClosedDisc r s)
    (codeClosedDisc_isQF r s)
    (codeClosedDisc_realizes hc ϖ S ϖv hϖv hϖ0 r s hs δ hδ hδN)).2.trans ?_
  apply congrArg (fun f : PointedLocalField → ℝ => (f : Filter.Germ largeP ℝ))
  funext L
  rw [codeClosedDisc_volL L r s hs, qInvSqrt_mul_q_zpow]
  congr 1
  dsimp only [eL]
  push_cast
  ring

/-- **Proposition 3.2 (1).** For `γ = m v(ϖ)`: `sp(𝐨_γ √u⁻¹) = q_L^{-1/2 - m e}`,
`sp(𝐜_γ √u⁻¹) = q_L^{1/2 - m e}`, `sp(𝐚_γ √u⁻¹) = (q_L - 1) q_L^{-1/2 - m e}`,
`sp([γ]_0) = q_L^{-m e}`. -/
theorem proposition_3_2_1_values (m : ℤ) :
    let hγ := gammaNamed_zpow hc ϖ hU S hS ϖv hϖv hϖ0 m
    let sp' := sp hc ϖ hU S hS hhens
    let toK := Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M)
    sp' (toK (Bounded.oD hc (ModelValueGroup M) hγ)) =
        qGerm (fun L => -1 / 2 - (m * eL L : ℝ)) ∧
      sp' (toK (Bounded.cD hc (ModelValueGroup M) hγ)) =
        qGerm (fun L => 1 / 2 - (m * eL L : ℝ)) ∧
      sp' (toK (Bounded.aD hc (ModelValueGroup M) hγ)) =
        ↑(fun L : PointedLocalField => (((L.q : ℕ) : ℝ) - 1) *
          ((L.q : ℕ) : ℝ) ^ (-1 / 2 - (m * eL L : ℝ))) ∧
      sp' (toK (Bounded.jD hc hγ (ModelValueGroup M))) = qGerm (fun L => -(m * eL L : ℝ)) := by
  intro hγ sp' toK
  have ho : sp' (toK (Bounded.oD hc (ModelValueGroup M) hγ)) =
      qGerm (fun L => -1 / 2 - (m * eL L : ℝ)) := by
    refine (sp_openDisc_rat hc ϖ hU S hS hhens ϖv hϖv hϖ0 m 1 le_rfl
      (vϖ ϖv hϖ0 ^ m) (zpow_one _) hγ).trans ?_
    apply congrArg (fun f : PointedLocalField → ℝ => (f : Filter.Germ largeP ℝ))
    funext L
    congr 1
    have hfl : ⌊(m * eL L : ℚ) / (1 : ℕ)⌋ = m * eL L := by
      rw [Nat.cast_one, div_one, ← Int.cast_mul, Int.floor_intCast]
    dsimp only
    rw [hfl]
    push_cast
    ring
  have hcD : sp' (toK (Bounded.cD hc (ModelValueGroup M) hγ)) =
      qGerm (fun L => 1 / 2 - (m * eL L : ℝ)) := by
    refine (sp_closedDisc_rat hc ϖ hU S hS hhens ϖv hϖv hϖ0 m 1 le_rfl
      (vϖ ϖv hϖ0 ^ m) (zpow_one _) hγ).trans ?_
    apply congrArg (fun f : PointedLocalField → ℝ => (f : Filter.Germ largeP ℝ))
    funext L
    congr 1
    have hcl : ⌈(m * eL L : ℚ) / (1 : ℕ)⌉ = m * eL L := by
      rw [Nat.cast_one, div_one, ← Int.cast_mul, Int.ceil_intCast]
    dsimp only
    rw [hcl]
    push_cast
    ring
  have ha : sp' (toK (Bounded.aD hc (ModelValueGroup M) hγ)) =
      ↑(fun L : PointedLocalField => (((L.q : ℕ) : ℝ) - 1) *
        ((L.q : ℕ) : ℝ) ^ (-1 / 2 - (m * eL L : ℝ))) := by
    have hsub : Bounded.aD hc (ModelValueGroup M) hγ =
        Bounded.cD hc (ModelValueGroup M) hγ - Bounded.oD hc (ModelValueGroup M) hγ :=
      eq_sub_of_add_eq' (Bounded.cD_eq hc (ModelValueGroup M) hγ).symm
    rw [hsub, map_sub, map_sub, hcD, ho]
    apply congrArg (fun f : PointedLocalField → ℝ => (f : Filter.Germ largeP ℝ))
    funext L
    have hqpos : (0 : ℝ) < (L.q : ℕ) := by
      exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
    have hmul : ((L.q : ℕ) : ℝ) * ((L.q : ℕ) : ℝ) ^ (-1 / 2 - (m * eL L : ℝ)) =
        ((L.q : ℕ) : ℝ) ^ (1 / 2 - (m * eL L : ℝ)) := by
      calc ((L.q : ℕ) : ℝ) * ((L.q : ℕ) : ℝ) ^ (-1 / 2 - (m * eL L : ℝ))
          = ((L.q : ℕ) : ℝ) ^ (1 : ℝ) * ((L.q : ℕ) : ℝ) ^ (-1 / 2 - (m * eL L : ℝ)) := by
              rw [Real.rpow_one]
        _ = ((L.q : ℕ) : ℝ) ^ (1 + (-1 / 2 - (m * eL L : ℝ))) := (Real.rpow_add hqpos _ _).symm
        _ = ((L.q : ℕ) : ℝ) ^ (1 / 2 - (m * eL L : ℝ)) := by congr 1; ring
    rw [sub_mul, one_mul, hmul]
  have hj : sp' (toK (Bounded.jD hc hγ (ModelValueGroup M))) =
      qGerm (fun L => -(m * eL L : ℝ)) := by
    refine (sp_cls hc ϖ hU S hS hhens (Bounded.ptObj hc hγ) (codePtZPow m)
      (codePtZPow_isQF m) (codePtZPow_realizes hc ϖ S ϖv hϖv hϖ0 m hγ)).2.trans ?_
    apply congrArg (fun f : PointedLocalField → ℝ => (f : Filter.Germ largeP ℝ))
    funext L
    rw [pow_zero, one_mul, codePtZPow_volL L m, toReal_q_zpow]
    congr 1
    dsimp only [eL]
    push_cast
    ring
  exact ⟨ho, hcD, ha, hj⟩

/-- The unit `𝐨₀ √u⁻¹ = 𝐪⁻¹` of `KRC`. -/
def qInvUnit : (KRC hc (S.base : Set M))ˣ where
  val := Bounded.qInvD hc (ModelValueGroup M) (S.base : Set M)
  inv := Bounded.qD hc (ModelValueGroup M) (S.base : Set M)
  val_inv := by rw [mul_comm]; exact Bounded.qD_mul_qInvD _ _ _
  inv_val := Bounded.qD_mul_qInvD _ _ _

/-- **Proposition 3.2 (1)**, the two particular values: `sp(𝐪) = q_L^{1/2}` and
`sp(𝐜₀ 𝐨₀⁻¹) = q_L`. -/
theorem proposition_3_2_1_q :
    sp hc ϖ hU S hS hhens (Bounded.qD hc (ModelValueGroup M) (S.base : Set M)) =
        qGerm (fun _ => 1 / 2) ∧
      sp hc ϖ hU S hS hhens (Bounded.qD hc (ModelValueGroup M) (S.base : Set M) *
        ↑(qInvUnit hc S)⁻¹) = qGerm (fun _ => 1) := by
  have hO_real : codeO.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc
        (Bounded.closedDiscObject hc (Bounded.gammaNamed_one hc (S.base : Set M)))) := by
    have h := codeO_realizes hc S ϖ
    exact ⟨rfl, h.dom, fun _ => ⟨Fin.elim0, fun j => j.elim0,
      (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩
  have hO_vol (L : PointedLocalField) : codeO.volL L Fin.elim0 Fin.elim0 = (L.q : ℝ≥0∞) := by
    have h := codeOM_volL L
    rw [volL_prod codeO codeM codeO_isQF codeM_isQF, codeM_volL, mul_one] at h
    exact h
  have hqD : sp hc ϖ hU S hS hhens (Bounded.qD hc (ModelValueGroup M) (S.base : Set M)) =
      qGerm (fun _ => 1 / 2) := by
    refine (sp_cls hc ϖ hU S hS hhens
      (Bounded.closedDiscObject hc (Bounded.gammaNamed_one hc (S.base : Set M)))
      codeO codeO_isQF hO_real).2.trans ?_
    apply congrArg (fun f : PointedLocalField → ℝ => (f : Filter.Germ largeP ℝ))
    funext L
    have hqpos : (0 : ℝ) < (L.q : ℕ) := by
      exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
    rw [pow_one, hO_vol L, ENNReal.toReal_natCast, qInvSqrt]
    change ((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((L.q : ℕ) : ℝ) = ((L.q : ℕ) : ℝ) ^ (1 / 2 : ℝ)
    calc ((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((L.q : ℕ) : ℝ)
        = ((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((L.q : ℕ) : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hqpos _ _).symm
      _ = ((L.q : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by norm_num
  refine ⟨hqD, ?_⟩
  rw [map_mul]
  change sp hc ϖ hU S hS hhens (Bounded.qD hc (ModelValueGroup M) (S.base : Set M)) *
      sp hc ϖ hU S hS hhens (Bounded.qD hc (ModelValueGroup M) (S.base : Set M)) = _
  rw [hqD]
  apply congrArg (fun f : PointedLocalField → ℝ => (f : Filter.Germ largeP ℝ))
  funext L
  have hqpos : (0 : ℝ) < (L.q : ℕ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  change ((L.q : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((L.q : ℕ) : ℝ) ^ (1 / 2 : ℝ) =
      ((L.q : ℕ) : ℝ) ^ (1 : ℝ)
  rw [← Real.rpow_add hqpos]
  norm_num

/-- **Proposition 3.2 (2).** For `δ = (r/s) v(ϖ)` with `s ≥ 1`: the values of `sp` on `𝐨_δ √u⁻¹` and
`𝐜_δ √u⁻¹`; both are units of `KRC`; and `sp(𝐜_δ 𝐨_δ⁻¹)` is `q_L` if `s ∣ r e` and `1` otherwise. -/
theorem proposition_3_2_2 (r : ℤ) (s : ℕ) (hs : 1 ≤ s) (δ : Gamma M)
    (hδ : δ ^ (s : ℤ) = vϖ ϖv hϖ0 ^ r) :
    let hδN := gammaNamed_ratRadius hc ϖ hU S hS ϖv hϖv hϖ0 r s hs δ hδ
    let sp' := sp hc ϖ hU S hS hhens
    let toK := Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M)
    sp' (toK (Bounded.oD hc (ModelValueGroup M) hδN)) =
        qGerm (fun L => -1 / 2 - (⌊(r * eL L : ℚ) / s⌋ : ℝ)) ∧
      sp' (toK (Bounded.cD hc (ModelValueGroup M) hδN)) =
        qGerm (fun L => 1 / 2 - (⌈(r * eL L : ℚ) / s⌉ : ℝ)) ∧
      ∃ (ho : IsUnit (toK (Bounded.oD hc (ModelValueGroup M) hδN)))
        (_ : IsUnit (toK (Bounded.cD hc (ModelValueGroup M) hδN))),
        sp' (toK (Bounded.cD hc (ModelValueGroup M) hδN) * ↑ho.unit⁻¹) =
          ↑(fun L : PointedLocalField =>
            if (s : ℤ) ∣ r * eL L then ((L.q : ℕ) : ℝ) else 1) := by
  intro hδN sp' toK
  have ho_sp : sp' (toK (Bounded.oD hc (ModelValueGroup M) hδN)) =
      qGerm (fun L => -1 / 2 - (⌊(r * eL L : ℚ) / s⌋ : ℝ)) :=
    sp_openDisc_rat hc ϖ hU S hS hhens ϖv hϖv hϖ0 r s hs δ hδ hδN
  have hc_sp : sp' (toK (Bounded.cD hc (ModelValueGroup M) hδN)) =
      qGerm (fun L => 1 / 2 - (⌈(r * eL L : ℚ) / s⌉ : ℝ)) :=
    sp_closedDisc_rat hc ϖ hU S hS hhens ϖv hϖv hϖ0 r s hs δ hδ hδN
  have hδInvEq : (δ⁻¹) ^ (s : ℤ) = vϖ ϖv hϖ0 ^ (-r) := by
    rw [inv_zpow, hδ, zpow_neg]
  have hδInvN : Bounded.GammaNamed (S.base : Set M) δ⁻¹ :=
    gammaNamed_ratRadius hc ϖ hU S hS ϖv hϖv hϖ0 (-r) s hs δ⁻¹ hδInvEq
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
  let f : PointedLocalField → ℝ := fun L => ((L.q : ℕ) : ℝ) ^ (-1 / 2 - (⌊(r * eL L : ℚ) / s⌋ : ℝ))
  let g : PointedLocalField → ℝ := fun L => ((L.q : ℕ) : ℝ) ^ (1 / 2 - (⌈(r * eL L : ℚ) / s⌉ : ℝ))
  have ho_sp' : sp' (toK (Bounded.oD hc (ModelValueGroup M) hδN)) = (f : Filter.Germ largeP ℝ) :=
    ho_sp
  have hf_inv : (f : Filter.Germ largeP ℝ) * ((fun L => (f L)⁻¹) : Filter.Germ largeP ℝ) = 1 := by
    have hfun : (fun L : PointedLocalField => f L * (f L)⁻¹) = fun _ => (1 : ℝ) := by
      funext L
      have hqpos : (0 : ℝ) < (L.q : ℕ) := by
        exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
      exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hqpos _).ne'
    exact congrArg (fun h : PointedLocalField → ℝ => (h : Filter.Germ largeP ℝ)) hfun
  have hsp_inv : sp' (toK (Bounded.oD hc (ModelValueGroup M) hδN)) * sp' (↑ho.unit⁻¹) = 1 := by
    rw [← map_mul]
    have hmul : toK (Bounded.oD hc (ModelValueGroup M) hδN) * ↑ho.unit⁻¹ = 1 :=
      (congrArg (fun x => x * (↑ho.unit⁻¹ : KRC hc (S.base : Set M))) ho.unit_spec.symm).trans
        ho.unit.val_inv
    rw [hmul, map_one]
  have hinv_eq : sp' (↑ho.unit⁻¹) = ((fun L => (f L)⁻¹) : Filter.Germ largeP ℝ) := by
    calc sp' (↑ho.unit⁻¹)
        = sp' (↑ho.unit⁻¹) * ((f : Filter.Germ largeP ℝ) *
            ((fun L => (f L)⁻¹) : Filter.Germ largeP ℝ)) := by rw [hf_inv, mul_one]
      _ = ((f : Filter.Germ largeP ℝ) * sp' (↑ho.unit⁻¹)) *
            ((fun L => (f L)⁻¹) : Filter.Germ largeP ℝ) := by ring
      _ = ((fun L => (f L)⁻¹) : Filter.Germ largeP ℝ) := by
            rw [← ho_sp', hsp_inv, one_mul]
  rw [map_mul, hc_sp, hinv_eq]
  apply congrArg (fun h : PointedLocalField → ℝ => (h : Filter.Germ largeP ℝ))
  funext L
  change g L * (f L)⁻¹ = if (s : ℤ) ∣ r * eL L then ((L.q : ℕ) : ℝ) else 1
  have hqpos : (0 : ℝ) < (L.q : ℕ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hs).ne'
  let a : ℚ := (r * eL L : ℚ) / s
  have hdiv : g L * (f L)⁻¹ = ((L.q : ℕ) : ℝ) ^ (1 + (⌊a⌋ : ℝ) - (⌈a⌉ : ℝ)) := by
    dsimp only [g, f, a]
    rw [← div_eq_mul_inv, ← Real.rpow_sub hqpos]
    congr 1
    ring
  rw [hdiv]
  split_ifs with hdvd
  · obtain ⟨k, hk⟩ := hdvd
    have ha : a = (k : ℚ) := by
      dsimp only [a]
      rw [div_eq_iff hs0]
      exact_mod_cast (show r * eL L = k * (s : ℤ) by rw [hk, mul_comm])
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
          have hmul : (r * eL L : ℚ) = (⌊a⌋ : ℚ) * (s : ℚ) := (div_eq_iff hs0).mp heq
          have hmul' : r * eL L = ⌊a⌋ * (s : ℤ) := by exact_mod_cast hmul
          rw [hmul', mul_comm]
        have hlt : (⌊a⌋ : ℚ) < (⌈a⌉ : ℚ) :=
          lt_of_lt_of_le (lt_of_le_of_ne (Int.floor_le a) hne.symm) (Int.le_ceil a)
        have hltZ : ⌊a⌋ < ⌈a⌉ := Int.cast_lt.mp hlt
        omega
    rw [hce]
    push_cast
    have hexp : (1 : ℝ) + (⌊a⌋ : ℝ) - ((⌊a⌋ : ℝ) + 1) = 0 := by ring
    rw [hexp, Real.rpow_zero]

end Pointed

end SpecializingHK.PaperIII.Section3
