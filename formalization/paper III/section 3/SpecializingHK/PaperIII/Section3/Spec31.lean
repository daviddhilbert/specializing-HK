import SpecializingHK.PaperIII.Section3.Local

/-!
# Paper III, Proposition 3.1: the specialization of `KRC`

Over the base `𝕊_ϖ` (a `PaperBase` `S` with `S.base = dcl(ϖ)`, henselian), the ring homomorphism
`vol^◇ : K^⋄ → ℝ^𝔏/𝔉` of Corollary I.5.7 (`diamondVol`), composed with the comparison `toKVF` of
Fourier-ACVF's presentation of `K^⋄` with diamond-integral's, is twisted by `q_L^{-1/2}` in each
degree (`twist`: `[𝐗] ↦ q_L^{-k/2} vol_L(𝐗)` for `𝐗` of degree `k`). The twist sends `u = 𝐜₀ 𝐨₀` to
`1`, since `vol_L(𝒪_L × 𝔪_L) = q_L`, so it factors through `KRC = K^⋄ ⧸ (u - 1)`: this is `sp`.

* `sp_cls`: `sp([𝐗] √u⁻ᵏ) = (q_L^{-k/2} vol_L(𝐗))_L` for every object `𝐗 = (X, ω)` of `μVF^⋄[k]`
  over `𝕊_ϖ` and every parameter-free quantifier-free code `c` of `𝐗` (Convention I.4.2);
* `sp_cls_dx`: the same value written with `dx`, `(∫_{X(L)} q_L^{-ω} dx)_L` (`VFCode.volDx`);
* `sp_unique`: uniqueness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

/-! ### `vol_L` with `dx` -/

namespace VFCodeDx

variable {p q k : ℕ} (A : VFCode p q k) (L : PointedLocalField)

/-- `∫_{A_b(L)} q_L^{-ω} dx = Σ_{t} ∫_{(A_b)_t(L)} q_L^{-ω(x, t)} dx`, with `dx = q_L^{-1/2} μ_L` on `L^k`. -/
noncomputable def volDx (b : Fin p → L.carrier) (c : Fin q → L.RV) : ℝ≥0∞ :=
  ∑' t : Fin A.m → L.RV,
    ∫⁻ x in A.fibreL L b c t, qpowQ L.carrier (A.formL L b c x t) ∂(dxMeasure L.carrier k)

/-- `∫_{A_b(L)} q_L^{-ω} dx = q_L^{-k/2} vol_L(A_b)`. -/
theorem volDx_eq (b : Fin p → L.carrier) (c : Fin q → L.RV) :
    volDx A L b c = ENNReal.ofReal (qInvSqrt L.carrier ^ k) * A.volL L b c := by
  unfold volDx VFCode.volL dxMeasure
  simp_rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ENNReal.tsum_mul_left]

end VFCodeDx

/-! ### The twist of `vol^◇` -/

/-- The germ `(q_L^{-1/2})_L` in `ℝ^𝔏/𝔉`. -/
def qHalfInv : Filter.Germ largeP ℝ :=
  ↑(fun L : PointedLocalField => qInvSqrt L.carrier)

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

/-- Fourier-ACVF's presentation of `K^⋄` mapped to diamond-integral's (`Bounded.toKVF`: the same
generators, isomorphic units). -/
abbrev toDiamond :
    KD hc (S.base : Set M) →+* Theorem726.KVF (ModelValueGroup M) S.model00 hc S.uncountable
      S.saturated modelValued_compatible S.base S.small S.nontrivialDefinableGamma :=
  Bounded.toKVF (ModelValueGroup M) S.model00 hc S.uncountable S.saturated modelValued_compatible
    S.base S.small S.nontrivialDefinableGamma

/-- `vol^◇` of Corollary I.5.7 on Fourier-ACVF's presentation of `K^⋄_{𝕊_ϖ}`. -/
def volD : KD hc (S.base : Set M) →+* Filter.Germ largeP ℝ :=
  (diamondVol hc modelValued_compatible ϖ hU S hS hhens).comp (toDiamond hc S)

/-- The value law of `vol^◇` on the class of an object, for any parameter-free quantifier-free code. -/
theorem volD_cls {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 0 0 k)
    (hcq : c.IsQF)
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    (∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤) ∧
      volD hc ϖ hU S hS hhens (Bounded.cls hc X) =
        ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
          PointedLocalField → ℝ) : Filter.Germ largeP ℝ) := by
  have h := diamondVol_spec hc modelValued_compatible ϖ hU S hS hhens X c hcq hcX
  refine ⟨h.1, ?_⟩
  show diamondVol hc modelValued_compatible ϖ hU S hS hhens (toDiamond hc S (Bounded.cls hc X)) = _
  rw [toDiamond, Bounded.toKVF_cls]
  exact h.2

/-- The twist of `vol^◇`, as an invariant of the presentation of `K^⋄`: `[𝐗] ↦ q_L^{-k/2} vol^◇([𝐗])`
for `𝐗` of degree `k`. -/
def twistInvariant :
    DiamondRing.RingInvariant (ModelValueGroup M) hc (Bounded.pointObject hc (S.base : Set M))
      (Filter.Germ largeP ℝ) where
  value k X := qHalfInv ^ k * volD hc ϖ hU S hS hhens (Bounded.cls hc X)
  unit := by
    show qHalfInv ^ 0 * volD hc ϖ hU S hS hhens (Bounded.cls hc _) = 1
    have h1 : Bounded.cls hc (Bounded.pointObject hc (S.base : Set M)) =
        (1 : KD hc (S.base : Set M)) := DiamondRing.ringClass_one _ hc _
    rw [pow_zero, one_mul, h1, map_one]
  product k l A B := by
    show qHalfInv ^ (k + l) * volD hc ϖ hU S hS hhens (Bounded.cls hc _) =
      (qHalfInv ^ k * volD hc ϖ hU S hS hhens (Bounded.cls hc A)) *
        (qHalfInv ^ l * volD hc ϖ hU S hS hhens (Bounded.cls hc B))
    have h1 : Bounded.cls hc (DiamondProduct.VFObject.product hc A B) =
        Bounded.cls hc A * Bounded.cls hc B := DiamondRing.ringClass_product _ hc _ A B
    rw [h1, map_mul, pow_add]
    ring
  iso k A B h := by
    show qHalfInv ^ k * volD hc ϖ hU S hS hhens (Bounded.cls hc A) =
      qHalfInv ^ k * volD hc ϖ hU S hS hhens (Bounded.cls hc B)
    have h1 : Bounded.cls hc A = Bounded.cls hc B := DiamondRing.ringClass_iso _ hc _ h
    rw [h1]
  empty k := by
    show qHalfInv ^ k * volD hc ϖ hU S hS hhens (Bounded.cls hc _) = 0
    have h1 : Bounded.cls hc (DiamondGrothendieck.emptyObject (S := (S.base : Set M)) hc k) =
        (0 : KD hc (S.base : Set M)) := DiamondRing.ringClass_empty _ hc _ k
    rw [h1, map_zero, mul_zero]
  scissor k U X hX hP := by
    show qHalfInv ^ k * volD hc ϖ hU S hS hhens (Bounded.cls hc _) +
        qHalfInv ^ k * volD hc ϖ hU S hS hhens (Bounded.cls hc _) =
      qHalfInv ^ k * volD hc ϖ hU S hS hhens (Bounded.cls hc U)
    have h1 := DiamondRing.ringClass_scissor (ModelValueGroup M) hc
      (Bounded.pointObject hc (S.base : Set M)) U X hX hP
    rw [← mul_add, ← map_add]
    exact congrArg (fun z => qHalfInv ^ k * volD hc ϖ hU S hS hhens z) h1

/-- **The twist** `K^⋄_{𝕊_ϖ} → ℝ^𝔏/𝔉`, `[𝐗] ↦ q_L^{-k/2} vol^◇([𝐗])`. -/
def twist : KD hc (S.base : Set M) →+* Filter.Germ largeP ℝ :=
  DiamondRing.lift (twistInvariant hc ϖ hU S hS hhens)

theorem twist_cls {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k) :
    twist hc ϖ hU S hS hhens (Bounded.cls hc X) =
      qHalfInv ^ k * volD hc ϖ hU S hS hhens (Bounded.cls hc X) :=
  DiamondRing.lift_ringClass _ X

/-- **The twist sends `u = 𝐜₀ 𝐨₀` to `1`**: `vol_L(𝒪_L × 𝔪_L) = q_L`. -/
theorem twist_u :
    twist hc ϖ hU S hS hhens (Bounded.uD hc (ModelValueGroup M) (S.base : Set M)) = 1 := by
  have hO_real : codeO.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc
        (Bounded.closedDiscObject hc (Bounded.gammaNamed_one hc (S.base : Set M)))) := by
    have h := codeO_realizes hc S ϖ
    exact ⟨rfl, h.dom, fun _ => ⟨Fin.elim0, fun j => j.elim0,
      (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩
  have hM_real : codeM.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc
        (Bounded.openDiscObject hc (Bounded.gammaNamed_one hc (S.base : Set M)))) := by
    have h := codeM_realizes hc S ϖ
    exact ⟨rfl, h.dom, fun _ => ⟨Fin.elim0, fun j => j.elim0,
      (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩
  have hO_vol (L : PointedLocalField) : codeO.volL L Fin.elim0 Fin.elim0 = (L.q : ℝ≥0∞) := by
    have h := codeOM_volL L
    rw [volL_prod codeO codeM codeO_isQF codeM_isQF, codeM_volL, mul_one] at h
    exact h
  have hc0 : volD hc ϖ hU S hS hhens (Bounded.c0 hc (ModelValueGroup M) (S.base : Set M)) =
      ((fun L : PointedLocalField => (codeO.volL L Fin.elim0 Fin.elim0).toReal :
        PointedLocalField → ℝ) : Filter.Germ largeP ℝ) :=
    (volD_cls hc ϖ hU S hS hhens _ codeO codeO_isQF hO_real).2
  have ho0 : volD hc ϖ hU S hS hhens (Bounded.o0 hc (ModelValueGroup M) (S.base : Set M)) =
      ((fun L : PointedLocalField => (codeM.volL L Fin.elim0 Fin.elim0).toReal :
        PointedLocalField → ℝ) : Filter.Germ largeP ℝ) :=
    (volD_cls hc ϖ hU S hS hhens _ codeM codeM_isQF hM_real).2
  rw [Bounded.uD, map_mul]
  change twist hc ϖ hU S hS hhens (Bounded.cls hc _) *
      twist hc ϖ hU S hS hhens (Bounded.cls hc _) = 1
  rw [twist_cls, twist_cls]
  change (qHalfInv ^ 1 * volD hc ϖ hU S hS hhens (Bounded.c0 hc (ModelValueGroup M) _)) *
      (qHalfInv ^ 1 * volD hc ϖ hU S hS hhens (Bounded.o0 hc (ModelValueGroup M) _)) = 1
  rw [hc0, ho0]
  have hfun : (fun L : PointedLocalField =>
      (qInvSqrt L.carrier ^ 1 * (codeO.volL L Fin.elim0 Fin.elim0).toReal) *
        (qInvSqrt L.carrier ^ 1 * (codeM.volL L Fin.elim0 Fin.elim0).toReal)) =
      fun _ => (1 : ℝ) := by
    funext L
    rw [hO_vol L, codeM_volL, pow_one, ENNReal.toReal_natCast, ENNReal.toReal_one, mul_one]
    have hqpos : (0 : ℝ) < (L.q : ℕ) := by
      exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
    calc qInvSqrt L.carrier * (L.q : ℝ) * qInvSqrt L.carrier
        = ((L.q : ℝ) ^ (-(1 / 2 : ℝ)) * (L.q : ℝ) ^ (-(1 / 2 : ℝ))) * (L.q : ℝ) := by
          unfold qInvSqrt PointedLocalField.q; ring
      _ = (L.q : ℝ) ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) * (L.q : ℝ) := by
          rw [← Real.rpow_add hqpos]
      _ = (L.q : ℝ) ^ (-1 : ℝ) * (L.q : ℝ) := by norm_num
      _ = (L.q : ℝ)⁻¹ * (L.q : ℝ) := by rw [Real.rpow_neg_one]
      _ = 1 := inv_mul_cancel₀ hqpos.ne'
  exact congrArg (fun f : PointedLocalField → ℝ => (f : Filter.Germ largeP ℝ)) hfun

/-- **`sp : KRC_{𝕊_ϖ} → ℝ^𝔏/𝔉`** (Proposition 3.1). -/
def sp : KRC hc (S.base : Set M) →+* Filter.Germ largeP ℝ :=
  Bounded.Dehom.lift _ (twist hc ϖ hU S hS hhens) (twist_u hc ϖ hU S hS hhens)

/-- **Proposition 3.1, the value**: `sp([𝐗] √u⁻ᵏ) = (q_L^{-k/2} vol_L(𝐗))_L` for every object `𝐗` of
`μVF^⋄[k]` over `𝕊_ϖ`, with `vol_L(𝐗)` read through any parameter-free quantifier-free code of `𝐗`
(finite for `p_L` large). -/
theorem sp_cls {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 0 0 k)
    (hcq : c.IsQF)
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    (∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤) ∧
      sp hc ϖ hU S hS hhens (Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc X)) =
        ((fun L : PointedLocalField =>
          qInvSqrt L.carrier ^ k * (c.volL L Fin.elim0 Fin.elim0).toReal :
          PointedLocalField → ℝ) : Filter.Germ largeP ℝ) := by
  obtain ⟨hfin, hval⟩ := volD_cls hc ϖ hU S hS hhens X c hcq hcX
  refine ⟨hfin, ?_⟩
  change twist hc ϖ hU S hS hhens (Bounded.cls hc X) = _
  rw [twist_cls, hval]
  rfl

/-- **Proposition 3.1, the value written with `dx`**: `sp([𝐗] √u⁻ᵏ) = (∫_{X(L)} q_L^{-ω} dx)_L`. -/
theorem sp_cls_dx {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 0 0 k)
    (hcq : c.IsQF)
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    sp hc ϖ hU S hS hhens (Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc X)) =
      ((fun L : PointedLocalField => (VFCodeDx.volDx c L Fin.elim0 Fin.elim0).toReal :
        PointedLocalField → ℝ) : Filter.Germ largeP ℝ) := by
  refine (sp_cls hc ϖ hU S hS hhens X c hcq hcX).2.trans ?_
  have hfun : (fun L : PointedLocalField =>
      qInvSqrt L.carrier ^ k * (c.volL L Fin.elim0 Fin.elim0).toReal) =
      fun L : PointedLocalField => (VFCodeDx.volDx c L Fin.elim0 Fin.elim0).toReal := by
    funext L
    rw [VFCodeDx.volDx_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal]
    exact pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  exact congrArg (fun f : PointedLocalField → ℝ => (f : Filter.Germ largeP ℝ)) hfun

/-- **Proposition 3.1, uniqueness**: a ring homomorphism `KRC_{𝕊_ϖ} → ℝ^𝔏/𝔉` with these values is
`sp`. -/
theorem sp_unique (g : KRC hc (S.base : Set M) →+* Filter.Germ largeP ℝ)
    (hg : ∀ {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 0 0 k),
      c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
        (Corollary727.forgetMVF S.toGammaGroundContext hc X) →
      g (Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc X)) =
        ((fun L : PointedLocalField =>
          qInvSqrt L.carrier ^ k * (c.volL L Fin.elim0 Fin.elim0).toReal :
          PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) :
    g = sp hc ϖ hU S hS hhens := by
  have hcomp : g.comp (Bounded.toKRC hc (ModelValueGroup M) _) =
      (sp hc ϖ hU S hS hhens).comp (Bounded.toKRC hc (ModelValueGroup M) _) := by
    refine DiamondRing.hom_ext (fun k X => ?_)
    obtain ⟨c, hcq, hcX⟩ := exists_vfCode_paramFree hc ϖ hU S hS
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)
    exact (hg X c hcq hcX).trans (sp_cls hc ϖ hU S hS hhens X c hcq hcX).2.symm
  exact Ideal.Quotient.ringHom_ext hcomp

end Pointed

end SpecializingHK.PaperIII.Section3
