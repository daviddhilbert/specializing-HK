import SpecializingHK.PaperI.Section4.Germs

/-!
# Paper I, Corollary 4.17 from the primitive pointed setting

Over a sufficiently saturated canonical ambient model `𝕌 ⊨ ACVF(0,0)` with a distinguished point
`ϖ ∈ 𝔪 \ 0`, the Engler–Prestel henselization input (`HenselizationInput ϖ`) alone constructs the
`PaperBase` for `𝕊_ϖ = dcl(ϖ)` (`pointedPaperBase`, with `S.base = pointedBase hc ϖ.val` and
`Section3.IsHenselian S.base`) and discharges the `ACVFpt` and henselianity hypotheses of
`germ_hom`. Thus `germ_hom_pointed` states Corollary 4.17 directly from the primitive pointed
setting plus `HenselizationInput ϖ` alone.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

/-- **Corollary 4.17** from the primitive pointed setting and the Engler–Prestel henselization
input (`HenselizationInput ϖ`) alone: over `𝕊_ϖ = dcl(ϖ)` (`pointedPaperBase`), the maps `ev_L`
and `vol_L` induce semiring homomorphisms `ev : K₊ μRV[*] / μI_sp → [0, ∞]^𝔏 / 𝔉` and
`vol : K₊ μVF[*] → [0, ∞]^𝔏 / 𝔉` with `vol = ev ∘ ∫₊^μ`, mapping the class of any object with a
parameter-free quantifier-free code `c` to the germ of `L ↦ ev_L(c)` or `L ↦ vol_L(c)`, and every
object over `𝕊_ϖ` has such a code. -/
theorem germ_hom_pointed
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (DiamondIntegral.Section2.VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hsat : Saturated M κ) (hhom : StronglyHomogeneous M κ)
    (ϖ : VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
    (hin : HenselizationInput ϖ) :
    let S := pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
    ∃ (ev : (gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).Quotient
        →+* Filter.Germ largeP ℝ≥0∞)
      (vol : GammaGroundMeasuredVFPositiveSemiring S.toGammaGroundContext hc hv →+*
        Filter.Germ largeP ℝ≥0∞),
      (∀ {k : ℕ} (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k)
        (c : RVCode 0 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams U →
        ev ((gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).mk'
            (gammaGroundMeasuredRVSemiringClass U)) =
          ((fun L : PointedLocalField => c.evL L Fin.elim0 Fin.elim0 :
            PointedLocalField → ℝ≥0∞) :
            Filter.Germ largeP ℝ≥0∞)) ∧
      (∀ {k : ℕ} (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k)
        (c : VFCode 0 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams A →
        vol (gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv A) =
          ((fun L : PointedLocalField => c.volL L Fin.elim0 Fin.elim0 :
            PointedLocalField → ℝ≥0∞) :
            Filter.Germ largeP ℝ≥0∞)) ∧
      (∀ x, vol x = ev (gammaGroundMeasuredPositiveIntegral
        (completedGammaGroundMeasuredLiftInput S.toGammaGroundContext hc hv) x)) ∧
      (∀ {k : ℕ} (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k),
        ∃ c : RVCode 0 0 k,
          c.IsQF ∧ c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams U) ∧
      (∀ {k : ℕ} (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k),
        ∃ c : VFCode 0 0 k,
          c.IsQF ∧ c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams A) := by
  let S := pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
  have hU : ModelsTheory ϖ.val ACVFpt := modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1
  have hhens : Section3.IsHenselian S.base :=
    pointedBase_isHenselian hc ϖ h00 hκ hsat hϖ hϖ1 hin
  obtain ⟨ev, vol, hev, hvol, hcomp⟩ := germ_hom hc hv ϖ.val hU S rfl hhens
  exact ⟨ev, vol, hev, hvol, hcomp,
    fun U => exists_rvCode_paramFree hc ϖ.val hU S rfl U,
    fun A => exists_vfCode_paramFree hc ϖ.val hU S rfl A⟩

/-- **Corollary 4.17** from the primitive pointed setting and the Engler–Prestel henselization
input (`HenselizationInput ϖ`) alone, deriving `[CharZero (VF M)]`, the `Valued` instance
(`Values.presentationValuation`) and its compatibility (`Values.presentation_compatible`) from
`M ⊨ ACVF(0,0)`. -/
theorem germ_hom_pointed'
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hsat : Saturated M κ) (hhom : StronglyHomogeneous M κ)
    (ϖ : VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
    (hin : HenselizationInput ϖ) :
    letI : CharZero (DiamondIntegral.Section2.VF M) :=
      DiamondIntegral.Section6.vf_charZero_of_model00 h00
    letI : Valued (DiamondIntegral.Section2.VF M) (Values.presentationType (M := M)) :=
      Valued.mk' Values.presentationValuation
    let hv : ∀ x y : DiamondIntegral.Section2.VF M,
        VFValued.predV x y ↔ Valued.v x ≤ Valued.v y :=
      Values.presentation_compatible
    let S := pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
    ∃ (ev : (gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).Quotient
        →+* Filter.Germ largeP ℝ≥0∞)
      (vol : GammaGroundMeasuredVFPositiveSemiring S.toGammaGroundContext hc hv →+*
        Filter.Germ largeP ℝ≥0∞),
      (∀ {k : ℕ} (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k)
        (c : RVCode 0 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams U →
        ev ((gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).mk'
            (gammaGroundMeasuredRVSemiringClass U)) =
          ((fun L : PointedLocalField => c.evL L Fin.elim0 Fin.elim0 :
            PointedLocalField → ℝ≥0∞) :
            Filter.Germ largeP ℝ≥0∞)) ∧
      (∀ {k : ℕ} (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k)
        (c : VFCode 0 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams A →
        vol (gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv A) =
          ((fun L : PointedLocalField => c.volL L Fin.elim0 Fin.elim0 :
            PointedLocalField → ℝ≥0∞) :
            Filter.Germ largeP ℝ≥0∞)) ∧
      (∀ x, vol x = ev (gammaGroundMeasuredPositiveIntegral
        (completedGammaGroundMeasuredLiftInput S.toGammaGroundContext hc hv) x)) ∧
      (∀ {k : ℕ} (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k),
        ∃ c : RVCode 0 0 k,
          c.IsQF ∧ c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams U) ∧
      (∀ {k : ℕ} (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k),
        ∃ c : VFCode 0 0 k,
          c.IsQF ∧ c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams A) := by
  let _ : CharZero (DiamondIntegral.Section2.VF M) :=
    DiamondIntegral.Section6.vf_charZero_of_model00 h00
  let _ : Valued (DiamondIntegral.Section2.VF M) (Values.presentationType (M := M)) :=
    Valued.mk' Values.presentationValuation
  exact germ_hom_pointed hc Values.presentation_compatible h00 hκ hsat hhom ϖ hϖ hϖ1 hin

end SpecializingHK.PaperI.Section4
