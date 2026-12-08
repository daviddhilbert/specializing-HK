import SpecializingHK.PaperI.Section5.Diamond
import SpecializingHK.PaperI.Section5.BoundedRing

/-!
# Paper I, Corollary 5.7: specialization through the bounded integral

Over the pointed base, volume and evaluation define real-valued germs on the
diamond VF ring and the doubly bounded RV quotient, respectively. The bounded
integral intertwines the two maps.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open FirstOrder FirstOrder.Language
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section6
open DiamondIntegral.Section7
open DiamondIntegral.Section7.LiftClasses (BT)

namespace SpecializingHK.PaperI.Section5

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : Section3.IsHenselian S.base)

include hv hU hS hhens in
/-- Corollary 4.17 on the measured lift, before passing to real-valued germs. -/
private theorem eventually_evL_eq_volL_lift {k : ℕ}
    (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k)
    (c : RVCode 0 0 k) (d : VFCode 0 0 k)
    (hcq : c.IsQF) (hdq : d.IsQF)
    (hcU : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams U)
    (hdU : d.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (gammaGroundMeasuredObjectLift U)) :
    ∀ᶠ L in largeP, c.evL L Fin.elim0 Fin.elim0 = d.volL L Fin.elim0 Fin.elim0 := by
  obtain ⟨ev, vol, hev, hvol, hcomp⟩ := germ_hom hc hv ϖ hU S hS hhens
  have h := hcomp (gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv
    (gammaGroundMeasuredObjectLift U))
  rw [gammaGroundMeasuredPositiveIntegral_lift_class, hev U c hcq hcU,
    hvol (gammaGroundMeasuredObjectLift U) d hdq hdU] at h
  exact Filter.Germ.coe_eq.mp h.symm

include hU hS hhens in
/-- **Corollary 5.7.** Volume on the diamond ring and evaluation on the doubly bounded
RV quotient specialize to real-valued germs over the pointed base. Each code has finite
volume or evaluation for sufficiently large residue characteristic, and the two ring maps
commute with the bounded integral. -/
theorem diamond_spec :
    ∃ (volD : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
          S.nontrivialDefinableGamma →+* Filter.Germ largeP ℝ)
      (evD : Theorem726.QRV S.base →+* Filter.Germ largeP ℝ),
      (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 0 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
          (Corollary727.forgetMVF S.toGammaGroundContext hc A) →
        (∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤) ∧
          volD (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) =
            ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
              PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) ∧
      (∀ {k : ℕ} (a : BoundedClasses.Obj (BT S.base) k) (c : RVCode 0 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
          (Corollary727.forgetMRV S.toGammaGroundContext hc
            (LiftClasses.dbObj hc S.model00 S.uncountable S.saturated S.base S.small
              S.nontrivialDefinableGamma a).1) →
        (∀ᶠ L in largeP, c.evL L Fin.elim0 Fin.elim0 < ⊤) ∧
          evD (Ideal.Quotient.mk _ (RVBoundedRing.objectClass a)) =
            ((fun L : PointedLocalField => (c.evL L Fin.elim0 Fin.elim0).toReal :
              PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) ∧
      volD = evD.comp (diamondIntegral hc hv S).toRingHom := by
  obtain ⟨vol, hvol, _⟩ := bdd_ring_hom hc hv ϖ hU S hS hhens
  let volD := vol.comp (diamondToBdd hc hv S)
  let evD := volD.comp (diamondIntegral hc hv S).symm.toRingHom
  refine ⟨volD, evD, ?_, ?_, ?_⟩
  · intro k A c hcq hcA
    obtain ⟨hFin, hVal⟩ := hvol (diamondBddObj hc hv S A) c hcq hcA
    refine ⟨hFin, ?_⟩
    change vol (diamondToBdd hc hv S (DiamondRing.ringClass G hc (diamondUnit hc hv S) A)) = _
    rw [diamondToBdd_ringClass, hVal]
  · intro k a c hcq hcU
    let A := diamondLiftObject hc hv S a
    let U := Corollary727.forgetMRV S.toGammaGroundContext hc
      (LiftClasses.dbObj hc S.model00 S.uncountable S.saturated S.base S.small
        S.nontrivialDefinableGamma a).1
    obtain ⟨d, hdq, hdA⟩ := exists_vfCode_paramFree hc ϖ hU S hS
      (Corollary727.forgetMVF S.toGammaGroundContext hc A)
    obtain ⟨hFin, hVal⟩ := hvol (diamondBddObj hc hv S A) d hdq hdA
    have hdU : d.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
        (gammaGroundMeasuredObjectLift U) :=
      (forgetMVF_chartLift hc hv S a) ▸ hdA
    have heq := eventually_evL_eq_volL_lift hc hv ϖ hU S hS hhens U c d hcq hdq hcU hdU
    refine ⟨?_, ?_⟩
    · filter_upwards [heq, hFin] with L he hL
      exact he.symm ▸ hL
    · have hClass : (diamondIntegral hc hv S).symm
          (Ideal.Quotient.mk _ (RVBoundedRing.objectClass a)) =
            DiamondRing.ringClass G hc (diamondUnit hc hv S) A :=
        Theorem726.liftQuot_mk G S.model00 hc S.uncountable S.saturated hv S.base S.small
          S.nontrivialDefinableGamma S.fieldBase (S.fieldBase_nontrivial hv)
          (Theorem726.liftProductHyp G S.model00 hc S.uncountable S.saturated hv S.base S.small
            S.nontrivialDefinableGamma) a
      change vol (diamondToBdd hc hv S ((diamondIntegral hc hv S).symm
        (Ideal.Quotient.mk _ (RVBoundedRing.objectClass a)))) = _
      rw [hClass, diamondToBdd_ringClass, hVal]
      exact Filter.Germ.coe_eq.mpr (heq.mono fun _ he => congrArg ENNReal.toReal he.symm)
  · ext x
    change volD x = volD ((diamondIntegral hc hv S).symm ((diamondIntegral hc hv S) x))
    rw [RingEquiv.symm_apply_apply]

end SpecializingHK.PaperI.Section5
