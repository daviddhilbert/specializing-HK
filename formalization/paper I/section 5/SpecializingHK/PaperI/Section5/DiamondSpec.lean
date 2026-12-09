import SpecializingHK.PaperI.Section5.Diamond
import SpecializingHK.PaperI.Section5.BoundedRing
import «section 4».RESOrdinaryResidueTrace
import «section 4».Section4LinkedRemarks

/-!
# Paper I, Corollary 5.7 and consequences: specialization, nontriviality and bounded retraction

Over an arbitrary `PaperBase`, `measuredRV_doublyBounded_iff` shows that diamond-integral's
`MeasuredRVObject.doublyBounded` is equivalent to the paper's domain bound alone
(`RVValueDoublyBounded U.object.domain.carrier`), and `lift_properInvariant` /
`diamondLiftMeasured` realize `μ𝕃 U` as an object of `μVF^◇[k]` from that domain bound.

Over the pointed base `𝕊_ϖ`, volume and evaluation define real-valued germs on the diamond VF ring
and the doubly bounded RV quotient, respectively, intertwined by the bounded integral (`diamond_spec`,
`diamondVol`, `diamondEv`). The RV value law holds for every measured RV object `U` with doubly
bounded domain in its original coordinates and every quantifier-free code realizing `forgetMRV U`
(`diamondEv_spec`, `diamondEv_spec_chart`), obtained by transporting across `StrictCharts.strictIso`
via the invariance of `ev_L` (Corollary 4.17).

Over `dcl(ϖ, a)` for a VF tuple `a`, the same maps take values in `Filter.Germ F ℝ` for local
tuples matching `a` along a filter `F` (`TupleMatching`): `diamond_spec_tuple` and
`diamond_spec_measured_tuple`, with value laws for quantifier-free codes at `a`. As in the pointed
case, finiteness of the RV evaluations comes from the bounded VF lift (Step 1's cyclicity of the
value group is not used). `diamond_spec` is the case of the empty tuple, `F = largeP`.

From the unital specialization `vol^◇` and its extensions to localizations, `K μVF^◇[*]` is
nontrivial and so are its localizations at classes (or submonoids of classes) whose images under
`vol^◇` are units (`diamondRing_nontrivial`, `diamondRing_loc_nontrivial`,
`diamondRing_locAway_nontrivial`, `diamond_spec_nontrivial`).

In `section PrimitivePointed`, `diamond_spec_measured_pointed`, `diamond_spec_pointed_spec`, and
`diamond_spec_nontrivial_pointed` state Corollary 5.7 and its nontriviality consequences directly
from the primitive pointed setting and the Engler–Prestel henselization input
(`HenselizationInput ϖ`) alone, using Section 4's `pointedPaperBase` (`diamondVolPointed`,
`diamondEvPointed`), as in `Section4.germ_hom_pointed`.

Over an arbitrary `PaperBase`, composing the bounded integral `∫^◇` with the factored bounded
retraction of Forey–Yin (Proposition 4.15 and Lemma 4.18) yields a degree-preserving ring
homomorphism `diamondRetraction : K μVF^◇[*] → K̄ RES[*]`, and composing further with
`RESOrdinaryResidueTrace.reducedTrace` yields `diamondResidueTrace` into the pure residue-field
Grothendieck ring.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open FirstOrder FirstOrder.Language
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section4.ResiduePurity
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section6
open DiamondIntegral.Section7
open DiamondIntegral.Section7.LiftClasses (BT)

namespace SpecializingHK.PaperI.Section5

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

open private emptyTuple_assign pointedBase_generated pointed_tupleMatching
  from SpecializingHK.PaperI.Section5.Finiteness

section ForgetMRV

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)

/-- A measured RV isomorphism induces a morphism of the forgotten full measured RV objects. -/
def forgetMRV_hom {k : ℕ}
    {U V : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k}
    (e : DiamondIntegral.Section6.MeasuredRVIso U V) :
    GammaGroundMeasuredRVHom
      (Corollary727.forgetMRV S.toGammaGroundContext hc U)
      (Corollary727.forgetMRV S.toGammaGroundContext hc V) where
  bijection :=
    { map := GammaGroundMap.ofReal e.iso.hom.map
      bijective := Function.bijective_iff_has_inverse.mpr
        ⟨e.iso.inv.map,
          fun a => SpecialTransformations.Section7.rvIso_apply_inv e.iso.symm a,
          fun b => SpecialTransformations.Section7.rvIso_apply_inv e.iso b⟩ }
  preserves a := e.balance a

/-- Isomorphic measured RV objects have equal classes in the full measured RV semiring. -/
theorem forgetMRV_class_iso {k : ℕ}
    {U V : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k}
    (e : DiamondIntegral.Section6.MeasuredRVIso U V) :
    gammaGroundMeasuredRVSemiringClass (Corollary727.forgetMRV S.toGammaGroundContext hc U) =
      gammaGroundMeasuredRVSemiringClass (Corollary727.forgetMRV S.toGammaGroundContext hc V) :=
  gammaGroundMeasuredRVSemiringClass_iso (CategoryTheory.asIso (forgetMRV_hom hc S e))

end ForgetMRV

section DoublyBounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)

include hc in
/-- Over a `PaperBase`, diamond-integral's `MeasuredRVObject.doublyBounded` (which bounds both the
domain and `Set.range U.object.value`) is equivalent to the paper's condition that the domain `U`
alone is doubly bounded (`RVValueDoublyBounded U.object.domain.carrier`). -/
theorem measuredRV_doublyBounded_iff {k : ℕ}
    (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k) :
    U.doublyBounded ↔ DiamondIntegral.Section2.RVValueDoublyBounded U.object.domain.carrier := by
  refine ⟨fun h => h.1, fun hdom => ⟨hdom, ?_⟩⟩
  have hnz : MeasuredRVBounds.NoInfinity (ChartOfMeasured.chartOf hc U) := by
    rintro _ ⟨t, ht, rfl⟩ i
    exact ⟨(t i).property, fun he => hdom.nonzero t ht i (Subtype.ext he)⟩
  have hb : RVMeasuredBounds.DomainBounded (ChartOfMeasured.chartOf hc U) := by
    obtain ⟨β, hβ⟩ := hdom
    refine ⟨β, ?_⟩
    rintro _ ⟨t, ht, rfl⟩ i hi
    have hne : t i ≠ DiamondIntegral.Section2.rvZero M :=
      fun he => hi.2 (congrArg Subtype.val he)
    have hval := DiamondIntegral.Section2.nonzero_rv_codeValue_val (t i) hne
    obtain ⟨h1, h2⟩ := hβ t ht i
    refine ⟨?_, ?_⟩
    · show (β⁻¹).val ≤ (GammaParameters.codeValue (t i).val).val
      rw [hval]
      exact h1
    · show (GammaParameters.codeValue (t i).val).val ≤ β.val
      rw [hval]
      exact h2
  obtain ⟨β, hβ⟩ := MeasuredRVBounds.values_doublyBounded hc S.model00 LiftClasses.lin
    S.uncountable.le S.saturated S.small S.nontrivialDefinableGamma
    (ChartOfMeasured.chartOf hc U) hb hnz
  refine ⟨β, ?_⟩
  rintro _ ⟨b, rfl⟩ i
  let a : (MeasuredRVBridge.toObject hc (ChartOfMeasured.chartOf hc U)).domain :=
    ⟨b.val, ChartOfMeasured.mem_rawDom U b⟩
  have hveq : (MeasuredRVBridge.toObject hc (ChartOfMeasured.chartOf hc U)).value a =
      U.object.value b := by
    apply rvValues_injective
    change ChartOfMeasured.rawCoord U (rvValues b.val) = _
    exact ChartOfMeasured.rawCoord_of U b
  exact hβ (U.object.value b) ⟨a, hveq⟩ i

end DoublyBounded

section DoublyBoundedLift

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (S : PaperBase M)

include hc hv in
/-- For `U ∈ μRV^db[k]` (with domain doubly bounded), the lifted carrier `rvLift U.object` is
proper invariant over `S.base`. -/
theorem lift_properInvariant {k : ℕ}
    (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k)
    (hdb : DiamondIntegral.Section2.RVValueDoublyBounded U.object.domain.carrier) :
    ProperInvariant (S.base : Set M) (rvLift U.object).carrier :=
  measuredRVLift_properInvariant S.model00 hc S.uncountable S.saturated hv U
    ((measuredRV_doublyBounded_iff hc S U).mpr hdb)

/-- For `U ∈ μRV^db[k]` (with domain doubly bounded), the lifted object `μ𝕃 U` belongs to
`μVF^◇[k]`. -/
def diamondLiftMeasured {k : ℕ}
    (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k)
    (hdb : DiamondIntegral.Section2.RVValueDoublyBounded U.object.domain.carrier) :
    DiamondCategory.VFObject (S.base : Set M) k :=
  DiamondLift.liftObject U (lift_properInvariant hc hv S U hdb)

end DoublyBoundedLift

section TupleBase

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M)
  {r : ℕ} (a : Fin r → VF M)
  (hS : S.base = generatedBase hc ϖ (fun j => (a j).val))
  (hhens : Section3.IsHenselian S.base)
  {I : Type 1} (F : Filter I) (localField : I → PointedLocalField)
  (aL : (i : I) → Fin r → (localField i).carrier)

local notation "s" => (Sum.elim (Subtype.val ∘ a) Fin.elim0)

variable (hMatch : TupleMatching ϖ (Sum.elim (Subtype.val ∘ a) Fin.elim0) F localField aL)

include hv hU hS hhens hMatch in
/-- Corollary 4.17 over a VF tuple, on the measured lift across a measured RV isomorphism
`U ≅ V`, before passing to real-valued germs. -/
private theorem eventually_evL_eq_volL_lift_iso_tuple {k : ℕ}
    {U V : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k}
    (e : DiamondIntegral.Section6.MeasuredRVIso U V)
    (c : RVCode r 0 k) (d : VFCode r 0 k)
    (hcq : c.IsQF) (hdq : d.IsQF)
    (hcU : c.RealizesIn hc S.toGammaGroundContext.base ϖ s
      (Corollary727.forgetMRV S.toGammaGroundContext hc U))
    (hdV : d.RealizesIn hc S.toGammaGroundContext.base ϖ s
      (gammaGroundMeasuredObjectLift (Corollary727.forgetMRV S.toGammaGroundContext hc V))) :
    ∀ᶠ i in F, c.evL (localField i) (aL i) Fin.elim0 = d.volL (localField i) (aL i) Fin.elim0 := by
  obtain ⟨ev, vol, hev, hvol, hcomp⟩ :=
    germ_hom_tuple hc hv ϖ hU S a hS hhens F localField aL hMatch
  have h := hcomp (gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv
    (gammaGroundMeasuredObjectLift (Corollary727.forgetMRV S.toGammaGroundContext hc V)))
  rw [gammaGroundMeasuredPositiveIntegral_lift_class, ← forgetMRV_class_iso hc S e,
    hev (Corollary727.forgetMRV S.toGammaGroundContext hc U) c hcq hcU,
    hvol _ d hdq hdV] at h
  exact Filter.Germ.coe_eq.mp h.symm

include hU hS hhens hMatch in
/-- The RV value law of Corollary 5.7 over a VF tuple, for the evaluation map induced by any
`vol` on `K^bdd μVF[*]` with the value law of `bdd_ring_hom_tuple`, transported across a measured
RV isomorphism `U ≅ (dbObj b).1`. Finiteness comes from the bounded VF lift `μ𝕃(b)`. -/
private theorem diamondEv_law_of_iso_tuple (vol : BddRing hc hv S →+* Filter.Germ F ℝ)
    (hvol : ∀ {k : ℕ} (A : BddObj hc S k) (c : VFCode r 0 k), c.IsQF →
      c.RealizesIn hc S.toGammaGroundContext.base ϖ s A.1 →
      (∀ᶠ i in F, c.volL (localField i) (aL i) Fin.elim0 < ⊤) ∧
        vol (bddClass hc hv S A) =
          ((fun i : I => (c.volL (localField i) (aL i) Fin.elim0).toReal : I → ℝ) :
            Filter.Germ F ℝ))
    {k : ℕ} (b : BoundedClasses.Obj (BT S.base) k)
    (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k)
    (e : DiamondIntegral.Section6.MeasuredRVIso U
      (LiftClasses.dbObj hc S.model00 S.uncountable S.saturated S.base S.small
        S.nontrivialDefinableGamma b).1)
    (c : RVCode r 0 k) (hcq : c.IsQF)
    (hcU : c.RealizesIn hc S.toGammaGroundContext.base ϖ s
      (Corollary727.forgetMRV S.toGammaGroundContext hc U)) :
    (∀ᶠ i in F, c.evL (localField i) (aL i) Fin.elim0 < ⊤) ∧
      ((vol.comp (diamondToBdd hc hv S)).comp (diamondIntegral hc hv S).symm.toRingHom)
          (Ideal.Quotient.mk _ (RVBoundedRing.objectClass b)) =
        ((fun i : I => (c.evL (localField i) (aL i) Fin.elim0).toReal : I → ℝ) :
          Filter.Germ F ℝ) := by
  let A := diamondLiftObject hc hv S b
  obtain ⟨d, hdq, hdA⟩ := exists_vfCode_tuple hc ϖ S a hS
    (Corollary727.forgetMVF S.toGammaGroundContext hc A)
  obtain ⟨hFin, hVal⟩ := hvol (diamondBddObj hc hv S A) d hdq hdA
  have hdV : d.RealizesIn hc S.toGammaGroundContext.base ϖ s
      (gammaGroundMeasuredObjectLift (Corollary727.forgetMRV S.toGammaGroundContext hc
        (LiftClasses.dbObj hc S.model00 S.uncountable S.saturated S.base S.small
          S.nontrivialDefinableGamma b).1)) :=
    (forgetMVF_chartLift hc hv S b) ▸ hdA
  have heq := eventually_evL_eq_volL_lift_iso_tuple hc hv ϖ hU S a hS hhens F localField aL
    hMatch e c d hcq hdq hcU hdV
  refine ⟨?_, ?_⟩
  · filter_upwards [heq, hFin] with i he hi
    exact he.symm ▸ hi
  · have hClass : (diamondIntegral hc hv S).symm
        (Ideal.Quotient.mk _ (RVBoundedRing.objectClass b)) =
          DiamondRing.ringClass G hc (diamondUnit hc hv S) A :=
      Theorem726.liftQuot_mk G S.model00 hc S.uncountable S.saturated hv S.base S.small
        S.nontrivialDefinableGamma S.fieldBase (S.fieldBase_nontrivial hv)
        (Theorem726.liftProductHyp G S.model00 hc S.uncountable S.saturated hv S.base S.small
          S.nontrivialDefinableGamma) b
    change vol (diamondToBdd hc hv S ((diamondIntegral hc hv S).symm
      (Ideal.Quotient.mk _ (RVBoundedRing.objectClass b)))) = _
    rw [hClass, diamondToBdd_ringClass, hVal]
    exact Filter.Germ.coe_eq.mpr (heq.mono fun _ he => congrArg ENNReal.toReal he.symm)

include hU hS hhens hMatch in
/-- The construction behind Corollary 5.7 over a VF tuple: `vol^◇ := vol ∘ (K μVF^◇ → K^bdd)`
and `ev^db := vol^◇ ∘ (∫^◇)⁻¹`, with the VF value law and the RV value law across any measured
RV isomorphism with `(dbObj b).1`. -/
private theorem diamond_core_tuple :
    ∃ (volD : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
          S.nontrivialDefinableGamma →+* Filter.Germ F ℝ)
      (evD : Theorem726.QRV S.base →+* Filter.Germ F ℝ),
      (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode r 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ s
          (Corollary727.forgetMVF S.toGammaGroundContext hc A) →
        (∀ᶠ i in F, c.volL (localField i) (aL i) Fin.elim0 < ⊤) ∧
          volD (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) =
            ((fun i : I => (c.volL (localField i) (aL i) Fin.elim0).toReal : I → ℝ) :
              Filter.Germ F ℝ)) ∧
      (∀ {k : ℕ} (b : BoundedClasses.Obj (BT S.base) k)
        (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k),
        DiamondIntegral.Section6.MeasuredRVIso U
          (LiftClasses.dbObj hc S.model00 S.uncountable S.saturated S.base S.small
            S.nontrivialDefinableGamma b).1 →
        ∀ c : RVCode r 0 k, c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ s
          (Corollary727.forgetMRV S.toGammaGroundContext hc U) →
        (∀ᶠ i in F, c.evL (localField i) (aL i) Fin.elim0 < ⊤) ∧
          evD (Ideal.Quotient.mk _ (RVBoundedRing.objectClass b)) =
            ((fun i : I => (c.evL (localField i) (aL i) Fin.elim0).toReal : I → ℝ) :
              Filter.Germ F ℝ)) ∧
      volD = evD.comp (diamondIntegral hc hv S).toRingHom := by
  obtain ⟨vol, hvol, _⟩ := bdd_ring_hom_tuple hc hv ϖ hU S a hS hhens F localField aL hMatch
  let volD := vol.comp (diamondToBdd hc hv S)
  let evD := volD.comp (diamondIntegral hc hv S).symm.toRingHom
  refine ⟨volD, evD, ?_, ?_, ?_⟩
  · intro k A c hcq hcA
    obtain ⟨hFin, hVal⟩ := hvol (diamondBddObj hc hv S A) c hcq hcA
    refine ⟨hFin, ?_⟩
    change vol (diamondToBdd hc hv S (DiamondRing.ringClass G hc (diamondUnit hc hv S) A)) = _
    rw [diamondToBdd_ringClass, hVal]
  · intro k b U e c hcq hcU
    exact diamondEv_law_of_iso_tuple hc hv ϖ hU S a hS hhens F localField aL hMatch vol hvol
      b U e c hcq hcU
  · ext x
    change volD x = volD ((diamondIntegral hc hv S).symm ((diamondIntegral hc hv S) x))
    rw [RingEquiv.symm_apply_apply]

include hU hS hhens hMatch in
/-- **Corollary 5.7 over a VF tuple.** Over `dcl(ϖ, a)` (henselian), for local tuples `aL i`
matching `a` along the filter `F` (`TupleMatching`), volume on the diamond ring and evaluation
on the doubly bounded RV quotient specialize to germs in `ℝ^I / F`. Each quantifier-free code at
`a` has finite volume or evaluation at `aL i` for `F`-almost every `i`, and the two ring maps
commute with the bounded integral. Finiteness of the RV evaluations comes from the bounded VF
lift (as in `diamond_spec`); no cyclicity of the value group is assumed. -/
theorem diamond_spec_tuple :
    ∃ (volD : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
          S.nontrivialDefinableGamma →+* Filter.Germ F ℝ)
      (evD : Theorem726.QRV S.base →+* Filter.Germ F ℝ),
      (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode r 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ s
          (Corollary727.forgetMVF S.toGammaGroundContext hc A) →
        (∀ᶠ i in F, c.volL (localField i) (aL i) Fin.elim0 < ⊤) ∧
          volD (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) =
            ((fun i : I => (c.volL (localField i) (aL i) Fin.elim0).toReal : I → ℝ) :
              Filter.Germ F ℝ)) ∧
      (∀ {k : ℕ} (b : BoundedClasses.Obj (BT S.base) k) (c : RVCode r 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ s
          (Corollary727.forgetMRV S.toGammaGroundContext hc
            (LiftClasses.dbObj hc S.model00 S.uncountable S.saturated S.base S.small
              S.nontrivialDefinableGamma b).1) →
        (∀ᶠ i in F, c.evL (localField i) (aL i) Fin.elim0 < ⊤) ∧
          evD (Ideal.Quotient.mk _ (RVBoundedRing.objectClass b)) =
            ((fun i : I => (c.evL (localField i) (aL i) Fin.elim0).toReal : I → ℝ) :
              Filter.Germ F ℝ)) ∧
      volD = evD.comp (diamondIntegral hc hv S).toRingHom := by
  obtain ⟨volD, evD, hvol, hev, hcomp⟩ :=
    diamond_core_tuple hc hv ϖ hU S a hS hhens F localField aL hMatch
  exact ⟨volD, evD, hvol,
    fun b c hcq hcU => hev b _ (DiamondIntegral.Section6.MeasuredRVIso.identity _) c hcq hcU,
    hcomp⟩

include hU hS hhens hMatch in
/-- **Corollary 5.7 over a VF tuple (with original-coordinate RV clauses)**: the form of
`diamond_spec_tuple` whose RV clauses accept any quantifier-free code at `a` realizing a measured
RV object `U` with doubly bounded domain (or a bounded chart `b`) in its original coordinates. -/
theorem diamond_spec_measured_tuple :
    ∃ (volD : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
          S.nontrivialDefinableGamma →+* Filter.Germ F ℝ)
      (evD : Theorem726.QRV S.base →+* Filter.Germ F ℝ),
      (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode r 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ s
          (Corollary727.forgetMVF S.toGammaGroundContext hc A) →
        (∀ᶠ i in F, c.volL (localField i) (aL i) Fin.elim0 < ⊤) ∧
          volD (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) =
            ((fun i : I => (c.volL (localField i) (aL i) Fin.elim0).toReal : I → ℝ) :
              Filter.Germ F ℝ)) ∧
      (∀ {k : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k)
        (hdb : DiamondIntegral.Section2.RVValueDoublyBounded U.object.domain.carrier)
        (c : RVCode r 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ s
          (Corollary727.forgetMRV S.toGammaGroundContext hc U) →
        (∀ᶠ i in F, c.evL (localField i) (aL i) Fin.elim0 < ⊤) ∧
          evD (Ideal.Quotient.mk _
              (RVBoundedRing.objectClass
                (ChartOfMeasured.objOf hc S.base U
                  ((measuredRV_doublyBounded_iff hc S U).mpr hdb)))) =
            ((fun i : I => (c.evL (localField i) (aL i) Fin.elim0).toReal : I → ℝ) :
              Filter.Germ F ℝ)) ∧
      (∀ {k : ℕ} (b : BoundedClasses.Obj (BT S.base) k) (c : RVCode r 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ s
          (Corollary727.forgetMRV S.toGammaGroundContext hc
            (MeasuredRVBridge.toMeasured hc b.toChart)) →
        (∀ᶠ i in F, c.evL (localField i) (aL i) Fin.elim0 < ⊤) ∧
          evD (Ideal.Quotient.mk _ (RVBoundedRing.objectClass b)) =
            ((fun i : I => (c.evL (localField i) (aL i) Fin.elim0).toReal : I → ℝ) :
              Filter.Germ F ℝ)) ∧
      volD = evD.comp (diamondIntegral hc hv S).toRingHom := by
  obtain ⟨volD, evD, hvol, hev, hcomp⟩ :=
    diamond_core_tuple hc hv ϖ hU S a hS hhens F localField aL hMatch
  refine ⟨volD, evD, hvol, fun U hdb c hcq hcU => ?_, fun b c hcq hcU => ?_, hcomp⟩
  · exact hev (ChartOfMeasured.objOf hc S.base U ((measuredRV_doublyBounded_iff hc S U).mpr hdb))
      U ((ChartOfMeasured.measuredIso_chartOf hc U).symm.comp
        (MeasuredRVBridge.measuredIso hc
          (StrictCharts.strictIso S.model00 (ChartOfMeasured.chartOf hc U))))
      c hcq hcU
  · exact hev b (MeasuredRVBridge.toMeasured hc b.toChart)
      (MeasuredRVBridge.measuredIso hc (StrictCharts.strictIso S.model00 b.toChart)) c hcq hcU

end TupleBase

section PointedBase

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : Section3.IsHenselian S.base)

include hv hU hS hhens in
/-- Transporting local evaluation across a measured RV isomorphism `U ≅ V` via Corollary 4.17. -/
private theorem eventually_evL_eq_volL_lift_iso {k : ℕ}
    {U V : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k}
    (e : DiamondIntegral.Section6.MeasuredRVIso U V)
    (c : RVCode 0 0 k) (d : VFCode 0 0 k)
    (hcq : c.IsQF) (hdq : d.IsQF)
    (hcU : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMRV S.toGammaGroundContext hc U))
    (hdV : d.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (gammaGroundMeasuredObjectLift (Corollary727.forgetMRV S.toGammaGroundContext hc V))) :
    ∀ᶠ L in largeP, c.evL L Fin.elim0 Fin.elim0 = d.volL L Fin.elim0 Fin.elim0 := by
  rw [← emptyTuple_assign] at hcU hdV
  exact eventually_evL_eq_volL_lift_iso_tuple hc hv ϖ hU S Fin.elim0
    (pointedBase_generated hc ϖ S hS) hhens largeP id (fun _ => Fin.elim0)
    (pointed_tupleMatching hc hv ϖ hU S hS hhens) e c d hcq hdq hcU hdV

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
  obtain ⟨volD, evD, hvol, hev, hcomp⟩ := diamond_spec_tuple hc hv ϖ hU S Fin.elim0
    (pointedBase_generated hc ϖ S hS) hhens largeP id (fun _ => Fin.elim0)
    (pointed_tupleMatching hc hv ϖ hU S hS hhens)
  refine ⟨volD, evD, fun A c hcq hcA => hvol A c hcq ?_, fun b c hcq hcU => hev b c hcq ?_,
    hcomp⟩
  · rw [emptyTuple_assign]
    exact hcA
  · rw [emptyTuple_assign]
    exact hcU

/-! ## Named specialization maps and original-coordinate RV value laws -/

/-- The specialization ring homomorphism `vol^◇ : K μVF^◇[*] → ℝ^𝔏 / 𝔉` of Corollary 5.7. -/
def diamondVol :
    Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma →+* Filter.Germ largeP ℝ :=
  (bddVol hc hv ϖ hU S hS hhens).comp (diamondToBdd hc hv S)

/-- The specialization ring homomorphism `ev^db : K μRV^db[*] / J_var → ℝ^𝔏 / 𝔉` of
Corollary 5.7. -/
def diamondEv : Theorem726.QRV S.base →+* Filter.Germ largeP ℝ :=
  (diamondVol hc hv ϖ hU S hS hhens).comp (diamondIntegral hc hv S).symm.toRingHom

/-- `vol^◇ = ev^db ∘ ∫^◇`. -/
theorem diamondVol_eq_comp_integral :
    diamondVol hc hv ϖ hU S hS hhens =
      (diamondEv hc hv ϖ hU S hS hhens).comp (diamondIntegral hc hv S).toRingHom := by
  ext x
  change diamondVol hc hv ϖ hU S hS hhens x =
    diamondVol hc hv ϖ hU S hS hhens ((diamondIntegral hc hv S).symm ((diamondIntegral hc hv S) x))
  rw [RingEquiv.symm_apply_apply]

/-- VF value law of Corollary 5.7: `vol^◇` sends the class of any proper-invariant object `A` to
the germ of `L ↦ (vol_L c).toReal`, for any parameter-free quantifier-free code `c` realizing
`forgetMVF A`. -/
theorem diamondVol_spec {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k)
    (c : VFCode 0 0 k) (hcq : c.IsQF)
    (hcA : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc A)) :
    (∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤) ∧
      diamondVol hc hv ϖ hU S hS hhens (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) =
        ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
          PointedLocalField → ℝ) : Filter.Germ largeP ℝ) := by
  obtain ⟨hFin, hVal⟩ := bddVol_spec hc hv ϖ hU S hS hhens (diamondBddObj hc hv S A) c hcq hcA
  refine ⟨hFin, ?_⟩
  change bddVol hc hv ϖ hU S hS hhens
    (diamondToBdd hc hv S (DiamondRing.ringClass G hc (diamondUnit hc hv S) A)) = _
  rw [diamondToBdd_ringClass, hVal]

/-- `diamondVol` is uniquely determined by its values on proper-invariant VF objects. -/
theorem diamondVol_unique
    (g : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma →+* Filter.Germ largeP ℝ)
    (hg : ∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 0 0 k),
      c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
        (Corollary727.forgetMVF S.toGammaGroundContext hc A) →
      g (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) =
        ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
          PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) :
    g = diamondVol hc hv ϖ hU S hS hhens := by
  apply DiamondRing.hom_ext
  intro k A
  obtain ⟨c, hcq, hcA⟩ := exists_vfCode_paramFree hc ϖ hU S hS
    (Corollary727.forgetMVF S.toGammaGroundContext hc A)
  exact (hg A c hcq hcA).trans (diamondVol_spec hc hv ϖ hU S hS hhens A c hcq hcA).2.symm

/-- Transporting the RV value law of Corollary 5.7 across any measured RV isomorphism
`U ≅ (dbObj a).1` via the invariance of `ev_L` (Corollary 4.17). -/
theorem diamondEv_spec_of_iso {k : ℕ}
    (a : BoundedClasses.Obj (BT S.base) k)
    (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k)
    (e : DiamondIntegral.Section6.MeasuredRVIso U
      (LiftClasses.dbObj hc S.model00 S.uncountable S.saturated S.base S.small
        S.nontrivialDefinableGamma a).1)
    (c : RVCode 0 0 k) (hcq : c.IsQF)
    (hcU : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMRV S.toGammaGroundContext hc U)) :
    (∀ᶠ L in largeP, c.evL L Fin.elim0 Fin.elim0 < ⊤) ∧
      diamondEv hc hv ϖ hU S hS hhens (Ideal.Quotient.mk _ (RVBoundedRing.objectClass a)) =
        ((fun L : PointedLocalField => (c.evL L Fin.elim0 Fin.elim0).toReal :
          PointedLocalField → ℝ) : Filter.Germ largeP ℝ) := by
  let A := diamondLiftObject hc hv S a
  obtain ⟨d, hdq, hdA⟩ := exists_vfCode_paramFree hc ϖ hU S hS
    (Corollary727.forgetMVF S.toGammaGroundContext hc A)
  obtain ⟨hFin, hVal⟩ := bddVol_spec hc hv ϖ hU S hS hhens (diamondBddObj hc hv S A) d hdq hdA
  have hdV : d.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (gammaGroundMeasuredObjectLift (Corollary727.forgetMRV S.toGammaGroundContext hc
        (LiftClasses.dbObj hc S.model00 S.uncountable S.saturated S.base S.small
          S.nontrivialDefinableGamma a).1)) :=
    (forgetMVF_chartLift hc hv S a) ▸ hdA
  have heq := eventually_evL_eq_volL_lift_iso hc hv ϖ hU S hS hhens e c d hcq hdq hcU hdV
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
    change bddVol hc hv ϖ hU S hS hhens (diamondToBdd hc hv S ((diamondIntegral hc hv S).symm
      (Ideal.Quotient.mk _ (RVBoundedRing.objectClass a)))) = _
    rw [hClass, diamondToBdd_ringClass, hVal]
    exact Filter.Germ.coe_eq.mpr (heq.mono fun _ he => congrArg ENNReal.toReal he.symm)

/-- **Corollary 5.7 (RV value law in original coordinates)**: for any measured RV object `U` over
`S.base` with doubly bounded domain, its class
`Ideal.Quotient.mk _ (RVBoundedRing.objectClass (objOf U))` in `K μRV^db[*] / J_var`, and any
parameter-free quantifier-free code `c` realizing `forgetMRV U` (with `U`'s original arity and
coordinates, without passing to `strictChart`), `ev_L(c)` is eventually finite and `ev^db` sends
the class of `U` to the germ of `L ↦ (ev_L c).toReal`. -/
theorem diamondEv_spec {k : ℕ}
    (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k)
    (hdb : DiamondIntegral.Section2.RVValueDoublyBounded U.object.domain.carrier)
    (c : RVCode 0 0 k) (hcq : c.IsQF)
    (hcU : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMRV S.toGammaGroundContext hc U)) :
    (∀ᶠ L in largeP, c.evL L Fin.elim0 Fin.elim0 < ⊤) ∧
      diamondEv hc hv ϖ hU S hS hhens
          (Ideal.Quotient.mk _
            (RVBoundedRing.objectClass
              (ChartOfMeasured.objOf hc S.base U
                ((measuredRV_doublyBounded_iff hc S U).mpr hdb)))) =
        ((fun L : PointedLocalField => (c.evL L Fin.elim0 Fin.elim0).toReal :
          PointedLocalField → ℝ) : Filter.Germ largeP ℝ) :=
  diamondEv_spec_of_iso hc hv ϖ hU S hS hhens
    (ChartOfMeasured.objOf hc S.base U ((measuredRV_doublyBounded_iff hc S U).mpr hdb)) U
    ((ChartOfMeasured.measuredIso_chartOf hc U).symm.comp
      (MeasuredRVBridge.measuredIso hc (StrictCharts.strictIso S.model00 (ChartOfMeasured.chartOf hc U))))
    c hcq hcU

/-- **Corollary 5.7 (RV value law in original chart coordinates)**: for any doubly bounded chart
`a : BoundedClasses.Obj (BT S.base) k` and any parameter-free quantifier-free code `c` realizing
`forgetMRV (toMeasured hc a.toChart)` (in `a`'s original chart, before `strictChart`), `ev_L(c)` is
eventually finite and `ev^db` sends `[a] mod J_var` to the germ of `L ↦ (ev_L c).toReal`. -/
theorem diamondEv_spec_chart {k : ℕ}
    (a : BoundedClasses.Obj (BT S.base) k) (c : RVCode 0 0 k) (hcq : c.IsQF)
    (hcU : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMRV S.toGammaGroundContext hc
        (MeasuredRVBridge.toMeasured hc a.toChart))) :
    (∀ᶠ L in largeP, c.evL L Fin.elim0 Fin.elim0 < ⊤) ∧
      diamondEv hc hv ϖ hU S hS hhens (Ideal.Quotient.mk _ (RVBoundedRing.objectClass a)) =
        ((fun L : PointedLocalField => (c.evL L Fin.elim0 Fin.elim0).toReal :
          PointedLocalField → ℝ) : Filter.Germ largeP ℝ) :=
  diamondEv_spec_of_iso hc hv ϖ hU S hS hhens a (MeasuredRVBridge.toMeasured hc a.toChart)
    (MeasuredRVBridge.measuredIso hc (StrictCharts.strictIso S.model00 a.toChart))
    c hcq hcU

/-- `diamondEv` is uniquely determined by `diamondVol = evD ∘ ∫^◇`. -/
theorem diamondEv_unique
    (g : Theorem726.QRV S.base →+* Filter.Germ largeP ℝ)
    (hg : diamondVol hc hv ϖ hU S hS hhens = g.comp (diamondIntegral hc hv S).toRingHom) :
    g = diamondEv hc hv ϖ hU S hS hhens := by
  ext y
  have h := DFunLike.congr_fun hg ((diamondIntegral hc hv S).symm y)
  change diamondVol hc hv ϖ hU S hS hhens ((diamondIntegral hc hv S).symm y) =
    g ((diamondIntegral hc hv S) ((diamondIntegral hc hv S).symm y)) at h
  rw [RingEquiv.apply_symm_apply] at h
  exact h.symm

include hU hS hhens in
/-- **Corollary 5.7 (with original-coordinate RV clauses)**: bundled form of `diamond_spec` whose
RV clauses accept any parameter-free quantifier-free code realizing a doubly bounded measured RV
object `U` (or bounded chart `a`) in its original coordinates. -/
theorem diamond_spec_measured :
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
      (∀ {k : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k)
        (hdb : DiamondIntegral.Section2.RVValueDoublyBounded U.object.domain.carrier)
        (c : RVCode 0 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
          (Corollary727.forgetMRV S.toGammaGroundContext hc U) →
        (∀ᶠ L in largeP, c.evL L Fin.elim0 Fin.elim0 < ⊤) ∧
          evD (Ideal.Quotient.mk _
              (RVBoundedRing.objectClass
                (ChartOfMeasured.objOf hc S.base U
                  ((measuredRV_doublyBounded_iff hc S U).mpr hdb)))) =
            ((fun L : PointedLocalField => (c.evL L Fin.elim0 Fin.elim0).toReal :
              PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) ∧
      (∀ {k : ℕ} (a : BoundedClasses.Obj (BT S.base) k) (c : RVCode 0 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
          (Corollary727.forgetMRV S.toGammaGroundContext hc
            (MeasuredRVBridge.toMeasured hc a.toChart)) →
        (∀ᶠ L in largeP, c.evL L Fin.elim0 Fin.elim0 < ⊤) ∧
          evD (Ideal.Quotient.mk _ (RVBoundedRing.objectClass a)) =
            ((fun L : PointedLocalField => (c.evL L Fin.elim0 Fin.elim0).toReal :
              PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) ∧
      volD = evD.comp (diamondIntegral hc hv S).toRingHom :=
  ⟨diamondVol hc hv ϖ hU S hS hhens,
    diamondEv hc hv ϖ hU S hS hhens,
    fun A c hcq hcA => diamondVol_spec hc hv ϖ hU S hS hhens A c hcq hcA,
    fun U hdb c hcq hcU => diamondEv_spec hc hv ϖ hU S hS hhens U hdb c hcq hcU,
    fun a c hcq hcU => diamondEv_spec_chart hc hv ϖ hU S hS hhens a c hcq hcU,
    diamondVol_eq_comp_integral hc hv ϖ hU S hS hhens⟩

/-! ## After Corollary 5.7: nontriviality of `K μVF^◇[*]` and its localizations -/

include ϖ hU hS hhens in
/-- **After Corollary 5.7**: the ring `K μVF^◇[*]` is not the zero ring, because it admits the
unital specialization homomorphism `vol^◇ : K μVF^◇[*] → ℝ^𝔏 / 𝔉` and `𝔉` is proper. -/
theorem diamondRing_nontrivial :
    Nontrivial (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma) := by
  have : largeP.NeBot := largeP_neBot
  exact (diamondVol hc hv ϖ hU S hS hhens).domain_nontrivial

/-- The unique extension of `vol^◇` to the localization of `K μVF^◇[*]` at a submonoid `T` of
classes whose images under `vol^◇` are units. -/
def diamondVolLoc
    (T : Submonoid (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma))
    (hT : ∀ x ∈ T, IsUnit (diamondVol hc hv ϖ hU S hS hhens x)) :
    Localization T →+* Filter.Germ largeP ℝ :=
  IsLocalization.lift (M := T) (g := diamondVol hc hv ϖ hU S hS hhens) (fun y => hT y.1 y.2)

/-- `diamondVolLoc` extends `diamondVol` along the localization map. -/
theorem diamondVolLoc_comp
    (T : Submonoid (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma))
    (hT : ∀ x ∈ T, IsUnit (diamondVol hc hv ϖ hU S hS hhens x)) :
    (diamondVolLoc hc hv ϖ hU S hS hhens T hT).comp (algebraMap _ (Localization T)) =
      diamondVol hc hv ϖ hU S hS hhens :=
  IsLocalization.lift_comp (fun y => hT y.1 y.2)

/-- `diamondVolLoc` is the unique extension of `diamondVol` to `Localization T`. -/
theorem diamondVolLoc_unique
    (T : Submonoid (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma))
    (hT : ∀ x ∈ T, IsUnit (diamondVol hc hv ϖ hU S hS hhens x))
    (g : Localization T →+* Filter.Germ largeP ℝ)
    (hg : g.comp (algebraMap _ (Localization T)) = diamondVol hc hv ϖ hU S hS hhens) :
    g = diamondVolLoc hc hv ϖ hU S hS hhens T hT :=
  IsLocalization.ringHom_ext T (hg.trans (diamondVolLoc_comp hc hv ϖ hU S hS hhens T hT).symm)

/-- **After Corollary 5.7**: the localization of `K μVF^◇[*]` at any submonoid of classes whose
images under `vol^◇` are invertible is not the zero ring. -/
theorem diamondRing_loc_nontrivial
    (T : Submonoid (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma))
    (hT : ∀ x ∈ T, IsUnit (diamondVol hc hv ϖ hU S hS hhens x)) :
    Nontrivial (Localization T) := by
  have : largeP.NeBot := largeP_neBot
  exact (diamondVolLoc hc hv ϖ hU S hS hhens T hT).domain_nontrivial

/-- The unique extension of `vol^◇` to the localization `Localization.Away x` at a single class `x`
whose image under `vol^◇` is a unit. -/
def diamondVolLocAway
    (x : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma)
    (hx : IsUnit (diamondVol hc hv ϖ hU S hS hhens x)) :
    Localization.Away x →+* Filter.Germ largeP ℝ :=
  IsLocalization.Away.lift x hx

/-- `diamondVolLocAway` extends `diamondVol` along the localization map. -/
theorem diamondVolLocAway_comp
    (x : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma)
    (hx : IsUnit (diamondVol hc hv ϖ hU S hS hhens x)) :
    (diamondVolLocAway hc hv ϖ hU S hS hhens x hx).comp (algebraMap _ (Localization.Away x)) =
      diamondVol hc hv ϖ hU S hS hhens :=
  IsLocalization.Away.lift_comp x hx

/-- `diamondVolLocAway` is the unique extension of `diamondVol` to `Localization.Away x`. -/
theorem diamondVolLocAway_unique
    (x : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma)
    (hx : IsUnit (diamondVol hc hv ϖ hU S hS hhens x))
    (g : Localization.Away x →+* Filter.Germ largeP ℝ)
    (hg : g.comp (algebraMap _ (Localization.Away x)) = diamondVol hc hv ϖ hU S hS hhens) :
    g = diamondVolLocAway hc hv ϖ hU S hS hhens x hx :=
  IsLocalization.ringHom_ext (Submonoid.powers x)
    (hg.trans (diamondVolLocAway_comp hc hv ϖ hU S hS hhens x hx).symm)

/-- **After Corollary 5.7**: the localization of `K μVF^◇[*]` at any class whose image under
`vol^◇` is invertible is not the zero ring. -/
theorem diamondRing_locAway_nontrivial
    (x : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma)
    (hx : IsUnit (diamondVol hc hv ϖ hU S hS hhens x)) :
    Nontrivial (Localization.Away x) := by
  have : largeP.NeBot := largeP_neBot
  exact (diamondVolLocAway hc hv ϖ hU S hS hhens x hx).domain_nontrivial

/-- **After Corollary 5.7**: the localization of `K μVF^◇[*]` at any set of classes whose images
under `vol^◇` are invertible is not the zero ring. -/
theorem diamondRing_locSet_nontrivial
    (s : Set (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma))
    (hs : ∀ x ∈ s, IsUnit (diamondVol hc hv ϖ hU S hS hhens x)) :
    Nontrivial (Localization (Submonoid.closure s)) :=
  diamondRing_loc_nontrivial hc hv ϖ hU S hS hhens (Submonoid.closure s) (fun y hy => by
    refine Submonoid.closure_induction hs ?_ ?_ hy
    · rw [map_one]; exact isUnit_one
    · intro a b _ _ ha hb; rw [map_mul]; exact ha.mul hb)

/-- **After Corollary 5.7**: `K μVF^◇[*]` is nontrivial, and for every submonoid `T` (in
particular, every single class `x`) whose image under `vol^◇` consists of units, `vol^◇` extends
uniquely to the localization, which is therefore nontrivial. -/
theorem diamond_spec_nontrivial :
    Nontrivial (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma) ∧
    (∀ (T : Submonoid (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
        S.nontrivialDefinableGamma)),
      (∀ x ∈ T, IsUnit (diamondVol hc hv ϖ hU S hS hhens x)) →
      (∃! vol' : Localization T →+* Filter.Germ largeP ℝ,
        vol'.comp (algebraMap _ (Localization T)) = diamondVol hc hv ϖ hU S hS hhens) ∧
      Nontrivial (Localization T)) ∧
    (∀ (x : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
        S.nontrivialDefinableGamma),
      IsUnit (diamondVol hc hv ϖ hU S hS hhens x) →
      (∃! vol' : Localization.Away x →+* Filter.Germ largeP ℝ,
        vol'.comp (algebraMap _ (Localization.Away x)) = diamondVol hc hv ϖ hU S hS hhens) ∧
      Nontrivial (Localization.Away x)) :=
  ⟨diamondRing_nontrivial hc hv ϖ hU S hS hhens,
    fun T hT =>
      ⟨⟨diamondVolLoc hc hv ϖ hU S hS hhens T hT,
        diamondVolLoc_comp hc hv ϖ hU S hS hhens T hT,
        diamondVolLoc_unique hc hv ϖ hU S hS hhens T hT⟩,
       diamondRing_loc_nontrivial hc hv ϖ hU S hS hhens T hT⟩,
    fun x hx =>
      ⟨⟨diamondVolLocAway hc hv ϖ hU S hS hhens x hx,
        diamondVolLocAway_comp hc hv ϖ hU S hS hhens x hx,
        diamondVolLocAway_unique hc hv ϖ hU S hS hhens x hx⟩,
       diamondRing_locAway_nontrivial hc hv ϖ hU S hS hhens x hx⟩⟩

end PointedBase

/-! ## Corollary 5.7 from the primitive pointed setting (`pointedPaperBase`) -/

section PrimitivePointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
  (hsat : Saturated M κ) (hhom : StronglyHomogeneous M κ)
  (ϖ : Transfer.VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
  (hin : HenselizationInput ϖ)

/-- The specialization ring homomorphism `vol^◇ : K μVF^◇[*] → ℝ^𝔏 / 𝔉` over `𝕊_ϖ = dcl(ϖ)`
(`pointedPaperBase`), constructed from the primitive pointed setting and
`HenselizationInput ϖ` alone. -/
def diamondVolPointed :
    let S := pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
    Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma →+* Filter.Germ largeP ℝ :=
  diamondVol hc hv ϖ.val (modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1)
    (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
    (pointedPaperBase_base hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
    (pointedBase_isHenselian hc ϖ h00 hκ hsat hϖ hϖ1 hin)

/-- The specialization ring homomorphism `ev^db : K μRV^db[*] / J_var → ℝ^𝔏 / 𝔉` over
`𝕊_ϖ = dcl(ϖ)` (`pointedPaperBase`), constructed from the primitive pointed setting and
`HenselizationInput ϖ` alone. -/
def diamondEvPointed :
    Theorem726.QRV (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin).base →+*
      Filter.Germ largeP ℝ :=
  diamondEv hc hv ϖ.val (modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1)
    (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
    (pointedPaperBase_base hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
    (pointedBase_isHenselian hc ϖ h00 hκ hsat hϖ hϖ1 hin)

/-- **Corollary 5.7** (named pointed maps): over `𝕊_ϖ = dcl(ϖ)` (`pointedPaperBase`), the named
maps `diamondVolPointed` and `diamondEvPointed` satisfy the clauses of
`diamond_spec_measured_pointed`: the VF and original-coordinate RV value laws (taking the paper's
domain bound only), `vol^◇ = ev^db ∘ ∫^◇`, and existence of parameter-free quantifier-free codes. -/
theorem diamond_spec_pointed_spec :
    let S := pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
    let volD := diamondVolPointed hc hv h00 hκ hsat hhom ϖ hϖ hϖ1 hin
    let evD := diamondEvPointed hc hv h00 hκ hsat hhom ϖ hϖ hϖ1 hin
    (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 0 0 k),
      c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams
        (Corollary727.forgetMVF S.toGammaGroundContext hc A) →
      (∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤) ∧
        volD (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) =
          ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
            PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) ∧
    (∀ {k : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k)
      (hdb : DiamondIntegral.Section2.RVValueDoublyBounded U.object.domain.carrier)
      (c : RVCode 0 0 k),
      c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams
        (Corollary727.forgetMRV S.toGammaGroundContext hc U) →
      (∀ᶠ L in largeP, c.evL L Fin.elim0 Fin.elim0 < ⊤) ∧
        evD (Ideal.Quotient.mk _
            (RVBoundedRing.objectClass
              (ChartOfMeasured.objOf hc S.base U
                ((measuredRV_doublyBounded_iff hc S U).mpr hdb)))) =
          ((fun L : PointedLocalField => (c.evL L Fin.elim0 Fin.elim0).toReal :
            PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) ∧
    (∀ {k : ℕ} (a : BoundedClasses.Obj (BT S.base) k) (c : RVCode 0 0 k),
      c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams
        (Corollary727.forgetMRV S.toGammaGroundContext hc
          (MeasuredRVBridge.toMeasured hc a.toChart)) →
      (∀ᶠ L in largeP, c.evL L Fin.elim0 Fin.elim0 < ⊤) ∧
        evD (Ideal.Quotient.mk _ (RVBoundedRing.objectClass a)) =
          ((fun L : PointedLocalField => (c.evL L Fin.elim0 Fin.elim0).toReal :
            PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) ∧
    volD = evD.comp (diamondIntegral hc hv S).toRingHom ∧
    (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k),
      ∃ c : VFCode 0 0 k, c.IsQF ∧ c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams
        (Corollary727.forgetMVF S.toGammaGroundContext hc A)) ∧
    (∀ {k : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k),
      ∃ c : RVCode 0 0 k, c.IsQF ∧ c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams
        (Corollary727.forgetMRV S.toGammaGroundContext hc U)) := by
  let S := pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
  have hU : ModelsTheory ϖ.val ACVFpt := modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1
  have hS : S.base = pointedBase hc ϖ.val :=
    pointedPaperBase_base hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
  have hhens : Section3.IsHenselian S.base :=
    pointedBase_isHenselian hc ϖ h00 hκ hsat hϖ hϖ1 hin
  exact ⟨fun A c hcq hcA => diamondVol_spec hc hv ϖ.val hU S hS hhens A c hcq hcA,
    fun U hdb c hcq hcU => diamondEv_spec hc hv ϖ.val hU S hS hhens U hdb c hcq hcU,
    fun a c hcq hcU => diamondEv_spec_chart hc hv ϖ.val hU S hS hhens a c hcq hcU,
    diamondVol_eq_comp_integral hc hv ϖ.val hU S hS hhens,
    fun A => exists_vfCode_paramFree hc ϖ.val hU S hS
      (Corollary727.forgetMVF S.toGammaGroundContext hc A),
    fun U => exists_rvCode_paramFree hc ϖ.val hU S hS
      (Corollary727.forgetMRV S.toGammaGroundContext hc U)⟩

/-- **Corollary 5.7** from the primitive pointed setting and the Engler–Prestel henselization
input (`HenselizationInput ϖ`) alone: over `𝕊_ϖ = dcl(ϖ)` (`pointedPaperBase`), `vol_L` and
`ev_L` induce ring homomorphisms `vol^◇ : K μVF^◇[*] → ℝ^𝔏 / 𝔉` and
`ev^db : K μRV^db[*] / J_var → ℝ^𝔏 / 𝔉` with `vol^◇ = ev^db ∘ ∫^◇`, accepting any
parameter-free quantifier-free code realizing a proper-invariant VF object or a measured RV object
with doubly bounded domain / bounded chart in its original coordinates, and every such object
admits such a code. -/
theorem diamond_spec_measured_pointed :
    let S := pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
    ∃ (volD : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
          S.nontrivialDefinableGamma →+* Filter.Germ largeP ℝ)
      (evD : Theorem726.QRV S.base →+* Filter.Germ largeP ℝ),
      (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 0 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams
          (Corollary727.forgetMVF S.toGammaGroundContext hc A) →
        (∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤) ∧
          volD (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) =
            ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
              PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) ∧
      (∀ {k : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k)
        (hdb : DiamondIntegral.Section2.RVValueDoublyBounded U.object.domain.carrier)
        (c : RVCode 0 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams
          (Corollary727.forgetMRV S.toGammaGroundContext hc U) →
        (∀ᶠ L in largeP, c.evL L Fin.elim0 Fin.elim0 < ⊤) ∧
          evD (Ideal.Quotient.mk _
              (RVBoundedRing.objectClass
                (ChartOfMeasured.objOf hc S.base U
                  ((measuredRV_doublyBounded_iff hc S U).mpr hdb)))) =
            ((fun L : PointedLocalField => (c.evL L Fin.elim0 Fin.elim0).toReal :
              PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) ∧
      (∀ {k : ℕ} (a : BoundedClasses.Obj (BT S.base) k) (c : RVCode 0 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams
          (Corollary727.forgetMRV S.toGammaGroundContext hc
            (MeasuredRVBridge.toMeasured hc a.toChart)) →
        (∀ᶠ L in largeP, c.evL L Fin.elim0 Fin.elim0 < ⊤) ∧
          evD (Ideal.Quotient.mk _ (RVBoundedRing.objectClass a)) =
            ((fun L : PointedLocalField => (c.evL L Fin.elim0 Fin.elim0).toReal :
              PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) ∧
      volD = evD.comp (diamondIntegral hc hv S).toRingHom ∧
      (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k),
        ∃ c : VFCode 0 0 k, c.IsQF ∧ c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams
          (Corollary727.forgetMVF S.toGammaGroundContext hc A)) ∧
      (∀ {k : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k),
        ∃ c : RVCode 0 0 k, c.IsQF ∧ c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams
          (Corollary727.forgetMRV S.toGammaGroundContext hc U)) := by
  let S := pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
  have hU : ModelsTheory ϖ.val ACVFpt := modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1
  have hS : S.base = pointedBase hc ϖ.val :=
    pointedPaperBase_base hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
  have hhens : Section3.IsHenselian S.base :=
    pointedBase_isHenselian hc ϖ h00 hκ hsat hϖ hϖ1 hin
  obtain ⟨volD, evD, hvol, hev, hchart, hcomp⟩ :=
    diamond_spec_measured hc hv ϖ.val hU S hS hhens
  exact ⟨volD, evD, hvol, hev, hchart, hcomp,
    fun A => exists_vfCode_paramFree hc ϖ.val hU S hS
      (Corollary727.forgetMVF S.toGammaGroundContext hc A),
    fun U => exists_rvCode_paramFree hc ϖ.val hU S hS
      (Corollary727.forgetMRV S.toGammaGroundContext hc U)⟩

/-- **After Corollary 5.7** from the primitive pointed setting and the Engler–Prestel
henselization input (`HenselizationInput ϖ`) alone: over `𝕊_ϖ = dcl(ϖ)` (`pointedPaperBase`),
`K μVF^◇[*]` is nontrivial, and for every submonoid `T` (in particular, every single class `x`)
whose image under `vol^◇` consists of units, `vol^◇` extends uniquely to the localization,
which is therefore nontrivial. -/
theorem diamond_spec_nontrivial_pointed :
    let S := pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
    let volD := diamondVolPointed hc hv h00 hκ hsat hhom ϖ hϖ hϖ1 hin
    Nontrivial (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma) ∧
    (∀ (T : Submonoid (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
        S.nontrivialDefinableGamma)),
      (∀ x ∈ T, IsUnit (volD x)) →
      (∃! vol' : Localization T →+* Filter.Germ largeP ℝ,
        vol'.comp (algebraMap _ (Localization T)) = volD) ∧
      Nontrivial (Localization T)) ∧
    (∀ (x : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
        S.nontrivialDefinableGamma),
      IsUnit (volD x) →
      (∃! vol' : Localization.Away x →+* Filter.Germ largeP ℝ,
        vol'.comp (algebraMap _ (Localization.Away x)) = volD) ∧
      Nontrivial (Localization.Away x)) :=
  diamond_spec_nontrivial hc hv ϖ.val (modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1)
    (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
    (pointedPaperBase_base hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
    (pointedBase_isHenselian hc ϖ h00 hκ hsat hϖ hϖ1 hin)

end PrimitivePointed

/-! ## After Corollary 5.7: bounded retraction over an arbitrary base -/

section BoundedRetraction

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (S : PaperBase M)

private theorem bt_gamma_small : Cardinal.mk (BT S.base).gamma < S.κ := by
  change Cardinal.mk (∅ : Set (Γ M)) < S.κ
  rw [Cardinal.mk_eq_zero]
  exact Cardinal.aleph0_pos.trans S.uncountable

/-- The graded bounded RV retraction `K μRV^db[*] → K̄ RES[*]` of Forey–Yin, Proposition 4.15,
over an arbitrary `PaperBase`. -/
def diamondGradedBoundedRetractionRV :
    GradedRingHom (RVBoundedGrading.gradedPiece (BT S.base))
      (RESReductionGradings.ordinaryPiece (BT S.base)) :=
  RVT001OrdinaryDescent.gradedBoundedEvaluation S.model00
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
    S.uncountable.le S.saturated (BT S.base) S.small (bt_gamma_small S)
    S.nontrivialDefinableGamma
    (Section3T001Integration.ordinary (hc := hc) S.uncountable.le S.saturated S.model00
      S.small (bt_gamma_small S) S.nontrivialDefinableGamma)
    EulerKind.bounded

/-- The underlying ring homomorphism `K μRV^db[*] → K̄ RES[*]` of Forey–Yin, Proposition 4.15. -/
def diamondRetractionRV :
    RVBoundedRing.Ring (BT S.base) →+* RESOrdinaryReduction.ReducedRing (BT S.base) :=
  RVT001OrdinaryDescent.boundedEvaluation S.model00
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
    S.uncountable.le S.saturated (BT S.base) S.small (bt_gamma_small S)
    S.nontrivialDefinableGamma
    (Section3T001Integration.ordinary (hc := hc) S.uncountable.le S.saturated S.model00
      S.small (bt_gamma_small S) S.nontrivialDefinableGamma)
    EulerKind.bounded

/-- The bounded RV retraction kills the radius ideal `(P_Γ)` (Forey–Yin, Proposition 4.15). -/
theorem diamondRetractionRV_kills_radiusIdeal :
    RVRadiusIdeal.radiusIdeal (BT S.base) ≤ RingHom.ker (diamondRetractionRV hc S) :=
  RVT001OrdinaryDescent.radiusIdeal_le_kernel S.model00
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
    S.uncountable.le S.saturated (BT S.base) S.small (bt_gamma_small S)
    S.nontrivialDefinableGamma
    (Section3T001Integration.ordinary (hc := hc) S.uncountable.le S.saturated S.model00
      S.small (bt_gamma_small S) S.nontrivialDefinableGamma)
    EulerKind.bounded

/-- The bounded RV retraction kills the relative annular ideal `J_var` (Forey–Yin, Lemma 4.18). -/
theorem diamondRetractionRV_kills_manuscriptIdeal :
    RelativeAnnularGenerators.manuscriptIdeal (BT S.base) ≤
      RingHom.ker (diamondRetractionRV hc S) :=
  Section4LinkedRemarks.manuscript_section4_compatibility_discharged hc S.model00
    S.uncountable.le S.saturated (BT S.base) S.small (bt_gamma_small S)
    S.nontrivialDefinableGamma

/-- The bounded retraction factored through `K μRV^db[*] / J_var` (Forey–Yin, Lemma 4.18). -/
def diamondRetractionQRV :
    Theorem726.QRV S.base →+* RESOrdinaryReduction.ReducedRing (BT S.base) :=
  (RelativeAnnularQuotient.evaluation hc S.model00
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
    S.uncountable.le S.saturated (BT S.base) S.small (bt_gamma_small S)
    S.nontrivialDefinableGamma EulerKind.bounded).comp
  (Ideal.quotEquivOfEq
    (RelativeAnnularConverse.ideal_eq_manuscriptIdeal (B := BT S.base)).symm).toRingHom

/-- On quotient classes `[x] mod J_var`, `diamondRetractionQRV` agrees with `diamondRetractionRV`. -/
theorem diamondRetractionQRV_mk (x : RVBoundedRing.Ring (BT S.base)) :
    diamondRetractionQRV hc S (Ideal.Quotient.mk _ x) = diamondRetractionRV hc S x := by
  change RelativeAnnularQuotient.evaluation hc S.model00 _ S.uncountable.le S.saturated
    (BT S.base) S.small (bt_gamma_small S) S.nontrivialDefinableGamma EulerKind.bounded
    (Ideal.quotEquivOfEq _ (Ideal.Quotient.mk _ x)) = _
  rw [Ideal.quotEquivOfEq_mk]
  rfl

/-- On residue classes modulo `J_var`, `diamondRetractionQRV` restricts to
`RESOrdinaryReduction.forget` (`RelativeAnnularQuotient.evaluation_res`). -/
theorem diamondRetractionQRV_res (x : RESChartRing.Ring (BT S.base)) :
    diamondRetractionQRV hc S (Ideal.Quotient.mk _ (RVBoundedMaps.ofRES (BT S.base) x)) =
      RESOrdinaryReduction.forget (BT S.base) x := by
  change RelativeAnnularQuotient.evaluation hc S.model00 _ S.uncountable.le S.saturated
    (BT S.base) S.small (bt_gamma_small S) S.nontrivialDefinableGamma EulerKind.bounded
    (Ideal.quotEquivOfEq _ (Ideal.Quotient.mk _ (RVBoundedMaps.ofRES (BT S.base) x))) = _
  rw [Ideal.quotEquivOfEq_mk]
  exact RelativeAnnularQuotient.evaluation_res hc S.model00
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
    S.uncountable.le S.saturated (BT S.base) S.small (bt_gamma_small S)
    S.nontrivialDefinableGamma EulerKind.bounded x

/-- For a measured RV object `U` with doubly bounded domain, the bounded integral sends `[μ𝕃 U]`
to the quotient class of `ChartOfMeasured.objOf hc S.base U …`. -/
theorem diamondIntegral_liftObject {k : ℕ}
    (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k)
    (hdb : DiamondIntegral.Section2.RVValueDoublyBounded U.object.domain.carrier) :
    (diamondIntegral hc hv S)
        (DiamondRing.ringClass G hc (diamondUnit hc hv S) (diamondLiftMeasured hc hv S U hdb)) =
      Ideal.Quotient.mk _
        (RVBoundedRing.objectClass
          (ChartOfMeasured.objOf hc S.base U
            ((measuredRV_doublyBounded_iff hc S U).mpr hdb))) := by
  let hdb' : U.doublyBounded := (measuredRV_doublyBounded_iff hc S U).mpr hdb
  have hlift := ChartOfMeasured.liftCls_objOf (G := G) hc S.model00 S.uncountable S.saturated
    S.base S.small S.nontrivialDefinableGamma hv S.fieldBase (S.fieldBase_nontrivial hv) U hdb'
  have hdeg := congrArg (DiamondRing.degreeHom G hc (diamondUnit hc hv S) k) hlift
  rw [DiamondRing.degreeHom_vfClass] at hdeg
  have hcls : DiamondRing.degreeHom G hc (diamondUnit hc hv S) k
      (diamondLiftClass hc hv S k (BoundedClasses.cls (ChartOfMeasured.objOf hc S.base U hdb'))) =
      diamondLiftRing hc hv S (RVBoundedRing.objectClass (ChartOfMeasured.objOf hc S.base U hdb')) := by
    rw [LiftClasses.liftCls_cls, DiamondRing.degreeHom_vfClass]
    exact (Theorem726.liftRing_objectClass G S.model00 hc S.uncountable S.saturated hv
      S.base S.small S.nontrivialDefinableGamma S.fieldBase (S.fieldBase_nontrivial hv) _ _).symm
  have hEq : DiamondRing.ringClass G hc (diamondUnit hc hv S) (diamondLiftMeasured hc hv S U hdb) =
      diamondLiftRing hc hv S (RVBoundedRing.objectClass (ChartOfMeasured.objOf hc S.base U hdb')) :=
    hdeg.symm.trans hcls
  rw [hEq, ← diamondIntegral_symm_mk hc hv S, RingEquiv.apply_symm_apply]

/-- **After Corollary 5.7**: the bounded retraction `K μVF^◇[*] → K̄ RES[*]` of Forey–Yin
(Proposition 4.15 and Lemma 4.18, composed with the bounded integral `∫^◇` of Theorem 7.26),
defined over every `PaperBase`. -/
def diamondRetraction :
    Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma →+*
    RESOrdinaryReduction.ReducedRing (BT S.base) :=
  (RelativeAnnularQuotient.evaluation hc S.model00
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
    S.uncountable.le S.saturated (BT S.base) S.small (bt_gamma_small S)
    S.nontrivialDefinableGamma EulerKind.bounded).comp
  (Theorem726.theorem_7_26_graded G S.model00 hc S.uncountable S.saturated hv S.base S.small
    S.nontrivialDefinableGamma S.fieldBase (S.fieldBase_nontrivial hv)).toRingHom

/-- `diamondRetraction` is the composite of `diamondRetractionQRV` with `diamondIntegral`. -/
theorem diamondRetraction_eq_comp_integral :
    diamondRetraction hc hv S =
      (diamondRetractionQRV hc S).comp (diamondIntegral hc hv S).toRingHom :=
  rfl

/-- On the lift `μ𝕃(x)` of any doubly bounded RV class `x`, `diamondRetraction` agrees with
Proposition 4.15's bounded RV retraction `diamondRetractionRV x`. -/
theorem diamondRetraction_liftRing (x : RVBoundedRing.Ring (BT S.base)) :
    diamondRetraction hc hv S (diamondLiftRing hc hv S x) = diamondRetractionRV hc S x := by
  rw [diamondRetraction_eq_comp_integral, RingHom.comp_apply,
    ← diamondIntegral_symm_mk hc hv S x]
  change diamondRetractionQRV hc S
    ((diamondIntegral hc hv S) ((diamondIntegral hc hv S).symm (Ideal.Quotient.mk _ x))) = _
  rw [RingEquiv.apply_symm_apply, diamondRetractionQRV_mk]

/-- Value of `diamondRetraction` on the generator `[μ𝕃(a)]` of a bounded RV chart `a`. -/
theorem diamondRetraction_liftObject {k : ℕ} (a : BoundedClasses.Obj (BT S.base) k) :
    diamondRetraction hc hv S
        (DiamondRing.ringClass G hc (diamondUnit hc hv S) (diamondLiftObject hc hv S a)) =
      diamondRetractionRV hc S (RVBoundedRing.objectClass a) := by
  have h := Theorem726.liftRing_objectClass G S.model00 hc S.uncountable S.saturated hv
    S.base S.small S.nontrivialDefinableGamma S.fieldBase (S.fieldBase_nontrivial hv)
    (Theorem726.liftProductHyp G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma) a
  rw [← h, diamondRetraction_liftRing]

/-- Value of `diamondRetraction` on the lift `[μ𝕃 U]` of a measured RV object `U` with doubly
bounded domain. -/
theorem diamondRetraction_liftMeasured {k : ℕ}
    (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k)
    (hdb : DiamondIntegral.Section2.RVValueDoublyBounded U.object.domain.carrier) :
    diamondRetraction hc hv S
        (DiamondRing.ringClass G hc (diamondUnit hc hv S) (diamondLiftMeasured hc hv S U hdb)) =
      diamondRetractionRV hc S
        (RVBoundedRing.objectClass
          (ChartOfMeasured.objOf hc S.base U
            ((measuredRV_doublyBounded_iff hc S U).mpr hdb))) := by
  rw [diamondRetraction_eq_comp_integral, RingHom.comp_apply]
  change diamondRetractionQRV hc S ((diamondIntegral hc hv S) _) = _
  rw [diamondIntegral_liftObject hc hv S U hdb, diamondRetractionQRV_mk]

/-- On lifted residue classes `μ𝕃(x)` (`x ∈ K μRES[*]`), `diamondRetraction` restricts to the
forgetful map `RESOrdinaryReduction.forget : K μRES[*] → K̄ RES[*]`. -/
theorem diamondRetraction_ofRES (x : RESChartRing.Ring (BT S.base)) :
    diamondRetraction hc hv S (diamondLiftRing hc hv S (RVBoundedMaps.ofRES (BT S.base) x)) =
      RESOrdinaryReduction.forget (BT S.base) x := by
  rw [diamondRetraction_liftRing]
  exact RVT001OrdinaryDescent.boundedEvaluation_res S.model00
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
    S.uncountable.le S.saturated (BT S.base) S.small (bt_gamma_small S)
    S.nontrivialDefinableGamma
    (Section3T001Integration.ordinary (hc := hc) S.uncountable.le S.saturated S.model00
      S.small (bt_gamma_small S) S.nontrivialDefinableGamma)
    EulerKind.bounded x

/-- On the lift of a residue chart `r : RESChart (BT S.base) k`, `diamondRetraction` returns its
class in `K̄ RES[*]`. -/
theorem diamondRetraction_resChart {k : ℕ} (r : RVMeasuredCharts.RESChart (BT S.base) k) :
    diamondRetraction hc hv S
        (DiamondRing.ringClass G hc (diamondUnit hc hv S)
          (diamondLiftObject hc hv S (RVBoundedCharts.ofRES r))) =
      RESOrdinaryReduction.quotient (BT S.base) (RESOrdinaryRing.objectClass r) := by
  rw [diamondRetraction_liftObject, ← RVBoundedMaps.ofRES_class,
    ← diamondRetraction_liftRing hc hv S, diamondRetraction_ofRES,
    RESOrdinaryReduction.forget_objectClass]

/-- `diamondRetraction` preserves degrees: every homogeneous element `y` of degree `k` in
`K μVF^◇[*]` maps into the degree-`k` piece of `K̄ RES[*]`. -/
theorem diamondRetraction_mem_piece {k : ℕ}
    {y : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma}
    (hy : y ∈ diamondVFPiece hc hv S k) :
    diamondRetraction hc hv S y ∈ RESReductionGradings.ordinaryPiece (BT S.base) k := by
  rw [diamondVFPiece_eq_closure hc hv S k] at hy
  refine AddSubgroup.closure_induction
    (p := fun z _ => diamondRetraction hc hv S z ∈ RESReductionGradings.ordinaryPiece (BT S.base) k)
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨A, rfl⟩
    obtain ⟨a, ha⟩ := exists_diamond_chart_lift hc hv S A
    rw [DiamondRing.ringClass_iso G hc _ ha, diamondRetraction_liftObject]
    exact (diamondGradedBoundedRetractionRV hc S).map_mem (RVBoundedGrading.class_mem (BT S.base) a)
  · rw [map_zero]
    exact zero_mem _
  · intro x₁ x₂ _ _ hx₁ hx₂
    rw [map_add]
    exact add_mem hx₁ hx₂
  · intro x₁ _ hx₁
    rw [map_neg]
    exact neg_mem hx₁

/-- On every generator `[A]` of degree `k` (`A : μVF^◇[k]`), `diamondRetraction` lands in the
degree-`k` piece of `K̄ RES[*]`. -/
theorem diamondRetraction_ringClass_mem_piece {k : ℕ}
    (A : DiamondCategory.VFObject (S.base : Set M) k) :
    diamondRetraction hc hv S (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) ∈
      RESReductionGradings.ordinaryPiece (BT S.base) k :=
  diamondRetraction_mem_piece hc hv S (diamondRingClass_mem_piece hc hv S A)

/-- `diamondRetraction : K μVF^◇[*] → K̄ RES[*]` is surjective. -/
theorem diamondRetraction_surjective :
    Function.Surjective (diamondRetraction hc hv S) := by
  intro y
  obtain ⟨x, hx⟩ := Section4LinkedRemarks.ordinaryBoundedEvaluation_surjective hc S.model00
    S.uncountable.le S.saturated (BT S.base) S.small (bt_gamma_small S)
    S.nontrivialDefinableGamma EulerKind.bounded y
  exact ⟨diamondLiftRing hc hv S x, (diamondRetraction_liftRing hc hv S x).trans hx⟩

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

include S in
/-- The residue field of a model of `ACVF_{0,0}` is infinite (characteristic zero). -/
theorem modelResidue_infinite : Infinite (ModelResidue M) := by
  have : CharZero (ModelResidue M) :=
    SpecialTransformations.Section7.residueField_charZero_of_model00
      Values.presentationValuation Values.presentation_compatible S.model00
  infer_instance

/-- Composing `diamondRetraction` with `RESOrdinaryResidueTrace.reducedTrace` gives a ring
homomorphism from `K μVF^◇[*]` into the pure residue-field Grothendieck ring
`FieldDefinableRing.Ring (ModelResidue M)`, over every `PaperBase`. -/
def diamondResidueTrace :
    Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma →+*
    FieldDefinableRing.Ring (ModelResidue M) :=
  letI : Infinite (ModelResidue M) := modelResidue_infinite S
  (RESOrdinaryResidueTrace.reducedTrace hc (BT S.base)).comp (diamondRetraction hc hv S)

/-- Value of `diamondResidueTrace` on the lift of a residue chart `r`: its class in the pure
residue-field Grothendieck ring `FieldDefinableRing.Ring (ModelResidue M)`. -/
theorem diamondResidueTrace_resChart {k : ℕ} (r : RVMeasuredCharts.RESChart (BT S.base) k) :
    diamondResidueTrace hc hv S
        (DiamondRing.ringClass G hc (diamondUnit hc hv S)
          (diamondLiftObject hc hv S (RVBoundedCharts.ofRES r))) =
      @RVResidueIsomorphisms.value M _ _ hc (modelResidue_infinite S) (BT S.base) k r := by
  have : Infinite (ModelResidue M) := modelResidue_infinite S
  change RESOrdinaryResidueTrace.reducedTrace hc (BT S.base)
    (diamondRetraction hc hv S _) = _
  rw [diamondRetraction_resChart]
  exact RESOrdinaryResidueTrace.trace_objectClass hc (BT S.base) r

/-- `diamondResidueTrace` sends the lifted residue point class to `1`. -/
theorem diamondResidueTrace_point :
    diamondResidueTrace hc hv S
        (DiamondRing.ringClass G hc (diamondUnit hc hv S)
          (diamondLiftObject hc hv S (RVBoundedCharts.ofRES (RESFibreObjects.point (BT S.base))))) =
      1 := by
  have : Infinite (ModelResidue M) := modelResidue_infinite S
  change RESOrdinaryResidueTrace.reducedTrace hc (BT S.base)
    (diamondRetraction hc hv S _) = 1
  rw [diamondRetraction_resChart]
  exact RESOrdinaryResidueTrace.reducedTrace_point hc (BT S.base)

/-- `diamondResidueTrace` sends the lifted residue affine line class (torus plus point) to the
affine line class in `FieldDefinableRing.Ring (ModelResidue M)`. -/
theorem diamondResidueTrace_affine :
    diamondResidueTrace hc hv S
        (diamondLiftRing hc hv S
          (RVBoundedMaps.ofRES (BT S.base) (RESMeasuredReduction.affineClass (BT S.base)))) =
      FieldDefinableRing.affineClass (ModelResidue M) := by
  have : Infinite (ModelResidue M) := modelResidue_infinite S
  change RESOrdinaryResidueTrace.reducedTrace hc (BT S.base)
    (diamondRetraction hc hv S _) = _
  rw [diamondRetraction_ofRES]
  have h : RESOrdinaryReduction.forget (BT S.base) (RESMeasuredReduction.affineClass (BT S.base)) =
      RESAffineLocalization.affineClass (BT S.base) := by
    rw [RESMeasuredReduction.affineClass, map_add, RESOrdinaryReduction.forget_objectClass,
      RESOrdinaryReduction.forget_objectClass]
    rfl
  rw [h]
  exact RESOrdinaryResidueTrace.reducedTrace_affine hc (BT S.base)

/-- **After Corollary 5.7 (bounded retraction over an arbitrary base)**: summary of the bounded
retraction `diamondRetraction : K μVF^◇[*] → K̄ RES[*]` (Forey–Yin, Proposition 4.15 and
Lemma 4.18, composed with `∫^◇`) and its trace `diamondResidueTrace` into the pure residue-field
Grothendieck ring, with their values on generators. -/
theorem diamond_retraction :
    (diamondRetraction hc hv S =
      (diamondRetractionQRV hc S).comp (diamondIntegral hc hv S).toRingHom) ∧
    (∀ x : RVBoundedRing.Ring (BT S.base),
      diamondRetraction hc hv S (diamondLiftRing hc hv S x) = diamondRetractionRV hc S x) ∧
    (∀ {k : ℕ} (a : BoundedClasses.Obj (BT S.base) k),
      diamondRetraction hc hv S
          (DiamondRing.ringClass G hc (diamondUnit hc hv S) (diamondLiftObject hc hv S a)) =
        diamondRetractionRV hc S (RVBoundedRing.objectClass a)) ∧
    (∀ x : RESChartRing.Ring (BT S.base),
      diamondRetraction hc hv S (diamondLiftRing hc hv S (RVBoundedMaps.ofRES (BT S.base) x)) =
        RESOrdinaryReduction.forget (BT S.base) x) ∧
    (∀ {k : ℕ} (r : RVMeasuredCharts.RESChart (BT S.base) k),
      diamondRetraction hc hv S
          (DiamondRing.ringClass G hc (diamondUnit hc hv S)
            (diamondLiftObject hc hv S (RVBoundedCharts.ofRES r))) =
        RESOrdinaryReduction.quotient (BT S.base) (RESOrdinaryRing.objectClass r)) ∧
    (∀ {k : ℕ} {y : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
        S.nontrivialDefinableGamma},
      y ∈ diamondVFPiece hc hv S k →
        diamondRetraction hc hv S y ∈ RESReductionGradings.ordinaryPiece (BT S.base) k) ∧
    Function.Surjective (diamondRetraction hc hv S) ∧
    (∀ {k : ℕ} (r : RVMeasuredCharts.RESChart (BT S.base) k),
      diamondResidueTrace hc hv S
          (DiamondRing.ringClass G hc (diamondUnit hc hv S)
            (diamondLiftObject hc hv S (RVBoundedCharts.ofRES r))) =
        @RVResidueIsomorphisms.value M _ _ hc (modelResidue_infinite S) (BT S.base) k r) :=
  ⟨diamondRetraction_eq_comp_integral hc hv S,
    diamondRetraction_liftRing hc hv S,
    fun a => diamondRetraction_liftObject hc hv S a,
    diamondRetraction_ofRES hc hv S,
    fun r => diamondRetraction_resChart hc hv S r,
    fun hy => diamondRetraction_mem_piece hc hv S hy,
    diamondRetraction_surjective hc hv S,
    fun r => diamondResidueTrace_resChart hc hv S r⟩

end BoundedRetraction

end SpecializingHK.PaperI.Section5
