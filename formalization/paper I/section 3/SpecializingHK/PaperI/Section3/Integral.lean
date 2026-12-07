import SpecializingHK.PaperI.Section3.EmptyTrace
import SpecializingHK.PaperI.Section3.Congruences
import «section 3».GammaMeasuredObjectArrowSurjectivity
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundEqualizers

/-!
# Paper I, §3: the integral on rational-trace quotients (Proposition 3.5)

Over a henselian base `𝕄`, the isomorphism `∫₊^μ : K₊ μVF[k] ≅ K₊ μRV[k] / μI_sp` of Theorem 2.6
(characterized by `∫₊^μ [𝐀] = [𝐔]/μI_sp ↔ [𝐀] = [𝕃𝐔]`) induces a surjective homomorphism
`∫_𝕄 : K₊ μVF[k] / I_𝕄 → K₊ μRV[k] / (I^RV_𝕄 + μI_sp)`.

Proof (paper): for a generating pair `(𝐀, 𝐀')` of `I_𝕄`, split off the common locus
`A₀ = {x ∈ A ∩ A' | ω(x) = ω'(x)}`; the remainders `A ∖ A₀`, `A' ∖ A₀` have empty trace, so the RV
objects representing their integrals have empty trace (`rvTrace_eq_empty_of_hom`) and are
congruent to `0` modulo `I^RV_𝕄`.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section4 (rawMixedSpace)
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section3

open Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable [CharZero (DiamondIntegral.Section2.VF M)]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
variable (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- **Proposition 3.5.** Over a henselian base `𝕄`, `∫₊^μ` induces a surjective homomorphism
`∫_𝕄 : K₊ μVF[k] / I_𝕄 → K₊ μRV[k] / (I^RV_𝕄 + μI_sp)`: `∫_𝕄([𝐀]/I_𝕄) = [𝐔]/(I^RV_𝕄 + μI_sp)`
whenever `∫₊^μ [𝐀] = [𝐔]/μI_sp`, that is, whenever `[𝐀] = [𝕃𝐔]`. -/
theorem exists_traceIntegral (S : PaperBase M) (hS : IsHenselian S.base) (k : ℕ) :
    ∃ Φ : (vfTraceCongruence hc hv S k).Quotient →+ (rvTraceSpecialCongruence hc S k).Quotient,
      Function.Surjective Φ ∧
      ∀ (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k)
        (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k),
        gammaGroundMeasuredVFClass S.toGammaGroundContext.uncountable.le
            S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv A =
          gammaGroundMeasuredVFClass S.toGammaGroundContext.uncountable.le
            S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv
            (gammaGroundMeasuredObjectLift U) →
        Φ ((vfTraceCongruence hc hv S k).mk' (gammaGroundMeasuredVFClass
            S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
            S.toGammaGroundContext.small_real hv A)) =
          (rvTraceSpecialCongruence hc S k).mk' (gammaGroundMeasuredRVClass U) := by
  let C := S.toGammaGroundContext
  let J := rvTraceSpecialCongruence hc S k
  let vfClass (A : GammaGroundMeasuredVFData hc C.base k) :=
    gammaGroundMeasuredVFClass C.uncountable.le C.saturated C.small_real hv A
  obtain ⟨L, hLclass, hLsurj, hLker⟩ := theorem_2_6 hc hv S k
  have hKer : AddCon.ker L ≤ AddCon.ker J.mk' := by
    rw [AddCon.mk'_ker, ← hLker]
    exact le_sup_right
  let e := AddCon.quotientKerEquivOfSurjective L hLsurj
  let ψ := ((AddCon.ker L).lift J.mk' hKer).comp e.symm.toAddMonoidHom
  have hψ (y : GammaGroundMeasuredRVKPlus hc C.base k) : ψ (L y) = J.mk' y := by
    have he : e ((AddCon.ker L).mk' y) = L y := rfl
    change (AddCon.ker L).lift J.mk' hKer (e.symm (L y)) = J.mk' y
    rw [← he, e.symm_apply_apply, AddCon.lift_mk']

  have hEmpty (B : GammaGroundMeasuredVFData hc C.base k)
      (hB : trace B.domain.carrier (S.base : Set M) = ∅) : ψ (vfClass B) = 0 := by
    obtain ⟨W, ⟨F⟩⟩ :=
      gammaMeasuredVFObject_arrow_preimage C.uncountable C.saturated C.model00 C.small_real hv B
    have hW := rvTrace_eq_empty_of_hom hc hv S hS B W F hB
    let E := GammaGroundMeasuredRVObject.empty hc C.base k
    have hE : rvTrace E.underlying.domain.carrier (S.base : Set M) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hu => hu.1
    have hPair : RVTracePair hc S W E := by
      unfold RVTracePair
      rw [hW, hE]
      exact ⟨fun _ hu => hu.elim, fun _ hu => hu.elim, fun _ _ hu => hu.elim⟩
    have hRel : rvTraceCongruence hc S k (gammaGroundMeasuredRVClass W)
        (gammaGroundMeasuredRVClass E) := by
      apply AddCon.le_addConGen
      exact ⟨W, E, hPair, rfl, rfl⟩
    have hJ : J (gammaGroundMeasuredRVClass W) (gammaGroundMeasuredRVClass E) :=
      (le_sup_left : rvTraceCongruence hc S k ≤ J) hRel
    have hIso : vfClass B = L (gammaGroundMeasuredRVClass W) :=
      (gammaGroundMeasuredVFClass_iso C.uncountable.le C.saturated C.small_real hv F).trans
        (hLclass W).symm
    rw [hIso, hψ]
    calc
      J.mk' (gammaGroundMeasuredRVClass W) = J.mk' (gammaGroundMeasuredRVClass E) := J.eq.mpr hJ
      _ = 0 := by rw [gammaGroundMeasuredRVClass_empty, map_zero]

  have hTracePair (A A' : GammaGroundMeasuredVFData hc C.base k) (hPair : VFTracePair hc S A A') :
      ψ (vfClass A) = ψ (vfClass A') := by
    by_cases harity : A.arity = A'.arity
    · rcases A with ⟨m, D, hD, ω⟩
      rcases A' with ⟨m', D', hD', ω'⟩
      change m = m' at harity
      subst m'
      let A : GammaGroundMeasuredVFData hc C.base k := ⟨m, D, hD, ω⟩
      let A' : GammaGroundMeasuredVFData hc C.base k := ⟨m, D', hD', ω'⟩
      change VFTracePair hc S A A' at hPair
      change ψ (vfClass A) = ψ (vfClass A')
      let I := D.inter D'
      let f := ω.comp (GammaGroundMap.inclusion (A := I) (B := D) (fun _ hp => hp.1))
      let f' := ω'.comp (GammaGroundMap.inclusion (A := I) (B := D') (fun _ hp => hp.2))
      let X := f.equalizer f'
      have hX : X.carrier ⊆ D.carrier := fun _ hp => (f.equalizer_subset f' hp).1
      have hX' : X.carrier ⊆ D'.carrier := fun _ hp => (f.equalizer_subset f' hp).2
      have hRestrict : A.restrict X hX = A'.restrict X hX' := by
        unfold GammaGroundMeasuredVFData.restrict
        congr 1
        apply GammaGroundMap.ext
        intro p
        apply Subtype.ext
        obtain ⟨q, hqp, hform⟩ := p.property
        have hq : q = ⟨p.val, hX p.property, hX' p.property⟩ := Subtype.ext hqp
        subst q
        exact hform
      have hRational (p : _) (hp : p ∈ trace D.carrier (S.base : Set M)) : p ∈ X.carrier := by
        obtain ⟨p', hp', hpp'⟩ := hPair.1 p hp
        rcases (sameMixed_iff_eq p p').mp hpp' with rfl
        refine ⟨⟨p, hp.1, hp'.1⟩, rfl, ?_⟩
        apply (Equiv.cast (gammaCarrier hc)).injective
        exact hPair.2.2 ⟨p, hp.1⟩ ⟨p, hp'.1⟩ hp hpp'
      have hComplement : trace (D.sdiff X).carrier (S.base : Set M) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact hp.1.2 (hRational p ⟨hp.1.1, hp.2⟩)
      have hComplement' : trace (D'.sdiff X).carrier (S.base : Set M) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro p' hp'
        obtain ⟨p, hp, hpp'⟩ := hPair.2.1 p' ⟨hp'.1.1, hp'.2⟩
        rcases (sameMixed_iff_eq p p').mp hpp' with rfl
        exact hp'.1.2 (hRational _ hp)
      have hScissor (B : GammaGroundMeasuredVFData hc C.base k)
          (Y : GammaGroundDefSet hc C.base (rawMixedSpace (M := M) k B.arity))
          (hY : Y.carrier ⊆ B.domain.carrier)
          (hRest : trace (B.domain.sdiff Y).carrier (S.base : Set M) = ∅) :
          ψ (vfClass B) = ψ (vfClass (B.restrict Y hY)) := by
        let rest := B.restrict (B.domain.sdiff Y) (fun _ hp => hp.1)
        have hSplit : vfClass (B.restrict Y hY) + vfClass rest = vfClass B :=
          gammaGroundMeasuredVFClass_scissor C.uncountable.le C.saturated C.small_real hv B Y hY
        calc
          ψ (vfClass B) = ψ (vfClass (B.restrict Y hY) + vfClass rest) :=
            congrArg ψ hSplit.symm
          _ = ψ (vfClass (B.restrict Y hY)) + ψ (vfClass rest) := map_add ψ _ _
          _ = ψ (vfClass (B.restrict Y hY)) + 0 :=
            congrArg (fun z : J.Quotient => ψ (vfClass (B.restrict Y hY)) + z) (hEmpty rest hRest)
          _ = ψ (vfClass (B.restrict Y hY)) := add_zero (ψ (vfClass (B.restrict Y hY)))
      rw [hScissor A X hX hComplement, hScissor A' X hX' hComplement', hRestrict]
    · have hA : trace A.domain.carrier (S.base : Set M) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨p', _, he⟩ := hPair.1 p hp
        exact harity he.arity_eq
      have hA' : trace A'.domain.carrier (S.base : Set M) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro p' hp'
        obtain ⟨p, _, he⟩ := hPair.2.1 p' hp'
        exact harity he.arity_eq
      rw [hEmpty A hA, hEmpty A' hA']

  let I := vfTraceCongruence hc hv S k
  have hI : I ≤ AddCon.ker ψ := by
    apply AddCon.addConGen_le.mpr
    rintro _ _ ⟨A, A', hPair, rfl, rfl⟩
    exact hTracePair A A' hPair
  refine ⟨I.lift ψ hI, ?_, ?_⟩
  · intro z
    obtain ⟨y, rfl⟩ := AddCon.mk'_surjective (c := J) z
    exact ⟨I.mk' (L y), (AddCon.lift_mk' hI (L y)).trans (hψ y)⟩
  · intro A U hA
    have hEq : vfClass A = L (gammaGroundMeasuredRVClass U) := hA.trans (hLclass U).symm
    change I.lift ψ hI (I.mk' (vfClass A)) = J.mk' (gammaGroundMeasuredRVClass U)
    rw [AddCon.lift_mk', hEq, hψ]

end SpecializingHK.PaperI.Section3
