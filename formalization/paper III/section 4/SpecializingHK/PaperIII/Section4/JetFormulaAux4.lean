import SpecializingHK.PaperIII.Section4.Setting
import SpecializingHK.PaperI.Section5.Diamond
import «section 6».DiamondSurjectivity
import FourierSection2.BoundedSetting

/-! The special covariant chain supplied by the preparation of a diamond object. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section5
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section7
open DiamondIntegral.Section6.DiamondCategory DiamondIntegral.Section6.DiamondLift
open DiamondIntegral.Section6.DiamondSurjectivity
open FourierSection2

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

private theorem liftData_form {n : ℕ}
    (A : VFObject (L.S.base : Set M) n)
    {ω : Map A.carrier (DefSet.univ (rawGammaPresentation (M := M)) (L.S.base : Set M))}
    (hω : ∀ p, (ω p).val = (A.form p).val)
    (D : MeasuredRVLiftData (G := ModelValueGroup M) A.carrier ω) :
    ∀ p, gammaMapValue (liftForm (liftDataObject D)) (D.map p) = gammaMapValue A.form p := by
  intro p
  have hlabel : liftLabelMap (liftDataObject D).object (D.map p) = D.labelMap p :=
    Subtype.ext (D.label_eq p).symm
  rw [liftForm_value, hlabel]
  exact (D.form_preserves p).trans (hω p)

/-- Every measured diamond object admits a form-preserving special covariant chain to a doubly
bounded lift, and the source and lift have the same Grothendieck class. -/
theorem exists_special_lift {n : ℕ} (A : VFObject (L.S.base : Set M) n) :
    ∃ (U : MeasuredRVObject (M := M) (L.S.base : Set M) n) (_ : U.doublyBounded)
      (hP : ProperInvariant (L.S.base : Set M) (rvLift U.object).carrier)
      (f : Map A.carrier (rvLift U.object)),
      SpecialCovariantChain (G := ModelValueGroup M) A.carrier (rvLift U.object) f ∧
      (∀ p, gammaMapValue (liftForm U) (f p) = gammaMapValue A.form p) ∧
      Bounded.cls L.hc A = Bounded.cls L.hc (liftObject U hP) := by
  suffices ∃ (ω : Map A.carrier (DefSet.univ (rawGammaPresentation (M := M)) (L.S.base : Set M)))
      (_ : MeasuredRVLiftData (G := ModelValueGroup M) A.carrier ω),
      ∀ p, (ω p).val = (A.form p).val by
    obtain ⟨ω, D, hω⟩ := this
    have hU := liftDataObject_doublyBounded D
    have hP := measuredRVLift_properInvariant L.S.model00 L.hc L.S.uncountable L.S.saturated
      modelValued_compatible (liftDataObject D) hU
    refine ⟨liftDataObject D, hU, hP, D.map, D.special, L.liftData_form A hω D, ?_⟩
    exact DiamondRing.ringClass_iso _ L.hc _ (isomorphic_of_liftData L.S.model00 L.hc
      DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine L.S.uncountable L.S.saturated
      modelValued_compatible L.S.small L.S.nontrivialDefinableGamma A hω D hP)
  cases n with
  | zero =>
    obtain ⟨_, _, _, hL⟩ := lemma_6_21_zero_arity (G := ModelValueGroup M) (k := 1)
      L.S.model00 A.carrier A.proper (fun _ => A.carrier) (fun _ => le_rfl) (fun _ => A.proper) A.form
    obtain ⟨D, _, _⟩ := hL 0 A.finiteRV
    exact ⟨_, D, fun _ => rfl⟩
  | succ n =>
    let ω := gammaFormExtension A.form
    have hGraph := gammaFormExtension_graph_definable A.form
    let C : Fin 1 → DefSet (rawMixedSpace (M := M) (n + 1) A.labels) (L.S.base : Set M) :=
      fun _ => A.carrier
    have hLevels (i : Fin 1) (γ : Gamma M) :
        ProperInvariantGeometry {p | p ∈ (C i).carrier ∧ ω p = γ} := by
      have he : {p | p ∈ (C i).carrier ∧ ω p = γ} = A.levelSet γ := by
        ext p
        constructor
        · rintro ⟨hp, hγ⟩
          exact ⟨hp, (gammaFormExtension_at A.form ⟨p, hp⟩).symm.trans hγ⟩
        · rintro ⟨hp, hγ⟩
          exact ⟨hp, (gammaFormExtension_at A.form ⟨p, hp⟩).trans hγ⟩
      exact he.symm ▸ A.levelSet_geometry γ
    obtain ⟨_, hT⟩ := lemma_6_21_vfGenerated (G := ModelValueGroup M) L.S.model00 L.hc
      DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
      L.S.uncountable L.S.saturated modelValued_compatible L.S.base L.S.fieldBase L.S.small
      L.S.nontrivialDefinableGamma (L.S.fieldBase_nontrivial modelValued_compatible) A.carrier C
      (fun _ => le_rfl) (fun _ => A.proper) (fun p hp => ⟨0, hp⟩) ω hGraph hLevels
    obtain ⟨D, _, _⟩ := hT 0 A.finiteRV
    exact ⟨_, D, fun p => gammaFormExtension_at A.form p⟩

end SpecializingHK.PaperIII.Section4.LaurentSetting
