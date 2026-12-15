import SpecializingHK.PaperIII.Section4.ExtensionsAux2
import SpecializingHK.PaperIII.Section4.ExtensionsAux4
import SpecializingHK.PaperIII.Section4.SettingExistsAux1

/-! The embedding of a Laurent series field into the valued field sort of a saturated model. -/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section6
open SpecializingHK.PaperI.Section3
open SpecializingHK.PaperI.Section4 (model_acvf_of_model00)

namespace SpecializingHK.PaperIII.Section4

/-- A saturated canonical model of equal characteristic zero algebraically closed valued fields
admits a valuation-preserving embedding of each Laurent series field smaller than its
saturation cardinal. -/
theorem exists_laurentValuedEmbedding {M F : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    [Field F] [CharZero F] (hc : CanonicalStructure.IsCanonical (M := M))
    (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hsat : Saturated M κ)
    (hsmall : Cardinal.mk (LaurentSeries F) < κ) :
    ∃ f : LaurentSeries F →+* VFType (M := M),
      ∀ a b, ambientValuation (f a) ≤ ambientValuation (f b) ↔
        laurentValuation F a ≤ laurentValuation F b := by
  let K := LaurentSeries F
  let Ω := AlgebraicClosure K
  obtain ⟨Γ, hΓ, w, hw, hU00⟩ := exists_laurentClosureValuation F
  let := hΓ
  let := hw
  let U := ConcreteValued.Carrier w
  let : LRV.Structure U := ConcreteValued.nativeStructure w
  let : U ⊨ Axioms.ACVF := model_acvf_of_model00 hU00
  let : Infinite K := Infinite.of_injective (HahnSeries.single (0 : ℤ) : F → K)
    (HahnSeries.single_injective _)
  let : Infinite Ω := Infinite.of_injective (algebraMap K Ω) (algebraMap K Ω).injective
  have hΩ : Cardinal.mk Ω ≤ Cardinal.mk K :=
    (Algebra.IsAlgebraic.cardinalMk_le_max K Ω).trans (max_le le_rfl (Cardinal.aleph0_le_mk K))
  have hU : Cardinal.mk U < κ := ((concreteValued_card_le w).trans hΩ).trans_lt hsmall
  obtain ⟨e⟩ := exists_embedding_of_small_canonical (ConcreteValued.canonical w) hc hU00 h00 hsat hU
  let θ := ConcreteValued.fieldEquiv w
  use (embeddingVFMap e).comp (θ.toRingHom.comp (algebraMap K Ω))
  intro a b
  change ambientValuation (embeddingVFMap e (θ (algebraMap K Ω a))) ≤
    ambientValuation (embeddingVFMap e (θ (algebraMap K Ω b))) ↔ _
  rw [embedding_preserves_valuation, ← Values.presentation_compatible]
  exact (ConcreteValued.fieldEquiv_valuation w _ _).trans (by
    rw [θ.symm_apply_apply, θ.symm_apply_apply]
    exact Valuation.HasExtension.val_map_le_iff _ w _ _)

end SpecializingHK.PaperIII.Section4
