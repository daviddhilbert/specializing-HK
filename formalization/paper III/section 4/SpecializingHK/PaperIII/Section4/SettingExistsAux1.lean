import SpecializingHK.PaperIII.Section4.ExtensionsAux3
import SpecializingHK.PaperI.Section4.Models

/-!
# Embedding a small canonical model into a saturated model
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecializingHK.PaperI.Section3

namespace SpecializingHK.PaperIII.Section4

private theorem exists_pointedModel {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00) :
    ∃ a : M, PaperI.Section4.ModelsTheory a PaperI.Section4.ACVFpt := by
  obtain ⟨a, ha, hval⟩ := ValuedFieldExtension.exists_nontrivial_predV (M := M)
  have haVal : ambientValuation a < 1 := by
    rw [← (ambientValuation (M := M)).map_one, lt_iff_not_ge]
    exact fun h => hval ((Values.presentation_compatible 1 a).mpr h)
  exact ⟨a.val, PaperI.Section4.modelsTheory_ACVFpt_of_pointed hc h00 ha haVal⟩

/-- A small canonical model of algebraically closed valued fields of equicharacteristic zero
embeds into any canonical model of the same theory saturated above the size of the source. -/
theorem exists_embedding_of_small_canonical {U M : Type} [LRV.Structure U] [LRV.Structure M]
    [U ⊨ Axioms.ACVF] [M ⊨ Axioms.ACVF]
    (hcU : CanonicalStructure.IsCanonical (M := U))
    (hcM : CanonicalStructure.IsCanonical (M := M))
    (hU00 : U ⊨ Axioms.ACVF00) (hM00 : M ⊨ Axioms.ACVF00)
    {κ : Cardinal} (hsat : Saturated M κ) (hsmall : Cardinal.mk U < κ) :
    Nonempty (U ↪[LRV] M) := by
  obtain ⟨u, hu⟩ := exists_pointedModel hcU hU00
  obtain ⟨m, hm⟩ := exists_pointedModel hcM hM00
  obtain ⟨iU, _⟩ := PaperI.Section4.exists_ratFunc_embedding hu
  obtain ⟨iM, _⟩ := PaperI.Section4.exists_ratFunc_embedding hm
  have hUcan := CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨inferInstance, hcU⟩
  have hMcan := CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨inferInstance, hcM⟩
  obtain ⟨e, _⟩ := exists_embedding_of_small hUcan hMcan hsat hsmall
    iU.toHom.range (iM.comp iU.equivRange.symm.toEmbedding)
  exact ⟨e⟩

end SpecializingHK.PaperIII.Section4
