import SpecializingHK.PaperI.Section4.Models
import Section6.ConcreteACVF
import Section6.ConcreteExtension
import Section6.NativePresentation

/-! The concrete leading-term structure of a valued field embeds along a valuation-preserving
field map into a canonical model of `ACVF`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section6
open SpecializingHK.PaperI.Section3 SpecializingHK.PaperI.Section4

namespace SpecializingHK.PaperIII.Section4

private theorem model_valuedField_of_acvf (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] :
    M ⊨ HenselianTheory.valuedField :=
  (inferInstance : M ⊨ Axioms.ACVF).mono (by
    intro σ h
    simp only [HenselianTheory.valuedField, HenselianTheory.rvGroupBase, Axioms.ACVF,
      Axioms.ACVFpaper, Axioms.rvGroup, Set.mem_union] at h ⊢
    tauto)

private theorem embedding_map_iRv {U M : Type} [LRV.Structure U] [LRV.Structure M]
    (e : U ↪[LRV] M) (x : U) : e (iRv x) = iRv (e x) := by
  simpa only [iRv, show e ∘ ![x] = ![e x] from funext (fun i => by fin_cases i; rfl)]
    using e.map_fun Fn.rvMap ![x]

private theorem embedding_map_iLe {U M : Type} [LRV.Structure U] [LRV.Structure M]
    (e : U ↪[LRV] M) (x y : U) : iLe (e x) (e y) ↔ iLe x y := by
  simpa only [iLe, show e ∘ ![x, y] = ![e x, e y] from
    funext (fun i => by fin_cases i <;> rfl)] using e.map_rel Rel.rvLe ![x, y]

/-- The induced field homomorphism of an embedding between models of `ACVF`. -/
def embeddingVFMap {U M : Type} [LRV.Structure U] [LRV.Structure M]
    [U ⊨ Axioms.ACVF] [M ⊨ Axioms.ACVF] (e : U ↪[LRV] M) :
    VFType (M := U) →+* VFType (M := M) :=
  let := model_valuedField_of_acvf U
  (nativeVFMap e).comp (nativeVFEquiv U).symm.toRingHom

/-- The field homomorphism acts on the field sort by the original embedding. -/
theorem embeddingVFMap_val {U M : Type} [LRV.Structure U] [LRV.Structure M]
    [U ⊨ Axioms.ACVF] [M ⊨ Axioms.ACVF] (e : U ↪[LRV] M) (x : VFType (M := U)) :
    (embeddingVFMap e x).val = e x.val := by
  let := model_valuedField_of_acvf U
  change e ((nativeVFEquiv U).symm x).val = _
  rw [nativeVFEquiv_symm_val]

/-- An embedding of leading-term structures preserves comparisons of field valuations. -/
theorem embedding_preserves_valuation {U M : Type} [LRV.Structure U] [LRV.Structure M]
    [U ⊨ Axioms.ACVF] [M ⊨ Axioms.ACVF] (e : U ↪[LRV] M)
    (a b : VFType (M := U)) :
    ambientValuation (embeddingVFMap e a) ≤ ambientValuation (embeddingVFMap e b) ↔
      ambientValuation a ≤ ambientValuation b := by
  rw [← Values.presentation_compatible, ← Values.presentation_compatible]
  change iLe (iRv (embeddingVFMap e b).val) (iRv (embeddingVFMap e a).val) ↔
    iLe (iRv b.val) (iRv a.val)
  rw [embeddingVFMap_val, embeddingVFMap_val, ← embedding_map_iRv, ← embedding_map_iRv,
    embedding_map_iLe]

/-- A valued field map into a canonical model of `ACVF` extends to an embedding of the
concrete leading-term structure. -/
theorem exists_concreteEmbedding {K Γ M : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LRV.Structure M] [M ⊨ Axioms.ACVF] (hc : CanonicalStructure.IsCanonical (M := M))
    (v : Valuation K Γ) (f : K →+* VFType (M := M))
    (hf : ∀ a b, ambientValuation (f a) ≤ ambientValuation (f b) ↔ v a ≤ v b) :
    let := ConcreteValued.nativeStructure v
    ∃ e : ConcreteValued.Carrier v ↪[LRV] M, ∀ x : K, e (Sum.inl x) = (f x).val := by
  let := ConcreteValued.nativeStructure v
  let := model_valuedField_of_acvf M
  let E := nativeVFEquiv M
  let w := ambientValuation.comap E.toRingHom
  have hw (a b : NativeField.VF M) :
      NativeValuation.predV a b ↔ w a ≤ w b := Values.presentation_compatible (E a) (E b)
  let g := E.symm.toRingHom.comp f
  let := g.toAlgebra
  let : v.HasExtension w := ⟨fun a b => by
    change v a ≤ v b ↔ ambientValuation (E (E.symm (f a))) ≤
      ambientValuation (E (E.symm (f b)))
    rw [E.apply_symm_apply, E.apply_symm_apply, hf]⟩
  let := ConcreteValued.nativeStructure w
  let p := NativePresentation.presentation w hw (native_of_canonical hc)
  refine ⟨p.toEmbedding.comp (ConcreteValued.extension v w), fun x => ?_⟩
  change (E.symm (f x)).val = (f x).val
  exact nativeVFEquiv_symm_val (f x)

end SpecializingHK.PaperIII.Section4
