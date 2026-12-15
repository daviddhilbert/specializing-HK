import SpecializingHK.PaperI.Section3.Henselian
import Section6.HenselianValuationRing

/-! Henselianity of the substructures obtained from valued field embeddings. -/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section6
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3

namespace SpecializingHK.PaperIII.Section4

/-- A VF-generated substructure is henselian if its valued field is the image of a nontrivially
valued henselian field under a homomorphism preserving valuation comparisons. -/
theorem isHenselian_of_valuedFieldImage {M K Γ : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [HenselianLocalRing v.valuationSubring]
    (f : K →+* VFType (M := M)) (N : LRV.Substructure M)
    (hVF : ∀ x : VFType (M := M), x.val ∈ N ↔ x ∈ Set.range f)
    (hGen : IsVFGenerated (N : Set M))
    (hVal : ∀ x y, ambientValuation (f x) ≤ ambientValuation (f y) ↔ v x ≤ v y)
    (hNontrivial : ∃ x : K, x ≠ 0 ∧ v x ≠ 1) : IsHenselian N := by
  have hField : IsVFField N := by
    intro x hx
    obtain ⟨a, rfl⟩ := (hVF x).mp hx
    exact (hVF _).mpr ⟨a⁻¹, map_inv₀ f a⟩
  let j := f.codRestrict (vfSubfield N hField) fun x =>
    (mem_vfSubfield hField _).mpr ((hVF _).mpr ⟨x, rfl⟩)
  let e : K ≃+* vfSubfield N hField := RingEquiv.ofBijective j ⟨j.injective, fun y => by
    obtain ⟨x, hx⟩ := (hVF y.val).mp ((mem_vfSubfield hField y.val).mp y.property)
    exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨hGen, hField, ?_, ?_⟩
  · exact HenselianTheory.henselian_of_compatible_equiv v _ e hVal
  · obtain ⟨x, hx, hxv⟩ := hNontrivial
    have heq : ambientValuation (f x) = 1 ↔ v x = 1 := by
      simpa only [f.map_one, map_one, le_antisymm_iff] using and_congr (hVal x 1) (hVal 1 x)
    exact ⟨f x, (hVF _).mpr ⟨x, rfl⟩, (map_ne_zero f).mpr hx, fun h => hxv (heq.mp h)⟩

end SpecializingHK.PaperIII.Section4
