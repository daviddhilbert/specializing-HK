import SpecializingHK.PaperIII.Section4.Setting
import SpecializingHK.PaperIII.Section4.CoefficientLociAux1
import SpecializingHK.PaperIII.Section4.SettingExistsAux2
import SpecializingHK.PaperIII.Section4.SettingExistsAux3

/-!
# §4: the setting exists

"We embed `K'`, and hence `K`, as valued fields into the saturated model `𝕌`. Both are henselian
substructures, hence bases." For a saturated, strongly homogeneous model `M` of `ACVF(0,0)` whose
saturation exceeds `|k^a((t))|`, there is a `LaurentSetting k M`: embeddings of valued fields of
`K' = k^a((t))` and `K = k((t))` into `VF(M)`, compatible, whose images are henselian substructures, `K`
a paper-I base.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3
open DiamondIntegral.Section5 (vfFieldSubstructure vfFieldSubstructureBase vfFieldSubstructure_small)

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (k : Type) [Field k] [CharZero k]

/-- **The setting of §4 exists** in every saturated, strongly homogeneous model of `ACVF(0,0)` of
saturation larger than `|k^a((t))|`. -/
theorem exists_laurentSetting (hc : CanonicalStructure.IsCanonical (M := M))
    (h00 : M ⊨ Axioms.ACVF00) (κ : Cardinal) (hκ : Cardinal.aleph0 < κ)
    (hκk : Cardinal.mk (LaurentSeries (AlgebraicClosure k)) < κ) (hsat : Saturated M κ)
    (hhom : StronglyHomogeneous M κ) :
    ∃ L : LaurentSetting k M, L.hc = hc ∧ L.S.κ = κ := by
  obtain ⟨ι', hι'⟩ := exists_laurentValuedEmbedding hc h00 hsat hκk
  let j := CoefficientLoci.mapLaurentCoeffs (algebraMap k (AlgebraicClosure k))
  let ι := ι'.comp j
  have hι (a b : LaurentSeries k) : ambientValuation (ι a) ≤ ambientValuation (ι b) ↔
      laurentValuation k a ≤ laurentValuation k b := by
    refine (hι' (j a) (j b)).trans ?_
    change laurentValuation (AlgebraicClosure k) (a.map (algebraMap k (AlgebraicClosure k))) ≤
      laurentValuation (AlgebraicClosure k) (b.map (algebraMap k (AlgebraicClosure k))) ↔ _
    rw [laurentValuation_map, laurentValuation_map]
  let N := vfFieldSubstructure hc ι.fieldRange
  let N' := vfFieldSubstructure hc ι'.fieldRange
  have hN := SettingExistsAux.isHenselian_laurentImage hc ι hι
  have hN' := SettingExistsAux.isHenselian_laurentImage hc ι' hι'
  have hsmall : Cardinal.mk N < κ := by
    apply vfFieldSubstructure_small hc ι.fieldRange hκ.le
    rw [← Cardinal.mk_congr ι.rangeRestrictFieldEquiv.toEquiv]
    exact (Cardinal.mk_le_of_injective j.injective).trans_lt hκk
  let S := PaperBase.ofHenselian hc h00 κ hκ hsat hhom N hsmall hN
  exact ⟨{
    hc := hc
    S := S
    henselian := hN
    ι := ι
    base_vf := fun x => ((vfFieldSubstructureBase hc ι.fieldRange).mem_iff x).symm
    val_ι := SettingExistsAux.value_eq_uniformizer_zpow ι hι
    S' := N'
    henselian' := hN'
    ι' := ι'
    ext := fun _ => rfl
    base'_vf := fun x => ((vfFieldSubstructureBase hc ι'.fieldRange).mem_iff x).symm
    val_ι' := SettingExistsAux.value_eq_uniformizer_zpow ι' hι'
  }, rfl, rfl⟩

end SpecializingHK.PaperIII.Section4
