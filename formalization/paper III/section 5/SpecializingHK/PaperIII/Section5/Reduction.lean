import SpecializingHK.PaperIII.Section5.Basic

/-!
# Paper III, Section 5: a model of `ACVF` as the concrete structure of its valued field

A canonical model `𝕌` of `ACVF` is isomorphic, as an `L_RV`-structure, to the concrete structure
`VFRV v = K ⊕ RV_∞(K)` of its valued field `K = VF(𝕌)` (special-transformations'
`NativePresentation.presentation`). We take for `K` special-transformations' field
`NativeField.VF 𝕌` and for `v` the pullback of paper I's compatible valuation
`Section3.ambientValuation` along the identification `nativeVFEquiv` with `VFType`. Formulas, the
valuation and the subfields of `VF(𝕌)` can then be read in `(K, v)`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section6
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.Section3
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

namespace SpecializingHK.PaperIII.Section5

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]

instance instValuedFieldOfACVF : U ⊨ HenselianTheory.valuedField :=
  SpecializingHK.PaperI.Section4.valuedField_of_acvf

/-- The valuation of `K = NativeField.VF 𝕌`: paper I's compatible valuation, read through
`nativeVFEquiv`. -/
abbrev nativeValuation (U : Type) [LRV.Structure U] [U ⊨ Axioms.ACVF] :
    Valuation (NativeField.VF U) (Values.presentationType (M := U)) :=
  (SpecializingHK.PaperI.Section3.ambientValuation (M := U)).comap
    (nativeVFEquiv U).toRingHom

/-- `VF(𝕌)` is algebraically closed. -/
theorem isAlgClosed_nativeVF : IsAlgClosed (NativeField.VF U) := by
  have : IsAlgClosed (VFType (M := U)) := VFAlgClosed.isAlgClosed_vfType
  exact IsAlgClosed.of_ringEquiv (VFType (M := U)) (NativeField.VF U) (nativeVFEquiv U).symm

/-- In a model of `ACVF(0,0)` every positive integer has value `1`. -/
theorem nativeValuation_natCast (h00 : U ⊨ Axioms.ACVF00) (n : ℕ) (hn : n ≠ 0) :
    nativeValuation U (n : NativeField.VF U) = 1 := by
  change SpecializingHK.PaperI.Section3.ambientValuation
    ((nativeVFEquiv U).toRingHom (n : NativeField.VF U)) = 1
  rw [map_natCast]
  exact Barycentre.natCast_value_one _ Values.presentation_compatible h00 n hn

/-- **Presentation.** For a model `𝕌` of `ACVF` with the canonical normalization
(`canonicalNative`), an `L_RV(ϖ)`-formula holds in `𝕌` at a tuple of `VF(𝕌)` iff it holds in the
concrete structure `VFRV v` at the corresponding tuple, with `ϖ` read likewise. -/
theorem holds_vfrv_iff (hnat : U ⊨ HenselianTheory.canonicalNative) (ϖ : VFType (M := U))
    {n : ℕ} (φ : LRVpt.Formula (Fin n)) (b : Fin n → VFType (M := U)) :
    Holds (Sum.inl ((nativeVFEquiv U).symm ϖ) : VFRV (nativeValuation U)) φ
        (fun i => Sum.inl ((nativeVFEquiv U).symm (b i))) ↔
      Holds ϖ.val φ (fun i => (b i).val) := by
  have hv (x y : NativeField.VF U) :
      NativeValuation.predV x y ↔ nativeValuation U x ≤ nativeValuation U y :=
    Values.presentation_compatible (nativeVFEquiv U x) (nativeVFEquiv U y)
  let e : VFRV (nativeValuation U) ≃[LRV] U :=
    NativePresentation.presentation (nativeValuation U) hv hnat
  have he (x : VFType (M := U)) : e (Sum.inl ((nativeVFEquiv U).symm x)) = x.val := by
    change ((nativeVFEquiv U).symm x).val = x.val
    exact nativeVFEquiv_symm_val x
  have hb : e ∘ (fun i => Sum.inl ((nativeVFEquiv U).symm (b i))) = fun i => (b i).val := by
    funext i
    exact he (b i)
  simpa only [he, hb] using
    (holds_equiv e (ϖ := Sum.inl ((nativeVFEquiv U).symm ϖ)) φ
      (fun i => Sum.inl ((nativeVFEquiv U).symm (b i)))).symm

end SpecializingHK.PaperIII.Section5
