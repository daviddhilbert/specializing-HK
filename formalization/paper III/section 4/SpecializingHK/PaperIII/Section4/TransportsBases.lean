import SpecializingHK.PaperIII.Section4.Transports

/-!
# §4.5: the bases of Corollary 4.16 (2) exist

Corollary 4.16 (2) is stated for paper-I bases `S₀`, `S₁` (`PaperBase`, which bundle the saturated
model with the base) whose underlying substructures are `𝕊_{E,ϖ}` and `σ_{α,m}(𝕊_{E,ϖ}) = dcl(ϑ, α t^m)`.
Such bases exist, under the Engler–Prestel input of paper I's Lemma 6.1 (3) for `E(ϖ)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3

namespace SpecializingHK.PaperIII.Section4

/-- An automorphism of the ambient model carries a henselian substructure to a henselian substructure. -/
private theorem isHenselian_of_automorphism_image {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (τ : M ≃[LRV] M) {N N' : LRV.Substructure M} (hN : IsHenselian N)
    (himage : τ '' (N : Set M) = (N' : Set M)) : IsHenselian N' := by
  let F := vfSubfield N hN.isField
  let v := (ambientValuation (M := M)).comap F.subtype
  let f := (TransportsAux.autVFRingEquiv τ).toRingHom.comp F.subtype
  let _ : HenselianLocalRing v.valuationSubring := hN.henselian
  refine isHenselian_of_valuedFieldImage v f N' ?_ ?_ ?_ ?_
  · intro x
    change x.val ∈ (N' : Set M) ↔ x ∈ Set.range f
    rw [← himage]
    constructor
    · rintro ⟨a, ha, he⟩
      have haVF : iVF a := (TransportsAux.map_iVF τ a).mp (by
        rw [he]
        exact x.property)
      exact ⟨⟨⟨a, haVF⟩, ha⟩, Subtype.ext he⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a.val.val, a.property, rfl⟩
  · rw [← himage]
    rintro _ ⟨t, ht, rfl⟩ htRV
    obtain ⟨a, ha, haVF, hat⟩ := hN.vfGenerated t ht ((TransportsAux.map_iRV τ t).mp htRV)
    refine ⟨τ a, Set.mem_image_of_mem τ ha, (TransportsAux.map_iVF τ a).mpr haVF, ?_⟩
    rw [← TransportsAux.map_iRv, hat]
  · intro x y
    exact TransportsAux.autVF'_ambientValuation_le_iff τ x.val y.val
  · obtain ⟨x, hx, hx₀, hxv⟩ := hN.nontrivial
    let a : F := ⟨x, hx⟩
    exact ⟨a, fun h => hx₀ (congrArg Subtype.val h), hxv⟩

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- **The bases of Corollary 4.16 (2) exist**: paper-I bases with underlying substructures
`𝕊_{E,ϖ}` and `dcl(ϑ, α t^m) ⊆ K`. -/
theorem corollary_4_16_bases (D : PaperI.Section6.PrimitivePolynomial) (θ : k)
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) (L.constK θ) = 0)
    (ϖ : VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : PaperI.Section3.ambientValuation ϖ < 1)
    (hin : PaperI.Section4.HenselizationInputFor (PaperI.Section6.rootRatField ϖ (L.constK θ)))
    (α : k) (hα : α ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    ∃ S₀ S₁ : PaperBase M,
      S₀.base = PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val ∧
      S₁.base = PaperI.Section6.rootBase L.hc (L.atm α m).val (L.constK θ).val ∧
      S₁.base ≤ L.S.base := by
  have h := L.corollary_4_16_1 D θ hθ ϖ hϖ hϖ1 hin α hα m hm
  obtain ⟨τ, hτθ, hτϖ⟩ := h.1
  obtain ⟨_, himage, hle, _⟩ := h.2.2 τ hτθ hτϖ
  have h₀ := PaperI.Section6.rootBase_isHenselian L.hc ϖ (L.constK θ)
    L.S.model00 L.S.uncountable L.S.saturated hϖ hϖ1 hin
  have h₁ := isHenselian_of_automorphism_image τ h₀ himage
  have hsmall : Cardinal.mk (PaperI.Section6.rootBase L.hc (L.atm α m).val (L.constK θ).val) <
      L.S.κ := (Cardinal.mk_le_mk_of_subset hle).trans_lt L.S.small
  let S₀ := PaperI.Section6.rootPaperBase L.hc ϖ (L.constK θ) L.S.model00 L.S.uncountable
    L.S.saturated hϖ hϖ1 L.S.homogeneous hin
  let S₁ := PaperBase.ofHenselian L.hc L.S.model00 L.S.κ L.S.uncountable L.S.saturated
    L.S.homogeneous _ hsmall h₁
  exact ⟨S₀, S₁, rfl, rfl, hle⟩

end LaurentSetting

end SpecializingHK.PaperIII.Section4
