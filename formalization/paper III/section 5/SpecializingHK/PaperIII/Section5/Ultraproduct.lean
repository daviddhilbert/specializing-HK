import SpecializingHK.PaperIII.Section5.Basic

/-!
# Paper III, Section 5: ultraproducts of pointed local fields

`L* = ∏_𝒰 L_i` for a sequence `(L_i, ϖ_{L_i})` of members of `𝔏` and an ultrafilter `𝒰` on `ℕ`, as
Mathlib's ultraproduct of the `L_RV`-structures `L_i` (`FirstOrder.Language.Ultraproduct`), with the
point `ϖ* = (ϖ_{L_i})_i`. Łoś's theorem holds for `L_RV(ϖ)`-sentences, and `L*` is a model of `HEN₀`
when the residue characteristics are eventually different from every prime.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

namespace SpecializingHK.PaperIII.Section5

variable (L : ℕ → PointedLocalField) (𝒰 : Ultrafilter ℕ)

/-- `L* = ∏_𝒰 L_i`, as an `L_RV`-structure. -/
abbrev Lstar : Type := (𝒰 : Filter ℕ).Product (fun i => (L i).K)

/-- The point `ϖ* = (ϖ_{L_i})_i` of `L*`. -/
def ptStar : Lstar L 𝒰 :=
  ((fun i => (L i).pt : ∀ i, (L i).K) : (𝒰 : Filter ℕ).Product (fun i => (L i).K))

private theorem pointed_structure_eq_ultraproduct :
    (inferInstance : LRVpt.Structure (Pointed (Lstar L 𝒰) (ptStar L 𝒰))) =
      (@Ultraproduct.structure ℕ (fun i => Pointed (L i).K (L i).pt) 𝒰 LRVpt _) := by
  apply Structure.ext
  · funext n f x
    cases f with
    | inl f => rfl
    | inr c =>
      cases n with
      | zero =>
        cases c
        have hx : x = fun i : Fin 0 =>
            ((Fin.elim0 i : ∀ a, Pointed (L a).K (L a).pt) :
              (𝒰 : Filter ℕ).Product (fun a => Pointed (L a).K (L a).pt)) :=
          funext fun i => i.elim0
        rw [hx]
        exact (Ultraproduct.funMap_cast (L := LRVpt) (M := fun a => Pointed (L a).K (L a).pt)
          (u := 𝒰) (n := 0) (Sum.inr ()) Fin.elim0).symm
      | succ n => exact isEmptyElim c
  · funext n r x
    cases r with
    | inl r => rfl
    | inr r => exact isEmptyElim r

/-- **Łoś's theorem** for `L_RV(ϖ)`-sentences: `(L*, ϖ*) ⊨ σ` iff `L_i ⊨ σ` for `𝒰`-almost all `i`. -/
theorem models_iff (σ : LRVpt.Sentence) :
    Models (ptStar L 𝒰) σ ↔ ∀ᶠ i in (𝒰 : Filter ℕ), (L i).Models σ := by
  have : ∀ i : ℕ, Nonempty (Pointed (L i).K (L i).pt) := fun i => ⟨(L i).pt⟩
  exact (congrArg (fun S => @Sentence.Realize LRVpt _ S σ)
    (pointed_structure_eq_ultraproduct L 𝒰)).to_iff.trans
    (Ultraproduct.sentence_realize (L := LRVpt) (M := fun i => Pointed (L i).K (L i).pt)
      (u := 𝒰) σ)

/-- `L*` is a model of `HEN₀` when, for every prime `p`, `p_{L_i} ≠ p` for `𝒰`-almost all `i`. -/
theorem modelsTheory_HEN0 (hp : ∀ p : ℕ, p.Prime → ∀ᶠ i in (𝒰 : Filter ℕ), (L i).p ≠ p) :
    ModelsTheory (ptStar L 𝒰) HEN0 := by
  refine ⟨fun σ hσ => (models_iff L 𝒰 σ).mpr ?_⟩
  rcases hσ with hσ | ⟨p, hp', rfl⟩
  · exact Filter.Eventually.of_forall fun i =>
      (PointedLocalField.models_HEN (L i)).realize_of_mem σ hσ
  · exact (hp p hp').mono fun i hi => PointedLocalField.models_chi (L i) hp' hi.symm

end SpecializingHK.PaperIII.Section5
