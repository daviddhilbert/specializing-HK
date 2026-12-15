import SpecializingHK.PaperIII.Section4.Scissors
import FubiniTheorems.Decomposition.InvariantAffineStratification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] {D : ConsSet k} {e : Bool}

private theorem isAffine_subset_of_closed_in_affineOpen (Y : Adm D e)
    (U : Y.1.Y.X.Opens) (hU : IsAffineOpen U) (S : Set Y.1.Y.X)
    (hS : IsLocallyClosed S) (hSU : S ⊆ U) (hclosed : IsClosed {x : U | x.val ∈ S}) :
    IsAffine (Y.subset S hS).1.Y.X := by
  let f := (Y.1.subsetHom S hS).hom
  have hf : Set.range f = S := Y.1.subsetHom_range S hS
  have hfactor : Set.range f ⊆ Set.range U.ι := by
    rw [hf, Scheme.Opens.range_ι]
    exact hSU
  let g := IsOpenImmersion.lift U.ι f hfactor
  have hg : g ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have : IsImmersion (g ≫ U.ι) := by
    rw [hg]
    exact inferInstanceAs (IsImmersion (Y.1.subsetHom S hS).hom)
  have : IsImmersion g := IsImmersion.of_comp g U.ι
  have hpoint (x : (Y.subset S hS).1.Y.X) : U.ι (g x) = f x := by
    rw [← Scheme.Hom.comp_apply, hg]
  have hrange : Set.range g = {x : U | x.val ∈ S} := by
    ext u
    constructor
    · rintro ⟨x, rfl⟩
      change U.ι (g x) ∈ S
      rw [hpoint]
      exact hf.subset (Set.mem_range_self x)
    · intro hu
      change U.ι u ∈ S at hu
      obtain ⟨x, hx⟩ := hf.superset hu
      exact ⟨x, U.ι.isEmbedding.injective ((hpoint x).trans hx)⟩
  have : IsClosedImmersion g := reduced_immersion_closed_of_range g (hrange.symm ▸ hclosed)
  have : IsAffine U.toScheme := hU
  exact isAffine_of_isAffineHom g

/-- An admissible variety has a finite partition into locally closed subsets whose reduced
induced subschemes are affine. -/
theorem exists_affine_partition (Y : Adm D e) :
    ∃ (n : ℕ) (S : Fin n → Set Y.1.Y.X) (hS : ∀ i, IsLocallyClosed (S i)),
      (∀ i, IsAffine (Y.subset (S i) (hS i)).1.Y.X) ∧ ∀ x, ∃! i, x ∈ S i := by
  let 𝒰 := Y.1.Y.X.affineCover.finiteSubcover
  let n := Fintype.card 𝒰.I₀
  let equiv : 𝒰.I₀ ≃ Fin n := Fintype.equivFin 𝒰.I₀
  let U : Fin n → Y.1.Y.X.Opens := fun i => (𝒰.f (equiv.symm i)).opensRange
  have hU (i : Fin n) : IsAffineOpen (U i) := by
    exact isAffineOpen_opensRange (𝒰.f (equiv.symm i))
  have hcover (x : Y.1.Y.X) : ∃ i, x ∈ U i := by
    obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
    refine ⟨equiv i, ?_⟩
    change x ∈ Set.range (𝒰.f (equiv.symm (equiv i)))
    rw [equiv.symm_apply_apply]
    exact ⟨y, hy⟩
  let S := orderedOpenPiece U
  have hS (i : Fin n) : IsLocallyClosed (S i) := by
    refine ⟨U i, ⋂ j : Fin n, ⋂ (_ : j < i), (U j : Set Y.1.Y.X)ᶜ,
      (U i).isOpen, isClosed_iInter (fun j => isClosed_iInter (fun _ =>
        (U j).isOpen.isClosed_compl)), ?_⟩
    ext x
    simp [S, orderedOpenPiece]
  refine ⟨n, S, hS, ?_, orderedOpenPiece_unique U hcover⟩
  intro i
  exact isAffine_subset_of_closed_in_affineOpen Y (U i) (hU i) (S i) (hS i)
    (fun _ hx => hx.1) (orderedOpenPiece_closed U i)

end SpecializingHK.PaperIII.Section4
