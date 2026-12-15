import SpecializingHK.PaperIII.Section3.UltraAuxB

/-! Descent of the coordinate character sums to the KCC quotient. -/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2
open SpecializingHK.PaperII.Section5 (Psi)

/-- Coordinate laws holding almost everywhere give a KCC homomorphism with the specified values. -/
theorem exists_ultraKCC_of_local {I M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (S : Setting M) (l : Filter I) (f : FnOmega S → I → ℂ)
    (hzero : ∀ᶠ i in l, f 0 i = 0) (hone : ∀ᶠ i in l, f 1 i = 1)
    (hadd : ∀ x y, ∀ᶠ i in l, f (x + y) i = f x i + f y i)
    (hmul : ∀ x y, ∀ᶠ i in l, f (x * y) i = f x i * f y i)
    (hideal : ∀ x ∈ fnVOIdeal S, ∀ᶠ i in l, f x i = 0) :
    ∃ spC : KCC S →+* Filter.Germ l ℂ,
      ∀ x : FnOmega S, spC (Ideal.Quotient.mk _ x) = (f x : Filter.Germ l ℂ) := by
  let g : FnOmega S →+* Filter.Germ l ℂ :=
    { toFun := fun x => (f x : Filter.Germ l ℂ)
      map_zero' := Filter.Germ.coe_eq.mpr hzero
      map_one' := Filter.Germ.coe_eq.mpr hone
      map_add' := fun x y => Filter.Germ.coe_eq.mpr (hadd x y)
      map_mul' := fun x y => Filter.Germ.coe_eq.mpr (hmul x y) }
  exact ⟨Ideal.Quotient.lift (fnVOIdeal S) g
    (fun x hx => Filter.Germ.coe_eq.mpr (hideal x hx)), fun _ => rfl⟩

end SpecializingHK.PaperIII.Section3
