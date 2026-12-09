import SpecializingHK.PaperII.Section3.Statements

/-!
# Proposition 3.2, second sentence

The pullback form of Proposition 3.2 is a rewriting of the equivalence of the first sentence.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section6

namespace SpecializingHK.PaperII.Section3

/-- The second sentence of Proposition 3.2 from the first. -/
theorem prop32Pullback_of_prop32 (h : Prop32) : Prop32Pullback := by
  intro C _ E S sS hS n m χ
  obtain ⟨r, P, ψ, hP, hψ, hsψ, he⟩ := h E S sS hS χ
  refine ⟨r, P, ψ, hP, hψ, hsψ, ?_⟩
  intro M _ _ _ hM
  ext w
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨hw, hχ⟩
    refine ⟨hw, ?_⟩
    have := (he M hM (w ∘ Sum.inl) (w ∘ Sum.inr) hw.1 hw.2).mp (by
      rwa [Sum.elim_comp_inl_inr])
    exact this
  · rintro ⟨hw, hψw⟩
    refine ⟨hw, ?_⟩
    have := (he M hM (w ∘ Sum.inl) (w ∘ Sum.inr) hw.1 hw.2).mpr hψw
    rwa [Sum.elim_comp_inl_inr] at this

end SpecializingHK.PaperII.Section3
