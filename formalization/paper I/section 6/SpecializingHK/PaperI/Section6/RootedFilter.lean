import SpecializingHK.PaperI.Section6.LocalFields
import SpecializingHK.PaperI.Section6.Properness

/-!
# Paper I, §6: the filter `𝔉_E` is proper

The class `𝔏_E` has members of arbitrarily large residue characteristic: for every `N` there is a
prime `p > N` such that `P` has a root in `ℚ_[p]` (`exists_padicPointed_root_of_irreducible`).
Hence the filter `𝔉_E = largePE P` is not `⊥`.
-/

set_option autoImplicit false

namespace SpecializingHK.PaperI.Section6

open SpecializingHK.PaperI.Section4

/-- **§6, setting**: `𝔏_E` has members of arbitrarily large residue characteristic, namely `ℚ_[p]`
with the point `p` and a root of `P`, for suitable primes `p > N`. -/
theorem exists_rootedLocalField_gt (D : PrimitivePolynomial) (N : ℕ) :
    ∃ T : RootedLocalField D.P, N < T.toPointedLocalField.p := by
  obtain ⟨p, _, x, hN, hx⟩ := exists_padicPointed_root_of_irreducible D.P D.irrQ N
  exact ⟨{ toPointedLocalField := padicPointed p, theta := x, root_eq := hx }, hN⟩

/-- **§6, setting**: the filter `𝔉_E` of large residue characteristic on `𝔏_E` is proper. -/
theorem largePE_neBot (D : PrimitivePolynomial) : (largePE D.P).NeBot := by
  refine ⟨fun h => ?_⟩
  have hF : ∀ᶠ _ in largePE D.P, False := by
    rw [h]
    exact Filter.eventually_bot
  obtain ⟨N, hN⟩ := (eventually_largePE_iff _).mp hF
  obtain ⟨T, hT⟩ := exists_rootedLocalField_gt D N
  exact hN T hT

instance (D : PrimitivePolynomial) : (largePE D.P).NeBot := largePE_neBot D

end SpecializingHK.PaperI.Section6
