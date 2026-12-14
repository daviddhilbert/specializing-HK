import SpecializingHK.PaperII.Section6.Statements

/-!
# Paper II, Section 6: Theorem 3.6 over `𝕊_{E,ϖ}`

Theorem 3.6 (1)–(3) over the number-field base, from the family forms of Section 3
(`theorem_3_6_1`, `theorem_3_6_2`, `theorem_3_6_3`) applied to `B_C = familyBaseE P C`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer

namespace SpecializingHK.PaperII.Section6

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section6

/-- The datum condition of Theorem 3.6 (2) over `𝕊_{E,ϖ}` is equivalent to the family datum
condition over `B_C` for some cutoff `N`. -/
private theorem thm36DataE_iff {P : Polynomial ℤ} {p q k : ℕ}
    {C : LRVpt.Formula (Fin (p + 1) ⊕ Fin q)}
    {χX χY : LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0))}
    {χF : LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin 0))}
    {r : ℕ} {l : Fin r → ℕ}
    {ξ : Fin r → LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0))}
    {ε : (i : Fin r) → LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i)))}
    {θ : (i : Fin r) →
      LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l i + l i)))} :
    Thm36DataE P C χX χY χF r l ξ ε θ ↔
      ∃ N : ℕ, Section3.Thm36Data (familyBaseE P C) χX χY χF N r l ξ ε θ := by
  constructor
  · rintro ⟨hθQF, hACVF, hEv⟩
    obtain ⟨N, hN⟩ := eventuallyOnRoots_iff.mp hEv
    exact ⟨N, hθQF, fun K _ ϖ hM => onRootFibres_iff.mp (hACVF K ϖ hM), hN⟩
  · rintro ⟨N, hθQF, hACVF, hN⟩
    exact ⟨hθQF, fun K _ ϖ hM => onRootFibres_iff.mpr (hACVF K ϖ hM),
      eventuallyOnRoots_iff.mpr ⟨N, hN⟩⟩

/-- **Theorem 3.6 (1) over `𝕊_{E,ϖ}`.** -/
theorem thm36_1E (P : Polynomial ℤ) : Thm36_1E P := by
  intro p q k C hC χX
  obtain ⟨N, r, Pol, ψ, α, hψ, hα, hVFRV, hL, hEv⟩ :=
    theorem_3_6_1 (familyBaseE P C) (familyBaseE_isQF P hC) χX
  exact ⟨r, Pol, ψ, α, hψ, hα, hVFRV, hL, eventuallyOnRoots_iff.mpr ⟨N, hEv⟩⟩

/-- **Theorem 3.6 (2) over `𝕊_{E,ϖ}`.** -/
theorem thm36_2E (P : Polynomial ℤ) : Thm36_2E P := by
  intro p q k C hC χX χY χF
  obtain ⟨N, r, l, ξ, ε, θ, hData⟩ :=
    theorem_3_6_2 (familyBaseE P C) (familyBaseE_isQF P hC) χX χY χF
  exact ⟨r, l, ξ, ε, θ, thm36DataE_iff.mpr ⟨N, hData⟩⟩

/-- **Theorem 3.6 (3) over `𝕊_{E,ϖ}`.** -/
theorem thm36_3E (P : Polynomial ℤ) : Thm36_3E P := by
  intro p q k C hC χX χY χF r l ξ ε θ hDataE
  obtain ⟨N, hData⟩ := thm36DataE_iff.mp hDataE
  obtain ⟨⟨g, hgQF, hgPres⟩, hInt⟩ :=
    theorem_3_6_3 (familyBaseE P C) (familyBaseE_isQF P hC) χX χY χF N r l ξ ε θ hData
  refine ⟨⟨g, hgQF, fun K _ _ ϖ hM => onRootFibres_iff.mpr (hgPres K ϖ hM)⟩, ?_⟩
  intro g hgQF hgPres σ hσQF hσTot
  exact eventuallyOnRoots_iff.mpr (hInt g hgQF
    (fun K _ _ ϖ hM => onRootFibres_iff.mp (hgPres K ϖ hM)) σ hσQF
    (fun K _ ϖ hM => onRootFibres_iff.mp (hσTot K ϖ hM)))

end SpecializingHK.PaperII.Section6
