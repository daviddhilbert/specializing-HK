import SpecializingHK.PaperII.Section6.Statements

/-!
# Paper II, Section 6: Theorem 3.6 over `𝕊_{E,ϖ}`

Theorem 3.6 (1)–(3) over the number-field base, from the family forms of Section 3
(`theorem_3_6_1`, `theorem_3_6_2`, `theorem_3_6_3`, `theorem_3_6_3_independent`,
`theorem_3_6_3_graph`) applied to `B_C = familyBaseE P C`.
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

/-- **Theorem 3.6 (3) over `𝕊_{E,ϖ}`** with the canonical presentations. -/
theorem thm36_3GraphE (P : Polynomial ℤ) : Thm36_3GraphE P := by
  intro p q k C hC χX χY χF r l ξ ε θ hDataE
  obtain ⟨N, hData⟩ := thm36DataE_iff.mp hDataE
  obtain ⟨⟨g, hgQF, hgPres⟩, hInt⟩ :=
    theorem_3_6_3_graph (familyBaseE P C) (familyBaseE_isQF P hC) χX χY χF N r l ξ ε θ hData
  refine ⟨⟨g, hgQF, fun K _ _ ϖ hM => onRootFibres_iff.mpr (hgPres K ϖ hM)⟩, ?_⟩
  intro g hgQF hgPres σ hσQF hσTot
  exact eventuallyOnRoots_iff.mpr (hInt g hgQF
    (fun K _ _ ϖ hM => onRootFibres_iff.mp (hgPres K ϖ hM)) σ hσQF
    (fun K _ ϖ hM => onRootFibres_iff.mp (hσTot K ϖ hM)))

/-- Validity of presentations over `𝕊_{E,ϖ}` is validity over `B_C = familyBaseE P C`. -/
private theorem jacPresValidE_iff {P : Polynomial ℤ} {p q k r : ℕ}
    {C : LRVpt.Formula (Fin (p + 1) ⊕ Fin q)} {l : Fin r → ℕ}
    {θ : (i : Fin r) →
      LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l i + l i)))}
    {τ : (i : Fin r) → PresCode ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i)))} :
    JacPresValidE P C θ τ ↔ Section3.JacPresValid (familyBaseE P C) θ τ := by
  constructor
  · rintro ⟨hQF, h⟩
    exact ⟨hQF, fun K _ _ ϖ hM => onRootFibres_iff.mp (h K ϖ hM)⟩
  · rintro ⟨hQF, h⟩
    exact ⟨hQF, fun K _ _ ϖ hM => onRootFibres_iff.mpr (h K ϖ hM)⟩

/-- **Theorem 3.6 (3) over `𝕊_{E,ϖ}`**, for arbitrary presentations. -/
theorem thm36_3E (P : Polynomial ℤ) : Thm36_3E P := by
  intro p q k C hC χX χY χF r l ξ ε θ hDataE
  obtain ⟨N, hData⟩ := thm36DataE_iff.mp hDataE
  obtain ⟨⟨τ, hτ⟩, hInt⟩ :=
    theorem_3_6_3 (familyBaseE P C) (familyBaseE_isQF P hC) χX χY χF N r l ξ ε θ hData
  refine ⟨⟨τ, jacPresValidE_iff.mpr hτ⟩, ?_⟩
  intro τ hτ σ hσQF hσTot
  obtain ⟨Nσ, -, hNσ⟩ := hInt τ (jacPresValidE_iff.mp hτ) σ hσQF
    (fun K _ ϖ hM => onRootFibres_iff.mp (hσTot K ϖ hM))
  exact eventuallyOnRoots_iff.mpr ⟨Nσ, hNσ⟩

/-- **Theorem 3.6 (3) over `𝕊_{E,ϖ}`**, last sentence: independence of the presentations. -/
theorem thm36_3IndepE (P : Polynomial ℤ) : Thm36_3IndepE P := by
  intro p q k C hC χX χY χF r l ξ ε θ hDataE τ₁ τ₂ h₁ h₂
  obtain ⟨N, hData⟩ := thm36DataE_iff.mp hDataE
  obtain ⟨N', hN'⟩ := theorem_3_6_3_independent (familyBaseE P C) (familyBaseE_isQF P hC)
    χX χY χF N r l ξ ε θ hData τ₁ τ₂ (jacPresValidE_iff.mp h₁) (jacPresValidE_iff.mp h₂)
  exact eventuallyOnRoots_iff.mpr ⟨N', hN'⟩

end SpecializingHK.PaperII.Section6
