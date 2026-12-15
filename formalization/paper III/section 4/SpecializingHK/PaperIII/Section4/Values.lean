import SpecializingHK.PaperIII.Section4.Realization
import SpecializingHK.PaperIII.Section4.ValuesAux1
import SpecializingHK.PaperIII.Section4.ValuesAux2
import SpecializingHK.PaperIII.Section4.ValuesAux3

/-!
# Paper III, Section 4: values of `μ_K` (Proposition 4.6)

Over the base `K`, with the elements of paper III §3.1 (Fourier-ACVF's `Bounded.oD`, `cD`, `aD`,
`jD` for a radius named over the base, and `qD`):

1. `μ_K(𝐨_0) = 𝕃^{-1/2}`, `μ_K(𝐚_0) = 𝕃^{-1/2}(𝕃 - 1)`, `μ_K(𝐜_0) = 𝕃^{1/2}`; `μ_K(𝐪) = 𝕃^{1/2}` and
   `μ_K(𝐜_0 𝐨_0^{-1}) = 𝕃`.
2. For `γ ∈ ℤ` (the radius `v(t)^γ`): `μ_K([γ]_0) = 𝕃^{-γ}`, `μ_K(𝐨_γ) = 𝕃^{-1/2-γ}`,
   `μ_K(𝐜_γ) = 𝕃^{1/2-γ}`.
3. For `δ ∈ ℚ ∖ ℤ` (the radius `v(t)^δ`): `μ_K(𝐨_δ) = μ_K(𝐜_δ) = 𝕃^{1/2-⌈δ⌉}`, so
   `μ_K(𝐜_δ 𝐨_δ^{-1}) = 1`; `𝐨_δ` is a unit of `KRC_K` (Fourier-ACVF, Corollary 6.8 (1)). For
   `δ = -1/2` both are `𝕃^{1/2}`.
4. For `Ȳ ⊆ 𝕂^n` definable over `K`, `μ_K(⟦Ȳ⟧) = [Ȳ]` with `⟦Ȳ⟧ = 𝐨_0^{-n} [red⁻¹(Ȳ)]`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open SpecializingHK.PaperI.Section2
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- The radius `v(t)^q`, `q ∈ ℚ`, is named over the base `K`. -/
theorem gammaNamed_ratValue (q : ℚ) : Bounded.GammaNamed (L.S.base : Set M) (L.ratValue q) := by
  have _ := (inferInstance : CharZero (DiamondIntegral.Section2.VF M))
  exact L.gammaNamed_ratValue_aux q

/-- The map `K^⋄_K → KRC_K`. -/
abbrev toKRC : L.KDK →+* L.KRCK := Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)

/-- `𝐨_q`, the class of the open disc `{x | v(x) > q}` (radius `v(t)^q`), in `K^⋄_K`. -/
abbrev oK (q : ℚ) : L.KDK := Bounded.oD L.hc (ModelValueGroup M) (L.gammaNamed_ratValue q)

/-- `𝐜_q`, the class of the closed disc `{x | v(x) ≥ q}`, in `K^⋄_K`. -/
abbrev cK (q : ℚ) : L.KDK := Bounded.cD L.hc (ModelValueGroup M) (L.gammaNamed_ratValue q)

/-- `𝐚_q`, the class of the annulus `v⁻¹(q)`, in `K^⋄_K`. -/
abbrev aK (q : ℚ) : L.KDK := Bounded.aD L.hc (ModelValueGroup M) (L.gammaNamed_ratValue q)

/-- `[q]_0`, the class of a point with the form `q`, in `K^⋄_K`. -/
abbrev jK (q : ℚ) : L.KDK := Bounded.jD L.hc (L.gammaNamed_ratValue q) (ModelValueGroup M)

/-- **Proposition 4.6 (1).** -/
theorem proposition_4_6_1 :
    L.muK (L.oK 0) = KL _ false (-1 / 2) ∧
    L.muK (L.aK 0) = KL _ false (-1 / 2) * (KL _ false 1 - 1) ∧
    L.muK (L.cK 0) = KL _ false (1 / 2) ∧
    L.muKRC (Bounded.qD L.hc (ModelValueGroup M) (L.S.base : Set M)) = KL _ false (1 / 2) ∧
    ∃ h : IsUnit (L.toKRC (L.oK 0)),
      L.muKRC (L.toKRC (L.cK 0) * ↑h.unit⁻¹) = KL _ false 1 :=
  L.proposition_4_6_1_aux (L.gammaNamed_ratValue 0)

/-- **Proposition 4.6 (2).** For `γ ∈ ℤ`. -/
theorem proposition_4_6_2 (γ : ℤ) :
    L.muK (L.jK γ) = KL _ false (-γ) ∧
    L.muK (L.oK γ) = KL _ false (-1 / 2 - γ) ∧
    L.muK (L.cK γ) = KL _ false (1 / 2 - γ) :=
  L.proposition_4_6_2_aux γ (L.gammaNamed_ratValue γ)

/-- **Proposition 4.6 (3).** For `δ ∈ ℚ ∖ ℤ`. -/
theorem proposition_4_6_3 (δ : ℚ) (hδ : δ.den ≠ 1) :
    L.muK (L.oK δ) = KL _ false (1 / 2 - ⌈δ⌉) ∧
    L.muK (L.cK δ) = KL _ false (1 / 2 - ⌈δ⌉) ∧
    ∃ h : IsUnit (L.toKRC (L.oK δ)),
      L.muKRC (L.toKRC (L.cK δ) * ↑h.unit⁻¹) = 1 :=
  L.proposition_4_6_3_aux δ hδ (L.gammaNamed_ratValue δ)

/-- **Proposition 4.6 (3), `δ = -1/2`.** -/
theorem proposition_4_6_3_half :
    L.muK (L.oK (-1 / 2)) = KL _ false (1 / 2) ∧ L.muK (L.cK (-1 / 2)) = KL _ false (1 / 2) :=
  L.proposition_4_6_3_half_aux (L.gammaNamed_ratValue (-1 / 2))

/-- `red⁻¹(Ȳ) ⊆ 𝒪^n` for a residue set `Ȳ ⊆ 𝕂^n` definable over `K`, as an object of `μVF^⋄[n]`
over `K` with the form `0`. -/
def redObject {n : ℕ} (Y : Set (Fin n → Res M)) (hY : ResDef (L.S.base : Set M) Y) :
    DiamondIntegral.Section6.DiamondCategory.VFObject (L.S.base : Set M) n :=
  L.redObject_aux Y hY

theorem redObject_mem {n : ℕ} (Y : Set (Fin n → Res M)) (hY : ResDef (L.S.base : Set M) Y)
    (x : Fin n → DiamondIntegral.Section2.VF M) :
    (∃ t, (x, t) ∈ (L.redObject Y hY).carrier.carrier) ↔
      ∃ hx : ∀ i, x i ∈ (Values.presentationValuation (M := M)).valuationSubring,
        (fun i => IsLocalRing.residue _ ⟨x i, hx i⟩) ∈ Y := by
  have _ := (inferInstance : CharZero (DiamondIntegral.Section2.VF M))
  exact L.redObject_aux_mem Y hY x

theorem redObject_form {n : ℕ} (Y : Set (Fin n → Res M)) (hY : ResDef (L.S.base : Set M) Y)
    (z : (L.redObject Y hY).carrier) :
    DiamondIntegral.Section6.gammaMapValue (L.redObject Y hY).form z = 1 := by
  have _ := (inferInstance : CharZero (DiamondIntegral.Section2.VF M))
  exact L.redObject_aux_form Y hY z

/-- `red⁻¹(Ȳ)` has no `RV`-coordinates. -/
theorem redObject_labels {n : ℕ} (Y : Set (Fin n → Res M)) (hY : ResDef (L.S.base : Set M) Y) :
    (L.redObject Y hY).labels = 0 :=
  rfl

/-- `𝐨_0 √u⁻¹ = 𝐪⁻¹` is a unit of `KRC_K`. -/
theorem isUnit_toKRC_oK0 : IsUnit (L.toKRC (L.oK 0)) :=
  L.isUnit_toKRC_oK0_aux (L.gammaNamed_ratValue 0)

/-- `⟦Ȳ⟧ = 𝐨_0^{-n} [red⁻¹(Ȳ)] = (𝐨_0 √u⁻¹)^{-n} · [red⁻¹(Ȳ)] √u⁻ⁿ ∈ KRC_K`. -/
def resBracket {n : ℕ} (Y : Set (Fin n → Res M)) (hY : ResDef (L.S.base : Set M) Y) : L.KRCK :=
  ((L.isUnit_toKRC_oK0.unit⁻¹ : (L.KRCK)ˣ) : L.KRCK) ^ n *
    L.toKRC (Bounded.cls L.hc (L.redObject Y hY))

/-- **Proposition 4.6 (4).** `μ_K(⟦Ȳ⟧) = [Ȳ]`. -/
theorem proposition_4_6_4 {n : ℕ} (Y : Set (Fin n → Res M)) (hY : ResDef (L.S.base : Set M) Y) :
    letI := L.residueAlgebra
    L.muKRC (L.resBracket Y hY) =
      Kι _ false (resClass L.hc L.S.model00 L.S.base L.setup_residueField Y hY) :=
  L.proposition_4_6_4_aux Y hY (L.gammaNamed_ratValue 0) L.isUnit_toKRC_oK0

end LaurentSetting

end SpecializingHK.PaperIII.Section4
