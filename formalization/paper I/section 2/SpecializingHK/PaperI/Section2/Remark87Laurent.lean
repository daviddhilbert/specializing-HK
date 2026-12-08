import SpecializingHK.PaperI.Section2.Remark87
import SpecializingHK.PaperI.Section2.LaurentBase

/-! Remark 2.12, second paragraph, instantiated at the Laurent base `𝕊 = ℂ((t))`. -/

set_option autoImplicit false

namespace SpecializingHK.PaperI.Section2

open SpecialTransformations.Milestone0 (SortTag)
open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section4.GammaOrderLogic DiamondIntegral.Section4.RVMeasuredCharts
open DiamondIntegral.Section5.PuiseuxOriginal (PuiseuxAmbient)
open DiamondIntegral.Section8.Remark87 (X secondKind)

/-- **Remark 2.12**, second paragraph (Forey–Yin, Remark 8.7), over the Laurent base
`𝕊 = ℂ((t))` (`laurentBase P`) of a Puiseux ambient `P`: the degree-one object `X P`, given by
`0 < vrv(u) < vv(t)` and `u ↦ u²`, has no weight-preserving bijection with definable inverse to a
set covered by a part of finite weight range and products `W × Δ♯` of the second kind (the pieces
in the image of the map in Hrushovski–Kazhdan, Proposition 10.10(2)). This is
`remark_2_12_not_surjective` with `S := laurentBase P`. -/
theorem remark_2_12_not_surjective_laurent (P : PuiseuxAmbient) {n b : ℕ}
    (Y : Set (Fin (n + 1) → P.N))
    (hY : DefinableOverBase (laurentBase P).toGammaGroundContext.base
      (fun _ : Fin (n + 1) => .rv) Y)
    (wY : (Fin (n + 1) → P.N) → Γ P.N) (Y₁ : Set (Fin (n + 1) → P.N))
    (weights : Finset (Γ P.N)) (hY₁ : ∀ y ∈ Y₁, wY y ∈ weights)
    (W : Fin b → Set (Fin n → P.N)) (hW : ∀ j, (W j).Finite)
    (hWd : ∀ j, DefinableOverBase (laurentBase P).toGammaGroundContext.base
      (fun _ : Fin n => .rv) (W j))
    (Δ : Fin b → Set (Γ P.N))
    (hΔ : ∀ j, GammaDefinable (laurentBase P).toGammaGroundContext.base
      {z : Fin 1 → Γ P.N | z 0 ∈ Δ j})
    (hcover : Y ⊆ Y₁ ∪ ⋃ j, secondKind P (W j) (Δ j))
    (hprod : ∀ j, secondKind P (W j) (Δ j) ⊆ Y)
    (hwprod : ∀ j, ∀ y ∈ secondKind P (W j) (Δ j), wY y = codeValue (y (Fin.last n)))
    (h : (Fin 1 → P.N) → (Fin (n + 1) → P.N)) (g : (Fin (n + 1) → P.N) → (Fin 1 → P.N))
    (hg : DefinableOverBase (laurentBase P).toGammaGroundContext.base
      (fun _ : Fin (1 + (n + 1)) => .rv) (graphOn Y g))
    (hhY : ∀ x ∈ X P, h x ∈ Y) (hhg : ∀ y ∈ Y, h (g y) = y) (hgX : ∀ y ∈ Y, g y ∈ X P)
    (hw : ∀ x ∈ X P, wY (h x) = codeValue (x 0) ^ 2) : False :=
  remark_2_12_not_surjective P (laurentBase P) (laurentBase_base P).symm Y hY wY Y₁ weights hY₁
    W hW hWd Δ hΔ hcover hprod hwprod h g hg hhY hhg hgX hw

end SpecializingHK.PaperI.Section2
