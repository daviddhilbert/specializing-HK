import SpecializingHK.PaperI.Section2.Setting
import FubiniTheorems.Decomposition.RealGammaGroundElimination
import «section 8».Remark87

set_option autoImplicit false

namespace SpecializingHK.PaperI.Section2

open SpecialTransformations.Milestone0 (SortTag)
open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section4.GammaOrderLogic DiamondIntegral.Section4.RVMeasuredCharts
open DiamondIntegral.Section5 (EmptyGammaGround.base realGammaGround_definable_iff)
open DiamondIntegral.Section5.PuiseuxOriginal (PuiseuxAmbient)
open DiamondIntegral.Section8.Remark87 (X secondKind remark_8_7)

/-- Remark 2.12, second paragraph (Forey–Yin, Remark 8.7): the degree-one object `X P`,
given by `0 < vrv(u) < vv(t)` and `u ↦ u²`, has no weight-preserving bijection with definable
inverse to a set covered by a part of finite weight range and products `W × Δ♯` of the second
kind. These are the pieces in the image of the map in Hrushovski–Kazhdan, Proposition 10.10(2).
The square map gives weight `codeValue (x 0) ^ 2` in the multiplicatively written value group.

The parameter `P` supplies an elementary embedding of the concrete complex Puiseux model into
the common ambient `P.N` and the image of the Laurent uniformizer `t`. The hypothesis `hbase`
identifies the image of the tagged Laurent base `P.G.real` with `S.base`. Definability in the
statement is over `S.toGammaGroundContext.base`. Its Γ-names are values of RV points in `S.base`,
so they can be eliminated when applying `remark_8_7`. -/
theorem remark_2_12_not_surjective (P : PuiseuxAmbient) (S : PaperBase P.N)
    (hbase : P.G.real = S.base) {n b : ℕ} (Y : Set (Fin (n + 1) → P.N))
    (hY : DefinableOverBase S.toGammaGroundContext.base (fun _ : Fin (n + 1) => .rv) Y)
    (wY : (Fin (n + 1) → P.N) → Γ P.N) (Y₁ : Set (Fin (n + 1) → P.N))
    (weights : Finset (Γ P.N)) (hY₁ : ∀ y ∈ Y₁, wY y ∈ weights)
    (W : Fin b → Set (Fin n → P.N)) (hW : ∀ j, (W j).Finite)
    (hWd : ∀ j, DefinableOverBase S.toGammaGroundContext.base (fun _ : Fin n => .rv) (W j))
    (Δ : Fin b → Set (Γ P.N))
    (hΔ : ∀ j, GammaDefinable S.toGammaGroundContext.base {z : Fin 1 → Γ P.N | z 0 ∈ Δ j})
    (hcover : Y ⊆ Y₁ ∪ ⋃ j, secondKind P (W j) (Δ j))
    (hprod : ∀ j, secondKind P (W j) (Δ j) ⊆ Y)
    (hwprod : ∀ j, ∀ y ∈ secondKind P (W j) (Δ j), wY y = codeValue (y (Fin.last n)))
    (h : (Fin 1 → P.N) → (Fin (n + 1) → P.N)) (g : (Fin (n + 1) → P.N) → (Fin 1 → P.N))
    (hg : DefinableOverBase S.toGammaGroundContext.base (fun _ : Fin (1 + (n + 1)) => .rv)
      (graphOn Y g))
    (hhY : ∀ x ∈ X P, h x ∈ Y) (hhg : ∀ y ∈ Y, h (g y) = y) (hgX : ∀ y ∈ Y, g y ∈ X P)
    (hw : ∀ x ∈ X P, wY (h x) = codeValue (x 0) ^ 2) : False := by
  let B := S.toGammaGroundContext.base
  have hnames : ∀ γ ∈ B.gamma, GammaDefinableClosureAtBase (EmptyGammaGround.base B.real) γ := by
    rintro γ ⟨t, ht, rfl⟩
    let c : Code (M := P.N) := ⟨t.val, fun he => t.property (Subtype.ext he)⟩
    exact gamma_value_of_named_code (EmptyGammaGround.base B.real) c ht
  have hB : EmptyGammaGround.base B.real = DiamondIntegral.Section8.PuiseuxValues.base P := by
    change (⟨(S.base : Set P.N), ∅⟩ : Base (M := P.N)) = ⟨(P.G.real : Set P.N), ∅⟩
    rw [hbase]
  have hdef {k : ℕ} (sn : Fin k → SortTag) (A : Set (Fin k → P.N)) :=
    realGammaGround_definable_iff B hnames sn A
  rw [hB] at hdef
  exact remark_8_7 P Y ((hdef _ _).mp hY) wY Y₁ weights hY₁ W hW
    (fun j => (hdef _ _).mp (hWd j)) Δ (fun j => (hdef _ _).mp (hΔ j))
    hcover hprod hwprod h g ((hdef _ _).mp hg) hhY hhg hgX hw

end SpecializingHK.PaperI.Section2
