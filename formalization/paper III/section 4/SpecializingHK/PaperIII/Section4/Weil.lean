import SpecializingHK.PaperIII.Section4.Rel
import SpecializingHK.PaperIII.Section4.WeilAux1
import SpecializingHK.PaperIII.Section4.WeilAux2
import SpecializingHK.PaperIII.Section4.WeilAux3

/-!
# Paper III, Section 4: Example 4.12 (the one-variable Weil index)

* `phasedClass n φ = [𝔸^n_k, φ] ∈ 𝐊^exp_k` for a polynomial phase `φ`.
* `example_4_12_unit`: for `a ∈ k^×`, `[𝔸^1, a z^2]` is a unit:
  `[𝔸^1, a z^2][𝔸^1, -a z^2] = [𝔸^2, a(z^2 - w^2)] = [𝔸^2, a z w] = 𝕃`.
* For `u ∈ k[[t]]^×` with residue `ū`: the function `x ↦ 𝟙_𝒪(x) exp(u x²/2)` (`weilFn`, represented by
  `(d, x) ↦ 𝟙_{u x²/2 + 𝔪}(d)` on `𝒪`) has `μ^exp_K(∫ weilFn) = 𝕃^{-1/2} [𝔸^1_k, ū z²/2]`
  (`example_4_12_weil`), and `x ↦ 𝟙_{v(x) ≥ -1/2}(x) exp(t u x²/2)` has
  `μ^exp_K(∫) = 𝕃^{1/2}` (`example_4_12_half`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language Polynomial
open AlgebraicGeometry CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecializingHK.PaperI.Section2
open FourierSection2
open FourierSection3.Bdd (IFn IRep integralIFn)

namespace SpecializingHK.PaperIII.Section4

section Phased

variable {k : Type} [Field k] [CharZero k]

/-- `[𝔸^n_k, φ] ∈ 𝐊^exp_k`, the class of the affine space with a polynomial phase. -/
def phasedClass (n : ℕ) (φ : MvPolynomial (Fin n) k) : KExpPt k :=
  Kι _ true (K0.push (ConsSet.univ k n).toPt (K0.phased (ConsSet.univ k n) φ (fun h => by simp at h)))

/-- **Example 4.12, the unit.** For `a ∈ k^×`,
`[𝔸^1, a z^2] · [𝔸^1, -a z^2] = 𝕃`, so `[𝔸^1_k, a z^2]` is a unit of `𝐊^exp_k`. -/
theorem example_4_12_unit (a : k) (ha : a ≠ 0) :
    phasedClass 1 (MvPolynomial.C a * MvPolynomial.X 0 ^ 2) *
        phasedClass 1 (MvPolynomial.C (-a) * MvPolynomial.X 0 ^ 2) = KL _ true 1 ∧
      IsUnit (phasedClass 1 (MvPolynomial.C a * MvPolynomial.X 0 ^ 2)) := by
  exact example_4_12_unit_aux a ha

end Phased

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- The object `{(d, x) | v(x) ≥ ρ, v(d - c x²/2) > 0}` of `μVF^⋄[2]` over `K` with the form `0`, for
`c ∈ K` and a rational radius `ρ` (phase variable `d` first): the representative of
`x ↦ 𝟙_{v(x) ≥ ρ}(x) exp(c x²/2)`. -/
def weilObject (c : LaurentSeries k) (ρ : ℚ) :
    DiamondIntegral.Section6.DiamondCategory.VFObject (L.S.base : Set M) (1 + 1) :=
  L.weilObject_aux c ρ

theorem weilObject_mem (c : LaurentSeries k) (ρ : ℚ) (d x : DiamondIntegral.Section2.VF M) :
    (∃ s, (![d, x], s) ∈ (L.weilObject c ρ).carrier.carrier) ↔
      (L.ratValue ρ).val ≤ DiamondIntegral.Section2.vfValue x ∧
        (1 : DiamondIntegral.Section2.Gamma M).val <
          DiamondIntegral.Section2.vfValue (d - L.ι c * x ^ 2 / 2) :=
  L.weilObject_aux_mem c ρ d x

theorem weilObject_labels (c : LaurentSeries k) (ρ : ℚ) : (L.weilObject c ρ).labels = 0 :=
  L.weilObject_aux_labels c ρ

theorem weilObject_form (c : LaurentSeries k) (ρ : ℚ) (z : (L.weilObject c ρ).carrier) :
    DiamondIntegral.Section6.gammaMapValue (L.weilObject c ρ).form z = 1 :=
  L.weilObject_aux_form c ρ z

/-- The function `x ↦ 𝟙_{v(x) ≥ ρ}(x) exp(c x²/2) ∈ fn(VF, KCC)` over `K`. -/
def weilFn (c : LaurentSeries k) (ρ : ℚ) : IFn L.SetK 1 :=
  L.weilFn_aux c ρ

/-- `weilFn` is represented by `weilObject`. -/
theorem weilFn_rep (c : LaurentSeries k) (ρ : ℚ) :
    ∃ F : IRep L.SetK 1, Submodule.Quotient.mk F = L.weilFn c ρ ∧
      (F.1 : L.SetK.Fun (1 + 1)) = Quotient.mk _ (⟨[⟨0, L.weilObject c ρ⟩], []⟩ :
        Bounded.Rep (M := M) (L.S.base : Set M) (1 + 1)) :=
  ⟨L.weilIRep c ρ, rfl, rfl⟩

/-- **Example 4.12.** For `u ∈ k[[t]]^×` with residue `ū`, the integral of `exp(u x²/2)` over `𝒪` has
image `𝕃^{-1/2} [𝔸^1_k, ū z²/2]`. -/
theorem example_4_12_weil (u : PowerSeries k) (hu : IsUnit u) :
    L.muExpK (integralIFn L.SetK 1 (L.weilFn (HahnSeries.ofPowerSeries ℤ k u) 0)) =
      KL _ true (-1 / 2) *
        phasedClass 1 (MvPolynomial.C (PowerSeries.constantCoeff u / 2) * MvPolynomial.X 0 ^ 2) :=
  L.example_4_12_weil_aux u hu

/-- **Example 4.12.** The integral of `exp(t u x²/2)` over `{x | v(x) ≥ -1/2}` has image `𝕃^{1/2}`. -/
theorem example_4_12_half (u : PowerSeries k) (hu : IsUnit u) :
    L.muExpK (integralIFn L.SetK 1
      (L.weilFn (laurentT k * HahnSeries.ofPowerSeries ℤ k u) (-1 / 2))) = KL _ true (1 / 2) :=
  L.example_4_12_half_aux u hu

end LaurentSetting

end SpecializingHK.PaperIII.Section4
