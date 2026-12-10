import SpecializingHK.PaperI.Section2.Local.Haar
import SpecializingHK.PaperI.Section2.Local.Ord
import Mathlib.Algebra.Group.AddChar
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Paper II, Section 5: harmonic analysis on `L^n`

The local-field part of Section 5 of paper II (`paper/uniform-integration.tex`, "Integration with
an additive character", §§5.1–5.4): the characters `Ψ_L`, the space `𝒮(L^n)`, the Fourier
transform, the Fourier transform `𝓕(abs(G)_L)` of the distribution `abs(G)_L`, cubes, and the
statements of Lemma 5.5, equation (5.2) and Theorem 5.7.

Everything here is stated for an arbitrary nonarchimedean local field `K` in Mathlib's sense
(`[Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]`), with the Haar
measure `haarPi K n` of paper I, normalized by `μ_K(𝔪_K) = 1`, and the normalized order
`ord K : K → ℤ ∪ {∞}` of paper I (`ord K 0 = ∞`). No point `ϖ` is needed.

## `𝒮(L^n)` (reusable)

`IsSchwartzBruhat K φ` says that `φ : K^n → ℂ` is locally constant with compact support, and
`schwartzBruhat K n` is the `ℂ`-submodule of these functions, the space `𝒮(L^n)` of the paper.
This is the single definition of the space of Schwartz–Bruhat functions on `K^n` in the project;
paper III uses it as well. A locally constant function has clopen support, so "the support of `φ`"
may be read as `Function.support φ` or as `tsupport φ`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI.Section2

section Local

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-! ## Characters, absolute values, dot products -/

/-- `Ψ_L`: the additive characters `ψ : L → ℂ^×` that are trivial on `𝔪_L` and nontrivial on
`𝒪_L`. (An `AddChar K ℂ` takes values in `ℂ^×`, since `ψ(x) ψ(-x) = ψ(0) = 1`.) -/
def Psi : Set (AddChar K ℂ) :=
  {ψ | (∀ x ∈ maxIdeal K, ψ x = 1) ∧ ∃ x ∈ integers K, ψ x ≠ 1}

/-- The normalized absolute value `abs(x)_L = q_L^{-val(x)}` as a real number, with `abs(0)_L = 0`. -/
def absR (x : K) : ℝ :=
  (qpow K (ord K x)).toReal

/-- `x · y = ∑_i x_i y_i`. -/
def dot {n : ℕ} (x y : Fin n → K) : K :=
  ∑ i, x i * y i

/-! ## `𝒮(L^n)` and the Fourier transform -/

/-- `φ ∈ 𝒮(L^n)`: `φ : L^n → ℂ` is locally constant with compact support. -/
def IsSchwartzBruhat {n : ℕ} (φ : (Fin n → K) → ℂ) : Prop :=
  IsLocallyConstant φ ∧ HasCompactSupport φ

/-- `𝒮(L^n)`, the space of the locally constant functions `L^n → ℂ` with compact support, as a
`ℂ`-submodule of all functions. -/
def schwartzBruhat (n : ℕ) : Submodule ℂ ((Fin n → K) → ℂ) where
  carrier := {φ | IsSchwartzBruhat K φ}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' := fun {φ φ'} hφ hφ' =>
    ⟨IsLocallyConstant.comp₂ hφ.1 hφ'.1 (· + ·), hφ.2.add hφ'.2⟩
  smul_mem' := fun c φ hφ => ⟨hφ.1.comp (c • ·), hφ.2.smul_left⟩

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
theorem mem_schwartzBruhat {n : ℕ} (φ : (Fin n → K) → ℂ) :
    φ ∈ schwartzBruhat K n ↔ IsSchwartzBruhat K φ :=
  Iff.rfl

/-! The measurable structure on `K` is the Borel σ-algebra (a parameter, as in paper I). -/

variable [MeasurableSpace K] [BorelSpace K]

/-- The Fourier transform `φ̂(y) = ∫_{L^n} φ(x) ψ(x · y) dμ_L(x)`. -/
def fourier (ψ : AddChar K ℂ) {n : ℕ} (φ : (Fin n → K) → ℂ) (y : Fin n → K) : ℂ :=
  ∫ x, φ x * ψ (dot K x y) ∂(haarPi K n)

/-- `abs(G(y))_L` for a polynomial `G ∈ L[y_1, …, y_n]`. -/
def polyAbs {n : ℕ} (G : MvPolynomial (Fin n) K) (y : Fin n → K) : ℝ :=
  absR K (MvPolynomial.eval y G)

/-- The value of the distribution `abs(G)_L` at `φ`: `∫ φ abs(G)_L dμ_L`. -/
def absDistr {n : ℕ} (G : MvPolynomial (Fin n) K) (φ : (Fin n → K) → ℂ) : ℂ :=
  ∫ y, φ y * (polyAbs K G y : ℂ) ∂(haarPi K n)

/-- The Fourier transform of the distribution `abs(G)_L`:
`𝓕(abs(G)_L)(φ) = ∫_{L^n} φ̂(y) abs(G(y))_L dμ_L(y)`. -/
def fourierAbs (ψ : AddChar K ℂ) {n : ℕ} (G : MvPolynomial (Fin n) K)
    (φ : (Fin n → K) → ℂ) : ℂ :=
  ∫ y, fourier K ψ φ y * (polyAbs K G y : ℂ) ∂(haarPi K n)

/-- `𝓕(abs(G)_L)` agrees with `g` on `W`: `𝓕(abs(G)_L)(φ) = ∫_W g φ dμ_L` for every
`φ ∈ 𝒮(L^n)` whose support is contained in `W`. (The paper takes `W` open and `g : W → ℂ`
locally constant; here `g` is a function on `L^n` whose values off `W` play no role, and the
statements that use this notion say that `W` is open and that `g` is locally constant on `W`.) -/
def AgreesOn (ψ : AddChar K ℂ) {n : ℕ} (G : MvPolynomial (Fin n) K) (W : Set (Fin n → K))
    (g : (Fin n → K) → ℂ) : Prop :=
  ∀ φ : (Fin n → K) → ℂ, IsSchwartzBruhat K φ → Function.support φ ⊆ W →
    fourierAbs K ψ G φ = ∫ x in W, g x * φ x ∂(haarPi K n)

/-! ## Cubes -/

/-- The cube `𝔬(a, γ)(L) = {x ∈ L^n | val(x_i - a_i) > γ for all i}` (an open polydisc). -/
def cube {n : ℕ} (a : Fin n → K) (γ : ℤ) : Set (Fin n → K) :=
  {x | ∀ i, (γ : WithTop ℤ) < ord K (x i - a i)}

/-- `q_L^{-nγ}` as a complex number. -/
def qpowC (n : ℕ) (γ : ℤ) : ℂ :=
  (q K : ℂ) ^ (-((n : ℤ) * γ))

/-- The text before Lemma 5.5: the cube `𝔬(a, γ)(L)` is the translate by `a` of
`(𝔪_L^{γ+1})^n = {x | val(x_i) ≥ γ + 1 for all i}` and has measure `q_L^{-nγ}`. -/
def CubeFacts : Prop :=
  ∀ {n : ℕ} (a : Fin n → K) (γ : ℤ),
    cube K a γ = (a + ·) '' {x : Fin n → K | ∀ i, ((γ + 1 : ℤ) : WithTop ℤ) ≤ ord K (x i)} ∧
    haarPi K n (cube K a γ) = (q K : ℝ≥0∞) ^ (-((n : ℤ) * γ))

/-- The text after the definition of `𝒮(L^n)`: for `ψ ∈ Ψ_L`, the Fourier transform of
`φ ∈ 𝒮(L^n)` is again in `𝒮(L^n)`. -/
def FourierMem : Prop :=
  ∀ ψ ∈ Psi K, ∀ {n : ℕ} (φ : (Fin n → K) → ℂ), IsSchwartzBruhat K φ →
    IsSchwartzBruhat K (fourier K ψ φ)

/-- The text before the definition of `𝓕(abs(G)_L)`: `abs(G)_L` is locally bounded (bounded on
every compact set), so `φ abs(G)_L` is integrable for every `φ ∈ 𝒮(L^n)` and
`φ ↦ ∫ φ abs(G)_L dμ_L` is defined; with `FourierMem`, so is `𝓕(abs(G)_L)(φ)`. -/
def AbsLocallyBounded : Prop :=
  ∀ {n : ℕ} (G : MvPolynomial (Fin n) K),
    (∀ C : Set (Fin n → K), IsCompact C → BddAbove (polyAbs K G '' C)) ∧
    ∀ φ : (Fin n → K) → ℂ, IsSchwartzBruhat K φ →
      Integrable (fun y => φ y * (polyAbs K G y : ℂ)) (haarPi K n)

/-- **Lemma 5.5.** Let `ψ ∈ Ψ_L`, `a ∈ L^n`, `γ ∈ ℤ` and `φ` the characteristic function of
`𝔬(a, γ)(L)`. Then `φ̂(y) = q_L^{-nγ} ψ(a · y)` if `val(y_i) ≥ -γ` for all `i`, and `φ̂(y) = 0`
otherwise. -/
def Lemma55 : Prop :=
  ∀ ψ ∈ Psi K, ∀ {n : ℕ} (a : Fin n → K) (γ : ℤ) (y : Fin n → K),
    fourier K ψ ((cube K a γ).indicator 1) y =
      if ∀ i, ((-γ : ℤ) : WithTop ℤ) ≤ ord K (y i) then qpowC K n γ * ψ (dot K a y) else 0

/-! ## The integral of `𝐃_{a,γ}` in `L`, and (5.2) -/

/-- `Y_γ(L) = {y ∈ L^n | G(y) ≠ 0 and val(y_i) ≥ -γ for all i}`. -/
def bernY {n : ℕ} (G : MvPolynomial (Fin n) K) (γ : ℤ) : Set (Fin n → K) :=
  {y | MvPolynomial.eval y G ≠ 0 ∧ ∀ i, ((-γ : ℤ) : WithTop ℤ) ≤ ord K (y i)}

/-- `(𝐃_{a,γ})_L(ψ) = ∫_{Y_γ(L)} q_L^{-val(G(y))} ψ(a · y) dμ_L(y)`, the integral of the
exponential datum `𝐃_{a,γ} = (Y_γ, val ∘ G, ξ_a)`, `ξ_a(y) = a · y`, in `L` (it has no `RV`
coordinates; `q_L^{-val(G(y))} = abs(G(y))_L`). `Statements` identifies it with the integral
`expIntL` of the code of `𝐃_{a,γ}`. -/
def bernDL (ψ : AddChar K ℂ) {n : ℕ} (G : MvPolynomial (Fin n) K) (a : Fin n → K) (γ : ℤ) : ℂ :=
  ∫ y in bernY K G γ, (polyAbs K G y : ℂ) * ψ (dot K a y) ∂(haarPi K n)

/-- **Equation (5.2).** If `G` is a nonzero polynomial over `L`, `a ∈ L^n`, `γ ∈ ℤ` and `φ` is the
characteristic function of `𝔬(a, γ)(L)`, then `𝓕(abs(G)_L)(φ) = q_L^{-nγ} (𝐃_{a,γ})_L(ψ)`, for
every `ψ ∈ Ψ_L`. -/
def Eq52 : Prop :=
  ∀ ψ ∈ Psi K, ∀ {n : ℕ} (G : MvPolynomial (Fin n) K), G ≠ 0 → ∀ (a : Fin n → K) (γ : ℤ),
    fourierAbs K ψ G ((cube K a γ).indicator 1) = qpowC K n γ * bernDL K ψ G a γ

end Local

/-! ## Theorem 5.7 -/

/-- The conclusion of Theorem 5.7 for one local field `K`, one character `ψ` and one polynomial
`G`: there are a nonzero polynomial `P ∈ L[x_1, …, x_n]` and a function `g`, locally constant on
the open set `W = {x | P(x) ≠ 0}`, such that `𝓕(abs(G)_L)` agrees with `g` on `W`. -/
def BernsteinConclusion (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] (ψ : AddChar K ℂ) {n : ℕ} (G : MvPolynomial (Fin n) K) : Prop :=
  ∃ (P : MvPolynomial (Fin n) K) (g : (Fin n → K) → ℂ), P ≠ 0 ∧
    IsLocallyConstant (fun x : {x // MvPolynomial.eval x P ≠ 0} => g x.1) ∧
    AgreesOn K ψ G {x | MvPolynomial.eval x P ≠ 0} g

/-- **Theorem 5.7** (Bernstein's theorem for local fields). Let `n, d ≥ 1`. There is an integer `N`
such that for every nonarchimedean local field `L` with `p_L > N`, every `ψ ∈ Ψ_L` and every nonzero
polynomial `G ∈ L[y_1, …, y_n]` of degree at most `d`, there are a nonzero polynomial
`P ∈ L[x_1, …, x_n]` and a locally constant function `g` on `W = {x ∈ L^n | P(x) ≠ 0}` such that
`𝓕(abs(G)_L)` agrees with `g` on `W`. -/
def Thm57 : Prop :=
  ∀ n d : ℕ, 1 ≤ n → 1 ≤ d → ∃ N : ℕ,
    ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
      [MeasurableSpace K] [BorelSpace K],
      N < p K → ∀ ψ ∈ Psi K, ∀ G : MvPolynomial (Fin n) K, G ≠ 0 → G.totalDegree ≤ d →
        BernsteinConclusion K ψ G

/-! ## Remark 5.8 (2) -/

/-- **Remark 5.8 (2)**, first part: every nontrivial continuous additive character `ψ'` of `L` is
`x ↦ ψ(e x)` for some `ψ ∈ Ψ_L` and `e ∈ L^×`. (The paper says "every nontrivial additive
character"; characters of a local field are taken continuous, and without continuity the statement
fails.) -/
def Rem58_2a : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ψ' : AddChar K ℂ), Continuous ψ' → ψ' ≠ 1 →
    ∃ ψ ∈ Psi K, ∃ e : K, e ≠ 0 ∧ ∀ x, ψ' x = ψ (e * x)

/-- **Remark 5.8 (2)**, second part: for `e ∈ L^×` the substitution `y ↦ e y` preserves the degree
of a polynomial, so it maps the polynomials of degree at most `d` onto themselves. -/
def Rem58_2b : Prop :=
  ∀ (K : Type) [Field K] {n : ℕ} (e : K), e ≠ 0 → ∀ G : MvPolynomial (Fin n) K,
    (MvPolynomial.aeval (R := K) (fun i => e • (MvPolynomial.X i : MvPolynomial (Fin n) K)) G).totalDegree =
      G.totalDegree

/-- **Remark 5.8 (2)**, the consequence ("the restriction to `Ψ_L` is harmless"): the conclusion of
Theorem 5.7 holds for every nontrivial continuous additive character. For `n, d ≥ 1` there is `N`
such that for every `L` with `p_L > N`, every nontrivial continuous `ψ'` and every nonzero `G` of
degree at most `d`, there are `P ≠ 0` and `g` locally constant on `{P ≠ 0}` such that the Fourier
transform of `abs(G)_L` with respect to `ψ'` agrees with `g` on `{P ≠ 0}`. -/
def Rem58_2c : Prop :=
  ∀ n d : ℕ, 1 ≤ n → 1 ≤ d → ∃ N : ℕ,
    ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
      [MeasurableSpace K] [BorelSpace K],
      N < p K → ∀ ψ' : AddChar K ℂ, Continuous ψ' → ψ' ≠ 1 →
        ∀ G : MvPolynomial (Fin n) K, G ≠ 0 → G.totalDegree ≤ d → BernsteinConclusion K ψ' G

end SpecializingHK.PaperII.Section5
