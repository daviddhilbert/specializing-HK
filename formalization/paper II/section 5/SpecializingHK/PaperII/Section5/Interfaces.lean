import SpecializingHK.PaperII.Section5.Statements

/-!
# Paper II, Section 5: the properties used in the proofs of Theorems 5.4 and 5.7

The proofs of Theorems 5.4 and 5.7 have two parts: a property of `(L, b)` is certified at every
`ℵ₁`-saturated model of `HEN₀` (the motivic part, with Lemmas I.4.6 and I.5.3), and the property
implies the conclusion in `L` (the computation in `L`). This module states the properties and the
two parts as propositions, so that the parts can be proved separately.

* Theorem 5.4: the properties (P1)–(P3) of its proof (`P1`, `P2`, `P3`), the computation
  `Thm54Comp` and the certificate part `Thm54Cert`.
* Theorem 5.7: the data `P`, `V`, `ρ` in `L` with the properties `Θ_0` and `𝒫'` of its proof
  (`Thm57Hyp`), the computation `Thm57Comp` and the certificate part `Thm57Cert`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

/-! ## Theorem 5.4 -/


variable {p q k r : ℕ}

/-- (P1): `vol_L(A_{i,b}, ω_i) < ∞` for all `i`. -/
def P1 (E : Fin r → ExpCode p q k) : LocalProperty p q :=
  fun L b c => ∀ i, (E i).A.volL L b c < ⊤

/-- (P2): for all `i`, the formula for `ξ_i` defines a function `A_{i,b}(L) → L`, and the sets of
points of the objects `𝐄_{i,b}[c']` in `L` (here: `{x ∈ A_{i,b,t}(L) | ξ_i(x, t) - c' ∈ 𝔪_L}`) are
Borel. (The paper's (P2) says that the formulas for `𝐄_{i,b}[c']` define these sets in `L`; the
Borel property is what the computation uses, from Lemma I.4.9.) -/
def P2 (E : Fin r → ExpCode p q k) : LocalProperty p q :=
  fun L b c => ∀ i,
    (∀ (t : Fin (E i).A.m → L.RV) (x : Fin k → L.carrier), x ∈ (E i).A.fibreL L b c t →
      ∃! z : L.carrier,
        Holds L.pt (E i).ξ (Sum.elim ((E i).A.assignL L b c x t) (L.assign ![z] Fin.elim0))) ∧
    ∀ (c' : L.carrier) (t : Fin (E i).A.m → L.RV), MeasurableSet ((E i).shiftFibreL L b c c' t)

/-- (P3): for all `c' ∈ L` and `t' ∈ 𝒪_L`,
`∑_{n_i > 0} n_i φ_i(c') + ∑_{n_i < 0} |n_i| φ_i(c' + t') =
  ∑_{n_i > 0} n_i φ_i(c' + t') + ∑_{n_i < 0} |n_i| φ_i(c')`, with `φ_i(c') = vol_L(𝐄_{i,b}[c'])`. -/
def P3 (E : Fin r → ExpCode p q k) (n : Fin r → ℤ) : LocalProperty p q :=
  fun L b c => ∀ c' t' : L.carrier, t' ∈ integers L.carrier →
    (∑ i, if 0 < n i then (n i).toNat • (E i).shiftVolL L b c c'
      else (-n i).toNat • (E i).shiftVolL L b c (c' + t')) =
    ∑ i, if 0 < n i then (n i).toNat • (E i).shiftVolL L b c (c' + t')
      else (-n i).toNat • (E i).shiftVolL L b c c'

/-- **The computation in the proof of Theorem 5.4.** If the codes are quantifier free and
`(L, b)` satisfies (P1)–(P3), then each `(𝐄_{i,b})_L(ψ)` is well defined and
`∑_i n_i (𝐄_{i,b})_L(ψ) = 0` for every `ψ ∈ Ψ_L`. -/
def Thm54Comp : Prop :=
  ∀ {p q k r : ℕ} (E : Fin r → ExpCode p q k) (n : Fin r → ℤ), (∀ i, (E i).A.IsQF) →
    ∀ (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV),
      P1 E L b c → P2 E L b c → P3 E n L b c →
        (∀ i, (E i).WellDefinedL L b c) ∧
        ∀ ψ ∈ Psi L.carrier, ∑ i, (n i : ℂ) * (E i).expIntL L ψ b c = 0

/-- **The certificates in the proof of Theorem 5.4.** Under the hypotheses of Theorem 5.4, the
property (P1) ∧ (P2) ∧ (P3) is certified at `(𝕄, b)` for every `ℵ₁`-saturated `𝕄 ⊨ HEN₀` and every
`b ∈ B(𝕄)`. -/
def Thm54Cert : Prop :=
  ∀ {p q k r : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q)) (E : Fin r → ExpCode p q k) (n : Fin r → ℤ),
    (∀ i, (E i).IsFamily B) →
    (∀ (R : HenRealization) (b : Fin p ⊕ Fin q → R.M), IsSorted b → (∀ i, b i ∈ R.S.base) →
      Holds R.ϖ B b → ∀ D : Fin r → ExpDatum R.hc R.S k,
        (∀ i, (E i).RealizesIn R.S R.ϖ b (D i)) → StablyNegligible R.hc R.hv R.S D n) →
    ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 → Aleph1Saturated ϖ →
      ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s →
        CertifiedAt (fun L b c => P1 E L b c ∧ P2 E L b c ∧ P3 E n L b c) ϖ s

/-! ## Theorem 5.7 -/

section Local

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

/-- `vol_L(Y_γ, vv ∘ G) = ∫_{Y_γ(L)} q_L^{-val(G(y))} dμ_L(y)`. -/
def bernVol {n : ℕ} (G : MvPolynomial (Fin n) K) (γ : ℤ) : ℝ≥0∞ :=
  ∫⁻ y in bernY K G γ, qpow K (ord K (MvPolynomial.eval y G)) ∂(haarPi K n)

/-- `vol_L(𝐃_{a,γ}[c]) = ∫_{y ∈ Y_γ(L), val(a · y - c) > 0} q_L^{-val(G(y))} dμ_L(y)`. -/
def bernShiftVol {n : ℕ} (G : MvPolynomial (Fin n) K) (a : Fin n → K) (γ : ℤ) (c : K) : ℝ≥0∞ :=
  ∫⁻ y in {y | y ∈ bernY K G γ ∧ dot K a y - c ∈ maxIdeal K},
    qpow K (ord K (MvPolynomial.eval y G)) ∂(haarPi K n)

/-- The properties `L ⊨ Θ_0(b, m)` and `𝒫'(L, b, m)` of the proof of Theorem 5.7, for the data
`P`, `V = V(L)` and `ρ` that the formulas define in `L`:
* `P ≠ 0`, `{P ≠ 0} ⊆ V`, and `𝔬(a, ρ(a)) ⊆ V` for `a ∈ V` (`Θ_0`);
* for `a ∈ V`, `a' ∈ 𝔬(a, ρ(a))`, `γ' ≥ ρ(a)`, `c ∈ L` and `t ∈ 𝒪_L`: the four volumes
  `vol_L(𝐃_{a',γ'}[c])`, `vol_L(𝐃_{a',γ'}[c + t])`, `vol_L(𝐃_{a,ρ(a)}[c])`, `vol_L(𝐃_{a,ρ(a)}[c + t])`
  are finite, the difference of the first and the third equals the difference of the second and
  the fourth, and `vol_L(Y_{γ'}, vv ∘ G)`, `vol_L(Y_{ρ(a)}, vv ∘ G)` are finite (`𝒫'`). -/
def Thm57Hyp {n : ℕ} (G : MvPolynomial (Fin n) K) (P : MvPolynomial (Fin n) K)
    (V : Set (Fin n → K)) (ρ : (Fin n → K) → ℤ) : Prop :=
  P ≠ 0 ∧ {x | MvPolynomial.eval x P ≠ 0} ⊆ V ∧ (∀ a ∈ V, cube K a (ρ a) ⊆ V) ∧
  ∀ a ∈ V, ∀ a' ∈ cube K a (ρ a), ∀ γ' : ℤ, ρ a ≤ γ' → ∀ c t : K, t ∈ integers K →
    bernShiftVol K G a' γ' c < ⊤ ∧ bernShiftVol K G a' γ' (c + t) < ⊤ ∧
    bernShiftVol K G a (ρ a) c < ⊤ ∧ bernShiftVol K G a (ρ a) (c + t) < ⊤ ∧
    bernShiftVol K G a' γ' c + bernShiftVol K G a (ρ a) (c + t) =
      bernShiftVol K G a' γ' (c + t) + bernShiftVol K G a (ρ a) c ∧
    bernVol K G γ' < ⊤ ∧ bernVol K G (ρ a) < ⊤

end Local

/-- **The computation in the proof of Theorem 5.7.** If `G ≠ 0` and the data `P`, `V`, `ρ` in `L`
satisfy `Θ_0` and `𝒫'` (`Thm57Hyp`), then for every `ψ ∈ Ψ_L`, `𝓕(abs(G)_L)` agrees on
`W = {P ≠ 0}` with a function `g` that is locally constant on `W`. -/
def Thm57Comp : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K] {n : ℕ} (G P : MvPolynomial (Fin n) K)
    (V : Set (Fin n → K)) (ρ : (Fin n → K) → ℤ),
    G ≠ 0 → Thm57Hyp K G P V ρ →
      ∀ ψ ∈ Psi K, ∃ g : (Fin n → K) → ℂ,
        IsLocallyConstant (fun x : {x // MvPolynomial.eval x P ≠ 0} => g x.1) ∧
        AgreesOn K ψ G {x | MvPolynomial.eval x P ≠ 0} g

/-- **The certificates in the proof of Theorem 5.7.** For `n, d ≥ 1` there is `N` such that for every
`L ∈ 𝔏` with `p_L > N` and every nonzero `G ∈ L[y_1, …, y_n]` of degree at most `d` there are data
`P`, `V`, `ρ` in `L` with `Θ_0` and `𝒫'`. (The proof applies Theorem 5.6 over `𝕄 ⊨ HEN₀`, Lemma I.5.3
and Lemma I.4.6 (1)–(4).) -/
def Thm57Cert : Prop :=
  ∀ n d : ℕ, 1 ≤ n → 1 ≤ d → ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
    ∀ G : MvPolynomial (Fin n) L.carrier, G ≠ 0 → G.totalDegree ≤ d →
      ∃ (P : MvPolynomial (Fin n) L.carrier) (V : Set (Fin n → L.carrier))
        (ρ : (Fin n → L.carrier) → ℤ), Thm57Hyp L.carrier G P V ρ

end SpecializingHK.PaperII.Section5
