import SpecializingHK.PaperIII.Section6.Spec62
import SpecializingHK.PaperIII.Section6.KCC61
import SpecializingHK.PaperIII.Section6.Ultra61

/-!
# Paper III, Remark 6.1 (1): complements to Proposition 3.5 over `𝕊_{E,ϖ}`

Complements to Proposition 3.5 over the number-field base `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` and the class
`𝔏_E` (`RootedLocalField D.P`), with complex specialization
```
  spCE : KCC_{𝕊_{E,ϖ}} →+* ℂ^{𝔓_E} / 𝔉_E
```
taking values in germs of complex-valued functions on the pairs `(T, ψ)` (`CharPairE D.P`) along
`largePPE D.P`:

* **After Proposition 3.5, parity non-injectivity of `spCE`** (`spCE_not_injective_odd`,
  `spCE_not_injective_even`): the complex specialization `spCE` on `KCC_{𝕊_{E,ϖ}}` is not
  injective when restricted to the pairs `(T, ψ)` with `v_T(ϖ_T)` odd, nor when restricted to the
  pairs with `v_T(ϖ_T)` even. The witnesses are the images in `KCC_{𝕊_{E,ϖ}}` of `𝐜_δ 𝐨_δ⁻¹ - 1`
  and `𝐜_δ 𝐨_δ⁻¹ - 𝐪²` (`δ = -v(ϖ)/2`), which are nonzero because their specializations are
  nonzero germs on the opposite parity.
* **Proposition 3.5 (5), last sentence** (`RingExprE`, `mulIFnAE`, `proposition_3_5_5_finite_E`,
  `proposition_3_5_5_finite_eq_E`): for finitely many given functions `f_1, …, f_k ∈ fn(A, KCC)`
  with representatives and finitely many identities `P_j(f_1, …, f_k) = 0` between them (where each
  `P_j` is a non-unital integer polynomial expression, built from `0` and the variables using `+`,
  `-`, and the pointwise product of values `mulIFnAE`), the corresponding numerical identities
  `P_j(f_{1, T, ψ}(a), …, f_{k, T, ψ}(a)) = 0` hold for all rooted local fields `T ∈ 𝔏_E` with
  `p_T > N`, uniformly in the root `ϑ_T`, the character `ψ ∈ Ψ_T`, and `a ∈ A(T)`.

## Encodings

* The base `𝕊_{E,ϖ}` is a `PaperBase M` `S` with `S.base = rootBase hc ϖ θ`, which is
  unconditionally henselian (`rootBase_paperBase_isHenselian`). No literature hypothesis is needed.
* Since `fn(A, KCC) = ifnAKCC (fourierSetting hc S) n A` is a ring without unit for the pointwise
  product of values (`mulIFnAE`), polynomial identities between `f_1, …, f_k` are encoded by
  `RingExprE k`, the inductive type of expressions built from `0` and `Fin k` by `+`, `-`, `·`.
  The lemmas `RingExprE.coeff_zero_toMvPolynomial`, `RingExprE.evalRing_eq_eval₂`, and
  `RingExprE.exists_toMvPolynomial_eq` identify `RingExprE k` with the integer polynomials in
  `MvPolynomial (Fin k) ℤ` having zero constant coefficient.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory ValuativeRel
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section6

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperII.Section5 (Psi)
open SpecializingHK.PaperIII.Section3

/-! ### After Proposition 3.5: non-injectivity of `spCE` restricted to a given parity -/

section ParityCE

private theorem exists_largePPE_order (D : PrimitivePolynomial) (N : ℕ) (n : ℤ) (hn : 0 < n) :
    ∃ p : CharPairE D.P, N < p.1.toPointedLocalField.p ∧ eT p.1 = n := by
  obtain ⟨T, hT⟩ := exists_rootedLocalField_gt D N
  let L := T.toPointedLocalField
  obtain ⟨a, ha, horder⟩ := ordZ_surjective (L := L.carrier) n
  let L' : PointedLocalField :=
    { L with point := a, isPoint := ⟨ha, (vL_lt_one_iff ha).2 (horder.symm ▸ hn)⟩ }
  let T' : RootedLocalField D.P :=
    { toPointedLocalField := L', theta := T.theta, root_eq := T.root_eq }
  obtain ⟨ψ, hψ⟩ := psi_nonempty T'.toPointedLocalField.carrier
  exact ⟨⟨T', ⟨ψ, hψ⟩⟩, hT, horder⟩

private theorem germCE_ne_zero_of_order (D : PrimitivePolynomial) (f : CharPairE D.P → ℂ)
    (n : ℤ) (hn : 0 < n) (hf : ∀ p : CharPairE D.P, eT p.1 = n → f p ≠ 0) :
    (f : Filter.Germ (largePPE D.P) ℂ) ≠ 0 := by
  intro hzero
  change (f : Filter.Germ (largePPE D.P) ℂ) = ↑(0 : CharPairE D.P → ℂ) at hzero
  obtain ⟨N, hN⟩ := (eventually_largePPE_iff _).mp (Filter.Germ.coe_eq.mp hzero)
  obtain ⟨p, hp, horder⟩ := exists_largePPE_order D N n hn
  exact hf p horder (hN p hp)

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial)
  (ϖ θ : M) (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

private theorem exists_halfDisc_ratio_KRC_E :
    ∃ y : KRC hc (S.base : Set M),
      spE hc D ϖ θ hU hθ S hS (rootBase_paperBase_isHenselian hc ϖ θ hU S hS) y =
        ↑(fun T : RootedLocalField D.P =>
          if Even (eT T) then ((T.toPointedLocalField.q : ℕ) : ℝ) else 1) := by
  let ϖv := SchwartzAux.ptVF ϖ hU
  have hϖ0 : ϖv ≠ 0 := SchwartzAux.ptVF_ne_zero ϖ hU
  obtain ⟨δ, hδ⟩ := Values.gamma_pow_surjective (M := M) 2 (by decide) (vϖ ϖv hϖ0 ^ (-1 : ℤ))
  obtain ⟨_, hsp⟩ := proposition_3_2_2_half_E hc D ϖ θ hU hθ S hS
    (rootBase_paperBase_isHenselian hc ϖ θ hU S hS) ϖv
    (SchwartzAux.ptVF_val ϖ hU) hϖ0 δ (by exact_mod_cast hδ)
  exact ⟨_, hsp⟩

/-- **Remark 6.1 (1), the sentence after Proposition 3.5 (odd valuations)**:
the complex specialization `spCE` on `KCC_{𝕊_{E,ϖ}}` is not injective when restricted to the
pairs `(T, ψ) ∈ 𝔓_E` with `v_T(ϖ_T)` odd.

Concretely, under the setting:
(i) `D` is a primitive integer polynomial defining `E = ℚ(ϑ)`, and `(ϖ, θ)` realizes
`ACVF(0,0) ∪ {ϖ ∈ 𝔪 \ 0}` with `P(θ) = 0`;
(ii) `S` is a `PaperBase M` with `S.base = rootBase hc ϖ θ` (`𝕊_{E,ϖ} = dcl(ϑ, ϖ)`),

there exist a nonzero `x ∈ KCC_{𝕊_{E,ϖ}}` (the image of `𝐜_δ 𝐨_δ⁻¹ - 1` with `δ = -v(ϖ)/2`
under `KRC → KCC`) and a function `f : CharPairE D.P → ℂ` representing `spCE(x)` such that
`f(T, ψ) = 0` whenever `v_T(ϖ_T)` is odd. Nonvanishing of `x` is detected by `spCE(x)` at pairs
with `v_T(ϖ_T) = 2`. -/
theorem spCE_not_injective_odd :
    ∃ x : KCC (fourierSetting hc S), x ≠ 0 ∧
      ∃ f : CharPairE D.P → ℂ, spCE hc D ϖ θ hU hθ S hS x = ↑f ∧
        ∀ p : CharPairE D.P, Odd (eT p.1) → f p = 0 := by
  let hhens := rootBase_paperBase_isHenselian hc ϖ θ hU S hS
  obtain ⟨y, hy⟩ := exists_halfDisc_ratio_KRC_E hc D ϖ θ hU hθ S hS
  let x₀ : KRC hc (S.base : Set M) := y - 1
  let fR (T : RootedLocalField D.P) : ℝ :=
    (if Even (eT T) then ((T.toPointedLocalField.q : ℕ) : ℝ) else 1) - 1
  let f (p : CharPairE D.P) : ℂ := (fR p.1 : ℂ)
  have hfR : spE hc D ϖ θ hU hθ S hS hhens x₀ = ↑fR := by
    rw [map_sub, hy, map_one]
    rfl
  have hf : spCE hc D ϖ θ hU hθ S hS (toKCC (fourierSetting hc S) x₀) = ↑f := by
    rw [spCE_toKCC hc D ϖ θ hU hθ S hS hhens x₀, hfR, toPPE_coe]
  refine ⟨toKCC (fourierSetting hc S) x₀, ?_, f, hf, ?_⟩
  · have hnonzero := germCE_ne_zero_of_order D f 2 (by decide) (by
      intro p hp
      have hEven : Even (eT p.1) := by rw [hp]; decide
      have hq : (1 : ℝ) < (p.1.toPointedLocalField.q : ℕ) := by
        exact_mod_cast (one_lt_q p.1.toPointedLocalField.carrier)
      have hne : fR p.1 ≠ 0 := by
        simpa only [fR, ite_eq_left hEven] using sub_ne_zero.mpr (ne_of_gt hq)
      exact Complex.ofReal_ne_zero.mpr hne)
    intro hx
    exact hnonzero (by rw [← hf, hx, map_zero])
  · intro p hp
    simp only [f, fR, ite_eq_right (Int.not_even_iff_odd.mpr hp), sub_self, Complex.ofReal_zero]

/-- **Remark 6.1 (1), the sentence after Proposition 3.5 (even valuations)**:
the complex specialization `spCE` on `KCC_{𝕊_{E,ϖ}}` is not injective when restricted to the
pairs `(T, ψ) ∈ 𝔓_E` with `v_T(ϖ_T)` even.

Under the setting:
(i) `D` is a primitive integer polynomial defining `E = ℚ(ϑ)`, and `(ϖ, θ)` realizes
`ACVF(0,0) ∪ {ϖ ∈ 𝔪 \ 0}` with `P(θ) = 0`;
(ii) `S` is a `PaperBase M` with `S.base = rootBase hc ϖ θ` (`𝕊_{E,ϖ} = dcl(ϑ, ϖ)`),

there exist a nonzero `x ∈ KCC_{𝕊_{E,ϖ}}` (the image of `𝐜_δ 𝐨_δ⁻¹ - 𝐪²` with `δ = -v(ϖ)/2`
under `KRC → KCC`) and a function `f : CharPairE D.P → ℂ` representing `spCE(x)` such that
`f(T, ψ) = 0` whenever `v_T(ϖ_T)` is even. Nonvanishing of `x` is detected by `spCE(x)` at pairs
with `v_T(ϖ_T) = 1`. -/
theorem spCE_not_injective_even :
    ∃ x : KCC (fourierSetting hc S), x ≠ 0 ∧
      ∃ f : CharPairE D.P → ℂ, spCE hc D ϖ θ hU hθ S hS x = ↑f ∧
        ∀ p : CharPairE D.P, Even (eT p.1) → f p = 0 := by
  let hhens := rootBase_paperBase_isHenselian hc ϖ θ hU S hS
  obtain ⟨y, hy⟩ := exists_halfDisc_ratio_KRC_E hc D ϖ θ hU hθ S hS
  let q := Bounded.qD hc (ModelValueGroup M) (S.base : Set M)
  have hq : spE hc D ϖ θ hU hθ S hS hhens (q * q) =
      ↑(fun T : RootedLocalField D.P => ((T.toPointedLocalField.q : ℕ) : ℝ)) := by
    have h := (proposition_3_2_1_q_E hc D ϖ θ hU hθ S hS hhens).2
    change spE hc D ϖ θ hU hθ S hS hhens (q * q) = qGermE D.P (fun _ => 1) at h
    simpa only [qGermE, Real.rpow_one] using h
  let x₀ : KRC hc (S.base : Set M) := y - q * q
  let fR (T : RootedLocalField D.P) : ℝ :=
    (if Even (eT T) then ((T.toPointedLocalField.q : ℕ) : ℝ) else 1) -
      ((T.toPointedLocalField.q : ℕ) : ℝ)
  let f (p : CharPairE D.P) : ℂ := (fR p.1 : ℂ)
  have hfR : spE hc D ϖ θ hU hθ S hS hhens x₀ = ↑fR := by
    rw [map_sub, hy, hq]
    rfl
  have hf : spCE hc D ϖ θ hU hθ S hS (toKCC (fourierSetting hc S) x₀) = ↑f := by
    rw [spCE_toKCC hc D ϖ θ hU hθ S hS hhens x₀, hfR, toPPE_coe]
  refine ⟨toKCC (fourierSetting hc S) x₀, ?_, f, hf, ?_⟩
  · have hnonzero := germCE_ne_zero_of_order D f 1 (by decide) (by
      intro p hp
      have hOdd : Odd (eT p.1) := by rw [hp]; decide
      have hqT : (1 : ℝ) < (p.1.toPointedLocalField.q : ℕ) := by
        exact_mod_cast (one_lt_q p.1.toPointedLocalField.carrier)
      have hne : fR p.1 ≠ 0 := by
        simpa only [fR, ite_eq_right (Int.not_even_iff_odd.mpr hOdd)] using
          sub_ne_zero.mpr (ne_of_lt hqT)
      exact Complex.ofReal_ne_zero.mpr hne)
    intro hx
    exact hnonzero (by rw [← hf, hx, map_zero])
  · intro p hp
    simp only [f, fR, ite_eq_left hp, sub_self, Complex.ofReal_zero]

end ParityCE

/-! ### Proposition 3.5 (5), last sentence: finitely many functions and identities -/

section RingExpressionsE

/-- Non-unital integer ring expressions in `k` variables, built from `0` and the variables by
addition, negation, and multiplication.

These encode integer polynomial expressions without constant term (as required for the non-unital
ring `fn(A, KCC)` with pointwise product of values); see `RingExprE.coeff_zero_toMvPolynomial`
and `RingExprE.exists_toMvPolynomial_eq`. -/
inductive RingExprE (k : ℕ) : Type
  | zero : RingExprE k
  | var : Fin k → RingExprE k
  | add : RingExprE k → RingExprE k → RingExprE k
  | neg : RingExprE k → RingExprE k
  | mul : RingExprE k → RingExprE k → RingExprE k

/-- Subtraction of two non-unital ring expressions (`e₁ - e₂ := e₁ + (-e₂)`). -/
def RingExprE.sub {k : ℕ} (e₁ e₂ : RingExprE k) : RingExprE k :=
  .add e₁ (.neg e₂)

/-- Evaluation of a non-unital ring expression in a type equipped with `0`, `+`, `-`, and `·`. -/
def RingExprE.eval {R : Type*} (z : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
    {k : ℕ} (v : Fin k → R) : RingExprE k → R
  | .zero => z
  | .var i => v i
  | .add e₁ e₂ => add (e₁.eval z add neg mul v) (e₂.eval z add neg mul v)
  | .neg e => neg (e.eval z add neg mul v)
  | .mul e₁ e₂ => mul (e₁.eval z add neg mul v) (e₂.eval z add neg mul v)

/-- Any map preserving `0`, `+`, `-`, and `·` commutes with `RingExprE.eval`. -/
theorem RingExprE.map_eval {R S : Type*}
    {zR : R} {addR : R → R → R} {negR : R → R} {mulR : R → R → R}
    {zS : S} {addS : S → S → S} {negS : S → S} {mulS : S → S → S}
    (φ : R → S) (hz : φ zR = zS)
    (hadd : ∀ a b, φ (addR a b) = addS (φ a) (φ b))
    (hneg : ∀ a, φ (negR a) = negS (φ a))
    (hmul : ∀ a b, φ (mulR a b) = mulS (φ a) (φ b))
    {k : ℕ} (v : Fin k → R) (e : RingExprE k) :
    φ (e.eval zR addR negR mulR v) = e.eval zS addS negS mulS (fun i => φ (v i)) := by
  induction e with
  | zero => exact hz
  | var i => rfl
  | add e₁ e₂ ih₁ ih₂ => simp only [RingExprE.eval, hadd, ih₁, ih₂]
  | neg e ih => simp only [RingExprE.eval, hneg, ih]
  | mul e₁ e₂ ih₁ ih₂ => simp only [RingExprE.eval, hmul, ih₁, ih₂]

/-- Evaluation of a non-unital ring expression in a ring `R`. -/
def RingExprE.evalRing {R : Type*} [Ring R] {k : ℕ} (v : Fin k → R) (e : RingExprE k) : R :=
  e.eval 0 (· + ·) (- ·) (· * ·) v

@[simp] theorem RingExprE.evalRing_zero {R : Type*} [Ring R] {k : ℕ} (v : Fin k → R) :
    (RingExprE.zero : RingExprE k).evalRing v = 0 := rfl

@[simp] theorem RingExprE.evalRing_var {R : Type*} [Ring R] {k : ℕ} (v : Fin k → R) (i : Fin k) :
    (RingExprE.var i).evalRing v = v i := rfl

@[simp] theorem RingExprE.evalRing_add {R : Type*} [Ring R] {k : ℕ} (v : Fin k → R)
    (e₁ e₂ : RingExprE k) :
    (RingExprE.add e₁ e₂).evalRing v = e₁.evalRing v + e₂.evalRing v := rfl

@[simp] theorem RingExprE.evalRing_neg {R : Type*} [Ring R] {k : ℕ} (v : Fin k → R)
    (e : RingExprE k) :
    (RingExprE.neg e).evalRing v = -(e.evalRing v) := rfl

@[simp] theorem RingExprE.evalRing_mul {R : Type*} [Ring R] {k : ℕ} (v : Fin k → R)
    (e₁ e₂ : RingExprE k) :
    (RingExprE.mul e₁ e₂).evalRing v = e₁.evalRing v * e₂.evalRing v := rfl

@[simp] theorem RingExprE.evalRing_sub {R : Type*} [Ring R] {k : ℕ} (v : Fin k → R)
    (e₁ e₂ : RingExprE k) :
    (e₁.sub e₂).evalRing v = e₁.evalRing v - e₂.evalRing v := by
  simp only [RingExprE.sub, RingExprE.evalRing_add, RingExprE.evalRing_neg, sub_eq_add_neg]

/-- Evaluating a non-unital ring expression at germs along a filter agrees with the germ of
pointwise evaluations. -/
theorem RingExprE.evalRing_germ {ι : Type*} {l : Filter ι} {R : Type*} [Ring R]
    {k : ℕ} (v : Fin k → ι → R) (e : RingExprE k) :
    e.evalRing (fun i => (v i : Filter.Germ l R)) =
      ↑(fun x : ι => e.evalRing (fun i => v i x)) := by
  induction e with
  | zero => rfl
  | var i => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [RingExprE.evalRing_add, ih₁, ih₂]
    rfl
  | neg e ih =>
    simp only [RingExprE.evalRing_neg, ih]
    rfl
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [RingExprE.evalRing_mul, ih₁, ih₂]
    rfl

/-- The multivariate integer polynomial represented by a `RingExprE`. -/
def RingExprE.toMvPolynomial {k : ℕ} (e : RingExprE k) : MvPolynomial (Fin k) ℤ :=
  e.evalRing MvPolynomial.X

/-- Every `RingExprE` represents an integer polynomial with zero constant coefficient. -/
theorem RingExprE.coeff_zero_toMvPolynomial {k : ℕ} (e : RingExprE k) :
    e.toMvPolynomial.coeff 0 = 0 := by
  induction e with
  | zero => simp [RingExprE.toMvPolynomial]
  | var i => exact MvPolynomial.coeff_zero_X i
  | add e₁ e₂ ih₁ ih₂ =>
    change (e₁.toMvPolynomial + e₂.toMvPolynomial).coeff 0 = 0
    simp [ih₁, ih₂]
  | neg e ih =>
    change (-e.toMvPolynomial).coeff 0 = 0
    simp [ih]
  | mul e₁ e₂ ih₁ _ =>
    change MvPolynomial.constantCoeff (e₁.toMvPolynomial * e₂.toMvPolynomial) = 0
    rw [map_mul]
    change e₁.toMvPolynomial.coeff 0 * e₂.toMvPolynomial.coeff 0 = 0
    rw [ih₁, zero_mul]

/-- In any commutative ring `R`, `e.evalRing v` agrees with `MvPolynomial.eval₂` on
`e.toMvPolynomial`. -/
theorem RingExprE.evalRing_eq_eval₂ {R : Type*} [CommRing R] {k : ℕ} (v : Fin k → R)
    (e : RingExprE k) :
    e.evalRing v = MvPolynomial.eval₂ (Int.castRingHom R) v e.toMvPolynomial := by
  induction e with
  | zero => simp [RingExprE.toMvPolynomial]
  | var i => simp [RingExprE.toMvPolynomial]
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [RingExprE.toMvPolynomial, RingExprE.evalRing_add, MvPolynomial.eval₂_add, ih₁, ih₂]
  | neg e ih =>
    simp only [RingExprE.toMvPolynomial, RingExprE.evalRing_neg, MvPolynomial.eval₂_neg, ih]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [RingExprE.toMvPolynomial, RingExprE.evalRing_mul, MvPolynomial.eval₂_mul, ih₁, ih₂]

private def nsmulExpr {k : ℕ} : ℕ → RingExprE k → RingExprE k
  | 0, _ => .zero
  | m + 1, e => .add (nsmulExpr m e) e

private theorem nsmulExpr_toMvPolynomial {k : ℕ} (m : ℕ) (e : RingExprE k) :
    (nsmulExpr m e).toMvPolynomial = m • e.toMvPolynomial := by
  induction m with
  | zero => simp [nsmulExpr, RingExprE.toMvPolynomial]
  | succ m ih =>
    simp only [nsmulExpr, RingExprE.toMvPolynomial, RingExprE.evalRing_add] at ih ⊢
    rw [ih, add_nsmul, one_nsmul]

private def zsmulExpr {k : ℕ} : ℤ → RingExprE k → RingExprE k
  | Int.ofNat m, e => nsmulExpr m e
  | Int.negSucc m, e => .neg (nsmulExpr (m + 1) e)

private theorem zsmulExpr_toMvPolynomial {k : ℕ} (c : ℤ) (e : RingExprE k) :
    (zsmulExpr c e).toMvPolynomial = c • e.toMvPolynomial := by
  cases c with
  | ofNat m =>
    simpa [zsmulExpr] using nsmulExpr_toMvPolynomial m e
  | negSucc m =>
    simp only [zsmulExpr, RingExprE.toMvPolynomial, RingExprE.evalRing_neg, negSucc_zsmul]
    exact congrArg (- ·) (nsmulExpr_toMvPolynomial (m + 1) e)

private def powSuccExpr {k : ℕ} (i : Fin k) : ℕ → RingExprE k
  | 0 => .var i
  | m + 1 => .mul (powSuccExpr i m) (.var i)

private theorem powSuccExpr_toMvPolynomial {k : ℕ} (i : Fin k) (m : ℕ) :
    (powSuccExpr i m).toMvPolynomial = MvPolynomial.X i ^ (m + 1) := by
  induction m with
  | zero => simp [powSuccExpr, RingExprE.toMvPolynomial]
  | succ m ih =>
    simp only [powSuccExpr, RingExprE.toMvPolynomial, RingExprE.evalRing_mul,
      RingExprE.evalRing_var] at ih ⊢
    rw [ih, ← pow_succ]

private theorem exists_toMvPolynomial_monomial_one {k : ℕ} (d : Fin k →₀ ℕ) (hd : d ≠ 0) :
    ∃ e : RingExprE k, e.toMvPolynomial = MvPolynomial.monomial d (1 : ℤ) := by
  induction d using Finsupp.induction with
  | zero => exact absurd rfl hd
  | single_add i b d' hi hb ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
    by_cases hd' : d' = 0
    · refine ⟨powSuccExpr i m, ?_⟩
      rw [powSuccExpr_toMvPolynomial, hd', add_zero, MvPolynomial.X_pow_eq_monomial]
    · obtain ⟨e', he'⟩ := ih hd'
      refine ⟨.mul (powSuccExpr i m) e', ?_⟩
      simp only [RingExprE.toMvPolynomial, RingExprE.evalRing_mul]
      rw [show (powSuccExpr i m).evalRing MvPolynomial.X = (powSuccExpr i m).toMvPolynomial from rfl,
        show e'.evalRing MvPolynomial.X = e'.toMvPolynomial from rfl,
        powSuccExpr_toMvPolynomial, he', MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]

private theorem exists_toMvPolynomial_monomial {k : ℕ} (d : Fin k →₀ ℕ) (hd : d ≠ 0) (c : ℤ) :
    ∃ e : RingExprE k, e.toMvPolynomial = MvPolynomial.monomial d c := by
  obtain ⟨e, he⟩ := exists_toMvPolynomial_monomial_one d hd
  refine ⟨zsmulExpr c e, ?_⟩
  rw [zsmulExpr_toMvPolynomial, he, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- Every integer polynomial in `k` variables with zero constant coefficient is represented by some
`RingExprE k`. -/
theorem RingExprE.exists_toMvPolynomial_eq {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (hP : P.coeff 0 = 0) :
    ∃ e : RingExprE k, e.toMvPolynomial = P := by
  have hsum : ∀ s : Finset (Fin k →₀ ℕ), (∀ d ∈ s, d ≠ 0) →
      ∃ e : RingExprE k, e.toMvPolynomial = ∑ d ∈ s, MvPolynomial.monomial d (P.coeff d) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨.zero, by simp [RingExprE.toMvPolynomial]⟩
    | @insert d s hds ih =>
      intro hnz
      obtain ⟨ed, hed⟩ := exists_toMvPolynomial_monomial d (hnz d (Finset.mem_insert_self d s))
        (P.coeff d)
      obtain ⟨es, hes⟩ := ih fun d' hd' => hnz d' (Finset.mem_insert_of_mem hd')
      refine ⟨.add ed es, ?_⟩
      simp only [RingExprE.toMvPolynomial, RingExprE.evalRing_add]
      rw [show ed.evalRing MvPolynomial.X = ed.toMvPolynomial from rfl,
        show es.evalRing MvPolynomial.X = es.toMvPolynomial from rfl,
        hed, hes, Finset.sum_insert hds]
  obtain ⟨e, he⟩ := hsum P.support fun d hd h0 => by
    rw [h0] at hd
    exact (MvPolynomial.mem_support_iff.mp hd) hP
  exact ⟨e, he.trans P.as_sum.symm⟩

end RingExpressionsE

section FiniteIdentitiesE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]

/-- Pointwise product of values on `fn(A, KCC) = ifnAKCC (fourierSetting hc S) n A`. -/
def mulIFnAE (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    {n : ℕ} (A : Set (Fin n → VF M))
    (f g : ifnAKCC (fourierSetting hc S) n A) :
    ifnAKCC (fourierSetting hc S) n A :=
  ⟨FourierSection4.Bdd.mulIFn (fourierSetting hc S) n f.1 g.1,
    Section3.mulIFn_mem_ifnAKCC hc S A f.1 g.1 f.2⟩

/-- Evaluation of a non-unital ring expression in `fn(A, KCC) = ifnAKCC (fourierSetting hc S) n A`,
using addition, negation, and the pointwise product of values (`mulIFnAE`). -/
def RingExprE.evalIFn (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    {n k : ℕ} (A : Set (Fin n → VF M))
    (f : Fin k → ifnAKCC (fourierSetting hc S) n A) (e : RingExprE k) :
    ifnAKCC (fourierSetting hc S) n A :=
  e.eval 0 (· + ·) (- ·) (mulIFnAE hc S A) f

@[simp] theorem RingExprE.evalIFn_zero (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {n k : ℕ} (A : Set (Fin n → VF M))
    (f : Fin k → ifnAKCC (fourierSetting hc S) n A) :
    (RingExprE.zero : RingExprE k).evalIFn hc S A f = 0 := rfl

@[simp] theorem RingExprE.evalIFn_var (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {n k : ℕ} (A : Set (Fin n → VF M))
    (f : Fin k → ifnAKCC (fourierSetting hc S) n A) (i : Fin k) :
    (RingExprE.var i).evalIFn hc S A f = f i := rfl

@[simp] theorem RingExprE.evalIFn_add (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {n k : ℕ} (A : Set (Fin n → VF M))
    (f : Fin k → ifnAKCC (fourierSetting hc S) n A) (e₁ e₂ : RingExprE k) :
    (RingExprE.add e₁ e₂).evalIFn hc S A f =
      e₁.evalIFn hc S A f + e₂.evalIFn hc S A f := rfl

@[simp] theorem RingExprE.evalIFn_neg (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {n k : ℕ} (A : Set (Fin n → VF M))
    (f : Fin k → ifnAKCC (fourierSetting hc S) n A) (e : RingExprE k) :
    (RingExprE.neg e).evalIFn hc S A f = -(e.evalIFn hc S A f) := rfl

@[simp] theorem RingExprE.evalIFn_mul (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {n k : ℕ} (A : Set (Fin n → VF M))
    (f : Fin k → ifnAKCC (fourierSetting hc S) n A) (e₁ e₂ : RingExprE k) :
    (RingExprE.mul e₁ e₂).evalIFn hc S A f =
      mulIFnAE hc S A (e₁.evalIFn hc S A f) (e₂.evalIFn hc S A f) := rfl

@[simp] theorem RingExprE.evalIFn_sub (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {n k : ℕ} (A : Set (Fin n → VF M))
    (f : Fin k → ifnAKCC (fourierSetting hc S) n A) (e₁ e₂ : RingExprE k) :
    (e₁.sub e₂).evalIFn hc S A f = e₁.evalIFn hc S A f - e₂.evalIFn hc S A f := by
  simp only [RingExprE.sub, RingExprE.evalIFn_add, RingExprE.evalIFn_neg, sub_eq_add_neg]

variable (hc : CanonicalStructure.IsCanonical (M := M))
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (5), last sentence**:
"For finitely many given functions and identities between them, the corresponding numerical
identities hold for all `L` with `p_L` larger than a bound that depends on them, uniformly in `a`
and `ψ`" (and, over `𝕊_{E,ϖ}`, uniformly in the choice of root `ϑ_L`).

Given:
(i) a quantifier-free definable set `A ⊆ VFⁿ` over `𝕊_{E,ϖ}`, defined by `α(ϑ, a)`;
(ii) finitely many functions `f_1, …, f_k ∈ fn(A, KCC)` with representatives `F_i ∈ IRep` and
`R_i ∈ Bounded.Rep`;
(iii) finitely many non-unital integer polynomial expressions `P_1, …, P_m : RingExprE k` such
that
```
  P_j(f_1, …, f_k) = 0   in fn(A, KCC)   (1 ≤ j ≤ m)
```
for the pointwise product of values (`mulIFnAE`),

there exists `N : ℕ` (depending on the functions and identities, but independent of the root,
character, and point) such that for every rooted local field `T ∈ 𝔏_E` with `p_T > N`, every
`ψ ∈ Ψ_T`, every `a ∈ A(T)`, and every `j : Fin m`,
```
  P_j(f_{1, T, ψ}(a), …, f_{k, T, ψ}(a)) = 0   in ℂ.
``` -/
theorem proposition_3_5_5_finite_E {n k m : ℕ}
    (α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin n → VF M))
    (hA : A = {a | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a))})
    (f : Fin k → ifnAKCC (fourierSetting hc S) n A)
    (F : Fin k → IRep (fourierSetting hc S) n)
    (R : Fin k → Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hR : ∀ i, Quotient.mk _ (R i) = (F i).1)
    (hF : ∀ i, (Submodule.Quotient.mk (F i) : IFn (fourierSetting hc S) n) = f i)
    (P : Fin m → RingExprE k)
    (hid : ∀ j, (P j).evalIFn hc S A f = 0) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
      ∀ a : Fin n → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt α (Fin.append ![T.theta] a) Fin.elim0 →
        ∀ j : Fin m,
          (P j).evalRing (fun i => locCE hc ϖ θ hθ.iVF S hS (R i) T ψ a) = 0 := by
  obtain ⟨Φ, hΦ_rep, hΦ_mul⟩ := proposition_3_5_5_hom_E hc D ϖ θ hU hθ S hS α hα A hA
  have hΦ_f (i : Fin k) :
      Φ (f i) = ↑(fun x : TriplesAE D.P α =>
        locCE hc ϖ θ hθ.iVF S hS (R i) x.1.1.1
          (x.1.1.2 : AddChar x.1.1.1.toPointedLocalField.carrier ℂ) x.1.2) :=
    hΦ_rep (f i) (F i) (R i) (hR i) (hF i)
  have hev : ∀ j : Fin m, ∀ᶠ x : TriplesAE D.P α in largeTAE D.P α,
      (P j).evalRing (fun i => locCE hc ϖ θ hθ.iVF S hS (R i) x.1.1.1
        (x.1.1.2 : AddChar x.1.1.1.toPointedLocalField.carrier ℂ) x.1.2) = 0 := by
    intro j
    have hgerm :
        (↑(fun x : TriplesAE D.P α =>
          (P j).evalRing (fun i => locCE hc ϖ θ hθ.iVF S hS (R i) x.1.1.1
            (x.1.1.2 : AddChar x.1.1.1.toPointedLocalField.carrier ℂ) x.1.2)) :
          Filter.Germ (largeTAE D.P α) ℂ) = ↑(fun _ : TriplesAE D.P α => (0 : ℂ)) := by
      calc
        (↑(fun x : TriplesAE D.P α =>
            (P j).evalRing (fun i => locCE hc ϖ θ hθ.iVF S hS (R i) x.1.1.1
              (x.1.1.2 : AddChar x.1.1.1.toPointedLocalField.carrier ℂ) x.1.2)) :
            Filter.Germ (largeTAE D.P α) ℂ)
            = (P j).evalRing (fun i =>
                (↑(fun x : TriplesAE D.P α =>
                  locCE hc ϖ θ hθ.iVF S hS (R i) x.1.1.1
                    (x.1.1.2 : AddChar x.1.1.1.toPointedLocalField.carrier ℂ) x.1.2) :
                  Filter.Germ (largeTAE D.P α) ℂ)) :=
              (RingExprE.evalRing_germ _ (P j)).symm
        _ = (P j).evalRing (fun i => Φ (f i)) := by
              congr 1; funext i; exact (hΦ_f i).symm
        _ = Φ ((P j).evalIFn hc S A f) :=
              (RingExprE.map_eval Φ (map_zero Φ) (map_add Φ) (map_neg Φ) hΦ_mul f (P j)).symm
        _ = Φ 0 := by rw [hid j]
        _ = 0 := map_zero Φ
        _ = ↑(fun _ : TriplesAE D.P α => (0 : ℂ)) := rfl
    exact Filter.Germ.coe_eq.mp hgerm
  obtain ⟨N, hN⟩ := (eventually_largeTAE_iff _).mp (Filter.eventually_all.mpr hev)
  exact ⟨N, fun T hT ψ hψ a ha j => hN ⟨⟨⟨T, ⟨ψ, hψ⟩⟩, a⟩, ha⟩ hT j⟩

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (5), last sentence (two-sided identities)**:
corollary of `proposition_3_5_5_finite_E` for finitely many equalities
`P_j(f_1, …, f_k) = Q_j(f_1, …, f_k)` in `fn(A, KCC)`. -/
theorem proposition_3_5_5_finite_eq_E {n k m : ℕ}
    (α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin n → VF M))
    (hA : A = {a | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a))})
    (f : Fin k → ifnAKCC (fourierSetting hc S) n A)
    (F : Fin k → IRep (fourierSetting hc S) n)
    (R : Fin k → Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hR : ∀ i, Quotient.mk _ (R i) = (F i).1)
    (hF : ∀ i, (Submodule.Quotient.mk (F i) : IFn (fourierSetting hc S) n) = f i)
    (P Q : Fin m → RingExprE k)
    (hid : ∀ j, (P j).evalIFn hc S A f = (Q j).evalIFn hc S A f) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
      ∀ a : Fin n → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt α (Fin.append ![T.theta] a) Fin.elim0 →
        ∀ j : Fin m,
          (P j).evalRing (fun i => locCE hc ϖ θ hθ.iVF S hS (R i) T ψ a) =
            (Q j).evalRing (fun i => locCE hc ϖ θ hθ.iVF S hS (R i) T ψ a) := by
  obtain ⟨N, hN⟩ := proposition_3_5_5_finite_E hc D ϖ θ hU hθ S hS α hα A hA f F R hR hF
    (fun j => (P j).sub (Q j)) (fun j => by rw [RingExprE.evalIFn_sub, hid j, sub_self])
  refine ⟨N, fun T hT ψ hψ a ha j => ?_⟩
  have h := hN T hT ψ hψ a ha j
  rw [RingExprE.evalRing_sub] at h
  exact sub_eq_zero.mp h

end FiniteIdentitiesE

end SpecializingHK.PaperIII.Section6
