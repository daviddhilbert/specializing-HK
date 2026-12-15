import SpecializingHK.PaperIII.Section5.Basic

/-!
# Paper III, Section 5: the literature inputs

The standard facts that the proof of Proposition 5.1 quotes, each as a proposition that the
statements using it take as an explicit hypothesis (none is an `axiom`):

* `LangWeil`: fact (a), the Lang–Weil estimate for affine varieties over finite fields;
* `ChebotarevQuadratic`: fact (b), the Chebotarev density theorem in its quadratic case;
* `GeometricIntegralityOfFibres`: EGA IV₃, Théorème 9.7.7, geometric integrality of the fibres of a
  family over the ring of integers of a number field;
* `HenselizationInput`: the last sentence of fact (c), the henselization of a valued field is an
  immediate extension (Engler–Prestel), with its henselianity and the conjugacy of the extensions of
  the valuation, for every subfield of `VF` of every model of `ACVF(0,0)`.

The other parts of fact (c) (extensions of a valuation by a value-transcendental element, by a root
of an element of new value, by a lift of a transcendental residue, by a root of a lift of an
irreducible residue polynomial) are proved where they are used (`RVExtension`), and Gordan's
alternative is proved (`ValueMaps`). The `ℵ₁`-saturation of ultraproducts, fact (d), is not used: the
ambient model is a saturated elementary extension, whose existence is proved (paper I,
`input_saturated_homogeneous_extension`).
-/

set_option autoImplicit false

noncomputable section

open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open scoped NumberField

namespace SpecializingHK.PaperIII.Section5

/-- The points over `F` of the affine algebraic set defined by the polynomials `f`. -/
abbrev zeroSet {F : Type} [Field F] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) F) : Type :=
  {x : Fin n → F // ∀ j, MvPolynomial.eval x (f j) = 0}

/-- The polynomials `f` over a field `F` define a geometrically integral affine variety: they
generate a prime ideal of `F^a[X_1, …, X_n]`, `F^a` an algebraic closure of `F`. -/
def GeomIntegral {F : Type} [Field F] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) F) : Prop :=
  (Ideal.span (Set.range fun j => MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (f j))).IsPrime

/-- **Fact (a), Lang–Weil** (affine form). For all `n`, `m`, `D` there is a constant `C` such that,
for every finite field `𝔽_q` and every geometrically integral affine variety `V ⊆ 𝔸^n` over `𝔽_q`
defined by `m` polynomials of degree at most `D`, of dimension `d`,
`| |V(𝔽_q)| - q^d | ≤ C q^{d - 1/2}`.

S. Lang and A. Weil, *Number of points of varieties in finite fields*, Amer. J. Math. 76 (1954),
819–827, Theorem 1, applied to the projective closure of `V`, together with their Lemma 1 (an
algebraic set of dimension less than `d` has `O(q^{d-1})` points) applied to the boundary; the
constants depend only on the dimension and on the number and the degrees of the equations, as the
paper states. The dimension is the Krull dimension of `𝔽_q[X_1, …, X_n]/(f)`. -/
def LangWeil : Prop :=
  ∀ n m D : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [Finite F] (f : Fin m → MvPolynomial (Fin n) F),
    (∀ j, (f j).totalDegree ≤ D) → GeomIntegral f →
    ∀ d : ℕ, ringKrullDim (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) = d →
      |(Nat.card (zeroSet f) : ℝ) - (Nat.card F : ℝ) ^ d| ≤
        C * (Nat.card F : ℝ) ^ ((d : ℝ) - 1 / 2)

/-- **Fact (b), Chebotarev** (quadratic case). If an integer `c` of a number field `k₀` is not a
square in `k₀`, then there are infinitely many primes `𝔭` of `k₀` modulo which `c` is not a square.

J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer 1999, Chapter VII, §13
(Theorem 13.4), applied to the quadratic extension `k₀(√c)`. The paper states it for any `c ∈ k₀`;
the case of integral `c` used here is a special case. -/
def ChebotarevQuadratic : Prop :=
  ∀ (k₀ : Type) [Field k₀] [NumberField k₀] (c : 𝓞 k₀),
    ¬ IsSquare (algebraMap (𝓞 k₀) k₀ c) →
      {𝔭 : Ideal (𝓞 k₀) | 𝔭.IsMaximal ∧ ¬ IsSquare (Ideal.Quotient.mk 𝔭 c)}.Infinite

/-- **Geometric integrality of fibres** (EGA IV₃, Théorème 9.7.7). Let `k₀` be a number field and
`f_1, …, f_m ∈ 𝓞_{k₀}[X_1, …, X_n]`. If the generic fibre of `Spec 𝓞_{k₀}[X]/(f)` is geometrically
integral, then so is its fibre over every maximal ideal `𝔭` of `𝓞_{k₀}` outside a finite set: the
reductions of the `f_j` modulo `𝔭` define a geometrically integral variety over the residue field
`κ(𝔭) = 𝓞_{k₀}/𝔭` (`𝔭.ResidueField`).

A. Grothendieck, *Éléments de géométrie algébrique IV, troisième partie*, Publ. Math. IHÉS 28
(1966), Théorème 9.7.7 (the set of points of the base over which the fibre of a morphism of finite
presentation is geometrically integral is locally constructible; containing the generic point of
`Spec 𝓞_{k₀}`, it contains a nonempty open set, whose complement is finite). In the Stacks
Project the same local constructibility follows from Lemma 37.26.5 (Tag 0579: geometrically reduced
fibres) and Lemma 37.27.7 (Tag 055B: the number of geometrically irreducible components of the
fibres), since a fibre is geometrically integral iff it is geometrically reduced and geometrically
irreducible. -/
def GeometricIntegralityOfFibres : Prop :=
  ∀ (k₀ : Type) [Field k₀] [NumberField k₀] (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) (𝓞 k₀)),
    GeomIntegral (fun j => MvPolynomial.map (algebraMap (𝓞 k₀) k₀) (f j)) →
      ∃ S : Finset (Ideal (𝓞 k₀)), ∀ (𝔭 : Ideal (𝓞 k₀)) [𝔭.IsMaximal], 𝔭 ∉ S →
        GeomIntegral (fun j => MvPolynomial.map (algebraMap (𝓞 k₀) 𝔭.ResidueField) (f j))

/-- **Fact (c), last sentence: the henselization is an immediate extension**, for every subfield
`F` of `VF(𝕌)` of every model `𝕌` of `ACVF(0,0)` (paper I's `HenselizationInputFor`, which paper I
assumes for `F = ℚ(ϖ)`): the fixed field `F^h` of the decomposition group in the relative algebraic
closure `F^a` is henselian, has the value group and the residue field of `F`, and the extensions of
the valuation to `F^a` are conjugate. (In characteristic `0` the algebraic closure is separable, so
`F^h` is the henselization; the restriction to `ACVF(0,0)`, the paper's `ACVF`, matters: in positive
characteristic the purely inseparable closure of `F` would lie in `F^h`.)

A. J. Engler and A. Prestel, *Valued Fields*, Springer 2005, Theorems 5.2.2 and 5.2.5 and §3.2. -/
def HenselizationInput : Prop :=
  ∀ (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF], M ⊨ Axioms.ACVF00 →
    ∀ F : Subfield (Transfer.VFType (M := M)), SpecializingHK.PaperI.Section4.HenselizationInputFor F

end SpecializingHK.PaperIII.Section5
