import SpecializingHK.PaperII.Section3.Statements
import SpecializingHK.PaperII.Section3.Rem34
import SpecializingHK.PaperII.Section3.NormalForm
import SpecializingHK.PaperII.Section3.FieldQE
import SpecializingHK.PaperII.Section3.Prop32
import SpecializingHK.PaperII.Section3.Prop32Pullback
import SpecializingHK.PaperII.Section3.Lemma33
import SpecializingHK.PaperII.Section3.Prop35
import SpecializingHK.PaperII.Section3.Thm36One
import SpecializingHK.PaperII.Section3.Thm36Two
import SpecializingHK.PaperII.Section3.JacobianMorphism
import SpecializingHK.PaperII.Section3.Thm36Three
import SpecializingHK.PaperII.Section3.Thm36Pres

/-!
# Paper II, Section 3: the statements in the paper's numbering

`SpecializingHK.PaperII.<kind>_3_<n>`. The propositions they prove, and the encodings, are in
`SpecializingHK.PaperII.Section3.Statements`.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section6

namespace SpecializingHK.PaperII

/-- **Fact 3.1** [Yin, *Special transformations*, Proposition 6.4]: every `L_RV^+(𝕊)`-formula is
equivalent modulo `T^+_𝕊 = HenselianTheory.named E 𝕊` to a formula without quantifiers of the sort
`VF`. `E` is any expansion of `L_RV` by symbols on `RV`; the formulas are those of the many-sorted
language (well-sorted in the one-sorted encoding). Provided by special-transformations. -/
theorem fact_3_1 {C : Type} [LRV.Structure C] (E : _root_.FirstOrder.Language.{0, 0})
    (S : LRV.Substructure C) (sS : ↥(S : Set C) → SortTag)
    (hS : ∀ s, sortEval (sS s) (s : C)) :
    NamedLogic.HasVFQE sS (HenselianTheory.named E S) :=
  SpecialTransformations.Section6.Paper.proposition_6_4 E S sS hS

/-- **Fact 3.1** for every formula of the one-sorted encoding (also those that are not well
sorted), on tuples of the declared sorts. Derived from special-transformations' raw elimination. -/
theorem fact_3_1_raw : Section3.Fact31Raw := Section3.fact31Raw

/-- **Proposition 3.2.** Every `L_RV^+(𝕊)`-formula `χ(x, t)` is equivalent modulo `T^+_𝕊` to
`ψ(rv(P_1(x)), …, rv(P_r(x)), t)` with polynomials `P_i` over `VF(𝕊)` and `ψ` in the sort `RV`. -/
theorem proposition_3_2 : Section3.Prop32 :=
  Section3.prop32_of_normalForm Section3.normalFormVFQF

/-- **Proposition 3.2**, second sentence ("Thus …"): every set definable over `𝕊` in a model of
`T^+_𝕊` is the pullback, along `(x, t) ↦ (rv(P_1(x)), …, rv(P_r(x)), t)`, of a set definable in the
sort `RV`. -/
theorem proposition_3_2_pullback : Section3.Prop32Pullback :=
  Section3.prop32Pullback_of_prop32 proposition_3_2

/-- **Lemma 3.3.** If `b ∈ dcl⁺(𝕊, a)` then `b ∈ dcl(𝕊, a, e)` for a tuple `e` in
`RV(𝕄) ∩ dcl⁺(𝕊, a)`. -/
theorem lemma_3_3 : Section3.Lemma33 :=
  Section3.lemma33_of_prop32 proposition_3_2

/-- **Proposition 3.5.** A bijection definable in `𝕄⁺` over `𝕊` is piecewise the trace of a
bijection definable in `𝕌` over `𝕊`, over parameters in `RV` and commuting with the projection to
them. -/
theorem proposition_3_5 : Section3.Prop35 :=
  Section3.prop35_of_lemma33 lemma_3_3

/-- **The claim before Theorem 3.6**: a definable bijection `H` between subsets of `VF^k` has a
nonzero Jacobian outside a definable set of VF-dimension `< k` (a), and, with `J_H(x) = vv(Jac H(x))`
where the Jacobian is defined and nonzero and `0` otherwise, `H` is a morphism
`(dom H, σ ∘ H + J_H) → (ran H, σ)` in `μVF[k]` for every definable `σ` (b). -/
alias claim_before_theorem_3_6 := Section3.jacobian_morphism

/-- **Theorem 3.6 (1)**, family form: for an `L_RV(ϖ)`-formula `χ_X` there are `N`, polynomials
`P_i ∈ ℤ[ϖ][b][x]` and a formula `ψ` in the sort `RV` with
`X_{L,b,c} = {x | L ⊨ ψ(c, rv(P_1(b, x)), …)}` for `p_L > N` and `(b, c) ∈ B(L)`; `X_{L,b,c}` is Borel
and is the disjoint union of the sets `A_{b,s}(L)` over the `s` satisfying `ψ(c, ·)`. -/
theorem theorem_3_6_1 : Section3.Thm36_1 :=
  Section3.thm36_1_of_normalForm Section3.normalFormVFQF

/-- **Theorem 3.6 (2)**, family form: for `L_RV(ϖ)`-formulas `χ_X`, `χ_Y`, `χ_F` there are `N` and
finitely many triples `(ξ_i, ε_i, H_i)` (`H_i` a bijection definable in `𝕌` over `𝕊_ϖ`, given by a
quantifier-free graph, as in Proposition 3.5) that decompose every bijection `F_L : X_L → Y_L` with
graph `χ_F(L)`, for `p_L > N` and `(b, c) ∈ B(L)`. -/
theorem theorem_3_6_2 : Section3.Thm36_2 :=
  Section3.thm36_2_of_prop35 proposition_3_5

/-- **Theorem 3.6 (3)**, family form, for every datum `(ξ_i, ε_i, H_i)` as in (2): the functions
`(x, z) ↦ J_{H_{i,z}}(x)` have presentations in the sense of Lemma I.2.2; for any such
presentations, with `J_L` their value, and every `σ : VF^k → Γ` definable over `𝕊_ϖ` and given with
a presentation, there is `N_σ ≥ N` such that for `p_L > N_σ`:
(a) `σ` takes values in `ℚ` on `L^k` and `J_L` takes values in `ℚ` on `X_L`;
(b) the change of variables formula holds:
```
∫_{Y_L} q_L^{-σ(y)} dμ_L(y) = ∫_{X_L} q_L^{-σ(F_L(x)) - J_L(x)} dμ_L(x).
``` -/
theorem theorem_3_6_3 : Section3.Thm36_3 := Section3.thm36_3

/-- **Theorem 3.6 (3)**, last sentence: another choice of the presentations changes `J_L` only for
finitely many values of `p_L`. -/
theorem theorem_3_6_3_independent : Section3.Thm36_3Indep := Section3.thm36_3Indep

/-- **Theorem 3.6 (3)** with the canonical presentations `vv ∘ g_i`, `g_i` the graph of the
Jacobian of `H_{i,z}` where it is defined and nonzero and of `1` elsewhere (the form from which
`theorem_3_6_3` is derived). -/
theorem theorem_3_6_3_graph : Section3.Thm36_3Graph := Section3.thm36_3Graph

/-- **Theorem 3.6**, (1)–(3) together, in family form (the paper's statement is the case of no
parameters, `p = q = 0`, `B` a point), with the independence of the presentation in (3). -/
theorem theorem_3_6 :
    Section3.Thm36_1 ∧ Section3.Thm36_2 ∧ Section3.Thm36_3 ∧ Section3.Thm36_3Indep :=
  ⟨theorem_3_6_1, theorem_3_6_2, theorem_3_6_3, theorem_3_6_3_independent⟩

/-- **Remark 3.4** (the example): the origin is the only `ℚ((t))`-point of `y₁² = 2 y₂²`, and it is
not isolated. -/
theorem remark_3_4 : Section3.Rem34 := Section3.rem34

end SpecializingHK.PaperII
