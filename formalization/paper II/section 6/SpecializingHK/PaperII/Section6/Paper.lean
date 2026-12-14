import SpecializingHK.PaperII.Section6.Thm36E
import SpecializingHK.PaperII.Section6.EPoly
import SpecializingHK.PaperII.Section6.Thm42E
import SpecializingHK.PaperII.Section6.ValuesE
import SpecializingHK.PaperII.Section6.Cor46E
import SpecializingHK.PaperII.Section6.Prop41E
import SpecializingHK.PaperII.Section6.Thm54E

/-!
# Paper II, Section 6: the statements in the paper's numbering

`paper/uniform-integration.tex`, §6 "Number-field bases", Remark 6.1. The propositions are defined
in `SpecializingHK.PaperII.Section6.Statements` (with the encodings in its docstring) and proved in
the other modules of this package, by applying the family forms of Sections 3–5 to paper I's
`B_C = familyBaseE P C`, the set of the `(y, b)` with `P(y) = 0` and `b ∈ C_y`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF)

namespace SpecializingHK.PaperII

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section6
open SpecializingHK.PaperII.Section6

/-! ## Remark 6.1, main sentence -/

/-- **Remark 6.1, main sentence** ("for families one may equivalently apply the results as stated to
the family over the set `{(y, b) | P(y) = 0, b ∈ B_y}`"): paper I's correspondence between sets and
families over `C` at the roots of `P` and over `B_C`, through which every statement of this
section is proved. -/
alias remark_6_1_BC_route := SpecializingHK.PaperI.setup_6_BC_correspondence

/-- **Remark 6.1, main sentence** ("the number `N` serves all `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N`,
so it does not depend on the choice of the root `ϑ_L`"): eventual truth for the filter `𝔉_E` is
truth for all members of `𝔏_E` above one cutoff, the quantifier order of every statement below. -/
alias remark_6_1_uniform_in_root := SpecializingHK.PaperI.Section6.eventually_largePE_iff

/-- **Remark 6.1, main sentence, Theorem 3.6 (1)** over `𝕊_{E,ϖ}`, in family form. -/
theorem remark_6_1_theorem_3_6_1 (P : Polynomial ℤ) : Thm36_1E P := thm36_1E P

/-- **Remark 6.1, main sentence, Theorem 3.6 (2)** over `𝕊_{E,ϖ}`, in family form. -/
theorem remark_6_1_theorem_3_6_2 (P : Polynomial ℤ) : Thm36_2E P := thm36_2E P

/-- **Remark 6.1, main sentence, Theorem 3.6 (3)** over `𝕊_{E,ϖ}`, in family form, for arbitrary
presentations of the fibre Jacobians (Lemma I.2.2): (a) finiteness of `σ` and `J_L`, (b) the change
of variables formula. -/
theorem remark_6_1_theorem_3_6_3 (P : Polynomial ℤ) : Thm36_3E P := thm36_3E P

/-- **Remark 6.1, main sentence, Theorem 3.6 (3), last sentence** over `𝕊_{E,ϖ}`: another choice of
the presentations changes `J_L` only for finitely many values of `p_L`. -/
theorem remark_6_1_theorem_3_6_3_independent (P : Polynomial ℤ) : Thm36_3IndepE P :=
  thm36_3IndepE P

/-- **Remark 6.1, main sentence, Theorem 3.6 (3)** over `𝕊_{E,ϖ}` with the canonical presentations
`vv ∘ g_i`. -/
theorem remark_6_1_theorem_3_6_3_graph (P : Polynomial ℤ) : Thm36_3GraphE P := thm36_3GraphE P

/-- **Remark 6.1, main sentence, the sentence before Proposition 4.1** over `𝕊_{E,ϖ}`. -/
theorem remark_6_1_before_proposition_4_1 (P : Polynomial ℤ) : GammaWellDefinedE P :=
  gammaWellDefinedE P

/-- **Remark 6.1, main sentence, Proposition 4.1 (1)–(3)** over `𝕊_{E,ϖ}`. -/
theorem remark_6_1_proposition_4_1 (P : Polynomial ℤ) :
    Prop41_1E P ∧ Prop41_2E P ∧ Prop41_3E P :=
  ⟨prop41_1E P, prop41_2E P, prop41_3E P⟩

/-- **Remark 6.1, main sentence, the text after Proposition 4.1** over `𝕊_{E,ϖ}`. -/
theorem remark_6_1_proposition_4_1_not_invariant (P : Polynomial ℤ) : Prop41NotInvariantE P :=
  prop41NotInvariantE P

/-- **Remark 6.1, main sentence, Remark 4.7 (3)** over `𝕊_{E,ϖ}`. -/
theorem remark_6_1_remark_4_7_3 (D : PrimitivePolynomial) : Rem47PolesE D := rem47PolesE D

/-- **Remark 6.1, main sentence, the sentence before Theorem 5.4** over `𝕊_{E,ϖ}`. -/
theorem remark_6_1_theorem_5_4_well_defined (P : Polynomial ℤ) : ExpWellDefinedE P :=
  expWellDefinedE P

/-! ## Remark 6.1 (1)–(6) -/

/-- **Remark 6.1 (1)**: in Theorem 3.6 (1) over `𝕊_{E,ϖ}` the polynomials `P_i` lie in
`ℤ[ϑ, ϖ][x]` (with further parameters `b`, in `ℤ[ϑ, ϖ][b][x]`): they are polynomials over `ℤ` in
`ϖ`, the root variable, `b` and `x`, evaluated at `ϑ_L`. -/
theorem remark_6_1_1 (P : Polynomial ℤ) : Thm36_1E P := thm36_1E P

/-- **Remark 6.1 (2) and (3)**, the encoding of polynomials with coefficients in `E`
(`G(ϑ, x)/d`): every polynomial over `E` has such a presentation, its value at `ϑ_L` does not depend on the
presentation for `p_L` large, and in characteristic zero it is the value under the embedding
`E → L` given by `ϑ_L`. -/
theorem remark_6_1_polynomials (D : PrimitivePolynomial) : EPolyFacts D := ePolyFacts D

/-- **Remark 6.1 (2)**, Theorem 4.2 over `𝕊_{E,ϖ}`. -/
theorem remark_6_1_2_theorem_4_2 (P : Polynomial ℤ) : Thm42E P := thm42E P

/-- **Remark 6.1 (2)**, Corollary 4.3 for polynomials with coefficients in `E`. -/
theorem remark_6_1_2_corollary_4_3 (D : PrimitivePolynomial) : Cor43E D := cor43E D

/-- **Remark 6.1 (2)**: Theorem 4.2 and Corollary 4.3 over `𝕊_{E,ϖ}`. -/
theorem remark_6_1_2 (D : PrimitivePolynomial) : Thm42E D.P ∧ Cor43E D :=
  ⟨thm42E D.P, cor43E D⟩

/-- **Remark 6.1 (3)**: Corollary 4.6 for nonzero polynomials with coefficients in `E`. -/
theorem remark_6_1_3 (D : PrimitivePolynomial) : Cor46E D := cor46E D

/-- **Remark 6.1 (4)**: Theorem 5.4 over `𝕊_{E,ϖ}`. -/
theorem remark_6_1_4 (P : Polynomial ℤ) : Thm54E P := thm54E P

/-- **Remark 6.1 (5)**: in Remark 4.4 (1) the root chosen in `L` is the image of the root chosen
in `F`. -/
theorem remark_6_1_5 (P : Polynomial ℤ) : Rem61_5 P := rem61_5 P

/-- **Remark 6.1 (6)**, Theorem 5.6 part: Theorem 5.6 is stated over an arbitrary base, so it holds
over `𝕊_{E,ϖ} = dcl(ϖ, ϑ)` as it is. Here `𝕊_{E,ϖ}` is taken in the ambient model of a henselian
realization `R` of `HEN₀` whose base contains a root `ϑ` of `P` (a model of `HEN_{0,E}`); it is a base
with no further hypothesis (paper I's `generatedPaperBase`). -/
theorem remark_6_1_6_theorem_5_6 (P : Polynomial ℤ) (R : HenRealization) (y : R.base)
    (hy : IsRootAt R.basePt P y) :
    Thm56At R.hc R.hv
      (generatedPaperBase R y (Sum.elim Fin.elim0 Fin.elim0 : Params 0 0 → R.base)
        (isVF_of_isRootAt hy) ⟨fun i => i.elim0, fun j => j.elim0⟩) :=
  SpecializingHK.PaperII.theorem_5_6 R.hc R.hv _

/-- **Remark 6.1 (6)**, Theorem 5.7 part: Theorem 5.7 concerns all polynomials over the fields
`L`, so it holds for the members of `𝔏_E` as it is. -/
theorem remark_6_1_6_theorem_5_7 (P : Polynomial ℤ) : Thm57E P := thm57E P

/-! ## Remark 6.1, all statements -/

/-- **Remark 6.1**: the results of Sections 3–5 whose statements involve the base `𝕊_ϖ` or the
class `𝔏` hold over `𝕊_{E,ϖ}` and for the members of `𝔏_E`, with one `N` for all members with
`p_L > N` (Theorem 3.6, the sentence before Proposition 4.1, Proposition 4.1 and the text after it,
Theorem 4.2, Corollaries 4.3 and 4.6, Remark 4.4 (1), Remark 4.7 (3), Theorem 5.4 and the sentence
before it, Theorem 5.7); Theorem 5.6 is `remark_6_1_6_theorem_5_6`. -/
theorem remark_6_1 (D : PrimitivePolynomial) :
    (Thm36_1E D.P ∧ Thm36_2E D.P ∧ Thm36_3E D.P ∧ Thm36_3IndepE D.P) ∧
    (GammaWellDefinedE D.P ∧ Prop41_1E D.P ∧ Prop41_2E D.P ∧ Prop41_3E D.P ∧
      Prop41NotInvariantE D.P) ∧
    (Thm42E D.P ∧ Cor43E D ∧ Rem61_5 D.P ∧ Cor46E D ∧ Rem47PolesE D) ∧
    (ExpWellDefinedE D.P ∧ Thm54E D.P ∧ Thm57E D.P) :=
  ⟨⟨thm36_1E _, thm36_2E _, thm36_3E _, thm36_3IndepE _⟩,
    ⟨gammaWellDefinedE _, prop41_1E _, prop41_2E _, prop41_3E _, prop41NotInvariantE _⟩,
    ⟨thm42E _, cor43E D, rem61_5 _, cor46E D, rem47PolesE D⟩,
    ⟨expWellDefinedE _, thm54E _, thm57E _⟩⟩

end SpecializingHK.PaperII
