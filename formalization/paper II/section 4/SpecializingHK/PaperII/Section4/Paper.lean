import SpecializingHK.PaperII.Section4.Prop41
import SpecializingHK.PaperII.Section4.Prop41Example
import SpecializingHK.PaperII.Section4.Claim42
import SpecializingHK.PaperII.Section4.Thm42OfClaim
import SpecializingHK.PaperII.Section4.Cor43
import SpecializingHK.PaperII.Section4.Rem44
import SpecializingHK.PaperII.Section4.Fact45
import SpecializingHK.PaperII.Section4.Cor46
import SpecializingHK.PaperII.Section4.ValuesInZPi
import SpecializingHK.PaperII.Section4.Rem47

/-!
# Paper II, Section 4: the statements in the paper's numbering

`paper/uniform-integration.tex`, §4 "Uniform integration and rationality". The propositions are
defined in `SpecializingHK.PaperII.Section4.Statements` (with the encodings in its docstring) and
proved in the other modules of this package. Statement numbers are those of the paper.
-/

set_option autoImplicit false

namespace SpecializingHK.PaperII

open SpecializingHK.PaperII.Section4 SpecializingHK.PaperI.Section2

/-! ## §4.1 Products and the tensor presentation -/

/-- **The sentence before Proposition 4.1.** For `p_L` large, `σ(γ)` does not depend on the point
`u ∈ I^♯(L)` with `vrv(u) = γ` (`Section4.GammaCode.sigmaL`, `Section4.GammaCode.evGammaL` define
`σ(γ)` and `ev^Γ_L(I, σ)`; `Section4.tensor` is `𝐗 ⊗ (I, σ)`). -/
theorem definitions_before_proposition_4_1 : GammaWellDefined := gammaWellDefined

/-- **Proposition 4.1 (1).** -/
theorem proposition_4_1_1 : Prop41_1 := prop41_1

/-- **Proposition 4.1 (2).** -/
theorem proposition_4_1_2 : Prop41_2 := prop41_2

/-- **Proposition 4.1 (3).** -/
theorem proposition_4_1_3 : Prop41_3 := prop41_3

/-- **Proposition 4.1.** -/
theorem proposition_4_1 : Prop41_1 ∧ Prop41_2 ∧ Prop41_3 := ⟨prop41_1, prop41_2, prop41_3⟩

/-- **The text after Proposition 4.1**: `ev^Γ_L` alone is not invariant under the translations by
`δ` (an example with `δ = vv(ϖ)/2`). -/
theorem proposition_4_1_not_invariant : Prop41NotInvariant := prop41NotInvariant

/-! ## §4.2 The uniform formula -/

/-- **Before Theorem 4.2** (the remark after Fact I.2.14, provided by paper I): a subset of `Γ^n`
definable without parameters in `(Γ, +, <)` is given by a homogeneous normal form
(`SpecializingHK.PaperI.Section2.GammaNormalForm`), which also defines subsets of `ℚ^n` and `ℝ^n`. -/
alias gamma_normalForm := SpecializingHK.PaperI.fact_2_14_normalForm

/-- **The Claim in the proof of Theorem 4.2**. -/
theorem theorem_4_2_claim : Claim42 := claim42

/-- **Theorem 4.2** (`unif:int`). -/
theorem theorem_4_2 : Thm42 := thm42_of_claim42 claim42

/-- **Corollary 4.3** (`igusa`). -/
theorem corollary_4_3 : Cor43 := cor43_of_thm42 theorem_4_2

/-- **Remark 4.4 (1)**: the inclusion of `F` in a finite extension `L` with `ϖ_L = ϖ_F` is an
embedding of `L_RV(ϖ)`-structures, and the consequences for the data of Theorem 4.2. -/
theorem remark_4_4_1 : Rem44Embedding ∧ Rem44Data := ⟨rem44Embedding, rem44Data⟩

/-- **Remark 4.4 (2)**: the example with value `q_L^{-1/2}`. The last sentence of (2) (if `ω = 0`
the exponents in the terms with `V_{i,b}(L) ≠ ∅` are integers) is the clause `ExpWitness` of
Theorem 4.2 with `ω = 0`, and the integrality clause of Corollary 4.3. -/
theorem remark_4_4_2 : Rem44Example := rem44Example

/-! ## §4.3 Rationality -/

/-- **Fact 4.5** (`semilin`), including disjointness. -/
theorem fact_4_5 : Fact45 := fact45

/-- **Corollary 4.6, family form** (for Remark 6.1 (3)). -/
theorem corollary_4_6_family : Cor46Family := cor46Family_of corollary_4_3 fact_4_5

/-- `Γ(𝕊_ϖ) = ℤ vv(ϖ)` for elements defined by quantifier-free formulas (used in the proof of
Corollary 4.6). -/
theorem valuesInZPi_pointedBase : ValuesInZPi (⊤ : LRVpt.Formula (Fin 0 ⊕ Fin 0)) :=
  valuesInZPi_point

/-- **Corollary 4.6** (`denef`). -/
theorem corollary_4_6 : Cor46 := cor46_of corollary_4_6_family valuesInZPi_point

/-- **Remark 4.7 (2).** -/
theorem remark_4_7_2 : Rem47Normalization := rem47Normalization

/-- **Remark 4.7 (3).** -/
theorem remark_4_7_3 : Rem47Poles := rem47Poles_of corollary_4_6

end SpecializingHK.PaperII
