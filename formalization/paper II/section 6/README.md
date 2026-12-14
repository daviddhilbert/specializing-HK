# Paper II, Section 6 · Number-field bases

Lean 4 formalization of Section 6 of paper II, [`paper/uniform-integration.tex`](../../../paper/uniform-integration.tex):
Remark 6.1, the results of Sections 3–5 over the base `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` and for the class `𝔏_E` of paper I,
Section 6.

**Status (2026-12-14).** `lake build` passes with no `sorry`; the axiom audit passes (431 declarations in 10 modules use only `propext`, `Classical.choice`, `Quot.sound`) and so does the light
check. Every result of Remark 6.1 has a declaration in `SpecializingHK.PaperII.Section6.Paper`, formalized in full,
with no cited hypothesis, Theorem 3.6 (3) included with arbitrary presentations and the independence of the
presentation; the statements were reviewed against the paper (see the notes).

## Building

```
lake build
```

in this folder (Lean 4.35.0). The package requires [`../section 5`](<../section 5>) by path (and through it Sections 4
and 3 of paper II, Sections 6, 5, 4, 3 and 2 of paper I, and Fourier-ACVF v1.1.1, commit `c3afe73`) and inherits their
pins. `lake-manifest.json` is Section 5's manifest with every entry marked inherited and a path entry for Section 5.
`.lake/packages` must be an APFS clone of Section 5's:
`bash ci/seed-lake-packages.sh "formalization/paper II/section 6" unused` from the repository root. Do not run
`lake update` or `lake exe cache get`. Compile single files with `lake lean <file>`, not `lake env lean <file>` (all
sections share the module root `SpecializingHK`). The axiom audit is
`python3 ci/axiom_audit.py "formalization/paper II/section 6"` and the light check
`python3 ci/lean_light_check.py "formalization/paper II/section 6"`, both from the repository root.

| Module (`SpecializingHK.PaperII.Section6.…`) | Content |
| --- | --- |
| `Statements` | the encodings and every statement of the section as a proposition (`Thm36_1E`, `Thm36DataE`, `Thm36_2E`, `Thm36_3GraphE`, `JacPresValidE`, `Thm36_3E`, `Thm36_3IndepE`, `EPoly`, `EPolyFacts`, `UnifHypE`, `Thm42E`, `Cor43E`, `Rem61_5`, `Cor46E`, `Rem47PolesE`, `GammaCodeP`, `tensorP`, `GammaWellDefinedE`, `Prop41_1E`, `Prop41_2E`, `Prop41_3E`, `Prop41NotInvariantE`, `ExpIsFamilyE`, `Thm54E`, `ExpWellDefinedE`, `Thm56At`, `Thm57E`) |
| `Thm36E` | Theorem 3.6 (1)–(3) over `𝕊_{E,ϖ}` (`thm36_1E`, `thm36_2E`, `thm36_3E`, `thm36_3IndepE`, `thm36_3GraphE`) |
| `EPoly` | polynomials with coefficients in `E` (`ePolyFacts`); nonzero integers of absolute value `< p_L` are units of `𝒪_L` (`intCast_unit_of_natAbs_lt`) |
| `Thm42E` | Theorem 4.2, Corollary 4.3 and Remark 4.4 (1) over `𝕊_{E,ϖ}` (`thm42E`, `cor43E`, `rem61_5`) |
| `ValuesE` | the hypotheses of the family form of Corollary 4.6 at the set of roots of `P` (`valuesInZPi_root`, `integralParams_root`) |
| `Cor46E` | Corollary 4.6 and Remark 4.7 (3) over `𝕊_{E,ϖ}` (`cor46E`, `rem47PolesE`) |
| `Prop41E` | the sentence before Proposition 4.1, Proposition 4.1 (1)–(3) and the text after it over `𝕊_{E,ϖ}` (`gammaWellDefinedE`, `prop41_1E`, `prop41_2E`, `prop41_3E`, `prop41NotInvariantE`), through family versions over any quantifier-free parameter set |
| `Thm54E` | Theorem 5.4 and the sentence before it over `𝕊_{E,ϖ}` (`thm54E`, `expWellDefinedE`); Theorem 5.7 for the members of `𝔏_E` (`thm57E`) |
| `Paper` | the statements in the paper's numbering, `SpecializingHK.PaperII.remark_6_1…` |

## Encodings

The encodings of paper I and of Sections 3–5 are used unchanged (their READMEs). In addition, as in paper I,
Section 6:

- **The root as a parameter.** `E = ℚ(ϑ)` and `P` are given by paper I's `PrimitivePolynomial` (`P` primitive, with
  positive leading coefficient, irreducible over `ℚ`); statements that do not need these properties take any
  `P ∈ ℤ[X]`. An `L_RV(ϖ, ϑ)`-formula is an `L_RV(ϖ)`-formula with one more free variable of sort `VF`, the first `VF`
  parameter, read at a root of `P`. A set definable over `𝕊_{E,ϖ}` with parameters in `VF^p × RV_∞^q` is a
  quantifier-free formula `C` in `p + 1` `VF` and `q` `RV_∞` parameters. The set
  `B_C = {(y, b, c) | P(y) = 0 ∧ C(y, b, c)}` is paper I's `familyBaseE P C`.
- **Members of `𝔏_E`** are paper I's `RootedLocalField P`: a pointed local field `(L, ϖ_L)` with a root `ϑ_L` of `P`.
- **Conditions in `𝕌` over `𝕊_{E,ϖ}`** (the definability conditions of Theorems 3.6, 4.2, 5.4 and Proposition 4.1) are
  stated in every model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` (`ACVFpt`) at every root `y` of `P`. For `P` irreducible this is the
  same as the condition at one root of one saturated model, by paper I's Lemma 6.1 (1), (2) and its
  `setup_6_BC_families`. Families over `C` at a root are paper I's `IsVFFamilyAtRoot` and `IsRVFamilyAtRoot`.
- **Conditions over every `𝕄 ⊨ HEN_{0,E}`** (Theorem 5.4) are stated over the henselian realizations of `HEN₀` with a
  root of `P` in the base (paper I's `OnRootFibres`), as in paper I's Theorem 6.3; every model of `HEN_{0,E}` is of
  this form by paper I's Lemma 6.1 (1).
- **Uniformity in the root.** "There is `N` such that for all `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N`" is paper I's
  `EventuallyOnRoots`, or written out as `∃ N, ∀ T : RootedLocalField P, N < T.toPointedLocalField.p → …`. One `N`
  serves every choice of `ϖ_L` and of the root `ϑ_L` (in characteristic zero, of the embedding `E → L`).
- **Polynomials with coefficients in `E`** (`EPoly`). A polynomial over `E` in the variables `x` is presented as
  `G(ϑ, x)/d` with `G` a polynomial over `ℤ` in one more variable and `d ≠ 0` an integer. Its value in `(L, ϖ_L, ϑ_L)`
  is `G(ϑ_L, x)/d` (`EPoly.evalAt`). `EPolyFacts` proves that this is faithful:
  - every polynomial over `E` has such a presentation;
  - two presentations of one polynomial have the same values in every member of `𝔏_E` with `p_L` large (Gauss's lemma,
    `P` being primitive);
  - in characteristic zero the value is that of the polynomial under the embedding `E → L` sending `ϑ` to `ϑ_L`.

  This gives a meaning to `F_j(ϑ_L, x)` also when `L` has positive characteristic, where `E` does not embed in `L`.
- **Objects of `μΓ[m]` over `𝕊_{E,ϖ}`** (Proposition 4.1) are `GammaCodeP 1 m`: Section 4's `GammaCode m` with the root
  as a `VF` parameter. `tensorP`, `IsGammaIsoP`, `IsGammaPointP` and `IsTranslateP` are Section 4's `tensor`,
  `IsGammaIso`, `IsGammaPoint` and `IsTranslate` with that parameter.

## Coverage

Scope is results only: every numbered item and every result stated in running text has a declaration; claims inside
proofs do not.

Status: **proved** (proved here), **remark** (no declaration; see the next table).

| Item | Lean name (`SpecializingHK.PaperII.…`) | Status | Notes |
| --- | --- | --- | --- |
| Main sentence: the route through `B_C` | `remark_6_1_BC_route` (paper I's `setup_6_BC_correspondence`) | proved | the statements below about families definable over `𝕊_{E,ϖ}` (Theorem 3.6, the sentence before Proposition 4.1, Proposition 4.1 and the text after it, Theorem 4.2, Corollaries 4.3 and 4.6, Remark 4.7 (3), Theorem 5.4 and the sentence before it) are proved by applying the family forms of Sections 3–5 to `B_C`, as the remark suggests; Theorem 5.6 is the arbitrary-base theorem at the base `dcl(ϖ, ϑ)`, and Theorem 5.7 is the theorem for all local fields |
| Main sentence: `N` does not depend on the root | `remark_6_1_uniform_in_root` (paper I's `eventually_largePE_iff`) | proved | the quantifier order of every statement below |
| Main sentence: Theorem 3.6 (1)–(3) | `remark_6_1_theorem_3_6_1`, `_2`, `_3`, `remark_6_1_theorem_3_6_3_independent`, `remark_6_1_theorem_3_6_3_graph` (`Section6.Thm36_1E`, `Thm36_2E`, `Thm36_3E`, `Thm36_3IndepE`, `Thm36_3GraphE`) | proved | in family form over `C ⊆ VF^p × RV_∞^q` definable over `𝕊_{E,ϖ}`; the paper's statement is the case `p = q = 0`. In (3), as in Section 3: arbitrary presentations of the fibre Jacobians in the sense of Lemma I.2.2 (`JacPresValidE`), finiteness (a) and the change of variables formula (b), and the last sentence (two valid presentations give the same `J_L` for `p_L` large); `Thm36_3GraphE` is the form with the canonical presentations |
| Main sentence: the sentence before Proposition 4.1 | `remark_6_1_before_proposition_4_1` (`Section6.GammaWellDefinedE`) | proved | |
| Main sentence: Proposition 4.1 (1)–(3) | `remark_6_1_proposition_4_1` (`Section6.Prop41_1E`, `Prop41_2E`, `Prop41_3E`) | proved | `𝐗` in `μRV[r]`, more general than the paper's `μRES[r]`, as in Section 4 |
| Main sentence: the text after Proposition 4.1 | `remark_6_1_proposition_4_1_not_invariant` (`Section6.Prop41NotInvariantE`) | proved | Section 4's example, with codes that do not use the root |
| Main sentence: Remark 4.7 (3) | `remark_6_1_remark_4_7_3` (`Section6.Rem47PolesE`) | proved | for `F ∈ E[x]` nonzero, `l = 1` |
| Main sentence: the sentence before Theorem 5.4 | `remark_6_1_theorem_5_4_well_defined` (`Section6.ExpWellDefinedE`) | proved | |
| Main sentence, all local-field statements together | `remark_6_1` | proved | the conjunction of the statements above and below, for a `PrimitivePolynomial` |
| (1) `P_i ∈ ℤ[ϑ, ϖ][x]` in Theorem 3.6 (1) | `remark_6_1_1` (`Section6.Thm36_1E`) | proved | the `P_i` are polynomials over `ℤ` in `ϖ`, the root variable, the parameters `b` and `x`, evaluated at `ϑ_L` |
| (2), (3): polynomials with coefficients in `E` | `remark_6_1_polynomials` (`Section6.EPolyFacts`) | proved | the encoding `G(ϑ, x)/d` and its faithfulness |
| (2) Theorem 4.2 | `remark_6_1_2_theorem_4_2` (`Section6.Thm42E`) | proved | `β_i`, `V_i`, `c_i` are formulas in the root and `b`, valid over `B_C` |
| (2) Corollary 4.3 | `remark_6_1_2_corollary_4_3` (`Section6.Cor43E`); both: `remark_6_1_2` | proved | `F_j ∈ E[y, x]`; with Corollary 4.3's integrality clause |
| (3) Corollary 4.6 | `remark_6_1_3` (`Section6.Cor46E`) | proved | `V_i` formulas in the root, `R_i` independent of `L` and of the root; with the rationality clause |
| (4) Theorem 5.4 | `remark_6_1_4` (`Section6.Thm54E`) | proved | hypothesis over the henselian realizations with a root of `P` in the base |
| (5) the root in Remark 4.4 (1) | `remark_6_1_5` (`Section6.Rem61_5`) | proved | the image of `ϑ_F` is a root of `P` in `L`; with `ϑ_L = ι(ϑ_F)` the inclusion is an embedding of `L_RV(ϖ, ϑ)`-structures and Remark 4.4 (1) holds for data over `𝕊_{E,ϖ}` |
| (6) Theorem 5.6 | `remark_6_1_6_theorem_5_6` (`Section6.Thm56At`) | proved | Section 5's Theorem 5.6 at the base `dcl(ϖ, ϑ)` of a model of `HEN_{0,E}` (paper I's `generatedPaperBase`) |
| (6) Theorem 5.7 | `remark_6_1_6_theorem_5_7` (`Section6.Thm57E`) | proved | Section 5's Theorem 5.7 for the underlying fields of the members of `𝔏_E` |

The results of Sections 3–5 not restated here hold verbatim over `𝕊_{E,ϖ}` or for the members of `𝔏_E`: some are
stated over an arbitrary base, some are families over any quantifier-free parameter set (applied to `B_C`), and some
concern only the underlying local fields:

| Item (Sections 3–5) | Kind | Why no restatement is needed |
| --- | --- | --- |
| Fact 3.1, Proposition 3.2, Lemma 3.3, Proposition 3.5 | arbitrary base | stated for an arbitrary base `𝕊` (and an arbitrary expansion by symbols on `RV`); `𝕊_{E,ϖ}` is a case |
| the claim before Theorem 3.6 | arbitrary base | stated over an arbitrary base (`GammaGroundContext`) |
| Definition 5.1, the text after it, Remark 5.2, Example 5.3 (with the restriction of `F` and the translation), the data `𝐃_{a,γ}` (`BernDatum`), Lemmas 5.9, 5.10, 5.11 | arbitrary base | stated over an arbitrary base |
| `Def51ShiftCode`, `Def51ShiftCodeQF` (exponential data given by formulas) | family statement | stated for families over any quantifier-free `B` and the pointed local fields; they apply to `B_C` with the domain guarded by `P(y) = 0` (paper I's `guardRootVF`) |
| `BernCode` and (5.2) | family statement | `G` ranges over the polynomials `G_b` with coefficients given by parameters `b`, so over all polynomials with coefficients in `VF(𝕊_{E,ϖ})` |
| Remark 4.4 (2) | local fields | an example over `𝕊_ϖ ⊆ 𝕊_{E,ϖ}`; its values are computed in the underlying pointed local field. Its last sentence is the clause `ExpWitness` of `Thm42E` (for any form with `ω = 0`) and the integrality clause of `Cor43E` (for the integrals of Corollary 4.3) |
| Remark 4.4 (3) | local fields; fixed base | the integral of `abs(x)_L` over `𝔪_L`, its codes and their specialization hold for every pointed local field, so for the underlying fields of the members of `𝔏_E`; the non-image statement is about [HK, Proposition 10.10(2)] over the Laurent base of paper I's Remark 2.12 and does not involve `𝕊_ϖ` |
| Remark 4.7 (2), the example `F_1 = 1` of Remark 4.7 (3) | local fields | about the pointed local fields (the data for `F_1 = 1` do not depend on `ϖ`, and serve all `L`) |
| §5.2 on local fields (the distributions, the zero set of `G`), Lemma 5.5, Remark 5.8 (2) | local fields | about local fields only |
| Remark 3.4 | example | an example over `ℚ((t))`, no base |
| Fact 4.5 and the paragraph after it | no base | about integer linear systems and semilinear sets |
| the composite after Proposition 4.1 | numbers | its number-level identities over `𝕊_{E,ϖ}` are Proposition 4.1 (1) and (3) over `𝕊_{E,ϖ}` (`remark_6_1_proposition_4_1`); the homomorphism `ev` of Corollary I.4.17 is not restated for `𝕊_{E,ϖ}` |
| the Claim in the proof of Theorem 4.2 | — | a claim inside a proof |

## Cited hypotheses

None. No `axiom` is used, and no paper-facing statement has a literature hypothesis. In particular:

- the hypotheses `ValuesInZPi` and `IntegralParams` of Section 4's family form of Corollary 4.6 at the set of roots of
  `P` are proved here (`ValuesE`) without paper I's henselization input, by the algebraic route of Section 4's
  `valuesInZPi_point` with the root as a parameter and paper I's root conjugacy;
- Theorem 5.6 over `𝕊_{E,ϖ}` uses paper I's `generatedPaperBase`, which needs no henselization input.

## Deviations and notes

- **Family forms.** Every statement is the corresponding statement of Sections 3–5 with the root of `P` as an extra
  first `VF` parameter, read at the roots of `P`; Theorem 3.6 and Theorems 4.2 and 5.4 keep the further parameters
  `(b, c) ∈ C`. Proposition 4.1 is proved through family versions over any quantifier-free parameter set (internal to
  `Prop41E`).
- **Guarded domains.** Section 4's and Section 5's families over `B` must have their domains over `B`, which a family
  given at the roots of `P` need not have away from the roots. The proofs apply Sections 4 and 5 to the codes with
  domain conjoined with `P(y) = 0` (paper I's `guardRootVF`), whose local values at `ϑ_L` are those of the original
  codes; the statements are about the original codes.
- **Corollary 4.6.** The family form needs two hypotheses on the parameter set (Section 4's README). At the set of
  roots of `P` both are proved: the valuation of an element of `VF^×` defined over `𝕊_{E,ϖ}` by a quantifier-free
  formula is `n · vv(ϖ)` with `n` independent of the model and of the root, and the roots of `P` are integral
  (residue characteristic `0`). The `β_i` of the family form are absorbed into the `V_i`. The integer denominators
  `d_j` of the `F_j` are units of `𝒪_L` for `p_L > |d_j|`. The hypothesis that the `F_j` are nonzero is kept, as in
  the paper, though the proof does not use it.
- **Remark 6.1 (5).** As in the paper, `ϑ_L = ι(ϑ_F)` is a choice, made a hypothesis on the extension, so that the
  inclusion `F ⊆ L` is an embedding of `L_RV(ϖ, ϑ)`-structures; the Lean statement also proves that `ι(ϑ_F)` is always
  a root of `P` in `L`.
- **Theorem 5.7** is stated for the underlying fields of the members of `𝔏_E` with any Borel σ-algebra, and for all
  polynomials over `L`, in particular those with coefficients in `ℤ[ϑ_L]`.
- **Faithfulness.** The paper-facing statements were compared with the paper item by item, in both directions.
