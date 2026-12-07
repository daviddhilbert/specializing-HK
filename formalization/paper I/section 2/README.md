# Paper I, Section 2 · Preliminaries

Lean 4 formalization of Section 2 of paper I, [`paper/specializing-hk.tex`](../../../paper/specializing-hk.tex),
together with the local-field encodings of §4.1 that Section 4 uses (the integration test of the
[blueprint](../../../blueprint/README.md), "Order of work", step 1).

**Status (2026-12-07).** `lake build` passes with no `sorry`; the axiom audit passes (775
declarations in 23 modules use only `propext`, `Classical.choice`, `Quot.sound`). Every numbered item
2.1–2.15 and every §2 input of the blueprint has a declaration. Each item is formalized in full except
for the omissions listed under "Deviations and open points" (all disclosed there).

## Building

```
lake build
```

in this folder (Lean 4.35.0). The package requires Mathlib, ACVF-QE, hilbert-mathlib,
special-transformations, integration-in-ACVF and diamond-integral at the pins of Fourier-ACVF
v1.1.1 (commit c3afe73; the same pins as v1.0.0) (see [`../README.md`](../README.md)). `.lake/packages` is filled from an existing build of
these revisions (APFS clones); do not run `lake update` or `lake exe cache get`. The axiom audit is
`python3 ci/axiom_audit.py "formalization/paper I/section 2"` from the repository root; it allows
only `propext`, `Classical.choice` and `Quot.sound`.

| Module (`SpecializingHK.PaperI.Section2.…`) | Content |
| --- | --- |
| `Logic.PointedRV` | `L_RV(ϖ)`, the `L_RV`-structure of a valued field, mixed variables, the formulas of the integration test |
| `Local.Pair`, `Local.Ord`, `Local.Haar`, `Local.RVCount`, `Local.IntegrationTest` | pointed local fields, normalized order, normalized Haar measure, equation (4.1), the integration test |
| `Setting` | the ambient model, bases, `Γ(S)` and `ℚ ⊗ Γ(S)`, the notions of Notation 2.1 |
| `Inputs`, `Zariski`, `GammaStructure`, `DivisibleHull`, `Presentations`, `Decompositions`, `BaseExtension`, `Isp` | Lemmas 2.2, 2.3, 2.15, Fact 2.14, `𝕊⟨a⟩`, Notation 2.5, the §2 inputs |
| `Resolutions`, `Bridge`, `ResolutionIntegral` | Definition 2.7, Notation 2.9, Fact 2.10, and the bridge between diamond-integral's ground-definable sets and special-transformations' Section 5 sets |
| `Tensor`, `Remark87`, `LaurentBase` | Remark 2.12, including the base `𝕊 = ℂ((t))` |
| `Paper` | the statements in the paper's numbering, `SpecializingHK.PaperI.<kind>_2_<n>` |

## Encodings

These are fixed here and used by Sections 3–5 and by papers II and III.

### The language and the structure of a valued field

- `L_RV` is the language of special-transformations and ACVF-QE
  (`SpecialTransformations.Milestone0.LRV`): one tagged carrier with sort predicates `VF` and `RV`,
  RV inversion named (ACVF-QE `LANGUAGE-ERRATA.md`), `∞ = 0 = rv 0` a single RV constant. The RV
  preorder `≤` is the paper's order (`s ≤ t` iff `val s ≤ val t`); Mathlib's valuations are
  multiplicative and order-reversing (`v t ≤ v s`).
- The `L_RV`-structure of a valued field `(K, v)` is ACVF-QE's concrete structure
  `ConcreteValued.nativeStructure v` on `VFRV v = K ⊕ RVCalc.RV v`, with
  `RVCalc.RV v = K^×/(1 + 𝔪) ∪ {∞}` (`none = ∞`) and `RVCalc.rv v : K → RVCalc.RV v`. An algebraically
  closed, nontrivially valued field gives a model of `ACVF` (`vfrv_model_ACVF`).
- `L_RV(ϖ)` is `LRVpt = LRV[[Unit]]`, `L_RV` with one new constant; `Pointed M ϖ` is `M` with `ϖ`
  named. The point axiom `pointAxiom` says that `ϖ` is a nonzero element of the maximal ideal.
- A formula in `n` variables of sort VF and `m` of sort RV is an `LRVpt.Formula (Fin n ⊕ Fin m)`
  (or `LRV.Formula (Fin n ⊕ Fin m)`), evaluated at `mixedAssign v x t = Sum.elim (inl ∘ x) (inr ∘ t)`;
  `definedSet v ϖ φ ⊆ K^n × RV(K)^m` is the set it defines in `(K, v, ϖ)`.

### Local fields

- A nonarchimedean local field is `L : Type` with `[Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]` (Mathlib). Its valuation is `vL L = ValuativeRel.valuation L`
  (multiplicative); `maxIdeal L`, `integers L` are `𝔪_L`, `𝒪_L` as sets; `q L = |𝓀[L]|`,
  `p L = char 𝓀[L]`.
- As an `L_RV`-structure `L` is `VFRV (vL L)`: `VF(L) = L`, `RV(L) = L^×/(1+𝔪_L) ∪ {∞}`
  (`RVL L`, `rvL L`). A point is `IsPoint L ϖ ⟺ ϖ ≠ 0 ∧ vL L ϖ < 1`; `(L, ϖ)` is
  `PointedLocalStruct L ϖ`. `PointedLocalField` bundles a member of the class `𝔏`.
- The normalized order: `ordZ L : L → ℤ` (junk value `0` at `0`; a uniformizer has order 1),
  `ord L : L → WithTop ℤ` (`ord 0 = ⊤`), `vrvZ L : RV(L)^× → ℤ`, `vrv L : RV(L) ∪ {∞} → WithTop ℤ`.
  `Γ(L)` is identified with `ℤ` through `ordZ`. `vL L x < vL L y ↔ ordZ L y < ordZ L x` for `x, y ≠ 0`.
- `qpow L γ = q_L^{-γ} ∈ [0, ∞]` for `γ ∈ ℤ ∪ {∞}`, with `q_L^{-∞} = 0`; `qpowQ L` for `ℚ ∪ {∞}`.
- The measurable structure is a parameter `[MeasurableSpace L] [BorelSpace L]`. `haar L` is the
  additive Haar measure with `μ_L(𝔪_L) = 1` (`haar_maxIdeal`); `haarPi L k = Measure.pi` on `L^k`,
  the unit mass on `L^0` (`haarPi_zero`). `haar_smul`: `μ_L(aE) = q_L^{-ord a} μ_L(E)`.
- Equation (4.1) is `haarPi_rvFibre` (for `t ∈ RV(L)^k`), `haarPi_rvFibre_withTop` (for
  `t ∈ (RV(L) ∪ {∞})^k`, degenerate fibres have measure `0`) and `haarPi_rvFibre_zero` (`k = 0`).
- The integration test (`Local/IntegrationTest.lean`): the quantifier-free disc formula
  `discFormula` (the open disc `𝔬(a, val ϖ)`) defines `{(x, a) | v(x - a) < v ϖ}` in every valued
  field (`definedSet_discFormula`), in particular in `(L, ϖ_L)` (`local_definedSet_discFormula`) and
  in the concrete model of `ACVF` (`acvf_definedSet_discFormula`); its fibres have measure
  `q_L^{-val ϖ}` (`local_measure_discFormula`); for a point of order two, `q_L^{-2}`
  (`local_measure_discFormula_ord_two`; we read the blueprint's "distinguished point of order two"
  as a point `ϖ_L` with `val ϖ_L = 2`, not a uniformizer); the fibres of `rvFibreFormula k` have
  the masses of equation (4.1), including the empty VF tuple.

### The ambient model and bases

- The ambient `𝕌` is a tagged `L_RV`-structure `M` with `M ⊨ Axioms.ACVF`. `PaperBase M` packages
  `M ⊨ ACVF(0,0)`, an uncountable `κ` with `M` `κ`-saturated and strongly `κ`-homogeneous, and a base
  `S` (an `LRV.Substructure M` of size `< κ`) that is VF-generated in the paper's sense
  (`RV(S) = rv(VF(S))`), definably closed (special-transformations' `definableClosure`), with
  `Γ(S)` nontrivial (`IsBase`).
- Most statements over the ambient, measured or not (for instance Lemmas 2.2, 2.3, 2.15, Fact 2.13,
  Fact 2.14 (2) and several inputs), take `hc : CanonicalStructure.IsCanonical` (normalized off-sort
  values of the tagged encoding), as the providers do. The measured integral statements also take
  `[CharZero (VF M)]` and a Mathlib valuation on `VF M` compatible with the language (`hv`).
- `Γ M = Values.Gamma` is written multiplicatively, with the paper's order (`Values.GammaTop` is
  the order dual of the range of the multiplicative valuation; `∞ = val 0` is its top). So
  `val x > γ` is `γ < vfValue x` (`openCube`, checked by `mem_openCube_self`).
  `valueGroup S = Γ(S)` is the actual value group of `S`; `divisibleHull S = ℚ ⊗ Γ(S)`; they are kept
  apart throughout.
- `PaperBase.toGammaGroundContext` is the diamond-integral/Fubini context with real part `S` and
  Γ-names exactly `Γ(S)`; since every element of `Γ(S)` is the value of a point of `S`,
  definability over this context is `S`-definability. `PaperBase.toBaseContext` is the
  special-transformations / integration-in-ACVF context.
- Mixed sets are `DiamondIntegral.Section2.Mixed M n m = VF^n × RV_∞^m`; the notions of Notation 2.1
  (`trace`, `dclWith`, `gammaSharp`, `gammaSetSharp`, `rvSharp`, `rvPolydisc`, `IsDegenerate`,
  `rvHull`, `IsRVPullback`, `openCube`, `closedCube`, projections and fibres) are in `Setting.lean`.
- The categories with Γ-volume forms are those of Forey–Yin, *Bounded integral*, §3, as
  formalized in diamond-integral and Fubini-theorems (`GammaGroundMeasuredVFData`,
  `GammaGroundMeasuredRVObject`, RES and Γ objects, their positive Grothendieck semirings), over
  `S.toGammaGroundContext.base`. Special bijections are special-transformations' `Section5.Chain`.

## Coverage

Status: **provided** (a pinned package proves it in the required form, re-exported), **adapter**
(proved here from pinned results), **proved** (proved here), **cited hypothesis** (an explicit
hypothesis with a reference), **open** (not done).

| Item | Lean name (`SpecializingHK.PaperI.…`) | Status | Notes |
| --- | --- | --- | --- |
| Notation 2.1 | `notation_2_1`, `notation_2_1_dcl_isBase`; notions in `Section2.Setting` | proved | `𝕊⟨a⟩ = dcl(𝕊, a)` is a base for a VF tuple `a` (`PaperBase.extend`), including VF-generation of `dcl(𝕊, a)`. |
| Lemma 2.2 | `lemma_2_2` (`Section2.Presentation`) | proved | (2) holds for every substructure `N ⊇ S` (the paper: definably closed `N`), a stronger statement. |
| Lemma 2.3 | `lemma_2_3` | adapter | Hypothesis `vfDim A < n ∨ A = ∅` renders the paper's `dim ∅ = −∞`. |
| Definition 2.4 | `definition_2_4`; diamond-integral/Fubini categories over `S.toGammaGroundContext.base` | provided; `Paper.lean` exposes part (2) | Parts (1), (3), (4) are the provider types (`GammaGroundMeasuredVFData`/`Hom`, RES and Γ objects) without a separate paper-facing restatement. |
| Notation 2.5 | `notation_2_5`, `notation_2_5_degree`, `notation_2_5_homogeneous`, `notation_2_5_chain`, `notation_2_5_lifts` | proved | `μI_sp = ringConGen([𝟏],[𝐑])`; its degree-`k` part is the kernel in Theorem 2.6; homogeneity (no identification across degrees) and the degreewise chain description; `𝕃𝟏 = 1+𝔪`, `𝕃𝐑 = 𝔪∖0` up to the extra coordinate, zero forms. |
| Theorem 2.6 | `theorem_2_6`, `theorem_2_6_semiring` | provided | Proved in diamond-integral; no cited hypothesis. |
| Definition 2.7 | `definition_2_7` = `Section2.SpecialBij` | adapter | Chains whose centripetal steps act on regularized sets; no alternation required. |
| Fact 2.8 | `fact_2_8` | provided | Yin, Special transformations, Corollary 5.6. |
| Notation 2.9 | `notation_2_9`, `notation_2_9_graph` (`graphTau`), `Resolution.labels`, `f`, `tauIndex`, `omegaBar`, `contraction`, `fibres_finite` | proved | In special-transformations' Section 5 encoding, linked to diamond's `μVF[k]` objects by `Bridge`. |
| Fact 2.10 | `fact_2_10`, `fact_2_10_exists` | proved | Presentation and resolution exist; Jacobian 1 off a set of VF-dimension `< k` (everywhere if `k = 0`); degenerate preimage of VF-dimension `< k` (empty if `k = 0`); `𝐀 ≅ 𝕃𝐔_T`; `∫₊^μ[𝐀] = [𝐔_T]/μI_sp`. |
| Proposition 2.11 | `proposition_2_11` | provided | Forey–Yin, Proposition 3.18, measured. |
| Remark 2.12 | `remark_2_12`, `remark_2_12_iso`, `remark_2_12_divisible`, `remark_2_12_measured`, `remark_2_12_not_surjective`, `remark_2_12_laurent`, `remark_2_12_laurent_measured`, `remark_2_12_laurent_unmeasured` | adapter | Isomorphism criterion and the divisible case; measured non-injectivity via the forgetful map to the unmeasured tensor product; non-surjectivity (Remark 8.7) over the Laurent base; the concrete base `𝕊 = ℂ((t))` (`Section2.laurentBase`), measured and unmeasured, with residue characteristic zero derived. The counterexamples carry diamond's input `RY`. |
| Fact 2.13 | `fact_2_13` | provided | Forey–Yin, Fubini, Lemma 2.1. |
| Fact 2.14 | `fact_2_14` (`_1`, `_2`, `_3`), `fact_2_14_3_parameterFree`, `fact_2_14_3_tuple`, `fact_2_14_3_tuple_parameterFree`, `fact_2_14_normalForm` | adapter | (1) finite images; (2) definable subsets of `Γ^k` over small `N` are Boolean combinations of integral half-spaces with constants in `Γ(N)`; the last sentence for maps `Γ^m → Γ^l` with definable pieces and constants, and parameter-free (constants `1`, homogeneous half-spaces); the normal form of parameter-free sets (homogeneous equations and strict inequalities). |
| Lemma 2.15 | `lemma_2_15` | proved | The bijection of each piece is the monomial change of coordinates. |
| Input: ACVF QE | `input_acvf_qe` | provided | Corrected language with named RV inversion. |
| Input: compactness | `input_compactness` | provided | Mathlib. |
| Input: divisible hull | `input_divisible_hull` | adapter | Mixed parameters, small `N`. |
| Input: VF-dimension | `input_vf_dimension` | provided | |
| Input: Zariski dimension | `input_zariski_dimension` | adapter | Nonempty `A`, as in the input. |
| Input: VF Jacobian | `input_vf_jacobian` | provided | All `n`, with `dim ∅ = −∞` (`n = 0`: nothing excluded). The mixed-domain Jacobian of special bijections is `Resolution.jacobian_one_ae`. |
| Input: finite RV fibres | `input_finite_rv_fibres` | adapter | |
| Input: tensor counterexamples | `input_tensor_counterexamples` | provided | Unmeasured, diamond section 4, with `RY`. |
| Integration test (§4.1) | `Section2.local_*`, `Section2.acvf_definedSet_discFormula`, `Section2.haarPi_rvFibre*` | proved | |

## Cited hypotheses

No `axiom` is used. This package adds no literature hypothesis of its own. The counterexample
statements of Remark 2.12 (`input_tensor_counterexamples`, `remark_2_12`) carry diamond-integral's
explicit input `RY` (`ReichsteinYoussinInput`, diamond-integral `section 3/ReichsteinYoussinInput.lean`:
Reichstein–Youssin, Pacific J. Math. 204 (2002), 223–246, Theorem 7.1 and Corollary 2.5), unchanged.

## Deviations and open points

- **Theorem 2.6 is proved, not cited**: diamond-integral constructs the measured HK lift input; the
  blueprint's planned provider (integration-in-ACVF, a blowup congruence) is not used.
- **Ambient hypotheses**: most statements take `hc` (canonical off-sort values), measured or not; the
  integral statements also take `[CharZero (VF M)]` and a compatible valuation `hv`. "Sufficiently
  saturated" is `κ`-saturated and strongly `κ`-homogeneous for an uncountable `κ` with `|S| < κ`.
- **Definition 2.7** is broader than special-transformations' alternating `SpecialBijection` and is the
  paper's notion; Fact 2.8 is obtained from the alternating version.
- **Stronger forms**: Lemma 2.2 (2) for all substructures `N ⊇ S`; Fact 2.14 (2) and the last sentence
  with constants in `Γ(N)` (not only `ℚ ⊗ Γ(N)`); the divisible-hull input for mixed parameters.
- **Hypotheses and forms to note**: `input_vf_jacobian` is stated for pure-VF maps; the general
  mixed-domain Jacobian of essential bijections is not separately stated (for resolutions it is part
  of Fact 2.10, `Resolution.jacobian_one_ae`). `fact_2_14_2` and `input_divisible_hull` assume the
  parameter substructure is small (`|N| < κ`). `Resolution.measuredHom` asserts that an isomorphism
  `𝐀 ≅ 𝕃𝐔_T` exists (`Nonempty`) without naming `T` as its underlying map.
  `remark_2_12_not_surjective` takes the description of the image of the weight-preserving
  (unmeasured, sum-preserving) tensor map as hypotheses (a cover by a part with finitely many weights
  and products of the second kind), as diamond-integral's `remark_8_7` does: those categories and that
  tensor map are not defined in Lean.
- **Not formalized** (disclosed): the converse of Fact 2.14 (2) (that Boolean combinations of
  half-spaces with constants in `Γ(N)` are definable over `N`); the sentence that the same formulas
  define subsets of `ℚ^m` and `ℝ^m` (the normal form itself is `fact_2_14_normalForm`); a paper-facing restatement of parts (1), (3), (4) of
  Definition 2.4. The Remark 2.12 counterexamples keep diamond-integral's explicit input `RY`.
- **Integration test reading**: "a distinguished point of order two" is read as a point `ϖ_L` with
  `val ϖ_L = 2`.
