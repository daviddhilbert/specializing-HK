# Paper I, Section 2 · Preliminaries

Lean 4 formalization of Section 2 of paper I, [`paper/specializing-hk.tex`](../../../paper/specializing-hk.tex),
together with the local-field encodings of §4.1 that Section 4 uses (the integration test of the
[blueprint](../../../blueprint/README.md), "Order of work", step 1).

**Status (2026-12-08).** `lake build` passes with no `sorry`; the axiom audit passes (1198 declarations in
26 modules use only `propext`, `Classical.choice`, `Quot.sound`). Every numbered item 2.1–2.15 and
every §2 input of the blueprint has a declaration. Each item is formalized in full; the readings and
the cover-form disclosure for Remark 2.12 (second paragraph) are listed under "Deviations and notes".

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
| `Inputs`, `Zariski`, `GammaStructure`, `NormalFormModels`, `DivisibleHull`, `Presentations`, `Decompositions`, `BaseExtension`, `Isp` | Lemmas 2.2, 2.3, 2.15, Fact 2.14 and its normal-form realizations in `ℚ`/`ℝ`/`G`, `𝕊⟨a⟩`, Notation 2.5, the §2 inputs |
| `Resolutions`, `Bridge`, `ResolutionIntegral` | Definition 2.7, Notation 2.9, Fact 2.10, and the bridge between diamond-integral's ground-definable sets and special-transformations' Section 5 sets |
| `Tensor`, `Remark87`, `LaurentBase`, `Remark87Laurent` | Remark 2.12, including the base `𝕊 = ℂ((t))` and its non-surjectivity instantiation |
| `VFIsoClasses` | Tagged disjoint unions and equality of measured VF positive classes |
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
  `ConcreteValued.nativeStructure v` on `VFRV v = K ⊕ RV_∞(K)`, with
  `RV_∞(K) = RV(K) ∪ {∞} = K^×/(1 + 𝔪) ∪ {∞}` (`RVCalc.RV v`, `none = ∞ = rv 0`) and
  `RVCalc.rv v : K → RVCalc.RV v`. An algebraically closed, nontrivially valued field gives a model
  of `ACVF` (`vfrv_model_ACVF`).
- `L_RV(ϖ)` is `LRVpt = LRV[[Unit]]`, `L_RV` with one new constant; `Pointed M ϖ` is `M` with `ϖ`
  named. The point axiom `pointAxiom` says that `ϖ` is a nonzero element of the maximal ideal.
- A formula in `n` variables of sort VF and `m` of sort RV is an `LRVpt.Formula (Fin n ⊕ Fin m)`
  (or `LRV.Formula (Fin n ⊕ Fin m)`), evaluated at `mixedAssign v x t = Sum.elim (inl ∘ x) (inr ∘ t)`;
  `definedSet v ϖ φ ⊆ K^n × RV_∞(K)^m` is the set it defines in `(K, v, ϖ)`.

### Local fields

- A nonarchimedean local field is `L : Type` with `[Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]` (Mathlib). Its valuation is `vL L = ValuativeRel.valuation L`
  (multiplicative); `maxIdeal L`, `integers L` are `𝔪_L`, `𝒪_L` as sets; `q L = |𝓀[L]|`,
  `p L = char 𝓀[L]`.
- As an `L_RV`-structure `L` is `VFRV (vL L)`: `VF(L) = L`, `RV_∞(L) = RV(L) ∪ {∞}` (`RVL L`, `rvL L`)
  with `RV(L) = L^×/(1+𝔪_L)` (`RVLUnit L`). A point is `IsPoint L ϖ ⟺ ϖ ≠ 0 ∧ vL L ϖ < 1`; `(L, ϖ)` is
  `PointedLocalStruct L ϖ`. `PointedLocalField` bundles a member of the class `𝔏`.
- The normalized order: `ordZ L : L → ℤ` (junk value `0` at `0`; a uniformizer has order 1),
  `ord L : L → WithTop ℤ` (`ord 0 = ⊤`), `vrvZ L : RV(L) → ℤ`, `vrv L : RV_∞(L) → WithTop ℤ`.
  `Γ(L)` is identified with `ℤ` through `ordZ`. `vL L x < vL L y ↔ ordZ L y < ordZ L x` for `x, y ≠ 0`.
- `qpow L γ = q_L^{-γ} ∈ [0, ∞]` for `γ ∈ ℤ ∪ {∞}`, with `q_L^{-∞} = 0`; `qpowQ L` for `ℚ ∪ {∞}`.
- The measurable structure is a parameter `[MeasurableSpace L] [BorelSpace L]`. `haar L` is the
  additive Haar measure with `μ_L(𝔪_L) = 1` (`haar_maxIdeal`); `haarPi L k = Measure.pi` on `L^k`,
  the unit mass on `L^0` (`haarPi_zero`). `haar_smul`: `μ_L(aE) = q_L^{-ord a} μ_L(E)`.
- Equation (4.1) is `haarPi_rvFibre` (for `t ∈ RV(L)^k`), `haarPi_rvFibre_withTop` (for
  `t ∈ RV_∞(L)^k`, degenerate fibres have measure `0`) and `haarPi_rvFibre_zero` (`k = 0`).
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
  (`RV_∞(S) = rv(VF(S))`), definably closed (special-transformations' `definableClosure`), with
  `Γ(S) = vrv(RV(S))` nontrivial (`IsBase`).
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

Scope is results only: claims made inside proofs do not receive separate paper-facing declarations;
they are covered by the Lean proofs of the results, which sometimes follow other routes.

Status: **provided** (a pinned package proves it in the required form, re-exported), **adapter**
(proved here from pinned results), **proved** (proved here).

| Item | Lean name (`SpecializingHK.PaperI.…`) | Status | Notes |
| --- | --- | --- | --- |
| Notation 2.1 | `notation_2_1`, `notation_2_1_dcl_isBase`; notions in `Section2.Setting` | proved | `𝕊⟨a⟩ = dcl(𝕊, a)` is a base for a VF tuple `a` (`PaperBase.extend`), including VF-generation (`RV_∞(dcl(𝕊, a)) = rv(VF(dcl(𝕊, a)))`). |
| Before Lemma 2.2 | `section_2_rational_points_obstruction` | proved | Over `ℂ((t))`, the cube root of the value of `rv(t)` is definable over the base and lies outside `Γ(𝕊)`. It has no representative in `RV(𝕊)`. |
| Lemma 2.2 | `lemma_2_2` (`Section2.Presentation`) | proved | (2) holds for every substructure `N ⊇ S` (the paper: definably closed `N`), a stronger statement. |
| Lemma 2.3 | `lemma_2_3` | adapter | Hypothesis `vfDim A < n ∨ A = ∅` renders the paper's `dim ∅ = −∞`. |
| Definition 2.4 | `definition_2_4_1`, `definition_2_4` (part 2), `definition_2_4_2_jacobian_iff`, `definition_2_4_3`, `definition_2_4_4`, `definition_2_4_4_jacobian_iff` | provided / adapter | All four parts (1) `μVF[k]`, (2) `μRV[k]` (with Jacobian reformulation), (3) `μRES[k]`, (4) `μΓ[k]` and `μΓ^fin[k]`. |
| After Definition 2.4 | `def_2_4_vf_class_surjective`, `def_2_4_vf_class_eq_iff_iso`, `def_2_4_rv_class_surjective`, `def_2_4_rv_class_eq_iff_iso`; `category_2_2_vf_groupoid`, `category_2_2_rv_groupoid`, `category_2_2_res_groupoid`, `category_2_2_gamma_groupoid`, `category_2_2_finiteGamma_groupoid`; `kplus_2_2_rv_coprod`, `kplus_2_2_rv_surjective`, `kplus_2_2_rv_eq_iff_iso`, `kplus_2_2_vf_surjective`, `kplus_2_2_vf_iso`, `kplus_2_2_res_eq_iff_iso`, `kplus_2_2_gamma_eq_iff_iso`, `kplus_2_2_finiteGamma_eq_iff_iso`; `product_2_2_rv_form`, `product_2_2_rv_combined`, `product_2_2_rv_comm`, `product_2_2_rv_assoc`, `product_2_2_rv_rightUnit`, `product_2_2_vf_form`, `product_2_2_vf_hom`; `grading_2_2_rv_directSum`, `grading_2_2_rv_commSemiring`, `grading_2_2_rv_product`, `grading_2_2_vf_directSum`, `grading_2_2_vf_commSemiring`, `grading_2_2_vf_product`, `grading_2_2_res_commSemiring`, `grading_2_2_gamma_directSum`, `grading_2_2_finiteGamma_directSum` | proved (VF classes), provided / adapter | Groupoid, coproduct, product, Grothendieck-semigroup, and graded commutative semiring laws. Each positive class has an object representative, and equal classes characterize isomorphism in both `μVF[k]` (`VFIsoClasses`: tagged VF union, underlying set and forms, compatibility with addition and isomorphism) and `μRV[k]` / `μRES[k]` / `μΓ[k]` / `μΓ^fin[k]`. |
| Notation 2.5 | `notation_2_5`, `notation_2_5_degree`, `notation_2_5_homogeneous`, `notation_2_5_chain`, `notation_2_5_lifts` | proved | `μI_sp = ringConGen([𝟏],[𝐑])`; its degree-`k` part is the kernel in Theorem 2.6; homogeneity (no identification across degrees) and the degreewise chain description; `notation_2_5_lifts` bundles `oneLift_projVF_eq_openCube` (`𝕃𝟏 = 1+𝔪`), `positiveLift_projVF` (`𝕃𝐑 = 𝔪∖0`), and zero forms. |
| Theorem 2.6 | `theorem_2_6`, `theorem_2_6_semiring`, `theorem_2_6_degree_integral`, `theorem_2_6_degree_integral_characterization`, `theorem_2_6_degree_integral_unique`, `theorem_2_6_graded_integral`, `theorem_2_6_degree_compat_semiring`, `theorem_2_6_degree_compat_graded`, `theorem_2_6_degree_quotient_injective`, `theorem_2_6_graded_ring_integral` | provided / adapter | Proved in diamond-integral; no cited hypothesis. Exports both the degreewise semigroup isomorphism `gammaGroundDegreeMeasuredIntegral` and its compatibility with the graded semiring isomorphism. |
| Definition 2.7 | `definition_2_7` = `Section2.SpecialBij`, `definition_2_7_primitive_bijective`, `definition_2_7_centripetal_injective`, `definition_2_7_special_bijective` | adapter | Chains whose centripetal steps act on regularized sets; no alternation required; injectivity of centripetal steps (`Focus.etaMap_injective`) and bijectivity of primitives and special bijections (`Chain.bijective`). |
| Fact 2.8 | `fact_2_8` | provided | Yin, Special transformations, Corollary 5.6. |
| Notation 2.9 | `notation_2_9`, `notation_2_9_graph` (`graphTau`), `notation_2_9_preserves_rv`, `Resolution.labels`, `f`, `tauIndex`, `omegaBar`, `contraction`, `fibres_finite` | proved | In special-transformations' Section 5 encoding, linked to diamond's `μVF[k]` objects by `Bridge`. |
| Fact 2.10 | `fact_2_10`, `fact_2_10_exists`, `fact_2_10_iso` (`Resolution.measuredIso`), `Resolution.measuredEssentialMap`, `Resolution.measuredIso_zero_apply`, `Resolution.measuredIso_succ_apply`, `Resolution.measuredIso_representative` | proved | Presentation and resolution exist; Jacobian 1 off a set of VF-dimension `< k` (everywhere if `k = 0`); degenerate preimage of VF-dimension `< k` (empty if `k = 0`); explicit isomorphism `T.measuredIso hv : 𝐀 → 𝕃𝐔_T` whose underlying map agrees with `T.resolved` (everywhere if `k = 0`, at generic points and on a cofull pointwise measure-preserving representative if `k > 0`); `∫₊^μ[𝐀] = [𝐔_T]/μI_sp`. |
| Proposition 2.11 | `proposition_2_11`, `equation_2_2` (`gammaGroundMeasuredTensorMap_objects`) | provided | Forey–Yin, Proposition 3.18, measured, with equation (2.2) on pure tensors. |
| Remark 2.12 | `remark_2_12`, `remark_2_12_iso`, `remark_2_12_divisible`, `remark_2_12_measured`, `remark_2_12_not_surjective`, `remark_2_12_laurent`, `remark_2_12_laurent_measured`, `remark_2_12_laurent_unmeasured` | adapter | Isomorphism criterion and the divisible case; measured non-injectivity via the forgetful map to the unmeasured tensor product; non-surjectivity (Forey–Yin, Remark 8.7): `remark_2_12_not_surjective` = `Section2.remark_2_12_not_surjective_laurent` (`Remark87Laurent.lean`), instantiated at the Laurent base `Section2.laurentBase P` (general form over any `PaperBase` with that base: `Section2.remark_2_12_not_surjective`, `Remark87.lean`), in the cover form detailed below. It rules out even a weight-preserving map `h` with a definable section `g` satisfying `h ∘ g = id`, which is stronger than ruling out a weight-preserving bijection. The Laurent non-injectivity examples use the concrete base `𝕊 = ℂ((t))` (`Section2.laurentBase`) in both the measured and the unmeasured cases. Residue characteristic zero is derived from `ACVF(0,0)` on all statements. The non-injectivity counterexamples carry diamond-integral's input `RY`. |
| Remark 2.12, named tensors | `remark_2_12_tensors`, `remark_2_12_tensors_laurent`, `remark_2_12_forget`, `forgetMeasuredTensor_classes` | proved | The cube-root coefficient tensored with the measured tails gives distinct elements with equal images under `μΨ`. The forgetful homomorphism sends them to the two unmeasured pure tensors and acts on each factor by forgetting the form. The Laurent specialization takes `r₀ = rv(t)`. Distinctness uses `RY`. |
| Fact 2.13 | `fact_2_13`, `monomial_2_4_equiv`, `monomial_2_4_inv`, `monomial_2_4_vrv` | provided / adapter | Forey–Yin, Fubini, Lemma 2.1, together with `h_M⁻¹ = h_{M⁻¹}` (`integerMonomialEquiv`) and `vrv(h_M(u)) = M · vrv(u)`. |
| Fact 2.14 | `fact_2_14`, `fact_2_14_1`, `fact_2_14_2`, `fact_2_14_3`, `fact_2_14_3_parameterFree`, `fact_2_14_3_tuple`, `fact_2_14_3_tuple_parameterFree`, `fact_2_14_normalForm` | adapter | (1) finite images, with RV sort membership derived from definability; (2) a subset of `Γ^k` is definable over a substructure `N` iff it is a Boolean combination of integral half-spaces with constants in `Γ(N)` (no smallness hypothesis on `N`); the last sentence for maps `Γ^m → Γ^l` with definable pieces and constants, and parameter-free (constants `1`, homogeneous half-spaces); `fact_2_14` bundles (1), (2), and `fact_2_14_3_tuple_parameterFree`; `fact_2_14_normalForm` gives the homogeneous normal form from parameter-free definability. “Definable without parameters in `(Γ, +, <)`” is read as parameter-free definability of the RV-code preimage in the ambient language. A set defined by a formula of `(Γ, +, <)` without parameters is of this kind, and the half-space converse `fact_2_14_2` covers sets given by a normal form. |
| After Fact 2.14 | `fact_2_14_normalForm_eval`, `fact_2_14_normalForm_eval_eq_iff`, `fact_2_14_normalForm_evalGamma_eq_iff`, `fact_2_14_setIn`, `fact_2_14_setRat`, `fact_2_14_setReal`, `fact_2_14_setIn_eq_eval`, `fact_2_14_setRat_eq_preimage`, `fact_2_14_normalForm_models` | proved | Realization of homogeneous normal forms in any linearly ordered additive commutative group `G` (`NormalFormModels.lean`); well-definedness (full equality/inclusion transfer) across all nontrivial linearly ordered additive commutative groups, in particular `Γ`, `ℚ`, `ℝ`; `X_ℚ`, `X_ℝ` (and `X_G`) for parameter-free definable `X ⊆ Γ^m`, independent of normal form, with `X_ℚ` as the preimage of `X` under `q ↦ q • γ` (`gammaRatPow γ`) for any `1 < γ`. |
| Lemma 2.15 | `lemma_2_15` | proved | The bijection of each piece is the monomial change of coordinates. |
| Input: ACVF QE | `input_acvf_qe` | provided | Corrected language with named RV inversion. |
| Input: compactness | `input_compactness` | provided | Mathlib. |
| Input: divisible hull | `input_divisible_hull` | adapter | Mixed parameters, any substructure `N`. |
| Input: VF-dimension | `input_vf_dimension` | provided | |
| Input: Zariski dimension | `input_zariski_dimension`, `input_zariski_dimension'` | adapter | The coordinate ring of the Zariski closure has Krull dimension `vfDim` for nonempty `A` and `⊥` for empty `A`, in `WithBot ℕ∞`. |
| Input: VF Jacobian | `input_vf_jacobian`, `input_vf_jacobian'` (`Section2.mixed_vf_jacobian_ae`, `Section2.mixed_vf_jacobian_ae'`) | adapter | Definable maps `f : A → B` between mixed definable sets `A ⊆ VF^k × RV_∞^r` and `B ⊆ VF^k × RV_∞^s` (all `k`, with `dim ∅ = −∞`, `k = 0`: nothing excluded): gives a definable function `j : A → VF` satisfying `HasMixedVFJacobianAt f p (j p)` outside a definable `E ⊆ A` of VF-dimension `< k`. The primed theorem supplies the canonical presentation valuation, its compatibility, and VF characteristic zero from `S.model00`. Pure-VF partial derivatives are in `Section2.vf_jacobian_generic`. |
| Input: finite RV fibres | `input_finite_rv_fibres` | adapter | |
| Input: tensor counterexamples | `input_tensor_counterexamples` | provided | Unmeasured, diamond section 4, with `RY`. |
| Integration test (§4.1) | `Section2.local_*`, `Section2.acvf_definedSet_discFormula`, `Section2.haarPi_rvFibre*` | proved | |

## Cited hypotheses

No `axiom` is used. This package adds no literature hypothesis of its own. The non-injectivity
counterexample statements of Remark 2.12 (`input_tensor_counterexamples`, `remark_2_12`,
`remark_2_12_measured`, `remark_2_12_laurent`, `remark_2_12_laurent_measured`,
`remark_2_12_laurent_unmeasured`), as well as distinctness in `remark_2_12_tensors` and
`remark_2_12_tensors_laurent`, carry diamond-integral's explicit input `RY`
(`ReichsteinYoussinInput`, diamond-integral `section 3/ReichsteinYoussinInput.lean`:
Reichstein–Youssin, Pacific J. Math. 204 (2002), 223–246, Theorem 7.1 and Corollary 2.5), unchanged.

## Deviations and notes

- **Theorem 2.6 is proved, not cited**: diamond-integral constructs the measured HK lift input; the
  blueprint's planned provider (integration-in-ACVF, a blowup congruence) is not used.
- **Ambient hypotheses**: most statements take `hc` (canonical off-sort values), measured or not; the
  integral statements also take `[CharZero (VF M)]` and a compatible valuation `hv`. "Sufficiently
  saturated" is `κ`-saturated and strongly `κ`-homogeneous for an uncountable `κ` with `|S| < κ`.
- **Definition 2.7** is broader than special-transformations' alternating `SpecialBijection` and is the
  paper's notion; Fact 2.8 is obtained from the alternating version.
- **Stronger forms**: Lemma 2.2 (2) for all substructures `N ⊇ S`; Fact 2.14 (2) and the last sentence
  with constants in `Γ(N)` (not only `ℚ ⊗ Γ(N)`); the divisible-hull input for mixed parameters.
- **Remark 2.12, second paragraph (cover form)**: `remark_2_12_not_surjective`
  (`= Section2.remark_2_12_not_surjective_laurent`, instantiated at `Section2.laurentBase P`; general
  form over any `PaperBase` with that base: `Section2.remark_2_12_not_surjective`) takes the
  description of the image of the weight-preserving (unmeasured, sum-preserving) tensor map as
  hypotheses (a cover by a part with finitely many weights and products of the second kind), as
  diamond-integral's `remark_8_7` does: those sum-preserving categories without volume forms and the
  tensor map of Hrushovski–Kazhdan, Proposition 10.10(2), are not defined in Lean.
- **Remark 2.12 non-injectivity counterexamples** keep diamond-integral's explicit input `RY`.
- **Integration test reading**: "a distinguished point of order two" is read as a point `ϖ_L` with
  `val ϖ_L = 2`.
