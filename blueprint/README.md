# Blueprint for specializing-HK

Published at <https://daviddhilbert.github.io/specializing-HK/>
([dependency graph](https://daviddhilbert.github.io/specializing-HK/dependency-graph.svg)).

This blueprint follows three papers by Yimu Yin, in [`../paper`](../paper): paper I, *Specialization of the Hrushovski–Kazhdan integral to local fields*; paper II, *Uniform p-adic integration and Bernstein's theorem via the Hrushovski–Kazhdan integral*; and paper III, *The motivic Fourier transform over local fields and over fields of Laurent series*. It covers paper I (Sections 2–6), Sections 3–6 of paper II, and Sections 3–6 of paper III, from the positive HK integral and rational traces through definable sets over henselian fields, specialization of the bounded Fourier rings, functions and distributions, realization over a field of Laurent series, points with large residue characteristic, and number-field bases. Remarks II.3.7 and II.5.12 are marked `later`. Numbers are written with the paper in front, as in Lemma I.4.4, Theorem II.3.6 or Proposition III.3.8.

## Reading and regenerating the blueprint

[BLUEPRINT.md](BLUEPRINT.md) lists the nodes by paper section. [nodes.json](nodes.json) contains the statements, proof outlines, declaration targets and provider anchors. The `uses` edges record dependencies of statements and `proof_uses` edges record dependencies of proofs. In [dependency-graph.dot](dependency-graph.dot), solid arrows point to statement dependencies and dashed arrows point to proof dependencies. The numbered entries keep the paper's numbering. Entries headed “Input” give the quoted dependencies that the paper uses within definitions and proofs.

- `formalized` means a paper-facing declaration in this repository states the entry, its package builds with no `sorry`, and the axiom audit passes. The entry gives the declaration and its file, keeps the provider declarations it rests on, and is marked `\leanok` in the TeX. The note records any part of the entry that is not formalized.
- `provided` means a quoted input is available in a pinned provider in the required form, up to the standing VF/RV encoding. Its declaration is marked `\leanok` in the TeX.
- `adapter` means a pinned result needs a comparison of representations, a hypothesis adapter or an additional lemma. The entry gives the planned target and the provider declarations.
- `cited` means the result enters the using statements as an explicit literature hypothesis.
- `planned` gives a target for a definition, statement or proof in this package.
- `later` records the deferred numbered item.

The JSON files are the source for the overview, dependency graph and leanblueprint content fragment. Regenerate those three views from this directory with `python3 scripts/render.py`. The content fragment uses the paper's LaTeX macros and the leanblueprint theorem environments.

## The blueprint site

The site is rendered from `src/web.tex` by plasTeX with Patrick Massot's `leanblueprint` 0.0.20 plugins, and the print version is `src/print.tex` (any LaTeX engine run in `src`). `src/common.tex` holds the theorem environments and the macros of the papers that the nodes use, and `src/references.tex` the bibliography entries that they cite; `scripts/make_common.py` writes both from the preambles and bibliographies of the papers. In the dependency graph each node is coloured by its status, as in `dependency-graph.dot`, and links to its statement. With Python, Graphviz and its development headers available, at the repository root:

```sh
python -m pip install -r blueprint/requirements.txt
python blueprint/scripts/render.py
python blueprint/scripts/make_common.py
(cd blueprint/src && plastex -c plastex.cfg web.tex)
```

Then open `blueprint/web/index.html` and select **Open the theorem dependency graph**. The workflow `.github/workflows/blueprint.yml` checks that the generated files are up to date, renders the site on GitHub and publishes it with GitHub Pages (source: GitHub Actions) on every push to `main` that touches the blueprint or the papers.

The scaffolding and the clickable graph helper `src/dependency_graph.py` are adapted from the blueprint of [Fourier-ACVF](https://github.com/daviddhilbert/Fourier-ACVF/tree/main/blueprint), which goes back through the blueprints of diamond-integral, Fubini-theorems and ACVF-QE to the MIT-licensed blueprint of special-transformations; `src/dependency_graph.py` keeps its notice.

## Cited inputs

The Lean CI axiom audit will allow only `propext`, `Classical.choice` and `Quot.sound`. A heavy result taken from the literature enters as an explicit argument to the statements that use it. Use proved discharges for any remaining hypothesis packages of the imports, or expose the corresponding hypotheses in the paper-facing statements.

- **Henselization and conjugacy of extensions.** Antonio J. Engler and Alexander Prestel, *Valued Fields*, Springer Monographs in Mathematics, Springer, Berlin, 2005, Theorems 5.2.2 and 5.2.5 (the henselization as the fixed field of the decomposition group, henselian and immediate) and §3.2 (conjugacy of extensions of valuations to a normal extension). From these and Fact I.3.2 paper I proves that the field sort of the definable closure of the point is the henselization of the rational function field, with residue field ℚ and value group generated by the value of the point; this enters the pointed setup, Lemma I.4.7 and Proposition III.3.2. `special_transformations` carries the same premise as its assumption “Immediate henselization”; reuse that package where possible. Theorem 5.2.2 (an embedding of a valued field into a henselian field extends uniquely to its henselization) also enters Corollary III.4.16, and the immediacy of the henselization enters Proposition III.5.1.
- **Saturation of a countably incomplete ultraproduct: proved, not cited.** Chen Chung Chang and H. Jerome Keisler, *Model Theory*, 3rd ed., Studies in Logic and the Foundations of Mathematics 73, North-Holland, Amsterdam, 1990, Theorem 6.1.1. The ℵ₁-saturation of the varying-field ultraproduct that Proposition III.3.8 needs is proved in the package of Section 3 of paper III (`input_saturation`), by generalizing `CountableSaturatedExtension.CountableUltrapower.satAt` in `hilbert_mathlib` to varying factors.
- **Reichstein–Youssin.** Pacific J. Math. 204 (2002), 223–246, Theorem 7.1 and Corollary 2.5, in the form of `diamond_integral`'s `ReichsteinYoussinInput`. It is the hypothesis `RY` of the tensor-product counterexamples in Remark I.2.12 (`remark_2_12_measured`, `remark_2_12_laurent`, `input_tensor_counterexamples`), as in `diamond_integral` itself.
- **Lang–Weil.** S. Lang and A. Weil, *Number of points of varieties in finite fields*, Amer. J. Math. 76 (1954), 819–827, Theorem 1 and Lemma 1, in an affine form: the hypothesis `LangWeil` of Proposition III.5.1 (2).
- **Chebotarev, quadratic case.** J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer, 1999, Chapter VII, §13: a non-square of a number field stays a non-square modulo infinitely many primes. The hypothesis `ChebotarevQuadratic` of Proposition III.5.1 (2).
- **Geometric integrality of fibres.** A. Grothendieck, EGA IV₃, Publ. Math. IHÉS 28 (1966), Théorème 9.7.7: the hypothesis `GeometricIntegralityOfFibres` of Proposition III.5.1 (2).

## Lean packages and pins

The formalization has one Lake package per paper section, in `formalization/paper <I, II or III>/section <N>/`, with Lean 4.35.0; see [`../formalization/paper I/README.md`](<../formalization/paper I/README.md>) for paper I. The packages use the pins of `fourier_acvf` `c3afe73` (release v1.1.1), and those that use Fourier-ACVF itself require it at that commit. The release manifest supplies these pins, except `hilbert-mathlib`, which is at a later commit that only adds modules; four of them were extracted from paper III of this repository and are imported here.

| Package | Revision |
| --- | --- |
| `fubini_theorems` | `5b547c1ab198c59ca380993afb3a779579696a80` |
| `diamond_integral` | `3924de213bae694a226810b5ee5aa0db8d208dec` |
| `integration_in_acvf` | `7238c3863ef7ea65ab3c21bcb0982be4cac9728f` |
| `special_transformations` | `37e4dfacb293f38db28b2d8eca46a285eead3127` |
| `hilbert-mathlib` | `cc6cace1f1b0b1319259318269ae39a800ad93a8` |
| `acvf_qe` | `1018f7a36f0c2435e9146915ef7a0f60ba19dbd4` |
| `mathlib` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| `plausible` | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` |
| `LeanSearchClient` | `d6b4c7be5be75ec4917c873ac50c756dc1436372` |
| `importGraph` | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` |
| `proofwidgets` | `df72b022e558978a1c50264cfc4d7fec86fa8e04` |
| `aesop` | `4a174c490d8707121c4a9290800489f105d85e07` |
| `Qq` | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |
| `batteries` | `66e469188fe07963e5cf666c7d4433f45b8131c5` |
| `Cli` | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` |

Files below are relative to the library root `SpecializingHK`.

| Files | Responsibility |
| --- | --- |
| `Logic/PointedRV.lean`, `Logic/Presentations.lean`, `Logic/HenselianTrace.lean` | The pointed theories and envelope, sorted quantifier-free codes for sets and graphs, and transport to henselian traces. |
| `Logic/LargeResidue.lean`, `Logic/Certificates.lean`, `Logic/BaseSpecialization.lean` | The large-residue filter, finite certificate calculus, and specialization of the pointed base. |
| `Local/Pair.lean`, `Local/Ord.lean`, `Local/Haar.lean`, `Local/RVCount.lean`, `Local/QFMeasurable.lean` | Pointed local fields, normalized orders, Haar normalization and product measures, RV counts, and measurability of quantifier-free fibres. |
| `Section2/Adapters.lean`, `Section2/GammaPresentation.lean`, `Section2/Decompositions.lean` | Measured HK and tensor comparisons, uniform RV presentations of forms, and monomial decompositions adapted to value maps. |
| `HK/RationalPoints.lean`, `HK/ResolutionCertificate.lean`, `HK/Specialize.lean`, `HK/Bounded.lean` | Trace congruences, certificate extraction from resolutions, local evaluation and volume specialization, and bounded groupification and the diamond comparison. |
| `Fourier/Real.lean`, `Fourier/Bridge.lean`, `Fourier/Functions.lean`, `Fourier/Character.lean` | Real coefficient specialization, finite witnesses for normalized equalities, real function germs, conductor characters and complex function germs. |
| `Fourier/Schwartz.lean`, `Fourier/Distributions.lean`, `Fourier/Ultraproduct.lean` | Specialization of Fourier operations and uniform distributions, followed by the ultraproduct specialization. |
| `PaperI.lean`, `PaperIII.lean` | The paper-facing statements under `SpecializingHK.PaperI` and `SpecializingHK.PaperIII`, in the numbering of each paper. |

For fixed numeric targets use `Filter.Germ largeP R`, where `largeP` is the pullback of `Filter.atTop` along the residue characteristic. Pull it back again to indices carrying points or characters. For the varying local fields of Lemma I.4.7 use the dependent `Filter.Product`. Construct the all-fields index using a small isomorphism-complete family of pointed local fields and prove invariance under pointed valued-field isomorphisms.

## Order of work

1. Construct the native pointed structure in `Local/Pair.lean` and `Logic/PointedRV.lean`. Interpret one quantifier-free disc formula in a local field and in ACVF, then prove the RV fibre mass with the normalized order and Haar measure. Include the empty VF tuple and a distinguished point of order two.
2. Finish the pointed envelope and completeness, presentations, large-residue filter and certificate calculus. Prove the mixed-parameter value-group presentation and the base-specialization lemma. Complete the Section 2 adapters and decompositions, the henselian trace API and the trace-quotient descent in `HK/RationalPoints.lean`.
3. Prove quantifier-free measurability, the point/cone equality and the conditional lift formula. Encode finite point/cone chains and special-bijection steps, then derive the positive germ maps in `HK/Specialize.lean`. Establish finite cancellation and the bounded ring maps in `HK/Bounded.lean`.
4. Construct real coefficient specialization, then the signed-family bridge and real function specialization. Add conductor characters and the complex quotient and function maps. Finish with the Schwartz–Bruhat operations, uniform distributions and the varying-field ultraproduct.

The estimates include new adapters, transport and family lemmas, and numerical proofs. The largest uncertainty is the amount of Lean needed to extract finite witnesses from provider geometry.

| Paper section | Definitions | Lemmas and theorems | New Lean lines |
| --- | ---: | ---: | ---: |
| I.2 | 15–30 | 80–160 | 2,000–5,000 |
| I.3 | 8–18 | 45–95 | 1,000–3,000 |
| I.4 | 45–80 | 240–440 | 9,000–18,000 |
| I.5 | 12–25 | 75–150 | 2,000–5,000 |
| III.3 | 40–80 | 240–470 | 8,000–18,000 |
| **Total** | **120–233** | **680–1,315** | **22,000–49,000** |

## Implementation notes

- **Total semantics at exceptional primes.** Convention I.4.2 interprets forms in `WithTop ℚ` and gives combined weight `∞` when the structural graph fails to assign a unique tuple in `RV(L)^k`. A weight of `∞` contributes zero. The specialization maps use eventual agreement, and the constructed coproduct and product codes satisfy the local sum and product laws in every pointed local field. Real signed evaluation also needs a default where a volume is infinite.
- **Mixed-parameter value presentations.** Lemma I.2.2 represents a value-group function on a mixed definable set by one RV-valued function and a common denominator. Its trace values lie in the divisible hull of the actual value group. Convention I.4.2 also permits a finite sum of presentations.
- **Base-valued boundedness.** Definition I.5.1 uses a common lower bound in the actual base value group for the VF coordinates and the form. The diamond boundedness input moves the bound into the base value group by Fact I.2.14. Lemma I.5.3 certifies finite local volumes for bounded objects.
- **Function ring structures.** Use unital maps for the coefficient rings. On general `fn(A,–)` use nonunital ring homomorphisms, since the constant-one function may lack a bounded representative. A unital statement can be made when the identity has an admissible representative. Track the provider's condition that the representative lies over `A` separately from vanishing off `A`.
- **Uniform support in the character variable.** For interchange of the finite character sum and integration, retain a common bounded support set in the character coordinate over the entire integration domain at each family parameter. Prove the cutoff uniformly in the parameters and the character. In the distribution theorem the uniformity witness is one definable family of representatives, with bounds allowed to vary with the box and cube parameters.
- **Stabilization in real coefficient equalities.** Clear a power of the normalization in each parity and retain the bounded additive stabilizing object witnessing equality in groupification. Quantify out its parameter tuple in the certificate. Cancel its local volume after obtaining the finite-volume bound.
- **Ambient model size.** Settled in Section I.4 (`exists_henRealization`): after fixing the size of the given henselian model, take a regular `κ` above it and the saturated, strongly homogeneous elementary extension given by fubini-theorems' `DiamondIntegral.Section5.MonsterModels.exists_saturated_homogeneous_extension`, which is proved from Mathlib; canonicity and `ACVF(0,0)` pass to the extension. This is not a cited input.
- **The Jacobian in change of variables.** The sentence after Corollary I.4.15 specializes the graph of the ambient VF determinant. Its hypotheses are checked pointwise in one model and carried to every henselian realization by completeness of `ACVF` with `ϖ` named (`corollary_4_15_jacobian_single_model`). The local codes give unique map and nonzero determinant values satisfying the weight balance, each exceptional VF fibre has measure zero, and the weight identity holds almost everywhere (`corollary_4_15_jacobian_weight_ae`). The determinant in this statement is the value assigned by the ambient graph code.
