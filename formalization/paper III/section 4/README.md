# Paper III, Section 4 · Realization over a field of Laurent series

Lean 4 formalization of Section 4 of paper III, [`paper/motivic-fourier.tex`](../../../paper/motivic-fourier.tex):
the setting `K = k((t))` (§4), residue sets and `ev^ℤ` (§4.1: Lemma 4.1, Definition 4.2, Lemmas 4.3, 4.4), the
realization `μ_K` (§4.2: Theorem 4.5, Propositions 4.6, 4.7), jets, families and integrals with an additive
character (§4.3: Lemma 4.8, the cutoffs and coefficient loci, Proposition 4.9, the relative classes `I_{f/D_A}`,
Proposition 4.10, `μ^exp_K`, Theorem 4.11, Example 4.12, the objects `R_e(𝐀)`, Proposition 4.13 and the claim for
`K_e`), relative classes with exponentials (§4.4: Lemma 4.14, Proposition 4.15) and transports and positivity (§4.5:
Corollary 4.16, the involutions `*`, the finite-field realizations `T_{q,ψ}`, Proposition 4.17 and the example after
it).

**Status (2026-12-15).** `lake build` passes with no `sorry`; the axiom audit passes (6805 declarations in 145 modules
use only `propext`, `Classical.choice`, `Quot.sound`) and so does the light check. Every numbered item 4.1–4.17 and the
results of the running text listed below have declarations in `SpecializingHK.PaperIII.Section4.Paper`, formalized in
full (about 66,800 lines). Two results from Engler–Prestel enter Corollary 4.16 as explicit hypotheses (see "Cited
hypotheses"); nothing else is cited. The paper-facing statements of Lemma 4.14 and Proposition 4.15 are the paper's,
for a single pair `(l_A, H_A)`; more general forms (a box and a cutoff per variable) are in `Rel` for the definition,
(1) and (2), and for (3) with one box on the integrated block. The readings are listed under "Deviations and notes".

## Building

```
lake build
```

in this folder (Lean 4.35.0). The package requires [Section 3](<../section 3>) by path, and through it paper II's
Section 5, Sections 3 and 4 of paper II, Sections 2–6 of paper I and
[Fourier-ACVF](https://github.com/daviddhilbert/Fourier-ACVF) at release v1.1.1
(`c3afe73eca49bbbb3998ec30045553792d5333d3`), whose pins are those of paper I (see
[`../../paper I/README.md`](<../../paper I/README.md>)). `lake-manifest.json` is Section 3's manifest with every entry
marked inherited and a path entry for Section 3.

`.lake/packages` must be an APFS clone of Section 3's: `bash ci/seed-lake-packages.sh "formalization/paper III/section 4"
unused` from the repository root. Do not run `lake update` or `lake exe cache get`. Compile single files with
`lake lean <file>`, not `lake env lean <file>` (all sections share the module root `SpecializingHK`). The axiom audit is
`python3 ci/axiom_audit.py "formalization/paper III/section 4"` and the light check
`python3 ci/lean_light_check.py "formalization/paper III/section 4"`, both from the repository root.

| Module (`SpecializingHK.PaperIII.Section4.…`) | Content |
| --- | --- |
| `Varieties`, `VarietyOps` | constructible sets over `k` (`ConsSet`, subsets of `𝔸^m_k`), varieties (`Variety`: reduced, separated, quasi-compact, locally of finite type), varieties over `D` with a phase (`RelVar`), morphisms and isomorphisms, reduced products, fibres at scheme points, base change |
| `K0`, `Scissors`, `K0Ring`, `K0RingAux` | `K_0(Var_D)` and `K_0^exp(Var_D)` (`K0 D e`): isomorphism, empty, cut-and-paste and exponential relations; the ring structure by reduced fibre products |
| `Roots`, `KRings` | roots of `𝕃`: `KR A = ℤ[𝕃^ℚ] ⊗_{ℤ[𝕃]} A`; `𝐊_D = KVar D`, `𝐊^exp_D = KExp D`; fibres, pull-backs, push-forwards, `π_!`, `*`, `𝐊_D → 𝐊^exp_D` |
| `Functorial` (with `*Aux*`), `Comparison` (with `*Aux*`), `Presentation`, `Points` (with `*Aux*`), `DefRing`, `RationalGraphs` (with `*Aux*`) | functoriality; comparison with the Grothendieck ring of definable sets of `k^a` (with phases); affine presentations of classes; points over extensions |
| `FibreDetection` (with `*Aux*`) | Lemma 4.8 (1) and Lemma 4.14: fibre detection at all scheme points |
| `ResidueSets` (with `Aux`) | Lemma 4.1 |
| `Setting`, `SettingExists`, `Extensions` (with `*Aux*`) | the setting `LaurentSetting` and its existence; the fields `E_F = F((t))` embedded over `K` |
| `EvZ` (with `*Aux*`) | Definition 4.2, Lemmas 4.3, 4.4 |
| `Realization` (with `Aux`), `Values` (with `*Aux*`), `BaseChangeK` (with `*Aux*`) | Theorem 4.5, Proposition 4.6, Proposition 4.7 |
| `CoefficientLoci` (with `*Aux*`), `JetFormula` (with `*Aux*`) | Lemma 4.8 (2), cutoffs, coefficient loci `D_{N,r}`, Proposition 4.9 |
| `RelClass` (with `*Aux*`) | boxes, coefficient spaces, `I_{f/D_A}`, Proposition 4.10 |
| `Exp` (with `*Aux*`), `Weil` (with `*Aux*`), `Ramified` (with `*Aux*`) | `μ^exp_K`, Theorem 4.11, Example 4.12, `R_e(𝐀)`, Proposition 4.13, the claim for `K_e` |
| `RelativeK` (with `*Aux*`) | fibres, pull-backs and push-forwards of relative classes (before Lemma 4.14) |
| `Rel`, `RelPaper` (with `*Aux*`) | `μ^exp_{/D_A}`, Proposition 4.15 (general forms; the paper's conventions) |
| `Transports`, `TransportsBases` (with `*Aux*`) | transport along automorphisms of `𝕌`, Corollary 4.16 |
| `FiniteField` (with `*Aux*`) | models over subrings of `k`, `T_{q,ψ}` |
| `Positivity` (with `*Aux*`), `PositivityExample` (with `*Aux*`) | the involutions `*`, Proposition 4.17, the example after it |
| `RunningText` (with `Aux`) | `Γ(K') = ℤ`, `k^a ⊆ 𝕂`, base change along `k ⊆ k'`, Proposition 4.17 (3) in the paper's order |
| `EvZPoints` | the points of `U_{γ,w}` over `k^a` and of `U(K′)` (after Definition 4.2) |
| `BaseChangeKDiffers` | `𝕃 ≠ 1` in `𝐊_k`; the settings `K_e`; Proposition 4.7 (3) for every `e ≥ 2`: `μ_{K_e}` differs from `μ_K` and is not determined by it |
| `CoefficientLociUniform` | the values of the form before Proposition 4.9, in the paper's order of quantifiers |
| `ExpPrescribedH` | the definition before Theorem 4.11 for a prescribed `h` |
| `WeilRelative` | the relative class of Example 4.12 |
| `InvolutionKExp` | the involution `*` of `𝐊^exp_D` is an involution |
| `Paper` | the statements in the paper's numbering, `SpecializingHK.PaperIII.<kind>_4_<n>` |

## Encodings

The encodings of paper I, of Section 3 and of Fourier-ACVF are used unchanged (their READMEs): bases (`PaperBase`), the
rings `K^⋄ = Bounded.KD`, `KRC = Bounded.KRCD = K^⋄ ⧸ (u - 1)` (the comparison with the paper's zeroth graded piece is
Section 3's `krcNormalizationKD`), `KCC = FnOmega ⧸ fnVOIdeal`, functions (`Setting.Fun`), `fn(A, KCC)` (`IFn`),
representatives (`Bounded.Rep`), integrals, base change (`baseChange`, `baseChangeKRC`, `kccBc`), the setting
`fourierSetting hc S` over a paper-I base.

- **The setting** (`LaurentSetting k M`). `M` is a saturated, strongly homogeneous model of `ACVF(0,0)`; `K = k((t))`
  and `K' = k^a((t))` are embedded into `VF(M)` by ring homomorphisms `ι`, `ι'` preserving the valuation, as
  henselian substructures, `ι'` extending `ι`; `K` is a paper-I base. For a field `F ⊇ k`, `L.Ext F` is a setting for
  `E_F = F((t))` over `K` (`exists_ext`: it exists when `|F| ≤ |k|`, in particular for the residue fields of points of
  constructible sets over `k`).
- **Constructible sets and varieties.** A constructible set over `k` is a constructible subset of some `𝔸^m_k`, whose
  points are the scheme points (`ConsSet`); this covers the paper's `D` (affine spaces, the coefficient spaces of
  boxes, constructible subsets of them). A variety over `D` is a reduced, separated scheme of finite type over `k`
  with a morphism into `𝔸^m_k` landing in `D` and, for `𝐊^exp`, a global function, the phase (`RelVar`). The fibre at
  a point `p` uses Mathlib's residue field `κ(p)` (`Scheme.residueField`) and the reduced fibre product.
- **Roots of `𝕃`.** `𝐊_D = ℤ[𝕃^ℚ] ⊗_{ℤ[𝕃]} K_0(Var_D)` (`KR`), which inverts `𝕃` and adjoins all its roots.
- **`RV_∞`-coordinates.** Objects of `μRV^db` may have coordinates in `RV_∞`; Definition 4.2 takes `γ ∈ (ℤ ∪ {∞})^m`
  and reads `γ_i = ∞` as residue `0` (`evSet`).
- **Boxes.** The paper's `(l_A, H_A)` (uniform in the variables) is `Box.const m l_A H_A`; boxes with a bound and a
  cutoff per variable (`Box`) and side by side (`Box.append`) cover the blocks of Propositions 4.10 (2) and 4.15 (3).
  The coefficient of degree `lo i + j` of the variable `i` is the coordinate `Box.idx i j` of `D_B = 𝔸^{dim B}`.
- **The phase variable.** In Fourier-ACVF's `fn(A, KCC)` the phase variable is the first coordinate (the paper puts it
  last); in Propositions 4.15 (3) and 4.17 (3) the variables of `B` come first and those of `A` last.
- **Transports.** An automorphism `τ` of `𝕌` acts on the sorts (`autVF`, `autRV`, `autGamma`); an object `B` is the
  transport of `A` (`IsTransport`) when its carrier is the image of that of `A` and its form is `τ` applied to that of
  `A`. `transportKRC` and `transportKCC` are determined by `transportKRC_cls` and `transportFn_value`. The field `E` is
  `ℚ(ϑ) ⊆ VF(𝕌)` with `ϑ ∈ k`, and `𝕊_{E,ϖ}` is paper I's `rootBase`.
- **Models and `T_{q,ψ}`.** A model over a subring `R ⊆ k` of a class in `𝐊^exp_{𝔸^d}` is a finite formal combination
  `∑_i c_i 𝕃^{r_i} [Z_i, g_i]`, where `Z_i ⊆ 𝔸^{d+N_i}` is a finite union of locally closed sets
  `{f_1 = ⋯ = f_r = 0, g ≠ 0}` with coefficients in `R`, over `𝔸^d` by the first coordinates, and `g_i` is a polynomial
  with coefficients in `R` (`ExpModel`). For `φ : R → 𝔽_q` and `ψ`,

  ```
  T_{q,ψ}([Z, g])(y) = ∑_{x ∈ Z_y(𝔽_q)} ψ(g(y, x)),    T_{q,ψ}(𝕃^r) = q^r
  ```

  with the positive real roots of `q`. "After enlarging `R` and inverting finitely many elements" is: there are
  finitely many `s ∈ k` and a nonzero `f ∈ R[s]` such that the statement holds for every `φ : R[s] → 𝔽_q` with
  `φ(f) ≠ 0`.

## Coverage

Scope is results only: every numbered item and every result stated in running text has a declaration; claims inside
proofs do not. Status: **proved**, **definition**.

| Item | Lean name (`SpecializingHK.PaperIII.…`) | Status | Hypotheses, references, notes |
| --- | --- | --- | --- |
| §4, the setting `K = k((t)) ⊆ K' = k^a((t)) ⊆ 𝕌` | `setup_4_laurent`, `setup_4_exists`, `setup_4` (`LaurentSetting`, `exists_laurentSetting`, `setup_residueField`, `setup_valueGroup`, `setup_valueGroup'`, `setup_divisibleHull`, `setup_K'_dclClosed`, `setup_residue`) | definition, proved | the embeddings exist (saturation above `|k^a((t))|`); residue field `k`; `Γ(K) = Γ(K') = ℤ`; values definable over `K` rational; `K'` definably closed; `𝕂` algebraically closed, `k^a ⊆ 𝕂` |
| Lemma 4.1 | `lemma_4_1` (`lemma_4_1_1`, `lemma_4_1_2`) | proved | (1) by ACF quantifier elimination; (2) by rational graph pieces |
| Definition 4.2 | `definition_4_2_residueSet`, `definition_4_2`, `definition_4_2_finite` (`evSet`, `evZ`, `evZ_finite`) | definition, proved | `γ ∈ (ℤ ∪ {∞})^m` |
| After Definition 4.2: the points of `U_{γ,w}` over `k^a` | `definition_4_2_points` (`evSet_points_bijOn`) | proved | `u ↦ u rv(t)^{-γ}` is a bijection onto `U_{γ,w}(k^a)`, for `γ ∈ ℤ^m` |
| Lemma 4.3 | `lemma_4_3` (`evZRing`, `evZRing_objectClass`) | proved | |
| Lemma 4.4 | `lemma_4_4` (`evZRing_generator`, `evZRing_jvar`) | proved | the generators of Forey–Yin, Notation 4.17, from diamond-integral |
| Theorem 4.5 | `theorem_4_5` (`muK`, `theorem_4_5`, `muK_u`, `muKRC`, `muKRC_unique`) | proved | Theorem I.5.6 (paper I) |
| Proposition 4.6 | `proposition_4_6` (`proposition_4_6_1` … `_4`, `proposition_4_6_3_half`; `redObject`, `redObject_labels`, `redObject_mem`, `redObject_form`) | proved | |
| Proposition 4.7 | `proposition_4_7_1` (`muKRCBase`), `proposition_4_7_1_KD` (`muKBase`), `proposition_4_7` (`proposition_4_7_2`, `_3`) | definition, proved | (2) for `k ⊆ k'` with `K_{k'}` embedded over `K` |
| Proposition 4.7 (3) and the paragraph after Example 4.12: `μ_{K_e}` differs from `μ_K` and is not determined by it | `proposition_4_7_3_differs` (`KL_one_ne_one`, `exists_ramified`, `proposition_4_7_3_e_values`, `muK_ramified_e_differs`, `muK_ramified_e_not_determined`, `muK_ramified_differs`, `muK_ramified_not_determined`, `muKRC_ramified_not_determined`, `muExpK_ramified_not_determined`) | proved | every `e ≥ 2`, `δ = -v(t)/e`; on `K^⋄_K`, `KRC_K` and `KCC_K`; `𝕃 ≠ 1` by the finite-field realizations |
| §4.3, the fields `E_F` | `setup_4_EF` (`exists_ext`, `exists_ext_resField`) | proved | for `|F| ≤ |k|` |
| Lemma 4.8 | `lemma_4_8` (`KVar.eq_of_fibre`, `lemma_4_8_2`) | proved | (1) by the definable comparison and compactness |
| Before Proposition 4.9: the values of the form | `proposition_4_9_form_values` (`coefficientFormPowers_in_valueGroup_uniform`, `coefficientFormValues_uniform`) | proved | `d` from the given presentation and `β` chosen before the fields `E_F` |
| Cutoffs, `D_{N,r}(𝐀)` | `cutoff_coefficient_loci` (`exists_cutoff`, `coeffLocus_finite`; `IsCutoff`, `coeffLocus`, `coeffClass`) | proved | |
| Proposition 4.9 | `proposition_4_9` (`proposition_4_9`, `jetSum_cutoff_indep`) | proved | the chain of Forey–Yin, Corollary 6.37, from diamond-integral |
| `I_{f/D_A}` | `relative_class` (`relClass`) | definition | boxes per variable |
| Proposition 4.10 | `proposition_4_10` (`proposition_4_10_1`, `relClass_eq_of_equivalent`, `relClass_change_H`, `relClass_change_l`, `proposition_4_10_2`) | proved | |
| `μ^exp_K(Φ)` | `mu_exp_of` (`muExpOf`); for a prescribed `h`: `definition_4_11_prescribed_h` (`existsNormalizedPhaseRep_prescribedH`, `muExpK_eq_of_prescribedH`) | definition, proved | every `h ≥ 0` bounding the support has a representative with coset fibres for `D_Φ = 𝔸^{h+1}_k`, `H = 1` |
| Theorem 4.11 | `theorem_4_11` (`theorem_4_11`, `theorem_4_11_baseChange`) | proved | `μ^exp_K` pinned by its value `muExpOf` on every representative with coset fibres |
| Example 4.12 | `example_4_12` (`example_4_12_unit`, `example_4_12_weil`, `example_4_12_half`; `weilObject`, `weilFn` and their specifications) | proved | through Theorem 4.11; the relative class over `z`: `example_4_12_relative` (`example_4_12_weil_relative`, `weilRelativeClass` = the weight `𝕃^{-1/2}` of one `x`-jet times `μ^exp_{/D}` of Proposition 4.15) |
| After Example 4.12, base change along `k ⊆ k'` | `base_change_residue_field` (`KR.baseChangeAff`, `KR.baseChangeAff_fibre`, `relClass_baseChange`, `muExpK_baseChange`, `muExpRel_baseChange`) | definition, proved | the base change over `𝔸^n` is determined by its fibres |
| `R_e(𝐀)` | `ramified_object` (`ramObject`, `ramObject_labels`, `ramObject_mem`, `ramObject_form`) | definition, proved | Vandermonde; proper invariant |
| Proposition 4.13 | `proposition_4_13` | proved | `K_2 ⊇ K` with the same constants (see "Deviations") |
| After Proposition 4.13 | `ramified_e` (`ramified_e`, `proposition_4_13_examples`, `rv_sqrt_t_points`) | proved | the claim for `K_e`; `R(𝒪)`, `R(𝔪)`; `ξ^2 = rv(t)` |
| §4.4, before Lemma 4.14 | `relative_fibre`, `relative_pull`, `relative_push`, `relative_setup` (`KR.push_ι_cls`, `KR.fibre_pull`, `ConsSet.fibreOver`, `KR.restrictFibre`, `KR.restrictFibre_fibre`, `KR.fibre_push`) | definition, proved | the restriction to `ρ^{-1}(p)` is determined by its fibres (Lemma 4.14 over `κ(p)`) |
| Lemma 4.14 | `lemma_4_14` (`KExp.eq_of_fibre`) | proved | |
| `(l_A, H_A)` works; `μ^exp_{/D_A}` | `works_setup`, `works_mono`, `exists_works`, `mu_exp_rel` | definition, proved | |
| Proposition 4.15 | `proposition_4_15_1`, `_1_indep`, `_1_point`, `_1_H`, `_1_l`, `_2`, `_3`, `_3_integral`, `_3_FOrder`, `_4`, `_4_comp`, `_4_phiD`, `_4_condition`, `_4_integral` | proved | single pair `(l_A, H_A)`; per-variable boxes in `Rel` for (1), (2), and (3) with one box on the integrated block |
| Corollary 4.16 | `corollary_4_16` (`corollary_4_16_1`, `_2`, `_bases`, `_3`; `transportKRC`, `transportKCC` and their properties) | proved | Engler–Prestel inputs (see "Cited hypotheses"); transports determined by `transportKRC_cls`, `transportFn_value` |
| The involutions `*` | `involution`, `involution_KExp` (`starFn`, `starKCC`, `starIFn`, `KR.star`); on `𝐊^exp_D`: `involution_KExp_properties` (`involution_KExp_involutive`, `involution_KExp_cls`, `involution_KExp_L`) | proved | |
| `T_{q,ψ}` | `finite_field_realization` (`ExpModel`, `T_eq_of_cls_eq`, `exists_model`, `T_add`, `T_mul`, `T_timesLine`, `T_star`, `T_pi`, `T_lPow`) | proved | spreading out by quantifier elimination in all characteristics |
| Proposition 4.17 | `proposition_4_17` (`proposition_4_17_1`, `_2`, `_3_paper`; `proposition_4_17_3_FOrder`) | proved | (3) in the paper's order of the variables; the general lemma in Fourier-ACVF's order |
| The example after Proposition 4.17 | `example_4_17` (`example_4_17_class`, `example_4_17_not_sum`) | proved | `Φ = 1_A` given by its values; the contradiction through `T_{p,ψ}`, `𝔽_{p^2}` and algebraic integers |

## Not formalized: illustrations

- **The paragraph after Theorem 4.5** (the motivic volume of `f(u)^♯(K')` and the comparison with the motivic
  integrals of Denef–Loeser and Cluckers–Loeser). It explains `μ_K` and states that the comparison is not made.
- **The example after Proposition 4.10** (Fubini fails for `X_b = {x | v(x) ≥ 2 v(b)}` over `k = ℂ`; the Hodge–Deligne
  realization). It illustrates why representatives must be objects and uses the Hodge–Deligne realization, which is
  not part of the formalization.

## Cited hypotheses

Two, both for Corollary 4.16 and both from Engler–Prestel, *Valued Fields*; they are explicit hypotheses of the
statements that use them, not `axiom`s:

- `PaperI.Section4.HenselizationInputFor (rootRatField ϖ ϑ)` (Theorems 5.2.2, 5.2.5 and §3.2), paper I's input for its
  Lemma 6.1 (3): `VF(𝕊_{E,ϖ})` is the henselization of `E(ϖ)`, with value group `ℤ v(ϖ)` and residue field `E`.
  Used in Corollary 4.16 (1) (the value group `m ℤ` and the residue field `E` of `σ_{α,m}(𝕊_{E,ϖ})`) and (3).
- `LaurentSetting.HenselizationUniversal (rootRatField ϖ ϑ)` (Theorem 5.2.2): an embedding of valued fields of
  `E(ϖ)` into a henselian valued field extends uniquely to the henselization. Used in Corollary 4.16 (3), as in
  the paper (the embedding of `VF(𝕊_{E,ϖ})` into `E((T))`, and its agreement with `σ_{α,m}` after
  `E((T)) → K`).

Everything else is proved here or in the pinned packages, with no cited hypothesis:

- quantifier elimination for algebraically closed fields (the package's `ProvedACFExtension.fullQE`), and in all
  characteristics for the spreading out of `T_{q,ψ}`;
- the constructibility of residue sets (Lemma 4.1), fibre detection (Lemmas 4.8 (1) and 4.14) by the comparison
  with definable sets and compactness;
- the uniqueness of the extension of the valuation from `F((t))` to `F((s))`, `s^e = t`, used for Proposition 4.13,
  proved directly for these complete fields;
- the henselianity of Laurent series fields (from `IsAdicComplete` in Mathlib), used in Corollary 4.16 (3);
- the results of papers I and II, Forey–Yin (through diamond-integral) and Fourier-ACVF at their pinned revisions.

## Deviations and notes

- **Proposition 4.15 in the paper's conventions.** The paper-facing statements (`lemma_4_14`,
  `proposition_4_15_1` … `proposition_4_15_4_integral` in `Paper`) take a single pair `(l_A, H_A)`
  (`Box.const`, with `D_A = 𝔸^{m(H_A - l_A)}`, `works_setup`), and in (3) two blocks with the variables of `A`
  first and `D_A × D_B`. They are corollaries of more general lemmas in `Rel`:
  - boxes with a bound and a cutoff per variable (`Box`), as the paper allows ("the variables of `A` may be
    divided into blocks"), for the definition of `μ^exp_{/D_A}` and for (1) and (2); Fubini (3) takes one box
    (`Box.const`) on the integrated variables and any box on the others, and the affine substitution (4) takes
    one box on each side. The paper's claim that (3) and (4) also hold with blocks among those variables "with the
    same proofs" has no Lean statement: (3) would need the jet formula with several groups of cutoffs and (4) the
    elementary-divisor count for a product of lattices; nothing in the paper uses these forms;
  - Fubini in Fourier-ACVF's order, the variables of `B` first and those of `A` last, with `innerIFn`
    integrating the last block (`proposition_4_15_3_FOrder`); the paper's order is obtained by the block swap
    `swapIFn` (`integralFirst`, `proposition_4_15_3`).
- **Functions on `A` as functions on the ambient space.** In Propositions 4.10, 4.15 and 4.17 the functions on
  `A` (or on `C`) are functions on the whole tuple space, read as extended by zero; the statements do not
  require the representatives to lie over `A`, and the domain and support assertions for projected and substituted
  functions are not stated separately.
- **The phase variable first.** Fourier-ACVF's representatives of `fn(A, KCC)` put the phase variable first
  (the paper puts it last). It enters only the definition of `μ^exp_{/D_A}`, and Proposition 4.15 (1)
  (`proposition_4_15_1_indep`: every representative and every `l_Φ ≤ 0 < H_Φ`, `N` witnessing that
  `(l_A, H_A)` works give `μ^exp_{/D_A}(f)`) makes the value independent of the representative.
- **The fields `E_{κ(p)}`.** Proposition 4.15 (1) holds for every embedding of `κ(p)((t))` into `𝕌` over `K`
  as valued fields fixing `K` (`L.Ext κ(p)`), and such embeddings exist (`exists_ext_resField`); the paper
  fixes one.
- **Affine substitutions** (Proposition 4.15 (4)). `φ(x) = x a + b` with row vectors, `a ∈ GL_m(K)`,
  `b ∈ K^m`; `f ∘ φ` is `compAffine`, built from Fourier-ACVF's `Fun.affine` (which gives `y ↦ f(φ_L^{-1} y)`
  for `φ_L(x) = L x + w`) with `L = diag(1, (aᵀ)^{-1})`, `w = (0, -(aᵀ)^{-1} b)`; `proposition_4_15_4_comp`
  shows `(f ∘ φ)(x) = f(x a + b)`. The hypotheses are stated for every representative witnessing that
  `(l, H)` works, with `S` the union of its projections, and `φ^{-1}(S) ⊆ t^{l'} 𝒪^m` over all points of
  `𝕌`.
- **Proposition 4.13 and the claim for `K_e`.** `K_e = k((s))` is embedded over `K`: `K ⊆ K_e`, `s^e = t`
  and the same constants `k` (`hconst`). Without the last condition the statement fails (a twist of the
  constants by an automorphism of `k` changes `μ_{K_e}` on `red^{-1}({z^2 = a})`).
- **Finite-field realizations.** The models are affine (finite unions of locally closed sets given by
  polynomials with coefficients in `R`). The statements quantify over all subrings `R ⊆ k`; they have content
  for finitely generated `R`, which `exists_model` provides.
- **`RV_∞`-coordinates in Definition 4.2.** See "Encodings"; the paper writes `U ⊆ RV^m`.
- **Lemma 4.8 (2)** describes the tuples `(z, ξ)` with all `ξ_i ≠ 0` (the substitution `r_i = ξ_i rv(t)^{γ_i}`
  requires it): the constructible set is pinned down on `{ξ_i ≠ 0}`, which is the paper's set.
- **Proposition 4.7 (3)** (`proposition_4_7_3`) is the paper's example `e = 2`, `δ = -v(t)/2`; `proposition_4_7_3_differs`
  adds that `μ_{K_e}` differs from `μ_K` and is not determined by it, for every `e ≥ 2`, which needs `𝕃 ≠ 1` in `𝐊_k`.
- **Morphisms of constructible sets** (`ConsSet.Hom`) are morphisms of the ambient affine spaces mapping one
  set into the other; all the maps of §4 (truncations, embeddings of coefficient spaces, projections, `φ_D`) are of
  this kind.
- **The bases of Corollary 4.16 (2)** are paper-I bases (`PaperBase`, which bundle the saturated model with the
  base); `corollary_4_16_bases` shows that they exist.

## Reuse

The package imports ten modules of the pinned Fubini-theorems library: `FubiniTheorems.Decomposition.`
`InvariantAffineStratification`, `InvariantConstructibleSubstrata`, `LocallyClosedScissorAdditivity`,
`ReducedImmersionRangeProperties`, `ReducedInducedSchemes`, `ReducedPullbackMaps`, `ReducedSchemeProducts`,
`SubordinateConstructiblePartitions`, `VFFieldSmallPresentation`, and
`FubiniTheorems.Prerequisites.Grothendieck.ACFDefinableRationalValues`. Three files adapt constructions of
that library and generalize them from `ℂ` to an arbitrary field (and to varieties with phases over a
constructible set): `RationalGraphsAux1` (basic constructible schemes, graph projections), `RationalGraphsAux2`
(rational graph covers by compactness) and `Scissors` (cut-and-paste for subsets of varieties); each carries a
source notice naming the modules and the library's MIT licence. Neither the Fubini-theorems nor the diamond-integral
repository was modified: the package uses them at their pinned revisions (`lake-manifest.json`).
