# Paper I, Section 4 · Local fields

Lean 4 formalization of Section 4 of paper I, [`paper/specializing-hk.tex`](../../../paper/specializing-hk.tex):
§4.1 (local fields as structures, the pointed base `𝕊_ϖ`, Lemma 4.1, the replacement of `𝕌`, Convention 4.2,
Definition 4.3), §4.2 (certificates: Lemma 4.4, Definition 4.5, Lemmas 4.6–4.8) and §4.3 (the specialization maps:
Lemma 4.9, Definition 4.10, Theorem 4.11, Lemma 4.12, Theorem 4.13, Remark 4.14, Corollaries 4.15–4.17).

**Status (2026-12-07).** `lake build` passes with no `sorry`; the axiom audit passes (1860 declarations
in 22 modules use only `propext`, `Classical.choice`, `Quot.sound`). Every numbered item 4.1–4.17, the setup of §4.1,
the replacement of `𝕌` and every §4 input of the blueprint has a declaration in `SpecializingHK.PaperI.Section4.Paper`,
formalized in full except for the points listed under "Deviations and notes".

## Building

```
lake build
```

in this folder (Lean 4.35.0). The package requires [`../section 3`](<../section 3>) by path (and through it
[`../section 2`](<../section 2>)) and inherits their pins (those of Fourier-ACVF v1.1.1, commit `c3afe73`; see
[`../README.md`](../README.md)). `lake-manifest.json` is Section 3's manifest with every git package marked inherited, a
path entry for Section 3 and an inherited path entry for Section 2. `.lake/packages` must be an APFS clone of Section 3's
(itself a clone of Section 2's): `bash ci/seed-lake-packages.sh "formalization/paper I/section 4" unused` from the
repository root. Do not run `lake update` or `lake exe cache get`. The axiom audit is
`python3 ci/axiom_audit.py "formalization/paper I/section 4"` from the repository root.

To compile a single file, use `lake lean <file>`, not `lake env lean <file>`. Sections 2–4 share the module root
`SpecializingHK`, and Lean looks a module up only in the first `LEAN_PATH` entry that contains its root folder, so
`lake env lean` sees only Section 2's modules. `lake build` and `lake lean` are unaffected, since Lake passes each
module's imports to Lean explicitly.

| Module (`SpecializingHK.PaperI.Section4.…`) | Content |
| --- | --- |
| `Syntax` | `L_RV(ϖ)`-structures `(K, ϖ)`, `Holds`, sorted tuples, pointed local fields as structures (`L.K`, `L.pt`, `L.p`, `L.q`, `L.assign`), the filter `𝔉` (`largeP`), `ℵ₁`-saturation |
| `Theory` | `HEN`, `χ_p`, `HEN₀`, `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`; every `L ∈ 𝔏` satisfies `HEN` and `χ_p` (`p ≠ p_L`) |
| `Compactness` | transfer to `L` for `p_L` large, Lemma 4.4, Definition 4.5, Lemma 4.6 |
| `Codes`, `Volumes`, `Borel` | Convention 4.2's codes and their total semantics in `L`; Definition 4.10 (`ev_L`, `vol_L`), (4.3), (4.4); Lemma 4.9 and the normal form |
| `Models` | Lemma 4.1, henselian realizations of the models of `HEN₀`, the replacement of `𝕌` |
| `Realize`, `Families`, `Extraction`, `FormulaKit`, `Convention`, `Constructions` | Definition 4.3 and its objects over `𝕄`; codes realizing objects over `𝕄`; extraction of codes; certificate formulas and their transfer to henselian substructures; Convention 4.2; codes of disjoint unions and products |
| `Guards`, `PointedBase` | Lemma 4.8; `𝕊_ϖ` and Lemma 4.7 |
| `EvIsp`, `ResolutionCert`, `ResolutionExists`, `VolEv`, `Germs` | Theorem 4.11; Lemma 4.12 (the coded certificate); Theorem 4.13, Remark 4.14, Corollaries 4.15, 4.16; Corollary 4.17 |
| `Paper` | the statements in the paper's numbering, `SpecializingHK.PaperI.<kind>_4_<n>` |

## Encodings

All encodings of Sections 2 and 3 are used unchanged (their READMEs): the ambient `M ⊨ ACVF`, `PaperBase`, the measured
categories of diamond-integral and Fubini-theorems over `S.toGammaGroundContext.base`, henselian substructures
(`Section3.IsHenselian`), the local-field modules `Section2.Local.*` (`vL`, `RV(L) = RVL L`, `vrv`, `qpowQ`, `haarPi` with
`μ_L(𝔪_L) = 1`, equation (4.1)).

- **`L_RV(ϖ)`-structures.** An `L_RV(ϖ)`-structure is an `L_RV`-structure `K` (tagged encoding) with a point `ϖ : K`
  (`Section2.Pointed K ϖ`); every `L_RV(ϖ)`-structure is of this form. `Holds ϖ φ s` is `K ⊨ φ(s)`. A tuple with `n`
  coordinates of sort `VF` and `m` of sort `RV` is an assignment of `Fin n ⊕ Fin m` (`IsSorted`).
- **`𝔏`.** A member is Section 2's `PointedLocalField` (`L`, `ϖ_L ∈ 𝔪_L \ 0`); as a structure it is `L.K = VFRV (vL L)`
  with `ϖ ↦ ϖ_L`; points of `L^n × RV(L)^m` are assigned by `L.assign`. The helpers `L.K`, `L.pt`, `L.p`, `L.q`, `L.RV`,
  `L.assign`, `L.HoldsAt`, `L.HoldsAt₂`, `L.Models`, `L.rvPt`, `L.rvAssign` are declared in the namespace
  `Section2.PointedLocalField` so that dot notation works. `L` carries the Borel σ-algebra.
- **Theories.** `HEN` = ACVF-QE's `HenselianTheory.hen` (valued-field axioms and the simple-root Hensel scheme) with the
  canonical normalization of the tagged encoding (`canonicalNative`) and `pointAxiom`; `χ_p` = `residueCharZero p`;
  `HEN₀ = HEN ∪ {χ_p}`; `ACVFpt = ACVF(0,0) ∪ canonicalNative ∪ {pointAxiom}` (the paper's `ACVF` is `ACVF(0,0)`).
- **Codes (Convention 4.2).** `RVCode p q k`, `VFCode p q k`: formulas with parameter variables `Fin p ⊕ Fin q` for the
  set, the graph of `f` (RV objects) and the form; a form is a finite sum of presentations `(n_j, τ_j)` (`FormCode`; one
  presentation is the paper's case, sums make the codes of products and disjoint unions quantifier-free). Total semantics
  in `L` ("all the quantities attached to `L` are defined regardless"): the value of a function is the unique solution
  among `RV(L) \ {∞}` of its graph, and a form or combined weight is `∞` when a value is not unique.
- **"For every `𝕄 ⊨ HEN₀` and every `b ∈ B(𝕄)`."** Read, as the paper does after Lemma 4.1, over the henselian
  realizations `R : HenRealization` (a henselian substructure `𝕄 = R.S.base ∋ ϖ` of a `κ`-saturated, strongly
  `κ`-homogeneous canonical model of `ACVF(0,0)`, the base of a `PaperBase`); every model of `HEN₀` is isomorphic to such
  an `𝕄` (`exists_henRealization`). "The classes `[𝐔_b]`" are the classes of the objects that the codes define over `𝕄`
  (`RVCode.Realizes`, `VFCode.Realizes`); the hypotheses ask for such objects with the stated relation. For a definable
  family (Definition 4.3) the defined objects exist and are unique, so this is the paper's hypothesis.
- **`ev_L`, `vol_L`** take values in `ℝ≥0∞` (`tsum`; lower Lebesgue integral for `haarPi`); `q_L^{-∞} = 0`.
- **Certificates.** Properties of `(L, b)`, `b ∈ L^p × RV(L)^q` (`LocalProperty`); certificates are `L_RV(ϖ)`-formulas
  (`IsCertificate`, `CertifiedAt`). The certificate of Lemma 4.12 is the definition `ResolutionCode.cert`.

## Coverage

Status: **proved** (proved here), **definition**, **provided** (a pinned package proves it), **cited hypothesis**.

| Item | Lean name (`SpecializingHK.PaperI.…`) | Status | Notes |
| --- | --- | --- | --- |
| §4.1 setup | `setup_local`; `Section4.PointedLocalField.models_HEN`, `models_chi`, `pointedBase_vf`, `pointedBase_isHenselian`, `pointedBase_valueGroup`, `pointedBase_residue`, `ratField_valuation` | proved | Haar measure and (4.1) from Section 2; `𝕊_ϖ` under the henselization input. |
| Lemma 4.1 | `lemma_4_1`; `Section4.acvfpt_isComplete`, `models_iff_of_ACVFpt`, `exists_henselian_embedding` | proved | (1) via a common embedding of `ℚ(X)` and quantifier elimination; (2) via special-transformations' `nativeEnvelope`. |
| Replacement of `𝕌` | `setup_replace_U` = `Section4.exists_henRealization` | proved | Uses fubini-theorems' monster models (`input_saturated_homogeneous_extension`). |
| Convention 4.2 | `convention_4_2`; codes `Section4.PresCode`, `FormCode`, `RVCode`, `VFCode` | proved | Traces in `𝕄`; independence of the formula for `p_L` large. |
| Definition 4.3 | `definition_4_3` = `Section4.RVCode.IsFamily`; `VFCode.IsFamily`; `definition_4_3_objects` (`exists_realizes`, `Realizes.class_eq`) | definition, proved | In a given model `𝕌` with `ϖ` named; at `b ∈ B(𝕄)` a quantifier-free family defines an object over `𝕄`, unique up to isomorphism. |
| Lemma 4.4 | `lemma_4_4` = `Section4.compact_cover` | proved | |
| Definition 4.5 | `definition_4_5` = `Section4.IsCertificate`; `CertifiedAt` | definition | |
| Lemma 4.6 | `lemma_4_6` (1)–(4) | proved | (3): the tuple `m` is sorted. |
| Lemma 4.7 | `lemma_4_7`; `Section4.base_spec_1`, `_1_local`, `_1_indep`, `base_spec_2`, `base_spec_3`, `LocalGerm` | proved | `(∏_L L)/𝔉` is `LocalGerm`. |
| Lemma 4.8 | `lemma_4_8` (1), (2) | proved | (2) in an `ℵ₁`-saturated model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`. |
| Lemma 4.9 | `lemma_4_9`; `Section4.borel`, `qf_normalForm` | proved | The normal form (VF variables only through `rv(P(ϖ, x))`) is stated for every valued field. |
| Definition 4.10 | `definition_4_10`, `definition_4_10_laws`; `Section4.RVCode.evL`, `VFCode.volL`, `evL_one`, `evL_posR`, `volL_lift`, `evL_eq_of_equiv`, `evL_eq_add_mul`, `evL_sum`, `evL_prod`, `volL_sum`, `volL_prod` | proved | (4.3), (4.4); additivity and multiplicativity of `ev_L` and `vol_L` (Tonelli) for the codes of disjoint unions and products (`RVCode.sum`, `prod`, `VFCode.sum`, `prod`). |
| Theorem 4.11 | `theorem_4_11` = `Section4.ev_isp`; `ev_isp_certifiedAt` | proved | |
| Lemma 4.12 | `lemma_4_12`; `Section4.special_cert`, `ResolutionCode`, `ResolutionCode.cert`, `volume_eq`, `volL_eq_evL`, `downward_cert`, `exists_resolutionCode` | proved | The certificate is a definition; `volume_eq` is the computation for a general weight of the RV coordinates `(t, τ)`. |
| Theorem 4.13 | `theorem_4_13` = `Section4.vol_ev` | proved | |
| Remark 4.14 | `remark_4_14` (RV and VF versions) | proved | Base change from a base `𝕊' ⊆ 𝕄` of the same ambient. |
| Corollary 4.15 | `corollary_4_15`; `Section4.change_of_variables`, `change_of_variables_integral` | proved | The sentence on Jacobian weights is not formalized (see below). |
| Corollary 4.16 | `corollary_4_16` = `Section4.null_sets` | proved | `dim_VF` is diamond-integral's `vfDimension`. |
| Corollary 4.17 | `corollary_4_17`: `Section4.germ_hom` with `exists_rvCode_paramFree`, `exists_vfCode_paramFree` | proved | Target `Filter.Germ largeP ℝ≥0∞`. |
| Input: henselization | `input_henselization` = `Section4.HenselizationInput` | cited hypothesis | Engler–Prestel 5.2.2, 5.2.5, §3.2. |
| Input: henselian envelope | `input_henselian_envelope` | provided | special-transformations `nativeEnvelope`. |
| Input: saturated extension | `input_saturated_extension` | provided | hilbert-mathlib (`ℵ₁`-saturated). |
| Input: monster models | `input_saturated_homogeneous_extension` | provided | fubini-theorems, from Mathlib. |
| Input: Tonelli | `input_tonelli` | provided | Mathlib `lintegral_prod`. |
| Input: Haar translation | `input_haar_translation` | provided | Section 2 `haar_vadd`. |

## Cited hypotheses

No `axiom` is used. One literature input enters as an explicit hypothesis:

- **Henselization of the pointed base** (`HenselizationInput`, Paper: `input_henselization`): Engler–Prestel, *Valued
  Fields*, Springer 2005, Theorems 5.2.2 and 5.2.5 (the fixed field of the decomposition group is a henselian immediate
  extension) and §3.2 (extensions of a valuation to a normal algebraic extension are conjugate), for `F = ℚ(ϖ)` inside
  `VF(𝕌)`. It is a hypothesis of the setup statements `pointedBase_vf`, `pointedBase_isHenselian`,
  `pointedBase_valueGroup`, `pointedBase_residue` (and of `setup_local`); special-transformations carries the same
  premise ("Immediate henselization").

The existence of saturated, strongly homogeneous elementary extensions (the replacement of `𝕌` after Lemma 4.1) is
not a hypothesis: it is fubini-theorems' `DiamondIntegral.Section5.MonsterModels.exists_saturated_homogeneous_extension`,
proved from Mathlib.

## Deviations and notes

- **Models of `HEN₀`** are pairs `(K, ϖ)` of an `L_RV`-structure and a point; `ℵ₁`-saturation is hilbert-mathlib's
  `SatAt` at `ℵ₁` for the `L_RV(ϖ)`-structure. `HEN₀` is `HEN ∪ {χ_p}`; that its models satisfy `k ≠ 0` in `VF` (needed
  for ACVF-QE's `canonicalHen00`) is proved.
- **"For every `𝕄 ⊨ HEN₀` and every `b ∈ B(𝕄)`"** (Theorems 4.11, 4.13, Corollaries 4.15, 4.16): over the henselian
  realizations, with the objects that the codes define (see "Encodings"). The hypotheses ask that these objects exist
  and satisfy the relation; for a definable family (Definition 4.3) they exist and are unique.
- **Codes.** A form is a finite sum of presentations (the paper: one presentation); the local semantics is total (unique
  value among `RV(L) \ {∞}`, else `∞`). Statements about codes require them to be quantifier-free, as Convention 4.2 does.
- **Lemma 4.6 (3)** asks that the eliminated tuple `m` be sorted (a tuple of a fixed sort, as the paper's `m` is); without
  it the statement is false (a counterexample was found during the work).
- **Lemma 4.7 (3)** is stated for a model `𝕌` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` (needed; the paper's `𝕌` is one); "the formula
  for `g` defines a function `X_b → Y_b`" is `(∃! y, G(b, x, y)) ∧ ∀ y, G(b, x, y) → Y(b, y)`.
- **Definition 4.3.** `∞` is excluded from the values of `f` and of the presentations after uniqueness among all tuples
  of `RV_∞` (so a family defines functions into `RV^k`, `RV`); the VF finiteness clause is over tuples of sort VF.
- **Remark 4.14** is stated for any base `𝕊' ⊆ 𝕄` of the same ambient (`𝕊_ϖ⟨b⟩` for a VF tuple `b` is an instance); the
  remark that `𝕊_ϖ⟨b⟩` need not be a base for RV parameters is prose.
- **Corollary 4.16**: the dimension hypothesis is quantified over the henselian realizations and `b ∈ B(𝕄)`, like the
  other hypotheses of §4.3 (the paper states it in `𝕌` for all `b ∈ B`).
- **Independence of `ev_L`, `vol_L` from the codes** is stated for sets (Convention 4.2, `eventually_holdsAt_iff`); for
  objects it is the case of isomorphic objects in Theorem 4.11 and Corollary 4.15.
- **Corollary 4.15**, the sentence after it ("the weight on the right-hand side is `q_L^{-σ(F_b(x))} |jac F_b(x)|_L` outside the
  trace of a definable set of smaller dimension") is not formalized; the corollary itself and its form for integrals
  (`change_of_variables_integral`, sets in `VF^k`) are.
- **Corollary 4.17** is stated for a `PaperBase` whose base is `𝕊_ϖ = dcl(ϖ)` and is henselian (`hhens`, which
  `pointedBase_isHenselian` gives under the henselization input).
- **Remark 4.14** is stated as two base-change lemmas: codes realizing objects over a base `𝕊' ⊆ 𝕄` of the same ambient
  with congruent classes (resp. the integral identity) realize objects over `𝕄` with the same relation.
- **Namespaces.** The `PointedLocalField` helpers are declared in `Section2.PointedLocalField` (dot notation); everything
  else is in `SpecializingHK.PaperI.Section4`.
