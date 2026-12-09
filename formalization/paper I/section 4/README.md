# Paper I, Section 4 · Local fields

Lean 4 formalization of Section 4 of paper I, [`paper/specializing-hk.tex`](../../../paper/specializing-hk.tex):
§4.1 (local fields as structures, the pointed base `𝕊_ϖ`, Lemma 4.1, the replacement of `𝕌`, Convention 4.2,
Definition 4.3), §4.2 (certificates: Lemma 4.4, Definition 4.5, Lemmas 4.6–4.8) and §4.3 (the specialization maps:
Lemma 4.9, Definition 4.10, Theorem 4.11, Lemma 4.12, Theorem 4.13, Remark 4.14, Corollaries 4.15–4.17).

**Status (2026-12-08).** `lake build` passes with no `sorry`; the axiom audit passes (2368 declarations in
25 modules use only `propext`, `Classical.choice`, `Quot.sound`). Every numbered item 4.1–4.17, the setup of §4.1,
the replacement of `𝕌` and every §4 input of the blueprint has a declaration in `SpecializingHK.PaperI.Section4.Paper`,
formalized in full; the readings and conventions to note are listed under "Deviations and notes".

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
| `Codes`, `Volumes`, `Borel` | Convention 4.2's codes and their total semantics in `L`; Definition 4.10 (`ev_L`, `vol_L`), (4.2), (4.3); Lemma 4.9 and the normal form |
| `Models` | Lemma 4.1, henselian realizations of the models of `HEN₀`, the replacement of `𝕌` |
| `Realize`, `Families`, `Extraction`, `FormulaKit`, `Convention`, `Constructions` | Definition 4.3 (`IsFamily`, `PaperFamily`) and its unique realizing objects over any base (`PaperBase`, in particular `𝕄`); codes realizing objects; extraction of codes; certificate formulas and their transfer to henselian substructures; Convention 4.2; codes of disjoint unions and products |
| `Guards`, `PointedBase` | Lemma 4.8; `𝕊_ϖ` and Lemma 4.7 |
| `EvIsp`, `ResolutionCert`, `ResolutionExists`, `VolEv`, `Jacobian`, `Germs`, `PointedGerms` | Theorem 4.11; Lemma 4.12 (the coded certificate); Theorem 4.13, Remark 4.14, Corollaries 4.15, 4.16 and the Jacobian sentence; Corollary 4.17 (general and from the primitive pointed setting) |
| `Transfer` | Family conditions in one saturated pointed model, VF dimension in one pointed model, and the corresponding specialization statements |
| `Paper` | the statements in the paper's numbering, `SpecializingHK.PaperI.<kind>_4_<n>` |

## Encodings

All encodings of Sections 2 and 3 are used unchanged (their READMEs): the ambient `M ⊨ ACVF`, `PaperBase`, the measured
categories of diamond-integral and Fubini-theorems over `S.toGammaGroundContext.base`, henselian substructures
(`Section3.IsHenselian`), the local-field modules `Section2.Local.*` (`vL`, `RV_∞(L) = RVL L`, `RV(L) = RVLUnit L`,
`vrv`, `qpowQ`, `haarPi` with `μ_L(𝔪_L) = 1`, equation (4.1)).

- **`L_RV(ϖ)`-structures.** An `L_RV(ϖ)`-structure is an `L_RV`-structure `K` (tagged encoding) with a point `ϖ : K`
  (`Section2.Pointed K ϖ`); every `L_RV(ϖ)`-structure is of this form. `Holds ϖ φ s` is `K ⊨ φ(s)`. A tuple with `n`
  coordinates of sort `VF` and `m` of sort `RV` is an assignment of `Fin n ⊕ Fin m` (`IsSorted`).
- **`𝔏`.** A member is Section 2's `PointedLocalField` (`L`, `ϖ_L ∈ 𝔪_L \ 0`); as a structure it is `L.K = VFRV (vL L)`
  with `ϖ ↦ ϖ_L`; `L.RV = RVL L` is `RV_∞(L) = RV(L) ∪ {∞}`, and `RVLUnit L.carrier` is `RV(L) = RV_∞(L) \ {∞}`; points
  of `L^n × RV_∞(L)^m` are assigned by `L.assign`. The helpers `L.K`, `L.pt`, `L.p`, `L.q`, `L.RV`,
  `L.assign`, `L.HoldsAt`, `L.HoldsAt₂`, `L.Models`, `L.rvPt`, `L.rvAssign` are declared in the namespace
  `Section2.PointedLocalField` so that dot notation works. `L` carries the Borel σ-algebra.
- **Theories.** `HEN` = ACVF-QE's `HenselianTheory.hen` (valued-field axioms and the simple-root Hensel scheme) with the
  canonical normalization of the tagged encoding (`canonicalNative`) and `pointAxiom`; `χ_p` = `residueCharZero p`;
  `HEN₀ = HEN ∪ {χ_p}`; `ACVFpt = ACVF(0,0) ∪ canonicalNative ∪ {pointAxiom}` (the paper's `ACVF` is `ACVF(0,0)`).
- **Codes (Convention 4.2).** `RVCode p q k`, `VFCode p q k`: formulas with parameter variables `Fin p ⊕ Fin q` for the
  set, the graph of `f` (RV objects) and the form; a form is a finite sum of presentations `(n_j, τ_j)` (`FormCode`,
  coding `ω = Σ_j (1/n_j) vrv ∘ τ_j`, matching Convention 4.2). Total semantics in `L` ("all the quantities attached to
  `L` are defined regardless"): `PresCode.valueL` returns `(1/n_j) vrv(t_j)` for the unique `t_j ∈ RV(L)`
  (`RVLUnit L.carrier`) assigned by `τ_j` and `∞` otherwise (so `FormCode.valueL` returns `∞` if some presentation fails
  uniqueness in `RV(L)`); `RVCode.fL` (`graphValueL`) returns the unique `s ∈ RV(L)^k` assigned by `f`, and
  `RVCode.weightL` returns `ω(u) + Σ_i vrv(s_i)` or `∞` otherwise. Note that these total evaluators test uniqueness
  among `RV(L)` / `RV(L)^k` (ignoring any `∞` solutions); by contrast, `RVCode.MapsIntoL` (for the lift identity (4.3))
  tests uniqueness among all `RV_∞(L)^k` tuples and requires the unique tuple to lie in `RV(L)^k`.
- **Ambient models and henselian bases.** A `HenRealization` places a model of `HEN₀` as the henselian substructure
  `𝕄 = R.S.base ∋ ϖ` of a saturated, strongly homogeneous canonical model of `ACVF(0,0)` (`exists_henRealization`).
  Its ambient pointed structure models `ACVFpt` (`HenRealization.models_ACVFpt`). The family condition of Definition 4.3
  is checked in one saturated pointed model and transfers to every such ambient. The classes in Theorems 4.11, 4.13
  and Corollary 4.15 are classes of objects over `𝕄` that the codes define (`RVCode.Realizes`, `VFCode.Realizes`).
- **`ev_L`, `vol_L`** take values in `ℝ≥0∞` (`tsum`; lower Lebesgue integral for `haarPi`); `q_L^{-∞} = 0`.
- **Certificates.** Properties of `(L, b)`, `b ∈ L^p × RV_∞(L)^q` (`LocalProperty`); certificates are `L_RV(ϖ)`-formulas
  (`IsCertificate`, `CertifiedAt`). The certificate of Lemma 4.12 is the definition `ResolutionCode.cert`
  (`ResolutionCert.lean`), matching clauses (1)–(4) of the paper's proof: (1) `presCert` (each given presentation
  `τ_l` of `T.form` and the resolution's presentation `τ` define functions `A(K) → RV(K)`) together with
  `formAgreement` (cleared-denominator equality `(1/n) vrv ∘ τ = Σ_l (1/n_l) vrv ∘ τ_l`), with `A_0 = 𝕔(A^τ)` built
  directly into `A0 T`; (2) `regClause` for each regularization step; (3) `centClause`, where `focusExists` and
  `focusAgrees` together assert that the focus `λ_j` defines a function `pr_ĩ((C_j ∩ A_{j-1})(K)) → VF(K)`, plus
  injectivity and image `A_j(K)`; (4) `labelsCert` (`A_{r-1}(x, t) ↔ U(rv(x), t)` before the last regularization,
  equivalent to `A_r(K) = ⋃_{u ∈ U(K)} f(u)^♯(K) × {u}`). The contraction `ResolutionCode.contraction` defines `𝐔_T`
  with `U° = {u ∈ U | u_i ≠ ∞ for i < k}`, `f` the projection onto the first `k` coordinates, and its form given by the
  presentation `(n, π)`, where `π` projects onto `T.tauIndex` (the coordinate coming from `τ`).

## Coverage

Scope is results only: claims made inside proofs do not receive separate paper-facing declarations; they are covered
by the Lean proofs of the results, which sometimes follow other routes.

Status: **proved** (proved here), **definition**, **provided** (a pinned package proves it), **cited hypothesis**.

| Item | Lean name (`SpecializingHK.PaperI.…`) | Status | Notes |
| --- | --- | --- | --- |
| §4.1 setup | `setup_local`, `setup_pointedBase`, `setup_4_1_ratField_valueGroup`, `setup_4_1_ratField_residueEquiv`; `Section4.PointedLocalField.models_HEN`, `models_chi`, `pointedBase_vf`, `pointedBase_isHenselian`, `pointedPaperBase`, `pointedBase_valueGroup`, `pointedBase_valueGroup_eq`, `pointedBase_ambientValueGroup_eq`, `pointedBase_residue`, `pointedBase_residueEquiv`, `pointedBase_residueField`, `ratField_valuation`, `ratField_valueGroup_eq`, `ratField_ambientValueGroup_eq`, `ratField_residueEquiv`, `ratField_rv`, `intPoly_rv`, `rv_aeval_int_eq_leading`, `rv_aeval_rat_eq_leading` | proved | Haar measure and (4.1) from Section 2; for `F = ℚ(ϖ)` itself, the value group is `ℤ vv(ϖ)` (`ratField_valueGroup_eq`, `ratField_ambientValueGroup_eq`) and its residue field is canonically isomorphic to `ℚ` (`ratField_residueEquiv`), without `HenselizationInput`; under `input_henselization`, `𝕊_ϖ` is a `PaperBase` (`pointedPaperBase`), `Γ(𝕊_ϖ) = ℤ vv(ϖ)` as an equality (`pointedBase_valueGroup_eq`, `pointedBase_ambientValueGroup_eq`), its residue field is canonically isomorphic to `ℚ` (`pointedBase_residueEquiv`), and `rv(P(ϖ)) = rv(a_j) rv(ϖ)^j`. |
| Lemma 4.1 | `lemma_4_1`; `Section4.acvfpt_isComplete`, `models_iff_of_ACVFpt`, `exists_henselian_embedding`, `rv_aeval_int_eq_leading`, `intPoly_rv` | proved | (1) via a common embedding of `ℚ(X)` and quantifier elimination (with the leading-term identity `rv(P(ϖ)) = rv(a_j) rv(ϖ)^j` in `rv_aeval_int_eq_leading`, `intPoly_rv`); (2) via special-transformations' `nativeEnvelope`. |
| Replacement of `𝕌` | `setup_replace_U` = `Section4.exists_henRealization_pointed`; `Section4.exists_henRealization`, `exists_henRealization_with_dcl`, `HenRealization.dcl_point_le`, `pointedBase_le_base`, `HenRealization.models_ACVFpt` | proved | Uses fubini-theorems' monster models (`input_saturated_homogeneous_extension`). The base contains `𝕊_ϖ = dcl(ϖ)` and the pointed ambient models `ACVFpt`. |
| Convention 4.2 | `convention_4_2`; codes `Section4.PresCode`, `FormCode`, `RVCode`, `VFCode` | proved | Traces in `𝕄`; independence of the formula for `p_L` large. |
| Definition 4.3 | `definition_4_3` = `Section4.RVCode.IsFamily`; `VFCode.IsFamily`; `definition_4_3_paper` = `RVCode.PaperFamily`; `definition_4_3_vf_paper` = `VFCode.PaperFamily`; `definition_4_3_objects` (`exists_realizes`, `Realizes.class_eq`); `definition_4_3_objects_base` (`exists_realizesIn`, `existsUnique_realizesIn`, `RealizesIn.eq`, `Realizes.eq`) | definition, proved | Parameters in `Γ` are replaced by their pullbacks along `vrv`, so `B ⊆ VF^p × RV_∞^q`. `PaperFamily` bundles `IsFamily` with Convention 4.2's quantifier-free conditions (`B.IsQF`, `IsQF`). Over any `PaperBase` containing `ϖ` and `b ∈ B` (in particular over `𝕄 ⊨ HEN₀` with `b ∈ B(𝕄)`), a family defines a unique realizing object (`existsUnique_realizesIn`, `RealizesIn.eq`, `Realizes.eq`). |
| Transfer of Definition 4.3 | `Section4.RVCode.IsFamily.transfer`, `Section4.VFCode.IsFamily.transfer`, `Section4.RVCode.PaperFamily.transfer`, `Section4.VFCode.PaperFamily.transfer` | proved | Saturation gives a uniform bound on the sorted fibres. The bounded fibre and function conditions transfer by completeness of `ACVFpt`. |
| Lemma 4.4 | `lemma_4_4` = `Section4.compact_cover` | proved | |
| Definition 4.5 | `definition_4_5` = `Section4.IsCertificate`; `definition_4_5_certifiedAt` = `CertifiedAtSorted`; `CertifiedAt` | definition | `CertifiedAtSorted` is certification at a sorted tuple of `𝕄`, as in the paper; `CertifiedAt` allows any assignment, and the lemmas use it at sorted tuples. |
| Lemma 4.6 | `lemma_4_6` (1)–(4) | proved | (3): the tuple `m` is sorted. |
| Lemma 4.7 | `lemma_4_7`, `lemma_4_7_residue`, `lemma_4_7_graph`; `Section4.base_spec_1`, `_1_local`, `_1_indep`, `base_spec_2`, `base_spec_2_residue`, `base_spec_3`, `base_spec_3_graph`, `LocalGerm` | proved | `(∏_L L)/𝔉` is `LocalGerm`; `base_spec_2` includes `a_L ≠ 0` in the valuation clause and the residue-field form `a_L ∈ 𝒪[L]`, `residue(a_L) = (r : 𝓀[L])` for `p_L` large (the cutoff also makes `r.den` a unit in the residue field) (`base_spec_2_residue`); `base_spec_3_graph` also transfers `G(b, x, y) → X(b, x) ∧ Y(b, y)`. |
| Before Lemma 4.8 (bijection certificates) | `remark_4_certificates_bijection` = `Section4.coded_bijection_base` | proved | A quantifier-free graph formula with parameters in a henselian base `R.S.base` defining a bijection `X → Y` in `R.M` defines a bijection between the traces on `R.base`, and every quantifier-free condition `ψ(x, y)` holding on the graph in `R.M` holds on the pairs in `R.base`. |
| Lemma 4.8 | `lemma_4_8` (1), (2) | proved | (2) in an `ℵ₁`-saturated model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`. |
| Lemma 4.9 | `lemma_4_9`; `Section4.borel`, `qf_normalForm` | proved | Stated for every `t ∈ RV_∞(L)^m` (Lean: `t : Fin m → L.RV`, including `∞`); the normal form (VF variables only through `rv(P(ϖ, x))`) holds in every valued field. |
| Definition 4.10 | `definition_4_10`, `definition_4_10_posR_series`, `definition_4_10_laws`, `definition_4_10_borel`; `Section4.RVCode.evL`, `VFCode.volL`, `evL_one`, `evL_posR_series`, `tsum_posR_eq_one`, `evL_posR`, `volL_lift`, `evL_eq_of_equiv`, `evL_eq_add_mul`, `evL_sum`, `evL_prod`, `volL_sum`, `volL_prod`, `measurable_formL`, `measurable_qpow_formL` | proved | (4.2) (including `ev_L(𝐑) = Σ_{j ≥ 1} (q_L - 1) q_L^{-j}`), (4.3); Borel measurability of both `x ↦ ω(x, t)` (into `ℚ ∪ {∞}`) and `x ↦ q_L^{-ω(x, t)}` (`definition_4_10_borel`); additivity and multiplicativity of `ev_L` and `vol_L` (Tonelli) for the codes of disjoint unions and products (`RVCode.sum`, `prod`, `VFCode.sum`, `prod`). |
| Theorem 4.11 | `theorem_4_11` = `Section4.ev_isp`; `ev_isp_certifiedAt`; `theorem_4_11_ambient_families` = `Section4.ev_isp_of_ambient_families` | proved | Family conditions in one saturated pointed model. The congruence modulo `μI_sp` is over each henselian base. |
| Lemma 4.12 | `lemma_4_12`; `Section4.special_cert`, `ResolutionCode`, `ResolutionCode.cert`, `ResolutionCode.contraction`, `volume_eq`, `volL_eq_evL`, `downward_cert`, `exists_resolutionCode` | proved | The certificate is the definition `ResolutionCode.cert` (`presCert`, `formAgreement`, `regClause`, `centClause`, `labelsCert`), matching clauses (1)–(4) of the paper's proof, with `ResolutionCode.contraction` presenting the form of `𝐔_T` by `(n, π)`; `volume_eq` is the computation for a general weight of the RV coordinates `(t, τ)`. |
| Theorem 4.13 | `theorem_4_13` = `Section4.vol_ev`; `theorem_4_13_ambient_families` = `Section4.vol_ev_of_ambient_families` | proved | Family conditions in one saturated pointed model. The integral class identity is over each henselian base. |
| Remark 4.14 | `remark_4_14` (RV and VF versions) | proved | Base change from a base `𝕊' ⊆ 𝕄` of the same ambient. |
| Corollary 4.15 | `corollary_4_15`, `corollary_4_15_integral`; `Section4.change_of_variables`, `change_of_variables_integral`, `change_of_variables_integral_no_rv`; `corollary_4_15_ambient_families` = `Section4.change_of_variables_of_ambient_families` | proved | Family conditions in one saturated pointed model. The measured VF class equality is over each henselian base. The general integral formula sums over the RV labels on each side. |
| Sentence after Corollary 4.15 | `corollary_4_15_jacobian_single_model` = `Section4.change_of_variables_jacobian_single_model`, `corollary_4_15_jacobian` = `Section4.change_of_variables_jacobian`, `corollary_4_15_jacobian_weight_ae` = `Section4.change_of_variables_jacobian_weight_ae`; `JacobianCode.PointwiseM`, `JacobianCode.Realizes`, `JacobianCode.PointwiseL`, `JacobianCode.mapL`, `JacobianCode.jacobianL` | proved | The single-model form (`change_of_variables_jacobian_single_model`) takes the paper's hypotheses in one model (`M ⊨ ACVFpt`); `change_of_variables_jacobian` is the form with data in every realization (where the ambient Jacobian is the VF determinant of the essential bijection). Locally the codes give unique map and nonzero Jacobian values satisfying (2.1) off the exceptional set, each exceptional VF fibre has measure zero, and `change_of_variables_jacobian_weight_ae` deduces the almost-everywhere weight identity `q_L^{-ω(x, t)} = q_L^{-σ(F_b(x, t))} · q_L^{-v(J_b(x, t))}` on each fibre `(A_b)_t(L)` using the coded values. |
| Corollary 4.16 | `corollary_4_16` = `Section4.null_sets`; `corollary_4_16_single_model` = `Section4.null_sets_single_model`; `Section4.vfDimension_lt_transfer` | proved | The dimension hypothesis is checked in one pointed model. Full `vfDimension` means that some RV fibre contains an open VF polydisc. For zero VF coordinates, dimension below zero means emptiness. |
| Corollary 4.17 | `corollary_4_17` (`Section4.germ_hom`, `exists_rvCode_paramFree`, `exists_vfCode_paramFree`), `corollary_4_17_pointed'` = `Section4.germ_hom_pointed'` (wrapper around `corollary_4_17_pointed` = `Section4.germ_hom_pointed`) | proved | Target `Filter.Germ largeP ℝ≥0∞`; `corollary_4_17_pointed'` starts from the primitive pointed setting and `input_henselization` alone via `pointedPaperBase`, deriving `[CharZero (VF M)]`, the `Valued` instance and `hv` from `M ⊨ ACVF(0,0)`, while `corollary_4_17` keeps the general form taking a `PaperBase`. |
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
  `pointedPaperBase`, `pointedBase_valueGroup`, `pointedBase_valueGroup_eq`, `pointedBase_residue`,
  `pointedBase_residueEquiv` (and of `setup_local`, `setup_pointedBase`, `corollary_4_17_pointed`,
  `corollary_4_17_pointed'`);
  special-transformations carries the same premise ("Immediate henselization").

The existence of saturated, strongly homogeneous elementary extensions (the replacement of `𝕌` after Lemma 4.1) is
not a hypothesis: it is fubini-theorems' `DiamondIntegral.Section5.MonsterModels.exists_saturated_homogeneous_extension`,
proved from Mathlib.

## Deviations and notes

- **Models of `HEN₀`** are pairs `(K, ϖ)` of an `L_RV`-structure and a point; `ℵ₁`-saturation is hilbert-mathlib's
  `SatAt` at `ℵ₁` for the `L_RV(ϖ)`-structure. `HEN₀` is `HEN ∪ {χ_p}`; that its models satisfy `k ≠ 0` in `VF` (needed
  for ACVF-QE's `canonicalHen00`) is proved.
- **Class relations over henselian bases.** Theorem 4.11's RV congruence, Theorem 4.13's integral identity and
  Corollary 4.15's VF class equality still range over the henselian realizations, as in the paper. Completeness
  transfers existential witness formulas between pointed ACVF models. Their witnesses can require parameters
  outside `𝕄`. For a unit `b`, the RV roots of `t² = rv(b)` are in bijection with `{1, −1}` in the
  ambient model after naming a root. Over `ℚ((t))` with `b = 2`, the traces have cardinalities zero and two.
- **Codes (Convention 4.2).** A form is a finite sum of presentations `(n_j, τ_j)` (`FormCode`), and the total local
  semantics (`PresCode.valueL`, `FormCode.valueL`, `RVCode.fL`, `RVCode.weightL`, returning `∞` when uniqueness in
  `RV(L)` / `RV(L)^k` fails) matches Convention 4.2. Statements about codes require them to be quantifier-free, as
  Convention 4.2 does.
- **Disjoint-union tags (`RVCode.sum`, `VFCode.sum`, `Constructions.lean`).** Convention 4.2 forms disjoint unions using
  tags in `RV` that are distinct in every `L ∈ 𝔏` (for instance `1, rv(ϖ), rv(ϖ)², …`), after padding with `1` to a
  common number of RV coordinates. Lean's binary `RVCode.sum` and `VFCode.sum` instead concatenate the two RV coordinate
  blocks (`m₁ + m₂ + 1` RV coordinates, padding the unused summand's block with `1`) and tag the two summands in the
  final coordinate with `1` (`PtTerm.rvOne`) and `∞` (`PtTerm.rvZero`) — elements of `RV_∞` that are likewise distinct
  in every `L ∈ 𝔏`. Products and disjoint unions combine the presentations and `f` as in Convention 4.2 (concatenating
  presentations, and extending each summand's presentations by `1` on the other summand), so `ev_L` and `vol_L` are
  additive on `sum` and multiplicative on `prod` in every `L ∈ 𝔏`.
- **Lemma 4.6 (3)** asks that the eliminated tuple `m` be sorted (a tuple of a fixed sort, as the paper's `m` is); without
  it the statement is false (a counterexample was found during the work).
- **Lemma 4.7 (3)** is stated for a model `𝕌` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` (needed; the paper's `𝕌` is one);
  `base_spec_3` transfers `(∃! y, G(b, x, y)) ∧ ∀ y, G(b, x, y) → Y(b, y)` for `x ∈ X_b`, and the companion
  `base_spec_3_graph` (`lemma_4_7_graph`) also transfers `G(b, x, y) → X(b, x) ∧ Y(b, y)` so that `G` defines
  the graph of a function `X_b(L) → Y_b(L)`.
- **Definition 4.3.** Parameters in `Γ` are replaced by their pullbacks along `vrv`, so `B ⊆ VF^p × RV_∞^q` (as the
  paper's Definition 4.3 states). `∞` is excluded from the values of `f` and of the presentations after uniqueness among
  all tuples of `RV_∞` (so a family defines functions into `RV^k`, `RV`); the finiteness clauses are guarded by sorts
  (`iRV` for RV families, `iVF` for VF families). `IsFamily` states the semantic fibrewise conditions without `IsQF`;
  `PaperFamily` bundles `IsFamily` with Convention 4.2's `B.IsQF` and `IsQF`. Over any `PaperBase` containing `ϖ` and
  `b ∈ B`, a family defines a unique object (`existsUnique_realizesIn`, `RealizesIn.eq`).
- **Remark 4.14** is stated as two base-change lemmas (`remark_4_14_rv`, `remark_4_14_vf`): codes realizing objects over
  any base `𝕊' ⊆ 𝕄` of the same ambient (`𝕊_ϖ⟨b⟩` for a VF tuple `b` is an instance, by `notation_2_1_dcl_isBase`) with
  congruent classes (resp. the integral identity) realize objects over `𝕄` with the same relation.
- **Independence of `ev_L`, `vol_L` from the codes** is stated for sets (Convention 4.2, `eventually_holdsAt_iff`); for
  objects it is the case of isomorphic objects in Theorem 4.11 and Corollary 4.15.
- **Corollary 4.17**: `corollary_4_17` (`germ_hom`) is the general form taking a `PaperBase` whose base is
  `𝕊_ϖ = dcl(ϖ)` and is henselian; `corollary_4_17_pointed'` (`germ_hom_pointed'`, wrapping `corollary_4_17_pointed`
  = `germ_hom_pointed`) constructs that `PaperBase` (`pointedPaperBase`) from the primitive pointed setting and the
  Engler–Prestel henselization input alone, deriving `[CharZero (VF M)]`, the `Valued` instance and `hv`.
- **Namespaces.** The `PointedLocalField` helpers are declared in `Section2.PointedLocalField` (dot notation); everything
  else is in `SpecializingHK.PaperI.Section4`.
