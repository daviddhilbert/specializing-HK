# Paper I, Section 6 · Number-field bases

Lean 4 formalization of Section 6 of paper I, [`paper/specializing-hk.tex`](../../../paper/specializing-hk.tex):
the number-field setting (`E = ℚ(ϑ)`, `P`, `𝕊_{E,ϖ}`, `𝔏_E`, `𝔉_E`), Lemma 6.1, the `B_C` correspondence, Lemma 6.2,
Theorem 6.3 and the sentences after it, Corollary 6.4, and the uniformity remark of the Introduction after Theorem A.

**Status (2026-12-08).** `lake build` passes with no `sorry`; the axiom audit passes (1,189 declarations in 20 modules
use only `propext`, `Classical.choice`, `Quot.sound`). Every statement of Section 6 (the setting, Lemma 6.1, the `B_C`
correspondence, Lemma 6.2, Theorem 6.3 and the sentences after it, Corollary 6.4) and the Introduction's sentence on
uniformity in `ϖ_L` has a declaration in `SpecializingHK.PaperI.Section6.Paper`, formalized in full, the last
sentence of Theorem 6.3 at the fixed root of the fixed model `𝕌` as in the paper; the readings to note are listed
under "Deviations and notes". This section adds no new literature input: Lemma 6.1(3) and Corollary 6.4
use the same Engler–Prestel henselization hypothesis as Section 4 (`HenselizationInputFor`), applied at `E(ϖ)`.

## Building

```
lake build
```

in this folder (Lean 4.35.0). The package requires [`../section 5`](<../section 5>) by path (and through it
[`../section 4`](<../section 4>), [`../section 3`](<../section 3>) and [`../section 2`](<../section 2>)) and inherits
their pins (those of Fourier-ACVF v1.1.1, commit `c3afe73`; see [`../README.md`](../README.md)). `lake-manifest.json`
is Section 5's manifest with every git package marked inherited, a path entry for Section 5 and inherited path entries
for Sections 4, 3 and 2. `.lake/packages` must be an APFS clone of Section 5's:
`bash ci/seed-lake-packages.sh "formalization/paper I/section 6" unused` from the repository root. Do not run
`lake update` or `lake exe cache get`. The axiom audit is
`python3 ci/axiom_audit.py "formalization/paper I/section 6"` from the repository root.

To compile a single file, use `lake lean <file>`, not `lake env lean <file>` (Sections 2–6 share the module root
`SpecializingHK`; see Section 4's README).

| Module (`SpecializingHK.PaperI.Section6.…`) | Content |
| --- | --- |
| `Syntax` | `PrimitivePolynomial`, polynomial term compiler `intPolyTerm`, quantifier-free root formula `rootFormula`, unary root predicate `IsRootAt`, parameter convention `Params`, `pack`, and the family base `B_C` (`familyBaseE`, `familyBaseE_isQF`, `holds_familyBaseE_pack_iff`) |
| `LocalFields` | `RootedLocalField` (`𝔏_E`), cutoff filter `largePE` (`𝔉_E`), `eventually_largePE_iff`, fibre equivalence `rootedLocalFieldFiberEquiv`, local `B_C` correspondence (`holdsAt_familyBaseE_iff`), number field `PrimitivePolynomial.NumberField`, characteristic-zero roots ↔ embeddings (`rootsEquivAlgHom`), generator bridge (`equivOfGenerator`), and `P` from a generator (`ofMinpoly`, `equivOfMinpoly`) |
| `Properness` | Schur's theorem (`exists_prime_dvd_eval`), integer Bézout and `p`-adic roots via Hensel's lemma (`exists_padic_root`), pointed `ℚ_[p]` (`padicPointed`), and roots in pointed `ℚ_[p]` of arbitrarily large residue characteristic (`exists_padicPointed_root_of_irreducible`) |
| `RootedFilter` | `exists_rootedLocalField_gt` (`𝔏_E` has members of arbitrarily large residue characteristic) and `largePE_neBot` (`𝔉_E` is proper) |
| `Models` | Semantic roots `IsVFRoot`, common `RatFunc` embedding (`exists_ratFunc_embedding_root`), Lemma 6.1(1) (semantic completeness `holds_iff_of_root`, theory-level completeness `isComplete_of_rootAxiom`, henselian embedding `exists_henselian_embedding_root`, ambient replacement `exists_henRealization_root`, `exists_henRealization_root_with_dcl`), and Lemma 6.1(2) (`root_conjugate`) |
| `RootBridge` | `isRootAt_iff_isVFRoot` (syntactic `IsRootAt` and semantic `IsVFRoot` agree in any model of the valued-field core), the sentence `rootAxiom P`, the theories `ACVFptRoot P` and `HEN0E P` (`HEN_{0,E}`), their models, theory-level completeness `acvfptRoot_isComplete`, and the embedding of models of `HEN0E P` (`exists_henselian_embedding_HEN0E`) |
| `FamiliesBC` | Definable families over `C` at a fixed root (`IsRVFamilyAtRoot`, `IsVFFamilyAtRoot`, `Paper…` forms), root-guarded codes (`guardRootRV`, `guardRootVF`), and the `B_C` correspondence of families (`isFamily_familyBaseE`, `paperFamily_familyBaseE`, VF versions, `…_iff`, converses) |
| `Base` | `rootField` (`ℚ(ϑ)`), `rootRatField` (`E(ϖ)`), `rootBase` (`𝕊_{E,ϖ}`), `rootPaperBase`, and Lemma 6.1(3) (`rootBase_vf`, `rootBase_isHenselian`, `rootBase_valueGroup_eq`, `rootPaperBase_valueSubgroup`, `rootBase_residueEquiv`, `rootBase_residueField`, `lemma_6_1_3`) |
| `Elements` | Dependent germ ring `LocalGermE`, local root-dependent evaluation `localValueE`, and Lemma 6.2 (`root_base_spec_1`, `_1_local`, `_1_indep`, `_2`, `_2_residue`, `_2_residue_of_equiv`, `PrimitivePolynomial.exists_intPoly_div`, `root_base_spec_3`, `_3_graph`, `lemma_6_2`, and the forms without a separate canonical-structure hypothesis `root_base_spec_1'`, `_2'`, `lemma_6_2'`) |
| `Families` | `EventuallyOnRoots`, `OnRootFibres`, `onRootFibres_realization_iff`, Theorem 6.3(1)–(4) (`theorem_6_3_1`–`_4`, `_4_allRoots`), Jacobian sentence (`theorem_6_3_jacobian`, `_single_model`, `_single_model_allRoots`, `_weight_ae`), and relations over smaller bases (`OnRootFibresOverBases`, `theorem_6_3_1_over_bases`–`_3_over_bases`, `hypotheses_6_3_{1,2,3}_of_over_bases`, `rootParamBase`, `rootParamPaperBase`, `generatedPaperBase`, `onRootFibresOverBases_of_isBase`, `onRootFibresOverBases_of_vf`) |
| `Germs` | `tupleMatching_root`, `rootBase_eq_generatedBase`, `exists_rvCode_root`, `exists_vfCode_root`, and Corollary 6.4's Corollary 4.17 part (`germ_hom_root`, `corollary_6_4_germ`) |
| `Rings` | Corollary 6.4's Corollary 5.4 part (`bdd_ring_hom_root`, `corollary_6_4_bdd`), Corollary 5.7 part (`diamond_spec_root`, `corollary_6_4_diamond`, `diamond_spec_measured_root`, `corollary_6_4_diamond_measured`), and the bundled Corollary 6.4 (`corollary_6_4`) |
| `FixedRootAmbient` | The fixed model `𝕌` (`PointedAmbient`: one canonical `κ`-saturated, strongly `κ`-homogeneous model of `ACVF(0,0)` with `ϖ ∈ 𝔪 \ 0`; from a realization by `HenRealization.toPointedAmbient`, or from model data by `PointedAmbient.ofModel00`), `𝕊_{E,ϖ}⟨c⟩ = dcl(ϖ, ϑ, c)` in it (`ambientParamBase`, `ambientParamPaperBase`, `ambientGeneratedPaperBase` for `C ⊆ VF^r`), equality of complete types across ambients (`SamePointedType`), and realization in `𝕌` of the type of a realization's tuple over a root (`exists_param_samePointedType`, `exists_param_samePointedType_of_holds`) |
| `FixedRootLift` | First-order validity of codes (`rvObjectValid`, `vfObjectValid`; uniform fibre bounds by saturation), objects realized by valid codes in any ambient (`rvCode_realizes_of_samePointedType`, `vfCode_realizes_of_samePointedType`), and the reduction of the relations of (1) and (2) to equality of measured VF classes through the lift `𝕃` (`realizesIn_lift`, `fixedSpecialCongruence_iff_lift_vfClass_eq`, `positiveIntegral_eq_iff_lift_vfClass_eq`, `vfSemiringClass_eq_iff_vfClass_eq`) |
| `FixedRootWeight` | Quantifier-free definitions over `dcl(ϖ, a)` in the parameters `a` alone (`exists_qfFormula_of_gammaGroundDefSet`), coded definable bijections (`isMixedBijectionFormula`, `holds_isMixedBijectionFormula_of_bijection`, `exists_bijection_of_isMixedBijectionFormula`), and the coded volume-form law (`formWeightSpec`, `holds_formWeightSpec_iff`) |
| `FixedRootDerivative` | First-order derivative of a coded map at a point (`mixedDerivativeFormula`, `holds_mixedDerivativeFormula_iff`), determinant term (`matrixDetTerm`), and smooth representatives of measured VF isomorphisms on sets of small complement (`exists_smooth_essential_representative`) |
| `FixedRootTransfer` | Codes of measured VF isomorphisms (`zeroVFIsoFormula` in degree `0`, `posVFIsoFormula` in positive degree), both directions, and the transfer of measured VF class equality between ambients of the same type (`transfer_measuredVFClass_eq`) |
| `FixedRoot` | The last sentence of Theorem 6.3 at the fixed root: `hypotheses_6_3_{1,2,3}_of_fixed_root`, `theorem_6_3_{1,2,3}_fixed_root`, and the `_vf` forms for `C ⊆ VF^r` |
| `Paper` | the paper-facing statements in `SpecializingHK.PaperI` |

## Encodings

All encodings of Sections 2–5 are used unchanged (their READMEs). In addition:

- **Number field and polynomial** (`PrimitivePolynomial`): `D.P : Polynomial ℤ` is primitive with positive leading
  coefficient and irreducible over `ℚ`; `D.NumberField = AdjoinRoot (D.P.map (Int.castRingHom ℚ))` models `E = ℚ(ϑ)`,
  with `D.equivOfGenerator` identifying any `ℚ(θ)` whose minimal polynomial is associated to `D.P` over `ℚ`.
- **Root as VF parameter 0**: formulas and codes over `𝕊_{E,ϖ}` with `p` VF parameters and `q` RV parameters are
  `L_RV(ϖ)`-formulas and codes of arity `Params (p + 1) q = Fin (p + 1) ⊕ Fin q` with the root in VF coordinate `0`
  (`pack`, `familyBaseE`). No separate code language for `L_RV(ϖ, ϑ)` is needed (for theory-level completeness in
  Lemma 6.1(1), `LRVptRoot = LRVpt[[Unit]]` adjoins the constant symbol `ϑ`).
- **`𝔏_E` and `𝔉_E`**: `RootedLocalField P` extends `PointedLocalField` by a root `theta` of `P`; `largePE P` is the
  comap of `Section4.largeP` along `toPointedLocalField`.
- **Number-field base `𝕊_{E,ϖ}`**: `rootBase hc ϖ θ = definableClosureSubstructure hc {ϖ, θ}` and `rootPaperBase`
  package `𝕊_{E,ϖ}` as a `PaperBase` via `Section3.PaperBase.ofHenselian`.

## Coverage

Scope: results only. Every statement of the paper's Section 6 (numbered items and claims made as results in the running
text) and the Introduction's uniformity remark has a declaration in `SpecializingHK.PaperI.Section6.Paper`; claims made
inside proofs do not receive separate declarations and are covered by the Lean proofs of the results.

Status: **proved** (proved here), **definition**, **cited hypothesis**.

| Item | Lean name (`SpecializingHK.PaperI.…`) | Status | Notes |
| --- | --- | --- | --- |
| Introduction (after Theorem A: `N` serves all `ϖ_L`) | `intro_uniform_in_point` = `Section4.eventually_largeP_iff` | proved | The quantifier order `∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → …` in all Section 4 family theorems and in `Filter.Germ largeP` via `eventually_largeP_iff` makes one cutoff `N` serve every choice of `ϖ_L ∈ 𝔪_L \ 0` simultaneously. |
| §6, setting (`E`, `P`, `𝕊_{E,ϖ}`, `𝔏_E`, `𝔉_E`, properness, char-0 roots ↔ embeddings) | `setup_6_primitivePolynomial`, `setup_6_ofMinpoly`, `setup_6_ofMinpoly_spec`, `setup_6_equivOfMinpoly`, `setup_6_numberField`, `setup_6_equivOfGenerator`, `setup_6_rootBase`, `setup_6_rootField_le_rootBase`, `setup_6_rootAxiom`, `setup_6_HEN0E`, `setup_6_models_HEN0E_iff`, `setup_6_rootPaperBase`, `setup_6_rootedLocalField`, `setup_6_largePE`, `setup_6_exists_rootedLocalField_gt`, `setup_6_largePE_neBot`, `setup_6_rootsEquivAlgHom`, `setup_6_rootsEquivAlgHom_apply_gen` | definition, proved | `setup_6_ofMinpoly` builds `P` from a generator `ϑ` (the primitive multiple of its minimal polynomial with positive leading coefficient, unique); `setup_6_rootField_le_rootBase` is `E ⊆ 𝕊_{E,ϖ}`; `setup_6_HEN0E` is `HEN₀ ∪ {P(ϑ) = 0}` in `L_RV(ϖ, ϑ)`; `setup_6_rootsEquivAlgHom` identifies roots of `D.P` in any characteristic-zero field with `D.NumberField →ₐ[ℚ] K`; `setup_6_exists_rootedLocalField_gt` and `setup_6_largePE_neBot` prove that `𝔏_E` has members of arbitrarily large residue characteristic and `𝔉_E` is proper (via Schur's theorem and Hensel's lemma in `ℚ_p`). |
| Lemma 6.1 | `lemma_6_1`, `lemma_6_1_1` (`lemma_6_1_1_semantic`, `lemma_6_1_1_complete`, `lemma_6_1_1_embedding`, `lemma_6_1_1_embedding_HEN0E`, `lemma_6_1_1_realization`), `lemma_6_1_2`, `lemma_6_1_3` (`lemma_6_1_3_valueSubgroup`, `lemma_6_1_3_residueEquiv`) | proved | (1) is proved both semantically (`holds_iff_of_root`) and as completeness of the theory `ACVFptRoot D.P = ACVF ∪ {ϖ ∈ 𝔪 \ 0, P(ϑ) = 0}` in `L_RV(ϖ, ϑ)` (`acvfptRoot_isComplete`), with the henselian embedding of models of `HEN0E P` and `HenRealization` ambient replacement; (2) is root conjugacy over `ϖ` (`root_conjugate`); (3) identifies `VF(𝕊_{E,ϖ}) = E(ϖ)^h`, `Γ(𝕊_{E,ϖ}) = ℤ vv(ϖ)`, and `E ≃+* k(𝕊_{E,ϖ})` under `input_henselization_for (rootRatField ϖ θ)`. |
| Input: henselization of `E(ϖ)` | `input_henselization_for` = `Section4.HenselizationInputFor` | cited hypothesis | Engler–Prestel, *Valued Fields*, Theorems 5.2.2, 5.2.5 and §3.2, applied at `E(ϖ) = rootRatField ϖ θ`; explicit hypothesis, not an `axiom`. |
| §6, `B_C` paragraph | `setup_6_familyBaseE`, `setup_6_holds_familyBaseE_pack_iff`, `setup_6_holdsAt_familyBaseE_iff`, `setup_6_rootedLocalFieldFiberEquiv`, `setup_6_BC_correspondence`, `setup_6_BC_families` | definition, proved | `B_C = {(y, z) | P(y) = 0 ∧ φ_C(y, z)}` is quantifier-free; points of `B_C` in `𝕄 ⊨ HEN₀` and in `L ∈ 𝔏` correspond to roots paired with points of `C`, and fibres over `L ∈ 𝔏` of `toPointedLocalField` correspond to roots of `P` in `L`; a definable family over `C` at the fixed root becomes, with its domain guarded by `P(y) = 0`, a definable family over `B_C` (`IsFamily`/`PaperFamily` of Definition 4.3), by root-type transfer, and conversely (`setup_6_BC_families`). |
| Lemma 6.2 | `lemma_6_2`, `lemma_6_2'`, `lemma_6_2_localGerm`, `lemma_6_2_1`, `lemma_6_2_1'`, `lemma_6_2_2`, `lemma_6_2_2'`, `lemma_6_2_residue`, `lemma_6_2_residue_of_equiv`, `lemma_6_2_3`, `lemma_6_2_graph` | definition, proved | Unique quantifier-free definitions over `HEN_{0,E}` and `𝔏_E`, independence of defining formula, injective ring map `VF(𝕊_{E,ϖ}) →+* LocalGermE D.P`, valuation preservation, residue presentations `g(ϑ)/d` and specialization to `g(ϑ_L)/d`, and definable family function/graph transfer from the fixed root `ϑ`; the primed forms derive the canonical structure from `𝕌 ⊨ ACVF ∪ {ϖ ∈ 𝔪 \ 0}`. |
| Theorem 6.3 (1)–(4) | `theorem_6_3`, `theorem_6_3_1`, `theorem_6_3_2`, `theorem_6_3_3`, `theorem_6_3_4`, `theorem_6_3_4_allRoots` | proved | (1)–(3) transfer Section 4's Theorems 4.11, 4.13 and Corollary 4.15 via `B_C` over henselian realizations with a root in the base (taking measured VF class equality in (3)); (4) moves the fixed-root VF-dimension bound to every root by root-type transfer. |
| Theorem 6.3 (first sentence after (1)–(4): Jacobian) | `theorem_6_3_jacobian`, `theorem_6_3_jacobian_single_model`, `theorem_6_3_jacobian_single_model_allRoots`, `theorem_6_3_jacobian_weight_ae` | proved | Both the realization form and the fixed-root single-model form (transferred to all roots by root-type transfer), together with the almost-everywhere local weight identity. |
| Theorem 6.3 (last sentence: smaller bases) | `theorem_6_3_hypotheses_of_fixed_root` (`theorem_6_3_{1,2,3}_hypotheses_of_fixed_root`), `theorem_6_3_hypotheses_of_fixed_root_vf`, `theorem_6_3_fixed_root`, `theorem_6_3_fixedModel`, `theorem_6_3_fixedRootBase`; per realization: `theorem_6_3_hypotheses_of_over_bases`, `theorem_6_3_over_bases`, `theorem_6_3_1_over_bases`, `theorem_6_3_2_over_bases`, `theorem_6_3_3_over_bases`, `theorem_6_3_over_bases_vf`, `theorem_6_3_over_bases_of_isBase` | proved | **At the fixed root, as in the paper:** in one saturated, strongly homogeneous pointed model `𝕌` (`PointedAmbient`) with a fixed root `ϑ` of `P`, if `𝕊_{E,ϖ}⟨c⟩ = dcl(ϖ, ϑ, c)` is a base for every `c ∈ C(𝕌)` and the relation of (1), (2) or (3) holds over it, then the hypothesis of (1), (2) or (3) holds in every henselian realization at every root (`theorem_6_3_hypotheses_of_fixed_root`); for `C ⊆ VF^r` the bases need no hypothesis (`_vf`); `theorem_6_3_fixed_root` composes these with (1)–(3). **Per realization, as Section 4's Remark 4.14:** relations over a smaller base inside `R.S.base` give the hypotheses (`theorem_6_3_hypotheses_of_over_bases`); `𝕊_ϖ⟨y, c⟩` is such a base when it is a base (`theorem_6_3_over_bases_of_isBase`), in particular when `C ⊆ VF^r` (`theorem_6_3_over_bases_vf`). See the notes for the route. |
| Paragraph after Theorem 6.3 (`N` serves all of `𝔏_E`) | `theorem_6_3_eventuallyOnRoots`, `theorem_6_3_uniform_in_root` | definition, proved | `EventuallyOnRoots` and `eventually_largePE_iff` place `∃ N : ℕ` outside `∀ T : RootedLocalField P, N < T.toPointedLocalField.p → …`, so one `N` serves every choice of `ϖ_L` and root `ϑ_L` (in characteristic zero, every embedding `E → L`). |
| Corollary 6.4 | `corollary_6_4`, `corollary_6_4_germ`, `corollary_6_4_bdd`, `corollary_6_4_diamond`, `corollary_6_4_diamond_measured` | proved | Over `𝕊_{E,ϖ}` (`rootPaperBase`), the Corollary 4.17 semiring homomorphisms `ev`, `vol` (`vol = ev ∘ ∫₊^μ`), the Corollary 5.4 ring homomorphism `vol` (`[(𝔪, 0)] ↦ 1`, unique localization extension, nontrivial degree-zero component via `largePE_neBot`), and the Corollary 5.7 ring homomorphisms `vol^◇`, `ev^db` (`vol^◇ = ev^db ∘ ∫^◇`, in both strict-chart and original-coordinate measured forms), with quantifier-free coding in the single VF parameter `ϑ`. |

## Cited hypotheses

No `axiom` is used and no new literature input enters beyond Section 4's Engler–Prestel henselization hypothesis:
Lemma 6.1(3), the base `setup_6_rootPaperBase`, `lemma_6_2_residue_of_equiv`, and Corollary 6.4 take
`HenselizationInputFor (rootRatField ϖ θ)`
(Engler–Prestel, *Valued Fields*, Theorems 5.2.2, 5.2.5 and §3.2) as an explicit hypothesis, the same structure as
Section 4's `HenselizationInput` instantiated at `E(ϖ)` instead of `ℚ(ϖ)`.

## Deviations and notes

- **Results-only scope.** Only the paper's stated results and running-text claims receive paper-facing declarations;
  claims made inside proofs are not given separate declarations and are covered by the Lean proofs of the results.
- **Second paragraph of the Introduction after Theorem A** ("In §6 the base is enlarged by a number field …"). It has
  no `intro_*` declaration of its own: it summarizes Theorem 6.3 and Corollary 6.4, which formalize it (with the
  characteristic-zero identification of roots with embeddings `setup_6_rootsEquivAlgHom`, and the uniformity of the
  bound in the root `theorem_6_3_uniform_in_root`). Only the first paragraph after Theorem A, on the choice of `ϖ_L`,
  has its own declaration (`intro_uniform_in_point`).
- **Root as VF parameter `0` and `B_C`.** Rather than duplicating the Section 4 code machinery in an expanded language
  `L_RV(ϖ, ϑ)`, the root is placed in VF parameter coordinate `0` of `L_RV(ϖ)` (`Params (p + 1) q`), and families over
  a definable set `C` over `𝕊_{E,ϖ}` are treated directly as families over `B_C = familyBaseE D.P C` over `𝕊_ϖ`.
- **Root guard in the `B_C` encoding.** Definition 4.3 asks the domain of a family over `B_C` to lie over `B_C`, but a
  code given at the fixed root `ϑ` need not constrain VF parameter `0` at other values. So `setup_6_BC_families` guards
  the domain with the root formula: `guardRootRV` and `guardRootVF` (`FamiliesBC.lean`) conjoin `rootFormula P` to
  `dom`, so that `dom` projects into `B_C` away from the roots of `P`. The guard does not change the local evaluations
  on rooted local fields (`guardRootRV_evL`, `guardRootVF_volL`).
- **Henselian realizations with a root.** As in Section 4, hypotheses "for every `𝕄 ⊨ HEN_{0,E}` and every
  `c ∈ C(𝕄)`" in Theorem 6.3(1)–(3) and `theorem_6_3_jacobian` are read over henselian realizations (`HenRealization`)
  equipped with a root of `P` in the base (`OnRootFibres`); Lemma 6.1(1) (`exists_henRealization_root`) shows that every
  model of `HEN_{0,E}` is isomorphic to such a realization.
- **Theorem 6.3(3).** As in Section 4's Corollary 4.15, the hypothesis accepts equality of measured VF semiring classes
  over `𝕄`, which is implied by isomorphism in `μVF[k]`.
- **Theorem 6.3, last sentence.** Formalized in the paper's reading (`FixedRoot.lean`): the relations are checked
  in one fixed model `𝕌` (`PointedAmbient`), at one fixed root `ϑ` of `P`, over `𝕊_{E,ϖ}⟨c⟩ = dcl(ϖ, ϑ, c)` for the
  sorted `c ∈ C(𝕌)`, assumed to be bases (`hbase`; automatic for `C ⊆ VF^r`), and the conclusion is the hypothesis of
  (1), (2), (3) in every henselian realization at every root. The route differs from the paper's proof, which moves
  the relations from `ϑ` to the other roots of `𝕌` by an automorphism of `𝕌` (Lemma 6.1(2)). In Lean each
  realization has its own ambient model. For a realization `R`, a root `y` and `s` with `C(y, s)`, the type of `s`
  over `(ϖ_R, y)` is realized in `𝕌` over `(ϖ, ϑ)` (Lemma 6.1(1) and saturation;
  `exists_param_samePointedType_of_holds`), so no conjugation is needed. The relation is then moved
  between the two ambient models by first-order codes. (1) and (2) are first reduced to equality of measured VF
  classes through the lift `𝕃`. Such an equality is the existence of a measured isomorphism
  (`gammaGroundMeasuredVFClass_eq_iff_iso`), which over `dcl(ϖ, ϑ, c)` is defined by formulas in `(ϖ, ϑ, c)`. These
  are a bijection on sets of small complement, with its derivative and the volume-form law at every point
  (`posVFIsoFormula`; `zeroVFIsoFormula` in degree `0`), and they define a measured isomorphism over `R.S.base` in the
  realization (`transfer_measuredVFClass_eq`). `C` is quantifier-free, as in Convention 4.2 and `theorem_6_3_*`. The
  per-realization form of Section 4's Remark 4.14 is kept as well (`OnRootFibresOverBases`,
  `hypotheses_6_3_{1,2,3}_of_over_bases`): relations over `𝕊_ϖ⟨y, c⟩`, or any base inside `R.S.base`, at every root
  of every realization.
- **Fixed-root hypotheses.** In Lemma 6.2(3), Theorem 6.3(4), and the single-model Jacobian sentence
  (`theorem_6_3_jacobian_single_model`), the paper states the hypothesis at the fixed root `ϑ` in `𝕌`. Lean takes that
  fixed-root hypothesis directly and moves the corresponding first-order condition (function/graph law, `dim_VF < k` via
  `hasFibrePolydisc`, or pointwise Jacobian certificate) to every root of `P` in `𝕌` by root-type transfer
  (`holds_iff_of_root`), then applies the all-roots theorem over `B_C`.
- **Lemma 6.1(1).** Completeness of `ACVF ∪ {ϖ ∈ 𝔪 \ 0, P(ϑ) = 0}` is proved both semantically (`holds_iff_of_root`,
  comparing unary `L_RV(ϖ)`-formulas at arbitrary VF roots of `P` in models of `ACVFpt`) and as completeness of the
  theory `ACVFptRoot D.P = ACVF ∪ {ϖ ∈ 𝔪 \ 0, P(ϑ) = 0}` in the expanded language `LRVptRoot = LRVpt[[Unit]]`
  (`acvfptRoot_isComplete`, with the sentence `rootAxiom P`); `HEN0E P` is the theory `HEN_{0,E}`.
- **Scope of `HenselizationInputFor`.** The cited Engler–Prestel input `HenselizationInputFor (rootRatField ϖ θ)` is
  the same input as Section 4's `HenselizationInput`, applied to the field `E(ϖ)` in place of `ℚ(ϖ)`. It bundles the
  conjugacy of extensions of valuations (Engler–Prestel §3.2) with the uniqueness of the embedding of the
  henselization (Theorem 5.2.2) and its immediacy (Theorem 5.2.5). It is taken by Lemma 6.1(3) (`lemma_6_1_3`), by
  the base `setup_6_rootPaperBase` (`rootPaperBase`), by `lemma_6_2_residue_of_equiv` (a conjunct of `lemma_6_2` and
  `lemma_6_2'`, in both forms), and by Corollary 6.4 (`corollary_6_4` and its parts), as "Cited hypotheses" says. The
  other statements of Section 6, Theorem 6.3 in all its forms included, do not take it.
- **Properness of `𝔉_E`.** The paper gives the completions of `E` at its finite places as examples of members of
  `𝔏_E`; Lean does not formalize these examples, and proves
  `exists_rootedLocalField_gt` and `largePE_neBot` directly by Schur's theorem (`exists_prime_dvd_eval`), an integer
  Bézout identity for `P` and `P'`, and Mathlib's `hensels_lemma`, producing roots in `(ℚ_[p], p)` for arbitrarily large
  primes `p`.
- **Corollary 6.4 (Corollary 5.7 part).** As in Section 5's `diamond_spec`, the Lean proof of `corollary_6_4_diamond`
  and `corollary_6_4_diamond_measured` (via `diamond_spec_tuple` / `diamond_spec_measured_tuple`) does not use the
  cyclicity `Γ(𝕊_{E,ϖ}) = ℤ vv(ϖ)` (which is proved in `lemma_6_1_3`): finiteness of the local RV evaluations is
  obtained instead from the bounded VF lift and eventual equality `ev_L(U) = vol_L(𝕃 U)`.
