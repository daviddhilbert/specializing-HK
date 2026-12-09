# Paper I, Section 5 · Rings of bounded objects

Lean 4 formalization of Section 5 of paper I, [`paper/specializing-hk.tex`](../../../paper/specializing-hk.tex):
Definition 5.1, Remark 5.2, Lemma 5.3, Corollary 5.4, Remark 5.5, Theorem 5.6, Corollary 5.7 and the three §5
inputs of the blueprint.

**Status (2026-12-08).** `lake build` passes with no `sorry`; the axiom audit passes (1332 declarations in 16
modules use only `propext`, `Classical.choice`, `Quot.sound`). Every numbered item 5.1–5.7 and every §5 input has a
declaration in `SpecializingHK.PaperI.Section5.Paper`, formalized in full; the readings to note are listed under
"Deviations and notes". This section adds no literature input as a hypothesis: Theorem 5.6 and the three inputs are
diamond-integral's proved results. The forms stated from the primitive pointed setting (`*_pointed`) use Section 4's
Engler–Prestel hypothesis `HenselizationInput`.

## Building

```
lake build
```

in this folder (Lean 4.35.0). The package requires [`../section 4`](<../section 4>) by path (and through it
[`../section 3`](<../section 3>) and [`../section 2`](<../section 2>)) and inherits their pins (those of Fourier-ACVF
v1.1.1, commit `c3afe73`; see [`../README.md`](../README.md)). `lake-manifest.json` is Section 4's manifest with
every git package marked inherited, a path entry for Section 4 and inherited path entries for Sections 3 and 2.
`.lake/packages` must be an APFS clone of Section 4's: `bash ci/seed-lake-packages.sh "formalization/paper I/section 5"
unused` from the repository root. Do not run `lake update` or `lake exe cache get`. The axiom audit is
`python3 ci/axiom_audit.py "formalization/paper I/section 5"` from the repository root.

The provider modules (diamond-integral's `«section 7».Theorem726`, `Corollary727`, `Corollary727Rings`,
`«section 6».InvariantHull`, `GammaFormBounds`, `«section 4».Section4GammaLinearityDischarged`) are all in the
dependency build that Section 4 uses, so the package builds only its own modules. Corollary 6.23 is applied in
the form `corollary_6_23` of `«section 6».GammaFormBounds` with diamond-integral's proved Γ-linearity input
`DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine`; the module
`«section 6».Section6GammaLinearityDischarged`, which only packages this application, is not imported (its import
closure contains 157 diamond-integral modules that the local dependency build lacks).

To compile a single file, use `lake lean <file>`, not `lake env lean <file>` (Sections 2–5 share the module root
`SpecializingHK`; see Section 4's README).

| Module (`SpecializingHK.PaperI.Section5.…`) | Content |
| --- | --- |
| `Providers` | the provider imports |
| `Bounded` | Definition 5.1: `IsBounded`, `μVF^bdd[k]` (`BddObj`), its Grothendieck semigroup `BddKPlus` and group `BddK = K^bdd μVF[k]`, the graded presentation and the ring `BddRing = K^bdd μVF[*]`, `degreeHom`, the maps `forgetPositive`, `forgetKPlus` to `K₊ μVF[*]` |
| `BoundedClasses` | Tagged disjoint unions of bounded objects, the isomorphism-class description of `BddKPlus`, and stable isomorphism from equality in `BddK` |
| `Grading` | the grading of `K^bdd μVF[*]` (`piece`, `gradedRing`), by a polynomial coaction, and its identification with `⨁ k, K^bdd μVF[k]` (`degreeProj`, `degreeHom_injective`, `pieceEquivBddK`, `bddRingDirectSumEquiv`) via the graded product on `⨁ k, K₊ μVF^bdd[k]` |
| `Objects` | the objects `𝐌`, `𝐎`, `𝐎^×`, `𝐓` of Remark 5.2, their codes and local volumes; `codeMParams`, the code of `𝐌` with ignored parameters (`vol_L = 1` at every parameter tuple) |
| `Finiteness` | the finite-volume certificate of Lemma 5.3 (`bounded_finite_certified`); finiteness over `dcl(ϖ, a)` at local tuples matching a VF tuple `a` along a filter (`bounded_eventually_finite_tuple`, under Section 4's `TupleMatching`) and, for the empty tuple, over `𝕊_ϖ` for `p_L` large (`bounded_eventually_finite`) |
| `Certificate` | Lemma 5.3 (`bdd_cert`) |
| `BoundedRing` | Corollary 5.4 over a VF tuple `a`, along a filter `F` with `TupleMatching` (`bdd_ring_hom_tuple`, and `bdd_ring_hom_tuple_nontrivial` for `F.NeBot`); Corollary 5.4 (`bdd_ring_hom`, `bddVol`, `bddVolLoc`, `bddVolDegZero`, plus the primitive-pointed versions `bddVolPointed`, `bddVolLocPointed`, `bddVolDegZeroPointed`, `bdd_ring_hom_pointed`, `bdd_ring_hom_pointed_spec`); `largeP_neBot` (`𝔉` is proper, by `ℚ_p`); ultrafilter extensions and homomorphisms into ultraproduct fields `ℝ^𝔏 / 𝔉'` (`largePUltrafilter`, `ultrafilterGermField`, `germToUltrafilter`, `bddVolToUltrafilter`, `bddVolLocToUltrafilter`, `bddVolDegZeroToUltrafilter`, `bdd_ring_hom_to_field`, `bdd_ring_hom_to_field_pointed`) |
| `Collapse` | Remark 5.2: the identity (5.1), the collapse in the groupifications, `no_vol_hom_general`, `no_vol_hom_ring_general`, `no_vol_hom`, `no_vol_hom_ring` |
| `RVForms` | Remark 5.5: `RV`-valued forms, the ordered product presentation, the swap law and the forgetful homomorphism |
| `RVFormsConverse` | Remark 5.5 (parenthetical): re-presentation with bounded `RV` coordinates and the obstruction to lifting arbitrary `Γ`-forms |
| `Diamond` | Theorem 5.6 (including the `GradedRing` gradings `diamondRVPiece`, `diamondVFPiece`, `diamondQRVPiece`, the graded lift `diamondLiftGraded`, the graded integral `diamondIntegralGraded`, `diamondLiftQuotGraded`, and `theorem_5_6_graded`) and the inputs `input_diamond_forgetful`, `input_diamond_boundedness`, `input_unbounded_retraction`; `diamondToBdd : K μVF^◇[*] → K^bdd μVF[*]` |
| `DiamondSpec` | Doubly bounded RV equivalence and lift (`measuredRV_doublyBounded_iff`, `lift_properInvariant`, `diamondLiftMeasured`); Corollary 5.7 over a VF tuple `a`, along a filter `F` with `TupleMatching` (`diamond_spec_tuple`, `diamond_spec_measured_tuple`); Corollary 5.7 (`diamond_spec`, `diamondVol`, `diamondEv`, `diamondEv_spec`, `diamondEv_spec_chart`, `diamond_spec_measured`, plus the primitive-pointed versions `diamondVolPointed`, `diamondEvPointed`, `diamond_spec_pointed_spec`, `diamond_spec_measured_pointed`) and the sentences after it: nontriviality of `K μVF^◇[*]` and its localizations (`diamondRing_nontrivial`, `diamondVolLoc`, `diamondRing_loc_nontrivial`, `diamondVolLocAway`, `diamondRing_locAway_nontrivial`, `diamondRing_locSet_nontrivial`, `diamond_spec_nontrivial`, `diamond_spec_nontrivial_pointed`) and Forey–Yin's bounded retraction over an arbitrary base (`diamondRetraction`, `diamondRetraction_mem_piece`, `diamondRetraction_ringClass_mem_piece`, `diamondResidueTrace`, `diamond_retraction`) |
| `BaseChange` | base change of objects, isomorphisms, scissors and classes to a larger base (`K₊ μVF`, `K₊ μVF^bdd[k]`, `K^bdd μVF[k]`, `K^bdd μVF[*]`), in particular to `𝕊⟨a⟩` (for paper II) |
| `Paper` | the statements in the paper's numbering, `SpecializingHK.PaperI.<kind>_5_<n>` |

## Encodings

All encodings of Sections 2–4 are used unchanged (their READMEs): a base `𝕊` is a `PaperBase`; objects of `μVF[k]_𝕊`
are diamond-integral's `GammaGroundMeasuredVFData` over `S.toGammaGroundContext.base`; `Γ` is multiplicative with the
paper's order, so `vv(a) ≥ γ` is `γ.val ≤ vfValue a` and `ω ≥ γ` is `γ ≤ ω`; `𝕄 ⊨ HEN₀` is a henselian realization
(`HenRealization`), objects over `𝕄` are given by quantifier-free codes at sorted tuples of `𝕄`, and certificates are
those of Definition 4.5 (`CertifiedAt`); `ℝ^𝔏/𝔉` is `Filter.Germ largeP ℝ` and `[0, ∞]^𝔏/𝔉` is
`Filter.Germ largeP ℝ≥0∞`; `𝕊_ϖ` is a `PaperBase` with `S.base = pointedBase hc ϖ`, henselian, as in Corollary 4.17.

- **Bounded objects** (`IsBounded`): some `γ ∈ Γ(𝕊)` (`valueGroup S.base`, the actual value group of the base)
  bounds below the valuations of the VF coordinates and the form, at every point of the domain.
- **Grothendieck semigroups and rings.** As for the providers' `K₊ μVF[k]` and `K₊ μVF[*]`: the Grothendieck semigroup
  of `μVF^bdd[k]` is the presentation of hilbert-mathlib (`ScissorPresentation`, `KPlus`) by isomorphism (the
  morphisms of `μVF[k]`: a full subcategory) and scissor relations among bounded objects. `BoundedClasses` identifies
  this presentation with isomorphism classes under tagged disjoint union. `K^bdd μVF[k] = BddK` is its
  groupification (`Algebra.GrothendieckAddGroup`). The graded semiring of the bounded objects is the presentation
  by isomorphism, scissor, unit and product relations (`bddSemiringPresentation`, as diamond-integral's
  `gammaGroundMeasuredVFSemiringPresentation`), and `K^bdd μVF[*] = BddRing` is its ring completion, a commutative
  ring. Its degree-`k` piece is the image of `K^bdd μVF[k]` under `degreeHom`, and `gradedRing` makes it a graded
  ring (`GradedRing`: the pieces are multiplicative and every element is uniquely a finite sum of homogeneous ones).
  Each `degreeHom k` is injective (`degreeHom_injective`, with left inverse `degreeProj k` built via the graded
  commutative semiring structure on `⨁ k, K₊ μVF^bdd[k]`), giving additive equivalences `piece k ≃+ K^bdd μVF[k]`
  (`pieceEquivBddK`) and `K^bdd μVF[*] ≃+ ⨁ k, K^bdd μVF[k]` (`bddRingDirectSumEquiv`) compatible with the inclusions.
- **Objects with `RV`-valued forms** (`RVFormData`): the data of `GammaGroundMeasuredVFData` with a definable form
  into `RV^×`; morphisms are form-preserving bijections in degree 0 and, in positive degree, germs of essential
  bijections preserving the weights up to `rv(jac)` at generic points (diamond-integral's germ framework with the
  homomorphism `rv` in place of `vv`).
- **`μRV^db[*]`, `μVF^◇[*]`, `𝕃`, `J_var`, `∫^◇`** are diamond-integral's (Forey–Yin, *Bounded integral and motivic
  Milnor fiber*): `RVBoundedRing.Ring (BT S.base)`, `Theorem726.KVF`, `LiftClasses.liftCls`, `Theorem726.liftRing`,
  `manuscriptIdeal`, `Theorem726.theorem_7_26` (named `diamondLiftClass`, `diamondLiftRing`, `diamondIntegral` here),
  over the base `T = S.base`. Their standing hypotheses come from the `PaperBase` (`PaperBase.nontrivialDefinableGamma`,
  Section 2's `PaperBase.fieldBase`, `PaperBase.fieldBase_nontrivial`, declared in the namespace
  `Section2.PaperBase` for dot notation). The forgetful maps are diamond-integral's `Corollary727.forgetMVF`,
  `forgetMRV`.

## Coverage

Scope: results only. Every statement of the paper's Section 5 (numbered items and claims made as results in the
running text) has a declaration; claims made inside proofs are covered by the Lean proofs of the results, which
sometimes follow other routes (see "Deviations and notes").

Status: **proved** (proved here), **definition**, **provided** (a pinned package proves it), **adapter** (proved here
from pinned results).

| Item | Lean name (`SpecializingHK.PaperI.…`) | Status | Notes |
| --- | --- | --- | --- |
| Definition 5.1 | `definition_5_1` = `Section5.IsBounded`; `definition_5_1_K` = `BddK`; `definition_5_1_ring` = `BddRing`; `definition_5_1_graded` = `gradedRing`; `definition_5_1_degreeHom_injective` = `degreeHom_injective`; `definition_5_1_pieceEquiv` = `pieceEquivBddK`; `definition_5_1_directSum` = `bddRingDirectSumEquiv`; `definition_5_1_directSum_spec`; `definition_5_1_closure` | definition, proved | Bounded objects are closed under empty object, unit, products and restrictions; each `degreeHom k` is injective (`degreeProj` left inverse), identifying `piece k ≃+ K^bdd μVF[k]` and `K^bdd μVF[*] ≃+ ⨁ k, K^bdd μVF[k]` compatibly with the inclusions and graded decomposition. |
| Definition 5.1 (bounded classes) | `definition_5_1_isBounded_coprod`, `definition_5_1_coprod`, `definition_5_1_class_coprod`, `definition_5_1_class_surjective`, `definition_5_1_class_eq_iff_iso`, `definition_5_1_stable_iso` | definition, proved | Tagged disjoint union is bounded and represents addition. Every positive class is represented by a bounded object, and equality of positive classes is equivalent to isomorphism. Equality in `BddK` gives an isomorphism after adding a common bounded summand. |
| Remark 5.2 | `remark_5_2`, `remark_5_2_no_vol_hom` = `Section5.no_vol_hom_general`, `remark_5_2_no_vol_hom_ring` = `Section5.no_vol_hom_ring_general`; `Section5.objM` … `objT`, `objM_bounded`, `objO_bounded`, `objOunits_bounded`, `objT_not_bounded`, `collapse`, `collapse_semiring`, `collapse_groupification`, `collapse_ring`, `codeOM_volL`, `codeT_volL`, `codeTM_volL`, `no_vol_hom_general`, `no_vol_hom_ring_general`, `no_vol_hom`, `no_vol_hom_ring` | proved | Over any base; (5.1) in `K₊ μVF[2]` by the paper's two shears and scissors; `no_vol_hom_general` and `no_vol_hom_ring_general` prove the nonexistence of an additive map agreeing with the volume germs on eventually finite-volume parameter-free coded generators over any base (without `hU`, `hS`, `hhens`, or `ϖ`), from which `no_vol_hom` and `no_vol_hom_ring` follow; the `RV` side is `input_unbounded_retraction`. |
| Lemma 5.3 | `lemma_5_3` = `Section5.bdd_cert`; `lemma_5_3_finite` = `bounded_finite_certified` | proved | The finite-volume certificate is a lemma of its own (paper II). |
| Corollary 5.4 | `corollary_5_4` = `Section5.bdd_ring_hom`, `corollary_5_4_pointed` = `Section5.bdd_ring_hom_pointed`, `corollary_5_4_vol_pointed` = `bddVolPointed`, `corollary_5_4_loc_pointed` = `bddVolLocPointed`, `corollary_5_4_degZero_pointed` = `bddVolDegZeroPointed`, `corollary_5_4_pointed_spec` = `bdd_ring_hom_pointed_spec`; `corollary_5_4_degZero` = `bddVolDegZero`, `corollary_5_4_degZero_spec`; `corollary_5_4_field` = `bdd_ring_hom_to_field`, `corollary_5_4_field_pointed` = `bdd_ring_hom_to_field_pointed`, `corollary_5_4_ultrafilterField` = `ultrafilterGermField`, `corollary_5_4_germToUltrafilter` = `germToUltrafilter`, `corollary_5_4_toField` = `bddVolToUltrafilter`, `corollary_5_4_locToField` = `bddVolLocToUltrafilter`, `corollary_5_4_degZeroToField` = `bddVolDegZeroToUltrafilter` | proved | `vol` on classes, `[(𝔪,0)] ↦ 1`, unique extension to the localization, restriction to the degree-zero component (`HomogeneousLocalization.Away`) as a ring homomorphism (`x / [(𝔪,0)]^n ↦ vol x`) with nontrivial domain; existence of an ultrafilter `𝔉' ≤ largeP` (`Ultrafilter.of`) and composite ring homomorphisms from all three rings into the ultraproduct field `ℝ^𝔏 / 𝔉'`; `corollary_5_4_pointed`, `corollary_5_4_pointed_spec` (for the named pointed maps `corollary_5_4_vol_pointed`, `corollary_5_4_loc_pointed`, `corollary_5_4_degZero_pointed`), and `corollary_5_4_field_pointed` start from the primitive pointed setting and Section 4's `input_henselization` alone via `Section4.pointedPaperBase`. |
| Remark 5.5 | `remark_5_5`; `remark_5_5_forget` = `Section5.forgetRVNoncomm`; `remark_5_5_forget_class`, `remark_5_5_forget_factors`, `remark_5_5_product_swap`, `remark_5_5_converse`, `remark_5_5_rv_bounded`, `remark_5_5_lift`, `remark_5_5_lift_obstruction` | definition, proved | `HKBddNoncommRing` presents ordered products. The forgetful homomorphism sends `[A]` to `[A.toGamma]` and factors through `HKBddRing`. The converse concerns `RV`-form objects with bounded `Γ`-form images. |
| §5 (before Theorem 5.6: `μRV^db[k]` and `μ𝕃 U ∈ μVF^◇[k]`) | `section_5_db_iff` = `Section5.measuredRV_doublyBounded_iff`, `section_5_lift_properInvariant` = `Section5.lift_properInvariant`, `section_5_liftMeasured` = `Section5.diamondLiftMeasured` | definition, proved | Over any `PaperBase`: `section_5_db_iff` proves `U.doublyBounded ↔ RVValueDoublyBounded U.object.domain.carrier` (so diamond-integral's extra range bound follows from the paper's domain bound via `ChartOfMeasured.chartOf` and `MeasuredRVBounds.values_doublyBounded`); `section_5_lift_properInvariant` and `section_5_liftMeasured` lift any measured RV object with doubly bounded domain to `μVF^◇[k]` without a separate `ProperInvariant` hypothesis. |
| Theorem 5.6 | `theorem_5_6` = `Section5.theorem_5_6`; `theorem_5_6_rvPiece` = `diamondRVPiece`, `theorem_5_6_vfPiece` = `diamondVFPiece`, `theorem_5_6_qrvPiece` = `diamondQRVPiece`, `theorem_5_6_rvGraded` = `diamondRVGradedRing`, `theorem_5_6_vfGraded` = `diamondVFGradedRing`, `theorem_5_6_qrvGraded` = `diamondQRVGradedRing`, `theorem_5_6_liftGraded` = `diamondLiftGraded`, `theorem_5_6_integralGraded` = `diamondIntegralGraded`, `theorem_5_6_liftQuotGraded` = `diamondLiftQuotGraded`, `theorem_5_6_graded` = `Section5.theorem_5_6_graded` | adapter, proved | Forey–Yin, Theorem 7.26 and Remark 7.25, proved in diamond-integral (`theorem_7_26`, `remark_7_25_kernel`, `exists_chart_lift`, `liftCls`), together with the polynomial-coaction `GradedRing` gradings of `K μRV^db[*]`, `K μVF^◇[*]` (degree-`k` piece = image of `K μVF^◇[k]` / subgroup generated by degree-`k` object classes), and `K μRV^db[*] / J_var`, the `GradedRingHom` lift (surjective in every degree `k`), and the graded isomorphism `∫^◇`; `theorem_5_6` is kept unchanged. |
| Corollary 5.7 | `corollary_5_7` = `Section5.diamond_spec`; `corollary_5_7_vol` = `diamondVol`, `corollary_5_7_ev` = `diamondEv`, `corollary_5_7_rv` = `diamondEv_spec`, `corollary_5_7_rv_chart` = `diamondEv_spec_chart`, `corollary_5_7_measured` = `diamond_spec_measured`, `corollary_5_7_pointed` = `diamond_spec_measured_pointed`, `corollary_5_7_vol_pointed` = `diamondVolPointed`, `corollary_5_7_ev_pointed` = `diamondEvPointed`, `corollary_5_7_pointed_spec` = `diamond_spec_pointed_spec` | proved | `corollary_5_7_rv` and `corollary_5_7_rv_chart` give the RV value law in original coordinates (for any `MeasuredRVObject` `U` taking the paper's domain bound `RVValueDoublyBounded U.object.domain.carrier` only and any QF code realizing `forgetMRV U`, resp. any bounded chart `a` and `forgetMRV (toMeasured hc a.toChart)`), transporting across `StrictCharts.strictIso` by invariance of `ev_L`; `corollary_5_7_pointed` and `corollary_5_7_pointed_spec` (for the named pointed maps `corollary_5_7_vol_pointed`, `corollary_5_7_ev_pointed`) state this from the primitive pointed setting and Section 4's `input_henselization` alone via `Section4.pointedPaperBase`, with the RV clauses taking the paper's domain bound only; `corollary_5_7` is kept unchanged. |
| After Corollary 5.7 (nontriviality) | `corollary_5_7_nontrivial` = `Section5.diamond_spec_nontrivial`, `corollary_5_7_nontrivial_pointed` = `Section5.diamond_spec_nontrivial_pointed`; `corollary_5_7_ring_nontrivial` = `diamondRing_nontrivial`, `corollary_5_7_loc_nontrivial` = `diamondRing_loc_nontrivial`, `corollary_5_7_locAway_nontrivial` = `diamondRing_locAway_nontrivial`, `corollary_5_7_locSet_nontrivial` = `diamondRing_locSet_nontrivial` | proved | `Nontrivial` for `K μVF^◇[*]` and its localization at any submonoid, single class, or set of classes whose images under `vol^◇` are units, via the unital specialization `vol^◇` (`diamondVol`) and its unique localization extensions (`diamondVolLoc`, `diamondVolLocAway`); `corollary_5_7_nontrivial_pointed` starts from the primitive pointed setting and `input_henselization` alone via `Section4.pointedPaperBase`. |
| After Corollary 5.7 (bounded retraction) | `corollary_5_7_retraction` = `Section5.diamondRetraction`, `corollary_5_7_residueTrace` = `diamondResidueTrace`, `corollary_5_7_retraction_spec` = `diamond_retraction` | adapter | Over an arbitrary `PaperBase`: composite of `∫^◇` (`Theorem726.theorem_7_26_graded`) with Forey–Yin's factored bounded retraction `RelativeAnnularQuotient.evaluation ... .bounded` (Proposition 4.15 and Lemma 4.18) into `K̄ RES[*]` (`RESOrdinaryReduction.ReducedRing`), with its values on lifted classes (`diamondIntegral_liftObject`, `diamondRetraction_liftMeasured` taking only the paper's domain bound via `diamondLiftMeasured`), bounded charts, residue classes and residue charts, degree preservation for every `y ∈ diamondVFPiece hc hv S k` (`diamondRetraction_mem_piece` via `diamondVFPiece_eq_closure`, with the object-class corollary `diamondRetraction_ringClass_mem_piece`), and surjectivity; and its further composite `diamondResidueTrace` via `RESOrdinaryResidueTrace.reducedTrace` into the pure residue-field Grothendieck ring `FieldDefinableRing.Ring (ModelResidue M)`. |
| Input: forgetful maps | `input_diamond_forgetful` | adapter | diamond-integral `forgetMVF`, `forgetMRV`, `forgetMVF_lift`, `forgetMVF_class_iso`: isomorphisms, products, restrictions, unit and empty object of `μVF^◇`, and lifts; the `RV` side enters through `forgetMRV` and the lift. |
| Input: boundedness | `input_diamond_boundedness`; `Section5.diamondToBdd` | adapter | Forey–Yin, Corollary 6.23 (diamond-integral `corollary_6_23` with the proved Γ-linearity input); the bound is moved into `Γ(𝕊)` by Fact 2.14 (2). |
| Input: unbounded retraction | `input_unbounded_retraction` | adapter | Forey–Yin, Proposition 4.7 (diamond-integral `proposition_4_7_discharged`), over `⟨S.base, ∅⟩`, with the vanishing of the residue affine line (`RESMeasuredReduction.affineClass`, torus plus point) in the target quotient. |

## Cited hypotheses

No `axiom` is used and no new Section 5 literature input enters as a hypothesis: Theorem 5.6 and the three inputs are
diamond-integral's proved results, and the existence of local fields of every residue characteristic (needed for
`𝔉 ≠ ⊥`) is Mathlib's `ℚ_p`. The primitive-pointed statements `bdd_ring_hom_pointed`,
`bdd_ring_hom_pointed_spec`, `bdd_ring_hom_to_field_pointed`, `diamond_spec_measured_pointed`,
`diamond_spec_pointed_spec`, and `diamond_spec_nontrivial_pointed` inherit Section 4's explicit
Engler–Prestel hypothesis `HenselizationInput` (`input_henselization`, Engler–Prestel, Theorems
5.2.2, 5.2.5 and §3.2) via `Section4.pointedPaperBase`.

## Deviations and notes

- **Lemma 5.3** is stated for codes at a sorted tuple of `𝕄` (a tuple of VF elements followed by RV elements), as
  Lemma 4.6 (3) requires. The certificate proof uses the integral (Lemma 4.12 and Theorem 4.11 for coproducts of
  `RV` objects).
- **Corollary 5.4**: the well-definedness of `vol` on classes comes from Corollary 4.17 (the semiring homomorphism to
  `[0, ∞]^𝔏/𝔉`) together with the finiteness of the volumes of bounded objects for `p_L` large, instead of from
  Lemma 5.3; the statement is the paper's. "Induced by the `vol_L`" is the value on the class of an object with any
  parameter-free quantifier-free code (every object over `𝕊_ϖ` has one, Corollary 4.17).
- **Corollary 5.7**: `vol^◇` is `vol ∘ diamondToBdd` (Corollary 5.4 composed with the map of
  `input_diamond_boundedness`) and `ev^db = vol^◇ ∘ (∫^◇)⁻¹`; the statement characterizes both on generators (the
  classes of objects of `μVF^◇[k]`, resp. of measured RV objects `U` taking the paper's domain bound
  `RVValueDoublyBounded U.object.domain.carrier` only — equivalent to `U.doublyBounded` by `section_5_db_iff` — or
  bounded charts `a` in their original coordinates, with any parameter-free quantifier-free code, transported across
  `StrictCharts.strictIso` via invariance of `ev_L`), with finiteness of `vol_L`, `ev_L` for `p_L` large, and
  `vol^◇ = ev^db ∘ ∫^◇`. The original `diamond_spec` (which used `strictChart` via `dbObj`) is kept unchanged
  alongside `diamondEv_spec`, `diamondEv_spec_chart`, `diamond_spec_measured`, `diamond_spec_measured_pointed`, and
  `diamond_spec_pointed_spec`. The proof takes another route than the paper's: Step 1 (finiteness of `ev_L` on doubly
  bounded objects through definable endpoints) is replaced by the boundedness input and `vol_L(𝕃U) = ev_L(U)` for
  `p_L` large (Corollary 4.17 and Theorem 2.6), and the maps of Steps 2 and 4 are not separate declarations.
- **After Corollary 5.7 (bounded retraction)**: Forey–Yin, Proposition 4.15 and Lemma 4.18 land in the graded reduced
  residue ring `K̄ RES[*]` (`RESOrdinaryReduction.ReducedRing (BT S.base)`), which is the target of
  `diamondRetraction`; composing further with `RESOrdinaryResidueTrace.reducedTrace` gives `diamondResidueTrace` into
  the pure residue-field Grothendieck ring `FieldDefinableRing.Ring (ModelResidue M)`. Both are defined over every
  `PaperBase` (no pointed base or `CharZero (VF M)` hypothesis; `Infinite (ModelResidue M)` follows from
  `S.model00`). Degree preservation (`diamondRetraction_mem_piece`, used in `diamond_retraction`) holds for every
  `y ∈ diamondVFPiece hc hv S k` by closure (`diamondVFPiece_eq_closure`), with the object-class version kept as the
  corollary `diamondRetraction_ringClass_mem_piece`.
- **Remark 5.2** is stated over any base; `no_vol_hom_general` and `no_vol_hom_ring_general` prove over any base `𝕊`
  (without pointed-base or henselianity hypotheses) that no additive map on the groupification of `K₊ μVF[2]` or on
  the Grothendieck ring of all objects `K μVF[*]` agrees with the germs of `vol_L` on the eventually finite-volume
  parameter-free coded generators (even restricting to `ϖ`-independent codes), from which the pointed-base statements
  `no_vol_hom` and `no_vol_hom_ring` follow. The computations in the paper's items (1) and (2) are carried out inside
  the proof of the collapse (`collapse`, by two shears and scissors). The sentence on the doubly bounded categories of
  Forey–Yin is the input `input_unbounded_retraction`.
- **Remark 5.5.** HK-boundedness (Hrushovski–Kazhdan, Definition 8.12) also bounds the `RV` coordinates below by an
  element of `Γ(𝕊)`. Isomorphisms use `rv(jac)` with its determinant sign. The swap of two odd-degree factors gives
  the central class of the point with form `rv(-1)`, whose square is `1` and whose image under forgetting is `1`;
  so the source of the forgetful map is the ring presented by ordered products (`HKBddNoncommRing`), and the map
  factors through its commutative quotient `HKBddRing` (whether that quotient is strict is not decided). The
  paper's parenthetical ("the converse, for objects obtained from forms in `RV`, holds only up to a change of
  presentation") is `remark_5_5_converse`: an `RV`-form object whose `Γ`-form image is bounded is isomorphic to an
  HK-bounded re-presentation, which re-encodes each `RV`
  label using inversion below valuation `1`, with a tag to record the branch, fixes the `VF` coordinates and
  preserves the form. More generally every bounded `Γ`-form object has a presentation with bounded `RV`
  coordinates, and an HK-bounded lift when its `Γ`-form admits a definable lift to `RV^×`; over `𝕊_ϖ` a
  degree-zero point with form `vv(ϖ)/2` is bounded and has no such lift (`remark_5_5_lift_obstruction`), which is
  why the paper restricts the converse to objects obtained from forms in `RV`.
- **`input_diamond_forgetful`** states the `VF` side in full (isomorphisms, products, restrictions, unit, empty
  object, lifts); for the `RV` side (`forgetMRV`, doubly bounded objects into `μRV`) only the compatibility with the
  lift is stated, which is what Corollary 5.7 uses.
- **Theorem 5.6**: "`J_var` is homogeneous" is `Ideal.IsHomogeneous` for diamond-integral's grading of
  `K μRV^db[*]` (`diamondRVPiece` = `RVBoundedGrading.gradedPiece`); `K μVF^◇[*]` and `K μRV^db[*] / J_var` carry
  matching polynomial-coaction `GradedRing` gradings (`diamondVFPiece`, where degree `k` equals the image of
  `K μVF^◇[k]` under the groupification of `DiamondRing.degreeHom` and the subgroup generated by degree-`k` object
  classes, and `diamondQRVPiece`), and `theorem_5_6_liftGraded`, `theorem_5_6_integralGraded`,
  `theorem_5_6_liftQuotGraded`, and `theorem_5_6_graded` establish that the lift is a `GradedRingHom` surjective in
  every degree `k` and `∫^◇` is a graded ring isomorphism onto `K μRV^db[*] / J_var` (`theorem_5_6` is kept
  unchanged).

## Interfaces for paper II

- Lemma I.5.3's finite-volume certificate on its own: `SpecializingHK.PaperI.lemma_5_3_finite`
  (`Section5.bounded_finite_certified`), for a bounded object over `𝕄` defined by a quantifier-free code at a sorted
  tuple of `𝕄`.
- Base extension of bounded classes (`K^b μVF[k]` maps to larger bases): `Section5.BaseChange` —
  `objBaseChange`, `isBounded_baseChange`, `objBaseChange_iso`, `objBaseChange_scissor`, `bddKPlusBaseChange`,
  `bddKBaseChange`, `bddRingBaseChange` (with their values on classes), the unbounded `vfKPlusBaseChange`,
  `vfPositiveBaseChange`, and `bddRingBaseChange_extend_class` for `𝕊 ⊆ 𝕊⟨a⟩`.
