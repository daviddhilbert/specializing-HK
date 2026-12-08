# Paper I, Section 5 · Rings of bounded objects

Lean 4 formalization of Section 5 of paper I, [`paper/specializing-hk.tex`](../../../paper/specializing-hk.tex):
Definition 5.1, Remark 5.2, Lemma 5.3, Corollary 5.4, Remark 5.5, Theorem 5.6, Corollary 5.7 and the three §5
inputs of the blueprint.

**Status (2026-12-07).** `lake build` passes with no `sorry`; the axiom audit passes (686 declarations in 14
modules use only `propext`, `Classical.choice`, `Quot.sound`). Every numbered item 5.1–5.7 and every §5 input has a
declaration in `SpecializingHK.PaperI.Section5.Paper`, formalized in full; the readings to note are listed under
"Deviations and notes". No literature input is added as a hypothesis: Theorem 5.6 and the three inputs are
diamond-integral's proved results.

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
dependency build that Section 4 uses, so the package builds only its own 14 modules. Corollary 6.23 is applied in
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
| `Grading` | the grading of `K^bdd μVF[*]` (`piece`, `gradedRing`), by a polynomial coaction |
| `Objects` | the objects `𝐌`, `𝐎`, `𝐎^×`, `𝐓` of Remark 5.2, their codes and local volumes |
| `Finiteness` | the finite-volume certificate of Lemma 5.3 (`bounded_finite_certified`); finiteness over `𝕊_ϖ` for `p_L` large |
| `Certificate` | Lemma 5.3 (`bdd_cert`) |
| `BoundedRing` | Corollary 5.4 (`bdd_ring_hom`); `largeP_neBot` (`𝔉` is proper, by `ℚ_p`) |
| `Collapse` | Remark 5.2: the identity (5.1), the collapse in the groupifications, `no_vol_hom` |
| `RVForms` | Remark 5.5: objects with `RV`-valued forms and the forgetful homomorphism |
| `Diamond` | Theorem 5.6 and the inputs `input_diamond_forgetful`, `input_diamond_boundedness`, `input_unbounded_retraction`; `diamondToBdd : K μVF^◇[*] → K^bdd μVF[*]` |
| `DiamondSpec` | Corollary 5.7 (`diamond_spec`) |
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
  morphisms of `μVF[k]`: a full subcategory) and scissor relations among bounded objects; `K^bdd μVF[k] = BddK` is
  its groupification (`Algebra.GrothendieckAddGroup`). The graded semiring of the bounded objects is the presentation
  by isomorphism, scissor, unit and product relations (`bddSemiringPresentation`, as diamond-integral's
  `gammaGroundMeasuredVFSemiringPresentation`), and `K^bdd μVF[*] = BddRing` is its ring completion, a commutative
  ring. Its degree-`k` piece is the image of `K^bdd μVF[k]` under `degreeHom`, and `gradedRing` makes it a graded
  ring (`GradedRing`: the pieces are multiplicative and every element is uniquely a finite sum of homogeneous ones).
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

Status: **proved** (proved here), **definition**, **provided** (a pinned package proves it), **adapter** (proved here
from pinned results).

| Item | Lean name (`SpecializingHK.PaperI.…`) | Status | Notes |
| --- | --- | --- | --- |
| Definition 5.1 | `definition_5_1` = `Section5.IsBounded`; `definition_5_1_K` = `BddK`; `definition_5_1_ring` = `BddRing`; `definition_5_1_graded` = `gradedRing`; `definition_5_1_closure` | definition, proved | Bounded objects are closed under empty object, unit, products and restrictions. |
| Remark 5.2 | `remark_5_2`; `Section5.objM` … `objT`, `objM_bounded`, `objO_bounded`, `objOunits_bounded`, `objT_not_bounded`, `collapse`, `collapse_semiring`, `collapse_groupification`, `collapse_ring`, `codeOM_volL`, `codeT_volL`, `codeTM_volL`, `no_vol_hom`, `no_vol_hom_ring` | proved | Over any base; (5.1) in `K₊ μVF[2]` by the paper's two shears and scissors; the `RV` side is `input_unbounded_retraction`. |
| Lemma 5.3 | `lemma_5_3` = `Section5.bdd_cert`; `lemma_5_3_finite` = `bounded_finite_certified` | proved | The finite-volume certificate is a lemma of its own (paper II). |
| Corollary 5.4 | `corollary_5_4` = `Section5.bdd_ring_hom` | proved | `vol` on classes, `[(𝔪,0)] ↦ 1`, unique extension to the localization, the degree-zero component (`HomogeneousLocalization.Away`) is nontrivial. |
| Remark 5.5 | `remark_5_5`, `remark_5_5_forget` = `Section5.forgetRV`; `RVFormData`, `toGamma`, `RVFormIso`, `rvFormIso_toGamma`, `IsHKBounded`, `isBounded_toGamma` | definition, proved | |
| Theorem 5.6 | `theorem_5_6` = `Section5.theorem_5_6` | adapter | Forey–Yin, Theorem 7.26 and Remark 7.25, proved in diamond-integral (`theorem_7_26`, `remark_7_25_kernel`, `exists_chart_lift`, `liftCls`). |
| Corollary 5.7 | `corollary_5_7` = `Section5.diamond_spec` | proved | |
| Input: forgetful maps | `input_diamond_forgetful` | adapter | diamond-integral `forgetMVF`, `forgetMRV`, `forgetMVF_lift`, `forgetMVF_class_iso`: isomorphisms, products, restrictions, unit and empty object of `μVF^◇`, and lifts; the `RV` side enters through `forgetMRV` and the lift. |
| Input: boundedness | `input_diamond_boundedness`; `Section5.diamondToBdd` | adapter | Forey–Yin, Corollary 6.23 (diamond-integral `corollary_6_23` with the proved Γ-linearity input); the bound is moved into `Γ(𝕊)` by Fact 2.14 (2). |
| Input: unbounded retraction | `input_unbounded_retraction` | adapter | Forey–Yin, Proposition 4.7 (diamond-integral `proposition_4_7_discharged`), over `⟨S.base, ∅⟩`, with the vanishing of the residue affine line (`RESMeasuredReduction.affineClass`, torus plus point) in the target quotient. |

## Cited hypotheses

None. No `axiom` is used and no literature input enters as a hypothesis. Theorem 5.6 and the three inputs are
diamond-integral's proved results; the existence of local fields of every residue characteristic (needed for
`𝔉 ≠ ⊥`) is Mathlib's `ℚ_p`.

## Deviations and notes

- **Grothendieck semigroups are presentations**, not sets of isomorphism classes, as for `K₊ μVF[k]` in the
  providers (see "Encodings"). In particular the paper's step "there is a bounded `𝐙` with `𝐀 ⊎ 𝐙 ≅ 𝐁 ⊎ 𝐙`" in the
  proof of Lemma 5.3 is replaced by `[𝐀] + Σ[𝐙_i] = [𝐁] + Σ[𝐙_i]` in the presentation, and the certificate is obtained
  through the integral (Lemma 4.12, Theorem 4.11 for coproducts of `RV` objects) instead of an isomorphism.
- **The grading of `K^bdd μVF[*]`**: the degree-`k` piece is the image of `K^bdd μVF[k]`; that `degreeHom` is injective
  (so that the piece is `K^bdd μVF[k]` itself, as "the direct sum" says) is not proved.
- **Lemma 5.3** is stated for codes at a sorted tuple of `𝕄` (a tuple of VF elements followed by RV elements), as
  Lemma 4.6 (3) requires.
- **Corollary 5.4**: the well-definedness of `vol` on classes comes from Corollary 4.17 (the semiring homomorphism to
  `[0, ∞]^𝔏/𝔉`) together with the finiteness of the volumes of bounded objects for `p_L` large, instead of from
  Lemma 5.3; the statement is the paper's. "Induced by the `vol_L`" is the value on the class of an object with any
  parameter-free quantifier-free code (every object over `𝕊_ϖ` has one, Corollary 4.17).
- **Corollary 5.7**: `vol^◇` is `vol ∘ diamondToBdd` (Corollary 5.4 composed with the map of
  `input_diamond_boundedness`) and `ev^db = vol^◇ ∘ (∫^◇)⁻¹`; the statement characterizes both on generators (the
  classes of objects of `μVF^◇[k]`, resp. of charts of `μRV^db[k]`, with any parameter-free quantifier-free code), with
  finiteness of `vol_L`, `ev_L` for `p_L` large, and `vol^◇ = ev^db ∘ ∫^◇`. The paper's Step 1 (finiteness of `ev_L` on
  doubly bounded objects through definable endpoints) is replaced by the boundedness input and `vol_L(𝕃U) = ev_L(U)`
  for `p_L` large (Corollary 4.17 and Theorem 2.6).
- **Remark 5.2** is stated over any base; `no_vol_hom` (the sentence "`vol` does not induce a homomorphism on the
  Grothendieck ring of all objects") over `𝕊_ϖ`: no additive map on the groupification of `K₊ μVF[2]` agrees with the
  germs of the `vol_L` on the objects with finite volumes. The sentence on the doubly bounded categories of Forey–Yin
  is the input `input_unbounded_retraction`.
- **Remark 5.5**: HK-boundedness (Hrushovski–Kazhdan, Definition 8.12) asks for a bound in `Γ(𝕊)`, as Definition 5.1
  does; the remark's parenthetical on the converse is prose and not formalized. Sign convention: isomorphisms of
  objects with `RV`-forms preserve the forms up to `rv(jac)` exactly (no sign `±1`), while `HKBddRing` is a
  commutative ring presentation; so `HKBddRing` is the commutative quotient of the Grothendieck ring of oriented
  `RV`-forms (swapping two blocks of odd degree changes the form by `rv(-1)`). The forgetful map is compatible with
  either convention since `vrv(rv(-1)) = 1`.
- **`input_diamond_forgetful`** states the `VF` side in full (isomorphisms, products, restrictions, unit, empty
  object, lifts); for the `RV` side (`forgetMRV`, doubly bounded objects into `μRV`) only the compatibility with the
  lift is stated, which is what Corollary 5.7 uses.
- **Remark 5.2**: `no_vol_hom_ring` is the same statement on the Grothendieck ring of all objects `K μVF[*]`.
- **Theorem 5.6**: "`J_var` is homogeneous" is `Ideal.IsHomogeneous` for diamond-integral's grading of
  `K μRV^db[*]` (`RVBoundedGrading.gradedPiece`); the graded ring map is stated on generators (`degreeHom` of the
  lift's class).

## Interfaces for paper II

- Lemma I.5.3's finite-volume certificate on its own: `SpecializingHK.PaperI.lemma_5_3_finite`
  (`Section5.bounded_finite_certified`), for a bounded object over `𝕄` defined by a quantifier-free code at a sorted
  tuple of `𝕄`.
- Base extension of bounded classes (`K^b μVF[k]` maps to larger bases): `Section5.BaseChange` —
  `objBaseChange`, `isBounded_baseChange`, `objBaseChange_iso`, `objBaseChange_scissor`, `bddKPlusBaseChange`,
  `bddKBaseChange`, `bddRingBaseChange` (with their values on classes), the unbounded `vfKPlusBaseChange`,
  `vfPositiveBaseChange`, and `bddRingBaseChange_extend_class` for `𝕊 ⊆ 𝕊⟨a⟩`.
