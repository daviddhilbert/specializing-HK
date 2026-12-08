import SpecializingHK.PaperI.Section5.BoundedClasses
import SpecializingHK.PaperI.Section5.BoundedRing
import SpecializingHK.PaperI.Section5.Certificate
import SpecializingHK.PaperI.Section5.Collapse
import SpecializingHK.PaperI.Section5.Diamond
import SpecializingHK.PaperI.Section5.DiamondSpec
import SpecializingHK.PaperI.Section5.RVFormsConverse
import SpecializingHK.PaperI.Section5.BaseChange

/-!
# Paper I, Section 5: the statements in the paper's numbering

Each declaration `SpecializingHK.PaperI.<kind>_5_<n>` states the item of the same number of paper I,
§5 (blueprint names). The encodings are those of the modules `SpecializingHK.PaperI.Section5.*`
(see their docstrings and the package README):

* a base `𝕊` is a `PaperBase` (Section 2); the objects of `μVF[k]_𝕊` are diamond-integral's
  `GammaGroundMeasuredVFData` over `S.toGammaGroundContext.base`; `Γ` is multiplicative with the
  paper's order;
* Grothendieck semigroups are presentations by isomorphism and scissor relations, and graded
  semirings presentations by isomorphism, scissor, unit and product relations, as in the
  providers; groupification is `Algebra.GrothendieckAddGroup` (with its ring structure for a
  semiring: `RingCompletion`);
* `𝕄 ⊨ HEN₀` is a henselian realization (Section 4), objects over `𝕄` are given by
  quantifier-free codes at sorted tuples of `𝕄`, and certificates are those of Definition 4.5;
* `ℝ^𝔏 / 𝔉` is `Filter.Germ largeP ℝ`; `𝕊_ϖ` is a `PaperBase` with base `pointedBase hc ϖ`,
  henselian, as in Corollary 4.17;
* `μRV^db[*]`, `μVF^◇[*]`, `𝕃`, `J_var` and `∫^◇` are diamond-integral's (Forey–Yin, *Bounded
  integral*), over the base `S.base`.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI

open Section2 Section4 Section5

/-! ## Definition 5.1 -/

/-- **Definition 5.1.** An object `(A, ω)` of `μVF[k]_𝕊` is bounded if some `γ ∈ Γ(𝕊)` satisfies
`vv(a_i) ≥ γ` and `ω(a, t) ≥ γ` for all `(a, t) ∈ A` and all `i`. -/
abbrev definition_5_1 := @Section5.IsBounded

/-- **Definition 5.1.** `K^bdd μVF[k]`: the groupification of the Grothendieck semigroup of the
full subcategory `μVF^bdd[k]` of the bounded objects (`Section5.BddObj`, `Section5.BddKPlus`). -/
abbrev definition_5_1_K := @Section5.BddK

/-- **Definition 5.1.** `K^bdd μVF[*]`, a commutative ring (`Section5.BddRing`), with the degree
maps `Section5.degreeHom : K^bdd μVF[k] → K^bdd μVF[*]`. -/
abbrev definition_5_1_ring := @Section5.BddRing

/-- **Definition 5.1.** `K^bdd μVF[*]` is a graded ring, with degree-`k` piece the image of
`K^bdd μVF[k]` (`Section5.piece`), canonically isomorphic to `K^bdd μVF[k]`
(`definition_5_1_pieceEquiv`, `definition_5_1_directSum`). -/
noncomputable abbrev definition_5_1_graded := @Section5.gradedRing

/-- **Definition 5.1.** Each degree inclusion `K^bdd μVF[k] →+ K^bdd μVF[*]` is injective. -/
alias definition_5_1_degreeHom_injective := Section5.degreeHom_injective

/-- **Definition 5.1.** The additive equivalence `piece k ≃+ K^bdd μVF[k]` via `degreeHom`. -/
noncomputable abbrev definition_5_1_pieceEquiv := @Section5.pieceEquivBddK

/-- **Definition 5.1.** The additive equivalence `K^bdd μVF[*] ≃+ ⨁ k, K^bdd μVF[k]`,
compatible with the inclusions `degreeHom` and `DirectSum.of`. -/
noncomputable abbrev definition_5_1_directSum := @Section5.bddRingDirectSumEquiv

/-- **Definition 5.1.** Direct-sum identification of `K^bdd μVF[*]`: injectivity of `degreeHom`
(with left inverse `degreeProj`), identification of `piece k` with `K^bdd μVF[k]` via `degreeHom`,
and compatibility of `K^bdd μVF[*] ≃+ ⨁ k, K^bdd μVF[k]` with `degreeHom`, `DirectSum.of`, and
the `GradedRing` decomposition. -/
theorem definition_5_1_directSum_spec :
    (type_of% @Section5.degreeHom_injective) ∧ (type_of% @Section5.degreeProj_degreeHom) ∧
      (type_of% @Section5.pieceEquivBddK_apply_degreeHom) ∧
      (type_of% @Section5.pieceEquivBddK_symm_coe) ∧
      (type_of% @Section5.bddRingDirectSumEquiv_degreeHom) ∧
      (type_of% @Section5.bddRingDirectSumEquiv_symm_of) ∧
      (type_of% @Section5.bddRingDirectSumEquiv_decompose) :=
  ⟨@Section5.degreeHom_injective, @Section5.degreeProj_degreeHom,
    @Section5.pieceEquivBddK_apply_degreeHom, @Section5.pieceEquivBddK_symm_coe,
    @Section5.bddRingDirectSumEquiv_degreeHom, @Section5.bddRingDirectSumEquiv_symm_of,
    @Section5.bddRingDirectSumEquiv_decompose⟩

/-- The bounded objects form a full subcategory closed under the operations of `μVF[*]`: the
empty object, the unit, products and restrictions to definable subsets are bounded. -/
theorem definition_5_1_closure :
    (type_of% @Section5.isBounded_empty) ∧ (type_of% @Section5.isBounded_unit) ∧
      (type_of% @Section5.isBounded_product) ∧ (type_of% @Section5.isBounded_restrict) :=
  ⟨@Section5.isBounded_empty, @Section5.isBounded_unit, @Section5.isBounded_product,
    @Section5.isBounded_restrict⟩

/-- **Definition 5.1.** Tagged disjoint unions of bounded objects are bounded. -/
alias definition_5_1_isBounded_coprod := Section5.isBounded_coprod

/-- **Definition 5.1.** Tagged disjoint union of bounded objects. -/
noncomputable abbrev definition_5_1_coprod := @Section5.bddCoprod

/-- **Definition 5.1.** Tagged disjoint union induces addition in `K₊ μVF^bdd[k]`. -/
alias definition_5_1_class_coprod := Section5.bddPlusClass_coprod

/-- **Definition 5.1.** Every element of `K₊ μVF^bdd[k]` is the class of a bounded object. -/
alias definition_5_1_class_surjective := Section5.bddPlusClass_surjective

/-- **Definition 5.1.** Two bounded objects have the same positive class iff they are isomorphic. -/
alias definition_5_1_class_eq_iff_iso := Section5.bddPlusClass_eq_iff_iso

/-- **Definition 5.1.** Equal classes in `K^bdd μVF[k]` give isomorphic disjoint unions with a
common bounded summand, as used in the proof of Lemma 5.3. -/
alias definition_5_1_stable_iso := Section5.exists_bddCoprod_iso_of_bddKClass_eq

/-! ## Remark 5.2 -/

/-- **Remark 5.2.** `𝐌 = (𝔪, 0)`, `𝐎 = (𝒪, 0)`, `𝐎^× = (𝒪 \ 𝔪, 0)` are bounded and
`𝐓 = (𝔪 \ 0, -vv)` is not; `[𝐓][𝐌] = [𝐎][𝐌] + [𝐓][𝐌]` in `K₊ μVF[2]` and in `K₊ μVF[*]`; the class
of `𝐎 × 𝐌` vanishes in the groupifications; `vol_L(𝐎 × 𝐌) = q_L`, `vol_L(𝐓) = ∞`,
`vol_L(𝐓 × 𝐌) = ∞` for every `L ∈ 𝔏`; over `𝕊_ϖ` no additive map on the groupification of
`K₊ μVF[2]`, nor on the Grothendieck ring of all objects `K μVF[*]`, is induced by the `vol_L`. The `RV` side is `input_unbounded_retraction`. -/
theorem remark_5_2 :
    (type_of% @Section5.objM_bounded) ∧ (type_of% @Section5.objO_bounded) ∧
      (type_of% @Section5.objOunits_bounded) ∧ (type_of% @Section5.objT_not_bounded) ∧
      (type_of% @Section5.collapse) ∧ (type_of% @Section5.collapse_semiring) ∧
      (type_of% @Section5.collapse_groupification) ∧ (type_of% @Section5.collapse_ring) ∧
      (type_of% @Section5.codeOM_volL) ∧ (type_of% @Section5.codeT_volL) ∧
      (type_of% @Section5.codeTM_volL) ∧ (type_of% @Section5.no_vol_hom) ∧
      (type_of% @Section5.no_vol_hom_ring) :=
  ⟨@Section5.objM_bounded, @Section5.objO_bounded, @Section5.objOunits_bounded,
    @Section5.objT_not_bounded, @Section5.collapse, @Section5.collapse_semiring,
    @Section5.collapse_groupification, @Section5.collapse_ring, @Section5.codeOM_volL,
    @Section5.codeT_volL, @Section5.codeTM_volL, @Section5.no_vol_hom, @Section5.no_vol_hom_ring⟩

/-- **Remark 5.2** (over any base `𝕊`, without pointed-base or henselianity hypotheses): no
additive map on the groupification of `K₊ μVF[2]` agrees with the volume germs on the eventually
finite-volume parameter-free coded generators (even restricting to `ϖ`-independent codes). -/
alias remark_5_2_no_vol_hom := Section5.no_vol_hom_general

/-- **Remark 5.2** (over any base `𝕊`, without pointed-base or henselianity hypotheses): no
additive map on the Grothendieck ring `K μVF[*]` of all measured VF objects agrees with the
volume germs on the eventually finite-volume parameter-free coded generators (even restricting to
`ϖ`-independent codes). -/
alias remark_5_2_no_vol_hom_ring := Section5.no_vol_hom_ring_general

/-- **Input** (Forey–Yin, *Bounded integral and motivic Milnor fiber*, Proposition 4.7; proved in
diamond-integral): the retractions of the Grothendieck ring of all objects of `μRV[*]` onto its
residue part take values in a quotient in which the class of the affine line is zero (the
residue affine line `RESMeasuredReduction.affineClass`, the torus plus the point). -/
alias input_unbounded_retraction := Section5.input_unbounded_retraction

/-! ## Lemma 5.3 and Corollary 5.4 -/

/-- **Lemma 5.3.** -/
alias lemma_5_3 := Section5.bdd_cert

/-- **Lemma 5.3**, the finite-volume certificate from its proof, on its own: for a bounded object
defined by a quantifier-free code at a tuple of `𝕄`, `vol_L < ∞` is certified. -/
alias lemma_5_3_finite := Section5.bounded_finite_certified

/-- **Corollary 5.4.** -/
alias corollary_5_4 := Section5.bdd_ring_hom

/-- **Corollary 5.4** from the primitive pointed setting and the Engler–Prestel henselization
input (`input_henselization`) alone, using `Section4.pointedPaperBase` for `𝕊_ϖ = dcl(ϖ)`. -/
alias corollary_5_4_pointed := Section5.bdd_ring_hom_pointed

/-- **Corollary 5.4** (pointed specialization map): `vol : K^bdd μVF[*] → ℝ^𝔏 / 𝔉` over
`𝕊_ϖ = dcl(ϖ)` (`pointedPaperBase`), constructed from the primitive pointed setting and
`input_henselization` alone. -/
noncomputable abbrev corollary_5_4_vol_pointed := @Section5.bddVolPointed

/-- **Corollary 5.4** (pointed localization map): the unique extension of `corollary_5_4_vol_pointed`
to the localization at `[(𝔪, 0)]` over `𝕊_ϖ = dcl(ϖ)` (`pointedPaperBase`). -/
noncomputable abbrev corollary_5_4_loc_pointed := @Section5.bddVolLocPointed

/-- **Corollary 5.4** (pointed degree-zero map): the restriction of `corollary_5_4_loc_pointed` to
the degree-zero component `HomogeneousLocalization.Away` of the localization at `[(𝔪, 0)]` over
`𝕊_ϖ = dcl(ϖ)` (`pointedPaperBase`). -/
noncomputable abbrev corollary_5_4_degZero_pointed := @Section5.bddVolDegZeroPointed

/-- **Corollary 5.4** (named pointed maps): `corollary_5_4_vol_pointed`,
`corollary_5_4_loc_pointed`, and `corollary_5_4_degZero_pointed` satisfy the value law,
`[(𝔪, 0)] ↦ 1`, unique localization extension, degree-zero restriction and value formula on
`[A] / [(𝔪, 0)]^n`, nontriviality of the degree-zero component, and existence of parameter-free
quantifier-free codes. -/
alias corollary_5_4_pointed_spec := Section5.bdd_ring_hom_pointed_spec

/-- **Corollary 5.4** (degree-zero map): the specialization ring homomorphism from the
degree-zero component `HomogeneousLocalization.Away` of the localization at `[(𝔪, 0)]` to
`ℝ^𝔏 / 𝔉`. -/
noncomputable abbrev corollary_5_4_degZero := @Section5.bddVolDegZero

/-- **Corollary 5.4** (degree-zero map properties): restriction of the localization map along
`HomogeneousLocalization.val`, value on fractions `x / [(𝔪, 0)]^n` (`bddVolDegZero_mk`,
`bddVolDegZero_awayMk`), and value on bounded objects `[A] / [(𝔪, 0)]^n`
(`bddVolDegZero_class`). -/
theorem corollary_5_4_degZero_spec :
    (type_of% @Section5.bddVolDegZero_eq_comp) ∧ (type_of% @Section5.bddVolDegZero_apply) ∧
      (type_of% @Section5.bddVolDegZero_mk) ∧ (type_of% @Section5.bddVolDegZero_awayMk) ∧
      (type_of% @Section5.bddVolDegZero_class) :=
  ⟨@Section5.bddVolDegZero_eq_comp, @Section5.bddVolDegZero_apply, @Section5.bddVolDegZero_mk,
    @Section5.bddVolDegZero_awayMk, @Section5.bddVolDegZero_class⟩

/-- **After Corollary 5.4**: an ultrafilter `𝔉'` on `𝔏` containing `𝔉` exists (`Ultrafilter.of`),
and for every such `𝔉'`, the ultraproduct `ℝ^𝔏 / 𝔉'` is a field (`Filter.Germ.instField`,
`isField_ultrafilterGerm`), receiving compatible ring homomorphisms from `ℝ^𝔏 / 𝔉`,
`K^bdd μVF[*]`, its localization at `[(𝔪, 0)]`, and the degree-zero component. -/
alias corollary_5_4_field := Section5.bdd_ring_hom_to_field

/-- **After Corollary 5.4** from the primitive pointed setting and the Engler–Prestel
henselization input (`input_henselization`) alone, using `Section4.pointedPaperBase` for
`𝕊_ϖ = dcl(ϖ)`. -/
alias corollary_5_4_field_pointed := Section5.bdd_ring_hom_to_field_pointed

/-- **After Corollary 5.4**: Mathlib's `Field` instance on the ultraproduct `ℝ^𝔏 / 𝔉'` for an
ultrafilter `𝔉'` on `𝔏`. -/
noncomputable abbrev corollary_5_4_ultrafilterField := @Section5.ultrafilterGermField

/-- **After Corollary 5.4**: the canonical ring homomorphism `ℝ^𝔏 / 𝔉 → ℝ^𝔏 / 𝔉'` for an
ultrafilter `𝔉'` containing `𝔉`. -/
noncomputable abbrev corollary_5_4_germToUltrafilter := @Section5.germToUltrafilter

/-- **After Corollary 5.4**: the composite ring homomorphism `K^bdd μVF[*] → ℝ^𝔏 / 𝔉'` into the
ultraproduct field for an ultrafilter `𝔉'` containing `𝔉`. -/
noncomputable abbrev corollary_5_4_toField := @Section5.bddVolToUltrafilter

/-- **After Corollary 5.4**: the composite ring homomorphism from the localization at `[(𝔪, 0)]`
into the ultraproduct field `ℝ^𝔏 / 𝔉'`. -/
noncomputable abbrev corollary_5_4_locToField := @Section5.bddVolLocToUltrafilter

/-- **After Corollary 5.4**: the composite ring homomorphism from the degree-zero component of
the localization at `[(𝔪, 0)]` into the ultraproduct field `ℝ^𝔏 / 𝔉'`. -/
noncomputable abbrev corollary_5_4_degZeroToField := @Section5.bddVolDegZeroToUltrafilter

/-! ## Remark 5.5 -/

/-- **Remark 5.5.** For objects with `RV`-valued volume forms (`Section5.RVFormData`): the
composition of the form with `vrv` is a `Γ`-volume form (`RVFormData.toGamma`); a bijection that
preserves the `RV`-forms up to the Jacobian preserves the `Γ`-forms (`vrv_eq_of_rv_eq`,
`preservesGeneric_toGamma`; isomorphisms go to isomorphisms of `μVF[k]`, `rvFormIso_toGamma`); an
object bounded in the sense of Hrushovski–Kazhdan, Definition 8.12 (`IsHKBounded`) gives a bounded
object (`isBounded_toGamma`). The class formula here is for the map on the commutative quotient
(`forgetRV_class`). The map from the presentation by isomorphism, scissor and ordered product
relations is `remark_5_5_forget`. -/
theorem remark_5_5 :
    (type_of% @Section5.vrv_eq_of_rv_eq) ∧ (type_of% @Section5.preservesGeneric_toGamma) ∧
      (type_of% @Section5.rvFormIso_toGamma) ∧ (type_of% @Section5.isBounded_toGamma) ∧
      (type_of% @Section5.forgetRV_class) :=
  ⟨@Section5.vrv_eq_of_rv_eq, @Section5.preservesGeneric_toGamma, @Section5.rvFormIso_toGamma,
    @Section5.isBounded_toGamma, @Section5.forgetRV_class⟩

/-- **Remark 5.5.** The forgetful homomorphism from the Grothendieck ring of the bounded objects
with volume forms in `RV` to `K^bdd μVF[*]`, with source `HKBddNoncommRing`. -/
noncomputable abbrev remark_5_5_forget := @Section5.forgetRVNoncomm

/-- **Remark 5.5.** The forgetful homomorphism sends `[A]` to `[A.toGamma]`. -/
alias remark_5_5_forget_class := Section5.forgetRVNoncomm_class

/-- **Remark 5.5.** The forgetful homomorphism factors through the commutative quotient. -/
alias remark_5_5_forget_factors := Section5.forgetRVNoncomm_factors

/-- **Remark 5.5.** Swapping product factors of degrees `k` and `l` gives the factor
`[(pt, rv(-1))]^(k * l)`. -/
alias remark_5_5_product_swap := Section5.hkBddNoncommClass_product_swap

/-- **Remark 5.5 (parenthetical).** An `RV`-form object with bounded `Γ`-form image can be
re-presented as an isomorphic HK-bounded `RV`-form object. -/
alias remark_5_5_converse := Section5.rvForm_exists_hkBounded_iso_of_isBounded_toGamma

/-- **Remark 5.5 (parenthetical).** Every bounded `Γ`-form object has an isomorphic presentation
with bounded `RV` coordinates. -/
alias remark_5_5_rv_bounded := Section5.bddObj_exists_rvBounded_iso

/-- **Remark 5.5 (parenthetical).** A bounded `Γ`-form object with a definable lift of its form
to `RV^×` is isomorphic to the image of an HK-bounded `RV`-form object. -/
alias remark_5_5_lift := Section5.bddObj_exists_hkBounded_lift_of_formLift

/-- **Remark 5.5 (scope of the converse).** Over `𝕊_ϖ`, a bounded degree-zero point can have a
`Γ`-form outside `Γ(𝕊_ϖ)`, which precludes lifting the object up to isomorphism. -/
alias remark_5_5_lift_obstruction := Section5.exists_bddObj_not_iso_toGamma_pointed

/-! ## Theorem 5.6, Corollary 5.7 and the diamond inputs -/

/-- **Section 5 (§5, before Theorem 5.6).** "A definable set in `RV` is doubly bounded if the
valuations of the coordinates of its points are bounded from below and from above, and
`μRV^db[k]` is the full subcategory of `μRV[k]` of the objects `(U, f, ω)` with `U` doubly
bounded." Over any `PaperBase`, diamond-integral's `MeasuredRVObject.doublyBounded` (which also
bounds `Set.range U.object.value`) is equivalent to the paper's domain bound
`RVValueDoublyBounded U.object.domain.carrier`. -/
alias section_5_db_iff := Section5.measuredRV_doublyBounded_iff

/-- **Section 5 (§5, before Theorem 5.6).** "For `U ∈ μRV^db[k]` the object `μ𝕃 U` belongs to
`μVF^◇[k]`." Proper invariance of the lifted carrier `rvLift U.object` for any measured RV object
`U` with doubly bounded domain over a `PaperBase`. -/
alias section_5_lift_properInvariant := Section5.lift_properInvariant

/-- **Section 5 (§5, before Theorem 5.6).** "For `U ∈ μRV^db[k]` the object `μ𝕃 U` belongs to
`μVF^◇[k]`." The lifted object `μ𝕃 U : μVF^◇[k]` for any measured RV object `U` with doubly
bounded domain over a `PaperBase`. -/
noncomputable abbrev section_5_liftMeasured := @Section5.diamondLiftMeasured

/-- **Theorem 5.6** (Forey–Yin, *Bounded integral*, Theorem 7.26 and Remark 7.25; proved in
diamond-integral). -/
alias theorem_5_6 := Section5.theorem_5_6

/-- **Theorem 5.6** (gradings): the degree-`k` pieces of `K μRV^db[*]`, `K μVF^◇[*]`, and
`K μRV^db[*] / J_var` (`Section5.diamondRVPiece`, `Section5.diamondVFPiece`,
`Section5.diamondQRVPiece`), and their `GradedRing` instances. -/
noncomputable abbrev theorem_5_6_rvPiece := @Section5.diamondRVPiece
noncomputable abbrev theorem_5_6_vfPiece := @Section5.diamondVFPiece
noncomputable abbrev theorem_5_6_qrvPiece := @Section5.diamondQRVPiece
noncomputable abbrev theorem_5_6_rvGraded := @Section5.diamondRVGradedRing
noncomputable abbrev theorem_5_6_vfGraded := @Section5.diamondVFGradedRing
noncomputable abbrev theorem_5_6_qrvGraded := @Section5.diamondQRVGradedRing

/-- **Theorem 5.6** (graded lift): the bounded lift as a graded ring homomorphism
`K μRV^db[*] →+*ᵍ K μVF^◇[*]`. -/
noncomputable abbrev theorem_5_6_liftGraded := @Section5.diamondLiftGraded

/-- **Theorem 5.6** (graded bounded integral): `∫^◇ : K μVF^◇[*] →+*ᵍ K μRV^db[*] / J_var`
(`Section5.diamondIntegralGraded`) and its graded inverse on the quotient
(`Section5.diamondLiftQuotGraded`). -/
noncomputable abbrev theorem_5_6_integralGraded := @Section5.diamondIntegralGraded
noncomputable abbrev theorem_5_6_liftQuotGraded := @Section5.diamondLiftQuotGraded

/-- **Theorem 5.6** (graded homomorphism and graded isomorphism): the lift maps the degree-`k`
piece of `K μRV^db[*]` surjectively onto the degree-`k` piece of `K μVF^◇[*]` (which is the
image of `K μVF^◇[k]`), the quotient map by `J_var` preserves degrees, and `∫^◇` preserves the
grading in both directions. -/
alias theorem_5_6_graded := Section5.theorem_5_6_graded

/-- **Input** (diamond-integral): the forgetful maps from `μVF^◇[*]` and `μRV^db[*]` to the full
measured categories, compatible with isomorphisms, products, restrictions, lifts, the unit and the
empty object. -/
alias input_diamond_forgetful := Section5.input_diamond_forgetful

/-- **Input** (Forey–Yin, *Bounded integral*, Corollary 6.23; proved in diamond-integral): every
object of `μVF^◇[k]` is bounded in the sense of Definition 5.1, with a bound in `Γ(𝕊)`; its class
maps to `K^bdd μVF[*]` (`Section5.diamondToBdd`). -/
theorem input_diamond_boundedness :
    (type_of% @Section5.input_diamond_boundedness) ∧ (type_of% @Section5.diamondToBdd_ringClass) :=
  ⟨@Section5.input_diamond_boundedness, @Section5.diamondToBdd_ringClass⟩

/-- **Corollary 5.7.** -/
alias corollary_5_7 := Section5.diamond_spec

/-- **Corollary 5.7**: the specialization ring homomorphism `vol^◇ : K μVF^◇[*] → ℝ^𝔏 / 𝔉`. -/
noncomputable abbrev corollary_5_7_vol := @Section5.diamondVol

/-- **Corollary 5.7**: the specialization ring homomorphism
`ev^db : K μRV^db[*] / J_var → ℝ^𝔏 / 𝔉`. -/
noncomputable abbrev corollary_5_7_ev := @Section5.diamondEv

/-- **Corollary 5.7** (RV value law in original coordinates): for any measured RV object `U` with
doubly bounded domain (`RVValueDoublyBounded U.object.domain.carrier`), its class `objOf U`
modulo `J_var`, and any parameter-free quantifier-free code `c` realizing `forgetMRV U` in `U`'s
original coordinates, `ev_L(c)` is finite for `p_L` large and `ev^db` sends the class of `U` to
the germ of `L ↦ (ev_L c).toReal`. -/
alias corollary_5_7_rv := Section5.diamondEv_spec

/-- **Corollary 5.7** (RV value law in original chart coordinates): for any doubly bounded chart
`a` and any parameter-free quantifier-free code `c` realizing `forgetMRV (toMeasured hc a.toChart)`,
`ev_L(c)` is finite for `p_L` large and `ev^db` sends `[a] mod J_var` to the germ of
`L ↦ (ev_L c).toReal`. -/
alias corollary_5_7_rv_chart := Section5.diamondEv_spec_chart

/-- **Corollary 5.7** (bundled form with original-coordinate RV clauses taking the paper's domain
bound only). -/
alias corollary_5_7_measured := Section5.diamond_spec_measured

/-- **Corollary 5.7** from the primitive pointed setting and the Engler–Prestel henselization
input (`input_henselization`) alone, using `Section4.pointedPaperBase` for `𝕊_ϖ = dcl(ϖ)` (with
original-coordinate RV clauses taking the paper's domain bound only and existence of
parameter-free quantifier-free codes). -/
alias corollary_5_7_pointed := Section5.diamond_spec_measured_pointed

/-- **Corollary 5.7** (pointed VF specialization map): `vol^◇ : K μVF^◇[*] → ℝ^𝔏 / 𝔉` over
`𝕊_ϖ = dcl(ϖ)` (`pointedPaperBase`), constructed from the primitive pointed setting and
`input_henselization` alone. -/
noncomputable abbrev corollary_5_7_vol_pointed := @Section5.diamondVolPointed

/-- **Corollary 5.7** (pointed RV specialization map): `ev^db : K μRV^db[*] / J_var → ℝ^𝔏 / 𝔉` over
`𝕊_ϖ = dcl(ϖ)` (`pointedPaperBase`), constructed from the primitive pointed setting and
`input_henselization` alone. -/
noncomputable abbrev corollary_5_7_ev_pointed := @Section5.diamondEvPointed

/-- **Corollary 5.7** (named pointed maps): `corollary_5_7_vol_pointed` and
`corollary_5_7_ev_pointed` satisfy the VF and original-coordinate RV value laws (taking the paper's
domain bound only), `vol^◇ = ev^db ∘ ∫^◇`, and existence of parameter-free quantifier-free codes. -/
alias corollary_5_7_pointed_spec := Section5.diamond_spec_pointed_spec

/-- **After Corollary 5.7**: `K μVF^◇[*]` is not zero, and neither are its localizations at
submonoids or single classes whose images under `vol^◇` are units (via the unique extension of
`vol^◇` to the localization). -/
alias corollary_5_7_nontrivial := Section5.diamond_spec_nontrivial

/-- **After Corollary 5.7** (nontriviality) from the primitive pointed setting and the
Engler–Prestel henselization input (`input_henselization`) alone, using
`Section4.pointedPaperBase` for `𝕊_ϖ = dcl(ϖ)`. -/
alias corollary_5_7_nontrivial_pointed := Section5.diamond_spec_nontrivial_pointed

/-- **After Corollary 5.7**: `K μVF^◇[*]` is nontrivial. -/
alias corollary_5_7_ring_nontrivial := Section5.diamondRing_nontrivial

/-- **After Corollary 5.7**: the localization of `K μVF^◇[*]` at any submonoid of classes whose
images under `vol^◇` are units is nontrivial. -/
alias corollary_5_7_loc_nontrivial := Section5.diamondRing_loc_nontrivial

/-- **After Corollary 5.7**: the localization of `K μVF^◇[*]` at any class whose image under
`vol^◇` is a unit is nontrivial. -/
alias corollary_5_7_locAway_nontrivial := Section5.diamondRing_locAway_nontrivial

/-- **After Corollary 5.7**: the localization of `K μVF^◇[*]` at any set of classes whose images
under `vol^◇` are units is nontrivial. -/
alias corollary_5_7_locSet_nontrivial := Section5.diamondRing_locSet_nontrivial

/-- **After Corollary 5.7**: the bounded retraction `K μVF^◇[*] → K̄ RES[*]` of Forey–Yin
(Proposition 4.15 and Lemma 4.18, composed with `∫^◇`), defined over every base `𝕊`. -/
noncomputable abbrev corollary_5_7_retraction := @Section5.diamondRetraction

/-- **After Corollary 5.7**: the composite of the bounded retraction with
`RESOrdinaryResidueTrace.reducedTrace`, taking values in the pure residue-field Grothendieck ring
`FieldDefinableRing.Ring (ModelResidue M)`, defined over every base `𝕊`. -/
noncomputable abbrev corollary_5_7_residueTrace := @Section5.diamondResidueTrace

/-- **After Corollary 5.7** (properties of the bounded retraction over an arbitrary base):
factorization through `∫^◇` and `K μRV^db[*] / J_var`, values on lifted classes, bounded charts,
residue classes and residue charts, degree preservation on `diamondVFPiece`, surjectivity, and
the pure residue-field trace on residue charts. -/
alias corollary_5_7_retraction_spec := Section5.diamond_retraction

end SpecializingHK.PaperI
