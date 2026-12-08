import SpecializingHK.PaperI.Section5.BoundedRing
import SpecializingHK.PaperI.Section5.Certificate
import SpecializingHK.PaperI.Section5.Collapse
import SpecializingHK.PaperI.Section5.Diamond
import SpecializingHK.PaperI.Section5.DiamondSpec
import SpecializingHK.PaperI.Section5.RVForms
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
`K^bdd μVF[k]` (`Section5.piece`). -/
noncomputable abbrev definition_5_1_graded := @Section5.gradedRing

/-- The bounded objects form a full subcategory closed under the operations of `μVF[*]`: the
empty object, the unit, products and restrictions to definable subsets are bounded. -/
theorem definition_5_1_closure :
    (type_of% @Section5.isBounded_empty) ∧ (type_of% @Section5.isBounded_unit) ∧
      (type_of% @Section5.isBounded_product) ∧ (type_of% @Section5.isBounded_restrict) :=
  ⟨@Section5.isBounded_empty, @Section5.isBounded_unit, @Section5.isBounded_product,
    @Section5.isBounded_restrict⟩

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

/-! ## Remark 5.5 -/

/-- **Remark 5.5.** For objects with `RV`-valued volume forms (`Section5.RVFormData`): the
composition of the form with `vrv` is a `Γ`-volume form (`RVFormData.toGamma`); a bijection that
preserves the `RV`-forms up to the Jacobian preserves the `Γ`-forms (`vrv_eq_of_rv_eq`,
`preservesGeneric_toGamma`; isomorphisms go to isomorphisms of `μVF[k]`, `rvFormIso_toGamma`); an
object bounded in the sense of Hrushovski–Kazhdan, Definition 8.12 (`IsHKBounded`) gives a bounded
object (`isBounded_toGamma`); and there is a forgetful ring homomorphism from the Grothendieck ring
of these objects to `K^bdd μVF[*]` (`forgetRV`, `forgetRV_class`). -/
theorem remark_5_5 :
    (type_of% @Section5.vrv_eq_of_rv_eq) ∧ (type_of% @Section5.preservesGeneric_toGamma) ∧
      (type_of% @Section5.rvFormIso_toGamma) ∧ (type_of% @Section5.isBounded_toGamma) ∧
      (type_of% @Section5.forgetRV_class) :=
  ⟨@Section5.vrv_eq_of_rv_eq, @Section5.preservesGeneric_toGamma, @Section5.rvFormIso_toGamma,
    @Section5.isBounded_toGamma, @Section5.forgetRV_class⟩

/-- **Remark 5.5.** The forgetful homomorphism from the Grothendieck ring of the bounded objects
with volume forms in `RV` to `K^bdd μVF[*]`. The source `HKBddRing` is the commutative ring presented
by these objects, with isomorphisms preserving the forms up to `rv(jac)` exactly (no sign `±1`);
since products are commutative there, it is the commutative quotient of the Grothendieck ring of
oriented `RV`-forms (in which swapping two blocks of odd degree changes the form by `rv(-1)`). Any
homomorphism from a Grothendieck ring of `RV`-form objects into the commutative ring
`K^bdd μVF[*]` factors through such a quotient, and `vrv(rv(-1)) = 1`, so forgetting is compatible
with either sign convention. -/
noncomputable abbrev remark_5_5_forget := @Section5.forgetRV

/-! ## Theorem 5.6, Corollary 5.7 and the diamond inputs -/

/-- **Theorem 5.6** (Forey–Yin, *Bounded integral*, Theorem 7.26 and Remark 7.25; proved in
diamond-integral). -/
alias theorem_5_6 := Section5.theorem_5_6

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

end SpecializingHK.PaperI
