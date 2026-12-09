import SpecializingHK.PaperI.Section6.Syntax
import SpecializingHK.PaperI.Section6.LocalFields
import SpecializingHK.PaperI.Section6.RootedFilter
import SpecializingHK.PaperI.Section6.Models
import SpecializingHK.PaperI.Section6.RootBridge
import SpecializingHK.PaperI.Section6.Base
import SpecializingHK.PaperI.Section6.Elements
import SpecializingHK.PaperI.Section6.Families
import SpecializingHK.PaperI.Section6.Germs
import SpecializingHK.PaperI.Section6.Rings
import SpecializingHK.PaperI.Section6.FamiliesBC
import SpecializingHK.PaperI.Section6.FixedRoot

/-!
# Paper I, Section 6: the statements in the paper's numbering

Each declaration `SpecializingHK.PaperI.<kind>_6_<n>` (or `setup_6_*`, `intro_uniform_in_point`)
states the corresponding item or running-text claim of paper I, §6 (and the uniformity remark of
the Introduction after Theorem A). The encodings are those of the modules
`SpecializingHK.PaperI.Section6.*` (see their docstrings and the package README):

* a number field `E = ℚ(ϑ)` is encoded by the primitive integer multiple `D : PrimitivePolynomial`
  of the minimal polynomial of `ϑ` with positive leading coefficient (`D.NumberField`, bridged to
  arbitrary generators by `D.equivOfGenerator`);
* the root `ϑ` is `VF` parameter `0` in `L_RV(ϖ)` (`Params (p + 1) q`), so a set `C` over
  `𝕊_{E,ϖ}` becomes `B_C = familyBaseE D.P C` over `𝕊_ϖ`, and families over `C` become families
  over `B_C`;
* `𝔏_E` is `RootedLocalField D.P` (a `PointedLocalField` equipped with a root `theta` of `D.P`),
  and `𝔉_E` is `largePE D.P` (proper by `largePE_neBot D`, via Schur's theorem and Hensel's lemma
  in `ℚ_p`);
* hypotheses "for every `𝕄 ⊨ HEN_{0,E}` and `c ∈ C(𝕄)`" are read over henselian realizations
  (`HenRealization`) equipped with a root of `D.P` in the base (`OnRootFibres`);
* `𝕊_{E,ϖ} = dcl(ϖ, ϑ)` is `rootBase` / `rootPaperBase`, constructed from the primitive data and
  the Engler–Prestel henselization input `HenselizationInputFor (rootRatField ϖ θ)` (the same input
  as Section 4's `HenselizationInput`, at the field `E(ϖ)`);
* the fixed model `𝕌` of the last sentence of Theorem 6.3 is a `PointedAmbient` (one canonical
  model of `ACVF(0,0)` that is `κ`-saturated and strongly `κ`-homogeneous, `κ` uncountable, with
  `ϖ ∈ 𝔪 \ 0`), and `𝕊_{E,ϖ}⟨c⟩ = dcl(ϖ, ϑ, c)` in it is `ambientParamBase` /
  `ambientParamPaperBase` (`ambientGeneratedPaperBase` for `C ⊆ VF^r`).
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI

open Section2 Section4 Section5 Section6

/-! ## Introduction: uniformity in the choice of `ϖ_L` -/

/-- **Introduction, paragraph after Theorem A.** "The members of `𝔏` are the pairs `(L, ϖ_L)`, so
the number `N` in each statement serves all choices of `ϖ_L` at once, whatever the valuation of
`ϖ_L`; the same holds for every result of §§4 and 5 that is stated for all `L ∈ 𝔏` with `p_L > N`
or modulo equality for large residue characteristic."

Every Section 4 family statement (`theorem_4_11`, `theorem_4_13`, `corollary_4_15`,
`corollary_4_15_jacobian`, `corollary_4_16`, `lemma_4_4`, `lemma_4_6`, `lemma_4_7`) already has
the quantifier order `∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → …`, and every Section 4–5 germ
statement in `Filter.Germ largeP` is governed by `eventually_largeP_iff`. Because
`L : PointedLocalField` bundles a nonarchimedean local field together with an arbitrary nonzero
element `L.point` of its maximal ideal, one cutoff `N` serves every choice of `ϖ_L` simultaneously.
-/
alias intro_uniform_in_point := Section4.eventually_largeP_iff

/-! ## §6, setting and the `B_C` correspondence -/

/-- **§6, setting.** "Let `E ⊆ VF(𝕌)` be a number field, choose `ϑ` with `E = ℚ(ϑ)`, and let
`P ∈ ℤ[y]` be the primitive multiple, with positive leading coefficient, of the minimal polynomial
of `ϑ`." -/
abbrev setup_6_primitivePolynomial := @Section6.PrimitivePolynomial

/-- **§6, setting.** The number field `E = ℚ[X] / (P)` presented by the rational image of `D.P`. -/
abbrev setup_6_numberField := @Section6.PrimitivePolynomial.NumberField

/-- **§6, setting.** Identification of any field `ℚ(θ)` whose minimal polynomial is associated to
`D.P` over `ℚ` with `D.NumberField`. -/
noncomputable abbrev setup_6_equivOfGenerator := @Section6.PrimitivePolynomial.equivOfGenerator

/-- **§6, setting.** The primitive multiple of the minimal polynomial of a generator `ϑ`, with
positive leading coefficient. -/
noncomputable abbrev setup_6_ofMinpoly := @Section6.PrimitivePolynomial.ofMinpoly

/-- **§6, setting.** `ofMinpoly θ` is associated over `ℚ` to the minimal polynomial of `θ`, has
`θ` as a root, and is the only primitive polynomial with positive leading coefficient associated to
it. -/
theorem setup_6_ofMinpoly_spec :
    (type_of% @Section6.PrimitivePolynomial.ofMinpoly_associated) ∧
      (type_of% @Section6.PrimitivePolynomial.ofMinpoly_eval₂) ∧
      (type_of% @Section6.PrimitivePolynomial.eq_ofMinpoly_of_associated) :=
  ⟨@Section6.PrimitivePolynomial.ofMinpoly_associated,
    @Section6.PrimitivePolynomial.ofMinpoly_eval₂,
    @Section6.PrimitivePolynomial.eq_ofMinpoly_of_associated⟩

/-- **§6, setting.** `E = ℚ(ϑ)` is identified with the number field presented by `ofMinpoly ϑ`. -/
noncomputable abbrev setup_6_equivOfMinpoly := @Section6.PrimitivePolynomial.equivOfMinpoly

/-- **§6, setting.** "Let `𝕊_{E,ϖ} = dcl(ϑ, ϖ)`, which contains `E`." -/
noncomputable abbrev setup_6_rootBase := @Section6.rootBase

/-- **§6, setting.** `E = ℚ(ϑ) ⊆ VF(𝕊_{E,ϖ})`. -/
alias setup_6_rootField_le_rootBase := Section6.rootField_le_rootBaseVF

/-- **§6, setting.** The sentence `P(ϑ) = 0` of `L_RV(ϖ, ϑ)` (the root formula with the new
constant `ϑ`). -/
noncomputable abbrev setup_6_rootAxiom := @Section6.rootAxiom

/-- **§6, setting.** "Let `HEN_{0,E}` be the theory `HEN₀ ∪ {P(ϑ) = 0}` in the language
`L_RV(ϖ, ϑ)`." -/
noncomputable abbrev setup_6_HEN0E := @Section6.HEN0E

/-- **§6, setting.** The models of `HEN_{0,E}` are the models `(𝕄, ϖ)` of `HEN₀` with a `VF` root
`ϑ` of `P`. -/
alias setup_6_models_HEN0E_iff := Section6.models_HEN0E_rooted_iff

/-- **§6, setting.** `𝕊_{E,ϖ} = dcl(ϖ, ϑ)` packaged as a `PaperBase`, constructed from the
primitive data and `HenselizationInputFor (rootRatField ϖ θ)`. -/
noncomputable abbrev setup_6_rootPaperBase := @Section6.rootPaperBase

/-- **§6, setting.** "Let `𝔏_E` be the class of the triples `(L, ϖ_L, ϑ_L)` with `(L, ϖ_L) ∈ 𝔏`
and `P(ϑ_L) = 0`, where in positive characteristic the coefficients of `P` are read in the prime
field." -/
abbrev setup_6_rootedLocalField := @Section6.RootedLocalField

/-- **§6, setting.** "Let `𝔉_E` be the filter on `𝔏_E` generated by the sets
`{L ∈ 𝔏_E | p_L > N}`, `N ∈ ℕ`." -/
noncomputable abbrev setup_6_largePE := @Section6.largePE

/-- **§6, setting.** "The class `𝔏_E` has members of arbitrarily large residue characteristic"
(witnessed in `ℚ_p` via Schur's theorem and Hensel's lemma). -/
alias setup_6_exists_rootedLocalField_gt := Section6.exists_rootedLocalField_gt

/-- **§6, setting.** The filter `𝔉_E = largePE D.P` on `𝔏_E` is proper (`NeBot`), by Schur's
theorem and Hensel's lemma in `ℚ_p`. -/
alias setup_6_largePE_neBot := Section6.largePE_neBot

/-- **§6, setting.** "If `L` has characteristic zero then a root `ϑ_L` of `P` is the same as an
embedding `E → L`." -/
noncomputable abbrev setup_6_rootsEquivAlgHom := @Section6.PrimitivePolynomial.rootsEquivAlgHom

/-- **§6, setting.** The embedding corresponding to a characteristic-zero root `y` sends the
distinguished generator of `E` to `y`. -/
alias setup_6_rootsEquivAlgHom_apply_gen := Section6.PrimitivePolynomial.rootsEquivAlgHom_apply_gen

/-- **§6, `B_C` paragraph.** "In particular, for `L ∈ 𝔏` the roots `y ∈ L` of `P` correspond to
the members `(L, ϖ_L, y)` of `𝔏_E`." -/
noncomputable abbrev setup_6_rootedLocalFieldFiberEquiv := @Section6.rootedLocalFieldFiberEquiv

/-- **§6, `B_C` paragraph.** "A set `C` definable over `𝕊_{E,ϖ}`, given by a formula `φ_C(ϑ, z)`,
becomes the set `B_C = {(y, z) | P(y) = 0 ∧ φ_C(y, z)}` definable over `𝕊_ϖ`." -/
noncomputable abbrev setup_6_familyBaseE := @Section6.familyBaseE

/-- **§6, `B_C` paragraph.** "For `𝕄 ⊨ HEN₀`, a point `(y, c) ∈ B_C(𝕄)` is the same as a model
`(𝕄, y)` of `HEN_{0,E}` together with a point `c ∈ C(𝕄, y)`." -/
alias setup_6_holds_familyBaseE_pack_iff := Section6.holds_familyBaseE_pack_iff

/-- **§6, `B_C` paragraph.** "For `L ∈ 𝔏`, a point `(y, c) ∈ B_C(L)` is the same as a member
`(L, ϖ_L, y)` of `𝔏_E` together with a point `c ∈ C(L, ϖ_L, y)`." -/
alias setup_6_holdsAt_familyBaseE_iff := Section6.holdsAt_familyBaseE_iff

/-- **§6, `B_C` paragraph.** Bundled correspondence between families over `C` (with root as VF
parameter `0`) and families over `B_C`: quantifier-freeness of `B_C`, the `HEN₀` and local-field
point correspondences (`holds_familyBaseE_pack_iff`, `holdsAt_familyBaseE_iff`), fibre and
realization quantification equivalences (`onRootFibres_iff`, `onRootFibres_realization_iff`), the
uniform-cutoff equivalence (`eventuallyOnRoots_iff`), and agreement of syntactic and semantic roots
(`isRootAt_iff_isVFRoot`). -/
theorem setup_6_BC_correspondence :
    (type_of% @Section6.familyBaseE_isQF) ∧
      (type_of% @Section6.holds_familyBaseE_pack_iff) ∧
      (type_of% @Section6.holdsAt_familyBaseE_iff) ∧
      (type_of% @Section6.onRootFibres_iff) ∧
      (type_of% @Section6.onRootFibres_realization_iff) ∧
      (type_of% @Section6.eventuallyOnRoots_iff) ∧
      (type_of% @Section6.isRootAt_iff_isVFRoot) :=
  ⟨@Section6.familyBaseE_isQF, @Section6.holds_familyBaseE_pack_iff,
    @Section6.holdsAt_familyBaseE_iff, @Section6.onRootFibres_iff,
    @Section6.onRootFibres_realization_iff, @Section6.eventuallyOnRoots_iff,
    @Section6.isRootAt_iff_isVFRoot⟩

/-- **§6, `B_C` paragraph.** "A definable family over `C` becomes a definable family over `B_C`":
a definable family of objects of `μRV[k]` or `μVF[k]` over `C` at the fixed root `θ` (`IsRVFamilyAtRoot`,
`IsVFFamilyAtRoot`, and their quantifier-free `Paper…` forms) becomes, after guarding its domain by
`P(y) = 0`, a definable family over `B_C` (Definition 4.3, `IsFamily` / `PaperFamily` over
`familyBaseE P C`), by root-type transfer; conversely a family over `B_C` restricts to a family over
`C` at every root. -/
theorem setup_6_BC_families :
    (type_of% @Section6.isFamily_familyBaseE) ∧
      (type_of% @Section6.paperFamily_familyBaseE) ∧
      (type_of% @Section6.vf_isFamily_familyBaseE) ∧
      (type_of% @Section6.vf_paperFamily_familyBaseE) ∧
      (type_of% @Section6.isFamily_guardRootRV_familyBaseE_iff) ∧
      (type_of% @Section6.isFamily_guardRootVF_familyBaseE_iff) ∧
      (type_of% @Section6.isRVFamilyAtRoot_of_isFamily) ∧
      (type_of% @Section6.isVFFamilyAtRoot_of_isFamily) ∧
      (type_of% @Section6.guardRootRV_evL) ∧
      (type_of% @Section6.guardRootVF_volL) :=
  ⟨@Section6.isFamily_familyBaseE, @Section6.paperFamily_familyBaseE,
    @Section6.vf_isFamily_familyBaseE, @Section6.vf_paperFamily_familyBaseE,
    @Section6.isFamily_guardRootRV_familyBaseE_iff, @Section6.isFamily_guardRootVF_familyBaseE_iff,
    @Section6.isRVFamilyAtRoot_of_isFamily, @Section6.isVFFamilyAtRoot_of_isFamily,
    @Section6.guardRootRV_evL, @Section6.guardRootVF_volL⟩

/-- **Input** (Engler–Prestel, *Valued Fields*, Theorems 5.2.2, 5.2.5 and §3.2): the henselization
input for a general subfield `F ≤ VF(𝕌)` — the same input as Section 4's `input_henselization`,
instantiated at `E(ϖ) = rootRatField ϖ θ` for Lemma 6.1 (3) and Corollary 6.4. An explicit
hypothesis, not an `axiom`. -/
abbrev input_henselization_for := @Section4.HenselizationInputFor

/-! ## Lemma 6.1 -/

/-- **Lemma 6.1 (1)**, semantic form: any two models `(K₁, ϖ₁)`, `(K₂, ϖ₂)` of
`ACVF ∪ {ϖ ∈ 𝔪 \ 0}` with `VF` roots `y₁`, `y₂` of `P` satisfy the same unary `L_RV(ϖ)`-formulas
at `y₁` and `y₂`. -/
alias lemma_6_1_1_semantic := Section6.holds_iff_of_root

/-- **Lemma 6.1 (1)**, theory-level completeness: the `L_RV(ϖ, ϑ)`-theory
`ACVF ∪ {ϖ ∈ 𝔪 \ 0, P(ϑ) = 0}` (`ACVFptRoot D.P`, with the sentence `rootAxiom D.P`) is complete. -/
alias lemma_6_1_1_complete := Section6.acvfptRoot_isComplete

/-- **Lemma 6.1 (1)**, second assertion for the theory itself: every model of `HEN_{0,E}`
(`HEN0E P`, an `L_RV(ϖ, ϑ)`-structure) embeds, as an `L_RV(ϖ, ϑ)`-structure, onto a henselian
substructure of a model of `ACVFptRoot P`. -/
alias lemma_6_1_1_embedding_HEN0E := Section6.exists_henselian_embedding_HEN0E

/-- **Lemma 6.1 (1)**, second assertion: "Every model of `HEN_{0,E}` is isomorphic, as an
`L_RV(ϖ, ϑ)`-structure, to a henselian substructure of a model of this theory." -/
alias lemma_6_1_1_embedding := Section6.exists_henselian_embedding_root

/-- **Lemma 6.1 (1)**, ambient replacement with a root: every model of `HEN_{0,E}` is isomorphic to
the henselian base of a `HenRealization` carrying the root in both the base and the ambient. -/
alias lemma_6_1_1_realization := Section6.exists_henRealization_root

/-- **Lemma 6.1 (1).** "The theory `ACVF ∪ {ϖ ∈ 𝔪 \ 0, P(ϑ) = 0}` is complete. Every model of
`HEN_{0,E}` is isomorphic, as an `L_RV(ϖ, ϑ)`-structure, to a henselian substructure of a model of
this theory." Proved both semantically (`holds_iff_of_root`) and as theory-level completeness
(`acvfptRoot_isComplete` for `ACVFptRoot D.P`), together with the henselian embedding and `HenRealization` ambient
replacement (including `𝕊_{E,ϖ} ≤ 𝕄`). -/
theorem lemma_6_1_1 :
    (type_of% @Section6.holds_iff_of_root) ∧
      (type_of% @Section6.acvfptRoot_isComplete) ∧
      (type_of% @Section6.exists_henselian_embedding_HEN0E) ∧
      (type_of% @Section6.exists_henselian_embedding_root) ∧
      (type_of% @Section6.exists_henRealization_root) ∧
      (type_of% @Section6.exists_henRealization_root_with_dcl) :=
  ⟨@Section6.holds_iff_of_root, @Section6.acvfptRoot_isComplete,
    @Section6.exists_henselian_embedding_HEN0E,
    @Section6.exists_henselian_embedding_root, @Section6.exists_henRealization_root,
    @Section6.exists_henRealization_root_with_dcl⟩

/-- **Lemma 6.1 (2).** "Every root of `P` in `VF(𝕌)` is the image of `ϑ` under an automorphism of
`𝕌` over `ϖ`." -/
alias lemma_6_1_2 := Section6.root_conjugate

/-- **Lemma 6.1 (3).** "`VF(𝕊_{E,ϖ})` is the henselization of `E(ϖ)` in `VF(𝕌)`. Its value group
is `ℤ vv(ϖ)`, and its residue field is the image of `E`." Uses the Engler–Prestel input
`HenselizationInputFor (rootRatField ϖ θ)`. -/
alias lemma_6_1_3 := Section6.lemma_6_1_3

/-- **Lemma 6.1 (3)** (`PaperBase` value subgroup): `(rootPaperBase …).valueSubgroup = ℤ vv(ϖ)`. -/
alias lemma_6_1_3_valueSubgroup := Section6.rootPaperBase_valueSubgroup

/-- **Lemma 6.1 (3)** (canonical residue-field isomorphism): `E ≃+* k(𝕊_{E,ϖ})`, sending each
element of `E` to the residue of its embedded integral representative in `𝒪(𝕊_{E,ϖ})`. -/
noncomputable abbrev lemma_6_1_3_residueEquiv := @Section6.rootBase_residueEquiv

/-- **Lemma 6.1** (`\label{num:models}`): items (1), (2), and (3). -/
theorem lemma_6_1 :
    (type_of% @Section6.holds_iff_of_root) ∧
      (type_of% @Section6.acvfptRoot_isComplete) ∧
      (type_of% @Section6.exists_henselian_embedding_HEN0E) ∧
      (type_of% @Section6.exists_henselian_embedding_root) ∧
      (type_of% @Section6.exists_henRealization_root) ∧
      (type_of% @Section6.exists_henRealization_root_with_dcl) ∧
      (type_of% @Section6.root_conjugate) ∧
      (type_of% @Section6.lemma_6_1_3) :=
  ⟨@Section6.holds_iff_of_root, @Section6.acvfptRoot_isComplete,
    @Section6.exists_henselian_embedding_HEN0E,
    @Section6.exists_henselian_embedding_root, @Section6.exists_henRealization_root,
    @Section6.exists_henRealization_root_with_dcl, @Section6.root_conjugate,
    @Section6.lemma_6_1_3⟩

/-! ## Lemma 6.2 -/

/-- **Lemma 6.2** (`\label{num:elements}`). "Lemma 4.7 holds over `𝕊_{E,ϖ}`, with `L_RV(ϖ, ϑ)`,
`HEN_{0,E}`, `𝔏_E` and `𝔉_E` in place of `L_RV(ϖ)`, `HEN₀`, `𝔏` and `𝔉`. In (2) the residue of `a`
lies in `E`, and if it is `g(ϑ)/d`, with `g ∈ ℤ[y]` and `0 ≠ d ∈ ℤ`, then the residue of `a_L` is
that of `g(ϑ_L)/d` for `p_L` large." -/
alias lemma_6_2 := Section6.lemma_6_2

/-- **Lemma 6.2**, with the canonical structure derived from `𝕌 ⊨ ACVF ∪ {ϖ ∈ 𝔪 \ 0}` instead of
taken as a separate hypothesis (`root_base_spec_1'`, `root_base_spec_2'`, …). -/
alias lemma_6_2' := Section6.lemma_6_2'

/-- **Lemma 6.2**: the dependent germ ring `(∏_{T ∈ 𝔏_E} T) / 𝔉_E`. -/
noncomputable abbrev lemma_6_2_localGerm := @Section6.LocalGermE

/-- **Lemma 6.2 (1)**: unique quantifier-free definition of every `a ∈ VF(𝕊_{E,ϖ})` in every model
of `HEN_{0,E}`. -/
alias lemma_6_2_1 := Section6.root_base_spec_1

/-- **Lemma 6.2 (1)** without a separate canonical-structure hypothesis. -/
alias lemma_6_2_1' := Section6.root_base_spec_1'

/-- **Lemma 6.2 (2)**: injective ring homomorphism `VF(𝕊_{E,ϖ}) →+* LocalGermE D.P`, valuation
preservation, and residue specialization. -/
alias lemma_6_2_2 := Section6.root_base_spec_2

/-- **Lemma 6.2 (2)** without a separate canonical-structure hypothesis. -/
alias lemma_6_2_2' := Section6.root_base_spec_2'

/-- **Lemma 6.2 (2)**, residue-field form: if `a ∈ 𝒪(𝕊_{E,ϖ})` has residue equal to that of
`g(ϑ)/d` (`g ∈ ℤ[y]`, `0 ≠ d ∈ ℤ`), then eventually `a_T` and `g(ϑ_T)/d` lie in `𝒪[T]`,
`(d : 𝓀[T]) ≠ 0`, and their residues agree. -/
alias lemma_6_2_residue := Section6.root_base_spec_2_residue

/-- **Lemma 6.2 (2)**, residue-field form via `rootBase_residueEquiv`: under
`HenselizationInputFor (rootRatField ϖ θ)`, every `a ∈ 𝒪(𝕊_{E,ϖ})` has residue in `E`, presented as
`g(ϑ)/d`, specializing to the residue of `g(ϑ_T)/d` for `p_T` large. -/
alias lemma_6_2_residue_of_equiv := Section6.root_base_spec_2_residue_of_equiv

/-- **Lemma 6.2 (3)**: transfer of quantifier-free definable families of functions `X_b → Y_b` from
the fixed root `ϑ` in `𝕌` to every rooted local field of large residue characteristic. -/
alias lemma_6_2_3 := Section6.root_base_spec_3

/-- **Lemma 6.2 (3)**, graph form: transferring both uniqueness on `X_b` and
`G(ϑ, b, x, y) → X(ϑ, b, x) ∧ Y(ϑ, b, y)`. -/
alias lemma_6_2_graph := Section6.root_base_spec_3_graph

/-! ## Theorem 6.3 and the sentences after it -/

/-- **Theorem 6.3 (1).** "If `[𝐔_c]` and `[𝐕_c]` are congruent modulo `μI_sp` then there is an `N`
such that `ev_L(𝐔_c) = ev_L(𝐕_c)` for all `L ∈ 𝔏_E` with `p_L > N` and all `c ∈ C(L)`." -/
alias theorem_6_3_1 := Section6.theorem_6_3_1

/-- **Theorem 6.3 (2).** "If `∫₊^μ [𝐀_c] = [𝐔_c] / μI_sp` then there is an `N` such that
`vol_L(𝐀_c) = ev_L(𝐔_c)` for all `L ∈ 𝔏_E` with `p_L > N` and all `c ∈ C(L)`." -/
alias theorem_6_3_2 := Section6.theorem_6_3_2

/-- **Theorem 6.3 (3).** "If `𝐀_c` and `𝐃_c` are isomorphic in `μVF[k]` then there is an `N` such
that `vol_L(𝐀_c) = vol_L(𝐃_c)` for all `L ∈ 𝔏_E` with `p_L > N` and all `c ∈ C(L)`." As in
Section 4, equality of measured VF semiring classes suffices (implied by isomorphism). -/
alias theorem_6_3_3 := Section6.theorem_6_3_3

/-- **Theorem 6.3 (4).** "If `X ⊆ C × VF^k` is a definable family of sets with `dim_VF(X_c) < k`
for all `c ∈ C`, then there is an `N` such that `μ_L(X_c(L)) = 0` for all `L ∈ 𝔏_E` with `p_L > N`
and all `c ∈ C(L)`." The dimension bound is assumed at the fixed root `ϑ` and moved to every root
by root-type transfer. -/
alias theorem_6_3_4 := Section6.theorem_6_3_4

/-- **Theorem 6.3 (4)**, all-roots form: with the dimension bound assumed at every root of `P`. -/
alias theorem_6_3_4_allRoots := Section6.theorem_6_3_4_allRoots

/-- **Theorem 6.3** (`\label{num:family}`): items (1)–(4). -/
theorem theorem_6_3 :
    (type_of% @Section6.theorem_6_3_1) ∧
      (type_of% @Section6.theorem_6_3_2) ∧
      (type_of% @Section6.theorem_6_3_3) ∧
      (type_of% @Section6.theorem_6_3_4) :=
  ⟨@Section6.theorem_6_3_1, @Section6.theorem_6_3_2, @Section6.theorem_6_3_3,
    @Section6.theorem_6_3_4⟩

/-- **Theorem 6.3, first sentence after (1)–(4)** (Jacobian sentence, realization form): "The
statement that follows Corollary 4.15 holds in the same way, for families over `C` and members of
`𝔏_E`." -/
alias theorem_6_3_jacobian := Section6.theorem_6_3_jacobian

/-- **Theorem 6.3, first sentence after (1)–(4)** (Jacobian sentence, single-model form): the
ambient Jacobian, form identities and exceptional family are assumed at the fixed root `ϑ` in one
pointed model `M ⊨ ACVFpt`, and moved to every root by root-type transfer. -/
alias theorem_6_3_jacobian_single_model := Section6.theorem_6_3_jacobian_single_model

/-- **Theorem 6.3, first sentence after (1)–(4)** (Jacobian sentence, single-model all-roots
form). -/
alias theorem_6_3_jacobian_single_model_allRoots :=
  Section6.theorem_6_3_jacobian_single_model_allRoots

/-- **Theorem 6.3, first sentence after (1)–(4)** (Jacobian sentence, almost-everywhere form):
`q_L^{-ω(x, t)} = q_L^{-σ(F_c(x, t))} · q_L^{-v(J_c(x, t))}` for `haarPi`-almost every
`x ∈ (A_c)_t(L)` on rooted local fields of large residue characteristic. -/
alias theorem_6_3_jacobian_weight_ae := Section6.theorem_6_3_jacobian_weight_ae

/-- **Theorem 6.3, last sentence** (part (1)): checking the RV congruence over a smaller base in
each realization (as in Remark 4.14). -/
alias theorem_6_3_1_over_bases := Section6.theorem_6_3_1_over_bases

/-- **Theorem 6.3, last sentence** (part (2)): checking the measured integral relation over a
smaller base in each realization (as in Remark 4.14). -/
alias theorem_6_3_2_over_bases := Section6.theorem_6_3_2_over_bases

/-- **Theorem 6.3, last sentence** (part (3)): checking measured VF class equality over a smaller
base in each realization (as in Remark 4.14). -/
alias theorem_6_3_3_over_bases := Section6.theorem_6_3_3_over_bases

/-- **Theorem 6.3**, last sentence, for `C ⊆ VF^r`: the base `𝕊_ϖ⟨y, c⟩` generated by the point, a
root `y` and VF parameters `c` is a `PaperBase` of the realization contained in its base
(`generatedPaperBase`, with no henselization input), so the relations may be checked over it. -/
alias theorem_6_3_over_bases_vf := Section6.onRootFibresOverBases_of_vf

/-- **Theorem 6.3**, last sentence, general `C`: whenever `𝕊_ϖ⟨y, c⟩` is a base (`IsBase`), it is
a `PaperBase` of the realization contained in its base (`rootParamPaperBase`), so the relations may
be checked over it. -/
alias theorem_6_3_over_bases_of_isBase := Section6.onRootFibresOverBases_of_isBase

/-- **Theorem 6.3**, last sentence, the implication itself: relations over smaller bases (in the
same ambient) give the hypotheses of (1), (2), (3), by base change (Remark 4.14). -/
theorem theorem_6_3_hypotheses_of_over_bases :
    (type_of% @Section6.hypotheses_6_3_1_of_over_bases) ∧
      (type_of% @Section6.hypotheses_6_3_2_of_over_bases) ∧
      (type_of% @Section6.hypotheses_6_3_3_of_over_bases) :=
  ⟨@Section6.hypotheses_6_3_1_of_over_bases, @Section6.hypotheses_6_3_2_of_over_bases,
    @Section6.hypotheses_6_3_3_of_over_bases⟩

/-- **Theorem 6.3, last sentence.** "If `𝕊_{E,ϖ}⟨c⟩` is a base for every `c ∈ C`, for instance if
`C ⊆ VF^r`, then the hypotheses of (1)–(3) hold if the respective relations hold over these bases."
Read as Section 4's Remark 4.14 (relations checked over a smaller base in the same ambient). -/
theorem theorem_6_3_over_bases :
    (type_of% @Section6.theorem_6_3_1_over_bases) ∧
      (type_of% @Section6.theorem_6_3_2_over_bases) ∧
      (type_of% @Section6.theorem_6_3_3_over_bases) ∧
      (type_of% @Section6.onRootFibresOverBases_of_vf) :=
  ⟨@Section6.theorem_6_3_1_over_bases, @Section6.theorem_6_3_2_over_bases,
    @Section6.theorem_6_3_3_over_bases, @Section6.onRootFibresOverBases_of_vf⟩

/-- **Theorem 6.3, last sentence, at the fixed root** (part (1)): the RV congruence modulo `μI_sp`
over `𝕊_{E,ϖ}⟨c⟩ = dcl(ϖ, ϑ, c)` for every `c ∈ C(𝕌)` at the fixed root `ϑ` of the fixed model `𝕌`
gives the hypothesis of (1) in every henselian realization at every root. -/
alias theorem_6_3_1_hypotheses_of_fixed_root := Section6.hypotheses_6_3_1_of_fixed_root

/-- **Theorem 6.3, last sentence, at the fixed root** (part (2)): the measured integral relation over
`𝕊_{E,ϖ}⟨c⟩` at the fixed root gives the hypothesis of (2) in every realization. -/
alias theorem_6_3_2_hypotheses_of_fixed_root := Section6.hypotheses_6_3_2_of_fixed_root

/-- **Theorem 6.3, last sentence, at the fixed root** (part (3)): equality of measured VF classes
over `𝕊_{E,ϖ}⟨c⟩` at the fixed root gives the hypothesis of (3) in every realization. -/
alias theorem_6_3_3_hypotheses_of_fixed_root := Section6.hypotheses_6_3_3_of_fixed_root

/-- **Theorem 6.3, last sentence, at the fixed root**, in the paper's reading. "If `𝕊_{E,ϖ}⟨c⟩` is a
base for every `c ∈ C`, for instance if `C ⊆ VF^r`, then the hypotheses of (1)–(3) hold if the
respective relations hold over these bases." The relations are checked in one saturated, strongly
homogeneous pointed model `𝕌` (`PointedAmbient`), at one fixed root `ϑ` of `P`, over
`𝕊_{E,ϖ}⟨c⟩ = dcl(ϖ, ϑ, c)` for the `c ∈ C(𝕌)` (assumed to be bases); the conclusion is the
hypothesis of (1), (2), (3) in every henselian realization at every root of `P`. Instead of the
paper's automorphism of `𝕌` (Lemma 6.1(2)), the proof realizes in `𝕌` the type of each
realization's tuple over the root (Lemma 6.1(1) and saturation), and moves the relation between
the two ambient models by first-order codes of the measured isomorphisms. -/
theorem theorem_6_3_hypotheses_of_fixed_root :
    (type_of% @Section6.hypotheses_6_3_1_of_fixed_root) ∧
      (type_of% @Section6.hypotheses_6_3_2_of_fixed_root) ∧
      (type_of% @Section6.hypotheses_6_3_3_of_fixed_root) :=
  ⟨@Section6.hypotheses_6_3_1_of_fixed_root, @Section6.hypotheses_6_3_2_of_fixed_root,
    @Section6.hypotheses_6_3_3_of_fixed_root⟩

/-- **Theorem 6.3, last sentence, at the fixed root, for `C ⊆ VF^r`**: the bases `𝕊_{E,ϖ}⟨c⟩` are
bases with no hypothesis (`ambientGeneratedPaperBase`). -/
theorem theorem_6_3_hypotheses_of_fixed_root_vf :
    (type_of% @Section6.hypotheses_6_3_1_of_fixed_root_vf) ∧
      (type_of% @Section6.hypotheses_6_3_2_of_fixed_root_vf) ∧
      (type_of% @Section6.hypotheses_6_3_3_of_fixed_root_vf) :=
  ⟨@Section6.hypotheses_6_3_1_of_fixed_root_vf, @Section6.hypotheses_6_3_2_of_fixed_root_vf,
    @Section6.hypotheses_6_3_3_of_fixed_root_vf⟩

/-- **Theorem 6.3 (1)–(3) from the fixed root**: the fixed-root relations of the last sentence
composed with (1), (2), (3), for general `C` and for `C ⊆ VF^r`. -/
theorem theorem_6_3_fixed_root :
    (type_of% @Section6.theorem_6_3_1_fixed_root) ∧
      (type_of% @Section6.theorem_6_3_2_fixed_root) ∧
      (type_of% @Section6.theorem_6_3_3_fixed_root) ∧
      (type_of% @Section6.theorem_6_3_1_fixed_root_vf) ∧
      (type_of% @Section6.theorem_6_3_2_fixed_root_vf) ∧
      (type_of% @Section6.theorem_6_3_3_fixed_root_vf) :=
  ⟨@Section6.theorem_6_3_1_fixed_root, @Section6.theorem_6_3_2_fixed_root,
    @Section6.theorem_6_3_3_fixed_root, @Section6.theorem_6_3_1_fixed_root_vf,
    @Section6.theorem_6_3_2_fixed_root_vf, @Section6.theorem_6_3_3_fixed_root_vf⟩

/-- **Theorem 6.3, last sentence**: the fixed model `𝕌`, a canonical model of `ACVF(0,0)`, `κ`-saturated
and strongly `κ`-homogeneous (`κ` uncountable), with the point `ϖ ∈ 𝔪 \ 0`. -/
abbrev theorem_6_3_fixedModel := Section6.PointedAmbient

/-- **Theorem 6.3, last sentence**: `𝕊_{E,ϖ}⟨c⟩ = dcl(ϖ, ϑ, c)` in the fixed model. -/
alias theorem_6_3_fixedRootBase := Section6.ambientParamBase

/-- **Paragraph after Theorem 6.3.** "In each assertion the number `N` serves all
`(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N` at once. In particular it does not depend on the choice of
the root `ϑ_L`, that is, in characteristic zero, of the embedding `E → L`."

This is the quantifier order `∃ N : ℕ, ∀ T : RootedLocalField P, N < T.toPointedLocalField.p → …`
in `EventuallyOnRoots`, which is the conclusion of every part of Theorem 6.3. -/
noncomputable abbrev theorem_6_3_eventuallyOnRoots := @Section6.EventuallyOnRoots

/-- **Paragraph after Theorem 6.3** (filter characterization): `∀ᶠ T in largePE P, Q T` is
equivalent to `∃ N : ℕ, ∀ T : RootedLocalField P, N < T.toPointedLocalField.p → Q T`, so one cutoff
`N` serves all triples `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` (all choices of `ϖ_L` and of the root `ϑ_L`, hence
in characteristic zero of the embedding `E →ₐ[ℚ] L` via `setup_6_rootsEquivAlgHom`). -/
alias theorem_6_3_uniform_in_root := Section6.eventually_largePE_iff

/-! ## Corollary 6.4 -/

/-- **Corollary 6.4** (`\label{num:rings}`). "Over the base `𝕊_{E,ϖ}`, Corollaries 4.17, 5.4 and
5.7 hold with `𝔏_E` and `𝔉_E` in place of `𝔏` and `𝔉`. That is, the maps `ev_L` and `vol_L`,
`L ∈ 𝔏_E`, induce homomorphisms of semirings
`ev : K₊ μRV[*] / μI_sp → [0, ∞]^{𝔏_E} / 𝔉_E` and `vol : K₊ μVF[*] → [0, ∞]^{𝔏_E} / 𝔉_E`
with `vol = ev ∘ ∫₊^μ`, a homomorphism of rings `vol : K^bdd μVF[*] → ℝ^{𝔏_E} / 𝔉_E` that sends
the class of `(𝔪, 0)` to `1`, and homomorphisms of rings
`vol^◇ : K μVF^◇[*] → ℝ^{𝔏_E} / 𝔉_E` and `ev^db : K μRV^db[*] / J_var → ℝ^{𝔏_E} / 𝔉_E`
with `vol^◇ = ev^db ∘ ∫^◇`, where all the rings are taken over `𝕊_{E,ϖ}`." -/
alias corollary_6_4 := Section6.corollary_6_4

/-- **Corollary 6.4 (Corollary 4.17 part)**: the positive semiring homomorphisms `ev` and `vol`
into `[0, ∞]^{𝔏_E} / 𝔉_E` with `vol = ev ∘ ∫₊^μ` over `𝕊_{E,ϖ}`. -/
alias corollary_6_4_germ := Section6.corollary_6_4_germ

/-- **Corollary 6.4 (Corollary 5.4 part)**: the bounded ring homomorphism
`vol : K^bdd μVF[*] → ℝ^{𝔏_E} / 𝔉_E` sending `[(𝔪, 0)]` to `1`, its unique localization extension,
and nontriviality of the degree-zero component over `𝕊_{E,ϖ}`. -/
alias corollary_6_4_bdd := Section6.corollary_6_4_bdd

/-- **Corollary 6.4 (Corollary 5.7 part)**: the ring homomorphisms
`vol^◇ : K μVF^◇[*] → ℝ^{𝔏_E} / 𝔉_E` and `ev^db : K μRV^db[*] / J_var → ℝ^{𝔏_E} / 𝔉_E` with
`vol^◇ = ev^db ∘ ∫^◇` over `𝕊_{E,ϖ}` (strict-chart RV clause, via `diamond_spec_tuple`). -/
alias corollary_6_4_diamond := Section6.corollary_6_4_diamond

/-- **Corollary 6.4 (Corollary 5.7 part, measured original-coordinate form)**: the ring
homomorphisms `vol^◇` and `ev^db` with `vol^◇ = ev^db ∘ ∫^◇` over `𝕊_{E,ϖ}`, accepting any
quantifier-free code in `ϑ` realizing a measured RV object with doubly bounded domain (taking the
paper's domain bound only) or a bounded chart in its original coordinates. -/
alias corollary_6_4_diamond_measured := Section6.corollary_6_4_diamond_measured

end SpecializingHK.PaperI
