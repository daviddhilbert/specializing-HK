import SpecializingHK.PaperI.Section4.PointedGerms
import SpecializingHK.PaperI.Section4.Convention
import SpecializingHK.PaperI.Section4.Guards
import SpecializingHK.PaperI.Section4.Families
import SpecializingHK.PaperI.Section4.Constructions
import SpecializingHK.PaperI.Section4.Jacobian
import SpecializingHK.PaperI.Section4.Transfer

/-!
# Paper I, Section 4: the statements in the paper's numbering

Each declaration `SpecializingHK.PaperI.<kind>_4_<n>` states the item of the same number of paper I,
§4 (blueprint names). The encodings are those of the modules `SpecializingHK.PaperI.Section4.*`
(see their docstrings and the package README):

* models of `HEN₀` are `L_RV`-structures `K` with a point `ϖ` (`Section2.Pointed K ϖ ⊨ HEN₀`); the
  class `𝔏` is Section 2's `PointedLocalField`; `p_L`, `q_L` are `L.p`, `L.q`;
* definable sets, functions and objects are given by quantifier-free `L_RV(ϖ)`-codes with parameter
  variables `Fin p ⊕ Fin q` (Convention 4.2; `PresCode`, `FormCode`, `RVCode`, `VFCode`), with a total
  semantics in every `L ∈ 𝔏`;
* "for every `𝕄 ⊨ HEN₀` and every `b ∈ B(𝕄)`" in Theorems 4.11, 4.13 and Corollary 4.15 is
  read over the henselian realizations `R` of the models of `HEN₀` (`HenRealization`: after Lemma 4.1
  and the replacement of `𝕌`), and the objects `𝐔_b` are the objects of the measured categories over
  `𝕄` that the codes define (`RVCode.Realizes`, `VFCode.Realizes`);
* the ambient-family versions of these results and the single-model version of Corollary 4.16
  use the transfers in `Section4.Transfer`;
* `ev_L`, `vol_L` take values in `ℝ≥0∞`.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI

open Section2 Section4

/-! ## §4.1 -/

/-- **§4.1, local fields as structures** (blueprint setup-local): the Haar measure `μ_L` with
`μ_L(𝔪_L) = 1`, `μ_L(aE) = q_L^{-vv(a)} μ_L(E)`, equation (4.1) `μ_L(t^♯(L)) = q_L^{-Σ vrv(t_i)}`
(Section 2); every `L ∈ 𝔏` satisfies `HEN` and `χ_p` for `p ≠ p_L`; and, under the henselization
input (Engler–Prestel), `VF(𝕊_ϖ) = F^h`, `𝕊_ϖ` is a henselian base with `Γ(𝕊_ϖ) = ℤ vv(ϖ)` and residue
field `ℚ`. -/
theorem setup_local :
    (type_of% @Section2.haar_maxIdeal) ∧ (type_of% @Section2.haar_smul) ∧
      (type_of% @Section2.haarPi_rvFibre) ∧ (type_of% @Section4.PointedLocalField.models_HEN) ∧
      (type_of% @Section4.PointedLocalField.models_chi) ∧ (type_of% @Section4.pointedBase_vf) ∧
      (type_of% @Section4.pointedBase_isHenselian) ∧ (type_of% @Section4.pointedBase_valueGroup) ∧
      (type_of% @Section4.pointedBase_residue) :=
  ⟨@Section2.haar_maxIdeal, @Section2.haar_smul, @Section2.haarPi_rvFibre,
    @Section4.PointedLocalField.models_HEN, @Section4.PointedLocalField.models_chi,
    @Section4.pointedBase_vf, @Section4.pointedBase_isHenselian,
    @Section4.pointedBase_valueGroup, @Section4.pointedBase_residue⟩

/-- **§4.1, pointed base `𝕊_ϖ` (strengthened statements)**: `𝕊_ϖ` as a `PaperBase`
(`Section4.pointedPaperBase`, constructed from the primitive pointed setting and the Engler–Prestel
henselization input alone), the value-group equalities `Γ(𝕊_ϖ) = ℤ vv(ϖ)`
(`pointedBase_valueGroup_eq`, `pointedBase_ambientValueGroup_eq`, `pointedPaperBase_valueSubgroup`),
the residue field isomorphism `ℚ ≃+* k(𝕊_ϖ)` (`pointedBase_residueEquiv`,
`pointedBase_residueField`), and the polynomial leading-term identities
`rv(P(ϖ)) = rv(a_j) rv(ϖ)^j` (`ratField_rv`, `intPoly_rv`, `rv_aeval_int_eq_leading`,
`rv_aeval_rat_eq_leading`). -/
theorem setup_pointedBase :
    (type_of% @Section4.pointedPaperBase_base) ∧
      (type_of% @Section4.pointedPaperBase_valueSubgroup) ∧
      (type_of% @Section4.pointedBase_valueGroup_eq) ∧
      (type_of% @Section4.pointedBase_ambientValueGroup_eq) ∧
      (type_of% @Section4.pointedBase_residueField) ∧
      (type_of% @Section4.ratField_rv) ∧
      (type_of% @Section4.intPoly_rv) ∧
      (type_of% @Section4.rv_aeval_int_eq_leading) ∧
      (type_of% @Section4.rv_aeval_rat_eq_leading) :=
  ⟨@Section4.pointedPaperBase_base, @Section4.pointedPaperBase_valueSubgroup,
    @Section4.pointedBase_valueGroup_eq, @Section4.pointedBase_ambientValueGroup_eq,
    @Section4.pointedBase_residueField, @Section4.ratField_rv, @Section4.intPoly_rv,
    @Section4.rv_aeval_int_eq_leading, @Section4.rv_aeval_rat_eq_leading⟩

/-- **§4.1, setup**, value group of `F = ℚ(ϖ)`: the value group of `F` is `ℤ vv(ϖ)` inside `Γ(𝕌)`,
before passing to the henselization (no `HenselizationInput` needed). -/
alias setup_4_1_ratField_valueGroup := Section4.ratField_valueGroup_eq

/-- **§4.1, setup**, residue field of `F = ℚ(ϖ)`: the residue field of `F` is canonically
isomorphic to `ℚ`, before passing to the henselization (no `HenselizationInput` needed). -/
alias setup_4_1_ratField_residueEquiv := Section4.ratField_residueEquiv

/-- **Input** (Engler–Prestel, *Valued Fields*, Theorems 5.2.2, 5.2.5 and §3.2): the henselization of
`ℚ(ϖ)` in `VF(𝕌)` is a henselian immediate extension, and extensions of valuations to normal
extensions are conjugate. An explicit hypothesis of `setup_local`, not an `axiom`. -/
abbrev input_henselization := @Section4.HenselizationInput

/-- **Lemma 4.1.** (1) `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` is complete. (2) Every model of `HEN₀` is isomorphic, as
an `L_RV(ϖ)`-structure, to a henselian substructure of a model of this theory. -/
theorem lemma_4_1 :
    ACVFpt.IsComplete ∧ (type_of% @Section4.exists_henselian_embedding) :=
  ⟨Section4.acvfpt_isComplete, @Section4.exists_henselian_embedding⟩

/-- **Input** (the henselian envelope, special-transformations' `nativeEnvelope`, used in Lemma 4.1
(2)). -/
abbrev input_henselian_envelope :=
  @SpecialTransformations.Section6.UniformNormalizedElimination.nativeEnvelope

/-- **After Lemma 4.1** (blueprint setup-replace-U): when a model `𝕄` of `HEN₀` is given, we may assume
`𝕊_ϖ ⊆ 𝕄 ⊆ 𝕌` with `𝕌` sufficiently saturated: every model of `HEN₀` is isomorphic to the base of a
henselian realization with `pointedBase R.hc R.ϖ ≤ R.S.base` (`𝕊_ϖ ⊆ 𝕄`). It uses the existence of
saturated, strongly homogeneous elementary extensions (`input_saturated_homogeneous_extension`). -/
alias setup_replace_U := Section4.exists_henRealization_pointed

/-- **Input** (existence of monster models): every nonempty structure in a language in `Type` has,
for every regular cardinal `κ`, a `κ`-saturated, strongly `κ`-homogeneous elementary extension.
Proved in fubini-theorems from Mathlib alone (no hypothesis). -/
alias input_saturated_homogeneous_extension :=
  DiamondIntegral.Section5.MonsterModels.exists_saturated_homogeneous_extension

/-- **Input** (`ℵ₁`-saturated elementary extensions, hilbert-mathlib). -/
abbrev input_saturated_extension :=
  @CountableSaturatedExtension.exists_saturated_elementary_extension

/-- **Convention 4.2.** Definable sets over `𝕊_ϖ` (and families over parameters) are given by
quantifier-free `L_RV(ϖ)`-formulas (`Section4.RVCode`, `Section4.VFCode`, forms by presentations
`Section4.PresCode`/`FormCode`, with the total semantics `PresCode.valueL`, `RVCode.weightL`); for
`K = 𝕄 ⊨ HEN₀` the set defined in `K` is the trace; for `K = L ∈ 𝔏` it depends on the formula only for
finitely many `p_L`. -/
theorem convention_4_2 :
    (type_of% @Section4.holds_substructure_iff_of_isQF) ∧
      (type_of% @Section4.eventually_holdsAt_iff) :=
  ⟨@Section4.holds_substructure_iff_of_isQF, @Section4.eventually_holdsAt_iff⟩

/-- **Definition 4.3** (definable families of objects of `μRV[k]`; for `μVF[k]`:
`Section4.VFCode.IsFamily`). -/
abbrev definition_4_3 := @Section4.RVCode.IsFamily

/-- **Definition 4.3** with **Convention 4.2** (quantifier-free definable families of objects of
`μRV[k]` over a quantifier-free parameter set `B`; for `μVF[k]`:
`Section4.VFCode.PaperFamily`). -/
abbrev definition_4_3_paper := @Section4.RVCode.PaperFamily

/-- **Definition 4.3** with **Convention 4.2** for `μVF[k]`. -/
abbrev definition_4_3_vf_paper := @Section4.VFCode.PaperFamily

/-- **Definition 4.3**, second sentence: if `𝕄 ⊨ HEN₀` and `b ∈ B(𝕄)` then the fibre is an object over
`𝕄` (`exists_realizes`), unique up to isomorphism (`Realizes.class_eq`). -/
theorem definition_4_3_objects :
    (type_of% @Section4.RVCode.exists_realizes) ∧ (type_of% @Section4.VFCode.exists_realizes) ∧
      (type_of% @Section4.RVCode.Realizes.class_eq) ∧
      (type_of% @Section4.VFCode.Realizes.class_eq) :=
  ⟨@Section4.RVCode.exists_realizes, @Section4.VFCode.exists_realizes,
    @Section4.RVCode.Realizes.class_eq, @Section4.VFCode.Realizes.class_eq⟩

/-- **Definition 4.3**, over any base `S` (`PaperBase`) containing `ϖ` and `b`, and uniqueness of
the realizing object (`RealizesIn.eq`, `Realizes.eq`, `existsUnique_realizesIn`). -/
theorem definition_4_3_objects_base :
    (type_of% @Section4.RVCode.exists_realizesIn) ∧
      (type_of% @Section4.VFCode.exists_realizesIn) ∧
      (type_of% @Section4.RVCode.existsUnique_realizesIn) ∧
      (type_of% @Section4.VFCode.existsUnique_realizesIn) ∧
      (type_of% @Section4.RVCode.RealizesIn.eq) ∧
      (type_of% @Section4.VFCode.RealizesIn.eq) ∧
      (type_of% @Section4.RVCode.Realizes.eq) ∧
      (type_of% @Section4.VFCode.Realizes.eq) :=
  ⟨@Section4.RVCode.exists_realizesIn, @Section4.VFCode.exists_realizesIn,
    @Section4.RVCode.existsUnique_realizesIn, @Section4.VFCode.existsUnique_realizesIn,
    @Section4.RVCode.RealizesIn.eq, @Section4.VFCode.RealizesIn.eq,
    @Section4.RVCode.Realizes.eq, @Section4.VFCode.Realizes.eq⟩

/-! ## §4.2 -/

/-- **Lemma 4.4.** -/
alias lemma_4_4 := Section4.compact_cover

/-- **Definition 4.5** (certificates; certification at `(𝕄, b)`: `Section4.CertifiedAt`). -/
abbrev definition_4_5 := @Section4.IsCertificate

/-- **Definition 4.5**, certification at `(𝕄, b)` for a sorted tuple `b` of `𝕄`
(`Section4.CertifiedAtSorted`; `Section4.CertifiedAt` drops the sortedness). -/
abbrev definition_4_5_certifiedAt := @Section4.CertifiedAtSorted

/-- **Lemma 4.6** (1)–(4). -/
theorem lemma_4_6 :
    (type_of% @Section4.certified_eventually) ∧ (type_of% @Section4.CertifiedAt.and) ∧
      (type_of% @Section4.CertifiedAt.of_append) ∧ (type_of% @Section4.certifiedAt_forall) :=
  ⟨@Section4.certified_eventually, @Section4.CertifiedAt.and, @Section4.CertifiedAt.of_append,
    @Section4.certifiedAt_forall⟩

/-- **Lemma 4.7** (1)–(3). -/
theorem lemma_4_7 :
    (type_of% @Section4.base_spec_1) ∧ (type_of% @Section4.base_spec_1_local) ∧
      (type_of% @Section4.base_spec_1_indep) ∧ (type_of% @Section4.base_spec_2) ∧
      (type_of% @Section4.base_spec_3) :=
  ⟨@Section4.base_spec_1, @Section4.base_spec_1_local, @Section4.base_spec_1_indep,
    @Section4.base_spec_2, @Section4.base_spec_3⟩

/-- **Lemma 4.7 (2)**, residue-field form: specialization of residues into `𝓀[L]` for `p_L` large
(excluding divisors of the denominator). -/
alias lemma_4_7_residue := Section4.base_spec_2_residue

/-- **Lemma 4.7 (3)**, graph form: transferring both uniqueness on `X_b` and
`G(b, x, y) → X(b, x) ∧ Y(b, y)`, so that `G` defines the graph of a function `X_b(L) → Y_b(L)`. -/
alias lemma_4_7_graph := Section4.base_spec_3_graph

/-- **Running text before Lemma 4.8** ("The basic source of certificates is Fact 3.2"): a
quantifier-free graph formula with parameters in a henselian base `R.S.base` that defines a
bijection `X → Y` in `R.M` defines a bijection between the traces on `R.base`, and every
quantifier-free condition `ψ(x, y)` holding on the graph in `R.M` holds on the graph in `R.base`. -/
alias remark_4_certificates_bijection := Section4.coded_bijection_base

/-- **Lemma 4.8** (1), (2). -/
theorem lemma_4_8 : (type_of% @Section4.qf_guard_1) ∧ (type_of% @Section4.qf_guard_2) :=
  ⟨@Section4.qf_guard_1, @Section4.qf_guard_2⟩

/-! ## §4.3 -/

/-- **Lemma 4.9** (and the normal form from its proof, `Section4.qf_normalForm`). -/
theorem lemma_4_9 : (type_of% @Section4.borel) ∧ (type_of% @Section4.qf_normalForm) :=
  ⟨@Section4.borel, @Section4.qf_normalForm⟩

/-- **Definition 4.10** (`Section4.RVCode.evL`, `Section4.VFCode.volL`) and what follows it: equation
(4.2), equation (4.3), and additivity and multiplicativity of `ev_L` in the form used for Theorem
4.11. -/
theorem definition_4_10 :
    (type_of% @Section4.evL_one) ∧ (type_of% @Section4.evL_posR) ∧
      (type_of% @Section4.volL_lift) ∧ (type_of% @Section4.evL_eq_of_equiv) ∧
      (type_of% @Section4.evL_eq_add_mul) :=
  ⟨@Section4.evL_one, @Section4.evL_posR, @Section4.volL_lift, @Section4.evL_eq_of_equiv,
    @Section4.evL_eq_add_mul⟩

/-- **Equation (4.2)**, middle identity: `ev_L(𝐑) = Σ_{j ≥ 1} (q_L - 1) q_L^{-j}` for every
`L ∈ 𝔏` (the series equals `1` by `Section4.tsum_posR_eq_one`). -/
alias definition_4_10_posR_series := Section4.evL_posR_series

/-- **After Definition 4.10**: `ev_L` and `vol_L` are additive on disjoint unions and multiplicative on
products (for `vol_L` by Tonelli), for the codes of Convention 4.2 (`Section4.RVCode.sum`, `prod`,
`Section4.VFCode.sum`, `prod`). -/
theorem definition_4_10_laws :
    (type_of% @Section4.evL_sum) ∧ (type_of% @Section4.evL_prod) ∧
      (type_of% @Section4.volL_sum) ∧ (type_of% @Section4.volL_prod) :=
  ⟨@Section4.evL_sum, @Section4.evL_prod, @Section4.volL_sum, @Section4.volL_prod⟩

/-- **After Definition 4.10** (Borel measurability of forms): for a quantifier-free code `A` and
fixed parameters and RV coordinates, both `x ↦ ω(x, t)` (into the countable discrete space
`ℚ ∪ {∞}`) and `x ↦ q_L^{-ω(x, t)}` are Borel measurable. -/
theorem definition_4_10_borel :
    (type_of% @Section4.measurable_formL) ∧ (type_of% @Section4.measurable_qpow_formL) :=
  ⟨@Section4.measurable_formL, @Section4.measurable_qpow_formL⟩

/-- **Theorem 4.11.** -/
alias theorem_4_11 := Section4.ev_isp

/-- **Theorem 4.11**, with the family conditions in one saturated pointed ambient model. -/
alias theorem_4_11_ambient_families := Section4.ev_isp_of_ambient_families

/-- **Lemma 4.12** (with the coded certificate `Section4.ResolutionCode.cert` and its volume
computation for general weights `Section4.ResolutionCode.volume_eq`). -/
theorem lemma_4_12 :
    (type_of% @Section4.special_cert) ∧ (type_of% @Section4.ResolutionCode.volume_eq) ∧
      (type_of% @Section4.ResolutionCode.volL_eq_evL) ∧
      (type_of% @Section4.exists_resolutionCode) :=
  ⟨@Section4.special_cert, @Section4.ResolutionCode.volume_eq,
    @Section4.ResolutionCode.volL_eq_evL, @Section4.exists_resolutionCode⟩

/-- **Theorem 4.13.** -/
alias theorem_4_13 := Section4.vol_ev

/-- **Theorem 4.13**, with the family conditions in one saturated pointed ambient model. -/
alias theorem_4_13_ambient_families := Section4.vol_ev_of_ambient_families

/-- **Remark 4.14.** -/
theorem remark_4_14 : (type_of% @Section4.remark_4_14_rv) ∧ (type_of% @Section4.remark_4_14_vf) :=
  ⟨@Section4.remark_4_14_rv, @Section4.remark_4_14_vf⟩

/-- **Corollary 4.15** (change of variables). -/
theorem corollary_4_15 :
    (type_of% @Section4.change_of_variables) ∧ (type_of% @Section4.change_of_variables_integral_no_rv) :=
  ⟨@Section4.change_of_variables, @Section4.change_of_variables_integral_no_rv⟩

/-- **Corollary 4.15**, with the family conditions in one saturated pointed ambient model. -/
alias corollary_4_15_ambient_families := Section4.change_of_variables_of_ambient_families

/-- **Corollary 4.15**, in integral notation with arbitrary RV arities. -/
alias corollary_4_15_integral := Section4.change_of_variables_integral

/-- **The sentence after Corollary 4.15**, on the coded Jacobian, forms and exceptional fibres. -/
alias corollary_4_15_jacobian := Section4.change_of_variables_jacobian

/-- **The sentence after Corollary 4.15**, single-ambient form: the ambient Jacobian, form
identities and exceptional family are assumed in one pointed ambient model `M ⊨ ACVFpt`. -/
alias corollary_4_15_jacobian_single_model := Section4.change_of_variables_jacobian_single_model

/-- **The sentence after Corollary 4.15**, almost-everywhere weight identity:
`q_L^{-ω(x, t)} = q_L^{-σ(F_b(x, t))} · q_L^{-v(J_b(x, t))}` for `haarPi`-almost every
`x ∈ (A_b)_t(L)`, using the coded values `C.mapL` and `C.jacobianL`. -/
alias corollary_4_15_jacobian_weight_ae := Section4.change_of_variables_jacobian_weight_ae

/-- **Corollary 4.16.** -/
alias corollary_4_16 := Section4.null_sets

/-- **Corollary 4.16**, with the dimension hypothesis in one pointed ambient model. -/
alias corollary_4_16_single_model := Section4.null_sets_single_model

/-- **Corollary 4.17.** The homomorphisms `ev` and `vol` with `vol = ev ∘ ∫₊^μ` (`germ_hom`), where
the class of an object with a parameter-free quantifier-free code `c` goes to the germ of
`L ↦ ev_L(c)` or `L ↦ vol_L(c)`; every object over `𝕊_ϖ` has such a code
(`exists_rvCode_paramFree`, `exists_vfCode_paramFree`), so `ev` and `vol` are induced by the maps
`ev_L` and `vol_L`. -/
theorem corollary_4_17 :
    (type_of% @Section4.germ_hom) ∧ (type_of% @Section4.exists_rvCode_paramFree) ∧
      (type_of% @Section4.exists_vfCode_paramFree) :=
  ⟨@Section4.germ_hom, @Section4.exists_rvCode_paramFree, @Section4.exists_vfCode_paramFree⟩

/-- **Corollary 4.17** from the primitive pointed setting and the Engler–Prestel henselization
input (`input_henselization`) alone, using the constructed `PaperBase` (`Section4.pointedPaperBase`)
for `𝕊_ϖ = dcl(ϖ)`. -/
alias corollary_4_17_pointed := Section4.germ_hom_pointed

/-- **Corollary 4.17** from the primitive pointed setting and `input_henselization` alone, deriving
`[CharZero (VF M)]`, the `Valued` instance (`Values.presentationValuation`) and its compatibility
from `M ⊨ ACVF(0,0)`. -/
alias corollary_4_17_pointed' := Section4.germ_hom_pointed'

/-! ## Inputs provided by the pinned packages -/

/-- **Input** (Tonelli, Mathlib). -/
alias input_tonelli := MeasureTheory.lintegral_prod

/-- **Input** (translation invariance of the Haar measure, Section 2). -/
alias input_haar_translation := Section2.haar_vadd

end SpecializingHK.PaperI
