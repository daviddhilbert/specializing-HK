import SpecializingHK.PaperI.Section4.Germs
import SpecializingHK.PaperI.Section4.Convention
import SpecializingHK.PaperI.Section4.Guards
import SpecializingHK.PaperI.Section4.Families
import SpecializingHK.PaperI.Section4.Constructions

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
* "for every `𝕄 ⊨ HEN₀` and every `b ∈ B(𝕄)`" in Theorems 4.11, 4.13 and Corollaries 4.15, 4.16 is
  read over the henselian realizations `R` of the models of `HEN₀` (`HenRealization`: after Lemma 4.1
  and the replacement of `𝕌`), and the objects `𝐔_b` are the objects of the measured categories over
  `𝕄` that the codes define (`RVCode.Realizes`, `VFCode.Realizes`);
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
henselian realization. It uses the existence of saturated, strongly homogeneous elementary
extensions (`input_saturated_homogeneous_extension`). -/
alias setup_replace_U := Section4.exists_henRealization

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

/-- **Definition 4.3**, second sentence: if `𝕄 ⊨ HEN₀` and `b ∈ B(𝕄)` then the fibre is an object over
`𝕄` (`exists_realizes`), unique up to isomorphism (`Realizes.class_eq`). -/
theorem definition_4_3_objects :
    (type_of% @Section4.RVCode.exists_realizes) ∧ (type_of% @Section4.VFCode.exists_realizes) ∧
      (type_of% @Section4.RVCode.Realizes.class_eq) ∧
      (type_of% @Section4.VFCode.Realizes.class_eq) :=
  ⟨@Section4.RVCode.exists_realizes, @Section4.VFCode.exists_realizes,
    @Section4.RVCode.Realizes.class_eq, @Section4.VFCode.Realizes.class_eq⟩

/-! ## §4.2 -/

/-- **Lemma 4.4.** -/
alias lemma_4_4 := Section4.compact_cover

/-- **Definition 4.5** (certificates; certification at `(𝕄, b)`: `Section4.CertifiedAt`). -/
abbrev definition_4_5 := @Section4.IsCertificate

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

/-- **Lemma 4.8** (1), (2). -/
theorem lemma_4_8 : (type_of% @Section4.qf_guard_1) ∧ (type_of% @Section4.qf_guard_2) :=
  ⟨@Section4.qf_guard_1, @Section4.qf_guard_2⟩

/-! ## §4.3 -/

/-- **Lemma 4.9** (and the normal form from its proof, `Section4.qf_normalForm`). -/
theorem lemma_4_9 : (type_of% @Section4.borel) ∧ (type_of% @Section4.qf_normalForm) :=
  ⟨@Section4.borel, @Section4.qf_normalForm⟩

/-- **Definition 4.10** (`Section4.RVCode.evL`, `Section4.VFCode.volL`) and what follows it: equation
(4.3), equation (4.4), and additivity and multiplicativity of `ev_L` in the form used for Theorem
4.11. -/
theorem definition_4_10 :
    (type_of% @Section4.evL_one) ∧ (type_of% @Section4.evL_posR) ∧
      (type_of% @Section4.volL_lift) ∧ (type_of% @Section4.evL_eq_of_equiv) ∧
      (type_of% @Section4.evL_eq_add_mul) :=
  ⟨@Section4.evL_one, @Section4.evL_posR, @Section4.volL_lift, @Section4.evL_eq_of_equiv,
    @Section4.evL_eq_add_mul⟩

/-- **After Definition 4.10**: `ev_L` and `vol_L` are additive on disjoint unions and multiplicative on
products (for `vol_L` by Tonelli), for the codes of Convention 4.2 (`Section4.RVCode.sum`, `prod`,
`Section4.VFCode.sum`, `prod`). -/
theorem definition_4_10_laws :
    (type_of% @Section4.evL_sum) ∧ (type_of% @Section4.evL_prod) ∧
      (type_of% @Section4.volL_sum) ∧ (type_of% @Section4.volL_prod) :=
  ⟨@Section4.evL_sum, @Section4.evL_prod, @Section4.volL_sum, @Section4.volL_prod⟩

/-- **Theorem 4.11.** -/
alias theorem_4_11 := Section4.ev_isp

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

/-- **Remark 4.14.** -/
theorem remark_4_14 : (type_of% @Section4.remark_4_14_rv) ∧ (type_of% @Section4.remark_4_14_vf) :=
  ⟨@Section4.remark_4_14_rv, @Section4.remark_4_14_vf⟩

/-- **Corollary 4.15** (change of variables). -/
theorem corollary_4_15 :
    (type_of% @Section4.change_of_variables) ∧ (type_of% @Section4.change_of_variables_integral) :=
  ⟨@Section4.change_of_variables, @Section4.change_of_variables_integral⟩

/-- **Corollary 4.16.** -/
alias corollary_4_16 := Section4.null_sets

/-- **Corollary 4.17.** The homomorphisms `ev` and `vol` with `vol = ev ∘ ∫₊^μ` (`germ_hom`), where
the class of an object with a parameter-free quantifier-free code `c` goes to the germ of
`L ↦ ev_L(c)` or `L ↦ vol_L(c)`; every object over `𝕊_ϖ` has such a code
(`exists_rvCode_paramFree`, `exists_vfCode_paramFree`), so `ev` and `vol` are induced by the maps
`ev_L` and `vol_L`. -/
theorem corollary_4_17 :
    (type_of% @Section4.germ_hom) ∧ (type_of% @Section4.exists_rvCode_paramFree) ∧
      (type_of% @Section4.exists_vfCode_paramFree) :=
  ⟨@Section4.germ_hom, @Section4.exists_rvCode_paramFree, @Section4.exists_vfCode_paramFree⟩

/-! ## Inputs provided by the pinned packages -/

/-- **Input** (Tonelli, Mathlib). -/
alias input_tonelli := MeasureTheory.lintegral_prod

/-- **Input** (translation invariance of the Haar measure, Section 2). -/
alias input_haar_translation := Section2.haar_vadd

end SpecializingHK.PaperI
