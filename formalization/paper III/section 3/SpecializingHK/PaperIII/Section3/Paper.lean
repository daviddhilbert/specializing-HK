import SpecializingHK.PaperIII.Section3.KRCForm
import SpecializingHK.PaperIII.Section3.Residue
import SpecializingHK.PaperIII.Section3.BaseChange
import SpecializingHK.PaperIII.Section3.SchwartzFamilies
import SpecializingHK.PaperIII.Section3.FnPrE
import SpecializingHK.PaperIII.Section3.Supplements
import SpecializingHK.PaperIII.Section3.Supplements2
import SpecializingHK.PaperIII.Section3.FamilyKRC
import SpecializingHK.PaperIII.Section3.FamilyKCC
import SpecializingHK.PaperIII.Section3.AfterProp37
import SpecializingHK.PaperIII.Section3.FamilyKRCLaws
import SpecializingHK.PaperIII.Section3.FamilyKCCLaws
import SpecializingHK.PaperIII.Section3.ClosureCorollaries
import SpecializingHK.PaperIII.Section3.FamilyKRCClosure
import SpecializingHK.PaperIII.Section3.FamilyKCCClosure
import SpecializingHK.PaperIII.Section3.AfterProp37Dist
import SpecializingHK.PaperIII.Section3.NoUnit
import SpecializingHK.PaperIII.Section3.FnPrEDomain
import SpecializingHK.PaperIII.Section3.AfterProp35
import SpecializingHK.PaperIII.Section3.AfterProp37Fourier
import SpecializingHK.PaperI.Section5.Paper

/-!
# Paper III, Section 3: the statements in the paper's numbering

Each declaration `SpecializingHK.PaperIII.<kind>_3_<n>` states the item of the same number of paper III,
§3 (`paper/motivic-fourier.tex`); the unnumbered results of the running text have the blueprint's names
(`defn_F_rings_*`, `base_change`, `defn_dx`, `defn_uniform_*`, `input_*`). The encodings are those of the modules
`SpecializingHK.PaperIII.Section3.*` (see their docstrings and the package README):

* the base `𝕊_ϖ` is a paper-I `PaperBase` `S` with `S.base = dcl(ϖ)`, henselian, in a saturated, strongly
  homogeneous model `M` of `ACVF(0,0)` with `M ⊨ ACVF ∪ {ϖ ∈ 𝔪 \ 0}`;
* the rings, functions, `KCC`, the Schwartz space and the distributions are Fourier-ACVF's (release v1.1.1), over
  the setting `fourierSetting hc S` whose real base is `𝕊_ϖ`;
* `ℝ^𝔏/𝔉` is `Filter.Germ largeP ℝ`, `ℂ^𝔓/𝔉` is `Filter.Germ largePP ℂ`;
* volumes in local fields are read through quantifier-free codes (Convention I.4.2) and take values in `ℝ≥0∞`.
-/

set_option autoImplicit false

namespace SpecializingHK.PaperIII

open Section3

/-! ## §3.1, the rings -/

/-- **§3.1, `K^⋄_𝕊`** (Fourier-ACVF's presentation of `K μVF^⋄[*]`). -/
abbrev defn_F_rings_KD := @Section3.KD

/-- **§3.1, `KRC_𝕊`** (Fourier-ACVF's `K^⋄_𝕊 ⧸ (u - 1)`). -/
abbrev defn_F_rings_KRC := @Section3.KRC

/-- **§3.1, the grading of `K^⋄_𝕊`** by the number of `VF`-coordinates. -/
noncomputable abbrev defn_F_rings_grading := @Section3.kdGradedRing

/-- **§3.1, `KRC` in the paper's form**: the zeroth graded piece of `K^⋄[√u][√u⁻¹]`
(`KRCAlgebra.degZeroSubring`), isomorphic to Fourier-ACVF's `KRC` (`input_krc_normalization`). -/
noncomputable abbrev defn_F_rings_degZero := @Section3.KRCAlgebra.degZeroSubring

/-- **§3.1, the elements of `KRC`** are the sums of elements `x √u⁻ᵏ` with `x` homogeneous of degree `k`. -/
alias defn_F_rings_degZero_mem := Section3.KRCAlgebra.mem_degZero_iff

/-- **Input: the normalization of `KRC`** (Fourier-ACVF's `Dehom u` against the paper's zeroth graded piece). -/
noncomputable abbrev input_krc_normalization := @Section3.krcNormalizationKD

alias input_krc_normalization_cls := Section3.krcNormalizationKD_cls

/-- **Input: the parity decomposition** of `K^⋄[√u]` (basis `1, √u`) and of relations in `KRC`. -/
theorem input_krc_parity :
    (type_of% @Section3.KRCAlgebra.sqrtRing_eq) ∧ (type_of% @Section3.KRCAlgebra.sqrtRing_unique) ∧
      (type_of% @Section3.KRCAlgebra.parity_vanish) :=
  ⟨@Section3.KRCAlgebra.sqrtRing_eq, @Section3.KRCAlgebra.sqrtRing_unique,
    @Section3.KRCAlgebra.parity_vanish⟩

/-- **§3.1, `fn(A, KRC)`** as a ring without unit (Fourier-ACVF's functions with a representative over `A`). -/
abbrev defn_F_rings_fn := @Section3.funOnSubring

/-- **§3.1, `KCC_𝕊 = fn^b(Ω)/fn^b(VF/𝒪)`** with the normalized convolution (Fourier-ACVF). -/
abbrev defn_F_rings_KCC := @FourierSection3.Bdd.KCC

/-- **§3.1, `fn(A, KCC)`** (Fourier-ACVF's `ifnAKCC`). -/
abbrev defn_F_rings_fnKCC := @FourierSection3.Bdd.ifnAKCC

/-- **§3.1, representatives** with signs (`Section3.signedRep`, Fourier-ACVF's `Rep`). -/
abbrev defn_F_rings_rep := @Section3.signedRep

/-- **§3.1, the boundedness of the objects of `μVF^⋄[k]`** (Forey–Yin, Corollary 6.23, through paper I):
paper I's `input_diamond_boundedness`. -/
alias defn_F_rings_bounded := SpecializingHK.PaperI.input_diamond_boundedness

/-- **§3.1**: objects with the same class in `K^⋄_𝕊` have the same class in `K^b μVF[k]_𝕊`. -/
alias defn_F_rings_bounded_class := Section3.diamond_class_bdd

/-- **§3.1, the rings `fn(A, KRC)` and `fn(A, KCC)` need not have a unit**: for `A = VF` (and `A = VFⁿ`, `n ≥ 1`),
every function has bounded support, the characteristic function `g` of a ball disjoint from the support of `f`
satisfies `f g = 0 ≠ g`, and there is no unit. -/
theorem defn_F_rings_no_unit :
    (type_of% @Section3.fn_VF_no_unit) ∧ (type_of% @Section3.fn_VFn_no_unit) :=
  ⟨@Section3.fn_VF_no_unit, @Section3.fn_VFn_no_unit⟩

/-- **§3.1, base change** (rings, functions, integrals, `KCC`, `fn(A, KCC)`, objects). -/
theorem base_change :
    (type_of% @Section3.base_change) ∧ (type_of% @Section3.base_change_objects) ∧
      (type_of% @Section3.base_change_morphisms) ∧ (type_of% @Section3.base_change_kcc) :=
  ⟨@Section3.base_change, @Section3.base_change_objects, @Section3.base_change_morphisms,
    @Section3.base_change_kcc⟩

/-- **§3.1, `Γ(𝕊_ϖ) = ℤ v(ϖ)`** (paper I, under its henselization input). -/
alias defn_F_rings_valueGroup := SpecializingHK.PaperI.Section4.pointedBase_valueGroup_eq

/-! ## The local setup -/

/-- **`Ψ_L`, `𝔓`, its filter, `dx = q_L^{-1/2} μ_L` and its self-duality.** -/
theorem defn_dx :
    (type_of% @Section3.dx_selfDual) ∧ (type_of% @Section3.fourierDx_indicator_integers) ∧
      (type_of% @Section3.fourierDx_indicator_maxIdeal) ∧
      (type_of% @Section3.fourierDx_fourierDx_indicator_integers) ∧
      (type_of% @Section3.eventually_largePP_iff) :=
  ⟨@Section3.dx_selfDual, @Section3.fourierDx_indicator_integers,
    @Section3.fourierDx_indicator_maxIdeal, @Section3.fourierDx_fourierDx_indicator_integers,
    @Section3.eventually_largePP_iff⟩

/-! ## Numbered statements -/

/-- **Proposition 3.1.** The ring homomorphism `sp : KRC_{𝕊_ϖ} → ℝ^𝔏/𝔉` (`Section3.sp`): its values
`(q_L^{-k/2} vol_L(𝐗))_L = (∫_{X(L)} q_L^{-ω} dx)_L` and its uniqueness. -/
theorem proposition_3_1 :
    (type_of% @Section3.sp_cls) ∧ (type_of% @Section3.sp_cls_dx) ∧ (type_of% @Section3.sp_unique) :=
  ⟨@Section3.sp_cls, @Section3.sp_cls_dx, @Section3.sp_unique⟩

/-- **The sentence after Proposition 3.1**: the other square root gives `sp ∘ ι` (`Section3.krcSign`). -/
theorem proposition_3_1_other_root :
    (type_of% @Section3.sp_other_root) ∧ (type_of% @Section3.krcSign_cls) ∧
      (type_of% @Section3.krcSign_involutive) :=
  ⟨@Section3.sp_other_root, @Section3.krcSign_cls, @Section3.krcSign_involutive⟩

/-- **The sentence after Proposition 3.5**, for the points with `v_L(ϖ_L)` of a given parity. -/
theorem proposition_3_5_not_injective :
    (type_of% @Section3.sp_not_injective_odd) ∧ (type_of% @Section3.sp_not_injective_even) :=
  ⟨@Section3.sp_not_injective_odd, @Section3.sp_not_injective_even⟩

/-- **The sentence after Proposition 3.5**, for the complex specialization `sp : KCC_{𝕊_ϖ} → ℂ^𝔓/𝔉` of Proposition
3.5 (4), the map the sentence follows, for the pairs `(L, ψ)` with `v_L(ϖ_L)` of a given parity; the formula of
Proposition 3.5 (4) determines the homomorphism (`spC_unique`). -/
theorem proposition_3_5_not_injective_KCC :
    (type_of% @Section3.spC_not_injective_odd) ∧ (type_of% @Section3.spC_not_injective_even) ∧
      (type_of% @Section3.spC_unique) :=
  ⟨@Section3.spC_not_injective_odd, @Section3.spC_not_injective_even, @Section3.spC_unique⟩

/-- **Proposition 3.5 (5), the last sentence**: for finitely many functions in `fn(A, KCC)` and finitely many
identities between them (integer polynomial expressions without constant term), the numerical identities hold for all
`L` with `p_L` larger than one bound, uniformly in `a` and `ψ`. -/
theorem proposition_3_5_5_finitely_many : type_of% @Section3.proposition_3_5_5_finite :=
  @Section3.proposition_3_5_5_finite

/-- **Proposition 3.2** (1), (2), (3). -/
theorem proposition_3_2 :
    (type_of% @Section3.proposition_3_2_1_values) ∧ (type_of% @Section3.proposition_3_2_1_q) ∧
      (type_of% @Section3.gammaNamed_ratRadius) ∧ (type_of% @Section3.proposition_3_2_2) ∧
      (type_of% @Section3.proposition_3_2_2_half) ∧ (type_of% @Section3.proposition_3_2_3) :=
  ⟨@Section3.proposition_3_2_1_values, @Section3.proposition_3_2_1_q, @Section3.gammaNamed_ratRadius,
    @Section3.proposition_3_2_2, @Section3.proposition_3_2_2_half, @Section3.proposition_3_2_3⟩

/-- **Proposition 3.3 (bridge lemma)**, with the fixed-model form used for functions. -/
theorem proposition_3_3 :
    (type_of% @Section3.proposition_3_3) ∧ (type_of% @Section3.bridge_fixed) :=
  ⟨@Section3.proposition_3_3, @Section3.bridge_fixed⟩

/-- **Corollary 3.4** (1), (2), (3), with the independence of the codes, and the same for definable families of
representatives over `𝕊_ϖ⟨c⟩`, uniformly in `c ∈ C(L)` (`corollary_3_4_*_family`). -/
theorem corollary_3_4 :
    (type_of% @Section3.corollary_3_4_1) ∧ (type_of% @Section3.corollary_3_4_2) ∧
      (type_of% @Section3.corollary_3_4_2_pint) ∧ (type_of% @Section3.corollary_3_4_2_prPerm) ∧
      (type_of% @Section3.corollary_3_4_3) ∧ (type_of% @Section3.fibre_volL_code_indep) ∧
      (type_of% @Section3.corollary_3_4_1_family_indep) ∧ (type_of% @Section3.corollary_3_4_1_family_ring) ∧
      (type_of% @Section3.corollary_3_4_2_family) ∧ (type_of% @Section3.corollary_3_4_3_family) ∧
      (type_of% @Section3.KRCFamily.exists_add_mul) ∧ (type_of% @Section3.corollary_3_4_2_family_prPerm) ∧
      (type_of% @Section3.corollary_3_4_2_family_integral) ∧ (type_of% @Section3.corollary_3_4_3_family_jac) ∧
      (type_of% @Section3.KRCFamily.exists_prPerm) ∧ (type_of% @Section3.KRCFamily.exists_integral) ∧
      (type_of% @Section3.KRCFamily.exists_affine) ∧ (type_of% @Section3.KRCFamily.exists_jac) :=
  ⟨@Section3.corollary_3_4_1, @Section3.corollary_3_4_2, @Section3.corollary_3_4_2_pint,
    @Section3.corollary_3_4_2_prPerm, @Section3.corollary_3_4_3, @Section3.fibre_volL_code_indep,
    @Section3.corollary_3_4_1_family_indep, @Section3.corollary_3_4_1_family_ring,
    @Section3.corollary_3_4_2_family, @Section3.corollary_3_4_3_family, @Section3.KRCFamily.exists_add_mul,
    @Section3.corollary_3_4_2_family_prPerm, @Section3.corollary_3_4_2_family_integral,
    @Section3.corollary_3_4_3_family_jac, @Section3.KRCFamily.exists_prPerm, @Section3.KRCFamily.exists_integral,
    @Section3.KRCFamily.exists_affine, @Section3.KRCFamily.exists_jac⟩

/-- **Corollary 3.4 (2), partial integrals over the fibres of `A`**: for `f ∈ fn(A, KRC)` and `E ⊆ [n]`,
`pr_E(f) ∈ fn(pr_E(A), KRC)`, and for `p_L` large, uniformly in `a`, its specialization at `a` is `∫_{A_a(L)} f_L dx`;
the same for definable families over `𝕊_ϖ⟨c⟩`, uniformly in `c ∈ C(L)`. -/
theorem corollary_3_4_2_domain :
    (type_of% @Section3.corollary_3_4_2_prE_domain) ∧ (type_of% @Section3.corollary_3_4_2_prE_domain_germ) ∧
      (type_of% @Section3.corollary_3_4_2_pint_domain) ∧ (type_of% @Section3.corollary_3_4_2_prPerm_domain) ∧
      (type_of% @Section3.corollary_3_4_2_family_prE_domain_closed) ∧
      (type_of% @Section3.corollary_3_4_2_family_prPerm_domain_closed) ∧
      (type_of% @Section3.corollary_3_4_2_family_pint_domain) :=
  ⟨@Section3.corollary_3_4_2_prE_domain, @Section3.corollary_3_4_2_prE_domain_germ,
    @Section3.corollary_3_4_2_pint_domain, @Section3.corollary_3_4_2_prPerm_domain,
    @Section3.corollary_3_4_2_family_prE_domain_closed, @Section3.corollary_3_4_2_family_prPerm_domain_closed,
    @Section3.corollary_3_4_2_family_pint_domain⟩

/-- **Proposition 3.5** (1)–(5), and the same for definable families of representatives over a set of parameters,
uniformly in the parameters (`proposition_3_5_family_*`). -/
theorem proposition_3_5 :
    (type_of% @Section3.proposition_3_5_1) ∧ (type_of% @Section3.proposition_3_5_2) ∧
      (type_of% @Section3.proposition_3_5_3) ∧ (type_of% @Section3.proposition_3_5_4) ∧
      (type_of% @Section3.proposition_3_5_5) ∧ (type_of% @Section3.proposition_3_5_5_hom) ∧
      (type_of% @Section3.proposition_3_5_5_slices) ∧ (type_of% @Section3.proposition_3_5_family_indep) ∧
      (type_of% @Section3.proposition_3_5_family_ring) ∧ (type_of% @Section3.proposition_3_5_family_slices) ∧
      (type_of% @Section3.KCCFamily.exists_add_mul) ∧ (type_of% @Section3.proposition_3_5_3_family) ∧
      (type_of% @Section3.proposition_3_5_4_family) ∧ (type_of% @Section3.proposition_3_5_5_family_integral) ∧
      (type_of% @Section3.KRCFamily.exists_fnOmega_mul) ∧ (type_of% @Section3.KCCFamily.exists_toKCC) ∧
      (type_of% @Section3.KCCFamily.exists_exp) ∧ (type_of% @Section3.KCCFamily.exists_integral) :=
  ⟨@Section3.proposition_3_5_1, @Section3.proposition_3_5_2, @Section3.proposition_3_5_3,
    @Section3.proposition_3_5_4, @Section3.proposition_3_5_5, @Section3.proposition_3_5_5_hom,
    @Section3.proposition_3_5_5_slices, @Section3.proposition_3_5_family_indep,
    @Section3.proposition_3_5_family_ring, @Section3.proposition_3_5_family_slices,
    @Section3.KCCFamily.exists_add_mul, @Section3.proposition_3_5_3_family, @Section3.proposition_3_5_4_family,
    @Section3.proposition_3_5_5_family_integral, @Section3.KRCFamily.exists_fnOmega_mul,
    @Section3.KCCFamily.exists_toKCC, @Section3.KCCFamily.exists_exp, @Section3.KCCFamily.exists_integral⟩

/-- **Proposition 3.6** (1)–(3), the example `𝟙̂_𝔐 = 𝐪⁻¹ 𝟙_𝒪`, and the forms for definable families
(transforms and convolutions in a subset of the variables; (1) for definable families of representatives). -/
theorem proposition_3_6 :
    (type_of% @Section3.proposition_3_6_1) ∧ (type_of% @Section3.proposition_3_6_1_radii) ∧
      (type_of% @Section3.proposition_3_6_2) ∧
      (type_of% @Section3.proposition_3_6_3) ∧ (type_of% @Section3.proposition_3_6_example) ∧
      (type_of% @Section3.proposition_3_6_2_families) ∧ (type_of% @Section3.proposition_3_6_3_families) ∧
      (type_of% @Section3.proposition_3_6_1_family) ∧ (type_of% @Section3.proposition_3_6_1_family_radii) ∧
      (type_of% @Section3.proposition_3_6_2_families_closed) ∧
      (type_of% @Section3.proposition_3_6_3_families_closed) :=
  ⟨@Section3.proposition_3_6_1, @Section3.proposition_3_6_1_radii, @Section3.proposition_3_6_2,
    @Section3.proposition_3_6_3, @Section3.proposition_3_6_example, @Section3.proposition_3_6_2_families,
    @Section3.proposition_3_6_3_families, @Section3.proposition_3_6_1_family,
    @Section3.proposition_3_6_1_family_radii, @Section3.proposition_3_6_2_families_closed,
    @Section3.proposition_3_6_3_families_closed⟩

/-- **§3.4, uniform almost integrable functions and distributions.** -/
abbrev defn_uniform_almostInt := @Section3.UniformAlmostInt

abbrev defn_uniform_dist := @Section3.UniformDist

/-- **Proposition 3.7** (1)–(3), with the extension of finitely additive functions on cubes and the independence of
the specializations from the uniform family. (3) as stated is `proposition_3_7_3_uniform`: the regular distribution of
a uniform `h` and the Fourier transform of a uniform `𝔇` are uniform (`uniformDist_dist`, `uniformDist_fourierDist`). -/
theorem proposition_3_7 :
    (type_of% @Section3.proposition_3_7_1) ∧ (type_of% @Section3.proposition_3_7_2) ∧
      (type_of% @Section3.proposition_3_7_3) ∧ (type_of% @Section3.extend_cube_additive) ∧
      (type_of% @Section3.proposition_3_7_witness_indep) ∧ (type_of% @Section3.proposition_3_7_3_uniform) ∧
      (type_of% @Section3.uniformDist_dist) ∧ (type_of% @Section3.uniformDist_fourierDist) :=
  ⟨@Section3.proposition_3_7_1, @Section3.proposition_3_7_2, @Section3.proposition_3_7_3,
    @Section3.extend_cube_additive, @Section3.proposition_3_7_witness_indep,
    @Section3.proposition_3_7_3_uniform, @Section3.uniformDist_dist, @Section3.uniformDist_fourierDist⟩

/-- **The text around Proposition 3.7**: one bounded function on `VF^× × VF^n` describes only the zero almost
integrable function; for a function or distribution that is not uniform, the argument applies on each bounded range of
boxes and radii with `N` depending on the range; the characters `exp_b` restricted to boxes, and the distributions
built from them, are uniform. -/
theorem proposition_3_7_remarks :
    (type_of% @Section3.almostInt_bounded_family_zero) ∧ (type_of% @Section3.almostInt_one_box_spec) ∧
      (type_of% @Section3.dist_bounded_range_spec) ∧ (type_of% @Section3.exp_uniform) ∧
      (type_of% @Section3.exp_dist_uniform) ∧ (type_of% @Section3.almostInt_bounded_range_dist) :=
  ⟨@Section3.almostInt_bounded_family_zero, @Section3.almostInt_one_box_spec,
    @Section3.dist_bounded_range_spec, @Section3.exp_uniform, @Section3.exp_dist_uniform,
    @Section3.almostInt_bounded_range_dist⟩

/-- **The text after Proposition 3.7, the Fourier half of (3) on a bounded range**: for a distribution `𝔇` that need
not be uniform and a bounded range of boxes and radii (the box of `e`, the radii between `v(c₁)` and `v(c₂)`), the
specialization of `fourierDist 𝔇` on that range is, for `p_L` larger than a bound depending on the range, the Fourier
transform of the specialization of `𝔇` on the dual range (`fourierDist_bounded_range_spec`; as linear functionals on
the Schwartz–Bruhat functions of the range, `fourierDist_bounded_range_linear`). -/
theorem proposition_3_7_remarks_fourier :
    (type_of% @Section3.fourierDist_bounded_range_spec) ∧
      (type_of% @Section3.fourierDist_bounded_range_linear) ∧
      (type_of% @Section3.extend_cube_additive_on_range) :=
  ⟨@Section3.fourierDist_bounded_range_spec, @Section3.fourierDist_bounded_range_linear,
    @Section3.extend_cube_additive_on_range⟩

/-- **Proposition 3.8**, with `L* ⊨ HEN₀` and the existence of the ultraproduct. -/
theorem proposition_3_8 :
    (type_of% @Section3.proposition_3_8) ∧ (type_of% @Section3.UltraPresentation.models_HEN0) ∧
      (type_of% @Section3.exists_ultraPresentation) :=
  ⟨@Section3.proposition_3_8, @Section3.UltraPresentation.models_HEN0,
    @Section3.exists_ultraPresentation⟩

/-- **Input S** (Chang–Keisler, *Model Theory*, 3rd ed., Theorem 6.1.1): `ℵ₁`-saturation of the ultraproduct. -/
alias input_saturation := Section3.UltraPresentation.aleph1Saturated

end SpecializingHK.PaperIII
