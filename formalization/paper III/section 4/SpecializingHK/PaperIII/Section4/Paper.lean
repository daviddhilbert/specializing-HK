import SpecializingHK.PaperIII.Section4.PositivityExample
import SpecializingHK.PaperIII.Section4.Transports
import SpecializingHK.PaperIII.Section4.Weil
import SpecializingHK.PaperIII.Section4.Ramified
import SpecializingHK.PaperIII.Section4.Extensions
import SpecializingHK.PaperIII.Section4.JetFormula
import SpecializingHK.PaperIII.Section4.RelPaper
import SpecializingHK.PaperIII.Section4.RelativeK
import SpecializingHK.PaperIII.Section4.RunningText
import SpecializingHK.PaperIII.Section4.TransportsBases
import SpecializingHK.PaperIII.Section4.SettingExists
import SpecializingHK.PaperIII.Section4.InvolutionKExp
import SpecializingHK.PaperIII.Section4.CoefficientLociUniform
import SpecializingHK.PaperIII.Section4.BaseChangeKDiffers
import SpecializingHK.PaperIII.Section4.WeilRelative
import SpecializingHK.PaperIII.Section4.EvZPoints
import SpecializingHK.PaperIII.Section4.ExpPrescribedH

/-!
# Paper III, Section 4: the statements in the paper's numbering

Each declaration `SpecializingHK.PaperIII.<kind>_4_<n>` states the item of the same number of paper III,
§4 "Realization over a field of Laurent series" (`paper/motivic-fourier.tex`); the results of the running
text have descriptive names (`setup_4_*`, `cutoff_*`, `relative_class_*`, `mu_exp_*`, `ramified_*`,
`involution_*`, `finite_field_*`, `example_4_17_*`). The encodings are those of the modules
`SpecializingHK.PaperIII.Section4.*` (see their docstrings and the package README):

* `K = k((t)) ⊆ K' = k^a((t))` are embedded as henselian substructures into a saturated, strongly
  homogeneous model `M` of `ACVF(0,0)` (`LaurentSetting`); `K` is a paper-I base;
* a constructible set over `k` is a constructible subset of some `𝔸^m_k` (`ConsSet`); `𝐊_D`, `𝐊^exp_D`
  are built from reduced separated schemes of finite type over `D` with a phase (`KVar`, `KExp`), with the
  roots of `𝕃` adjoined as `ℤ[𝕃^ℚ] ⊗_{ℤ[𝕃]} K_0` (`KR`); the fibre at a scheme point `p` uses Mathlib's
  residue field `κ(p)`;
* the rings `K μVF^⋄[*]`, `KRC`, `KCC`, functions and integrals are Fourier-ACVF's (release v1.1.1), over
  the setting whose real base is `K`; in `fn(A, KCC)` the phase variable is the first coordinate;
* `RV_∞`-coordinates of objects are allowed (`γ_i = ∞` is read as residue `0`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SpecializingHK.PaperIII

open Section4

/-! ## §4, the setting -/

/-- **§4, setting.** `K = k((t))` and `K' = k^a((t))` embedded into `𝕌` as henselian substructures, `K` a
paper-I base (`Section4.LaurentSetting`). -/
abbrev setup_4_laurent := @Section4.LaurentSetting

/-- **§4, setting.** The setting exists: in a saturated, strongly homogeneous model of `ACVF(0,0)` of
saturation larger than `|k^a((t))|`, `K'` and `K` embed as valued fields onto henselian substructures, `K` a
paper-I base. -/
alias setup_4_exists := Section4.exists_laurentSetting

/-- **§4, setting.** The residue field of `K` is `k`, `Γ(K) = Γ(K') = ℤ v(t)`, the values definable over `K`
are rational, `K'` is definably closed, and the residue field `𝕂` of `𝕌` is algebraically closed and contains
`k^a`. -/
theorem setup_4 :
    (type_of% @Section4.LaurentSetting.setup_residueField) ∧
      (type_of% @Section4.LaurentSetting.setup_valueGroup) ∧
      (type_of% @Section4.LaurentSetting.setup_valueGroup') ∧
      (type_of% @Section4.LaurentSetting.setup_divisibleHull) ∧
      (type_of% @Section4.LaurentSetting.setup_K'_dclClosed) ∧
      (type_of% @Section4.LaurentSetting.setup_residue) :=
  ⟨@Section4.LaurentSetting.setup_residueField, @Section4.LaurentSetting.setup_valueGroup,
    @Section4.LaurentSetting.setup_valueGroup', @Section4.LaurentSetting.setup_divisibleHull,
    @Section4.LaurentSetting.setup_K'_dclClosed, @Section4.LaurentSetting.setup_residue⟩

/-! ## §4.1, residue sets and `ev^ℤ` -/

/-- **Lemma 4.1.** (1) Residue sets definable over a base with residue field `k` are constructible over
`k`; (2) a definable bijection between residue sets gives equal classes in `K_0(Var_k)`. -/
theorem lemma_4_1 : (type_of% @Section4.lemma_4_1_1) ∧ (type_of% @Section4.lemma_4_1_2) :=
  ⟨@Section4.lemma_4_1_1, @Section4.lemma_4_1_2⟩

/-- **Definition 4.2**, the residue sets `U_{γ,w}`. -/
abbrev definition_4_2_residueSet := @Section4.LaurentSetting.evSet

/-- **Definition 4.2**, `ev^ℤ(𝐔) = ∑_{γ,w} [U_{γ,w}] 𝕃^{-w}`. -/
noncomputable abbrev definition_4_2 := @Section4.LaurentSetting.evZ

/-- **Definition 4.2, the sum is finite.** -/
alias definition_4_2_finite := Section4.LaurentSetting.evZ_finite

/-- **After Definition 4.2**: the points of `U_{γ,w}` over `k^a` correspond to the points `u ∈ U(K′)` with
`vrv(u) = γ` and `ω_f(u) = w`, through `u ↦ u rv(t)^{-γ}`, with inverse `ξ ↦ ξ rv(t)^γ` (`γ ∈ ℤ^m`). -/
theorem definition_4_2_points : type_of% @Section4.evSet_points_bijOn :=
  @Section4.evSet_points_bijOn

/-- **Lemma 4.3.** `ev^ℤ` induces a ring homomorphism `K μRV^db[*]_K → 𝐊_k`. -/
theorem lemma_4_3 :
    (type_of% @Section4.LaurentSetting.evZRing_objectClass) :=
  @Section4.LaurentSetting.evZRing_objectClass

/-- **Lemma 4.4.** `ev^ℤ` vanishes on the generators of `J_var`, hence on `J_var`. -/
theorem lemma_4_4 :
    (type_of% @Section4.LaurentSetting.evZRing_generator) ∧
      (type_of% @Section4.LaurentSetting.evZRing_jvar) :=
  ⟨@Section4.LaurentSetting.evZRing_generator, @Section4.LaurentSetting.evZRing_jvar⟩

/-! ## §4.2, the realization -/

/-- **Theorem 4.5.** The unique ring homomorphism `μ_K` with `μ_K([𝕃𝐔]) = 𝕃^{-n/2} ev^ℤ(𝐔)`,
`μ_K(𝐜_0 𝐨_0) = 1`, and its unique extension to `KRC_K`. -/
theorem theorem_4_5 :
    (type_of% @Section4.LaurentSetting.theorem_4_5) ∧ (type_of% @Section4.LaurentSetting.muK_u) ∧
      (type_of% @Section4.LaurentSetting.muKRC_unique) :=
  ⟨@Section4.LaurentSetting.theorem_4_5, @Section4.LaurentSetting.muK_u,
    @Section4.LaurentSetting.muKRC_unique⟩

/-- **Proposition 4.6** (1)–(4), with the object `red⁻¹(Ȳ)` of (4) (`redObject`: no `RV`-coordinates, the
carrier `red⁻¹(Ȳ)`, the form `0`). -/
theorem proposition_4_6 :
    (type_of% @Section4.LaurentSetting.proposition_4_6_1) ∧
      (type_of% @Section4.LaurentSetting.proposition_4_6_2) ∧
      (type_of% @Section4.LaurentSetting.proposition_4_6_3) ∧
      (type_of% @Section4.LaurentSetting.proposition_4_6_3_half) ∧
      (type_of% @Section4.LaurentSetting.proposition_4_6_4) ∧
      (type_of% @Section4.LaurentSetting.redObject_labels) ∧
      (type_of% @Section4.LaurentSetting.redObject_mem) ∧
      (type_of% @Section4.LaurentSetting.redObject_form) :=
  ⟨@Section4.LaurentSetting.proposition_4_6_1, @Section4.LaurentSetting.proposition_4_6_2,
    @Section4.LaurentSetting.proposition_4_6_3, @Section4.LaurentSetting.proposition_4_6_3_half,
    @Section4.LaurentSetting.proposition_4_6_4, @Section4.LaurentSetting.redObject_labels,
    @Section4.LaurentSetting.redObject_mem, @Section4.LaurentSetting.redObject_form⟩

/-- **Proposition 4.7 (1)**: `μ_K` composed with the base change `KRC_𝕊 → KRC_K` from a base `𝕊 ⊆ K`
(a ring homomorphism by construction). -/
noncomputable abbrev proposition_4_7_1 := @Section4.LaurentSetting.muKRCBase

/-- **Proposition 4.7 (1)**, on `K^⋄_𝕊 → K^⋄_K`. -/
noncomputable abbrev proposition_4_7_1_KD := @Section4.LaurentSetting.muKBase

/-- **Proposition 4.7** (2) and (3). -/
theorem proposition_4_7 :
    (type_of% @Section4.LaurentSetting.proposition_4_7_2) ∧
      (type_of% @Section4.LaurentSetting.proposition_4_7_3) :=
  ⟨@Section4.LaurentSetting.proposition_4_7_2, @Section4.LaurentSetting.proposition_4_7_3⟩

/-- **Proposition 4.7 (3) and the paragraph after Example 4.12**: `μ_{K_e}` differs from `μ_K` and is not
determined by it, for every `e ≥ 2` (the disc values for `δ = -v(t)/e`), on `K^⋄_K`, `KRC_K` and `KCC_K`; the
settings `K_e` exist; the nonvanishing input is `𝕃 ≠ 1` in `𝐊_k`, by the finite-field realizations. -/
theorem proposition_4_7_3_differs :
    (type_of% @Section4.KL_one_ne_one) ∧ (type_of% @Section4.LaurentSetting.exists_ramified) ∧
      (type_of% @Section4.LaurentSetting.proposition_4_7_3_e_values) ∧
      (type_of% @Section4.LaurentSetting.muK_ramified_e_differs) ∧
      (type_of% @Section4.LaurentSetting.muK_ramified_e_not_determined) ∧
      (type_of% @Section4.LaurentSetting.muK_ramified_differs) ∧
      (type_of% @Section4.LaurentSetting.muK_ramified_not_determined) ∧
      (type_of% @Section4.LaurentSetting.muKRC_ramified_not_determined) ∧
      (type_of% @Section4.LaurentSetting.muExpK_ramified_not_determined) :=
  ⟨@Section4.KL_one_ne_one, @Section4.LaurentSetting.exists_ramified,
    @Section4.LaurentSetting.proposition_4_7_3_e_values, @Section4.LaurentSetting.muK_ramified_e_differs,
    @Section4.LaurentSetting.muK_ramified_e_not_determined, @Section4.LaurentSetting.muK_ramified_differs,
    @Section4.LaurentSetting.muK_ramified_not_determined,
    @Section4.LaurentSetting.muKRC_ramified_not_determined,
    @Section4.LaurentSetting.muExpK_ramified_not_determined⟩

/-! ## §4.3, jets, families and integrals with an additive character -/

/-- **§4.3, the fields `E_F = F((t))`** embedded in `𝕌` over `K` exist. -/
theorem setup_4_EF :
    (type_of% @Section4.LaurentSetting.exists_ext) ∧
      (type_of% @Section4.LaurentSetting.exists_ext_resField) :=
  ⟨@Section4.LaurentSetting.exists_ext, @Section4.LaurentSetting.exists_ext_resField⟩

/-- **Lemma 4.8** (1) fibre detection and (2) coefficient loci. -/
theorem lemma_4_8 :
    (type_of% @Section4.KVar.eq_of_fibre) ∧ (type_of% @Section4.LaurentSetting.lemma_4_8_2) :=
  ⟨@Section4.KVar.eq_of_fibre, @Section4.LaurentSetting.lemma_4_8_2⟩

/-- **Cutoffs** exist, and **the coefficient loci `D_{N,r}(𝐀)`** are finitely many. -/
theorem cutoff_coefficient_loci :
    (type_of% @Section4.LaurentSetting.exists_cutoff) ∧
      (type_of% @Section4.LaurentSetting.coeffLocus_finite) :=
  ⟨@Section4.LaurentSetting.exists_cutoff, @Section4.LaurentSetting.coeffLocus_finite⟩

/-- **Before Proposition 4.9, the values of the form**: for a presentation `(d, τ)` of the form over `K`, at the
points over every field `E_F` the `d`-th powers of the values lie in the value group, and the values lie in
`d^{-1}ℤ ∩ [-β, β]` for one `β` chosen before `F`. -/
theorem proposition_4_9_form_values :
    (type_of% @Section4.coefficientFormPowers_in_valueGroup_uniform) ∧
      (type_of% @Section4.coefficientFormValues_uniform) :=
  ⟨@Section4.coefficientFormPowers_in_valueGroup_uniform, @Section4.coefficientFormValues_uniform⟩

/-- **Proposition 4.9 (jet formula)**, and the independence of the cutoff from its proof. -/
theorem proposition_4_9 :
    (type_of% @Section4.LaurentSetting.proposition_4_9) ∧
      (type_of% @Section4.LaurentSetting.jetSum_cutoff_indep) :=
  ⟨@Section4.LaurentSetting.proposition_4_9, @Section4.LaurentSetting.jetSum_cutoff_indep⟩

/-- **`I_{f/D_A}`**, the relative class of a function. -/
noncomputable abbrev relative_class := @Section4.LaurentSetting.relClass

/-- **Proposition 4.10** (1), its consequences (independence of the representative, change of the
cutoff and of the box) and (2) (Fubini). -/
theorem proposition_4_10 :
    (type_of% @Section4.LaurentSetting.proposition_4_10_1) ∧
      (type_of% @Section4.LaurentSetting.relClass_eq_of_equivalent) ∧
      (type_of% @Section4.LaurentSetting.relClass_change_H) ∧
      (type_of% @Section4.LaurentSetting.relClass_change_l) ∧
      (type_of% @Section4.LaurentSetting.proposition_4_10_2) :=
  ⟨@Section4.LaurentSetting.proposition_4_10_1, @Section4.LaurentSetting.relClass_eq_of_equivalent,
    @Section4.LaurentSetting.relClass_change_H, @Section4.LaurentSetting.relClass_change_l,
    @Section4.LaurentSetting.proposition_4_10_2⟩

/-- **`μ^exp_K(Φ) = ∑ [Y, a_0 ∘ ρ]`** (the definition before Theorem 4.11). -/
noncomputable abbrev mu_exp_of := @Section4.LaurentSetting.muExpOf

/-- **Theorem 4.11**, and its base-change form. -/
theorem theorem_4_11 :
    (type_of% @Section4.LaurentSetting.theorem_4_11) ∧
      (type_of% @Section4.LaurentSetting.theorem_4_11_baseChange) :=
  ⟨@Section4.LaurentSetting.theorem_4_11, @Section4.LaurentSetting.theorem_4_11_baseChange⟩

/-- **The definition before Theorem 4.11, for a prescribed `h`**: for every `h ≥ 0` such that `Φ` vanishes outside
`t^{-h} 𝒪`, `Φ` has a representative with fibres depending only on the coset modulo `𝔐` for which `D_Φ = 𝔸^{h+1}_k`
and `H = 1` work, and every such `h` and representative give `μ^exp_K(Φ)`. -/
theorem definition_4_11_prescribed_h :
    (type_of% @Section4.LaurentSetting.existsNormalizedPhaseRep_prescribedH) ∧
      (type_of% @Section4.LaurentSetting.muExpK_eq_of_prescribedH) :=
  ⟨@Section4.LaurentSetting.existsNormalizedPhaseRep_prescribedH,
    @Section4.LaurentSetting.muExpK_eq_of_prescribedH⟩

/-- **Example 4.12.** -/
theorem example_4_12 :
    (type_of% @Section4.example_4_12_unit) ∧ (type_of% @Section4.LaurentSetting.example_4_12_weil) ∧
      (type_of% @Section4.LaurentSetting.example_4_12_half) ∧
      (type_of% @Section4.LaurentSetting.weilObject_mem) ∧
      (type_of% @Section4.LaurentSetting.weilObject_labels) ∧
      (type_of% @Section4.LaurentSetting.weilObject_form) ∧ (type_of% @Section4.LaurentSetting.weilFn_rep) :=
  ⟨@Section4.example_4_12_unit, @Section4.LaurentSetting.example_4_12_weil,
    @Section4.LaurentSetting.example_4_12_half, @Section4.LaurentSetting.weilObject_mem,
    @Section4.LaurentSetting.weilObject_labels, @Section4.LaurentSetting.weilObject_form,
    @Section4.LaurentSetting.weilFn_rep⟩

/-- **Example 4.12, the relative class**: over the coefficient `z` of `t^0` in `x`, the relative class of the
representative of `exp(u x²/2)` on `𝒪` is the point `ū z²/2` with weight `𝕃^{-1/2}` (`weilRelativeClass`: the weight
of one `x`-jet times `μ^exp_{/D}` of Proposition 4.15). -/
theorem example_4_12_relative : type_of% @Section4.LaurentSetting.example_4_12_weil_relative :=
  @Section4.LaurentSetting.example_4_12_weil_relative

/-- **After Example 4.12**: for `k ⊆ k'`, relative classes, `μ^exp_K` and `μ^exp_{/D_A}` are compatible
with base change (`KR.baseChangeAff`, determined by its fibres). -/
theorem base_change_residue_field :
    (type_of% @Section4.KR.baseChangeAff_fibre) ∧
      (type_of% @Section4.LaurentSetting.relClass_baseChange) ∧
      (type_of% @Section4.LaurentSetting.muExpK_baseChange) ∧
      (type_of% @Section4.LaurentSetting.muExpRel_baseChange) :=
  ⟨@Section4.KR.baseChangeAff_fibre, @Section4.LaurentSetting.relClass_baseChange,
    @Section4.LaurentSetting.muExpK_baseChange, @Section4.LaurentSetting.muExpRel_baseChange⟩

/-- **The object `R_e(𝐀) = (R_e(A), ω^{R_e})`** before Proposition 4.13. -/
theorem ramified_object :
    (type_of% @Section4.LaurentSetting.ramObject_labels) ∧
      (type_of% @Section4.LaurentSetting.ramObject_mem) ∧
      (type_of% @Section4.LaurentSetting.ramObject_form) :=
  ⟨@Section4.LaurentSetting.ramObject_labels, @Section4.LaurentSetting.ramObject_mem,
    @Section4.LaurentSetting.ramObject_form⟩

/-- **Proposition 4.13.** -/
alias proposition_4_13 := Section4.LaurentSetting.proposition_4_13

/-- **The claim after Proposition 4.13** for `K_e`, and the remarks after it. -/
theorem ramified_e :
    (type_of% @Section4.LaurentSetting.ramified_e) ∧
      (type_of% @Section4.LaurentSetting.proposition_4_13_examples) ∧
      (type_of% @Section4.LaurentSetting.rv_sqrt_t_points) :=
  ⟨@Section4.LaurentSetting.ramified_e, @Section4.LaurentSetting.proposition_4_13_examples,
    @Section4.LaurentSetting.rv_sqrt_t_points⟩

/-! ## §4.4, relative classes with exponentials

The statements below are the paper's, for a single pair `(l_A, H_A)` (two blocks in (3), the
variables of `A` first). The general forms, with a bound and a cutoff per variable and, in (3),
Fourier-ACVF's order of the variables, are `Section4.LaurentSetting.proposition_4_15_*` in
`Rel.lean`; the statements here are their corollaries. -/

section Relative

open FirstOrder FirstOrder.Language AlgebraicGeometry CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open FourierSection3.Bdd (IFn integralIFn)
open FourierSection4.Bdd (valueKCC mulIFn)

/-- **§4.4, before Lemma 4.14**: the fibre at a point `p` is a ring homomorphism
`𝐊^exp_D → 𝐊^exp_{κ(p)}`. -/
noncomputable abbrev relative_fibre := @Section4.KR.fibre

/-- **§4.4, before Lemma 4.14**: the pull-back `ρ^*` is a ring homomorphism. -/
noncomputable abbrev relative_pull := @Section4.KR.pull

/-- **§4.4, before Lemma 4.14**: the push-forward `ρ_!`. -/
noncomputable abbrev relative_push := @Section4.KR.push

/-- **§4.4, before Lemma 4.14**: `ρ_![Y → D', g] = [Y → D, g]`; the fibre of `ρ^* x` at `p'` is the
fibre of `x` at `ρ(p')` extended to `κ(p')`; the fibre of `ρ_! x` at `p` is the push-forward to the
point of the restriction of `x` to the fibre `ρ⁻¹(p)`, a constructible set over `κ(p)`. -/
theorem relative_setup :
    (type_of% @Section4.KR.push_ι_cls) ∧ (type_of% @Section4.KR.fibre_pull) ∧
      (type_of% @Section4.KR.restrictFibre_fibre) ∧ (type_of% @Section4.KR.fibre_push) :=
  ⟨@Section4.KR.push_ι_cls, @Section4.KR.fibre_pull, @Section4.KR.restrictFibre_fibre,
    @Section4.KR.fibre_push⟩

/-- **Lemma 4.14.** Two elements of `𝐊^exp_D` whose fibres agree at every point `p` of `D` are equal. -/
alias lemma_4_14 := Section4.KExp.eq_of_fibre

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : Section4.LaurentSetting k M)

open Section4 in
/-- **`(l_A, H_A)` works for `f`** (a representative and `l_Φ ≤ 0 < H_Φ`, `N` exist), with
`D_A = 𝔸^{m(H_A - l_A)}` the coefficient space of the box `Box.const m l_A H_A`. -/
theorem works_setup (m : ℕ) (lA HA : ℤ) (hA : lA < HA) :
    (Section4.LaurentSetting.Box.const m lA HA hA).dim = m * (HA - lA).toNat :=
  Section4.LaurentSetting.Box.const_dim m lA HA hA

/-- **§4.4**: if `(l_A, H_A)` works for `f`, so does `(l'_A, H'_A)` for `l'_A ≤ l_A`, `H'_A ≥ H_A`. -/
theorem works_mono {m : ℕ} (f : IFn L.SetK m) {lA HA lA' HA' : ℤ} (hA : lA < HA)
    (hA' : lA' < HA') (hl : lA' ≤ lA) (hH : HA ≤ HA')
    (h : L.Works f (Section4.LaurentSetting.Box.const m lA HA hA)) :
    L.Works f (Section4.LaurentSetting.Box.const m lA' HA' hA') :=
  L.works_mono f hA hA' hl hH h

/-- **§4.4**: some pair works for every `f`. -/
theorem exists_works {m : ℕ} (f : IFn L.SetK m) :
    ∃ (lA HA : ℤ) (hA : lA < HA), L.Works f (Section4.LaurentSetting.Box.const m lA HA hA) :=
  L.exists_works f

/-- **`μ^exp_{/D_A}(f) = 𝕃^{1 - H_Φ} P(I_{f̃/(D_A × D_Φ)})`**, for a chosen representative and
choices; by `proposition_4_15_1_indep` every choice gives it. -/
noncomputable abbrev mu_exp_rel := @Section4.LaurentSetting.muExpRel

/-- **Proposition 4.15 (1).** The fibre of `μ^exp_{/D_A}(f)` at a point `p` of `D_A` is
`μ^exp_{E_κ(p)}(f(a_p))`, for every embedding `E_κ(p)` of `κ(p)((t))` into `𝕌` over `K` (such
embeddings exist: `Section4.LaurentSetting.exists_ext_resField`). -/
theorem proposition_4_15_1 {m : ℕ} (f : IFn L.SetK m) (lA HA : ℤ) (hA : lA < HA)
    (h : L.Works f (Section4.LaurentSetting.Box.const m lA HA hA))
    (p : (Section4.LaurentSetting.coeffSpace (k := k)
      (Section4.LaurentSetting.Box.const m lA HA hA)).carrier)
    (E : L.Ext (Section4.ResField (Section4.LaurentSetting.Box.const m lA HA hA).dim p.1)) :
    Section4.KR.fibre p (L.muExpRel f _ h) =
      E.LF.muExpK (FourierSection5.Bdd.kccBc (L.ext0_pointTuple_subset p.1 E)
        (valueKCC f (L.pointTuple p.1 E))) :=
  L.proposition_4_15_1 f _ h p E

/-- **Proposition 4.15 (1), independence.** For every representative and every `l_Φ ≤ 0 < H_Φ` and
`N` witnessing that `(l_A, H_A)` works, `𝕃^{1 - H_Φ} P(I_{f̃/(D_A × D_Φ)})` computed from them is
`μ^exp_{/D_A}(f)`. -/
theorem proposition_4_15_1_indep {m : ℕ} (f : IFn L.SetK m) (lA HA : ℤ) (hA : lA < HA)
    (h : L.Works f (Section4.LaurentSetting.Box.const m lA HA hA))
    (d : L.WorkData f (Section4.LaurentSetting.Box.const m lA HA hA)) :
    L.muExpRel f _ h = L.muExpRelOf d.R _ d.lΦ d.HΦ d.hΦ d.hl d.hH d.l' d.N :=
  L.proposition_4_15_1_indep f _ h d

/-- **Proposition 4.15 (1), `m = 0`.** `μ^exp_{/D_A}(f) = μ^exp_K(f)`. -/
theorem proposition_4_15_1_point (f : IFn L.SetK 0) (lA HA : ℤ) (hA : lA < HA)
    (h : L.Works f (Section4.LaurentSetting.Box.const 0 lA HA hA)) :
    L.muExpRel f _ h = L.muExpK (FourierSection5.Bdd.kccBc
      (FourierSection5.Bdd.ext0_le_self Fin.elim0 (fun i => i.elim0)) (valueKCC f Fin.elim0)) :=
  L.proposition_4_15_1_point f _ h

/-- **Proposition 4.15 (1), `H_A ↦ H'_A > H_A`**: the pull-back along the truncation `D'_A → D_A`. -/
theorem proposition_4_15_1_H {m : ℕ} (f : IFn L.SetK m) (lA HA HA' : ℤ) (hA : lA < HA)
    (hA' : lA < HA') (hH : HA < HA') (h : L.Works f (Section4.LaurentSetting.Box.const m lA HA hA)) :
    ∃ h' : L.Works f (Section4.LaurentSetting.Box.const m lA HA' hA'),
      L.muExpRel f _ h' = Section4.KR.pull (Section4.LaurentSetting.truncation
        (Section4.LaurentSetting.Box.const m lA HA hA) (Section4.LaurentSetting.Box.const m lA HA' hA')
        rfl (fun _ => hH.le)) (L.muExpRel f _ h) :=
  L.proposition_4_15_1_H f (Section4.LaurentSetting.Box.const m lA HA hA)
    (Section4.LaurentSetting.Box.const m lA HA' hA') rfl (fun _ => hH.le) h

/-- **Proposition 4.15 (1), `l_A ↦ l'_A < l_A`**: the push-forward along the embedding `D_A → D'_A`
setting the new coefficients to `0`. -/
theorem proposition_4_15_1_l {m : ℕ} (f : IFn L.SetK m) (lA lA' HA : ℤ) (hA : lA < HA)
    (hA' : lA' < HA) (hl : lA' < lA) (h : L.Works f (Section4.LaurentSetting.Box.const m lA HA hA)) :
    ∃ h' : L.Works f (Section4.LaurentSetting.Box.const m lA' HA hA'),
      L.muExpRel f _ h' = Section4.KR.push (Section4.LaurentSetting.zeroPadding
        (Section4.LaurentSetting.Box.const m lA HA hA) (Section4.LaurentSetting.Box.const m lA' HA hA')
        rfl (fun _ => hl.le)) (L.muExpRel f _ h) :=
  L.proposition_4_15_1_l f (Section4.LaurentSetting.Box.const m lA HA hA)
    (Section4.LaurentSetting.Box.const m lA' HA hA') rfl (fun _ => hl.le) h

/-- **Proposition 4.15 (2).** If `(l_A, H_A)` works for `f` and `g`, it works for `f + g` and `f g`
(the product of values in `KCC`), and `μ^exp_{/D_A}` is additive and multiplicative. -/
theorem proposition_4_15_2 {m : ℕ} (f g : IFn L.SetK m) (lA HA : ℤ) (hA : lA < HA)
    (hf : L.Works f (Section4.LaurentSetting.Box.const m lA HA hA))
    (hg : L.Works g (Section4.LaurentSetting.Box.const m lA HA hA)) :
    (∃ h : L.Works (f + g) (Section4.LaurentSetting.Box.const m lA HA hA),
      L.muExpRel (f + g) _ h = L.muExpRel f _ hf + L.muExpRel g _ hg) ∧
    ∃ h : L.Works (mulIFn L.SetK m f g) (Section4.LaurentSetting.Box.const m lA HA hA),
      L.muExpRel (mulIFn L.SetK m f g) _ h = L.muExpRel f _ hf * L.muExpRel g _ hg :=
  L.proposition_4_15_2 f g _ hf hg

/-- **Proposition 4.15 (3) (Fubini).** For `f ∈ fn(C, KCC)`, `C ⊆ VF^m × VF^{m'}`, with `(l_A, H_A)`
and `(l_B, H_B)` working in the first `m` and the last `m'` variables for one representative:
`μ^exp_{/D_B}(∫_A f) = 𝕃^{m(1/2 - H_A)} (pr_{D_B})_! μ^exp_{/D_A × D_B}(f)`. -/
alias proposition_4_15_3 := Section4.LaurentSetting.proposition_4_15_3_paper

/-- **Proposition 4.15 (3), in particular.** `μ^exp_K(∫_A f) = 𝕃^{m(1/2 - H_A)} π_! μ^exp_{/D_A}(f)`. -/
alias proposition_4_15_3_integral := Section4.LaurentSetting.proposition_4_15_3_integral

/-- **Proposition 4.15 (3), Fourier-ACVF's order** (the general lemma; the variables of `B` first). -/
alias proposition_4_15_3_FOrder := Section4.LaurentSetting.proposition_4_15_3

/-- **Proposition 4.15 (4), `f ∘ φ`** for `φ(x) = x a + b`: its value at `x` is the value of `f` at
`x a + b`. -/
alias proposition_4_15_4_comp := Section4.LaurentSetting.compAffine_valueKCC

/-- **Proposition 4.15 (4), the affine map `φ_D : D' → D`** on coefficients. -/
alias proposition_4_15_4_phiD := Section4.LaurentSetting.affineCoeffMap_spec

/-- **Proposition 4.15 (4) (affine substitutions).** For every representative witnessing that `(l, H)`
works, with `S` the union of the projections of its objects: if `t^{H'} 𝒪^m a ⊆ t^H 𝒪^m`,
`φ^{-1}(S) ⊆ t^{l'} 𝒪^m` and `φ(t^{l'} 𝒪^m) ⊆ t^l 𝒪^m`, then `(l', H')` works for `f ∘ φ` and
`μ^exp_{/D'}(f ∘ φ) = φ_D^* μ^exp_{/D}(f)`. -/
alias proposition_4_15_4 := Section4.LaurentSetting.proposition_4_15_4

/-- **Proposition 4.15 (4)**: the last condition can always be achieved by decreasing `l`. -/
alias proposition_4_15_4_condition := Section4.LaurentSetting.affine_condition_exists

/-- **Proposition 4.15 (4), moreover.** `μ^exp_K(∫_{φ^{-1}(A)} f ∘ φ) = 𝕃^{v(det a)} μ^exp_K(∫_A f)`. -/
alias proposition_4_15_4_integral := Section4.LaurentSetting.proposition_4_15_4_integral

end Relative

/-! ## §4.5, transports and positivity -/

/-- **Input** (Engler–Prestel, *Valued Fields*, Theorem 5.2.2), for Corollary 4.16 (3). -/
abbrev input_henselization_universal := @Section4.LaurentSetting.HenselizationUniversal

/-- **Corollary 4.16** (1)–(3), with the transports of `KRC` and `KCC` along automorphisms. -/
theorem corollary_4_16 :
    (type_of% @Section4.LaurentSetting.corollary_4_16_1) ∧
      (type_of% @Section4.LaurentSetting.corollary_4_16_2) ∧
      (type_of% @Section4.LaurentSetting.corollary_4_16_bases) ∧
      (type_of% @Section4.LaurentSetting.corollary_4_16_3) ∧
      (type_of% @Section4.transportKRC_cls) ∧ (type_of% @Section4.transportKRC_congr) ∧
      (type_of% @Section4.transportFn_value) ∧ (type_of% @Section4.transportFn_mem_fnVOIdeal) ∧
      (type_of% @Section4.transportKCC_mk) ∧
      (type_of% @Section4.transportKCC_toKCC) ∧ (type_of% @Section4.transportKCC_exp) ∧
      (type_of% @Section4.transportKCC_congr) :=
  ⟨@Section4.LaurentSetting.corollary_4_16_1, @Section4.LaurentSetting.corollary_4_16_2,
    @Section4.LaurentSetting.corollary_4_16_bases,
    @Section4.LaurentSetting.corollary_4_16_3, @Section4.transportKRC_cls,
    @Section4.transportKRC_congr, @Section4.transportFn_value, @Section4.transportFn_mem_fnVOIdeal,
    @Section4.transportKCC_mk, @Section4.transportKCC_toKCC, @Section4.transportKCC_exp,
    @Section4.transportKCC_congr⟩

/-- **The involution `*` of `𝐊^exp_D`**, `[Y → D, g]^* = [Y → D, -g]` (it fixes the powers of `𝕃`). -/
noncomputable abbrev involution_KExp := @Section4.KR.star

/-- **The involution `*` of `𝐊^exp_D`** is an involution, sends `[Y → D, g]` to `[Y → D, -g]` and fixes the powers
of `𝕃`. -/
theorem involution_KExp_properties :
    (type_of% @Section4.involution_KExp_involutive) ∧ (type_of% @Section4.involution_KExp_involutive_apply) ∧
      (type_of% @Section4.involution_KExp_cls) ∧ (type_of% @Section4.involution_KExp_L) :=
  ⟨@Section4.involution_KExp_involutive, @Section4.involution_KExp_involutive_apply,
    @Section4.involution_KExp_cls, @Section4.involution_KExp_L⟩

/-- **The involution `*`** of `KCC` and of `fn(A, KCC)`. -/
theorem involution :
    (type_of% @Section4.starFn_value) ∧ (type_of% @Section4.starFn_mem_fnVOIdeal) ∧
      (type_of% @Section4.starKCC_starKCC) ∧ (type_of% @Section4.starKCC_toKCC) ∧
      (type_of% @Section4.starKCC_exp) ∧ (type_of% @Section4.starIFn_valueKCC) :=
  ⟨@Section4.starFn_value, @Section4.starFn_mem_fnVOIdeal, @Section4.starKCC_starKCC,
    @Section4.starKCC_toKCC, @Section4.starKCC_exp, @Section4.starIFn_valueKCC⟩

/-- **Finite-field realizations `T_{q,ψ}`**: well defined on models after enlarging `R` and inverting
an element, models exist, and `T_{q,ψ}` is additive and multiplicative, kills the relation of `𝐊^exp`,
takes `*` to complex conjugation and `π_!` to the sum over `D(𝔽_q)`. -/
theorem finite_field_realization :
    (type_of% @Section4.ExpModel.T_eq_of_cls_eq) ∧ (type_of% @Section4.ExpModel.exists_model) ∧
      (type_of% @Section4.ExpModel.T_add) ∧ (type_of% @Section4.ExpModel.T_mul) ∧
      (type_of% @Section4.ExpModel.T_timesLine) ∧ (type_of% @Section4.ExpModel.T_star) ∧
      (type_of% @Section4.ExpModel.T_pi) ∧ (type_of% @Section4.ExpModel.T_lPow) :=
  ⟨@Section4.ExpModel.T_eq_of_cls_eq, @Section4.ExpModel.exists_model, @Section4.ExpModel.T_add,
    @Section4.ExpModel.T_mul, @Section4.ExpModel.T_timesLine, @Section4.ExpModel.T_star,
    @Section4.ExpModel.T_pi, @Section4.ExpModel.T_lPow⟩

/-- **Proposition 4.17** (1)–(3), (3) in the paper's order of the variables. -/
theorem proposition_4_17 :
    (type_of% @Section4.LaurentSetting.proposition_4_17_1) ∧
      (type_of% @Section4.LaurentSetting.proposition_4_17_2) ∧
      (type_of% @Section4.LaurentSetting.proposition_4_17_3_paper) :=
  ⟨@Section4.LaurentSetting.proposition_4_17_1, @Section4.LaurentSetting.proposition_4_17_2,
    @Section4.LaurentSetting.proposition_4_17_3_paper⟩

/-- **Proposition 4.17 (3), Fourier-ACVF's order** (the variables of `B` first). -/
alias proposition_4_17_3_FOrder := Section4.LaurentSetting.proposition_4_17_3

/-- **The example after Proposition 4.17.** -/
theorem example_4_17 :
    (type_of% @Section4.example_4_17_class) ∧ (type_of% @Section4.example_4_17_not_sum) :=
  ⟨@Section4.example_4_17_class, @Section4.example_4_17_not_sum⟩

end SpecializingHK.PaperIII
