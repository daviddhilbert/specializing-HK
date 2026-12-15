import SpecializingHK.PaperIII.Section6.LocalE
import SpecializingHK.PaperIII.Section6.Spec61
import SpecializingHK.PaperIII.Section6.Spec62
import SpecializingHK.PaperIII.Section6.BridgeFn61
import SpecializingHK.PaperIII.Section6.KCC61
import SpecializingHK.PaperIII.Section6.Schwartz61
import SpecializingHK.PaperIII.Section6.Uniform61
import SpecializingHK.PaperIII.Section6.Ultra61
import SpecializingHK.PaperIII.Section6.Laurent62
import SpecializingHK.PaperIII.Section6.Density63

/-!
# Paper III, Section 6: the statements in the paper's numbering

Remark 6.1 of `paper/motivic-fourier.tex`, "Number-field bases", items (1)–(3). Each declaration
`SpecializingHK.PaperIII.remark_6_1_*` bundles the results of the modules
`SpecializingHK.PaperIII.Section6.*` that state the corresponding part of the remark; see their
docstrings and the package README for the encodings.

Encodings (those of paper I, §6, and of Sections 3–5 of this paper):
* `E = ℚ(ϑ)` is given by paper I's `PrimitivePolynomial` `D`, with `P = D.P`;
* the base `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` is a paper-I `PaperBase` `S` with `S.base = rootBase hc ϖ θ`, for
  a root `θ` of `P` in the saturated, strongly homogeneous ambient model of `ACVF(0,0)` with
  `ϖ ∈ 𝔪 \ 0`;
* `𝔏_E` is paper I's `RootedLocalField P` (a pointed local field `L` with a root `ϑ_L` of `P`) and
  `𝔉_E` its filter `largePE P`; the pairs `(L, ψ)` with `ψ ∈ Ψ_L` are `CharPairE P`, with the
  filter `largePPE P` pulled back from `𝔉_E`;
* the real specialization is `Section6.spE : KRC_{𝕊_{E,ϖ}} →+* Filter.Germ (largePE P) ℝ` and the
  complex specialization `Section6.spCE : KCC_{𝕊_{E,ϖ}} →+* Filter.Germ (largePPE P) ℂ`;
* in the definable families of Sections 3.3–3.4 the root is the first parameter, over the base
  `dcl(ϖ)`, and the specializations of the families are evaluated at `ϑ_L`.

No literature input is needed beyond those of Sections 3–5: the henselianity of `𝕊_{E,ϖ}`, a
hypothesis of `Section6.spE`, is proved (`Section6.rootBase_paperBase_isHenselian`). Item (3) uses
the inputs of Proposition 5.1 as explicit hypotheses.
-/

set_option autoImplicit false

namespace SpecializingHK.PaperIII

/-! ## Remark 6.1 (1): the results of Section 3 over `𝕊_{E,ϖ}` -/

/-- **Remark 6.1 (1), the setting.** Uniformity in the root: eventual truth along `𝔉_E` and along
its pullback to the pairs `(L, ψ)` is truth above one residue-characteristic bound `N`, for every
root `ϑ_L` of `P` in `L` and every `ψ ∈ Ψ_L` ("the bounds do not depend on the choice of the roots
`ϑ_L`"). The base `𝕊_{E,ϖ}` is henselian, and `Γ(𝕊_{E,ϖ}) = ℤ v(ϖ)` (Lemma I.6.1(3)). -/
theorem remark_6_1_1_setting :
    (type_of% @SpecializingHK.PaperI.Section6.eventually_largePE_iff) ∧
      (type_of% @Section6.eventually_largePE_uniform_iff) ∧
      (type_of% @Section6.eventually_largePPE_iff) ∧
      (type_of% @Section6.eventually_largePPE_uniform_iff) ∧
      (type_of% @Section6.rootBase_paperBase_isHenselian) ∧
      (type_of% @SpecializingHK.PaperI.Section6.lemma_6_1_3) :=
  ⟨@SpecializingHK.PaperI.Section6.eventually_largePE_iff,
    @Section6.eventually_largePE_uniform_iff, @Section6.eventually_largePPE_iff,
    @Section6.eventually_largePPE_uniform_iff, @Section6.rootBase_paperBase_isHenselian,
    @SpecializingHK.PaperI.Section6.lemma_6_1_3⟩

/-- **Remark 6.1 (1)**, the filter on the pairs `(L, ψ)`: "the complex specialization takes values
in the ring of complex-valued functions on the pairs `(L, ψ)` with `L ∈ 𝔏_E` and `ψ ∈ Ψ_L`, modulo
agreement for `p_L` large". -/
abbrev remark_6_1_1_largePPE := @Section6.largePPE

/-- **Remark 6.1 (1), §3.1** over `𝕊_{E,ϖ}`: the grading, the normalization and parity of `KRC`,
the comparison with `K^b μVF`, and base change from `𝕊_{E,ϖ}` to larger bases. -/
theorem remark_6_1_1_section_3_1 : type_of% @Section6.section_3_1_E :=
  @Section6.section_3_1_E

/-- **Remark 6.1 (1), Proposition 3.1** over `𝕊_{E,ϖ}`: the real specialization. -/
noncomputable abbrev remark_6_1_1_spE := @Section6.spE

/-- **Remark 6.1 (1), Proposition 3.5** over `𝕊_{E,ϖ}`: the complex specialization. -/
noncomputable abbrev remark_6_1_1_spCE := @Section6.spCE

/-- **Remark 6.1 (1), Proposition 3.1** over `𝕊_{E,ϖ}`: the values of `spE`, as volumes and as
integrals against `dx`, and its uniqueness; with the sentence after Proposition 3.1 (the other
square root). -/
theorem remark_6_1_1_proposition_3_1 :
    (type_of% @Section6.proposition_3_1_E) ∧ (type_of% @Section6.spE_other_root) :=
  ⟨@Section6.proposition_3_1_E, @Section6.spE_other_root⟩

/-- **Remark 6.1 (1), Proposition 3.2** (1)–(3) over `𝕊_{E,ϖ}`, with radii read through
`v(ϖ) ↦ v_L(ϖ_L)`; and the sentence after Proposition 3.5 (non-injectivity of `spE` on the points
with `v_L(ϖ_L)` of a given parity). -/
theorem remark_6_1_1_proposition_3_2 :
    (type_of% @Section6.proposition_3_2_E) ∧ (type_of% @Section6.spE_not_injective_odd) ∧
      (type_of% @Section6.spE_not_injective_even) :=
  ⟨@Section6.proposition_3_2_E, @Section6.spE_not_injective_odd,
    @Section6.spE_not_injective_even⟩

/-- **Remark 6.1 (1), Proposition 3.3 (bridge lemma)** over `𝕊_{E,ϖ}`, with the fixed-model forms
used for functions. -/
theorem remark_6_1_1_proposition_3_3 :
    (type_of% @Section6.proposition_3_3_E) ∧ (type_of% @Section6.bridge_fixed_codes_E) ∧
      (type_of% @Section6.bridge_fixed_E) :=
  ⟨@Section6.proposition_3_3_E, @Section6.bridge_fixed_codes_E, @Section6.bridge_fixed_E⟩

/-- **Remark 6.1 (1), Corollary 3.4** (1)–(3) over `𝕊_{E,ϖ}`, and the same for definable families
of representatives, uniformly in the parameters. -/
theorem remark_6_1_1_corollary_3_4 : type_of% @Section6.corollary_3_4_E :=
  @Section6.corollary_3_4_E

/-- **Remark 6.1 (1), Proposition 3.5** (1)–(5) over `𝕊_{E,ϖ}` and the pairs `(L, ψ)`, and the same
for definable families of representatives, uniformly in the parameters. -/
theorem remark_6_1_1_proposition_3_5 : type_of% @Section6.proposition_3_5_E :=
  @Section6.proposition_3_5_E

/-- **Remark 6.1 (1), Proposition 3.6** (1)–(3) over `𝕊_{E,ϖ}`, the example
`𝟙̂_𝔐 = 𝐪⁻¹ 𝟙_𝒪`, and the forms for definable families. -/
theorem remark_6_1_1_proposition_3_6 : type_of% @Section6.proposition_3_6_E :=
  @Section6.proposition_3_6_E

/-- **Remark 6.1 (1), §3.4** over `𝕊_{E,ϖ}`: uniform almost integrable functions. -/
abbrev remark_6_1_1_uniform_almostInt := @Section6.UniformAlmostIntE

/-- **Remark 6.1 (1), §3.4** over `𝕊_{E,ϖ}`: uniform distributions. -/
abbrev remark_6_1_1_uniform_dist := @Section6.UniformDistE

/-- **Remark 6.1 (1), Proposition 3.7** (1)–(3) over `𝕊_{E,ϖ}`, and the text around it. -/
theorem remark_6_1_1_proposition_3_7 :
    (type_of% @Section6.proposition_3_7_E) ∧ (type_of% @Section6.proposition_3_7_remarks_E) :=
  ⟨@Section6.proposition_3_7_E, @Section6.proposition_3_7_remarks_E⟩

/-- **Remark 6.1 (1), Proposition 3.8** over `𝕊_{E,ϖ}`: the ultraproduct of the roots `ϑ_L` is
named together with `ϖ*`, and `L* ⊨ HEN_{0,E}`. -/
theorem remark_6_1_1_proposition_3_8 : type_of% @Section6.proposition_3_8_E :=
  @Section6.proposition_3_8_E

/-- **Remark 6.1 (1)**: the results of Section 3 over `𝕊_{E,ϖ}`, for the members of `𝔏_E` and with
`𝔉_E` in place of `𝔉`. -/
theorem remark_6_1_1 :
    (type_of% @remark_6_1_1_setting) ∧ (type_of% @remark_6_1_1_section_3_1) ∧
      (type_of% @remark_6_1_1_proposition_3_1) ∧
      (type_of% @remark_6_1_1_proposition_3_2) ∧ (type_of% @remark_6_1_1_proposition_3_3) ∧
      (type_of% @remark_6_1_1_corollary_3_4) ∧ (type_of% @remark_6_1_1_proposition_3_5) ∧
      (type_of% @remark_6_1_1_proposition_3_6) ∧ (type_of% @remark_6_1_1_proposition_3_7) ∧
      (type_of% @remark_6_1_1_proposition_3_8) :=
  ⟨remark_6_1_1_setting, remark_6_1_1_section_3_1, remark_6_1_1_proposition_3_1,
    remark_6_1_1_proposition_3_2,
    remark_6_1_1_proposition_3_3, remark_6_1_1_corollary_3_4, remark_6_1_1_proposition_3_5,
    remark_6_1_1_proposition_3_6, remark_6_1_1_proposition_3_7, remark_6_1_1_proposition_3_8⟩

/-! ## Remark 6.1 (2): realizations over `k((t))` -/

/-- **Remark 6.1 (2)**: for an embedding `E ⊆ k` and the transports `ϖ ↦ α t^m`, the realizations
are those of Corollary 4.16; the embedding `ϖ ↦ t + t²` gives another phase,
`ct(1/(t + t²)) = -1`, whereas `ct(1/(α t^m)) = 0`, and the two realizations of `exp(1/ϖ)` differ. -/
theorem remark_6_1_2 :
    (type_of% @Section6.remark_6_1_2_transports) ∧ (type_of% @Section6.ct_inv_tPlusSq) ∧
      (type_of% @Section6.ct_inv_atm) ∧ (type_of% @Section6.remark_6_1_2_other_embedding) ∧
      (type_of% @Section6.remark_6_1_2_bases_exists) ∧ (type_of% @Section6.remark_6_1_2_phase) ∧
      (type_of% @Section6.expPoint_neg_one_ne_zero) :=
  ⟨@Section6.remark_6_1_2_transports, @Section6.ct_inv_tPlusSq, @Section6.ct_inv_atm,
    @Section6.remark_6_1_2_other_embedding, @Section6.remark_6_1_2_bases_exists,
    @Section6.remark_6_1_2_phase, @Section6.expPoint_neg_one_ne_zero⟩

/-! ## Remark 6.1 (3): Proposition 5.1 for formulas with the root -/

/-- **Remark 6.1 (3)**: Proposition 5.1 (1) and (2) for quantifier-free formulas `φ(ϑ, ϖ, y)`,
with the hypotheses of (2) read over `dcl(ϑ, ϖ, b)`. -/
theorem remark_6_1_3 :
    (type_of% @Section6.remark_6_1_3_1) ∧ (type_of% @Section6.remark_6_1_3_2) ∧
      (type_of% @Section6.remark_6_1_3_1_primitive) ∧
      (type_of% @Section6.remark_6_1_3_2_primitive) :=
  ⟨@Section6.remark_6_1_3_1, @Section6.remark_6_1_3_2, @Section6.remark_6_1_3_1_primitive,
    @Section6.remark_6_1_3_2_primitive⟩

/-- **Remark 6.1**, items (1)–(3). -/
theorem remark_6_1 :
    (type_of% @remark_6_1_1) ∧ (type_of% @remark_6_1_2) ∧ (type_of% @remark_6_1_3) :=
  ⟨remark_6_1_1, remark_6_1_2, remark_6_1_3⟩

end SpecializingHK.PaperIII
