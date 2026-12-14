import SpecializingHK.PaperII.Section5.Cube
import SpecializingHK.PaperII.Section5.Schwartz
import SpecializingHK.PaperII.Section5.Distributions
import SpecializingHK.PaperII.Section5.ZeroSet
import SpecializingHK.PaperII.Section5.ExpData
import SpecializingHK.PaperII.Section5.Exam53Maps
import SpecializingHK.PaperII.Section5.Codes
import SpecializingHK.PaperII.Section5.Def51QF
import SpecializingHK.PaperII.Section5.Rem52
import SpecializingHK.PaperII.Section5.Thm54
import SpecializingHK.PaperII.Section5.Thm54Comp
import SpecializingHK.PaperII.Section5.Thm54Cert
import SpecializingHK.PaperII.Section5.Lemma59
import SpecializingHK.PaperII.Section5.Lemma510
import SpecializingHK.PaperII.Section5.Lemma511
import SpecializingHK.PaperII.Section5.Thm56
import SpecializingHK.PaperII.Section5.Thm57

/-!
# Paper II, Section 5: the statements in the paper's numbering

`paper/uniform-integration.tex`, §5 "Integration with an additive character". The propositions are
defined in `SpecializingHK.PaperII.Section5.Analysis` (local fields) and
`SpecializingHK.PaperII.Section5.Statements` (motivic objects and codes), with the encodings in
their docstrings, and in `Def51QF` (the quantifier-free code of `𝐄[c]`), `Rem52` (Remark 5.2),
`Exam53Maps` (the maps of Example 5.3), `Distributions` (the distributions of §5.2) and `ZeroSet`
(the zero set of a polynomial); they are proved in the other modules of this package.
-/

set_option autoImplicit false

open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)

namespace SpecializingHK.PaperII

open SpecializingHK.PaperII.Section5

section Motivic

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-! ## §5.1 Exponential data -/

omit [CharZero (VF M)] in
/-- **Definition 5.1, the object `𝐄[c]`**: for every base `𝕋 ⊇ 𝕊` and `c ∈ VF(𝕋)` it exists over
`𝕋` and is bounded (`Section5.ExpDatum`, `Section5.IsShift`; condition (5.1) is `Section5.Cond51`,
negligibility `Section5.Negligible`, stable negligibility `Section5.StablyNegligible`). -/
theorem definition_5_1_shift : Def51Shift hc := def51Shift hc

/-- **Definition 5.1, for data given by formulas**: `𝐄[c]` is given by the evident formulas. -/
theorem definition_5_1_shift_code : Def51ShiftCode := def51ShiftCode

/-- **Definition 5.1, quantifier-free code**: `𝐄[c]` is given by quantifier-free formulas, as in
Convention I.4.2. -/
theorem definition_5_1_shift_code_qf : Def51ShiftCodeQF := def51ShiftCodeQF

/-- **The text after Definition 5.1**: stable negligibility passes to larger bases. -/
theorem definition_5_1_base_change : StableBaseChange hc hv := stableBaseChange hc hv

/-- **Remark 5.2**: negligibility and stable negligibility as the vanishing of the class of
`c ↦ ∑_i n_i [𝐄_i[c]]` in the Hrushovski–Kazhdan quotient of the `𝔪`-invariant functions by the
`𝒪`-invariant functions, with values in `K^b μVF[k]` and in the localized rings
`K^b μVF[*][[𝔪]⁻¹]` (whose degree-`0` parts are the dimension-free rings) respectively. -/
theorem remark_5_2 : Rem52 hc hv := rem52 hc hv

/-- **Example 5.3 (1)** (`F` restricts to an isomorphism `𝐄[c] ≅ 𝐄'[c]`, and `𝐄 - 𝐄'` is
negligible). -/
theorem example_5_3_1 : Exam53_1Restrict hc hv := exam53_1Restrict hc hv

/-- **Example 5.3 (1)** (existence of `BddIso` and negligibility). -/
theorem example_5_3_1_iso : Exam53_1 hc hv := exam53_1 hc hv

/-- **Example 5.3 (2)** (the translation `z ↦ z + t` induces an isomorphism
`𝐄⁺[c] ≅ 𝐄⁺[c + t]`, and `𝐄⁺` is negligible). -/
theorem example_5_3_2 : Exam53_2Translate hc hv := exam53_2Translate hc hv

/-- **Example 5.3 (2)** (existence and negligibility of `𝐄⁺`). -/
theorem example_5_3_2_negligible : Exam53_2 hc hv := exam53_2 hc hv

/-! ## §5.2 The data `𝐃_{a,γ}` -/

omit [CharZero (VF M)] in
/-- **The text before (5.2)**: `𝐃_{a,γ}` is a bounded exponential datum over the bases named in
the paper. -/
theorem section_5_2_bern_datum : BernDatum hc := bernDatum hc

/-! ## §5.3 The motivic statement and its lemmas -/

include hv in
omit [CharZero (VF M)] in
/-- **Lemma 5.9** (`rv:dep`). -/
theorem lemma_5_9 : Lemma59 (G := G) hc := lemma59 hc hv

include hc in
omit [CharZero (VF M)] in
/-- **Lemma 5.10** (`unif:const`), from Fourier-ACVF's `FourierSection5.SpecHK.specHK_lemma810`. -/
theorem lemma_5_10 : Lemma510 (M := M) := lemma510 hc

/-- **Lemma 5.11** (`avg`). -/
theorem lemma_5_11 : Lemma511 hc hv := lemma511 hc hv

/-- **Theorem 5.6** (`HK:bern`, motivic Bernstein). -/
theorem theorem_5_6 : Thm56 hc hv :=
  thm56_of hv (lemma59 hc hv) (lemma510 hc) (lemma511 hc hv)

end Motivic

/-! ## §5.1 Integration with an additive character -/

/-- **The sentence before Theorem 5.4**: `𝐄_L(ψ)` (`Section5.ExpCode.expIntL`, with
`Ψ_L = Section5.Psi`) is well defined for `p_L` large. -/
theorem theorem_5_4_well_defined : ExpWellDefined :=
  expWellDefined_of_thm54 (thm54_of thm54Cert thm54Comp)

/-- **Theorem 5.4** (`exp:spec`). The numbering is frozen. -/
theorem theorem_5_4 : Thm54 := thm54_of thm54Cert thm54Comp

/-! ## §5.2 The Fourier transform of `abs(G)` -/

section Local

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

/-- **§5.2**: the Fourier transform of `φ ∈ 𝒮(L^n)` is in `𝒮(L^n)` (`Section5.schwartzBruhat`,
`Section5.fourier`). -/
theorem section_5_2_fourier_mem : FourierMem K := fourierMem K

/-- **§5.2**: `abs(G)_L` is locally bounded: it is bounded on every compact set, and `φ abs(G)_L` is
integrable for every `φ ∈ 𝒮(L^n)` (`Section5.fourierAbs` is `𝓕(abs(G)_L)`, `Section5.AgreesOn` is
"agrees with `g` on `W`"). That `abs(G)_L` and `𝓕(abs(G)_L)` are distributions is
`section_5_2_distributions`. -/
theorem section_5_2_abs_locally_bounded : AbsLocallyBounded K := absLocallyBounded K

/-- **§5.2**: `abs(G)_L` and its Fourier transform `𝓕(abs(G)_L)` define `ℂ`-linear distributions
on `𝒮(L^n)`, with `𝓕(abs(G)_L) = abs(G)_L ∘ 𝓕`. -/
theorem section_5_2_distributions : Distr52 K := distr52 K

/-- **§5.2** (before (5.2)): the zero set of a nonzero polynomial `G ∈ L[y_1, …, y_n]` has Haar
measure zero. -/
theorem section_5_2_zero_set : ZeroSetNull K := zeroSetNull K

/-- **§5.2**: the cube `𝔬(a, γ)(L)` is a translate of `(𝔪_L^{γ+1})^n` of measure `q_L^{-nγ}`. -/
theorem section_5_2_cube : CubeFacts K := cubeFacts K

/-- **Lemma 5.5** (`cube`). -/
theorem lemma_5_5 : Lemma55 K := lemma55 K

/-- **Equation (5.2)** (`fourier:cube`). -/
theorem equation_5_2 : Eq52 K := eq52 K

end Local

/-- **(5.2), the integral of `𝐃_{a,γ}` given by formulas**: the code of `𝐃_{a,γ}` and the identity
of its integral with the integral in (5.2). -/
theorem equation_5_2_code : BernCode := bernCode

/-! ## §5.4 Bernstein's theorem for local fields -/

/-- **Theorem 5.7** (`bern:local`). -/
theorem theorem_5_7 : Thm57 :=
  thm57_of (thm57Cert_of (fun hc _ _ _ _ hv => theorem_5_6 hc hv) bernCode) thm57Comp

/-- **Remark 5.8 (2)**, first part (for continuous characters). -/
theorem remark_5_8_2a : Rem58_2a := rem58_2a

/-- **Remark 5.8 (2)**, second part. -/
theorem remark_5_8_2b : Rem58_2b := rem58_2b

/-- **Remark 5.8 (2)**, the consequence: Theorem 5.7 for every nontrivial continuous character. -/
theorem remark_5_8_2c : Rem58_2c := rem58_2c_of_thm57 theorem_5_7 rem58_2a

end SpecializingHK.PaperII
