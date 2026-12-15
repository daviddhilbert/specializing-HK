# Paper III, Section 3 · The coefficient rings of the Fourier transform

Lean 4 formalization of Section 3 of paper III, [`paper/motivic-fourier.tex`](../../../paper/motivic-fourier.tex):
§3.1 (the rings `K^⋄`, `KRC`, `KCC`, `fn(A, –)`, base change, the local setup `Ψ_L`, `𝔓`, `dx`), Propositions 3.1–3.3,
Corollary 3.4, Proposition 3.5 (§3.2), Proposition 3.6 (§3.3), the uniform almost integrable functions and
distributions and Proposition 3.7 (§3.4), and Proposition 3.8 (§3.5).

**Status (2026-12-15).** `lake build` passes with no `sorry`; the axiom audit passes (3662 declarations in 69 modules
use only `propext`, `Classical.choice`, `Quot.sound`) and so does the light check. Every numbered item 3.1–3.8 and the
results of the running text listed below have declarations in `SpecializingHK.PaperIII.Section3.Paper`, formalized in full
(about 46,100 lines). One statement has a cited hypothesis, paper I's henselization input for `Γ(𝕊_ϖ) = ℤ v(ϖ)` (see
"Cited hypotheses"); the `ℵ₁`-saturation of ultraproducts used for Proposition 3.8 is proved here.
The forms for definable families of Corollary 3.4 and Propositions 3.5–3.7 are included. The readings, and the one
sentence of the running text that is open (that `sp` need not be injective, for all points together), are listed under
"Deviations and notes".

## Building

```
lake build
```

in this folder (Lean 4.35.0). The package requires [paper II, Section 5](<../../paper II/section 5>) by path, which has
the project's definitions of the characters `Ψ_L`, the Schwartz–Bruhat space and the Fourier transform on `L^n`; through
it come Sections 3 and 4 of paper II, Sections 2–6 of paper I and
[Fourier-ACVF](https://github.com/daviddhilbert/Fourier-ACVF) at release v1.1.1
(`c3afe73eca49bbbb3998ec30045553792d5333d3`), whose pins are those of paper I (see
[`../../paper I/README.md`](<../../paper I/README.md>)). `lake-manifest.json` is paper II Section 5's manifest with
every entry marked inherited and a path entry for paper II Section 5.

`.lake/packages` must be an APFS clone of paper II Section 5's (which holds a build of Fourier-ACVF made against the
same dependency build): `bash ci/seed-lake-packages.sh "formalization/paper III/section 3" unused` from the repository
root. Do not run `lake update` or `lake exe cache get`. Compile single files with `lake lean <file>`, not
`lake env lean <file>` (all sections share the module root `SpecializingHK`). The axiom audit is
`python3 ci/axiom_audit.py "formalization/paper III/section 3"` and the light check
`python3 ci/lean_light_check.py "formalization/paper III/section 3"`, both from the repository root.

| Module (`SpecializingHK.PaperIII.Section3.…`) | Content |
| --- | --- |
| `Basic` | the rings `KD T = K^⋄_T`, `KRC T` over a set of real parameters; `fourierSetting hc S`, the Fourier-ACVF setting with the real base of a paper-I base |
| `Algebra` | commutative algebra: the zeroth graded piece of `K[√u][√u⁻¹]` for a graded ring `K`, its isomorphism with `K ⧸ (u - 1)`, the basis `1, √u` of `K[√u]`, parity |
| `KRCForm` | the grading of `K^⋄` and `KRC` in the paper's form (`krcNormalizationKD`) |
| `Local` | `dx = q_L^{-1/2} μ_L`, `𝓕_ψ` and the convolution with `dx`, self-duality, `𝔓` and its filter |
| `Spec31` | the twist of `vol^◇`, `sp : KRC_{𝕊_ϖ} → ℝ^𝔏/𝔉` (Proposition 3.1) |
| `Discs`, `Spec32` | codes and local volumes of discs of radius in `ℚ v(ϖ)`; Proposition 3.2 (1), (2) |
| `Residue` | residue sets, `red⁻¹(Ȳ)`, Proposition 3.2 (3) |
| `BridgeCore`, `Bridge`, `BridgeCodes`, `Embed` | Proposition 3.3: the certificate at one model, the bridge lemma, its forms in one saturated model; countable models of `HEN₀` embed in a saturated model |
| `Fn`, `FnAuxIntegral`, `FnAuxAffine`, `FnPrE` | Corollary 3.4 |
| `FamilyKRC`, `FamilyKRCAux`, `FamilyKRCLaws`, `FamilyKRCClosure` (with `*Aux*`) | Corollary 3.4 for definable families of representatives (`KRCFamily`) |
| `KCC`, `KCCAux` | Proposition 3.5 |
| `FamilyKCC`, `FamilyKCCLaws`, `FamilyKCCClosure` (with `*Aux*`) | Propositions 3.5 and 3.6 (1) for definable families of representatives; the specializations of a uniform `h` or `𝔇` do not depend on the uniform family |
| `Schwartz`, `SchwartzAux*`, `SchwartzFamilies` | Proposition 3.6, with the forms for definable families |
| `Uniform` | uniform almost integrable functions and distributions, Proposition 3.7 |
| `Closure`, `ClosureAux*`, `ClosureCorollaries` | uniform families and definable families are closed under regular distributions, Fourier transforms and convolutions; Propositions 3.6 (2), (3) for families and 3.7 (3) as stated |
| `NoUnit` | §3.1: `fn(VF, KRC)` and `fn(VF, KCC)` have no unit |
| `FnPrEDomain` | Corollary 3.4 (2): partial integrals of `f ∈ fn(A, KRC)` over the fibres of `A` |
| `AfterProp35` | the text after Proposition 3.5: non-injectivity of `sp` on `KCC` per parity; the last sentence of Proposition 3.5 (5) (`RingExpr`) |
| `AfterProp37Fourier` | the text after Proposition 3.7: the Fourier half of (3) on a bounded range |
| `AfterProp37`, `AfterProp37Dist` (with `*Aux*`) | the text around Proposition 3.7: bounded functions on `VF^× × VF^n`, bounded ranges, the characters `exp_b` |
| `Ultra`, `UltraAux*` | ultraproducts of local fields, item S (`ℵ₁`-saturation), Proposition 3.8 |
| `BaseChange` | base change |
| `Supplements`, `Supplements2` | results of the running text: diamond and bounded classes, base change of objects and of `KCC`, the other square root, `δ = -v(ϖ)/2`, Proposition 3.5 (5) as a homomorphism, Proposition 3.6 (1) with given radii, base change of morphisms and disjoint unions, `ι ∘ ι = id`, non-injectivity on the points of a given parity |
| `Paper` | the statements in the paper's numbering, `SpecializingHK.PaperIII.<kind>_3_<n>` |

## Encodings

The encodings of paper I and of paper II §5 are used unchanged (their READMEs): bases (`PaperBase`), the class `𝔏`
(`PointedLocalField`), the filter `𝔉` (`largeP`), codes of objects (Convention I.4.2: `VFCode`, `RealizesIn`, `volL`),
models of `HEN₀` as henselian realizations (`HenRealization`), certificates (`CertifiedAt`), the characters `Ψ_L`
(paper II's `Psi`), `𝒮(L^n)` (`schwartzBruhat`), the Haar measure `haarPi` with `μ_L(𝔪_L) = 1`.

- **The base `𝕊_ϖ`** is a `PaperBase` `S` with `S.base = dcl(ϖ)` (`pointedBase`), henselian, inside a saturated,
  strongly homogeneous model `M` of `ACVF(0,0)` with `M ⊨ ACVF ∪ {ϖ ∈ 𝔪 \ 0}`, as in paper I's general form of
  Corollary I.4.17.
- **The rings and functions** are Fourier-ACVF's (bounded setting), over the setting `fourierSetting hc S` whose real
  base is `𝕊_ϖ`: `K^⋄ = Bounded.KD`, `KRC = Bounded.KRCD = K^⋄ ⧸ (u - 1)`; the paper's definition (zeroth graded
  piece of `K^⋄[√u][√u⁻¹]`) is `KRCAlgebra.degZeroSubring`, isomorphic to it (`krcNormalizationKD`). `fn(A, KRC)` is
  `funOnSubring` (functions with a representative over `A`), `KCC = FnOmega ⧸ fnVOIdeal`, `fn(A, KCC) = ifnAKCC`, the
  Schwartz space is `IFn`, distributions are `Dist`, almost integrable functions `AlmostInt`.
- **Local values.** For a representative `R = ∑_i ε_i 𝐗_i` of a function on `VFⁿ`,
  `f_L(a) = ∑_i ε_i q_L^{-k_i/2} vol_L(𝐗_{i,a})` (`repLocal`), with the volumes read through chosen parameter-free
  quantifier-free codes (`codeOf`) and their fibre codes (`fibreCode`); the choice does not matter for `p_L` large
  (`fibre_volL_code_indep`). For `KCC`, `sp_ψ(Φ) = ∑_{d ∈ L/𝔪_L} Φ_L(d) ψ(d)` (`spPsi`, a `finsum` over `L ⧸ 𝔪_L`).
- **Germs.** `ℝ^𝔏/𝔉` is `Filter.Germ largeP ℝ`; `ℂ^𝔓/𝔉` is `Filter.Germ largePP ℂ` on the pairs `(L, ψ)`;
  `ℝ^{𝔓_A}/𝔉` is `Filter.Germ (largePA α) ℝ` on the pairs `(L, a)`, `a ∈ A(L)`.

## Coverage

Scope is results only: every numbered item and every result stated in running text has a declaration; claims inside
proofs do not.

Status: **proved** (proved here), **definition**, **adapter** (proved here from pinned results), **provided** (a
pinned package proves it).

| Item | Lean name (`SpecializingHK.PaperIII.…`) | Status | Hypotheses, references, notes |
| --- | --- | --- | --- |
| §3.1, the rings `K^⋄`, `KRC`, `KCC`, `fn(A, –)` | `defn_F_rings_KD`, `defn_F_rings_KRC`, `defn_F_rings_KCC`, `defn_F_rings_fn`, `defn_F_rings_fnKCC`, `defn_F_rings_rep` | definition, provided | Fourier-ACVF v1.1.1 (`Bounded.KD`, `Bounded.KRCD`, `KCC`, `ifnAKCC`); `fn(A, KRC)` as a non-unital ring (`Section3.funOnSubring`) |
| §3.1, `fn(A, KRC)` and `fn(A, KCC)` need not have a unit | `defn_F_rings_no_unit` (`fn_VF_no_unit`, `fn_VFn_no_unit`) | proved | for `A = VF` (and `VFⁿ`, `n ≥ 1`): bounded support, a ball disjoint from the support with `f g = 0 ≠ g`, no unit; the product on `fn(A, KCC)` is the product of values `mulIFn` |
| §3.1, `KRC` as the zeroth graded piece of `K^⋄[√u][√u⁻¹]` | `defn_F_rings_grading`, `defn_F_rings_degZero`, `defn_F_rings_degZero_mem`, `input_krc_normalization`, `input_krc_normalization_cls`, `input_krc_parity` | proved | the grading of `K^⋄` from Fourier-ACVF's coaction; `KRC ≃+* degZeroSubring`, `[𝐗] ↦ [𝐗] √u⁻ᵏ`; the basis `1, √u` of `K^⋄[√u]` and the parity decomposition; `degZeroSubring` is defined by the paper's description of the elements (see the notes) |
| §3.1, `Γ(𝕊_ϖ) = ℤ v(ϖ)` | `defn_F_rings_valueGroup` | provided | paper I's `pointedBase_valueGroup_eq` (under its henselization input) |
| §3.1, objects of `μVF^⋄[k]` are bounded; equal classes in `K^⋄` give equal classes in `K^b μVF[k]` | `defn_F_rings_bounded`, `defn_F_rings_bounded_class` (`Section3.diamond_class_bdd`) | provided, proved | paper I's `input_diamond_boundedness` (Forey–Yin, Corollary 6.23) and `diamondToBdd` |
| §3.1, base change | `base_change` (`Section3.base_change`, `base_change_objects`, `base_change_morphisms`, `base_change_kcc`) | adapter | objects, morphisms, products, disjoint unions; `K^⋄`, `KRC`, functions, integrals, supports, invariance, convolution, `KCC`, `exp(a)`, `fn(A, KCC)`; Fourier-ACVF's `baseChange`, `baseChangeKRC`, `Fun.bc`, `funBc`, `omegaBc`, `kccBc`, `ifnBc` |
| §3, `Ψ_L`, `𝔓`, `𝔉`, `dx`, self-duality | `defn_dx`; `Section3.CharPair`, `largePP`, `dxMeasure`, `fourierDx`, `convDx` | definition, proved | annihilator of `𝒪_L` is `𝔪_L`, `dx(𝒪_L) dx(𝔪_L) = 1`, `𝓕_ψ(𝟙_{𝒪_L}) = q_L^{1/2} 𝟙_{𝔪_L}`, `𝓕_ψ(𝟙_{𝔪_L}) = q_L^{-1/2} 𝟙_{𝒪_L}` |
| Proposition 3.1 | `proposition_3_1` (`Section3.sp`, `sp_cls`, `sp_cls_dx`, `sp_unique`) | proved | from Corollary I.5.7 (`diamondVol`) by the twist `q_L^{-k/2}` in degree `k` |
| After Proposition 3.1, the other square root | `proposition_3_1_other_root` (`Section3.sp_other_root`, `krcSign`, `krcSign_cls`, `krcSign_involutive`) | proved | `√u ↦ -q_L^{1/2}` gives `sp ∘ ι`, `ι(x √u⁻ᵏ) = (-1)^k x √u⁻ᵏ` |
| Proposition 3.2 | `proposition_3_2` (`proposition_3_2_1_values`, `proposition_3_2_1_q`, `gammaNamed_ratRadius`, `proposition_3_2_2`, `proposition_3_2_2_half`, `proposition_3_2_3`) | proved | (3) for quantifier-free sets of the residue field with integer coefficients (`RingQF`) |
| Proposition 3.3 | `proposition_3_3` (`Section3.proposition_3_3`, `bridge_fixed`; also `bridgeCore`, `bridge_fixed_codes`) | proved | Lemmas I.4.6, I.5.3; the fixed-model forms through `exists_countable_elementary`, `exists_embedding_ambient` |
| Corollary 3.4 | `corollary_3_4` (`corollary_3_4_1`, `corollary_3_4_2`, `corollary_3_4_2_pint`, `corollary_3_4_2_prPerm`, `corollary_3_4_3`, `fibre_volL_code_indep`; for families `corollary_3_4_1_family_indep`, `corollary_3_4_1_family_ring`, `KRCFamily.exists_add_mul`, `corollary_3_4_2_family`, `corollary_3_4_2_family_prPerm`, `corollary_3_4_2_family_integral`, `corollary_3_4_3_family`, `corollary_3_4_3_family_jac`; outputs `KRCFamily.exists_prPerm`, `exists_integral`, `exists_affine`, `exists_jac`) | proved | Lemma I.4.7 for the specialization of the coefficients (`IsSpecOf`); families of representatives with parameters, uniformly in `c` |
| Corollary 3.4 (2), partial integrals over the fibres of `A` | `corollary_3_4_2_domain` (`corollary_3_4_2_prE_domain`, `_germ`, `corollary_3_4_2_pint_domain`, `corollary_3_4_2_prPerm_domain`; families `corollary_3_4_2_family_prE_domain_closed`, `corollary_3_4_2_family_prPerm_domain_closed`, `corollary_3_4_2_family_pint_domain`) | proved | `pr_E(f) ∈ fn(pr_E(A), KRC)` (`prEDomain`), with specialization `a ↦ ∫_{A_a(L)} f_L dx`; the projections of quantifier-free sets have quantifier-free codes |
| Proposition 3.5 | `proposition_3_5` (`proposition_3_5_1` … `proposition_3_5_5`, `proposition_3_5_5_hom`, `proposition_3_5_5_slices`; for families `proposition_3_5_family_indep`, `proposition_3_5_family_ring`, `KCCFamily.exists_add_mul`, `proposition_3_5_family_slices`, `proposition_3_5_3_family`, `proposition_3_5_4_family`, `proposition_3_5_5_family_integral`; outputs `KRCFamily.exists_fnOmega_mul`, `KCCFamily.exists_toKCC`, `exists_exp`, `exists_integral`); the last sentence of (5), one bound for finitely many identities: `proposition_3_5_5_finitely_many` (`proposition_3_5_5_finite`) | proved | orthogonality of characters of `𝒪_L/𝔪_L` (Mathlib); identities are integer polynomial expressions without constant term (`RingExpr`), since `fn(A, KCC)` has no unit |
| After Proposition 3.5, non-injectivity | `proposition_3_5_not_injective` (`sp_not_injective_odd`, `sp_not_injective_even`) for `sp` on `KRC`; `proposition_3_5_not_injective_KCC` (`spC_not_injective_odd`, `spC_not_injective_even`, `spC_unique`) for `sp` on `KCC`, the map the sentence follows | proved (restricted) | for the points (resp. pairs) with `v_L(ϖ_L)` of a given parity; the unrestricted sentence is open (see "Deviations and notes") |
| Proposition 3.6 | `proposition_3_6` (`proposition_3_6_1`, `proposition_3_6_1_radii`, `_2`, `_3`, `proposition_3_6_example`, `proposition_3_6_2_families`, `proposition_3_6_3_families`, `proposition_3_6_1_family`, `proposition_3_6_1_family_radii`, `proposition_3_6_2_families_closed`, `proposition_3_6_3_families_closed`; closure `family_fourier_closed`, `family_conv_closed`) | proved | transforms and convolutions in a subset of the variables as families with parameters |
| §3.4, uniform functions and distributions | `defn_uniform_almostInt`, `defn_uniform_dist` (`Section3.UniformAlmostInt`, `UniformDist`, `KCCFamily`) | definition | one definable family of representatives over `e` (resp. `(c, e)`) |
| Proposition 3.7 | `proposition_3_7` (`proposition_3_7_1`, `_2`, `_3`, `extend_cube_additive`, `proposition_3_7_witness_indep`, `proposition_3_7_3_uniform`; closure `uniformDist_dist`, `uniformDist_fourierDist`) | proved | the extension of finitely additive functions on compact open cubes is proved (`extend_cube_additive`); the specializations do not depend on the uniform family |
| Around Proposition 3.7 | `proposition_3_7_remarks` (`almostInt_bounded_family_zero`, `almostInt_one_box_spec`, `dist_bounded_range_spec`, `almostInt_bounded_range_dist`, `exp_uniform`, `exp_dist_uniform`) | proved | the zero-function parenthetical; bounded ranges with `N` depending on the range; `exp_b` on boxes and the distributions built from it are uniform |
| After Proposition 3.7, the Fourier half of (3) on a bounded range | `proposition_3_7_remarks_fourier` (`fourierDist_bounded_range_spec`, `fourierDist_bounded_range_linear`, `extend_cube_additive_on_range`) | proved | for a distribution that need not be uniform: on the box of `e` and the radii between `v(c₁)` and `v(c₂)`, `fourierDist 𝔇` specializes to the Fourier transform of the specialization of `𝔇` on the dual range (box `|y| ≤ |c₂|⁻¹`, radii between `min(|c₁|⁻¹, |e|⁻¹)` and `|c₂|⁻¹`), with `N` depending on the range |
| Proposition 3.8 | `proposition_3_8` (`Section3.proposition_3_8`, `UltraPresentation.models_HEN0`, `exists_ultraPresentation`) | proved | Łoś (Mathlib); item S proved (`input_saturation`) |
| Item S | `input_saturation` (`UltraPresentation.aleph1Saturated`) | proved | Chang–Keisler, *Model Theory*, 3rd ed., Theorem 6.1.1, proved here for ultraproducts of local fields over an ultrafilter containing `𝔉` |

## Cited hypotheses

No `axiom` is used. One paper-facing statement has a literature hypothesis: `defn_F_rings_valueGroup`
(`Γ(𝕊_ϖ) = ℤ v(ϖ)`) is paper I's `pointedBase_valueGroup_eq` and takes, as there, paper I's `HenselizationInput`
(Engler–Prestel, *Valued Fields*, Theorems 5.2.2, 5.2.5 and §3.2). The ℵ₁-saturation of
countably incomplete ultraproducts (Chang–Keisler, Theorem 6.1.1; item S of the plan) is proved here for the
ultraproducts of Proposition 3.8. The results the paper quotes come from the pinned packages and papers I and II:
Corollary I.5.7, Lemmas I.4.4, I.4.6, I.4.7, I.5.3, Corollary I.4.17 and Lemma I.4.1 (with the replacement of `𝕌`) from
paper I; the definitions and elementary properties of `KRC`, `KCC`, functions, integrals, the Fourier transform and
distributions from Fourier-ACVF v1.1.1; Forey–Yin's boundedness (Corollary 6.23) through paper I; the characters `Ψ_L`
and `𝒮(L^n)` from paper II; Łoś's theorem and the orthogonality of characters from Mathlib. Statements over `𝕊_ϖ`
take, as in paper I's general form of Corollary I.4.17, a `PaperBase` with base `dcl(ϖ)` that is henselian; paper I
constructs it from the Engler–Prestel henselization input (`pointedPaperBase`).

## Deviations and notes

- **`KRC`.** Fourier-ACVF defines `KRC` as `K^⋄ ⧸ (u - 1)`; the paper's definition (the zeroth graded piece of
  `K^⋄[√u][√u⁻¹]`) is `KRCAlgebra.degZeroSubring` for the grading of `K^⋄` (`kdGradedRing`, from Fourier-ACVF's degree
  coaction), and `krcNormalizationKD` identifies the two, `[𝐗] √u⁻ᵏ ↦ [𝐗] √u⁻ᵏ`. `degZeroSubring` is defined by the
  paper's description of the elements, as the additive subgroup of `K^⋄[√u][√u⁻¹]` generated by the `x √u⁻ᵏ` with `x`
  homogeneous of degree `k`; the grading of `K^⋄[√u][√u⁻¹]` itself is not defined, so its zeroth graded piece is not
  compared with that subgroup in Lean.
- **Γ.** `Γ` is multiplicative: `m v(ϖ)` is `vϖ ^ m` and `δ = (r/s) v(ϖ)` is an element with `δ ^ s = vϖ ^ r`. Radii of
  Fourier-ACVF's objects must be named over the base (`GammaNamed`); `gammaNamed_ratRadius` proves it for `δ`.
- **Proposition 3.2 (3).** Definable sets of the residue field are given by quantifier-free formulas with integer
  coefficients (`RingQF`); the residue field of `𝕊_ϖ` is `ℚ`, so every quantifier-free set over `𝕊_ϖ` has this form
  after clearing denominators. `red⁻¹(Ȳ)` reads each atom `P = 0` as `v(P(x)) > 0` on `𝒪^n`.
- **Proposition 3.3.** `proposition_3_3` is the paper's statement in paper I's encoding: "every `𝕄 ⊨ HEN₀`" is every
  henselian realization (as in Theorems I.4.11, I.4.13), the families are quantifier-free codes realizing
  Fourier-ACVF objects over `𝕄`, and `B ⊆ VF^p × RV^q` (it need not be quantifier-free). The forms used for functions
  (`bridge_fixed`, `bridge_fixed_codes`) take the relation over `𝕊_ϖ⟨b⟩` in one saturated model `M`, for `b ∈ VF^p`;
  their proof reduces an `ℵ₁`-saturated model of `HEN₀` to a countable elementary submodel embedded in `M`.
- **Corollary 3.4.** `A` is given with a quantifier-free code `α`, and `𝔓_A` consists of the pairs `(L, a)` with
  `a ∈ A(L)` defined by `α`. Local values are read through chosen codes (`codeOf`); `fibre_volL_code_indep` shows the
  choice does not matter. (3) is stated for Fourier-ACVF's `f ∘ φ⁻¹` (`Fun.affine`), equivalently `f ∘ φ` for `φ⁻¹`,
  with the coefficients' specializations given by Lemma I.4.7 (`IsSpecOf`). `pr_E` is stated for any set of coordinates
  through a permutation (`corollary_3_4_2_prPerm`).
- **Definable families** ("the same holds for definable families over a set `C` of parameters, uniformly in `c`").
  A family of functions whose members are bounded need not be one bounded function on `C × A`, so the family forms
  are stated for definable families of representatives: quantifier-free codes with the parameters `c`, on a set `C`
  given by a quantifier-free formula `γ`, whose fibre at `c` represents `f_c` over `𝕊_ϖ⟨c⟩` (`KRCFamily`,
  `KCCFamily`, `RepresentsAt`), not necessarily bounded as `c` varies. The general principle is
  `bridge_fixed_codes`. The family forms are:
  - Corollary 3.4: `corollary_3_4_1_family_indep`, `corollary_3_4_1_family_ring` (with `KRCFamily.exists_add_mul`:
    sums and products of definable families are definable families), `corollary_3_4_2_family`,
    `corollary_3_4_2_family_prPerm` (`pr_E`), `corollary_3_4_2_family_integral` (`∫_{A_c}`),
    `corollary_3_4_3_family`, `corollary_3_4_3_family_jac` (the affine coefficients given by quantifier-free graphs);
  - Proposition 3.5: `proposition_3_5_family_slices` ((1), (2)), `proposition_3_5_3_family`,
    `proposition_3_5_4_family`, `proposition_3_5_family_indep`, `proposition_3_5_family_ring` (with
    `KCCFamily.exists_add_mul`), `proposition_3_5_5_family_integral`;
  - Proposition 3.6: `proposition_3_6_1_family`, `proposition_3_6_1_family_radii`, `proposition_3_6_2_families`,
    `proposition_3_6_3_families`.

  Each holds for `p_L` large, uniformly in `c ∈ C(L)` (and in `ψ` and the point). The outputs of the operations are
  again definable families (`KRCFamily.exists_add_mul`, `exists_prPerm`, `exists_integral`, `exists_affine`,
  `exists_jac`; `KRCFamily.exists_fnOmega_mul`, `KCCFamily.exists_add_mul`, `exists_toKCC`, `exists_exp`,
  `exists_integral`; `family_fourier_closed`, `family_conv_closed`), so no law has a hypothesis that could be empty.
  Two further readings:
  - an element of `KRC` (resp. `KCC`) over `𝕊_ϖ⟨c⟩`, such as `∫_{A_c} f_c`, `[v(det M(c))]_0` or `exp(a(c))`, is given
    by a family of representatives of functions on `VF⁰` whose integral is that element;
  - in Propositions 3.5 (1) and 3.6 (1) for families, the radii of the ball outside which the function vanishes (and,
    in 3.6 (1), of the ball under which `f_{c,L,ψ}` is invariant) depend on `c` and `L` but not on `a` or `ψ`; they
    are not given as specializations of definable functions of `c` (`proposition_3_5_family_slices`,
    `proposition_3_6_1_family_radii`).

  Parameters are `VF`-coordinates and the sets and families are quantifier-free: by quantifier elimination every set
  and family definable over `𝕊_ϖ` has this form, and parameters in `RV` are reached through `rv`.
- **Proposition 3.5.** `sp_ψ` is a `finsum` over the quotient `L ⧸ 𝔪_L` (`proposition_3_5_1` and
  `proposition_3_5_5_slices` show the sums are finite). In (5), Fourier-ACVF puts the character coordinate first
  (`F(d, a)`) where the paper puts it last; `fn(A, KCC)` is Fourier-ACVF's `ifnAKCC`, and the homomorphism is
  `proposition_3_5_5_hom` (additive, multiplicative for `mulIFn`).
- **Proposition 3.6.** (1) is stated both for some radii in `ℤ v(ϖ)` (`proposition_3_6_1`) and for given radii
  `(r/s) v(ϖ)` of a representative, read by `v(ϖ) ↦ e` (`proposition_3_6_1_radii`). Transforms and convolutions in a
  subset of the variables are the family forms, with the other variables as parameters: Fourier-ACVF defines no
  partial transform on `fn(VF^{k+n}, KCC)`, and the paper's proof treats partial transforms fibrewise ("in the same
  way"). The Fourier transforms and the
  convolutions of definable families are definable families (`family_fourier_closed`, `family_conv_closed`), so (2)
  and (3) for families hold as stated, with no hypothesis on the outputs (`proposition_3_6_2_families_closed`,
  `proposition_3_6_3_families_closed`); `proposition_3_6_2_families`, `proposition_3_6_3_families` take the family
  of the output as given.
- **Proposition 3.7.** Uniformity is the existence of a family of codes (`KCCFamily`) whose fibre at `e` (resp.
  `(c, e)`) represents the piece. The regular distribution of a uniform `h` and the Fourier transform of a uniform `𝔇`
  are uniform (`uniformDist_dist`, `uniformDist_fourierDist`), which the paper's statement of (3) presupposes and its
  proof uses; (3) as stated is `proposition_3_7_3_uniform`, and `proposition_3_7_3` is the form with the families of
  the outputs given. The specializations do not depend on the uniform family (`proposition_3_7_witness_indep`).
- **Around Proposition 3.7** (`proposition_3_7_remarks`).
  - The parenthetical before the proposition: a bounded function on `VF^× × VF^n` that agrees on every box with the
    pieces of `h` forces `h = 0` (`almostInt_bounded_family_zero`).
  - "The argument applies to the restriction to each bounded range of boxes and radii, but the bound `N` may depend on
    the range": for a distribution, on the box of `e` and the radii between `v(c₁)` and `v(c₂)`, a function given by
    the local uniformity of `𝔇` specializes to a finitely additive function on the cubes of that range, for `p_L`
    larger than a bound depending on `(e, c₁, c₂)` (`dist_bounded_range_spec`); for an almost integrable function, on
    one box `|x| ≤ |e₁|` with `e₁ ∈ VF(𝕊_ϖ)`, which contains the boxes of the range, the piece specializes to a
    Schwartz–Bruhat function (`almostInt_one_box_spec`), and its regular distribution on the cubes of the range
    specializes to the integrals of that function over the cubes (`almostInt_bounded_range_dist`).
    A bounded range of boxes is read as the boxes inside one box defined over the base. For a distribution, the
    Fourier half of Proposition 3.7 (3) holds on each range, with the dual range for `𝔇`
    (`proposition_3_7_remarks_fourier`).
  - The characters `exp_b` restricted to boxes are uniform, with one code (`exp_uniform`), and so are their regular
    distribution and its Fourier transform (`exp_dist_uniform`).
- **Proposition 3.8.** The paper's `𝔏` is a class, so its ultrafilter `𝒰` lives on a set of members of `𝔏`. In Lean
  `𝔏` is the type `PointedLocalField : Type 1`, and a set of its members is given by an index type `I : Type` (a set in
  the universe of the carriers of the local fields) with a map `Lf : I → 𝔏`; the paper's case is `I` the chosen set and
  `Lf` the inclusion, and `∏_𝒰 L` is the same ultraproduct, indexed by `I`. The ultrafilter is then on `I`, "contains `𝔉`" is
  `∀ N, {i | p_{L_i} > N} ∈ 𝒰`, `L*` is given by Łoś's theorem (`UltraPresentation`; Mathlib's ultraproduct is one), and
  the placement of `L*` as a henselian base of a saturated model (Lemma I.4.1) is given as data. Objects over `L*` are
  coded at `VF`-tuples. The sentence of the proof on the analogues of 3.4–3.7 over `L*` is part of the proof.
- **Open: non-injectivity.** The sentence after Proposition 3.5 that `sp` need not be injective is open for all points
  together (the paper gives no argument); its restriction to the points of a given parity is
  `proposition_3_5_not_injective` for `sp` on `KRC` and `proposition_3_5_not_injective_KCC` for `sp` on `KCC` (the
  image in `KCC` of the same witnesses, nonzero because its specialization is a nonzero germ). A nonzero element with zero specialization may come from Section 4: the realization
  `μ_K` over `k((t))` and Proposition 4.6 give the values of `𝐨_δ`, `𝐜_δ` for `δ ∈ ℚ ∖ ℤ`, which might show that
  `(𝐜_δ 𝐨_δ⁻¹ - 𝐪²)(𝐜_δ 𝐨_δ⁻¹ - 1)`, `δ = v(ϖ)/2`, is nonzero (its specialization vanishes at every point, by
  Proposition 3.2 (2)).
- **Remark 6.1** is not part of this package; the statements here are over `𝕊_ϖ = dcl(ϖ)` and `𝔏`.
- **Faithfulness.** The paper-facing statements were compared with the paper item by item, in both directions: every
  result the paper states, numbered or in the running text, has a declaration in `Paper` (the supplementary statements
  are in `Supplements`, `Supplements2`, `FnPrE`, `SchwartzFamilies` and the family, closure and remark modules), except
  the open sentence above; the remaining differences of form are recorded above as readings.
