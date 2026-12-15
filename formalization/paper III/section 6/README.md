# Paper III, Section 6 · Number-field bases

Lean 4 formalization of Section 6 of paper III, [`paper/motivic-fourier.tex`](../../../paper/motivic-fourier.tex):
Remark 6.1, the results of Sections 3, 4 and 5 over the base `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` of paper I, Section 6, and for the
members of `𝔏_E`.

**Status (2026-12-15).** Formalized: every result stated in Remark 6.1 has a proved declaration, with no `sorry` and
no `axiom`, except, as in Section 3, the sentence after Proposition 3.5 that `sp` need not be injective, which is
proved for the points with `v_L(ϖ_L)` of a given parity and is open for all points together. The literature inputs are paper I's henselization input (for `Γ(𝕊_{E,ϖ}) = ℤ v(ϖ)`) and those of Sections 4 and 5, as
explicit hypotheses (see below); the axiom audit passes (1406 declarations in 22 modules). The paper-facing
statements are in `SpecializingHK.PaperIII.Section6.Paper`, under the names `SpecializingHK.PaperIII.remark_6_1*`.

## Building

```
lake build
```

in this folder (Lean 4.35.0). The package requires [`../section 4`](<../section 4>) (and through it
[`../section 3`](<../section 3>)) and [`../section 5`](<../section 5>) by path; through them come Sections 3–5 of
paper II, Sections 2–6 of paper I and Fourier-ACVF at release v1.1.1 (commit `c3afe73`), whose pins are those of paper
I. `lake-manifest.json` is Section 4's manifest with every entry marked inherited and path entries for Sections 4 and 5.
`.lake/packages` must be an APFS clone of Section 4's (itself a clone of Section 3's and of paper II Section 5's, as
Section 5's is): `bash ci/seed-lake-packages.sh "formalization/paper III/section 6" unused` from the repository root.
Do not run `lake update` or `lake exe cache get`. Compile single files with `lake lean <file>`, not
`lake env lean <file>` (all sections share the module root `SpecializingHK`). The axiom audit is
`python3 ci/axiom_audit.py "formalization/paper III/section 6"` and the light check
`python3 ci/lean_light_check.py "formalization/paper III/section 6"`, both from the repository root.

| Module (`SpecializingHK.PaperIII.Section6.…`) | Content |
| --- | --- |
| `LocalE` | the pairs `(T, ψ)`, `T ∈ 𝔏_E`, and the pairs and triples with a point of a definable set, with their filters; specialization of elements of `VF(𝕊_{E,ϖ})` (`IsSpecOfE`); the base `𝕊_ϖ ⊆ 𝕊_{E,ϖ}` (`pointedBaseOf`); codes with a dummy parameter; root conjugation and the transport of codes, functions and family representations along it |
| `Spec61` | §3.1 over `𝕊_{E,ϖ}` (`section_3_1_E`); Proposition 3.1 and the sentence after it (`spE`, `proposition_3_1_E`, `spE_other_root`) |
| `Spec62` | Proposition 3.2 and the restricted non-injectivity after Proposition 3.5 (`proposition_3_2_E`, `spE_not_injective_odd`, `spE_not_injective_even`) |
| `BridgeFn61Aux1`, `BridgeFn61` | Proposition 3.3 (`proposition_3_3_E`, `bridge_fixed_E`, `bridge_fixed_codes_E`) and Corollary 3.4 with its family versions (`corollary_3_4_E`) |
| `KCC61Aux1`, `KCC61` | the complex specialization `spCE` and Proposition 3.5 with its family versions (`proposition_3_5_E`) |
| `Schwartz61Aux1`, `Schwartz61` | Proposition 3.6, the example and the family versions (`proposition_3_6_E`) |
| `Uniform61Aux1`–`Uniform61Aux4`, `Uniform61` | §3.4 over `𝕊_{E,ϖ}` (`UniformAlmostIntE`, `UniformDistE`), Proposition 3.7 and the text around it (`proposition_3_7_E`, `proposition_3_7_remarks_E`) |
| `Ultra61` | Proposition 3.8 with the ultraproduct `ϑ*` of the roots named (`proposition_3_8_E`); henselianity of `𝕊_ϖ` and `𝕊_{E,ϖ}` (`pointedBaseOf_isHenselian`, `rootBase_paperBase_isHenselian`) |
| `Laurent62` | Remark 6.1 (2) |
| `Density63` | Remark 6.1 (3) |
| `AfterProp35E` | the text after Proposition 3.5 over `𝕊_{E,ϖ}`: non-injectivity of `spCE` per parity; the last sentence of Proposition 3.5 (5) (`RingExprE`) |
| `FnPrEDomainE` | Corollary 3.4 (2) over `𝕊_{E,ϖ}`: partial integrals over the fibres of `A`, with family versions |
| `AfterProp37FourierE` | the text after Proposition 3.7 over `𝕊_{E,ϖ}`: the Fourier half of (3) on a bounded range |
| `Paper` | the statements in the paper's numbering |

## Encodings

The encodings of paper I (Section 6 in particular) and of Sections 3–5 are used unchanged (their READMEs):

- **The base `𝕊_{E,ϖ}`** is a `PaperBase` `S` with `S.base = rootBase hc ϖ θ` (`θ` a root of `D.P` for a
  `PrimitivePolynomial` `D`), as Section 3 takes `S` with `S.base = pointedBase hc ϖ`. Paper I's `rootPaperBase`
  constructs it from the Engler–Prestel henselization input; in the setting of Section 4, `remark_6_1_2_bases_exists`
  constructs it without that input. The henselianity that `spE` takes as a hypothesis is proved
  (`rootBase_paperBase_isHenselian`).
- **The pairs `(T, ψ)`** with `T ∈ 𝔏_E` and `ψ ∈ Ψ_T` are `CharPairE P`, with the filter `largePPE P` pulled back from
  `𝔉_E`; `spE` takes values in `Filter.Germ (largePE P) ℝ` and `spCE` in `Filter.Germ (largePPE P) ℂ`.
- **Members of `𝔏_E`** are paper I's `RootedLocalField P`, the filter `𝔉_E` is `largePE P`. Objects over `𝕊_{E,ϖ}` are
  read in `T ∈ 𝔏_E` through one-parameter codes evaluated at the root `ϑ_T` (paper I's `exists_vfCode_root`).
- **One bound for all roots.** Every bound `N` serves all members of `𝔏_E` with `p_T > N`, whatever the root `ϑ_T`.
- **Proofs through Section 3's family versions.** An object or function over `𝕊_{E,ϖ}` is a family over the roots of
  `P` over `𝕊_ϖ` (root conjugation, paper I's Lemma 6.1 (2)); Section 3's family theorems with the root as the first
  parameter give the statements over `𝕊_{E,ϖ}`. In the same way the definable families of Corollary 3.4,
  Propositions 3.5–3.7 and §3.4 over `𝕊_{E,ϖ}⟨c⟩` are families over `𝕊_ϖ` with the root as parameter `0`, evaluated at
  `ϑ_T`.
- **Proposition 3.8.** `UltraPresentationE` is Section 3's ultraproduct presentation of the underlying pointed local
  fields together with an element `θK` representing `(ϑ_T)_𝒰`; `L*` is placed in a model of `ACVF` as in Section 3,
  sending `ϖ*` and `ϑ*` to `ϖ'` and `θ'`, and `𝕊'_{E,ϖ} = dcl(ϖ', θ')` is then contained in the placed base. As in
  Section 3, the ultrafilter is on an index type `I : Type` with a map `Tf : I → 𝔏_E`, not on `𝔏_E` itself: `𝔏_E` is
  the type `RootedLocalField P : Type 1`, and a set of its members is given by such an indexed family (see the
  Section 3 README).
- **Parameters and families.** As in Section 3, parameters are `VF`-coordinates and the parameter sets and families
  are quantifier-free; families with parameters in `RV` (allowed by paper I's definition) are not stated separately.
  In Propositions 3.5 (1) and 3.6 (1) for families, the radii depend on `c` and `T` but not on `a` or `ψ`, and are not
  given as specializations of definable functions of `c`.
- **Bounded ranges (the text after Proposition 3.7).** As in Section 3, a bounded range of boxes is encoded by one box
  defined over the base that contains them (the box of `e`, resp. `|x| ≤ |e₁|`), with the radii between `v(c₁)` and
  `v(c₂)`.

## Coverage

Scope is results only: every result stated in Remark 6.1 has a declaration, except the non-injectivity of `sp` for all
points together (see the notes); claims inside proofs do not. All the declarations below are proved.

| Item | Lean name (`SpecializingHK.PaperIII.…`) | Notes |
| --- | --- | --- |
| Remark 6.1 | `remark_6_1` (= `remark_6_1_1` ∧ `remark_6_1_2` ∧ `remark_6_1_3`) | |
| (1), the results of §3 over `𝕊_{E,ϖ}` and `𝔏_E`, with `𝔉_E` | `remark_6_1_1` | bundles the rows below. |
| (1), §3.1 over `𝕊_{E,ϖ}` | `remark_6_1_1_section_3_1` (`Section6.section_3_1_E`) | the base-generic facts of §3.1 at `𝕊_{E,ϖ}`, and base change to larger bases. |
| (1), §3.1: `fn(A, KRC)` and `fn(A, KCC)` need not have a unit | `remark_6_1_1_no_unit` (`Section3.fn_VF_no_unit`, `Section3.fn_VFn_no_unit`) | Section 3's statement, for every paper-I base, hence at `𝕊_{E,ϖ}`. |
| (1), Proposition 3.1 and the sentence after it | `remark_6_1_1_proposition_3_1`; `remark_6_1_1_spE` | |
| (1), Proposition 3.2, radii read through `v(ϖ) ↦ v_L(ϖ_L)` | `remark_6_1_1_proposition_3_2` | also the sentence after Proposition 3.5, for the points with `v_L(ϖ_L)` of a given parity. |
| (1), Proposition 3.3 | `remark_6_1_1_proposition_3_3` | |
| (1), Corollary 3.4 | `remark_6_1_1_corollary_3_4` | with the family versions. |
| (1), Corollary 3.4 (2), partial integrals over the fibres of `A` | `remark_6_1_1_corollary_3_4_2_domain` (`Section6.corollary_3_4_2_domain_E`) | `pr_E(f) ∈ fn(pr_E(A), KRC)` with specialization `a ↦ ∫_{A_a(T)} f_T dx`, one bound for all roots; family versions included. |
| (1), Proposition 3.5; the codomain of the complex specialization | `remark_6_1_1_proposition_3_5`; `remark_6_1_1_spCE`, `remark_6_1_1_largePPE` | with the family versions. |
| (1), Proposition 3.5 (5), one bound for finitely many identities | `remark_6_1_1_proposition_3_5_5_finite` (`Section6.proposition_3_5_5_finite_E`, `proposition_3_5_5_finite_eq_E`) | identities are integer polynomial expressions without constant term (`RingExprE`); one bound for all roots. |
| (1), the sentence after Proposition 3.5, for `sp` on `KCC` | `remark_6_1_1_not_injective_KCC` (`Section6.spCE_not_injective_odd`, `spCE_not_injective_even`) | for the pairs `(T, ψ)` with `v_T(ϖ_T)` of a given parity, as for `spE`. |
| (1), Proposition 3.6 | `remark_6_1_1_proposition_3_6` | the example and the family versions included. |
| (1), §3.4 | `remark_6_1_1_uniform_almostInt`, `remark_6_1_1_uniform_dist` | |
| (1), Proposition 3.7 and the text around it | `remark_6_1_1_proposition_3_7` | |
| (1), the text after Proposition 3.7: the Fourier half of (3) on a bounded range | `remark_6_1_1_proposition_3_7_fourier_range` (`Section6.fourierDist_bounded_range_spec_E`, `fourierDist_bounded_range_linear_E`) | for a distribution that need not be uniform, with the dual range; one bound for all roots and characters. |
| (1), the further results of §3.1, Corollary 3.4 (2), Proposition 3.5 and the text after Proposition 3.7 | `remark_6_1_1_supplements` | bundles `remark_6_1_1_no_unit`, `remark_6_1_1_not_injective_KCC`, `remark_6_1_1_proposition_3_5_5_finite`, `remark_6_1_1_corollary_3_4_2_domain`, `remark_6_1_1_proposition_3_7_fourier_range`. |
| (1), Proposition 3.8 with `ϑ*` named and `L* ⊨ HEN_{0,E}` | `remark_6_1_1_proposition_3_8` | |
| (1), `Γ(𝕊_{E,ϖ}) = ℤ v(ϖ)`; bounds independent of the roots | `remark_6_1_1_setting` | Lemma I.6.1(3) is paper I's `lemma_6_1_3`; the bounds: `eventually_largePE_uniform_iff`, `eventually_largePPE_uniform_iff`. |
| (2) | `remark_6_1_2` | Corollary 4.16 for the transports `ϖ ↦ α t^m` (`Section6.remark_6_1_2_transports`); `ct(1/(t + t²)) = -1` and `ct(1/(α t^m)) = 0` (`Section6.ct_inv_tPlusSq`, `Section6.ct_inv_atm`); the embedding `ϖ ↦ t + t²` exists and gives the phase `-1`, distinct from the phase `0` of the transports (`Section6.remark_6_1_2_other_embedding`, `Section6.remark_6_1_2_phase`). |
| (3) | `remark_6_1_3` | Proposition 5.1 (1) and (2) for `φ(ϑ, ϖ, y)`, with the hypotheses of (2) over `dcl(ϑ, ϖ, b)`. |

## Cited hypotheses

No `axiom` is used. In item (1) one statement has a literature hypothesis: the fact `Γ(𝕊_{E,ϖ}) = ℤ v(ϖ)` that the
remark cites from Lemma I.6.1(3) is paper I's `lemma_6_1_3`, under paper I's henselization input
`HenselizationInputFor` (Engler–Prestel), bundled in `remark_6_1_1_setting`. The specializations and the other
statements of item (1) need no literature input, and the radii of Proposition 3.2 are read without it
(`gammaNamed_ratRadius_E`). Item (2) restates Corollary 4.16 with Section 4's hypotheses
(Engler–Prestel); the example `ϖ ↦ t + t²` needs none beyond the setting of Section 4. Item (3) has Section 5's
hypotheses: `HenselizationInput`, and for Proposition 5.1 (2) also `LangWeil`, `GeometricIntegralityOfFibres` and
`ChebotarevQuadratic`.

## Deviations and notes

- **Proposition 3.2 (3).** Residue sets over `𝕊_{E,ϖ}`, whose residue field is `E` (paper I, Lemma 6.1 (3)), are
  given by quantifier-free ring formulas with coefficients in `ℤ[ϑ]`, the residue of `ϑ` as an extra first coordinate;
  every quantifier-free set over `E` has this form after clearing denominators. The point count `|Ȳ(k_T)|` uses the
  residue of `ϑ_T`, defined for `p_T` large (`ϑ_T ∈ 𝒪_T`).
- **Open: non-injectivity.** As in Section 3, the sentence after Proposition 3.5 that `sp` need not be injective is
  proved for the points with `v_T(ϖ_T)` of a given parity (`spE_not_injective_odd`, `spE_not_injective_even`, and for
  `spCE` on `KCC`, `spCE_not_injective_odd`, `spCE_not_injective_even`); for all
  points together it is open, since the paper gives no argument (see the Section 3 README).
