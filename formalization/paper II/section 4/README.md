# Paper II, Section 4 · Uniform integration and rationality

Lean 4 formalization of Section 4 of paper II, [`paper/uniform-integration.tex`](../../../paper/uniform-integration.tex):
§4.1 (products and the tensor presentation: the definitions of `I(L)`, `ev^Γ_L(I, σ)`, `𝐗 ⊗ (I, σ)` and
Proposition 4.1), §4.2 (the uniform formula: Theorem 4.2 and the Claim in its proof, Corollary 4.3, Remark 4.4) and
§4.3 (rationality: Fact 4.5, Corollary 4.6, Remark 4.7).

**Status (2026-12-14).** `lake build` passes with no `sorry`; the axiom audit passes (1708 declarations in 17 modules
use only `propext`, `Classical.choice`, `Quot.sound`) and so does the light check. Every result of the section has a
declaration in `SpecializingHK.PaperII.Section4.Paper`, formalized in full, with no cited hypothesis, including the
results stated in running text (the composite after Proposition 4.1, the paragraph after Fact 4.5, Remark 4.4 (3) with
its non-image statement, the rescaling of Remark 4.7 (2) and the example of Remark 4.7 (3)); the statements were reviewed
against the paper (see the notes).

## Building

```
lake build
```

in this folder (Lean 4.35.0). The package requires [paper II, Section 3](<../section 3>) by path (and through it
paper I, Sections 6, 5, 4, 3 and 2) and inherits their pins (those of Fourier-ACVF v1.1.1, commit `c3afe73`; see
[`../../paper I/README.md`](<../../paper I/README.md>)). `lake-manifest.json` is Section 3's manifest with every entry
marked inherited and a path entry for Section 3. `.lake/packages` must be an APFS clone of Section 3's:
`bash ci/seed-lake-packages.sh "formalization/paper II/section 4" unused` from the repository root. Do not run
`lake update` or `lake exe cache get`. Compile single files with `lake lean <file>`, not `lake env lean <file>` (all
sections share the module root `SpecializingHK`). The axiom audit is
`python3 ci/axiom_audit.py "formalization/paper II/section 4"` and the light check
`python3 ci/lean_light_check.py "formalization/paper II/section 4"`, both from the repository root.

| Module (`SpecializingHK.PaperII.Section4.…`) | Content |
| --- | --- |
| `Statements` | the encodings and every statement of the section as a proposition (`Prop41_1`, `Prop41_2`, `Prop41_3`, `GammaWellDefined`, `Prop41NotInvariant`, `Thm42`, `Claim42` with `PD`, `Cor43`, `Rem44Embedding`, `Rem44Data`, `Rem44Example`, `Fact45`, `Cor46`, `Cor46Family`, `ValuesInZPi`, `IntegralParams`, `Rem47Normalization`, `Rem47Poles`) |
| `Prop41` | the definitions before Proposition 4.1 and Proposition 4.1 (`gammaWellDefined`, `prop41_1`, `prop41_2`, `prop41_3`) |
| `Prop41Example` | the example after Proposition 4.1 (`prop41NotInvariant`) |
| `Claim42` | the Claim in the proof of Theorem 4.2 (`claim42`): the certificate of Step 5 and its soundness, the coded resolution over `𝕊_ϖ⟨b⟩` (Step 1), the decomposition in `RV` and the linear forms (Steps 2–4) |
| `Thm42OfClaim` | Theorem 4.2 from the Claim, by Lemma I.4.8 (`thm42_of_claim42`) |
| `Cor43` | Corollary 4.3 from Theorem 4.2 (`cor43_of_thm42`), with a compiler of integer polynomials into terms |
| `Rem44` | Remark 4.4 (1), (2) and Remark 4.7 (2) (`rem44Embedding`, `rem44Data`, `rem44Example`, `rem47Normalization`) |
| `Fact45` | Fact 4.5, including disjointness (`fact45`) |
| `ValuesInZPi` | `Γ(𝕊_ϖ) = ℤ vv(ϖ)` for elements defined by quantifier-free formulas (`valuesInZPi_point`) |
| `Cor46` | Corollary 4.6 in family form and as stated (`cor46Family_of`, `cor46_of`) |
| `Rem47` | Remark 4.7 (3) (`rem47Poles_of`) |
| `Rem47Extra` | Remark 4.7 (2), the rescaling of the integral (`Rem47Scaling`), and the example `F_1 = 1` of Remark 4.7 (3) (`Rem47One`, `Rem47OneData`) |
| `Rem44Three` | Remark 4.4 (3): the integral of `abs(x)_L` over `𝔪_L`, its codes and contraction (`Rem44RayIntegral`, `Rem44RayContraction`), and the non-image statement on the positive ray (`Rem44RayNotImage`) |
| `Prop41Composite` | the text after Proposition 4.1: `ev ∘ μΨ` on pure tensors and on the generating pairs of `C_μ` (`Prop41Composite`) |
| `Presburger` | the paragraph after Fact 4.5: Presburger-definable subsets of `ℕ^ℓ` are the semilinear sets, and semilinear sets are finite disjoint unions of linear sets with linearly independent periods (`PresburgerSemilinear`, `PresburgerDisjoint`) |
| `Paper` | the statements in the paper's numbering, `SpecializingHK.PaperII.<kind>_4_<n>` |

## Encodings

The encodings of paper I and of Section 3 are used unchanged (their READMEs): the tagged one-sorted encoding of
`L_RV` (`VF`, `RV_∞ = RV ∪ {∞}`), `L_RV(ϖ) = LRVpt`, `Holds`, `HEN0`, `ACVFpt`, the class `𝔏` (`PointedLocalField`,
`L.HoldsAt`, `L.HoldsAt₂`, `L.RV = RV_∞(L)`), the codes of Convention I.4.2 (`VFCode`, `RVCode`, `FormCode`,
`PresCode` and their values in `L`), `vol_L` and `ev_L` (`VFCode.volL`, `RVCode.evL`), certificates
(`IsCertificate`), and the Haar measure `haarPi` with `μ_L(𝔪_L) = 1`.

- **Definable data.** Sets, functions and families over `𝕊_ϖ` are given by quantifier-free `L_RV(ϖ)`-formulas
  (Convention I.4.2); conditions that the paper states in `𝕌` are stated in every model of `ACVFpt`
  (`ACVF ∪ {ϖ ∈ 𝔪 \ 0}`). A function into `VF^n` is given by its graph; `vfTupleL` is its value in `L` when it is
  uniquely determined, `DefinesNonzeroVF` / `DefinesNonzeroVFL` say that it defines a tuple of nonzero elements.
- **`abs(c)_L = q_L^{-val(c)}`** (`absL`), with real exponents by `ENNReal.rpow`; both sides of (4.1) are in `[0, ∞]`
  (`ℝ≥0∞`), with `0 · ∞ = 0`; `abs(V_{i,b}(L))` is `Set.encard`.
- **Subsets of `Γ^n` definable without parameters in `(Γ, +, <)`** are given in the normal form of the remark after
  Fact I.2.14 (paper I's `GammaNormalForm`: a finite union of systems of homogeneous integer linear equations and
  strict inequalities), evaluated in `ℚ`; every such set has this form (paper I's `fact_2_14_normalForm`, aliased
  as `gamma_normalForm`). Linear forms with rational coefficients are coefficient vectors.
- **The data of (4.1)** (`UnifTerm`): `V(y; u)` for `V ⊆ B × RV^m`, `ℓ`, the graph `c(y; z)` of `c : B → (VF^×)^r`,
  `Δ` in normal form, `h` and `g = (g_1, …, g_l)`; `UnifTerm.Valid B` is the condition of the theorem in `𝕌` (`vrv`
  constant on the fibres `V_b ⊆ RV^m`, `c` a function into `(VF^×)^r` on `B`); `UnifTerm.valueL` is the term of the
  right-hand side of (4.1). The formulas `β_i(y)` are quantifier free; `unifRHS` sums over the `i` with `L ⊨ β_i(b)`.
- **Theorem 4.2.** `B ⊆ VF^p` is quantifier free; `𝐀 = (A, ω)` is a `VFCode p 0 k` that is a definable family over
  `B` (Definition I.4.3, `VFCode.IsFamily`) in every model of `ACVFpt`; each `G_j` is a quantifier-free graph of a
  function `A → VF^×`. The left-hand side of (4.1) is `∑_t ∫_{(A_b)_t(L)} q_L^{-ω(x, t)} ∏_j abs(G_j(x, t))_L^{s_j}`
  (`unifLHS`), as in Definition I.4.10.
- **Objects of `μΓ[m]`** (`GammaCode`): `I^♯ ⊆ RV^m × RV_∞^a`, the last `a` coordinates being tags that index the
  pieces of the disjoint union `I = I_1 ⊔ … ⊔ I_e` (Definition I.2.4 (4), disjoint unions formed with additional
  coordinates in `RV`), and a presentation `(n, τ)` of `σ ∘ vrv`; `I(L)` is the set of pairs (tag, `γ ∈ ℤ^m`)
  (`GammaCode.pointsL`), `σ(γ)` the value at a chosen point (`sigmaL`), `ev^Γ_L(I, σ)` is `evGammaL`, and
  `𝐗 ⊗ (I, σ) = (X × I^♯, f × id, ω + σ ∘ vrv)` is `tensor`. This is more general than Convention I.4.2: the tags may
  be any finite definable set of points of `RV_∞^a`, not only tags that remain distinct in every `L`.
- **Corollaries 4.3 and 4.6.** `F_j ∈ ℤ[y, x]` is an `MvPolynomial`, evaluated by `aeval`; `𝒪_L^k` is `intPoints`.
  A rational function `R_i` is the list of its terms (4.5) (`DenefTerm`, `denefEval`); `a_ν ∈ ℤ_{≥1}` is an element
  of `ℕ+`.
- **Remark 4.4 (1).** A finite extension `L` of `F` with `ϖ_L = ϖ_F` is a continuous field embedding `ι : F → L` with
  `ι(ϖ_F) = ϖ_L` (`PointedExtension`); a continuous embedding of local fields is finite and preserves the valuation
  rings.

## Coverage

Scope is results only: every numbered item and every result stated in running text has a declaration; claims inside
proofs do not, except the Claim in the proof of Theorem 4.2.

Status: **proved** (proved here), **provided** (a pinned package proves it), **remark** (no declaration).

| Item | Lean name (`SpecializingHK.PaperII.…`) | Status | Notes |
| --- | --- | --- | --- |
| Definitions before Proposition 4.1 | `Section4.GammaCode.pointsL`, `sigmaL`, `evGammaL`, `Section4.tensor`; `definitions_before_proposition_4_1` (`Section4.GammaWellDefined`) | proved | the sentence "This does not depend on `u` when `p_L` is large" is `GammaWellDefined`. |
| Proposition 4.1 (1)–(3) | `proposition_4_1`, `proposition_4_1_1`, `proposition_4_1_2`, `proposition_4_1_3` | proved | (1) for `𝐗 ∈ μRV[r]` (more general than `μRES[r]`); (2) with the isomorphism given by a quantifier-free graph (`IsGammaIso`), proved directly in `L` (no use of Theorem I.4.11); (3) with the translate `(I + δ e_i, σ_δ)` given by a code related to `I` by `IsTranslate`. |
| Text after Proposition 4.1 | `after_proposition_4_1_composite` (`Section4.Prop41Composite`); `proposition_4_1_not_invariant` (`Section4.Prop41NotInvariant`) | proved | the composite `ev ∘ μΨ`, with paper I's tensor map `μΨ` (Proposition I.2.11) and the homomorphism `ev` of Corollary I.4.17 (characterized by its values on the classes of objects with quantifier-free codes): a `GammaCode` realizes an object of `μΓ[m]` (`GammaCode.RealizesIn`; one exists when the tags of the disjoint union are points of the base, as for the paper's tags, `GammaCode.HasBaseTags`); for objects `𝐗 ∈ μRES[r]` and `(I, σ) ∈ μΓ[m]` realized by codes, `μΨ([𝐗] ⊗ [(I, σ)])` is the class of the object realized by `tensor X I`, and `(ev ∘ μΨ)([𝐗] ⊗ [(I, σ)])` is the germ of `ev_L(𝐗) (q_L - 1)^m ev^Γ_L(I, σ)`; for the data of a generating pair of `C_μ` (Proposition 4.1 (3)) the two elements have the same image, and the two products agree for `p_L` large. The coded objects exist. The non-invariance of `ev^Γ_L` under translation by `δ`, by the example `I = {0}`, `σ = 0`, `δ = vv(ϖ)/2` (when `ϖ_L` is a uniformizer, `ev^Γ_L(I, σ) = 1` and `ev^Γ_L(I + δ, σ_δ) = 0`). |
| Before Theorem 4.2 (sets definable without parameters in `Γ`) | `gamma_normalForm` | provided | paper I's `fact_2_14_normalForm`. |
| Theorem 4.2 | `theorem_4_2` (`Section4.Thm42`) | proved | family form over `B ⊆ VF^p`; strong form (see the notes). |
| Claim in the proof of Theorem 4.2 | `theorem_4_2_claim` (`Section4.Claim42`) | proved | `𝒫_𝒟` is `Section4.PD`, a strong form of the paper's. |
| Corollary 4.3 | `corollary_4_3` (`Section4.Cor43`) | proved | with the integrality clause used in Corollary 4.6. |
| Remark 4.4 (1) | `remark_4_4_1` (`Section4.Rem44Embedding`, `Section4.Rem44Data`) | proved | the embedding, the same indices `i`, the same `c_i(b)`, `val_L = e · val_F`, `Δ_i(L, b)` depends only on `e`. The comparison with [HK, Theorem 1.3] through generalized algebraic varieties, which the paper only sketches, has no declaration (see the notes). |
| Remark 4.4 (2) | `remark_4_4_2` (`Section4.Rem44Example`) | proved | the example `(1 + 𝔪, vv(ϖ)/2)` with integral `q_L^{-1/2}`; the last sentence (`ω = 0` gives integer exponents) is the clause `ExpWitness` of Theorem 4.2 and the integrality clause of Corollary 4.3. |
| Remark 4.4 (3) | `remark_4_4_3` (`Section4.Rem44RayIntegral`, `Section4.Rem44RayContraction`, `Section4.Rem44RayNotImage`), `remark_4_4_3_not_in_image` | proved | the example: `∫_{𝔪_L} abs(x)_L dμ_L = (q_L - 1) ∑_{γ ≥ 1} q_L^{-2γ} = 1/(q_L + 1)` for every `L`; it is the specialization of the quantifier-free code of `(𝔪 \ 0, vv)`; its contraction is `(RV^{∘∘}, id, vrv)`: in every model `x ↦ (x, rv(x))` identifies the points of `(𝔪 \ 0, vv)` with those of the lift `𝕃(RV^{∘∘}, id, vrv)`, preserving the forms, and the two realized objects are isomorphic in `μVF[1]`; the combined weight is `vrv(u²)`, and in (4.1) the datum of this integral has `ℓ = 1`, `Δ = {γ > 0}` and linear form `h(γ) = 2γ` (`rayUnifTerm`); and the object `(RV^{∘∘}, u ↦ u²)` is not in the image of the map of [HK, Proposition 10.10(2)], in the cover form and over the base of paper I's Remark 2.12 (see the notes). The comparison with the proof of [HK, Theorem 1.3] is commentary. |
| Fact 4.5 | `fact_4_5` (`Section4.Fact45`) | proved | including disjointness; no literature hypothesis. |
| After Fact 4.5 (the results of Ginsburg–Spanier and Eilenberg–Schützenberger) | `after_fact_4_5_presburger` (`Section4.PresburgerSemilinear`), `after_fact_4_5_disjoint` (`Section4.PresburgerDisjoint`) | proved | the first is Mathlib's `presburger.definable_iff_isSemilinearSet`; the second is proved here (finite disjoint union of sets `v + ℕ w_1 + ⋯ + ℕ w_d` with linearly independent `w_j`). The reduction from `ℤ^ℓ` to the `2^ℓ` sign pieces is how Fact 4.5 is proved. |
| Corollary 4.6 | `corollary_4_6` (`Section4.Cor46`), `corollary_4_6_family` (`Section4.Cor46Family`) | proved | the family form is for Remark 6.1 (3). Uses `valuesInZPi_pointedBase`. |
| Remark 4.7 (1) | — | remark | literature. |
| Remark 4.7 (2) | `remark_4_7_2` (`Section4.Rem47Normalization`), `remark_4_7_2_scaling` (`Section4.Rem47Scaling`) | proved | `μ_L(𝒪_L^k) = q_L^k`; for the Haar measure `q_L^{-1} μ_L` on `L`, in which `𝒪_L` has measure `1`, and its product on `L^k` (which is `q_L^{-k} μ_L`), the integral of every nonnegative function over `𝒪_L^k`, in particular the integral of Corollary 4.6, is the original one divided by `q_L^k`. |
| Remark 4.7 (3) | `remark_4_7_3` (`Section4.Rem47Poles`), `remark_4_7_3_constant` (`Section4.Rem47One`), `remark_4_7_3_constant_data` (`Section4.Rem47OneData`) | proved | meromorphic continuation and the location of the poles for `l = 1`; for `F_1 = 1` the integral is `q_L^k` for every `L`, and every meromorphic function on `ℂ` that agrees with it for real `s > 0` has no pole; the conclusion of Corollary 4.6 holds for `F_1 = 1` with data that have a factor and in which every factor has `β_ν = 0` (the term `X^{k-1} (1 - X^{-1})^{-1}` with `ℓ = 1`), so the set of candidate poles is empty. The sentence on cancellations is commentary. |

## Cited hypotheses

None. No `axiom` is used, and no paper-facing statement has a literature hypothesis. Fact 4.5 (Ginsburg–Spanier,
Eilenberg–Schützenberger) is proved, disjointness included, from Mathlib's semilinear sets. `Γ(𝕊_ϖ) = ℤ vv(ϖ)` (for
the elements of `VF(𝕊_ϖ)` defined by quantifier-free formulas), which Corollary 4.6 uses, is proved without paper I's
henselization input.

## Deviations and notes

- **Strong forms.** Theorem 4.2 also states, for `p_L > N` and `b ∈ B(L)`: the formulas for the `c_i` define tuples
  of nonzero elements of `L` (so that `e_i = val(c_i(b))` is meaningful); `V_{i,b}(L) ⊆ RV(L)^{m_i}` with `vrv`
  constant on it (so that `abs(V_{i,b}(L))` is finite); the formulas for the `G_j` define functions
  `A_b(L) → L^×`; and `ExpWitness`: for `i` with `L ⊨ β_i(b)` and `V_{i,b}(L) ≠ ∅`, every `γ ∈ Δ_i(L, b)` has
  `h_i(γ, e_i) = ω(x, t) + n` and `g_i(γ, e_i) = (val G_j(x, t))_j` for some `(x, t) ∈ A_b(L)` and `n ∈ ℤ`. This is
  what clauses (a), (c), (d) of the certificate give; the paper uses it in the proof of Corollary 4.6 (claim (i))
  and in Remark 4.4 (2). The property `𝒫_𝒟` of the Claim (`PD`) contains the same clauses, so the Claim is
  stated with a stronger certified property than the paper's.
- **Corollary 4.6 in family form** (`Cor46Family`), for Remark 6.1 (3): the `F_j` take parameters `b` from a
  quantifier-free `B ⊆ VF^p`, and one `N` and one list of `R_i` serve all `L` with `p_L > N` and `ϖ_L` a uniformizer
  and all `b ∈ B(L)`. Two hypotheses on `B` are assumed; they are sufficient for this formulation, not necessary
  (some families that violate them still have fixed rational functions), but unrestricted families cannot satisfy its
  conclusion in general: `ValuesInZPi B` (the valuation of an element of
  `VF^×` defined from `b` is `n · vv(ϖ)` with `n` independent of `b`; without it the `R_i` must depend on `b`, e.g.
  for `F = y` on `B = VF^×`) and `IntegralParams B` (`val(b_i) ≥ 0`; for `B = {1/ϖ}` and `F = y x` the integral is
  `q_L^{s}` times that of `abs(x)^s`, so `β_0` would be negative). The formulas `β_i(b)` are kept. The `F_j(b, ·)`
  need not be nonzero (for `s > 0` the integrand vanishes where some `F_j` does). Corollary 4.6 as stated is the case
  `p = 0`.
- **Proposition 4.1.** `𝐗` may be any object of `μRV[r]`; the paper's `μRES[r]` is a special case. The isomorphism in
  (2) and the translate in (3) are given by quantifier-free codes with their defining properties in every model of
  `ACVFpt`. The isomorphism (`IsGammaIso`) is a bijection `I^♯ → J^♯` whose `vrv`-contraction is a function and which
  preserves the weights; injectivity of the contraction, which a morphism of `μΓ[m]` has, is not required, so (2) is
  stated for a larger class of maps.
- **Remark 4.4 (1).** The comparison with [HK, Theorem 1.3], which the paper only sketches and does not use (the
  presentation of `V_{i,b}` by generalized algebraic varieties over the residue field in the sense of [HK, §1.4]),
  has no declaration: it states no result, and the notion of generalized algebraic variety is not available in
  Lean. The rest of (1) is formalized for any continuous embedding of
  pointed local fields; the proof constructs the embedding of `L_RV(ϖ)`-structures `F ↪ L` induced by `ι` (on `VF`
  and on `RV_∞`), and the statement records its consequence for quantifier-free formulas in `VF` variables, which is
  equivalent since `rv` is surjective.
- **Remark 4.4 (3), the non-image statement.** The categories without volume forms and the map of [HK, Proposition
  10.10(2)] are not defined in Lean. As for paper I's Remark 2.12 (`remark_2_12_not_surjective`), the description of
  the image is taken as hypotheses (a cover by a part with finitely many weights and by products of the second kind),
  and the statement is over the same Laurent base `ℂ((t))` of a saturated Puiseux ambient. The proof reduces the ray
  `{u ∈ RV | vrv(u) > 0}` to paper I's bounded interval `{u | 0 < vrv(u) < vv(t)}` by restricting a hypothetical
  weight-preserving bijection to the interval; no further hypothesis is needed (in particular not the input `RY`).
- **Remark 4.4 (3), the contraction.** The statement identifies the points of `(𝔪 \ 0, vv)` with those of the lift
  `𝕃(RV^{∘∘}, id, vrv)` in every model and gives the isomorphism in `μVF[1]`, which is what Fact I.2.10 gives for a
  contraction; the resolution of Notation I.2.9 itself (here the regularization of `(x, rv(x))`) is not exhibited.
- **Remark 4.7 (3)** is stated as the existence of a meromorphic function on `ℂ` that agrees with the integral for real
  `s > 0` and is analytic at every `s` whose real part is not one of the `-a_ν/β_ν` with `β_ν > 0` (a finite set, the
  same for all `L`).
- **Faithfulness.** The paper-facing statements were compared with the paper item by item, in both directions.
