# Paper II, Section 3 · Definable sets over henselian fields

Lean 4 formalization of Section 3 of paper II, [`paper/uniform-integration.tex`](../../../paper/uniform-integration.tex):
§3.1 (elimination of field quantifiers: Fact 3.1, Proposition 3.2), §3.2 (definable bijections: Lemma 3.3,
Remark 3.4, Proposition 3.5) and §3.3 (local fields: the claim before Theorem 3.6, Theorem 3.6, Remark 3.7).

**Status (2026-12-09).** `lake build` passes with no `sorry`; the axiom audit passes (987 declarations in 14
modules use only `propext`, `Classical.choice`, `Quot.sound`) and so does the light check. Every result of the section has
a declaration in `SpecializingHK.PaperII.Section3.Paper`, formalized in full, with no cited hypothesis; the
statements were reviewed against the paper (see the notes).

## Building

```
lake build
```

in this folder (Lean 4.35.0). The package requires [paper I, Section 6](<../../paper I/section 6>) by path (and
through it Sections 5, 4, 3 and 2 of paper I) and inherits their pins (those of Fourier-ACVF v1.1.1, commit `c3afe73`;
see [`../../paper I/README.md`](<../../paper I/README.md>)). `lake-manifest.json` is paper I Section 6's manifest with
every entry marked inherited and a path entry for paper I Section 6 (the inherited path entries point to the paper I
folders). `.lake/packages` must be an APFS clone of paper I Section 6's:
`bash ci/seed-lake-packages.sh "formalization/paper II/section 3" unused` from the repository root. Do not run
`lake update` or `lake exe cache get`. Compile single files with `lake lean <file>`, not `lake env lean <file>` (all
sections share the module root `SpecializingHK`). The axiom audit is
`python3 ci/axiom_audit.py "formalization/paper II/section 3"` and the light check
`python3 ci/lean_light_check.py "formalization/paper II/section 3"`, both from the repository root.

| Module (`SpecializingHK.PaperII.Section3.…`) | Content |
| --- | --- |
| `Statements` | the encodings and every statement of the section as a proposition (`Fact31Raw`, `NormalFormVFQF`, `Prop32`, `Lemma33`, `Prop35`, `Thm36_1`, `Thm36Data`, `Thm36_2`, `Thm36_3`, `Rem34`) |
| `FieldQE` | Fact 3.1 for raw formulas of the one-sorted encoding with named constants (`fact31Raw`) |
| `NormalForm` | the syntactic normal form behind Proposition 3.2 (`normalFormVFQF`) |
| `Prop32` | Proposition 3.2 (`prop32_of_normalForm`) |
| `Lemma33` | Lemma 3.3 (`lemma33_of_prop32`) |
| `Rem34` | the example of Remark 3.4 (`rem34`) |
| `Prop35` | Proposition 3.5 (`prop35_of_lemma33`) |
| `Thm36One` | Theorem 3.6 (1), family form (`thm36_1_of_normalForm`) |
| `Thm36Two` | Theorem 3.6 (2), family form (`thm36_2_of_prop35`) |
| `Prop32Pullback` | the second sentence of Proposition 3.2 (`prop32Pullback_of_prop32`) |
| `JacobianMorphism` | the claim before Theorem 3.6 (`jacobian_morphism`) |
| `Thm36Three` | Theorem 3.6 (3), family form (`thm36_3`) |
| `Paper` | the statements in the paper's numbering, `SpecializingHK.PaperII.<kind>_3_<n>` |

## Encodings

The encodings of paper I are used unchanged (its section READMEs): the tagged one-sorted encoding of `L_RV` with the
sorts `VF` and `RV_∞ = RV ∪ {∞}` (`iVF`, `iRV`, `∞` the constant `rvZero`), `L_RV(ϖ) = LRVpt = LRV[[Unit]]`,
`Holds`, `HEN0`, `ACVFpt`, henselian substructures (`Section3.IsHenselian`), the class `𝔏` (`PointedLocalField`,
`L.HoldsAt₂`, `L.RV = RV_∞(L)`, `rvL`, `polyEval`), the codes of Convention I.4.2 (`FormCode`, `valueL`), `qpowQ`
and the Haar measure `haarPi` with `μ_L(𝔪_L) = 1`.

- **`L_RV^+` and `T^+_𝕊`.** `L_RV^+` is special-transformations' `Expanded E = L_RV ⊕ E` for any language `E`; the
  expanded henselian theory `HenselianTheory.expanded E` requires the symbols of `E` to take and give values in `RV`
  (`extraSortAxioms`). The paper's expansions by relation symbols on `RV` are the case where `E` has no function
  symbols. `T^+_𝕊` is `HenselianTheory.named E 𝕊`: the expanded theory of henselian valued fields of residue
  characteristic 0 (with the canonical normalization of off-sort values of the encoding), the constants of `𝕊` and
  the atomic diagram of `𝕊`.
- **Formulas.** Formulas of the many-sorted language are the well-sorted ones (`WellSorted`); "without quantifiers of
  the sort `VF`" is `IsVFQF`. The raw forms (`Fact31Raw`, and the formulas `χ` of `Prop32`) also cover formulas of
  the one-sorted encoding that are not well sorted, on tuples of the declared sorts.
- **Polynomials.** A polynomial in `x` over `VF(𝕊)` is a term built from the variables, the constants of `𝕊` of sort
  `VF` and the ring operations of `VF` (`IsVFPoly`); `L_RV` has no other function symbol on `VF`. In Theorem 3.6 (1)
  the polynomials are elements of `ℤ[ϖ][b][x]` (`MvPolynomial (Option (Fin (p + k))) ℤ`, evaluated by `polyEval`).
- **Formulas in the sort `RV`.** In `Prop32`: well sorted with all free variables of sort `RV` and no `VF`
  quantifier. In Theorem 3.6 (1), for `L_RV(ϖ)`: `IsRVFormula` (atoms are relations of the sort `RV` between
  `RV`-terms, quantifiers are guarded by `RV`, and the only `VF`-terms are polynomials in `ϖ` under `rv`).
- **`dcl⁺` and `dcl`.** `b ∈ dcl⁺(𝕊, a)` is Mathlib's `Set.Definable` of `{b}` in `𝕄⁺` (language `Expanded E`) with
  parameters `𝕊 ∪ a`; `b ∈ dcl(𝕊, a, e)` is the same in `𝕌` in `L_RV`. `RV(𝕄) = RV_∞(𝕄) \ {∞}` (`IsRVUnit`).
- **Setting of §§3.1–3.2.** `𝕌` is a canonical model of ACVF(0,0); `𝕄` a henselian substructure; `𝕄⁺` an
  `Expanded E`-structure on `𝕄` extending its induced `L_RV`-structure, with the `E`-symbols on `RV`; `𝕊 ≤ 𝕄`. `𝕌`
  contains the algebraic closure of `VF(𝕄)` automatically, since `VF(𝕌)` is algebraically closed.
- **Bijections definable in `𝕌`.** In Proposition 3.5, `H_i` is given by its graph, a set of tuples of `𝕌` definable
  over `𝕊`, which is the graph of a bijection between tuples of the declared sorts commuting with the projection to
  the last `l_i` coordinates (`IsCommutingBijGraph`). In Theorem 3.6 the graph is a quantifier-free
  `L_RV(ϖ)`-formula `θ_i` with that property in every model of `ACVFpt` at every parameter in `B`
  (`IsCommutingBij`), and `H_i(x, ε(x)) = (F_L(x), ε(x))` is read in `L` through `θ_i`.
- **Family form of Theorem 3.6** (the design rule of paper II's plan, for Remark 6.1). The formulas take parameters
  `(b, c)` (VF and `RV_∞`) in a quantifier-free set `B`; one `N` serves all `L` with `p_L > N` and all
  `(b, c) ∈ B(L)`; in (1) the polynomials have coefficients in `ℤ[ϖ][b]`; in (3) the integrals are over the fibres
  at `(b, c)`. The paper's statement is the case `p = q = 0`, where `B` is a point.
- **`J_L`** (Theorem 3.6 (3)). `J_H(x) = vv(Jac H(x))` if the Jacobian is defined and nonzero, `0` otherwise, with
  special-transformations' Jacobian (`HasVFJacobianAt`, the determinant of the partial derivatives) of a local function
  agreeing with the fibre map `H_{i,z}` on a ball (`HasFibreJacobian`). The function `(x, z) ↦ J_{H_{i,z}}(x)` is
  presented (Convention I.4.2) as `vv ∘ g_i` for a quantifier-free graph `g_i` of a function into `VF^×`
  (`PresentsFibreJacobian`); `J_L` (`jacobianL`) is the normalized valuation of the value of `g_i` at
  `(x, ε_{L,i}(x))` in `L`, `∞` where undefined. `σ` ranges over quantifier-free form codes that define a function
  `VF^k → Γ` in `𝕌` (`FormCode.IsTotalIn`).

## Coverage

Scope is results only: every numbered item and every result stated in running text has a declaration; claims inside
proofs do not.

Status: **provided** (a pinned package proves it), **proved** (proved here), **remark** (no declaration).

| Item | Lean name (`SpecializingHK.PaperII.…`) | Status | Notes |
| --- | --- | --- | --- |
| Fact 3.1 | `fact_3_1`; `fact_3_1_raw` (`Section3.Fact31Raw`) | provided; proved | `fact_3_1` is special-transformations' `Section6.Paper.proposition_6_4` (well-sorted formulas of `L_RV^+(𝕊)`, modulo `HenselianTheory.named E 𝕊`); `fact_3_1_raw` extends it to every formula of the one-sorted encoding, on tuples of the declared sorts, from special-transformations' raw elimination (the atomic sorting of the `RV` function symbols of `E` is proved here). |
| Proposition 3.2 | `proposition_3_2` (`Section3.Prop32`) | proved | `P_i` are polynomial terms over `VF(𝕊)` (`IsVFPoly`), `ψ` is well sorted, with free variables of sort `RV` and no `VF` quantifier; `χ` may be any formula of the encoding. The syntactic step is `Section3.normalFormVFQF` (`NormalFormVFQF`). |
| Proposition 3.2, second sentence | `proposition_3_2_pullback` (`Section3.Prop32Pullback`) | proved | the set defined by `χ` (on sorted tuples) is the preimage of the set defined by `ψ` under `(x, t) ↦ (rv(P_1(x)), …, t)`. |
| Lemma 3.3 | `lemma_3_3` (`Section3.Lemma33`) | proved | `𝕌` any canonical model of ACVF(0,0) containing `𝕄` (no saturation needed); `e` in `RV(𝕄) = RV_∞(𝕄) \ {∞}`. Proof route differs from the paper's (see notes). |
| Remark 3.4 | `remark_3_4` (`Section3.Rem34`) | proved | the example: the only `ℚ((t))`-point of `y₁² = 2 y₂²` is the origin (leading coefficients), and over `ℝ((t)) ⊇ ℚ((t))` the curve has nonzero points `(√2 tᴺ, tᴺ)` of every order `N`, so the origin is not isolated. The rest of the remark is commentary on the proof of HK Lemma 12.10. |
| Proposition 3.5 | `proposition_3_5` (`Section3.Prop35`) | proved | `X`, `Y` may have `RV_∞` coordinates (more general than the paper's `RV`); `ε_i` into `RV(𝕄)`; `H_i` given by graphs definable in `𝕌` over `𝕊`, bijections of tuples of the declared sorts commuting with the projections (`IsCommutingBijGraph`). Compactness replaces the `κ⁺`-saturated extension. |
| Claim before Theorem 3.6 | `claim_before_theorem_3_6` (= `Section3.jacobian_morphism`) | proved | in diamond-integral's measured VF category over a `GammaGroundContext` (paper I's bases): (a) nonzero Jacobian off a definable set of VF-dimension `< k`; (b) for every object `(ran H, σ)` an object `(dom H, ω)` with `ω(p) = σ(H p) · J_H(p)` at every point (`J_H` the value of the nonzero Jacobian, the neutral element where there is none), an essential bijection agreeing with `H` satisfying (2.1), a morphism and equal classes. |
| Theorem 3.6 (1) | `theorem_3_6_1` (`Section3.Thm36_1`) | proved | family form; `P_i ∈ ℤ[ϖ][b][x]`; `ψ` in the sort `RV` (`IsRVFormula`); Borel, disjoint union over `s ∈ RV_∞(L)^r`; the family `A_{b,s}` is given by a quantifier-free `α` that defines `{rv(P_i) = s_i}` in every valued field with a point. |
| Theorem 3.6 (2) | `theorem_3_6_2` (`Section3.Thm36_2`, `Thm36Data`) | proved | family form; `θ_i` quantifier free, the graph of a bijection commuting with the projections in every model of `ACVFpt` at every parameter of `B`, and in every `L` with `p_L > N`; `ε_i` into `RV(L)`. |
| Theorem 3.6 (3) | `theorem_3_6_3` (`Section3.Thm36_3`) | proved | family form, for every datum satisfying (2): quantifier-free presentations `vv ∘ g_i` of `(x, z) ↦ J_{H_{i,z}}(x)` exist, and for every such presentation and every quantifier-free `σ` that defines a function `VF^k → Γ` in `𝕌` there is `N_σ` with `σ` finite on `L^k`, `J_L` finite on `X_L` and the integral identity for `p_L > N_σ`. |
| Remark 3.7 (1) | — | remark | the paper says it does not prove it. |
| Remark 3.7 (2) | — | remark | the same proof for expansions of the `L` by relations on `RV` (Denef–Pas) is not formalized: it would need a new language for the local fields with its own `HEN₀` and transfer. The motivic side is covered, since Propositions 3.2, 3.3 and 3.5 are stated for an arbitrary expansion `E` of `L_RV` by symbols on `RV`. |

## Cited hypotheses

None. No `axiom` is used, and no paper-facing statement has a literature hypothesis. The results the paper quotes in
this section come from the pinned packages: Fact 3.1 is special-transformations' Proposition 6.4 (and its raw
elimination `HenselianRelationalSorting.eliminate`); Fact I.3.2, quantifier elimination for ACVF, henselian envelopes
and the finite coding of `RV` come from paper I, ACVF-QE and special-transformations; saturated extensions are not
needed (compactness is used instead); the Jacobian facts come from special-transformations and diamond-integral.

## Deviations and notes

- **Reading of `RV(𝕄)`.** The paper's `RV(𝕄) = RV_∞(𝕄) \ {∞}` is kept in Lemma 3.3 (`e`), Proposition 3.5 (`ε_i`) and
  Theorem 3.6 (2) (`ε_{L,i}`). The proof of Lemma 3.3 in the paper produces `e_j = (rv(P_i(a, b_j)))_i`, which may
  contain `∞`; the Lean proof drops the coordinates equal to `∞` (definable without parameters). The paper's proof
  is to be corrected accordingly.
- **Lemma 3.3, another route.** The Lean proof does not use `C`-minimality or the cofinality of `Γ(𝕄)`: by the normal
  form, if no nonzero `P_i(a, ·)` vanished at `b_j`, every `rv(P_i(a, ·))` would be constant near `b_j`, and points of
  `VF(𝕄)` near `b_j` (the valuation of `𝕄` is nontrivial) would lie in `D(𝕄) = {b_j}`. So `b_j` is a root of a nonzero
  polynomial over `(𝕊, a)`, and `b` lies in a finite set definable over `(𝕊, a)`, which finite coding in `RV`
  (special-transformations' Lemma 3.9) and Fact I.3.2 turn into `e`.
- **Proposition 3.5** uses compactness (`Theory.isSatisfiable_iff_isFinitelySatisfiable`) and henselian envelopes
  (special-transformations' native envelopes) instead of a `κ⁺`-saturated extension; the graphs of the `H_i` are made
  quantifier free by quantifier elimination in ACVF. `X` and `Y` may have `RV_∞` coordinates.
- **Expansions.** `E` may have function symbols on `RV` as well as relation symbols; the paper's case is `E`
  relational. `T^+_𝕊` contains the canonical normalization of off-sort values of the one-sorted encoding (as paper I's
  `HEN` does); it does not restrict the class of valued fields.
- **§3.3, "We now take `L_RV^+ = L_RV(ϖ)`."** Read literally this contradicts §3.1, where `L_RV^+` adds relation
  symbols on `RV` only, since `ϖ` is a constant of sort `VF`; the proof of Theorem 3.6 (1) lets `ϖ` enter through the
  base. The Lean statements take no expansion and let `ϖ` enter as the constant of `L_RV(ϖ)` (paper I's `LRVpt`); in
  the proof of Theorem 3.6 (1), `ϖ` becomes a free variable of sort `VF` for the elimination.
- **Theorem 3.6 in family form.** The data are formulas (syntax) interpreted in each `L`. The paper's statement is
  the case `p = q = 0`. `theorem_3_6` is the conjunction of (1)–(3). In (3), `σ` ranges over quantifier-free form
  codes that define a function `VF^k → Γ` in `𝕌`, and `J` is presented by a quantifier-free graph of a function into
  `VF^×` (Convention I.4.2, with `J = vv ∘ g`); the Jacobian of `H_{i,z}` at `x` is taken for a local function
  agreeing with `H_{i,z}` on a ball in the fibre of `D_i`.
- **Strong forms.** `α` in (1) defines the sets `A_{b,s}` in every valued field with a point (not only in the `L`);
  in (2) each `θ_i` is also a commuting bijection in `L` for `p_L > N`; the second sentence of Proposition 3.2 has its
  own declaration; in (3) `J_L` takes no value `∞` on `X_L`, and `σ` takes no value `∞` in `L` (otherwise both sides
  could vanish trivially).
- **The claim before Theorem 3.6.** The statement gives an essential bijection that agrees with `H` and satisfies
  (2.1) on a source with small complement, which is the definition of a morphism of `μVF[k]`; the groupoid morphism
  `W → V` is its germ.
- **Remark 3.4.** Non-isolation of the origin is witnessed in `ℝ((t)) ⊇ ℚ((t))` with the `t`-adic valuation, by the
  points `(√2 tᴺ, tᴺ)`.
- **Faithfulness.** The paper-facing statements were compared with the paper item by item, in both directions.
