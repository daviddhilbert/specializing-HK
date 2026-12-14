# Paper II, Section 5 · Integration with an additive character

Lean 4 formalization of Section 5 of paper II, [`paper/uniform-integration.tex`](../../../paper/uniform-integration.tex):
§5.1 (exponential data: Definition 5.1, Example 5.3, the characters `Ψ_L`, the integrals `𝐄_L(ψ)`,
Theorem 5.4), §5.2 (the Fourier transform of `abs(G)`: `𝒮(L^n)`, the Fourier transform, `𝓕(abs(G)_L)`,
Lemma 5.5, the data `𝐃_{a,γ}`, equation (5.2)), §5.3 (the motivic statement, Theorem 5.6), §5.4
(Theorem 5.7, Remark 5.8) and §5.5 (Lemmas 5.9–5.11 and the proof of Theorem 5.6).

**Status (2026-12-14).** `lake build` passes with no `sorry`; the axiom audit passes (1715 declarations in 27 modules
use only `propext`, `Classical.choice`, `Quot.sound`) and so does the light check. Every result of the section has a
declaration in `SpecializingHK.PaperII.Section5.Paper`, formalized in full, with no cited hypothesis, including Remark 5.2,
the quantifier-free code of Definition 5.1, the maps of Example 5.3, the distributions of §5.2 and the zero set of a
polynomial; Lemma 5.10 is Fourier-ACVF's. The statements were reviewed against the paper (see the notes).

## Building

```
lake build
```

in this folder (Lean 4.35.0). The package requires [paper II, Section 4](<../section 4>) by path (and through it
Section 3 of paper II and Sections 6, 5, 4, 3 and 2 of paper I) and inherits their pins (those of Fourier-ACVF
v1.1.1, commit `c3afe73`; see [`../../paper I/README.md`](<../../paper I/README.md>)). It also requires
[Fourier-ACVF](https://github.com/daviddhilbert/Fourier-ACVF) itself, by git at release v1.1.1
(`c3afe73eca49bbbb3998ec30045553792d5333d3`), for Lemma 5.10; that release has the same dependency pins as paper I,
so no other revision enters the workspace. `lake-manifest.json` is Section 4's manifest with every entry marked
inherited, a path entry for Section 4 and a git entry for `fourier_acvf`.

`.lake/packages` must hold Section 4's dependency build plus a build of Fourier-ACVF made against the same
dependency build (two builds of the same revisions give different `.olean` files, and Lake rejects a mix). Locally:
run `bash ci/seed-lake-packages.sh "formalization/paper II/section 5" unused` from the repository root with the
`fourier_acvf` entry not yet in the manifest (the script checks every git entry against Section 4's build, which has
no `fourier_acvf`), then add `.lake/packages/fourier_acvf` as a clone of a Fourier-ACVF checkout at `c3afe73`
together with its `.lake/build`, built against the same dependency build as paper I. Do not run `lake update` or
`lake exe cache get`. Compile single files with `lake lean <file>`, not `lake env lean <file>` (all sections share
the module root `SpecializingHK`). The axiom audit is `python3 ci/axiom_audit.py "formalization/paper II/section 5"`
and the light check `python3 ci/lean_light_check.py "formalization/paper II/section 5"`, both from the repository
root.

| Module (`SpecializingHK.PaperII.Section5.…`) | Content |
| --- | --- |
| `Analysis` | the local-field encodings and statements: `Psi` (`Ψ_L`), `IsSchwartzBruhat`, `schwartzBruhat` (`𝒮(L^n)`), `fourier`, `fourierAbs` (`𝓕(abs(G)_L)`), `AgreesOn`, `cube`, `bernY`, `bernDL`; `CubeFacts`, `FourierMem`, `AbsLocallyBounded`, `Lemma55`, `Eq52`, `Thm57`, `Rem58_2a`, `Rem58_2b`, `Rem58_2c` |
| `Statements` | the motivic encodings and statements: `ExpDatum`, `IsShift`, `mPow`, `Cond51`, `Negligible`, `StablyNegligible`, `Def51Shift`, `StableBaseChange`, `Exam53_1`, `Exam53_2`, `IsBernD`, `BernDatum`, `Thm56`, `Lemma59`, `Lemma510`, `IsAvg`, `Lemma511`; codes `ExpCode`, `expIntL`, `WellDefinedL`, `Def51ShiftCode`, `BernCode`, `Thm54`, `ExpWellDefined` |
| `Interfaces` | the properties (P1)–(P3) of the proof of Theorem 5.4 and `Θ_0`, `𝒫'` of the proof of Theorem 5.7 (`Thm57Hyp`), and the two parts of each proof (`Thm54Comp`, `Thm54Cert`, `Thm57Comp`, `Thm57Cert`) |
| `Cube` | the cube facts, Lemma 5.5 and (5.2) (`cubeFacts`, `lemma55`, `eq52`) |
| `Schwartz` | `𝒮(L^n)` is stable under the Fourier transform, local boundedness of `abs(G)_L`, Remark 5.8 (2) (`fourierMem`, `absLocallyBounded`, `rem58_2a`, `rem58_2b`, `rem58_2c_of_thm57`) |
| `ExpData` | Definition 5.1 (`def51Shift`), the text after it (`stableBaseChange`), Example 5.3 (`exam53_1`, `exam53_2`), the data `𝐃_{a,γ}` (`bernDatum`) |
| `Codes` | the codes of `𝐄[c]` and of `𝐃_{a,γ}` (`def51ShiftCode`, `bernCode`) |
| `Def51QF` | a quantifier-free code of `𝐄[c]` (`Def51ShiftCodeQF`, `def51ShiftCodeQF`) |
| `Rem52` | Remark 5.2: functions with values in the bounded Grothendieck groups and in the localized rings, their invariant subgroups, and the two equivalences (`Rem52`, `rem52`) |
| `Exam53Maps` | Example 5.3 with the maps: the restriction of `F` and the translation `z ↦ z + t` (`Exam53_1Restrict`, `Exam53_2Translate`) |
| `Distributions` | `abs(G)_L` and `𝓕(abs(G)_L)` as `ℂ`-linear maps on `𝒮(L^n)`, and the Fourier transform as a linear map of `𝒮(L^n)` (`Distr52`) |
| `ZeroSet` | the zero set of a nonzero polynomial has Haar measure zero (`ZeroSetNull`) |
| `Thm54Comp`, `Thm54CertConstructions`, `Thm54Cert`, `Thm54` | Theorem 5.4: the computation in `L`, the certificates (Lemmas I.4.6, I.5.3), the assembly and the sentence before the theorem (`thm54Comp`, `thm54Cert`, `thm54_of`, `expWellDefined_of_thm54`) |
| `Lemma59Iso`, `Lemma59Recipes`, `Lemma59` | Lemma 5.9 (`lemma59`) |
| `Lemma510` | Lemma 5.10, from Fourier-ACVF (`lemma510`) |
| `Lemma511` | Lemma 5.11 (`lemma511`) |
| `Thm56` | Theorem 5.6 from Lemmas 5.9–5.11 (`thm56_of`) |
| `Thm57Comp`, `Thm57Cert`, `Thm57` | Theorem 5.7: the computation in `L`, the certificates (from Theorem 5.6), the assembly (`thm57Comp`, `thm57Cert_of`, `thm57_of`) |
| `Paper` | the statements in the paper's numbering, `SpecializingHK.PaperII.<kind>_5_<n>` |

## Encodings

The encodings of paper I and of Sections 3 and 4 are used unchanged (their READMEs): bases (`PaperBase`, `𝕊⟨a⟩` =
`PaperBase.extend`), objects of `μVF[k]` (diamond-integral's measured VF data over the ground of a base), bounded
objects and `K^b μVF[k]` (`BddObj`, `BddK`, paper I's Definition 5.1), base change of objects and classes (paper I's
`Section5.BaseChange`), the codes of Convention I.4.2 (`VFCode`, `FormCode`), families (Definition I.4.3), models of
`HEN₀` as henselian realizations (`HenRealization`), certificates (`CertifiedAt`), the class `𝔏` (`PointedLocalField`)
and the Haar measure `haarPi` with `μ_L(𝔪_L) = 1`.

- **Valuations.** `vfValue : VF → Γ ∪ {∞}` with the paper's order; `x ∈ 𝔪` is `1 < vfValue x` and `x ∈ 𝒪` is
  `1 ≤ vfValue x`, as for paper I's objects `𝐌` and `𝐎`. `Γ` is multiplicative, so `-γ` is `γ⁻¹`. The cube
  `𝔬(a, vv(r))` is `ball a r`.
- **Exponential data** (`ExpDatum hc S k`): a bounded object `(A, ω)` over `𝕊` with a map `ξ : A → VF` definable over
  `𝕊`. The object `𝐄[c]` over a base `𝕋 ⊇ 𝕊` containing `c` is described by `IsShift`: it is the restriction of the
  base change of `(A, ω)` to `𝕋` to the set `{x ∈ A | ξ(x) - c ∈ 𝔪}`, which must be definable over `𝕋`. `𝔪^j` is
  `mPow`, the `j`-fold product of paper I's `𝐌`. Condition (5.1) for `c, t` (`Cond51`) is stated over `𝕋⟨c, t⟩`
  for all objects `𝐄_i[c]`, `𝐄_i[c + t]`, in `K^b μVF[j + k]`.
- **Codes and integrals** (Theorem 5.4). An exponential datum given by formulas is an `ExpCode`: a code `A` of an
  object and a graph `ξ`. `ExpCode.IsFamily B` is "a definable family of exponential data over `B`" (quantifier-free
  formulas; a family of objects and a function `ξ` in every model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`; bounded members over
  every `𝕄 ⊨ HEN₀`), `ExpCode.RealizesIn` relates a code at parameters to an `ExpDatum` over a base, and `expIntL` is
  `𝐄_L(ψ) = ∑_t ∫_{A_t(L)} q_L^{-ω(x,t)} ψ(ξ(x,t)) dμ_L(x)` (a sum of Bochner integrals), with `WellDefinedL` the
  conditions under which the paper defines it.
- **Local fields** (`Analysis`). The analysis is stated for an arbitrary nonarchimedean local field `K` in Mathlib's
  sense with its Borel σ-algebra. `Ψ_L` is the set of `AddChar K ℂ` trivial on `𝔪_K` and nontrivial on `𝒪_K`.
  `𝒮(L^n)` is `schwartzBruhat K n`, the `ℂ`-submodule of the locally constant functions `K^n → ℂ` with compact
  support; it is the project's single definition of the Schwartz–Bruhat space, meant to be reused by paper III. The
  Fourier transform is `φ̂(y) = ∫ φ(x) ψ(x · y) dμ`, and `𝓕(abs(G)_L)(φ) = ∫ φ̂ abs(G)_L dμ`. "Agrees with `g` on
  `W`" takes `g` as a function on `K^n` whose values off `W` play no role.
- **Polynomials and definable functions over a base.** A polynomial over `VF(𝕊)` is an `MvPolynomial` over `VF`
  with coefficients in `𝕊` (`CoeffsIn`); a definable function `e : V → VF` over `𝕊` has its graph over `V` definable
  over `𝕊` (`DefinableFunOn`), as in Fourier-ACVF's statement of Lemma 5.10. In Lemma 5.10 the polynomials are in
  `K[x_1, …, x_n, z]` with `z` the last variable (`inZ`).
- **Definable families of isomorphisms** (Lemma 5.9). The family `F_{p,p'}` is one set `Φ` definable over `𝕊`; for each
  pair `(p, p')` with equal `rv(R_i)` there is an isomorphism of `μVF[k]` over `𝕊⟨p, p'⟩` (an essential bijection
  satisfying (I.2.1)) whose graph on its source is the fibre of `Φ` over `(p, p')`. The objects `𝐗(p)` over a base
  are described by `IsFibreObj`.

## Coverage

Scope is results only: every numbered item and every result stated in running text has a declaration; claims inside
proofs do not.

Status: **proved** (proved here), **adapter** (proved here from a pinned result), **remark** (no declaration).

| Item | Lean name (`SpecializingHK.PaperII.…`) | Status | Notes |
| --- | --- | --- | --- |
| Definition 5.1 | `definition_5_1_shift` (`Section5.Def51Shift`); `definition_5_1_shift_code` (`Section5.Def51ShiftCode`); `definition_5_1_shift_code_qf` (`Section5.Def51ShiftCodeQF`) | proved | `𝐄[c]` exists and is bounded over every base containing `𝕊` and `c`. For data given by formulas: the evident formula (with an existential quantifier over the value of `ξ`, and `c` as a parameter) defines `𝐄[c]` in every model and has the points `{x ∈ A(L) \| ξ(x) - c ∈ 𝔪_L}` in each `L` where `ξ` is functional (`Def51ShiftCode`); and, as the paper says, a quantifier-free code (Convention I.4.2) defines `𝐄[c]` in every model and has these points in every `L` with `p_L > N`, for one `N` and with no hypothesis on `ξ` in `L` (`Def51ShiftCodeQF`). The notions themselves are the definitions `ExpDatum`, `Cond51`, `Negligible`, `StablyNegligible`. |
| Text after Definition 5.1 | `definition_5_1_base_change` (`Section5.StableBaseChange`) | proved | |
| Remark 5.2 | `remark_5_2` (`Section5.Rem52`) | proved | (a) `c ↦ ∑_i n_i [𝐄_i[c]]`, with values in `K^b μVF[k]_{𝕊⟨c⟩}`, is `𝔪`-invariant, and the combination is negligible iff its class in the quotient of the `𝔪`-invariant functions by the `𝒪`-invariant ones is zero; (b) the same with values in the localized rings `K^b μVF[*]_{𝕊⟨c⟩}[[𝔪]⁻¹]` (paper I's graded ring localized at the class of `𝔪`) and stable negligibility; the dimension-free ring is the degree-`0` part (paper I, Corollary 5.4), and since the `𝐄_i` all have dimension `k`, multiplying by the unit `[𝔪]^{-k}` does not change invariance, so this is the paper's statement. Invariance under `W` compares `f(c)` and `f(c + t)` after base change to `𝕊⟨c, t⟩`, for all `c` and `t ∈ W` (HK, Definition 11.1); in (b) the exponent `j` depends on `(c, t)`. The first sentences of the remark describe [HK, §11]. |
| Example 5.3 (1) | `example_5_3_1` (`Section5.Exam53_1Restrict`); `example_5_3_1_iso` (`Section5.Exam53_1`) | proved | the morphism `F` is an essential bijection satisfying (I.2.1) (a representative of the germ). For every `c`, `F` restricts to an isomorphism `𝐄[c] → 𝐄'[c]` over `𝕊⟨c⟩`: a morphism of the shifted objects represented by an essential bijection that agrees with `F` on its source (and preserves the weights at every point of its source, which is more than (I.2.1) asks); and `𝐄 - 𝐄'` is negligible. `example_5_3_1_iso` keeps the weaker form with an unnamed isomorphism. |
| Example 5.3 (2) | `example_5_3_2` (`Section5.Exam53_2Translate`); `example_5_3_2_negligible` (`Section5.Exam53_2`) | proved | existence of `𝐄⁺`; for all `c ∈ VF` and `t ∈ 𝒪`, the translation `(x, z) ↦ (x, z + t)` is a bijection of the whole domain of `𝐄⁺[c]` onto that of `𝐄⁺[c + t]` that induces an isomorphism over `𝕊⟨c, t⟩`; and `𝐄⁺` is negligible. The last sentence (the cancellation rule for characters) is commentary; its instance for `ψ ∈ Ψ_L` on `𝒪_L` is Lemma 5.5 with `γ = -1`, `a = 0`. |
| `Ψ_L`, `𝐄_L(ψ)` | `Section5.Psi`, `Section5.ExpCode.expIntL`; `theorem_5_4_well_defined` (`Section5.ExpWellDefined`) | proved | the sentence "this is the case for `p_L` large". |
| Theorem 5.4 | `theorem_5_4` (`Section5.Thm54`) | proved | the numbering is frozen; family form over a quantifier-free `B ⊆ VF^p × RV_∞^q`; also asserts that each `(𝐄_{i,b})_L(ψ)` is well defined. |
| §5.2, `𝒮(L^n)` and the Fourier transform | `section_5_2_fourier_mem` (`Section5.FourierMem`); `Section5.schwartzBruhat`, `Section5.fourier` | proved | |
| §5.2, `abs(G)_L` as a distribution | `section_5_2_abs_locally_bounded` (`Section5.AbsLocallyBounded`); `section_5_2_distributions` (`Section5.Distr52`); `Section5.fourierAbs`, `Section5.AgreesOn` | proved | `abs(G)_L` is bounded on compact sets and `φ abs(G)_L` is integrable for `φ ∈ 𝒮(L^n)`; `φ ↦ ∫ φ abs(G)_L` and `φ ↦ ∫ φ̂ abs(G)_L` are `ℂ`-linear maps `𝒮(L^n) → ℂ`, the Fourier transform is a linear map `𝒮(L^n) → 𝒮(L^n)`, and `𝓕(abs(G)_L)` is the composite. Distributions are linear functionals on `𝒮(L^n)` (the algebraic convention for nonarchimedean local fields). |
| §5.2, the zero set of `G` | `section_5_2_zero_set` (`Section5.ZeroSetNull`) | proved | for every nonzero `G ∈ L[y_1, …, y_n]` the zero set has Haar measure zero (by induction on `n` with Fubini). |
| §5.2, the cube | `section_5_2_cube` (`Section5.CubeFacts`) | proved | translate of `(𝔪_L^{γ+1})^n`, measure `q_L^{-nγ}`. |
| Lemma 5.5 | `lemma_5_5` (`Section5.Lemma55`) | proved | |
| §5.2, `𝐃_{a,γ}` | `section_5_2_bern_datum` (`Section5.BernDatum`) | proved | (i) over bases containing `a` and an element of valuation `γ`; (ii) over `𝕊⟨a⟩` for `γ = ρ(a)`, `ρ` an `𝕊`-definable `Γ`-valued map. |
| Equation (5.2) | `equation_5_2` (`Section5.Eq52`); `equation_5_2_code` (`Section5.BernCode`) | proved | `Eq52` with the integral `bernDL`; `BernCode` gives the code of `𝐃_{a,γ}` and identifies its integral `expIntL` with `bernDL`. |
| Theorem 5.6 | `theorem_5_6` (`Section5.Thm56`) | proved | from Lemmas 5.9–5.11. |
| Theorem 5.7 | `theorem_5_7` (`Section5.Thm57`) | proved | for every nonarchimedean local field (a point `ϖ_L` is chosen in the proof; the property does not depend on it). |
| Remark 5.8 (1), (3) | — | remark | literature; a general comment. |
| Remark 5.8 (2) | `remark_5_8_2a`, `remark_5_8_2b`, `remark_5_8_2c` | proved | for continuous characters (see the notes); (c) is Theorem 5.7 for every nontrivial continuous character. The last sentence is a non-claim. |
| Lemma 5.9 | `lemma_5_9` (`Section5.Lemma59`) | proved | with a definable family of isomorphisms (see Encodings). |
| Lemma 5.10 | `lemma_5_10` (`Section5.Lemma510`) | adapter | Fourier-ACVF v1.1.1, `FourierSection5.SpecHK.specHK_lemma810`, with a paper-I base turned into Fourier-ACVF's setting. |
| Lemma 5.11 | `lemma_5_11` (`Section5.Lemma511`) | proved | (a) the object `𝐀_ζ` exists and is bounded; (b) the class identity. |
| Remark 5.12 | — | remark | comparison with [HK, §11.2]; provenance of the argument. |

## Cited hypotheses

None. No `axiom` is used, and no paper-facing statement has a literature hypothesis. The results the paper quotes in
this section come from the pinned packages and paper I: Lemmas I.4.6 and I.5.3, Fact I.3.2, Fact I.2.10 and Lemma I.2.2
from paper I; [HK, Lemma 5.13(1)] (a definable set of full `VF`-dimension contains an open polydisc) from
fubini-theorems (`DiamondIntegral.Section2.lemma_2_17`); Lemma 5.10 from Fourier-ACVF; quantifier elimination for ACVF
and its normal form from ACVF-QE, special-transformations and Fourier-ACVF; the Haar measure and characters of finite
groups from Mathlib.

## Deviations and notes

- **Theorem 5.4: boundedness of the family.** By Definition I.4.3 the members `𝐄_b` of a definable family are objects
  over every base that contains `ϖ` and `b` (the structure `𝕊_ϖ⟨b⟩` itself need not be a base when `b` has `RV`
  coordinates), in particular over every `𝕄 ⊨ HEN₀` with `b ∈ B(𝕄)`. `ExpCode.IsFamily` asks the members to be
  bounded over these `𝕄`, which is what the paper's family of bounded objects gives.
- **Theorem 5.4: the proof** is split into the certificates of (P1)–(P3) and the computation in `L`
  (`Interfaces`). (P2) is recorded as "`ξ` defines a function and the sets `{x ∈ A_t(L) \| ξ(x) - c ∈ 𝔪_L}` are Borel",
  which is what the computation uses.
- **Remark 5.8 (2)** concerns continuous characters, as the paper says: a discontinuous character of `(L, +)` is
  not of the form `x ↦ ψ(ex)`.
- **`𝐃_{a,ρ(a)}` over `𝕊⟨a⟩`** (the text before (5.2)) needs `ρ` definable over `𝕊`, as the paper says.
- **Theorem 5.7** quantifies over all nonarchimedean local fields (with the Borel σ-algebra); the proof chooses a
  point `ϖ_L` to apply the results for `𝔏`, as the paper does.
- **Theorem 5.6** states (5.1) over `𝕊⟨a, a', r'⟩⟨c, t⟩` for the data `𝐃_{a', vv(r')}`, `𝐃_{a, ρ(a)}` over
  `𝕊⟨a, a', r'⟩`, for all `c ∈ VF` and `t ∈ 𝒪`, and stable negligibility over `𝕊⟨a, a', r'⟩`.
- **Faithfulness.** The paper-facing statements were compared with the paper item by item, in both directions.
