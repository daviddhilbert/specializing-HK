# Paper III: The motivic Fourier transform over local fields and over fields of Laurent series

Lean 4 formalization of paper III, [`paper/motivic-fourier.tex`](../../paper/motivic-fourier.tex), one section at a time.
It builds on the formalizations of papers I and II (`formalization/paper I`, tag `paper-I-v1`; `formalization/paper II`,
tag `paper-II-v1`) and on Fourier-ACVF release v1.1.1. Each section is a Lake package. Section 3 requires paper II's
Section 5 by path, whose additive characters, Schwartz–Bruhat functions and Fourier transform on `L^n` it reuses;
Section 4 requires Section 3, Section 5 requires paper II's Section 5, and Section 6 requires Sections 4 and 5.

| Section | Title | Status |
| --- | --- | --- |
| [`section 3`](<section 3>) | The coefficient rings of the Fourier transform | formalized: Propositions 3.1–3.3, 3.5–3.8, Corollary 3.4, their versions for definable families and the results stated in the text, except the sentence that `sp` need not be injective, proved only for the points of a given parity (see the section README); cited hypotheses: Engler–Prestel (paper I's henselization input, for `Γ(𝕊_ϖ) = ℤ v(ϖ)` only) |
| [`section 4`](<section 4>) | Realization over a field of Laurent series | formalized: Lemmas 4.1, 4.3, 4.4, 4.8, 4.14, Definition 4.2, Theorems 4.5, 4.11, Propositions 4.6, 4.7, 4.9, 4.10, 4.13, 4.15, 4.17, Corollary 4.16, Example 4.12 and the results stated in the text, except two illustrations (see the section README); cited hypotheses: Engler–Prestel (henselization, for Corollary 4.16) |
| [`section 5`](<section 5>) | Points with large residue characteristic | formalized: Proposition 5.1 and the claims after it proved, except one claim the paper does not argue (see the section README); cited hypotheses: Lang–Weil, Chebotarev (quadratic case), EGA IV₃ 9.7.7, Engler–Prestel (henselization) |
| [`section 6`](<section 6>) | Number-field bases | formalized: Remark 6.1 (1)–(3), that is, the results of Section 3 over `𝕊_{E,ϖ}` and the members of `𝔏_E` with bounds independent of the roots (with the same exception for the non-injectivity of `sp` as in Section 3), the realizations over `k((t))` of item (2) and Proposition 5.1 for formulas with the root; cited hypotheses: paper I's henselization input for `Γ(𝕊_{E,ϖ}) = ℤ v(ϖ)` in item (1), those of Corollary 4.16 for item (2) and of Proposition 5.1 for item (3) |
