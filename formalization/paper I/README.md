# Paper I: Specialization of the Hrushovski–Kazhdan integral to local fields

Lean 4 formalization of paper I, [`paper/specializing-hk.tex`](../../paper/specializing-hk.tex), one section at a time.

| Section | Title | Status |
| --- | --- | --- |
| [`section 2`](<section 2>) | Preliminaries | formalized: every item 2.1–2.15 and every input; readings (including the cover form of Remark 2.12, second paragraph) listed in its README |
| [`section 3`](<section 3>) | Henselian substructures and rational points | formalized: every item 3.1–3.5; readings listed in its README |
| [`section 4`](<section 4>) | Local fields | formalized: every item 4.1–4.17, the setup of §4.1 and the replacement of `𝕌`; one cited hypothesis (Engler–Prestel); readings listed in its README |
| [`section 5`](<section 5>) | Rings of bounded objects | formalized: every item 5.1–5.7 and every input; no cited hypothesis of its own (the `*_pointed` forms use Section 4's); readings listed in its README |
| [`section 6`](<section 6>) | Number-field bases | formalized: the setting, Lemmas 6.1–6.2, Theorem 6.3 with the sentences after it, Corollary 6.4, and the Introduction's sentence on uniformity in `ϖ_L`; the Engler–Prestel hypothesis of Section 4 at `E(ϖ)`; readings listed in its README |

## Packages and names

Each section folder is a Lake package (Lean 4.35.0), laid out as in `integration in TCVF/section N`.

| Section | Package | Library | Module root | Requires |
| --- | --- | --- | --- | --- |
| 2 | `specializing_hk_paper_i_section2` | `SpecializingHKPaperISection2` | `SpecializingHK.PaperI.Section2` | the pinned dependencies below, by git |
| 3 | `specializing_hk_paper_i_section3` | `SpecializingHKPaperISection3` | `SpecializingHK.PaperI.Section3` | `section 2`, by path |
| 4 | `specializing_hk_paper_i_section4` | `SpecializingHKPaperISection4` | `SpecializingHK.PaperI.Section4` | `section 3`, by path |
| 5 | `specializing_hk_paper_i_section5` | `SpecializingHKPaperISection5` | `SpecializingHK.PaperI.Section5` | `section 4`, by path |
| 6 | `specializing_hk_paper_i_section6` | `SpecializingHKPaperISection6` | `SpecializingHK.PaperI.Section6` | `section 5`, by path |

- Each library contains the root module and all of its submodules (`globs = ["SpecializingHK.PaperI.SectionN.*"]`).
- Internal declarations go in the namespace of their module, for example `SpecializingHK.PaperI.Section2`.
- The statements in the paper's numbering keep the names planned in the [blueprint](../../blueprint/README.md), for
  example `SpecializingHK.PaperI.lemma_2_2` and `SpecializingHK.PaperI.theorem_4_13`. They are collected in the
  module `SpecializingHK.PaperI.SectionN.Paper` of each package.
- The files are plain Lean files, not `module` files: the pinned dependencies are not modules, and a `module`
  cannot import them.
- Papers II and III use the same scheme (`SpecializingHK.PaperII.Section3`, …).

Section 2 requires, by git, the packages that paper I uses, at the pins of
[Fourier-ACVF](https://github.com/daviddhilbert/Fourier-ACVF) release v1.1.1 (commit `c3afe73`), the release the
papers cite; its pins and Lean version are those of v1.0.0. The exception is `hilbert-mathlib`: it is at a later
commit that adds modules to the one Fourier-ACVF pins (`3f3efa8`) and changes no existing one. Four of the new
modules were extracted from paper III (`RationalGraphsAux1` and `Roots` of Section 4, `ValueMaps` and `FieldAux` of
Section 5), whose files import them:

| Package | Revision |
| --- | --- |
| `mathlib` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| `acvf_qe` | `1018f7a36f0c2435e9146915ef7a0f60ba19dbd4` |
| `hilbert-mathlib` | `cc6cace1f1b0b1319259318269ae39a800ad93a8` |
| `special_transformations` | `37e4dfacb293f38db28b2d8eca46a285eead3127` |
| `integration_in_acvf` | `7238c3863ef7ea65ab3c21bcb0982be4cac9728f` |
| `diamond_integral` | `3924de213bae694a226810b5ee5aa0db8d208dec` |
| `fubini_theorems` (through `diamond_integral`) | `5b547c1ab198c59ca380993afb3a779579696a80` |

Fourier-ACVF itself is not required by paper I; Section 3 of paper III requires it at `c3afe73`, with the same
pins except `hilbert-mathlib`.

To build a section, `lake build` in its folder. The dependencies are large (about 80 GB of compiled files, most of
them not in any cache), so `.lake/packages` is filled from an existing build of the same revisions instead of being
downloaded and built: APFS clones (`cp -c -R`) take no extra disk space and Lake accepts the copied files. Do not
run `lake update` or `lake exe cache get` in these folders.

All dependencies of a package must come from one build: two builds of the same revisions produce different `.olean`
files (only Mathlib's, which come from its cache, agree), so Lake rejects a mixture. Since Sections 3–6 require the
previous section by path, all five sections share one dependency build; the later sections clone Section 2's
`.lake/packages`. Locally this is Fourier-ACVF's dependency build. Of the modules paper I uses, it lacked only
diamond-integral's `«section 8».Remark87`, which is needed in Section 2 and was built there. (It also lacks 157
modules of diamond-integral's section 6, which paper I does not need: Section 5 applies Corollary 6.23 to the
proved Γ-linearity input itself.) CI seeds Section 2 instead from
diamond-integral's own build, which covers everything Section 2 imports (the first CI run built and audited Section 2
in under three minutes); the later sections reuse Section 2's dependency build, and modules they need beyond it are
built on first use and kept by the runner.

## Plan

The sections are formalized in order; a section starts when the previous one is done. Each section is done when its
package builds with no `sorry`, the axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`, every
numbered item of the section has a paper-facing statement that says what the paper says, checked against the paper
by an independent review, and the blueprint statuses are updated. Heavy results from the literature enter as explicit hypotheses with precise references, never as
`axiom`; results formalized in the pinned packages are used directly.

1. **Section 2, Preliminaries** (Notation 2.1 – Lemma 2.15 and the inputs listed in the blueprint). It begins with the
   blueprint's integration test, which fixes the encodings that every later section uses: the `L_RV(ϖ)`-structure of a
   valued field (sorts `VF` and `RV_∞ = RV ∪ {∞}`) in the language of special-transformations, the pointed structure
   `(L, ϖ_L)` on a nonarchimedean local field, one quantifier-free disc formula interpreted both in `L` and in a model
   of ACVF, the normalized order and the Haar measure with `μ_L(𝔪_L) = 1`, and the mass of an RV fibre,
   `μ_L(t^♯(L)) = q_L^{-Σ vrv(t_i)}` (with the empty VF tuple, and a distinguished point of order two). These
   local-field definitions stay in the Section 2 package and are used by Section 4. The rest of the section: traces,
   bases and RV-polydiscs (2.1), presentations of Γ-valued functions (2.2), the polynomial lemma (2.3), the measured
   categories and their Grothendieck semirings (2.4, 2.5), the HK integral, proved in diamond-integral with no
   literature hypothesis (2.6), special bijections, resolutions and contractions (2.7–2.10), the tensor presentation
   and its failure (2.11, 2.12), and the monomial decompositions (2.13–2.15). Done: about 8,450 lines in 26 modules.
2. **Section 3, Henselian substructures and rational points** (Definition 3.1 – Proposition 3.5). Fact 3.2 comes from
   special-transformations (Lemma 6.2). Done: about 1,150 lines in 8 modules, with no literature hypothesis.
3. **Section 4, Local fields** (the setup of 4.1, Lemmas 4.1–4.9, the specialization maps, Theorems 4.11 and 4.13,
   Corollaries 4.15–4.17). The cited input is the henselization of the pointed base (Engler–Prestel), as an explicit
   hypothesis. The saturated, strongly homogeneous ambient after Lemma 4.1 is not a cited input: fubini-theorems proves
   its existence from Mathlib. Done: about 16,900 lines in 25 modules.
4. **Section 5, Rings of bounded objects** (Definition 5.1 – Corollary 5.7), with the bounded integral of Forey–Yin
   (Theorem 5.6) from diamond-integral. Done: about 11,200 lines in 16 modules, with no cited hypothesis of its own (the forms from the
   primitive pointed setting use Section 4's henselization input).
5. **Section 6, Number-field bases** (the setting, Lemma 6.1 – Corollary 6.4): the results of Sections 4 and 5 over
   `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` for a number field `E = ℚ(ϑ)`, on the local fields with a root of `P`. The proofs generalize
   the Section 4 and 5 constructions to codes in a fixed tuple of VF parameters. Done: about 7,900 lines in 14 modules,
   with the Section 4 Engler–Prestel hypothesis applied at `E(ϖ)`.

Before a section is reported done, its package is rebuilt, the axiom audit is run, and the paper-facing statements
are compared with the paper, once directly and once in an independent review.
