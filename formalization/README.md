# Formalization

Lean 4 formalization of the three papers in [`../paper`](../paper), one folder per paper and one
folder per section. Every section listed below is formalized (each paper's README gives the status of
its sections and the few exceptions); each section folder is its own Lake
package (Lean 4.35.0), and later sections depend on the packages of earlier ones. Results quoted
from the literature enter as explicit hypotheses, and the CI axiom audit allows only `propext`,
`Classical.choice` and `Quot.sound`. The formalizations of papers I and II are tagged `paper-I-v1`
and `paper-II-v1`. The [blueprint](../blueprint/README.md) lists the statements, their Lean
declarations and the formalized results of the other projects that supply the quoted statements.

| Paper | Folder | Sections |
| --- | --- | --- |
| I. Specialization of the Hrushovski–Kazhdan integral to local fields ([`specializing-hk.tex`](../paper/specializing-hk.tex)) | [`paper I`](<paper I>) | 2, 3, 4, 5, 6 |
| II. Uniform p-adic integration and Bernstein's theorem via the Hrushovski–Kazhdan integral ([`uniform-integration.tex`](../paper/uniform-integration.tex)) | [`paper II`](<paper II>) | 3, 4, 5, 6 |
| III. The motivic Fourier transform over local fields and over fields of Laurent series ([`motivic-fourier.tex`](../paper/motivic-fourier.tex)) | [`paper III`](<paper III>) | 3, 4, 5, 6 |

Statements of paper I are cited in papers II and III as, for instance, Lemma I.4.4; the Lean
names follow the numbering of each paper.
