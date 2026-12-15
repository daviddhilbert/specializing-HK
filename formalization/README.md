# Formalization

Lean 4 formalization of the three papers in [`../paper`](../paper), one folder per paper and one
folder per section, formalized one section at a time, starting with paper I. Each section folder
becomes its own Lake package (Lean 4.35.0) when its work starts; later sections depend on the
packages of earlier ones. The [blueprint](../blueprint/README.md) lists the statements, their
planned Lean targets and the formalized results of the other projects that supply the quoted
statements.

| Paper | Folder | Sections |
| --- | --- | --- |
| I. Specialization of the Hrushovski–Kazhdan integral to local fields ([`specializing-hk.tex`](../paper/specializing-hk.tex)) | [`paper I`](<paper I>) | 2, 3, 4, 5 |
| II. Uniform p-adic integration and Bernstein's theorem via the Hrushovski–Kazhdan integral ([`uniform-integration.tex`](../paper/uniform-integration.tex)) | [`paper II`](<paper II>) | 3, 4, 5 |
| III. The motivic Fourier transform over local fields and over fields of Laurent series ([`motivic-fourier.tex`](../paper/motivic-fourier.tex)) | [`paper III`](<paper III>) | 3, 4, 5, 6 |

Statements of paper I are cited in papers II and III as, for instance, Lemma I.4.4; the Lean
names follow the numbering of each paper.
