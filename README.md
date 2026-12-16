# specializing-HK

Specialization of the Hrushovski–Kazhdan integral to nonarchimedean local fields.

The material is divided into three papers, in [`paper/`](paper), each with a compiled copy. They are
drafts.

1. **Specialization of the Hrushovski–Kazhdan integral to local fields**
   ([`specializing-hk.tex`](paper/specializing-hk.tex), [PDF](paper/specializing-hk.pdf)). The general
   formalism, for volume forms that take values in the value group:
   - the integral with Γ-volume forms over algebraically closed valued fields of equicharacteristic
     zero, special bijections, and the decompositions of definable sets in RV;
   - rational points over henselian fields of residue characteristic zero;
   - local fields: the specialization maps (weighted counts of rational points in RV, Haar integrals
     in VF), their compatibility with the motivic integral for large residue characteristic, and the
     change of variables formula;
   - rings of bounded objects; the restriction to bounded objects is necessary for the passage from
     semirings to rings; the ring of the bounded integral of Forey and Yin is covered.
2. **Uniform p-adic integration and Bernstein's theorem via the Hrushovski–Kazhdan integral**
   ([`uniform-integration.tex`](paper/uniform-integration.tex), [PDF](paper/uniform-integration.pdf)).
   Applications:
   - sets and bijections definable, with quantifiers, in a henselian field;
   - a uniform formula for integrals over local fields, which replaces the argument for Theorem 1.3
     of *Integration in valued fields* (the tensor decomposition used there is replaced by a
     monomial decomposition), and the rationality of Igusa integrals, uniformly for large residue
     characteristic;
   - integrals with an additive character: combinations of exponential data that vanish by the
     cancellation rule specialize to zero; the motivic Fourier transform of |G| is locally constant
     away from a hypersurface, and the analogue of Bernstein's theorem for local fields of large
     residue characteristic follows.
3. **The motivic Fourier transform over local fields and over fields of Laurent series**
   ([`motivic-fourier.tex`](paper/motivic-fourier.tex), [PDF](paper/motivic-fourier.pdf)):
   - the coefficient rings of the Fourier transform of
     [Fourier-ACVF](https://github.com/daviddhilbert/Fourier-ACVF) (release v1.1.1): their
     specialization to local fields with characters, together with functions, integrals, the
     Fourier transform, distributions and ultraproducts;
   - realization over a field of Laurent series k((t)): a ring homomorphism to the Grothendieck ring
     of varieties over k (localized), its description by jets, a version for families with a Fubini
     theorem, an exponential version on the complex coefficient ring, and ramified base change;
   - density of points of local fields of large residue characteristic.

Papers II and III cite statements of paper I as, for instance, Lemma I.4.4.

## Formalization

A Lean 4 formalization is in [`formalization/`](formalization/README.md), one folder per paper and one Lake
package per section: paper I (Sections 2–6), paper II (Sections 3–6) and paper III (Sections 3–6) are formalized.
Results quoted from the literature enter as explicit hypotheses, and the CI axiom audit allows only `propext`,
`Classical.choice` and `Quot.sound`; the formalizations of papers I, II and III are tagged `paper-I-v1`, `paper-II-v1` and `paper-III-v1`.
The [blueprint](blueprint/README.md) lists every numbered item of these sections with its Lean declaration,
the declarations of the formalized dependencies
([Fourier-ACVF](https://github.com/daviddhilbert/Fourier-ACVF) v1.1.1 and the projects it pins)
that supply the quoted results, and the dependencies between items; see the
[overview](blueprint/BLUEPRINT.md), the [blueprint site](https://daviddhilbert.github.io/specializing-HK/) and its
[dependency graph](https://daviddhilbert.github.io/specializing-HK/dependency-graph.svg).

## Building

```sh
cd paper
tectonic specializing-hk.tex
tectonic uniform-integration.tex
tectonic motivic-fourier.tex
```

or any LaTeX engine with the AMS classes.

## License

This repository, the papers included, is licensed under the [Apache License, Version 2.0](LICENSE).
