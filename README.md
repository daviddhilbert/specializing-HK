# specializing-HK

Specialization of the Hrushovski–Kazhdan integral to nonarchimedean local fields.

The paper is in [`paper/specializing-hk.tex`](paper/specializing-hk.tex), with a compiled copy
[`paper/specializing-hk.pdf`](paper/specializing-hk.pdf). It is a draft.

The subject is the general formalism of specialization, for volume forms that take values in the
value group, including integrals with an additive character. Two applications are included: a
uniform formula for integrals over local fields with the rationality of Igusa integrals, and the
analogue of Bernstein's theorem for local fields. The second is obtained by specialization from the
corresponding statement about the motivic Fourier transform of |G|, which is proved in the paper.

## Contents of the paper

1. The integral with Γ-volume forms over algebraically closed valued fields of equicharacteristic
   zero, special bijections, and the decompositions of definable sets in RV.
2. Rational points over henselian fields of residue characteristic zero.
3. Local fields: the specialization maps (weighted counts of rational points in RV, Haar integrals
   in VF), their compatibility with the motivic integral for large residue characteristic, and the
   change of variables formula.
4. Rings of bounded objects. The restriction to bounded objects is necessary for the passage from
   semirings to rings. The ring of the bounded integral of Forey and Yin is covered.
5. Sets and bijections definable, with quantifiers, in a henselian field.
6. An application: a uniform formula for integrals over local fields, which replaces the argument
   for Theorem 1.3 of *Integration in valued fields* (the tensor decomposition used there is
   replaced by a monomial decomposition), and the rationality of Igusa integrals, uniformly for
   large residue characteristic.
7. Integrals with an additive character: combinations of exponential data that vanish by the
   cancellation rule specialize to zero. As an illustration, the motivic Fourier transform of |G|
   is shown to be locally constant away from a hypersurface, and the analogue of Bernstein's
   theorem for local fields of large residue characteristic follows.
8. The coefficient rings of the Fourier transform of
   [Fourier-ACVF](https://github.com/daviddhilbert/Fourier-ACVF) (release v1.0.0): their
   specialization to local fields with characters, together with functions, integrals, the
   Fourier transform, distributions and ultraproducts; and density of points of local fields.
9. Realization over a field of Laurent series k((t)): a ring homomorphism to the Grothendieck
   ring of varieties over k (localized), its description by jets, a version for families with a
   Fubini theorem, and an exponential version on the complex coefficient ring.

## Formalization

A Lean 4 formalization is planned. The [blueprint](blueprint/README.md) for its first stage
(Sections 2–5 and 9) lists every numbered item of these sections with its planned Lean statement,
the declarations of the formalized dependencies
([Fourier-ACVF](https://github.com/daviddhilbert/Fourier-ACVF) v1.0.0 and the projects it pins)
that supply the quoted results, and the dependencies between items; see the
[overview](blueprint/BLUEPRINT.md).

## Building

```sh
tectonic paper/specializing-hk.tex
```

or any LaTeX engine with the AMS classes.

## License

This repository, the paper included, is licensed under the [Apache License, Version 2.0](LICENSE).
