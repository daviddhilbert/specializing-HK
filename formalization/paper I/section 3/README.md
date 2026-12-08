# Paper I, Section 3 · Henselian substructures and rational points

Lean 4 formalization of Section 3 of paper I, [`paper/specializing-hk.tex`](../../../paper/specializing-hk.tex):
Definition 3.1, Fact 3.2, Lemma 3.3, Definition 3.4 and Proposition 3.5.

**Status (2026-12-08).** `lake build` passes with no `sorry`; the axiom audit passes (78 declarations in 8 modules use only `propext`, `Classical.choice`, `Quot.sound`). Every numbered item 3.1–3.5 has a paper-facing declaration in `SpecializingHK.PaperI.Section3.Paper`, formalized in full. Lemma 3.3 (2), (3), Definition 3.4 and Proposition 3.5 are stated over a `PaperBase`, that is, over a henselian base `𝕄` with `|𝕄| < κ` in the saturated ambient, while Fact 3.2, Lemma 3.3 (1) and the polydisc product theorem `Section3.rvSharp_trace_eq_pi` hold for every henselian substructure; this and the other readings are listed under "Deviations and notes".

## Building

```
lake build
```

in this folder (Lean 4.35.0). The package requires [`../section 2`](<../section 2>) by path and inherits its pins
(those of Fourier-ACVF v1.1.1, commit `c3afe73`; see [`../README.md`](../README.md)). `lake-manifest.json` is
Section 2's manifest with every git package marked inherited and a path entry for Section 2. `.lake/packages` must
be an APFS clone of Section 2's (`cp -c -R "../section 2/.lake/packages" .lake/`): two builds of the same revisions
give different `.olean` files, and Lake rejects a mix. Do not run `lake update` or `lake exe cache get`. The axiom
audit is `python3 ci/axiom_audit.py "formalization/paper I/section 3"` from the repository root.

To compile a single file, use `lake lean <file>`, not `lake env lean <file>`. Sections 2 and 3 share the module root
`SpecializingHK`, and Lean looks a module up only in the first `LEAN_PATH` entry that contains its root folder, so
`lake env lean` sees only Section 2's modules. `lake build` and `lake lean` are unaffected, since Lake passes each
module's imports to Lean explicitly.

| Module (`SpecializingHK.PaperI.Section3.…`) | Content |
| --- | --- |
| `Basic` | traces `vfTrace`, `rvTrace` of sets of one sort; `SameMixed`, `SameRV` (the same tuple in ambients of possibly different arities) |
| `Henselian` | Definition 3.1, Fact 3.2, Lemma 3.3 (1) |
| `Polydiscs` | Lemma 3.3 (2), (3) |
| `Congruences` | Definition 3.4 |
| `EmptyTrace` | the key step of Proposition 3.5: an object without rational points lifts an RV object without rational points |
| `Integral` | Proposition 3.5 |
| `Paper` | the statements in the paper's numbering, `SpecializingHK.PaperI.<kind>_3_<n>` |

## Encodings

All encodings of Section 2 are used unchanged (its README, "Encodings"): the ambient `M ⊨ ACVF`, mixed sets
`Mixed M n m = VF^n × RV_∞^m`, traces `Section2.trace`, `Section2.rvSharp`, `Section2.projVF`, the base
`Section2.PaperBase`, and the measured categories of diamond-integral and Fubini-theorems over
`S.toGammaGroundContext.base`.

- **Henselian substructure** (`Section3.IsHenselian N`, for `N : LRV.Substructure M`): `N` is VF-generated
  (`Section2.IsVFGenerated`, `RV_∞(N) = rv(VF(N))`); `VF(N)` is a field (`IsVFField`: closed under inverses; it is
  then the subfield `vfSubfield N`); the valuation ring `𝒪(N)` of `VF(N)` (`valuationRing`, the valuation subring
  of the restriction of a Mathlib valuation compatible with the language) is a `HenselianLocalRing`; and some
  nonzero `x ∈ VF(N)` has `v x ≠ 1`. The definition uses special-transformations' canonical compatible valuation
  `Values.presentationValuation`; `isHenselian_iff` shows that every compatible valuation gives the same notion, and
  `mem_valuationRing_iff` that `𝒪(N) = {x | predV x 1}`.
- **Working over a henselian base `𝕄`**: a `S : Section2.PaperBase M` with `IsHenselian S.base`. Fact 3.2 gives such
  an `S` with base exactly `N` for every small henselian `N` (`Section3.PaperBase.ofHenselian`,
  `fact_3_2_paperBase`).
- **`𝕄`-definable** sets and maps are special-transformations' `DefSet`/`Map` over the parameter set `N` (Fact 3.2,
  Lemma 3.3 (1), (3)), or, in the measured categories over the base `𝕄`, diamond-integral's ground-definable sets and
  maps over `⟨𝕄, Γ(𝕄)⟩` (the same sets: `Section2.gammaGroundDefinable_iff_real`).
- **Sets `X ⊆ VF^k`** are encoded as in Lemma 2.3, as subsets of `VF^k × RV_∞^0`; `X` itself is `projVF X.carrier`.
- **`dim_VF`** is diamond-integral's `DiamondIntegral.Section2.vfDimension` (values in `WithBot ℕ`, `dim ∅ = ⊥`); it
  agrees with special-transformations' `vfDim` on nonempty sets (`vfDimension_eq_companion`).
- **Equality of traces in Definition 3.4.** Objects `A ⊆ VF^k × RV_∞^m` and `A' ⊆ VF^k × RV_∞^{m'}` may have different
  `m`, `m'`; "`A(𝕄) = A'(𝕄)`" is equality of sets of tuples: every tuple of one trace is a tuple of the other
  (`SameMixed`: same length and coordinates). For `m = m'` this is equality of the traces (`sameMixed_iff_eq`); for
  `m ≠ m'` it holds only when both traces are empty. The same for `U(𝕄) = U'(𝕄)` in `μRV[k]` (`SameRV`).
- **Congruences.** Semigroup congruences on the commutative monoids `K₊ μVF[k]`, `K₊ μRV[k]` are `AddCon`s;
  "generated by" is `addConGen`; `I^RV_𝕄 + μI_sp` is the supremum of `I^RV_𝕄` and the degree-`k` part of `μI_sp`
  (diamond-integral's `gammaGroundMeasuredRVFixedSpecialCongruence`, the kernel congruence of Theorem 2.6; Section 2,
  `notation_2_5_degree`).
- **"`∫₊^μ` induces `∫_𝕄`"** (Proposition 3.5): `∫_𝕄([𝐀]/I_𝕄) = [𝐔]/(I^RV_𝕄 + μI_sp)` whenever
  `∫₊^μ[𝐀] = [𝐔]/μI_sp`, that is (Theorem 2.6), whenever `[𝐀] = [𝕃𝐔]`; this determines `∫_𝕄`, since every class is
  of the form `[𝕃𝐔]`.

## Coverage

Scope is results only: claims made inside proofs do not receive separate paper-facing declarations; they are covered
by the Lean proofs of the results, which sometimes follow other routes.

Status: **provided** (a pinned package proves it, re-exported), **adapter** (proved here from pinned results),
**proved** (proved here).

| Item | Lean name (`SpecializingHK.PaperI.…`) | Status | Notes |
| --- | --- | --- | --- |
| Definition 3.1 | `definition_3_1` = `Section3.IsHenselian`; `Section3.isHenselian_iff`, `Section3.mem_valuationRing_iff` | definition | Independent of the compatible valuation used for `𝒪(𝕄)`. |
| Fact 3.2 | `fact_3_2`, `fact_3_2_paperBase`; `Section3.IsHenselian.definableClosure_subset`, `.isBase`, `.map_mem_trace`, `.rvMap_mem_rvTrace`, `Section3.groundMap_mem_trace`, `Section3.groundRVMap_mem_rvTrace`, `Section3.PaperBase.ofHenselian` | adapter | Yin, *Special transformations*, Lemma 6.2 (`SpecialTransformations.Section6.Paper.lemma_6_2`) with `functionallyClosed_iff_dclClosed`; functional closure for maps between definable sets of real sorts. |
| Lemma 3.3 | `lemma_3_3`, `lemma_3_3_1`, `lemma_3_3_2`, `lemma_3_3_3` | proved | (1) restriction to a bijection of traces (an `Equiv` extending `F`); (2) the trace of `𝕃𝐔` and the product of `k` infinite subsets (`Section3.rvSharp_trace_eq_pi` holds over every henselian substructure `N` without `hc`); (3) for `t ∈ RV(𝕄)^k` (in Lean: `Fin k → RVInfinity M` with coordinates in `𝕄` different from `∞`), with `dim_VF(∅) = −∞` (no `[CharZero (VF M)]`). |
| Definition 3.4 | `definition_3_4`; `Section3.vfTraceCongruence`, `Section3.rvTraceCongruence`, `Section3.rvTraceSpecialCongruence`, `Section3.VFTracePair`, `Section3.RVTracePair` | definition | `addConGen` of the generating pairs; the sum is `⊔` with the degree-`k` part of `μI_sp`. |
| Proposition 3.5 | `proposition_3_5` = `Section3.exists_traceIntegral`; key step `Section3.rvTrace_eq_empty_of_hom` | proved | Surjective `Φ : K₊μVF[k]/I_𝕄 →+ K₊μRV[k]/(I^RV_𝕄 + μI_sp)` with `Φ([𝐀]) = [𝐔]` whenever `[𝐀] = [𝕃𝐔]`; all `k`, including `k = 0`. |

## Cited hypotheses

No `axiom` is used, and this package adds no literature hypothesis. Fact 3.2 is Yin, *Special transformations*,
Lemma 6.2, formalized in special-transformations (`SpecialTransformations.Section6.Paper.lemma_6_2`, which carries
no hypothesis beyond the henselian data); it is used directly.

## Deviations and notes

- **Standing hypotheses**, as in Section 2: `hc : CanonicalStructure.IsCanonical` is a standing hypothesis of all of
  Fact 3.2–Proposition 3.5; `h00 : M ⊨ ACVF(0,0)` is taken explicitly in Fact 3.2 and Lemma 3.3 (1) and unpacked from
  the `PaperBase` in Lemma 3.3 (2)–Proposition 3.5; a `PaperBase` (saturation, `|𝕄| < κ`) is used to work over the base
  `𝕄` in Lemma 3.3 (2), (3), Definition 3.4, and Proposition 3.5; for `μVF[k]` (Definition 3.4 and Proposition 3.5),
  `[CharZero (VF M)]` and a compatible Mathlib valuation (`hv`) are inherited from diamond-integral (Lemma 3.3 (3) takes
  `hv` for `dim_VF`, without `[CharZero (VF M)]`). The paper's "base" is `Section2.IsBase` (no smallness), which
  Fact 3.2 gives for every henselian `𝕄`.
- **Fact 3.2, imaginary sorts.** Functional closure is stated for maps between definable subsets of `VF^n × RV_∞^m`
  (where traces are defined). A `Γ`-valued `𝕄`-definable function need not take values in `Γ(𝕄)` at rational points
  (`Γ(𝕄)` need not be divisible); its values are read with Lemma 2.2: `ω(X(𝕄)) ⊆ ℚ ⊗ Γ(𝕄)` (`lemma_2_2`).
- **Lemma 3.3 (3)** takes a compatible Mathlib valuation (`[Valued (VF M) G]`, `hv`) although `hv` is not the subject of the lemma: `dim_VF` (`vfDimension`) is defined through the topology of `VF`, which comes from that valuation, and `hv` ties it to the language (such a valuation exists in every model: `Values.presentationValuation`). It is stated over a `PaperBase` (saturation, `|𝕄| < κ`), as Lemma 2.3, which it uses, is; Lemma 3.3 (1) and Fact 3.2 need only the substructure.
- **Stronger forms**: the first assertion of Lemma 3.3 (2) holds over every base (`Section3.lift_trace`), and the
  polydisc-trace product decomposition (`Section3.rvSharp_trace_eq_pi`) holds for every henselian substructure `N`
  without `PaperBase` or `hc`; `isHenselian_iff` shows that Definition 3.1 does not depend on the valuation.
- **Definition 3.4** reads `A(𝕄) = A'(𝕄)` as equality of sets of tuples across different numbers of RV coordinates
  (see "Encodings"); for the same ambient it is plain equality of traces.
- **Proposition 3.5, proof.** The paper's argument, in a slightly different order: an object with empty trace is
  isomorphic to a lift `𝕃𝐖` (diamond-integral's `gammaMeasuredVFObject_arrow_preimage`) with `W(𝕄) = ∅`
  (`rvTrace_eq_empty_of_hom`: the paper's use of Lemma 3.3 and Fact 3.2 on the exceptional set of the essential
  bijection), so its class goes to `0` modulo `I^RV_𝕄`; for a generating pair `(𝐀, 𝐀')` the common locus
  `A₀ = {x ∈ A ∩ A' | ω(x) = ω'(x)}` gives the same object restricted from `A` and from `A'`, and both remainders have
  empty trace. The isomorphism `𝐀 ≅ 𝕃𝐖` is taken from the provider directly, instead of from `[𝐀] = [𝕃𝐖]`.
- **Not formalized**: nothing in §3. The closing paragraph of §3 (the comparison with local fields) is a forward
  reference to Theorem 4.13 and states nothing.
