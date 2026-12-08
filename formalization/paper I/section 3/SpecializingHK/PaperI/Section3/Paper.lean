import SpecializingHK.PaperI.Section3.Henselian
import SpecializingHK.PaperI.Section3.Polydiscs
import SpecializingHK.PaperI.Section3.Congruences
import SpecializingHK.PaperI.Section3.EmptyTrace
import SpecializingHK.PaperI.Section3.Integral

/-!
# Paper I, Section 3: the statements in the paper's numbering

Each declaration `SpecializingHK.PaperI.<kind>_3_<n>` states the item of the same number of
paper I, §3 ("Henselian substructures and rational points"), in the encodings of Section 2: the
ambient is a model `M ⊨ ACVF` (saturated where needed), a henselian substructure `𝕄` is an
`LRV.Substructure M`, and "work over the base `𝕄`" means a `Section2.PaperBase M` whose base is `𝕄`
(Fact 3.2 provides one for every small henselian `𝕄`: `Section3.PaperBase.ofHenselian`).

The common hypotheses are those of Section 2: `hc : CanonicalStructure.IsCanonical` (normalized
off-sort values), `h00 : M ⊨ ACVF(0,0)`, and, for the measured categories, `[CharZero (VF M)]` and a
Mathlib valuation on `VF M` compatible with the language (`hv`).
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section4 (rawMixedSpace rawRVSpace)
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI

open Section2 Section3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ## Definition 3.1 -/

/-- **Definition 3.1.** A substructure `𝕄` of `𝕌` is henselian if it is VF-generated, `VF(𝕄)` is a
field, and the valued field `(VF(𝕄), 𝒪(𝕄))` is henselian and nontrivially valued
(`Section3.IsHenselian`; the valuation ring does not depend on the compatible valuation used to
define it, `Section3.isHenselian_iff`). -/
abbrev definition_3_1 (N : LRV.Substructure M) : Prop :=
  Section3.IsHenselian N

/-! ## Fact 3.2 -/

variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)

include hc h00 in
/-- **Fact 3.2** (Yin, *Special transformations*, Lemma 6.2). Every henselian substructure `𝕄` is
definably closed. Hence `𝕄` is a base, and it is functionally closed: if `f : X → Y` is an
`𝕄`-definable function between `𝕄`-definable sets then `f(X(𝕄)) ⊆ Y(𝕄)`. (Values in the imaginary
sort `Γ` are read with Lemma 2.2: `ω(X(𝕄)) ⊆ ℚ ⊗ Γ(𝕄)`, `lemma_2_2`.) -/
theorem fact_3_2 {N : LRV.Substructure M} (hN : definition_3_1 N) :
    definableClosure (N : Set M) ⊆ N ∧ IsBase N ∧
      ∀ {n r n' r' : ℕ} {X : DefSet (rawMixedSpace (M := M) n r) (N : Set M)}
        {Y : DefSet (rawMixedSpace (M := M) n' r') (N : Set M)} (f : Map X Y) (x : X),
        x.val ∈ trace X.carrier (N : Set M) → (f x).val ∈ trace Y.carrier (N : Set M) :=
  ⟨hN.definableClosure_subset hc h00, hN.isBase hc h00,
    fun f x hx => hN.map_mem_trace hc h00 f x hx⟩

include hc h00 in
/-- **Fact 3.2**: a small henselian substructure `𝕄` of the ambient model is a base, so one can
work over the base `𝕄`: it is the base of a `PaperBase`. -/
theorem fact_3_2_paperBase (κ : Cardinal) (uncountable : Cardinal.aleph0 < κ)
    (saturated : Saturated M κ) (homogeneous : StronglyHomogeneous M κ)
    (N : LRV.Substructure M) (small : Cardinal.mk N < κ) (hN : definition_3_1 N) :
    ∃ S : PaperBase M, S.base = N :=
  ⟨PaperBase.ofHenselian hc h00 κ uncountable saturated homogeneous N small hN, rfl⟩

/-! ## Lemma 3.3 -/

include hc h00 in
/-- **Lemma 3.3 (1).** If `F : X → Y` is an `𝕄`-definable bijection then `F` restricts to a
bijection `X(𝕄) → Y(𝕄)`. -/
theorem lemma_3_3_1 {N : LRV.Substructure M} (hN : definition_3_1 N) {n r n' r' : ℕ}
    {X : DefSet (rawMixedSpace (M := M) n r) (N : Set M)}
    {Y : DefSet (rawMixedSpace (M := M) n' r') (N : Set M)}
    (F : Map X Y) (hF : Function.Bijective F) :
    ∃ e : {x : X // x.val ∈ trace X.carrier (N : Set M)} ≃
        {y : Y // y.val ∈ trace Y.carrier (N : Set M)},
      ∀ x, (e x).val = F x.val :=
  hN.bijection_trace hc h00 F hF

/-- **Lemma 3.3 (2).** If `𝐔 = (U, f, ω)` is an object of `μRV[k]_𝕄` then
`(𝕃𝐔)(𝕄) = ⋃_{u ∈ U(𝕄)} f(u)^♯(𝕄) × {u}`, and for each `u ∈ U(𝕄)` the set `f(u)^♯(𝕄)` is a product
of `k` infinite subsets of `VF(𝕄)`. (The first equality holds over every base.) -/
theorem lemma_3_3_2 (S : PaperBase M) (hS : definition_3_1 S.base) {k : ℕ}
    (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k) :
    trace (gammaGroundMeasuredObjectLift U).domain.carrier (S.base : Set M) =
        ⋃ (u : U.underlying.domain)
          (_ : u.val ∈ rvTrace U.underlying.domain.carrier (S.base : Set M)),
          vfTrace (rvSharp {(U.underlying.volume u).val}) (S.base : Set M) ×ˢ {u.val} ∧
      ∀ u : U.underlying.domain, u.val ∈ rvTrace U.underlying.domain.carrier (S.base : Set M) →
        ∃ D : Fin k → Set (DiamondIntegral.Section2.VF M),
          (∀ i, (D i).Infinite ∧ ∀ x ∈ D i, x.val ∈ S.base) ∧
          vfTrace (rvSharp {(U.underlying.volume u).val}) (S.base : Set M) = Set.univ.pi D :=
  ⟨lift_trace hc S U, fun u hu => lift_fibre_trace_eq_pi hc S hS U u hu⟩

section Dimension

variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
variable (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include hc hv in
/-- **Lemma 3.3 (3).** If `X ⊆ VF^k` is an `𝕄`-definable set with `dim_VF(X) < k` and
`t ∈ RV(𝕄)^k` (in Lean: `Fin k → RVInfinity M` with coordinates in `𝕄` different from `∞`), then
`t^♯(𝕄) ⊄ X`. (`X ⊆ VF^k` is encoded as a definable subset of `VF^k × RV_∞^0`, as in Lemma 2.3;
`dim_VF(∅) = −∞`.) -/
theorem lemma_3_3_3 (S : PaperBase M) (hS : definition_3_1 S.base) {k : ℕ}
    (X : DefSet (rawMixedSpace (M := M) k 0) (S.base : Set M))
    (hX : DiamondIntegral.Section2.vfDimension X.carrier < (k : WithBot ℕ))
    (t : Fin k → DiamondIntegral.Section2.RVInfinity M) (ht : ∀ i, (t i).val ∈ S.base)
    (hne : ∀ i, t i ≠ DiamondIntegral.Section2.rvZero M) :
    ¬ vfTrace (rvSharp {t}) (S.base : Set M) ⊆ projVF X.carrier :=
  rvSharp_trace_not_subset hc hv S hS X hX t ht hne

/-- **Lemma 3.3**: the conjunction of its three parts. -/
theorem lemma_3_3 :
    (type_of% @lemma_3_3_1) ∧ (type_of% @lemma_3_3_2) ∧ (type_of% @lemma_3_3_3) :=
  ⟨@lemma_3_3_1, @lemma_3_3_2, @lemma_3_3_3⟩

/-! ## Definition 3.4 -/

variable [CharZero (DiamondIntegral.Section2.VF M)]

/-- **Definition 3.4.** Over the base `𝕄`: `I_𝕄` is the semigroup congruence on `K₊ μVF[k]`
generated by the pairs `([(A, ω)], [(A', ω')])` such that `A(𝕄) = A'(𝕄)` and `ω`, `ω'` agree on this
set (`Section3.VFTracePair`); `I^RV_𝕄` is the semigroup congruence on `K₊ μRV[k]` generated by the pairs
`([(U, f, ω)], [(U', f', ω')])` such that `U(𝕄) = U'(𝕄)` and `ω_f`, `ω'_{f'}` agree on this set
(`Section3.RVTracePair`); `I^RV_𝕄 + μI_sp` is the congruence generated by the two. -/
theorem definition_3_4 (S : PaperBase M) (k : ℕ) :
    vfTraceCongruence hc hv S k =
        addConGen (fun x y => ∃ A A' : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k,
          VFTracePair hc S A A' ∧
            x = gammaGroundMeasuredVFClass S.toGammaGroundContext.uncountable.le
              S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv A ∧
            y = gammaGroundMeasuredVFClass S.toGammaGroundContext.uncountable.le
              S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv A') ∧
      rvTraceCongruence hc S k =
        addConGen (fun x y => ∃ U U' : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k,
          RVTracePair hc S U U' ∧ x = gammaGroundMeasuredRVClass U ∧
            y = gammaGroundMeasuredRVClass U') ∧
      rvTraceSpecialCongruence hc S k =
        rvTraceCongruence hc S k ⊔
          gammaGroundMeasuredRVFixedSpecialCongruence S.toGammaGroundContext hc k :=
  ⟨rfl, rfl, rfl⟩

/-! ## Proposition 3.5 -/

/-- **Proposition 3.5** (cf. Hrushovski–Kazhdan, Proposition 12.6). Let `𝕄` be a henselian
substructure. The isomorphism `∫₊^μ` over the base `𝕄` induces a surjective homomorphism
`∫_𝕄 : K₊ μVF[k] / I_𝕄 → K₊ μRV[k] / (I^RV_𝕄 + μI_sp)`: `∫_𝕄([𝐀]/I_𝕄) = [𝐔]/(I^RV_𝕄 + μI_sp)`
whenever `∫₊^μ [𝐀] = [𝐔]/μI_sp`, that is (Theorem 2.6), whenever `[𝐀] = [𝕃𝐔]`. -/
theorem proposition_3_5 (S : PaperBase M) (hS : definition_3_1 S.base) (k : ℕ) :
    ∃ Φ : (vfTraceCongruence hc hv S k).Quotient →+ (rvTraceSpecialCongruence hc S k).Quotient,
      Function.Surjective Φ ∧
      ∀ (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k)
        (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k),
        gammaGroundMeasuredVFClass S.toGammaGroundContext.uncountable.le
            S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv A =
          gammaGroundMeasuredVFClass S.toGammaGroundContext.uncountable.le
            S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv
            (gammaGroundMeasuredObjectLift U) →
        Φ ((vfTraceCongruence hc hv S k).mk' (gammaGroundMeasuredVFClass
            S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
            S.toGammaGroundContext.small_real hv A)) =
          (rvTraceSpecialCongruence hc S k).mk' (gammaGroundMeasuredRVClass U) :=
  exists_traceIntegral hc hv S hS k

end Dimension

end SpecializingHK.PaperI
