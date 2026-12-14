import SpecializingHK.PaperII.Section5.Analysis
import SpecializingHK.PaperII.Section4.Paper
import SpecializingHK.PaperI.Section5.BaseChange
import SpecializingHK.PaperI.Section5.Objects
import «section 3».GammaGroundEssentialVFMap
import «section 3».GammaGroundPointwiseVFMeasure
import «section 3».GammaGroundGenericMeasuredVF

/-!
# Paper II, Section 5: the motivic encodings and the statements

This module fixes the vocabulary of the motivic part of Section 5 of paper II
(`paper/uniform-integration.tex`, "Integration with an additive character") and states its results
as propositions; the local-field part is in `Analysis`. The paper-facing theorems are in
`SpecializingHK.PaperII.Section5.Paper`.

Encodings (on top of those of paper I and of Sections 3 and 4):

* **Bases and objects.** A base `𝕊` is a `PaperBase M` in a saturated canonical model `M` of
  `ACVF(0,0)` (paper I); objects of `μVF[k]_𝕊` are `Obj hc S k` (diamond-integral's measured VF data
  over the ground of `S`), bounded objects `BddObj hc S k`, and `K^b μVF[k]_𝕊` is `BddK hc hv S k`
  (paper I, Definition 5.1). `𝕊⟨a⟩` for a tuple `a` of `VF` is `S.extend hc a _`. Isomorphisms and
  classes pass to larger bases by `objBaseChange` (paper I, `Section5.BaseChange`).
* **Valuations.** `vfValue : VF → Γ ∪ {∞}` with the paper's order (`vfValue 0 = ∞`): `x ∈ 𝔪` is
  `1 < vfValue x`, `x ∈ 𝒪` is `1 ≤ vfValue x`, as for paper I's objects `𝐌` and `𝐎`.
* **Exponential data** (Definition 5.1). An `ExpDatum hc S k` is a bounded object `(A, ω)` with a
  definable function `ξ : A → VF` (a `GammaGroundMap` into `VF^1`, definable over `𝕊`).
  The object `𝐄[c]` over a base `𝕋 ⊇ 𝕊` containing `c` is described by the relation `IsShift`:
  it is the restriction of the base change of `(A, ω)` to `𝕋` to the set
  `{x ∈ A | ξ(x) - c ∈ 𝔪}`, which must be definable over `𝕋` (so that `𝐄[c]` is an object over
  `𝕋`). `𝔪^j` is the bounded object `(𝔪^j, 0)` (`mPow`, an iterated product of paper I's `𝐌`).
* **Condition (5.1)** (`Cond51Over`): for all objects `𝐄_i[c]`, `𝐄_i[c + t]` over `𝕋 = 𝕊⟨c, t⟩`,
  `∑_i n_i [𝔪^j × 𝐄_i[c]] = ∑_i n_i [𝔪^j × 𝐄_i[c + t]]` in `K^b μVF[j + k]_𝕋`.
* **Codes** (Theorem 5.4). Over `𝕊_ϖ` an exponential datum given by formulas is an `ExpCode`: a code
  `A` of an object (paper I's `VFCode`, Convention I.4.2) and a quantifier-free graph `ξ` of a
  function `A → VF`. A definable family over `B` (`ExpCode.IsFamily`) and its realizations over a
  base (`ExpCode.RealizesIn`) are as in Definition I.4.3. The integral `𝐄_L(ψ)` is `expIntL`.
* **Polynomials over a base.** `MvPolynomial (Fin n) (VF M)` with all coefficients in `VF(𝕊)`
  (`CoeffsIn`). A definable function `e : V → VF` over `𝕊` is a function whose graph over `V` is
  definable over `𝕊` (`DefinableFunOn`), as in Fourier-ACVF's statement of Lemma 5.10.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue)

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section4 (vfTupleL)

/-! ## Valued-field vocabulary -/

section Valued

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- `x ∈ 𝔪`: `vv(x) > 0` (paper's order; `vv(0) = ∞`). -/
def InMax (x : VF M) : Prop :=
  (1 : Section2.Γ M).val < vfValue x

/-- `x ∈ 𝒪`: `vv(x) ≥ 0`. -/
def InO (x : VF M) : Prop :=
  (1 : Section2.Γ M).val ≤ vfValue x

/-- The underlying tuple of `M` of a tuple of `VF`. -/
def vfTup {n : ℕ} (x : Fin n → VF M) : Fin n → M :=
  fun i => (x i).val

theorem vfTup_iVF {n : ℕ} (x : Fin n → VF M) : ∀ i, iVF (vfTup x i) :=
  fun i => (x i).property

/-- The open polydisc `𝔬(a, vv(r)) = {u | vv(u_i - a_i) > vv(r) for all i}` of radius `vv(r)`. -/
def ball {n : ℕ} (a : Fin n → VF M) (r : VF M) : Set (Fin n → VF M) :=
  {u | ∀ i, vfValue r < vfValue (u i - a i)}

end Valued

section Base

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))

/-- All coefficients of a polynomial over `VF` lie in `VF(𝕊)`. -/
def CoeffsIn (S : PaperBase M) {σ : Type} (P : MvPolynomial σ (VF M)) : Prop :=
  ∀ d, (P.coeff d).val ∈ (S.base : Set M)

/-- `e : V → VF` is a definable function over `𝕊`: its graph `{(a, e(a)) | a ∈ V}` is definable
over `𝕊` (Mathlib's `Set.Definable` with parameters in `𝕊`). -/
def DefinableFunOn (S : PaperBase M) {n : ℕ} (V : Set (Fin n → VF M))
    (e : (Fin n → VF M) → VF M) : Prop :=
  (S.base : Set M).Definable LRV (Set.range fun a : V => Fin.snoc (vfTup a.1) (e a.1).val)

/-- The dot product `a · y = ∑_i a_i y_i` in `VF`. -/
def dotVF {n : ℕ} (a y : Fin n → VF M) : VF M :=
  ∑ i, a i * y i

/-- `𝕊⟨a⟩` for a tuple `a` of `VF`. -/
abbrev ext (S : PaperBase M) {n : ℕ} (a : Fin n → VF M) : PaperBase M :=
  S.extend hc (vfTup a) (vfTup_iVF a)

theorem le_ext (S : PaperBase M) {n : ℕ} (a : Fin n → VF M) : S.base ≤ (ext hc S a).base :=
  S.le_extend hc (vfTup a) (vfTup_iVF a)

/-! ## Exponential data (Definition 5.1) -/

/-- An exponential datum `𝐄 = (A, ω, ξ)` of dimension `k` over `𝕊`: a bounded object `(A, ω)` of
`μVF[k]_𝕊` and a definable function `ξ : A → VF` (definable over `𝕊`). -/
structure ExpDatum (S : PaperBase M) (k : ℕ) where
  /-- the bounded object `(A, ω)` -/
  obj : BddObj hc S k
  /-- the phase `ξ`, as a definable map into `VF^1` -/
  phase : GammaGroundMap obj.1.domain
    (GammaGroundDefSet.univ hc S.toGammaGroundContext.base (rawVFSpace (M := M) 1))

variable {hc}

/-- The value `ξ(x)` of the phase. -/
def ExpDatum.ξ {S : PaperBase M} {k : ℕ} (E : ExpDatum hc S k) (x : E.obj.1.domain) : VF M :=
  (E.phase x).val 0

/-- The set `{x ∈ A | ξ(x) - c ∈ 𝔪}` (the points of `𝐄[c]`). -/
def ExpDatum.shiftSet {S : PaperBase M} {k : ℕ} (E : ExpDatum hc S k) (c : VF M) :
    Set (rawMixedSpace (M := M) k E.obj.1.arity).Carrier :=
  {x | ∃ h : x ∈ E.obj.1.domain.carrier, InMax (E.ξ ⟨x, h⟩ - c)}

/-- `W` is the object `𝐄[c]` over the base `𝕋 ⊇ 𝕊`: the restriction of the base change of `(A, ω)`
to `𝕋` to a set `X`, definable over `𝕋`, whose points are those of `{x ∈ A | ξ(x) - c ∈ 𝔪}`. -/
def IsShift {S T : PaperBase M} (hST : S.base ≤ T.base) {k : ℕ}
    (E : ExpDatum hc S k) (c : VF M) (W : Obj hc T k) : Prop :=
  ∃ (X : GammaGroundDefSet hc T.toGammaGroundContext.base
      (rawMixedSpace (M := M) k (objBaseChange hc hST E.obj.1).arity))
    (hX : X.carrier ⊆ (objBaseChange hc hST E.obj.1).domain.carrier),
    X.carrier = E.shiftSet c ∧ W = (objBaseChange hc hST E.obj.1).restrict X hX

variable (hc)

/-- The bounded object `𝔪^j = (𝔪^j, 0)` of `μVF[j]_𝕋` (the `j`-fold product of paper I's `𝐌`, with
the unit object for `j = 0`). -/
def mPow (T : PaperBase M) : (j : ℕ) → BddObj hc T j
  | 0 => bddUnit hc T
  | j + 1 => bddProduct hc T (mPow T j) (bddM hc T)

section Classes

variable [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- **Condition (5.1)** over a base `𝕋` that contains `𝕊` (it is used, in `Cond51`, for the base
`𝕊⟨c, t⟩`, which contains `c` and `t`, so that the objects below exist): for all objects `𝐄_i[c]`
and `𝐄_i[c + t]` over `𝕋`,
`∑_i n_i [𝔪^j × 𝐄_i[c]] = ∑_i n_i [𝔪^j × 𝐄_i[c + t]]` in `K^b μVF[j + k]_𝕋`. -/
def Cond51Over (T : PaperBase M) {S : PaperBase M} (hST : S.base ≤ T.base) {r k : ℕ}
    (E : Fin r → ExpDatum hc S k) (n : Fin r → ℤ) (c t : VF M) (j : ℕ) : Prop :=
  ∀ Wc Wct : Fin r → BddObj hc T k,
    (∀ i, IsShift hST (E i) c (Wc i).1) → (∀ i, IsShift hST (E i) (c + t) (Wct i).1) →
      ∑ i, n i • bddKClass hc hv T (bddProduct hc T (mPow hc T j) (Wc i)) =
        ∑ i, n i • bddKClass hc hv T (bddProduct hc T (mPow hc T j) (Wct i))

/-- **Condition (5.1)** for `c, t` over a base `𝕋 ⊇ 𝕊`, in `K^b μVF[j + k]_{𝕋⟨c, t⟩}`. -/
def Cond51 {S T : PaperBase M} (hST : S.base ≤ T.base) {r k : ℕ} (E : Fin r → ExpDatum hc S k)
    (n : Fin r → ℤ) (c t : VF M) (j : ℕ) : Prop :=
  Cond51Over hc hv (ext hc T ![c, t]) (hST.trans (le_ext hc T ![c, t])) E n c t j

/-- `∑_i n_i 𝐄_i` is **negligible** over `𝕋 ⊇ 𝕊`: (5.1) holds with `j = 0` for all `c ∈ VF` and
`t ∈ 𝒪`. -/
def NegligibleOver {S T : PaperBase M} (hST : S.base ≤ T.base) {r k : ℕ}
    (E : Fin r → ExpDatum hc S k) (n : Fin r → ℤ) : Prop :=
  ∀ c t : VF M, InO t → Cond51 hc hv hST E n c t 0

/-- `∑_i n_i 𝐄_i` is **stably negligible** over `𝕋 ⊇ 𝕊`: for all `c ∈ VF` and `t ∈ 𝒪` there is
`j ≥ 0` (depending on `c` and `t`) such that (5.1) holds. -/
def StablyNegligibleOver {S T : PaperBase M} (hST : S.base ≤ T.base) {r k : ℕ}
    (E : Fin r → ExpDatum hc S k) (n : Fin r → ℤ) : Prop :=
  ∀ c t : VF M, InO t → ∃ j : ℕ, Cond51 hc hv hST E n c t j

/-- Negligible over the base `𝕊` of the data (Definition 5.1). -/
def Negligible (S : PaperBase M) {r k : ℕ} (E : Fin r → ExpDatum hc S k) (n : Fin r → ℤ) : Prop :=
  NegligibleOver hc hv (le_refl S.base) E n

/-- Stably negligible over the base `𝕊` of the data (Definition 5.1). -/
def StablyNegligible (S : PaperBase M) {r k : ℕ} (E : Fin r → ExpDatum hc S k)
    (n : Fin r → ℤ) : Prop :=
  StablyNegligibleOver hc hv (le_refl S.base) E n

/-- **Definition 5.1, the object `𝐄[c]`**: for every base `𝕋 ⊇ 𝕊` and every `c ∈ VF(𝕋)`, the
object `𝐄[c]` exists over `𝕋` and is bounded (so `[𝐄[c]] ∈ K^b μVF[k]_𝕋`); in particular over
`𝕊⟨c⟩`. -/
def Def51Shift : Prop :=
  ∀ (S T : PaperBase M) (hST : S.base ≤ T.base) {k : ℕ} (E : ExpDatum hc S k) (c : VF M),
    c.val ∈ (T.base : Set M) → ∃ W : BddObj hc T k, IsShift hST E c W.1

/-- **The text after Definition 5.1**: a combination that is stably negligible over `𝕊` is stably
negligible over every base `𝕋` that contains `𝕊`. -/
def StableBaseChange : Prop :=
  ∀ (S : PaperBase M) {r k : ℕ} (E : Fin r → ExpDatum hc S k) (n : Fin r → ℤ),
    StablyNegligible hc hv S E n →
      ∀ (T : PaperBase M) (hST : S.base ≤ T.base), StablyNegligibleOver hc hv hST E n

/-! ## Example 5.3 -/

/-- **Example 5.3 (1).** Let `𝐄 = (A, ω, ξ)`, `𝐄' = (A', ω', ξ')` be exponential data over `𝕊` and
`F : (A, ω) → (A', ω')` a morphism of `μVF[k]` (an essential bijection satisfying (I.2.1), a
representative of the germ) such that `ξ'(F(x)) - ξ(x) ∈ 𝔪` for all `x` outside a definable set of
`VF`-dimension less than `k`. Then `𝐄[c]` and `𝐄'[c]` are isomorphic over `𝕊⟨c⟩` for every `c` (the
paper: "`F` restricts to an isomorphism"; the proof restricts `F`), so `𝐄 - 𝐄'` is negligible. -/
def Exam53_1 : Prop :=
  ∀ (S : PaperBase M) {k : ℕ} (E E' : ExpDatum hc S k)
    (F : GammaGroundEssentialVFMap E.obj.1.domain E'.obj.1.domain),
    F.Preserves Values.vfValueHom (gammaGroundMeasuredVFWeight E.obj.1)
      (gammaGroundMeasuredVFWeight E'.obj.1) →
    (∃ Z : GammaGroundDefSet hc S.toGammaGroundContext.base
        (rawMixedSpace (M := M) k E.obj.1.arity),
      DiamondIntegral.Section2.vfDimension Z.carrier < (k : WithBot ℕ) ∧
      ∀ x : F.source, x.val ∉ Z.carrier →
        InMax (E'.ξ ⟨(F.map x).val, F.target_subset (F.map x).property⟩ -
          E.ξ ⟨x.val, F.source_subset x.property⟩)) →
    (∀ (c : VF M) (W W' : BddObj hc (ext hc S ![c]) k), IsShift (le_ext hc S ![c]) E c W.1 →
      IsShift (le_ext hc S ![c]) E' c W'.1 → BddIso hc hv (ext hc S ![c]) W W') ∧
    Negligible hc hv S ![E, E'] ![1, -1]

/-- `𝐄⁺ = (A × 𝒪, ω, ξ + z)` (Example 5.3 (2)): the object is the product of `(A, ω)` with paper I's
`𝐎 = (𝒪, 0)`, and the phase at `(x, z)` is `ξ(x) + z`, `z` the last `VF` coordinate. -/
def IsPlus (S : PaperBase M) {k : ℕ} (E : ExpDatum hc S k) (E' : ExpDatum hc S (k + 1)) : Prop :=
  E'.obj = bddProduct hc S E.obj ⟨objO hc S, objO_bounded hc S⟩ ∧
  ∃ h : E'.obj.1.arity = E.obj.1.arity,
    ∀ (p : E'.obj.1.domain) (q : E.obj.1.domain),
      (∀ i, q.val.1 i = p.val.1 (Fin.castAdd 1 i)) →
      (∀ i, q.val.2 i = p.val.2 (Fin.cast h.symm i)) →
      E'.ξ p = E.ξ q + p.val.1 (Fin.last k)

/-- **Example 5.3 (2)** (the cancellation rule). For every exponential datum `𝐄` over `𝕊`, the datum
`𝐄⁺ = (A × 𝒪, ω, ξ + z)` exists, and it is negligible. -/
def Exam53_2 : Prop :=
  ∀ (S : PaperBase M) {k : ℕ} (E : ExpDatum hc S k),
    (∃ E' : ExpDatum hc S (k + 1), IsPlus hc S E E') ∧
    ∀ E' : ExpDatum hc S (k + 1), IsPlus hc S E E' → Negligible hc hv S ![E'] ![1]

/-! ## The exponential data `𝐃_{a,γ}` -/

/-- `𝐄` is `𝐃_{a,γ} = (Y_γ, vv ∘ G, ξ_a)` for `γ ∈ Γ`: no `RV` coordinates,
`Y_γ = {y ∈ VF^n | G(y) ≠ 0 and vv(y_i) ≥ -γ for all i}` (`Γ` is multiplicative: `-γ` is `γ⁻¹`),
form `vv(G(y))`, phase `a · y`. -/
def IsBernD {T : PaperBase M} {n : ℕ} (G : MvPolynomial (Fin n) (VF M))
    (a : Fin n → VF M) (γ : Section2.Γ M) (E : ExpDatum hc T n) : Prop :=
  E.obj.1.arity = 0 ∧
  (∀ p : (rawMixedSpace (M := M) n E.obj.1.arity).Carrier, p ∈ E.obj.1.domain.carrier ↔
    (MvPolynomial.eval p.1 G ≠ 0 ∧ ∀ i, (γ⁻¹).val ≤ vfValue (p.1 i))) ∧
  (∀ p : E.obj.1.domain,
    (gammaGroundFormValue E.obj.1.form p).val = vfValue (MvPolynomial.eval p.val.1 G)) ∧
  ∀ p : E.obj.1.domain, E.ξ p = dotVF a p.val.1

/-- **The text before (5.2)**: for a nonzero `G ∈ VF(𝕊)[y]`, `𝐃_{a,γ}` is a (bounded) exponential
datum of dimension `n`
* (i) over every base `𝕋 ⊇ 𝕊` that contains `a` and an element `r` of valuation `γ`;
* (ii) over `𝕊⟨a⟩` if `γ = ρ(a)` for a function `ρ : V → Γ` definable over `𝕊` on a set
  `V ⊆ VF^n` definable over `𝕊` and `a ∈ V`. -/
def BernDatum : Prop :=
  ∀ (S : PaperBase M) {n : ℕ} (G : MvPolynomial (Fin n) (VF M)), G ≠ 0 → CoeffsIn S G →
    (∀ (T : PaperBase M), S.base ≤ T.base → ∀ (a : Fin n → VF M) (r : VF M) (hr : r ≠ 0),
      (∀ i, (a i).val ∈ (T.base : Set M)) → r.val ∈ (T.base : Set M) →
      ∃ E : ExpDatum hc T n, IsBernD hc G a (DiamondIntegral.Section2.finiteValue r hr) E) ∧
    ∀ (V : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) n 0))
      (ρ : GammaGroundVolumeForm hc S.toGammaGroundContext.base V) (a : V),
      ∃ E : ExpDatum hc (ext hc S a.val.1) n, IsBernD hc G a.val.1 (gammaGroundFormValue ρ a) E

/-! ## Theorem 5.6 -/

/-- **Theorem 5.6** (motivic Bernstein). Let `G ∈ VF(𝕊)[y_1, …, y_n]` be nonzero. There are a nonzero
`P_G ∈ VF(𝕊)[x_1, …, x_n]` and a definable function `e : V → VF^×` on
`V = {a | P_G(a) ≠ 0}` such that, with `ρ(a) = vv(e(a))`, for all `a ∈ V`:
1. `𝔬(a, ρ(a)) ⊆ V`;
2. for all `a' ∈ 𝔬(a, ρ(a))`, `r' ∈ VF^×` with `vv(r') ≥ ρ(a)`, `c ∈ VF` and `t ∈ 𝒪`, condition
   (5.1) holds with `j = n` for `𝐃_{a', vv(r')} - 𝐃_{a, ρ(a)}` over `𝕋 = 𝕊⟨a, a', r'⟩` (that is,
   in `K^b μVF[2n]_{𝕋⟨c, t⟩}`); in particular this combination is stably negligible over `𝕋`. -/
def Thm56 : Prop :=
  ∀ (S : PaperBase M) {n : ℕ} (G : MvPolynomial (Fin n) (VF M)), G ≠ 0 → CoeffsIn S G →
    ∃ (P : MvPolynomial (Fin n) (VF M)) (e : (Fin n → VF M) → VF M),
      P ≠ 0 ∧ CoeffsIn S P ∧ DefinableFunOn S {a | MvPolynomial.eval a P ≠ 0} e ∧
      ∃ he : ∀ a, MvPolynomial.eval a P ≠ 0 → e a ≠ 0,
      ∀ a (ha : MvPolynomial.eval a P ≠ 0),
        (∀ u ∈ ball a (e a), MvPolynomial.eval u P ≠ 0) ∧
        ∀ a' ∈ ball a (e a), ∀ (r' : VF M) (hr' : r' ≠ 0), vfValue (e a) ≤ vfValue r' →
          ∀ D₁ D₂ : ExpDatum hc (ext hc S (Fin.append (Fin.append a a') ![r'])) n,
            IsBernD hc G a' (DiamondIntegral.Section2.finiteValue r' hr') D₁ →
            IsBernD hc G a (DiamondIntegral.Section2.finiteValue (e a) (he a ha)) D₂ →
              (∀ c t : VF M, InO t → Cond51 hc hv (le_refl _) ![D₁, D₂] ![1, -1] c t n) ∧
              StablyNegligible hc hv _ ![D₁, D₂] ![1, -1]

/-! ## Lemma 5.9 -/

/-- `U` is the object `𝐗(p) = (X_p, ω(p, ·))` over a base `𝕋 ⊇ 𝕊` containing `p`: it has `m` `RV`
coordinates, its points are the `(y, t)` with `(p, y, t) ∈ X`, and its form at `(y, t)` is
`ω(p, y, t)`. -/
def IsFibreObj {S T : PaperBase M} {l k m : ℕ}
    (X : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) (l + k) m))
    (ω : GammaGroundVolumeForm hc S.toGammaGroundContext.base X) (p : Fin l → VF M)
    (U : Obj hc T k) : Prop :=
  ∃ h : U.arity = m,
    (∀ (y : Fin k → VF M) (t : Fin m → CanonicalRV.RVSort M),
      (y, fun j => t (Fin.cast h j)) ∈ U.domain.carrier ↔ (Fin.append p y, t) ∈ X.carrier) ∧
    ∀ (y : Fin k → VF M) (t : Fin m → CanonicalRV.RVSort M)
      (hy : (y, fun j => t (Fin.cast h j)) ∈ U.domain.carrier)
      (hx : (Fin.append p y, t) ∈ X.carrier),
      gammaGroundFormValue U.form ⟨_, hy⟩ = gammaGroundFormValue ω ⟨_, hx⟩

/-- **Lemma 5.9.** Let `W ⊆ VF^l` be definable over `𝕊`, `X ⊆ W × VF^k × RV^m` and `ω : X → Γ`
definable, such that every `𝐗(p) = (X_p, ω(p, ·))`, `p ∈ W`, is an object of `μVF[k]` (finite `RV`
fibres). Then there are polynomials `R_1, …, R_N ∈ VF(𝕊)[z_1, …, z_l]` and a definable family of
isomorphisms `F_{p,p'} : 𝐗(p) → 𝐗(p')` in `μVF[k]`, indexed by the pairs `(p, p') ∈ W²` with
`rv(R_i(p)) = rv(R_i(p'))` for all `i`: one set `Φ ⊆ VF^{2l} × (VF^k × RV^m)²`, definable over
`𝕊`, such that for each such pair there is an isomorphism (an essential bijection satisfying
(I.2.1), over `𝕊⟨p, p'⟩`) whose graph on its source is the fibre of `Φ` over `(p, p')`. In
particular `F_{p,p'}` is defined over `𝕊⟨p, p'⟩`. -/
def Lemma59 : Prop :=
  ∀ (S : PaperBase M) {l k m : ℕ} (W : Set (Fin l → VF M)),
    (S.base : Set M).Definable LRV (vfTup '' W) →
    ∀ (X : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) (l + k) m))
      (ω : GammaGroundVolumeForm hc S.toGammaGroundContext.base X),
      (∀ x ∈ X.carrier, (fun i => x.1 (Fin.castAdd k i)) ∈ W) →
      (∀ p ∈ W, ∀ y : Fin k → VF M, {t | (Fin.append p y, t) ∈ X.carrier}.Finite) →
      ∃ (N : ℕ) (R : Fin N → MvPolynomial (Fin l) (VF M))
        (Φ : GammaGroundDefSet hc S.toGammaGroundContext.base
          (rawMixedSpace (M := M) (l + l + (k + k)) (m + m))),
        (∀ i, CoeffsIn S (R i)) ∧
        ∀ p ∈ W, ∀ p' ∈ W,
          (∀ i, SpecialTransformations.Section5.rv (MvPolynomial.eval p (R i)) =
            SpecialTransformations.Section5.rv (MvPolynomial.eval p' (R i))) →
          ∀ U U' : Obj hc (ext hc S (Fin.append p p')) k,
            IsFibreObj hc X ω p U → IsFibreObj hc X ω p' U' →
            ∃ F : GammaGroundEssentialVFMap U.domain U'.domain,
              F.Preserves Values.vfValueHom (gammaGroundMeasuredVFWeight U)
                (gammaGroundMeasuredVFWeight U') ∧
              ∀ (x : F.source) (y : (rawMixedSpace (M := M) k U'.arity).Carrier),
                (∃ (hm : U.arity = m) (hm' : U'.arity = m),
                  (Fin.append (Fin.append p p') (Fin.append x.val.1 y.1),
                    Fin.append (fun j => x.val.2 (Fin.cast hm.symm j))
                      (fun j => y.2 (Fin.cast hm'.symm j))) ∈ Φ.carrier) ↔
                  y = (F.map x).val

/-! ## Lemma 5.10 -/

/-- `Q` as a polynomial in the last variable `z` over `VF[x_1, …, x_n]` (as in Fourier-ACVF). -/
def inZ {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) (VF M)) :
    Polynomial (MvPolynomial (Fin n) (VF M)) :=
  MvPolynomial.optionEquivLeft (VF M) (Fin n) (MvPolynomial.rename finSuccEquivLast Q)

/-- **Lemma 5.10.** Let `K = VF(𝕊)` and `π ∈ K^×` with `vv(π) > 0`. Let
`Q_1, …, Q_m ∈ K[x_1, …, x_n, z]` be nonzero, `d_j = deg_z Q_j`, `D = ∑_j d_j`, `L_j ∈ K[x]` the
coefficient of `z^{d_j}` in `Q_j`, and `V = {a | ∏_j L_j(a) ≠ 0}`. There is a definable function
`e : V → VF^×` such that, with `ρ(a) = vv(e(a))`, for every `a ∈ V`:
1. `𝔬(a, ρ(a)) ⊆ V`;
2. for every `z₀ ∈ VF` there is an integer `0 ≤ i ≤ D` such that, with `z* = z₀ + iπ`,
   `rv(Q_j(u, z*)) = rv(Q_j(a, z*)) ≠ ∞` for all `u ∈ 𝔬(a, ρ(a))` and all `j`. -/
def Lemma510 : Prop :=
  ∀ (S : PaperBase M) {n m : ℕ} (π : VF M), π.val ∈ (S.base : Set M) → π ≠ 0 → InMax π →
    ∀ Q : Fin m → MvPolynomial (Fin (n + 1)) (VF M), (∀ j, Q j ≠ 0) → (∀ j, CoeffsIn S (Q j)) →
      ∃ e : (Fin n → VF M) → VF M,
        DefinableFunOn S {a | ∏ j, MvPolynomial.eval a (inZ (Q j)).leadingCoeff ≠ 0} e ∧
        ∀ a, ∏ j, MvPolynomial.eval a (inZ (Q j)).leadingCoeff ≠ 0 →
          e a ≠ 0 ∧
          (∀ u ∈ ball a (e a), ∏ j, MvPolynomial.eval u (inZ (Q j)).leadingCoeff ≠ 0) ∧
          ∀ z₀ : VF M, ∃ i : ℕ, i ≤ ∑ j, (inZ (Q j)).natDegree ∧
            ∀ u ∈ ball a (e a), ∀ j,
              SpecialTransformations.Section5.rv
                  (MvPolynomial.eval (Fin.snoc u (z₀ + (i : VF M) * π)) (Q j)) =
                SpecialTransformations.Section5.rv
                  (MvPolynomial.eval (Fin.snoc a (z₀ + (i : VF M) * π)) (Q j)) ∧
              MvPolynomial.eval (Fin.snoc a (z₀ + (i : VF M) * π)) (Q j) ≠ 0

/-! ## Lemma 5.11 -/

/-- `W` is `𝐀_ζ = ({(h, y) ∈ 𝔪^n × Y_{vv(s)} | (b + r h) · y - ζ ∈ 𝔪}, vv ∘ G)` (no `RV` coordinates;
the form depends only on `y`). -/
def IsAvg {T : PaperBase M} {n : ℕ} (G : MvPolynomial (Fin n) (VF M))
    (b : Fin n → VF M) (r s ζ : VF M) (W : Obj hc T (n + n)) : Prop :=
  W.arity = 0 ∧
  (∀ p : (rawMixedSpace (M := M) (n + n) W.arity).Carrier, p ∈ W.domain.carrier ↔
    (∀ i, InMax (p.1 (Fin.castAdd n i))) ∧
    MvPolynomial.eval (fun i => p.1 (Fin.natAdd n i)) G ≠ 0 ∧
    (∀ i, InO (s * p.1 (Fin.natAdd n i))) ∧
    InMax (dotVF (fun i => b i + r * p.1 (Fin.castAdd n i)) (fun i => p.1 (Fin.natAdd n i)) - ζ)) ∧
  ∀ p : W.domain, (gammaGroundFormValue W.form p).val =
    vfValue (MvPolynomial.eval (fun i => p.val.1 (Fin.natAdd n i)) G)

/-- **Lemma 5.11.** Let `G ∈ VF(𝕊)[y]` be nonzero, `b ∈ VF^n` and `r, s ∈ VF^×` with
`γ = vv(r) ≤ vv(s)`.
* (a) For `ζ ∈ VF`, `𝐀_ζ` is a bounded object of `μVF[2n]` over `𝕊⟨b, r, s, ζ⟩` (over every base
  `𝕋 ⊇ 𝕊` containing `b, r, s, ζ`).
* (b) For all `c ∈ VF` and `t ∈ 𝒪`,
  `[𝐀_c] - [𝐀_{c+t}] = [𝔪^n × 𝐃_{b,γ}[c]] - [𝔪^n × 𝐃_{b,γ}[c + t]]` in
  `K^b μVF[2n]_{𝕊⟨b, r, s, c, t⟩}`. -/
def Lemma511 : Prop :=
  ∀ (S : PaperBase M) {n : ℕ} (G : MvPolynomial (Fin n) (VF M)), G ≠ 0 → CoeffsIn S G →
    ∀ (b : Fin n → VF M) (r s : VF M) (hr : r ≠ 0), s ≠ 0 → vfValue r ≤ vfValue s →
      (∀ (T : PaperBase M), S.base ≤ T.base → ∀ ζ : VF M, (∀ i, (b i).val ∈ (T.base : Set M)) →
        r.val ∈ (T.base : Set M) → s.val ∈ (T.base : Set M) → ζ.val ∈ (T.base : Set M) →
        ∃ W : BddObj hc T (n + n), IsAvg hc G b r s ζ W.1) ∧
      ∀ c t : VF M, InO t →
        let T := ext hc S (Fin.append b ![r, s, c, t])
        ∀ (Ac Act : BddObj hc T (n + n)) (D : ExpDatum hc T n) (Wc Wct : BddObj hc T n),
          IsAvg hc G b r s c Ac.1 → IsAvg hc G b r s (c + t) Act.1 →
          IsBernD hc G b (DiamondIntegral.Section2.finiteValue r hr) D →
          IsShift (le_refl _) D c Wc.1 → IsShift (le_refl _) D (c + t) Wct.1 →
          bddKClass hc hv T Ac - bddKClass hc hv T Act =
            bddKClass hc hv T (bddProduct hc T (mPow hc T n) Wc) -
              bddKClass hc hv T (bddProduct hc T (mPow hc T n) Wct)

end Classes

end Base

/-! ## Codes and Theorem 5.4 -/

/-- An exponential datum given by formulas over `𝕊_ϖ` with parameters `b ∈ VF^p × RV_∞^q`: a code
`A` of an object of `μVF[k]` (Convention I.4.2) and a formula `ξ(b, x, t; z)`, the graph of
`ξ : A → VF`. -/
structure ExpCode (p q k : ℕ) where
  /-- the code of `(A, ω)` -/
  A : VFCode p q k
  /-- the graph of the phase -/
  ξ : LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin A.m)) ⊕ (Fin 1 ⊕ Fin 0))

namespace ExpCode

variable {p q k : ℕ} (E : ExpCode p q k)

/-- In the model `K`, at the parameters `s`, `φ(s; z)` defines one element `z` of `VF`. -/
def DefinesVF {K : Type} [LRV.Structure K] (ϖ : K) {α : Type}
    (φ : LRVpt.Formula (α ⊕ (Fin 1 ⊕ Fin 0))) (s : α → K) : Prop :=
  ∃ z : K, iVF z ∧ Holds ϖ φ (Sum.elim s (Sum.elim ![z] Fin.elim0)) ∧
    ∀ z' : K, iVF z' → Holds ϖ φ (Sum.elim s (Sum.elim ![z'] Fin.elim0)) → z' = z

/-- `𝐄` is a definable family of exponential data of dimension `k` over `B`: the formulas are
quantifier free (Convention I.4.2); in `𝕌` (every model of `ACVFpt`) `A` is a family of objects
over `B` (Definition I.4.3) and `ξ` defines a function `A_b → VF` for every `b ∈ B`; and the
members are bounded: for every `𝕄 ⊨ HEN₀` and every `b ∈ B(𝕄)` the object over `𝕄` that `A` defines
at `b` is bounded (the paper asks boundedness over `𝕊_ϖ⟨b⟩ ⊆ 𝕄`, which is stronger). -/
def IsFamily (B : LRVpt.Formula (Fin p ⊕ Fin q)) : Prop :=
  B.IsQF ∧ E.A.IsQF ∧ E.ξ.IsQF ∧
  (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
    E.A.IsFamily B ϖ ∧
    ∀ b : Fin p ⊕ Fin q → K, IsSorted b → Holds ϖ B b →
      ∀ x : Fin k ⊕ Fin E.A.m → K, IsSorted x → Holds ϖ E.A.dom (Sum.elim b x) →
        DefinesVF ϖ E.ξ (Sum.elim b x)) ∧
  ∀ (R : HenRealization) (b : Fin p ⊕ Fin q → R.M), IsSorted b → (∀ i, b i ∈ R.S.base) →
    Holds R.ϖ B b → ∀ W : VFCode.Obj R k, E.A.Realizes R b W → IsBounded R.hc R.S W

/-- At the parameters `b` (a tuple of the base `𝕋 ∋ ϖ`), the code defines the exponential datum
`D` over `𝕋`: `A` realizes the object of `D` (Definition I.4.3) and the graph of `ξ` is the graph
of the phase of `D`. -/
def RealizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)} (T : PaperBase M) (ϖ : M)
    (b : Fin p ⊕ Fin q → M) (D : ExpDatum hc T k) : Prop :=
  ∃ h : E.A.RealizesIn hc T.toGammaGroundContext.base ϖ b D.obj.1,
    ∀ (x : Fin k → VF M) (t : Fin E.A.m → CanonicalRV.RVSort M)
      (hx : (x, fun j => t (Fin.cast h.arity j)) ∈ D.obj.1.domain.carrier) (z : VF M),
      D.ξ ⟨_, hx⟩ = z ↔
        Holds ϖ E.ξ (Sum.elim (Sum.elim b (Sum.elim (fun i => (x i).val) (fun j => (t j).val)))
          (Sum.elim ![z.val] Fin.elim0))

/-- The phase `ξ(b, x, t)` in `L` (Convention I.4.2: the value of the graph if it is uniquely
determined, the junk value `0` otherwise). -/
def phaseL (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (x : Fin k → L.carrier) (t : Fin E.A.m → L.RV) : L.carrier :=
  match vfTupleL E.ξ L (E.A.assignL L b c x t) with
  | some z => z 0
  | none => 0

/-- The integrand `q_L^{-ω(x, t)} ψ(ξ(x, t))` at the parameters `(b, c)`. -/
def integrandL (L : PointedLocalField) (ψ : AddChar L.carrier ℂ) (b : Fin p → L.carrier)
    (c : Fin q → L.RV) (t : Fin E.A.m → L.RV) (x : Fin k → L.carrier) : ℂ :=
  ((qpowQ L.carrier (E.A.formL L b c x t)).toReal : ℂ) * ψ (E.phaseL L b c x t)

/-- `𝐄_L(ψ) = ∑_{t ∈ RV_∞(L)^m} ∫_{A_t(L)} q_L^{-ω(x, t)} ψ(ξ(x, t)) dμ_L(x)` at the parameters
`(b, c)` (a sum of Bochner integrals; meaningful when `WellDefinedL` holds). -/
def expIntL (L : PointedLocalField) (ψ : AddChar L.carrier ℂ) (b : Fin p → L.carrier)
    (c : Fin q → L.RV) : ℂ :=
  ∑' t : Fin E.A.m → L.RV,
    ∫ x in E.A.fibreL L b c t, E.integrandL L ψ b c t x ∂(haarPi L.carrier k)

/-- The conditions under which the paper defines `𝐄_L(ψ)`: `vol_L(A, ω) < ∞`, the formula for `ξ`
defines a function on `A(L)`, and, for every `ψ ∈ Ψ_L`, the integrand is measurable on every fibre
`A_t(L)` (a Borel set); then the sum is absolutely convergent. -/
def WellDefinedL (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV) : Prop :=
  E.A.volL L b c < ⊤ ∧
  (∀ (t : Fin E.A.m → L.RV) (x : Fin k → L.carrier), x ∈ E.A.fibreL L b c t →
    ∃! z : L.carrier, Holds L.pt E.ξ (Sum.elim (E.A.assignL L b c x t) (L.assign ![z] Fin.elim0))) ∧
  ∀ t : Fin E.A.m → L.RV, MeasurableSet (E.A.fibreL L b c t) ∧
    ∀ ψ ∈ Psi L.carrier, Measurable (fun x : E.A.fibreL L b c t => E.integrandL L ψ b c t x.1)


/-- The points of `𝐄[c']` in the fibre `A_t(L)`: `{x ∈ A_t(L) | ξ(x, t) - c' ∈ 𝔪_L}`. -/
def shiftFibreL (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (c' : L.carrier) (t : Fin E.A.m → L.RV) : Set (Fin k → L.carrier) :=
  {x | x ∈ E.A.fibreL L b c t ∧ E.phaseL L b c x t - c' ∈ maxIdeal L.carrier}

/-- `φ(c') = vol_L(𝐄[c'])`, computed from the points `{x ∈ A(L) | ξ(x) - c' ∈ 𝔪_L}`. -/
def shiftVolL (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (c' : L.carrier) : ℝ≥0∞ :=
  ∑' t : Fin E.A.m → L.RV,
    ∫⁻ x in E.shiftFibreL L b c c' t, qpowQ L.carrier (E.A.formL L b c x t) ∂(haarPi L.carrier k)


/-- The parameters `(b, c)` of `𝐄[c]` in `M`: the `VF` parameters `b` followed by `c`. -/
def snocParam {M : Type} (s : Fin p ⊕ Fin q → M) (c : M) : Fin (p + 1) ⊕ Fin q → M :=
  Sum.elim (Fin.snoc (s ∘ Sum.inl) c) (s ∘ Sum.inr)

end ExpCode

/-- **Definition 5.1, for data given by formulas**: if `𝐄` is given by formulas then `𝐄[c]` is given
by formulas, with `c` as an extra parameter: there is a code `C` (with the same `RV` coordinates and
the same form as `A`) that defines the object `𝐄_b[c]` over every base containing `ϖ`, `b` and `c`,
and whose points in every `L ∈ 𝔏` at `(b, c')` are `{x ∈ A_b(L) | ξ(x) - c' ∈ 𝔪_L}` (in each fibre
where the formula for `ξ` defines a function in `L`, as it does for `p_L` large). -/
def Def51ShiftCode : Prop :=
  ∀ {p q k : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q)) (E : ExpCode p q k), E.IsFamily B →
    ∃ (C : VFCode (p + 1) q k) (h : C.m = E.A.m),
      (∀ {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (hc : CanonicalStructure.IsCanonical (M := M))
        (T : PaperBase M) (ϖ : M), ϖ ∈ T.base → ModelsTheory ϖ ACVFpt →
        ∀ s : Fin p ⊕ Fin q → M, IsSorted s → (∀ i, s i ∈ T.base) → Holds ϖ B s →
        ∀ c : VF M, c.val ∈ (T.base : Set M) → ∀ D : ExpDatum hc T k, E.RealizesIn T ϖ s D →
        ∀ W : Obj hc T k, IsShift (le_refl T.base) D c W →
          C.RealizesIn hc T.toGammaGroundContext.base ϖ (ExpCode.snocParam s c.val) W) ∧
      ∀ (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV) (c' : L.carrier)
        (t : Fin E.A.m → L.RV),
        (∀ x ∈ E.A.fibreL L b c t, ∃! z : L.carrier,
          Holds L.pt E.ξ (Sum.elim (E.A.assignL L b c x t) (L.assign ![z] Fin.elim0))) →
        C.fibreL L (Fin.snoc b c') c (fun j => t (Fin.cast h j)) = E.shiftFibreL L b c c' t ∧
        ∀ x, C.formL L (Fin.snoc b c') c x (fun j => t (Fin.cast h j)) = E.A.formL L b c x t

/-- `G_b ∈ R[y_1, …, y_n]` for `G ∈ ℤ[w_1, …, w_p, y_1, …, y_n]` and `b ∈ R^p`. -/
def specPoly {R : Type} [CommRing R] {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ)
    (b : Fin p → R) : MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.C (b i)) MvPolynomial.X) G

/-- **The data `𝐃_{a,γ}` given by formulas, and (5.2) for them.** For every `G ∈ ℤ[w, y]` (so that
`G_b` ranges over the polynomials with coefficients given by `b`, e.g. the generic polynomial of
degree `≤ d`), there is a quantifier-free code of `𝐃_{a, vv(r)}` for `G_b` with parameters
`(b, a, r)`: it defines `𝐃_{a, vv(r)}` over every base containing `ϖ`, `b`, `a`, `r`, and in every
`L ∈ 𝔏` its integral is well defined and equals the integral `bernDL` of (5.2):
`(𝐃_{a,γ})_L(ψ) = ∫_{Y_γ(L)} q_L^{-val(G_b(y))} ψ(a · y) dμ_L(y)` with `γ = val(r)`. -/
def BernCode : Prop :=
  ∀ {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ), ∃ E : ExpCode (p + n + 1) 0 n,
    E.A.IsQF ∧ E.ξ.IsQF ∧
    (∀ {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (hc : CanonicalStructure.IsCanonical (M := M))
      (T : PaperBase M) (ϖ : M), ϖ ∈ T.base → ModelsTheory ϖ ACVFpt →
      ∀ (b : Fin p → VF M) (a : Fin n → VF M) (r : VF M) (hr : r ≠ 0),
        (∀ i, (b i).val ∈ (T.base : Set M)) → (∀ i, (a i).val ∈ (T.base : Set M)) →
        r.val ∈ (T.base : Set M) →
        ∀ D : ExpDatum hc T n, IsBernD hc (specPoly G b) a (DiamondIntegral.Section2.finiteValue r hr) D →
          E.RealizesIn T ϖ (Sum.elim (Fin.append (Fin.append (vfTup b) (vfTup a)) ![r.val]) Fin.elim0) D) ∧
    ∀ (L : PointedLocalField) (b : Fin p → L.carrier) (a : Fin n → L.carrier) (r : L.carrier),
      r ≠ 0 →
        E.WellDefinedL L (Fin.append (Fin.append b a) ![r]) Fin.elim0 ∧
        ∀ ψ ∈ Psi L.carrier, E.expIntL L ψ (Fin.append (Fin.append b a) ![r]) Fin.elim0 =
          bernDL L.carrier ψ (specPoly G b) a (ordZ L.carrier r)

/-- **Theorem 5.4.** Let `B` be a definable set and `𝐄_1, …, 𝐄_r` definable families of exponential
data of dimension `k` over `B`, and `n_1, …, n_r ∈ ℤ`. Suppose that for every `𝕄 ⊨ HEN₀` and every
`b ∈ B(𝕄)` the combination `∑_i n_i 𝐄_{i,b}` is stably negligible over `𝕄`. Then there is `N` such
that `∑_i n_i (𝐄_{i,b})_L(ψ) = 0` for all `L ∈ 𝔏` with `p_L > N`, all `b ∈ B(L)` and all `ψ ∈ Ψ_L`.

Also (the sentence before the theorem, "this is the case for `p_L` large, by the proof of the
following theorem"): for these `L` and `b`, each `(𝐄_{i,b})_L(ψ)` is well defined (`WellDefinedL`).

Here `𝕄 ⊨ HEN₀` is a henselian realization `R` (paper I), `b` a sorted tuple of `𝕄` with
`𝕄 ⊨ B(b)`, and `𝐄_{i,b}` the exponential datum over `𝕄` that the code defines at `b`. -/
def Thm54 : Prop :=
  ∀ {p q k r : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q)) (E : Fin r → ExpCode p q k) (n : Fin r → ℤ),
    (∀ i, (E i).IsFamily B) →
    (∀ (R : HenRealization) (b : Fin p ⊕ Fin q → R.M), IsSorted b → (∀ i, b i ∈ R.S.base) →
      Holds R.ϖ B b → ∀ D : Fin r → ExpDatum R.hc R.S k,
        (∀ i, (E i).RealizesIn R.S R.ϖ b (D i)) → StablyNegligible R.hc R.hv R.S D n) →
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c →
        (∀ i, (E i).WellDefinedL L b c) ∧
        ∀ ψ ∈ Psi L.carrier, ∑ i, (n i : ℂ) * (E i).expIntL L ψ b c = 0

/-- **The sentence before Theorem 5.4**: for an exponential datum given by formulas (a definable
family over `B`), the integrand of `𝐄_L(ψ)` is measurable and `vol_L(A, ω) < ∞` for `p_L` large
(`WellDefinedL`), uniformly in `b ∈ B(L)`. -/
def ExpWellDefined : Prop :=
  ∀ {p q k : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q)) (E : ExpCode p q k), E.IsFamily B →
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c → E.WellDefinedL L b c

end SpecializingHK.PaperII.Section5
