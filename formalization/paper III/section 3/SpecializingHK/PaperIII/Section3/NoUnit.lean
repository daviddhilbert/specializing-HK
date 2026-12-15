import SpecializingHK.PaperIII.Section3.Fn

/-!
# Paper III, §3.1: `fn(VFⁿ, KRC)` and `fn(VFⁿ, KCC)` need not have a unit

This module formalizes the parenthetical remark in the first paragraph of §3.1 of paper III:
for a definable set `A ⊆ VFⁿ`, the rings `fn(A, KRC)` and `fn(A, KCC)` need not have a unit;
for instance, for `A = VF` (and in fact for `A = VFⁿ` with any `n ≥ 1`), every function `f` has
bounded support, and the characteristic function `g = 𝟙_B` of an open ball `B` disjoint from the
support of `f` satisfies

```
  f g = 0 ≠ g.
```

All statements are generic in the paper-I base `S : PaperBase M` (nontriviality of `KRC` and `KCC`
comes from Fourier-ACVF's `Setting.krcDiamond_nontrivial` and `toKCC_injective`), so they apply in
particular over `𝕊_ϖ` and over the number-field bases `𝕊_{E,ϖ}` of Section 6.

## Encodings

* `fn(VFⁿ, KRC)` is `funOnSubring hc S (Set.univ : Set (Fin n → VF M))`, a `NonUnitalSubring` of
  `(fourierSetting hc S).Fun n` (`Fn.lean`), with the pointwise product. It equals `⊤`
  (`funOnSubring_univ_eq_top`).
* `fn(VFⁿ, KCC)` is `ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M))`, a
  `KCC`-submodule of `IFn (fourierSetting hc S) n` (`FourierSection3.Bdd.ifnAKCC`). It equals `⊤`
  (`ifnAKCC_univ_eq_top`). Its pointwise ring multiplication is `mulFnKCC`, induced by
  `FourierSection4.Bdd.mulIFn`; `nonUnitalCommRingFnKCC` packages it as a `NonUnitalCommRing`
  (as a `def`, not a global instance, to avoid conflict with the convolution product `convIFnA`).
* An open ball (open polydisc) of centre `a ∈ VFⁿ` and radius `γ ∈ Γ` is

```
  vfBall a γ = {x : Fin n → VF M | ∀ i, γ.val < vfValue (x i - a i)}.
```

  When `γ = finiteValue e he` for `e ∈ VF(𝕊)^×`, this is `{x | ∀ i, Valued.v (x i - a i) < Valued.v e}`.
* The support of `f ∈ fn(VFⁿ, KRC)` (resp. `fn(VFⁿ, KCC)`) is `krcSupport` (resp. `kccSupport`),
  the set of points `x ∈ VFⁿ` where `f(x) ≠ 0` in `KRC_{𝕊⟨x⟩}` (resp. `KCC_{𝕊⟨x⟩}`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section9 (vfBall)
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2

section NoUnit

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)

/-! ### Nontriviality of `KRC` and `KCC` -/

/-- `KRC` over `𝕊⟨a⟩` (with `a : Fin n → VF M` adjoined to `S.base`) is nontrivial: it maps via
base change into `(fourierSetting hc S).extendVF a`, whose `KRC` is nontrivial by Fourier-ACVF's
`Setting.krcDiamond_extendVF_nontrivial`. -/
theorem krc_adjoinPt_nontrivial {n : ℕ} (a : Fin n → VF M) :
    Nontrivial (KRC hc (Bounded.adjoinPt (S.base : Set M) a)) := by
  let Sf := fourierSetting hc S
  have hsub : Bounded.adjoinPt (S.base : Set M) a ⊆ ((Sf.extendVF a).C.base : Set M) := by
    rintro z (hz | ⟨i, rfl⟩)
    · exact (Sf.base_le_extendVF a).1 hz
    · exact Sf.extendVF_contains a i
  have : Nontrivial (Sf.extendVF a).KRCDiamond := Sf.krcDiamond_extendVF_nontrivial a
  let φ : KRC hc (Bounded.adjoinPt (S.base : Set M) a) →+* (Sf.extendVF a).KRCDiamond :=
    Bounded.baseChangeKRC hc (ModelValueGroup M) hsub
  exact φ.domain_nontrivial

/-- `KCC` over any Fourier-ACVF setting `T` is nontrivial: `toKCC T : KRC →+* KCC` is injective
(`toKCC_injective`) and `T.KRCDiamond` is nontrivial (`Setting.krcDiamond_nontrivial`). -/
theorem kcc_nontrivial (T : Setting M) : Nontrivial (KCC T) := by
  have : Nontrivial T.KRCDiamond := T.krcDiamond_nontrivial
  refine ⟨1, 0, fun h => one_ne_zero (toKCC_injective (S := T) ?_)⟩
  rw [map_one, map_zero]
  exact h

/-! ### Open balls and disjointness -/

private theorem mem_vfBall_finiteValue_iff {n : ℕ} (a x : Fin n → VF M) {e : VF M} (he : e ≠ 0) :
    x ∈ vfBall a (finiteValue e he) ↔ ∀ i, Valued.v (x i - a i) < Valued.v e := by
  refine forall_congr' fun i => ?_
  show (finiteValue e he).val < vfValue (x i - a i) ↔ Valued.v (x i - a i) < Valued.v e
  rw [finiteValue_val, vlt_iff]

private theorem mem_vfBall_zero_finiteValue_iff {n : ℕ} (x : Fin n → VF M) {e : VF M} (he : e ≠ 0) :
    x ∈ vfBall 0 (finiteValue e he) ↔ ∀ i, Valued.v (x i) < Valued.v e := by
  rw [mem_vfBall_finiteValue_iff]
  simp only [Pi.zero_apply, sub_zero]

private theorem self_mem_vfBall_finiteValue {n : ℕ} (a : Fin n → VF M) {e : VF M} (he : e ≠ 0) :
    a ∈ vfBall a (finiteValue e he) := by
  rw [mem_vfBall_finiteValue_iff]
  intro i
  rw [sub_self, map_zero]
  exact v_pos he

/-- For `n ≥ 1` and `e ≠ 0`, the open ball `𝔬((e, …, e), v(e))` is disjoint from `𝔬(0, v(e))`:
every point `x` in the first ball satisfies `|x_i| = |e|` by the ultrametric triangle inequality. -/
private theorem vfBall_const_disjoint_zero {n : ℕ} (hn : 0 < n) {e : VF M} (he : e ≠ 0) :
    Disjoint (vfBall (fun _ : Fin n => e) (finiteValue e he)) (vfBall 0 (finiteValue e he)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₀
  rw [mem_vfBall_finiteValue_iff] at hx₁
  rw [mem_vfBall_zero_finiteValue_iff] at hx₀
  let i₀ : Fin n := ⟨0, hn⟩
  have hsub : Valued.v (x i₀ - e) < Valued.v e := hx₁ i₀
  have hval : Valued.v (x i₀) = Valued.v e := by
    have hsum : x i₀ = e + (x i₀ - e) := by ring
    rw [hsum]
    exact Valuation.map_add_eq_of_lt_left _ hsub
  exact lt_irrefl (Valued.v e) (hval ▸ hx₀ i₀)

/-! ### Part 1: `fn(VFⁿ, KRC)` -/

/-- Every function on `VFⁿ` with values in `KRC` belongs to `fn(VFⁿ, KRC) = funOnSubring hc S Set.univ`. -/
theorem mem_funOnSubring_univ {n : ℕ} (f : (fourierSetting hc S).Fun n) :
    f ∈ funOnSubring hc S (Set.univ : Set (Fin n → VF M)) := by
  obtain ⟨R, hR⟩ := Quotient.exists_rep f
  exact ⟨R, ⟨fun _ _ _ ha => (ha (Set.mem_univ _)).elim,
    fun _ _ _ ha => (ha (Set.mem_univ _)).elim⟩, hR⟩

/-- `fn(VFⁿ, KRC) = funOnSubring hc S Set.univ` is the whole ring `(fourierSetting hc S).Fun n`. -/
theorem funOnSubring_univ_eq_top {n : ℕ} :
    funOnSubring hc S (Set.univ : Set (Fin n → VF M)) = ⊤ :=
  SetLike.ext fun f => ⟨fun _ => trivial, fun _ => mem_funOnSubring_univ hc S f⟩

/-- The support of a function `f ∈ fn(VFⁿ, KRC)`: the set of points `x ∈ VFⁿ` at which
`f(x) ≠ 0` in `KRC_{𝕊⟨x⟩}`. -/
def krcSupport {n : ℕ} (f : funOnSubring hc S (Set.univ : Set (Fin n → VF M))) :
    Set (Fin n → VF M) :=
  {x | Setting.Fun.value (fourierSetting hc S) f.val x ≠ 0}

/-- **§3.1, first paragraph (bounded support for `fn(VFⁿ, KRC)`)**: every function
`f ∈ fn(VFⁿ, KRC)` has bounded support, vanishing outside an open ball `𝔬(0, v(e))` with
`e ∈ VF(𝕊)^×` (by Fourier-ACVF's `FourierSection4.Bdd.exists_support_radius`; see also
`Setting.Fun.exists_support_bound`). -/
theorem fnKRC_bounded_support {n : ℕ} (f : funOnSubring hc S (Set.univ : Set (Fin n → VF M))) :
    ∃ (e : VF M) (he : e ≠ 0), e.val ∈ (S.base : Set M) ∧
      krcSupport hc S f ⊆ vfBall 0 (finiteValue e he) := by
  obtain ⟨e, he0, heS, hsupp⟩ := exists_support_radius (S := fourierSetting hc S) f.val
  refine ⟨e, he0, heS, fun x hx => ?_⟩
  rw [mem_vfBall_zero_finiteValue_iff]
  by_contra hnot
  push Not at hnot
  exact hx (hsupp x hnot)

/-- `fourierSetting hc S` is field-generated, generic in `S : PaperBase M`. -/
private theorem fourierSetting_fieldGenerated : (fourierSetting hc S).FieldGenerated where
  named γ hγ := by
    have h : (vfPointsOf S).Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {γ}} :=
      (DiamondIntegral.Section6.gamma_real_codes_iff hc (vfPointsOf S) {γ}).mp hγ
    exact h.mono (fun _ hx => hx.1)

/-- The characteristic function `𝟙_B ∈ fn(VFⁿ, KRC)` of the open ball `B = 𝔬(a, v(e))` with
centre `a ∈ VF(𝕊)ⁿ` and radius `v(e)` (`e ∈ VF(𝕊)^×`), constructed as the translate of
Fourier-ACVF's `Setting.polyBallFun`. -/
def ballCharFnKRC {n : ℕ} (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (S.base : Set M))
    (e : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.base : Set M)) :
    funOnSubring hc S (Set.univ : Set (Fin n → VF M)) :=
  have := fourierSetting_fieldGenerated hc S
  ⟨Setting.Fun.translate (fourierSetting hc S) a ha
    ((fourierSetting hc S).polyBallFun ((fourierSetting hc S).valueOf e he heS) n),
   mem_funOnSubring_univ hc S _⟩

/-- The value of `ballCharFnKRC` at `x` is `1` if `x ∈ 𝔬(a, v(e))` and `0` otherwise. -/
theorem ballCharFnKRC_value {n : ℕ} (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (S.base : Set M))
    (e : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.base : Set M)) (x : Fin n → VF M) :
    Setting.Fun.value (fourierSetting hc S) (ballCharFnKRC hc S a ha e he heS).val x =
      if x ∈ vfBall a (finiteValue e he) then 1 else 0 := by
  have := fourierSetting_fieldGenerated hc S
  have h := Setting.Fun.translate_polyBall_value (S := fourierSetting hc S) a ha
    ((fourierSetting hc S).valueOf e he heS) x
  exact h.trans (ite_congr rfl (fun _ => rfl) (fun _ => rfl))

/-- The characteristic function `𝟙_B ∈ fn(VFⁿ, KRC)` of any open ball `B = 𝔬(a, v(e))` is
nonzero, since `1 ≠ 0` in `KRC_{𝕊⟨a⟩}` (`krc_adjoinPt_nontrivial`). -/
theorem ballCharFnKRC_ne_zero {n : ℕ} (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (S.base : Set M))
    (e : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.base : Set M)) :
    ballCharFnKRC hc S a ha e he heS ≠ 0 := by
  intro h0
  have hval := congrArg (fun g : funOnSubring hc S (Set.univ : Set (Fin n → VF M)) =>
    Setting.Fun.value (fourierSetting hc S) g.val a) h0
  rw [ballCharFnKRC_value, ite_eq_left (self_mem_vfBall_finiteValue a he)] at hval
  change (1 : KRC hc (Bounded.adjoinPt (S.base : Set M) a)) =
    Setting.Fun.value (fourierSetting hc S) 0 a at hval
  rw [Setting.Fun.value_zero] at hval
  have : Nontrivial (KRC hc (Bounded.adjoinPt (S.base : Set M) a)) :=
    krc_adjoinPt_nontrivial hc S a
  exact one_ne_zero hval

/-- If an open ball `B = 𝔬(a, v(e))` is disjoint from the support of `f ∈ fn(VFⁿ, KRC)`, then
`f · 𝟙_B = 0`. -/
theorem mul_ballCharFnKRC_eq_zero {n : ℕ}
    (f : funOnSubring hc S (Set.univ : Set (Fin n → VF M)))
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (S.base : Set M))
    (e : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.base : Set M))
    (hdisj : Disjoint (vfBall a (finiteValue e he)) (krcSupport hc S f)) :
    f * ballCharFnKRC hc S a ha e he heS = 0 := by
  apply Subtype.ext
  apply Setting.Fun.ext
  intro x
  change Setting.Fun.value (fourierSetting hc S)
      (f.val * (ballCharFnKRC hc S a ha e he heS).val) x =
    Setting.Fun.value (fourierSetting hc S) 0 x
  rw [Setting.Fun.value_mul, Setting.Fun.value_zero, ballCharFnKRC_value]
  by_cases hx : x ∈ vfBall a (finiteValue e he)
  · have hf0 : Setting.Fun.value (fourierSetting hc S) f.val x = 0 := by
      by_contra hne
      exact Set.disjoint_left.mp hdisj hx hne
    rw [hf0, zero_mul]
  · rw [ite_eq_right hx, mul_zero]

/-- **§3.1, first paragraph (disjoint ball for `fn(VFⁿ, KRC)`)**: for `n ≥ 1` and every
`f ∈ fn(VFⁿ, KRC)`, there is a nonempty open ball `B = 𝔬(a, v(e))` (with centre `a ∈ VF(𝕊)ⁿ` and
radius `v(e)`, `e ∈ VF(𝕊)^×`) disjoint from the support of `f`, and a characteristic function
`g = 𝟙_B ∈ fn(VFⁿ, KRC)` such that:

(i) `g(x) = 1` on `B` and `g(x) = 0` outside `B`;
(ii) `f g = 0` and `g ≠ 0` (in particular `f g = 0 ≠ g`). -/
theorem fnKRC_exists_disjoint_ball {n : ℕ} (hn : 0 < n)
    (f : funOnSubring hc S (Set.univ : Set (Fin n → VF M))) :
    ∃ (a : Fin n → VF M) (e : VF M) (he : e ≠ 0),
      (∀ i, (a i).val ∈ (S.base : Set M)) ∧ e.val ∈ (S.base : Set M) ∧
      (vfBall a (finiteValue e he)).Nonempty ∧
      Disjoint (vfBall a (finiteValue e he)) (krcSupport hc S f) ∧
      ∃ g : funOnSubring hc S (Set.univ : Set (Fin n → VF M)),
        (∀ x : Fin n → VF M, Setting.Fun.value (fourierSetting hc S) g.val x =
          if x ∈ vfBall a (finiteValue e he) then 1 else 0) ∧
        f * g = 0 ∧ g ≠ 0 := by
  obtain ⟨e, he, heS, hsupp⟩ := fnKRC_bounded_support hc S f
  let a : Fin n → VF M := fun _ => e
  have ha : ∀ i, (a i).val ∈ (S.base : Set M) := fun _ => heS
  have hdisj : Disjoint (vfBall a (finiteValue e he)) (krcSupport hc S f) :=
    (vfBall_const_disjoint_zero hn he).mono_right hsupp
  refine ⟨a, e, he, ha, heS, ⟨a, self_mem_vfBall_finiteValue a he⟩, hdisj,
    ballCharFnKRC hc S a ha e he heS,
    ballCharFnKRC_value hc S a ha e he heS,
    mul_ballCharFnKRC_eq_zero hc S f a ha e he heS hdisj,
    ballCharFnKRC_ne_zero hc S a ha e he heS⟩

/-- **§3.1, first paragraph (`fn(VFⁿ, KRC)` has no unit, left form)**: for `n ≥ 1`, there is no
`e ∈ fn(VFⁿ, KRC)` with `e f = f` for all `f ∈ fn(VFⁿ, KRC)`. -/
theorem fnKRC_no_left_unit {n : ℕ} (hn : 0 < n) :
    ¬ ∃ e : funOnSubring hc S (Set.univ : Set (Fin n → VF M)), ∀ f, e * f = f := by
  rintro ⟨e, he⟩
  obtain ⟨_, _, _, _, _, _, _, g, _, heg, hgne⟩ := fnKRC_exists_disjoint_ball hc S hn e
  exact hgne ((he g).symm.trans heg)

/-- **§3.1, first paragraph (`fn(VFⁿ, KRC)` has no unit, right form)**: for `n ≥ 1`, there is no
`e ∈ fn(VFⁿ, KRC)` with `f e = f` for all `f ∈ fn(VFⁿ, KRC)`. -/
theorem fnKRC_no_right_unit {n : ℕ} (hn : 0 < n) :
    ¬ ∃ e : funOnSubring hc S (Set.univ : Set (Fin n → VF M)), ∀ f, f * e = f := by
  rintro ⟨e, he⟩
  exact fnKRC_no_left_unit hc S hn ⟨e, fun f => (mul_comm e f).trans (he f)⟩

/-- **§3.1, first paragraph (`fn(VFⁿ, KRC)` admits no compatible `One`)**: for `n ≥ 1`, there is
no `One` structure on `fn(VFⁿ, KRC)` whose `1` acts as a left identity for the multiplication. -/
theorem fnKRC_no_one {n : ℕ} (hn : 0 < n) :
    ¬ ∃ o : One (funOnSubring hc S (Set.univ : Set (Fin n → VF M))), ∀ f, o.one * f = f := by
  rintro ⟨o, ho⟩
  exact fnKRC_no_left_unit hc S hn ⟨o.one, ho⟩

/-- **§3.1, first paragraph (`fn(VFⁿ, KRC)` admits no compatible `MulOneClass`)**: for `n ≥ 1`,
there is no `MulOneClass` structure on `fn(VFⁿ, KRC)` agreeing with its pointwise multiplication. -/
theorem fnKRC_no_mulOneClass {n : ℕ} (hn : 0 < n) :
    ¬ ∃ m : MulOneClass (funOnSubring hc S (Set.univ : Set (Fin n → VF M))),
      ∀ x y, m.mul x y = x * y := by
  rintro ⟨m, hm⟩
  exact fnKRC_no_left_unit hc S hn ⟨m.one, fun f => (hm m.one f).symm.trans (m.one_mul f)⟩

/-- Equivalently, `(fourierSetting hc S).Fun n` itself has no unit for `n ≥ 1`. -/
theorem fun_no_left_unit {n : ℕ} (hn : 0 < n) :
    ¬ ∃ e : (fourierSetting hc S).Fun n, ∀ f, e * f = f := by
  rintro ⟨e, he⟩
  exact fnKRC_no_left_unit hc S hn
    ⟨⟨e, mem_funOnSubring_univ hc S e⟩, fun f => Subtype.ext (he f.val)⟩

/-! ### Part 2: `fn(VFⁿ, KCC)` -/

/-- Every function in `IFn (fourierSetting hc S) n` belongs to
`fn(VFⁿ, KCC) = ifnAKCC (fourierSetting hc S) n Set.univ`. -/
theorem mem_ifnAKCC_univ {n : ℕ} (f : IFn (fourierSetting hc S) n) :
    f ∈ ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M)) := by
  obtain ⟨F, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact mem_ifnA.mpr ⟨F, fun _ _ hx => (hx (Set.mem_univ _)).elim, rfl⟩

/-- `fn(VFⁿ, KCC) = ifnAKCC (fourierSetting hc S) n Set.univ` is all of `IFn (fourierSetting hc S) n`. -/
theorem ifnAKCC_univ_eq_top {n : ℕ} :
    ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M)) = ⊤ :=
  SetLike.ext fun f => ⟨fun _ => trivial, fun _ => mem_ifnAKCC_univ hc S f⟩

/-- Pointwise multiplication `mulIFn` preserves `ifnAKCC A`, generic in `S : PaperBase M`. -/
private theorem mulIFn_mem_ifnAKCC_gen {n : ℕ} (A : Set (Fin n → VF M))
    (f g : IFn (fourierSetting hc S) n)
    (hf : f ∈ ifnAKCC (fourierSetting hc S) n A) :
    mulIFn (fourierSetting hc S) n f g ∈ ifnAKCC (fourierSetting hc S) n A := by
  obtain ⟨F, hF, rfl⟩ := mem_ifnA.mp hf
  obtain ⟨G, rfl⟩ := Submodule.Quotient.mk_surjective (irepO (fourierSetting hc S) n) g
  rw [mulIFn_mk]
  refine mem_ifnA.mpr ⟨mulIRep F G, ?_, rfl⟩
  intro d x hx
  apply value_zero_of_lastSlice (F := mulFun (fourierSetting hc S) F.1 G.1)
  rw [lastSlice_mulFun, lastSlice_zero_of_value (fun d => hF d x hx), starFun_zero_right]

/-- The pointwise product on `fn(A, KCC)` (`ifnAKCC (fourierSetting hc S) n A`), induced by
`FourierSection4.Bdd.mulIFn`. -/
def mulFnKCC {n : ℕ} {A : Set (Fin n → VF M)}
    (f g : ifnAKCC (fourierSetting hc S) n A) :
    ifnAKCC (fourierSetting hc S) n A :=
  ⟨mulIFn (fourierSetting hc S) n f.1 g.1, mulIFn_mem_ifnAKCC_gen hc S A f.1 g.1 f.2⟩

@[simp]
theorem mulFnKCC_val {n : ℕ} {A : Set (Fin n → VF M)}
    (f g : ifnAKCC (fourierSetting hc S) n A) :
    (mulFnKCC hc S f g).val = mulIFn (fourierSetting hc S) n f.1 g.1 := rfl

private theorem valueKCC_zero_eq {T : Setting M} {n : ℕ} (x : Fin n → VF M) :
    valueKCC (0 : IFn T n) x = 0 := by
  change kccAt (0 : IRep T n) x = 0
  unfold kccAt
  have hsl : lastSlice T (0 : T.Fun (1 + n)) x = 0 :=
    lastSlice_zero_of_value fun _ => Setting.Fun.value_zero _
  convert map_zero (Ideal.Quotient.mk (fnVOIdeal (ext0 T x))) using 2
  exact Subtype.ext hsl

theorem mulFnKCC_zero_left {n : ℕ} {A : Set (Fin n → VF M)}
    (f : ifnAKCC (fourierSetting hc S) n A) :
    mulFnKCC hc S 0 f = 0 := by
  apply Subtype.ext
  apply ifn_ext
  intro x
  rw [mulFnKCC_val]
  change valueKCC (mulIFn (fourierSetting hc S) n 0 f.1) x =
    valueKCC (0 : IFn (fourierSetting hc S) n) x
  rw [valueKCC_mulIFn, valueKCC_zero_eq, zero_mul]

theorem mulFnKCC_zero_right {n : ℕ} {A : Set (Fin n → VF M)}
    (f : ifnAKCC (fourierSetting hc S) n A) :
    mulFnKCC hc S f 0 = 0 := by
  apply Subtype.ext
  apply ifn_ext
  intro x
  rw [mulFnKCC_val]
  change valueKCC (mulIFn (fourierSetting hc S) n f.1 0) x =
    valueKCC (0 : IFn (fourierSetting hc S) n) x
  rw [valueKCC_mulIFn, valueKCC_zero_eq, mul_zero]

theorem mulFnKCC_comm {n : ℕ} {A : Set (Fin n → VF M)}
    (f g : ifnAKCC (fourierSetting hc S) n A) :
    mulFnKCC hc S f g = mulFnKCC hc S g f :=
  Subtype.ext (mulIFn_comm f.1 g.1)

theorem mulFnKCC_assoc {n : ℕ} {A : Set (Fin n → VF M)}
    (f g h : ifnAKCC (fourierSetting hc S) n A) :
    mulFnKCC hc S (mulFnKCC hc S f g) h = mulFnKCC hc S f (mulFnKCC hc S g h) :=
  Subtype.ext (mulIFn_assoc f.1 g.1 h.1)

/-- The pointwise non-unital commutative ring structure on `fn(A, KCC)` (`ifnAKCC`), given as a
`def` rather than a global instance so as not to conflict with the convolution product. -/
@[instance_reducible]
def nonUnitalCommRingFnKCC {n : ℕ} (A : Set (Fin n → VF M)) :
    NonUnitalCommRing (ifnAKCC (fourierSetting hc S) n A) :=
  { (inferInstance : AddCommGroup (ifnAKCC (fourierSetting hc S) n A)) with
    mul := mulFnKCC hc S
    left_distrib := fun f g h => Subtype.ext (mulIFn_add_right f.1 g.1 h.1)
    right_distrib := fun f g h => Subtype.ext (mulIFn_add_left f.1 g.1 h.1)
    zero_mul := fun f => mulFnKCC_zero_left hc S f
    mul_zero := fun f => mulFnKCC_zero_right hc S f
    mul_assoc := fun f g h => mulFnKCC_assoc hc S f g h
    mul_comm := fun f g => mulFnKCC_comm hc S f g }

/-- The support of a function `f ∈ fn(VFⁿ, KCC)`: the set of points `x ∈ VFⁿ` at which
`f(x) ≠ 0` in `KCC_{𝕊⟨x⟩}`. -/
def kccSupport {n : ℕ} (f : ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M))) :
    Set (Fin n → VF M) :=
  {x | valueKCC f.val x ≠ 0}

/-- **§3.1, first paragraph (bounded support for `fn(VFⁿ, KCC)`)**: every function
`f ∈ fn(VFⁿ, KCC)` has bounded support, vanishing outside an open ball `𝔬(0, v(e))` with
`e ∈ VF(𝕊)^×` (by Fourier-ACVF's `FourierSection4.Bdd.exists_xsupp`). -/
theorem fnKCC_bounded_support {n : ℕ}
    (f : ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M))) :
    ∃ (e : VF M) (he : e ≠ 0), e.val ∈ (S.base : Set M) ∧
      kccSupport hc S f ⊆ vfBall 0 (finiteValue e he) := by
  obtain ⟨F, hF⟩ := Submodule.Quotient.mk_surjective (irepO (fourierSetting hc S) n) f.val
  obtain ⟨e, he0, heS, hsupp⟩ := exists_xsupp (S := fourierSetting hc S) F.1
  refine ⟨e, he0, heS, fun x hx => ?_⟩
  rw [mem_vfBall_zero_finiteValue_iff]
  by_contra hnot
  apply hx
  rw [← hF, valueKCC_mk]
  unfold kccAt
  have hsl : lastSlice (fourierSetting hc S) F.1 x = 0 :=
    lastSlice_zero_of_value fun d => hsupp d x hnot
  convert map_zero (Ideal.Quotient.mk (fnVOIdeal (ext0 (fourierSetting hc S) x))) using 2
  exact Subtype.ext hsl

/-- The characteristic function `𝟙_B ∈ fn(VFⁿ, KCC)` of the open ball `B = 𝔬(a, v(e))` with
centre `a ∈ VF(𝕊)ⁿ` and radius `v(e)` (`e ∈ VF(𝕊)^×`), taking value `1 ∈ KCC` on `B` and `0`
elsewhere (`FourierSection5.Bdd.indBall`). -/
def ballCharFnKCC {n : ℕ} (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (S.base : Set M))
    (e : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.base : Set M)) :
    ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M)) :=
  ⟨indBall (fourierSetting hc S) a e he ha heS, mem_ifnAKCC_univ hc S _⟩

/-- The value of `ballCharFnKCC` at `x` is `1 ∈ KCC_{𝕊⟨x⟩}` if `x ∈ 𝔬(a, v(e))` and `0`
otherwise. -/
theorem ballCharFnKCC_value {n : ℕ} (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (S.base : Set M))
    (e : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.base : Set M)) (x : Fin n → VF M) :
    valueKCC (ballCharFnKCC hc S a ha e he heS).val x =
      if x ∈ vfBall a (finiteValue e he) then 1 else 0 := by
  by_cases hx : x ∈ vfBall a (finiteValue e he)
  · rw [ite_eq_left hx]
    exact valueKCC_indBall_mem a e he ha heS x ((mem_vfBall_finiteValue_iff a x he).mp hx)
  · rw [ite_eq_right hx]
    exact valueKCC_indBall_not_mem a e he ha heS x (fun h => hx ((mem_vfBall_finiteValue_iff a x he).mpr h))

/-- The characteristic function `𝟙_B ∈ fn(VFⁿ, KCC)` of any open ball `B = 𝔬(a, v(e))` is
nonzero, since `1 ≠ 0` in `KCC_{𝕊⟨a⟩}` (`kcc_nontrivial`). -/
theorem ballCharFnKCC_ne_zero {n : ℕ} (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (S.base : Set M))
    (e : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.base : Set M)) :
    ballCharFnKCC hc S a ha e he heS ≠ 0 := by
  intro h0
  have hval := congrArg (fun g : ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M)) =>
    valueKCC g.val a) h0
  rw [ballCharFnKCC_value, ite_eq_left (self_mem_vfBall_finiteValue a he)] at hval
  change (1 : KCC (ext0 (fourierSetting hc S) a)) = valueKCC (0 : IFn (fourierSetting hc S) n) a at hval
  rw [valueKCC_zero_eq] at hval
  have : Nontrivial (KCC (ext0 (fourierSetting hc S) a)) := kcc_nontrivial _
  exact one_ne_zero hval

/-- If an open ball `B = 𝔬(a, v(e))` is disjoint from the support of `f ∈ fn(VFⁿ, KCC)`, then
`f · 𝟙_B = 0`. -/
theorem mulFnKCC_ballCharFnKCC_eq_zero {n : ℕ}
    (f : ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M)))
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (S.base : Set M))
    (e : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.base : Set M))
    (hdisj : Disjoint (vfBall a (finiteValue e he)) (kccSupport hc S f)) :
    mulFnKCC hc S f (ballCharFnKCC hc S a ha e he heS) = 0 := by
  apply Subtype.ext
  apply ifn_ext
  intro x
  rw [mulFnKCC_val, valueKCC_mulIFn, ballCharFnKCC_value]
  change valueKCC f.val x * (if x ∈ vfBall a (finiteValue e he) then 1 else 0) =
    valueKCC (0 : IFn (fourierSetting hc S) n) x
  rw [valueKCC_zero_eq]
  by_cases hx : x ∈ vfBall a (finiteValue e he)
  · have hf0 : valueKCC f.val x = 0 := by
      by_contra hne
      exact Set.disjoint_left.mp hdisj hx hne
    rw [hf0, zero_mul]
  · rw [ite_eq_right hx, mul_zero]

/-- **§3.1, first paragraph (disjoint ball for `fn(VFⁿ, KCC)`)**: for `n ≥ 1` and every
`f ∈ fn(VFⁿ, KCC)`, there is a nonempty open ball `B = 𝔬(a, v(e))` (with centre `a ∈ VF(𝕊)ⁿ` and
radius `v(e)`, `e ∈ VF(𝕊)^×`) disjoint from the support of `f`, and a characteristic function
`g = 𝟙_B ∈ fn(VFⁿ, KCC)` such that:

(i) `g(x) = 1 ∈ KCC_{𝕊⟨x⟩}` on `B` and `g(x) = 0` outside `B`;
(ii) `f g = 0` (for `mulFnKCC`) and `g ≠ 0` (in particular `f g = 0 ≠ g`). -/
theorem fnKCC_exists_disjoint_ball {n : ℕ} (hn : 0 < n)
    (f : ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M))) :
    ∃ (a : Fin n → VF M) (e : VF M) (he : e ≠ 0),
      (∀ i, (a i).val ∈ (S.base : Set M)) ∧ e.val ∈ (S.base : Set M) ∧
      (vfBall a (finiteValue e he)).Nonempty ∧
      Disjoint (vfBall a (finiteValue e he)) (kccSupport hc S f) ∧
      ∃ g : ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M)),
        (∀ x : Fin n → VF M, valueKCC g.val x =
          if x ∈ vfBall a (finiteValue e he) then 1 else 0) ∧
        mulFnKCC hc S f g = 0 ∧ g ≠ 0 := by
  obtain ⟨e, he, heS, hsupp⟩ := fnKCC_bounded_support hc S f
  let a : Fin n → VF M := fun _ => e
  have ha : ∀ i, (a i).val ∈ (S.base : Set M) := fun _ => heS
  have hdisj : Disjoint (vfBall a (finiteValue e he)) (kccSupport hc S f) :=
    (vfBall_const_disjoint_zero hn he).mono_right hsupp
  refine ⟨a, e, he, ha, heS, ⟨a, self_mem_vfBall_finiteValue a he⟩, hdisj,
    ballCharFnKCC hc S a ha e he heS,
    ballCharFnKCC_value hc S a ha e he heS,
    mulFnKCC_ballCharFnKCC_eq_zero hc S f a ha e he heS hdisj,
    ballCharFnKCC_ne_zero hc S a ha e he heS⟩

/-- **§3.1, first paragraph (`fn(VFⁿ, KCC)` has no unit, left form)**: for `n ≥ 1`, there is no
`e ∈ fn(VFⁿ, KCC)` with `e f = f` for all `f ∈ fn(VFⁿ, KCC)` (for the pointwise product
`mulFnKCC`). -/
theorem fnKCC_no_left_unit {n : ℕ} (hn : 0 < n) :
    ¬ ∃ e : ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M)),
      ∀ f, mulFnKCC hc S e f = f := by
  rintro ⟨e, he⟩
  obtain ⟨_, _, _, _, _, _, _, g, _, heg, hgne⟩ := fnKCC_exists_disjoint_ball hc S hn e
  exact hgne ((he g).symm.trans heg)

/-- **§3.1, first paragraph (`fn(VFⁿ, KCC)` has no unit, right form)**: for `n ≥ 1`, there is no
`e ∈ fn(VFⁿ, KCC)` with `f e = f` for all `f ∈ fn(VFⁿ, KCC)` (for the pointwise product
`mulFnKCC`). -/
theorem fnKCC_no_right_unit {n : ℕ} (hn : 0 < n) :
    ¬ ∃ e : ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M)),
      ∀ f, mulFnKCC hc S f e = f := by
  rintro ⟨e, he⟩
  exact fnKCC_no_left_unit hc S hn ⟨e, fun f => (mulFnKCC_comm hc S e f).trans (he f)⟩

/-- **§3.1, first paragraph (`fn(VFⁿ, KCC)` admits no compatible `One`)**: for `n ≥ 1`, there is
no `One` structure on `fn(VFⁿ, KCC)` whose `1` acts as a left identity for `mulFnKCC`. -/
theorem fnKCC_no_one {n : ℕ} (hn : 0 < n) :
    ¬ ∃ o : One (ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M))),
      ∀ f, mulFnKCC hc S o.one f = f := by
  rintro ⟨o, ho⟩
  exact fnKCC_no_left_unit hc S hn ⟨o.one, ho⟩

/-- **§3.1, first paragraph (`fn(VFⁿ, KCC)` admits no compatible `MulOneClass`)**: for `n ≥ 1`,
there is no `MulOneClass` structure on `fn(VFⁿ, KCC)` agreeing with the pointwise product
`mulFnKCC`. -/
theorem fnKCC_no_mulOneClass {n : ℕ} (hn : 0 < n) :
    ¬ ∃ m : MulOneClass (ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M))),
      ∀ x y, m.mul x y = mulFnKCC hc S x y := by
  rintro ⟨m, hm⟩
  exact fnKCC_no_left_unit hc S hn ⟨m.one, fun f => (hm m.one f).symm.trans (m.one_mul f)⟩

/-- Equivalently, `IFn (fourierSetting hc S) n` itself has no unit for `mulIFn` when `n ≥ 1`. -/
theorem ifn_no_left_unit {n : ℕ} (hn : 0 < n) :
    ¬ ∃ e : IFn (fourierSetting hc S) n, ∀ f, mulIFn (fourierSetting hc S) n e f = f := by
  rintro ⟨e, he⟩
  exact fnKCC_no_left_unit hc S hn
    ⟨⟨e, mem_ifnAKCC_univ hc S e⟩, fun f => Subtype.ext (he f.val)⟩

/-! ### Bundled statements for `A = VFⁿ` (`n ≥ 1`) and `A = VF` (`n = 1`) -/

/-- **§3.1, first paragraph, bundled for `A = VFⁿ` (`n ≥ 1`)**: for both `fn(VFⁿ, KRC)` and
`fn(VFⁿ, KCC)`:

(i) every function `f` has bounded support (contained in an open ball `𝔬(0, v(e))`, `e ∈ VF(𝕊)^×`);
(ii) for every `f` there is a nonempty open ball `B` disjoint from the support of `f` whose
characteristic function `g = 𝟙_B` satisfies `f g = 0` and `g ≠ 0` (so `f g = 0 ≠ g`);
(iii) the ring has no unit and admits no compatible `MulOneClass`. -/
theorem fn_VFn_no_unit {n : ℕ} (hn : 0 < n) :
    (∀ f : funOnSubring hc S (Set.univ : Set (Fin n → VF M)),
      ∃ (e : VF M) (he : e ≠ 0), e.val ∈ (S.base : Set M) ∧
        krcSupport hc S f ⊆ vfBall 0 (finiteValue e he)) ∧
    (∀ f : funOnSubring hc S (Set.univ : Set (Fin n → VF M)),
      ∃ (a : Fin n → VF M) (e : VF M) (he : e ≠ 0),
        (∀ i, (a i).val ∈ (S.base : Set M)) ∧ e.val ∈ (S.base : Set M) ∧
        (vfBall a (finiteValue e he)).Nonempty ∧
        Disjoint (vfBall a (finiteValue e he)) (krcSupport hc S f) ∧
        ∃ g : funOnSubring hc S (Set.univ : Set (Fin n → VF M)),
          (∀ x : Fin n → VF M, Setting.Fun.value (fourierSetting hc S) g.val x =
            if x ∈ vfBall a (finiteValue e he) then 1 else 0) ∧
          f * g = 0 ∧ g ≠ 0) ∧
    (¬ ∃ e : funOnSubring hc S (Set.univ : Set (Fin n → VF M)), ∀ f, e * f = f) ∧
    (¬ ∃ m : MulOneClass (funOnSubring hc S (Set.univ : Set (Fin n → VF M))),
      ∀ x y, m.mul x y = x * y) ∧
    (∀ f : ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M)),
      ∃ (e : VF M) (he : e ≠ 0), e.val ∈ (S.base : Set M) ∧
        kccSupport hc S f ⊆ vfBall 0 (finiteValue e he)) ∧
    (∀ f : ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M)),
      ∃ (a : Fin n → VF M) (e : VF M) (he : e ≠ 0),
        (∀ i, (a i).val ∈ (S.base : Set M)) ∧ e.val ∈ (S.base : Set M) ∧
        (vfBall a (finiteValue e he)).Nonempty ∧
        Disjoint (vfBall a (finiteValue e he)) (kccSupport hc S f) ∧
        ∃ g : ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M)),
          (∀ x : Fin n → VF M, valueKCC g.val x =
            if x ∈ vfBall a (finiteValue e he) then 1 else 0) ∧
          mulFnKCC hc S f g = 0 ∧ g ≠ 0) ∧
    (¬ ∃ e : ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M)),
      ∀ f, mulFnKCC hc S e f = f) ∧
    (¬ ∃ m : MulOneClass (ifnAKCC (fourierSetting hc S) n (Set.univ : Set (Fin n → VF M))),
      ∀ x y, m.mul x y = mulFnKCC hc S x y) :=
  ⟨fnKRC_bounded_support hc S, fnKRC_exists_disjoint_ball hc S hn,
   fnKRC_no_left_unit hc S hn, fnKRC_no_mulOneClass hc S hn,
   fnKCC_bounded_support hc S, fnKCC_exists_disjoint_ball hc S hn,
   fnKCC_no_left_unit hc S hn, fnKCC_no_mulOneClass hc S hn⟩

/-- **§3.1, first paragraph, for `A = VF` (`n = 1`)**: specialization of `fn_VFn_no_unit` to
`n = 1`, matching the paper's example (`A = VF`). -/
theorem fn_VF_no_unit :
    (∀ f : funOnSubring hc S (Set.univ : Set (Fin 1 → VF M)),
      ∃ (e : VF M) (he : e ≠ 0), e.val ∈ (S.base : Set M) ∧
        krcSupport hc S f ⊆ vfBall 0 (finiteValue e he)) ∧
    (∀ f : funOnSubring hc S (Set.univ : Set (Fin 1 → VF M)),
      ∃ (a : Fin 1 → VF M) (e : VF M) (he : e ≠ 0),
        (∀ i, (a i).val ∈ (S.base : Set M)) ∧ e.val ∈ (S.base : Set M) ∧
        (vfBall a (finiteValue e he)).Nonempty ∧
        Disjoint (vfBall a (finiteValue e he)) (krcSupport hc S f) ∧
        ∃ g : funOnSubring hc S (Set.univ : Set (Fin 1 → VF M)),
          (∀ x : Fin 1 → VF M, Setting.Fun.value (fourierSetting hc S) g.val x =
            if x ∈ vfBall a (finiteValue e he) then 1 else 0) ∧
          f * g = 0 ∧ g ≠ 0) ∧
    (¬ ∃ e : funOnSubring hc S (Set.univ : Set (Fin 1 → VF M)), ∀ f, e * f = f) ∧
    (¬ ∃ m : MulOneClass (funOnSubring hc S (Set.univ : Set (Fin 1 → VF M))),
      ∀ x y, m.mul x y = x * y) ∧
    (∀ f : ifnAKCC (fourierSetting hc S) 1 (Set.univ : Set (Fin 1 → VF M)),
      ∃ (e : VF M) (he : e ≠ 0), e.val ∈ (S.base : Set M) ∧
        kccSupport hc S f ⊆ vfBall 0 (finiteValue e he)) ∧
    (∀ f : ifnAKCC (fourierSetting hc S) 1 (Set.univ : Set (Fin 1 → VF M)),
      ∃ (a : Fin 1 → VF M) (e : VF M) (he : e ≠ 0),
        (∀ i, (a i).val ∈ (S.base : Set M)) ∧ e.val ∈ (S.base : Set M) ∧
        (vfBall a (finiteValue e he)).Nonempty ∧
        Disjoint (vfBall a (finiteValue e he)) (kccSupport hc S f) ∧
        ∃ g : ifnAKCC (fourierSetting hc S) 1 (Set.univ : Set (Fin 1 → VF M)),
          (∀ x : Fin 1 → VF M, valueKCC g.val x =
            if x ∈ vfBall a (finiteValue e he) then 1 else 0) ∧
          mulFnKCC hc S f g = 0 ∧ g ≠ 0) ∧
    (¬ ∃ e : ifnAKCC (fourierSetting hc S) 1 (Set.univ : Set (Fin 1 → VF M)),
      ∀ f, mulFnKCC hc S e f = f) ∧
    (¬ ∃ m : MulOneClass (ifnAKCC (fourierSetting hc S) 1 (Set.univ : Set (Fin 1 → VF M))),
      ∀ x y, m.mul x y = mulFnKCC hc S x y) :=
  fn_VFn_no_unit hc S Nat.one_pos

end NoUnit

end SpecializingHK.PaperIII.Section3
