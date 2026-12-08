import SpecializingHK.PaperI.Section2.GammaStructure
import Mathlib.Basic.Real.Basic

/-!
# Realizations of parameter-free normal forms in ordered abelian groups, `ℚ`, and `ℝ`

The paper, after Fact 2.14:
> A subset of `Γ^m` that is definable without parameters in `(Γ, +, <)` is a finite union of sets
> defined by finitely many homogeneous linear equations and strict inequalities with integer
> coefficients. The same formulas define a subset of `ℚ^m` and of `ℝ^m`, which we denote by the
> same letter.

`GammaStructure.lean` defines the normal-form data (`GammaHomogeneousAtom`,
`GammaHomogeneousSystem`) and proves `halfspaceBoolean_one_normalForm` and
`gamma_normalForm_parameterFree`. This file:

1. Interprets a normal form `nf : GammaNormalForm m` (`= List (GammaHomogeneousSystem m)`) in any
   linearly ordered additive commutative group `G` as a subset `nf.eval G ⊆ Fin m → G`, matching the
   multiplicative `Γ`-interpretation `nf.evalGamma` of `GammaStructure.lean` via `Additive (Γ M)`.
2. Proves well-definedness (in fact full transfer of equality and inclusion) between any two
   nontrivial linearly ordered additive commutative groups `G` and `H` — in particular between `Γ`,
   `ℚ`, and `ℝ` — via Fourier–Motzkin elimination for single systems and Boolean closure of normal
   forms.
3. Defines the rational power map `q ↦ γ ^ q` (`gammaRatPow γ`, written `q • γ` in the paper's
   additive notation) for `γ ∈ Γ`, proves it is a strictly order-preserving group homomorphism for
   `1 < γ`, and shows `nf.eval ℚ` is the preimage of `nf.evalGamma` under `q ↦ gammaRatPow γ q`.
4. For a parameter-free definable subset `X ⊆ Γ^m`, defines `X_G ⊆ G^m` (`parameterFreeSetIn G`),
   `X_ℚ ⊆ ℚ^m` (`parameterFreeSetRat`), and `X_ℝ ⊆ ℝ^m` (`parameterFreeSetReal`) (as well as the
   corresponding `HalfspaceBoolean ({1})` versions), and establishes normal-form independence and
   the preimage characterization of `X_ℚ`.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open scoped BigOperators

namespace SpecializingHK.PaperI.Section2

/-! ## Normal-form interpretations in linearly ordered additive commutative groups -/

/-- A homogeneous normal form on `m` variables: a finite disjunction (list) of finite systems
(lists) of homogeneous integer linear equations and strict inequalities, matching the data of
`halfspaceBoolean_one_normalForm`. -/
abbrev GammaNormalForm (m : ℕ) := List (GammaHomogeneousSystem m)

/-- Satisfaction of a homogeneous integer linear atom (`∑ c_i x_i = 0` or `0 < ∑ c_i x_i`) in a
linearly ordered additive commutative group `G`. -/
def GammaHomogeneousAtom.HoldsIn {G : Type*} [AddCommGroup G] [LinearOrder G] {m : ℕ}
    (x : Fin m → G) : GammaHomogeneousAtom m → Prop
  | .eqOne a => (∑ i, a i • x i) = 0
  | .oneLt a => 0 < ∑ i, a i • x i

/-- Satisfaction of a finite conjunction of homogeneous atoms in `G^m`. -/
def GammaHomogeneousSystem.HoldsIn {G : Type*} [AddCommGroup G] [LinearOrder G] {m : ℕ}
    (x : Fin m → G) (s : GammaHomogeneousSystem m) : Prop :=
  ∀ a ∈ s, a.HoldsIn x

/-- The subset of `G^m` defined by a homogeneous normal form (a finite union of solution sets of
finite systems of homogeneous integer linear equations and strict inequalities). -/
def GammaNormalForm.eval (G : Type*) [AddCommGroup G] [LinearOrder G] {m : ℕ}
    (nf : GammaNormalForm m) : Set (Fin m → G) :=
  {x | ∃ s ∈ nf, s.HoldsIn x}

/-- The subset of `Γ^m` defined by a homogeneous normal form, in the multiplicative notation of
`GammaStructure.lean` (`halfspaceBoolean_one_normalForm`). -/
def GammaNormalForm.evalGamma {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {m : ℕ}
    (nf : GammaNormalForm m) : Set (Fin m → Γ M) :=
  {z | ∃ s ∈ nf, GammaHomogeneousSystem.Holds z s}

section AdditiveBridge

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem ofMul_prod {ι : Type*} (s : Finset ι) (f : ι → Γ M) :
    Additive.ofMul (∏ i ∈ s, f i) = ∑ i ∈ s, Additive.ofMul (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ofMul_mul, ih]

private theorem ofMul_prod_zpow {m : ℕ} (a : Fin m → ℤ) (z : Fin m → Γ M) :
    Additive.ofMul (∏ i, z i ^ a i) = ∑ i, a i • Additive.ofMul (z i) := by
  rw [ofMul_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ofMul_zpow (a i) (z i)

/-- The multiplicative atom satisfaction in `Γ M` coincides with additive satisfaction in
`Additive (Γ M)`. -/
theorem GammaHomogeneousAtom.holds_iff_holdsIn_additive {m : ℕ} (z : Fin m → Γ M)
    (a : GammaHomogeneousAtom m) :
    a.Holds z ↔ a.HoldsIn (fun i => Additive.ofMul (z i)) := by
  cases a with
  | eqOne c =>
    simp only [GammaHomogeneousAtom.Holds, GammaHomogeneousAtom.HoldsIn, ← ofMul_prod_zpow]
    exact ⟨fun h => by rw [h]; rfl, fun h => Additive.ofMul.injective h⟩
  | oneLt c =>
    simp only [GammaHomogeneousAtom.Holds, GammaHomogeneousAtom.HoldsIn, ← ofMul_prod_zpow]
    exact Additive.ofMul_lt.symm

/-- The multiplicative system satisfaction in `Γ M` coincides with additive satisfaction in
`Additive (Γ M)`. -/
theorem GammaHomogeneousSystem.holds_iff_holdsIn_additive {m : ℕ} (z : Fin m → Γ M)
    (s : GammaHomogeneousSystem m) :
    s.Holds z ↔ s.HoldsIn (fun i => Additive.ofMul (z i)) :=
  forall₂_congr fun a _ => a.holds_iff_holdsIn_additive z

/-- Membership in `nf.evalGamma` coincides with membership in `nf.eval (Additive (Γ M))`. -/
theorem GammaNormalForm.mem_evalGamma_iff_additive {m : ℕ} (nf : GammaNormalForm m)
    (z : Fin m → Γ M) :
    z ∈ nf.evalGamma ↔ (fun i => Additive.ofMul (z i)) ∈ nf.eval (Additive (Γ M)) :=
  exists_congr fun s => and_congr_right fun _ =>
    GammaHomogeneousSystem.holds_iff_holdsIn_additive z s

/-- Two normal forms define the same subset of `Γ^m` iff they define the same subset of
`(Additive (Γ M))^m`. -/
theorem GammaNormalForm.evalGamma_eq_iff_eval_additive {m : ℕ} (nf₁ nf₂ : GammaNormalForm m) :
    nf₁.evalGamma (M := M) = nf₂.evalGamma (M := M) ↔
      nf₁.eval (Additive (Γ M)) = nf₂.eval (Additive (Γ M)) := by
  constructor
  · intro h
    ext x
    have hx : (fun i => Additive.toMul (x i)) ∈ nf₁.evalGamma ↔
        (fun i => Additive.toMul (x i)) ∈ nf₂.evalGamma := by rw [h]
    simpa only [GammaNormalForm.mem_evalGamma_iff_additive, ofMul_toMul] using hx
  · intro h
    ext z
    rw [GammaNormalForm.mem_evalGamma_iff_additive, GammaNormalForm.mem_evalGamma_iff_additive, h]

end AdditiveBridge

/-! ## Functoriality under strictly order-preserving homomorphisms and rational powers -/

section OrderHom

/-- A strictly order-preserving additive group homomorphism preserves and reflects homogeneous
atoms. -/
theorem GammaHomogeneousAtom.holdsIn_comp_addMonoidHom
    {G H : Type*} [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
    (φ : G →+ H) (hφ : StrictMono φ) {m : ℕ} (x : Fin m → G) (a : GammaHomogeneousAtom m) :
    a.HoldsIn (φ ∘ x) ↔ a.HoldsIn x := by
  cases a with
  | eqOne c =>
    have hsum : (∑ i, c i • φ (x i)) = φ (∑ i, c i • x i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_zsmul φ (c i) (x i)).symm
    simp only [GammaHomogeneousAtom.HoldsIn, Function.comp_apply, hsum]
    rw [← map_zero φ]
    exact hφ.injective.eq_iff
  | oneLt c =>
    have hsum : (∑ i, c i • φ (x i)) = φ (∑ i, c i • x i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_zsmul φ (c i) (x i)).symm
    simp only [GammaHomogeneousAtom.HoldsIn, Function.comp_apply, hsum]
    rw [← map_zero φ]
    exact hφ.lt_iff_lt

/-- A strictly order-preserving additive group homomorphism preserves and reflects homogeneous
systems. -/
theorem GammaHomogeneousSystem.holdsIn_comp_addMonoidHom
    {G H : Type*} [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
    (φ : G →+ H) (hφ : StrictMono φ) {m : ℕ} (x : Fin m → G) (s : GammaHomogeneousSystem m) :
    s.HoldsIn (φ ∘ x) ↔ s.HoldsIn x :=
  forall₂_congr fun a _ => a.holdsIn_comp_addMonoidHom φ hφ x

/-- For a strictly order-preserving additive group homomorphism `φ : G →+ H`, `nf.eval G` is the
preimage of `nf.eval H` under coordinatewise application of `φ`. -/
theorem GammaNormalForm.eval_eq_preimage_addMonoidHom
    {G H : Type*} [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
    (φ : G →+ H) (hφ : StrictMono φ) {m : ℕ} (nf : GammaNormalForm m) :
    nf.eval G = (fun x : Fin m → G => φ ∘ x) ⁻¹' nf.eval H := by
  ext x
  exact (exists_congr fun s => and_congr_right fun _ =>
    GammaHomogeneousSystem.holdsIn_comp_addMonoidHom φ hφ x s).symm

end OrderHom

section OrderedGroupSmul

private theorem nsmul_pos_of_pos {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n : ℕ} (hn : 0 < n) {g : G} (hg : 0 < g) : 0 < n • g := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero => simpa using hg
    | succ k =>
      rw [succ_nsmul]
      exact add_pos (ih (Nat.succ_pos k)) hg

private theorem nsmul_nonneg_of_nonneg {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (n : ℕ) {g : G} (hg : 0 ≤ g) : 0 ≤ n • g := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul]; exact add_nonneg ih hg

private theorem nsmul_pos_iff {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {n : ℕ} (hn : 0 < n) {g : G} : 0 < n • g ↔ 0 < g := by
  constructor
  · intro h
    by_contra hle
    have hmul : 0 ≤ n • (-g) := nsmul_nonneg_of_nonneg n (neg_nonneg.mpr (not_lt.mp hle))
    rw [smul_neg, neg_nonneg] at hmul
    exact (not_le_of_gt h) hmul
  · exact nsmul_pos_of_pos hn

private theorem zsmul_pos_iff {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {c : ℤ} (hc : 0 < c) {g : G} : 0 < c • g ↔ 0 < g := by
  cases c with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast] at hc ⊢
    have hn : 0 < n := Nat.cast_pos.mp hc
    simpa only [natCast_zsmul] using nsmul_pos_iff hn
  | negSucc n => exact absurd hc (not_lt_of_gt (Int.negSucc_lt_zero n))

private theorem zsmul_eq_zero_iff {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {c : ℤ} (hc : 0 < c) {g : G} : c • g = 0 ↔ g = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy g 0 with hlt | rfl | hgt
    · have hpos : 0 < -g := neg_pos.mpr hlt
      have hcp : 0 < c • (-g) := (zsmul_pos_iff hc).mpr hpos
      rw [smul_neg, h, neg_zero] at hcp
      exact absurd hcp (lt_irrefl 0)
    · rfl
    · have hcp : 0 < c • g := (zsmul_pos_iff hc).mpr hgt
      rw [h] at hcp
      exact absurd hcp (lt_irrefl 0)
  · rintro rfl
    exact smul_zero c

private theorem exists_pos_of_nontrivial (G : Type*) [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [Nontrivial G] : ∃ g : G, 0 < g := by
  obtain ⟨a, ha⟩ := exists_ne (0 : G)
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · exact ⟨-a, neg_pos.mpr hlt⟩
  · exact ⟨a, hgt⟩

end OrderedGroupSmul

section RatPow

/-- The rational power `γ ^ q` in a divisible linearly ordered multiplicative group (written
`q • γ` in the paper's additive notation for `Γ`). -/
noncomputable def gammaRatPow {G : Type*} [CommGroup G] [RootableBy G ℕ] (γ : G) (q : ℚ) : G :=
  RootableBy.root (γ ^ q.num) q.den

theorem gammaRatPow_pow_den {G : Type*} [CommGroup G] [RootableBy G ℕ] (γ : G) (q : ℚ) :
    gammaRatPow γ q ^ q.den = γ ^ q.num :=
  RootableBy.root_cancel _ q.den_ne_zero

theorem gammaRatPow_zero {G : Type*} [CommGroup G] [RootableBy G ℕ] (γ : G) :
    gammaRatPow γ 0 = 1 := by
  have h := gammaRatPow_pow_den γ 0
  simpa only [Rat.den_zero, Rat.num_zero, pow_one, zpow_zero] using h

theorem gammaRatPow_one {G : Type*} [CommGroup G] [RootableBy G ℕ] (γ : G) :
    gammaRatPow γ 1 = γ := by
  have h := gammaRatPow_pow_den γ 1
  simpa only [Rat.den_one, Rat.num_one, pow_one, zpow_one] using h

theorem gammaRatPow_intCast {G : Type*} [CommGroup G] [RootableBy G ℕ] (γ : G) (k : ℤ) :
    gammaRatPow γ k = γ ^ k := by
  have h := gammaRatPow_pow_den γ (k : ℚ)
  simpa only [Rat.den_intCast, Rat.num_intCast, pow_one] using h

theorem gammaRatPow_add {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    [RootableBy G ℕ] (γ : G) (q₁ q₂ : ℚ) :
    gammaRatPow γ (q₁ + q₂) = gammaRatPow γ q₁ * gammaRatPow γ q₂ := by
  let d : ℕ := (q₁ + q₂).den * q₁.den * q₂.den
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (q₁ + q₂).den_ne_zero q₁.den_ne_zero) q₂.den_ne_zero
  apply (pow_left_strictMono hd).injective
  dsimp only
  have hlhs : gammaRatPow γ (q₁ + q₂) ^ d =
      γ ^ ((q₁ + q₂).num * ((q₁.den : ℤ) * (q₂.den : ℤ))) := by
    calc
      gammaRatPow γ (q₁ + q₂) ^ ((q₁ + q₂).den * q₁.den * q₂.den)
          = (gammaRatPow γ (q₁ + q₂) ^ (q₁ + q₂).den) ^ (q₁.den * q₂.den) := by
            rw [mul_assoc, pow_mul]
      _ = (γ ^ (q₁ + q₂).num) ^ (q₁.den * q₂.den) := by rw [gammaRatPow_pow_den]
      _ = γ ^ ((q₁ + q₂).num * ((q₁.den * q₂.den : ℕ) : ℤ)) := by
            rw [← zpow_natCast, ← zpow_mul]
      _ = γ ^ ((q₁ + q₂).num * ((q₁.den : ℤ) * (q₂.den : ℤ))) := by push_cast; rfl
  have hrhs : (gammaRatPow γ q₁ * gammaRatPow γ q₂) ^ d =
      γ ^ ((q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)) * ((q₁ + q₂).den : ℤ)) := by
    rw [mul_pow]
    have h1 : gammaRatPow γ q₁ ^ d =
        γ ^ (q₁.num * (q₂.den : ℤ) * ((q₁ + q₂).den : ℤ)) := by
      have hd1 : d = q₁.den * (q₂.den * (q₁ + q₂).den) := by dsimp [d]; ring
      rw [hd1, pow_mul, gammaRatPow_pow_den, ← zpow_natCast, ← zpow_mul]
      congr 1
      push_cast
      ring
    have h2 : gammaRatPow γ q₂ ^ d =
        γ ^ (q₂.num * (q₁.den : ℤ) * ((q₁ + q₂).den : ℤ)) := by
      have hd2 : d = q₂.den * (q₁.den * (q₁ + q₂).den) := by dsimp [d]; ring
      rw [hd2, pow_mul, gammaRatPow_pow_den, ← zpow_natCast, ← zpow_mul]
      congr 1
      push_cast
      ring
    rw [h1, h2, ← zpow_add]
    congr 1
    ring
  rw [hlhs, hrhs]
  congr 1
  apply Int.cast_injective (α := ℚ)
  have hq : ((q₁ + q₂).num : ℚ) / ((q₁ + q₂).den : ℚ) =
      (q₁.num : ℚ) / (q₁.den : ℚ) + (q₂.num : ℚ) / (q₂.den : ℚ) := by
    rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
  have hd0 : ((q₁ + q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ + q₂).den_ne_zero
  have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_ne_zero
  have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_ne_zero
  push_cast
  field_simp at hq
  linarith

theorem gammaRatPow_strictMono {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    [RootableBy G ℕ] {γ : G} (hγ : 1 < γ) : StrictMono (gammaRatPow γ) := by
  intro q₁ q₂ hlt
  let d : ℕ := q₁.den * q₂.den
  have hd : d ≠ 0 := mul_ne_zero q₁.den_ne_zero q₂.den_ne_zero
  refine (pow_left_strictMono hd).lt_iff_lt.mp ?_
  have h1 : gammaRatPow γ q₁ ^ d = γ ^ (q₁.num * (q₂.den : ℤ)) := by
    rw [show d = q₁.den * q₂.den from rfl, pow_mul, gammaRatPow_pow_den, ← zpow_natCast, ← zpow_mul]
  have h2 : gammaRatPow γ q₂ ^ d = γ ^ (q₂.num * (q₁.den : ℤ)) := by
    rw [show d = q₂.den * q₁.den from mul_comm _ _, pow_mul, gammaRatPow_pow_den, ← zpow_natCast,
      ← zpow_mul]
  rw [h1, h2]
  have hexp : q₁.num * (q₂.den : ℤ) < q₂.num * (q₁.den : ℤ) := by
    apply Int.cast_lt (R := ℚ).mp
    have hq : (q₁.num : ℚ) / (q₁.den : ℚ) < (q₂.num : ℚ) / (q₂.den : ℚ) := by
      rwa [Rat.num_div_den, Rat.num_div_den]
    have hd1 : (0 : ℚ) < (q₁.den : ℚ) := Nat.cast_pos.mpr q₁.pos
    have hd2 : (0 : ℚ) < (q₂.den : ℚ) := Nat.cast_pos.mpr q₂.pos
    rw [div_lt_div_iff₀ hd1 hd2] at hq
    simpa only [Int.cast_mul, Int.cast_natCast] using hq
  have hpos : (0 : ℤ) < q₂.num * (q₁.den : ℤ) - q₁.num * (q₂.den : ℤ) := sub_pos.mpr hexp
  have hdiff : (1 : G) < γ ^ (q₂.num * (q₁.den : ℤ) - q₁.num * (q₂.den : ℤ)) := by
    have hadd : (0 : Additive G) <
        (q₂.num * (q₁.den : ℤ) - q₁.num * (q₂.den : ℤ)) • Additive.ofMul γ :=
      (zsmul_pos_iff hpos).mpr (Additive.ofMul_lt.mpr hγ)
    rw [← ofMul_zpow] at hadd
    exact Additive.ofMul_lt.mp hadd
  rw [zpow_sub] at hdiff
  have hmul := mul_lt_mul_right hdiff (γ ^ (q₁.num * (q₂.den : ℤ)))
  simpa [mul_left_comm] using hmul

theorem gammaRatPow_injective {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    [RootableBy G ℕ] {γ : G} (hγ : 1 < γ) : Function.Injective (gammaRatPow γ) :=
  (gammaRatPow_strictMono hγ).injective

/-- The rational scaling map `q ↦ q • γ` viewed as an additive group homomorphism
`ℚ →+ Additive G`. -/
noncomputable def gammaRatPowAddHom {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    [RootableBy G ℕ] (γ : G) : ℚ →+ Additive G where
  toFun q := Additive.ofMul (gammaRatPow γ q)
  map_zero' := by rw [gammaRatPow_zero]; rfl
  map_add' q₁ q₂ := by rw [gammaRatPow_add, ofMul_mul]

theorem gammaRatPowAddHom_strictMono {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    [RootableBy G ℕ] {γ : G} (hγ : 1 < γ) : StrictMono (gammaRatPowAddHom γ) :=
  fun _ _ h => Additive.ofMul_lt.mpr (gammaRatPow_strictMono hγ h)

/-- For any `γ ∈ Γ` with `1 < γ` (i.e. `γ > 0` in additive notation), the `ℚ`-set defined by a
normal form is the preimage of its `Γ`-set under `q ↦ gammaRatPow γ q`. -/
theorem GammaNormalForm.eval_rat_eq_preimage_evalGamma {M : Type} [LRV.Structure M]
    [M ⊨ Axioms.ACVF] {m : ℕ} (nf : GammaNormalForm m) {γ : Γ M} (hγ : 1 < γ) :
    nf.eval ℚ = (fun (q : Fin m → ℚ) i => gammaRatPow γ (q i)) ⁻¹' nf.evalGamma (M := M) := by
  ext q
  rw [Set.mem_preimage, GammaNormalForm.mem_evalGamma_iff_additive]
  have h := nf.eval_eq_preimage_addMonoidHom (gammaRatPowAddHom γ) (gammaRatPowAddHom_strictMono hγ)
  have hq : q ∈ nf.eval ℚ ↔ q ∈ (fun x : Fin m → ℚ => gammaRatPowAddHom γ ∘ x) ⁻¹'
      nf.eval (Additive (Γ M)) := by rw [← h]
  exact hq

/-- For any linearly ordered `ℚ`-vector space `G` and any `g > 0`, `nf.eval ℚ` is the preimage of
`nf.eval G` under `q ↦ q • g`. -/
theorem GammaNormalForm.eval_rat_eq_preimage_smul {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [Module ℚ G] {m : ℕ} (nf : GammaNormalForm m) {g : G} (hg : 0 < g) :
    nf.eval ℚ = (fun (q : Fin m → ℚ) i => q i • g) ⁻¹' nf.eval G := by
  let φ : ℚ →+ G :=
    { toFun := fun q => q • g
      map_zero' := zero_smul ℚ g
      map_add' := fun q₁ q₂ => add_smul q₁ q₂ g }
  have hφ : StrictMono φ := by
    intro q₁ q₂ hlt
    change q₁ • g < q₂ • g
    rw [← sub_pos, ← sub_smul]
    set q : ℚ := q₂ - q₁
    have hq : 0 < q := sub_pos.mpr hlt
    have hnum : (0 : ℤ) < q.num := Rat.num_pos.mpr hq
    have hmul : q.den • (q • g) = q.num • g := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1
      have := Rat.mul_den_eq_num q
      linarith
    have hpos : 0 < q.den • (q • g) := by
      rw [hmul]
      exact (zsmul_pos_iff hnum).mpr hg
    exact (nsmul_pos_iff q.pos).mp hpos
  exact nf.eval_eq_preimage_addMonoidHom φ hφ

/-- `nf.eval ℚ` is the preimage of `nf.eval ℝ` under the inclusion `ℚ^m ↪ ℝ^m`. -/
theorem GammaNormalForm.eval_rat_eq_preimage_real {m : ℕ} (nf : GammaNormalForm m) :
    nf.eval ℚ = (fun (q : Fin m → ℚ) i => (q i : ℝ)) ⁻¹' nf.eval ℝ := by
  simpa only [Rat.smul_def, mul_one] using nf.eval_rat_eq_preimage_smul (G := ℝ) zero_lt_one

end RatPow

/-! ## Boolean operations on normal forms -/

section BooleanOps

/-- Intersection of two normal forms (distributing conjunction over disjunction). -/
def GammaNormalForm.inter {m : ℕ} (A B : GammaNormalForm m) : GammaNormalForm m :=
  A.flatMap (fun a => B.map (fun b => a ++ b))

/-- Union of two normal forms. -/
def GammaNormalForm.union {m : ℕ} (A B : GammaNormalForm m) : GammaNormalForm m :=
  A ++ B

/-- Negation of a single homogeneous atom as a normal form:
`¬(L = 0) ↔ L > 0 ∨ -L > 0`, `¬(L > 0) ↔ L = 0 ∨ -L > 0`. -/
def GammaHomogeneousAtom.neg {m : ℕ} : GammaHomogeneousAtom m → GammaNormalForm m
  | .eqOne a => [ [.oneLt a], [.oneLt (fun i => -a i)] ]
  | .oneLt a => [ [.eqOne a], [.oneLt (fun i => -a i)] ]

/-- Complement of a normal form. -/
def GammaNormalForm.compl {m : ℕ} : GammaNormalForm m → GammaNormalForm m
  | [] => [ [] ]
  | a :: A => GammaNormalForm.inter (a.flatMap GammaHomogeneousAtom.neg) (GammaNormalForm.compl A)

/-- Set difference of two normal forms. -/
def GammaNormalForm.sdiff {m : ℕ} (A B : GammaNormalForm m) : GammaNormalForm m :=
  GammaNormalForm.inter A (GammaNormalForm.compl B)

/-- Symmetric difference of two normal forms. -/
def GammaNormalForm.symmDiff {m : ℕ} (A B : GammaNormalForm m) : GammaNormalForm m :=
  GammaNormalForm.union (GammaNormalForm.sdiff A B) (GammaNormalForm.sdiff B A)

theorem GammaNormalForm.eval_union {G : Type*} [AddCommGroup G] [LinearOrder G] {m : ℕ}
    (A B : GammaNormalForm m) :
    (GammaNormalForm.union A B).eval G = A.eval G ∪ B.eval G := by
  ext x
  simp only [GammaNormalForm.union, GammaNormalForm.eval, Set.mem_ofPred_eq, Set.mem_union,
    List.mem_append]
  constructor
  · rintro ⟨s, hs | hs, hx⟩
    · exact Or.inl ⟨s, hs, hx⟩
    · exact Or.inr ⟨s, hs, hx⟩
  · rintro (⟨s, hs, hx⟩ | ⟨s, hs, hx⟩)
    · exact ⟨s, Or.inl hs, hx⟩
    · exact ⟨s, Or.inr hs, hx⟩

theorem GammaNormalForm.eval_inter {G : Type*} [AddCommGroup G] [LinearOrder G] {m : ℕ}
    (A B : GammaNormalForm m) :
    (GammaNormalForm.inter A B).eval G = A.eval G ∩ B.eval G := by
  ext x
  simp only [GammaNormalForm.inter, GammaNormalForm.eval, Set.mem_ofPred_eq, Set.mem_inter_iff,
    List.mem_flatMap, List.mem_map, GammaHomogeneousSystem.HoldsIn]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩
    exact ⟨⟨a, ha, fun t ht => h t (List.mem_append_left _ ht)⟩,
      ⟨b, hb, fun t ht => h t (List.mem_append_right _ ht)⟩⟩
  · rintro ⟨⟨a, ha, happ⟩, ⟨b, hb, hbpp⟩⟩
    exact ⟨a ++ b, ⟨a, ha, b, hb, rfl⟩,
      fun t ht => (List.mem_append.mp ht).elim (happ t) (hbpp t)⟩

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

theorem GammaHomogeneousAtom.mem_eval_neg_iff {m : ℕ} (a : GammaHomogeneousAtom m)
    (x : Fin m → G) :
    x ∈ a.neg.eval G ↔ ¬ a.HoldsIn x := by
  cases a with
  | eqOne c =>
    have hneg : (∑ i, (-c i) • x i) = -(∑ i, c i • x i) := by
      simp [neg_smul, Finset.sum_neg_distrib]
    simp only [GammaHomogeneousAtom.neg, GammaNormalForm.eval, Set.mem_ofPred_eq,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      GammaHomogeneousSystem.HoldsIn, forall_eq, GammaHomogeneousAtom.HoldsIn, hneg, neg_pos]
    exact ⟨fun h heq => by rw [heq] at h; exact h.elim (lt_irrefl 0) (lt_irrefl 0),
      fun hne => (lt_or_gt_of_ne hne).symm⟩
  | oneLt c =>
    have hneg : (∑ i, (-c i) • x i) = -(∑ i, c i • x i) := by
      simp [neg_smul, Finset.sum_neg_distrib]
    simp only [GammaHomogeneousAtom.neg, GammaNormalForm.eval, Set.mem_ofPred_eq,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      GammaHomogeneousSystem.HoldsIn, forall_eq, GammaHomogeneousAtom.HoldsIn,
      hneg, neg_pos, not_lt, le_iff_eq_or_lt]

theorem GammaNormalForm.eval_compl {m : ℕ} (A : GammaNormalForm m) :
    (GammaNormalForm.compl A).eval G = (A.eval G)ᶜ := by
  induction A with
  | nil =>
    ext x
    simp [GammaNormalForm.compl, GammaNormalForm.eval, GammaHomogeneousSystem.HoldsIn]
  | cons a A ih =>
    ext x
    simp only [GammaNormalForm.compl, GammaNormalForm.eval_inter, ih, Set.mem_inter_iff,
      Set.mem_compl_iff]
    have hC : x ∈ GammaNormalForm.eval G (a.flatMap GammaHomogeneousAtom.neg) ↔ ¬ a.HoldsIn x := by
      simp only [GammaNormalForm.eval, Set.mem_ofPred_eq, List.mem_flatMap,
        GammaHomogeneousSystem.HoldsIn, not_forall]
      constructor
      · rintro ⟨s, ⟨t, ht, hs⟩, hx⟩
        exact ⟨t, ht, (t.mem_eval_neg_iff x).mp ⟨s, hs, hx⟩⟩
      · rintro ⟨t, ht, h⟩
        obtain ⟨s, hs, hx⟩ := (t.mem_eval_neg_iff x).mpr h
        exact ⟨s, ⟨t, ht, hs⟩, hx⟩
    rw [hC]
    simp only [GammaNormalForm.eval, Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, not_or]

theorem GammaNormalForm.eval_sdiff {m : ℕ} (A B : GammaNormalForm m) :
    (GammaNormalForm.sdiff A B).eval G = A.eval G \ B.eval G := by
  simp [GammaNormalForm.sdiff, GammaNormalForm.eval_inter, GammaNormalForm.eval_compl,
    Set.sdiff_eq]

theorem GammaNormalForm.eval_symmDiff {m : ℕ} (A B : GammaNormalForm m) :
    (GammaNormalForm.symmDiff A B).eval G = _root_.symmDiff (A.eval G) (B.eval G) := by
  simp [GammaNormalForm.symmDiff, GammaNormalForm.eval_union, GammaNormalForm.eval_sdiff,
    symmDiff_def]

end BooleanOps

/-! ## Fourier–Motzkin satisfiability transfer across nontrivial ordered abelian groups -/

section Transfer

private theorem exists_between_lists (L U : List ℚ) (hLU : ∀ l ∈ L, ∀ u ∈ U, l < u) :
    ∃ y : ℚ, (∀ l ∈ L, l < y) ∧ (∀ u ∈ U, y < u) := by
  classical
  by_cases hL : L.toFinset.Nonempty
  · by_cases hU : U.toFinset.Nonempty
    · let lmax := L.toFinset.max' hL
      let umin := U.toFinset.min' hU
      have hlmax : lmax ∈ L := List.mem_toFinset.mp (Finset.max'_mem _ hL)
      have humin : umin ∈ U := List.mem_toFinset.mp (Finset.min'_mem _ hU)
      obtain ⟨y, hly, hyu⟩ := exists_between (hLU lmax hlmax umin humin)
      refine ⟨y, fun l hl => ?_, fun u hu => ?_⟩
      · exact (Finset.le_max' L.toFinset l (List.mem_toFinset.mpr hl)).trans_lt hly
      · exact hyu.trans_le (Finset.min'_le U.toFinset u (List.mem_toFinset.mpr hu))
    · let lmax := L.toFinset.max' hL
      obtain ⟨y, hly⟩ := exists_gt lmax
      refine ⟨y, fun l hl => ?_, fun u hu => (hU ⟨u, List.mem_toFinset.mpr hu⟩).elim⟩
      exact (Finset.le_max' L.toFinset l (List.mem_toFinset.mpr hl)).trans_lt hly
  · by_cases hU : U.toFinset.Nonempty
    · let umin := U.toFinset.min' hU
      obtain ⟨y, hyu⟩ := exists_lt umin
      refine ⟨y, fun l hl => (hL ⟨l, List.mem_toFinset.mpr hl⟩).elim, fun u hu => ?_⟩
      exact hyu.trans_le (Finset.min'_le U.toFinset u (List.mem_toFinset.mpr hu))
    · exact ⟨0, fun l hl => (hL ⟨l, List.mem_toFinset.mpr hl⟩).elim,
        fun u hu => (hU ⟨u, List.mem_toFinset.mpr hu⟩).elim⟩

private theorem linear_elim_identity {K : Type*} [AddCommGroup K] {m : ℕ}
    (a e : Fin (m + 1) → ℤ) (z : Fin (m + 1) → K) :
    (∑ i : Fin m, (e (Fin.last m) * a i.castSucc - a (Fin.last m) * e i.castSucc) • z i.castSucc) =
      e (Fin.last m) • (∑ i, a i • z i) - a (Fin.last m) • (∑ i, e i • z i) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, smul_add, smul_add, Finset.smul_sum,
    Finset.smul_sum]
  have hcancel :
      e (Fin.last m) • (a (Fin.last m) • z (Fin.last m)) =
        a (Fin.last m) • (e (Fin.last m) • z (Fin.last m)) := by
    rw [smul_smul, smul_smul, mul_comm]
  rw [hcancel, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_smul, mul_smul, mul_smul]

private theorem linear_pair_identity {K : Type*} [AddCommGroup K] {m : ℕ}
    (a b : Fin (m + 1) → ℤ) (z : Fin (m + 1) → K) :
    (∑ i : Fin m, ((-b (Fin.last m)) * a i.castSucc + a (Fin.last m) * b i.castSucc) • z i.castSucc) =
      (-b (Fin.last m)) • (∑ i, a i • z i) + a (Fin.last m) • (∑ i, b i • z i) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, smul_add, smul_add, Finset.smul_sum,
    Finset.smul_sum]
  have hcancel :
      (-b (Fin.last m)) • (a (Fin.last m) • z (Fin.last m)) +
        a (Fin.last m) • (b (Fin.last m) • z (Fin.last m)) = 0 := by
    rw [smul_smul, smul_smul, ← add_smul]
    have : (-b (Fin.last m)) * a (Fin.last m) + a (Fin.last m) * b (Fin.last m) = 0 := by ring
    rw [this, zero_smul]
  calc
    (∑ i : Fin m, ((-b (Fin.last m)) * a i.castSucc + a (Fin.last m) * b i.castSucc) • z i.castSucc)
        = (∑ i : Fin m, (-b (Fin.last m)) • (a i.castSucc • z i.castSucc)) +
            (∑ i : Fin m, a (Fin.last m) • (b i.castSucc • z i.castSucc)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [add_smul, mul_smul, mul_smul]
    _ = ((∑ i : Fin m, (-b (Fin.last m)) • (a i.castSucc • z i.castSucc)) +
            (∑ i : Fin m, a (Fin.last m) • (b i.castSucc • z i.castSucc))) +
          ((-b (Fin.last m)) • (a (Fin.last m) • z (Fin.last m)) +
            a (Fin.last m) • (b (Fin.last m) • z (Fin.last m))) := by
          rw [hcancel, add_zero]
    _ = ((∑ i : Fin m, (-b (Fin.last m)) • (a i.castSucc • z i.castSucc)) +
            (-b (Fin.last m)) • (a (Fin.last m) • z (Fin.last m))) +
          ((∑ i : Fin m, a (Fin.last m) • (b i.castSucc • z i.castSucc)) +
            a (Fin.last m) • (b (Fin.last m) • z (Fin.last m))) := by
          abel

private def elimAtomByEq {m : ℕ} (e : Fin (m + 1) → ℤ) :
    GammaHomogeneousAtom (m + 1) → GammaHomogeneousAtom m
  | .eqOne a => .eqOne (fun i => e (Fin.last m) * a i.castSucc - a (Fin.last m) * e i.castSucc)
  | .oneLt a => .oneLt (fun i => e (Fin.last m) * a i.castSucc - a (Fin.last m) * e i.castSucc)

private theorem elimAtomByEq_holdsIn_iff {K : Type*} [AddCommGroup K] [LinearOrder K]
    [IsOrderedAddMonoid K] {m : ℕ} (e : Fin (m + 1) → ℤ) (he_pos : 0 < e (Fin.last m))
    (z : Fin (m + 1) → K) (he_zero : (∑ i, e i • z i) = 0) (t : GammaHomogeneousAtom (m + 1)) :
    (elimAtomByEq e t).HoldsIn (Fin.init z) ↔ t.HoldsIn z := by
  cases t with
  | eqOne a =>
    simp only [elimAtomByEq, GammaHomogeneousAtom.HoldsIn, Fin.init]
    rw [linear_elim_identity a e z, he_zero, smul_zero, sub_zero]
    exact zsmul_eq_zero_iff he_pos
  | oneLt a =>
    simp only [elimAtomByEq, GammaHomogeneousAtom.HoldsIn, Fin.init]
    rw [linear_elim_identity a e z, he_zero, smul_zero, sub_zero]
    exact zsmul_pos_iff he_pos

/-- **Fourier–Motzkin rational-point theorem**: if a finite system of homogeneous integer linear
equations and strict inequalities has a solution in some linearly ordered additive commutative
group `G` (in particular, in `ℝ` or `Γ`), then it has a solution in `ℚ^m`. -/
theorem GammaHomogeneousSystem.exists_rat_of_holdsIn
    {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {m : ℕ} (s : GammaHomogeneousSystem m)
    (hx : ∃ x : Fin m → G, s.HoldsIn x) :
    ∃ q : Fin m → ℚ, s.HoldsIn q := by
  classical
  induction m with
  | zero =>
    obtain ⟨x, hx⟩ := hx
    refine ⟨Fin.elim0, fun a ha => ?_⟩
    have hax := hx a ha
    cases a with
    | eqOne c => simp [GammaHomogeneousAtom.HoldsIn]
    | oneLt c =>
      simp [GammaHomogeneousAtom.HoldsIn] at hax
  | succ m ih =>
    obtain ⟨x, hx⟩ := hx
    -- Case 1: some equation has a nonzero coefficient for the last variable.
    by_cases hEq : ∃ a : Fin (m + 1) → ℤ, GammaHomogeneousAtom.eqOne a ∈ s ∧ a (Fin.last m) ≠ 0
    · obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := hEq
      have ha₀_zero : (∑ i, a₀ i • x i) = 0 := hx (.eqOne a₀) ha₀_mem
      obtain ⟨e, he_pos, he_zero⟩ :
          ∃ e : Fin (m + 1) → ℤ, 0 < e (Fin.last m) ∧ (∑ i, e i • x i) = 0 := by
        rcases lt_or_gt_of_ne ha₀_ne with hlt | hgt
        · refine ⟨fun i => -a₀ i, neg_pos.mpr hlt, ?_⟩
          simp [neg_smul, Finset.sum_neg_distrib, ha₀_zero]
        · exact ⟨a₀, hgt, ha₀_zero⟩
      let s' : GammaHomogeneousSystem m := s.map (elimAtomByEq e)
      have hs' : s'.HoldsIn (Fin.init x) := by
        intro t ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact (elimAtomByEq_holdsIn_iff e he_pos x he_zero u).mpr (hx u hu)
      obtain ⟨q', hq'⟩ := ih s' ⟨Fin.init x, hs'⟩
      let c : ℚ := e (Fin.last m)
      have hc_ne : c ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt he_pos)
      let y : ℚ := -(∑ i : Fin m, (e i.castSucc : ℚ) * q' i) / c
      let q : Fin (m + 1) → ℚ := Fin.snoc q' y
      have hq_zero : (∑ i, e i • q i) = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [q, Fin.snoc_castSucc, Fin.snoc_last, zsmul_eq_mul]
        change (∑ i : Fin m, (e i.castSucc : ℚ) * q' i) + c * y = 0
        dsimp only [y]
        rw [mul_div_cancel₀ _ hc_ne, add_neg_cancel]
      refine ⟨q, fun t ht => ?_⟩
      have hinit : Fin.init q = q' := by
        ext i
        simp [q, Fin.init]
      have hts' : (elimAtomByEq e t).HoldsIn (Fin.init q) := by
        rw [hinit]
        exact hq' _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
      exact (elimAtomByEq_holdsIn_iff e he_pos q hq_zero t).mp hts'
    · -- Case 2: every equation has last coefficient 0; eliminate the last variable from strict
      -- inequalities by Fourier–Motzkin.
      push Not at hEq
      let eqs : GammaHomogeneousSystem m :=
        s.filterMap fun
          | .eqOne a => some (.eqOne (fun i => a i.castSucc))
          | .oneLt _ => none
      let zIneqs : GammaHomogeneousSystem m :=
        s.filterMap fun
          | .oneLt a => if a (Fin.last m) = 0 then some (.oneLt (fun i => a i.castSucc)) else none
          | .eqOne _ => none
      let pos : List (Fin (m + 1) → ℤ) :=
        s.filterMap fun
          | .oneLt a => if 0 < a (Fin.last m) then some a else none
          | .eqOne _ => none
      let neg : List (Fin (m + 1) → ℤ) :=
        s.filterMap fun
          | .oneLt b => if b (Fin.last m) < 0 then some b else none
          | .eqOne _ => none
      let pairs : GammaHomogeneousSystem m :=
        pos.flatMap fun a => neg.map fun b =>
          .oneLt (fun i => (-b (Fin.last m)) * a i.castSucc + a (Fin.last m) * b i.castSucc)
      let s' : GammaHomogeneousSystem m := eqs ++ zIneqs ++ pairs
      have hpos_spec : ∀ a ∈ pos, GammaHomogeneousAtom.oneLt a ∈ s ∧ 0 < a (Fin.last m) := by
        intro a ha
        obtain ⟨t, ht, hft⟩ := List.mem_filterMap.mp ha
        cases t with
        | eqOne _ => simp at hft
        | oneLt c =>
          dsimp only at hft
          split_ifs at hft with h
          · cases hft; exact ⟨ht, h⟩
      have hneg_spec : ∀ b ∈ neg, GammaHomogeneousAtom.oneLt b ∈ s ∧ b (Fin.last m) < 0 := by
        intro b hb
        obtain ⟨t, ht, hft⟩ := List.mem_filterMap.mp hb
        cases t with
        | eqOne _ => simp at hft
        | oneLt c =>
          dsimp only at hft
          split_ifs at hft with h
          · cases hft; exact ⟨ht, h⟩
      have hs' : s'.HoldsIn (Fin.init x) := by
        intro t ht
        rcases List.mem_append.mp ht with ht12 | htp
        · rcases List.mem_append.mp ht12 with hte | htz
          · obtain ⟨u, hu, hfu⟩ := List.mem_filterMap.mp hte
            cases u with
            | oneLt _ => simp at hfu
            | eqOne a =>
              cases hfu
              have ha0 : a (Fin.last m) = 0 := hEq a hu
              have hax : (∑ i, a i • x i) = 0 := hx (.eqOne a) hu
              rw [Fin.sum_univ_castSucc, ha0, zero_smul, add_zero] at hax
              exact hax
          · obtain ⟨u, hu, hfu⟩ := List.mem_filterMap.mp htz
            cases u with
            | eqOne _ => simp at hfu
            | oneLt a =>
              dsimp only at hfu
              split_ifs at hfu with ha0
              cases hfu
              have hax : 0 < ∑ i, a i • x i := hx (.oneLt a) hu
              rw [Fin.sum_univ_castSucc, ha0, zero_smul, add_zero] at hax
              exact hax
        · obtain ⟨a, ha, ht'⟩ := List.mem_flatMap.mp htp
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht'
          obtain ⟨ha_mem, ha_pos⟩ := hpos_spec a ha
          obtain ⟨hb_mem, hb_neg⟩ := hneg_spec b hb
          have hax : 0 < ∑ i, a i • x i := hx (.oneLt a) ha_mem
          have hbx : 0 < ∑ i, b i • x i := hx (.oneLt b) hb_mem
          simp only [GammaHomogeneousAtom.HoldsIn, Fin.init]
          rw [linear_pair_identity a b x]
          exact add_pos ((zsmul_pos_iff (neg_pos.mpr hb_neg)).mpr hax)
            ((zsmul_pos_iff ha_pos).mpr hbx)
      obtain ⟨q', hq'⟩ := ih s' ⟨Fin.init x, hs'⟩
      let lb (a : Fin (m + 1) → ℤ) : ℚ :=
        -(∑ i : Fin m, (a i.castSucc : ℚ) * q' i) / (a (Fin.last m) : ℚ)
      let ub (b : Fin (m + 1) → ℤ) : ℚ :=
        (∑ i : Fin m, (b i.castSucc : ℚ) * q' i) / (-(b (Fin.last m) : ℚ))
      have hLU : ∀ l ∈ pos.map lb, ∀ u ∈ neg.map ub, l < u := by
        rintro _ hl _ hu
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
        have ha_pos : (0 : ℚ) < (a (Fin.last m) : ℚ) :=
          Int.cast_pos.mpr (hpos_spec a ha).2
        have hb_pos : (0 : ℚ) < -(b (Fin.last m) : ℚ) :=
          neg_pos.mpr (Int.cast_lt_zero.mpr (hneg_spec b hb).2)
        have hpair_mem :
            GammaHomogeneousAtom.oneLt
              (fun i => (-b (Fin.last m)) * a i.castSucc + a (Fin.last m) * b i.castSucc) ∈ s' :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩)
        have hpair : 0 < ∑ i : Fin m,
            ((-b (Fin.last m)) * a i.castSucc + a (Fin.last m) * b i.castSucc) • q' i :=
          hq' _ hpair_mem
        have hpair' : 0 <
            (-(b (Fin.last m) : ℚ)) * (∑ i : Fin m, (a i.castSucc : ℚ) * q' i) +
              (a (Fin.last m) : ℚ) * (∑ i : Fin m, (b i.castSucc : ℚ) * q' i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          convert hpair using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [zsmul_eq_mul]
          push_cast
          ring
        dsimp only [lb, ub]
        rw [div_lt_div_iff₀ ha_pos hb_pos]
        linarith
      obtain ⟨y, hyl, hyu⟩ := exists_between_lists (pos.map lb) (neg.map ub) hLU
      let q : Fin (m + 1) → ℚ := Fin.snoc q' y
      refine ⟨q, fun t ht => ?_⟩
      cases t with
      | eqOne a =>
        have ha0 : a (Fin.last m) = 0 := hEq a ht
        have heq_mem : GammaHomogeneousAtom.eqOne (fun i => a i.castSucc) ∈ s' :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨.eqOne a, ht, rfl⟩))
        have hq'a : (∑ i : Fin m, a i.castSucc • q' i) = 0 := hq' _ heq_mem
        simp only [GammaHomogeneousAtom.HoldsIn, Fin.sum_univ_castSucc, q, Fin.snoc_castSucc,
          Fin.snoc_last, ha0, zero_smul, add_zero]
        exact hq'a
      | oneLt a =>
        rcases lt_trichotomy (a (Fin.last m)) 0 with hlt | heq | hgt
        · have ha_mem : a ∈ neg :=
            List.mem_filterMap.mpr ⟨.oneLt a, ht, by simp [hlt]⟩
          have hy_lt : y < ub a := hyu (ub a) (List.mem_map.mpr ⟨a, ha_mem, rfl⟩)
          have hpos : (0 : ℚ) < -(a (Fin.last m) : ℚ) :=
            neg_pos.mpr (Int.cast_lt_zero.mpr hlt)
          have hmul := (lt_div_iff₀ hpos).mp hy_lt
          simp only [GammaHomogeneousAtom.HoldsIn, Fin.sum_univ_castSucc, q, Fin.snoc_castSucc,
            Fin.snoc_last, zsmul_eq_mul]
          linarith
        · have hz_mem : GammaHomogeneousAtom.oneLt (fun i => a i.castSucc) ∈ s' :=
            List.mem_append_left _ (List.mem_append_right _
              (List.mem_filterMap.mpr ⟨.oneLt a, ht, by simp [heq]⟩))
          have hq'a : 0 < ∑ i : Fin m, a i.castSucc • q' i := hq' _ hz_mem
          simp only [GammaHomogeneousAtom.HoldsIn, Fin.sum_univ_castSucc, q, Fin.snoc_castSucc,
            Fin.snoc_last, heq, zero_smul, add_zero]
          exact hq'a
        · have ha_mem : a ∈ pos :=
            List.mem_filterMap.mpr ⟨.oneLt a, ht, by simp [hgt]⟩
          have hl_lt : lb a < y := hyl (lb a) (List.mem_map.mpr ⟨a, ha_mem, rfl⟩)
          have hpos : (0 : ℚ) < (a (Fin.last m) : ℚ) := Int.cast_pos.mpr hgt
          have hmul := (div_lt_iff₀ hpos).mp hl_lt
          simp only [GammaHomogeneousAtom.HoldsIn, Fin.sum_univ_castSucc, q, Fin.snoc_castSucc,
            Fin.snoc_last, zsmul_eq_mul]
          linarith

/-- Clearing denominators: a rational solution to a homogeneous integer linear system scales to an
integer solution. -/
theorem GammaHomogeneousSystem.exists_int_of_rat_holdsIn {m : ℕ} (s : GammaHomogeneousSystem m)
    (hq : ∃ q : Fin m → ℚ, s.HoldsIn q) :
    ∃ z : Fin m → ℤ, s.HoldsIn z := by
  classical
  obtain ⟨q, hq⟩ := hq
  let D : ℕ := ∏ i : Fin m, (q i).den
  have hD_pos : (0 : ℚ) < (D : ℚ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun i _ => (q i).pos)
  let z : Fin m → ℤ := fun i => (q i).num * ((∏ j ∈ Finset.univ.erase i, (q j).den : ℕ) : ℤ)
  have hz_cast (i : Fin m) : (z i : ℚ) = (D : ℚ) * q i := by
    have hsplit : D = (q i).den * ∏ j ∈ Finset.univ.erase i, (q j).den :=
      (Finset.mul_prod_erase Finset.univ (fun j => (q j).den) (Finset.mem_univ i)).symm
    have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_ne_zero
    calc
      (z i : ℚ) = (q i).num * ((∏ j ∈ Finset.univ.erase i, (q j).den : ℕ) : ℚ) := by
        simp [z]
      _ = ((q i).den : ℚ) * ((∏ j ∈ Finset.univ.erase i, (q j).den : ℕ) : ℚ) *
            ((q i).num / (q i).den) := by
        field_simp
      _ = (D : ℚ) * q i := by
        rw [Rat.num_div_den, hsplit]
        push_cast
        rfl
  refine ⟨z, fun a ha => ?_⟩
  have hqa := hq a ha
  have hsum (c : Fin m → ℤ) :
      ((∑ i, c i • z i : ℤ) : ℚ) = (D : ℚ) * (∑ i, c i • q i) := by
    rw [Finset.mul_sum]
    simp only [zsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz_cast i]
    ring
  cases a with
  | eqOne c =>
    simp only [GammaHomogeneousAtom.HoldsIn] at hqa ⊢
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero, hsum c, hqa, mul_zero]
  | oneLt c =>
    simp only [GammaHomogeneousAtom.HoldsIn] at hqa ⊢
    apply Int.cast_lt (R := ℚ).mp
    rw [Int.cast_zero, hsum c]
    exact mul_pos hD_pos hqa

/-- Any integer solution of a homogeneous system yields a solution in every nontrivial linearly
ordered additive commutative group `G` (by scaling a positive element `g > 0`). -/
theorem GammaHomogeneousSystem.exists_holdsIn_of_int
    {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Nontrivial G]
    {m : ℕ} (s : GammaHomogeneousSystem m)
    (hz : ∃ z : Fin m → ℤ, s.HoldsIn z) :
    ∃ x : Fin m → G, s.HoldsIn x := by
  obtain ⟨z, hz⟩ := hz
  obtain ⟨g, hg⟩ := exists_pos_of_nontrivial G
  let φ : ℤ →+ G := zmultiplesHom G g
  have hφ : StrictMono φ := by
    intro k₁ k₂ hlt
    change k₁ • g < k₂ • g
    rw [← sub_pos, ← sub_smul]
    exact (zsmul_pos_iff (sub_pos.mpr hlt)).mpr hg
  exact ⟨φ ∘ z, (s.holdsIn_comp_addMonoidHom φ hφ z).mpr hz⟩

/-- Satisfiability of a finite system of homogeneous integer linear equations and strict
inequalities is invariant across all nontrivial linearly ordered additive commutative groups. -/
theorem GammaHomogeneousSystem.nonempty_iff
    (G H : Type*) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Nontrivial G]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] [Nontrivial H]
    {m : ℕ} (s : GammaHomogeneousSystem m) :
    (∃ x : Fin m → G, s.HoldsIn x) ↔ (∃ y : Fin m → H, s.HoldsIn y) :=
  ⟨fun h => s.exists_holdsIn_of_int (s.exists_int_of_rat_holdsIn (s.exists_rat_of_holdsIn h)),
    fun h => s.exists_holdsIn_of_int (s.exists_int_of_rat_holdsIn (s.exists_rat_of_holdsIn h))⟩

private theorem eval_nonempty_iff (K : Type*) [AddCommGroup K] [LinearOrder K] {m : ℕ}
    (nf : GammaNormalForm m) :
    (nf.eval K).Nonempty ↔ ∃ s ∈ nf, ∃ x : Fin m → K, s.HoldsIn x := by
  constructor
  · rintro ⟨x, s, hs, hx⟩; exact ⟨s, hs, x, hx⟩
  · rintro ⟨s, hs, x, hx⟩; exact ⟨x, s, hs, hx⟩

/-- Emptiness of a normal form is invariant across all nontrivial linearly ordered additive
commutative groups. -/
theorem GammaNormalForm.eval_eq_empty_iff
    (G H : Type*) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Nontrivial G]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] [Nontrivial H]
    {m : ℕ} (nf : GammaNormalForm m) :
    nf.eval G = ∅ ↔ nf.eval H = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    eval_nonempty_iff G nf, eval_nonempty_iff H nf]
  exact not_congr (exists_congr fun s => and_congr_right fun _ => s.nonempty_iff G H)

/-- Inclusion between normal forms is invariant across all nontrivial linearly ordered additive
commutative groups. -/
theorem GammaNormalForm.eval_subset_iff
    (G H : Type*) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Nontrivial G]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] [Nontrivial H]
    {m : ℕ} (nf₁ nf₂ : GammaNormalForm m) :
    nf₁.eval G ⊆ nf₂.eval G ↔ nf₁.eval H ⊆ nf₂.eval H := by
  rw [← Set.sdiff_eq_empty, ← Set.sdiff_eq_empty, ← GammaNormalForm.eval_sdiff,
    ← GammaNormalForm.eval_sdiff]
  exact (GammaNormalForm.sdiff nf₁ nf₂).eval_eq_empty_iff G H

/-- **General well-definedness**: two normal forms define the same subset of `G^m` if and only if
they define the same subset of `H^m`, for any two nontrivial linearly ordered additive commutative
groups `G` and `H` (in particular, any two nontrivial divisible ordered abelian groups). -/
theorem GammaNormalForm.eval_eq_iff
    (G H : Type*) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Nontrivial G]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] [Nontrivial H]
    {m : ℕ} (nf₁ nf₂ : GammaNormalForm m) :
    nf₁.eval G = nf₂.eval G ↔ nf₁.eval H = nf₂.eval H := by
  rw [Set.Subset.antisymm_iff, Set.Subset.antisymm_iff,
    nf₁.eval_subset_iff G H nf₂, nf₂.eval_subset_iff G H nf₁]

/-- Two normal forms define the same subset of `Γ^m` iff they define the same subset of `G^m`,
for any nontrivial linearly ordered additive commutative group `G`. -/
theorem GammaNormalForm.evalGamma_eq_iff_eval {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (G : Type*) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Nontrivial G]
    {m : ℕ} (nf₁ nf₂ : GammaNormalForm m) :
    nf₁.evalGamma (M := M) = nf₂.evalGamma (M := M) ↔ nf₁.eval G = nf₂.eval G :=
  (nf₁.evalGamma_eq_iff_eval_additive nf₂).trans (nf₁.eval_eq_iff (Additive (Γ M)) G nf₂)

/-- Well-definedness in `ℚ^m`: two normal forms defining the same subset of `Γ^m` define the same
subset of `ℚ^m` (and conversely). -/
theorem GammaNormalForm.evalGamma_eq_iff_eval_rat {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {m : ℕ} (nf₁ nf₂ : GammaNormalForm m) :
    nf₁.evalGamma (M := M) = nf₂.evalGamma (M := M) ↔ nf₁.eval ℚ = nf₂.eval ℚ :=
  nf₁.evalGamma_eq_iff_eval ℚ nf₂

/-- Well-definedness in `ℝ^m`: two normal forms defining the same subset of `Γ^m` define the same
subset of `ℝ^m` (and conversely). -/
theorem GammaNormalForm.evalGamma_eq_iff_eval_real {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {m : ℕ} (nf₁ nf₂ : GammaNormalForm m) :
    nf₁.evalGamma (M := M) = nf₂.evalGamma (M := M) ↔ nf₁.eval ℝ = nf₂.eval ℝ :=
  nf₁.evalGamma_eq_iff_eval ℝ nf₂

end Transfer

/-! ## The subsets `X_G`, `X_ℚ`, and `X_ℝ` of a parameter-free definable subset `X ⊆ Γ^m` -/

section ParameterFreeModels

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- A chosen homogeneous normal form representing a parameter-free definable subset `X ⊆ Γ^m`. -/
noncomputable def parameterFreeNormalForm (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m : ℕ} (X : Set (Fin m → Γ M))
    (hX : (∅ : Set M).Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet X)) :
    GammaNormalForm m :=
  Classical.choose (gamma_normalForm_parameterFree hc S X hX)

/-- `X` is the `Γ`-set defined by its chosen normal form `parameterFreeNormalForm hc S X hX`. -/
theorem parameterFreeNormalForm_spec (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m : ℕ} (X : Set (Fin m → Γ M))
    (hX : (∅ : Set M).Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet X)) :
    X = (parameterFreeNormalForm hc S X hX).evalGamma :=
  Classical.choose_spec (gamma_normalForm_parameterFree hc S X hX)

/-- For `X ⊆ Γ^m` definable without parameters, the subset `X_G ⊆ G^m` defined by the same
homogeneous normal-form formulas in a linearly ordered additive commutative group `G`. -/
noncomputable def parameterFreeSetIn (G : Type*) [AddCommGroup G] [LinearOrder G]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) {m : ℕ}
    (X : Set (Fin m → Γ M))
    (hX : (∅ : Set M).Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet X)) :
    Set (Fin m → G) :=
  (parameterFreeNormalForm hc S X hX).eval G

/-- The subset `X_ℚ ⊆ ℚ^m` defined by the same normal-form formulas as a parameter-free definable
subset `X ⊆ Γ^m`. -/
noncomputable abbrev parameterFreeSetRat (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m : ℕ} (X : Set (Fin m → Γ M))
    (hX : (∅ : Set M).Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet X)) :
    Set (Fin m → ℚ) :=
  parameterFreeSetIn ℚ hc S X hX

/-- The subset `X_ℝ ⊆ ℝ^m` defined by the same normal-form formulas as a parameter-free definable
subset `X ⊆ Γ^m`. -/
noncomputable abbrev parameterFreeSetReal (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m : ℕ} (X : Set (Fin m → Γ M))
    (hX : (∅ : Set M).Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet X)) :
    Set (Fin m → ℝ) :=
  parameterFreeSetIn ℝ hc S X hX

/-- Independence of normal form in any nontrivial linearly ordered additive commutative group `G`:
if `nf` is any normal form defining `X` in `Γ^m`, then `X_G = nf.eval G`. -/
theorem parameterFreeSetIn_eq_eval (G : Type*) [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [Nontrivial G] (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m : ℕ} (X : Set (Fin m → Γ M))
    (hX : (∅ : Set M).Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet X))
    (nf : GammaNormalForm m) (hnf : X = nf.evalGamma) :
    parameterFreeSetIn G hc S X hX = nf.eval G :=
  ((parameterFreeNormalForm hc S X hX).evalGamma_eq_iff_eval G nf).mp
    ((parameterFreeNormalForm_spec hc S X hX).symm.trans hnf)

/-- Independence of normal form for `X_ℚ`. -/
theorem parameterFreeSetRat_eq_eval (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m : ℕ} (X : Set (Fin m → Γ M))
    (hX : (∅ : Set M).Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet X))
    (nf : GammaNormalForm m) (hnf : X = nf.evalGamma) :
    parameterFreeSetRat hc S X hX = nf.eval ℚ :=
  parameterFreeSetIn_eq_eval ℚ hc S X hX nf hnf

/-- Independence of normal form for `X_ℝ`. -/
theorem parameterFreeSetReal_eq_eval (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m : ℕ} (X : Set (Fin m → Γ M))
    (hX : (∅ : Set M).Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet X))
    (nf : GammaNormalForm m) (hnf : X = nf.evalGamma) :
    parameterFreeSetReal hc S X hX = nf.eval ℝ :=
  parameterFreeSetIn_eq_eval ℝ hc S X hX nf hnf

/-- For any `γ ∈ Γ` with `1 < γ` (`γ > 0` in additive notation), `X_ℚ` is the preimage of `X`
under `q ↦ q • γ` (`gammaRatPow γ`). -/
theorem parameterFreeSetRat_eq_preimage (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m : ℕ} (X : Set (Fin m → Γ M))
    (hX : (∅ : Set M).Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet X))
    {γ : Γ M} (hγ : 1 < γ) :
    parameterFreeSetRat hc S X hX =
      (fun (q : Fin m → ℚ) i => gammaRatPow γ (q i)) ⁻¹' X := by
  have h := (parameterFreeNormalForm hc S X hX).eval_rat_eq_preimage_evalGamma hγ
  rwa [← parameterFreeNormalForm_spec hc S X hX] at h

/-- `X_ℚ` is the rational trace of `X_ℝ`. -/
theorem parameterFreeSetRat_eq_preimage_real (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m : ℕ} (X : Set (Fin m → Γ M))
    (hX : (∅ : Set M).Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet X)) :
    parameterFreeSetRat hc S X hX =
      (fun (q : Fin m → ℚ) i => (q i : ℝ)) ⁻¹' parameterFreeSetReal hc S X hX :=
  (parameterFreeNormalForm hc S X hX).eval_rat_eq_preimage_real

/-- **After Fact 2.14**: for a parameter-free definable subset `X ⊆ Γ^m`, `X` is the `Γ`-set of
its chosen normal form `parameterFreeNormalForm hc S X hX`; its realizations `X_ℚ ⊆ ℚ^m` and
`X_ℝ ⊆ ℝ^m` do not depend on the normal form chosen; and `X_ℚ` is the preimage of `X` under
`q ↦ q • γ` (`gammaRatPow γ`) for every `γ ∈ Γ` with `1 < γ`. -/
theorem parameterFreeSet_models (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m : ℕ} (X : Set (Fin m → Γ M))
    (hX : (∅ : Set M).Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet X)) :
    X = (parameterFreeNormalForm hc S X hX).evalGamma ∧
      (∀ nf : GammaNormalForm m, X = nf.evalGamma →
        parameterFreeSetRat hc S X hX = nf.eval ℚ ∧
        parameterFreeSetReal hc S X hX = nf.eval ℝ) ∧
      (∀ γ : Γ M, 1 < γ →
        parameterFreeSetRat hc S X hX =
          (fun (q : Fin m → ℚ) i => gammaRatPow γ (q i)) ⁻¹' X) :=
  ⟨parameterFreeNormalForm_spec hc S X hX,
    fun nf hnf => ⟨parameterFreeSetRat_eq_eval hc S X hX nf hnf,
      parameterFreeSetReal_eq_eval hc S X hX nf hnf⟩,
    fun _ hγ => parameterFreeSetRat_eq_preimage hc S X hX hγ⟩

/-! ### Versions directly from `HalfspaceBoolean ({1})` (without ambient `hc`, `S`) -/

/-- A chosen normal form for a homogeneous half-space Boolean set `X ⊆ Γ^m`, obtained directly
from `halfspaceBoolean_one_normalForm`. -/
noncomputable def halfspaceNormalForm {m : ℕ} {X : Set (Fin m → Γ M)}
    (hX : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean ({1} : Set (Γ M)) X) :
    GammaNormalForm m :=
  Classical.choose (halfspaceBoolean_one_normalForm hX)

theorem halfspaceNormalForm_spec {m : ℕ} {X : Set (Fin m → Γ M)}
    (hX : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean ({1} : Set (Γ M)) X) :
    X = (halfspaceNormalForm hX).evalGamma :=
  Classical.choose_spec (halfspaceBoolean_one_normalForm hX)

/-- The subset of `G^m` defined by the same normal-form formulas as a homogeneous half-space
Boolean set `X ⊆ Γ^m`. -/
noncomputable def halfspaceSetIn (G : Type*) [AddCommGroup G] [LinearOrder G]
    {m : ℕ} {X : Set (Fin m → Γ M)}
    (hX : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean ({1} : Set (Γ M)) X) :
    Set (Fin m → G) :=
  (halfspaceNormalForm hX).eval G

/-- The `ℚ`-set of a homogeneous half-space Boolean set `X ⊆ Γ^m`. -/
noncomputable abbrev halfspaceSetRat {m : ℕ} {X : Set (Fin m → Γ M)}
    (hX : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean ({1} : Set (Γ M)) X) :
    Set (Fin m → ℚ) :=
  halfspaceSetIn ℚ hX

/-- The `ℝ`-set of a homogeneous half-space Boolean set `X ⊆ Γ^m`. -/
noncomputable abbrev halfspaceSetReal {m : ℕ} {X : Set (Fin m → Γ M)}
    (hX : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean ({1} : Set (Γ M)) X) :
    Set (Fin m → ℝ) :=
  halfspaceSetIn ℝ hX

theorem halfspaceSetIn_eq_eval (G : Type*) [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [Nontrivial G] {m : ℕ} {X : Set (Fin m → Γ M)}
    (hX : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean ({1} : Set (Γ M)) X)
    (nf : GammaNormalForm m) (hnf : X = nf.evalGamma) :
    halfspaceSetIn G hX = nf.eval G :=
  ((halfspaceNormalForm hX).evalGamma_eq_iff_eval G nf).mp
    ((halfspaceNormalForm_spec hX).symm.trans hnf)

theorem halfspaceSetRat_eq_eval {m : ℕ} {X : Set (Fin m → Γ M)}
    (hX : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean ({1} : Set (Γ M)) X)
    (nf : GammaNormalForm m) (hnf : X = nf.evalGamma) :
    halfspaceSetRat hX = nf.eval ℚ :=
  halfspaceSetIn_eq_eval ℚ hX nf hnf

theorem halfspaceSetReal_eq_eval {m : ℕ} {X : Set (Fin m → Γ M)}
    (hX : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean ({1} : Set (Γ M)) X)
    (nf : GammaNormalForm m) (hnf : X = nf.evalGamma) :
    halfspaceSetReal hX = nf.eval ℝ :=
  halfspaceSetIn_eq_eval ℝ hX nf hnf

theorem halfspaceSetRat_eq_preimage {m : ℕ} {X : Set (Fin m → Γ M)}
    (hX : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean ({1} : Set (Γ M)) X)
    {γ : Γ M} (hγ : 1 < γ) :
    halfspaceSetRat hX = (fun (q : Fin m → ℚ) i => gammaRatPow γ (q i)) ⁻¹' X := by
  have h := (halfspaceNormalForm hX).eval_rat_eq_preimage_evalGamma hγ
  rwa [← halfspaceNormalForm_spec hX] at h

theorem parameterFreeSetIn_eq_halfspaceSetIn (G : Type*) [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [Nontrivial G] (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m : ℕ} (X : Set (Fin m → Γ M))
    (hX : (∅ : Set M).Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet X))
    (hHB : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean ({1} : Set (Γ M)) X) :
    parameterFreeSetIn G hc S X hX = halfspaceSetIn G hHB :=
  parameterFreeSetIn_eq_eval G hc S X hX (halfspaceNormalForm hHB) (halfspaceNormalForm_spec hHB)

end ParameterFreeModels

end SpecializingHK.PaperI.Section2
