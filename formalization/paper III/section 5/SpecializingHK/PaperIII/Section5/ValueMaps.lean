import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith

/-!
# Paper III, Section 5: homomorphisms from value groups to `ℤ` (Step 2)

Step 2 of the proof of Proposition 5.1 maps finitely generated subgroups `Δ` of the value group to
`ℤ` so that finitely many given positive elements stay positive, using Gordan's alternative; under
the assumption of Proposition 5.1 (2) the value `v(ϖ)` is moreover sent to an odd integer.

Value groups are written multiplicatively, as in Mathlib (`v x < 1` is the paper's `v(x) > 0`); a
homomorphism to `ℤ` is a homomorphism to `Multiplicative ℤ`.
-/

set_option autoImplicit false

noncomputable section

namespace SpecializingHK.PaperIII.Section5

private theorem exists_strict_bounds {J : Type*}
    (L U : Finset J) (b : J → ℚ) (h : ∀ j ∈ L, ∀ k ∈ U, b j < b k) :
    ∃ t : ℚ, (∀ j ∈ L, b j < t) ∧ (∀ k ∈ U, t < b k) := by
  classical
  rcases L.eq_empty_or_nonempty with rfl | hL
  · rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨k, hk, hmin⟩ := U.exists_min_image b hU
      exact ⟨b k - 1, by simp, fun i hi => (sub_lt_self _ zero_lt_one).trans_le (hmin i hi)⟩
  · obtain ⟨j, hj, hmax⟩ := L.exists_max_image b hL
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨b j + 1, fun i hi => (hmax i hi).trans_lt (lt_add_one _), by simp⟩
    · obtain ⟨k, hk, hmin⟩ := U.exists_min_image b hU
      let t := (b j + b k) / 2
      have hjt : b j < t := by dsimp [t]; linarith [h j hj k hk]
      have htk : t < b k := by dsimp [t]; linarith [h j hj k hk]
      exact ⟨t, fun i hi => (hmax i hi).trans_lt hjt, fun i hi => htk.trans_le (hmin i hi)⟩

private theorem exists_strict_affine {J : Type*} [Fintype J] (a b : J → ℚ)
    (hzero : ∀ j, a j = 0 → 0 < b j)
    (hpair : ∀ j k, 0 < a j → a k < 0 → 0 < (-a k) * b j + a j * b k) :
    ∃ t : ℚ, ∀ j, 0 < t * a j + b j := by
  classical
  let L := Finset.univ.filter (fun j => 0 < a j)
  let U := Finset.univ.filter (fun j => a j < 0)
  obtain ⟨t, hL, hU⟩ := exists_strict_bounds L U (fun j => -b j / a j) (by
    intro j hj k hk
    have hp : 0 < a j := (Finset.mem_filter.mp hj).2
    have hn : a k < 0 := (Finset.mem_filter.mp hk).2
    change -b j / a j < -b k / a k
    rw [div_lt_iff₀ hp, div_mul_eq_mul_div₀, lt_div_iff_of_neg hn]
    linarith [hpair j k hp hn])
  refine ⟨t, fun j => ?_⟩
  rcases lt_trichotomy (a j) 0 with hn | hz | hp
  · have ht := (lt_div_iff_of_neg hn).mp (hU j (by simp [U, hn]))
    linarith
  · simpa [hz] using hzero j hz
  · have ht := (div_lt_iff₀ hp).mp (hL j (by simp [L, hp]))
    linarith

private theorem gordan_fintype (r : ℕ) {J : Type*} [Fintype J] (p : J → Fin r → ℚ) :
    (∃ y : Fin r → ℚ, ∀ j, 0 < ∑ i, y i * p j i) ∨
      (∃ c : J → ℚ, (∀ j, 0 ≤ c j) ∧ c ≠ 0 ∧ ∀ i, ∑ j, c j * p j i = 0) := by
  classical
  induction r generalizing J with
  | zero =>
    cases isEmpty_or_nonempty J with
    | inl h => exact Or.inl ⟨0, fun j => isEmptyElim j⟩
    | inr h =>
      obtain ⟨j⟩ := h
      let c : J → ℚ := fun k => if k = j then 1 else 0
      refine Or.inr ⟨c, fun k => by dsimp [c]; split <;> norm_num, ?_, fun i => Fin.elim0 i⟩
      intro hc
      have := congrFun hc j
      norm_num [c] at this
  | succ r ih =>
    -- Eliminate coordinate zero, retaining rows with zero coefficient and
    -- combining each positive-coefficient row with each negative-coefficient row.
    let a := fun j => p j 0
    let K := {j // a j = 0} ⊕ ({j // 0 < a j} × {j // a j < 0})
    let weight : K → J → ℚ := fun k j =>
      match k with
      | .inl z => if j = z.val then 1 else 0
      | .inr (u, v) => (if j = u.val then -a v.val else 0) +
          (if j = v.val then a u.val else 0)
    have hw₀ (k : K) (j : J) : 0 ≤ weight k j := by
      rcases k with z | ⟨u, v⟩
      · dsimp [weight]
        split <;> norm_num
      · exact add_nonneg (by split <;> simp [v.property.le]) (by split <;> simp [u.property.le])
    have hw₁ (k : K) : ∃ j, 0 < weight k j := by
      rcases k with z | ⟨u, v⟩
      · exact ⟨z.val, by simp [weight]⟩
      · refine ⟨u.val, ?_⟩
        have hv : 0 < -a v.val := neg_pos.mpr v.property
        have hnonneg : 0 ≤ (if u.val = v.val then a u.val else 0) := by
          split <;> simp [u.property.le]
        simpa only [weight, ite_eq_left rfl, ite_true] using add_pos_of_pos_of_nonneg hv hnonneg
    have hweight (f : J → ℚ) (k : K) :
        ∑ j, weight k j * f j = match k with
          | .inl z => f z.val
          | .inr (u, v) => (-a v.val) * f u.val + a u.val * f v.val := by
      rcases k with z | ⟨u, v⟩ <;> simp [weight, add_mul, Finset.sum_add_distrib, ite_mul]
    have hcancel (k : K) : ∑ j, weight k j * a j = 0 := by
      rw [hweight]
      rcases k with z | ⟨u, v⟩
      · exact z.property
      · dsimp
        ring
    let q (k : K) (i : Fin r) := ∑ j, weight k j * p j i.succ
    rcases ih q with ⟨y, hy⟩ | ⟨d, hd₀, hd₁, hdq⟩
    · let b (j : J) := ∑ i, y i * p j i.succ
      have hy' (k : K) : 0 < ∑ j, weight k j * b j := by
        have hk := hy k
        simp_rw [q, Finset.mul_sum, mul_left_comm (y _)] at hk
        rw [Finset.sum_comm] at hk
        simpa only [b, Finset.mul_sum] using hk
      obtain ⟨t, ht⟩ := exists_strict_affine a b
        (fun j hj => by simpa only [hweight] using hy' (Sum.inl ⟨j, hj⟩))
        (fun j k hj hk => by simpa only [hweight] using hy' (Sum.inr (⟨j, hj⟩, ⟨k, hk⟩)))
      refine Or.inl ⟨Fin.cons t y, fun j => ?_⟩
      simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using ht j
    · let c (j : J) := ∑ k, d k * weight k j
      refine Or.inr ⟨c, fun j => Finset.sum_nonneg (fun k _ => mul_nonneg (hd₀ k) (hw₀ k j)),
        ?_, ?_⟩
      · have hdpos : ∃ k, 0 < d k := by
          by_contra! h
          exact hd₁ (funext fun k => le_antisymm (h k) (hd₀ k))
        obtain ⟨k, hk⟩ := hdpos
        obtain ⟨j, hj⟩ := hw₁ k
        have hpos : 0 < c j := Finset.sum_pos'
          (fun l _ => mul_nonneg (hd₀ l) (hw₀ l j)) ⟨k, Finset.mem_univ _, mul_pos hk hj⟩
        intro hc
        exact hpos.ne' (congrFun hc j)
      · intro i
        simp_rw [c, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        refine Fin.cases ?_ (fun l => hdq l) i
        apply Finset.sum_eq_zero
        intro k _
        change d k * (∑ j, weight k j * a j) = 0
        rw [hcancel, mul_zero]

/-- **Gordan's alternative** (over `ℚ`). For vectors `p_1, …, p_m ∈ ℚ^r`, either some `y ∈ ℚ^r` has
`⟨y, p_j⟩ > 0` for every `j`, or some nonzero `λ ∈ ℚ^m` with nonnegative coordinates has
`∑_j λ_j p_j = 0`. -/
theorem gordan_alternative {r m : ℕ} (p : Fin m → Fin r → ℚ) :
    (∃ y : Fin r → ℚ, ∀ j, 0 < ∑ i, y i * p j i) ∨
      (∃ c : Fin m → ℚ, (∀ j, 0 ≤ c j) ∧ c ≠ 0 ∧ ∀ i, ∑ j, c j * p j i = 0) := gordan_fintype r p

variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]

private theorem subgroup_coordinates (Δ : Subgroup G) (hΔ : Δ.FG) :
    ∃ r : ℕ, Nonempty (Additive Δ ≃ₗ[ℤ] (Fin r → ℤ)) := by
  let : Module.Finite ℤ (Additive Δ) := Module.Finite.iff_addGroup_fg.mpr
    (GroupFG.iff_add_fg.mp ((Group.fg_iff_subgroup_fg Δ).mpr hΔ))
  let b := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Additive Δ)
  exact ⟨b.1, ⟨b.2.equivFun⟩⟩

private theorem clear_denominators {I : Type*} [Fintype I] (q : I → ℚ) :
    ∃ D : ℚ, 0 < D ∧ ∃ n : I → ℤ, ∀ i, (n i : ℚ) = D * q i := by
  let d : ℕ := ∏ i, (q i).den
  have hd : 0 < (d : ℚ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => (q i).den_pos)
  have h (i : I) : ∃ z : ℤ, (z : ℚ) = (d : ℚ) * q i := by
    have hdiv : (q i).den ∣ d := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨(k : ℤ) * (q i).num, ?_⟩
    rw [hk, Nat.cast_mul, mul_comm ((q i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
    push_cast
    rfl
  choose n hn using h
  exact ⟨d, hd, n, hn⟩

/-- In a finitely generated subgroup `Δ` of a linearly ordered abelian group, finitely many
positive elements (`x < 1` in the multiplicative notation) are sent to positive integers by some
homomorphism `Δ → ℤ`. -/
theorem exists_hom_pos (Δ : Subgroup G) (hΔ : Δ.FG) (s : Finset Δ)
    (hs : ∀ x ∈ s, (x : G) < 1) :
    ∃ h : Δ →* Multiplicative ℤ, ∀ x ∈ s, 0 < Multiplicative.toAdd (h x) := by
  classical
  obtain ⟨r, ⟨e⟩⟩ := subgroup_coordinates Δ hΔ
  let p (j : s) (i : Fin r) : ℚ := e (Additive.ofMul (j : Δ)) i
  rcases gordan_fintype r p with ⟨y, hy⟩ | ⟨c, hc₀, hc₁, hcp⟩
  · obtain ⟨D, hD, n, hn⟩ := clear_denominators y
    let F : Additive Δ →+ ℤ :=
      { toFun := fun x => ∑ i, n i * e x i
        map_zero' := by simp
        map_add' := fun x z => by simp [mul_add, Finset.sum_add_distrib] }
    refine ⟨F.toMultiplicativeRight, fun x hx => ?_⟩
    change 0 < ∑ i, n i * e (Additive.ofMul x) i
    have hx' : 0 < ∑ i, y i * p ⟨x, hx⟩ i := hy ⟨x, hx⟩
    have hscaled : 0 < ∑ i, (n i : ℚ) * p ⟨x, hx⟩ i := by
      simp_rw [hn, mul_assoc, ← Finset.mul_sum]
      exact mul_pos hD hx'
    unfold p at hscaled
    exact_mod_cast hscaled
  · exfalso
    obtain ⟨D, hD, n, hn⟩ := clear_denominators c
    have hn₀ (j : s) : 0 ≤ n j := by
      exact_mod_cast (show 0 ≤ (n j : ℚ) from (hn j).symm ▸ mul_nonneg hD.le (hc₀ j))
    have hcpos : ∃ j, 0 < c j := by
      by_contra! h
      exact hc₁ (funext fun j => le_antisymm (h j) (hc₀ j))
    obtain ⟨j, hj⟩ := hcpos
    have hnpos : 0 < n j := by
      exact_mod_cast (show 0 < (n j : ℚ) from (hn j).symm ▸ mul_pos hD hj)
    have hsum (i : Fin r) : ∑ k : s, n k * e (Additive.ofMul (k : Δ)) i = 0 := by
      have h : ∑ k : s, (n k : ℚ) * p k i = 0 := by
        simp_rw [hn, mul_assoc, ← Finset.mul_sum, hcp, mul_zero]
      unfold p at h
      exact_mod_cast h
    have hadd : (∑ k : s, n k • Additive.ofMul (k : Δ)) = 0 := by
      apply e.injective
      funext i
      simp only [map_sum, map_zsmul, map_zero, Finset.sum_apply, Pi.zero_apply, Pi.smul_apply]
      simpa only [Int.zsmul_eq_mul] using hsum i
    have hmul : (∏ k : s, (k : Δ) ^ n k) = 1 := by
      apply Additive.ofMul.injective
      simpa only [ofMul_prod, ofMul_zpow, ofMul_one] using hadd
    have hprod : (∏ k : s, ((k : Δ) : G) ^ n k) = 1 := by
      simpa only [map_prod, map_zpow, map_one, Subgroup.coe_subtype] using congrArg Δ.subtype hmul
    have hlt : (∏ k : s, ((k : Δ) : G) ^ n k) < 1 := by
      refine Finset.prod_lt_one' (fun k _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
      · simpa only [one_zpow] using zpow_le_zpow_left (hn₀ k) (hs k k.property).le
      · simpa only [one_zpow] using zpow_lt_zpow_left hnpos (hs j j.property)
    exact hlt.ne hprod

/-- As `exists_hom_pos`, and moreover a given positive element `w` that is not a square in `Δ`
(not in `2Δ` additively) is sent to an odd integer. -/
theorem exists_hom_pos_odd (Δ : Subgroup G) (hΔ : Δ.FG) (s : Finset Δ)
    (hs : ∀ x ∈ s, (x : G) < 1) (w : Δ) (hw2 : ∀ y : Δ, w ≠ y ^ 2) :
    ∃ h : Δ →* Multiplicative ℤ, (∀ x ∈ s, 0 < Multiplicative.toAdd (h x)) ∧
      Odd (Multiplicative.toAdd (h w)) := by
  classical
  obtain ⟨r, ⟨e⟩⟩ := subgroup_coordinates Δ hΔ
  obtain ⟨h, hh⟩ := exists_hom_pos Δ hΔ s hs
  have hodd : ∃ i, Odd (e (Additive.ofMul w) i) := by
    by_contra! h
    have heven (i : Fin r) : Even (e (Additive.ofMul w) i) :=
      (Int.even_or_odd _).resolve_right (h i)
    choose v hv using heven
    apply hw2 (e.symm v).toMul
    rw [pow_two]
    apply Additive.ofMul.injective
    apply e.injective
    change e (Additive.ofMul w) = e (e.symm v + e.symm v)
    rw [map_add, e.apply_symm_apply]
    exact funext hv
  obtain ⟨i, hi⟩ := hodd
  let F₀ : Additive Δ →+ ℤ :=
    { toFun := fun x => e x i
      map_zero' := by simp
      map_add' := fun _ _ => by simp }
  let N : ℤ := 1 + ∑ x ∈ s, |F₀ (Additive.ofMul x)|
  let F : Additive Δ →+ ℤ := (2 * N) • h.toAdditiveLeft + F₀
  refine ⟨F.toMultiplicativeRight, ?_, ?_⟩
  · intro x hx
    change 0 < (2 * N) * (h x).toAdd + F₀ (Additive.ofMul x)
    have hsum : |F₀ (Additive.ofMul x)| ≤ ∑ y ∈ s, |F₀ (Additive.ofMul y)| :=
      Finset.single_le_sum (fun y _ => abs_nonneg (F₀ (Additive.ofMul y))) hx
    have hN : 0 ≤ 2 * N := by dsimp [N]; linarith [abs_nonneg (F₀ (Additive.ofMul x))]
    have hx' : 1 ≤ (h x).toAdd := hh x hx
    have hmul := mul_le_mul_of_nonneg_left hx' hN
    rw [mul_one] at hmul
    dsimp [N] at hmul
    linarith [neg_abs_le (F₀ (Additive.ofMul x))]
  · change Odd ((2 * N) * (h w).toAdd + e (Additive.ofMul w) i)
    obtain ⟨k, hk⟩ := hi
    refine ⟨N * (h w).toAdd + k, ?_⟩
    rw [hk]
    ring

end SpecializingHK.PaperIII.Section5
