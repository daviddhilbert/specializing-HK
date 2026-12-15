import SpecializingHK.PaperIII.Section5.Paper
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Paper III, Section 5: a tuple whose value group is not finitely generated

The paragraph after Proposition 5.1: in general `k_F` and `Γ_F` need not be finitely generated. Let
`b` be a pseudo-limit in `𝕌` of the partial sums `a_n` of `∑_{j ≥ 1} ϖ^{1 - 3^{-j}}`, where the roots
`c_j = ϖ^{1/3^j}` are chosen compatibly (`c_0 = ϖ`, `c_{j+1}³ = c_j`, so `ϖ^{1 - 3^{-j}} = ϖ / c_j`).
Then `Γ_F ⊇ ℤ[1/3] v(ϖ)`: for every `k` some nonzero `y ∈ F` has `3^k v(y) = v(ϖ)` (multiplicatively
`v(y)^{3^k} = v(ϖ)`), so `Γ_F` is not finitely generated; and such `b` exist.

The paper computes `v(f_n(b))` for the minimal polynomial `f_n` of `a_n` from the values of the
differences of `b` with the conjugates of `a_n`. Here the polynomial is the resultant
`Res_Z(Z^{3^n} - ϖ, Z^{M} b - ϖ Q(Z))`, which lies in `ℚ(ϖ, b)` and is, up to a power of `ϖ`, the
product of the `b - a_n(ζ c_n)` over the `3^n`-th roots of unity `ζ` (Mathlib's
`Polynomial.resultant_eq_prod_eval`).
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

namespace SpecializingHK.PaperIII

open Section5

/-- The partial sums `a_n = ∑_{j=1}^n ϖ / c_j` of `∑_{j ≥ 1} ϖ^{1 - 3^{-j}}` (`c_0 = ϖ`). -/
def partialSum {K : Type} [Field K] (c : ℕ → K) (n : ℕ) : K :=
  ∑ j ∈ Finset.Icc 1 n, c 0 / c j

section Helpers

/-! ### Arithmetic helpers for exponents and powers of 3 -/

private lemma card_filter_not_three_dvd (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.range (3 ^ m)).filter (fun u => ¬ 3 ∣ u)).card = 2 * 3 ^ (m - 1) := by
  have hm' : 3 ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hdiv : (Finset.range (3 ^ m)).filter (fun u => 3 ∣ u) =
      (Finset.range (3 ^ (m - 1))).image (fun r => 3 * r) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hu, r, rfl⟩
      exact ⟨r, by omega, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨by omega, ⟨r, rfl⟩⟩
  have hcard_div : ((Finset.range (3 ^ m)).filter (fun u => 3 ∣ u)).card = 3 ^ (m - 1) := by
    rw [hdiv, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  have hsum : ((Finset.range (3 ^ m)).filter (fun u => 3 ∣ u)).card +
      ((Finset.range (3 ^ m)).filter (fun u => ¬ 3 ∣ u)).card = 3 ^ m := by
    simpa [Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range (3 ^ m)) (fun u => 3 ∣ u)
  rw [hcard_div] at hsum
  omega

private lemma exists_three_pow_mul_not_dvd {i : ℕ} (hi : 1 ≤ i) :
    ∃ k u : ℕ, ¬ 3 ∣ u ∧ i = 3 ^ k * u := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h3 : 3 ∣ i
    · obtain ⟨r, rfl⟩ := h3
      have hr1 : 1 ≤ r := by omega
      have hri : r < 3 * r := by omega
      obtain ⟨k, u, hu, hr⟩ := ih r hri hr1
      exact ⟨k + 1, u, hu, by rw [pow_succ', mul_assoc, ← hr]⟩
    · exact ⟨0, i, h3, by simp⟩

private lemma prod_Ico_three_pow {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) (g : ℕ → M)
    (hfg : ∀ k u, k < n → u < 3 ^ (n - k) → ¬ 3 ∣ u → f (3 ^ k * u) = g k) :
    ∏ i ∈ Finset.Ico 1 (3 ^ n), f i = ∏ k ∈ Finset.range n, g k ^ (2 * 3 ^ (n - k - 1)) := by
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range n).sigma fun k => (Finset.range (3 ^ (n - k))).filter (fun u => ¬ 3 ∣ u)
  have hbij : ∏ p ∈ S, f (3 ^ p.1 * p.2) = ∏ i ∈ Finset.Ico 1 (3 ^ n), f i := by
    refine Finset.prod_bij (fun p _ => 3 ^ p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨k, u⟩ hp
      simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp
      rcases hp with ⟨hk, hu_lt, hu3⟩
      have hu1 : 1 ≤ u := by
        by_contra h0
        have : u = 0 := by omega
        exact hu3 (this ▸ dvd_zero 3)
      have hpow1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
      refine Finset.mem_Ico.mpr ⟨Nat.mul_pos hpow1 hu1, ?_⟩
      calc 3 ^ k * u < 3 ^ k * 3 ^ (n - k) :=
            Nat.mul_lt_mul_of_pos_left hu_lt (by positivity)
        _ = 3 ^ (k + (n - k)) := (pow_add 3 k (n - k)).symm
        _ = 3 ^ n := by rw [Nat.add_sub_cancel' hk.le]
    · rintro ⟨k₁, u₁⟩ hp₁ ⟨k₂, u₂⟩ hp₂ heq
      simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, hu₁⟩
      rcases hp₂ with ⟨_, _, hu₂⟩
      have hk : k₁ = k₂ := by
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · exfalso
          have hsub : 3 ^ k₂ = 3 ^ k₁ * 3 ^ (k₂ - k₁) := by
            rw [← pow_add, Nat.add_sub_cancel' hlt.le]
          rw [hsub, mul_assoc] at heq
          have hu : u₁ = 3 ^ (k₂ - k₁) * u₂ := Nat.eq_of_mul_eq_mul_left (by positivity) heq
          have hdvd : 3 ∣ 3 ^ (k₂ - k₁) := dvd_pow_self 3 (by omega)
          exact hu₁ (hu ▸ dvd_mul_of_dvd_left hdvd u₂)
        · rfl
        · exfalso
          have hsub : 3 ^ k₁ = 3 ^ k₂ * 3 ^ (k₁ - k₂) := by
            rw [← pow_add, Nat.add_sub_cancel' hgt.le]
          rw [hsub, mul_assoc] at heq
          have hu : 3 ^ (k₁ - k₂) * u₁ = u₂ := Nat.eq_of_mul_eq_mul_left (by positivity) heq
          have hdvd : 3 ∣ 3 ^ (k₁ - k₂) := dvd_pow_self 3 (by omega)
          exact hu₂ (hu ▸ dvd_mul_of_dvd_left hdvd u₁)
      subst hk
      have hu : u₁ = u₂ := Nat.eq_of_mul_eq_mul_left (by positivity) heq
      subst hu
      rfl
    · intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hi1, hilt⟩
      obtain ⟨k, u, hu3, rfl⟩ := exists_three_pow_mul_not_dvd hi1
      have hu1 : 1 ≤ u := by
        by_contra h0
        have : u = 0 := by omega
        exact hu3 (this ▸ dvd_zero 3)
      have hk_lt : k < n := by
        by_contra hge
        have h1 : 3 ^ n ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 3 ^ k ≤ 3 ^ k * u := Nat.le_mul_of_pos_right _ hu1
        omega
      have hu_lt : u < 3 ^ (n - k) := by
        have heq : 3 ^ n = 3 ^ k * 3 ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk_lt.le]
        rw [heq] at hilt
        exact Nat.lt_of_mul_lt_mul_left hilt
      refine ⟨⟨k, u⟩, ?_, rfl⟩
      simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
      exact ⟨hk_lt, hu_lt, hu3⟩
  rw [← hbij, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  have hinner :
      ∏ u ∈ (Finset.range (3 ^ (n - k))).filter (fun u => ¬ 3 ∣ u), f (3 ^ k * u) =
        ∏ _u ∈ (Finset.range (3 ^ (n - k))).filter (fun u => ¬ 3 ∣ u), g k := by
    refine Finset.prod_congr rfl fun u hu => ?_
    rcases Finset.mem_filter.mp hu with ⟨hu_lt, hu3⟩
    exact hfg k u hk_lt (Finset.mem_range.mp hu_lt) hu3
  rw [hinner, Finset.prod_const, card_filter_not_three_dvd (n - k) (by omega)]

private lemma three_not_dvd_total_exp (n : ℕ) :
    ¬ 3 ∣ (3 ^ (n - 1) * 3 ^ (n + 1) + (3 ^ (n + 1) - 1) +
      ∑ k ∈ Finset.range n, 2 * 3 ^ (n - k - 1) * (3 ^ (n + 1) - 3 ^ (n - k))) := by
  have h3pow : 3 ∣ 3 ^ (n + 1) := dvd_pow_self 3 (Nat.succ_ne_zero n)
  have h1 : 3 ∣ 3 ^ (n - 1) * 3 ^ (n + 1) := dvd_mul_of_dvd_right h3pow _
  have h2 : 3 ∣ ∑ k ∈ Finset.range n, 2 * 3 ^ (n - k - 1) * (3 ^ (n + 1) - 3 ^ (n - k)) := by
    refine Finset.dvd_sum fun k hk => ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hnk : 3 ∣ 3 ^ (n - k) := dvd_pow_self 3 (by omega)
    exact dvd_mul_of_dvd_right (Nat.dvd_sub h3pow hnk) _
  intro hdvd
  have h12 : 3 ∣ 3 ^ (n - 1) * 3 ^ (n + 1) + (3 ^ (n + 1) - 1) :=
    (Nat.dvd_add_left h2).mp hdvd
  have hsub : 3 ∣ 3 ^ (n + 1) - 1 := (Nat.dvd_add_right h1).mp h12
  have hpos : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow _ 3 (by decide)
  have h1dvd : 3 ∣ 1 := by
    have : 3 ∣ (3 ^ (n + 1) - 1) + 1 := by rwa [Nat.sub_add_cancel hpos]
    exact (Nat.dvd_add_right hsub).mp this
  omega

/-! ### Valuation lemmas over an algebraically closed valued field of residue characteristic `0` -/

section ValuedFieldCore

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private lemma val_rootOfUnity_eq_one {d : ℕ} (hd : d ≠ 0) {η : K} (hη : η ^ d = 1) :
    v η = 1 := by
  have hpow : v η ^ d = 1 ^ d := by rw [← map_pow, hη, map_one, one_pow]
  exact (pow_left_inj₀ zero_le zero_le hd).mp hpow

private lemma val_one_sub_rootOfUnity_eq_one [IsAlgClosed K] [CharZero K]
    (hres : ∀ m : ℕ, m ≠ 0 → v (m : K) = 1)
    {d : ℕ} (hd : d ≠ 0) {η : K} (hη : η ^ d = 1) (hne : η ≠ 1) :
    v (1 - η) = 1 := by
  have : NeZero d := ⟨hd⟩
  have : NeZero (d : K) := ⟨Nat.cast_ne_zero.mpr hd⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K d
  have hprod : (Polynomial.X ^ d - 1 : Polynomial K) =
      ∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C (ζ ^ i)) := by
    simpa [one_pow] using X_pow_sub_C_eq_prod hζ (Nat.pos_of_ne_zero hd) (one_pow d)
  have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Ico 1 d := by simp
  have hfactor : (Polynomial.X - 1 : Polynomial K) * ∑ k ∈ Finset.range d, Polynomial.X ^ k =
      (Polynomial.X - 1) * ∏ i ∈ Finset.Ico 1 d, (Polynomial.X - Polynomial.C (ζ ^ i)) := by
    rw [mul_comm, geom_sum_mul, hprod, hsplit, Finset.prod_insert h0not, pow_zero, map_one]
  have hX1 : (Polynomial.X - 1 : Polynomial K) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  have hgeom : (∑ k ∈ Finset.range d, Polynomial.X ^ k : Polynomial K) =
      ∏ i ∈ Finset.Ico 1 d, (Polynomial.X - Polynomial.C (ζ ^ i)) :=
    mul_left_cancel₀ hX1 hfactor
  have heval : (d : K) = ∏ i ∈ Finset.Ico 1 d, (1 - ζ ^ i) := by
    have h := congrArg (Polynomial.eval 1) hgeom
    simp [Polynomial.eval_finsetSum, Polynomial.eval_prod] at h
    exact h
  have hval_prod : (1 : Γ) = ∏ i ∈ Finset.Ico 1 d, v (1 - ζ ^ i) := by
    rw [← hres d hd, heval, map_prod]
  have hle_all : ∀ i : ℕ, v (1 - ζ ^ i) ≤ 1 := fun i => by
    have hi : (ζ ^ i) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    exact v.map_sub_le (by rw [map_one]) (val_rootOfUnity_eq_one v hd hi).le
  obtain ⟨i, hi_lt, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη
  have hi_ne : i ≠ 0 := fun h0 => hne (by simp [h0])
  have hi_mem : i ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hi_ne, hi_lt⟩
  have hrest_le : ∏ j ∈ (Finset.Ico 1 d).erase i, v (1 - ζ ^ j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => zero_le) (fun j _ => hle_all j)
  have hge : 1 ≤ v (1 - ζ ^ i) := by
    calc (1 : Γ) = ∏ j ∈ Finset.Ico 1 d, v (1 - ζ ^ j) := hval_prod
      _ = v (1 - ζ ^ i) * ∏ j ∈ (Finset.Ico 1 d).erase i, v (1 - ζ ^ j) :=
          (Finset.mul_prod_erase _ _ hi_mem).symm
      _ ≤ v (1 - ζ ^ i) * 1 := mul_le_mul_of_nonneg_left hrest_le zero_le
      _ = v (1 - ζ ^ i) := mul_one _
  exact le_antisymm (hle_all i) hge

private lemma c_pow_add {c : ℕ → K} (hcs : ∀ j, c (j + 1) ^ 3 = c j) (i k : ℕ) :
    c (i + k) ^ (3 ^ k) = c i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, pow_succ', pow_mul, hcs (i + k), ih]

private lemma c_pow_sub {c : ℕ → K} (hcs : ∀ j, c (j + 1) ^ 3 = c j) {i j : ℕ} (hij : i ≤ j) :
    c j ^ (3 ^ (j - i)) = c i := by
  simpa [Nat.add_sub_cancel' hij] using c_pow_add hcs i (j - i)

private lemma c_pow {ϖ : K} {c : ℕ → K} (hc0 : c 0 = ϖ) (hcs : ∀ j, c (j + 1) ^ 3 = c j)
    (j : ℕ) : c j ^ (3 ^ j) = ϖ := by
  simpa [hc0] using c_pow_sub hcs (Nat.zero_le j)

private lemma c_ne_zero {ϖ : K} (hϖ0 : ϖ ≠ 0) {c : ℕ → K} (hc0 : c 0 = ϖ)
    (hcs : ∀ j, c (j + 1) ^ 3 = c j) (j : ℕ) : c j ≠ 0 := by
  intro h0
  have h := c_pow hc0 hcs j
  rw [h0, zero_pow (by positivity)] at h
  exact hϖ0 h.symm

private lemma val_c_pow {ϖ : K} {c : ℕ → K} (hc0 : c 0 = ϖ) (hcs : ∀ j, c (j + 1) ^ 3 = c j)
    (j : ℕ) : v (c j) ^ (3 ^ j) = v ϖ := by
  rw [← map_pow, c_pow hc0 hcs j]

private lemma val_c_lt_one {ϖ : K} (hϖ1 : v ϖ < 1) {c : ℕ → K} (hc0 : c 0 = ϖ)
    (hcs : ∀ j, c (j + 1) ^ 3 = c j) (j : ℕ) : v (c j) < 1 := by
  by_contra h
  have h1 : 1 ≤ v (c j) := not_lt.mp h
  have hpow : (1 : Γ) ≤ v (c j) ^ (3 ^ j) := one_le_pow₀ h1
  rw [val_c_pow v hc0 hcs j] at hpow
  exact not_le_of_gt hϖ1 hpow

private lemma val_c_strictMono {ϖ : K} (hϖ0 : ϖ ≠ 0) (hϖ1 : v ϖ < 1) {c : ℕ → K}
    (hc0 : c 0 = ϖ) (hcs : ∀ j, c (j + 1) ^ 3 = c j) :
    StrictMono (fun j => v (c j)) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have hpos : 0 < v (c (j + 1)) :=
    zero_lt_iff.mpr (v.ne_zero_iff.mpr (c_ne_zero hϖ0 hc0 hcs (j + 1)))
  have hlt1 : v (c (j + 1)) < 1 := val_c_lt_one v hϖ1 hc0 hcs (j + 1)
  have h3 : v (c j) = v (c (j + 1)) ^ 3 := by rw [← map_pow, hcs j]
  rw [h3]
  simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ hpos hlt1 (by decide : 1 < 3)

private lemma val_div_c_strictAnti {ϖ : K} (hϖ0 : ϖ ≠ 0) (hϖ1 : v ϖ < 1) {c : ℕ → K}
    (hc0 : c 0 = ϖ) (hcs : ∀ j, c (j + 1) ^ 3 = c j) :
    StrictAnti (fun j => v (ϖ / c j)) := by
  intro i j hij
  have hlt : v (c i) < v (c j) := val_c_strictMono v hϖ0 hϖ1 hc0 hcs hij
  have hvi : 0 < v (c i) := zero_lt_iff.mpr (v.ne_zero_iff.mpr (c_ne_zero hϖ0 hc0 hcs i))
  have hvj : 0 < v (c j) := zero_lt_iff.mpr (v.ne_zero_iff.mpr (c_ne_zero hϖ0 hc0 hcs j))
  have hvϖ : 0 < v ϖ := zero_lt_iff.mpr (v.ne_zero_iff.mpr hϖ0)
  dsimp only
  rw [map_div₀, map_div₀]
  exact div_lt_div_of_pos_left hvϖ hvi hlt

private lemma partialSum_sub_eq_sum {ϖ : K} {c : ℕ → K} (hc0 : c 0 = ϖ) {m n : ℕ}
    (hmn : m ≤ n) :
    partialSum c n - partialSum c m = ∑ j ∈ Finset.Icc (m + 1) n, ϖ / c j := by
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have := (Finset.mem_Icc.mp hj1).2
    have := (Finset.mem_Icc.mp hj2).1
    omega
  have hunion : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  unfold partialSum
  rw [hc0, hunion, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma partialSum_succ_sub {ϖ : K} {c : ℕ → K} (hc0 : c 0 = ϖ) (n : ℕ) :
    partialSum c (n + 1) - partialSum c n = ϖ / c (n + 1) := by
  rw [partialSum_sub_eq_sum hc0 (Nat.le_succ n), Finset.Icc_self, Finset.sum_singleton]

private lemma val_partialSum_sub_of_lt {ϖ : K} (hϖ0 : ϖ ≠ 0) (hϖ1 : v ϖ < 1) {c : ℕ → K}
    (hc0 : c 0 = ϖ) (hcs : ∀ j, c (j + 1) ^ 3 = c j) {m M : ℕ} (hmM : m < M) :
    v (partialSum c M - partialSum c m) = v (ϖ / c (m + 1)) := by
  rw [partialSum_sub_eq_sum hc0 hmM.le]
  have hm1 : m + 1 ∈ Finset.Icc (m + 1) M := Finset.mem_Icc.mpr ⟨le_rfl, hmM⟩
  refine v.map_sum_eq_of_lt hm1 fun j hj => ?_
  rcases Finset.mem_sdiff.mp hj with ⟨hjI, hjne⟩
  have hj1 : m + 1 ≤ j := (Finset.mem_Icc.mp hjI).1
  have hjne' : j ≠ m + 1 := Finset.notMem_singleton.mp hjne
  exact val_div_c_strictAnti v hϖ0 hϖ1 hc0 hcs (by omega)

/-- The conjugate `a_n(η) = ∑_{j=1}^n ϖ / (η^{3^{n-j}} c_j)` of `partialSum c n`. -/
private def conjPartialSum (c : ℕ → K) (n : ℕ) (η : K) : K :=
  ∑ j ∈ Finset.Icc 1 n, c 0 / (η ^ (3 ^ (n - j)) * c j)

private lemma conjPartialSum_one (c : ℕ → K) (n : ℕ) :
    conjPartialSum c n 1 = partialSum c n := by
  simp [conjPartialSum, partialSum]

private lemma val_partialSum_sub_conj [IsAlgClosed K] [CharZero K]
    (hres : ∀ m : ℕ, m ≠ 0 → v (m : K) = 1)
    {ϖ : K} (hϖ0 : ϖ ≠ 0) (hϖ1 : v ϖ < 1) {c : ℕ → K} (hc0 : c 0 = ϖ)
    (hcs : ∀ j, c (j + 1) ^ 3 = c j) {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ (3 ^ n))
    {k u : ℕ} (hk : k < n) (hu : ¬ 3 ∣ u) :
    v (partialSum c n - conjPartialSum c n (ζ ^ (3 ^ k * u))) = v (ϖ / c (k + 1)) := by
  let η := ζ ^ (3 ^ k * u)
  have hN : 3 ^ n ≠ 0 := by positivity
  have hterm_eq : partialSum c n - conjPartialSum c n η =
      ∑ j ∈ Finset.Icc 1 n, (ϖ / c j) * (1 - (η ^ (3 ^ (n - j)))⁻¹) := by
    unfold partialSum conjPartialSum
    rw [hc0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hηj : η ^ (3 ^ (n - j)) ≠ 0 :=
      pow_ne_zero _ (pow_ne_zero _ (hζ.ne_zero hN))
    have hcj : c j ≠ 0 := c_ne_zero hϖ0 hc0 hcs j
    field_simp
  rw [hterm_eq]
  have hcop : Nat.Coprime (3 ^ n) u :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hu).pow_left n
  have hpow_one_iff : ∀ j ∈ Finset.Icc 1 n, η ^ (3 ^ (n - j)) = 1 ↔ j ≤ k := by
    intro j hj
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    change (ζ ^ (3 ^ k * u)) ^ (3 ^ (n - j)) = 1 ↔ j ≤ k
    rw [← pow_mul, show 3 ^ k * u * 3 ^ (n - j) = 3 ^ (k + (n - j)) * u by
      rw [pow_add]; ring]
    rw [hζ.pow_eq_one_iff_dvd, hcop.dvd_mul_right,
      Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)]
    omega
  have hk1_mem : k + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hk⟩
  have hη_pow : ∀ j : ℕ, ((η ^ (3 ^ (n - j)))⁻¹) ^ (3 ^ n) = 1 := fun j => by
    rw [inv_pow, ← pow_mul, ← pow_mul,
      show 3 ^ k * u * (3 ^ (n - j) * 3 ^ n) = 3 ^ n * (3 ^ k * u * 3 ^ (n - j)) by ring,
      pow_mul, hζ.pow_eq_one, one_pow, inv_one]
  have hk1_ne : (η ^ (3 ^ (n - (k + 1))))⁻¹ ≠ 1 := by
    rw [inv_ne_one]
    exact mt (hpow_one_iff (k + 1) hk1_mem).mp (by omega)
  have hk1_val : v ((ϖ / c (k + 1)) * (1 - (η ^ (3 ^ (n - (k + 1))))⁻¹)) =
      v (ϖ / c (k + 1)) := by
    rw [map_mul, val_one_sub_rootOfUnity_eq_one v hres hN (hη_pow (k + 1)) hk1_ne, mul_one]
  have hdom := v.map_sum_eq_of_lt (f := fun j => (ϖ / c j) * (1 - (η ^ (3 ^ (n - j)))⁻¹))
    hk1_mem (fun j hj => ?_)
  · exact hdom.trans hk1_val
  · rcases Finset.mem_sdiff.mp hj with ⟨hjI, hjne⟩
    have hjne' : j ≠ k + 1 := Finset.notMem_singleton.mp hjne
    rw [hk1_val]
    rcases lt_or_gt_of_ne hjne' with hlt | hgt
    · have h1 : η ^ (3 ^ (n - j)) = 1 := (hpow_one_iff j hjI).mpr (by omega)
      rw [h1, inv_one, sub_self, mul_zero, map_zero]
      exact zero_lt_iff.mpr (v.ne_zero_iff.mpr (div_ne_zero hϖ0 (c_ne_zero hϖ0 hc0 hcs (k + 1))))
    · have hle1 : v (1 - (η ^ (3 ^ (n - j)))⁻¹) ≤ 1 :=
        v.map_sub_le (by rw [map_one]) (val_rootOfUnity_eq_one v hN (hη_pow j)).le
      calc v ((ϖ / c j) * (1 - (η ^ (3 ^ (n - j)))⁻¹))
          = v (ϖ / c j) * v (1 - (η ^ (3 ^ (n - j)))⁻¹) := map_mul v _ _
        _ ≤ v (ϖ / c j) * 1 := mul_le_mul_of_nonneg_left hle1 zero_le
        _ = v (ϖ / c j) := mul_one _
        _ < v (ϖ / c (k + 1)) := val_div_c_strictAnti v hϖ0 hϖ1 hc0 hcs hgt

private lemma val_b_sub_conj [IsAlgClosed K] [CharZero K]
    (hres : ∀ m : ℕ, m ≠ 0 → v (m : K) = 1)
    {ϖ : K} (hϖ0 : ϖ ≠ 0) (hϖ1 : v ϖ < 1) {c : ℕ → K} (hc0 : c 0 = ϖ)
    (hcs : ∀ j, c (j + 1) ^ 3 = c j) {b : K}
    (hb : ∀ n, v (b - partialSum c n) = v (partialSum c (n + 1) - partialSum c n))
    {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ (3 ^ n))
    {k u : ℕ} (hk : k < n) (hu : ¬ 3 ∣ u) :
    v (b - conjPartialSum c n (ζ ^ (3 ^ k * u))) = v (ϖ / c (k + 1)) := by
  have hsplit : b - conjPartialSum c n (ζ ^ (3 ^ k * u)) =
      (b - partialSum c n) + (partialSum c n - conjPartialSum c n (ζ ^ (3 ^ k * u))) := by ring
  rw [hsplit]
  have h1 : v (b - partialSum c n) = v (ϖ / c (n + 1)) := by
    rw [hb n, partialSum_succ_sub hc0 n]
  have h2 : v (partialSum c n - conjPartialSum c n (ζ ^ (3 ^ k * u))) = v (ϖ / c (k + 1)) :=
    val_partialSum_sub_conj v hres hϖ0 hϖ1 hc0 hcs hζ hk hu
  have hlt : v (b - partialSum c n) <
      v (partialSum c n - conjPartialSum c n (ζ ^ (3 ^ k * u))) := by
    rw [h1, h2]
    exact val_div_c_strictAnti v hϖ0 hϖ1 hc0 hcs (by omega)
  rw [v.map_add_eq_of_lt_right hlt, h2]

private lemma val_div_c_pow_eq {ϖ : K} (hϖ0 : ϖ ≠ 0) {c : ℕ → K} (hc0 : c 0 = ϖ)
    (hcs : ∀ j, c (j + 1) ^ 3 = c j) {m j : ℕ} (hjm : j ≤ m) :
    v (ϖ / c j) ^ (3 ^ m) = v ϖ ^ (3 ^ m - 3 ^ (m - j)) := by
  have hγ0 : v ϖ ≠ 0 := v.ne_zero_iff.mpr hϖ0
  have hcj_pow : v (c j) ^ (3 ^ m) = v ϖ ^ (3 ^ (m - j)) := by
    have hm : 3 ^ m = 3 ^ j * 3 ^ (m - j) := by rw [← pow_add, Nat.add_sub_cancel' hjm]
    rw [hm, pow_mul, val_c_pow v hc0 hcs j]
  have hle : 3 ^ (m - j) ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (Nat.sub_le m j)
  rw [map_div₀, div_pow, hcj_pow]
  conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hγ0)

private lemma exists_mem_subfieldClosure_val_pow [IsAlgClosed K] [CharZero K]
    (hres : ∀ m : ℕ, m ≠ 0 → v (m : K) = 1)
    {ϖ : K} (hϖ0 : ϖ ≠ 0) (hϖ1 : v ϖ < 1) {c : ℕ → K} (hc0 : c 0 = ϖ)
    (hcs : ∀ j, c (j + 1) ^ 3 = c j) {b : K}
    (hb : ∀ n, v (b - partialSum c n) = v (partialSum c (n + 1) - partialSum c n)) (k : ℕ) :
    ∃ y : K, y ∈ Subfield.closure ({ϖ, b} : Set K) ∧ y ≠ 0 ∧ v y ^ (3 ^ k) = v ϖ := by
  let n : ℕ := k + 1
  have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le k)
  let N : ℕ := 3 ^ n
  let M : ℕ := 3 ^ (n - 1)
  have hN : N ≠ 0 := by positivity
  let F₀ : Subfield K := Subfield.closure ({ϖ, b} : Set K)
  have hϖF : ϖ ∈ F₀ := Subfield.subset_closure (by simp)
  have hbF : b ∈ F₀ := Subfield.subset_closure (by simp)
  let ϖ₀ : F₀ := ⟨ϖ, hϖF⟩
  let b₀ : F₀ := ⟨b, hbF⟩
  let f₀ : Polynomial F₀ := Polynomial.X ^ N - Polynomial.C ϖ₀
  let Q₀ : Polynomial F₀ := ∑ j ∈ Finset.Icc 1 n, Polynomial.X ^ (M - 3 ^ (n - j))
  let g₀ : Polynomial F₀ := Polynomial.C b₀ * Polynomial.X ^ M - Polynomial.C ϖ₀ * Q₀
  let y₀ : F₀ := Polynomial.resultant f₀ g₀ N M
  let y_n : K := F₀.subtype y₀
  have hy_n_mem : y_n ∈ F₀ := y₀.property
  let f : Polynomial K := Polynomial.X ^ N - Polynomial.C ϖ
  let Q : Polynomial K := ∑ j ∈ Finset.Icc 1 n, Polynomial.X ^ (M - 3 ^ (n - j))
  let g : Polynomial K := Polynomial.C b * Polynomial.X ^ M - Polynomial.C ϖ * Q
  have hf_map : f₀.map F₀.subtype = f := by
    simp [f₀, f, ϖ₀]
  have hg_map : g₀.map F₀.subtype = g := by
    simp [g₀, g, Q₀, Q, ϖ₀, b₀, Polynomial.map_sum]
  have hy_n_res : y_n = Polynomial.resultant f g N M := by
    change F₀.subtype (Polynomial.resultant f₀ g₀ N M) = _
    rw [← Polynomial.resultant_map_map, hf_map, hg_map]
  have hg_deg : g.natDegree ≤ M := by
    dsimp only [g]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le b _).trans (by simp)
    · refine (Polynomial.natDegree_C_mul_le ϖ _).trans ?_
      refine Polynomial.natDegree_sum_le_of_forall_le (Finset.Icc 1 n)
        (fun j => (Polynomial.X : Polynomial K) ^ (M - 3 ^ (n - j))) fun j _ => ?_
      exact (Polynomial.natDegree_X_pow_le _).trans (Nat.sub_le _ _)
  have : NeZero (N : K) := ⟨Nat.cast_ne_zero.mpr hN⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  have hf_prod : f = ∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (ζ ^ i * c n)) :=
    X_pow_sub_C_eq_prod hζ (Nat.pos_of_ne_zero hN) (c_pow hc0 hcs n)
  have hf_deg : (∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (ζ ^ i * c n))).natDegree = N := by
    rw [← hf_prod]
    exact Polynomial.natDegree_X_pow_sub_C
  have hy_n_prod : y_n = ∏ i ∈ Finset.range N, g.eval (ζ ^ i * c n) := by
    have hres_eq : f.resultant g N M =
        (∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (ζ ^ i * c n))).resultant g
          (∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (ζ ^ i * c n))).natDegree M := by
      rw [hf_prod, hf_deg]
    rw [hy_n_res, hres_eq, Polynomial.resultant_prod_left _ _ _ M
      (by simp only [Polynomial.leadingCoeff_X_sub_C, Finset.prod_const_one]; exact one_ne_zero)
      hg_deg]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ hg_deg]
  have heval_g : ∀ i : ℕ,
      g.eval (ζ ^ i * c n) = (ζ ^ i * c n) ^ M * (b - conjPartialSum c n (ζ ^ i)) := by
    intro i
    let z : K := ζ ^ i * c n
    have hz0 : z ≠ 0 := mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hN)) (c_ne_zero hϖ0 hc0 hcs n)
    have hQ : Q.eval z = ∑ j ∈ Finset.Icc 1 n, z ^ (M - 3 ^ (n - j)) := by
      simp [Q, Polynomial.eval_finsetSum]
    have hconj : z ^ M * conjPartialSum c n (ζ ^ i) = ϖ * Q.eval z := by
      rw [hQ, conjPartialSum, hc0, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
      have hexp_le : 3 ^ (n - j) ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
      have hzpow : z ^ (3 ^ (n - j)) = (ζ ^ i) ^ (3 ^ (n - j)) * c j := by
        dsimp [z]
        rw [mul_pow, c_pow_sub hcs hjn]
      have hzpow0 : z ^ (3 ^ (n - j)) ≠ 0 := pow_ne_zero _ hz0
      rw [← hzpow]
      have hmul : z ^ M = z ^ (M - 3 ^ (n - j)) * z ^ (3 ^ (n - j)) := by
        rw [← pow_add, Nat.sub_add_cancel hexp_le]
      rw [hmul]
      field_simp
    have hg_eval : g.eval z = b * z ^ M - ϖ * Q.eval z := by
      simp [g]
    rw [hg_eval, ← hconj]
    ring
  have hval_yn : v y_n =
      v (c n) ^ (N * M) * v (ϖ / c (n + 1)) *
        ∏ r ∈ Finset.range n, v (ϖ / c (r + 1)) ^ (2 * 3 ^ (n - r - 1)) := by
    rw [hy_n_prod, map_prod]
    have hsplit_term :
        (∏ i ∈ Finset.range N, v (g.eval (ζ ^ i * c n))) =
          (∏ i ∈ Finset.range N, v (c n) ^ M) *
            ∏ i ∈ Finset.range N, v (b - conjPartialSum c n (ζ ^ i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [heval_g i, map_mul, map_pow, map_mul]
      have hζi : (ζ ^ i) ^ N = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      rw [val_rootOfUnity_eq_one v hN hζi, one_mul]
    rw [hsplit_term, Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm M N]
    have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have : 1 ≤ N := Nat.one_le_pow _ 3 (by decide)
      omega
    rw [hrange, Finset.prod_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 N), pow_zero,
      conjPartialSum_one, hb n, partialSum_succ_sub hc0 n, ← mul_assoc]
    congr 1
    exact prod_Ico_three_pow n (fun i => v (b - conjPartialSum c n (ζ ^ i)))
      (fun r => v (ϖ / c (r + 1))) (fun r u hr _ hu =>
        val_b_sub_conj v hres hϖ0 hϖ1 hc0 hcs hb hζ hr hu)
  let E : ℕ :=
    M * 3 ^ (n + 1) + (3 ^ (n + 1) - 1) +
      ∑ r ∈ Finset.range n, 2 * 3 ^ (n - r - 1) * (3 ^ (n + 1) - 3 ^ (n - r))
  have hval_yn_pow : v y_n ^ (3 ^ (n + 1)) = v ϖ ^ E := by
    rw [hval_yn, mul_pow, mul_pow]
    have hpart1 : (v (c n) ^ (N * M)) ^ (3 ^ (n + 1)) = v ϖ ^ (M * 3 ^ (n + 1)) := by
      rw [pow_mul, val_c_pow v hc0 hcs n, ← pow_mul]
    have hpart2 : v (ϖ / c (n + 1)) ^ (3 ^ (n + 1)) = v ϖ ^ (3 ^ (n + 1) - 1) := by
      simpa using val_div_c_pow_eq v hϖ0 hc0 hcs (m := n + 1) (j := n + 1) le_rfl
    have hpart3 :
        (∏ r ∈ Finset.range n, v (ϖ / c (r + 1)) ^ (2 * 3 ^ (n - r - 1))) ^ (3 ^ (n + 1)) =
          v ϖ ^ (∑ r ∈ Finset.range n, 2 * 3 ^ (n - r - 1) * (3 ^ (n + 1) - 3 ^ (n - r))) := by
      rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hr_lt : r < n := Finset.mem_range.mp hr
      rw [← pow_mul, mul_comm (2 * 3 ^ (n - r - 1)), pow_mul,
        val_div_c_pow_eq v hϖ0 hc0 hcs (m := n + 1) (j := r + 1) (by omega), ← pow_mul,
        show n + 1 - (r + 1) = n - r by omega, mul_comm (3 ^ (n + 1) - 3 ^ (n - r))]
    rw [hpart1, hpart2, hpart3, ← pow_add, ← pow_add]
  have hγ0 : v ϖ ≠ 0 := v.ne_zero_iff.mpr hϖ0
  have hy_n0 : y_n ≠ 0 := by
    intro h0
    have h := hval_yn_pow
    rw [h0, map_zero, zero_pow (by positivity)] at h
    exact pow_ne_zero E hγ0 h.symm
  have hcop : Nat.Coprime (3 ^ (n + 1)) E :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (three_not_dvd_total_exp n)).pow_left _
  let s : ℤ := Nat.gcdA (3 ^ (n + 1)) E
  let t : ℤ := Nat.gcdB (3 ^ (n + 1)) E
  have hbez : ((3 ^ (n + 1) : ℕ) : ℤ) * s + (E : ℤ) * t = 1 := by
    have h := Nat.gcd_eq_gcd_ab (3 ^ (n + 1)) E
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  let z : K := ϖ ^ s * y_n ^ t
  have hz_mem : z ∈ F₀ := F₀.mul_mem (F₀.zpow_mem hϖF s) (F₀.zpow_mem hy_n_mem t)
  have hz0 : z ≠ 0 := mul_ne_zero (zpow_ne_zero s hϖ0) (zpow_ne_zero t hy_n0)
  have hvz : v z ^ (3 ^ (n + 1)) = v ϖ := by
    have h1 : (v ϖ ^ s) ^ (3 ^ (n + 1)) = v ϖ ^ (((3 ^ (n + 1) : ℕ) : ℤ) * s) := by
      rw [← zpow_natCast (v ϖ ^ s), ← zpow_mul, mul_comm s]
    have h2 : (v y_n ^ t) ^ (3 ^ (n + 1)) = v ϖ ^ ((E : ℤ) * t) := by
      rw [← zpow_natCast (v y_n ^ t), ← zpow_mul, mul_comm t, zpow_mul, zpow_natCast,
        hval_yn_pow, ← zpow_natCast (v ϖ) E, ← zpow_mul]
    rw [show v z = v ϖ ^ s * v y_n ^ t by simp [z, map_mul, map_zpow₀], mul_pow, h1, h2,
      ← zpow_add₀ hγ0, hbez, zpow_one]
  refine ⟨z ^ 9, F₀.pow_mem hz_mem 9, pow_ne_zero 9 hz0, ?_⟩
  rw [map_pow, ← pow_mul, show 9 * 3 ^ k = 3 ^ (n + 1) by dsimp [n]; ring, hvz]

end ValuedFieldCore

/-! ### Value group is not finitely generated -/

private lemma not_fg_of_divisible_by_three_pow {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (Δ : Subgroup Γˣ) {γ : Γ} (hγ0 : γ ≠ 0) (hγ1 : γ < 1)
    (hmem : Units.mk0 γ hγ0 ∈ Δ)
    (hdiv : ∀ k : ℕ, ∃ u : Γˣ, u ∈ Δ ∧ (u : Γ) ^ (3 ^ k) = γ) :
    ¬ Δ.FG := by
  intro hfg
  let γΔ : Δ := ⟨Units.mk0 γ hγ0, hmem⟩
  have hγΔ_lt : (γΔ : Γˣ) < 1 := hγ1
  obtain ⟨h, hh⟩ := exists_hom_pos Δ hfg {γΔ} (fun x hx => by
    rw [Finset.mem_singleton.mp hx]
    exact hγΔ_lt)
  have hm_pos : 0 < Multiplicative.toAdd (h γΔ) := hh γΔ (Finset.mem_singleton_self γΔ)
  let m : ℤ := Multiplicative.toAdd (h γΔ)
  let k : ℕ := m.toNat
  obtain ⟨u, hu, hupow⟩ := hdiv k
  have hpowΔ : (⟨u, hu⟩ : Δ) ^ (3 ^ k) = γΔ := by
    apply Subtype.ext
    apply Units.ext
    simpa [γΔ] using hupow
  have hmul : ((3 ^ k : ℕ) : ℤ) * Multiplicative.toAdd (h ⟨u, hu⟩) = m := by
    have hmap : Multiplicative.toAdd (h ((⟨u, hu⟩ : Δ) ^ (3 ^ k))) = m :=
      congrArg (fun x => Multiplicative.toAdd (h x)) hpowΔ
    rw [map_pow, toAdd_pow, nsmul_eq_mul] at hmap
    exact hmap
  have hdvd : ((3 ^ k : ℕ) : ℤ) ∣ m := ⟨Multiplicative.toAdd (h ⟨u, hu⟩), hmul.symm⟩
  have hle : ((3 ^ k : ℕ) : ℤ) ≤ m := Int.le_of_dvd hm_pos hdvd
  have hk_eq : (k : ℤ) = m := Int.toNat_of_nonneg hm_pos.le
  have hle_nat : 3 ^ k ≤ k := by exact_mod_cast (hk_eq.symm ▸ hle)
  exact not_lt_of_ge hle_nat (Nat.lt_pow_self (by decide : 1 < 3))

/-! ### Existence of a model with a pseudo-limit `b` -/

private lemma exists_cube_root {K : Type*} [Field K] [IsAlgClosed K] (x : K) :
    ∃ y : K, y ^ 3 = x := by
  let p : Polynomial K := Polynomial.X ^ 3 - Polynomial.C x
  have hdeg : p.degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 3) x]
    decide
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨y, ?_⟩
  rw [Polynomial.IsRoot.def] at hy
  simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hy
  exact sub_eq_zero.mp hy

private lemma exists_pseudoLimit_model :
    ∃ (U : Type) (_ : LRV.Structure U) (_ : U ⊨ Axioms.ACVF) (ϖ b : VFType (M := U))
      (c : ℕ → VFType (M := U)), ModelsTheory ϖ.val ACVFpt ∧ c 0 = ϖ ∧
      (∀ j, c (j + 1) ^ 3 = c j) ∧
      ∀ n, SpecializingHK.PaperI.Section3.ambientValuation (b - partialSum c n) =
        SpecializingHK.PaperI.Section3.ambientValuation (partialSum c (n + 1) - partialSum c n) := by
  obtain ⟨M, sM, hM00⟩ := ACVFQE.Models.exists_model_ACVF00
  have := model_acvf_of_model00 hM00
  have hnorm := SpecialTransformations.Section3.normalized_model00 hM00
  let : LRV.Structure M := CanonicalStructure.normalize (M := M)
  have := model_acvf_of_model00 hnorm
  have hMcan := native_of_canonical (@CanonicalStructure.normalize_isCanonical M sM)
  have : Nonempty M := ⟨iVFZero⟩
  let κ : Cardinal := Order.succ Cardinal.aleph0
  have hreg : κ.IsRegular := Cardinal.isRegular_succ le_rfl
  obtain ⟨U, sU, g, hsat, _⟩ :=
    DiamondIntegral.Section5.MonsterModels.exists_saturated_homogeneous_extension (L := LRV)
      M κ hreg
  have hU00 : U ⊨ Axioms.ACVF00 := (g.theory_model_iff Axioms.ACVF00).mp hnorm
  have : U ⊨ Axioms.ACVF := model_acvf_of_model00 hU00
  have hUcan : U ⊨ SpecialTransformations.Section6.HenselianTheory.canonicalNative :=
    (g.theory_model_iff SpecialTransformations.Section6.HenselianTheory.canonicalNative).mp hMcan
  have hcU : CanonicalStructure.IsCanonical (M := U) := canonical_of_native hUcan
  have hsatAt : MarkerBridge.SatAt LRV U κ := satAt_of_isSat hsat
  have : U ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField :=
    valuedField_of_acvf
  have : IsAlgClosed (VFType (M := U)) := VFAlgClosed.isAlgClosed_vfType
  have : CharZero (VFType (M := U)) := vfCharZero hU00
  have hv_compat (x y : SpecialTransformations.Section6.NativeField.VF U) :
      SpecialTransformations.Section6.NativeValuation.predV x y ↔
        nativeValuation U x ≤ nativeValuation U y :=
    SpecialTransformations.Section3.Values.presentation_compatible
      (nativeVFEquiv U x) (nativeVFEquiv U y)
  obtain ⟨a, ha0, ha1⟩ := SpecialTransformations.Section6.NativeValuation.nontrivial
    (nativeValuation U) hv_compat
  let ϖ : VFType (M := U) := nativeVFEquiv U a
  have hϖ0 : ϖ ≠ 0 := by
    intro h0
    exact ha0 ((nativeVFEquiv U).injective (h0.trans (nativeVFEquiv U).map_zero.symm))
  have hϖ1 : SpecializingHK.PaperI.Section3.ambientValuation ϖ < 1 := ha1
  have hUpt : ModelsTheory ϖ.val ACVFpt :=
    modelsTheory_ACVFpt_of_pointed hcU hU00 hϖ0 hϖ1
  let c : ℕ → VFType (M := U) := Nat.rec ϖ (fun _ prev => (exists_cube_root prev).choose)
  have hc0 : c 0 = ϖ := rfl
  have hcs : ∀ j, c (j + 1) ^ 3 = c j := fun j => (exists_cube_root (c j)).choose_spec
  -- Build the countable type `{y ∈ VF ∧ v(y - a_n) = v(a_{n+1} - a_n) : n : ℕ}` over `A = ℕ ⊕ ℕ`.
  let A : Type := ℕ ⊕ ℕ
  let param : A → U := Sum.elim (fun n => (partialSum c n).val)
    (fun n => (partialSum c (n + 1) - partialSum c n).val)
  have hAcard : Cardinal.mk A < κ := by
    exact (Cardinal.mk_le_aleph0 (α := A)).trans_lt (Order.lt_succ Cardinal.aleph0)
  let yVar : LRV.Term (A ⊕ Unit) := Term.var (Sum.inr ())
  let aTerm (n : ℕ) : LRV.Term (A ⊕ Unit) := Term.var (Sum.inl (Sum.inl n))
  let dTerm (n : ℕ) : LRV.Term (A ⊕ Unit) := Term.var (Sum.inl (Sum.inr n))
  let subTerm (n : ℕ) : LRV.Term (A ⊕ Unit) :=
    Term.func Fn.vfAdd ![yVar, Term.func Fn.vfNeg ![aTerm n] ]
  let rvSub (n : ℕ) : LRV.Term (A ⊕ Unit) := Term.func Fn.rvMap ![subTerm n]
  let rvD (n : ℕ) : LRV.Term (A ⊕ Unit) := Term.func Fn.rvMap ![dTerm n]
  let ψ (n : ℕ) : LRV.Formula (A ⊕ Unit) :=
    Relations.formula₁ (L := LRV) Rel.memVF yVar ⊓
      (Relations.formula₂ (L := LRV) Rel.rvLe (rvD n) (rvSub n) ⊓
       Relations.formula₂ (L := LRV) Rel.rvLe (rvSub n) (rvD n))
  have hψ_iVF (n : ℕ) (x : U) :
      (ψ n).Realize (Sum.elim param (fun _ => x)) → iVF x := by
    intro h
    have h1 := ((Formula.realize_inf (L := LRV) (M := U)).mp h).1
    exact (Formula.realize_rel₁ (L := LRV) (R := Rel.memVF) (t := yVar)
      (v := Sum.elim param (fun _ => x))).mp h1
  have hψ_realize (n : ℕ) (y : VFType (M := U)) :
      (ψ n).Realize (Sum.elim param (fun _ => y.val)) ↔
        SpecializingHK.PaperI.Section3.ambientValuation (y - partialSum c n) =
          SpecializingHK.PaperI.Section3.ambientValuation
            (partialSum c (n + 1) - partialSum c n) := by
    let env : A ⊕ Unit → U := Sum.elim param (fun _ => y.val)
    have hmem : (Relations.formula₁ (L := LRV) Rel.memVF yVar).Realize env ↔ iVF y.val :=
      Formula.realize_rel₁ (L := LRV) (R := Rel.memVF) (t := yVar) (v := env)
    have hrvD_val : (rvD n).realize env = iRv (partialSum c (n + 1) - partialSum c n).val :=
      Term.realize_functions_apply₁ (L := LRV) (f := Fn.rvMap) (t := dTerm n) (v := env)
    have hrvSub_val : (rvSub n).realize env = iRv (y - partialSum c n).val := by
      have h1 : (rvSub n).realize env = iRv ((subTerm n).realize env) :=
        Term.realize_functions_apply₁ (L := LRV) (f := Fn.rvMap) (t := subTerm n) (v := env)
      have hneg : (Term.func Fn.vfNeg ![aTerm n]).realize env = iVFNeg (partialSum c n).val :=
        Term.realize_functions_apply₁ (L := LRV) (f := Fn.vfNeg) (t := aTerm n) (v := env)
      have hadd : (subTerm n).realize env = iVFAdd y.val (iVFNeg (partialSum c n).val) :=
        (Term.realize_functions_apply₂ (L := LRV) (f := Fn.vfAdd)
          (t₁ := yVar) (t₂ := Term.func Fn.vfNeg ![aTerm n]) (v := env)).trans
          (by rw [hneg]; rfl)
      have hsub_eq : (y - partialSum c n).val = iVFAdd y.val (iVFNeg (partialSum c n).val) := by
        rw [sub_eq_add_neg]
        rfl
      rw [h1, hadd, ← hsub_eq]
    change (ψ n).Realize env ↔ _
    simp only [ψ, Formula.realize_inf, hmem]
    constructor
    · rintro ⟨_, hle1, hle2⟩
      refine le_antisymm ?_ ?_
      · rw [← SpecialTransformations.Section3.Values.presentation_compatible]
        change iLe (iRv (partialSum c (n + 1) - partialSum c n).val) (iRv (y - partialSum c n).val)
        rw [← hrvD_val, ← hrvSub_val]
        exact (Formula.realize_rel₂ (L := LRV) (R := Rel.rvLe) (v := env)).mp hle1
      · rw [← SpecialTransformations.Section3.Values.presentation_compatible]
        change iLe (iRv (y - partialSum c n).val) (iRv (partialSum c (n + 1) - partialSum c n).val)
        rw [← hrvD_val, ← hrvSub_val]
        exact (Formula.realize_rel₂ (L := LRV) (R := Rel.rvLe) (v := env)).mp hle2
    · intro heq
      refine ⟨y.property, ?_, ?_⟩
      · refine (Formula.realize_rel₂ (L := LRV) (R := Rel.rvLe) (v := env)).mpr ?_
        change iLe ((rvD n).realize env) ((rvSub n).realize env)
        rw [hrvD_val, hrvSub_val]
        exact (SpecialTransformations.Section3.Values.presentation_compatible _ _).mpr heq.le
      · refine (Formula.realize_rel₂ (L := LRV) (R := Rel.rvLe) (v := env)).mpr ?_
        change iLe ((rvSub n).realize env) ((rvD n).realize env)
        rw [hrvD_val, hrvSub_val]
        exact (SpecialTransformations.Section3.Values.presentation_compatible _ _).mpr heq.ge
  have hfinSat : ∀ q : Set (LRV.Formula (A ⊕ Unit)), q.Finite → q ⊆ Set.range ψ →
      ∃ x : U, ∀ φ ∈ q, φ.Realize (Sum.elim param (fun _ => x)) := by
    intro q hq hqsub
    classical
    let idx (φ : q) : ℕ := (hqsub φ.property).choose
    let M : ℕ :=
      (hq.toFinset.attach.image fun φ => idx ⟨φ.1, hq.mem_toFinset.mp φ.2⟩).sup id + 1
    refine ⟨(partialSum c M).val, fun φ hφ => ?_⟩
    have hidx : ψ (idx ⟨φ, hφ⟩) = φ := (hqsub hφ).choose_spec
    have hlt : idx ⟨φ, hφ⟩ < M := by
      have hmem : idx ⟨φ, hφ⟩ ∈ hq.toFinset.attach.image fun φ =>
          idx ⟨φ.1, hq.mem_toFinset.mp φ.2⟩ :=
        Finset.mem_image.mpr ⟨⟨φ, hq.mem_toFinset.mpr hφ⟩, Finset.mem_attach _ _, rfl⟩
      have hle : idx ⟨φ, hφ⟩ ≤
          (hq.toFinset.attach.image fun φ => idx ⟨φ.1, hq.mem_toFinset.mp φ.2⟩).sup id :=
        Finset.le_sup (f := id) hmem
      omega
    rw [← hidx, hψ_realize]
    rw [val_partialSum_sub_of_lt _ hϖ0 hϖ1 hc0 hcs hlt, partialSum_succ_sub hc0]
  obtain ⟨x, hx⟩ := hsatAt A param hAcard (Set.range ψ) hfinSat
  have hxVF : iVF x := hψ_iVF 0 x (hx (ψ 0) ⟨0, rfl⟩)
  let b : VFType (M := U) := ⟨x, hxVF⟩
  refine ⟨U, sU, inferInstance, ϖ, b, c, hUpt, hc0, hcs, fun n => ?_⟩
  exact (hψ_realize n b).mp (hx (ψ n) ⟨n, rfl⟩)

end Helpers

/-- **After Proposition 5.1: the example.** In a model `𝕌` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`, let
`c_0 = ϖ`, `c_{j+1}³ = c_j`, and let `b` be a pseudo-limit of the partial sums `a_n`
(`v(b - a_n) = v(a_{n+1} - a_n)` for all `n`). Then `Γ_F ⊇ ℤ[1/3] v(ϖ)` for `F = VF(𝕊_ϖ⟨b⟩)`: for
every `k` there is a nonzero `y ∈ F` with `v(y)^{3^k} = v(ϖ)`; hence `Γ_F` is not finitely generated.
Moreover such `𝕌`, `c` and `b` exist. -/
theorem remark_5_1_example :
    (∀ {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
        (hc : CanonicalStructure.IsCanonical (M := U)) (ϖ : VFType (M := U)),
        ModelsTheory ϖ.val ACVFpt → ∀ (c : ℕ → VFType (M := U)), c 0 = ϖ →
        (∀ j, c (j + 1) ^ 3 = c j) → ∀ b : VFType (M := U),
        (∀ n, SpecializingHK.PaperI.Section3.ambientValuation (b - partialSum c n) =
          SpecializingHK.PaperI.Section3.ambientValuation
            (partialSum c (n + 1) - partialSum c n)) →
        (∀ k : ℕ, ∃ y : VFType (M := U), y.val ∈ generatedBase hc ϖ.val ![b.val] ∧ y ≠ 0 ∧
          SpecializingHK.PaperI.Section3.ambientValuation y ^ (3 ^ k) =
            SpecializingHK.PaperI.Section3.ambientValuation ϖ) ∧
        ¬ (MonoidWithZeroHom.valueGroup
            ((SpecializingHK.PaperI.Section3.ambientValuation (M := U)).comap
              (SpecialTransformations.Section3.vfDefinableClosureField
                (insert ϖ.val (Set.range ![b.val]))).subtype).toMonoidWithZeroHom).FG) ∧
    ∃ (U : Type) (_ : LRV.Structure U) (_ : U ⊨ Axioms.ACVF) (ϖ b : VFType (M := U))
      (c : ℕ → VFType (M := U)), ModelsTheory ϖ.val ACVFpt ∧ c 0 = ϖ ∧
      (∀ j, c (j + 1) ^ 3 = c j) ∧
      ∀ n, SpecializingHK.PaperI.Section3.ambientValuation (b - partialSum c n) =
        SpecializingHK.PaperI.Section3.ambientValuation (partialSum c (n + 1) - partialSum c n) := by
  refine ⟨?_, exists_pseudoLimit_model⟩
  intro U _ _ hc ϖ hU c hc0 hcs b hb
  obtain ⟨h00, _, hpoint⟩ := (modelsTheory_ACVFpt_iff ϖ.val).mp hU
  have : U ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField :=
    valuedField_of_acvf
  have : IsAlgClosed (VFType (M := U)) := VFAlgClosed.isAlgClosed_vfType
  have : CharZero (VFType (M := U)) := vfCharZero h00
  have hv_compat (x y : SpecialTransformations.Section6.NativeField.VF U) :
      SpecialTransformations.Section6.NativeValuation.predV x y ↔
        nativeValuation U x ≤ nativeValuation U y :=
    SpecialTransformations.Section3.Values.presentation_compatible
      (nativeVFEquiv U x) (nativeVFEquiv U y)
  obtain ⟨a, ha, ha0, ha1⟩ := (models_point_iff_native (nativeValuation U) hv_compat ϖ.val).mp hpoint
  have ha_eq : nativeVFEquiv U a = ϖ := Subtype.ext ha
  have hϖ0 : ϖ ≠ 0 := by
    intro h0
    exact ha0 ((nativeVFEquiv U).injective (ha_eq.trans (h0.trans (nativeVFEquiv U).map_zero.symm)))
  have hϖ1 : SpecializingHK.PaperI.Section3.ambientValuation ϖ < 1 := by
    rw [← ha_eq]
    exact ha1
  have hres : ∀ m : ℕ, m ≠ 0 →
      SpecializingHK.PaperI.Section3.ambientValuation (m : VFType (M := U)) = 1 :=
    fun m hm => SpecialTransformations.Section3.Barycentre.natCast_value_one
      SpecializingHK.PaperI.Section3.ambientValuation
      SpecialTransformations.Section3.Values.presentation_compatible h00 m hm
  let F := SpecialTransformations.Section3.vfDefinableClosureField
    (insert ϖ.val (Set.range ![b.val]))
  have hF₀_le : Subfield.closure ({ϖ, b} : Set (VFType (M := U))) ≤ F :=
    subfieldClosure_le_dclField fun x hx => by
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact Set.mem_insert _ _
      · rw [Set.mem_singleton_iff.mp hx']
        exact Set.mem_insert_of_mem _ ⟨0, rfl⟩
  have hroots : ∀ k : ℕ, ∃ y : VFType (M := U), y ∈ F ∧ y ≠ 0 ∧
      SpecializingHK.PaperI.Section3.ambientValuation y ^ (3 ^ k) =
        SpecializingHK.PaperI.Section3.ambientValuation ϖ := fun k => by
    obtain ⟨y, hyF₀, hy0, hypow⟩ :=
      exists_mem_subfieldClosure_val_pow SpecializingHK.PaperI.Section3.ambientValuation
        hres hϖ0 hϖ1 hc0 hcs hb k
    exact ⟨y, hF₀_le hyF₀, hy0, hypow⟩
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨y, hyF, hy0, hypow⟩ := hroots k
    exact ⟨y, ⟨.vf, hyF⟩, hy0, hypow⟩
  · let w := (SpecializingHK.PaperI.Section3.ambientValuation (M := U)).comap F.subtype
    let Δ := MonoidWithZeroHom.valueGroup w.toMonoidWithZeroHom
    have hγ0 : SpecializingHK.PaperI.Section3.ambientValuation ϖ ≠ 0 :=
      (SpecializingHK.PaperI.Section3.ambientValuation).ne_zero_iff.mpr hϖ0
    have hϖF : ϖ ∈ F := hF₀_le (Subfield.subset_closure (by simp))
    have hmem : Units.mk0 (SpecializingHK.PaperI.Section3.ambientValuation ϖ) hγ0 ∈ Δ :=
      MonoidWithZeroHom.mem_valueGroup _ ⟨⟨ϖ, hϖF⟩, rfl⟩
    refine not_fg_of_divisible_by_three_pow Δ hγ0 hϖ1 hmem fun k => ?_
    obtain ⟨y, hyF, hy0, hypow⟩ := hroots k
    have hyval0 : SpecializingHK.PaperI.Section3.ambientValuation y ≠ 0 :=
      (SpecializingHK.PaperI.Section3.ambientValuation).ne_zero_iff.mpr hy0
    exact ⟨Units.mk0 _ hyval0, MonoidWithZeroHom.mem_valueGroup _ ⟨⟨y, hyF⟩, rfl⟩, hypow⟩

end SpecializingHK.PaperIII
