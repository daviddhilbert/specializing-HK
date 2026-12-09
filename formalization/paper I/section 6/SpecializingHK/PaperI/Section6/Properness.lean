import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.LocalField
import SpecializingHK.PaperI.Section4.Syntax

/-!
# Properness of the large-characteristic filter for roots of a polynomial

This module supplies the arithmetic input needed to show that the filter of rooted local fields
of large residue characteristic is proper (`NeBot`), without depending on the `RootedLocalField`
API itself:

1. **Schur's theorem (`exists_prime_dvd_eval`)**: every nonconstant integer polynomial
   `P : Polynomial ℤ` takes nonzero values divisible by arbitrarily large primes.
2. **`p`-adic roots (`exists_padic_root`)**: if `P : Polynomial ℤ` is nonconstant and separable
   over `ℚ` (for instance, irreducible over `ℚ`: `separable_map_rat_of_irreducible`), then for
   every `N : ℕ` there exist a prime `p > N` and a root `x : ℚ_[p]` of `P`, constructed via
   Bézout over `ℚ`, Schur's theorem, and Mathlib's `hensels_lemma`.
3. **The pointed local field `ℚ_[p]` (`padicPointed`)**: packages `(ℚ_[p], p)` as a
   `Section2.PointedLocalField` with carrier `ℚ_[p]` (`padicPointed_carrier`) and residue
   characteristic `p` (`padicPointed_p`).
4. **Combined statement (`exists_padicPointed_root`)**: for every nonconstant `P : Polynomial ℤ`
   separable over `ℚ` and every `N : ℕ`, there exist a prime `p` and a root `x` of `P` in
   `(padicPointed p).carrier` with `N < (padicPointed p).p`.
-/

set_option autoImplicit false

noncomputable section

namespace SpecializingHK.PaperI.Section6

open SpecializingHK.PaperI.Section2

/-! ## 1. Schur's theorem on prime divisors of polynomial values -/

/-- A nonzero integer polynomial cannot vanish on the image of an injective sequence `ℕ → ℤ`. -/
private theorem exists_eval_ne_zero_of_ne_zero {F : Polynomial ℤ} (hF : F ≠ 0)
    (f : ℕ → ℤ) (hf : Function.Injective f) :
    ∃ k : ℕ, F.eval (f k) ≠ 0 := by
  by_contra h
  push Not at h
  have hsub : (Finset.range (F.roots.toFinset.card + 1)).image f ⊆ F.roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF]
    exact h k
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_range] at hcard
  omega

/-- **Schur's theorem.** For every nonconstant integer polynomial `P : Polynomial ℤ`
(`0 < P.natDegree`) and every `N : ℕ`, there exist a prime `p > N` and an integer `n : ℤ`
such that `(p : ℤ) ∣ P.eval n` and `P.eval n ≠ 0`. -/
theorem exists_prime_dvd_eval (P : Polynomial ℤ) (hdeg : 0 < P.natDegree) (N : ℕ) :
    ∃ (p : ℕ) (n : ℤ), p.Prime ∧ N < p ∧ (p : ℤ) ∣ P.eval n ∧ P.eval n ≠ 0 := by
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact lt_irrefl 0 hdeg
  by_cases hc : P.eval 0 = 0
  · obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (N + 1)
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hf_inj : Function.Injective (fun k : ℕ => (k : ℤ) * (p : ℤ)) := by
      intro k₁ k₂ hk
      exact Int.ofNat.inj (mul_right_cancel₀ hp_ne hk)
    obtain ⟨k, hk⟩ := exists_eval_ne_zero_of_ne_zero hP_ne _ hf_inj
    refine ⟨p, (k : ℤ) * (p : ℤ), hp, by omega, ?_, hk⟩
    have hdvd_sub : (k : ℤ) * (p : ℤ) - 0 ∣ P.eval ((k : ℤ) * (p : ℤ)) - P.eval 0 :=
      Polynomial.sub_dvd_eval_sub ((k : ℤ) * (p : ℤ)) 0 P
    rw [sub_zero, hc, sub_zero] at hdvd_sub
    exact dvd_trans (dvd_mul_left (p : ℤ) (k : ℤ)) hdvd_sub
  · set c : ℤ := P.coeff 0 with hc_def
    have hc_ne : c ≠ 0 := by
      rw [hc_def, Polynomial.coeff_zero_eq_eval_zero]
      exact hc
    set M : ℤ := (N.factorial : ℤ) with hM_def
    have hM_ne : M ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hcM_ne : c * M ≠ 0 := mul_ne_zero hc_ne hM_ne
    set L : Polynomial ℤ := Polynomial.C (c * M) * Polynomial.X with hL_def
    set H : Polynomial ℤ :=
      1 + Polynomial.C M * Polynomial.X * (P.divX.comp L) with hH_def
    have hCH : Polynomial.C c * H = P.comp L := by
      conv_rhs => rw [← Polynomial.X_mul_divX_add P]
      simp only [hH_def, hL_def, ← hc_def, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.X_comp, Polynomial.C_comp, map_mul]
      ring
    have hL_deg : L.natDegree = 1 := Polynomial.natDegree_C_mul_X (c * M) hcM_ne
    have hcomp_deg : (P.comp L).natDegree = P.natDegree := by
      rw [Polynomial.natDegree_comp, hL_deg, mul_one]
    have hH_ne : H ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hCH
      rw [← hCH, Polynomial.natDegree_zero] at hcomp_deg
      omega
    have hH_deg : 0 < H.natDegree := by
      have hdeg_eq : (Polynomial.C c * H).natDegree = H.natDegree :=
        Polynomial.natDegree_C_mul hc_ne
      rw [hCH, hcomp_deg] at hdeg_eq
      omega
    have hH_sub_ne : H - 1 ≠ 0 := by
      intro h0
      have h1 : H = 1 := sub_eq_zero.mp h0
      rw [h1, Polynomial.natDegree_one] at hH_deg
      exact lt_irrefl 0 hH_deg
    have hH_add_ne : H + 1 ≠ 0 := by
      intro h0
      have h1 : H = -1 := eq_neg_of_add_eq_zero_left h0
      rw [h1, Polynomial.natDegree_neg, Polynomial.natDegree_one] at hH_deg
      exact lt_irrefl 0 hH_deg
    have hG_ne : (H - 1) * H * (H + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hH_sub_ne hH_ne) hH_add_ne
    obtain ⟨k, hk⟩ :=
      exists_eval_ne_zero_of_ne_zero hG_ne Int.ofNat (fun _ _ h => Int.ofNat.inj h)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_one] at hk
    have hHk_sub_ne : H.eval (k : ℤ) - 1 ≠ 0 := fun h => hk (by simp [h])
    have hHk_ne : H.eval (k : ℤ) ≠ 0 := fun h => hk (by simp [h])
    have hHk_add_ne : H.eval (k : ℤ) + 1 ≠ 0 := fun h => hk (by simp [h])
    have hnatAbs_ne_one : (H.eval (k : ℤ)).natAbs ≠ 1 := by
      intro h1
      rcases Int.natAbs_eq_iff.mp h1 with h | h
      · exact hHk_sub_ne (by omega)
      · exact hHk_add_ne (by omega)
    set p : ℕ := (H.eval (k : ℤ)).natAbs.minFac
    have hp : p.Prime := Nat.minFac_prime hnatAbs_ne_one
    have hp_dvd_H : (p : ℤ) ∣ H.eval (k : ℤ) := Int.natCast_dvd.mpr (Nat.minFac_dvd _)
    have hNp : N < p := by
      by_contra hle
      have hpN : p ≤ N := not_lt.mp hle
      have hp_dvd_M : (p : ℤ) ∣ M := by
        rw [hM_def]
        exact Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hpN)
      have hH_eval :
          H.eval (k : ℤ) = 1 + M * (k : ℤ) * P.divX.eval (L.eval (k : ℤ)) := by
        simp [hH_def, Polynomial.eval_comp]
      have hp_dvd_term : (p : ℤ) ∣ M * (k : ℤ) * P.divX.eval (L.eval (k : ℤ)) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd_M _) _
      have hp_dvd_one : (p : ℤ) ∣ 1 := by
        have hsub : (p : ℤ) ∣ H.eval (k : ℤ) - M * (k : ℤ) * P.divX.eval (L.eval (k : ℤ)) :=
          dvd_sub hp_dvd_H hp_dvd_term
        rwa [hH_eval, add_sub_cancel_right] at hsub
      have hp_dvd_one_nat : p ∣ 1 := by
        have := Int.natCast_dvd_natCast.mp (by simpa using hp_dvd_one : (p : ℤ) ∣ ((1 : ℕ) : ℤ))
        exact this
      exact hp.not_dvd_one hp_dvd_one_nat
    set n : ℤ := L.eval (k : ℤ)
    have hPn : P.eval n = c * H.eval (k : ℤ) := by
      have hev := congr_arg (Polynomial.eval (k : ℤ)) hCH
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp] at hev
      exact hev.symm
    refine ⟨p, n, hp, hNp, ?_, ?_⟩
    · rw [hPn]
      exact dvd_mul_of_dvd_right hp_dvd_H c
    · rw [hPn]
      exact mul_ne_zero hc_ne hHk_ne

/-! ## 2. Separability, integer Bézout, and `p`-adic roots via Hensel's lemma -/

/-- Over `ℚ` (characteristic zero), an integer polynomial whose image in `ℚ[X]` is irreducible
is separable over `ℚ`. -/
theorem separable_map_rat_of_irreducible (P : Polynomial ℤ)
    (hirr : Irreducible (P.map (Int.castRingHom ℚ))) :
    (P.map (Int.castRingHom ℚ)).Separable :=
  hirr.separable

/-- An integer polynomial whose image in `ℚ[X]` is irreducible has positive degree. -/
theorem natDegree_pos_of_irreducible_map_rat (P : Polynomial ℤ)
    (hirr : Irreducible (P.map (Int.castRingHom ℚ))) :
    0 < P.natDegree :=
  lt_of_lt_of_le hirr.natDegree_pos Polynomial.natDegree_map_le

/-- Clearing denominators of a polynomial over `ℚ`: every `f : Polynomial ℚ` becomes an integer
polynomial after multiplying by a positive natural number. -/
private theorem exists_int_poly_mul (f : Polynomial ℚ) :
    ∃ (d : ℕ) (F : Polynomial ℤ), 0 < d ∧ F.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨d₁, F₁, hd₁, hF₁⟩ := hf
    obtain ⟨d₂, F₂, hd₂, hF₂⟩ := hg
    refine ⟨d₁ * d₂, Polynomial.C (d₂ : ℤ) * F₁ + Polynomial.C (d₁ : ℤ) * F₂,
      Nat.mul_pos hd₁ hd₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hF₁, hF₂]
    simp only [Nat.cast_mul, map_mul, map_natCast]
    ring
  | monomial n r =>
    refine ⟨r.den, Polynomial.monomial n r.num, r.den_pos, ?_⟩
    rw [Polynomial.map_monomial, eq_intCast, Polynomial.C_mul_monomial, Rat.den_mul_eq_num]

/-- **Integer Bézout identity.** If `P : Polynomial ℤ` is separable over `ℚ`, then there exist
`A B : Polynomial ℤ` and a nonzero integer `D : ℤ` such that
`A * P + B * P.derivative = Polynomial.C D`. -/
theorem exists_int_bezout_of_separable (P : Polynomial ℤ)
    (hsep : (P.map (Int.castRingHom ℚ)).Separable) :
    ∃ (A B : Polynomial ℤ) (D : ℤ), D ≠ 0 ∧ A * P + B * P.derivative = Polynomial.C D := by
  obtain ⟨a, b, hab⟩ := (Polynomial.separable_def' _).mp hsep
  obtain ⟨d₁, A₁, hd₁, hA₁⟩ := exists_int_poly_mul a
  obtain ⟨d₂, B₁, hd₂, hB₁⟩ := exists_int_poly_mul b
  refine ⟨Polynomial.C (d₂ : ℤ) * A₁, Polynomial.C (d₁ : ℤ) * B₁,
    ((d₁ * d₂ : ℕ) : ℤ), Nat.cast_ne_zero.mpr (Nat.mul_pos hd₁ hd₂).ne', ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA₁, hB₁,
    ← Polynomial.derivative_map]
  simp only [Nat.cast_mul, map_mul, map_natCast]
  have hcomb :
      (d₂ : Polynomial ℚ) * ((d₁ : Polynomial ℚ) * a) * P.map (Int.castRingHom ℚ) +
        (d₁ : Polynomial ℚ) * ((d₂ : Polynomial ℚ) * b) *
          (P.map (Int.castRingHom ℚ)).derivative =
      (d₁ : Polynomial ℚ) * (d₂ : Polynomial ℚ) *
        (a * P.map (Int.castRingHom ℚ) + b * (P.map (Int.castRingHom ℚ)).derivative) := by
    ring
  rw [hcomb, hab, mul_one]

/-- Evaluating an integer polynomial via `aeval` at an integer cast in `ℤ_[p]` agrees with
casting its integer evaluation. -/
private theorem aeval_intCast_padicInt {p : ℕ} [Fact p.Prime] (Q : Polynomial ℤ) (n : ℤ) :
    Q.aeval (n : ℤ_[p]) = ((Q.eval n : ℤ) : ℤ_[p]) := by
  rw [Polynomial.aeval_def]
  have hring : algebraMap ℤ ℤ_[p] = Int.castRingHom ℤ_[p] := RingHom.eq_intCast' _
  rw [hring]
  have h := Polynomial.hom_eval₂ Q (RingHom.id ℤ) (Int.castRingHom ℤ_[p]) n
  simpa only [RingHom.comp_id, Polynomial.eval₂_id, eq_intCast] using h.symm

/-- For every nonconstant `P : Polynomial ℤ` separable over `ℚ` and every `N : ℕ`, there exist
a prime `p > N` and a root `x : ℚ_[p]` of `P`. -/
theorem exists_padic_root (P : Polynomial ℤ) (hdeg : 0 < P.natDegree)
    (hsep : (P.map (Int.castRingHom ℚ)).Separable) (N : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (x : ℚ_[p]),
      N < p ∧ P.eval₂ (Int.castRingHom ℚ_[p]) x = 0 := by
  obtain ⟨A, B, D, hD, hbez⟩ := exists_int_bezout_of_separable P hsep
  obtain ⟨p, n, hp, hNp, hdvd, _⟩ := exists_prime_dvd_eval P hdeg (max N D.natAbs)
  have : Fact p.Prime := ⟨hp⟩
  have hN : N < p := lt_of_le_of_lt (le_max_left _ _) hNp
  have hDlt : D.natAbs < p := lt_of_le_of_lt (le_max_right _ _) hNp
  have hD_ndvd : ¬ ((p : ℤ) ∣ D) := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hD) hDlt (Int.natCast_dvd.mp h)
  have hderiv_ndvd : ¬ ((p : ℤ) ∣ P.derivative.eval n) := by
    intro h
    have hev := congr_arg (Polynomial.eval n) hbez
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
    apply hD_ndvd
    rw [← hev]
    exact dvd_add (dvd_mul_of_dvd_right hdvd _) (dvd_mul_of_dvd_right h _)
  have hnorm_P : ‖P.aeval (n : ℤ_[p])‖ < 1 := by
    rw [aeval_intCast_padicInt, PadicInt.norm_intCast_lt_one_iff]
    exact hdvd
  have hnorm_dP : ‖P.derivative.aeval (n : ℤ_[p])‖ = 1 := by
    rw [aeval_intCast_padicInt]
    have hle : ‖((P.derivative.eval n : ℤ) : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
    have hnotlt : ¬ ‖((P.derivative.eval n : ℤ) : ℤ_[p])‖ < 1 := by
      rwa [PadicInt.norm_intCast_lt_one_iff]
    exact le_antisymm hle (not_lt.mp hnotlt)
  have hnorm : ‖P.aeval (n : ℤ_[p])‖ < ‖P.derivative.aeval (n : ℤ_[p])‖ ^ 2 := by
    rw [hnorm_dP, one_pow]
    exact hnorm_P
  obtain ⟨z, hz, _⟩ := hensels_lemma hnorm
  refine ⟨p, inferInstance, (z : ℚ_[p]), hN, ?_⟩
  let f : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  have hcomp : f.comp (algebraMap ℤ ℤ_[p]) = Int.castRingHom ℚ_[p] := RingHom.eq_intCast' _
  have h := congr_arg f hz
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp, map_zero] at h
  exact h

/-! ## 3. The pointed local field `ℚ_[p]` -/

/-- The pointed local field `(ℚ_[p], p)`, with distinguished point `p ∈ 𝔪_{ℚ_[p]} \ {0}`. -/
def padicPointed (p : ℕ) [Fact p.Prime] : PointedLocalField :=
  let v := vL ℚ_[p]
  have hp_lt : v (p : ℚ_[p]) < 1 := Padic.valuation_p_lt_one v
  have hp_ne : (p : ℚ_[p]) ≠ 0 := fun h =>
    Padic.valuation_p_ne_zero v (by rw [h, map_zero])
  { carrier := ℚ_[p]
    point := (p : ℚ_[p])
    isPoint := ⟨hp_ne, hp_lt⟩ }

/-- The underlying field of `padicPointed p` is definitionally `ℚ_[p]`. -/
theorem padicPointed_carrier (p : ℕ) [Fact p.Prime] :
    (padicPointed p).carrier = ℚ_[p] :=
  rfl

/-- The distinguished point of `padicPointed p` is definitionally `(p : ℚ_[p])`. -/
theorem padicPointed_point (p : ℕ) [Fact p.Prime] :
    (padicPointed p).point = (p : ℚ_[p]) :=
  rfl

/-- The residue characteristic of `padicPointed p` is `p`. -/
theorem padicPointed_p (p : ℕ) [Fact p.Prime] :
    (padicPointed p).p = p := by
  let v := vL ℚ_[p]
  have hp_lt : v (p : ℚ_[p]) < 1 := Padic.valuation_p_lt_one v
  let z : v.valuationSubring := p
  have hz : (z : ℚ_[p]) = p := map_natCast v.valuationSubring.subtype p
  have hzero : (p : IsLocalRing.ResidueField v.valuationSubring) = 0 := by
    have hz0 := (IsLocalRing.residue_eq_zero_iff z).mpr
      ((Valuation.mem_maximalIdeal_iff ℚ_[p] v).mpr (hz.symm ▸ hp_lt))
    rwa [show z = (p : v.valuationSubring) from rfl, map_natCast] at hz0
  have hdvd : (padicPointed p).p ∣ p :=
    (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField v.valuationSubring)
      (padicPointed p).p p).mp hzero
  exact ((Fact.out (p := p.Prime)).dvd_iff_eq (p_prime ℚ_[p]).ne_one).mp hdvd |>.symm

/-! ## 4. Roots in pointed `p`-adic fields of arbitrarily large residue characteristic -/

/-- For every nonconstant `P : Polynomial ℤ` separable over `ℚ` and every `N : ℕ`, there exist a
prime `p` and a root `x` of `P` in `(padicPointed p).carrier` (`= ℚ_[p]`) with
`N < (padicPointed p).p`. -/
theorem exists_padicPointed_root
    (P : Polynomial ℤ) (hdeg : 0 < P.natDegree)
    (hsep : (P.map (Int.castRingHom ℚ)).Separable) (N : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (x : (padicPointed p).carrier),
      N < (padicPointed p).p ∧ P.eval₂ (Int.castRingHom _) x = 0 := by
  obtain ⟨p, hp, x, hNp, hx⟩ := exists_padic_root P hdeg hsep N
  exact ⟨p, hp, x, by rwa [padicPointed_p p], hx⟩

/-- Specialization of `exists_padicPointed_root` to an integer polynomial irreducible over `ℚ`. -/
theorem exists_padicPointed_root_of_irreducible
    (P : Polynomial ℤ) (hirr : Irreducible (P.map (Int.castRingHom ℚ))) (N : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (x : (padicPointed p).carrier),
      N < (padicPointed p).p ∧ P.eval₂ (Int.castRingHom _) x = 0 :=
  exists_padicPointed_root P (natDegree_pos_of_irreducible_map_rat P hirr)
    (separable_map_rat_of_irreducible P hirr) N

end SpecializingHK.PaperI.Section6
