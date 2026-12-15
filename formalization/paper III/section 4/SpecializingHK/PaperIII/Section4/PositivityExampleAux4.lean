import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Polynomial.RationalRoot

set_option autoImplicit false

noncomputable section

namespace SpecializingHK.PaperIII.Section4

namespace PositivityExample

private theorem isIntegral_rpow_nat (p : ℕ) (r : ℚ) (hr : 0 ≤ r) :
    IsIntegral ℤ (((p : ℝ) ^ (r : ℝ) : ℝ) : ℂ) := by
  have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  have hcast : (r : ℝ) * (r.den : ℝ) = (r.num.toNat : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast r.den_ne_zero)]
    exact_mod_cast (Int.toNat_of_nonneg hnum).symm
  apply IsIntegral.of_pow r.pos
  rw [← Complex.ofReal_pow, ← Real.rpow_mul_natCast p.cast_nonneg, hcast,
    Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast, ← Nat.cast_pow]
  exact isIntegral_natCast (p ^ r.num.toNat)

/-- A finite sum of complex squares with strictly positive real weights vanishes only if every
summand inside the squared absolute values vanishes. -/
theorem eq_zero_of_weighted_squares {ι : Type} [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {z : ι → ℂ}
    (h : ∑ i, (w i : ℂ) * z i * starRingEnd ℂ (z i) = 0) (i : ι) : z i = 0 := by
  have hsum : ∑ j, w j * Complex.normSq (z j) = 0 := by
    simpa only [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      ← Complex.ofReal_zero, Complex.ofReal_inj] using h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (hw j).le (Complex.normSq_nonneg _))).mp hsum i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hw i).ne')

/-- For a positive odd integer `p`, half of `1/p` cannot be a finite sum of algebraic integers
weighted by rational powers of `p`. -/
theorem weighted_sum_ne_inv_two_mul {ι : Type} [Fintype ι]
    {p : ℕ} (hp : 0 < p) (hpOdd : Odd p) (r : ι → ℚ) (z : ι → ℂ)
    (hz : ∀ i, IsIntegral ℤ (z i)) :
    (∑ i, (((p : ℝ) ^ (r i : ℝ) : ℝ) : ℂ) * z i) ≠ 1 / (2 * (p : ℂ)) := by
  classical
  intro h
  choose n hn using fun i => exists_nat_ge (-(r i))
  let a := ∑ i, n i
  have ha (i : ι) : 0 ≤ ((a + 1 : ℕ) : ℚ) + r i := by
    have hna : n i ≤ a := Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
    have hna' : (n i : ℚ) ≤ a := by exact_mod_cast hna
    push_cast
    linarith [hn i]
  have hscaled : IsIntegral ℤ (∑ i,
      (((p : ℝ) ^ ((((a + 1 : ℕ) : ℚ) + r i : ℚ) : ℝ) : ℝ) : ℂ) * z i) :=
    IsIntegral.sum _ (fun i _ => (isIntegral_rpow_nat p _ (ha i)).mul (hz i))
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp
  have hpComplex : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Rat.cast_add, Rat.cast_natCast, Real.rpow_add hpReal, Real.rpow_natCast,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, mul_assoc,
    ← Finset.mul_sum, h, pow_succ] at hscaled
  have heq : (p : ℂ) ^ a * ((p : ℂ) * (1 / (2 * (p : ℂ)))) = (p : ℂ) ^ a / 2 := by
    field_simp
  rw [heq] at hscaled
  have hcast : IsIntegral ℤ (((p : ℚ) ^ a / 2 : ℚ) : ℂ) := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hscaled
  have hrat : IsIntegral ℤ ((p : ℚ) ^ a / 2) :=
    isIntegral_ratCast_iff.mp hcast
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
  have hm' : (m : ℚ) * 2 = (p : ℚ) ^ a := (eq_div_iff (by norm_num)).mp (by simpa using hm)
  have hmInt : m * 2 = (p : ℤ) ^ a := by exact_mod_cast hm'
  have hpOddInt : Odd (p : ℤ) := by exact_mod_cast hpOdd
  exact (Int.not_even_iff_odd.mpr hpOddInt.pow) ⟨m, by rw [← hmInt, mul_two]⟩

end PositivityExample

end SpecializingHK.PaperIII.Section4
