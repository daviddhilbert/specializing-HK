import SpecializingHK.PaperII.Section3.Statements
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

namespace SpecializingHK.PaperII.Section3

open HahnSeries

/-- The curve in Remark 3.4 has only the origin over `ℚ((t))`, and has nonzero
points of arbitrarily large order over `ℝ((t))`. -/
theorem rem34 : Rem34 := by
  constructor
  · intro y₁ y₂ h
    have two_const : (2 : LaurentSeries ℚ) = single 0 (2 : ℚ) := rfl
    have hcoeff := congrArg (fun y : LaurentSeries ℚ => y.leadingCoeff) h
    simp only [two_const, pow_two, leadingCoeff_mul, leadingCoeff_of_single] at hcoeff
    have hy₂ : y₂ = 0 := by
      by_contra hne
      have hlead := leadingCoeff_ne_zero.mpr hne
      have hnot : ¬ IsSquare (2 : ℚ) :=
        (irrational_sqrt_ratCast_iff_of_nonneg (by norm_num)).mp (by
          simpa using irrational_sqrt_two)
      apply hnot
      refine ⟨y₁.leadingCoeff / y₂.leadingCoeff, ?_⟩
      rw [← pow_two, div_pow, eq_comm, div_eq_iff (pow_ne_zero 2 hlead)]
      simpa [pow_two] using hcoeff
    have hy₁ : y₁ = 0 := by
      apply (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
      simpa [hy₂] using h
    exact ⟨hy₁, hy₂⟩
  · intro N
    have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    refine ⟨single N (Real.sqrt 2), single N (1 : ℝ), single_ne_zero hsqrt,
      single_ne_zero one_ne_zero, ?_, (order_single hsqrt).ge,
      (order_single (one_ne_zero : (1 : ℝ) ≠ 0)).ge⟩
    have two_const : (2 : LaurentSeries ℝ) = single 0 (2 : ℝ) := rfl
    rw [two_const, single_pow, single_pow, single_mul_single, zero_add, one_pow, mul_one,
      Real.sq_sqrt (by norm_num)]

end SpecializingHK.PaperII.Section3
