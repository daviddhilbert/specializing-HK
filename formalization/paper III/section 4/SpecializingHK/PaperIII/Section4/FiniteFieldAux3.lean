import SpecializingHK.PaperIII.Section4.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Reduction of relations with rational powers to relations with natural powers. -/

set_option autoImplicit false

noncomputable section

open Polynomial

namespace SpecializingHK.PaperIII.Section4

private theorem ratPower_mul_ι {A : Type*} [CommRing A] [Algebra ℤ[X] A] (r : ℚ) (a : A) :
    KR.L A r * KR.ι A a = KRm.of r a := by
  change TensorProduct.tmul ℤ[X] (Lam.L r) (1 : A) *
      TensorProduct.tmul ℤ[X] (1 : Lam) a = TensorProduct.tmul ℤ[X] (Lam.L r) a
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- A relation involving rational powers of the line class gives finitely many relations with
natural powers in the original ring. Any specialization to complex numbers satisfying these
relations with a positive value for the line class also satisfies the original relation. -/
theorem ratPowerSum_specialize {A P : Type*} [CommRing A] [Algebra ℤ[X] A]
    (cls : P → A) (terms : List (ℤ × ℚ × P))
    (h : (terms.map fun t => (t.1 : KR A) * KR.L A t.2.1 * KR.ι A (cls t.2.2)).sum = 0) :
    ∃ (s : Finset ℚ) (l : ℚ → List (ℤ × ℕ × P)),
      (∀ r ∈ s, ((l r).map fun t => (t.1 : A) * (algebraMap ℤ[X] A X) ^ t.2.1 *
        cls t.2.2).sum = 0) ∧
      ∀ (q : ℝ), 0 < q → ∀ w : P → ℂ,
        (∀ r ∈ s, ((l r).map fun t => (t.1 : ℂ) * (q : ℂ) ^ t.2.1 * w t.2.2).sum = 0) →
          (terms.map fun t => (t.1 : ℂ) * ((q ^ (t.2.1 : ℝ) : ℝ) : ℂ) * w t.2.2).sum = 0 := by
  classical
  let term (i : Fin terms.length) := terms.get i
  let frac (i : Fin terms.length) := Int.fract (term i).2.1
  let s : Finset ℚ := Finset.univ.image frac
  let fibre (r : ℚ) : Finset (Fin terms.length) := Finset.univ.filter fun i => frac i = r
  let offset : ℕ := Finset.univ.sup fun i : Fin terms.length => (-⌊(term i).2.1⌋).toNat
  let exponent (i : Fin terms.length) := (⌊(term i).2.1⌋ + (offset : ℤ)).toNat
  have exponent_eq (i : Fin terms.length) :
      frac i + (exponent i : ℚ) = (term i).2.1 + (offset : ℚ) := by
    have hi : (-⌊(term i).2.1⌋).toNat ≤ offset :=
      Finset.le_sup (f := fun j : Fin terms.length => (-⌊(term j).2.1⌋).toNat) (Finset.mem_univ i)
    have hfloor : 0 ≤ ⌊(term i).2.1⌋ + (offset : ℤ) := by omega
    rw [← Int.cast_natCast, show (exponent i : ℤ) = _ from Int.toNat_of_nonneg hfloor,
      Int.cast_add, Int.cast_natCast, ← add_assoc, add_comm (frac i)]
    exact congrArg (· + (offset : ℚ)) (Int.floor_add_fract (term i).2.1)
  have hmaps (i : Fin terms.length) (hi : i ∈ Finset.univ) : frac i ∈ s :=
    Finset.mem_image_of_mem frac hi
  let line := algebraMap ℤ[X] A X
  let coeff (i : Fin terms.length) : A := (term i).1 * line ^ exponent i * cls (term i).2.2
  let a (r : ℚ) : A := ∑ i ∈ fibre r, coeff i
  have grouped :
      ∑ r ∈ s, KRm.of r (a r) = 0 := by
    let summand (i : Fin terms.length) : KR A :=
      (term i).1 * KR.L A (term i).2.1 * KR.ι A (cls (term i).2.2)
    have hs (r : ℚ) : KRm.of r (a r) =
        ∑ i ∈ fibre r, KR.L A offset * summand i := by
      rw [← ratPower_mul_ι]
      dsimp only [a]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hfrac : frac i = r := (Finset.mem_filter.mp hi).2
      simp only [coeff, map_mul, map_intCast, map_pow]
      rw [← KR.L_natCast]
      calc
        _ = (term i).1 * (KR.L A r * KR.L A (exponent i : ℚ)) *
          KR.ι A (cls (term i).2.2) := by ac_rfl
        _ = _ := by
          rw [← KR.L_add, ← hfrac, exponent_eq i, KR.L_add]
          unfold summand
          ac_rfl
    simp_rw [hs]
    rw [Finset.sum_fiberwise_of_maps_to hmaps (fun i => KR.L A offset * summand i),
      ← Finset.mul_sum]
    have hsum : ∑ i, summand i = 0 :=
      (Fin.sum_univ_fun_getElem terms
        (fun t => (t.1 : KR A) * KR.L A t.2.1 * KR.ι A (cls t.2.2))).trans h
    rw [hsum, mul_zero]
  have hfrac (r : ℚ) (hr : r ∈ s) : 0 ≤ r ∧ r < 1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have annihilated := (KRm.sum_eq_zero_iff s hfrac a).mp grouped
  let extra (r : ℚ) : ℕ := if hr : r ∈ s then (annihilated r hr).choose else 0
  have hextra (r : ℚ) (hr : r ∈ s) : line ^ extra r * a r = 0 := by
    simpa only [extra, dite_eq_left hr, Algebra.smul_def, map_pow] using
      (annihilated r hr).choose_spec
  let l (r : ℚ) : List (ℤ × ℕ × P) :=
    (fibre r).toList.map fun i => ((term i).1, exponent i + extra r, (term i).2.2)
  refine ⟨s, l, ?_, ?_⟩
  · intro r hr
    rw [← hextra r hr]
    simp only [l, List.map_map, Finset.sum_map_toList, Function.comp_apply, pow_add]
    dsimp only [a]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (term i).1 * (line ^ exponent i * line ^ extra r) * cls (term i).2.2 =
      line ^ extra r * coeff i
    unfold coeff
    ac_rfl
  · intro q hq w hw
    have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    let val (i : Fin terms.length) : ℂ :=
      (term i).1 * (q : ℂ) ^ exponent i * w (term i).2.2
    have fibre_zero (r : ℚ) (hr : r ∈ s) : ∑ i ∈ fibre r, val i = 0 := by
      have he :
          ((l r).map fun t => (t.1 : ℂ) * (q : ℂ) ^ t.2.1 * w t.2.2).sum =
            (q : ℂ) ^ extra r * ∑ i ∈ fibre r, val i := by
        simp only [l, List.map_map, Finset.sum_map_toList, Function.comp_apply,
          pow_add, Finset.mul_sum, val]
        refine Finset.sum_congr rfl fun _ _ => ?_
        ac_rfl
      have hz := hw r hr
      rw [he, mul_eq_zero] at hz
      exact hz.resolve_left (pow_ne_zero _ hqC)
    let summand (t : ℤ × ℚ × P) : ℂ :=
      (t.1 : ℂ) * ((q ^ (t.2.1 : ℝ) : ℝ) : ℂ) * w t.2.2
    have hsum : (terms.map summand).sum = ∑ i, summand (term i) :=
      (Fin.sum_univ_fun_getElem terms summand).symm
    change (terms.map summand).sum = 0
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero offset hqC)
    rw [hsum, Finset.mul_sum,
      ← Finset.sum_fiberwise_of_maps_to hmaps (fun i => (q : ℂ) ^ offset * summand (term i))]
    refine Finset.sum_eq_zero fun r hr => ?_
    have he : ∑ i ∈ fibre r, (q : ℂ) ^ offset * ((term i).1 *
        ((q ^ ((term i).2.1 : ℝ) : ℝ) : ℂ) * w (term i).2.2) =
          ((q ^ (r : ℝ) : ℝ) : ℂ) * ∑ i ∈ fibre r, val i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have heq : (r : ℝ) + (exponent i : ℝ) = ((term i).2.1 : ℝ) + (offset : ℝ) := by
        have hcast := congrArg (Rat.cast : ℚ → ℝ) (exponent_eq i)
        simpa only [Rat.cast_add, Rat.cast_natCast, (Finset.mem_filter.mp hi).2] using hcast
      calc
        _ = (term i).1 *
            (((q ^ (((term i).2.1 : ℝ) + (offset : ℝ)) : ℝ) : ℂ)) *
            w (term i).2.2 := by
          rw [Real.rpow_add_natCast hq.ne', Complex.ofReal_mul, Complex.ofReal_pow]
          ac_rfl
        _ = _ := by
          rw [← heq, Real.rpow_add_natCast hq.ne', Complex.ofReal_mul, Complex.ofReal_pow]
          unfold val
          ac_rfl
    simpa only [summand, fibre_zero r hr, mul_zero] using he

end SpecializingHK.PaperIII.Section4
