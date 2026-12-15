import SpecializingHK.PaperIII.Section5.Basic
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# Paper III, Section 5: homomorphisms from residue fields to finite fields (Step 1)

Step 1 of the proof of Proposition 5.1 maps finitely generated subrings `R` of the residue field
(a field of characteristic `0`) to finite fields of large characteristic: statement `(*)` of the
proof. Without the condition on `ū` this needs no estimate: `R[1/N!]` is a nonzero finitely generated
`ℤ`-algebra, so it has a maximal ideal, whose residue field is finite (`ℤ` is a Jacobson ring) of
characteristic prime to `N!`.
-/

set_option autoImplicit false

noncomputable section

namespace SpecializingHK.PaperIII.Section5

private lemma isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases hP0 : P = ⊥
  · subst hP0
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    rw [Ideal.mem_bot]
    by_contra hx0
    have hge : 3 ≤ x * (2 * x) + 1 := by
      rcases lt_or_gt_of_ne hx0 with h | h <;> nlinarith
    rcases Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx (2 * x)) with h | h <;> omega
  · have : P.IsPrime := hP
    have : P.IsMaximal := IsPrime.to_maximal_ideal hP0
    exact Ideal.jacobson_eq_self_of_isMaximal

private lemma finite_and_lt_ringChar_of_finiteType_int
    (F : Type) [Field F] [Algebra ℤ F] [Algebra.FiniteType ℤ F] (N : ℕ)
    (hunit : IsUnit (N.factorial : F)) :
    Finite F ∧ N < ringChar F := by
  have : IsJacobsonRing ℤ := isJacobsonRing_int
  have hfinAlg := finite_of_finite_type_of_isJacobsonRing ℤ F
  have : Module.Finite ℤ F := by
    convert hfinAlg
    exact Subsingleton.elim _ _
  have : Algebra.IsIntegral ℤ F := @Algebra.IsIntegral.of_finite ℤ F _ _ _ hfinAlg
  have hmax : ((⊥ : Ideal F).under ℤ).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := ℤ) (⊥ : Ideal F)
  have hne : (⊥ : Ideal F).under ℤ ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField hmax fun h ↦ by
      obtain ⟨u, hu⟩ := h.mul_inv_cancel (by norm_num : (2 : ℤ) ≠ 0)
      omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hzF : (z : F) = 0 := by
    rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_bot, eq_intCast] at hz
    exact hz
  have hp0 : ringChar F ≠ 0 := by
    intro h0
    have : CharZero F := (CharP.ringChar_zero_iff_CharZero (R := F)).mp h0
    exact hz0 (Int.cast_eq_zero.mp hzF)
  have hp : Nat.Prime (ringChar F) :=
    (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hp0
  have : NeZero (ringChar F) := ⟨hp0⟩
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  have : Module.Finite (ZMod (ringChar F)) F :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar F)) F
  refine ⟨Module.finite_of_finite (ZMod (ringChar F)), ?_⟩
  by_contra hle
  push Not at hle
  have hdvd : ringChar F ∣ N.factorial := Nat.dvd_factorial hp.pos hle
  have hzero : (N.factorial : F) = 0 :=
    (CharP.cast_eq_zero_iff F (ringChar F) N.factorial).mpr hdvd
  exact hunit.ne_zero hzero

private theorem exists_ringHom_finiteField_of_finiteType {R : Type} [CommRing R] [IsDomain R]
    [CharZero R] [Algebra.FiniteType ℤ R] (N : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), N < ringChar F ∧ Nonempty (R →+* F) := by
  let a : R := (N.factorial : R)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  let S := Localization.Away a
  have : IsDomain S :=
    IsLocalization.isDomain_of_le_nonZeroDivisors S
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal S
  have : 𝔪.IsMaximal := h𝔪
  let _ : Field (S ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have hunitS : IsUnit (algebraMap R S a) :=
    IsLocalization.map_units S ⟨a, Submonoid.mem_powers a⟩
  have hunitF : IsUnit (N.factorial : S ⧸ 𝔪) := by
    have h := hunitS.map (Ideal.Quotient.mk 𝔪)
    simp only [a, map_natCast] at h
    exact h
  obtain ⟨hfinF, hchar⟩ := finite_and_lt_ringChar_of_finiteType_int (S ⧸ 𝔪) N hunitF
  exact ⟨S ⧸ 𝔪, inferInstance, hfinF, hchar, ⟨(Ideal.Quotient.mk 𝔪).comp (algebraMap R S)⟩⟩

/-- **Statement `(*)` of Step 1, first part.** A finitely generated subring `R` of a field of
characteristic `0` has, for every `N`, a ring homomorphism to a finite field of characteristic
greater than `N`. -/
theorem exists_ringHom_finiteField {k : Type} [Field k] [CharZero k] (R : Subring k)
    (hR : ∃ s : Finset k, Subring.closure (s : Set k) = R) (N : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), N < ringChar F ∧ Nonempty (R →+* F) := by
  obtain ⟨s, rfl⟩ := hR
  have hfg : (Algebra.adjoin ℤ (s : Set k)).FG := ⟨s, rfl⟩
  have hA : Algebra.FiniteType ℤ (Algebra.adjoin ℤ (s : Set k)) :=
    (Subalgebra.fg_iff_finiteType _).mp hfg
  have : Algebra.FiniteType ℤ (Subring.closure (s : Set k)) :=
    hA.equiv (Subring.closureEquivAdjoinInt (s : Set k)).symm
  exact exists_ringHom_finiteField_of_finiteType (R := Subring.closure (s : Set k)) N

end SpecializingHK.PaperIII.Section5
