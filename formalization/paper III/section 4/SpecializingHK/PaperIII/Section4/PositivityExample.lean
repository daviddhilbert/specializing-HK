import SpecializingHK.PaperIII.Section4.Positivity
import SpecializingHK.PaperIII.Section4.PositivityExampleAux1
import SpecializingHK.PaperIII.Section4.PositivityExampleAux2
import SpecializingHK.PaperIII.Section4.PositivityExampleAux3
import SpecializingHK.PaperIII.Section4.PositivityExampleAux4

/-!
# §4.5: the example after Proposition 4.17

For `k = ℚ`, `Y = {z^2 + 1 = 0} ⊆ 𝔸^1_ℚ`, `A = red^{-1}(Y) ⊆ 𝒪` and `Φ = 1_A`: `ΦΦ^* = Φ` and
`μ^exp_K(∫_A ΦΦ^*) = 𝕃^{-1/2} [Y, 0]` (`example_4_17_class`), and this class is not a finite sum of
classes `𝕃^r [X, h] [X, h]^*` (`example_4_17_not_sum`): spread out over `ℤ[1/N]`, realize with
`T_{p,ψ}` for primes `p ≡ 3 mod 4` and over `𝔽_{p^2}`, and compare at a place above `2`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open FourierSection3.Bdd (IFn integralIFn)
open FourierSection4.Bdd (valueKCC mulIFn)

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]

/-! ### The example after Proposition 4.17 -/

/-- `Y = {z^2 + 1 = 0} ⊆ 𝔸^1_ℚ` with the phase `0`. -/
def exampleY : ConsPres (ConsSet.pt ℚ) true where
  N := 1
  Z := {x | (MvPolynomial.X 0 ^ 2 + 1 : MvPolynomial (Fin (0 + 1)) ℚ) ∈ x.asIdeal}
  isConstructible := by
    let P : MvPolynomial (Fin (0 + 1)) ℚ := MvPolynomial.X 0 ^ 2 + 1
    change Topology.IsConstructible {x : PrimeSpectrum (MvPolynomial (Fin 1) ℚ) | P ∈ x.asIdeal}
    have hZ : {x : PrimeSpectrum (MvPolynomial (Fin 1) ℚ) | P ∈ x.asIdeal} =
        PrimeSpectrum.zeroLocus {P} := by
      ext x
      simp only [Set.mem_ofPred_eq, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
      rfl
    rw [hZ]
    exact ((PrimeSpectrum.isRetrocompact_zeroLocus_compl (Set.finite_singleton P)).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus {P}).isOpen_compl).of_compl
  liesOver := fun _ _ => Set.mem_univ _
  phase := 0
  phase_zero := fun _ => rfl

/-- **The example after Proposition 4.17, the class.** For `k = ℚ`, `A = red^{-1}(Y) ⊆ 𝒪` (the
`x ∈ 𝒪` with `res(x)^2 + 1 = 0`, that is `v(x^2 + 1) > 0`) and `Φ = 1_A ∈ fn(A, KCC)` (the function
with the value `1` on `A` and `0` outside), `ΦΦ^* = Φ` and `μ^exp_K(∫_A ΦΦ^*) = 𝕃^{-1/2} [Y, 0]`. -/
theorem example_4_17_class (L : LaurentSetting ℚ M) :
    ∃ f : IFn L.SetK 1,
      (∀ x : Fin 1 → DiamondIntegral.Section2.VF M,
        valueKCC f x = if PaperI.Section3.ambientValuation (x 0) ≤ 1 ∧
            PaperI.Section3.ambientValuation (x 0 ^ 2 + 1) < 1 then 1 else 0) ∧
      ∀ f : IFn L.SetK 1,
        (∀ x : Fin 1 → DiamondIntegral.Section2.VF M,
          valueKCC f x = if PaperI.Section3.ambientValuation (x 0) ≤ 1 ∧
              PaperI.Section3.ambientValuation (x 0 ^ 2 + 1) < 1 then 1 else 0) →
        mulIFn L.SetK 1 f (starIFn L.SetK f) = f ∧
        L.muExpK (integralIFn L.SetK 1 (mulIFn L.SetK 1 f (starIFn L.SetK f))) =
          KL _ true (-1 / 2) * Kι _ true exampleY.cls := by
  let Y := residueQuadraticRoots M
  have hY := residueQuadraticRoots_definable L
  let g := redIndicator L Y hY
  have hg (x : Fin 1 → DiamondIntegral.Section2.VF M) :
      valueKCC g x = if PaperI.Section3.ambientValuation (x 0) ≤ 1 ∧
          PaperI.Section3.ambientValuation (x 0 ^ 2 + 1) < 1 then 1 else 0 := by
    rw [valueKCC_redIndicator, mem_redPreimage_quadratic]
    split_ifs <;> rfl
  refine ⟨g, hg, fun f hf => ?_⟩
  have heq : mulIFn L.SetK 1 f (starIFn L.SetK f) = f := by
    apply FourierSection4.Bdd.ifn_ext
    intro x
    rw [FourierSection4.Bdd.valueKCC_mulIFn, starIFn_valueKCC, hf x]
    split_ifs <;> simp
  refine ⟨heq, ?_⟩
  have hf_eq : f = g := FourierSection4.Bdd.ifn_ext fun x => (hf x).trans (hg x).symm
  rw [heq, hf_eq, muExpK_integral_redIndicator]
  congr 2
  let := L.residueAlgebra
  let C := resSet L.hc L.S.model00 L.S.base L.setup_residueField Y hY
  have hC : C = exampleY.set := by
    have hspec := (Classical.choose_spec
      (lemma_4_1_1 L.hc L.S.model00 L.S.base L.setup_residueField Y hY).2).1.2
    have hcarrier : C.carrier = exampleY.set.carrier := by
      refine constructible_eq_of_tuplePoints (k := ℚ) (𝕂 := Res M) (ι := Fin 1) _ _
        C.isConstructible exampleY.isConstructible fun x => (hspec x).symm.trans ?_
      change x 0 ^ 2 + 1 = 0 ↔
        MvPolynomial.aeval x (MvPolynomial.X 0 ^ 2 + 1 : MvPolynomial (Fin 1) ℚ) = 0
      simp
    change (⟨1, C.carrier, C.isConstructible⟩ : ConsSet ℚ) =
      ⟨1, exampleY.set.carrier, exampleY.isConstructible⟩
    congr 1
  change K0.toExp _ (K0.consClass C.toPt) = exampleY.cls
  rw [hC]
  have hproj : exampleY.proj = exampleY.set.toPt := by
    have h : affProj (k := ℚ) 0 1 = affStr ℚ 1 ≫ inv (affStr ℚ 0) := by
      rw [← cancel_mono (affStr ℚ 0), Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact affProj_over 0 1
    change @ConsSet.Hom.mk ℚ _ exampleY.set (ConsSet.pt ℚ) (affProj 0 1) _ _ =
      @ConsSet.Hom.mk ℚ _ exampleY.set (ConsSet.pt ℚ) (affStr ℚ 1 ≫ inv (affStr ℚ 0)) _ _
    congr 1
  change K0.toExp _ (K0.consClass exampleY.set.toPt) =
    K0.push exampleY.proj (K0.phased exampleY.set 0 (fun _ => rfl))
  rw [K0.phased_zero, hproj]
  exact toExp_consClass exampleY.set.toPt

/-- **The example after Proposition 4.17, non-decomposition.** `𝕃^{-1/2} [Y, 0]` is not a finite sum
`∑_i 𝕃^{r_i} [X_i, h_i] [X_i, h_i]^*` of classes of varieties `X_i` over `ℚ` with morphisms
`h_i : X_i → 𝔸^1`. -/
theorem example_4_17_not_sum :
    ¬ ∃ (n : ℕ) (r : Fin n → ℚ) (X : Fin n → Adm (ConsSet.pt ℚ) true),
      KL _ true (-1 / 2) * Kι _ true exampleY.cls =
        ∑ i, KL _ true (r i) * Kι _ true (K0.cls (X i)) *
          KR.star _ (Kι _ true (K0.cls (X i))) := by
  classical
  rintro ⟨n, r, X, h⟩
  obtain ⟨s, P, hP⟩ := PresModel.exists_models_for_varieties X
  let R := Subring.closure (s : Set ℚ)
  have hY : (exampleYModel R).cls = exampleY.cls := by
    apply congrArg ConsPres.cls
    unfold PresModel.toConsPres exampleY
    congr 1
    exact exampleYModel_carrier
  let Y := (ExpModel.lPow (-1 / 2) : ExpModel R 0).mul (ExpModel.ofPresentation (exampleYModel R))
  let Q := ExpModel.sumFin fun i =>
    let A := ExpModel.ofPresentation (P i)
    ((ExpModel.lPow (r i)).mul A).mul A.star
  have hmodels : Y.cls = Q.cls := by
    simpa only [Y, Q, ExpModel.cls_sumFin, ExpModel.cls_mul, ExpModel.cls_lPow, ExpModel.cls_star,
      ExpModel.cls_ofPresentation, hY, hP] using h
  obtain ⟨u, f, hf, hreal⟩ := ExpModel.T_eq_of_cls_eq Y Q hmodels
  obtain ⟨p, hp, hp4, φ, hφ⟩ := exists_prime_specialization s u f hf
  let : Fact p.Prime := ⟨hp⟩
  let E := GaloisField p 2
  let : Fintype E := Fintype.ofFinite E
  let j := algebraMap (ZMod p) E
  let inc := Subring.inclusion (Subring.le_extend R u)
  let φ₀ := φ.comp inc
  let φ₁ := j.comp φ
  obtain ⟨ψ, hψ⟩ := exists_zmod_character p
  have h₂ : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => (Nat.le_of_dvd (by decide) hd).not_gt (by omega)
  have realize {F : Type} [Field F] [Fintype F] (g : Subring.extend R u →+* F)
      (hg : g f ≠ 0) (χ : AddChar F ℂ) (hχ : χ ≠ 1) :
      (((Fintype.card F : ℝ) ^ ((-1 / 2 : ℚ) : ℝ) : ℝ) : ℂ) *
          (exampleYModel R).T (g.comp inc) χ Fin.elim0 =
        ∑ i, (((Fintype.card F : ℝ) ^ (r i : ℝ) : ℝ) : ℂ) *
          (P i).T (g.comp inc) χ Fin.elim0 * starRingEnd ℂ ((P i).T (g.comp inc) χ Fin.elim0) := by
    simpa only [Y, Q, ExpModel.T_sumFin, ExpModel.T_mul, ExpModel.T_star, ExpModel.T_lPow,
      ExpModel.T_ofPresentation] using hreal F g hg χ hχ Fin.elim0
  let χ := ψ.mulShift 2
  have hprime := realize φ hφ χ (doubleCharacter_ne_one ψ hψ h₂)
  rw [exampleYModel_T_zmod hp4, mul_zero] at hprime
  have hvanish (i : Fin n) : (P i).T φ₀ χ Fin.elim0 = 0 :=
    PositivityExample.eq_zero_of_weighted_squares (fun _ =>
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _) hprime.symm i
  choose z hz hzi using fun i => presModel_T_trace_even (P i) φ₀ ψ (hvanish i)
  have htrace (i : Fin n) : (P i).T (j.comp φ₀) (traceCharacter ψ) Fin.elim0 = 2 * z i := hzi i
  have hφ₁ : φ₁ f ≠ 0 := (map_ne_zero j).mpr hφ
  have hquad := realize φ₁ hφ₁ (traceCharacter ψ) (traceCharacter_ne_one ψ hψ h₂)
  change _ * (exampleYModel R).T (j.comp φ₀) (traceCharacter ψ) Fin.elim0 =
    ∑ i, _ * (P i).T (j.comp φ₀) (traceCharacter ψ) Fin.elim0 *
      starRingEnd ℂ ((P i).T (j.comp φ₀) (traceCharacter ψ) Fin.elim0) at hquad
  have hcard : Fintype.card E = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p 2 (by decide : (2 : ℕ) ≠ 0)]
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpComplex : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hinv : (p : ℝ) ^ ((2 : ℝ) * ((-1 / 2 : ℚ) : ℝ)) = (p : ℝ)⁻¹ := by
    norm_num [Real.rpow_neg_one]
  simp only [exampleYModel_T_galoisField hp4, htrace, hcard, Nat.cast_pow,
    ← Real.rpow_natCast_mul hpReal.le, Nat.cast_ofNat, hinv, Complex.ofReal_inv,
    Complex.ofReal_natCast] at hquad
  let e (i : Fin n) : ℚ := 2 * r i
  let a (i : Fin n) : ℂ := z i * starRingEnd ℂ (z i)
  have hscaled : (2 : ℂ) / p = 4 * ∑ i, (((p : ℝ) ^ (e i : ℝ) : ℝ) : ℂ) * a i := by
    rw [div_eq_inv_mul, hquad, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [e, a, Rat.cast_mul, Rat.cast_ofNat, map_mul, map_ofNat]
    ring
  have ha (i : Fin n) : IsIntegral ℤ (a i) := (hz i).mul (map_isIntegral_int (starRingEnd ℂ) (hz i))
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  apply PositivityExample.weighted_sum_ne_inv_two_mul hp.pos hpOdd e a ha
  apply mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num)
  rw [← hscaled]
  field_simp
  norm_num

end SpecializingHK.PaperIII.Section4

end
