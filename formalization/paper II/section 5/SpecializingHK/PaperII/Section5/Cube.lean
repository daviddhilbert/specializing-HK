import SpecializingHK.PaperII.Section5.Analysis
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Paper II, §5.2: Cubes, Lemma 5.5, and equation (5.2)

For an arbitrary nonarchimedean local field `K`, we prove:
* `cubeFacts` (`CubeFacts K`): the cube `cube K a γ` is the translate by `a` of
  `(𝔪_K^{γ+1})^n` and has Haar measure `q_K^{-nγ}`.
* `lemma55` (`Lemma55 K`): the Fourier transform of the indicator function of `cube K a γ`.
* `eq52` (`Eq52 K`): equation (5.2), `𝓕(abs(G)_K)(1_{cube K a γ}) = q_K^{-nγ} (𝐃_{a,γ})_K(ψ)`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ValuativeRel
open scoped ENNReal Pointwise

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI.Section2

section Local

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-! ## Fractional ideals `𝔪_K^m` -/

/-- The fractional ideal `𝔪_K^m = {x ∈ K | val(x) ≥ m}` for `m ∈ ℤ`. -/
def fracIdeal (m : ℤ) : Set K :=
  {x | (m : WithTop ℤ) ≤ ord K x}

theorem ord_mul (x y : K) : ord K (x * y) = ord K x + ord K y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [ord_of_ne_zero (mul_ne_zero hx hy), ord_of_ne_zero hx, ord_of_ne_zero hy,
    ordZ_mul hx hy, WithTop.coe_add]

theorem lt_ord_iff_add_one_le_ord (γ : ℤ) (x : K) :
    (γ : WithTop ℤ) < ord K x ↔ ((γ + 1 : ℤ) : WithTop ℤ) ≤ ord K x := by
  by_cases hx : x = 0
  · simp [hx, WithTop.coe_lt_top]
  · rw [ord_of_ne_zero hx, WithTop.coe_lt_coe, WithTop.coe_le_coe]
    omega

theorem fracIdeal_one : fracIdeal K 1 = maxIdeal K := by
  ext x
  by_cases hx : x = 0
  · simp [fracIdeal, maxIdeal, hx]
  · simp only [fracIdeal, maxIdeal, Set.mem_ofPred_eq, ord_of_ne_zero hx, WithTop.coe_le_coe,
      vL_lt_one_iff hx]
    omega

theorem fracIdeal_zero : fracIdeal K 0 = integers K := by
  ext x
  by_cases hx : x = 0
  · simp [fracIdeal, integers, hx]
  · simp only [fracIdeal, integers, Set.mem_ofPred_eq, ord_of_ne_zero hx, WithTop.coe_le_coe,
      vL_le_one_iff hx]

theorem smul_fracIdeal {c : K} (hc : c ≠ 0) (m : ℤ) :
    c • fracIdeal K m = fracIdeal K (m + ordZ K c) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc]
  simp only [fracIdeal, Set.mem_ofPred_eq, smul_eq_mul]
  by_cases hx : x = 0
  · simp [hx]
  · rw [ord_of_ne_zero (mul_ne_zero (inv_ne_zero hc) hx), ord_of_ne_zero hx,
      ordZ_mul (inv_ne_zero hc) hx, ordZ_inv, WithTop.coe_le_coe, WithTop.coe_le_coe]
    omega

private theorem exists_smul_maxIdeal_eq_fracIdeal (m : ℤ) :
    ∃ c : K, c ≠ 0 ∧ ordZ K c = m - 1 ∧ c • maxIdeal K = fracIdeal K m := by
  obtain ⟨c, hc, hord⟩ := ordZ_surjective (L := K) (m - 1)
  refine ⟨c, hc, hord, ?_⟩
  rw [← fracIdeal_one K, smul_fracIdeal K hc 1, hord]
  congr 1
  omega

theorem isOpen_fracIdeal (m : ℤ) : IsOpen (fracIdeal K m) := by
  obtain ⟨c, hc, _, hEq⟩ := exists_smul_maxIdeal_eq_fracIdeal K m
  rw [← hEq]
  exact (isOpen_maxIdeal K).smul₀ hc

theorem zero_mem_fracIdeal (m : ℤ) : (0 : K) ∈ fracIdeal K m := by
  simp [fracIdeal]

theorem add_mem_fracIdeal {m : ℤ} {x y : K}
    (hx : x ∈ fracIdeal K m) (hy : y ∈ fracIdeal K m) : x + y ∈ fracIdeal K m := by
  obtain ⟨c, _, _, hEq⟩ := exists_smul_maxIdeal_eq_fracIdeal K m
  rw [← hEq] at hx hy ⊢
  obtain ⟨x', hx', rfl⟩ := Set.mem_smul_set.mp hx
  obtain ⟨y', hy', rfl⟩ := Set.mem_smul_set.mp hy
  change vL K x' < 1 at hx'
  change vL K y' < 1 at hy'
  refine Set.mem_smul_set.mpr ⟨x' + y', ?_, smul_add c x' y'⟩
  change vL K (x' + y') < 1
  exact ((vL K).map_add x' y').trans_lt (max_lt hx' hy')

theorem neg_mem_fracIdeal {m : ℤ} {x : K} (hx : x ∈ fracIdeal K m) :
    -x ∈ fracIdeal K m := by
  obtain ⟨c, _, _, hEq⟩ := exists_smul_maxIdeal_eq_fracIdeal K m
  rw [← hEq] at hx ⊢
  obtain ⟨x', hx', rfl⟩ := Set.mem_smul_set.mp hx
  change vL K x' < 1 at hx'
  refine Set.mem_smul_set.mpr ⟨-x', ?_, smul_neg c x'⟩
  change vL K (-x') < 1
  simpa only [Valuation.map_neg] using hx'

theorem cube_eq_pi {n : ℕ} (a : Fin n → K) (γ : ℤ) :
    cube K a γ = Set.univ.pi (fun i => a i +ᵥ fracIdeal K (γ + 1)) := by
  ext x
  simp only [cube, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, neg_add_eq_sub, fracIdeal, lt_ord_iff_add_one_le_ord]

theorem absR_zero : absR K 0 = 0 := by
  simp [absR]

private theorem toReal_q_zpow (k : ℤ) :
    (((q K : ℝ≥0∞) ^ k).toReal : ℂ) = (q K : ℂ) ^ k := by
  rw [← ENNReal.rpow_intCast, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast,
    Real.rpow_intCast, Complex.ofReal_zpow, Complex.ofReal_natCast]

private theorem secondCountableTopology_localField : SecondCountableTopology K := by
  let _ : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  have _ : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup (G := K)
  let _ : (Valued.v (R := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K).comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let _ : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField K (ValuativeRel.ValueGroupWithZero K)
  have _ : ProperSpace K :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  exact secondCountable_of_proper (α := K)

variable [MeasurableSpace K] [BorelSpace K]

theorem measurableSet_fracIdeal (m : ℤ) : MeasurableSet (fracIdeal K m) :=
  (isOpen_fracIdeal K m).measurableSet

theorem haar_fracIdeal (m : ℤ) : haar K (fracIdeal K m) = (q K : ℝ≥0∞) ^ (-(m - 1)) := by
  obtain ⟨c, hc, hord, hEq⟩ := exists_smul_maxIdeal_eq_fracIdeal K m
  rw [← hEq, haar_smul K c hc, haar_maxIdeal K, mul_one, hord]

theorem haar_fracIdeal_add_one (γ : ℤ) :
    haar K (fracIdeal K (γ + 1)) = (q K : ℝ≥0∞) ^ (-γ) := by
  rw [haar_fracIdeal K (γ + 1), add_sub_cancel_right]

/-! ## Cube facts -/

private theorem ennreal_zpow_pow_nat (a : ℝ≥0∞) (ha0 : a ≠ 0) (hat : a ≠ ⊤) (k : ℤ) (n : ℕ) :
    (a ^ k) ^ n = a ^ ((n : ℤ) * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← ENNReal.zpow_add ha0 hat]
    congr 1
    push_cast
    ring

theorem cubeFacts : CubeFacts K := by
  intro n a γ
  constructor
  · ext x
    constructor
    · intro hx
      refine ⟨x - a, fun i => ?_, add_sub_cancel a x⟩
      exact (lt_ord_iff_add_one_le_ord K γ (x i - a i)).mp (hx i)
    · rintro ⟨y, hy, rfl⟩ i
      have hsub : (a + y) i - a i = y i := by
        simp [Pi.add_apply]
      rw [hsub]
      exact (lt_ord_iff_add_one_le_ord K γ (y i)).mpr (hy i)
  · rw [cube_eq_pi K a γ, haarPi_pi K]
    simp only [haar_vadd, haar_fracIdeal_add_one, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hq0 : (q K : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q K)).ne'
    rw [ennreal_zpow_pow_nat (q K : ℝ≥0∞) hq0 (ENNReal.natCast_ne_top _) (-γ) n, mul_neg]

/-! ## Lemma 5.5 -/

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K]
  [BorelSpace K] in
private theorem addChar_map_sum {ι : Type*} (s : Finset ι) (ψ : AddChar K ℂ) (f : ι → K) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  change ψ.toMonoidHom (Multiplicative.ofAdd (∑ i ∈ s, f i)) = _
  rw [ofAdd_sum, map_prod]
  rfl

private theorem integral_fracIdeal_char {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) (γ : ℤ) (z : K) :
    ∫ t, (fracIdeal K (γ + 1)).indicator (fun s => ψ (s * z)) t ∂(haar K) =
      if ((-γ : ℤ) : WithTop ℤ) ≤ ord K z then (q K : ℂ) ^ (-γ) else 0 := by
  split_ifs with hz
  · have htriv : ∀ t ∈ fracIdeal K (γ + 1), ψ (t * z) = 1 := by
      intro t ht
      apply hψ.1
      rw [← fracIdeal_one K]
      change ((1 : ℤ) : WithTop ℤ) ≤ ord K (t * z)
      rw [ord_mul K t z]
      calc ((1 : ℤ) : WithTop ℤ)
          = ((γ + 1 : ℤ) : WithTop ℤ) + ((-γ : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]
            congr 1
            omega
        _ ≤ ord K t + ord K z := add_le_add ht hz
    have hEq :
        (fracIdeal K (γ + 1)).indicator (fun s => ψ (s * z)) =
          (fracIdeal K (γ + 1)).indicator (fun _ => (1 : ℂ)) := by
      ext t
      by_cases ht : t ∈ fracIdeal K (γ + 1)
      · simp [Set.indicator_of_mem ht, htriv t ht]
      · simp [Set.indicator_of_notMem ht]
    rw [hEq, integral_indicator (measurableSet_fracIdeal K (γ + 1)), setIntegral_const,
      Measure.real_def, haar_fracIdeal_add_one K γ, Complex.real_smul, mul_one,
      toReal_q_zpow K (-γ)]
  · have hz0 : z ≠ 0 := by
      rintro rfl
      exact hz (by simp)
    have hzlt : ordZ K z < -γ := by
      rw [ord_of_ne_zero hz0, WithTop.coe_le_coe] at hz
      omega
    obtain ⟨u, hu, hψu⟩ := hψ.2
    let h₀ : K := u * z⁻¹
    have hh₀ : h₀ ∈ fracIdeal K (γ + 1) := by
      change ((γ + 1 : ℤ) : WithTop ℤ) ≤ ord K (u * z⁻¹)
      rw [ord_mul K u z⁻¹, ord_of_ne_zero (inv_ne_zero hz0), ordZ_inv]
      have hu0 : ((0 : ℤ) : WithTop ℤ) ≤ ord K u := by
        rw [← fracIdeal_zero K] at hu
        exact hu
      calc ((γ + 1 : ℤ) : WithTop ℤ)
          ≤ ((0 : ℤ) : WithTop ℤ) + ((-ordZ K z : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add, WithTop.coe_le_coe]
            omega
        _ ≤ ord K u + ((-ordZ K z : ℤ) : WithTop ℤ) := add_le_add_left hu0 _
    have hmul : h₀ * z = u := by
      simp [h₀, inv_mul_cancel_right₀ hz0]
    let J : ℂ := ∫ t, (fracIdeal K (γ + 1)).indicator (fun s => ψ (s * z)) t ∂(haar K)
    have hshift : J = ψ u * J := by
      have hfun :
          (fun t => (fracIdeal K (γ + 1)).indicator (fun s => ψ (s * z)) (h₀ + t)) =
            (fun t => ψ u * (fracIdeal K (γ + 1)).indicator (fun s => ψ (s * z)) t) := by
        ext t
        have hmem : h₀ + t ∈ fracIdeal K (γ + 1) ↔ t ∈ fracIdeal K (γ + 1) := by
          constructor
          · intro h
            have h1 := add_mem_fracIdeal K h (neg_mem_fracIdeal K hh₀)
            simpa only [add_neg_cancel_comm] using h1
          · intro h
            exact add_mem_fracIdeal K hh₀ h
        by_cases ht : t ∈ fracIdeal K (γ + 1)
        · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht, add_mul,
            AddChar.map_add_eq_mul, hmul]
        · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht, mul_zero]
      dsimp only [J]
      conv_lhs =>
        rw [← integral_add_left_eq_self (μ := haar K)
          (fun s => (fracIdeal K (γ + 1)).indicator (fun s => ψ (s * z)) s) h₀,
          hfun, integral_const_mul]
    have hzero : (ψ u - 1) * J = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hψu)

private theorem integral_vadd_fracIdeal_char {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    (b : K) (γ : ℤ) (z : K) :
    ∫ t, (b +ᵥ fracIdeal K (γ + 1)).indicator (fun s => ψ (s * z)) t ∂(haar K) =
      if ((-γ : ℤ) : WithTop ℤ) ≤ ord K z then (q K : ℂ) ^ (-γ) * ψ (b * z) else 0 := by
  rw [← integral_add_left_eq_self (μ := haar K)
    (fun s => (b +ᵥ fracIdeal K (γ + 1)).indicator (fun s => ψ (s * z)) s) b]
  have hfun :
      (fun t => (b +ᵥ fracIdeal K (γ + 1)).indicator (fun s => ψ (s * z)) (b + t)) =
        (fun t => ψ (b * z) * (fracIdeal K (γ + 1)).indicator (fun s => ψ (s * z)) t) := by
    ext t
    have hmem : b + t ∈ b +ᵥ fracIdeal K (γ + 1) ↔ t ∈ fracIdeal K (γ + 1) := by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left]
    by_cases ht : t ∈ fracIdeal K (γ + 1)
    · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht, add_mul,
        AddChar.map_add_eq_mul]
    · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht, mul_zero]
  rw [hfun, integral_const_mul, integral_fracIdeal_char K hψ γ z]
  split_ifs <;> ring

theorem lemma55 : Lemma55 K := by
  intro ψ hψ n a γ y
  unfold fourier
  have hintegrand :
      (fun x : Fin n → K => (cube K a γ).indicator (1 : (Fin n → K) → ℂ) x * ψ (dot K x y)) =
        (fun x : Fin n → K =>
          ∏ i : Fin n, (a i +ᵥ fracIdeal K (γ + 1)).indicator (fun s => ψ (s * y i)) (x i)) := by
    ext x
    rw [cube_eq_pi K a γ]
    by_cases hx : x ∈ Set.univ.pi (fun i => a i +ᵥ fracIdeal K (γ + 1))
    · rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul, dot, addChar_map_sum K Finset.univ ψ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx, zero_mul]
      rw [Set.mem_univ_pi] at hx
      push Not at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hintegrand]
  change (∫ x : Fin n → K,
      ∏ i : Fin n, (a i +ᵥ fracIdeal K (γ + 1)).indicator (fun s => ψ (s * y i)) (x i)
        ∂(Measure.pi fun _ : Fin n => haar K)) = _
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod]
  simp_rw [integral_vadd_fracIdeal_char K hψ]
  split_ifs with hy
  · simp_rw [hy, ite_true]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← zpow_natCast, ← zpow_mul, ← addChar_map_sum K Finset.univ ψ]
    unfold qpowC dot
    congr 2
    ring
  · push Not at hy
    obtain ⟨i₀, hi₀⟩ := hy
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp only [not_le.mpr hi₀, ite_false]

/-! ## Equation (5.2) -/

theorem measurableSet_bernY {n : ℕ} (G : MvPolynomial (Fin n) K) (γ : ℤ) :
    MeasurableSet (bernY K G γ) := by
  have _ : SecondCountableTopology K := secondCountableTopology_localField K
  have h1 : MeasurableSet {y : Fin n → K | MvPolynomial.eval y G ≠ 0} :=
    (isOpen_compl_singleton.preimage (MvPolynomial.continuous_eval G)).measurableSet
  have h2 : MeasurableSet {y : Fin n → K | ∀ i, ((-γ : ℤ) : WithTop ℤ) ≤ ord K (y i)} := by
    have hEq :
        {y : Fin n → K | ∀ i, ((-γ : ℤ) : WithTop ℤ) ≤ ord K (y i)} =
          Set.univ.pi (fun _ : Fin n => fracIdeal K (-γ)) := by
      ext y
      simp [fracIdeal]
    rw [hEq]
    exact MeasurableSet.univ_pi fun _ => measurableSet_fracIdeal K (-γ)
  exact h1.inter h2

theorem eq52 : Eq52 K := by
  intro ψ hψ n G _hG a γ
  unfold fourierAbs bernDL
  have hfun :
      (fun y : Fin n → K =>
          fourier K ψ ((cube K a γ).indicator 1) y * (polyAbs K G y : ℂ)) =
        (fun y : Fin n → K =>
          qpowC K n γ *
            (bernY K G γ).indicator (fun y => (polyAbs K G y : ℂ) * ψ (dot K a y)) y) := by
    ext y
    rw [lemma55 K ψ hψ a γ y]
    by_cases hy : y ∈ bernY K G γ
    · rw [Set.indicator_of_mem hy]
      split_ifs with h
      · ring
      · exact absurd hy.2 h
    · rw [Set.indicator_of_notMem hy, mul_zero]
      by_cases hG0 : MvPolynomial.eval y G = 0
      · simp [polyAbs, hG0, absR_zero]
      · have hord : ¬ ∀ i, ((-γ : ℤ) : WithTop ℤ) ≤ ord K (y i) := fun h => hy ⟨hG0, h⟩
        simp only [hord, ite_false, zero_mul]
  rw [hfun, integral_const_mul, integral_indicator (measurableSet_bernY K G γ)]

end Local

end SpecializingHK.PaperII.Section5
