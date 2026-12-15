import SpecializingHK.PaperIII.Section3.KCC
import SpecializingHK.PaperII.Section5.Schwartz

/-!
# Auxiliary local-field lemmas for Proposition 3.7 (2)–(3)

Pure local-field measure theory, cube partitions, Fourier transforms of cube indicators, and shifted
character sums over `L ⧸ 𝔪_L`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical MeasureTheory
open scoped ENNReal Pointwise

namespace SpecializingHK.PaperIII.Section3.UniformAux

open SpecializingHK.PaperI.Section2
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat schwartzBruhat cube fracIdeal dot
  qpowC lemma55 cubeFacts cube_eq_pi isOpen_fracIdeal lt_ord_iff_add_one_le_ord fracIdeal_one
  fracIdeal_zero add_mem_fracIdeal neg_mem_fracIdeal ord_mul)

open private isOpen_cube isClosed_cube isCompact_cube isLocallyConstant_indicator_clopen
  mem_cube_self cube_symm cube_subset_of_mem_of_le cube_eq_of_mem disjoint_cube_of_notMem
  exists_disjoint_cubes_same_union schwartz_eq_sum_cube_indicators
  from SpecializingHK.PaperII.Section5.Schwartz

section CubesAndBoxes

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem cube_mem_iff_vL_lt {n : ℕ} (a : Fin n → K) {c : K} (hc : c ≠ 0) (x : Fin n → K) :
    x ∈ cube K a (ordZ K c) ↔ ∀ i, vL K (x i - a i) < vL K c := by
  refine forall_congr' fun i => ?_
  by_cases h : x i - a i = 0
  · simp [h, zero_lt_iff.mpr ((vL K).ne_zero_iff.mpr hc)]
  · rw [ord_of_ne_zero h, WithTop.coe_lt_coe, vL_lt_iff h hc]

theorem ord_le_iff_vL_le {n : ℕ} {e : K} (he : e ≠ 0) (x : Fin n → K) :
    (∀ i, ord K e ≤ ord K (x i)) ↔ ∀ i, vL K (x i) ≤ vL K e := by
  refine forall_congr' fun i => ?_
  by_cases h : x i = 0
  · simp [h, zero_le]
  · rw [ord_of_ne_zero he, ord_of_ne_zero h, WithTop.coe_le_coe, vL_le_iff h he]

theorem cube_zero_sub_one_eq_box {n : ℕ} {e : K} (he : e ≠ 0) :
    cube K (0 : Fin n → K) (ordZ K e - 1) = {x : Fin n → K | ∀ i, vL K (x i) ≤ vL K e} := by
  ext x
  simp only [cube, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero,
    lt_ord_iff_add_one_le_ord, sub_add_cancel]
  rw [← ord_le_iff_vL_le K he]
  refine forall_congr' fun i => ?_
  rw [ord_of_ne_zero he]

theorem vL_le_of_mem_cube {n : ℕ} {a x : Fin n → K} {c E : K} (hc : c ≠ 0)
    (haE : ∀ i, vL K (a i) ≤ vL K E) (hcE : vL K c ≤ vL K E)
    (hx : x ∈ cube K a (ordZ K c)) :
    ∀ i, vL K (x i) ≤ vL K E := by
  intro i
  have h1 : vL K (x i - a i) < vL K c := (cube_mem_iff_vL_lt K a hc x).mp hx i
  have heq : x i = (x i - a i) + a i := by ring
  rw [heq]
  exact ((vL K).map_add _ _).trans (max_le (h1.le.trans hcE) (haE i))

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem vL_le_inv_of_mul_le_one {r c : K} (hc : c ≠ 0) (hrc : vL K r * vL K c ≤ 1) :
    vL K r ≤ vL K c⁻¹ := by
  have hc0 : vL K c ≠ 0 := (vL K).ne_zero_iff.mpr hc
  rw [map_inv₀]
  calc vL K r = (vL K r * vL K c) * (vL K c)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hc0, mul_one]
    _ ≤ 1 * (vL K c)⁻¹ := mul_le_mul_of_nonneg_right hrc zero_le
    _ = (vL K c)⁻¹ := one_mul _

theorem exists_vL_bound_pair {n : ℕ} (a b : Fin n → K) :
    ∃ e : K, e ≠ 0 ∧ (∀ i, vL K (a i) ≤ vL K e) ∧ (∀ i, vL K (b i) ≤ vL K e) := by
  let g : Fin n → ℤ := fun j => max (-(ordZ K (a j))) 0 + max (-(ordZ K (b j))) 0
  let γ : ℤ := -(∑ j : Fin n, g j)
  obtain ⟨e, he, heγ⟩ := ordZ_surjective (L := K) γ
  refine ⟨e, he, ?_, ?_⟩
  · intro i
    by_cases hi : a i = 0
    · simp [hi, zero_le]
    · rw [vL_le_iff hi he, heγ]
      have h1 : g i ≤ ∑ j : Fin n, g j :=
        Finset.single_le_sum (f := g) (fun j _ => add_nonneg (le_max_right _ 0) (le_max_right _ 0))
          (Finset.mem_univ i)
      have h2 := le_max_left (-(ordZ K (a i))) 0
      have h3 := le_max_right (-(ordZ K (b i))) 0
      dsimp only [γ, g] at h1 ⊢
      omega
  · intro i
    by_cases hi : b i = 0
    · simp [hi, zero_le]
    · rw [vL_le_iff hi he, heγ]
      have h1 : g i ≤ ∑ j : Fin n, g j :=
        Finset.single_le_sum (f := g) (fun j _ => add_nonneg (le_max_right _ 0) (le_max_right _ 0))
          (Finset.mem_univ i)
      have h2 := le_max_right (-(ordZ K (a i))) 0
      have h3 := le_max_left (-(ordZ K (b i))) 0
      dsimp only [γ, g] at h1 ⊢
      omega

theorem exists_vL_bound_with_rad {n : ℕ} (a : Fin n → K) {c : K} (hc : c ≠ 0) :
    ∃ e : K, e ≠ 0 ∧ (∀ i, vL K (a i) ≤ vL K e) ∧ vL K c ≤ vL K e := by
  let g : Fin n → ℤ := fun j => max (-(ordZ K (a j))) 0
  let γ : ℤ := -(max (-(ordZ K c)) 0 + ∑ j : Fin n, g j)
  obtain ⟨e, he, heγ⟩ := ordZ_surjective (L := K) γ
  refine ⟨e, he, ?_, ?_⟩
  · intro i
    by_cases hi : a i = 0
    · simp [hi, zero_le]
    · rw [vL_le_iff hi he, heγ]
      have h1 : g i ≤ ∑ j : Fin n, g j :=
        Finset.single_le_sum (f := g) (fun j _ => le_max_right _ 0) (Finset.mem_univ i)
      have h2 := le_max_left (-(ordZ K (a i))) 0
      have h3 := le_max_right (-(ordZ K c)) 0
      dsimp only [γ, g] at h1 ⊢
      omega
  · rw [vL_le_iff hc he, heγ]
    have h1 : 0 ≤ ∑ j : Fin n, g j :=
      Finset.sum_nonneg fun j _ => le_max_right _ 0
    have h2 := le_max_left (-(ordZ K c)) 0
    dsimp only [γ]
    omega

theorem exists_cube_partition {n : ℕ} (a : Fin n → K) {γ γ' : ℤ} (hγ : γ ≤ γ') :
    ∃ s : Finset (Fin n → K),
      (∀ b ∈ s, b ∈ cube K a γ) ∧
      (∀ b ∈ s, ∀ b' ∈ s, b' ∈ cube K b γ' → b = b') ∧
      (∀ x ∈ cube K a γ, ∃ b ∈ s, x ∈ cube K b γ') := by
  have hcomp : IsCompact (cube K a γ) := isCompact_cube K a γ
  have hcov : cube K a γ ⊆ ⋃ x ∈ cube K a γ, cube K x γ' := fun x hx =>
    Set.mem_biUnion hx (mem_cube_self K x γ')
  obtain ⟨s₀, hs₀sub, hs₀fin, hs₀cov⟩ :=
    hcomp.elim_finite_subcover_image (fun x _ => isOpen_cube K x γ') hcov
  obtain ⟨s, hsU, hsDis⟩ := exists_disjoint_cubes_same_union K γ' hs₀fin.toFinset
  have hs_sub : ∀ b ∈ s, b ∈ cube K a γ := by
    intro b hb
    have hmem : b ∈ ⋃ x ∈ s, cube K x γ' := Set.mem_biUnion hb (mem_cube_self K b γ')
    rw [hsU] at hmem
    obtain ⟨x, hx, hbx⟩ := Set.mem_iUnion₂.mp hmem
    have hxa : x ∈ cube K a γ := hs₀sub (hs₀fin.mem_toFinset.mp hx)
    exact cube_subset_of_mem_of_le K hxa hγ hbx
  refine ⟨s, hs_sub, ?_, ?_⟩
  · intro b hb b' hb' hmem
    by_contra hne
    exact Set.disjoint_left.mp (hsDis b hb b' hb' hne) hmem (mem_cube_self K b' γ')
  · intro x hx
    have hx' : x ∈ ⋃ y ∈ hs₀fin.toFinset, cube K y γ' := by
      simpa only [Set.Finite.mem_toFinset] using hs₀cov hx
    rw [← hsU] at hx'
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨b, hb, hxb⟩

end CubesAndBoxes

section MeasureAndFourier

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

theorem measurableSet_cube {n : ℕ} (a : Fin n → K) (γ : ℤ) : MeasurableSet (cube K a γ) := by
  rw [cube_eq_pi K a γ]
  exact MeasurableSet.univ_pi fun i => ((isOpen_fracIdeal K (γ + 1)).vadd (a i)).measurableSet

theorem dxMeasure_cube_eq {n : ℕ} (a : Fin n → K) (γ : ℤ) :
    dxMeasure K n (cube K a γ) =
      ENNReal.ofReal (qInvSqrt K ^ n) * (q K : ℝ≥0∞) ^ (-(n : ℤ) * γ) := by
  unfold dxMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [(cubeFacts K a γ).2, neg_mul]

theorem dxMeasure_cube_center_indep {n : ℕ} (a : Fin n → K) (γ : ℤ) :
    dxMeasure K n (cube K a γ) = dxMeasure K n (cube K 0 γ) := by
  rw [dxMeasure_cube_eq, dxMeasure_cube_eq]

theorem dxMeasure_cube_ne_top {n : ℕ} (a : Fin n → K) (γ : ℤ) :
    dxMeasure K n (cube K a γ) ≠ ⊤ := by
  rw [dxMeasure_cube_eq]
  have hq0 : (q K : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q K)).ne'
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.zpow_ne_top hq0 (ENNReal.natCast_ne_top _) _)

theorem dxMeasure_cube_toReal_eq {n : ℕ} (a : Fin n → K) (γ : ℤ) :
    (dxMeasure K n (cube K a γ)).toReal =
      qInvSqrt K ^ n * ((q K : ℝ≥0∞) ^ (-(n : ℤ) * γ)).toReal := by
  have hqnn : 0 ≤ qInvSqrt K ^ n :=
    pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) n
  rw [dxMeasure_cube_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hqnn]

theorem dxMeasure_cube_toReal_pos {n : ℕ} (a : Fin n → K) (γ : ℤ) :
    0 < (dxMeasure K n (cube K a γ)).toReal := by
  rw [dxMeasure_cube_toReal_eq]
  have hqpos : 0 < qInvSqrt K ^ n :=
    pow_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.zero_lt_one.trans (one_lt_q K))) _) n
  have hq0 : (q K : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q K)).ne'
  have hzpos : 0 < ((q K : ℝ≥0∞) ^ (-(n : ℤ) * γ)).toReal :=
    ENNReal.toReal_pos (ENNReal.zpow_pos hq0 (ENNReal.natCast_ne_top _) _).ne'
      (ENNReal.zpow_ne_top hq0 (ENNReal.natCast_ne_top _) _)
  exact mul_pos hqpos hzpos

theorem dxMeasure_cube_toReal_complex {n : ℕ} (a : Fin n → K) (γ : ℤ) :
    ((dxMeasure K n (cube K a γ)).toReal : ℂ) =
      ((qInvSqrt K ^ n : ℝ) : ℂ) * qpowC K n γ := by
  rw [dxMeasure_cube_toReal_eq, Complex.ofReal_mul]
  congr 1
  unfold qpowC
  rw [← ENNReal.rpow_intCast, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast,
    Real.rpow_intCast, Complex.ofReal_zpow, Complex.ofReal_natCast, neg_mul]

theorem integral_cube_of_partition_const {n : ℕ} (a : Fin n → K) (γ γ' : ℤ) (hγ : γ ≤ γ')
    (s : Finset (Fin n → K))
    (hsub : ∀ b ∈ s, b ∈ cube K a γ)
    (hdis : ∀ b ∈ s, ∀ b' ∈ s, b' ∈ cube K b γ' → b = b')
    (hcov : ∀ x ∈ cube K a γ, ∃ b ∈ s, x ∈ cube K b γ')
    (f : (Fin n → K) → ℂ)
    (hconst : ∀ b ∈ s, ∀ x ∈ cube K b γ', f x = f b) :
    ∫ x in cube K a γ, f x ∂(dxMeasure K n) =
      ((dxMeasure K n (cube K 0 γ')).toReal : ℂ) * ∑ b ∈ s, f b := by
  have hunion : cube K a γ = ⋃ b ∈ s, cube K b γ' := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · exact hcov x
    · rintro ⟨b, hbs, hxb⟩
      exact cube_subset_of_mem_of_le K (hsub b hbs) hγ hxb
  have hpair : Set.Pairwise (s : Set (Fin n → K)) (fun b b' => Disjoint (cube K b γ') (cube K b' γ')) := by
    intro b hb b' hb' hne
    apply disjoint_cube_of_notMem K
    intro hmem
    exact hne (hdis b' hb' b hb hmem).symm
  have hint : ∀ b ∈ s, IntegrableOn f (cube K b γ') (dxMeasure K n) := by
    intro b hb
    have hcon : Set.EqOn f (fun _ => f b) (cube K b γ') := fun x hx => hconst b hb x hx
    exact (integrableOn_const (dxMeasure_cube_ne_top K b γ')).congr_fun hcon.symm
      (measurableSet_cube K b γ')
  rw [hunion, integral_biUnion_finset s (fun b _ => measurableSet_cube K b γ') hpair hint]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hcon : Set.EqOn f (fun _ => f b) (cube K b γ') := fun x hx => hconst b hb x hx
  rw [setIntegral_congr_fun (measurableSet_cube K b γ') hcon, setIntegral_const,
    Measure.real, dxMeasure_cube_center_indep K b γ', Complex.real_smul]

theorem fourierDx_cubeIndicator_eq (ψ : AddChar K ℂ) (hψ : ψ ∈ Psi K)
    {n : ℕ} (a : Fin n → K) {c : K} (hc : c ≠ 0) (y : Fin n → K) :
    fourierDx K ψ ((cube K a (ordZ K c)).indicator 1) y =
      if ∀ i, vL K (y i) ≤ vL K c⁻¹ then
        ((dxMeasure K n (cube K 0 (ordZ K c))).toReal : ℂ) * ψ (dot K a y)
      else 0 := by
  rw [fourierDx_eq K ψ _ y, lemma55 K ψ hψ a (ordZ K c) y]
  have hiff : (∀ i, ((-(ordZ K c) : ℤ) : WithTop ℤ) ≤ ord K (y i)) ↔
      ∀ i, vL K (y i) ≤ vL K c⁻¹ := by
    rw [← ord_le_iff_vL_le K (inv_ne_zero hc)]
    refine forall_congr' fun i => ?_
    rw [ord_of_ne_zero (inv_ne_zero hc), ordZ_inv]
  by_cases h : ∀ i, vL K (y i) ≤ vL K c⁻¹
  · rw [ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr h) hn),
      ite_eq_left_iff.mpr (fun hn => absurd h hn),
      dxMeasure_cube_toReal_complex K 0 (ordZ K c), mul_assoc]
  · rw [ite_eq_right_iff.mpr (fun hp => absurd (hiff.mp hp) h),
      ite_eq_right_iff.mpr (fun hp => absurd hp h), mul_zero]

theorem fourierDx_cubeIndicator_const_on_cube (ψ : AddChar K ℂ) (hψ : ψ ∈ Psi K)
    {n : ℕ} (a : Fin n → K) {c r : K} (hc : c ≠ 0) (hr : r ≠ 0)
    (hrc : vL K r * vL K c ≤ 1) (hra : ∀ i, vL K r * vL K (a i) ≤ 1)
    (b y : Fin n → K) (hy : y ∈ cube K b (ordZ K r)) :
    fourierDx K ψ ((cube K a (ordZ K c)).indicator 1) y =
      fourierDx K ψ ((cube K a (ordZ K c)).indicator 1) b := by
  rw [fourierDx_cubeIndicator_eq K ψ hψ a hc y, fourierDx_cubeIndicator_eq K ψ hψ a hc b]
  have hyb : ∀ i, vL K (y i - b i) < vL K r := (cube_mem_iff_vL_lt K b hr y).mp hy
  have hrc' : vL K r ≤ vL K c⁻¹ := vL_le_inv_of_mul_le_one K hc hrc
  have hbox_iff : (∀ i, vL K (y i) ≤ vL K c⁻¹) ↔ ∀ i, vL K (b i) ≤ vL K c⁻¹ := by
    refine forall_congr' fun i => ⟨fun h => ?_, fun h => ?_⟩
    · have e : b i = y i - (y i - b i) := by ring
      rw [e]
      exact ((vL K).map_sub _ _).trans (max_le h ((hyb i).le.trans hrc'))
    · have e : y i = (y i - b i) + b i := by ring
      rw [e]
      exact ((vL K).map_add _ _).trans (max_le ((hyb i).le.trans hrc') h)
  by_cases hb : ∀ i, vL K (b i) ≤ vL K c⁻¹
  · have hy' : ∀ i, vL K (y i) ≤ vL K c⁻¹ := hbox_iff.mpr hb
    rw [ite_eq_left_iff.mpr (fun hn => absurd hy' hn),
      ite_eq_left_iff.mpr (fun hn => absurd hb hn)]
    congr 1
    have hdiff : dot K a y - dot K a b ∈ maxIdeal K := by
      change vL K (dot K a y - dot K a b) < 1
      have hsum : dot K a y - dot K a b = ∑ i : Fin n, a i * (y i - b i) := by
        unfold dot
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      refine Valuation.map_sum_lt (vL K) one_ne_zero fun i _ => ?_
      rw [map_mul]
      by_cases hai : a i = 0
      · rw [hai, map_zero, zero_mul]; exact zero_lt_one
      · have hpos : (0 : _) < vL K (a i) := zero_lt_iff.mpr ((vL K).ne_zero_iff.mpr hai)
        calc vL K (a i) * vL K (y i - b i)
            < vL K (a i) * vL K r := mul_lt_mul_of_pos_left (hyb i) hpos
          _ = vL K r * vL K (a i) := mul_comm _ _
          _ ≤ 1 := hra i
    rw [show dot K a y = dot K a b + (dot K a y - dot K a b) by ring,
      AddChar.map_add_eq_mul, hψ.1 _ hdiff, mul_one]
  · have hy' : ¬ ∀ i, vL K (y i) ≤ vL K c⁻¹ := fun h => hb (hbox_iff.mp h)
    rw [ite_eq_right_iff.mpr (fun hp => absurd hp hy'),
      ite_eq_right_iff.mpr (fun hp => absurd hp hb)]

theorem linear_eval_fourierDx_cubeIndicator (ψ : AddChar K ℂ) (hψ : ψ ∈ Psi K)
    {n : ℕ} (T : schwartzBruhat K n →ₗ[ℂ] ℂ)
    (a : Fin n → K) {c r : K} (hc : c ≠ 0) (hr : r ≠ 0)
    (hrc : vL K r * vL K c ≤ 1) (hra : ∀ i, vL K r * vL K (a i) ≤ 1)
    (f : (Fin n → K) → ℂ)
    (hT : ∀ (b : Fin n → K), (∀ i, vL K (b i) ≤ vL K c⁻¹) →
      ∀ (hm : (cube K b (ordZ K r)).indicator 1 ∈ schwartzBruhat K n),
        T ⟨(cube K b (ordZ K r)).indicator 1, hm⟩ = f b)
    (hf : ∀ b y : Fin n → K, (∀ i, vL K (b i) ≤ vL K c⁻¹) → (∀ i, vL K (y i) ≤ vL K c⁻¹) →
      y ∈ cube K b (ordZ K r) → f y = f b)
    (hφ_mem : fourierDx K ψ ((cube K a (ordZ K c)).indicator 1) ∈ schwartzBruhat K n) :
    ((dxMeasure K n (cube K 0 (ordZ K r))).toReal : ℂ) *
      T ⟨fourierDx K ψ ((cube K a (ordZ K c)).indicator 1), hφ_mem⟩ =
    ((dxMeasure K n (cube K 0 (ordZ K c))).toReal : ℂ) *
      ∫ y in {y : Fin n → K | ∀ i, vL K (y i) ≤ vL K c⁻¹}, ψ (dot K a y) * f y ∂(dxMeasure K n) := by
  have hcInv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hrc' : vL K r ≤ vL K c⁻¹ := vL_le_inv_of_mul_le_one K hc hrc
  have hord : ordZ K c⁻¹ - 1 ≤ ordZ K r := by
    have hle : ordZ K c⁻¹ ≤ ordZ K r := (vL_le_iff hr hcInv).mp hrc'
    omega
  obtain ⟨s, hsub, hdis, hcov⟩ :=
    exists_cube_partition K (0 : Fin n → K) hord
  let g : (Fin n → K) → ℂ := fourierDx K ψ ((cube K a (ordZ K c)).indicator 1)
  have hbox_eq : cube K (0 : Fin n → K) (ordZ K c⁻¹ - 1) =
      {y : Fin n → K | ∀ i, vL K (y i) ≤ vL K c⁻¹} :=
    cube_zero_sub_one_eq_box K hcInv
  have hsub' : ∀ b ∈ s, ∀ i, vL K (b i) ≤ vL K c⁻¹ := fun b hb => by
    have := hsub b hb
    rwa [hbox_eq] at this
  have hmem_ind (b : Fin n → K) : (cube K b (ordZ K r)).indicator 1 ∈ schwartzBruhat K n :=
    ⟨isLocallyConstant_indicator_clopen (isOpen_cube K b _) (isClosed_cube K b _)
      (IsLocallyConstant.const 1),
      HasCompactSupport.of_support_subset_isCompact (isCompact_cube K b _)
        Set.support_indicator_subset⟩
  have hdecomp : (⟨g, hφ_mem⟩ : schwartzBruhat K n) =
      ∑ b ∈ s, g b • (⟨(cube K b (ordZ K r)).indicator 1, hmem_ind b⟩ : schwartzBruhat K n) := by
    apply Subtype.ext
    funext y
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hy : ∀ i, vL K (y i) ≤ vL K c⁻¹
    · have hycube : y ∈ cube K (0 : Fin n → K) (ordZ K c⁻¹ - 1) := by rwa [hbox_eq]
      obtain ⟨b, hbs, hyb⟩ := hcov y hycube
      rw [Finset.sum_eq_single b]
      · rw [Set.indicator_of_mem hyb, Pi.one_apply, mul_one]
        exact fourierDx_cubeIndicator_const_on_cube K ψ hψ a hc hr hrc hra b y hyb
      · intro b' hb' hne
        have hyb' : y ∉ cube K b' (ordZ K r) := by
          intro hmem
          have hbb' : b ∈ cube K b' (ordZ K r) :=
            cube_subset_of_mem_of_le K hmem le_rfl (cube_symm K hyb)
          exact hne (hdis b' hb' b hbs hbb')
        rw [Set.indicator_of_notMem hyb', mul_zero]
      · intro h; exact (h hbs).elim
    · have hgy : g y = 0 := by
        dsimp only [g]
        rw [fourierDx_cubeIndicator_eq K ψ hψ a hc y, ite_eq_right_iff.mpr (fun hp => absurd hp hy)]
      rw [hgy]
      symm
      refine Finset.sum_eq_zero fun b hbs => ?_
      have hyb : y ∉ cube K b (ordZ K r) := by
        intro hmem
        have := cube_subset_of_mem_of_le K (hsub b hbs) hord hmem
        rw [hbox_eq] at this
        exact hy this
      rw [Set.indicator_of_notMem hyb, mul_zero]
  have hTg : T ⟨g, hφ_mem⟩ = ∑ b ∈ s, g b * f b := by
    rw [hdecomp, map_sum]
    refine Finset.sum_congr rfl fun b hbs => ?_
    rw [map_smul, smul_eq_mul, hT b (hsub' b hbs) (hmem_ind b)]
  have hg_val (b : Fin n → K) (hb : ∀ i, vL K (b i) ≤ vL K c⁻¹) :
      g b = ((dxMeasure K n (cube K 0 (ordZ K c))).toReal : ℂ) * ψ (dot K a b) := by
    dsimp only [g]
    rw [fourierDx_cubeIndicator_eq K ψ hψ a hc b, ite_eq_left_iff.mpr (fun hn => absurd hb hn)]
  have hconst_prod : ∀ b ∈ s, ∀ y ∈ cube K b (ordZ K r),
      ((dxMeasure K n (cube K 0 (ordZ K c))).toReal : ℂ) * (ψ (dot K a y) * f y) =
        ((dxMeasure K n (cube K 0 (ordZ K c))).toReal : ℂ) * (ψ (dot K a b) * f b) := by
    intro b hbs y hyb
    have hybox : ∀ i, vL K (y i) ≤ vL K c⁻¹ := by
      have := cube_subset_of_mem_of_le K (hsub b hbs) hord hyb
      rwa [hbox_eq] at this
    have hgy : g y = g b :=
      fourierDx_cubeIndicator_const_on_cube K ψ hψ a hc hr hrc hra b y hyb
    rw [← mul_assoc, ← mul_assoc, ← hg_val y hybox, ← hg_val b (hsub' b hbs), hgy,
      hf b y (hsub' b hbs) hybox hyb]
  have hint := integral_cube_of_partition_const K (0 : Fin n → K) (ordZ K c⁻¹ - 1) (ordZ K r)
    hord s hsub hdis hcov
    (fun y => ((dxMeasure K n (cube K 0 (ordZ K c))).toReal : ℂ) * (ψ (dot K a y) * f y))
    hconst_prod
  rw [hbox_eq, integral_const_mul] at hint
  rw [hint, hTg]
  congr 1
  refine Finset.sum_congr rfl fun b hbs => ?_
  rw [hg_val b (hsub' b hbs), mul_assoc]

omit [MeasurableSpace K] [BorelSpace K] in
theorem linear_eq_of_eq_on_cubeIndicators {n : ℕ} (T₁ T₂ : schwartzBruhat K n →ₗ[ℂ] ℂ)
    (h : ∀ (a : Fin n → K) (γ : ℤ)
      (hm : (cube K a γ).indicator 1 ∈ schwartzBruhat K n),
      T₁ ⟨(cube K a γ).indicator 1, hm⟩ = T₂ ⟨(cube K a γ).indicator 1, hm⟩) :
    ∀ φ : schwartzBruhat K n, T₁ φ = T₂ φ := by
  intro φ
  obtain ⟨γ, s, hs⟩ := schwartz_eq_sum_cube_indicators K φ.property
  have hmem (a : Fin n → K) : (cube K a γ).indicator 1 ∈ schwartzBruhat K n :=
    ⟨isLocallyConstant_indicator_clopen (isOpen_cube K a γ) (isClosed_cube K a γ)
      (IsLocallyConstant.const 1),
      HasCompactSupport.of_support_subset_isCompact (isCompact_cube K a γ)
        Set.support_indicator_subset⟩
  have hφ : φ = ∑ a ∈ s, φ.val a • (⟨(cube K a γ).indicator 1, hmem a⟩ : schwartzBruhat K n) := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact congrFun hs x
  rw [hφ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_smul, h a γ (hmem a)]

end MeasureAndFourier

section CharacterShift

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem spPsi_shift {f : K → ℝ}
    (hinv : ∀ d t : K, t ∈ maxIdeal K → f (d + t) = f d)
    {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) (w : K) :
    spPsi (fun d => f (d - w)) ψ = ψ w * spPsi f ψ := by
  let Q := K ⧸ mmSub K
  let shift : Q ≃ Q := Equiv.addRight (QuotientAddGroup.mk w : Q)
  have hterm (d : Q) :
      ((f (Quotient.out (shift d) - w) : ℝ) : ℂ) * ψ (Quotient.out (shift d)) =
        (((f (Quotient.out d) : ℝ) : ℂ) * ψ (Quotient.out d)) * ψ w := by
    have hmk : (QuotientAddGroup.mk (Quotient.out d + w) : Q) = shift d := by
      change (QuotientAddGroup.mk (Quotient.out d + w) : Q) = d + QuotientAddGroup.mk w
      rw [QuotientAddGroup.mk_add]
      exact congrArg (· + QuotientAddGroup.mk w) (Quotient.out_eq d)
    have hdiff : Quotient.out (shift d) - (Quotient.out d + w) ∈ maxIdeal K := by
      have h1 : (QuotientAddGroup.mk (Quotient.out (shift d)) : Q) =
          QuotientAddGroup.mk (Quotient.out d + w) := (Quotient.out_eq _).trans hmk.symm
      exact QuotientAddGroup.eq_iff_sub_mem.mp h1
    have hf : f (Quotient.out (shift d) - w) = f (Quotient.out d) := by
      have e : Quotient.out (shift d) - w =
          Quotient.out d + (Quotient.out (shift d) - (Quotient.out d + w)) := by ring
      rw [e]
      exact hinv (Quotient.out d) _ hdiff
    have hψ' : ψ (Quotient.out (shift d)) = ψ (Quotient.out d) * ψ w := by
      have e : Quotient.out (shift d) =
          (Quotient.out d + w) + (Quotient.out (shift d) - (Quotient.out d + w)) := by ring
      rw [e, AddChar.map_add_eq_mul, hψ.1 _ hdiff, mul_one, AddChar.map_add_eq_mul]
    rw [hf, hψ']
    ring
  unfold spPsi
  rw [← finsum_comp_equiv shift, mul_comm, finsum_mul]
  exact finsum_congr hterm

theorem closedBall_cosets_finite (u : K) :
    {d : K ⧸ mmSub K | vL K (Quotient.out d) ≤ vL K u}.Finite := by
  let A : Set K := {x : K | vL K x ≤ vL K u}
  have hA : IsCompact A := IsNonarchimedeanLocalField.isCompact_closedBall K (vL K u)
  let U : K ⧸ mmSub K → Set K := fun x => Quotient.out x +ᵥ maxIdeal K
  have hmem (x : K ⧸ mmSub K) (y : K) : y ∈ U x ↔ (y : K ⧸ mmSub K) = x := by
    have he : (y : K ⧸ mmSub K) = x ↔ y - Quotient.out x ∈ maxIdeal K :=
      (congrArg ((y : K ⧸ mmSub K) = ·) (Quotient.out_eq x).symm).to_iff.trans
        QuotientAddGroup.eq_iff_sub_mem
    rw [he]
    constructor
    · rintro ⟨t, ht, rfl⟩
      change (Quotient.out x + t) - Quotient.out x ∈ maxIdeal K
      rwa [add_sub_cancel_left]
    · intro hy
      exact ⟨y - Quotient.out x, hy, add_sub_cancel _ _⟩
  have hcover : A ⊆ ⋃ x, U x := fun y _ =>
    Set.mem_iUnion.mpr ⟨(y : K ⧸ mmSub K), (hmem _ _).mpr rfl⟩
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover U (fun x => (isOpen_maxIdeal K).vadd (Quotient.out x)) hcover
  refine s.finite_toSet.subset fun d hd => ?_
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs hd)
  obtain ⟨hxs, hx⟩ := Set.mem_iUnion.mp hx
  have hdx : d = x := (Quotient.out_eq d).symm.trans ((hmem _ _).mp hx)
  exact hdx.symm ▸ (show x ∈ (s : Set _) from hxs)

end CharacterShift

end SpecializingHK.PaperIII.Section3.UniformAux
