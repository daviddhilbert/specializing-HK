import SpecializingHK.PaperII.Section5.Cube
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Order.Int.LeastGreatest

/-!
# Paper II, §5.2 and Remark 5.8 (2): Schwartz–Bruhat functions and arbitrary characters

For an arbitrary nonarchimedean local field `K`, we prove:
* `fourierMem` (`FourierMem K`): for `ψ ∈ Ψ_K`, the Fourier transform maps `𝒮(K^n)` into `𝒮(K^n)`.
* `absLocallyBounded` (`AbsLocallyBounded K`): `abs(G)_K` is locally bounded, and `φ abs(G)_K` is
  integrable for every `φ ∈ 𝒮(K^n)`.
* `rem58_2a` (`Rem58_2a`): every nontrivial continuous additive character of `K` is `x ↦ ψ(e x)`
  for some `ψ ∈ Ψ_K` and `e ∈ K^×`.
* `rem58_2b` (`Rem58_2b`): scaling the variables by `e ∈ K^×` preserves `totalDegree`.
* `rem58_2c_of_thm57`: Theorem 5.7 together with Remark 5.8 (2a) implies the conclusion of
  Theorem 5.7 for every nontrivial continuous additive character.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ValuativeRel
open scoped ENNReal Pointwise Topology

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI.Section2

section Local

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-! ## Topology and geometry of fractional ideals and cubes -/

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

private theorem fracIdeal_anti {m₁ m₂ : ℤ} (h : m₁ ≤ m₂) :
    fracIdeal K m₂ ⊆ fracIdeal K m₁ := fun _ hx =>
  le_trans (WithTop.coe_le_coe.mpr h) hx

private theorem isCompact_fracIdeal (m : ℤ) : IsCompact (fracIdeal K m) := by
  obtain ⟨c, hc, hord⟩ := ordZ_surjective (L := K) (m - 1)
  have hEq : c • maxIdeal K = fracIdeal K m := by
    rw [← fracIdeal_one K, smul_fracIdeal K hc 1, hord]
    congr 1
    omega
  rw [← hEq]
  exact (isCompact_maxIdeal K).image (continuous_const_smul c)

private theorem isClosed_fracIdeal (m : ℤ) : IsClosed (fracIdeal K m) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  refine Filter.mem_of_superset
    (((isOpen_fracIdeal K m).vadd x).mem_nhds
      ⟨0, zero_mem_fracIdeal K m, by simp⟩) ?_
  rintro y ⟨t, ht, rfl⟩ hy
  have hmem : x ∈ fracIdeal K m := by
    have h1 := add_mem_fracIdeal K hy (neg_mem_fracIdeal K ht)
    simpa [vadd_eq_add, add_neg_cancel_right] using h1
  exact hx hmem

private theorem zsmul_mem_fracIdeal {m : ℤ} {x : K} (hx : x ∈ fracIdeal K m) (n : ℤ) :
    n • x ∈ fracIdeal K m := by
  induction n using Int.induction_on with
  | zero =>
    simpa using zero_mem_fracIdeal K m
  | succ k ih =>
    rw [add_zsmul, one_zsmul]
    exact add_mem_fracIdeal K ih hx
  | pred k ih =>
    rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul]
    exact add_mem_fracIdeal K ih (neg_mem_fracIdeal K hx)

private theorem exists_fracIdeal_subset_nhds_zero {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∃ m : ℤ, fracIdeal K m ⊆ U := by
  obtain ⟨γ, hγ, hγU⟩ := (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mp hU
  obtain ⟨c, hcEq⟩ := ValuativeRel.valuation_surjective γ
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hγ (by simpa using hcEq.symm)
  refine ⟨ordZ K c + 1, fun x hx => hγU ?_⟩
  change vL K x < γ
  rw [← hcEq]
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, hcEq]
    exact zero_lt_iff.mpr hγ
  · rw [vL_lt_iff hx0 hc0]
    have hle : ((ordZ K c + 1 : ℤ) : WithTop ℤ) ≤ (ordZ K x : WithTop ℤ) := by
      simpa [fracIdeal, ord_of_ne_zero hx0] using hx
    rw [WithTop.coe_le_coe] at hle
    omega

private theorem mem_cube_self {n : ℕ} (a : Fin n → K) (γ : ℤ) : a ∈ cube K a γ := by
  intro i
  simp [WithTop.coe_lt_top]

private theorem isOpen_cube {n : ℕ} (a : Fin n → K) (γ : ℤ) : IsOpen (cube K a γ) := by
  rw [cube_eq_pi K a γ]
  exact isOpen_set_pi Set.finite_univ fun i _ => (isOpen_fracIdeal K (γ + 1)).vadd (a i)

private theorem isClosed_cube {n : ℕ} (a : Fin n → K) (γ : ℤ) : IsClosed (cube K a γ) := by
  rw [cube_eq_pi K a γ]
  exact isClosed_set_pi fun i _ => by
    have hEq : a i +ᵥ fracIdeal K (γ + 1) = (fun x => x - a i) ⁻¹' fracIdeal K (γ + 1) := by
      ext x
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, neg_add_eq_sub]
    rw [hEq]
    exact (isClosed_fracIdeal K (γ + 1)).preimage (continuous_id.sub continuous_const)

private theorem isCompact_cube {n : ℕ} (a : Fin n → K) (γ : ℤ) : IsCompact (cube K a γ) := by
  rw [cube_eq_pi K a γ]
  exact isCompact_univ_pi fun i =>
    (isCompact_fracIdeal K (γ + 1)).image (continuous_const_vadd (a i))

private theorem cube_symm {n : ℕ} {a b : Fin n → K} {γ : ℤ} (h : a ∈ cube K b γ) :
    b ∈ cube K a γ := by
  intro i
  have hi : a i - b i ∈ fracIdeal K (γ + 1) :=
    (lt_ord_iff_add_one_le_ord K γ (a i - b i)).mp (h i)
  have hneg : b i - a i ∈ fracIdeal K (γ + 1) := by
    simpa [neg_sub] using neg_mem_fracIdeal K hi
  exact (lt_ord_iff_add_one_le_ord K γ (b i - a i)).mpr hneg

private theorem cube_subset_of_mem_of_le {n : ℕ} {a x : Fin n → K} {γ₁ γ₂ : ℤ}
    (hx : x ∈ cube K a γ₁) (hγ : γ₁ ≤ γ₂) : cube K x γ₂ ⊆ cube K a γ₁ := by
  intro y hy i
  have h1 : y i - x i ∈ fracIdeal K (γ₁ + 1) :=
    fracIdeal_anti K (by omega) ((lt_ord_iff_add_one_le_ord K γ₂ (y i - x i)).mp (hy i))
  have h2 : x i - a i ∈ fracIdeal K (γ₁ + 1) :=
    (lt_ord_iff_add_one_le_ord K γ₁ (x i - a i)).mp (hx i)
  have hsum : y i - a i ∈ fracIdeal K (γ₁ + 1) := by
    simpa [sub_add_sub_cancel] using add_mem_fracIdeal K h1 h2
  exact (lt_ord_iff_add_one_le_ord K γ₁ (y i - a i)).mpr hsum

private theorem cube_eq_of_mem {n : ℕ} {a b : Fin n → K} {γ : ℤ} (h : a ∈ cube K b γ) :
    cube K a γ = cube K b γ :=
  Set.Subset.antisymm
    (cube_subset_of_mem_of_le K h le_rfl)
    (cube_subset_of_mem_of_le K (cube_symm K h) le_rfl)

private theorem disjoint_cube_of_notMem {n : ℕ} {a b : Fin n → K} {γ : ℤ}
    (h : a ∉ cube K b γ) : Disjoint (cube K a γ) (cube K b γ) := by
  refine Set.disjoint_left.mpr fun x hxa hxb => h ?_
  rw [← cube_eq_of_mem K hxb]
  exact cube_symm K hxa

private theorem exists_cube_subset_nhds {n : ℕ} {a : Fin n → K} {U : Set (Fin n → K)}
    (hU : U ∈ 𝓝 a) : ∃ γ : ℤ, cube K a γ ⊆ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨s, V, hV, hVU⟩ := hU
  have hmf : ∀ i : Fin n, ∃ m : ℤ, a i +ᵥ fracIdeal K m ⊆ V i := by
    intro i
    have h0 : (fun t => a i + t) ⁻¹' V i ∈ 𝓝 (0 : K) := by
      have hcont : ContinuousAt (fun t : K => a i + t) 0 :=
        (continuous_const.add continuous_id).continuousAt
      simpa using hcont.preimage_mem_nhds (by simpa using hV i)
    obtain ⟨m, hm⟩ := exists_fracIdeal_subset_nhds_zero K h0
    refine ⟨m, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hm ht
  choose m hm using hmf
  let γ : ℤ := ∑ i : Fin n, max (m i) 0
  refine ⟨γ, ?_⟩
  rw [cube_eq_pi K a γ]
  refine Set.Subset.trans ?_ hVU
  intro x hx i _
  have hle : m i ≤ γ + 1 := by
    have h1 : max (m i) 0 ≤ γ :=
      Finset.single_le_sum (fun j _ => le_max_right (m j) 0) (Finset.mem_univ i)
    have h2 : m i ≤ max (m i) 0 := le_max_left _ _
    omega
  obtain ⟨t, ht, hxt⟩ := hx i (Set.mem_univ i)
  exact hm i ⟨t, fracIdeal_anti K hle ht, hxt⟩

private theorem isLocallyConstant_of_psi {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) :
    IsLocallyConstant ψ := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  refine Filter.mem_of_superset
    (((isOpen_maxIdeal K).vadd x).mem_nhds ⟨0, by simp [maxIdeal], by simp⟩) ?_
  rintro y ⟨t, ht, rfl⟩
  simp [vadd_eq_add, AddChar.map_add_eq_mul, hψ.1 t ht]

private theorem isLocallyConstant_indicator_clopen {α : Type*} [TopologicalSpace α]
    {s : Set α} (hopen : IsOpen s) (hclosed : IsClosed s) {f : α → ℂ}
    (hf : IsLocallyConstant f) :
    IsLocallyConstant (s.indicator f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ s
  · have h1 : ∀ᶠ y in 𝓝 x, y ∈ s := hopen.mem_nhds hx
    have h2 : ∀ᶠ y in 𝓝 x, f y = f x := (IsLocallyConstant.iff_eventually_eq (f := f)).mp hf x
    filter_upwards [h1, h2] with y hys hyf
    simp [Set.indicator_of_mem hys, Set.indicator_of_mem hx, hyf]
  · have h1 : ∀ᶠ y in 𝓝 x, y ∉ s := hclosed.isOpen_compl.mem_nhds hx
    filter_upwards [h1] with y hys
    simp [Set.indicator_of_notMem hys, Set.indicator_of_notMem hx]

private theorem exists_disjoint_cubes_same_union {n : ℕ} (γ : ℤ) (S : Finset (Fin n → K)) :
    ∃ T : Finset (Fin n → K),
      (⋃ a ∈ T, cube K a γ) = (⋃ a ∈ S, cube K a γ) ∧
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (cube K a γ) (cube K b γ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, by simp, by simp⟩
  | @insert a S' haS' ih =>
    obtain ⟨T', hU, hD⟩ := ih
    by_cases hcov : ∃ b ∈ T', a ∈ cube K b γ
    · obtain ⟨b, hbT', hab⟩ := hcov
      refine ⟨T', ?_, hD⟩
      rw [Finset.set_biUnion_insert, ← hU]
      refine Set.Subset.antisymm Set.subset_union_right (Set.union_subset ?_ Set.Subset.rfl)
      rw [cube_eq_of_mem K hab]
      intro x hx
      exact Set.mem_biUnion hbT' hx
    · push Not at hcov
      have haT' : a ∉ T' := fun h => hcov a h (mem_cube_self K a γ)
      refine ⟨insert a T', ?_, ?_⟩
      · rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, hU]
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact absurd rfl hxy
        · exact disjoint_cube_of_notMem K (hcov y hy')
        · exact (disjoint_cube_of_notMem K (hcov x hx')).symm
        · exact hD x hx' y hy' hxy

private theorem schwartz_eq_sum_cube_indicators {n : ℕ} {φ : (Fin n → K) → ℂ}
    (hφ : IsSchwartzBruhat K φ) :
    ∃ (γ : ℤ) (T : Finset (Fin n → K)),
      φ = fun x => ∑ a ∈ T, φ a * (cube K a γ).indicator (1 : (Fin n → K) → ℂ) x := by
  classical
  have hlocal : ∀ a : Fin n → K, ∃ γ : ℤ, ∀ x ∈ cube K a γ, φ x = φ a := by
    intro a
    have hnhds : {x | φ x = φ a} ∈ 𝓝 a :=
      (IsLocallyConstant.iff_eventually_eq (f := φ)).mp hφ.1 a
    obtain ⟨γ, hγ⟩ := exists_cube_subset_nhds K hnhds
    exact ⟨γ, fun x hx => hγ hx⟩
  choose γ_of hγ_of using hlocal
  have hcover1 : tsupport φ ⊆ ⋃ a ∈ tsupport φ, cube K a (γ_of a) := fun a ha =>
    Set.mem_biUnion ha (mem_cube_self K a (γ_of a))
  obtain ⟨S₁, hS₁_sub, hS₁_fin, hS₁_cov⟩ :=
    hφ.2.elim_finite_subcover_image (fun a _ => isOpen_cube K a (γ_of a)) hcover1
  let γ : ℤ := ∑ a ∈ hS₁_fin.toFinset, max (γ_of a) 0
  have hγ_ge : ∀ a ∈ S₁, γ_of a ≤ γ := fun a ha => by
    have h1 : max (γ_of a) 0 ≤ γ :=
      Finset.single_le_sum (fun j _ => le_max_right (γ_of j) 0) (hS₁_fin.mem_toFinset.mpr ha)
    exact le_trans (le_max_left _ _) h1
  have hconst : ∀ a : Fin n → K, ∀ x ∈ cube K a γ, φ x = φ a := by
    intro a x hxa
    by_cases ha : a ∈ tsupport φ
    · obtain ⟨b, hbS₁, hab⟩ := Set.mem_iUnion₂.mp (hS₁_cov ha)
      have hsub := cube_subset_of_mem_of_le K hab (hγ_ge b hbS₁)
      rw [hγ_of b x (hsub hxa), hγ_of b a hab]
    · by_cases hx : x ∈ tsupport φ
      · obtain ⟨b, hbS₁, hxb⟩ := Set.mem_iUnion₂.mp (hS₁_cov hx)
        have hsub := cube_subset_of_mem_of_le K hxb (hγ_ge b hbS₁)
        rw [hγ_of b x hxb, hγ_of b a (hsub (cube_symm K hxa))]
      · have hfa : φ a = 0 := image_eq_zero_of_notMem_tsupport ha
        have hfx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hfx, hfa]
  have hcover2 : tsupport φ ⊆ ⋃ a ∈ tsupport φ, cube K a γ := fun a ha =>
    Set.mem_biUnion ha (mem_cube_self K a γ)
  obtain ⟨S₂, _, hS₂_fin, hS₂_cov⟩ :=
    hφ.2.elim_finite_subcover_image (fun a _ => isOpen_cube K a γ) hcover2
  obtain ⟨T, hT_cov, hT_disj⟩ := exists_disjoint_cubes_same_union K γ hS₂_fin.toFinset
  refine ⟨γ, T, ?_⟩
  ext x
  by_cases hx : ∃ a ∈ T, x ∈ cube K a γ
  · obtain ⟨a, haT, hxa⟩ := hx
    rw [Finset.sum_eq_single a]
    · rw [Set.indicator_of_mem hxa, Pi.one_apply, mul_one, hconst a x hxa]
    · intro b hbT hba
      have hxb : x ∉ cube K b γ := Set.disjoint_left.mp (hT_disj a haT b hbT hba.symm) hxa
      rw [Set.indicator_of_notMem hxb, mul_zero]
    · intro ha'
      exact absurd haT ha'
  · push Not at hx
    have hx_not_supp : x ∉ tsupport φ := by
      intro hxs
      have hmem : x ∈ ⋃ a ∈ hS₂_fin.toFinset, cube K a γ := by
        simpa [hS₂_fin.mem_toFinset] using hS₂_cov hxs
      rw [← hT_cov] at hmem
      obtain ⟨a, haT, hxa⟩ := Set.mem_iUnion₂.mp hmem
      exact hx a haT hxa
    rw [image_eq_zero_of_notMem_tsupport hx_not_supp]
    symm
    refine Finset.sum_eq_zero fun a haT => ?_
    rw [Set.indicator_of_notMem (hx a haT), mul_zero]

/-! ## Continuity of `absR` and `polyAbs` -/

private theorem absR_of_ne_zero {x : K} (hx : x ≠ 0) :
    absR K x = (q K : ℝ) ^ (-ordZ K x) := by
  unfold absR
  rw [ord_of_ne_zero hx, qpow_coe, ← ENNReal.rpow_intCast, ← ENNReal.toReal_rpow,
    ENNReal.toReal_natCast, Real.rpow_intCast]

private theorem continuous_absR : Continuous (absR K) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, absR_zero, Metric.tendsto_nhds]
    intro ε hε
    have hq1 : (1 : ℝ) < (q K : ℝ) := by exact_mod_cast one_lt_q K
    have hq0 : (0 : ℝ) < (q K : ℝ) := by linarith
    have hinv_lt : (q K : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hinv_lt
    refine Filter.mem_of_superset
      ((isOpen_fracIdeal K (m : ℤ)).mem_nhds (zero_mem_fracIdeal K (m : ℤ))) ?_
    intro y hy
    change dist (absR K y) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ absR K y from ENNReal.toReal_nonneg)]
    by_cases hy0 : y = 0
    · simpa [hy0, absR_zero] using hε
    · rw [absR_of_ne_zero K hy0]
      have hle : ((m : ℤ) : WithTop ℤ) ≤ (ordZ K y : WithTop ℤ) := by
        simpa [fracIdeal, ord_of_ne_zero hy0] using hy
      rw [WithTop.coe_le_coe] at hle
      have hpow : (q K : ℝ) ^ (-ordZ K y) ≤ (q K : ℝ) ^ (-(m : ℤ)) :=
        zpow_le_zpow_right₀ hq1.le (neg_le_neg hle)
      have hmEq : (q K : ℝ) ^ (-(m : ℤ)) = ((q K : ℝ)⁻¹) ^ m := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      exact lt_of_le_of_lt (hpow.trans_eq hmEq) hm
  · have hnhds : x +ᵥ fracIdeal K (ordZ K x + 1) ∈ 𝓝 x :=
      ((isOpen_fracIdeal K (ordZ K x + 1)).vadd x).mem_nhds
        ⟨0, zero_mem_fracIdeal K _, by simp⟩
    have hev : absR K =ᶠ[𝓝 x] fun _ => absR K x := by
      refine Filter.mem_of_superset hnhds ?_
      rintro _ ⟨t, ht, rfl⟩
      change absR K (x + t) = absR K x
      have hlt : vL K t < vL K x := by
        by_cases ht0 : t = 0
        · rw [ht0, map_zero]
          exact zero_lt_iff.mpr ((vL K).ne_zero_iff.mpr hx)
        · rw [vL_lt_iff ht0 hx]
          have hle : ((ordZ K x + 1 : ℤ) : WithTop ℤ) ≤ (ordZ K t : WithTop ℤ) := by
            simpa [fracIdeal, ord_of_ne_zero ht0] using ht
          rw [WithTop.coe_le_coe] at hle
          omega
      have hvEq : vL K (x + t) = vL K x := by
        rw [add_comm]
        exact (vL K).map_add_eq_of_lt_right hlt
      have hxt0 : x + t ≠ 0 := by
        intro h0
        have : vL K x = 0 := by simpa [h0] using hvEq.symm
        exact hx ((vL K).zero_iff.mp this)
      have hordEq : ordZ K (x + t) = ordZ K x := (vL_eq_iff hxt0 hx).mp hvEq
      rw [absR_of_ne_zero K hxt0, absR_of_ne_zero K hx, hordEq]
    exact continuousAt_const.congr hev.symm

private theorem continuous_polyAbs {n : ℕ} (G : MvPolynomial (Fin n) K) :
    Continuous (polyAbs K G) :=
  (continuous_absR K).comp (MvPolynomial.continuous_eval G)

/-! ## Measure-theoretic helpers, `FourierMem`, and `AbsLocallyBounded` -/

variable [MeasurableSpace K] [BorelSpace K]

private theorem isFiniteMeasureOnCompacts_haarPi (n : ℕ) :
    IsFiniteMeasureOnCompacts (haarPi K n) := by
  refine ⟨fun C hC => ?_⟩
  have hsub : C ⊆ Set.univ.pi (fun i : Fin n => (fun x : Fin n → K => x i) '' C) := by
    intro x hx i _
    exact ⟨x, hx, rfl⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [haarPi_pi K]
  exact ENNReal.prod_lt_top fun i _ =>
    (hC.image (continuous_apply i)).measure_lt_top

private theorem isSchwartzBruhat_fourier_cube {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    {n : ℕ} (a : Fin n → K) (γ : ℤ) :
    IsSchwartzBruhat K (fourier K ψ ((cube K a γ).indicator 1)) := by
  let D : Set (Fin n → K) := Set.univ.pi (fun _ : Fin n => fracIdeal K (-γ))
  have hEq : fourier K ψ ((cube K a γ).indicator 1) =
      D.indicator (fun y => qpowC K n γ * ψ (dot K a y)) := by
    ext y
    rw [lemma55 K ψ hψ a γ y]
    have hmem : y ∈ D ↔ ∀ i, ((-γ : ℤ) : WithTop ℤ) ≤ ord K (y i) := by
      simp [D, fracIdeal]
    by_cases hy : y ∈ D
    · rw [Set.indicator_of_mem hy]
      split_ifs with h
      · rfl
      · exact absurd (hmem.mp hy) h
    · rw [Set.indicator_of_notMem hy]
      split_ifs with h
      · exact absurd (hmem.mpr h) hy
      · rfl
  rw [hEq]
  have hD_open : IsOpen D :=
    isOpen_set_pi Set.finite_univ fun _ _ => isOpen_fracIdeal K (-γ)
  have hD_closed : IsClosed D :=
    isClosed_set_pi fun _ _ => isClosed_fracIdeal K (-γ)
  have hD_compact : IsCompact D :=
    isCompact_univ_pi fun _ => isCompact_fracIdeal K (-γ)
  have hdot_cont : Continuous (fun y : Fin n → K => dot K a y) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hf_lc : IsLocallyConstant (fun y : Fin n → K => qpowC K n γ * ψ (dot K a y)) :=
    ((isLocallyConstant_of_psi K hψ).comp_continuous hdot_cont).comp (qpowC K n γ * ·)
  refine ⟨isLocallyConstant_indicator_clopen hD_open hD_closed hf_lc, ?_⟩
  exact HasCompactSupport.of_support_subset_isCompact hD_compact Set.support_indicator_subset

theorem fourierMem : FourierMem K := by
  intro ψ hψ n φ hφ
  have _ : SecondCountableTopology K := secondCountableTopology_localField K
  have _ : IsFiniteMeasureOnCompacts (haarPi K n) := isFiniteMeasureOnCompacts_haarPi K n
  obtain ⟨γ, T, hφ_eq⟩ := schwartz_eq_sum_cube_indicators K hφ
  have hψ_cont : Continuous ψ := (isLocallyConstant_of_psi K hψ).continuous
  have hfourier_eq :
      fourier K ψ φ =
        ∑ a ∈ T, φ a • fourier K ψ ((cube K a γ).indicator 1) := by
    ext y
    rw [Finset.sum_apply]
    unfold fourier
    have hdot_cont : Continuous (fun x : Fin n → K => dot K x y) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
    have hterm_int : ∀ a ∈ T,
        Integrable
          (fun x : Fin n → K =>
            φ a * ((cube K a γ).indicator (1 : (Fin n → K) → ℂ) x * ψ (dot K x y)))
          (haarPi K n) := by
      intro a _
      have hind_lc : IsLocallyConstant ((cube K a γ).indicator (1 : (Fin n → K) → ℂ)) :=
        isLocallyConstant_indicator_clopen (isOpen_cube K a γ) (isClosed_cube K a γ)
          (IsLocallyConstant.const 1)
      have hcont : Continuous
          (fun x : Fin n → K =>
            φ a * ((cube K a γ).indicator (1 : (Fin n → K) → ℂ) x * ψ (dot K x y))) :=
        continuous_const.mul (hind_lc.continuous.mul (hψ_cont.comp hdot_cont))
      have hsupp : HasCompactSupport
          (fun x : Fin n → K =>
            φ a * ((cube K a γ).indicator (1 : (Fin n → K) → ℂ) x * ψ (dot K x y))) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_cube K a γ) ?_
        intro x hx
        by_contra hnot
        exact hx (by simp [Set.indicator_of_notMem hnot])
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hfun :
        (fun x : Fin n → K => φ x * ψ (dot K x y)) =
          (fun x : Fin n → K =>
            ∑ a ∈ T, φ a * ((cube K a γ).indicator (1 : (Fin n → K) → ℂ) x * ψ (dot K x y))) := by
      ext x
      conv_lhs => rw [hφ_eq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hfun, integral_finsetSum T hterm_int]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, integral_const_mul]
  rw [hfourier_eq, ← mem_schwartzBruhat K]
  exact Submodule.sum_mem (schwartzBruhat K n) fun a _ =>
    Submodule.smul_mem (schwartzBruhat K n) (φ a)
      ((mem_schwartzBruhat K _).mpr (isSchwartzBruhat_fourier_cube K hψ a γ))

theorem absLocallyBounded : AbsLocallyBounded K := by
  intro n G
  have _ : SecondCountableTopology K := secondCountableTopology_localField K
  have _ : IsFiniteMeasureOnCompacts (haarPi K n) := isFiniteMeasureOnCompacts_haarPi K n
  constructor
  · intro C hC
    exact (hC.image (continuous_polyAbs K G)).bddAbove
  · intro φ hφ
    have hcont : Continuous (fun y : Fin n → K => φ y * (polyAbs K G y : ℂ)) :=
      hφ.1.continuous.mul (Complex.continuous_ofReal.comp (continuous_polyAbs K G))
    have hsupp : HasCompactSupport (fun y : Fin n → K => φ y * (polyAbs K G y : ℂ)) :=
      hφ.2.mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp

end Local

/-! ## Remark 5.8 (2) -/

/-- A complex number whose integer powers all stay within distance `1` of `1` must equal `1`. -/
private theorem eq_one_of_forall_zpow_sub_one_lt_one {z : ℂ} (hz0 : z ≠ 0)
    (h : ∀ n : ℤ, ‖z ^ n - 1‖ < 1) : z = 1 := by
  have hbdd : ∀ n : ℤ, ‖z ^ n‖ < 2 := fun n => by
    have h1 := norm_add_le (z ^ n - 1) 1
    simp only [sub_add_cancel, norm_one] at h1
    linarith [h n]
  have hnorm : ‖z‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hinv : 1 < ‖z⁻¹‖ := by
        rw [norm_inv]
        exact one_lt_inv₀ (norm_pos_iff.mpr hz0) |>.mpr hlt
      obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt hinv).eventually_ge_atTop (2 : ℝ))
      have h2 := hbdd (-(n : ℤ))
      rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow, ← norm_inv] at h2
      linarith [hn n le_rfl]
    · obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_ge_atTop (2 : ℝ))
      have h2 := hbdd (n : ℤ)
      rw [zpow_natCast, norm_pow] at h2
      linarith [hn n le_rfl]
  by_contra hz1
  let θ : ℝ := Complex.arg z
  have hz_exp : z = Complex.exp (θ * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    simpa [hnorm, θ] using this.symm
  have hθ0 : θ ≠ 0 := by
    intro h0
    apply hz1
    rw [hz_exp, h0]
    simp
  have hθ_pos : 0 < |θ| := abs_pos.mpr hθ0
  have hθ_le : |θ| ≤ Real.pi := by
    rw [abs_le]
    exact ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  have hk_ex : ∃ k : ℕ, Real.pi / 2 ≤ (k : ℝ) * |θ| ∧ (k : ℝ) * |θ| ≤ Real.pi := by
    by_cases hhalf : Real.pi / 2 ≤ |θ|
    · exact ⟨1, by simpa using hhalf, by simpa using hθ_le⟩
    · push Not at hhalf
      let k : ℕ := Nat.ceil (Real.pi / (2 * |θ|))
      have hpos_div : 0 < Real.pi / (2 * |θ|) :=
        div_pos Real.pi_pos (by positivity)
      have hge : Real.pi / (2 * |θ|) ≤ (k : ℝ) := Nat.le_ceil _
      have hlt : (k : ℝ) < Real.pi / (2 * |θ|) + 1 := Nat.ceil_lt_add_one hpos_div.le
      refine ⟨k, ?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_right hge hθ_pos.le
        have h2 : Real.pi / (2 * |θ|) * |θ| = Real.pi / 2 := by
          field_simp [hθ_pos.ne']
        linarith
      · have h1 := mul_lt_mul_of_pos_right hlt hθ_pos
        have h2 : (Real.pi / (2 * |θ|) + 1) * |θ| = Real.pi / 2 + |θ| := by
          field_simp [hθ_pos.ne']
        linarith
  obtain ⟨k, hk_lo, hk_hi⟩ := hk_ex
  have hcos : Real.cos ((k : ℝ) * θ) ≤ 0 := by
    have habs : |(k : ℝ) * θ| = (k : ℝ) * |θ| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    rw [← Real.cos_abs, habs]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hk_lo (by linarith [Real.pi_pos])
  have hpow_exp : z ^ (k : ℤ) = Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [zpow_natCast, hz_exp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hre : (z ^ (k : ℤ)).re = Real.cos ((k : ℝ) * θ) := by
    rw [hpow_exp, Complex.exp_ofReal_mul_I_re]
  have hnorm_ge : 1 ≤ ‖z ^ (k : ℤ) - 1‖ := by
    have h1 : |(z ^ (k : ℤ) - 1).re| ≤ ‖z ^ (k : ℤ) - 1‖ := Complex.abs_re_le_norm _
    have h2 : (z ^ (k : ℤ) - 1).re = Real.cos ((k : ℝ) * θ) - 1 := by
      rw [Complex.sub_re, hre, Complex.one_re]
    have h3 : 1 ≤ |Real.cos ((k : ℝ) * θ) - 1| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    linarith [h2 ▸ h1]
  linarith [h (k : ℤ)]

theorem rem58_2a : Rem58_2a := by
  intro K _ _ _ _ ψ' hcont hne1
  have hpre : ψ' ⁻¹' Metric.ball (1 : ℂ) 1 ∈ 𝓝 (0 : K) := by
    have h0 : ψ' 0 ∈ Metric.ball (1 : ℂ) 1 := by
      rw [AddChar.map_zero_eq_one]
      exact Metric.mem_ball_self zero_lt_one
    exact hcont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds h0)
  obtain ⟨m₀, hm₀⟩ := exists_fracIdeal_subset_nhds_zero K hpre
  have htriv_m₀ : ∀ x ∈ fracIdeal K m₀, ψ' x = 1 := by
    intro x hx
    have hne0 : ψ' x ≠ 0 := by
      intro h0
      have := AddChar.map_add_eq_mul ψ' x (-x)
      rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at this
      exact one_ne_zero this
    refine eq_one_of_forall_zpow_sub_one_lt_one hne0 fun n => ?_
    have hmem : n • x ∈ fracIdeal K m₀ := zsmul_mem_fracIdeal K hx n
    have hball : ψ' (n • x) ∈ Metric.ball (1 : ℂ) 1 := hm₀ hmem
    rw [Metric.mem_ball, dist_eq_norm, AddChar.map_zsmul_eq_zpow] at hball
    exact hball
  have hex_ne : ∃ x₀ : K, ψ' x₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hne1
    ext x
    exact hall x
  obtain ⟨x₀, hx₀⟩ := hex_ne
  have hx₀0 : x₀ ≠ 0 := by
    rintro rfl
    exact hx₀ (AddChar.map_zero_eq_one ψ')
  let P : ℤ → Prop := fun m => ∀ x ∈ fracIdeal K m, ψ' x = 1
  have hbdd : ∃ b : ℤ, ∀ m : ℤ, P m → b ≤ m := by
    refine ⟨ordZ K x₀ + 1, fun m hm => ?_⟩
    by_contra hlt
    push Not at hlt
    have hx₀_mem : x₀ ∈ fracIdeal K m := by
      change (m : WithTop ℤ) ≤ ord K x₀
      rw [ord_of_ne_zero hx₀0, WithTop.coe_le_coe]
      omega
    exact hx₀ (hm x₀ hx₀_mem)
  obtain ⟨N, hNP, hNmin⟩ := Int.exists_least_of_bdd hbdd ⟨m₀, htriv_m₀⟩
  have hN_prev : ∃ x ∈ fracIdeal K (N - 1), ψ' x ≠ 1 := by
    by_contra hall
    push Not at hall
    have hle : N ≤ N - 1 := hNmin (N - 1) hall
    omega
  obtain ⟨e, he, hord_e⟩ := ordZ_surjective (L := K) (1 - N)
  let ψ : AddChar K ℂ := ψ'.compAddMonoidHom (AddMonoidHom.mulLeft e⁻¹)
  refine ⟨ψ, ?_, e, he, fun x => ?_⟩
  · constructor
    · intro y hy
      change ψ' (e⁻¹ * y) = 1
      apply hNP
      rw [← fracIdeal_one K] at hy
      have hmem : e⁻¹ * y ∈ e⁻¹ • fracIdeal K 1 := ⟨y, hy, rfl⟩
      rw [smul_fracIdeal K (inv_ne_zero he) 1, ordZ_inv, hord_e] at hmem
      have hEq : (1 : ℤ) + -(1 - N) = N := by omega
      rwa [hEq] at hmem
    · obtain ⟨x, hx, hψ'x⟩ := hN_prev
      refine ⟨e * x, ?_, ?_⟩
      · rw [← fracIdeal_zero K]
        have hmem : e * x ∈ e • fracIdeal K (N - 1) := ⟨x, hx, rfl⟩
        rw [smul_fracIdeal K he (N - 1), hord_e] at hmem
        have hEq : N - 1 + (1 - N) = 0 := by omega
        rwa [hEq] at hmem
      · change ψ' (e⁻¹ * (e * x)) ≠ 1
        rwa [inv_mul_cancel_left₀ he]
  · change ψ' x = ψ' (e⁻¹ * (e * x))
    rw [inv_mul_cancel_left₀ he]

private theorem coeff_scale {K : Type} [Field K] {n : ℕ} (e : K)
    (G : MvPolynomial (Fin n) K) (s : Fin n →₀ ℕ) :
    (MvPolynomial.aeval (R := K) (fun i => e • (MvPolynomial.X i : MvPolynomial (Fin n) K)) G).coeff s =
      e ^ (s.sum fun _ k => k) * G.coeff s := by
  induction G using MvPolynomial.induction_on' with
  | monomial d a =>
    have hmon :
        MvPolynomial.aeval (R := K)
          (fun i => e • (MvPolynomial.X i : MvPolynomial (Fin n) K))
          (MvPolynomial.monomial d a) =
        MvPolynomial.monomial d (e ^ (d.sum fun _ k => k) * a) := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      simp_rw [MvPolynomial.smul_eq_C_mul, mul_pow, ← map_pow]
      rw [Finsupp.prod, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
      rw [← mul_assoc, ← map_mul, mul_comm a]
      rw [MvPolynomial.monomial_eq, Finsupp.prod, Finsupp.sum]
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hds
    · subst hds
      rfl
    · simp
  | add p q ihp ihq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, ihp, ihq, mul_add]

private theorem support_scale {K : Type} [Field K] {n : ℕ} {e : K} (he : e ≠ 0)
    (G : MvPolynomial (Fin n) K) :
    (MvPolynomial.aeval (R := K) (fun i => e • (MvPolynomial.X i : MvPolynomial (Fin n) K)) G).support =
      G.support := by
  ext s
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_scale, mul_ne_zero_iff]
  exact and_iff_right (pow_ne_zero _ he)

private theorem eval_scale {K : Type} [Field K] {n : ℕ} (e : K)
    (G : MvPolynomial (Fin n) K) (y : Fin n → K) :
    MvPolynomial.eval y
      (MvPolynomial.aeval (R := K) (fun i => e • (MvPolynomial.X i : MvPolynomial (Fin n) K)) G) =
      MvPolynomial.eval (e • y) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, MvPolynomial.eval_C]
  | add p q ihp ihq =>
    rw [map_add, map_add, map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.smul_eq_C_mul,
      map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_X,
      Pi.smul_apply, smul_eq_mul]

theorem rem58_2b : Rem58_2b := by
  intro K _ n e he G
  unfold MvPolynomial.totalDegree
  rw [support_scale he G]

private theorem ennreal_zpow_pow_nat (a : ℝ≥0∞) (ha0 : a ≠ 0) (hat : a ≠ ⊤) (k : ℤ) (n : ℕ) :
    (a ^ k) ^ n = a ^ ((n : ℤ) * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← ENNReal.zpow_add ha0 hat]
    congr 1
    push_cast
    ring

private theorem map_smul_haarPi (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} {e : K} (he : e ≠ 0) :
    Measure.map (fun y : Fin n → K => e • y) (haarPi K n) =
      ((q K : ℝ≥0∞) ^ ((n : ℤ) * ordZ K e)) • haarPi K n := by
  have _ : SecondCountableTopology K := secondCountableTopology_localField K
  have hq0 : (q K : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q K)).ne'
  have hqt : (q K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  let c : ℝ≥0∞ := (q K : ℝ≥0∞) ^ ((n : ℤ) * ordZ K e)
  let ci : ℝ≥0∞ := (q K : ℝ≥0∞) ^ (-((n : ℤ) * ordZ K e))
  have hc_mul : c * ci = 1 := by
    rw [← ENNReal.zpow_add hq0 hqt, add_neg_cancel, zpow_zero]
  have hci_mul : ci * c = 1 := by
    rw [mul_comm, hc_mul]
  have hmeas_smul : Measurable (fun y : Fin n → K => e • y) :=
    (continuous_const_smul e).measurable
  have hpi : haarPi K n = ci • Measure.map (fun y : Fin n → K => e • y) (haarPi K n) := by
    unfold haarPi
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hmeas_smul (MeasurableSet.univ_pi hs)]
    have hpre : (fun y : Fin n → K => e • y) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i => e⁻¹ • s i) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero he),
        inv_inv, Pi.smul_apply]
    rw [hpre, Measure.pi_pi]
    simp_rw [haar_smul K e⁻¹ (inv_ne_zero he), ordZ_inv, neg_neg]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ennreal_zpow_pow_nat (q K : ℝ≥0∞) hq0 hqt (ordZ K e) n, ← mul_assoc, hci_mul, one_mul]
  calc Measure.map (fun y : Fin n → K => e • y) (haarPi K n)
      = (1 : ℝ≥0∞) • Measure.map (fun y : Fin n → K => e • y) (haarPi K n) := (one_smul _ _).symm
    _ = (c * ci) • Measure.map (fun y : Fin n → K => e • y) (haarPi K n) := by rw [hc_mul]
    _ = c • (ci • Measure.map (fun y : Fin n → K => e • y) (haarPi K n)) := mul_smul c ci _
    _ = c • haarPi K n := by rw [← hpi]

theorem rem58_2c_of_thm57 (h : Thm57) (ha : Rem58_2a) : Rem58_2c := by
  intro n d hn hd
  obtain ⟨N, hN⟩ := h n d hn hd
  refine ⟨N, ?_⟩
  intro K _ _ _ _ _ _ hp ψ' hcont hne1 G hG_ne hG_deg
  have _ : SecondCountableTopology K := secondCountableTopology_localField K
  obtain ⟨ψ, hψ, e, he, hψ'_eq⟩ := ha K ψ' hcont hne1
  let G₁ : MvPolynomial (Fin n) K :=
    MvPolynomial.aeval (R := K) (fun i => e⁻¹ • (MvPolynomial.X i : MvPolynomial (Fin n) K)) G
  have hG₁_ne : G₁ ≠ 0 := by
    intro h0
    apply hG_ne
    rw [← MvPolynomial.support_eq_empty] at h0 ⊢
    rwa [support_scale (inv_ne_zero he) G] at h0
  have hG₁_deg : G₁.totalDegree ≤ d := by
    rw [rem58_2b K e⁻¹ (inv_ne_zero he) G]
    exact hG_deg
  obtain ⟨P, g, hP_ne, hg_lc, hg_agrees⟩ := hN K hp ψ hψ G₁ hG₁_ne hG₁_deg
  let cC : ℂ := (q K : ℂ) ^ ((n : ℤ) * ordZ K e)
  refine ⟨P, fun x => cC * g x, hP_ne, hg_lc.comp (cC * ·), ?_⟩
  intro φ hφ hsupp
  have hfourier_eq : ∀ y : Fin n → K, fourier K ψ' φ y = fourier K ψ φ (e • y) := by
    intro y
    unfold fourier
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hψ'_eq]
    congr 2
    unfold dot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hpoly_eq : ∀ y : Fin n → K, polyAbs K G y = polyAbs K G₁ (e • y) := by
    intro y
    unfold polyAbs
    rw [eval_scale e⁻¹ G (e • y), inv_smul_smul₀ he]
  let smulEquiv : (Fin n → K) ≃ᵐ (Fin n → K) :=
    { toFun := fun y => e • y
      invFun := fun y => e⁻¹ • y
      left_inv := fun y => inv_smul_smul₀ he y
      right_inv := fun y => smul_inv_smul₀ he y
      measurable_toFun := (continuous_const_smul e).measurable
      measurable_invFun := (continuous_const_smul e⁻¹).measurable }
  have hchange : fourierAbs K ψ' G φ = cC * fourierAbs K ψ G₁ φ := by
    unfold fourierAbs
    have hfun :
        (fun y : Fin n → K => fourier K ψ' φ y * (polyAbs K G y : ℂ)) =
          (fun y : Fin n → K =>
            fourier K ψ φ (smulEquiv y) * (polyAbs K G₁ (smulEquiv y) : ℂ)) := by
      ext y
      simp only [smulEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hfourier_eq, hpoly_eq]
    rw [hfun, ← integral_map_equiv smulEquiv
      (fun z : Fin n → K => fourier K ψ φ z * (polyAbs K G₁ z : ℂ))]
    change (∫ z, fourier K ψ φ z * (polyAbs K G₁ z : ℂ)
        ∂Measure.map (fun y : Fin n → K => e • y) (haarPi K n)) = _
    rw [map_smul_haarPi K he, integral_smul_measure, Complex.real_smul]
    congr 1
    rw [← ENNReal.rpow_intCast, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast,
      Real.rpow_intCast, Complex.ofReal_zpow, Complex.ofReal_natCast]
  rw [hchange, hg_agrees φ hφ hsupp, ← integral_const_mul]
  refine setIntegral_congr_fun
    (isOpen_compl_singleton.preimage (MvPolynomial.continuous_eval P)).measurableSet
    fun x _ => by ring

end SpecializingHK.PaperII.Section5
