import SpecializingHK.PaperIII.Section3.KCC

/-!
# Auxiliary lemmas for Proposition 3.6: local-field harmonic analysis

Pure local-field results for an arbitrary nonarchimedean local field `K`:
* compactness and openness of fractional ideals and cubes (`isCompact_fracIdeal`, `isOpen_cube`,
  `isCompact_cube`);
* `isSchwartzBruhat_of_vanish_const`, `integrable_of_locallyConstant_compactSupport`;
* `finite_quotient_fracIdeal`: `{q : K ⧸ mmSub K | Quotient.out q ∈ fracIdeal K m}.Finite`;
* `fourierDx_eq_zero_of_const_ball`: vanishing of `𝓕_ψ(h)(y)` when `h` is invariant under
  `𝔬(0, γ)` and `y` has a coordinate of order `< -γ`;
* `integral_dx1_single_coset` and `integral_dx1_mul_inv_qInvSqrt_eq_finsum`: converting `dx`-integrals
  on `K` of `𝔪_K`-invariant functions to sums over `K ⧸ mmSub K`;
* `integral_dxMeasure_append`: Fubini's theorem for `dxMeasure K (n + m)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical MeasureTheory ValuativeRel
open scoped ENNReal Pointwise

namespace SpecializingHK.PaperIII.Section3.SchwartzAux

open SpecializingHK.PaperI.Section2
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat cube fracIdeal dot
  lt_ord_iff_add_one_le_ord fracIdeal_one fracIdeal_zero smul_fracIdeal isOpen_fracIdeal
  measurableSet_fracIdeal cube_eq_pi haar_fracIdeal_add_one add_mem_fracIdeal neg_mem_fracIdeal
  ord_mul)

section LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem qInvSqrt_pos' : 0 < qInvSqrt K := by
  unfold qInvSqrt
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.zero_lt_one.trans (one_lt_q K))) _

theorem qInvSqrt_nonneg' : 0 ≤ qInvSqrt K := (qInvSqrt_pos' K).le

theorem qInvSqrt_ne_zero' : qInvSqrt K ≠ 0 := (qInvSqrt_pos' K).ne'

theorem isCompact_fracIdeal (m : ℤ) : IsCompact (fracIdeal K m) := by
  obtain ⟨c, hc, hord⟩ := ordZ_surjective (L := K) (m - 1)
  have hEq : c • maxIdeal K = fracIdeal K m := by
    rw [← fracIdeal_one K, smul_fracIdeal K hc 1, hord]
    congr 1; omega
  rw [← hEq]
  exact (isCompact_maxIdeal K).smul c

theorem isOpen_cube {n : ℕ} (a : Fin n → K) (γ : ℤ) : IsOpen (cube K a γ) := by
  rw [cube_eq_pi K a γ]
  exact isOpen_set_pi Set.finite_univ fun i _ => (isOpen_fracIdeal K (γ + 1)).vadd (a i)

theorem isCompact_cube {n : ℕ} (a : Fin n → K) (γ : ℤ) : IsCompact (cube K a γ) := by
  rw [cube_eq_pi K a γ]
  exact isCompact_univ_pi fun i => (isCompact_fracIdeal K (γ + 1)).vadd (a i)

theorem mem_cube_self {n : ℕ} (a : Fin n → K) (γ : ℤ) : a ∈ cube K a γ := by
  intro i
  simp [ord_zero, WithTop.coe_lt_top]

theorem isLocallyConstant_of_add_inv {n : ℕ} {E : Type*} {f : (Fin n → K) → E} (γ : ℤ)
    (hinv : ∀ a b : Fin n → K, (∀ i, (γ : WithTop ℤ) < ord K (b i)) → f (a + b) = f a) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  refine Filter.eventually_of_mem ((isOpen_cube K a γ).mem_nhds (mem_cube_self K a γ)) ?_
  intro x hx
  have hsub : a + (x - a) = x := add_sub_cancel a x
  rw [← hsub]
  exact hinv a (x - a) hx

theorem hasCompactSupport_of_vanish_outside {n : ℕ} {E : Type*} [Zero E]
    {f : (Fin n → K) → E} (γ : ℤ)
    (hsupp : ∀ a : Fin n → K, (∃ i, ¬ ((γ : WithTop ℤ) < ord K (a i))) → f a = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_cube K 0 γ) ?_
  intro a ha i
  simp only [Pi.zero_apply, sub_zero]
  by_contra hnot
  exact ha (hsupp a ⟨i, hnot⟩)

theorem isSchwartzBruhat_of_vanish_const {n : ℕ} {f : (Fin n → K) → ℂ} (γ₁ γ₂ : ℤ)
    (hsupp : ∀ a : Fin n → K, (∃ i, ¬ ((γ₁ : WithTop ℤ) < ord K (a i))) → f a = 0)
    (hinv : ∀ a b : Fin n → K, (∀ i, (γ₂ : WithTop ℤ) < ord K (b i)) → f (a + b) = f a) :
    IsSchwartzBruhat K f :=
  ⟨isLocallyConstant_of_add_inv K γ₂ hinv, hasCompactSupport_of_vanish_outside K γ₁ hsupp⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem mem_mmSub_iff (x : K) : x ∈ mmSub K ↔ x ∈ maxIdeal K := Iff.rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem quotient_out_sub_mem_maxIdeal (x : K) :
    Quotient.out (QuotientAddGroup.mk (s := mmSub K) x) - x ∈ maxIdeal K := by
  have h : QuotientAddGroup.mk (s := mmSub K) (Quotient.out (QuotientAddGroup.mk (s := mmSub K) x)) =
      QuotientAddGroup.mk (s := mmSub K) x := Quotient.out_eq _
  rw [QuotientAddGroup.eq] at h
  have hneg := (mmSub K).neg_mem h
  have heq : -(-(Quotient.out (QuotientAddGroup.mk (s := mmSub K) x)) + x) =
      Quotient.out (QuotientAddGroup.mk (s := mmSub K) x) - x := by abel
  rw [heq] at hneg
  exact hneg

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem quotient_out_eq_of_sub_mem {q₁ q₂ : K ⧸ mmSub K}
    (h : Quotient.out q₁ - Quotient.out q₂ ∈ maxIdeal K) : q₁ = q₂ := by
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
  change QuotientAddGroup.mk (s := mmSub K) (Quotient.out q₁) =
    QuotientAddGroup.mk (s := mmSub K) (Quotient.out q₂)
  rw [QuotientAddGroup.eq]
  have hneg := (mmSub K).neg_mem (show Quotient.out q₁ - Quotient.out q₂ ∈ mmSub K from h)
  have heq : -(Quotient.out q₁ - Quotient.out q₂) = -Quotient.out q₁ + Quotient.out q₂ := by abel
  rw [heq] at hneg
  exact hneg

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem quotient_out_zero_mem_maxIdeal :
    Quotient.out (0 : K ⧸ mmSub K) ∈ maxIdeal K := by
  have h := quotient_out_sub_mem_maxIdeal K (0 : K)
  simpa using h

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem quotient_out_eq_zero_iff (q : K ⧸ mmSub K) :
    Quotient.out q ∈ maxIdeal K ↔ q = 0 := by
  constructor
  · intro h
    apply quotient_out_eq_of_sub_mem K
    have h0 := quotient_out_zero_mem_maxIdeal K
    exact (mmSub K).sub_mem h h0
  · rintro rfl
    exact quotient_out_zero_mem_maxIdeal K

theorem fracIdeal_mono {m₁ m₂ : ℤ} (h : m₁ ≤ m₂) : fracIdeal K m₂ ⊆ fracIdeal K m₁ := by
  intro x hx
  exact le_trans (WithTop.coe_le_coe.mpr h) hx

theorem finite_quotient_fracIdeal (m : ℤ) :
    {q : K ⧸ mmSub K | Quotient.out q ∈ fracIdeal K m}.Finite := by
  let U : K ⧸ mmSub K → Set K := fun q => Quotient.out q +ᵥ maxIdeal K
  have hopen : ∀ q, IsOpen (U q) := fun q => (isOpen_maxIdeal K).vadd _
  have hcover : fracIdeal K m ⊆ ⋃ q : K ⧸ mmSub K, U q := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨QuotientAddGroup.mk (s := mmSub K) x, ?_⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    have h := quotient_out_sub_mem_maxIdeal K x
    have hneg := (mmSub K).neg_mem (show _ ∈ mmSub K from h)
    have heq : -(Quotient.out (QuotientAddGroup.mk (s := mmSub K) x) - x) =
        x - Quotient.out (QuotientAddGroup.mk (s := mmSub K) x) := by abel
    rw [heq] at hneg
    exact hneg
  obtain ⟨t, ht⟩ := (isCompact_fracIdeal K m).elim_finite_subcover U hopen hcover
  refine t.finite_toSet.subset ?_
  intro q hq
  have hmem : Quotient.out q ∈ ⋃ q' ∈ t, U q' := ht hq
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨q', hq't, hUq'⟩ := hmem
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hUq'
  have hqq' : q = q' := quotient_out_eq_of_sub_mem K hUq'
  rwa [hqq']

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem psi_add_maxIdeal {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) {x e : K} (he : e ∈ maxIdeal K) :
    ψ (x + e) = ψ x := by
  rw [AddChar.map_add_eq_mul, hψ.1 e he, mul_one]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem psi_quotient_out_add {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) (q₁ q₂ : K ⧸ mmSub K) :
    ψ (Quotient.out (q₁ + q₂)) = ψ (Quotient.out q₁) * ψ (Quotient.out q₂) := by
  have h : Quotient.out (q₁ + q₂) - (Quotient.out q₁ + Quotient.out q₂) ∈ maxIdeal K := by
    have hmk : QuotientAddGroup.mk (s := mmSub K) (Quotient.out q₁ + Quotient.out q₂) = q₁ + q₂ := by
      rw [QuotientAddGroup.mk_add]
      exact congrArg₂ (· + ·) (Quotient.out_eq q₁) (Quotient.out_eq q₂)
    rw [← hmk]
    exact quotient_out_sub_mem_maxIdeal K _
  have heq : Quotient.out (q₁ + q₂) =
      (Quotient.out q₁ + Quotient.out q₂) +
        (Quotient.out (q₁ + q₂) - (Quotient.out q₁ + Quotient.out q₂)) := by ring
  rw [heq, psi_add_maxIdeal K hψ h, AddChar.map_add_eq_mul]

theorem ord_neg' (x : K) : ord K (-x) = ord K x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [ord, hx, ordZ_neg]

private theorem cube_disjoint_or_eq {n : ℕ} (a b : Fin n → K) (γ : ℤ) :
    Disjoint (cube K a γ) (cube K b γ) ∨ cube K a γ = cube K b γ := by
  by_cases h : (cube K a γ ∩ cube K b γ).Nonempty
  · right
    obtain ⟨y, hya, hyb⟩ := h
    have hsub (c d : Fin n → K) (hyc : y ∈ cube K c γ) (hyd : y ∈ cube K d γ) :
        cube K c γ ⊆ cube K d γ := by
      intro x hx i
      have hxc : x i - c i ∈ fracIdeal K (γ + 1) := (lt_ord_iff_add_one_le_ord K γ _).mp (hx i)
      have hcy : c i - y i ∈ fracIdeal K (γ + 1) := by
        have := neg_mem_fracIdeal K ((lt_ord_iff_add_one_le_ord K γ _).mp (hyc i))
        simpa [neg_sub] using this
      have hyd' : y i - d i ∈ fracIdeal K (γ + 1) := (lt_ord_iff_add_one_le_ord K γ _).mp (hyd i)
      have hxd : x i - d i ∈ fracIdeal K (γ + 1) := by
        have heq : x i - d i = (x i - c i) + ((c i - y i) + (y i - d i)) := by ring
        rw [heq]
        exact add_mem_fracIdeal K hxc (add_mem_fracIdeal K hcy hyd')
      exact (lt_ord_iff_add_one_le_ord K γ _).mpr hxd
    exact Set.Subset.antisymm (hsub a b hya hyb) (hsub b a hyb hya)
  · left
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h)

section Measure

variable [MeasurableSpace K] [BorelSpace K]

theorem measurableSet_cube {n : ℕ} (a : Fin n → K) (γ : ℤ) :
    MeasurableSet (cube K a γ) := by
  rw [cube_eq_pi K a γ]
  exact MeasurableSet.univ_pi fun i => ((isOpen_fracIdeal K (γ + 1)).vadd (a i)).measurableSet

instance instIsFiniteMeasureOnCompacts_haarPi (n : ℕ) :
    IsFiniteMeasureOnCompacts (haarPi K n) := by
  refine ⟨fun s hs => ?_⟩
  have hsub : s ⊆ Set.univ.pi (fun i : Fin n => (fun x : Fin n → K => x i) '' s) :=
    fun x hx i _ => ⟨x, hx, rfl⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [haarPi_pi K]
  exact ENNReal.prod_lt_top fun i _ =>
    (hs.image (continuous_apply i)).measure_lt_top

instance instIsFiniteMeasureOnCompacts_dxMeasure (n : ℕ) :
    IsFiniteMeasureOnCompacts (dxMeasure K n) := by
  unfold dxMeasure
  have hne : ENNReal.ofReal (qInvSqrt K ^ n) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨fun s hs => ?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top hne.lt_top hs.measure_lt_top

instance instSigmaFinite_dxMeasure (n : ℕ) : SigmaFinite (dxMeasure K n) := by
  refine ⟨⟨⟨spanningSets (haarPi K n), fun _ => trivial, fun k => ?_,
    iUnion_spanningSets (haarPi K n)⟩⟩⟩
  unfold dxMeasure
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top (haarPi K n) k)

instance instIsAddRightInvariant_haarPi (n : ℕ) :
    (haarPi K n).IsAddRightInvariant := by
  unfold haarPi
  infer_instance

instance instIsAddRightInvariant_dxMeasure (n : ℕ) :
    (dxMeasure K n).IsAddRightInvariant := by
  unfold dxMeasure
  infer_instance

theorem integrable_of_vanish_const {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Fin n → K) → E} (γ₁ γ₂ : ℤ)
    (hsupp : ∀ a : Fin n → K, (∃ i, ¬ ((γ₁ : WithTop ℤ) < ord K (a i))) → f a = 0)
    (hinv : ∀ a b : Fin n → K, (∀ i, (γ₂ : WithTop ℤ) < ord K (b i)) → f (a + b) = f a) :
    Integrable f (dxMeasure K n) := by
  have hconst (a : Fin n → K) : ∀ x ∈ cube K a γ₂, f x = f a := by
    intro x hx
    have heq : a + (x - a) = x := add_sub_cancel a x
    rw [← heq]
    exact hinv a (x - a) hx
  have hcover : cube K (0 : Fin n → K) γ₁ ⊆ ⋃ a : Fin n → K, cube K a γ₂ :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, mem_cube_self K x γ₂⟩
  obtain ⟨t, ht⟩ := (isCompact_cube K (0 : Fin n → K) γ₁).elim_finite_subcover
    (fun a => cube K a γ₂) (fun a => isOpen_cube K a γ₂) hcover
  have hfsupp : Function.support f ⊆ ⋃ a ∈ t, cube K a γ₂ := by
    intro x hx
    apply ht
    intro i
    simp only [Pi.zero_apply, sub_zero]
    by_contra hnot
    exact hx (hsupp x ⟨i, hnot⟩)
  suffices hgen : ∀ (s : Finset (Fin n → K)) (g : (Fin n → K) → E),
      Function.support g ⊆ ⋃ a ∈ s, cube K a γ₂ →
      (∀ a ∈ s, ∃ c : E, ∀ x ∈ cube K a γ₂, g x = c) →
      Integrable g (dxMeasure K n) from
    hgen t f hfsupp (fun a _ => ⟨f a, hconst a⟩)
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro g hgs _
      have hg0 : g = 0 := by
        funext x
        by_contra hx
        have := hgs hx
        simp at this
      rw [hg0]
      exact integrable_zero _ _ _
  | @insert a s ha ih =>
      intro g hgs hgc
      let C : Set (Fin n → K) := cube K a γ₂
      have hCmeas : MeasurableSet C := measurableSet_cube K a γ₂
      have hCfin : dxMeasure K n C < ⊤ := (isCompact_cube K a γ₂).measure_lt_top
      obtain ⟨ca, hca⟩ := hgc a (Finset.mem_insert_self a s)
      have hsplit : g = C.indicator (fun _ => ca) + Cᶜ.indicator g := by
        funext x
        by_cases hx : x ∈ C
        · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), hca x hx]
        · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx)]
      have h1 : Integrable (C.indicator fun _ => ca) (dxMeasure K n) :=
        (integrableOn_const (hs := hCfin.ne)).integrable_indicator hCmeas
      have h2 : Integrable (Cᶜ.indicator g) (dxMeasure K n) := by
        apply ih
        · intro x hx
          have hgx : g x ≠ 0 := fun h0 => hx (by simp [h0])
          have hxC : x ∉ C := fun hC => hx (by simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hC)])
          have hmem := hgs hgx
          simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop] at hmem ⊢
          obtain ⟨b, rfl | hbs, hxb⟩ := hmem
          · exact (hxC hxb).elim
          · exact ⟨b, hbs, hxb⟩
        · intro b hbs
          rcases cube_disjoint_or_eq K a b γ₂ with hdisj | heq
          · obtain ⟨cb, hcb⟩ := hgc b (Finset.mem_insert_of_mem hbs)
            refine ⟨cb, fun x hx => ?_⟩
            have hxC : x ∈ Cᶜ := Set.disjoint_right.mp hdisj hx
            rw [Set.indicator_of_mem hxC, hcb x hx]
          · refine ⟨0, fun x hx => ?_⟩
            have hxC : x ∈ C := show x ∈ cube K a γ₂ from heq.symm ▸ hx
            rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxC)]
      rw [hsplit]
      exact h1.add h2

theorem fourierDx_eq_zero_of_const_ball {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) {n : ℕ}
    {h : (Fin n → K) → ℂ} {γ : ℤ}
    (hinv : ∀ x b : Fin n → K, (∀ i, (γ : WithTop ℤ) < ord K (b i)) → h (x + b) = h x)
    {y : Fin n → K} (hy : ∃ i, ¬ ((-γ : ℤ) : WithTop ℤ) ≤ ord K (y i)) :
    fourierDx K ψ h y = 0 := by
  obtain ⟨i₀, hi₀⟩ := hy
  have hy0 : y i₀ ≠ 0 := by
    intro h0
    rw [h0, ord_zero] at hi₀
    exact hi₀ le_top
  have hylt : ordZ K (y i₀) < -γ := by
    rw [ord_of_ne_zero hy0, WithTop.coe_le_coe] at hi₀
    omega
  obtain ⟨u, hu, hψu⟩ := hψ.2
  let b : Fin n → K := Pi.single i₀ (u * (y i₀)⁻¹)
  have hb : ∀ i, (γ : WithTop ℤ) < ord K (b i) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [b, Pi.single_eq_same]
      rw [lt_ord_iff_add_one_le_ord K γ, ord_mul K u (y i)⁻¹,
        ord_of_ne_zero (inv_ne_zero hy0), ordZ_inv]
      have hu0 : ((0 : ℤ) : WithTop ℤ) ≤ ord K u := by
        rw [← fracIdeal_zero K] at hu; exact hu
      calc ((γ + 1 : ℤ) : WithTop ℤ)
          ≤ ((0 : ℤ) : WithTop ℤ) + ((-ordZ K (y i) : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add, WithTop.coe_le_coe]; omega
        _ ≤ ord K u + ((-ordZ K (y i) : ℤ) : WithTop ℤ) := add_le_add_left hu0 _
    · simp [b, Pi.single_eq_of_ne hi, ord_zero, WithTop.coe_lt_top]
  have hdot (x : Fin n → K) : dot K (x + b) y = dot K x y + u := by
    unfold dot
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i₀]
    · simp [b, inv_mul_cancel_right₀ hy0]
    · intro i _ hne
      simp [b, Pi.single_eq_of_ne hne]
    · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
  let J : ℂ := fourierDx K ψ h y
  have hshift : J = ψ u * J := by
    dsimp only [J, fourierDx]
    have hfun : (fun x : Fin n → K => h (x + b) * ψ (dot K (x + b) y)) =
        fun x => ψ u * (h x * ψ (dot K x y)) := by
      funext x
      rw [hinv x b hb, hdot x, AddChar.map_add_eq_mul]
      ring
    conv_lhs =>
      rw [← integral_add_right_eq_self (μ := dxMeasure K n) (fun x => h x * ψ (dot K x y)) b,
        hfun, integral_const_mul]
  have hzero : (ψ u - 1) * J = 0 := by linear_combination -hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hψu)

theorem dxMeasure_one_cube_zero (c : K) :
    dxMeasure K 1 {u : Fin 1 → K | u 0 - c ∈ maxIdeal K} = ENNReal.ofReal (qInvSqrt K) := by
  have hset : {u : Fin 1 → K | u 0 - c ∈ maxIdeal K} = cube K (fun _ => c) 0 := by
    ext u
    simp only [cube, Set.mem_ofPred_eq, Fin.forall_fin_one, lt_ord_iff_add_one_le_ord,
      zero_add, ← fracIdeal_one K, fracIdeal]
  rw [hset, dxMeasure, Measure.smul_apply, smul_eq_mul, pow_one,
    (SpecializingHK.PaperII.Section5.cubeFacts K (fun _ => c) 0).2]
  simp

theorem integral_dx1_single_coset (c : K) {g : K → ℝ}
    (hg : ∀ u e : K, e ∈ maxIdeal K → g (u + e) = g u) :
    (qInvSqrt K)⁻¹ *
      ∫ u : Fin 1 → K, (if u 0 - c ∈ maxIdeal K then g (u 0) else 0) ∂(dxMeasure K 1) = g c := by
  let E : Set (Fin 1 → K) := {u | u 0 - c ∈ maxIdeal K}
  have hEmeas : MeasurableSet E :=
    ((isOpen_maxIdeal K).preimage ((continuous_apply 0).sub continuous_const)).measurableSet
  have hind : (fun u : Fin 1 → K => if u 0 - c ∈ maxIdeal K then g (u 0) else 0) =
      E.indicator (fun _ => g c) := by
    funext u
    by_cases hu : u 0 - c ∈ maxIdeal K
    · rw [Set.indicator_of_mem (show u ∈ E from hu), ite_eq_left_iff.mpr (fun h => (h hu).elim)]
      have heq : u 0 = c + (u 0 - c) := by ring
      rw [heq, hg c (u 0 - c) hu]
    · rw [Set.indicator_of_notMem (show u ∉ E from hu), ite_eq_right_iff.mpr (fun h => (hu h).elim)]
  rw [hind, integral_indicator hEmeas, setIntegral_const, Measure.real_def,
    dxMeasure_one_cube_zero K c, ENNReal.toReal_ofReal (qInvSqrt_nonneg' K), smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (qInvSqrt_ne_zero' K), one_mul]

theorem integral_dx1_mul_inv_qInvSqrt_eq_finsum {f : K → ℝ}
    (hinv : ∀ u e : K, e ∈ maxIdeal K → f (u + e) = f u)
    (m : ℤ) (hsupp : ∀ u : K, ¬ ((m : WithTop ℤ) ≤ ord K u) → f u = 0) :
    (qInvSqrt K)⁻¹ * ∫ u : Fin 1 → K, f (u 0) ∂(dxMeasure K 1) =
      ∑ᶠ q : K ⧸ mmSub K, f (Quotient.out q) := by
  let m' : ℤ := min m 1
  have hm'1 : m' ≤ 1 := min_le_right m 1
  have hm'm : m' ≤ m := min_le_left m 1
  have hfin := finite_quotient_fracIdeal K m'
  let S : Finset (K ⧸ mmSub K) := hfin.toFinset
  have hmemS (q : K ⧸ mmSub K) : q ∈ S ↔ Quotient.out q ∈ fracIdeal K m' :=
    Set.Finite.mem_toFinset hfin
  have hsupp_q (q : K ⧸ mmSub K) (hq : q ∉ S) : f (Quotient.out q) = 0 := by
    apply hsupp
    intro hle
    exact hq ((hmemS q).mpr (fracIdeal_mono K hm'm hle))
  have hfun : (fun u : Fin 1 → K => f (u 0)) =
      fun u => ∑ q ∈ S, (if u 0 - Quotient.out q ∈ maxIdeal K then f (u 0) else 0) := by
    funext u
    let q₀ : K ⧸ mmSub K := QuotientAddGroup.mk (s := mmSub K) (u 0)
    have hdiff0 : u 0 - Quotient.out q₀ ∈ maxIdeal K := by
      have h := quotient_out_sub_mem_maxIdeal K (u 0)
      have hneg := (mmSub K).neg_mem (show _ ∈ mmSub K from h)
      have heq : -(Quotient.out q₀ - u 0) = u 0 - Quotient.out q₀ := by abel
      rw [heq] at hneg
      exact hneg
    have hiff (q : K ⧸ mmSub K) : u 0 - Quotient.out q ∈ maxIdeal K ↔ q = q₀ := by
      constructor
      · intro h
        apply quotient_out_eq_of_sub_mem K
        have hsub := (mmSub K).sub_mem hdiff0 h
        have heq : (u 0 - Quotient.out q₀) - (u 0 - Quotient.out q) =
            Quotient.out q - Quotient.out q₀ := by ring
        rw [heq] at hsub
        exact hsub
      · rintro rfl; exact hdiff0
    by_cases hq₀ : q₀ ∈ S
    · rw [Finset.sum_eq_single q₀]
      · exact (ite_eq_left_iff.mpr fun h => (h hdiff0).elim).symm
      · intro q _ hne
        exact ite_eq_right_iff.mpr fun h => (hne ((hiff q).mp h)).elim
      · intro hnot; exact (hnot hq₀).elim
    · rw [Finset.sum_eq_zero]
      · have heq : u 0 = Quotient.out q₀ + (u 0 - Quotient.out q₀) := by ring
        rw [heq, hinv _ _ hdiff0, hsupp_q q₀ hq₀]
      · intro q hq
        exact ite_eq_right_iff.mpr fun h => (hq₀ ((hiff q).mp h ▸ hq)).elim
  have hint (q : K ⧸ mmSub K) :
      Integrable (fun u : Fin 1 → K =>
        if u 0 - Quotient.out q ∈ maxIdeal K then f (u 0) else 0) (dxMeasure K 1) := by
    let E : Set (Fin 1 → K) := {u | u 0 - Quotient.out q ∈ maxIdeal K}
    have hEmeas : MeasurableSet E :=
      ((isOpen_maxIdeal K).preimage ((continuous_apply 0).sub continuous_const)).measurableSet
    have hEfin : dxMeasure K 1 E < ⊤ := by
      rw [dxMeasure_one_cube_zero K (Quotient.out q)]
      exact ENNReal.ofReal_lt_top
    have hEq : (fun u : Fin 1 → K => if u 0 - Quotient.out q ∈ maxIdeal K then f (u 0) else 0) =
        E.indicator (fun _ => f (Quotient.out q)) := by
      funext u
      by_cases hu : u 0 - Quotient.out q ∈ maxIdeal K
      · rw [Set.indicator_of_mem (show u ∈ E from hu), ite_eq_left_iff.mpr fun h => (h hu).elim]
        have heq : u 0 = Quotient.out q + (u 0 - Quotient.out q) := by ring
        rw [heq, hinv _ _ hu]
      · rw [Set.indicator_of_notMem (show u ∉ E from hu), ite_eq_right_iff.mpr fun h => (hu h).elim]
    rw [hEq, integrable_indicator_iff hEmeas]
    exact integrableOn_const (hs := hEfin.ne)
  rw [hfun, integral_finsetSum S (fun q _ => hint q), Finset.mul_sum]
  have hsum_eq : ∑ q ∈ S, (qInvSqrt K)⁻¹ *
        ∫ u : Fin 1 → K, (if u 0 - Quotient.out q ∈ maxIdeal K then f (u 0) else 0) ∂(dxMeasure K 1) =
      ∑ q ∈ S, f (Quotient.out q) :=
    Finset.sum_congr rfl fun q _ => integral_dx1_single_coset K (Quotient.out q) hinv
  rw [hsum_eq]
  exact (finsum_eq_sum_of_support_subset _ (fun q hq => by
    by_contra hnot
    exact hq (hsupp_q q hnot))).symm

/-! ### Fubini's theorem for `dxMeasure` -/

private def dxAppendEquiv (n m : ℕ) :
    ((Fin n → K) × (Fin m → K)) ≃ᵐ (Fin (n + m) → K) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => K)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m) => K) finSumFinEquiv)

omit [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [BorelSpace K] in
private theorem dxAppendEquiv_apply (n m : ℕ) (z : (Fin n → K) × (Fin m → K)) :
    dxAppendEquiv K n m z = Fin.append z.1 z.2 := by
  funext i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)).surjective i
  change MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m) => K) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => K)).symm z)
    (finSumFinEquiv j) = Fin.append z.1 z.2 (finSumFinEquiv j)
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases j with
  | inl i => exact (Fin.append_left z.1 z.2 i).symm
  | inr i => exact (Fin.append_right z.1 z.2 i).symm

private theorem measurePreserving_dxAppendEquiv_haarPi (n m : ℕ) :
    MeasurePreserving (dxAppendEquiv K n m)
      ((haarPi K n).prod (haarPi K m)) (haarPi K (n + m)) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (n + m) => haar K)
    (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m))).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin m => haar K))

private theorem integrable_haarPi_of_dxMeasure {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Fin k → K) → E}
    (hf : Integrable f (dxMeasure K k)) : Integrable f (haarPi K k) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (qInvSqrt K ^ k)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (qInvSqrt_pos' K) k)).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsmul : Integrable f (c⁻¹ • dxMeasure K k) :=
    hf.smul_measure (ENNReal.inv_ne_top.mpr hc0)
  have heq : c⁻¹ • dxMeasure K k = haarPi K k := by
    change c⁻¹ • (c • haarPi K k) = haarPi K k
    rw [smul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul]
  rwa [heq] at hsmul

theorem integral_dxMeasure_append {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin (n + m) → K) → E} (hf : Integrable f (dxMeasure K (n + m))) :
    (∫ z, f z ∂(dxMeasure K (n + m))) =
      ∫ x, (∫ y, f (Fin.append x y) ∂(dxMeasure K m)) ∂(dxMeasure K n) := by
  have hqnn : ∀ k : ℕ, 0 ≤ qInvSqrt K ^ k := fun k => pow_nonneg (qInvSqrt_nonneg' K) k
  have hf_haar : Integrable f (haarPi K (n + m)) := integrable_haarPi_of_dxMeasure K hf
  have hmp := measurePreserving_dxAppendEquiv_haarPi K n m
  have hf_prod : Integrable (f ∘ dxAppendEquiv K n m) ((haarPi K n).prod (haarPi K m)) :=
    (hmp.integrable_comp_emb (dxAppendEquiv K n m).measurableEmbedding).mpr hf_haar
  have h1 : (∫ z, f z ∂(dxMeasure K (n + m))) =
      (qInvSqrt K ^ (n + m)) • ∫ z, f z ∂(haarPi K (n + m)) := by
    unfold dxMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hqnn (n + m))]
  have h2 : (∫ z, f z ∂(haarPi K (n + m))) =
      ∫ p, f (dxAppendEquiv K n m p) ∂((haarPi K n).prod (haarPi K m)) :=
    (hmp.integral_comp' (g := f)).symm
  have h3 : (∫ p, f (dxAppendEquiv K n m p) ∂((haarPi K n).prod (haarPi K m))) =
      ∫ x, (∫ y, f (Fin.append x y) ∂(haarPi K m)) ∂(haarPi K n) := by
    simpa only [Function.comp_def, dxAppendEquiv_apply] using
      MeasureTheory.integral_prod (f ∘ dxAppendEquiv K n m) hf_prod
  rw [h1, h2, h3, pow_add, mul_smul]
  unfold dxMeasure
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (hqnn m), ENNReal.toReal_ofReal (hqnn n)]
  rw [← integral_smul]

theorem integral_dxMeasure_append_comm {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin (n + m) → K) → E} (hf : Integrable f (dxMeasure K (n + m))) :
    (∫ z, f z ∂(dxMeasure K (n + m))) =
      ∫ y, (∫ x, f (Fin.append x y) ∂(dxMeasure K n)) ∂(dxMeasure K m) := by
  have hqnn : ∀ k : ℕ, 0 ≤ qInvSqrt K ^ k := fun k => pow_nonneg (qInvSqrt_nonneg' K) k
  have hf_haar : Integrable f (haarPi K (n + m)) := integrable_haarPi_of_dxMeasure K hf
  have hmp := measurePreserving_dxAppendEquiv_haarPi K n m
  have hf_prod : Integrable (f ∘ dxAppendEquiv K n m) ((haarPi K n).prod (haarPi K m)) :=
    (hmp.integrable_comp_emb (dxAppendEquiv K n m).measurableEmbedding).mpr hf_haar
  have h1 : (∫ z, f z ∂(dxMeasure K (n + m))) =
      (qInvSqrt K ^ (n + m)) • ∫ z, f z ∂(haarPi K (n + m)) := by
    unfold dxMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hqnn (n + m))]
  have h2 : (∫ z, f z ∂(haarPi K (n + m))) =
      ∫ p, f (dxAppendEquiv K n m p) ∂((haarPi K n).prod (haarPi K m)) :=
    (hmp.integral_comp' (g := f)).symm
  have h3 : (∫ p, f (dxAppendEquiv K n m p) ∂((haarPi K n).prod (haarPi K m))) =
      ∫ y, (∫ x, f (Fin.append x y) ∂(haarPi K n)) ∂(haarPi K m) := by
    simpa only [Function.comp_def, dxAppendEquiv_apply] using
      MeasureTheory.integral_prod_symm (f ∘ dxAppendEquiv K n m) hf_prod
  rw [h1, h2, h3, pow_add, mul_comm, mul_smul]
  unfold dxMeasure
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (hqnn n), ENNReal.toReal_ofReal (hqnn m)]
  rw [← integral_smul]

end Measure

end LocalField

end SpecializingHK.PaperIII.Section3.SchwartzAux
