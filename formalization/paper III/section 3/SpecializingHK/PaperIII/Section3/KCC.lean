import SpecializingHK.PaperIII.Section3.Fn
import SpecializingHK.PaperIII.Section3.Spec32
import SpecializingHK.PaperIII.Section3.KCCAux

/-!
# Paper III, Proposition 3.5: the specialization of `KCC`

`KCC_{𝕊_ϖ} = fn^b(Ω) ⧸ fn^b(VF/𝒪)` is Fourier-ACVF's `FourierSection3.Bdd.KCC Sf` over the setting
`Sf = fourierSetting hc S`: `fn^b(Ω)` (`FnOmega`) is the ring of the `𝔐`-invariant functions on `VF` under the
normalized convolution `Φ * Ψ = 𝐪 ∫ Φ(x) Ψ(a - x)`, and `fn^b(VF/𝒪)` (`fnVOIdeal`) its ideal of `𝒪`-invariant
functions. For a function `Φ` on `VF` with representative `R`, `Φ_L(d) = repLocal R L ![d]` (Corollary 3.4).

* `spPsi Φ_L ψ = ∑_{d ∈ L/𝔪_L} Φ_L(d) ψ(d)` (a `finsum` over the quotient `L ⧸ 𝔪_L`).
* `proposition_3_5_1` … `proposition_3_5_5`: items (1)–(5) of the paper.

Item (5) is stated for Fourier-ACVF's `fn(A, KCC) = ifnAKCC Sf n A`: a function is given by a representative
`F ∈ fn(VF^{1+n}, KRC)` invariant under `𝔐` in the character coordinate, which Fourier-ACVF puts first
(`F(d, a)`), where the paper puts it last (`f̃(a, d)`); `f_{L,ψ}(a) = ∑_{d ∈ L/𝔪_L} F_L(d, a) ψ(d)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF vfValue)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi)

/-! ### `L ⧸ 𝔪_L` and the character sums -/

section Local

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- `𝔪_L` as an additive subgroup of `L`. -/
def mmSub : AddSubgroup K where
  carrier := maxIdeal K
  zero_mem' := by
    show vL K 0 < 1
    rw [map_zero]
    exact zero_lt_one
  add_mem' := fun ha hb => lt_of_le_of_lt ((vL K).map_add _ _) (max_lt ha hb)
  neg_mem' := fun ha => by
    change vL K (-_) < 1
    rwa [Valuation.map_neg]

variable {K}

/-- **`sp_ψ(Φ) = ∑_{d ∈ L/𝔪_L} Φ(d) ψ(d)`** for a function `Φ : L → ℝ` (a finite sum when `Φ` is
`𝔪_L`-invariant with bounded support). -/
def spPsi (Φ : K → ℝ) (ψ : AddChar K ℂ) : ℂ :=
  ∑ᶠ d : K ⧸ mmSub K, (Φ (Quotient.out d) : ℂ) * ψ (Quotient.out d)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem mk_out (d : K ⧸ mmSub K) :
    (QuotientAddGroup.mk (Quotient.out d) : K ⧸ mmSub K) = d :=
  Quotient.out_eq d

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem out_mk_sub_mem (x : K) :
    Quotient.out (QuotientAddGroup.mk x : K ⧸ mmSub K) - x ∈ maxIdeal K := by
  have hmk : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk x : K ⧸ mmSub K)) :
      K ⧸ mmSub K) = QuotientAddGroup.mk x := mk_out _
  have hmem : -Quotient.out (QuotientAddGroup.mk x : K ⧸ mmSub K) + x ∈ mmSub K :=
    QuotientAddGroup.eq.mp hmk
  have hneg := (mmSub K).neg_mem hmem
  change Quotient.out (QuotientAddGroup.mk x : K ⧸ mmSub K) - x ∈ mmSub K
  simpa [sub_eq_add_neg, add_comm] using hneg

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem out_add_sub_mem (d d' : K ⧸ mmSub K) :
    Quotient.out (d + d') - (Quotient.out d + Quotient.out d') ∈ maxIdeal K := by
  have heq : (QuotientAddGroup.mk (Quotient.out d + Quotient.out d') : K ⧸ mmSub K) = d + d' := by
    rw [QuotientAddGroup.mk_add, mk_out, mk_out]
  rw [← heq]
  exact out_mk_sub_mem (Quotient.out d + Quotient.out d')

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem inv_of_sub_mem_maxIdeal {Φ : K → ℝ}
    (hinv : ∀ d e : K, e ∈ maxIdeal K → Φ (d + e) = Φ d) {x y : K}
    (h : x - y ∈ maxIdeal K) : Φ x = Φ y := by
  rw [show x = y + (x - y) by ring]
  exact hinv y (x - y) h

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem inv_out_mk {Φ : K → ℝ}
    (hinv : ∀ d e : K, e ∈ maxIdeal K → Φ (d + e) = Φ d) (x : K) :
    Φ (Quotient.out (QuotientAddGroup.mk x : K ⧸ mmSub K)) = Φ x :=
  inv_of_sub_mem_maxIdeal hinv (out_mk_sub_mem x)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem psi_of_sub_mem_maxIdeal {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) {x y : K}
    (h : x - y ∈ maxIdeal K) : ψ x = ψ y := by
  rw [show x = y + (x - y) by ring, AddChar.map_add_eq_mul, hψ.1 _ h, mul_one]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem psi_out_mk {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) (x : K) :
    ψ (Quotient.out (QuotientAddGroup.mk x : K ⧸ mmSub K)) = ψ x :=
  psi_of_sub_mem_maxIdeal hψ (out_mk_sub_mem x)

open scoped Pointwise in
private theorem ballCosets_finite (γ : ℤ) :
    {d : K ⧸ mmSub K | (γ : WithTop ℤ) < ord K (Quotient.out d)}.Finite := by
  obtain ⟨u, hu0, huord⟩ := ordZ_surjective (L := K) (min γ 0)
  let C : Set K := {x : K | vL K x ≤ vL K u}
  have hC : IsCompact C := IsNonarchimedeanLocalField.isCompact_closedBall K (vL K u)
  let U : K ⧸ mmSub K → Set K := fun d => Quotient.out d +ᵥ maxIdeal K
  have hU_open : ∀ d, IsOpen (U d) := fun d => (isOpen_maxIdeal K).vadd (Quotient.out d)
  have hcover : C ⊆ ⋃ d : K ⧸ mmSub K, U d := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨QuotientAddGroup.mk x, ?_⟩
    have hsub : x - Quotient.out (QuotientAddGroup.mk x : K ⧸ mmSub K) ∈ maxIdeal K := by
      have h := (mmSub K).neg_mem (out_mk_sub_mem x)
      change x - Quotient.out (QuotientAddGroup.mk x : K ⧸ mmSub K) ∈ mmSub K
      simpa [sub_eq_add_neg, add_comm] using h
    exact Set.mem_vadd_set.mpr ⟨x - Quotient.out (QuotientAddGroup.mk x : K ⧸ mmSub K), hsub,
      by simp [vadd_eq_add]⟩
  obtain ⟨F, hF⟩ := hC.elim_finite_subcover U hU_open hcover
  have hdisj : Pairwise fun d₁ d₂ => Disjoint (U d₁) (U d₂) := by
    intro d₁ d₂ hne
    refine Set.disjoint_left.mpr fun x h₁ h₂ => hne ?_
    obtain ⟨y₁, hy₁, rfl⟩ := Set.mem_vadd_set.mp h₁
    obtain ⟨y₂, hy₂, h2⟩ := Set.mem_vadd_set.mp h₂
    have hsub : -Quotient.out d₁ + Quotient.out d₂ ∈ mmSub K := by
      have h : -Quotient.out d₁ + Quotient.out d₂ = y₁ - y₂ := by
        simp only [vadd_eq_add] at h2
        linear_combination h2
      rw [h]
      exact (mmSub K).sub_mem hy₁ hy₂
    have hmk : (QuotientAddGroup.mk (Quotient.out d₁) : K ⧸ mmSub K) =
        QuotientAddGroup.mk (Quotient.out d₂) := QuotientAddGroup.eq.mpr hsub
    simpa only [mk_out] using hmk
  refine F.finite_toSet.subset fun d hd => ?_
  have hdC : Quotient.out d ∈ C := by
    by_cases h0 : Quotient.out d = 0
    · change vL K (Quotient.out d) ≤ vL K u
      rw [h0, map_zero]
      exact zero_le
    · change vL K (Quotient.out d) ≤ vL K u
      rw [vL_le_iff h0 hu0, huord]
      rw [Set.mem_ofPred_eq, ord_of_ne_zero h0, WithTop.coe_lt_coe] at hd
      exact (min_le_left γ 0).trans hd.le
  obtain ⟨d', hd'F, hmem⟩ := Set.mem_iUnion₂.mp (hF hdC)
  have hself : Quotient.out d ∈ U d :=
    Set.mem_vadd_set.mpr ⟨0, (mmSub K).zero_mem, by simp [vadd_eq_add]⟩
  have heq : d = d' := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hself hmem
  exact heq ▸ hd'F

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem spPsi_eq_zero_of_integers_inv {Φ : K → ℝ}
    (hinv : ∀ d e : K, e ∈ integers K → Φ (d + e) = Φ d)
    (hfin : (Function.support fun d : K ⧸ mmSub K => Φ (Quotient.out d)).Finite)
    {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) : spPsi Φ ψ = 0 := by
  obtain ⟨u, hu, hψu⟩ := hψ.2
  let e : (K ⧸ mmSub K) ≃ (K ⧸ mmSub K) := Equiv.addRight (QuotientAddGroup.mk u)
  let f : K ⧸ mmSub K → ℂ := fun d => (Φ (Quotient.out d) : ℂ) * ψ (Quotient.out d)
  have hsupp : (Function.support f).Finite :=
    hfin.subset fun d hd => by
      intro h0
      exact hd (by simp [f, h0])
  have hterm : ∀ d : K ⧸ mmSub K, f d * ψ u = f (e d) := by
    intro d
    have hsub : Quotient.out (e d) - (Quotient.out d + u) ∈ maxIdeal K := by
      have heq : (QuotientAddGroup.mk (Quotient.out d + u) : K ⧸ mmSub K) = e d := by
        rw [QuotientAddGroup.mk_add, mk_out]
        rfl
      rw [← heq]
      exact out_mk_sub_mem (Quotient.out d + u)
    have hΦ : Φ (Quotient.out (e d)) = Φ (Quotient.out d) := by
      have h1 : Φ (Quotient.out (e d)) = Φ (Quotient.out d + u) :=
        inv_of_sub_mem_maxIdeal (fun d' e' he' => hinv d' e' (show vL K e' ≤ 1 from le_of_lt he')) hsub
      rw [h1, hinv _ u hu]
    have hψ' : ψ (Quotient.out (e d)) = ψ (Quotient.out d) * ψ u := by
      rw [psi_of_sub_mem_maxIdeal hψ hsub, AddChar.map_add_eq_mul]
    simp only [f, hΦ, hψ', mul_assoc]
  have hψu_ne : ψ u ≠ 0 := by
    intro h0
    have h1 : ψ u * ψ (-u) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hmul : spPsi Φ ψ * ψ u = spPsi Φ ψ := by
    change (∑ᶠ d, f d) * ψ u = ∑ᶠ d, f d
    rw [finsum_eq_sum _ hsupp, Finset.sum_mul]
    have himg : hsupp.toFinset.map e.toEmbedding = hsupp.toFinset := by
      ext d'
      simp only [Finset.mem_map, Set.Finite.mem_toFinset, Function.mem_support,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨d, hd, rfl⟩
        rw [← hterm d]
        exact mul_ne_zero hd hψu_ne
      · intro hd'
        refine ⟨e.symm d', ?_, e.apply_symm_apply d'⟩
        intro h0
        have := hterm (e.symm d')
        rw [h0, zero_mul, e.apply_symm_apply] at this
        exact hd' this.symm
    simp_rw [hterm]
    have hsum := Finset.sum_map hsupp.toFinset e.toEmbedding f
    rw [himg] at hsum
    exact hsum.symm
  have h0 : spPsi Φ ψ * (ψ u - 1) = 0 := by
    rw [mul_sub, mul_one, hmul, sub_self]
  exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hψu)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem spPsi_add {Φ Ψ : K → ℝ}
    (hΦ : (Function.support fun d : K ⧸ mmSub K => Φ (Quotient.out d)).Finite)
    (hΨ : (Function.support fun d : K ⧸ mmSub K => Ψ (Quotient.out d)).Finite)
    (ψ : AddChar K ℂ) :
    spPsi (fun x => Φ x + Ψ x) ψ = spPsi Φ ψ + spPsi Ψ ψ := by
  have h1 : (Function.support fun d : K ⧸ mmSub K => (Φ (Quotient.out d) : ℂ) * ψ (Quotient.out d)).Finite :=
    hΦ.subset fun d hd h0 => hd (by simp [h0])
  have h2 : (Function.support fun d : K ⧸ mmSub K => (Ψ (Quotient.out d) : ℂ) * ψ (Quotient.out d)).Finite :=
    hΨ.subset fun d hd h0 => hd (by simp [h0])
  simp only [spPsi, Complex.ofReal_add, add_mul]
  exact finsum_add_distrib h1 h2

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem spPsi_sub {Φ Ψ : K → ℝ}
    (hΦ : (Function.support fun d : K ⧸ mmSub K => Φ (Quotient.out d)).Finite)
    (hΨ : (Function.support fun d : K ⧸ mmSub K => Ψ (Quotient.out d)).Finite)
    (ψ : AddChar K ℂ) :
    spPsi (fun x => Φ x - Ψ x) ψ = spPsi Φ ψ - spPsi Ψ ψ := by
  have h1 : (Function.support fun d : K ⧸ mmSub K => (Φ (Quotient.out d) : ℂ) * ψ (Quotient.out d)).Finite :=
    hΦ.subset fun d hd h0 => hd (by simp [h0])
  have h2 : (Function.support fun d : K ⧸ mmSub K => (Ψ (Quotient.out d) : ℂ) * ψ (Quotient.out d)).Finite :=
    hΨ.subset fun d hd h0 => hd (by simp [h0])
  simp only [spPsi, Complex.ofReal_sub, sub_mul]
  exact finsum_sub_distrib h1 h2

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem spPsi_indicator_mm (c : ℝ) {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) :
    spPsi (fun d => if d ∈ maxIdeal K then c else 0) ψ = (c : ℂ) := by
  have hterm : ∀ d : K ⧸ mmSub K,
      ((if Quotient.out d ∈ maxIdeal K then c else 0 : ℝ) : ℂ) * ψ (Quotient.out d) =
        if d = 0 then (c : ℂ) else 0 := by
    intro d
    have hiff : Quotient.out d ∈ maxIdeal K ↔ d = 0 := by
      change Quotient.out d ∈ mmSub K ↔ d = 0
      rw [← QuotientAddGroup.eq_zero_iff, mk_out]
    by_cases hd : d = 0
    · subst hd
      have hm : Quotient.out (0 : K ⧸ mmSub K) ∈ maxIdeal K := hiff.mpr rfl
      simp only [hm, ↓reduceIte, hψ.1 _ hm, mul_one]
    · have hm : Quotient.out d ∉ maxIdeal K := fun h => hd (hiff.mp h)
      simp only [hd, hm, ↓reduceIte, Complex.ofReal_zero, zero_mul]
  unfold spPsi
  simp_rw [hterm]
  rw [finsum_eq_sum_of_support_subset _ (s := {0}) (fun d hd => by
    simp only [Finset.coe_singleton, Set.mem_singleton_iff]
    by_contra hne
    exact hd (by simp [hne]))]
  simp

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem spPsi_indicator_translate_mm (a : K) {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) :
    spPsi (fun d => if d - a ∈ maxIdeal K then (1 : ℝ) else 0) ψ = ψ a := by
  let d₀ : K ⧸ mmSub K := QuotientAddGroup.mk a
  have hterm : ∀ d : K ⧸ mmSub K,
      ((if Quotient.out d - a ∈ maxIdeal K then (1 : ℝ) else 0 : ℝ) : ℂ) * ψ (Quotient.out d) =
        if d = d₀ then ψ a else 0 := by
    intro d
    have hiff : Quotient.out d - a ∈ maxIdeal K ↔ d = d₀ := by
      change Quotient.out d - a ∈ mmSub K ↔ d = QuotientAddGroup.mk a
      constructor
      · intro h
        have hneg : -Quotient.out d + a ∈ mmSub K := by
          have := (mmSub K).neg_mem h
          simpa [sub_eq_add_neg, add_comm] using this
        have hmk : (QuotientAddGroup.mk (Quotient.out d) : K ⧸ mmSub K) = QuotientAddGroup.mk a :=
          QuotientAddGroup.eq.mpr hneg
        simpa only [mk_out] using hmk
      · rintro rfl
        exact out_mk_sub_mem a
    by_cases hd : d = d₀
    · subst hd
      have hm : Quotient.out d₀ - a ∈ maxIdeal K := hiff.mpr rfl
      simp only [hm, ↓reduceIte, Complex.ofReal_one, one_mul]
      exact psi_out_mk hψ a
    · have hm : Quotient.out d - a ∉ maxIdeal K := fun h => hd (hiff.mp h)
      simp only [hd, hm, ↓reduceIte, Complex.ofReal_zero, zero_mul]
  unfold spPsi
  simp_rw [hterm]
  rw [finsum_eq_sum_of_support_subset _ (s := {d₀}) (fun d hd => by
    simp only [Finset.coe_singleton, Set.mem_singleton_iff]
    by_contra hne
    exact hd (by simp [hne]))]
  simp

open scoped Pointwise in
private theorem integral_dx_of_mm_inv [MeasurableSpace K] [BorelSpace K] {f : K → ℝ}
    (hinv : ∀ d e : K, e ∈ maxIdeal K → f (d + e) = f d)
    (hfin : (Function.support fun d : K ⧸ mmSub K => f (Quotient.out d)).Finite) :
    ∫ x : Fin 1 → K, f (x 0) ∂(dxMeasure K 1) =
      qInvSqrt K * ∑ᶠ d : K ⧸ mmSub K, f (Quotient.out d) := by
  let S : Finset (K ⧸ mmSub K) := hfin.toFinset
  let C : K ⧸ mmSub K → Set (Fin 1 → K) := fun d => {x | x 0 ∈ Quotient.out d +ᵥ maxIdeal K}
  have hC_meas : ∀ d, MeasurableSet (C d) := fun d =>
    ((isOpen_maxIdeal K).vadd (Quotient.out d)).measurableSet.preimage (measurable_pi_apply 0)
  have hC_vol : ∀ d, dxMeasure K 1 (C d) = ENNReal.ofReal (qInvSqrt K) := by
    intro d
    unfold dxMeasure
    simp only [Measure.smul_apply, smul_eq_mul, pow_one]
    have hset : C d = Set.univ.pi (fun _ : Fin 1 => Quotient.out d +ᵥ maxIdeal K) := by
      ext x; simp [C, Fin.forall_fin_one]
    rw [hset, haarPi_pi K, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      haar_vadd, haar_maxIdeal, mul_one]
  have hq_nn : 0 ≤ qInvSqrt K := by
    unfold qInvSqrt
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmem_iff : ∀ (x : Fin 1 → K) (d : K ⧸ mmSub K),
      x ∈ C d ↔ d = QuotientAddGroup.mk (x 0) := by
    intro x d
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Set.mem_vadd_set.mp hx
      have hsub : -Quotient.out d + x 0 ∈ mmSub K := by
        have h : -Quotient.out d + x 0 = y := by
          simp only [vadd_eq_add] at hyx
          linear_combination -hyx
        rw [h]; exact hy
      have hmk := QuotientAddGroup.eq.mpr hsub
      simpa only [mk_out] using hmk
    · rintro rfl
      have hsub : x 0 - Quotient.out (QuotientAddGroup.mk (x 0) : K ⧸ mmSub K) ∈ maxIdeal K := by
        have := (mmSub K).neg_mem (out_mk_sub_mem (x 0))
        change x 0 - Quotient.out (QuotientAddGroup.mk (x 0) : K ⧸ mmSub K) ∈ mmSub K
        simpa [sub_eq_add_neg, add_comm] using this
      exact Set.mem_vadd_set.mpr ⟨_, hsub, by simp [vadd_eq_add]⟩
  have hpt : (fun x : Fin 1 → K => f (x 0)) =
      fun x => ∑ d ∈ S, (C d).indicator (fun _ => f (Quotient.out d)) x := by
    funext x
    let d₀ : K ⧸ mmSub K := QuotientAddGroup.mk (x 0)
    by_cases hd₀ : d₀ ∈ S
    · rw [Finset.sum_eq_single d₀]
      · rw [Set.indicator_of_mem ((hmem_iff x d₀).mpr rfl)]
        exact (inv_out_mk hinv (x 0)).symm
      · intro d _ hne
        rw [Set.indicator_of_notMem (fun h => hne ((hmem_iff x d).mp h))]
      · intro h; exact (h hd₀).elim
    · rw [Finset.sum_eq_zero]
      · have h0 : f (Quotient.out d₀) = 0 := by
          by_contra hne
          exact hd₀ (hfin.mem_toFinset.mpr hne)
        rw [← inv_out_mk hinv (x 0), h0]
      · intro d hdS
        rw [Set.indicator_of_notMem fun h => by
          have heq : d = d₀ := (hmem_iff x d).mp h
          exact hd₀ (heq ▸ hdS)]
  rw [hpt, integral_finsetSum]
  · have hterm : ∀ d ∈ S,
        ∫ x, (C d).indicator (fun _ => f (Quotient.out d)) x ∂(dxMeasure K 1) =
          qInvSqrt K * f (Quotient.out d) := by
      intro d _
      rw [integral_indicator_const _ (hC_meas d), smul_eq_mul, Measure.real, hC_vol d,
        ENNReal.toReal_ofReal hq_nn]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← finsum_eq_sum _ hfin]
  · intro d _
    rw [integrable_indicator_iff (hC_meas d)]
    exact integrableOn_const (by rw [hC_vol d]; exact ENNReal.ofReal_ne_top)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem spPsi_conv {f g h : K → ℝ}
    (hg_inv : ∀ d e : K, e ∈ maxIdeal K → g (d + e) = g d)
    (hf_fin : (Function.support fun d : K ⧸ mmSub K => f (Quotient.out d)).Finite)
    (hg_fin : (Function.support fun d : K ⧸ mmSub K => g (Quotient.out d)).Finite)
    (hh : ∀ a : K, h a = ∑ᶠ x : K ⧸ mmSub K, f (Quotient.out x) * g (a - Quotient.out x))
    {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) :
    spPsi h ψ = spPsi f ψ * spPsi g ψ := by
  let Sf : Finset (K ⧸ mmSub K) := hf_fin.toFinset
  let Sg : Finset (K ⧸ mmSub K) := hg_fin.toFinset
  let Sh : Finset (K ⧸ mmSub K) := Sf.biUnion fun x => Sg.image fun y => x + y
  have hg_sub : ∀ d x : K ⧸ mmSub K,
      g (Quotient.out d - Quotient.out x) = g (Quotient.out (d - x)) := by
    intro d x
    have hsub : Quotient.out d - Quotient.out x - Quotient.out (d - x) ∈ maxIdeal K := by
      have h1 : Quotient.out d - (Quotient.out x + Quotient.out (d - x)) ∈ maxIdeal K := by
        have heq : x + (d - x) = d := add_sub_cancel x d
        simpa only [heq] using out_add_sub_mem x (d - x)
      simpa only [sub_add_eq_sub_sub] using h1
    exact inv_of_sub_mem_maxIdeal hg_inv hsub
  have hh_supp : Function.support (fun d : K ⧸ mmSub K =>
      (h (Quotient.out d) : ℂ) * ψ (Quotient.out d)) ⊆ (Sh : Set (K ⧸ mmSub K)) := by
    intro d hd
    have hne : h (Quotient.out d) ≠ 0 := fun h0 => hd (by simp [h0])
    rw [hh (Quotient.out d)] at hne
    have hex : ∃ x : K ⧸ mmSub K,
        f (Quotient.out x) * g (Quotient.out d - Quotient.out x) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (finsum_eq_zero_of_forall_eq_zero hall)
    obtain ⟨x, hx⟩ := hex
    have hxf : x ∈ Sf := hf_fin.mem_toFinset.mpr (left_ne_zero_of_mul hx)
    have hyg : d - x ∈ Sg := by
      refine hg_fin.mem_toFinset.mpr ?_
      rw [Function.mem_support, ← hg_sub d x]
      exact right_ne_zero_of_mul hx
    exact Finset.mem_biUnion.mpr ⟨x, hxf, Finset.mem_image.mpr ⟨d - x, hyg, add_sub_cancel x d⟩⟩
  have hsum_h : spPsi h ψ = ∑ d ∈ Sh, (h (Quotient.out d) : ℂ) * ψ (Quotient.out d) :=
    finsum_eq_sum_of_support_subset _ hh_supp
  have hh_fin : ∀ d : K ⧸ mmSub K,
      h (Quotient.out d) = ∑ x ∈ Sf, f (Quotient.out x) * g (Quotient.out d - Quotient.out x) := by
    intro d
    rw [hh (Quotient.out d)]
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    exact hf_fin.mem_toFinset.mpr (left_ne_zero_of_mul hx)
  rw [hsum_h]
  simp_rw [hh_fin, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ Sf,
      ∑ d ∈ Sh, ((f (Quotient.out x) : ℂ) * (g (Quotient.out d - Quotient.out x) : ℂ)) *
          ψ (Quotient.out d) =
        ((f (Quotient.out x) : ℂ) * ψ (Quotient.out x)) *
          ∑ y ∈ Sg, (g (Quotient.out y) : ℂ) * ψ (Quotient.out y) := by
    intro x hxSf
    rw [Finset.mul_sum]
    have hsub_img : Sg.image (fun y => x + y) ⊆ Sh :=
      Finset.subset_biUnion_of_mem (fun x => Sg.image fun y => x + y) hxSf
    rw [← Finset.sum_subset hsub_img]
    · rw [Finset.sum_image (fun y₁ _ y₂ _ h => add_left_cancel h)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hψadd : ψ (Quotient.out (x + y)) = ψ (Quotient.out x) * ψ (Quotient.out y) := by
        rw [psi_of_sub_mem_maxIdeal hψ (out_add_sub_mem x y), AddChar.map_add_eq_mul]
      have hgadd : g (Quotient.out (x + y) - Quotient.out x) = g (Quotient.out y) := by
        rw [hg_sub (x + y) x, add_sub_cancel_left]
      rw [hψadd, hgadd]
      ring
    · intro d _ hd_not
      have hnot : d - x ∉ Sg := fun hmem =>
        hd_not (Finset.mem_image.mpr ⟨d - x, hmem, add_sub_cancel x d⟩)
      have hg0 : g (Quotient.out d - Quotient.out x) = 0 := by
        rw [hg_sub d x]
        by_contra hne
        exact hnot (hg_fin.mem_toFinset.mpr hne)
      simp [hg0]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  have hSf : ∑ x ∈ Sf, (f (Quotient.out x) : ℂ) * ψ (Quotient.out x) = spPsi f ψ :=
    (finsum_eq_sum_of_support_subset _ fun x hx =>
      hf_fin.mem_toFinset.mpr fun h0 => hx (by simp [h0])).symm
  have hSg : ∑ y ∈ Sg, (g (Quotient.out y) : ℂ) * ψ (Quotient.out y) = spPsi g ψ :=
    (finsum_eq_sum_of_support_subset _ fun y hy =>
      hg_fin.mem_toFinset.mpr fun h0 => hy (by simp [h0])).symm
  rw [hSf, hSg]

end Local

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

/-- `Φ_L(d)` for a function on `VF` with representative `R`. -/
def loc1 (R : Bounded.Rep (M := M) (S.base : Set M) 1) (L : PointedLocalField) (d : L.carrier) : ℝ :=
  repLocal hc ϖ hU S hS R L ![d]

/-- **Proposition 3.5 (1).** For `Φ ∈ fn^b(Ω)` over `𝕊_ϖ` with a representative `R`: for `p_L` large, `Φ_L`
is invariant under translation by `𝔪_L` and vanishes outside a ball `𝔬(0, γ)(L)` with `γ = m v(ϖ) ∈ Γ(𝕊_ϖ)`
(one `m` for all `L`), so that `sp_ψ(Φ)` is a finite sum. -/
theorem proposition_3_5_1 (Φ : FnOmega (fourierSetting hc S))
    (R : Bounded.Rep (M := M) (S.base : Set M) 1) (hR : Quotient.mk _ R = Φ.1) :
    ∃ m : ℤ, ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      (∀ d e : L.carrier, e ∈ maxIdeal L.carrier →
        loc1 hc ϖ hU S hS R L (d + e) = loc1 hc ϖ hU S hS R L d) ∧
      (∀ d : L.carrier, ¬ (((m * eL L : ℤ) : WithTop ℤ) < ord L.carrier d) →
        loc1 hc ϖ hU S hS R L d = 0) ∧
      (Function.support fun d : L.carrier ⧸ mmSub L.carrier =>
        loc1 hc ϖ hU S hS R L (Quotient.out d)).Finite := by
  obtain ⟨N₁, hN₁⟩ := KCCAux.inv_mm_spec hc ϖ hU S hS R (hR.symm ▸ Φ.2)
  obtain ⟨m, N₂, hN₂⟩ := KCCAux.support_radius_spec hc ϖ hU S hS R
  refine ⟨m, max N₁ N₂, fun L hL => ?_⟩
  have hvan : ∀ d : L.carrier, ¬ (((m * eL L : ℤ) : WithTop ℤ) < ord L.carrier d) →
      loc1 hc ϖ hU S hS R L d = 0 := fun d hd =>
    hN₂ L ((le_max_right _ _).trans_lt hL) ![d] ⟨0, hd⟩
  refine ⟨fun d e he => hN₁ L ((le_max_left _ _).trans_lt hL) d e he, hvan, ?_⟩
  refine (ballCosets_finite (K := L.carrier) (m * eL L)).subset fun d hd => ?_
  by_contra hnot
  exact hd (hvan (Quotient.out d) hnot)

/-- **Proposition 3.5 (2).** If `Φ ∈ fn^b(VF/𝒪)` then `sp_ψ(Φ) = 0` for `p_L` large and all `ψ ∈ Ψ_L`. -/
theorem proposition_3_5_2 (Φ : FnOmega (fourierSetting hc S)) (hΦ : Φ ∈ fnVOIdeal (fourierSetting hc S))
    (R : Bounded.Rep (M := M) (S.base : Set M) 1) (hR : Quotient.mk _ R = Φ.1) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
      spPsi (loc1 hc ϖ hU S hS R L) ψ = 0 := by
  obtain ⟨N₁, hN₁⟩ := KCCAux.inv_oo_spec hc ϖ hU S hS R (hR.symm ▸ hΦ)
  obtain ⟨_, N₂, hN₂⟩ := proposition_3_5_1 hc ϖ hU S hS Φ R hR
  refine ⟨max N₁ N₂, fun L hL ψ hψ => ?_⟩
  exact spPsi_eq_zero_of_integers_inv
    (fun d e he => hN₁ L ((le_max_left _ _).trans_lt hL) d e he)
    (hN₂ L ((le_max_right _ _).trans_lt hL)).2.2 hψ

private theorem q_rpow_half_mul_qInvSqrt (L : PointedLocalField) :
    ((L.q : ℕ) : ℝ) ^ (1 / 2 : ℝ) * qInvSqrt L.carrier = 1 := by
  have hq : (0 : ℝ) < (q L.carrier : ℕ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  change ((q L.carrier : ℕ) : ℝ) ^ (1 / 2 : ℝ) * qInvSqrt L.carrier = 1
  unfold qInvSqrt
  rw [← Real.rpow_add hq]
  norm_num

/-- **Proposition 3.5 (3).** For `Φ, Ψ ∈ fn^b(Ω)` and `p_L` large,
`(Φ * Ψ)_L(a) = ∑_{x ∈ L/𝔪_L} Φ_L(x) Ψ_L(a - x)` and `sp_ψ(Φ * Ψ) = sp_ψ(Φ) sp_ψ(Ψ)`. -/
theorem proposition_3_5_3 (Φ Ψ : FnOmega (fourierSetting hc S))
    (R R' R'' : Bounded.Rep (M := M) (S.base : Set M) 1) (hR : Quotient.mk _ R = Φ.1)
    (hR' : Quotient.mk _ R' = Ψ.1) (hR'' : Quotient.mk _ R'' = (Φ * Ψ).1) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      (∀ a : L.carrier, loc1 hc ϖ hU S hS R'' L a =
        ∑ᶠ x : L.carrier ⧸ mmSub L.carrier,
          loc1 hc ϖ hU S hS R L (Quotient.out x) * loc1 hc ϖ hU S hS R' L (a - Quotient.out x)) ∧
      ∀ ψ ∈ Psi L.carrier, spPsi (loc1 hc ϖ hU S hS R'' L) ψ =
        spPsi (loc1 hc ϖ hU S hS R L) ψ * spPsi (loc1 hc ϖ hU S hS R' L) ψ := by
  let Sf := fourierSetting hc S
  let R_prod := prodRep Sf R' R
  have hmk_prod : (Quotient.mk _ R_prod : Sf.Fun (1 + 1)) = prodFun Sf Ψ.1 Φ.1 := by
    rw [← hR, ← hR']; rfl
  let R_sh : Bounded.Rep (M := M) (S.base : Set M) (1 + 1) :=
    Quotient.out (shearFun Sf (prodFun Sf Ψ.1 Φ.1))
  have hmk_sh : (Quotient.mk _ R_sh : Sf.Fun (1 + 1)) =
      Setting.Fun.unary Sf (Fin.castAdd 1 0) (Fin.natAdd 1 0) idx_ne 1 1 one_ne_zero
        Sf.one_mem_base Sf.one_mem_base (Quotient.mk _ R_prod) := by
    rw [Quotient.out_eq, hmk_prod]; rfl
  let R_pint : Bounded.Rep (M := M) (S.base : Set M) 1 := Bounded.Rep.pint R_sh
  have hmk_pint : (Quotient.mk _ R_pint : Sf.Fun 1) = convFun Sf Φ.1 Ψ.1 := by
    change Setting.Fun.pint Sf (Quotient.mk _ R_sh) = Setting.Fun.pint Sf (shearFun Sf (prodFun Sf Ψ.1 Φ.1))
    rw [Quotient.out_eq]
  have hmk_mul : (Quotient.mk _ R'' : Sf.Fun 1) = smulFun Sf (qS Sf) (Quotient.mk _ R_pint) := by
    rw [hR'', hmk_pint]; rfl
  obtain ⟨N₁, hN₁⟩ := KCCAux.repLocal_prodRep hc ϖ hU S hS R' R
  obtain ⟨N₂, hN₂⟩ := KCCAux.repLocal_unary_one_one hc ϖ hU S hS
    (Fin.castAdd 1 0) (Fin.natAdd 1 0) idx_ne R_prod R_sh hmk_sh
  obtain ⟨N₃, hN₃⟩ := corollary_3_4_2_pint hc ϖ hU S hS R_sh
  obtain ⟨N₄, hN₄⟩ := KCCAux.repLocal_smul_q hc ϖ hU S hS R_pint R'' hmk_mul
  obtain ⟨_, N₅, hN₅⟩ := proposition_3_5_1 hc ϖ hU S hS Φ R hR
  obtain ⟨_, N₆, hN₆⟩ := proposition_3_5_1 hc ϖ hU S hS Ψ R' hR'
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆), fun L hL => ?_⟩
  have hL1 : N₁ < L.p := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans_lt hL
  have hL2 : N₂ < L.p := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans_lt hL
  have hL3 : N₃ < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans_lt hL
  have hL4 : N₄ < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans_lt hL
  have hL5 : N₅ < L.p := (le_max_left _ _).trans (le_max_right _ _) |>.trans_lt hL
  have hL6 : N₆ < L.p := (le_max_right _ _).trans (le_max_right _ _) |>.trans_lt hL
  obtain ⟨hΦ_inv, _, hΦ_fin⟩ := hN₅ L hL5
  obtain ⟨hΨ_inv, _, hΨ_fin⟩ := hN₆ L hL6
  have hconv : ∀ a : L.carrier, loc1 hc ϖ hU S hS R'' L a =
      ∑ᶠ x : L.carrier ⧸ mmSub L.carrier,
        loc1 hc ϖ hU S hS R L (Quotient.out x) * loc1 hc ϖ hU S hS R' L (a - Quotient.out x) := by
    intro a
    change repLocal hc ϖ hU S hS R'' L ![a] = _
    rw [hN₄ L hL4 ![a], hN₃ L hL3 (![a])]
    have hint_eq : (fun y : Fin 1 → L.carrier => repLocal hc ϖ hU S hS R_sh L (Fin.append ![a] y)) =
        fun y => loc1 hc ϖ hU S hS R L (y 0) * loc1 hc ϖ hU S hS R' L (a - y 0) := by
      funext y
      rw [hN₂ L hL2 (Fin.append ![a] y)]
      have hupd : Function.update (Fin.append ![a] y) (Fin.castAdd 1 0)
            (Fin.append ![a] y (Fin.castAdd 1 0) - Fin.append ![a] y (Fin.natAdd 1 0)) =
          Fin.append ![a - y 0] ![y 0] := by
        funext l
        refine Fin.addCases (fun q => ?_) (fun q => ?_) l
        · rw [Subsingleton.elim q 0, Function.update_self, Fin.append_left, Fin.append_right,
            Fin.append_left]
          rfl
        · rw [Subsingleton.elim q 0]
          rw [Function.update_of_ne idx_ne, Fin.append_right, Fin.append_right]
          rfl
      rw [hupd, hN₁ L hL1 ![a - y 0] ![y 0], mul_comm]
      rfl
    rw [hint_eq]
    have hinv_prod : ∀ d e : L.carrier, e ∈ maxIdeal L.carrier →
        loc1 hc ϖ hU S hS R L (d + e) * loc1 hc ϖ hU S hS R' L (a - (d + e)) =
          loc1 hc ϖ hU S hS R L d * loc1 hc ϖ hU S hS R' L (a - d) := by
      intro d e he
      rw [hΦ_inv d e he, show a - (d + e) = (a - d) + (-e) by ring,
        hΨ_inv (a - d) (-e) ((mmSub L.carrier).neg_mem he)]
    have hfin_prod : (Function.support fun d : L.carrier ⧸ mmSub L.carrier =>
        loc1 hc ϖ hU S hS R L (Quotient.out d) *
          loc1 hc ϖ hU S hS R' L (a - Quotient.out d)).Finite :=
      hΦ_fin.subset fun d hd => left_ne_zero_of_mul hd
    rw [integral_dx_of_mm_inv (f := fun x => loc1 hc ϖ hU S hS R L x * loc1 hc ϖ hU S hS R' L (a - x))
      hinv_prod hfin_prod, ← mul_assoc, q_rpow_half_mul_qInvSqrt, one_mul]
  refine ⟨hconv, fun ψ hψ => spPsi_conv hΨ_inv hΦ_fin hΨ_fin hconv hψ⟩

/-- The germ of a real germ on `𝔏` on the pairs `(L, ψ)`, as a complex germ. -/
def toPP (g : Filter.Germ largeP ℝ) : Filter.Germ largePP ℂ :=
  (g.compTendsto Sigma.fst Filter.tendsto_comap).map (fun r : ℝ => (r : ℂ))

/-- **Proposition 3.5 (4).** `[Φ] ↦ (sp_ψ(Φ))_{(L, ψ)}` is a ring homomorphism `KCC_{𝕊_ϖ} → ℂ^𝔓/𝔉`; on
`KRC ⊆ KCC` it is the homomorphism of Proposition 3.1, and `sp(exp(a)) = (ψ(a_L))_{(L, ψ)}` for
`a ∈ VF(𝕊_ϖ)` with specialization `a_L`. -/
theorem proposition_3_5_4 :
    ∃ spC : KCC (fourierSetting hc S) →+* Filter.Germ largePP ℂ,
      (∀ (Φ : FnOmega (fourierSetting hc S)) (R : Bounded.Rep (M := M) (S.base : Set M) 1),
        Quotient.mk _ R = Φ.1 →
          spC (Ideal.Quotient.mk _ Φ) =
            ↑(fun x : CharPair => spPsi (loc1 hc ϖ hU S hS R x.1) (x.2 : AddChar x.1.carrier ℂ))) ∧
      (∀ x : KRC hc (S.base : Set M),
        spC (toKCC (fourierSetting hc S) x) = toPP (sp hc ϖ hU S hS hhens x)) ∧
      ∀ (a : VF M) (ha : a.val ∈ (S.base : Set M)) (aL : ∀ L : PointedLocalField, L.carrier),
        IsSpecOf ϖ a aL →
          spC (kccExp (fourierSetting hc S) a ha) =
            ↑(fun x : CharPair => (x.2 : AddChar x.1.carrier ℂ) (aL x.1)) := by
  let Sf := fourierSetting hc S
  let spOmegaFun : FnOmega Sf → Filter.Germ largePP ℂ := fun Φ =>
    ↑(fun x : CharPair => spPsi (loc1 hc ϖ hU S hS (Quotient.out Φ.1) x.1)
      (x.2 : AddChar x.1.carrier ℂ))
  have hspOmega_eq : ∀ (Φ : FnOmega Sf) (R : Bounded.Rep (M := M) (S.base : Set M) 1),
      Quotient.mk _ R = Φ.1 →
      spOmegaFun Φ =
        ↑(fun x : CharPair => spPsi (loc1 hc ϖ hU S hS R x.1) (x.2 : AddChar x.1.carrier ℂ)) := by
    intro Φ R hR
    obtain ⟨N, hN⟩ := KCCAux.repLocal_eq_of_mk_eq hc ϖ hU S hS (Quotient.out Φ.1) R
      ((Quotient.out_eq Φ.1).trans hR.symm)
    refine Filter.Germ.coe_eq.mpr ((eventually_largePP_iff _).mpr ⟨N, fun x hx => ?_⟩)
    have hfun : loc1 hc ϖ hU S hS (Quotient.out Φ.1) x.1 = loc1 hc ϖ hU S hS R x.1 :=
      funext fun d => hN x.1 hx ![d]
    dsimp only
    rw [hfun]
  let spOmega : FnOmega Sf →+* Filter.Germ largePP ℂ :=
    { toFun := spOmegaFun
      map_one' := by
        rw [hspOmega_eq 1 (KCCAux.mmRep hc S) (KCCAux.mk_mmRep hc S)]
        obtain ⟨N, hN⟩ := KCCAux.repLocal_mmRep hc ϖ hU S hS
        refine Filter.Germ.coe_eq.mpr ((eventually_largePP_iff _).mpr ⟨N, fun x hx => ?_⟩)
        have hfun : loc1 hc ϖ hU S hS (KCCAux.mmRep hc S) x.1 =
            fun d => if d ∈ maxIdeal x.1.carrier then (1 : ℝ) else 0 :=
          funext fun d => hN x.1 hx d
        dsimp only
        rw [hfun, spPsi_indicator_mm 1 x.2.property, Complex.ofReal_one]
      map_zero' := by
        rw [hspOmega_eq 0 Bounded.Rep.zero rfl]
        refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => ?_)
        have hfun : loc1 hc ϖ hU S hS (Bounded.Rep.zero (M := M) (S := (S.base : Set M)) (n := 1)) x.1 =
            fun _ => 0 := funext fun d => KCCAux.repLocal_zero hc ϖ hU S hS x.1 ![d]
        dsimp only
        rw [hfun]
        simp [spPsi]
      map_add' := fun Φ Ψ => by
        let R₁ := Quotient.out Φ.1
        let R₂ := Quotient.out Ψ.1
        have hmk₁ : (Quotient.mk _ R₁ : Sf.Fun 1) = Φ.1 := Quotient.out_eq Φ.1
        have hmk₂ : (Quotient.mk _ R₂ : Sf.Fun 1) = Ψ.1 := Quotient.out_eq Ψ.1
        have hmk₁₂ : (Quotient.mk _ (R₁.add R₂) : Sf.Fun 1) = (Φ + Ψ).1 := by
          let f₁ : Sf.Fun 1 := Quotient.mk _ R₁
          let f₂ : Sf.Fun 1 := Quotient.mk _ R₂
          change f₁ + f₂ = Φ.1 + Ψ.1
          exact congrArg₂ (· + ·) hmk₁ hmk₂
        rw [hspOmega_eq (Φ + Ψ) (R₁.add R₂) hmk₁₂, hspOmega_eq Φ R₁ hmk₁, hspOmega_eq Ψ R₂ hmk₂]
        obtain ⟨_, N₁, hN₁⟩ := proposition_3_5_1 hc ϖ hU S hS Φ R₁ hmk₁
        obtain ⟨_, N₂, hN₂⟩ := proposition_3_5_1 hc ϖ hU S hS Ψ R₂ hmk₂
        refine Filter.Germ.coe_eq.mpr ((eventually_largePP_iff _).mpr ⟨max N₁ N₂, fun x hx => ?_⟩)
        have hfun : loc1 hc ϖ hU S hS (R₁.add R₂) x.1 =
            fun d => loc1 hc ϖ hU S hS R₁ x.1 d + loc1 hc ϖ hU S hS R₂ x.1 d :=
          funext fun d => KCCAux.repLocal_add hc ϖ hU S hS R₁ R₂ x.1 ![d]
        dsimp only
        rw [hfun]
        exact spPsi_add (hN₁ x.1 ((le_max_left _ _).trans_lt hx)).2.2
          (hN₂ x.1 ((le_max_right _ _).trans_lt hx)).2.2 (x.2 : AddChar x.1.carrier ℂ)
      map_mul' := fun Φ Ψ => by
        let R₁ := Quotient.out Φ.1
        let R₂ := Quotient.out Ψ.1
        let R₃ := Quotient.out (Φ * Ψ).1
        obtain ⟨N, hN⟩ := proposition_3_5_3 hc ϖ hU S hS Φ Ψ R₁ R₂ R₃
          (Quotient.out_eq Φ.1) (Quotient.out_eq Ψ.1) (Quotient.out_eq (Φ * Ψ).1)
        refine Filter.Germ.coe_eq.mpr ((eventually_largePP_iff _).mpr ⟨N, fun x hx => ?_⟩)
        exact (hN x.1 hx).2 (x.2 : AddChar x.1.carrier ℂ) x.2.property }
  let spC : KCC Sf →+* Filter.Germ largePP ℂ :=
    Ideal.Quotient.lift (fnVOIdeal Sf) spOmega fun Φ hΦ => by
      obtain ⟨N, hN⟩ := proposition_3_5_2 hc ϖ hU S hS Φ hΦ (Quotient.out Φ.1) (Quotient.out_eq Φ.1)
      refine Filter.Germ.coe_eq.mpr ((eventually_largePP_iff _).mpr ⟨N, fun x hx => ?_⟩)
      exact hN x.1 hx (x.2 : AddChar x.1.carrier ℂ) x.2.property
  have hspC_mk : ∀ (Φ : FnOmega Sf) (R : Bounded.Rep (M := M) (S.base : Set M) 1),
      Quotient.mk _ R = Φ.1 →
      spC (Ideal.Quotient.mk _ Φ) =
        ↑(fun x : CharPair => spPsi (loc1 hc ϖ hU S hS R x.1) (x.2 : AddChar x.1.carrier ℂ)) :=
    fun Φ R hR => hspOmega_eq Φ R hR
  refine ⟨spC, hspC_mk, ?_, ?_⟩
  · intro x
    obtain ⟨xL, hxL⟩ : ∃ xL : PointedLocalField → ℝ, sp hc ϖ hU S hS hhens x = ↑xL :=
      Filter.Germ.inductionOn (sp hc ϖ hU S hS hhens x) fun f => ⟨f, rfl⟩
    let Φ : FnOmega Sf := algebraMap (KR Sf) (FnOmega Sf) x
    let R := Quotient.out Φ.1
    have hmk : (Quotient.mk _ R : Sf.Fun 1) = smulFun Sf x (Quotient.mk _ (KCCAux.mmRep hc S)) := by
      rw [Quotient.out_eq]; rfl
    obtain ⟨N₁, hN₁⟩ := KCCAux.repLocal_smul hc ϖ hU S hS hhens x xL hxL (KCCAux.mmRep hc S) R hmk
    obtain ⟨N₂, hN₂⟩ := KCCAux.repLocal_mmRep hc ϖ hU S hS
    rw [toKCC, RingHom.comp_apply, hspC_mk Φ R (Quotient.out_eq Φ.1), hxL]
    refine Filter.Germ.coe_eq.mpr ((eventually_largePP_iff _).mpr ⟨max N₁ N₂, fun p hp => ?_⟩)
    have hfun : loc1 hc ϖ hU S hS R p.1 =
        fun d => if d ∈ maxIdeal p.1.carrier then xL p.1 else 0 := by
      funext d
      change repLocal hc ϖ hU S hS R p.1 ![d] = _
      rw [hN₁ p.1 ((le_max_left _ _).trans_lt hp) ![d],
        hN₂ p.1 ((le_max_right _ _).trans_lt hp) d]
      split_ifs <;> simp
    dsimp only
    rw [hfun]
    exact spPsi_indicator_mm (xL p.1) p.2.property
  · intro a ha aL haL
    let Φ : FnOmega Sf := ⟨ecFun Sf a ha, ecFun_inv a ha⟩
    let R := Quotient.out Φ.1
    obtain ⟨N, hN⟩ := KCCAux.repLocal_ecFun hc ϖ hU S hS hhens a ha aL haL R (Quotient.out_eq Φ.1)
    rw [kccExp, hspC_mk Φ R (Quotient.out_eq Φ.1)]
    refine Filter.Germ.coe_eq.mpr ((eventually_largePP_iff _).mpr ⟨N, fun p hp => ?_⟩)
    have hfun : loc1 hc ϖ hU S hS R p.1 =
        fun d => if d - aL p.1 ∈ maxIdeal p.1.carrier then (1 : ℝ) else 0 :=
      funext fun d => hN p.1 hp d
    dsimp only
    rw [hfun]
    exact spPsi_indicator_translate_mm (aL p.1) p.2.property

/-! ### Item (5): functions with values in `KCC` -/

/-- `f_{L,ψ}(a) = ∑_{d ∈ L/𝔪_L} F_L(d, a) ψ(d)` for a representative `F` (character coordinate first). -/
def locC {n : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (L : PointedLocalField)
    (ψ : AddChar L.carrier ℂ) (a : Fin n → L.carrier) : ℂ :=
  ∑ᶠ d : L.carrier ⧸ mmSub L.carrier,
    (repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out d] a) : ℂ) * ψ (Quotient.out d)

private theorem locC_eq_of_mk_eq {n : ℕ}
    (F F' : IRep (fourierSetting hc S) n)
    (R R' : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hR : Quotient.mk _ R = F.1) (hR' : Quotient.mk _ R' = F'.1)
    (hmk : (Submodule.Quotient.mk F : IFn (fourierSetting hc S) n) = Submodule.Quotient.mk F') :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ a : Fin n → L.carrier,
      locC hc ϖ hU S hS R L ψ a = locC hc ϖ hU S hS R' L ψ a := by
  let Sf := fourierSetting hc S
  have hmem : F - F' ∈ irepO Sf n := by
    have h0 : (Submodule.Quotient.mk (F - F') : IFn Sf n) = 0 := by
      rw [Submodule.Quotient.mk_sub, hmk, sub_self]
    exact (Submodule.Quotient.mk_eq_zero (irepO Sf n)).mp h0
  let R_diff := R.add R'.opp
  have hdiff : (Quotient.mk _ R_diff : Sf.Fun (1 + n)) = (F - F').1 := by
    let f₁ : Sf.Fun (1 + n) := Quotient.mk _ R
    let f₂ : Sf.Fun (1 + n) := Quotient.mk _ R'
    change f₁ + (-f₂) = F.1 - F'.1
    exact (congrArg₂ (fun (x y : Sf.Fun (1 + n)) => x + -y) hR hR').trans
      (sub_eq_add_neg F.1 F'.1).symm
  obtain ⟨N₁, hN₁⟩ := KCCAux.firstInv_oo_spec hc ϖ hU S hS R_diff (hdiff.symm ▸ hmem)
  obtain ⟨m₁, N₂, hN₂⟩ := KCCAux.support_radius_spec hc ϖ hU S hS R
  obtain ⟨m₂, N₃, hN₃⟩ := KCCAux.support_radius_spec hc ϖ hU S hS R'
  refine ⟨max N₁ (max N₂ N₃), fun L hL ψ hψ a => ?_⟩
  have hL1 : N₁ < L.p := (le_max_left _ _).trans_lt hL
  have hL2 : N₂ < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  have hL3 : N₃ < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL
  have hfin1 : (Function.support fun d : L.carrier ⧸ mmSub L.carrier =>
      repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out d] a)).Finite := by
    refine (ballCosets_finite (K := L.carrier) (m₁ * eL L)).subset fun d hd => ?_
    by_contra hnot
    rw [Set.mem_ofPred_eq] at hnot
    exact hd (hN₂ L hL2 (Fin.append ![Quotient.out d] a)
      ⟨Fin.castAdd n 0, by simpa only [Fin.append_left, Matrix.cons_val_zero] using hnot⟩)
  have hfin2 : (Function.support fun d : L.carrier ⧸ mmSub L.carrier =>
      repLocal hc ϖ hU S hS R' L (Fin.append ![Quotient.out d] a)).Finite := by
    refine (ballCosets_finite (K := L.carrier) (m₂ * eL L)).subset fun d hd => ?_
    by_contra hnot
    rw [Set.mem_ofPred_eq] at hnot
    exact hd (hN₃ L hL3 (Fin.append ![Quotient.out d] a)
      ⟨Fin.castAdd n 0, by simpa only [Fin.append_left, Matrix.cons_val_zero] using hnot⟩)
  have hdiff_eq : (fun d : L.carrier => repLocal hc ϖ hU S hS R_diff L (Fin.append ![d] a)) =
      fun d => repLocal hc ϖ hU S hS R L (Fin.append ![d] a) -
        repLocal hc ϖ hU S hS R' L (Fin.append ![d] a) := by
    funext d
    rw [KCCAux.repLocal_add, KCCAux.repLocal_opp, sub_eq_add_neg]
  have hfin_diff : (Function.support fun d : L.carrier ⧸ mmSub L.carrier =>
      repLocal hc ϖ hU S hS R_diff L (Fin.append ![Quotient.out d] a)).Finite := by
    refine (hfin1.union hfin2).subset fun d hd => ?_
    rw [Function.mem_support] at hd
    rw [congrFun hdiff_eq (Quotient.out d)] at hd
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
    exact hd (by rw [hnot.1, hnot.2, sub_self])
  have hzero : spPsi (fun d => repLocal hc ϖ hU S hS R_diff L (Fin.append ![d] a)) ψ = 0 :=
    spPsi_eq_zero_of_integers_inv (fun d e he => hN₁ L hL1 d e a he) hfin_diff hψ
  rw [hdiff_eq, spPsi_sub hfin1 hfin2 ψ] at hzero
  exact sub_eq_zero.mp hzero

/-- **Proposition 3.5 (5).** Let `A ⊆ VFⁿ` be definable over `𝕊_ϖ` (code `α`) and `f ∈ fn(A, KCC)`.
(a) For two representatives `F, F'` of `f` (with representatives `R, R'` in `fn(VF^{1+n}, KRC)`), the functions
`f_{L,ψ}` agree for `p_L` large, uniformly in `a ∈ A(L)` and `ψ ∈ Ψ_L`; (b) for representatives of `f`, `g`
and of their product (`mulIFn`), `(f g)_{L,ψ} = f_{L,ψ} g_{L,ψ}` for `p_L` large; (c) `sp(∫_A f) = ∫_{A(L)} f_{L,ψ} dx`
for `p_L` large and all `ψ`. Each identity holds for `p_L` larger than a bound depending on the given
functions only, uniformly in `a` and `ψ`. -/
theorem proposition_3_5_5 {n : ℕ} (α : LRVpt.Formula (Fin n ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin n → VF M)) (hA : A = {a | Holds ϖ α (vfAssign a)})
    (spC : KCC (fourierSetting hc S) →+* Filter.Germ largePP ℂ)
    (hspC : ∀ (Φ : FnOmega (fourierSetting hc S)) (R : Bounded.Rep (M := M) (S.base : Set M) 1),
        Quotient.mk _ R = Φ.1 →
          spC (Ideal.Quotient.mk _ Φ) =
            ↑(fun x : CharPair => spPsi (loc1 hc ϖ hU S hS R x.1) (x.2 : AddChar x.1.carrier ℂ))) :
    -- (a) independence of the representative
    (∀ (F F' : IRep (fourierSetting hc S) n) (R R' : Bounded.Rep (M := M) (S.base : Set M) (1 + n)),
      Quotient.mk _ R = F.1 → Quotient.mk _ R' = F'.1 →
      (Submodule.Quotient.mk F : IFn (fourierSetting hc S) n) = Submodule.Quotient.mk F' →
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ a : Fin n → L.carrier,
        L.HoldsAt α a Fin.elim0 → locC hc ϖ hU S hS R L ψ a = locC hc ϖ hU S hS R' L ψ a) ∧
    -- (b) products of values
    (∀ (F G F'' : IRep (fourierSetting hc S) n) (R R' R'' : Bounded.Rep (M := M) (S.base : Set M) (1 + n)),
      Quotient.mk _ R = F.1 → Quotient.mk _ R' = G.1 → Quotient.mk _ R'' = F''.1 →
      (Submodule.Quotient.mk F'' : IFn (fourierSetting hc S) n) =
        FourierSection4.Bdd.mulIFn (fourierSetting hc S) n (Submodule.Quotient.mk F) (Submodule.Quotient.mk G) →
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ a : Fin n → L.carrier,
        locC hc ϖ hU S hS R'' L ψ a = locC hc ϖ hU S hS R L ψ a * locC hc ϖ hU S hS R' L ψ a) ∧
    -- (c) integrals
    (∀ (F : IRep (fourierSetting hc S) n) (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)),
      Quotient.mk _ R = F.1 →
      (Submodule.Quotient.mk F : IFn (fourierSetting hc S) n) ∈ ifnAKCC (fourierSetting hc S) n A →
      spC (integralIFn (fourierSetting hc S) n (Submodule.Quotient.mk F)) =
          ↑(fun y : CharPair => ∫ a in {a : Fin n → y.1.carrier | y.1.HoldsAt α a Fin.elim0},
            locC hc ϖ hU S hS R y.1 (y.2 : AddChar y.1.carrier ℂ) a ∂(dxMeasure y.1.carrier n))) := by
  let Sf := fourierSetting hc S
  refine ⟨?_, ?_, ?_⟩
  · -- (a)
    intro F F' R R' hR hR' hmk
    obtain ⟨N, hN⟩ := locC_eq_of_mk_eq hc ϖ hU S hS F F' R R' hR hR' hmk
    exact ⟨N, fun L hL ψ hψ a _ => hN L hL ψ hψ a⟩
  · -- (b)
    intro F G F'' R R' R'' hR hR' hR'' hmk
    let FG : IRep Sf n := FourierSection4.Bdd.mulIRep F G
    let R_mul : Bounded.Rep (M := M) (S.base : Set M) (1 + n) := Quotient.out FG.1
    obtain ⟨N₀, hN₀⟩ := locC_eq_of_mk_eq hc ϖ hU S hS F'' FG R'' R_mul hR''
      (Quotient.out_eq FG.1) (hmk.trans (FourierSection4.Bdd.mulIFn_mk F G))
    let R_prod := prodRep Sf R R'
    have hmk_prod : (Quotient.mk _ R_prod : Sf.Fun ((1 + n) + (1 + n))) = prodFun Sf F.1 G.1 := by
      rw [← hR, ← hR']; rfl
    let R_pre := FourierSection4.Bdd.pullRep (FourierSection4.Bdd.cM n)
      FourierSection4.Bdd.cM_surjective Sf R_prod
    have hmk_pre : (Quotient.mk _ R_pre : Sf.Fun ((1 + n) + 1)) =
        FourierSection4.Bdd.mulPre Sf F.1 G.1 := by
      change FourierSection4.Bdd.pullFun (FourierSection4.Bdd.cM n)
        FourierSection4.Bdd.cM_surjective Sf (Quotient.mk _ R_prod) = _
      rw [hmk_prod]; rfl
    let R_int : Bounded.Rep (M := M) (S.base : Set M) ((1 + n) + 1) :=
      Quotient.out (FourierSection4.Bdd.mulInt Sf F.1 G.1)
    have hmk_int : (Quotient.mk _ R_int : Sf.Fun ((1 + n) + 1)) =
        Setting.Fun.unary Sf (FourierSection4.Bdd.dM n) (FourierSection4.Bdd.yM n)
          FourierSection4.Bdd.yM_ne_dM 1 1 one_ne_zero Sf.one_mem_base Sf.one_mem_base
          (Quotient.mk _ R_pre) := by
      rw [Quotient.out_eq, hmk_pre]; rfl
    let R_pint : Bounded.Rep (M := M) (S.base : Set M) (1 + n) := Bounded.Rep.pint R_int
    have hmk_pint : (Quotient.mk _ R_pint : Sf.Fun (1 + n)) =
        Setting.Fun.pint Sf (n := 1 + n) (m := 1) (FourierSection4.Bdd.mulInt Sf F.1 G.1) := by
      change Setting.Fun.pint Sf (Quotient.mk _ R_int) = _
      rw [Quotient.out_eq]
    have hmk_mul : (Quotient.mk _ R_mul : Sf.Fun (1 + n)) =
        smulFun Sf (qS Sf) (Quotient.mk _ R_pint) := by
      rw [Quotient.out_eq, hmk_pint]; rfl
    obtain ⟨N₁, hN₁⟩ := KCCAux.repLocal_prodRep hc ϖ hU S hS R R'
    obtain ⟨N₂, hN₂⟩ := KCCAux.repLocal_pullRep hc ϖ hU S hS (FourierSection4.Bdd.cM n)
      FourierSection4.Bdd.cM_surjective R_prod
    obtain ⟨N₃, hN₃⟩ := KCCAux.repLocal_unary_one_one hc ϖ hU S hS
      (FourierSection4.Bdd.dM n) (FourierSection4.Bdd.yM n) FourierSection4.Bdd.yM_ne_dM
      R_pre R_int hmk_int
    obtain ⟨N₄, hN₄⟩ := corollary_3_4_2_pint hc ϖ hU S hS R_int
    obtain ⟨N₅, hN₅⟩ := KCCAux.repLocal_smul_q hc ϖ hU S hS R_pint R_mul hmk_mul
    obtain ⟨N₆, hN₆⟩ := KCCAux.firstInv_mm_spec hc ϖ hU S hS R (hR.symm ▸ F.2)
    obtain ⟨N₇, hN₇⟩ := KCCAux.firstInv_mm_spec hc ϖ hU S hS R' (hR'.symm ▸ G.2)
    obtain ⟨m₁, N₈, hN₈⟩ := KCCAux.support_radius_spec hc ϖ hU S hS R
    obtain ⟨m₂, N₉, hN₉⟩ := KCCAux.support_radius_spec hc ϖ hU S hS R'
    refine ⟨max (max (max N₀ N₁) (max N₂ N₃)) (max (max N₄ N₅) (max (max N₆ N₇) (max N₈ N₉))),
      fun L hL ψ hψ a => ?_⟩
    have hL0 : N₀ < L.p := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans_lt hL
    have hL1 : N₁ < L.p := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans_lt hL
    have hL2 : N₂ < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans_lt hL
    have hL3 : N₃ < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans_lt hL
    have hL4 : N₄ < L.p := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans_lt hL
    have hL5 : N₅ < L.p := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans_lt hL
    have hL6 : N₆ < L.p := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans_lt hL
    have hL7 : N₇ < L.p := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans_lt hL
    have hL8 : N₈ < L.p := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans_lt hL
    have hL9 : N₉ < L.p := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans_lt hL
    rw [hN₀ L hL0 ψ hψ a]
    let fa : L.carrier → ℝ := fun d => repLocal hc ϖ hU S hS R L (Fin.append ![d] a)
    let ga : L.carrier → ℝ := fun d => repLocal hc ϖ hU S hS R' L (Fin.append ![d] a)
    let ha : L.carrier → ℝ := fun d => repLocal hc ϖ hU S hS R_mul L (Fin.append ![d] a)
    have hfa_inv : ∀ d e : L.carrier, e ∈ maxIdeal L.carrier → fa (d + e) = fa d :=
      fun d e he => hN₆ L hL6 d e a he
    have hga_inv : ∀ d e : L.carrier, e ∈ maxIdeal L.carrier → ga (d + e) = ga d :=
      fun d e he => hN₇ L hL7 d e a he
    have hfa_fin : (Function.support fun d : L.carrier ⧸ mmSub L.carrier => fa (Quotient.out d)).Finite := by
      refine (ballCosets_finite (K := L.carrier) (m₁ * eL L)).subset fun d hd => ?_
      by_contra hnot
      rw [Set.mem_ofPred_eq] at hnot
      exact hd (hN₈ L hL8 (Fin.append ![Quotient.out d] a)
        ⟨Fin.castAdd n 0, by simpa only [Fin.append_left, Matrix.cons_val_zero] using hnot⟩)
    have hga_fin : (Function.support fun d : L.carrier ⧸ mmSub L.carrier => ga (Quotient.out d)).Finite := by
      refine (ballCosets_finite (K := L.carrier) (m₂ * eL L)).subset fun d hd => ?_
      by_contra hnot
      rw [Set.mem_ofPred_eq] at hnot
      exact hd (hN₉ L hL9 (Fin.append ![Quotient.out d] a)
        ⟨Fin.castAdd n 0, by simpa only [Fin.append_left, Matrix.cons_val_zero] using hnot⟩)
    have hconv : ∀ d : L.carrier, ha d =
        ∑ᶠ x : L.carrier ⧸ mmSub L.carrier, ga (Quotient.out x) * fa (d - Quotient.out x) := by
      intro d
      change repLocal hc ϖ hU S hS R_mul L (Fin.append ![d] a) = _
      rw [hN₅ L hL5 (Fin.append ![d] a), hN₄ L hL4 (Fin.append ![d] a)]
      have hint_eq : (fun y : Fin 1 → L.carrier =>
            repLocal hc ϖ hU S hS R_int L (Fin.append (Fin.append ![d] a) y)) =
          fun y => ga (y 0) * fa (d - y 0) := by
        funext y
        rw [hN₃ L hL3 (Fin.append (Fin.append ![d] a) y)]
        have hupd : Function.update (Fin.append (Fin.append ![d] a) y) (FourierSection4.Bdd.dM n)
              (Fin.append (Fin.append ![d] a) y (FourierSection4.Bdd.dM n) -
                Fin.append (Fin.append ![d] a) y (FourierSection4.Bdd.yM n)) =
            Fin.append (Fin.append ![d - y 0] a) ![y 0] := by
          funext l
          refine Fin.addCases (fun r => ?_) (fun r => ?_) l
          · refine Fin.addCases (fun q => ?_) (fun q => ?_) r
            · rw [Subsingleton.elim q 0]
              simp only [FourierSection4.Bdd.dM, FourierSection4.Bdd.yM, Function.update_self,
                Fin.append_left, Fin.append_right, Matrix.cons_val_zero]
            · have hne : (Fin.castAdd 1 (Fin.natAdd 1 q) : Fin ((1 + n) + 1)) ≠
                  FourierSection4.Bdd.dM n := by
                intro h; have := congrArg Fin.val h; simp [FourierSection4.Bdd.dM] at this
              simp only [Function.update_of_ne hne, Fin.append_left, Fin.append_right]
          · rw [Subsingleton.elim r 0]
            have hne : (Fin.natAdd (1 + n) (0 : Fin 1) : Fin ((1 + n) + 1)) ≠
                FourierSection4.Bdd.dM n := FourierSection4.Bdd.yM_ne_dM
            simp only [Function.update_of_ne hne, Fin.append_right, Matrix.cons_val_zero]
        rw [hupd, hN₂ L hL2 _, FourierSection4.Bdd.comp_cM,
          hN₁ L hL1 (Fin.append ![d - y 0] a) (Fin.append ![y 0] a), mul_comm]
      rw [hint_eq]
      have hinv_prod : ∀ x e : L.carrier, e ∈ maxIdeal L.carrier →
          ga (x + e) * fa (d - (x + e)) = ga x * fa (d - x) := by
        intro x e he
        rw [hga_inv x e he, show d - (x + e) = (d - x) + (-e) by ring,
          hfa_inv (d - x) (-e) ((mmSub L.carrier).neg_mem he)]
      have hfin_prod : (Function.support fun x : L.carrier ⧸ mmSub L.carrier =>
          ga (Quotient.out x) * fa (d - Quotient.out x)).Finite :=
        hga_fin.subset fun x hx => left_ne_zero_of_mul hx
      rw [integral_dx_of_mm_inv (f := fun x => ga x * fa (d - x)) hinv_prod hfin_prod,
        ← mul_assoc, q_rpow_half_mul_qInvSqrt, one_mul]
    change spPsi ha ψ = spPsi fa ψ * spPsi ga ψ
    rw [spPsi_conv hfa_inv hga_fin hfa_fin hconv hψ, mul_comm]
  · -- (c)
    intro F R hR hfA
    obtain ⟨F₀, hV₀, hmk₀⟩ := mem_ifnA.mp hfA
    let R₀ : Bounded.Rep (M := M) (S.base : Set M) (1 + n) := Quotient.out F₀.1
    have hR₀ : (Quotient.mk _ R₀ : Sf.Fun (1 + n)) = F₀.1 := Quotient.out_eq F₀.1
    let R_leb : Bounded.Rep (M := M) (S.base : Set M) 1 := Bounded.Rep.pint R₀
    have hR_leb : (Quotient.mk _ R_leb : Sf.Fun 1) = leb F₀.1 := by
      change Setting.Fun.pint Sf (Quotient.mk _ R₀) = Setting.Fun.pint Sf F₀.1
      rw [hR₀]
    rw [← hmk₀, integralIFn_mk, hspC ⟨leb F₀.1, leb_inv F₀.2⟩ R_leb hR_leb]
    obtain ⟨N₁, hN₁⟩ := locC_eq_of_mk_eq hc ϖ hU S hS F F₀ R R₀ hR hR₀ hmk₀.symm
    obtain ⟨N₂, hN₂⟩ := corollary_3_4_2_pint hc ϖ hU S hS R₀
    obtain ⟨m₀, N₃, hN₃⟩ := KCCAux.support_radius_spec hc ϖ hU S hS R₀
    obtain ⟨N₄, hN₄⟩ := KCCAux.integrable_repLocal hc ϖ hU S hS R₀
    obtain ⟨N₅, hN₅⟩ := KCCAux.vanishOff_spec hc ϖ hU S hS α hα A hA R₀ (hR₀.symm ▸ hV₀)
    refine Filter.Germ.coe_eq.mpr ((eventually_largePP_iff _).mpr
      ⟨max N₁ (max (max N₂ N₃) (max N₄ N₅)), fun y hy => ?_⟩)
    let L := y.1
    let ψ : AddChar L.carrier ℂ := y.2
    have hψ : ψ ∈ Psi L.carrier := y.2.property
    have hL1 : N₁ < L.p := (le_max_left _ _).trans_lt hy
    have hL2 : N₂ < L.p := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans_lt hy
    have hL3 : N₃ < L.p := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans_lt hy
    have hL4 : N₄ < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans_lt hy
    have hL5 : N₅ < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans_lt hy
    let S_L : Finset (L.carrier ⧸ mmSub L.carrier) :=
      (ballCosets_finite (K := L.carrier) (m₀ * eL L)).toFinset
    have hvan_d : ∀ d : L.carrier ⧸ mmSub L.carrier, d ∉ S_L → ∀ a : Fin n → L.carrier,
        repLocal hc ϖ hU S hS R₀ L (Fin.append ![Quotient.out d] a) = 0 := by
      intro d hd a
      have hnot : ¬ (((m₀ * eL L : ℤ) : WithTop ℤ) < ord L.carrier (Quotient.out d)) :=
        fun h => hd ((ballCosets_finite (K := L.carrier) (m₀ * eL L)).mem_toFinset.mpr h)
      exact hN₃ L hL3 (Fin.append ![Quotient.out d] a)
        ⟨Fin.castAdd n 0, by simpa only [Fin.append_left, Matrix.cons_val_zero] using hnot⟩
    have hleb_eq : ∀ d : L.carrier ⧸ mmSub L.carrier,
        loc1 hc ϖ hU S hS R_leb L (Quotient.out d) =
          ∫ a : Fin n → L.carrier,
            repLocal hc ϖ hU S hS R₀ L (Fin.append ![Quotient.out d] a) ∂(dxMeasure L.carrier n) :=
      fun d => hN₂ L hL2 ![Quotient.out d]
    have hsupp_lhs : Function.support (fun d : L.carrier ⧸ mmSub L.carrier =>
        (loc1 hc ϖ hU S hS R_leb L (Quotient.out d) : ℂ) * ψ (Quotient.out d)) ⊆
        (S_L : Set (L.carrier ⧸ mmSub L.carrier)) := by
      intro d hd
      by_contra hnot
      apply hd
      dsimp only
      rw [hleb_eq d]
      simp [hvan_d d hnot]
    have hlocC_sum : ∀ a : Fin n → L.carrier,
        locC hc ϖ hU S hS R₀ L ψ a =
          ∑ d ∈ S_L, (repLocal hc ϖ hU S hS R₀ L (Fin.append ![Quotient.out d] a) : ℂ) *
            ψ (Quotient.out d) := by
      intro a
      refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
      by_contra hnot
      exact hd (by simp [hvan_d d hnot a])
    have hlhs : spPsi (loc1 hc ϖ hU S hS R_leb L) ψ =
        ∫ a : Fin n → L.carrier, locC hc ϖ hU S hS R₀ L ψ a ∂(dxMeasure L.carrier n) := by
      rw [spPsi, finsum_eq_sum_of_support_subset _ hsupp_lhs]
      have hofReal : ∀ d : L.carrier ⧸ mmSub L.carrier,
          ((∫ a : Fin n → L.carrier,
              repLocal hc ϖ hU S hS R₀ L (Fin.append ![Quotient.out d] a) ∂(dxMeasure L.carrier n) : ℝ) : ℂ) =
            ∫ a : Fin n → L.carrier,
              (repLocal hc ϖ hU S hS R₀ L (Fin.append ![Quotient.out d] a) : ℂ) ∂(dxMeasure L.carrier n) :=
        fun d => (Complex.ofRealCLM.integral_comp_comm (hN₄ L hL4 (Quotient.out d))).symm
      simp_rw [hleb_eq, hofReal, ← integral_mul_const]
      rw [← integral_finsetSum]
      · exact integral_congr_ae (Filter.Eventually.of_forall fun a => (hlocC_sum a).symm)
      · intro d _
        exact (Complex.ofRealCLM.integrable_comp (hN₄ L hL4 (Quotient.out d))).mul_const _
    have hcompl : ∀ a : Fin n → L.carrier, a ∉ {a | L.HoldsAt α a Fin.elim0} →
        locC hc ϖ hU S hS R₀ L ψ a = 0 := by
      intro a ha
      rw [hlocC_sum a]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [hN₅ L hL5 (Quotient.out d) a ha, Complex.ofReal_zero, zero_mul]
    have hset_eq :
        ∫ a in {a : Fin n → L.carrier | L.HoldsAt α a Fin.elim0},
            locC hc ϖ hU S hS R₀ L ψ a ∂(dxMeasure L.carrier n) =
          ∫ a : Fin n → L.carrier, locC hc ϖ hU S hS R₀ L ψ a ∂(dxMeasure L.carrier n) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hcompl
    have hlocC_eq : locC hc ϖ hU S hS R L ψ = locC hc ϖ hU S hS R₀ L ψ :=
      funext fun a => hN₁ L hL1 ψ hψ a
    change spPsi (loc1 hc ϖ hU S hS R_leb L) ψ =
      ∫ a in {a : Fin n → L.carrier | L.HoldsAt α a Fin.elim0},
        locC hc ϖ hU S hS R L ψ a ∂(dxMeasure L.carrier n)
    rw [hlocC_eq, hset_eq, hlhs]

end Pointed

end SpecializingHK.PaperIII.Section3
