import SpecializingHK.PaperIII.Section4.JetFormula
import SpecializingHK.PaperIII.Section4.Extensions
import SpecializingHK.PaperIII.Section4.RelClassAux1

/-!
# Auxiliary Laurent-series, valuation, and `Ext` lemmas for `RelClass`

* `LaurentSetting.Ext.trans`: composing field extensions `E : L.Ext F` and `E' : E.LF.Ext F'`.
* `LaurentSetting.Ext.t_eq`, `LaurentSetting.Ext.vt_eq`: an extension preserves `t` and `vt = v(t)`.
* `LaurentSetting.exists_ext_algebraicClosure`: `E_{k^a}` exists over `K`.
* Valuation helpers for `LaurentSetting`: `vfValue_iota_eq`, `vt_zpow_le_iff`,
  `vt_zpow_le_vfValue_zero`, `vt_zpow_le_vfValue_sum_iff`, `vt_zpow_le_vfValue_sub_trunc`,
  `sum_single_map`, `sum_single_pad`.
* Realization helpers: `LaurentSetting.muKRC_toKRC`, `LaurentSetting.jetSum_eq_finsum_prod`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3
open DiamondIntegral.Section6
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-! ### Extensions `E_F` -/

/-- Composing a Laurent-series extension `E : L.Ext F` with an extension `E' : E.LF.Ext F'`. -/
def Ext.trans {L : LaurentSetting k M} {F F' : Type} [Field F] [CharZero F] [Algebra k F]
    [Field F'] [CharZero F'] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
    (E : L.Ext F) (E' : E.LF.Ext F') : L.Ext F' where
  LF := E'.LF
  comp a := by
    have hmap : a.map (algebraMap k F') = (a.map (algebraMap k F)).map (algebraMap F F') := by
      ext n
      simp [IsScalarTower.algebraMap_apply k F F']
    rw [hmap, E'.comp, E.comp]
  base_le := E.base_le.trans E'.base_le

omit [CharZero (DiamondIntegral.Section2.VF M)] in
omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- An extension of `K` preserves `vt = v(t)`. -/
theorem Ext.vt_eq {L : LaurentSetting k M} {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) : E.LF.vt = L.vt := by
  apply Subtype.ext
  simp only [LaurentSetting.vt, PaperI.Section4.vfFiniteValue,
    DiamondIntegral.Section2.rvFiniteValue_val]
  congr 2
  exact E.t_eq

/-- An embedding of `E_{k^a}` over `K` exists. -/
theorem exists_ext_algebraicClosure : Nonempty (L.Ext (AlgebraicClosure k)) :=
  L.exists_ext (AlgebraicClosure k) (cardinal_algebraicClosure_le k)

/-! ### Valuations of Laurent series -/

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- `vfValue y ≤ vfValue x` corresponds to `ambientValuation x ≤ ambientValuation y`. -/
theorem vfValue_le_iff_ambientValuation_le (x y : DiamondIntegral.Section2.VF M) :
    DiamondIntegral.Section2.vfValue y ≤ DiamondIntegral.Section2.vfValue x ↔
      ambientValuation x ≤ ambientValuation y := by
  change Values.vfValueHom y ≤ Values.vfValueHom x ↔ _
  rw [← Values.vf_pred_iff_gamma_le]
  exact Values.presentation_compatible x y

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- The `vfValue` of a nonzero Laurent series `L.ι a` is `(L.vt ^ a.order).val`. -/
theorem vfValue_iota_eq (a : LaurentSeries k) (ha : a ≠ 0) :
    DiamondIntegral.Section2.vfValue (L.ι a) = (L.vt ^ a.order).val := by
  have hia : L.ι a ≠ 0 := (map_ne_zero L.ι).mpr ha
  have hvf : PaperI.Section4.vfFiniteValue (L.ι a) hia = L.vt ^ a.order :=
    (PaperI.Section4.vfFiniteValue_eq_zpow_iff hia L.t_ne_zero a.order).mpr (L.val_ι a ha)
  have hval := congrArg Subtype.val hvf
  rw [PaperI.Section4.vfFiniteValue, DiamondIntegral.Section2.rvFiniteValue_val] at hval
  exact hval

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- `0` lies in every closed disc: `(L.vt ^ d).val ≤ vfValue 0`. -/
theorem vt_zpow_le_vfValue_zero (d : ℤ) :
    (L.vt ^ d).val ≤ DiamondIntegral.Section2.vfValue (0 : DiamondIntegral.Section2.VF M) := by
  rw [(DiamondIntegral.Section2.vfValue_eq_infinity_iff (0 : DiamondIntegral.Section2.VF M)).mpr rfl]
  exact Values.le_infinity _

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- Ordering of integer powers of `L.vt`: `(L.vt ^ a).val ≤ (L.vt ^ b).val ↔ a ≤ b`. -/
theorem vt_zpow_le_iff (a b : ℤ) : (L.vt ^ a).val ≤ (L.vt ^ b).val ↔ a ≤ b := by
  have hsa : (HahnSeries.single a (1 : k) : LaurentSeries k) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  have hsb : (HahnSeries.single b (1 : k) : LaurentSeries k) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  have hva : DiamondIntegral.Section2.vfValue (L.ι (HahnSeries.single a 1)) = (L.vt ^ a).val := by
    rw [L.vfValue_iota_eq _ hsa, HahnSeries.order_single one_ne_zero]
  have hvb : DiamondIntegral.Section2.vfValue (L.ι (HahnSeries.single b 1)) = (L.vt ^ b).val := by
    rw [L.vfValue_iota_eq _ hsb, HahnSeries.order_single one_ne_zero]
  rw [← hva, ← hvb, vfValue_le_iff_ambientValuation_le, L.val_ι _ hsa, L.val_ι _ hsb,
    HahnSeries.order_single one_ne_zero, HahnSeries.order_single one_ne_zero]
  have ht0 : 0 < ambientValuation L.t :=
    pos_iff_ne_zero.mpr (ambientValuation.ne_zero_iff.mpr L.t_ne_zero)
  exact (zpow_right_strictAnti₀ ht0 L.ambientValuation_t_lt_one).le_iff_ge

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- `(L.vt ^ d).val ≤ vfValue (L.ι a)` iff `a = 0` or `d ≤ a.order`. -/
theorem vt_zpow_le_vfValue_iota_iff (d : ℤ) (a : LaurentSeries k) :
    (L.vt ^ d).val ≤ DiamondIntegral.Section2.vfValue (L.ι a) ↔ a = 0 ∨ d ≤ a.order := by
  by_cases ha : a = 0
  · subst ha
    simp only [map_zero, true_or, iff_true]
    exact L.vt_zpow_le_vfValue_zero d
  · rw [L.vfValue_iota_eq a ha, L.vt_zpow_le_iff]
    simp [ha]

/-- Coefficient of a finite Laurent-polynomial sum `∑ j, single (c + j) (z j)`. -/
theorem coeff_sum_single {F : Type} [Field F] (c : ℤ) (n : ℕ) (z : Fin n → F) (m : ℤ) :
    (∑ j : Fin n, (HahnSeries.single (c + (j : ℤ)) (z j) : LaurentSeries F)).coeff m =
      if h : c ≤ m ∧ m < c + n then z ⟨(m - c).toNat, by omega⟩ else 0 := by
  rw [HahnSeries.coeff_sum]
  split_ifs with h
  · let j₀ : Fin n := ⟨(m - c).toNat, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · have hm : c + (j₀ : ℤ) = m := by
        simp only [j₀]
        omega
      rw [hm, HahnSeries.coeff_single_same]
    · intro j _ hj
      have hne : c + (j : ℤ) ≠ m := by
        intro heq
        apply hj
        apply Fin.ext
        simp only [j₀]
        omega
      exact HahnSeries.coeff_single_of_ne hne.symm
    · intro hm
      exact absurd (Finset.mem_univ j₀) hm
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hne : c + (j : ℤ) ≠ m := by
      intro heq
      apply h
      omega
    exact HahnSeries.coeff_single_of_ne hne.symm

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- A finite Laurent polynomial `∑ j, z_j t^{c + j}` has valuation at least `d` iff all its
coefficients of degree `< d` vanish. -/
theorem vt_zpow_le_vfValue_sum_iff (c d : ℤ) (n : ℕ) (z : Fin n → k) :
    (L.vt ^ d).val ≤
      DiamondIntegral.Section2.vfValue
        (L.ι (∑ j : Fin n, HahnSeries.single (c + (j : ℤ)) (z j))) ↔
      ∀ j : Fin n, c + (j : ℤ) < d → z j = 0 := by
  let f : LaurentSeries k := ∑ j : Fin n, HahnSeries.single (c + (j : ℤ)) (z j)
  change (L.vt ^ d).val ≤ DiamondIntegral.Section2.vfValue (L.ι f) ↔ _
  rw [L.vt_zpow_le_vfValue_iota_iff]
  constructor
  · intro h j hj
    rcases h with hf0 | hord
    · have hc : f.coeff (c + (j : ℤ)) = 0 := by rw [hf0, HahnSeries.coeff_zero]
      rw [coeff_sum_single] at hc
      have hcond : c ≤ c + (j : ℤ) ∧ c + (j : ℤ) < c + n := ⟨by omega, by omega⟩
      rw [dite_eq_left hcond] at hc
      have hj_eq : (⟨((c + (j : ℤ)) - c).toNat, by omega⟩ : Fin n) = j := by
        apply Fin.ext; simp
      rwa [hj_eq] at hc
    · by_contra hzj
      have hc : f.coeff (c + (j : ℤ)) = z j := by
        rw [coeff_sum_single]
        have hcond : c ≤ c + (j : ℤ) ∧ c + (j : ℤ) < c + n := ⟨by omega, by omega⟩
        rw [dite_eq_left hcond]
        congr 1
        apply Fin.ext; simp
      have hle : f.order ≤ c + (j : ℤ) :=
        HahnSeries.order_le_of_coeff_ne_zero (by rw [hc]; exact hzj)
      omega
  · intro hz
    by_cases hf0 : f = 0
    · exact Or.inl hf0
    · right
      have hne : f.coeff f.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hf0
      rw [coeff_sum_single] at hne
      by_cases hcond : c ≤ f.order ∧ f.order < c + n
      · rw [dite_eq_left hcond] at hne
        by_contra hlt
        push Not at hlt
        exact hne (hz ⟨(f.order - c).toNat, by omega⟩ (by simp; omega))
      · rw [dite_eq_right hcond] at hne
        exact absurd rfl hne

/-- Mapping a finite Laurent polynomial along a field homomorphism maps its coefficients. -/
theorem sum_single_map {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (c : ℤ) (n : ℕ)
    (z : Fin n → F) :
    (∑ j : Fin n, (HahnSeries.single (c + (j : ℤ)) (z j) : LaurentSeries F)).map φ =
      ∑ j : Fin n, HahnSeries.single (c + (j : ℤ)) (φ (z j)) := by
  ext m
  rw [HahnSeries.map_coeff, coeff_sum_single, coeff_sum_single]
  split_ifs <;> simp

/-- Padding a finite Laurent polynomial with zeros on a wider range `[l₀, N₀)` does not change the
Laurent series. -/
theorem sum_single_pad {F : Type} [Field F] {l₀ N₀ l N : ℤ} (hl : l₀ ≤ l) (hN : N ≤ N₀)
    (z : Fin (N - l).toNat → F) :
    (∑ j : Fin (N₀ - l₀).toNat,
      (HahnSeries.single (l₀ + (j : ℤ))
        (if h : l ≤ l₀ + (j : ℤ) ∧ l₀ + (j : ℤ) < N then
          z ⟨(l₀ + (j : ℤ) - l).toNat, by omega⟩
        else 0) : LaurentSeries F)) =
      ∑ j : Fin (N - l).toNat, HahnSeries.single (l + (j : ℤ)) (z j) := by
  ext m
  rw [coeff_sum_single, coeff_sum_single]
  by_cases h1 : l ≤ m ∧ m < N
  · have h0 : l₀ ≤ m ∧ m < l₀ + ((N₀ - l₀).toNat : ℤ) := ⟨by omega, by omega⟩
    have h1' : l ≤ m ∧ m < l + ((N - l).toNat : ℤ) := ⟨h1.1, by omega⟩
    rw [dite_eq_left h0, dite_eq_left h1']
    have hsub : l₀ + (((m - l₀).toNat : ℕ) : ℤ) = m := by omega
    have hcond : l ≤ l₀ + (((m - l₀).toNat : ℕ) : ℤ) ∧ l₀ + (((m - l₀).toNat : ℕ) : ℤ) < N := by
      rw [hsub]; exact h1
    rw [dite_eq_left hcond]
    congr 1
    apply Fin.ext
    simp only [hsub]
  · have h1' : ¬ (l ≤ m ∧ m < l + ((N - l).toNat : ℤ)) := by
      intro ⟨hge, hlt⟩
      apply h1
      exact ⟨hge, by omega⟩
    rw [dite_eq_right h1']
    split_ifs with h0 hcond
    · exfalso
      apply h1
      have hsub : l₀ + (((m - l₀).toNat : ℕ) : ℤ) = m := by omega
      rw [hsub] at hcond
      exact hcond
    · rfl
    · rfl

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- The difference between a Laurent polynomial on `[l, H')` and its truncation to `[l, H)` has
valuation at least `H`. -/
theorem vt_zpow_le_vfValue_sub_trunc {l H H' : ℤ} (hlH : l ≤ H) (hH : H ≤ H')
    (z : Fin (H' - l).toNat → k) :
    (L.vt ^ H).val ≤
      DiamondIntegral.Section2.vfValue
        (L.ι (∑ j : Fin (H' - l).toNat, HahnSeries.single (l + (j : ℤ)) (z j)) -
          L.ι (∑ j : Fin (H - l).toNat, HahnSeries.single (l + (j : ℤ)) (z ⟨j.1, by omega⟩))) := by
  rw [← map_sub]
  have hdiff :
      (∑ j : Fin (H' - l).toNat, (HahnSeries.single (l + (j : ℤ)) (z j) : LaurentSeries k)) -
        (∑ j : Fin (H - l).toNat, HahnSeries.single (l + (j : ℤ)) (z ⟨j.1, by omega⟩)) =
      ∑ j : Fin (H' - l).toNat,
        HahnSeries.single (l + (j : ℤ)) (if j.1 < (H - l).toNat then 0 else z j) := by
    ext m
    rw [HahnSeries.coeff_sub, coeff_sum_single, coeff_sum_single, coeff_sum_single]
    by_cases h1 : l ≤ m ∧ m < l + ((H' - l).toNat : ℤ)
    · rw [dite_eq_left h1, dite_eq_left h1]
      by_cases h2 : l ≤ m ∧ m < l + ((H - l).toNat : ℤ)
      · rw [dite_eq_left h2]
        have hlt : (m - l).toNat < (H - l).toNat := by omega
        rw [ite_eq_left hlt]
        exact sub_self _
      · rw [dite_eq_right h2, sub_zero]
        have hnlt : ¬ ((m - l).toNat < (H - l).toNat) := by omega
        rw [ite_eq_right hnlt]
    · have h2 : ¬ (l ≤ m ∧ m < l + ((H - l).toNat : ℤ)) := by
        intro ⟨hge, hlt⟩
        exact h1 ⟨hge, by omega⟩
      rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1, sub_zero]
  rw [hdiff, L.vt_zpow_le_vfValue_sum_iff]
  intro j hj
  rw [ite_eq_left (by omega)]

/-! ### Realization and jet-sum helpers -/

/-- `L.muKRC` composed with `Bounded.toKRC` is `L.muK`. -/
theorem muKRC_toKRC (x : L.KDK) :
    L.muKRC (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M) x) = L.muK x := rfl

/-- The jet sum written as a single `finsum` over pairs `(γ, r)`. -/
theorem jetSum_eq_finsum_prod {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    (l N : ℤ) :
    L.jetSum A l N =
      ∑ᶠ q : (Fin A.labels → WithTop ℤ) × ℚ,
        Kι _ false (K0.consClass (L.coeffLocus A l N q.1 q.2).toPt) *
          KL _ false ((n : ℚ) / 2 - (n : ℚ) * N - q.2) := by
  classical
  let S : Finset ((Fin A.labels → WithTop ℤ) × ℚ) := (L.coeffLocus_finite A l N).toFinset
  let Sγ : Finset (Fin A.labels → WithTop ℤ) := S.image Prod.fst
  let Sr : Finset ℚ := S.image Prod.snd
  have hzero : ∀ γ r, (γ, r) ∉ S → K0.consClass (e := false) (L.coeffLocus A l N γ r).toPt = 0 := by
    intro γ r hmem
    apply K0.consClass_empty
    by_contra hne
    have hnonempty : (L.coeffLocus A l N γ r).carrier.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hne
    exact hmem ((Set.Finite.mem_toFinset _).mpr hnonempty)
  have hcoeff (r : ℚ) :
      L.coeffClass A l N r = ∑ γ ∈ Sγ, K0.consClass (L.coeffLocus A l N γ r).toPt := by
    unfold coeffClass
    apply finsum_eq_sum_of_support_subset
    intro γ hγ
    by_contra hnot
    apply hγ
    apply hzero
    intro hS
    exact hnot (Finset.mem_image.mpr ⟨(γ, r), hS, rfl⟩)
  have houter :
      (∑ᶠ r : ℚ, Kι _ false (L.coeffClass A l N r) * KL _ false (-((n : ℚ) * N) - r)) =
      ∑ r ∈ Sr, Kι _ false (L.coeffClass A l N r) * KL _ false (-((n : ℚ) * N) - r) := by
    apply finsum_eq_sum_of_support_subset
    intro r hr
    by_contra hnot
    apply hr
    dsimp only
    rw [hcoeff r]
    have hall : ∀ γ ∈ Sγ, K0.consClass (e := false) (L.coeffLocus A l N γ r).toPt = 0 := by
      intro γ _
      apply hzero
      intro hS
      exact hnot (Finset.mem_image.mpr ⟨(γ, r), hS, rfl⟩)
    rw [Finset.sum_eq_zero hall, map_zero, zero_mul]
  have hrhs :
      (∑ᶠ q : (Fin A.labels → WithTop ℤ) × ℚ,
        Kι _ false (K0.consClass (L.coeffLocus A l N q.1 q.2).toPt) *
          KL _ false ((n : ℚ) / 2 - (n : ℚ) * N - q.2)) =
      ∑ q ∈ Sγ ×ˢ Sr,
        Kι _ false (K0.consClass (L.coeffLocus A l N q.1 q.2).toPt) *
          KL _ false ((n : ℚ) / 2 - (n : ℚ) * N - q.2) := by
    apply finsum_eq_sum_of_support_subset
    intro q hq
    by_contra hnot
    apply hq
    dsimp only
    have hqS : q ∉ S := fun hS =>
      hnot (Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨q, hS, rfl⟩, Finset.mem_image.mpr ⟨q, hS, rfl⟩⟩)
    rw [hzero q.1 q.2 hqS, map_zero, zero_mul]
  rw [jetSum, houter, hrhs, Finset.sum_product_right]
  simp_rw [hcoeff, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [← mul_assoc, mul_comm (KL _ false ((n : ℚ) / 2)), mul_assoc, KL, ← KR.L_add]
  congr 2
  ring

end LaurentSetting

end SpecializingHK.PaperIII.Section4
