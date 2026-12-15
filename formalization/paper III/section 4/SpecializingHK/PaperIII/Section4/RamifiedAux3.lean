import SpecializingHK.PaperIII.Section4.RamifiedAux2
import SpecializingHK.PaperIII.Section4.BaseChangeK
import SpecializingHK.PaperIII.Section4.JetFormula
import SpecializingHK.PaperIII.Section4.JetFormulaAux1
import SpecializingHK.PaperIII.Section4.ExtensionsAux1
import SpecializingHK.PaperIII.Section4.ExtensionsAux2
import FubiniTheorems.Decomposition.VFFieldSmallPresentation

/-!
# Auxiliary lemmas for `Ramified.lean` (Part 3: coefficient loci, ramified formula, examples, RV)

This file completes:

* `stdRamSetting`: given `L, Le : LaurentSetting k M` with `Le.t ^ e = L.t`, `L.S.base ≤ Le.S.base`,
  and `Le.residueHom = L.residueHom`, builds the standardized setting `Le_std` with the same base
  `Le.S`, uniformizer `Le.t`, residue embedding `Le.residueHom`, and realization `Le_std.muK = Le.muK`,
  whose embedding `k((s)) → VF M` is `laurentAdjoinRootHom L.ι e _ Le.t hs`.
* `ramified_e_of_residueHom`, `proposition_4_13_of_residueHom`, `ramified_e_of_const`,
  `ramified_e_rat`: Proposition 4.13 and the claim for all `e ≥ 2` via coefficient loci and
  Proposition 4.9 (`JetFormula.proposition_4_9`), under the compatibility `Le.residueHom = L.residueHom`
  (automatic for `k = ℚ`).
* `proposition_4_13_examples_aux`: the examples `R(𝒪) = 𝒪 × 𝔠(0, -1/2)`, `R(𝔪) = 𝔪 × 𝔬(0, -1/2)`,
  and `μ_{K_2}(𝐜_0) = 𝕃^{1/2}`, `μ_{K_2}(𝐨_0) = 𝕃^{-1/2}`.
* `rv_sqrt_t_points_aux`: `{ξ ∈ RV | ξ² = rv(t)}` has no point over `E_F = F((t))` and `2` points
  over `F((s))`, `s² = t`.
* `twistSetting`: twisting a `LaurentSetting k M` by an automorphism `σ : k ≃+* k` preserves `S`
  and `t` while composing `residueHom` with `σ` (demonstrating why `Le.residueHom = L.residueHom`
  is needed in Proposition 4.13 / `ramified_e` for general `k`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language AlgebraicGeometry
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.Section6 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section4 DiamondIntegral.Section4.RVBoundedCharts
open DiamondIntegral.Section5 DiamondIntegral.Section6 DiamondIntegral.Section7
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3 SpecializingHK.PaperI.Section5
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

namespace RamifiedAux

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

private theorem coeff_sum_single {F : Type} [Field F] (l : ℤ) (N : ℕ)
    (c : Fin N → F) (r : ℤ) :
    (∑ n : Fin N, HahnSeries.single (l + (n : ℤ)) (c n)).coeff r =
      if h : l ≤ r ∧ r < l + (N : ℤ) then c ⟨(r - l).toNat, by omega⟩ else 0 := by
  by_cases h : l ≤ r ∧ r < l + (N : ℤ)
  · rw [dite_eq_left h]
    let j : Fin N := ⟨(r - l).toNat, by omega⟩
    have hr : r = l + (j : ℕ) := by dsimp [j]; omega
    conv_lhs => rw [hr]
    exact LaurentSetting.jetSeries_coeff l c j
  · rw [dite_eq_right h]
    exact LaurentSetting.jetSeries_coeff_of_outside l c r (by omega)

private theorem laurentT_zpow {F : Type} [Field F] (n : ℤ) :
    (laurentT F) ^ n = HahnSeries.single n (1 : F) := by
  cases n with
  | ofNat a => exact laurentT_pow F a
  | negSucc a =>
    rw [zpow_negSucc, laurentT_pow]
    have hne : (HahnSeries.single ((a + 1 : ℕ) : ℤ) (1 : F) : LaurentSeries F) ≠ 0 :=
      HahnSeries.single_ne_zero one_ne_zero
    apply mul_left_cancel₀ hne
    rw [mul_inv_cancel₀ hne, HahnSeries.single_mul_single, mul_one]
    have h0 : ((a + 1 : ℕ) : ℤ) + Int.negSucc a = 0 := by omega
    rw [h0]
    rfl

/-! ### Standardized ramified setting `stdRamSetting` -/

section StdRamSetting

variable (Le : LaurentSetting k M) (e : ℕ) (he : 2 ≤ e) (hs : Le.t ^ e = L.t)

/-- The standardized embedding `k((s)) →+* VF M` extending `L.ι` on `k((t))` and sending `s ↦ Le.t`. -/
def stdRamIota : LaurentSeries k →+* VFType (M := M) :=
  laurentAdjoinRootHom L.ι e (by omega) Le.t hs

omit [CharZero (VF M)] in
/-- The standardized embedding sends `s` to `Le.t`. -/
theorem stdRamIota_laurentT : stdRamIota L Le e he hs (laurentT k) = Le.t :=
  laurentAdjoinRootHom_laurentT L.ι e he Le.t hs

omit [CharZero (VF M)] in
/-- The standardized embedding agrees with `L.ι` on constants `c ∈ k`. -/
theorem stdRamIota_C (c : k) : stdRamIota L Le e he hs (HahnSeries.C c) = L.ι (HahnSeries.C c) := by
  have hc : HahnSeries.C c = laurentEmbedPow k e (by omega) (HahnSeries.C c) :=
    (laurentEmbedPow_C k e (by omega) c).symm
  conv_lhs => rw [hc]
  exact laurentAdjoinRootHom_comp_embedPow L.ι e (by omega) Le.t hs (HahnSeries.C c)

omit [CharZero (VF M)] in
/-- The standardized embedding preserves the valuation comparison of `k((s))`. -/
theorem stdRamIota_val_cmp :
    ∀ a b : LaurentSeries k,
      ambientValuation (stdRamIota L Le e he hs a) ≤
          ambientValuation (stdRamIota L Le e he hs b) ↔
        laurentValuation k a ≤ laurentValuation k b := by
  let w : Valuation (LaurentSeries k) _ := ambientValuation.comap (stdRamIota L Le e he hs)
  refine laurent_valuation_unique e (by omega) w (fun a b => ?_)
  change ambientValuation (stdRamIota L Le e he hs (laurentEmbedPow k e (by omega) a)) ≤
    ambientValuation (stdRamIota L Le e he hs (laurentEmbedPow k e (by omega) b)) ↔ _
  rw [stdRamIota, laurentAdjoinRootHom_comp_embedPow, laurentAdjoinRootHom_comp_embedPow]
  exact (laurentValuation_comparison_iff L.ι ambientValuation L.ambientValuation_t_lt_one).mpr
    L.val_ι a b

omit [CharZero (VF M)] in
/-- The standardized embedding preserves the valuation formula `v(ι a) = v(ι s)^{ord a}`. -/
theorem stdRamIota_val (a : LaurentSeries k) (ha : a ≠ 0) :
    ambientValuation (stdRamIota L Le e he hs a) =
      ambientValuation (stdRamIota L Le e he hs (laurentT k)) ^ a.order := by
  have hlt : ambientValuation (stdRamIota L Le e he hs (laurentT k)) < 1 := by
    rw [stdRamIota_laurentT]
    exact Le.ambientValuation_t_lt_one
  exact (laurentValuation_comparison_iff (stdRamIota L Le e he hs) ambientValuation hlt).mp
    (stdRamIota_val_cmp L Le e he hs) a ha

omit [CharZero (VF M)] in
/-- Every element of `Set.range stdRamIota` lies in `Set.range Le.ι`. -/
theorem stdRamIota_mem_range_Le (hle : L.S.base ≤ Le.S.base) (b : LaurentSeries k) :
    stdRamIota L Le e he hs b ∈ Set.range Le.ι := by
  change ∑ j : Fin e, L.ι (laurentSplit k e (by omega) b j) * Le.t ^ (j : ℕ) ∈ Set.range Le.ι
  have hterm : ∀ j : Fin e, L.ι (laurentSplit k e (by omega) b j) * Le.t ^ (j : ℕ) ∈ Le.ι.range := by
    intro j
    have h1 : L.ι (laurentSplit k e (by omega) b j) ∈ Le.ι.range :=
      (Le.base_vf _).mp (hle ((L.base_vf _).mpr ⟨_, rfl⟩))
    have h2 : Le.t ∈ Le.ι.range := ⟨laurentT k, rfl⟩
    exact Le.ι.range.mul_mem h1 (Le.ι.range.pow_mem h2 _)
  exact Le.ι.range.sum_mem fun j _ => hterm j

omit [CharZero (VF M)] in
/-- Single-step residue lifting: given `x ∈ Set.range Le.ι` with `v(x) ≤ v(s)^m`, there exists
`c ∈ k` with `v(x - L.ι(C c) * s^m) ≤ v(s)^{m+1}`. -/
private theorem exists_residue_lift_step (hle : L.S.base ≤ Le.S.base)
    (hres : Le.residueHom = L.residueHom)
    (x : VF M) (hx : x ∈ Set.range Le.ι) (m : ℤ)
    (hvx : ambientValuation x ≤ ambientValuation Le.t ^ m) :
    ∃ c : k, ambientValuation (x - L.ι (HahnSeries.C c) * Le.t ^ m) ≤
      ambientValuation Le.t ^ (m + 1) := by
  obtain ⟨u, rfl⟩ := hx
  have hts0 : 0 < ambientValuation Le.t :=
    pos_iff_ne_zero.mpr (ambientValuation.ne_zero_iff.mpr Le.t_ne_zero)
  have hts1 : ambientValuation Le.t < 1 := Le.ambientValuation_t_lt_one
  by_cases hu : u = 0
  · refine ⟨0, ?_⟩
    subst hu
    simp
  have hord_ge : m ≤ u.order := by
    rw [Le.val_ι u hu] at hvx
    exact (zpow_le_zpow_iff_right_of_lt_one₀ hts0 hts1).mp hvx
  by_cases hgt : m < u.order
  · refine ⟨0, ?_⟩
    simp only [map_zero, zero_mul, sub_zero]
    rw [Le.val_ι u hu]
    exact (zpow_le_zpow_iff_right_of_lt_one₀ hts0 hts1).mpr (by omega)
  have hord_eq : u.order = m := le_antisymm (not_lt.mp hgt) hord_ge
  let c : k := u.coeff m
  refine ⟨c, ?_⟩
  let q : LaurentSeries k := u * (laurentT k) ^ (-m)
  have htm0 : (Le.t ^ m) ≠ 0 := zpow_ne_zero m Le.t_ne_zero
  have hq_iota : Le.ι q = Le.ι u * (Le.t ^ m)⁻¹ := by
    simp only [q, map_mul, map_zpow₀, zpow_neg, map_inv₀]
    rfl
  -- `q - C c` has strictly positive order, hence `ambientValuation (Le.ι q - Le.ι (C c)) < 1`
  have hdiff_lt1_Le : ambientValuation (Le.ι q - Le.ι (HahnSeries.C c)) < 1 := by
    rw [← map_sub]
    by_cases hd : q - HahnSeries.C c = 0
    · rw [hd, map_zero, map_zero]
      exact zero_lt_one
    · rw [Le.val_ι _ hd]
      have hd_pos : 0 < (q - HahnSeries.C c).order := by
        by_contra hle0
        push Not at hle0
        have hcoeff_q : ∀ r : ℤ, q.coeff r = u.coeff (r + m) := by
          intro r
          have hq_eq : q = u * HahnSeries.single (-m) 1 := by
            dsimp only [q]; rw [laurentT_zpow]
          rw [hq_eq]
          conv_lhs => rw [show r = (r + m) + (-m) by ring]
          rw [HahnSeries.coeff_mul_single_add, mul_one]
        let n : ℤ := (q - HahnSeries.C c).order
        have hzero : (q - HahnSeries.C c).coeff n = 0 := by
          rw [HahnSeries.coeff_sub, hcoeff_q, HahnSeries.C_apply]
          rcases lt_or_eq_of_le (show n ≤ (0 : ℤ) from hle0) with hlt | heq
          · rw [HahnSeries.coeff_single_of_ne (ne_of_lt hlt),
              HahnSeries.coeff_eq_zero_of_lt_order (by omega), sub_zero]
          · rw [heq, zero_add, HahnSeries.coeff_single_same, sub_self]
        exact (HahnSeries.coeff_order_eq_zero.not.mpr hd) hzero
      have hpow_lt : ambientValuation Le.t ^ (q - HahnSeries.C c).order < ambientValuation Le.t ^ (0 : ℤ) :=
        (zpow_right_strictAnti₀ hts0 hts1) hd_pos
      exact hpow_lt.trans_eq (zpow_zero _)
  -- Using `hres : Le.residueHom = L.residueHom`, `Le.ι (C c) - L.ι (C c)` has valuation `< 1`
  have hC_lt1 : ambientValuation (Le.ι (HahnSeries.C c) - L.ι (HahnSeries.C c)) < 1 := by
    have hres_eq : IsLocalRing.residue (Values.presentationValuation (M := M)).valuationSubring
        ⟨Le.ι (HahnSeries.C c), Le.const_mem_valuationSubring c⟩ =
      IsLocalRing.residue (Values.presentationValuation (M := M)).valuationSubring
        ⟨L.ι (HahnSeries.C c), L.const_mem_valuationSubring c⟩ :=
      congrFun (congrArg DFunLike.coe hres) c
    exact (CanonicalResidue.residue_eq_iff Values.presentationValuation _ _).mp hres_eq
  have hdiff_lt1 : ambientValuation (Le.ι q - L.ι (HahnSeries.C c)) < 1 := by
    have hsplit : Le.ι q - L.ι (HahnSeries.C c) =
        (Le.ι q - Le.ι (HahnSeries.C c)) + (Le.ι (HahnSeries.C c) - L.ι (HahnSeries.C c)) := by ring
    rw [hsplit]
    exact (ambientValuation.map_add _ _).trans_lt (max_lt hdiff_lt1_Le hC_lt1)
  -- Multiply by `Le.t ^ m`
  have hdiff_lt : ambientValuation (Le.ι u - L.ι (HahnSeries.C c) * Le.t ^ m) <
      ambientValuation Le.t ^ m := by
    have hfactor : Le.ι u - L.ι (HahnSeries.C c) * Le.t ^ m =
        (Le.ι q - L.ι (HahnSeries.C c)) * Le.t ^ m := by
      rw [sub_mul, hq_iota, mul_assoc, inv_mul_cancel₀ htm0, mul_one]
    rw [hfactor, map_mul, map_zpow₀]
    simpa using mul_lt_mul_of_pos_right hdiff_lt1 (zpow_pos hts0 m)
  -- Since `Le.ι u - L.ι (C c) * Le.t ^ m ∈ Set.range Le.ι`, `< v(s)^m` implies `≤ v(s)^{m+1}`
  have hmem : Le.ι u - L.ι (HahnSeries.C c) * Le.t ^ m ∈ Set.range Le.ι := by
    have h1 : Le.ι u ∈ Le.ι.range := ⟨u, rfl⟩
    have h2 : L.ι (HahnSeries.C c) ∈ Le.ι.range :=
      (Le.base_vf _).mp (hle ((L.base_vf _).mpr ⟨HahnSeries.C c, rfl⟩))
    have h3 : Le.t ^ m ∈ Le.ι.range := ⟨(laurentT k) ^ m, map_zpow₀ Le.ι _ _⟩
    exact Le.ι.range.sub_mem h1 (Le.ι.range.mul_mem h2 h3)
  obtain ⟨v, hv⟩ := hmem
  rw [← hv] at hdiff_lt ⊢
  by_cases hv0 : v = 0
  · subst hv0; simp
  · rw [Le.val_ι v hv0] at hdiff_lt ⊢
    have hmlt : m < v.order := (zpow_lt_zpow_iff_right_of_lt_one₀ hts0 hts1).mp hdiff_lt
    exact (zpow_le_zpow_iff_right_of_lt_one₀ hts0 hts1).mpr (by omega)

omit [CharZero (VF M)] in
/-- `Set.range stdRamIota = Set.range Le.ι` when `Le.residueHom = L.residueHom`. -/
theorem stdRamIota_range (hle : L.S.base ≤ Le.S.base) (hres : Le.residueHom = L.residueHom) :
    Set.range (stdRamIota L Le e he hs) = Set.range Le.ι := by
  apply Set.Subset.antisymm
  · rintro _ ⟨b, rfl⟩
    exact stdRamIota_mem_range_Le L Le e he hs hle b
  · rintro y hy
    obtain ⟨d, rfl⟩ := hy
    by_cases hd : d = 0
    · exact ⟨0, by simp [hd]⟩
    let m₀ : ℤ := d.order
    have hts0 : 0 < ambientValuation Le.t :=
      pos_iff_ne_zero.mpr (ambientValuation.ne_zero_iff.mpr Le.t_ne_zero)
    have hts1 : ambientValuation Le.t < 1 := Le.ambientValuation_t_lt_one
    let pick (x : VF M) (m : ℤ) : k :=
      if h : ∃ c : k, ambientValuation (x - L.ι (HahnSeries.C c) * Le.t ^ m) ≤
          ambientValuation Le.t ^ (m + 1)
      then h.choose else 0
    let rem : ℕ → VF M := Nat.rec (Le.ι d) (fun n x =>
      x - L.ι (HahnSeries.C (pick x (m₀ + (n : ℤ)))) * Le.t ^ (m₀ + (n : ℤ)))
    let cseq (n : ℕ) : k := pick (rem n) (m₀ + (n : ℤ))
    have hrem_spec : ∀ N : ℕ,
        rem N ∈ Set.range Le.ι ∧
        ambientValuation (rem N) ≤ ambientValuation Le.t ^ (m₀ + (N : ℤ)) ∧
        rem N = Le.ι d - ∑ n : Fin N, L.ι (HahnSeries.C (cseq n)) * Le.t ^ (m₀ + (n : ℤ)) := by
      intro N
      induction N with
      | zero =>
        refine ⟨⟨d, rfl⟩, ?_, by simp [rem]⟩
        change ambientValuation (Le.ι d) ≤ ambientValuation Le.t ^ (m₀ + (0 : ℤ))
        rw [add_zero, Le.val_ι d hd]
        rfl
      | succ N ih =>
        obtain ⟨hmemN, hvalN, heqN⟩ := ih
        have hex := exists_residue_lift_step L Le hle hres (rem N) hmemN (m₀ + (N : ℤ)) hvalN
        have hpick : ambientValuation (rem N - L.ι (HahnSeries.C (cseq N)) * Le.t ^ (m₀ + (N : ℤ))) ≤
            ambientValuation Le.t ^ (m₀ + (N : ℤ) + 1) := by
          change ambientValuation (rem N - L.ι (HahnSeries.C (pick (rem N) (m₀ + (N : ℤ)))) *
            Le.t ^ (m₀ + (N : ℤ))) ≤ _
          simp only [pick, dite_eq_left hex]
          exact hex.choose_spec
        have hrem_succ : rem (N + 1) =
            rem N - L.ι (HahnSeries.C (cseq N)) * Le.t ^ (m₀ + (N : ℤ)) := rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [hrem_succ]
          have h1 : rem N ∈ Le.ι.range := hmemN
          have h2 : L.ι (HahnSeries.C (cseq N)) ∈ Le.ι.range :=
            (Le.base_vf _).mp (hle ((L.base_vf _).mpr ⟨HahnSeries.C (cseq N), rfl⟩))
          have h3 : Le.t ^ (m₀ + (N : ℤ)) ∈ Le.ι.range :=
            ⟨(laurentT k) ^ (m₀ + (N : ℤ)), map_zpow₀ Le.ι _ _⟩
          exact Le.ι.range.sub_mem h1 (Le.ι.range.mul_mem h2 h3)
        · rw [hrem_succ]
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hpick
        · rw [hrem_succ, heqN, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          ring
    -- Form the Laurent series `b` with coefficients `cseq`
    let b : LaurentSeries k :=
      { coeff := fun m => if h : m₀ ≤ m then cseq (m - m₀).toNat else 0
        isPWO_support' := by
          refine Set.IsPWO.mono (isPWO_Ici_int m₀) ?_
          intro m hm
          simp only [Function.mem_support, ne_eq] at hm
          by_contra hlt
          exact hm (dite_eq_right hlt) }
    refine ⟨b, ?_⟩
    -- Show `stdRamIota b - Le.ι d = 0` by checking valuation is `≤ v(s)^{m₀ + N}` for all `N`
    have hdiff_mem : stdRamIota L Le e he hs b - Le.ι d ∈ Set.range Le.ι :=
      Le.ι.range.sub_mem (stdRamIota_mem_range_Le L Le e he hs hle b) ⟨d, rfl⟩
    obtain ⟨w, hw⟩ := hdiff_mem
    have hw0 : w = 0 := by
      by_contra hwne
      -- Choose `N : ℕ` with `w.order < m₀ + N`
      let N : ℕ := (max 0 (w.order - m₀) + 1).toNat
      have hNlt : w.order < m₀ + (N : ℤ) := by
        simp only [N]
        omega
      let b_lt : LaurentSeries k := ∑ n : Fin N, HahnSeries.single (m₀ + (n : ℤ)) (cseq n)
      have hb_lt_iota : stdRamIota L Le e he hs b_lt =
          ∑ n : Fin N, L.ι (HahnSeries.C (cseq n)) * Le.t ^ (m₀ + (n : ℤ)) := by
        simp only [b_lt, map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hsng : HahnSeries.single (m₀ + (n : ℤ)) (cseq n) =
            HahnSeries.C (cseq n) * (laurentT k) ^ (m₀ + (n : ℤ)) := by
          rw [laurentT_zpow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
        rw [hsng, map_mul, map_zpow₀, stdRamIota_C, stdRamIota_laurentT]
      have htail_val : ambientValuation (stdRamIota L Le e he hs (b - b_lt)) ≤
          ambientValuation Le.t ^ (m₀ + (N : ℤ)) := by
        by_cases hbt : b - b_lt = 0
        · rw [hbt, map_zero, map_zero]; exact zero_le
        · rw [stdRamIota_val L Le e he hs _ hbt, stdRamIota_laurentT]
          apply (zpow_le_zpow_iff_right_of_lt_one₀ hts0 hts1).mpr
          by_contra hlt
          push Not at hlt
          have hcoeff : (b - b_lt).coeff (b - b_lt).order = 0 := by
            rw [HahnSeries.coeff_sub]
            let r := (b - b_lt).order
            have hblt_coeff : b_lt.coeff r = if h : m₀ ≤ r ∧ r < m₀ + (N : ℤ) then
                cseq (r - m₀).toNat else 0 := by
              simpa only [b_lt] using coeff_sum_single m₀ N (fun n : Fin N => cseq n) r
            by_cases hm0 : m₀ ≤ r
            · have hlt' : r < m₀ + (N : ℤ) := hlt
              rw [hblt_coeff, dite_eq_left ⟨hm0, hlt'⟩]
              change (if h : m₀ ≤ r then cseq (r - m₀).toNat else 0) - cseq (r - m₀).toNat = 0
              rw [dite_eq_left hm0, sub_self]
            · rw [hblt_coeff, dite_eq_right (fun h => hm0 h.1)]
              change (if h : m₀ ≤ r then cseq (r - m₀).toNat else 0) - 0 = 0
              rw [dite_eq_right hm0, sub_self]
          exact (HahnSeries.coeff_order_eq_zero.not.mpr hbt) hcoeff
      have hsplit : stdRamIota L Le e he hs b - Le.ι d =
          stdRamIota L Le e he hs (b - b_lt) - rem N := by
        rw [map_sub, hb_lt_iota, (hrem_spec N).2.2]
        ring
      have hle_val : ambientValuation (Le.ι w) ≤ ambientValuation Le.t ^ (m₀ + (N : ℤ)) := by
        rw [hw, hsplit]
        exact (ambientValuation.map_sub _ _).trans (max_le htail_val (hrem_spec N).2.1)
      rw [Le.val_ι w hwne] at hle_val
      have hge := (zpow_le_zpow_iff_right_of_lt_one₀ hts0 hts1).mp hle_val
      omega
    have hzero : stdRamIota L Le e he hs b - Le.ι d = 0 := by
      rw [← hw, hw0, map_zero]
    exact sub_eq_zero.mp hzero

/-- Extension of `L.ι'` to `AlgebraicClosure k((s))` sending `s ↦ Le.t`. -/
def stdRamIota' : LaurentSeries (AlgebraicClosure k) →+* VFType (M := M) :=
  laurentAdjoinRootHom L.ι' e (by omega) Le.t (by
    rw [hs]
    change L.ι (laurentT k) = L.ι' (laurentT (AlgebraicClosure k))
    rw [← L.ext (laurentT k)]
    congr 1
    ext n
    simp [laurentT, HahnSeries.coeff_single])

omit [CharZero (VF M)] in
/-- The extended standardized embedding `stdRamIota'` preserves the valuation comparison. -/
theorem stdRamIota'_val_cmp :
    ∀ a b : LaurentSeries (AlgebraicClosure k),
      ambientValuation (stdRamIota' L Le e he hs a) ≤
          ambientValuation (stdRamIota' L Le e he hs b) ↔
        laurentValuation (AlgebraicClosure k) a ≤ laurentValuation (AlgebraicClosure k) b := by
  let w : Valuation (LaurentSeries (AlgebraicClosure k)) _ :=
    ambientValuation.comap (stdRamIota' L Le e he hs)
  refine laurent_valuation_unique e (by omega) w (fun a b => ?_)
  change ambientValuation (stdRamIota' L Le e he hs (laurentEmbedPow _ e (by omega) a)) ≤
    ambientValuation (stdRamIota' L Le e he hs (laurentEmbedPow _ e (by omega) b)) ↔ _
  rw [stdRamIota', laurentAdjoinRootHom_comp_embedPow, laurentAdjoinRootHom_comp_embedPow]
  have ht' : ambientValuation (L.ι' (laurentT (AlgebraicClosure k))) < 1 := by
    have hm : (laurentT k).map (algebraMap k (AlgebraicClosure k)) = laurentT (AlgebraicClosure k) := by
      ext n; simp [laurentT, HahnSeries.coeff_single]
    rw [← hm, L.ext]
    exact L.ambientValuation_t_lt_one
  exact (laurentValuation_comparison_iff L.ι' ambientValuation ht').mpr L.val_ι' a b

omit [CharZero (VF M)] in
/-- The extended standardized embedding `stdRamIota'` restricts to `stdRamIota` on `k((s))`. -/
theorem stdRamIota'_ext (a : LaurentSeries k) :
    stdRamIota' L Le e he hs (a.map (algebraMap k (AlgebraicClosure k))) =
      stdRamIota L Le e he hs a := by
  change ∑ j : Fin e, L.ι' (laurentSplit _ e (by omega) (a.map (algebraMap k (AlgebraicClosure k))) j) *
      Le.t ^ (j : ℕ) =
    ∑ j : Fin e, L.ι (laurentSplit k e (by omega) a j) * Le.t ^ (j : ℕ)
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsplit : laurentSplit _ e (by omega) (a.map (algebraMap k (AlgebraicClosure k))) j =
      (laurentSplit k e (by omega) a j).map (algebraMap k (AlgebraicClosure k)) := by
    ext i; rfl
  rw [hsplit, L.ext]

/-- **Standardized ramified Laurent setting** with `S = Le.S`, `t = Le.t`,
`residueHom = Le.residueHom`, and `ι = laurentAdjoinRootHom L.ι e _ Le.t hs`. -/
def stdRamSetting (hle : L.S.base ≤ Le.S.base) (hres : Le.residueHom = L.residueHom) :
    LaurentSetting k M :=
  let ι' := stdRamIota' L Le e he hs
  let hι' := stdRamIota'_val_cmp L Le e he hs
  let B' := vfFieldSubstructureBase L.hc ι'.fieldRange
  have hlt' : ambientValuation (ι' (laurentT (AlgebraicClosure k))) < 1 := by
    have h := (hι' 1 (laurentT (AlgebraicClosure k))).not
    rw [map_one, map_one, map_one, not_le, not_le] at h
    exact h.mpr (laurentValuation_lt_one (AlgebraicClosure k))
  have hHens' : IsHenselian (vfFieldSubstructure L.hc ι'.fieldRange) := by
    let := laurentValuation_henselian (AlgebraicClosure k)
    refine isHenselian_of_valuedFieldImage (laurentValuation (AlgebraicClosure k)) ι' _
      (fun x => (B'.mem_iff x).symm) ?_ hι'
      ⟨laurentT _, HahnSeries.single_ne_zero one_ne_zero, (laurentValuation_lt_one _).ne⟩
    intro x hx hrv
    obtain ⟨a, ha⟩ := B'.rv_lift x hx hrv
    exact ⟨a.val.val, (B'.mem_iff _).mp a.property, a.val.property, ha⟩
  { hc := Le.hc
    S := Le.S
    henselian := Le.henselian
    ι := stdRamIota L Le e he hs
    base_vf := fun x => (Le.base_vf x).trans (by rw [stdRamIota_range L Le e he hs hle hres])
    val_ι := stdRamIota_val L Le e he hs
    S' := vfFieldSubstructure L.hc ι'.fieldRange
    henselian' := hHens'
    ι' := ι'
    ext := stdRamIota'_ext L Le e he hs
    base'_vf := fun x => (B'.mem_iff x).symm
    val_ι' := (laurentValuation_comparison_iff ι' ambientValuation hlt').mp hι' }

omit [CharZero (VF M)] in
/-- The uniformizer of `stdRamSetting` equals `Le.t`. -/
theorem stdRamSetting_t (hle : L.S.base ≤ Le.S.base) (hres : Le.residueHom = L.residueHom) :
    (stdRamSetting L Le e he hs hle hres).t = Le.t :=
  stdRamIota_laurentT L Le e he hs

omit [CharZero (VF M)] in
/-- The residue homomorphism of `stdRamSetting` equals `Le.residueHom`. -/
theorem stdRamSetting_residueHom (hle : L.S.base ≤ Le.S.base)
    (hres : Le.residueHom = L.residueHom) :
    (stdRamSetting L Le e he hs hle hres).residueHom = Le.residueHom := by
  ext c
  rw [hres]
  let O := (Values.presentationValuation (M := M)).valuationSubring
  change IsLocalRing.residue O ⟨stdRamIota L Le e he hs (HahnSeries.C c), _⟩ =
    IsLocalRing.residue O ⟨L.ι (HahnSeries.C c), _⟩
  congr 1
  exact Subtype.ext (stdRamIota_C L Le e he hs c)

/-- `stdRamSetting` induces the exact same realization `muK` as `Le`. -/
theorem stdRamSetting_muK (hle : L.S.base ≤ Le.S.base) (hres : Le.residueHom = L.residueHom)
    (x : Le.KDK) :
    (stdRamSetting L Le e he hs hle hres).muK x = Le.muK x := by
  let L₁ := stdRamSetting L Le e he hs hle hres
  have ht : L₁.t = Le.t := stdRamSetting_t L Le e he hs hle hres
  have hresEq : L₁.residueHom = Le.residueHom := stdRamSetting_residueHom L Le e he hs hle hres
  have hrvt : L₁.rvt = Le.rvt := by unfold LaurentSetting.rvt; simp [ht]
  have hrvtPow : ∀ γ, L₁.rvtPow γ = Le.rvtPow γ := fun γ => by
    cases γ with
    | top => rfl
    | coe n => change L₁.rvt ^ n = Le.rvt ^ n; rw [hrvt]
  have hvt : L₁.vt = Le.vt := by
    apply Subtype.ext
    simp only [LaurentSetting.vt, PaperI.Section4.vfFiniteValue, rvFiniteValue_val]
    congr 2
  have hrat : ∀ w, L₁.ratValue w = Le.ratValue w := fun w => by
    apply (pow_left_strictMono (Nat.ne_of_gt w.den_pos)).injective
    change L₁.ratValue w ^ w.den = Le.ratValue w ^ w.den
    rw [L₁.ratValue_spec, Le.ratValue_spec, hvt]
  have hmuKVF : L₁.muKVF = Le.muKVF := by
    apply Le.theorem_4_5.2 L₁.muKVF
    intro n a
    change L₁.muKVF (diamondLiftRing L₁.hc modelValued_compatible L₁.S
      (RVBoundedRing.objectClass a)) = KL _ false (-(n : ℚ) / 2) * Le.evZ a
    rw [L₁.theorem_4_5.1 n a]
    congr 1
    unfold LaurentSetting.evZ
    refine finsum_congr fun p => ?_
    congr 2
    unfold LaurentSetting.evClass
    have hevSet : L₁.evSet a p.1 p.2 = Le.evSet a p.1 p.2 := by
      ext y
      simp only [LaurentSetting.evSet, Set.mem_ofPred_eq, hrvtPow, hrat]
    have halg : L₁.residueAlgebra = Le.residueAlgebra := by
      unfold LaurentSetting.residueAlgebra
      rw [hresEq]
    let _ := Le.residueAlgebra
    have hcongr : ∀ {alg₁ alg₂ : Algebra k (Res M)} (_ : alg₁ = alg₂)
        {Y₁ Y₂ : Set (Fin a.arity → Res M)} (_ : Y₁ = Y₂)
        (hsetup₁ : @residueParameterField M _ _ Le.S.base = Set.range (@algebraMap k (Res M) _ _ alg₁))
        (hsetup₂ : @residueParameterField M _ _ Le.S.base = Set.range (@algebraMap k (Res M) _ _ alg₂))
        (hY₁ : ResDef (Le.S.base : Set M) Y₁) (hY₂ : ResDef (Le.S.base : Set M) Y₂),
        @resClass M _ _ Le.hc Le.S.model00 k _ _ alg₁ Le.S.base hsetup₁ _ Y₁ hY₁ =
          @resClass M _ _ Le.hc Le.S.model00 k _ _ alg₂ Le.S.base hsetup₂ _ Y₂ hY₂ := by
      rintro alg _ rfl Y _ rfl h1 h2 hY1 hY2
      exact @resClass_congr M _ _ Le.hc Le.S.model00 k _ _ alg Le.S.base h1 _ Y Y rfl hY1 hY2
    exact hcongr halg hevSet L₁.setup_residueField Le.setup_residueField
      (L₁.evSet_resDef a p.1 p.2) (Le.evSet_resDef a p.1 p.2)
  change L₁.muKVF _ = Le.muKVF _
  rw [hmuKVF]
  rfl

end StdRamSetting

/-! ### Comparing coefficient loci and proving `ramified_e_of_residueHom` -/

omit [CharZero (VF M)] in
/-- `(Le.ratValue r) ^ e = L.ratValue r` when `Le.t ^ e = L.t`. -/
theorem ratValue_pow_eq_of_t_pow (Le : LaurentSetting k M) (e : ℕ) (_he : 1 ≤ e)
    (hs : Le.t ^ e = L.t) (r : ℚ) :
    Le.ratValue r ^ e = L.ratValue r := by
  have hvt : Le.vt ^ e = L.vt := by
    have h := (PaperI.Section4.vfFiniteValue_eq_zpow_iff L.t_ne_zero Le.t_ne_zero (e : ℤ)).mpr
      (by rw [← hs, map_pow, zpow_natCast])
    simpa [LaurentSetting.vt, zpow_natCast] using h.symm
  apply (pow_left_strictMono (Nat.ne_of_gt r.den_pos)).injective
  calc
    (Le.ratValue r ^ e) ^ r.den = (Le.ratValue r ^ r.den) ^ e := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = (Le.vt ^ r.num) ^ e := by rw [Le.ratValue_spec r]
    _ = (Le.vt ^ e) ^ r.num := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    _ = L.vt ^ r.num := by rw [hvt]
    _ = L.ratValue r ^ r.den := (L.ratValue_spec r).symm

set_option maxHeartbeats 800000 in
/-- **Proposition 4.13 and the claim for `e ≥ 2`**, under the residue-field compatibility
`Le.residueHom = L.residueHom`. -/
theorem ramified_e_of_residueHom (e : ℕ) (he : 2 ≤ e) (Le : LaurentSetting k M)
    (hs : Le.t ^ e = L.t) (hle : L.S.base ≤ Le.S.base)
    (hres : Le.residueHom = L.residueHom)
    {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0) :
    Le.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (Bounded.cls L.hc A)) =
      KL _ false (-((e : ℚ) - 1) * n / 2) * L.muK (Bounded.cls L.hc (ramObjectAux L e he A hA)) := by
  let Le_std := stdRamSetting L Le e he hs hle hres
  have hLe_t : Le_std.t = Le.t := stdRamSetting_t L Le e he hs hle hres
  rw [← stdRamSetting_muK L Le e he hs hle hres]
  rw [Bounded.baseChange_cls]
  let Ae : DiamondCategory.VFObject (Le_std.S.base : Set M) n := Bounded.extObj hle A
  let R : DiamondCategory.VFObject (L.S.base : Set M) (e * n) := ramObjectAux L e he A hA
  have hAe_labels : Ae.labels = 0 := hA
  -- Choose `l < N` such that `(l, N)` is a cutoff for `R` over `L` and `(e*l, e*N)` is a cutoff for `Ae` over `Le_std`
  obtain ⟨l₁, N₁, hcutR₁⟩ := L.exists_cutoff R
  obtain ⟨l₂, N₂, hcutA₂⟩ := Le_std.exists_cutoff Ae
  let l : ℤ := min l₁ (l₂ / (e : ℤ) - 1)
  let N : ℤ := max N₁ (N₂ / (e : ℤ) + 1)
  have he_pos : (0 : ℤ) < (e : ℤ) := by exact_mod_cast (show 0 < e by omega)
  have hl_le₁ : l ≤ l₁ := min_le_left _ _
  have hN₁_le : N₁ ≤ N := le_max_left _ _
  have hel_le₂ : (e : ℤ) * l ≤ l₂ := by
    have h1 : l ≤ l₂ / (e : ℤ) - 1 := min_le_right _ _
    have h2 : (e : ℤ) * (l₂ / (e : ℤ)) ≤ l₂ := by
      have := Int.emod_add_mul_ediv l₂ (e : ℤ)
      have := Int.emod_nonneg l₂ he_pos.ne'
      linarith
    nlinarith
  have hN₂_le : N₂ ≤ (e : ℤ) * N := by
    have h1 : N₂ / (e : ℤ) + 1 ≤ N := le_max_right _ _
    have h2 : N₂ < (e : ℤ) * (N₂ / (e : ℤ) + 1) := by
      have := Int.emod_add_mul_ediv N₂ (e : ℤ)
      have := Int.emod_lt_of_pos N₂ he_pos
      linarith
    nlinarith
  have hcutR : L.IsCutoff R l N := LaurentSetting.IsCutoff.mono L hcutR₁ hl_le₁ hN₁_le
  have hcutA : Le_std.IsCutoff Ae ((e : ℤ) * l) ((e : ℤ) * N) :=
    LaurentSetting.IsCutoff.mono Le_std hcutA₂ hel_le₂ hN₂_le
  have hlN : l < N := hcutR.1
  -- Apply Proposition 4.9 to both sides
  rw [Le_std.proposition_4_9 Ae ((e : ℤ) * l) ((e : ℤ) * N) hcutA,
    L.proposition_4_9 R l N hcutR]
  unfold LaurentSetting.jetSum
  -- Key step: show `Le_std.coeffClass Ae (e * l) (e * N) r = L.coeffClass R l N r` for all `r : ℚ`
  have hcoeff : ∀ r : ℚ,
      Le_std.coeffClass Ae ((e : ℤ) * l) ((e : ℤ) * N) r = L.coeffClass R l N r := by
    intro r
    unfold LaurentSetting.coeffClass
    let γA : Fin Ae.labels → WithTop ℤ := fun i => (hAe_labels ▸ i).elim0
    let γR : Fin R.labels → WithTop ℤ := Fin.elim0
    rw [finsum_eq_single _ γA (fun γ hγ => absurd (funext fun i => (hAe_labels ▸ i).elim0) hγ),
      finsum_eq_single _ γR (fun γ hγ => absurd (funext fun i => i.elim0) hγ)]
    -- Compare the two constructible sets `C` (over `L`, for `R`) and `D` (over `Le_std`, for `Ae`)
    set C : ConsSet k := L.coeffLocus R l N γR r
    set D : ConsSet k := Le_std.coeffLocus Ae ((e : ℤ) * l) ((e : ℤ) * N) γA r
    have hlen : ((e : ℤ) * N - (e : ℤ) * l).toNat = e * (N - l).toNat := by
      have hsub : (e : ℤ) * N - (e : ℤ) * l = (e : ℤ) * (N - l) := by ring
      rw [hsub, Int.toNat_mul (by omega) (by omega), Int.toNat_natCast]
    -- Coordinate bijection `π : Fin C.dim ≃ Fin D.dim` matching `((j, i), m) ↔ (i, e * m + j)`
    have hdimC : C.dim = (e * n) * (N - l).toNat := by
      change (e * n) * (N - l).toNat + 0 = _; omega
    have hdimD : D.dim = n * ((e : ℤ) * N - (e : ℤ) * l).toNat := by
      change n * ((e : ℤ) * N - (e : ℤ) * l).toNat + Ae.labels = _; omega
    let eqvC : Fin C.dim ≃ (Fin e × Fin n) × Fin (N - l).toNat :=
      (finCongr hdimC).trans (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)))
    let eqvD : Fin D.dim ≃ Fin n × (Fin (N - l).toNat × Fin e) :=
      (finCongr hdimD).trans (finProdFinEquiv.symm.trans
        (Equiv.prodCongr (Equiv.refl _) ((finCongr hlen).trans
          ((Equiv.trans (finCongr (Nat.mul_comm e (N - l).toNat)) finProdFinEquiv.symm)))))
    let swapMid : (Fin e × Fin n) × Fin (N - l).toNat ≃ Fin n × (Fin (N - l).toNat × Fin e) :=
      { toFun := fun ⟨⟨j, i⟩, m⟩ => ⟨i, ⟨m, j⟩⟩
        invFun := fun ⟨i, ⟨m, j⟩⟩ => ⟨⟨j, i⟩, m⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    let π : Fin C.dim ≃ Fin D.dim := (eqvC.trans swapMid).trans eqvD.symm
    apply consClass_eq_of_graph C D π.toEmbedding (fun _ => 0)
    intro w
    have hnotrange : ∀ idx ∉ Set.range π.toEmbedding,
        w idx = MvPolynomial.aeval (w ∘ π.toEmbedding) (0 : MvPolynomial (Fin C.dim) k) := by
      intro idx hnot
      exfalso
      exact hnot ⟨π.symm idx, π.apply_symm_apply idx⟩
    suffices hiff : tuplePoint (k := k) w ∈ D.carrier ↔ tuplePoint (k := k) (w ∘ π) ∈ C.carrier by
      exact hiff.trans (and_iff_left hnotrange).symm
    -- Unpack `w` as jet coordinates over `AlgebraicClosure k`
    let Ka := AlgebraicClosure k
    let E := LaurentSetting.Ext.algebraicClosure (L := L)
    let Ee := LaurentSetting.Ext.algebraicClosure (L := Le_std)
    let wJet : Fin n → Fin ((e : ℤ) * N - (e : ℤ) * l).toNat → Ka := fun i q =>
      w (Fin.castAdd Ae.labels (finProdFinEquiv (i, q)))
    let ξA : Fin Ae.labels → Ka := fun i => (hAe_labels ▸ i).elim0
    have hw_eq : LaurentSetting.jetCoords ((e : ℤ) * l) ((e : ℤ) * N) wJet ξA = w := by
      funext idx
      refine Fin.addCases (fun a => ?_) (fun b => (hAe_labels ▸ b).elim0) idx
      simp only [LaurentSetting.jetCoords, Fin.append_left, wJet, Prod.mk.eta, Equiv.apply_symm_apply]
    let zJet : Fin (e * n) → Fin (N - l).toNat → Ka := fun ji m =>
      (w ∘ π) (Fin.castAdd 0 (finProdFinEquiv (ji, m)))
    have hz_eq : LaurentSetting.jetCoords l N zJet Fin.elim0 = w ∘ π := by
      funext idx
      refine Fin.addCases (fun a => ?_) (fun b => b.elim0) idx
      simp only [LaurentSetting.jetCoords, Fin.append_left, zJet, Prod.mk.eta, Equiv.apply_symm_apply]
    -- Compute the relationship between `zJet` and `wJet`
    have hz_val : ∀ (j : Fin e) (i : Fin n) (m : Fin (N - l).toNat),
        zJet (finProdFinEquiv (j, i)) m =
          wJet i ⟨e * m.val + j.val, by rw [hlen]; have := m.isLt; have := j.isLt; nlinarith⟩ := by
      intro j i m
      dsimp only [zJet, wJet, Function.comp_apply, π, Equiv.trans_apply]
      have hcast0 : Fin.cast hdimC (Fin.castAdd 0 (finProdFinEquiv (finProdFinEquiv (j, i), m))) =
          finProdFinEquiv (finProdFinEquiv (j, i), m) := Fin.ext rfl
      have heqvC : eqvC (Fin.castAdd 0 (finProdFinEquiv (finProdFinEquiv (j, i), m))) = ((j, i), m) := by
        simp only [eqvC, Equiv.trans_apply, finCongr_apply, hcast0, Equiv.symm_apply_apply,
          Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
      rw [heqvC]
      change w (eqvD.symm (i, (m, j))) =
        w (Fin.castAdd Ae.labels (finProdFinEquiv (i, ⟨e * m.val + j.val, _⟩)))
      congr 1
      apply Fin.ext
      have harg : (Fin.cast hlen.symm (Fin.cast (Nat.mul_comm e (N - l).toNat).symm
          (finProdFinEquiv (m, j))) : Fin ((e : ℤ) * N - (e : ℤ) * l).toNat) =
          ⟨e * m.val + j.val, by rw [hlen]; have := m.isLt; have := j.isLt; nlinarith⟩ := by
        apply Fin.ext
        change (j : ℕ) + e * (m : ℕ) = e * (m : ℕ) + (j : ℕ)
        ring
      simp only [eqvD, Equiv.symm_trans_apply, finCongr_symm, Equiv.prodCongr_symm,
        Equiv.refl_symm, Equiv.symm_symm, Equiv.prodCongr_apply, Equiv.refl_apply,
        Prod.map_apply, finCongr_apply, Fin.val_cast, Fin.val_castAdd, harg]
    -- Relate the two jet points via `evalRootsAux` at `Le.t`
    let xPt := (LaurentSetting.jetPoint E l N γR zJet Fin.elim0).1
    let yPt := (LaurentSetting.jetPoint Ee ((e : ℤ) * l) ((e : ℤ) * N) γA wJet ξA).1
    have hy_eq : yPt = evalRootsAux e n xPt Le.t := by
      funext i
      change Ee.LF.ι (∑ q : Fin ((e : ℤ) * N - (e : ℤ) * l).toNat,
          HahnSeries.single ((e : ℤ) * l + (q : ℤ)) (wJet i q)) =
        ∑ j : Fin e, E.LF.ι (∑ m : Fin (N - l).toNat,
          HahnSeries.single (l + (m : ℤ)) (zJet (finProdFinEquiv (j, i)) m)) * Le.t ^ (j : ℕ)
      -- Recall `Ee.LF.ι = Le_std.ι' = stdRamIota' = laurentAdjoinRootHom L.ι' e _ Le.t _`
      -- and `E.LF.ι = L.ι'`!
      let b_i : LaurentSeries Ka := ∑ q : Fin ((e : ℤ) * N - (e : ℤ) * l).toNat,
        HahnSeries.single ((e : ℤ) * l + (q : ℤ)) (wJet i q)
      have hsplit_i : ∀ j : Fin e,
          laurentSplit Ka e (by omega) b_i j =
            ∑ m : Fin (N - l).toNat, HahnSeries.single (l + (m : ℤ)) (zJet (finProdFinEquiv (j, i)) m) := by
        intro j
        ext d
        rw [laurentSplit_coeff, coeff_sum_single, coeff_sum_single]
        have hjlt : (j : ℤ) < (e : ℤ) := by exact_mod_cast j.isLt
        have hj0 : (0 : ℤ) ≤ (j : ℤ) := by exact_mod_cast Nat.zero_le (j : ℕ)
        have hiff : ((e : ℤ) * l ≤ (e : ℤ) * d + (j : ℤ) ∧
            (e : ℤ) * d + (j : ℤ) < (e : ℤ) * l + (((e : ℤ) * N - (e : ℤ) * l).toNat : ℤ)) ↔
            (l ≤ d ∧ d < l + ((N - l).toNat : ℤ)) := by
          have h1 : (((e : ℤ) * N - (e : ℤ) * l).toNat : ℤ) = (e : ℤ) * (N - l) := by
            rw [hlen]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
          have h2 : ((N - l).toNat : ℤ) = N - l := by omega
          rw [h1, h2]
          constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> nlinarith
        by_cases hd : l ≤ d ∧ d < l + ((N - l).toNat : ℤ)
        · rw [dite_eq_left (hiff.mpr hd), dite_eq_left hd, hz_val j i ⟨(d - l).toNat, by omega⟩]
          congr 1
          apply Fin.ext
          zify
          rw [Int.toNat_of_nonneg (by nlinarith), Int.toNat_of_nonneg (by omega)]
          ring
        · rw [dite_eq_right (fun h => hd (hiff.mp h)), dite_eq_right hd]
      change ∑ j : Fin e, L.ι' (laurentSplit Ka e (by omega) b_i j) * Le.t ^ (j : ℕ) = _
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsplit_i j]
      rfl
    have hx_base : ∀ idx, (xPt idx).val ∈ E.LF.S.base := fun idx =>
      (E.LF.base_vf _).mpr ⟨_, rfl⟩
    have hram := ram_at_ext_points L E e he A hA xPt hx_base Le.t hs
    -- Evaluate membership in `D` and `C` via `coeffSet_spec`
    have hD_iff : tuplePoint (k := k) w ∈ D.carrier ↔
        ∃ h : (yPt, zeroRV hA) ∈ A.carrier.carrier,
          gammaMapValue A.form ⟨_, h⟩ = Ee.LF.ratValue r := by
      have hspec := (Le_std.coeffSet_spec Ae ((e : ℤ) * l) ((e : ℤ) * N) γA r).2 Ka Ee wJet ξA
      rw [hw_eq] at hspec
      have hpt_eq : LaurentSetting.jetPoint Ee ((e : ℤ) * l) ((e : ℤ) * N) γA wJet ξA =
          (yPt, zeroRV hA) :=
        Prod.ext rfl (zeroRV_eq hA _)
      have hrv_triv1 : ∀ i : Fin Ae.labels, γA i ≠ ⊤ → ξA i ≠ 0 := fun i => (hAe_labels ▸ i).elim0
      have hrv_triv2 : ∀ i : Fin Ae.labels, γA i = ⊤ → ξA i = 0 := fun i => (hAe_labels ▸ i).elim0
      change tuplePoint (k := k) w ∈ Le_std.coeffSet Ae _ _ _ _ ↔ _
      refine hspec.trans ⟨fun ⟨_, _, h, hform⟩ => ?_, fun ⟨h, hform⟩ => ⟨hrv_triv1, hrv_triv2, ?_⟩⟩
      · have h' : (yPt, zeroRV hA) ∈ A.carrier.carrier := hpt_eq ▸ h
        have hsub : (⟨LaurentSetting.jetPoint Ee ((e : ℤ) * l) ((e : ℤ) * N) γA wJet ξA, h⟩ :
            Ae.carrier) = ⟨(yPt, zeroRV hA), h'⟩ := Subtype.ext hpt_eq
        rw [hsub] at hform
        exact ⟨h', hform⟩
      · have h' : LaurentSetting.jetPoint Ee ((e : ℤ) * l) ((e : ℤ) * N) γA wJet ξA ∈
            Ae.carrier.carrier := hpt_eq.symm ▸ h
        have hsub : (⟨LaurentSetting.jetPoint Ee ((e : ℤ) * l) ((e : ℤ) * N) γA wJet ξA, h'⟩ :
            Ae.carrier) = ⟨(yPt, zeroRV hA), h⟩ := Subtype.ext hpt_eq
        refine ⟨h', ?_⟩
        rw [hsub]
        exact hform
    have hC_iff : tuplePoint (k := k) (w ∘ π) ∈ C.carrier ↔
        ∃ h : (xPt, Fin.elim0) ∈ ramCarrierSet L e A,
          ramFormVal L e A hA (xPt, Fin.elim0) = E.LF.ratValue r := by
      have hspec := (L.coeffSet_spec R l N γR r).2 Ka E zJet Fin.elim0
      rw [hz_eq] at hspec
      have hpt_eq : LaurentSetting.jetPoint E l N γR zJet Fin.elim0 = (xPt, Fin.elim0) :=
        Prod.ext rfl (funext fun i => i.elim0)
      have hrv_triv1 : ∀ i : Fin R.labels, γR i ≠ ⊤ → (Fin.elim0 : Fin R.labels → Ka) i ≠ 0 :=
        fun i => i.elim0
      have hrv_triv2 : ∀ i : Fin R.labels, γR i = ⊤ → (Fin.elim0 : Fin R.labels → Ka) i = 0 :=
        fun i => i.elim0
      change tuplePoint (k := k) (w ∘ π) ∈ L.coeffSet R _ _ _ _ ↔ _
      refine hspec.trans ⟨fun ⟨_, _, h, hform⟩ => ?_, fun ⟨h, hform⟩ => ⟨hrv_triv1, hrv_triv2, ?_⟩⟩
      · have h' : (xPt, Fin.elim0) ∈ ramCarrierSet L e A := hpt_eq ▸ h
        have hsub : (⟨LaurentSetting.jetPoint E l N γR zJet Fin.elim0, h⟩ : R.carrier) =
            ⟨(xPt, Fin.elim0), h'⟩ := Subtype.ext hpt_eq
        rw [hsub] at hform
        exact ⟨h', hform⟩
      · have h' : LaurentSetting.jetPoint E l N γR zJet Fin.elim0 ∈ R.carrier.carrier :=
          hpt_eq.symm ▸ h
        have hsub : (⟨LaurentSetting.jetPoint E l N γR zJet Fin.elim0, h'⟩ : R.carrier) =
            ⟨(xPt, Fin.elim0), h⟩ := Subtype.ext hpt_eq
        refine ⟨h', ?_⟩
        rw [hsub]
        exact hform
    have hrat_pow : Ee.LF.ratValue r ^ e = E.LF.ratValue r := by
      rw [Ee.ratValue_eq, E.ratValue_eq]
      exact ratValue_pow_eq_of_t_pow L Le_std e (by omega) (by rw [hLe_t]; exact hs) r
    rw [hD_iff, hC_iff, hy_eq]
    constructor
    · rintro ⟨hmem, hform⟩
      refine ⟨hram.1.mpr hmem, ?_⟩
      rw [hram.2 hmem, gammaFormExtension_at A.form ⟨_, hmem⟩]
      change gammaMapValue A.form ⟨_, hmem⟩ ^ e = E.LF.ratValue r
      rw [hform, hrat_pow]
    · rintro ⟨hmem, hform⟩
      have hmem' : (evalRootsAux e n xPt Le.t, zeroRV hA) ∈ A.carrier.carrier := hram.1.mp hmem
      refine ⟨hmem', ?_⟩
      apply (pow_left_strictMono (show e ≠ 0 by omega)).injective
      change gammaMapValue A.form ⟨_, hmem'⟩ ^ e = Ee.LF.ratValue r ^ e
      rw [hrat_pow, ← hform, hram.2 hmem', gammaFormExtension_at A.form ⟨_, hmem'⟩]
      rfl
  -- Combine the jet sums!
  have hsum_eq :
      (∑ᶠ r : ℚ, Kι _ false (Le_std.coeffClass Ae ((e : ℤ) * l) ((e : ℤ) * N) r) *
          KL _ false (-((n : ℚ) * (((e : ℤ) * N : ℤ) : ℚ)) - r)) =
        ∑ᶠ r : ℚ, Kι _ false (L.coeffClass R l N r) *
          KL _ false (-(((e * n : ℕ) : ℚ) * (N : ℚ)) - r) := by
    refine finsum_congr fun r => ?_
    rw [hcoeff r]
    congr 2
    push_cast
    ring
  rw [hsum_eq, ← mul_assoc, KL, KL, KL, ← KR.L_add]
  congr 2
  push_cast
  ring

/-- **Proposition 4.13**, under the residue-field compatibility `L2.residueHom = L.residueHom`. -/
theorem proposition_4_13_of_residueHom (L2 : LaurentSetting k M) (hs : L2.t ^ 2 = L.t)
    (hle : L.S.base ≤ L2.S.base) (hres : L2.residueHom = L.residueHom)
    {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0) :
    L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (Bounded.cls L.hc A)) =
      KL _ false (-(n : ℚ) / 2) * L.muK (Bounded.cls L.hc (ramObjectAux L 2 le_rfl A hA)) := by
  have h := ramified_e_of_residueHom L 2 le_rfl L2 hs hle hres A hA
  convert h using 2
  norm_num

/-- **Ramified formula** when `Le.ι` agrees with `L.ι` on constants `k`. -/
theorem ramified_e_of_const (e : ℕ) (he : 2 ≤ e) (Le : LaurentSetting k M)
    (hs : Le.t ^ e = L.t) (hle : L.S.base ≤ Le.S.base)
    (hconst : ∀ c : k, Le.ι (HahnSeries.C c) = L.ι (HahnSeries.C c))
    {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0) :
    Le.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (Bounded.cls L.hc A)) =
      KL _ false (-((e : ℚ) - 1) * n / 2) * L.muK (Bounded.cls L.hc (ramObjectAux L e he A hA)) := by
  apply ramified_e_of_residueHom L e he Le hs hle _ A hA
  ext c
  let O := (Values.presentationValuation (M := M)).valuationSubring
  change IsLocalRing.residue O ⟨Le.ι (HahnSeries.C c), _⟩ =
    IsLocalRing.residue O ⟨L.ι (HahnSeries.C c), _⟩
  congr 1
  exact Subtype.ext (hconst c)

/-- Over `k = ℚ`, the residue-field compatibility `Le.residueHom = L.residueHom` is automatic. -/
theorem ramified_e_rat (L : LaurentSetting ℚ M) (e : ℕ) (he : 2 ≤ e) (Le : LaurentSetting ℚ M)
    (hs : Le.t ^ e = L.t) (hle : L.S.base ≤ Le.S.base)
    {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0) :
    Le.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (Bounded.cls L.hc A)) =
      KL _ false (-((e : ℚ) - 1) * n / 2) * L.muK (Bounded.cls L.hc (ramObjectAux L e he A hA)) :=
  ramified_e_of_residueHom L e he Le hs hle (Subsingleton.elim _ _) A hA

/-! ### The examples after Proposition 4.13 -/

/-- Auxiliary proof of `proposition_4_13_examples`. -/
theorem proposition_4_13_examples_aux (L2 : LaurentSetting k M) (_hs : L2.t ^ 2 = L.t)
    (hle : L.S.base ≤ L2.S.base) :
    (∀ x : Fin (2 * 1) → VF M,
      (∀ θ ∈ rootsSet L 2, (1 : Gamma M).val ≤ vfValue (evalRootsAux 2 1 x θ 0)) ↔
        ((1 : Gamma M).val ≤ vfValue (x (finProdFinEquiv (0, 0))) ∧
          (L.ratValue (-1 / 2)).val ≤ vfValue (x (finProdFinEquiv (1, 0))))) ∧
    (∀ x : Fin (2 * 1) → VF M,
      (∀ θ ∈ rootsSet L 2, (1 : Gamma M).val < vfValue (evalRootsAux 2 1 x θ 0)) ↔
        ((1 : Gamma M).val < vfValue (x (finProdFinEquiv (0, 0))) ∧
          (L.ratValue (-1 / 2)).val < vfValue (x (finProdFinEquiv (1, 0))))) ∧
    L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (L.cK 0)) = KL _ false (1 / 2) ∧
    L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (L.oK 0)) = KL _ false (-1 / 2) := by
  -- Helper identities for `e = 2`
  have heval2 : ∀ (x : Fin (2 * 1) → VF M) (θ : VF M),
      evalRootsAux 2 1 x θ 0 =
        x (finProdFinEquiv (0, 0)) + x (finProdFinEquiv (1, 0)) * θ := by
    intro x θ
    simp only [evalRootsAux, Fin.sum_univ_two, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one]
  have h2val : vfValue (2 : VF M) = (1 : Gamma M).val := by
    simpa using vfValue_natCast_eq_one L (m := 2) (by decide)
  have h2ne : (2 : VF M) ≠ 0 := by norm_num
  have hrat_inv : L.ratValue (-1 / 2) = (L.ratValue (1 / 2))⁻¹ := by
    apply (pow_left_strictMono (show (2 : ℕ) ≠ 0 by decide)).injective
    dsimp only
    rw [inv_pow, ratValue_pow_eq_vt_zpow L (-1 / 2) (-1) 2 (by omega) (by norm_num),
      ratValue_pow_eq_vt_zpow L (1 / 2) 1 2 (by omega) (by norm_num), zpow_neg_one, zpow_one]
  obtain ⟨r, _, hr_range⟩ := exists_rootEnum L 2 (by omega)
  let θ₀ : VF M := r 0
  have hθ₀ : θ₀ ∈ rootsSet L 2 := hr_range ▸ Set.mem_range_self 0
  have hnegθ₀ : -θ₀ ∈ rootsSet L 2 := by
    change (-θ₀) ^ 2 = L.t
    rw [neg_sq]
    exact hθ₀
  have hθ₀_ne : θ₀ ≠ 0 := root_ne_zero L (by omega) hθ₀
  have hθ₀_val : vfValue θ₀ = (L.ratValue (1 / 2)).val := by
    simpa using vfValue_of_mem_rootsSet L (by omega) hθ₀
  have hv_mul_half : ∀ y : VF M,
      vfValue (y * θ₀) = vfValue y * (L.ratValue (1 / 2)).val := fun y => by
    rw [vfValue_mul, hθ₀_val]
  have hle_iff_mul_half : ∀ y : VF M,
      (1 : Gamma M).val ≤ vfValue (y * θ₀) ↔ (L.ratValue (-1 / 2)).val ≤ vfValue y := by
    intro y
    by_cases hy : y = 0
    · subst hy
      rw [zero_mul]
      exact iff_of_true (gamma_lt_value_zero _).le (gamma_lt_value_zero _).le
    · have h1 : vfValue (y * θ₀) = (finiteValue y hy * L.ratValue (1 / 2)).val := by
        rw [vfValue_mul, hθ₀_val, Values.gamma_val_mul]; rfl
      rw [h1, hrat_inv]
      change (1 : Gamma M) ≤ finiteValue y hy * L.ratValue (1 / 2) ↔
        (L.ratValue (1 / 2))⁻¹ ≤ finiteValue y hy
      rw [inv_le_iff_one_le_mul]
  have hlt_iff_mul_half : ∀ y : VF M,
      (1 : Gamma M).val < vfValue (y * θ₀) ↔ (L.ratValue (-1 / 2)).val < vfValue y := by
    intro y
    by_cases hy : y = 0
    · subst hy
      rw [zero_mul]
      exact iff_of_true (gamma_lt_value_zero _) (gamma_lt_value_zero _)
    · have h1 : vfValue (y * θ₀) = (finiteValue y hy * L.ratValue (1 / 2)).val := by
        rw [vfValue_mul, hθ₀_val, Values.gamma_val_mul]; rfl
      rw [h1, hrat_inv]
      change (1 : Gamma M) < finiteValue y hy * L.ratValue (1 / 2) ↔
        (L.ratValue (1 / 2))⁻¹ < finiteValue y hy
      rw [inv_lt_iff_one_lt_mul]
  have hmul2_val : ∀ y : VF M, vfValue (2 * y) = vfValue y := fun y => by
    rw [vfValue_mul, h2val, Values.gamma_val_one, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    let x₀ := x (finProdFinEquiv (0, 0))
    let x₁ := x (finProdFinEquiv (1, 0))
    constructor
    · intro h
      have hp : (1 : Gamma M).val ≤ vfValue (x₀ + x₁ * θ₀) := by
        simpa only [heval2] using h θ₀ hθ₀
      have hm : (1 : Gamma M).val ≤ vfValue (x₀ - x₁ * θ₀) := by
        simpa only [heval2, mul_neg, ← sub_eq_add_neg] using h (-θ₀) hnegθ₀
      have hx₀ : (1 : Gamma M).val ≤ vfValue x₀ := by
        rw [← hmul2_val x₀, show 2 * x₀ = (x₀ + x₁ * θ₀) + (x₀ - x₁ * θ₀) by ring]
        exact (le_min hp hm).trans (vfValue_min_le_add _ _)
      have hx₁ : (L.ratValue (-1 / 2)).val ≤ vfValue x₁ := by
        rw [← hle_iff_mul_half x₁, ← hmul2_val (x₁ * θ₀),
          show 2 * (x₁ * θ₀) = (x₀ + x₁ * θ₀) - (x₀ - x₁ * θ₀) by ring]
        exact (le_min hp hm).trans (vfValue_min_le_sub _ _)
      exact ⟨hx₀, hx₁⟩
    · rintro ⟨hx₀, hx₁⟩ θ hθ
      rw [heval2]
      have hθ_val : vfValue θ = (L.ratValue (1 / 2)).val := by
        simpa using vfValue_of_mem_rootsSet L (by omega) hθ
      have hx₁θ : (1 : Gamma M).val ≤ vfValue (x₁ * θ) := by
        have h1 : (L.ratValue (-1 / 2) * L.ratValue (1 / 2)).val ≤ vfValue (x₁ * θ) :=
          gamma_mul_le_vfValue_mul hx₁ hθ_val.ge
        rwa [hrat_inv, inv_mul_cancel] at h1
      exact (le_min hx₀ hx₁θ).trans (vfValue_min_le_add _ _)
  · intro x
    let x₀ := x (finProdFinEquiv (0, 0))
    let x₁ := x (finProdFinEquiv (1, 0))
    constructor
    · intro h
      have hp : (1 : Gamma M).val < vfValue (x₀ + x₁ * θ₀) := by
        simpa only [heval2] using h θ₀ hθ₀
      have hm : (1 : Gamma M).val < vfValue (x₀ - x₁ * θ₀) := by
        simpa only [heval2, mul_neg, ← sub_eq_add_neg] using h (-θ₀) hnegθ₀
      have hx₀ : (1 : Gamma M).val < vfValue x₀ := by
        rw [← hmul2_val x₀, show 2 * x₀ = (x₀ + x₁ * θ₀) + (x₀ - x₁ * θ₀) by ring]
        exact (lt_min hp hm).trans_le (vfValue_min_le_add _ _)
      have hx₁ : (L.ratValue (-1 / 2)).val < vfValue x₁ := by
        rw [← hlt_iff_mul_half x₁, ← hmul2_val (x₁ * θ₀),
          show 2 * (x₁ * θ₀) = (x₀ + x₁ * θ₀) - (x₀ - x₁ * θ₀) by ring]
        exact (lt_min hp hm).trans_le (vfValue_min_le_sub _ _)
      exact ⟨hx₀, hx₁⟩
    · rintro ⟨hx₀, hx₁⟩ θ hθ
      rw [heval2]
      have hθ_val : vfValue θ = (L.ratValue (1 / 2)).val := by
        simpa using vfValue_of_mem_rootsSet L (by omega) hθ
      have hx₁θ : (1 : Gamma M).val < vfValue (x₁ * θ) := by
        have h1 : (L.ratValue (-1 / 2) * L.ratValue (1 / 2)).val < vfValue (x₁ * θ) :=
          gamma_mul_lt_vfValue_mul hx₁ hθ_val.ge
        rwa [hrat_inv, inv_mul_cancel] at h1
      exact (lt_min hx₀ hx₁θ).trans_le (vfValue_min_le_add _ _)
  · have hγ : L.ratValue 0 = L2.ratValue 0 := by
      have h1 : L.ratValue 0 = 1 := by
        simpa only [Rat.den_zero, Rat.num_zero, pow_one, zpow_zero] using L.ratValue_spec 0
      have h2 : L2.ratValue 0 = 1 := by
        simpa only [Rat.den_zero, Rat.num_zero, pow_one, zpow_zero] using L2.ratValue_spec 0
      exact h1.trans h2.symm
    have hc_congr : ∀ {γ₁ γ₂ : Γ M} (_ : γ₁ = γ₂)
        (h₁ : Bounded.GammaNamed (L2.S.base : Set M) γ₁)
        (h₂ : Bounded.GammaNamed (L2.S.base : Set M) γ₂),
        Bounded.cD L2.hc (ModelValueGroup M) h₁ = Bounded.cD L2.hc (ModelValueGroup M) h₂ := by
      rintro _ _ rfl _ _; rfl
    have hc : Bounded.baseChange L.hc (ModelValueGroup M) hle (L.cK 0) = L2.cK 0 :=
      (Bounded.baseChange_cD L.hc (ModelValueGroup M) hle _).trans
        (hc_congr hγ _ (L2.gammaNamed_ratValue 0))
    rw [hc]
    exact L2.proposition_4_6_1.2.2.1
  · have hγ : L.ratValue 0 = L2.ratValue 0 := by
      have h1 : L.ratValue 0 = 1 := by
        simpa only [Rat.den_zero, Rat.num_zero, pow_one, zpow_zero] using L.ratValue_spec 0
      have h2 : L2.ratValue 0 = 1 := by
        simpa only [Rat.den_zero, Rat.num_zero, pow_one, zpow_zero] using L2.ratValue_spec 0
      exact h1.trans h2.symm
    have ho_congr : ∀ {γ₁ γ₂ : Γ M} (_ : γ₁ = γ₂)
        (h₁ : Bounded.GammaNamed (L2.S.base : Set M) γ₁)
        (h₂ : Bounded.GammaNamed (L2.S.base : Set M) γ₂),
        Bounded.oD L2.hc (ModelValueGroup M) h₁ = Bounded.oD L2.hc (ModelValueGroup M) h₂ := by
      rintro _ _ rfl _ _; rfl
    have ho : Bounded.baseChange L.hc (ModelValueGroup M) hle (L.oK 0) = L2.oK 0 :=
      (Bounded.baseChange_oD L.hc (ModelValueGroup M) hle _).trans
        (ho_congr hγ _ (L2.gammaNamed_ratValue 0))
    rw [ho]
    exact L2.proposition_4_6_1.1

/-! ### The remark on `RV`-coordinates after Proposition 4.13 -/

omit [CharZero (VF M)] in
/-- Auxiliary proof of `rv_sqrt_t_points`. -/
theorem rv_sqrt_t_points_aux (F : Type) [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (E2 : LaurentSetting F M) (hs : E2.t ^ 2 = E.LF.t) :
    (∀ x : VF M, x.val ∈ E.LF.S.base → rv M x ^ 2 ≠ rv M L.t) ∧
      {ξ : RV M | ξ.val.val ∈ E2.S.base ∧ ξ.val ^ 2 = rv M L.t}.ncard = 2 := by
  have htE : L.t = E.LF.t := E.t_eq.symm
  constructor
  · intro x hx hsq
    obtain ⟨a, rfl⟩ := (E.LF.base_vf x).mp hx
    by_cases ha : a = 0
    · subst ha
      rw [map_zero] at hsq
      have h0 : rv M (0 : VF M) ^ 2 = 0 := by
        change RVOperations.rvHom 0 ^ 2 = 0
        rw [map_zero, zero_pow (by decide)]
      rw [h0] at hsq
      exact (RVOperations.rv_ne_zero L.t).mpr L.t_ne_zero hsq.symm
    · have hv := congrArg Values.vrv hsq
      have hv_lhs : Values.vrv (rv M (E.LF.ι a) ^ 2) = (E.LF.vt ^ (2 * a.order)).val := by
        change RVOperations.vrvHom (rv M (E.LF.ι a) ^ 2) = _
        rw [map_pow]
        change vfValue (E.LF.ι a) ^ 2 = _
        rw [E.LF.vfValue_iota_eq a ha, ← gamma_val_pow, ← zpow_natCast, ← zpow_mul, mul_comm]
        rfl
      have hv_rhs : Values.vrv (rv M L.t) = (E.LF.vt ^ (1 : ℤ)).val := by
        rw [htE, zpow_one]
        change vfValue E.LF.t = E.LF.vt.val
        rw [LaurentSetting.vt, PaperI.Section4.vfFiniteValue, rvFiniteValue_val]
        rfl
      rw [hv_lhs, hv_rhs] at hv
      have hEq : E.LF.vt ^ (2 * a.order) = E.LF.vt ^ (1 : ℤ) := Subtype.ext hv
      have h1 : 2 * a.order = 1 :=
        (zpow_right_strictMono (one_lt_vt E.LF)).injective hEq
      omega
  · let s : VF M := E2.t
    have hs0 : s ≠ 0 := E2.t_ne_zero
    have hs_sq : s ^ 2 = L.t := hs.trans E.t_eq
    have hns_sq : (-s) ^ 2 = L.t := by rw [neg_sq]; exact hs_sq
    let ξ₁ : RV M := ⟨rv M s, fun h => hs0 ((rv_eq_zero_iff s).mp h)⟩
    let ξ₂ : RV M := ⟨rv M (-s), fun h => (neg_ne_zero.mpr hs0) ((rv_eq_zero_iff (-s)).mp h)⟩
    have hmem_base : ∀ z : VF M, z.val ∈ E2.S.base → (rv M z).val ∈ E2.S.base := fun z hz =>
      E2.S.base.fun_mem Fn.rvMap ![z.val] (fun j => by rw [Fin.eq_zero j]; exact hz)
    have hs_mem : s.val ∈ E2.S.base := (E2.base_vf s).mpr ⟨laurentT F, rfl⟩
    have hns_mem : (-s).val ∈ E2.S.base :=
      (E2.base_vf (-s)).mpr ⟨-(laurentT F), by simp [s, LaurentSetting.t]⟩
    have hξ₁_sq : ξ₁.val ^ 2 = rv M L.t := by
      change RVOperations.rvHom s ^ 2 = RVOperations.rvHom L.t
      rw [← map_pow, hs_sq]
    have hξ₂_sq : ξ₂.val ^ 2 = rv M L.t := by
      change RVOperations.rvHom (-s) ^ 2 = RVOperations.rvHom L.t
      rw [← map_pow, hns_sq]
    have hne : ξ₁ ≠ ξ₂ := by
      intro hEq
      have hrv : rv M s = rv M (-s) := congrArg Subtype.val hEq
      have hdiv : rv M (s * (-s)⁻¹) = rv M (1 : VF M) := by
        change RVOperations.rvHom (s * (-s)⁻¹) = RVOperations.rvHom 1
        rw [map_mul, map_inv₀, map_one]
        change rv M s * (rv M (-s))⁻¹ = 1
        have hrv_ne : rv M (-s) ≠ 0 := (RVOperations.rv_ne_zero (-s)).mpr (neg_ne_zero.mpr hs0)
        rw [hrv, mul_inv_cancel₀ hrv_ne]
      have hneg1 : s * (-s)⁻¹ = -1 := by field_simp [hs0]
      rw [hneg1] at hdiv
      -- `rv(-1) = rv(1)` implies `ambientValuation (-1 - 1) < 1`, contradicting `v(2) = 1`
      have hlt1 : ambientValuation ((-1 : VF M) - 1) < 1 := by
        have hres_eq : IsLocalRing.residue (Values.presentationValuation (M := M)).valuationSubring
            ⟨(-1 : VF M), by change ambientValuation (-1 : VF M) ≤ 1; simp⟩ =
          IsLocalRing.residue (Values.presentationValuation (M := M)).valuationSubring
            ⟨(1 : VF M), by change ambientValuation (1 : VF M) ≤ 1; simp⟩ := by
          apply residueRV_injective
          change CanonicalResidue.toRV Values.presentationValuation Values.presentation_compatible _ =
            CanonicalResidue.toRV Values.presentationValuation Values.presentation_compatible _
          rw [CanonicalResidue.toRV_residue, CanonicalResidue.toRV_residue,
            CanonicalResidue.reduction, CanonicalResidue.reduction,
            ite_eq_left (by simp : ambientValuation (-1 : VF M) = 1),
            ite_eq_left (by simp : ambientValuation (1 : VF M) = 1)]
          exact hdiv
        exact (CanonicalResidue.residue_eq_iff Values.presentationValuation _ _).mp hres_eq
      have h2eq : ((-1 : VF M) - 1) = -(2 : VF M) := by ring
      rw [h2eq, Valuation.map_neg] at hlt1
      have h2one : ambientValuation (2 : VF M) = 1 := by
        have hmap : L.ι (HahnSeries.C (2 : k)) = (2 : VF M) := by
          rw [map_ofNat, map_ofNat]
        rw [← hmap]
        exact L.ambientValuation_const (by norm_num)
      rw [h2one] at hlt1
      exact lt_irrefl 1 hlt1
    have hset : {ξ : RV M | ξ.val.val ∈ E2.S.base ∧ ξ.val ^ 2 = rv M L.t} = {ξ₁, ξ₂} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hsq⟩
        obtain ⟨y, hy⟩ := rv_surjective ξ.val
        have hy0 : y ≠ 0 := fun h => ξ.property (hy.symm.trans (h ▸ rv_zero))
        let u : VF M := y / s
        have hu_rv_sq : rv M (u ^ 2) = rv M (1 : VF M) := by
          change RVOperations.rvHom ((y / s) ^ 2) = RVOperations.rvHom 1
          rw [map_pow, map_div₀, map_one, div_pow]
          change rv M y ^ 2 / rv M s ^ 2 = 1
          have hrvt_ne : rv M L.t ≠ 0 := (RVOperations.rv_ne_zero L.t).mpr L.t_ne_zero
          rw [hy, hsq, hξ₁_sq, div_self hrvt_ne]
        have hu_val1 : ambientValuation u = 1 := by
          have h1 : ambientValuation (u ^ 2) = 1 := by
            have hv := congrArg Values.vrv hu_rv_sq
            have hvf : Values.vfValueHom (u ^ 2) = Values.vfValueHom (1 : VF M) := hv
            have hle1 : ambientValuation (u ^ 2) ≤ 1 := by
              rw [← map_one (ambientValuation (M := M))]
              exact (Values.presentation_compatible (u ^ 2) 1).mp
                ((Values.vf_pred_iff_gamma_le _ _).mpr hvf.ge)
            have hge1 : 1 ≤ ambientValuation (u ^ 2) := by
              rw [← map_one (ambientValuation (M := M))]
              exact (Values.presentation_compatible 1 (u ^ 2)).mp
                ((Values.vf_pred_iff_gamma_le _ _).mpr hvf.le)
            exact le_antisymm hle1 hge1
          rw [map_pow] at h1
          rcases lt_trichotomy (ambientValuation u) 1 with hlt | heq | hgt
          · have : ambientValuation u ^ 2 < 1 := by
              calc
                ambientValuation u ^ 2 = ambientValuation u * ambientValuation u := sq _
                _ ≤ ambientValuation u * 1 := mul_le_mul_of_nonneg_left hlt.le zero_le
                _ = ambientValuation u := mul_one _
                _ < 1 := hlt
            exact absurd h1 this.ne
          · exact heq
          · have : 1 < ambientValuation u ^ 2 := by
              rw [sq]; exact one_lt_mul_of_lt_of_le hgt hgt.le
            exact absurd h1 this.ne'
        have hu2_val1 : ambientValuation (u ^ 2) = 1 := by rw [map_pow, hu_val1, one_pow]
        let O := (Values.presentationValuation (M := M)).valuationSubring
        have hres_sq : IsLocalRing.residue O ⟨u ^ 2, by change ambientValuation (u ^ 2) ≤ 1; rw [hu2_val1]⟩ =
            IsLocalRing.residue O ⟨1, by change ambientValuation (1 : VF M) ≤ 1; simp⟩ := by
          apply residueRV_injective
          change CanonicalResidue.toRV Values.presentationValuation Values.presentation_compatible _ =
            CanonicalResidue.toRV Values.presentationValuation Values.presentation_compatible _
          rw [CanonicalResidue.toRV_residue, CanonicalResidue.toRV_residue,
            CanonicalResidue.reduction, CanonicalResidue.reduction,
            ite_eq_left hu2_val1, ite_eq_left (by simp : ambientValuation (1 : VF M) = 1)]
          exact hu_rv_sq
        let ru : Res M := IsLocalRing.residue O ⟨u, by change ambientValuation u ≤ 1; rw [hu_val1]⟩
        have hru_sq : ru ^ 2 = 1 := by
          have hsq' : (⟨u, by change ambientValuation u ≤ 1; rw [hu_val1]⟩ : O) ^ 2 =
              ⟨u ^ 2, by change ambientValuation (u ^ 2) ≤ 1; rw [hu2_val1]⟩ := Subtype.ext rfl
          rw [← map_pow, hsq', hres_sq]
          exact map_one _
        have hru_cases : ru = 1 ∨ ru = -1 := sq_eq_one_iff.mp hru_sq
        rcases hru_cases with hru1 | hru_neg1
        · left
          apply Subtype.ext
          rw [← hy]
          have hrv_u : rv M u = rv M (1 : VF M) := by
            have h := congrArg (CanonicalResidue.toRV Values.presentationValuation
              Values.presentation_compatible) hru1
            rw [CanonicalResidue.toRV_residue, CanonicalResidue.reduction, ite_eq_left hu_val1] at h
            have h1 : CanonicalResidue.toRV Values.presentationValuation
                Values.presentation_compatible (1 : Res M) = rv M (1 : VF M) := by
              have hm1 : (1 : Res M) = IsLocalRing.residue O ⟨1, by change ambientValuation (1 : VF M) ≤ 1; simp⟩ :=
                (map_one _).symm
              rw [hm1, CanonicalResidue.toRV_residue, CanonicalResidue.reduction,
                ite_eq_left (by simp : ambientValuation (1 : VF M) = 1)]
              rfl
            exact h.trans h1
          have hy_eq : y = u * s := by simp [u, hs0]
          change RVOperations.rvHom y = RVOperations.rvHom s
          rw [hy_eq, map_mul]
          change rv M u * rv M s = rv M s
          rw [hrv_u]
          change RVOperations.rvHom 1 * rv M s = rv M s
          rw [map_one, one_mul]
        · right
          apply Subtype.ext
          rw [← hy]
          have hrv_u : rv M u = rv M (-1 : VF M) := by
            have h := congrArg (CanonicalResidue.toRV Values.presentationValuation
              Values.presentation_compatible) hru_neg1
            rw [CanonicalResidue.toRV_residue, CanonicalResidue.reduction, ite_eq_left hu_val1] at h
            have hm1 : (-1 : Res M) = IsLocalRing.residue O
                ⟨-1, (Valuation.mem_valuationSubring_iff _ _).mpr (by simp)⟩ := by
              have hneg : (⟨-1, (Valuation.mem_valuationSubring_iff _ _).mpr (by simp)⟩ : O) = -1 := rfl
              rw [hneg, map_neg, map_one]
            have h1 : CanonicalResidue.toRV Values.presentationValuation
                Values.presentation_compatible (-1 : Res M) = rv M (-1 : VF M) := by
              rw [hm1, CanonicalResidue.toRV_residue, CanonicalResidue.reduction,
                ite_eq_left (by simp : ambientValuation (-1 : VF M) = 1)]
              rfl
            exact h.trans h1
          have hy_eq : y = u * s := by simp [u, hs0]
          change RVOperations.rvHom y = RVOperations.rvHom (-s)
          rw [hy_eq, map_mul]
          change rv M u * rv M s = rv M (-s)
          rw [hrv_u]
          change RVOperations.rvHom (-1) * RVOperations.rvHom s = RVOperations.rvHom (-s)
          rw [← map_mul, neg_one_mul]
      · rintro (rfl | rfl)
        · exact ⟨hmem_base s hs_mem, hξ₁_sq⟩
        · exact ⟨hmem_base (-s) hns_mem, hξ₂_sq⟩
    rw [hset, Set.ncard_pair hne]

/-! ### Twisting a `LaurentSetting` by an automorphism of `k` -/

/-- Twisting a `LaurentSetting k M` by an automorphism `σ : k ≃+* k` (with an extension `σ'` to
`AlgebraicClosure k`) produces another `LaurentSetting k M` with the exact same base `S` and
uniformizer `t`, but with `residueHom` composed with `σ`. This shows that `Le.residueHom = L.residueHom`
does not follow from `Le.t ^ e = L.t` and `L.S.base ≤ Le.S.base`. -/
def twistSetting (L : LaurentSetting k M) (σ : k ≃+* k)
    (σ' : AlgebraicClosure k ≃+* AlgebraicClosure k)
    (hσ : ∀ c : k, σ' (algebraMap k (AlgebraicClosure k) c) = algebraMap k (AlgebraicClosure k) (σ c)) :
    LaurentSetting k M :=
  let mapσ : LaurentSeries k ≃+* LaurentSeries k :=
    { CoefficientLoci.mapLaurentCoeffs σ.toRingHom with
      invFun := CoefficientLoci.mapLaurentCoeffs σ.symm.toRingHom
      left_inv := fun a => by ext n; exact σ.symm_apply_apply (a.coeff n)
      right_inv := fun a => by ext n; exact σ.apply_symm_apply (a.coeff n) }
  let mapσ' : LaurentSeries (AlgebraicClosure k) ≃+* LaurentSeries (AlgebraicClosure k) :=
    { CoefficientLoci.mapLaurentCoeffs σ'.toRingHom with
      invFun := CoefficientLoci.mapLaurentCoeffs σ'.symm.toRingHom
      left_inv := fun a => by ext n; exact σ'.symm_apply_apply (a.coeff n)
      right_inv := fun a => by ext n; exact σ'.apply_symm_apply (a.coeff n) }
  have hord : ∀ a : LaurentSeries k, (mapσ a).order = a.order := fun a => by
    by_cases ha : a = 0
    · subst ha; simp [map_zero]
    · apply le_antisymm
      · exact HahnSeries.order_le_of_coeff_ne_zero (by
          change σ (a.coeff a.order) ≠ 0
          exact (map_ne_zero σ).mpr (HahnSeries.coeff_order_eq_zero.not.mpr ha))
      · have hne : mapσ a ≠ 0 := (map_ne_zero mapσ).mpr ha
        have hc : σ (a.coeff (mapσ a).order) ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hne
        exact HahnSeries.order_le_of_coeff_ne_zero (fun h => hc (by rw [h, map_zero]))
  have hord' : ∀ a : LaurentSeries (AlgebraicClosure k), (mapσ' a).order = a.order := fun a => by
    by_cases ha : a = 0
    · subst ha; simp [map_zero]
    · apply le_antisymm
      · exact HahnSeries.order_le_of_coeff_ne_zero (by
          change σ' (a.coeff a.order) ≠ 0
          exact (map_ne_zero σ').mpr (HahnSeries.coeff_order_eq_zero.not.mpr ha))
      · have hne : mapσ' a ≠ 0 := (map_ne_zero mapσ').mpr ha
        have hc : σ' (a.coeff (mapσ' a).order) ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hne
        exact HahnSeries.order_le_of_coeff_ne_zero (fun h => hc (by rw [h, map_zero]))
  have htσ : mapσ (laurentT k) = laurentT k := by
    ext n; simp [mapσ, CoefficientLoci.mapLaurentCoeffs, laurentT, HahnSeries.coeff_single]
  have htσ' : mapσ' (laurentT (AlgebraicClosure k)) = laurentT (AlgebraicClosure k) := by
    ext n; simp [mapσ', CoefficientLoci.mapLaurentCoeffs, laurentT, HahnSeries.coeff_single]
  { hc := L.hc
    S := L.S
    henselian := L.henselian
    ι := L.ι.comp mapσ.toRingHom
    base_vf := fun x => (L.base_vf x).trans ⟨fun ⟨a, ha⟩ => ⟨mapσ.symm a, by simp [ha]⟩,
      fun ⟨a, ha⟩ => ⟨mapσ a, ha⟩⟩
    val_ι := fun a ha => by
      change ambientValuation (L.ι (mapσ a)) = ambientValuation (L.ι (mapσ (laurentT k))) ^ a.order
      rw [htσ, L.val_ι (mapσ a) ((map_ne_zero mapσ).mpr ha), hord]
    S' := L.S'
    henselian' := L.henselian'
    ι' := L.ι'.comp mapσ'.toRingHom
    ext := fun a => by
      have hcomm : mapσ' (a.map (algebraMap k (AlgebraicClosure k))) =
          (mapσ a).map (algebraMap k (AlgebraicClosure k)) := by
        ext n
        exact hσ (a.coeff n)
      change L.ι' (mapσ' (a.map (algebraMap k (AlgebraicClosure k)))) = L.ι (mapσ a)
      rw [hcomm, L.ext]
    base'_vf := fun x => (L.base'_vf x).trans ⟨fun ⟨a, ha⟩ => ⟨mapσ'.symm a, by simp [ha]⟩,
      fun ⟨a, ha⟩ => ⟨mapσ' a, ha⟩⟩
    val_ι' := fun a ha => by
      change ambientValuation (L.ι' (mapσ' a)) =
        ambientValuation (L.ι' (mapσ' (laurentT (AlgebraicClosure k)))) ^ a.order
      rw [htσ', L.val_ι' (mapσ' a) ((map_ne_zero mapσ').mpr ha), hord'] }

omit [CharZero (VF M)] in
/-- Twisting a `LaurentSetting` preserves its underlying paper-I base `S`. -/
theorem twistSetting_S (L : LaurentSetting k M) (σ : k ≃+* k)
    (σ' : AlgebraicClosure k ≃+* AlgebraicClosure k)
    (hσ : ∀ c : k, σ' (algebraMap k (AlgebraicClosure k) c) = algebraMap k (AlgebraicClosure k) (σ c)) :
    (twistSetting L σ σ' hσ).S = L.S := rfl

omit [CharZero (VF M)] in
/-- Twisting a `LaurentSetting` preserves its uniformizer `t`. -/
theorem twistSetting_t (L : LaurentSetting k M) (σ : k ≃+* k)
    (σ' : AlgebraicClosure k ≃+* AlgebraicClosure k)
    (hσ : ∀ c : k, σ' (algebraMap k (AlgebraicClosure k) c) = algebraMap k (AlgebraicClosure k) (σ c)) :
    (twistSetting L σ σ' hσ).t = L.t := by
  change L.ι (CoefficientLoci.mapLaurentCoeffs σ.toRingHom (laurentT k)) = L.ι (laurentT k)
  congr 1
  ext n
  simp [CoefficientLoci.mapLaurentCoeffs, laurentT, HahnSeries.coeff_single]

omit [CharZero (VF M)] in
/-- Twisting a `LaurentSetting` by `σ : k ≃+* k` composes `residueHom` with `σ`. -/
theorem twistSetting_residueHom (L : LaurentSetting k M) (σ : k ≃+* k)
    (σ' : AlgebraicClosure k ≃+* AlgebraicClosure k)
    (hσ : ∀ c : k, σ' (algebraMap k (AlgebraicClosure k) c) = algebraMap k (AlgebraicClosure k) (σ c)) :
    (twistSetting L σ σ' hσ).residueHom = L.residueHom.comp σ.toRingHom := by
  ext c
  let O := (Values.presentationValuation (M := M)).valuationSubring
  change IsLocalRing.residue O ⟨L.ι (CoefficientLoci.mapLaurentCoeffs σ.toRingHom (HahnSeries.C c)), _⟩ =
    IsLocalRing.residue O ⟨L.ι (HahnSeries.C (σ c)), _⟩
  apply congrArg (IsLocalRing.residue O)
  apply Subtype.ext
  apply congrArg L.ι
  ext n
  simp only [CoefficientLoci.mapLaurentCoeffs, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hn : n = 0 <;> simp [hn]

end RamifiedAux

end SpecializingHK.PaperIII.Section4
