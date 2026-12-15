import SpecializingHK.PaperIII.Section4.EvZAux1

/-!
# Auxiliary lemmas for `Section4.EvZ` (Part 2)

This file develops the value-group definability, rationality, finiteness, and basic ring-axiom
infrastructure for `ev^ℤ`:

1. **Value-group definability over `K`**: lifting `DefinableOverBase L.baseRVAux` to
   `L.S.toGammaGroundContext.base`; equivalence with `GammaStable.codeSet`; definability of
   `L.ratValueAux w` over `K`; rationality (`∈ Set.range L.ratValueAux`) and individual
   definability of elements of finite `K`-definable subsets of `Γ`; finiteness of
   `{n : ℤ | v(t)^n ∈ S}` for bounded `K`-definable `S ⊆ Γ` (via Fact I.2.14(2), without any
   Archimedean assumption).
2. **Chart weight definability and finiteness**: `VolumeDefinable` for `a.correctedWeight`,
   the bridge to `mixedGammaTupleDefinable`, definability of fixed-valuation slices `chartSlice`,
   finiteness and rationality of `a.correctedWeight` on each slice (via Fact I.2.14(1)), and
   finiteness of the valuation patterns occurring in a bounded chart.
3. **Parameterized realization `evSetGen` / `evZGen`**: parameterized by `strict : Bool`, where
   `strict = false` matches `LaurentSetting.evSet` in `EvZ.lean` and `strict = true` additionally
   enforces `∀ i, γ i = ⊤ → x i = 0`. We prove `ResDef`, finiteness (`evZGen_finite`), and the
   four invariant laws `empty`, `unit`, `scissor`, and `product` uniformly for both values of
   `strict`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section4 DiamondIntegral.Section4.RVMeasuredCharts
open DiamondIntegral.Section4.RVBoundedCharts DiamondIntegral.Section4.FiniteTupleBlocks
open SpecializingHK.PaperI.Section2

namespace SpecializingHK.PaperIII.Section4

namespace LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-- Auxiliary alias for the parameter base `K` without `Γ`-names (definitionally equal to
`LaurentSetting.baseRV`). -/
abbrev baseRVAux : Base (M := M) := ⟨(L.S.base : Set M), ∅⟩

/-! ### Part 1: Value-group definability, rationality, and boundedness -/

/-- Lifting `DefinableOverBase` from `⟨K, ∅⟩` to `L.S.toGammaGroundContext.base`. -/
theorem definableOverBase_to_gammaGround {n : ℕ} {sn : Fin n → SortTag} {U : Set (Fin n → M)}
    (hU : DefinableOverBase L.baseRVAux sn U) :
    DefinableOverBase L.S.toGammaGroundContext.base sn U := by
  obtain ⟨m, γ, hγ, hdef⟩ := hU
  exact ⟨m, γ, fun i => False.elim (hγ i), hdef⟩

/-- Identification of the 1-variable `GammaStable.codeSet` with `Values.gammaPullback`. -/
theorem codeSet_unary_eq (S : Set (Γ M)) :
    DiamondIntegral.Section2.GammaStable.codeSet {z : Fin 1 → Γ M | z 0 ∈ S} =
      {z : Fin 1 → M | z 0 ∈ Values.gammaPullback S} := by
  ext z
  constructor
  · rintro ⟨hz, hm⟩
    exact (gammaPullback_mem_codeValue_iff S (z 0) (hz 0)).mpr hm
  · intro hm
    have hz0 : NonzeroRV (z 0) := ⟨hm.choose, hm.choose_spec.choose⟩
    refine ⟨fun i => by fin_cases i; exact hz0, ?_⟩
    exact (gammaPullback_mem_codeValue_iff S (z 0) hz0).mp hm

/-- A `GammaDefinableOverBase L.baseRVAux` set has `K`-definable `GammaStable.codeSet`. -/
theorem gammaDefinableOverBase_codeSet {S : Set (Γ M)}
    (hS : GammaDefinableOverBase L.baseRVAux S) :
    (L.S.base : Set M).Definable LRV
      (DiamondIntegral.Section2.GammaStable.codeSet {z : Fin 1 → Γ M | z 0 ∈ S}) := by
  rw [codeSet_unary_eq]
  have hdef := definableOver_of_baseRV _ hS
  have hraw := ((definableOver_iff_normalized_raw (L.S.base : Set M) (fun _ : Fin 1 => .rv) _).mp hdef).1
  rwa [SpecialTransformations.Section8.normalize_eq_of_isCanonical L.hc] at hraw

/-- Conversely, `K`-definability of `GammaStable.codeSet` yields `GammaDefinableOverBase L.baseRVAux`. -/
theorem gammaDefinableOverBase_of_codeSet {S : Set (Γ M)}
    (hS : (L.S.base : Set M).Definable LRV
      (DiamondIntegral.Section2.GammaStable.codeSet {z : Fin 1 → Γ M | z 0 ∈ S})) :
    GammaDefinableOverBase L.baseRVAux S := by
  apply real_definableOverBase L.baseRVAux (fun _ : Fin 1 => .rv)
  apply (definableOver_iff_normalized_raw (L.S.base : Set M) (fun _ : Fin 1 => .rv) _).mpr
  rw [← codeSet_unary_eq]
  refine ⟨?_, fun z hz i => (hz.1 i).1⟩
  rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical L.hc]
  exact hS

/-- Every rational value `L.ratValueAux w` is definable over `K` (`GammaDefinableClosureAtBase`). -/
theorem ratValueAux_definable_base (w : ℚ) :
    GammaDefinableClosureAtBase L.baseRVAux (L.ratValueAux w) := by
  apply L.gammaDefinableOverBase_of_codeSet
  apply PaperI.Section2.definable_of_halfspaceBoolean L.S.base
  have h1 : L.vt ^ w.num ∈ valueGroup (L.S.base : Set M) := by
    rw [L.setup_valueGroup]; exact ⟨w.num, rfl⟩
  have h2 : L.vt ^ (-w.num) ∈ valueGroup (L.S.base : Set M) := by
    rw [L.setup_valueGroup]; exact ⟨-w.num, rfl⟩
  have hhb : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean (valueGroup (L.S.base : Set M))
      ({z : Fin 1 → Γ M | (∏ i : Fin 1, z i ^ (w.den : ℤ)) ≤ L.vt ^ w.num} ∩
       {z : Fin 1 → Γ M | (∏ i : Fin 1, z i ^ (-(w.den : ℤ))) ≤ L.vt ^ (-w.num)}) :=
    .inter (.halfspace (fun _ => (w.den : ℤ)) (L.vt ^ w.num) h1)
      (.halfspace (fun _ => (-(w.den : ℤ))) (L.vt ^ (-w.num)) h2)
  convert hhb using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_inter_iff, Fin.prod_univ_one]
  rw [L.ratValueAux_eq_iff w (z 0), le_antisymm_iff]
  constructor
  · rintro ⟨hle, hge⟩
    refine ⟨by rwa [zpow_natCast], ?_⟩
    rw [zpow_neg, zpow_natCast, zpow_neg, inv_le_inv_iff]
    exact hge
  · rintro ⟨hle, hge⟩
    rw [zpow_natCast] at hle
    rw [zpow_neg, zpow_natCast, zpow_neg, inv_le_inv_iff] at hge
    exact ⟨hle, hge⟩

/-- Every element of a finite `K`-definable subset `S ⊆ Γ` is individually `K`-definable. -/
theorem gammaDefinableClosure_of_finite_definable {S : Set (Γ M)}
    (hS : GammaDefinableOverBase L.baseRVAux S) (hfin : S.Finite) :
    ∀ δ ∈ S, GammaDefinableClosureAtBase L.baseRVAux δ := by
  classical
  have hcard : ∀ n : ℕ, ∀ T : Set (Γ M), GammaDefinableOverBase L.baseRVAux T →
      (hT : T.Finite) → hT.toFinset.card = n →
      ∀ δ ∈ T, GammaDefinableClosureAtBase L.baseRVAux δ := by
    intro n
    induction n with
    | zero =>
      intro T _ hT hcard δ hδ
      have hmem : δ ∈ hT.toFinset := hT.mem_toFinset.mpr hδ
      rw [Finset.card_eq_zero.mp hcard] at hmem
      exact (Finset.notMem_empty δ hmem).elim
    | succ m ih =>
      intro T hT hTfin hcard δ hδ
      have hne : hTfin.toFinset.Nonempty := Finset.card_pos.mp (by omega)
      let s₀ : Γ M := hTfin.toFinset.min' hne
      have hs₀_mem : s₀ ∈ T := hTfin.mem_toFinset.mp (Finset.min'_mem _ hne)
      have hs₀_min : ∀ x ∈ T, s₀ ≤ x := fun x hx =>
        Finset.min'_le _ x (hTfin.mem_toFinset.mpr hx)
      -- Define `{s₀}` via the `Γ`-order formula expressing "minimum element of `T`".
      let φ : DiamondIntegral.Section4.GammaOrderLogic.Formula Unit 1 :=
        .and (.unary () 0) (.not (.ex (.and (.unary () 0) (.lt 0 1))))
      have hφ := DiamondIntegral.Section4.GammaOrderLogic.formula_definable_base
        L.baseRVAux (fun _ : Unit => T) (fun _ => hT) φ
      have hφ_eq : {z : Fin 1 → Γ M | φ.Realize (fun _ : Unit => T) z} =
          {z : Fin 1 → Γ M | z 0 ∈ ({s₀} : Set (Γ M))} := by
        ext z
        change (z 0 ∈ T ∧ ¬ ∃ x : Γ M, x ∈ T ∧ x < z 0) ↔ z 0 = s₀
        constructor
        · rintro ⟨hzT, hmin⟩
          apply le_antisymm
          · by_contra hgt
            exact hmin ⟨s₀, hs₀_mem, lt_of_not_ge hgt⟩
          · exact hs₀_min (z 0) hzT
        · intro hz
          rw [hz]
          refine ⟨hs₀_mem, ?_⟩
          rintro ⟨x, hxT, hxlt⟩
          exact not_lt_of_ge (hs₀_min x hxT) hxlt
      rw [hφ_eq] at hφ
      have hs₀_def : GammaDefinableClosureAtBase L.baseRVAux s₀ :=
        (DiamondIntegral.Section4.GammaOrderLogic.unary_definable_iff L.baseRVAux {s₀}).mp hφ
      by_cases hδs : δ = s₀
      · rwa [hδs]
      · let T' : Set (Γ M) := T ∩ ({s₀} : Set (Γ M))ᶜ
        have hT'_def : GammaDefinableOverBase L.baseRVAux T' := by
          have hc := DiamondIntegral.Section4.GammaOrderLogic.complement_definable_base
            L.baseRVAux {s₀} hs₀_def
          have hint := hT.inter hc
          change DefinableOverBase L.baseRVAux (fun _ : Fin 1 => .rv)
            {z : Fin 1 → M | z 0 ∈ Values.gammaPullback T'}
          convert hint using 1
          ext z
          simp only [T', Set.mem_ofPred_eq, Set.mem_inter_iff]
          constructor
          · rintro ⟨hr, h0, h1, h2⟩
            exact ⟨⟨hr, h0, h1⟩, ⟨hr, h0, h2⟩⟩
          · rintro ⟨⟨hr, h0, h1⟩, ⟨_, _, h2⟩⟩
            exact ⟨hr, h0, h1, h2⟩
        have hT'_fin : T'.Finite := hTfin.subset Set.inter_subset_left
        have hT'_fs : hT'_fin.toFinset = hTfin.toFinset.erase s₀ := by
          ext x
          simp only [Set.Finite.mem_toFinset, Finset.mem_erase, T', Set.mem_inter_iff,
            Set.mem_compl_iff, Set.mem_singleton_iff, and_comm]
        have hT'_card : hT'_fin.toFinset.card = m := by
          rw [hT'_fs, Finset.card_erase_of_mem (hTfin.mem_toFinset.mpr hs₀_mem), hcard]
          omega
        exact ih T' hT'_def hT'_fin hT'_card δ ⟨hδ, hδs⟩
  exact hcard hfin.toFinset.card S hS hfin rfl

/-- Every element of a finite `K`-definable subset `S ⊆ Γ` is a rational value `L.ratValueAux w`. -/
theorem mem_range_ratValueAux_of_finite_definable {S : Set (Γ M)}
    (hS : GammaDefinableOverBase L.baseRVAux S) (hfin : S.Finite) :
    ∀ δ ∈ S, δ ∈ Set.range L.ratValueAux := by
  intro δ hδ
  have hdef := L.gammaDefinableClosure_of_finite_definable hS hfin δ hδ
  have hcode := L.gammaDefinableOverBase_codeSet hdef
  have hsing : ({z : Fin 1 → Γ M | z 0 ∈ ({δ} : Set (Γ M))} : Set (Fin 1 → Γ M)) = {fun _ => δ} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => funext fun i => by fin_cases i; exact h, fun h => congrFun h 0⟩
  rw [hsing] at hcode
  exact (L.mem_range_ratValueAux_iff δ).mpr
    (PaperI.Section2.mem_divisibleHull_of_definable L.hc L.S L.S.base δ hcode)

/-- A 1-variable `HalfspaceBoolean` set over `Subgroup.zpowers L.vt` is eventually constant
above `L.vt ^ N` and below `L.vt ^ (-N)` for some `N : ℕ`. -/
private theorem halfspaceBoolean_zpowers_eventually_const
    {Y : Set (Fin 1 → Γ M)}
    (hY : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean (Subgroup.zpowers L.vt : Set (Γ M)) Y) :
    ∃ N : ℕ,
      (∀ z₁ z₂ : Fin 1 → Γ M, L.vt ^ (N : ℤ) < z₁ 0 → L.vt ^ (N : ℤ) < z₂ 0 → (z₁ ∈ Y ↔ z₂ ∈ Y)) ∧
      (∀ z₁ z₂ : Fin 1 → Γ M, z₁ 0 < L.vt ^ (-(N : ℤ)) → z₂ 0 < L.vt ^ (-(N : ℤ)) → (z₁ ∈ Y ↔ z₂ ∈ Y)) := by
  induction hY with
  | halfspace m δ hδ =>
    obtain ⟨r, rfl⟩ := hδ
    let N : ℕ := r.natAbs + 1
    have hN_pos : (0 : ℤ) < (N : ℤ) := by omega
    have hr_lt : r < (N : ℤ) := by omega
    have hneg_r_lt : -r < (N : ℤ) := by omega
    have hnegN_lt_r : -(N : ℤ) < r := by omega
    have hnegN_lt_negr : -(N : ℤ) < -r := by omega
    have h1_lt_N : (1 : Γ M) < L.vt ^ (N : ℤ) := by
      simpa only [zpow_zero] using L.vt_zpow_strictMono hN_pos
    have hnegN_lt_1 : L.vt ^ (-(N : ℤ)) < 1 := by
      simpa only [zpow_zero] using L.vt_zpow_strictMono (show (-(N : ℤ)) < 0 by omega)
    have hpow_ge {x : Γ M} (hx : 1 < x) : ∀ a : ℕ, 0 < a → x ≤ x ^ a := by
      intro a ha
      cases a with
      | zero => omega
      | succ n =>
        rw [pow_succ']
        have h1le : (1 : Γ M) ≤ x ^ n := by
          simpa only [one_pow] using pow_le_pow_left' hx.le n
        simpa only [mul_one] using mul_le_mul_right h1le x
    have hpow_le {x : Γ M} (hx : x < 1) : ∀ a : ℕ, 0 < a → x ^ a ≤ x := by
      intro a ha
      cases a with
      | zero => omega
      | succ n =>
        rw [pow_succ']
        have hle1 : x ^ n ≤ 1 := by
          simpa only [one_pow] using pow_le_pow_left' hx.le n
        simpa only [mul_one] using mul_le_mul_right hle1 x
    refine ⟨N, ?_, ?_⟩
    · intro z₁ z₂ hz₁ hz₂
      simp only [Set.mem_ofPred_eq, Fin.prod_univ_one]
      cases hm : m 0 with
      | ofNat a =>
        by_cases ha : a = 0
        · simp [ha]
        · have hnot (z : Fin 1 → Γ M) (hz : L.vt ^ (N : ℤ) < z 0) : ¬ (z 0 ^ (a : ℤ) ≤ L.vt ^ r) := by
            rw [zpow_natCast]
            apply not_le_of_gt
            calc L.vt ^ r < L.vt ^ (N : ℤ) := L.vt_zpow_strictMono hr_lt
              _ < z 0 := hz
              _ ≤ z 0 ^ a := hpow_ge (h1_lt_N.trans hz) a (Nat.pos_of_ne_zero ha)
          simp only [Int.ofNat_eq_natCast, hnot z₁ hz₁, hnot z₂ hz₂]
      | negSucc a =>
        have hholds (z : Fin 1 → Γ M) (hz : L.vt ^ (N : ℤ) < z 0) : z 0 ^ Int.negSucc a ≤ L.vt ^ r := by
          rw [zpow_negSucc, ← inv_inv (L.vt ^ r), inv_le_inv_iff, ← zpow_neg]
          calc L.vt ^ (-r) ≤ L.vt ^ (N : ℤ) := (L.vt_zpow_strictMono hneg_r_lt).le
            _ ≤ z 0 := hz.le
            _ ≤ z 0 ^ (a + 1) := hpow_ge (h1_lt_N.trans hz) (a + 1) (Nat.succ_pos a)
        simp only [hholds z₁ hz₁, hholds z₂ hz₂]
    · intro z₁ z₂ hz₁ hz₂
      simp only [Set.mem_ofPred_eq, Fin.prod_univ_one]
      cases hm : m 0 with
      | ofNat a =>
        by_cases ha : a = 0
        · simp [ha]
        · have hholds (z : Fin 1 → Γ M) (hz : z 0 < L.vt ^ (-(N : ℤ))) : z 0 ^ (a : ℤ) ≤ L.vt ^ r := by
            rw [zpow_natCast]
            calc z 0 ^ a ≤ z 0 := hpow_le (hz.trans hnegN_lt_1) a (Nat.pos_of_ne_zero ha)
              _ ≤ L.vt ^ (-(N : ℤ)) := hz.le
              _ ≤ L.vt ^ r := (L.vt_zpow_strictMono hnegN_lt_r).le
          simp only [Int.ofNat_eq_natCast, hholds z₁ hz₁, hholds z₂ hz₂]
      | negSucc a =>
        have hnot (z : Fin 1 → Γ M) (hz : z 0 < L.vt ^ (-(N : ℤ))) : ¬ (z 0 ^ Int.negSucc a ≤ L.vt ^ r) := by
          rw [zpow_negSucc, ← inv_inv (L.vt ^ r), inv_le_inv_iff, ← zpow_neg]
          apply not_le_of_gt
          calc z 0 ^ (a + 1) ≤ z 0 := hpow_le (hz.trans hnegN_lt_1) (a + 1) (Nat.succ_pos a)
            _ < L.vt ^ (-(N : ℤ)) := hz
            _ < L.vt ^ (-r) := L.vt_zpow_strictMono hnegN_lt_negr
        simp only [hnot z₁ hz₁, hnot z₂ hz₂]
  | compl _ ih =>
    obtain ⟨N, hhi, hlo⟩ := ih
    exact ⟨N, fun z₁ z₂ h1 h2 => not_congr (hhi z₁ z₂ h1 h2),
      fun z₁ z₂ h1 h2 => not_congr (hlo z₁ z₂ h1 h2)⟩
  | inter _ _ ih₁ ih₂ =>
    obtain ⟨N₁, hhi₁, hlo₁⟩ := ih₁
    obtain ⟨N₂, hhi₂, hlo₂⟩ := ih₂
    refine ⟨max N₁ N₂, fun z₁ z₂ h1 h2 => ?_, fun z₁ z₂ h1 h2 => ?_⟩
    · have hle1 : L.vt ^ (N₁ : ℤ) ≤ L.vt ^ ((max N₁ N₂ : ℕ) : ℤ) :=
        L.vt_zpow_strictMono.monotone (by exact_mod_cast le_max_left N₁ N₂)
      have hle2 : L.vt ^ (N₂ : ℤ) ≤ L.vt ^ ((max N₁ N₂ : ℕ) : ℤ) :=
        L.vt_zpow_strictMono.monotone (by exact_mod_cast le_max_right N₁ N₂)
      exact and_congr (hhi₁ z₁ z₂ (hle1.trans_lt h1) (hle1.trans_lt h2))
        (hhi₂ z₁ z₂ (hle2.trans_lt h1) (hle2.trans_lt h2))
    · have hge1 : L.vt ^ (-((max N₁ N₂ : ℕ) : ℤ)) ≤ L.vt ^ (-(N₁ : ℤ)) :=
        L.vt_zpow_strictMono.monotone (by
          have : (N₁ : ℤ) ≤ ((max N₁ N₂ : ℕ) : ℤ) := by exact_mod_cast le_max_left N₁ N₂
          omega)
      have hge2 : L.vt ^ (-((max N₁ N₂ : ℕ) : ℤ)) ≤ L.vt ^ (-(N₂ : ℤ)) :=
        L.vt_zpow_strictMono.monotone (by
          have : (N₂ : ℤ) ≤ ((max N₁ N₂ : ℕ) : ℤ) := by exact_mod_cast le_max_right N₁ N₂
          omega)
      exact and_congr (hlo₁ z₁ z₂ (h1.trans_le hge1) (h2.trans_le hge1))
        (hlo₂ z₁ z₂ (h1.trans_le hge2) (h2.trans_le hge2))
  | univ =>
    exact ⟨0, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

/-- A bounded `K`-definable subset `S ⊆ Γ` meets `ℤ · v(t)` in only finitely many exponents. -/
theorem bounded_halfspace_zpow_finite {S : Set (Γ M)}
    (hS : GammaDefinableOverBase L.baseRVAux S)
    (hbdd : ∃ β : Γ M, ∀ δ ∈ S, β⁻¹ ≤ δ ∧ δ ≤ β) :
    {n : ℤ | L.vt ^ n ∈ S}.Finite := by
  have hcode := L.gammaDefinableOverBase_codeSet hS
  have hhb := PaperI.Section2.halfspaceBoolean_of_definable L.hc L.S L.S.base
    {z : Fin 1 → Γ M | z 0 ∈ S} hcode
  rw [L.setup_valueGroup] at hhb
  obtain ⟨N, hhi, hlo⟩ := L.halfspaceBoolean_zpowers_eventually_const hhb
  obtain ⟨β, hβ⟩ := hbdd
  let z_hi : Γ M := max β (L.vt ^ (N : ℤ)) * L.vt
  have hzhi_gt_N : L.vt ^ (N : ℤ) < z_hi :=
    (le_max_right β (L.vt ^ (N : ℤ))).trans_lt (lt_mul_of_one_lt_right' _ L.one_lt_vt)
  have hzhi_gt_β : β < z_hi :=
    (le_max_left β (L.vt ^ (N : ℤ))).trans_lt (lt_mul_of_one_lt_right' _ L.one_lt_vt)
  have hzhi_not : z_hi ∉ S := fun h => not_lt_of_ge (hβ z_hi h).2 hzhi_gt_β
  let z_lo : Γ M := min β⁻¹ (L.vt ^ (-(N : ℤ))) * L.vt⁻¹
  have hvt_inv_lt : L.vt⁻¹ < 1 := inv_lt_one_of_one_lt L.one_lt_vt
  have hzlo_lt_N : z_lo < L.vt ^ (-(N : ℤ)) :=
    (mul_lt_of_lt_one_right' _ hvt_inv_lt).trans_le (min_le_right _ _)
  have hzlo_lt_β : z_lo < β⁻¹ :=
    (mul_lt_of_lt_one_right' _ hvt_inv_lt).trans_le (min_le_left _ _)
  have hzlo_not : z_lo ∉ S := fun h => not_lt_of_ge (hβ z_lo h).1 hzlo_lt_β
  apply (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset
  intro n hn
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hlt' : n < -(N : ℤ) := not_le.mp hlt
    have hmem := (hlo (fun _ => L.vt ^ n) (fun _ => z_lo) (L.vt_zpow_strictMono hlt') hzlo_lt_N).mp hn
    exact hzlo_not hmem
  · by_contra hgt
    have hgt' : (N : ℤ) < n := not_le.mp hgt
    have hmem := (hhi (fun _ => L.vt ^ n) (fun _ => z_hi) (L.vt_zpow_strictMono hgt') hzhi_gt_N).mp hn
    exact hzhi_not hmem

/-! ### Part 2: Chart weights, valuation slices, and finiteness -/

/-- Each individual coordinate `u ↦ a.coordinate u i` of a chart has a definable graph. -/
theorem chart_coord_i_definable {B : Base (M := M)} {k : ℕ} (a : Chart B k) (i : Fin k) :
    DefinableOverBase B (fun _ : Fin (1 + a.arity) => .rv)
      (graphOn a.domain (fun u => ![a.coordinate u i])) := by
  have h : DefinableOverBase B (fun _ : Fin (1 + a.arity) => .rv)
      (graphOn a.domain ((fun c : Fin k → M => c ∘ (fun _ : Fin 1 => i)) ∘ a.coordinate)) :=
    RVGraphComposition.graph_compose_definable B a.domain
      (sortedUniverse (fun _ : Fin k => SortTag.rv)) a.coordinate
      (fun c => c ∘ (fun _ : Fin 1 => i)) a.coordinate_definable
      (RVCoordinateMaps.coordinate_graph_definable B _
        (BlowupChart.rv_universe_definable B k) (fun _ : Fin 1 => i))
      (fun u hu l => (a.coordinate_proper u hu l).1)
  have he : ((fun c : Fin k → M => c ∘ (fun _ : Fin 1 => i)) ∘ a.coordinate) =
      (fun u : Fin a.arity → M => ![a.coordinate u i]) := by
    funext u l
    fin_cases l
    rfl
  rwa [he] at h

/-- The combined weight `a.correctedWeight` of any chart is `VolumeDefinable`. -/
theorem chart_correctedWeight_volumeDefinable {B : Base (M := M)} {k : ℕ} (a : Chart B k) :
    RVVolumeMaps.VolumeDefinable B a.domain a.correctedWeight := by
  classical
  have hprod : ∀ s : Finset (Fin k),
      RVVolumeMaps.VolumeDefinable B a.domain (fun u => ∏ i ∈ s, codeValue (a.coordinate u i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      change DefinableOverBase B (fun _ : Fin (a.arity + 1) => .rv)
        (RVVolumeMaps.volumeGraph a.domain (fun u => ∏ i ∈ (∅ : Finset (Fin k)), codeValue (a.coordinate u i)))
      convert constant_volume_definable B a.domain a.domain_definable 1
        (GammaGroupNames.one_definable_base B) using 1
      ext w
      simp [RVVolumeMaps.volumeGraph]
    | @insert j t hj ih =>
      have hjv : RVVolumeMaps.VolumeDefinable B a.domain (fun u => codeValue (a.coordinate u j)) :=
        BlowupRelation.codeValue_volume_definable a.domain a.domain_definable
          (fun u => a.coordinate u j) (chart_coord_i_definable a j)
          (fun u hu => a.coordinate_proper u hu j)
      have hmul := RVVolumeMaps.multiply_definable B a.domain a.domain_definable _ _ hjv ih
      convert hmul using 1
      ext w
      simp [Finset.prod_insert hj]
  exact RVVolumeMaps.multiply_definable B a.domain a.domain_definable
    a.volume (fun u => ∏ i, codeValue (a.coordinate u i))
    a.volume_definable (hprod Finset.univ)

/-- Restriction of a `VolumeDefinable` function to a definable subset `V ⊆ U`. -/
theorem volumeDefinable_restrict {B : Base (M := M)} {n : ℕ} {U V : Set (Fin n → M)}
    (hV : DefinableOverBase B (fun _ : Fin n => .rv) V) (hVU : V ⊆ U)
    {μ : (Fin n → M) → Γ M} (hμ : RVVolumeMaps.VolumeDefinable B U μ) :
    RVVolumeMaps.VolumeDefinable B V μ := by
  have h := RVVolumeMaps.reindex_restrict_definable B U V hV μ hμ id (fun z hz => hVU hz)
  exact h

/-- Bridge from coordinatewise `VolumeDefinable` over `L.baseRVAux` to `mixedGammaTupleDefinable`
over `L.S.toGammaGroundContext.base` (the hypothesis of Fact I.2.14(1)). -/
theorem volumeDefinable_tuple_mixedGammaTupleDefinable {n m : ℕ}
    (U : Set (Fin n → M)) (hU : DefinableOverBase L.baseRVAux (fun _ : Fin n => .rv) U)
    (f : (Fin n → M) → Fin m → Γ M)
    (hf : ∀ j : Fin m, RVVolumeMaps.VolumeDefinable L.baseRVAux U (fun u => f u j)) :
    DiamondIntegral.Section3.mixedGammaTupleDefinable L.S.toGammaGroundContext.base
      (fun u γ => u ∈ U ∧ f u = γ) := by
  let B := L.S.toGammaGroundContext.base
  have hU_full : DiamondIntegral.Section3.FullRawDefinable
      (DiamondIntegral.Section3.integrationGammaBase B)
      (fun z : Fin n ⊕ Fin m → M => z ∘ Sum.inl ∈ U) :=
    DiamondIntegral.Section3.FullRawDefinable.reindex
      (DiamondIntegral.Section3.integrationGammaDefinable
        (L.definableOverBase_to_gammaGround hU)) Sum.inl
  have hj_full (j : Fin m) : DiamondIntegral.Section3.FullRawDefinable
      (DiamondIntegral.Section3.integrationGammaBase B)
      (fun z : Fin n ⊕ Fin m → M =>
        z ∘ Sum.inl ∈ U ∧ NonzeroRV (z (Sum.inr j)) ∧ codeValue (z (Sum.inr j)) = f (z ∘ Sum.inl) j) := by
    let σ : Fin (n + 1) → Fin n ⊕ Fin m := Fin.cases (Sum.inr j) Sum.inl
    have h := DiamondIntegral.Section3.FullRawDefinable.reindex
      (DiamondIntegral.Section3.integrationGammaDefinable
        (L.definableOverBase_to_gammaGround (hf j))) σ
    apply IntegrationInACVF.Section3ACVF.FullBaseAtomicity.OverBase.congr h
    intro z
    have htail : Fin.tail (z ∘ σ) = z ∘ Sum.inl := by funext i; rfl
    change (Fin.tail (z ∘ σ) ∈ U ∧ NonzeroRV (z (Sum.inr j)) ∧
      codeValue (z (Sum.inr j)) = f (Fin.tail (z ∘ σ)) j) ↔ _
    rw [htail]
    exact Iff.rfl
  have hall := DiamondIntegral.Section3.FullRawDefinable.and hU_full
    (DiamondIntegral.Section3.FullRawDefinable.forall_finite hj_full)
  apply IntegrationInACVF.Section3ACVF.FullBaseAtomicity.OverBase.congr hall
  intro z
  change (z ∘ Sum.inl ∈ U ∧ ∀ j : Fin m,
      z ∘ Sum.inl ∈ U ∧ NonzeroRV (z (Sum.inr j)) ∧ codeValue (z (Sum.inr j)) = f (z ∘ Sum.inl) j) ↔
    GammaSyntax.Proper (z ∘ Sum.inr) ∧ z ∘ Sum.inl ∈ U ∧
      f (z ∘ Sum.inl) = GammaSyntax.decode (z ∘ Sum.inr)
  constructor
  · rintro ⟨hzU, h⟩
    refine ⟨fun j => (h j).2.1, hzU, funext fun j => (h j).2.2.symm⟩
  · rintro ⟨hprop, hzU, heq⟩
    exact ⟨hzU, fun j => ⟨hzU, hprop j, (congrFun heq j).symm⟩⟩

/-- Predicate expressing that an RV tuple `u` has valuation pattern `γ : Fin m → WithTop ℤ`:
`u i = 0` where `γ i = ⊤`, and `u i` is nonzero of value `v(t)^n` where `γ i = n`. -/
def matchesPattern {m : ℕ} (γ : Fin m → WithTop ℤ) (u : Fin m → M) : Prop :=
  ∀ i, match γ i with
    | ⊤ => u i = iRVZero
    | (n : ℤ) => NonzeroRV (u i) ∧ codeValue (u i) = L.vt ^ n

/-- Matching a pattern `γ` is equivalent to having the same `vrv` values as `L.rvtPowAux ∘ γ`. -/
theorem matchesPattern_iff_vrv {m : ℕ} (γ : Fin m → WithTop ℤ) {u : Fin m → M}
    (hu : ∀ i, iRV (u i)) :
    L.matchesPattern γ u ↔
      ∀ i, Values.vrv ⟨u i, hu i⟩ = Values.vrv (L.rvtPowAux (γ i)) := by
  constructor
  · intro h i
    have hi := h i
    cases hγ : γ i with
    | top =>
      rw [hγ] at hi
      rw [rvtPowAux_top, RVOperations.vrv_zero, ← Values.infinity_eq_zero]
      exact (Values.vrv_eq_infinity_iff ⟨u i, hu i⟩).mpr hi
    | coe n =>
      rw [hγ] at hi
      rw [L.vrv_rvtPowAux_coe n]
      have hc := RVMeasuredBounds.finiteValue_vrv ⟨u i, hu i⟩
      have hne : Values.vrv ⟨u i, hu i⟩ ≠ Values.infinity := fun hv =>
        hi.1.2 ((Values.vrv_eq_infinity_iff ⟨u i, hu i⟩).mp hv)
      rw [RVMeasuredBounds.finiteValue, dite_eq_left hne] at hc
      have heq : (⟨Values.vrv ⟨u i, hu i⟩, hne⟩ : Γ M) = L.vt ^ n := hc.trans hi.2
      exact congrArg Subtype.val heq
  · intro h i
    have hi := h i
    cases hγ : γ i with
    | top =>
      rw [hγ, rvtPowAux_top, RVOperations.vrv_zero, ← Values.infinity_eq_zero] at hi
      exact (Values.vrv_eq_infinity_iff ⟨u i, hu i⟩).mp hi
    | coe n =>
      rw [hγ, L.vrv_rvtPowAux_coe n] at hi
      have hnz : NonzeroRV (u i) := by
        refine ⟨hu i, fun h0 => ?_⟩
        have hinf := (Values.vrv_eq_infinity_iff ⟨u i, hu i⟩).mpr h0
        rw [hinf] at hi
        exact (L.vt ^ n).property hi.symm
      refine ⟨hnz, ?_⟩
      have hc := RVMeasuredBounds.finiteValue_vrv ⟨u i, hu i⟩
      have hne : Values.vrv ⟨u i, hu i⟩ ≠ Values.infinity := fun hv =>
        hnz.2 ((Values.vrv_eq_infinity_iff ⟨u i, hu i⟩).mp hv)
      rw [RVMeasuredBounds.finiteValue, dite_eq_left hne] at hc
      exact hc.symm.trans (Subtype.ext hi)

/-- Scaling a residue tuple `x` by `L.rvtPowAux ∘ γ` (with `x i ≠ 0` where `γ i ≠ ⊤`)
always matches pattern `γ`. -/
theorem matchesPattern_scale {m : ℕ} (γ : Fin m → WithTop ℤ) (x : Fin m → Res M)
    (hx : ∀ i, γ i ≠ ⊤ → x i ≠ 0) :
    L.matchesPattern γ (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val) := by
  rw [L.matchesPattern_iff_vrv γ (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).property)]
  intro i
  exact L.vrv_rvtPowAux_mul_residueRV (γ i) (x i) (hx i)

/-- The slice of a definable RV set `U` at valuation pattern `γ`. -/
def rvSlice {m : ℕ} (U : Set (Fin m → M)) (γ : Fin m → WithTop ℤ) : Set (Fin m → M) :=
  {u | u ∈ U ∧ L.matchesPattern γ u}

/-- The slice `L.rvSlice U γ` of a `K`-definable RV set `U` is `K`-definable. -/
theorem rvSlice_definable {m : ℕ} {U : Set (Fin m → M)}
    (hU : DefinableOverBase L.baseRVAux (fun _ : Fin m => .rv) U)
    (γ : Fin m → WithTop ℤ) :
    DefinableOverBase L.baseRVAux (fun _ : Fin m => .rv) (L.rvSlice U γ) := by
  have hcoord : ∀ i : Fin m, DefinableOverBase L.baseRVAux (fun _ : Fin m => .rv)
      {u : Fin m → M | (∀ j, iRV (u j)) ∧ match γ i with
        | ⊤ => u i = iRVZero
        | (n : ℤ) => NonzeroRV (u i) ∧ codeValue (u i) = L.vt ^ n} := by
    intro i
    cases hγ : γ i with
    | top =>
      have h0 := (RVNamedTuples.zero_definable L.baseRVAux).preimage_real
        (fun _ : Fin m => .rv) (fun _ : Fin 1 => i)
      convert h0 using 1
      ext u
      simp [sortedUniverse, sortEval, iRV, and_comm]
    | coe n =>
      have hn : GammaDefinableClosureAtBase L.baseRVAux (L.vt ^ n) := by
        simpa only [L.ratValueAux_intCast n] using L.ratValueAux_definable_base n
      have h1 := hn.preimage_real (fun _ : Fin m => .rv) (fun _ : Fin 1 => i)
      convert h1 using 1
      ext u
      change ((∀ j, iRV (u j)) ∧ NonzeroRV (u i) ∧ codeValue (u i) = L.vt ^ n) ↔
        u i ∈ Values.gammaPullback {L.vt ^ n} ∧ u ∈ sortedUniverse (fun _ => .rv)
      constructor
      · rintro ⟨hu, hnz, hval⟩
        exact ⟨(gammaPullback_mem_codeValue_iff {L.vt ^ n} (u i) hnz).mpr hval, hu⟩
      · rintro ⟨hmem, hu⟩
        have hnz : NonzeroRV (u i) := ⟨hmem.1, hmem.2.1⟩
        exact ⟨hu, hnz, (gammaPullback_mem_codeValue_iff {L.vt ^ n} (u i) hnz).mp hmem⟩
  have hfin : ∀ s : Finset (Fin m), DefinableOverBase L.baseRVAux (fun _ : Fin m => .rv)
      {u : Fin m → M | u ∈ U ∧ ∀ i ∈ s, match γ i with
        | ⊤ => u i = iRVZero
        | (n : ℤ) => NonzeroRV (u i) ∧ codeValue (u i) = L.vt ^ n} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      convert hU using 1
      ext u; simp
    | @insert a t _ ih =>
      have hint := ih.inter (hcoord a)
      convert hint using 1
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_insert, forall_eq_or_imp]
      constructor
      · rintro ⟨hu, ha, ht⟩
        exact ⟨⟨hu, ht⟩, fun j => hU.proper u hu j, ha⟩
      · rintro ⟨⟨hu, ht⟩, _, ha⟩
        exact ⟨hu, ha, ht⟩
  convert hfin Finset.univ using 1
  ext u
  simp [rvSlice, matchesPattern]

/-- On any fixed-valuation slice `L.rvSlice U γ`, any `VolumeDefinable` function `μ : U → Γ`
has finite image contained in `Set.range L.ratValueAux`. -/
theorem slice_volume_finite_and_rational {m : ℕ} {U : Set (Fin m → M)}
    (hU : DefinableOverBase L.baseRVAux (fun _ : Fin m => .rv) U)
    (γ : Fin m → WithTop ℤ)
    (μ : (Fin m → M) → Γ M) (hμ : RVVolumeMaps.VolumeDefinable L.baseRVAux U μ) :
    (μ '' L.rvSlice U γ).Finite ∧ ∀ u ∈ L.rvSlice U γ, μ u ∈ Set.range L.ratValueAux := by
  let V := L.rvSlice U γ
  have hV : DefinableOverBase L.baseRVAux (fun _ : Fin m => .rv) V := L.rvSlice_definable hU γ
  have hμV : RVVolumeMaps.VolumeDefinable L.baseRVAux V μ :=
    volumeDefinable_restrict hV (fun _ hu => hu.1) hμ
  have hfin_vals : ({δ | ∃ u ∈ V, ∃ hu : ∀ i, iRV (u i),
      δ = fun i => Values.vrv ⟨u i, hu i⟩} : Set (Fin m → Values.GammaTop (M := M))).Finite := by
    apply (Set.finite_singleton (fun i => Values.vrv (L.rvtPowAux (γ i)))).subset
    rintro δ ⟨u, hu, huRV, rfl⟩
    rw [Set.mem_singleton_iff]
    exact funext ((L.matchesPattern_iff_vrv γ huRV).mp hu.2)
  have hmixed := L.volumeDefinable_tuple_mixedGammaTupleDefinable V hV
    (fun u (_ : Fin 1) => μ u) (fun _ => hμV)
  have hfin1 := PaperI.Section2.finite_image_of_finite_values L.S V
    (L.definableOverBase_to_gammaGround hV) hfin_vals (fun u (_ : Fin 1) => μ u) hmixed
  have hfin : (μ '' V).Finite := by
    apply (hfin1.image (fun v : Fin 1 → Γ M => v 0)).subset
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨fun _ => μ u, ⟨u, hu, rfl⟩, rfl⟩
  have himg_def : GammaDefinableOverBase L.baseRVAux (μ '' V) := by
    have hproj : DefinableOverBase L.baseRVAux (fun _ : Fin 1 => .rv)
        ((fun w : Fin (m + 1) → M => w ∘ (fun _ : Fin 1 => (0 : Fin (m + 1)))) ''
          RVVolumeMaps.volumeGraph V μ) :=
      hμV.image_real (fun _ : Fin 1 => (0 : Fin (m + 1)))
    change DefinableOverBase L.baseRVAux (fun _ : Fin 1 => .rv)
      {z : Fin 1 → M | z 0 ∈ Values.gammaPullback (μ '' V)}
    convert hproj using 1
    ext z
    constructor
    · intro hz
      have hnz : NonzeroRV (z 0) := ⟨hz.1, hz.2.1⟩
      have hmem : codeValue (z 0) ∈ μ '' V := (gammaPullback_mem_codeValue_iff _ _ hnz).mp hz
      obtain ⟨u, hu, hμu⟩ := hmem
      refine ⟨Fin.cons (z 0) u, ⟨by simpa only [Fin.tail_cons] using hu, hnz, ?_⟩, ?_⟩
      · simpa only [Fin.cons_zero, Fin.tail_cons] using hμu.symm
      · funext i; fin_cases i; rfl
    · rintro ⟨w, ⟨hwV, hw0, hμw⟩, hwz⟩
      have h0 : w 0 = z 0 := congrFun hwz 0
      change z 0 ∈ Values.gammaPullback (μ '' V)
      rw [← h0]
      exact (gammaPullback_mem_codeValue_iff _ _ hw0).mpr ⟨Fin.tail w, hwV, hμw.symm⟩
  refine ⟨hfin, fun u hu => L.mem_range_ratValueAux_of_finite_definable himg_def hfin (μ u) ⟨u, hu, rfl⟩⟩

/-- Every bounded chart meets only finitely many `ℤ ∪ {∞}` valuation patterns. -/
theorem boundedChart_patterns_finite {n : ℕ} (a : BoundedChart L.baseRVAux n) :
    {γ : Fin a.arity → WithTop ℤ | (L.rvSlice a.domain γ).Nonempty}.Finite := by
  obtain ⟨β, hβ⟩ := a.domain_bounded
  have hcoord_fin (i : Fin a.arity) :
      {γi : WithTop ℤ | ∃ u ∈ a.domain, match γi with
        | ⊤ => u i = iRVZero
        | (r : ℤ) => NonzeroRV (u i) ∧ codeValue (u i) = L.vt ^ r}.Finite := by
    let S : Set (Γ M) := {δ | ∃ u ∈ a.domain, NonzeroRV (u i) ∧ codeValue (u i) = δ}
    have hS_def : GammaDefinableOverBase L.baseRVAux S := by
      let R := (a.domain_definable.preimage_real (fun _ : Fin (a.arity + 1) => .rv) Fin.succ).inter
        ((VariableApertureMeasuredComparison.value_equality_definable L.baseRVAux).preimage_real
          (fun _ : Fin (a.arity + 1) => .rv) ![0, i.succ])
      have hproj : DefinableOverBase L.baseRVAux (fun _ : Fin 1 => .rv)
          ((fun w : Fin (a.arity + 1) → M => w ∘ (fun _ : Fin 1 => (0 : Fin (a.arity + 1)))) '' _) :=
        R.image_real (fun _ : Fin 1 => (0 : Fin (a.arity + 1)))
      change DefinableOverBase L.baseRVAux (fun _ : Fin 1 => .rv)
        {z : Fin 1 → M | z 0 ∈ Values.gammaPullback S}
      convert hproj using 1
      ext z
      constructor
      · intro hz
        have hnz : NonzeroRV (z 0) := ⟨hz.1, hz.2.1⟩
        obtain ⟨u, hu, hui, hval⟩ := (gammaPullback_mem_codeValue_iff S _ hnz).mp hz
        let w : Fin (a.arity + 1) → M := Fin.cons (z 0) u
        have hws : w ∈ sortedUniverse (fun _ : Fin (a.arity + 1) => SortTag.rv) :=
          fun j => Fin.cases hnz.1 (fun l => a.domain_definable.proper u hu l) j
        refine ⟨w, ⟨⟨by rw [show w ∘ Fin.succ = u from funext fun _ => rfl]; exact hu, hws⟩, ⟨⟨?_, ?_⟩, hws⟩⟩, ?_⟩
        · intro j; fin_cases j
          · exact hnz
          · exact hui
        · exact hval.symm
        · funext j; fin_cases j; rfl
      · rintro ⟨w, ⟨⟨hw, _⟩, ⟨⟨hprop, hval⟩, _⟩⟩, hwz⟩
        have h0 : w 0 = z 0 := congrFun hwz 0
        have hnz0 : NonzeroRV (w 0) := hprop 0
        have hnzi : NonzeroRV (w i.succ) := hprop 1
        change z 0 ∈ Values.gammaPullback S
        rw [← h0]
        exact (gammaPullback_mem_codeValue_iff S _ hnz0).mpr
          ⟨w ∘ Fin.succ, hw, hnzi, hval.symm⟩
    have hS_bdd : ∃ β₀ : Γ M, ∀ δ ∈ S, β₀⁻¹ ≤ δ ∧ δ ≤ β₀ :=
      ⟨β, by rintro δ ⟨u, hu, hui, rfl⟩; exact hβ u hu i hui⟩
    have hZ_fin : {r : ℤ | L.vt ^ r ∈ S}.Finite := L.bounded_halfspace_zpow_finite hS_def hS_bdd
    apply ((hZ_fin.image (fun r : ℤ => (r : WithTop ℤ))).insert ⊤).subset
    intro γi hγi
    cases γi with
    | top => exact Set.mem_insert _ _
    | coe r =>
      right
      exact ⟨r, hγi, rfl⟩
  let G (i : Fin a.arity) : Set (WithTop ℤ) :=
    {γi : WithTop ℤ | ∃ u ∈ a.domain, match γi with
      | ⊤ => u i = iRVZero
      | (r : ℤ) => NonzeroRV (u i) ∧ codeValue (u i) = L.vt ^ r}
  have hpi : (Set.pi Set.univ G).Finite := Set.Finite.pi hcoord_fin
  apply hpi.subset
  rintro γ ⟨u, hu, hpat⟩ i _
  exact ⟨u, hu, hpat i⟩

/-- Definability of the fixed-weight locus `{u ∈ a.domain | a.correctedWeight u = L.ratValueAux w}`. -/
theorem chart_weight_fibre_definable {n : ℕ} (a : Chart L.baseRVAux n) (w : ℚ) :
    DefinableOverBase L.baseRVAux (fun _ : Fin a.arity => .rv)
      {u : Fin a.arity → M | u ∈ a.domain ∧ a.correctedWeight u = L.ratValueAux w} := by
  have hvol := chart_correctedWeight_volumeDefinable a
  have hrat := (L.ratValueAux_definable_base w).preimage_real
    (fun _ : Fin (a.arity + 1) => .rv) (fun _ : Fin 1 => (0 : Fin (a.arity + 1)))
  have hproj : DefinableOverBase L.baseRVAux (fun _ : Fin a.arity => .rv)
      ((fun w : Fin (a.arity + 1) → M => w ∘ Fin.succ) '' _) :=
    (hvol.inter hrat).image_real Fin.succ
  convert hproj using 1
  ext u
  constructor
  · rintro ⟨hu, hw⟩
    obtain ⟨t, ht, htv⟩ := EndpointLogic.codeValue_surjective (L.ratValueAux w)
    let v : Fin (a.arity + 1) → M := Fin.cons t u
    have hvs : v ∈ sortedUniverse (fun _ : Fin (a.arity + 1) => SortTag.rv) :=
      fun j => Fin.cases ht.1 (fun l => a.domain_definable.proper u hu l) j
    refine ⟨v, ⟨⟨by rw [show Fin.tail v = u from funext fun _ => rfl]; exact hu,
      ht, by rw [show v 0 = t from rfl, show Fin.tail v = u from funext fun _ => rfl, hw]; exact htv⟩,
      (gammaPullback_mem_codeValue_iff {L.ratValueAux w} t ht).mpr htv, hvs⟩, ?_⟩
    funext i; rfl
  · rintro ⟨v, ⟨⟨hvdom, hv0, hvw⟩, hvrat, _⟩, rfl⟩
    have hval : codeValue (v 0) = L.ratValueAux w :=
      (gammaPullback_mem_codeValue_iff {L.ratValueAux w} (v 0) hv0).mp hvrat
    exact ⟨hvdom, hvw.symm.trans hval⟩

/-! ### Part 3: Parameterized `evSetGen`, `evClassGen`, `evZGen`, and finiteness -/

/-- Parameterized residue set `U_{γ,w}` of a bounded chart.
* For `strict = false`, this agrees with `LaurentSetting.evSet` in `EvZ.lean`.
* For `strict = true`, it additionally imposes `∀ i, γ i = ⊤ → x i = 0`, fixing the residue at
  every `∞`-coordinate to `0` (as stated in the docstring of `EvZ.lean` and needed for invariance
  under `RVMeasuredCharts.Iso`). -/
def evSetGen (strict : Bool) {n : ℕ} (a : BoundedChart L.baseRVAux n)
    (γ : Fin a.arity → WithTop ℤ) (w : ℚ) : Set (Fin a.arity → Res M) :=
  {x | (∀ i, γ i ≠ ⊤ → x i ≠ 0) ∧
    (strict = true → ∀ i, γ i = ⊤ → x i = 0) ∧
    ∃ _ : (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val) ∈ a.domain,
      a.correctedWeight (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val) = L.ratValueAux w}

/-- Every `L.evSetGen strict a γ w` is definable over `K`. -/
theorem evSetGen_resDef (strict : Bool) {n : ℕ} (a : BoundedChart L.baseRVAux n)
    (γ : Fin a.arity → WithTop ℤ) (w : ℚ) :
    ResDef (L.S.base : Set M) (L.evSetGen strict a γ w) := by
  have hne_all : ResDef (L.S.base : Set M) {x : Fin a.arity → Res M | ∀ i, γ i ≠ ⊤ → x i ≠ 0} := by
    have hfin : ∀ s : Finset (Fin a.arity), ResDef (L.S.base : Set M)
        {x : Fin a.arity → Res M | ∀ i ∈ s, γ i ≠ ⊤ → x i ≠ 0} := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        convert resDef_univ (L.S.base : Set M) a.arity using 1
        ext x; simp
      | @insert j t _ ih =>
        have hj : ResDef (L.S.base : Set M) {x : Fin a.arity → Res M | γ j ≠ ⊤ → x j ≠ 0} := by
          by_cases hγ : γ j = ⊤
          · convert resDef_univ (L.S.base : Set M) a.arity using 1
            ext x; simp [hγ]
          · convert resDef_coord_ne_zero (L.S.base : Set M) L.hc j using 1
            ext x; simp [hγ]
        convert resDef_inter hj ih using 1
        ext x; simp
    convert hfin Finset.univ using 1
    ext x; simp
  have heq_all : ResDef (L.S.base : Set M)
      {x : Fin a.arity → Res M | strict = true → ∀ i, γ i = ⊤ → x i = 0} := by
    cases strict with
    | false =>
      convert resDef_univ (L.S.base : Set M) a.arity using 1
      ext x; simp
    | true =>
      have hfin : ∀ s : Finset (Fin a.arity), ResDef (L.S.base : Set M)
          {x : Fin a.arity → Res M | ∀ i ∈ s, γ i = ⊤ → x i = 0} := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          convert resDef_univ (L.S.base : Set M) a.arity using 1
          ext x; simp
        | @insert j t _ ih =>
          have hj : ResDef (L.S.base : Set M) {x : Fin a.arity → Res M | γ j = ⊤ → x j = 0} := by
            by_cases hγ : γ j = ⊤
            · convert resDef_coord_eq_zero (L.S.base : Set M) L.hc j using 1
              ext x; simp [hγ]
            · convert resDef_univ (L.S.base : Set M) a.arity using 1
              ext x; simp [hγ]
          convert resDef_inter hj ih using 1
          ext x; simp
      convert hfin Finset.univ using 1
      ext x; simp
  have hscale : ResDef (L.S.base : Set M)
      {x : Fin a.arity → Res M |
        (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val) ∈
          {u : Fin a.arity → M | u ∈ a.domain ∧ a.correctedWeight u = L.ratValueAux w}} :=
    resDef_of_scale L.hc (fun i => L.rvtPowAux (γ i)) (fun i => L.rvtPowAux_mem_base (γ i))
      _ (L.chart_weight_fibre_definable a.toChart w)
  convert resDef_inter hne_all (resDef_inter heq_all hscale) using 1
  ext x
  simp [evSetGen]

/-- The class `[evSetGen strict a γ w] ∈ K_0(Var_k)`. -/
def evClassGen (strict : Bool) {n : ℕ} (a : BoundedChart L.baseRVAux n)
    (γ : Fin a.arity → WithTop ℤ) (w : ℚ) : K0Var (ConsSet.pt k) :=
  letI := L.residueAlgebra
  resClass L.hc L.S.model00 L.S.base L.setup_residueField
    (L.evSetGen strict a γ w) (L.evSetGen_resDef strict a γ w)

/-- Finiteness of the support of `evSetGen`: only finitely many `(γ, w)` have nonempty residue set. -/
theorem evZGen_finite (strict : Bool) {n : ℕ} (a : BoundedChart L.baseRVAux n) :
    {p : (Fin a.arity → WithTop ℤ) × ℚ | (L.evSetGen strict a p.1 p.2).Nonempty}.Finite := by
  let P : Set (Fin a.arity → WithTop ℤ) := {γ | (L.rvSlice a.domain γ).Nonempty}
  have hP : P.Finite := L.boundedChart_patterns_finite a
  let W (γ : Fin a.arity → WithTop ℤ) : Set ℚ :=
    {w | L.ratValueAux w ∈ a.correctedWeight '' L.rvSlice a.domain γ}
  have hW (γ : Fin a.arity → WithTop ℤ) : (W γ).Finite :=
    ((L.slice_volume_finite_and_rational a.domain_definable γ a.correctedWeight
      (chart_correctedWeight_volumeDefinable a.toChart)).1.preimage
      L.ratValueAux_injective.injOn)
  have hunion : (⋃ γ ∈ P, (fun w => (γ, w)) '' W γ).Finite :=
    hP.biUnion fun γ _ => (hW γ).image _
  apply hunion.subset
  rintro ⟨γ, w⟩ ⟨x, hxne, _, hxdom, hxwt⟩
  let u : Fin a.arity → M := fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val
  have hu : u ∈ L.rvSlice a.domain γ := ⟨hxdom, L.matchesPattern_scale γ x hxne⟩
  exact Set.mem_iUnion.mpr ⟨γ, Set.mem_iUnion.mpr ⟨⟨u, hu⟩, w, ⟨u, hu, hxwt⟩, rfl⟩⟩

/-- Parameterized `ev^ℤ(a) = ∑_{γ, w} [evSetGen strict a γ w] · 𝕃^{-w} ∈ 𝐊_k`. -/
def evZGen (strict : Bool) {n : ℕ} (a : BoundedChart L.baseRVAux n) : KVarPt k :=
  ∑ᶠ p : (Fin a.arity → WithTop ℤ) × ℚ,
    Kι _ false (L.evClassGen strict a p.1 p.2) * KL _ false (-p.2)

/-- Support of the `evZGen` summand is contained in the nonempty pairs, hence finite. -/
theorem evZGen_support_finite (strict : Bool) {n : ℕ} (a : BoundedChart L.baseRVAux n) :
    (Function.support fun p : (Fin a.arity → WithTop ℤ) × ℚ =>
      Kι _ false (L.evClassGen strict a p.1 p.2) * KL _ false (-p.2)).Finite := by
  let _ := L.residueAlgebra
  apply (L.evZGen_finite strict a).subset
  intro p hp
  by_contra hne
  have hempty : L.evSetGen strict a p.1 p.2 = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
  have hcls : L.evClassGen strict a p.1 p.2 = 0 := by
    unfold evClassGen
    rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hempty _
      (resDef_empty (L.S.base : Set M) a.arity),
      resClass_empty L.hc L.S.model00 L.S.base L.setup_residueField]
  apply hp
  dsimp only
  rw [hcls, map_zero, zero_mul]

/-! ### Part 4: `empty`, `unit`, `scissor`, and `product` laws for `evZGen` -/

/-- `evZGen` vanishes on any bounded chart with empty domain. -/
theorem evZGen_empty (strict : Bool) {n : ℕ} (a : BoundedChart L.baseRVAux n)
    (ha : a.domain = ∅) : L.evZGen strict a = 0 := by
  let _ := L.residueAlgebra
  unfold evZGen
  apply finsum_eq_zero_of_forall_eq_zero
  rintro ⟨γ, w⟩
  have hempty : L.evSetGen strict a γ w = ∅ := by
    ext x
    simp only [evSetGen, ha, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, h, _⟩
    exact h
  have hcls : L.evClassGen strict a γ w = 0 := by
    unfold evClassGen
    rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hempty _
      (resDef_empty (L.S.base : Set M) a.arity),
      resClass_empty L.hc L.S.model00 L.S.base L.setup_residueField]
  rw [hcls, map_zero, zero_mul]

/-- `evZGen` sends the unit bounded chart to `1`. -/
theorem evZGen_unit (strict : Bool) :
    L.evZGen strict (RVBoundedRing.unit L.baseRVAux) = 1 := by
  let _ := L.residueAlgebra
  let u := RVBoundedRing.unit L.baseRVAux
  have honly : ∀ p : (Fin u.arity → WithTop ℤ) × ℚ, p ≠ (Fin.elim0, 0) →
      Kι _ false (L.evClassGen strict u p.1 p.2) * KL _ false (-p.2) = 0 := by
    rintro ⟨γ, w⟩ hne
    have hγ : γ = Fin.elim0 := funext fun i => i.elim0
    have hw : w ≠ 0 := fun h => hne (Prod.ext hγ h)
    have hempty : L.evSetGen strict u γ w = ∅ := by
      ext x
      simp only [evSetGen, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, _, hwt⟩
      have h1 : u.correctedWeight (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val) = 1 :=
        weightedUnit_correctedWeight L.baseRVAux 1 (GammaGroupNames.one_definable_base L.baseRVAux) _
      rw [h1, ← L.ratValueAux_zero] at hwt
      exact hw (L.ratValueAux_injective hwt.symm)
    have hcls : L.evClassGen strict u γ w = 0 := by
      unfold evClassGen
      rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hempty _
        (resDef_empty (L.S.base : Set M) u.arity),
        resClass_empty L.hc L.S.model00 L.S.base L.setup_residueField]
    rw [hcls, map_zero, zero_mul]
  change (∑ᶠ p : (Fin u.arity → WithTop ℤ) × ℚ,
    Kι _ false (L.evClassGen strict u p.1 p.2) * KL _ false (-p.2)) = 1
  rw [finsum_eq_single (fun p : (Fin u.arity → WithTop ℤ) × ℚ =>
    Kι _ false (L.evClassGen strict u p.1 p.2) * KL _ false (-p.2)) (Fin.elim0, (0 : ℚ)) honly]
  have huniv : L.evSetGen strict u Fin.elim0 0 = Set.univ := by
    ext x
    simp only [evSetGen, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨fun i => i.elim0, fun _ i => i.elim0, Set.mem_univ _, ?_⟩
    rw [L.ratValueAux_zero]
    exact weightedUnit_correctedWeight L.baseRVAux 1 (GammaGroupNames.one_definable_base L.baseRVAux) _
  have hcls : L.evClassGen strict u Fin.elim0 0 = 1 := by
    unfold evClassGen
    change resClass L.hc L.S.model00 L.S.base L.setup_residueField
        (L.evSetGen strict u Fin.elim0 0) _ = 1
    rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField huniv _
      (resDef_univ (L.S.base : Set M) 0)]
    exact resClass_univ_zero L.hc L.S.model00 L.S.base L.setup_residueField _
  rw [hcls, map_one, neg_zero, KL_zero, mul_one]

/-- Reindexing a residue set along an arity equality `h : m₁ = m₂` preserves `resClass`. -/
theorem resClass_reindex_finCongr {m₁ m₂ : ℕ} (h : m₁ = m₂) (Y : Set (Fin m₁ → Res M))
    (hY : ResDef (L.S.base : Set M) Y) :
    letI := L.residueAlgebra
    resClass L.hc L.S.model00 L.S.base L.setup_residueField
      {x : Fin m₂ → Res M | x ∘ finCongr h ∈ Y}
      (resDef_preimage_comp (finCongr h) hY) =
      resClass L.hc L.S.model00 L.S.base L.setup_residueField Y hY := by
  subst h
  let _ := L.residueAlgebra
  apply resClass_congr
  ext x
  rfl

/-- Helper for `Scissor`: membership in `RVMeasuredGroup.packed` across equal arities. -/
private theorem mem_packed_iff_of_arity_eq {B : Base (M := M)} {k : ℕ}
    {a : Chart B k} {m : ℕ} (h : a.arity = m) (u : Fin m → M) (δ : Γ M) :
    (⟨m, u, δ⟩ : Σ r : ℕ, (Fin r → M) × Γ M) ∈ RVMeasuredGroup.packed a ↔
      (u ∘ finCongr h) ∈ a.domain ∧ a.correctedWeight (u ∘ finCongr h) = δ := by
  cases a with
  | mk arity domain _ coordinate _ _ _ volume _ =>
    dsimp only at h
    subst h
    have hid : u ∘ finCongr (rfl : arity = arity) = u := rfl
    rw [hid]
    constructor
    · rintro ⟨⟨v, hv⟩, heq⟩
      have h1 : v = u := by simpa using congrArg (fun p : (Fin arity → M) × Γ M => p.1) (eq_of_heq (Sigma.mk.inj heq).2)
      have h2 : (Chart.mk arity domain _ coordinate _ _ _ volume _).correctedWeight v = δ := by
        simpa using congrArg (fun p : (Fin arity → M) × Γ M => p.2) (eq_of_heq (Sigma.mk.inj heq).2)
      subst h1
      exact ⟨hv, h2⟩
    · rintro ⟨hu, hwt⟩
      refine ⟨⟨u, hu⟩, ?_⟩
      simp [hwt]

/-- `evZGen` satisfies the scissor relation for both `strict = false` and `strict = true`. -/
theorem evZGen_scissor (strict : Bool) {n : ℕ} (a b c d : BoundedChart L.baseRVAux n)
    (h : RVMeasuredGroup.Scissor a.toChart b.toChart c.toChart d.toChart) :
    L.evZGen strict c + L.evZGen strict d = L.evZGen strict a + L.evZGen strict b := by
  let _ := L.residueAlgebra
  obtain ⟨hab, hac, had, hcup, hcap⟩ := h
  have ha : a.arity = c.arity := hac
  have hb : b.arity = c.arity := hab.symm.trans hac
  have hd : d.arity = c.arity := had.symm.trans hac
  -- Reindex `a`, `b`, `d` into arity `c.arity`.
  let reindexChart {r : ℕ} (e : r = c.arity) :
      ((Fin c.arity → WithTop ℤ) × ℚ) ≃ ((Fin r → WithTop ℤ) × ℚ) :=
    Equiv.prodCongr (Equiv.arrowCongr (finCongr e.symm) (Equiv.refl _)) (Equiv.refl _)
  have hsum_eq : ∀ (x : BoundedChart L.baseRVAux n) (hx : x.arity = c.arity),
      L.evZGen strict x =
        ∑ᶠ p : (Fin c.arity → WithTop ℤ) × ℚ,
          Kι _ false (L.evClassGen strict x (p.1 ∘ finCongr hx) p.2) * KL _ false (-p.2) := by
    intro x hx
    unfold evZGen
    rw [← finsum_comp_equiv (reindexChart hx)]
    rfl
  rw [hsum_eq a ha, hsum_eq b hb, hsum_eq d hd]
  unfold evZGen
  have hsupp : ∀ (x : BoundedChart L.baseRVAux n) (hx : x.arity = c.arity),
      (Function.support fun p : (Fin c.arity → WithTop ℤ) × ℚ =>
        Kι _ false (L.evClassGen strict x (p.1 ∘ finCongr hx) p.2) * KL _ false (-p.2)).Finite := by
    intro x hx
    have hpre := (L.evZGen_support_finite strict x).preimage (reindexChart hx).injective.injOn
    exact hpre
  rw [← finsum_add_distrib (L.evZGen_support_finite strict c) (hsupp d hd),
    ← finsum_add_distrib (hsupp a ha) (hsupp b hb)]
  apply finsum_congr
  rintro ⟨γ, w⟩
  rw [← add_mul, ← add_mul, ← map_add, ← map_add]
  congr 2
  let Ya := {x : Fin c.arity → Res M | x ∘ finCongr ha ∈ L.evSetGen strict a (γ ∘ finCongr ha) w}
  let Yb := {x : Fin c.arity → Res M | x ∘ finCongr hb ∈ L.evSetGen strict b (γ ∘ finCongr hb) w}
  let Yc := L.evSetGen strict c γ w
  let Yd := {x : Fin c.arity → Res M | x ∘ finCongr hd ∈ L.evSetGen strict d (γ ∘ finCongr hd) w}
  have hYa : ResDef (L.S.base : Set M) Ya := resDef_preimage_comp (finCongr ha) (L.evSetGen_resDef strict a _ w)
  have hYb : ResDef (L.S.base : Set M) Yb := resDef_preimage_comp (finCongr hb) (L.evSetGen_resDef strict b _ w)
  have hYc : ResDef (L.S.base : Set M) Yc := L.evSetGen_resDef strict c γ w
  have hYd : ResDef (L.S.base : Set M) Yd := resDef_preimage_comp (finCongr hd) (L.evSetGen_resDef strict d _ w)
  have hmem_iff (x : BoundedChart L.baseRVAux n) (hx : x.arity = c.arity) (v : Fin c.arity → Res M) :
      v ∘ finCongr hx ∈ L.evSetGen strict x (γ ∘ finCongr hx) w ↔
        (∀ i, γ i ≠ ⊤ → v i ≠ 0) ∧ (strict = true → ∀ i, γ i = ⊤ → v i = 0) ∧
        (⟨c.arity, (fun i => (L.rvtPowAux (γ i) * residueRV (v i)).val), L.ratValueAux w⟩ :
          Σ r : ℕ, (Fin r → M) × Γ M) ∈ RVMeasuredGroup.packed x.toChart := by
    rw [mem_packed_iff_of_arity_eq hx]
    simp only [evSetGen, Set.mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro ⟨h1, h2, hdom, hwt⟩
      refine ⟨fun i hi => by
          have := h1 ((finCongr hx).symm i) (by simpa using hi)
          simpa using this,
        fun hs i hi => by
          have := h2 hs ((finCongr hx).symm i) (by simpa using hi)
          simpa using this,
        hdom, hwt⟩
    · rintro ⟨h1, h2, hdom, hwt⟩
      exact ⟨fun i hi => h1 _ hi, fun hs i hi => h2 hs _ hi, hdom, hwt⟩
  have hYc_eq : Yc = Ya ∪ Yb := by
    ext v
    have hc' := hmem_iff c rfl v
    have ha' := hmem_iff a ha v
    have hb' := hmem_iff b hb v
    change (v ∘ finCongr (rfl : c.arity = c.arity) ∈ L.evSetGen strict c (γ ∘ finCongr rfl) w) ↔
      (v ∘ finCongr ha ∈ L.evSetGen strict a (γ ∘ finCongr ha) w ∨
       v ∘ finCongr hb ∈ L.evSetGen strict b (γ ∘ finCongr hb) w)
    rw [hc', ha', hb', hcup, Set.mem_union]
    exact ⟨fun ⟨h1, h2, h3⟩ => h3.elim (fun h => Or.inl ⟨h1, h2, h⟩) (fun h => Or.inr ⟨h1, h2, h⟩),
      fun h => h.elim (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, Or.inl h3⟩) (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, Or.inr h3⟩)⟩
  have hYd_eq : Yd = Ya ∩ Yb := by
    ext v
    have hd' := hmem_iff d hd v
    have ha' := hmem_iff a ha v
    have hb' := hmem_iff b hb v
    change (v ∘ finCongr hd ∈ L.evSetGen strict d (γ ∘ finCongr hd) w) ↔
      (v ∘ finCongr ha ∈ L.evSetGen strict a (γ ∘ finCongr ha) w ∧
       v ∘ finCongr hb ∈ L.evSetGen strict b (γ ∘ finCongr hb) w)
    rw [hd', ha', hb', hcap, Set.mem_inter_iff]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, ⟨h1, h2, h4⟩⟩,
      fun ⟨⟨h1, h2, h3⟩, ⟨_, _, h4⟩⟩ => ⟨h1, h2, h3, h4⟩⟩
  have hsc := resClass_scissor L.hc L.S.model00 L.S.base L.setup_residueField hYa hYb
  rw [← resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hYc_eq hYc (resDef_union hYa hYb),
    ← resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hYd_eq hYd (resDef_inter hYa hYb)] at hsc
  have hca := L.resClass_reindex_finCongr ha (L.evSetGen strict a (γ ∘ finCongr ha) w) (L.evSetGen_resDef strict a _ w)
  have hcb := L.resClass_reindex_finCongr hb (L.evSetGen strict b (γ ∘ finCongr hb) w) (L.evSetGen_resDef strict b _ w)
  have hcd := L.resClass_reindex_finCongr hd (L.evSetGen strict d (γ ∘ finCongr hd) w) (L.evSetGen_resDef strict d _ w)
  unfold evClassGen
  rw [← hca, ← hcb, ← hcd]
  exact hsc

/-- `evZGen` is multiplicative on products of bounded charts, for both `strict = false`
and `strict = true`. -/
theorem evZGen_product (strict : Bool) {k l : ℕ}
    (a : BoundedChart L.baseRVAux k) (b : BoundedChart L.baseRVAux l) :
    L.evZGen strict (RVBoundedCharts.product a b) = L.evZGen strict a * L.evZGen strict b := by
  classical
  let _ := L.residueAlgebra
  -- Finite supports of `a` and `b`
  let Fa : Finset ((Fin a.arity → WithTop ℤ) × ℚ) := (L.evZGen_finite strict a).toFinset
  let Fb : Finset ((Fin b.arity → WithTop ℤ) × ℚ) := (L.evZGen_finite strict b).toFinset
  have hFa (p : (Fin a.arity → WithTop ℤ) × ℚ) (hp : p ∉ Fa) :
      L.evClassGen strict a p.1 p.2 = 0 := by
    have hempty : L.evSetGen strict a p.1 p.2 = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun h => hp ((L.evZGen_finite strict a).mem_toFinset.mpr h)
    unfold evClassGen
    rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hempty _
      (resDef_empty (L.S.base : Set M) a.arity),
      resClass_empty L.hc L.S.model00 L.S.base L.setup_residueField]
  have hFb (q : (Fin b.arity → WithTop ℤ) × ℚ) (hq : q ∉ Fb) :
      L.evClassGen strict b q.1 q.2 = 0 := by
    have hempty : L.evSetGen strict b q.1 q.2 = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun h => hq ((L.evZGen_finite strict b).mem_toFinset.mpr h)
    unfold evClassGen
    rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hempty _
      (resDef_empty (L.S.base : Set M) b.arity),
      resClass_empty L.hc L.S.model00 L.S.base L.setup_residueField]
  -- Rewrite RHS as finite double sum over `Fa ×ˢ Fb`.
  have hA : L.evZGen strict a =
      ∑ p ∈ Fa, Kι _ false (L.evClassGen strict a p.1 p.2) * KL _ false (-p.2) := by
    unfold evZGen
    rw [finsum_eq_sum_of_support_subset _ (fun p hp => by
      by_contra hnot
      apply hp
      dsimp only
      rw [hFa p hnot, map_zero, zero_mul])]
  have hB : L.evZGen strict b =
      ∑ q ∈ Fb, Kι _ false (L.evClassGen strict b q.1 q.2) * KL _ false (-q.2) := by
    unfold evZGen
    rw [finsum_eq_sum_of_support_subset _ (fun q hq => by
      by_contra hnot
      apply hq
      dsimp only
      rw [hFb q hnot, map_zero, zero_mul])]
  -- The image of `Fa ×ˢ Fb` under `((γ₁, w₁), (γ₂, w₂)) ↦ (join γ₁ γ₂, w₁ + w₂)` covers the
  -- support of `product a b`.
  let mapPair : ((Fin a.arity → WithTop ℤ) × ℚ) × ((Fin b.arity → WithTop ℤ) × ℚ) →
      (Fin (b.arity + a.arity) → WithTop ℤ) × ℚ :=
    fun pq => (join b.arity a.arity pq.1.1 pq.2.1, pq.1.2 + pq.2.2)
  let Fab : Finset ((Fin (b.arity + a.arity) → WithTop ℤ) × ℚ) := (Fa ×ˢ Fb).image mapPair
  -- Key decomposition of `evSetGen strict (product a b) γ w` as a finite disjoint union over fibers of `mapPair`.
  have hdecomp (γ : Fin (b.arity + a.arity) → WithTop ℤ) (w : ℚ) :
      L.evSetGen strict (RVBoundedCharts.product a b) γ w =
        ⋃ pq ∈ (Fa ×ˢ Fb).filter (fun pq => mapPair pq = (γ, w)),
          {x : Fin (b.arity + a.arity) → Res M |
            x ∘ headIndex b.arity a.arity ∈ L.evSetGen strict a pq.1.1 pq.1.2 ∧
            x ∘ tailIndex b.arity a.arity ∈ L.evSetGen strict b pq.2.1 pq.2.2} := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨hne, hst, hdom, hwt⟩
      let γ₁ := γ ∘ headIndex b.arity a.arity
      let γ₂ := γ ∘ tailIndex b.arity a.arity
      let x₁ := x ∘ headIndex b.arity a.arity
      let x₂ := x ∘ tailIndex b.arity a.arity
      let u₁ : Fin a.arity → M := fun i => (L.rvtPowAux (γ₁ i) * residueRV (x₁ i)).val
      let u₂ : Fin b.arity → M := fun j => (L.rvtPowAux (γ₂ j) * residueRV (x₂ j)).val
      have hjoin_u : (fun i : Fin (b.arity + a.arity) => (L.rvtPowAux (γ i) * residueRV (x i)).val) =
          join b.arity a.arity u₁ u₂ := by
        rw [← join_reconstruct b.arity a.arity (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val)]
        rfl
      have hdom' : u₁ ∈ a.domain ∧ u₂ ∈ b.domain := by
        change (fun i : Fin (b.arity + a.arity) => (L.rvtPowAux (γ i) * residueRV (x i)).val) ∈
          RVRealProducts.productSet a.domain b.domain at hdom
        rw [hjoin_u] at hdom
        exact (RVRealProducts.productSet_join a.domain b.domain u₁ u₂).mp hdom
      have hne₁ : ∀ i, γ₁ i ≠ ⊤ → x₁ i ≠ 0 := fun i hi => hne (headIndex b.arity a.arity i) hi
      have hne₂ : ∀ j, γ₂ j ≠ ⊤ → x₂ j ≠ 0 := fun j hj => hne (tailIndex b.arity a.arity j) hj
      have hst₁ : strict = true → ∀ i, γ₁ i = ⊤ → x₁ i = 0 := fun hs i hi => hst hs (headIndex b.arity a.arity i) hi
      have hst₂ : strict = true → ∀ j, γ₂ j = ⊤ → x₂ j = 0 := fun hs j hj => hst hs (tailIndex b.arity a.arity j) hj
      have hu₁ : u₁ ∈ L.rvSlice a.domain γ₁ := ⟨hdom'.1, L.matchesPattern_scale γ₁ x₁ hne₁⟩
      have hu₂ : u₂ ∈ L.rvSlice b.domain γ₂ := ⟨hdom'.2, L.matchesPattern_scale γ₂ x₂ hne₂⟩
      obtain ⟨w₁, hw₁⟩ := (L.slice_volume_finite_and_rational a.domain_definable γ₁
        a.correctedWeight (chart_correctedWeight_volumeDefinable a.toChart)).2 u₁ hu₁
      obtain ⟨w₂, hw₂⟩ := (L.slice_volume_finite_and_rational b.domain_definable γ₂
        b.correctedWeight (chart_correctedWeight_volumeDefinable b.toChart)).2 u₂ hu₂
      have hw_eq : w₁ + w₂ = w := by
        apply L.ratValueAux_injective
        change (RVMeasuredProduct.product a.toChart b.toChart).correctedWeight
          (fun i : Fin (b.arity + a.arity) => (L.rvtPowAux (γ i) * residueRV (x i)).val) = L.ratValueAux w at hwt
        rw [L.ratValueAux_add, hw₁, hw₂, ← RVMeasuredProductProperties.product_weight_join a.toChart b.toChart u₁ u₂,
          ← hjoin_u]
        exact hwt
      have hx₁ : x₁ ∈ L.evSetGen strict a γ₁ w₁ := ⟨hne₁, hst₁, hdom'.1, hw₁.symm⟩
      have hx₂ : x₂ ∈ L.evSetGen strict b γ₂ w₂ := ⟨hne₂, hst₂, hdom'.2, hw₂.symm⟩
      refine ⟨((γ₁, w₁), (γ₂, w₂)), ⟨⟨(L.evZGen_finite strict a).mem_toFinset.mpr ⟨x₁, hx₁⟩,
        (L.evZGen_finite strict b).mem_toFinset.mpr ⟨x₂, hx₂⟩⟩,
        Prod.ext (join_reconstruct b.arity a.arity γ) hw_eq⟩, hx₁, hx₂⟩
    · rintro ⟨⟨⟨γ₁, w₁⟩, ⟨γ₂, w₂⟩⟩, ⟨_, hmap⟩, hx₁, hx₂⟩
      have hγ_eq : join b.arity a.arity γ₁ γ₂ = γ := congrArg Prod.fst hmap
      have hw_eq : w₁ + w₂ = w := congrArg Prod.snd hmap
      have hγ₁ : γ ∘ headIndex b.arity a.arity = γ₁ := by
        rw [← hγ_eq]; exact funext (join_head b.arity a.arity γ₁ γ₂)
      have hγ₂ : γ ∘ tailIndex b.arity a.arity = γ₂ := by
        rw [← hγ_eq]; exact funext (join_tail b.arity a.arity γ₁ γ₂)
      obtain ⟨hne₁, hst₁, hdom₁, hwt₁⟩ := hx₁
      obtain ⟨hne₂, hst₂, hdom₂, hwt₂⟩ := hx₂
      let u₁ : Fin a.arity → M := fun i => (L.rvtPowAux (γ₁ i) * residueRV (x (headIndex b.arity a.arity i))).val
      let u₂ : Fin b.arity → M := fun j => (L.rvtPowAux (γ₂ j) * residueRV (x (tailIndex b.arity a.arity j))).val
      have hjoin_u : (fun i : Fin (b.arity + a.arity) => (L.rvtPowAux (γ i) * residueRV (x i)).val) =
          join b.arity a.arity u₁ u₂ := by
        rw [← join_reconstruct b.arity a.arity (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val)]
        congr 1
        · funext i; simp only [Function.comp_apply, u₁, ← hγ₁]
        · funext j; simp only [Function.comp_apply, u₂, ← hγ₂]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r hr
        have hall := GammaBoundedProducts.all_coordinates b.arity a.arity
          (fun p : WithTop ℤ × Res M => p.1 ≠ ⊤ → p.2 ≠ 0) (fun i => (γ i, x i))
          (fun i hi => hne₁ i (by change γ₁ i ≠ ⊤; rw [← hγ₁]; exact hi))
          (fun j hj => hne₂ j (by change γ₂ j ≠ ⊤; rw [← hγ₂]; exact hj))
        exact hall r hr
      · intro hs r hr
        have hall := GammaBoundedProducts.all_coordinates b.arity a.arity
          (fun p : WithTop ℤ × Res M => p.1 = ⊤ → p.2 = 0) (fun i => (γ i, x i))
          (fun i hi => hst₁ hs i (by change γ₁ i = ⊤; rw [← hγ₁]; exact hi))
          (fun j hj => hst₂ hs j (by change γ₂ j = ⊤; rw [← hγ₂]; exact hj))
        exact hall r hr
      · change (fun i : Fin (b.arity + a.arity) => (L.rvtPowAux (γ i) * residueRV (x i)).val) ∈
          RVRealProducts.productSet a.domain b.domain
        rw [hjoin_u]
        exact (RVRealProducts.productSet_join a.domain b.domain u₁ u₂).mpr ⟨hdom₁, hdom₂⟩
      · change (RVMeasuredProduct.product a.toChart b.toChart).correctedWeight
          (fun i : Fin (b.arity + a.arity) => (L.rvtPowAux (γ i) * residueRV (x i)).val) = L.ratValueAux w
        have hwt₁' : a.correctedWeight u₁ = L.ratValueAux w₁ := hwt₁
        have hwt₂' : b.correctedWeight u₂ = L.ratValueAux w₂ := hwt₂
        rw [hjoin_u, RVMeasuredProductProperties.product_weight_join a.toChart b.toChart u₁ u₂,
          hwt₁', hwt₂', ← L.ratValueAux_add, hw_eq]
  -- Pairwise disjointness of the pieces in `hdecomp`
  have hdisj (γ : Fin (b.arity + a.arity) → WithTop ℤ) (w : ℚ) :
      ((↑((Fa ×ˢ Fb).filter (fun pq => mapPair pq = (γ, w))) :
        Set (((Fin a.arity → WithTop ℤ) × ℚ) × ((Fin b.arity → WithTop ℤ) × ℚ)))).PairwiseDisjoint
        (fun pq => {x : Fin (b.arity + a.arity) → Res M |
          x ∘ headIndex b.arity a.arity ∈ L.evSetGen strict a pq.1.1 pq.1.2 ∧
          x ∘ tailIndex b.arity a.arity ∈ L.evSetGen strict b pq.2.1 pq.2.2}) := by
    intro pq₁ hpq₁ pq₂ hpq₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at hpq₁ hpq₂
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
    have hγ₁ : pq₁.1.1 = pq₂.1.1 := by
      have h1 := congrArg (fun p => p.1 ∘ headIndex b.arity a.arity) (hpq₁.2.trans hpq₂.2.symm)
      simpa only [mapPair, Function.comp_def, join_head] using h1
    have hγ₂ : pq₁.2.1 = pq₂.2.1 := by
      have h2 := congrArg (fun p => p.1 ∘ tailIndex b.arity a.arity) (hpq₁.2.trans hpq₂.2.symm)
      simpa only [mapPair, Function.comp_def, join_tail] using h2
    have hw₁ : pq₁.1.2 = pq₂.1.2 := by
      apply L.ratValueAux_injective
      have e1 := hx₁.1.2.2.choose_spec
      have e2 := hx₂.1.2.2.choose_spec
      rw [hγ₁] at e1
      exact e1.symm.trans e2
    have hw₂ : pq₁.2.2 = pq₂.2.2 := by
      apply L.ratValueAux_injective
      have e1 := hx₁.2.2.2.choose_spec
      have e2 := hx₂.2.2.2.choose_spec
      rw [hγ₂] at e1
      exact e1.symm.trans e2
    exact Prod.ext (Prod.ext hγ₁ hw₁) (Prod.ext hγ₂ hw₂)
  -- Express `evClassGen strict (product a b) γ w` as the sum over the fiber of `mapPair`
  have hcls_ab (γ : Fin (b.arity + a.arity) → WithTop ℤ) (w : ℚ) :
      L.evClassGen strict (RVBoundedCharts.product a b) γ w =
        ∑ pq ∈ (Fa ×ˢ Fb).filter (fun pq => mapPair pq = (γ, w)),
          L.evClassGen strict a pq.1.1 pq.1.2 * L.evClassGen strict b pq.2.1 pq.2.2 := by
    let S := (Fa ×ˢ Fb).filter (fun pq => mapPair pq = (γ, w))
    let Y (pq : ((Fin a.arity → WithTop ℤ) × ℚ) × ((Fin b.arity → WithTop ℤ) × ℚ)) :
        Set (Fin (b.arity + a.arity) → Res M) :=
      {x | x ∘ headIndex b.arity a.arity ∈ L.evSetGen strict a pq.1.1 pq.1.2 ∧
           x ∘ tailIndex b.arity a.arity ∈ L.evSetGen strict b pq.2.1 pq.2.2}
    have hY (pq : ((Fin a.arity → WithTop ℤ) × ℚ) × ((Fin b.arity → WithTop ℤ) × ℚ)) (_ : pq ∈ S) :
        ResDef (L.S.base : Set M) (Y pq) :=
      resDef_inter (resDef_preimage_comp (headIndex b.arity a.arity) (L.evSetGen_resDef strict a _ _))
        (resDef_preimage_comp (tailIndex b.arity a.arity) (L.evSetGen_resDef strict b _ _))
    obtain ⟨hU, hUeq⟩ := resClass_finset_biUnion L.hc L.S.model00 L.S.base L.setup_residueField
      S Y hY (hdisj γ w)
    unfold evClassGen
    rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField (hdecomp γ w) _ hU, hUeq]
    apply Finset.sum_congr rfl
    intro pq hpq
    rw [dite_eq_left hpq]
    exact resClass_prod_join L.hc L.S.model00 L.S.base L.setup_residueField
      (L.evSetGen_resDef strict a _ _) (L.evSetGen_resDef strict b _ _)
  -- Rewrite LHS as a finite sum over `Fab` and regroup by `Finset.sum_fiberwise_of_maps_to`.
  have hAB_supp : (Function.support fun r : (Fin (b.arity + a.arity) → WithTop ℤ) × ℚ =>
      Kι _ false (L.evClassGen strict (RVBoundedCharts.product a b) r.1 r.2) * KL _ false (-r.2)) ⊆ (Fab : Set _) := by
    intro r hr
    by_contra hnot
    have hfilt : (Fa ×ˢ Fb).filter (fun pq => mapPair pq = r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro pq hpq heq
      exact hnot (Finset.mem_image.mpr ⟨pq, hpq, heq⟩)
    apply hr
    dsimp only
    rw [hcls_ab r.1 r.2, hfilt, Finset.sum_empty, map_zero, zero_mul]
  change (∑ᶠ r : (Fin (b.arity + a.arity) → WithTop ℤ) × ℚ,
    Kι _ false (L.evClassGen strict (RVBoundedCharts.product a b) r.1 r.2) * KL _ false (-r.2)) = _
  rw [finsum_eq_sum_of_support_subset _ hAB_supp, hA, hB, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (s := Fa ×ˢ Fb) (t := Fab) (g := mapPair)
    (fun pq hpq => Finset.mem_image_of_mem mapPair hpq)]
  apply Finset.sum_congr rfl
  rintro ⟨γ, w⟩ _
  rw [hcls_ab γ w, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro pq hpq
  have hw : pq.1.2 + pq.2.2 = w := congrArg Prod.snd (Finset.mem_filter.mp hpq).2
  rw [map_mul, ← hw, neg_add, KL_add]
  ring

end LaurentSetting

end SpecializingHK.PaperIII.Section4
