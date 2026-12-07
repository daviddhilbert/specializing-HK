import SpecializingHK.PaperI.Section2.GammaStructure
import Section3.GammaDensity
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMeasuredRVCategories
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRealFibres

/-!
# The divisible-hull bound, and the second assertion of Lemma 2.2

**Input** (Forey–Yin, *Bounded integral*, Remark 3.14, extended to mixed parameters): a value
`γ ∈ Γ` that is definable over a substructure `N` (with parameters of both sorts) lies in
`ℚ ⊗ Γ(N)`. The provider (diamond-integral `remark_3_14`) covers parameters algebraic over a set
of field points; for mixed parameters we use stable embeddedness of `Γ` with the half-space
description (Fact 2.14 (2)) and the singleton case: if `{γ}` is a Boolean combination of
half-lines `{z | z^m ≤ δ}` with `δ ∈ Γ(N)`, then `γ^m = δ` for some `m ≠ 0` and `δ ∈ Γ(N)`,
because `Γ` is a nontrivial divisible ordered group, hence densely ordered.

**Lemma 2.2, second assertion**: if `ω : X → Γ` is definable over the base `S` and `N ⊇ S` is a
substructure, then `ω(X(N)) ⊆ ℚ ⊗ Γ(N)`. (The paper states this for definably closed `N`; it
holds for every substructure containing `S`.)
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem comparisons_constant_on_interval (γ r : Γ M) (hne : γ ≠ r) :
    ∃ a b, a < γ ∧ γ < b ∧ ∀ z, a < z → z < b →
      (z ≤ r ↔ γ ≤ r) ∧ (r ≤ z ↔ r ≤ γ) := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨a, ha⟩ := exists_lt γ
    refine ⟨a, r, ha, hlt, fun z _ hz => ?_⟩
    simp [hz.le, hlt.le, not_le_of_gt hz, not_le_of_gt hlt]
  · obtain ⟨b, hb⟩ := exists_gt γ
    refine ⟨r, b, hlt, hb, fun z hz _ => ?_⟩
    simp [hz.le, hlt.le, not_le_of_gt hz, not_le_of_gt hlt]

/-- The singleton case of the half-space description: in the value group, a point `γ` such that
`{γ}` is a Boolean combination of half-lines with constants from `Δ` satisfies `γ^m ∈ Δ` for
some `m ≠ 0`. -/
theorem exists_zpow_mem_of_halfspaceBoolean_singleton (S : PaperBase M)
    (Δ : Set (Γ M)) (γ : Γ M)
    (h : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean Δ ({fun _ => γ} : Set (Fin 1 → Γ M))) :
    ∃ m : ℤ, m ≠ 0 ∧ γ ^ m ∈ Δ := by
  classical
  by_contra hpow
  have hne (m : ℤ) (hm : m ≠ 0) (δ : Γ M) (hδ : δ ∈ Δ) : γ ^ m ≠ δ :=
    fun he => hpow ⟨m, hm, he ▸ hδ⟩
  obtain ⟨δ, _, hδ⟩ := S.isBase.nontrivial
  let : Nontrivial (Γ M) := ⟨δ, 1, hδ⟩
  obtain ⟨l, hl⟩ := exists_lt γ
  obtain ⟨u, hu⟩ := exists_gt γ
  -- Membership in each Boolean combination is constant on some interval around γ.
  let Stable (Y : Set (Fin 1 → Γ M)) : Prop :=
    ∃ a b, a < γ ∧ γ < b ∧ ∀ z, a < z 0 → z 0 < b → (z ∈ Y ↔ (fun _ => γ) ∈ Y)
  have hstable {Y : Set (Fin 1 → Γ M)}
      (hY : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean Δ Y) : Stable Y := by
    induction hY with
    | halfspace m δ hδ =>
      simp only [Stable, Set.mem_ofPred_eq, Fin.prod_univ_one]
      cases hm : m 0 with
      | ofNat n =>
        by_cases hn : n = 0
        · exact ⟨l, u, hl, hu, by simp [hn]⟩
        · obtain ⟨r, hr⟩ := Values.gamma_pow_surjective n hn δ
          have hle (z : Γ M) : z ^ (n : ℤ) ≤ δ ↔ z ≤ r := by
            rw [zpow_natCast, ← hr]
            exact (pow_left_strictMono hn).le_iff_le
          have hrne : γ ≠ r := by
            intro he
            apply hne (m 0) (by simpa [hm] using hn) δ hδ
            rw [he, hm]
            change r ^ (n : ℤ) = δ
            rw [zpow_natCast]
            exact hr
          obtain ⟨a, b, ha, hb, hab⟩ := comparisons_constant_on_interval γ r hrne
          exact ⟨a, b, ha, hb, fun z haz hzb =>
            (hle (z 0)).trans (((hab (z 0) haz hzb).1).trans (hle γ).symm)⟩
      | negSucc n =>
        obtain ⟨r, hr⟩ := Values.gamma_pow_surjective (n + 1) (Nat.succ_ne_zero n) δ⁻¹
        change r ^ (n + 1) = δ⁻¹ at hr
        have hle (z : Γ M) : z ^ (Int.negSucc n) ≤ δ ↔ r ≤ z := by
          rw [zpow_negSucc, ← inv_inv δ, inv_le_inv_iff, ← hr]
          exact (pow_left_strictMono (Nat.succ_ne_zero n)).le_iff_le
        have hrne : γ ≠ r := by
          intro he
          apply hne (m 0) (by simp [hm]) δ hδ
          rw [he, hm, zpow_negSucc, hr, inv_inv]
        obtain ⟨a, b, ha, hb, hab⟩ := comparisons_constant_on_interval γ r hrne
        exact ⟨a, b, ha, hb, fun z haz hzb =>
          (hle (z 0)).trans (((hab (z 0) haz hzb).2).trans (hle γ).symm)⟩
    | compl _ ih =>
      obtain ⟨a, b, ha, hb, hab⟩ := ih
      exact ⟨a, b, ha, hb, fun z haz hzb => not_congr (hab z haz hzb)⟩
    | inter _ _ ihX ihY =>
      obtain ⟨a, b, ha, hb, hab⟩ := ihX
      obtain ⟨c, d, hc, hd, hcd⟩ := ihY
      refine ⟨max a c, min b d, max_lt ha hc, lt_min hb hd, fun z hz hz' => ?_⟩
      exact and_congr (hab z ((le_max_left a c).trans_lt hz) (hz'.trans_le (min_le_left b d)))
        (hcd z ((le_max_right a c).trans_lt hz) (hz'.trans_le (min_le_right b d)))
    | univ => exact ⟨l, u, hl, hu, by simp⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hstable h
  obtain ⟨z, haz, hzγ⟩ := exists_between ha
  have hz := (hab (fun _ => z) haz (hzγ.trans hb)).mpr (Set.mem_singleton _)
  exact hzγ.ne (congrFun (Set.mem_singleton_iff.mp hz) 0)

open DiamondIntegral.Section2 (RV rvZero rvFiniteValue rvFiniteValue_val) in
private theorem valueGroup_inv_mem (N : LRV.Substructure M) {γ : Γ M}
    (hγ : γ ∈ valueGroup (N : Set M)) : γ⁻¹ ∈ valueGroup (N : Set M) := by
  obtain ⟨t, ht, rfl⟩ := hγ
  have hzero : rvZero M = (0 : CanonicalRV.RVSort M) := Subtype.ext RVOperations.zero_val.symm
  have ht₀ : t.val ≠ 0 := by simpa only [hzero] using t.property
  let u : RV M := ⟨t.val⁻¹, fun h => inv_ne_zero ht₀ (h.trans hzero)⟩
  refine ⟨u, ?_, ?_⟩
  · change (t.val⁻¹).val ∈ N
    rw [RVOperations.inv_val]
    exact N.fun_mem Fn.rvInv ![t.val.val] (by intro i; fin_cases i; exact ht)
  · apply Subtype.ext
    rw [rvFiniteValue_val, Values.gamma_val_inv, rvFiniteValue_val]
    exact map_inv₀ RVOperations.vrvHom t.val

/-- **Input: the divisible-hull bound.** A value `γ` definable over a small substructure `N`
lies in `ℚ ⊗ Γ(N)`. -/
theorem mem_divisibleHull_of_definable (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) (N : LRV.Substructure M) (hN : Cardinal.mk N < S.κ) (γ : Γ M)
    (hγ : (N : Set M).Definable LRV
      (DiamondIntegral.Section2.GammaStable.codeSet ({fun _ => γ} : Set (Fin 1 → Γ M)))) :
    γ ∈ divisibleHull (N : Set M) := by
  obtain ⟨m, hm, hmem⟩ := exists_zpow_mem_of_halfspaceBoolean_singleton S _ γ
    (halfspaceBoolean_of_definable hc S N hN _ hγ)
  cases m with
  | ofNat n =>
    change γ ^ (n : ℤ) ∈ valueGroup (N : Set M) at hmem
    exact ⟨n, Nat.pos_of_ne_zero (fun he => hm (congrArg Int.ofNat he)),
      by simpa only [zpow_natCast] using hmem⟩
  | negSucc n =>
    exact ⟨n + 1, Nat.succ_pos n,
      by simpa only [zpow_negSucc, inv_inv] using (valueGroup_inv_mem N hmem)⟩

private theorem gammaGround_definable_of_real_names
    {hc : CanonicalStructure.IsCanonical (M := M)} {B : Base (M := M)}
    {Q : Space LRV M} {A : Set Q.Carrier}
    (hA : GammaGroundDefinable hc B Q A) (hB : B.gamma ⊆ valueGroup B.real) :
    Q.Definable B.real A := by
  classical
  obtain ⟨k, γ, hγ, hA⟩ := hA
  have hrepr (i : Fin k) : ∃ t : DiamondIntegral.Section2.RV M,
      t.val.val ∈ B.real ∧ DiamondIntegral.Section2.rvFiniteValue t = γ i := hB (hγ i)
  choose t ht hval using hrepr
  let c : ((volumeGammaSpace hc).power (Fin k)).domain :=
    ⟨fun ij => (t ij.1).val.val, fun i =>
      ⟨(t i).val.property, fun he => (t i).property (Subtype.ext he)⟩⟩
  have hcγ : ((volumeGammaSpace hc).power (Fin k)).decode c = γ := funext hval
  apply (hA.over_real_code c hcγ).mono
  rintro _ (hr | ⟨i, rfl⟩)
  · exact hr
  · exact ht i.1

open DiamondIntegral.Section2.GammaStable in
private theorem codeSet_singleton_eq (hc : CanonicalStructure.IsCanonical (M := M)) (γ : Γ M) :
    codeSet ({fun _ => γ} : Set (Fin 1 → Γ M)) =
      (volumeGammaSpace hc).preimage ({γ} : Set (volumeGammaSpace hc).Carrier) := by
  ext z
  have hproper : GammaSyntax.Proper z ↔ z ∈ (volumeGammaSpace hc).domain := by
    change (∀ i, iRV (z i) ∧ z i ≠ iRVZero) ↔ iRV (z 0) ∧ z 0 ≠ iRVZero
    exact ⟨fun h => h 0, fun h i => by simpa only [Subsingleton.elim i 0] using h⟩
  have hdecode (h : GammaSyntax.Proper z) :
      GammaSyntax.decode z 0 = (volumeGammaSpace hc).decode ⟨z, hproper.mp h⟩ :=
    Subtype.ext (decode_val h 0)
  constructor
  · rintro ⟨hz, hγ⟩
    exact ⟨hproper.mp hz, Set.mem_singleton_iff.mpr
      ((hdecode hz).symm.trans (congrFun (Set.mem_singleton_iff.mp hγ) 0))⟩
  · rintro ⟨hz, hγ⟩
    have hp := hproper.mpr hz
    refine ⟨hp, Set.mem_singleton_iff.mpr (funext fun i => ?_)⟩
    rw [Subsingleton.elim i 0]
    exact (hdecode hp).trans (Set.mem_singleton_iff.mp hγ)

/-- **Lemma 2.2, second assertion.** The values of an `S`-definable `Γ`-valued function `ω` on
`X ⊆ VF^n × RV_∞^m` at points with coordinates in a substructure `N ⊇ S` lie in `ℚ ⊗ Γ(N)`. -/
theorem formValue_mem_divisibleHull (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {n m : ℕ}
    (X : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) n m))
    (ω : GammaGroundVolumeForm hc S.toGammaGroundContext.base X)
    (N : LRV.Substructure M) (hSN : S.base ≤ N) (x : X)
    (hx : (∀ i, (x.val.1 i).val ∈ N) ∧ ∀ j, (x.val.2 j).val ∈ N) :
    gammaGroundFormValue ω x ∈ divisibleHull (N : Set M) := by
  let c : (rawMixedSpace (M := M) n m).domain :=
    ⟨mixedValues x.val, mixedValues_mem_domain x.val⟩
  let B := S.toGammaGroundContext.base
  let P : Set M := (S.base : Set M) ∪ Set.range c.val
  let N₀ := Substructure.closure LRV P
  have hN₀ : Cardinal.mk N₀ < S.κ := DiamondIntegral.Section2.GammaStable.closure_small
    S.uncountable P (small_union_finite S.uncountable.le _ S.small _ (Set.finite_range _))
  have hsub : N₀ ≤ N := by
    apply Substructure.closure_le.mpr
    rintro _ (hs | ⟨i, rfl⟩)
    · exact hSN hs
    · cases i with
      | inl i => exact hx.1 i
      | inr i => exact hx.2 i
  have hgraph := (ω.graph_definable.preimage
    (universalProductSwap (volumeGammaSpace hc) (rawMixedSpace n m) B.real)).fibreRealPoint c
  have hsingle : GammaGroundDefinable hc ⟨P, B.gamma⟩ (volumeGammaSpace hc) {(ω x).val} := by
    apply hgraph.congr
    intro y
    change (∃ a : X, a.val = (rawMixedSpace n m).decode c ∧ (ω a).val = y) ↔ y ∈ {(ω x).val}
    rw [show (rawMixedSpace n m).decode c = x.val from decode_mixedValues x.val,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact congrArg (fun z : X => (ω z).val) (Subtype.ext ha)
    · rintro rfl
      exact ⟨x, rfl, rfl⟩
  have hreal := gammaGround_definable_of_real_names hsingle (by
    intro γ hγ
    obtain ⟨t, ht, hval⟩ := hγ
    exact ⟨t, Or.inl ht, hval⟩)
  have hcode : P.Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet
      ({fun _ => gammaGroundFormValue ω x} : Set (Fin 1 → Γ M))) := by
    rw [codeSet_singleton_eq hc]
    change (volumeGammaSpace hc).Definable P {(ω x).val}
    exact hreal
  obtain ⟨d, hd, t, ht, hval⟩ := mem_divisibleHull_of_definable hc S N₀ hN₀
    (gammaGroundFormValue ω x) (hcode.mono Substructure.subset_closure)
  exact ⟨d, hd, t, hsub ht, hval⟩

end SpecializingHK.PaperI.Section2
