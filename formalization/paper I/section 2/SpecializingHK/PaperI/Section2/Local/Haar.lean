import SpecializingHK.PaperI.Section2.Local.Ord
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The normalized Haar measure of a local field

Paper I, §4.1: `μ_L` is the Haar measure on `L` with `μ_L(𝔪_L) = 1`; the product measure on
`L^k` is also written `μ_L`, and on `L^0` it is the measure of mass `1` on the point. For
`a ∈ L^×` and `E ⊆ L`, `μ_L(a E) = q_L^{-val a} μ_L(E)`.

The measurable structure is a parameter `[MeasurableSpace L] [BorelSpace L]` (Mathlib's local
fields carry a topology but no measurable structure; `borel L` is the only choice).
-/

open ValuativeRel MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal Pointwise

namespace SpecializingHK.PaperI.Section2

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

theorem isCompact_maxIdeal : IsCompact (maxIdeal L) := by
  have hClosed : IsClosed (maxIdeal L) := by
    simpa only [maxIdeal, Valuation.restrict_lt_one_iff] using
      (Valuation.isClosed_ball (v := vL L) 1)
  refine (IsNonarchimedeanLocalField.isCompact_closedBall L 1).of_isClosed_subset hClosed ?_
  intro x hx
  change vL L x < 1 at hx
  exact show vL L x ≤ 1 from hx.le

theorem isOpen_maxIdeal : IsOpen (maxIdeal L) := by
  simpa only [maxIdeal, Valuation.restrict_lt_one_iff] using
    (Valuation.isOpen_ball (v := vL L) 1)

theorem isCompact_integers : IsCompact (integers L) :=
  IsNonarchimedeanLocalField.isCompact_closedBall L 1

theorem isOpen_integers : IsOpen (integers L) :=
  Valuation.isOpen_integer (v := vL L)

/-- `𝔪_L` as a compact set with nonempty interior. -/
def maxIdealPositiveCompacts : PositiveCompacts L where
  carrier := maxIdeal L
  isCompact' := isCompact_maxIdeal L
  interior_nonempty' := by
    rw [(isOpen_maxIdeal L).interior_eq]
    exact ⟨0, by simp [maxIdeal]⟩

private theorem ordZ_zpow (a : L) (n : ℤ) : ordZ L (a ^ n) = n * ordZ L a := by
  cases n with
  | ofNat n =>
      change ordZ L (a ^ (n : ℤ)) = (n : ℤ) * ordZ L a
      rw [zpow_natCast, ordZ_pow]
  | negSucc n =>
      rw [zpow_negSucc, ordZ_inv, ordZ_pow]
      simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one, neg_mul]

private theorem smul_maxIdeal_of_ordZ_zero (u : Lˣ) (h : ordZ L (u : L) = 0) :
    u • maxIdeal L = maxIdeal L := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change vL L ((↑(u⁻¹) : L) * x) < 1 ↔ vL L x < 1
  rw [Units.val_inv_eq_inv_val, map_mul, map_inv₀, (vL_eq_one_iff u.ne_zero).2 h, inv_one, one_mul]

private theorem smul_integers_of_ordZ_one (u : Lˣ) (h : ordZ L (u : L) = 1) :
    u • integers L = maxIdeal L := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change vL L ((↑(u⁻¹) : L) * x) ≤ 1 ↔ vL L x < 1
  rw [Units.val_inv_eq_inv_val]
  by_cases hx : x = 0
  · simp [hx]
  rw [vL_le_one_iff (mul_ne_zero (inv_ne_zero u.ne_zero) hx), vL_lt_one_iff hx,
    ordZ_mul (inv_ne_zero u.ne_zero) hx, ordZ_inv, h]
  omega

variable [MeasurableSpace L] [BorelSpace L]

/-- The Haar measure `μ_L` on `L`, normalized by `μ_L(𝔪_L) = 1`. -/
noncomputable def haar : Measure L := addHaarMeasure (maxIdealPositiveCompacts L)

instance : (haar L).IsAddHaarMeasure := by
  unfold haar; infer_instance

instance : (haar L).Regular := by
  unfold haar
  infer_instance

instance : SigmaFinite (haar L) := by
  classical
  have : Countable (WithZero (Multiplicative ℤ)) :=
    inferInstanceAs (Countable (Option ℤ))
  have : Countable (ValueGroupWithZero L) :=
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt L).injective.countable
  let ball (r : ValueGroupWithZero L) := {x : L | vL L x ≤ r}
  refine Measure.sigmaFinite_of_countable (Set.countable_range ball) ?_ ?_
  · rintro _ ⟨r, rfl⟩
    exact (IsNonarchimedeanLocalField.isCompact_closedBall L r).measure_lt_top
  · rw [Set.sUnion_range]
    exact Set.eq_univ_of_forall fun x =>
      Set.mem_iUnion.mpr ⟨vL L x, show vL L x ≤ vL L x from le_rfl⟩

/-- The product measure `μ_L` on `L^k`; for `k = 0` it is the unit mass on the point. -/
noncomputable def haarPi (k : ℕ) : Measure (Fin k → L) := Measure.pi fun _ => haar L

instance (k : ℕ) : SigmaFinite (haarPi L k) := by
  unfold haarPi; infer_instance

theorem measurableSet_maxIdeal : MeasurableSet (maxIdeal L) :=
  (isOpen_maxIdeal L).measurableSet

theorem measurableSet_integers : MeasurableSet (integers L) :=
  (isOpen_integers L).measurableSet

/-- `μ_L(𝔪_L) = 1`. -/
theorem haar_maxIdeal : haar L (maxIdeal L) = 1 :=
  addHaarMeasure_self (K₀ := maxIdealPositiveCompacts L)

/-- `μ_L(1 + 𝔪_L) = 1`. -/
theorem haar_one_add_maxIdeal : haar L ((1 : L) +ᵥ maxIdeal L) = 1 := by
  rw [measure_vadd, haar_maxIdeal]

/-- Translation invariance: `μ_L(a + E) = μ_L(E)`. -/
theorem haar_vadd (a : L) (E : Set L) : haar L (a +ᵥ E) = haar L E :=
  measure_vadd (haar L) a E

/-- `μ_L(𝒪_L) = q_L`: `𝒪_L` is the disjoint union of the `q_L` cosets of `𝔪_L`. -/
theorem haar_integers : haar L (integers L) = q L := by
  classical
  let := Fintype.ofFinite 𝓀[L]
  choose rep hrep using (IsLocalRing.residue_surjective (R := 𝒪[L]))
  let coset (i : 𝓀[L]) : Set L := (rep i : L) +ᵥ maxIdeal L
  have hcoset (i : 𝓀[L]) (x : 𝒪[L]) :
      (x : L) ∈ coset i ↔ IsLocalRing.residue _ x = i := by
    change _ ∈ (rep i : L) +ᵥ _ ↔ _
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    change vL L (↑(x - rep i) : L) < 1 ↔ _
    rw [← Valuation.mem_maximalIdeal_iff, ← IsLocalRing.residue_eq_zero_iff,
      map_sub, sub_eq_zero]
    change IsLocalRing.residue 𝒪[L] x = IsLocalRing.residue 𝒪[L] (rep i) ↔ _
    rw [hrep]
  have hsubset (i : 𝓀[L]) : coset i ⊆ integers L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hx
    change vL L y < 1 at hy
    exact (rep i + (⟨y, hy.le⟩ : 𝒪[L])).property
  have hcover : (⋃ i, coset i) = integers L := by
    refine Set.Subset.antisymm (Set.iUnion_subset hsubset) ?_
    intro x hx
    let x' : 𝒪[L] := ⟨x, hx⟩
    exact Set.mem_iUnion.mpr ⟨IsLocalRing.residue _ x', (hcoset _ x').mpr rfl⟩
  have hdisjoint : Pairwise fun i j => Disjoint (coset i) (coset j) := by
    intro i j hij
    refine Set.disjoint_left.2 fun {x} hi hj => hij ?_
    let x' : 𝒪[L] := ⟨x, hsubset i hi⟩
    exact ((hcoset i x').mp hi).symm.trans ((hcoset j x').mp hj)
  rw [← hcover, measure_iUnion hdisjoint]
  · simp only [coset, haar_vadd, haar_maxIdeal]
    simp [tsum_fintype, q, Nat.card_eq_fintype_card]
  · exact fun i => ((isOpen_maxIdeal L).vadd (rep i : L)).measurableSet

/-- Scaling: `μ_L(a E) = q_L^{-val a} μ_L(E)` for `a ≠ 0` and every set `E`. -/
theorem haar_smul (a : L) (ha : a ≠ 0) (E : Set L) :
    haar L (a • E) = (q L : ℝ≥0∞) ^ (-ordZ L a) * haar L E := by
  obtain ⟨π, hπ, hπOrd⟩ := exists_uniformizer (L := L)
  let uniformizer := Units.mk0 π hπ
  let unit := Units.mk0 a ha * (uniformizer ^ ordZ L a)⁻¹
  have hunit : ordZ L (unit : L) = 0 := by
    rw [show (unit : L) = a * (π ^ ordZ L a)⁻¹ by
      simp [unit, uniformizer, Units.val_zpow_eq_zpow_val]]
    rw [ordZ_mul ha (inv_ne_zero (zpow_ne_zero _ hπ)), ordZ_inv,
      ordZ_zpow, hπOrd, mul_one, add_neg_cancel]
  have hunitChar : (distribHaarChar L unit : ℝ≥0∞) = 1 := by
    simpa only [smul_maxIdeal_of_ordZ_zero L unit hunit, haar_maxIdeal, mul_one] using
      distribHaarChar_mul (haar L) unit (maxIdeal L)
  have hq : (q L : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (one_lt_q L).ne_bot
  have hπChar : (distribHaarChar L uniformizer : ℝ≥0∞) = (q L : ℝ≥0∞)⁻¹ := by
    rw [distribHaarChar_eq_div (μ := haar L) (s := integers L)
      (by rw [haar_integers]; exact hq) (by rw [haar_integers]; exact ENNReal.natCast_ne_top _),
      smul_integers_of_ordZ_one L uniformizer hπOrd, haar_maxIdeal, haar_integers, one_div]
  change haar L (Units.mk0 a ha • E) = _
  rw [← distribHaarChar_mul, show Units.mk0 a ha = unit * uniformizer ^ ordZ L a by
    simp [unit, mul_assoc], map_mul, map_zpow, ENNReal.coe_mul,
    ENNReal.coe_zpow ((distribHaarChar_pos (g := uniformizer)).ne'), hunitChar, one_mul,
    hπChar, ENNReal.inv_zpow']

/-- The measure of mass `1` on `L^0`. -/
theorem haarPi_zero (E : Set (Fin 0 → L)) (hE : E.Nonempty) : haarPi L 0 E = 1 := by
  rw [hE.eq_univ]
  exact Measure.pi_empty_univ (fun _ : Fin 0 => haar L)

theorem haarPi_univ_zero : haarPi L 0 Set.univ = 1 :=
  haarPi_zero L _ Set.univ_nonempty

/-- Boxes: `μ_L(∏ E_i) = ∏ μ_L(E_i)`. -/
theorem haarPi_pi {k : ℕ} (E : Fin k → Set L) :
    haarPi L k (Set.univ.pi E) = ∏ i, haar L (E i) :=
  Measure.pi_pi (fun _ => haar L) E

end SpecializingHK.PaperI.Section2
