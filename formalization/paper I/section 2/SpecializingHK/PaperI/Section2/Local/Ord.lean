import SpecializingHK.PaperI.Section2.Local.Pair
import RVValueMap

/-!
# The normalized order of a local field

Paper I, §4.1: `val : L^× → ℤ` is the normalized valuation (a uniformizer has order `1`), the
value group `Γ(L)` is identified with `ℤ`, and `vrv : RV(L) → ℤ` is the induced map. With
`∞` adjoined these become `ord : L → ℤ ∪ {∞}` and `vrv : RV(L) ∪ {∞} → ℤ ∪ {∞}`
(`WithTop ℤ`). Mathlib's valuation `vL L` is multiplicative and order-reversing with respect
to `ord`: `vL L x < vL L y ↔ ord y < ord x`.

`qpow L γ = q_L ^ (-γ)` in `[0, ∞]`, with `q_L^{-∞} = 0`; `qpowQ` is the same for rational
exponents (`WithTop ℚ`), as used for forms with a presentation in §4.
-/

open ValuativeRel
open scoped ENNReal

namespace SpecializingHK.PaperI.Section2

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- The normalized order on `L`, as an integer, with the junk value `ordZ 0 = 0`:
`ordZ x = -log (e (v x))` for the order isomorphism `e : Γ_L ∪ {0} ≃ ℤᵐ⁰`. -/
noncomputable def ordZ (x : L) : ℤ :=
  -WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt L (vL L x))

/-- The normalized order `val : L → ℤ ∪ {∞}`, with `val 0 = ∞`. -/
noncomputable def ord (x : L) : WithTop ℤ := by
  classical
  exact if x = 0 then ⊤ else (ordZ L x : WithTop ℤ)

variable {L}

open IsNonarchimedeanLocalField (valueGroupWithZeroIsoInt)

private theorem iso_valuation_ne_zero {x : L} (hx : x ≠ 0) :
    valueGroupWithZeroIsoInt L (vL L x) ≠ 0 :=
  (map_ne_zero (valueGroupWithZeroIsoInt L)).2 ((vL L).ne_zero_iff.2 hx)

@[simp] theorem ord_zero : ord L 0 = ⊤ := by simp [ord]

theorem ord_of_ne_zero {x : L} (hx : x ≠ 0) : ord L x = ordZ L x := by simp [ord, hx]

@[simp] theorem ordZ_one : ordZ L 1 = 0 := by simp [ordZ]

theorem ordZ_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : ordZ L (x * y) = ordZ L x + ordZ L y := by
  simp only [ordZ, map_mul, WithZero.log_mul (iso_valuation_ne_zero hx) (iso_valuation_ne_zero hy),
    neg_add]

theorem ordZ_inv (x : L) : ordZ L x⁻¹ = -ordZ L x := by
  simp [ordZ, map_inv₀]

theorem ordZ_pow (x : L) (n : ℕ) : ordZ L (x ^ n) = n * ordZ L x := by
  simp only [ordZ, map_pow, WithZero.log_pow, Int.nsmul_eq_mul, mul_neg]

theorem ordZ_neg (x : L) : ordZ L (-x) = ordZ L x := by
  simp only [ordZ, Valuation.map_neg]

/-- The order is the multiplicative valuation, reversed. -/
theorem vL_le_iff {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    vL L x ≤ vL L y ↔ ordZ L y ≤ ordZ L x := by
  rw [ordZ, ordZ, neg_le_neg_iff,
    WithZero.log_le_log (iso_valuation_ne_zero hx) (iso_valuation_ne_zero hy), map_le_map_iff]

theorem vL_lt_iff {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    vL L x < vL L y ↔ ordZ L y < ordZ L x := by
  simpa only [not_le] using (vL_le_iff hy hx).not

theorem vL_eq_iff {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    vL L x = vL L y ↔ ordZ L x = ordZ L y := by
  rw [le_antisymm_iff, vL_le_iff hx hy, vL_le_iff hy hx, le_antisymm_iff, and_comm]

theorem vL_lt_one_iff {x : L} (hx : x ≠ 0) : vL L x < 1 ↔ 0 < ordZ L x := by
  simpa only [map_one, ordZ_one] using (vL_lt_iff hx one_ne_zero)

theorem vL_le_one_iff {x : L} (hx : x ≠ 0) : vL L x ≤ 1 ↔ 0 ≤ ordZ L x := by
  simpa only [map_one, ordZ_one] using (vL_le_iff hx one_ne_zero)

theorem vL_eq_one_iff {x : L} (hx : x ≠ 0) : vL L x = 1 ↔ ordZ L x = 0 := by
  simpa only [map_one, ordZ_one] using (vL_eq_iff hx one_ne_zero)

/-- The order is surjective onto `ℤ`. -/
theorem ordZ_surjective : ∀ n : ℤ, ∃ x : L, x ≠ 0 ∧ ordZ L x = n := by
  intro n
  obtain ⟨γ, hγ⟩ := (valueGroupWithZeroIsoInt L).surjective (WithZero.exp (-n))
  obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective γ
  have h : valueGroupWithZeroIsoInt L (vL L x) = WithZero.exp (-n) := by
    rw [vL, hx]
    exact hγ
  refine ⟨x, ?_, by simp [ordZ, h]⟩
  intro hzero
  rw [hzero, map_zero, map_zero] at h
  exact WithZero.exp_ne_zero h.symm

/-- A uniformizer: an element of order `1`. -/
theorem exists_uniformizer : ∃ π : L, π ≠ 0 ∧ ordZ L π = 1 := ordZ_surjective 1

/-- A point `ϖ ∈ 𝔪_L \ {0}` has positive order. -/
theorem ordZ_pos_of_isPoint {ϖ : L} (h : IsPoint L ϖ) : 0 < ordZ L ϖ :=
  (vL_lt_one_iff h.1).1 h.2

/-- A point of order two: `L` has a distinguished point `ϖ_L` with `val ϖ_L = 2`
(for instance the square of a uniformizer); it is not a uniformizer. -/
theorem exists_isPoint_ordZ_eq_two : ∃ ϖ : L, IsPoint L ϖ ∧ ordZ L ϖ = 2 := by
  obtain ⟨ϖ, hϖ, hord⟩ := ordZ_surjective (L := L) 2
  have hpos : 0 < ordZ L ϖ := by rw [hord]; decide
  exact ⟨ϖ, ⟨hϖ, (vL_lt_one_iff hϖ).2 hpos⟩, hord⟩

/-! ## The map `vrv` on `RV(L)` -/

/-- Elements of `1 + 𝔪_L` have order `0`, so `ordZ` descends to `RV(L) = L^×/(1 + 𝔪_L)`. -/
theorem ordZ_eq_zero_of_mem_principalUnits {u : Lˣ} (hu : u ∈ RVCalc.principalUnits (vL L)) :
    ordZ L (u : L) = 0 :=
  (vL_eq_one_iff u.ne_zero).1 (RVCalc.val_eq_one_of_mem_principalUnits (vL L) hu)

variable (L)

/-- `vrv : RV(L) → ℤ`, induced by the normalized order. -/
noncomputable def vrvZ : RVLUnit L → ℤ :=
  QuotientGroup.lift (RVCalc.principalUnits (vL L))
    { toFun := fun u : Lˣ => Multiplicative.ofAdd (ordZ L (u : L))
      map_one' := by simp
      map_mul' := fun a b => by
        rw [Units.val_mul, ordZ_mul a.ne_zero b.ne_zero, ofAdd_add] }
    (fun u hu => by simpa using ordZ_eq_zero_of_mem_principalUnits hu)
  |> fun f t => Multiplicative.toAdd (f t)

/-- `vrv : RV(L) ∪ {∞} → ℤ ∪ {∞}`, with `vrv ∞ = ∞`. -/
noncomputable def vrv : RVL L → WithTop ℤ
  | none => ⊤
  | some t => (vrvZ L t : WithTop ℤ)

variable {L}

theorem vrvZ_rv {x : L} (hx : x ≠ 0) {t : RVLUnit L} (h : rvL L x = some t) :
    vrvZ L t = ordZ L x := by
  rw [rvL, RVCalc.rv_of_ne hx] at h
  obtain rfl := Option.some.inj h
  rfl

theorem vrv_rv (x : L) : vrv L (rvL L x) = ord L x := by
  by_cases hx : x = 0
  · subst x
    simp [vrv]
  · rw [rvL, RVCalc.rv_of_ne hx, ord_of_ne_zero hx]
    exact congrArg (fun n : ℤ => (n : WithTop ℤ)) (vrvZ_rv hx (RVCalc.rv_of_ne hx))

theorem vrvZ_mul (s t : RVLUnit L) : vrvZ L (s * t) = vrvZ L s + vrvZ L t := by
  simp only [vrvZ, map_mul, toAdd_mul]

/-! ## Powers of `q_L` -/

variable (L)

/-- `q_L^{-γ}` for `γ ∈ ℤ ∪ {∞}`, with `q_L^{-∞} = 0`. -/
noncomputable def qpow : WithTop ℤ → ℝ≥0∞
  | ⊤ => 0
  | (n : ℤ) => (q L : ℝ≥0∞) ^ (-n)

/-- `q_L^{-γ}` for `γ ∈ ℚ ∪ {∞}`, with `q_L^{-∞} = 0`. -/
noncomputable def qpowQ : WithTop ℚ → ℝ≥0∞
  | ⊤ => 0
  | (r : ℚ) => (q L : ℝ≥0∞) ^ (-(r : ℝ))

variable {L}

@[simp] theorem qpow_top : qpow L ⊤ = 0 := rfl

@[simp] theorem qpow_coe (n : ℤ) : qpow L n = (q L : ℝ≥0∞) ^ (-n) := rfl

theorem qpow_add (a b : WithTop ℤ) : qpow L (a + b) = qpow L a * qpow L b := by
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;>
    simp only [WithTop.top_add, WithTop.add_top, ← WithTop.coe_add, qpow_top, qpow_coe,
      zero_mul, mul_zero, neg_add]
  have hq : (q L : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L)).ne'
  exact ENNReal.zpow_add hq (ENNReal.natCast_ne_top _) _ _

theorem qpow_zero : qpow L 0 = 1 := by
  change qpow L ((0 : ℤ) : WithTop ℤ) = 1
  rw [qpow_coe, neg_zero, zpow_zero]

theorem qpowQ_coe_int (n : ℤ) : qpowQ L ((n : ℚ) : WithTop ℚ) = qpow L n := by
  change (q L : ℝ≥0∞) ^ (-((n : ℚ) : ℝ)) = (q L : ℝ≥0∞) ^ (-n)
  rw [Rat.cast_intCast, ← Int.cast_neg, ENNReal.rpow_intCast]

end SpecializingHK.PaperI.Section2
