import SpecializingHK.PaperIII.Section4.RelAux8
import SpecializingHK.PaperIII.Section4.JetFormulaAux1

/-! # Valuation bounds for affine substitutions on coefficient spaces -/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecializingHK.PaperI.Section3
open DiamondIntegral.Section2 (VF vfValue)

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

omit [CharZero (VF M)] in
private theorem ambientValuation_iota_le_iff (d : ℤ) (u : LaurentSeries k) :
    ambientValuation (L.ι u) ≤ ambientValuation L.t ^ d ↔ d ≤ u.order ∨ u = 0 := by
  by_cases hu : u = 0
  · subst u
    rw [L.ι.map_zero, ambientValuation.map_zero]
    simp
  · have ht : 0 < ambientValuation L.t := ambientValuation.pos_iff.mpr L.t_ne_zero
    rw [L.val_ι u hu]
    simpa only [t, hu, or_false] using
      (zpow_right_strictAnti₀ ht L.ambientValuation_t_lt_one).le_iff_ge
        (a := u.order) (b := d)

omit [CharZero k] in
private theorem matrix_order_of_vecMul {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (s t : ℤ)
    (h : ∀ x : Fin m → LaurentSeries k, (∀ i, s ≤ (x i).order ∨ x i = 0) →
      ∀ i, t ≤ (Matrix.vecMul x a i).order ∨ Matrix.vecMul x a i = 0)
    (i j : Fin m) : t - s ≤ (a i j).order ∨ a i j = 0 := by
  let ts : LaurentSeries k := HahnSeries.single s 1
  have hts : ts ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hos : ts.order = s := HahnSeries.order_single one_ne_zero
  by_cases ha : a i j = 0
  · exact Or.inr ha
  have hv := h (Pi.single i ts) (fun r => by
    by_cases hr : r = i
    · simp [hr, hos]
    · simp [Pi.single_eq_of_ne hr]) j
  rw [Matrix.single_vecMul] at hv
  change t ≤ (ts * a i j).order ∨ ts * a i j = 0 at hv
  rw [HahnSeries.order_mul hts ha, hos] at hv
  rcases hv with hv | hv
  · exact Or.inl (by omega)
  · exact (mul_ne_zero hts ha hv).elim

omit [CharZero (VF M)] in
/-- A linear valuation bound on Laurent-series vectors also holds for ambient valued-field vectors. -/
theorem ambientValuation_vecMul_le {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (s t : ℤ)
    (h : ∀ x : Fin m → LaurentSeries k, (∀ i, s ≤ (x i).order ∨ x i = 0) →
      ∀ i, t ≤ (Matrix.vecMul x a i).order ∨ Matrix.vecMul x a i = 0)
    (x : Fin m → VF M)
    (hx : ∀ i, ambientValuation (x i) ≤ ambientValuation L.t ^ s)
    (j : Fin m) :
    ambientValuation (Matrix.vecMul x (a.map L.ι) j) ≤ ambientValuation L.t ^ t := by
  rw [Matrix.vecMul, dotProduct]
  refine ambientValuation.map_sum_le fun i _ => ?_
  rw [ambientValuation.map_mul, Matrix.map_apply]
  have ha := (L.ambientValuation_iota_le_iff (t - s) (a i j)).mpr
    (matrix_order_of_vecMul a s t h i j)
  calc
    ambientValuation (x i) * ambientValuation (L.ι (a i j)) ≤
        ambientValuation L.t ^ s * ambientValuation L.t ^ (t - s) :=
      mul_le_mul' (hx i) ha
    _ = ambientValuation L.t ^ t := by
      rw [← zpow_add₀ (ambientValuation.ne_zero_iff.mpr L.t_ne_zero)]
      congr 1
      omega

include L in
omit [CharZero (VF M)] in
private theorem vecMul_order_of_affine {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (b : Fin m → LaurentSeries k) (s t : ℤ)
    (h : ∀ x : Fin m → LaurentSeries k, (∀ i, s ≤ (x i).order ∨ x i = 0) →
      ∀ i, t ≤ ((Matrix.vecMul x a + b) i).order ∨ (Matrix.vecMul x a + b) i = 0)
    (x : Fin m → LaurentSeries k) (hx : ∀ i, s ≤ (x i).order ∨ x i = 0) (j : Fin m) :
    t ≤ (Matrix.vecMul x a j).order ∨ Matrix.vecMul x a j = 0 := by
  have hb : t ≤ (b j).order ∨ b j = 0 := by
    simpa using h 0 (fun _ => Or.inr rfl) j
  apply (L.ambientValuation_iota_le_iff _ _).mp
  have hxb := (L.ambientValuation_iota_le_iff _ _).mpr (h x hx j)
  have hbb := (L.ambientValuation_iota_le_iff _ _).mpr hb
  change ambientValuation (L.ι (Matrix.vecMul x a j + b j)) ≤ _ at hxb
  have he : Matrix.vecMul x a j = (Matrix.vecMul x a j + b j) + (-(b j)) := by abel
  rw [he, map_add, map_neg]
  exact ambientValuation.map_add_le hxb (by simpa using hbb)

omit [CharZero (VF M)] in
/-- An affine valuation bound on Laurent-series vectors also holds for ambient valued-field vectors. -/
theorem ambientValuation_affine_le {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (b : Fin m → LaurentSeries k) (s t : ℤ)
    (h : ∀ x : Fin m → LaurentSeries k, (∀ i, s ≤ (x i).order ∨ x i = 0) →
      ∀ i, t ≤ ((Matrix.vecMul x a + b) i).order ∨ (Matrix.vecMul x a + b) i = 0)
    (x : Fin m → VF M) (hx : ∀ i, ambientValuation (x i) ≤ ambientValuation L.t ^ s)
    (j : Fin m) :
    ambientValuation ((Matrix.vecMul x (a.map L.ι) + fun i => L.ι (b i)) j) ≤
      ambientValuation L.t ^ t := by
  have hb : t ≤ (b j).order ∨ b j = 0 := by
    simpa using h 0 (fun _ => Or.inr rfl) j
  exact ambientValuation.map_add_le
    (L.ambientValuation_vecMul_le a s t (L.vecMul_order_of_affine a b s t h) x hx j)
    ((L.ambientValuation_iota_le_iff _ _).mpr hb)

omit [CharZero (VF M)] in
/-- Evaluating the affine map on the input jet and truncating its Laurent coefficients gives
the same valued-field tuple modulo terms of order at least `H`. -/
theorem affineJet_sub {m : ℕ} {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (b : Fin m → LaurentSeries k) (l H l' H' : ℤ) (hlH : l < H) (hlH' : l' < H')
    (hl' : ∀ x : Fin m → LaurentSeries k, (∀ i, l' ≤ (x i).order ∨ x i = 0) →
      ∀ i, l ≤ ((Matrix.vecMul x a + b) i).order ∨ (Matrix.vecMul x a + b) i = 0)
    (z : Fin m → Fin (H' - l').toNat → F) (i : Fin m) :
    let u := Matrix.vecMul (fun r => jetSeries l' (z r))
      (a.map (HahnSeries.map · (algebraMap k F))) +
      (fun j => (b j).map (algebraMap k F))
    (L.vt ^ H).val ≤ vfValue
      ((Matrix.vecMul (jetTuple E (Box.const m l' H' hlH') z) (a.map L.ι) +
          (fun j => L.ι (b j))) i -
        jetTuple E (Box.const m l H hlH) (fun j d => (u j).coeff (l + d)) i) := by
  let x : Fin m → LaurentSeries F := fun r => jetSeries l' (z r)
  let A := a.map (HahnSeries.map · (algebraMap k F))
  let B := fun r => (b r).map (algebraMap k F)
  let u := Matrix.vecMul x A + B
  have hu : E.LF.ι (u i) =
      (Matrix.vecMul (jetTuple E (Box.const m l' H' hlH') z) (a.map L.ι) +
        (fun j => L.ι (b j))) i := by
    change E.LF.ι (Matrix.vecMul x A i + B i) = _
    rw [map_add]
    rw [show E.LF.ι (B i) = L.ι (b i) from E.comp (b i)]
    change _ = Matrix.vecMul (fun r => E.LF.ι (x r)) (a.map L.ι) i + L.ι (b i)
    congr 1
    simp only [Matrix.vecMul, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change E.LF.ι (x r * (a r i).map (algebraMap k F)) = E.LF.ι (x r) * L.ι (a r i)
    rw [E.LF.ι.map_mul]
    exact congrArg (E.LF.ι (x r) * ·) (E.comp (a r i))
  have hx : ∀ j, ambientValuation (jetTuple E (Box.const m l' H' hlH') z j) ≤
      ambientValuation L.t ^ l' := by
    intro j
    change ambientValuation (E.LF.ι (x j)) ≤ _
    rw [← E.t_eq, E.LF.ambientValuation_iota_le_iff]
    by_cases hz : x j = 0
    · exact Or.inr hz
    left
    by_contra! hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hz) (jetSeries_coeff_of_outside _ _ _ (Or.inl hlt))
  have hlo := L.ambientValuation_affine_le a b l' l hl'
    (jetTuple E (Box.const m l' H' hlH') z) hx i
  rw [← hu, ← E.t_eq, E.LF.ambientValuation_iota_le_iff] at hlo
  have hord : (l : WithTop ℤ) ≤ (u i).orderTop := by
    rcases hlo with h | h
    · by_cases hu0 : u i = 0
      · simp [hu0]
      · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hu0, WithTop.coe_le_coe]
        exact h
    · simp [h]
  dsimp only
  change (L.vt ^ H).val ≤ vfValue (_ -
    E.LF.ι (jetSeries l (fun d : Fin (H - l).toNat => (u i).coeff (l + d))))
  rw [← hu, ← map_sub, ← E.vt_eq, E.LF.valuation_le_ι_iff_orderTop]
  exact jetSeries_truncation l H (u i) hord

/-- The coefficients belonging to the first box in an appended box. -/
def leftJetCoeffs {m : ℕ} (C : Box 1) (B : Box m) {F : Type}
    (z : ∀ i : Fin (1 + m), Fin ((C.append B).hi i - (C.append B).lo i).toNat → F) :
    ∀ i : Fin 1, Fin (C.hi i - C.lo i).toNat → F :=
  fun i j => z (Fin.castAdd m i) (Fin.cast (by simp only [Box.append, Fin.append_left]) j)

/-- The coefficients belonging to the second box in an appended box. -/
def rightJetCoeffs {m : ℕ} (C : Box 1) (B : Box m) {F : Type}
    (z : ∀ i : Fin (1 + m), Fin ((C.append B).hi i - (C.append B).lo i).toNat → F) :
    ∀ i : Fin m, Fin (B.hi i - B.lo i).toNat → F :=
  fun i j => z (Fin.natAdd 1 i) (Fin.cast (by simp only [Box.append, Fin.append_right]) j)

/-- Appending the two restrictions of a coefficient tuple recovers the original tuple. -/
theorem appendJetCoeffs_left_right {m : ℕ} (C : Box 1) (B : Box m) {F : Type}
    (z : ∀ i : Fin (1 + m), Fin ((C.append B).hi i - (C.append B).lo i).toNat → F) :
    appendJetCoeffs (leftJetCoeffs C B z) (rightJetCoeffs C B z) = z := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · funext j
    simp only [appendJetCoeffs, Fin.addCases_left, leftJetCoeffs, Fin.cast_cast, Fin.cast_refl, id_eq]
  · funext j
    simp only [appendJetCoeffs, Fin.addCases_right, rightJetCoeffs, Fin.cast_cast, Fin.cast_refl, id_eq]

omit [CharZero (VF M)] in
/-- The jet tuple for an appended box is the concatenation of the two restricted jet tuples. -/
theorem jetTuple_append {m : ℕ} {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) (C : Box 1) (B : Box m)
    (z : ∀ i : Fin (1 + m), Fin ((C.append B).hi i - (C.append B).lo i).toNat → F) :
    jetTuple E (C.append B) z =
      Fin.append (jetTuple E C (leftJetCoeffs C B z)) (jetTuple E B (rightJetCoeffs C B z)) := by
  simpa only [appendJetCoeffs_left_right] using
    jetTuple_appendJetCoeffs E (leftJetCoeffs C B z) (rightJetCoeffs C B z)

end SpecializingHK.PaperIII.Section4.LaurentSetting
