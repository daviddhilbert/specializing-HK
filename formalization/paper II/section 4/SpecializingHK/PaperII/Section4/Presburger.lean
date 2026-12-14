import SpecializingHK.PaperII.Section4.Fact45
import Mathlib.ModelTheory.Arithmetic.Presburger.Definability

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SpecializingHK.PaperII.Section4

open FirstOrder.Language Set AddSubmonoid Module Submodule
open scoped BigOperators

/-- **After Fact 4.5.** “In [Ginsburg–Spanier] it is shown that the subsets of `ℕ^ℓ` that
are definable in Presburger arithmetic are the semilinear sets.” -/
def PresburgerSemilinear : Prop :=
  ∀ (ℓ : ℕ) (A : Set ℕ) (S : Set (Fin ℓ → ℕ)),
    A.Definable presburger S ↔ IsSemilinearSet S

theorem presburgerSemilinear : PresburgerSemilinear :=
  fun _ _ _ => presburger.definable_iff_isSemilinearSet

/-- Coordinatewise inclusion of natural tuples into integer tuples. -/
def intVec {ℓ : ℕ} (x : Fin ℓ → ℕ) : Fin ℓ → ℤ := fun j => x j

/-- **After Fact 4.5.** “Every semilinear subset of `ℕ^ℓ` is a finite disjoint union of
sets of the displayed form.”

Each piece has the form
```
v + ℕ w₁ + ⋯ + ℕ w_d
```
with `v` and `w_j` in `ℕ^ℓ`, and the periods are linearly independent in `ℤ^ℓ`. -/
def PresburgerDisjoint : Prop :=
  ∀ {ℓ : ℕ} (S : Set (Fin ℓ → ℕ)), IsSemilinearSet S →
    ∃ (n : ℕ) (d : Fin n → ℕ) (v : Fin n → Fin ℓ → ℕ)
        (w : (i : Fin n) → Fin (d i) → Fin ℓ → ℕ),
      (∀ i, LinearIndependent ℤ (intVec ∘ w i)) ∧
      intVec '' S = ⋃ i, linSet (intVec (v i)) (intVec ∘ w i) ∧
      Pairwise fun i j => Disjoint (linSet (intVec (v i)) (intVec ∘ w i))
        (linSet (intVec (v j)) (intVec ∘ w j))

private def ratVec (ℓ : ℕ) : (Fin ℓ → ℕ) →+ (Fin ℓ → ℚ) :=
  (Nat.castAddMonoidHom ℚ).compLeft (Fin ℓ)

private theorem ratVec_injective (ℓ : ℕ) : Function.Injective (ratVec ℓ) := by
  intro x y h
  funext j
  exact_mod_cast (show (x j : ℚ) = (y j : ℚ) from congrFun h j)

private theorem linearIndepOn_ratVec {ℓ : ℕ} {T : Set (Fin ℓ → ℕ)}
    (hT : LinearIndepOn ℕ id T) : LinearIndepOn ℚ (ratVec ℓ) T := by
  rw [LinearIndepOn, ← LinearIndependent.iff_fractionRing ℤ ℚ, ← LinearIndepOn, linearIndepOn_iff'']
  intro t f ht hf heq i hi
  rw [linearIndepOn_iff_linearIndepOn_finset] at hT
  specialize hT t ht
  rw [linearIndepOn_finset_iffₛ] at hT
  specialize hT (Int.toNat ∘ f) (Int.toNat ∘ (-·) ∘ f) ?_ i hi
  · simp_rw [← (ratVec_injective ℓ).eq_iff, map_sum]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← heq]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← (f j).toNat_sub_toNat_neg]
    simp only [sub_smul, map_nsmul, natCast_zsmul, Function.comp_apply, id_eq]
  · rw [← (f i).toNat_sub_toNat_neg, sub_eq_zero, Int.natCast_inj]
    simpa using hT

private def intDot {ℓ : ℕ} (a x : Fin ℓ → ℤ) : ℤ := ∑ j, a j * x j

/-- Clear the denominators of a rational coordinate functional on integer vectors. -/
private theorem clear_denominators {ℓ : ℕ} (f : (Fin ℓ → ℚ) →ₗ[ℚ] ℚ) :
    ∃ (D : ℕ+) (a : Fin ℓ → ℤ), ∀ x : Fin ℓ → ℕ,
      (intDot a (intVec x) : ℚ) = (D.val : ℚ) * f (ratVec ℓ x) := by
  classical
  let c (j : Fin ℓ) := f (Pi.basisFun ℚ (Fin ℓ) j)
  let D := ∏ j : Fin ℓ, (c j).den
  have hD : 0 < D := Finset.prod_pos fun j _ => (c j).den_pos
  have hdiv (j : Fin ℓ) : (c j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hcoeff (j : Fin ℓ) : ∃ a : ℤ, (a : ℚ) = (D : ℚ) * c j := by
    obtain ⟨k, hk⟩ := hdiv j
    refine ⟨(k : ℤ) * (c j).num, ?_⟩
    have hn : ((c j).den : ℚ) ≠ 0 := by exact_mod_cast (c j).den_pos.ne'
    have hc : ((c j).den : ℚ) * c j = (c j).num :=
      (mul_comm ((c j).den : ℚ) (c j)).trans ((eq_div_iff hn).mp (Rat.num_div_den (c j)).symm)
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    rw [mul_right_comm _ _ (c j), hc, mul_comm]
  choose a ha using hcoeff
  refine ⟨⟨D, hD⟩, a, fun x => ?_⟩
  have hx : (∑ j : Fin ℓ, (x j : ℚ) • Pi.basisFun ℚ (Fin ℓ) j) = ratVec ℓ x :=
    (Pi.basisFun ℚ (Fin ℓ)).sum_repr (ratVec ℓ x)
  change (intDot a (intVec x) : ℚ) = (D : ℚ) * f (ratVec ℓ x)
  rw [← hx, map_sum, Finset.mul_sum]
  simp only [intDot, Int.cast_sum, Int.cast_mul, intVec, Int.cast_natCast, ha, map_smul,
    smul_eq_mul, c]
  exact Finset.sum_congr rfl fun j _ => by ring

private structure LinearConstraint (ℓ : ℕ) where
  row : Fin ℓ → ℤ
  bound : ℤ
  modulus : ℕ+
  period : Bool

private def LinearConstraint.holds {ℓ : ℕ} (C : LinearConstraint ℓ) (x : Fin ℓ → ℤ) : Prop :=
  if C.period then C.bound ≤ intDot C.row x ∧ (C.modulus.val : ℤ) ∣ intDot C.row x - C.bound
  else intDot C.row x = C.bound

private theorem proper_constraints {ℓ : ℕ} {S : Set (Fin ℓ → ℕ)}
    (hS : IsProperLinearSet S) : ∃ C : List (LinearConstraint ℓ),
      ∀ x, x ∈ S ↔ ∀ c ∈ C, c.holds (intVec x) := by
  classical
  obtain ⟨v, T, hTfin, hT, rfl⟩ := hS
  let B := (linearIndepOn_ratVec hT).extend
    (@subset_union_left _ T (range (Pi.basisFun ℕ (Fin ℓ))))
  have hTB : T ⊆ B := (linearIndepOn_ratVec hT).subset_extend _
  have hBfin : B.Finite := (hTfin.union (finite_range _)).subset
    ((linearIndepOn_ratVec hT).extend_subset _)
  let _ := hBfin.fintype
  have hLI : LinearIndepOn ℚ (ratVec ℓ) B := (linearIndepOn_ratVec hT).linearIndepOn_extend _
  have hspan : span ℚ (ratVec ℓ '' B) = ⊤ := by
    dsimp only [B]
    rw [(linearIndepOn_ratVec hT).span_image_extend_eq_span_image, ← top_le_iff]
    apply (span_mono (image_mono subset_union_right)).trans'
    rw [top_le_iff]
    have he : ratVec ℓ ∘ Pi.basisFun ℕ (Fin ℓ) = Pi.basisFun ℚ (Fin ℓ) := by
      funext j i
      simp only [Function.comp_apply, Pi.basisFun_apply]
      change (((Pi.single j (1 : ℕ) : Fin ℓ → ℕ) i : ℕ) : ℚ) =
        (Pi.single j (1 : ℚ) : Fin ℓ → ℚ) i
      by_cases h : i = j <;> simp [h]
    rw [← range_comp, he, Basis.span_eq]
  let basis : Basis B ℚ (Fin ℓ → ℚ) := Basis.mk hLI (by simpa [← image_eq_range] using hspan.ge)
  have hbasis (i : B) : basis i = ratVec ℓ i.val := Basis.mk_apply _ _ _
  choose D a ha using fun i : B => clear_denominators (basis.coord i)
  let C (i : B) : LinearConstraint ℓ := ⟨a i, intDot (a i) (intVec v), D i, decide (i.val ∈ T)⟩
  refine ⟨Finset.univ.toList.map C, fun x => ?_⟩
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index]
  have htest (i : B) : (C i).holds (intVec x) ↔
      if i.val ∈ T then ∃ n : ℕ, basis.coord i (ratVec ℓ x - ratVec ℓ v) = n
      else basis.coord i (ratVec ℓ x - ratVec ℓ v) = 0 := by
    have he : ((intDot (a i) (intVec x) - intDot (a i) (intVec v) : ℤ) : ℚ) =
        ((D i).val : ℚ) * basis.coord i (ratVec ℓ x - ratVec ℓ v) := by
      rw [Int.cast_sub, ha, ha, map_sub, mul_sub]
    have hd : (0 : ℚ) < ((D i).val : ℚ) := by exact_mod_cast (D i).property
    by_cases hi : i.val ∈ T
    · simp only [LinearConstraint.holds, C, hi, decide_true, ite_true]
      constructor
      · rintro ⟨hge, k, hk⟩
        have hkq : ((D i).val : ℚ) * (k : ℚ) =
            ((D i).val : ℚ) * basis.coord i (ratVec ℓ x - ratVec ℓ v) := by
          rw [← he, hk]
          push_cast
          rfl
        have hk' := mul_left_cancel₀ hd.ne' hkq
        have hk₀ : 0 ≤ k := by
          have hprod : (0 : ℤ) ≤ ((D i).val : ℤ) * k := hk ▸ sub_nonneg.mpr hge
          exact nonneg_of_mul_nonneg_right hprod (by exact_mod_cast (D i).property)
        exact ⟨k.toNat, by rw [← hk', ← Int.cast_natCast, Int.toNat_of_nonneg hk₀]⟩
      · rintro ⟨n, hn⟩
        rw [hn] at he
        have hk : intDot (a i) (intVec x) - intDot (a i) (intVec v) = ((D i).val : ℤ) * n := by
          exact_mod_cast he
        exact ⟨sub_nonneg.mp (hk.ge.trans' (by positivity)), ⟨n, hk⟩⟩
    · simp only [LinearConstraint.holds, C, hi, decide_false, Bool.false_eq_true, ite_false]
      rw [← sub_eq_zero (a := intDot _ _), ← Int.cast_eq_zero (α := ℚ), he,
        mul_eq_zero, or_iff_right hd.ne']
  have hchar : (∀ c i, C i = c → c.holds (intVec x)) ↔
      ∀ i, if i.val ∈ T then ∃ n : ℕ, basis.coord i (ratVec ℓ x - ratVec ℓ v) = n
        else basis.coord i (ratVec ℓ x - ratVec ℓ v) = 0 :=
    ⟨fun h i => (htest i).mp (h _ i rfl), fun h _ i hi => hi ▸ (htest i).mpr (h i)⟩
  rw [hchar]
  have hsum (k : B → ℕ) :
      ratVec ℓ (∑ i, k i • i.val) = ∑ i, (k i : ℚ) • basis i := by
    simp only [map_sum, map_nsmul, hbasis, Nat.cast_smul_eq_nsmul]
  constructor
  · rintro ⟨y, hy, rfl⟩
    let _ := hTfin.fintype
    obtain ⟨k, hk⟩ := AddSubmonoid.mem_closure_iff_of_fintype.mp hy
    let f (i : B) := if hi : i.val ∈ T then k ⟨i.val, hi⟩ else 0
    let inc : T ↪ B := ⟨fun i => ⟨i.val, hTB i.property⟩,
      fun i j h => Subtype.ext (congrArg (Subtype.val : B → _) h)⟩
    have hsum' : (∑ i : B, f i • i.val) = y := by
      rw [hk]
      calc
        _ = ∑ i ∈ Finset.univ.map inc, f i • i.val := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi
          have hiT : i.val ∉ T := fun h => hi (Finset.mem_map.mpr
            ⟨⟨i.val, h⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
          simp [f, hiT]
        _ = _ := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun i _ => by simp [inc, f, i.property]
    intro i
    have he : basis.coord i (ratVec ℓ (v +ᵥ y) - ratVec ℓ v) = (f i : ℚ) := by
      rw [vadd_eq_add, map_add, add_sub_cancel_left, ← hsum', hsum, map_sum]
      rw [Finset.sum_eq_single i]
      · simp [Basis.coord_apply, map_smul]
      · intro j _ hj
        simp [Basis.coord_apply, map_smul, hj]
      · simp
    by_cases hi : i.val ∈ T
    · rw [ite_eq_left hi]
      exact ⟨f i, he⟩
    · rw [ite_eq_right hi, he]
      simp [f, hi]
  · intro h
    let k (i : B) := if hi : i.val ∈ T then (Classical.choose (ite_eq_left hi ▸ h i)) else 0
    have hk (i : B) : basis.coord i (ratVec ℓ x - ratVec ℓ v) = k i := by
      by_cases hi : i.val ∈ T
      · dsimp only [k]
        rw [dite_eq_left hi]
        exact Classical.choose_spec (ite_eq_left hi ▸ h i)
      · simpa [k, hi] using h i
    let y := ∑ i : B, k i • i.val
    have hy : y ∈ AddSubmonoid.closure T := by
      apply AddSubmonoid.sum_mem
      intro i _
      by_cases hi : i.val ∈ T
      · exact nsmul_mem (subset_closure hi) _
      · simp [k, hi]
    refine ⟨y, hy, (ratVec_injective ℓ) ?_⟩
    change ratVec ℓ (v + y) = ratVec ℓ x
    have hrepr : (∑ i, (k i : ℚ) • basis i) = ratVec ℓ x - ratVec ℓ v := by
      calc
        _ = ∑ i, basis.repr (ratVec ℓ x - ratVec ℓ v) i • basis i :=
          Finset.sum_congr rfl fun i _ => congrArg (· • basis i) (hk i).symm
        _ = _ := basis.sum_repr _
    rw [map_add, show ratVec ℓ y = _ from hsum k, hrepr]
    abel


private abbrev Halfspace (ℓ : ℕ) := (Fin ℓ → ℤ) × ℤ

private def halfspaceBit {ℓ : ℕ} (c : Halfspace ℓ) (x : Fin ℓ → ℤ) : Bool :=
  decide (intDot c.1 x ≤ c.2)

private theorem intDot_neg {ℓ : ℕ} (a x : Fin ℓ → ℤ) : intDot (-a) x = -intDot a x := by
  simp [intDot, neg_mul, Finset.sum_neg_distrib]

private def chart {ℓ : ℕ} {D : ℕ} (r : Fin ℓ → Fin D) (x : Fin ℓ → ℤ) : Fin ℓ → ℤ :=
  fun j => (r j).val + (D : ℤ) * x j

private theorem intDot_chart {ℓ D : ℕ} (a : Fin ℓ → ℤ) (r : Fin ℓ → Fin D) (x : Fin ℓ → ℤ) :
    intDot a (chart r x) = intDot a (fun j => (r j).val) + (D : ℤ) * intDot a x := by
  simp only [intDot, chart, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem constraint_chart_congr {ℓ D : ℕ} (c : LinearConstraint ℓ)
    (hD : c.modulus.val ∣ D) (r : Fin ℓ → Fin D) (x y : Fin ℓ → ℤ)
    (hl : halfspaceBit (-c.row, -c.bound) (chart r x) =
      halfspaceBit (-c.row, -c.bound) (chart r y))
    (hu : halfspaceBit (c.row, c.bound) (chart r x) =
      halfspaceBit (c.row, c.bound) (chart r y)) :
    c.holds (chart r x) ↔ c.holds (chart r y) := by
  have hle : c.bound ≤ intDot c.row (chart r x) ↔ c.bound ≤ intDot c.row (chart r y) := by
    simp only [halfspaceBit, intDot_neg, neg_le_neg_iff, decide_eq_decide] at hl
    exact hl
  have hge : intDot c.row (chart r x) ≤ c.bound ↔ intDot c.row (chart r y) ≤ c.bound := by
    simpa only [halfspaceBit, decide_eq_decide] using hu
  have hm : (c.modulus.val : ℤ) ∣ (D : ℤ) := by exact_mod_cast hD
  have hdvd (z : Fin ℓ → ℤ) :
      (c.modulus.val : ℤ) ∣ intDot c.row (chart r z) - c.bound ↔
        (c.modulus.val : ℤ) ∣ intDot c.row (fun j => (r j).val) - c.bound := by
    rw [intDot_chart, add_sub_right_comm]
    have hmul := dvd_mul_of_dvd_left hm (intDot c.row z)
    exact ⟨fun h => by simpa only [add_sub_cancel_right] using dvd_sub h hmul,
      fun h => dvd_add h hmul⟩
  by_cases h : c.period
  · simp only [LinearConstraint.holds, h, ite_true, hdvd, hle]
  · simp only [LinearConstraint.holds, h]
    exact ⟨fun he => le_antisymm (hge.mp he.le) (hle.mp he.ge),
      fun he => le_antisymm (hge.mpr he.le) (hle.mpr he.ge)⟩

private def cell {ℓ D : ℕ} (H : Finset (Halfspace ℓ)) (r : Fin ℓ → Fin D)
    (bits : H → Bool) : Set (Fin ℓ → ℤ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∀ h : H, halfspaceBit h.val (chart r x) = bits h}

private theorem intSolution_of_rows {ℓ : ℕ} {ι : Type} [Fintype ι]
    (a : ι → Fin ℓ → ℤ) (rel : ι → LinRel) (c : ι → ℤ) :
    IsIntSolutionSet {x | ∀ i, (rel i).Holds (intDot (a i) x) (c i)} := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, a ∘ e.symm, rel ∘ e.symm, c ∘ e.symm, ?_⟩
  ext x
  exact e.symm.surjective.forall

private theorem cell_solution {ℓ D : ℕ} (H : Finset (Halfspace ℓ)) (r : Fin ℓ → Fin D)
    (bits : H → Bool) : IsIntSolutionSet (cell H r bits) := by
  classical
  let row (h : H) (j : Fin ℓ) : ℤ := D * h.val.1 j
  let c (h : H) : ℤ := h.val.2 - intDot h.val.1 (fun j => (r j).val)
  let a : Fin ℓ ⊕ H → Fin ℓ → ℤ :=
    Sum.elim (fun j => -Pi.single j 1) (fun h => if bits h then row h else -row h)
  let rel : Fin ℓ ⊕ H → LinRel := Sum.elim (fun _ => .le) (fun h => if bits h then .le else .lt)
  let b : Fin ℓ ⊕ H → ℤ := Sum.elim (fun _ => 0) (fun h => if bits h then c h else -c h)
  have he : cell H r bits = {x | ∀ i, (rel i).Holds (intDot (a i) x) (b i)} := by
    ext x
    change ((∀ j, 0 ≤ x j) ∧ ∀ h : H, halfspaceBit h.val (chart r x) = bits h) ↔ _
    rw [Set.mem_ofPred_eq, Sum.forall]
    apply and_congr
    · apply forall_congr'
      intro j
      change 0 ≤ x j ↔ intDot (-Pi.single j 1) x ≤ 0
      rw [intDot_neg]
      have hs : intDot (Pi.single j 1) x = x j := by
        simp [intDot, Pi.single_apply, Finset.sum_ite_eq']
      simp [hs]
    · apply forall_congr'
      intro h
      have hr : intDot (row h) x = (D : ℤ) * intDot h.val.1 x := by
        simp only [intDot, row, Finset.mul_sum, mul_assoc]
      have hle : intDot h.val.1 (chart r x) ≤ h.val.2 ↔ intDot (row h) x ≤ c h := by
        rw [intDot_chart, hr]
        dsimp [c]
        omega
      cases hb : bits h <;>
        simp [a, rel, b, hb, halfspaceBit, hle, LinRel.Holds, intDot_neg]
  rw [he]
  exact intSolution_of_rows _ _ _

private theorem chart_injective {ℓ D : ℕ} (hD : 0 < D) (r : Fin ℓ → Fin D) :
    Function.Injective (chart r) := by
  intro x y he
  funext j
  have hj := congrFun he j
  simp only [chart, add_right_inj] at hj
  exact mul_left_cancel₀ (by exact_mod_cast hD.ne') hj

private theorem chart_emod {ℓ D : ℕ} (r : Fin ℓ → Fin D) (x : Fin ℓ → ℤ) (j : Fin ℓ) :
    chart r x j % D = (r j).val := by
  rw [chart, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (r j).isLt)

private theorem chart_image_linSet {ℓ d D : ℕ} (r : Fin ℓ → Fin D)
    (v : Fin ℓ → ℤ) (w : Fin d → Fin ℓ → ℤ) :
    chart r '' linSet v w = linSet (chart r v) (fun i => (D : ℤ) • w i) := by
  have he (k : Fin d → ℕ) :
      chart r (v + ∑ i, (k i : ℤ) • w i) = chart r v + ∑ i, (k i : ℤ) • ((D : ℤ) • w i) := by
    change (fun j => (r j).val + (D : ℤ) * (v + ∑ i, (k i : ℤ) • w i) j) = _
    change (fun j => (r j).val : Fin ℓ → ℤ) + (D : ℤ) • (v + ∑ i, (k i : ℤ) • w i) = _
    change (fun j => (r j).val : Fin ℓ → ℤ) + (D : ℤ) • (v + ∑ i, (k i : ℤ) • w i) =
      ((fun j => (r j).val : Fin ℓ → ℤ) + (D : ℤ) • v) + _
    have hsum : (D : ℤ) • (∑ i, (k i : ℤ) • w i) = ∑ i, (D : ℤ) • ((k i : ℤ) • w i) :=
      map_sum (LinearMap.lsmul ℤ (Fin ℓ → ℤ) D) _ _
    rw [smul_add, ← add_assoc, hsum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => smul_comm _ _ _)
  ext x
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, he k⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, he k⟩

private theorem linSet_nonneg {ℓ d : ℕ} (v : Fin ℓ → ℤ) (w : Fin d → Fin ℓ → ℤ)
    (h : ∀ x ∈ linSet v w, ∀ j, 0 ≤ x j) :
    (∀ j, 0 ≤ v j) ∧ ∀ i j, 0 ≤ w i j := by
  have hv : ∀ j, 0 ≤ v j := h v ⟨0, by simp⟩
  refine ⟨hv, fun i j => ?_⟩
  by_contra! hn
  let k : Fin d → ℕ := Pi.single i ((v j).toNat + 1)
  have ht := h _ ⟨k, rfl⟩ j
  classical
  have hs : (∑ a : Fin d, (k a : ℤ) • w a) = ((v j).toNat + 1 : ℕ) • w i := by
    rw [Finset.sum_eq_single i]
    · simp only [k, Pi.single_eq_same, natCast_zsmul]
    · intro a _ ha
      simp [k, Pi.single_eq_of_ne ha]
    · simp
  rw [hs, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    Int.toNat_of_nonneg (hv j)] at ht
  have hw : w i j ≤ -1 := by omega
  have hm := mul_le_mul_of_nonneg_left hw (show 0 ≤ v j + 1 by linarith [hv j])
  linarith

/-- A common modulus and a common halfspace partition determine membership in the union. -/
private theorem membership_chart {ℓ D : ℕ} {S : Set (Fin ℓ → ℕ)}
    (T : Finset (Set (Fin ℓ → ℕ))) (hUnion : S = ⋃₀ (T : Set (Set (Fin ℓ → ℕ))))
    (C : T → List (LinearConstraint ℓ))
    (hC : ∀ (t : T) x, x ∈ t.val ↔ ∀ c ∈ C t, c.holds (intVec x))
    (H : Finset (Halfspace ℓ))
    (hD : ∀ t c, c ∈ C t → c.modulus.val ∣ D)
    (hH : ∀ t c, c ∈ C t → (-c.row, -c.bound) ∈ H ∧ (c.row, c.bound) ∈ H)
    (r : Fin ℓ → Fin D) (bits : H → Bool) (x y : Fin ℓ → ℤ)
    (hx : x ∈ cell H r bits) (hy : y ∈ cell H r bits) :
    chart r x ∈ intVec '' S ↔ chart r y ∈ intVec '' S := by
  have hex (z : Fin ℓ → ℤ) (hz : z ∈ cell H r bits) : ∃ n : Fin ℓ → ℕ, intVec n = chart r z := by
    refine ⟨fun j => (chart r z j).toNat, funext fun j => Int.toNat_of_nonneg ?_⟩
    change 0 ≤ (r j).val + (D : ℤ) * z j
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (hz.1 j))
  obtain ⟨a, ha⟩ := hex x hx
  obtain ⟨b, hb⟩ := hex y hy
  have hmem (v : Fin ℓ → ℕ) : intVec v ∈ intVec '' S ↔ v ∈ S := by
    constructor
    · rintro ⟨w, hw, he⟩
      have hwv : w = v := funext fun j => Int.ofNat.inj (congrFun he j)
      exact hwv ▸ hw
    · exact mem_image_of_mem intVec
  rw [← ha, ← hb, hmem, hmem, hUnion]
  simp only [Set.mem_sUnion]
  have hsame (U : Set (Fin ℓ → ℕ)) (hU : U ∈ T) : a ∈ U ↔ b ∈ U := by
    rw [hC ⟨U, hU⟩ a, hC ⟨U, hU⟩ b]
    apply forall_congr'
    intro c
    apply imp_congr_right
    intro hc
    let l : H := ⟨(-c.row, -c.bound), (hH ⟨U, hU⟩ c hc).1⟩
    let u : H := ⟨(c.row, c.bound), (hH ⟨U, hU⟩ c hc).2⟩
    rw [ha, hb]
    have hl : halfspaceBit l.val (chart r x) = halfspaceBit l.val (chart r y) :=
      (hx.2 l).trans (hy.2 l).symm
    have hu : halfspaceBit u.val (chart r x) = halfspaceBit u.val (chart r y) :=
      (hx.2 u).trans (hy.2 u).symm
    exact constraint_chart_congr c (hD ⟨U, hU⟩ c hc) r x y hl hu
  exact ⟨fun ⟨U, hU, haU⟩ => ⟨U, hU, (hsame U hU).mp haU⟩,
    fun ⟨U, hU, hbU⟩ => ⟨U, hU, (hsame U hU).mpr hbU⟩⟩

private theorem exists_residue_cells {ℓ : ℕ} (S : Set (Fin ℓ → ℕ)) (hS : IsSemilinearSet S) :
    ∃ (D : ℕ) (H : Finset (Halfspace ℓ)), 0 < D ∧
      ∀ (r : Fin ℓ → Fin D) (bits : H → Bool) (x y : Fin ℓ → ℤ),
        x ∈ cell H r bits → y ∈ cell H r bits →
          (chart r x ∈ intVec '' S ↔ chart r y ∈ intVec '' S) := by
  classical
  obtain ⟨T, hT, hUnion⟩ := isProperSemilinearSet_iff.mp hS.isProperSemilinearSet
  choose C hC using fun t : T => proper_constraints (hT t.val t.property)
  let F : Finset (LinearConstraint ℓ) := T.attach.biUnion (fun t => (C t).toFinset)
  have hF (t : T) (c : LinearConstraint ℓ) (hc : c ∈ C t) : c ∈ F :=
    Finset.mem_biUnion.mpr ⟨t, Finset.mem_attach _ _, List.mem_toFinset.mpr hc⟩
  let H : Finset (Halfspace ℓ) := F.biUnion (fun c => {(c.row, c.bound), (-c.row, -c.bound)})
  let D := ∏ c ∈ F, c.modulus.val
  have hD : 0 < D := Finset.prod_pos fun c _ => c.modulus.property
  refine ⟨D, H, hD, membership_chart T hUnion C hC H ?_ ?_⟩
  · intro t c hc
    exact Finset.dvd_prod_of_mem _ (hF t c hc)
  · intro t c hc
    exact ⟨Finset.mem_biUnion.mpr ⟨c, hF t c hc, by simp⟩,
      Finset.mem_biUnion.mpr ⟨c, hF t c hc, by simp⟩⟩

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
theorem presburgerDisjoint : PresburgerDisjoint := by
  classical
  intro ℓ S hS
  obtain ⟨D, H, hD, hconst⟩ := exists_residue_cells S hS
  let Tag := (Fin ℓ → Fin D) × (H → Bool)
  let P (t : Tag) := cell H t.1 t.2
  let A (t : Tag) := chart t.1
  let Good := {t : Tag // ∃ z ∈ P t, A t z ∈ intVec '' S}
  -- Retain exactly the cells that meet the set, then apply Fact 4.5 on each cell.
  have hCellSub (t : Good) : A t.val '' P t.val ⊆ intVec '' S := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyS⟩ := t.property
    exact (hconst t.val.1 t.val.2 x y hx hy).mpr hyS
  have hCells : intVec '' S = ⋃ t : Good, A t.val '' P t.val := by
    apply Subset.antisymm ?_ (iUnion_subset hCellSub)
    rintro x ⟨u, hu, rfl⟩
    let z (j : Fin ℓ) : ℤ := (u j : ℤ) / D
    have hD' : (0 : ℤ) < D := by exact_mod_cast hD
    let r (j : Fin ℓ) : Fin D :=
      ⟨((u j : ℤ) % D).toNat, by
        have hn := Int.emod_nonneg (u j) hD'.ne'
        have ht := Int.emod_lt_of_pos (u j) hD'
        exact_mod_cast (Int.toNat_of_nonneg hn).symm ▸ ht⟩
    let t : Tag := ⟨r, fun c => halfspaceBit c.val (intVec u)⟩
    have he : A t z = intVec u := by
      funext j
      change (((u j : ℤ) % D).toNat : ℤ) + (D : ℤ) * ((u j : ℤ) / D) = u j
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hD'.ne')]
      simpa only [mul_comm (a := (D : ℤ))] using Int.emod_add_ediv_mul (u j) D
    have hz : z ∈ P t := ⟨fun j => Int.ediv_nonneg (by positivity) hD'.le,
      fun c => show halfspaceBit c.val (A t z) = halfspaceBit c.val (intVec u) by rw [he]⟩
    exact mem_iUnion.mpr ⟨⟨t, z, hz, he.symm ▸ mem_image_of_mem intVec hu⟩, z, hz, he⟩
  have hTag {t u : Tag} {x y : Fin ℓ → ℤ} (hx : x ∈ P t) (hy : y ∈ P u)
      (he : A t x = A u y) : t = u := by
    have hr : t.1 = u.1 := by
      funext j
      apply Fin.ext
      exact Int.ofNat.inj ((chart_emod t.1 x j).symm.trans
        ((congrArg (fun z : Fin ℓ → ℤ => z j % D) he).trans (chart_emod u.1 y j)))
    have hb : t.2 = u.2 := by
      funext c
      exact (hx.2 c).symm.trans ((congrArg (halfspaceBit c.val) he).trans (hy.2 c))
    exact Prod.ext hr hb
  have hsol (t : Good) := fact45 (P t.val) (cell_solution H t.val.1 t.val.2)
  choose n d v w hLI hCover hDisj using hsol
  let I := Σ t : Good, Fin (n t)
  let piece (i : I) := linSet (A i.1.val (v i.1 i.2)) (fun j => (D : ℤ) • w i.1 i.2 j)
  have hPiece (i : I) : piece i = A i.1.val '' linSet (v i.1 i.2) (w i.1 i.2) :=
    (chart_image_linSet _ _ _).symm
  have hSub (i : I) : linSet (v i.1 i.2) (w i.1 i.2) ⊆ P i.1.val := by
    rw [hCover i.1]
    exact subset_iUnion (fun j => linSet (v i.1 j) (w i.1 j)) i.2
  have hEvery (i : I) : piece i ⊆ intVec '' S := by
    rw [hPiece]
    exact (Set.image_mono (hSub i)).trans (hCellSub i.1)
  have hAll : intVec '' S = ⋃ i : I, piece i := by
    apply Subset.antisymm ?_ (iUnion_subset hEvery)
    rw [hCells]
    refine iUnion_subset fun t => ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hCover t] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    exact ⟨⟨t, i⟩, (hPiece ⟨t, i⟩).symm ▸ mem_image_of_mem _ hi⟩
  have hPair : Pairwise fun i j : I => Disjoint (piece i) (piece j) := by
    rintro ⟨t, i⟩ ⟨u, j⟩ hne
    rw [hPiece, hPiece, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have htu : u = t := Subtype.ext (hTag (hSub ⟨u, j⟩ hy) (hSub ⟨t, i⟩ hx) he)
    subst u
    have hxy := chart_injective hD t.val.1 he
    exact Set.disjoint_left.mp (hDisj t (fun h => hne (congrArg (Sigma.mk t) h))) hx (hxy ▸ hy)
  have hpos (i : I) := linSet_nonneg _ _ (fun x hx j => by
    obtain ⟨z, _, rfl⟩ := hEvery i hx
    exact Int.natCast_nonneg _)
  let vNat (i : I) (j : Fin ℓ) := (A i.1.val (v i.1 i.2) j).toNat
  let wNat (i : I) (a : Fin (d i.1 i.2)) (j : Fin ℓ) := ((D : ℤ) * w i.1 i.2 a j).toNat
  have hv (i : I) : intVec (vNat i) = A i.1.val (v i.1 i.2) :=
    funext fun j => Int.toNat_of_nonneg ((hpos i).1 j)
  have hw (i : I) : intVec ∘ wNat i = fun a => (D : ℤ) • w i.1 i.2 a := by
    funext a j
    exact Int.toNat_of_nonneg ((hpos i).2 a j)
  let _ : Fintype I := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i => d (e i).1 (e i).2, vNat ∘ e, fun i => wNat (e i), ?_, ?_, ?_⟩
  · intro i
    rw [hw]
    exact (hLI (e i).1 (e i).2).map' (LinearMap.lsmul ℤ _ D)
      (LinearMap.ker_eq_bot.mpr (LinearMap.lsmul_injective (by exact_mod_cast hD.ne')))
  · simp only [Function.comp_apply, hv, hw, hAll]
    exact (e.surjective.iUnion_comp piece).symm
  · intro i j hij
    simp only [Function.comp_apply, hv, hw]
    exact hPair (e.injective.ne hij)

end SpecializingHK.PaperII.Section4
