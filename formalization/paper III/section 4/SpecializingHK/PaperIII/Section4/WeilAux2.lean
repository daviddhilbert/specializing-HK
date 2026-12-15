import SpecializingHK.PaperIII.Section4.Exp
import FourierSection3.BoundedIntegrable
import FourierSection2.BoundedLinearMaps

/-!
# Auxiliary lemmas for `Section4.Weil`: `weilObject`, `weilFn`, coset fibres, and cutoffs

For `c ∈ k((t))` and `ρ ∈ ℚ`, this file constructs:

* `weilSet`, `weilDefSet`, `weilDefSet_proper`, and `weilObject_aux`: the object
  `{(d, x) | v(x) ≥ ρ, v(d - c x²/2) > 0}` of `μVF^⋄[1 + 1]` over `K` with zero labels and
  trivial volume form `1` (additively `0`).
* `weilRep`, `weilFun`, `weilFun_firstInv`, `weilIRep`, `weilFn_aux`: the function
  `x ↦ 𝟙_{v(x) ≥ ρ}(x) exp(c x²/2)` in `IFn L.SetK 1` represented by `weilObject_aux`.
* `weilPintRep`: the partial integral representative over `x` (a representative on `VF^1` in the
  phase variable `d`), its coset-fibre invariance (`weilPintRep_cosetFibres`), and a general
  box/cutoff criterion (`weilPintRep_worksB`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-! ### Valuation helpers in `VF M` -/

section ValHelpers

omit [CharZero (VF M)] in
/-- Every finite value `γ : Gamma M` is strictly less than `vfValue 0 = ∞`. -/
theorem lt_vfValue_zero_w (γ : Gamma M) : γ.val < vfValue (0 : VF M) := by
  have h0 : vfValue (0 : VF M) = Values.infinity :=
    Values.vf_value_zero.trans Values.infinity_eq_zero.symm
  rw [h0]
  exact lt_of_le_of_ne (Values.le_infinity _) γ.property

omit [CharZero (VF M)] in
/-- `vfValue x = (vfFiniteValue x hx).val` for every nonzero `x : VF M`. -/
theorem vfValue_eq_vfFiniteValue_val {x : VF M} (hx : x ≠ 0) :
    vfValue x = (PaperI.Section4.vfFiniteValue x hx).val := rfl

omit [CharZero (VF M)] in
/-- `vfValue (L.ι c) = (L.vt ^ c.order).val` for every nonzero `c : LaurentSeries k`. -/
theorem vfValue_ι {c : LaurentSeries k} (hc : c ≠ 0) :
    vfValue (L.ι c) = (L.vt ^ c.order).val := by
  have hc' : L.ι c ≠ 0 := (map_ne_zero L.ι).mpr hc
  have hfv : PaperI.Section4.vfFiniteValue (L.ι c) hc' = L.vt ^ c.order :=
    (PaperI.Section4.vfFiniteValue_eq_zpow_iff hc' L.t_ne_zero c.order).mpr (L.val_ι c hc)
  rw [vfValue_eq_vfFiniteValue_val hc', hfv]

omit [CharZero (VF M)] in
/-- `(L.ratValue c.order).val ≤ vfValue (L.ι c)` for every `c : LaurentSeries k` (including `0`). -/
theorem ratValue_order_le_vfValue_ι (c : LaurentSeries k) :
    (L.ratValue c.order).val ≤ vfValue (L.ι c) := by
  rw [L.ratValue_intCast_v c.order]
  by_cases hc : c = 0
  · subst hc
    rw [map_zero]
    exact (lt_vfValue_zero_w _).le
  · rw [L.vfValue_ι hc]

omit [CharZero (VF M)] in
include L in
/-- In characteristic zero, `vfValue (2 : VF M) = 1`. -/
theorem vfValue_two : vfValue (2 : VF M) = (1 : Gamma M).val := by
  have h2 : (2 : VF M) = L.ι (HahnSeries.C (2 : k)) := by
    rw [map_ofNat, map_ofNat]
  have hc0 : (HahnSeries.C (2 : k) : LaurentSeries k) ≠ 0 :=
    HahnSeries.C_ne_zero two_ne_zero
  rw [h2, L.vfValue_ι hc0, HahnSeries.order_C, zpow_zero]

omit [CharZero (VF M)] in
include L in
/-- Dividing by `2` preserves `vfValue`. -/
theorem vfValue_div_two (z : VF M) : vfValue (z / 2) = vfValue z := by
  have h20 : (2 : VF M) ≠ 0 := by
    have h2 : (2 : VF M) = L.ι (HahnSeries.C (2 : k)) := by rw [map_ofNat, map_ofNat]
    rw [h2]
    exact (map_ne_zero L.ι).mpr (HahnSeries.C_ne_zero two_ne_zero)
  have hmul := vfValue_mul_eq (z / 2) (2 : VF M)
  rw [div_mul_cancel₀ z h20, L.vfValue_two] at hmul
  rw [hmul, Values.gamma_val_one, mul_one]

omit [CharZero (VF M)] in
/-- Lower bound on `vfValue (a * b)` from lower bounds on `vfValue a` and `vfValue b`. -/
theorem le_vfValue_mul {a b : VF M} {α β : Gamma M}
    (ha : α.val ≤ vfValue a) (hb : β.val ≤ vfValue b) :
    (α * β).val ≤ vfValue (a * b) := by
  rw [vfValue_mul_eq]
  exact mul_le_mul' ha hb

omit [CharZero (VF M)] in
/-- Strict lower bound on `vfValue (a * b)` from `α ≤ v(a)` and `β < v(b)`. -/
theorem lt_vfValue_mul_of_le_lt {a b : VF M} {α β : Gamma M}
    (ha : α.val ≤ vfValue a) (hb : β.val < vfValue b) :
    (α * β).val < vfValue (a * b) := by
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_mul]; exact lt_vfValue_zero_w _
  by_cases hb0 : b = 0
  · subst hb0; rw [mul_zero]; exact lt_vfValue_zero_w _
  rw [vfValue_eq_vfFiniteValue_val ha0] at ha
  rw [vfValue_eq_vfFiniteValue_val hb0] at hb
  have hfa : α ≤ PaperI.Section4.vfFiniteValue a ha0 := ha
  have hfb : β < PaperI.Section4.vfFiniteValue b hb0 := hb
  have hmul_val : vfValue (a * b) =
      (PaperI.Section4.vfFiniteValue a ha0 * PaperI.Section4.vfFiniteValue b hb0).val := by
    rw [vfValue_mul_eq, vfValue_eq_vfFiniteValue_val ha0, vfValue_eq_vfFiniteValue_val hb0]
    rfl
  rw [hmul_val]
  exact show α * β < PaperI.Section4.vfFiniteValue a ha0 * PaperI.Section4.vfFiniteValue b hb0 from
    mul_lt_mul_of_le_of_lt hfa hfb

omit [CharZero (VF M)] in
/-- Strict lower bound on `vfValue (a * b)` from `α < v(a)` and `β ≤ v(b)`. -/
theorem lt_vfValue_mul_of_lt_le {a b : VF M} {α β : Gamma M}
    (ha : α.val < vfValue a) (hb : β.val ≤ vfValue b) :
    (α * β).val < vfValue (a * b) := by
  rw [mul_comm α β, mul_comm a b]
  exact lt_vfValue_mul_of_le_lt hb ha

omit [CharZero (VF M)] in
/-- Strict ultrametric inequality for addition: `γ < v(a)` and `γ < v(b)` imply `γ < v(a + b)`. -/
theorem lt_vfValue_add {a b : VF M} {γ : Gamma M}
    (ha : γ.val < vfValue a) (hb : γ.val < vfValue b) :
    γ.val < vfValue (a + b) :=
  lt_of_lt_of_le (lt_min ha hb) (Bounded.min_le_value_add a b)

omit [CharZero (VF M)] in
/-- Non-strict ultrametric inequality for addition: `γ ≤ v(a)` and `γ ≤ v(b)` imply `γ ≤ v(a + b)`. -/
theorem le_vfValue_add {a b : VF M} {γ : Gamma M}
    (ha : γ.val ≤ vfValue a) (hb : γ.val ≤ vfValue b) :
    γ.val ≤ vfValue (a + b) :=
  (le_min ha hb).trans (Bounded.min_le_value_add a b)

omit [CharZero (VF M)] in
/-- `vfValue (-a) = vfValue a`. -/
theorem vfValue_neg_eq (a : VF M) : vfValue (-a) = vfValue a :=
  SpecialTransformations.Section9.vfValue_neg a

end ValHelpers

/-! ### Construction of `weilObject_aux` -/

section WeilObject

/-- The underlying subset `{(d, x) | v(x) ≥ ρ, v(d - c x²/2) > 0}` of `VF^{1 + 1}`. -/
def weilSet (c : LaurentSeries k) (ρ : ℚ) : Set (Fin (1 + 1) → VF M) :=
  {p | (L.ratValue ρ).val ≤ vfValue (p 1) ∧
    (1 : Gamma M).val < vfValue (p 0 - L.ι c * (p 1) ^ 2 / 2)}

/-- `vfValues '' L.weilSet c ρ` is definable over `K` in `LRV`. -/
theorem weilSet_definable (c : LaurentSeries k) (ρ : ℚ) :
    (L.S.base : Set M).Definable LRV (vfValues '' L.weilSet c ρ) := by
  let halfC : LaurentSeries k := c * HahnSeries.C ((2 : k)⁻¹)
  let a : VF M := L.ι halfC
  have haS : a.val ∈ (L.S.base : Set M) := (L.base_vf a).mpr ⟨halfC, rfl⟩
  have ha_eq : ∀ x : VF M, a * (x * x) = L.ι c * x ^ 2 / 2 := by
    intro x
    have h2 : (2 : VF M) = L.ι (HahnSeries.C (2 : k)) := by rw [map_ofNat, map_ofNat]
    have hinv : L.ι (HahnSeries.C ((2 : k)⁻¹)) = (2 : VF M)⁻¹ := by
      have h20 : (2 : VF M) ≠ 0 := by
        rw [h2]; exact (map_ne_zero L.ι).mpr (HahnSeries.C_ne_zero two_ne_zero)
      apply mul_right_cancel₀ h20
      rw [inv_mul_cancel₀ h20, h2, ← map_mul, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one,
        map_one]
    change L.ι (c * HahnSeries.C ((2 : k)⁻¹)) * (x * x) = _
    rw [map_mul, hinv, sq, div_eq_mul_inv]
    ring
  -- Map 1: `z ↦ ![z 1]` (extracts `x`).
  let f1 : (Fin (1 + 1) → M) → (Fin 1 → M) := fun z _ => z 1
  have hf1 : (L.S.base : Set M).DefinableMap LRV f1 := fun _ => Set.DefinableFun.proj LRV
  -- Map 2: `z ↦ ![z 0 + -(a * (z 1 * z 1))]` (extracts `d - c x²/2`).
  let f2 : (Fin (1 + 1) → M) → (Fin 1 → M) :=
    fun z _ => iVFAdd (z 0) (iVFNeg (iVFMul a.val (iVFMul (z 1) (z 1))))
  have hf2 : (L.S.base : Set M).DefinableMap LRV f2 := by
    intro _
    refine (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfAdd)).comp
      (show (L.S.base : Set M).DefinableMap LRV
          (fun z : Fin (1 + 1) → M => ![z 0, iVFNeg (iVFMul a.val (iVFMul (z 1) (z 1)))]) from ?_)
    intro i
    fin_cases i
    · exact Set.DefinableFun.proj LRV
    · refine (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfNeg)).comp
        (show (L.S.base : Set M).DefinableMap LRV
            (fun z : Fin (1 + 1) → M => ![iVFMul a.val (iVFMul (z 1) (z 1))]) from ?_)
      intro j
      fin_cases j
      refine (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfMul)).comp
        (show (L.S.base : Set M).DefinableMap LRV
            (fun z : Fin (1 + 1) → M => ![a.val, iVFMul (z 1) (z 1)]) from ?_)
      intro l
      fin_cases l
      · exact LRV.definableFun_const _ haS
      · refine (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfMul)).comp
          (show (L.S.base : Set M).DefinableMap LRV
              (fun z : Fin (1 + 1) → M => ![z 1, z 1]) from ?_)
        intro r
        fin_cases r <;> exact Set.DefinableFun.proj LRV
  have hVF : (L.S.base : Set M).Definable LRV (vfValues '' (Set.univ : Set (Fin (1 + 1) → VF M))) := by
    convert SpecialTransformations.Section8.vfRawUniverse_definable (L.S.base : Set M) (1 + 1) using 1
    ext z
    simp only [Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨p, rfl⟩ i; exact (p i).property
    · intro hz; exact ⟨fun i => ⟨z i, hz i⟩, rfl⟩
  have hC1 : (L.S.base : Set M).Definable LRV
      (f1 ⁻¹' (vfValues '' Bounded.closedDiscSet (L.ratValue ρ))) :=
    (Bounded.closedDiscSet_definable (L.gammaNamed_ratValue ρ)).preimage_map hf1
  have hC2 : (L.S.base : Set M).Definable LRV
      (f2 ⁻¹' (vfValues '' Bounded.openDiscSet (1 : Gamma M))) :=
    (Bounded.openDiscSet_definable (Bounded.gammaNamed_one L.hc (L.S.base : Set M))).preimage_map hf2
  convert (hVF.inter (hC1.inter hC2)) using 1
  ext z
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨p, rfl⟩, ⟨fun _ => p 1, h1, rfl⟩, ⟨fun _ => p 0 - L.ι c * (p 1) ^ 2 / 2, h2, ?_⟩⟩
    funext i
    fin_cases i
    change (p 0 - L.ι c * (p 1) ^ 2 / 2).val =
      iVFAdd (p 0).val (iVFNeg (iVFMul a.val (iVFMul (p 1).val (p 1).val)))
    rw [← ha_eq (p 1), sub_eq_add_neg]
    rfl
  · rintro ⟨⟨p, rfl⟩, ⟨q1, hq1, h1eq⟩, ⟨q2, hq2, h2eq⟩⟩
    have hq1_eq : q1 0 = p 1 := Subtype.ext (congrFun h1eq 0)
    have hq2_eq : q2 0 = p 0 - L.ι c * (p 1) ^ 2 / 2 := by
      apply Subtype.ext
      have h := congrFun h2eq 0
      change (q2 0).val = iVFAdd (p 0).val (iVFNeg (iVFMul a.val (iVFMul (p 1).val (p 1).val))) at h
      rw [h, ← ha_eq (p 1), sub_eq_add_neg]
      rfl
    refine ⟨p, ⟨?_, ?_⟩, rfl⟩
    · rw [← hq1_eq]; exact hq1
    · rw [← hq2_eq]; exact hq2

/-- `weilSet c ρ` as a definable set in `rawMixedSpace (1 + 1) 0` over `K`. -/
def weilDefSet (c : LaurentSeries k) (ρ : ℚ) :
    DefSet (rawMixedSpace (M := M) (1 + 1) 0) (L.S.base : Set M) :=
  ⟨{p | p.1 ∈ L.weilSet c ρ}, Bounded.mixed_vf_definable (L.weilSet_definable c ρ)⟩

/-- `weilDefSet c ρ` is proper invariant over `K`. -/
theorem weilDefSet_proper (c : LaurentSeries k) (ρ : ℚ) :
    ProperInvariant (L.S.base : Set M) (L.weilDefSet c ρ).carrier := by
  refine ⟨(L.weilDefSet c ρ).definable, ?_, ⟨1, fun _ _ i => i.elim0⟩, ?_⟩
  · -- `vfBounded`
    let γ0 : Gamma M := min (L.ratValue ρ) (min 1 (L.ratValue (c.order + 2 * ρ)))
    refine ⟨γ0, ?_⟩
    rintro ⟨p, _⟩ ⟨h1, h2⟩ i
    fin_cases i
    · -- Coordinate `0`: `d = (d - c x²/2) + c x²/2`.
      have hc : (L.ratValue c.order).val ≤ vfValue (L.ι c) := L.ratValue_order_le_vfValue_ι c
      have hsq : (L.ratValue (2 * ρ)).val ≤ vfValue ((p 1) ^ 2) := by
        rw [sq, two_mul, L.ratValue_add]
        exact le_vfValue_mul h1 h1
      have hterm : (L.ratValue (c.order + 2 * ρ)).val ≤ vfValue (L.ι c * (p 1) ^ 2 / 2) := by
        rw [L.vfValue_div_two, L.ratValue_add]
        exact le_vfValue_mul hc hsq
      have hmin : (min (1 : Gamma M) (L.ratValue (c.order + 2 * ρ))).val ≤ vfValue (p 0) := by
        have hdeq : p 0 = (p 0 - L.ι c * (p 1) ^ 2 / 2) + L.ι c * (p 1) ^ 2 / 2 := by ring
        rw [hdeq]
        exact le_vfValue_add ((min_le_left _ _).trans h2.le) ((min_le_right _ _).trans hterm)
      exact (min_le_right _ _).trans hmin
    · -- Coordinate `1`: `v(x) ≥ ρ`.
      exact (min_le_left _ _).trans h1
  · -- `radii`: invariant under `Congruent ![1, L.ratValue q]` for sufficiently large `q : ℚ`.
    intro _
    let q : ℚ := max (max ρ 0) (max (-(c.order : ℚ) - ρ) (-(c.order : ℚ)))
    let α : Fin (1 + 1) → Gamma M := ![1, L.ratValue q]
    have hq_ρ : ρ ≤ q := (le_max_left _ _).trans (le_max_left _ _)
    have hq_0 : 0 ≤ q := (le_max_right _ _).trans (le_max_left _ _)
    have hq_mix : 0 ≤ (c.order : ℚ) + ρ + q := by
      have : -(c.order : ℚ) - ρ ≤ q := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have hq_sq : 0 ≤ (c.order : ℚ) + 2 * q := by
      have : -(c.order : ℚ) ≤ q := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    refine ⟨α, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact (Bounded.gammaNamed_one L.hc (L.S.base : Set M)).mono Set.subset_union_left
      · exact (L.gammaNamed_ratValue q).mono Set.subset_union_left
    · have key : ∀ a b : Fin (1 + 1) → VF M, Congruent α a b → a ∈ L.weilSet c ρ → b ∈ L.weilSet c ρ := by
        intro a b hab ⟨ha1, ha2⟩
        have hδ : (1 : Gamma M).val < vfValue (b 0 - a 0) := by
          rw [show b 0 - a 0 = -(a 0 - b 0) by ring, vfValue_neg_eq]
          exact hab 0
        have hε : (L.ratValue q).val < vfValue (b 1 - a 1) := by
          rw [show b 1 - a 1 = -(a 1 - b 1) by ring, vfValue_neg_eq]
          exact hab 1
        have hε_ρ : (L.ratValue ρ).val ≤ vfValue (b 1 - a 1) :=
          (show (L.ratValue ρ).val ≤ (L.ratValue q).val from
            L.ratValue_strictMono.monotone hq_ρ).trans hε.le
        refine ⟨?_, ?_⟩
        · rw [show b 1 = a 1 + (b 1 - a 1) by ring]
          exact le_vfValue_add ha1 hε_ρ
        · have hc : (L.ratValue c.order).val ≤ vfValue (L.ι c) := L.ratValue_order_le_vfValue_ι c
          have h1_le_mix : (1 : Gamma M) ≤ L.ratValue ((c.order : ℚ) + ρ + q) := by
            rw [← L.ratValue_zero]
            exact L.ratValue_strictMono.monotone hq_mix
          have h1_le_sq : (1 : Gamma M) ≤ L.ratValue ((c.order : ℚ) + 2 * q) := by
            rw [← L.ratValue_zero]
            exact L.ratValue_strictMono.monotone hq_sq
          have hcross : (1 : Gamma M).val < vfValue (-(L.ι c * a 1 * (b 1 - a 1))) := by
            rw [vfValue_neg_eq]
            have hca : (L.ratValue ((c.order : ℚ) + ρ)).val ≤ vfValue (L.ι c * a 1) := by
              rw [L.ratValue_add]
              exact le_vfValue_mul hc ha1
            have hlt := lt_vfValue_mul_of_le_lt hca hε
            rw [← L.ratValue_add] at hlt
            exact lt_of_le_of_lt (show (1 : Gamma M).val ≤ _ from h1_le_mix) hlt
          have hquad : (1 : Gamma M).val < vfValue (-(L.ι c * (b 1 - a 1) ^ 2 / 2)) := by
            rw [vfValue_neg_eq, L.vfValue_div_two, sq]
            have hε2 : (L.ratValue (2 * q)).val < vfValue ((b 1 - a 1) * (b 1 - a 1)) := by
              rw [two_mul, L.ratValue_add]
              exact lt_vfValue_mul_of_le_lt hε.le hε
            have hlt := lt_vfValue_mul_of_le_lt hc hε2
            rw [← L.ratValue_add] at hlt
            exact lt_of_le_of_lt (show (1 : Gamma M).val ≤ _ from h1_le_sq) hlt
          have hdecomp : b 0 - L.ι c * (b 1) ^ 2 / 2 =
              ((a 0 - L.ι c * (a 1) ^ 2 / 2) + (b 0 - a 0)) +
                (-(L.ι c * a 1 * (b 1 - a 1)) + -(L.ι c * (b 1 - a 1) ^ 2 / 2)) := by
            have h20 : (2 : VF M) ≠ 0 := by
              have h2 : (2 : VF M) = L.ι (HahnSeries.C (2 : k)) := by rw [map_ofNat, map_ofNat]
              rw [h2]; exact (map_ne_zero L.ι).mpr (HahnSeries.C_ne_zero two_ne_zero)
            field_simp [h20]
            ring
          rw [hdecomp]
          exact lt_vfValue_add (lt_vfValue_add ha2 hδ) (lt_vfValue_add hcross hquad)
      exact fun a b hab => ⟨key a b hab, key b a hab.symm⟩

/-- Auxiliary construction of `weilObject`. -/
def weilObject_aux (c : LaurentSeries k) (ρ : ℚ) :
    VFObject (M := M) (L.S.base : Set M) (1 + 1) :=
  L.formZeroObjectN (L.weilDefSet c ρ) (L.weilDefSet_proper c ρ)

/-- Membership characterization of `weilObject_aux c ρ`. -/
theorem weilObject_aux_mem (c : LaurentSeries k) (ρ : ℚ) (d x : VF M) :
    (∃ s, (![d, x], s) ∈ (L.weilObject_aux c ρ).carrier.carrier) ↔
      (L.ratValue ρ).val ≤ vfValue x ∧
        (1 : Gamma M).val < vfValue (d - L.ι c * x ^ 2 / 2) :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩

/-- `weilObject_aux c ρ` has zero `RV`-labels. -/
theorem weilObject_aux_labels (c : LaurentSeries k) (ρ : ℚ) :
    (L.weilObject_aux c ρ).labels = 0 := rfl

/-- `weilObject_aux c ρ` has constant volume form `1` (additively `0`). -/
theorem weilObject_aux_form (c : LaurentSeries k) (ρ : ℚ) (z : (L.weilObject_aux c ρ).carrier) :
    gammaMapValue (L.weilObject_aux c ρ).form z = 1 := rfl

end WeilObject

/-! ### Construction of `weilFn_aux` and its partial integral representative -/

section WeilFn

/-- The representative `⟨[⟨0, L.weilObject_aux c ρ⟩], []⟩` on `VF^{1 + 1}`. -/
def weilRep (c : LaurentSeries k) (ρ : ℚ) : Bounded.Rep (M := M) (L.S.base : Set M) (1 + 1) :=
  ⟨[⟨0, L.weilObject_aux c ρ⟩], []⟩

/-- The underlying function in `L.SetK.Fun (1 + 1)`. -/
def weilFun (c : LaurentSeries k) (ρ : ℚ) : L.SetK.Fun (1 + 1) :=
  Quotient.mk _ (L.weilRep c ρ)

/-- `weilFun` is invariant under `𝔪` in its first (phase) coordinate. -/
theorem weilFun_firstInv (c : LaurentSeries k) (ρ : ℚ) :
    FirstInv L.SetK mmSet (L.weilFun c ρ) := by
  intro d d' x hd
  let p := Fin.append d x
  let p' := Fin.append d' x
  let X : VFObject (M := M) (L.S.base : Set M) ((1 + 1) + 0) := L.weilObject_aux c ρ
  have hval : ∀ q : Fin (1 + 1) → VF M,
      Setting.Fun.value L.SetK (L.weilFun c ρ) q =
        Bounded.valueAt (n := 1 + 1) (k := 0) L.hc (ModelValueGroup M) X q := by
    intro q
    change (Bounded.valueAt (n := 1 + 1) (k := 0) L.hc (ModelValueGroup M) X q + 0) - 0 = _
    simp
  rw [hval p, hval p']
  show Bounded.baseChangeKRC L.hc (ModelValueGroup M) Set.subset_union_left
      (Bounded.toKRC L.hc (ModelValueGroup M) _
        (Bounded.cls L.hc (Bounded.fibreObject (n := 1 + 1) (k := 0) X p))) =
    Bounded.baseChangeKRC L.hc (ModelValueGroup M) Set.subset_union_right
      (Bounded.toKRC L.hc (ModelValueGroup M) _
        (Bounded.cls L.hc (Bounded.fibreObject (n := 1 + 1) (k := 0) X p')))
  rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChangeKRC_toKRC,
    Bounded.baseChange_cls, Bounded.baseChange_cls]
  congr 2
  refine Bounded.obj_ext rfl ?_ (fun _ _ _ => rfl)
  rintro ⟨y, s⟩
  have hp_eq : Fin.append p y = ![d 0, x 0] := by
    funext i; fin_cases i <;> rfl
  have hp'_eq : Fin.append p' y = ![d' 0, x 0] := by
    funext i; fin_cases i <;> rfl
  change (Fin.append p y, s) ∈ X.carrier.carrier ↔ (Fin.append p' y, s) ∈ X.carrier.carrier
  rw [hp_eq, hp'_eq]
  change ((L.ratValue ρ).val ≤ vfValue (x 0) ∧
      (1 : Gamma M).val < vfValue (d 0 - L.ι c * (x 0) ^ 2 / 2)) ↔
    ((L.ratValue ρ).val ≤ vfValue (x 0) ∧
      (1 : Gamma M).val < vfValue (d' 0 - L.ι c * (x 0) ^ 2 / 2))
  exact and_congr_right fun _ => sub_mem_mmSet_iff hd

/-- The integrable-function representative `weilIRep : IRep L.SetK 1`. -/
def weilIRep (c : LaurentSeries k) (ρ : ℚ) : IRep L.SetK 1 :=
  ⟨L.weilFun c ρ, L.weilFun_firstInv c ρ⟩

/-- Auxiliary construction of `weilFn`. -/
def weilFn_aux (c : LaurentSeries k) (ρ : ℚ) : IFn L.SetK 1 :=
  Submodule.Quotient.mk (L.weilIRep c ρ)

/-- The partial integral representative `Bounded.Rep.pint (L.weilRep c ρ)` on `VF^1`. -/
def weilPintRep (c : LaurentSeries k) (ρ : ℚ) : Bounded.Rep (M := M) (L.S.base : Set M) 1 :=
  Bounded.Rep.pint (L.weilRep c ρ)

/-- The single object in `weilPintRep`. -/
def weilPintObj (c : LaurentSeries k) (ρ : ℚ) : VFObject (M := M) (L.S.base : Set M) (1 + (1 + 0)) :=
  Bounded.permObj (finCongr (Nat.add_assoc 1 1 0)) (L.weilObject_aux c ρ)

/-- Membership characterization of `weilPintObj c ρ`. -/
theorem weilPintObj_mem (c : LaurentSeries k) (ρ : ℚ) (p : Fin (1 + (1 + 0)) → VF M)
    (s : Fin (L.weilPintObj c ρ).labels → DiamondIntegral.Section2.RVInfinity M) :
    (p, s) ∈ (L.weilPintObj c ρ).carrier.carrier ↔
      (L.ratValue ρ).val ≤ vfValue (p 1) ∧
        (1 : Gamma M).val < vfValue (p 0 - L.ι c * (p 1) ^ 2 / 2) :=
  Iff.rfl

/-- The partial integral of `weilFun` is represented by `weilPintRep`. -/
theorem leb_weilFun_eq (c : LaurentSeries k) (ρ : ℚ) :
    leb (S := L.SetK) (L.weilIRep c ρ).1 = Quotient.mk _ (L.weilPintRep c ρ) := rfl

/-- `weilPintRep` has fibres depending only on the coset modulo `𝔪`. -/
theorem weilPintRep_cosetFibres (c : LaurentSeries k) (ρ : ℚ) :
    L.CosetFibres (L.weilPintRep c ρ) := by
  intro X hX d d' hd
  have hX' : X = ⟨1 + 0, L.weilPintObj c ρ⟩ := by
    simpa [weilPintRep, Bounded.Rep.pint, Bounded.HomRep.pint, weilRep, weilPintObj] using hX
  subst hX'
  refine Bounded.obj_ext rfl ?_ (fun _ _ _ => rfl)
  rintro ⟨y, s⟩
  change (Fin.append d y, s) ∈ (L.weilPintObj c ρ).carrier.carrier ↔
    (Fin.append d' y, s) ∈ (L.weilPintObj c ρ).carrier.carrier
  rw [L.weilPintObj_mem, L.weilPintObj_mem]
  have hd0 : Fin.append d y 0 = d 0 := rfl
  have hd'0 : Fin.append d' y 0 = d' 0 := rfl
  have hy1 : Fin.append d y 1 = y 0 := rfl
  have hy'1 : Fin.append d' y 1 = y 0 := rfl
  rw [hd0, hd'0, hy1, hy'1]
  exact and_congr_right fun _ => sub_mem_mmSet_iff hd

/-- Cutoff criterion for `weilPintRep` with phase box `Box.const 1 0 1 _` (`h = 0`). -/
theorem weilPintRep_worksB (c : LaurentSeries k) (ρ : ℚ) (l' N : ℤ)
    (hlN : l' < N) (hlρ : (l' : ℚ) ≤ ρ) (hρN : ρ ≤ (N : ℚ))
    (hsupp : 0 ≤ (c.order : ℚ) + 2 * ρ)
    (hmix : 0 < (c.order : ℚ) + ρ + (N : ℚ))
    (hquad : 0 < (c.order : ℚ) + 2 * (N : ℚ)) :
    L.WorksB (L.weilPintRep c ρ) (Box.const 1 (-(0 : ℕ) : ℤ) 1 (by omega)) l' N := by
  intro X hX
  have hX' : X = ⟨1 + 0, L.weilPintObj c ρ⟩ := by
    simpa [weilPintRep, Bounded.Rep.pint, Bounded.HomRep.pint, weilRep, weilPintObj] using hX
  subst hX'
  have hc : (L.ratValue c.order).val ≤ vfValue (L.ι c) := L.ratValue_order_le_vfValue_ι c
  refine ⟨hlN, ?_, ?_⟩
  · -- Support bounds: `v(d) ≥ 0` and `v(x) ≥ l'`.
    rintro ⟨p, s⟩ hp
    rw [L.weilPintObj_mem] at hp
    rcases hp with ⟨hx, hd⟩
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      change (L.vt ^ (0 : ℤ)).val ≤ vfValue (p 0)
      rw [zpow_zero]
      have hsq : (L.ratValue (2 * ρ)).val ≤ vfValue ((p 1) ^ 2) := by
        rw [sq, two_mul, L.ratValue_add]
        exact le_vfValue_mul hx hx
      have hterm : (1 : Gamma M).val ≤ vfValue (L.ι c * (p 1) ^ 2 / 2) := by
        rw [L.vfValue_div_two]
        have hle := le_vfValue_mul hc hsq
        rw [← L.ratValue_add] at hle
        have h0 : (1 : Gamma M) ≤ L.ratValue ((c.order : ℚ) + 2 * ρ) := by
          rw [← L.ratValue_zero]
          exact L.ratValue_strictMono.monotone hsupp
        exact (show (1 : Gamma M).val ≤ (L.ratValue ((c.order : ℚ) + 2 * ρ)).val from h0).trans hle
      rw [show p 0 = (p 0 - L.ι c * (p 1) ^ 2 / 2) + L.ι c * (p 1) ^ 2 / 2 by ring]
      exact le_vfValue_add hd.le hterm
    · intro i
      fin_cases i
      change (L.vt ^ l').val ≤ vfValue (p 1)
      rw [← L.ratValue_intCast_v l']
      exact (show (L.ratValue l').val ≤ (L.ratValue ρ).val from
        L.ratValue_strictMono.monotone hlρ).trans hx
  · -- Cutoff invariance for `v(δ) ≥ 1`, `v(ε) ≥ N`.
    have step : ∀ (x y : Fin (1 + (1 + 0)) → VF M)
        (s : Fin (L.weilPintObj c ρ).labels → DiamondIntegral.Section2.RVInfinity M),
        (L.vt ^ (1 : ℤ)).val ≤ vfValue (y 0) → (L.vt ^ N).val ≤ vfValue (y 1) →
        (x, s) ∈ (L.weilPintObj c ρ).carrier.carrier →
        (x + y, s) ∈ (L.weilPintObj c ρ).carrier.carrier := by
      intro x y s hδ hε hxmem
      rw [L.weilPintObj_mem] at hxmem ⊢
      rcases hxmem with ⟨hx1, hx2⟩
      have hδ1 : (1 : Gamma M).val < vfValue (y 0) :=
        lt_of_lt_of_le (show (1 : Gamma M).val < (L.vt ^ (1 : ℤ)).val by
          rw [zpow_one]; exact L.one_lt_vt_v) hδ
      have hε_rat : (L.ratValue N).val ≤ vfValue (y 1) := by
        rwa [L.ratValue_intCast_v N]
      have hε_ρ : (L.ratValue ρ).val ≤ vfValue (y 1) :=
        (show (L.ratValue ρ).val ≤ (L.ratValue N).val from
          L.ratValue_strictMono.monotone hρN).trans hε_rat
      refine ⟨le_vfValue_add hx1 hε_ρ, ?_⟩
      have hcross : (1 : Gamma M).val < vfValue (-(L.ι c * x 1 * y 1)) := by
        rw [vfValue_neg_eq]
        have h1 : (L.ratValue ((c.order : ℚ) + ρ)).val ≤ vfValue (L.ι c * x 1) := by
          rw [L.ratValue_add]; exact le_vfValue_mul hc hx1
        have h2 := le_vfValue_mul h1 hε_rat
        rw [← L.ratValue_add] at h2
        have hlt : (1 : Gamma M) < L.ratValue ((c.order : ℚ) + ρ + N) := by
          rw [← L.ratValue_zero]; exact L.ratValue_strictMono hmix
        exact lt_of_lt_of_le (show (1 : Gamma M).val < _ from hlt) h2
      have hquad_term : (1 : Gamma M).val < vfValue (-(L.ι c * (y 1) ^ 2 / 2)) := by
        rw [vfValue_neg_eq, L.vfValue_div_two, sq]
        have hy2 : (L.ratValue (2 * (N : ℚ))).val ≤ vfValue (y 1 * y 1) := by
          rw [two_mul, L.ratValue_add]; exact le_vfValue_mul hε_rat hε_rat
        have h2 := le_vfValue_mul hc hy2
        rw [← L.ratValue_add] at h2
        have hlt : (1 : Gamma M) < L.ratValue ((c.order : ℚ) + 2 * (N : ℚ)) := by
          rw [← L.ratValue_zero]; exact L.ratValue_strictMono hquad
        exact lt_of_lt_of_le (show (1 : Gamma M).val < _ from hlt) h2
      have hdecomp : (x + y) 0 - L.ι c * ((x + y) 1) ^ 2 / 2 =
          ((x 0 - L.ι c * (x 1) ^ 2 / 2) + y 0) +
            (-(L.ι c * x 1 * y 1) + -(L.ι c * (y 1) ^ 2 / 2)) := by
        change (x 0 + y 0) - L.ι c * (x 1 + y 1) ^ 2 / 2 = _
        have h20 : (2 : VF M) ≠ 0 := by
          have h2 : (2 : VF M) = L.ι (HahnSeries.C (2 : k)) := by rw [map_ofNat, map_ofNat]
          rw [h2]; exact (map_ne_zero L.ι).mpr (HahnSeries.C_ne_zero two_ne_zero)
        field_simp [h20]
        ring
      rw [hdecomp]
      exact lt_vfValue_add (lt_vfValue_add hx2 hδ1) (lt_vfValue_add hcross hquad_term)
    intro x y s hy0 hy1
    have hy0' : (L.vt ^ (1 : ℤ)).val ≤ vfValue (y 0) := hy0 0
    have hy1' : (L.vt ^ N).val ≤ vfValue (y 1) := hy1 0
    refine ⟨⟨step x y s hy0' hy1', fun hxy => ?_⟩, fun _ _ => rfl⟩
    have hback := step (x + y) (-y) s (by change _ ≤ vfValue (-y 0); rwa [vfValue_neg_eq])
      (by change _ ≤ vfValue (-y 1); rwa [vfValue_neg_eq]) hxy
    simpa only [add_neg_cancel_right] using hback

end WeilFn

end SpecializingHK.PaperIII.Section4.LaurentSetting
