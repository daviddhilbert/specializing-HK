import SpecializingHK.PaperI.Section4.Codes

/-!
# Paper I, Definition 4.10: `ev_L` and `vol_L`

For `L ∈ 𝔏`, an object `𝐔 = (U, f, ω)` of `μRV[k]` and an object `𝐀 = (A, ω)` of `μVF[k]` with
`A ⊆ VF^k × RV_∞^m`, given by codes (Convention 4.2) with parameters `(b, c)` in `L`,

  `ev_L(𝐔) = Σ_{u ∈ U(L)} q_L^{-ω_f(u)}` and
  `vol_L(𝐀) = Σ_{t ∈ RV_∞(L)^m} ∫_{A_t(L)} q_L^{-ω(x, t)} dμ_L(x)`,

elements of `[0, ∞] = ℝ≥0∞` (`q_L^{-∞} = 0`; sums are unconditional sums in `ℝ≥0∞`; the integral is
the lower Lebesgue integral for the normalized Haar measure `μ_L = haarPi` of Section 2, with
`μ_L(𝔪_L) = 1`, on the Borel σ-algebra of `L`).

Proved here: equation (4.2) `ev_L(𝟏) = 1` and `ev_L(𝐑) = Σ_{j ≥ 1} (q_L - 1) q_L^{-j} = 1` for
every `L`; equation (4.3) `vol_L(𝕃𝐔) = ev_L(𝐔)` whenever `f` maps `U(L)` into `RV(L)^k`; invariance
of `ev_L` under bijections of the points in `L` that preserve the combined weights, and the
decomposition `ev_L(𝐖) = ev_L(𝐂) + ev_L(𝐃) ev_L(𝐏)` along a partition of `W(L)` with bijections
onto `C(L)` and `D(L) × P(L)` (additivity on disjoint unions and multiplicativity on products, in
the form used in the proof of Theorem 4.11).
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal ValuativeRel
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2
open ACVFQE.Models.ConcreteValued (le_inr rv_one value_one)

private theorem qpowQ_add_local (L : PointedLocalField) (a b : WithTop ℚ) :
    qpowQ L.carrier (a + b) = qpowQ L.carrier a * qpowQ L.carrier b := by
  have hq : (Section2.q L.carrier : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;>
    simp only [WithTop.top_add, WithTop.add_top, ← WithTop.coe_add, qpowQ, zero_mul, mul_zero]
  rw [Rat.cast_add, neg_add, ENNReal.rpow_add _ _ hq (ENNReal.natCast_ne_top _)]

private theorem graphValueL_eq_some {α : Type} {k : ℕ} (φ : LRVpt.Formula (α ⊕ Fin k))
    (L : PointedLocalField) (a : α → L.K) (s : Fin k → RVLUnit L.carrier)
    (hs : ∀ t : Fin k → RVLUnit L.carrier,
      Holds L.pt φ (Sum.elim a (fun i => L.rvPt (t i))) ↔ t = s) :
    graphValueL φ L a = some s := by
  have h : ∃! t : Fin k → RVLUnit L.carrier,
      Holds L.pt φ (Sum.elim a (fun i => L.rvPt (t i))) :=
    ⟨s, (hs s).2 rfl, fun t ht => (hs t).1 ht⟩
  rw [graphValueL, dite_eq_left h, (hs h.choose).1 h.choose_spec.1]

/-! ## The Borel structure of a local field -/

/-- The Borel σ-algebra of `L ∈ 𝔏`. -/
instance PointedLocalField.measurableSpace (L : PointedLocalField) : MeasurableSpace L.carrier :=
  borel L.carrier

instance PointedLocalField.borelSpace (L : PointedLocalField) : BorelSpace L.carrier := ⟨rfl⟩

/-! ## Definition 4.10 -/

namespace RVCode

variable {p q k : ℕ} (U : RVCode p q k) (L : PointedLocalField)

/-- `ev_L(𝐔_b) = Σ_{u ∈ U_b(L)} q_L^{-ω_f(u)}`. -/
noncomputable def evL (b : Fin p → L.carrier) (c : Fin q → L.RV) : ℝ≥0∞ :=
  ∑' u : U.pointsL L b c, qpowQ L.carrier (U.weightL L b c u)

end RVCode

namespace VFCode

variable {p q k : ℕ} (A : VFCode p q k) (L : PointedLocalField)

/-- `vol_L(𝐀_b) = Σ_{t ∈ RV_∞(L)^m} ∫_{(A_b)_t(L)} q_L^{-ω(x, t)} dμ_L(x)`. -/
noncomputable def volL (b : Fin p → L.carrier) (c : Fin q → L.RV) : ℝ≥0∞ :=
  ∑' t : Fin A.m → L.RV,
    ∫⁻ x in A.fibreL L b c t, qpowQ L.carrier (A.formL L b c x t) ∂(haarPi L.carrier k)

end VFCode

/-! ## Equation (4.2) -/

private theorem finOne_eq_const {α : Type} (u : Fin 1 → α) : u = fun _ => u 0 :=
  funext fun i => congrArg u (Subsingleton.elim i 0)

private theorem one_mem_iff {p q : ℕ} (L : PointedLocalField) (b : Fin p → L.carrier)
    (c : Fin q → L.RV) (u : Fin 1 → L.RV) :
    u ∈ (RVCode.one : RVCode p q 1).pointsL L b c ↔ u 0 = some 1 := by
  change (Term.equal (Term.var (Sum.inr (0 : Fin 1))) PtTerm.rvOne).Realize
    (M := Pointed L.K L.pt) (Sum.elim (L.assign b c) (L.rvAssign u)) ↔ _
  rw [Formula.realize_equal]
  change (Sum.inr (u 0) : L.K) = Sum.inr (some 1) ↔ _
  rw [Sum.inr.injEq]

private theorem identity_weight {p q : ℕ} (U : RVCode p q 1) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin U.m → L.RV)
    (s : RVLUnit L.carrier) (hform : U.form = FormCode.zero)
    (hgraph : ∀ t : Fin 1 → RVLUnit L.carrier,
      Holds L.pt U.graph (Sum.elim (U.assignL L b c u) (fun i => L.rvPt (t i))) ↔
        t 0 = s) :
    U.weightL L b c u = ((vrvZ L.carrier s : ℚ) : WithTop ℚ) := by
  have hf : U.fL L b c u = some (fun _ => s) := by
    apply graphValueL_eq_some
    intro t
    rw [hgraph t]
    exact ⟨fun ht => (finOne_eq_const t).trans (congrArg (fun a _ => a) ht),
      fun ht => congrFun ht 0⟩
  unfold RVCode.weightL
  rw [hf]
  change U.formL L b c u + ∑ _ : Fin 1, ((vrvZ L.carrier s : ℚ) : WithTop ℚ) = _
  have hz : U.formL L b c u = 0 := by
    rw [RVCode.formL, hform]
    change (∑ i : Fin 0, (Fin.elim0 i : PresCode _).valueL L (U.assignL L b c u)) = 0
    simp only [Fin.sum_univ_zero]
  rw [hz, zero_add, Fin.sum_univ_one]

private theorem identity_graph {p q : ℕ} (L : PointedLocalField) (b : Fin p → L.carrier)
    (c : Fin q → L.RV) (u : Fin 1 → L.RV) (s : RVLUnit L.carrier) (hu : u 0 = some s)
    (t : Fin 1 → RVLUnit L.carrier) :
    Holds L.pt (RVCode.one : RVCode p q 1).graph
      (Sum.elim ((RVCode.one : RVCode p q 1).assignL L b c u) (fun i => L.rvPt (t i))) ↔
      t 0 = s := by
  change (Term.equal (Term.var (Sum.inr (0 : Fin 1)))
    (Term.var (Sum.inl (Sum.inr (0 : Fin 1))))).Realize
    (M := Pointed L.K L.pt)
    (Sum.elim (Sum.elim (L.assign b c) (L.rvAssign u)) (fun i => L.rvPt (t i))) ↔ _
  rw [Formula.realize_equal]
  change (Sum.inr (some (t 0)) : L.K) = Sum.inr (u 0) ↔ _
  rw [hu, Sum.inr.injEq, Option.some.injEq]

/-- Equation (4.2): `ev_L(𝟏) = 1` for every `L ∈ 𝔏`. -/
theorem evL_one {p q : ℕ} (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV) :
    (RVCode.one : RVCode p q 1).evL L b c = 1 := by
  let u : (RVCode.one : RVCode p q 1).pointsL L b c :=
    ⟨fun _ => some 1, (one_mem_iff L b c _).2 rfl⟩
  unfold RVCode.evL
  rw [tsum_eq_single u]
  · rw [identity_weight RVCode.one L b c u.val 1 rfl (identity_graph L b c u.val 1 rfl),
      qpowQ_coe_int,
      vrvZ_rv one_ne_zero (rv_one (vL L.carrier)), ordZ_one, WithTop.coe_zero, qpow_zero]
  · intro t ht
    exact (ht (Subtype.ext ((finOne_eq_const t.val).trans
      (congrArg (fun a _ => a) ((one_mem_iff L b c t.val).1 t.property))))).elim

private theorem rvValue_lt_one_iff (L : PointedLocalField) (s : RVLUnit L.carrier) :
    RVCalc.vrv (vL L.carrier) (some s) < 1 ↔ 0 < vrvZ L.carrier s := by
  obtain ⟨x, hx, hs⟩ := RVCalc.rv_surjective (vL L.carrier) s
  rw [vrvZ_rv hx hs, ← hs, RVCalc.vrv_rv, vL_lt_one_iff hx]

private theorem posR_mem_iff {p q : ℕ} (L : PointedLocalField) (b : Fin p → L.carrier)
    (c : Fin q → L.RV) (u : Fin 1 → L.RV) :
    u ∈ (RVCode.posR : RVCode p q 1).pointsL L b c ↔
      ∃ s : RVLUnit L.carrier, u 0 = some s ∧ 0 < vrvZ L.carrier s := by
  let z : LRVpt.Term ((Fin p ⊕ Fin q) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let a : (Fin p ⊕ Fin q) ⊕ Fin 1 → Pointed L.K L.pt :=
    Sum.elim (L.assign b c) (L.rvAssign u)
  have hle (x y : LRVpt.Term ((Fin p ⊕ Fin q) ⊕ Fin 1)) :
      (PtTerm.le x y).Realize a ↔ iLe (M := L.K)
        (x.realize (M := Pointed L.K L.pt) a) (y.realize (M := Pointed L.K L.pt) a) :=
    Formula.realize_rel₂ (L := LRVpt) (R := Sum.inl Rel.rvLe) (t₁ := x) (t₂ := y) (v := a)
  change Formula.Realize (M := Pointed L.K L.pt)
    (∼(z.equal PtTerm.rvZero) ⊓ (PtTerm.le PtTerm.rvOne z ⊓ ∼(PtTerm.le z PtTerm.rvOne))) a ↔ _
  simp only [Formula.realize_inf, Formula.realize_not, Formula.realize_equal, hle]
  change ((Sum.inr (u 0) : L.K) ≠ Sum.inr none ∧
    (iLe (Sum.inr (some 1) : L.K) (Sum.inr (u 0)) ∧
      ¬ iLe (Sum.inr (u 0) : L.K) (Sum.inr (some 1)))) ↔ _
  simp only [ne_eq, Sum.inr.injEq, le_inr, value_one, not_le, and_iff_right_of_imp le_of_lt]
  cases h : u 0 with
  | none => simp
  | some s => simp only [reduceCtorEq, not_false_eq_true, true_and, Option.some.injEq,
      exists_eq_left', rvValue_lt_one_iff]

private noncomputable def rvOrderFibreEquiv (L : PointedLocalField) (j : ℤ) :
    (𝓀[L.carrier])ˣ ≃ {s : RVLUnit L.carrier // vrvZ L.carrier s = j} := by
  have h := ordZ_surjective (L := L.carrier) j
  let x := h.choose
  have hx : x ≠ 0 := h.choose_spec.1
  have hord : ordZ L.carrier x = j := h.choose_spec.2
  let r := QuotientGroup.mk' (RVCalc.principalUnits (vL L.carrier)) (Units.mk0 x hx)
  have hr : vrvZ L.carrier r = j :=
    (vrvZ_rv hx (RVCalc.rv_of_ne hx)).trans hord
  have e₀ : (RVCalc.vrvUnit (vL L.carrier)).ker ≃
      {s : RVLUnit L.carrier // vrvZ L.carrier s = 0} :=
    Equiv.subtypeEquivRight fun s => by
      obtain ⟨y, hy, hs⟩ := RVCalc.rv_surjective (vL L.carrier) s
      rw [vrvZ_rv hy hs, ← vL_eq_one_iff hy]
      change RVCalc.vrv (vL L.carrier) (some s) = 1 ↔ _
      rw [← hs, RVCalc.vrv_rv]
  -- Translate the order-zero fibre by the class of a representative of order `j`.
  refine (RVKernelResidue.equiv (vL L.carrier)).symm.toEquiv.trans (e₀.trans ?_)
  refine (Equiv.mulLeft r).subtypeEquiv fun s => ?_
  change vrvZ L.carrier s = 0 ↔ vrvZ L.carrier (r * s) = j
  rw [vrvZ_mul, hr]
  omega

private noncomputable def posRIndexEquiv {p q : ℕ} (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) :
    ({j : ℕ // 1 ≤ j} × (𝓀[L.carrier])ˣ) ≃ (RVCode.posR : RVCode p q 1).pointsL L b c := by
  let e (j : {j : ℕ // 1 ≤ j}) := rvOrderFibreEquiv L (j.val : ℤ)
  let f (a : {j : ℕ // 1 ≤ j} × (𝓀[L.carrier])ˣ) : (RVCode.posR : RVCode p q 1).pointsL L b c :=
    ⟨fun _ => some (e a.1 a.2).val,
      (posR_mem_iff L b c _).2 ⟨_, rfl, by rw [(e a.1 a.2).property]; exact_mod_cast a.1.property⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨j, a⟩ ⟨k, d⟩ h
    have ht : (e j a).val = (e k d).val :=
      Option.some.inj (congrArg (fun u => u.val (0 : Fin 1)) h)
    have hjk : j = k := by
      have hv := congrArg (vrvZ L.carrier) ht
      rw [(e j a).property, (e k d).property] at hv
      exact Subtype.ext (Int.ofNat.inj hv)
    subst k
    exact congrArg (Prod.mk j) ((e j).injective (Subtype.ext ht))
  · intro u
    obtain ⟨s, hs, hspos⟩ := (posR_mem_iff L b c u.val).1 u.property
    let j : {j : ℕ // 1 ≤ j} := ⟨(vrvZ L.carrier s).toNat, by omega⟩
    have hj : vrvZ L.carrier s = (j.val : ℤ) := by
      dsimp [j]
      exact (Int.toNat_of_nonneg (by omega)).symm
    refine ⟨(j, (e j).symm ⟨s, hj⟩), Subtype.ext ?_⟩
    change (fun _ => some (e j ((e j).symm ⟨s, hj⟩)).val) = u.val
    rw [Equiv.apply_symm_apply]
    exact (congrArg (fun a _ => a) hs.symm).trans (finOne_eq_const u.val).symm

/-- Equation (4.2), middle identity: `ev_L(𝐑) = Σ_{j ≥ 1} (q_L - 1) q_L^{-j}` for every
`L ∈ 𝔏`. -/
theorem evL_posR_series {p q : ℕ} (L : PointedLocalField) (b : Fin p → L.carrier)
    (c : Fin q → L.RV) :
    (RVCode.posR : RVCode p q 1).evL L b c =
      ∑' j : {j : ℕ // 1 ≤ j}, ((L.q : ℝ≥0∞) - 1) * (L.q : ℝ≥0∞) ^ (-(j.val : ℤ)) := by
  let e := posRIndexEquiv L b c
  unfold RVCode.evL
  rw [← e.tsum_eq]
  have hterm (a : {j : ℕ // 1 ≤ j} × (𝓀[L.carrier])ˣ) :
      qpowQ L.carrier (RVCode.posR.weightL L b c (e a).val) =
        (L.q : ℝ≥0∞) ^ (-(a.1.val : ℤ)) := by
    let s := rvOrderFibreEquiv L (a.1.val : ℤ) a.2
    change qpowQ L.carrier (RVCode.posR.weightL L b c (fun _ => some s.val)) = _
    have hw := identity_weight RVCode.posR L b c (fun _ : Fin 1 => some s.val) s.val rfl
      (identity_graph L b c (fun _ => some s.val) s.val rfl)
    refine (congrArg (qpowQ L.carrier) hw).trans ?_
    rw [qpowQ_coe_int, qpow_coe, s.property]
    rfl
  simp only [hterm]
  rw [ENNReal.tsum_prod']
  let _ := Fintype.ofFinite (𝓀[L.carrier])ˣ
  have hcard : (Fintype.card (𝓀[L.carrier])ˣ : ℝ≥0∞) = (L.q : ℝ≥0∞) - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units]
    change ((L.q - 1 : ℕ) : ℝ≥0∞) = (L.q : ℝ≥0∞) - 1
    rw [ENNReal.natCast_sub, Nat.cast_one]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]

/-- Equation (4.2), geometric series: `Σ_{j ≥ 1} (q_L - 1) q_L^{-j} = 1` for every `L ∈ 𝔏`. -/
theorem tsum_posR_eq_one (L : PointedLocalField) :
    (∑' j : {j : ℕ // 1 ≤ j}, ((L.q : ℝ≥0∞) - 1) * (L.q : ℝ≥0∞) ^ (-(j.val : ℤ))) = 1 := by
  let Q : ℝ≥0∞ := L.q
  have hQ : 1 < Q := by
    dsimp [Q, PointedLocalField.q]
    exact_mod_cast one_lt_q L.carrier
  have hQ₀ : Q ≠ 0 := (zero_lt_one.trans hQ).ne'
  have hQtop : Q ≠ ⊤ := ENNReal.natCast_ne_top _
  let e : ℕ ≃ {j : ℕ // 1 ≤ j} :=
    { toFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
      invFun := fun j => j.val - 1
      left_inv := fun n => Nat.add_sub_cancel n 1
      right_inv := fun j => Subtype.ext (Nat.sub_add_cancel j.property) }
  rw [← e.tsum_eq]
  have hterm (n : ℕ) :
      ((L.q : ℝ≥0∞) - 1) * (L.q : ℝ≥0∞) ^ (-((e n).val : ℤ)) = (Q - 1) * Q⁻¹ ^ (n + 1) := by
    rw [ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow]
    rfl
  simp only [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ← mul_assoc,
    ENNReal.sub_mul (fun _ _ => ENNReal.inv_ne_top.2 hQ₀),
    ENNReal.mul_inv_cancel hQ₀ hQtop, one_mul]
  refine ENNReal.mul_inv_cancel ?_ (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  exact (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr hQ)).ne'

/-- Equation (4.2): `ev_L(𝐑) = 1` for every `L ∈ 𝔏` (via `evL_posR_series` and
`tsum_posR_eq_one`). -/
theorem evL_posR {p q : ℕ} (L : PointedLocalField) (b : Fin p → L.carrier)
    (c : Fin q → L.RV) :
    (RVCode.posR : RVCode p q 1).evL L b c = 1 :=
  (evL_posR_series L b c).trans (tsum_posR_eq_one L)

/-! ## Equation (4.3) -/

/-- `f` maps `U_b(L)` into `RV(L)^k`: for every `u ∈ U_b(L)` the graph of `f` holds at `(u, s')`,
`s' ∈ RV_∞(L)^k` (`∞` allowed), for exactly one `s'`, and that `s'` has no coordinate `∞`.

**Comparison with the total local evaluators in `Codes.lean`.** The evaluators `PresCode.valueL`,
`graphValueL`, `RVCode.fL`, and `RVCode.weightL` test uniqueness *among `RV(L)` / `RV(L)^k` outputs
only* (`RVLUnit L.carrier`, i.e., `RV(L) = RV_∞(L) \ {∞}`), ignoring whether the graph formula also
holds at `∞` or at a tuple in `RV_∞(L)^k` (`Fin k → L.RV`) having an `∞` coordinate. By contrast,
`MapsIntoL` quantifies over *all* tuples `s' : Fin k → L.RV` (`RV_∞(L)^k`, with `∞` allowed),
requiring that there be a unique solution in `RV_∞(L)^k` and that it lie in `RV(L)^k` (matching
`RVCode.IsFamily` and `RVCode.RealizesIn`).

`volL_lift` uses this stricter test because the lift code `U.lift` substitutes `rv(x_i)` into
`U.graph`, where `rv(x_i)` ranges over all of `RV_∞(L)` (`L.RV`, including `rv(0) = ∞`). Under the
weaker `RV(L)^k`-only test, `U.graph` could hold both at a unique tuple `s ∈ RV(L)^k` (so `U.fL`
returns `some s`) and at a degenerate tuple `s'` with an `∞` coordinate, which would add degenerate
points (`x_i = 0`) to the fibre `(𝕃𝐔)_u(L)` and break the set equality `(𝕃𝐔)_u(L) = f(u)^♯(L)`
asserted after equation (4.3). Requiring `MapsIntoL` rules out those `∞` solutions so that
`(𝕃𝐔)_u(L) = f(u)^♯(L)` holds literally and `U.fL L b c u = some s`. (For any definable family
over `𝕊_ϖ`, the two tests agree for `p_L` sufficiently large.) -/
def RVCode.MapsIntoL {p q k : ℕ} (U : RVCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) : Prop :=
  ∀ u ∈ U.pointsL L b c, ∃ s : Fin k → RVLUnit L.carrier, ∀ s' : Fin k → L.RV,
    Holds L.pt U.graph (Sum.elim (U.assignL L b c u) (L.rvAssign s')) ↔ s' = fun i => some (s i)

private theorem formValueL_relabel {α β : Type} (ω : FormCode α) (g : α → β)
    (L : PointedLocalField) (a : β → L.K) :
    (ω.relabel g).valueL L a = ω.valueL L (a ∘ g) := by
  unfold FormCode.valueL
  apply Finset.sum_congr rfl
  intro i _
  let τ := ω.pres i
  change (τ.relabel g).valueL L a = τ.valueL L (a ∘ g)
  have h : (τ.relabel g).HoldsL L a = τ.HoldsL L (a ∘ g) := by
    funext t
    apply propext
    change (τ.graph.relabel (Sum.map g id)).Realize
      (M := Pointed L.K L.pt) (Sum.elim a (fun _ => L.rvPt t)) ↔
      τ.graph.Realize (M := Pointed L.K L.pt) (Sum.elim (a ∘ g) (fun _ => L.rvPt t))
    rw [Formula.realize_relabel]
    apply Iff.of_eq
    apply congrArg (fun s : α ⊕ Fin 1 → Pointed L.K L.pt => τ.graph.Realize s)
    funext j
    cases j <;> rfl
  rw [PresCode.valueL, PresCode.valueL, h]
  rfl

private theorem lift_assign_relabel {p q k : ℕ} (U : RVCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin U.m → L.RV)
    (x : Fin k → L.carrier) :
    U.lift.assignL L b c x u ∘ Sum.map id Sum.inr = U.assignL L b c u := by
  funext j
  cases j <;> rfl

private theorem mem_lift_fibre_iff {p q k : ℕ} (U : RVCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin U.m → L.RV)
    (x : Fin k → L.carrier) :
    x ∈ U.lift.fibreL L b c u ↔ u ∈ U.pointsL L b c ∧
      Holds L.pt U.graph
        (Sum.elim (U.assignL L b c u) (L.rvAssign fun i => rvL L.carrier (x i))) := by
  let a : (Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin U.m) → Pointed L.K L.pt :=
    U.lift.assignL L b c x u
  change (U.dom.relabel (Sum.map id (fun j => Sum.inr j)) ⊓
    U.graph.subst (Sum.elim
      (Sum.elim (fun z => Term.var (Sum.inl z)) (fun j => Term.var (Sum.inr (Sum.inr j))))
      (fun i => RVCode.rvVar (m := U.m) i))).Realize a ↔
    U.dom.Realize (M := Pointed L.K L.pt) (U.assignL L b c u) ∧
      U.graph.Realize (M := Pointed L.K L.pt)
        (Sum.elim (U.assignL L b c u) (L.rvAssign fun i => rvL L.carrier (x i)))
  rw [Formula.realize_inf, Formula.realize_relabel]
  apply and_congr
  · exact Iff.of_eq (congrArg (fun a => U.dom.Realize (M := Pointed L.K L.pt) a)
      (lift_assign_relabel U L b c u x))
  · unfold Formula.Realize
    rw [BoundedFormula.realize_subst]
    apply Iff.of_eq
    apply congrArg (fun s => BoundedFormula.Realize (M := Pointed L.K L.pt) U.graph s default)
    funext j
    rcases j with ((a | i) | i)
    · rfl
    · rfl
    · change (PtTerm.rv (Term.var (Sum.inr (Sum.inl i)))).realize a =
        Sum.inr (rvL L.carrier (x i))
      have hr : (PtTerm.rv (Term.var (Sum.inr (Sum.inl i)))).realize a =
          Section2.Pointed.mk L.pt (iRv (M := L.K) (Sum.inl (x i))) :=
        Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvMap)
          (t := Term.var (Sum.inr (Sum.inl i))) (v := a)
      exact hr.trans (congrArg (Section2.Pointed.mk L.pt)
        (ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) (x i)))

/-- Equation (4.3): `vol_L(𝕃𝐔) = ev_L(𝐔)` whenever `f` maps `U(L)` into `RV(L)^k`, by (4.1).

The hypothesis `U.MapsIntoL L b c` is the stricter all-`RV_∞(L)` uniqueness test (ruling out
degenerate `∞` solutions of `U.graph`, unlike the `RV(L)`-only evaluators `RVCode.fL`/`weightL` in
`Codes.lean`): it ensures both `U.fL L b c u = some s` and the exact fibre equality
`U.lift.fibreL L b c u = rvFibre L.carrier (fun i => some (s i))` (since `U.lift` evaluates
`U.graph` at `rv(x) ∈ RV_∞(L)^k`, where `x_i = 0` gives `rv(x_i) = ∞`). See `RVCode.MapsIntoL`. -/
theorem volL_lift {p q k : ℕ} (U : RVCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (hU : U.MapsIntoL L b c) :
    U.lift.volL L b c = U.evL L b c := by
  classical
  unfold VFCode.volL RVCode.evL
  rw [tsum_subtype (U.pointsL L b c) (fun u => qpowQ L.carrier (U.weightL L b c u))]
  change (∑' t : Fin U.m → L.RV, _) = _
  apply tsum_congr
  intro u
  by_cases hu : u ∈ U.pointsL L b c
  · obtain ⟨s, hs⟩ := hU u hu
    have hf : U.fL L b c u = some s := by
      apply graphValueL_eq_some
      intro t
      exact (hs (fun i => some (t i))).trans
        ⟨fun h => funext fun i => Option.some.inj (congrFun h i),
          fun h => congrArg (fun a i => some (a i)) h⟩
    have hfibre : U.lift.fibreL L b c u = rvFibre L.carrier (fun i => some (s i)) := by
      ext x
      rw [mem_lift_fibre_iff U L b c u x, and_iff_right hu, hs]
      exact ⟨fun h => congrFun h, funext⟩
    have hform (x : Fin k → L.carrier) : U.lift.formL L b c x u = U.formL L b c u := by
      unfold VFCode.formL RVCode.formL
      exact (formValueL_relabel U.form (Sum.map id Sum.inr) L (U.lift.assignL L b c x u)).trans
        (congrArg (U.form.valueL L) (lift_assign_relabel U L b c u x))
    simp only [hform]
    rw [Set.indicator_of_mem hu, hfibre, setLIntegral_const, haarPi_rvFibre]
    unfold RVCode.weightL
    rw [hf]
    change _ = qpowQ L.carrier (U.formL L b c u +
      ∑ i, ((vrvZ L.carrier (s i) : ℚ) : WithTop ℚ))
    rw [qpowQ_add_local]
    congr 1
    let castOrder : ℤ →+ WithTop ℚ := WithTop.addHom.comp (Int.castAddHom ℚ)
    change _ = qpowQ L.carrier (∑ i, castOrder (vrvZ L.carrier (s i)))
    rw [← map_sum]
    exact (qpowQ_coe_int (∑ i, vrvZ L.carrier (s i))).symm
  · have hfibre : U.lift.fibreL L b c u = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => hu ((mem_lift_fibre_iff U L b c u x).1 hx).1
    rw [hfibre, setLIntegral_empty, Set.indicator_of_notMem hu]

/-! ## Bijections and decompositions -/

/-- `ev_L` is invariant under bijections of the points in `L` that preserve the combined
weights. -/
theorem evL_eq_of_equiv {p q k p' q' : ℕ} (U : RVCode p q k) (V : RVCode p' q' k)
    (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (b' : Fin p' → L.carrier) (c' : Fin q' → L.RV)
    (e : U.pointsL L b c ≃ V.pointsL L b' c')
    (he : ∀ u, V.weightL L b' c' (e u) = U.weightL L b c u) :
    U.evL L b c = V.evL L b' c' := by
  unfold RVCode.evL
  rw [← e.tsum_eq (fun v => qpowQ L.carrier (V.weightL L b' c' v))]
  exact tsum_congr fun u => congrArg (qpowQ L.carrier) (he u).symm

/-- Additivity and multiplicativity, in the form used for Theorem 4.11: if `W(L)` is the disjoint
union of a part in bijection with `C(L)` and a part in bijection with `D(L) × P(L)`, with
`ω_W = ω_C` on the first and `ω_W = ω_D + ω_P` on the second, then
`ev_L(𝐖) = ev_L(𝐂) + ev_L(𝐃) ev_L(𝐏)` (with `0 · ∞ = 0`). -/
theorem evL_eq_add_mul {p q k : ℕ} (W C : RVCode p q k) (D : RVCode p q (k - 1))
    (P : RVCode p q 1) (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (e : W.pointsL L b c ≃ C.pointsL L b c ⊕ (D.pointsL L b c × P.pointsL L b c))
    (hC : ∀ w (y : C.pointsL L b c), e w = Sum.inl y → W.weightL L b c w = C.weightL L b c y)
    (hDP : ∀ w (y : D.pointsL L b c) (z : P.pointsL L b c), e w = Sum.inr (y, z) →
      W.weightL L b c w = D.weightL L b c y + P.weightL L b c z) :
    W.evL L b c = C.evL L b c + D.evL L b c * P.evL L b c := by
  unfold RVCode.evL
  rw [← e.symm.tsum_eq (fun w => qpowQ L.carrier (W.weightL L b c w)),
    Summable.tsum_sum ENNReal.summable ENNReal.summable]
  congr 1
  · exact tsum_congr fun y => congrArg (qpowQ L.carrier)
      (hC (e.symm (Sum.inl y)) y (e.apply_symm_apply _))
  · rw [← ENNReal.tsum_mul_right, ENNReal.tsum_prod']
    apply tsum_congr
    intro y
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => by
      rw [hDP (e.symm (Sum.inr (y, z))) y z (e.apply_symm_apply _), qpowQ_add_local]

end SpecializingHK.PaperI.Section4
