import SpecializingHK.PaperII.Section4.Rem44
import SpecializingHK.PaperI.Section2.Remark87Laurent
import SpecializingHK.PaperI.Section2.VFIsoClasses
import SpecializingHK.PaperI.Section4.Families

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory ValuativeRel
open scoped ENNReal ValuativeRel
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open ACVFQE.Models
open ACVFQE.Models.ConcreteValued (le_inr value_one)

namespace SpecializingHK.PaperII.Section4

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

private def positiveRV {α : Type} (t : LRVpt.Term α) : LRVpt.Formula α :=
  ∼(t.equal PtTerm.rvZero) ⊓ (PtTerm.le PtTerm.rvOne t ⊓ ∼(PtTerm.le t PtTerm.rvOne))

private abbrev unitPresentation {α : Type} (t : LRVpt.Term α) : FormCode α :=
  ⟨1, fun _ => ⟨1, Nat.one_pos, (Term.var (Sum.inr 0)).equal (t.relabel Sum.inl)⟩⟩

/-- The quantifier-free code of `(𝔪 ∖ {0}, vv)`, with presentation `(1, rv(x))`. -/
@[reducible] def rayCode : VFCode 0 0 1 where
  m := 0
  dom := positiveRV (RVCode.rvVar 0)
  form := unitPresentation (RVCode.rvVar 0)

/-- The quantifier-free code of `(RV^{∘∘}, id, vrv)`, with presentation `(1, u)`. -/
@[reducible] def rayRV : RVCode 0 0 1 where
  m := 1
  dom := (RVCode.posR : RVCode 0 0 1).dom
  graph := (RVCode.posR : RVCode 0 0 1).graph
  form := unitPresentation (Term.var (Sum.inr 0))

private abbrev RayOrd : Type := {j : ℕ // 1 ≤ j}

/-- The specialization series `(q_L − 1) · ∑_{γ ≥ 1} q_L^{−2γ}`. -/
def raySeries (L : PointedLocalField) : ℝ≥0∞ :=
  ((L.q : ℝ≥0∞) - 1) * ∑' j : {j : ℕ // 1 ≤ j}, (L.q : ℝ≥0∞) ^ (-(2 * (j.val : ℤ)))

/-- **Remark 4.4 (3).** “The integral of `|x|_L` over `𝔪_L` is the specialization of
`(𝔪 ∖ {0}, vv)`.” The shells of positive order give the formula
```
∫_{𝔪_L} |x|_L dμ_L = (q_L − 1) · ∑_{γ ≥ 1} q_L^{−2γ} = 1 / (q_L + 1).
``` -/
def Rem44RayIntegral : Prop :=
  ∀ L : PointedLocalField,
    (∀ γ : ℤ, haar L.carrier {x | ord L.carrier x = (γ : WithTop ℤ)} =
      ((L.q : ℝ≥0∞) - 1) * (L.q : ℝ≥0∞) ^ (-γ)) ∧
    (∫⁻ x in maxIdeal L.carrier, absL L x ∂(haar L.carrier)) = raySeries L ∧
    raySeries L = 1 / ((L.q : ℝ≥0∞) + 1)

/-- The RV fibre of the normalized order `j`. -/
def rvShell (L : PointedLocalField) (j : ℤ) :=
  {u : RVLUnit L.carrier // vrvZ L.carrier u = j}

private def rvShellEquiv (L : PointedLocalField) (j : ℤ) :
    (𝓀[L.carrier])ˣ ≃ rvShell L j := by
  let hex := ordZ_surjective (L := L.carrier) j
  let x := hex.choose
  have hx := hex.choose_spec.1
  have hord := hex.choose_spec.2
  let u := QuotientGroup.mk' (RVCalc.principalUnits (vL L.carrier)) (Units.mk0 x hx)
  have hu : vrvZ L.carrier u = j := (vrvZ_rv hx (RVCalc.rv_of_ne hx)).trans hord
  have e₀ : (RVCalc.vrvUnit (vL L.carrier)).ker ≃ rvShell L 0 :=
    Equiv.subtypeEquivRight fun v => by
      obtain ⟨y, hy, hrv⟩ := RVCalc.rv_surjective (vL L.carrier) v
      change RVCalc.vrv (vL L.carrier) (some v) = 1 ↔ vrvZ L.carrier v = 0
      rw [vrvZ_rv hy hrv, ← vL_eq_one_iff hy, ← hrv, RVCalc.vrv_rv]
  refine (RVKernelResidue.equiv (vL L.carrier)).symm.toEquiv.trans
    (e₀.trans ((Equiv.mulLeft u).subtypeEquiv fun v => ?_))
  change vrvZ L.carrier v = 0 ↔ vrvZ L.carrier (u * v) = j
  rw [vrvZ_mul, hu]
  omega

private theorem card_rvShell (L : PointedLocalField) (j : ℤ) :
    Nat.card (rvShell L j) = L.q - 1 := by
  rw [← Nat.card_congr (rvShellEquiv L j), Nat.card_units]
  rfl

private theorem tsum_rvShell (L : PointedLocalField) (j : ℤ) (a : ℝ≥0∞) :
    (∑' _ : rvShell L j, a) = ((L.q : ℝ≥0∞) - 1) * a := by
  rw [← (rvShellEquiv L j).tsum_eq]
  let _ := Fintype.ofFinite (𝓀[L.carrier])ˣ
  have hcard : (Fintype.card (𝓀[L.carrier])ˣ : ℝ≥0∞) = (L.q : ℝ≥0∞) - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units]
    change ((L.q - 1 : ℕ) : ℝ≥0∞) = (L.q : ℝ≥0∞) - 1
    rw [ENNReal.natCast_sub, Nat.cast_one]
  simp [tsum_fintype, nsmul_eq_mul, hcard]

private theorem ord_eq_of_rv (L : PointedLocalField) {x : L.carrier} {u : RVLUnit L.carrier}
    (h : rvL L.carrier x = some u) : ord L.carrier x = (vrvZ L.carrier u : WithTop ℤ) := by
  have hx : x ≠ 0 := fun he => by subst x; simp [rvL, RVCalc.rv] at h
  rw [ord_of_ne_zero hx, vrvZ_rv hx h]

private theorem shell_eq (L : PointedLocalField) (j : ℤ) :
    {x | ord L.carrier x = (j : WithTop ℤ)} =
      ⋃ u : rvShell L j, rvL L.carrier ⁻¹' {some u.val} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun h => ?_, fun ⟨u, hu⟩ => (ord_eq_of_rv L hu).trans (congrArg _ u.property)⟩
  have hx : x ≠ 0 := by
    rintro rfl
    simp [ord] at h
  let u := QuotientGroup.mk' (RVCalc.principalUnits (vL L.carrier)) (Units.mk0 x hx)
  have hu : rvL L.carrier x = some u := RVCalc.rv_of_ne hx
  exact ⟨⟨u, WithTop.coe_injective ((ord_eq_of_rv L hu).symm.trans h)⟩, hu⟩

private theorem haar_shell (L : PointedLocalField) (j : ℤ) :
    haar L.carrier {x | ord L.carrier x = (j : WithTop ℤ)} =
      ((L.q : ℝ≥0∞) - 1) * (L.q : ℝ≥0∞) ^ (-j) := by
  let : Finite (rvShell L j) := Finite.of_equiv _ (rvShellEquiv L j)
  rw [shell_eq L j, measure_iUnion]
  · rw [← tsum_rvShell L j ((L.q : ℝ≥0∞) ^ (-j))]
    exact tsum_congr fun u => (haar_rvL_fibre L.carrier u.val).trans
      (congrArg (fun a : ℤ => (L.q : ℝ≥0∞) ^ (-a)) u.property)
  · intro u v huv
    refine Set.disjoint_left.mpr fun x hx hy => huv (Subtype.ext (Option.some.inj ?_))
    exact hx.symm.trans hy
  · exact fun u => measurableSet_rvL_fibre L.carrier _

private theorem integral_ray_zero (L : PointedLocalField) :
    (∫⁻ x in maxIdeal L.carrier ∩ ({0} : Set L.carrier), absL L x ∂(haar L.carrier)) = 0 := by
  calc
    _ = ∫⁻ _ in maxIdeal L.carrier ∩ ({0} : Set L.carrier), (0 : ℝ≥0∞) ∂(haar L.carrier) := by
      apply setLIntegral_congr_fun ((isOpen_maxIdeal L.carrier).measurableSet.inter
        (measurableSet_singleton 0))
      rintro x ⟨_, hx⟩
      rw [Set.mem_singleton_iff.mp hx]
      simp [absL, ord]
    _ = 0 := by simp

private theorem integral_ray (L : PointedLocalField) :
    (∫⁻ x in maxIdeal L.carrier, absL L x ∂(haar L.carrier)) = raySeries L := by
  let shell (j : RayOrd) : Set L.carrier := {x | ord L.carrier x = (j.val : ℤ)}
  have hs (j : RayOrd) : MeasurableSet (shell j) := by
    rw [show shell j = _ from shell_eq L j.val]
    let : Finite (rvShell L (j.val : ℤ)) := Finite.of_equiv _ (rvShellEquiv L j.val)
    exact MeasurableSet.iUnion fun u => measurableSet_rvL_fibre L.carrier _
  have hd : Pairwise (Function.onFun Disjoint shell) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => hij (Subtype.ext ?_)
    exact Int.ofNat.inj (WithTop.coe_injective (hx.symm.trans hy))
  have hunion : maxIdeal L.carrier ∩ ({0} : Set L.carrier)ᶜ = ⋃ j, shell j := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hx, hx₀⟩
      have hpos : 0 < ordZ L.carrier x := (vL_lt_one_iff hx₀).mp hx
      let j : RayOrd := ⟨(ordZ L.carrier x).toNat, by omega⟩
      exact ⟨j, (ord_of_ne_zero hx₀).trans (congrArg _ (Int.toNat_of_nonneg hpos.le).symm)⟩
    · rintro ⟨j, hj⟩
      have hx : x ≠ 0 := by
        rintro rfl
        simp [shell, ord] at hj
      refine ⟨(vL_lt_one_iff hx).mpr ?_, hx⟩
      change ord L.carrier x = ((j.val : ℤ) : WithTop ℤ) at hj
      rw [ord_of_ne_zero hx] at hj
      rw [WithTop.coe_injective hj]
      exact_mod_cast j.property
  rw [← lintegral_inter_add_sdiff (absL L) (maxIdeal L.carrier) (measurableSet_singleton 0),
    integral_ray_zero L, zero_add, Set.sdiff_eq, hunion, lintegral_iUnion hs hd, raySeries, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  have hconst : (∫⁻ x in shell j, absL L x ∂(haar L.carrier)) =
      (∫⁻ _ in shell j, qpow L.carrier (j.val : ℤ) ∂(haar L.carrier)) := by
    apply setLIntegral_congr_fun (hs j)
    intro x hx
    exact congrArg (qpow L.carrier) hx
  rw [hconst, setLIntegral_const, show haar L.carrier (shell j) = _ from haar_shell L j.val]
  change qpow L.carrier (j.val : ℤ) *
    (((L.q : ℝ≥0∞) - 1) * qpow L.carrier (j.val : ℤ)) = _
  rw [mul_left_comm, ← qpow_add, ← WithTop.coe_add, qpow_coe, two_mul]
  rfl

private theorem raySeries_value (L : PointedLocalField) :
    raySeries L = 1 / ((L.q : ℝ≥0∞) + 1) := by
  let Q : ℝ≥0∞ := L.q
  have hQ : 1 < Q := by
    dsimp [Q, PointedLocalField.q]
    exact_mod_cast one_lt_q L.carrier
  have hQ₀ : Q ≠ 0 := (zero_lt_one.trans hQ).ne'
  have hQtop : Q ≠ ⊤ := ENNReal.natCast_ne_top _
  let e : ℕ ≃ RayOrd :=
    { toFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
      invFun := fun j => j.val - 1
      left_inv := fun n => Nat.add_sub_cancel n 1
      right_inv := fun j => Subtype.ext (Nat.sub_add_cancel j.property) }
  have hterm (n : ℕ) : Q ^ (-(2 * ((e n).val : ℤ))) = (Q⁻¹ ^ 2) ^ (n + 1) := by
    have h : 2 * ((e n).val : ℤ) = (((2 * (n + 1)) : ℕ) : ℤ) := by simp [e]
    rw [h, ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow, pow_mul]
  have hr : Q⁻¹ ^ 2 < 1 := by
    simpa only [one_pow] using ENNReal.pow_lt_pow_left (n := 2) (by decide)
      (ENNReal.inv_lt_one.mpr hQ)
  have hr₀ : 1 - Q⁻¹ ^ 2 ≠ 0 := (tsub_pos_of_lt hr).ne'
  have hQ1 : Q + 1 ≠ 0 := by positivity
  change (Q - 1) * (∑' j : RayOrd, Q ^ (-(2 * (j.val : ℤ)))) = 1 / (Q + 1)
  rw [← e.tsum_eq, show (∑' n : ℕ, Q ^ (-(2 * ((e n).val : ℤ)))) =
    ∑' n : ℕ, (Q⁻¹ ^ 2) ^ (n + 1) from tsum_congr hterm, ENNReal.tsum_geometric_add_one]
  have hleft : (Q - 1) * (Q⁻¹ ^ 2 * (1 - Q⁻¹ ^ 2)⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.sub_ne_top hQtop)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hQ₀))
        (ENNReal.inv_ne_top.mpr hr₀))
  apply (ENNReal.toReal_eq_toReal_iff' hleft (ENNReal.div_ne_top ENNReal.one_ne_top hQ1)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le hQ.le hQtop, ENNReal.toReal_sub_of_le hr.le ENNReal.one_ne_top,
    ENNReal.toReal_div, ENNReal.toReal_add hQtop ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_inv]
  have hq : 1 < Q.toReal := by
    simpa [Q, PointedLocalField.q] using (show (1 : ℝ) < (q L.carrier : ℝ) by
      exact_mod_cast one_lt_q L.carrier)
  have hq0 : Q.toReal ≠ 0 := by linarith
  have hq2 : 1 - (Q.toReal)⁻¹ ^ 2 ≠ 0 := by
    have hp : (Q.toReal)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hq
    have ha : 0 ≤ (Q.toReal)⁻¹ := inv_nonneg.mpr (by linarith)
    have hh := sq_lt_sq' (show -(1 : ℝ) < (Q.toReal)⁻¹ by linarith) hp
    linarith
  have hq3 : Q.toReal ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg (Q.toReal - 1)]
  field_simp [hq0, hq2, show Q.toReal + 1 ≠ 0 by linarith]
  all_goals ring

theorem rem44RayIntegral : Rem44RayIntegral :=
  fun L => ⟨haar_shell L, integral_ray L, raySeries_value L⟩

private theorem rvTerm_eval {M α : Type} [LRV.Structure M] (ϖ : M)
    (a : α → M) (t : LRVpt.Term α) :
    (PtTerm.rv t).realize (M := Pointed M ϖ) a =
      SpecializingHK.PaperI.Section2.Pointed.mk ϖ (iRv (M := M) (t.realize (M := Pointed M ϖ) a)) :=
  Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed M ϖ)
    (f := Sum.inl Fn.rvMap) (t := t) (v := a)

private theorem positiveRV_holds {M α : Type} [LRV.Structure M] (ϖ : M)
    (a : α → M) (t : LRVpt.Term α) :
    Holds ϖ (positiveRV t) a ↔
      let u := t.realize (M := Pointed M ϖ) a
      u ≠ iRVZero (M := M) ∧ (iLe (M := M) iRVOne u ∧ ¬ iLe (M := M) u iRVOne) := by
  change (positiveRV t).Realize (M := Pointed M ϖ) a ↔ _
  have hle (s t : LRVpt.Term α) :
      (PtTerm.le s t).Realize (M := Pointed M ϖ) a ↔
        iLe (M := M) (s.realize (M := Pointed M ϖ) a) (t.realize (M := Pointed M ϖ) a) :=
    Formula.realize_rel₂ (L := LRVpt) (M := Pointed M ϖ) (R := Sum.inl Rel.rvLe)
      (t₁ := s) (t₂ := t) (v := a)
  simp only [positiveRV, Formula.realize_inf, Formula.realize_not, Formula.realize_equal, hle]
  have hconst (f : LRV.Functions 0) :
      (Term.func (Sum.inl f : LRVpt.Functions 0) (Fin.elim0 : Fin 0 → LRVpt.Term α)).realize
        (M := Pointed M ϖ) a = Structure.funMap (L := LRV) (M := M) f Fin.elim0 := by
    change Structure.funMap (L := LRV) f _ = Structure.funMap (L := LRV) f _
    congr 1
    exact Subsingleton.elim _ _
  rw [show PtTerm.rvZero = Term.func (Sum.inl Fn.rvZero) Fin.elim0 from rfl, hconst,
    show PtTerm.rvOne = Term.func (Sum.inl Fn.rvOne) Fin.elim0 from rfl, hconst]
  rfl

private theorem unitPresentation_holds {M α : Type} [LRV.Structure M] (ϖ : M)
    (a : α → M) (t : LRVpt.Term α) (j : Fin (unitPresentation t).r) (z : M) :
    Holds ϖ ((unitPresentation t).pres j).graph (Sum.elim a (fun _ => z)) ↔
      z = t.realize (M := Pointed M ϖ) a := by
  change ((Term.var (Sum.inr (0 : Fin 1))).equal (t.relabel Sum.inl)).Realize
    (M := Pointed M ϖ) (Sum.elim a (fun _ => z)) ↔ _
  rw [Formula.realize_equal, Term.realize_relabel]
  rfl

private theorem unitPresentation_value {α : Type} (L : PointedLocalField)
    (a : α → L.K) (t : LRVpt.Term α) (u : RVLUnit L.carrier)
    (hu : t.realize (M := Pointed L.K L.pt) a = L.rvPt u) :
    (unitPresentation t).valueL L a = ((vrvZ L.carrier u : ℚ) : WithTop ℚ) := by
  unfold FormCode.valueL
  change (∑ j : Fin 1, ((unitPresentation t).pres j).valueL L a) = _
  rw [Fin.sum_univ_one]
  have hs (z : RVLUnit L.carrier) :
      ((unitPresentation t).pres 0).HoldsL L a z ↔ z = u := by
    rw [PresCode.HoldsL, unitPresentation_holds, hu]
    simp [PointedLocalField.rvPt]
  have hex : ∃! z : RVLUnit L.carrier, ((unitPresentation t).pres 0).HoldsL L a z :=
    ⟨u, (hs u).mpr rfl, fun z hz => (hs z).mp hz⟩
  rw [PresCode.valueL, dite_eq_left hex, (hs hex.choose).mp hex.choose_spec.1]
  change (((vrvZ L.carrier u : ℚ) / 1 : ℚ) : WithTop ℚ) = _
  rw [div_one]

private theorem local_positiveRV (L : PointedLocalField) {α : Type}
    (a : α → L.K) (t : LRVpt.Term α) (v : L.RV)
    (hv : t.realize (M := Pointed L.K L.pt) a = Sum.inr v) :
    Holds L.pt (positiveRV t) a ↔ ∃ u : RVLUnit L.carrier, v = some u ∧ 0 < vrvZ L.carrier u := by
  rw [positiveRV_holds]
  change (t.realize (M := Pointed L.K L.pt) a ≠ iRVZero (M := L.K) ∧
    (iLe (M := L.K) iRVOne (t.realize (M := Pointed L.K L.pt) a) ∧
      ¬ iLe (M := L.K) (t.realize (M := Pointed L.K L.pt) a) iRVOne)) ↔ _
  rw [hv, ConcreteValued.rvZero_eq, ConcreteValued.rvOne_eq]
  change ((Sum.inr v : L.K) ≠ Sum.inr none ∧
    (iLe (M := L.K) (Sum.inr (some 1)) (Sum.inr v) ∧
      ¬ iLe (M := L.K) (Sum.inr v) (Sum.inr (some 1)))) ↔ _
  simp only [ne_eq, Sum.inr.injEq, le_inr, value_one, not_le, and_iff_right_of_imp le_of_lt]
  cases v with
  | none => simp
  | some u =>
    obtain ⟨x, hx, he⟩ := RVCalc.rv_surjective (vL L.carrier) u
    simp only [reduceCtorEq, not_false_eq_true, true_and, Option.some.injEq, exists_eq_left']
    rw [vrvZ_rv hx he, ← he, RVCalc.vrv_rv, vL_lt_one_iff hx]

private theorem rayRV_mem (L : PointedLocalField) (u : Fin 1 → L.RV) :
    u ∈ rayRV.pointsL L Fin.elim0 Fin.elim0 ↔
      ∃ v : RVLUnit L.carrier, u 0 = some v ∧ 0 < vrvZ L.carrier v :=
  local_positiveRV L (rayRV.assignL L Fin.elim0 Fin.elim0 u) (Term.var (Sum.inr 0)) (u 0) rfl

private theorem rayRV_graph (L : PointedLocalField) (u t : Fin 1 → L.RV) :
    Holds L.pt rayRV.graph
      (Sum.elim (rayRV.assignL L Fin.elim0 Fin.elim0 u) (L.rvAssign t)) ↔ t = u := by
  change ((Term.var (Sum.inr (0 : Fin 1))).equal (Term.var (Sum.inl (Sum.inr 0)))).Realize
    (M := Pointed L.K L.pt)
    (Sum.elim (rayRV.assignL L Fin.elim0 Fin.elim0 u) (L.rvAssign t)) ↔ _
  rw [Formula.realize_equal]
  change (Sum.inr (t 0) : L.K) = Sum.inr (u 0) ↔ _
  rw [Sum.inr.injEq]
  exact ⟨fun h => funext fun i => by simpa only [Fin.eq_zero i] using h, fun h => congrFun h 0⟩

private theorem rayRV_mapsInto (L : PointedLocalField) :
    rayRV.MapsIntoL L Fin.elim0 Fin.elim0 := by
  intro u hu
  obtain ⟨v, hv, _⟩ := (rayRV_mem L u).mp hu
  refine ⟨fun _ => v, fun t => (rayRV_graph L u t).trans ?_⟩
  have he : u = (fun _ : Fin 1 => some v) := funext fun i => by
    simpa only [Fin.eq_zero i] using hv
  rw [he]

private theorem rayRV_weight (L : PointedLocalField) (u : Fin 1 → L.RV)
    (v : RVLUnit L.carrier) (hv : u 0 = some v) :
    rayRV.weightL L Fin.elim0 Fin.elim0 u = ((vrvZ L.carrier (v ^ 2) : ℚ) : WithTop ℚ) := by
  have he : (fun _ : Fin 1 => some v) = u := funext fun i => by simpa only [Fin.eq_zero i] using hv.symm
  have hf (t : Fin 1 → RVLUnit L.carrier) :
      Holds L.pt rayRV.graph (Sum.elim (rayRV.assignL L Fin.elim0 Fin.elim0 u)
        (fun i => L.rvPt (t i))) ↔ t = fun _ => v :=
    (rayRV_graph L u (fun i => some (t i))).trans
      ⟨fun h => funext fun i => Option.some.inj (congrFun (h.trans he.symm) i),
        fun h => h ▸ he⟩
  have hex : ∃! t : Fin 1 → RVLUnit L.carrier,
      Holds L.pt rayRV.graph (Sum.elim (rayRV.assignL L Fin.elim0 Fin.elim0 u)
        (fun i => L.rvPt (t i))) :=
    ⟨fun _ => v, (hf _).mpr rfl, fun t ht => (hf t).mp ht⟩
  have hform : rayRV.formL L Fin.elim0 Fin.elim0 u = ((vrvZ L.carrier v : ℚ) : WithTop ℚ) :=
    unitPresentation_value L _ (Term.var (Sum.inr 0)) v
      (congrArg (Sum.inr : L.RV → Pointed L.K L.pt) hv)
  unfold RVCode.weightL RVCode.fL graphValueL
  rw [dite_eq_left hex, (hf _).mp hex.choose_spec.1]
  simp only [hform, Fin.sum_univ_one, pow_two, vrvZ_mul, Int.cast_add, WithTop.coe_add]

private def rayRVIndex (L : PointedLocalField) :
    (Σ j : RayOrd, rvShell L (j.val : ℤ)) ≃ rayRV.pointsL L Fin.elim0 Fin.elim0 :=
  Equiv.ofBijective (fun a => ⟨fun _ => some a.2.val,
    (rayRV_mem L _).mpr ⟨a.2.val, rfl, by
      rw [a.2.property]
      exact_mod_cast a.1.property⟩⟩) (by
    constructor
    · rintro ⟨i, v⟩ ⟨j, w⟩ h
      have he : v.val = w.val := Option.some.inj (congrArg (fun u => u.val 0) h)
      have hij : i = j := Subtype.ext (Int.ofNat.inj (v.property.symm.trans
        ((congrArg (vrvZ L.carrier) he).trans w.property)))
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext he)
    · intro u
      obtain ⟨v, hv, hpos⟩ := (rayRV_mem L _).mp u.property
      let j : RayOrd := ⟨(vrvZ L.carrier v).toNat, by omega⟩
      refine ⟨⟨j, v, (Int.toNat_of_nonneg hpos.le).symm⟩, Subtype.ext ?_⟩
      exact funext fun i => by simpa only [Fin.eq_zero i] using hv.symm)

private theorem rayRV_ev (L : PointedLocalField) :
    rayRV.evL L Fin.elim0 Fin.elim0 = raySeries L := by
  unfold RVCode.evL
  rw [← (rayRVIndex L).tsum_eq, ENNReal.tsum_sigma', raySeries, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  rw [← tsum_rvShell L (j.val : ℤ)]
  apply tsum_congr
  intro v
  change qpowQ L.carrier (rayRV.weightL L Fin.elim0 Fin.elim0 (fun _ => some v.val)) = _
  rw [rayRV_weight L _ v.val rfl, qpowQ_coe_int, qpow_coe, pow_two, vrvZ_mul, v.property, two_mul]
  rfl

private theorem rayCode_vol (L : PointedLocalField) :
    rayCode.volL L Fin.elim0 Fin.elim0 =
      ∫⁻ x in maxIdeal L.carrier, absL L x ∂(haar L.carrier) := by
  unfold VFCode.volL
  let t : Fin rayCode.m → L.RV := Fin.elim0
  have : Subsingleton (Fin rayCode.m → L.RV) := inferInstanceAs (Subsingleton (Fin 0 → L.RV))
  rw [tsum_eq_single t (fun u hu => (hu (Subsingleton.elim u t)).elim)]
  let S := maxIdeal L.carrier ∩ ({0} : Set L.carrier)ᶜ
  let e := MeasurableEquiv.funUnique (Fin 1) L.carrier
  have he (x : Fin 1 → L.carrier) : e x = x 0 := rfl
  have hterm (x : Fin 1 → L.carrier) :
      (RVCode.rvVar (p := 0) (q := 0) (m := 0) (0 : Fin 1)).realize
        (M := Pointed L.K L.pt) (rayCode.assignL L Fin.elim0 Fin.elim0 x t) =
        Sum.inr (rvL L.carrier (x 0)) := by
    rw [RVCode.rvVar, rvTerm_eval]
    exact ConcreteValued.rvMap_eq (vL L.carrier) (x 0)
  have hf : rayCode.fibreL L Fin.elim0 Fin.elim0 t = e ⁻¹' S := by
    ext x
    change Holds L.pt (positiveRV (RVCode.rvVar 0)) _ ↔ x ∈ e ⁻¹' S
    rw [local_positiveRV L (rayCode.assignL L Fin.elim0 Fin.elim0 x t)
      (RVCode.rvVar 0) (rvL L.carrier (x 0)) (hterm x)]
    change (∃ u : RVLUnit L.carrier, rvL L.carrier (x 0) = some u ∧ 0 < vrvZ L.carrier u) ↔
      e x ∈ S
    rw [he]
    constructor
    · rintro ⟨u, hu, hpos⟩
      have hx : x 0 ≠ 0 := fun hz => by simp [hz, rvL, RVCalc.rv] at hu
      exact ⟨(vL_lt_one_iff hx).mpr ((vrvZ_rv hx hu) ▸ hpos), hx⟩
    · rintro ⟨hx, hx₀⟩
      let u := QuotientGroup.mk' (RVCalc.principalUnits (vL L.carrier)) (Units.mk0 (x 0) hx₀)
      have hu : rvL L.carrier (x 0) = some u := RVCalc.rv_of_ne hx₀
      exact ⟨u, hu, (vrvZ_rv hx₀ hu).symm ▸ (vL_lt_one_iff hx₀).mp hx⟩
  have hm : MeasurableSet S :=
    (isOpen_maxIdeal L.carrier).measurableSet.inter (measurableSet_singleton 0).compl
  rw [hf]
  calc
    _ = ∫⁻ x in e ⁻¹' S, absL L (e x) ∂(haarPi L.carrier 1) := by
      apply setLIntegral_congr_fun (hm.preimage e.measurable)
      intro x hx
      have hx₀ : x 0 ≠ 0 := (show x ∈ e ⁻¹' S from hx).2
      let u := QuotientGroup.mk' (RVCalc.principalUnits (vL L.carrier)) (Units.mk0 (x 0) hx₀)
      have hu : rvL L.carrier (x 0) = some u := RVCalc.rv_of_ne hx₀
      have hval := unitPresentation_value L _ (RVCode.rvVar (0 : Fin 1)) u
        ((hterm x).trans (congrArg Sum.inr hu))
      change qpowQ L.carrier ((unitPresentation (RVCode.rvVar 0)).valueL L _) =
        qpow L.carrier (ord L.carrier (e x))
      rw [hval, qpowQ_coe_int, he, ord_eq_of_rv L hu]
    _ = ∫⁻ x in S, absL L x ∂(haar L.carrier) :=
      (measurePreserving_funUnique (haar L.carrier) (Fin 1)).setLIntegral_comp_preimage_emb
        e.measurableEmbedding _ _
    _ = _ := by
      rw [← lintegral_inter_add_sdiff (absL L) (maxIdeal L.carrier) (measurableSet_singleton 0),
        integral_ray_zero L, zero_add, Set.sdiff_eq]

private theorem positiveRV_qf {α : Type} (t : LRVpt.Term α) : (positiveRV t).IsQF := by
  have hl (u v : LRVpt.Term α) : (PtTerm.le u v).IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF
  exact (BoundedFormula.IsAtomic.equal _ _).isQF.not.inf ((hl _ _).inf (hl _ _).not)

private theorem rayCode_family {M : Type} [LRV.Structure M] (ϖ : M)
    (hM : ModelsTheory ϖ ACVFpt) : rayCode.IsFamily ⊤ ϖ := by
  obtain ⟨h00, _, _⟩ := (modelsTheory_ACVFpt_iff ϖ).mp hM
  have hACVF : M ⊨ Axioms.ACVF := h00.mono (fun _ hσ => Or.inl (Or.inl hσ))
  intro s _
  refine ⟨fun _ _ _ => Formula.realize_top.mpr trivial, fun _ => ⟨fun _ _ => ?_, ?_⟩⟩
  · change {t : Fin 0 → M | _}.Finite
    exact Set.toFinite _
  · intro j x hx hdom
    have hrv : (RVCode.rvVar (0 : Fin 1)).realize (M := Pointed M ϖ) (Sum.elim s x) =
        iRv (x (Sum.inl 0)) :=
      rvTerm_eval ϖ _ _
    have hp := (positiveRV_holds ϖ (Sum.elim s x) (RVCode.rvVar (0 : Fin 1))).mp hdom
    have hn : iRv (x (Sum.inl 0)) ≠ iRVZero := hrv ▸ hp.1
    have hs (t : M) :
        Holds ϖ (rayCode.form.pres j).graph (Sum.elim (Sum.elim s x) (fun _ => t)) ↔
          t = iRv (x (Sum.inl 0)) := (unitPresentation_holds ϖ _ _ j t).trans
            (congrArg (fun v => t = v) hrv).to_iff
    exact ⟨⟨_, ⟨rv_mem hACVF (hx.1 0), (hs _).mpr rfl⟩, fun t ht => (hs t).mp ht.2⟩,
      fun t _ ht => (hs t).mp ht ▸ hn⟩

private theorem rayRV_family {M : Type} [LRV.Structure M] (ϖ : M) :
    rayRV.IsFamily ⊤ ϖ := by
  intro s _
  have hg (u t : Fin 1 → M) :
      Holds ϖ rayRV.graph (Sum.elim (Sum.elim s u) t) ↔ t = u := by
    change ((Term.var (Sum.inr (0 : Fin 1))).equal (Term.var (Sum.inl (Sum.inr 0)))).Realize
        (M := Pointed M ϖ) (Sum.elim (Sum.elim s u) t) ↔ _
    rw [Formula.realize_equal]
    change t 0 = u 0 ↔ t = u
    exact ⟨fun h => funext fun i => by simpa only [Fin.eq_zero i] using h, fun h => congrFun h 0⟩
  have hn (u : Fin 1 → M) (hu : Holds ϖ rayRV.dom (Sum.elim s u)) (i : Fin 1) :
      u i ≠ iRVZero := by
    rw [Fin.eq_zero i]
    exact ((positiveRV_holds ϖ (Sum.elim s u) (Term.var (Sum.inr 0))).mp hu).1
  refine ⟨fun _ _ _ => Formula.realize_top.mpr trivial, fun _ => ⟨?_, ?_, ?_⟩⟩
  · intro u hu hd
    refine ⟨⟨u, ⟨hu, (hg u u).mpr rfl⟩, fun t ht => (hg u t).mp ht.2⟩, ?_⟩
    intro t _ ht
    rw [(hg u t).mp ht]
    exact hn u hd
  · intro t _
    apply (Set.finite_singleton t).subset
    intro u hu
    exact Set.mem_singleton_iff.mpr ((hg u t).mp hu.2.2).symm
  · intro j u hu hd
    have hp (t : M) : Holds ϖ (rayRV.form.pres j).graph
        (Sum.elim (Sum.elim s u) (fun _ => t)) ↔ t = u 0 :=
      unitPresentation_holds ϖ _ (Term.var (Sum.inr 0)) j t
    refine ⟨⟨u 0, ⟨hu 0, (hp _).mpr rfl⟩, fun t ht => (hp t).mp ht.2⟩, ?_⟩
    intro t _ ht
    rw [(hp t).mp ht]
    exact hn u hd 0

private theorem rayRV_lift_dom_iff {M : Type} [LRV.Structure M] (ϖ : M) (x u : M) :
    Holds ϖ rayRV.lift.dom (Sum.elim noParams (Sum.elim ![x] ![u])) ↔
      Holds ϖ rayCode.dom (Sum.elim noParams (Sum.elim ![x] Fin.elim0)) ∧ u = iRv x := by
  have h1 :
      Holds ϖ (rayRV.dom.relabel (Sum.map id (fun j : Fin 1 => (Sum.inr j : Fin 1 ⊕ Fin 1))))
        (Sum.elim noParams (Sum.elim ![x] ![u])) ↔
        u ≠ iRVZero ∧ (iLe (M := M) iRVOne u ∧ ¬ iLe (M := M) u iRVOne) := by
    refine (Formula.realize_relabel (M := Pointed M ϖ)).trans ?_
    have hcomp :
        Sum.elim noParams (Sum.elim ![x] ![u]) ∘
          Sum.map id (fun j : Fin 1 => (Sum.inr j : Fin 1 ⊕ Fin 1)) =
          Sum.elim noParams ![u] := by
      funext idx
      rcases idx with a | j <;> rfl
    change Holds ϖ (positiveRV (Term.var (Sum.inr 0))) (Sum.elim noParams (Sum.elim ![x] ![u]) ∘ _) ↔ _
    rw [hcomp]
    exact positiveRV_holds ϖ (Sum.elim noParams ![u]) (Term.var (Sum.inr 0))
  have h2 :
      Holds ϖ (rayRV.graph.subst (Sum.elim
          (Sum.elim (fun a => Term.var (Sum.inl a))
            (fun j : Fin 1 => Term.var (Sum.inr (Sum.inr j))))
          (fun i : Fin 1 => RVCode.rvVar (p := 0) (q := 0) (m := 1) i)))
        (Sum.elim noParams (Sum.elim ![x] ![u])) ↔ u = iRv x := by
    change BoundedFormula.Realize (M := Pointed M ϖ)
      (rayRV.graph.subst _) (Sum.elim noParams (Sum.elim ![x] ![u])) default ↔ _
    rw [BoundedFormula.realize_subst]
    change ((Term.var (Sum.inr (0 : Fin 1))).equal (Term.var (Sum.inl (Sum.inr 0)))).Realize
        (M := Pointed M ϖ) _ ↔ _
    rw [Formula.realize_equal]
    simp only [Term.realize_var, Sum.elim_inr, Sum.elim_inl]
    have hrv : (RVCode.rvVar (p := 0) (q := 0) (m := 1) (0 : Fin 1)).realize
        (M := Pointed M ϖ) (Sum.elim noParams (Sum.elim ![x] ![u])) = iRv x :=
      rvTerm_eval ϖ _ _
    change (RVCode.rvVar (p := 0) (q := 0) (m := 1) (0 : Fin 1)).realize
        (M := Pointed M ϖ) (Sum.elim noParams (Sum.elim ![x] ![u])) = u ↔ u = iRv x
    rw [hrv]
    exact eq_comm
  have hcode :
      Holds ϖ rayCode.dom (Sum.elim noParams (Sum.elim ![x] Fin.elim0)) ↔
        iRv x ≠ iRVZero ∧ (iLe (M := M) iRVOne (iRv x) ∧ ¬ iLe (M := M) (iRv x) iRVOne) := by
    have hrv : (RVCode.rvVar (p := 0) (q := 0) (m := 0) (0 : Fin 1)).realize
        (M := Pointed M ϖ) (Sum.elim noParams (Sum.elim ![x] Fin.elim0)) = iRv x :=
      rvTerm_eval ϖ _ _
    have hp := positiveRV_holds ϖ (Sum.elim noParams (Sum.elim ![x] Fin.elim0))
      (RVCode.rvVar (p := 0) (q := 0) (m := 0) (0 : Fin 1))
    change Holds ϖ (positiveRV (RVCode.rvVar (0 : Fin 1))) _ ↔ _
    rw [hp]
    dsimp only
    rw [hrv]
  refine (Formula.realize_inf (M := Pointed M ϖ)).trans ((and_congr h1 h2).trans ?_)
  rw [hcode]
  constructor
  · rintro ⟨hp, rfl⟩
    exact ⟨hp, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨hp, rfl⟩

private theorem rayRV_lift_form_iff {M : Type} [LRV.Structure M] (ϖ : M)
    (x t : M) (j : Fin 1) :
    Holds ϖ (rayCode.form.pres j).graph
        (Sum.elim (Sum.elim noParams (Sum.elim ![x] Fin.elim0)) (fun _ => t)) ↔
      Holds ϖ (rayRV.lift.form.pres j).graph
        (Sum.elim (Sum.elim noParams (Sum.elim ![x] ![iRv x])) (fun _ => t)) := by
  have h1 :
      Holds ϖ (rayCode.form.pres j).graph
          (Sum.elim (Sum.elim noParams (Sum.elim ![x] Fin.elim0)) (fun _ => t)) ↔
        t = iRv x := by
    have hrv : (RVCode.rvVar (p := 0) (q := 0) (m := 0) (0 : Fin 1)).realize
        (M := Pointed M ϖ) (Sum.elim noParams (Sum.elim ![x] Fin.elim0)) = iRv x :=
      rvTerm_eval ϖ _ _
    exact (unitPresentation_holds ϖ _ _ j t).trans (by rw [hrv])
  have h2 :
      Holds ϖ (rayRV.lift.form.pres j).graph
          (Sum.elim (Sum.elim noParams (Sum.elim ![x] ![iRv x])) (fun _ => t)) ↔
        t = iRv x := by
    refine (Formula.realize_relabel (M := Pointed M ϖ)).trans ?_
    have hcomp :
        Sum.elim (Sum.elim noParams (Sum.elim ![x] ![iRv x])) (fun _ : Fin 1 => t) ∘
          Sum.map (Sum.map id (fun i : Fin 1 => (Sum.inr i : Fin 1 ⊕ Fin 1))) (id : Fin 1 → Fin 1) =
          Sum.elim (Sum.elim noParams ![iRv x]) (fun _ : Fin 1 => t) := by
      funext idx
      rcases idx with (a | i) | i <;> rfl
    change Holds ϖ (rayRV.form.pres j).graph
      (Sum.elim (Sum.elim noParams (Sum.elim ![x] ![iRv x])) (fun _ : Fin 1 => t) ∘ _) ↔ _
    rw [hcomp]
    exact unitPresentation_holds ϖ _ (Term.var (Sum.inr 0)) j t
  exact h1.trans h2.symm

private theorem rayRV_lift_realizes_objectLift {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (ground : SpecialTransformations.Section3.GammaParameters.Base (M := M))
    (ϖ : M) (U : DiamondIntegral.Section3.GammaGroundMeasuredRVObject hc ground 1)
    (hU : rayRV.RealizesIn hc ground ϖ noParams U) :
    rayRV.lift.RealizesIn hc ground ϖ noParams
      (DiamondIntegral.Section3.gammaGroundMeasuredObjectLift U) := by
  refine ⟨hU.arity, ?_, ?_⟩
  · intro x t
    change (∃ u : U.underlying.domain, u.val = (fun j => t (Fin.cast hU.arity j)) ∧
      (U.underlying.volume u).val = DiamondIntegral.Section2.tupleRV M x) ↔ _
    have hdom := hU.dom t
    constructor
    · rintro ⟨u, hu, hvol⟩
      have huDom : (fun j => t (Fin.cast hU.arity j)) ∈ U.underlying.domain.carrier :=
        hu ▸ u.property
      have hdomRV : Holds ϖ rayRV.dom (Sum.elim noParams (fun j => (t j).val)) := hdom.mp huDom
      have hgraphRV : Holds ϖ rayRV.graph
          (Sum.elim (Sum.elim noParams (fun j => (t j).val))
            (fun i => (DiamondIntegral.Section2.tupleRV M x i).val)) := by
        have hcast : (fun j : Fin 1 => (u.val (Fin.cast hU.arity.symm j)).val) =
            fun j => (t j).val := by
          funext j
          have := congrFun hu (Fin.cast hU.arity.symm j)
          exact congrArg Subtype.val (this.trans (congrArg t (Fin.ext rfl)))
        have hg := hU.graph u (fun i => (DiamondIntegral.Section2.tupleRV M x i).val)
          (fun i => (DiamondIntegral.Section2.tupleRV M x i).property)
        rw [hcast] at hg
        exact hg.mpr (by funext i; exact congrArg (fun v => (v i).val) hvol.symm)
      refine (Formula.realize_inf (M := Pointed M ϖ)).mpr ⟨?_, ?_⟩
      · refine (Formula.realize_relabel (M := Pointed M ϖ)).mpr ?_
        have hcomp :
            Sum.elim noParams (Sum.elim (fun i => (x i).val) (fun j => (t j).val)) ∘
              Sum.map id (fun j : Fin 1 => (Sum.inr j : Fin 1 ⊕ Fin 1)) =
              Sum.elim noParams (fun j => (t j).val) := by
          funext idx; rcases idx with a | j <;> rfl
        change Holds ϖ rayRV.dom (_ ∘ _)
        rwa [hcomp]
      · change BoundedFormula.Realize (M := Pointed M ϖ) (rayRV.graph.subst _) _ default
        rw [BoundedFormula.realize_subst]
        have hcomp :
            (fun a => (Sum.elim
              (Sum.elim (fun b => Term.var (Sum.inl b))
                (fun j : Fin 1 => Term.var (Sum.inr (Sum.inr j))))
              (fun i : Fin 1 => RVCode.rvVar (p := 0) (q := 0) (m := 1) i) a).realize
              (M := Pointed M ϖ)
              (Sum.elim noParams (Sum.elim (fun i => (x i).val) (fun j => (t j).val)))) =
            (Sum.elim (Sum.elim noParams (fun j => (t j).val))
              (fun i => (DiamondIntegral.Section2.tupleRV M x i).val) : _ → Pointed M ϖ) := by
          funext idx
          rcases idx with (a | j) | i
          · rfl
          · rfl
          · exact rvTerm_eval ϖ _ _
        rw [hcomp]
        exact hgraphRV
    · intro hlift
      obtain ⟨h1, h2⟩ := (Formula.realize_inf (M := Pointed M ϖ)).mp hlift
      have hdomRV : Holds ϖ rayRV.dom (Sum.elim noParams (fun j => (t j).val)) := by
        have h1' := (Formula.realize_relabel (M := Pointed M ϖ)).mp h1
        have hcomp :
            Sum.elim noParams (Sum.elim (fun i => (x i).val) (fun j => (t j).val)) ∘
              Sum.map id (fun j : Fin 1 => (Sum.inr j : Fin 1 ⊕ Fin 1)) =
              Sum.elim noParams (fun j => (t j).val) := by
          funext idx; rcases idx with a | j <;> rfl
        change Holds ϖ rayRV.dom (_ ∘ _) at h1'
        rwa [hcomp] at h1'
      have huDom : (fun j => t (Fin.cast hU.arity j)) ∈ U.underlying.domain.carrier := hdom.mpr hdomRV
      let u : U.underlying.domain := ⟨fun j => t (Fin.cast hU.arity j), huDom⟩
      refine ⟨u, rfl, ?_⟩
      have hgraphRV : Holds ϖ rayRV.graph
          (Sum.elim (Sum.elim noParams (fun j => (t j).val))
            (fun i => (DiamondIntegral.Section2.tupleRV M x i).val)) := by
        change BoundedFormula.Realize (M := Pointed M ϖ) (rayRV.graph.subst _) _ default at h2
        rw [BoundedFormula.realize_subst] at h2
        have hcomp :
            (fun a => (Sum.elim
              (Sum.elim (fun b => Term.var (Sum.inl b))
                (fun j : Fin 1 => Term.var (Sum.inr (Sum.inr j))))
              (fun i : Fin 1 => RVCode.rvVar (p := 0) (q := 0) (m := 1) i) a).realize
              (M := Pointed M ϖ)
              (Sum.elim noParams (Sum.elim (fun i => (x i).val) (fun j => (t j).val)))) =
            (Sum.elim (Sum.elim noParams (fun j => (t j).val))
              (fun i => (DiamondIntegral.Section2.tupleRV M x i).val) : _ → Pointed M ϖ) := by
          funext idx
          rcases idx with (a | j) | i
          · rfl
          · rfl
          · exact rvTerm_eval ϖ _ _
        rw [hcomp] at h2
        exact h2
      have hcast : (fun j : Fin 1 => (u.val (Fin.cast hU.arity.symm j)).val) =
          fun j => (t j).val := by
        funext j
        simp [u]
      have hg := hU.graph u (fun i => (DiamondIntegral.Section2.tupleRV M x i).val)
        (fun i => (DiamondIntegral.Section2.tupleRV M x i).property)
      rw [hcast] at hg
      have heq := hg.mp hgraphRV
      funext i
      exact Subtype.ext (congrFun heq i).symm
  · intro w
    obtain ⟨γ, hγ, hprod⟩ := hU.form (DiamondIntegral.Section3.gammaGroundObjectLiftLabel U.underlying w)
    refine ⟨γ, fun (j : Fin rayRV.form.r) => ?_, ?_⟩
    · obtain ⟨t, ht, hpow⟩ := hγ j
      refine ⟨t, fun t' ht' => ?_, hpow⟩
      refine (Formula.realize_relabel (M := Pointed M ϖ)).trans ?_
      have hcomp :
          Sum.elim (Sum.elim noParams (Sum.elim (fun i => (w.val.1 i).val)
              (fun k : Fin 1 => (w.val.2 (Fin.cast hU.arity.symm k)).val))) (fun _ : Fin 1 => t') ∘
            Sum.map (Sum.map id (fun k : Fin 1 => (Sum.inr k : Fin 1 ⊕ Fin 1))) (id : Fin 1 → Fin 1) =
            Sum.elim (Sum.elim noParams (fun k : Fin 1 => (w.val.2 (Fin.cast hU.arity.symm k)).val))
              (fun _ : Fin 1 => t') := by
        funext idx
        rcases idx with (a | k) | k <;> rfl
      exact (Iff.of_eq (congrArg (Holds ϖ (rayRV.form.pres j).graph) hcomp)).trans (ht t' ht')
    · rw [DiamondIntegral.Section3.gammaGroundMeasuredObjectLift_form]
      exact hprod

private theorem rayCode_iso_rayRV_lift {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (DiamondIntegral.Section2.VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (ϖ : M) (S : PaperBase M)
    (A B : DiamondIntegral.Section3.GammaGroundMeasuredVFData hc S.toGammaGroundContext.base 1)
    (hA : rayCode.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A)
    (hB : rayRV.lift.RealizesIn hc S.toGammaGroundContext.base ϖ noParams B) :
    Nonempty (DiamondIntegral.Section3.GammaGroundMeasuredVFHom
      S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
      S.toGammaGroundContext.small_real hv A B) := by
  rcases A with ⟨mA, domA, finA, formA⟩
  rcases B with ⟨mB, domB, finB, formB⟩
  have hmA : mA = 0 := hA.arity
  have hmB : mB = 1 := hB.arity
  subst hmA
  subst hmB
  let ground := S.toGammaGroundContext.base
  let gGlobal :=
    ((DiamondIntegral.Section3.universalProductFst
        (SpecialTransformations.Section4.rawVFSpace (M := M) 1)
        (SpecialTransformations.Section4.rawRVSpace 0) ground.real).pair
      ((DiamondIntegral.Section3.universalTupleRVMap ground.real 1).comp
        (DiamondIntegral.Section3.universalProductFst
          (SpecialTransformations.Section4.rawVFSpace (M := M) 1)
          (SpecialTransformations.Section4.rawRVSpace 0) ground.real))).toUniv
  have hmem (p : domA) : (gGlobal ⟨p.val, Set.mem_univ _⟩).val ∈ domB.carrier := by
    have hdomA : Holds ϖ rayCode.dom
        (Sum.elim noParams (Sum.elim ![(p.val.1 0).val] Fin.elim0)) := by
      have hp := (hA.dom p.val.1 p.val.2).mp p.property
      have he : Sum.elim noParams (Sum.elim (fun i => (p.val.1 i).val) (fun j => (p.val.2 j).val)) =
          Sum.elim noParams (Sum.elim ![(p.val.1 0).val] Fin.elim0) := by
        funext idx
        rcases idx with a | (i | j)
        · rfl
        · rw [Fin.eq_zero i]; rfl
        · exact j.elim0
      rwa [he] at hp
    have hdomB : Holds ϖ rayRV.lift.dom
        (Sum.elim noParams (Sum.elim ![(p.val.1 0).val] ![iRv (p.val.1 0).val])) :=
      (rayRV_lift_dom_iff ϖ (p.val.1 0).val (iRv (p.val.1 0).val)).mpr ⟨hdomA, rfl⟩
    have hmap : (gGlobal ⟨p.val, Set.mem_univ _⟩).val =
        (p.val.1, SpecialTransformations.Section4.tupleRV p.val.1) := rfl
    rw [hmap]
    refine (hB.dom p.val.1 (SpecialTransformations.Section4.tupleRV p.val.1)).mpr ?_
    have he : Sum.elim noParams (Sum.elim (fun i => (p.val.1 i).val)
          (fun j => (SpecialTransformations.Section4.tupleRV p.val.1 j).val)) =
        Sum.elim noParams (Sum.elim ![(p.val.1 0).val] ![iRv (p.val.1 0).val]) := by
      funext idx
      rcases idx with a | (i | j)
      · rfl
      · rw [Fin.eq_zero i]; rfl
      · rw [Fin.eq_zero j]; rfl
    exact (congrArg (Holds ϖ rayRV.lift.dom) he).mpr hdomB
  let g : DiamondIntegral.Section3.GammaGroundMap domA domB :=
    DiamondIntegral.Section3.GammaGroundMap.ofGlobal domA domB gGlobal hmem
  have hbij : Function.Bijective g := by
    constructor
    · intro p q h
      have hvf : p.val.1 = q.val.1 := congrArg (fun z => z.val.1) h
      exact Subtype.ext (Prod.ext hvf (funext fun j => j.elim0))
    · intro q
      have hq := (hB.dom q.val.1 q.val.2).mp q.property
      have he : Sum.elim noParams (Sum.elim (fun i => (q.val.1 i).val) (fun j => (q.val.2 j).val)) =
          Sum.elim noParams (Sum.elim ![(q.val.1 0).val] ![(q.val.2 0).val]) := by
        funext idx
        rcases idx with a | (i | j)
        · rfl
        · rw [Fin.eq_zero i]; rfl
        · rw [Fin.eq_zero j]; rfl
      have hq' := (congrArg (Holds ϖ rayRV.lift.dom) he).mp hq
      obtain ⟨hdomA, hrvEq⟩ := (rayRV_lift_dom_iff ϖ (q.val.1 0).val (q.val.2 0).val).mp hq'
      have hpMem : (q.val.1, Fin.elim0) ∈ domA.carrier := by
        refine (hA.dom q.val.1 Fin.elim0).mpr ?_
        have he' : Sum.elim noParams (Sum.elim (fun i => (q.val.1 i).val)
              (fun j : Fin 0 => ((Fin.elim0 : Fin 0 → CanonicalRV.RVSort M) j).val)) =
            Sum.elim noParams (Sum.elim ![(q.val.1 0).val] Fin.elim0) := by
          funext idx
          rcases idx with a | (i | j)
          · rfl
          · rw [Fin.eq_zero i]; rfl
          · exact j.elim0
        exact (congrArg (Holds ϖ rayCode.dom) he').mpr hdomA
      refine ⟨⟨(q.val.1, Fin.elim0), hpMem⟩, Subtype.ext (Prod.ext rfl ?_)⟩
      funext j
      rw [Fin.eq_zero j]
      exact Subtype.ext hrvEq.symm
  have hform (p : domA) :
      DiamondIntegral.Section3.gammaGroundFormValue formB (g p) =
        DiamondIntegral.Section3.gammaGroundFormValue formA p := by
    obtain ⟨γA, hγA, hprodA⟩ := hA.form p
    obtain ⟨γB, hγB, hprodB⟩ := hB.form (g p)
    obtain ⟨tA, htA, hpowA⟩ := hγA (0 : Fin 1)
    obtain ⟨tB, htB, hpowB⟩ := hγB (0 : Fin 1)
    rw [hprodA, hprodB]
    change (∏ j : Fin 1, γB j) = (∏ j : Fin 1, γA j)
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    have hpowA' : γA (0 : Fin 1) = DiamondIntegral.Section2.rvFiniteValue tA := by
      simpa using hpowA
    have hpowB' : γB (0 : Fin 1) = DiamondIntegral.Section2.rvFiniteValue tB := by
      simpa [RVCode.lift, FormCode.relabel, PresCode.relabel] using hpowB
    rw [hpowA', hpowB']
    have htEq : tA = tB := by
      have h1 := (htA tA.val.val tA.val.property).mpr rfl
      have he1 :
          Sum.elim (Sum.elim noParams (Sum.elim (fun i => (p.val.1 i).val)
              (fun j : Fin 0 => (p.val.2 (Fin.cast hA.arity.symm j)).val))) (fun _ : Fin 1 => tA.val.val) =
          Sum.elim (Sum.elim noParams (Sum.elim ![(p.val.1 0).val] Fin.elim0)) (fun _ : Fin 1 => tA.val.val) := by
        funext idx
        rcases idx with (a | (i | j)) | k
        · rfl
        · rw [Fin.eq_zero i]; rfl
        · exact j.elim0
        · rfl
      have h1' := (congrArg (Holds ϖ (rayCode.form.pres (0 : Fin 1)).graph) he1).mp h1
      have h2 := (rayRV_lift_form_iff ϖ (p.val.1 0).val tA.val.val 0).mp h1'
      have he2 :
          Sum.elim (Sum.elim noParams (Sum.elim ![(p.val.1 0).val] ![iRv (p.val.1 0).val]))
              (fun _ : Fin 1 => tA.val.val) =
          Sum.elim (Sum.elim noParams (Sum.elim (fun i => ((g p).val.1 i).val)
              (fun j : Fin 1 => ((g p).val.2 (Fin.cast hB.arity.symm j)).val)))
              (fun _ : Fin 1 => tA.val.val) := by
        funext idx
        rcases idx with (a | (i | j)) | k
        · rfl
        · rw [Fin.eq_zero i]; rfl
        · rw [Fin.eq_zero j]; rfl
        · rfl
      have h2' := (congrArg (Holds ϖ (rayRV.lift.form.pres (0 : Fin 1)).graph) he2).mp h2
      exact Subtype.ext (Subtype.ext ((htB tA.val.val tA.val.property).mp h2'))
    rw [htEq]
  let f := DiamondIntegral.Section3.gammaEssentialOfBijection
    (show DiamondIntegral.Section3.GammaGroundBijection domA domB from ⟨g, hbij⟩)
  refine ⟨DiamondIntegral.Section3.gammaMeasuredHomOfGenericEssential
    S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
    S.toGammaGroundContext.small_real hv f (fun p hp => ?_)⟩
  obtain ⟨J, hJ, hweight⟩ := DiamondIntegral.Section3.GammaGroundEssentialVFMap.preservesGeneric_id
    S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
    S.toGammaGroundContext.small_real hv SpecialTransformations.Section3.Values.vfValueHom
    (DiamondIntegral.Section3.gammaGroundMeasuredVFWeight ⟨0, domA, finA, formA⟩) p hp
  refine ⟨J, DiamondIntegral.Section3.gammaGroundJacobian_transfer_VF
    S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
    S.toGammaGroundContext.small_real hv (DiamondIntegral.Section3.GammaGroundMap.id domA) g
    (fun _ => rfl) p hp J hJ, ?_⟩
  change DiamondIntegral.Section3.gammaGroundMeasuredVFWeight ⟨0, domA, finA, formA⟩ p =
    DiamondIntegral.Section3.gammaGroundMeasuredVFWeight ⟨1, domB, finB, formB⟩ (g p) * _
  rw [show DiamondIntegral.Section3.gammaGroundMeasuredVFWeight ⟨1, domB, finB, formB⟩ (g p) =
      DiamondIntegral.Section3.gammaGroundMeasuredVFWeight ⟨0, domA, finA, formA⟩ p from
    congrArg Subtype.val (hform p)]
  exact hweight

/-- The datum `(V, ℓ, c, Δ, h, g)` of formula (4.1) for the example `(𝔪 ∖ {0}, vv)` of
Remark 4.4 (3): `V` is a point (`m = 0`), `ℓ = 1`, `r = 0`, `Δ = {γ > 0}`, and `h(γ) = 2γ`. -/
@[reducible] def rayUnifTerm : UnifTerm 0 0 where
  m := 0
  V := ⊤
  ℓ := 1
  r := 0
  c := ⊤
  Δ := [ [GammaHomogeneousAtom.oneLt (fun _ => (1 : ℤ))] ]
  h := ![2]
  g := Fin.elim0

private theorem rayUnifTerm_valid : rayUnifTerm.Valid ⊤ := by
  refine ⟨BoundedFormula.IsQF.top, BoundedFormula.IsQF.top, fun K _ ϖ _ => ⟨?_, ?_⟩⟩
  · intro b _
    refine ⟨fun u _ _ => ⟨?_, fun j => j.elim0⟩, fun _ _ _ _ _ _ j => j.elim0⟩
    exact (Formula.realize_top (M := SpecializingHK.PaperI.Section2.Pointed K ϖ)
      (v := SpecializingHK.PaperI.Section2.Pointed.mk ϖ ∘ b)).mpr trivial
  · intro b _ _
    refine ⟨Fin.elim0, fun i => i.elim0, ?_, fun z' _ _ => funext fun i => i.elim0⟩
    exact (Formula.realize_top (M := SpecializingHK.PaperI.Section2.Pointed K ϖ)
      (v := SpecializingHK.PaperI.Section2.Pointed.mk ϖ ∘
        Sum.elim b (Sum.elim Fin.elim0 Fin.elim0))).mpr trivial

private theorem rayUnifTerm_deltaL (L : PointedLocalField) :
    rayUnifTerm.deltaL L Fin.elim0 = {γ : Fin 1 → ℤ | 0 < γ 0} := by
  ext γ
  simp only [UnifTerm.deltaL, Set.mem_ofPred_eq, rayUnifTerm, GammaNormalForm.eval,
    List.mem_singleton, exists_eq_left, GammaHomogeneousSystem.HoldsIn,
    forall_eq, GammaHomogeneousAtom.HoldsIn, Fin.sum_univ_add, Fin.sum_univ_one,
    Fin.sum_univ_zero, add_zero, Fin.append_left, one_zsmul]
  exact Int.cast_pos

private theorem rayUnifTerm_expo (L : PointedLocalField) (γ : Fin 1 → ℤ) :
    rayUnifTerm.expo L Fin.elim0 Fin.elim0 γ = 2 * (γ 0 : ℝ) := by
  unfold UnifTerm.expo linForm
  simp only [rayUnifTerm, Fin.sum_univ_add, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero,
    Fin.append_left]
  change (((2 : ℚ) * (γ 0 : ℚ) : ℚ) : ℝ) = 2 * (γ 0 : ℝ)
  push_cast
  rfl

private theorem unifLHS_rayCode (L : PointedLocalField) :
    unifLHS rayCode Fin.elim0 L Fin.elim0 Fin.elim0 = rayCode.volL L Fin.elim0 Fin.elim0 := by
  simp [unifLHS, VFCode.volL, integrandL]

private theorem rayUnifTerm_valueL (L : PointedLocalField) :
    rayUnifTerm.valueL L Fin.elim0 Fin.elim0 = raySeries L := by
  have hfib : fibreRVL rayUnifTerm.V L Fin.elim0 = {Fin.elim0} := by
    ext u
    simp only [fibreRVL, Set.mem_ofPred_eq, Set.mem_singleton_iff, PointedLocalField.HoldsAt₂,
      rayUnifTerm]
    refine ⟨fun _ => funext fun j => j.elim0, fun _ => ?_⟩
    exact (Formula.realize_top (M := SpecializingHK.PaperI.Section2.Pointed L.K L.pt)
      (v := SpecializingHK.PaperI.Section2.Pointed.mk L.pt ∘ _)).mpr trivial
  let e : RayOrd ≃ rayUnifTerm.deltaL L Fin.elim0 :=
    { toFun := fun j => ⟨![(j.val : ℤ)], by
        rw [rayUnifTerm_deltaL]
        change 0 < (j.val : ℤ)
        exact_mod_cast j.property⟩
      invFun := fun γ => ⟨(γ.val 0).toNat, by
        have h : 0 < γ.val 0 := by
          simpa only [rayUnifTerm_deltaL, Set.mem_ofPred_eq] using γ.property
        omega⟩
      left_inv := fun j => Subtype.ext (Int.toNat_natCast j.val)
      right_inv := fun γ => Subtype.ext (funext fun i => by
        rw [Fin.eq_zero i]
        have h : 0 < γ.val 0 := by
          simpa only [rayUnifTerm_deltaL, Set.mem_ofPred_eq] using γ.property
        change ((γ.val 0).toNat : ℤ) = γ.val 0
        omega) }
  unfold UnifTerm.valueL raySeries
  rw [hfib, Set.encard_singleton, ENat.toENNReal_one, one_mul, pow_one, ← e.tsum_eq]
  congr 1
  apply tsum_congr
  intro j
  rw [rayUnifTerm_expo]
  change (L.q : ℝ≥0∞) ^ (-(2 * ((j.val : ℤ) : ℝ))) = (L.q : ℝ≥0∞) ^ (-(2 * (j.val : ℤ)))
  rw [← ENNReal.rpow_intCast]
  congr 1
  push_cast
  ring

private theorem rayRV_weight_two_mul (L : PointedLocalField)
    (u : Fin 1 → L.RV) (v : RVLUnit L.carrier) (γ : ℤ)
    (hu : u 0 = some v) (hγ : vrvZ L.carrier v = γ) :
    rayRV.weightL L Fin.elim0 Fin.elim0 u = (((2 * γ : ℤ) : ℚ) : WithTop ℚ) := by
  rw [rayRV_weight L u v hu, pow_two, vrvZ_mul, hγ, two_mul]

/-- **Remark 4.4 (3).** “The integral of `|x|_L` over `𝔪_L` is the specialization of
`(𝔪 ∖ {0}, vv)`, whose contraction is `(RV^{∘∘}, id, vrv)`. … In (4.1) the weight on the value
group part is an arbitrary linear form `h_i`, in the example `2γ`.”

* Both `rayCode` and `rayRV` are quantifier-free codes defining families in every model of
  `ACVFpt`.
* In every model `(M, ϖ)` of `ACVFpt`, the map `x ↦ (x, rv(x))` identifies the points of
  `rayCode` with the points of `rayRV.lift` (`𝕃(RV^{∘∘}, id, vrv)`), preserving the
  presentation graphs of the volume forms with unchanged `VF` coordinate (Jacobian `1`).
* Over any `PaperBase` containing `ϖ`, `rayCode` and `rayRV` realize objects of `μVF[1]` and
  `μRV[1]`, `rayRV.lift` realizes the lift `𝕃`, and the objects realized by `rayCode` and
  `rayRV.lift` are isomorphic in `μVF[1]`.
* The formula (4.1) datum `rayUnifTerm` (with `m = 0`, `ℓ = 1`, `r = 0`, `Δ = {γ > 0}`,
  `h(γ) = 2γ`, `l = 0`) is valid (`rayUnifTerm.Valid ⊤`), and in every `L ∈ 𝔏`,
  ```
  unifLHS rayCode Fin.elim0 L Fin.elim0 Fin.elim0 = rayUnifTerm.valueL L Fin.elim0 Fin.elim0
    = (q_L − 1) · ∑_{γ > 0} q_L^{−2γ}.
  ```
* Locally in every `L ∈ 𝔏`, the two codes have the same specialization `raySeries L`, and the
  combined RV weight of `rayRV` at a point `u` with `vrv(u) = γ` is `vrv(u²) = 2γ`. -/
def Rem44RayContraction : Prop :=
  rayCode.IsQF ∧ rayRV.IsQF ∧
  (∀ (M : Type) [LRV.Structure M] (ϖ : M), ModelsTheory ϖ ACVFpt →
    rayCode.IsFamily ⊤ ϖ ∧ rayRV.IsFamily ⊤ ϖ) ∧
  (∀ (M : Type) [LRV.Structure M] (ϖ : M), ModelsTheory ϖ ACVFpt →
    (∀ x u : M, iVF x → iRV u →
      (Holds ϖ rayRV.lift.dom (Sum.elim noParams (Sum.elim ![x] ![u])) ↔
        Holds ϖ rayCode.dom (Sum.elim noParams (Sum.elim ![x] Fin.elim0)) ∧ u = iRv x)) ∧
    (∀ (x t : M) (j : Fin 1), iVF x → iRV t →
      (Holds ϖ (rayCode.form.pres j).graph
          (Sum.elim (Sum.elim noParams (Sum.elim ![x] Fin.elim0)) (fun _ => t)) ↔
        Holds ϖ (rayRV.lift.form.pres j).graph
          (Sum.elim (Sum.elim noParams (Sum.elim ![x] ![iRv x])) (fun _ => t))))) ∧
  (∀ {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (DiamondIntegral.Section2.VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (ϖ : M), ModelsTheory ϖ ACVFpt → ∀ (S : PaperBase M), ϖ ∈ S.base →
    (∃ A : DiamondIntegral.Section3.GammaGroundMeasuredVFData hc S.toGammaGroundContext.base 1,
      rayCode.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A) ∧
    (∃ U : DiamondIntegral.Section3.GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base 1,
      rayRV.RealizesIn hc S.toGammaGroundContext.base ϖ noParams U ∧
      rayRV.lift.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
        (DiamondIntegral.Section3.gammaGroundMeasuredObjectLift U)) ∧
    ∀ (A B : DiamondIntegral.Section3.GammaGroundMeasuredVFData hc S.toGammaGroundContext.base 1),
      rayCode.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A →
      rayRV.lift.RealizesIn hc S.toGammaGroundContext.base ϖ noParams B →
      Nonempty (DiamondIntegral.Section3.GammaGroundMeasuredVFHom
        S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
        S.toGammaGroundContext.small_real hv A B)) ∧
  (rayUnifTerm.m = 0 ∧ rayUnifTerm.ℓ = 1 ∧ rayUnifTerm.r = 0 ∧ rayUnifTerm.h = ![2] ∧
    rayUnifTerm.Valid ⊤) ∧
  ∀ L : PointedLocalField,
    rayCode.volL L Fin.elim0 Fin.elim0 = (∫⁻ x in maxIdeal L.carrier, absL L x ∂(haar L.carrier)) ∧
    rayRV.evL L Fin.elim0 Fin.elim0 = rayCode.volL L Fin.elim0 Fin.elim0 ∧
    rayRV.evL L Fin.elim0 Fin.elim0 = raySeries L ∧
    rayRV.lift.volL L Fin.elim0 Fin.elim0 = rayCode.volL L Fin.elim0 Fin.elim0 ∧
    rayUnifTerm.deltaL L Fin.elim0 = {γ : Fin 1 → ℤ | 0 < γ 0} ∧
    (∀ γ : Fin 1 → ℤ, rayUnifTerm.expo L Fin.elim0 Fin.elim0 γ = 2 * (γ 0 : ℝ)) ∧
    unifLHS rayCode Fin.elim0 L Fin.elim0 Fin.elim0 = rayUnifTerm.valueL L Fin.elim0 Fin.elim0 ∧
    (∀ γ : ℤ, Nat.card (rvShell L γ) = L.q - 1) ∧
    (∀ u : Fin 1 → L.RV, ∀ v : RVLUnit L.carrier, u 0 = some v →
      rayRV.weightL L Fin.elim0 Fin.elim0 u = ((vrvZ L.carrier (v ^ 2) : ℚ) : WithTop ℚ)) ∧
    ∀ (u : Fin 1 → L.RV) (v : RVLUnit L.carrier) (γ : ℤ), u 0 = some v → vrvZ L.carrier v = γ →
      rayRV.weightL L Fin.elim0 Fin.elim0 u = (((2 * γ : ℤ) : ℚ) : WithTop ℚ)

theorem rem44RayContraction : Rem44RayContraction := by
  refine ⟨⟨positiveRV_qf _, fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF⟩,
    ⟨positiveRV_qf _, (BoundedFormula.IsAtomic.equal _ _).isQF,
      fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF⟩,
    fun _ _ ϖ hM => ⟨rayCode_family ϖ hM, rayRV_family ϖ⟩,
    fun _ _ ϖ _ => ⟨fun x u _ _ => rayRV_lift_dom_iff ϖ x u,
      fun x t j _ _ => rayRV_lift_form_iff ϖ x t j⟩,
    ?_, ⟨rfl, rfl, rfl, rfl, rayUnifTerm_valid⟩, fun L => ?_⟩
  · intro M _ _ hc _ G _ _ hv ϖ hM S hϖ
    have hsorted : IsSorted (noParams : Fin 0 ⊕ Fin 0 → M) :=
      ⟨fun i => i.elim0, fun i => i.elim0⟩
    have hmemS : ∀ i : Fin 0 ⊕ Fin 0, (noParams : Fin 0 ⊕ Fin 0 → M) i ∈ S.base :=
      fun i => i.elim (fun j => j.elim0) (fun j => j.elim0)
    have htop : Holds ϖ (⊤ : LRVpt.Formula (Fin 0 ⊕ Fin 0)) noParams :=
      Formula.realize_top.mpr trivial
    refine ⟨rayCode.exists_realizesIn hc S ϖ hϖ ⊤ (rayCode_family ϖ hM) noParams hsorted hmemS htop,
      ?_, fun A B hA hB => rayCode_iso_rayRV_lift hc hv ϖ S A B hA hB⟩
    obtain ⟨U, hU⟩ :=
      rayRV.exists_realizesIn hc S ϖ hϖ ⊤ (rayRV_family ϖ) noParams hsorted hmemS htop
    exact ⟨U, hU, rayRV_lift_realizes_objectLift hc S.toGammaGroundContext.base ϖ U hU⟩
  · have hev := (rayRV_ev L).trans ((rayCode_vol L).trans (integral_ray L)).symm
    have hlhs : unifLHS rayCode Fin.elim0 L Fin.elim0 Fin.elim0 =
        rayUnifTerm.valueL L Fin.elim0 Fin.elim0 :=
      (unifLHS_rayCode L).trans ((rayCode_vol L).trans ((integral_ray L).trans
        (rayUnifTerm_valueL L).symm))
    exact ⟨rayCode_vol L, hev, rayRV_ev L,
      (volL_lift rayRV L Fin.elim0 Fin.elim0 (rayRV_mapsInto L)).trans hev,
      rayUnifTerm_deltaL L, rayUnifTerm_expo L, hlhs,
      card_rvShell L, rayRV_weight L, rayRV_weight_two_mul L⟩

open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section4.GammaOrderLogic DiamondIntegral.Section4.RVMeasuredCharts
open DiamondIntegral.Section5.PuiseuxOriginal (PuiseuxAmbient)
open DiamondIntegral.Section8.Remark87 (X secondKind)
open DiamondIntegral.Section8.PuiseuxValues (uniformizerValue uniformizerValue_definable)
open DiamondIntegral.Section4.FiniteTupleBlocks

/-- The positive valuation ray underlying the object with weight `u ↦ u²`. -/
def rayX (P : PuiseuxAmbient) : Set (Fin 1 → P.N) :=
  {x | NonzeroRV (x 0) ∧ 1 < codeValue (x 0)}

set_option linter.unusedVariables false in
/-- **Remark 4.4 (3).** “Without the volume form this is the object
`(RV^{∘∘}, u ↦ u²)`, which is of the kind that is not in the image of the map
of [HK, Proposition 10.10(2)].”

Over the Laurent base, the cover formulation rules out a weight-preserving bijection
with definable inverse to a set covered by

* a part with finite weight range, and
* finitely many products whose first factors are finite and whose weight is the
  value of the last coordinate. -/
def Rem44RayNotImage : Prop :=
  ∀ (P : PuiseuxAmbient) {n b : ℕ}
    (Y : Set (Fin (n + 1) → P.N))
    (hY : DefinableOverBase (laurentBase P).toGammaGroundContext.base
      (fun _ : Fin (n + 1) => .rv) Y)
    (wY : (Fin (n + 1) → P.N) → Γ P.N) (Y₁ : Set (Fin (n + 1) → P.N))
    (weights : Finset (Γ P.N)) (hY₁ : ∀ y ∈ Y₁, wY y ∈ weights)
    (W : Fin b → Set (Fin n → P.N)) (hW : ∀ j, (W j).Finite)
    (hWd : ∀ j, DefinableOverBase (laurentBase P).toGammaGroundContext.base
      (fun _ : Fin n => .rv) (W j))
    (Δ : Fin b → Set (Γ P.N))
    (hΔ : ∀ j, GammaDefinable (laurentBase P).toGammaGroundContext.base
      {z : Fin 1 → Γ P.N | z 0 ∈ Δ j})
    (hcover : Y ⊆ Y₁ ∪ ⋃ j, secondKind P (W j) (Δ j))
    (hprod : ∀ j, secondKind P (W j) (Δ j) ⊆ Y)
    (hwprod : ∀ j, ∀ y ∈ secondKind P (W j) (Δ j), wY y = codeValue (y (Fin.last n)))
    (h : (Fin 1 → P.N) → (Fin (n + 1) → P.N)) (g : (Fin (n + 1) → P.N) → (Fin 1 → P.N))
    (hg : DefinableOverBase (laurentBase P).toGammaGroundContext.base
      (fun _ : Fin (1 + (n + 1)) => .rv) (graphOn Y g))
    (hhY : ∀ x ∈ rayX P, h x ∈ Y) (hhg : ∀ y ∈ Y, h (g y) = y)
    (hgX : ∀ y ∈ Y, g y ∈ rayX P)
    (hw : ∀ x ∈ rayX P, wY (h x) = codeValue (x 0) ^ 2), False

private theorem gamma_interval {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (B : Base (M := M)) (a : Γ M) (ha : GammaDefinableClosureAtBase B a) :
    GammaDefinable B {z : Fin 1 → Γ M | 1 < z 0 ∧ z 0 < a} := by
  let A : Bool → Set (Γ M) := fun i => if i then {a} else {1}
  have hA (i : Bool) : GammaDefinableOverBase B (A i) := by
    cases i
    · exact DiamondIntegral.Section4.GammaGroupNames.one_definable_base B
    · exact ha
  convert formula_definable_base B A hA
    (.and (.ex (.and (.unary false 0) (.lt 0 1))) (.ex (.and (.unary true 0) (.lt 1 0)))) using 1
  ext z
  change (1 < z 0 ∧ z 0 < a) ↔
    (∃ x, x ∈ A false ∧ x < z 0) ∧ (∃ x, x ∈ A true ∧ z 0 < x)
  simp [A]

theorem rem44RayNotImage : Rem44RayNotImage := by
  intro P n b Y hY wY Y₁ weights hY₁ W hW hWd Δ hΔ hcover hprod hwprod h g hg hhY hhg hgX hw
  let B := (laurentBase P).toGammaGroundContext.base
  let π := uniformizerValue P
  have hπ : GammaDefinableClosureAtBase B π := by
    apply (uniformizerValue_definable P).mono _ (Set.empty_subset _)
    change (P.G.real : Set P.N) ⊆ ((laurentBase P).base : Set P.N)
    rw [laurentBase_base P]
  have hπ₂ : GammaDefinableClosureAtBase B (π ^ 2) := by
    rw [pow_two]
    exact DiamondIntegral.Section4.GammaGroupNames.mul_definable_base B π π hπ hπ
  have hX : DefinableOverBase B (fun _ : Fin 1 => .rv) (X P) := by
    have hd := gamma_interval B π hπ
    unfold GammaDefinable at hd
    convert hd using 1
    ext x
    change (NonzeroRV (x 0) ∧ 1 < codeValue (x 0) ∧ codeValue (x 0) < π) ↔
      Proper x ∧ 1 < codeValue (x 0) ∧ codeValue (x 0) < π
    exact and_congr ⟨fun hx i => by
      rw [Fin.eq_zero i]
      exact hx, fun hx => hx 0⟩ Iff.rfl
  let Y' : Set (Fin (n + 1) → P.N) := {y ∈ Y | g y ∈ X P}
  let Δ' (j : Fin b) : Set (Γ P.N) := Δ j ∩ Set.Ioo 1 (π ^ 2)
  have hg' : DefinableOverBase B (fun _ : Fin (1 + (n + 1)) => .rv) (graphOn Y' g) := by
    have hd := hg.inter (hX.preimage_real (fun _ : Fin (1 + (n + 1)) => .rv)
      (tailIndex 1 (n + 1)))
    convert hd using 1
    ext z
    change ((z ∘ headIndex 1 (n + 1) ∈ Y ∧ g (z ∘ headIndex 1 (n + 1)) ∈ X P) ∧
        g (z ∘ headIndex 1 (n + 1)) = z ∘ tailIndex 1 (n + 1)) ↔
      (z ∈ graphOn Y g) ∧ z ∘ tailIndex 1 (n + 1) ∈ X P ∧
        z ∈ sortedUniverse (fun _ => .rv)
    have hz : z ∈ graphOn Y g → z ∈ sortedUniverse (fun _ => .rv) := hg.proper z
    simp only [graphOn, Set.mem_ofPred_eq] at hz ⊢
    aesop
  have hY' : DefinableOverBase B (fun _ : Fin (n + 1) => .rv) Y' := by
    have hd : DefinableOverBase B (fun _ : Fin (n + 1) => .rv)
        ((fun z => z ∘ headIndex 1 (n + 1)) '' graphOn Y' g) :=
      hg'.image_real (headIndex 1 (n + 1))
    convert hd using 1
    apply Set.ext
    intro y
    constructor
    · intro hy
      refine ⟨join 1 (n + 1) y (g y), ?_, ?_⟩
      · change _ ∈ Y' ∧ g (_ ∘ headIndex 1 (n + 1)) = _ ∘ tailIndex 1 (n + 1)
        simpa only [Function.comp_def, join_head, join_tail, and_true] using hy
      · funext i
        exact join_head 1 (n + 1) y (g y) i
    · rintro ⟨z, hz, rfl⟩
      exact hz.1
  have hΔ' (j : Fin b) : GammaDefinable B {z : Fin 1 → Γ P.N | z 0 ∈ Δ' j} :=
    DiamondIntegral.Section4.GammaRelationLogic.inter_definable_base B _ _ (hΔ j)
      (gamma_interval B (π ^ 2) hπ₂)
  have hsquare : StrictMono (fun a : Γ P.N => a ^ 2) := pow_left_strictMono (by decide)
  have hweight (y : Fin (n + 1) → P.N) (hy : y ∈ Y) :
      wY y = codeValue (g y 0) ^ 2 :=
    (congrArg wY (hhg y hy)).symm.trans (hw (g y) (hgX y hy))
  have hcover' : Y' ⊆ Y₁ ∩ Y' ∪ ⋃ j, secondKind P (W j) (Δ' j) := by
    intro y hy
    rcases hcover hy.1 with h₁ | h₂
    · exact Or.inl ⟨h₁, hy⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h₂
      have he := (hwprod j y hj).symm.trans (hweight y hy.1)
      have hlo : 1 < codeValue (y (Fin.last n)) := by
        simpa only [one_pow, ← he] using hsquare hy.2.2.1
      have hhi : codeValue (y (Fin.last n)) < π ^ 2 := by
        rw [he]
        exact hsquare hy.2.2.2
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, hj.1, hj.2.1, hj.2.2, hlo, hhi⟩)
  have hold (j : Fin b) {y : Fin (n + 1) → P.N} (hy : y ∈ secondKind P (W j) (Δ' j)) :
      y ∈ secondKind P (W j) (Δ j) := ⟨hy.1, hy.2.1, hy.2.2.1⟩
  have hprod' (j : Fin b) : secondKind P (W j) (Δ' j) ⊆ Y' := by
    intro y hy
    have hyY := hprod j (hold j hy)
    have he := (hweight y hyY).symm.trans (hwprod j y (hold j hy))
    refine ⟨hyY, (hgX y hyY).1, hsquare.lt_iff_lt.mp ?_, hsquare.lt_iff_lt.mp ?_⟩
    · change (1 : Γ P.N) ^ 2 < codeValue (g y 0) ^ 2
      simpa only [one_pow, he] using hy.2.2.2.1
    · change codeValue (g y 0) ^ 2 < π ^ 2
      simpa only [he] using hy.2.2.2.2
  have hhY' (x : Fin 1 → P.N) (hx : x ∈ X P) : h x ∈ Y' := by
    have hx' : x ∈ rayX P := ⟨hx.1, hx.2.1⟩
    have hy := hhY x hx'
    have he := hsquare.injective ((hweight (h x) hy).symm.trans (hw x hx'))
    exact ⟨hy, (hgX (h x) hy).1, by rw [he]; exact hx.2.1, by rw [he]; exact hx.2.2⟩
  exact remark_2_12_not_surjective_laurent P Y' hY' wY (Y₁ ∩ Y') weights
    (fun y hy => hY₁ y hy.1) W hW hWd Δ' hΔ' hcover' hprod'
    (fun j y hy => hwprod j y (hold j hy)) h g hg' hhY'
    (fun y hy => hhg y hy.1) (fun y hy => hy.2) (fun x hx => hw x ⟨hx.1, hx.2.1⟩)

end SpecializingHK.PaperII.Section4
