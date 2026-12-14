import SpecializingHK.PaperII.Section6.EPoly
import SpecializingHK.PaperII.Section6.ValuesE

/-!
# Paper II, Section 6: Corollary 4.6 and Remark 4.7 (3) over `𝕊_{E,ϖ}`

Section 4's `corollary_4_6_family` at `B = {y | P(y) = 0}`, with the polynomials over `E`
written over `ℤ[ϑ]` after clearing a denominator `d` (`abs(d)_L = 1` for `p_L > |d|`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal ValuativeRel
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer

namespace SpecializingHK.PaperII.Section6

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section6

open SpecializingHK.PaperII.Section4 (DenefTerm VrvConstFibres VrvConstL absL denefEval
  denefIntegral denefPoles denefTermL fibreRVL monoT polyAt qPowNeg)

/-! ## Evaluation at the root -/

/-- The numerator with the root as its first coordinate. -/
private def rootNumerator {D : PrimitivePolynomial} {k : ℕ}
    (F : EPoly D (Fin k)) : MvPolynomial (Fin (1 + k)) ℤ :=
  MvPolynomial.rename (Option.elim' (Fin.castAdd k (0 : Fin 1)) (Fin.natAdd 1)) F.G

private theorem evalAt_eq_rootNumerator_div {D : PrimitivePolynomial} {k : ℕ}
    (F : EPoly D (Fin k)) (L : PointedLocalField) (θ : L.carrier) (x : Fin k → L.carrier) :
    F.evalAt θ x = polyAt L (rootNumerator F) ![θ] x / (F.d : L.carrier) := by
  have hassign : Fin.append ![θ] x ∘ Option.elim' (Fin.castAdd k (0 : Fin 1)) (Fin.natAdd 1) =
      Option.elim' θ x := by
    funext i
    cases i with
    | none =>
      change Fin.append ![θ] x (Fin.castAdd k (0 : Fin 1)) = θ
      simp only [Fin.append_left, Matrix.cons_val_zero]
    | some i =>
      change Fin.append ![θ] x (Fin.natAdd 1 i) = x i
      exact Fin.append_right _ _ _
  rw [EPoly.evalAt, polyAt, rootNumerator, MvPolynomial.aeval_rename, hassign]

private theorem denefIntegralE_eq_denefIntegral {D : PrimitivePolynomial} {k l : ℕ}
    (T : RootedLocalField D.P) (F : Fin l → EPoly D (Fin k))
    (hp : ∀ j, (F j).d.natAbs < T.toPointedLocalField.p) (s : Fin l → ℝ) :
    denefIntegralE T F s =
      denefIntegral T.toPointedLocalField (fun j => rootNumerator (F j)) ![T.theta] s := by
  let L := T.toPointedLocalField
  have habs (x : Fin k → L.carrier) (j : Fin l) :
      absL L ((F j).evalAt T.theta x) = absL L (polyAt L (rootNumerator (F j)) ![T.theta] x) := by
    rw [evalAt_eq_rootNumerator_div (F j) L T.theta x,
      absL_div_of_absL_eq_one L _ _ (intCast_unit_of_natAbs_lt _ (F j).d_ne_zero L (hp j)).2.1]
  dsimp only [L] at habs
  simp only [denefIntegralE, denefIntegral, habs]

/-! ## Real values of the Denef expressions -/

private noncomputable def rvOrderFibreEquiv_local (L : PointedLocalField) (j : ℤ) :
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
  refine (RVKernelResidue.equiv (vL L.carrier)).symm.toEquiv.trans (e₀.trans ?_)
  refine (Equiv.mulLeft r).subtypeEquiv fun s => ?_
  change vrvZ L.carrier s = 0 ↔ vrvZ L.carrier (r * s) = j
  rw [vrvZ_mul, hr]
  omega

private theorem finite_fibreRVL_of_vrvConstL {p m : ℕ}
    {V : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin m))}
    {L : PointedLocalField} {b : Fin p → L.carrier} (hV : VrvConstL V L b) :
    (fibreRVL V L b).Finite := by
  by_cases hne : (fibreRVL V L b).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hu₀_some : ∀ j : Fin m, ∃ t : RVLUnit L.carrier, u₀ j = some t := fun j =>
      Option.ne_none_iff_exists'.mp (hV.1 u₀ hu₀ j)
    choose t₀ ht₀ using hu₀_some
    let box : Set (Fin m → L.RV) :=
      Set.univ.pi fun j =>
        (some : RVLUnit L.carrier → L.RV) '' {s | vrvZ L.carrier s = vrvZ L.carrier (t₀ j)}
    have hsub : fibreRVL V L b ⊆ box := by
      intro u hu j _
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (hV.1 u hu j)
      refine ⟨s, ?_, hs.symm⟩
      have hv := hV.2 u hu u₀ hu₀ j
      rw [hs, ht₀ j] at hv
      exact WithTop.coe_eq_coe.mp hv
    have hfin_box : box.Finite := by
      refine Set.Finite.pi fun j => Set.Finite.image some ?_
      have hfin : Finite {s : RVLUnit L.carrier // vrvZ L.carrier s = vrvZ L.carrier (t₀ j)} :=
        Finite.of_equiv _ (rvOrderFibreEquiv_local L (vrvZ L.carrier (t₀ j)))
      exact Set.finite_coe_iff.mp hfin
    exact hfin_box.subset hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

private theorem monoT_qPowNeg_eq_rpow (L : PointedLocalField) {l : ℕ}
    (s : Fin l → ℝ) (β : Fin l → ℕ) :
    monoT (qPowNeg L s) β = (L.q : ℝ) ^ (-(∑ j : Fin l, s j * (β j : ℝ))) := by
  have hq_pos : (0 : ℝ) < (L.q : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  unfold monoT qPowNeg
  have hterm (j : Fin l) : ((L.q : ℝ) ^ (-s j)) ^ β j = (L.q : ℝ) ^ (-(s j * (β j : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    ring_nf
  simp_rw [hterm]
  rw [← Real.rpow_sum_of_pos hq_pos, ← Finset.sum_neg_distrib]

private theorem denefTerm_factor_pos (L : PointedLocalField) {l : ℕ}
    (a : ℕ+) (β : Fin l → ℕ) (s : Fin l → ℝ) (hs : ∀ j, 0 ≤ s j) :
    (L.q : ℝ) ^ (-((a : ℕ) : ℤ)) * monoT (qPowNeg L s) β < 1 ∧
      0 < (L.q : ℝ) ^ (-((a : ℕ) : ℤ)) * monoT (qPowNeg L s) β := by
  have hq1 : (1 : ℝ) < (L.q : ℝ) := Nat.one_lt_cast.mpr (one_lt_q L.carrier)
  have hq0 : (0 : ℝ) < (L.q : ℝ) := zero_lt_one.trans hq1
  have hrew : (L.q : ℝ) ^ (-((a : ℕ) : ℤ)) * monoT (qPowNeg L s) β =
      (L.q : ℝ) ^ (-((a : ℕ) : ℝ) - ∑ j : Fin l, s j * (β j : ℝ)) := by
    rw [monoT_qPowNeg_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_add hq0]
    congr 1
    push_cast
    ring
  rw [hrew]
  refine ⟨Real.rpow_lt_one_of_one_lt_of_neg hq1 ?_, Real.rpow_pos_of_pos hq0 _⟩
  have ha1 : (1 : ℝ) ≤ (a : ℕ) := by exact_mod_cast a.pos
  have hsum : (0 : ℝ) ≤ ∑ j : Fin l, s j * (β j : ℝ) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hs j) (Nat.cast_nonneg _)
  linarith

private theorem denefTerm_eval_nonneg (L : PointedLocalField) {l : ℕ} (τ : DenefTerm l)
    (s : Fin l → ℝ) (hs : ∀ j, 0 ≤ s j) :
    0 ≤ τ.eval L.q (qPowNeg L s) := by
  have hq0 : (0 : ℝ) < (L.q : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  unfold DenefTerm.eval
  refine mul_nonneg (mul_nonneg (zpow_nonneg hq0.le _) ?_) ?_
  · rw [monoT_qPowNeg_eq_rpow]
    exact (Real.rpow_pos_of_pos hq0 _).le
  · refine Finset.prod_nonneg fun ν _ => ?_
    have hlt := (denefTerm_factor_pos L (τ.a ν) (τ.β ν) s hs).1
    exact inv_nonneg.mpr (sub_nonneg.mpr hlt.le)

private theorem denefEval_nonneg (L : PointedLocalField) {l : ℕ} (R : List (DenefTerm l))
    (s : Fin l → ℝ) (hs : ∀ j, 0 ≤ s j) : 0 ≤ denefEval R L.q (qPowNeg L s) := by
  unfold denefEval
  exact List.sum_nonneg fun x hx => by
    obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hx
    exact denefTerm_eval_nonneg L τ s hs

private def monoPoly {l : ℕ} (β : Fin l → ℕ) : MvPolynomial (Fin l) ℚ :=
  ∏ j : Fin l, MvPolynomial.X j ^ β j

private theorem aeval_monoPoly {l : ℕ} (T : Fin l → ℝ) (β : Fin l → ℕ) :
    MvPolynomial.aeval T (monoPoly β) = monoT T β := by
  simp [monoPoly, monoT]

private theorem exists_ratFunc_denefTerm (L : PointedLocalField) {l : ℕ} (τ : DenefTerm l) :
    ∃ P Q : MvPolynomial (Fin l) ℚ, ∀ s : Fin l → ℝ, (∀ j, 0 < s j) →
      MvPolynomial.aeval (qPowNeg L s) Q ≠ 0 ∧
      τ.eval L.q (qPowNeg L s) =
        MvPolynomial.aeval (qPowNeg L s) P / MvPolynomial.aeval (qPowNeg L s) Q := by
  let qQ : ℚ := (L.q : ℚ)
  let P : MvPolynomial (Fin l) ℚ := MvPolynomial.C (qQ ^ τ.a0) * monoPoly τ.β0
  let Q : MvPolynomial (Fin l) ℚ :=
    ∏ ν : Fin τ.d, (1 - MvPolynomial.C (qQ ^ (-((τ.a ν : ℕ) : ℤ))) * monoPoly (τ.β ν))
  refine ⟨P, Q, fun s hs => ?_⟩
  have hcast_zpow (m : ℤ) : algebraMap ℚ ℝ (qQ ^ m) = (L.q : ℝ) ^ m := by
    rw [map_zpow₀]
    simp [qQ]
  have hQ_eval : MvPolynomial.aeval (qPowNeg L s) Q =
      ∏ ν : Fin τ.d, (1 - (L.q : ℝ) ^ (-((τ.a ν : ℕ) : ℤ)) * monoT (qPowNeg L s) (τ.β ν)) := by
    simp only [Q, map_prod, map_sub, map_one, map_mul, MvPolynomial.aeval_C, aeval_monoPoly,
      hcast_zpow]
  have hQ_ne : MvPolynomial.aeval (qPowNeg L s) Q ≠ 0 := by
    rw [hQ_eval]
    refine Finset.prod_ne_zero_iff.mpr fun ν _ => ?_
    have hlt := (denefTerm_factor_pos L (τ.a ν) (τ.β ν) s fun j => (hs j).le).1
    linarith
  refine ⟨hQ_ne, ?_⟩
  have hP_eval : MvPolynomial.aeval (qPowNeg L s) P =
      (L.q : ℝ) ^ τ.a0 * monoT (qPowNeg L s) τ.β0 := by
    simp only [P, map_mul, MvPolynomial.aeval_C, aeval_monoPoly, hcast_zpow]
  rw [hP_eval, hQ_eval, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  rfl

private theorem exists_ratFunc_denefEval (L : PointedLocalField) {l : ℕ} (R : List (DenefTerm l)) :
    ∃ P Q : MvPolynomial (Fin l) ℚ, ∀ s : Fin l → ℝ, (∀ j, 0 < s j) →
      MvPolynomial.aeval (qPowNeg L s) Q ≠ 0 ∧
      denefEval R L.q (qPowNeg L s) =
        MvPolynomial.aeval (qPowNeg L s) P / MvPolynomial.aeval (qPowNeg L s) Q := by
  induction R with
  | nil =>
    refine ⟨0, 1, fun s _ => ?_⟩
    simp [denefEval]
  | cons τ R ih =>
    obtain ⟨P₁, Q₁, h1⟩ := exists_ratFunc_denefTerm L τ
    obtain ⟨P₂, Q₂, h2⟩ := ih
    refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, fun s hs => ?_⟩
    obtain ⟨hQ₁, he1⟩ := h1 s hs
    obtain ⟨hQ₂, he2⟩ := h2 s hs
    have hQ : MvPolynomial.aeval (qPowNeg L s) (Q₁ * Q₂) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hQ₁ hQ₂
    refine ⟨hQ, ?_⟩
    simp only [denefEval, List.map_cons, List.sum_cons]
    change τ.eval L.q (qPowNeg L s) + denefEval R L.q (qPowNeg L s) = _
    rw [he1, he2, map_add, map_mul, map_mul, map_mul]
    field_simp [hQ₁, hQ₂]

private theorem exists_ratFunc_finset_sum (L : PointedLocalField) {l r : ℕ}
    (c : Fin r → ℚ) (R : Fin r → List (DenefTerm l)) :
    ∃ P Q : MvPolynomial (Fin l) ℚ, ∀ s : Fin l → ℝ, (∀ j, 0 < s j) →
      MvPolynomial.aeval (qPowNeg L s) Q ≠ 0 ∧
      (∑ i : Fin r, (c i : ℝ) * denefEval (R i) L.q (qPowNeg L s)) =
        MvPolynomial.aeval (qPowNeg L s) P / MvPolynomial.aeval (qPowNeg L s) Q := by
  induction r with
  | zero =>
    refine ⟨0, 1, fun s _ => ?_⟩
    simp
  | succ r ih =>
    obtain ⟨P₀, Q₀, h0⟩ := exists_ratFunc_denefEval L (R 0)
    obtain ⟨P₁, Q₁, h1⟩ := ih (c ∘ Fin.succ) (R ∘ Fin.succ)
    refine ⟨MvPolynomial.C (c 0) * P₀ * Q₁ + P₁ * Q₀, Q₀ * Q₁, fun s hs => ?_⟩
    obtain ⟨hQ₀, he0⟩ := h0 s hs
    obtain ⟨hQ₁, he1⟩ := h1 s hs
    have hQ : MvPolynomial.aeval (qPowNeg L s) (Q₀ * Q₁) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hQ₀ hQ₁
    refine ⟨hQ, ?_⟩
    rw [Fin.sum_univ_succ, he0]
    change (c 0 : ℝ) * _ +
        (∑ i : Fin r, ((c ∘ Fin.succ) i : ℝ) * denefEval ((R ∘ Fin.succ) i) L.q (qPowNeg L s)) = _
    rw [he1, map_add, map_mul, map_mul, map_mul, map_mul, MvPolynomial.aeval_C]
    have hcast : algebraMap ℚ ℝ (c 0) = (c 0 : ℝ) := rfl
    rw [hcast]
    field_simp [hQ₀, hQ₁]

/-! ## Corollary 4.6 -/

private theorem holds_relabel_local {K α β : Type} [LRV.Structure K] (ϖ : K)
    (φ : LRVpt.Formula α) (g : α → β) (s : β → K) :
    Holds ϖ (φ.relabel g) s ↔ Holds ϖ φ (s ∘ g) :=
  Formula.realize_relabel (M := Section2.Pointed K ϖ)

private theorem holds_inf_local {K α : Type} [LRV.Structure K] (ϖ : K)
    (φ ψ : LRVpt.Formula α) (s : α → K) :
    Holds ϖ (φ ⊓ ψ) s ↔ Holds ϖ φ s ∧ Holds ϖ ψ s :=
  Formula.realize_inf (M := Section2.Pointed K ϖ)

/-- **Corollary 4.6 over `𝕊_{E,ϖ}`** (Remark 6.1 (3)). -/
theorem cor46E (D : PrimitivePolynomial) : Cor46E D := by
  intro k l F _
  let C : LRVpt.Formula (Params (0 + 1) 0) := ⊤
  let B := familyBaseE D.P C
  let G : Fin l → MvPolynomial (Fin (1 + k)) ℤ := fun j => rootNumerator (F j)
  obtain ⟨N, r, β, m, V₀, ℓ, R, hβ_qf, hV₀_qf, hV₀_fib, hL⟩ :=
    corollary_4_6_family (p := 1) (k := k) B G (familyBaseE_isQF D.P BoundedFormula.IsQF.top)
      (valuesInZPi_root D) (integralParams_root D)
  let M := Finset.univ.sup fun j : Fin l => (F j).d.natAbs
  let V : (i : Fin r) → LRVpt.Formula ((Fin 1 ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin (m i))) :=
    fun i => V₀ i ⊓ (β i).relabel Sum.inl
  have hV_qf : ∀ i, (V i).IsQF := fun i =>
    (hV₀_qf i).inf (isQF_relabel (hβ_qf i) Sum.inl)
  have hV_fib : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ i, VrvConstFibres ϖ B (V i) := by
    intro K _ ϖ hK i b hb
    obtain ⟨hpoint, hconst⟩ := hV₀_fib K ϖ hK i b hb
    constructor
    · intro u hu hVu
      exact hpoint u hu ((holds_inf_local ϖ _ _ _).mp hVu).1
    · intro u u' hu hu' hVu hVu'
      exact hconst u u' hu hu' ((holds_inf_local ϖ _ _ _).mp hVu).1
        ((holds_inf_local ϖ _ _ _).mp hVu').1
  refine ⟨max N M, r, m, V, ℓ, R, hV_qf, hV_fib, ?_⟩
  intro T hp hπ
  let L := T.toPointedLocalField
  let b : Fin 1 → L.carrier := ![T.theta]
  have hb : L.HoldsAt B b Fin.elim0 := by
    have hcons : (Fin.cons T.theta Fin.elim0 : Fin 1 → L.carrier) = b := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    rw [← hcons]
    exact (holdsAt_familyBaseE_iff L D.P C T.theta Fin.elim0 Fin.elim0).mpr
      ⟨T.root_eq, Formula.realize_top.mpr trivial⟩
  have hden (j : Fin l) : (F j).d.natAbs < L.p :=
    (Finset.le_sup (f := fun i : Fin l => (F i).d.natAbs) (Finset.mem_univ j)).trans_lt
      ((le_max_right N M).trans_lt hp)
  obtain ⟨hV₀_const, hsum₀⟩ := hL L ((le_max_left N M).trans_lt hp) hπ b hb
  have hfibre (i : Fin r) (u : Fin (m i) → L.RV) :
      u ∈ fibreRVL (V i) L b ↔ u ∈ fibreRVL (V₀ i) L b ∧ L.HoldsAt (β i) b Fin.elim0 := by
    simp only [fibreRVL, PointedLocalField.HoldsAt₂, Set.mem_ofPred_eq, V,
      holds_inf_local, holds_relabel_local]
    rfl
  have hV_const : ∀ i, VrvConstL (V i) L b := by
    intro i
    obtain ⟨hpoint, hconst⟩ := hV₀_const i
    constructor
    · intro u hu
      exact hpoint u ((hfibre i u).mp hu).1
    · intro u hu u' hu'
      exact hconst u ((hfibre i u).mp hu).1 u' ((hfibre i u').mp hu').1
  have hsum : ∀ s : Fin l → ℝ, (∀ j, 0 < s j) →
      denefIntegralE T F s = ∑ i : Fin r, denefTermL L (V i) (ℓ i) (R i) b s := by
    intro s hs
    have hint : denefIntegralE T F s = denefIntegral L G b s :=
      denefIntegralE_eq_denefIntegral T F hden s
    rw [hint, hsum₀ s hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : L.HoldsAt (β i) b Fin.elim0
    · have heq : fibreRVL (V i) L b = fibreRVL (V₀ i) L b :=
        Set.ext fun u => (hfibre i u).trans (and_iff_left hi)
      simp only [ite_eq_left hi, denefTermL, heq]
    · have hempty : fibreRVL (V i) L b = ∅ := by
        ext u
        simp [hfibre i u, hi]
      simp [ite_eq_right hi, denefTermL, hempty]
  refine ⟨hV_const, hsum, ?_⟩
  let c : Fin r → ℚ := fun i =>
    ((fibreRVL (V i) L b).ncard : ℚ) * ((L.q - 1 : ℕ) : ℚ) ^ (ℓ i)
  obtain ⟨P, Q, hPQ⟩ := exists_ratFunc_finset_sum L c R
  refine ⟨P, Q, fun s hs => ?_⟩
  obtain ⟨hQ_ne, hPQ_eq⟩ := hPQ s hs
  have hterm_ofReal (i : Fin r) :
      denefTermL L (V i) (ℓ i) (R i) b s =
        ENNReal.ofReal ((c i : ℝ) * denefEval (R i) L.q (qPowNeg L s)) := by
    have hfin : (fibreRVL (V i) L b).Finite := finite_fibreRVL_of_vrvConstL (hV_const i)
    have henc : ((fibreRVL (V i) L b).encard : ℝ≥0∞) =
        ENNReal.ofReal ((fibreRVL (V i) L b).ncard : ℝ) := by
      rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    have hqsub : ((L.q : ℝ≥0∞) - 1) ^ (ℓ i) =
        ENNReal.ofReal (((L.q - 1 : ℕ) : ℝ) ^ (ℓ i)) := by
      have hq1 : 1 ≤ L.q := (one_lt_q L.carrier).le
      have h1 : (L.q : ℝ≥0∞) - 1 = ENNReal.ofReal ((L.q - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hq1, Nat.cast_one, ENNReal.ofReal_sub _ zero_le_one,
          ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      rw [h1, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    have hnn1 : 0 ≤ ((fibreRVL (V i) L b).ncard : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ ((L.q - 1 : ℕ) : ℝ) ^ (ℓ i) := pow_nonneg (Nat.cast_nonneg _) _
    have hc_real : (c i : ℝ) =
        ((fibreRVL (V i) L b).ncard : ℝ) * ((L.q - 1 : ℕ) : ℝ) ^ (ℓ i) := by
      simp [c]
    unfold denefTermL
    rw [henc, hqsub, ← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (mul_nonneg hnn1 hnn2),
      hc_real]
  have hterm_nonneg (i : Fin r) :
      0 ≤ (c i : ℝ) * denefEval (R i) L.q (qPowNeg L s) := by
    refine mul_nonneg ?_ (denefEval_nonneg L (R i) s fun j => (hs j).le)
    simp only [c, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hint_ofReal :
      denefIntegralE T F s =
        ENNReal.ofReal (∑ i : Fin r, (c i : ℝ) * denefEval (R i) L.q (qPowNeg L s)) := by
    rw [hsum s hs]
    simp_rw [hterm_ofReal]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hterm_nonneg i]
  refine ⟨hQ_ne, ?_, ?_⟩
  · rw [hint_ofReal]
    exact ENNReal.ofReal_ne_top
  · rw [hint_ofReal, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hterm_nonneg i), hPQ_eq]

/-! ## Finiteness of the set of candidate poles -/

private theorem finite_denefPoles (R : List (DenefTerm 1)) : (denefPoles R).Finite := by
  induction R with
  | nil =>
    have hnil : denefPoles [] = ∅ := by
      ext x
      simp [denefPoles]
    rw [hnil]
    exact Set.finite_empty
  | cons τ R ih =>
    have hsub : denefPoles (τ :: R) ⊆
        Set.range (fun ν : Fin τ.d => -((τ.a ν : ℕ) : ℝ) / (τ.β ν 0 : ℝ)) ∪ denefPoles R := by
      rintro x ⟨τ', hτ', ν, hβ, rfl⟩
      rcases List.mem_cons.mp hτ' with rfl | hmem
      · exact Or.inl ⟨ν, rfl⟩
      · exact Or.inr ⟨τ', hmem, ν, hβ, rfl⟩
    exact ((Set.finite_range _).union ih).subset hsub

/-! ## Complex meromorphic extension of a `DenefTerm 1` -/

/-- The denominator factor `1 - q^{-a - s β}` as a function of `s ∈ ℂ`. -/
private def denefFactorC (q : ℝ) (a : ℕ+) (β : ℕ) (s : ℂ) : ℂ :=
  1 - Complex.exp ((-((a : ℕ) : ℂ) - s * (β : ℂ)) * (Real.log q : ℂ))

/-- The complex extension `q^{a₀ - s β₀} ∏_ν (1 - q^{-a_ν - s β_ν})⁻¹` of a `DenefTerm 1`. -/
private def denefTermC (q : ℝ) (τ : DenefTerm 1) (s : ℂ) : ℂ :=
  Complex.exp (((τ.a0 : ℂ) - s * (τ.β0 0 : ℂ)) * (Real.log q : ℂ)) *
    ∏ ν : Fin τ.d, (denefFactorC q (τ.a ν) (τ.β ν 0) s)⁻¹

/-- The complex extension of `denefEval R` for `l = 1`. -/
private def denefEvalC (q : ℝ) (R : List (DenefTerm 1)) (s : ℂ) : ℂ :=
  (R.map fun τ => denefTermC q τ s).sum

private lemma analyticAt_denefHead (q : ℝ) (a0 : ℤ) (β0 : ℕ) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => Complex.exp (((a0 : ℂ) - z * (β0 : ℂ)) * (Real.log q : ℂ))) s :=
  (((analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).mul analyticAt_const)).cexp

private lemma analyticAt_denefFactorC (q : ℝ) (a : ℕ+) (β : ℕ) (s : ℂ) :
    AnalyticAt ℂ (denefFactorC q a β) s := by
  unfold denefFactorC
  exact analyticAt_const.sub
    (((analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).mul analyticAt_const).cexp)

private lemma denefFactorC_ne_zero {q : ℝ} (hq : 1 < q) (a : ℕ+) (β : ℕ) {s : ℂ}
    (hs : 0 < β → s.re ≠ -((a : ℕ) : ℝ) / (β : ℝ)) :
    denefFactorC q a β s ≠ 0 := by
  intro hzero
  unfold denefFactorC at hzero
  have hexp : Complex.exp ((-((a : ℕ) : ℂ) - s * (β : ℂ)) * (Real.log q : ℂ)) = 1 :=
    (sub_eq_zero.mp hzero).symm
  have hnorm : ‖Complex.exp ((-((a : ℕ) : ℂ) - s * (β : ℂ)) * (Real.log q : ℂ))‖ = 1 := by
    rw [hexp, norm_one]
  rw [Complex.norm_exp] at hnorm
  have hre : ((-((a : ℕ) : ℂ) - s * (β : ℂ)) * (Real.log q : ℂ)).re = 0 :=
    Real.exp_injective (by simpa [Real.exp_zero] using hnorm)
  have hre' : (-((a : ℕ) : ℝ) - s.re * (β : ℝ)) * Real.log q = 0 := by
    simpa [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im] using hre
  have hlog_ne : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have hlin : -((a : ℕ) : ℝ) - s.re * (β : ℝ) = 0 :=
    (mul_eq_zero.mp hre').resolve_right hlog_ne
  rcases Nat.eq_zero_or_pos β with rfl | hβ
  · simp only [Nat.cast_zero, mul_zero, sub_zero, neg_eq_zero, Nat.cast_eq_zero] at hlin
    exact a.ne_zero hlin
  · have hβ_ne : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hβ.ne'
    have hsre : s.re = -((a : ℕ) : ℝ) / (β : ℝ) := by
      rw [eq_div_iff hβ_ne]
      linarith
    exact hs hβ hsre

private lemma meromorphicOn_denefTermC (q : ℝ) (τ : DenefTerm 1) :
    MeromorphicOn (denefTermC q τ) Set.univ := by
  intro s _
  unfold denefTermC
  refine (analyticAt_denefHead q τ.a0 (τ.β0 0) s).meromorphicAt.fun_mul ?_
  refine MeromorphicAt.fun_prod fun ν _ => ?_
  exact (analyticAt_denefFactorC q (τ.a ν) (τ.β ν 0) s).meromorphicAt.fun_inv

private lemma meromorphicOn_denefEvalC (q : ℝ) (R : List (DenefTerm 1)) :
    MeromorphicOn (denefEvalC q R) Set.univ := by
  induction R with
  | nil =>
    have hfun : denefEvalC q [] = fun _ => 0 := by
      ext s
      simp [denefEvalC]
    rw [hfun]
    exact MeromorphicOn.const (0 : ℂ)
  | cons τ R ih =>
    have hfun : denefEvalC q (τ :: R) = fun s => denefTermC q τ s + denefEvalC q R s := by
      ext s
      simp [denefEvalC]
    rw [hfun]
    exact (meromorphicOn_denefTermC q τ).fun_add ih

private lemma analyticAt_denefTermC {q : ℝ} (hq : 1 < q) (τ : DenefTerm 1) {s : ℂ}
    (hs : ∀ ν : Fin τ.d, 0 < τ.β ν 0 → s.re ≠ -((τ.a ν : ℕ) : ℝ) / (τ.β ν 0 : ℝ)) :
    AnalyticAt ℂ (denefTermC q τ) s := by
  unfold denefTermC
  refine (analyticAt_denefHead q τ.a0 (τ.β0 0) s).mul ?_
  refine Finset.analyticAt_fun_prod _ fun ν _ => ?_
  exact (analyticAt_denefFactorC q (τ.a ν) (τ.β ν 0) s).inv
    (denefFactorC_ne_zero hq (τ.a ν) (τ.β ν 0) (hs ν))

private lemma analyticAt_denefEvalC {q : ℝ} (hq : 1 < q) (R : List (DenefTerm 1)) {s : ℂ}
    (hs : s.re ∉ denefPoles R) :
    AnalyticAt ℂ (denefEvalC q R) s := by
  induction R with
  | nil =>
    have hfun : denefEvalC q [] = fun _ => 0 := by
      ext z
      simp [denefEvalC]
    rw [hfun]
    exact analyticAt_const
  | cons τ R ih =>
    have hfun : denefEvalC q (τ :: R) = fun z => denefTermC q τ z + denefEvalC q R z := by
      ext z
      simp [denefEvalC]
    rw [hfun]
    refine (analyticAt_denefTermC hq τ ?_).add (ih ?_)
    · intro ν hβ heq
      exact hs ⟨τ, List.mem_cons_self, ν, hβ, heq⟩
    · intro hmem
      rcases hmem with ⟨τ', hτ', ν, hβ, heq⟩
      exact hs ⟨τ', List.mem_cons_of_mem τ hτ', ν, hβ, heq⟩

/-! ## Agreement on real arguments -/

private lemma q_zpow_mul_monoT_eq_exp (L : PointedLocalField) (m : ℤ) (β : Fin 1 → ℕ) (s : ℝ) :
    (L.q : ℝ) ^ m * monoT (qPowNeg L (fun _ => s)) β =
      Real.exp (((m : ℝ) - s * (β 0 : ℝ)) * Real.log (L.q : ℝ)) := by
  have hq0 : (0 : ℝ) < (L.q : ℝ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  have hmono : monoT (qPowNeg L (fun _ => s)) β = ((L.q : ℝ) ^ (-s)) ^ (β 0) := by
    simp [monoT, qPowNeg]
  rw [hmono, ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le,
    Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hq0, ← Real.exp_add]
  congr 1
  ring

private lemma denefTermC_ofReal (L : PointedLocalField) (τ : DenefTerm 1) (s : ℝ) :
    denefTermC (L.q : ℝ) τ (s : ℂ) = ((τ.eval (L.q : ℝ) (qPowNeg L (fun _ => s)) : ℝ) : ℂ) := by
  unfold denefTermC denefFactorC DenefTerm.eval
  have hhead : Complex.exp (((τ.a0 : ℂ) - (s : ℂ) * (τ.β0 0 : ℂ)) * (Real.log (L.q : ℝ) : ℂ)) =
      (((L.q : ℝ) ^ τ.a0 * monoT (qPowNeg L (fun _ => s)) τ.β0 : ℝ) : ℂ) := by
    rw [q_zpow_mul_monoT_eq_exp L τ.a0 τ.β0 s, Complex.ofReal_exp]
    congr 1
    push_cast
    rfl
  have hfac (ν : Fin τ.d) :
      1 - Complex.exp ((-((τ.a ν : ℕ) : ℂ) - (s : ℂ) * (τ.β ν 0 : ℂ)) * (Real.log (L.q : ℝ) : ℂ)) =
      ((1 - (L.q : ℝ) ^ (-((τ.a ν : ℕ) : ℤ)) * monoT (qPowNeg L (fun _ => s)) (τ.β ν) : ℝ) : ℂ) := by
    rw [q_zpow_mul_monoT_eq_exp L (-((τ.a ν : ℕ) : ℤ)) (τ.β ν) s]
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
    congr 2
    push_cast
    rfl
  rw [hhead]
  simp_rw [hfac, ← Complex.ofReal_inv]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul]

private lemma denefEvalC_ofReal (L : PointedLocalField) (R : List (DenefTerm 1)) (s : ℝ) :
    denefEvalC (L.q : ℝ) R (s : ℂ) = ((denefEval R (L.q : ℝ) (qPowNeg L (fun _ => s)) : ℝ) : ℂ) := by
  induction R with
  | nil => simp [denefEvalC, denefEval]
  | cons τ R ih =>
    simp only [denefEvalC, denefEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [denefTermC_ofReal, ih, Complex.ofReal_add]

/-- **Remark 4.7 (3) over `𝕊_{E,ϖ}`.** -/
theorem rem47PolesE (D : PrimitivePolynomial) : Rem47PolesE D := by
  intro k F hF
  obtain ⟨N, r, m, V, ℓ, R, hQF, hVC, hL⟩ := cor46E D F hF
  refine ⟨N, r, m, V, ℓ, R, Set.finite_iUnion fun i => finite_denefPoles (R i), hQF, hVC, ?_⟩
  intro T hp hϖ
  obtain ⟨hVL, heq, _, _, hrat⟩ := hL T hp hϖ
  let L := T.toPointedLocalField
  refine ⟨hVL, heq, ?_⟩
  let coeff : Fin r → ℝ := fun i =>
    ((fibreRVL (V i) L ![T.theta]).encard : ℝ≥0∞).toReal * ((L.q : ℝ) - 1) ^ (ℓ i)
  refine ⟨fun s => ∑ i : Fin r, (coeff i : ℂ) * denefEvalC (L.q : ℝ) (R i) s, ?_, ?_, ?_⟩
  · refine MeromorphicOn.fun_sum fun i _ => ?_
    exact (MeromorphicOn.const (coeff i : ℂ)).fun_mul (meromorphicOn_denefEvalC (L.q : ℝ) (R i))
  · intro s hs
    have hs1 : ∀ j : Fin 1, 0 < (fun _ : Fin 1 => s) j := fun _ => hs
    have hne_top : denefIntegralE T F (fun _ => s) ≠ ⊤ := (hrat (fun _ => s) hs1).2.1
    rw [heq (fun _ => s) hs1] at hne_top ⊢
    have hterm_ne_top :
        ∀ i ∈ (Finset.univ : Finset (Fin r)),
          denefTermL L (V i) (ℓ i) (R i) ![T.theta] (fun _ => s) ≠ ⊤ :=
      fun i hi => (ENNReal.sum_lt_top.mp hne_top.lt_top i hi).ne
    rw [ENNReal.toReal_sum hterm_ne_top, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hq1 : (1 : ℝ≥0∞) ≤ (L.q : ℝ≥0∞) := by
      exact_mod_cast (one_lt_q L.carrier).le
    have hsub : ((L.q : ℝ≥0∞) - 1).toReal = (L.q : ℝ) - 1 := by
      rw [ENNReal.toReal_sub_of_le hq1 (ENNReal.natCast_ne_top L.q),
        ENNReal.toReal_natCast, ENNReal.toReal_one]
    rw [denefTermL, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, hsub,
      ENNReal.toReal_ofReal (denefEval_nonneg L (R i) _ (fun _ => hs.le)), denefEvalC_ofReal L (R i) s]
    simp [coeff]
  · intro s hs
    have hq1 : (1 : ℝ) < (L.q : ℝ) := Nat.one_lt_cast.mpr (one_lt_q L.carrier)
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    refine analyticAt_const.mul (analyticAt_denefEvalC hq1 (R i) ?_)
    exact fun hi => hs (Set.mem_iUnion.mpr ⟨i, hi⟩)

end SpecializingHK.PaperII.Section6
