import SpecializingHK.PaperII.Section6.Statements

/-!
# Paper II, Section 6: the hypotheses of Corollary 4.6 over `𝕊_{E,ϖ}`

For `B = {y | P(y) = 0}` (`familyBaseE P ⊤`, the root as the only parameter):
* `ValuesInZPi`: an element of `VF^×` defined over `𝕊_{E,ϖ}` by a quantifier-free formula has
  valuation `n · vv(ϖ)` with `n` independent of the model and of the root;
* `IntegralParams`: every root of `P` is integral (residue characteristic `0`, and the leading
  coefficient of `P` is a nonzero integer).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language Filter Topology
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section6

namespace SpecializingHK.PaperII.Section6

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section6

open SpecializingHK.PaperII.Section4 (ValuesInZPi IntegralParams valEqPiPowF
  vrvEqF rvPowT rvMulT)

private theorem holds_relabel_pt {K α β : Type} [LRV.Structure K] (ϖ : K)
    (φ : LRVpt.Formula α) (g : α → β) (s : β → K) :
    Holds ϖ (φ.relabel g) s ↔ Holds ϖ φ (s ∘ g) :=
  Formula.realize_relabel (M := Section2.Pointed K ϖ)

private theorem holds_inf {K α : Type} [LRV.Structure K] (ϖ : K)
    (φ ψ : LRVpt.Formula α) (s : α → K) :
    Holds ϖ (φ ⊓ ψ) s ↔ Holds ϖ φ s ∧ Holds ϖ ψ s :=
  Formula.realize_inf (M := Section2.Pointed K ϖ)

private theorem holds_imp {K α : Type} [LRV.Structure K] (ϖ : K)
    (φ ψ : LRVpt.Formula α) (s : α → K) :
    Holds ϖ (φ.imp ψ) s ↔ (Holds ϖ φ s → Holds ϖ ψ s) :=
  Formula.realize_imp (M := Section2.Pointed K ϖ)

private theorem models_iff_holds_elim {K : Type} [LRV.Structure K] (ϖ : K) (σ : LRVpt.Sentence) :
    Models ϖ σ ↔ Holds ϖ σ Empty.elim :=
  (congrArg (Formula.Realize (M := Section2.Pointed K ϖ) σ) (Subsingleton.elim _ _)).to_iff

/-! ## Valuation formulas -/

section ConcreteValuationFormulas

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (ϖ : F)

private abbrev ptv (x : VFRV v) : Section2.Pointed (VFRV v) (Sum.inl ϖ) :=
  Section2.Pointed.mk (Sum.inl ϖ : VFRV v) x

private theorem realize_rvOne_vfrv {α : Type} (s : α → Section2.Pointed (VFRV v) (Sum.inl ϖ)) :
    (PtTerm.rvOne : LRVpt.Term α).realize s = ptv v ϖ (Sum.inr (RVCalc.rv v (1 : F))) := by
  let f : Fin 0 → VFRV v := fun i => (Fin.elim0 i : LRVpt.Term α).realize
    (M := Section2.Pointed (VFRV v) (Sum.inl ϖ)) s
  have h1 : (PtTerm.rvOne : LRVpt.Term α).realize s =
      ptv v ϖ (Structure.funMap (L := LRV) (M := VFRV v) Fn.rvOne f) := rfl
  rw [h1, Subsingleton.elim f (Fin.elim0 : Fin 0 → VFRV v)]
  exact (ACVFQE.Models.ConcreteValued.rvOne_eq v).trans
    (congrArg Sum.inr (ACVFQE.Models.ConcreteValued.rv_one v).symm)

private theorem realize_rv_vfrv {α : Type} (s : α → Section2.Pointed (VFRV v) (Sum.inl ϖ))
    (t : LRVpt.Term α) (x : F) (ht : t.realize s = ptv v ϖ (Sum.inl x)) :
    (PtTerm.rv t).realize s = ptv v ϖ (Sum.inr (RVCalc.rv v x)) := by
  refine (Term.realize_functions_apply₁ (L := LRVpt)
    (M := Section2.Pointed (VFRV v) (Sum.inl ϖ))
    (f := Sum.inl Fn.rvMap) (t := t) (v := s)).trans ?_
  exact (congrArg (iRv (M := VFRV v)) ht).trans (ACVFQE.Models.ConcreteValued.rvMap_eq v x)

private theorem realize_rvMulT_vfrv {α : Type} (s : α → Section2.Pointed (VFRV v) (Sum.inl ϖ))
    (t₁ t₂ : LRVpt.Term α) (x y : F)
    (h₁ : t₁.realize s = ptv v ϖ (Sum.inr (RVCalc.rv v x)))
    (h₂ : t₂.realize s = ptv v ϖ (Sum.inr (RVCalc.rv v y))) :
    (rvMulT t₁ t₂).realize s = ptv v ϖ (Sum.inr (RVCalc.rv v (x * y))) := by
  refine (Term.realize_functions_apply₂ (L := LRVpt)
    (M := Section2.Pointed (VFRV v) (Sum.inl ϖ))
    (f := Sum.inl Fn.rvMul) (t₁ := t₁) (t₂ := t₂) (v := s)).trans ?_
  refine (congrArg₂ (iRVMul (M := VFRV v)) h₁ h₂).trans ?_
  change iRVMul (Sum.inr (RVCalc.rv v x) : VFRV v) (Sum.inr (RVCalc.rv v y)) =
    Sum.inr (RVCalc.rv v (x * y))
  rw [ACVFQE.Models.ConcreteValued.rvMul_eq v,
    ResidueTranscendentalTransport.rv_mul_all v x y]

private theorem realize_rvPowT_vfrv {α : Type} (s : α → Section2.Pointed (VFRV v) (Sum.inl ϖ))
    (t : LRVpt.Term α) (x : F)
    (ht : t.realize s = ptv v ϖ (Sum.inr (RVCalc.rv v x))) (e : ℕ) :
    (rvPowT t e).realize s = ptv v ϖ (Sum.inr (RVCalc.rv v (x ^ e))) := by
  induction e with
  | zero =>
    dsimp only [rvPowT]
    rw [pow_zero]
    exact realize_rvOne_vfrv v ϖ s
  | succ e ih =>
    dsimp only [rvPowT]
    rw [pow_succ]
    exact realize_rvMulT_vfrv v ϖ s _ _ _ _ ih ht

private theorem holds_vrvEqF_vfrv {α : Type} (s : α → VFRV v)
    (t₁ t₂ : LRVpt.Term α) (x y : F)
    (h₁ : t₁.realize (M := Section2.Pointed (VFRV v) (Sum.inl ϖ)) (ptv v ϖ ∘ s) =
      ptv v ϖ (Sum.inr (RVCalc.rv v x)))
    (h₂ : t₂.realize (M := Section2.Pointed (VFRV v) (Sum.inl ϖ)) (ptv v ϖ ∘ s) =
      ptv v ϖ (Sum.inr (RVCalc.rv v y))) :
    Holds (Sum.inl ϖ : VFRV v) (vrvEqF t₁ t₂) s ↔ v x = v y := by
  let s' : α → Section2.Pointed (VFRV v) (Sum.inl ϖ) := ptv v ϖ ∘ s
  have hle (u w : LRVpt.Term α) (a b : F)
      (hu : u.realize s' = ptv v ϖ (Sum.inr (RVCalc.rv v a)))
      (hw : w.realize s' = ptv v ϖ (Sum.inr (RVCalc.rv v b))) :
      (PtTerm.le u w).Realize s' ↔ v b ≤ v a := by
    refine (Formula.realize_rel₂ (L := LRVpt)
      (M := Section2.Pointed (VFRV v) (Sum.inl ϖ))
      (R := Sum.inl Rel.rvLe) (t₁ := u) (t₂ := w) (v := s')).trans ?_
    refine (congrArg₂ (iLe (M := VFRV v)) hu hw).to_iff.trans ?_
    change iLe (Sum.inr (RVCalc.rv v a) : VFRV v) (Sum.inr (RVCalc.rv v b)) ↔ v b ≤ v a
    rw [ACVFQE.Models.ConcreteValued.le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv]
  refine (Formula.realize_inf (M := Section2.Pointed (VFRV v) (Sum.inl ϖ)) (v := s')).trans ?_
  rw [hle t₁ t₂ x y h₁ h₂, hle t₂ t₁ y x h₂ h₁, and_comm, ← le_antisymm_iff]

/-- The quantifier-free formula `d · val(z) = m · val(ϖ)` for `d : ℕ` and `m : ℤ`. -/
private def valPowEqPiPowF (d : ℕ) (m : ℤ) : LRVpt.Formula (Fin 1) :=
  match m with
  | Int.ofNat e => vrvEqF (rvPowT (PtTerm.rv (Term.var 0)) d) (rvPowT (PtTerm.rv tPt) e)
  | Int.negSucc e =>
    vrvEqF (rvMulT (rvPowT (PtTerm.rv (Term.var 0)) d) (rvPowT (PtTerm.rv tPt) (e + 1)))
      PtTerm.rvOne

private theorem valPowEqPiPowF_isQF (d : ℕ) (m : ℤ) : (valPowEqPiPowF d m).IsQF := by
  cases m with
  | ofNat e =>
    exact (BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF
  | negSucc e =>
    exact (BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem holds_valPowEqPiPowF_vfrv (hϖ : ϖ ≠ 0) (d : ℕ) (m : ℤ) (z : F) :
    Holds (Sum.inl ϖ : VFRV v) (valPowEqPiPowF d m) ![Sum.inl z] ↔ v z ^ d = v ϖ ^ m := by
  let s : Fin 1 → Section2.Pointed (VFRV v) (Sum.inl ϖ) := ptv v ϖ ∘ ![Sum.inl z]
  have hz : (PtTerm.rv (Term.var (0 : Fin 1))).realize s =
      ptv v ϖ (Sum.inr (RVCalc.rv v z)) :=
    realize_rv_vfrv v ϖ s (Term.var 0) z rfl
  have hp : (PtTerm.rv (tPt : LRVpt.Term (Fin 1))).realize s =
      ptv v ϖ (Sum.inr (RVCalc.rv v ϖ)) :=
    realize_rv_vfrv v ϖ s tPt ϖ rfl
  have hzd : (rvPowT (PtTerm.rv (Term.var (0 : Fin 1))) d).realize s =
      ptv v ϖ (Sum.inr (RVCalc.rv v (z ^ d))) :=
    realize_rvPowT_vfrv v ϖ s _ z hz d
  cases m with
  | ofNat e =>
    have hpe : (rvPowT (PtTerm.rv (tPt : LRVpt.Term (Fin 1))) e).realize s =
        ptv v ϖ (Sum.inr (RVCalc.rv v (ϖ ^ e))) :=
      realize_rvPowT_vfrv v ϖ s _ ϖ hp e
    refine (holds_vrvEqF_vfrv v ϖ ![Sum.inl z] _ _ _ _ hzd hpe).trans ?_
    rw [map_pow, map_pow, Int.ofNat_eq_natCast, zpow_natCast]
  | negSucc e =>
    have hpe : (rvPowT (PtTerm.rv (tPt : LRVpt.Term (Fin 1))) (e + 1)).realize s =
        ptv v ϖ (Sum.inr (RVCalc.rv v (ϖ ^ (e + 1)))) :=
      realize_rvPowT_vfrv v ϖ s _ ϖ hp (e + 1)
    have hmul : (rvMulT (rvPowT (PtTerm.rv (Term.var (0 : Fin 1))) d)
        (rvPowT (PtTerm.rv tPt) (e + 1))).realize s =
        ptv v ϖ (Sum.inr (RVCalc.rv v (z ^ d * ϖ ^ (e + 1)))) :=
      realize_rvMulT_vfrv v ϖ s _ _ _ _ hzd hpe
    refine (holds_vrvEqF_vfrv v ϖ ![Sum.inl z] _ _ _ _ hmul (realize_rvOne_vfrv v ϖ s)).trans ?_
    rw [map_mul, map_pow, map_pow, map_one, zpow_negSucc]
    exact mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ (v.ne_zero_iff.mpr hϖ))

private theorem holds_valEqPiPowF_vfrv (hϖ : ϖ ≠ 0) (n : ℤ) (z : F) :
    Holds (Sum.inl ϖ : VFRV v) (valEqPiPowF n) ![Sum.inl z] ↔ v z = v ϖ ^ n := by
  let s : Fin 1 → Section2.Pointed (VFRV v) (Sum.inl ϖ) := ptv v ϖ ∘ ![Sum.inl z]
  have hz : (PtTerm.rv (Term.var (0 : Fin 1))).realize s =
      ptv v ϖ (Sum.inr (RVCalc.rv v z)) :=
    realize_rv_vfrv v ϖ s (Term.var 0) z rfl
  have hp : (PtTerm.rv (tPt : LRVpt.Term (Fin 1))).realize s =
      ptv v ϖ (Sum.inr (RVCalc.rv v ϖ)) :=
    realize_rv_vfrv v ϖ s tPt ϖ rfl
  cases n with
  | ofNat e =>
    have hpe : (rvPowT (PtTerm.rv (tPt : LRVpt.Term (Fin 1))) e).realize s =
        ptv v ϖ (Sum.inr (RVCalc.rv v (ϖ ^ e))) :=
      realize_rvPowT_vfrv v ϖ s _ ϖ hp e
    refine (holds_vrvEqF_vfrv v ϖ ![Sum.inl z] _ _ _ _ hz hpe).trans ?_
    rw [map_pow, Int.ofNat_eq_natCast, zpow_natCast]
  | negSucc e =>
    have hpe : (rvPowT (PtTerm.rv (tPt : LRVpt.Term (Fin 1))) (e + 1)).realize s =
        ptv v ϖ (Sum.inr (RVCalc.rv v (ϖ ^ (e + 1)))) :=
      realize_rvPowT_vfrv v ϖ s _ ϖ hp (e + 1)
    have hmul : (rvMulT (PtTerm.rv (Term.var (0 : Fin 1)))
        (rvPowT (PtTerm.rv tPt) (e + 1))).realize s =
        ptv v ϖ (Sum.inr (RVCalc.rv v (z * ϖ ^ (e + 1)))) :=
      realize_rvMulT_vfrv v ϖ s _ _ _ _ hz hpe
    refine (holds_vrvEqF_vfrv v ϖ ![Sum.inl z] _ _ _ _ hmul (realize_rvOne_vfrv v ϖ s)).trans ?_
    rw [map_mul, map_pow, map_one, zpow_negSucc]
    exact mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ (v.ne_zero_iff.mpr hϖ))

end ConcreteValuationFormulas

/-! ## Algebraic solutions and their values -/

/-- A unique VF solution is algebraic over the field generated by the point and the root.
Since the root is algebraic over the prime field, the solution is algebraic over
the field generated by the point alone. -/
private theorem isAlgebraic_of_unique_qf_root {F Γ : Type} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    {ϖ : F} (hϖ0 : ϖ ≠ 0) (hϖ1 : v ϖ < 1)
    {A : Polynomial ℤ} (hA : A ≠ 0) {θ : F}
    (hθ : A.eval₂ (Int.castRingHom F) θ = 0)
    (φ : LRVpt.Formula (Fin 2 ⊕ Fin 0)) (hφ : φ.IsQF) (z₀ : F)
    (hz₀ : Holds (Sum.inl ϖ : VFRV v) φ (mixedAssign v ![θ, z₀] Fin.elim0))
    (huniq : ∀ z : F, Holds (Sum.inl ϖ : VFRV v) φ (mixedAssign v ![θ, z] Fin.elim0) → z = z₀) :
    IsAlgebraic (Subfield.closure ({ϖ} : Set F)) z₀ := by
  classical
  obtain ⟨r, P, ψ, _, hψ⟩ := qf_normalForm φ hφ
  let E₀ : Subfield F := Subfield.closure {ϖ}
  let E : IntermediateField E₀ F := IntermediateField.adjoin E₀ {θ}
  have hθalg : IsAlgebraic E₀ θ := by
    refine ⟨A.map (Int.castRingHom E₀), (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hA, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [show (algebraMap E₀ F).comp (Int.castRingHom E₀) = Int.castRingHom F from RingHom.ext_int _ _]
    exact hθ
  let : Algebra.IsAlgebraic E₀ E := IntermediateField.isAlgebraic_adjoin_simple hθalg.isIntegral
  suffices halg : IsAlgebraic E z₀ from halg.restrictScalars E₀
  let ϖE₀ : E₀ := ⟨ϖ, Subfield.subset_closure (Set.mem_singleton ϖ)⟩
  let ϖE : E := algebraMap E₀ E ϖE₀
  let θE : E := ⟨θ, IntermediateField.subset_adjoin E₀ {θ} (Set.mem_singleton θ)⟩
  let toPoly (R : MvPolynomial (Option (Fin 2)) ℤ) : Polynomial E :=
    MvPolynomial.aeval (fun o : Option (Fin 2) => o.elim (Polynomial.C ϖE) ![Polynomial.C θE, Polynomial.X]) R
  have eval_toPoly (R : MvPolynomial (Option (Fin 2)) ℤ) (x : F) :
      Polynomial.aeval x (toPoly R) = polyEval ϖ ![θ, x] R := by
    let f₁ : MvPolynomial (Option (Fin 2)) ℤ →+* F :=
      (Polynomial.aeval x : Polynomial E →ₐ[E] F).toRingHom.comp
        (MvPolynomial.aeval (fun o : Option (Fin 2) =>
          o.elim (Polynomial.C ϖE) ![Polynomial.C θE, Polynomial.X])).toRingHom
    let f₂ : MvPolynomial (Option (Fin 2)) ℤ →+* F :=
      (MvPolynomial.eval (fun o : Option (Fin 2) => o.elim ϖ ![θ, x])).comp
        (MvPolynomial.map (Int.castRingHom F))
    change f₁ R = f₂ R
    have hfg : f₁ = f₂ := by
      apply MvPolynomial.ringHom_ext
      · intro n
        simp only [f₁, f₂, AlgHom.toRingHom_eq_coe, eq_intCast, map_intCast]
      · intro o
        cases o with
        | none =>
          simp only [f₁, f₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, Option.elim_none, Polynomial.aeval_C, MvPolynomial.map_X,
            MvPolynomial.eval_X]
          rfl
        | some i =>
          simp only [f₁, f₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, Option.elim_some, MvPolynomial.map_X, MvPolynomial.eval_X]
          refine Fin.cases ?_ (fun j => ?_) i
          · change Polynomial.aeval x (Polynomial.C θE) = θ
            rw [Polynomial.aeval_C]
            rfl
          · rw [Fin.eq_zero j]
            change Polynomial.aeval x (Polynomial.X : Polynomial E) = x
            exact Polynomial.aeval_X x
    exact congrArg (fun g => g R) hfg
  by_contra hnotalg
  have hnoRoot (i : Fin r) (hPi : toPoly (P i) ≠ 0) : Polynomial.aeval z₀ (toPoly (P i)) ≠ 0 :=
    fun hroot => hnotalg ⟨toPoly (P i), hPi, hroot⟩
  let _ : Valued F Γ := Valued.mk' v
  let Q (i : Fin r) : Polynomial F := (toPoly (P i)).map (algebraMap E F)
  have hQ_eval (i : Fin r) (x : F) : (Q i).eval x = polyEval ϖ ![θ, x] (P i) := by
    rw [← eval_toPoly (P i) x]
    change Polynomial.eval₂ (RingHom.id F) x ((toPoly (P i)).map (algebraMap E F)) =
      Polynomial.eval₂ (algebraMap E F) x (toPoly (P i))
    rw [Polynomial.eval₂_map]
    rfl
  have hNhds (i : Fin r) :
      {x : F | RVCalc.rv v ((Q i).eval x) = RVCalc.rv v ((Q i).eval z₀)} ∈ 𝓝 z₀ := by
    by_cases h0 : toPoly (P i) = 0
    · have hQ0 : Q i = 0 := by simp [Q, h0]
      filter_upwards with x
      simp [hQ0]
    · have hne : (Q i).eval z₀ ≠ 0 := by
        rw [hQ_eval, ← eval_toPoly]
        exact hnoRoot i h0
      filter_upwards [polynomial_close_nhds (Q i) z₀ hne] with x hx
      exact (ACVFQE.Models.ConcreteValued.rv_eq_iff_close v ((Q i).eval x) ((Q i).eval z₀) hne).mpr hx
  let N : Set F := ⋂ i : Fin r,
    {x : F | RVCalc.rv v ((Q i).eval x) = RVCalc.rv v ((Q i).eval z₀)}
  have hN_mem : N ∈ 𝓝 z₀ := Filter.iInter_mem.mpr hNhds
  have hN_inf : N.Infinite := infinite_valued_neighbourhood ⟨ϖ, hϖ0, hϖ1⟩ z₀ hN_mem
  have hN_sub : N ⊆ {z₀} := by
    intro x hx
    have hrv : (fun i => RVCalc.rv v (polyEval ϖ ![θ, x] (P i))) =
        (fun i => RVCalc.rv v (polyEval ϖ ![θ, z₀] (P i))) := by
      funext i
      rw [← hQ_eval i x, ← hQ_eval i z₀]
      exact Set.mem_iInter.mp hx i
    have hψz₀ := (hψ v ϖ ![θ, z₀] Fin.elim0).mp hz₀
    have hψx : Holds (Sum.inl ϖ : VFRV v) ψ
        (mixedAssign v Fin.elim0
          (Fin.append (fun i => RVCalc.rv v (polyEval ϖ ![θ, x] (P i))) Fin.elim0)) := by
      rwa [hrv]
    exact Set.mem_singleton_iff.mpr (huniq x ((hψ v ϖ ![θ, x] Fin.elim0).mpr hψx))
  exact hN_inf ((Set.finite_singleton z₀).subset hN_sub)

private theorem value_pow_eq_pi_zpow {F Γ : Type} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    (hres : ∀ r : ℚ, r ≠ 0 → v (r : F) = 1)
    {ϖ : F} (hϖ0 : ϖ ≠ 0) (hϖ1 : v ϖ < 1)
    {z₀ : F} (hz₀ : z₀ ≠ 0) (halg : IsAlgebraic (Subfield.closure ({ϖ} : Set F)) z₀) :
    ∃ (d : ℕ) (m : ℤ), d ≠ 0 ∧ v z₀ ^ d = v ϖ ^ m := by
  obtain ⟨d, hd, c, hc⟩ := algebraic_value_power v hz₀ halg
  have hc0 : c.val ≠ 0 := by
    intro h0
    have hne : v z₀ ^ d ≠ 0 := pow_ne_zero d (v.ne_zero_iff.mpr hz₀)
    change v z₀ ^ d = v c.val at hc
    rw [h0, map_zero] at hc
    exact hne hc
  have hE : Subfield.closure ({ϖ} : Set F) ≤ (IntermediateField.adjoin ℚ ({ϖ} : Set F)).toSubfield :=
    Subfield.closure_le.mpr (IntermediateField.subset_adjoin ℚ {ϖ})
  obtain ⟨A, B, hAB⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ c.val).mp (hE c.property)
  have hA : A ≠ 0 := fun h => hc0 (by simp only [hAB, h, map_zero, zero_div])
  have hB : B ≠ 0 := fun h => hc0 (by simp only [hAB, h, map_zero, div_zero])
  have hres' : ∀ r : ℚ, r ≠ 0 → v (algebraMap ℚ F r) = 1 := by
    intro r hr
    rw [eq_ratCast]
    exact hres r hr
  refine ⟨d, (A.natTrailingDegree : ℤ) - (B.natTrailingDegree : ℤ), hd, ?_⟩
  change v z₀ ^ d = v c.val at hc
  rw [hc, hAB, map_div₀, valuation_aeval_eq_leading v hres' hϖ0 hϖ1 A hA,
    valuation_aeval_eq_leading v hres' hϖ0 hϖ1 B hB,
    zpow_sub₀ (v.ne_zero_iff.mpr hϖ0), zpow_natCast, zpow_natCast]

/-! ## A concrete pointed model and formulas with one VF parameter -/

private theorem exists_concrete_ACVFpt :
    ∃ (F Γ : Type) (_ : Field F) (_ : CharZero F) (_ : LinearOrderedCommGroupWithZero Γ)
      (_ : IsAlgClosed F) (v : Valuation F Γ) (ϖ : F),
      (∀ r : ℚ, r ≠ 0 → v (r : F) = 1) ∧ ϖ ≠ 0 ∧ v ϖ < 1 ∧
        ModelsTheory (Sum.inl ϖ : VFRV v) ACVFpt := by
  obtain ⟨M, sM, h00⟩ := ACVFQE.Models.exists_model_ACVF00
  have _ : M ⊨ Axioms.ACVF := model_acvf_of_model00 h00
  have hnorm := normalized_model00 h00
  let _ : LRV.Structure M := CanonicalStructure.normalize (M := M)
  have _ : M ⊨ Axioms.ACVF := model_acvf_of_model00 hnorm
  have _ : M ⊨ HenselianTheory.valuedField := valuedField_of_acvf (M := M)
  let Φ := nativeVFMap (Embedding.refl LRV M)
  let v := (Values.presentationValuation (M := M)).comap Φ
  have hv (x y : NativeField.VF M) : NativeValuation.predV x y ↔ v x ≤ v y :=
    Values.presentation_compatible (Φ x) (Φ y)
  have _ : CharZero (VFType (M := M)) := DiamondIntegral.Section6.vf_charZero_of_model00 hnorm
  have hChar : CharZero (NativeField.VF M) := by
    apply charZero_of_inj_zero
    intro n hn
    have hz := (map_natCast Φ n).symm.trans ((congrArg Φ hn).trans Φ.map_zero)
    exact Nat.cast_eq_zero.mp hz
  have hres (r : ℚ) (hr : r ≠ 0) : v (r : NativeField.VF M) = 1 := by
    change Values.presentationValuation (Φ (r : NativeField.VF M)) = 1
    rw [map_ratCast, Rat.cast_def, map_div₀]
    have hnum : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
    have hint (n : ℤ) (hn : n ≠ 0) :
        Values.presentationValuation (n : VFType (M := M)) = 1 := by
      cases n with
      | ofNat k =>
        exact Barycentre.natCast_value_one _ Values.presentation_compatible hnorm k
          (fun hk => hn (congrArg Int.ofNat hk))
      | negSucc k =>
        rw [Int.cast_negSucc, Valuation.map_neg]
        exact Barycentre.natCast_value_one _ Values.presentation_compatible hnorm (k + 1)
          (Nat.succ_ne_zero k)
    rw [hint r.num hnum,
      Barycentre.natCast_value_one _ Values.presentation_compatible hnorm r.den r.den_nz,
      div_one]
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := NativeValuation.nontrivial v hv
  have hcan := native_of_canonical (@CanonicalStructure.normalize_isCanonical M sM)
  have hpt := (models_point_iff_native v hv ϖ.val).mpr ⟨ϖ, rfl, hϖ0, hϖ1⟩
  have hMpt : ModelsTheory ϖ.val ACVFpt :=
    (modelsTheory_ACVFpt_iff ϖ.val).mpr ⟨hnorm, hcan, hpt⟩
  let e : VFRV v ≃[LRV] M := NativePresentation.presentation v hv hcan
  have heϖ : e (Sum.inl ϖ) = ϖ.val := rfl
  have hVFRV : ModelsTheory (Sum.inl ϖ : VFRV v) ACVFpt := by
    refine ⟨fun σ hσ => ?_⟩
    apply (models_iff_holds_elim (Sum.inl ϖ : VFRV v) σ).mpr
    have hMσ : Holds (e (Sum.inl ϖ)) σ Empty.elim :=
      (models_iff_holds_elim (e (Sum.inl ϖ)) σ).mp (heϖ ▸ hMpt.realize_of_mem σ hσ)
    have heq : (e ∘ (Empty.elim : Empty → VFRV v)) = Empty.elim := Subsingleton.elim _ _
    exact (holds_equiv e (ϖ := (Sum.inl ϖ : VFRV v)) σ Empty.elim).mp (heq.symm ▸ hMσ)
  let : IsAlgClosed (VFType (M := M)) := VFAlgClosed.isAlgClosed_vfType
  have hAlgClosed : IsAlgClosed (NativeField.VF M) :=
    IsAlgClosed.of_ringEquiv _ _ (nativeVFEquiv M).symm
  exact ⟨NativeField.VF M, Values.presentationType (M := M), inferInstance, hChar, inferInstance,
    hAlgClosed, v, ϖ, hres, hϖ0, hϖ1, hVFRV⟩

private def oneVF {K : Type} (z : K) : Params 1 0 → K := Sum.elim ![z] Fin.elim0

private theorem oneVF_eta {K : Type} (a : Params 1 0 → K) : oneVF (a (Sum.inl 0)) = a := by
  funext i
  rcases i with i | j
  · rw [Fin.eq_zero i]; rfl
  · exact j.elim0

private theorem oneVF_sorted {K : Type} [LRV.Structure K] {z : K} (hz : iVF z) :
    IsSorted (oneVF z) :=
  ⟨fun i => by rw [Fin.eq_zero i]; exact hz, fun j => j.elim0⟩

private theorem holds_familyBaseE_top {K : Type} [LRV.Structure K] (ϖ : K)
    (P : Polynomial ℤ) (z : K) :
    Holds ϖ (familyBaseE P (⊤ : LRVpt.Formula (Params 1 0))) (oneVF z) ↔ IsRootAt ϖ P z :=
  (holds_familyBaseE_pack_iff ϖ P ⊤ z (Sum.elim Fin.elim0 Fin.elim0)).trans
    ⟨And.left, fun h => ⟨h, Formula.realize_top.mpr trivial⟩⟩

private def vfPairIndices : Params 1 0 ⊕ Params 1 0 → Params 2 0 :=
  Sum.elim (Sum.elim (fun _ => Sum.inl 0) Fin.elim0) (Sum.elim (fun _ => Sum.inl 1) Fin.elim0)

private theorem holds_vfPair {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (ϖ θ z : F) (φ : LRVpt.Formula (Params 1 0 ⊕ Params 1 0)) :
    Holds (Sum.inl ϖ : VFRV v) (φ.relabel vfPairIndices) (mixedAssign v ![θ, z] Fin.elim0) ↔
      Holds (Sum.inl ϖ : VFRV v) φ (Sum.elim (oneVF (Sum.inl θ)) (oneVF (Sum.inl z))) := by
  have hassign : mixedAssign v ![θ, z] Fin.elim0 ∘ vfPairIndices =
      Sum.elim (oneVF (Sum.inl θ)) (oneVF (Sum.inl z)) := by
    funext i
    rcases i with (i | j) | (i | j)
    · rw [Fin.eq_zero i]; rfl
    · exact j.elim0
    · rw [Fin.eq_zero i]; rfl
    · exact j.elim0
  rw [holds_relabel_pt, hassign]

private def allVFImplies (φ : LRVpt.Formula (Params 1 0 ⊕ Params 1 0))
    (χ : LRVpt.Formula (Fin 1)) : LRVpt.Formula (Params 1 0) :=
  allT (φ.imp (χ.relabel fun _ => Sum.inr (Sum.inl 0)))

private theorem holds_allVFImplies {K : Type} [LRV.Structure K] (ϖ : K)
    (φ : LRVpt.Formula (Params 1 0 ⊕ Params 1 0)) (χ : LRVpt.Formula (Fin 1))
    (b : Params 1 0 → K) :
    Holds ϖ (allVFImplies φ χ) b ↔
      ∀ z : K, iVF z → Holds ϖ φ (Sum.elim b (oneVF z)) → Holds ϖ χ ![z] := by
  have hcons (s : Params 1 0 → K) :
      Sum.elim b s ∘ (fun _ : Fin 1 => Sum.inr (Sum.inl 0)) = ![s (Sum.inl 0)] := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  unfold allVFImplies
  rw [holds_allT]
  simp only [holds_imp, holds_relabel_pt, hcons]
  constructor
  · intro h z hz
    exact h (oneVF z) (oneVF_sorted hz)
  · intro h s hs
    simpa only [oneVF_eta] using h (s (Sum.inl 0)) (hs.1 0)

private theorem holds_exUniqueT_of_unique_vf {K : Type} [LRV.Structure K] (ϖ : K)
    (φ : LRVpt.Formula (Params 1 0 ⊕ Params 1 0)) (b : Params 1 0 → K) {z : K}
    (hz : iVF z) (hφz : Holds ϖ φ (Sum.elim b (oneVF z)))
    (huniq : ∀ x, iVF x → Holds ϖ φ (Sum.elim b (oneVF x)) → x = z) :
    Holds ϖ (exUniqueT φ) b := by
  refine (holds_exUniqueT ϖ φ b).mpr ⟨⟨oneVF z, oneVF_sorted hz⟩, hφz, ?_⟩
  intro x hx
  apply Subtype.ext
  have he := huniq (x.val (Sum.inl 0)) (x.property.1 0) (by rwa [oneVF_eta])
  exact (oneVF_eta x.val).symm.trans (congrArg oneVF he)

private theorem ordZ_mul_eq_of_value_pow {L : PointedLocalField}
    (hord : ordZ L.carrier L.point = 1) {z : L.carrier} {d : ℕ} (hd : d ≠ 0) {m : ℤ}
    (hz : vL L.carrier z ^ d = vL L.carrier L.point ^ m) :
    (d : ℤ) * ordZ L.carrier z = m := by
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow hd] at hz
    exact zpow_ne_zero m ((vL L.carrier).ne_zero_iff.mpr L.isPoint.1) hz.symm
  have he : vL L.carrier (z ^ d) = vL L.carrier (L.point ^ m) := by
    simpa only [map_pow, map_zpow₀] using hz
  have horders := (vL_eq_iff (pow_ne_zero d hz0) (zpow_ne_zero m L.isPoint.1)).mp he
  have hpoint : ordZ L.carrier (L.point ^ m) = m := by
    cases m with
    | ofNat e =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, ordZ_pow, hord, mul_one]
    | negSucc e =>
      rw [zpow_negSucc, ordZ_inv, ordZ_pow, hord, mul_one]
      simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one]
  rwa [ordZ_pow, hpoint] at horders

/-- `Γ(𝕊_{E,ϖ}) = ℤ vv(ϖ)` for elements defined by quantifier-free formulas in the root, uniformly
in the model and in the root. -/
theorem valuesInZPi_root (D : PrimitivePolynomial) :
    ValuesInZPi (familyBaseE D.P (⊤ : LRVpt.Formula (Params (0 + 1) 0))) := by
  intro φ hφ hdef
  obtain ⟨F, Γ, _, _, _, _, v, ϖ₀, hres, hϖ₀, hϖ₀1, hACVFpt⟩ := exists_concrete_ACVFpt
  have hdeg := natDegree_pos_of_irreducible_map_rat D.P D.irrQ
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (Int.castRingHom F)
    Int.cast_injective D.P (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg))
  let pt : VFRV v := Sum.inl ϖ₀
  let root : VFRV v := Sum.inl θ
  have hroot : IsRootAt pt D.P root :=
    (holds_rootFormula_iff_of_fieldInterpretation
      (ACVFQE.Models.ConcreteValued.fieldInterpretation v) pt ![root] D.P 0).mpr ⟨θ, rfl, hθ⟩
  have hθVF : iVF root := ACVFQE.Models.ConcreteValued.vf_inl v θ
  obtain ⟨u, hu, hφu, huniq⟩ :=
    hdef (VFRV v) pt hACVFpt (oneVF root) (oneVF_sorted hθVF)
      ((holds_familyBaseE_top pt D.P root).mpr hroot)
  obtain ⟨z₀, hz₀⟩ := ACVFQE.Models.ConcreteValued.of_vf v _ (hu 0).1
  have hz₀ne : z₀ ≠ 0 := by
    intro h0
    apply (hu 0).2
    rw [hz₀, h0, ACVFQE.Models.ConcreteValued.vfZero_eq]
  have hu_eq : Sum.elim u Fin.elim0 = oneVF (Sum.inl z₀) := by
    rw [← oneVF_eta (Sum.elim u Fin.elim0)]
    exact congrArg oneVF hz₀
  rw [hu_eq] at hφu
  have huniq' (x : VFRV v) (hx : iVF x)
      (hφx : Holds pt φ (Sum.elim (oneVF root) (oneVF x))) : x = Sum.inl z₀ := by
    have he := huniq ![x] (fun i => by rw [Fin.eq_zero i]; exact hx) hφx
    exact (congrFun he 0).trans hz₀
  have halg := isAlgebraic_of_unique_qf_root v hϖ₀ hϖ₀1
    (fun h0 => Nat.ne_of_gt hdeg (by simp [h0])) hθ
    (φ.relabel vfPairIndices) (isQF_relabel hφ vfPairIndices) z₀
    ((holds_vfPair v ϖ₀ θ z₀ φ).mpr hφu)
    (fun z hz => Sum.inl.inj
      (huniq' (Sum.inl z) (ACVFQE.Models.ConcreteValued.vf_inl v z)
        ((holds_vfPair v ϖ₀ θ z φ).mp hz)))
  obtain ⟨d, m, hd, hvpow⟩ := value_pow_eq_pi_zpow v hres hϖ₀ hϖ₀1 hz₀ne halg
  have hsatisfies (χ : LRVpt.Formula (Fin 1)) (hχ : Holds pt χ ![Sum.inl z₀]) :
      Holds pt (allVFImplies φ χ) (oneVF root) := by
    apply (holds_allVFImplies pt φ χ (oneVF root)).mpr
    intro z hz hφz
    rwa [huniq' z hz hφz]
  let ψ := exUniqueT φ ⊓ allVFImplies φ (valPowEqPiPowF d m)
  have hψdown : Downward ψ := (downward_exUniqueT hφ).inf
    (downward_of_isQF (hφ.imp (isQF_relabel (valPowEqPiPowF_isQF d m) _))).allT
  have hψ : Holds pt ψ (oneVF root) := (holds_inf pt _ _ _).mpr
    ⟨holds_exUniqueT_of_unique_vf pt φ (oneVF root)
      (ACVFQE.Models.ConcreteValued.vf_inl v z₀) hφu huniq',
      hsatisfies _ ((holds_valPowEqPiPowF_vfrv v ϖ₀ hϖ₀ d m z₀).mpr hvpow)⟩
  obtain ⟨N, hN⟩ := eventually_root_of_downward D hACVFpt hroot hψdown hψ
  obtain ⟨p, _, θL, hp, hθL⟩ := exists_padicPointed_root_of_irreducible D.P D.irrQ N
  -- A uniformizer as the named point gives the normalized order one.
  obtain ⟨π, hπ, hπord⟩ := exists_uniformizer (L := (padicPointed p).carrier)
  let L : PointedLocalField := ⟨(padicPointed p).carrier, π, hπ,
    (vL_lt_one_iff hπ).mpr (hπord.symm ▸ Int.zero_lt_one)⟩
  let T : RootedLocalField D.P := ⟨L, θL, hθL⟩
  have hLψ : Holds L.pt ψ (L.assign ![θL] Fin.elim0) := hN T hp
  obtain ⟨hLex, hLall⟩ := (holds_inf L.pt _ _ _).mp hLψ
  obtain ⟨⟨zL, tL⟩, hzL, _⟩ := (PointedLocalField.holds_exUniqueT L φ _).mp hLex
  have htL : L.assign zL tL = oneVF (Sum.inl (zL 0)) := (oneVF_eta _).symm
  rw [htL] at hzL
  have hLval := (holds_allVFImplies L.pt φ _ _).mp hLall (Sum.inl (zL 0))
    (ACVFQE.Models.ConcreteValued.vf_inl (vL L.carrier) _) hzL
  have hvL := (holds_valPowEqPiPowF_vfrv (vL L.carrier) L.point L.isPoint.1 d m _).mp hLval
  let n := ordZ L.carrier (zL 0)
  have hdn : (d : ℤ) * n = m := ordZ_mul_eq_of_value_pow hπord hd hvL
  have hv_eq : v z₀ = v ϖ₀ ^ n := by
    apply (pow_left_inj₀ zero_le zero_le hd).mp
    rw [hvpow, ← hdn, mul_comm, zpow_mul, zpow_natCast]
  let τ := allVFImplies φ (valEqPiPowF n)
  have hτ : Holds pt τ (oneVF root) :=
    hsatisfies _ ((holds_valEqPiPowF_vfrv v ϖ₀ hϖ₀ n z₀).mpr hv_eq)
  refine ⟨n, ?_⟩
  intro K _ ϖ hK b _ hb z hz hφz
  let y := b (Sum.inl 0)
  have hby : oneVF y = b := oneVF_eta b
  have hy := (holds_familyBaseE_top ϖ D.P y).mp (hby.symm ▸ hb)
  let drop : Params 1 0 → Fin 1 := Sum.elim id Fin.elim0
  have hdrop {M : Type} (x : M) : ![x] ∘ drop = oneVF x := by
    funext i
    rcases i with i | j
    · rfl
    · exact j.elim0
  have htransfer := holds_iff_of_root D.P D.irrQ hACVFpt hK
    ((isRootAt_iff_isVFRoot_of_ACVFpt hACVFpt D.P root).mp hroot)
    ((isRootAt_iff_isVFRoot_of_ACVFpt hK D.P y).mp hy) (τ.relabel drop)
  rw [holds_relabel_pt, holds_relabel_pt, hdrop, hdrop, hby] at htransfer
  exact (holds_allVFImplies ϖ φ _ b).mp (htransfer.mp hτ) z hz
    (by simpa only [oneVF, show ![z] = (fun _ : Fin 1 => z) from
      funext fun i => by rw [Fin.eq_zero i]; rfl] using hφz)

/-- The roots of `P` are integral in every model of `ACVFpt`. -/
theorem integralParams_root (D : PrimitivePolynomial) :
    IntegralParams (familyBaseE D.P (⊤ : LRVpt.Formula (Params (0 + 1) 0))) := by
  intro K _ ϖ hK b _ hb i
  have h00 := ((modelsTheory_ACVFpt_iff ϖ).mp hK).1
  let : K ⊨ Axioms.ACVF := model_acvf_of_model00 h00
  let E := ambientField (K := K)
  have hroot : Holds ϖ (rootFormula D.P (Sum.inl 0)) b := (holds_inf ϖ _ _ b).mp hb |>.1
  obtain ⟨x, hx, hP⟩ :=
    (holds_rootFormula_iff_of_fieldInterpretation E ϖ b D.P (Sum.inl 0)).mp hroot
  have hv := rootField_valuation_le_one D h00 hP (mem_rootField_self x)
  rw [Fin.eq_zero i]
  let s : Fin 1 → Section2.Pointed K ϖ := ![b (Sum.inl 0)]
  have hone : (PtTerm.rvOne : LRVpt.Term (Fin 1)).realize s = (iRVOne : K) := by
    change Structure.funMap (L := LRV) (M := K) Fn.rvOne _ = _
    exact congrArg (Structure.funMap (L := LRV) (M := K) Fn.rvOne)
      (Subsingleton.elim _ (Fin.elim0 : Fin 0 → K))
  have hrv : (PtTerm.rv (Term.var (0 : Fin 1))).realize s = iRv (E.pack x) :=
    (Term.realize_functions_apply₁ (L := LRVpt) (M := Section2.Pointed K ϖ)
      (f := Sum.inl Fn.rvMap) (t := Term.var 0) (v := s)).trans (congrArg (iRv (M := K)) hx.symm)
  change (PtTerm.le PtTerm.rvOne (PtTerm.rv (Term.var (0 : Fin 1)))).Realize s
  refine (Formula.realize_rel₂ (L := LRVpt) (M := Section2.Pointed K ϖ)
    (R := Sum.inl Rel.rvLe) (t₁ := PtTerm.rvOne) (t₂ := PtTerm.rv (.var 0)) (v := s)).mpr ?_
  change iLe (M := K)
    ((PtTerm.rvOne : LRVpt.Term (Fin 1)).realize (M := Section2.Pointed K ϖ) s)
    ((PtTerm.rv (.var (0 : Fin 1))).realize (M := Section2.Pointed K ϖ) s)
  rw [hone, hrv, ← E.rvOne]
  apply (E.compare x 1).mpr
  simpa only [map_one] using hv

end SpecializingHK.PaperII.Section6
