import SpecializingHK.PaperII.Section4.Statements

/-!
# Paper II, Section 4: values of points defined over `𝕊_ϖ` lie in `ℤ · val(ϖ)`

This module proves `valuesInZPi_point : ValuesInZPi (⊤ : LRVpt.Formula (Fin 0 ⊕ Fin 0))`, without
using `HenselizationInput`: if a quantifier-free `L_RV(ϖ)`-formula `φ(z)` (`z` of sort `VF`, no
other parameters) defines a unique nonzero element `z` of `VF` in every model of `ACVFpt`, then
there is an integer `n` such that `val(z) = n · val(ϖ)` in every model of `ACVFpt`.

Route:
1. Present a model of `ACVFpt` concretely as `(VFRV v, ϖ₀)` with `ϖ₀ ≠ 0`, `v ϖ₀ < 1`, and `v`
   trivial on `ℚ`. Let `z₀` be the unique nonzero solution of `φ`.
2. By the quantifier-free normal form (`qf_normalForm`), `φ(x)` depends only on
   `rv(P_1(ϖ₀, x)), …, rv(P_r(ϖ₀, x))` for finitely many `P_i ∈ ℤ[ϖ, X]`. By continuity of
   polynomials and infinitude of valued neighbourhoods (`polynomial_close_nhds`,
   `infinite_valued_neighbourhood`), some `P_i(ϖ₀, X)` is a nonzero polynomial over `ℚ(ϖ₀)`
   vanishing at `z₀`, so `z₀` is algebraic over `ℚ(ϖ₀)`.
3. By `algebraic_value_power` and the `ϖ₀`-adic valuation on `ℚ(ϖ₀)` (`valuation_aeval_eq_leading`),
   there are `d ≠ 0` and `m : ℤ` with `v z₀ ^ d = v ϖ₀ ^ m`.
4. The sentence asserting that `φ` defines a unique `VF` element `z` and `v(z)^d = v(ϖ)^m` is
   `Downward`, so by `eventually_of_downward` it holds in every `L ∈ 𝔏` with `p_L` large. Taking
   `L = ℚ_p` with `p` large and a uniformizer `ϖ_L` (`ordZ L.carrier L.point = 1`), we get
   `d * ordZ L.carrier z_L = m`, so `m = d * n` for `n = ordZ L.carrier z_L`.
5. Hence `v z₀ = v ϖ₀ ^ n` in our concrete model of `ACVFpt`, and completeness of `ACVFpt`
   (`models_iff_of_ACVFpt`) transfers `∀ z ∈ VF, φ(z) → val(z) = n · val(ϖ)` to every model of
   `ACVFpt`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language Filter Topology
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecialTransformations.Section6

namespace SpecializingHK.PaperII.Section4

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

/-! ## General helpers -/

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

/-! ## Concrete semantics of RV power and valuation equations in `VFRV v` -/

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

/-! ## Step (a): Unique solutions of QF formulas are algebraic over `ℚ(ϖ)` -/

private theorem isAlgebraic_of_unique_qf {F Γ : Type} [Field F]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    {ϖ : F} (hϖ0 : ϖ ≠ 0) (hϖ1 : v ϖ < 1)
    (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)) (hφ : φ.IsQF) (z₀ : F)
    (hz₀ : Holds (Sum.inl ϖ : VFRV v) φ (mixedAssign v ![z₀] Fin.elim0))
    (huniq : ∀ z : F, Holds (Sum.inl ϖ : VFRV v) φ (mixedAssign v ![z] Fin.elim0) → z = z₀) :
    IsAlgebraic (Subfield.closure ({ϖ} : Set F)) z₀ := by
  classical
  obtain ⟨r, P, ψ, _, hψ⟩ := qf_normalForm φ hφ
  let E : Subfield F := Subfield.closure {ϖ}
  let ϖE : E := ⟨ϖ, Subfield.subset_closure (Set.mem_singleton ϖ)⟩
  let toPoly (R : MvPolynomial (Option (Fin 1)) ℤ) : Polynomial E :=
    MvPolynomial.aeval (fun o : Option (Fin 1) => o.elim (Polynomial.C ϖE) (fun _ => Polynomial.X)) R
  have eval_toPoly (R : MvPolynomial (Option (Fin 1)) ℤ) (x : F) :
      Polynomial.aeval x (toPoly R) = polyEval ϖ ![x] R := by
    let f₁ : MvPolynomial (Option (Fin 1)) ℤ →+* F :=
      (Polynomial.aeval x : Polynomial E →ₐ[E] F).toRingHom.comp
        (MvPolynomial.aeval (fun o : Option (Fin 1) =>
          o.elim (Polynomial.C ϖE) (fun _ => Polynomial.X))).toRingHom
    let f₂ : MvPolynomial (Option (Fin 1)) ℤ →+* F :=
      (MvPolynomial.eval (fun o : Option (Fin 1) => o.elim ϖ ![x])).comp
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
          rw [Fin.eq_zero i]
          simp only [f₁, f₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, Option.elim_some, Polynomial.aeval_X, MvPolynomial.map_X,
            MvPolynomial.eval_X, Matrix.cons_val_zero]
    exact congrArg (fun g => g R) hfg
  by_contra hnotalg
  have hnoRoot (i : Fin r) (hPi : toPoly (P i) ≠ 0) : Polynomial.aeval z₀ (toPoly (P i)) ≠ 0 :=
    fun hroot => hnotalg ⟨toPoly (P i), hPi, hroot⟩
  let _ : Valued F Γ := Valued.mk' v
  let Q (i : Fin r) : Polynomial F := (toPoly (P i)).map E.subtype
  have hQ_eval (i : Fin r) (x : F) : (Q i).eval x = polyEval ϖ ![x] (P i) := by
    rw [← eval_toPoly (P i) x]
    change Polynomial.eval₂ (RingHom.id F) x ((toPoly (P i)).map E.subtype) =
      Polynomial.eval₂ E.subtype x (toPoly (P i))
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
    have hrv : (fun i => RVCalc.rv v (polyEval ϖ ![x] (P i))) =
        (fun i => RVCalc.rv v (polyEval ϖ ![z₀] (P i))) := by
      funext i
      rw [← hQ_eval i x, ← hQ_eval i z₀]
      exact Set.mem_iInter.mp hx i
    have hψz₀ := (hψ v ϖ ![z₀] Fin.elim0).mp hz₀
    have hψx : Holds (Sum.inl ϖ : VFRV v) ψ
        (mixedAssign v Fin.elim0
          (Fin.append (fun i => RVCalc.rv v (polyEval ϖ ![x] (P i))) Fin.elim0)) := by
      rwa [hrv]
    exact Set.mem_singleton_iff.mpr (huniq x ((hψ v ϖ ![x] Fin.elim0).mpr hψx))
  exact hN_inf ((Set.finite_singleton z₀).subset hN_sub)

/-! ## Step (b): Value of an algebraic element over `ℚ(ϖ)` lies in `ℚ · val(ϖ)` -/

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

/-! ## Step (c): A concrete pointed model of `ACVFpt` and large local fields with uniformizers -/

private theorem exists_concrete_ACVFpt :
    ∃ (F Γ : Type) (_ : Field F) (_ : CharZero F) (_ : LinearOrderedCommGroupWithZero Γ)
      (v : Valuation F Γ) (ϖ : F),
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
  exact ⟨NativeField.VF M, Values.presentationType (M := M), inferInstance, hChar, inferInstance,
    v, ϖ, hres, hϖ0, hϖ1, hVFRV⟩

private theorem exists_large_local_uniformizer (N : ℕ) :
    ∃ L : PointedLocalField, N < L.p ∧ ordZ L.carrier L.point = 1 := by
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨π, hπ0, hπ1⟩ := exists_uniformizer (L := ℚ_[p])
  have hπlt : vL ℚ_[p] π < 1 := (vL_lt_one_iff hπ0).mpr (by rw [hπ1]; exact zero_lt_one)
  let w := vL ℚ_[p]
  let L : PointedLocalField := ⟨ℚ_[p], π, hπ0, hπlt⟩
  have hmem : (p : w.valuationSubring) ∈ IsLocalRing.maximalIdeal w.valuationSubring := by
    apply (Valuation.mem_maximalIdeal_iff _ w).mpr
    change w (w.valuationSubring.subtype (p : w.valuationSubring)) < 1
    rw [map_natCast]
    exact Padic.valuation_p_lt_one w
  have hz := (IsLocalRing.residue_eq_zero_iff (p : w.valuationSubring)).mpr hmem
  rw [map_natCast] at hz
  have hdvd : L.p ∣ p := (CharP.cast_eq_zero_iff _ L.p p).mp hz
  have he := (hp.dvd_iff_eq (p_prime L.carrier).ne_one).mp hdvd
  exact ⟨L, (show p = L.p from he) ▸ hpN, hπ1⟩

/-! ## Main theorem -/

/-- Over `𝕊_ϖ` (the point `B = ⊤`), every nonzero `VF` element defined by a quantifier-free
`L_RV(ϖ)`-formula has valuation in `ℤ · val(ϖ)`, with an integer multiple independent of the
model of `ACVFpt`. -/
theorem valuesInZPi_point : ValuesInZPi (⊤ : LRVpt.Formula (Fin 0 ⊕ Fin 0)) := by
  intro φ hφ hdef
  -- Drop the empty parameter variables `Fin 0 ⊕ Fin 0`.
  let drop : (Fin 0 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0) → Fin 1 ⊕ Fin 0 :=
    Sum.elim (Sum.elim Fin.elim0 Fin.elim0) id
  let φ₁ : LRVpt.Formula (Fin 1 ⊕ Fin 0) := φ.relabel drop
  have hφ₁ : φ₁.IsQF := isQF_relabel hφ drop
  have hφ₁_iff {K : Type} [LRV.Structure K] (ϖ : K) (b : Fin 0 ⊕ Fin 0 → K) (z : Fin 1 → K) :
      Holds ϖ φ₁ (Sum.elim z Fin.elim0) ↔ Holds ϖ φ (Sum.elim b (Sum.elim z Fin.elim0)) := by
    rw [holds_relabel_pt]
    have hcomp : Sum.elim z Fin.elim0 ∘ drop = Sum.elim b (Sum.elim z Fin.elim0) := by
      funext i
      rcases i with (i | i) | (i | i)
      · exact i.elim0
      · exact i.elim0
      · rfl
      · exact i.elim0
    rw [hcomp]
  -- Step 1: Work in a concrete model `(VFRV v, ϖ₀)` of `ACVFpt`.
  obtain ⟨F, Γ, _, _, _, v, ϖ₀, hres, hϖ₀, hϖ₀1, hACVFpt⟩ := exists_concrete_ACVFpt
  let b₀ : Fin 0 ⊕ Fin 0 → VFRV v := Sum.elim Fin.elim0 Fin.elim0
  have hb₀_sorted : IsSorted b₀ := ⟨fun i => i.elim0, fun j => j.elim0⟩
  have hb₀_top : Holds (Sum.inl ϖ₀ : VFRV v) (⊤ : LRVpt.Formula (Fin 0 ⊕ Fin 0)) b₀ :=
    Formula.realize_top.mpr trivial
  obtain ⟨zVec, hzVec_nz, hzVec_holds, hzVec_uniq⟩ :=
    hdef (VFRV v) (Sum.inl ϖ₀) hACVFpt b₀ hb₀_sorted hb₀_top
  obtain ⟨z₀, hz₀_eq⟩ := ACVFQE.Models.ConcreteValued.of_vf v _ (hzVec_nz 0).1
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0
    apply (hzVec_nz 0).2
    rw [hz₀_eq, h0, ACVFQE.Models.ConcreteValued.vfZero_eq]
  have hzVec_eq : zVec = ![Sum.inl z₀] := by
    funext i
    rw [Fin.eq_zero i]
    exact hz₀_eq
  have hz₀_holds : Holds (Sum.inl ϖ₀ : VFRV v) φ₁ (mixedAssign v ![z₀] Fin.elim0) := by
    have hmix : mixedAssign v ![z₀] Fin.elim0 = Sum.elim zVec Fin.elim0 := by
      rw [hzVec_eq]
      funext i
      rcases i with i | j
      · rw [Fin.eq_zero i]; rfl
      · exact j.elim0
    rw [hmix, hφ₁_iff _ b₀]
    exact hzVec_holds
  have hz₀_uniq : ∀ z : F,
      Holds (Sum.inl ϖ₀ : VFRV v) φ₁ (mixedAssign v ![z] Fin.elim0) → z = z₀ := by
    intro z hz
    have hmix : mixedAssign v ![z] Fin.elim0 = Sum.elim ![Sum.inl z] Fin.elim0 := by
      funext i
      rcases i with i | j
      · rw [Fin.eq_zero i]; rfl
      · exact j.elim0
    rw [hmix, hφ₁_iff _ b₀] at hz
    have heq := hzVec_uniq ![Sum.inl z]
      (fun i => by rw [Fin.eq_zero i]; exact ACVFQE.Models.ConcreteValued.vf_inl v z) hz
    have h0 := congrFun heq 0
    rw [hzVec_eq] at h0
    exact Sum.inl.inj h0
  -- Step 2 & 3: `z₀` is algebraic over `ℚ(ϖ₀)`, so `v z₀ ^ d = v ϖ₀ ^ m`.
  have halg := isAlgebraic_of_unique_qf v hϖ₀ hϖ₀1 φ₁ hφ₁ z₀ hz₀_holds hz₀_uniq
  obtain ⟨d, m, hd, hvpow⟩ := value_pow_eq_pi_zpow v hres hϖ₀ hϖ₀1 hz₀_ne halg
  -- Step 4: Transfer `∃! z, φ₁(z)` and `∀ z, φ₁(z) → v(z)^d = v(ϖ)^m` to local fields.
  let ψdm : LRVpt.Formula (Fin 1 ⊕ Fin 0) := (valPowEqPiPowF d m).relabel Sum.inl
  have hψdm : ψdm.IsQF := isQF_relabel (valPowEqPiPowF_isQF d m) Sum.inl
  let σ : LRVpt.Sentence :=
    exUniqueT (φ₁.relabel Sum.inr) ⊓ allT ((φ₁.imp ψdm).relabel Sum.inr)
  have hσ_down : Downward σ :=
    (downward_exUniqueT (isQF_relabel hφ₁ Sum.inr)).inf
      (downward_of_isQF (isQF_relabel (hφ₁.imp hψdm) Sum.inr)).allT
  have hσ_acvf : Models (Sum.inl ϖ₀ : VFRV v) σ := by
    apply (models_iff_holds_elim (Sum.inl ϖ₀ : VFRV v) σ).mpr
    refine (holds_inf (Sum.inl ϖ₀ : VFRV v) _ _ Empty.elim).mpr ⟨?_, ?_⟩
    · refine (holds_exUniqueT (Sum.inl ϖ₀ : VFRV v) (φ₁.relabel Sum.inr) Empty.elim).mpr ?_
      have hz₀_sorted : IsSorted (mixedAssign v ![z₀] Fin.elim0) :=
        ⟨fun i => ACVFQE.Models.ConcreteValued.vf_inl v (![z₀] i), fun j => j.elim0⟩
      refine ⟨⟨mixedAssign v ![z₀] Fin.elim0, hz₀_sorted⟩, ?_, ?_⟩
      · exact (holds_relabel_pt (Sum.inl ϖ₀ : VFRV v) φ₁ Sum.inr _).mpr
          (by rwa [Sum.elim_comp_inr])
      · intro s hs
        have hs' : Holds (Sum.inl ϖ₀ : VFRV v) φ₁ s.val := by
          have := (holds_relabel_pt (Sum.inl ϖ₀ : VFRV v) φ₁ Sum.inr _).mp hs
          rwa [Sum.elim_comp_inr] at this
        obtain ⟨z, hz⟩ := ACVFQE.Models.ConcreteValued.of_vf v _ (s.property.1 0)
        have hs_eq : s.val = mixedAssign v ![z] Fin.elim0 := by
          funext i
          rcases i with i | j
          · rw [Fin.eq_zero i]; exact hz
          · exact j.elim0
        rw [hs_eq] at hs'
        have hzz₀ : z = z₀ := hz₀_uniq z hs'
        exact Subtype.ext (hs_eq.trans (by rw [hzz₀]))
    · refine (holds_allT (Sum.inl ϖ₀ : VFRV v) ((φ₁.imp ψdm).relabel Sum.inr) Empty.elim).mpr ?_
      intro s hs
      rw [holds_relabel_pt, Sum.elim_comp_inr, holds_imp]
      intro hφs
      obtain ⟨z, hz⟩ := ACVFQE.Models.ConcreteValued.of_vf v _ (hs.1 0)
      have hs_eq : s = mixedAssign v ![z] Fin.elim0 := by
        funext i
        rcases i with i | j
        · rw [Fin.eq_zero i]; exact hz
        · exact j.elim0
      rw [hs_eq] at hφs ⊢
      have hzz₀ : z = z₀ := hz₀_uniq z hφs
      rw [hzz₀]
      change Holds (Sum.inl ϖ₀ : VFRV v) ((valPowEqPiPowF d m).relabel Sum.inl) _
      rw [holds_relabel_pt]
      have hcomp : mixedAssign v ![z₀] Fin.elim0 ∘ Sum.inl = ![Sum.inl z₀] := by
        funext i; rw [Fin.eq_zero i]; rfl
      rw [hcomp]
      exact (holds_valPowEqPiPowF_vfrv v ϖ₀ hϖ₀ d m z₀).mpr hvpow
  obtain ⟨N, hN⟩ := eventually_of_downward hσ_down hACVFpt hσ_acvf
  obtain ⟨L, hLp, hLord⟩ := exists_large_local_uniformizer N
  have hLσ : Holds L.pt σ Empty.elim := (models_iff_holds_elim L.pt σ).mp (hN L hLp)
  obtain ⟨hLex, hLall⟩ := (holds_inf L.pt _ _ Empty.elim).mp hLσ
  obtain ⟨⟨zL, tL⟩, hzL_holds, _⟩ :=
    (PointedLocalField.holds_exUniqueT L (φ₁.relabel Sum.inr) Empty.elim).mp hLex
  dsimp only at hzL_holds
  rw [holds_relabel_pt, Sum.elim_comp_inr] at hzL_holds
  have hLimp := (PointedLocalField.holds_allT L ((φ₁.imp ψdm).relabel Sum.inr) Empty.elim).mp
    hLall zL tL
  rw [holds_relabel_pt, Sum.elim_comp_inr, holds_imp] at hLimp
  have hLψ : Holds L.pt ψdm (L.assign zL tL) := hLimp hzL_holds
  rw [holds_relabel_pt] at hLψ
  have hcompL : L.assign zL tL ∘ Sum.inl = ![Sum.inl (zL 0)] := by
    funext i; rw [Fin.eq_zero i]; rfl
  rw [hcompL] at hLψ
  have hvL_pow : vL L.carrier (zL 0) ^ d = vL L.carrier L.point ^ m :=
    (holds_valPowEqPiPowF_vfrv (vL L.carrier) L.point L.isPoint.1 d m (zL 0)).mp hLψ
  have hzL0 : zL 0 ≠ 0 := by
    intro h0
    have hne : vL L.carrier L.point ^ m ≠ 0 :=
      zpow_ne_zero m ((vL L.carrier).ne_zero_iff.mpr L.isPoint.1)
    rw [h0, map_zero, zero_pow hd] at hvL_pow
    exact hne hvL_pow.symm
  let n : ℤ := ordZ L.carrier (zL 0)
  have hdn : (d : ℤ) * n = m := by
    cases m with
    | ofNat e =>
      have hv_eq : vL L.carrier (zL 0 ^ d) = vL L.carrier (L.point ^ e) := by
        simpa only [map_pow, Int.ofNat_eq_natCast, zpow_natCast] using hvL_pow
      have hord := (vL_eq_iff (pow_ne_zero d hzL0) (pow_ne_zero e L.isPoint.1)).mp hv_eq
      rw [ordZ_pow, ordZ_pow, hLord, mul_one] at hord
      exact hord
    | negSucc e =>
      have hv_one : vL L.carrier (zL 0 ^ d * L.point ^ (e + 1)) = 1 := by
        rw [map_mul, map_pow, map_pow, hvL_pow, zpow_negSucc,
          inv_mul_cancel₀ (pow_ne_zero _ ((vL L.carrier).ne_zero_iff.mpr L.isPoint.1))]
      have hord := (vL_eq_one_iff
        (mul_ne_zero (pow_ne_zero d hzL0) (pow_ne_zero _ L.isPoint.1))).mp hv_one
      rw [ordZ_mul (pow_ne_zero d hzL0) (pow_ne_zero _ L.isPoint.1),
        ordZ_pow, ordZ_pow, hLord, mul_one] at hord
      rw [Int.negSucc_eq]
      exact eq_neg_of_add_eq_zero_left hord
  -- Step 5: Deduce `v z₀ = v ϖ₀ ^ n` and transfer to every model of `ACVFpt`.
  have hv_eq : v z₀ = v ϖ₀ ^ n := by
    apply (pow_left_inj₀ zero_le zero_le hd).mp
    rw [hvpow, ← hdn, mul_comm, zpow_mul, zpow_natCast]
  refine ⟨n, ?_⟩
  let τ : LRVpt.Sentence :=
    allT ((φ₁.imp ((valEqPiPowF n).relabel Sum.inl)).relabel Sum.inr)
  have hτ_acvf : Models (Sum.inl ϖ₀ : VFRV v) τ := by
    apply (models_iff_holds_elim (Sum.inl ϖ₀ : VFRV v) τ).mpr
    refine (holds_allT (Sum.inl ϖ₀ : VFRV v) _ Empty.elim).mpr fun s hs => ?_
    rw [holds_relabel_pt, Sum.elim_comp_inr, holds_imp]
    intro hφs
    obtain ⟨z, hz⟩ := ACVFQE.Models.ConcreteValued.of_vf v _ (hs.1 0)
    have hs_eq : s = mixedAssign v ![z] Fin.elim0 := by
      funext i
      rcases i with i | j
      · rw [Fin.eq_zero i]; exact hz
      · exact j.elim0
    rw [hs_eq] at hφs ⊢
    have hzz₀ : z = z₀ := hz₀_uniq z hφs
    rw [hzz₀, holds_relabel_pt]
    have hcomp : mixedAssign v ![z₀] Fin.elim0 ∘ Sum.inl = ![Sum.inl z₀] := by
      funext i; rw [Fin.eq_zero i]; rfl
    rw [hcomp]
    exact (holds_valEqPiPowF_vfrv v ϖ₀ hϖ₀ n z₀).mpr hv_eq
  intro K _ ϖ hK b _ _ z hz hφz
  have hKτ : Holds ϖ τ Empty.elim :=
    (models_iff_holds_elim ϖ τ).mp ((models_iff_of_ACVFpt hACVFpt hK τ).mp hτ_acvf)
  have hKimp := (holds_allT ϖ _ Empty.elim).mp hKτ (Sum.elim ![z] Fin.elim0)
    ⟨fun i => by rw [Fin.eq_zero i]; exact hz, fun j => j.elim0⟩
  rw [holds_relabel_pt, Sum.elim_comp_inr, holds_imp] at hKimp
  have hφ₁z : Holds ϖ φ₁ (Sum.elim ![z] Fin.elim0) := by
    rw [hφ₁_iff ϖ b (![z])]
    have hfun : (fun _ : Fin 1 => z) = ![z] := by
      funext i; rw [Fin.eq_zero i]; rfl
    rwa [← hfun]
  have hval := hKimp hφ₁z
  rw [holds_relabel_pt, Sum.elim_comp_inl] at hval
  exact hval

end SpecializingHK.PaperII.Section4
