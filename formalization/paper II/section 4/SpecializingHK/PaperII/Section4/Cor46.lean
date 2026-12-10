import SpecializingHK.PaperII.Section4.Statements

/-!
# Paper II, Section 4: Corollary 4.6 (family form and rationality)

This module proves:
* `cor46Family_of`: the family form of Corollary 4.6 (`Cor46Family`) from Corollary 4.3 (`Cor43`)
  and Fact 4.5 (`Fact45`);
* `cor46_of`: Corollary 4.6 (`Cor46`), including the rationality clause, from `Cor46Family` and
  `ValuesInZPi ⊤`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal ValuativeRel
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer

namespace SpecializingHK.PaperII.Section4

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

/-! ## Section 1: Model-theoretic helpers and transfer -/

private theorem holds_relabel_local {K α β : Type} [LRV.Structure K] (ϖ : K)
    (φ : LRVpt.Formula α) (g : α → β) (s : β → K) :
    Holds ϖ (φ.relabel g) s ↔ Holds ϖ φ (s ∘ g) :=
  Formula.realize_relabel (M := Section2.Pointed K ϖ)

private theorem holds_inf_local {K α : Type} [LRV.Structure K] (ϖ : K)
    (φ ψ : LRVpt.Formula α) (s : α → K) :
    Holds ϖ (φ ⊓ ψ) s ↔ Holds ϖ φ s ∧ Holds ϖ ψ s :=
  Formula.realize_inf (M := Section2.Pointed K ϖ)

private theorem holds_imp_local {K α : Type} [LRV.Structure K] (ϖ : K)
    (φ ψ : LRVpt.Formula α) (s : α → K) :
    Holds ϖ (φ.imp ψ) s ↔ (Holds ϖ φ s → Holds ϖ ψ s) :=
  Formula.realize_imp (M := Section2.Pointed K ϖ)

private theorem holds_iInf_local {K α : Type} [LRV.Structure K] (ϖ : K) {ι : Type} [Finite ι]
    (f : ι → LRVpt.Formula α) (s : α → K) :
    Holds ϖ (Formula.iInf f) s ↔ ∀ i, Holds ϖ (f i) s :=
  Formula.realize_iInf (M := Section2.Pointed K ϖ)

private theorem holds_top_local {K α : Type} [LRV.Structure K] (ϖ : K) (s : α → K) :
    Holds ϖ ⊤ s :=
  (Formula.realize_top (M := Section2.Pointed K ϖ) (v := Section2.Pointed.mk ϖ ∘ s)).mpr trivial

private theorem holds_equal_var_local {K α : Type} [LRV.Structure K] (ϖ : K)
    (i j : α) (s : α → K) :
    Holds ϖ ((Term.var i).equal (Term.var j)) s ↔ s i = s j :=
  Formula.realize_equal (M := Section2.Pointed K ϖ) (t₁ := Term.var i) (t₂ := Term.var j)
    (x := Section2.Pointed.mk ϖ ∘ s)

private theorem holds_of_models_local {K : Type} [LRV.Structure K] (ϖ : K) (σ : LRVpt.Sentence)
    (a : Empty → K) (h : Models ϖ σ) : Holds ϖ σ a :=
  (congrArg (Formula.Realize (M := Section2.Pointed K ϖ) σ) (Subsingleton.elim _ _)).mp h

private theorem pointed_reduct_structure_eq (M : Type) [S : LRVpt.Structure M] :
    letI := incl.reduct M
    let ϖ : M := LRV.con ()
    (inferInstance : LRVpt.Structure (Section2.Pointed M ϖ)) = S := by
  cases S with
  | mk f r =>
    change Structure.mk _ _ = Structure.mk f r
    apply Structure.ext
    · funext n F x
      cases F with
      | inl F => rfl
      | inr F =>
        cases n with
        | zero =>
          cases F
          exact congrArg (f (n := 0) (Sum.inr ())) (Subsingleton.elim _ x)
        | succ n => exact isEmptyElim F
    · funext n R x
      cases R with
      | inl R => rfl
      | inr R => exact isEmptyElim R

private theorem exists_model_ACVFpt :
    ∃ (U : Type) (_ : LRV.Structure U) (ϖU : U), ModelsTheory ϖU ACVFpt := by
  obtain ⟨M⟩ := acvfpt_isComplete.1
  let _ : LRV.Structure M.Carrier := incl.reduct M.Carrier
  let ϖ : M.Carrier := LRV.con ()
  have hS : (inferInstance : LRVpt.Structure (Section2.Pointed M.Carrier ϖ)) = M.struc :=
    pointed_reduct_structure_eq M.Carrier
  refine ⟨M.Carrier, inferInstance, ϖ, ?_⟩
  exact Eq.mpr (congrArg (fun S => @Theory.Model _ M.Carrier S ACVFpt) hS) M.is_model

private theorem point_subst_isQF_local {α β : Type} {n : ℕ} {ψ : LRV.BoundedFormula α n}
    (hψ : ψ.IsQF) (f : α ⊕ Fin n → LRVpt.Term β) :
    ((incl.onFormula ψ.toFormula).subst f).IsQF := by
  induction hψ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ h₁ h₂ => exact h₁.imp h₂

/-- Uniform quantifier elimination for `L_RV(ϖ)`-formulas across all models of `ACVFpt`. -/
private theorem pointedQE_ACVFpt {α : Type} (φ : LRVpt.Formula α) :
    ∃ ψ : LRVpt.Formula α, ψ.IsQF ∧
      ∀ (M : Type) [LRV.Structure M] (ϖ : M), ModelsTheory ϖ ACVFpt →
        ∀ x : α → M, Holds ϖ ψ x ↔ Holds ϖ φ x := by
  let θ : LRV.Formula (Unit ⊕ α) := BoundedFormula.constantsVarsEquiv φ
  obtain ⟨χ, hχ, hqe⟩ := LocalAssembly.fullQE (Unit ⊕ α) 0 θ
  let f : (Unit ⊕ α) ⊕ Fin 0 → LRVpt.Term α :=
    Sum.elim (Sum.elim (fun _ => tPt) Term.var) Fin.elim0
  refine ⟨(incl.onFormula χ.toFormula).subst f, point_subst_isQF_local hχ f,
    fun M _ ϖ hM x => ?_⟩
  let x' : α → Section2.Pointed M ϖ := Section2.Pointed.mk ϖ ∘ x
  change ((incl.onBoundedFormula χ.toFormula).subst f).Realize
    (M := Section2.Pointed M ϖ) x' default ↔ φ.Realize (M := Section2.Pointed M ϖ) x'
  rw [BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
  have he : (fun i => (f i).realize (M := Section2.Pointed M ϖ) x') =
      Sum.elim (Sum.elim (fun _ => ϖ) x) Fin.elim0 := by
    funext i
    rcases i with (i | i) | i
    · rfl
    · rfl
    · exact i.elim0
  rw [he]
  change χ.toFormula.Realize (M := M) (Sum.elim (Sum.elim (fun _ => ϖ) x) Fin.elim0) ↔ _
  rw [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact (hqe M (canonicalACVF_of_ACVFpt hM) _ Fin.elim0).symm.trans
    (BoundedFormula.realize_constantsVarsEquiv (M := Section2.Pointed M ϖ) (φ := φ)
      (v := x') (xs := default))

private theorem isQF_iInf {α : Type} {n : ℕ} (f : Fin n → LRVpt.Formula α)
    (hf : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  have hfold (l : List (Fin n)) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons i l ih => exact (hf i).inf ih
  exact hfold _

private theorem isQF_vrvEqF {α : Type} (s t : LRVpt.Term α) : (vrvEqF s t).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem isQF_valEqPiPowF (n : ℤ) : (valEqPiPowF n).IsQF := by
  cases n <;> exact isQF_vrvEqF _ _

private theorem nsmul_coe_withTop (k : ℕ) (a : ℤ) :
    k • (a : WithTop ℤ) = (((k : ℤ) * a : ℤ) : WithTop ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ih, ← WithTop.coe_add]
    congr 1
    push_cast
    ring

private theorem vrv_rvOne_local (L : PointedLocalField) :
    vrv L.carrier (some (1 : RVLUnit L.carrier)) = (0 : WithTop ℤ) := by
  have h := vrvZ_rv (L := L.carrier) one_ne_zero (ACVFQE.Models.ConcreteValued.rv_one (vL L.carrier))
  simp only [ordZ_one] at h
  exact congrArg (fun n : ℤ => (n : WithTop ℤ)) h

private theorem vrv_rvMul_local (L : PointedLocalField) (r s : L.RV) :
    vrv L.carrier (RVCalc.rvMul (vL L.carrier) r s) = vrv L.carrier r + vrv L.carrier s := by
  cases r with
  | none =>
    simp [RVCalc.rvMul, vrv]
  | some r =>
    cases s with
    | none =>
      simp [RVCalc.rvMul, vrv]
    | some s =>
      change (vrvZ L.carrier (r * s) : WithTop ℤ) =
        (vrvZ L.carrier r : WithTop ℤ) + (vrvZ L.carrier s : WithTop ℤ)
      rw [vrvZ_mul, WithTop.coe_add]

private theorem vrv_eq_of_val_eq (L : PointedLocalField) (u v : L.RV)
    (h : RVCalc.vrv (vL L.carrier) u = RVCalc.vrv (vL L.carrier) v) :
    vrv L.carrier u = vrv L.carrier v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v =>
      obtain ⟨y, hy, hrv⟩ := RVCalc.rv_surjective (vL L.carrier) v
      rw [← hrv, RVCalc.vrv_rv] at h
      exact (((vL L.carrier).ne_zero_iff.mpr hy) h.symm).elim
  | some u =>
    obtain ⟨x, hx, hux⟩ := RVCalc.rv_surjective (vL L.carrier) u
    cases v with
    | none =>
      rw [← hux, RVCalc.vrv_rv] at h
      exact (((vL L.carrier).ne_zero_iff.mpr hx) h).elim
    | some v =>
      obtain ⟨y, hy, hvy⟩ := RVCalc.rv_surjective (vL L.carrier) v
      rw [← hux, ← hvy, RVCalc.vrv_rv, RVCalc.vrv_rv] at h
      change (vrvZ L.carrier u : WithTop ℤ) = (vrvZ L.carrier v : WithTop ℤ)
      rw [vrvZ_rv hx hux, vrvZ_rv hy hvy, (vL_eq_iff hx hy).mp h]

private theorem realize_rvMulT (L : PointedLocalField) {α : Type} (a : α → L.K)
    (u v : LRVpt.Term α) (r s : L.RV)
    (hu : u.realize (M := Section2.Pointed L.K L.pt) a = Sum.inr r)
    (hv : v.realize (M := Section2.Pointed L.K L.pt) a = Sum.inr s) :
    (rvMulT u v).realize (M := Section2.Pointed L.K L.pt) a =
      Sum.inr (RVCalc.rvMul (vL L.carrier) r s) := by
  have h := Term.realize_functions_apply₂ (L := LRVpt) (M := Section2.Pointed L.K L.pt)
    (f := Sum.inl Fn.rvMul) (t₁ := u) (t₂ := v) (v := a)
  change (rvMulT u v).realize (M := Section2.Pointed L.K L.pt) a =
    Section2.Pointed.mk L.pt (iRVMul (M := L.K) (u.realize (M := Section2.Pointed L.K L.pt) a)
      (v.realize (M := Section2.Pointed L.K L.pt) a)) at h
  exact h.trans ((congrArg₂ (fun x y : Section2.Pointed L.K L.pt =>
    Section2.Pointed.mk L.pt (iRVMul (M := L.K) x y)) hu hv).trans
      (ACVFQE.Models.ConcreteValued.rvMul_eq (vL L.carrier) r s))

private theorem realize_rvPowT (L : PointedLocalField) {α : Type} (a : α → L.K)
    (u : LRVpt.Term α) (r : L.RV)
    (hu : u.realize (M := Section2.Pointed L.K L.pt) a = Sum.inr r) (e : ℕ) :
    ∃ s : L.RV, (rvPowT u e).realize (M := Section2.Pointed L.K L.pt) a = Sum.inr s ∧
      vrv L.carrier s = e • vrv L.carrier r := by
  induction e with
  | zero =>
    exact ⟨some 1, ACVFQE.Models.ConcreteValued.rvOne_eq (vL L.carrier),
      by rw [zero_nsmul, vrv_rvOne_local]⟩
  | succ e ih =>
    obtain ⟨s, hs, hsord⟩ := ih
    exact ⟨_, realize_rvMulT L a _ _ s r hs hu,
      by rw [vrv_rvMul_local, hsord, succ_nsmul]⟩

private theorem holds_ptLe_local (L : PointedLocalField) {α : Type} (a : α → L.K)
    (u v : LRVpt.Term α) (r s : L.RV)
    (hu : u.realize (M := Section2.Pointed L.K L.pt) a = Sum.inr r)
    (hv : v.realize (M := Section2.Pointed L.K L.pt) a = Sum.inr s) :
    Holds L.pt (PtTerm.le u v) a ↔
      RVCalc.vrv (vL L.carrier) s ≤ RVCalc.vrv (vL L.carrier) r := by
  have h : Holds L.pt (PtTerm.le u v) a ↔
      iLe (M := L.K) (u.realize (M := Section2.Pointed L.K L.pt) a)
        (v.realize (M := Section2.Pointed L.K L.pt) a) :=
    Formula.realize_rel₂ (L := LRVpt) (M := Section2.Pointed L.K L.pt)
      (R := Sum.inl Rel.rvLe) (t₁ := u) (t₂ := v) (v := a)
  exact h.trans ((Iff.of_eq (congrArg₂ (fun x y : Section2.Pointed L.K L.pt => iLe (M := L.K) x y)
    hu hv)).trans (ACVFQE.Models.ConcreteValued.le_inr (vL L.carrier) r s))

private theorem holds_vrvEqF_local (L : PointedLocalField) {α : Type} (a : α → L.K)
    (u v : LRVpt.Term α) (r s : L.RV)
    (hu : u.realize (M := Section2.Pointed L.K L.pt) a = Sum.inr r)
    (hv : v.realize (M := Section2.Pointed L.K L.pt) a = Sum.inr s)
    (h : Holds L.pt (vrvEqF u v) a) :
    vrv L.carrier r = vrv L.carrier s := by
  obtain ⟨h1, h2⟩ := (holds_inf_local L.pt _ _ a).mp h
  have hle1 := (holds_ptLe_local L a u v r s hu hv).mp h1
  have hle2 := (holds_ptLe_local L a v u s r hv hu).mp h2
  exact vrv_eq_of_val_eq L r s (le_antisymm hle2 hle1)

private theorem realize_ptRv_var0 (L : PointedLocalField) (x : L.carrier) :
    (PtTerm.rv (Term.var (0 : Fin 1))).realize (M := Section2.Pointed L.K L.pt)
      (![Sum.inl x] : Fin 1 → L.K) = Sum.inr (rvL L.carrier x) := by
  have h := Term.realize_functions_apply₁ (L := LRVpt) (M := Section2.Pointed L.K L.pt)
    (f := Sum.inl Fn.rvMap) (t := Term.var (0 : Fin 1)) (v := (![Sum.inl x] : Fin 1 → L.K))
  exact h.trans (ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) x)

private theorem realize_ptRv_tPt (L : PointedLocalField) {α : Type} (a : α → L.K) :
    (PtTerm.rv tPt).realize (M := Section2.Pointed L.K L.pt) a = Sum.inr (rvL L.carrier L.point) := by
  have h := Term.realize_functions_apply₁ (L := LRVpt) (M := Section2.Pointed L.K L.pt)
    (f := Sum.inl Fn.rvMap) (t := tPt) (v := a)
  exact h.trans (ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) L.point)

private theorem ordZ_of_holds_valEqPiPowF (L : PointedLocalField) (n : ℤ) {x : L.carrier}
    (hx : x ≠ 0) (h : Holds L.pt (valEqPiPowF n) ![Sum.inl x]) :
    ordZ L.carrier x = n * ordZ L.carrier L.point := by
  have hx_rv := realize_ptRv_var0 L x
  have hpt_rv := realize_ptRv_tPt L (![Sum.inl x] : Fin 1 → L.K)
  have hvx : vrv L.carrier (rvL L.carrier x) = (ordZ L.carrier x : WithTop ℤ) := by
    rw [vrv_rv, ord_of_ne_zero hx]
  have hvpt : vrv L.carrier (rvL L.carrier L.point) = (ordZ L.carrier L.point : WithTop ℤ) := by
    rw [vrv_rv, ord_of_ne_zero L.isPoint.1]
  cases n with
  | ofNat e =>
    obtain ⟨s, hs, hsord⟩ := realize_rvPowT L (![Sum.inl x] : Fin 1 → L.K) _ _ hpt_rv e
    have heq := holds_vrvEqF_local L _ _ _ _ _ hx_rv hs h
    rw [hvx, hsord, hvpt, nsmul_coe_withTop] at heq
    exact WithTop.coe_eq_coe.mp heq
  | negSucc e =>
    obtain ⟨s, hs, hsord⟩ := realize_rvPowT L (![Sum.inl x] : Fin 1 → L.K) _ _ hpt_rv (e + 1)
    have hmul := realize_rvMulT L (![Sum.inl x] : Fin 1 → L.K) _ _ _ _ hx_rv hs
    have hone : (PtTerm.rvOne : LRVpt.Term (Fin 1)).realize (M := Section2.Pointed L.K L.pt)
        (![Sum.inl x] : Fin 1 → L.K) = Sum.inr (some 1) :=
      ACVFQE.Models.ConcreteValued.rvOne_eq (vL L.carrier)
    have heq := holds_vrvEqF_local L _ _ _ _ _ hmul hone h
    rw [vrv_rvMul_local, hvx, hsord, hvpt, vrv_rvOne_local, nsmul_coe_withTop,
      ← WithTop.coe_add] at heq
    have hsum : ordZ L.carrier x + ((e + 1 : ℕ) : ℤ) * ordZ L.carrier L.point = 0 :=
      WithTop.coe_eq_coe.mp heq
    push_cast at hsum
    rw [Int.negSucc_eq]
    linarith

private theorem vL_le_one_of_holds_integral (L : PointedLocalField) (x : L.carrier)
    (h : Holds L.pt (PtTerm.le PtTerm.rvOne (PtTerm.rv (Term.var (0 : Fin 1)))) ![Sum.inl x]) :
    vL L.carrier x ≤ 1 := by
  have hone : (PtTerm.rvOne : LRVpt.Term (Fin 1)).realize (M := Section2.Pointed L.K L.pt)
      (![Sum.inl x] : Fin 1 → L.K) = Sum.inr (some 1) :=
    ACVFQE.Models.ConcreteValued.rvOne_eq (vL L.carrier)
  have hle := (holds_ptLe_local L (![Sum.inl x] : Fin 1 → L.K) _ _ _ _
    hone (realize_ptRv_var0 L x)).mp h
  simpa only [RVCalc.vrv_rv, ACVFQE.Models.ConcreteValued.value_one] using hle

/-- From `ValuesInZPi B` and `D.Valid ⊤`, obtain the fixed integer valuation tuple `n : Fin D.r → ℤ`
and a residue-characteristic cutoff `N` above which `D.expL L b = n` for uniformizers `ϖ_L` and
`b ∈ B(L)`. -/
private theorem transfer_expL_eq {p l : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0)) (hB : B.IsQF)
    (hVal : ValuesInZPi B) (D : UnifTerm p l) (hD : D.Valid ⊤) :
    ∃ (n : Fin D.r → ℤ) (N : ℕ), ∀ L : PointedLocalField, N < L.p →
      ordZ L.carrier L.point = 1 → ∀ b : Fin p → L.carrier, L.HoldsAt B b Fin.elim0 →
        DefinesNonzeroVFL D.c L (L.assign b Fin.elim0) → D.expL L b = n := by
  -- Step 1: for each coordinate `j : Fin D.r`, apply `ValuesInZPi B` to a QF formula for `c_j(b)`.
  have hcoord : ∀ j : Fin D.r, ∃ n_j : ℤ,
      ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
        ∀ b : Fin p ⊕ Fin 0 → K, IsSorted b → Holds ϖ B b →
          ∀ z : Fin D.r → K, (∀ k, iVF (z k)) →
            Holds ϖ D.c (Sum.elim b (Sum.elim z Fin.elim0)) →
              Holds ϖ (valEqPiPowF n_j) ![z j] := by
    intro j
    let liftC : ((Fin p ⊕ Fin 0) ⊕ (Fin D.r ⊕ Fin 0)) →
        ((Fin p ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0)) ⊕ (Fin D.r ⊕ Fin 0) :=
      Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
    let eqCoord : LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0)) ⊕ (Fin D.r ⊕ Fin 0)) :=
      (Term.var (Sum.inl (Sum.inr (Sum.inl 0)))).equal (Term.var (Sum.inr (Sum.inl j)))
    let φ_j : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0)) :=
      exT (D.c.relabel liftC ⊓ eqCoord)
    obtain ⟨ψ_j, hψ_qf, hψ_iff⟩ := pointedQE_ACVFpt φ_j
    have hφ_holds {K : Type} [LRV.Structure K] (ϖ : K) (b : Fin p ⊕ Fin 0 → K) (z₀ : Fin 1 → K) :
        Holds ϖ φ_j (Sum.elim b (Sum.elim z₀ Fin.elim0)) ↔
          ∃ z : Fin D.r → K, (∀ k, iVF (z k)) ∧
            Holds ϖ D.c (Sum.elim b (Sum.elim z Fin.elim0)) ∧ z₀ 0 = z j := by
      rw [show φ_j = exT (D.c.relabel liftC ⊓ eqCoord) from rfl, holds_exT]
      constructor
      · rintro ⟨w, hw_sort, hw⟩
        obtain ⟨hc, heq⟩ := (holds_inf_local ϖ _ _ _).mp hw
        have hcomp : Sum.elim (Sum.elim b (Sum.elim z₀ Fin.elim0)) w ∘ liftC =
            Sum.elim b (Sum.elim (w ∘ Sum.inl) Fin.elim0) := by
          funext idx
          rcases idx with (idx | idx) | (idx | idx)
          · rfl
          · exact Fin.elim0 idx
          · rfl
          · exact Fin.elim0 idx
        have hc' : Holds ϖ D.c (Sum.elim b (Sum.elim (w ∘ Sum.inl) Fin.elim0)) := by
          have := (holds_relabel_local ϖ D.c liftC _).mp hc
          rwa [hcomp] at this
        have heq' : z₀ 0 = w (Sum.inl j) := by
          simpa only [Sum.elim_inl, Sum.elim_inr] using
            (holds_equal_var_local ϖ (Sum.inl (Sum.inr (Sum.inl 0))) (Sum.inr (Sum.inl j))
              (Sum.elim (Sum.elim b (Sum.elim z₀ Fin.elim0)) w)).mp heq
        exact ⟨w ∘ Sum.inl, hw_sort.1, hc', heq'⟩
      · rintro ⟨z, hz_vf, hc, heq⟩
        refine ⟨Sum.elim z Fin.elim0, ⟨hz_vf, fun k => Fin.elim0 k⟩,
          (holds_inf_local ϖ _ _ _).mpr ⟨?_, ?_⟩⟩
        · apply (holds_relabel_local ϖ D.c liftC _).mpr
          have hcomp : Sum.elim (Sum.elim b (Sum.elim z₀ Fin.elim0)) (Sum.elim z Fin.elim0) ∘ liftC =
              Sum.elim b (Sum.elim z Fin.elim0) := by
            funext idx
            rcases idx with (idx | idx) | (idx | idx) <;> rfl
          rwa [hcomp]
        · exact (holds_equal_var_local ϖ (Sum.inl (Sum.inr (Sum.inl 0))) (Sum.inr (Sum.inl j))
            (Sum.elim (Sum.elim b (Sum.elim z₀ Fin.elim0)) (Sum.elim z Fin.elim0))).mpr heq
    have hdef : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
        ∀ b : Fin p ⊕ Fin 0 → K, IsSorted b → Holds ϖ B b → DefinesNonzeroVF ϖ ψ_j b := by
      intro K _ ϖ hK b hb _
      obtain ⟨z, hz_nz, hz_c, hz_uniq⟩ := (hD.2.2 K ϖ hK).2 b hb (holds_top_local ϖ b)
      refine ⟨fun _ => z j, fun _ => hz_nz j, ?_, ?_⟩
      · exact (hψ_iff K ϖ hK _).mpr ((hφ_holds ϖ b _).mpr ⟨z, fun k => (hz_nz k).1, hz_c, rfl⟩)
      · intro z' hz'_vf hz'
        obtain ⟨w, hw_vf, hw_c, hzw⟩ := (hφ_holds ϖ b z').mp ((hψ_iff K ϖ hK _).mp hz')
        have hw_eq := hz_uniq w hw_vf hw_c
        funext i
        rw [Fin.eq_zero i, hzw, hw_eq]
    obtain ⟨n_j, hn_j⟩ := hVal ψ_j hψ_qf hdef
    refine ⟨n_j, fun K _ ϖ hK b hb hBb z hz_vf hzc => ?_⟩
    apply hn_j K ϖ hK b hb hBb (z j) (hz_vf j)
    exact (hψ_iff K ϖ hK _).mpr ((hφ_holds ϖ b _).mpr ⟨z, hz_vf, hzc, rfl⟩)
  choose n hn using hcoord
  -- Step 2: package into a universal QF sentence and transfer via `eventually_of_downward`.
  let liftB : Fin p ⊕ Fin 0 → (Empty ⊕ (Fin p ⊕ Fin 0)) ⊕ (Fin D.r ⊕ Fin 0) :=
    fun i => Sum.inl (Sum.inr i)
  let liftDc : (Fin p ⊕ Fin 0) ⊕ (Fin D.r ⊕ Fin 0) →
      (Empty ⊕ (Fin p ⊕ Fin 0)) ⊕ (Fin D.r ⊕ Fin 0) :=
    Sum.elim (fun i => Sum.inl (Sum.inr i)) Sum.inr
  let valJ (j : Fin D.r) : LRVpt.Formula ((Empty ⊕ (Fin p ⊕ Fin 0)) ⊕ (Fin D.r ⊕ Fin 0)) :=
    (valEqPiPowF (n j)).relabel (fun _ => Sum.inr (Sum.inl j))
  let body : LRVpt.Formula ((Empty ⊕ (Fin p ⊕ Fin 0)) ⊕ (Fin D.r ⊕ Fin 0)) :=
    (B.relabel liftB ⊓ D.c.relabel liftDc).imp (Formula.iInf valJ)
  have hbody_qf : body.IsQF :=
    ((isQF_relabel hB liftB).inf (isQF_relabel hD.2.1 liftDc)).imp
      (isQF_iInf valJ fun j => isQF_relabel (isQF_valEqPiPowF (n j)) _)
  let σ : LRVpt.Sentence := allT (allT body)
  have hbody_iff {K : Type} [LRV.Structure K] (ϖ : K) (a : Empty → K)
      (b : Fin p ⊕ Fin 0 → K) (z : Fin D.r ⊕ Fin 0 → K) :
      Holds ϖ body (Sum.elim (Sum.elim a b) z) ↔
        (Holds ϖ B b ∧ Holds ϖ D.c (Sum.elim b z)) →
          ∀ j : Fin D.r, Holds ϖ (valEqPiPowF (n j)) ![z (Sum.inl j)] := by
    have hcompB : Sum.elim (Sum.elim a b) z ∘ liftB = b := by funext i; rfl
    have hcompC : Sum.elim (Sum.elim a b) z ∘ liftDc = Sum.elim b z := by
      funext i; rcases i with i | i <;> rfl
    have hcompV (j : Fin D.r) :
        Sum.elim (Sum.elim a b) z ∘ (fun _ : Fin 1 => Sum.inr (Sum.inl j)) = ![z (Sum.inl j)] := by
      funext i; rw [Fin.eq_zero i]; rfl
    simp only [body, valJ, holds_imp_local, holds_inf_local, holds_relabel_local, holds_iInf_local,
      hcompB, hcompC, hcompV]
  obtain ⟨U, _, ϖU, hU⟩ := exists_model_ACVFpt
  have hσU : Models ϖU σ := by
    change Holds ϖU (allT (allT body)) (default : Empty → U)
    apply (holds_allT ϖU (allT body) _).mpr
    intro b hb
    apply (holds_allT ϖU body _).mpr
    intro z hz
    apply (hbody_iff ϖU _ b z).mpr
    rintro ⟨hBb, hcz⟩ j
    have hz_eq : z = Sum.elim (z ∘ Sum.inl) Fin.elim0 := by
      funext idx
      rcases idx with idx | idx
      · rfl
      · exact Fin.elim0 idx
    rw [hz_eq] at hcz
    exact hn j U ϖU hU b hb hBb (z ∘ Sum.inl) hz.1 hcz
  obtain ⟨N, hN⟩ := eventually_of_downward (downward_of_isQF hbody_qf).allT.allT hU hσU
  refine ⟨n, N, fun L hL hπ b hBb hdef => ?_⟩
  obtain ⟨z, hz_nz, hzc, hz_uniq⟩ := hdef
  have huniq : ∃! z' : Fin D.r → L.carrier,
      Holds L.pt D.c (Sum.elim (L.assign b Fin.elim0) (L.assign z' Fin.elim0)) :=
    ⟨z, hzc, hz_uniq⟩
  have hchoose : huniq.choose = z := hz_uniq _ huniq.choose_spec.1
  have hvf : vfTupleL D.c L (L.assign b Fin.elim0) = some z := by
    simp only [vfTupleL, dite_eq_left huniq, hchoose]
  have hlocal : Holds L.pt (allT (allT body)) (default : Empty → L.K) :=
    holds_of_models_local L.pt σ _ (hN L hL)
  have hb' := (PointedLocalField.holds_allT L (allT body) _).mp hlocal b Fin.elim0
  have hz' := (PointedLocalField.holds_allT L body _).mp hb' z Fin.elim0
  have hval_all := (hbody_iff L.pt _ (L.assign b Fin.elim0) (L.assign z Fin.elim0)).mp hz'
    ⟨hBb, hzc⟩
  funext j
  simp only [UnifTerm.expL, hvf]
  have hj := ordZ_of_holds_valEqPiPowF L (n j) (hz_nz j) (hval_all j)
  rw [hπ, mul_one] at hj
  exact hj

/-- Transfer `IntegralParams B` from `ACVFpt` to local fields `L` with `p_L > N`. -/
private theorem transfer_integralParams {p : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0))
    (hB : B.IsQF) (hInt : IntegralParams B) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ b : Fin p → L.carrier, L.HoldsAt B b Fin.elim0 → ∀ i : Fin p, vL L.carrier (b i) ≤ 1 := by
  let liftB : Fin p ⊕ Fin 0 → Empty ⊕ (Fin p ⊕ Fin 0) := Sum.inr
  let intI (i : Fin p) : LRVpt.Formula (Empty ⊕ (Fin p ⊕ Fin 0)) :=
    (PtTerm.le PtTerm.rvOne (PtTerm.rv (Term.var (0 : Fin 1)))).relabel
      (fun _ => Sum.inr (Sum.inl i))
  let body : LRVpt.Formula (Empty ⊕ (Fin p ⊕ Fin 0)) :=
    (B.relabel liftB).imp (Formula.iInf intI)
  have hbody_qf : body.IsQF :=
    (isQF_relabel hB liftB).imp
      (isQF_iInf intI fun _ => isQF_relabel (BoundedFormula.IsAtomic.rel _ _).isQF _)
  let σ : LRVpt.Sentence := allT body
  have hbody_iff {K : Type} [LRV.Structure K] (ϖ : K) (a : Empty → K) (b : Fin p ⊕ Fin 0 → K) :
      Holds ϖ body (Sum.elim a b) ↔
        Holds ϖ B b → ∀ i : Fin p,
          Holds ϖ (PtTerm.le PtTerm.rvOne (PtTerm.rv (Term.var (0 : Fin 1)))) ![b (Sum.inl i)] := by
    have hcompB : Sum.elim a b ∘ liftB = b := by funext i; rfl
    have hcompI (i : Fin p) :
        Sum.elim a b ∘ (fun _ : Fin 1 => Sum.inr (Sum.inl i)) = ![b (Sum.inl i)] := by
      funext k; rw [Fin.eq_zero k]; rfl
    simp only [body, intI, holds_imp_local, holds_relabel_local, holds_iInf_local, hcompB, hcompI]
  obtain ⟨U, _, ϖU, hU⟩ := exists_model_ACVFpt
  have hσU : Models ϖU σ := by
    change Holds ϖU (allT body) (default : Empty → U)
    apply (holds_allT ϖU body _).mpr
    intro b hb
    exact (hbody_iff ϖU _ b).mpr (hInt U ϖU hU b hb)
  obtain ⟨N, hN⟩ := eventually_of_downward (downward_of_isQF hbody_qf).allT hU hσU
  refine ⟨N, fun L hL b hBb i => ?_⟩
  have hlocal : Holds L.pt (allT body) (default : Empty → L.K) :=
    holds_of_models_local L.pt σ _ (hN L hL)
  have hb' := (PointedLocalField.holds_allT L body _).mp hlocal b Fin.elim0
  exact vL_le_one_of_holds_integral L (b i)
    ((hbody_iff L.pt _ (L.assign b Fin.elim0)).mp hb' hBb i)

/-- Every quantifier-free sentence `β : LRVpt.Formula (Fin 0 ⊕ Fin 0)` has an eventually constant
truth value in `L` for `p_L > N`. -/
private theorem eventually_const_of_isQF_sentence (β : LRVpt.Formula (Fin 0 ⊕ Fin 0))
    (hβ : β.IsQF) :
    ∃ (t : Bool) (N : ℕ), ∀ L : PointedLocalField, N < L.p →
      (L.HoldsAt β Fin.elim0 Fin.elim0 ↔ t = true) := by
  let σ : LRVpt.Sentence := β.relabel isEmptyElim
  have hσ_qf : σ.IsQF := isQF_relabel hβ isEmptyElim
  have hiff (L : PointedLocalField) : L.Models σ ↔ L.HoldsAt β Fin.elim0 Fin.elim0 := by
    change Formula.Realize (M := Section2.Pointed L.K L.pt) (β.relabel isEmptyElim) default ↔
      Formula.Realize (M := Section2.Pointed L.K L.pt) β (L.assign Fin.elim0 Fin.elim0)
    rw [Formula.realize_relabel]
    exact (congrArg (Formula.Realize (M := Section2.Pointed L.K L.pt) β)
      (Subsingleton.elim _ _)).to_iff
  obtain ⟨U, _, ϖU, hU⟩ := exists_model_ACVFpt
  by_cases h : Models ϖU σ
  · obtain ⟨N, hN⟩ := eventually_of_downward (downward_of_isQF hσ_qf) hU h
    exact ⟨true, N, fun L hL => by simp [(hiff L).mp (hN L hL)]⟩
  · have hneg : Models ϖU (∼σ) := (Sentence.realize_not (M := Section2.Pointed U ϖU)).mpr h
    obtain ⟨N, hN⟩ := eventually_of_downward (downward_of_isQF hσ_qf.not) hU hneg
    refine ⟨false, N, fun L hL => ?_⟩
    have hnL : ¬ L.Models σ := (Sentence.realize_not (M := Section2.Pointed L.K L.pt)).mp (hN L hL)
    simp [(hiff L).not.mp hnL]

/-! ## Section 2: Measure, polynomial integrality, and finiteness of `V_b(L)` -/

private theorem secondCountable_carrier_local (L : PointedLocalField) :
    SecondCountableTopology L.carrier := by
  let _ : UniformSpace L.carrier := IsTopologicalAddGroup.rightUniformSpace L.carrier
  have _ : IsUniformAddGroup L.carrier := isUniformAddGroup_of_addCommGroup (G := L.carrier)
  let _ : (Valued.v (R := L.carrier) (Γ₀ := ValuativeRel.ValueGroupWithZero L.carrier)).RankOne :=
    inferInstanceAs (vL L.carrier).RankOne
  let _ : NontriviallyNormedField L.carrier :=
    Valued.toNontriviallyNormedField L.carrier (ValuativeRel.ValueGroupWithZero L.carrier)
  have _ : WeaklyLocallyCompactSpace L.carrier :=
    inferInstanceAs (@WeaklyLocallyCompactSpace L.carrier L.topology)
  have _ : ProperSpace L.carrier :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace L.carrier
  exact secondCountable_of_proper (α := L.carrier)

private theorem continuous_polyAt (L : PointedLocalField) {p k : ℕ}
    (F : MvPolynomial (Fin (p + k)) ℤ) (b : Fin p → L.carrier) :
    Continuous fun x : Fin k → L.carrier => polyAt L F b x := by
  have hEq : (fun x : Fin k → L.carrier => polyAt L F b x) =
      fun x => MvPolynomial.eval (Fin.append b x) (MvPolynomial.map (Int.castRingHom L.carrier) F) := by
    funext x
    simp only [polyAt, MvPolynomial.aeval_def, MvPolynomial.eval_map]
    rfl
  rw [hEq]
  refine (MvPolynomial.continuous_eval (MvPolynomial.map (Int.castRingHom L.carrier) F)).comp ?_
  apply continuous_pi
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro a
    simpa only [Fin.append_left] using (continuous_const : Continuous fun _ : Fin k → L.carrier => b a)
  · intro a
    simpa only [Fin.append_right] using (continuous_apply a : Continuous fun x : Fin k → L.carrier => x a)

/-- For `s ∈ ℝ^l_{>0}`, `denefIntegral` and `igusaIntegral` coincide because the integrand vanishes
wherever any `F_j(b, x) = 0`. -/
private theorem denefIntegral_eq_igusaIntegral (L : PointedLocalField) {p k l : ℕ}
    (F : Fin l → MvPolynomial (Fin (p + k)) ℤ) (b : Fin p → L.carrier) (s : Fin l → ℝ)
    (hs : ∀ j, 0 < s j) :
    denefIntegral L F b s = igusaIntegral L F b s := by
  have _ := secondCountable_carrier_local L
  let T : Set (Fin k → L.carrier) := {x | ∀ j, polyAt L (F j) b x ≠ 0}
  have hT_open : IsOpen T := by
    have hEq : T = ⋂ j : Fin l, (fun x => polyAt L (F j) b x) ⁻¹' {(0 : L.carrier)}ᶜ := by
      ext x
      simp [T]
    rw [hEq]
    exact isOpen_iInter_of_finite fun j => isOpen_compl_singleton.preimage (continuous_polyAt L (F j) b)
  have hT_meas : MeasurableSet T := hT_open.measurableSet
  have hset : {x | x ∈ intPoints L k ∧ ∀ j, polyAt L (F j) b x ≠ 0} = T ∩ intPoints L k := by
    ext x
    exact and_comm
  unfold denefIntegral igusaIntegral
  rw [hset, ← Measure.restrict_restrict hT_meas, ← lintegral_indicator hT_meas]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ T
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    have hex : ∃ j, polyAt L (F j) b x = 0 := by
      simpa only [T, Set.mem_ofPred_eq, not_forall, not_not] using hx
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [hj, absL, ord_zero, qpow_top, ENNReal.zero_rpow_of_pos (hs j)]

private theorem vL_polyAt_le_one (L : PointedLocalField) {p k : ℕ}
    (F : MvPolynomial (Fin (p + k)) ℤ) {b : Fin p → L.carrier} {x : Fin k → L.carrier}
    (hb : ∀ i, vL L.carrier (b i) ≤ 1) (hx : x ∈ intPoints L k) :
    vL L.carrier (polyAt L F b x) ≤ 1 := by
  let R := (vL L.carrier).valuationSubring
  change polyAt L F b x ∈ R
  unfold polyAt
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    exact intCast_mem R a
  | add P Q hP hQ =>
    rw [map_add]
    exact add_mem hP hQ
  | mul_X P idx hP =>
    rw [map_mul, MvPolynomial.aeval_X]
    refine mul_mem hP ?_
    refine Fin.addCases ?_ ?_ idx
    · intro i
      simpa only [Fin.append_left] using (Valuation.mem_valuationSubring_iff (vL L.carrier) (b i)).mpr (hb i)
    · intro i
      simpa only [Fin.append_right] using (Valuation.mem_valuationSubring_iff (vL L.carrier) (x i)).mpr (hx i)

private theorem haarPi_intPoints (L : PointedLocalField) (k : ℕ) :
    haarPi L.carrier k (intPoints L k) = (L.q : ℝ≥0∞) ^ k := by
  have hpi : intPoints L k = Set.univ.pi fun _ : Fin k => integers L.carrier := by
    ext x; simp [intPoints, integers]
  rw [hpi, haarPi_pi, Finset.prod_congr rfl fun _ _ => haar_integers L.carrier]
  simp [PointedLocalField.q]

private theorem igusaIntegral_zero_lt_top (L : PointedLocalField) {p k l : ℕ}
    (F : Fin l → MvPolynomial (Fin (p + k)) ℤ) (b : Fin p → L.carrier) :
    igusaIntegral L F b 0 < ⊤ := by
  unfold igusaIntegral
  simp only [Pi.zero_apply, ENNReal.rpow_zero, Finset.prod_const_one, setLIntegral_one]
  have hle : haarPi L.carrier k {x | x ∈ intPoints L k ∧ ∀ j, polyAt L (F j) b x ≠ 0} ≤
      haarPi L.carrier k (intPoints L k) :=
    measure_mono fun x hx => hx.1
  rw [haarPi_intPoints] at hle
  exact lt_of_le_of_lt hle (ENNReal.pow_lt_top (ENNReal.natCast_ne_top L.q).lt_top)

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

/-! ## Section 3: Disjoint decomposition of a `GammaNormalForm` slice via `Fact45` -/

private def atomCoeffs {m : ℕ} : GammaHomogeneousAtom m → Fin m → ℤ
  | .eqOne a => a
  | .oneLt a => a

private def signHolds (s : Fin 3) (v : ℤ) : Prop :=
  match s with
  | ⟨0, _⟩ => v < 0
  | ⟨1, _⟩ => v = 0
  | ⟨2, _⟩ => 0 < v

private def signOf (v : ℤ) : Fin 3 :=
  if v < 0 then 0 else if v = 0 then 1 else 2

private theorem signHolds_signOf (v : ℤ) : signHolds (signOf v) v := by
  unfold signOf signHolds
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · omega

private theorem signHolds_unique {s₁ s₂ : Fin 3} {v : ℤ}
    (h1 : signHolds s₁ v) (h2 : signHolds s₂ v) : s₁ = s₂ := by
  fin_cases s₁ <;> fin_cases s₂ <;> simp only [signHolds] at h1 h2 <;> first | rfl | omega

private theorem signHolds_iff_eq_zero {s : Fin 3} {v₁ v₂ : ℤ}
    (h1 : signHolds s v₁) (h2 : signHolds s v₂) : v₁ = 0 ↔ v₂ = 0 := by
  fin_cases s <;> simp only [signHolds] at h1 h2 <;> omega

private theorem signHolds_iff_pos {s : Fin 3} {v₁ v₂ : ℤ}
    (h1 : signHolds s v₁) (h2 : signHolds s v₂) : 0 < v₁ ↔ 0 < v₂ := by
  fin_cases s <;> simp only [signHolds] at h1 h2 <;> omega

private theorem mem_eval_rat_iff_int {m : ℕ} (nf : GammaNormalForm m) (x : Fin m → ℤ) :
    (fun i => (x i : ℚ)) ∈ nf.eval ℚ ↔ x ∈ nf.eval ℤ := by
  have h := nf.eval_eq_preimage_addMonoidHom (Int.castAddHom ℚ) Int.cast_strictMono
  change x ∈ (fun (y : Fin m → ℤ) => ⇑(Int.castAddHom ℚ) ∘ y) ⁻¹' nf.eval ℚ ↔ _
  rw [← h]

/-- Decompose a slice `P = {γ ∈ ℤ^ℓ | (γ, n) ∈ Δ}` of a `GammaNormalForm` into a finite disjoint
union of linearly independent `linSet`s using `Fact45`. -/
private theorem gammaNormalForm_slice_disjoint_linSets (h45 : Fact45) {ℓ r : ℕ}
    (Δ : GammaNormalForm (ℓ + r)) (n : Fin r → ℤ) :
    ∃ (I : Type) (_ : Fintype I) (d : I → ℕ) (v : I → Fin ℓ → ℤ)
      (w : (α : I) → Fin (d α) → Fin ℓ → ℤ),
      (∀ α, LinearIndependent ℤ (w α)) ∧
      {γ : Fin ℓ → ℤ | (fun k => ((Fin.append γ n k : ℤ) : ℚ)) ∈ Δ.eval ℚ} =
        ⋃ α : I, linSet (v α) (w α) ∧
      Pairwise fun α₁ α₂ : I => Disjoint (linSet (v α₁) (w α₁)) (linSet (v α₂) (w α₂)) := by
  classical
  let P : Set (Fin ℓ → ℤ) :=
    {γ : Fin ℓ → ℤ | (fun k => ((Fin.append γ n k : ℤ) : ℚ)) ∈ Δ.eval ℚ}
  let cs : List (Fin (ℓ + r) → ℤ) := Δ.flatten.map atomCoeffs
  let M : ℕ := cs.length
  let c : Fin M → Fin (ℓ + r) → ℤ := fun t => cs.get t
  let cell (σ : Fin M → Fin 3) : Set (Fin ℓ → ℤ) :=
    {γ | ∀ t : Fin M, signHolds (σ t) (∑ k, c t k * Fin.append γ n k)}
  have hcell_sol : ∀ σ : Fin M → Fin 3, IsIntSolutionSet (cell σ) := by
    intro σ
    let a : Fin M → Fin ℓ → ℤ := fun t j =>
      match σ t with
      | ⟨0, _⟩ => c t (Fin.castAdd r j)
      | ⟨1, _⟩ => c t (Fin.castAdd r j)
      | ⟨2, _⟩ => -c t (Fin.castAdd r j)
    let rel : Fin M → LinRel := fun t =>
      match σ t with
      | ⟨0, _⟩ => .lt
      | ⟨1, _⟩ => .eq
      | ⟨2, _⟩ => .lt
    let rhs : Fin M → ℤ := fun t =>
      match σ t with
      | ⟨0, _⟩ => -(∑ j : Fin r, c t (Fin.natAdd ℓ j) * n j)
      | ⟨1, _⟩ => -(∑ j : Fin r, c t (Fin.natAdd ℓ j) * n j)
      | ⟨2, _⟩ => ∑ j : Fin r, c t (Fin.natAdd ℓ j) * n j
    refine ⟨M, a, rel, rhs, ?_⟩
    ext γ
    simp only [cell, Set.mem_ofPred_eq]
    refine forall_congr' fun t => ?_
    have hsplit : (∑ k : Fin (ℓ + r), c t k * Fin.append γ n k) =
        (∑ j : Fin ℓ, c t (Fin.castAdd r j) * γ j) +
          (∑ j : Fin r, c t (Fin.natAdd ℓ j) * n j) := by
      rw [Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
      · rw [Fin.append_left]
      · rw [Fin.append_right]
    have hneg : (∑ j : Fin ℓ, (-c t (Fin.castAdd r j)) * γ j) =
        -(∑ j : Fin ℓ, c t (Fin.castAdd r j) * γ j) := by
      simp [neg_mul, Finset.sum_neg_distrib]
    rcases hs : σ t with ⟨val, hlt⟩
    interval_cases val
    · simp only [signHolds, a, rel, rhs, hs, LinRel.Holds, hsplit]
      omega
    · simp only [signHolds, a, rel, rhs, hs, LinRel.Holds, hsplit]
      omega
    · simp only [signHolds, a, rel, rhs, hs, LinRel.Holds, hsplit, hneg]
      omega
  have hcell_disj : Pairwise fun σ₁ σ₂ : Fin M → Fin 3 => Disjoint (cell σ₁) (cell σ₂) := by
    intro σ₁ σ₂ hne
    refine Set.disjoint_left.2 fun γ h1 h2 => hne ?_
    funext t
    exact signHolds_unique (h1 t) (h2 t)
  let good : Set (Fin M → Fin 3) := {σ | (cell σ ∩ P).Nonempty}
  have hcell_sub : ∀ σ ∈ good, cell σ ⊆ P := by
    rintro σ ⟨γ₀, hγ₀_cell, hγ₀_P⟩ γ hγ_cell
    have hγ₀_int : Fin.append γ₀ n ∈ Δ.eval ℤ := (mem_eval_rat_iff_int Δ _).mp hγ₀_P
    apply (mem_eval_rat_iff_int Δ _).mpr
    obtain ⟨sys, hsys_mem, hsys_holds⟩ := hγ₀_int
    refine ⟨sys, hsys_mem, fun at_ hat_mem => ?_⟩
    have hat_flat : at_ ∈ Δ.flatten := List.mem_flatten.mpr ⟨sys, hsys_mem, hat_mem⟩
    have hcoeff_mem : atomCoeffs at_ ∈ cs := List.mem_map_of_mem hat_flat
    obtain ⟨t, ht⟩ := List.mem_iff_get.mp hcoeff_mem
    have ht_eq : c t = atomCoeffs at_ := ht
    have h1 := hγ₀_cell t
    have h2 := hγ_cell t
    rw [ht_eq] at h1 h2
    have hhat0 := hsys_holds at_ hat_mem
    cases at_ with
    | eqOne f =>
      simp only [GammaHomogeneousAtom.HoldsIn, zsmul_eq_mul] at hhat0 ⊢
      exact (signHolds_iff_eq_zero h1 h2).mp hhat0
    | oneLt f =>
      simp only [GammaHomogeneousAtom.HoldsIn, zsmul_eq_mul] at hhat0 ⊢
      exact (signHolds_iff_pos h1 h2).mp hhat0
  have hP_eq : P = ⋃ σ : good, cell σ.1 := by
    ext γ
    simp only [Set.mem_iUnion, Subtype.exists]
    constructor
    · intro hγP
      let σ : Fin M → Fin 3 := fun t => signOf (∑ k, c t k * Fin.append γ n k)
      have hγc : γ ∈ cell σ := fun t => signHolds_signOf _
      exact ⟨σ, ⟨γ, hγc, hγP⟩, hγc⟩
    · rintro ⟨σ, hσ, hγc⟩
      exact hcell_sub σ hσ hγc
  have hdecomp : ∀ σ : good, ∃ (m_σ : ℕ) (d_σ : Fin m_σ → ℕ) (v_σ : Fin m_σ → Fin ℓ → ℤ)
      (w_σ : (j : Fin m_σ) → Fin (d_σ j) → Fin ℓ → ℤ),
      (∀ j, LinearIndependent ℤ (w_σ j)) ∧ cell σ.1 = ⋃ j, linSet (v_σ j) (w_σ j) ∧
      Pairwise fun j₁ j₂ => Disjoint (linSet (v_σ j₁) (w_σ j₁)) (linSet (v_σ j₂) (w_σ j₂)) :=
    fun σ => h45 (cell σ.1) (hcell_sol σ.1)
  choose m_σ d_σ v_σ w_σ hw_ind hcell_eq hcell_pw using hdecomp
  let I := Σ σ : good, Fin (m_σ σ)
  refine ⟨I, inferInstance, fun α => d_σ α.1 α.2, fun α => v_σ α.1 α.2,
    fun α => w_σ α.1 α.2, fun α => hw_ind α.1 α.2, ?_, ?_⟩
  · change P = ⋃ α : I, linSet (v_σ α.1 α.2) (w_σ α.1 α.2)
    rw [hP_eq]
    ext γ
    simp only [Set.mem_iUnion, hcell_eq]
    exact ⟨fun ⟨a, b, h⟩ => ⟨⟨a, b⟩, h⟩, fun ⟨⟨a, b⟩, h⟩ => ⟨a, b, h⟩⟩
  · intro α₁ α₂ hne
    by_cases h1 : α₁.1 = α₂.1
    · rcases α₁ with ⟨σ₁, j₁⟩
      rcases α₂ with ⟨σ₂, j₂⟩
      dsimp only at h1
      subst h1
      have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
      exact hcell_pw σ₁ hj
    · have hsub1 : linSet (v_σ α₁.1 α₁.2) (w_σ α₁.1 α₁.2) ⊆ cell α₁.1.1 := by
        rw [hcell_eq α₁.1]
        exact Set.subset_iUnion (fun j => linSet (v_σ α₁.1 j) (w_σ α₁.1 j)) α₁.2
      have hsub2 : linSet (v_σ α₂.1 α₂.2) (w_σ α₂.1 α₂.2) ⊆ cell α₂.1.1 := by
        rw [hcell_eq α₂.1]
        exact Set.subset_iUnion (fun j => linSet (v_σ α₂.1 j) (w_σ α₂.1 j)) α₂.2
      exact (hcell_disj (Subtype.coe_ne_coe.mpr h1)).mono hsub1 hsub2

/-! ## Section 4: Evaluating the exponential sum over `linSet` into a `DenefTerm` -/

private def linPart {ℓ r : ℕ} (a : Fin (ℓ + r) → ℚ) (u : Fin ℓ → ℤ) : ℚ :=
  ∑ j : Fin ℓ, a (Fin.castAdd r j) * (u j : ℚ)

private theorem linPart_add {ℓ r : ℕ} (a : Fin (ℓ + r) → ℚ) (u₁ u₂ : Fin ℓ → ℤ) :
    linPart a (u₁ + u₂) = linPart a u₁ + linPart a u₂ := by
  simp only [linPart, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

private theorem linPart_zsmul {ℓ r : ℕ} (a : Fin (ℓ + r) → ℚ) (m : ℤ) (u : Fin ℓ → ℤ) :
    linPart a (m • u) = (m : ℚ) * linPart a u := by
  simp only [linPart, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem linPart_sum {ℓ r d : ℕ} (a : Fin (ℓ + r) → ℚ) (f : Fin d → Fin ℓ → ℤ) :
    linPart a (∑ ν : Fin d, f ν) = ∑ ν : Fin d, linPart a (f ν) := by
  simp only [linPart, Finset.sum_apply, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem linForm_append_add {ℓ r : ℕ} (a : Fin (ℓ + r) → ℚ)
    (v u : Fin ℓ → ℤ) (n : Fin r → ℤ) :
    linForm a (Fin.append (v + u) n) = linForm a (Fin.append v n) + linPart a u := by
  have hsplit (γ : Fin ℓ → ℤ) :
      linForm a (Fin.append γ n) =
        linPart a γ + ∑ j : Fin r, a (Fin.natAdd ℓ j) * (n j : ℚ) := by
    unfold linForm linPart
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  rw [hsplit (v + u), hsplit v, linPart_add]
  ring

private theorem ennreal_tsum_pi_pow :
    ∀ {d : ℕ} (u : Fin d → ℝ≥0∞),
      (∑' k : Fin d → ℕ, ∏ ν : Fin d, u ν ^ k ν) = ∏ ν : Fin d, ∑' m : ℕ, u ν ^ m
  | 0, _ => by
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ) (fun k hk => (hk (Subsingleton.elim _ _)).elim)]
    simp
  | d + 1, u => by
    let e : (ℕ × (Fin d → ℕ)) ≃ (Fin (d + 1) → ℕ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun k => (k 0, fun ν => k ν.succ)
        left_inv := fun ⟨m, k⟩ => by
          ext
          · simp
          · simp
        right_inv := fun k => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    have hprod (p : ℕ × (Fin d → ℕ)) :
        (∏ ν : Fin (d + 1), u ν ^ (e p) ν) =
          u 0 ^ p.1 * ∏ ν : Fin d, u ν.succ ^ p.2 ν := by
      rw [Fin.prod_univ_succ]
      simp [e]
    rw [← Equiv.tsum_eq e]
    simp_rw [hprod]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ennreal_tsum_pi_pow (fun ν => u ν.succ), Fin.prod_univ_succ]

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

/-- Construct the `DenefTerm` for a single linearly independent `linSet v w ⊆ P` and prove the
exponential-sum identity for all `L` and all `s ∈ ℝ^l_{≥0}`. -/
private theorem denefTerm_of_linSet {ℓ r l d : ℕ}
    (h : Fin (ℓ + r) → ℚ) (g : Fin l → Fin (ℓ + r) → ℚ) (n : Fin r → ℤ)
    (P : Set (Fin ℓ → ℤ)) (L₀ : PointedLocalField)
    (hInt : ∀ γ ∈ P, (∃ m : ℤ, linForm h (Fin.append γ n) = m) ∧
      ∀ j : Fin l, ∃ m : ℕ, linForm (g j) (Fin.append γ n) = m)
    (hFin : (∑' γ : P, (L₀.q : ℝ≥0∞) ^ (-(linForm h (Fin.append γ.1 n) : ℝ))) < ⊤)
    (v : Fin ℓ → ℤ) (w : Fin d → Fin ℓ → ℤ) (hw : LinearIndependent ℤ w)
    (hsub : linSet v w ⊆ P) :
    ∃ τ : DenefTerm l, ∀ (L : PointedLocalField) (s : Fin l → ℝ), (∀ j, 0 ≤ s j) →
      (∑' γ : linSet v w, (L.q : ℝ≥0∞) ^ (-((linForm h (Fin.append γ.1 n) : ℝ) +
          ∑ j : Fin l, s j * (linForm (g j) (Fin.append γ.1 n) : ℝ)))) =
        ENNReal.ofReal (τ.eval L.q (qPowNeg L s)) := by
  classical
  have hv_mem : v ∈ P := hsub ⟨0, by simp⟩
  have hvw_mem (ν : Fin d) (m : ℕ) : v + (m : ℤ) • w ν ∈ P := by
    apply hsub
    refine ⟨Pi.single ν m, ?_⟩
    congr 1
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hmem; exact (hmem (Finset.mem_univ ν)).elim
  obtain ⟨⟨a0', ha0'⟩, hβ0_ex⟩ := hInt v hv_mem
  choose β0 hβ0 using hβ0_ex
  -- Linear part of `h` on `w ν` is a positive integer.
  have ha_ex : ∀ ν : Fin d, ∃ a_ν : ℕ+, linPart h (w ν) = ((a_ν : ℕ) : ℚ) := by
    intro ν
    obtain ⟨⟨m1, hm1⟩, _⟩ := hInt (v + (1 : ℕ) • w ν) (hvw_mem ν 1)
    have hlin_int : linPart h (w ν) = ((m1 - a0' : ℤ) : ℚ) := by
      have h1 := linForm_append_add h v ((1 : ℕ) • w ν) n
      simp only [one_smul] at hm1 h1
      rw [hm1, ha0'] at h1
      push_cast
      linarith
    have hpos : 0 < m1 - a0' := by
      by_contra hle
      push Not at hle
      let f : ℕ → P := fun m => ⟨v + (m : ℤ) • w ν, hvw_mem ν m⟩
      have hf_inj : Function.Injective f := by
        intro m₁ m₂ hfeq
        have hval := congrArg Subtype.val hfeq
        have hsub0 : ((m₁ : ℤ) - (m₂ : ℤ)) • w ν = 0 := by
          rw [sub_smul]
          exact sub_eq_zero.mpr (add_left_cancel hval)
        have hwnz : w ν ≠ 0 := hw.ne_zero ν
        have hzero : (m₁ : ℤ) - (m₂ : ℤ) = 0 :=
          (smul_eq_zero.mp hsub0).resolve_right hwnz
        omega
      have hsum_le :
          (∑' m : ℕ, (L₀.q : ℝ≥0∞) ^ (-(linForm h (Fin.append (f m).1 n) : ℝ))) ≤
            ∑' γ : P, (L₀.q : ℝ≥0∞) ^ (-(linForm h (Fin.append γ.1 n) : ℝ)) := by
        let g_fn : P → ℝ≥0∞ := fun γ => (L₀.q : ℝ≥0∞) ^ (-(linForm h (Fin.append γ.1 n) : ℝ))
        change (∑' m : ℕ, g_fn (f m)) ≤ ∑' γ : P, g_fn γ
        rw [ENNReal.tsum_eq_iSup_sum]
        refine iSup_le fun s => ?_
        rw [← Finset.sum_image (fun a _ b _ h => hf_inj h)]
        exact ENNReal.sum_le_tsum _
      have hq1 : (1 : ℝ≥0∞) ≤ (L₀.q : ℝ≥0∞) := by
        exact_mod_cast (one_lt_q L₀.carrier).le
      have hq0 : (L₀.q : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L₀.carrier)).ne'
      have hbound (m : ℕ) :
          (L₀.q : ℝ≥0∞) ^ (-(a0' : ℝ)) ≤
            (L₀.q : ℝ≥0∞) ^ (-(linForm h (Fin.append (f m).1 n) : ℝ)) := by
        apply ENNReal.rpow_le_rpow_of_exponent_le hq1
        have hfm : linForm h (Fin.append (f m).1 n) = (a0' : ℚ) + (m : ℚ) * ((m1 - a0' : ℤ) : ℚ) := by
          change linForm h (Fin.append (v + (m : ℤ) • w ν) n) = _
          rw [linForm_append_add, linPart_zsmul, ha0', hlin_int]
          norm_cast
        rw [hfm]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hd0 : ((m1 - a0' : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
        push_cast at hd0 ⊢
        nlinarith
      have hconst_le :
          (∑' _ : ℕ, (L₀.q : ℝ≥0∞) ^ (-(a0' : ℝ))) ≤
            ∑' m : ℕ, (L₀.q : ℝ≥0∞) ^ (-(linForm h (Fin.append (f m).1 n) : ℝ)) :=
        ENNReal.tsum_le_tsum hbound
      have hc_ne : (L₀.q : ℝ≥0∞) ^ (-(a0' : ℝ)) ≠ 0 :=
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hq0) (ENNReal.natCast_ne_top L₀.q)).ne'
      have htop : (∑' _ : ℕ, (L₀.q : ℝ≥0∞) ^ (-(a0' : ℝ))) = ⊤ :=
        ENNReal.tsum_const_eq_top_of_ne_zero hc_ne
      exact not_lt_of_ge (htop ▸ hconst_le.trans hsum_le) hFin
    refine ⟨⟨(m1 - a0').toNat, Int.lt_toNat.mpr (by omega)⟩, ?_⟩
    rw [hlin_int]
    have : (((m1 - a0').toNat : ℤ)) = m1 - a0' := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this.symm
  choose a ha using ha_ex
  -- Linear part of `g j` on `w ν` is a nonnegative integer.
  have hβ_ex : ∀ (ν : Fin d) (j : Fin l), ∃ b : ℕ, linPart (g j) (w ν) = (b : ℚ) := by
    intro ν j
    obtain ⟨_, hg1⟩ := hInt (v + (1 : ℕ) • w ν) (hvw_mem ν 1)
    obtain ⟨m1, hm1⟩ := hg1 j
    have hlin_int : linPart (g j) (w ν) = ((m1 : ℤ) - (β0 j : ℤ) : ℚ) := by
      have h1 := linForm_append_add (g j) v ((1 : ℕ) • w ν) n
      simp only [one_smul] at hm1 h1
      rw [hm1, hβ0 j] at h1
      push_cast
      linarith
    have hnonneg : 0 ≤ (m1 : ℤ) - (β0 j : ℤ) := by
      by_contra hlt
      push Not at hlt
      let M : ℕ := β0 j + 1
      obtain ⟨_, hgM⟩ := hInt (v + (M : ℤ) • w ν) (hvw_mem ν M)
      obtain ⟨mM, hmM⟩ := hgM j
      have hM := linForm_append_add (g j) v ((M : ℤ) • w ν) n
      rw [linPart_zsmul, hβ0 j, hlin_int, hmM] at hM
      have hM' : (mM : ℤ) = (β0 j : ℤ) + (M : ℤ) * ((m1 : ℤ) - (β0 j : ℤ)) := by
        exact_mod_cast hM
      have hneg1 : (m1 : ℤ) - (β0 j : ℤ) ≤ -1 := by omega
      have : (mM : ℤ) ≤ (β0 j : ℤ) - (M : ℤ) := by nlinarith
      omega
    refine ⟨((m1 : ℤ) - (β0 j : ℤ)).toNat, ?_⟩
    rw [hlin_int]
    have : ((((m1 : ℤ) - (β0 j : ℤ)).toNat : ℤ)) = (m1 : ℤ) - (β0 j : ℤ) :=
      Int.toNat_of_nonneg hnonneg
    exact_mod_cast this.symm
  choose β hβ using hβ_ex
  let τ : DenefTerm l := ⟨-a0', β0, d, a, β⟩
  refine ⟨τ, fun L s hs => ?_⟩
  -- Bijection `(Fin d → ℕ) ≃ linSet v w`.
  let φ (k : Fin d → ℕ) : linSet v w := ⟨v + ∑ ν : Fin d, (k ν : ℤ) • w ν, ⟨k, rfl⟩⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro k₁ k₂ hkeq
      have hval := congrArg Subtype.val hkeq
      have hsum : ∑ ν : Fin d, ((k₁ ν : ℤ) - (k₂ ν : ℤ)) • w ν = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (add_left_cancel hval)
      have hcoeff := (linearIndependent_iff'.mp hw) Finset.univ (fun ν => (k₁ ν : ℤ) - (k₂ ν : ℤ)) hsum
      funext ν
      have h0 := hcoeff ν (Finset.mem_univ ν)
      omega
    · rintro ⟨γ, k, rfl⟩
      exact ⟨k, rfl⟩
  let e : (Fin d → ℕ) ≃ linSet v w := Equiv.ofBijective φ hφ_bij
  rw [← Equiv.tsum_eq e]
  -- Rewrite the summand as `ENNReal.ofReal C * ∏ ν, (ENNReal.ofReal (r ν)) ^ k ν`.
  have hq1 : (1 : ℝ) < (L.q : ℝ) := Nat.one_lt_cast.mpr (one_lt_q L.carrier)
  have hq0 : (0 : ℝ) < (L.q : ℝ) := zero_lt_one.trans hq1
  let C : ℝ := (L.q : ℝ) ^ (-a0') * monoT (qPowNeg L s) β0
  let r_val (ν : Fin d) : ℝ := (L.q : ℝ) ^ (-((a ν : ℕ) : ℤ)) * monoT (qPowNeg L s) (β ν)
  have hC_pos : 0 < C := by
    simp only [C, monoT_qPowNeg_eq_rpow]
    exact mul_pos (zpow_pos hq0 _) (Real.rpow_pos_of_pos hq0 _)
  have hr_bounds (ν : Fin d) : r_val ν < 1 ∧ 0 < r_val ν :=
    denefTerm_factor_pos L (a ν) (β ν) s hs
  have hterm (k : Fin d → ℕ) :
      (L.q : ℝ≥0∞) ^ (-((linForm h (Fin.append (e k).1 n) : ℝ) +
          ∑ j : Fin l, s j * (linForm (g j) (Fin.append (e k).1 n) : ℝ))) =
        ENNReal.ofReal C * ∏ ν : Fin d, (ENNReal.ofReal (r_val ν)) ^ k ν := by
    have hek : (e k).1 = v + ∑ ν : Fin d, (k ν : ℤ) • w ν := rfl
    have hh : linForm h (Fin.append (e k).1 n) =
        (a0' : ℚ) + ∑ ν : Fin d, (k ν : ℚ) * ((a ν : ℕ) : ℚ) := by
      rw [hek, linForm_append_add, linPart_sum, ha0']
      congr 1
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [linPart_zsmul, ha ν]
      norm_cast
    have hg (j : Fin l) : linForm (g j) (Fin.append (e k).1 n) =
        (β0 j : ℚ) + ∑ ν : Fin d, (k ν : ℚ) * (β ν j : ℚ) := by
      rw [hek, linForm_append_add, linPart_sum, hβ0 j]
      congr 1
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [linPart_zsmul, hβ ν j]
      norm_cast
    have hexp :
        -((linForm h (Fin.append (e k).1 n) : ℝ) +
            ∑ j : Fin l, s j * (linForm (g j) (Fin.append (e k).1 n) : ℝ)) =
          ((-a0' : ℤ) : ℝ) - (∑ j : Fin l, s j * (β0 j : ℝ)) +
            ∑ ν : Fin d, (k ν : ℝ) * (-((a ν : ℕ) : ℝ) - ∑ j : Fin l, s j * (β ν j : ℝ)) := by
      rw [hh]
      simp_rw [hg]
      push_cast
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have hcomm :
          (∑ ν : Fin d, (k ν : ℝ) * (-((a ν : ℕ) : ℝ) - ∑ j : Fin l, s j * (β ν j : ℝ))) =
            -(∑ ν : Fin d, (k ν : ℝ) * ((a ν : ℕ) : ℝ)) -
              ∑ ν : Fin d, ∑ j : Fin l, s j * ((k ν : ℝ) * (β ν j : ℝ)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hcomm]
      ring
    have hrhs_real :
        (L.q : ℝ) ^ (-((linForm h (Fin.append (e k).1 n) : ℝ) +
            ∑ j : Fin l, s j * (linForm (g j) (Fin.append (e k).1 n) : ℝ))) =
          C * ∏ ν : Fin d, (r_val ν) ^ k ν := by
      rw [hexp, Real.rpow_add hq0, Real.rpow_sum_of_pos hq0]
      congr 1
      · simp only [C, monoT_qPowNeg_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_add hq0]
        congr 1
      · refine Finset.prod_congr rfl fun ν _ => ?_
        simp only [r_val, monoT_qPowNeg_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_add hq0,
          ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
        congr 1
        push_cast
        ring
    rw [← ENNReal.ofReal_natCast L.q, ENNReal.ofReal_rpow_of_pos hq0, hrhs_real,
      ENNReal.ofReal_mul hC_pos.le,
      ENNReal.ofReal_prod_of_nonneg fun ν _ => pow_nonneg (hr_bounds ν).2.le _]
    congr 1
    refine Finset.prod_congr rfl fun ν _ => ENNReal.ofReal_pow (hr_bounds ν).2.le _
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ennreal_tsum_pi_pow]
  have hgeom (ν : Fin d) :
      (∑' m : ℕ, (ENNReal.ofReal (r_val ν)) ^ m) = ENNReal.ofReal ((1 - r_val ν)⁻¹) := by
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (hr_bounds ν).2.le,
      ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr (hr_bounds ν).1)]
  simp_rw [hgeom]
  rw [← ENNReal.ofReal_prod_of_nonneg fun ν _ => inv_nonneg.mpr (sub_nonneg.mpr (hr_bounds ν).1.le),
    ← ENNReal.ofReal_mul hC_pos.le]
  rfl

/-- Combine the `DenefTerm`s over a finite disjoint union of `linSet`s into a `List (DenefTerm l)`. -/
private theorem denefList_of_disjoint_linSets {ℓ r l : ℕ}
    (h : Fin (ℓ + r) → ℚ) (g : Fin l → Fin (ℓ + r) → ℚ) (n : Fin r → ℤ)
    (P : Set (Fin ℓ → ℤ)) (L₀ : PointedLocalField)
    (hInt : ∀ γ ∈ P, (∃ m : ℤ, linForm h (Fin.append γ n) = m) ∧
      ∀ j : Fin l, ∃ m : ℕ, linForm (g j) (Fin.append γ n) = m)
    (hFin : (∑' γ : P, (L₀.q : ℝ≥0∞) ^ (-(linForm h (Fin.append γ.1 n) : ℝ))) < ⊤)
    (I : Type) [Fintype I] (d : I → ℕ) (v : I → Fin ℓ → ℤ)
    (w : (α : I) → Fin (d α) → Fin ℓ → ℤ)
    (hw : ∀ α, LinearIndependent ℤ (w α))
    (hP : P = ⋃ α : I, linSet (v α) (w α))
    (hdisj : Pairwise fun α₁ α₂ : I => Disjoint (linSet (v α₁) (w α₁)) (linSet (v α₂) (w α₂))) :
    ∃ R : List (DenefTerm l), ∀ (L : PointedLocalField) (s : Fin l → ℝ), (∀ j, 0 ≤ s j) →
      (∑' γ : P, (L.q : ℝ≥0∞) ^ (-((linForm h (Fin.append γ.1 n) : ℝ) +
          ∑ j : Fin l, s j * (linForm (g j) (Fin.append γ.1 n) : ℝ)))) =
        ENNReal.ofReal (denefEval R L.q (qPowNeg L s)) := by
  have hsub (α : I) : linSet (v α) (w α) ⊆ P := by
    rw [hP]; exact Set.subset_iUnion (fun α => linSet (v α) (w α)) α
  choose τ hτ using fun α : I =>
    denefTerm_of_linSet h g n P L₀ hInt hFin (v α) (w α) (hw α) (hsub α)
  let R : List (DenefTerm l) := (Finset.univ : Finset I).toList.map τ
  refine ⟨R, fun L s hs => ?_⟩
  -- Split `∑' γ : P` across the disjoint union `P = ⋃ α : I, linSet (v α) (w α)`.
  let f (γ : Fin ℓ → ℤ) : ℝ≥0∞ :=
    (L.q : ℝ≥0∞) ^ (-((linForm h (Fin.append γ n) : ℝ) +
      ∑ j : Fin l, s j * (linForm (g j) (Fin.append γ n) : ℝ)))
  let ψ : (Σ α : I, linSet (v α) (w α)) → P := fun x => ⟨x.2.1, hsub x.1 x.2.2⟩
  have hψ_bij : Function.Bijective ψ := by
    constructor
    · rintro ⟨α₁, ⟨γ₁, hγ₁⟩⟩ ⟨α₂, ⟨γ₂, hγ₂⟩⟩ hEq
      have hγ : γ₁ = γ₂ := congrArg Subtype.val hEq
      subst hγ
      have hα : α₁ = α₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hγ₁ hγ₂
      subst hα
      rfl
    · rintro ⟨γ, hγ⟩
      rw [hP, Set.mem_iUnion] at hγ
      obtain ⟨α, hα⟩ := hγ
      exact ⟨⟨α, ⟨γ, hα⟩⟩, rfl⟩
  let e : (Σ α : I, linSet (v α) (w α)) ≃ P := Equiv.ofBijective ψ hψ_bij
  calc
    (∑' γ : P, f γ.1) = ∑' x : (Σ α : I, linSet (v α) (w α)), f x.2.1 :=
      (Equiv.tsum_eq e (fun γ : P => f γ.1)).symm
    _ = ∑' α : I, ∑' γ : linSet (v α) (w α), f γ.1 := ENNReal.tsum_sigma' _
    _ = ∑ α : I, ∑' γ : linSet (v α) (w α), f γ.1 := tsum_fintype _
    _ = ∑ α : I, ENNReal.ofReal ((τ α).eval L.q (qPowNeg L s)) :=
      Finset.sum_congr rfl fun α _ => hτ α L s hs
    _ = ENNReal.ofReal (∑ α : I, (τ α).eval L.q (qPowNeg L s)) :=
      (ENNReal.ofReal_sum_of_nonneg fun α _ => denefTerm_eval_nonneg L (τ α) s hs).symm
    _ = ENNReal.ofReal (denefEval R L.q (qPowNeg L s)) := by
      congr 1
      unfold denefEval R
      change (Finset.univ.val.map fun α => (τ α).eval L.q (qPowNeg L s)).sum = _
      rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl

/-! ## Section 5: Proof of `cor46Family_of` -/

/-- **Corollary 4.6, family form**, deduced from Corollary 4.3 and Fact 4.5. -/
theorem cor46Family_of (h43 : Cor43) (h45 : Fact45) : Cor46Family := by
  classical
  intro p k l B F hB hVal hInt
  -- Step 1: apply Corollary 4.3 and intersect each `V_i` with `B`.
  obtain ⟨N₀, r, β, D, hβ_qf, hD_valid, hL₀⟩ := h43 F
  let V : (i : Fin r) → LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin (D i).m)) :=
    fun i => (D i).V ⊓ B.relabel Sum.inl
  have hV_qf : ∀ i, (V i).IsQF := fun i =>
    (hD_valid i).1.inf (isQF_relabel hB Sum.inl)
  have hV_fibres : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ i, VrvConstFibres ϖ B (V i) := by
    intro K _ ϖ hK i b hb
    have hD_fib := (hD_valid i).2.2 K ϖ hK |>.1 b hb
    constructor
    · intro u hu hVu
      obtain ⟨hDV, hBu⟩ := (holds_inf_local ϖ _ _ _).mp hVu
      have hBb : Holds ϖ B b := (holds_relabel_local ϖ B Sum.inl _).mp hBu
      exact ⟨hBb, (hD_fib.1 u hu hDV).2⟩
    · intro u u' hu hu' hVu hVu'
      exact hD_fib.2 u u' hu hu'
        ((holds_inf_local ϖ _ _ _).mp hVu).1 ((holds_inf_local ϖ _ _ _).mp hVu').1
  have hfibre_eq (i : Fin r) (L : PointedLocalField) (b : Fin p → L.carrier)
      (hBb : L.HoldsAt B b Fin.elim0) :
      fibreRVL (V i) L b = fibreRVL (D i).V L b := by
    ext u
    simp only [fibreRVL, PointedLocalField.HoldsAt₂, Set.mem_ofPred_eq, V, holds_inf_local,
      holds_relabel_local]
    exact and_iff_left hBb
  -- Step 2: transfer `expL = n_i` and `IntegralParams B`.
  choose n N_val hN_val using fun i : Fin r => transfer_expL_eq B hB hVal (D i) (hD_valid i)
  obtain ⟨N_int, hN_int⟩ := transfer_integralParams B hB hInt
  let N : ℕ := max N₀ (max N_int (Finset.univ.sup N_val))
  have hN0_le : N₀ ≤ N := le_max_left _ _
  have hNint_le : N_int ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hNval_le (i : Fin r) : N_val i ≤ N :=
    (Finset.le_sup (Finset.mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Step 3: for each `i`, either `V_{i,b}(L)` is always empty (take `R i = []`), or fix a witness
  -- `(L₀, b₀)` and apply Claims (i)–(ii) and Fact 4.5 to construct `R i`.
  let P (i : Fin r) : Set (Fin (D i).ℓ → ℤ) :=
    {γ | (fun idx => ((Fin.append γ (n i) idx : ℤ) : ℚ)) ∈ (D i).Δ.eval ℚ}
  let Active (i : Fin r) : Prop :=
    ∃ (L₀ : PointedLocalField) (b₀ : Fin p → L₀.carrier),
      N < L₀.p ∧ ordZ L₀.carrier L₀.point = 1 ∧
      L₀.HoldsAt B b₀ Fin.elim0 ∧ L₀.HoldsAt (β i) b₀ Fin.elim0 ∧
      (fibreRVL (D i).V L₀ b₀).Nonempty
  have hR_ex : ∀ i : Fin r, ∃ R_i : List (DenefTerm l),
      Active i → ∀ (L : PointedLocalField) (s : Fin l → ℝ), (∀ j, 0 ≤ s j) →
        (∑' γ : P i, (L.q : ℝ≥0∞) ^ (-((linForm (D i).h (Fin.append γ.1 (n i)) : ℝ) +
            ∑ j : Fin l, s j * (linForm ((D i).g j) (Fin.append γ.1 (n i)) : ℝ)))) =
          ENNReal.ofReal (denefEval R_i L.q (qPowNeg L s)) := by
    intro i
    by_cases hact : Active i
    · obtain ⟨L₀, b₀, hL₀p, hπ₀, hBb₀, hβb₀, hVne₀⟩ := hact
      obtain ⟨hdef₀, _, hexp₀, higu₀⟩ := hL₀ L₀ (lt_of_le_of_lt hN0_le hL₀p) b₀
      have hexpL₀ : (D i).expL L₀ b₀ = n i :=
        hN_val i L₀ (lt_of_le_of_lt (hNval_le i) hL₀p) hπ₀ b₀ hBb₀ (hdef₀ i)
      have hdelta₀ : (D i).deltaL L₀ b₀ = P i := by
        simp only [UnifTerm.deltaL, hexpL₀, P]
      have hb₀_int : ∀ a : Fin p, vL L₀.carrier (b₀ a) ≤ 1 :=
        hN_int L₀ (lt_of_le_of_lt hNint_le hL₀p) b₀ hBb₀
      -- Claim (i): `h(γ, n_i) ∈ ℤ` and `g_j(γ, n_i) ∈ ℕ` for all `γ ∈ P i`.
      have hClaim1 : ∀ γ ∈ P i,
          (∃ m : ℤ, linForm (D i).h (Fin.append γ (n i)) = m) ∧
          ∀ j : Fin l, ∃ m : ℕ, linForm ((D i).g j) (Fin.append γ (n i)) = m := by
        intro γ hγ
        have hγ' : γ ∈ (D i).deltaL L₀ b₀ := hdelta₀.symm ▸ hγ
        obtain ⟨hh_int, x, hx_int, hx_ne, hg_eq⟩ := hexp₀ i hβb₀ hVne₀ γ hγ'
        rw [hexpL₀] at hh_int hg_eq
        refine ⟨hh_int, fun j => ?_⟩
        have hv_le : vL L₀.carrier (polyAt L₀ (F j) b₀ x) ≤ 1 :=
          vL_polyAt_le_one L₀ (F j) hb₀_int hx_int
        have hord_nn : 0 ≤ ordZ L₀.carrier (polyAt L₀ (F j) b₀ x) :=
          (vL_le_one_iff (hx_ne j)).mp hv_le
        refine ⟨(ordZ L₀.carrier (polyAt L₀ (F j) b₀ x)).toNat, ?_⟩
        rw [hg_eq j]
        have : (((ordZ L₀.carrier (polyAt L₀ (F j) b₀ x)).toNat : ℤ)) =
            ordZ L₀.carrier (polyAt L₀ (F j) b₀ x) := Int.toNat_of_nonneg hord_nn
        exact_mod_cast this.symm
      -- Claim (ii): `∑_{γ ∈ P i} q_{L₀}^{-h(γ, n_i)} < ∞`.
      have hClaim2 :
          (∑' γ : P i, (L₀.q : ℝ≥0∞) ^ (-(linForm (D i).h (Fin.append γ.1 (n i)) : ℝ))) < ⊤ := by
        have hval_lt : (D i).valueL L₀ b₀ 0 < ⊤ := by
          have hle : (D i).valueL L₀ b₀ 0 ≤ unifRHS β D L₀ b₀ 0 := by
            unfold unifRHS
            have hterm_eq : (D i).valueL L₀ b₀ 0 =
                if L₀.HoldsAt (β i) b₀ Fin.elim0 then (D i).valueL L₀ b₀ 0 else 0 := by
              rw [ite_eq_left hβb₀]
            rw [hterm_eq]
            exact Finset.single_le_sum (f := fun j => if L₀.HoldsAt (β j) b₀ Fin.elim0 then
              (D j).valueL L₀ b₀ 0 else 0) (fun _ _ => zero_le) (Finset.mem_univ i)
          rw [← higu₀ 0 (fun _ => le_rfl)] at hle
          exact lt_of_le_of_lt hle (igusaIntegral_zero_lt_top L₀ F b₀)
        unfold UnifTerm.valueL at hval_lt
        have hc1 : ((fibreRVL (D i).V L₀ b₀).encard : ℝ≥0∞) ≠ 0 := by
          have hpos : 0 < (fibreRVL (D i).V L₀ b₀).encard := Set.encard_pos.mpr hVne₀
          exact_mod_cast hpos.ne'
        have hc2 : ((L₀.q : ℝ≥0∞) - 1) ^ (D i).ℓ ≠ 0 := by
          have hq1 : (1 : ℝ≥0∞) < (L₀.q : ℝ≥0∞) := by exact_mod_cast one_lt_q L₀.carrier
          exact pow_ne_zero _ (tsub_pos_of_lt hq1).ne'
        have hsum_lt : (∑' γ : (D i).deltaL L₀ b₀, (L₀.q : ℝ≥0∞) ^ (-((D i).expo L₀ b₀ 0 γ))) < ⊤ := by
          by_contra htop
          have heq : (∑' γ : (D i).deltaL L₀ b₀, (L₀.q : ℝ≥0∞) ^ (-((D i).expo L₀ b₀ 0 γ))) = ⊤ :=
            top_le_iff.mp (le_of_not_gt htop)
          rw [heq, ENNReal.mul_top (mul_ne_zero hc1 hc2)] at hval_lt
          exact lt_irrefl ⊤ hval_lt
        have heq_sum :
            (∑' γ : P i, (L₀.q : ℝ≥0∞) ^ (-(linForm (D i).h (Fin.append γ.1 (n i)) : ℝ))) =
              ∑' γ : (D i).deltaL L₀ b₀, (L₀.q : ℝ≥0∞) ^ (-((D i).expo L₀ b₀ 0 γ)) := by
          let eP : P i ≃ (D i).deltaL L₀ b₀ := Equiv.subtypeEquivRight fun γ => by rw [hdelta₀]
          rw [← Equiv.tsum_eq eP]
          congr 1
          funext γ
          simp only [UnifTerm.expo, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
            eP, Equiv.subtypeEquivRight_apply_coe, hexpL₀]
        rwa [heq_sum]
      obtain ⟨I, _, d, v, w, hw, hP_eq, hdisj⟩ :=
        gammaNormalForm_slice_disjoint_linSets h45 (D i).Δ (n i)
      obtain ⟨R_i, hR_i⟩ :=
        denefList_of_disjoint_linSets (D i).h (D i).g (n i) (P i) L₀ hClaim1 hClaim2
          I d v w hw hP_eq hdisj
      exact ⟨R_i, fun _ => hR_i⟩
    · exact ⟨[], fun h => (hact h).elim⟩
  choose R hR using hR_ex
  -- Step 4: assemble the family result.
  refine ⟨N, r, β, fun i => (D i).m, V, fun i => (D i).ℓ, R, hβ_qf, hV_qf, hV_fibres, ?_⟩
  intro L hLp hπ b hBb
  obtain ⟨hdef, hVconst, _, higu⟩ := hL₀ L (lt_of_le_of_lt hN0_le hLp) b
  refine ⟨fun i => ?_, fun s hs => ?_⟩
  · unfold VrvConstL
    rw [hfibre_eq i L b hBb]
    exact hVconst i
  · rw [denefIntegral_eq_igusaIntegral L F b s hs, higu s (fun j => (hs j).le)]
    unfold unifRHS
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hβb : L.HoldsAt (β i) b Fin.elim0
    · rw [ite_eq_left hβb, ite_eq_left hβb]
      by_cases hVne : (fibreRVL (D i).V L b).Nonempty
      · have hact : Active i := ⟨L, b, hLp, hπ, hBb, hβb, hVne⟩
        have hexpL : (D i).expL L b = n i :=
          hN_val i L (lt_of_le_of_lt (hNval_le i) hLp) hπ b hBb (hdef i)
        have hdelta : (D i).deltaL L b = P i := by
          simp only [UnifTerm.deltaL, hexpL, P]
        unfold UnifTerm.valueL denefTermL
        rw [hfibre_eq i L b hBb]
        congr 1
        let eP : P i ≃ (D i).deltaL L b := Equiv.subtypeEquivRight fun γ => by rw [hdelta]
        rw [← Equiv.tsum_eq eP]
        have hfun : (fun γ : P i => (L.q : ℝ≥0∞) ^ (-((D i).expo L b s (eP γ)))) =
            fun γ : P i => (L.q : ℝ≥0∞) ^ (-((linForm (D i).h (Fin.append γ.1 (n i)) : ℝ) +
              ∑ j : Fin l, s j * (linForm ((D i).g j) (Fin.append γ.1 (n i)) : ℝ))) := by
          funext γ
          simp only [UnifTerm.expo, eP, Equiv.subtypeEquivRight_apply_coe, hexpL]
        rw [hfun]
        exact hR i hact L s (fun j => (hs j).le)
      · have hemp : fibreRVL (D i).V L b = ∅ := Set.not_nonempty_iff_eq_empty.mp hVne
        unfold UnifTerm.valueL denefTermL
        rw [hfibre_eq i L b hBb, hemp, Set.encard_empty]
        simp
    · rw [ite_eq_right hβb, ite_eq_right hβb]

/-! ## Section 6: Rational function assembly and proof of `cor46_of` -/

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

/-- **Corollary 4.6**, deduced from its family form `Cor46Family` and `ValuesInZPi ⊤`. -/
theorem cor46_of (hF : Cor46Family) (hV : ValuesInZPi (⊤ : LRVpt.Formula (Fin 0 ⊕ Fin 0))) :
    Cor46 := by
  intro k l F _
  -- Identify `Fin k` with `Fin (0 + k)`.
  let e : Fin k ≃ Fin (0 + k) := finCongr (zero_add k).symm
  let F' : Fin l → MvPolynomial (Fin (0 + k)) ℤ := fun j => MvPolynomial.rename e (F j)
  have hpoly (L : PointedLocalField) (j : Fin l) (x : Fin k → L.carrier) :
      polyAt L (F' j) Fin.elim0 x = MvPolynomial.aeval x (F j) := by
    unfold polyAt F'
    rw [MvPolynomial.aeval_rename]
    have harg : Fin.append Fin.elim0 x ∘ e = x := by
      funext i
      have hi : e i = Fin.natAdd 0 i := Fin.ext (by simp [e])
      change Fin.append Fin.elim0 x (e i) = x i
      rw [hi, Fin.append_right]
    rw [harg]
  have hint_eq (L : PointedLocalField) (s : Fin l → ℝ) :
      denefIntegral L F' Fin.elim0 s = denefIntegral0 L F s := by
    unfold denefIntegral denefIntegral0
    simp_rw [hpoly]
  -- Apply `Cor46Family` with `p = 0`, `B = ⊤`.
  have hIntTop : IntegralParams (⊤ : LRVpt.Formula (Fin 0 ⊕ Fin 0)) := by
    intro _ _ _ _ _ _ _ i
    exact Fin.elim0 i
  obtain ⟨N₀, r, β, m, V₀, ℓ, R₀, hβ_qf, hV₀_qf, hV₀_fib, hL₀⟩ :=
    hF (⊤ : LRVpt.Formula (Fin 0 ⊕ Fin 0)) F' BoundedFormula.IsQF.top hV hIntTop
  -- Replace each quantifier-free sentence `β i` by its eventually constant truth value.
  choose truth N_β hN_β using fun i : Fin r => eventually_const_of_isQF_sentence (β i) (hβ_qf i)
  let N : ℕ := max N₀ (Finset.univ.sup N_β)
  let V : (i : Fin r) → LRVpt.Formula ((Fin 0 ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin (m i))) :=
    fun i => if truth i = true then V₀ i else ⊥
  let R : Fin r → List (DenefTerm l) :=
    fun i => if truth i = true then R₀ i else []
  have hV_qf : ∀ i, (V i).IsQF := fun i => by
    dsimp only [V]
    split_ifs
    · exact hV₀_qf i
    · exact BoundedFormula.isQF_bot
  have hV_fib : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ i, VrvConstFibres ϖ ⊤ (V i) := by
    intro K _ ϖ hK i
    dsimp only [V]
    split_ifs
    · exact hV₀_fib K ϖ hK i
    · intro b _
      constructor
      · intro u _ hbot; exact False.elim hbot
      · intro u _ _ _ hbot; exact False.elim hbot
  refine ⟨N, r, m, V, ℓ, R, hV_qf, hV_fib, ?_⟩
  intro L hLp hπ
  have hLp0 : N₀ < L.p := lt_of_le_of_lt (le_max_left _ _) hLp
  have hTop : L.HoldsAt (⊤ : LRVpt.Formula (Fin 0 ⊕ Fin 0)) Fin.elim0 Fin.elim0 :=
    holds_top_local L.pt _
  obtain ⟨hV₀_const, hsum₀⟩ := hL₀ L hLp0 hπ Fin.elim0 hTop
  have hV_const : ∀ i, VrvConstL (V i) L Fin.elim0 := by
    intro i
    dsimp only [V]
    split_ifs
    · exact hV₀_const i
    · constructor
      · intro u hu; exact False.elim hu
      · intro u hu; exact False.elim hu
  have hsum : ∀ s : Fin l → ℝ, (∀ j, 0 < s j) →
      denefIntegral0 L F s = ∑ i : Fin r, denefTermL L (V i) (ℓ i) (R i) Fin.elim0 s := by
    intro s hs
    rw [← hint_eq L s, hsum₀ s hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hNβ : N_β i < L.p :=
      lt_of_le_of_lt ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)) hLp
    have hβ_iff := hN_β i L hNβ
    dsimp only [V, R]
    by_cases ht : truth i = true
    · rw [ite_eq_left (hβ_iff.mpr ht), ite_eq_left ht, ite_eq_left ht]
    · rw [ite_eq_right (mt hβ_iff.mp ht), ite_eq_right ht, ite_eq_right ht]
      unfold denefTermL
      have hemp : fibreRVL (⊥ : LRVpt.Formula ((Fin 0 ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin (m i)))) L Fin.elim0 = ∅ := by
        ext u; exact iff_of_false (fun h => h) (Set.notMem_empty u)
      rw [hemp, Set.encard_empty]
      simp
  refine ⟨hV_const, hsum, ?_⟩
  -- Rationality clause: express each term as `ENNReal.ofReal (c i * denefEval (R i) ...)` and
  -- combine the rational functions over a common denominator.
  let c : Fin r → ℚ := fun i =>
    ((fibreRVL (V i) L Fin.elim0).ncard : ℚ) * ((L.q - 1 : ℕ) : ℚ) ^ (ℓ i)
  obtain ⟨P, Q, hPQ⟩ := exists_ratFunc_finset_sum L c R
  refine ⟨P, Q, fun s hs => ?_⟩
  obtain ⟨hQ_ne, hPQ_eq⟩ := hPQ s hs
  have hterm_ofReal (i : Fin r) :
      denefTermL L (V i) (ℓ i) (R i) Fin.elim0 s =
        ENNReal.ofReal ((c i : ℝ) * denefEval (R i) L.q (qPowNeg L s)) := by
    have hfin : (fibreRVL (V i) L Fin.elim0).Finite := finite_fibreRVL_of_vrvConstL (hV_const i)
    have henc : ((fibreRVL (V i) L Fin.elim0).encard : ℝ≥0∞) =
        ENNReal.ofReal ((fibreRVL (V i) L Fin.elim0).ncard : ℝ) := by
      rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    have hqsub : ((L.q : ℝ≥0∞) - 1) ^ (ℓ i) =
        ENNReal.ofReal (((L.q - 1 : ℕ) : ℝ) ^ (ℓ i)) := by
      have hq1 : 1 ≤ L.q := (one_lt_q L.carrier).le
      have h1 : (L.q : ℝ≥0∞) - 1 = ENNReal.ofReal ((L.q - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hq1, Nat.cast_one, ENNReal.ofReal_sub _ zero_le_one,
          ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      rw [h1, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    have hnn1 : 0 ≤ ((fibreRVL (V i) L Fin.elim0).ncard : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ ((L.q - 1 : ℕ) : ℝ) ^ (ℓ i) := pow_nonneg (Nat.cast_nonneg _) _
    have hc_real : (c i : ℝ) =
        ((fibreRVL (V i) L Fin.elim0).ncard : ℝ) * ((L.q - 1 : ℕ) : ℝ) ^ (ℓ i) := by
      simp [c]
    unfold denefTermL
    rw [henc, hqsub, ← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (mul_nonneg hnn1 hnn2),
      hc_real]
  have hdenef_nonneg (i : Fin r) : 0 ≤ denefEval (R i) L.q (qPowNeg L s) := by
    unfold denefEval
    exact List.sum_nonneg fun x hx => by
      obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hx
      exact denefTerm_eval_nonneg L τ s fun j => (hs j).le
  have hterm_nonneg (i : Fin r) :
      0 ≤ (c i : ℝ) * denefEval (R i) L.q (qPowNeg L s) := by
    refine mul_nonneg ?_ (hdenef_nonneg i)
    simp only [c, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hint_ofReal :
      denefIntegral0 L F s =
        ENNReal.ofReal (∑ i : Fin r, (c i : ℝ) * denefEval (R i) L.q (qPowNeg L s)) := by
    rw [hsum s hs]
    simp_rw [hterm_ofReal]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hterm_nonneg i]
  refine ⟨hQ_ne, ?_, ?_⟩
  · rw [hint_ofReal]
    exact ENNReal.ofReal_ne_top
  · rw [hint_ofReal, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hterm_nonneg i), hPQ_eq]

end SpecializingHK.PaperII.Section4
