import SpecializingHK.PaperII.Section4.Statements

/-!
# Paper II, §4.1: non-invariance of `ev^Γ_L` under translations

Proves `Prop41NotInvariant` from `SpecializingHK.PaperII.Section4.Statements` (the paragraph after
Proposition 4.1 in `paper/uniform-integration.tex`, line 343): the factor `ev^Γ_L` alone is not
invariant under translations by `δ` when `δ` is not in the value group of `L`.

Example (`m = 1`, no tags `a = 0`):
* `I = {0}` (`I^♯ = {w ∈ RV | vrv(w) = 0}`), with `σ = 0` presented by `(1, t = 1)`.
* `δ = vv(ϖ) / 2` (`δ^♯ = {d ∈ RV | 2 · vrv(d) = vv(ϖ)}`).
* `J = I + δ = {δ}` (`J^♯ = {w ∈ RV | 2 · vrv(w) = vv(ϖ)}`), with `σ_δ = -δ` presented by
  `(2, t · rv(ϖ) = 1)`.

In every model `(K, ϖ)` of `ACVFpt`, `VF` is algebraically closed so `ϖ` has a square root `η`,
giving `rv(η) ∈ δ^♯`; using the `CommGroupWithZero` structure on `RV` (`RVOperations`), `I` and
`J` are objects of `μΓ[1]`, `δS` defines `δ^♯`, and `IsTranslate I J rfl δS 0 ϖ` holds. In any
`L ∈ 𝔏` with `ordZ L.carrier L.point = 1`, `I(L) = {0}` with `σ(0) = 0` so `ev^Γ_L(I) = 1`, while
`J(L) = ∅` (as `2 · vrv(w) = 1` has no integer solution) so `ev^Γ_L(J) = 0`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open scoped ENNReal ValuativeRel
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

namespace SpecializingHK.PaperII.Section4

/-! ## The example codes -/

/-- `I = {0}` (`I^♯ = {w ∈ RV | vrv(w) = 0}`) with `σ = 0` presented by `(1, t = 1)`. -/
private abbrev exI : GammaCode 1 where
  a := 0
  dom := vrvEqF (Term.var (Sum.inr 0)) PtTerm.rvOne
  pres := ⟨1, by norm_num, (Term.var (Sum.inr 0)).equal PtTerm.rvOne⟩

/-- `δ^♯ = {d ∈ RV | 2 · vrv(d) = vv(ϖ)}` (`δ = vv(ϖ) / 2`). -/
private abbrev exDeltaS : LRVpt.Formula (Fin 1) :=
  vrvEqF (rvMulT (Term.var 0) (Term.var 0)) (PtTerm.rv tPt)

/-- `J = I + δ = {δ}` (`J^♯ = {w ∈ RV | 2 · vrv(w) = vv(ϖ)}`) with `σ_δ = -δ` presented by
`(2, t · rv(ϖ) = 1)`. -/
private abbrev exJ : GammaCode 1 where
  a := 0
  dom := vrvEqF (rvMulT (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))) (PtTerm.rv tPt)
  pres := ⟨2, by norm_num, (rvMulT (Term.var (Sum.inr 0)) (PtTerm.rv tPt)).equal PtTerm.rvOne⟩

/-! ## Quantifier-freeness -/

private theorem exI_isQF : exI.IsQF :=
  ⟨(BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF,
    (BoundedFormula.IsAtomic.equal _ _).isQF⟩

private theorem exJ_isQF : exJ.IsQF :=
  ⟨(BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF,
    (BoundedFormula.IsAtomic.equal _ _).isQF⟩

private theorem exDeltaS_isQF : exDeltaS.IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF

/-! ## Term and formula semantics in an arbitrary model of `ACVFpt` -/

section ACVFModel

private theorem sq_eq_sq_iff_of_locgwz {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    {a b : Γ} : a * a = b * b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  by_cases ha : a = 0
  · subst ha
    rw [zero_mul] at h
    exact (mul_eq_zero.mp h.symm).elim Eq.symm Eq.symm
  · by_cases hb : b = 0
    · subst hb
      rw [zero_mul] at h
      exact (mul_eq_zero.mp h).elim id id
    · have ha_pos : 0 < a := zero_lt_iff.mpr ha
      have hb_pos : 0 < b := zero_lt_iff.mpr hb
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact absurd h (ne_of_lt ((mul_lt_mul_of_pos_left hab ha_pos).trans
          (mul_lt_mul_of_pos_right hab hb_pos)))
      · rfl
      · exact absurd h.symm (ne_of_lt ((mul_lt_mul_of_pos_left hba hb_pos).trans
          (mul_lt_mul_of_pos_right hba ha_pos)))

variable {K : Type} [LRV.Structure K] (ϖ : K)

/-- Evaluation of an `L_RV(ϖ)`-term in `(K, ϖ)`, keeping `K` and `Section2.Pointed K ϖ` cleanly
separated for rewriting. -/
private def evalT {α : Type} (t : LRVpt.Term α) (a : α → K) : K :=
  t.realize (M := Section2.Pointed K ϖ) (Section2.Pointed.mk ϖ ∘ a)

private theorem evalT_var {α : Type} (i : α) (a : α → K) :
    evalT ϖ (Term.var i) a = a i := rfl

private theorem evalT_rvOne {α : Type} (a : α → K) :
    evalT ϖ (PtTerm.rvOne : LRVpt.Term α) a = iRVOne (M := K) := by
  change Structure.funMap (L := LRV) Fn.rvOne _ = iRVOne (M := K)
  exact congrArg (Structure.funMap (L := LRV) Fn.rvOne) (Subsingleton.elim _ _)

private theorem evalT_rv_tPt {α : Type} (a : α → K) :
    evalT ϖ (PtTerm.rv tPt : LRVpt.Term α) a = iRv (M := K) ϖ :=
  Term.realize_functions_apply₁ (L := LRVpt) (M := Section2.Pointed K ϖ)
    (f := Sum.inl Fn.rvMap) (t := tPt) (v := Section2.Pointed.mk ϖ ∘ a)

private theorem evalT_rvMulT {α : Type} (s t : LRVpt.Term α) (a : α → K) :
    evalT ϖ (rvMulT s t) a = iRVMul (M := K) (evalT ϖ s a) (evalT ϖ t a) :=
  Term.realize_functions_apply₂ (L := LRVpt) (M := Section2.Pointed K ϖ)
    (f := Sum.inl Fn.rvMul) (t₁ := s) (t₂ := t) (v := Section2.Pointed.mk ϖ ∘ a)

private theorem holds_equal_pt {α : Type} (s t : LRVpt.Term α) (a : α → K) :
    Holds ϖ (s.equal t) a ↔ evalT ϖ s a = evalT ϖ t a :=
  Formula.realize_equal (M := Section2.Pointed K ϖ) (x := Section2.Pointed.mk ϖ ∘ a)

private theorem holds_vrvEqF_pt {α : Type} (s t : LRVpt.Term α) (a : α → K) :
    Holds ϖ (vrvEqF s t) a ↔
      iLe (M := K) (evalT ϖ s a) (evalT ϖ t a) ∧
        iLe (M := K) (evalT ϖ t a) (evalT ϖ s a) := by
  change (PtTerm.le s t ⊓ PtTerm.le t s).Realize (M := Section2.Pointed K ϖ)
      (Section2.Pointed.mk ϖ ∘ a) ↔ _
  rw [Formula.realize_inf]
  exact and_congr
    (Formula.realize_rel₂ (L := LRVpt) (M := Section2.Pointed K ϖ)
      (R := Sum.inl Rel.rvLe) (t₁ := s) (t₂ := t) (v := Section2.Pointed.mk ϖ ∘ a))
    (Formula.realize_rel₂ (L := LRVpt) (M := Section2.Pointed K ϖ)
      (R := Sum.inl Rel.rvLe) (t₁ := t) (t₂ := s) (v := Section2.Pointed.mk ϖ ∘ a))

private theorem holds_vrvEqF_rvSort [K ⊨ Axioms.ACVF] {α : Type}
    (s t : LRVpt.Term α) (a : α → K) (x y : CanonicalRV.RVSort K)
    (hs : evalT ϖ s a = x.val) (ht : evalT ϖ t a = y.val) :
    Holds ϖ (vrvEqF s t) a ↔ RVOperations.absoluteHom x = RVOperations.absoluteHom y := by
  rw [holds_vrvEqF_pt, hs, ht]
  have hxy := Values.valueEquiv_rv_le Values.presentationValuation Values.presentation_compatible x y
  have hyx := Values.valueEquiv_rv_le Values.presentationValuation Values.presentation_compatible y x
  rw [hxy, hyx]
  change (RVOperations.absoluteHom y ≤ RVOperations.absoluteHom x ∧
    RVOperations.absoluteHom x ≤ RVOperations.absoluteHom y) ↔ _
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩

private theorem evalT_rvPowT_rvSort [K ⊨ Axioms.ACVF] {α : Type}
    (t : LRVpt.Term α) (a : α → K) (x : CanonicalRV.RVSort K)
    (ht : evalT ϖ t a = x.val) (e : ℕ) :
    evalT ϖ (rvPowT t e) a = (x ^ e).val := by
  induction e with
  | zero =>
    rw [rvPowT, pow_zero, RVOperations.one_val]
    exact evalT_rvOne ϖ a
  | succ e ih =>
    rw [rvPowT, pow_succ, RVOperations.mul_val, evalT_rvMulT, ih, ht]

private theorem model_properties (hMod : ModelsTheory ϖ ACVFpt) :
    exI.IsObject ϖ ∧ exJ.IsObject ϖ ∧ IsGammaPoint exDeltaS ϖ ∧
      IsTranslate exI exJ rfl exDeltaS 0 ϖ := by
  obtain ⟨hACVF00, -, hpt⟩ := (modelsTheory_ACVFpt_iff ϖ).mp hMod
  have hACVF : K ⊨ Axioms.ACVF := model_acvf_of_model00 hACVF00
  let : K ⊨ Axioms.ACVF := hACVF
  let : IsAlgClosed (VFType (M := K)) := VFAlgClosed.isAlgClosed_vfType
  have : Finite (Fin exI.a → K) := show Finite (Fin 0 → K) by infer_instance
  have : Finite (Fin exJ.a → K) := show Finite (Fin 0 → K) by infer_instance
  -- Extract `ϖ ∈ VF` and `rv(ϖ) ≠ ∞` from `pointAxiom`
  have h1 : pointAxiom.Realize (M := Section2.Pointed K ϖ) := hpt
  simp only [Sentence.Realize, pointAxiom, Formula.realize_inf, Formula.realize_not,
    Formula.realize_equal] at h1
  have hiVFϖ : iVF ϖ :=
    (Formula.realize_rel₁ (L := LRVpt) (M := Section2.Pointed K ϖ) (R := Sum.inl Rel.memVF)
      (t := tPt) (v := (default : Empty → Section2.Pointed K ϖ))).mp h1.1.1
  have hrvϖ_ne_raw : iRv ϖ ≠ iRVZero := by
    have hne := h1.1.2
    have hrv : (PtTerm.rv (tPt : LRVpt.Term Empty)).realize
        (M := Section2.Pointed K ϖ) default = Section2.Pointed.mk ϖ (iRv ϖ) :=
      Term.realize_functions_apply₁ (L := LRVpt) (M := Section2.Pointed K ϖ)
        (f := Sum.inl Fn.rvMap) (t := tPt) (v := (default : Empty → Section2.Pointed K ϖ))
    have hrv0 : (PtTerm.rvZero : LRVpt.Term Empty).realize
        (M := Section2.Pointed K ϖ) default = Section2.Pointed.mk ϖ iRVZero := by
      change Structure.funMap (L := LRV) Fn.rvZero _ = Structure.funMap (L := LRV) Fn.rvZero _
      congr 1
      exact Subsingleton.elim _ _
    rw [hrv, hrv0] at hne
    exact hne
  let ϖ_vf : VFType (M := K) := ⟨ϖ, hiVFϖ⟩
  let rvϖ : CanonicalRV.RVSort K := RVOperations.rvHom ϖ_vf
  have hrvϖ_val : rvϖ.val = iRv ϖ := rfl
  have hrvϖ_ne : rvϖ ≠ 0 := by
    intro h0
    apply hrvϖ_ne_raw
    rw [← hrvϖ_val, h0, RVOperations.zero_val]
  have habs_rvϖ_ne : RVOperations.absoluteHom rvϖ ≠ 0 :=
    mt (RVOperations.absolute_eq_zero rvϖ).mp hrvϖ_ne
  -- Square root `η` of `ϖ` in the algebraically closed field `VFType K`
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq ϖ_vf (by norm_num : 0 < 2)
  let d₀ : CanonicalRV.RVSort K := RVOperations.rvHom η
  have hd₀_sq : d₀ * d₀ = rvϖ := by
    have hη' : η * η = ϖ_vf := (pow_two η).symm.trans hη
    change RVOperations.rvHom η * RVOperations.rvHom η = RVOperations.rvHom ϖ_vf
    rw [← map_mul, hη']
  have hd₀_ne : d₀ ≠ 0 := by
    intro h0
    apply hrvϖ_ne
    rw [← hd₀_sq, h0, zero_mul]
  have habs_d₀_sq : RVOperations.absoluteHom d₀ * RVOperations.absoluteHom d₀ =
      RVOperations.absoluteHom rvϖ := by
    rw [← map_mul, hd₀_sq]
  -- Semantic characterizations of `exI`, `exJ`, `exDeltaS` on `CanonicalRV.RVSort K`
  have hI_dom (w : Fin 1 → K) (τ : Fin exI.a → K) (hw : ∀ i, iRV (w i)) :
      Holds ϖ exI.dom (exI.assignK w τ) ↔
        RVOperations.absoluteHom (⟨w 0, hw 0⟩ : CanonicalRV.RVSort K) = 1 := by
    have hv : evalT ϖ (Term.var (Sum.inr 0) : LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ Fin (1 + exI.a)))
        (exI.assignK w τ) = (⟨w 0, hw 0⟩ : CanonicalRV.RVSort K).val :=
      Fin.append_left w τ (0 : Fin 1)
    have h1r : evalT ϖ (PtTerm.rvOne : LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ Fin (1 + exI.a)))
        (exI.assignK w τ) = (1 : CanonicalRV.RVSort K).val :=
      (evalT_rvOne ϖ _).trans RVOperations.one_val.symm
    change Holds ϖ (vrvEqF (Term.var (Sum.inr 0)) PtTerm.rvOne) (exI.assignK w τ) ↔ _
    rw [holds_vrvEqF_rvSort ϖ _ _ (exI.assignK w τ) _ _ hv h1r, map_one]
  have hI_pres (w : Fin 1 → K) (τ : Fin exI.a → K) (t : K) (ht : iRV t) :
      Holds ϖ exI.pres.graph (Sum.elim (exI.assignK w τ) fun _ => t) ↔
        (⟨t, ht⟩ : CanonicalRV.RVSort K) = 1 := by
    change Holds ϖ ((Term.var (Sum.inr 0)).equal PtTerm.rvOne)
      (Sum.elim (exI.assignK w τ) fun _ => t) ↔ _
    rw [holds_equal_pt, evalT_var, evalT_rvOne, ← RVOperations.one_val]
    change t = (1 : CanonicalRV.RVSort K).val ↔ _
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hDelta (d : K) (hd : iRV d) :
      Holds ϖ exDeltaS ![d] ↔
        RVOperations.absoluteHom (⟨d, hd⟩ : CanonicalRV.RVSort K) *
          RVOperations.absoluteHom (⟨d, hd⟩ : CanonicalRV.RVSort K) =
        RVOperations.absoluteHom rvϖ := by
    let dR : CanonicalRV.RVSort K := ⟨d, hd⟩
    have hsq : evalT ϖ (rvMulT (Term.var 0) (Term.var 0) : LRVpt.Term (Fin 1)) ![d] =
        (dR * dR).val := by
      rw [evalT_rvMulT, evalT_var, RVOperations.mul_val]
      rfl
    have hp : evalT ϖ (PtTerm.rv tPt : LRVpt.Term (Fin 1)) ![d] = rvϖ.val :=
      evalT_rv_tPt ϖ _
    change Holds ϖ (vrvEqF (rvMulT (Term.var 0) (Term.var 0)) (PtTerm.rv tPt)) ![d] ↔ _
    rw [holds_vrvEqF_rvSort ϖ _ _ ![d] (dR * dR) rvϖ hsq hp, map_mul]
  have hJ_dom (w : Fin 1 → K) (τ : Fin exJ.a → K) (hw : ∀ i, iRV (w i)) :
      Holds ϖ exJ.dom (exJ.assignK w τ) ↔
        RVOperations.absoluteHom (⟨w 0, hw 0⟩ : CanonicalRV.RVSort K) *
          RVOperations.absoluteHom (⟨w 0, hw 0⟩ : CanonicalRV.RVSort K) =
        RVOperations.absoluteHom rvϖ := by
    let wR : CanonicalRV.RVSort K := ⟨w 0, hw 0⟩
    have hv : evalT ϖ (Term.var (Sum.inr 0) : LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ Fin (1 + exJ.a)))
        (exJ.assignK w τ) = wR.val :=
      Fin.append_left w τ (0 : Fin 1)
    have hsq : evalT ϖ (rvMulT (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0)) :
        LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ Fin (1 + exJ.a))) (exJ.assignK w τ) = (wR * wR).val := by
      rw [evalT_rvMulT, hv, RVOperations.mul_val]
    have hp : evalT ϖ (PtTerm.rv tPt : LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ Fin (1 + exJ.a)))
        (exJ.assignK w τ) = rvϖ.val :=
      evalT_rv_tPt ϖ _
    change Holds ϖ (vrvEqF (rvMulT (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0)))
      (PtTerm.rv tPt)) (exJ.assignK w τ) ↔ _
    rw [holds_vrvEqF_rvSort ϖ _ _ (exJ.assignK w τ) (wR * wR) rvϖ hsq hp, map_mul]
  have hJ_pres (w : Fin 1 → K) (τ : Fin exJ.a → K) (t : K) (ht : iRV t) :
      Holds ϖ exJ.pres.graph (Sum.elim (exJ.assignK w τ) fun _ => t) ↔
        (⟨t, ht⟩ : CanonicalRV.RVSort K) = rvϖ⁻¹ := by
    let tR : CanonicalRV.RVSort K := ⟨t, ht⟩
    change Holds ϖ ((rvMulT (Term.var (Sum.inr 0)) (PtTerm.rv tPt)).equal PtTerm.rvOne)
      (Sum.elim (exJ.assignK w τ) fun _ => t) ↔ tR = rvϖ⁻¹
    rw [holds_equal_pt, evalT_rvMulT, evalT_var, evalT_rv_tPt, evalT_rvOne,
      ← RVOperations.one_val, ← hrvϖ_val]
    change iRVMul tR.val rvϖ.val = (1 : CanonicalRV.RVSort K).val ↔ tR = rvϖ⁻¹
    rw [← RVOperations.mul_val, ← Subtype.ext_iff]
    exact ⟨fun h => eq_inv_of_mul_eq_one_left h, fun h => by rw [h, inv_mul_cancel₀ hrvϖ_ne]⟩
  have hvrv_pair (x y : K) (hx : iRV x) (hy : iRV y) :
      Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![x, y] ↔
        RVOperations.absoluteHom (⟨x, hx⟩ : CanonicalRV.RVSort K) =
          RVOperations.absoluteHom (⟨y, hy⟩ : CanonicalRV.RVSort K) :=
    holds_vrvEqF_rvSort ϖ _ _ ![x, y] ⟨x, hx⟩ ⟨y, hy⟩ rfl rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `exI.IsObject ϖ`
    refine ⟨Set.toFinite _, ?_, ?_, ?_, ?_⟩
    · intro w τ hw _ hdom i
      rw [Fin.eq_zero i]
      have h1 := (hI_dom w τ hw).mp hdom
      intro h0
      have hw0 : (⟨w 0, hw 0⟩ : CanonicalRV.RVSort K) = 0 :=
        Subtype.ext (h0.trans RVOperations.zero_val.symm)
      rw [hw0, map_zero] at h1
      exact zero_ne_one h1
    · intro w w' τ hw hw' _ _ hdom hveq
      rw [hI_dom w' τ hw', ← (hvrv_pair (w 0) (w' 0) (hw 0) (hw' 0)).mp (hveq 0)]
      exact (hI_dom w τ hw).mp hdom
    · intro w τ _ _ _
      refine ⟨(1 : CanonicalRV.RVSort K).val, (1 : CanonicalRV.RVSort K).property, ?_, ?_, ?_⟩
      · intro h0
        exact one_ne_zero (Subtype.ext (h0.trans RVOperations.zero_val.symm) :
          (1 : CanonicalRV.RVSort K) = 0)
      · exact (hI_pres w τ _ (1 : CanonicalRV.RVSort K).property).mpr rfl
      · intro t' ht' hgr
        exact congrArg Subtype.val ((hI_pres w τ t' ht').mp hgr)
    · intro w w' τ t t' _ _ _ ht ht' _ _ _ hgr hgr'
      rw [hvrv_pair t t' ht ht', (hI_pres w τ t ht).mp hgr, (hI_pres w' τ t' ht').mp hgr']
  · -- 2. `exJ.IsObject ϖ`
    refine ⟨Set.toFinite _, ?_, ?_, ?_, ?_⟩
    · intro w τ hw _ hdom i
      rw [Fin.eq_zero i]
      have hsq := (hJ_dom w τ hw).mp hdom
      intro h0
      have hw0 : (⟨w 0, hw 0⟩ : CanonicalRV.RVSort K) = 0 :=
        Subtype.ext (h0.trans RVOperations.zero_val.symm)
      rw [hw0, map_zero, zero_mul] at hsq
      exact habs_rvϖ_ne hsq.symm
    · intro w w' τ hw hw' _ _ hdom hveq
      rw [hJ_dom w' τ hw', ← (hvrv_pair (w 0) (w' 0) (hw 0) (hw' 0)).mp (hveq 0)]
      exact (hJ_dom w τ hw).mp hdom
    · intro w τ _ _ _
      refine ⟨(rvϖ⁻¹ : CanonicalRV.RVSort K).val, (rvϖ⁻¹ : CanonicalRV.RVSort K).property,
        ?_, ?_, ?_⟩
      · intro h0
        exact inv_ne_zero hrvϖ_ne (Subtype.ext (h0.trans RVOperations.zero_val.symm))
      · exact (hJ_pres w τ _ (rvϖ⁻¹ : CanonicalRV.RVSort K).property).mpr rfl
      · intro t' ht' hgr
        exact congrArg Subtype.val ((hJ_pres w τ t' ht').mp hgr)
    · intro w w' τ t t' _ _ _ ht ht' _ _ _ hgr hgr'
      rw [hvrv_pair t t' ht ht', (hJ_pres w τ t ht).mp hgr, (hJ_pres w' τ t' ht').mp hgr']
  · -- 3. `IsGammaPoint exDeltaS ϖ`
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨d₀.val, d₀.property, ?_, (hDelta d₀.val d₀.property).mpr habs_d₀_sq⟩
      intro h0
      exact hd₀_ne (Subtype.ext (h0.trans RVOperations.zero_val.symm))
    · intro d hd hD h0
      have hsq := (hDelta d hd).mp hD
      have hd0 : (⟨d, hd⟩ : CanonicalRV.RVSort K) = 0 :=
        Subtype.ext (h0.trans RVOperations.zero_val.symm)
      rw [hd0, map_zero, zero_mul] at hsq
      exact habs_rvϖ_ne hsq.symm
    · intro d d' hd hd' hD hD'
      rw [hvrv_pair d d' hd hd']
      exact sq_eq_sq_iff_of_locgwz.mp (((hDelta d hd).mp hD).trans ((hDelta d' hd').mp hD').symm)
    · intro d d' hd hd' _ hD hveq
      rw [hDelta d' hd', ← (hvrv_pair d d' hd hd').mp hveq]
      exact (hDelta d hd).mp hD
  · -- 4. `IsTranslate exI exJ rfl exDeltaS 0 ϖ`
    refine ⟨?_, ?_⟩
    · intro w' τ hw' _
      constructor
      · intro hJ'
        have hsq' := (hJ_dom w' (τ ∘ Fin.cast rfl) hw').mp hJ'
        let w'R : CanonicalRV.RVSort K := ⟨w' 0, hw' 0⟩
        let wR : CanonicalRV.RVSort K := w'R * d₀⁻¹
        refine ⟨fun _ => wR.val, d₀.val, fun _ => wR.property, d₀.property,
          (hDelta d₀.val d₀.property).mpr habs_d₀_sq, ?_, ?_⟩
        · rw [hI_dom _ τ (fun _ => wR.property)]
          change RVOperations.absoluteHom wR = 1
          apply sq_eq_sq_iff_of_locgwz.mp
          rw [mul_one, map_mul, map_inv₀]
          have hcalc : (RVOperations.absoluteHom w'R * (RVOperations.absoluteHom d₀)⁻¹) *
              (RVOperations.absoluteHom w'R * (RVOperations.absoluteHom d₀)⁻¹) =
              (RVOperations.absoluteHom w'R * RVOperations.absoluteHom w'R) *
              (RVOperations.absoluteHom d₀ * RVOperations.absoluteHom d₀)⁻¹ := by
            rw [mul_inv]
            ac_rfl
          rw [hcalc, hsq', habs_d₀_sq, mul_inv_cancel₀ habs_rvϖ_ne]
        · funext j
          rw [Fin.eq_zero j]
          change w' 0 = Function.update (fun _ : Fin 1 => wR.val) 0 (iRVMul wR.val d₀.val) 0
          rw [Function.update_self, ← RVOperations.mul_val]
          change w'R.val = (w'R * d₀⁻¹ * d₀).val
          rw [inv_mul_cancel_right₀ hd₀_ne]
      · rintro ⟨w, d, hw, hd, hD, hI, rfl⟩
        rw [hJ_dom _ (τ ∘ Fin.cast rfl) hw']
        let wR : CanonicalRV.RVSort K := ⟨w 0, hw 0⟩
        let dR : CanonicalRV.RVSort K := ⟨d, hd⟩
        have hmul0 :
            (⟨Function.update w 0 (Structure.funMap (L := LRV) Fn.rvMul ![w 0, d]) 0, hw' 0⟩ :
              CanonicalRV.RVSort K) = wR * dR := by
          apply Subtype.ext
          change Function.update w 0 (iRVMul (w 0) d) 0 = (wR * dR).val
          rw [Function.update_self, RVOperations.mul_val]
        change RVOperations.absoluteHom
              ⟨Function.update w 0 (Structure.funMap (L := LRV) Fn.rvMul ![w 0, d]) 0, hw' 0⟩ *
            RVOperations.absoluteHom
              ⟨Function.update w 0 (Structure.funMap (L := LRV) Fn.rvMul ![w 0, d]) 0, hw' 0⟩ =
          RVOperations.absoluteHom rvϖ
        rw [hmul0, map_mul, (hI_dom w τ hw).mp hI, one_mul]
        exact (hDelta d hd).mp hD
    · intro w τ d t t' hw _ hd ht ht' hD _ hgrI hgrJ
      let tR : CanonicalRV.RVSort K := ⟨t, ht⟩
      let t'R : CanonicalRV.RVSort K := ⟨t', ht'⟩
      let dR : CanonicalRV.RVSort K := ⟨d, hd⟩
      have ht_eq : tR = 1 := (hI_pres w τ t ht).mp hgrI
      have ht'_eq : t'R = rvϖ⁻¹ :=
        (hJ_pres (Function.update w 0 (iRVMul (w 0) d)) (τ ∘ Fin.cast rfl) t' ht').mp hgrJ
      have hd_sq : RVOperations.absoluteHom dR * RVOperations.absoluteHom dR =
          RVOperations.absoluteHom rvϖ := (hDelta d hd).mp hD
      have hLHS : evalT ϖ (rvMulT (rvPowT (Term.var (0 : Fin 3)) exI.pres.n)
            (rvPowT (Term.var 2) (exI.pres.n * exJ.pres.n))) ![t', t, d] =
          (t'R ^ exI.pres.n * dR ^ (exI.pres.n * exJ.pres.n)).val := by
        rw [evalT_rvMulT, RVOperations.mul_val,
          evalT_rvPowT_rvSort ϖ (Term.var 0) ![t', t, d] t'R rfl exI.pres.n,
          evalT_rvPowT_rvSort ϖ (Term.var 2) ![t', t, d] dR rfl (exI.pres.n * exJ.pres.n)]
      have hRHS : evalT ϖ (rvPowT (Term.var (1 : Fin 3)) exJ.pres.n) ![t', t, d] =
          (tR ^ exJ.pres.n).val :=
        evalT_rvPowT_rvSort ϖ (Term.var 1) ![t', t, d] tR rfl exJ.pres.n
      rw [holds_vrvEqF_rvSort ϖ _ _ ![t', t, d] _ _ hLHS hRHS]
      change RVOperations.absoluteHom (t'R ^ 1 * dR ^ (1 * 2)) =
        RVOperations.absoluteHom (tR ^ 2)
      rw [ht_eq, ht'_eq, one_pow, map_one, pow_one, one_mul, pow_two, map_mul, map_inv₀, map_mul,
        hd_sq, inv_mul_cancel₀ habs_rvϖ_ne]

end ACVFModel

/-! ## Local-field evaluations when `ordZ L.carrier L.point = 1` -/

section LocalFieldEval

private theorem vrvZ_one_local (L : PointedLocalField) : vrvZ L.carrier 1 = 0 := by
  simpa only [ordZ_one] using
    vrvZ_rv (L := L.carrier) one_ne_zero (ACVFQE.Models.ConcreteValued.rv_one (vL L.carrier))

private theorem evalT_rvOne_local (L : PointedLocalField) {α : Type} (a : α → L.K) :
    evalT L.pt (PtTerm.rvOne : LRVpt.Term α) a = L.rvPt 1 :=
  (evalT_rvOne L.pt a).trans (ACVFQE.Models.ConcreteValued.rvOne_eq (vL L.carrier))

private theorem holds_vrvEqF_unit_local (L : PointedLocalField) {α : Type} (a : α → L.K)
    (s t : LRVpt.Term α) (x y : RVLUnit L.carrier)
    (hs : evalT L.pt s a = L.rvPt x) (ht : evalT L.pt t a = L.rvPt y) :
    Holds L.pt (vrvEqF s t) a ↔ vrvZ L.carrier x = vrvZ L.carrier y := by
  rw [holds_vrvEqF_pt, hs, ht]
  change iLe (M := L.K) (Sum.inr (some x)) (Sum.inr (some y)) ∧
    iLe (M := L.K) (Sum.inr (some y)) (Sum.inr (some x)) ↔ _
  rw [ACVFQE.Models.ConcreteValued.le_inr, ACVFQE.Models.ConcreteValued.le_inr,
    ← le_antisymm_iff]
  obtain ⟨cx, hcx, hrx⟩ := RVCalc.rv_surjective (vL L.carrier) x
  obtain ⟨cy, hcy, hry⟩ := RVCalc.rv_surjective (vL L.carrier) y
  rw [← hrx, ← hry, RVCalc.vrv_rv, RVCalc.vrv_rv, vrvZ_rv hcx hrx, vrvZ_rv hcy hry,
    eq_comm (a := vL L.carrier cy), vL_eq_iff hcx hcy]

private theorem exI_dom_local_iff (L : PointedLocalField) (w : Fin 1 → RVLUnit L.carrier)
    (τ : Fin exI.a → L.RV) :
    Holds L.pt exI.dom (exI.assignL L w τ) ↔ vrvZ L.carrier (w 0) = 0 := by
  have hw0 : evalT L.pt (Term.var (Sum.inr 0) : LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ Fin (1 + exI.a)))
      (exI.assignL L w τ) = L.rvPt (w 0) :=
    congrArg Sum.inr (Fin.append_left (fun i => some (w i)) τ (0 : Fin 1))
  change Holds L.pt (vrvEqF (Term.var (Sum.inr 0)) PtTerm.rvOne) (exI.assignL L w τ) ↔ _
  rw [holds_vrvEqF_unit_local L (exI.assignL L w τ) _ _ (w 0) 1 hw0 (evalT_rvOne_local L _),
    vrvZ_one_local]

private theorem exI_evGammaL (L : PointedLocalField) : exI.evGammaL L = 1 := by
  have : Subsingleton (Fin exI.a → L.RV) := show Subsingleton (Fin 0 → L.RV) by infer_instance
  let x₀ : (Fin exI.a → L.RV) × (Fin 1 → ℤ) := (Fin.elim0, fun _ => 0)
  have hx₀_mem : x₀ ∈ exI.pointsL L := by
    refine ⟨fun _ => 1, (exI_dom_local_iff L _ _).mpr (vrvZ_one_local L), fun i => ?_⟩
    exact vrvZ_one_local L
  have huniq : ∀ x : exI.pointsL L, x = ⟨x₀, hx₀_mem⟩ := by
    rintro ⟨⟨τ, γ⟩, w, hdom, hv⟩
    have hw0 : vrvZ L.carrier (w 0) = 0 := (exI_dom_local_iff L w τ).mp hdom
    apply Subtype.ext
    apply Prod.ext
    · exact Subsingleton.elim τ Fin.elim0
    · funext i
      rw [Fin.eq_zero i, ← hv 0, hw0]
  unfold GammaCode.evGammaL
  rw [tsum_eq_single ⟨x₀, hx₀_mem⟩ (fun x hx => (hx (huniq x)).elim)]
  have hsigma : exI.sigmaL L x₀ = ((0 : ℚ) : WithTop ℚ) := by
    unfold GammaCode.sigmaL
    rw [dite_eq_left hx₀_mem]
    let a : (Fin 0 ⊕ Fin 0) ⊕ Fin (1 + exI.a) → L.K := exI.assignL L hx₀_mem.choose x₀.1
    have hholds (t : RVLUnit L.carrier) : exI.pres.HoldsL L a t ↔ t = 1 := by
      unfold PresCode.HoldsL
      change Holds L.pt ((Term.var (Sum.inr 0)).equal PtTerm.rvOne)
        (Sum.elim a fun _ => L.rvPt t) ↔ t = 1
      rw [holds_equal_pt, evalT_var, evalT_rvOne_local]
      change (Sum.inr (some t) : L.K) = Sum.inr (some (1 : RVLUnit L.carrier)) ↔ t = 1
      simp
    have hex : ∃! t : RVLUnit L.carrier, exI.pres.HoldsL L a t :=
      ⟨1, (hholds 1).mpr rfl, fun t ht => (hholds t).mp ht⟩
    unfold PresCode.valueL
    rw [dite_eq_left hex, (hholds hex.choose).mp hex.choose_spec.1, vrvZ_one_local]
    change (((0 : ℚ) / (1 : ℚ) : ℚ) : WithTop ℚ) = ((0 : ℚ) : WithTop ℚ)
    norm_num
  rw [hsigma]
  have hsum : (∑ i : Fin 1, x₀.2 i) = 0 := by simp [x₀]
  rw [hsum]
  change qpowQ L.carrier (((0 : ℚ) : WithTop ℚ) + ((0 : ℚ) : WithTop ℚ)) = 1
  rw [← WithTop.coe_add, add_zero]
  change (L.q : ℝ≥0∞) ^ (-((0 : ℚ) : ℝ)) = 1
  simp

private theorem exJ_evGammaL (L : PointedLocalField) (hord : ordZ L.carrier L.point = 1) :
    exJ.evGammaL L = 0 := by
  let t₀ : RVLUnit L.carrier :=
    QuotientGroup.mk' (RVCalc.principalUnits (vL L.carrier)) (Units.mk0 L.point L.isPoint.1)
  have hrvpt : rvL L.carrier L.point = some t₀ := RVCalc.rv_of_ne L.isPoint.1
  have hvrvt₀ : vrvZ L.carrier t₀ = 1 := (vrvZ_rv L.isPoint.1 hrvpt).trans hord
  have hempty : IsEmpty (exJ.pointsL L) := by
    refine ⟨fun ⟨⟨τ, γ⟩, w, hdom, _⟩ => ?_⟩
    have hw0 : evalT L.pt (Term.var (Sum.inr 0) : LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ Fin (1 + exJ.a)))
        (exJ.assignL L w τ) = L.rvPt (w 0) :=
      congrArg Sum.inr (Fin.append_left (fun i => some (w i)) τ (0 : Fin 1))
    have hsq : evalT L.pt (rvMulT (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0)) :
        LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ Fin (1 + exJ.a))) (exJ.assignL L w τ) =
        L.rvPt (w 0 * w 0) := by
      rw [evalT_rvMulT, hw0]
      exact ACVFQE.Models.ConcreteValued.rvMul_eq (vL L.carrier) (some (w 0)) (some (w 0))
    have hp : evalT L.pt (PtTerm.rv tPt : LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ Fin (1 + exJ.a)))
        (exJ.assignL L w τ) = L.rvPt t₀ := by
      rw [evalT_rv_tPt]
      change iRv (M := L.K) (Sum.inl L.point) = L.rvPt t₀
      rw [ACVFQE.Models.ConcreteValued.rvMap_eq,
        show RVCalc.rv (vL L.carrier) L.point = some t₀ from hrvpt]
      rfl
    have hdom' : Holds L.pt
        (vrvEqF (rvMulT (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))) (PtTerm.rv tPt))
        (exJ.assignL L w τ) := hdom
    have heq := (holds_vrvEqF_unit_local L (exJ.assignL L w τ) _ _ (w 0 * w 0) t₀ hsq hp).mp hdom'
    rw [vrvZ_mul, hvrvt₀] at heq
    omega
  unfold GammaCode.evGammaL
  exact tsum_empty

end LocalFieldEval

/-! ## Main theorem -/

theorem prop41NotInvariant : Prop41NotInvariant :=
  ⟨exI, exJ, rfl, exDeltaS, exI_isQF, exJ_isQF, exDeltaS_isQF,
    fun _ _ ϖ hMod => model_properties ϖ hMod,
    fun L hord => ⟨exI_evGammaL L, exJ_evGammaL L hord⟩⟩

end SpecializingHK.PaperII.Section4
