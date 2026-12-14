import SpecializingHK.PaperII.Section5.Statements
import SpecializingHK.PaperI.Section4.FormulaKit
import SpecializingHK.PaperI.Section4.PointedBase

/-!
# Paper II, Definition 5.1: quantifier-free code of `𝐄[c]`

Definition 5.1 of `paper/uniform-integration.tex`:
"If `𝐄` is given by formulas then `𝐄[c]` is given by the evident formulas, which by quantifier
elimination in `ACVF` may be replaced by quantifier-free ones, as in Convention I.4.2."

This module states `Def51ShiftCodeQF` and proves `def51ShiftCodeQF : Def51ShiftCodeQF`, producing
a quantifier-free code `C : VFCode (p + 1) q k` with `C.IsQF` and `C.m = E.A.m` that:
* realizes `𝐄_b[c]` in every model of `ACVFpt` over every base containing `ϖ`, `b` and `c`;
* agrees with `E.shiftFibreL` and `E.A.formL` in every local field `L ∈ 𝔏` with `p_L > N`,
  uniformly for `(b, c)` satisfying `B` (without assuming separately that `ξ` defines a function
  in `L`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section6
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue)
open ACVFQE.Models.HenselianTheory (FieldInterpretation)

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3 SpecializingHK.PaperI.Section4
open SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section4 (vfTupleL)

/-- **Definition 5.1 (quantifier-free code of `𝐄[c]`)**:
"If `𝐄` is given by formulas then `𝐄[c]` is given by the evident formulas, which by quantifier
elimination in `ACVF` may be replaced by quantifier-free ones, as in Convention I.4.2."

Let:
* `B : LRVpt.Formula (Fin p ⊕ Fin q)` and `E : ExpCode p q k` with `E.IsFamily B` (in particular,
  `B`, `E.A`, and `E.ξ` are quantifier-free).

Then there exist `C : VFCode (p + 1) q k` and `h : C.m = E.A.m` such that `C.IsQF` and:
* (i) in every model `M ⊨ ACVF` with `ϖ ∈ T.base` and `ModelsTheory ϖ ACVFpt`, for every sorted
  tuple `s` in `T.base` satisfying `B`, every `c ∈ VF(T)`, every exponential datum `D` realized by
  `E` at `s`, and every `W` with `IsShift (le_refl T.base) D c W`, the code `C` realizes `W` at
  `ExpCode.snocParam s c.val`;
* (ii) there exists `N : ℕ` such that for every `L : PointedLocalField` with `N < L.p`, every
  `(b, c)` with `L.HoldsAt B b c`, every `c' : L.carrier`, and every `t : Fin E.A.m → L.RV`,
  ```
  C.fibreL L (Fin.snoc b c') c (fun j => t (Fin.cast h j)) = E.shiftFibreL L b c c' t
  ```
  and for every `x : Fin k → L.carrier`,
  ```
  C.formL L (Fin.snoc b c') c x (fun j => t (Fin.cast h j)) = E.A.formL L b c x t.
  ``` -/
def Def51ShiftCodeQF : Prop :=
  ∀ {p q k : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q)) (E : ExpCode p q k), E.IsFamily B →
    ∃ (C : VFCode (p + 1) q k) (h : C.m = E.A.m), C.IsQF ∧
      (∀ {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (hc : CanonicalStructure.IsCanonical (M := M))
        (T : PaperBase M) (ϖ : M), ϖ ∈ T.base → ModelsTheory ϖ ACVFpt →
        ∀ s : Fin p ⊕ Fin q → M, IsSorted s → (∀ i, s i ∈ T.base) → Holds ϖ B s →
        ∀ c : VF M, c.val ∈ (T.base : Set M) → ∀ D : ExpDatum hc T k, E.RealizesIn T ϖ s D →
        ∀ W : Obj hc T k, IsShift (le_refl T.base) D c W →
          C.RealizesIn hc T.toGammaGroundContext.base ϖ (ExpCode.snocParam s c.val) W) ∧
      ∃ N : ℕ, ∀ (L : PointedLocalField), N < L.p →
        ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
        ∀ (c' : L.carrier) (t : Fin E.A.m → L.RV),
          C.fibreL L (Fin.snoc b c') c (fun j => t (Fin.cast h j)) = E.shiftFibreL L b c c' t ∧
          ∀ x, C.formL L (Fin.snoc b c') c x (fun j => t (Fin.cast h j)) = E.A.formL L b c x t

section Helpers

private theorem qfSubst {α β : Type} {n : ℕ} {φ : LRV.BoundedFormula α n}
    (hφ : φ.IsQF) (f : α ⊕ Fin n → LRVpt.Term β) :
    ((incl.onFormula φ.toFormula).subst f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ h₁ h₂ => exact h₁.imp h₂

private theorem pointedQE {α : Type} (φ : LRVpt.Formula α) :
    ∃ ψ : LRVpt.Formula α, ψ.IsQF ∧
      ∀ (K : Type) [LRV.Structure K] (pt : K), ModelsTheory pt ACVFpt →
        ∀ a, Holds pt ψ a ↔ Holds pt φ a := by
  let ρ : LRV.Formula (Unit ⊕ α) := BoundedFormula.constantsVarsEquiv φ
  obtain ⟨χ, hχ, hqe⟩ := LocalAssembly.fullQE _ 0 ρ
  let f : (Unit ⊕ α) ⊕ Fin 0 → LRVpt.Term α :=
    Sum.elim (Sum.elim (fun _ => tPt) Term.var) Fin.elim0
  refine ⟨(incl.onFormula χ.toFormula).subst f, qfSubst hχ f, ?_⟩
  intro K _ pt hK a
  change ((incl.onBoundedFormula χ.toFormula).subst f).Realize
    (M := Pointed K pt) a default ↔ φ.Realize (M := Pointed K pt) a
  rw [BoundedFormula.realize_subst (M := Pointed K pt), LHom.realize_onBoundedFormula]
  have he : (fun i => (f i).realize (M := Pointed K pt) a) =
      Sum.elim (Sum.elim (fun _ => pt) a) Fin.elim0 := by
    funext i
    rcases i with (i | i) | i
    · rfl
    · rfl
    · exact i.elim0
  rw [he]
  change χ.toFormula.Realize (M := K) (Sum.elim (Sum.elim (fun _ => pt) a) Fin.elim0) ↔ _
  rw [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact (hqe K (canonicalACVF_of_ACVFpt hK) _ Fin.elim0).symm.trans
    (BoundedFormula.realize_constantsVarsEquiv (M := Pointed K pt) (φ := φ)
      (v := a) (xs := default))

private theorem holds_inf {K α : Type} [LRV.Structure K] (pt : K)
    (φ ψ : LRVpt.Formula α) (a : α → K) :
    Holds pt (φ ⊓ ψ) a ↔ Holds pt φ a ∧ Holds pt ψ a := Formula.realize_inf

private theorem holds_imp {K α : Type} [LRV.Structure K] (pt : K)
    (φ ψ : LRVpt.Formula α) (a : α → K) :
    Holds pt (φ.imp ψ) a ↔ (Holds pt φ a → Holds pt ψ a) := Formula.realize_imp

private theorem holds_iff {K α : Type} [LRV.Structure K] (pt : K)
    (φ ψ : LRVpt.Formula α) (a : α → K) :
    Holds pt (φ.iff ψ) a ↔ (Holds pt φ a ↔ Holds pt ψ a) := Formula.realize_iff

private theorem holds_relabel {K α β : Type} [LRV.Structure K] (pt : K)
    (φ : LRVpt.Formula α) (f : α → β) (a : β → K) :
    Holds pt (φ.relabel f) a ↔ Holds pt φ (a ∘ f) := Formula.realize_relabel

private def vfOneT {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfOne) Fin.elim0

private def valLE {α : Type} (x y : LRVpt.Term α) : LRVpt.Formula α :=
  PtTerm.le (PtTerm.rv x) (PtTerm.rv y)

private def valLT {α : Type} (x y : LRVpt.Term α) : LRVpt.Formula α :=
  ∼(valLE y x)

private theorem realize_vfOneT {K Γ M α : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LRV.Structure M] {v : Valuation K Γ} (F : FieldInterpretation (M := M) v) (pt : M)
    (s : α → M) :
    (vfOneT : LRVpt.Term α).realize (M := Pointed M pt) s = F.pack 1 := by
  change Structure.funMap (L := LRV) (M := M) Fn.vfOne _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfOne)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))).trans F.one.symm

private theorem realize_vfSubT {K Γ M α : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LRV.Structure M] {v : Valuation K Γ} (F : FieldInterpretation (M := M) v) (pt : M)
    (s : α → M) {x y : LRVpt.Term α} {a b : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a)
    (hy : y.realize (M := Pointed M pt) s = F.pack b) :
    (PtTerm.vfSub x y).realize (M := Pointed M pt) s = F.pack (a - b) := by
  have hn := Term.realize_functions_apply₁ (M := Pointed M pt) (f := Sum.inl Fn.vfNeg)
    (t := y) (v := s)
  have ha := Term.realize_functions_apply₂ (M := Pointed M pt) (f := Sum.inl Fn.vfAdd)
    (t₁ := x) (t₂ := Term.func (Sum.inl Fn.vfNeg) ![y]) (v := s)
  exact ha.trans ((congrArg₂ iVFAdd hx (hn.trans ((congrArg iVFNeg hy).trans
    (F.neg b).symm))).trans (by rw [sub_eq_add_neg, F.add]))

private theorem realize_rvT {K Γ M α : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LRV.Structure M] {v : Valuation K Γ} (F : FieldInterpretation (M := M) v) (pt : M)
    (s : α → M) {x : LRVpt.Term α} {a : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a) :
    (PtTerm.rv x).realize (M := Pointed M pt) s = iRv (F.pack a) := by
  change (Functions.apply₁ (L := LRVpt) (Sum.inl Fn.rvMap) x).realize (M := Pointed M pt) s = _
  exact (Term.realize_functions_apply₁ (M := Pointed M pt) (f := Sum.inl Fn.rvMap)
    (t := x) (v := s)).trans (congrArg iRv hx)

private theorem holds_valLE {K Γ M α : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LRV.Structure M] {v : Valuation K Γ} (F : FieldInterpretation (M := M) v) (pt : M)
    (s : α → M) {x y : LRVpt.Term α} {a b : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a)
    (hy : y.realize (M := Pointed M pt) s = F.pack b) :
    Holds pt (valLE x y) s ↔ v b ≤ v a := by
  change (PtTerm.le (PtTerm.rv x) (PtTerm.rv y)).Realize (M := Pointed M pt) s ↔ _
  rw [show (PtTerm.le (PtTerm.rv x) (PtTerm.rv y)).Realize (M := Pointed M pt) s ↔
    iLe ((PtTerm.rv x).realize (M := Pointed M pt) s)
      ((PtTerm.rv y).realize (M := Pointed M pt) s) from
    Formula.realize_rel₂ (L := LRVpt) (R := Sum.inl Rel.rvLe)]
  rw [realize_rvT F pt s hx, realize_rvT F pt s hy]
  exact F.compare b a

private theorem holds_valLT {K Γ M α : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LRV.Structure M] {v : Valuation K Γ} (F : FieldInterpretation (M := M) v) (pt : M)
    (s : α → M) {x y : LRVpt.Term α} {a b : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a)
    (hy : y.realize (M := Pointed M pt) s = F.pack b) :
    Holds pt (valLT x y) s ↔ v b < v a := by
  change (show LRVpt.Formula α from ∼(valLE y x)).Realize (M := Pointed M pt) s ↔ _
  rw [Formula.realize_not]
  change (¬ Holds pt (valLE y x) s) ↔ _
  rw [holds_valLE F pt s hy hx, not_le]

private theorem ambient_valLE {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x y : VF M) : ambientValuation y ≤ ambientValuation x ↔ vfValue x ≤ vfValue y :=
  (Values.presentation_compatible y x).symm.trans (Values.vf_pred_iff_gamma_le y x)

private theorem ambient_lt_one_iff_inMax {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x : VF M) : ambientValuation x < 1 ↔ InMax x := by
  rw [← map_one (ambientValuation (M := M)), ← not_le, ambient_valLE, not_le]
  change Values.vfValueHom (1 : VF M) < vfValue x ↔ (1 : Section2.Γ M).val < vfValue x
  rw [map_one, Values.gamma_val_one]

private theorem formCode_valueL_relabel {α β : Type} (ω : FormCode α) (g : α → β)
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

/-! ## Quantifier-free shift code and certification -/

private abbrev ShiftVars (p q k m : ℕ) := (Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin m)

private def shiftOld {p q k m : ℕ} :
    ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m)) → ShiftVars p q k m :=
  Sum.map (Sum.map Fin.castSucc id) id

private def shiftGraph {p q k : ℕ} (E : ExpCode p q k) :
    LRVpt.Formula (ShiftVars p q k E.A.m ⊕ (Fin 1 ⊕ Fin 0)) :=
  E.ξ.relabel (Sum.map shiftOld id)

private def shiftMax {p q k m : ℕ} :
    LRVpt.Formula (ShiftVars p q k m ⊕ (Fin 1 ⊕ Fin 0)) :=
  valLT vfOneT
    (PtTerm.vfSub
      (Term.var (Sum.inr (Sum.inl 0)))
      (Term.var (Sum.inl (Sum.inl (Sum.inl (Fin.last p))))))

private theorem shiftMax_qf {p q k m : ℕ} :
    (shiftMax (p := p) (q := q) (k := k) (m := m)).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF.not

private def shiftCodeQF {p q k : ℕ} (E : ExpCode p q k)
    (ψ : LRVpt.Formula (ShiftVars p q k E.A.m)) : VFCode (p + 1) q k where
  m := E.A.m
  dom := E.A.dom.relabel shiftOld ⊓ ψ
  form := E.A.form.relabel shiftOld

private theorem shiftCodeQF_isQF {p q k : ℕ} (E : ExpCode p q k)
    {ψ : LRVpt.Formula (ShiftVars p q k E.A.m)} (hA : E.A.IsQF) (hψ : ψ.IsQF) :
    (shiftCodeQF E ψ).IsQF :=
  ⟨(isQF_relabel hA.1 _).inf hψ, fun j => isQF_relabel (hA.2 j) _⟩

private def phaseCert {p q k : ℕ} (E : ExpCode p q k) : LRVpt.Formula (Fin p ⊕ Fin q) :=
  allT (E.A.dom.imp (exUniqueT E.ξ))

private def shiftCheck {p q k : ℕ} (E : ExpCode p q k)
    (ψ : LRVpt.Formula (ShiftVars p q k E.A.m)) : LRVpt.Formula (Fin (p + 1) ⊕ Fin q) :=
  allT ((E.A.dom.relabel shiftOld).imp
    (allT ((shiftGraph E).imp ((ψ.relabel Sum.inl).iff shiftMax))))

private def snocIndex {p q : ℕ} :
    (Fin (p + 1) ⊕ Fin q) → (Fin p ⊕ Fin q) ⊕ (Fin 1 ⊕ Fin 0) :=
  Sum.elim (Fin.lastCases (Sum.inr (Sum.inl 0)) (Sum.inl ∘ Sum.inl)) (Sum.inl ∘ Sum.inr)

private theorem snocIndex_assign {K : Type} {p q : ℕ}
    (s : Fin p ⊕ Fin q → K) (z : Fin 1 ⊕ Fin 0 → K) :
    Sum.elim s z ∘ snocIndex = ExpCode.snocParam s (z (Sum.inl 0)) := by
  funext i
  rcases i with i | i
  · refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [snocIndex, ExpCode.snocParam, Function.comp_def]
  · rfl

private theorem shiftOld_assign {K : Type} {p q k m : ℕ}
    (s : Fin p ⊕ Fin q → K) (c : K) (x : Fin k ⊕ Fin m → K) :
    Sum.elim (ExpCode.snocParam s c) x ∘ shiftOld = Sum.elim s x := by
  funext i
  rcases i with (i | i) | i
  · simp [shiftOld, ExpCode.snocParam, Function.comp_def]
  · rfl
  · rfl

private theorem local_snocParam {p q : ℕ} (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (c' : L.carrier) :
    L.assign (Fin.snoc b c') c = ExpCode.snocParam (L.assign b c) (Sum.inl c') := by
  funext i
  rcases i with i | i
  · refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [PointedLocalField.assign, mixedAssign, ExpCode.snocParam]
  · rfl

private theorem holds_shiftGraph {K : Type} [LRV.Structure K] (pt : K) {p q k : ℕ}
    (E : ExpCode p q k) (s : Fin p ⊕ Fin q → K) (c : K)
    (x : Fin k ⊕ Fin E.A.m → K) (w : Fin 1 ⊕ Fin 0 → K) :
    Holds pt (shiftGraph E) (Sum.elim (Sum.elim (ExpCode.snocParam s c) x) w) ↔
      Holds pt E.ξ (Sum.elim (Sum.elim s x) w) := by
  rw [shiftGraph, holds_relabel, Sum.elim_comp_map, shiftOld_assign, Function.comp_id]

private theorem holds_shiftMax {K Γ M : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LRV.Structure M] {v : Valuation K Γ} (F : FieldInterpretation (M := M) v) (pt : M)
    {p q k m : ℕ} (s : Fin p ⊕ Fin q → M) (c z : K) (x : Fin k ⊕ Fin m → M)
    (w : Fin 1 ⊕ Fin 0 → M) (hw : w (Sum.inl 0) = F.pack z) :
    Holds pt (shiftMax (p := p) (q := q) (k := k) (m := m))
      (Sum.elim (Sum.elim (ExpCode.snocParam s (F.pack c)) x) w) ↔ v (z - c) < 1 := by
  have hz : (Term.var (Sum.inr (Sum.inl 0)) : LRVpt.Term _).realize (M := Pointed M pt)
      (Sum.elim (Sum.elim (ExpCode.snocParam s (F.pack c)) x) w) = F.pack z := hw
  have hc : (Term.var (Sum.inl (Sum.inl (Sum.inl (Fin.last p)))) : LRVpt.Term _).realize
      (M := Pointed M pt) (Sum.elim (Sum.elim (ExpCode.snocParam s (F.pack c)) x) w) =
      F.pack c := by
    simp [ExpCode.snocParam]
  exact (holds_valLT F pt _ (realize_vfOneT F pt _)
    (realize_vfSubT F pt _ hz hc)).trans (by rw [map_one])

private theorem definesVF_tuple {K α : Type} [LRV.Structure K] (pt : K)
    (φ : LRVpt.Formula (α ⊕ (Fin 1 ⊕ Fin 0))) (a : α → K)
    (h : ExpCode.DefinesVF pt φ a) : Holds pt (exUniqueT φ) a := by
  obtain ⟨z, hz, hφ, hu⟩ := h
  refine (holds_exUniqueT pt φ a).mpr
    ⟨⟨Sum.elim ![z] Fin.elim0, ⟨fun i => ?_, fun i => i.elim0⟩⟩, hφ, ?_⟩
  · rw [Fin.eq_zero i]
    exact hz
  · intro y hy
    apply Subtype.ext
    funext i
    rcases i with i | i
    · rw [Fin.eq_zero i]
      apply hu _ (y.property.1 0)
      have he : Sum.elim ![y.val (Sum.inl 0)] (Fin.elim0 : Fin 0 → K) = y.val := by
        funext j
        rcases j with j | j
        · rw [Fin.eq_zero j]; rfl
        · exact j.elim0
      rwa [he]
    · exact i.elim0

private theorem phaseCert_holds {p q k : ℕ} (R : HenRealization) (E : ExpCode p q k)
    {B : LRVpt.Formula (Fin p ⊕ Fin q)} (hE : E.IsFamily B)
    (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted (Subtype.val ∘ s))
    (hB : Holds R.ϖ B (Subtype.val ∘ s)) :
    Holds R.basePt (phaseCert E) s := by
  apply R.holds_base_of_downward
    ((Downward.imp_of_isQF hE.2.1.1 (downward_exUniqueT hE.2.2.1)).allT)
  apply (holds_allT R.ϖ _ _).mpr
  intro x hx
  apply (holds_imp R.ϖ _ _ _).mpr
  intro hdom
  exact definesVF_tuple _ _ _
    ((hE.2.2.2.1 R.M R.ϖ R.models_ACVFpt).2 _ hs hB x hx hdom)

private theorem phaseCert_local {p q k : ℕ} (E : ExpCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (h : L.HoldsAt (phaseCert E) b c)
    (x : Fin k → L.carrier) (t : Fin E.A.m → L.RV) (hx : x ∈ E.A.fibreL L b c t) :
    ∃! z : L.carrier,
      Holds L.pt E.ξ (Sum.elim (E.A.assignL L b c x t) (L.assign ![z] Fin.elim0)) := by
  have hfun := (PointedLocalField.holds_allT L _ _).mp h x t
  have hval := (holds_imp L.pt _ _ _).mp hfun hx
  obtain ⟨z, hz, hu⟩ := (PointedLocalField.holds_exUniqueT L _ _).mp hval
  refine ⟨z.1 0, ?_, ?_⟩
  · have hVF : (![z.1 0] : Fin 1 → L.carrier) = z.1 :=
      funext fun i => by rw [Fin.eq_zero i]; rfl
    change Holds L.pt E.ξ (Sum.elim (E.A.assignL L b c x t) (L.assign ![z.1 0] Fin.elim0))
    rw [hVF]
    have he : z.2 = Fin.elim0 := Subsingleton.elim _ _
    rwa [he] at hz
  · intro w hw
    have he := hu (![w], Fin.elim0) hw
    exact congrArg (fun v => v.1 0) he

private theorem phaseL_of_unique {p q k : ℕ} (E : ExpCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (x : Fin k → L.carrier) (t : Fin E.A.m → L.RV) (z : L.carrier)
    (hz : Holds L.pt E.ξ (Sum.elim (E.A.assignL L b c x t) (L.assign ![z] Fin.elim0)))
    (hu : ∀ w : L.carrier,
      Holds L.pt E.ξ (Sum.elim (E.A.assignL L b c x t) (L.assign ![w] Fin.elim0)) → w = z) :
    E.phaseL L b c x t = z := by
  have he (w : Fin 1 → L.carrier) : ![w 0] = w :=
    funext fun i => by rw [Fin.eq_zero i]; rfl
  have h : ∃! w : Fin 1 → L.carrier,
      Holds L.pt E.ξ (Sum.elim (E.A.assignL L b c x t) (L.assign w Fin.elim0)) :=
    ⟨![z], hz, fun w hw => by
      have hw' := hu (w 0) (by rwa [he])
      rw [← he w, hw']⟩
  rw [ExpCode.phaseL, vfTupleL, dite_eq_left h]
  exact hu _ (by rw [he]; exact h.choose_spec.1)

private theorem shiftCheck_holds {p q k : ℕ} (R : HenRealization) (E : ExpCode p q k)
    {B : LRVpt.Formula (Fin p ⊕ Fin q)} (hE : E.IsFamily B)
    (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted (Subtype.val ∘ s))
    (hB : Holds R.ϖ B (Subtype.val ∘ s))
    {ψ : LRVpt.Formula (ShiftVars p q k E.A.m)} (hψ : ψ.IsQF)
    (hqe : ∀ a, Holds R.ϖ ψ a ↔ Holds R.ϖ (exT (shiftGraph E ⊓ shiftMax)) a) :
    Holds R.basePt (allT ((shiftCheck E ψ).relabel snocIndex)) s := by
  apply (holds_allT R.basePt _ s).mpr
  intro z hz
  rw [holds_relabel, snocIndex_assign]
  let a := ExpCode.snocParam s (z (Sum.inl 0))
  have hcomp : Subtype.val ∘ a =
      ExpCode.snocParam (Subtype.val ∘ s) ((z (Sum.inl 0)).val) := by
    funext i
    rcases i with i | i
    · refine Fin.lastCases ?_ (fun j => ?_) i <;>
        simp [a, ExpCode.snocParam, Function.comp_def]
    · rfl
  change Holds R.basePt (shiftCheck E ψ) a
  apply R.holds_base_of_downward
    ((Downward.imp_of_isQF (isQF_relabel hE.2.1.1 _) (downward_of_isQF
      ((isQF_relabel hE.2.2.1 _).imp
        (((isQF_relabel hψ _).imp shiftMax_qf).inf
          (shiftMax_qf.imp (isQF_relabel hψ _))))).allT).allT)
  rw [hcomp]
  apply (holds_allT R.ϖ _ _).mpr
  intro x hx
  apply (holds_imp R.ϖ _ _ _).mpr
  intro hdom
  rw [holds_relabel, shiftOld_assign] at hdom
  obtain ⟨_, _, _, hu⟩ :=
    (hE.2.2.2.1 R.M R.ϖ R.models_ACVFpt).2 _ hs hB x hx hdom
  apply (holds_allT R.ϖ _ _).mpr
  intro y hy
  apply (holds_imp R.ϖ _ _ _).mpr
  intro hξ
  change Holds R.ϖ ((ψ.relabel Sum.inl).iff shiftMax) _
  rw [holds_iff, holds_relabel, Sum.elim_comp_inl, hqe, holds_exT]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [holds_inf] at h
    have hey : v = y := by
      apply funext
      rintro (i | i)
      · rw [Fin.eq_zero i]
        have he (u : Fin 1 ⊕ Fin 0 → R.M) :
            Sum.elim ![u (Sum.inl 0)] Fin.elim0 = u := by
          funext j
          rcases j with j | j
          · rw [Fin.eq_zero j]; rfl
          · exact j.elim0
        have hvξ := (holds_shiftGraph R.ϖ E _ _ x v).mp h.1
        have hyξ := (holds_shiftGraph R.ϖ E _ _ x y).mp hξ
        exact (hu _ (hv.1 0) (by simpa only [he] using hvξ)).trans
          (hu _ (hy.1 0) (by simpa only [he] using hyξ)).symm
      · exact i.elim0
    exact hey ▸ h.2
  · intro hm
    exact ⟨y, hy, (holds_inf R.ϖ _ _ _).mpr ⟨hξ, hm⟩⟩

private theorem shiftCodeQF_fibre {p q k : ℕ} (E : ExpCode p q k)
    (ψ : LRVpt.Formula (ShiftVars p q k E.A.m)) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (hphase : L.HoldsAt (phaseCert E) b c) (c' : L.carrier)
    (hcheck : L.HoldsAt (shiftCheck E ψ) (Fin.snoc b c') c)
    (t : Fin E.A.m → L.RV) :
    (shiftCodeQF E ψ).fibreL L (Fin.snoc b c') c t = E.shiftFibreL L b c c' t := by
  have ha := local_snocParam L b c c'
  ext x
  let a := Sum.elim (L.assign (Fin.snoc b c') c) (L.assign x t)
  change Holds L.pt ((E.A.dom.relabel shiftOld) ⊓ ψ) a ↔
    x ∈ E.A.fibreL L b c t ∧ E.phaseL L b c x t - c' ∈ maxIdeal L.carrier
  have hdom : Holds L.pt (E.A.dom.relabel shiftOld) a ↔ x ∈ E.A.fibreL L b c t := by
    rw [show a = Sum.elim (L.assign (Fin.snoc b c') c) (L.assign x t) from rfl, ha,
      holds_relabel, shiftOld_assign]
    rfl
  rw [holds_inf, hdom]
  apply and_congr_right
  intro hx
  obtain ⟨z, hz, hu⟩ := phaseCert_local E L b c hphase x t hx
  rw [phaseL_of_unique E L b c x t z hz hu]
  have hc := (PointedLocalField.holds_allT L _ _).mp hcheck x t
  have h := (holds_imp L.pt _ _ _).mp hc (hdom.mpr hx)
  have h' := (PointedLocalField.holds_allT L _ _).mp h ![z] Fin.elim0
  have hgraph : Holds L.pt (shiftGraph E) (Sum.elim a (L.assign ![z] Fin.elim0)) := by
    rw [show a = Sum.elim (L.assign (Fin.snoc b c') c) (L.assign x t) from rfl, ha,
      holds_shiftGraph]
    exact hz
  have hv := (holds_imp L.pt _ _ _).mp h' hgraph
  rw [holds_iff, holds_relabel, Sum.elim_comp_inl] at hv
  let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
  have ha_eq : Sum.elim (L.assign (Fin.snoc b c') c) (L.assign x t) =
      Sum.elim (ExpCode.snocParam (L.assign b c) (FL.pack c')) (L.assign x t) := by
    change Sum.elim (L.assign (Fin.snoc b c') c) (L.assign x t) =
      Sum.elim (ExpCode.snocParam (L.assign b c) (Sum.inl c')) (L.assign x t)
    rw [ha]
  refine hv.trans ?_
  rw [ha_eq]
  exact holds_shiftMax FL L.pt (L.assign b c) c' z (L.assign x t) (L.assign ![z] Fin.elim0) rfl

private theorem sorted_embedding {p q : ℕ} {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (e : K ↪[LRV] U) (s : Fin p ⊕ Fin q → K) :
    IsSorted (e ∘ s) ↔ IsSorted s := by
  have h (rel : LRV.Relations 1) (x : K) :
      Structure.RelMap rel ![e x] ↔ Structure.RelMap rel ![x] := by
    have he : e ∘ ![x] = ![e x] := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    rw [← he]
    exact e.map_rel rel ![x]
  exact and_congr (forall_congr' fun i => h Rel.memVF (s (Sum.inl i)))
    (forall_congr' fun i => h Rel.memRV (s (Sum.inr i)))

end Helpers

/-- **Definition 5.1, quantifier-free code of `𝐄[c]`**: quantifier elimination in `ACVFpt`
replaces the existential domain of `𝐄[c]` by a quantifier-free formula `ψ`; the resulting
quantifier-free code `C` realizes `𝐄_b[c]` over every base containing `ϖ`, `b`, `c`, and
matches `E.shiftFibreL` and `E.A.formL` in every local field `L ∈ 𝔏` with `p_L` large. -/
theorem def51ShiftCodeQF : Def51ShiftCodeQF := by
  intro p q k B E hE
  obtain ⟨ψ, hψ_qf, hqe⟩ := pointedQE (exT (shiftGraph E ⊓ shiftMax))
  refine ⟨shiftCodeQF E ψ, rfl, shiftCodeQF_isQF E hE.2.1 hψ_qf, ?_, ?_⟩
  · -- (i) Realization in any model `M ⊨ ACVF` with `ModelsTheory ϖ ACVFpt`
    intro M _ _ hc T ϖ _ hACVF s _ _ _ c _ D hD W hW
    obtain ⟨hA, hphase⟩ := hD
    obtain ⟨X, hX, hXeq, rfl⟩ := hW
    refine ⟨hA.arity, ?_, ?_⟩
    · intro x t
      let a := Sum.elim (ExpCode.snocParam s c.val)
        (Sum.elim (fun i => (x i).val) (fun j => (t j).val))
      change (x, fun j => t (Fin.cast hA.arity j)) ∈ X.carrier ↔
        Holds ϖ (E.A.dom.relabel shiftOld ⊓ ψ) a
      rw [hXeq, holds_inf, hqe M ϖ hACVF a]
      change (∃ hx : (x, fun j => t (Fin.cast hA.arity j)) ∈ D.obj.1.domain.carrier,
          InMax (D.ξ ⟨_, hx⟩ - c)) ↔
        Holds ϖ (E.A.dom.relabel shiftOld) a ∧ Holds ϖ (exT (shiftGraph E ⊓ shiftMax)) a
      have hdom : Holds ϖ (E.A.dom.relabel shiftOld) a ↔
          (x, fun j => t (Fin.cast hA.arity j)) ∈ D.obj.1.domain.carrier := by
        rw [holds_relabel, shiftOld_assign]
        exact (hA.dom x t).symm
      rw [hdom, holds_exT]
      constructor
      · rintro ⟨hx, hmax⟩
        refine ⟨hx, Sum.elim ![(D.ξ ⟨_, hx⟩).val] Fin.elim0,
          ⟨fun i => by rw [Fin.eq_zero i]; exact (D.ξ ⟨_, hx⟩).property, fun j => j.elim0⟩, ?_⟩
        refine (holds_inf ϖ _ _ _).mpr ⟨?_, ?_⟩
        · exact (holds_shiftGraph ϖ E s c.val _ _).mpr ((hphase x t hx (D.ξ ⟨_, hx⟩)).mp rfl)
        · exact (holds_shiftMax (ambientField (K := M)) ϖ s c (D.ξ ⟨_, hx⟩) _ _ rfl).mpr
            ((ambient_lt_one_iff_inMax _).mpr hmax)
      · rintro ⟨hx, w, hw, hbody⟩
        obtain ⟨hξ, hmax⟩ := (holds_inf ϖ _ _ _).mp hbody
        let z : VF M := ⟨w (Sum.inl 0), hw.1 0⟩
        have hw_eq : Sum.elim ![z.val] Fin.elim0 = w := by
          funext i
          rcases i with i | i
          · rw [Fin.eq_zero i]; rfl
          · exact i.elim0
        have hξ' : Holds ϖ E.ξ (Sum.elim (Sum.elim s
            (Sum.elim (fun i => (x i).val) (fun j => (t j).val))) (Sum.elim ![z.val] Fin.elim0)) := by
          rw [hw_eq]
          exact (holds_shiftGraph ϖ E s c.val _ w).mp hξ
        have hDz : D.ξ ⟨_, hx⟩ = z := (hphase x t hx z).mpr hξ'
        refine ⟨hx, ?_⟩
        rw [hDz]
        exact (ambient_lt_one_iff_inMax (z - c)).mp
          ((holds_shiftMax (ambientField (K := M)) ϖ s c z _ w rfl).mp hmax)
    · intro w
      obtain ⟨γ, hγ, hω⟩ := hA.form ⟨w.val, hX w.property⟩
      refine ⟨γ, fun j => ?_, hω⟩
      obtain ⟨u, hu, he⟩ := hγ j
      refine ⟨u, fun t' ht' => ?_, he⟩
      change Holds ϖ ((E.A.form.pres j).graph.relabel (Sum.map shiftOld id)) _ ↔ _
      rw [holds_relabel, Sum.elim_comp_map, shiftOld_assign, Function.comp_id]
      exact hu t' ht'
  · -- (ii) Local fibres and forms in all `L ∈ 𝔏` with `p_L > N`
    let P : LocalProperty p q := fun L b c =>
      ∀ (c' : L.carrier) (t : Fin E.A.m → L.RV),
        (shiftCodeQF E ψ).fibreL L (Fin.snoc b c') c t = E.shiftFibreL L b c c' t
    obtain ⟨N, hN⟩ := certified_eventually_of_realizations P B (by
      intro R s hs hBs
      have ha : IsSorted (Subtype.val ∘ s) := (sorted_embedding R.S.base.subtype s).mpr hs
      have haB : Holds R.ϖ B (Subtype.val ∘ s) :=
        (holds_substructure_iff_of_isQF R.S.base R.mem hE.1 s).mp hBs
      refine ⟨phaseCert E ⊓ allT ((shiftCheck E ψ).relabel snocIndex), ?_,
        (holds_inf R.basePt _ _ _).mpr ⟨phaseCert_holds R E hE s ha haB,
          shiftCheck_holds R E hE s ha haB hψ_qf (hqe R.M R.ϖ R.models_ACVFpt)⟩⟩
      intro L b c hL c' t
      obtain ⟨hphase, hcheck⟩ := (holds_inf L.pt _ _ _).mp hL
      have hc := (PointedLocalField.holds_allT L _ _).mp hcheck ![c'] Fin.elim0
      rw [holds_relabel, snocIndex_assign] at hc
      have hc' : L.HoldsAt (shiftCheck E ψ) (Fin.snoc b c') c := by
        change Holds L.pt _ (L.assign (Fin.snoc b c') c)
        rw [local_snocParam]
        exact hc
      exact shiftCodeQF_fibre E ψ L b c hphase c' hc' t)
    refine ⟨N, fun L hL b c hB c' t => ⟨hN L hL b c hB c' t, fun x => ?_⟩⟩
    change (E.A.form.relabel shiftOld).valueL L
        (Sum.elim (L.assign (Fin.snoc b c') c) (L.assign x t)) =
      E.A.form.valueL L (E.A.assignL L b c x t)
    rw [formCode_valueL_relabel, local_snocParam, shiftOld_assign]
    rfl

end SpecializingHK.PaperII.Section5
