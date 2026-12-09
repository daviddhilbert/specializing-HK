import SpecializingHK.PaperII.Section3.Statements
import SpecializingHK.PaperII.Section3.Thm36One
import SpecializingHK.PaperII.Section3.NormalForm
import SpecializingHK.PaperII.Section3.JacobianMorphism
import SpecializingHK.PaperI.Section4.FormulaKit
import «section 3».GammaGroundMeasuredVFSemiring
import «section 3».GammaMeasuredVFProductArrows

/-!
# Theorem 3.6 (3)

Family form of Theorem 3.6 (3) (`thm36_3 : Thm36_3`):
* **(a)** quantifier-free presentations `g_i` of the fibre Jacobians of the commuting bijections
  `θ_i` in every model of `ACVFpt` at every `(b, c) ∈ B`;
* **(b)** finiteness of `σ` on `L^k`, non-vanishing / finiteness of `jacobianL` on `X_L`, and the
  change-of-variables integral identity for `p_L` sufficiently large.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section8 SpecialTransformations.Section9
open DiamondIntegral.Section3
open SpecializingHK.PaperI SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

namespace SpecializingHK.PaperII.Section3

namespace Thm36Three

/-! ## Part 1: Quantifier elimination in `ACVFpt` and presentations of fibre Jacobians -/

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

private theorem hasFibreJacobian_unique {K : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF]
    {ϖ : K} {α : Type} {s : α → K} {k l : ℕ}
    {θ : LRVpt.Formula (α ⊕ (Fin (k + k) ⊕ Fin (l + l)))}
    (hbij : IsCommutingBij ϖ s θ) {z : Fin l → K}
    {x : Fin k → VFType (M := K)} {j₁ j₂ : VFType (M := K)}
    (h₁ : HasFibreJacobian ϖ s θ z x j₁) (h₂ : HasFibreJacobian ϖ s θ z x j₂) :
    j₁ = j₂ := by
  obtain ⟨F₁, ρ₁, hF₁, hJ₁⟩ := h₁
  obtain ⟨F₂, ρ₂, hF₂, hJ₂⟩ := h₂
  have he : Set.EqOn F₁ F₂ (vfBall x (max ρ₁ ρ₂)) := by
    intro x' hx'
    have h1 := hF₁ x' (vfBall_anti (le_max_left _ _) hx')
    have h2 := hF₂ x' (vfBall_anti (le_max_right _ _) hx')
    have hy := (hbij.2.1 _ _ _ _ _ _ h1 h2).1
    funext i
    exact Subtype.ext (congrFun hy i)
  exact (hJ₁.congr_on_vfBall he).unique hJ₂

section FibreJacobianFormula

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private theorem holds_inf {K β : Type} [LRV.Structure K] (ϖ : K)
    (φ ψ : LRVpt.Formula β) (a : β → K) :
    Holds ϖ (φ ⊓ ψ) a ↔ Holds ϖ φ a ∧ Holds ϖ ψ a :=
  Formula.realize_inf

private theorem holds_sup {K β : Type} [LRV.Structure K] (ϖ : K)
    (φ ψ : LRVpt.Formula β) (a : β → K) :
    Holds ϖ (φ ⊔ ψ) a ↔ Holds ϖ φ a ∨ Holds ϖ ψ a :=
  Formula.realize_sup

private theorem holds_imp {K β : Type} [LRV.Structure K] (ϖ : K)
    (φ ψ : LRVpt.Formula β) (a : β → K) :
    Holds ϖ (φ.imp ψ) a ↔ (Holds ϖ φ a → Holds ϖ ψ a) :=
  Formula.realize_imp

private theorem holds_not {K β : Type} [LRV.Structure K] (ϖ : K)
    (φ : LRVpt.Formula β) (a : β → K) :
    Holds ϖ (∼φ) a ↔ ¬ Holds ϖ φ a :=
  Formula.realize_not

private theorem holds_relabel {K β γ : Type} [LRV.Structure K] (ϖ : K)
    (φ : LRVpt.Formula β) (f : β → γ) (a : γ → K) :
    Holds ϖ (φ.relabel f) a ↔ Holds ϖ φ (a ∘ f) :=
  Formula.realize_relabel

private theorem holds_iInf {K β ι : Type} [LRV.Structure K] [Finite ι] (ϖ : K)
    (φ : ι → LRVpt.Formula β) (a : β → K) :
    Holds ϖ (Formula.iInf φ) a ↔ ∀ i, Holds ϖ (φ i) a :=
  BoundedFormula.realize_iInf

private theorem holds_equal {K β : Type} [LRV.Structure K] (ϖ : K)
    (t₁ t₂ : LRVpt.Term β) (a : β → K) :
    Holds ϖ (t₁.equal t₂) a ↔
      t₁.realize (M := Section2.Pointed K ϖ) a = t₂.realize (M := Section2.Pointed K ϖ) a :=
  Formula.realize_equal

private def ptVFZero {β : Type} : LRVpt.Term β := Term.func (Sum.inl Fn.vfZero) Fin.elim0
private def ptVFOne {β : Type} : LRVpt.Term β := Term.func (Sum.inl Fn.vfOne) Fin.elim0
private def ptVFAdd {β : Type} (a b : LRVpt.Term β) : LRVpt.Term β :=
  Term.func (Sum.inl Fn.vfAdd) ![a, b]
private def ptVFMul {β : Type} (a b : LRVpt.Term β) : LRVpt.Term β :=
  Term.func (Sum.inl Fn.vfMul) ![a, b]

private theorem realize_ptVFZero {K β : Type} [LRV.Structure K] (ϖ : K) (a : β → K) :
    (ptVFZero : LRVpt.Term β).realize (M := Section2.Pointed K ϖ) a = iVFZero :=
  (Term.realize_func (L := LRVpt) (M := Section2.Pointed K ϖ) (Section2.Pointed.mk ϖ ∘ a)
    (Sum.inl Fn.vfZero) Fin.elim0).trans
    (congrArg (Structure.funMap (L := LRV) (M := K) Fn.vfZero) (Subsingleton.elim _ _))

private theorem realize_ptRVZero {K β : Type} [LRV.Structure K] (ϖ : K) (a : β → K) :
    (PtTerm.rvZero : LRVpt.Term β).realize (M := Section2.Pointed K ϖ) a = iRVZero :=
  (Term.realize_func (L := LRVpt) (M := Section2.Pointed K ϖ) (Section2.Pointed.mk ϖ ∘ a)
    (Sum.inl Fn.rvZero) Fin.elim0).trans
    (congrArg (Structure.funMap (L := LRV) (M := K) Fn.rvZero) (Subsingleton.elim _ _))

private theorem realize_ptVFOne {K β : Type} [LRV.Structure K] (ϖ : K) (a : β → K) :
    (ptVFOne : LRVpt.Term β).realize (M := Section2.Pointed K ϖ) a = iVFOne :=
  (Term.realize_func (L := LRVpt) (M := Section2.Pointed K ϖ) (Section2.Pointed.mk ϖ ∘ a)
    (Sum.inl Fn.vfOne) Fin.elim0).trans
    (congrArg (Structure.funMap (L := LRV) (M := K) Fn.vfOne) (Subsingleton.elim _ _))

private theorem realize_ptVFAdd {K β : Type} [LRV.Structure K] (ϖ : K) (a : β → K)
    (t₁ t₂ : LRVpt.Term β) :
    (ptVFAdd t₁ t₂).realize (M := Section2.Pointed K ϖ) a =
      iVFAdd (t₁.realize (M := Section2.Pointed K ϖ) a) (t₂.realize (M := Section2.Pointed K ϖ) a) :=
  Term.realize_functions_apply₂ (L := LRVpt) (M := Section2.Pointed K ϖ) (f := Sum.inl Fn.vfAdd)
    (t₁ := t₁) (t₂ := t₂) (v := a)

private theorem realize_ptVFMul {K β : Type} [LRV.Structure K] (ϖ : K) (a : β → K)
    (t₁ t₂ : LRVpt.Term β) :
    (ptVFMul t₁ t₂).realize (M := Section2.Pointed K ϖ) a =
      iVFMul (t₁.realize (M := Section2.Pointed K ϖ) a) (t₂.realize (M := Section2.Pointed K ϖ) a) :=
  Term.realize_functions_apply₂ (L := LRVpt) (M := Section2.Pointed K ϖ) (f := Sum.inl Fn.vfMul)
    (t₁ := t₁) (t₂ := t₂) (v := a)

private theorem realize_ptVFSub {K β : Type} [LRV.Structure K] (ϖ : K) (a : β → K)
    (t₁ t₂ : LRVpt.Term β) :
    (PtTerm.vfSub t₁ t₂).realize (M := Section2.Pointed K ϖ) a =
      iVFAdd (t₁.realize (M := Section2.Pointed K ϖ) a)
        (iVFNeg (t₂.realize (M := Section2.Pointed K ϖ) a)) := by
  let neg₂ : LRVpt.Term β := Term.func (Sum.inl Fn.vfNeg) ![t₂]
  have hneg : neg₂.realize (M := Section2.Pointed K ϖ) a =
      iVFNeg (t₂.realize (M := Section2.Pointed K ϖ) a) :=
    Term.realize_functions_apply₁ (L := LRVpt) (M := Section2.Pointed K ϖ) (f := Sum.inl Fn.vfNeg)
      (t := t₂) (v := a)
  exact (Term.realize_functions_apply₂ (L := LRVpt) (M := Section2.Pointed K ϖ)
    (f := Sum.inl Fn.vfAdd) (t₁ := t₁) (t₂ := neg₂) (v := a)).trans
    (congrArg (iVFAdd _) hneg)

private def vfValLt {β : Type} (u w : LRVpt.Term β) : LRVpt.Formula β :=
  ∼(PtTerm.le (PtTerm.rv w) (PtTerm.rv u))

private theorem holds_vfValLt {K β : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K)
    (a : β → K) (u w : LRVpt.Term β) (x y : VFType (M := K))
    (hx : u.realize (M := Section2.Pointed K ϖ) a = x.val)
    (hy : w.realize (M := Section2.Pointed K ϖ) a = y.val) :
    Holds ϖ (vfValLt u w) a ↔ Values.vfValueHom x < Values.vfValueHom y := by
  have hrv_w : (PtTerm.rv w).realize (M := Section2.Pointed K ϖ) a = iRv y.val :=
    (Term.realize_functions_apply₁ (L := LRVpt) (M := Section2.Pointed K ϖ)
      (f := Sum.inl Fn.rvMap) (t := w) (v := a)).trans (congrArg iRv hy)
  have hrv_u : (PtTerm.rv u).realize (M := Section2.Pointed K ϖ) a = iRv x.val :=
    (Term.realize_functions_apply₁ (L := LRVpt) (M := Section2.Pointed K ϖ)
      (f := Sum.inl Fn.rvMap) (t := u) (v := a)).trans (congrArg iRv hx)
  rw [vfValLt, holds_not]
  have hle : Holds ϖ (PtTerm.le (PtTerm.rv w) (PtTerm.rv u)) a ↔
      iLe (M := K) (iRv y.val) (iRv x.val) := by
    refine (Formula.realize_rel₂ (L := LRVpt) (M := Section2.Pointed K ϖ)
      (R := Sum.inl Rel.rvLe) (t₁ := PtTerm.rv w) (t₂ := PtTerm.rv u) (v := a)).trans ?_
    rw [hrv_w, hrv_u]
    rfl
  rw [hle]
  change ¬ iLe (CanonicalRV.encodedRv y).val (CanonicalRV.encodedRv x).val ↔ _
  rw [← Values.vrv_le_iff, not_le]
  rfl

private def vfNeZero {β : Type} (u : LRVpt.Term β) : LRVpt.Formula β :=
  ∼(u.equal ptVFZero)

private theorem holds_vfNeZero {K β : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K)
    (a : β → K) (u : LRVpt.Term β) (x : VFType (M := K))
    (hx : u.realize (M := Section2.Pointed K ϖ) a = x.val) :
    Holds ϖ (vfNeZero u) a ↔ x ≠ 0 := by
  rw [vfNeZero, holds_not, holds_equal, realize_ptVFZero, hx]
  change x.val ≠ (0 : VFType (M := K)).val ↔ x ≠ 0
  exact not_congr Subtype.ext_iff.symm

private noncomputable def ptDetTerm (k : ℕ) : LRVpt.Term (Fin (k * k)) :=
  let P : Matrix (Fin k) (Fin k) (FreeCommRing (Fin (k * k))) :=
    fun i j => FreeCommRing.of (finProdFinEquiv (i, j))
  incl.onTerm (RingSyntax.ofRingTerm (FirstOrder.Ring.termOfFreeCommRing P.det))

private theorem realize_ptDetTerm {K : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K)
    {k : ℕ} (D : Matrix (Fin k) (Fin k) (VFType (M := K))) :
    (ptDetTerm k).realize (M := Section2.Pointed K ϖ)
      (fun idx => (D (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).val) =
      D.det.val := by
  dsimp only [ptDetTerm]
  rw [LHom.realize_onTerm]
  change (RingSyntax.ofRingTerm (FirstOrder.Ring.termOfFreeCommRing _)).realize (M := K)
    (fun idx => ((fun q : Fin (k * k) =>
      D (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2) idx).val) = D.det.val
  rw [RingSyntax.realizes, FirstOrder.Ring.realize_termOfFreeCommRing, RingHom.map_det]
  congr 1
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, FreeCommRing.lift_of, Equiv.symm_apply_apply]

private abbrev FibreBase (α : Type) (k l : ℕ) := α ⊕ (Fin k ⊕ Fin l)

/-- Evaluate `θ(s; x', y'; z, z)` using maps to the `s`, `x'`, `y'`, `z` terms. -/
private def substTheta {α β : Type} {k l : ℕ}
    (θ : LRVpt.Formula (α ⊕ (Fin (k + k) ⊕ Fin (l + l))))
    (ts : α → LRVpt.Term β) (tx ty : Fin k → LRVpt.Term β) (tz : Fin l → LRVpt.Term β) :
    LRVpt.Formula β :=
  θ.subst (Sum.elim ts (Sum.elim (Fin.addCases tx ty) (Fin.addCases tz tz)))

private theorem holds_substTheta {K α β : Type} [LRV.Structure K] (ϖ : K) {k l : ℕ}
    (θ : LRVpt.Formula (α ⊕ (Fin (k + k) ⊕ Fin (l + l))))
    (ts : α → LRVpt.Term β) (tx ty : Fin k → LRVpt.Term β) (tz : Fin l → LRVpt.Term β)
    (a : β → K) :
    Holds ϖ (substTheta θ ts tx ty tz) a ↔
      Holds ϖ θ (Sum.elim (fun u => (ts u).realize (M := Section2.Pointed K ϖ) a)
        (Sum.elim
          (Fin.append (fun i => (tx i).realize (M := Section2.Pointed K ϖ) a)
            (fun i => (ty i).realize (M := Section2.Pointed K ϖ) a))
          (Fin.append (fun j => (tz j).realize (M := Section2.Pointed K ϖ) a)
            (fun j => (tz j).realize (M := Section2.Pointed K ϖ) a)))) := by
  unfold substTheta Holds Formula.Realize
  rw [BoundedFormula.realize_subst]
  apply iff_of_eq
  apply congrArg (fun v => BoundedFormula.Realize (M := Section2.Pointed K ϖ) θ v default)
  funext idx
  rcases idx with u | (i | j)
  · rfl
  · refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
    · simp only [Sum.elim_inr, Sum.elim_inl, Fin.addCases_left, Fin.append_left]
    · simp only [Sum.elim_inr, Sum.elim_inl, Fin.addCases_right, Fin.append_right]
  · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · simp only [Sum.elim_inr, Fin.addCases_left, Fin.append_left]
    · simp only [Sum.elim_inr, Fin.addCases_right, Fin.append_right]

/-- `∃ r₀ ∈ VF \ {0}, ∀ x' ∈ VF^k, (∀ m, v(r₀) < v(x'_m - x_m)) → ∃ y' ∈ VF^k, θ(s; x', y'; z, z)`. -/
private def fibreInteriorFormula {α : Type} {k l : ℕ}
    (θ : LRVpt.Formula (α ⊕ (Fin (k + k) ⊕ Fin (l + l)))) :
    LRVpt.Formula (FibreBase α k l) :=
  let V₁ := FibreBase α k l ⊕ (Fin 1 ⊕ Fin 0)
  let V₂ := V₁ ⊕ (Fin k ⊕ Fin 0)
  let V₃ := V₂ ⊕ (Fin k ⊕ Fin 0)
  let r₀_in_V₂ : LRVpt.Term V₂ := Term.var (.inl (.inr (.inl 0)))
  let x_in_V₂ (m : Fin k) : LRVpt.Term V₂ := Term.var (.inl (.inl (.inr (.inl m))))
  let x'_in_V₂ (m : Fin k) : LRVpt.Term V₂ := Term.var (.inr (.inl m))
  let inBall : LRVpt.Formula V₂ :=
    Formula.iInf fun m : Fin k => vfValLt r₀_in_V₂ (PtTerm.vfSub (x'_in_V₂ m) (x_in_V₂ m))
  let thetaAt : LRVpt.Formula V₃ :=
    substTheta θ
      (fun u => Term.var (.inl (.inl (.inl (.inl u)))))
      (fun m => Term.var (.inl (.inr (.inl m))))
      (fun m => Term.var (.inr (.inl m)))
      (fun j => Term.var (.inl (.inl (.inl (.inr (.inr j))))))
  exT (n := 1) (m := 0)
    (vfNeZero (Term.var (.inr (.inl 0))) ⊓
      allT (n := k) (m := 0) (inBall.imp (exT (n := k) (m := 0) thetaAt)))

private def partialTestFormula {α : Type} {k l : ℕ}
    (θ : LRVpt.Formula (α ⊕ (Fin (k + k) ⊕ Fin (l + l)))) (i m : Fin k) :
    LRVpt.Formula
      ((((FibreBase α k l ⊕ (Fin 1 ⊕ Fin 0)) ⊕ (Fin k ⊕ Fin 0)) ⊕ (Fin (k * k) ⊕ Fin 0))) :=
  let BaseD := ((FibreBase α k l ⊕ (Fin 1 ⊕ Fin 0)) ⊕ (Fin k ⊕ Fin 0)) ⊕ (Fin (k * k) ⊕ Fin 0)
  let Ve := BaseD ⊕ (Fin 1 ⊕ Fin 0)
  let Vr := Ve ⊕ (Fin 1 ⊕ Fin 0)
  let Vt := Vr ⊕ (Fin 1 ⊕ Fin 0)
  let Vy := Vt ⊕ (Fin k ⊕ Fin 0)
  let baseOfVy : BaseD → Vy := Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
  let r_Vt : LRVpt.Term Vt := Term.var (.inl (.inr (.inl 0)))
  let t_Vt : LRVpt.Term Vt := Term.var (.inr (.inl 0))
  let e_Vy : LRVpt.Term Vy := Term.var (.inl (.inl (.inl (.inr (.inl 0)))))
  let t_Vy : LRVpt.Term Vy := Term.var (.inl (.inr (.inl 0)))
  let x_Vy (c : Fin k) : LRVpt.Term Vy :=
    Term.var (baseOfVy (.inl (.inl (.inl (.inr (.inl c))))))
  let y_Vy (c : Fin k) : LRVpt.Term Vy :=
    Term.var (baseOfVy (.inl (.inr (.inl c))))
  let D_Vy : LRVpt.Term Vy :=
    Term.var (baseOfVy (.inr (.inl (finProdFinEquiv (i, m)))))
  let y'_Vy (c : Fin k) : LRVpt.Term Vy := Term.var (.inr (.inl c))
  let xShift (c : Fin k) : LRVpt.Term Vy :=
    if c = m then ptVFAdd (x_Vy c) t_Vy else x_Vy c
  let thetaShift : LRVpt.Formula Vy :=
    substTheta θ
      (fun u => Term.var (baseOfVy (.inl (.inl (.inl (.inl u))))))
      xShift y'_Vy
      (fun j => Term.var (baseOfVy (.inl (.inl (.inl (.inr (.inr j)))))))
  let errTerm : LRVpt.Term Vy :=
    PtTerm.vfSub (PtTerm.vfSub (y'_Vy i) (y_Vy i)) (ptVFMul D_Vy t_Vy)
  allT (n := 1) (m := 0)
    ((vfNeZero (Term.var (.inr (.inl 0)))).imp
      (exT (n := 1) (m := 0)
        (vfNeZero (Term.var (.inr (.inl 0))) ⊓
          allT (n := 1) (m := 0)
            ((vfNeZero t_Vt ⊓ vfValLt r_Vt t_Vt).imp
              (exT (n := k) (m := 0)
                (thetaShift ⊓ vfValLt (ptVFMul e_Vy t_Vy) errTerm))))))

private noncomputable def hasFibreJacFormula {α : Type} {k l : ℕ}
    (θ : LRVpt.Formula (α ⊕ (Fin (k + k) ⊕ Fin (l + l)))) :
    LRVpt.Formula (FibreBase α k l ⊕ (Fin 1 ⊕ Fin 0)) :=
  let BaseJ := FibreBase α k l ⊕ (Fin 1 ⊕ Fin 0)
  let BaseY := BaseJ ⊕ (Fin k ⊕ Fin 0)
  let BaseD := BaseY ⊕ (Fin (k * k) ⊕ Fin 0)
  let thetaCenter : LRVpt.Formula BaseY :=
    substTheta θ
      (fun u => Term.var (.inl (.inl (.inl u))))
      (fun c => Term.var (.inl (.inl (.inr (.inl c)))))
      (fun c => Term.var (.inr (.inl c)))
      (fun j => Term.var (.inl (.inl (.inr (.inr j)))))
  let detEq : LRVpt.Formula BaseD :=
    ((ptDetTerm k).relabel (fun idx => .inr (.inl idx))).equal
      (Term.var (.inl (.inl (.inr (.inl 0)))))
  let allTests : LRVpt.Formula BaseD :=
    Formula.iInf fun ij : Fin k × Fin k => partialTestFormula θ ij.1 ij.2
  (fibreInteriorFormula θ).relabel Sum.inl ⊓
    exT (n := k) (m := 0)
      (thetaCenter ⊓ exT (n := k * k) (m := 0) (detEq ⊓ allTests))

private def sortedVFEquiv {K : Type} [LRV.Structure K] (n : ℕ) :
    (Fin n → VFType (M := K)) ≃ {v : Fin n ⊕ Fin 0 → K // IsSorted v} where
  toFun x := ⟨Sum.elim (fun i => (x i).val) Fin.elim0, fun i => (x i).property, fun j => j.elim0⟩
  invFun v := fun i => ⟨v.val (.inl i), v.property.1 i⟩
  left_inv _ := rfl
  right_inv v := Subtype.ext (funext fun idx => by rcases idx with i | j; rfl; exact j.elim0)

private theorem holds_allVF {K β : Type} [LRV.Structure K] (ϖ : K) {n : ℕ}
    (φ : LRVpt.Formula (β ⊕ (Fin n ⊕ Fin 0))) (a : β → K) :
    Holds ϖ (allT φ) a ↔
      ∀ x : Fin n → VFType (M := K),
        Holds ϖ φ (Sum.elim a (Sum.elim (fun i => (x i).val) Fin.elim0)) := by
  rw [holds_allT]
  constructor
  · intro h x
    exact h _ ((sortedVFEquiv n x).property)
  · intro h v hv
    have hv_eq : v = (sortedVFEquiv n ((sortedVFEquiv n).symm ⟨v, hv⟩)).val :=
      (congrArg Subtype.val ((sortedVFEquiv n).apply_symm_apply ⟨v, hv⟩)).symm
    rw [hv_eq]
    exact h _

private theorem holds_exVF {K β : Type} [LRV.Structure K] (ϖ : K) {n : ℕ}
    (φ : LRVpt.Formula (β ⊕ (Fin n ⊕ Fin 0))) (a : β → K) :
    Holds ϖ (exT φ) a ↔
      ∃ x : Fin n → VFType (M := K),
        Holds ϖ φ (Sum.elim a (Sum.elim (fun i => (x i).val) Fin.elim0)) := by
  rw [holds_exT]
  constructor
  · rintro ⟨v, hv, hφ⟩
    let x := (sortedVFEquiv n).symm ⟨v, hv⟩
    have hv_eq : Sum.elim (fun i => (x i).val) Fin.elim0 = v :=
      congrArg Subtype.val ((sortedVFEquiv n).apply_symm_apply ⟨v, hv⟩)
    refine ⟨x, ?_⟩
    rw [hv_eq]
    exact hφ
  · rintro ⟨x, hφ⟩
    exact ⟨_, (sortedVFEquiv n x).property, hφ⟩

private theorem holds_fibreInteriorFormula {K α : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF]
    (ϖ : K) (s : α → K) {k l : ℕ}
    (θ : LRVpt.Formula (α ⊕ (Fin (k + k) ⊕ Fin (l + l))))
    (x : Fin k → VFType (M := K)) (z : Fin l → K) :
    Holds ϖ (fibreInteriorFormula θ) (Sum.elim s (Sum.elim (fun i => (x i).val) z)) ↔
      ∃ ρ : Values.Gamma (M := K), ∀ x' ∈ vfBall x ρ,
        ∃ y' : Fin k → VFType (M := K),
          Holds ϖ θ (Sum.elim s
            (Sum.elim (Fin.append (fun i => (x' i).val) (fun i => (y' i).val))
              (Fin.append z z))) := by
  let a₀ := Sum.elim s (Sum.elim (fun i => (x i).val) z)
  unfold fibreInteriorFormula
  rw [holds_exVF]
  constructor
  · rintro ⟨rVec, hr⟩
    obtain ⟨hr0, hall⟩ := (holds_inf ϖ _ _ _).mp hr
    let r₀ : VFType (M := K) := rVec 0
    have hr₀_ne : r₀ ≠ 0 :=
      (holds_vfNeZero ϖ _ (Term.var (Sum.inr (Sum.inl 0))) r₀ rfl).mp hr0
    let ρ : Values.Gamma (M := K) := Values.gammaOf (CanonicalRV.encodedRv r₀)
      (fun h0 => hr₀_ne ((CanonicalRV.encodedRv_zero_iff r₀).mp h0))
    refine ⟨ρ, fun x' hx' => ?_⟩
    have hball_holds := (holds_allVF ϖ _ _).mp hall x'
    have hin : Holds ϖ
        (Formula.iInf fun m : Fin k =>
          vfValLt (Term.var (.inl (.inr (.inl 0))))
            (PtTerm.vfSub (Term.var (.inr (.inl m)))
              (Term.var (.inl (.inl (.inr (.inl m)))))))
        (Sum.elim (Sum.elim a₀ (Sum.elim (fun i => (rVec i).val) Fin.elim0))
          (Sum.elim (fun i => (x' i).val) Fin.elim0)) := by
      apply (holds_iInf ϖ _ _).mpr
      intro m
      apply (holds_vfValLt ϖ _ _ _ r₀ (x' m - x m) rfl ?_).mpr (hx' m)
      exact realize_ptVFSub ϖ _ _ _
    have hex := (holds_imp ϖ _ _ _).mp hball_holds hin
    obtain ⟨y', hy'⟩ := (holds_exVF ϖ _ _).mp hex
    exact ⟨y', (holds_substTheta ϖ θ _ _ _ _ _).mp hy'⟩
  · rintro ⟨ρ, hρ⟩
    obtain ⟨r₀, hr₀_ne, hvr₀⟩ := gamma_has_vf_representative ρ
    let rVec : Fin 1 → VFType (M := K) := fun _ => r₀
    refine ⟨rVec, (holds_inf ϖ _ _ _).mpr ⟨?_, ?_⟩⟩
    · exact (holds_vfNeZero ϖ _ (Term.var (Sum.inr (Sum.inl 0))) r₀ rfl).mpr hr₀_ne
    · apply (holds_allVF ϖ _ _).mpr
      intro x'
      apply (holds_imp ϖ _ _ _).mpr
      intro hin
      have hball : x' ∈ vfBall x ρ := by
        intro m
        have hm := (holds_iInf ϖ _ _).mp hin m
        have hlt := (holds_vfValLt ϖ _ _ _ r₀ (x' m - x m) rfl
          (realize_ptVFSub ϖ _ _ _)).mp hm
        rwa [hvr₀] at hlt
      obtain ⟨y', hy'⟩ := hρ x' hball
      apply (holds_exVF ϖ _ _).mpr
      exact ⟨y', (holds_substTheta ϖ θ _ _ _ _ _).mpr hy'⟩

private theorem holds_hasFibreJacFormula {K α : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF]
    (ϖ : K) {s : α → K} {k l : ℕ}
    {θ : LRVpt.Formula (α ⊕ (Fin (k + k) ⊕ Fin (l + l)))}
    (hbij : IsCommutingBij ϖ s θ) (x : Fin k → VFType (M := K)) (z : Fin l → K)
    (j : VFType (M := K)) :
    Holds ϖ (hasFibreJacFormula θ)
      (Sum.elim (Sum.elim s (Sum.elim (fun i => (x i).val) z))
        (Sum.elim (fun _ => j.val) Fin.elim0)) ↔
      HasFibreJacobian ϖ s θ z x j := by
  classical
  let a₀ := Sum.elim s (Sum.elim (fun i => (x i).val) z)
  let aJ := Sum.elim a₀ (Sum.elim (fun _ : Fin 1 => j.val) Fin.elim0)
  dsimp only [hasFibreJacFormula]
  rw [holds_inf, holds_relabel, Sum.elim_comp_inl, holds_fibreInteriorFormula ϖ s θ x z]
  constructor
  · rintro ⟨⟨ρ, hρ⟩, hexY⟩
    obtain ⟨y, hy_rest⟩ := (holds_exVF ϖ _ aJ).mp hexY
    obtain ⟨hy_center, hexD⟩ := (holds_inf ϖ _ _ _).mp hy_rest
    have hy_θ : Holds ϖ θ (Sum.elim s
        (Sum.elim (Fin.append (fun c => (x c).val) (fun c => (y c).val))
          (Fin.append z z))) := (holds_substTheta ϖ θ _ _ _ _ _).mp hy_center
    obtain ⟨dVec, hd_rest⟩ := (holds_exVF ϖ _ _).mp hexD
    obtain ⟨hdetEq, hallTests⟩ := (holds_inf ϖ _ _ _).mp hd_rest
    let D : Matrix (Fin k) (Fin k) (VFType (M := K)) :=
      fun a b => dVec (finProdFinEquiv (a, b))
    have hD_det : D.det = j := by
      have hreal : ((ptDetTerm k).relabel (fun idx => .inr (.inl idx))).realize
          (M := Section2.Pointed K ϖ)
          (Sum.elim (Sum.elim aJ (Sum.elim (fun c => (y c).val) Fin.elim0))
            (Sum.elim (fun idx => (dVec idx).val) Fin.elim0)) = D.det.val := by
        rw [Term.realize_relabel]
        convert realize_ptDetTerm ϖ D using 2
        funext idx
        change (dVec idx).val = (dVec (finProdFinEquiv (finProdFinEquiv.symm idx))).val
        rw [Equiv.apply_symm_apply]
      have heq := (holds_equal ϖ _ _ _).mp hdetEq
      rw [hreal] at heq
      exact Subtype.ext heq
    let F : (Fin k → VFType (M := K)) → (Fin k → VFType (M := K)) := fun x' =>
      if h : ∃ y' : Fin k → VFType (M := K),
          Holds ϖ θ (Sum.elim s
            (Sum.elim (Fin.append (fun c => (x' c).val) (fun c => (y' c).val))
              (Fin.append z z)))
      then h.choose else 0
    have hF_ball (x' : Fin k → VFType (M := K)) (hx' : x' ∈ vfBall x ρ) :
        Holds ϖ θ (Sum.elim s
          (Sum.elim (Fin.append (fun c => (x' c).val) (fun c => (F x' c).val))
            (Fin.append z z))) := by
      have hex := hρ x' hx'
      dsimp only [F]
      rw [dite_eq_left hex]
      exact hex.choose_spec
    have hFx : F x = y := by
      have h1 := hF_ball x (mem_vfBall_self x ρ)
      have hy_eq := (hbij.2.1 _ _ _ _ _ _ h1 hy_θ).1
      funext c
      exact Subtype.ext (congrFun hy_eq c)
    refine ⟨F, ρ, hF_ball, D, fun i m ε => ?_, hD_det⟩
    have htest := (holds_iInf ϖ _ _).mp hallTests (i, m)
    obtain ⟨e, he_ne, hve⟩ := gamma_has_vf_representative ε
    let eVec : Fin 1 → VFType (M := K) := fun _ => e
    have he_holds := (holds_imp ϖ _ _ _).mp ((holds_allVF ϖ _ _).mp htest eVec)
      ((holds_vfNeZero ϖ _ (Term.var (Sum.inr (Sum.inl 0))) e rfl).mpr he_ne)
    obtain ⟨rVec, hr_holds⟩ := (holds_exVF ϖ _ _).mp he_holds
    obtain ⟨hr_ne_f, ht_all⟩ := (holds_inf ϖ _ _ _).mp hr_holds
    let r : VFType (M := K) := rVec 0
    have hr_ne : r ≠ 0 := (holds_vfNeZero ϖ _ (Term.var (Sum.inr (Sum.inl 0))) r rfl).mp hr_ne_f
    let δ : Values.Gamma (M := K) := Values.gammaOf (CanonicalRV.encodedRv r)
      (fun h0 => hr_ne ((CanonicalRV.encodedRv_zero_iff r).mp h0))
    refine ⟨δ, fun t ht_ne hclose => ?_⟩
    let tVec : Fin 1 → VFType (M := K) := fun _ => t
    have ht_prem : Holds ϖ
        (vfNeZero (Term.var (Sum.inr (Sum.inl 0))) ⊓
          vfValLt (Term.var (Sum.inl (Sum.inr (Sum.inl 0)))) (Term.var (Sum.inr (Sum.inl 0))))
        (Sum.elim
          (Sum.elim
            (Sum.elim
              (Sum.elim (Sum.elim aJ (Sum.elim (fun c => (y c).val) Fin.elim0))
                (Sum.elim (fun idx => (dVec idx).val) Fin.elim0))
              (Sum.elim (fun c => (eVec c).val) Fin.elim0))
            (Sum.elim (fun c => (rVec c).val) Fin.elim0))
          (Sum.elim (fun c => (tVec c).val) Fin.elim0)) :=
      (holds_inf ϖ _ _ _).mpr
        ⟨(holds_vfNeZero ϖ _ _ t rfl).mpr ht_ne,
          (holds_vfValLt ϖ _ _ _ r t rfl rfl).mpr hclose⟩
    have hy'_ex := (holds_imp ϖ _ _ _).mp ((holds_allVF ϖ _ _).mp ht_all tVec) ht_prem
    obtain ⟨y', hy'_holds⟩ := (holds_exVF ϖ _ _).mp hy'_ex
    obtain ⟨hy'_θ_f, herr_f⟩ := (holds_inf ϖ _ _ _).mp hy'_holds
    let x' : Fin k → VFType (M := K) := x + (Pi.single m t : Fin k → VFType (M := K))
    have hy'_θ : Holds ϖ θ (Sum.elim s
        (Sum.elim (Fin.append (fun c => (x' c).val) (fun c => (y' c).val))
          (Fin.append z z))) := by
      have hsub := (holds_substTheta ϖ θ _ _ _ _ _).mp hy'_θ_f
      refine Eq.mp (congrArg (Holds ϖ θ) ?_) hsub
      funext idx
      rcases idx with u | (c | j')
      · rfl
      · refine Fin.addCases (fun c' => ?_) (fun c' => ?_) c
        · simp only [Sum.elim_inr, Sum.elim_inl, Fin.append_left]
          dsimp only [x']
          by_cases hcm : c' = m
          · subst hcm
            rw [Pi.add_apply, Pi.single_eq_same, ite_eq_left rfl, realize_ptVFAdd]
            rfl
          · rw [Pi.add_apply, Pi.single_eq_of_ne hcm, add_zero, ite_eq_right hcm]
            rfl
        · simp only [Sum.elim_inr, Sum.elim_inl, Fin.append_right]
          rfl
      · rfl
    have hF_shift : F x' = y' := by
      have hex : ∃ y'' : Fin k → VFType (M := K),
          Holds ϖ θ (Sum.elim s
            (Sum.elim (Fin.append (fun c => (x' c).val) (fun c => (y'' c).val))
              (Fin.append z z))) := ⟨y', hy'_θ⟩
      have h1 : Holds ϖ θ (Sum.elim s
          (Sum.elim
            (Fin.append (fun c => (x' c).val) (fun c => (F x' c).val))
            (Fin.append z z))) := by
        dsimp only [F]
        rw [dite_eq_left hex]
        exact hex.choose_spec
      have hy_eq := (hbij.2.1 _ _ _ _ _ _ h1 hy'_θ).1
      funext c
      exact Subtype.ext (congrFun hy_eq c)
    have herr := (holds_vfValLt ϖ _ _ _ (e * t) (y' i - y i - D i m * t)
      (realize_ptVFMul ϖ _ _ _) ?_).mp herr_f
    · change ε.val * Values.vfValueHom t < Values.vfValueHom (F x' i - F x i - D i m * t)
      rw [hF_shift, hFx, ← hve, ← map_mul]
      exact herr
    · rw [realize_ptVFSub, realize_ptVFSub, realize_ptVFMul]
      rfl
  · rintro ⟨F, ρ, hF_ball, D, hD, rfl⟩
    refine ⟨⟨ρ, fun x' hx' => ⟨F x', hF_ball x' hx'⟩⟩, ?_⟩
    apply (holds_exVF ϖ _ aJ).mpr
    refine ⟨F x, (holds_inf ϖ _ _ _).mpr ⟨?_, ?_⟩⟩
    · exact (holds_substTheta ϖ θ _ _ _ _ _).mpr (hF_ball x (mem_vfBall_self x ρ))
    · apply (holds_exVF ϖ _ _).mpr
      let dVec : Fin (k * k) → VFType (M := K) :=
        fun idx => D (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      refine ⟨dVec, (holds_inf ϖ _ _ _).mpr ⟨?_, ?_⟩⟩
      · apply (holds_equal ϖ _ _ _).mpr
        rw [Term.realize_relabel]
        exact realize_ptDetTerm ϖ D
      · apply (holds_iInf ϖ _ _).mpr
        rintro ⟨i, m⟩
        apply (holds_allVF ϖ _ _).mpr
        intro eVec
        apply (holds_imp ϖ _ _ _).mpr
        intro he_ne_f
        let e : VFType (M := K) := eVec 0
        have he_ne : e ≠ 0 := (holds_vfNeZero ϖ _ _ e rfl).mp he_ne_f
        let ε : Values.Gamma (M := K) := Values.gammaOf (CanonicalRV.encodedRv e)
          (fun h0 => he_ne ((CanonicalRV.encodedRv_zero_iff e).mp h0))
        obtain ⟨δ, hδ⟩ := hD i m ε
        obtain ⟨r, hr_ne, hvr⟩ := gamma_has_vf_representative (max δ ρ)
        let rVec : Fin 1 → VFType (M := K) := fun _ => r
        apply (holds_exVF ϖ _ _).mpr
        refine ⟨rVec, (holds_inf ϖ _ _ _).mpr ⟨(holds_vfNeZero ϖ _ _ r rfl).mpr hr_ne, ?_⟩⟩
        apply (holds_allVF ϖ _ _).mpr
        intro tVec
        apply (holds_imp ϖ _ _ _).mpr
        intro ht_prem
        obtain ⟨ht_ne_f, hclose_f⟩ := (holds_inf ϖ _ _ _).mp ht_prem
        let t : VFType (M := K) := tVec 0
        have ht_ne : t ≠ 0 := (holds_vfNeZero ϖ _ _ t rfl).mp ht_ne_f
        have hclose : (max δ ρ).val < Values.vfValueHom t := by
          have hlt := (holds_vfValLt ϖ _ _ _ r t rfl rfl).mp hclose_f
          rwa [hvr] at hlt
        have hδ_lt : δ.val < Values.vfValueHom t :=
          (show δ.val ≤ (max δ ρ).val from le_max_left _ _).trans_lt hclose
        have hρ_lt : ρ.val < Values.vfValueHom t :=
          (show ρ.val ≤ (max δ ρ).val from le_max_right _ _).trans_lt hclose
        let x' : Fin k → VFType (M := K) := x + (Pi.single m t : Fin k → VFType (M := K))
        have hx_in_ball : x' ∈ vfBall x ρ := by
          intro c
          dsimp only [x']
          rw [Pi.add_apply, add_sub_cancel_left]
          by_cases hcm : c = m
          · subst hcm
            simpa only [Pi.single_eq_same] using hρ_lt
          · rw [Pi.single_eq_of_ne hcm]
            exact gamma_lt_value_zero _
        let y' := F x'
        apply (holds_exVF ϖ _ _).mpr
        refine ⟨y', (holds_inf ϖ _ _ _).mpr ⟨?_, ?_⟩⟩
        · apply (holds_substTheta ϖ θ _ _ _ _ _).mpr
          refine Eq.mp (congrArg (Holds ϖ θ) ?_) (hF_ball x' hx_in_ball)
          funext idx
          rcases idx with u | (c | j')
          · rfl
          · refine Fin.addCases (fun c' => ?_) (fun c' => ?_) c
            · simp only [Sum.elim_inr, Sum.elim_inl, Fin.append_left]
              dsimp only [x']
              by_cases hcm : c' = m
              · subst hcm
                rw [ite_eq_left rfl, realize_ptVFAdd, Pi.add_apply, Pi.single_eq_same]
                rfl
              · rw [ite_eq_right hcm, Pi.add_apply, Pi.single_eq_of_ne hcm, add_zero]
                rfl
            · simp only [Sum.elim_inr, Sum.elim_inl, Fin.append_right]
              rfl
          · rfl
        · apply (holds_vfValLt ϖ _ _ _ (e * t) (y' i - F x i - D i m * t)
            (realize_ptVFMul ϖ _ _ _) ?_).mpr
          · rw [map_mul]
            exact hδ t ht_ne hδ_lt
          · rw [realize_ptVFSub, realize_ptVFSub, realize_ptVFMul]
            have hd_entry : dVec (finProdFinEquiv (i, m)) = D i m := by
              dsimp only [dVec]
              rw [Equiv.symm_apply_apply]
            change (y' i - F x i - dVec (finProdFinEquiv (i, m)) * t).val =
              (y' i - F x i - D i m * t).val
            rw [hd_entry]

private noncomputable def presFibreJacRaw {α : Type} {k l : ℕ}
    (θ : LRVpt.Formula (α ⊕ (Fin (k + k) ⊕ Fin (l + l)))) :
    LRVpt.Formula (FibreBase α k l ⊕ (Fin 1 ⊕ Fin 0)) :=
  let nzJac := vfNeZero (Term.var (.inr (.inl 0))) ⊓ hasFibreJacFormula θ
  nzJac ⊔ (∼((exT (n := 1) (m := 0) nzJac).relabel Sum.inl) ⊓
    (Term.var (.inr (.inl 0))).equal ptVFOne)

private theorem exists_fibreJacobian_presentation {α : Type} {k l : ℕ}
    (θ : LRVpt.Formula (α ⊕ (Fin (k + k) ⊕ Fin (l + l)))) :
    ∃ g : LRVpt.Formula ((α ⊕ (Fin k ⊕ Fin l)) ⊕ (Fin 1 ⊕ Fin 0)),
      g.IsQF ∧
      ∀ (K : Type) [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K), ModelsTheory ϖ ACVFpt →
        ∀ s : α → K, IsCommutingBij ϖ s θ → PresentsFibreJacobian ϖ s θ g := by
  obtain ⟨g, hg_qf, hg_qe⟩ := pointedQE (presFibreJacRaw θ)
  refine ⟨g, hg_qf, ?_⟩
  intro K _ _ ϖ hK s hbij x z _ d
  rw [hg_qe K ϖ hK]
  dsimp only [presFibreJacRaw]
  let a₀ := Sum.elim s (Sum.elim (fun i => (x i).val) z)
  let ad := Sum.elim a₀ (Sum.elim (fun _ : Fin 1 => d.val) Fin.elim0)
  have hnz_at (e : VFType (M := K)) :
      Holds ϖ (vfNeZero (Term.var (Sum.inr (Sum.inl 0))) ⊓ hasFibreJacFormula θ)
        (Sum.elim a₀ (Sum.elim (fun _ : Fin 1 => e.val) Fin.elim0)) ↔
      e ≠ 0 ∧ HasFibreJacobian ϖ s θ z x e :=
    (holds_inf ϖ _ _ _).trans (and_congr
      (holds_vfNeZero ϖ _ (Term.var (Sum.inr (Sum.inl 0))) e rfl)
      (holds_hasFibreJacFormula ϖ hbij x z e))
  have hex_iff :
      Holds ϖ ((exT (n := 1) (m := 0)
        (vfNeZero (Term.var (Sum.inr (Sum.inl 0))) ⊓ hasFibreJacFormula θ)).relabel Sum.inl) ad ↔
      ∃ j : VFType (M := K), j ≠ 0 ∧ HasFibreJacobian ϖ s θ z x j := by
    rw [holds_relabel, Sum.elim_comp_inl, holds_exVF]
    constructor
    · rintro ⟨jVec, hj⟩
      have h1 : (fun i : Fin 1 => (jVec i).val) = fun _ => (jVec 0).val :=
        funext fun i => congrArg (fun c => (jVec c).val) (Subsingleton.elim i 0)
      rw [h1] at hj
      exact ⟨jVec 0, (hnz_at (jVec 0)).mp hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨fun _ => j, (hnz_at j).mpr hj⟩
  have hd1 : Holds ϖ ((Term.var (Sum.inr (Sum.inl 0))).equal ptVFOne) ad ↔ d = 1 := by
    rw [holds_equal, realize_ptVFOne]
    change d.val = (1 : VFType (M := K)).val ↔ d = 1
    exact Subtype.ext_iff.symm
  change Holds ϖ _ ad ↔ _
  rw [holds_sup, hnz_at d, holds_inf, holds_not, hex_iff, hd1]
  by_cases hex : ∃ j : VFType (M := K), j ≠ 0 ∧ HasFibreJacobian ϖ s θ z x j
  · exact ⟨fun h => ⟨fun _ => h.elim id (fun h2 => (h2.1 hex).elim), fun hf => (hf hex).elim⟩,
      fun h => Or.inl (h.1 hex)⟩
  · exact ⟨fun h => ⟨fun hf => (hex hf).elim,
        fun _ => h.elim (fun h1 => (hex ⟨d, h1⟩).elim) And.right⟩,
      fun h => Or.inr ⟨hex, h.2 hex⟩⟩

end FibreJacobianFormula

/-! ## Part 2: Piece codes `codeA` and `codeB` and ambient isomorphism over realizations -/

section PieceCodes

private abbrev qFull (q l_i r_i : ℕ) : ℕ := (q + l_i) + r_i

private def cIdx {q l_i r_i : ℕ} : Fin q → Fin (qFull q l_i r_i) :=
  Fin.castAdd r_i ∘ Fin.castAdd l_i

private def eIdx {q l_i r_i : ℕ} : Fin l_i → Fin (qFull q l_i r_i) :=
  Fin.castAdd r_i ∘ Fin.natAdd q

private def sIdx {q l_i r_i : ℕ} : Fin r_i → Fin (qFull q l_i r_i) :=
  Fin.natAdd (q + l_i)

private def bPart {K : Type} {p q l_i r_i : ℕ} (v : Fin p ⊕ Fin (qFull q l_i r_i) → K) :
    Fin p → K := v ∘ Sum.inl

private def cPart {K : Type} {p q l_i r_i : ℕ} (v : Fin p ⊕ Fin (qFull q l_i r_i) → K) :
    Fin q → K := v ∘ Sum.inr ∘ cIdx

private def ePart {K : Type} {p q l_i r_i : ℕ} (v : Fin p ⊕ Fin (qFull q l_i r_i) → K) :
    Fin l_i → K := v ∘ Sum.inr ∘ eIdx

private def sPart {K : Type} {p q l_i r_i : ℕ} (v : Fin p ⊕ Fin (qFull q l_i r_i) → K) :
    Fin r_i → K := v ∘ Sum.inr ∘ sIdx

private def bcPart {K : Type} {p q l_i r_i : ℕ} (v : Fin p ⊕ Fin (qFull q l_i r_i) → K) :
    Fin p ⊕ Fin q → K := Sum.elim (bPart v) (cPart v)

private def bsPart {K : Type} {p q l_i r_i : ℕ} (v : Fin p ⊕ Fin (qFull q l_i r_i) → K) :
    Fin p ⊕ Fin r_i → K := Sum.elim (bPart v) (sPart v)

private theorem cPart_append {K : Type} {p q l_i r_i : ℕ}
    (b : Fin p → K) (c : Fin q → K) (e : Fin l_i → K) (s : Fin r_i → K) :
    cPart (Sum.elim b (Fin.append (Fin.append c e) s)) = c := by
  funext j
  simp only [cPart, cIdx, Function.comp_apply, Sum.elim_inr, Fin.append_left]

private theorem ePart_append {K : Type} {p q l_i r_i : ℕ}
    (b : Fin p → K) (c : Fin q → K) (e : Fin l_i → K) (s : Fin r_i → K) :
    ePart (Sum.elim b (Fin.append (Fin.append c e) s)) = e := by
  funext j
  simp only [ePart, eIdx, Function.comp_apply, Sum.elim_inr, Fin.append_left, Fin.append_right]

private theorem sPart_append {K : Type} {p q l_i r_i : ℕ}
    (b : Fin p → K) (c : Fin q → K) (e : Fin l_i → K) (s : Fin r_i → K) :
    sPart (Sum.elim b (Fin.append (Fin.append c e) s)) = s := by
  funext j
  simp only [sPart, sIdx, Function.comp_apply, Sum.elim_inr, Fin.append_right]

private def baseFull {p q l_i r_i : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q)) :
    LRVpt.Formula (Fin p ⊕ Fin (qFull q l_i r_i)) :=
  B.relabel (Sum.map id cIdx)

private theorem baseFull_isQF {p q l_i r_i : ℕ} {B : LRVpt.Formula (Fin p ⊕ Fin q)}
    (hB : B.IsQF) : (baseFull (l_i := l_i) (r_i := r_i) B).IsQF :=
  isQF_relabel hB _

private theorem holds_baseFull {K : Type} [LRV.Structure K] (ϖ : K) {p q l_i r_i : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (v : Fin p ⊕ Fin (qFull q l_i r_i) → K) :
    Holds ϖ (baseFull B) v ↔ Holds ϖ B (bcPart v) := by
  rw [baseFull, holds_relabel]
  apply iff_of_eq
  apply congrArg (Holds ϖ B)
  funext idx
  cases idx <;> rfl

private structure PieceCodePack {p q k l_i r_i : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q))
    (θ_i : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l_i + l_i))))
    (g_i : LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin l_i)) ⊕ (Fin 1 ⊕ Fin 0)))
    (α_i : LRVpt.Formula ((Fin p ⊕ Fin r_i) ⊕ (Fin k ⊕ Fin 0)))
    (σ : FormCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0))) where
  domD : LRVpt.Formula ((Fin p ⊕ Fin (qFull q l_i r_i)) ⊕ (Fin k ⊕ Fin 0))
  domB_qe : LRVpt.Formula ((Fin p ⊕ Fin (qFull q l_i r_i)) ⊕ (Fin k ⊕ Fin 0))
  τ_σH : Fin σ.r →
    LRVpt.Formula (((Fin p ⊕ Fin (qFull q l_i r_i)) ⊕ (Fin k ⊕ Fin 0)) ⊕ Fin 1)
  τ_jac : LRVpt.Formula (((Fin p ⊕ Fin (qFull q l_i r_i)) ⊕ (Fin k ⊕ Fin 0)) ⊕ Fin 1)
  domD_isQF : domD.IsQF
  domB_qe_isQF : domB_qe.IsQF
  τ_σH_isQF : ∀ j, (τ_σH j).IsQF
  τ_jac_isQF : τ_jac.IsQF
  domD_iff : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
    ∀ (v : Fin p ⊕ Fin (qFull q l_i r_i) → K) (x : Fin k → K),
      Holds ϖ domD (Sum.elim v (Sum.elim x Fin.elim0)) ↔
        ∃ y : Fin k → VFType (M := K),
          Holds ϖ θ_i (Sum.elim (bcPart v)
            (Sum.elim (Fin.append x (fun m => (y m).val))
              (Fin.append (ePart v) (ePart v))))
  domB_qe_iff : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
    ∀ (v : Fin p ⊕ Fin (qFull q l_i r_i) → K) (y : Fin k → K),
      Holds ϖ domB_qe (Sum.elim v (Sum.elim y Fin.elim0)) ↔
        ∃ x : Fin k → VFType (M := K),
          Holds ϖ α_i (Sum.elim (bsPart v) (Sum.elim (fun m => (x m).val) Fin.elim0)) ∧
          Holds ϖ θ_i (Sum.elim (bcPart v)
            (Sum.elim (Fin.append (fun m => (x m).val) y)
              (Fin.append (ePart v) (ePart v))))
  τ_σH_iff : ∀ (j : Fin σ.r) (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
    ∀ (v : Fin p ⊕ Fin (qFull q l_i r_i) → K) (x : Fin k → K) (t : K),
      Holds ϖ (τ_σH j) (Sum.elim (Sum.elim v (Sum.elim x Fin.elim0)) (fun _ => t)) ↔
        ∃ y : Fin k → VFType (M := K),
          Holds ϖ θ_i (Sum.elim (bcPart v)
            (Sum.elim (Fin.append x (fun m => (y m).val))
              (Fin.append (ePart v) (ePart v)))) ∧
          Holds ϖ (σ.pres j).graph
            (Sum.elim (Sum.elim (bcPart v) (Sum.elim (fun m => (y m).val) Fin.elim0))
              (fun _ => t))
  τ_jac_iff : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
    ∀ (v : Fin p ⊕ Fin (qFull q l_i r_i) → K) (x : Fin k → K) (t : K),
      Holds ϖ τ_jac (Sum.elim (Sum.elim v (Sum.elim x Fin.elim0)) (fun _ => t)) ↔
        ∃ d : VFType (M := K),
          Holds ϖ g_i
            (Sum.elim (Sum.elim (bcPart v) (Sum.elim x (ePart v)))
              (Sum.elim (fun _ => d.val) Fin.elim0)) ∧
          t = iRv d.val

private theorem exists_pieceCodePack {p q k l_i r_i : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q))
    (θ_i : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l_i + l_i))))
    (g_i : LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin l_i)) ⊕ (Fin 1 ⊕ Fin 0)))
    (α_i : LRVpt.Formula ((Fin p ⊕ Fin r_i) ⊕ (Fin k ⊕ Fin 0)))
    (σ : FormCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0))) :
    Nonempty (PieceCodePack B θ_i g_i α_i σ) := by
  let PV := Fin p ⊕ Fin (qFull q l_i r_i)
  let PtV := PV ⊕ (Fin k ⊕ Fin 0)
  let bcMap : Fin p ⊕ Fin q → PV := Sum.map id cIdx
  let bsMap : Fin p ⊕ Fin r_i → PV := Sum.map id sIdx
  -- 1. rawDomD
  let rawDomD : LRVpt.Formula PtV :=
    exT (n := k) (m := 0)
      (substTheta θ_i
        (fun u => Term.var (.inl (.inl (bcMap u))))
        (fun m => Term.var (.inl (.inr (.inl m))))
        (fun m => Term.var (.inr (.inl m)))
        (fun j => Term.var (.inl (.inl (.inr (eIdx j))))))
  obtain ⟨domD, hdomD_qf, hdomD_qe⟩ := pointedQE rawDomD
  -- 2. rawDomB
  let α_in_domB : LRVpt.Formula (PtV ⊕ (Fin k ⊕ Fin 0)) :=
    α_i.relabel (Sum.elim (fun u => .inl (.inl (bsMap u)))
      (Sum.elim (fun m => .inr (.inl m)) Fin.elim0))
  let rawDomB : LRVpt.Formula PtV :=
    exT (n := k) (m := 0)
      (α_in_domB ⊓
        substTheta θ_i
          (fun u => Term.var (.inl (.inl (bcMap u))))
          (fun m => Term.var (.inr (.inl m)))
          (fun m => Term.var (.inl (.inr (.inl m))))
          (fun j => Term.var (.inl (.inl (.inr (eIdx j))))))
  obtain ⟨domB_qe, hdomB_qf, hdomB_qe⟩ := pointedQE rawDomB
  -- 3. rawSigmaH j
  let rawSigmaH (j : Fin σ.r) : LRVpt.Formula (PtV ⊕ Fin 1) :=
    let σ_at_y : LRVpt.Formula ((PtV ⊕ Fin 1) ⊕ (Fin k ⊕ Fin 0)) :=
      (σ.pres j).graph.relabel (Sum.elim
        (Sum.elim (fun u => .inl (.inl (.inl (bcMap u))))
          (Sum.elim (fun m => .inr (.inl m)) Fin.elim0))
        (fun t => .inl (.inr t)))
    exT (n := k) (m := 0)
      (substTheta θ_i
          (fun u => Term.var (.inl (.inl (.inl (bcMap u)))))
          (fun m => Term.var (.inl (.inl (.inr (.inl m)))))
          (fun m => Term.var (.inr (.inl m)))
          (fun m => Term.var (.inl (.inl (.inl (.inr (eIdx m)))))) ⊓
        σ_at_y)
  choose τ_σH hτ_σH_qf hτ_σH_qe using fun j => pointedQE (rawSigmaH j)
  -- 4. rawJacRV
  let g_at_d : LRVpt.Formula ((PtV ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 0)) :=
    g_i.relabel (Sum.elim
      (Sum.elim (fun u => .inl (.inl (.inl (bcMap u))))
        (Sum.elim (fun m => .inl (.inl (.inr (.inl m))))
          (fun m => .inl (.inl (.inl (.inr (eIdx m)))))))
      (Sum.elim (fun m => .inr (.inl m)) Fin.elim0))
  let rawJacRV : LRVpt.Formula (PtV ⊕ Fin 1) :=
    exT (n := 1) (m := 0)
      (g_at_d ⊓ (Term.var (.inl (.inr 0))).equal (PtTerm.rv (Term.var (.inr (.inl 0)))))
  obtain ⟨τ_jac, hτ_jac_qf, hτ_jac_qe⟩ := pointedQE rawJacRV
  have hbc (K : Type) (v : PV → K) : v ∘ bcMap = bcPart v := by
    funext u; cases u <;> rfl
  have hbs (K : Type) (v : PV → K) : v ∘ bsMap = bsPart v := by
    funext u; cases u <;> rfl
  refine ⟨⟨domD, domB_qe, τ_σH, τ_jac, hdomD_qf, hdomB_qf, hτ_σH_qf, hτ_jac_qf,
    ?_, ?_, ?_, ?_⟩⟩
  · intro K _ ϖ hK v x
    rw [hdomD_qe K ϖ hK]
    dsimp only [rawDomD]
    rw [holds_exVF]
    refine exists_congr fun y => ?_
    rw [holds_substTheta]
    apply iff_of_eq
    apply congrArg (Holds ϖ θ_i)
    funext idx
    rcases idx with (u | u) | (m | m) <;> rfl
  · intro K _ ϖ hK v y
    rw [hdomB_qe K ϖ hK]
    dsimp only [rawDomB]
    rw [holds_exVF]
    refine exists_congr fun x => ?_
    rw [holds_inf, holds_relabel, holds_substTheta]
    apply and_congr
    · apply iff_of_eq
      apply congrArg (Holds ϖ α_i)
      funext idx
      rcases idx with (u | u) | (m | m)
      · rfl
      · rfl
      · rfl
      · exact m.elim0
    · apply iff_of_eq
      apply congrArg (Holds ϖ θ_i)
      funext idx
      rcases idx with (u | u) | (m | m) <;> rfl
  · intro j K _ ϖ hK v x t
    rw [hτ_σH_qe j K ϖ hK]
    dsimp only [rawSigmaH]
    rw [holds_exVF]
    refine exists_congr fun y => ?_
    rw [holds_inf, holds_substTheta, holds_relabel]
    apply and_congr
    · apply iff_of_eq
      apply congrArg (Holds ϖ θ_i)
      funext idx
      rcases idx with (u | u) | (m | m) <;> rfl
    · apply iff_of_eq
      apply congrArg (Holds ϖ (σ.pres j).graph)
      funext idx
      rcases idx with ((u | u) | (m | m)) | u
      · rfl
      · rfl
      · rfl
      · exact m.elim0
      · rfl
  · intro K _ ϖ hK v x t
    rw [hτ_jac_qe K ϖ hK]
    dsimp only [rawJacRV]
    rw [holds_exVF]
    have hd_iff (d : Fin 1 → VFType (M := K)) :
        Holds ϖ (g_at_d ⊓ (Term.var (.inl (.inr 0))).equal (PtTerm.rv (Term.var (.inr (.inl 0)))))
          (Sum.elim (Sum.elim (Sum.elim v (Sum.elim x Fin.elim0)) (fun _ => t))
            (Sum.elim (fun m => (d m).val) Fin.elim0)) ↔
        Holds ϖ g_i
          (Sum.elim (Sum.elim (bcPart v) (Sum.elim x (ePart v)))
            (Sum.elim (fun _ => (d 0).val) Fin.elim0)) ∧
        t = iRv (d 0).val := by
      rw [holds_inf, holds_relabel, holds_equal]
      apply and_congr
      · apply iff_of_eq
        apply congrArg (Holds ϖ g_i)
        funext idx
        rcases idx with ((u | u) | (m | m)) | (u | u)
        · rfl
        · rfl
        · rfl
        · rfl
        · exact congrArg (fun c => (d c).val) (Subsingleton.elim u 0)
        · exact u.elim0
      · let a_d : ((PtV ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 0)) → K :=
          Sum.elim (Sum.elim (Sum.elim v (Sum.elim x Fin.elim0)) (fun _ => t))
            (Sum.elim (fun m => (d m).val) Fin.elim0)
        let dTerm : LRVpt.Term ((PtV ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 0)) :=
          Term.var (Sum.inr (Sum.inl 0))
        have hrv : (PtTerm.rv dTerm).realize (M := Section2.Pointed K ϖ) a_d = iRv (d 0).val :=
          Term.realize_functions_apply₁ (L := LRVpt) (M := Section2.Pointed K ϖ)
            (f := Sum.inl Fn.rvMap) (t := dTerm) (v := a_d)
        change t = (PtTerm.rv dTerm).realize (M := Section2.Pointed K ϖ) a_d ↔ t = iRv (d 0).val
        rw [hrv]
    constructor
    · rintro ⟨dVec, hd⟩
      exact ⟨dVec 0, (hd_iff dVec).mp hd⟩
    · rintro ⟨d, hd⟩
      exact ⟨fun _ => d, (hd_iff (fun _ => d)).mpr hd⟩

namespace PieceCodePack

variable {p q k l_i r_i : ℕ}
variable {B : LRVpt.Formula (Fin p ⊕ Fin q)}
variable {θ_i : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l_i + l_i)))}
variable {g_i : LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin l_i)) ⊕ (Fin 1 ⊕ Fin 0))}
variable {α_i : LRVpt.Formula ((Fin p ⊕ Fin r_i) ⊕ (Fin k ⊕ Fin 0))}
variable {σ : FormCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0))}

private abbrev domA (C : PieceCodePack B θ_i g_i α_i σ) :
    LRVpt.Formula ((Fin p ⊕ Fin (qFull q l_i r_i)) ⊕ (Fin k ⊕ Fin 0)) :=
  (baseFull B).relabel Sum.inl ⊓
    (α_i.relabel (Sum.map (Sum.map id sIdx) id) ⊓ C.domD)

private abbrev domB (C : PieceCodePack B θ_i g_i α_i σ) :
    LRVpt.Formula ((Fin p ⊕ Fin (qFull q l_i r_i)) ⊕ (Fin k ⊕ Fin 0)) :=
  (baseFull B).relabel Sum.inl ⊓ C.domB_qe

private abbrev formA (C : PieceCodePack B θ_i g_i α_i σ) :
    FormCode ((Fin p ⊕ Fin (qFull q l_i r_i)) ⊕ (Fin k ⊕ Fin 0)) :=
  ⟨σ.r + 1,
    Fin.append
      (fun j => ⟨(σ.pres j).n, (σ.pres j).pos, C.τ_σH j⟩)
      (fun _ => ⟨1, Nat.one_pos, C.τ_jac⟩)⟩

private abbrev formB (_C : PieceCodePack B θ_i g_i α_i σ) :
    FormCode ((Fin p ⊕ Fin (qFull q l_i r_i)) ⊕ (Fin k ⊕ Fin 0)) :=
  σ.relabel (Sum.map (Sum.map id cIdx) id)

private abbrev codeA (C : PieceCodePack B θ_i g_i α_i σ) : VFCode p (qFull q l_i r_i) k :=
  ⟨0, C.domA, C.formA⟩

private abbrev codeB (C : PieceCodePack B θ_i g_i α_i σ) : VFCode p (qFull q l_i r_i) k :=
  ⟨0, C.domB, C.formB⟩

private theorem codeA_isQF (C : PieceCodePack B θ_i g_i α_i σ) (hB : B.IsQF) (hα : α_i.IsQF) :
    C.codeA.IsQF := by
  refine ⟨(isQF_relabel (baseFull_isQF hB) _).inf
    ((isQF_relabel hα _).inf C.domD_isQF), ?_⟩
  intro j
  refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · dsimp only [PieceCodePack.codeA, PieceCodePack.formA, PresCode.IsQF]
    rw [Fin.append_left]
    exact C.τ_σH_isQF j'
  · dsimp only [PieceCodePack.codeA, PieceCodePack.formA, PresCode.IsQF]
    rw [Fin.append_right]
    exact C.τ_jac_isQF

private theorem codeB_isQF (C : PieceCodePack B θ_i g_i α_i σ) (hB : B.IsQF) (hσ : σ.IsQF) :
    C.codeB.IsQF := by
  refine ⟨(isQF_relabel (baseFull_isQF hB) _).inf C.domB_qe_isQF, ?_⟩
  intro j
  exact isQF_relabel (hσ j) _

private theorem holds_domA {K : Type} [LRV.Structure K] (ϖ : K)
    (C : PieceCodePack B θ_i g_i α_i σ)
    (v : Fin p ⊕ Fin (qFull q l_i r_i) → K) (x : Fin k ⊕ Fin 0 → K) :
    Holds ϖ C.domA (Sum.elim v x) ↔
      Holds ϖ B (bcPart v) ∧
      Holds ϖ α_i (Sum.elim (bsPart v) x) ∧
      Holds ϖ C.domD (Sum.elim v x) := by
  dsimp only [PieceCodePack.domA]
  rw [holds_inf, holds_inf, holds_relabel, Sum.elim_comp_inl, holds_baseFull, holds_relabel]
  refine and_congr_right fun _ => and_congr ?_ Iff.rfl
  apply iff_of_eq
  apply congrArg (Holds ϖ α_i)
  funext idx
  rcases idx with (u | u) | m <;> rfl

private theorem holds_domB {K : Type} [LRV.Structure K] (ϖ : K)
    (C : PieceCodePack B θ_i g_i α_i σ)
    (v : Fin p ⊕ Fin (qFull q l_i r_i) → K) (y : Fin k ⊕ Fin 0 → K) :
    Holds ϖ C.domB (Sum.elim v y) ↔
      Holds ϖ B (bcPart v) ∧ Holds ϖ C.domB_qe (Sum.elim v y) := by
  dsimp only [PieceCodePack.domB]
  rw [holds_inf, holds_relabel, Sum.elim_comp_inl, holds_baseFull]

private theorem isSorted_bcPart {K : Type} [LRV.Structure K]
    {v : Fin p ⊕ Fin (qFull q l_i r_i) → K} (hv : IsSorted v) :
    IsSorted (bcPart v) :=
  ⟨fun i => hv.1 i, fun j => hv.2 (cIdx j)⟩

private theorem elim_fin0_eq {K : Type} (x : Fin k ⊕ Fin 0 → K) :
    Sum.elim (x ∘ Sum.inl) Fin.elim0 = x := by
  funext idx
  rcases idx with i | j
  · rfl
  · exact j.elim0

private theorem codeB_isFamily {K : Type} [LRV.Structure K] (ϖ : K)
    (C : PieceCodePack B θ_i g_i α_i σ)
    (hσTot : ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → FormCode.IsTotalIn ϖ s σ) :
    C.codeB.IsFamily (baseFull B) ϖ := by
  intro v hv
  refine ⟨fun y _ hy => (holds_baseFull ϖ B v).mpr ((C.holds_domB ϖ v y).mp hy).1, ?_⟩
  intro hBv
  have hB_bc : Holds ϖ B (bcPart v) := (holds_baseFull ϖ B v).mp hBv
  have htot := hσTot (bcPart v) (isSorted_bcPart hv) hB_bc
  refine ⟨fun _ _ => Set.Subsingleton.finite (fun _ _ _ _ => Subsingleton.elim _ _),
    fun j y hy _ => ?_⟩
  obtain ⟨t, ⟨ht_rv, ht_nz⟩, ht_holds, ht_uniq⟩ := htot (y ∘ Sum.inl) hy.1 j
  have hrel (t' : K) :
      Holds ϖ (C.codeB.form.pres j).graph (Sum.elim (Sum.elim v y) (fun _ => t')) ↔
        Holds ϖ (σ.pres j).graph
          (Sum.elim (Sum.elim (bcPart v) (Sum.elim (y ∘ Sum.inl) Fin.elim0)) (fun _ => t')) := by
    change Holds ϖ ((σ.pres j).graph.relabel _) _ ↔ _
    rw [holds_relabel]
    apply iff_of_eq
    apply congrArg (Holds ϖ (σ.pres j).graph)
    funext idx
    rcases idx with ((u | u) | (m | m)) | u
    · rfl
    · rfl
    · rfl
    · exact m.elim0
    · rfl
  refine ⟨⟨t, ⟨ht_rv, (hrel t).mpr ht_holds⟩, fun t' ⟨ht'_rv, ht'_holds⟩ =>
    ht_uniq t' ht'_rv ((hrel t').mp ht'_holds)⟩, ?_⟩
  intro t' ht'_rv ht'_holds
  rw [ht_uniq t' ht'_rv ((hrel t').mp ht'_holds)]
  exact ht_nz

private theorem unique_presentFibreJac {K : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF]
    {ϖ : K} {s : Fin p ⊕ Fin q → K}
    (hbij : IsCommutingBij ϖ s θ_i) (hpres : PresentsFibreJacobian ϖ s θ_i g_i)
    (x : Fin k → VFType (M := K)) (z : Fin l_i → K)
    (hdom : ∃ y : Fin k → K, Holds ϖ θ_i
      (Sum.elim s (Sum.elim (Fin.append (fun m => (x m).val) y) (Fin.append z z)))) :
    ∃ d : VFType (M := K), d ≠ 0 ∧
      ∀ d' : VFType (M := K),
        Holds ϖ g_i (Sum.elim (Sum.elim s (Sum.elim (fun m => (x m).val) z))
          (Sum.elim (fun _ => d'.val) Fin.elim0)) ↔ d' = d := by
  by_cases hex : ∃ j : VFType (M := K), j ≠ 0 ∧ HasFibreJacobian ϖ s θ_i z x j
  · obtain ⟨j, hj_ne, hj_jac⟩ := hex
    refine ⟨j, hj_ne, fun d' => (hpres x z hdom d').trans ?_⟩
    constructor
    · intro h
      exact hasFibreJacobian_unique hbij (h.1 ⟨j, hj_ne, hj_jac⟩).2 hj_jac
    · intro hd_eq
      rw [hd_eq]
      exact ⟨fun _ => ⟨hj_ne, hj_jac⟩, fun hno => (hno ⟨j, hj_ne, hj_jac⟩).elim⟩
  · refine ⟨1, one_ne_zero, fun d' => (hpres x z hdom d').trans ?_⟩
    exact ⟨fun h => h.2 hex, fun h => ⟨fun h' => (hex h').elim, fun _ => h⟩⟩

private theorem codeA_isFamily {K : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF]
    (ϖ : K) (hK : ModelsTheory ϖ ACVFpt)
    (C : PieceCodePack B θ_i g_i α_i σ)
    (hBij : ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → IsCommutingBij ϖ s θ_i)
    (hPres : ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → PresentsFibreJacobian ϖ s θ_i g_i)
    (hσTot : ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → FormCode.IsTotalIn ϖ s σ) :
    C.codeA.IsFamily (baseFull B) ϖ := by
  intro v hv
  refine ⟨fun x _ hx => (holds_baseFull ϖ B v).mpr ((C.holds_domA ϖ v x).mp hx).1, ?_⟩
  intro hBv
  have hB_bc : Holds ϖ B (bcPart v) := (holds_baseFull ϖ B v).mp hBv
  have hbij := hBij (bcPart v) (isSorted_bcPart hv) hB_bc
  have hpres := hPres (bcPart v) (isSorted_bcPart hv) hB_bc
  have htot := hσTot (bcPart v) (isSorted_bcPart hv) hB_bc
  refine ⟨fun _ _ => Set.Subsingleton.finite (fun _ _ _ _ => Subsingleton.elim _ _),
    fun j x hx hx_dom => ?_⟩
  have hdomD : Holds ϖ C.domD (Sum.elim v (Sum.elim (x ∘ Sum.inl) Fin.elim0)) := by
    rw [elim_fin0_eq x]
    exact ((C.holds_domA ϖ v x).mp hx_dom).2.2
  obtain ⟨y, hy_θ⟩ := (C.domD_iff K ϖ hK v (x ∘ Sum.inl)).mp hdomD
  refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · have hpres_eq : (C.codeA.form.pres (Fin.castAdd 1 j')).graph = C.τ_σH j' := by
      dsimp only [PieceCodePack.codeA, PieceCodePack.formA]
      rw [Fin.append_left]
    rw [hpres_eq]
    obtain ⟨t, ⟨ht_rv, ht_nz⟩, ht_holds, ht_uniq⟩ :=
      htot (fun m => (y m).val) (fun m => (y m).property) j'
    have hiff (t' : K) :
        Holds ϖ (C.τ_σH j') (Sum.elim (Sum.elim v x) (fun _ => t')) ↔
          Holds ϖ (σ.pres j').graph
            (Sum.elim (Sum.elim (bcPart v) (Sum.elim (fun m => (y m).val) Fin.elim0))
              (fun _ => t')) := by
      rw [← elim_fin0_eq x, C.τ_σH_iff j' K ϖ hK v (x ∘ Sum.inl) t']
      constructor
      · rintro ⟨y', hy'_θ, hσ'⟩
        have hy_eq : (fun m => (y' m).val) = fun m => (y m).val :=
          (hbij.2.1 _ _ _ _ _ _ hy'_θ hy_θ).1
        rwa [hy_eq] at hσ'
      · intro hσ'
        exact ⟨y, hy_θ, hσ'⟩
    refine ⟨⟨t, ⟨ht_rv, (hiff t).mpr ht_holds⟩, fun t' ⟨ht'_rv, ht'_holds⟩ =>
      ht_uniq t' ht'_rv ((hiff t').mp ht'_holds)⟩, ?_⟩
    intro t' ht'_rv ht'_holds
    rw [ht_uniq t' ht'_rv ((hiff t').mp ht'_holds)]
    exact ht_nz
  · have hpres_eq : (C.codeA.form.pres (Fin.natAdd σ.r j')).graph = C.τ_jac := by
      dsimp only [PieceCodePack.codeA, PieceCodePack.formA]
      rw [Fin.append_right]
    rw [hpres_eq]
    let xVF : Fin k → VFType (M := K) := fun m => ⟨x (.inl m), hx.1 m⟩
    have hxVF_val : (fun m => (xVF m).val) = x ∘ Sum.inl := rfl
    obtain ⟨d, hd_ne, hd_iff⟩ := unique_presentFibreJac hbij hpres xVF (ePart v)
      ⟨fun m => (y m).val, hy_θ⟩
    let t := (CanonicalRV.encodedRv d).val
    have ht_rv : iRV t := (CanonicalRV.encodedRv d).property
    have ht_nz : t ≠ iRVZero := fun h0 => hd_ne ((CanonicalRV.encodedRv_zero_iff d).mp h0)
    have hiff (t' : K) :
        Holds ϖ C.τ_jac (Sum.elim (Sum.elim v x) (fun _ => t')) ↔ t' = t := by
      rw [← elim_fin0_eq x, C.τ_jac_iff K ϖ hK v (x ∘ Sum.inl) t']
      constructor
      · rintro ⟨d', hd'_g, rfl⟩
        have hd'_eq : d' = d := (hd_iff d').mp hd'_g
        rw [hd'_eq]
        rfl
      · rintro rfl
        exact ⟨d, (hd_iff d).mpr rfl, rfl⟩
    refine ⟨⟨t, ⟨ht_rv, (hiff t).mpr rfl⟩, fun t' ⟨_, ht'_holds⟩ => (hiff t').mp ht'_holds⟩, ?_⟩
    intro t' _ ht'_holds
    rw [(hiff t').mp ht'_holds]
    exact ht_nz

private theorem pointedDefinableR (R : HenRealization) {α β : Type}
    (v : α → R.M) (hv : ∀ u, v u ∈ R.S.base) (φ : LRVpt.Formula (α ⊕ β)) :
    (R.S.base : Set R.M).Definable LRV {w | Holds R.ϖ φ (Sum.elim v w)} := by
  let f : Unit ⊕ (α ⊕ β) → R.S.base ⊕ β :=
    Sum.elim (fun _ => Sum.inl ⟨R.ϖ, R.mem⟩) (Sum.map (fun u => ⟨v u, hv u⟩) id)
  let ψ : LRV.Formula (Unit ⊕ (α ⊕ β)) := BoundedFormula.constantsVarsEquiv φ
  refine Set.definable_iff_exists_formula_sum.mpr ⟨ψ.relabel f, ?_⟩
  ext w
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Formula.realize_relabel]
  have hf : Sum.elim (fun a : (R.S.base : Set R.M) => (a : R.M)) w ∘ f =
      Sum.elim (fun _ : Unit => R.ϖ) (Sum.elim v w) := by
    funext idx
    rcases idx with _ | (_ | _) <;> rfl
  rw [hf]
  exact (BoundedFormula.realize_constantsVarsEquiv
    (M := Section2.Pointed R.M R.ϖ) (φ := φ) (xs := Fin.elim0)).symm

private theorem realizes_and_class_eq (C : PieceCodePack B θ_i g_i α_i σ)
    (R : HenRealization)
    (hBij : ∀ s : Fin p ⊕ Fin q → R.M, IsSorted s → Holds R.ϖ B s → IsCommutingBij R.ϖ s θ_i)
    (hPres : ∀ s : Fin p ⊕ Fin q → R.M, IsSorted s → Holds R.ϖ B s →
      PresentsFibreJacobian R.ϖ s θ_i g_i)
    (hσTot : ∀ s : Fin p ⊕ Fin q → R.M, IsSorted s → Holds R.ϖ B s →
      FormCode.IsTotalIn R.ϖ s σ)
    (v : Fin p ⊕ Fin (qFull q l_i r_i) → R.M) (hv : IsSorted v)
    (hmem : ∀ u, v u ∈ R.S.base) (hBv : Holds R.ϖ (baseFull B) v) :
    ∃ W W₂ : VFCode.Obj R k,
      C.codeA.Realizes R v W ∧ C.codeB.Realizes R v W₂ ∧
      gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W =
        gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W₂ := by
  have hK := R.models_ACVFpt
  obtain ⟨W, hW⟩ := C.codeA.exists_realizesIn R.hc R.S R.ϖ R.mem (baseFull B)
    (C.codeA_isFamily R.ϖ hK hBij hPres hσTot) v hv hmem hBv
  obtain ⟨W₂, hW₂⟩ := C.codeB.exists_realizesIn R.hc R.S R.ϖ R.mem (baseFull B)
    (C.codeB_isFamily R.ϖ hσTot) v hv hmem hBv
  refine ⟨W, W₂, hW, hW₂, ?_⟩
  rcases W with ⟨mW, DomA, hfinA, ωW⟩
  rcases W₂ with ⟨mW₂, DomB, hfinB, ωW₂⟩
  have hmW : mW = 0 := hW.arity
  have hmW₂ : mW₂ = 0 := hW₂.arity
  subst hmW
  subst hmW₂
  have hB_bc : Holds R.ϖ B (bcPart v) := (holds_baseFull R.ϖ B v).mp hBv
  have hbij := hBij (bcPart v) (isSorted_bcPart hv) hB_bc
  have hpres_g := hPres (bcPart v) (isSorted_bcPart hv) hB_bc
  have hmemA_iff (x : Fin k → VFType (M := R.M)) :
      (x, Fin.elim0) ∈ DomA.carrier ↔
        Holds R.ϖ C.domA (Sum.elim v (Sum.elim (fun m => (x m).val) Fin.elim0)) := by
    have hd := hW.dom x Fin.elim0
    have h1 : (fun j : Fin 0 => (Fin.elim0 : Fin 0 → CanonicalRV.RVSort R.M) (Fin.cast rfl j)) =
        Fin.elim0 := Subsingleton.elim _ _
    have h2 : (fun j : Fin 0 => ((Fin.elim0 : Fin 0 → CanonicalRV.RVSort R.M) j).val) =
        Fin.elim0 := Subsingleton.elim _ _
    simpa only [h1, h2] using hd
  have hmemB_iff (y : Fin k → VFType (M := R.M)) :
      (y, Fin.elim0) ∈ DomB.carrier ↔
        Holds R.ϖ C.domB (Sum.elim v (Sum.elim (fun m => (y m).val) Fin.elim0)) := by
    have hd := hW₂.dom y Fin.elim0
    have h1 : (fun j : Fin 0 => (Fin.elim0 : Fin 0 → CanonicalRV.RVSort R.M) (Fin.cast rfl j)) =
        Fin.elim0 := Subsingleton.elim _ _
    have h2 : (fun j : Fin 0 => ((Fin.elim0 : Fin 0 → CanonicalRV.RVSort R.M) j).val) =
        Fin.elim0 := Subsingleton.elim _ _
    simpa only [h1, h2] using hd
  -- Build the fibre bijection `H_sub : DomA → DomB`.
  have hexY (a : DomA) :
      ∃ y : Fin k → VFType (M := R.M),
        Holds R.ϖ θ_i (Sum.elim (bcPart v)
          (Sum.elim (Fin.append (fun m => (a.val.1 m).val) (fun m => (y m).val))
            (Fin.append (ePart v) (ePart v)))) := by
    have ha_eq : a.val = (a.val.1, Fin.elim0) := Prod.ext rfl (Subsingleton.elim _ _)
    have hdomA := (hmemA_iff a.val.1).mp (ha_eq ▸ a.property)
    exact (C.domD_iff R.M R.ϖ hK v _).mp ((C.holds_domA R.ϖ v _).mp hdomA).2.2
  let hFun (a : DomA) : DomB :=
    let y := (hexY a).choose
    ⟨(y, Fin.elim0), (hmemB_iff y).mpr <| (C.holds_domB R.ϖ v _).mpr
      ⟨hB_bc, (C.domB_qe_iff R.M R.ϖ hK v _).mpr <| by
        have ha_eq : a.val = (a.val.1, Fin.elim0) := Prod.ext rfl (Subsingleton.elim _ _)
        have hdomA := (hmemA_iff a.val.1).mp (ha_eq ▸ a.property)
        exact ⟨a.val.1, ((C.holds_domA R.ϖ v _).mp hdomA).2.1, (hexY a).choose_spec⟩⟩⟩
  have hFun_spec (a : DomA) (y : Fin k → VFType (M := R.M)) :
      (hFun a).val.1 = y ↔
        Holds R.ϖ θ_i (Sum.elim (bcPart v)
          (Sum.elim (Fin.append (fun m => (a.val.1 m).val) (fun m => (y m).val))
            (Fin.append (ePart v) (ePart v)))) := by
    constructor
    · rintro rfl
      exact (hexY a).choose_spec
    · intro hy_θ
      have hy_eq := (hbij.2.1 _ _ _ _ _ _ (hexY a).choose_spec hy_θ).1
      funext m
      exact Subtype.ext (congrFun hy_eq m)
  let P := rawMixedSpace (M := R.M) k 0
  let H_sub : GammaGroundMap DomA DomB :=
    { toFun := hFun
      graph_definable := by
        apply (gammaGroundDefinable_iff_real R.S).mpr
        change (R.S.base : Set R.M).Definable LRV
          ((P.prod P).preimage {z | ∃ a : DomA, a.val = z.1 ∧ (hFun a).val = z.2})
        let bcMap : Fin p ⊕ Fin q → Fin p ⊕ Fin (qFull q l_i r_i) := Sum.map id cIdx
        let graphF : LRVpt.Formula
            ((Fin p ⊕ Fin (qFull q l_i r_i)) ⊕ ((Fin k ⊕ Fin 0) ⊕ (Fin k ⊕ Fin 0))) :=
          C.domA.relabel (Sum.map id Sum.inl) ⊓
            substTheta θ_i
              (fun u => Term.var (.inl (bcMap u)))
              (fun m => Term.var (.inr (.inl (.inl m))))
              (fun m => Term.var (.inr (.inr (.inl m))))
              (fun j => Term.var (.inl (.inr (eIdx j))))
        convert ((P.prod P).definable_domain (R.S.base : Set R.M)).inter
          (pointedDefinableR R v hmem graphF) using 1
        ext w
        constructor
        · rintro ⟨⟨hw1, hw2⟩, a, ha1, ha2⟩
          refine ⟨⟨hw1, hw2⟩, (holds_inf R.ϖ _ _ _).mpr ⟨?_, ?_⟩⟩
          · rw [holds_relabel]
            have hw1_dec : mixedValues (P.decode ⟨w ∘ Sum.inl, hw1⟩) = w ∘ Sum.inl :=
              mixedValues_decode ⟨w ∘ Sum.inl, hw1⟩
            have ha1' : a.val = P.decode ⟨w ∘ Sum.inl, hw1⟩ := ha1
            have ha_eq : a.val = (a.val.1, Fin.elim0) := Prod.ext rfl (Subsingleton.elim _ _)
            have hdom := (hmemA_iff a.val.1).mp (ha_eq ▸ a.property)
            have hx_eq : Sum.elim (fun m => (a.val.1 m).val) Fin.elim0 = w ∘ Sum.inl := by
              have hmv : Sum.elim (fun m => (a.val.1 m).val) Fin.elim0 = mixedValues a.val := by
                funext idx
                rcases idx with m | m; rfl; exact m.elim0
              exact hmv.trans ((congrArg mixedValues ha1').trans hw1_dec)
            refine Eq.mp (congrArg (Holds R.ϖ C.domA) ?_) hdom
            funext idx
            rcases idx with u | idx
            · rfl
            · exact congrFun hx_eq idx
          · rw [holds_substTheta]
            have hw1_dec : mixedValues (P.decode ⟨w ∘ Sum.inl, hw1⟩) = w ∘ Sum.inl :=
              mixedValues_decode ⟨w ∘ Sum.inl, hw1⟩
            have hw2_dec : mixedValues (P.decode ⟨w ∘ Sum.inr, hw2⟩) = w ∘ Sum.inr :=
              mixedValues_decode ⟨w ∘ Sum.inr, hw2⟩
            have ha1' : a.val = P.decode ⟨w ∘ Sum.inl, hw1⟩ := ha1
            have hθ := (hFun_spec a (P.decode ⟨w ∘ Sum.inr, hw2⟩).1).mp (congrArg Prod.fst ha2)
            refine Eq.mp (congrArg (Holds R.ϖ θ_i) ?_) hθ
            funext idx
            rcases idx with (u | u) | (m | m)
            · rfl
            · rfl
            · refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m
              · simp only [Sum.elim_inr, Sum.elim_inl, Fin.append_left]
                exact (congrArg (fun z : P.Carrier => (z.1 m').val) ha1').trans
                  (congrFun hw1_dec (.inl m'))
              · simp only [Sum.elim_inr, Sum.elim_inl, Fin.append_right]
                exact congrFun hw2_dec (.inl m')
            · rfl
        · rintro ⟨⟨hw1, hw2⟩, hgf⟩
          obtain ⟨hdom_f, hθ_f⟩ := (holds_inf R.ϖ _ _ _).mp hgf
          rw [holds_relabel] at hdom_f
          rw [holds_substTheta] at hθ_f
          let z1 := P.decode ⟨w ∘ Sum.inl, hw1⟩
          let z2 := P.decode ⟨w ∘ Sum.inr, hw2⟩
          have hw1_dec : mixedValues z1 = w ∘ Sum.inl := mixedValues_decode ⟨w ∘ Sum.inl, hw1⟩
          have hw2_dec : mixedValues z2 = w ∘ Sum.inr := mixedValues_decode ⟨w ∘ Sum.inr, hw2⟩
          have hz1_eq : z1 = (z1.1, Fin.elim0) := Prod.ext rfl (Subsingleton.elim _ _)
          have hz1_mem : z1 ∈ DomA.carrier := by
            rw [hz1_eq]
            apply (hmemA_iff z1.1).mpr
            refine Eq.mp (congrArg (Holds R.ϖ C.domA) ?_) hdom_f
            funext idx
            rcases idx with u | (m | m)
            · rfl
            · exact (congrFun hw1_dec (.inl m)).symm
            · exact m.elim0
          let a : DomA := ⟨z1, hz1_mem⟩
          refine ⟨⟨hw1, hw2⟩, a, rfl, ?_⟩
          have hθ_z : Holds R.ϖ θ_i (Sum.elim (bcPart v)
              (Sum.elim (Fin.append (fun m => (a.val.1 m).val) (fun m => (z2.1 m).val))
                (Fin.append (ePart v) (ePart v)))) := by
            refine Eq.mp (congrArg (Holds R.ϖ θ_i) ?_) hθ_f
            funext idx
            rcases idx with (u | u) | (m | m)
            · rfl
            · rfl
            · refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m
              · simp only [Sum.elim_inr, Sum.elim_inl, Fin.append_left]
                exact (congrFun hw1_dec (.inl m')).symm
              · simp only [Sum.elim_inr, Sum.elim_inl, Fin.append_right]
                exact (congrFun hw2_dec (.inl m')).symm
            · rfl
          exact Prod.ext ((hFun_spec a z2.1).mpr hθ_z) (Subsingleton.elim _ _) }
  have hH_sub : Function.Bijective H_sub := by
    constructor
    · intro a₁ a₂ heq
      have h1 := (hFun_spec a₁ (hFun a₁).val.1).mp rfl
      have h2 := (hFun_spec a₂ (hFun a₁).val.1).mp (congrArg (fun b : DomB => b.val.1) heq.symm)
      have hx_eq := (hbij.2.2 _ _ _ _ _ _ h1 h2).1
      apply Subtype.ext
      refine Prod.ext (funext fun m => Subtype.ext (congrFun hx_eq m)) (Subsingleton.elim _ _)
    · intro b
      have hb_eq : b.val = (b.val.1, Fin.elim0) := Prod.ext rfl (Subsingleton.elim _ _)
      have hdomB := (hmemB_iff b.val.1).mp (hb_eq ▸ b.property)
      obtain ⟨x, hx_α, hx_θ⟩ :=
        (C.domB_qe_iff R.M R.ϖ hK v _).mp ((C.holds_domB R.ϖ v _).mp hdomB).2
      have hx_domA : (x, Fin.elim0) ∈ DomA.carrier :=
        (hmemA_iff x).mpr <| (C.holds_domA R.ϖ v _).mpr
          ⟨hB_bc, hx_α, (C.domD_iff R.M R.ϖ hK v _).mpr ⟨b.val.1, hx_θ⟩⟩
      let a : DomA := ⟨(x, Fin.elim0), hx_domA⟩
      refine ⟨a, Subtype.ext (Prod.ext ((hFun_spec a b.val.1).mpr hx_θ) (Subsingleton.elim _ _))⟩
  let Ctx := R.S.toGammaGroundContext
  let U₀ : VFCode.Obj R k := ⟨0, DomA, hfinA, ωW⟩
  let V₀ : VFCode.Obj R k := ⟨0, DomB, hfinB, ωW₂⟩
  let bij : GammaGroundBijection U₀.domain V₀.domain := ⟨H_sub, hH_sub⟩
  let e₀ : GammaGroundEssentialVFMap U₀.domain V₀.domain := gammaEssentialOfBijection bij
  have hpres : e₀.PreservesGeneric Values.vfValueHom
      (gammaGroundMeasuredVFWeight U₀)
      (gammaGroundMeasuredVFWeight V₀) := by
    intro a ha_indep
    have hex_jac : ∃ j : VFType (M := R.M), j ≠ 0 ∧ HasMixedVFJacobianAt H_sub a j := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨1, one_ne_zero, hasMixedVFJacobianAt_zero_arity H_sub a⟩
      · obtain ⟨j, K_inv, hj, _, hKj⟩ := gammaGround_jacobian_inverse_of_independent
          Ctx.uncountable.le Ctx.saturated Ctx.small_real R.hv bij a ha_indep
        exact ⟨j, fun hz => zero_ne_one (by simpa only [hz, mul_zero] using hKj), hj⟩
    obtain ⟨j, hj_ne, hj_mixed⟩ := hex_jac
    have hj_fibre : HasFibreJacobian R.ϖ (bcPart v) θ_i (ePart v) a.val.1 j := by
      obtain ⟨F, ⟨ρ, hρ⟩, hJF⟩ := hj_mixed
      refine ⟨F, ρ, fun x' hx' => ?_, hJF⟩
      obtain ⟨hx'_mem, hHx'⟩ := hρ x' hx'
      have ha'_eq : (⟨(x', a.val.2), hx'_mem⟩ : DomA).val.1 = x' := rfl
      exact (hFun_spec ⟨(x', a.val.2), hx'_mem⟩ (F x')).mp (congrArg Prod.fst hHx')
    refine ⟨j, hj_mixed, ?_⟩
    change (gammaGroundFormValue ωW a).val =
      (gammaGroundFormValue ωW₂ (H_sub a)).val * Values.vfValueHom j
    obtain ⟨γ₁, hγ₁, hval₁⟩ := hW.form a
    obtain ⟨γ₂, hγ₂, hval₂⟩ := hW₂.form (H_sub a)
    have hγ_eq (m : Fin σ.r) : γ₁ (Fin.castAdd 1 m) = γ₂ m := by
      obtain ⟨t₁, ht₁, hpow₁⟩ := hγ₁ (Fin.castAdd 1 m)
      obtain ⟨t₂, ht₂, hpow₂⟩ := hγ₂ m
      have h1 : Holds R.ϖ (C.τ_σH m)
          (Sum.elim (Sum.elim v (Sum.elim (fun c => (a.val.1 c).val) Fin.elim0))
            (fun _ => t₁.val.val)) := by
        have h := (ht₁ t₁.val.val t₁.val.property).mpr rfl
        have hpres_eq : (C.codeA.form.pres (Fin.castAdd 1 m)).graph = C.τ_σH m := by
          dsimp only [PieceCodePack.codeA, PieceCodePack.formA]
          rw [Fin.append_left]
        rw [hpres_eq] at h
        refine Eq.mp (congrArg (Holds R.ϖ (C.τ_σH m)) ?_) h
        funext idx
        rcases idx with (u | (c | c)) | u
        · rfl
        · rfl
        · exact c.elim0
        · rfl
      obtain ⟨y', hy'_θ, hσ₁⟩ := (C.τ_σH_iff m R.M R.ϖ hK v _ _).mp h1
      have hy'_eq : y' = (H_sub a).val.1 := ((hFun_spec a y').mpr hy'_θ).symm
      rw [hy'_eq] at hσ₁
      have h2 : Holds R.ϖ (C.codeB.form.pres m).graph
          (Sum.elim (Sum.elim v (Sum.elim (fun c => ((H_sub a).val.1 c).val)
            (fun c : Fin 0 => ((H_sub a).val.2 (Fin.cast hW₂.arity.symm c)).val)))
            (fun _ => t₁.val.val)) := by
        change Holds R.ϖ ((σ.pres m).graph.relabel _) _
        rw [holds_relabel]
        refine Eq.mp (congrArg (Holds R.ϖ (σ.pres m).graph) ?_) hσ₁
        funext idx
        rcases idx with ((u | u) | (c | c)) | u
        · rfl
        · rfl
        · rfl
        · exact c.elim0
        · rfl
      have ht_eq : t₁ = t₂ := Subtype.ext (Subtype.ext ((ht₂ t₁.val.val t₁.val.property).mp h2))
      apply (pow_left_strictMono (σ.pres m).pos.ne').injective
      have hn_eq : (C.codeA.form.pres (Fin.castAdd 1 m)).n = (σ.pres m).n := by
        dsimp only [PieceCodePack.codeA, PieceCodePack.formA]
        rw [Fin.append_left]
      have hn₂_eq : (C.codeB.form.pres m).n = (σ.pres m).n := rfl
      rw [hn_eq] at hpow₁
      rw [hn₂_eq] at hpow₂
      exact hpow₁.trans (ht_eq ▸ hpow₂.symm)
    have hγ_last : (γ₁ (Fin.natAdd σ.r 0)).val = Values.vfValueHom j := by
      obtain ⟨t_last, ht_last, hpow_last⟩ := hγ₁ (Fin.natAdd σ.r 0)
      have hn_last : (C.codeA.form.pres (Fin.natAdd σ.r 0)).n = 1 := by
        dsimp only [PieceCodePack.codeA, PieceCodePack.formA]
        rw [Fin.append_right]
      have h1 : Holds R.ϖ C.τ_jac
          (Sum.elim (Sum.elim v (Sum.elim (fun c => (a.val.1 c).val) Fin.elim0))
            (fun _ => t_last.val.val)) := by
        have h := (ht_last t_last.val.val t_last.val.property).mpr rfl
        have hpres_eq : (C.codeA.form.pres (Fin.natAdd σ.r 0)).graph = C.τ_jac := by
          dsimp only [PieceCodePack.codeA, PieceCodePack.formA]
          rw [Fin.append_right]
        rw [hpres_eq] at h
        refine Eq.mp (congrArg (Holds R.ϖ C.τ_jac) ?_) h
        funext idx
        rcases idx with (u | (c | c)) | u
        · rfl
        · rfl
        · exact c.elim0
        · rfl
      obtain ⟨d, hd_g, ht_d⟩ := (C.τ_jac_iff R.M R.ϖ hK v _ _).mp h1
      have hdom_θ : ∃ y : Fin k → R.M, Holds R.ϖ θ_i
          (Sum.elim (bcPart v) (Sum.elim (Fin.append (fun c => (a.val.1 c).val) y)
            (Fin.append (ePart v) (ePart v)))) :=
        ⟨fun c => ((H_sub a).val.1 c).val, (hFun_spec a (H_sub a).val.1).mp rfl⟩
      have hd_j : d = j := by
        have hp_iff := (hpres_g a.val.1 (ePart v) hdom_θ d).mp hd_g
        exact hasFibreJacobian_unique hbij (hp_iff.1 ⟨j, hj_ne, hj_fibre⟩).2 hj_fibre
      rw [hd_j] at ht_d
      rw [hn_last, pow_one] at hpow_last
      have hval_last := (congrArg Subtype.val hpow_last).trans
        (DiamondIntegral.Section2.rvFiniteValue_val t_last)
      have ht_enc : t_last.val = CanonicalRV.encodedRv j := Subtype.ext ht_d
      rw [ht_enc] at hval_last
      exact hval_last
    rw [hval₁, hval₂]
    calc
      (∏ m : Fin (σ.r + 1), γ₁ m).val
          = ∏ m : Fin (σ.r + 1), (γ₁ m).val := map_prod Values.gammaValHom γ₁ Finset.univ
      _ = (∏ m : Fin σ.r, (γ₁ (Fin.castAdd 1 m)).val) * (γ₁ (Fin.natAdd σ.r 0)).val := by
            rw [Fin.prod_univ_add, Fin.prod_univ_one]
      _ = (∏ m : Fin σ.r, (γ₂ m).val) * Values.vfValueHom j := by
            rw [hγ_last]
            congr 1
            exact Finset.prod_congr rfl fun m _ => congrArg Subtype.val (hγ_eq m)
      _ = (∏ m : Fin C.codeB.form.r, γ₂ m).val * Values.vfValueHom j :=
            congrArg (· * Values.vfValueHom j)
              (map_prod Values.gammaValHom γ₂ Finset.univ).symm
  let hom := gammaMeasuredHomOfGenericEssential
    Ctx.uncountable.le Ctx.saturated Ctx.small_real R.hv e₀ hpres
  exact gammaGroundMeasuredVFSemiringClass_iso Ctx R.hc R.hv hom

private theorem piece_cov_integral (C : PieceCodePack B θ_i g_i α_i σ)
    (hB : B.IsQF) (hα : α_i.IsQF) (hσ : σ.IsQF)
    (hBij : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → IsCommutingBij ϖ s θ_i)
    (hPres : ∀ (K : Type) [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → PresentsFibreJacobian ϖ s θ_i g_i)
    (hσTot : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → FormCode.IsTotalIn ϖ s σ) :
    ∃ N_cov : ℕ, ∀ L : PointedLocalField, N_cov < L.p →
      ∀ (b : Fin p → L.carrier) (c_full : Fin (qFull q l_i r_i) → L.RV),
        L.HoldsAt (baseFull B) b c_full →
        ∫⁻ y in C.codeB.fibreL L b c_full Fin.elim0,
            qpowQ L.carrier (C.codeB.formL L b c_full y Fin.elim0) ∂(haarPi L.carrier k) =
          ∫⁻ x in C.codeA.fibreL L b c_full Fin.elim0,
            qpowQ L.carrier (C.codeA.formL L b c_full x Fin.elim0) ∂(haarPi L.carrier k) := by
  obtain ⟨N_cov, hN_cov⟩ := change_of_variables_integral_no_rv
    (baseFull B) (baseFull_isQF hB) C.codeA C.codeB
    (C.codeA_isQF hB hα) (C.codeB_isQF hB hσ) rfl rfl
    (fun R v hv hmem hBv => C.realizes_and_class_eq R
      (hBij R.M R.ϖ R.models_ACVFpt)
      (hPres R.M R.ϖ R.models_ACVFpt)
      (hσTot R.M R.ϖ R.models_ACVFpt)
      v hv hmem hBv)
  refine ⟨N_cov, fun L hL b c_full hBf => ?_⟩
  simpa only [show (fun j : Fin 0 => j.elim0) = Fin.elim0 from Subsingleton.elim _ _]
    using hN_cov L hL b c_full hBf

end PieceCodePack

end PieceCodes

/-! ## Part 3: Downward certificates for local properties of pieces, forms, and Jacobians -/

section PieceLocal

private theorem sorted_in_ambient (R : HenRealization) {p q : ℕ}
    (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s) : IsSorted (Subtype.val ∘ s) := by
  have hrel (r : LRV.Relations 1) (y : R.base) :
      Structure.RelMap r ![(y : R.M)] ↔ Structure.RelMap r ![y] := by
    have he : R.S.base.subtype ∘ (![y] : Fin 1 → R.base) = ![(y : R.M)] := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    rw [← he]
    exact R.S.base.subtype.map_rel r ![y]
  exact ⟨fun i => (hrel Rel.memVF _).mpr (hs.1 i),
    fun i => (hrel Rel.memRV _).mpr (hs.2 i)⟩

private theorem downward_iInf {α : Type} {r : ℕ} (f : Fin r → LRVpt.Formula α)
    (hf : ∀ i, Downward (f i)) : Downward (Formula.iInf f) := by
  have fold (xs : List (Fin r)) : Downward ((xs.map f).foldr (· ⊓ ·) ⊤) := by
    induction xs with
    | nil => exact downward_of_isQF BoundedFormula.IsQF.top
    | cons i xs ih => exact (hf i).inf ih
  exact fold _

private theorem eventually_of_downward_on {p q : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF)
    (Θ : LRVpt.Formula (Fin p ⊕ Fin q)) (hΘ : Downward Θ)
    (hAmb : ∀ (R : HenRealization) (s : Fin p ⊕ Fin q → R.M),
      IsSorted s → Holds R.ϖ B s → Holds R.ϖ Θ s) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c → L.HoldsAt Θ b c := by
  apply certified_eventually_of_realizations (fun L b c => L.HoldsAt Θ b c) B
  intro R s hs hBs
  refine ⟨Θ, fun _ _ _ h => h, R.holds_base_of_downward hΘ s ?_⟩
  exact hAmb R (Subtype.val ∘ s) (sorted_in_ambient R s hs)
    ((holds_substructure_iff_of_isQF R.S.base R.mem hB s).mp hBs)

private def θRel {p q k l_i : ℕ} {W : Type}
    (f_bc : Fin p ⊕ Fin q → W) (f_xy : Fin (k + k) → W) (f_e : Fin l_i → W) :
    (Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l_i + l_i)) → W :=
  Sum.elim f_bc (Sum.elim f_xy (Fin.addCases (motive := fun _ => W) f_e f_e))

private theorem holds_θRel {K W : Type} [LRV.Structure K] (ϖ : K) {p q k l_i : ℕ}
    (θ_i : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l_i + l_i))))
    (f_bc : Fin p ⊕ Fin q → W) (f_xy : Fin (k + k) → W) (f_e : Fin l_i → W) (a : W → K) :
    Holds ϖ (θ_i.relabel (θRel f_bc f_xy f_e)) a ↔
      Holds ϖ θ_i (Sum.elim (a ∘ f_bc)
        (Sum.elim (a ∘ f_xy) (Fin.append (a ∘ f_e) (a ∘ f_e)))) := by
  rw [holds_relabel]
  apply iff_of_eq
  apply congrArg (Holds ϖ θ_i)
  funext idx
  rcases idx with u | (m | j)
  · rfl
  · rfl
  · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
      simp only [θRel, Function.comp_apply, Sum.elim_inr, Fin.addCases_left,
        Fin.addCases_right, Fin.append_left, Fin.append_right]

private theorem bcPart_assignL (L : PointedLocalField) {p q l_i r_i : ℕ}
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (e : Fin l_i → L.RV) (s : Fin r_i → L.RV) :
    bcPart (L.assign b (Fin.append (Fin.append c e) s)) = L.assign b c := by
  funext idx
  rcases idx with i | j
  · rfl
  · simp only [bcPart, cPart, cIdx, Function.comp_apply, Sum.elim_inr,
      PointedLocalField.assign, mixedAssign, Fin.append_left]

private theorem assign_cIdx (L : PointedLocalField) {p q l_i r_i : ℕ}
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (e : Fin l_i → L.RV) (s : Fin r_i → L.RV)
    (u : Fin p ⊕ Fin q) :
    L.assign b (Fin.append (Fin.append c e) s) (Sum.map id cIdx u) = L.assign b c u := by
  rcases u with i | j
  · rfl
  · simp only [cIdx, Function.comp_apply, Sum.map_inr, PointedLocalField.assign, mixedAssign,
      Sum.elim_inr, Fin.append_left]

private theorem assign_sIdx (L : PointedLocalField) {p q l_i r_i : ℕ}
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (e : Fin l_i → L.RV) (s : Fin r_i → L.RV)
    (u : Fin p ⊕ Fin r_i) :
    L.assign b (Fin.append (Fin.append c e) s) (Sum.map id sIdx u) = L.assign b s u := by
  rcases u with i | j
  · rfl
  · simp only [sIdx, Sum.map_inr, PointedLocalField.assign, mixedAssign,
      Sum.elim_inr, Fin.append_right]

private theorem assign_eIdx (L : PointedLocalField) {p q l_i r_i : ℕ}
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (e : Fin l_i → L.RV) (s : Fin r_i → L.RV)
    (j : Fin l_i) :
    L.assign b (Fin.append (Fin.append c e) s) (Sum.inr (eIdx j)) = Sum.inr (e j) := by
  simp only [eIdx, Function.comp_apply, PointedLocalField.assign, mixedAssign, Sum.elim_inr,
    Fin.append_left, Fin.append_right]

private theorem holdsAt_baseFull (L : PointedLocalField) {p q l_i r_i : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q))
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (e : Fin l_i → L.RV) (s : Fin r_i → L.RV) :
    L.HoldsAt (baseFull B) b (Fin.append (Fin.append c e) s) ↔ L.HoldsAt B b c := by
  unfold PointedLocalField.HoldsAt
  rw [holds_baseFull, bcPart_assignL]

private theorem presCode_valueL_congr {α β : Type} (τ₁ : PresCode α) (τ₂ : PresCode β)
    (L : PointedLocalField) (s₁ : α → L.K) (s₂ : β → L.K)
    (hn : τ₁.n = τ₂.n)
    (hiff : ∀ u : RVLUnit L.carrier, τ₁.HoldsL L s₁ u ↔ τ₂.HoldsL L s₂ u) :
    τ₁.valueL L s₁ = τ₂.valueL L s₂ := by
  by_cases h₁ : ∃! t : RVLUnit L.carrier, τ₁.HoldsL L s₁ t
  · have h₂ : ∃! t : RVLUnit L.carrier, τ₂.HoldsL L s₂ t :=
      ⟨h₁.choose, (hiff _).mp h₁.choose_spec.1,
        fun t ht => h₁.choose_spec.2 t ((hiff _).mpr ht)⟩
    have hch : h₁.choose = h₂.choose :=
      h₂.choose_spec.2 h₁.choose ((hiff _).mp h₁.choose_spec.1)
    rw [PresCode.valueL, PresCode.valueL, dite_eq_left h₁, dite_eq_left h₂, hch, hn]
  · have h₂ : ¬ ∃! t : RVLUnit L.carrier, τ₂.HoldsL L s₂ t := fun h =>
      h₁ ⟨h.choose, (hiff _).mpr h.choose_spec.1,
        fun t ht => h.choose_spec.2 t ((hiff _).mp ht)⟩
    rw [PresCode.valueL, PresCode.valueL, dite_eq_right h₁, dite_eq_right h₂]

private theorem eventually_sigma_finite {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF)
    (σ : FormCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0))) (hσ : σ.IsQF)
    (hσTot : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → FormCode.IsTotalIn ϖ s σ) :
    ∃ N_σ : ℕ, ∀ L : PointedLocalField, N_σ < L.p →
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
      ∀ y : Fin k → L.carrier,
        σ.valueL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0)) ≠ ⊤ := by
  let V₁ := (Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)
  let pres_here (j : Fin σ.r) : LRVpt.Formula (V₁ ⊕ (Fin 0 ⊕ Fin 1)) :=
    (σ.pres j).graph.relabel (Sum.map id Sum.inr)
  let nz_t : LRVpt.Formula (V₁ ⊕ (Fin 0 ⊕ Fin 1)) :=
    ∼((Term.var (.inr (.inr 0))).equal PtTerm.rvZero)
  let Θ : LRVpt.Formula (Fin p ⊕ Fin q) :=
    allT (Formula.iInf fun j : Fin σ.r => exUniqueT (pres_here j ⊓ nz_t))
  have hnz_qf : nz_t.IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF.not
  have hΘ : Downward Θ :=
    (downward_iInf _ fun j =>
      downward_exUniqueT ((isQF_relabel (hσ j) _).inf hnz_qf)).allT
  obtain ⟨N_σ, hN_σ⟩ := eventually_of_downward_on B hB Θ hΘ (by
    intro R s hs hBs
    have htot := hσTot R.M R.ϖ R.models_ACVFpt s hs hBs
    rw [holds_allT]
    intro yVec hyVec
    rw [holds_iInf]
    intro j
    obtain ⟨t, ⟨ht_rv, ht_nz⟩, ht_holds, ht_uniq⟩ := htot (yVec ∘ Sum.inl) hyVec.1 j
    have hrvZero_eq : (iRVZero : R.M) = Structure.funMap (L := LRV) Fn.rvZero Fin.elim0 :=
      congrArg (Structure.funMap (L := LRV) (M := R.M) Fn.rvZero) (Subsingleton.elim _ _)
    have hbody (w : Fin 0 ⊕ Fin 1 → R.M) :
        Holds R.ϖ (pres_here j ⊓ nz_t) (Sum.elim (Sum.elim s yVec) w) ↔
          Holds R.ϖ (σ.pres j).graph
            (Sum.elim (Sum.elim s (Sum.elim (yVec ∘ Sum.inl) Fin.elim0)) (fun _ => w (.inr 0))) ∧
          w (.inr 0) ≠ Structure.funMap (L := LRV) Fn.rvZero Fin.elim0 := by
      rw [holds_inf, holds_relabel, holds_not, holds_equal, realize_ptRVZero, hrvZero_eq]
      refine and_congr ?_ Iff.rfl
      apply iff_of_eq
      apply congrArg (Holds R.ϖ (σ.pres j).graph)
      funext idx
      rcases idx with (u | (m | c)) | c
      · rfl
      · rfl
      · exact c.elim0
      · exact congrArg (fun z => w (.inr z)) (Subsingleton.elim c 0)
    rw [holds_exUniqueT]
    let w₀ : {w : Fin 0 ⊕ Fin 1 → R.M // IsSorted w} :=
      ⟨Sum.elim Fin.elim0 (fun _ => t), ⟨fun c => c.elim0, fun _ => ht_rv⟩⟩
    refine ⟨w₀, (hbody w₀.val).mpr ⟨ht_holds, ht_nz⟩, fun w hw => ?_⟩
    obtain ⟨hw_holds, _⟩ := (hbody w.val).mp hw
    have hw_eq : w.val (.inr 0) = t := ht_uniq (w.val (.inr 0)) (w.property.2 0) hw_holds
    apply Subtype.ext
    funext idx
    rcases idx with c | c
    · exact c.elim0
    · exact (congrArg (fun z => w.val (.inr z)) (Subsingleton.elim c 0)).trans hw_eq)
  refine ⟨N_σ, fun L hL b c hBc y => ?_⟩
  have hΘL := hN_σ L hL b c hBc
  have hAll := (PointedLocalField.holds_allT L _ (L.assign b c)).mp hΘL y Fin.elim0
  have hpres_fin (j : Fin σ.r) :
      ∃! u : RVLUnit L.carrier,
        (σ.pres j).HoldsL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0)) u := by
    have hj := (holds_iInf L.pt _ _).mp hAll j
    obtain ⟨xt, hxt, huniq⟩ := (PointedLocalField.holds_exUniqueT L _ _).mp hj
    have hbodyL (t : L.RV) :
        Holds L.pt (pres_here j ⊓ nz_t)
          (Sum.elim (Sum.elim (L.assign b c) (L.assign y Fin.elim0))
            (L.assign Fin.elim0 (fun _ => t))) ↔
          Holds L.pt (σ.pres j).graph
            (Sum.elim (Sum.elim (L.assign b c) (L.assign y Fin.elim0)) (fun _ => Sum.inr t)) ∧
          t ≠ none := by
      rw [holds_inf, holds_relabel, holds_not, holds_equal, realize_ptRVZero]
      refine and_congr ?_ ?_
      · apply iff_of_eq
        apply congrArg (Holds L.pt (σ.pres j).graph)
        funext idx
        rcases idx with u | c <;> rfl
      · change (Sum.inr t : L.K) ≠ iRVZero ↔ t ≠ none
        rw [ACVFQE.Models.ConcreteValued.rvZero_eq (vL L.carrier)]
        exact not_congr (Sum.inr.injEq t none).to_iff
    have hxt_eq : xt = (Fin.elim0, fun _ => xt.2 0) :=
      Prod.ext (Subsingleton.elim _ _)
        (funext fun c => congrArg xt.2 (Subsingleton.elim c 0))
    rw [hxt_eq] at hxt
    obtain ⟨hxt_holds, hxt_ne⟩ := (hbodyL (xt.2 0)).mp hxt
    cases hopt : xt.2 0 with
    | none => exact (hxt_ne hopt).elim
    | some u₀ =>
      rw [hopt] at hxt_holds
      refine ⟨u₀, hxt_holds, fun u hu => ?_⟩
      have hu_pair : (Fin.elim0, fun _ : Fin 1 => (some u : L.RV)) = xt :=
        huniq (Fin.elim0, fun _ => some u) ((hbodyL (some u)).mpr ⟨hu, Option.some_ne_none u⟩)
      have hu_val : (some u : L.RV) = xt.2 0 := congrFun (congrArg Prod.snd hu_pair) 0
      exact Option.some.inj (hu_val.trans hopt)
  have hval (j : Fin σ.r) :
      (σ.pres j).valueL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0)) =
        (((vrvZ L.carrier (hpres_fin j).choose : ℚ) / ((σ.pres j).n : ℚ) : ℚ) : WithTop ℚ) := by
    rw [PresCode.valueL, dite_eq_left (hpres_fin j)]
  rw [FormCode.valueL, Finset.sum_congr rfl fun j _ => hval j, ← WithTop.coe_sum]
  exact WithTop.coe_ne_top

private theorem eventually_g_functional {p q k l_i : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF)
    (θ_i : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l_i + l_i)))) (hθ : θ_i.IsQF)
    (g_i : LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin l_i)) ⊕ (Fin 1 ⊕ Fin 0)))
    (hg : g_i.IsQF)
    (hBij : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → IsCommutingBij ϖ s θ_i)
    (hPres : ∀ (K : Type) [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → PresentsFibreJacobian ϖ s θ_i g_i) :
    ∃ N_g : ℕ, ∀ L : PointedLocalField, N_g < L.p →
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
      ∀ (x y : Fin k → L.carrier) (e : Fin l_i → L.RV),
        L.HoldsAt₂ θ_i b c (Fin.append x y) (Fin.append e e) →
        ∃ d : L.carrier, d ≠ 0 ∧
          ∀ d' : L.carrier,
            Holds L.pt g_i
              (Sum.elim (Sum.elim (L.assign b c) (L.assign x e))
                (L.assign (fun _ => d') Fin.elim0)) ↔ d' = d := by
  let V₁ := (Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin l_i)
  let θ_here : LRVpt.Formula V₁ :=
    θ_i.relabel (θRel Sum.inl (fun m => .inr (.inl m)) (fun j => .inr (.inr j)))
  let g_here : LRVpt.Formula (V₁ ⊕ (Fin 1 ⊕ Fin 0)) :=
    g_i.relabel (Sum.map (Sum.map id (Sum.map (Fin.castAdd k) id)) id)
  let nz_d : LRVpt.Formula (V₁ ⊕ (Fin 1 ⊕ Fin 0)) :=
    vfNeZero (Term.var (.inr (.inl 0)))
  let Θ : LRVpt.Formula (Fin p ⊕ Fin q) :=
    allT (θ_here.imp (exUniqueT g_here ⊓ allT (g_here.imp nz_d)))
  have hnz_qf : nz_d.IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF.not
  have hΘ : Downward Θ :=
    (Downward.imp_of_isQF (isQF_relabel hθ _)
      ((downward_exUniqueT (isQF_relabel hg _)).inf
        (Downward.imp_of_isQF (isQF_relabel hg _) (downward_of_isQF hnz_qf)).allT)).allT
  obtain ⟨N_g, hN_g⟩ := eventually_of_downward_on B hB Θ hΘ (by
    intro R s hs hBs
    have hbij := hBij R.M R.ϖ R.models_ACVFpt s hs hBs
    have hpres := hPres R.M R.ϖ R.models_ACVFpt s hs hBs
    rw [holds_allT]
    intro xye hxye
    rw [holds_imp, holds_θRel]
    intro hθ_xye
    let xVF : Fin k → VFType (M := R.M) :=
      fun m => ⟨xye (.inl (Fin.castAdd k m)), hxye.1 (Fin.castAdd k m)⟩
    let yVal : Fin k → R.M := fun m => xye (.inl (Fin.natAdd k m))
    let eVal : Fin l_i → R.M := fun j => xye (.inr j)
    have hxy_eq : (fun m : Fin (k + k) => xye (.inl m)) =
        Fin.append (fun m => (xVF m).val) yVal := by
      funext m
      refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m <;>
        simp only [Fin.append_left, Fin.append_right, xVF, yVal]
    have hθ_dom : Holds R.ϖ θ_i
        (Sum.elim s (Sum.elim (Fin.append (fun m => (xVF m).val) yVal)
          (Fin.append eVal eVal))) := by
      refine Eq.mp (congrArg (Holds R.ϖ θ_i) ?_) hθ_xye
      funext idx
      rcases idx with u | (m | j)
      · rfl
      · exact congrFun hxy_eq m
      · rfl
    obtain ⟨d, hd_ne, hd_iff⟩ :=
      PieceCodePack.unique_presentFibreJac hbij hpres xVF eVal ⟨yVal, hθ_dom⟩
    have hg_rel (dVec : Fin 1 ⊕ Fin 0 → R.M) (hdVec : IsSorted dVec) :
        Holds R.ϖ g_here (Sum.elim (Sum.elim s xye) dVec) ↔
          (⟨dVec (.inl 0), hdVec.1 0⟩ : VFType (M := R.M)) = d := by
      rw [holds_relabel]
      refine (Iff.of_eq (congrArg (Holds R.ϖ g_i) ?_)).trans
        (hd_iff ⟨dVec (.inl 0), hdVec.1 0⟩)
      funext idx
      rcases idx with (u | (m | j)) | (c | c)
      · rfl
      · rfl
      · rfl
      · exact congrArg (fun z => dVec (.inl z)) (Subsingleton.elim c 0)
      · exact c.elim0
    rw [holds_inf, holds_exUniqueT, holds_allT]
    refine ⟨?_, ?_⟩
    · let w₀ : {w : Fin 1 ⊕ Fin 0 → R.M // IsSorted w} :=
        ⟨Sum.elim (fun _ => d.val) Fin.elim0, ⟨fun _ => d.property, fun c => c.elim0⟩⟩
      refine ⟨w₀, (hg_rel w₀.val w₀.property).mpr rfl, fun w hw => ?_⟩
      have hd_eq : (⟨w.val (.inl 0), w.property.1 0⟩ : VFType (M := R.M)) = d :=
        (hg_rel w.val w.property).mp hw
      apply Subtype.ext
      funext idx
      rcases idx with c | c
      · exact (congrArg (fun z => w.val (.inl z)) (Subsingleton.elim c 0)).trans
          (congrArg Subtype.val hd_eq)
      · exact c.elim0
    · intro w hw
      rw [holds_imp]
      intro hgw
      have hd_eq : (⟨w (.inl 0), hw.1 0⟩ : VFType (M := R.M)) = d := (hg_rel w hw).mp hgw
      exact (holds_vfNeZero R.ϖ (Sum.elim (Sum.elim s xye) w)
        (Term.var (.inr (.inl 0))) ⟨w (.inl 0), hw.1 0⟩ rfl).mpr (hd_eq.symm ▸ hd_ne))
  refine ⟨N_g, fun L hL b c hBc x y e hθ_L => ?_⟩
  have hΘL := hN_g L hL b c hBc
  have hAll := (PointedLocalField.holds_allT L _ (L.assign b c)).mp hΘL (Fin.append x y) e
  rw [holds_imp, holds_θRel] at hAll
  have hθ_L' : Holds L.pt θ_i
      (Sum.elim (Sum.elim (L.assign b c) (L.assign (Fin.append x y) e) ∘ Sum.inl)
        (Sum.elim (Sum.elim (L.assign b c) (L.assign (Fin.append x y) e) ∘ fun m => .inr (.inl m))
          (Fin.append
            (Sum.elim (L.assign b c) (L.assign (Fin.append x y) e) ∘ fun j => .inr (.inr j))
            (Sum.elim (L.assign b c) (L.assign (Fin.append x y) e) ∘ fun j => .inr (.inr j))))) := by
    refine Eq.mp (congrArg (Holds L.pt θ_i) ?_) hθ_L
    funext idx
    rcases idx with u | (m | j)
    · rfl
    · rfl
    · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
        simp only [PointedLocalField.assign, mixedAssign, Function.comp_apply,
          Sum.elim_inr, Fin.append_left, Fin.append_right]
  obtain ⟨hExU, hNz⟩ := (holds_inf L.pt _ _ _).mp (hAll hθ_L')
  obtain ⟨xt, hxt, huniq⟩ := (PointedLocalField.holds_exUniqueT L _ _).mp hExU
  let d : L.carrier := xt.1 0
  have hxt_eq : xt = (fun _ => d, Fin.elim0) :=
    Prod.ext (funext fun c => congrArg xt.1 (Subsingleton.elim c 0)) (Subsingleton.elim _ _)
  rw [hxt_eq] at hxt
  have hg_relL (d' : L.carrier) :
      Holds L.pt g_here
        (Sum.elim (Sum.elim (L.assign b c) (L.assign (Fin.append x y) e))
          (L.assign (fun _ => d') Fin.elim0)) ↔
        Holds L.pt g_i
          (Sum.elim (Sum.elim (L.assign b c) (L.assign x e))
            (L.assign (fun _ => d') Fin.elim0)) := by
    rw [holds_relabel]
    apply iff_of_eq
    apply congrArg (Holds L.pt g_i)
    funext idx
    rcases idx with (u | (m | j)) | (c | c)
    · rfl
    · simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr,
        Sum.elim_inl, Sum.elim_inr, PointedLocalField.assign, mixedAssign, Fin.append_left]
    · rfl
    · rfl
    · exact c.elim0
  have hnz_d := (PointedLocalField.holds_allT L _ _).mp hNz (fun _ => d) Fin.elim0
  rw [holds_imp] at hnz_d
  have hnz_holds := hnz_d hxt
  dsimp only [nz_d] at hnz_holds
  rw [vfNeZero, holds_not, holds_equal, realize_ptVFZero] at hnz_holds
  have hd_ne : d ≠ 0 := by
    intro hd0
    apply hnz_holds
    change (Sum.inl d : L.K) = iVFZero
    rw [hd0, ACVFQE.Models.ConcreteValued.vfZero_eq (vL L.carrier)]
  refine ⟨d, hd_ne, fun d' => ?_⟩
  rw [← hg_relL d']
  constructor
  · intro hd'
    have heq := huniq (fun _ => d', Fin.elim0) hd'
    exact congrFun (congrArg Prod.fst heq) 0
  · rintro rfl
    exact hxt

namespace PieceCodePack

variable {p q k l_i r_i : ℕ}
variable {B : LRVpt.Formula (Fin p ⊕ Fin q)}
variable {θ_i : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l_i + l_i)))}
variable {g_i : LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin l_i)) ⊕ (Fin 1 ⊕ Fin 0))}
variable {α_i : LRVpt.Formula ((Fin p ⊕ Fin r_i) ⊕ (Fin k ⊕ Fin 0))}
variable {σ : FormCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0))}

private theorem eventually_domD_bwd (C : PieceCodePack B θ_i g_i α_i σ)
    (hB : B.IsQF) (hθ : θ_i.IsQF) :
    ∃ N_D : ℕ, ∀ L : PointedLocalField, N_D < L.p →
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
      ∀ (x y : Fin k → L.carrier) (e : Fin l_i → L.RV) (s : Fin r_i → L.RV),
        L.HoldsAt₂ θ_i b c (Fin.append x y) (Fin.append e e) →
        L.HoldsAt₂ C.domD b (Fin.append (Fin.append c e) s) x Fin.elim0 := by
  let V₀ := Fin p ⊕ Fin (qFull q l_i r_i)
  let θ_here : LRVpt.Formula (V₀ ⊕ (Fin (k + k) ⊕ Fin 0)) :=
    θ_i.relabel (θRel (Sum.inl ∘ Sum.map id cIdx)
      (fun m => .inr (.inl m)) (fun j => .inl (.inr (eIdx j))))
  let domD_here : LRVpt.Formula (V₀ ⊕ (Fin (k + k) ⊕ Fin 0)) :=
    C.domD.relabel (Sum.map id (Sum.map (Fin.castAdd k) id))
  let Θ : LRVpt.Formula V₀ := allT (θ_here.imp domD_here)
  have hΘ : Downward Θ :=
    (Downward.imp_of_isQF (isQF_relabel hθ _)
      (downward_of_isQF (isQF_relabel C.domD_isQF _))).allT
  obtain ⟨N_D, hN_D⟩ := eventually_of_downward_on (baseFull B) (baseFull_isQF hB) Θ hΘ (by
    intro R v hv _
    rw [holds_allT]
    intro xy hxy
    rw [holds_imp, holds_θRel, holds_relabel]
    intro hθ_xy
    let xVal : Fin k → R.M := fun m => xy (.inl (Fin.castAdd k m))
    let yVF : Fin k → VFType (M := R.M) :=
      fun m => ⟨xy (.inl (Fin.natAdd k m)), hxy.1 (Fin.natAdd k m)⟩
    have hxy_eq : (fun m : Fin (k + k) => xy (.inl m)) =
        Fin.append xVal (fun m => (yVF m).val) := by
      funext m
      refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m <;>
        simp only [Fin.append_left, Fin.append_right, xVal, yVF]
    have hθ_dom : Holds R.ϖ θ_i
        (Sum.elim (bcPart v) (Sum.elim (Fin.append xVal (fun m => (yVF m).val))
          (Fin.append (ePart v) (ePart v)))) := by
      refine Eq.mp (congrArg (Holds R.ϖ θ_i) ?_) hθ_xy
      funext idx
      rcases idx with (u | u) | (m | j)
      · rfl
      · rfl
      · exact congrFun hxy_eq m
      · rfl
    have hdom := (C.domD_iff R.M R.ϖ R.models_ACVFpt v xVal).mpr ⟨yVF, hθ_dom⟩
    refine Eq.mp (congrArg (Holds R.ϖ C.domD) ?_) hdom
    funext idx
    rcases idx with u | (m | c)
    · rfl
    · rfl
    · exact c.elim0)
  refine ⟨N_D, fun L hL b c hBc x y e s hθ_L => ?_⟩
  let c_full := Fin.append (Fin.append c e) s
  have hΘL := hN_D L hL b c_full ((holdsAt_baseFull L B b c e s).mpr hBc)
  have hAll := (PointedLocalField.holds_allT L _ (L.assign b c_full)).mp hΘL
    (Fin.append x y) Fin.elim0
  rw [holds_imp, holds_θRel, holds_relabel] at hAll
  have hθ_L' : Holds L.pt θ_i
      (Sum.elim (Sum.elim (L.assign b c_full) (L.assign (Fin.append x y) Fin.elim0) ∘
          (Sum.inl ∘ Sum.map id cIdx))
        (Sum.elim (Sum.elim (L.assign b c_full) (L.assign (Fin.append x y) Fin.elim0) ∘
            fun m => .inr (.inl m))
          (Fin.append
            (Sum.elim (L.assign b c_full) (L.assign (Fin.append x y) Fin.elim0) ∘
              fun j => .inl (.inr (eIdx j)))
            (Sum.elim (L.assign b c_full) (L.assign (Fin.append x y) Fin.elim0) ∘
              fun j => .inl (.inr (eIdx j)))))) := by
    refine Eq.mp (congrArg (Holds L.pt θ_i) ?_) hθ_L
    funext idx
    rcases idx with u | (m | j)
    · exact (assign_cIdx L b c e s u).symm
    · rfl
    · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
        simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
          PointedLocalField.assign, mixedAssign, Fin.append_left, Fin.append_right] <;>
        exact (assign_eIdx L b c e s j').symm
  have hD := hAll hθ_L'
  refine Eq.mp (congrArg (Holds L.pt C.domD) ?_) hD
  funext idx
  rcases idx with u | (m | d)
  · rfl
  · simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inr,
      PointedLocalField.assign, mixedAssign, Sum.elim_inl, Fin.append_left]
  · exact d.elim0

private theorem eventually_domB_iff (C : PieceCodePack B θ_i g_i α_i σ)
    (hB : B.IsQF) (hθ : θ_i.IsQF) (hα : α_i.IsQF)
    (hBij : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → IsCommutingBij ϖ s θ_i) :
    ∃ N_B : ℕ, ∀ L : PointedLocalField, N_B < L.p →
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
      ∀ (e : Fin l_i → L.RV) (s : Fin r_i → L.RV),
        (∀ x y : Fin k → L.carrier,
          L.HoldsAt₂ α_i b s x Fin.elim0 →
          L.HoldsAt₂ θ_i b c (Fin.append x y) (Fin.append e e) →
          L.HoldsAt₂ C.domB_qe b (Fin.append (Fin.append c e) s) y Fin.elim0) ∧
        (∀ y : Fin k → L.carrier,
          L.HoldsAt₂ C.domB_qe b (Fin.append (Fin.append c e) s) y Fin.elim0 →
          ∃ x : Fin k → L.carrier,
            L.HoldsAt₂ α_i b s x Fin.elim0 ∧
            L.HoldsAt₂ θ_i b c (Fin.append x y) (Fin.append e e)) := by
  let V₀ := Fin p ⊕ Fin (qFull q l_i r_i)
  let V₁ := V₀ ⊕ (Fin k ⊕ Fin 0)
  let α_here : LRVpt.Formula (V₀ ⊕ (Fin (k + k) ⊕ Fin 0)) :=
    α_i.relabel (Sum.map (Sum.map id sIdx) (Sum.map (Fin.castAdd k) id))
  let θ_here : LRVpt.Formula (V₀ ⊕ (Fin (k + k) ⊕ Fin 0)) :=
    θ_i.relabel (θRel (Sum.inl ∘ Sum.map id cIdx)
      (fun m => .inr (.inl m)) (fun j => .inl (.inr (eIdx j))))
  let domB_here : LRVpt.Formula (V₀ ⊕ (Fin (k + k) ⊕ Fin 0)) :=
    C.domB_qe.relabel (Sum.map id (Sum.map (Fin.natAdd k) id))
  let Θ₁ : LRVpt.Formula V₀ := allT ((α_here ⊓ θ_here).imp domB_here)
  let α_x : LRVpt.Formula (V₁ ⊕ (Fin k ⊕ Fin 0)) :=
    α_i.relabel (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.map id sIdx) Sum.inr)
  let θ_xy : LRVpt.Formula (V₁ ⊕ (Fin k ⊕ Fin 0)) :=
    θ_i.relabel (θRel (Sum.inl ∘ Sum.inl ∘ Sum.map id cIdx)
      (Fin.addCases (motive := fun _ => V₁ ⊕ (Fin k ⊕ Fin 0))
        (fun m => .inr (.inl m)) (fun m => .inl (.inr (.inl m))))
      (fun j => .inl (.inl (.inr (eIdx j)))))
  let Θ₂ : LRVpt.Formula V₀ := allT (C.domB_qe.imp (exUniqueT (α_x ⊓ θ_xy)))
  have hΘ₁ : Downward Θ₁ :=
    (Downward.imp_of_isQF ((isQF_relabel hα _).inf (isQF_relabel hθ _))
      (downward_of_isQF (isQF_relabel C.domB_qe_isQF _))).allT
  have hΘ₂ : Downward Θ₂ :=
    (Downward.imp_of_isQF C.domB_qe_isQF
      (downward_exUniqueT ((isQF_relabel hα _).inf (isQF_relabel hθ _)))).allT
  obtain ⟨N_B, hN_B⟩ := eventually_of_downward_on (baseFull B) (baseFull_isQF hB)
    (Θ₁ ⊓ Θ₂) (hΘ₁.inf hΘ₂) (by
      intro R v hv hBv
      have hB_bc : Holds R.ϖ B (bcPart v) := (holds_baseFull R.ϖ B v).mp hBv
      have hbij := hBij R.M R.ϖ R.models_ACVFpt (bcPart v) (isSorted_bcPart hv) hB_bc
      rw [holds_inf]
      refine ⟨?_, ?_⟩
      · rw [holds_allT]
        intro xy hxy
        rw [holds_imp, holds_inf, holds_relabel, holds_θRel, holds_relabel]
        rintro ⟨hα_xy, hθ_xy⟩
        let xVF : Fin k → VFType (M := R.M) :=
          fun m => ⟨xy (.inl (Fin.castAdd k m)), hxy.1 (Fin.castAdd k m)⟩
        let yVal : Fin k → R.M := fun m => xy (.inl (Fin.natAdd k m))
        have hxy_eq : (fun m : Fin (k + k) => xy (.inl m)) =
            Fin.append (fun m => (xVF m).val) yVal := by
          funext m
          refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m <;>
            simp only [Fin.append_left, Fin.append_right, xVF, yVal]
        have hα_dom : Holds R.ϖ α_i
            (Sum.elim (bsPart v) (Sum.elim (fun m => (xVF m).val) Fin.elim0)) := by
          refine Eq.mp (congrArg (Holds R.ϖ α_i) ?_) hα_xy
          funext idx
          rcases idx with (u | u) | (m | c)
          · rfl
          · rfl
          · rfl
          · exact c.elim0
        have hθ_dom : Holds R.ϖ θ_i
            (Sum.elim (bcPart v) (Sum.elim (Fin.append (fun m => (xVF m).val) yVal)
              (Fin.append (ePart v) (ePart v)))) := by
          refine Eq.mp (congrArg (Holds R.ϖ θ_i) ?_) hθ_xy
          funext idx
          rcases idx with (u | u) | (m | j)
          · rfl
          · rfl
          · exact congrFun hxy_eq m
          · rfl
        have hdomB := (C.domB_qe_iff R.M R.ϖ R.models_ACVFpt v yVal).mpr ⟨xVF, hα_dom, hθ_dom⟩
        refine Eq.mp (congrArg (Holds R.ϖ C.domB_qe) ?_) hdomB
        funext idx
        rcases idx with u | (m | c)
        · rfl
        · rfl
        · exact c.elim0
      · rw [holds_allT]
        intro yTuple _
        rw [holds_imp]
        intro hdomB
        have hdomB' : Holds R.ϖ C.domB_qe (Sum.elim v (Sum.elim (yTuple ∘ Sum.inl) Fin.elim0)) := by
          rwa [elim_fin0_eq yTuple]
        obtain ⟨xVF, hx_α, hx_θ⟩ :=
          (C.domB_qe_iff R.M R.ϖ R.models_ACVFpt v (yTuple ∘ Sum.inl)).mp hdomB'
        have hbody (xVec : Fin k ⊕ Fin 0 → R.M) :
            Holds R.ϖ (α_x ⊓ θ_xy) (Sum.elim (Sum.elim v yTuple) xVec) ↔
              Holds R.ϖ α_i (Sum.elim (bsPart v) (Sum.elim (xVec ∘ Sum.inl) Fin.elim0)) ∧
              Holds R.ϖ θ_i (Sum.elim (bcPart v)
                (Sum.elim (Fin.append (xVec ∘ Sum.inl) (yTuple ∘ Sum.inl))
                  (Fin.append (ePart v) (ePart v)))) := by
          rw [holds_inf, holds_relabel, holds_θRel]
          apply and_congr
          · apply iff_of_eq
            apply congrArg (Holds R.ϖ α_i)
            funext idx
            rcases idx with (u | u) | (m | c)
            · rfl
            · rfl
            · rfl
            · exact c.elim0
          · apply iff_of_eq
            apply congrArg (Holds R.ϖ θ_i)
            funext idx
            rcases idx with (u | u) | (m | j)
            · rfl
            · rfl
            · refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m <;>
                simp only [Function.comp_apply, Fin.addCases_left, Fin.addCases_right,
                  Sum.elim_inl, Sum.elim_inr, Fin.append_left, Fin.append_right]
            · rfl
        rw [holds_exUniqueT]
        let w₀ : {w : Fin k ⊕ Fin 0 → R.M // IsSorted w} :=
          ⟨Sum.elim (fun m => (xVF m).val) Fin.elim0,
            ⟨fun m => (xVF m).property, fun c => c.elim0⟩⟩
        refine ⟨w₀, (hbody w₀.val).mpr ⟨hx_α, hx_θ⟩, fun w hw => ?_⟩
        obtain ⟨_, hw_θ⟩ := (hbody w.val).mp hw
        have hx_eq : w.val ∘ Sum.inl = fun m => (xVF m).val :=
          (hbij.2.2 _ _ _ _ _ _ hw_θ hx_θ).1
        apply Subtype.ext
        funext idx
        rcases idx with m | c
        · exact congrFun hx_eq m
        · exact c.elim0)
  refine ⟨N_B, fun L hL b c hBc e s => ?_⟩
  let c_full := Fin.append (Fin.append c e) s
  obtain ⟨hΘ₁L, hΘ₂L⟩ := (holds_inf L.pt _ _ _).mp
    (hN_B L hL b c_full ((holdsAt_baseFull L B b c e s).mpr hBc))
  refine ⟨?_, ?_⟩
  · intro x y hα_L hθ_L
    have hAll := (PointedLocalField.holds_allT L _ (L.assign b c_full)).mp hΘ₁L
      (Fin.append x y) Fin.elim0
    rw [holds_imp, holds_inf, holds_relabel, holds_θRel, holds_relabel] at hAll
    have hα_L' : Holds L.pt α_i
        (Sum.elim (L.assign b c_full) (L.assign (Fin.append x y) Fin.elim0) ∘
          Sum.map (Sum.map id sIdx) (Sum.map (Fin.castAdd k) id)) := by
      refine Eq.mp (congrArg (Holds L.pt α_i) ?_) hα_L
      funext idx
      rcases idx with u | (m | d)
      · exact (assign_sIdx L b c e s u).symm
      · simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inr,
          PointedLocalField.assign, mixedAssign, Sum.elim_inl, Fin.append_left]
      · exact d.elim0
    have hθ_L' : Holds L.pt θ_i
        (Sum.elim (Sum.elim (L.assign b c_full) (L.assign (Fin.append x y) Fin.elim0) ∘
            (Sum.inl ∘ Sum.map id cIdx))
          (Sum.elim (Sum.elim (L.assign b c_full) (L.assign (Fin.append x y) Fin.elim0) ∘
              fun m => .inr (.inl m))
            (Fin.append
              (Sum.elim (L.assign b c_full) (L.assign (Fin.append x y) Fin.elim0) ∘
                fun j => .inl (.inr (eIdx j)))
              (Sum.elim (L.assign b c_full) (L.assign (Fin.append x y) Fin.elim0) ∘
                fun j => .inl (.inr (eIdx j)))))) := by
      refine Eq.mp (congrArg (Holds L.pt θ_i) ?_) hθ_L
      funext idx
      rcases idx with u | (m | j)
      · exact (assign_cIdx L b c e s u).symm
      · rfl
      · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
          simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
            PointedLocalField.assign, mixedAssign, Fin.append_left, Fin.append_right] <;>
          exact (assign_eIdx L b c e s j').symm
    have hB_res := hAll ⟨hα_L', hθ_L'⟩
    refine Eq.mp (congrArg (Holds L.pt C.domB_qe) ?_) hB_res
    funext idx
    rcases idx with u | (m | d)
    · rfl
    · simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inr,
        PointedLocalField.assign, mixedAssign, Sum.elim_inl, Fin.append_right]
    · exact d.elim0
  · intro y hdomB_L
    have hAll := (PointedLocalField.holds_allT L _ (L.assign b c_full)).mp hΘ₂L y Fin.elim0
    rw [holds_imp] at hAll
    obtain ⟨xt, hxt, _⟩ := (PointedLocalField.holds_exUniqueT L _ _).mp (hAll hdomB_L)
    obtain ⟨hα_xt, hθ_xt⟩ := (holds_inf L.pt _ _ _).mp hxt
    rw [holds_relabel] at hα_xt
    rw [holds_θRel] at hθ_xt
    refine ⟨xt.1, ?_, ?_⟩
    · refine Eq.mp (congrArg (Holds L.pt α_i) ?_) hα_xt
      funext idx
      rcases idx with u | (m | d)
      · exact assign_sIdx L b c e s u
      · rfl
      · exact d.elim0
    · refine Eq.mp (congrArg (Holds L.pt θ_i) ?_) hθ_xt
      funext idx
      rcases idx with u | (m | j)
      · exact assign_cIdx L b c e s u
      · refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m <;>
          simp only [Function.comp_apply, Fin.addCases_left, Fin.addCases_right,
            Sum.elim_inl, Sum.elim_inr, Fin.append_left, Fin.append_right,
            PointedLocalField.assign, mixedAssign]
      · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
          simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
            PointedLocalField.assign, mixedAssign, Fin.append_left, Fin.append_right] <;>
          exact assign_eIdx L b c e s j'

private theorem codeB_formL_eq (C : PieceCodePack B θ_i g_i α_i σ)
    (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (e : Fin l_i → L.RV) (s : Fin r_i → L.RV) (y : Fin k → L.carrier) :
    C.codeB.formL L b (Fin.append (Fin.append c e) s) y Fin.elim0 =
      σ.valueL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0)) := by
  let c_full := Fin.append (Fin.append c e) s
  unfold VFCode.formL FormCode.valueL
  refine Finset.sum_congr rfl fun j _ => ?_
  refine presCode_valueL_congr _ _ L _ _ rfl fun u => ?_
  unfold PresCode.HoldsL
  change Holds L.pt ((σ.pres j).graph.relabel _) _ ↔ _
  rw [holds_relabel]
  apply iff_of_eq
  apply congrArg (Holds L.pt (σ.pres j).graph)
  funext idx
  rcases idx with (u_bc | (m | d)) | u_t
  · exact assign_cIdx L b c e s u_bc
  · rfl
  · exact d.elim0
  · rfl

private theorem eventually_forms_agree (C : PieceCodePack B θ_i g_i α_i σ)
    (hB : B.IsQF) (hθ : θ_i.IsQF) (hg : g_i.IsQF) (hσ : σ.IsQF)
    (hBij : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → IsCommutingBij ϖ s θ_i)
    (hPres : ∀ (K : Type) [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → PresentsFibreJacobian ϖ s θ_i g_i) :
    ∃ N_F : ℕ, ∀ L : PointedLocalField, N_F < L.p →
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
      ∀ (x y : Fin k → L.carrier) (e : Fin l_i → L.RV) (s : Fin r_i → L.RV)
        (d : L.carrier), d ≠ 0 →
        L.HoldsAt₂ θ_i b c (Fin.append x y) (Fin.append e e) →
        Holds L.pt g_i
          (Sum.elim (Sum.elim (L.assign b c) (L.assign x e))
            (L.assign (fun _ => d) Fin.elim0)) →
        C.codeA.formL L b (Fin.append (Fin.append c e) s) x Fin.elim0 =
          σ.valueL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0)) +
            ((Section2.ordZ L.carrier d : ℚ) : WithTop ℚ) := by
  let V₀ := Fin p ⊕ Fin (qFull q l_i r_i)
  let W_σ := V₀ ⊕ (Fin (k + k) ⊕ Fin 1)
  let θ_σ : LRVpt.Formula W_σ :=
    θ_i.relabel (θRel (Sum.inl ∘ Sum.map id cIdx)
      (fun m => .inr (.inl m)) (fun j => .inl (.inr (eIdx j))))
  let τ_here (j : Fin σ.r) : LRVpt.Formula W_σ :=
    (C.τ_σH j).relabel (Sum.elim
      (Sum.map id (Sum.elim (fun m => .inl (Fin.castAdd k m)) Fin.elim0))
      (fun u => .inr (.inr u)))
  let σ_here (j : Fin σ.r) : LRVpt.Formula W_σ :=
    (σ.pres j).graph.relabel (Sum.elim
      (Sum.map (Sum.map id cIdx) (Sum.elim (fun m => .inl (Fin.natAdd k m)) Fin.elim0))
      (fun u => .inr (.inr u)))
  let Θ_σH : LRVpt.Formula V₀ :=
    allT (θ_σ.imp (Formula.iInf fun j : Fin σ.r =>
      ((τ_here j).imp (σ_here j)) ⊓ ((σ_here j).imp (τ_here j))))
  let W_J := V₀ ⊕ (Fin ((k + k) + 1) ⊕ Fin 1)
  let θ_J : LRVpt.Formula W_J :=
    θ_i.relabel (θRel (Sum.inl ∘ Sum.map id cIdx)
      (fun m => .inr (.inl (Fin.castAdd 1 m))) (fun j => .inl (.inr (eIdx j))))
  let g_J : LRVpt.Formula W_J :=
    g_i.relabel (Sum.elim
      (Sum.elim (Sum.inl ∘ Sum.map id cIdx)
        (Sum.elim (fun m => .inr (.inl (Fin.castAdd 1 (Fin.castAdd k m))))
          (fun j => .inl (.inr (eIdx j)))))
      (Sum.elim (fun c => .inr (.inl (Fin.natAdd (k + k) c))) Fin.elim0))
  let τ_J : LRVpt.Formula W_J :=
    C.τ_jac.relabel (Sum.elim
      (Sum.map id (Sum.elim (fun m => .inl (Fin.castAdd 1 (Fin.castAdd k m))) Fin.elim0))
      (fun u => .inr (.inr u)))
  let dVar : LRVpt.Term W_J := Term.var (.inr (.inl (Fin.natAdd (k + k) 0)))
  let tVar : LRVpt.Term W_J := Term.var (.inr (.inr 0))
  let eq_J : LRVpt.Formula W_J := tVar.equal (PtTerm.rv dVar)
  let Θ_jac : LRVpt.Formula V₀ :=
    allT ((θ_J ⊓ g_J).imp ((τ_J.imp eq_J) ⊓ (eq_J.imp τ_J)))
  have hΘ_σH : Downward Θ_σH :=
    (Downward.imp_of_isQF (isQF_relabel hθ _)
      (downward_iInf _ fun j =>
        (Downward.imp_of_isQF (isQF_relabel (C.τ_σH_isQF j) _)
          (downward_of_isQF (isQF_relabel (hσ j) _))).inf
        (Downward.imp_of_isQF (isQF_relabel (hσ j) _)
          (downward_of_isQF (isQF_relabel (C.τ_σH_isQF j) _))))).allT
  have heq_J_qf : eq_J.IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF
  have hΘ_jac : Downward Θ_jac :=
    (Downward.imp_of_isQF ((isQF_relabel hθ _).inf (isQF_relabel hg _))
      ((Downward.imp_of_isQF (isQF_relabel C.τ_jac_isQF _) (downward_of_isQF heq_J_qf)).inf
        (Downward.imp_of_isQF heq_J_qf (downward_of_isQF (isQF_relabel C.τ_jac_isQF _))))).allT
  obtain ⟨N_F, hN_F⟩ := eventually_of_downward_on (baseFull B) (baseFull_isQF hB)
    (Θ_σH ⊓ Θ_jac) (hΘ_σH.inf hΘ_jac) (by
      intro R v hv hBv
      have hB_bc : Holds R.ϖ B (bcPart v) := (holds_baseFull R.ϖ B v).mp hBv
      have hbij := hBij R.M R.ϖ R.models_ACVFpt (bcPart v) (isSorted_bcPart hv) hB_bc
      have hpres := hPres R.M R.ϖ R.models_ACVFpt (bcPart v) (isSorted_bcPart hv) hB_bc
      rw [holds_inf]
      refine ⟨?_, ?_⟩
      · rw [holds_allT]
        intro xyt hxyt
        rw [holds_imp, holds_θRel, holds_iInf]
        intro hθ_xyt j
        let xVal : Fin k → R.M := fun m => xyt (.inl (Fin.castAdd k m))
        let yVF : Fin k → VFType (M := R.M) :=
          fun m => ⟨xyt (.inl (Fin.natAdd k m)), hxyt.1 (Fin.natAdd k m)⟩
        let tVal : R.M := xyt (.inr 0)
        have hxy_eq : (fun m : Fin (k + k) => xyt (.inl m)) =
            Fin.append xVal (fun m => (yVF m).val) := by
          funext m
          refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m <;>
            simp only [Fin.append_left, Fin.append_right, xVal, yVF]
        have hθ_dom : Holds R.ϖ θ_i
            (Sum.elim (bcPart v) (Sum.elim (Fin.append xVal (fun m => (yVF m).val))
              (Fin.append (ePart v) (ePart v)))) := by
          refine Eq.mp (congrArg (Holds R.ϖ θ_i) ?_) hθ_xyt
          funext idx
          rcases idx with (u | u) | (m | c)
          · rfl
          · rfl
          · exact congrFun hxy_eq m
          · rfl
        have hτ_rel : Holds R.ϖ (τ_here j) (Sum.elim v xyt) ↔
            Holds R.ϖ (C.τ_σH j)
              (Sum.elim (Sum.elim v (Sum.elim xVal Fin.elim0)) (fun _ => tVal)) := by
          rw [holds_relabel]
          apply iff_of_eq
          apply congrArg (Holds R.ϖ (C.τ_σH j))
          funext idx
          rcases idx with (u | (m | c)) | u
          · rfl
          · rfl
          · exact c.elim0
          · exact congrArg (fun z => xyt (.inr z)) (Subsingleton.elim u 0)
        have hσ_rel : Holds R.ϖ (σ_here j) (Sum.elim v xyt) ↔
            Holds R.ϖ (σ.pres j).graph
              (Sum.elim (Sum.elim (bcPart v) (Sum.elim (fun m => (yVF m).val) Fin.elim0))
                (fun _ => tVal)) := by
          rw [holds_relabel]
          apply iff_of_eq
          apply congrArg (Holds R.ϖ (σ.pres j).graph)
          funext idx
          rcases idx with ((u | u) | (m | c)) | u
          · rfl
          · rfl
          · rfl
          · exact c.elim0
          · exact congrArg (fun z => xyt (.inr z)) (Subsingleton.elim u 0)
        have hiff_amb : Holds R.ϖ (τ_here j) (Sum.elim v xyt) ↔
            Holds R.ϖ (σ_here j) (Sum.elim v xyt) := by
          rw [hτ_rel, hσ_rel, C.τ_σH_iff j R.M R.ϖ R.models_ACVFpt v xVal tVal]
          constructor
          · rintro ⟨y', hy'_θ, hσ'⟩
            have hy_eq : (fun m => (y' m).val) = fun m => (yVF m).val :=
              (hbij.2.1 _ _ _ _ _ _ hy'_θ hθ_dom).1
            rwa [hy_eq] at hσ'
          · intro hσ'
            exact ⟨yVF, hθ_dom, hσ'⟩
        rw [holds_inf, holds_imp, holds_imp]
        exact ⟨hiff_amb.mp, hiff_amb.mpr⟩
      · rw [holds_allT]
        intro xydt hxydt
        rw [holds_imp, holds_inf, holds_θRel, holds_relabel]
        rintro ⟨hθ_xydt, hg_xydt⟩
        let xVF : Fin k → VFType (M := R.M) :=
          fun m => ⟨xydt (.inl (Fin.castAdd 1 (Fin.castAdd k m))),
            hxydt.1 (Fin.castAdd 1 (Fin.castAdd k m))⟩
        let yVal : Fin k → R.M :=
          fun m => xydt (.inl (Fin.castAdd 1 (Fin.natAdd k m)))
        let dVF : VFType (M := R.M) :=
          ⟨xydt (.inl (Fin.natAdd (k + k) 0)), hxydt.1 (Fin.natAdd (k + k) 0)⟩
        let tVal : R.M := xydt (.inr 0)
        have hxy_eq : (fun m : Fin (k + k) => xydt (.inl (Fin.castAdd 1 m))) =
            Fin.append (fun m => (xVF m).val) yVal := by
          funext m
          refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m <;>
            simp only [Fin.append_left, Fin.append_right, xVF, yVal]
        have hθ_dom : Holds R.ϖ θ_i
            (Sum.elim (bcPart v) (Sum.elim (Fin.append (fun m => (xVF m).val) yVal)
              (Fin.append (ePart v) (ePart v)))) := by
          refine Eq.mp (congrArg (Holds R.ϖ θ_i) ?_) hθ_xydt
          funext idx
          rcases idx with (u | u) | (m | j)
          · rfl
          · rfl
          · exact congrFun hxy_eq m
          · rfl
        have hg_dom : Holds R.ϖ g_i
            (Sum.elim (Sum.elim (bcPart v) (Sum.elim (fun m => (xVF m).val) (ePart v)))
              (Sum.elim (fun _ => dVF.val) Fin.elim0)) := by
          refine Eq.mp (congrArg (Holds R.ϖ g_i) ?_) hg_xydt
          funext idx
          rcases idx with ((u | u) | (m | j)) | (c | c)
          · rfl
          · rfl
          · rfl
          · rfl
          · exact congrArg (fun z => xydt (.inl (Fin.natAdd (k + k) z))) (Subsingleton.elim c 0)
          · exact c.elim0
        obtain ⟨d₀, _, hd₀_iff⟩ :=
          unique_presentFibreJac hbij hpres xVF (ePart v) ⟨yVal, hθ_dom⟩
        have hd_eq₀ : dVF = d₀ := (hd₀_iff dVF).mp hg_dom
        have hτ_rel : Holds R.ϖ τ_J (Sum.elim v xydt) ↔
            Holds R.ϖ C.τ_jac
              (Sum.elim (Sum.elim v (Sum.elim (fun m => (xVF m).val) Fin.elim0))
                (fun _ => tVal)) := by
          rw [holds_relabel]
          apply iff_of_eq
          apply congrArg (Holds R.ϖ C.τ_jac)
          funext idx
          rcases idx with (u | (m | c)) | u
          · rfl
          · rfl
          · exact c.elim0
          · exact congrArg (fun z => xydt (.inr z)) (Subsingleton.elim u 0)
        have heq_rel : Holds R.ϖ eq_J (Sum.elim v xydt) ↔ tVal = iRv dVF.val := by
          rw [holds_equal]
          have hrv : (PtTerm.rv dVar).realize (M := Section2.Pointed R.M R.ϖ)
              (Sum.elim v xydt) = iRv dVF.val :=
            Term.realize_functions_apply₁ (L := LRVpt) (M := Section2.Pointed R.M R.ϖ)
              (f := Sum.inl Fn.rvMap) (t := dVar) (v := Sum.elim v xydt)
          change tVal = (PtTerm.rv dVar).realize (M := Section2.Pointed R.M R.ϖ)
            (Sum.elim v xydt) ↔ tVal = iRv dVF.val
          rw [hrv]
        have hiff_amb : Holds R.ϖ τ_J (Sum.elim v xydt) ↔ Holds R.ϖ eq_J (Sum.elim v xydt) := by
          rw [hτ_rel, heq_rel,
            C.τ_jac_iff R.M R.ϖ R.models_ACVFpt v (fun m => (xVF m).val) tVal]
          constructor
          · rintro ⟨d', hd'_g, ht⟩
            have hd'_eq : d' = dVF := ((hd₀_iff d').mp hd'_g).trans hd_eq₀.symm
            rwa [hd'_eq] at ht
          · intro ht
            exact ⟨dVF, hg_dom, ht⟩
        rw [holds_inf, holds_imp, holds_imp]
        exact ⟨hiff_amb.mp, hiff_amb.mpr⟩)
  refine ⟨N_F, fun L hL b c hBc x y e s d hd_ne hθ_L hg_L => ?_⟩
  let c_full := Fin.append (Fin.append c e) s
  obtain ⟨hΘ_σHL, hΘ_jacL⟩ := (holds_inf L.pt _ _ _).mp
    (hN_F L hL b c_full ((holdsAt_baseFull L B b c e s).mpr hBc))
  unfold VFCode.formL FormCode.valueL
  change (∑ j : Fin (σ.r + 1),
      (C.codeA.form.pres j).valueL L (C.codeA.assignL L b c_full x Fin.elim0)) =
    (∑ j : Fin σ.r,
      (σ.pres j).valueL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0))) +
      ((Section2.ordZ L.carrier d : ℚ) : WithTop ℚ)
  rw [Fin.sum_univ_add, Fin.sum_univ_one]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hn_j : (C.codeA.form.pres (Fin.castAdd 1 j)).n = (σ.pres j).n := by
      dsimp only [PieceCodePack.codeA, PieceCodePack.formA]
      rw [Fin.append_left]
    refine presCode_valueL_congr _ _ L _ _ hn_j fun u => ?_
    have hAll := (PointedLocalField.holds_allT L _ (L.assign b c_full)).mp hΘ_σHL
      (Fin.append x y) (fun _ : Fin 1 => some u)
    rw [holds_imp, holds_θRel, holds_iInf] at hAll
    let a_σ : W_σ → L.K :=
      Sum.elim (L.assign b c_full) (L.assign (Fin.append x y) (fun _ : Fin 1 => some u))
    have hθ_L' : Holds L.pt θ_i
        (Sum.elim (a_σ ∘ (Sum.inl ∘ Sum.map id cIdx))
          (Sum.elim (a_σ ∘ fun m => .inr (.inl m))
            (Fin.append
              (a_σ ∘ fun j' => .inl (.inr (eIdx j')))
              (a_σ ∘ fun j' => .inl (.inr (eIdx j')))))) := by
      refine Eq.mp (congrArg (Holds L.pt θ_i) ?_) hθ_L
      funext idx
      rcases idx with u_bc | (m | j')
      · exact (assign_cIdx L b c e s u_bc).symm
      · rfl
      · refine Fin.addCases (fun j'' => ?_) (fun j'' => ?_) j' <;>
          simp only [Function.comp_apply, Sum.elim_inr,
            PointedLocalField.assign, mixedAssign, Fin.append_left, Fin.append_right] <;>
          exact (assign_eIdx L b c e s j'').symm
    obtain ⟨h1, h2⟩ := (holds_inf L.pt _ _ _).mp (hAll hθ_L' j)
    rw [holds_imp] at h1 h2
    have hτ_u : Holds L.pt (τ_here j)
        (Sum.elim (L.assign b c_full) (L.assign (Fin.append x y) (fun _ => some u))) ↔
        (C.codeA.form.pres (Fin.castAdd 1 j)).HoldsL L
          (C.codeA.assignL L b c_full x Fin.elim0) u := by
      unfold PresCode.HoldsL
      have hpres_eq : (C.codeA.form.pres (Fin.castAdd 1 j)).graph = C.τ_σH j := by
        dsimp only [PieceCodePack.codeA, PieceCodePack.formA]
        rw [Fin.append_left]
      rw [hpres_eq, holds_relabel]
      apply iff_of_eq
      apply congrArg (Holds L.pt (C.τ_σH j))
      funext idx
      rcases idx with (u_v | (m | c0)) | u_t
      · rfl
      · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Sum.map_inr,
          PointedLocalField.assign, mixedAssign, VFCode.assignL, Fin.append_left]
      · exact c0.elim0
      · rfl
    have hσ_u : Holds L.pt (σ_here j)
        (Sum.elim (L.assign b c_full) (L.assign (Fin.append x y) (fun _ => some u))) ↔
        (σ.pres j).HoldsL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0)) u := by
      unfold PresCode.HoldsL
      rw [holds_relabel]
      apply iff_of_eq
      apply congrArg (Holds L.pt (σ.pres j).graph)
      funext idx
      rcases idx with (u_bc | (m | c0)) | u_t
      · exact assign_cIdx L b c e s u_bc
      · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Sum.map_inr,
          PointedLocalField.assign, mixedAssign, Fin.append_right]
      · exact c0.elim0
      · rfl
    exact ⟨fun h => hσ_u.mp (h1 (hτ_u.mpr h)), fun h => hτ_u.mp (h2 (hσ_u.mpr h))⟩
  · let u_d : RVLUnit L.carrier :=
      QuotientGroup.mk (s := RVCalc.principalUnits (vL L.carrier)) (Units.mk0 d hd_ne)
    have hrv_d : rvL L.carrier d = some u_d := RVCalc.rv_of_ne hd_ne
    have hu_iff (u : RVLUnit L.carrier) :
        (C.codeA.form.pres (Fin.natAdd σ.r 0)).HoldsL L
          (C.codeA.assignL L b c_full x Fin.elim0) u ↔ u = u_d := by
      have hAll := (PointedLocalField.holds_allT L _ (L.assign b c_full)).mp hΘ_jacL
        (Fin.append (Fin.append x y) (fun _ : Fin 1 => d)) (fun _ : Fin 1 => some u)
      rw [holds_imp, holds_inf, holds_θRel, holds_relabel] at hAll
      let a_J : W_J → L.K :=
        Sum.elim (L.assign b c_full)
          (L.assign (Fin.append (Fin.append x y) (fun _ : Fin 1 => d)) (fun _ : Fin 1 => some u))
      have hθ_L' : Holds L.pt θ_i
          (Sum.elim (a_J ∘ (Sum.inl ∘ Sum.map id cIdx))
            (Sum.elim (a_J ∘ fun m => .inr (.inl (Fin.castAdd 1 m)))
              (Fin.append
                (a_J ∘ fun j' => .inl (.inr (eIdx j')))
                (a_J ∘ fun j' => .inl (.inr (eIdx j')))))) := by
        refine Eq.mp (congrArg (Holds L.pt θ_i) ?_) hθ_L
        funext idx
        rcases idx with u_bc | (m | j')
        · exact (assign_cIdx L b c e s u_bc).symm
        · simp only [a_J, Function.comp_apply, Sum.elim_inr, PointedLocalField.assign,
            mixedAssign, Sum.elim_inl, Fin.append_left]
        · refine Fin.addCases (fun j'' => ?_) (fun j'' => ?_) j' <;>
            simp only [Function.comp_apply, Sum.elim_inr,
              PointedLocalField.assign, mixedAssign, Fin.append_left, Fin.append_right] <;>
            exact (assign_eIdx L b c e s j'').symm
      have hg_L' : Holds L.pt g_i
          (a_J ∘
            Sum.elim
              (Sum.elim (Sum.inl ∘ Sum.map id cIdx)
                (Sum.elim (fun m => .inr (.inl (Fin.castAdd 1 (Fin.castAdd k m))))
                  (fun j' => .inl (.inr (eIdx j')))))
              (Sum.elim (fun c0 => .inr (.inl (Fin.natAdd (k + k) c0))) Fin.elim0)) := by
        refine Eq.mp (congrArg (Holds L.pt g_i) ?_) hg_L
        funext idx
        rcases idx with (u_bc | (m | j')) | (c0 | c0)
        · exact (assign_cIdx L b c e s u_bc).symm
        · simp only [a_J, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
            PointedLocalField.assign, mixedAssign, Fin.append_left]
        · exact (assign_eIdx L b c e s j').symm
        · simp only [a_J, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
            PointedLocalField.assign, mixedAssign, Fin.append_right]
        · exact c0.elim0
      obtain ⟨h1, h2⟩ := (holds_inf L.pt _ _ _).mp (hAll ⟨hθ_L', hg_L'⟩)
      rw [holds_imp] at h1 h2
      have hτ_u : Holds L.pt τ_J
          (Sum.elim (L.assign b c_full)
            (L.assign (Fin.append (Fin.append x y) (fun _ => d)) (fun _ => some u))) ↔
          (C.codeA.form.pres (Fin.natAdd σ.r 0)).HoldsL L
            (C.codeA.assignL L b c_full x Fin.elim0) u := by
        unfold PresCode.HoldsL
        have hpres_eq : (C.codeA.form.pres (Fin.natAdd σ.r 0)).graph = C.τ_jac := by
          dsimp only [PieceCodePack.codeA, PieceCodePack.formA]
          rw [Fin.append_right]
        rw [hpres_eq, holds_relabel]
        apply iff_of_eq
        apply congrArg (Holds L.pt C.τ_jac)
        funext idx
        rcases idx with (u_v | (m | c0)) | u_t
        · rfl
        · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Sum.map_inr,
            PointedLocalField.assign, mixedAssign, VFCode.assignL, Fin.append_left]
        · exact c0.elim0
        · rfl
      have heq_u : Holds L.pt eq_J
          (Sum.elim (L.assign b c_full)
            (L.assign (Fin.append (Fin.append x y) (fun _ => d)) (fun _ => some u))) ↔
          u = u_d := by
        rw [holds_equal]
        let aL : W_J → L.K :=
          Sum.elim (L.assign b c_full)
            (L.assign (Fin.append (Fin.append x y) (fun _ => d)) (fun _ => some u))
        have hrv : (PtTerm.rv dVar).realize (M := Section2.Pointed L.K L.pt) aL =
            iRv (M := L.K) (Sum.inl d) := by
          have hd_real : dVar.realize (M := Section2.Pointed L.K L.pt) aL = Sum.inl d := by
            simp only [dVar, Term.realize_var, aL, Sum.elim_inr, PointedLocalField.assign,
              mixedAssign, Sum.elim_inl, Fin.append_right]
          exact (Term.realize_functions_apply₁ (L := LRVpt) (M := Section2.Pointed L.K L.pt)
            (f := Sum.inl Fn.rvMap) (t := dVar) (v := aL)).trans (congrArg iRv hd_real)
        change (Sum.inr (some u) : L.K) =
          (PtTerm.rv dVar).realize (M := Section2.Pointed L.K L.pt) aL ↔ u = u_d
        rw [hrv, ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) d,
          RVCalc.rv_of_ne hd_ne, Sum.inr.injEq, Option.some.injEq]
        rfl
      exact ⟨fun h => heq_u.mp (h1 (hτ_u.mpr h)), fun h => hτ_u.mp (h2 (heq_u.mpr h))⟩
    have hexU : ∃! u : RVLUnit L.carrier,
        (C.codeA.form.pres (Fin.natAdd σ.r 0)).HoldsL L
          (C.codeA.assignL L b c_full x Fin.elim0) u :=
      ⟨u_d, (hu_iff u_d).mpr rfl, fun u => (hu_iff u).mp⟩
    have hn_last : (C.codeA.form.pres (Fin.natAdd σ.r 0)).n = 1 := by
      dsimp only [PieceCodePack.codeA, PieceCodePack.formA]
      rw [Fin.append_right]
    rw [PresCode.valueL, dite_eq_left hexU, (hu_iff _).mp hexU.choose_spec.1,
      hn_last, vrvZ_rv hd_ne hrv_d, Nat.cast_one, div_one]

end PieceCodePack

end PieceLocal

/-! ## Part 4: Countable partition and summation for Theorem 3.6 (3) -/

private theorem countableRV (L : PointedLocalField) : Countable L.RV := by
  let f (u : RVLUnit L.carrier) := rvL L.carrier ⁻¹' {some u}
  have hdisj : Pairwise fun u w => Disjoint (f u) (f w) := by
    intro u w hne
    refine Set.disjoint_left.2 fun x hx hy => hne (Option.some.inj ?_)
    exact (show rvL L.carrier x = some u from hx).symm.trans hy
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := haar L.carrier)
    (fun u => measurableSet_rvL_fibre L.carrier (some u)) hdisj
  have hq : (Section2.q L.carrier : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
  have hpos (u : RVLUnit L.carrier) : 0 < haar L.carrier (f u) := by
    change 0 < haar L.carrier (rvL L.carrier ⁻¹' {some u})
    rw [haar_rvL_fibre]
    exact ENNReal.zpow_pos hq (ENNReal.natCast_ne_top _) _
  let _ : Countable (RVLUnit L.carrier) :=
    Set.countable_univ_iff.mp ((Set.eq_univ_of_forall hpos) ▸ hc)
  exact inferInstanceAs (Countable (Option (RVLUnit L.carrier)))

private theorem assign_append_eq (L : PointedLocalField) {n n' m m' : ℕ}
    (x : Fin n → L.carrier) (y : Fin n' → L.carrier)
    (z : Fin m → L.RV) (z' : Fin m' → L.RV) :
    L.assign (Fin.append x y) (Fin.append z z') =
      Sum.elim (Fin.append (fun i => (Sum.inl (x i) : L.K)) (fun i => Sum.inl (y i)))
        (Fin.append (L.rvAssign z) (L.rvAssign z')) := by
  funext idx
  rcases idx with i | j
  · refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
      simp only [PointedLocalField.assign, mixedAssign, Sum.elim_inl,
        Fin.append_left, Fin.append_right]
  · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
      simp only [PointedLocalField.assign, mixedAssign, PointedLocalField.rvAssign, Sum.elim_inr,
        Fin.append_left, Fin.append_right]

end Thm36Three

open Thm36Three in
/-- **Theorem 3.6 (3)**, family form. -/
theorem thm36_3 : Thm36_3 := by
  intro p q k B hB χX χY χF N r l ξ ε θ hData
  obtain ⟨hθ_qf, hθ_bij, hDataL⟩ := hData
  constructor
  · choose g hg_qf hg_pres using fun i => exists_fibreJacobian_presentation (θ i)
    exact ⟨g, hg_qf, fun K _ _ ϖ hK s hs hBs i =>
      hg_pres i K ϖ hK s (hθ_bij K ϖ hK s hs hBs i)⟩
  · intro g hg_qf hg_pres σ hσ_qf hσ_tot
    let B_ext (i : Fin r) : LRVpt.Formula (Fin p ⊕ Fin (q + l i)) :=
      B.relabel (Sum.map id (Fin.castAdd (l i)))
    let χ_piece (i : Fin r) :
        LRVpt.Formula ((Fin p ⊕ Fin (q + l i)) ⊕ (Fin k ⊕ Fin 0)) :=
      (ξ i).relabel (Sum.map (Sum.map id (Fin.castAdd (l i))) id) ⊓
        (ε i).relabel (Sum.elim
          (Sum.inl ∘ Sum.map id (Fin.castAdd (l i)))
          (Sum.elim (fun m => .inr (.inl m)) (fun j => .inl (.inr (Fin.natAdd q j)))))
    have hB_ext_holds (i : Fin r) (L : PointedLocalField)
        (b : Fin p → L.carrier) (c : Fin q → L.RV) (e : Fin (l i) → L.RV) :
        L.HoldsAt (B_ext i) b (Fin.append c e) ↔ L.HoldsAt B b c := by
      unfold PointedLocalField.HoldsAt
      rw [holds_relabel]
      apply iff_of_eq
      apply congrArg (Holds L.pt B)
      funext idx
      rcases idx with u | j
      · rfl
      · simp only [Function.comp_apply, Sum.map_inr, PointedLocalField.assign, mixedAssign,
          Sum.elim_inr, Fin.append_left]
    have hχ_piece_holds (i : Fin r) (L : PointedLocalField)
        (b : Fin p → L.carrier) (c : Fin q → L.RV) (e : Fin (l i) → L.RV)
        (x : Fin k → L.carrier) :
        L.HoldsAt₂ (χ_piece i) b (Fin.append c e) x Fin.elim0 ↔
          L.HoldsAt₂ (ξ i) b c x Fin.elim0 ∧ L.HoldsAt₂ (ε i) b c x e := by
      unfold PointedLocalField.HoldsAt₂
      rw [holds_inf, holds_relabel, holds_relabel]
      apply and_congr
      · apply iff_of_eq
        apply congrArg (Holds L.pt (ξ i))
        funext idx
        rcases idx with (u | j) | (m | c0)
        · rfl
        · simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl,
            PointedLocalField.assign, mixedAssign, Sum.elim_inr, Fin.append_left]
        · rfl
        · exact c0.elim0
      · apply iff_of_eq
        apply congrArg (Holds L.pt (ε i))
        funext idx
        rcases idx with (u | j) | (m | j)
        · rfl
        · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inl,
            PointedLocalField.assign, mixedAssign, Sum.elim_inr, Fin.append_left]
        · rfl
        · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
            PointedLocalField.assign, mixedAssign, Fin.append_right]
    choose N₁ r_i P_i ψ_i α_i h_thm1 using fun i =>
      (thm36_1_of_normalForm normalFormVFQF) (B_ext i) (isQF_relabel hB _) (χ_piece i)
    have hα_qf (i : Fin r) : (α_i i).IsQF := (h_thm1 i).2.1
    have hα_poly (i : Fin r) := (h_thm1 i).2.2.2.1
    have h_part (i : Fin r) := (h_thm1 i).2.2.2.2
    let C (i : Fin r) : PieceCodePack B (θ i) (g i) (α_i i) σ :=
      (exists_pieceCodePack B (θ i) (g i) (α_i i) σ).some
    choose N_g hN_g using fun i =>
      eventually_g_functional B hB (θ i) (hθ_qf i) (g i) (hg_qf i)
        (fun K _ ϖ hK s hs hBs => hθ_bij K ϖ hK s hs hBs i)
        (fun K _ _ ϖ hK s hs hBs => hg_pres K ϖ hK s hs hBs i)
    choose N_cov hN_cov using fun i =>
      (C i).piece_cov_integral hB (hα_qf i) hσ_qf
        (fun K _ ϖ hK s hs hBs => hθ_bij K ϖ hK s hs hBs i)
        (fun K _ _ ϖ hK s hs hBs => hg_pres K ϖ hK s hs hBs i)
        hσ_tot
    choose N_D hN_D using fun i => (C i).eventually_domD_bwd hB (hθ_qf i)
    choose N_B hN_B using fun i =>
      (C i).eventually_domB_iff hB (hθ_qf i) (hα_qf i)
        (fun K _ ϖ hK s hs hBs => hθ_bij K ϖ hK s hs hBs i)
    choose N_F hN_F using fun i =>
      (C i).eventually_forms_agree hB (hθ_qf i) (hg_qf i) hσ_qf
        (fun K _ ϖ hK s hs hBs => hθ_bij K ϖ hK s hs hBs i)
        (fun K _ _ ϖ hK s hs hBs => hg_pres K ϖ hK s hs hBs i)
    obtain ⟨N_σ, hN_σ⟩ := eventually_sigma_finite B hB σ hσ_qf hσ_tot
    let N_per (i : Fin r) : ℕ :=
      max (N₁ i) (max (N_g i) (max (N_cov i) (max (N_D i) (max (N_B i) (N_F i)))))
    let Nσ : ℕ := max (max N N_σ) (Finset.univ.sup N_per)
    refine ⟨Nσ, fun L hL b c hBc F hFBij => ?_⟩
    have hLN : N < L.p := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hL)
    have hL_σ : N_σ < L.p := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hL)
    have hL_per (i : Fin r) : N_per i < L.p :=
      (Finset.le_sup (f := N_per) (Finset.mem_univ i)).trans_lt
        ((le_max_right _ _).trans_lt hL)
    have hL₁ (i : Fin r) : N₁ i < L.p := (le_max_left _ _).trans_lt (hL_per i)
    have hL_g (i : Fin r) : N_g i < L.p :=
      (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt (hL_per i))
    have hL_cov (i : Fin r) : N_cov i < L.p :=
      (le_max_left _ _).trans_lt
        ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hL_per i)))
    have hL_D (i : Fin r) : N_D i < L.p :=
      (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt
        ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hL_per i))))
    have hL_B (i : Fin r) : N_B i < L.p :=
      (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt
        ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hL_per i)))))
    have hL_F (i : Fin r) : N_F i < L.p :=
      (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt
        ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hL_per i)))))
    obtain ⟨hBijL, hDataF⟩ := hDataL L hLN b c hBc
    obtain ⟨hξ_sub, hξ_uniq, hε_uniq, hθ_graph⟩ := hDataF F hFBij
    -- Evaluate `jacobianL` at any `x` with `ξ_i(x)` and `ε_i(x, e)`.
    have hjac_eq (i : Fin r) (e : Fin (l i) → L.RV) (x : Fin k → L.carrier)
        (hξ : L.HoldsAt₂ (ξ i) b c x Fin.elim0) (hε : L.HoldsAt₂ (ε i) b c x e) :
        ∃ d : L.carrier, d ≠ 0 ∧
          Holds L.pt (g i)
            (Sum.elim (Sum.elim (L.assign b c) (L.assign x e))
              (L.assign (fun _ => d) Fin.elim0)) ∧
          jacobianL L ξ ε g b c x = ((Section2.ordZ L.carrier d : ℚ) : WithTop ℚ) := by
      have hθ_x := (hθ_graph i x e hξ hε).2
      obtain ⟨d, hd_ne, hd_iff⟩ := hN_g i L (hL_g i) b c hBc x (F x) e hθ_x
      refine ⟨d, hd_ne, (hd_iff d).mpr rfl, ?_⟩
      have hi : ∃! i', L.HoldsAt₂ (ξ i') b c x Fin.elim0 := hξ_uniq x (hξ_sub i x hξ)
      rw [jacobianL, dite_eq_left hi]
      obtain rfl : i = hi.choose := hi.choose_spec.2 i hξ
      have hz : ∃! z : Fin (l hi.choose) → L.RV, L.HoldsAt₂ (ε hi.choose) b c x z :=
        hε_uniq hi.choose x hξ
      rw [dite_eq_left hz]
      obtain rfl : e = hz.choose := hz.choose_spec.2 e hε
      have hd : ∃! d' : L.carrier, Holds L.pt (g hi.choose)
          (Sum.elim (Sum.elim (L.assign b c) (L.assign x hz.choose))
            (L.assign (fun _ => d') Fin.elim0)) :=
        ⟨d, (hd_iff d).mpr rfl, fun d' hd' => (hd_iff d').mp hd'⟩
      rw [dite_eq_left hd]
      have hd_eq : hd.choose = d := (hd_iff hd.choose).mp hd.choose_spec.1
      rw [hd_eq, ite_eq_right hd_ne]
    refine ⟨hN_σ L hL_σ b c hBc, ?_, ?_⟩
    · intro x hxX
      have hi := hξ_uniq x hxX
      have hz := hε_uniq hi.choose x hi.choose_spec.1
      obtain ⟨d, _, _, hJ_eq⟩ := hjac_eq hi.choose hz.choose x hi.choose_spec.1 hz.choose_spec.1
      rw [hJ_eq]
      exact WithTop.coe_ne_top
    · let _ : Countable L.RV := countableRV L
      let RawIdx := Σ i : Fin r, (Fin (l i) → L.RV) × (Fin (r_i i) → L.RV)
      let Idx :=
        {w : RawIdx //
          Holds L.pt (ψ_i w.1)
            (Sum.elim (L.rvAssign (Fin.append c w.2.1)) (L.rvAssign w.2.2))}
      let E (w : Idx) : Set (Fin k → L.carrier) :=
        {x | L.HoldsAt₂ (α_i w.val.1) b w.val.2.2 x Fin.elim0}
      have hEw_piece (w : Idx) (x : Fin k → L.carrier) (hx : x ∈ E w) :
          L.HoldsAt₂ (ξ w.val.1) b c x Fin.elim0 ∧
            L.HoldsAt₂ (ε w.val.1) b c x w.val.2.1 := by
        have hs_eq : (fun m => rvL L.carrier (polyEval L.point (Fin.append b x) (P_i w.val.1 m))) =
            w.val.2.2 := funext ((hα_poly w.val.1 L b w.val.2.2 x).mp hx)
        have hψ_x : Holds L.pt (ψ_i w.val.1)
            (Sum.elim (L.rvAssign (Fin.append c w.val.2.1))
              (L.rvAssign (fun m =>
                rvL L.carrier (polyEval L.point (Fin.append b x) (P_i w.val.1 m))))) := by
          rw [hs_eq]
          exact w.property
        have hχ_x := ((h_part w.val.1 L (hL₁ w.val.1) b (Fin.append c w.val.2.1)
          ((hB_ext_holds w.val.1 L b c w.val.2.1).mpr hBc)).1 x).mpr hψ_x
        exact (hχ_piece_holds w.val.1 L b c w.val.2.1 x).mp hχ_x
      have hE_sub (w : Idx) : E w ⊆ {x | L.HoldsAt₂ χX b c x Fin.elim0} :=
        fun x hx => hξ_sub w.val.1 x (hEw_piece w x hx).1
      have hU_X : (⋃ w : Idx, E w) = {x | L.HoldsAt₂ χX b c x Fin.elim0} := by
        ext x
        rw [Set.mem_iUnion]
        constructor
        · rintro ⟨w, hx⟩
          exact hE_sub w hx
        · intro hxX
          have hi := hξ_uniq x hxX
          let i := hi.choose
          have hξ_x : L.HoldsAt₂ (ξ i) b c x Fin.elim0 := hi.choose_spec.1
          have hz := hε_uniq i x hξ_x
          let e := hz.choose
          have hε_x : L.HoldsAt₂ (ε i) b c x e := hz.choose_spec.1
          let s : Fin (r_i i) → L.RV :=
            fun m => rvL L.carrier (polyEval L.point (Fin.append b x) (P_i i m))
          have hχ_x : L.HoldsAt₂ (χ_piece i) b (Fin.append c e) x Fin.elim0 :=
            (hχ_piece_holds i L b c e x).mpr ⟨hξ_x, hε_x⟩
          have hψ_s : Holds L.pt (ψ_i i)
              (Sum.elim (L.rvAssign (Fin.append c e)) (L.rvAssign s)) :=
            ((h_part i L (hL₁ i) b (Fin.append c e)
              ((hB_ext_holds i L b c e).mpr hBc)).1 x).mp hχ_x
          exact ⟨⟨⟨i, (e, s)⟩, hψ_s⟩, (hα_poly i L b s x).mpr fun _ => rfl⟩
      have hE_disj : Pairwise fun w₁ w₂ : Idx => Disjoint (E w₁) (E w₂) := by
        intro w₁ w₂ hne
        refine Set.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
        rcases w₁ with ⟨⟨i₁, e₁, s₁⟩, hψ₁⟩
        rcases w₂ with ⟨⟨i₂, e₂, s₂⟩, hψ₂⟩
        obtain ⟨hξ₁, hε₁⟩ := hEw_piece ⟨⟨i₁, e₁, s₁⟩, hψ₁⟩ x hx₁
        obtain ⟨hξ₂, hε₂⟩ := hEw_piece ⟨⟨i₂, e₂, s₂⟩, hψ₂⟩ x hx₂
        have hxX : L.HoldsAt₂ χX b c x Fin.elim0 := hξ_sub i₁ x hξ₁
        have hi_uniq := hξ_uniq x hxX
        obtain rfl : i₁ = i₂ := (hi_uniq.choose_spec.2 i₁ hξ₁).trans
          (hi_uniq.choose_spec.2 i₂ hξ₂).symm
        have he_uniq := hε_uniq i₁ x hξ₁
        obtain rfl : e₁ = e₂ := (he_uniq.choose_spec.2 e₁ hε₁).trans
          (he_uniq.choose_spec.2 e₂ hε₂).symm
        have hs₁ := (hα_poly i₁ L b s₁ x).mp hx₁
        have hs₂ := (hα_poly i₁ L b s₂ x).mp hx₂
        obtain rfl : s₁ = s₂ := funext fun m => (hs₁ m).symm.trans (hs₂ m)
        rfl
      have hE_eq (w : Idx) :
          E w = (C w.val.1).codeA.fibreL L b
            (Fin.append (Fin.append c w.val.2.1) w.val.2.2) Fin.elim0 := by
        let i := w.val.1
        let e := w.val.2.1
        let s := w.val.2.2
        let c_full := Fin.append (Fin.append c e) s
        ext x
        change L.HoldsAt₂ (α_i i) b s x Fin.elim0 ↔
          Holds L.pt (C i).domA (Sum.elim (L.assign b c_full) (L.assign x Fin.elim0))
        rw [(C i).holds_domA L.pt (L.assign b c_full) (L.assign x Fin.elim0)]
        have hB_eq : Holds L.pt B (bcPart (L.assign b c_full)) ↔ L.HoldsAt B b c := by
          rw [bcPart_assignL]
          rfl
        have hα_eq : Holds L.pt (α_i i)
            (Sum.elim (bsPart (L.assign b c_full)) (L.assign x Fin.elim0)) ↔
            L.HoldsAt₂ (α_i i) b s x Fin.elim0 := by
          have hbs : bsPart (L.assign b c_full) = L.assign b s := by
            funext u
            rcases u with u' | u'
            · rfl
            · simp only [bsPart, sPart, sIdx, Function.comp_apply, Sum.elim_inr,
                PointedLocalField.assign, mixedAssign, c_full, Fin.append_right]
          rw [hbs]
          rfl
        rw [hB_eq, hα_eq]
        constructor
        · intro hx
          obtain ⟨hξ_x, hε_x⟩ := hEw_piece w x hx
          have hθ_x := (hθ_graph i x e hξ_x hε_x).2
          exact ⟨hBc, hx, hN_D i L (hL_D i) b c hBc x (F x) e s hθ_x⟩
        · exact fun h => h.2.1
      have hFE_eq (w : Idx) :
          F '' E w = (C w.val.1).codeB.fibreL L b
            (Fin.append (Fin.append c w.val.2.1) w.val.2.2) Fin.elim0 := by
        let i := w.val.1
        let e := w.val.2.1
        let s := w.val.2.2
        let c_full := Fin.append (Fin.append c e) s
        ext y
        change y ∈ F '' E w ↔
          Holds L.pt (C i).domB (Sum.elim (L.assign b c_full) (L.assign y Fin.elim0))
        rw [(C i).holds_domB L.pt (L.assign b c_full) (L.assign y Fin.elim0), bcPart_assignL]
        obtain ⟨hB_fwd, hB_bwd⟩ := hN_B i L (hL_B i) b c hBc e s
        constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨hξ_x, hε_x⟩ := hEw_piece w x hx
          have hθ_x := (hθ_graph i x e hξ_x hε_x).2
          exact ⟨hBc, hB_fwd x (F x) hx hθ_x⟩
        · rintro ⟨_, hdomB_y⟩
          obtain ⟨x, hx_α, hx_θ⟩ := hB_bwd y hdomB_y
          obtain ⟨hξ_x, hε_x⟩ := hEw_piece w x hx_α
          have hθ_Fx := (hθ_graph i x e hξ_x hε_x).2
          have h1 : Holds L.pt (θ i)
              (Sum.elim (L.assign b c)
                (Sum.elim
                  (Fin.append (fun m => (Sum.inl (x m) : L.K)) (fun m => Sum.inl (F x m)))
                  (Fin.append (L.rvAssign e) (L.rvAssign e)))) := by
            rwa [← assign_append_eq]
          have h2 : Holds L.pt (θ i)
              (Sum.elim (L.assign b c)
                (Sum.elim
                  (Fin.append (fun m => (Sum.inl (x m) : L.K)) (fun m => Sum.inl (y m)))
                  (Fin.append (L.rvAssign e) (L.rvAssign e)))) := by
            rwa [← assign_append_eq]
          have hy_eq : F x = y := by
            have h_eq := ((hBijL i).2.1 _ _ _ _ _ _ h1 h2).1
            exact funext fun m => Sum.inl.inj (congrFun h_eq m)
          exact ⟨x, hx_α, hy_eq⟩
      have hE_meas (w : Idx) : MeasurableSet (E w) :=
        Section4.borel L (α_i w.val.1) (hα_qf w.val.1) b w.val.2.2 Fin.elim0
      have hFE_meas (w : Idx) : MeasurableSet (F '' E w) := by
        rw [hFE_eq w]
        exact Section4.borel L (C w.val.1).domB ((C w.val.1).codeB_isQF hB hσ_qf).1 b
          (Fin.append (Fin.append c w.val.2.1) w.val.2.2) Fin.elim0
      have hU_Y : (⋃ w : Idx, F '' E w) = {y | L.HoldsAt₂ χY b c y Fin.elim0} := by
        rw [← Set.image_iUnion, hU_X, hFBij.2.image_eq]
      have hFE_disj : Pairwise fun w₁ w₂ : Idx => Disjoint (F '' E w₁) (F '' E w₂) := by
        intro w₁ w₂ hne
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hFx⟩
        have hx_eq : x₂ = x₁ := hFBij.2.injOn (hE_sub w₂ hx₂) (hE_sub w₁ hx₁) hFx
        rw [hx_eq] at hx₂
        exact Set.disjoint_left.mp (hE_disj hne) hx₁ hx₂
      have hpiece_int (w : Idx) :
          ∫⁻ y in F '' E w,
              qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0)))
                ∂(haarPi L.carrier k) =
            ∫⁻ x in E w,
              qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign b c) (L.assign (F x) Fin.elim0)) +
                jacobianL L ξ ε g b c x) ∂(haarPi L.carrier k) := by
        let i := w.val.1
        let e := w.val.2.1
        let s := w.val.2.2
        let c_full := Fin.append (Fin.append c e) s
        calc
          ∫⁻ y in F '' E w,
              qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0)))
                ∂(haarPi L.carrier k)
            = ∫⁻ y in (C i).codeB.fibreL L b c_full Fin.elim0,
                qpowQ L.carrier ((C i).codeB.formL L b c_full y Fin.elim0)
                  ∂(haarPi L.carrier k) := by
              have hmB : MeasurableSet ((C i).codeB.fibreL L b c_full Fin.elim0) :=
                hFE_eq w ▸ hFE_meas w
              rw [hFE_eq w]
              refine setLIntegral_congr_fun hmB fun y _ => ?_
              rw [(C i).codeB_formL_eq L b c e s y]
          _ = ∫⁻ x in (C i).codeA.fibreL L b c_full Fin.elim0,
                qpowQ L.carrier ((C i).codeA.formL L b c_full x Fin.elim0)
                  ∂(haarPi L.carrier k) :=
              hN_cov i L (hL_cov i) b c_full ((holdsAt_baseFull L B b c e s).mpr hBc)
          _ = ∫⁻ x in E w,
                qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign b c) (L.assign (F x) Fin.elim0)) +
                  jacobianL L ξ ε g b c x) ∂(haarPi L.carrier k) := by
              rw [← hE_eq w]
              refine setLIntegral_congr_fun (hE_meas w) fun x hx => ?_
              obtain ⟨hξ_x, hε_x⟩ := hEw_piece w x hx
              have hθ_x := (hθ_graph i x e hξ_x hε_x).2
              obtain ⟨d, hd_ne, hg_d, hJ_d⟩ := hjac_eq i e x hξ_x hε_x
              rw [hN_F i L (hL_F i) b c hBc x (F x) e s d hd_ne hθ_x hg_d, hJ_d]
      calc
        ∫⁻ y in {y : Fin k → L.carrier | L.HoldsAt₂ χY b c y Fin.elim0},
            qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0)))
              ∂(haarPi L.carrier k)
          = ∫⁻ y in ⋃ w : Idx, F '' E w,
              qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0)))
                ∂(haarPi L.carrier k) := by rw [← hU_Y]
        _ = ∑' w : Idx, ∫⁻ y in F '' E w,
              qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0)))
                ∂(haarPi L.carrier k) := lintegral_iUnion hFE_meas hFE_disj _
        _ = ∑' w : Idx, ∫⁻ x in E w,
              qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign b c) (L.assign (F x) Fin.elim0)) +
                jacobianL L ξ ε g b c x) ∂(haarPi L.carrier k) :=
            tsum_congr hpiece_int
        _ = ∫⁻ x in ⋃ w : Idx, E w,
              qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign b c) (L.assign (F x) Fin.elim0)) +
                jacobianL L ξ ε g b c x) ∂(haarPi L.carrier k) :=
            (lintegral_iUnion hE_meas hE_disj _).symm
        _ = ∫⁻ x in {x : Fin k → L.carrier | L.HoldsAt₂ χX b c x Fin.elim0},
              qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign b c) (L.assign (F x) Fin.elim0)) +
                jacobianL L ξ ε g b c x) ∂(haarPi L.carrier k) := by rw [hU_X]

end SpecializingHK.PaperII.Section3
