import SpecializingHK.PaperIII.Section6.Uniform61Aux1
import SpecializingHK.PaperIII.Section3.AfterProp37

/-!
# Auxiliary constructions for `Uniform61`: closure of uniform families and characters over `𝕊_{E,ϖ}`

This module provides the `KCCFamily` constructions needed for Remark 6.1 (1) on §3.4 and
Proposition 3.7 over a number-field base `𝕊_{E,ϖ} = dcl(ϑ, ϖ)`, keeping the root `ϑ` in the
first parameter slot:

* **Regular distributions**: `maxPtCodeE`, `maxPtKCCFamilyE`, `pieceFamKCCFamilyE`, and their
  representation theorems (`maxPtKCCFamilyE_representsAt`, `pieceFamKCCFamilyE_representsAt`),
  sending a `2`-parameter uniform family for `h` to a `3`-parameter uniform family for `h.dist`;
* **Fourier transforms of distributions**: `invSelectCodeE`, `invSelectKCCFamilyE`,
  `fourierVolCodeE`, `fourierDistKCCFamilyE`, and `fourierDistKCCFamilyE_representsAt`,
  sending a `3`-parameter uniform family for `𝔇` to a `3`-parameter uniform family for
  `fourierDist 𝔇`;
* **Characters `exp_b` restricted to boxes**: `expFamilyE`, `exists_expCodeE`, and
  `expPieceE_representsAt`, showing that `expAlmostInt (fourierSetting hc S) b hb` is uniform
  over `𝕊_{E,ϖ}` whenever `b : Fin n → VF(𝕊_{E,ϖ})`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open scoped BigOperators
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 (VF RV RVInfinity Gamma vfValue finiteValue)
open DiamondIntegral.Section3 (GammaGroundContext GammaGroundMeasuredVFData)
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondProduct DiamondIntegral.Section6.DiamondGrothendieck
open DiamondIntegral.Section7 DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section6

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperII.Section5.CertificateCodes
open SpecializingHK.PaperIII.Section3

/-! ### Part 1: Regular distribution closure (`maxPtKCCFamilyE`, `pieceFamKCCFamilyE`) -/

section DistClosureE

private def maxPtCondE {β : Type} (cVar eVar : β) : LRVpt.Formula β :=
  PtTerm.le (PtTerm.rv (Term.var eVar)) (PtTerm.rv (Term.var cVar))

/-- Pull back a `2`-parameter code `code(ϑ, E)` to a `3`-parameter code on `(ϑ, c, e)` by
evaluating at `E = maxPt c e`. -/
def maxPtCodeE {K : ℕ} (code : VFCode 2 0 K) : VFCode 3 0 K :=
  let codeC : VFCode 3 0 K :=
    relabelParams code (Sum.elim ![Sum.inl (0 : Fin 3), Sum.inl 1] Fin.elim0)
  let codeE : VFCode 3 0 K :=
    relabelParams code (Sum.elim ![Sum.inl (0 : Fin 3), Sum.inl 2] Fin.elim0)
  let condDom := maxPtCondE (β := (Fin 3 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin code.m))
    (Sum.inl (Sum.inl 1)) (Sum.inl (Sum.inl 2))
  let condGraph := maxPtCondE (β := ((Fin 3 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin code.m)) ⊕ Fin 1)
    (Sum.inl (Sum.inl (Sum.inl 1))) (Sum.inl (Sum.inl (Sum.inl 2)))
  { m := code.m
    dom := (condDom ⊓ codeE.dom) ⊔ (∼condDom ⊓ codeC.dom)
    form :=
      { r := code.form.r
        pres := fun j =>
          { n := (code.form.pres j).n
            pos := (code.form.pres j).pos
            graph := (condGraph ⊓ (codeE.form.pres j).graph) ⊔
              (∼condGraph ⊓ (codeC.form.pres j).graph) } } }

theorem maxPtCodeE_isQF {K : ℕ} {code : VFCode 2 0 K} (h : code.IsQF) :
    (maxPtCodeE code).IsQF := by
  have hC := relabelParams_qf h
    (Sum.elim ![Sum.inl (0 : Fin 3), Sum.inl 1] (Fin.elim0 : Fin 0 → Fin 3 ⊕ Fin 0))
  have hE := relabelParams_qf h
    (Sum.elim ![Sum.inl (0 : Fin 3), Sum.inl 2] (Fin.elim0 : Fin 0 → Fin 3 ⊕ Fin 0))
  have hcD : (maxPtCondE (β := (Fin 3 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin code.m))
      (Sum.inl (Sum.inl 1)) (Sum.inl (Sum.inl 2))).IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF
  have hcG : (maxPtCondE (β := ((Fin 3 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin code.m)) ⊕ Fin 1)
      (Sum.inl (Sum.inl (Sum.inl 1))) (Sum.inl (Sum.inl (Sum.inl 2)))).IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF
  refine ⟨(hcD.inf hE.1).sup (hcD.not.inf hC.1), fun j => ?_⟩
  exact (hcG.inf (hE.2 j)).sup (hcG.not.inf (hC.2 j))

/-- Pull back `H : KCCFamily 2 n` along `(ϑ, c, e) ↦ (ϑ, maxPt c e)`. -/
def maxPtKCCFamilyE {n : ℕ} (H : KCCFamily 2 n) : KCCFamily 3 n where
  r := H.r
  k := H.k
  ε := H.ε
  hε := H.hε
  code i := maxPtCodeE (H.code i)
  qf i := maxPtCodeE_isQF (H.qf i)

/-- Turn a `3`-parameter family for `h.regPiece c e` on `(ϑ, c, e)` into a `3`-parameter family
for `pieceFam hc0 he (h.regPiece c e) = h.dist.fam c e`. -/
def pieceFamKCCFamilyE {n : ℕ} (H : KCCFamily 3 n) : KCCFamily 3 n :=
  ClosureAux.restrictBoxKCCFamily (2 : Fin 3)
    (ClosureAux.convKCCFamily H (ClosureAux.indBallZeroKCCFamily (1 : Fin 3) n))

private theorem relabelParams_realizesIn_selectE {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (C : GammaGroundContext M) {K : ℕ} (idx : Fin 3) (z : Fin 3 → VF M)
    (code : VFCode 2 0 K)
    {W : GammaGroundMeasuredVFData hc C.base K}
    (h : code.RealizesIn hc C.base ϖ (vfAssign ![z 0, z idx]) W) :
    (relabelParams code (Sum.elim ![Sum.inl (0 : Fin 3), Sum.inl idx] Fin.elim0)).RealizesIn
      hc C.base ϖ (vfAssign z) W := by
  apply SchwartzFamiliesAux.relabelParams_realizesIn' hc ϖ C
    (Sum.elim ![Sum.inl (0 : Fin 3), Sum.inl idx] Fin.elim0)
  have hcomp : vfAssign z ∘ Sum.elim ![Sum.inl (0 : Fin 3), Sum.inl idx] Fin.elim0 =
      vfAssign ![z 0, z idx] := by
    funext u
    rcases u with j | j
    · fin_cases j <;> rfl
    · exact j.elim0
  rwa [hcomp]

theorem maxPtKCCFamilyE_representsAt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ θ : M) (hθ : iVF θ) (S : PaperBase M) {n : ℕ}
    (h : AlmostInt (fourierSetting hc S) n) (H : KCCFamily 2 n)
    (hH : ∀ (e : VF M) (he : e ≠ 0),
      H.RepresentsAt hc ϖ ![⟨θ, hθ⟩, e] (sbox (fourierSetting hc S) e) (h.piece e he))
    (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0) :
    (maxPtKCCFamilyE H).RepresentsAt hc ϖ ![⟨θ, hθ⟩, c, e]
      (sce (fourierSetting hc S) c e) (h.regPiece c e hc0 he) := by
  let S₀ := fourierSetting hc S
  let Tce := sce S₀ c e
  let E := maxPt c e
  let θv : VF M := ⟨θ, hθ⟩
  have hE0 : E ≠ 0 := maxPt_ne_zero hc0 he
  have hETce : E.val ∈ (Tce.C.base : Set M) :=
    maxPt_mem (c_mem_sce S₀ c e) (e_mem_sce S₀ c e)
  have hsbox : ((sbox S₀ E).C.base : Set M) ⊆ (Tce.C.base : Set M) :=
    sbox_le (base_subset_ext0 S₀ (pt2 c e)) hETce
  obtain ⟨X, F, hF, hrep, hreal⟩ := hH E hE0
  refine ⟨fun i => Bounded.extObj hsbox (X i), irepBc hsbox F, ?_, ?_, ?_⟩
  · change Submodule.Quotient.mk (irepBc hsbox F) = h.regPiece c e hc0 he
    rw [← ifnBc_mk hsbox F, hF]
    rfl
  · change funBc (sbox S₀ E) Tce hsbox F.1 = _
    rw [hrep, SchwartzFamiliesAux.funBc_signedRep]
    rfl
  · intro i C hC
    dsimp only [maxPtKCCFamilyE]
    rw [Bounded.extObj_comp]
    by_cases hle : Valued.v c ≤ Valued.v e
    · have hEeq : E = e := ite_eq_left hle
      have hrealE := relabelParams_realizesIn_selectE hc ϖ C (2 : Fin 3) ![θv, c, e] (H.code i)
        (by
          have hval : (![θv, c, e] (2 : Fin 3)) = e := rfl
          simpa only [Matrix.cons_val_zero, hval, hEeq] using hreal i C (hsbox.trans hC))
      refine ⟨hrealE.arity, fun x t => ?_, fun w => ?_⟩
      · refine (hrealE.dom x t).trans ?_
        have hcond : Holds ϖ (maxPtCondE (Sum.inl (Sum.inl (1 : Fin 3))) (Sum.inl (Sum.inl 2)))
            (Sum.elim (vfAssign ![θv, c, e]) (Sum.elim (fun l => (x l).val) (fun l => (t l).val))) := by
          unfold maxPtCondE
          change (PtTerm.le _ _).Realize (M := Pointed M ϖ) _
          rw [SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV',
            Term.realize_var, Term.realize_var]
          exact (modelValued_compatible c e).mpr hle
        change _ ↔ Formula.Realize ((_ ⊓ _) ⊔ (∼_ ⊓ _)) _
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_not]
        exact ⟨fun hh => Or.inl ⟨hcond, hh⟩, fun hh => hh.elim And.right (fun h2 => (h2.1 hcond).elim)⟩
      · obtain ⟨γ, hγ, hw⟩ := hrealE.form w
        refine ⟨γ, fun j => ?_, hw⟩
        obtain ⟨u, hu, hγj⟩ := hγ j
        refine ⟨u, fun t' ht' => ?_, hγj⟩
        have hcond : Holds ϖ (maxPtCondE (Sum.inl (Sum.inl (Sum.inl (1 : Fin 3))))
            (Sum.inl (Sum.inl (Sum.inl 2))))
            (Sum.elim (Sum.elim (vfAssign ![θv, c, e])
              (Sum.elim (fun l => (w.val.1 l).val)
                (fun l => (w.val.2 (Fin.cast hrealE.arity.symm l)).val)))
              (fun _ : Fin 1 => t')) := by
          unfold maxPtCondE
          change (PtTerm.le _ _).Realize (M := Pointed M ϖ) _
          rw [SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV',
            Term.realize_var, Term.realize_var]
          exact (modelValued_compatible c e).mpr hle
        change Formula.Realize ((_ ⊓ _) ⊔ (∼_ ⊓ _)) _ ↔ _
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_not]
        exact (Iff.intro
          (fun hh => hh.elim And.right (fun h2 => (h2.1 hcond).elim))
          (fun hh => Or.inl ⟨hcond, hh⟩)).trans (hu t' ht')
    · have hEeq : E = c := ite_eq_right hle
      have hrealC := relabelParams_realizesIn_selectE hc ϖ C (1 : Fin 3) ![θv, c, e] (H.code i)
        (by simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, hEeq] using
          hreal i C (hsbox.trans hC))
      refine ⟨hrealC.arity, fun x t => ?_, fun w => ?_⟩
      · refine (hrealC.dom x t).trans ?_
        have hcond : ¬ Holds ϖ (maxPtCondE (Sum.inl (Sum.inl (1 : Fin 3))) (Sum.inl (Sum.inl 2)))
            (Sum.elim (vfAssign ![θv, c, e]) (Sum.elim (fun l => (x l).val) (fun l => (t l).val))) := by
          unfold maxPtCondE
          change ¬ (PtTerm.le _ _).Realize (M := Pointed M ϖ) _
          rw [SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV',
            Term.realize_var, Term.realize_var]
          exact mt (modelValued_compatible c e).mp hle
        change _ ↔ Formula.Realize ((_ ⊓ _) ⊔ (∼_ ⊓ _)) _
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_not]
        exact ⟨fun hh => Or.inr ⟨hcond, hh⟩, fun hh => hh.elim (fun h1 => (hcond h1.1).elim) And.right⟩
      · obtain ⟨γ, hγ, hw⟩ := hrealC.form w
        refine ⟨γ, fun j => ?_, hw⟩
        obtain ⟨u, hu, hγj⟩ := hγ j
        refine ⟨u, fun t' ht' => ?_, hγj⟩
        have hcond : ¬ Holds ϖ (maxPtCondE (Sum.inl (Sum.inl (Sum.inl (1 : Fin 3))))
            (Sum.inl (Sum.inl (Sum.inl 2))))
            (Sum.elim (Sum.elim (vfAssign ![θv, c, e])
              (Sum.elim (fun l => (w.val.1 l).val)
                (fun l => (w.val.2 (Fin.cast hrealC.arity.symm l)).val)))
              (fun _ : Fin 1 => t')) := by
          unfold maxPtCondE
          change ¬ (PtTerm.le _ _).Realize (M := Pointed M ϖ) _
          rw [SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV',
            Term.realize_var, Term.realize_var]
          exact mt (modelValued_compatible c e).mp hle
        change Formula.Realize ((_ ⊓ _) ⊔ (∼_ ⊓ _)) _ ↔ _
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_not]
        exact (Iff.intro
          (fun hh => hh.elim (fun h1 => (hcond h1.1).elim) And.right)
          (fun hh => Or.inr ⟨hcond, hh⟩)).trans (hu t' ht')

theorem pieceFamKCCFamilyE_representsAt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ θ : M) (hθ : iVF θ) (S : PaperBase M) {n : ℕ} (H : KCCFamily 3 n)
    (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0)
    (f : IFn (sce (fourierSetting hc S) c e) n)
    (hH : H.RepresentsAt hc ϖ ![⟨θ, hθ⟩, c, e] (sce (fourierSetting hc S) c e) f) :
    (pieceFamKCCFamilyE H).RepresentsAt hc ϖ ![⟨θ, hθ⟩, c, e]
      (sce (fourierSetting hc S) c e) (pieceFam hc0 he f) := by
  let S₀ := fourierSetting hc S
  let Tce := sce S₀ c e
  let z : Fin 3 → VF M := ![⟨θ, hθ⟩, c, e]
  have hcT : (z (1 : Fin 3)).val ∈ (Tce.C.base : Set M) := c_mem_sce S₀ c e
  have heT : (z (2 : Fin 3)).val ∈ (Tce.C.base : Set M) := e_mem_sce S₀ c e
  have hball := ClosureAux.indBallZeroKCCFamily_representsAt (n := n) hc ϖ S (1 : Fin 3) z Tce rfl hc0 hcT
  have hconv := ClosureAux.convKCCFamily_representsAt hc ϖ S H
    (ClosureAux.indBallZeroKCCFamily (1 : Fin 3) n) z Tce rfl f _ hH hball
  exact ClosureAux.restrictBoxKCCFamily_representsAt hc ϖ (2 : Fin 3) _ z Tce _ he heT hconv

end DistClosureE

/-! ### Part 2: Fourier transform closure (`invSelectKCCFamilyE`, `fourierDistKCCFamilyE`) -/

section FourierDistClosureE

private def frInvCondE {α : Type} (cVar eVar : α) : LRVpt.Formula (α ⊕ (Fin 2 ⊕ Fin 0)) :=
  let cT : LRVpt.Term (α ⊕ (Fin 2 ⊕ Fin 0)) := Term.var (Sum.inl cVar)
  let eT : LRVpt.Term (α ⊕ (Fin 2 ⊕ Fin 0)) := Term.var (Sum.inl eVar)
  let rT : LRVpt.Term (α ⊕ (Fin 2 ⊕ Fin 0)) := Term.var (Sum.inr (Sum.inl 0))
  let ET : LRVpt.Term (α ⊕ (Fin 2 ⊕ Fin 0)) := Term.var (Sum.inr (Sum.inl 1))
  let leEC : LRVpt.Formula (α ⊕ (Fin 2 ⊕ Fin 0)) := PtTerm.le (PtTerm.rv cT) (PtTerm.rv eT)
  (UniformAux.vfMulT cT ET).equal UniformAux.vfOneT ⊓
    ((leEC ⊓ (UniformAux.vfMulT cT rT).equal UniformAux.vfOneT) ⊔
      (∼leEC ⊓ (UniformAux.vfMulT eT rT).equal UniformAux.vfOneT))

private def qeFrInvE {α : Type} (cVar eVar : α)
    (swapParams : α → α ⊕ (Fin 2 ⊕ Fin 0)) (φ : LRVpt.Formula α) : LRVpt.Formula α :=
  ClosureAux.qeLRVpt (exT (frInvCondE cVar eVar ⊓ φ.relabel swapParams))

private theorem qeFrInvE_isQF {α : Type} (cVar eVar : α)
    (swapParams : α → α ⊕ (Fin 2 ⊕ Fin 0)) (φ : LRVpt.Formula α) :
    (qeFrInvE cVar eVar swapParams φ).IsQF :=
  ClosureAux.qeLRVpt_isQF _

private theorem holds_frInvCondE_iff {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (g : α → M) (cVar eVar : α) (c e : VF M)
    (hc0 : c ≠ 0) (he : e ≠ 0) (hgc : g cVar = c.val) (hge : g eVar = e.val)
    (x : Fin 2 ⊕ Fin 0 → M) (hx : IsSorted x) :
    Holds ϖ (frInvCondE cVar eVar) (Sum.elim g x) ↔ x = vfAssign ![fr c e, c⁻¹] := by
  let FM := ambientField (K := M)
  let r' : VF M := ⟨x (Sum.inl 0), hx.1 0⟩
  let E' : VF M := ⟨x (Sum.inl 1), hx.1 1⟩
  have hxeq : x = vfAssign ![r', E'] := by
    funext u
    rcases u with i | i
    · fin_cases i <;> rfl
    · exact i.elim0
  let s : α ⊕ (Fin 2 ⊕ Fin 0) → M := Sum.elim g x
  have hmulE : Holds ϖ ((UniformAux.vfMulT (Term.var (Sum.inl cVar))
      (Term.var (Sum.inr (Sum.inl 1)))).equal UniformAux.vfOneT) s ↔ E' = c⁻¹ := by
    rw [Holds, Formula.realize_equal]
    rw [UniformAux.realize_vfMulT FM.pack ϖ s (fun a b => (FM.mul a b).symm)
          (show (Term.var (Sum.inl cVar) : LRVpt.Term _).realize (M := Pointed M ϖ) s = FM.pack c
            from hgc)
          (show (Term.var (Sum.inr (Sum.inl 1)) : LRVpt.Term _).realize (M := Pointed M ϖ) s =
            FM.pack E' from rfl),
        UniformAux.realize_vfOneT FM.pack ϖ s FM.one.symm]
    change (c * E').val = (1 : VF M).val ↔ E' = c⁻¹
    rw [Subtype.ext_iff.symm]
    exact ⟨fun h => by rw [← mul_one c⁻¹, ← h, inv_mul_cancel_left₀ hc0],
      fun h => by rw [h, mul_inv_cancel₀ hc0]⟩
  have hmulCr : Holds ϖ ((UniformAux.vfMulT (Term.var (Sum.inl cVar))
      (Term.var (Sum.inr (Sum.inl 0)))).equal UniformAux.vfOneT) s ↔ r' = c⁻¹ := by
    rw [Holds, Formula.realize_equal]
    rw [UniformAux.realize_vfMulT FM.pack ϖ s (fun a b => (FM.mul a b).symm)
          (show (Term.var (Sum.inl cVar) : LRVpt.Term _).realize (M := Pointed M ϖ) s = FM.pack c
            from hgc)
          (show (Term.var (Sum.inr (Sum.inl 0)) : LRVpt.Term _).realize (M := Pointed M ϖ) s =
            FM.pack r' from rfl),
        UniformAux.realize_vfOneT FM.pack ϖ s FM.one.symm]
    change (c * r').val = (1 : VF M).val ↔ r' = c⁻¹
    rw [Subtype.ext_iff.symm]
    exact ⟨fun h => by rw [← mul_one c⁻¹, ← h, inv_mul_cancel_left₀ hc0],
      fun h => by rw [h, mul_inv_cancel₀ hc0]⟩
  have hmulEr : Holds ϖ ((UniformAux.vfMulT (Term.var (Sum.inl eVar))
      (Term.var (Sum.inr (Sum.inl 0)))).equal UniformAux.vfOneT) s ↔ r' = e⁻¹ := by
    rw [Holds, Formula.realize_equal]
    rw [UniformAux.realize_vfMulT FM.pack ϖ s (fun a b => (FM.mul a b).symm)
          (show (Term.var (Sum.inl eVar) : LRVpt.Term _).realize (M := Pointed M ϖ) s = FM.pack e
            from hge)
          (show (Term.var (Sum.inr (Sum.inl 0)) : LRVpt.Term _).realize (M := Pointed M ϖ) s =
            FM.pack r' from rfl),
        UniformAux.realize_vfOneT FM.pack ϖ s FM.one.symm]
    change (e * r').val = (1 : VF M).val ↔ r' = e⁻¹
    rw [Subtype.ext_iff.symm]
    exact ⟨fun h => by rw [← mul_one e⁻¹, ← h, inv_mul_cancel_left₀ he],
      fun h => by rw [h, mul_inv_cancel₀ he]⟩
  have hleEC : Holds ϖ (PtTerm.le (PtTerm.rv (Term.var (Sum.inl cVar)))
      (PtTerm.rv (Term.var (Sum.inl eVar)))) s ↔ Valued.v c⁻¹ ≤ Valued.v e⁻¹ := by
    change (PtTerm.le _ _).Realize (M := Pointed M ϖ) s ↔ _
    rw [SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV',
      Term.realize_var, Term.realize_var]
    change iLe (iRv (g cVar)) (iRv (g eVar)) ↔ _
    rw [hgc, hge]
    refine (modelValued_compatible e c).trans ⟨fun h => v_inv_le_inv he h, fun h => ?_⟩
    have h' := v_inv_le_inv (inv_ne_zero hc0) h
    simpa only [inv_inv] using h'
  unfold frInvCondE
  change Formula.Realize (M := Pointed M ϖ) (_ ⊓ ((_ ⊓ _) ⊔ (∼_ ⊓ _))) s ↔ _
  simp only [Formula.realize_inf, Formula.realize_sup, Formula.realize_not]
  change (Holds ϖ _ s ∧ ((Holds ϖ _ s ∧ Holds ϖ _ s) ∨ (¬ Holds ϖ _ s ∧ Holds ϖ _ s))) ↔ _
  rw [hmulE, hmulCr, hmulEr, hleEC]
  have hr_iff : ((Valued.v c⁻¹ ≤ Valued.v e⁻¹ ∧ r' = c⁻¹) ∨
      (¬ Valued.v c⁻¹ ≤ Valued.v e⁻¹ ∧ r' = e⁻¹)) ↔ r' = fr c e := by
    unfold fr minPt
    by_cases hle : Valued.v c⁻¹ ≤ Valued.v e⁻¹
    · rw [ite_eq_left hle]
      exact ⟨fun h => h.elim And.right (fun h2 => (h2.1 hle).elim), fun h => Or.inl ⟨hle, h⟩⟩
    · rw [ite_eq_right hle]
      exact ⟨fun h => h.elim (fun h1 => (hle h1.1).elim) And.right, fun h => Or.inr ⟨hle, h⟩⟩
  rw [hr_iff]
  constructor
  · rintro ⟨hE, hr⟩
    rw [hxeq, hr, hE]
  · intro hx'
    have hr : r' = fr c e := Subtype.ext (congrFun (hxeq.symm.trans hx') (Sum.inl 0))
    have hE : E' = c⁻¹ := Subtype.ext (congrFun (hxeq.symm.trans hx') (Sum.inl 1))
    exact ⟨hE, hr⟩

private theorem holds_qeFrInvE {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (cVar eVar : α) (swapParams : α → α ⊕ (Fin 2 ⊕ Fin 0))
    (φ : LRVpt.Formula α) (g : α → M) (c e : VF M)
    (hc0 : c ≠ 0) (he : e ≠ 0) (hgc : g cVar = c.val) (hge : g eVar = e.val) :
    Holds ϖ (qeFrInvE cVar eVar swapParams φ) g ↔
      Holds ϖ φ (Sum.elim g (vfAssign ![fr c e, c⁻¹]) ∘ swapParams) := by
  unfold qeFrInvE
  rw [ClosureAux.holds_qeLRVpt hc ϖ, holds_exT]
  constructor
  · rintro ⟨x, hx, hbody⟩
    have hbody' : Holds ϖ (frInvCondE cVar eVar) (Sum.elim g x) ∧
        Holds ϖ (φ.relabel swapParams) (Sum.elim g x) := Formula.realize_inf.mp hbody
    have hxeq := (holds_frInvCondE_iff ϖ g cVar eVar c e hc0 he hgc hge x hx).mp hbody'.1
    subst hxeq
    exact (AffineAux.holds_relabel (pt := ϖ) φ swapParams _).mp hbody'.2
  · intro hφ
    have hsort : IsSorted (vfAssign ![fr c e, c⁻¹]) :=
      ⟨fun i => (![fr c e, c⁻¹] i).property, fun j => j.elim0⟩
    refine ⟨vfAssign ![fr c e, c⁻¹], hsort, ?_⟩
    exact Formula.realize_inf.mpr
      ⟨(holds_frInvCondE_iff ϖ g cVar eVar c e hc0 he hgc hge _ hsort).mpr rfl,
       (AffineAux.holds_relabel (pt := ϖ) φ swapParams _).mpr hφ⟩

private def swapDomParamsE (K m : ℕ) :
    (Fin 3 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin m) →
      ((Fin 3 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin m)) ⊕ (Fin 2 ⊕ Fin 0) :=
  Sum.elim
    (Sum.elim
      ![Sum.inl (Sum.inl (Sum.inl 0)), Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1)]
      Fin.elim0)
    (fun u => Sum.inl (Sum.inr u))

private def swapGraphParamsE (K m : ℕ) :
    ((Fin 3 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin m)) ⊕ Fin 1 →
      (((Fin 3 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin m)) ⊕ Fin 1) ⊕ (Fin 2 ⊕ Fin 0) :=
  Sum.elim
    (Sum.elim
      (Sum.elim
        ![Sum.inl (Sum.inl (Sum.inl (Sum.inl 0))), Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1)]
        Fin.elim0)
      (fun u => Sum.inl (Sum.inl (Sum.inr u))))
    (fun j => Sum.inl (Sum.inr j))

/-- Pull back a `3`-parameter code `code(ϑ, r, E)` to `(ϑ, c, e)` along
`(ϑ, c, e) ↦ (ϑ, fr c e, c⁻¹)` via quantifier elimination in `LRVpt`. -/
def invSelectCodeE {K : ℕ} (code : VFCode 3 0 K) : VFCode 3 0 K where
  m := code.m
  dom := qeFrInvE (Sum.inl (Sum.inl 1)) (Sum.inl (Sum.inl 2)) (swapDomParamsE K code.m) code.dom
  form :=
    { r := code.form.r
      pres := fun j =>
        { n := (code.form.pres j).n
          pos := (code.form.pres j).pos
          graph := qeFrInvE (Sum.inl (Sum.inl (Sum.inl 1))) (Sum.inl (Sum.inl (Sum.inl 2)))
            (swapGraphParamsE K code.m) (code.form.pres j).graph } }

theorem invSelectCodeE_isQF {K : ℕ} (code : VFCode 3 0 K) : (invSelectCodeE code).IsQF :=
  ⟨qeFrInvE_isQF _ _ _ _, fun _ => qeFrInvE_isQF _ _ _ _⟩

def invSelectKCCFamilyE {n : ℕ} (H : KCCFamily 3 n) : KCCFamily 3 n where
  r := H.r
  k := H.k
  ε := H.ε
  hε := H.hε
  code i := invSelectCodeE (H.code i)
  qf i := invSelectCodeE_isQF (H.code i)

theorem invSelectKCCFamilyE_representsAt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ θ : M) (hθ : iVF θ) (S : PaperBase M) {n : ℕ}
    (D : Dist (fourierSetting hc S) n) (H : KCCFamily 3 n)
    (hH : ∀ (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0),
      H.RepresentsAt hc ϖ ![⟨θ, hθ⟩, c, e] (sce (fourierSetting hc S) c e) (D.fam c e hc0 he))
    (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0) :
    let S₀ := fourierSetting hc S
    (invSelectKCCFamilyE H).RepresentsAt hc ϖ ![⟨θ, hθ⟩, c, e] (sce S₀ c e)
      (ifnBc (sce_le (base_subset_ext0 S₀ (pt2 c e))
        (fr_mem (c_mem_sce S₀ c e) (e_mem_sce S₀ c e))
        (base_inv (c_mem_sce S₀ c e)))
        (D.fam (fr c e) c⁻¹ (fr_ne_zero hc0 he) (inv_ne_zero hc0))) := by
  let S₀ := fourierSetting hc S
  let Tce := sce S₀ c e
  let r₀ := fr c e
  let E₀ := c⁻¹
  let θv : VF M := ⟨θ, hθ⟩
  have hr₀ : r₀ ≠ 0 := fr_ne_zero hc0 he
  have hE₀ : E₀ ≠ 0 := inv_ne_zero hc0
  have hsub : ((sce S₀ r₀ E₀).C.base : Set M) ⊆ (Tce.C.base : Set M) :=
    sce_le (base_subset_ext0 S₀ (pt2 c e))
      (fr_mem (c_mem_sce S₀ c e) (e_mem_sce S₀ c e))
      (base_inv (c_mem_sce S₀ c e))
  obtain ⟨X, F, hF, hrep, hreal⟩ := hH r₀ E₀ hr₀ hE₀
  refine ⟨fun i => Bounded.extObj hsub (X i), irepBc hsub F, ?_, ?_, ?_⟩
  · rw [← ifnBc_mk hsub F, hF]
  · change funBc (sce S₀ r₀ E₀) Tce hsub F.1 = _
    rw [hrep, SchwartzFamiliesAux.funBc_signedRep]
    rfl
  · intro i C hC
    dsimp only [invSelectKCCFamilyE]
    rw [Bounded.extObj_comp]
    have hi := hreal i C (hsub.trans hC)
    refine ⟨hi.arity, fun x t => ?_, fun w => ?_⟩
    · refine (hi.dom x t).trans ?_
      have hswap : Sum.elim (Sum.elim (vfAssign ![θv, c, e])
          (Sum.elim (fun l => (x l).val) (fun l => (t l).val))) (vfAssign ![r₀, E₀]) ∘
            swapDomParamsE ((1 + n) + H.k i) (H.code i).m =
          Sum.elim (vfAssign ![θv, r₀, E₀])
            (Sum.elim (fun l => (x l).val) (fun l => (t l).val)) := by
        funext u
        rcases u with (j | j) | u
        · fin_cases j <;> rfl
        · exact j.elim0
        · rfl
      exact ((holds_qeFrInvE hc ϖ _ _ _ (H.code i).dom _ c e hc0 he rfl rfl).trans
        (iff_of_eq (congrArg (Holds ϖ (H.code i).dom) hswap))).symm
    · obtain ⟨γ, hγ, hw⟩ := hi.form w
      refine ⟨γ, fun j => ?_, hw⟩
      obtain ⟨u, hu, hγj⟩ := hγ j
      refine ⟨u, fun t' ht' => ?_, hγj⟩
      have hswap : Sum.elim (Sum.elim (Sum.elim (vfAssign ![θv, c, e])
          (Sum.elim (fun l => (w.val.1 l).val)
            (fun l => (w.val.2 (Fin.cast hi.arity.symm l)).val))) (fun _ : Fin 1 => t'))
          (vfAssign ![r₀, E₀]) ∘ swapGraphParamsE ((1 + n) + H.k i) (H.code i).m =
          Sum.elim (Sum.elim (vfAssign ![θv, r₀, E₀])
            (Sum.elim (fun l => (w.val.1 l).val)
              (fun l => (w.val.2 (Fin.cast hi.arity.symm l)).val))) (fun _ : Fin 1 => t') := by
        funext v
        rcases v with ((j | j) | v) | v
        · fin_cases j <;> rfl
        · exact j.elim0
        · rfl
        · rfl
      exact (holds_qeFrInvE hc ϖ _ _ _ ((H.code i).form.pres j).graph _ c e hc0 he rfl rfl).trans
        ((iff_of_eq (congrArg (Holds ϖ ((H.code i).form.pres j).graph) hswap)).trans (hu t' ht'))

/-- QF code for the `2n`-dimensional volume factor `cPow T n (fr c e) * oPow' T n c` with
parameters `(ϑ, c, e)`. -/
def fourierVolCodeE (n : ℕ) : VFCode 3 0 (n + n) :=
  (relabelParams (ClosureAux.cPowFrCode n)
    (Sum.elim ![Sum.inl (1 : Fin 3), Sum.inl 2] Fin.elim0)).prod
    (relabelParams (UniformAux.oPowCode n)
      (Sum.elim (fun _ => Sum.inl (1 : Fin 3)) Fin.elim0))

theorem fourierVolCodeE_isQF (n : ℕ) : (fourierVolCodeE n).IsQF :=
  VFCode.prod_isQF
    (relabelParams_qf (ClosureAux.cPowFrCode_isQF n) _)
    (relabelParams_qf (UniformAux.oPowCode_isQF n) _)

/-- Explicit `KCCFamily 3 n` representing `fourierDist D` over `𝕊_{E,ϖ}` whenever `H` represents
`D`. -/
def fourierDistKCCFamilyE {n : ℕ} (H : KCCFamily 3 n) : KCCFamily 3 n where
  r := H.r
  k i := (n + H.k i) + (n + n)
  ε := H.ε
  hε := H.hε
  code i := ClosureAux.paramMulObjCodeP
    (ClosureAux.phasePintCode ((invSelectKCCFamilyE H).code i)
      (ClosureAux.closedBoxCode (2 : Fin 3) n))
    (fourierVolCodeE n)
  qf i := ClosureAux.paramMulObjCodeP_isQF
    (ClosureAux.phasePintCode_isQF ((invSelectKCCFamilyE H).qf i)
      (ClosureAux.closedBoxCode_isQF (2 : Fin 3) n))
    (fourierVolCodeE_isQF n)

private theorem fourierDist_fam_of_lastSlice_E {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {S : Setting M} {n : ℕ} (D : Dist S n) (c e : VF M)
    (hc : c ≠ 0) (he : e ≠ 0) (F : IRep (sce S c e) n)
    (hF : (Submodule.Quotient.mk F : IFn (sce S c e) n) =
      ifnBc (sce_le (base_subset_ext0 S (pt2 c e)) (fr_mem (c_mem_sce S c e) (e_mem_sce S c e))
        (base_inv (c_mem_sce S c e))) (D.fam (fr c e) c⁻¹ (fr_ne_zero hc he) (inv_ne_zero hc)))
    (Hfun : (sce S c e).Fun (1 + n))
    (hslice : ∀ b : Fin n → VF M,
      let T := sce S c e
      let U := ext0 T b
      let hTU := base_subset_ext0 T b
      lastSlice T Hfun b = if InBox e b then
        (cPow U n (fr c e) (fr_ne_zero hc he) (fr_mem (hTU (c_mem_sce S c e)) (hTU (e_mem_sce S c e))) *
          oPow' U n c hc (hTU (c_mem_sce S c e))) •
        leb (FourierSection4.Bdd.twist U b (coord_mem_ext0 (S := T) b) (funBc T U hTU F.1))
      else 0) :
    ∃ hH : FirstInv (sce S c e) mmSet Hfun,
      (Submodule.Quotient.mk (⟨Hfun, hH⟩ : IRep (sce S c e) n) : IFn (sce S c e) n) =
        (fourierDist D).fam c e hc he := by
  let T := sce S c e
  have hvalAt {V : Setting M} (hSV : (S.C.base : Set M) ⊆ V.C.base)
      (hcV : c.val ∈ (V.C.base : Set M)) (heV : e.val ∈ (V.C.base : Set M))
      (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (V.C.base : Set M)) :
      valAt (ifnBc (sce_le hSV hcV heV) ((fourierDist D).fam c e hc he)) a ha =
        if InBox e a then
          toKCC V (cPow V n (fr c e) (fr_ne_zero hc he) (fr_mem hcV heV) * oPow' V n c hc hcV) *
            fourierAt V a ha (ifnBc (sce_le hSV (fr_mem hcV heV) (base_inv hcV))
              (D.fam (fr c e) c⁻¹ (fr_ne_zero hc he) (inv_ne_zero hc)))
        else 0 := by
    by_cases hbox : InBox e a
    · rw [ite_eq_left hbox]
      change valAt (ifnBc (sce_le hSV hcV heV) (pieceFam hc he (fourierPiece D c e hc he))) a ha = _
      let f₀ := ifnBc (sce_le hSV (fr_mem hcV heV) (base_inv hcV))
        (D.fam (fr c e) c⁻¹ (fr_ne_zero hc he) (inv_ne_zero hc))
      have htw := twistIFn_of_vanish a ha f₀ c⁻¹ (inv_ne_zero hc) (base_inv hcV)
        (fun y hy => by
          dsimp only [f₀]
          rw [valueKCC_ifnBc]
          erw [D.vanish _ _ _ _ _ hy, map_zero])
      have hball_ft : fourierIFn V n (indBall V a c hc ha hcV) =
          toKCC V (oPow' V n c hc hcV) •
            twistIFn V a ha (cBox V c⁻¹ (inv_ne_zero hc) (base_inv hcV)) := by
        refine ifn_ext fun y => ?_
        rw [valueKCC_fourierIFn, ifnBc_indBall, valueKCC_kccSmul, kccBc_oPow', valueKCC_twistIFn]
        by_cases hy : InBox c⁻¹ y
        · rw [fourierAt_indBall_in _ _ _ _ _ _ _ ((inBox_inv_iff c hc y).mp hy)]
          erw [valueKCC_cBox_mem (T := V) _ (inv_ne_zero hc) (base_inv hcV) y hy, mul_one]
          exact congrArg (fun z => toKCC _ (oPow' _ n c hc ((base_subset_ext0 V y) hcV)) * z)
            (kccExp_congr _ (zero_add _))
        · rw [fourierAt_indBall_out _ _ _ _ _ _ _ (fun h => hy ((inBox_inv_iff c hc y).mpr h))]
          erw [valueKCC_cBox_not_mem (T := V) _ (inv_ne_zero hc) (base_inv hcV) y hy,
            mul_zero, mul_zero]
      rw [valAt_pieceFam hSV hc he hcV heV _ a ha hbox,
        integral_fourierPiece D V hSV c e hc he hcV heV]
      change _ * integralIFn V n (mulIFn V n (fourierIFn V n f₀) (indBall V a c hc ha hcV)) = _
      rw [← integral_mul_fourier, hball_ft, mulIFn_kccSmul_right', integralIFn_smul]
      erw [← htw]
      rw [map_mul, mul_assoc]
      rfl
    · rw [ite_eq_right hbox, valAt_ifnBc_of_zero _ ((fourierDist D).vanish c e hc he a hbox)]
  have hH : FirstInv T mmSet Hfun := by
    refine (firstInv_iff_lastSlice _ _).mpr fun b => ?_
    rw [hslice b]
    split_ifs
    · exact Inv.smul _ (leb_inv (firstInv_twist _ _ (firstInv_funBc _ F.2)))
    · exact inv_zero _
  refine ⟨hH, ifn_ext fun b => ?_⟩
  let U := ext0 T b
  let hTU := base_subset_ext0 T b
  let hST := base_subset_ext0 S (pt2 c e)
  let h₀ := sce_le hST (fr_mem (c_mem_sce S c e) (e_mem_sce S c e)) (base_inv (c_mem_sce S c e))
  let q := cPow U n (fr c e) (fr_ne_zero hc he) (fr_mem (hTU (c_mem_sce S c e))
      (hTU (e_mem_sce S c e))) * oPow' U n c hc (hTU (c_mem_sce S c e))
  let z : FnOmega U := ⟨leb (FourierSection4.Bdd.twist U b (coord_mem_ext0 (S := T) b)
      (funBc T U hTU F.1)),
    leb_inv (firstInv_twist _ _ (firstInv_funBc hTU F.2))⟩
  rw [valueKCC_mk, kccAt, valueKCC_eq_valAt ((fourierDist D).fam c e hc he),
    hvalAt (hST.trans hTU) (hTU (c_mem_sce S c e)) (hTU (e_mem_sce S c e))
      b (coord_mem_ext0 (S := T) b)]
  by_cases hb : InBox e b
  · rw [ite_eq_left hb, ← FourierSection4.Bdd.ifnBc_ifnBc h₀ hTU, ← hF, ifnBc_mk, fourierAt_mk]
    have hsub : (⟨lastSlice T Hfun b, (firstInv_iff_lastSlice mmSet Hfun).mp hH b⟩ : FnOmega U) =
        q • z :=
      Subtype.ext (show lastSlice T Hfun b = q • z.1 from by
        simpa only [ite_eq_left hb] using hslice b)
    rw [hsub, Algebra.smul_def, map_mul]
    rfl
  · rw [ite_eq_right hb]
    have hsub : (⟨lastSlice T Hfun b, (firstInv_iff_lastSlice mmSet Hfun).mp hH b⟩ : FnOmega U) = 0 :=
      Subtype.ext (show lastSlice T Hfun b = (0 : U.Fun 1) from by
        simpa only [ite_eq_right hb] using hslice b)
    rw [hsub, map_zero]

theorem fourierDistKCCFamilyE_representsAt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ θ : M) (hθ : iVF θ) (S : PaperBase M) {n : ℕ}
    (D : Dist (fourierSetting hc S) n) (H : KCCFamily 3 n)
    (hH : ∀ (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0),
      H.RepresentsAt hc ϖ ![⟨θ, hθ⟩, c, e] (sce (fourierSetting hc S) c e) (D.fam c e hc0 he))
    (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0) :
    (fourierDistKCCFamilyE H).RepresentsAt hc ϖ ![⟨θ, hθ⟩, c, e]
      (sce (fourierSetting hc S) c e) ((fourierDist D).fam c e hc0 he) := by
  let S₀ := fourierSetting hc S
  let T := sce S₀ c e
  let θv : VF M := ⟨θ, hθ⟩
  have hcT : c.val ∈ (T.C.base : Set M) := c_mem_sce S₀ c e
  have heT : e.val ∈ (T.C.base : Set M) := e_mem_sce S₀ c e
  obtain ⟨X, F, hF, hrep, hreal⟩ :=
    invSelectKCCFamilyE_representsAt hc ϖ θ hθ S D H hH c e hc0 he
  let B := ClosureAux.cBoxPowObj T n e he heT
  let V := VFObject.product T.hc
    (ClosureAux.cBoxPowObj T n (fr c e)⁻¹ (inv_ne_zero (fr_ne_zero hc0 he)) (base_inv (fr_mem hcT heT)))
    (UniformAux.oPowObj T n c hc0 hcT)
  let Y : (i : Fin H.r) → VFObject (M := M) (T.C.base : Set M) ((1 + n) + (n + H.k i)) :=
    fun i => Bounded.permObj (finCongr (Nat.add_assoc (1 + n) n (H.k i)))
      (ClosureAux.phaseObject T (VFObject.product T.hc (X i) B))
  let Z : (i : Fin H.r) → VFObject (M := M) (T.C.base : Set M)
      ((1 + n) + ((n + H.k i) + (n + n))) :=
    fun i => Bounded.permObj (finCongr (Nat.add_assoc (1 + n) (n + H.k i) (n + n)))
      (VFObject.product T.hc (Y i) V)
  let Hfun : T.Fun (1 + n) := Quotient.mk _ (signedRep (fun i => (n + H.k i) + (n + n)) H.ε Z)
  have hVcls (U : Setting M) (hTU : (T.C.base : Set M) ⊆ U.C.base) :
      Bounded.baseChangeKRC T.hc (ModelValueGroup M) hTU
        (Bounded.toKRC T.hc (ModelValueGroup M) _ (Bounded.cls T.hc V)) =
      cPow U n (fr c e) (fr_ne_zero hc0 he) (fr_mem (hTU hcT) (hTU heT)) *
        oPow' U n c hc0 (hTU hcT) := by
    have hprod : (Bounded.cls T.hc V : Bounded.KD T.hc (ModelValueGroup M) (T.C.base : Set M)) =
        Bounded.cls T.hc (ClosureAux.cBoxPowObj T n (fr c e)⁻¹ (inv_ne_zero (fr_ne_zero hc0 he))
          (base_inv (fr_mem hcT heT))) * Bounded.cls T.hc (UniformAux.oPowObj T n c hc0 hcT) :=
      ringClass_product (ModelValueGroup M) T.hc (Bounded.pointObject T.hc _) _ _
    rw [hprod, map_mul,
      ClosureAux.toKRC_cls_cBoxPowObj_inv T n (fr c e) (fr_ne_zero hc0 he) (fr_mem hcT heT),
      UniformAux.toKRC_cls_oPowObj, map_mul]
    congr 1
    · unfold cPow cProd
      rw [map_prod]
      refine Finset.prod_congr rfl fun _ _ => ?_
      rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cD]
    · unfold oPow' volG
      dsimp only
      rw [map_prod]
      refine Finset.prod_congr rfl fun _ _ => ?_
      rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_oD]
  have hslice (b : Fin n → VF M) :
      let U := ext0 T b
      let hTU := base_subset_ext0 T b
      lastSlice T Hfun b = if InBox e b then
        (cPow U n (fr c e) (fr_ne_zero hc0 he) (fr_mem (hTU hcT) (hTU heT)) *
          oPow' U n c hc0 (hTU hcT)) •
        leb (FourierSection4.Bdd.twist U b (coord_mem_ext0 (S := T) b) (funBc T U hTU F.1))
      else 0 := by
    dsimp only
    let Yfun : T.Fun (1 + n) := Quotient.mk _ (signedRep (fun i => n + H.k i) H.ε Y)
    have hHfun : Hfun = (Bounded.toKRC T.hc (ModelValueGroup M) _ (Bounded.cls T.hc V) : KR T) •
        Yfun := by
      rw [← ClosureAux.mk_smulRep_eq T V (signedRep (fun i => n + H.k i) H.ε Y),
        ClosureAux.smulRep_signedRep]
    have hrep' : F.1 = Quotient.mk _ (signedRep H.k H.ε X) := hrep
    rw [hHfun, lastSlice_smul, hVcls (ext0 T b) (base_subset_ext0 T b),
      ClosureAux.phasePint_signedRep_lastSlice T B
        (ClosureAux.cBoxPowObj_isPlain T n e he heT) H.k H.ε X b, ← hrep']
    by_cases hb : InBox e b
    · rw [ite_eq_left ((ClosureAux.memObj_cBoxPowObj T n e he heT b).mpr hb), ite_eq_left hb]
    · rw [ite_eq_right (mt (ClosureAux.memObj_cBoxPowObj T n e he heT b).mp hb), ite_eq_right hb,
        smul_zero]
  obtain ⟨hHinv, hFhat⟩ := fourierDist_fam_of_lastSlice_E D c e hc0 he F hF Hfun hslice
  refine ⟨Z, ⟨Hfun, hHinv⟩, hFhat, rfl, ?_⟩
  intro i C hC
  refine ClosureAux.paramMulObjCodeP_realizesIn hc ϖ ![θv, c, e] (Y i) V _ _ C hC ?_ ?_
  · refine ClosureAux.phasePintCode_realizesIn hc ϖ T rfl ![θv, c, e] (X i) B _ _ C hC
      (hreal i C hC) ?_
    exact ClosureAux.closedBoxCode_realizesIn hc ϖ T rfl (2 : Fin 3) ![θv, c, e] n he heT C hC
  · refine UniformAux.prod_realizesIn hc ϖ C hC ?_ ?_
    · apply SchwartzFamiliesAux.relabelParams_realizesIn' hc ϖ C
        (Sum.elim ![Sum.inl (1 : Fin 3), Sum.inl 2] Fin.elim0)
      have hcomp : vfAssign ![θv, c, e] ∘ Sum.elim ![Sum.inl (1 : Fin 3), Sum.inl 2] Fin.elim0 =
          vfAssign ![c, e] := by
        funext u
        rcases u with j | j
        · fin_cases j <;> rfl
        · exact j.elim0
      rw [hcomp]
      exact ClosureAux.cPowFrCode_realizesIn hc ϖ T rfl c e hc0 he hcT heT n C hC
    · apply SchwartzFamiliesAux.relabelParams_realizesIn' hc ϖ C
        (Sum.elim (fun _ => Sum.inl (1 : Fin 3)) Fin.elim0)
      have hcomp : vfAssign ![θv, c, e] ∘
          Sum.elim (fun _ : Fin 1 => (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin 0)) Fin.elim0 =
          vfAssign ![c] := by
        funext u
        rcases u with j | j
        · rw [Subsingleton.elim j 0]; rfl
        · exact j.elim0
      rw [hcomp]
      exact UniformAux.oPowCode_realizesIn hc ϖ T n c hc0 hcT C hC

end FourierDistClosureE

/-! ### Part 3: Uniformity of the characters `exp_b` restricted to boxes over `𝕊_{E,ϖ}` -/

section ExpUniformE

/-- Variable type for the code of `exp_b` over `𝕊_{E,ϖ}`: parameters `(ϑ, e)` and coordinates
`(d, x)` of dimension `1 + n`. -/
abbrev ExpVarsE (n : ℕ) := (Fin 2 ⊕ Fin 0) ⊕ (Fin (1 + n) ⊕ Fin 0)

/-- The `2`-parameter representative family for `exp_b` over `𝕊_{E,ϖ}` with one object, no
auxiliary coordinates or labels, and zero differential form. -/
def expFamilyE {n : ℕ} (A : LRVpt.Formula (ExpVarsE n)) (hq : A.IsQF) : KCCFamily 2 n where
  r := 1
  k := fun _ => 0
  ε := fun _ => 1
  hε := fun _ => Or.inl rfl
  code := fun _ => ⟨0, A, FormCode.zero⟩
  qf := fun _ => ⟨hq, fun j => j.elim0⟩

private def expBodyE (n : ℕ) : LRVpt.Formula (ExpVarsE n ⊕ (Fin n ⊕ Fin 0)) :=
  let d := Term.var (Sum.inl (Sum.inr (Sum.inl (Fin.castAdd n 0))))
  let x := fun i : Fin n => Term.var (Sum.inl (Sum.inr (Sum.inl (Fin.natAdd 1 i))))
  let e := Term.var (Sum.inl (Sum.inl (Sum.inl 1)))
  let b := fun i : Fin n => Term.var (Sum.inr (Sum.inl i))
  (∼ (PtTerm.le (PtTerm.rv (UniformAux.vfSubDotT d b x)) PtTerm.rvOne)) ⊓
    Formula.iInf (fun i => PtTerm.le (PtTerm.rv e) (PtTerm.rv (x i)))

private theorem expBodyE_holds {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) {n : ℕ} (θv : VF M) (b : Fin n → VF M) (e : VF M) (y : Fin (1 + n) → VF M) :
    Holds ϖ (expBodyE n)
      (Sum.elim (Sum.elim (vfAssign ![θv, e]) (Sum.elim (fun i => (y i).val) Fin.elim0))
        (vfAssign b)) ↔
      y (Fin.castAdd n 0) - ∑ i, b i * y (Fin.natAdd 1 i) ∈ mmSet ∧
        InBox e (y ∘ Fin.natAdd 1) := by
  let FM := ambientField (K := M)
  let a : ExpVarsE n ⊕ (Fin n ⊕ Fin 0) → M :=
    Sum.elim (Sum.elim (vfAssign ![θv, e]) (Sum.elim (fun i => (y i).val) Fin.elim0)) (vfAssign b)
  have hsub := UniformAux.realize_vfSubDotT FM.pack ϖ a FM.zero.symm
    (fun u v => (FM.add u v).symm) (fun u v => (FM.mul u v).symm) (fun u => (FM.neg u).symm)
    (Term.var (Sum.inl (Sum.inr (Sum.inl (Fin.castAdd n 0)))))
    (fun i => Term.var (Sum.inr (Sum.inl i)))
    (fun i : Fin n => Term.var (Sum.inl (Sum.inr (Sum.inl (Fin.natAdd 1 i)))))
    (y (Fin.castAdd n 0)) b (y ∘ Fin.natAdd 1) rfl (fun _ => rfl) (fun _ => rfl)
  have hrv1 : (PtTerm.rvOne : LRVpt.Term (ExpVarsE n ⊕ (Fin n ⊕ Fin 0))).realize
      (M := Pointed M ϖ) a = iRVOne := by
    change Structure.funMap (L := LRV) (M := M) Fn.rvOne _ =
      Structure.funMap (L := LRV) (M := M) Fn.rvOne Fin.elim0
    exact congrArg (Structure.funMap (L := LRV) (M := M) Fn.rvOne) (funext fun j => j.elim0)
  change (expBodyE n).Realize (M := Pointed M ϖ) a ↔ _
  unfold expBodyE
  rw [Formula.realize_inf, Formula.realize_not, Formula.realize_iInf]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · rw [SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', hsub, hrv1]
    have hcompat : iLe (iRv (y (Fin.castAdd n 0) - ∑ i, b i * y (Fin.natAdd 1 i)).val)
        (iRv (1 : VF M).val) ↔
        Valued.v (1 : VF M) ≤ Valued.v (y (Fin.castAdd n 0) - ∑ i, b i * y (Fin.natAdd 1 i)) :=
      modelValued_compatible (1 : VF M)
        (y (Fin.castAdd n 0) - ∑ i, b i * y (Fin.natAdd 1 i))
    have h1 : iRv (1 : VF M).val = iRVOne := RVCalc.rv_one (inferInstance : M ⊨ Axioms.ACVF)
    rw [h1, map_one] at hcompat
    rw [mem_mmSet_iff_v]
    exact (not_congr hcompat).trans not_le
  · rw [SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV',
      Term.realize_var, Term.realize_var]
    exact modelValued_compatible (y (Fin.natAdd 1 i)) e

/-- Quantifier-free formula `A(ϑ, e; d, x)` defining the character domain
`d - ∑ i, b i * x i ∈ 𝔪 ∧ |x_i| ≤ |e|` for `b : Fin n → VF(𝕊_{E,ϖ})`. -/
theorem exists_expCodeE {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (D : PrimitivePolynomial) (hc : CanonicalStructure.IsCanonical (M := M))
    {ϖ θ : M} (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
    {n : ℕ} (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ rootBase hc ϖ θ) :
    ∃ A : LRVpt.Formula (ExpVarsE n), A.IsQF ∧
      ∀ (e : VF M) (y : Fin (1 + n) → VF M),
        Holds ϖ A (Sum.elim (vfAssign ![⟨θ, hθ.iVF⟩, e])
            (Sum.elim (fun j => (y j).val) Fin.elim0)) ↔
          y (Fin.castAdd n 0) - ∑ i, b i * y (Fin.natAdd 1 i) ∈ mmSet ∧
            InBox e (y ∘ Fin.natAdd 1) := by
  have hspec (i : Fin n) := exists_isSpecOfE D hc hU hθ (b i) (hb i)
  choose bT hbT using hspec
  have hφ_ex (i : Fin n) : ∃ φ : LRVpt.Formula (Fin 2 ⊕ Fin 0),
      ∀ y : VF M, Holds ϖ φ (Sum.elim ![θ, y.val] Fin.elim0) ↔ y = b i := by
    obtain ⟨φ, _, hφM, _⟩ := hbT i
    exact ⟨φ, hφM⟩
  choose φ hφ using hφ_ex
  let named : LRVpt.Formula (ExpVarsE n ⊕ (Fin n ⊕ Fin 0)) :=
    Formula.iInf fun i : Fin n =>
      (φ i).relabel (Sum.elim ![Sum.inl (Sum.inl (Sum.inl (0 : Fin 2))), Sum.inr (Sum.inl i)] Fin.elim0)
  let A : LRVpt.Formula (ExpVarsE n) := ClosureAux.qeLRVpt (exT (named ⊓ expBodyE n))
  refine ⟨A, ClosureAux.qeLRVpt_isQF _, fun e y => ?_⟩
  rw [ClosureAux.holds_qeLRVpt hc ϖ, holds_exT]
  let g : ExpVarsE n → M :=
    Sum.elim (vfAssign ![⟨θ, hθ.iVF⟩, e]) (Sum.elim (fun j => (y j).val) Fin.elim0)
  constructor
  · rintro ⟨c, hcSort, hbody⟩
    have hbody' : Holds ϖ named (Sum.elim g c) ∧ Holds ϖ (expBodyE n) (Sum.elim g c) :=
      Formula.realize_inf.mp hbody
    have hnamed := Formula.realize_iInf.mp hbody'.1
    have hceq : c = vfAssign b := by
      funext u
      rcases u with i | i
      · let ci : VF M := ⟨c (Sum.inl i), hcSort.1 i⟩
        have hi := (AffineAux.holds_relabel (pt := ϖ) (φ i) _ _).mp (hnamed i)
        have hcomp : Sum.elim g c ∘
            Sum.elim ![Sum.inl (Sum.inl (Sum.inl (0 : Fin 2))), Sum.inr (Sum.inl i)] Fin.elim0 =
            Sum.elim ![θ, ci.val] Fin.elim0 := by
          funext v
          rcases v with j | j
          · fin_cases j <;> rfl
          · exact j.elim0
        rw [hcomp] at hi
        exact congrArg Subtype.val ((hφ i ci).mp hi)
      · exact i.elim0
    rw [hceq] at hbody'
    exact (expBodyE_holds ϖ ⟨θ, hθ.iVF⟩ b e y).mp hbody'.2
  · intro h
    have hsort : IsSorted (vfAssign b) := ⟨fun i => (b i).property, fun j => j.elim0⟩
    refine ⟨vfAssign b, hsort, Formula.realize_inf.mpr ⟨?_, (expBodyE_holds ϖ ⟨θ, hθ.iVF⟩ b e y).mpr h⟩⟩
    refine Formula.realize_iInf.mpr fun i => ?_
    rw [Formula.realize_relabel]
    have hcomp : Sum.elim g (vfAssign b) ∘
        Sum.elim ![Sum.inl (Sum.inl (Sum.inl (0 : Fin 2))), Sum.inr (Sum.inl i)] Fin.elim0 =
        Sum.elim ![θ, (b i).val] Fin.elim0 := by
      funext v
      rcases v with j | j
      · fin_cases j <;> rfl
      · exact j.elim0
    change Holds ϖ (φ i) (Sum.elim g (vfAssign b) ∘ _)
    rw [hcomp]
    exact (hφ i (b i)).mpr rfl

private def boxCharObjE {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (T : Setting M) (n : ℕ) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) :
    VFObject (T.C.base : Set M) (1 + n) :=
  VFObject.product T.hc (Bounded.maxObj T.hc (T.C.base : Set M))
    (ClosureAux.cBoxPowObj T n e he heT)

private theorem boxCharObjE_labels {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (T : Setting M) (n : ℕ) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) :
    (boxCharObjE T n e he heT).labels = 0 := by
  change 0 + (ClosureAux.cBoxPowObj T n e he heT).labels = 0
  rw [ClosureAux.cBoxPowObj_labels, Nat.zero_add]

private theorem boxCharObjE_mem {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (T : Setting M) {n : ℕ} (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
    (d : Fin 1 → VF M) (x : Fin n → VF M)
    (t : Fin (boxCharObjE T n e he heT).labels → RVInfinity M) :
    (Fin.append d x, t) ∈ (boxCharObjE T n e he heT).carrier.carrier ↔
      d 0 ∈ mmSet ∧ InBox e x := by
  change (Fin.append d x, t) ∈ (mixedProductDomain
    (Bounded.maxObj T.hc (T.C.base : Set M)).carrier
    (ClosureAux.cBoxPowObj T n e he heT).carrier).carrier ↔ _
  refine (mem_mixedProductDomain _ _ (Fin.append d x, t)).trans ?_
  refine and_congr
    (show (Fin.append d x ∘ Fin.castAdd n) 0 ∈ mmSet ↔ d 0 ∈ mmSet by
      rw [Function.comp_apply, Fin.append_left])
    ((ClosureAux.cBoxPowObj_mem T n e he heT _ _).trans ?_)
  have hr : Fin.append d x ∘ Fin.natAdd 1 = x := funext (Fin.append_right d x)
  rw [hr]
  rfl

private theorem boxCharObjE_form {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (T : Setting M) (n : ℕ) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
    (w : (boxCharObjE T n e he heT).carrier) :
    gammaMapValue (boxCharObjE T n e he heT).form w = 1 := by
  rcases w with ⟨⟨y, t⟩, hw⟩
  change gammaMapValue (productForm T.hc (Bounded.maxObj T.hc (T.C.base : Set M))
    (ClosureAux.cBoxPowObj T n e he heT)) ⟨(y, t), hw⟩ = 1
  rw [productForm_value T.hc (Bounded.maxObj T.hc (T.C.base : Set M))
    (ClosureAux.cBoxPowObj T n e he heT) y t hw, ClosureAux.cBoxPowObj_form]
  change (1 : Gamma M) * 1 = 1
  rw [mul_one]

private theorem boxCharObjE_indFun {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (T : Setting M) (n : ℕ) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) :
    indFun T (boxCharObjE T n e he heT) =
      charNG T n (cBoxData T e he heT) 0 T.zero_mem_base := by
  refine Setting.Fun.ext fun y => ?_
  let d := y ∘ Fin.castAdd n
  let x := y ∘ Fin.natAdd 1
  have hy : Fin.append d x = y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [d, x]
  rw [← hy, charN_valueG]
  have hmem : MemObj (boxCharObjE T n e he heT) (Fin.append d x) ↔
      charCondG (cBoxData T e he heT) 0 d x := by
    rw [charCond_cBox]
    constructor
    · rintro ⟨t, ht⟩
      exact (boxCharObjE_mem T e he heT d x t).mp ht
    · intro hx
      let t : Fin (boxCharObjE T n e he heT).labels → RVInfinity M :=
        fun i => (Fin.cast (boxCharObjE_labels T n e he heT) i).elim0
      exact ⟨t, (boxCharObjE_mem T e he heT d x t).mpr hx⟩
  by_cases h : charCondG (cBoxData T e he heT) 0 d x
  · rw [ite_eq_left h]
    refine indFun_value_mem _ ⟨boxCharObjE_labels T n e he heT, ?_⟩ _ (hmem.mpr h)
    exact fun z hz => boxCharObjE_form T n e he heT ⟨z, hz⟩
  · rw [ite_eq_right h]
    exact indFun_value_not_mem _ _ (fun hm => h (hmem.mp hm))

/-- The family `expFamilyE A hq` represents `(expAlmostInt (fourierSetting hc S) b hb).piece e he`
over `sbox (fourierSetting hc S) e` at parameter `![⟨θ, hθ⟩, e]`. -/
theorem expPieceE_representsAt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ θ : M) (hθ : iVF θ)
    (S : PaperBase M) {n : ℕ} (b : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (S.base : Set M))
    (A : LRVpt.Formula (ExpVarsE n)) (hq : A.IsQF)
    (hA : ∀ (e : VF M) (y : Fin (1 + n) → VF M),
      Holds ϖ A (Sum.elim (vfAssign ![⟨θ, hθ⟩, e])
          (Sum.elim (fun j => (y j).val) Fin.elim0)) ↔
        y (Fin.castAdd n 0) - ∑ i, b i * y (Fin.natAdd 1 i) ∈ mmSet ∧
          InBox e (y ∘ Fin.natAdd 1))
    (e : VF M) (he : e ≠ 0) :
    (expFamilyE A hq).RepresentsAt hc ϖ ![⟨θ, hθ⟩, e]
      (sbox (fourierSetting hc S) e)
      ((expAlmostInt (fourierSetting hc S) b hb).piece e he) := by
  let T := sbox (fourierSetting hc S) e
  have heT : e.val ∈ (T.C.base : Set M) := e_mem_sbox _ e
  have hbT : ∀ i, (b i).val ∈ (T.C.base : Set M) :=
    fun i => base_subset_ext0 (fourierSetting hc S) _ (hb i)
  let τ := UniformAux.twistTransport T b hbT
  let X₀ := boxCharObjE T n e he heT
  let X := τ.push 0 X₀
  let F₀ : IRep T n :=
    ⟨charNG T n (cBoxData T e he heT) 0 T.zero_mem_base,
      firstInv_charNG (cBoxData T e he heT) 0 T.zero_mem_base⟩
  refine ⟨fun _ => X, twistIRep T b hbT F₀, ?_, ?_, ?_⟩
  · change Submodule.Quotient.mk (twistIRep T b hbT F₀) = twistIFn T b hbT (cBox T e he heT)
    rw [cBox, charNGIFn, twistIFn_mk]
  · change FourierSection4.Bdd.twist T b hbT F₀.1 = _
    rw [← UniformAux.twistTransport_fn_eq T b hbT F₀.1,
      show F₀.1 = indFun T X₀ from (boxCharObjE_indFun T n e he heT).symm]
    simp only [expFamilyE, signedRep, indFun, List.finRange]
    rfl
  · intro _ C hC
    have hlab : X.labels = 0 :=
      (UniformAux.twistTransport_push_labels T (k := 0) b hbT X₀).trans
        (boxCharObjE_labels T n e he heT)
    refine ⟨hlab, ?_, ?_⟩
    · intro y t
      let d := y ∘ Fin.castAdd n
      let x := y ∘ Fin.natAdd 1
      have hy : Fin.append d x = y := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [d, x]
      let t' := fun j : Fin X.labels => t (Fin.cast hlab j)
      have hmem := τ.mem_push_iff X₀ y Fin.elim0 t'
      simp only [Bounded.append_elim0_eq] at hmem
      change (y, t') ∈ X.carrier.carrier ↔ _
      have hpt : τ.pt y = Fin.append (cst (d 0 - ∑ i, b i * x i)) x :=
        (congrArg τ.pt hy.symm).trans (UniformAux.twistTransport_pt T b hbT d x)
      refine hmem.trans ?_
      let s := t' ∘ Fin.cast (congrArg VFObject.labels (τ.fibre 0 X₀ y)).symm
      have hcongr := (congrArg (fun z => (z, s) ∈ X₀.carrier.carrier) hpt).to_iff
      refine hcongr.trans ((boxCharObjE_mem T e he heT _ x s).trans ?_)
      have ht : (fun j : Fin 0 => (t j).val) = Fin.elim0 := Subsingleton.elim _ _
      change _ ↔ Holds ϖ A (Sum.elim (vfAssign ![⟨θ, hθ⟩, e])
        (Sum.elim (fun j => (y j).val) (fun j : Fin 0 => (t j).val)))
      rw [ht]
      exact (hA e y).symm
    · rintro ⟨⟨y, t⟩, hw⟩
      change (Fin (1 + n) → VF M) at y
      change (Fin X.labels → RVInfinity M) at t
      change (y, t) ∈ X.carrier.carrier at hw
      refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
      change gammaMapValue X.form ⟨(y, t), hw⟩ = ∏ j : Fin 0, Fin.elim0 j
      rw [Fin.prod_univ_zero]
      have hf : (Fin.append y (Fin.elim0 : Fin 0 → VF M), t) ∈ X.carrier.carrier :=
        (congrArg (fun v => (v, t) ∈ X.carrier.carrier) (Bounded.append_elim0_eq y)).mpr hw
      have hft := τ.form_push (k := 0) X₀ y Fin.elim0 t hf ((τ.mem_push_iff X₀ y Fin.elim0 t).mp hf)
      refine Eq.trans ?_ (hft.trans (boxCharObjE_form T n e he heT _))
      apply congrArg (gammaMapValue X.form)
      exact Subtype.ext (Prod.ext (Bounded.append_elim0_eq y).symm rfl)

end ExpUniformE

end SpecializingHK.PaperIII.Section6
