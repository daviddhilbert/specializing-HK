import SpecializingHK.PaperIII.Section3.SchwartzFamilies
import Theorem23

/-!
# Auxiliary constructions for `Closure.lean`: QE helper, convolution, and regular distributions

* `qeLRVpt`: quantifier elimination on `LRVpt.Formula α` over canonical models of `ACVF`;
* `convKCCFamily`: closure of `KCCFamily` under `convIFn` (proving `family_conv_closed`);
* `maxPtKCCFamily`, `indBallZeroKCCFamily`, `restrictBoxKCCFamily`, `pieceFamKCCFamily`:
  closure of `KCCFamily` under `pieceFam` and `AlmostInt.dist` (proving `uniformDist_dist`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section3 DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section3.ClosureAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5.CertificateCodes
open SpecializingHK.PaperIII.Section3.UniformAux
open SpecializingHK.PaperIII.Section3.SchwartzFamiliesAux

open private holds_and holds_not holds_iInf holds_le ptValue_rv ptValue_var
  from SpecializingHK.PaperI.Section4.Transfer
open private isQF_iInf from SpecializingHK.PaperI.Section4.Guards

/-! ### Part 1: Quantifier elimination on `LRVpt.Formula` -/

section QELRVpt

private theorem pointed_onBF_isQF {α : Type} {n : ℕ} {φ : LRV.BoundedFormula α n}
    (hφ : φ.IsQF) : (incl.onBoundedFormula φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ h₁ h₂ => exact h₁.imp h₂

/-- Eliminate quantifiers from any `LRVpt.Formula α` using `LocalAssembly.fullQE`. -/
def qeLRVpt {α : Type} (φ : LRVpt.Formula α) : LRVpt.Formula α :=
  let φ₀ : LRV.Formula (Unit ⊕ α) := BoundedFormula.constantsVarsEquiv φ
  let ψ₀ : LRV.Formula (Unit ⊕ α) := Classical.choose (LocalAssembly.fullQE (Unit ⊕ α) 0 φ₀)
  (incl.onFormula ψ₀).subst (Sum.elim (fun _ => tPt) Term.var)

theorem qeLRVpt_isQF {α : Type} (φ : LRVpt.Formula α) : (qeLRVpt φ).IsQF := by
  unfold qeLRVpt
  have hspec := Classical.choose_spec (LocalAssembly.fullQE (Unit ⊕ α) 0
    (BoundedFormula.constantsVarsEquiv φ))
  exact subst_isQF (pointed_onBF_isQF hspec.1) _

theorem holds_qeLRVpt {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (φ : LRVpt.Formula α) (v : α → M) :
    Holds ϖ (qeLRVpt φ) v ↔ Holds ϖ φ v := by
  unfold qeLRVpt
  let φ₀ : LRV.Formula (Unit ⊕ α) := BoundedFormula.constantsVarsEquiv φ
  have hspec := Classical.choose_spec (LocalAssembly.fullQE (Unit ⊕ α) 0 φ₀)
  let ψ₀ : LRV.Formula (Unit ⊕ α) := Classical.choose (LocalAssembly.fullQE (Unit ⊕ α) 0 φ₀)
  change Holds ϖ ((incl.onFormula ψ₀).subst (Sum.elim (fun _ => tPt) Term.var)) v ↔ _
  rw [holds_subst]
  have heval : (fun u : Unit ⊕ α =>
      (Sum.elim (fun _ : Unit => (tPt : LRVpt.Term α)) Term.var u).realize (M := Pointed M ϖ) v) =
      Sum.elim (fun _ : Unit => ϖ) v := by
    funext u
    cases u <;> rfl
  rw [heval]
  have hon : Holds ϖ (incl.onFormula ψ₀) (Sum.elim (fun _ : Unit => ϖ) v) ↔
      ψ₀.Realize (Sum.elim (fun _ : Unit => ϖ) v) :=
    LHom.realize_onFormula (M := Pointed M ϖ) incl _
  rw [hon]
  have hmodel : M ⊨ CanonicalTheory.CanonicalACVF :=
    CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨inferInstance, hc⟩
  have hqe := (hspec.2 M hmodel (Sum.elim (fun _ : Unit => ϖ) v) Fin.elim0).symm
  exact hqe.trans (BoundedFormula.realize_constantsVarsEquiv
    (M := Pointed M ϖ) (φ := φ) (v := v) (xs := Fin.elim0))

end QELRVpt

/-! ### Part 2: Closure of `KCCFamily` under convolution (`convIFn`) -/

section ConvFamily

def convKCCFamily {p n : ℕ} (H G : KCCFamily p n) : KCCFamily p n where
  r := G.r * H.r
  k u := ((1 + n) + (G.k (convIdx u).1 + H.k (convIdx u).2)) + 1
  ε u := G.ε (convIdx u).1 * H.ε (convIdx u).2
  hε u := by
    rcases G.hε (convIdx u).1 with h1 | h1 <;> rcases H.hε (convIdx u).2 with h2 | h2 <;>
      · rw [h1, h2]; norm_num
  code u := qConvCode G H u
  qf u := qConvCode_isQF G H u

theorem convKCCFamily_representsAt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (S : PaperBase M)
    {p n : ℕ} (H G : KCCFamily p n) (z : Fin p → VF M) (T : Setting M) (hThc : T.hc = hc)
    (f g : IFn T n)
    (hH : H.RepresentsAt hc ϖ z T f) (hG : G.RepresentsAt hc ϖ z T g) :
    (convKCCFamily H G).RepresentsAt hc ϖ z T (convIFn T n f g) := by
  obtain ⟨XH, FH, hFH, hrepH, hrealH⟩ := hH
  obtain ⟨XG, FG, hFG, hrepG, hrealG⟩ := hG
  let Xfg : (u : Fin (G.r * H.r)) →
      DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + (convKCCFamily H G).k u) :=
    fun u => Bounded.mulObj T.hc
      (Bounded.permObj (finCongr (Nat.add_assoc (1 + n) (1 + n)
        (G.k (convIdx u).1 + H.k (convIdx u).2)))
        ((shearTransport T).push (G.k (convIdx u).1 + H.k (convIdx u).2)
          (prodObj T.hc (XG (convIdx u).1) (XH (convIdx u).2))))
      (closedUnitObjT T)
  refine ⟨Xfg, convIRepR T n FH FG, ?_, ?_, ?_⟩
  · rw [← hFH, ← hFG, convIFn_mk]
  · change ifnConv T FH.1 FG.1 = _
    rw [hrepH, hrepG]
    exact ifnConv_signedRep T H.k H.ε H.hε XH G.k G.ε G.hε XG
  · intro u C hC
    dsimp only [convKCCFamily, Xfg, qConvCode]
    subst hThc
    refine paramMulObjCode_realizesIn T.hc ϖ z _ _ _ _ C hC ?_
      (codeO_realizesIn_any T.hc ϖ S T C hC)
    apply reindexParamCode_realizesIn_pint
    apply shearCode_realizesIn T.hc ϖ T z
    exact paramExtProdCode_realizesIn T.hc ϖ z _ _ _ _ C hC
      (hrealG (convIdx u).1 C hC) (hrealH (convIdx u).2 C hC)

end ConvFamily

/-! ### Part 3: `maxPt`, `indBall 0`, `restrictBox`, and `pieceFam` on `KCCFamily` -/

section DistPieces

private def maxPtCond {β : Type} (cVar eVar : β) : LRVpt.Formula β :=
  PtTerm.le (PtTerm.rv (Term.var eVar)) (PtTerm.rv (Term.var cVar))

def maxPtCode {K : ℕ} (code : VFCode 1 0 K) : VFCode 2 0 K :=
  let codeC : VFCode 2 0 K := relabelParams code (Sum.elim (fun _ => Sum.inl 0) Fin.elim0)
  let codeE : VFCode 2 0 K := relabelParams code (Sum.elim (fun _ => Sum.inl 1) Fin.elim0)
  let condDom := maxPtCond (β := (Fin 2 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin code.m))
    (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1))
  let condGraph := maxPtCond (β := ((Fin 2 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin code.m)) ⊕ Fin 1)
    (Sum.inl (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inl (Sum.inl 1)))
  { m := code.m
    dom := (condDom ⊓ codeE.dom) ⊔ (∼condDom ⊓ codeC.dom)
    form :=
      { r := code.form.r
        pres := fun j =>
          { n := (code.form.pres j).n
            pos := (code.form.pres j).pos
            graph := (condGraph ⊓ (codeE.form.pres j).graph) ⊔
              (∼condGraph ⊓ (codeC.form.pres j).graph) } } }

theorem maxPtCode_isQF {K : ℕ} {code : VFCode 1 0 K} (h : code.IsQF) :
    (maxPtCode code).IsQF := by
  have hC := relabelParams_qf h (Sum.elim (fun _ : Fin 1 => (Sum.inl 0 : Fin 2 ⊕ Fin 0)) Fin.elim0)
  have hE := relabelParams_qf h (Sum.elim (fun _ : Fin 1 => (Sum.inl 1 : Fin 2 ⊕ Fin 0)) Fin.elim0)
  have hcD : (maxPtCond (β := (Fin 2 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin code.m))
      (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1))).IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF
  have hcG : (maxPtCond (β := ((Fin 2 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin code.m)) ⊕ Fin 1)
      (Sum.inl (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inl (Sum.inl 1)))).IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF
  refine ⟨(hcD.inf hE.1).sup (hcD.not.inf hC.1), fun j => ?_⟩
  exact (hcG.inf (hE.2 j)).sup (hcG.not.inf (hC.2 j))

def maxPtKCCFamily {n : ℕ} (H : KCCFamily 1 n) : KCCFamily 2 n where
  r := H.r
  k := H.k
  ε := H.ε
  hε := H.hε
  code i := maxPtCode (H.code i)
  qf i := maxPtCode_isQF (H.qf i)

private theorem relabelParams_realizesIn_select {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (C : GammaGroundContext M) {p K : ℕ} (idx : Fin p) (z : Fin p → VF M)
    (code : VFCode 1 0 K)
    {W : GammaGroundMeasuredVFData hc C.base K}
    (h : code.RealizesIn hc C.base ϖ (vfAssign ![z idx]) W) :
    (relabelParams code (Sum.elim (fun _ => Sum.inl idx) Fin.elim0)).RealizesIn
      hc C.base ϖ (vfAssign z) W := by
  have hcomp : vfAssign z ∘ Sum.elim (fun _ : Fin 1 => (Sum.inl idx : Fin p ⊕ Fin 0)) Fin.elim0 =
      vfAssign ![z idx] := by
    funext u
    rcases u with j | j
    · rw [Subsingleton.elim j 0]; rfl
    · exact j.elim0
  refine ⟨h.arity, fun x t => ?_, fun w => ?_⟩
  · simpa only [relabelParams, AffineAux.holds_relabel, Sum.elim_comp_map, Function.comp_id,
      hcomp] using h.dom x t
  · obtain ⟨γ, hγ, hw⟩ := h.form w
    refine ⟨γ, fun j => ?_, hw⟩
    obtain ⟨u, hu, hγj⟩ := hγ j
    refine ⟨u, fun t' ht' => ?_, hγj⟩
    simpa only [relabelParams, FormCode.relabel, PresCode.relabel, AffineAux.holds_relabel,
      Sum.elim_comp_map, Function.comp_id, hcomp] using hu t' ht'

theorem maxPtKCCFamily_representsAt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (S : PaperBase M) {n : ℕ}
    (h : AlmostInt (fourierSetting hc S) n) (H : KCCFamily 1 n)
    (hH : UniformAlmostInt hc ϖ S h H)
    (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0) :
    (maxPtKCCFamily H).RepresentsAt hc ϖ ![c, e]
      (sce (fourierSetting hc S) c e) (h.regPiece c e hc0 he) := by
  let S₀ := fourierSetting hc S
  let Tce := sce S₀ c e
  let E := maxPt c e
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
    rw [hrep, funBc_signedRep]
    rfl
  · intro i C hC
    rw [Bounded.extObj_comp]
    by_cases hle : Valued.v c ≤ Valued.v e
    · have hEeq : E = e := ite_eq_left hle
      have hrealE := relabelParams_realizesIn_select hc ϖ C (1 : Fin 2) ![c, e] (H.code i)
        (by simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, hEeq] using
          hreal i C (hsbox.trans hC))
      refine ⟨hrealE.arity, fun x t => ?_, fun w => ?_⟩
      · refine (hrealE.dom x t).trans ?_
        have hcond : Holds ϖ (maxPtCond (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1)))
            (Sum.elim (vfAssign ![c, e]) (Sum.elim (fun l => (x l).val) (fun l => (t l).val))) := by
          unfold maxPtCond
          rw [holds_le, ptValue_rv, ptValue_rv, ptValue_var, ptValue_var]
          exact (modelValued_compatible c e).mpr hle
        change _ ↔ Formula.Realize ((_ ⊓ _) ⊔ (∼_ ⊓ _)) _
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_not]
        exact ⟨fun h => Or.inl ⟨hcond, h⟩, fun h => h.elim And.right (fun h2 => (h2.1 hcond).elim)⟩
      · obtain ⟨γ, hγ, hw⟩ := hrealE.form w
        refine ⟨γ, fun j => ?_, hw⟩
        obtain ⟨u, hu, hγj⟩ := hγ j
        refine ⟨u, fun t' ht' => ?_, hγj⟩
        have hcond : Holds ϖ (maxPtCond (Sum.inl (Sum.inl (Sum.inl 0)))
            (Sum.inl (Sum.inl (Sum.inl 1))))
            (Sum.elim (Sum.elim (vfAssign ![c, e])
              (Sum.elim (fun l => (w.val.1 l).val)
                (fun l => (w.val.2 (Fin.cast hrealE.arity.symm l)).val)))
              (fun _ : Fin 1 => t')) := by
          unfold maxPtCond
          rw [holds_le, ptValue_rv, ptValue_rv, ptValue_var, ptValue_var]
          exact (modelValued_compatible c e).mpr hle
        change Formula.Realize ((_ ⊓ _) ⊔ (∼_ ⊓ _)) _ ↔ _
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_not]
        exact (Iff.intro
          (fun h => h.elim And.right (fun h2 => (h2.1 hcond).elim))
          (fun h => Or.inl ⟨hcond, h⟩)).trans (hu t' ht')
    · have hEeq : E = c := ite_eq_right hle
      have hrealC := relabelParams_realizesIn_select hc ϖ C (0 : Fin 2) ![c, e] (H.code i)
        (by simpa only [Matrix.cons_val_zero, hEeq] using hreal i C (hsbox.trans hC))
      refine ⟨hrealC.arity, fun x t => ?_, fun w => ?_⟩
      · refine (hrealC.dom x t).trans ?_
        have hcond : ¬ Holds ϖ (maxPtCond (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1)))
            (Sum.elim (vfAssign ![c, e]) (Sum.elim (fun l => (x l).val) (fun l => (t l).val))) := by
          unfold maxPtCond
          rw [holds_le, ptValue_rv, ptValue_rv, ptValue_var, ptValue_var]
          exact mt (modelValued_compatible c e).mp hle
        change _ ↔ Formula.Realize ((_ ⊓ _) ⊔ (∼_ ⊓ _)) _
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_not]
        exact ⟨fun h => Or.inr ⟨hcond, h⟩, fun h => h.elim (fun h1 => (hcond h1.1).elim) And.right⟩
      · obtain ⟨γ, hγ, hw⟩ := hrealC.form w
        refine ⟨γ, fun j => ?_, hw⟩
        obtain ⟨u, hu, hγj⟩ := hγ j
        refine ⟨u, fun t' ht' => ?_, hγj⟩
        have hcond : ¬ Holds ϖ (maxPtCond (Sum.inl (Sum.inl (Sum.inl 0)))
            (Sum.inl (Sum.inl (Sum.inl 1))))
            (Sum.elim (Sum.elim (vfAssign ![c, e])
              (Sum.elim (fun l => (w.val.1 l).val)
                (fun l => (w.val.2 (Fin.cast hrealC.arity.symm l)).val)))
              (fun _ : Fin 1 => t')) := by
          unfold maxPtCond
          rw [holds_le, ptValue_rv, ptValue_rv, ptValue_var, ptValue_var]
          exact mt (modelValued_compatible c e).mp hle
        change Formula.Realize ((_ ⊓ _) ⊔ (∼_ ⊓ _)) _ ↔ _
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_not]
        exact (Iff.intro
          (fun h => h.elim (fun h1 => (hcond h1.1).elim) And.right)
          (fun h => Or.inr ⟨hcond, h⟩)).trans (hu t' ht')

/-! #### `indBall T 0 c` as a `KCCFamily` -/

def indBallZeroCode {p : ℕ} (cIdx : Fin p) (n : ℕ) : VFCode p 0 ((1 + n) + 0) :=
  ((relabelParams codeM (Sum.elim Fin.elim0 Fin.elim0)).prod
    (relabelParams (oPowCode n) (Sum.elim (fun _ => Sum.inl cIdx) Fin.elim0)) : VFCode p 0 (1 + n))

theorem indBallZeroCode_isQF {p : ℕ} (cIdx : Fin p) (n : ℕ) :
    (indBallZeroCode cIdx n).IsQF :=
  VFCode.prod_isQF (relabelParams_qf codeM_isQF _) (relabelParams_qf (oPowCode_isQF n) _)

def indBallZeroKCCFamily {p : ℕ} (cIdx : Fin p) (n : ℕ) : KCCFamily p n where
  r := 1
  k _ := 0
  ε _ := 1
  hε _ := Or.inl rfl
  code _ := indBallZeroCode cIdx n
  qf _ := indBallZeroCode_isQF cIdx n

theorem codeM_realizesIn_any {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (S : PaperBase M) (T : Setting M) (C : GammaGroundContext M)
    (hC : (T.C.base : Set M) ⊆ (C.real : Set M)) :
    codeM.RealizesIn hc C.base ϖ noParams
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (Bounded.maxObj T.hc (T.C.base : Set M)))) := by
  have h := codeM_realizes hc S ϖ
  refine ⟨rfl, h.dom, fun _ => ⟨Fin.elim0, fun j => j.elim0, ?_⟩⟩
  exact (show (∏ j : Fin 0, Fin.elim0 j : DiamondIntegral.Section2.Gamma M) = 1 from
    Finset.prod_of_isEmpty _).symm

theorem indBallZeroKCCFamily_representsAt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (S : PaperBase M) {p n : ℕ} (cIdx : Fin p) (z : Fin p → VF M)
    (T : Setting M) (hThc : T.hc = hc)
    (hc0 : z cIdx ≠ 0) (hcT : (z cIdx).val ∈ (T.C.base : Set M)) :
    (indBallZeroKCCFamily cIdx n).RepresentsAt hc ϖ z T
      (indBall T 0 (z cIdx) hc0 (fun _ => T.zero_mem_base) hcT) := by
  subst hThc
  let B₀ : DiamondCategory.VFObject (T.C.base : Set M) (1 + n) :=
    DiamondProduct.VFObject.product T.hc (Bounded.maxObj T.hc (T.C.base : Set M))
      (oPowObj T n (z cIdx) hc0 hcT)
  let B : DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + 0) := B₀
  let Fb : T.Fun (1 + n) := Quotient.mk _ (signedRep (r := 1) (fun _ => 0) (fun _ => 1) (fun _ => B))
  have happ0 (w : Fin (1 + n) → VF M) (y : Fin 0 → VF M) : Fin.append w y = w := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => i.elim0) j
    rw [Fin.append_left, Fin.castAdd_zero]
    rfl
  have hval (d : Fin 1 → VF M) (x : Fin n → VF M) :
      Setting.Fun.value T Fb (Fin.append d x) =
        if d 0 ∈ mmSet ∧ ∀ i, Valued.v (x i) < Valued.v (z cIdx) then 1 else 0 := by
    have hsum : Setting.Fun.value T Fb (Fin.append d x) =
        Bounded.valueAt T.hc (ModelValueGroup M) B (Fin.append d x) := by
      have hs := signedRep_sum (T := (T.C.base : Set M)) (n := 1 + n) (r := 1)
        (fun _ => 0) (fun _ => 1) (fun _ => B) (fun _ => Or.inl rfl)
        (fun W => Bounded.valueAt T.hc (ModelValueGroup M) W.2 (Fin.append d x))
      change ((signedRep _ _ _).pos.map _).sum - ((signedRep _ _ _).neg.map _).sum = _
      rw [hs, Fin.sum_univ_one, Int.cast_one, one_mul]
    rw [hsum]
    have hmem_iff (y : Fin 0 → VF M) (t : Fin B.labels → DiamondIntegral.Section2.RVInfinity M) :
        (Fin.append (Fin.append d x) y, t) ∈ B.carrier.carrier ↔
          d 0 ∈ mmSet ∧ ∀ i, Valued.v (x i) < Valued.v (z cIdx) := by
      rw [happ0 (Fin.append d x) y]
      change (Fin.append d x, t) ∈ (mixedProductDomain (Bounded.maxObj T.hc (T.C.base : Set M)).carrier
        (oPowObj T n (z cIdx) hc0 hcT).carrier).carrier ↔ _
      rw [mem_mixedProductDomain]
      have hl : (Fin.append d x ∘ Fin.castAdd n) = d := funext (Fin.append_left d x)
      have hr : (Fin.append d x ∘ Fin.natAdd 1) = x := funext (Fin.append_right d x)
      rw [hl, hr, oPowObj_mem]
      refine and_congr ?_ Iff.rfl
      change (1 : DiamondIntegral.Section2.Gamma M).val < DiamondIntegral.Section2.vfValue (d 0) ↔
        d 0 ∈ mmSet
      rfl
    by_cases hcond : d 0 ∈ mmSet ∧ ∀ i, Valued.v (x i) < Valued.v (z cIdx)
    · rw [ite_eq_left hcond]
      unfold Bounded.valueAt
      have hlab : (Bounded.fibreObject B (Fin.append d x)).labels =
          (Bounded.pointObject T.hc (Bounded.adjoinPt (T.C.base : Set M) (Fin.append d x))).labels := by
        change 0 + (oPowObj T n (z cIdx) hc0 hcT).labels = 0
        rw [zero_add, oPowObj_labels]
      have heq : Bounded.fibreObject B (Fin.append d x) =
          Bounded.pointObject T.hc (Bounded.adjoinPt (T.C.base : Set M) (Fin.append d x)) := by
        refine Bounded.obj_ext hlab ?_ ?_
        · rintro ⟨y, t⟩
          exact (hmem_iff y t).trans ⟨fun _ => Set.mem_univ _, fun _ => hcond⟩
        · rintro ⟨y, t⟩ hp _
          let dx : Fin (1 + n) → VF M := Fin.append d x
          change gammaMapValue B.form ⟨(Fin.append dx y, t), hp⟩ = 1
          have hp' : (dx, t) ∈ B₀.carrier.carrier := happ0 dx y ▸ hp
          have hkey : gammaMapValue B.form ⟨(Fin.append dx y, t), hp⟩ =
              gammaMapValue B₀.form ⟨(dx, t), hp'⟩ :=
            congrArg (gammaMapValue B₀.form) (Subtype.ext (Prod.ext (happ0 dx y) rfl))
          rw [hkey]
          change gammaMapValue (DiamondProduct.productForm T.hc
            (Bounded.maxObj T.hc (T.C.base : Set M)) (oPowObj T n (z cIdx) hc0 hcT))
            ⟨(dx, t), hp'⟩ = 1
          rw [DiamondProduct.productForm_value T.hc]
          rw [oPowObj_form T n (z cIdx) hc0 hcT
            ⟨_, ((mem_mixedProductDomain _ _ _).mp hp').2⟩]
          change (1 : DiamondIntegral.Section2.Gamma M) * 1 = 1
          exact mul_one 1
      have hcls1 : (Bounded.cls T.hc
          (Bounded.pointObject T.hc (Bounded.adjoinPt (T.C.base : Set M) (Fin.append d x))) :
          Bounded.KD T.hc (ModelValueGroup M) _) = 1 :=
        DiamondRing.ringClass_one _ _ _
      rw [heq, hcls1, map_one]
    · rw [ite_eq_right hcond]
      unfold Bounded.valueAt
      have hempty : (Bounded.fibreObject B (Fin.append d x)).carrier.carrier = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro ⟨y, t⟩ hp
        exact hcond ((hmem_iff y t).mp hp)
      rw [Bounded.cls_of_empty T.hc (ModelValueGroup M) _ hempty, map_zero]
  have hinv : FirstInv T mmSet Fb := by
    intro d d' x hdd'
    rw [hval d x, hval d' x]
    have hd_iff : d 0 ∈ mmSet ↔ d' 0 ∈ mmSet := by
      rw [mem_mmSet_iff, mem_mmSet_iff]
      have hlt : Valued.v (d 0 - d' 0) < 1 := (mem_mmSet_iff _).mp hdd'
      constructor
      · intro hd
        have he : d' 0 = d 0 - (d 0 - d' 0) := by ring
        rw [he]; exact (Valuation.map_sub _ _ _).trans_lt (max_lt hd hlt)
      · intro hd'
        have he : d 0 = d' 0 + (d 0 - d' 0) := by ring
        rw [he]; exact Valuation.map_add_lt _ hd' hlt
    by_cases hcond : d 0 ∈ mmSet ∧ ∀ i, Valued.v (x i) < Valued.v (z cIdx)
    · rw [ite_eq_left hcond, ite_eq_left ⟨hd_iff.mp hcond.1, hcond.2⟩]; exact Agr.one
    · have hcond' : ¬ (d' 0 ∈ mmSet ∧ ∀ i, Valued.v (x i) < Valued.v (z cIdx)) :=
        fun h => hcond ⟨hd_iff.mpr h.1, h.2⟩
      rw [ite_eq_right hcond, ite_eq_right hcond']; exact Agr.zero
  let F : IRep T n := ⟨Fb, hinv⟩
  refine ⟨fun _ => B, F, ?_, rfl, ?_⟩
  · refine ifn_ext fun x => ?_
    have hx_iff : (∀ i, Valued.v (x i - (0 : Fin n → VF M) i) < Valued.v (z cIdx)) ↔
        (∀ i, Valued.v (x i) < Valued.v (z cIdx)) := by
      simp only [Pi.zero_apply, sub_zero]
    by_cases hx : ∀ i, Valued.v (x i - (0 : Fin n → VF M) i) < Valued.v (z cIdx)
    · rw [valueKCC_indBall_mem 0 (z cIdx) hc0 _ hcT x hx, valueKCC_mk]
      have hx' := hx_iff.mp hx
      have hsl : lastSlice T Fb x = mmFun (ext0 T x) :=
        lastSlice_eq_of_agr _ x _ (fun d => by
          rw [hval d x]
          by_cases hd : d 0 ∈ mmSet
          · rw [ite_eq_left ⟨hd, hx'⟩, mmFun_value_mem _ hd]; exact Agr.one
          · rw [ite_eq_right (fun h => hd h.1), mmFun_value_not_mem _ hd]; exact Agr.zero)
      unfold kccAt
      convert map_one (Ideal.Quotient.mk (fnVOIdeal (ext0 T x))) using 2
      exact Subtype.ext hsl
    · rw [valueKCC_indBall_not_mem 0 (z cIdx) hc0 _ hcT x hx, valueKCC_mk]
      have hx' : ¬ ∀ i, Valued.v (x i) < Valued.v (z cIdx) := fun h => hx (hx_iff.mpr h)
      have hsl : lastSlice T Fb x = 0 :=
        lastSlice_zero_of_value (fun d => by
          rw [hval d x, ite_eq_right (fun h => hx' h.2)])
      unfold kccAt
      convert map_zero (Ideal.Quotient.mk (fnVOIdeal (ext0 T x))) using 2
      exact Subtype.ext hsl
  · intro _ C hC
    change ((relabelParams codeM (Sum.elim Fin.elim0 Fin.elim0)).prod
      (relabelParams (oPowCode n) (Sum.elim (fun _ => Sum.inl cIdx) Fin.elim0))).RealizesIn
      T.hc C.base ϖ (vfAssign z) (Corollary727.forgetMVF C T.hc (Bounded.extObj hC B₀))
    refine prod_realizesIn T.hc ϖ C hC ?_ ?_
    · have hM := codeM_realizesIn_any T.hc ϖ S T C hC
      have hcomp : vfAssign z ∘ (Sum.elim Fin.elim0 Fin.elim0 : Fin 0 ⊕ Fin 0 → Fin p ⊕ Fin 0) =
          noParams := by
        funext u; rcases u with j | j <;> exact j.elim0
      refine ⟨hM.arity, fun x t => ?_, fun w => ?_⟩
      · simpa only [relabelParams, AffineAux.holds_relabel, Sum.elim_comp_map, Function.comp_id,
          hcomp] using hM.dom x t
      · obtain ⟨γ, _, hw⟩ := hM.form w
        exact ⟨γ, fun j => j.elim0, hw⟩
    · exact relabelParams_realizesIn_select T.hc ϖ C cIdx z (oPowCode n)
        (oPowCode_realizesIn T.hc ϖ T n (z cIdx) hc0 hcT C hC)

/-! #### `restrictBox` on `KCCFamily` -/

def restrictBoxCode {p n k : ℕ} (eIdx : Fin p) (code : VFCode p 0 ((1 + n) + k)) :
    VFCode p 0 ((1 + n) + k) where
  m := code.m
  dom := code.dom ⊓ Formula.iInf fun j : Fin n =>
    PtTerm.le (PtTerm.rv (Term.var (Sum.inl (Sum.inl eIdx))))
      (PtTerm.rv (Term.var (Sum.inr (Sum.inl (Fin.castAdd k (Fin.natAdd 1 j))))))
  form := code.form

theorem restrictBoxCode_isQF {p n k : ℕ} (eIdx : Fin p) {code : VFCode p 0 ((1 + n) + k)}
    (hq : code.IsQF) : (restrictBoxCode eIdx code).IsQF :=
  ⟨hq.1.inf (isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF), hq.2⟩

def restrictBoxKCCFamily {p n : ℕ} (eIdx : Fin p) (H : KCCFamily p n) : KCCFamily p n where
  r := H.r
  k := H.k
  ε := H.ε
  hε := H.hε
  code i := restrictBoxCode eIdx (H.code i)
  qf i := restrictBoxCode_isQF eIdx (H.qf i)

theorem restrictBoxKCCFamily_representsAt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (ϖ : M) {p n : ℕ} (eIdx : Fin p) (H : KCCFamily p n) (z : Fin p → VF M)
    (T : Setting M) (f : IFn T n)
    (he0 : z eIdx ≠ 0) (heT : (z eIdx).val ∈ (T.C.base : Set M))
    (hH : H.RepresentsAt hc ϖ z T f) :
    (restrictBoxKCCFamily eIdx H).RepresentsAt hc ϖ z T
      (mulIFn T n f (cBox T (z eIdx) he0 heT)) := by
  obtain ⟨X, F, hF, hrep, hreal⟩ := hH
  have hrep' : F.1 = Quotient.mk _ (auxSignedRep H.k H.ε X) := hrep
  obtain ⟨Grep, hG1, hG2⟩ := irep_restrictBox (subset_refl (T.C.base : Set M)) F
    H.k H.ε X H.hε hrep' (z eIdx) he0 heT
  have hext (i : Fin H.r) : Bounded.extObj (subset_refl (T.C.base : Set M)) (X i) = X i :=
    Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)
  simp_rw [hext] at hG1
  refine ⟨fun i => restrictBoxObj T (z eIdx) he0 heT (X i), Grep, ?_, hG1, ?_⟩
  · rw [hG2, ifnBc_refl, hF, mulIFn_comm]
  · intro i C hC
    have hi := hreal i C hC
    refine ⟨hi.arity, fun x t => ?_, fun w => ?_⟩
    · change ((x, _) ∈ (X i).carrier.carrier ∧
        ∀ j : Fin n, Valued.v (x (Fin.castAdd (H.k i) (Fin.natAdd 1 j))) ≤ Valued.v (z eIdx)) ↔ _
      change _ ↔ Holds ϖ ((H.code i).dom ⊓ _) _
      rw [holds_and]
      refine and_congr (hi.dom x t) ?_
      simp only [holds_iInf, holds_le, ptValue_rv, ptValue_var, Sum.elim_inl, Sum.elim_inr,
        vfAssign]
      exact forall_congr' fun j =>
        (modelValued_compatible (x (Fin.castAdd (H.k i) (Fin.natAdd 1 j))) (z eIdx)).symm
    · exact hi.form ⟨w.val, w.property.1⟩

/-! #### `pieceFam` and `uniformDist_dist` -/

def pieceFamKCCFamily {n : ℕ} (H : KCCFamily 2 n) : KCCFamily 2 n :=
  restrictBoxKCCFamily (1 : Fin 2) (convKCCFamily H (indBallZeroKCCFamily (0 : Fin 2) n))

theorem pieceFamKCCFamily_representsAt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (S : PaperBase M) {n : ℕ} (H : KCCFamily 2 n)
    (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0)
    (f : IFn (sce (fourierSetting hc S) c e) n)
    (hH : H.RepresentsAt hc ϖ ![c, e] (sce (fourierSetting hc S) c e) f) :
    (pieceFamKCCFamily H).RepresentsAt hc ϖ ![c, e]
      (sce (fourierSetting hc S) c e) (pieceFam hc0 he f) := by
  let S₀ := fourierSetting hc S
  let Tce := sce S₀ c e
  have hcT : (![c, e] (0 : Fin 2)).val ∈ (Tce.C.base : Set M) := c_mem_sce S₀ c e
  have heT : (![c, e] (1 : Fin 2)).val ∈ (Tce.C.base : Set M) := e_mem_sce S₀ c e
  have hball := indBallZeroKCCFamily_representsAt (n := n) hc ϖ S (0 : Fin 2) ![c, e] Tce rfl hc0 hcT
  have hconv := convKCCFamily_representsAt hc ϖ S H (indBallZeroKCCFamily (0 : Fin 2) n)
    ![c, e] Tce rfl f _ hH hball
  exact restrictBoxKCCFamily_representsAt hc ϖ (1 : Fin 2) _ ![c, e] Tce _ he heT hconv

theorem uniformDist_dist_aux {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (S : PaperBase M) {n : ℕ}
    (h : AlmostInt (fourierSetting hc S) n) (H : KCCFamily 1 n)
    (hH : UniformAlmostInt hc ϖ S h H) :
    ∃ Hd : KCCFamily 2 n, UniformDist hc ϖ S h.dist Hd :=
  ⟨pieceFamKCCFamily (maxPtKCCFamily H), fun c e hc0 he =>
    pieceFamKCCFamily_representsAt hc ϖ S (maxPtKCCFamily H) c e hc0 he
      (h.regPiece c e hc0 he) (maxPtKCCFamily_representsAt hc ϖ S h H hH c e hc0 he)⟩

end DistPieces

end SpecializingHK.PaperIII.Section3.ClosureAux
