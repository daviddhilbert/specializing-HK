import SpecializingHK.PaperIII.Section6.Uniform61Aux2

/-!
# Auxiliary lemmas (part 3) for Paper III, Remark 6.1 (1), §3.4 and Proposition 3.7

Guard combinators on parameters over `𝕊_{E,ϖ}` and the local compatibility, invariance, coherence,
regular-distribution, and Fourier-transform identities used in Proposition 3.7 over `𝕊_{E,ϖ}`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language Filter MeasureTheory
open scoped ENNReal BigOperators
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section6

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat schwartzBruhat cube dot)
open SpecializingHK.PaperIII.Section3

/-! ### Part 1: Guard combinators and base-extension helper -/

section GuardCombinatorsE

theorem base_subset_settingAtE {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    {p : ℕ} (b : Fin p → VF M) :
    ((fourierSetting hc S).C.base : Set M) ⊆ ((settingAtE hc S b).C.base : Set M) :=
  ((fourierSetting hc S).base_le_extendVF b).1

theorem coord_mem_settingAtE {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    {p : ℕ} (b : Fin p → VF M) (j : Fin p) :
    (b j).val ∈ ((settingAtE hc S b).C.base : Set M) :=
  (fourierSetting hc S).extendVF_contains b j

theorem holds_inf_iff {M : Type} [LRV.Structure M] (ϖ : M) {α : Type}
    (φ ψ : LRVpt.Formula α) (s : α → M) :
    Holds ϖ (φ ⊓ ψ) s ↔ Holds ϖ φ s ∧ Holds ϖ ψ s :=
  Formula.realize_inf

theorem holdsAt_inf_iff (L : PointedLocalField) {p : ℕ}
    (φ ψ : LRVpt.Formula (Fin p ⊕ Fin 0)) (a : Fin p → L.carrier) :
    L.HoldsAt (φ ⊓ ψ) a Fin.elim0 ↔ L.HoldsAt φ a Fin.elim0 ∧ L.HoldsAt ψ a Fin.elim0 :=
  Formula.realize_inf

theorem holds_iInf_iff {M : Type} [LRV.Structure M] (ϖ : M) {ι α : Type} [Fintype ι]
    (φ : ι → LRVpt.Formula α) (s : α → M) :
    Holds ϖ (Formula.iInf φ) s ↔ ∀ i, Holds ϖ (φ i) s :=
  Formula.realize_iInf

theorem holdsAt_iInf_iff (L : PointedLocalField) {ι : Type} [Fintype ι] {p : ℕ}
    (φ : ι → LRVpt.Formula (Fin p ⊕ Fin 0)) (a : Fin p → L.carrier) :
    L.HoldsAt (Formula.iInf φ) a Fin.elim0 ↔ ∀ i, L.HoldsAt (φ i) a Fin.elim0 :=
  Formula.realize_iInf

theorem representsAt_extBase {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)} {ϖ : M} {p n : ℕ}
    {H : KCCFamily p n} {z : Fin p → VF M} {T U : Setting M}
    (hTU : (T.C.base : Set M) ⊆ U.C.base) {f : IFn T n}
    (hH : H.RepresentsAt hc ϖ z T f) :
    H.RepresentsAt hc ϖ z U (ifnBc hTU f) := by
  obtain ⟨X, F, hF, hrep, hreal⟩ := hH
  refine ⟨fun i => Bounded.extObj hTU (X i), irepBc hTU F, ?_, ?_, ?_⟩
  · rw [← ifnBc_mk hTU F, hF]
  · change funBc T U hTU F.1 = _
    rw [hrep, SchwartzFamiliesAux.funBc_signedRep]
  · intro i C hC
    rw [Bounded.extObj_comp]
    exact hreal i C (hTU.trans hC)

def leValParamE {p : ℕ} (a b : Fin p) : LRVpt.Formula (Fin p ⊕ Fin 0) :=
  PtTerm.le (PtTerm.rv (Term.var (Sum.inl b))) (PtTerm.rv (Term.var (Sum.inl a)))

theorem leValParamE_isQF {p : ℕ} (a b : Fin p) : (leValParamE a b).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem holds_leValParamE_model {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) {p : ℕ} (z : Fin p → VF M) (a b : Fin p) :
    Holds ϖ (leValParamE a b) (vfAssign z) ↔ Valued.v (z a) ≤ Valued.v (z b) := by
  change (PtTerm.le _ _).Realize (M := Pointed M ϖ) (vfAssign z) ↔ _
  rw [SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV',
    Term.realize_var, Term.realize_var]
  exact modelValued_compatible (z a) (z b)

theorem holdsAt_leValParamE_local (L : PointedLocalField) {p : ℕ}
    (z : Fin p → L.carrier) (a b : Fin p) :
    L.HoldsAt (leValParamE a b) z Fin.elim0 ↔ vL L.carrier (z a) ≤ vL L.carrier (z b) := by
  change (PtTerm.le _ _).Realize (M := Pointed L.K L.pt) (L.assign z Fin.elim0) ↔ _
  rw [SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV',
    Term.realize_var, Term.realize_var]
  change iLe (iRv (Sum.inl (z b) : L.K)) (iRv (Sum.inl (z a) : L.K)) ↔ _
  rw [ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvMap_eq,
    ACVFQE.Models.ConcreteValued.le_inr, _root_.RVCalc.vrv_rv, _root_.RVCalc.vrv_rv]

def eqValParamE {p : ℕ} (a b : Fin p) : LRVpt.Formula (Fin p ⊕ Fin 0) :=
  leValParamE a b ⊓ leValParamE b a

theorem eqValParamE_isQF {p : ℕ} (a b : Fin p) : (eqValParamE a b).IsQF :=
  (leValParamE_isQF a b).inf (leValParamE_isQF b a)

theorem holds_eqValParamE_model {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) {p : ℕ} (z : Fin p → VF M) (a b : Fin p) :
    Holds ϖ (eqValParamE a b) (vfAssign z) ↔ Valued.v (z a) = Valued.v (z b) :=
  Formula.realize_inf.trans
    ((and_congr (holds_leValParamE_model ϖ z a b) (holds_leValParamE_model ϖ z b a)).trans
      le_antisymm_iff.symm)

theorem holdsAt_eqValParamE_local (L : PointedLocalField) {p : ℕ}
    (z : Fin p → L.carrier) (a b : Fin p) :
    L.HoldsAt (eqValParamE a b) z Fin.elim0 ↔ vL L.carrier (z a) = vL L.carrier (z b) :=
  Formula.realize_inf.trans
    ((and_congr (holdsAt_leValParamE_local L z a b) (holdsAt_leValParamE_local L z b a)).trans
      le_antisymm_iff.symm)

def ltDiffParamE {p : ℕ} (x a c : Fin p) : LRVpt.Formula (Fin p ⊕ Fin 0) :=
  ∼ (PtTerm.le
    (PtTerm.rv (PtTerm.vfSub (Term.var (Sum.inl x)) (Term.var (Sum.inl a))))
    (PtTerm.rv (Term.var (Sum.inl c))))

theorem ltDiffParamE_isQF {p : ℕ} (x a c : Fin p) : (ltDiffParamE x a c).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF.not

private theorem realize_vfSub_var {K α : Type} [LRV.Structure K] (pt : K) (s : α → K)
    (x a : α) :
    (PtTerm.vfSub (Term.var x) (Term.var a)).realize (M := Pointed K pt) s =
      iVFAdd (s x) (iVFNeg (s a)) := by
  let negA : LRVpt.Term α := Term.func (Sum.inl Fn.vfNeg) ![Term.var a]
  let v : α → Pointed K pt := SpecializingHK.PaperI.Section2.Pointed.mk pt ∘ s
  have hneg : negA.realize (M := Pointed K pt) v = iVFNeg (s a) :=
    Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.vfNeg) (t := Term.var a) (v := v)
  have hadd : (PtTerm.vfSub (Term.var x) (Term.var a)).realize (M := Pointed K pt) v =
      iVFAdd (s x) (negA.realize (M := Pointed K pt) v) :=
    Term.realize_functions_apply₂ (L := LRVpt) (f := Sum.inl Fn.vfAdd)
      (t₁ := Term.var x) (t₂ := negA) (v := v)
  exact hadd.trans (congrArg (iVFAdd (s x)) hneg)

theorem holds_ltDiffParamE_model {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) {p : ℕ} (z : Fin p → VF M) (x a c : Fin p) :
    Holds ϖ (ltDiffParamE x a c) (vfAssign z) ↔ Valued.v (z x - z a) < Valued.v (z c) := by
  rw [ltDiffParamE, Holds, Formula.realize_not, SchwartzAux.realize_ptLe',
    SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV', realize_vfSub_var, Term.realize_var]
  have hsub : iVFAdd (z x).val (iVFNeg (z a).val) = (z x - z a).val := by
    rw [sub_eq_add_neg]; rfl
  change ¬ iLe (iRv (iVFAdd (z x).val (iVFNeg (z a).val))) (iRv (z c).val) ↔ _
  rw [hsub]
  exact (not_congr (modelValued_compatible (z c) (z x - z a))).trans not_le

theorem holdsAt_ltDiffParamE_local (L : PointedLocalField) {p : ℕ}
    (z : Fin p → L.carrier) (x a c : Fin p) :
    L.HoldsAt (ltDiffParamE x a c) z Fin.elim0 ↔
      vL L.carrier (z x - z a) < vL L.carrier (z c) := by
  rw [PointedLocalField.HoldsAt, ltDiffParamE, Holds, Formula.realize_not,
    SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV',
    realize_vfSub_var, Term.realize_var]
  change ¬ iLe (iRv (iVFAdd (Sum.inl (z x) : L.K) (iVFNeg (Sum.inl (z a) : L.K))))
      (iRv (Sum.inl (z c) : L.K)) ↔ _
  rw [ACVFQE.Models.ConcreteValued.vfNeg_eq, ACVFQE.Models.ConcreteValued.vfAdd_eq,
    ← sub_eq_add_neg, ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvMap_eq,
    ACVFQE.Models.ConcreteValued.le_inr, _root_.RVCalc.vrv_rv, _root_.RVCalc.vrv_rv, not_le]

def mulEqOneParamE {p : ℕ} (a b : Fin p) : LRVpt.Formula (Fin p ⊕ Fin 0) :=
  (UniformAux.vfMulT (Term.var (Sum.inl a)) (Term.var (Sum.inl b))).equal UniformAux.vfOneT

theorem mulEqOneParamE_isQF {p : ℕ} (a b : Fin p) : (mulEqOneParamE a b).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

theorem holds_mulEqOneParamE_model {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) {p : ℕ} (z : Fin p → VF M) (a b : Fin p) :
    Holds ϖ (mulEqOneParamE a b) (vfAssign z) ↔ z a * z b = 1 := by
  let FM := ambientField (K := M)
  rw [mulEqOneParamE, Holds, Formula.realize_equal,
    UniformAux.realize_vfMulT FM.pack ϖ (vfAssign z) (fun u v => (FM.mul u v).symm) rfl rfl,
    UniformAux.realize_vfOneT FM.pack ϖ (vfAssign z) FM.one.symm]
  exact Subtype.ext_iff.symm

theorem holdsAt_mulEqOneParamE_local (L : PointedLocalField) {p : ℕ}
    (z : Fin p → L.carrier) (a b : Fin p) :
    L.HoldsAt (mulEqOneParamE a b) z Fin.elim0 ↔ z a * z b = 1 := by
  rw [PointedLocalField.HoldsAt, mulEqOneParamE, Holds, Formula.realize_equal,
    UniformAux.realize_vfMulT (Sum.inl : L.carrier → L.K) L.pt (L.assign z Fin.elim0)
      (fun u v => ACVFQE.Models.ConcreteValued.vfMul_eq (vL L.carrier) u v) rfl rfl,
    UniformAux.realize_vfOneT (Sum.inl : L.carrier → L.K) L.pt (L.assign z Fin.elim0) rfl]
  exact ⟨Sum.inl.inj, congrArg Sum.inl⟩

def mulLeOneParamE {p : ℕ} (a b : Fin p) : LRVpt.Formula (Fin p ⊕ Fin 0) :=
  PtTerm.le PtTerm.rvOne (PtTerm.rv (UniformAux.vfMulT (Term.var (Sum.inl a)) (Term.var (Sum.inl b))))

theorem mulLeOneParamE_isQF {p : ℕ} (a b : Fin p) : (mulLeOneParamE a b).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem holds_mulLeOneParamE_model {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) {p : ℕ} (z : Fin p → VF M) (a b : Fin p) :
    Holds ϖ (mulLeOneParamE a b) (vfAssign z) ↔ Valued.v (z a) * Valued.v (z b) ≤ 1 := by
  let FM := ambientField (K := M)
  have hrv1 : (PtTerm.rvOne : LRVpt.Term (Fin p ⊕ Fin 0)).realize
      (M := Pointed M ϖ) (vfAssign z) = iRVOne := by
    change Structure.funMap (L := LRV) (M := M) Fn.rvOne
        (fun i : Fin 0 => (Fin.elim0 i : LRVpt.Term (Fin p ⊕ Fin 0)).realize
          (M := Pointed M ϖ) (vfAssign z)) =
      Structure.funMap (L := LRV) (M := M) Fn.rvOne Fin.elim0
    exact congrArg (Structure.funMap (L := LRV) (M := M) Fn.rvOne) (funext fun j => j.elim0)
  change (PtTerm.le _ _).Realize (M := Pointed M ϖ) (vfAssign z) ↔ _
  rw [SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', hrv1,
    UniformAux.realize_vfMulT FM.pack ϖ (vfAssign z) (fun u v => (FM.mul u v).symm) rfl rfl]
  have h1 : iRVOne = iRv (1 : VF M).val := (RVCalc.rv_one (inferInstance : M ⊨ Axioms.ACVF)).symm
  change iLe iRVOne (iRv (z a * z b).val) ↔ _
  rw [h1]
  refine (modelValued_compatible (z a * z b) (1 : VF M)).trans ?_
  rw [map_mul, map_one]

theorem holdsAt_mulLeOneParamE_local (L : PointedLocalField) {p : ℕ}
    (z : Fin p → L.carrier) (a b : Fin p) :
    L.HoldsAt (mulLeOneParamE a b) z Fin.elim0 ↔
      vL L.carrier (z a) * vL L.carrier (z b) ≤ 1 := by
  have hrv1 : (PtTerm.rvOne : LRVpt.Term (Fin p ⊕ Fin 0)).realize
      (M := Pointed L.K L.pt) (L.assign z Fin.elim0) = iRVOne := by
    change Structure.funMap (L := LRV) (M := L.K) Fn.rvOne
        (fun i : Fin 0 => (Fin.elim0 i : LRVpt.Term (Fin p ⊕ Fin 0)).realize
          (M := Pointed L.K L.pt) (L.assign z Fin.elim0)) =
      Structure.funMap (L := LRV) (M := L.K) Fn.rvOne Fin.elim0
    exact congrArg (Structure.funMap (L := LRV) (M := L.K) Fn.rvOne) (funext fun j => j.elim0)
  change (PtTerm.le _ _).Realize (M := Pointed L.K L.pt) (L.assign z Fin.elim0) ↔ _
  rw [SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', hrv1,
    UniformAux.realize_vfMulT (Sum.inl : L.carrier → L.K) L.pt (L.assign z Fin.elim0)
      (fun u v => ACVFQE.Models.ConcreteValued.vfMul_eq (vL L.carrier) u v) rfl rfl]
  change iLe (iRVOne : L.K) (iRv (Sum.inl (z a * z b) : L.K)) ↔ _
  rw [ACVFQE.Models.ConcreteValued.rvOne_eq, ACVFQE.Models.ConcreteValued.rvMap_eq,
    ACVFQE.Models.ConcreteValued.le_inr, _root_.RVCalc.vrv_rv, ACVFQE.Models.ConcreteValued.value_one,
    map_mul]

def inBoxParamsE {p n : ℕ} (eIdx : Fin p) (xIdx : Fin n → Fin p) :
    LRVpt.Formula (Fin p ⊕ Fin 0) :=
  Formula.iInf fun i => leValParamE (xIdx i) eIdx

theorem inBoxParamsE_isQF {p n : ℕ} (eIdx : Fin p) (xIdx : Fin n → Fin p) :
    (inBoxParamsE eIdx xIdx).IsQF :=
  isQF_iInf_E fun i => leValParamE_isQF (xIdx i) eIdx

theorem holds_inBoxParamsE_model {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) {p n : ℕ} (z : Fin p → VF M) (eIdx : Fin p) (xIdx : Fin n → Fin p) :
    Holds ϖ (inBoxParamsE eIdx xIdx) (vfAssign z) ↔ InBox (z eIdx) (z ∘ xIdx) :=
  Formula.realize_iInf.trans (forall_congr' fun i => holds_leValParamE_model ϖ z (xIdx i) eIdx)

theorem holdsAt_inBoxParamsE_local (L : PointedLocalField) {p n : ℕ}
    (z : Fin p → L.carrier) (eIdx : Fin p) (xIdx : Fin n → Fin p) (he : z eIdx ≠ 0) :
    L.HoldsAt (inBoxParamsE eIdx xIdx) z Fin.elim0 ↔ InBoxL (z eIdx) (z ∘ xIdx) :=
  (Formula.realize_iInf.trans (forall_congr' fun i =>
    holdsAt_leValParamE_local L z (xIdx i) eIdx)).trans (inBoxL_iff_vL he (z ∘ xIdx)).symm

def inBallParamsE {p n : ℕ} (aIdx bIdx : Fin n → Fin p) (cIdx : Fin p) :
    LRVpt.Formula (Fin p ⊕ Fin 0) :=
  Formula.iInf fun i => ltDiffParamE (bIdx i) (aIdx i) cIdx

theorem inBallParamsE_isQF {p n : ℕ} (aIdx bIdx : Fin n → Fin p) (cIdx : Fin p) :
    (inBallParamsE aIdx bIdx cIdx).IsQF :=
  isQF_iInf_E fun i => ltDiffParamE_isQF (bIdx i) (aIdx i) cIdx

theorem holds_inBallParamsE_model {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) {p n : ℕ} (z : Fin p → VF M) (aIdx bIdx : Fin n → Fin p) (cIdx : Fin p) :
    Holds ϖ (inBallParamsE aIdx bIdx cIdx) (vfAssign z) ↔
      ∀ i, Valued.v (z (bIdx i) - z (aIdx i)) < Valued.v (z cIdx) :=
  Formula.realize_iInf.trans (forall_congr' fun i =>
    holds_ltDiffParamE_model ϖ z (bIdx i) (aIdx i) cIdx)

theorem holdsAt_inBallParamsE_local (L : PointedLocalField) {p n : ℕ}
    (z : Fin p → L.carrier) (aIdx bIdx : Fin n → Fin p) (cIdx : Fin p) (hc : z cIdx ≠ 0) :
    L.HoldsAt (inBallParamsE aIdx bIdx cIdx) z Fin.elim0 ↔
      (z ∘ bIdx) ∈ cube L.carrier (z ∘ aIdx) (ordZ L.carrier (z cIdx)) :=
  (Formula.realize_iInf.trans (forall_congr' fun i =>
    holdsAt_ltDiffParamE_local L z (bIdx i) (aIdx i) cIdx)).trans
    (UniformAux.cube_mem_iff_vL_lt L.carrier (z ∘ aIdx) hc (z ∘ bIdx)).symm

end GuardCombinatorsE

/-! ### Part 2: Local identities for Proposition 3.7 (1)–(3) over `𝕊_{E,ϖ}` -/

section Prop37LocE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hU hS in
theorem compatLoc_E {n : ℕ} (h : AlmostInt (fourierSetting hc S) n)
    (H : KCCFamily 2 n)
    (hH : ∀ (e : VF M) (he : e ≠ 0),
      H.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩, e] (sbox (fourierSetting hc S) e) (h.piece e he)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
        ∀ (e e' : T.toPointedLocalField.carrier) (x : Fin n → T.toPointedLocalField.carrier),
          e ≠ 0 → e' ≠ 0 → InBoxL e x → InBoxL e' x →
          H.loc T.toPointedLocalField ψ ![T.theta, e] x =
            H.loc T.toPointedLocalField ψ ![T.theta, e'] x := by
  let p := 2 + n
  let iθ : Fin (1 + p) := Fin.castAdd p (0 : Fin 1)
  let ie : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (0 : Fin 2))
  let ie' : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (1 : Fin 2))
  let ix : Fin n → Fin (1 + p) := fun j => Fin.natAdd 1 (Fin.natAdd 2 j)
  let γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0) :=
    nonzeroParamE ie ⊓ nonzeroParamE ie' ⊓ inBoxParamsE ie ix ⊓ inBoxParamsE ie' ix
  have hγ : γ.IsQF :=
    (((nonzeroParamE_isQF ie).inf (nonzeroParamE_isQF ie')).inf
      (inBoxParamsE_isQF ie ix)).inf (inBoxParamsE_isQF ie' ix)
  let H₁ : KCCFamily (1 + p) 0 := (H.sliceParam (n := 0)).relabel (Fin.append ![iθ, ie] ix)
  let H₂ : KCCFamily (1 + p) 0 := (H.sliceParam (n := 0)).relabel (Fin.append ![iθ, ie'] ix)
  let f : (b : Fin p → VF M) → IFn (settingAtE hc S b) 0 := fun b =>
    if hb : b (Fin.castAdd n 0) ≠ 0 then
      kccToIFn0 (settingAtE hc S b)
        (valAt (h.on (settingAtE hc S b) (base_subset_settingAtE hc S b) (b (Fin.castAdd n 0)) hb
          (coord_mem_settingAtE hc S b _)) (fun j => b (Fin.natAdd 2 j)) (fun j => coord_mem_settingAtE hc S b _))
    else 0
  have hrep_at (q : Fin 2) (b : Fin p → VF M) (hq0 : b (Fin.castAdd n q) ≠ 0) :
      ((H.sliceParam (n := 0)).relabel
        (Fin.append ![iθ, Fin.natAdd 1 (Fin.castAdd n q)] ix)).RepresentsAt hc ϖ
        (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (kccToIFn0 (settingAtE hc S b)
          (valAt (h.on (settingAtE hc S b) (base_subset_settingAtE hc S b) (b (Fin.castAdd n q)) hq0
            (coord_mem_settingAtE hc S b _)) (fun j => b (Fin.natAdd 2 j)) (fun j => coord_mem_settingAtE hc S b _))) := by
    apply KCCFamily.relabel_representsAt
    have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] b ∘
        Fin.append ![iθ, Fin.natAdd 1 (Fin.castAdd n q)] ix =
        Fin.append ![⟨θ, hθ.iVF⟩, b (Fin.castAdd n q)] (fun j => b (Fin.natAdd 2 j)) := by
      funext u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · fin_cases j
        · simp [iθ, Fin.append_left]
        · simp [Fin.append_left, Fin.append_right]
      · simp [ix, Fin.append_right]
    rw [hcomp]
    exact H.evalAt_representsAt hc ϖ ![⟨θ, hθ.iVF⟩, b (Fin.castAdd n q)]
      (sbox_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _))
      (h.piece (b (Fin.castAdd n q)) hq0) (hH _ hq0)
      (fun j => b (Fin.natAdd 2 j)) (fun j => coord_mem_settingAtE hc S b _)
  have hγ_model (b : Fin p → VF M) (hb : Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b))) :
      b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 ∧
      InBox (b (Fin.castAdd n 0)) (fun j => b (Fin.natAdd 2 j)) ∧
      InBox (b (Fin.castAdd n 1)) (fun j => b (Fin.natAdd 2 j)) := by
    have ⟨h3, h4⟩ := (holds_inf_iff _ _ _ _).mp hb
    have ⟨h2, h3'⟩ := (holds_inf_iff _ _ _ _).mp h3
    have ⟨h1', h2'⟩ := (holds_inf_iff _ _ _ _).mp h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [ie, holds_nonzeroParamE_model, Fin.append_right] using h1'
    · simpa [ie', holds_nonzeroParamE_model, Fin.append_right] using h2'
    · simpa [ie, ix, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right] using h3'
    · simpa [ie', ix, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right] using h4
  obtain ⟨N, hN⟩ := proposition_3_5_family_indep_E hc D ϖ θ hU hθ S hS γ hγ f H₁ H₂
    (fun b hb => by
      obtain ⟨he0, _, _, _⟩ := hγ_model b hb
      dsimp only [f]
      rw [dite_eq_left he0]
      exact hrep_at 0 b he0)
    (fun b hb => by
      obtain ⟨he0, he'0, hbx, hbx'⟩ := hγ_model b hb
      dsimp only [f, AlmostInt.on]
      rw [dite_eq_left he0]
      have hcompat := h.compat (settingAtE hc S b) (base_subset_settingAtE hc S b)
        (b (Fin.castAdd n 0)) (b (Fin.castAdd n 1)) he0 he'0
        (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _) (fun j => b (Fin.natAdd 2 j))
        (fun j => coord_mem_settingAtE hc S b _) hbx hbx'
      rw [hcompat]
      exact hrep_at 1 b he'0)
  refine ⟨N, fun T hT ψ hψ e e' x he he' hxe hxe' => ?_⟩
  let b : Fin p → T.toPointedLocalField.carrier := Fin.append ![e, e'] x
  have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 := by
    refine (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ie, Fin.append_right, Fin.append_left] using he
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ie', Fin.append_right, Fin.append_left] using he'
    · rw [holdsAt_inBoxParamsE_local _ _ _ _ (by simpa [b, ie, Fin.append_right, Fin.append_left] using he)]
      simpa [b, ie, ix, Function.comp_def, Fin.append_right, Fin.append_left] using hxe
    · rw [holdsAt_inBoxParamsE_local _ _ _ _ (by simpa [b, ie', Fin.append_right, Fin.append_left] using he')]
      simpa [b, ie', ix, Function.comp_def, Fin.append_right, Fin.append_left] using hxe'
  have heq := hN T hT ψ hψ b hγT Fin.elim0
  have hL (q : Fin 2) (v : T.toPointedLocalField.carrier) (hv : b (Fin.castAdd n q) = v) :
      ((H.sliceParam (n := 0)).relabel
        (Fin.append ![iθ, Fin.natAdd 1 (Fin.castAdd n q)] ix)).loc
        T.toPointedLocalField ψ (Fin.append ![T.theta] b) Fin.elim0 =
      H.loc T.toPointedLocalField ψ ![T.theta, v] x := by
    rw [KCCFamily.relabel_loc]
    have hc1 : Fin.append ![T.theta] b ∘
        Fin.append ![iθ, Fin.natAdd 1 (Fin.castAdd n q)] ix =
        Fin.append ![T.theta, v] x := by
      funext u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · fin_cases j
        · simp [iθ, Fin.append_left]
        · simp [Fin.append_left, Fin.append_right, hv]
      · simp [b, ix, Fin.append_right]
    rw [hc1, KCCFamily.sliceParam_loc, append_elim0 x Fin.elim0]
  rw [hL 0 e (by simp [b, Fin.append_left]), hL 1 e' (by simp [b, Fin.append_left])] at heq
  exact heq

include hU hS in
theorem distCompatLoc_E {n : ℕ} (𝔇 : Dist (fourierSetting hc S) n)
    (H : KCCFamily 3 n)
    (hH : ∀ (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0),
      H.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩, c, e] (sce (fourierSetting hc S) c e) (𝔇.fam c e hc0 he)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
        ∀ (c c' e e' : T.toPointedLocalField.carrier) (a : Fin n → T.toPointedLocalField.carrier),
          c ≠ 0 → c' ≠ 0 → e ≠ 0 → e' ≠ 0 →
          ordZ T.toPointedLocalField.carrier c = ordZ T.toPointedLocalField.carrier c' →
          InBoxL e a → InBoxL e' a →
          H.loc T.toPointedLocalField ψ ![T.theta, c, e] a =
            H.loc T.toPointedLocalField ψ ![T.theta, c', e'] a := by
  let p := 4 + n
  let iθ : Fin (1 + p) := Fin.castAdd p (0 : Fin 1)
  let ic : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (0 : Fin 4))
  let ic' : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (1 : Fin 4))
  let ie : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (2 : Fin 4))
  let ie' : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (3 : Fin 4))
  let ia : Fin n → Fin (1 + p) := fun j => Fin.natAdd 1 (Fin.natAdd 4 j)
  let γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0) :=
    nonzeroParamE ic ⊓ nonzeroParamE ic' ⊓ nonzeroParamE ie ⊓ nonzeroParamE ie' ⊓
      eqValParamE ic ic' ⊓ inBoxParamsE ie ia ⊓ inBoxParamsE ie' ia
  have hγ : γ.IsQF :=
    ((((((nonzeroParamE_isQF ic).inf (nonzeroParamE_isQF ic')).inf
      (nonzeroParamE_isQF ie)).inf (nonzeroParamE_isQF ie')).inf
      (eqValParamE_isQF ic ic')).inf (inBoxParamsE_isQF ie ia)).inf (inBoxParamsE_isQF ie' ia)
  let H₁ : KCCFamily (1 + p) 0 := (H.sliceParam (n := 0)).relabel (Fin.append ![iθ, ic, ie] ia)
  let H₂ : KCCFamily (1 + p) 0 := (H.sliceParam (n := 0)).relabel (Fin.append ![iθ, ic', ie'] ia)
  let f : (b : Fin p → VF M) → IFn (settingAtE hc S b) 0 := fun b =>
    if hb : b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 2) ≠ 0 then
      kccToIFn0 (settingAtE hc S b)
        (valAt (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
          (𝔇.fam (b (Fin.castAdd n 0)) (b (Fin.castAdd n 2)) hb.1 hb.2))
          (fun j => b (Fin.natAdd 4 j)) (fun j => coord_mem_settingAtE hc S b _))
    else 0
  have hrep_at (qc qe : Fin 4) (b : Fin p → VF M)
      (hc0 : b (Fin.castAdd n qc) ≠ 0) (he0 : b (Fin.castAdd n qe) ≠ 0) :
      ((H.sliceParam (n := 0)).relabel
        (Fin.append ![iθ, Fin.natAdd 1 (Fin.castAdd n qc), Fin.natAdd 1 (Fin.castAdd n qe)] ia)).RepresentsAt
        hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (kccToIFn0 (settingAtE hc S b)
          (valAt (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
            (𝔇.fam (b (Fin.castAdd n qc)) (b (Fin.castAdd n qe)) hc0 he0))
            (fun j => b (Fin.natAdd 4 j)) (fun j => coord_mem_settingAtE hc S b _))) := by
    apply KCCFamily.relabel_representsAt
    have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] b ∘
        Fin.append ![iθ, Fin.natAdd 1 (Fin.castAdd n qc), Fin.natAdd 1 (Fin.castAdd n qe)] ia =
        Fin.append ![⟨θ, hθ.iVF⟩, b (Fin.castAdd n qc), b (Fin.castAdd n qe)]
          (fun j => b (Fin.natAdd 4 j)) := by
      funext u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · fin_cases j
        · simp [iθ, Fin.append_left]
        · simp [Fin.append_left, Fin.append_right]
        · simp [Fin.append_left, Fin.append_right]
      · simp [ia, Fin.append_right]
    rw [hcomp]
    exact H.evalAt_representsAt hc ϖ ![⟨θ, hθ.iVF⟩, b (Fin.castAdd n qc), b (Fin.castAdd n qe)]
      (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
      (𝔇.fam _ _ hc0 he0) (hH _ _ hc0 he0)
      (fun j => b (Fin.natAdd 4 j)) (fun j => coord_mem_settingAtE hc S b _)
  have hγ_model (b : Fin p → VF M) (hb : Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b))) :
      b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 ∧
      b (Fin.castAdd n 2) ≠ 0 ∧ b (Fin.castAdd n 3) ≠ 0 ∧
      Valued.v (b (Fin.castAdd n 0)) = Valued.v (b (Fin.castAdd n 1)) ∧
      InBox (b (Fin.castAdd n 2)) (fun j => b (Fin.natAdd 4 j)) ∧
      InBox (b (Fin.castAdd n 3)) (fun j => b (Fin.natAdd 4 j)) := by
    have ⟨h6, h7⟩ := (holds_inf_iff _ _ _ _).mp hb
    have ⟨h5, h6'⟩ := (holds_inf_iff _ _ _ _).mp h6
    have ⟨h4, h5'⟩ := (holds_inf_iff _ _ _ _).mp h5
    have ⟨h3, h4'⟩ := (holds_inf_iff _ _ _ _).mp h4
    have ⟨h2, h3'⟩ := (holds_inf_iff _ _ _ _).mp h3
    have ⟨h1', h2'⟩ := (holds_inf_iff _ _ _ _).mp h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ic, holds_nonzeroParamE_model, Fin.append_right] using h1'
    · simpa [ic', holds_nonzeroParamE_model, Fin.append_right] using h2'
    · simpa [ie, holds_nonzeroParamE_model, Fin.append_right] using h3'
    · simpa [ie', holds_nonzeroParamE_model, Fin.append_right] using h4'
    · simpa [ic, ic', holds_eqValParamE_model, Fin.append_right] using h5'
    · simpa [ie, ia, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right] using h6'
    · simpa [ie', ia, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right] using h7
  obtain ⟨N, hN⟩ := proposition_3_5_family_indep_E hc D ϖ θ hU hθ S hS γ hγ f H₁ H₂
    (fun b hb => by
      obtain ⟨hc0, _, he0, _, _, _, _⟩ := hγ_model b hb
      dsimp only [f]
      rw [dite_eq_left ⟨hc0, he0⟩]
      exact hrep_at 0 2 b hc0 he0)
    (fun b hb => by
      obtain ⟨hc0, hc'0, he0, he'0, hveq, hbx, hbx'⟩ := hγ_model b hb
      dsimp only [f]
      rw [dite_eq_left ⟨hc0, he0⟩]
      have hcompat := 𝔇.compat (settingAtE hc S b) (base_subset_settingAtE hc S b)
        (b (Fin.castAdd n 0)) (b (Fin.castAdd n 1)) (b (Fin.castAdd n 2)) (b (Fin.castAdd n 3))
        hc0 hc'0 he0 he'0 (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _)
        (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _) hveq
        (fun j => b (Fin.natAdd 4 j)) (fun j => coord_mem_settingAtE hc S b _) hbx hbx'
      rw [hcompat]
      exact hrep_at 1 3 b hc'0 he'0)
  refine ⟨N, fun T hT ψ hψ c c' e e' a hc0 hc'0 he0 he'0 hord hae hae' => ?_⟩
  let b : Fin p → T.toPointedLocalField.carrier := Fin.append ![c, c', e, e'] a
  have hv_eq : vL T.toPointedLocalField.carrier c = vL T.toPointedLocalField.carrier c' :=
    le_antisymm ((vL_le_iff hc0 hc'0).mpr hord.ge) ((vL_le_iff hc'0 hc0).mpr hord.le)
  have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 := by
    refine (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨
      (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩,
      ?_⟩, ?_⟩, ?_⟩
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ic, Fin.append_right, Fin.append_left] using hc0
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ic', Fin.append_right, Fin.append_left] using hc'0
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ie, Fin.append_right, Fin.append_left] using he0
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ie', Fin.append_right, Fin.append_left] using he'0
    · rw [holdsAt_eqValParamE_local]; simpa [b, ic, ic', Fin.append_right, Fin.append_left] using hv_eq
    · rw [holdsAt_inBoxParamsE_local _ _ _ _ (by simpa [b, ie, Fin.append_right, Fin.append_left] using he0)]
      simpa [b, ie, ia, Function.comp_def, Fin.append_right, Fin.append_left] using hae
    · rw [holdsAt_inBoxParamsE_local _ _ _ _ (by simpa [b, ie', Fin.append_right, Fin.append_left] using he'0)]
      simpa [b, ie', ia, Function.comp_def, Fin.append_right, Fin.append_left] using hae'
  have heq := hN T hT ψ hψ b hγT Fin.elim0
  have hL (qc qe : Fin 4) (vc ve : T.toPointedLocalField.carrier)
      (hvc : b (Fin.castAdd n qc) = vc) (hve : b (Fin.castAdd n qe) = ve) :
      ((H.sliceParam (n := 0)).relabel
        (Fin.append ![iθ, Fin.natAdd 1 (Fin.castAdd n qc), Fin.natAdd 1 (Fin.castAdd n qe)] ia)).loc
        T.toPointedLocalField ψ (Fin.append ![T.theta] b) Fin.elim0 =
      H.loc T.toPointedLocalField ψ ![T.theta, vc, ve] a := by
    rw [KCCFamily.relabel_loc]
    have hc1 : Fin.append ![T.theta] b ∘
        Fin.append ![iθ, Fin.natAdd 1 (Fin.castAdd n qc), Fin.natAdd 1 (Fin.castAdd n qe)] ia =
        Fin.append ![T.theta, vc, ve] a := by
      funext u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · fin_cases j
        · simp [iθ, Fin.append_left]
        · simp [Fin.append_left, Fin.append_right, hvc]
        · simp [Fin.append_left, Fin.append_right, hve]
      · simp [b, ia, Fin.append_right]
    rw [hc1, KCCFamily.sliceParam_loc, append_elim0 a Fin.elim0]
  rw [hL 0 2 c e (by simp [b, Fin.append_left]) (by simp [b, Fin.append_left]),
      hL 1 3 c' e' (by simp [b, Fin.append_left]) (by simp [b, Fin.append_left])] at heq
  exact heq

include hU hS in
theorem distInvLoc_E {n : ℕ} (𝔇 : Dist (fourierSetting hc S) n)
    (H : KCCFamily 3 n)
    (hH : ∀ (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0),
      H.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩, c, e] (sce (fourierSetting hc S) c e) (𝔇.fam c e hc0 he)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
        ∀ (c e : T.toPointedLocalField.carrier) (a b : Fin n → T.toPointedLocalField.carrier),
          c ≠ 0 → e ≠ 0 → InBoxL e a → InBoxL e b →
          b ∈ cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c) →
          H.loc T.toPointedLocalField ψ ![T.theta, c, e] a =
            H.loc T.toPointedLocalField ψ ![T.theta, c, e] b := by
  let p := 2 + (n + n)
  let iθ : Fin (1 + p) := Fin.castAdd p (0 : Fin 1)
  let ic : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd (n + n) (0 : Fin 2))
  let ie : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd (n + n) (1 : Fin 2))
  let ia : Fin n → Fin (1 + p) := fun j => Fin.natAdd 1 (Fin.natAdd 2 (Fin.castAdd n j))
  let ib : Fin n → Fin (1 + p) := fun j => Fin.natAdd 1 (Fin.natAdd 2 (Fin.natAdd n j))
  let γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0) :=
    nonzeroParamE ic ⊓ nonzeroParamE ie ⊓ inBoxParamsE ie ia ⊓ inBoxParamsE ie ib ⊓
      inBallParamsE ia ib ic
  have hγ : γ.IsQF :=
    ((((nonzeroParamE_isQF ic).inf (nonzeroParamE_isQF ie)).inf
      (inBoxParamsE_isQF ie ia)).inf (inBoxParamsE_isQF ie ib)).inf (inBallParamsE_isQF ia ib ic)
  let H₁ : KCCFamily (1 + p) 0 := (H.sliceParam (n := 0)).relabel (Fin.append ![iθ, ic, ie] ia)
  let H₂ : KCCFamily (1 + p) 0 := (H.sliceParam (n := 0)).relabel (Fin.append ![iθ, ic, ie] ib)
  let f : (z : Fin p → VF M) → IFn (settingAtE hc S z) 0 := fun z =>
    if hz : z (Fin.castAdd (n + n) 0) ≠ 0 ∧ z (Fin.castAdd (n + n) 1) ≠ 0 then
      kccToIFn0 (settingAtE hc S z)
        (valAt (ifnBc (sce_le (base_subset_settingAtE hc S z) (coord_mem_settingAtE hc S z _) (coord_mem_settingAtE hc S z _))
          (𝔇.fam (z (Fin.castAdd (n + n) 0)) (z (Fin.castAdd (n + n) 1)) hz.1 hz.2))
          (fun j => z (Fin.natAdd 2 (Fin.castAdd n j))) (fun j => coord_mem_settingAtE hc S z _))
    else 0
  have hrep_pt (idx : Fin n → Fin p) (z : Fin p → VF M)
      (hc0 : z (Fin.castAdd (n + n) 0) ≠ 0) (he0 : z (Fin.castAdd (n + n) 1) ≠ 0) :
      ((H.sliceParam (n := 0)).relabel (Fin.append ![iθ, ic, ie] (fun j => Fin.natAdd 1 (idx j)))).RepresentsAt
        hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] z) (settingAtE hc S z)
        (kccToIFn0 (settingAtE hc S z)
          (valAt (ifnBc (sce_le (base_subset_settingAtE hc S z) (coord_mem_settingAtE hc S z _) (coord_mem_settingAtE hc S z _))
            (𝔇.fam (z (Fin.castAdd (n + n) 0)) (z (Fin.castAdd (n + n) 1)) hc0 he0))
            (fun j => z (idx j)) (fun j => coord_mem_settingAtE hc S z _))) := by
    apply KCCFamily.relabel_representsAt
    have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] z ∘
        Fin.append ![iθ, ic, ie] (fun j => Fin.natAdd 1 (idx j)) =
        Fin.append ![⟨θ, hθ.iVF⟩, z (Fin.castAdd (n + n) 0), z (Fin.castAdd (n + n) 1)]
          (fun j => z (idx j)) := by
      funext u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · fin_cases j
        · simp [iθ, Fin.append_left]
        · simp [ic, Fin.append_left, Fin.append_right]
        · simp [ie, Fin.append_left, Fin.append_right]
      · simp [Fin.append_right]
    rw [hcomp]
    exact H.evalAt_representsAt hc ϖ
      ![⟨θ, hθ.iVF⟩, z (Fin.castAdd (n + n) 0), z (Fin.castAdd (n + n) 1)]
      (sce_le (base_subset_settingAtE hc S z) (coord_mem_settingAtE hc S z _) (coord_mem_settingAtE hc S z _))
      (𝔇.fam _ _ hc0 he0) (hH _ _ hc0 he0)
      (fun j => z (idx j)) (fun j => coord_mem_settingAtE hc S z _)
  have hγ_model (z : Fin p → VF M) (hz : Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] z))) :
      z (Fin.castAdd (n + n) 0) ≠ 0 ∧ z (Fin.castAdd (n + n) 1) ≠ 0 ∧
      InBox (z (Fin.castAdd (n + n) 1)) (fun j => z (Fin.natAdd 2 (Fin.castAdd n j))) ∧
      InBox (z (Fin.castAdd (n + n) 1)) (fun j => z (Fin.natAdd 2 (Fin.natAdd n j))) ∧
      ∀ j, Valued.v (z (Fin.natAdd 2 (Fin.natAdd n j)) - z (Fin.natAdd 2 (Fin.castAdd n j))) <
        Valued.v (z (Fin.castAdd (n + n) 0)) := by
    have ⟨h4, h5⟩ := (holds_inf_iff _ _ _ _).mp hz
    have ⟨h3, h4'⟩ := (holds_inf_iff _ _ _ _).mp h4
    have ⟨h2, h3'⟩ := (holds_inf_iff _ _ _ _).mp h3
    have ⟨h1', h2'⟩ := (holds_inf_iff _ _ _ _).mp h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [ic, holds_nonzeroParamE_model, Fin.append_right] using h1'
    · simpa [ie, holds_nonzeroParamE_model, Fin.append_right] using h2'
    · simpa [ie, ia, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right] using h3'
    · simpa [ie, ib, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right] using h4'
    · simpa [ia, ib, ic, holds_inBallParamsE_model, Fin.append_right] using h5
  obtain ⟨N, hN⟩ := proposition_3_5_family_indep_E hc D ϖ θ hU hθ S hS γ hγ f H₁ H₂
    (fun z hz => by
      obtain ⟨hc0, he0, _, _, _⟩ := hγ_model z hz
      dsimp only [f]
      rw [dite_eq_left ⟨hc0, he0⟩]
      exact hrep_pt (fun j => Fin.natAdd 2 (Fin.castAdd n j)) z hc0 he0)
    (fun z hz => by
      obtain ⟨hc0, he0, hba, hbb, hlt⟩ := hγ_model z hz
      dsimp only [f]
      rw [dite_eq_left ⟨hc0, he0⟩]
      have hinv := 𝔇.inv (settingAtE hc S z) (base_subset_settingAtE hc S z)
        (z (Fin.castAdd (n + n) 0)) (z (Fin.castAdd (n + n) 1)) hc0 he0
        (coord_mem_settingAtE hc S z _) (coord_mem_settingAtE hc S z _)
        (fun j => z (Fin.natAdd 2 (Fin.castAdd n j)))
        (fun j => z (Fin.natAdd 2 (Fin.natAdd n j)))
        (fun j => coord_mem_settingAtE hc S z _) (fun j => coord_mem_settingAtE hc S z _) hba hbb
        (fun j => by
          have h := hlt j
          rw [← neg_sub, Valuation.map_neg] at h
          exact h)
      rw [hinv]
      exact hrep_pt (fun j => Fin.natAdd 2 (Fin.natAdd n j)) z hc0 he0)
  refine ⟨N, fun T hT ψ hψ c e a b hc0 he0 hae hbe hba => ?_⟩
  let z : Fin p → T.toPointedLocalField.carrier := Fin.append ![c, e] (Fin.append a b)
  have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] z) Fin.elim0 := by
    refine (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨
      (holdsAt_inf_iff _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [holdsAt_nonzeroParamE_local]; simpa [z, ic, Fin.append_right, Fin.append_left] using hc0
    · rw [holdsAt_nonzeroParamE_local]; simpa [z, ie, Fin.append_right, Fin.append_left] using he0
    · rw [holdsAt_inBoxParamsE_local _ _ _ _ (by simpa [z, ie, Fin.append_right, Fin.append_left] using he0)]
      simpa [z, ie, ia, Function.comp_def, Fin.append_right, Fin.append_left] using hae
    · rw [holdsAt_inBoxParamsE_local _ _ _ _ (by simpa [z, ie, Fin.append_right, Fin.append_left] using he0)]
      have hzb : Fin.append ![T.theta] z ∘ ib = b :=
        funext fun j => by simp only [z, ib, Function.comp_def, Fin.append_right]
      have hze : Fin.append ![T.theta] z ie = e := by simp [z, ie, Fin.append_right, Fin.append_left]
      rw [hzb, hze]; exact hbe
    · rw [holdsAt_inBallParamsE_local _ _ _ _ _ (by simpa [z, ic, Fin.append_right, Fin.append_left] using hc0)]
      have hza : Fin.append ![T.theta] z ∘ ia = a :=
        funext fun j => by simp only [z, ia, Function.comp_def, Fin.append_right, Fin.append_left]
      have hzb : Fin.append ![T.theta] z ∘ ib = b :=
        funext fun j => by simp only [z, ib, Function.comp_def, Fin.append_right]
      have hzc : Fin.append ![T.theta] z ic = c := by simp [z, ic, Fin.append_right, Fin.append_left]
      rw [hza, hzb, hzc]; exact hba
  have heq := hN T hT ψ hψ z hγT Fin.elim0
  have hL (idx : Fin n → Fin (1 + p)) (u : Fin n → T.toPointedLocalField.carrier)
      (hu : ∀ j, Fin.append ![T.theta] z (idx j) = u j) :
      ((H.sliceParam (n := 0)).relabel (Fin.append ![iθ, ic, ie] idx)).loc
        T.toPointedLocalField ψ (Fin.append ![T.theta] z) Fin.elim0 =
      H.loc T.toPointedLocalField ψ ![T.theta, c, e] u := by
    rw [KCCFamily.relabel_loc]
    have hc1 : Fin.append ![T.theta] z ∘ Fin.append ![iθ, ic, ie] idx =
        Fin.append ![T.theta, c, e] u := by
      funext v
      refine Fin.addCases (fun j => ?_) (fun j => ?_) v
      · fin_cases j
        · simp [iθ, Fin.append_left]
        · simp [z, ic, Fin.append_left, Fin.append_right]
        · simp [z, ie, Fin.append_left, Fin.append_right]
      · simp [Fin.append_right, hu]
    rw [hc1, KCCFamily.sliceParam_loc, append_elim0 u Fin.elim0]
  rw [hL ia a (fun j => by simp only [z, ia, Fin.append_right, Fin.append_left]),
      hL ib b (fun j => by simp only [z, ib, Fin.append_right])] at heq
  exact heq

include hU hS in
theorem distCohLoc_E {n : ℕ} (𝔇 : Dist (fourierSetting hc S) n)
    (H : KCCFamily 3 n)
    (hH : ∀ (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0),
      H.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩, c, e] (sce (fourierSetting hc S) c e) (𝔇.fam c e hc0 he)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
        ∀ (c c' e : T.toPointedLocalField.carrier) (a : Fin n → T.toPointedLocalField.carrier),
          c ≠ 0 → c' ≠ 0 → e ≠ 0 →
          vL T.toPointedLocalField.carrier c' ≤ vL T.toPointedLocalField.carrier c →
          vL T.toPointedLocalField.carrier c ≤ vL T.toPointedLocalField.carrier e →
          InBoxL e a →
          ((dxMeasure T.toPointedLocalField.carrier n
              (cube T.toPointedLocalField.carrier 0 (ordZ T.toPointedLocalField.carrier c'))).toReal : ℂ) *
            H.loc T.toPointedLocalField ψ ![T.theta, c, e] a =
          ∫ x in cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c),
            H.loc T.toPointedLocalField ψ ![T.theta, c', e] x
              ∂(dxMeasure T.toPointedLocalField.carrier n) := by
  let p := 3 + n
  let iθ : Fin (1 + p) := Fin.castAdd p (0 : Fin 1)
  let ic : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (0 : Fin 3))
  let ic' : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (1 : Fin 3))
  let ie : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (2 : Fin 3))
  let ia : Fin n → Fin (1 + p) := fun j => Fin.natAdd 1 (Fin.natAdd 3 j)
  let γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0) :=
    nonzeroParamE ic ⊓ nonzeroParamE ic' ⊓ nonzeroParamE ie ⊓
      leValParamE ic' ic ⊓ leValParamE ic ie ⊓ inBoxParamsE ie ia
  have hγ : γ.IsQF :=
    (((((nonzeroParamE_isQF ic).inf (nonzeroParamE_isQF ic')).inf
      (nonzeroParamE_isQF ie)).inf (leValParamE_isQF ic' ic)).inf
      (leValParamE_isQF ic ie)).inf (inBoxParamsE_isQF ie ia)
  let α : LRVpt.Formula (Fin ((1 + p) + n) ⊕ Fin 0) :=
    inBallParamsE (fun j => Fin.castAdd n (ia j)) (Fin.natAdd (1 + p)) (Fin.castAdd n ic)
  have hα : α.IsQF := inBallParamsE_isQF _ _ _
  let F_int : KCCFamily (1 + p) n := (H.relabel ![iθ, ic', ie]).restrictBall ia ic
  let G_val : KCCFamily (1 + p) 0 :=
    ((H.sliceParam (n := 0)).relabel (Fin.append ![iθ, ic, ie] ia)).mulOPow n ic'
  let f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n := fun b =>
    if hb : b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 ∧ b (Fin.castAdd n 2) ≠ 0 then
      mulIFn (settingAtE hc S b) n
        (indBall (settingAtE hc S b) (fun j => b (Fin.natAdd 3 j)) (b (Fin.castAdd n 0))
          hb.1 (fun j => coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
        (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
          (𝔇.fam (b (Fin.castAdd n 1)) (b (Fin.castAdd n 2)) hb.2.1 hb.2.2))
    else 0
  let g : (b : Fin p → VF M) → IFn (settingAtE hc S b) 0 := fun b =>
    if hb : b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 ∧ b (Fin.castAdd n 2) ≠ 0 then
      toKCC (settingAtE hc S b) (oPow' (settingAtE hc S b) n (b (Fin.castAdd n 1)) hb.2.1
          (coord_mem_settingAtE hc S b _)) •
        kccToIFn0 (settingAtE hc S b)
          (valAt (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
            (𝔇.fam (b (Fin.castAdd n 0)) (b (Fin.castAdd n 2)) hb.1 hb.2.2))
            (fun j => b (Fin.natAdd 3 j)) (fun j => coord_mem_settingAtE hc S b _))
    else 0
  have hγ_model (b : Fin p → VF M) (hb : Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b))) :
      b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 ∧ b (Fin.castAdd n 2) ≠ 0 ∧
      Valued.v (b (Fin.castAdd n 1)) ≤ Valued.v (b (Fin.castAdd n 0)) ∧
      Valued.v (b (Fin.castAdd n 0)) ≤ Valued.v (b (Fin.castAdd n 2)) ∧
      InBox (b (Fin.castAdd n 2)) (fun j => b (Fin.natAdd 3 j)) := by
    have ⟨h5, h6⟩ := (holds_inf_iff _ _ _ _).mp hb
    have ⟨h4, h5'⟩ := (holds_inf_iff _ _ _ _).mp h5
    have ⟨h3, h4'⟩ := (holds_inf_iff _ _ _ _).mp h4
    have ⟨h2, h3'⟩ := (holds_inf_iff _ _ _ _).mp h3
    have ⟨h1', h2'⟩ := (holds_inf_iff _ _ _ _).mp h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ic, holds_nonzeroParamE_model, Fin.append_right] using h1'
    · simpa [ic', holds_nonzeroParamE_model, Fin.append_right] using h2'
    · simpa [ie, holds_nonzeroParamE_model, Fin.append_right] using h3'
    · simpa [ic', ic, holds_leValParamE_model, Fin.append_right] using h4'
    · simpa [ic, ie, holds_leValParamE_model, Fin.append_right] using h5'
    · simpa [ie, ia, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right] using h6
  obtain ⟨N, hN⟩ := proposition_3_5_5_family_integral_E hc D ϖ θ hU hθ S hS γ hγ α hα f
    (fun b hb => by
      obtain ⟨hc0, hc'0, he0, _, _, _⟩ := hγ_model b hb
      dsimp only [f]
      rw [dite_eq_left ⟨hc0, hc'0, he0⟩]
      have hset : {x : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))} =
          {x : Fin n → VF M | ∀ j, Valued.v (x j - b (Fin.natAdd 3 j)) < Valued.v (b (Fin.castAdd n 0))} := by
        ext x
        simp only [Set.mem_ofPred_eq, α, holds_inBallParamsE_model, Fin.append_left,
          Fin.append_right, ia, ic]
      rw [hset]
      exact mulIFn_indBall_mem_ifnAKCC _ _ hc0 _ _ _)
    g
    (fun b hb => by
      obtain ⟨hc0, hc'0, he0, hcc', hce, hba⟩ := hγ_model b hb
      dsimp only [f, g]
      rw [dite_eq_left ⟨hc0, hc'0, he0⟩, dite_eq_left ⟨hc0, hc'0, he0⟩,
        integralIFn_smul, integralIFn_kccToIFn0]
      exact 𝔇.coh (settingAtE hc S b) (base_subset_settingAtE hc S b)
        (b (Fin.castAdd n 0)) (b (Fin.castAdd n 1)) (b (Fin.castAdd n 2)) hc0 hc'0 he0
        (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _)
        (fun j => b (Fin.natAdd 3 j)) (fun j => coord_mem_settingAtE hc S b _) hcc' hba hce)
    F_int G_val
    (fun b hb => by
      obtain ⟨hc0, hc'0, he0, _, _, _⟩ := hγ_model b hb
      dsimp only [f, F_int]
      rw [dite_eq_left ⟨hc0, hc'0, he0⟩]
      have h1 : (H.relabel ![iθ, ic', ie]).RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b)
          (settingAtE hc S b)
          (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
            (𝔇.fam (b (Fin.castAdd n 1)) (b (Fin.castAdd n 2)) hc'0 he0)) := by
        apply KCCFamily.relabel_representsAt
        have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ ![iθ, ic', ie] =
            ![⟨θ, hθ.iVF⟩, b (Fin.castAdd n 1), b (Fin.castAdd n 2)] := by
          funext u; fin_cases u
          · simp [iθ, Fin.append_left]
          · simp [ic', Fin.append_right]
          · simp [ie, Fin.append_right]
        rw [hcomp]
        exact representsAt_extBase _ (hH _ _ hc'0 he0)
      have hr := KCCFamily.restrictBall_representsAt hc ϖ _ ia ic
        (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) _
        (by simpa [ic, Fin.append_right] using hc0)
        (fun j => by simpa [ia, Fin.append_right] using coord_mem_settingAtE hc S b (Fin.natAdd 3 j))
        (by simpa [ic, Fin.append_right] using coord_mem_settingAtE hc S b (Fin.castAdd n 0)) h1
      have ha_eq : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ ia = fun j => b (Fin.natAdd 3 j) := by
        funext j; simp [ia, Fin.append_right]
      have hc_eq : Fin.append ![⟨θ, hθ.iVF⟩] b ic = b (Fin.castAdd n 0) := by
        simp [ic, Fin.append_right]
      simpa only [ha_eq, hc_eq] using hr)
    (fun b hb => by
      obtain ⟨hc0, hc'0, he0, _, _, _⟩ := hγ_model b hb
      dsimp only [g, G_val]
      rw [dite_eq_left ⟨hc0, hc'0, he0⟩]
      have h1 : ((H.sliceParam (n := 0)).relabel (Fin.append ![iθ, ic, ie] ia)).RepresentsAt hc ϖ
          (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
          (kccToIFn0 (settingAtE hc S b)
            (valAt (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
              (𝔇.fam (b (Fin.castAdd n 0)) (b (Fin.castAdd n 2)) hc0 he0))
              (fun j => b (Fin.natAdd 3 j)) (fun j => coord_mem_settingAtE hc S b _))) := by
        apply KCCFamily.relabel_representsAt
        have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ Fin.append ![iθ, ic, ie] ia =
            Fin.append ![⟨θ, hθ.iVF⟩, b (Fin.castAdd n 0), b (Fin.castAdd n 2)]
              (fun j => b (Fin.natAdd 3 j)) := by
          funext u
          refine Fin.addCases (fun j => ?_) (fun j => ?_) u
          · fin_cases j
            · simp [iθ, Fin.append_left]
            · simp [ic, Fin.append_left, Fin.append_right]
            · simp [ie, Fin.append_left, Fin.append_right]
          · simp [ia, Fin.append_right]
        rw [hcomp]
        exact H.evalAt_representsAt hc ϖ
          ![⟨θ, hθ.iVF⟩, b (Fin.castAdd n 0), b (Fin.castAdd n 2)]
          (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
          (𝔇.fam _ _ hc0 he0) (hH _ _ hc0 he0)
          (fun j => b (Fin.natAdd 3 j)) (fun j => coord_mem_settingAtE hc S b _)
      have hm := KCCFamily.mulOPow_representsAt hc ϖ _ n ic'
        (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) rfl
        (by simpa [ic', Fin.append_right] using hc'0)
        (by simpa [ic', Fin.append_right] using coord_mem_settingAtE hc S b (Fin.castAdd n 1)) _ h1
      have hc'_eq : Fin.append ![⟨θ, hθ.iVF⟩] b ic' = b (Fin.castAdd n 1) := by
        simp [ic', Fin.append_right]
      simpa only [hc'_eq] using hm)
  refine ⟨N, fun T hT ψ hψ c c' e a hc0 hc'0 he0 hcc' hce hae => ?_⟩
  let b : Fin p → T.toPointedLocalField.carrier := Fin.append ![c, c', e] a
  have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 := by
    refine (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨
      (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ic, Fin.append_right, Fin.append_left] using hc0
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ic', Fin.append_right, Fin.append_left] using hc'0
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ie, Fin.append_right, Fin.append_left] using he0
    · rw [holdsAt_leValParamE_local]; simpa [b, ic', ic, Fin.append_right, Fin.append_left] using hcc'
    · rw [holdsAt_leValParamE_local]; simpa [b, ic, ie, Fin.append_right, Fin.append_left] using hce
    · rw [holdsAt_inBoxParamsE_local _ _ _ _ (by simpa [b, ie, Fin.append_right, Fin.append_left] using he0)]
      simpa [b, ie, ia, Function.comp_def, Fin.append_right, Fin.append_left] using hae
  have hint := hN T hT ψ hψ b hγT
  have hLHS : G_val.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) Fin.elim0 =
      ((dxMeasure T.toPointedLocalField.carrier n
        (cube T.toPointedLocalField.carrier 0 (ordZ T.toPointedLocalField.carrier c'))).toReal : ℂ) *
      H.loc T.toPointedLocalField ψ ![T.theta, c, e] a := by
    dsimp only [G_val]
    rw [KCCFamily.mulOPow_loc _ _ _ _ _ _ _ (by simpa [b, ic', Fin.append_right, Fin.append_left] using hc'0),
      KCCFamily.relabel_loc]
    have hc'1 : Fin.append ![T.theta] b ic' = c' := by simp [b, ic', Fin.append_right, Fin.append_left]
    have hcomp : Fin.append ![T.theta] b ∘ Fin.append ![iθ, ic, ie] ia =
        Fin.append ![T.theta, c, e] a := by
      funext u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · fin_cases j
        · simp [iθ, Fin.append_left]
        · simp [b, ic, Fin.append_left, Fin.append_right]
        · simp [b, ie, Fin.append_left, Fin.append_right]
      · simp [b, ia, Fin.append_right]
    rw [hc'1, hcomp, KCCFamily.sliceParam_loc, append_elim0 a Fin.elim0]
  have hset : {x : Fin n → T.toPointedLocalField.carrier |
      T.toPointedLocalField.HoldsAt α (Fin.append (Fin.append ![T.theta] b) x) Fin.elim0} =
      cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c) := by
    ext x
    simp only [Set.mem_ofPred_eq, α]
    rw [holdsAt_inBallParamsE_local _ _ _ _ _
      (by simpa [b, ic, Fin.append_left, Fin.append_right] using hc0)]
    have hc1 : Fin.append (Fin.append ![T.theta] b) x (Fin.castAdd n ic) = c := by
      simp [b, ic, Fin.append_left, Fin.append_right]
    have ha1 : Fin.append (Fin.append ![T.theta] b) x ∘ (fun j => Fin.castAdd n (ia j)) = a := by
      funext j; simp [b, ia, Fin.append_left, Fin.append_right]
    have hx1 : Fin.append (Fin.append ![T.theta] b) x ∘ Fin.natAdd (1 + p) = x := by
      funext j; simp [Fin.append_right]
    rw [hc1, ha1, hx1]
  rw [hLHS, hset] at hint
  rw [hint]
  refine setIntegral_congr_fun (UniformAux.measurableSet_cube _ _ _) fun x hx => ?_
  dsimp only [F_int]
  have ha1 : Fin.append ![T.theta] b ∘ ia = a := by
    funext j; simp [b, ia, Fin.append_right]
  have hc1 : Fin.append ![T.theta] b ic = c := by
    simp [b, ic, Fin.append_right, Fin.append_left]
  rw [KCCFamily.restrictBall_loc _ _ _ _ _ _ _ (by rw [hc1]; exact hc0) (by rw [ha1, hc1]; exact hx),
    KCCFamily.relabel_loc]
  have hcomp : Fin.append ![T.theta] b ∘ ![iθ, ic', ie] = ![T.theta, c', e] := by
    funext u; fin_cases u
    · simp [iθ, Fin.append_left]
    · simp [b, ic', Fin.append_right, Fin.append_left]
    · simp [b, ie, Fin.append_right, Fin.append_left]
  rw [hcomp]

include hU hS in
theorem regDistLoc_E {n : ℕ} (h : AlmostInt (fourierSetting hc S) n)
    (H : KCCFamily 2 n) (Hd : KCCFamily 3 n)
    (hH : ∀ (e : VF M) (he : e ≠ 0),
      H.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩, e] (sbox (fourierSetting hc S) e) (h.piece e he))
    (hHd : ∀ (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0),
      Hd.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩, c, e] (sce (fourierSetting hc S) c e)
        (h.dist.fam c e hc0 he)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
        ∀ (c e E : T.toPointedLocalField.carrier) (a : Fin n → T.toPointedLocalField.carrier),
          c ≠ 0 → e ≠ 0 → E ≠ 0 → InBoxL e a → InBoxL E a →
          vL T.toPointedLocalField.carrier c ≤ vL T.toPointedLocalField.carrier E →
          Hd.loc T.toPointedLocalField ψ ![T.theta, c, e] a =
            ∫ x in cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c),
              H.loc T.toPointedLocalField ψ ![T.theta, E] x
                ∂(dxMeasure T.toPointedLocalField.carrier n) := by
  let p := 3 + n
  let iθ : Fin (1 + p) := Fin.castAdd p (0 : Fin 1)
  let ic : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (0 : Fin 3))
  let ie : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (1 : Fin 3))
  let iE : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (2 : Fin 3))
  let ia : Fin n → Fin (1 + p) := fun j => Fin.natAdd 1 (Fin.natAdd 3 j)
  let γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0) :=
    nonzeroParamE ic ⊓ nonzeroParamE ie ⊓ nonzeroParamE iE ⊓
      inBoxParamsE ie ia ⊓ inBoxParamsE iE ia ⊓ leValParamE ic iE
  have hγ : γ.IsQF :=
    (((((nonzeroParamE_isQF ic).inf (nonzeroParamE_isQF ie)).inf
      (nonzeroParamE_isQF iE)).inf (inBoxParamsE_isQF ie ia)).inf
      (inBoxParamsE_isQF iE ia)).inf (leValParamE_isQF ic iE)
  let α : LRVpt.Formula (Fin ((1 + p) + n) ⊕ Fin 0) :=
    inBallParamsE (fun j => Fin.castAdd n (ia j)) (Fin.natAdd (1 + p)) (Fin.castAdd n ic)
  have hα : α.IsQF := inBallParamsE_isQF _ _ _
  let F_int : KCCFamily (1 + p) n := (H.relabel ![iθ, iE]).restrictBall ia ic
  let G_val : KCCFamily (1 + p) 0 :=
    (Hd.sliceParam (n := 0)).relabel (Fin.append ![iθ, ic, ie] ia)
  let f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n := fun b =>
    if hb : b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 ∧ b (Fin.castAdd n 2) ≠ 0 then
      mulIFn (settingAtE hc S b) n
        (indBall (settingAtE hc S b) (fun j => b (Fin.natAdd 3 j)) (b (Fin.castAdd n 0))
          hb.1 (fun j => coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
        (h.on (settingAtE hc S b) (base_subset_settingAtE hc S b) (b (Fin.castAdd n 2)) hb.2.2
          (coord_mem_settingAtE hc S b _))
    else 0
  let g : (b : Fin p → VF M) → IFn (settingAtE hc S b) 0 := fun b =>
    if hb : b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 ∧ b (Fin.castAdd n 2) ≠ 0 then
      kccToIFn0 (settingAtE hc S b)
        (valAt (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
          (h.dist.fam (b (Fin.castAdd n 0)) (b (Fin.castAdd n 1)) hb.1 hb.2.1))
          (fun j => b (Fin.natAdd 3 j)) (fun j => coord_mem_settingAtE hc S b _))
    else 0
  have hγ_model (b : Fin p → VF M) (hb : Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b))) :
      b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 ∧ b (Fin.castAdd n 2) ≠ 0 ∧
      InBox (b (Fin.castAdd n 1)) (fun j => b (Fin.natAdd 3 j)) ∧
      InBox (b (Fin.castAdd n 2)) (fun j => b (Fin.natAdd 3 j)) ∧
      Valued.v (b (Fin.castAdd n 0)) ≤ Valued.v (b (Fin.castAdd n 2)) := by
    have ⟨h5, h6⟩ := (holds_inf_iff _ _ _ _).mp hb
    have ⟨h4, h5'⟩ := (holds_inf_iff _ _ _ _).mp h5
    have ⟨h3, h4'⟩ := (holds_inf_iff _ _ _ _).mp h4
    have ⟨h2, h3'⟩ := (holds_inf_iff _ _ _ _).mp h3
    have ⟨h1', h2'⟩ := (holds_inf_iff _ _ _ _).mp h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ic, holds_nonzeroParamE_model, Fin.append_right] using h1'
    · simpa [ie, holds_nonzeroParamE_model, Fin.append_right] using h2'
    · simpa [iE, holds_nonzeroParamE_model, Fin.append_right] using h3'
    · simpa [ie, ia, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right] using h4'
    · simpa [iE, ia, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right] using h5'
    · simpa [ic, iE, holds_leValParamE_model, Fin.append_right] using h6
  obtain ⟨N, hN⟩ := proposition_3_5_5_family_integral_E hc D ϖ θ hU hθ S hS γ hγ α hα f
    (fun b hb => by
      obtain ⟨hc0, he0, hE0, _, _, _⟩ := hγ_model b hb
      dsimp only [f]
      rw [dite_eq_left ⟨hc0, he0, hE0⟩]
      have hset : {x : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))} =
          {x : Fin n → VF M | ∀ j, Valued.v (x j - b (Fin.natAdd 3 j)) < Valued.v (b (Fin.castAdd n 0))} := by
        ext x
        simp only [Set.mem_ofPred_eq, α, holds_inBallParamsE_model, Fin.append_left,
          Fin.append_right, ia, ic]
      rw [hset]
      exact mulIFn_indBall_mem_ifnAKCC _ _ hc0 _ _ _)
    g
    (fun b hb => by
      obtain ⟨hc0, he0, hE0, hae, haE, hcE⟩ := hγ_model b hb
      dsimp only [f, g]
      rw [dite_eq_left ⟨hc0, he0, hE0⟩, dite_eq_left ⟨hc0, he0, hE0⟩, integralIFn_kccToIFn0]
      exact UniformAux.almostInt_val_dist_anyBox h (settingAtE hc S b) (base_subset_settingAtE hc S b)
        (fun j => b (Fin.natAdd 3 j)) (fun j => coord_mem_settingAtE hc S b _)
        (b (Fin.castAdd n 0)) (b (Fin.castAdd n 1)) (b (Fin.castAdd n 2))
        hc0 he0 hE0 (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _) hae haE hcE)
    F_int G_val
    (fun b hb => by
      obtain ⟨hc0, he0, hE0, _, _, _⟩ := hγ_model b hb
      dsimp only [f, F_int]
      rw [dite_eq_left ⟨hc0, he0, hE0⟩]
      have h1 : (H.relabel ![iθ, iE]).RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b)
          (settingAtE hc S b)
          (h.on (settingAtE hc S b) (base_subset_settingAtE hc S b) (b (Fin.castAdd n 2)) hE0
            (coord_mem_settingAtE hc S b _)) := by
        apply KCCFamily.relabel_representsAt
        have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ ![iθ, iE] =
            ![⟨θ, hθ.iVF⟩, b (Fin.castAdd n 2)] := by
          funext u; fin_cases u
          · simp [iθ, Fin.append_left]
          · simp [iE, Fin.append_right]
        rw [hcomp]
        exact representsAt_extBase _ (hH _ hE0)
      have hr := KCCFamily.restrictBall_representsAt hc ϖ _ ia ic
        (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) _
        (by simpa [ic, Fin.append_right] using hc0)
        (fun j => by simpa [ia, Fin.append_right] using coord_mem_settingAtE hc S b (Fin.natAdd 3 j))
        (by simpa [ic, Fin.append_right] using coord_mem_settingAtE hc S b (Fin.castAdd n 0)) h1
      have ha_eq : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ ia = fun j => b (Fin.natAdd 3 j) := by
        funext j; simp [ia, Fin.append_right]
      have hc_eq : Fin.append ![⟨θ, hθ.iVF⟩] b ic = b (Fin.castAdd n 0) := by
        simp [ic, Fin.append_right]
      simpa only [ha_eq, hc_eq] using hr)
    (fun b hb => by
      obtain ⟨hc0, he0, hE0, _, _, _⟩ := hγ_model b hb
      dsimp only [g, G_val]
      rw [dite_eq_left ⟨hc0, he0, hE0⟩]
      apply KCCFamily.relabel_representsAt
      have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ Fin.append ![iθ, ic, ie] ia =
          Fin.append ![⟨θ, hθ.iVF⟩, b (Fin.castAdd n 0), b (Fin.castAdd n 1)]
            (fun j => b (Fin.natAdd 3 j)) := by
        funext u
        refine Fin.addCases (fun j => ?_) (fun j => ?_) u
        · fin_cases j
          · simp [iθ, Fin.append_left]
          · simp [ic, Fin.append_left, Fin.append_right]
          · simp [ie, Fin.append_left, Fin.append_right]
        · simp [ia, Fin.append_right]
      rw [hcomp]
      exact Hd.evalAt_representsAt hc ϖ
        ![⟨θ, hθ.iVF⟩, b (Fin.castAdd n 0), b (Fin.castAdd n 1)]
        (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
        (h.dist.fam _ _ hc0 he0) (hHd _ _ hc0 he0)
        (fun j => b (Fin.natAdd 3 j)) (fun j => coord_mem_settingAtE hc S b _))
  refine ⟨N, fun T hT ψ hψ c e E a hc0 he0 hE0 hae haE hcE => ?_⟩
  let b : Fin p → T.toPointedLocalField.carrier := Fin.append ![c, e, E] a
  have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 := by
    refine (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨
      (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ic, Fin.append_right, Fin.append_left] using hc0
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ie, Fin.append_right, Fin.append_left] using he0
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, iE, Fin.append_right, Fin.append_left] using hE0
    · rw [holdsAt_inBoxParamsE_local _ _ _ _ (by simpa [b, ie, Fin.append_right, Fin.append_left] using he0)]
      simpa [b, ie, ia, Function.comp_def, Fin.append_right, Fin.append_left] using hae
    · rw [holdsAt_inBoxParamsE_local _ _ _ _ (by simpa [b, iE, Fin.append_right, Fin.append_left] using hE0)]
      simpa [b, iE, ia, Function.comp_def, Fin.append_right, Fin.append_left] using haE
    · rw [holdsAt_leValParamE_local]; simpa [b, ic, iE, Fin.append_right, Fin.append_left] using hcE
  have hint := hN T hT ψ hψ b hγT
  have hLHS : G_val.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) Fin.elim0 =
      Hd.loc T.toPointedLocalField ψ ![T.theta, c, e] a := by
    dsimp only [G_val]
    rw [KCCFamily.relabel_loc]
    have hcomp : Fin.append ![T.theta] b ∘ Fin.append ![iθ, ic, ie] ia =
        Fin.append ![T.theta, c, e] a := by
      funext u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · fin_cases j
        · simp [iθ, Fin.append_left]
        · simp [b, ic, Fin.append_left, Fin.append_right]
        · simp [b, ie, Fin.append_left, Fin.append_right]
      · simp [b, ia, Fin.append_right]
    rw [hcomp, KCCFamily.sliceParam_loc, append_elim0 a Fin.elim0]
  have hset : {x : Fin n → T.toPointedLocalField.carrier |
      T.toPointedLocalField.HoldsAt α (Fin.append (Fin.append ![T.theta] b) x) Fin.elim0} =
      cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c) := by
    ext x
    simp only [Set.mem_ofPred_eq, α]
    rw [holdsAt_inBallParamsE_local _ _ _ _ _
      (by simpa [b, ic, Fin.append_left, Fin.append_right] using hc0)]
    have hc1 : Fin.append (Fin.append ![T.theta] b) x (Fin.castAdd n ic) = c := by
      simp [b, ic, Fin.append_left, Fin.append_right]
    have ha1 : Fin.append (Fin.append ![T.theta] b) x ∘ (fun j => Fin.castAdd n (ia j)) = a := by
      funext j; simp [b, ia, Fin.append_left, Fin.append_right]
    have hx1 : Fin.append (Fin.append ![T.theta] b) x ∘ Fin.natAdd (1 + p) = x := by
      funext j; simp [Fin.append_right]
    rw [hc1, ha1, hx1]
  rw [hLHS, hset] at hint
  rw [hint]
  refine setIntegral_congr_fun (UniformAux.measurableSet_cube _ _ _) fun x hx => ?_
  dsimp only [F_int]
  have ha1 : Fin.append ![T.theta] b ∘ ia = a := by funext j; simp [b, ia, Fin.append_right]
  have hc1 : Fin.append ![T.theta] b ic = c := by simp [b, ic, Fin.append_right, Fin.append_left]
  rw [KCCFamily.restrictBall_loc _ _ _ _ _ _ _ (by rw [hc1]; exact hc0) (by rw [ha1, hc1]; exact hx),
    KCCFamily.relabel_loc]
  have hcomp : Fin.append ![T.theta] b ∘ ![iθ, iE] = ![T.theta, E] := by
    funext u; fin_cases u
    · simp [iθ, Fin.append_left]
    · simp [b, iE, Fin.append_right, Fin.append_left]
  rw [hcomp]

include hU hS in
theorem fourierDistLoc_E {n : ℕ} (𝔇 : Dist (fourierSetting hc S) n)
    (H Hhat : KCCFamily 3 n)
    (hH : ∀ (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0),
      H.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩, c, e] (sce (fourierSetting hc S) c e) (𝔇.fam c e hc0 he))
    (hHhat : ∀ (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0),
      Hhat.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩, c, e] (sce (fourierSetting hc S) c e)
        ((fourierDist 𝔇).fam c e hc0 he)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
        ∀ (c e r : T.toPointedLocalField.carrier) (a : Fin n → T.toPointedLocalField.carrier),
          c ≠ 0 → e ≠ 0 → r ≠ 0 → InBoxL e a →
          vL T.toPointedLocalField.carrier r * vL T.toPointedLocalField.carrier c ≤ 1 →
          (∀ i, vL T.toPointedLocalField.carrier r * vL T.toPointedLocalField.carrier (a i) ≤ 1) →
          ((dxMeasure T.toPointedLocalField.carrier n
              (cube T.toPointedLocalField.carrier 0 (ordZ T.toPointedLocalField.carrier r))).toReal : ℂ) *
            Hhat.loc T.toPointedLocalField ψ ![T.theta, c, e] a =
          ((dxMeasure T.toPointedLocalField.carrier n
              (cube T.toPointedLocalField.carrier 0 (ordZ T.toPointedLocalField.carrier c))).toReal : ℂ) *
            ∫ y in {y : Fin n → T.toPointedLocalField.carrier |
                ∀ i, vL T.toPointedLocalField.carrier (y i) ≤
                  vL T.toPointedLocalField.carrier c⁻¹},
              ψ (dot T.toPointedLocalField.carrier a y) *
                H.loc T.toPointedLocalField ψ ![T.theta, r, c⁻¹] y
                ∂(dxMeasure T.toPointedLocalField.carrier n) := by
  let p := 4 + n
  let iθ : Fin (1 + p) := Fin.castAdd p (0 : Fin 1)
  let ic : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (0 : Fin 4))
  let icInv : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (1 : Fin 4))
  let ie : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (2 : Fin 4))
  let ir : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (3 : Fin 4))
  let ia : Fin n → Fin (1 + p) := fun j => Fin.natAdd 1 (Fin.natAdd 4 j)
  let γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0) :=
    mulEqOneParamE ic icInv ⊓ nonzeroParamE ie ⊓ nonzeroParamE ir ⊓
      inBoxParamsE ie ia ⊓ mulLeOneParamE ir ic ⊓
      Formula.iInf (fun j => mulLeOneParamE ir (ia j))
  have hγ : γ.IsQF :=
    (((((mulEqOneParamE_isQF ic icInv).inf (nonzeroParamE_isQF ie)).inf
      (nonzeroParamE_isQF ir)).inf (inBoxParamsE_isQF ie ia)).inf
      (mulLeOneParamE_isQF ir ic)).inf (isQF_iInf_E fun j => mulLeOneParamE_isQF ir (ia j))
  let α : LRVpt.Formula (Fin ((1 + p) + n) ⊕ Fin 0) :=
    inBoxParamsE (Fin.castAdd n icInv) (Fin.natAdd (1 + p))
  have hα : α.IsQF := inBoxParamsE_isQF _ _
  let H_box : KCCFamily (1 + p) n :=
    ClosureAux.restrictBoxKCCFamily icInv (H.relabel ![iθ, ir, icInv])
  let F_int : KCCFamily (1 + p) n := (H_box.twist ia).mulOPow n ic
  let G_val : KCCFamily (1 + p) 0 :=
    ((Hhat.sliceParam (n := 0)).relabel (Fin.append ![iθ, ic, ie] ia)).mulOPow n ir
  let f_box : (b : Fin p → VF M) → IFn (settingAtE hc S b) n := fun b =>
    if hb : b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 ∧ b (Fin.castAdd n 3) ≠ 0 then
      mulIFn (settingAtE hc S b) n
        (cBox (settingAtE hc S b) (b (Fin.castAdd n 1)) hb.2.1 (coord_mem_settingAtE hc S b _))
        (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
          (𝔇.fam (b (Fin.castAdd n 3)) (b (Fin.castAdd n 1)) hb.2.2 hb.2.1))
    else 0
  let f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n := fun b =>
    if hb : b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 ∧ b (Fin.castAdd n 3) ≠ 0 then
      toKCC (settingAtE hc S b) (oPow' (settingAtE hc S b) n (b (Fin.castAdd n 0)) hb.1
          (coord_mem_settingAtE hc S b _)) •
        twistIFn (settingAtE hc S b) (fun j => b (Fin.natAdd 4 j)) (fun j => coord_mem_settingAtE hc S b _)
          (mulIFn (settingAtE hc S b) n
            (cBox (settingAtE hc S b) (b (Fin.castAdd n 1)) hb.2.1 (coord_mem_settingAtE hc S b _))
            (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
              (𝔇.fam (b (Fin.castAdd n 3)) (b (Fin.castAdd n 1)) hb.2.2 hb.2.1)))
    else 0
  let g : (b : Fin p → VF M) → IFn (settingAtE hc S b) 0 := fun b =>
    if hb : b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 2) ≠ 0 ∧ b (Fin.castAdd n 3) ≠ 0 then
      toKCC (settingAtE hc S b) (oPow' (settingAtE hc S b) n (b (Fin.castAdd n 3)) hb.2.2
          (coord_mem_settingAtE hc S b _)) •
        kccToIFn0 (settingAtE hc S b)
          (valAt (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
            ((fourierDist 𝔇).fam (b (Fin.castAdd n 0)) (b (Fin.castAdd n 2)) hb.1 hb.2.1))
            (fun j => b (Fin.natAdd 4 j)) (fun j => coord_mem_settingAtE hc S b _))
    else 0
  have hγ_model (b : Fin p → VF M) (hb : Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b))) :
      b (Fin.castAdd n 0) * b (Fin.castAdd n 1) = 1 ∧
      b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) = (b (Fin.castAdd n 0))⁻¹ ∧
      b (Fin.castAdd n 1) ≠ 0 ∧ b (Fin.castAdd n 2) ≠ 0 ∧ b (Fin.castAdd n 3) ≠ 0 ∧
      InBox (b (Fin.castAdd n 2)) (fun j => b (Fin.natAdd 4 j)) ∧
      Valued.v (b (Fin.castAdd n 3)) * Valued.v (b (Fin.castAdd n 0)) ≤ 1 ∧
      ∀ j, Valued.v (b (Fin.castAdd n 3)) * Valued.v (b (Fin.natAdd 4 j)) ≤ 1 := by
    have ⟨h5, h6⟩ := (holds_inf_iff _ _ _ _).mp hb
    have ⟨h4, h5'⟩ := (holds_inf_iff _ _ _ _).mp h5
    have ⟨h3, h4'⟩ := (holds_inf_iff _ _ _ _).mp h4
    have ⟨h2, h3'⟩ := (holds_inf_iff _ _ _ _).mp h3
    have ⟨h1', h2'⟩ := (holds_inf_iff _ _ _ _).mp h2
    have hmul : b (Fin.castAdd n 0) * b (Fin.castAdd n 1) = 1 := by
      simpa [ic, icInv, holds_mulEqOneParamE_model, Fin.append_right] using h1'
    have hc0 : b (Fin.castAdd n 0) ≠ 0 := left_ne_zero_of_mul_eq_one hmul
    have hcInv : b (Fin.castAdd n 1) = (b (Fin.castAdd n 0))⁻¹ := by
      rw [← mul_one (b (Fin.castAdd n 0))⁻¹, ← hmul, inv_mul_cancel_left₀ hc0]
    have hcInv0 : b (Fin.castAdd n 1) ≠ 0 := right_ne_zero_of_mul_eq_one hmul
    refine ⟨hmul, hc0, hcInv, hcInv0, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ie, holds_nonzeroParamE_model, Fin.append_right] using h2'
    · simpa [ir, holds_nonzeroParamE_model, Fin.append_right] using h3'
    · simpa [ie, ia, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right] using h4'
    · simpa [ir, ic, holds_mulLeOneParamE_model, Fin.append_right] using h5'
    · intro j
      have hj := (holds_iInf_iff _ _ _).mp h6 j
      simpa [ir, ia, holds_mulLeOneParamE_model, Fin.append_right] using hj
  have hHbox_rep : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H_box.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f_box b) := by
    intro b hb
    obtain ⟨_, hc0, _, hcInv0, _, hr0, _, _, _⟩ := hγ_model b hb
    dsimp only [f_box, H_box]
    rw [dite_eq_left ⟨hc0, hcInv0, hr0⟩]
    have hsub : (H.relabel ![iθ, ir, icInv]).RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b)
        (settingAtE hc S b)
        (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
          (𝔇.fam (b (Fin.castAdd n 3)) (b (Fin.castAdd n 1)) hr0 hcInv0)) := by
      apply KCCFamily.relabel_representsAt
      have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ ![iθ, ir, icInv] =
          ![⟨θ, hθ.iVF⟩, b (Fin.castAdd n 3), b (Fin.castAdd n 1)] := by
        funext u; fin_cases u
        · simp [iθ, Fin.append_left]
        · simp [ir, Fin.append_right]
        · simp [icInv, Fin.append_right]
      rw [hcomp]
      exact representsAt_extBase _ (hH _ _ hr0 hcInv0)
    have hrb := ClosureAux.restrictBoxKCCFamily_representsAt hc ϖ icInv
      (H.relabel ![iθ, ir, icInv]) (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) _
      (by simpa [icInv, Fin.append_right] using hcInv0)
      (by simpa [icInv, Fin.append_right] using coord_mem_settingAtE hc S b (Fin.castAdd n 1))
      hsub
    have hcInv_eq : Fin.append ![⟨θ, hθ.iVF⟩] b icInv = b (Fin.castAdd n 1) := by
      simp [icInv, Fin.append_right]
    rw [mulIFn_comm]
    simpa only [hcInv_eq] using hrb
  obtain ⟨N₁, hInt⟩ := proposition_3_5_5_family_integral_E hc D ϖ θ hU hθ S hS γ hγ α hα f
    (fun b hb => by
      obtain ⟨_, hc0, _, hcInv0, _, hr0, _, _, _⟩ := hγ_model b hb
      dsimp only [f]
      rw [dite_eq_left ⟨hc0, hcInv0, hr0⟩]
      have hset : {y : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) y))} =
          {y : Fin n → VF M | InBox (b (Fin.castAdd n 1)) y} := by
        ext y
        simp only [Set.mem_ofPred_eq, α, holds_inBoxParamsE_model, Function.comp_def,
          Fin.append_left, Fin.append_right, icInv]
      rw [hset]
      exact smul_twist_mulIFn_cBox_mem_ifnAKCC _ _ _ hcInv0 _ _ _)
    g
    (fun b hb => by
      obtain ⟨_, hc0, hcInv, hcInv0, he0, hr0, hae, hrc, hra⟩ := hγ_model b hb
      dsimp only [f, g]
      rw [dite_eq_left ⟨hc0, he0, hr0⟩, dite_eq_left ⟨hc0, hcInv0, hr0⟩,
        integralIFn_smul, integralIFn_smul, integralIFn_kccToIFn0]
      have hft := UniformAux.fourierDist_val_eq_oPow_twist 𝔇 (settingAtE hc S b)
        (base_subset_settingAtE hc S b) (fun j => b (Fin.natAdd 4 j)) (fun j => coord_mem_settingAtE hc S b _)
        (b (Fin.castAdd n 0)) (b (Fin.castAdd n 2)) (b (Fin.castAdd n 3)) hc0 he0 hr0
        (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _) hae hrc hra
      have hcongr_gen : ∀ (u v : VF M) (_ : u = v) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
          (huB : u.val ∈ ((settingAtE hc S b).C.base : Set M))
          (hvB : v.val ∈ ((settingAtE hc S b).C.base : Set M)),
          mulIFn (settingAtE hc S b) n
            (cBox (settingAtE hc S b) u hu0 huB)
            (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) huB)
              (𝔇.fam (b (Fin.castAdd n 3)) u hr0 hu0)) =
          mulIFn (settingAtE hc S b) n
            (cBox (settingAtE hc S b) v hv0 hvB)
            (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) hvB)
              (𝔇.fam (b (Fin.castAdd n 3)) v hr0 hv0)) := by
        rintro u _ rfl hu0 _ huB _; rfl
      rw [← hcongr_gen (b (Fin.castAdd n 0))⁻¹ (b (Fin.castAdd n 1)) hcInv.symm
        (inv_ne_zero hc0) hcInv0 (base_inv (coord_mem_settingAtE hc S b _))
        (coord_mem_settingAtE hc S b _)]
      exact hft)
    F_int G_val
    (fun b hb => by
      obtain ⟨_, hc0, _, hcInv0, _, hr0, _, _, _⟩ := hγ_model b hb
      dsimp only [f, F_int]
      rw [dite_eq_left ⟨hc0, hcInv0, hr0⟩]
      have htw := KCCFamily.twist_representsAt hc ϖ H_box ia
        (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (fun j => by simpa [ia, Fin.append_right] using coord_mem_settingAtE hc S b (Fin.natAdd 4 j))
        (f_box b) (hHbox_rep b hb)
      have hm := KCCFamily.mulOPow_representsAt hc ϖ (H_box.twist ia) n ic
        (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) rfl
        (by simpa [ic, Fin.append_right] using hc0)
        (by simpa [ic, Fin.append_right] using coord_mem_settingAtE hc S b (Fin.castAdd n 0)) _ htw
      have ha_eq : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ ia = fun j => b (Fin.natAdd 4 j) := by
        funext j; simp [ia, Fin.append_right]
      have hc_eq : Fin.append ![⟨θ, hθ.iVF⟩] b ic = b (Fin.castAdd n 0) := by
        simp [ic, Fin.append_right]
      dsimp only [f_box] at hm
      rw [dite_eq_left ⟨hc0, hcInv0, hr0⟩] at hm
      simpa only [ha_eq, hc_eq] using hm)
    (fun b hb => by
      obtain ⟨_, hc0, _, _, he0, hr0, _, _, _⟩ := hγ_model b hb
      dsimp only [g, G_val]
      rw [dite_eq_left ⟨hc0, he0, hr0⟩]
      have h1 : ((Hhat.sliceParam (n := 0)).relabel (Fin.append ![iθ, ic, ie] ia)).RepresentsAt hc ϖ
          (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
          (kccToIFn0 (settingAtE hc S b)
            (valAt (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
              ((fourierDist 𝔇).fam (b (Fin.castAdd n 0)) (b (Fin.castAdd n 2)) hc0 he0))
              (fun j => b (Fin.natAdd 4 j)) (fun j => coord_mem_settingAtE hc S b _))) := by
        apply KCCFamily.relabel_representsAt
        have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ Fin.append ![iθ, ic, ie] ia =
            Fin.append ![⟨θ, hθ.iVF⟩, b (Fin.castAdd n 0), b (Fin.castAdd n 2)]
              (fun j => b (Fin.natAdd 4 j)) := by
          funext u
          refine Fin.addCases (fun j => ?_) (fun j => ?_) u
          · fin_cases j
            · simp [iθ, Fin.append_left]
            · simp [ic, Fin.append_left, Fin.append_right]
            · simp [ie, Fin.append_left, Fin.append_right]
          · simp [ia, Fin.append_right]
        rw [hcomp]
        exact Hhat.evalAt_representsAt hc ϖ
          ![⟨θ, hθ.iVF⟩, b (Fin.castAdd n 0), b (Fin.castAdd n 2)]
          (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
          ((fourierDist 𝔇).fam _ _ hc0 he0) (hHhat _ _ hc0 he0)
          (fun j => b (Fin.natAdd 4 j)) (fun j => coord_mem_settingAtE hc S b _)
      have hm := KCCFamily.mulOPow_representsAt hc ϖ _ n ir
        (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) rfl
        (by simpa [ir, Fin.append_right] using hr0)
        (by simpa [ir, Fin.append_right] using coord_mem_settingAtE hc S b (Fin.castAdd n 3)) _ h1
      have hr_eq : Fin.append ![⟨θ, hθ.iVF⟩] b ir = b (Fin.castAdd n 3) := by
        simp [ir, Fin.append_right]
      simpa only [hr_eq] using hm)
  obtain ⟨N₂, hSlices⟩ := proposition_3_5_family_slices_E hc D ϖ θ hU hθ S hS γ hγ f_box H_box hHbox_rep
  refine ⟨max N₁ N₂, fun T hT ψ hψ c e r a hc0 he0 hr0 hae hrc hra => ?_⟩
  let b : Fin p → T.toPointedLocalField.carrier := Fin.append ![c, c⁻¹, e, r] a
  have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 := by
    refine (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨
      (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [holdsAt_mulEqOneParamE_local]
      simpa [b, ic, icInv, Fin.append_right, Fin.append_left] using mul_inv_cancel₀ hc0
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ie, Fin.append_right, Fin.append_left] using he0
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ir, Fin.append_right, Fin.append_left] using hr0
    · rw [holdsAt_inBoxParamsE_local _ _ _ _ (by simpa [b, ie, Fin.append_right, Fin.append_left] using he0)]
      simpa [b, ie, ia, Function.comp_def, Fin.append_right, Fin.append_left] using hae
    · rw [holdsAt_mulLeOneParamE_local]; simpa [b, ir, ic, Fin.append_right, Fin.append_left] using hrc
    · refine (holdsAt_iInf_iff _ _ _).mpr fun j => ?_
      rw [holdsAt_mulLeOneParamE_local]
      simpa [b, ir, ia, Fin.append_right, Fin.append_left] using hra j
  have hint := hInt T ((le_max_left _ _).trans_lt hT) ψ hψ b hγT
  have hinv := (hSlices T ((le_max_right _ _).trans_lt hT) b hγT).1
  have hLHS : G_val.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) Fin.elim0 =
      ((dxMeasure T.toPointedLocalField.carrier n
        (cube T.toPointedLocalField.carrier 0 (ordZ T.toPointedLocalField.carrier r))).toReal : ℂ) *
      Hhat.loc T.toPointedLocalField ψ ![T.theta, c, e] a := by
    dsimp only [G_val]
    rw [KCCFamily.mulOPow_loc _ _ _ _ _ _ _ (by simpa [b, ir, Fin.append_right, Fin.append_left] using hr0),
      KCCFamily.relabel_loc]
    have hr1 : Fin.append ![T.theta] b ir = r := by simp [b, ir, Fin.append_right, Fin.append_left]
    have hcomp : Fin.append ![T.theta] b ∘ Fin.append ![iθ, ic, ie] ia =
        Fin.append ![T.theta, c, e] a := by
      funext u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · fin_cases j
        · simp [iθ, Fin.append_left]
        · simp [b, ic, Fin.append_left, Fin.append_right]
        · simp [b, ie, Fin.append_left, Fin.append_right]
      · simp [b, ia, Fin.append_right]
    rw [hr1, hcomp, KCCFamily.sliceParam_loc, append_elim0 a Fin.elim0]
  have hset : {y : Fin n → T.toPointedLocalField.carrier |
      T.toPointedLocalField.HoldsAt α (Fin.append (Fin.append ![T.theta] b) y) Fin.elim0} =
      {y : Fin n → T.toPointedLocalField.carrier |
        ∀ i, vL T.toPointedLocalField.carrier (y i) ≤ vL T.toPointedLocalField.carrier c⁻¹} := by
    ext y
    simp only [Set.mem_ofPred_eq, α]
    rw [holdsAt_inBoxParamsE_local _ _ _ _
      (by simpa [b, icInv, Fin.append_left, Fin.append_right] using inv_ne_zero hc0),
      inBoxL_iff_vL (by simpa [b, icInv, Fin.append_left, Fin.append_right] using inv_ne_zero hc0)]
    have hcInv1 : Fin.append (Fin.append ![T.theta] b) y (Fin.castAdd n icInv) = c⁻¹ := by
      simp [b, icInv, Fin.append_left, Fin.append_right]
    have hy1 : Fin.append (Fin.append ![T.theta] b) y ∘ Fin.natAdd (1 + p) = y := by
      funext j; simp [Fin.append_right]
    rw [hcInv1, hy1]
  rw [hLHS, hset] at hint
  rw [hint, ← integral_const_mul]
  have hmeas : MeasurableSet {y : Fin n → T.toPointedLocalField.carrier |
      ∀ i, vL T.toPointedLocalField.carrier (y i) ≤ vL T.toPointedLocalField.carrier c⁻¹} := by
    have hcube : {y : Fin n → T.toPointedLocalField.carrier |
        ∀ i, vL T.toPointedLocalField.carrier (y i) ≤ vL T.toPointedLocalField.carrier c⁻¹} =
        cube T.toPointedLocalField.carrier 0 (ordZ T.toPointedLocalField.carrier c⁻¹ - 1) := by
      ext y
      simp only [Set.mem_ofPred_eq, cube, Pi.zero_apply, sub_zero]
      refine (inBoxL_iff_vL (inv_ne_zero hc0) y).symm.trans ?_
      simp only [InBoxL, ord_of_ne_zero (inv_ne_zero hc0)]
      refine forall_congr' fun i => ?_
      cases ord T.toPointedLocalField.carrier (y i) with
      | top => exact iff_of_true le_top (WithTop.coe_lt_top _)
      | coe m =>
        simp only [WithTop.coe_le_coe, WithTop.coe_lt_coe]
        omega
    rw [hcube]
    exact UniformAux.measurableSet_cube _ _ _
  refine setIntegral_congr_fun hmeas fun y hy => ?_
  dsimp only [F_int]
  have hc1 : Fin.append ![T.theta] b ic = c := by simp [b, ic, Fin.append_right, Fin.append_left]
  have hcInv1 : Fin.append ![T.theta] b icInv = c⁻¹ := by
    simp [b, icInv, Fin.append_right, Fin.append_left]
  have ha1 : Fin.append ![T.theta] b ∘ ia = a := by funext j; simp [b, ia, Fin.append_right]
  rw [KCCFamily.mulOPow_loc _ _ _ _ _ _ _ (by rw [hc1]; exact hc0), hc1,
    KCCFamily.twist_loc _ _ _ _ hψ _ _ (hinv y), ha1]
  dsimp only [H_box]
  rw [restrictBoxKCCFamily_loc icInv _ _ _ _ _ (by rw [hcInv1]; exact inv_ne_zero hc0)
    (by rw [hcInv1]; exact (inBoxL_iff_vL (inv_ne_zero hc0) y).mpr hy),
    KCCFamily.relabel_loc]
  have hcomp : Fin.append ![T.theta] b ∘ ![iθ, ir, icInv] = ![T.theta, r, c⁻¹] := by
    funext u; fin_cases u
    · simp [iθ, Fin.append_left]
    · simp [b, ir, Fin.append_right, Fin.append_left]
    · simp [b, icInv, Fin.append_right, Fin.append_left]
  rw [hcomp]

end Prop37LocE

end SpecializingHK.PaperIII.Section6
