import SpecializingHK.PaperIII.Section3.Uniform

/-! The code and local fibre volumes of the convolution unit. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open private maxFormula unaryVar holds_plain local_maxFormula from SpecializingHK.PaperI.Section5.Objects

theorem signedRep_maxObj {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (DiamondIntegral.Section2.VF M)]
    (S : PaperBase M) :
    Quotient.mk _ (signedRep (r := 1) (n := 1) (fun _ => 0) (fun _ => 1)
      (fun _ => Bounded.maxObj hc (S.base : Set M))) = (1 : FnOmega (fourierSetting hc S)).1 := rfl

theorem codeM_realizes_maxObj {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (DiamondIntegral.Section2.VF M)]
    (S : PaperBase M) (pt : M) :
    codeM.RealizesIn hc S.toGammaGroundContext.base pt noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc (Bounded.maxObj hc (S.base : Set M))) := by
  have h := codeM_realizes hc S pt
  exact ⟨rfl, h.dom, fun _ => ⟨Fin.elim0, fun j => j.elim0,
    (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩

/-- The normalized degree-zero fibre volume of the maximal ideal object is its indicator. -/
theorem paramFibreCode_codeM_volL (L : PointedLocalField) (d : L.carrier) :
    (paramFibreCode (p := 0) (m := 1) (k := 0) codeM).volL L
      (Fin.append Fin.elim0 ![d]) Fin.elim0 =
        if d ∈ maxIdeal L.carrier then (1 : ℝ≥0∞) else 0 := by
  let A := paramFibreCode (p := 0) (m := 1) (k := 0) codeM
  let b : Fin (0 + 1) → L.carrier := Fin.append Fin.elim0 ![d]
  have hdom (t : Fin A.m → L.RV) (u : Fin 0 → L.carrier) :
      u ∈ A.fibreL L b Fin.elim0 t ↔ d ∈ maxIdeal L.carrier := by
    let z := A.assignL L b Fin.elim0 u t ∘ paramFibreVars 0 1 0 codeM.m
    have hz : z unaryVar = Sum.inl d := rfl
    exact (Formula.realize_relabel (M := Pointed L.K L.pt)
      (g := paramFibreVars 0 1 0 codeM.m) (φ := codeM.dom)).trans
      ((holds_plain L.pt (maxFormula unaryVar) z).trans (local_maxFormula L unaryVar z d hz))
  have hw (u : Fin 0 → L.carrier) (t : Fin A.m → L.RV) :
      A.formL L b Fin.elim0 u t = 0 := by
    change (∑ j : Fin 0, (A.form.pres j).valueL L (A.assignL L b Fin.elim0 u t)) = 0
    exact Finset.sum_of_isEmpty _
  have hq : qpowQ L.carrier 0 = 1 :=
    (qpowQ_coe_int (L := L.carrier) 0).trans qpow_zero
  let : Unique (Fin A.m → L.RV) := by
    change Unique (Fin 0 → L.RV)
    infer_instance
  change A.volL L b Fin.elim0 = _
  rw [VFCode.volL, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  simp only [hw, hq, setLIntegral_one]
  by_cases hd : d ∈ maxIdeal L.carrier
  · rw [Set.eq_univ_of_forall (fun u => (hdom _ u).mpr hd), ite_eq_left hd]
    exact haarPi_zero L.carrier _ Set.univ_nonempty
  · rw [Set.eq_empty_iff_forall_notMem.mpr (fun u hu => hd ((hdom _ u).mp hu)), ite_eq_right hd,
      measure_empty]

end SpecializingHK.PaperIII.Section3
