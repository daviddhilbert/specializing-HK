import SpecializingHK.PaperIII.Section3.UltraAuxCode

/-! Base change and specialization in Proposition 3.8. -/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section3 DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi)

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  {hc : CanonicalStructure.IsCanonical (M := M)} {ϖ : M}
  {S T : PaperBase M} (hST : (S.base : Set M) ⊆ T.base)

/-- Extending the base of an object preserves the domain and the form read by its code. -/
theorem realizesIn_extObj {p q k : ℕ} {X : DiamondCategory.VFObject (S.base : Set M) k}
    {c : VFCode p q k} {a : Fin p ⊕ Fin q → M}
    (h : c.RealizesIn hc S.toGammaGroundContext.base ϖ a
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    c.RealizesIn hc T.toGammaGroundContext.base ϖ a
      (Corollary727.forgetMVF T.toGammaGroundContext hc (Bounded.extObj hST X)) := by
  refine ⟨h.arity, h.dom, ?_⟩
  intro w
  exact h.form ⟨w.val, w.property⟩

private def germPullback {I J R : Type*} [Semiring R] {l : Filter I} {l' : Filter J}
    (f : I → J) (hf : Filter.Tendsto f l l') : Filter.Germ l' R →+* Filter.Germ l R where
  toFun g := g.compTendsto f hf
  map_one' := rfl
  map_mul' x y := Filter.Germ.inductionOn₂ x y fun _ _ => rfl
  map_zero' := rfl
  map_add' x y := Filter.Germ.inductionOn₂ x y fun _ _ => rfl

variable [CharZero (VF M)] (hU : ModelsTheory ϖ ACVFpt)
  (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

theorem ultra_sp_baseChange_real {I : Type} (Lf : I → PointedLocalField) {l : Filter I}
    (ht : Filter.Tendsto Lf l largeP) (spR : KRC hc (T.base : Set M) →+* Filter.Germ l ℝ)
    (hval : ∀ {k : ℕ} (X : DiamondCategory.VFObject (T.base : Set M) k) (c : VFCode 0 0 k),
      c.IsQF → c.RealizesIn hc T.toGammaGroundContext.base ϖ noParams
        (Corollary727.forgetMVF T.toGammaGroundContext hc X) →
      spR (Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc X)) =
        ↑(fun i => qInvSqrt (Lf i).carrier ^ k * (c.volL (Lf i) Fin.elim0 Fin.elim0).toReal))
    (x : KRC hc (S.base : Set M)) :
    spR (Bounded.baseChangeKRC hc (ModelValueGroup M) hST x) =
      (sp hc ϖ hU S hS hhens x).compTendsto Lf ht := by
  have heq : spR.comp (Bounded.baseChangeKRC hc (ModelValueGroup M) hST) =
      (germPullback Lf ht).comp (sp hc ϖ hU S hS hhens) := by
    apply Ideal.Quotient.ringHom_ext
    apply DiamondRing.hom_ext
    intro k X
    obtain ⟨c, hcq, hcX⟩ := exists_vfCode_paramFree hc ϖ hU S hS
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)
    change spR (Bounded.baseChangeKRC hc (ModelValueGroup M) hST
      (Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc X))) =
      (germPullback Lf ht) (sp hc ϖ hU S hS hhens
        (Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc X)))
    rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls,
      hval _ c hcq (realizesIn_extObj hST hcX), (sp_cls hc ϖ hU S hS hhens X c hcq hcX).2]
    rfl
  exact DFunLike.congr_fun heq x

private theorem holds_relabel {A B K : Type} [LRV.Structure K] {pt : K}
    (φ : LRVpt.Formula A) (f : A → B) (v : B → K) :
    Holds pt (φ.relabel f) v ↔ Holds pt φ (v ∘ f) :=
  Formula.realize_relabel

private theorem fibreCode_volL_eq_paramFibreCode {k n : ℕ} (c : VFCode 0 0 (n + k))
    (L : PointedLocalField) (a : Fin n → L.carrier) :
    (paramFibreCode c).volL L (Fin.append Fin.elim0 a) Fin.elim0 =
      (fibreCode c).volL L a Fin.elim0 := by
  have he (x : Fin k → L.carrier) (t : Fin c.m → L.RV) :
      (paramFibreCode c).assignL L (Fin.append Fin.elim0 a) Fin.elim0 x t ∘
        paramFibreVars 0 n k c.m =
      (fibreCode c).assignL L a Fin.elim0 x t ∘ fibreVars n k c.m := by
    funext j
    rcases j with ((j | j) | (j | j))
    · exact j.elim0
    · exact j.elim0
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · have hp : paramFibreVars 0 n k c.m (Sum.inr (Sum.inl (Fin.castAdd k j))) =
            Sum.inl (Sum.inl (Fin.natAdd 0 j)) := by
          simp only [paramFibreVars, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left]
        have hf : fibreVars n k c.m (Sum.inr (Sum.inl (Fin.castAdd k j))) =
            Sum.inl (Sum.inl j) := by
          simp only [fibreVars, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left]
        change Sum.elim (L.assign (Fin.append Fin.elim0 a) Fin.elim0) (L.assign x t)
            (paramFibreVars 0 n k c.m (Sum.inr (Sum.inl (Fin.castAdd k j)))) =
          Sum.elim (L.assign a Fin.elim0) (L.assign x t)
            (fibreVars n k c.m (Sum.inr (Sum.inl (Fin.castAdd k j))))
        rw [hp, hf]
        exact congrArg Sum.inl (Fin.append_right Fin.elim0 a j)
      · have hp : paramFibreVars 0 n k c.m (Sum.inr (Sum.inl (Fin.natAdd n j))) =
            Sum.inr (Sum.inl j) := by
          simp only [paramFibreVars, Sum.elim_inl, Sum.elim_inr, Fin.addCases_right]
        have hf : fibreVars n k c.m (Sum.inr (Sum.inl (Fin.natAdd n j))) =
            Sum.inr (Sum.inl j) := by
          simp only [fibreVars, Sum.elim_inl, Sum.elim_inr, Fin.addCases_right]
        change Sum.elim (L.assign (Fin.append Fin.elim0 a) Fin.elim0) (L.assign x t)
            (paramFibreVars 0 n k c.m (Sum.inr (Sum.inl (Fin.natAdd n j)))) =
          Sum.elim (L.assign a Fin.elim0) (L.assign x t)
            (fibreVars n k c.m (Sum.inr (Sum.inl (Fin.natAdd n j))))
        rw [hp, hf]
        rfl
    · rfl
  unfold VFCode.volL
  congr 1
  funext t
  have hdom : (paramFibreCode c).fibreL L (Fin.append Fin.elim0 a) Fin.elim0 t =
      (fibreCode c).fibreL L a Fin.elim0 t := by
    ext x
    change Holds L.pt (c.dom.relabel (paramFibreVars 0 n k c.m))
      ((paramFibreCode c).assignL L (Fin.append Fin.elim0 a) Fin.elim0 x t) ↔
      Holds L.pt (c.dom.relabel (fibreVars n k c.m))
        ((fibreCode c).assignL L a Fin.elim0 x t)
    exact (holds_relabel _ _ _).trans
      ((congrArg (Holds L.pt c.dom) (he x t)).to_iff.trans (holds_relabel _ _ _).symm)
  rw [hdom]
  congr 1
  funext x
  congr 1
  unfold VFCode.formL FormCode.valueL
  apply Finset.sum_congr rfl
  intro j _
  have hform :
      ((paramFibreCode c).form.pres j).HoldsL L
        ((paramFibreCode c).assignL L (Fin.append Fin.elim0 a) Fin.elim0 x t) =
      ((fibreCode c).form.pres j).HoldsL L ((fibreCode c).assignL L a Fin.elim0 x t) := by
    funext r
    apply propext
    change Holds L.pt ((c.form.pres j).graph.relabel (Sum.map (paramFibreVars 0 n k c.m) id))
      (Sum.elim ((paramFibreCode c).assignL L (Fin.append Fin.elim0 a) Fin.elim0 x t)
        (fun _ => Sum.inr (some r))) ↔
      Holds L.pt ((c.form.pres j).graph.relabel (Sum.map (fibreVars n k c.m) id))
        (Sum.elim ((fibreCode c).assignL L a Fin.elim0 x t) (fun _ => Sum.inr (some r)))
    refine (holds_relabel _ _ _).trans ((congrArg (Holds L.pt (c.form.pres j).graph) ?_).to_iff.trans
      (holds_relabel _ _ _).symm)
    funext i
    cases i with
    | inl i => exact congrFun (he x t) i
    | inr i => rfl
  rw [PresCode.valueL, PresCode.valueL, hform]
  rfl

omit [CharZero (VF M)] in
private theorem bcRep_signedRep {n r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (j : Fin r) → DiamondCategory.VFObject (S.base : Set M) (n + k j)) :
    bcRep hST (signedRep k ε X) =
      signedRep k ε (fun j => Bounded.extObj hST (X j)) := by
  unfold bcRep signedRep
  simp only [List.map_filterMap]
  congr 1
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j
    split <;> rfl
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j
    split <;> rfl

theorem ultra_sp_baseChange_complex {I : Type} (Lf : I → PointedLocalField) {l : Filter I}
    (ψf : ∀ i, ↥(Psi (Lf i).carrier))
    (spC : KCC (fourierSetting hc T) →+* Filter.Germ l ℂ)
    (hval : ∀ {r : ℕ} (Φ : FnOmega (fourierSetting hc T)) (k : Fin r → ℕ) (ε : Fin r → ℤ)
      (X : (j : Fin r) → DiamondCategory.VFObject (T.base : Set M) (1 + k j))
      (c : (j : Fin r) → VFCode 0 0 (1 + k j)), (∀ j, ε j = 1 ∨ ε j = -1) →
       (∀ j, (c j).IsQF) → Quotient.mk _ (signedRep k ε X) = Φ.1 →
       (∀ j, (c j).RealizesIn hc T.toGammaGroundContext.base ϖ noParams
         (Corollary727.forgetMVF T.toGammaGroundContext hc (X j))) →
       spC (Ideal.Quotient.mk _ Φ) =
         ↑(fun i => spPsi (fun d : (Lf i).carrier => ∑ j, (ε j : ℝ) * qInvSqrt (Lf i).carrier ^ (k j) *
           ((paramFibreCode (c j)).volL (Lf i) (Fin.append Fin.elim0 ![d]) Fin.elim0).toReal)
           (ψf i : AddChar (Lf i).carrier ℂ)))
    (Φ : FnOmega (fourierSetting hc S)) (R : Bounded.Rep (M := M) (S.base : Set M) 1)
    (hR : Quotient.mk _ R = Φ.1) :
    spC (FourierSection4.Bdd.kccBc hST (Ideal.Quotient.mk _ Φ)) =
      ↑(fun i => spPsi (loc1 hc ϖ hU S hS R (Lf i)) (ψf i : AddChar (Lf i).carrier ℂ)) := by
  let Ψ := FourierSection4.Bdd.fnOmegaBc
    (S := fourierSetting hc S) (T := fourierSetting hc T) hST Φ
  change spC (Ideal.Quotient.mk _ Ψ) = _
  obtain ⟨r, k, ε, X, hε, hXR⟩ := exists_signedRep R
  have hrep : Quotient.mk _ (bcRep hST R) = Ψ.1 := by
    change bcFn _ _ hST (Quotient.mk _ R) = bcFn _ _ hST Φ.1
    exact congrArg (bcFn (fourierSetting hc S).hc (ModelValueGroup M) hST) hR
  have hsigned : Quotient.mk _ (signedRep k ε (fun j => Bounded.extObj hST (X j))) = Ψ.1 :=
    (congrArg (Quotient.mk _) ((bcRep_signedRep hST k ε X).symm.trans
      (congrArg (bcRep hST) hXR))).trans hrep
  rw [hval Ψ k ε (fun j => Bounded.extObj hST (X j)) (fun j => codeOf hc ϖ hU S hS (X j)) hε
    (fun j => (codeOf_spec hc ϖ hU S hS (X j)).1) hsigned
    (fun j => realizesIn_extObj hST (codeOf_spec hc ϖ hU S hS (X j)).2)]
  apply congrArg (fun f : I → ℂ => (f : Filter.Germ l ℂ))
  funext i
  congr 1
  funext d
  simp only [fibreCode_volL_eq_paramFibreCode, mul_assoc]
  change (∑ j, (ε j : ℝ) * homLocal hc ϖ hU S hS ⟨k j, X j⟩ (Lf i) ![d]) =
    repLocal hc ϖ hU S hS R (Lf i) ![d]
  rw [← hXR]
  exact (signedRep_sum k ε X hε (fun X => homLocal hc ϖ hU S hS X (Lf i) ![d])).symm

end SpecializingHK.PaperIII.Section3
