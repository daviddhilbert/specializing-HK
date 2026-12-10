import SpecializingHK.PaperII.Section5.Interfaces
import SpecializingHK.PaperII.Section5.Thm54CertConstructions
import SpecializingHK.PaperI.Section5.BoundedClasses
import SpecializingHK.PaperI.Section5.Certificate

/-!
# Certificates for Theorem 5.4

Paper I's finite-volume certificate gives (P1). For (P2), the phase graph certifies uniqueness,
and quantifier elimination gives a Borel code for each shifted fibre. For (P3), stable
negligibility gives equal bounded classes, to which the volume certificate applies after
assembling the signed sums as tagged disjoint unions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue)

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4
open SpecializingHK.PaperI.Section5

variable {p q k r : ℕ}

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

private theorem certifiedAt_mono {K : Type} [LRV.Structure K] {pt : K}
    {s : Fin p ⊕ Fin q → K} {P Q : LocalProperty p q}
    (h : CertifiedAt P pt s) (himplies : ∀ L b c, P L b c → Q L b c) :
    CertifiedAt Q pt s :=
  ⟨h.choose, fun L b c hL => himplies L b c (h.choose_spec.1 L b c hL), h.choose_spec.2⟩

private theorem certifiedAt_fin {K : Type} [LRV.Structure K] {pt : K}
    {s : Fin p ⊕ Fin q → K} (P : Fin r → LocalProperty p q)
    (h : ∀ i, CertifiedAt (P i) pt s) : CertifiedAt (fun L b c => ∀ i, P i L b c) pt s := by
  classical
  choose φ hcert hφ using h
  refine ⟨Formula.iInf φ, fun L b c hL i => hcert i L b c
    (Formula.realize_iInf.mp hL i), Formula.realize_iInf.mpr hφ⟩

private theorem sorted_embedding {K U : Type} [LRV.Structure K] [LRV.Structure U]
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

private def phaseCert (E : ExpCode p q k) : LRVpt.Formula (Fin p ⊕ Fin q) :=
  allT (E.A.dom.imp (exUniqueT E.ξ))

private theorem phaseCert_holds (R : HenRealization) (E : ExpCode p q k)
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

private theorem phaseCert_local (E : ExpCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (h : L.HoldsAt (phaseCert E) b c)
    (x : Fin k → L.carrier) (t : Fin E.A.m → L.RV) (hx : x ∈ E.A.fibreL L b c t) :
    ∃! z : L.carrier,
      Holds L.pt E.ξ (Sum.elim (E.A.assignL L b c x t) (L.assign ![z] Fin.elim0)) := by
  have hfun := (SpecializingHK.PaperI.Section4.PointedLocalField.holds_allT L _ _).mp h x t
  have hval := (holds_imp L.pt _ _ _).mp hfun hx
  obtain ⟨z, hz, hu⟩ := (SpecializingHK.PaperI.Section4.PointedLocalField.holds_exUniqueT L _ _).mp hval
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

private theorem phaseL_of_unique (E : ExpCode p q k) (L : PointedLocalField)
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
  rw [ExpCode.phaseL, SpecializingHK.PaperII.Section4.vfTupleL, dite_eq_left h]
  exact hu _ (by rw [he]; exact h.choose_spec.1)

private theorem p1_certified (R : HenRealization) (E : Fin r → ExpCode p q k)
    {B : LRVpt.Formula (Fin p ⊕ Fin q)} (hE : ∀ i, (E i).IsFamily B)
    (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s)
    (W : Fin r → BddObj R.hc R.S k)
    (hW : ∀ i, (E i).A.Realizes R (Subtype.val ∘ s) (W i).1) :
    CertifiedAt (P1 E) R.basePt s :=
  certifiedAt_fin _ fun i =>
    bounded_finite_certified R (E i).A (hE i).2.1 s hs (W i).1 (hW i) (W i).2

open Lean Elab Command in
local elab "open_certificate_helpers" : command => do
  let pointedQE := mkPrivateNameCore `SpecializingHK.PaperII.Section3.Thm36Three
    `SpecializingHK.PaperII.Section3.Thm36Three.pointedQE
  let families := mkPrivateNameCore `SpecializingHK.PaperI.Section4.Families
    `SpecializingHK.PaperI.Section4
  let pointedRV := mkPrivateNameCore `SpecializingHK.PaperI.Section2.Logic.PointedRV
    `SpecializingHK.PaperI.Section2
  let objects := mkPrivateNameCore `SpecializingHK.PaperI.Section5.Objects
    `SpecializingHK.PaperI.Section5
  let formValue := mkPrivateNameCore `SpecializingHK.PaperI.Section4.Constructions
    `SpecializingHK.PaperI.Section4.form_relabel_value
  let names := [families, pointedRV, objects]
  modifyScope fun scope =>
    {scope with openDecls := .explicit `pointedQE pointedQE :: .explicit `form_relabel_value formValue ::
      (names.map (fun n => .simple n []) ++ scope.openDecls)}

open_certificate_helpers

private def shiftOld {p q k m : ℕ} :
    ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m)) →
      ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin m)) :=
  Sum.map (Sum.map Fin.castSucc id) id

private abbrev ShiftVars (p q k m : ℕ) := (Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin m)

private def shiftGraph (E : ExpCode p q k) :
    LRVpt.Formula (ShiftVars p q k E.A.m ⊕ (Fin 1 ⊕ Fin 0)) :=
  E.ξ.relabel (Sum.map shiftOld id)

private def shiftMax {p q k m : ℕ} :
    LRVpt.Formula (ShiftVars p q k m ⊕ (Fin 1 ⊕ Fin 0)) :=
  ∼ (PtTerm.le (PtTerm.rv (PtTerm.vfSub
    (Term.var (Sum.inr (Sum.inl 0)))
    (Term.var (Sum.inl (Sum.inl (Sum.inl (Fin.last p))))))) PtTerm.rvOne)

private theorem shiftMax_qf {p q k m : ℕ} : (shiftMax (p := p) (q := q) (k := k) (m := m)).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF.not

private def shiftCode (E : ExpCode p q k) (ψ : LRVpt.Formula (ShiftVars p q k E.A.m)) :
    VFCode (p + 1) q k :=
  ⟨E.A.m, E.A.dom.relabel shiftOld ⊓ ψ, E.A.form.relabel shiftOld⟩

private theorem shiftCode_qf (E : ExpCode p q k)
    {ψ : LRVpt.Formula (ShiftVars p q k E.A.m)} (hA : E.A.IsQF) (hψ : ψ.IsQF) :
    (shiftCode E ψ).IsQF :=
  ⟨(isQF_relabel hA.1 _).inf hψ, fun j => isQF_relabel (hA.2 j) _⟩

private def shiftCheck (E : ExpCode p q k) (ψ : LRVpt.Formula (ShiftVars p q k E.A.m)) :
    LRVpt.Formula (Fin (p + 1) ⊕ Fin q) :=
  allT ((E.A.dom.relabel shiftOld).imp
    (allT ((shiftGraph E).imp ((ψ.relabel Sum.inl).iff shiftMax))))

private def snocIndex {p q : ℕ} : (Fin (p + 1) ⊕ Fin q) →
    (Fin p ⊕ Fin q) ⊕ (Fin 1 ⊕ Fin 0) :=
  Sum.elim (Fin.lastCases (Sum.inr (Sum.inl 0)) (Sum.inl ∘ Sum.inl)) (Sum.inl ∘ Sum.inr)

private theorem snocIndex_assign {K : Type} (s : Fin p ⊕ Fin q → K) (z : Fin 1 ⊕ Fin 0 → K) :
    Sum.elim s z ∘ snocIndex = ExpCode.snocParam s (z (Sum.inl 0)) := by
  funext i
  rcases i with i | i
  · refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [snocIndex, ExpCode.snocParam, Function.comp_def]
  · rfl

private theorem shiftOld_assign {K : Type} {m : ℕ} (s : Fin p ⊕ Fin q → K) (c : K)
    (x : Fin k ⊕ Fin m → K) :
    Sum.elim (ExpCode.snocParam s c) x ∘ shiftOld = Sum.elim s x := by
  funext i
  rcases i with (i | i) | i
  · simp [shiftOld, ExpCode.snocParam, Function.comp_def]
  · rfl
  · rfl

private theorem shiftGraph_holds {K : Type} [LRV.Structure K] (pt : K) (E : ExpCode p q k)
    (s : Fin p ⊕ Fin q → K) (c : K) (x : Fin k ⊕ Fin E.A.m → K) (z : Fin 1 ⊕ Fin 0 → K) :
    Holds pt (shiftGraph E) (Sum.elim (Sum.elim (ExpCode.snocParam s c) x) z) ↔
      Holds pt E.ξ (Sum.elim (Sum.elim s x) z) := by
  rw [shiftGraph, holds_relabel, Sum.elim_comp_map, shiftOld_assign, Function.comp_id]

private theorem holds_shiftMax {K : Type} [LRV.Structure K] (pt : K) {m : ℕ}
    (a : ShiftVars p q k m ⊕ (Fin 1 ⊕ Fin 0) → K) :
    Holds pt shiftMax a ↔
      ¬ iLe (iRv (iVFAdd (a (Sum.inr (Sum.inl 0)))
        (iVFNeg (a (Sum.inl (Sum.inl (Sum.inl (Fin.last p)))))))) iRVOne := by
  change shiftMax.Realize (M := Pointed K pt) a ↔ _
  rw [shiftMax, Formula.realize_not, realize_ptLe, realize_ptRv, realize_ptVFSub]
  simp only [Term.realize_var]
  have hOne : (PtTerm.rvOne : LRVpt.Term _).realize (M := Pointed K pt) a = iRVOne := by
    change Structure.funMap (L := LRV) Fn.rvOne _ = Structure.funMap (L := LRV) Fn.rvOne _
    exact congrArg (Structure.funMap (L := LRV) (M := K) Fn.rvOne) (Subsingleton.elim _ _)
  rw [hOne]
  rfl

private theorem shiftMax_local (E : ExpCode p q k) (L : PointedLocalField)
    (s : Fin p ⊕ Fin q → L.K) (c z : L.carrier) (x : Fin k ⊕ Fin E.A.m → L.K) :
    Holds L.pt shiftMax (Sum.elim (Sum.elim (ExpCode.snocParam s (Sum.inl c)) x)
      (L.assign ![z] Fin.elim0)) ↔ z - c ∈ maxIdeal L.carrier := by
  rw [holds_shiftMax]
  open ACVFQE.Models.ConcreteValued in
  simp only [ExpCode.snocParam, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last,
    PointedLocalField.assign, mixedAssign, Matrix.cons_val_zero, vfNeg_eq, vfAdd_eq,
    rvMap_eq, rvOne_eq, le_inr, value_one, RVCalc.vrv_rv, not_le]
  rw [sub_eq_add_neg]
  rfl

private theorem shiftCheck_holds (R : HenRealization) (E : ExpCode p q k)
    {B : LRVpt.Formula (Fin p ⊕ Fin q)} (hE : E.IsFamily B)
    (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted (Subtype.val ∘ s))
    (hB : Holds R.ϖ B (Subtype.val ∘ s))
    {ψ : LRVpt.Formula (ShiftVars p q k E.A.m)} (hψ : ψ.IsQF)
    (hqe : ∀ a, Holds R.ϖ ψ a ↔ Holds R.ϖ (exT (shiftGraph E ⊓ shiftMax)) a) :
    Holds R.basePt (allT ((shiftCheck E ψ).relabel snocIndex)) s := by
  apply (holds_allT R.basePt _ s).mpr
  intro z hz
  rw [holds_relabel, snocIndex_assign]
  -- The quantifier-free implications descend to the base at each shift parameter.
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
  obtain ⟨w, hw, hwξ, hu⟩ :=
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
        have hvξ := (shiftGraph_holds R.ϖ E _ _ x v).mp h.1
        have hyξ := (shiftGraph_holds R.ϖ E _ _ x y).mp hξ
        exact (hu _ (hv.1 0) (by simpa only [he] using hvξ)).trans
          (hu _ (hy.1 0) (by simpa only [he] using hyξ)).symm
      · exact i.elim0
    exact hey ▸ h.2
  · intro hm
    exact ⟨y, hy, (holds_inf R.ϖ _ _ _).mpr ⟨hξ, hm⟩⟩

private theorem local_snocParam (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (d : L.carrier) :
    L.assign (Fin.snoc b d) c = ExpCode.snocParam (L.assign b c) (Sum.inl d) := by
  funext i
  rcases i with i | i
  · refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [PointedLocalField.assign, mixedAssign, ExpCode.snocParam]
  · rfl

private theorem shiftCode_fibre (E : ExpCode p q k)
    (ψ : LRVpt.Formula (ShiftVars p q k E.A.m)) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (hphase : L.HoldsAt (phaseCert E) b c) (d : L.carrier)
    (hcheck : L.HoldsAt (shiftCheck E ψ) (Fin.snoc b d) c)
    (t : Fin E.A.m → L.RV) :
    (shiftCode E ψ).fibreL L (Fin.snoc b d) c t = E.shiftFibreL L b c d t := by
  have ha := local_snocParam L b c d
  ext x
  let a := Sum.elim (L.assign (Fin.snoc b d) c) (L.assign x t)
  change Holds L.pt ((E.A.dom.relabel shiftOld) ⊓ ψ) a ↔
    x ∈ E.A.fibreL L b c t ∧ E.phaseL L b c x t - d ∈ maxIdeal L.carrier
  have hdom : Holds L.pt (E.A.dom.relabel shiftOld) a ↔ x ∈ E.A.fibreL L b c t := by
    rw [show a = Sum.elim (L.assign (Fin.snoc b d) c) (L.assign x t) from rfl, ha, holds_relabel, shiftOld_assign]
    rfl
  rw [holds_inf, hdom]
  apply and_congr_right
  intro hx
  obtain ⟨z, hz, hu⟩ := phaseCert_local E L b c hphase x t hx
  rw [phaseL_of_unique E L b c x t z hz hu]
  have hc := (SpecializingHK.PaperI.Section4.PointedLocalField.holds_allT L _ _).mp hcheck x t
  have h := (holds_imp L.pt _ _ _).mp hc (hdom.mpr hx)
  have h' := (SpecializingHK.PaperI.Section4.PointedLocalField.holds_allT L _ _).mp h ![z] Fin.elim0
  have hgraph : Holds L.pt (shiftGraph E) (Sum.elim a (L.assign ![z] Fin.elim0)) := by
    rw [show a = Sum.elim (L.assign (Fin.snoc b d) c) (L.assign x t) from rfl, ha, shiftGraph_holds]
    exact hz
  have hv := (holds_imp L.pt _ _ _).mp h' hgraph
  rw [holds_iff, holds_relabel, Sum.elim_comp_inl] at hv
  exact hv.trans (by rw [ha, shiftMax_local])

private def ShiftAgrees (E : ExpCode p q k) (ψ : LRVpt.Formula (ShiftVars p q k E.A.m)) :
    LocalProperty p q :=
  fun L b c =>
    (∀ (t : Fin E.A.m → L.RV) (x : Fin k → L.carrier), x ∈ E.A.fibreL L b c t →
      ∃! z : L.carrier, Holds L.pt E.ξ
        (Sum.elim (E.A.assignL L b c x t) (L.assign ![z] Fin.elim0))) ∧
    ∀ (d : L.carrier) (t : Fin E.A.m → L.RV),
      (shiftCode E ψ).fibreL L (Fin.snoc b d) c t = E.shiftFibreL L b c d t

private theorem shiftAgrees_certified (R : HenRealization) (E : ExpCode p q k)
    {B : LRVpt.Formula (Fin p ⊕ Fin q)} (hE : E.IsFamily B)
    (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted (Subtype.val ∘ s))
    (hB : Holds R.ϖ B (Subtype.val ∘ s))
    (ψ : LRVpt.Formula (ShiftVars p q k E.A.m)) (hψ : ψ.IsQF)
    (hqe : ∀ a, Holds R.ϖ ψ a ↔ Holds R.ϖ (exT (shiftGraph E ⊓ shiftMax)) a) :
    CertifiedAt (ShiftAgrees E ψ) R.basePt s := by
  refine ⟨phaseCert E ⊓ allT ((shiftCheck E ψ).relabel snocIndex), ?_,
    (holds_inf R.basePt _ _ _).mpr ⟨phaseCert_holds R E hE s hs hB,
      shiftCheck_holds R E hE s hs hB hψ hqe⟩⟩
  intro L b c hL
  obtain ⟨hphase, hcheck⟩ := (holds_inf L.pt _ _ _).mp hL
  refine ⟨fun t x hx => phaseCert_local E L b c hphase x t hx, ?_⟩
  intro d t
  have hc := (SpecializingHK.PaperI.Section4.PointedLocalField.holds_allT L _ _).mp
    hcheck ![d] Fin.elim0
  rw [holds_relabel, snocIndex_assign] at hc
  have ha := local_snocParam L b c d
  have hc' : L.HoldsAt (shiftCheck E ψ) (Fin.snoc b d) c := by
    change Holds L.pt _ (L.assign (Fin.snoc b d) c)
    rw [ha]
    exact hc
  exact shiftCode_fibre E ψ L b c hphase d hc' t

private theorem p2_certified (R : HenRealization) (E : Fin r → ExpCode p q k)
    (ψ : ∀ i, LRVpt.Formula (ShiftVars p q k (E i).A.m))
    (hq : ∀ i, (shiftCode (E i) (ψ i)).IsQF) (s : Fin p ⊕ Fin q → R.base)
    (h : ∀ i, CertifiedAt (ShiftAgrees (E i) (ψ i)) R.basePt s) :
    CertifiedAt (P2 E) R.basePt s := by
  apply certifiedAt_fin
  intro i
  exact certifiedAt_mono (h i) fun L b c ha =>
    ⟨ha.1, fun d t => ha.2 d t ▸ borel L _ (hq i).1 (Fin.snoc b d) c t⟩

private theorem shiftCode_vol (E : ExpCode p q k)
    (ψ : LRVpt.Formula (ShiftVars p q k E.A.m))
    (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (h : ShiftAgrees E ψ L b c) (d : L.carrier) :
    (shiftCode E ψ).volL L (Fin.snoc b d) c = E.shiftVolL L b c d := by
  have ha := local_snocParam L b c d
  apply tsum_congr
  intro t
  rw [h.2 d t]
  apply lintegral_congr
  intro x
  congr 1
  change (E.A.form.relabel shiftOld).valueL L
    (Sum.elim (L.assign (Fin.snoc b d) c) (L.assign x t)) = E.A.formL L b c x t
  rw [form_relabel_value, ha, shiftOld_assign]
  rfl

private theorem exists_expDatum (R : HenRealization) (E : ExpCode p q k)
    {B : LRVpt.Formula (Fin p ⊕ Fin q)} (hE : E.IsFamily B)
    (s : Fin p ⊕ Fin q → R.M) (hs : IsSorted s) (hmem : ∀ i, s i ∈ R.S.base)
    (hB : Holds R.ϖ B s) :
    ∃ D : ExpDatum R.hc R.S k, E.RealizesIn R.S R.ϖ s D := by
  have hfamily := hE.2.2.2.1 R.M R.ϖ R.models_ACVFpt
  obtain ⟨⟨m, A, hfin, ω⟩, hA⟩ :=
    E.A.exists_realizesIn R.hc R.S R.ϖ R.mem B hfamily.1 s hs hmem hB
  have hm : m = E.A.m := hA.arity
  subst m
  let W : VFCode.Obj R k := ⟨E.A.m, A, hfin, ω⟩
  have hW : E.A.Realizes R s W := hA
  have hdom (a : A) : Holds R.ϖ E.A.dom (Sum.elim s (mixedValues a.val)) := by
    apply (hW.dom a.val.1 a.val.2).mp
    change (a.val.1, fun j => a.val.2 (Fin.cast (show E.A.m = E.A.m from rfl) j)) ∈ A.carrier
    simpa only [Fin.cast_eq_self, Prod.eta] using a.property
  have hgraph (a : A) : ExpCode.DefinesVF R.ϖ E.ξ (Sum.elim s (mixedValues a.val)) :=
    hfamily.2 s hs hB _ ⟨fun i => (a.val.1 i).property, fun i => (a.val.2 i).property⟩ (hdom a)
  choose z hvf hz huniq using hgraph
  let f : A → (rawVFSpace (M := R.M) 1).Carrier := fun a _ => ⟨z a, hvf a⟩
  let φ := E.ξ.relabel (Sum.map id (Sum.elim id Fin.elim0))
  have hφ (a : A) (b : (rawVFSpace (M := R.M) 1).Carrier) :
      Holds R.ϖ φ (Sum.elim (Sum.elim s (mixedValues a.val)) (vfValues b)) ↔ f a = b := by
    have he : vfValues b ∘ (Sum.elim id Fin.elim0 : Fin 1 ⊕ Fin 0 → Fin 1) =
        Sum.elim ![(b 0).val] Fin.elim0 := by
      funext i
      rcases i with i | i
      · rw [Fin.eq_zero i]; rfl
      · exact i.elim0
    change Holds R.ϖ (E.ξ.relabel (Sum.map id (Sum.elim id Fin.elim0))) _ ↔ _
    rw [holds_relabel, Sum.elim_comp_map, Function.comp_id, he]
    constructor
    · intro hb
      funext i
      rw [Fin.eq_zero i]
      exact Subtype.ext (huniq a _ (b 0).property hb).symm
    · intro hb
      have hb0 : (b 0).val = z a :=
        (congrArg (fun u : Fin 1 → VF R.M => (u 0).val) hb).symm
      rw [hb0]
      exact hz a
  let phase := codedMap R.hc R.S R.ϖ R.mem s hmem (Q := rawVFSpace 1) A φ mixedValues vfValues
    mixedValues_decode vfValues_decode f hφ
  let D : ExpDatum R.hc R.S k := ⟨⟨W, hE.2.2.2.2 R s hs hmem hB W hW⟩, phase⟩
  refine ⟨D, hW, fun x t hx w => ?_⟩
  let a : A := ⟨(x, t), by simpa only [Fin.cast_eq_self] using hx⟩
  change (⟨z a, hvf a⟩ : VF R.M) = w ↔ _
  constructor
  · intro he
    have h := congrArg Subtype.val he
    rw [← h]
    exact hz a
  · intro h
    exact Subtype.ext (huniq a w.val w.property h).symm

private theorem shiftMax_ambient (R : HenRealization) (E : ExpCode p q k)
    (s : Fin p ⊕ Fin q → R.M) (c z : VF R.M) (x : Fin k ⊕ Fin E.A.m → R.M) :
    Holds R.ϖ shiftMax (Sum.elim (Sum.elim (ExpCode.snocParam s c.val) x)
      (Sum.elim ![z.val] Fin.elim0)) ↔ InMax (z - c) := by
  rw [holds_shiftMax]
  simp only [ExpCode.snocParam, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Matrix.cons_val_zero]
  rw [show iVFAdd z.val (iVFNeg c.val) = (z - c).val by rw [sub_eq_add_neg]; rfl,
    value_le_one, not_le]
  rfl

private theorem shiftCode_dom (R : HenRealization) (E : ExpCode p q k)
    (s : Fin p ⊕ Fin q → R.M)
    (D : ExpDatum R.hc R.S k) (hD : E.RealizesIn R.S R.ϖ s D)
    {ψ : LRVpt.Formula (ShiftVars p q k E.A.m)}
    (hqe : ∀ a, Holds R.ϖ ψ a ↔ Holds R.ϖ (exT (shiftGraph E ⊓ shiftMax)) a)
    (c : VF R.M) (x : Fin k → VF R.M) (t : Fin E.A.m → CanonicalRV.RVSort R.M) :
    Holds R.ϖ (shiftCode E ψ).dom (Sum.elim (ExpCode.snocParam s c.val) (mixedValues (x, t))) ↔
      (x, fun j => t (Fin.cast hD.choose.arity j)) ∈ D.shiftSet c := by
  have hA := hD.choose
  have hphase := hD.choose_spec
  change Holds R.ϖ (E.A.dom.relabel shiftOld ⊓ ψ) _ ↔ _
  rw [holds_inf, holds_relabel, shiftOld_assign, hqe, holds_exT]
  have hdom := hA.dom x t
  constructor
  · rintro ⟨hx, y, hy, h⟩
    rw [holds_inf] at h
    let z : VF R.M := ⟨y (Sum.inl 0), hy.1 0⟩
    have he : Sum.elim ![z.val] (Fin.elim0 : Fin 0 → R.M) = y := by
      funext i
      rcases i with i | i
      · rw [Fin.eq_zero i]; rfl
      · exact i.elim0
    refine ⟨hdom.mpr hx, ?_⟩
    have hz := (hphase x t (hdom.mpr hx) z).mpr (by
      rw [he]
      exact (shiftGraph_holds R.ϖ E s c.val _ y).mp h.1)
    rw [hz]
    exact (shiftMax_ambient R E s c z (mixedValues (x, t))).mp (he.symm ▸ h.2)
  · rintro ⟨hx, hc⟩
    let z := D.ξ ⟨_, hx⟩
    let y := Sum.elim ![z.val] (Fin.elim0 : Fin 0 → R.M)
    refine ⟨hdom.mp hx, y, ⟨fun i => ?_, fun i => i.elim0⟩, ?_⟩
    · rw [Fin.eq_zero i]
      exact z.property
    · refine (holds_inf R.ϖ _ _ _).mpr ⟨?_, (shiftMax_ambient R E s c z _).mpr hc⟩
      exact (shiftGraph_holds R.ϖ E s c.val _ y).mpr ((hphase x t hx z).mp rfl)

private theorem exists_coded_shift (R : HenRealization) (E : ExpCode p q k)
    (s : Fin p ⊕ Fin q → R.M) (hmem : ∀ i, s i ∈ R.S.base)
    (D : ExpDatum R.hc R.S k) (hD : E.RealizesIn R.S R.ϖ s D)
    {ψ : LRVpt.Formula (ShiftVars p q k E.A.m)}
    (hqe : ∀ a, Holds R.ϖ ψ a ↔ Holds R.ϖ (exT (shiftGraph E ⊓ shiftMax)) a)
    (c : VF R.M) (hc : c.val ∈ R.S.base) :
    ∃ W : BddObj R.hc R.S k, IsShift (le_refl R.S.base) D c W.1 ∧
      (shiftCode E ψ).Realizes R (ExpCode.snocParam s c.val) W.1 := by
  have hA := hD.choose
  let a := ExpCode.snocParam s c.val
  have ha (i : Fin (p + 1) ⊕ Fin q) : a i ∈ R.S.base := by
    rcases i with i | i
    · refine Fin.lastCases ?_ (fun j => ?_) i <;>
        simp [a, ExpCode.snocParam, hc, hmem]
    · exact hmem (Sum.inr i)
  let g : (Fin k ⊕ Fin E.A.m) → (Fin k ⊕ Fin D.obj.1.arity) :=
    Sum.map id (Fin.cast hA.arity.symm)
  have hdom (x : Fin k → VF R.M) (t : Fin D.obj.1.arity → CanonicalRV.RVSort R.M) :
      (x, t) ∈ D.shiftSet c ↔
        Holds R.ϖ (shiftCode E ψ).dom (Sum.elim a (mixedValues (x, t) ∘ g)) := by
    have hg : mixedValues (x, t) ∘ g = mixedValues (x, t ∘ Fin.cast hA.arity.symm) := by
      funext i
      rcases i with i | i <;> rfl
    rw [hg]
    simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using
      (shiftCode_dom R E s D hD hqe c x (t ∘ Fin.cast hA.arity.symm)).symm
  let X : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base
      (rawMixedSpace (M := R.M) k D.obj.1.arity) :=
    ⟨D.shiftSet c, codedDefinable R.hc R.S R.ϖ R.mem a ha
      ((shiftCode E ψ).dom.relabel (Sum.map id g)) (fun u => by
        rw [holds_relabel, Sum.elim_comp_map, Function.comp_id, ← mixedValues_decode u]
        exact hdom _ _)⟩
  have hX : X.carrier ⊆ D.obj.1.domain.carrier := fun _ h => h.choose
  let W := D.obj.1.restrict X hX
  refine ⟨⟨W, isBounded_restrict R.hc R.S D.obj.2 X hX⟩, ⟨X, hX, rfl, rfl⟩, ?_⟩
  refine ⟨hA.arity, ?_, ?_⟩
  · intro x t
    exact (shiftCode_dom R E s D hD hqe c x t).symm
  · intro w
    obtain ⟨γ, hγ, hω⟩ := hA.form ⟨w.val, hX w.property⟩
    refine ⟨γ, ?_, hω⟩
    intro j
    obtain ⟨v, hv, he⟩ := hγ j
    refine ⟨v, fun v' hv' => ?_, he⟩
    rw [show ((shiftCode E ψ).form.pres j).graph =
      (E.A.form.pres j).graph.relabel (Sum.map shiftOld id) by rfl, holds_relabel,
      Sum.elim_comp_map, shiftOld_assign, Function.comp_id]
    exact hv v' hv'

open CertificateCodes

private theorem ext_eq_of_mem {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    {l : ℕ} (a : Fin l → VF M) (ha : ∀ i, (a i).val ∈ S.base) :
    ext hc S a = S := by
  have he : (ext hc S a).base = S.base := le_antisymm (by
    intro x hx
    apply S.isBase.dclClosed
    exact definableClosure_mono (Set.union_subset Set.Subset.rfl (Set.range_subset_iff.mpr ha)) hx)
    (le_ext hc S a)
  cases S
  unfold ext PaperBase.extend at *
  congr

private theorem negligible_at_base (R : HenRealization) (D : Fin r → ExpDatum R.hc R.S k)
    (n : Fin r → ℤ) (h : StablyNegligible R.hc R.hv R.S D n)
    (d t : VF R.M) (hd : d.val ∈ R.S.base) (ht : t.val ∈ R.S.base) (htO : InO t) :
    ∃ j, Cond51Over R.hc R.hv R.S (le_refl R.S.base) D n d t j := by
  obtain ⟨j, hj⟩ := h d t htO
  refine ⟨j, ?_⟩
  have he : ext R.hc R.S ![d, t] = R.S :=
    ext_eq_of_mem R.hc R.S _ (fun i => by fin_cases i <;> assumption)
  unfold Cond51 at hj
  have transport (T : PaperBase R.M) (hST : R.S.base ≤ T.base) (heq : T = R.S)
      (hT : Cond51Over R.hc R.hv T hST D n d t j) :
      Cond51Over R.hc R.hv R.S (le_refl R.S.base) D n d t j := by
    subst T
    exact hT
  exact transport _ _ he hj

private theorem signed_sum_balance {G : Type} [AddCommGroup G]
    (n : Fin r → ℤ) (a b : Fin r → G) (h : ∑ i, n i • a i = ∑ i, n i • b i) :
    (∑ i, if 0 < n i then (n i).toNat • a i else (-n i).toNat • b i) =
      ∑ i, if 0 < n i then (n i).toNat • b i else (-n i).toNat • a i := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i, (n i • a i - n i • b i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : 0 < n i
      · simp only [hi, ite_true, ← natCast_zsmul, Int.toNat_of_nonneg hi.le]
      · simp only [hi, ite_false, ← natCast_zsmul,
          Int.toNat_of_nonneg (neg_nonneg.mpr (le_of_not_gt hi)), neg_zsmul]
        abel
    _ = 0 := by rw [Finset.sum_sub_distrib, h, sub_self]

private structure BoundedCode (R : HenRealization) (s : Fin p ⊕ Fin q → R.M) (k : ℕ) where
  code : VFCode p q k
  obj : BddObj R.hc R.S k
  qf : code.IsQF
  realizes : code.Realizes R s obj.1

namespace BoundedCode

variable {R : HenRealization} {s : Fin p ⊕ Fin q → R.M}

private def classOf (A : BoundedCode R s k) : BddK R.hc R.hv R.S k :=
  bddKClass R.hc R.hv R.S A.obj

private def empty : BoundedCode R s k :=
  ⟨emptyCode p q k, bddEmpty R.hc R.S k, emptyCode_qf, emptyCode_realizes R s⟩

private def coprod (A B : BoundedCode R s k) : BoundedCode R s k :=
  ⟨coprodCode A.code B.code, bddCoprod R.hc R.S A.obj B.obj, coprodCode_qf A.qf B.qf,
    coprodCode_realizes R A.realizes B.realizes⟩

private theorem classOf_empty : (empty (R := R) (s := s) (k := k)).classOf = 0 := by
  exact DiamondIntegral.Section3.groupClass_empty _

private theorem classOf_coprod (A B : BoundedCode R s k) :
    (A.coprod B).classOf = A.classOf + B.classOf := by
  change Algebra.GrothendieckAddGroup.of (bddPlusClass R.hc R.hv R.S
    (bddCoprod R.hc R.S A.obj B.obj)) = _
  rw [bddPlusClass_coprod, map_add]
  rfl

private def copies (A : BoundedCode R s k) : ℕ → BoundedCode R s k
  | 0 => empty
  | m + 1 => (copies A m).coprod A

private theorem classOf_copies (A : BoundedCode R s k) (m : ℕ) :
    (A.copies m).classOf = m • A.classOf := by
  induction m with
  | zero => simpa only [copies, zero_nsmul] using (classOf_empty (R := R) (s := s) (k := k))
  | succ m hm => rw [copies, classOf_coprod, hm, succ_nsmul]

private theorem vol_copies (A : BoundedCode R s k) (m : ℕ) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) :
    (A.copies m).code.volL L b c = m • A.code.volL L b c := by
  induction m with
  | zero => simpa only [copies, empty, zero_nsmul] using (emptyCode_vol (k := k) L b c)
  | succ m hm =>
    change (coprodCode _ _).volL L b c = _
    rw [coprodCode_vol, hm, succ_nsmul]

private theorem exists_coproduct (A : Fin r → BoundedCode R s k) (I : Finset (Fin r)) :
    ∃ C : BoundedCode R s k, C.classOf = ∑ i ∈ I, (A i).classOf ∧
      ∀ L b c, C.code.volL L b c = ∑ i ∈ I, (A i).code.volL L b c := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨empty, by rw [Finset.sum_empty, classOf_empty],
      fun L b c => by rw [Finset.sum_empty]; exact emptyCode_vol L b c⟩
  | insert i I hi ih =>
    obtain ⟨C, hC, hvol⟩ := ih
    refine ⟨(A i).coprod C, by rw [classOf_coprod, hC, Finset.sum_insert hi], fun L b c => ?_⟩
    change (coprodCode _ _).volL L b c = _
    rw [coprodCode_vol, hvol, Finset.sum_insert hi]

end BoundedCode

private def shiftParameter (j : Fin 3) : (Fin (p + 1) ⊕ Fin q) → (Fin (p + 3) ⊕ Fin q) :=
  Sum.map (Fin.lastCases (Fin.natAdd p j) (Fin.castAdd 3)) id

private def originalParameter : (Fin p ⊕ Fin q) → (Fin (p + 3) ⊕ Fin q) :=
  Sum.map (Fin.castAdd 3) id

private theorem shiftParameter_assign {K : Type} (s : Fin (p + 3) ⊕ Fin q → K) (j : Fin 3) :
    s ∘ shiftParameter j = ExpCode.snocParam (s ∘ originalParameter) (s (Sum.inl (Fin.natAdd p j))) := by
  funext i
  rcases i with i | i
  · refine Fin.lastCases ?_ (fun j' => ?_) i <;>
      simp [shiftParameter, originalParameter, ExpCode.snocParam, Function.comp_def]
  · rfl

private theorem leftBlock_assign (L : PointedLocalField) (b : Fin (p + 3) → L.carrier)
    (c : Fin q → L.RV) :
    L.assign b c ∘ originalParameter = L.assign (leftBlock b) c := by
  funext i
  rcases i with i | i <;> rfl

private theorem shiftParameter_local (L : PointedLocalField) (b : Fin (p + 3) → L.carrier)
    (c : Fin q → L.RV) (j : Fin 3) :
    L.assign b c ∘ shiftParameter j = L.assign (Fin.snoc (leftBlock b) (rightBlock b j)) c := by
  funext i
  rcases i with i | i
  · refine Fin.lastCases ?_ (fun i => ?_) i <;>
      simp [shiftParameter, leftBlock, rightBlock, PointedLocalField.assign, mixedAssign]
  · rfl

private def ShiftEquation (E : Fin r → ExpCode p q k) (n : Fin r → ℤ) : LocalProperty (p + 3) q :=
  fun L b c =>
    (∑ i, if 0 < n i then (n i).toNat • (E i).shiftVolL L (leftBlock b) c (rightBlock b 0)
      else (-n i).toNat • (E i).shiftVolL L (leftBlock b) c (rightBlock b 2)) =
    ∑ i, if 0 < n i then (n i).toNat • (E i).shiftVolL L (leftBlock b) c (rightBlock b 2)
      else (-n i).toNat • (E i).shiftVolL L (leftBlock b) c (rightBlock b 0)

private theorem shiftedEquation_at (R : HenRealization) (E : Fin r → ExpCode p q k)
    (n : Fin r → ℤ) (b : Fin (p + 3) ⊕ Fin q → R.base) (hb : IsSorted b)
    (ψ : ∀ i, LRVpt.Formula (ShiftVars p q k (E i).A.m))
    (hψ : ∀ i, (shiftCode (E i) (ψ i)).IsQF)
    (hagree : CertifiedAt (fun L b c => ∀ i, ShiftAgrees (E i) (ψ i) L b c)
      R.basePt (b ∘ originalParameter))
    (j : ℕ) (U V : Fin r → BddObj R.hc R.S k)
    (hU : ∀ i, (shiftCode (E i) (ψ i)).Realizes R
      (Subtype.val ∘ b ∘ shiftParameter 0) (U i).1)
    (hV : ∀ i, (shiftCode (E i) (ψ i)).Realizes R
      (Subtype.val ∘ b ∘ shiftParameter 2) (V i).1)
    (heq : ∑ i, n i • bddKClass R.hc R.hv R.S (bddProduct R.hc R.S (mPow R.hc R.S j) (U i)) =
      ∑ i, n i • bddKClass R.hc R.hv R.S (bddProduct R.hc R.S (mPow R.hc R.S j) (V i))) :
    CertifiedAt (ShiftEquation E n) R.basePt b := by
  classical
  let s := Subtype.val ∘ b
  let m := mPow R.hc R.S j
  let M := mPowCode (p + 3) q j
  let lift (i : Fin r) (a : Fin 3) (W : BddObj R.hc R.S k)
      (hW : (shiftCode (E i) (ψ i)).Realizes R (s ∘ shiftParameter a) W.1) :
      BoundedCode R s (j + k) :=
    ⟨M.prod (relabelParams (shiftCode (E i) (ψ i)) (shiftParameter a)), bddProduct R.hc R.S m W,
      VFCode.prod_isQF (mPowCode_qf j) (relabelParams_qf (hψ i) _),
      prod_realizes R (mPowCode_realizes R s j) (relabelParams_realizes R _ hW)⟩
  let C i := lift i 0 (U i) (hU i)
  let D i := lift i 2 (V i) (hV i)
  let left i := if 0 < n i then (C i).copies (n i).toNat else (D i).copies (-n i).toNat
  let right i := if 0 < n i then (D i).copies (n i).toNat else (C i).copies (-n i).toNat
  obtain ⟨A, hA, hAvol⟩ := BoundedCode.exists_coproduct left Finset.univ
  obtain ⟨B, hB, hBvol⟩ := BoundedCode.exists_coproduct right Finset.univ
  have he : A.classOf = B.classOf := by
    rw [hA, hB]
    simpa only [left, right, apply_ite BoundedCode.classOf, BoundedCode.classOf_copies] using
      signed_sum_balance n (fun i => (C i).classOf) (fun i => (D i).classOf) heq
  have hcert := bdd_cert R A.code B.code A.qf B.qf b hb A.obj B.obj A.realizes B.realizes he
  obtain ⟨φ, hφ, hφb⟩ := hagree
  have h' : CertifiedAt (fun L b' c => ∀ i, ShiftAgrees (E i) (ψ i) L (leftBlock b') c)
      R.basePt b := by
    refine ⟨φ.relabel originalParameter, ?_, (holds_relabel R.basePt _ _ _).mpr hφb⟩
    intro L b' c hL
    simp only [PointedLocalField.HoldsAt, holds_relabel, leftBlock_assign] at hL
    exact hφ L _ c hL
  apply certifiedAt_mono (hcert.and h')
  intro L b' c hlocal
  have hv (i : Fin r) (a : Fin 3) (W : BddObj R.hc R.S k)
      (hW : (shiftCode (E i) (ψ i)).Realizes R (s ∘ shiftParameter a) W.1) :
      (lift i a W hW).code.volL L b' c = (E i).shiftVolL L (leftBlock b') c (rightBlock b' a) := by
    change (M.prod _).volL L b' c = _
    rw [volL_prod _ _ (mPowCode_qf j) (relabelParams_qf (hψ i) _), mPowCode_vol, one_mul,
      relabelParams_vol _ _ L b' c _ _ (shiftParameter_local L b' c a)]
    exact shiftCode_vol (E i) (ψ i) L _ c (hlocal.2 i) _
  have hC (i : Fin r) : (C i).code.volL L b' c =
      (E i).shiftVolL L (leftBlock b') c (rightBlock b' 0) := hv i 0 (U i) (hU i)
  have hD (i : Fin r) : (D i).code.volL L b' c =
      (E i).shiftVolL L (leftBlock b') c (rightBlock b' 2) := hv i 2 (V i) (hV i)
  have hvol := hlocal.1.1
  rw [hAvol, hBvol] at hvol
  simpa only [ShiftEquation, left, right, apply_ite (fun X : BoundedCode R s (j + k) =>
    X.code.volL L b' c), BoundedCode.vol_copies, hC, hD] using hvol

private def shiftCoord {p q : ℕ} (j : Fin 3) : Fin (p + 3) ⊕ Fin q := Sum.inl (Fin.natAdd p j)

-- Naming both shift centers lets their codes use the same list of parameters.
private def translationGuard (p q : ℕ) : LRVpt.Formula (Fin (p + 3) ⊕ Fin q) :=
  incl.onFormula (intFormula (shiftCoord 1)) ⊓
    (Term.var (shiftCoord 2)).equal
      (Term.func (Sum.inl Fn.vfAdd) ![Term.var (shiftCoord 0), Term.var (shiftCoord 1)])

private theorem translationGuard_qf : (translationGuard p q).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF

private theorem translationGuard_holds {K : Type} [LRV.Structure K] (pt : K)
    (a : Fin (p + 3) ⊕ Fin q → K) :
    Holds pt (translationGuard p q) a ↔
      iLe iRVOne (iRv (a (shiftCoord 1))) ∧
        a (shiftCoord 2) = iVFAdd (a (shiftCoord 0)) (a (shiftCoord 1)) := by
  rw [translationGuard, holds_inf, holds_plain, intFormula, realize_rvLe,
    realize_oneTerm, realize_rvTerm]
  apply and_congr_right
  intro _
  change ((Term.var (shiftCoord 2)).equal _ : LRVpt.Formula _).Realize (M := Pointed K pt) a ↔ _
  rw [Formula.realize_equal, Term.realize_var]
  have he : (Term.func (Sum.inl Fn.vfAdd) ![Term.var (shiftCoord 0), Term.var (shiftCoord 1)] :
      LRVpt.Term (Fin (p + 3) ⊕ Fin q)).realize (M := Pointed K pt) a =
        iVFAdd (a (shiftCoord 0)) (a (shiftCoord 1)) :=
    Term.realize_functions_apply₂ (L := LRVpt) (M := Pointed K pt) (v := a)
      (f := Sum.inl Fn.vfAdd) (t₁ := Term.var (shiftCoord 0)) (t₂ := Term.var (shiftCoord 1))
  rw [he]

private theorem translationGuard_local (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (d t : L.carrier)
    (ht : t ∈ integers L.carrier) :
    L.HoldsAt (translationGuard p q) (Fin.append b ![d, t, d + t]) c := by
  change Holds L.pt (translationGuard p q) (L.assign (Fin.append b ![d, t, d + t]) c)
  rw [translationGuard_holds]
  open ACVFQE.Models.ConcreteValued in
  simp only [PointedLocalField.assign, mixedAssign, shiftCoord, Sum.elim_inl, Fin.append_right,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vfAdd_eq, rvMap_eq,
    rvOne_eq, le_inr, value_one, RVCalc.vrv_rv]
  exact ⟨ht, rfl⟩

private theorem append_nil {X : Type} (u : Fin q → X) (v : Fin 0 → X) :
    Fin.append u v = u :=
  funext fun i => Fin.append_left u v (show Fin q from i)

private theorem extend_sorted {K : Type} [LRV.Structure K]
    {s : Fin p ⊕ Fin q → K} {t : Fin 3 ⊕ Fin 0 → K} (hs : IsSorted s) (ht : IsSorted t) :
    IsSorted (appendAssign s t) := by
  constructor
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [appendAssign, Sum.elim_inl, Fin.append_left, Function.comp_apply] using hs.1 j
    · simpa only [appendAssign, Sum.elim_inl, Fin.append_right, Function.comp_apply] using ht.1 j
  · intro i
    change iRV (Fin.append (s ∘ Sum.inr) (t ∘ Sum.inr) i)
    rw [append_nil]
    exact hs.2 i

private theorem extend_original {K : Type} {s : Fin p ⊕ Fin q → K} {t : Fin 3 ⊕ Fin 0 → K} :
    appendAssign s t ∘ originalParameter = s := by
  funext i
  rcases i with i | i
  · simp only [Function.comp_apply, originalParameter, Sum.map_inl, appendAssign, Sum.elim_inl,
      Fin.append_left]
  · change Fin.append (s ∘ Sum.inr) (t ∘ Sum.inr) i = s (Sum.inr i)
    rw [append_nil]
    rfl

private theorem certifiedAt_equiv_back {K M : Type} [LRV.Structure K] [LRV.Structure M]
    (e : K ≃[LRV] M) {pt : K} {pt' : M} (he : e pt = pt') (P : LocalProperty p q)
    (s : Fin p ⊕ Fin q → K) (h : CertifiedAt P pt' (e ∘ s)) :
    CertifiedAt P pt s := by
  obtain ⟨φ, hφ, hs⟩ := h
  exact ⟨φ, hφ, (holds_equiv e φ s).mp (he.symm ▸ hs)⟩

/-- The certificate part of Theorem 5.4. -/
theorem thm54Cert : Thm54Cert := by
  classical
  intro p q k r B E n hE hstable K _ pt hK hsat s hs hsB
  obtain ⟨R, e, he⟩ := exists_henRealization pt hK
  let b := e ∘ s
  have hb : IsSorted b := (sorted_embedding e.toEmbedding s).mpr hs
  let a := Subtype.val ∘ b
  have ha : IsSorted a := (sorted_embedding R.S.base.subtype b).mpr hb
  have ham (i) : a i ∈ R.S.base := (b i).property
  have hbB : Holds R.basePt B b := he ▸ (holds_equiv e B s).mpr hsB
  by_cases hr : r = 0
  · subst r
    refine ⟨⊤, fun L x y _ => ⟨?_, ?_, ?_⟩, Formula.realize_top.mpr trivial⟩
    · exact fun i => i.elim0
    · exact fun i => i.elim0
    · intro d t ht
      rw [Finset.sum_of_isEmpty, Finset.sum_of_isEmpty]
  have haB : Holds R.ϖ B a :=
    (holds_substructure_iff_of_isQF R.S.base R.mem
      (hE ⟨0, Nat.pos_of_ne_zero hr⟩).1 b).mp hbB
  choose D hD using fun i => exists_expDatum R (E i) (hE i) a ha ham haB
  have hnegligible := hstable R a ha ham haB D hD
  choose ψ hψ hqe using fun i => pointedQE (exT (shiftGraph (E i) ⊓ shiftMax))
  have hq (i : Fin r) := shiftCode_qf (E i) (hE i).2.1 (hψ i)
  have hagree (i : Fin r) := shiftAgrees_certified R (E i) (hE i) b ha haB (ψ i) (hψ i)
    (hqe i R.M R.ϖ R.models_ACVFpt)
  have h1 := p1_certified R E hE b hb (fun i => (D i).obj) (fun i => (hD i).choose)
  have h2 := p2_certified R E ψ hq b hagree
  refine (certifiedAt_equiv_back e he _ s h1).and ((certifiedAt_equiv_back e he _ s h2).and ?_)
  apply certifiedAt_mono (certifiedAt_forall (p' := 3) (q' := 0) (ShiftEquation E n)
    (translationGuard p q) pt hK hsat s hs ?_)
  · intro L b' c hL d t ht
    have h := hL ![d, t, d + t] Fin.elim0 (by rw [append_nil]; exact translationGuard_local L b' c d t ht)
    have hleft : leftBlock (Fin.append b' ![d, t, d + t]) = b' :=
      funext fun i => Fin.append_left _ _ i
    have hzero : rightBlock (Fin.append b' ![d, t, d + t]) 0 = d :=
      (Fin.append_right b' ![d, t, d + t] 0).trans rfl
    have htwo : rightBlock (Fin.append b' ![d, t, d + t]) 2 = d + t :=
      (Fin.append_right b' ![d, t, d + t] 2).trans rfl
    simpa only [ShiftEquation, hleft, hzero, htwo, append_nil] using h
  · intro z hz hguard
    let bz := e ∘ appendAssign s z
    let az := Subtype.val ∘ bz
    have hbz : IsSorted bz := (sorted_embedding e.toEmbedding _).mpr (extend_sorted hs hz)
    have haz : IsSorted az := (sorted_embedding R.S.base.subtype bz).mpr hbz
    have haOrig : az ∘ originalParameter = a := by
      exact congrArg (fun w => Subtype.val ∘ e ∘ w) extend_original
    have hbOrig : bz ∘ originalParameter = b := congrArg (e ∘ ·) extend_original
    have hgBase : Holds R.basePt (translationGuard p q) bz :=
      he ▸ (holds_equiv e _ _).mpr hguard
    have hg := (translationGuard_holds R.ϖ az).mp
      ((holds_substructure_iff_of_isQF R.S.base R.mem translationGuard_qf bz).mp hgBase)
    let d : VF R.M := ⟨az (shiftCoord 0), haz.1 _⟩
    let t : VF R.M := ⟨az (shiftCoord 1), haz.1 _⟩
    let u : VF R.M := ⟨az (shiftCoord 2), haz.1 _⟩
    have hd : d.val ∈ R.S.base := (bz (shiftCoord 0)).property
    have ht : t.val ∈ R.S.base := (bz (shiftCoord 1)).property
    have hu : u.val ∈ R.S.base := (bz (shiftCoord 2)).property
    have htO : InO t := (one_le_value t).mp hg.1
    have hdt : u = d + t := Subtype.ext hg.2
    obtain ⟨j, hj⟩ := negligible_at_base R D n hnegligible d t hd ht htO
    choose U hsU hU using fun i => exists_coded_shift R (E i) a ham (D i) (hD i)
      (hqe i R.M R.ϖ R.models_ACVFpt) d hd
    choose V hsV hV using fun i => exists_coded_shift R (E i) a ham (D i) (hD i)
      (hqe i R.M R.ϖ R.models_ACVFpt) u hu
    have hU' (i : Fin r) : (shiftCode (E i) (ψ i)).Realizes R
        (az ∘ shiftParameter 0) (U i).1 := by
      rw [shiftParameter_assign, haOrig]
      exact hU i
    have hV' (i : Fin r) : (shiftCode (E i) (ψ i)).Realizes R
        (az ∘ shiftParameter 2) (V i).1 := by
      rw [shiftParameter_assign, haOrig]
      exact hV i
    have heq := hj U V hsU (fun i => hdt ▸ hsV i)
    have hac : CertifiedAt (fun L b c => ∀ i, ShiftAgrees (E i) (ψ i) L b c)
        R.basePt (bz ∘ originalParameter) :=
      hbOrig.symm ▸ certifiedAt_fin _ hagree
    apply certifiedAt_equiv_back e he _ (appendAssign s z)
    exact shiftedEquation_at R E n bz hbz ψ hq hac j U V hU' hV' heq

end SpecializingHK.PaperII.Section5
