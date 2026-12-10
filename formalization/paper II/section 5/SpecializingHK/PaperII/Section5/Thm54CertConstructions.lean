import SpecializingHK.PaperII.Section5.Interfaces

/-!
# Codes for the products and disjoint unions in Theorem 5.4

The disjoint union uses the tag and padding of Paper I's bounded coproduct.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF RV rvFiniteValue)

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4
open SpecializingHK.PaperI.Section5

namespace CertificateCodes

open Lean Elab Command in
local elab "open_construction_helpers" : command => do
  let names := [
    mkPrivateNameCore `SpecializingHK.PaperI.Section4.Constructions `SpecializingHK.PaperI.Section4,
    mkPrivateNameCore `SpecializingHK.PaperI.Section5.Grading `SpecializingHK.PaperI.Section5]
  modifyScope fun scope =>
    {scope with openDecls := (names.map (fun n => .simple n []) ++ scope.openDecls)}

open_construction_helpers

variable {p q p' q' k l : ℕ}

private theorem holdRelabel {K α β : Type} [LRV.Structure K] (pt : K)
    (φ : LRVpt.Formula α) (f : α → β) (a : β → K) :
    Holds pt (φ.relabel f) a ↔ Holds pt φ (a ∘ f) := Formula.realize_relabel

private theorem holdInf {K α : Type} [LRV.Structure K] (pt : K)
    (φ ψ : LRVpt.Formula α) (a : α → K) :
    Holds pt (φ ⊓ ψ) a ↔ Holds pt φ a ∧ Holds pt ψ a := Formula.realize_inf

private def Presents (R : HenRealization) {α : Type} (F : FormCode α) (a : α → R.M)
    (g : Γ R.M) : Prop :=
  ∃ γ : Fin F.r → Γ R.M,
    (∀ j, ∃ t : RV R.M,
      (∀ t' : R.M, iRV t' →
        (Holds R.ϖ (F.pres j).graph (Sum.elim a (fun _ => t')) ↔ t' = t.val.val)) ∧
      γ j ^ (F.pres j).n = rvFiniteValue t) ∧
    g = ∏ j, γ j

private theorem presents_relabel (R : HenRealization) {α β : Type} (F : FormCode α)
    (f : α → β) (a : β → R.M) (g : Γ R.M) :
    Presents R (F.relabel f) a g ↔ Presents R F (a ∘ f) g := by
  unfold Presents
  simp only [FormCode.relabel, PresCode.relabel, holdRelabel, Sum.elim_comp_map, Function.comp_id]

private theorem presents_join (R : HenRealization) {α : Type} {F G : FormCode α}
    {a : α → R.M} {g h : Γ R.M} (hF : Presents R F a g) (hG : Presents R G a h) :
    Presents R (FormCode.join F G) a (g * h) := by
  obtain ⟨γ, hγ, rfl⟩ := hF
  obtain ⟨η, hη, rfl⟩ := hG
  refine ⟨Fin.append γ η, ?_, ?_⟩
  · change ∀ j : Fin (F.r + G.r), _
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · simpa only [FormCode.join, Fin.append_left] using hγ j
    · simpa only [FormCode.join, Fin.append_right] using hη j
  · change _ = ∏ j : Fin (F.r + G.r), Fin.append γ η j
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]

/-- Relabel the parameter variables of a code. -/
def relabelParams (A : VFCode p q k) (f : (Fin p ⊕ Fin q) → (Fin p' ⊕ Fin q')) : VFCode p' q' k :=
  ⟨A.m, A.dom.relabel (Sum.map f id), A.form.relabel (Sum.map f id)⟩

theorem relabelParams_qf {A : VFCode p q k} (hA : A.IsQF)
    (f : (Fin p ⊕ Fin q) → (Fin p' ⊕ Fin q')) : (relabelParams A f).IsQF :=
  ⟨isQF_relabel hA.1 _, fun j => isQF_relabel (hA.2 j) _⟩

theorem relabelParams_realizes (R : HenRealization) {A : VFCode p q k}
    {s : Fin p' ⊕ Fin q' → R.M} {W : VFCode.Obj R k}
    (f : (Fin p ⊕ Fin q) → (Fin p' ⊕ Fin q')) (h : A.Realizes R (s ∘ f) W) :
    (relabelParams A f).Realizes R s W := by
  refine ⟨h.arity, ?_, ?_⟩
  · intro x t
    simpa only [relabelParams, holdRelabel, Sum.elim_comp_map, Function.comp_id] using h.dom x t
  · intro w
    change Presents R (A.form.relabel (Sum.map f id)) _ _
    rw [presents_relabel, Sum.elim_comp_map, Function.comp_id]
    exact h.form w

theorem relabelParams_vol (A : VFCode p q k)
    (f : (Fin p ⊕ Fin q) → (Fin p' ⊕ Fin q')) (L : PointedLocalField)
    (b : Fin p' → L.carrier) (c : Fin q' → L.RV)
    (u : Fin p → L.carrier) (v : Fin q → L.RV)
    (h : L.assign b c ∘ f = L.assign u v) :
    (relabelParams A f).volL L b c = A.volL L u v := by
  apply tsum_congr
  intro t
  have hset : (relabelParams A f).fibreL L b c t = A.fibreL L u v t := by
    ext x
    change Holds L.pt (A.dom.relabel (Sum.map f id)) _ ↔ _
    rw [holdRelabel, VFCode.assignL, Sum.elim_comp_map, h, Function.comp_id]
    rfl
  rw [hset]
  apply lintegral_congr
  intro x
  congr 1
  change (A.form.relabel (Sum.map f id)).valueL L _ = A.form.valueL L _
  rw [form_relabel_value, VFCode.assignL, Sum.elim_comp_map, h, Function.comp_id]
  rfl

theorem prod_realizes (R : HenRealization) {A : VFCode p q k} {B : VFCode p q l}
    {s : Fin p ⊕ Fin q → R.M} {U : VFCode.Obj R k} {V : VFCode.Obj R l}
    (hA : A.Realizes R s U) (hB : B.Realizes R s V) :
    (A.prod B).Realizes R s (U.product V) := by
  have hAr : U.arity = A.m := hA.arity
  have hBr : V.arity = B.m := hB.arity
  have hPr : (U.product V).arity = (A.prod B).m := congrArg₂ (· + ·) hAr hBr
  refine ⟨hPr, ?_, ?_⟩
  · intro x t
    change (_, _) ∈ (gammaGroundMixedProductDomain U.domain V.domain).carrier ↔ _
    rw [mem_gammaGroundMixedProductDomain]
    have hl (i : Fin U.arity) :
        Fin.cast hPr (Fin.castAdd V.arity i) = Fin.castAdd B.m (Fin.cast hAr i) :=
      Fin.ext rfl
    have hr (i : Fin V.arity) :
        Fin.cast hPr (Fin.natAdd U.arity i) = Fin.natAdd A.m (Fin.cast hBr i) :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, hAr])
    change _ ↔ Holds R.ϖ (_ ⊓ _) _
    simp only [VFCode.prod, holdInf, holdRelabel, vfMap, Sum.elim_comp_map, Function.comp_id]
    refine and_congr ?_ ?_
    · exact hA.dom (x ∘ Fin.castAdd l) (t ∘ Fin.castAdd B.m)
    · have he : (fun j => t (Fin.cast hPr j)) ∘ Fin.natAdd U.arity =
          (fun j => t (Fin.natAdd A.m (Fin.cast hBr j))) := funext fun i => congrArg t (hr i)
      rw [he]
      exact hB.dom (x ∘ Fin.natAdd k) (t ∘ Fin.natAdd A.m)
  · intro w
    let u := gammaGroundMeasuredVFProductLeft U V w
    let v := gammaGroundMeasuredVFProductRight U V w
    let a := Sum.elim s (mixedValues (w.val.1, w.val.2 ∘ Fin.cast hPr.symm))
    let f := vfMap (P := Fin p ⊕ Fin q) (Fin.castAdd l : Fin k → _) (Fin.castAdd B.m : Fin A.m → _)
    let g := vfMap (P := Fin p ⊕ Fin q) (Fin.natAdd k : Fin l → _) (Fin.natAdd A.m : Fin B.m → _)
    change Presents R (FormCode.join (A.form.relabel f) (B.form.relabel g)) a _
    rw [GammaGroundMeasuredVFData.product_form]
    apply presents_join
    · rw [presents_relabel]
      have he (i : Fin A.m) :
          Fin.cast hPr.symm (Fin.castAdd B.m i) =
            Fin.castAdd V.arity (Fin.cast hAr.symm i) := Fin.ext rfl
      have hf : a ∘ f = Sum.elim s (Sum.elim (vfValues u.val.1)
          (fun i => (u.val.2 (Fin.cast hAr.symm i)).val)) := by
        rw [show u.val = (w.val.1 ∘ Fin.castAdd l, w.val.2 ∘ Fin.castAdd V.arity) from
          productLeft_val R.hc R.S U V w]
        funext i
        rcases i with i | (i | i)
        · rfl
        · rfl
        · change (w.val.2 (Fin.cast hPr.symm (Fin.castAdd B.m i))).val =
            (w.val.2 (Fin.castAdd V.arity (Fin.cast hAr.symm i))).val
          rw [he]
      rw [hf]
      exact hA.form u
    · rw [presents_relabel]
      have he (i : Fin B.m) :
          Fin.cast hPr.symm (Fin.natAdd A.m i) =
            Fin.natAdd U.arity (Fin.cast hBr.symm i) :=
        Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, hAr])
      have hg : a ∘ g = Sum.elim s (Sum.elim (vfValues v.val.1)
          (fun i => (v.val.2 (Fin.cast hBr.symm i)).val)) := by
        rw [show v.val = (w.val.1 ∘ Fin.natAdd k, w.val.2 ∘ Fin.natAdd U.arity) from
          productRight_val R.hc R.S U V w]
        funext i
        rcases i with i | (i | i)
        · rfl
        · rfl
        · change (w.val.2 (Fin.cast hPr.symm (Fin.natAdd A.m i))).val =
            (w.val.2 (Fin.natAdd U.arity (Fin.cast hBr.symm i))).val
          rw [he]
      rw [hg]
      exact hB.form v

/-- The empty code in any degree. -/
def emptyCode (p q k : ℕ) : VFCode p q k := ⟨0, ⊥, FormCode.zero⟩

theorem emptyCode_qf : (emptyCode p q k).IsQF :=
  ⟨BoundedFormula.isQF_bot, fun i => i.elim0⟩

theorem emptyCode_realizes (R : HenRealization) (s : Fin p ⊕ Fin q → R.M) :
    (emptyCode p q k).Realizes R s (bddEmpty R.hc R.S k).1 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x t
    change False ↔ Holds R.ϖ (⊥ : LRVpt.Formula _) _
    exact Formula.realize_bot.symm
  · exact fun w => w.property.elim

theorem emptyCode_vol (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV) :
    (emptyCode p q k).volL L b c = 0 := by
  unfold VFCode.volL
  have he (t : Fin 0 → L.RV) : (emptyCode p q k).fibreL L b c t = ∅ := by
    ext x
    exact Formula.realize_bot
  simp only [he, setLIntegral_empty, tsum_zero]

private def unitCode (p q : ℕ) : VFCode p q 0 := ⟨0, ⊤, FormCode.zero⟩

private theorem unitCode_qf : (unitCode p q).IsQF :=
  ⟨BoundedFormula.IsQF.top, fun i => i.elim0⟩

private theorem unitCode_realizes (R : HenRealization) (s : Fin p ⊕ Fin q → R.M) :
    (unitCode p q).Realizes R s (bddUnit R.hc R.S).1 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x t
    change True ↔ Holds R.ϖ (⊤ : LRVpt.Formula _) _
    exact Formula.realize_top.symm
  · intro w
    change Presents R FormCode.zero _ 1
    exact ⟨Fin.elim0, fun i => i.elim0,
      (Finset.prod_of_isEmpty (f := (Fin.elim0 : Fin 0 → Γ R.M)) _).symm⟩

private theorem unitCode_vol (L : PointedLocalField) (b : Fin p → L.carrier)
    (c : Fin q → L.RV) : (unitCode p q).volL L b c = 1 := by
  unfold VFCode.volL
  change (∑' t : Fin 0 → L.RV, ∫⁻ x in (unitCode p q).fibreL L b c t,
    qpowQ L.carrier ((unitCode p q).formL L b c x t) ∂(haarPi L.carrier 0)) = 1
  rw [tsum_eq_single (Fin.elim0 : Fin 0 → L.RV)]
  · have hf : (unitCode p q).fibreL L b c Fin.elim0 = Set.univ := by
      ext x
      exact Formula.realize_top
    have hform (x) : (unitCode p q).formL L b c x Fin.elim0 = 0 := by
      change FormCode.zero.valueL L _ = 0
      simp [FormCode.valueL, FormCode.zero]
    have hzero : qpowQ L.carrier 0 = 1 := (qpowQ_coe_int (L := L.carrier) 0).trans qpow_zero
    simp only [hf, hform, Measure.restrict_univ, hzero, lintegral_const, one_mul]
    change Measure.pi (fun _ : Fin 0 => _) Set.univ = _
    rw [Measure.pi_univ, Finset.prod_of_isEmpty]
  · intro t ht
    exact (ht (Subsingleton.elim _ _)).elim

/-- A code for the unit-volume factor `𝔪^j`. -/
def mPowCode (p q : ℕ) : (j : ℕ) → VFCode p q j
  | 0 => unitCode p q
  | j + 1 => (mPowCode p q j).prod (codeMParams p q)

theorem mPowCode_qf (j : ℕ) : (mPowCode p q j).IsQF := by
  induction j with
  | zero => exact unitCode_qf
  | succ j hj => exact VFCode.prod_isQF hj (codeMParams_isQF p q)

theorem mPowCode_realizes (R : HenRealization) (s : Fin p ⊕ Fin q → R.M) (j : ℕ) :
    (mPowCode p q j).Realizes R s (mPow R.hc R.S j).1 := by
  induction j with
  | zero => exact unitCode_realizes R s
  | succ j hj => exact prod_realizes R hj (codeMParams_realizes R.hc R.S R.ϖ s)

theorem mPowCode_vol (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (j : ℕ) : (mPowCode p q j).volL L b c = 1 := by
  induction j with
  | zero => exact unitCode_vol L b c
  | succ j hj =>
    rw [mPowCode, volL_prod _ _ (mPowCode_qf j) (codeMParams_isQF p q), hj, codeMParams_volL, mul_one]

private def leftIndex {m n : ℕ} (i : Fin m) : Fin (1 + (m + n)) :=
  Fin.natAdd 1 (Fin.castAdd n i)

private def rightIndex {m n : ℕ} (i : Fin n) : Fin (1 + (m + n)) :=
  Fin.natAdd 1 (Fin.natAdd m i)

private def tagRVs {α : Type} {m n : ℕ} (d : α) (u : Fin m → α) (v : Fin n → α) :
    Fin (1 + (m + n)) → α :=
  Fin.append (fun _ : Fin 1 => d) (Fin.append u v)

@[simp] private theorem tagRVs_left {α : Type} {m n : ℕ} (d : α) (u : Fin m → α)
    (v : Fin n → α) : tagRVs d u v ∘ leftIndex = u := by
  funext i
  simp [tagRVs, leftIndex]

@[simp] private theorem tagRVs_right {α : Type} {m n : ℕ} (d : α) (u : Fin m → α)
    (v : Fin n → α) : tagRVs d u v ∘ rightIndex = v := by
  funext i
  simp [tagRVs, rightIndex]

@[simp] private theorem tagRVs_head {α : Type} {m n : ℕ} (d : α) (u : Fin m → α)
    (v : Fin n → α) : tagRVs d u v (Fin.castAdd (m + n) 0) = d := by
  simp [tagRVs]

private theorem tagRVs_decompose {α : Type} {m n : ℕ} (t : Fin (1 + (m + n)) → α) :
    tagRVs (t (Fin.castAdd (m + n) 0)) (t ∘ leftIndex) (t ∘ rightIndex) = t := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.eq_zero j, tagRVs_head]
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;>
      simp [tagRVs, leftIndex, rightIndex]

private theorem tagRVs_map {α β : Type} {m n : ℕ} (f : α → β) (d : α)
    (u : Fin m → α) (v : Fin n → α) :
    f ∘ tagRVs d u v = tagRVs (f d) (f ∘ u) (f ∘ v) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [tagRVs, Function.comp_apply, Fin.append_left]
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;>
      simp only [tagRVs, Function.comp_apply, Fin.append_left, Fin.append_right]

private def zeros {α β : Type} [Finite β] (f : β → α) : LRVpt.Formula α :=
  Formula.iInf fun i => isZero (f i)

private theorem zeros_qf {α β : Type} [Finite β] (f : β → α) : (zeros f).IsQF := by
  classical
  have h (l : List β) : ((l.map (fun i => isZero (f i))).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons i l ih => exact (isZero_qf (f i)).inf ih
  exact h _

private abbrev CoprodVars (p q k m n : ℕ) :=
  (Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (1 + (m + n)))

private def coprodTag {p q k m n : ℕ} : CoprodVars p q k m n :=
  Sum.inr (Sum.inr (Fin.castAdd (m + n) 0))

/-- A disjoint-union code in the same RV coordinates as `bddCoprod`. -/
def coprodCode (A B : VFCode p q k) : VFCode p q k :=
  let f := vfMap id (leftIndex (n := B.m))
  let g := vfMap id (rightIndex (m := A.m))
  let left := isZero (coprodTag (p := p) (q := q) (k := k) (m := A.m) (n := B.m))
  let right := isOne (coprodTag (p := p) (q := q) (k := k) (m := A.m) (n := B.m))
  ⟨1 + (A.m + B.m), branches left right
    (A.dom.relabel f ⊓ zeros (Sum.inr ∘ Sum.inr ∘ rightIndex))
    (B.dom.relabel g ⊓ zeros (Sum.inr ∘ Sum.inr ∘ leftIndex)),
    FormCode.join (FormCode.guard (A.form.relabel f) left right)
      (FormCode.guard (B.form.relabel g) right left)⟩

theorem coprodCode_qf {A B : VFCode p q k} (hA : A.IsQF) (hB : B.IsQF) :
    (coprodCode A B).IsQF :=
  ⟨branches_qf (isZero_qf _) (isOne_qf _)
      ((isQF_relabel hA.1 _).inf (zeros_qf _))
      ((isQF_relabel hB.1 _).inf (zeros_qf _)),
    form_join_qf (form_guard_qf (form_relabel_qf hA.2 _) (isZero_qf _) (isOne_qf _))
      (form_guard_qf (form_relabel_qf hB.2 _) (isOne_qf _) (isZero_qf _))⟩

private theorem rvOneTerm_realize {K α : Type} [LRV.Structure K] (pt : K) (a : α → K) :
    (PtTerm.rvOne : LRVpt.Term α).realize (M := Pointed K pt) a = iRVOne := by
  change Structure.funMap (L := LRV) Fn.rvOne _ = Structure.funMap (L := LRV) Fn.rvOne _
  exact congrArg (Structure.funMap (L := LRV) (M := K) Fn.rvOne) (Subsingleton.elim _ _)

private theorem rvZeroTerm_realize {K α : Type} [LRV.Structure K] (pt : K) (a : α → K) :
    (PtTerm.rvZero : LRVpt.Term α).realize (M := Pointed K pt) a = iRVZero := by
  change Structure.funMap (L := LRV) Fn.rvZero _ = Structure.funMap (L := LRV) Fn.rvZero _
  exact congrArg (Structure.funMap (L := LRV) (M := K) Fn.rvZero) (Subsingleton.elim _ _)

private theorem holdOne {K α : Type} [LRV.Structure K] (pt : K) (a : α → K) (i : α) :
    Holds pt (isOne i) a ↔ a i = iRVOne := by
  change ((Term.var i).equal PtTerm.rvOne).Realize (M := Pointed K pt) a ↔ _
  rw [Formula.realize_equal, Term.realize_var, rvOneTerm_realize]

private theorem holdZero {K α : Type} [LRV.Structure K] (pt : K) (a : α → K) (i : α) :
    Holds pt (isZero i) a ↔ a i = iRVZero := by
  change ((Term.var i).equal PtTerm.rvZero).Realize (M := Pointed K pt) a ↔ _
  rw [Formula.realize_equal, Term.realize_var, rvZeroTerm_realize]

private theorem holdZeros {K α β : Type} [LRV.Structure K] [Finite β] (pt : K)
    (a : α → K) (f : β → α) : Holds pt (zeros f) a ↔ ∀ i, a (f i) = iRVZero := by
  change (Formula.iInf _).Realize (M := Pointed K pt) a ↔ _
  rw [Formula.realize_iInf]
  exact forall_congr' fun i => holdZero pt a (f i)

private theorem holdBranches {K α : Type} [LRV.Structure K] (pt : K)
    (a : α → K) (on off φ ψ : LRVpt.Formula α) :
    Holds pt (branches on off φ ψ) a ↔
      (Holds pt on a ∧ Holds pt φ a) ∨ (Holds pt off a ∧ Holds pt ψ a) := by
  change ((on ⊓ φ) ⊔ (off ⊓ ψ)).Realize (M := Pointed K pt) a ↔ _
  simp only [Formula.realize_sup, Formula.realize_inf]
  rfl

private theorem holdCoprodDom {K : Type} [LRV.Structure K] (pt : K)
    (A B : VFCode p q k) (s : Fin p ⊕ Fin q → K)
    (x : Fin k → K) (d : K) (u : Fin A.m → K) (v : Fin B.m → K) :
    Holds pt (coprodCode A B).dom (Sum.elim s (Sum.elim x (tagRVs d u v))) ↔
      (d = iRVZero ∧ Holds pt A.dom (Sum.elim s (Sum.elim x u)) ∧ v = fun _ => iRVZero) ∨
      (d = iRVOne ∧ Holds pt B.dom (Sum.elim s (Sum.elim x v)) ∧ u = fun _ => iRVZero) := by
  simp only [coprodCode, holdBranches, holdInf, holdRelabel, holdZero, holdOne, holdZeros,
    vfMap, Sum.elim_comp_map, Function.comp_id, tagRVs_left, tagRVs_right, coprodTag,
    Sum.elim_inr, tagRVs_head]
  simp only [funext_iff, Function.comp_apply, Sum.elim_inr, tagRVs, leftIndex, rightIndex,
    Fin.append_right, Fin.append_left]

private theorem presents_guard_on (R : HenRealization) {α : Type}
    (F : FormCode α) (on off : LRVpt.Formula α) (a : α → R.M) (g : Γ R.M)
    (hon : Holds R.ϖ on a) (hoff : ¬ Holds R.ϖ off a) (h : Presents R F a g) :
    Presents R (FormCode.guard F on off) a g := by
  obtain ⟨γ, hγ, hprod⟩ := h
  refine ⟨γ, fun j => ?_, hprod⟩
  obtain ⟨t, ht, he⟩ := hγ j
  refine ⟨t, fun t' ht' => ?_, he⟩
  change Holds R.ϖ (branches (on.relabel Sum.inl) (off.relabel Sum.inl)
    (F.pres j).graph (isOne (Sum.inr 0))) _ ↔ _
  simpa only [holdBranches, holdRelabel, Sum.elim_comp_inl, hon, hoff, true_and,
    false_and, or_false] using ht t' ht'

private theorem presents_guard_off (R : HenRealization) {α : Type}
    (F : FormCode α) (on off : LRVpt.Formula α) (a : α → R.M)
    (hon : ¬ Holds R.ϖ on a) (hoff : Holds R.ϖ off a) :
    Presents R (FormCode.guard F on off) a 1 := by
  let t : RV R.M := DiamondIntegral.Section2.rvOne
  have ht : t.val.val = iRVOne := by
    change (CanonicalRV.encodedRv (1 : VF R.M)).val = _
    rw [RVOperations.rv_one, RVOperations.one_val]
  have hv : rvFiniteValue t = 1 := by
    apply Subtype.ext
    rw [DiamondIntegral.Section2.rvFiniteValue_val]
    have he : t.val = 1 := Subtype.ext (ht.trans RVOperations.one_val.symm)
    rw [he, RVOperations.vrv_one (M := R.M), Values.gamma_val_one]
  refine ⟨fun _ => 1, fun j => ⟨t, fun t' _ => ?_, by simp only [one_pow, hv]⟩, by simp⟩
  change Holds R.ϖ (branches (on.relabel Sum.inl) (off.relabel Sum.inl)
    (F.pres j).graph (isOne (Sum.inr 0))) _ ↔ _
  simp only [holdBranches, holdRelabel, Sum.elim_comp_inl, hon, hoff, false_and,
    true_and, false_or, holdOne, Sum.elim_inr, ht]

private theorem coprod_form_left (R : HenRealization) (A B : VFCode p q k)
    (s : Fin p ⊕ Fin q → R.M) (x : Fin k → R.M) (u : Fin A.m → R.M) (v : Fin B.m → R.M)
    (g : Γ R.M) (h : Presents R A.form (Sum.elim s (Sum.elim x u)) g)
    (hne : (iRVZero : R.M) ≠ iRVOne) :
    Presents R (coprodCode A B).form (Sum.elim s (Sum.elim x (tagRVs iRVZero u v))) g := by
  rw [← mul_one g]
  apply presents_join
  · apply presents_guard_on
    · simp only [holdZero, coprodTag, Sum.elim_inr, tagRVs_head]
    · simpa only [holdOne, coprodTag, Sum.elim_inr, tagRVs_head] using hne
    · rw [presents_relabel, vfMap, Sum.elim_comp_map, Sum.elim_comp_map,
        Function.comp_id, tagRVs_left]
      exact h
  · apply presents_guard_off
    · simpa only [holdOne, coprodTag, Sum.elim_inr, tagRVs_head] using hne
    · simp only [holdZero, coprodTag, Sum.elim_inr, tagRVs_head]

private theorem coprod_form_right (R : HenRealization) (A B : VFCode p q k)
    (s : Fin p ⊕ Fin q → R.M) (x : Fin k → R.M) (u : Fin A.m → R.M) (v : Fin B.m → R.M)
    (g : Γ R.M) (h : Presents R B.form (Sum.elim s (Sum.elim x v)) g)
    (hne : (iRVZero : R.M) ≠ iRVOne) :
    Presents R (coprodCode A B).form (Sum.elim s (Sum.elim x (tagRVs iRVOne u v))) g := by
  rw [← one_mul g]
  apply presents_join
  · apply presents_guard_off
    · simpa only [holdZero, coprodTag, Sum.elim_inr, tagRVs_head] using Ne.symm hne
    · simp only [holdOne, coprodTag, Sum.elim_inr, tagRVs_head]
  · apply presents_guard_on
    · simp only [holdOne, coprodTag, Sum.elim_inr, tagRVs_head]
    · simpa only [holdZero, coprodTag, Sum.elim_inr, tagRVs_head] using Ne.symm hne
    · rw [presents_relabel, vfMap, Sum.elim_comp_map, Sum.elim_comp_map,
        Function.comp_id, tagRVs_right]
      exact h

private theorem tagRVs_inj {α : Type} {m n : ℕ} {d e : α} {u u' : Fin m → α}
    {v v' : Fin n → α} :
    tagRVs d u v = tagRVs e u' v' ↔ d = e ∧ u = u' ∧ v = v' := by
  constructor
  · intro h
    exact ⟨by simpa only [tagRVs_head] using congrFun h (Fin.castAdd (m + n) 0),
      by simpa only [tagRVs_left] using congrArg (· ∘ leftIndex) h,
      by simpa only [tagRVs_right] using congrArg (· ∘ rightIndex) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private theorem rvZero_ne_one (R : HenRealization) : (iRVZero : R.M) ≠ iRVOne := by
  intro he
  have he' : (0 : CanonicalRV.RVSort R.M) = 1 := Subtype.ext (by
    rw [RVOperations.zero_val (M := R.M), RVOperations.one_val (M := R.M)]
    exact he)
  exact zero_ne_one he'

theorem coprodCode_realizes (R : HenRealization) {A B : VFCode p q k}
    {s : Fin p ⊕ Fin q → R.M} {U V : VFCode.Obj R k} (hA : A.Realizes R s U) (hB : B.Realizes R s V) :
    (coprodCode A B).Realizes R s (gammaGroundMeasuredVFCoprod U V) := by
  obtain ⟨m, X, hX, ω⟩ := U
  obtain ⟨n, Y, hY, η⟩ := V
  have hm : m = A.m := hA.arity
  have hn : n = B.m := hB.arity
  subst m
  subst n
  let U : VFCode.Obj R k := ⟨A.m, X, hX, ω⟩
  let V : VFCode.Obj R k := ⟨B.m, Y, hY, η⟩
  have hU : A.Realizes R s U := hA
  have hV : B.Realizes R s V := hB
  change (coprodCode A B).Realizes R s (gammaGroundMeasuredVFCoprod U V)
  refine ⟨rfl, ?_, ?_⟩
  · intro x t
    change (x, t) ∈ (gammaGroundMeasuredVFCoprod U V).domain.carrier ↔
      Holds R.ϖ (coprodCode A B).dom (Sum.elim s (Sum.elim (vfValues x) (rvValues t)))
    have hs (d : CanonicalRV.RVSort R.M) (u : Fin A.m → CanonicalRV.RVSort R.M)
        (v : Fin B.m → CanonicalRV.RVSort R.M) :
        (x, tagRVs d u v) ∈ (gammaGroundMeasuredVFCoprod U V).domain.carrier ↔
          Holds R.ϖ (coprodCode A B).dom
            (Sum.elim s (Sum.elim (vfValues x) (rvValues (tagRVs d u v)))) := by
      have hleft : (x, u) ∈ X.carrier ↔ Holds R.ϖ A.dom (Sum.elim s (Sum.elim (vfValues x) (rvValues u))) :=
        hU.dom x u
      have hright : (x, v) ∈ Y.carrier ↔ Holds R.ϖ B.dom (Sum.elim s (Sum.elim (vfValues x) (rvValues v))) :=
        hV.dom x v
      have htag : rvValues (tagRVs d u v) = tagRVs d.val (rvValues u) (rvValues v) :=
        tagRVs_map Subtype.val d u v
      rw [htag, holdCoprodDom, ← hleft, ← hright,
        mem_gammaGroundMeasuredVFCoprod]
      constructor
      · rintro (⟨⟨⟨a, b⟩, hb⟩, h⟩ | ⟨⟨⟨a, b⟩, hb⟩, h⟩)
        · obtain ⟨rfl, hh⟩ := Prod.mk.inj h
          have hh' := tagRVs_inj.mp hh
          obtain ⟨hd, rfl, rfl⟩ := hh'
          exact Or.inl ⟨(congrArg Subtype.val hd).symm, hb, rfl⟩
        · obtain ⟨rfl, hh⟩ := Prod.mk.inj h
          have hh' := tagRVs_inj.mp hh
          obtain ⟨hd, rfl, rfl⟩ := hh'
          exact Or.inr ⟨(congrArg Subtype.val hd).symm, hb, rfl⟩
      · rintro (⟨hd, hu, hv⟩ | ⟨hd, hv, hu⟩)
        · have hd' : (⟨iRVZero, Transfer.rv_zero_mem R.acvf⟩ : CanonicalRV.RVSort R.M) = d :=
            Subtype.ext hd.symm
          have hv' : rvZeroTuple B.m = v :=
            rvValues_injective hv.symm
          exact Or.inl ⟨⟨(x, u), hu⟩, Prod.ext rfl (tagRVs_inj.mpr ⟨hd', rfl, hv'⟩)⟩
        · have hd' : (⟨iRVOne, Transfer.rv_one_mem R.acvf⟩ : CanonicalRV.RVSort R.M) = d :=
            Subtype.ext hd.symm
          have hu' : rvZeroTuple A.m = u :=
            rvValues_injective hu.symm
          exact Or.inr ⟨⟨(x, v), hv⟩, Prod.ext rfl (tagRVs_inj.mpr ⟨hd', hu', rfl⟩)⟩
    rw [← tagRVs_decompose t]
    exact hs _ _ _
  · intro w
    rcases (mem_gammaGroundMeasuredVFCoprod U V w.val).mp w.property with ⟨u, hu⟩ | ⟨v, hv⟩
    · have he : gammaGroundMeasuredVFCoprodInl U V u = w := Subtype.ext hu
      subst w
      change Presents R (coprodCode A B).form
        (Sum.elim s (mixedValues (u.val.1, rvLeftTag B.m u.val.2))) _
      rw [gammaGroundMeasuredVFCoprod_form_left]
      have hh : rvValues (rvLeftTag B.m u.val.2) =
          tagRVs iRVZero (rvValues u.val.2) (fun _ => iRVZero) :=
        tagRVs_map Subtype.val _ _ _
      change Presents R (coprodCode A B).form (Sum.elim s (Sum.elim (vfValues u.val.1)
        (rvValues (rvLeftTag B.m u.val.2)))) _
      rw [hh]
      exact coprod_form_left R A B _ _ _ _ _ (hU.form u) (rvZero_ne_one R)
    · have he : gammaGroundMeasuredVFCoprodInr U V v = w := Subtype.ext hv
      subst w
      change Presents R (coprodCode A B).form
        (Sum.elim s (mixedValues (v.val.1, rvRightTag A.m v.val.2))) _
      rw [gammaGroundMeasuredVFCoprod_form_right]
      have hh : rvValues (rvRightTag A.m v.val.2) =
          tagRVs iRVOne (fun _ => iRVZero) (rvValues v.val.2) :=
        tagRVs_map Subtype.val _ _ _
      change Presents R (coprodCode A B).form (Sum.elim s (Sum.elim (vfValues v.val.1)
        (rvValues (rvRightTag A.m v.val.2)))) _
      rw [hh]
      exact coprod_form_right R A B _ _ _ _ _ (hV.form v) (rvZero_ne_one R)

private theorem coprod_mem_local (A B : VFCode p q k)
    (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (x : Fin k → L.carrier) (d : L.RV) (u : Fin A.m → L.RV) (v : Fin B.m → L.RV) :
    x ∈ (coprodCode A B).fibreL L b c (tagRVs d u v) ↔
      (d = none ∧ x ∈ A.fibreL L b c u ∧ v = fun _ => none) ∨
      (d = some 1 ∧ x ∈ B.fibreL L b c v ∧ u = fun _ => none) := by
  change Holds L.pt (coprodCode A B).dom
    (Sum.elim (L.assign b c) (Sum.elim (Sum.inl ∘ x) (Sum.inr ∘ tagRVs d u v))) ↔ _
  rw [tagRVs_map, holdCoprodDom]
  open ACVFQE.Models.ConcreteValued in
  simp only [rvZero_eq, rvOne_eq, Sum.inr.injEq, funext_iff, Function.comp_apply]
  rfl

private theorem coprod_form_local (A B : VFCode p q k)
    (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (x : Fin k → L.carrier) (u : Fin A.m → L.RV) (v : Fin B.m → L.RV) :
    (coprodCode A B).formL L b c x (tagRVs none u v) = A.formL L b c x u ∧
    (coprodCode A B).formL L b c x (tagRVs (some 1) u v) = B.formL L b c x v := by
  let f := vfMap (P := Fin p ⊕ Fin q) (id : Fin k → Fin k) (leftIndex (m := A.m) (n := B.m))
  let g := vfMap (P := Fin p ⊕ Fin q) (id : Fin k → Fin k) (rightIndex (m := A.m) (n := B.m))
  let τ : CoprodVars p q k A.m B.m := coprodTag
  let a (d : L.RV) := Sum.elim (L.assign b c) (L.assign x (tagRVs d u v))
  have ha (d : L.RV) : a d τ = Sum.inr d := by
    change Sum.inr (tagRVs d u v (Fin.castAdd (A.m + B.m) 0)) = _
    rw [tagRVs_head]
  have h0 : Holds L.pt (isZero τ) (a none) := by
    rw [holdZero, ha, ACVFQE.Models.ConcreteValued.rvZero_eq]
  have h1 : Holds L.pt (isOne τ) (a (some 1)) := by
    rw [holdOne, ha, ACVFQE.Models.ConcreteValued.rvOne_eq]
  have h0' : ¬ Holds L.pt (isOne τ) (a none) := by
    rw [holdOne, ha, ACVFQE.Models.ConcreteValued.rvOne_eq]
    exact fun h => by cases Sum.inr.inj h
  have h1' : ¬ Holds L.pt (isZero τ) (a (some 1)) := by
    rw [holdZero, ha, ACVFQE.Models.ConcreteValued.rvZero_eq]
    exact fun h => by cases Sum.inr.inj h
  constructor
  · change (FormCode.join (FormCode.guard (A.form.relabel f) (isZero τ) (isOne τ))
      (FormCode.guard (B.form.relabel g) (isOne τ) (isZero τ))).valueL L (a none) = _
    rw [form_join_value, form_guard_on _ _ _ _ _ h0 h0',
      form_guard_off _ _ _ _ _ h0' h0, add_zero, form_relabel_value]
    change A.form.valueL L ((Sum.elim (L.assign b c) (L.assign x (tagRVs none u v))) ∘
      vfMap id leftIndex) = _
    rw [vf_assign_relabel, Function.comp_id, tagRVs_left]
    rfl
  · change (FormCode.join (FormCode.guard (A.form.relabel f) (isZero τ) (isOne τ))
      (FormCode.guard (B.form.relabel g) (isOne τ) (isZero τ))).valueL L (a (some 1)) = _
    rw [form_join_value, form_guard_off _ _ _ _ _ h1' h1,
      form_guard_on _ _ _ _ _ h1 h1', zero_add, form_relabel_value]
    change B.form.valueL L ((Sum.elim (L.assign b c) (L.assign x (tagRVs (some 1) u v))) ∘
      vfMap id rightIndex) = _
    rw [vf_assign_relabel, Function.comp_id, tagRVs_right]
    rfl

private theorem tsum_tagRVs {α : Type} {m n : ℕ} (d e : α) (hne : d ≠ e)
    (H : (Fin (1 + (m + n)) → α) → ℝ≥0∞)
    (f : (Fin m → α) → ℝ≥0∞) (g : (Fin n → α) → ℝ≥0∞)
    (hl : ∀ u, H (tagRVs d u (fun _ => d)) = f u)
    (hr : ∀ v, H (tagRVs e (fun _ => d) v) = g v)
    (hz : ∀ u v a, ¬ (v = (fun _ => d) ∧ a = d) →
      ¬ (u = (fun _ => d) ∧ a = e) → H (tagRVs a u v) = 0) :
    (∑' w, H w) = (∑' u, f u) + ∑' v, g v := by
  let rot : Fin (m + n + 1) ≃ Fin (1 + (m + n)) :=
    (finRotate (m + n + 1)).trans (finCongr (Nat.add_comm (m + n) 1))
  let eq : (Fin (m + n + 1) → α) ≃ (Fin (1 + (m + n)) → α) :=
    Equiv.arrowCongr rot (Equiv.refl α)
  have he (u : Fin m → α) (v : Fin n → α) (a : α) :
      eq (taggedTuple u v a) = tagRVs a u v := by
    change taggedTuple u v a ∘ rot.symm = tagRVs a u v
    symm
    apply (Equiv.eq_comp_symm rot _ _).mpr
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hlast : rot (Fin.last (m + n)) = Fin.castAdd (m + n) 0 := by
        apply Fin.ext
        change (finRotate (m + n + 1) (Fin.last (m + n))).val = 0
        rw [finRotate_last]
        rfl
      rw [Function.comp_apply, hlast, tagRVs_head]
      symm
      rw [taggedTuple, show Fin.last (m + n) = Fin.natAdd (m + n) 0 from Fin.ext rfl,
        Fin.append_right]
    · have hs : rot j.castSucc = Fin.natAdd 1 j := by
        apply Fin.ext
        change (finRotate (m + n + 1) j.castSucc).val = 1 + j.val
        rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last j), Fin.val_castSucc]
        omega
      rw [Function.comp_apply, hs]
      simp only [tagRVs, Fin.append_right]
      symm
      rw [taggedTuple, show j.castSucc = Fin.castAdd 1 j from Fin.ext rfl, Fin.append_left]
  rw [← eq.tsum_eq H]
  apply tsum_tagged d e _ f g hne
  · intro u
    exact (congrArg H (he u _ _)).trans (hl u)
  · intro v
    exact (congrArg H (he _ v _)).trans (hr v)
  · intro u v a h₁ h₂
    exact (congrArg H (he u v a)).trans (hz u v a h₁ h₂)

theorem coprodCode_vol (A B : VFCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) :
    (coprodCode A B).volL L b c = A.volL L b c + B.volL L b c := by
  unfold VFCode.volL
  have hne : (none : L.RV) ≠ some 1 := (Option.some_ne_none _).symm
  apply tsum_tagRVs none (some 1) hne
  · intro u
    have hf : (coprodCode A B).fibreL L b c (tagRVs none u (fun _ => none)) =
        A.fibreL L b c u := by
      ext x
      rw [coprod_mem_local]
      simp [hne]
    rw [hf]
    exact lintegral_congr fun x => congrArg (qpowQ L.carrier) (coprod_form_local A B L b c x u _).1
  · intro v
    have hf : (coprodCode A B).fibreL L b c (tagRVs (some 1) (fun _ => none) v) =
        B.fibreL L b c v := by
      ext x
      rw [coprod_mem_local]
      simp
    rw [hf]
    exact lintegral_congr fun x => congrArg (qpowQ L.carrier) (coprod_form_local A B L b c x _ v).2
  · intro u v a h₁ h₂
    have hf : (coprodCode A B).fibreL L b c (tagRVs a u v) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
        ((coprod_mem_local A B L b c x a u v).mp hx).elim
          (fun h => h₁ ⟨h.2.2, h.1⟩) (fun h => h₂ ⟨h.2.2, h.1⟩)
    rw [hf, setLIntegral_empty]

end CertificateCodes
end SpecializingHK.PaperII.Section5
