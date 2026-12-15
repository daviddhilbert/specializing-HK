import SpecializingHK.PaperIII.Section3.Uniform

/-! The box pieces and a common code for the characters following Proposition 3.7. -/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section4
open DiamondIntegral.Section2 (VF RVInfinity Gamma finiteValue)
open SpecialTransformations.Milestone0.Transfer (iVFOne)
open DiamondIntegral.Section3 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open UniformAux
open private pointedQE singletonFormula from SpecializingHK.PaperI.Section4.Germs
open private holds_and holds_iInf holds_not holds_le holds_relabel holds_iExs
  ptValue_rv ptValue_var ptValue_rvOne from SpecializingHK.PaperI.Section4.Transfer

section
variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {n : ℕ}

private def expPiece (T : Setting M) (b : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M))
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) : IFn T n :=
  twistIFn T b hb (cBox T e he heT)

/-- The character `exp(θ(∑ i, b i * x i))`, represented on each box by its product
with the indicator of that box. -/
def expAlmostInt (T : Setting M) (b : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) : AlmostInt T n where
  piece e he := expPiece _ b (fun i => base_subset_ext0 T _ (hb i)) e he (e_mem_sbox T e)
  vanish e he x hx := by
    rw [expPiece, valueKCC_twistIFn, valueKCC_cBox_not_mem _ _ _ _ hx, mul_zero]
  compat U hTU e e' he he' heU he'U x hx hbox hbox' := by
    simp only [expPiece]
    rw [valAt_twistIFn, valAt_twistIFn, ifnBc_cBox, ifnBc_cBox,
      valAt_cBox_mem _ _ _ _ _ hbox, valAt_cBox_mem _ _ _ _ _ hbox']

private def closedBoxObj (T : Setting M) : (m : ℕ) → (e : VF M) →
    e ≠ 0 → e.val ∈ (T.C.base : Set M) → DiamondCategory.VFObject (T.C.base : Set M) m
  | 0, _, _, _ => Bounded.pointObject T.hc (T.C.base : Set M)
  | m + 1, e, he, heT => DiamondProduct.VFObject.product T.hc (closedBoxObj T m e he heT)
      (Bounded.closedDiscObject T.hc (T.value_named e he heT))

private theorem closedBoxObj_labels (T : Setting M) (m : ℕ) (e : VF M)
    (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) :
    (closedBoxObj T m e he heT).labels = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (closedBoxObj T m e he heT).labels + 0 = 0
    rw [ih]

private theorem closedBoxObj_mem (T : Setting M) (m : ℕ) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) (x : Fin m → VF M)
    (t : Fin (closedBoxObj T m e he heT).labels → RVInfinity M) :
    (x, t) ∈ (closedBoxObj T m e he heT).carrier.carrier ↔ InBox e x := by
  induction m with
  | zero =>
    constructor
    · intro _ i
      exact i.elim0
    · intro _
      exact Set.mem_univ _
  | succ m ih =>
    change (x, t) ∈ (mixedProductDomain (closedBoxObj T m e he heT).carrier
      (Bounded.closedDiscObject T.hc (T.value_named e he heT)).carrier).carrier ↔ _
    have hdisc : (x ∘ Fin.natAdd m, t ∘ Fin.natAdd (closedBoxObj T m e he heT).labels) ∈
        (Bounded.closedDiscObject T.hc (T.value_named e he heT)).carrier.carrier ↔
        Valued.v (x (Fin.natAdd m 0)) ≤ Valued.v e := by
      change (finiteValue e he).val ≤ DiamondIntegral.Section2.vfValue (x (Fin.natAdd m 0)) ↔ _
      exact vle_iff e (x (Fin.natAdd m 0))
    refine (mem_mixedProductDomain (closedBoxObj T m e he heT).carrier
      (Bounded.closedDiscObject T.hc (T.value_named e he heT)).carrier (x, t)).trans
      ((and_congr (ih _ _) hdisc).trans ?_)
    constructor
    · rintro ⟨h₁, h₂⟩ i
      refine Fin.addCases (fun j => h₁ j) (fun j => ?_) i
      rw [Subsingleton.elim j 0]
      exact h₂
    · intro h
      exact ⟨fun j => h (Fin.castAdd 1 j), h (Fin.natAdd m 0)⟩

private theorem closedBoxObj_form (T : Setting M) (m : ℕ) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) (w : (closedBoxObj T m e he heT).carrier) :
    gammaMapValue (closedBoxObj T m e he heT).form w = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases w with ⟨⟨x, t⟩, hw⟩
    change gammaMapValue (DiamondProduct.productForm T.hc (closedBoxObj T m e he heT)
      (Bounded.closedDiscObject T.hc (T.value_named e he heT))) ⟨(x, t), hw⟩ = 1
    rw [DiamondProduct.productForm_value T.hc (closedBoxObj T m e he heT)
      (Bounded.closedDiscObject T.hc (T.value_named e he heT)) x t hw]
    have hfirst := ih ⟨_, ((mem_mixedProductDomain (closedBoxObj T m e he heT).carrier
      (Bounded.closedDiscObject T.hc (T.value_named e he heT)).carrier (x, t)).mp hw).1⟩
    change gammaMapValue (closedBoxObj T m e he heT).form
      ⟨(x ∘ Fin.castAdd 1, t ∘ Fin.castAdd 0), _⟩ = 1 at hfirst
    exact (congrArg (fun a : Gamma M => a * 1) hfirst).trans (mul_one 1)

private def boxCharObj (T : Setting M) (n : ℕ) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) : DiamondCategory.VFObject (T.C.base : Set M) (1 + n) :=
  DiamondProduct.VFObject.product T.hc (Bounded.maxObj T.hc (T.C.base : Set M))
    (closedBoxObj T n e he heT)

private theorem boxCharObj_labels (T : Setting M) (n : ℕ) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) : (boxCharObj T n e he heT).labels = 0 := by
  change 0 + (closedBoxObj T n e he heT).labels = 0
  rw [closedBoxObj_labels, Nat.zero_add]

private theorem boxCharObj_mem (T : Setting M) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) (d : Fin 1 → VF M) (x : Fin n → VF M)
    (t : Fin (boxCharObj T n e he heT).labels → RVInfinity M) :
    (Fin.append d x, t) ∈ (boxCharObj T n e he heT).carrier.carrier ↔
      d 0 ∈ mmSet ∧ InBox e x := by
  change (Fin.append d x, t) ∈ (mixedProductDomain
    (Bounded.maxObj T.hc (T.C.base : Set M)).carrier (closedBoxObj T n e he heT).carrier).carrier ↔ _
  refine (mem_mixedProductDomain (Bounded.maxObj T.hc (T.C.base : Set M)).carrier
    (closedBoxObj T n e he heT).carrier (Fin.append d x, t)).trans ?_
  exact and_congr
    (show (Fin.append d x ∘ Fin.castAdd n) 0 ∈ mmSet ↔ d 0 ∈ mmSet by
      rw [Function.comp_apply, Fin.append_left])
    ((closedBoxObj_mem T n e he heT _ _).trans (by
      rw [show Fin.append d x ∘ Fin.natAdd 1 = x by
        funext i
        exact Fin.append_right d x i]))

private theorem boxCharObj_form (T : Setting M) (n : ℕ) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) (w : (boxCharObj T n e he heT).carrier) :
    gammaMapValue (boxCharObj T n e he heT).form w = 1 := by
  rcases w with ⟨⟨y, t⟩, hw⟩
  change gammaMapValue (DiamondProduct.productForm T.hc
    (Bounded.maxObj T.hc (T.C.base : Set M)) (closedBoxObj T n e he heT)) ⟨(y, t), hw⟩ = 1
  rw [DiamondProduct.productForm_value T.hc (Bounded.maxObj T.hc (T.C.base : Set M))
    (closedBoxObj T n e he heT) y t hw, closedBoxObj_form]
  change (1 : Gamma M) * 1 = 1
  rw [mul_one]

private theorem boxCharObj_indFun (T : Setting M) (n : ℕ) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) : indFun T (boxCharObj T n e he heT) =
      charNG T n (cBoxData T e he heT) 0 T.zero_mem_base := by
  refine Setting.Fun.ext fun y => ?_
  let d := y ∘ Fin.castAdd n
  let x := y ∘ Fin.natAdd 1
  have hy : Fin.append d x = y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [d, x]
  rw [← hy, charN_valueG]
  have hmem : MemObj (boxCharObj T n e he heT) (Fin.append d x) ↔
      charCondG (cBoxData T e he heT) 0 d x := by
    rw [charCond_cBox]
    constructor
    · rintro ⟨t, ht⟩
      exact (boxCharObj_mem T e he heT d x t).mp ht
    · intro hx
      let t : Fin (boxCharObj T n e he heT).labels → RVInfinity M :=
        fun i => (Fin.cast (boxCharObj_labels T n e he heT) i).elim0
      exact ⟨t, (boxCharObj_mem T e he heT d x t).mpr hx⟩
  by_cases h : charCondG (cBoxData T e he heT) 0 d x
  · rw [ite_eq_left h]
    refine indFun_value_mem _ ⟨boxCharObj_labels T n e he heT, ?_⟩ _ (hmem.mpr h)
    exact fun z hz => boxCharObj_form T n e he heT ⟨z, hz⟩
  · rw [ite_eq_right h]
    exact indFun_value_not_mem _ _ (fun hm => h (hmem.mp hm))

private theorem expPiece_representative (T : Setting M) (b : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M))
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) :
    let τ := twistTransport T b hb
    let X := boxCharObj T n e he heT
    ∃ F : IRep T n, Submodule.Quotient.mk F = expPiece T b hb e he heT ∧
      F.1 = indFun T (τ.push 0 X) := by
  let F : IRep T n :=
    ⟨charNG T n (cBoxData T e he heT) 0 T.zero_mem_base,
      firstInv_charNG (cBoxData T e he heT) 0 T.zero_mem_base⟩
  refine ⟨twistIRep T b hb F, ?_, ?_⟩
  · rw [expPiece, cBox, charNGIFn, twistIFn_mk]
  · change FourierSection4.Bdd.twist T b hb F.1 = _
    rw [← twistTransport_fn_eq, show F.1 = indFun T (boxCharObj T n e he heT) from
      (boxCharObj_indFun T n e he heT).symm]
    rfl

private abbrev ExpVars (n : ℕ) := (Fin 1 ⊕ Fin 0) ⊕ (Fin (1 + n) ⊕ Fin 0)

private def expBody (n : ℕ) : LRVpt.Formula (ExpVars n ⊕ Fin n) :=
  let d := Term.var (Sum.inl (Sum.inr (Sum.inl (Fin.castAdd n 0))))
  let x := fun i : Fin n => Term.var (Sum.inl (Sum.inr (Sum.inl (Fin.natAdd 1 i))))
  let e := Term.var (Sum.inl (Sum.inl (Sum.inl 0)))
  (∼ (PtTerm.le (PtTerm.rv (vfSubDotT d (Term.var ∘ Sum.inr) x)) PtTerm.rvOne)) ⊓
    Formula.iInf (fun i => PtTerm.le (PtTerm.rv e) (PtTerm.rv (x i)))

private theorem expBody_holds (ϖ : M) (b : Fin n → VF M) (e : VF M) (y : Fin (1 + n) → VF M) :
    Holds ϖ (expBody n)
      (Sum.elim (Sum.elim (vfAssign ![e]) (Sum.elim (fun i => (y i).val) Fin.elim0))
        (fun i => (b i).val)) ↔
      y (Fin.castAdd n 0) - ∑ i, b i * y (Fin.natAdd 1 i) ∈ mmSet ∧
        InBox e (y ∘ Fin.natAdd 1) := by
  let FM := ambientField (K := M)
  let a : ExpVars n ⊕ Fin n → M :=
    Sum.elim (Sum.elim (vfAssign ![e]) (Sum.elim (fun i => (y i).val) Fin.elim0))
      (fun i => (b i).val)
  have hsub := realize_vfSubDotT FM.pack ϖ a FM.zero.symm
    (fun x y => (FM.add x y).symm) (fun x y => (FM.mul x y).symm) (fun x => (FM.neg x).symm)
    (Term.var (Sum.inl (Sum.inr (Sum.inl (Fin.castAdd n 0))))) (Term.var ∘ Sum.inr)
    (fun i : Fin n => Term.var (Sum.inl (Sum.inr (Sum.inl (Fin.natAdd 1 i)))))
    (y (Fin.castAdd n 0)) b (y ∘ Fin.natAdd 1) rfl (fun _ => rfl) (fun _ => rfl)
  change Holds ϖ (expBody n) a ↔ _
  simp only [expBody, holds_and, holds_not, holds_le, holds_iInf, ptValue_rv, ptValue_rvOne,
    ptValue_var, a, Sum.elim_inl, vfAssign, Matrix.cons_val_zero]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · change (¬ iLe (iRv ((vfSubDotT _ _ _).realize (M := Pointed M ϖ) a)) iRVOne) ↔ _
    rw [hsub, mem_mmSet_iff_v]
    have hlt := v_lt_iff_not_iLe (y (Fin.castAdd n 0) - ∑ i, b i * y (Fin.natAdd 1 i)) 1
    change (¬ iLe (iRv ((y (Fin.castAdd n 0) - ∑ i, b i * y (Fin.natAdd 1 i)).val)) iRVOne) ↔ _
    change _ ↔ ¬ iLe (iRv ((y (Fin.castAdd n 0) - ∑ i, b i * y (Fin.natAdd 1 i)).val))
      (iRv iVFOne) at hlt
    rw [RVCalc.rv_one (inferInstance : M ⊨ Axioms.ACVF), map_one] at hlt
    exact hlt.symm
  · change VFValued.predV (y (Fin.natAdd 1 i)) e ↔ _
    exact modelValued_compatible (y (Fin.natAdd 1 i)) e

private theorem exists_expCode (hc : CanonicalStructure.IsCanonical (M := M))
    (ϖ : M) (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ pointedBase hc ϖ) :
    ∃ A : LRVpt.Formula (ExpVars n), A.IsQF ∧
      ∀ (e : VF M) (y : Fin (1 + n) → VF M),
        Holds ϖ A (Sum.elim (vfAssign ![e]) (Sum.elim (fun j => (y j).val) Fin.elim0)) ↔
          y (Fin.castAdd n 0) - ∑ i, b i * y (Fin.natAdd 1 i) ∈ mmSet ∧
            InBox e (y ∘ Fin.natAdd 1) := by
  choose φ hφ using fun i => singletonFormula hc (hb i)
  let named : LRVpt.Formula (ExpVars n ⊕ Fin n) :=
    Formula.iInf fun i : Fin n => (φ i).relabel (fun _ => Sum.inr i)
  obtain ⟨A, hA, hA_eq⟩ := pointedQE hc ϖ ((named ⊓ expBody n).iExs (Fin n))
  refine ⟨A, hA, fun e y => (hA_eq _).trans ?_⟩
  rw [holds_iExs]
  simp only [holds_and, named, holds_iInf, holds_relabel, Function.comp_def, hφ, Sum.elim_inr]
  constructor
  · rintro ⟨c, hc, hbody⟩
    have hcb : c = fun i => (b i).val := funext hc
    rw [hcb] at hbody
    exact (expBody_holds ϖ b e y).mp hbody
  · intro h
    exact ⟨fun i => (b i).val, fun _ => rfl, (expBody_holds ϖ b e y).mpr h⟩

private theorem expCode_realizes (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (b : Fin n → VF M) (T : Setting M) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M))
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
    (A : LRVpt.Formula (ExpVars n))
    (hA : ∀ y : Fin (1 + n) → VF M,
      Holds ϖ A (Sum.elim (vfAssign ![e]) (Sum.elim (fun j => (y j).val) Fin.elim0)) ↔
        y (Fin.castAdd n 0) - ∑ i, b i * y (Fin.natAdd 1 i) ∈ mmSet ∧
          InBox e (y ∘ Fin.natAdd 1))
    (C : GammaGroundContext M) (hC : (T.C.base : Set M) ⊆ (C.real : Set M)) :
    (⟨0, A, FormCode.zero⟩ : VFCode 1 0 (1 + n)).RealizesIn hc C.base ϖ (vfAssign ![e])
      (Corollary727.forgetMVF C hc (Bounded.extObj hC
        ((twistTransport T b hb).push 0 (boxCharObj T n e he heT)))) := by
  let τ := twistTransport T b hb
  let X := boxCharObj T n e he heT
  have hlab : (τ.push 0 X).labels = 0 :=
    (twistTransport_push_labels T (k := 0) b hb X).trans (boxCharObj_labels T n e he heT)
  refine ⟨hlab, ?_, ?_⟩
  · intro y t
    let d := y ∘ Fin.castAdd n
    let x := y ∘ Fin.natAdd 1
    have hy : Fin.append d x = y := Fin.append_castAdd_natAdd (f := y)
    let t' := fun j : Fin (τ.push 0 X).labels => t (Fin.cast hlab j)
    have hmem := τ.mem_push_iff X y Fin.elim0 t'
    simp only [Bounded.append_elim0_eq] at hmem
    change (y, t') ∈ (τ.push 0 X).carrier.carrier ↔ _
    have hpt : τ.pt y = Fin.append (cst (d 0 - ∑ i, b i * x i)) x :=
      (congrArg τ.pt hy.symm).trans (twistTransport_pt T b hb d x)
    refine hmem.trans ?_
    let s := t' ∘ Fin.cast (congrArg DiamondCategory.VFObject.labels (τ.fibre 0 X y)).symm
    have hcongr := (congrArg (fun z => (z, s) ∈ X.carrier.carrier) hpt).to_iff
    refine hcongr.trans ((boxCharObj_mem T e he heT _ x s).trans ?_)
    have ht : (fun j : Fin 0 => (t j).val) = Fin.elim0 := Subsingleton.elim _ _
    change _ ↔ Holds ϖ A (Sum.elim (vfAssign ![e]) (Sum.elim (fun j => (y j).val)
      (fun j : Fin 0 => (t j).val)))
    rw [ht]
    exact (hA y).symm
  · rintro ⟨⟨y, t⟩, hw⟩
    change (Fin (1 + n) → VF M) at y
    change (Fin (τ.push 0 X).labels → RVInfinity M) at t
    change (y, t) ∈ (τ.push 0 X).carrier.carrier at hw
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    change gammaMapValue (τ.push 0 X).form ⟨(y, t), hw⟩ = ∏ j : Fin 0, Fin.elim0 j
    rw [Fin.prod_univ_zero]
    have hf : (Fin.append y (Fin.elim0 : Fin 0 → VF M), t) ∈ (τ.push 0 X).carrier.carrier := by
      exact (congrArg (fun v => (v, t) ∈ (τ.push 0 X).carrier.carrier)
        (Bounded.append_elim0_eq y)).mpr hw
    have hft := τ.form_push (k := 0) X y Fin.elim0 t hf ((τ.mem_push_iff X y Fin.elim0 t).mp hf)
    refine Eq.trans ?_ (hft.trans (boxCharObj_form T n e he heT _))
    apply congrArg (gammaMapValue (τ.push 0 X).form)
    exact Subtype.ext (Prod.ext (Bounded.append_elim0_eq y).symm rfl)

end

/-- The representative family with one object, no auxiliary coordinates or labels,
and zero differential form. -/
def expFamily {n : ℕ} (A : LRVpt.Formula ((Fin 1 ⊕ Fin 0) ⊕ (Fin (1 + n) ⊕ Fin 0)))
    (hq : A.IsQF) : KCCFamily 1 n where
  r := 1
  k := fun _ => 0
  ε := fun _ => 1
  hε := fun _ => Or.inl rfl
  code := fun _ => ⟨0, A, FormCode.zero⟩
  qf := fun _ => ⟨hq, fun j => j.elim0⟩

end SpecializingHK.PaperIII.Section3
