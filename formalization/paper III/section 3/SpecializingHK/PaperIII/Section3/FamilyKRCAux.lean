import SpecializingHK.PaperIII.Section3.Supplements2
import SpecializingHK.PaperIII.Section3.SchwartzFamiliesAuxCodes

/-!
# Auxiliary code and formula constructions for Corollary 3.4 in definable families

* `paramFprodCode`: parameterized fibre product of two quantifier-free codes `VFCode p 0 (n + k)` and
  `VFCode p 0 (n + l)`, realizing `Bounded.fprod` and with local fibre volume equal to the product of the
  local fibre volumes;
* `affineGuard`: quantifier-free formula on the parameter tuple `(c, x, y, A, w)` expressing
  `c ∈ γ`, `A_{ij} = M(c)_{ij}` (via `μ`), `w_j = v(c)_j` (via `ν`), and `y = A *ᵥ x + w`, with its
  ambient and local-field semantics.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open scoped ENNReal Matrix
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section3 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7
open FourierSection2
open ACVFQE.Models.HenselianTheory (FieldInterpretation)

namespace SpecializingHK.PaperIII.Section3.FamilyKRCAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperIII.Section3.SchwartzFamiliesAux

/-! ### Parameterized fibre product of codes -/

section ParamFprod

private def paramCodeVars {p i j r s : ℕ} (f : Fin i → Fin j) (g : Fin r → Fin s) :
    (Fin p ⊕ Fin 0) ⊕ (Fin i ⊕ Fin r) → (Fin p ⊕ Fin 0) ⊕ (Fin j ⊕ Fin s) :=
  Sum.map id (Sum.map f g)

private def paramFprodLeft {p n k l r s : ℕ} :
    (Fin p ⊕ Fin 0) ⊕ (Fin (n + k) ⊕ Fin r) →
      (Fin p ⊕ Fin 0) ⊕ (Fin (n + (k + l)) ⊕ Fin (r + s)) :=
  paramCodeVars (Bounded.fdiag n k l ∘ Fin.castAdd (n + l)) (Fin.castAdd s)

private def paramFprodRight {p n k l r s : ℕ} :
    (Fin p ⊕ Fin 0) ⊕ (Fin (n + l) ⊕ Fin s) →
      (Fin p ⊕ Fin 0) ⊕ (Fin (n + (k + l)) ⊕ Fin (r + s)) :=
  paramCodeVars (Bounded.fdiag n k l ∘ Fin.natAdd (n + k)) (Fin.natAdd r)

/-- Parameterized fibre product over `VF^n` of two codes `VFCode p 0 (n + k)` and `VFCode p 0 (n + l)`. -/
def paramFprodCode {p n k l : ℕ} (A : VFCode p 0 (n + k)) (B : VFCode p 0 (n + l)) :
    VFCode p 0 (n + (k + l)) where
  m := A.m + B.m
  dom := A.dom.relabel paramFprodLeft ⊓ B.dom.relabel paramFprodRight
  form := ⟨A.form.r + B.form.r, Fin.append
    (A.form.relabel paramFprodLeft).pres (B.form.relabel paramFprodRight).pres⟩

theorem paramFprodCode_isQF {p n k l : ℕ}
    {A : VFCode p 0 (n + k)} {B : VFCode p 0 (n + l)} (hA : A.IsQF) (hB : B.IsQF) :
    (paramFprodCode A B).IsQF := by
  refine ⟨(hA.1.relabel (Sum.inl ∘ _)).inf (hB.1.relabel (Sum.inl ∘ _)), ?_⟩
  intro j
  change (Fin.append (fun i => (A.form.pres i).relabel paramFprodLeft)
    (fun i => (B.form.pres i).relabel paramFprodRight) j).IsQF
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact (hA.2 i).relabel (Sum.inl ∘ _)
  · rw [Fin.append_right]; exact (hB.2 i).relabel (Sum.inl ∘ _)

theorem paramFprodCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
    {T : Set M} {p n k l : ℕ} (c : Fin p → VF M)
    (X : DiamondCategory.VFObject T (n + k))
    (Y : DiamondCategory.VFObject T (n + l))
    (A : VFCode p 0 (n + k)) (B : VFCode p 0 (n + l))
    (C : GammaGroundContext M) (hC : T ⊆ (C.real : Set M))
    (hA : A.RealizesIn hc C.base ϖ (vfAssign c)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC X)))
    (hB : B.RealizesIn hc C.base ϖ (vfAssign c)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC Y))) :
    (paramFprodCode A B).RealizesIn hc C.base ϖ (vfAssign c)
      (Corollary727.forgetMVF C hc
        (Bounded.extObj hC (Bounded.fprod h00 hc hκ hs modelValued_compatible X Y))) := by
  rcases A with ⟨r, A, ω⟩
  rcases B with ⟨s, B, η⟩
  have hr : X.labels = r := hA.arity
  have hs' : Y.labels = s := hB.arity
  subst r
  subst s
  refine ⟨rfl, ?_, ?_⟩
  · intro x t
    change (x ∘ Bounded.fdiag n k l, t) ∈ (mixedProductDomain X.carrier Y.carrier).carrier ↔
      Holds ϖ (A.relabel paramFprodLeft ⊓ B.relabel paramFprodRight)
        (Sum.elim (vfAssign c) (Sum.elim (fun i => (x i).val) (fun i => (t i).val)))
    rw [mem_mixedProductDomain]
    simp only [Holds, Formula.realize_inf, Formula.realize_relabel, paramFprodLeft,
      paramFprodRight, paramCodeVars, Sum.elim_comp_map, Function.comp_id]
    exact and_congr
      (hA.dom ((x ∘ Bounded.fdiag n k l) ∘ Fin.castAdd (n + l)) (t ∘ Fin.castAdd Y.labels))
      (hB.dom ((x ∘ Bounded.fdiag n k l) ∘ Fin.natAdd (n + k)) (t ∘ Fin.natAdd X.labels))
  · rintro ⟨⟨x, t⟩, hp⟩
    have hp' : (x ∘ Bounded.fdiag n k l, t) ∈
        (mixedProductDomain X.carrier Y.carrier).carrier := hp
    obtain ⟨hx, hy⟩ := (mem_mixedProductDomain _ _ _).mp hp'
    obtain ⟨γ, hγ, hω⟩ := hA.form ⟨((x ∘ Bounded.fdiag n k l) ∘ Fin.castAdd (n + l),
      t ∘ Fin.castAdd Y.labels), hx⟩
    obtain ⟨δ, hδ, hη⟩ := hB.form ⟨((x ∘ Bounded.fdiag n k l) ∘ Fin.natAdd (n + k),
      t ∘ Fin.natAdd X.labels), hy⟩
    refine ⟨Fin.append γ δ, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · obtain ⟨u, hu, hv⟩ := hγ i
        refine ⟨u, fun u' hu' => ?_, ?_⟩
        · simp only [paramFprodCode, Fin.append_left, FormCode.relabel, PresCode.relabel,
            Holds, Formula.realize_relabel, paramFprodLeft, paramCodeVars, Sum.elim_comp_map,
            Function.comp_id, Fin.cast_eq_self]
          exact hu u' hu'
        · simpa only [paramFprodCode, Fin.append_left, FormCode.relabel, PresCode.relabel] using hv
      · obtain ⟨u, hu, hv⟩ := hδ i
        refine ⟨u, fun u' hu' => ?_, ?_⟩
        · simp only [paramFprodCode, Fin.append_right, FormCode.relabel, PresCode.relabel,
            Holds, Formula.realize_relabel, paramFprodRight, paramCodeVars, Sum.elim_comp_map,
            Function.comp_id, Fin.cast_eq_self]
          exact hu u' hu'
        · simpa only [paramFprodCode, Fin.append_right, FormCode.relabel, PresCode.relabel] using hv
    · change gammaMapValue (Bounded.fprod h00 hc hκ hs modelValued_compatible X Y).form ⟨(x, t), hp⟩ =
        ∏ j, Fin.append γ δ j
      have hpull := Bounded.pullObj_form h00 hc hκ hs modelValued_compatible
        (Bounded.fdiag n k l) Bounded.fdiag_surjective (DiamondProduct.VFObject.product hc X Y) (x, t) hp
      refine hpull.trans ((DiamondProduct.productForm_value hc X Y _ _ hp').trans ?_)
      simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
      exact congrArg₂ (· * ·) hω hη

private theorem paramFibreVars_fprodLeft {p n k l r s : ℕ} :
    paramFibreVars p n (k + l) (r + s) ∘ paramFprodLeft =
      Sum.map id (Sum.map (Fin.castAdd l) (Fin.castAdd s)) ∘ paramFibreVars p n k r := by
  funext i
  rcases i with (j | j) | (j | j)
  · simp [paramFibreVars, paramFprodLeft, paramCodeVars, Function.comp_def]
  · exact j.elim0
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp [paramFibreVars, paramFprodLeft, paramCodeVars, Bounded.fdiag, Function.comp_def]
  · rfl

private theorem paramFibreVars_fprodRight {p n k l r s : ℕ} :
    paramFibreVars p n (k + l) (r + s) ∘ paramFprodRight =
      Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd r)) ∘ paramFibreVars p n l s := by
  funext i
  rcases i with (j | j) | (j | j)
  · simp [paramFibreVars, paramFprodRight, paramCodeVars, Function.comp_def]
  · exact j.elim0
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp [paramFibreVars, paramFprodRight, paramCodeVars, Bounded.fdiag, Function.comp_def]
  · rfl

theorem paramFibreCode_paramFprodCode_volL {p n k l : ℕ}
    (A : VFCode p 0 (n + k)) (B : VFCode p 0 (n + l))
    (hA : A.IsQF) (hB : B.IsQF)
    (L : PointedLocalField) (c : Fin p → L.carrier) (a : Fin n → L.carrier) :
    (paramFibreCode (paramFprodCode A B)).volL L (Fin.append c a) Fin.elim0 =
      (paramFibreCode A).volL L (Fin.append c a) Fin.elim0 *
        (paramFibreCode B).volL L (Fin.append c a) Fin.elim0 := by
  have hprod : (paramFibreCode (paramFprodCode A B)).volL L (Fin.append c a) Fin.elim0 =
      ((paramFibreCode A).prod (paramFibreCode B)).volL L (Fin.append c a) Fin.elim0 := by
    unfold VFCode.volL
    congr 1; funext t
    have hdom : (paramFibreCode (paramFprodCode A B)).fibreL L (Fin.append c a) Fin.elim0 t =
        ((paramFibreCode A).prod (paramFibreCode B)).fibreL L (Fin.append c a) Fin.elim0 t := by
      ext x
      let z := (paramFibreCode (paramFprodCode A B)).assignL L (Fin.append c a) Fin.elim0 x t
      change Holds L.pt ((A.dom.relabel paramFprodLeft ⊓ B.dom.relabel paramFprodRight).relabel
        (paramFibreVars p n (k + l) (A.m + B.m))) z ↔
        Holds L.pt (((A.dom.relabel (paramFibreVars p n k A.m)).relabel
          (Sum.map id (Sum.map (Fin.castAdd l) (Fin.castAdd B.m)))) ⊓
          ((B.dom.relabel (paramFibreVars p n l B.m)).relabel
            (Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd A.m))))) z
      simp only [Holds, Formula.realize_relabel, Formula.realize_inf,
        Function.comp_assoc, paramFibreVars_fprodLeft, paramFibreVars_fprodRight]
    rw [hdom]
    congr 1; funext x; congr 1
    unfold VFCode.formL
    let z := (paramFibreCode (paramFprodCode A B)).assignL L (Fin.append c a) Fin.elim0 x t
    show (∑ j : Fin (A.form.r + B.form.r),
        ((Fin.append (fun i => (A.form.pres i).relabel paramFprodLeft)
          (fun i => (B.form.pres i).relabel paramFprodRight) j).relabel
          (paramFibreVars p n (k + l) (A.m + B.m))).valueL L z) =
      (∑ j : Fin (A.form.r + B.form.r),
        (Fin.append
          (fun i => ((A.form.pres i).relabel (paramFibreVars p n k A.m)).relabel
            (Sum.map id (Sum.map (Fin.castAdd l) (Fin.castAdd B.m))))
          (fun i => ((B.form.pres i).relabel (paramFibreVars p n l B.m)).relabel
            (Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd A.m)))) j).valueL L z)
    apply Finset.sum_congr rfl
    intro j _
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left, Fin.append_left]
      simp only [valueL_relabel', Function.comp_assoc, paramFibreVars_fprodLeft]
    · rw [Fin.append_right, Fin.append_right]
      simp only [valueL_relabel', Function.comp_assoc, paramFibreVars_fprodRight]
  rw [hprod, volL_prod (paramFibreCode A) (paramFibreCode B)
    (paramFibreCode_isQF A hA) (paramFibreCode_isQF B hB)]

end ParamFprod

/-! ### Quantifier-free affine relation guard for families -/

section AffineGuard

/-- Total parameter dimension for `(c, x, y, A, w)`. -/
abbrev affineParamDim (p n : ℕ) : ℕ := p + (n + (n + (n * n + n)))

def idxC {p n : ℕ} : Fin p → Fin (affineParamDim p n) :=
  Fin.castAdd (n + (n + (n * n + n)))

def idxX {p n : ℕ} : Fin n → Fin (affineParamDim p n) :=
  fun i => Fin.natAdd p (Fin.castAdd (n + (n * n + n)) i)

def idxY {p n : ℕ} : Fin n → Fin (affineParamDim p n) :=
  fun i => Fin.natAdd p (Fin.natAdd n (Fin.castAdd (n * n + n) i))

def idxA {p n : ℕ} (i j : Fin n) : Fin (affineParamDim p n) :=
  Fin.natAdd p (Fin.natAdd n (Fin.natAdd n (Fin.castAdd n (finProdFinEquiv (i, j)))))

def idxW {p n : ℕ} : Fin n → Fin (affineParamDim p n) :=
  fun i => Fin.natAdd p (Fin.natAdd n (Fin.natAdd n (Fin.natAdd (n * n) i)))

/-- Pack `(c, x, y, A, w)` into a single parameter tuple of length `affineParamDim p n`. -/
def packAffine {K : Type} {p n : ℕ}
    (c : Fin p → K) (x y : Fin n → K) (A : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    Fin (affineParamDim p n) → K :=
  Fin.append c (Fin.append x (Fin.append y
    (Fin.append (fun k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) w)))

theorem packAffine_idxC {K : Type} {p n : ℕ}
    (c : Fin p → K) (x y : Fin n → K) (A : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    packAffine c x y A w ∘ idxC = c := by
  funext i; simp [packAffine, idxC]

theorem packAffine_idxX {K : Type} {p n : ℕ}
    (c : Fin p → K) (x y : Fin n → K) (A : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    packAffine c x y A w ∘ idxX = x := by
  funext i; simp [packAffine, idxX]

theorem packAffine_idxY {K : Type} {p n : ℕ}
    (c : Fin p → K) (x y : Fin n → K) (A : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    packAffine c x y A w ∘ idxY = y := by
  funext i; simp [packAffine, idxY]

theorem packAffine_idxA {K : Type} {p n : ℕ}
    (c : Fin p → K) (x y : Fin n → K) (A : Matrix (Fin n) (Fin n) K) (w : Fin n → K) (i j : Fin n) :
    packAffine c x y A w (idxA i j) = A i j := by
  simp only [packAffine, idxA, Fin.append_right, Fin.append_left, Equiv.symm_apply_apply]

theorem packAffine_idxW {K : Type} {p n : ℕ}
    (c : Fin p → K) (x y : Fin n → K) (A : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    packAffine c x y A w ∘ idxW = w := by
  funext i; simp [packAffine, idxW]

private theorem iInf_isQF {α β : Type} [Finite β] (f : β → LRVpt.Formula α)
    (hf : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  have fold (l : List β) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons a l ih => exact (hf a).inf ih
  unfold Formula.iInf BoundedFormula.iInf
  exact fold _

private def vfZero {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfZero) Fin.elim0

private def vfAdd {α : Type} (s t : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfAdd) ![s, t]

private def vfMul {α : Type} (s t : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfMul) ![s, t]

private def vfSum {α : Type} : {n : ℕ} → (Fin n → LRVpt.Term α) → LRVpt.Term α
  | 0, _ => vfZero
  | n + 1, t => vfAdd (t 0) (vfSum (fun j : Fin n => t j.succ))

section FieldTerms

variable {K Γ U α : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure U]
  {v : Valuation K Γ} (F : FieldInterpretation (M := U) v) (pt : U) (a : α → U)

private lemma realize_vfZero : (vfZero : LRVpt.Term α).realize (M := Pointed U pt) a = F.pack 0 := by
  change Structure.funMap (L := LRV) (M := U) Fn.vfZero _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := U) Fn.vfZero)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → U))).trans F.zero.symm

private lemma realize_vfAdd {s t : LRVpt.Term α} {x y : K}
    (hs : s.realize (M := Pointed U pt) a = F.pack x)
    (ht : t.realize (M := Pointed U pt) a = F.pack y) :
    (vfAdd s t).realize (M := Pointed U pt) a = F.pack (x + y) := by
  refine (Term.realize_functions_apply₂ (M := Pointed U pt) (f := Sum.inl Fn.vfAdd)
    (t₁ := s) (t₂ := t) (v := a)).trans ?_
  change iVFAdd _ _ = _
  rw [hs, ht, F.add]

private lemma realize_vfMul {s t : LRVpt.Term α} {x y : K}
    (hs : s.realize (M := Pointed U pt) a = F.pack x)
    (ht : t.realize (M := Pointed U pt) a = F.pack y) :
    (vfMul s t).realize (M := Pointed U pt) a = F.pack (x * y) := by
  refine (Term.realize_functions_apply₂ (M := Pointed U pt) (f := Sum.inl Fn.vfMul)
    (t₁ := s) (t₂ := t) (v := a)).trans ?_
  change iVFMul _ _ = _
  rw [hs, ht, F.mul]

private lemma realize_vfSum {n : ℕ} (t : Fin n → LRVpt.Term α) (x : Fin n → K)
    (h : ∀ j, (t j).realize (M := Pointed U pt) a = F.pack (x j)) :
    (vfSum t).realize (M := Pointed U pt) a = F.pack (∑ j, x j) := by
  induction n with
  | zero => rw [vfSum, Fin.sum_univ_zero, realize_vfZero F]
  | succ n ih =>
    rw [vfSum, Fin.sum_univ_succ]
    exact realize_vfAdd F pt a (h 0) (ih (fun j => t j.succ) (fun j => x j.succ)
      (fun j => h j.succ))

end FieldTerms

/-- Quantifier-free formula on `(c, x, y, A, w)` asserting `c ∈ γ`, `μ_{ij}(c, A_{ij})`,
`ν_j(c, w_j)`, and `y = A *ᵥ x + w`. -/
def affineGuard {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (ν : Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)) :
    LRVpt.Formula (Fin (affineParamDim p n) ⊕ Fin 0) :=
  γ.relabel (Sum.map idxC id) ⊓
    (Formula.iInf fun ij : Fin n × Fin n =>
      (μ ij.1 ij.2).relabel (Sum.map (Fin.snoc idxC (idxA ij.1 ij.2)) id)) ⊓
    (Formula.iInf fun j : Fin n =>
      (ν j).relabel (Sum.map (Fin.snoc idxC (idxW j)) id)) ⊓
    (Formula.iInf fun i : Fin n =>
      (Term.var (Sum.inl (idxY i))).equal
        (vfAdd (vfSum fun j => vfMul (Term.var (Sum.inl (idxA i j))) (Term.var (Sum.inl (idxX j))))
          (Term.var (Sum.inl (idxW i)))))

theorem affineGuard_isQF {p n : ℕ} {γ : LRVpt.Formula (Fin p ⊕ Fin 0)} (hγ : γ.IsQF)
    {μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)} (hμ : ∀ i j, (μ i j).IsQF)
    {ν : Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)} (hν : ∀ j, (ν j).IsQF) :
    (affineGuard γ μ ν).IsQF := by
  unfold affineGuard
  exact (((isQF_relabel hγ _).inf (iInf_isQF _ fun ij : Fin n × Fin n => isQF_relabel (hμ ij.1 ij.2) _)).inf
    (iInf_isQF _ fun j => isQF_relabel (hν j) _)).inf
    (iInf_isQF _ fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF)

private theorem comp_snoc {α β : Type} {p : ℕ} (f : α → β) (g : Fin p → α) (a : α) :
    f ∘ Fin.snoc g a = Fin.snoc (f ∘ g) (f a) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j; simp

private theorem holds_affineGuard_field {K Γ U : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LRV.Structure U] {v : Valuation K Γ} (F : FieldInterpretation (M := U) v) (pt : U)
    {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (ν : Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (b : Fin (affineParamDim p n) → K) :
    Holds pt (affineGuard γ μ ν) (Sum.elim (F.pack ∘ b) Fin.elim0) ↔
      Holds pt γ (Sum.elim (F.pack ∘ (b ∘ idxC)) Fin.elim0) ∧
      (∀ i j, Holds pt (μ i j) (Sum.elim (F.pack ∘ Fin.snoc (b ∘ idxC) (b (idxA i j))) Fin.elim0)) ∧
      (∀ j, Holds pt (ν j) (Sum.elim (F.pack ∘ Fin.snoc (b ∘ idxC) (b (idxW j))) Fin.elim0)) ∧
      (b ∘ idxY) = (Matrix.of fun i j => b (idxA i j)) *ᵥ (b ∘ idxX) + (b ∘ idxW) := by
  let s : Fin (affineParamDim p n) ⊕ Fin 0 → U := Sum.elim (F.pack ∘ b) Fin.elim0
  have hcomp {m : ℕ} (g : Fin m → Fin (affineParamDim p n)) :
      s ∘ Sum.map g id = Sum.elim (F.pack ∘ (b ∘ g)) Fin.elim0 := by
    funext u; rcases u with u | u
    · rfl
    · exact u.elim0
  change (((affineGuard γ μ ν).Realize (M := Pointed U pt) s)) ↔ _
  unfold affineGuard
  simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel, hcomp,
    comp_snoc, Prod.forall]
  have hgraph : (∀ i : Fin n,
      ((Term.var (Sum.inl (idxY i))).equal
        (vfAdd (vfSum fun j => vfMul (Term.var (Sum.inl (idxA i j))) (Term.var (Sum.inl (idxX j))))
          (Term.var (Sum.inl (idxW i))))).Realize (M := Pointed U pt) s) ↔
      (b ∘ idxY) = (Matrix.of fun i j => b (idxA i j)) *ᵥ (b ∘ idxX) + (b ∘ idxW) := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [Formula.realize_equal, Term.realize_var]
    have hr : (vfAdd (vfSum fun j => vfMul (Term.var (Sum.inl (idxA i j))) (Term.var (Sum.inl (idxX j))))
        (Term.var (Sum.inl (idxW i)))).realize (M := Pointed U pt) s =
        F.pack (((Matrix.of fun i j => b (idxA i j)) *ᵥ (b ∘ idxX) + (b ∘ idxW)) i) := by
      apply realize_vfAdd F pt s
      · apply realize_vfSum F pt s
        intro j
        exact realize_vfMul F pt s rfl rfl
      · rfl
    rw [hr]
    exact F.injective.eq_iff
  rw [hgraph]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

theorem holds_affineGuard_ambient {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (ϖ : M)
    {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (ν : Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (b : Fin (affineParamDim p n) → VF M) :
    Holds ϖ (affineGuard γ μ ν) (vfAssign b) ↔
      Holds ϖ γ (vfAssign (b ∘ idxC)) ∧
      (∀ i j, Holds ϖ (μ i j) (vfAssign (Fin.snoc (b ∘ idxC) (b (idxA i j))))) ∧
      (∀ j, Holds ϖ (ν j) (vfAssign (Fin.snoc (b ∘ idxC) (b (idxW j))))) ∧
      (b ∘ idxY) = (Matrix.of fun i j => b (idxA i j)) *ᵥ (b ∘ idxX) + (b ∘ idxW) :=
  holds_affineGuard_field (ambientField (K := M)) ϖ γ μ ν b

theorem holds_affineGuard_local (L : PointedLocalField)
    {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (ν : Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (b : Fin (affineParamDim p n) → L.carrier) :
    L.HoldsAt (affineGuard γ μ ν) b Fin.elim0 ↔
      L.HoldsAt γ (b ∘ idxC) Fin.elim0 ∧
      (∀ i j, L.HoldsAt (μ i j) (Fin.snoc (b ∘ idxC) (b (idxA i j))) Fin.elim0) ∧
      (∀ j, L.HoldsAt (ν j) (Fin.snoc (b ∘ idxC) (b (idxW j))) Fin.elim0) ∧
      (b ∘ idxY) = (Matrix.of fun i j => b (idxA i j)) *ᵥ (b ∘ idxX) + (b ∘ idxW) := by
  have hass {m : ℕ} (v : Fin m → L.carrier) :
      L.assign v Fin.elim0 =
        Sum.elim ((ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)).pack ∘ v) Fin.elim0 := by
    funext u; rcases u with u | u
    · rfl
    · exact u.elim0
  simpa only [PointedLocalField.HoldsAt, hass] using
    holds_affineGuard_field (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)) L.pt γ μ ν b

end AffineGuard

end SpecializingHK.PaperIII.Section3.FamilyKRCAux
