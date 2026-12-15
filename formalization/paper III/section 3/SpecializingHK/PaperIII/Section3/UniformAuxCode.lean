import SpecializingHK.PaperIII.Section3.UniformAuxLocal
import SpecializingHK.PaperIII.Section3.Schwartz
import SpecializingHK.PaperIII.Section3.BridgeCodes
import SpecializingHK.PaperII.Section5.Thm54CertConstructions
import SpecializingHK.PaperI.Section4.Guards
import SpecializingHK.PaperI.Section4.Jacobian

/-!
# Auxiliary code, object, and KCC constructions for Proposition 3.7 (2)–(3)

* Term substitution in `PresCode` and `FormCode`, and the dot-product shear term `d - a · x`;
* `oPowObj`, `oPowCode`, `mulOPowCode`: coding multiplication by `𝐨_{v(r)}ⁿ`;
* `restrictBallObj`, `restrictBoxObj`, `twistTransport`: restricting objects to `𝔬(a, v(c))` or
  `InBox E` and shearing `(d, x) ↦ (d - a · x, x)`;
* `ballPintCode`, `twistBoxPintCode`: QF codes for the fibres over `d` of the restricted/sheared
  partial integrals, with their local Tonelli and `dxMeasure`-integrability identities;
* KCC identities for `AlmostInt.dist` and `fourierDist`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 (VF RV RVInfinity Gamma vfValue finiteValue)
open DiamondIntegral.Section3 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section3.UniformAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi cube dot)
open SpecializingHK.PaperII.Section5.CertificateCodes

open private holds_and holds_not holds_iInf holds_le holds_eq holds_rvEqZero
  ptValue ptValue_rv ptValue_var ptValue_vfSub ptValue_rvOne
  from SpecializingHK.PaperI.Section4.Transfer
open private isQF_iInf from SpecializingHK.PaperI.Section4.Guards
open private vfMap FormCode.join from SpecializingHK.PaperI.Section4.Constructions
open private lintegral_append measurable_lintegral_append countableRV codeDensity
  measurable_codeDensity volL_eq_tsum_lintegral form_valueL_relabel
  from SpecializingHK.PaperIII.Section3.FnAuxIntegral

/-! ### Part 1: Term substitution in formulas, `PresCode`, `FormCode`, and polynomial terms -/

section Subst

theorem subst_isQF {α β : Type} {p : LRVpt.Formula α} (hp : p.IsQF)
    (f : α → LRVpt.Term β) : (p.subst f).IsQF := by
  induction hp with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ h₁ h₂ => exact h₁.imp h₂

def presCodeSubst {α β : Type} (f : α → LRVpt.Term β) (τ : PresCode α) : PresCode β where
  n := τ.n
  pos := τ.pos
  graph := τ.graph.subst (Sum.elim (fun i => (f i).relabel Sum.inl) (fun j => Term.var (Sum.inr j)))

def formCodeSubst {α β : Type} (f : α → LRVpt.Term β) (ω : FormCode α) : FormCode β where
  r := ω.r
  pres j := presCodeSubst f (ω.pres j)

theorem presCodeSubst_isQF {α β : Type} {τ : PresCode α} (hτ : τ.IsQF)
    (f : α → LRVpt.Term β) : (presCodeSubst f τ).IsQF :=
  subst_isQF hτ _

theorem formCodeSubst_isQF {α β : Type} {ω : FormCode α} (hω : ω.IsQF)
    (f : α → LRVpt.Term β) : (formCodeSubst f ω).IsQF :=
  fun j => presCodeSubst_isQF (hω j) f

theorem holds_subst {K α β : Type} [LRV.Structure K] {pt : K}
    (p : LRVpt.Formula α) (f : α → LRVpt.Term β) (g : β → K) :
    Holds pt (p.subst f) g ↔ Holds pt p (fun i => (f i).realize (M := Pointed K pt) g) :=
  BoundedFormula.realize_subst (M := Pointed K pt) (φ := p) (tf := f) (v := g) (xs := default)

theorem holds_presCodeSubst {K α β : Type} [LRV.Structure K] {pt : K}
    (τ : PresCode α) (f : α → LRVpt.Term β) (g : β → K) (t' : K) :
    Holds pt (presCodeSubst f τ).graph (Sum.elim g (fun _ => t')) ↔
      Holds pt τ.graph (Sum.elim (fun i => (f i).realize (M := Pointed K pt) g) (fun _ => t')) := by
  change Holds pt (τ.graph.subst _) (Sum.elim g (fun _ => t')) ↔ _
  rw [holds_subst]
  apply iff_of_eq
  congr 1
  funext u
  rcases u with i | j
  · simp only [Sum.elim_inl, Term.realize_relabel, Sum.elim_comp_inl]
  · rfl

theorem formCodeSubst_valueL {α β : Type} (ω : FormCode α) (f : α → LRVpt.Term β)
    (L : PointedLocalField) (g : β → L.K) :
    (formCodeSubst f ω).valueL L g =
      ω.valueL L (fun i => (f i).realize (M := Pointed L.K L.pt) g) := by
  unfold FormCode.valueL
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (presCodeSubst f (ω.pres j)).HoldsL L g =
      (ω.pres j).HoldsL L (fun i => (f i).realize (M := Pointed L.K L.pt) g) := by
    funext t
    exact propext (holds_presCodeSubst (ω.pres j) f g (L.rvPt t))
  change (presCodeSubst f (ω.pres j)).valueL L g = (ω.pres j).valueL L _
  unfold PresCode.valueL
  rw [h]
  rfl

def vfZeroT {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfZero) Fin.elim0
def vfOneT {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfOne) Fin.elim0
def vfAddT {α : Type} (s t : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfAdd) ![s, t]
def vfMulT {α : Type} (s t : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfMul) ![s, t]

def vfDotListT {α : Type} {n : ℕ} (u v : Fin n → LRVpt.Term α) : List (Fin n) → LRVpt.Term α
  | [] => vfZeroT
  | i :: l => vfAddT (vfMulT (u i) (v i)) (vfDotListT u v l)

def vfDotT {α : Type} {n : ℕ} (u v : Fin n → LRVpt.Term α) : LRVpt.Term α :=
  vfDotListT u v (List.finRange n)

def vfSubDotT {α : Type} {n : ℕ} (d : LRVpt.Term α) (u v : Fin n → LRVpt.Term α) : LRVpt.Term α :=
  PtTerm.vfSub d (vfDotT u v)

section FieldTerms

variable {K U α : Type} [CommRing K] [LRV.Structure U] (pack : K → U) (pt : U) (s : α → U)

theorem realize_vfZeroT
    (hzero : Structure.funMap (L := LRV) (M := U) Fn.vfZero Fin.elim0 = pack 0) :
    (vfZeroT : LRVpt.Term α).realize (M := Pointed U pt) s = pack 0 := by
  change Structure.funMap (L := LRV) (M := U) Fn.vfZero _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := U) Fn.vfZero)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → U))).trans hzero

theorem realize_vfOneT
    (hone : Structure.funMap (L := LRV) (M := U) Fn.vfOne Fin.elim0 = pack 1) :
    (vfOneT : LRVpt.Term α).realize (M := Pointed U pt) s = pack 1 := by
  change Structure.funMap (L := LRV) (M := U) Fn.vfOne _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := U) Fn.vfOne)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → U))).trans hone

theorem realize_vfAddT (hadd : ∀ x₁ x₂ : K, iVFAdd (pack x₁) (pack x₂) = pack (x₁ + x₂))
    {t₁ t₂ : LRVpt.Term α} {x₁ x₂ : K}
    (h₁ : t₁.realize (M := Pointed U pt) s = pack x₁)
    (h₂ : t₂.realize (M := Pointed U pt) s = pack x₂) :
    (vfAddT t₁ t₂).realize (M := Pointed U pt) s = pack (x₁ + x₂) := by
  refine (Term.realize_functions_apply₂ (M := Pointed U pt) (f := Sum.inl Fn.vfAdd)
    (t₁ := t₁) (t₂ := t₂) (v := s)).trans ?_
  change iVFAdd _ _ = _
  rw [h₁, h₂, hadd]

theorem realize_vfMulT (hmul : ∀ x₁ x₂ : K, iVFMul (pack x₁) (pack x₂) = pack (x₁ * x₂))
    {t₁ t₂ : LRVpt.Term α} {x₁ x₂ : K}
    (h₁ : t₁.realize (M := Pointed U pt) s = pack x₁)
    (h₂ : t₂.realize (M := Pointed U pt) s = pack x₂) :
    (vfMulT t₁ t₂).realize (M := Pointed U pt) s = pack (x₁ * x₂) := by
  refine (Term.realize_functions_apply₂ (M := Pointed U pt) (f := Sum.inl Fn.vfMul)
    (t₁ := t₁) (t₂ := t₂) (v := s)).trans ?_
  change iVFMul _ _ = _
  rw [h₁, h₂, hmul]

theorem realize_vfSubT (hadd : ∀ x₁ x₂ : K, iVFAdd (pack x₁) (pack x₂) = pack (x₁ + x₂))
    (hneg : ∀ x : K, iVFNeg (pack x) = pack (-x))
    {t₁ t₂ : LRVpt.Term α} {x₁ x₂ : K}
    (h₁ : t₁.realize (M := Pointed U pt) s = pack x₁)
    (h₂ : t₂.realize (M := Pointed U pt) s = pack x₂) :
    (PtTerm.vfSub t₁ t₂).realize (M := Pointed U pt) s = pack (x₁ - x₂) := by
  change ptValue pt s (PtTerm.vfSub t₁ t₂) = _
  rw [ptValue_vfSub]
  change iVFAdd (t₁.realize (M := Pointed U pt) s) (iVFNeg (t₂.realize (M := Pointed U pt) s)) = _
  rw [h₁, h₂, hneg, hadd, sub_eq_add_neg]

theorem realize_vfDotListT
    (hzero : Structure.funMap (L := LRV) (M := U) Fn.vfZero Fin.elim0 = pack 0)
    (hadd : ∀ x₁ x₂ : K, iVFAdd (pack x₁) (pack x₂) = pack (x₁ + x₂))
    (hmul : ∀ x₁ x₂ : K, iVFMul (pack x₁) (pack x₂) = pack (x₁ * x₂))
    {n : ℕ} (u v : Fin n → LRVpt.Term α) (a b : Fin n → K)
    (hu : ∀ i, (u i).realize (M := Pointed U pt) s = pack (a i))
    (hv : ∀ i, (v i).realize (M := Pointed U pt) s = pack (b i)) :
    ∀ l : List (Fin n),
      (vfDotListT u v l).realize (M := Pointed U pt) s = pack (l.map fun i => a i * b i).sum
  | [] => realize_vfZeroT pack pt s hzero
  | i :: l => by
    rw [vfDotListT, List.map_cons, List.sum_cons]
    exact realize_vfAddT pack pt s hadd (realize_vfMulT pack pt s hmul (hu i) (hv i))
      (realize_vfDotListT hzero hadd hmul u v a b hu hv l)

theorem realize_vfSubDotT
    (hzero : Structure.funMap (L := LRV) (M := U) Fn.vfZero Fin.elim0 = pack 0)
    (hadd : ∀ x₁ x₂ : K, iVFAdd (pack x₁) (pack x₂) = pack (x₁ + x₂))
    (hmul : ∀ x₁ x₂ : K, iVFMul (pack x₁) (pack x₂) = pack (x₁ * x₂))
    (hneg : ∀ x : K, iVFNeg (pack x) = pack (-x))
    {n : ℕ} (d : LRVpt.Term α) (u v : Fin n → LRVpt.Term α)
    (d₀ : K) (a b : Fin n → K)
    (hd : d.realize (M := Pointed U pt) s = pack d₀)
    (hu : ∀ i, (u i).realize (M := Pointed U pt) s = pack (a i))
    (hv : ∀ i, (v i).realize (M := Pointed U pt) s = pack (b i)) :
    (vfSubDotT d u v).realize (M := Pointed U pt) s = pack (d₀ - ∑ i, a i * b i) := by
  rw [vfSubDotT, vfDotT, Fin.sum_univ_def]
  exact realize_vfSubT pack pt s hadd hneg hd
    (realize_vfDotListT pack pt s hzero hadd hmul u v a b hu hv (List.finRange n))

end FieldTerms

end Subst

/-! ### Part 2: `oPowObj`, `oPowCode`, `VFCode.prod_realizesIn`, and `mulOPowCode` -/

section OPow

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

def oPowObj (T : Setting M) : (n : ℕ) → (r : VF M) → r ≠ 0 → r.val ∈ (T.C.base : Set M) →
    DiamondCategory.VFObject (M := M) (T.C.base : Set M) n
  | 0, _, _, _ => Bounded.pointObject T.hc (T.C.base : Set M)
  | n + 1, r, hr, hrT =>
      DiamondProduct.VFObject.product T.hc (oPowObj T n r hr hrT)
        (Bounded.openDiscObject T.hc (T.value_named r hr hrT))

theorem oPowObj_labels (T : Setting M) (n : ℕ) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) :
    (oPowObj T n r hr hrT).labels = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (oPowObj T n r hr hrT).labels + 0 = 0
    rw [ih]

theorem oPowObj_mem (T : Setting M) (n : ℕ) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) (x : Fin n → VF M)
    (t : Fin (oPowObj T n r hr hrT).labels → RVInfinity M) :
    (x, t) ∈ (oPowObj T n r hr hrT).carrier.carrier ↔ ∀ i, Valued.v (x i) < Valued.v r := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact i.elim0
    · intro _; exact Set.mem_univ _
  | succ n ih =>
    change (x, t) ∈ (mixedProductDomain (oPowObj T n r hr hrT).carrier
      (Bounded.openDiscObject T.hc (T.value_named r hr hrT)).carrier).carrier ↔ _
    rw [mem_mixedProductDomain, ih]
    have hdisc : (x ∘ Fin.natAdd n, t ∘ Fin.natAdd (oPowObj T n r hr hrT).labels) ∈
        (Bounded.openDiscObject T.hc (T.value_named r hr hrT)).carrier.carrier ↔
        Valued.v (x (Fin.natAdd n 0)) < Valued.v r := by
      change (finiteValue r hr).val < vfValue (x (Fin.natAdd n 0)) ↔ _
      exact vlt_iff r (x (Fin.natAdd n 0))
    rw [hdisc]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun j => h1 j) (fun j => ?_) i
      rw [Subsingleton.elim j 0]
      exact h2
    · intro h
      exact ⟨fun j => h (Fin.castAdd 1 j), h (Fin.natAdd n 0)⟩

theorem oPowObj_form (T : Setting M) (n : ℕ) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) (w : (oPowObj T n r hr hrT).carrier) :
    gammaMapValue (oPowObj T n r hr hrT).form w = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases w with ⟨⟨x, t⟩, hw⟩
    change gammaMapValue (DiamondProduct.productForm T.hc (oPowObj T n r hr hrT)
      (Bounded.openDiscObject T.hc (T.value_named r hr hrT))) ⟨(x, t), hw⟩ = 1
    rw [DiamondProduct.productForm_value T.hc]
    rw [ih ⟨_, ((mem_mixedProductDomain _ _ (x, t)).mp hw).1⟩]
    change (1 : Gamma M) * 1 = 1
    rw [mul_one]

theorem toKRC_cls_oPowObj (T : Setting M) (n : ℕ) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) :
    Bounded.toKRC T.hc (ModelValueGroup M) _ (Bounded.cls T.hc (oPowObj T n r hr hrT)) =
      oPow' T n r hr hrT := by
  induction n with
  | zero =>
    dsimp only [oPowObj, oPow']
    have h1 : (Bounded.cls T.hc (Bounded.pointObject T.hc (T.C.base : Set M)) :
        Bounded.KD T.hc (ModelValueGroup M) (T.C.base : Set M)) = 1 :=
      DiamondRing.ringClass_one _ _ _
    rw [h1, map_one, Fin.prod_univ_zero]
  | succ n ih =>
    have hprod : (Bounded.cls T.hc (oPowObj T (n + 1) r hr hrT) :
        Bounded.KD T.hc (ModelValueGroup M) (T.C.base : Set M)) =
        Bounded.cls T.hc (oPowObj T n r hr hrT) *
          Bounded.oD T.hc (ModelValueGroup M) (T.value_named r hr hrT) :=
      DiamondRing.ringClass_product (ModelValueGroup M) T.hc
        (Bounded.pointObject T.hc (T.C.base : Set M)) _ _
    rw [hprod, map_mul, ih]
    unfold oPow'
    rw [Fin.prod_univ_castSucc]
    rfl

def oPowCode (n : ℕ) : VFCode 1 0 n where
  m := 0
  dom := Formula.iInf fun i : Fin n =>
    ∼ (PtTerm.le (PtTerm.rv (Term.var (Sum.inr (Sum.inl i))))
      (PtTerm.rv (Term.var (Sum.inl (Sum.inl 0)))))
  form := FormCode.zero

theorem oPowCode_isQF (n : ℕ) : (oPowCode n).IsQF := by
  refine ⟨isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF.not, fun j => j.elim0⟩

theorem oPowCode_realizesIn (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (T : Setting M) (n : ℕ) (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M))
    (C : GammaGroundContext M) (hC : (T.C.base : Set M) ⊆ (C.real : Set M)) :
    (oPowCode n).RealizesIn hc C.base ϖ (vfAssign ![r])
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (oPowObj T n r hr hrT))) := by
  refine ⟨oPowObj_labels T n r hr hrT, ?_, ?_⟩
  · intro x t
    have hmem := oPowObj_mem T n r hr hrT x (fun j => t (Fin.cast (oPowObj_labels T n r hr hrT) j))
    change (x, fun j => t (Fin.cast (oPowObj_labels T n r hr hrT) j)) ∈
      (oPowObj T n r hr hrT).carrier.carrier ↔ _
    rw [hmem]
    simp only [oPowCode, holds_iInf, holds_not, holds_le, ptValue_rv, ptValue_var,
      Sum.elim_inl, Sum.elim_inr, vfAssign, Matrix.cons_val_zero]
    refine forall_congr' fun i => v_lt_iff_not_iLe (x i) r
  · intro w
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    change gammaMapValue (oPowObj T n r hr hrT).form w = ∏ j : Fin 0, Fin.elim0 j
    rw [Fin.prod_univ_zero]
    exact oPowObj_form T n r hr hrT w

theorem oPowCode_volL (n : ℕ) (L : PointedLocalField) {r : L.carrier} (hr : r ≠ 0) :
    (oPowCode n).volL L ![r] Fin.elim0 = haarPi L.carrier n (cube L.carrier 0 (ordZ L.carrier r)) := by
  unfold VFCode.volL
  dsimp only [oPowCode]
  rw [tsum_eq_single (Fin.elim0 : Fin 0 → L.RV)]
  · have hset : (oPowCode n).fibreL L ![r] Fin.elim0 Fin.elim0 =
        cube L.carrier 0 (ordZ L.carrier r) := by
      ext x
      rw [cube_mem_iff_vL_lt L.carrier 0 hr x]
      change Holds L.pt (oPowCode n).dom _ ↔ _
      simp only [oPowCode, holds_iInf, holds_not, holds_le, ptValue_rv, ptValue_var,
        VFCode.assignL, PointedLocalField.assign, mixedAssign, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Pi.zero_apply, sub_zero]
      refine forall_congr' fun i => ?_
      change ¬ iLe (iRv (Sum.inl (x i) : L.K)) (iRv (Sum.inl r)) ↔ _
      rw [ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvMap_eq,
        ACVFQE.Models.ConcreteValued.le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv, not_le]
    have hform : ∀ x : Fin n → L.carrier,
        qpowQ L.carrier ((oPowCode n).formL L ![r] Fin.elim0 x Fin.elim0) = 1 := by
      intro x
      dsimp only [VFCode.formL, oPowCode, FormCode.zero, FormCode.valueL]
      rw [Fin.sum_univ_zero]
      simp [qpowQ]
    change ∫⁻ x in (oPowCode n).fibreL L ![r] Fin.elim0 Fin.elim0,
        qpowQ L.carrier ((oPowCode n).formL L ![r] Fin.elim0 x Fin.elim0) ∂(haarPi L.carrier n) = _
    rw [hset]
    simp_rw [hform]
    rw [setLIntegral_one]
  · intro t ht
    exact (ht (Subsingleton.elim t Fin.elim0)).elim

theorem prod_realizesIn (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    {S : Set M} {p k l : ℕ} {b : Fin p → VF M}
    {A : VFCode p 0 k} {B : VFCode p 0 l}
    {X : DiamondCategory.VFObject (M := M) S k}
    {Y : DiamondCategory.VFObject (M := M) S l}
    (C : GammaGroundContext M) (hC : S ⊆ (C.real : Set M))
    (hA : A.RealizesIn hc C.base ϖ (vfAssign b) (Corollary727.forgetMVF C hc (Bounded.extObj hC X)))
    (hB : B.RealizesIn hc C.base ϖ (vfAssign b) (Corollary727.forgetMVF C hc (Bounded.extObj hC Y))) :
    (A.prod B).RealizesIn hc C.base ϖ (vfAssign b)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (DiamondProduct.VFObject.product hc X Y))) := by
  have hAr : X.labels = A.m := hA.arity
  have hBr : Y.labels = B.m := hB.arity
  have hPr : (DiamondProduct.VFObject.product hc X Y).labels = (A.prod B).m :=
    congrArg₂ (· + ·) hAr hBr
  refine ⟨hPr, ?_, ?_⟩
  · intro x t
    change (x, fun j => t (Fin.cast hPr j)) ∈ (mixedProductDomain X.carrier Y.carrier).carrier ↔ _
    rw [mem_mixedProductDomain]
    have hr (i : Fin Y.labels) :
        Fin.cast hPr (Fin.natAdd X.labels i) = Fin.natAdd A.m (Fin.cast hBr i) :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, hAr])
    change _ ↔ Holds ϖ (A.dom.relabel _ ⊓ B.dom.relabel _) _
    simp only [holds_and, AffineAux.holds_relabel, vfMap, Sum.elim_comp_map, Function.comp_id]
    refine and_congr ?_ ?_
    · exact hA.dom (x ∘ Fin.castAdd l) (t ∘ Fin.castAdd B.m)
    · have he : (fun j => t (Fin.cast hPr j)) ∘ Fin.natAdd X.labels =
          (fun j => t (Fin.natAdd A.m (Fin.cast hBr j))) := funext fun i => congrArg t (hr i)
      rw [he]
      exact hB.dom (x ∘ Fin.natAdd k) (t ∘ Fin.natAdd A.m)
  · rintro ⟨⟨x, t⟩, hp⟩
    have hp' : (x, t) ∈ (mixedProductDomain X.carrier Y.carrier).carrier := hp
    obtain ⟨hx, hy⟩ := (mem_mixedProductDomain X.carrier Y.carrier (x, t)).mp hp'
    obtain ⟨γ, hγ, hω⟩ := hA.form ⟨(x ∘ Fin.castAdd l, t ∘ Fin.castAdd Y.labels), hx⟩
    obtain ⟨δ, hδ, hη⟩ := hB.form ⟨(x ∘ Fin.natAdd k, t ∘ Fin.natAdd X.labels), hy⟩
    refine ⟨Fin.append γ δ, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · obtain ⟨u, hu, hv⟩ := hγ i
        refine ⟨u, fun u' hu' => ?_, ?_⟩
        · simp only [VFCode.prod, FormCode.join, FormCode.relabel, PresCode.relabel,
            Fin.append_left, AffineAux.holds_relabel, vfMap, Sum.elim_comp_map, Function.comp_id]
          have he : Sum.elim (Sum.elim (vfAssign b)
              (Sum.elim ((fun i => (x i).val) ∘ Fin.castAdd l)
                ((fun j => (t (Fin.cast hPr.symm j)).val) ∘ Fin.castAdd B.m))) (fun _ : Fin 1 => u') =
              Sum.elim (Sum.elim (vfAssign b)
                (Sum.elim (fun i => ((x ∘ Fin.castAdd l) i).val)
                  (fun m => ((t ∘ Fin.castAdd Y.labels) (Fin.cast hAr.symm m)).val)))
                (fun _ : Fin 1 => u') := by
            congr 2
          exact (congrArg (Holds ϖ (A.form.pres i).graph) he).to_iff.trans (hu u' hu')
        · simpa only [VFCode.prod, FormCode.join, FormCode.relabel, PresCode.relabel,
            Fin.append_left] using hv
      · obtain ⟨u, hu, hv⟩ := hδ i
        refine ⟨u, fun u' hu' => ?_, ?_⟩
        · simp only [VFCode.prod, FormCode.join, FormCode.relabel, PresCode.relabel,
            Fin.append_right, AffineAux.holds_relabel, vfMap, Sum.elim_comp_map, Function.comp_id]
          have he : Sum.elim (Sum.elim (vfAssign b)
              (Sum.elim ((fun i => (x i).val) ∘ Fin.natAdd k)
                ((fun j => (t (Fin.cast hPr.symm j)).val) ∘ Fin.natAdd A.m))) (fun _ : Fin 1 => u') =
              Sum.elim (Sum.elim (vfAssign b)
                (Sum.elim (fun i => ((x ∘ Fin.natAdd k) i).val)
                  (fun m => ((t ∘ Fin.natAdd X.labels) (Fin.cast hBr.symm m)).val)))
                (fun _ : Fin 1 => u') := by
            congr 2; congr 1
            funext m; simp [Function.comp_apply]; congr 2; exact Fin.ext (by simp [hAr])
          exact (congrArg (Holds ϖ (B.form.pres i).graph) he).to_iff.trans (hu u' hu')
        · simpa only [VFCode.prod, FormCode.join, FormCode.relabel, PresCode.relabel,
            Fin.append_right] using hv
    · change gammaMapValue (DiamondProduct.productForm hc X Y) ⟨(x, t), hp'⟩ = ∏ j, Fin.append γ δ j
      rw [DiamondProduct.productForm_value hc X Y x t hp', Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      exact congrArg₂ (· * ·) hω hη

def mulOPowCode {p k : ℕ} (n : ℕ) (rIdx : Fin p) (A : VFCode p 0 k) : VFCode p 0 (n + k) :=
  (relabelParams (oPowCode n) (Sum.elim (fun _ => Sum.inl rIdx) Fin.elim0)).prod A

theorem mulOPowCode_isQF {p k : ℕ} (n : ℕ) (rIdx : Fin p) {A : VFCode p 0 k} (hA : A.IsQF) :
    (mulOPowCode n rIdx A).IsQF :=
  VFCode.prod_isQF (relabelParams_qf (oPowCode_isQF n) _) hA

theorem mulOPowCode_realizesIn (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (T : Setting M) {p k : ℕ} (n : ℕ) (rIdx : Fin p) (b : Fin p → VF M)
    (hr : b rIdx ≠ 0) (hrT : (b rIdx).val ∈ (T.C.base : Set M))
    (A : VFCode p 0 k) (Y : DiamondCategory.VFObject (M := M) (T.C.base : Set M) k)
    (C : GammaGroundContext M) (hC : (T.C.base : Set M) ⊆ (C.real : Set M))
    (hA : A.RealizesIn hc C.base ϖ (vfAssign b) (Corollary727.forgetMVF C hc (Bounded.extObj hC Y))) :
    (mulOPowCode n rIdx A).RealizesIn hc C.base ϖ (vfAssign b)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC
        (DiamondProduct.VFObject.product hc (oPowObj T n (b rIdx) hr hrT) Y))) := by
  refine prod_realizesIn hc ϖ C hC ?_ hA
  have hcomp : vfAssign b ∘ Sum.elim (fun _ : Fin 1 => (Sum.inl rIdx : Fin p ⊕ Fin 0)) Fin.elim0 =
      vfAssign ![b rIdx] := by
    funext u
    rcases u with j | j
    · rw [Subsingleton.elim j 0]; rfl
    · exact j.elim0
  refine ⟨(oPowCode_realizesIn hc ϖ T n (b rIdx) hr hrT C hC).arity, ?_, ?_⟩
  · intro x t
    simpa only [relabelParams, AffineAux.holds_relabel, Sum.elim_comp_map, Function.comp_id, hcomp]
      using (oPowCode_realizesIn hc ϖ T n (b rIdx) hr hrT C hC).dom x t
  · intro w
    obtain ⟨γ, _, hw⟩ := (oPowCode_realizesIn hc ϖ T n (b rIdx) hr hrT C hC).form w
    refine ⟨γ, fun j => j.elim0, hw⟩

theorem mulOPowCode_volL {p k : ℕ} (n : ℕ) (rIdx : Fin p) {A : VFCode p 0 k} (hA : A.IsQF)
    (L : PointedLocalField) (b : Fin p → L.carrier) (hr : b rIdx ≠ 0) :
    (mulOPowCode n rIdx A).volL L b Fin.elim0 =
      haarPi L.carrier n (cube L.carrier 0 (ordZ L.carrier (b rIdx))) * A.volL L b Fin.elim0 := by
  unfold mulOPowCode
  rw [volL_prod _ A (relabelParams_qf (oPowCode_isQF n) _) hA]
  congr 1
  rw [relabelParams_vol (oPowCode n) _ L b Fin.elim0 ![b rIdx] Fin.elim0 (by
    funext u
    rcases u with j | j
    · rw [Subsingleton.elim j 0]; rfl
    · exact j.elim0)]
  exact oPowCode_volL n L hr

end OPow

/-! ### Part 3: Restriction of objects to `𝔬(a, v(c))` and `InBox E` -/

section Restrict

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

private def xCoordIdx {n k : ℕ} (i : Fin n) : Fin ((1 + n) + k) :=
  Fin.castAdd k (Fin.natAdd 1 i)

omit [M ⊨ Axioms.ACVF] in
private theorem definable_fin_iInter {α : Type} {S : Set M} {n : ℕ}
    (P : Fin n → Set (α → M)) (hP : ∀ i, S.Definable LRV (P i)) :
    S.Definable LRV {z : α → M | ∀ i, z ∈ P i} := by
  induction n with
  | zero =>
    have heq : {z : α → M | ∀ i : Fin 0, z ∈ P i} = Set.univ := by
      ext z; simp
    rw [heq]
    exact Set.definable_univ
  | succ n ih =>
    have heq : {z : α → M | ∀ i : Fin (n + 1), z ∈ P i} =
        P 0 ∩ {z : α → M | ∀ i : Fin n, z ∈ P i.succ} := by
      ext z; exact Fin.forall_fin_succ
    rw [heq]
    exact (hP 0).inter (ih (fun i => P i.succ) (fun i => hP i.succ))

private theorem restrict_definable_ball (T : Setting M) {n k r : ℕ}
    (a : Fin n → VF M) (c : VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (hcT : c.val ∈ (T.C.base : Set M)) :
    (rawMixedSpace (M := M) ((1 + n) + k) r).Definable (T.C.base : Set M)
      {q : (rawMixedSpace (M := M) ((1 + n) + k) r).Carrier |
        ∀ i, Valued.v (q.1 (xCoordIdx i) - a i) < Valued.v c} := by
  let S : Set M := (T.C.base : Set M)
  have hi (i : Fin n) : S.Definable LRV
      {z : Fin ((1 + n) + k) ⊕ Fin r → M |
        ¬ iLe (iRv (iVFAdd (z (Sum.inl (xCoordIdx i))) (iVFNeg (a i).val))) (iRv c.val)} :=
    (rvCode_compare_definable
      (rv_scalarCode_definable (scalarSubCode_definable (Set.DefinableFun.proj LRV)
        (LRV.definableFun_const _ (ha i))))
      (rv_scalarCode_definable (LRV.definableFun_const _ hcT))).compl
  have hall := definable_fin_iInter
    (fun i => {z : Fin ((1 + n) + k) ⊕ Fin r → M |
      ¬ iLe (iRv (iVFAdd (z (Sum.inl (xCoordIdx i))) (iVFNeg (a i).val))) (iRv c.val)}) hi
  have hdom := (rawMixedSpace (M := M) ((1 + n) + k) r).definable_domain S
  show S.Definable LRV ((rawMixedSpace (M := M) ((1 + n) + k) r).preimage _)
  convert hdom.inter hall using 1
  ext z
  constructor
  · rintro ⟨hz, hq⟩
    refine ⟨hz, fun i => ?_⟩
    have he : (((rawMixedSpace (M := M) ((1 + n) + k) r).decode ⟨z, hz⟩).1 (xCoordIdx i)).val =
        z (Sum.inl (xCoordIdx i)) :=
      congrFun (mixedValues_decode (M := M) ⟨z, hz⟩) (Sum.inl (xCoordIdx i))
    have hsub : iVFAdd (z (Sum.inl (xCoordIdx i))) (iVFNeg (a i).val) =
        (((rawMixedSpace (M := M) ((1 + n) + k) r).decode ⟨z, hz⟩).1 (xCoordIdx i) - a i).val := by
      rw [← he, sub_eq_add_neg]; rfl
    change ¬ iLe (iRv (iVFAdd (z (Sum.inl (xCoordIdx i))) (iVFNeg (a i).val))) (iRv c.val)
    rw [hsub]
    exact (v_lt_iff_not_iLe _ c).mp (hq i)
  · rintro ⟨hz, hq⟩
    refine ⟨hz, fun i => ?_⟩
    have he : (((rawMixedSpace (M := M) ((1 + n) + k) r).decode ⟨z, hz⟩).1 (xCoordIdx i)).val =
        z (Sum.inl (xCoordIdx i)) :=
      congrFun (mixedValues_decode (M := M) ⟨z, hz⟩) (Sum.inl (xCoordIdx i))
    have hsub : iVFAdd (z (Sum.inl (xCoordIdx i))) (iVFNeg (a i).val) =
        (((rawMixedSpace (M := M) ((1 + n) + k) r).decode ⟨z, hz⟩).1 (xCoordIdx i) - a i).val := by
      rw [← he, sub_eq_add_neg]; rfl
    have hiq : ¬ iLe (iRv (iVFAdd (z (Sum.inl (xCoordIdx i))) (iVFNeg (a i).val))) (iRv c.val) := hq i
    rw [hsub] at hiq
    exact (v_lt_iff_not_iLe _ c).mpr hiq

private theorem restrict_definable_box (T : Setting M) {n k r : ℕ}
    (E : VF M) (hET : E.val ∈ (T.C.base : Set M)) :
    (rawMixedSpace (M := M) ((1 + n) + k) r).Definable (T.C.base : Set M)
      {q : (rawMixedSpace (M := M) ((1 + n) + k) r).Carrier |
        ∀ i, Valued.v (q.1 (xCoordIdx i)) ≤ Valued.v E} := by
  let S : Set M := (T.C.base : Set M)
  have hi (i : Fin n) : S.Definable LRV
      {z : Fin ((1 + n) + k) ⊕ Fin r → M | iLe (iRv E.val) (iRv (z (Sum.inl (xCoordIdx i))))} :=
    rvCode_compare_definable
      (rv_scalarCode_definable (LRV.definableFun_const _ hET))
      (rv_scalarCode_definable (Set.DefinableFun.proj LRV))
  have hall := definable_fin_iInter
    (fun i => {z : Fin ((1 + n) + k) ⊕ Fin r → M |
      iLe (iRv E.val) (iRv (z (Sum.inl (xCoordIdx i))))}) hi
  have hdom := (rawMixedSpace (M := M) ((1 + n) + k) r).definable_domain S
  show S.Definable LRV ((rawMixedSpace (M := M) ((1 + n) + k) r).preimage _)
  convert hdom.inter hall using 1
  ext z
  constructor
  · rintro ⟨hz, hq⟩
    refine ⟨hz, fun i => ?_⟩
    have he : (((rawMixedSpace (M := M) ((1 + n) + k) r).decode ⟨z, hz⟩).1 (xCoordIdx i)).val =
        z (Sum.inl (xCoordIdx i)) :=
      congrFun (mixedValues_decode (M := M) ⟨z, hz⟩) (Sum.inl (xCoordIdx i))
    change iLe (iRv E.val) (iRv (z (Sum.inl (xCoordIdx i))))
    rw [← he]
    exact (modelValued_compatible _ E).mpr (hq i)
  · rintro ⟨hz, hq⟩
    refine ⟨hz, fun i => ?_⟩
    have he : (((rawMixedSpace (M := M) ((1 + n) + k) r).decode ⟨z, hz⟩).1 (xCoordIdx i)).val =
        z (Sum.inl (xCoordIdx i)) :=
      congrFun (mixedValues_decode (M := M) ⟨z, hz⟩) (Sum.inl (xCoordIdx i))
    have hiq : iLe (iRv E.val) (iRv (z (Sum.inl (xCoordIdx i)))) := hq i
    rw [← he] at hiq
    exact (modelValued_compatible _ E).mp hiq

private theorem restrict_proper_of_inv {S : Set M} {n k r : ℕ}
    {X : DefSet (rawMixedSpace (M := M) ((1 + n) + k) r) S} (hX : ProperInvariant S X.carrier)
    {U : Set (Fin n → VF M)}
    (hUdef : (rawMixedSpace (M := M) ((1 + n) + k) r).Definable S
      {q : (rawMixedSpace (M := M) ((1 + n) + k) r).Carrier | (fun i => q.1 (xCoordIdx i)) ∈ U})
    {γ : Gamma M} (hγ : Bounded.GammaNamed S γ)
    (hUinv : ∀ x y : Fin n → VF M, (∀ i, γ.val < vfValue (x i - y i)) → (x ∈ U ↔ y ∈ U)) :
    ProperInvariant S (X.carrier ∩ {q | (fun i => q.1 (xCoordIdx i)) ∈ U}) := by
  obtain ⟨γX, hγX⟩ := hX.vfBounded
  obtain ⟨δX, hδX⟩ := hX.rvBounded
  refine ⟨Space.Definable.inter _ X.definable hUdef, ⟨γX, fun p hp => hγX p hp.1⟩,
    ⟨δX, fun p hp => hδX p hp.1⟩, fun t => ?_⟩
  obtain ⟨α, hαn, hα⟩ := hX.radii t
  let α' : Fin ((1 + n) + k) → Gamma M := fun j => max (α j) γ
  refine ⟨α', fun j => ?_, fun x y hxy => ?_⟩
  · dsimp only [α']
    rcases le_total (α j) γ with h | h
    · rw [max_eq_right h]; exact hγ.mono Set.subset_union_left
    · rw [max_eq_left h]; exact hαn j
  · have hxy₁ : Congruent α x y := fun j =>
      lt_of_le_of_lt (show (α j).val ≤ (α' j).val from le_max_left (α j) γ) (hxy j)
    have hxy₂ : ∀ i, γ.val < vfValue (x (xCoordIdx i) - y (xCoordIdx i)) := fun i =>
      lt_of_le_of_lt (show γ.val ≤ (α' (xCoordIdx i)).val from le_max_right _ γ) (hxy (xCoordIdx i))
    exact and_congr (hα x y hxy₁) (hUinv _ _ hxy₂)

def restrictBallDefSet (T : Setting M) {n k : ℕ}
    (a : Fin n → VF M) (c : VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (hcT : c.val ∈ (T.C.base : Set M))
    (X : DiamondCategory.VFObject (M := M) (T.C.base : Set M) ((1 + n) + k)) :
    DefSet (rawMixedSpace (M := M) ((1 + n) + k) X.labels) (T.C.base : Set M) :=
  ⟨X.carrier.carrier ∩ {q | ∀ i, Valued.v (q.1 (xCoordIdx i) - a i) < Valued.v c},
    Space.Definable.inter _ X.carrier.definable (restrict_definable_ball T a c ha hcT)⟩

def restrictBallObj (T : Setting M) {n k : ℕ}
    (a : Fin n → VF M) (c : VF M) (hc : c ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (hcT : c.val ∈ (T.C.base : Set M))
    (X : DiamondCategory.VFObject (M := M) (T.C.base : Set M) ((1 + n) + k)) :
    DiamondCategory.VFObject (M := M) (T.C.base : Set M) ((1 + n) + k) :=
  restrictObject X (restrictBallDefSet T a c ha hcT X) Set.inter_subset_left
    (restrict_proper_of_inv (U := {x : Fin n → VF M | ∀ i, Valued.v (x i - a i) < Valued.v c})
      X.proper (restrict_definable_ball T a c ha hcT) (T.value_named c hc hcT)
      (fun x y hxy => by
        refine forall_congr' fun i => ?_
        have hlt : Valued.v (x i - y i) < Valued.v c := (vlt_iff c (x i - y i)).mp (hxy i)
        constructor
        · intro hx
          have e : y i - a i = (x i - a i) - (x i - y i) := by ring
          rw [e]
          exact (Valuation.map_sub _ _ _).trans_lt (max_lt hx hlt)
        · intro hy
          have e : x i - a i = (y i - a i) + (x i - y i) := by ring
          rw [e]
          exact Valuation.map_add_lt _ hy hlt))

def restrictBoxDefSet (T : Setting M) {n k : ℕ}
    (E : VF M) (hET : E.val ∈ (T.C.base : Set M))
    (X : DiamondCategory.VFObject (M := M) (T.C.base : Set M) ((1 + n) + k)) :
    DefSet (rawMixedSpace (M := M) ((1 + n) + k) X.labels) (T.C.base : Set M) :=
  ⟨X.carrier.carrier ∩ {q | ∀ i, Valued.v (q.1 (xCoordIdx i)) ≤ Valued.v E},
    Space.Definable.inter _ X.carrier.definable (restrict_definable_box T E hET)⟩

def restrictBoxObj (T : Setting M) {n k : ℕ}
    (E : VF M) (hE : E ≠ 0) (hET : E.val ∈ (T.C.base : Set M))
    (X : DiamondCategory.VFObject (M := M) (T.C.base : Set M) ((1 + n) + k)) :
    DiamondCategory.VFObject (M := M) (T.C.base : Set M) ((1 + n) + k) :=
  restrictObject X (restrictBoxDefSet T E hET X) Set.inter_subset_left
    (restrict_proper_of_inv (U := {x : Fin n → VF M | ∀ i, Valued.v (x i) ≤ Valued.v E})
      X.proper (restrict_definable_box T E hET) (T.value_named E hE hET)
      (fun x y hxy => by
        refine forall_congr' fun i => ?_
        have hlt : Valued.v (x i - y i) < Valued.v E := (vlt_iff E (x i - y i)).mp (hxy i)
        constructor
        · intro hx
          have e : y i = x i - (x i - y i) := by ring
          rw [e]
          exact (Valuation.map_sub _ _ _).trans (max_le hx hlt.le)
        · intro hy
          have e : x i = y i + (x i - y i) := by ring
          rw [e]
          exact (Valuation.map_add _ _ _).trans (max_le hy hlt.le)))

theorem restrictBallObj_valueAt (T : Setting M) {n k : ℕ}
    (a : Fin n → VF M) (c : VF M) (hc : c ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (hcT : c.val ∈ (T.C.base : Set M))
    (X : DiamondCategory.VFObject (M := M) (T.C.base : Set M) ((1 + n) + k))
    (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Bounded.valueAt T.hc G (restrictBallObj T a c hc ha hcT X) (Fin.append d x) =
      if ∀ i, Valued.v (x i - a i) < Valued.v c then
        Bounded.valueAt T.hc G X (Fin.append d x)
      else 0 := by
  by_cases hx : ∀ i, Valued.v (x i - a i) < Valued.v c
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hx hn)]
    unfold Bounded.valueAt
    congr 2
    refine Bounded.obj_ext rfl ?_ (fun _ _ _ => rfl)
    rintro ⟨y, t⟩
    change ((Fin.append (Fin.append d x) y, t) ∈ X.carrier.carrier ∧
      ∀ i, Valued.v (Fin.append (Fin.append d x) y (xCoordIdx i) - a i) < Valued.v c) ↔
      (Fin.append (Fin.append d x) y, t) ∈ X.carrier.carrier
    simp only [xCoordIdx, Fin.append_left, Fin.append_right, hx, implies_true, and_true]
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hx)]
    unfold Bounded.valueAt
    have hempty : (Bounded.fibreObject (restrictBallObj T a c hc ha hcT X) (Fin.append d x)).carrier.carrier = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro ⟨y, t⟩ hp
      have h2 : ∀ i, Valued.v (Fin.append (Fin.append d x) y (xCoordIdx i) - a i) < Valued.v c := hp.2
      simp only [xCoordIdx, Fin.append_left, Fin.append_right] at h2
      exact hx h2
    rw [Bounded.cls_of_empty T.hc G _ hempty, map_zero]

theorem restrictBoxObj_valueAt (T : Setting M) {n k : ℕ}
    (E : VF M) (hE : E ≠ 0) (hET : E.val ∈ (T.C.base : Set M))
    (X : DiamondCategory.VFObject (M := M) (T.C.base : Set M) ((1 + n) + k))
    (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Bounded.valueAt T.hc G (restrictBoxObj T E hE hET X) (Fin.append d x) =
      if InBox E x then Bounded.valueAt T.hc G X (Fin.append d x) else 0 := by
  by_cases hx : InBox E x
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hx hn)]
    unfold Bounded.valueAt
    congr 2
    refine Bounded.obj_ext rfl ?_ (fun _ _ _ => rfl)
    rintro ⟨y, t⟩
    change ((Fin.append (Fin.append d x) y, t) ∈ X.carrier.carrier ∧
      ∀ i, Valued.v (Fin.append (Fin.append d x) y (xCoordIdx i)) ≤ Valued.v E) ↔
      (Fin.append (Fin.append d x) y, t) ∈ X.carrier.carrier
    simp only [xCoordIdx, Fin.append_left, Fin.append_right]
    exact and_iff_left hx
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hx)]
    unfold Bounded.valueAt
    have hempty : (Bounded.fibreObject (restrictBoxObj T E hE hET X) (Fin.append d x)).carrier.carrier = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro ⟨y, t⟩ hp
      have h2 : ∀ i, Valued.v (Fin.append (Fin.append d x) y (xCoordIdx i)) ≤ Valued.v E := hp.2
      simp only [xCoordIdx, Fin.append_left, Fin.append_right] at h2
      exact hx h2
    rw [Bounded.cls_of_empty T.hc G _ hempty, map_zero]

end Restrict

/-! ### Part 4: `twistTransport` -/

section TwistTransport

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

def twistTransportL (T : Setting M) {n : ℕ} (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) :
    List (Fin n) → Bounded.Transport (M := M) (T.C.base : Set M) (1 + n)
  | [] => Bounded.Transport.id
  | i :: l =>
      (T.unaryTransportG (dI n) (xI i) 1 (a i) (Or.inl (xI_ne_dI i)) one_ne_zero T.one_mem_base
        (ha i)).comp (twistTransportL T a ha l)

def twistTransport (T : Setting M) {n : ℕ} (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) :
    Bounded.Transport (M := M) (T.C.base : Set M) (1 + n) :=
  twistTransportL T a ha (List.finRange n)

theorem twistTransportL_pt (T : Setting M) {n : ℕ} (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (l : List (Fin n)) (y : Fin (1 + n) → VF M) :
    (twistTransportL T a ha l).pt y = twPt a l y := by
  induction l generalizing y with
  | nil => rfl
  | cons i l ih =>
    change (twistTransportL T a ha l).pt (Bounded.unaryPt (dI n) (xI i) 1 (a i) y) = _
    rw [ih]
    rfl

theorem twistTransport_pt (T : Setting M) {n : ℕ} (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    (twistTransport T a ha).pt (Fin.append d x) = Fin.append (cst (d 0 - ∑ i, a i * x i)) x := by
  rw [twistTransport, twistTransportL_pt, twPt_append, sum_finRange_eq]

theorem twistTransport_push_labels (T : Setting M) {n k : ℕ} (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (X : DiamondCategory.VFObject (M := M) (T.C.base : Set M) ((1 + n) + k)) :
    ((twistTransport T a ha).push k X).labels = X.labels :=
  congrArg (fun Y : DiamondCategory.VFObject (M := M) _ k => Y.labels)
    ((twistTransport T a ha).fibre k X 0)

theorem twistTransport_fn_eq (T : Setting M) {n : ℕ} (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (F : T.Fun (1 + n)) :
    Bounded.Fn.push T.hc G (twistTransport T a ha) F = FourierSection4.Bdd.twist T a ha F := by
  refine Setting.Fun.ext fun y => ?_
  let d : Fin 1 → VF M := fun i => y (Fin.castAdd n i)
  let x : Fin n → VF M := fun i => y (Fin.natAdd 1 i)
  have hy : Fin.append d x = y := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [d, x]
  rw [← hy]
  have e1 : Agr T.hc (Setting.Fun.value T (Bounded.Fn.push T.hc G (twistTransport T a ha) F) (Fin.append d x))
      (Setting.Fun.value T F ((twistTransport T a ha).pt (Fin.append d x))) :=
    Bounded.Fn.push_value T.hc G (twistTransport T a ha) F (Fin.append d x)
  rw [twistTransport_pt] at e1
  have e2 := twist_value a ha F d x
  exact Agr.eq (e1.trans e2.symm (fun c hc =>
    (twist_params a ha d x c hc).mono Set.subset_union_left))

end TwistTransport

/-! ### Part 5: `ballPintCode` and `twistBoxPintCode` -/

section PintCodes

def auxParamFibreVars (p m k l : ℕ) :
    (Fin p ⊕ Fin 0) ⊕ (Fin (m + k) ⊕ Fin l) → (Fin (p + m) ⊕ Fin 0) ⊕ (Fin k ⊕ Fin l) :=
  Sum.elim (Sum.elim (fun j => Sum.inl (Sum.inl (Fin.castAdd m j))) Fin.elim0)
    (Sum.elim (Fin.addCases (fun j => Sum.inl (Sum.inl (Fin.natAdd p j))) (fun j => Sum.inr (Sum.inl j)))
      (fun j => Sum.inr (Sum.inr j)))

def auxParamFibreCode {p m k : ℕ} (c : VFCode p 0 (m + k)) : VFCode (p + m) 0 k where
  m := c.m
  dom := c.dom.relabel (auxParamFibreVars p m k c.m)
  form := c.form.relabel (auxParamFibreVars p m k c.m)

private theorem append_assoc_finCongr {α : Type} {n k : ℕ} (d : α) (v : Fin (n + k) → α) :
    Fin.append ![d] v ∘ finCongr (Nat.add_assoc 1 n k) =
      Fin.append (Fin.append ![d] (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n) := by
  have hv : v = Fin.append (v ∘ Fin.castAdd k) (v ∘ Fin.natAdd n) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  conv_lhs => rw [hv]
  exact (Fin.append_assoc ![d] (v ∘ Fin.castAdd k) (v ∘ Fin.natAdd n)).symm

/-! #### Ball-restricted partial integral code -/

def ballPintVars (p n k l : ℕ) :
    (Fin p ⊕ Fin 0) ⊕ (Fin ((1 + n) + k) ⊕ Fin l) →
      (Fin ((p + 2) + n) ⊕ Fin 0) ⊕ (Fin (n + k) ⊕ Fin l) :=
  Sum.elim
    (Sum.elim (fun j => Sum.inl (Sum.inl (Fin.castAdd n (Fin.castAdd 2 j)))) Fin.elim0)
    (Sum.elim
      (Fin.addCases
        (Fin.addCases
          (fun _ => Sum.inl (Sum.inl (Fin.castAdd n (Fin.natAdd p 1))))
          (fun j => Sum.inr (Sum.inl (Fin.castAdd k j))))
        (fun j => Sum.inr (Sum.inl (Fin.natAdd n j))))
      (fun j => Sum.inr (Sum.inr j)))

def ballPintCode {p n k : ℕ} (c : VFCode p 0 ((1 + n) + k)) :
    VFCode ((p + 2) + n) 0 (n + k) where
  m := c.m
  dom := c.dom.relabel (ballPintVars p n k c.m) ⊓
    Formula.iInf fun i : Fin n =>
      ∼ (PtTerm.le
        (PtTerm.rv (PtTerm.vfSub
          (Term.var (Sum.inr (Sum.inl (Fin.castAdd k i))))
          (Term.var (Sum.inl (Sum.inl (Fin.natAdd (p + 2) i))))))
        (PtTerm.rv (Term.var (Sum.inl (Sum.inl (Fin.castAdd n (Fin.natAdd p 0)))))))
  form := c.form.relabel (ballPintVars p n k c.m)

theorem ballPintCode_isQF {p n k : ℕ} {c : VFCode p 0 ((1 + n) + k)} (hc : c.IsQF) :
    (ballPintCode c).IsQF :=
  ⟨(hc.1.relabel (Sum.inl ∘ _)).inf (isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF.not),
    fun j => (hc.2 j).relabel (Sum.inl ∘ Sum.map _ id)⟩

private theorem ballPintVars_assign {U : Type} {p n k l : ℕ}
    (z : Fin p → U) (r d : U) (a : Fin n → U) (v : Fin (n + k) → U) (t : Fin l → U) :
    Sum.elim (Sum.elim (Fin.append (Fin.append z ![r, d]) a) Fin.elim0) (Sum.elim v t) ∘
        ballPintVars p n k l =
      Sum.elim (Sum.elim z Fin.elim0)
        (Sum.elim (Fin.append (Fin.append ![d] (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n)) t) := by
  funext u
  rcases u with (j | j) | (j | j)
  · simp [ballPintVars, Fin.append_left]
  · exact j.elim0
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · refine Fin.addCases (fun q => ?_) (fun q => ?_) i
      · rw [Subsingleton.elim q 0]
        simp [ballPintVars, Fin.append_left, Fin.append_right]
      · simp [ballPintVars, Fin.append_left, Fin.append_right]
    · simp [ballPintVars, Fin.append_right]
  · rfl

theorem ballPintCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    {T : Setting M} {p n k : ℕ} (z : Fin p → VF M) (r d : VF M) (a : Fin n → VF M)
    (hr : r ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hrT : r.val ∈ (T.C.base : Set M))
    (X : DiamondCategory.VFObject (M := M) (T.C.base : Set M) ((1 + n) + k))
    (c : VFCode p 0 ((1 + n) + k))
    (C : GammaGroundContext M) (hC : Bounded.adjoinPt (T.C.base : Set M) ![d] ⊆ (C.real : Set M))
    (hcX : c.RealizesIn hc C.base ϖ (vfAssign z)
      (Corollary727.forgetMVF C hc (Bounded.extObj ((Bounded.subset_adjoinPt _ _).trans hC) X))) :
    (ballPintCode c).RealizesIn hc C.base ϖ (vfAssign (Fin.append (Fin.append z ![r, d]) a))
      (Corollary727.forgetMVF C hc (Bounded.extObj hC
        (Bounded.fibreObject
          (Bounded.permObj (finCongr (Nat.add_assoc 1 n k)) (restrictBallObj T a r hr ha hrT X))
          ![d]))) := by
  have hcast := fun v : Fin (n + k) → VF M => append_assoc_finCongr d v
  refine ⟨hcX.arity, ?_, ?_⟩
  · intro v t
    change ((Fin.append ![d] v ∘ finCongr (Nat.add_assoc 1 n k), fun j => t (Fin.cast hcX.arity j)) ∈
      X.carrier.carrier ∧
      ∀ i, Valued.v ((Fin.append ![d] v ∘ finCongr (Nat.add_assoc 1 n k)) (xCoordIdx i) - a i) < Valued.v r) ↔ _
    rw [hcast v]
    have hdom := hcX.dom (Fin.append (Fin.append ![d] (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n)) t
    change _ ↔ Holds ϖ ((c.dom.relabel _) ⊓ _) _
    rw [holds_and, AffineAux.holds_relabel]
    have hass : Sum.elim (vfAssign (Fin.append (Fin.append z ![r, d]) a))
        (Sum.elim (fun i => (v i).val) (fun j => (t j).val)) ∘ ballPintVars p n k c.m =
        Sum.elim (vfAssign z)
          (Sum.elim (fun i => (Fin.append (Fin.append ![d] (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n) i).val)
            (fun j => (t j).val)) := by
      have h := ballPintVars_assign (fun i => (z i).val) r.val d.val (fun i => (a i).val)
        (fun i => (v i).val) (fun j => (t j).val)
      have h1 : (fun i => (Fin.append (Fin.append z ![r, d]) a i).val) =
          Fin.append (Fin.append (fun i => (z i).val) ![r.val, d.val]) (fun i => (a i).val) := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · refine Fin.addCases (fun q => ?_) (fun q => ?_) j
          · simp [Fin.append_left]
          · fin_cases q <;> simp [Fin.append_left, Fin.append_right]
        · simp [Fin.append_right]
      have h2 : (fun i => (Fin.append (Fin.append ![d] (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n) i).val) =
          Fin.append (Fin.append ![d.val] ((fun i => (v i).val) ∘ Fin.castAdd k))
            ((fun i => (v i).val) ∘ Fin.natAdd n) := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · refine Fin.addCases (fun q => ?_) (fun q => ?_) j
          · rw [Subsingleton.elim q 0]; simp [Fin.append_left]
          · simp [Fin.append_left, Fin.append_right]
        · simp [Fin.append_right]
      change Sum.elim (Sum.elim (fun i => (Fin.append (Fin.append z ![r, d]) a i).val) Fin.elim0)
        (Sum.elim (fun i => (v i).val) (fun j => (t j).val)) ∘ ballPintVars p n k c.m =
        Sum.elim (Sum.elim (fun i => (z i).val) Fin.elim0)
          (Sum.elim (fun i => (Fin.append (Fin.append ![d] (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n) i).val)
            (fun j => (t j).val))
      rw [h1, h2]
      exact h
    rw [hass]
    refine and_congr hdom ?_
    simp only [xCoordIdx, Fin.append_left, Fin.append_right, Function.comp_apply,
      holds_iInf, holds_not, holds_le, ptValue_rv, ptValue_vfSub, ptValue_var,
      Sum.elim_inl, Sum.elim_inr, vfAssign]
    refine forall_congr' fun i => ?_
    have hsub : iVFAdd (v (Fin.castAdd k i)).val (iVFNeg (a i).val) =
        (v (Fin.castAdd k i) - a i).val := by rw [sub_eq_add_neg]; rfl
    rw [hsub]
    exact v_lt_iff_not_iLe _ r
  · rintro ⟨⟨v, t⟩, hw⟩
    have hw' : (Fin.append (Fin.append ![d] (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n), t) ∈
        X.carrier.carrier := by
      rw [← hcast v]; exact hw.1
    obtain ⟨γ, hγ, hform⟩ := hcX.form ⟨_, hw'⟩
    refine ⟨γ, fun j => ?_, ?_⟩
    · obtain ⟨u, hu, hγj⟩ := hγ j
      refine ⟨u, fun t' ht' => ?_, hγj⟩
      change Holds ϖ ((c.form.pres j).relabel (ballPintVars p n k c.m)).graph _ ↔ _
      rw [PresCode.relabel, AffineAux.holds_relabel]
      have hass : Sum.elim (Sum.elim (vfAssign (Fin.append (Fin.append z ![r, d]) a))
          (Sum.elim (fun i => (v i).val) (fun j => (t (Fin.cast hcX.arity.symm j)).val)))
          (fun _ : Fin 1 => t') ∘ Sum.map (ballPintVars p n k c.m) id =
          Sum.elim (Sum.elim (vfAssign z)
            (Sum.elim (fun i => (Fin.append (Fin.append ![d] (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n) i).val)
              (fun j => (t (Fin.cast hcX.arity.symm j)).val))) (fun _ : Fin 1 => t') := by
        funext q
        rcases q with q | q
        · have h := ballPintVars_assign (fun i => (z i).val) r.val d.val (fun i => (a i).val)
            (fun i => (v i).val) (fun j => (t (Fin.cast hcX.arity.symm j)).val)
          have h1 : (fun i => (Fin.append (Fin.append z ![r, d]) a i).val) =
              Fin.append (Fin.append (fun i => (z i).val) ![r.val, d.val]) (fun i => (a i).val) := by
            funext i
            refine Fin.addCases (fun m => ?_) (fun m => ?_) i
            · refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m
              · simp [Fin.append_left]
              · fin_cases m' <;> simp [Fin.append_left, Fin.append_right]
            · simp [Fin.append_right]
          have h2 : (fun i => (Fin.append (Fin.append ![d] (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n) i).val) =
              Fin.append (Fin.append ![d.val] ((fun i => (v i).val) ∘ Fin.castAdd k))
                ((fun i => (v i).val) ∘ Fin.natAdd n) := by
            funext i
            refine Fin.addCases (fun m => ?_) (fun m => ?_) i
            · refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m
              · rw [Subsingleton.elim m' 0]; simp [Fin.append_left]
              · simp [Fin.append_left, Fin.append_right]
            · simp [Fin.append_right]
          change (Sum.elim (Sum.elim (fun i => (Fin.append (Fin.append z ![r, d]) a i).val) Fin.elim0)
            (Sum.elim (fun i => (v i).val) (fun j => (t (Fin.cast hcX.arity.symm j)).val)) ∘
              ballPintVars p n k c.m) q =
            Sum.elim (Sum.elim (fun i => (z i).val) Fin.elim0)
              (Sum.elim (fun i => (Fin.append (Fin.append ![d] (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n) i).val)
                (fun j => (t (Fin.cast hcX.arity.symm j)).val)) q
          rw [h1, h2]
          exact congrFun h q
        · rfl
      exact (congrArg (Holds ϖ (c.form.pres j).graph) hass).to_iff.trans (hu t' ht')
    · have key : ∀ (q q' : (rawMixedSpace (M := M) ((1 + n) + k) X.labels).Carrier)
          (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier), q = q' →
          gammaMapValue X.form ⟨q, hq⟩ = gammaMapValue X.form ⟨q', hq'⟩ := by
        rintro q q' hq hq' rfl; rfl
      exact (key _ _ hw.1 hw' (Prod.ext (hcast v) rfl)).trans hform

theorem ballPintCode_volL {p n k : ℕ} (c : VFCode p 0 ((1 + n) + k)) (hc : c.IsQF)
    (L : PointedLocalField) (z : Fin p → L.carrier) {r : L.carrier} (hr : r ≠ 0)
    (d : L.carrier) (a : Fin n → L.carrier) :
    (ballPintCode c).volL L (Fin.append (Fin.append z ![r, d]) a) Fin.elim0 =
      ∫⁻ x in cube L.carrier a (ordZ L.carrier r),
        (auxParamFibreCode c).volL L (Fin.append z (Fin.append ![d] x)) Fin.elim0
          ∂(haarPi L.carrier n) := by
  let b := Fin.append (Fin.append z ![r, d]) a
  have hcb : (ballPintCode c).IsQF := ballPintCode_isQF hc
  have hcf : (auxParamFibreCode c).IsQF :=
    ⟨hc.1.relabel (Sum.inl ∘ _), fun j => (hc.2 j).relabel (Sum.inl ∘ Sum.map _ id)⟩
  have hdensity (t : Fin c.m → L.RV) (x : Fin n → L.carrier) (y : Fin k → L.carrier) :
      codeDensity (ballPintCode c) L b Fin.elim0 t (Fin.append x y) =
        (cube L.carrier a (ordZ L.carrier r)).indicator
          (fun x' => codeDensity (auxParamFibreCode c) L
            (Fin.append z (Fin.append ![d] x')) Fin.elim0 t y) x := by
    have hass : (ballPintCode c).assignL L b Fin.elim0 (Fin.append x y) t ∘
        ballPintVars p n k c.m =
        (auxParamFibreCode c).assignL L (Fin.append z (Fin.append ![d] x)) Fin.elim0 y t ∘
          auxParamFibreVars p (1 + n) k c.m := by
      funext u
      rcases u with (j | j) | (j | j)
      · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, ballPintVars,
          auxParamFibreVars, b, Fin.append_left]
      · exact j.elim0
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · refine Fin.addCases (fun q => ?_) (fun q => ?_) i
          · rw [Subsingleton.elim q 0]
            simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, ballPintVars,
              auxParamFibreVars, b, Fin.append_left, Fin.append_right]
          · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, ballPintVars,
              auxParamFibreVars, b, Fin.append_left, Fin.append_right]
        · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, ballPintVars,
            auxParamFibreVars, b, Fin.append_right]
      · rfl
    have hmem : Fin.append x y ∈ (ballPintCode c).fibreL L b Fin.elim0 t ↔
        y ∈ (auxParamFibreCode c).fibreL L (Fin.append z (Fin.append ![d] x)) Fin.elim0 t ∧
          x ∈ cube L.carrier a (ordZ L.carrier r) := by
      change Holds L.pt ((c.dom.relabel _) ⊓ _) _ ↔
        Holds L.pt (c.dom.relabel _) _ ∧ _
      rw [holds_and, AffineAux.holds_relabel, AffineAux.holds_relabel, hass]
      refine and_congr Iff.rfl ?_
      rw [cube_mem_iff_vL_lt L.carrier a hr x]
      simp only [holds_iInf, holds_not, holds_le, ptValue_rv, ptValue_vfSub, ptValue_var,
        VFCode.assignL, PointedLocalField.assign, mixedAssign, Sum.elim_inl, Sum.elim_inr,
        b, Fin.append_left, Fin.append_right, Matrix.cons_val_zero]
      refine forall_congr' fun i => ?_
      change ¬ iLe (iRv (iVFAdd (Sum.inl (x i) : L.K) (iVFNeg (Sum.inl (a i)))))
        (iRv (Sum.inl r)) ↔ _
      rw [ACVFQE.Models.ConcreteValued.vfNeg_eq, ACVFQE.Models.ConcreteValued.vfAdd_eq,
        ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvMap_eq,
        ACVFQE.Models.ConcreteValued.le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv, not_le,
        ← sub_eq_add_neg]
    have hform : (ballPintCode c).formL L b Fin.elim0 (Fin.append x y) t =
        (auxParamFibreCode c).formL L (Fin.append z (Fin.append ![d] x)) Fin.elim0 y t := by
      change (c.form.relabel _).valueL L _ = (c.form.relabel _).valueL L _
      rw [form_valueL_relabel, form_valueL_relabel, hass]
    by_cases hcube : x ∈ cube L.carrier a (ordZ L.carrier r)
    · rw [Set.indicator_of_mem hcube]
      by_cases hy : y ∈ (auxParamFibreCode c).fibreL L (Fin.append z (Fin.append ![d] x)) Fin.elim0 t
      · rw [codeDensity, codeDensity, Set.indicator_of_mem (hmem.mpr ⟨hy, hcube⟩),
          Set.indicator_of_mem hy, hform]
      · rw [codeDensity, codeDensity, Set.indicator_of_notMem (fun h => hy (hmem.mp h).1),
          Set.indicator_of_notMem hy]
    · rw [Set.indicator_of_notMem hcube, codeDensity,
        Set.indicator_of_notMem (fun h => hcube (hmem.mp h).2)]
  change (ballPintCode c).volL L b Fin.elim0 = _
  rw [volL_eq_tsum_lintegral _ hcb]
  let : Countable L.RV := countableRV L
  have hterm (t : Fin c.m → L.RV) :
      (∫⁻ v, codeDensity (ballPintCode c) L b Fin.elim0 t v ∂haarPi L.carrier (n + k)) =
        ∫⁻ x, (cube L.carrier a (ordZ L.carrier r)).indicator
          (fun x' => ∫⁻ y, codeDensity (auxParamFibreCode c) L
            (Fin.append z (Fin.append ![d] x')) Fin.elim0 t y ∂haarPi L.carrier k) x
          ∂haarPi L.carrier n := by
    rw [lintegral_append L (measurable_codeDensity (ballPintCode c) hcb L b Fin.elim0 t)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ cube L.carrier a (ordZ L.carrier r)
    · rw [Set.indicator_of_mem hx]
      refine lintegral_congr fun y => ?_
      rw [hdensity t x y, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      trans ∫⁻ _ : Fin k → L.carrier, (0 : ℝ≥0∞) ∂haarPi L.carrier k
      · refine lintegral_congr fun y => ?_
        rw [hdensity t x y, Set.indicator_of_notMem hx]
      · simp
  simp_rw [hterm]
  have hm (t : Fin c.m → L.RV) :
      Measurable (fun x : Fin n → L.carrier =>
        (cube L.carrier a (ordZ L.carrier r)).indicator
          (fun x' => ∫⁻ y, codeDensity (auxParamFibreCode c) L
            (Fin.append z (Fin.append ![d] x')) Fin.elim0 t y ∂haarPi L.carrier k) x) := by
    have heq : (fun x : Fin n → L.carrier =>
        (cube L.carrier a (ordZ L.carrier r)).indicator
          (fun x' => ∫⁻ y, codeDensity (auxParamFibreCode c) L
            (Fin.append z (Fin.append ![d] x')) Fin.elim0 t y ∂haarPi L.carrier k) x) =
        fun x => ∫⁻ y, codeDensity (ballPintCode c) L b Fin.elim0 t (Fin.append x y)
          ∂haarPi L.carrier k := by
      funext x
      by_cases hx : x ∈ cube L.carrier a (ordZ L.carrier r)
      · rw [Set.indicator_of_mem hx]
        exact lintegral_congr fun y => by rw [hdensity t x y, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        symm
        trans ∫⁻ _ : Fin k → L.carrier, (0 : ℝ≥0∞) ∂haarPi L.carrier k
        · exact lintegral_congr fun y => by rw [hdensity t x y, Set.indicator_of_notMem hx]
        · simp
    rw [heq]
    exact measurable_lintegral_append L
      (measurable_codeDensity (ballPintCode c) hcb L b Fin.elim0 t)
  change ∑' (t : Fin c.m → L.RV), _ = _
  rw [← lintegral_tsum fun t => (hm t).aemeasurable]
  rw [← lintegral_indicator (measurableSet_cube L.carrier a (ordZ L.carrier r))]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ cube L.carrier a (ordZ L.carrier r)
  · simp only [Set.indicator_of_mem hx]
    exact (volL_eq_tsum_lintegral _ hcf L (Fin.append z (Fin.append ![d] x)) Fin.elim0).symm
  · simp only [Set.indicator_of_notMem hx, tsum_zero]

theorem ballPintCode_integrable {p n k : ℕ} (c : VFCode p 0 ((1 + n) + k)) (hc : c.IsQF)
    (L : PointedLocalField) (z : Fin p → L.carrier) {r : L.carrier} (hr : r ≠ 0)
    (d : L.carrier) (a : Fin n → L.carrier)
    (hfin : (ballPintCode c).volL L (Fin.append (Fin.append z ![r, d]) a) Fin.elim0 < ⊤)
    (hf : ∀ x ∈ cube L.carrier a (ordZ L.carrier r),
      (auxParamFibreCode c).volL L (Fin.append z (Fin.append ![d] x)) Fin.elim0 < ⊤) :
    IntegrableOn
      (fun x : Fin n → L.carrier =>
        qInvSqrt L.carrier ^ k *
          ((auxParamFibreCode c).volL L (Fin.append z (Fin.append ![d] x)) Fin.elim0).toReal)
      (cube L.carrier a (ordZ L.carrier r)) (dxMeasure L.carrier n) ∧
    (∫ x in cube L.carrier a (ordZ L.carrier r),
        qInvSqrt L.carrier ^ k *
          ((auxParamFibreCode c).volL L (Fin.append z (Fin.append ![d] x)) Fin.elim0).toReal
        ∂(dxMeasure L.carrier n)) =
      qInvSqrt L.carrier ^ (n + k) *
        ((ballPintCode c).volL L (Fin.append (Fin.append z ![r, d]) a) Fin.elim0).toReal := by
  let U := cube L.carrier a (ordZ L.carrier r)
  let g : (Fin n → L.carrier) → ℝ≥0∞ :=
    U.indicator fun x => (auxParamFibreCode c).volL L (Fin.append z (Fin.append ![d] x)) Fin.elim0
  let b := Fin.append (Fin.append z ![r, d]) a
  have hcb : (ballPintCode c).IsQF := ballPintCode_isQF hc
  have hcf : (auxParamFibreCode c).IsQF :=
    ⟨hc.1.relabel (Sum.inl ∘ _), fun j => (hc.2 j).relabel (Sum.inl ∘ Sum.map _ id)⟩
  have hmeas_g : Measurable g := by
    let : Countable L.RV := countableRV L
    have heq : g = fun x => ∑' t : Fin c.m → L.RV,
        ∫⁻ y, codeDensity (ballPintCode c) L b Fin.elim0 t (Fin.append x y)
          ∂haarPi L.carrier k := by
      funext x
      by_cases hx : x ∈ U
      · simp only [g, Set.indicator_of_mem hx]
        rw [volL_eq_tsum_lintegral _ hcf]
        refine tsum_congr fun t => lintegral_congr fun y => ?_
        have hass : (ballPintCode c).assignL L b Fin.elim0 (Fin.append x y) t ∘
            ballPintVars p n k c.m =
            (auxParamFibreCode c).assignL L (Fin.append z (Fin.append ![d] x)) Fin.elim0 y t ∘
              auxParamFibreVars p (1 + n) k c.m := by
          funext u
          rcases u with (j | j) | (j | j)
          · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, ballPintVars,
              auxParamFibreVars, b, Fin.append_left]
          · exact j.elim0
          · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
            · refine Fin.addCases (fun q => ?_) (fun q => ?_) i
              · rw [Subsingleton.elim q 0]
                simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, ballPintVars,
                  auxParamFibreVars, b, Fin.append_left, Fin.append_right]
              · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, ballPintVars,
                  auxParamFibreVars, b, Fin.append_left, Fin.append_right]
            · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, ballPintVars,
                auxParamFibreVars, b, Fin.append_right]
          · rfl
        have hmem : Fin.append x y ∈ (ballPintCode c).fibreL L b Fin.elim0 t ↔
            y ∈ (auxParamFibreCode c).fibreL L (Fin.append z (Fin.append ![d] x)) Fin.elim0 t := by
          change Holds L.pt ((c.dom.relabel _) ⊓ _) _ ↔ Holds L.pt (c.dom.relabel _) _
          rw [holds_and, AffineAux.holds_relabel, AffineAux.holds_relabel, hass]
          refine and_iff_left ?_
          have hxlt := (cube_mem_iff_vL_lt L.carrier a hr x).mp hx
          simp only [holds_iInf, holds_not, holds_le, ptValue_rv, ptValue_vfSub, ptValue_var,
            VFCode.assignL, PointedLocalField.assign, mixedAssign, Sum.elim_inl, Sum.elim_inr,
            b, Fin.append_left, Fin.append_right, Matrix.cons_val_zero]
          intro i
          change ¬ iLe (iRv (iVFAdd (Sum.inl (x i) : L.K) (iVFNeg (Sum.inl (a i)))))
            (iRv (Sum.inl r))
          rw [ACVFQE.Models.ConcreteValued.vfNeg_eq, ACVFQE.Models.ConcreteValued.vfAdd_eq,
            ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvMap_eq,
            ACVFQE.Models.ConcreteValued.le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv, not_le,
            ← sub_eq_add_neg]
          exact hxlt i
        have hform : (ballPintCode c).formL L b Fin.elim0 (Fin.append x y) t =
            (auxParamFibreCode c).formL L (Fin.append z (Fin.append ![d] x)) Fin.elim0 y t := by
          change (c.form.relabel _).valueL L _ = (c.form.relabel _).valueL L _
          rw [form_valueL_relabel, form_valueL_relabel, hass]
        by_cases hy : y ∈ (auxParamFibreCode c).fibreL L (Fin.append z (Fin.append ![d] x)) Fin.elim0 t
        · rw [codeDensity, codeDensity, Set.indicator_of_mem (hmem.mpr hy),
            Set.indicator_of_mem hy, hform]
        · rw [codeDensity, codeDensity, Set.indicator_of_notMem (mt hmem.mp hy),
            Set.indicator_of_notMem hy]
      · simp only [g, Set.indicator_of_notMem hx]
        symm
        trans ∑' _ : Fin c.m → L.RV, (0 : ℝ≥0∞)
        · refine tsum_congr fun t => ?_
          trans ∫⁻ _ : Fin k → L.carrier, (0 : ℝ≥0∞) ∂haarPi L.carrier k
          · refine lintegral_congr fun y => ?_
            rw [codeDensity, Set.indicator_of_notMem]
            intro hmem
            apply hx
            rw [cube_mem_iff_vL_lt L.carrier a hr x]
            have h2 := (holds_and _ _ _).mp hmem |>.2
            simp only [holds_iInf, holds_not, holds_le, ptValue_rv, ptValue_vfSub, ptValue_var,
              VFCode.assignL, PointedLocalField.assign, mixedAssign, Sum.elim_inl, Sum.elim_inr,
              b, Fin.append_left, Fin.append_right, Matrix.cons_val_zero] at h2
            intro i
            have hi := h2 i
            change ¬ iLe (iRv (iVFAdd (Sum.inl (x i) : L.K) (iVFNeg (Sum.inl (a i)))))
              (iRv (Sum.inl r)) at hi
            rwa [ACVFQE.Models.ConcreteValued.vfNeg_eq, ACVFQE.Models.ConcreteValued.vfAdd_eq,
              ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvMap_eq,
              ACVFQE.Models.ConcreteValued.le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv, not_le,
              ← sub_eq_add_neg] at hi
          · simp
        · simp
    rw [heq]
    exact Measurable.tsum fun t =>
      measurable_lintegral_append L
        (measurable_codeDensity (ballPintCode c) hcb L b Fin.elim0 t)
  have hlt : ∀ x, g x < ⊤ := fun x => by
    by_cases hx : x ∈ U
    · simp only [g, Set.indicator_of_mem hx]; exact hf x hx
    · simp [g, Set.indicator_of_notMem hx]
  have hvol_eq : (∫⁻ x, g x ∂haarPi L.carrier n) = (ballPintCode c).volL L b Fin.elim0 := by
    rw [ballPintCode_volL c hc L z hr d a, ← lintegral_indicator (measurableSet_cube L.carrier a _)]
  have hint := FnIntegral.integrate_fibreVolume L (k := k) g hmeas_g hlt (hvol_eq.symm ▸ hfin)
  have hfun : (fun x : Fin n → L.carrier => qInvSqrt L.carrier ^ k * (g x).toReal) =
      U.indicator (fun x => qInvSqrt L.carrier ^ k *
        ((auxParamFibreCode c).volL L (Fin.append z (Fin.append ![d] x)) Fin.elim0).toReal) := by
    funext x
    by_cases hx : x ∈ U <;> simp [g, hx]
  rw [hfun, integrable_indicator_iff (measurableSet_cube L.carrier a _),
    integral_indicator (measurableSet_cube L.carrier a _), hvol_eq] at hint
  exact hint

/-! #### Sheared box-restricted partial integral code -/

def twistBoxSubst (p n k l : ℕ) :
    (Fin p ⊕ Fin 0) ⊕ (Fin ((1 + n) + k) ⊕ Fin l) →
      LRVpt.Term ((Fin ((p + 2) + n) ⊕ Fin 0) ⊕ (Fin (n + k) ⊕ Fin l)) :=
  Sum.elim
    (Sum.elim (fun j => Term.var (Sum.inl (Sum.inl (Fin.castAdd n (Fin.castAdd 2 j))))) Fin.elim0)
    (Sum.elim
      (Fin.addCases
        (Fin.addCases
          (fun _ => vfSubDotT
            (Term.var (Sum.inl (Sum.inl (Fin.castAdd n (Fin.natAdd p 1)))))
            (fun i : Fin n => Term.var (Sum.inl (Sum.inl (Fin.natAdd (p + 2) i))))
            (fun i : Fin n => Term.var (Sum.inr (Sum.inl (Fin.castAdd k i)))))
          (fun j => Term.var (Sum.inr (Sum.inl (Fin.castAdd k j)))))
        (fun j => Term.var (Sum.inr (Sum.inl (Fin.natAdd n j)))))
      (fun j => Term.var (Sum.inr (Sum.inr j))))

def twistBoxPintCode {p n k : ℕ} (c : VFCode p 0 ((1 + n) + k)) :
    VFCode ((p + 2) + n) 0 (n + k) where
  m := c.m
  dom := c.dom.subst (twistBoxSubst p n k c.m) ⊓
    Formula.iInf fun i : Fin n =>
      PtTerm.le
        (PtTerm.rv (Term.var (Sum.inl (Sum.inl (Fin.castAdd n (Fin.natAdd p 0))))))
        (PtTerm.rv (Term.var (Sum.inr (Sum.inl (Fin.castAdd k i)))))
  form := formCodeSubst (twistBoxSubst p n k c.m) c.form

theorem twistBoxPintCode_isQF {p n k : ℕ} {c : VFCode p 0 ((1 + n) + k)} (hc : c.IsQF) :
    (twistBoxPintCode c).IsQF :=
  ⟨(subst_isQF hc.1 _).inf (isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF),
    formCodeSubst_isQF hc.2 _⟩

private theorem twistBoxSubst_realize {K U : Type} [CommRing K] [LRV.Structure U]
    (pack : K → U)
    (hzero : Structure.funMap (L := LRV) (M := U) Fn.vfZero Fin.elim0 = pack 0)
    (hadd : ∀ x₁ x₂ : K, iVFAdd (pack x₁) (pack x₂) = pack (x₁ + x₂))
    (hmul : ∀ x₁ x₂ : K, iVFMul (pack x₁) (pack x₂) = pack (x₁ * x₂))
    (hneg : ∀ x : K, iVFNeg (pack x) = pack (-x))
    (pt : U) {p n k l : ℕ} (z : Fin p → K) (E d : K) (a : Fin n → K) (w : Fin (n + k) → K)
    (t : Fin l → U) :
    let g : (Fin ((p + 2) + n) ⊕ Fin 0) ⊕ (Fin (n + k) ⊕ Fin l) → U :=
      Sum.elim (Sum.elim (fun i => pack (Fin.append (Fin.append z ![E, d]) a i)) Fin.elim0)
        (Sum.elim (fun i => pack (w i)) t)
    (fun u => (twistBoxSubst p n k l u).realize (M := Pointed U pt) g) =
      Sum.elim (Sum.elim (fun i => pack (z i)) Fin.elim0)
        (Sum.elim (fun i => pack (Fin.append (Fin.append ![d - ∑ j, a j * w (Fin.castAdd k j)]
          (w ∘ Fin.castAdd k)) (w ∘ Fin.natAdd n) i)) t) := by
  intro g
  funext u
  rcases u with (j | j) | (j | j)
  · simp [twistBoxSubst, g, Fin.append_left]
  · exact j.elim0
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · refine Fin.addCases (fun q => ?_) (fun q => ?_) i
      · rw [Subsingleton.elim q 0]
        simp only [twistBoxSubst, Sum.elim_inr, Sum.elim_inl, Fin.addCases_left,
          Fin.append_left, Matrix.cons_val_zero]
        exact realize_vfSubDotT pack pt g hzero hadd hmul hneg _ _ _ d a (w ∘ Fin.castAdd k)
          (by simp [g, Fin.append_left, Fin.append_right])
          (fun m => by simp [g, Fin.append_right])
          (fun m => by simp [g])
      · simp [twistBoxSubst, g, Fin.append_left, Fin.append_right]
    · simp [twistBoxSubst, g, Fin.append_right]
  · rfl

theorem twistBoxPintCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    {T : Setting M} {p n k : ℕ} (z : Fin p → VF M) (E d : VF M) (a : Fin n → VF M)
    (hE : E ≠ 0) (hET : E.val ∈ (T.C.base : Set M)) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (X : DiamondCategory.VFObject (M := M) (T.C.base : Set M) ((1 + n) + k))
    (c : VFCode p 0 ((1 + n) + k))
    (C : GammaGroundContext M) (hC : Bounded.adjoinPt (T.C.base : Set M) ![d] ⊆ (C.real : Set M))
    (hcX : c.RealizesIn hc C.base ϖ (vfAssign z)
      (Corollary727.forgetMVF C hc (Bounded.extObj ((Bounded.subset_adjoinPt _ _).trans hC) X))) :
    (twistBoxPintCode c).RealizesIn hc C.base ϖ (vfAssign (Fin.append (Fin.append z ![E, d]) a))
      (Corollary727.forgetMVF C hc (Bounded.extObj hC
        (Bounded.fibreObject
          (Bounded.permObj (finCongr (Nat.add_assoc 1 n k))
            ((twistTransport T a ha).push k (restrictBoxObj T E hE hET X)))
          ![d]))) := by
  let τ := twistTransport T a ha
  let Xr := restrictBoxObj T E hE hET X
  let Xt := τ.push k Xr
  have hlab : Xt.labels = X.labels := twistTransport_push_labels T a ha Xr
  have harity : Xt.labels = c.m := hlab.trans hcX.arity
  have hcast := fun v : Fin (n + k) → VF M => append_assoc_finCongr d v
  let FM := ambientField (K := M)
  have hfib_mem (v : Fin (n + k) → VF M) (t : Fin Xt.labels → RVInfinity M) :
      (Fin.append ![d] v ∘ finCongr (Nat.add_assoc 1 n k), t) ∈ Xt.carrier.carrier ↔
        (Fin.append (Fin.append ![d - ∑ j, a j * v (Fin.castAdd k j)] (v ∘ Fin.castAdd k))
          (v ∘ Fin.natAdd n), t ∘ Fin.cast hlab.symm) ∈ X.carrier.carrier ∧
          InBox E (v ∘ Fin.castAdd k) := by
    rw [hcast v]
    have hcar := Bounded.obj_eq_carrier (τ.fibre k Xr (Fin.append ![d] (v ∘ Fin.castAdd k)))
      (v ∘ Fin.natAdd n, t)
    change (Fin.append (Fin.append ![d] (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n), t) ∈
        Xt.carrier.carrier ↔ _ at hcar
    rw [hcar]
    have hpt : τ.pt (Fin.append ![d] (v ∘ Fin.castAdd k)) =
        Fin.append ![d - ∑ j, a j * v (Fin.castAdd k j)] (v ∘ Fin.castAdd k) := by
      rw [twistTransport_pt T a ha ![d] (v ∘ Fin.castAdd k)]
      congr 1; funext j; rw [Subsingleton.elim j 0]; rfl
    change (Fin.append (τ.pt (Fin.append ![d] (v ∘ Fin.castAdd k))) (v ∘ Fin.natAdd n),
        t ∘ Fin.cast hlab.symm) ∈ Xr.carrier.carrier ↔ _
    rw [hpt]
    change ((_, _) ∈ X.carrier.carrier ∧
      ∀ i, Valued.v (Fin.append (Fin.append ![d - ∑ j, a j * v (Fin.castAdd k j)] (v ∘ Fin.castAdd k))
        (v ∘ Fin.natAdd n) (xCoordIdx i)) ≤ Valued.v E) ↔ _
    simp only [xCoordIdx, Fin.append_left, Fin.append_right, InBox, Function.comp_apply]
  refine ⟨harity, ?_, ?_⟩
  · intro v t
    change (Fin.append ![d] v ∘ finCongr (Nat.add_assoc 1 n k), fun j => t (Fin.cast harity j)) ∈
        Xt.carrier.carrier ↔ _
    rw [hfib_mem v (fun j => t (Fin.cast harity j))]
    change _ ↔ Holds ϖ ((c.dom.subst _) ⊓ _) _
    rw [holds_and, holds_subst]
    have hsub := twistBoxSubst_realize FM.pack FM.zero.symm
      (fun x y => (FM.add x y).symm) (fun x y => (FM.mul x y).symm) (fun x => (FM.neg x).symm)
      ϖ z E d a v (fun j => (t j).val)
    have hcast_eq : (fun j => t (Fin.cast harity j)) ∘ Fin.cast hlab.symm =
        fun j => t (Fin.cast hcX.arity j) := by
      funext j; simp [Function.comp_apply]
    rw [hcast_eq]
    have hdom := hcX.dom (Fin.append (Fin.append ![d - ∑ j, a j * v (Fin.castAdd k j)]
      (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n)) t
    rw [show (fun u => (twistBoxSubst p n k c.m u).realize (M := Pointed M ϖ)
        (Sum.elim (vfAssign (Fin.append (Fin.append z ![E, d]) a))
          (Sum.elim (fun i => (v i).val) (fun j => (t j).val)))) =
        Sum.elim (vfAssign z)
          (Sum.elim (fun i => (Fin.append (Fin.append ![d - ∑ j, a j * v (Fin.castAdd k j)]
            (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n) i).val) (fun j => (t j).val)) from hsub]
    refine and_congr hdom ?_
    simp only [InBox, Function.comp_apply, holds_iInf, holds_le, ptValue_rv, ptValue_var,
      Sum.elim_inl, Sum.elim_inr, vfAssign, Fin.append_left, Fin.append_right,
      Matrix.cons_val_zero]
    refine forall_congr' fun i => (modelValued_compatible (v (Fin.castAdd k i)) E).symm
  · rintro ⟨⟨v, t⟩, hw⟩
    have hw_m := (hfib_mem v t).mp hw
    have hwX : (Fin.append (Fin.append ![d - ∑ j, a j * v (Fin.castAdd k j)] (v ∘ Fin.castAdd k))
        (v ∘ Fin.natAdd n), t ∘ Fin.cast hlab.symm) ∈ X.carrier.carrier := hw_m.1
    obtain ⟨γ, hγ, hform⟩ := hcX.form ⟨_, hwX⟩
    refine ⟨γ, fun j => ?_, ?_⟩
    · obtain ⟨u, hu, hγj⟩ := hγ j
      refine ⟨u, fun t' ht' => ?_, hγj⟩
      change Holds ϖ (presCodeSubst (twistBoxSubst p n k c.m) (c.form.pres j)).graph
        (Sum.elim (Sum.elim (vfAssign (Fin.append (Fin.append z ![E, d]) a))
          (Sum.elim (fun i => (v i).val) (fun j => (t (Fin.cast harity.symm j)).val)))
          (fun _ => t')) ↔ _
      rw [holds_presCodeSubst]
      have hsub := twistBoxSubst_realize FM.pack FM.zero.symm
        (fun x y => (FM.add x y).symm) (fun x y => (FM.mul x y).symm) (fun x => (FM.neg x).symm)
        ϖ z E d a v (fun j => (t (Fin.cast harity.symm j)).val)
      rw [show (fun i => (twistBoxSubst p n k c.m i).realize (M := Pointed M ϖ)
          (Sum.elim (vfAssign (Fin.append (Fin.append z ![E, d]) a))
            (Sum.elim (fun i => (v i).val) (fun j => (t (Fin.cast harity.symm j)).val)))) =
          Sum.elim (vfAssign z)
            (Sum.elim (fun i => (Fin.append (Fin.append ![d - ∑ j, a j * v (Fin.castAdd k j)]
              (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n) i).val)
              (fun j => ((t ∘ Fin.cast hlab.symm) (Fin.cast hcX.arity.symm j)).val)) from by
        refine hsub.trans ?_
        congr 2 ]
      exact hu t' ht'
    · have hpt : τ.pt (Fin.append ![d] (v ∘ Fin.castAdd k)) =
          Fin.append ![d - ∑ j, a j * v (Fin.castAdd k j)] (v ∘ Fin.castAdd k) := by
        rw [twistTransport_pt T a ha ![d] (v ∘ Fin.castAdd k)]
        congr 1; funext j; rw [Subsingleton.elim j 0]; rfl
      have hXr_mem : (Fin.append (τ.pt (Fin.append ![d] (v ∘ Fin.castAdd k))) (v ∘ Fin.natAdd n),
          t ∘ Fin.cast hlab.symm) ∈ Xr.carrier.carrier := by
        rw [hpt]
        exact ⟨hwX, by
          intro i
          simp only [xCoordIdx, Fin.append_left, Fin.append_right]
          exact hw_m.2 i⟩
      have hw' : (Fin.append (Fin.append ![d] (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n), t) ∈
          Xt.carrier.carrier := by
        rw [← hcast v]; exact hw
      have hf := Bounded.obj_eq_form (τ.fibre k Xr (Fin.append ![d] (v ∘ Fin.castAdd k)))
        (v ∘ Fin.natAdd n, t) hw' hXr_mem
      have key1 : ∀ (q q' : (rawMixedSpace (M := M) ((1 + n) + k) Xt.labels).Carrier)
          (hq : q ∈ Xt.carrier.carrier) (hq' : q' ∈ Xt.carrier.carrier), q = q' →
          gammaMapValue Xt.form ⟨q, hq⟩ = gammaMapValue Xt.form ⟨q', hq'⟩ := by
        rintro q q' hq hq' rfl; rfl
      have key2 : ∀ (q q' : (rawMixedSpace (M := M) ((1 + n) + k) X.labels).Carrier)
          (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier), q = q' →
          gammaMapValue X.form ⟨q, hq⟩ = gammaMapValue X.form ⟨q', hq'⟩ := by
        rintro q q' hq hq' rfl; rfl
      refine (key1 (Fin.append ![d] v ∘ finCongr (Nat.add_assoc 1 n k), t)
        (Fin.append (Fin.append ![d] (v ∘ Fin.castAdd k)) (v ∘ Fin.natAdd n), t)
        hw hw' (Prod.ext (hcast v) rfl)).trans ?_
      refine hf.trans ?_
      exact (key2 _ _ hXr_mem.1 hwX (Prod.ext (congrArg (fun u => Fin.append u (v ∘ Fin.natAdd n)) hpt) rfl)).trans hform

theorem twistBoxPintCode_volL {p n k : ℕ} (c : VFCode p 0 ((1 + n) + k)) (hc : c.IsQF)
    (L : PointedLocalField) (z : Fin p → L.carrier) {E : L.carrier} (hE : E ≠ 0)
    (d : L.carrier) (a : Fin n → L.carrier) :
    (twistBoxPintCode c).volL L (Fin.append (Fin.append z ![E, d]) a) Fin.elim0 =
      ∫⁻ x in {x : Fin n → L.carrier | ∀ i, vL L.carrier (x i) ≤ vL L.carrier E},
        (auxParamFibreCode c).volL L (Fin.append z (Fin.append ![d - dot L.carrier a x] x)) Fin.elim0
          ∂(haarPi L.carrier n) := by
  let b := Fin.append (Fin.append z ![E, d]) a
  let U : Set (Fin n → L.carrier) := {x | ∀ i, vL L.carrier (x i) ≤ vL L.carrier E}
  have hU_meas : MeasurableSet U := by
    dsimp only [U]
    rw [← cube_zero_sub_one_eq_box L.carrier hE]
    exact measurableSet_cube L.carrier 0 (ordZ L.carrier E - 1)
  have hct : (twistBoxPintCode c).IsQF := twistBoxPintCode_isQF hc
  have hcf : (auxParamFibreCode c).IsQF :=
    ⟨hc.1.relabel (Sum.inl ∘ _), fun j => (hc.2 j).relabel (Sum.inl ∘ Sum.map _ id)⟩
  let FL := SpecialTransformations.Section6.ConcreteValued.fieldInterpretation (vL L.carrier)
  have hsub_assign (t : Fin c.m → L.RV) (x : Fin n → L.carrier) (y : Fin k → L.carrier) :
      (fun u => (twistBoxSubst p n k c.m u).realize (M := Pointed L.K L.pt)
        ((twistBoxPintCode c).assignL L b Fin.elim0 (Fin.append x y) t)) =
      (auxParamFibreCode c).assignL L (Fin.append z (Fin.append ![d - dot L.carrier a x] x)) Fin.elim0 y t ∘
        auxParamFibreVars p (1 + n) k c.m := by
    have hassign_eq :
        (twistBoxPintCode c).assignL L b Fin.elim0 (Fin.append x y) t =
          Sum.elim (Sum.elim (fun i => FL.pack (Fin.append (Fin.append z ![E, d]) a i)) Fin.elim0)
            (Sum.elim (fun i => FL.pack (Fin.append x y i)) (fun j => Sum.inr (t j))) := by
      funext w
      rcases w with (i | i) | (i | i)
      · rfl
      · exact i.elim0
      · rfl
      · rfl
    rw [hassign_eq]
    have h1 := twistBoxSubst_realize FL.pack FL.zero.symm
      (fun x₁ x₂ => (FL.add x₁ x₂).symm) (fun x₁ x₂ => (FL.mul x₁ x₂).symm)
      (fun x₁ => (FL.neg x₁).symm) L.pt z E d a (Fin.append x y) (fun j => Sum.inr (t j))
    have hdot : (∑ j : Fin n, a j * Fin.append x y (Fin.castAdd k j)) = dot L.carrier a x := by
      unfold dot
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.append_left]
    have he2 : (Fin.append x y ∘ Fin.castAdd k) = x := funext (Fin.append_left x y)
    have he3 : (Fin.append x y ∘ Fin.natAdd n) = y := funext (Fin.append_right x y)
    refine h1.trans ?_
    rw [hdot, he2, he3]
    funext u
    rcases u with (j | j) | (j | j)
    · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, auxParamFibreVars, FL,
        Fin.append_left]; rfl
    · exact j.elim0
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · refine Fin.addCases (fun q => ?_) (fun q => ?_) i
        · rw [Subsingleton.elim q 0]
          simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, auxParamFibreVars, FL,
            Fin.append_left, Fin.append_right]; rfl
        · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, auxParamFibreVars, FL,
            Fin.append_left, Fin.append_right]; rfl
      · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, auxParamFibreVars, FL,
          Fin.append_right]; rfl
    · rfl
  have hdensity (t : Fin c.m → L.RV) (x : Fin n → L.carrier) (y : Fin k → L.carrier) :
      codeDensity (twistBoxPintCode c) L b Fin.elim0 t (Fin.append x y) =
        U.indicator
          (fun x' => codeDensity (auxParamFibreCode c) L
            (Fin.append z (Fin.append ![d - dot L.carrier a x'] x')) Fin.elim0 t y) x := by
    have hmem : Fin.append x y ∈ (twistBoxPintCode c).fibreL L b Fin.elim0 t ↔
        y ∈ (auxParamFibreCode c).fibreL L (Fin.append z (Fin.append ![d - dot L.carrier a x] x)) Fin.elim0 t ∧
          x ∈ U := by
      change Holds L.pt ((c.dom.subst _) ⊓ _) _ ↔ Holds L.pt (c.dom.relabel _) _ ∧ _
      rw [holds_and, holds_subst, AffineAux.holds_relabel, hsub_assign t x y]
      refine and_congr Iff.rfl ?_
      simp only [U, Set.mem_ofPred_eq, holds_iInf, holds_le, ptValue_rv, ptValue_var,
        VFCode.assignL, PointedLocalField.assign, mixedAssign, Sum.elim_inl, Sum.elim_inr,
        b, Fin.append_left, Fin.append_right, Matrix.cons_val_zero]
      refine forall_congr' fun i => ?_
      change iLe (iRv (Sum.inl E : L.K)) (iRv (Sum.inl (x i))) ↔ _
      rw [ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvMap_eq,
        ACVFQE.Models.ConcreteValued.le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv]
    have hform : (twistBoxPintCode c).formL L b Fin.elim0 (Fin.append x y) t =
        (auxParamFibreCode c).formL L (Fin.append z (Fin.append ![d - dot L.carrier a x] x)) Fin.elim0 y t := by
      change (formCodeSubst _ c.form).valueL L _ = (c.form.relabel _).valueL L _
      rw [formCodeSubst_valueL, form_valueL_relabel, hsub_assign t x y]
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      by_cases hy : y ∈ (auxParamFibreCode c).fibreL L
          (Fin.append z (Fin.append ![d - dot L.carrier a x] x)) Fin.elim0 t
      · rw [codeDensity, codeDensity, Set.indicator_of_mem (hmem.mpr ⟨hy, hx⟩),
          Set.indicator_of_mem hy, hform]
      · rw [codeDensity, codeDensity, Set.indicator_of_notMem (fun h => hy (hmem.mp h).1),
          Set.indicator_of_notMem hy]
    · rw [Set.indicator_of_notMem hx, codeDensity,
        Set.indicator_of_notMem (fun h => hx (hmem.mp h).2)]
  change (twistBoxPintCode c).volL L b Fin.elim0 = _
  rw [volL_eq_tsum_lintegral _ hct]
  let : Countable L.RV := countableRV L
  have hterm (t : Fin c.m → L.RV) :
      (∫⁻ v, codeDensity (twistBoxPintCode c) L b Fin.elim0 t v ∂haarPi L.carrier (n + k)) =
        ∫⁻ x, U.indicator
          (fun x' => ∫⁻ y, codeDensity (auxParamFibreCode c) L
            (Fin.append z (Fin.append ![d - dot L.carrier a x'] x')) Fin.elim0 t y ∂haarPi L.carrier k) x
          ∂haarPi L.carrier n := by
    rw [lintegral_append L (measurable_codeDensity (twistBoxPintCode c) hct L b Fin.elim0 t)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      exact lintegral_congr fun y => by rw [hdensity t x y, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      trans ∫⁻ _ : Fin k → L.carrier, (0 : ℝ≥0∞) ∂haarPi L.carrier k
      · exact lintegral_congr fun y => by rw [hdensity t x y, Set.indicator_of_notMem hx]
      · simp
  simp_rw [hterm]
  have hm (t : Fin c.m → L.RV) :
      Measurable (fun x : Fin n → L.carrier =>
        U.indicator
          (fun x' => ∫⁻ y, codeDensity (auxParamFibreCode c) L
            (Fin.append z (Fin.append ![d - dot L.carrier a x'] x')) Fin.elim0 t y ∂haarPi L.carrier k) x) := by
    have heq : (fun x : Fin n → L.carrier =>
        U.indicator
          (fun x' => ∫⁻ y, codeDensity (auxParamFibreCode c) L
            (Fin.append z (Fin.append ![d - dot L.carrier a x'] x')) Fin.elim0 t y ∂haarPi L.carrier k) x) =
        fun x => ∫⁻ y, codeDensity (twistBoxPintCode c) L b Fin.elim0 t (Fin.append x y)
          ∂haarPi L.carrier k := by
      funext x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        exact lintegral_congr fun y => by rw [hdensity t x y, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        symm
        trans ∫⁻ _ : Fin k → L.carrier, (0 : ℝ≥0∞) ∂haarPi L.carrier k
        · exact lintegral_congr fun y => by rw [hdensity t x y, Set.indicator_of_notMem hx]
        · simp
    rw [heq]
    exact measurable_lintegral_append L
      (measurable_codeDensity (twistBoxPintCode c) hct L b Fin.elim0 t)
  change ∑' (t : Fin c.m → L.RV), _ = _
  rw [← lintegral_tsum fun t => (hm t).aemeasurable, ← lintegral_indicator hU_meas]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ U
  · simp only [Set.indicator_of_mem hx]
    exact (volL_eq_tsum_lintegral _ hcf L (Fin.append z (Fin.append ![d - dot L.carrier a x] x)) Fin.elim0).symm
  · simp only [Set.indicator_of_notMem hx, tsum_zero]

theorem twistBoxPintCode_integrable {p n k : ℕ} (c : VFCode p 0 ((1 + n) + k)) (hc : c.IsQF)
    (L : PointedLocalField) (z : Fin p → L.carrier) {E : L.carrier} (hE : E ≠ 0)
    (d : L.carrier) (a : Fin n → L.carrier)
    (hfin : (twistBoxPintCode c).volL L (Fin.append (Fin.append z ![E, d]) a) Fin.elim0 < ⊤)
    (hf : ∀ x : Fin n → L.carrier, (∀ i, vL L.carrier (x i) ≤ vL L.carrier E) →
      (auxParamFibreCode c).volL L (Fin.append z (Fin.append ![d - dot L.carrier a x] x)) Fin.elim0 < ⊤) :
    IntegrableOn
      (fun x : Fin n → L.carrier =>
        qInvSqrt L.carrier ^ k *
          ((auxParamFibreCode c).volL L
            (Fin.append z (Fin.append ![d - dot L.carrier a x] x)) Fin.elim0).toReal)
      {x : Fin n → L.carrier | ∀ i, vL L.carrier (x i) ≤ vL L.carrier E} (dxMeasure L.carrier n) ∧
    (∫ x in {x : Fin n → L.carrier | ∀ i, vL L.carrier (x i) ≤ vL L.carrier E},
        qInvSqrt L.carrier ^ k *
          ((auxParamFibreCode c).volL L
            (Fin.append z (Fin.append ![d - dot L.carrier a x] x)) Fin.elim0).toReal
        ∂(dxMeasure L.carrier n)) =
      qInvSqrt L.carrier ^ (n + k) *
        ((twistBoxPintCode c).volL L (Fin.append (Fin.append z ![E, d]) a) Fin.elim0).toReal := by
  let U : Set (Fin n → L.carrier) := {x | ∀ i, vL L.carrier (x i) ≤ vL L.carrier E}
  have hU_meas : MeasurableSet U := by
    dsimp only [U]
    rw [← cube_zero_sub_one_eq_box L.carrier hE]
    exact measurableSet_cube L.carrier 0 (ordZ L.carrier E - 1)
  let g : (Fin n → L.carrier) → ℝ≥0∞ :=
    U.indicator fun x =>
      (auxParamFibreCode c).volL L (Fin.append z (Fin.append ![d - dot L.carrier a x] x)) Fin.elim0
  let b := Fin.append (Fin.append z ![E, d]) a
  have hct : (twistBoxPintCode c).IsQF := twistBoxPintCode_isQF hc
  have hcf : (auxParamFibreCode c).IsQF :=
    ⟨hc.1.relabel (Sum.inl ∘ _), fun j => (hc.2 j).relabel (Sum.inl ∘ Sum.map _ id)⟩
  let FL := SpecialTransformations.Section6.ConcreteValued.fieldInterpretation (vL L.carrier)
  have hmeas_g : Measurable g := by
    let : Countable L.RV := countableRV L
    have heq : g = fun x => ∑' t : Fin c.m → L.RV,
        ∫⁻ y, codeDensity (twistBoxPintCode c) L b Fin.elim0 t (Fin.append x y)
          ∂haarPi L.carrier k := by
      funext x
      have hsub_assign (t : Fin c.m → L.RV) (y : Fin k → L.carrier) :
          (fun u => (twistBoxSubst p n k c.m u).realize (M := Pointed L.K L.pt)
            ((twistBoxPintCode c).assignL L b Fin.elim0 (Fin.append x y) t)) =
          (auxParamFibreCode c).assignL L
            (Fin.append z (Fin.append ![d - dot L.carrier a x] x)) Fin.elim0 y t ∘
            auxParamFibreVars p (1 + n) k c.m := by
        have hassign_eq :
            (twistBoxPintCode c).assignL L b Fin.elim0 (Fin.append x y) t =
              Sum.elim (Sum.elim (fun i => FL.pack (Fin.append (Fin.append z ![E, d]) a i)) Fin.elim0)
                (Sum.elim (fun i => FL.pack (Fin.append x y i)) (fun j => Sum.inr (t j))) := by
          funext w
          rcases w with (i | i) | (i | i)
          · rfl
          · exact i.elim0
          · rfl
          · rfl
        rw [hassign_eq]
        have h1 := twistBoxSubst_realize FL.pack FL.zero.symm
          (fun x₁ x₂ => (FL.add x₁ x₂).symm) (fun x₁ x₂ => (FL.mul x₁ x₂).symm)
          (fun x₁ => (FL.neg x₁).symm) L.pt z E d a (Fin.append x y) (fun j => Sum.inr (t j))
        have hdot : (∑ j : Fin n, a j * Fin.append x y (Fin.castAdd k j)) = dot L.carrier a x := by
          unfold dot; exact Finset.sum_congr rfl fun j _ => by rw [Fin.append_left]
        refine h1.trans ?_
        rw [hdot, show (Fin.append x y ∘ Fin.castAdd k) = x from funext (Fin.append_left x y),
          show (Fin.append x y ∘ Fin.natAdd n) = y from funext (Fin.append_right x y)]
        funext u
        rcases u with (j | j) | (j | j)
        · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, auxParamFibreVars, FL,
            Fin.append_left]; rfl
        · exact j.elim0
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
          · refine Fin.addCases (fun q => ?_) (fun q => ?_) i
            · rw [Subsingleton.elim q 0]
              simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, auxParamFibreVars, FL,
                Fin.append_left, Fin.append_right]; rfl
            · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, auxParamFibreVars, FL,
                Fin.append_left, Fin.append_right]; rfl
          · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, auxParamFibreVars, FL,
              Fin.append_right]; rfl
        · rfl
      by_cases hx : x ∈ U
      · simp only [g, Set.indicator_of_mem hx]
        rw [volL_eq_tsum_lintegral _ hcf]
        refine tsum_congr fun t => lintegral_congr fun y => ?_
        have hmem : Fin.append x y ∈ (twistBoxPintCode c).fibreL L b Fin.elim0 t ↔
            y ∈ (auxParamFibreCode c).fibreL L
              (Fin.append z (Fin.append ![d - dot L.carrier a x] x)) Fin.elim0 t := by
          change Holds L.pt ((c.dom.subst _) ⊓ _) _ ↔ Holds L.pt (c.dom.relabel _) _
          rw [holds_and, holds_subst, AffineAux.holds_relabel, hsub_assign t y]
          refine and_iff_left ?_
          simp only [holds_iInf, holds_le, ptValue_rv, ptValue_var, VFCode.assignL,
            PointedLocalField.assign, mixedAssign, Sum.elim_inl, Sum.elim_inr, b,
            Fin.append_left, Fin.append_right, Matrix.cons_val_zero]
          intro i
          change iLe (iRv (Sum.inl E : L.K)) (iRv (Sum.inl (x i)))
          rw [ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvMap_eq,
            ACVFQE.Models.ConcreteValued.le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv]
          exact hx i
        have hform : (twistBoxPintCode c).formL L b Fin.elim0 (Fin.append x y) t =
            (auxParamFibreCode c).formL L
              (Fin.append z (Fin.append ![d - dot L.carrier a x] x)) Fin.elim0 y t := by
          change (formCodeSubst _ c.form).valueL L _ = (c.form.relabel _).valueL L _
          rw [formCodeSubst_valueL, form_valueL_relabel, hsub_assign t y]
        by_cases hy : y ∈ (auxParamFibreCode c).fibreL L
            (Fin.append z (Fin.append ![d - dot L.carrier a x] x)) Fin.elim0 t
        · rw [codeDensity, codeDensity, Set.indicator_of_mem (hmem.mpr hy),
            Set.indicator_of_mem hy, hform]
        · rw [codeDensity, codeDensity, Set.indicator_of_notMem (mt hmem.mp hy),
            Set.indicator_of_notMem hy]
      · simp only [g, Set.indicator_of_notMem hx]
        symm
        trans ∑' _ : Fin c.m → L.RV, (0 : ℝ≥0∞)
        · refine tsum_congr fun t => ?_
          trans ∫⁻ _ : Fin k → L.carrier, (0 : ℝ≥0∞) ∂haarPi L.carrier k
          · refine lintegral_congr fun y => ?_
            rw [codeDensity, Set.indicator_of_notMem]
            intro hmem
            apply hx
            have h2 := (holds_and _ _ _).mp hmem |>.2
            simp only [holds_iInf, holds_le, ptValue_rv, ptValue_var, VFCode.assignL,
              PointedLocalField.assign, mixedAssign, Sum.elim_inl, Sum.elim_inr, b,
              Fin.append_left, Fin.append_right, Matrix.cons_val_zero] at h2
            intro i
            have hi := h2 i
            change iLe (iRv (Sum.inl E : L.K)) (iRv (Sum.inl (x i))) at hi
            rwa [ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvMap_eq,
              ACVFQE.Models.ConcreteValued.le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv] at hi
          · simp
        · simp
    rw [heq]
    exact Measurable.tsum fun t =>
      measurable_lintegral_append L
        (measurable_codeDensity (twistBoxPintCode c) hct L b Fin.elim0 t)
  have hlt : ∀ x, g x < ⊤ := fun x => by
    by_cases hx : x ∈ U
    · simp only [g, Set.indicator_of_mem hx]; exact hf x hx
    · simp [g, Set.indicator_of_notMem hx]
  have hvol_eq : (∫⁻ x, g x ∂haarPi L.carrier n) = (twistBoxPintCode c).volL L b Fin.elim0 := by
    rw [twistBoxPintCode_volL c hc L z hE d a, ← lintegral_indicator hU_meas]
  have hint := FnIntegral.integrate_fibreVolume L (k := k) g hmeas_g hlt (hvol_eq.symm ▸ hfin)
  have hfun : (fun x : Fin n → L.carrier => qInvSqrt L.carrier ^ k * (g x).toReal) =
      U.indicator (fun x => qInvSqrt L.carrier ^ k *
        ((auxParamFibreCode c).volL L
          (Fin.append z (Fin.append ![d - dot L.carrier a x] x)) Fin.elim0).toReal) := by
    funext x
    by_cases hx : x ∈ U <;> simp [g, hx]
  rw [hfun, integrable_indicator_iff hU_meas, integral_indicator hU_meas, hvol_eq] at hint
  exact hint

end PintCodes

/-! ### Part 6: KCC identities for `AlmostInt.dist` and `fourierDist` -/

section KCCIdentities

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

theorem almostInt_val_dist_anyBox {S : Setting M} {n : ℕ} (h : AlmostInt S n)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (c e E : VF M) (hc : c ≠ 0) (he : e ≠ 0) (hE : E ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))
    (hET : E.val ∈ (T.C.base : Set M))
    (hae : InBox e a) (haE : InBox E a) (hcE : Valued.v c ≤ Valued.v E) :
    h.dist.val T hST a ha c hc hcT e he heT =
      integralIFn T n (mulIFn T n (indBall T a c hc ha hcT) (h.on T hST E hE hET)) := by
  rw [h.val_dist T hST a ha c hc hcT e he heT hae,
    h.integral_on_ball T hST (maxPt c e) E (maxPt_ne_zero hc he) hE (maxPt_mem hcT heT) hET
      a ha c hc hcT (fun i => (hae i).trans (le_maxPt_right c e)) (le_maxPt_left c e) haE hcE,
    mulIFn_comm]

theorem fourierIFn_indBall_eq {T : Setting M} {n : ℕ}
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) :
    fourierIFn T n (indBall T a c hc ha hcT) =
      toKCC T (oPow' T n c hc hcT) •
        twistIFn T a ha (cBox T c⁻¹ (inv_ne_zero hc) (base_inv hcT)) := by
  refine ifn_ext fun b => ?_
  rw [valueKCC_fourierIFn, ifnBc_indBall, valueKCC_kccSmul, kccBc_oPow', valueKCC_twistIFn]
  by_cases hb : InBox c⁻¹ b
  · have hin : ∀ i, b i * c ∈ ooSet := (inBox_inv_iff c hc b).mp hb
    rw [fourierAt_indBall_in _ _ _ _ _ _ _ hin,
      valueKCC_cBox_mem _ _ _ _ hb, mul_one]
    congr 1
    exact kccExp_congr _ (zero_add (∑ i, a i * b i))
  · have hout : ¬ ∀ i, b i * c ∈ ooSet := fun h => hb ((inBox_inv_iff c hc b).mpr h)
    rw [fourierAt_indBall_out _ _ _ _ _ _ _ hout,
      valueKCC_cBox_not_mem _ _ _ _ hb, mul_zero, mul_zero]

theorem fourierDist_val_eq_oPow_twist {S : Setting M} {n : ℕ} (D : Dist S n)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (c e r : VF M) (hc : c ≠ 0) (he : e ≠ 0) (hr : r ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))
    (hrT : r.val ∈ (T.C.base : Set M))
    (hae : InBox e a)
    (hrc : Valued.v r * Valued.v c ≤ 1)
    (hra : ∀ i, Valued.v r * Valued.v (a i) ≤ 1) :
    toKCC T (oPow' T n r hr hrT) * (fourierDist D).val T hST a ha c hc hcT e he heT =
      toKCC T (oPow' T n c hc hcT) *
        integralIFn T n (twistIFn T a ha
          (mulIFn T n (cBox T c⁻¹ (inv_ne_zero hc) (base_inv hcT))
            (ifnBc (sce_le hST hrT (base_inv hcT)) (D.fam r c⁻¹ hr (inv_ne_zero hc))))) := by
  rw [val_fourierDist D T hST a ha c hc hcT e he heT hae,
    D.funct_eq T hST _ r c⁻¹ hr (inv_ne_zero hc) hrT (base_inv hcT)
      (supp_fourier_indBall a c hc ha hcT) (constAt_fourier_indBall a c r hc ha hcT hrc hra)]
  unfold Dist.phi
  rw [← mul_assoc, ← map_mul, oPow'_mul_cPow, map_one, one_mul,
    fourierIFn_indBall_eq a ha c hc hcT, mulIFn_kccSmul_left, integralIFn_smul]
  congr 2
  rw [mulIFn_comm (twistIFn T a ha _), ← twistIFn_mulIFn, mulIFn_comm]

end KCCIdentities

end SpecializingHK.PaperIII.Section3.UniformAux
