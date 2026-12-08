import SpecializingHK.PaperI.Section5.Bounded

/-!
# Paper I, Remark 5.5: objects with `RV`-valued volume forms

For the finer volume forms with values in `RV^× = RV \ {∞}` (Hrushovski–Kazhdan, Yin):
* an object `(A, ω)` of degree `k` (`RVFormData`) has the same domain and finite-RV-fibre data
  as `GammaGroundMeasuredVFData`, together with a definable map `ω : A → RV^×`
  (`GammaGroundRVForm`, using `rawRVUnitSpace 1`);
* composing `ω` with `vrv : RV^× → Γ` yields a definable `Γ`-volume form
  (`RVFormData.toGamma`);
* morphisms (`RVFormHom`, `RVFormIso`) are form-preserving bijections in degree `0` and germs
  of essential bijections preserving `ω` up to `rv(jac F)` at generic points in positive degree;
  composing with `vrv` sends every `RV`-form isomorphism to a morphism in `μVF[k]`
  (`rvFormHomToGamma`, `rvFormIso_toGamma`);
* an object is bounded in the sense of [Hrushovski–Kazhdan, Definition 8.12] (`IsHKBounded`) if
  some `γ ∈ Γ(𝕊)` bounds below the valuations of all VF coordinates, all RV coordinates
  (with `∞` automatically bounded), and the form `vrv ∘ ω`; every such object maps to a
  bounded object of `μVF^bdd[k]` (`isBounded_toGamma`);
* the induced forgetful ring homomorphism `forgetRV : HKBddRing hc hv S →+* BddRing hc hv S`
  maps the Grothendieck ring of HK-bounded objects with `RV`-valued volume forms to
  `K^bdd μVF[*]`, sending `[A]` to `[A.toGamma]`.

Sign convention: isomorphisms preserve the `RV`-forms up to `rv(jac F)` exactly, with no sign
`±1`, while `HKBddRing` is a commutative ring (a positive presentation with the product relation).
So `HKBddRing` is the commutative quotient of the Grothendieck ring of oriented `RV`-forms, in which
swapping two blocks of odd degree changes the form by `rv(-1)`; `forgetRV` is compatible with either
sign convention, since `vrv(rv(-1)) = 1`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue finiteValue)

namespace SpecializingHK.PaperI.Section5

open SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-! ### Pointwise compatibility of `vrv` with `rv` and multiplication -/

/-- If `a = b · rv(J)` in `RV`, then `vrv(a) = vrv(b) · vv(J)` in `Γ ∪ {∞}`. -/
theorem vrv_eq_of_rv_eq (a b : CanonicalRV.RVSort M) (J : VF M)
    (h : a = b * RVOperations.rvHom J) :
    Values.vrv a = Values.vrv b * Values.vfValueHom J :=
  (congrArg Values.vrv h).trans (RVOperations.vrv_mul b (RVOperations.rvHom J))

/-- Unit version in `Γ`: if `a = b · rv(J)` in `RV` with `a, b ∈ RV^×` and `J ≠ 0`, then
`vrv(a) = vrv(b) · vv(J)` in `Γ`. -/
theorem rvUnitValueHom_eq_of_rv_eq (a b : (CanonicalRV.RVSort M)ˣ) {J : VF M} (hJ : J ≠ 0)
    (h : (a : CanonicalRV.RVSort M) = (b : CanonicalRV.RVSort M) * RVOperations.rvHom J) :
    rvUnitValueHom a = rvUnitValueHom b * finiteValue J hJ := by
  apply Subtype.ext
  rw [Values.gamma_val_mul]
  exact vrv_eq_of_rv_eq a.val b.val J h

/-- The infinite element `0 = ∞` of `RV ∪ {∞}` has valuation `∞`,
so every `γ ∈ Γ` bounds it from below in the paper's order. -/
theorem le_vrv_zero (γ : Γ M) : γ.val ≤ Values.vrv (0 : CanonicalRV.RVSort M) := by
  rw [RVOperations.vrv_zero, ← Values.infinity_eq_zero]
  exact Values.le_infinity γ.val

/-! ### Definable `RV^×`-valued volume forms and composition with `vrv` -/

section Basic

variable (hc : CanonicalStructure.IsCanonical (M := M))

/-- The canonical definable map `vrv : RV^× → Γ` from `rawRVUnitSpace 1` to
`volumeGammaSpace hc`. -/
def rvUnitToGammaMap (S : Set M) :
    Map (DefSet.univ (rawRVUnitSpace (M := M) 1) S)
      (DefSet.univ (volumeGammaSpace hc) S) := by
  let F (z : Fin 1 → M) : Fin 1 → M := z
  have hF : S.DefinableMap LRV F := fun _ => Set.DefinableFun.proj LRV
  have hNZ (c : (rawRVUnitSpace (M := M) 1).domain) : NonzeroRV (c.val (0 : Fin 1)) :=
    (Set.ext_iff.mp rvUnitValues_range c.val).mp c.property (0 : Fin 1)
  have hdom (c : (rawRVUnitSpace (M := M) 1).domain) :
      F c.val ∈ (volumeGammaSpace hc).domain := hNZ c
  refine Map.ofCodes _ (fun x : Fin 1 → (CanonicalRV.RVSort M)ˣ => rvUnitValueHom (x 0))
    F hF hdom ?_
  intro c
  apply Subtype.ext
  change Values.vrv ⟨c.val (0 : Fin 1), (hNZ c).1⟩ =
    Values.vrv (((rawRVUnitSpace (M := M) 1).decode c (0 : Fin 1) : (CanonicalRV.RVSort M)ˣ) :
      CanonicalRV.RVSort M)
  exact congrArg Values.vrv (Subtype.ext (congrFun (rvUnitValues_decode c) (0 : Fin 1)).symm)

/-- The constant map `1` into `RV^×` (`rawRVUnitSpace 1`) on any definable set. -/
def rvUnitOneMap (S : Set M) {P : Space LRV M} (A : DefSet P S) :
    Map A (DefSet.univ (rawRVUnitSpace (M := M) 1) S) := by
  let F (_ : P.Index → M) : Fin 1 → M := fun _ => iRVOne
  have hF : S.DefinableMap LRV F := by
    intro _
    exact (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvOne)).comp
        (show S.DefinableMap LRV (fun _ : P.Index → M => Fin.elim0) from fun i => i.elim0)
  have hcode : rvUnitValues (M := M) (fun _ : Fin 1 => (1 : (CanonicalRV.RVSort M)ˣ)) =
      fun _ : Fin 1 => iRVOne := funext fun _ => RVOperations.one_val
  have hdom (c : P.domain) : F c.val ∈ (rawRVUnitSpace (M := M) 1).domain :=
    ⟨fun _ => 1, hcode⟩
  refine Map.ofCodes A (fun _ => fun _ : Fin 1 => (1 : (CanonicalRV.RVSort M)ˣ)) F hF hdom ?_
  intro c
  exact rvUnitValues_injective ((rvUnitValues_decode _).trans hcode.symm)

/-- Multiplication on `RV^×` as a definable map on `rawRVUnitSpace 1 × rawRVUnitSpace 1`. -/
def rvUnitMultiplyMap (S : Set M) :
    Map (DefSet.univ ((rawRVUnitSpace (M := M) 1).prod (rawRVUnitSpace (M := M) 1)) S)
      (DefSet.univ (rawRVUnitSpace (M := M) 1) S) := by
  let Q := rawRVUnitSpace (M := M) 1
  let f (p : Q.Carrier × Q.Carrier) : Q.Carrier := fun _ => p.1 (0 : Fin 1) * p.2 (0 : Fin 1)
  let F (z : Fin 1 ⊕ Fin 1 → M) : Fin 1 → M := fun _ => iRVMul (z (.inl 0)) (z (.inr 0))
  have hF : S.DefinableMap LRV F := by
    intro _
    exact (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMul)).comp
        (show S.DefinableMap LRV (fun z : Fin 1 ⊕ Fin 1 → M => ![z (.inl 0), z (.inr 0)]) from
          fun j => by fin_cases j <;> exact Set.DefinableFun.proj LRV)
  have hcode (c : (Q.prod Q).domain) :
      rvUnitValues (M := M) (f ((Q.prod Q).decode c)) = F c.val := by
    funext _
    change ((Q.decode ⟨c.val ∘ Sum.inl, c.property.1⟩ (0 : Fin 1) : CanonicalRV.RVSort M) *
      (Q.decode ⟨c.val ∘ Sum.inr, c.property.2⟩ (0 : Fin 1) : CanonicalRV.RVSort M)).val =
      iRVMul (c.val (.inl (0 : Fin 1))) (c.val (.inr (0 : Fin 1)))
    rw [RVOperations.mul_val]
    exact congrArg₂ iRVMul
      (congrFun (rvUnitValues_decode ⟨c.val ∘ Sum.inl, c.property.1⟩) (0 : Fin 1))
      (congrFun (rvUnitValues_decode ⟨c.val ∘ Sum.inr, c.property.2⟩) (0 : Fin 1))
  have hdom (c : (Q.prod Q).domain) : F c.val ∈ Q.domain :=
    ⟨f ((Q.prod Q).decode c), hcode c⟩
  refine Map.ofCodes _ f F hF hdom ?_
  intro c
  exact rvUnitValues_injective ((rvUnitValues_decode _).trans (hcode c).symm)

/-- A definable `RV^×`-valued volume form over a `Γ`-ground base: a `GammaGroundMap` into
`rawRVUnitSpace 1` (`Fin 1 → (RV M)ˣ`). -/
abbrev GammaGroundRVForm {Q : Space LRV M} (ground : GammaParameters.Base (M := M))
    (A : GammaGroundDefSet hc ground Q) : Type :=
  GammaGroundMap A (GammaGroundDefSet.univ hc ground (rawRVUnitSpace (M := M) 1))

/-- The value of an `RV^×`-valued form in `(RV M)ˣ`. -/
def rvFormUnitValue {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    {A : GammaGroundDefSet hc ground Q} (ω : GammaGroundRVForm hc ground A) (a : A) :
    (CanonicalRV.RVSort M)ˣ :=
  (ω a).val 0

/-- The value of an `RV^×`-valued form coerced to `RV M` (automatically nonzero). -/
def rvFormValue {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    {A : GammaGroundDefSet hc ground Q} (ω : GammaGroundRVForm hc ground A) (a : A) :
    CanonicalRV.RVSort M :=
  (rvFormUnitValue ω a : CanonicalRV.RVSort M)

theorem rvFormValue_ne_zero {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    {A : GammaGroundDefSet hc ground Q} (ω : GammaGroundRVForm hc ground A) (a : A) :
    rvFormValue ω a ≠ 0 :=
  Units.ne_zero (rvFormUnitValue ω a)

/-- Composing an `RV^×`-valued volume form with `vrv` yields a definable `Γ`-volume form. -/
def GammaGroundRVForm.toGamma {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    {A : GammaGroundDefSet hc ground Q} (ω : GammaGroundRVForm hc ground A) :
    GammaGroundVolumeForm hc ground A :=
  (GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ hc ground (rawRVUnitSpace (M := M) 1))
    (GammaGroundDefSet.univ hc ground (volumeGammaSpace hc))
    (rvUnitToGammaMap hc ground.real) (fun _ => Set.mem_univ _)).comp ω

@[simp] theorem GammaGroundRVForm.toGamma_value {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    {A : GammaGroundDefSet hc ground Q} (ω : GammaGroundRVForm hc ground A) (a : A) :
    gammaGroundFormValue (GammaGroundRVForm.toGamma ω) a =
      rvUnitValueHom (rvFormUnitValue ω a) := rfl

theorem GammaGroundRVForm.toGamma_value_val {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    {A : GammaGroundDefSet hc ground Q} (ω : GammaGroundRVForm hc ground A) (a : A) :
    (gammaGroundFormValue (GammaGroundRVForm.toGamma ω) a).val =
      Values.vrv (rvFormValue ω a) := rfl

/-- The constant `1` `RV^×`-valued volume form. -/
def gammaGroundRVOneForm {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    (A : GammaGroundDefSet hc ground Q) : GammaGroundRVForm hc ground A :=
  GammaGroundMap.ofGlobal A (GammaGroundDefSet.univ hc ground (rawRVUnitSpace (M := M) 1))
    (rvUnitOneMap ground.real (DefSet.univ Q ground.real)) (fun _ => Set.mem_univ _)

@[simp] theorem gammaGroundRVOneForm_unitValue {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    (A : GammaGroundDefSet hc ground Q) (a : A) :
    rvFormUnitValue (gammaGroundRVOneForm A) a = 1 := rfl

@[simp] theorem gammaGroundRVOneForm_value {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    (A : GammaGroundDefSet hc ground Q) (a : A) :
    rvFormValue (gammaGroundRVOneForm A) a = 1 := rfl

/-- Pointwise product of two `RV^×`-valued volume forms. -/
def GammaGroundRVForm.mul {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    {A : GammaGroundDefSet hc ground Q}
    (ω σ : GammaGroundRVForm hc ground A) : GammaGroundRVForm hc ground A :=
  (GammaGroundMap.ofGlobal
    ((GammaGroundDefSet.univ hc ground (rawRVUnitSpace (M := M) 1)).prod
      (GammaGroundDefSet.univ hc ground (rawRVUnitSpace (M := M) 1)))
    (GammaGroundDefSet.univ hc ground (rawRVUnitSpace (M := M) 1))
    (rvUnitMultiplyMap ground.real) (fun _ => Set.mem_univ _)).comp (ω.pair σ)

@[simp] theorem GammaGroundRVForm.mul_unitValue {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    {A : GammaGroundDefSet hc ground Q}
    (ω σ : GammaGroundRVForm hc ground A) (a : A) :
    rvFormUnitValue (GammaGroundRVForm.mul ω σ) a =
      rvFormUnitValue ω a * rvFormUnitValue σ a := rfl

@[simp] theorem GammaGroundRVForm.mul_value {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    {A : GammaGroundDefSet hc ground Q}
    (ω σ : GammaGroundRVForm hc ground A) (a : A) :
    rvFormValue (GammaGroundRVForm.mul ω σ) a = rvFormValue ω a * rvFormValue σ a := rfl

theorem GammaGroundRVForm.toGamma_one {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    (A : GammaGroundDefSet hc ground Q) :
    GammaGroundRVForm.toGamma (gammaGroundRVOneForm A) = gammaGroundOneForm A := by
  apply GammaGroundMap.ext
  intro a
  apply Subtype.ext
  exact map_one (rvUnitValueHom (M := M))

theorem GammaGroundRVForm.toGamma_mul {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    {A : GammaGroundDefSet hc ground Q}
    (ω σ : GammaGroundRVForm hc ground A) :
    GammaGroundRVForm.toGamma (GammaGroundRVForm.mul ω σ) =
      GammaGroundVolumeForm.mul (GammaGroundRVForm.toGamma ω)
        (GammaGroundRVForm.toGamma σ) := by
  apply GammaGroundMap.ext
  intro a
  apply Subtype.ext
  exact map_mul (rvUnitValueHom (M := M)) (rvFormUnitValue ω a) (rvFormUnitValue σ a)

theorem GammaGroundRVForm.toGamma_comp {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q R : Space LRV M} {ground : GammaParameters.Base (M := M)}
    {A : GammaGroundDefSet hc ground Q} {B : GammaGroundDefSet hc ground R}
    (ω : GammaGroundRVForm hc ground B) (f : GammaGroundMap A B) :
    GammaGroundRVForm.toGamma (ω.comp f) = (GammaGroundRVForm.toGamma ω).comp f := by
  apply GammaGroundMap.ext
  intro a
  rfl

/-! ### Objects with `RV`-valued volume forms and HK-boundedness -/

variable (S : PaperBase M)

/-- An object of degree `k` over `𝕊` equipped with an `RV^×`-valued volume form: the same
definable domain and finite-RV-fibre condition as `GammaGroundMeasuredVFData`, with an
`RV^×`-valued form in place of a `Γ`-valued form. -/
structure RVFormData (k : ℕ) where
  arity : ℕ
  domain : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) k arity)
  finite : ∀ a, {t | (a, t) ∈ domain.carrier}.Finite
  form : GammaGroundRVForm hc S.toGammaGroundContext.base domain

/-- The `Γ`-measured VF object obtained by composing an `RV^×`-valued volume form with `vrv`. -/
def RVFormData.toGamma {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M} {k : ℕ}
    (A : RVFormData hc S k) : Obj hc S k where
  arity := A.arity
  domain := A.domain
  finite := A.finite
  form := GammaGroundRVForm.toGamma A.form

/-- Restriction of an `RV`-form object to a definable subset. -/
def RVFormData.restrict {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M} {k : ℕ}
    (A : RVFormData hc S k)
    (X : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) k A.arity))
    (hX : X.carrier ⊆ A.domain.carrier) : RVFormData hc S k where
  arity := A.arity
  domain := X
  finite a := (A.finite a).subset (fun _ hx => hX hx)
  form := A.form.comp (GammaGroundMap.inclusion hX)

/-- The empty object of degree `k` with `RV`-valued volume form `1`. -/
def RVFormData.empty (k : ℕ) : RVFormData hc S k where
  arity := 0
  domain := GammaGroundDefSet.empty hc S.toGammaGroundContext.base (rawMixedSpace k 0)
  finite _ := Set.finite_empty
  form := gammaGroundRVOneForm _

/-- The unit object of degree `0` (a single point of `VF⁰`, form `1`). -/
def RVFormData.unit : RVFormData hc S 0 where
  arity := 0
  domain := GammaGroundDefSet.univ hc S.toGammaGroundContext.base (rawMixedSpace 0 0)
  finite _ := Set.Subsingleton.finite (fun _ _ _ _ => funext (fun i => i.elim0))
  form := gammaGroundRVOneForm _

/-- Left projection from the mixed product domain of two `RV`-form objects. -/
def rvFormProductLeft {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M} {k l : ℕ}
    (A : RVFormData hc S k) (B : RVFormData hc S l) :
    GammaGroundMap (gammaGroundMixedProductDomain A.domain B.domain) A.domain :=
  (GammaGroundMap.prodFst A.domain B.domain).comp (gammaGroundMixedUnpack A.domain B.domain)

/-- Right projection from the mixed product domain of two `RV`-form objects. -/
def rvFormProductRight {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M} {k l : ℕ}
    (A : RVFormData hc S k) (B : RVFormData hc S l) :
    GammaGroundMap (gammaGroundMixedProductDomain A.domain B.domain) B.domain :=
  (GammaGroundMap.prodSnd A.domain B.domain).comp (gammaGroundMixedUnpack A.domain B.domain)

/-- The product of two objects with `RV`-valued volume forms, with product form `ω_A · ω_B`. -/
def RVFormData.product {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M} {k l : ℕ}
    (A : RVFormData hc S k) (B : RVFormData hc S l) : RVFormData hc S (k + l) where
  arity := A.arity + B.arity
  domain := gammaGroundMixedProductDomain A.domain B.domain
  finite := gammaGroundMixedProduct_finite A.finite B.finite
  form := GammaGroundRVForm.mul
    (A.form.comp (rvFormProductLeft A B)) (B.form.comp (rvFormProductRight A B))

@[simp] theorem RVFormData.product_unitValue {hc : CanonicalStructure.IsCanonical (M := M)}
    {S : PaperBase M} {k l : ℕ} (A : RVFormData hc S k) (B : RVFormData hc S l)
    (z : (A.product B).domain) :
    rvFormUnitValue (A.product B).form z =
      rvFormUnitValue A.form (rvFormProductLeft A B z) *
        rvFormUnitValue B.form (rvFormProductRight A B z) := rfl

theorem RVFormData.toGamma_restrict {hc : CanonicalStructure.IsCanonical (M := M)}
    {S : PaperBase M} {k : ℕ} (A : RVFormData hc S k)
    (X : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) k A.arity))
    (hX : X.carrier ⊆ A.domain.carrier) :
    (A.restrict X hX).toGamma = A.toGamma.restrict X hX := by
  cases A
  simp only [RVFormData.restrict, RVFormData.toGamma, GammaGroundMeasuredVFData.restrict,
    GammaGroundRVForm.toGamma_comp]

theorem RVFormData.toGamma_empty (k : ℕ) :
    (RVFormData.empty hc S k).toGamma =
      GammaGroundMeasuredVFData.empty hc S.toGammaGroundContext.base k := by
  simp only [RVFormData.empty, RVFormData.toGamma, GammaGroundMeasuredVFData.empty,
    GammaGroundRVForm.toGamma_one]

theorem RVFormData.toGamma_unit :
    (RVFormData.unit hc S).toGamma =
      GammaGroundMeasuredVFData.unit hc S.toGammaGroundContext.base := by
  simp only [RVFormData.unit, RVFormData.toGamma, GammaGroundMeasuredVFData.unit,
    GammaGroundRVForm.toGamma_one]

theorem RVFormData.toGamma_product {hc : CanonicalStructure.IsCanonical (M := M)}
    {S : PaperBase M} {k l : ℕ} (A : RVFormData hc S k) (B : RVFormData hc S l) :
    (A.product B).toGamma = A.toGamma.product B.toGamma := by
  simp only [RVFormData.product, RVFormData.toGamma, GammaGroundMeasuredVFData.product,
    GammaGroundRVForm.toGamma_mul, GammaGroundRVForm.toGamma_comp]
  rfl

/-- **Remark 5.5 ([Hrushovski–Kazhdan, Definition 8.12]).** An object `(A, ω)` with an
`RV`-valued volume form is HK-bounded if some `γ ∈ Γ(𝕊)` bounds below `vv` of every VF
coordinate, `vrv` of every RV coordinate (with `∞` automatically bounded, by `le_vrv_zero`),
and `vrv` of the volume form. -/
def IsHKBounded {k : ℕ} (A : RVFormData hc S k) : Prop :=
  ∃ γ ∈ valueGroup (S.base : Set M), ∀ (z : A.domain),
    (∀ i, γ.val ≤ vfValue (z.val.1 i)) ∧
    (∀ j, γ.val ≤ Values.vrv (z.val.2 j)) ∧
    γ.val ≤ Values.vrv (rvFormValue A.form z)

/-- Every HK-bounded object with an `RV`-valued form maps to a bounded object in `μVF^bdd[k]`. -/
theorem isBounded_toGamma {k : ℕ} {A : RVFormData hc S k} (hA : IsHKBounded hc S A) :
    IsBounded hc S A.toGamma := by
  obtain ⟨γ, hγ, h⟩ := hA
  exact ⟨γ, hγ, fun z => ⟨(h z).1, (h z).2.2⟩⟩

/-- The empty `RV`-form object is HK-bounded. -/
theorem isHKBounded_empty (k : ℕ) : IsHKBounded hc S (RVFormData.empty hc S k) := by
  refine ⟨1, S.valueSubgroup.one_mem, fun z => ?_⟩
  exact False.elim (show z.val ∈ (∅ : Set _) from z.property)

/-- The unit `RV`-form object is HK-bounded. -/
theorem isHKBounded_unit : IsHKBounded hc S (RVFormData.unit hc S) := by
  refine ⟨1, S.valueSubgroup.one_mem, fun z => ⟨fun i => i.elim0, fun j => j.elim0, ?_⟩⟩
  change (1 : Γ M).val ≤ Values.vrv (1 : CanonicalRV.RVSort M)
  rw [Values.gamma_val_one, RVOperations.vrv_one]

/-- A product of HK-bounded `RV`-form objects is HK-bounded. -/
theorem isHKBounded_product {k l : ℕ} {A : RVFormData hc S k} {B : RVFormData hc S l}
    (hA : IsHKBounded hc S A) (hB : IsHKBounded hc S B) :
    IsHKBounded hc S (A.product B) := by
  obtain ⟨a, ha, hA⟩ := hA
  obtain ⟨b, hb, hB⟩ := hB
  have min_mem {u v : Γ M} (hu : u ∈ S.valueSubgroup) (hv : v ∈ S.valueSubgroup) :
      min u v ∈ S.valueSubgroup := by
    rcases le_total u v with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  let g := min (min a b) (a * b)
  have hga : g ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hgb : g ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨g, min_mem (min_mem ha hb) (S.valueSubgroup.mul_mem ha hb),
    fun z => ⟨?_, ?_, ?_⟩⟩
  · have hz := (mem_gammaGroundMixedProductDomain A.domain B.domain z.val).mp z.property
    intro i
    refine Fin.addCases (motive := fun i => g.val ≤ vfValue (z.val.1 i))
      (fun j => ?_) (fun j => ?_) i
    · exact le_trans (show g.val ≤ a.val from hga) ((hA ⟨_, hz.1⟩).1 j)
    · exact le_trans (show g.val ≤ b.val from hgb) ((hB ⟨_, hz.2⟩).1 j)
  · have hz := (mem_gammaGroundMixedProductDomain A.domain B.domain z.val).mp z.property
    intro j
    refine Fin.addCases (motive := fun j => g.val ≤ Values.vrv (z.val.2 j))
      (fun i => ?_) (fun i => ?_) j
    · exact le_trans (show g.val ≤ a.val from hga) ((hA ⟨_, hz.1⟩).2.1 i)
    · exact le_trans (show g.val ≤ b.val from hgb) ((hB ⟨_, hz.2⟩).2.1 i)
  · change g ≤ rvUnitValueHom (rvFormUnitValue (A.product B).form z)
    rw [RVFormData.product_unitValue, map_mul]
    exact (min_le_right _ _).trans
      (mul_le_mul' (hA (rvFormProductLeft A B z)).2.2 (hB (rvFormProductRight A B z)).2.2)

/-- A restriction of an HK-bounded `RV`-form object to a definable subset is HK-bounded. -/
theorem isHKBounded_restrict {k : ℕ} {A : RVFormData hc S k} (hA : IsHKBounded hc S A)
    (X : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) k A.arity))
    (hX : X.carrier ⊆ A.domain.carrier) : IsHKBounded hc S (A.restrict X hX) := by
  obtain ⟨g, hg, hA⟩ := hA
  exact ⟨g, hg, fun z => hA ⟨z.val, hX z.property⟩⟩

/-- HK-bounded objects of degree `k` with `RV`-valued volume forms. -/
abbrev HKBddObj (k : ℕ) : Type := {A : RVFormData hc S k // IsHKBounded hc S A}

/-- The empty HK-bounded `RV`-form object of degree `k`. -/
def hkBddEmpty (k : ℕ) : HKBddObj hc S k :=
  ⟨RVFormData.empty hc S k, isHKBounded_empty hc S k⟩

/-- The unit HK-bounded `RV`-form object of degree `0`. -/
def hkBddUnit : HKBddObj hc S 0 :=
  ⟨RVFormData.unit hc S, isHKBounded_unit hc S⟩

/-- The product of HK-bounded `RV`-form objects. -/
def hkBddProduct {k l : ℕ} (A : HKBddObj hc S k) (B : HKBddObj hc S l) :
    HKBddObj hc S (k + l) :=
  ⟨A.1.product B.1, isHKBounded_product hc S A.2 B.2⟩

/-- Passing from an HK-bounded `RV`-form object to the induced bounded `Γ`-form object. -/
def hkBddToBdd {k : ℕ} (A : HKBddObj hc S k) : BddObj hc S k :=
  ⟨A.1.toGamma, isBounded_toGamma hc S A.2⟩

/-- In degree `0`, a morphism of `RV`-form objects is a definable bijection preserving the
`RV`-form everywhere. -/
structure RVFormZeroHom (A B : RVFormData hc S 0) where
  bijection : GammaGroundBijection A.domain B.domain
  preserves : ∀ a, rvFormValue A.form a = rvFormValue B.form (bijection.map a)

@[ext] theorem RVFormZeroHom.ext {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M}
    {A B : RVFormData hc S 0} {f g : RVFormZeroHom hc S A B}
    (h : f.bijection = g.bijection) : f = g := by
  cases f
  cases g
  cases h
  rfl

def RVFormZeroHom.id {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M}
    (A : RVFormData hc S 0) : RVFormZeroHom hc S A A :=
  ⟨GammaGroundBijection.id A.domain, fun _ => rfl⟩

def RVFormZeroHom.comp {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M}
    {A B D : RVFormData hc S 0}
    (g : RVFormZeroHom hc S B D) (f : RVFormZeroHom hc S A B) : RVFormZeroHom hc S A D :=
  ⟨g.bijection.comp f.bijection,
    fun a => (f.preserves a).trans (g.preserves (f.bijection.map a))⟩

def RVFormZeroHom.symm {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M}
    {A B : RVFormData hc S 0}
    (f : RVFormZeroHom hc S A B) : RVFormZeroHom hc S B A where
  bijection := f.bijection.symm
  preserves b := by
    have h := f.preserves (f.bijection.symm.map b)
    rw [GammaGroundBijection.symm, GammaGroundMap.apply_inverse] at h
    exact h.symm

instance rvFormZeroGroupoid : Groupoid (RVFormData hc S 0) where
  Hom := RVFormZeroHom hc S
  id := RVFormZeroHom.id
  comp f g := g.comp f
  inv f := f.symm
  id_comp _ := by
    apply RVFormZeroHom.ext; apply GammaGroundBijection.ext; apply GammaGroundMap.ext
    intro _; rfl
  comp_id _ := by
    apply RVFormZeroHom.ext; apply GammaGroundBijection.ext; apply GammaGroundMap.ext
    intro _; rfl
  assoc _ _ _ := by
    apply RVFormZeroHom.ext; apply GammaGroundBijection.ext; apply GammaGroundMap.ext
    intro _; rfl
  inv_comp f := by
    apply RVFormZeroHom.ext; apply GammaGroundBijection.ext; apply GammaGroundMap.ext
    intro a
    exact f.bijection.map.apply_inverse f.bijection.bijective a
  comp_inv f := by
    apply RVFormZeroHom.ext; apply GammaGroundBijection.ext; apply GammaGroundMap.ext
    intro a
    exact f.bijection.map.inverse_apply f.bijection.bijective a

/-- In degree `0`, a bijection preserving `RV`-forms also preserves their `Γ`-images. -/
def rvFormZeroHomToGamma {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M}
    {A B : RVFormData hc S 0} (f : RVFormZeroHom hc S A B) :
    GammaGroundZeroMeasuredVFHom A.toGamma B.toGamma where
  bijection := f.bijection
  preserves a := Subtype.ext (congrArg Values.vrv (f.preserves a))

/-- The scissor relation `[U ∩ X] + [U \ X] = [U] + [∅]` for objects with `RV`-valued forms. -/
def RVFormScissor {k : ℕ} (A B D E : RVFormData hc S k) : Prop :=
  ∃ U : RVFormData hc S k,
    ∃ X : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) k U.arity),
    ∃ hX : X.carrier ⊆ U.domain.carrier,
      A = U.restrict X hX ∧ B = U.restrict (U.domain.sdiff X) (fun _ h => h.1) ∧
      D = U ∧ E = RVFormData.empty hc S k

/-- `toGamma` preserves scissor decompositions. -/
theorem rvFormScissor_toGamma {k : ℕ} {A B D E : RVFormData hc S k}
    (h : RVFormScissor hc S A B D E) :
    gammaGroundMeasuredVFScissor A.toGamma B.toGamma D.toGamma E.toGamma := by
  obtain ⟨U, X, hX, hA, hB, hD, hE⟩ := h
  subst hA hB hD hE
  exact ⟨D.toGamma, X, hX, D.toGamma_restrict X hX,
    D.toGamma_restrict (D.domain.sdiff X) (fun _ h => h.1), rfl, RVFormData.toGamma_empty hc S k⟩

/-- The `RV`-valued weight of an `RV`-form object (viewed in `RV M`, a `CommGroupWithZero`). -/
def rvFormWeight {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M} {k : ℕ}
    (A : RVFormData hc S k) (a : A.domain) : CanonicalRV.RVSort M :=
  rvFormValue A.form a

end Basic

/-! ### Essential-map preservation and positive-degree morphisms -/

section Essential

variable (hc : CanonicalStructure.IsCanonical (M := M)) [TopologicalSpace (VF M)] (S : PaperBase M)

/-- Pointwise preservation of `RV`-forms up to `rv(jac F)` implies pointwise preservation of the
induced `Γ`-forms up to `vv(jac F)`. -/
theorem preserves_toGamma {k : ℕ} {A B : RVFormData hc S k}
    (f : GammaGroundEssentialVFMap A.domain B.domain)
    (hf : f.Preserves RVOperations.rvHom (rvFormWeight A) (rvFormWeight B)) :
    f.Preserves Values.vfValueHom
      (gammaGroundMeasuredVFWeight A.toGamma) (gammaGroundMeasuredVFWeight B.toGamma) := by
  intro p
  obtain ⟨J, hJ, hw⟩ := hf p
  exact ⟨J, hJ, vrv_eq_of_rv_eq _ _ J hw⟩

/-- Generic-point preservation of `RV`-forms up to `rv(jac F)` implies generic-point
preservation of the induced `Γ`-forms up to `vv(jac F)`. -/
theorem preservesGeneric_toGamma {k : ℕ} {A B : RVFormData hc S k}
    (f : GammaGroundEssentialVFMap A.domain B.domain)
    (hf : f.PreservesGeneric RVOperations.rvHom (rvFormWeight A) (rvFormWeight B)) :
    f.PreservesGeneric Values.vfValueHom
      (gammaGroundMeasuredVFWeight A.toGamma) (gammaGroundMeasuredVFWeight B.toGamma) := by
  intro p hp
  obtain ⟨J, hJ, hw⟩ := hf p hp
  exact ⟨J, hJ, vrv_eq_of_rv_eq _ _ J hw⟩

end Essential

/-! ### Groupoids, Grothendieck ring and `forgetRV` -/

section Measured

variable (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (S : PaperBase M)

/-- Positive-degree morphisms of `RV`-form objects: germs of essential definable bijections
preserving the `RV`-weights up to `rv(jac F)` at generic points (the exact analogue of
`GammaGroundGenericMeasuredVFGerm` with `RVOperations.rvHom` in place of `Values.vfValueHom`). -/
def RVFormPositiveHom {n : ℕ} (hn : 0 < n) (A B : RVFormData hc S n) : Type :=
  {e : GammaGroundGeneric A.domain ≃ GammaGroundGeneric B.domain //
    ∃ f : GammaGroundEssentialVFMap A.domain B.domain,
      f.PreservesGeneric RVOperations.rvHom (rvFormWeight A) (rvFormWeight B) ∧
        f.genericEquiv S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
          S.toGammaGroundContext.small_real hv hn = e}

@[instance_reducible] def rvFormPositiveGroupoid {n : ℕ} (hn : 0 < n) :
    Groupoid (RVFormData hc S n) where
  Hom := RVFormPositiveHom hc hv S hn
  id A := ⟨Equiv.refl _,
    ⟨GammaGroundEssentialVFMap.id A.domain,
      GammaGroundEssentialVFMap.preservesGeneric_id S.toGammaGroundContext.uncountable.le
        S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv
        RVOperations.rvHom (rvFormWeight A),
      GammaGroundEssentialVFMap.genericEquiv_id S.toGammaGroundContext.uncountable.le
        S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv hn⟩⟩
  comp {A B D} f g := ⟨f.val.trans g.val, by
    obtain ⟨p, hp, he⟩ := f.property
    obtain ⟨q, hq, hf⟩ := g.property
    refine ⟨GammaGroundEssentialVFMap.comp S.toGammaGroundContext.uncountable.le
        S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv hn p q,
      GammaGroundEssentialVFMap.preservesGeneric_comp S.toGammaGroundContext.uncountable.le
        S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv hn
        RVOperations.rvHom (rvFormWeight A) (rvFormWeight B) (rvFormWeight D) p q hp hq, ?_⟩
    exact (GammaGroundEssentialVFMap.genericEquiv_comp S.toGammaGroundContext.uncountable.le
      S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv hn p q).trans
      (congrArg₂ Equiv.trans he hf)⟩
  id_comp f := Subtype.ext (Equiv.refl_trans f.val)
  comp_id f := Subtype.ext (Equiv.trans_refl f.val)
  assoc f g h := Subtype.ext (Equiv.trans_assoc f.val g.val h.val)
  inv {A B} f := ⟨f.val.symm, by
    obtain ⟨p, hp, he⟩ := f.property
    refine ⟨p.symm,
      GammaGroundEssentialVFMap.preservesGeneric_symm S.toGammaGroundContext.uncountable.le
        S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv
        RVOperations.rvHom (rvFormWeight A) (rvFormWeight B) p hp, ?_⟩
    exact (GammaGroundEssentialVFMap.genericEquiv_symm S.toGammaGroundContext.uncountable.le
      S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv hn p).trans
      (congrArg Equiv.symm he)⟩
  inv_comp f := Subtype.ext (Equiv.symm_trans_self f.val)
  comp_inv f := Subtype.ext (Equiv.self_trans_symm f.val)

/-- The groupoid of degree-`k` objects with `RV`-valued volume forms. -/
@[instance_reducible] def rvFormGroupoid : ∀ k, Groupoid (RVFormData hc S k)
  | 0 => rvFormZeroGroupoid hc S
  | k + 1 => rvFormPositiveGroupoid hc hv S (Nat.zero_lt_succ k)

/-- Morphisms in the groupoid of degree-`k` `RV`-form objects. -/
def RVFormHom {k : ℕ} (A B : RVFormData hc S k) : Type :=
  (rvFormGroupoid hc hv S k).Hom A B

/-- Isomorphism of degree-`k` objects with `RV`-valued volume forms. -/
def RVFormIso {k : ℕ} (A B : RVFormData hc S k) : Prop :=
  Nonempty (RVFormHom hc hv S A B)

/-- Every morphism of `RV`-form objects induces a morphism of their `Γ`-form images
in `μVF[k]`. -/
def rvFormHomToGamma : ∀ {k : ℕ} {A B : RVFormData hc S k},
    RVFormHom hc hv S A B →
      GammaGroundMeasuredVFHom S.toGammaGroundContext.uncountable.le
        S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv A.toGamma B.toGamma
  | 0, _, _, f => rvFormZeroHomToGamma f
  | k + 1, A, B, f =>
    (gammaGroundMeasuredGermEquivGeneric S.toGammaGroundContext.uncountable.le
      S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv
      (Nat.zero_lt_succ k) A.toGamma B.toGamma).symm
      ⟨f.val, by
        obtain ⟨g, hg, he⟩ := f.property
        exact ⟨g, preservesGeneric_toGamma hc S g hg, he⟩⟩

/-- **Remark 5.5.** An isomorphism of objects with `RV`-valued volume forms induces an isomorphism
of their `Γ`-form images in `μVF[k]`. -/
theorem rvFormIso_toGamma {k : ℕ} {A B : RVFormData hc S k} (h : RVFormIso hc hv S A B) :
    Nonempty (GammaGroundMeasuredVFHom S.toGammaGroundContext.uncountable.le
      S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv A.toGamma B.toGamma) :=
  let ⟨f⟩ := h
  ⟨rvFormHomToGamma hc hv S f⟩

/-! ### The Grothendieck ring of HK-bounded `RV`-form objects and `forgetRV` -/

/-- HK-bounded objects with `RV`-valued volume forms of all degrees. -/
abbrev GradedHKBddObj : Type := Σ k, HKBddObj hc S k

/-- Isomorphism of graded HK-bounded `RV`-form objects (within a fixed degree). -/
def gradedHKBddIso (A B : GradedHKBddObj hc S) : Prop :=
  ∃ k, ∃ a b : HKBddObj hc S k, RVFormIso hc hv S a.1 b.1 ∧ A = ⟨k, a⟩ ∧ B = ⟨k, b⟩

/-- Scissor relations of graded HK-bounded `RV`-form objects (within a fixed degree), together
with the identification of the empty objects of all degrees with `0`. -/
def gradedHKBddScissor (A B D E : GradedHKBddObj hc S) : Prop :=
  (∃ k, ∃ a b d e : HKBddObj hc S k, RVFormScissor hc S a.1 b.1 d.1 e.1 ∧
      A = ⟨k, a⟩ ∧ B = ⟨k, b⟩ ∧ D = ⟨k, d⟩ ∧ E = ⟨k, e⟩) ∨
    (∃ k, A = ⟨k, hkBddEmpty hc S k⟩ ∧ B = ⟨0, hkBddEmpty hc S 0⟩ ∧
      D = ⟨0, hkBddEmpty hc S 0⟩ ∧ E = ⟨0, hkBddEmpty hc S 0⟩)

/-- The positive semiring presentation of HK-bounded objects with `RV`-valued volume forms. -/
def hkBddSemiringPresentation : PositiveGrothendieck.Presentation (GradedHKBddObj hc S) where
  iso := gradedHKBddIso hc hv S
  empty := ⟨0, hkBddEmpty hc S 0⟩
  unit := ⟨0, hkBddUnit hc S⟩
  product A B := ⟨A.1 + B.1, hkBddProduct hc S A.2 B.2⟩
  scissor := gradedHKBddScissor hc S

/-- The graded positive Grothendieck semiring of HK-bounded `RV`-form objects. -/
abbrev HKBddPositive : Type := PositiveGrothendieck.KPlus (hkBddSemiringPresentation hc hv S)

/-- The Grothendieck ring of HK-bounded objects with `RV`-valued volume forms: the ring
completion of `HKBddPositive`. -/
abbrev HKBddRing : Type := RingCompletion (HKBddPositive hc hv S)

/-- The class of an HK-bounded `RV`-form object in `HKBddPositive`. -/
def hkBddPositiveClass {k : ℕ} (A : HKBddObj hc S k) : HKBddPositive hc hv S :=
  PositiveGrothendieck.of (hkBddSemiringPresentation hc hv S) ⟨k, A⟩

/-- The class of an HK-bounded `RV`-form object in `HKBddRing`. -/
def hkBddClass {k : ℕ} (A : HKBddObj hc S k) : HKBddRing hc hv S :=
  Algebra.GrothendieckAddGroup.of (hkBddPositiveClass hc hv S A)

instance : CommRing (HKBddRing hc hv S) := inferInstance

theorem hkBddClass_iso {k : ℕ} {A B : HKBddObj hc S k} (h : RVFormIso hc hv S A.1 B.1) :
    hkBddClass hc hv S A = hkBddClass hc hv S B :=
  congrArg Algebra.GrothendieckAddGroup.of
    (PositiveGrothendieck.of_iso (hkBddSemiringPresentation hc hv S) ⟨k, A, B, h, rfl, rfl⟩)

@[simp] theorem hkBddClass_empty (k : ℕ) : hkBddClass hc hv S (hkBddEmpty hc S k) = 0 := by
  let P := hkBddSemiringPresentation hc hv S
  have h := PositiveGrothendieck.of_scissor P (Or.inr ⟨k, rfl, rfl, rfl, rfl⟩)
  have he : PositiveGrothendieck.of P ⟨0, hkBddEmpty hc S 0⟩ = 0 :=
    PositiveGrothendieck.of_empty P
  rw [he, add_zero, add_zero] at h
  change Algebra.GrothendieckAddGroup.of (PositiveGrothendieck.of P ⟨k, hkBddEmpty hc S k⟩) = 0
  rw [h, map_zero]

@[simp] theorem hkBddClass_unit : hkBddClass hc hv S (hkBddUnit hc S) = 1 := by
  rw [hkBddClass, Algebra.GrothendieckAddGroup.one_def]
  exact congrArg Algebra.GrothendieckAddGroup.of
    (PositiveGrothendieck.of_unit (hkBddSemiringPresentation hc hv S))

theorem hkBddClass_product {k l : ℕ} (A : HKBddObj hc S k) (B : HKBddObj hc S l) :
    hkBddClass hc hv S (hkBddProduct hc S A B) =
      hkBddClass hc hv S A * hkBddClass hc hv S B := by
  simp only [hkBddClass, Algebra.GrothendieckAddGroup.of_mul_of]
  exact congrArg Algebra.GrothendieckAddGroup.of
    (PositiveGrothendieck.of_product (hkBddSemiringPresentation hc hv S) ⟨k, A⟩ ⟨l, B⟩)

theorem hkBddClass_scissor {k : ℕ} {A B D E : HKBddObj hc S k}
    (h : RVFormScissor hc S A.1 B.1 D.1 E.1) :
    hkBddClass hc hv S A + hkBddClass hc hv S B =
      hkBddClass hc hv S D + hkBddClass hc hv S E := by
  simpa only [hkBddClass, hkBddPositiveClass, map_add] using
    congrArg Algebra.GrothendieckAddGroup.of
      (PositiveGrothendieck.of_scissor (hkBddSemiringPresentation hc hv S)
        (Or.inl ⟨k, A, B, D, E, h, rfl, rfl, rfl, rfl⟩))

/-- The forgetful semiring homomorphism from HK-bounded `RV`-form objects to `K₊ μVF^bdd[*]`. -/
def forgetRVPositive : HKBddPositive hc hv S →+* BddPositive hc hv S :=
  PositiveGrothendieck.lift (hkBddSemiringPresentation hc hv S)
    { toFun := fun a => bddPositiveClass hc hv S (hkBddToBdd hc S a.2)
      iso := by
        rintro _ _ ⟨k, a, b, h, rfl, rfl⟩
        exact PositiveGrothendieck.of_iso (bddSemiringPresentation hc hv S)
          ⟨k, hkBddToBdd hc S a, hkBddToBdd hc S b, rvFormIso_toGamma hc hv S h, rfl, rfl⟩
      empty := by
        change bddPositiveClass hc hv S (hkBddToBdd hc S (hkBddEmpty hc S 0)) = 0
        have h : hkBddToBdd hc S (hkBddEmpty hc S 0) = bddEmpty hc S 0 :=
          Subtype.ext (RVFormData.toGamma_empty hc S 0)
        rw [h]
        exact PositiveGrothendieck.of_empty (bddSemiringPresentation hc hv S)
      unit := by
        change bddPositiveClass hc hv S (hkBddToBdd hc S (hkBddUnit hc S)) = 1
        have h : hkBddToBdd hc S (hkBddUnit hc S) = bddUnit hc S :=
          Subtype.ext (RVFormData.toGamma_unit hc S)
        rw [h]
        exact PositiveGrothendieck.of_unit (bddSemiringPresentation hc hv S)
      product := fun a b => by
        change bddPositiveClass hc hv S (hkBddToBdd hc S (hkBddProduct hc S a.2 b.2)) = _
        have h : hkBddToBdd hc S (hkBddProduct hc S a.2 b.2) =
            bddProduct hc S (hkBddToBdd hc S a.2) (hkBddToBdd hc S b.2) :=
          Subtype.ext (RVFormData.toGamma_product a.2.1 b.2.1)
        rw [h]
        exact PositiveGrothendieck.of_product (bddSemiringPresentation hc hv S)
          ⟨a.1, hkBddToBdd hc S a.2⟩ ⟨b.1, hkBddToBdd hc S b.2⟩
      scissor := by
        rintro _ _ _ _ (⟨k, a, b, d, e, h, rfl, rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl, rfl⟩)
        · exact PositiveGrothendieck.of_scissor (bddSemiringPresentation hc hv S)
            (Or.inl ⟨k, hkBddToBdd hc S a, hkBddToBdd hc S b, hkBddToBdd hc S d,
              hkBddToBdd hc S e, rvFormScissor_toGamma hc S h, rfl, rfl, rfl, rfl⟩)
        · have hk : hkBddToBdd hc S (hkBddEmpty hc S k) = bddEmpty hc S k :=
            Subtype.ext (RVFormData.toGamma_empty hc S k)
          have h0 : hkBddToBdd hc S (hkBddEmpty hc S 0) = bddEmpty hc S 0 :=
            Subtype.ext (RVFormData.toGamma_empty hc S 0)
          change bddPositiveClass hc hv S (hkBddToBdd hc S (hkBddEmpty hc S k)) +
            bddPositiveClass hc hv S (hkBddToBdd hc S (hkBddEmpty hc S 0)) =
            bddPositiveClass hc hv S (hkBddToBdd hc S (hkBddEmpty hc S 0)) +
            bddPositiveClass hc hv S (hkBddToBdd hc S (hkBddEmpty hc S 0))
          rw [hk, h0]
          exact PositiveGrothendieck.of_scissor (bddSemiringPresentation hc hv S)
            (Or.inr ⟨k, rfl, rfl, rfl, rfl⟩) }

@[simp] theorem forgetRVPositive_class {k : ℕ} (A : HKBddObj hc S k) :
    forgetRVPositive hc hv S (hkBddPositiveClass hc hv S A) =
      bddPositiveClass hc hv S (hkBddToBdd hc S A) :=
  PositiveGrothendieck.lift_of (hkBddSemiringPresentation hc hv S) _ ⟨k, A⟩

/-- **Remark 5.5.** The forgetful ring homomorphism from the Grothendieck ring of HK-bounded
objects with `RV`-valued volume forms to `K^bdd μVF[*]`. -/
def forgetRV : HKBddRing hc hv S →+* BddRing hc hv S :=
  Algebra.GrothendieckAddGroup.liftRingHom
    (Algebra.GrothendieckAddGroup.ofRingHom.comp (forgetRVPositive hc hv S))

@[simp] theorem forgetRV_class {k : ℕ} (A : HKBddObj hc S k) :
    forgetRV hc hv S (hkBddClass hc hv S A) =
      bddClass hc hv S ⟨A.1.toGamma, isBounded_toGamma hc S A.2⟩ := by
  rw [hkBddClass, forgetRV, Algebra.GrothendieckAddGroup.liftRingHom_apply_of,
    RingHom.comp_apply, Algebra.GrothendieckAddGroup.ofRingHom_apply, forgetRVPositive_class]
  rfl

/-- `forgetRV` is the unique ring homomorphism sending `[A]` to `[A.toGamma]`. -/
theorem forgetRV_unique (F : HKBddRing hc hv S →+* BddRing hc hv S)
    (hF : ∀ {k : ℕ} (A : HKBddObj hc S k),
      F (hkBddClass hc hv S A) = bddClass hc hv S ⟨A.1.toGamma, isBounded_toGamma hc S A.2⟩) :
    F = forgetRV hc hv S := by
  apply Algebra.GrothendieckAddGroup.ringHom_ext
  have hpos : F.comp Algebra.GrothendieckAddGroup.ofRingHom =
      (forgetRV hc hv S).comp Algebra.GrothendieckAddGroup.ofRingHom := by
    apply PositiveGrothendieck.hom_ext (hkBddSemiringPresentation hc hv S)
    rintro ⟨k, A⟩
    simp only [RingHom.comp_apply, Algebra.GrothendieckAddGroup.ofRingHom_apply]
    change F (hkBddClass hc hv S A) = forgetRV hc hv S (hkBddClass hc hv S A)
    rw [hF A, forgetRV_class]
  intro a
  exact DFunLike.congr_fun hpos a

end Measured

end SpecializingHK.PaperI.Section5
