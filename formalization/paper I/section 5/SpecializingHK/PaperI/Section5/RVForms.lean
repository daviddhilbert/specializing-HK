import SpecializingHK.PaperI.Section5.Bounded
import Mathlib.Algebra.FreeAlgebra
import Mathlib.GroupTheory.Perm.Fin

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
* because isomorphisms preserve `ω` up to `rv(jac F)` with the exact Jacobian determinant sign,
  swapping `A` of degree `k` and `B` of degree `l` multiplies the form by `rv((-1)^(k*l))`
  (where `rv(-1) ≠ 1` in equicharacteristic zero). Accordingly, the Grothendieck ring
  `HKBddNoncommRing` is presented without imposing commutativity (via `RingCon` on
  `FreeAlgebra ℕ`), where `[A] * [B] = [Z_{-1}]^(k * l) * ([B] * [A])` for the central
  involution `[Z_{-1}]` (`hkBddNegUnit`, the degree-`0` point with form `rv(-1)`).
* the forgetful ring homomorphism `forgetRVNoncomm : HKBddNoncommRing hc hv S →+* BddRing hc hv S`
  sends `[A]` to `[A.toGamma]` and `[Z_{-1}]` to `1` (since `vrv(rv(-1)) = 1`), and factors
  uniquely through the commutative quotient `HKBddRing` (`forgetRV : HKBddRing →+* BddRing`).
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
open SpecialTransformations.Section9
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

/-- The positive Grothendieck semiring presentation of HK-bounded `RV`-form objects
with commutative multiplication imposed. -/
abbrev HKBddPositive : Type := PositiveGrothendieck.KPlus (hkBddSemiringPresentation hc hv S)

/-- The commutative quotient of the Grothendieck ring of HK-bounded `RV`-form objects,
given by the ring completion of `HKBddPositive`. -/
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

/-- The forgetful ring homomorphism on the commutative quotient `HKBddRing`. -/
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

/-! ### Noncommutative positive Grothendieck presentations -/

namespace NoncommPositiveGrothendieck

universe u v

variable {Obj : Type u} (P : PositiveGrothendieck.Presentation Obj)

/-- The defining relations of a positive Grothendieck semiring in the free (noncommutative)
semiring `FreeAlgebra ℕ Obj`: isomorphism, empty, unit, graded product, and scissor relations,
without imposing commutativity of multiplication. -/
inductive Relation : FreeAlgebra ℕ Obj → FreeAlgebra ℕ Obj → Prop
  | iso {a b} : P.iso a b → Relation (FreeAlgebra.ι ℕ a) (FreeAlgebra.ι ℕ b)
  | empty : Relation (FreeAlgebra.ι ℕ P.empty) 0
  | unit : Relation (FreeAlgebra.ι ℕ P.unit) 1
  | product (a b) : Relation (FreeAlgebra.ι ℕ a * FreeAlgebra.ι ℕ b)
      (FreeAlgebra.ι ℕ (P.product a b))
  | scissor {a b c d} : P.scissor a b c d →
      Relation (FreeAlgebra.ι ℕ a + FreeAlgebra.ι ℕ b)
        (FreeAlgebra.ι ℕ c + FreeAlgebra.ι ℕ d)

/-- The ring congruence generated by `Relation P` on `FreeAlgebra ℕ Obj`. -/
def congruence : RingCon (FreeAlgebra ℕ Obj) := ringConGen (Relation P)

/-- The noncommutative positive Grothendieck semiring of `P`. -/
abbrev KPlus : Type u := (congruence P).Quotient

/-- The quotient semiring homomorphism from `FreeAlgebra ℕ Obj` to `KPlus P`. -/
def quotientHom : FreeAlgebra ℕ Obj →+* KPlus P := (congruence P).mk'

/-- The class of an object in `KPlus P`. -/
def of (a : Obj) : KPlus P := quotientHom P (FreeAlgebra.ι ℕ a)

theorem quotient_relation {p q : FreeAlgebra ℕ Obj} (h : Relation P p q) :
    quotientHom P p = quotientHom P q :=
  (congruence P).eq.mpr (RingConGen.Rel.of p q h)

theorem of_iso {a b : Obj} (h : P.iso a b) : of P a = of P b :=
  quotient_relation P (Relation.iso h)

@[simp] theorem of_empty : of P P.empty = 0 :=
  (quotient_relation P Relation.empty).trans (map_zero (quotientHom P))

@[simp] theorem of_unit : of P P.unit = 1 :=
  (quotient_relation P Relation.unit).trans (map_one (quotientHom P))

theorem of_product (a b : Obj) : of P (P.product a b) = of P a * of P b :=
  (quotient_relation P (Relation.product a b)).symm.trans (map_mul (quotientHom P) _ _)

theorem of_scissor {a b c d : Obj} (h : P.scissor a b c d) :
    of P a + of P b = of P c + of P d :=
  (map_add (quotientHom P) _ _).symm.trans
    ((quotient_relation P (Relation.scissor h)).trans (map_add (quotientHom P) _ _))

section Universal

variable {R : Type v} [Semiring R]

/-- A multiplicative scissor invariant into an arbitrary (not necessarily commutative) semiring. -/
structure Invariant where
  toFun : Obj → R
  iso : ∀ {a b}, P.iso a b → toFun a = toFun b
  empty : toFun P.empty = 0
  unit : toFun P.unit = 1
  product : ∀ a b, toFun (P.product a b) = toFun a * toFun b
  scissor : ∀ {a b c d}, P.scissor a b c d → toFun a + toFun b = toFun c + toFun d

namespace Invariant

@[ext] theorem ext {f g : Invariant P (R := R)} (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f
  cases g
  congr
  exact funext h

end Invariant

/-- Evaluation of `FreeAlgebra ℕ Obj` at an invariant into any semiring `R`. -/
def evaluate (f : Invariant P (R := R)) : FreeAlgebra ℕ Obj →+* R :=
  (FreeAlgebra.lift ℕ f.toFun).toRingHom

theorem evaluate_respects (f : Invariant P (R := R)) :
    congruence P ≤ RingCon.ker (evaluate P f) := by
  apply RingCon.ringConGen_le.mpr
  intro p q h
  change evaluate P f p = evaluate P f q
  cases h with
  | iso h => simpa only [evaluate, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, FreeAlgebra.lift_ι_apply]
      using f.iso h
  | empty => simpa only [evaluate, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      FreeAlgebra.lift_ι_apply, map_zero] using f.empty
  | unit => simpa only [evaluate, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      FreeAlgebra.lift_ι_apply, map_one] using f.unit
  | product a b =>
    simpa only [evaluate, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
      FreeAlgebra.lift_ι_apply] using (f.product a b).symm
  | scissor h =>
    simpa only [evaluate, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add,
      FreeAlgebra.lift_ι_apply] using f.scissor h

/-- Universal lift of a scissor invariant into any (possibly noncommutative) semiring. -/
def lift (f : Invariant P (R := R)) : KPlus P →+* R :=
  (congruence P).lift (evaluate P f) (evaluate_respects P f)

@[simp] theorem lift_of (f : Invariant P (R := R)) (a : Obj) : lift P f (of P a) = f.toFun a := by
  simp only [lift, of, quotientHom, RingCon.lift_mk', evaluate, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, FreeAlgebra.lift_ι_apply]

theorem hom_ext {F G : KPlus P →+* R} (h : ∀ a, F (of P a) = G (of P a)) : F = G := by
  let F' : FreeAlgebra ℕ Obj →ₐ[ℕ] R :=
    { toRingHom := F.comp (quotientHom P)
      commutes' := fun n => by simp }
  let G' : FreeAlgebra ℕ Obj →ₐ[ℕ] R :=
    { toRingHom := G.comp (quotientHom P)
      commutes' := fun n => by simp }
  have halg : F' = G' := FreeAlgebra.hom_ext (funext h)
  apply RingHom.ext
  intro z
  obtain ⟨p, rfl⟩ := (congruence P).mk'_surjective z
  exact congrArg (fun φ : FreeAlgebra ℕ Obj →ₐ[ℕ] R => φ p) halg

/-- Restrict a semiring homomorphism out of `KPlus P` to an invariant on objects. -/
def restrict (F : KPlus P →+* R) : Invariant P (R := R) where
  toFun a := F (of P a)
  iso h := congrArg F (of_iso P h)
  empty := by rw [of_empty, map_zero]
  unit := by rw [of_unit, map_one]
  product a b := by rw [of_product, map_mul]
  scissor h := by simpa only [map_add] using congrArg F (of_scissor P h)

/-- Universal property of the noncommutative positive Grothendieck semiring over arbitrary
semirings. -/
def universalEquiv : Invariant P (R := R) ≃ (KPlus P →+* R) where
  toFun := lift P
  invFun := restrict P
  left_inv f := by apply Invariant.ext; intro a; exact lift_of P f a
  right_inv F := by apply hom_ext P; intro a; exact lift_of P (restrict P F) a

end Universal

/-- The canonical quotient semiring homomorphism to the commutative presentation
`PositiveGrothendieck.KPlus P`. -/
def toComm : KPlus P →+* PositiveGrothendieck.KPlus P :=
  lift P
    { toFun := PositiveGrothendieck.of P
      iso := fun h => PositiveGrothendieck.of_iso P h
      empty := PositiveGrothendieck.of_empty P
      unit := PositiveGrothendieck.of_unit P
      product := fun a b => PositiveGrothendieck.of_product P a b
      scissor := fun h => PositiveGrothendieck.of_scissor P h }

@[simp] theorem toComm_of (a : Obj) : toComm P (of P a) = PositiveGrothendieck.of P a :=
  lift_of P _ a

theorem toComm_surjective : Function.Surjective (toComm P) := by
  intro y
  obtain ⟨p, rfl⟩ := (PositiveGrothendieck.congruence P).mk'_surjective y
  induction p using MvPolynomial.induction_on with
  | C n =>
    refine ⟨(n : KPlus P), ?_⟩
    have hC : (MvPolynomial.C n : MvPolynomial Obj ℕ) = (n : MvPolynomial Obj ℕ) :=
      map_natCast (MvPolynomial.C : ℕ →+* MvPolynomial Obj ℕ) n
    change (toComm P) (n : KPlus P) = PositiveGrothendieck.quotientHom P (MvPolynomial.C n)
    rw [hC, map_natCast, map_natCast]
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, ?_⟩
    change (toComm P) (a + b) = PositiveGrothendieck.quotientHom P (p + q)
    rw [RingHom.map_add, RingHom.map_add, ha, hb]
    rfl
  | mul_X p a hp =>
    obtain ⟨x, hx⟩ := hp
    refine ⟨x * of P a, ?_⟩
    change (toComm P) (x * of P a) =
      PositiveGrothendieck.quotientHom P (p * (MvPolynomial.X a : MvPolynomial Obj ℕ))
    rw [RingHom.map_mul, RingHom.map_mul, hx, toComm_of]
    rfl

end NoncommPositiveGrothendieck

/-! ### The noncommutative Grothendieck ring of HK-bounded `RV`-form objects -/

section NoncommMeasured

variable (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (S : PaperBase M)

/-- The noncommutative positive Grothendieck semiring of HK-bounded objects with `RV`-valued
volume forms, presented without imposing commutativity of products. -/
abbrev HKBddNoncommPositive : Type :=
  NoncommPositiveGrothendieck.KPlus (hkBddSemiringPresentation hc hv S)

/-- **Remark 5.5.** The Grothendieck ring of HK-bounded objects with `RV`-valued volume forms,
built without imposing commutativity: the group completion of `HKBddNoncommPositive`. -/
abbrev HKBddNoncommRing : Type :=
  Algebra.GrothendieckAddGroup (HKBddNoncommPositive hc hv S)

/-- The class of an HK-bounded `RV`-form object in `HKBddNoncommPositive`. -/
def hkBddNoncommPositiveClass {k : ℕ} (A : HKBddObj hc S k) : HKBddNoncommPositive hc hv S :=
  NoncommPositiveGrothendieck.of (hkBddSemiringPresentation hc hv S) ⟨k, A⟩

/-- The class of an HK-bounded `RV`-form object in `HKBddNoncommRing`. -/
def hkBddNoncommClass {k : ℕ} (A : HKBddObj hc S k) : HKBddNoncommRing hc hv S :=
  Algebra.GrothendieckAddGroup.of (hkBddNoncommPositiveClass hc hv S A)

instance : Ring (HKBddNoncommRing hc hv S) := inferInstance

theorem hkBddNoncommClass_iso {k : ℕ} {A B : HKBddObj hc S k} (h : RVFormIso hc hv S A.1 B.1) :
    hkBddNoncommClass hc hv S A = hkBddNoncommClass hc hv S B :=
  congrArg Algebra.GrothendieckAddGroup.of
    (NoncommPositiveGrothendieck.of_iso (hkBddSemiringPresentation hc hv S)
      ⟨k, A, B, h, rfl, rfl⟩)

@[simp] theorem hkBddNoncommClass_empty (k : ℕ) :
    hkBddNoncommClass hc hv S (hkBddEmpty hc S k) = 0 := by
  let P := hkBddSemiringPresentation hc hv S
  have h := NoncommPositiveGrothendieck.of_scissor P (Or.inr ⟨k, rfl, rfl, rfl, rfl⟩)
  have he : NoncommPositiveGrothendieck.of P ⟨0, hkBddEmpty hc S 0⟩ = 0 :=
    NoncommPositiveGrothendieck.of_empty P
  rw [he, add_zero, add_zero] at h
  change Algebra.GrothendieckAddGroup.of
    (NoncommPositiveGrothendieck.of P ⟨k, hkBddEmpty hc S k⟩) = 0
  rw [h, map_zero]

@[simp] theorem hkBddNoncommClass_unit :
    hkBddNoncommClass hc hv S (hkBddUnit hc S) = 1 := by
  rw [hkBddNoncommClass, Algebra.GrothendieckAddGroup.one_def]
  exact congrArg Algebra.GrothendieckAddGroup.of
    (NoncommPositiveGrothendieck.of_unit (hkBddSemiringPresentation hc hv S))

theorem hkBddNoncommClass_product {k l : ℕ} (A : HKBddObj hc S k) (B : HKBddObj hc S l) :
    hkBddNoncommClass hc hv S (hkBddProduct hc S A B) =
      hkBddNoncommClass hc hv S A * hkBddNoncommClass hc hv S B := by
  simp only [hkBddNoncommClass, Algebra.GrothendieckAddGroup.of_mul_of]
  exact congrArg Algebra.GrothendieckAddGroup.of
    (NoncommPositiveGrothendieck.of_product (hkBddSemiringPresentation hc hv S) ⟨k, A⟩ ⟨l, B⟩)

theorem hkBddNoncommClass_scissor {k : ℕ} {A B D E : HKBddObj hc S k}
    (h : RVFormScissor hc S A.1 B.1 D.1 E.1) :
    hkBddNoncommClass hc hv S A + hkBddNoncommClass hc hv S B =
      hkBddNoncommClass hc hv S D + hkBddNoncommClass hc hv S E := by
  simpa only [hkBddNoncommClass, hkBddNoncommPositiveClass, map_add] using
    congrArg Algebra.GrothendieckAddGroup.of
      (NoncommPositiveGrothendieck.of_scissor (hkBddSemiringPresentation hc hv S)
        (Or.inl ⟨k, A, B, D, E, h, rfl, rfl, rfl, rfl⟩))

/-- Universal lift of a scissor invariant out of `HKBddNoncommRing` into any (possibly
noncommutative) ring `R`. -/
def hkBddNoncommRing_lift {R : Type*} [Ring R]
    (f : NoncommPositiveGrothendieck.Invariant (hkBddSemiringPresentation hc hv S) (R := R)) :
    HKBddNoncommRing hc hv S →+* R :=
  Algebra.GrothendieckAddGroup.liftRingHom
    (NoncommPositiveGrothendieck.lift (hkBddSemiringPresentation hc hv S) f)

@[simp] theorem hkBddNoncommRing_lift_class {R : Type*} [Ring R]
    (f : NoncommPositiveGrothendieck.Invariant (hkBddSemiringPresentation hc hv S) (R := R))
    {k : ℕ} (A : HKBddObj hc S k) :
    hkBddNoncommRing_lift hc hv S f (hkBddNoncommClass hc hv S A) = f.toFun ⟨k, A⟩ := by
  rw [hkBddNoncommClass, hkBddNoncommRing_lift, Algebra.GrothendieckAddGroup.liftRingHom_apply_of]
  exact NoncommPositiveGrothendieck.lift_of (hkBddSemiringPresentation hc hv S) f ⟨k, A⟩

theorem hkBddNoncommRing_hom_ext {R : Type*} [Ring R]
    {F G : HKBddNoncommRing hc hv S →+* R}
    (h : ∀ {k : ℕ} (A : HKBddObj hc S k),
      F (hkBddNoncommClass hc hv S A) = G (hkBddNoncommClass hc hv S A)) :
    F = G := by
  apply Algebra.GrothendieckAddGroup.ringHom_ext
  have hpos : F.comp Algebra.GrothendieckAddGroup.ofRingHom =
      G.comp Algebra.GrothendieckAddGroup.ofRingHom := by
    apply NoncommPositiveGrothendieck.hom_ext (hkBddSemiringPresentation hc hv S)
    rintro ⟨k, A⟩
    exact h A
  intro a
  exact DFunLike.congr_fun hpos a

/-- The canonical quotient semiring homomorphism from `HKBddNoncommPositive` to its commutative
quotient `HKBddPositive`. -/
def hkBddNoncommToCommPositive :
    HKBddNoncommPositive hc hv S →+* HKBddPositive hc hv S :=
  NoncommPositiveGrothendieck.toComm (hkBddSemiringPresentation hc hv S)

@[simp] theorem hkBddNoncommToCommPositive_class {k : ℕ} (A : HKBddObj hc S k) :
    hkBddNoncommToCommPositive hc hv S (hkBddNoncommPositiveClass hc hv S A) =
      hkBddPositiveClass hc hv S A :=
  NoncommPositiveGrothendieck.toComm_of (hkBddSemiringPresentation hc hv S) ⟨k, A⟩

/-- The canonical surjective quotient ring homomorphism from `HKBddNoncommRing` to its
commutative quotient `HKBddRing`. -/
def hkBddNoncommToComm : HKBddNoncommRing hc hv S →+* HKBddRing hc hv S :=
  Algebra.GrothendieckAddGroup.liftRingHom
    (Algebra.GrothendieckAddGroup.ofRingHom.comp (hkBddNoncommToCommPositive hc hv S))

@[simp] theorem hkBddNoncommToComm_class {k : ℕ} (A : HKBddObj hc S k) :
    hkBddNoncommToComm hc hv S (hkBddNoncommClass hc hv S A) =
      hkBddClass hc hv S A := by
  rw [hkBddNoncommClass, hkBddNoncommToComm, Algebra.GrothendieckAddGroup.liftRingHom_apply_of,
    RingHom.comp_apply, Algebra.GrothendieckAddGroup.ofRingHom_apply,
    hkBddNoncommToCommPositive_class]
  rfl

theorem hkBddNoncommToComm_surjective :
    Function.Surjective (hkBddNoncommToComm hc hv S) := by
  intro y
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of y
  obtain ⟨a', ha'⟩ := NoncommPositiveGrothendieck.toComm_surjective
    (hkBddSemiringPresentation hc hv S) a
  obtain ⟨b', hb'⟩ := NoncommPositiveGrothendieck.toComm_surjective
    (hkBddSemiringPresentation hc hv S) b
  refine ⟨Algebra.GrothendieckAddGroup.of a' - Algebra.GrothendieckAddGroup.of b', ?_⟩
  rw [map_sub, hkBddNoncommToComm, Algebra.GrothendieckAddGroup.liftRingHom_apply_of,
    Algebra.GrothendieckAddGroup.liftRingHom_apply_of, RingHom.comp_apply, RingHom.comp_apply,
    Algebra.GrothendieckAddGroup.ofRingHom_apply, Algebra.GrothendieckAddGroup.ofRingHom_apply]
  exact congrArg₂ (· - ·) (congrArg Algebra.GrothendieckAddGroup.of ha')
    (congrArg Algebra.GrothendieckAddGroup.of hb')

/-- The forgetful semiring homomorphism from `HKBddNoncommPositive` to `K₊ μVF^bdd[*]`. -/
def forgetRVNoncommPositive :
    HKBddNoncommPositive hc hv S →+* BddPositive hc hv S :=
  (forgetRVPositive hc hv S).comp (hkBddNoncommToCommPositive hc hv S)

@[simp] theorem forgetRVNoncommPositive_class {k : ℕ} (A : HKBddObj hc S k) :
    forgetRVNoncommPositive hc hv S (hkBddNoncommPositiveClass hc hv S A) =
      bddPositiveClass hc hv S (hkBddToBdd hc S A) := by
  rw [forgetRVNoncommPositive, RingHom.comp_apply, hkBddNoncommToCommPositive_class,
    forgetRVPositive_class]

/-- **Remark 5.5.** The forgetful ring homomorphism from the Grothendieck ring
`HKBddNoncommRing` of HK-bounded objects with `RV`-valued volume forms to `K^bdd μVF[*]`. -/
def forgetRVNoncomm : HKBddNoncommRing hc hv S →+* BddRing hc hv S :=
  (forgetRV hc hv S).comp (hkBddNoncommToComm hc hv S)

@[simp] theorem forgetRVNoncomm_class {k : ℕ} (A : HKBddObj hc S k) :
    forgetRVNoncomm hc hv S (hkBddNoncommClass hc hv S A) =
      bddClass hc hv S ⟨A.1.toGamma, isBounded_toGamma hc S A.2⟩ := by
  rw [forgetRVNoncomm, RingHom.comp_apply, hkBddNoncommToComm_class, forgetRV_class]

/-- `forgetRVNoncomm` factors through the commutative quotient `HKBddRing` (since the target
`K^bdd μVF[*]` is commutative and `vrv(rv(-1)) = 1`). -/
theorem forgetRVNoncomm_factors :
    forgetRVNoncomm hc hv S = (forgetRV hc hv S).comp (hkBddNoncommToComm hc hv S) :=
  rfl

/-- `forgetRVNoncomm` is the unique ring homomorphism sending `[A]` to `[A.toGamma]`. -/
theorem forgetRVNoncomm_unique (F : HKBddNoncommRing hc hv S →+* BddRing hc hv S)
    (hF : ∀ {k : ℕ} (A : HKBddObj hc S k),
      F (hkBddNoncommClass hc hv S A) =
        bddClass hc hv S ⟨A.1.toGamma, isBounded_toGamma hc S A.2⟩) :
    F = forgetRVNoncomm hc hv S :=
  hkBddNoncommRing_hom_ext hc hv S fun A => (hF A).trans (forgetRVNoncomm_class hc hv S A).symm

end NoncommMeasured

/-! ### Bijections with linear `VF`-component -/

section LinearBijections

variable (hc : CanonicalStructure.IsCanonical (M := M))

/-- Any everywhere-defined `GammaGroundBijection` between mixed spaces of the same `VF`-degree is
a `GammaGroundEssentialVFMap` with empty complements. -/
def gammaGroundEssentialVFMapOfBijection [TopologicalSpace (VF M)]
    {ground : GammaParameters.Base (M := M)} {n r s : ℕ}
    {A : GammaGroundDefSet hc ground (rawMixedSpace (M := M) n r)}
    {B : GammaGroundDefSet hc ground (rawMixedSpace (M := M) n s)}
    (e : GammaGroundBijection A B) :
    GammaGroundEssentialVFMap A B where
  source := A
  target := B
  source_subset _ h := h
  target_subset _ h := h
  source_small := by
    have h : (A.sdiff A).carrier = ∅ := Set.sdiff_self
    rw [h, DiamondIntegral.Section2.vfDimension_empty]
    exact WithBot.bot_lt_coe n
  target_small := by
    have h : (B.sdiff B).carrier = ∅ := Set.sdiff_self
    rw [h, DiamondIntegral.Section2.vfDimension_empty]
    exact WithBot.bot_lt_coe n
  map := e.map
  bijective := e.bijective

/-- If a `GammaGroundMap` between mixed spaces acts on the `VF`-coordinates by a linear map `L`,
then at every independent point its mixed `VF`-Jacobian is `(LinearMap.toMatrix' L).det`. -/
theorem hasMixedVFJacobianAt_of_vfLinear [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) {n r s : ℕ}
    {A : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) n r)}
    {B : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) n s)}
    (f : GammaGroundMap A B)
    (L : (Fin n → VF M) →ₗ[VF M] (Fin n → VF M))
    (hL : ∀ p : A, (f p).val.1 = L p.val.1)
    (p : A) (hp : AlgebraicIndependent (vfParameterField S.toGammaGroundContext.base.real) p.val.1) :
    HasMixedVFJacobianAt f p (LinearMap.toMatrix' L).det := by
  obtain ⟨_, _, ⟨ρ, hρ⟩, _⟩ := gammaGround_differentiable_of_independent
    S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
    S.toGammaGroundContext.small_real hv f p hp
  have hchart : IsVFChartAt f p (fun x => L x) := by
    refine ⟨ρ, fun x hx => ?_⟩
    obtain ⟨ha, hEq⟩ := hρ x hx
    have hsnd := congrArg Prod.snd hEq
    exact ⟨ha, Prod.ext (hL ⟨(x, p.val.2), ha⟩) hsnd⟩
  have hder : HasVFDerivativeAt (fun x : Fin n → VF M => L x) p.val.1 L := by
    simpa only [add_zero] using hasVFDerivativeAt_affine L 0 p.val.1
  exact ⟨fun x => L x, hchart, hder.hasJacobianAt⟩

/-- A definable bijection between `RV`-form objects whose `VF`-component is a linear map `L`
induces an `RV`-form isomorphism whenever it preserves the `RV`-forms up to `rv(det L)`. -/
theorem rvFormIso_of_vfLinear [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) {k : ℕ} {A B : RVFormData hc S k}
    (e : GammaGroundBijection A.domain B.domain)
    (L : (Fin k → VF M) →ₗ[VF M] (Fin k → VF M))
    (hL : ∀ p : A.domain, (e.map p).val.1 = L p.val.1)
    (hform : ∀ p : A.domain,
      rvFormValue A.form p =
        rvFormValue B.form (e.map p) * RVOperations.rvHom (LinearMap.toMatrix' L).det) :
    RVFormIso hc hv S A B := by
  cases k with
  | zero =>
    have hdet : (LinearMap.toMatrix' L).det = 1 := Matrix.det_isEmpty
    refine ⟨⟨e, fun p => ?_⟩⟩
    simpa only [hdet, map_one, mul_one] using hform p
  | succ n =>
    let f : GammaGroundEssentialVFMap A.domain B.domain :=
      gammaGroundEssentialVFMapOfBijection hc e
    have hf : f.PreservesGeneric RVOperations.rvHom (rvFormWeight A) (rvFormWeight B) := by
      intro p hp
      exact ⟨(LinearMap.toMatrix' L).det,
        hasMixedVFJacobianAt_of_vfLinear hc hv S e.map L hL p hp, hform p⟩
    exact ⟨⟨f.genericEquiv S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
      S.toGammaGroundContext.small_real hv (Nat.zero_lt_succ n), ⟨f, hf, rfl⟩⟩⟩

/-- A definable bijection between `Γ`-measured `VF`-objects that fixes the `VF`-coordinates
identically and preserves the `Γ`-form induces an isomorphism in `μVF[k]`. -/
def gammaMeasuredVFHom_of_vfId [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) {k : ℕ} {A B : Obj hc S k}
    (e : GammaGroundBijection A.domain B.domain)
    (hid : ∀ p : A.domain, (e.map p).val.1 = p.val.1)
    (hform : ∀ p : A.domain, gammaGroundFormValue A.form p = gammaGroundFormValue B.form (e.map p)) :
    GammaGroundMeasuredVFHom S.toGammaGroundContext.uncountable.le
      S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv A B := by
  cases k with
  | zero =>
    exact ⟨e, hform⟩
  | succ n =>
    let f : GammaGroundEssentialVFMap A.domain B.domain :=
      gammaGroundEssentialVFMapOfBijection hc e
    have hf : f.PreservesGeneric Values.vfValueHom
        (gammaGroundMeasuredVFWeight A) (gammaGroundMeasuredVFWeight B) := by
      intro p hp
      have hJ : HasMixedVFJacobianAt e.map p 1 := by
        simpa only [LinearMap.toMatrix'_id, Matrix.det_one] using
          hasMixedVFJacobianAt_of_vfLinear hc hv S e.map LinearMap.id hid p hp
      refine ⟨1, hJ, ?_⟩
      change (gammaGroundFormValue A.form p).val =
        (gammaGroundFormValue B.form (e.map p)).val * Values.vfValueHom 1
      rw [map_one, mul_one, hform p]
    exact (gammaGroundMeasuredGermEquivGeneric S.toGammaGroundContext.uncountable.le
      S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv
      (Nat.zero_lt_succ n) A B).symm
      ⟨f.genericEquiv S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
        S.toGammaGroundContext.small_real hv (Nat.zero_lt_succ n), ⟨f, hf, rfl⟩⟩

end LinearBijections

/-! ### The orientation sign `rv(-1)` and graded-commutativity in `HKBddNoncommRing` -/

section OrientationSign

variable (hc : CanonicalStructure.IsCanonical (M := M))

/-- The unit `rv(-1) ∈ RV^×`. -/
def rvNegOneUnit : (CanonicalRV.RVSort M)ˣ :=
  Units.mk0 (RVOperations.rvHom (-1 : VF M))
    ((RVOperations.rv_ne_zero (-1 : VF M)).mpr (neg_ne_zero.mpr one_ne_zero))

@[simp] theorem rvNegOneUnit_val :
    (rvNegOneUnit (M := M) : CanonicalRV.RVSort M) = RVOperations.rvHom (-1 : VF M) := rfl

@[simp] theorem rvNegOneUnit_mul_self :
    rvNegOneUnit (M := M) * rvNegOneUnit (M := M) = 1 := by
  apply Units.ext
  change RVOperations.rvHom (-1 : VF M) * RVOperations.rvHom (-1 : VF M) = 1
  rw [← map_mul, neg_mul_neg, one_mul, map_one]

@[simp] theorem rvUnitValueHom_rvNegOneUnit :
    rvUnitValueHom (rvNegOneUnit (M := M)) = 1 := by
  apply Subtype.ext
  change Values.vrv (RVOperations.rvHom (-1 : VF M)) = (1 : Γ M).val
  have hsq : Values.vrv (RVOperations.rvHom (-1 : VF M)) *
      Values.vrv (RVOperations.rvHom (-1 : VF M)) = 1 := by
    rw [← RVOperations.vrv_mul, ← map_mul, neg_mul_neg, one_mul, map_one, RVOperations.vrv_one]
  let g : Γ M := rvUnitValueHom (rvNegOneUnit (M := M))
  have hg : g * g = 1 := Subtype.ext (by
    rw [Values.gamma_val_mul, Values.gamma_val_one]
    exact hsq)
  rcases lt_trichotomy g 1 with hlt | heq | hgt
  · exfalso
    have h1 : g * g < 1 * 1 := mul_lt_mul_of_lt_of_lt hlt hlt
    rw [hg, one_mul] at h1
    exact lt_irrefl _ h1
  · exact congrArg Subtype.val heq
  · exfalso
    have h1 : 1 * 1 < g * g := mul_lt_mul_of_lt_of_lt hgt hgt
    rw [hg, one_mul] at h1
    exact lt_irrefl _ h1

/-- In equicharacteristic `(0, 0)`, `rv(-1) ≠ 1` in `RV` (since `1 - (-1) = 2` has valuation `1`). -/
theorem rvHom_neg_one_ne_one (h00 : M ⊨ Axioms.ACVF00) :
    RVOperations.rvHom (-1 : VF M) ≠ 1 := by
  intro h
  have hrv : _root_.RVCalc.rv (Values.presentationValuation (M := M)) (-1 : VF M) =
      _root_.RVCalc.rv (Values.presentationValuation (M := M)) (1 : VF M) := by
    have h1 := CanonicalRV.equiv_rv (Values.presentationValuation (M := M))
      Values.presentation_compatible (-1 : VF M)
    have h2 := CanonicalRV.equiv_rv (Values.presentationValuation (M := M))
      Values.presentation_compatible (1 : VF M)
    apply (CanonicalRV.equiv (Values.presentationValuation (M := M))
      Values.presentation_compatible).injective
    exact h1.trans (h.trans (RVOperations.rv_one.symm.trans h2.symm))
  have hlt := (_root_.RVCalc.rv_eq_iff (v := Values.presentationValuation (M := M))
    (neg_ne_zero.mpr one_ne_zero) one_ne_zero).mp hrv
  have hsub : ((-1 : VF M) - 1) = -((2 : ℕ) : VF M) := by
    norm_num
  rw [hsub, Valuation.map_neg, Valuation.map_neg, map_one] at hlt
  have h2 : Values.presentationValuation (M := M) ((2 : ℕ) : VF M) = 1 :=
    Barycentre.natCast_value_one Values.presentationValuation Values.presentation_compatible
      h00 2 (by decide)
  rw [h2] at hlt
  exact lt_irrefl _ hlt

/-- The constant map `rv(-1)` into `RV^×` (`rawRVUnitSpace 1`) on any definable set. -/
def rvUnitNegOneMap (S : Set M) {P : Space LRV M} (A : DefSet P S) :
    Map A (DefSet.univ (rawRVUnitSpace (M := M) 1) S) := by
  let F (_ : P.Index → M) : Fin 1 → M := fun _ => iRv (iVFNeg iVFOne)
  have hF : S.DefinableMap LRV F := by
    intro _
    have h1 : S.DefinableFun LRV (fun _ : P.Index → M => (iVFOne : M)) :=
      (Set.DefinableFun.of_empty
        (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfOne)).comp
          (show S.DefinableMap LRV (fun _ : P.Index → M => Fin.elim0) from fun i => i.elim0)
    have hneg : S.DefinableFun LRV (fun _ : P.Index → M => (iVFNeg iVFOne : M)) :=
      (Set.DefinableFun.of_empty
        (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfNeg)).comp
          (show S.DefinableMap LRV (fun z : P.Index → M => ![iVFOne]) from fun i => by
            fin_cases i; exact h1)
    exact (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
        (show S.DefinableMap LRV (fun z : P.Index → M => ![iVFNeg iVFOne]) from fun i => by
          fin_cases i; exact hneg)
  have hcode : rvUnitValues (M := M) (fun _ : Fin 1 => rvNegOneUnit (M := M)) =
      fun _ : Fin 1 => iRv (iVFNeg iVFOne) := by
    funext _
    rfl
  have hdom (c : P.domain) : F c.val ∈ (rawRVUnitSpace (M := M) 1).domain :=
    ⟨fun _ => rvNegOneUnit (M := M), hcode⟩
  refine Map.ofCodes A (fun _ => fun _ : Fin 1 => rvNegOneUnit (M := M)) F hF hdom ?_
  intro c
  exact rvUnitValues_injective ((rvUnitValues_decode _).trans hcode.symm)

/-- The constant `rv(-1)` `RV^×`-valued volume form. -/
def gammaGroundRVNegOneForm {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    (A : GammaGroundDefSet hc ground Q) : GammaGroundRVForm hc ground A :=
  GammaGroundMap.ofGlobal A (GammaGroundDefSet.univ hc ground (rawRVUnitSpace (M := M) 1))
    (rvUnitNegOneMap ground.real (DefSet.univ Q ground.real)) (fun _ => Set.mem_univ _)

@[simp] theorem gammaGroundRVNegOneForm_unitValue {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    (A : GammaGroundDefSet hc ground Q) (a : A) :
    rvFormUnitValue (gammaGroundRVNegOneForm A) a = rvNegOneUnit (M := M) := rfl

@[simp] theorem gammaGroundRVNegOneForm_value {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    (A : GammaGroundDefSet hc ground Q) (a : A) :
    rvFormValue (gammaGroundRVNegOneForm A) a = RVOperations.rvHom (-1 : VF M) := rfl

theorem GammaGroundRVForm.toGamma_negOne {hc : CanonicalStructure.IsCanonical (M := M)}
    {Q : Space LRV M} {ground : GammaParameters.Base (M := M)}
    (A : GammaGroundDefSet hc ground Q) :
    GammaGroundRVForm.toGamma (gammaGroundRVNegOneForm A) = gammaGroundOneForm A := by
  apply GammaGroundMap.ext
  intro a
  apply Subtype.ext
  exact rvUnitValueHom_rvNegOneUnit

/-- The degree-`0` point with constant `RV`-valued volume form `rv(-1)`. -/
def RVFormData.negUnit (S : PaperBase M) : RVFormData hc S 0 where
  arity := 0
  domain := GammaGroundDefSet.univ hc S.toGammaGroundContext.base (rawMixedSpace 0 0)
  finite _ := Set.Subsingleton.finite (fun _ _ _ _ => funext (fun i => i.elim0))
  form := gammaGroundRVNegOneForm _

theorem isHKBounded_negUnit (S : PaperBase M) : IsHKBounded hc S (RVFormData.negUnit hc S) := by
  refine ⟨1, S.valueSubgroup.one_mem, fun z => ⟨fun i => i.elim0, fun j => j.elim0, ?_⟩⟩
  change (1 : Γ M) ≤ rvUnitValueHom (rvNegOneUnit (M := M))
  rw [rvUnitValueHom_rvNegOneUnit]

/-- The degree-`0` HK-bounded sign object `(pt, rv(-1))`. -/
def hkBddNegUnit (S : PaperBase M) : HKBddObj hc S 0 :=
  ⟨RVFormData.negUnit hc S, isHKBounded_negUnit hc S⟩

theorem hkBddNegUnit_toGamma (S : PaperBase M) :
    (hkBddNegUnit hc S).1.toGamma = (hkBddUnit hc S).1.toGamma := by
  simp only [hkBddNegUnit, hkBddUnit, RVFormData.negUnit, RVFormData.unit, RVFormData.toGamma,
    GammaGroundRVForm.toGamma_negOne, GammaGroundRVForm.toGamma_one]

/-- The degree-`0` sign object `(pt, rv(-1))` is NOT isomorphic to the unit `(pt, 1)` in
`RVFormIso`, because `rv(-1) ≠ 1` in equicharacteristic `(0, 0)`. -/
theorem hkBddNegUnit_not_iso_unit [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) :
    ¬ RVFormIso hc hv S (hkBddNegUnit hc S).1 (hkBddUnit hc S).1 := by
  rintro ⟨f⟩
  let pt : (hkBddNegUnit hc S).1.domain := ⟨(Fin.elim0, Fin.elim0), Set.mem_univ _⟩
  exact rvHom_neg_one_ne_one S.model00 (f.preserves pt)

/-- Under `forgetRVNoncomm`, the sign class `[Z_{-1}]` maps to `1` (since `vrv(rv(-1)) = 1`). -/
@[simp] theorem forgetRVNoncomm_negUnit [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) :
    forgetRVNoncomm hc hv S (hkBddNoncommClass hc hv S (hkBddNegUnit hc S)) = 1 := by
  rw [forgetRVNoncomm_class]
  have h : (⟨(hkBddNegUnit hc S).1.toGamma, isBounded_toGamma hc S (hkBddNegUnit hc S).2⟩ :
      BddObj hc S 0) = bddUnit hc S :=
    Subtype.ext ((hkBddNegUnit_toGamma hc S).trans (RVFormData.toGamma_unit hc S))
  rw [h, bddClass_unit]

/-- The sign class `[Z_{-1}]` is an involution in `HKBddNoncommRing`: `[Z_{-1}]^2 = 1`. -/
@[simp] theorem hkBddNoncommClass_negUnit_sq [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) :
    (hkBddNoncommClass hc hv S (hkBddNegUnit hc S)) ^ 2 = 1 := by
  rw [sq, ← hkBddNoncommClass_product, ← hkBddNoncommClass_unit hc hv S]
  apply hkBddNoncommClass_iso
  let Z := hkBddNegUnit hc S
  let U := hkBddUnit hc S
  have hsub : ∀ p : (Z.1.product Z.1).domain, p.val ∈ U.1.domain.carrier := fun _ => Set.mem_univ _
  let e : GammaGroundBijection (Z.1.product Z.1).domain U.1.domain :=
    { map := GammaGroundMap.ofGlobal (Z.1.product Z.1).domain U.1.domain
        (Map.id (DefSet.univ (rawMixedSpace (M := M) 0 0) S.toGammaGroundContext.base.real))
        (fun _ => Set.mem_univ _)
      bijective := ⟨fun a b h => by
          apply Subtype.ext
          exact Prod.ext (funext fun i => i.elim0) (funext fun j => j.elim0),
        fun b => ⟨⟨(Fin.elim0, Fin.elim0),
            (mem_gammaGroundMixedProductDomain _ _ _).mpr ⟨Set.mem_univ _, Set.mem_univ _⟩⟩,
          Subtype.ext (Prod.ext (funext fun i => i.elim0) (funext fun j => j.elim0))⟩⟩ }
  refine ⟨⟨e, fun p => ?_⟩⟩
  change rvFormValue (Z.1.product Z.1).form p = 1
  rw [rvFormValue, RVFormData.product_unitValue]
  exact congrArg Units.val (rvNegOneUnit_mul_self (M := M))

/-! #### Block-swap permutation and signed graded-commutativity -/

private def blockSwapPerm (k l : ℕ) : Equiv.Perm (Fin (k + l)) :=
  (finRotate (k + l)) ^ l

private theorem finRotate_pow_apply_val (n m : ℕ) (j : Fin n) :
    ((finRotate n ^ m) j).val = (j.val + m) % n := by
  cases n with
  | zero => exact j.elim0
  | succ n' =>
    induction m with
    | zero =>
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq, add_zero, Nat.mod_eq_of_lt j.isLt]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have h1 : (finRotate (n' + 1) ((finRotate (n' + 1) ^ m) j)).val =
          (((finRotate (n' + 1) ^ m) j).val + 1) % (n' + 1) := by
        by_cases hlast : ((finRotate (n' + 1) ^ m) j).val = n'
        · have heq : (finRotate (n' + 1) ^ m) j = Fin.last n' := Fin.ext hlast
          rw [heq, finRotate_last, Fin.val_zero, Fin.val_last, Nat.mod_self]
        · have hlt : ((finRotate (n' + 1) ^ m) j).val < n' :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ((finRotate (n' + 1) ^ m) j).isLt) hlast
          have hne : (finRotate (n' + 1) ^ m) j ≠ Fin.last n' := fun h => hlast (congrArg Fin.val h)
          rw [coe_finRotate_of_ne_last hne, Nat.mod_eq_of_lt (Nat.succ_lt_succ hlt)]
      rw [h1, ih, Nat.mod_add_mod, add_assoc]

private theorem blockSwapPerm_apply_val (k l : ℕ) (i : Fin (k + l)) :
    (blockSwapPerm k l i).val = (i.val + l) % (k + l) :=
  finRotate_pow_apply_val (k + l) l i

private theorem blockSwapPerm_castAdd (k l : ℕ) (i : Fin k) :
    blockSwapPerm k l (Fin.castAdd l i) = Fin.cast (add_comm l k) (Fin.natAdd l i) := by
  apply Fin.ext
  rw [blockSwapPerm_apply_val, Fin.val_castAdd, Fin.val_cast, Fin.val_natAdd, add_comm i.val l]
  exact Nat.mod_eq_of_lt (by omega)

private theorem blockSwapPerm_natAdd (k l : ℕ) (j : Fin l) :
    blockSwapPerm k l (Fin.natAdd k j) = Fin.cast (add_comm l k) (Fin.castAdd k j) := by
  apply Fin.ext
  rw [blockSwapPerm_apply_val, Fin.val_natAdd, Fin.val_cast, Fin.val_castAdd]
  have he : k + j.val + l = j.val + (k + l) := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem sign_blockSwapPerm (k l : ℕ) :
    Equiv.Perm.sign (blockSwapPerm k l) = (-1) ^ (k * l) := by
  rw [blockSwapPerm, map_pow, sign_finRotate, ← pow_mul]
  cases l with
  | zero => simp
  | succ l' =>
    have hsub : k + (l' + 1) - 1 = k + l' := by omega
    rw [hsub, add_mul, pow_add]
    have heven : Even (l' * (l' + 1)) := Nat.even_mul_succ_self l'
    rw [heven.neg_one_pow, mul_one]

/-- The linear block-swap map on `Fin (k + l) → VF M` corresponding to `(a, b) ↦ (b, a)`. -/
private def blockSwapLinear (k l : ℕ) :
    (Fin (k + l) → VF M) →ₗ[VF M] (Fin (k + l) → VF M) where
  toFun x i := x ((blockSwapPerm k l).symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem blockSwapLinear_det (k l : ℕ) :
    (LinearMap.toMatrix' (blockSwapLinear (M := M) k l)).det = (-1 : VF M) ^ (k * l) := by
  let σ : Equiv.Perm (Fin (k + l)) := (blockSwapPerm k l)⁻¹
  have hmat : LinearMap.toMatrix' (blockSwapLinear (M := M) k l) =
      (1 : Matrix (Fin (k + l)) (Fin (k + l)) (VF M)).submatrix σ id := by
    ext i j
    simp only [LinearMap.toMatrix'_apply, blockSwapLinear, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, Pi.single_apply, σ, Equiv.Perm.inv_def,
      eq_comm]
  rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one]
  change ((Equiv.Perm.sign (blockSwapPerm k l)⁻¹ : ℤˣ) : VF M) = (-1 : VF M) ^ (k * l)
  rw [Equiv.Perm.sign_inv, sign_blockSwapPerm]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

private def mixedSwapEquiv (k l r s : ℕ) :
    (rawMixedSpace (M := M) (k + l) (r + s)).Carrier ≃
      (rawMixedSpace (M := M) (l + k) (s + r)).Carrier where
  toFun p :=
    (fun i => p.1 ((blockSwapPerm k l).symm (Fin.cast (add_comm l k) i)),
     fun j => p.2 ((blockSwapPerm r s).symm (Fin.cast (add_comm s r) j)))
  invFun q :=
    (fun i => q.1 (Fin.cast (add_comm k l) (blockSwapPerm k l i)),
     fun j => q.2 (Fin.cast (add_comm r s) (blockSwapPerm r s j)))
  left_inv p := by
    apply Prod.ext <;> funext i <;> simp
  right_inv q := by
    apply Prod.ext <;> funext i <;> simp

omit hM in
private theorem mixedSwap_vf_castAdd {k l r s : ℕ}
    (p : (rawMixedSpace (M := M) (k + l) (r + s)).Carrier) (j : Fin l) :
    (mixedSwapEquiv (M := M) k l r s p).1 (Fin.castAdd k j) = p.1 (Fin.natAdd k j) := by
  show p.1 ((blockSwapPerm k l).symm (Fin.cast (add_comm l k) (Fin.castAdd k j))) = _
  rw [← blockSwapPerm_natAdd k l j, Equiv.symm_apply_apply]

omit hM in
private theorem mixedSwap_vf_natAdd {k l r s : ℕ}
    (p : (rawMixedSpace (M := M) (k + l) (r + s)).Carrier) (i : Fin k) :
    (mixedSwapEquiv (M := M) k l r s p).1 (Fin.natAdd l i) = p.1 (Fin.castAdd l i) := by
  show p.1 ((blockSwapPerm k l).symm (Fin.cast (add_comm l k) (Fin.natAdd l i))) = _
  rw [← blockSwapPerm_castAdd k l i, Equiv.symm_apply_apply]

omit hM in
private theorem mixedSwap_rv_castAdd {k l r s : ℕ}
    (p : (rawMixedSpace (M := M) (k + l) (r + s)).Carrier) (j : Fin s) :
    (mixedSwapEquiv (M := M) k l r s p).2 (Fin.castAdd r j) = p.2 (Fin.natAdd r j) := by
  show p.2 ((blockSwapPerm r s).symm (Fin.cast (add_comm s r) (Fin.castAdd r j))) = _
  rw [← blockSwapPerm_natAdd r s j, Equiv.symm_apply_apply]

omit hM in
private theorem mixedSwap_rv_natAdd {k l r s : ℕ}
    (p : (rawMixedSpace (M := M) (k + l) (r + s)).Carrier) (i : Fin r) :
    (mixedSwapEquiv (M := M) k l r s p).2 (Fin.natAdd s i) = p.2 (Fin.castAdd s i) := by
  show p.2 ((blockSwapPerm r s).symm (Fin.cast (add_comm s r) (Fin.natAdd s i))) = _
  rw [← blockSwapPerm_castAdd r s i, Equiv.symm_apply_apply]

private def mixedSwapAmbientMap (R : Set M) (k l r s : ℕ) :
    Map (DefSet.univ (rawMixedSpace (M := M) (k + l) (r + s)) R)
      (DefSet.univ (rawMixedSpace (M := M) (l + k) (s + r)) R) := by
  let idxMap : (Fin (l + k) ⊕ Fin (s + r)) → (Fin (k + l) ⊕ Fin (r + s)) :=
    Sum.map (fun i => (blockSwapPerm k l).symm (Fin.cast (add_comm l k) i))
      (fun j => (blockSwapPerm r s).symm (Fin.cast (add_comm s r) j))
  let F (z : Fin (k + l) ⊕ Fin (r + s) → M) : Fin (l + k) ⊕ Fin (s + r) → M := z ∘ idxMap
  have hF : R.DefinableMap LRV F := fun idx => Set.DefinableFun.proj LRV (i := idxMap idx)
  have hcode (c : (rawMixedSpace (M := M) (k + l) (r + s)).domain) :
      mixedValues (M := M) (mixedSwapEquiv (M := M) k l r s
        ((rawMixedSpace (M := M) (k + l) (r + s)).decode c)) = F c.val := by
    funext idx
    cases idx with
    | inl i =>
      exact congrFun (mixedValues_decode c) (.inl ((blockSwapPerm k l).symm (Fin.cast (add_comm l k) i)))
    | inr j =>
      exact congrFun (mixedValues_decode c) (.inr ((blockSwapPerm r s).symm (Fin.cast (add_comm s r) j)))
  have hdom (c : (rawMixedSpace (M := M) (k + l) (r + s)).domain) :
      F c.val ∈ (rawMixedSpace (M := M) (l + k) (s + r)).domain := by
    let q := mixedSwapEquiv (M := M) k l r s ((rawMixedSpace (M := M) (k + l) (r + s)).decode c)
    exact ⟨⟨q.1, funext fun i => congrFun (hcode c) (.inl i)⟩,
      ⟨q.2, funext fun j => congrFun (hcode c) (.inr j)⟩⟩
  refine Map.ofCodes _ (mixedSwapEquiv (M := M) k l r s) F hF hdom ?_
  intro c
  exact mixedValues_injective ((mixedValues_decode _).trans (hcode c).symm)

private def castDegreeHKBdd {S : PaperBase M} {m n : ℕ} (h : m = n) (C : HKBddObj hc S m) :
    HKBddObj hc S n :=
  h ▸ C

private theorem hkBddNoncommClass_castDegree [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) {m n : ℕ} (h : m = n) (C : HKBddObj hc S m) :
    hkBddNoncommClass hc hv S (castDegreeHKBdd hc h C) = hkBddNoncommClass hc hv S C := by
  cases h
  rfl

private def rvFormRescaleNegOne {S : PaperBase M} {k : ℕ} (A : RVFormData hc S k) :
    RVFormData hc S k where
  arity := A.arity
  domain := A.domain
  finite := A.finite
  form := GammaGroundRVForm.mul (gammaGroundRVNegOneForm A.domain) A.form

private theorem isHKBounded_rescaleNegOne {S : PaperBase M} {k : ℕ} {A : RVFormData hc S k}
    (hA : IsHKBounded hc S A) : IsHKBounded hc S (rvFormRescaleNegOne hc A) := by
  obtain ⟨γ, hγ, h⟩ := hA
  refine ⟨γ, hγ, fun z => ⟨(h z).1, (h z).2.1, ?_⟩⟩
  change γ ≤ rvUnitValueHom (rvNegOneUnit (M := M) * rvFormUnitValue A.form z)
  rw [map_mul, rvUnitValueHom_rvNegOneUnit, one_mul]
  exact (h z).2.2

private theorem rvFormIso_castDegree_right [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) {m n : ℕ} (h : m = n)
    {A : RVFormData hc S m} {B : RVFormData hc S n}
    (e : GammaGroundBijection A.domain B.domain)
    (L : (Fin m → VF M) →ₗ[VF M] (Fin m → VF M))
    (hL : ∀ p : A.domain, (e.map p).val.1 ∘ Fin.cast h = L p.val.1)
    (hform : ∀ p : A.domain,
      rvFormValue A.form p =
        rvFormValue B.form (e.map p) * RVOperations.rvHom (LinearMap.toMatrix' L).det) :
    RVFormIso hc hv S A (h.symm ▸ B) := by
  cases h
  exact rvFormIso_of_vfLinear hc hv S e L hL hform

private theorem castDegreeHKBdd_fst {S : PaperBase M} {m n : ℕ} (h : m = n) (C : HKBddObj hc S m) :
    (castDegreeHKBdd hc h C).1 = h ▸ C.1 := by
  cases h
  rfl

private theorem rvFormProduct_unpack_eq {S : PaperBase M} {k l : ℕ}
    (A : RVFormData hc S k) (B : RVFormData hc S l) (p : (A.product B).domain) :
    (rvFormProductLeft A B p).val = (p.val.1 ∘ Fin.castAdd l, p.val.2 ∘ Fin.castAdd B.arity) ∧
    (rvFormProductRight A B p).val = (p.val.1 ∘ Fin.natAdd k, p.val.2 ∘ Fin.natAdd A.arity) := by
  have hpp : (gammaGroundMixedPack A.domain B.domain
      (gammaGroundMixedUnpack A.domain B.domain p)).val = p.val := by
    have := (gammaGroundMixedPack A.domain B.domain).toImage.apply_inverse
      ((gammaGroundMixedPack A.domain B.domain).toImage_bijective
        (gammaGroundMixedPack_injective A.domain B.domain)) p
    exact congrArg Subtype.val this
  have hpa : (vfAppend (gammaGroundMixedUnpack A.domain B.domain p).val.1.1
        (gammaGroundMixedUnpack A.domain B.domain p).val.2.1,
      rvAppend (gammaGroundMixedUnpack A.domain B.domain p).val.1.2
        (gammaGroundMixedUnpack A.domain B.domain p).val.2.2) = p.val := hpp
  constructor
  · change (gammaGroundMixedUnpack A.domain B.domain p).val.1 = _
    apply Prod.ext
    · funext i
      have hi := congrFun (congrArg Prod.fst hpa) (Fin.castAdd l i)
      simpa only [vfAppend, Fin.append_left, Function.comp_apply] using hi
    · funext j
      have hj := congrFun (congrArg Prod.snd hpa) (Fin.castAdd B.arity j)
      simpa only [rvAppend, Fin.append_left, Function.comp_apply] using hj
  · change (gammaGroundMixedUnpack A.domain B.domain p).val.2 = _
    apply Prod.ext
    · funext i
      have hi := congrFun (congrArg Prod.fst hpa) (Fin.natAdd k i)
      simpa only [vfAppend, Fin.append_right, Function.comp_apply] using hi
    · funext j
      have hj := congrFun (congrArg Prod.snd hpa) (Fin.natAdd A.arity j)
      simpa only [rvAppend, Fin.append_right, Function.comp_apply] using hj

private theorem hkBddNoncommClass_negUnit_mul [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) {k : ℕ} (A : HKBddObj hc S k) :
    hkBddNoncommClass hc hv S (hkBddNegUnit hc S) * hkBddNoncommClass hc hv S A =
      hkBddNoncommClass hc hv S ⟨rvFormRescaleNegOne hc A.1, isHKBounded_rescaleNegOne hc A.2⟩ := by
  rw [← hkBddNoncommClass_product]
  let Z := hkBddNegUnit hc S
  let R : HKBddObj hc S k := ⟨rvFormRescaleNegOne hc A.1, isHKBounded_rescaleNegOne hc A.2⟩
  rw [← hkBddNoncommClass_castDegree hc hv S (Nat.zero_add k).symm R]
  apply hkBddNoncommClass_iso
  rw [castDegreeHKBdd_fst]
  have hright_val (p : (Z.1.product A.1).domain) :
      (rvFormProductRight Z.1 A.1 p).val = (p.val.1 ∘ Fin.natAdd 0, p.val.2 ∘ Fin.natAdd 0) :=
    (rvFormProduct_unpack_eq hc Z.1 A.1 p).2
  let e : GammaGroundBijection (Z.1.product A.1).domain R.1.domain :=
    { map := rvFormProductRight Z.1 A.1
      bijective := by
        constructor
        · intro p q hpq
          have h1 := congrArg (fun z : A.1.domain => z.val) hpq
          rw [hright_val p, hright_val q] at h1
          apply Subtype.ext
          apply Prod.ext
          · funext i
            have hi : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add k) i) := Fin.ext (by simp)
            rw [hi]
            exact congrFun (congrArg Prod.fst h1) _
          · funext j
            have hj : j = Fin.natAdd 0 (Fin.cast (Nat.zero_add A.1.arity) j) := Fin.ext (by simp)
            rw [hj]
            exact congrFun (congrArg Prod.snd h1) _
        · intro b
          let p0 : (Z.1.domain.prod A.1.domain) :=
            ⟨((Fin.elim0, Fin.elim0), b.val), Set.mem_univ _, b.property⟩
          let p : (Z.1.product A.1).domain := (gammaGroundMixedPack Z.1.domain A.1.domain).toImage p0
          refine ⟨p, ?_⟩
          have hunp : gammaGroundMixedUnpack Z.1.domain A.1.domain p = p0 :=
            (gammaGroundMixedPack Z.1.domain A.1.domain).toImage.inverse_apply
              ((gammaGroundMixedPack Z.1.domain A.1.domain).toImage_bijective
                (gammaGroundMixedPack_injective Z.1.domain A.1.domain)) p0
          apply Subtype.ext
          change (gammaGroundMixedUnpack Z.1.domain A.1.domain p).val.2 = b.val
          rw [hunp] }
  refine rvFormIso_castDegree_right hc hv S (Nat.zero_add k) e LinearMap.id (fun p => ?_) (fun p => ?_)
  · funext i
    change (e.map p).val.1 (Fin.cast (Nat.zero_add k) i) = p.val.1 i
    rw [congrArg Prod.fst (hright_val p)]
    exact congrArg p.val.1 (Fin.ext (by simp))
  · rw [LinearMap.toMatrix'_id, Matrix.det_one, map_one, mul_one]
    change rvFormValue (Z.1.product A.1).form p =
      rvFormValue (rvFormRescaleNegOne hc A.1).form (e.map p)
    rw [rvFormValue, RVFormData.product_unitValue, rvFormValue]
    rfl

/-- **Signed graded-commutativity in `HKBddNoncommRing`.** Swapping two HK-bounded `RV`-form
objects of degrees `k` and `l` multiplies their product by `[Z_{-1}]^(k * l)`, where
`Z_{-1} = (pt, rv(-1))` (`hkBddNegUnit`). -/
theorem hkBddNoncommClass_product_swap [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) {k l : ℕ} (A : HKBddObj hc S k) (B : HKBddObj hc S l) :
    hkBddNoncommClass hc hv S A * hkBddNoncommClass hc hv S B =
      (hkBddNoncommClass hc hv S (hkBddNegUnit hc S)) ^ (k * l) *
        (hkBddNoncommClass hc hv S B * hkBddNoncommClass hc hv S A) := by
  let AB := (hkBddProduct hc S A B).1
  let BA := (hkBddProduct hc S B A).1
  have hmem_swap : ∀ p : AB.domain,
      mixedSwapEquiv (M := M) k l A.1.arity B.1.arity p.val ∈ BA.domain.carrier := by
    intro p
    have hp := (mem_gammaGroundMixedProductDomain A.1.domain B.1.domain p.val).mp p.property
    refine (mem_gammaGroundMixedProductDomain B.1.domain A.1.domain _).mpr ⟨?_, ?_⟩
    · convert hp.2 using 1
      apply Prod.ext
      · funext j; exact mixedSwap_vf_castAdd p.val j
      · funext j; exact mixedSwap_rv_castAdd p.val j
    · convert hp.1 using 1
      apply Prod.ext
      · funext i; exact mixedSwap_vf_natAdd p.val i
      · funext i; exact mixedSwap_rv_natAdd p.val i
  have hmem_inv : ∀ q : BA.domain,
      (mixedSwapEquiv (M := M) k l A.1.arity B.1.arity).symm q.val ∈ AB.domain.carrier := by
    intro q
    have hq := (mem_gammaGroundMixedProductDomain B.1.domain A.1.domain q.val).mp q.property
    refine (mem_gammaGroundMixedProductDomain A.1.domain B.1.domain _).mpr ⟨?_, ?_⟩
    · convert hq.2 using 1
      apply Prod.ext
      · funext i
        change q.val.1 (Fin.cast (add_comm k l) (blockSwapPerm k l (Fin.castAdd l i))) = _
        rw [blockSwapPerm_castAdd]; simp
      · funext i
        change q.val.2 (Fin.cast (add_comm A.1.arity B.1.arity)
          (blockSwapPerm A.1.arity B.1.arity (Fin.castAdd B.1.arity i))) = _
        rw [blockSwapPerm_castAdd]; simp
    · convert hq.1 using 1
      apply Prod.ext
      · funext j
        change q.val.1 (Fin.cast (add_comm k l) (blockSwapPerm k l (Fin.natAdd k j))) = _
        rw [blockSwapPerm_natAdd]; simp
      · funext j
        change q.val.2 (Fin.cast (add_comm A.1.arity B.1.arity)
          (blockSwapPerm A.1.arity B.1.arity (Fin.natAdd A.1.arity j))) = _
        rw [blockSwapPerm_natAdd]; simp
  let e : GammaGroundBijection AB.domain BA.domain :=
    { map := GammaGroundMap.ofGlobal AB.domain BA.domain
        (mixedSwapAmbientMap S.toGammaGroundContext.base.real k l A.1.arity B.1.arity)
        hmem_swap
      bijective := by
        constructor
        · intro p q hpq
          exact Subtype.ext ((mixedSwapEquiv (M := M) k l A.1.arity B.1.arity).injective
            (congrArg Subtype.val hpq))
        · intro q
          refine ⟨⟨(mixedSwapEquiv (M := M) k l A.1.arity B.1.arity).symm q.val, hmem_inv q⟩, ?_⟩
          exact Subtype.ext ((mixedSwapEquiv (M := M) k l A.1.arity B.1.arity).apply_symm_apply q.val) }
  have hvf : ∀ p : AB.domain,
      (e.map p).val.1 ∘ Fin.cast (add_comm k l) = blockSwapLinear (M := M) k l p.val.1 := by
    intro p
    funext i
    change p.val.1 ((blockSwapPerm k l).symm (Fin.cast (add_comm l k) (Fin.cast (add_comm k l) i))) =
      p.val.1 ((blockSwapPerm k l).symm i)
    simp
  have hform_eq (p : AB.domain) :
      rvFormValue AB.form p = rvFormValue BA.form (e.map p) := by
    have hAB := rvFormProduct_unpack_eq hc A.1 B.1 p
    have hBA := rvFormProduct_unpack_eq hc B.1 A.1 (e.map p)
    have hL : rvFormProductLeft A.1 B.1 p = rvFormProductRight B.1 A.1 (e.map p) := by
      apply Subtype.ext
      rw [hAB.1, hBA.2]
      apply Prod.ext
      · funext i; exact (mixedSwap_vf_natAdd p.val i).symm
      · funext i; exact (mixedSwap_rv_natAdd p.val i).symm
    have hR : rvFormProductRight A.1 B.1 p = rvFormProductLeft B.1 A.1 (e.map p) := by
      apply Subtype.ext
      rw [hAB.2, hBA.1]
      apply Prod.ext
      · funext j; exact (mixedSwap_vf_castAdd p.val j).symm
      · funext j; exact (mixedSwap_rv_castAdd p.val j).symm
    change rvFormValue (A.1.product B.1).form p = rvFormValue (B.1.product A.1).form (e.map p)
    rw [rvFormValue, rvFormValue, RVFormData.product_unitValue, RVFormData.product_unitValue,
      hL, hR, Units.val_mul, Units.val_mul, mul_comm]
  have hZpow : ∀ m : ℕ,
      (hkBddNoncommClass hc hv S (hkBddNegUnit hc S)) ^ m =
        if Even m then 1 else hkBddNoncommClass hc hv S (hkBddNegUnit hc S) := by
    intro m
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hev : Even (r + r) := ⟨r, rfl⟩
      simp only [hev, ↓reduceIte]
      rw [← two_mul, pow_mul, hkBddNoncommClass_negUnit_sq, one_pow]
    · have hnev : ¬ Even (2 * r + 1) := Nat.not_even_iff_odd.mpr ⟨r, rfl⟩
      simp only [hnev, ↓reduceIte]
      rw [pow_succ, pow_mul, hkBddNoncommClass_negUnit_sq, one_pow, one_mul]
  rw [hZpow (k * l)]
  by_cases hev : Even (k * l)
  · simp only [hev, ↓reduceIte]
    rw [one_mul, ← hkBddNoncommClass_product, ← hkBddNoncommClass_product]
    rw [← hkBddNoncommClass_castDegree hc hv S (add_comm k l).symm (hkBddProduct hc S B A)]
    apply hkBddNoncommClass_iso
    rw [castDegreeHKBdd_fst]
    refine rvFormIso_castDegree_right hc hv S (add_comm k l) e (blockSwapLinear k l) hvf fun p => ?_
    rw [blockSwapLinear_det, hev.neg_one_pow, map_one, mul_one]
    exact hform_eq p
  · simp only [hev, ↓reduceIte]
    rw [← hkBddNoncommClass_product, ← hkBddNoncommClass_product,
      hkBddNoncommClass_negUnit_mul]
    let R : HKBddObj hc S (l + k) :=
      ⟨rvFormRescaleNegOne hc BA, isHKBounded_rescaleNegOne hc (hkBddProduct hc S B A).2⟩
    rw [← hkBddNoncommClass_castDegree hc hv S (add_comm k l).symm R]
    apply hkBddNoncommClass_iso
    rw [castDegreeHKBdd_fst]
    refine rvFormIso_castDegree_right hc hv S (add_comm k l) e (blockSwapLinear k l) hvf fun p => ?_
    have hodd : Odd (k * l) := Nat.not_even_iff_odd.mp hev
    rw [blockSwapLinear_det, hodd.neg_one_pow]
    change rvFormValue AB.form p =
      (RVOperations.rvHom (-1 : VF M) * rvFormValue BA.form (e.map p)) *
        RVOperations.rvHom (-1 : VF M)
    rw [mul_comm (RVOperations.rvHom (-1 : VF M)), mul_assoc, ← map_mul, neg_mul_neg, one_mul,
      map_one, mul_one]
    exact hform_eq p

/-- Homogeneous classes of degrees `k` and `l` with `k * l` even commute in `HKBddNoncommRing`. -/
theorem hkBddNoncommClass_comm_of_even [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) {k l : ℕ} (h : Even (k * l))
    (A : HKBddObj hc S k) (B : HKBddObj hc S l) :
    Commute (hkBddNoncommClass hc hv S A) (hkBddNoncommClass hc hv S B) := by
  change hkBddNoncommClass hc hv S A * hkBddNoncommClass hc hv S B =
    hkBddNoncommClass hc hv S B * hkBddNoncommClass hc hv S A
  rw [hkBddNoncommClass_product_swap hc hv S A B]
  obtain ⟨r, hr⟩ := h
  rw [hr, ← two_mul, pow_mul, hkBddNoncommClass_negUnit_sq, one_pow, one_mul]

/-- The orientation sign class `[Z_{-1}]` lies in the center of `HKBddNoncommRing`. -/
theorem hkBddNoncommClass_negUnit_central [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) (x : HKBddNoncommRing hc hv S) :
    Commute (hkBddNoncommClass hc hv S (hkBddNegUnit hc S)) x := by
  let z := hkBddNoncommClass hc hv S (hkBddNegUnit hc S)
  change Commute z x
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
  have hpos : ∀ u : HKBddNoncommPositive hc hv S, Commute z (Algebra.GrothendieckAddGroup.of u) := by
    intro u
    obtain ⟨p, rfl⟩ := (NoncommPositiveGrothendieck.congruence
      (hkBddSemiringPresentation hc hv S)).mk'_surjective u
    induction p using FreeAlgebra.induction with
    | grade0 r =>
      have hnat : NoncommPositiveGrothendieck.quotientHom (hkBddSemiringPresentation hc hv S)
          (algebraMap ℕ _ r) = (r : HKBddNoncommPositive hc hv S) := by
        simpa only [Algebra.algebraMap_eq_smul_one, nsmul_eq_mul, mul_one] using
          map_natCast (NoncommPositiveGrothendieck.quotientHom (hkBddSemiringPresentation hc hv S)) r
      change Commute z (Algebra.GrothendieckAddGroup.of
        (NoncommPositiveGrothendieck.quotientHom (hkBddSemiringPresentation hc hv S)
          (algebraMap ℕ _ r)))
      rw [hnat, ← Algebra.GrothendieckAddGroup.ofRingHom_apply, map_natCast]
      exact Nat.commute_cast z r
    | grade1 g =>
      obtain ⟨k, A⟩ := g
      exact hkBddNoncommClass_comm_of_even hc hv S (by simp) (hkBddNegUnit hc S) A
    | mul p q hp hq =>
      change Commute z (Algebra.GrothendieckAddGroup.of
        (NoncommPositiveGrothendieck.quotientHom (hkBddSemiringPresentation hc hv S) (p * q)))
      rw [map_mul, ← Algebra.GrothendieckAddGroup.of_mul_of]
      exact hp.mul_right hq
    | add p q hp hq =>
      change Commute z (Algebra.GrothendieckAddGroup.of
        (NoncommPositiveGrothendieck.quotientHom (hkBddSemiringPresentation hc hv S) (p + q)))
      rw [map_add, map_add]
      exact hp.add_right hq
  exact (hpos a).sub_right (hpos b)

end OrientationSign

end SpecializingHK.PaperI.Section5
