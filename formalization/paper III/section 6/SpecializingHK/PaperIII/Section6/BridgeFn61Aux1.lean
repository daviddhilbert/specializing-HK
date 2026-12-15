import SpecializingHK.PaperIII.Section6.Spec61
import SpecializingHK.PaperIII.Section3.UltraAuxIntegral
import SpecializingHK.PaperIII.Section3.FamilyKRCLaws
import SpecializingHK.PaperIII.Section3.FamilyKRCClosure
import SpecializingHK.PaperI.Section6.Families

/-!
# Paper III, Remark 6.1 (1): auxiliary lemmas for Proposition 3.3 and Corollary 3.4 over `𝕊_{E,ϖ}`

Technical helpers supporting `BridgeFn61.lean`:

* **Root guards and code-volume helpers**: `rootGuard` (conjoining `rootFormula P (Sum.inl 0)` with
  a parameter formula in `Fin (1 + p) ⊕ Fin 0`), its local semantics in pointed and rooted local
  fields, `castVFCode_volL`, and `paramFibreCode_zero_volL`.
* **Additional automorphism-transport lemmas**: `transportSettingFun_affine` (commutation of
  `transportSettingFun` with `Setting.Fun.affine`), `transportKRC_jac` (transport of Jacobian
  classes `Setting.jac`), and inverse transport along `τ.symm` / `Equiv.refl`.
* **Canonical root conjugation for families over `𝕊_{E,ϖ}`**: `settingAtE hc S b` (the setting
  `𝕊_{E,ϖ}⟨b⟩ = (fourierSetting hc S).extendVF b`), a fixed choice of root-conjugation
  automorphism `rootConjAut` that is the identity whenever the root coordinate equals `θ`, and
  the conjugated families `rootConjFun`, `rootConjMat`, `rootConjVec` over `𝕊_ϖ⟨c⟩` together with
  their compatibility with `KRCFamily.RepresentsAt`, ring operations, partial integrals, `InsideOn`,
  integrals, affine maps, and Jacobians.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal Matrix
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section6

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperIII.Section3
open SpecializingHK.PaperIII.Section4 (autVF autGamma transportKRC)
open SpecializingHK.PaperIII.Section4.TransportsAux

/-! ### Root guards and local semantics in `Fin (1 + p) ⊕ Fin 0` -/

section RootGuards

/-- The root formula `P(x_0) = 0` conjoined with a parameter formula `C` in `Fin (1 + p) ⊕ Fin 0`
whose first `VF` variable is the root `ϑ`. -/
def rootGuard {p : ℕ} (P : Polynomial ℤ) (C : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) :
    LRVpt.Formula (Fin (1 + p) ⊕ Fin 0) :=
  rootFormula P (Sum.inl 0) ⊓ C

/-- Conjoining the root formula preserves quantifier-freeness. -/
theorem rootGuard_isQF {p : ℕ} (P : Polynomial ℤ) {C : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)}
    (hC : C.IsQF) : (rootGuard P C).IsQF :=
  (rootFormula_isQF P _).inf hC

/-- Unfolding `rootGuard` in an ambient pointed structure. -/
theorem holds_rootGuard_iff {M : Type} [LRV.Structure M] (ϖ : M) (P : Polynomial ℤ) {p : ℕ}
    (C : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (s : Fin (1 + p) ⊕ Fin 0 → M) :
    Holds ϖ (rootGuard P C) s ↔
      Holds ϖ (rootFormula P (Sum.inl 0)) s ∧ Holds ϖ C s :=
  Formula.realize_inf

/-- A root of `P` satisfies `rootFormula P (Sum.inl 0)` at the front of `Fin.append ![θv] b`. -/
theorem holds_rootFormula_append {M : Type} [LRV.Structure M] {ϖ θ : M} {P : Polynomial ℤ}
    (hθ : IsRootAt ϖ P θ) {p : ℕ} (b : Fin p → VF M) :
    Holds ϖ (rootFormula P (Sum.inl (0 : Fin (1 + p)))) (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) := by
  change (rootFormula P (Sum.inl (0 : Fin (1 + p)))).Realize (M := Pointed M ϖ)
    (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b))
  have h1 : (rootFormula P (0 : Fin 1)).Realize (M := Pointed M ϖ) ![θ] := hθ
  rw [rootFormula, Formula.realize_relabel] at h1 ⊢
  exact h1

/-- In a pointed local field, `rootFormula P (Sum.inl 0)` in `Fin (1 + p) ⊕ Fin q` evaluates `P`
at the `0`-th `VF` coordinate. -/
theorem holdsAt_rootFormula_append_iff (L : PointedLocalField) (P : Polynomial ℤ) {p q : ℕ}
    (b : Fin (1 + p) → L.carrier) (t : Fin q → L.RV) :
    L.HoldsAt (rootFormula P (Sum.inl (0 : Fin (1 + p)))) b t ↔
      P.eval₂ (Int.castRingHom L.carrier) (b 0) = 0 := by
  rw [PointedLocalField.HoldsAt, holds_rootFormula_iff_of_fieldInterpretation
    (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier))]
  change (∃ a : L.carrier, (Sum.inl a : L.K) = Sum.inl (b 0) ∧
    P.eval₂ (Int.castRingHom L.carrier) a = 0) ↔ _
  simp

/-- In a pointed local field, `rootGuard P C` holds at `c` iff `c 0` is a root of `P` and `C`
holds at `c`. -/
theorem holdsAt_rootGuard_iff (L : PointedLocalField) (P : Polynomial ℤ) {p : ℕ}
    (C : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (c : Fin (1 + p) → L.carrier) :
    L.HoldsAt (rootGuard P C) c Fin.elim0 ↔
      P.eval₂ (Int.castRingHom L.carrier) (c 0) = 0 ∧ L.HoldsAt C c Fin.elim0 :=
  Formula.realize_inf.trans (and_congr_left' (holdsAt_rootFormula_append_iff L P c Fin.elim0))

/-- In a rooted local field `T : RootedLocalField P`, `rootGuard P C` holds at
`Fin.append ![T.theta] b` iff `C` holds there. -/
theorem holdsAt_rootGuard_rooted_iff {P : Polynomial ℤ} (T : RootedLocalField P) {p : ℕ}
    (C : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (b : Fin p → T.toPointedLocalField.carrier) :
    T.toPointedLocalField.HoldsAt (rootGuard P C) (Fin.append ![T.theta] b) Fin.elim0 ↔
      T.toPointedLocalField.HoldsAt C (Fin.append ![T.theta] b) Fin.elim0 := by
  rw [holdsAt_rootGuard_iff]
  have h0 : Fin.append ![T.theta] b (0 : Fin (1 + p)) = T.theta := by
    have : (0 : Fin (1 + p)) = Fin.castAdd p (0 : Fin 1) := rfl
    rw [this, Fin.append_left]
    rfl
  rw [h0]
  exact and_iff_right T.root_eq

/-- `Fin.append ![y] Fin.elim0 = ![y]`. -/
theorem append_one_zero {α : Type*} (y : α) :
    Fin.append (![y] : Fin 1 → α) (Fin.elim0 : Fin 0 → α) = ![y] := by
  funext i
  rw [Fin.eq_zero i]
  rfl

/-- `Fin.snoc (Fin.append ![y] Fin.elim0) z = ![y, z]`. -/
theorem snoc_append_one_zero {α : Type*} (y z : α) :
    Fin.snoc (Fin.append (![y] : Fin 1 → α) (Fin.elim0 : Fin 0 → α)) z = ![y, z] := by
  funext i
  fin_cases i <;> rfl

/-- `Fin.append ![c 0] (fun j => c (Fin.natAdd 1 j)) = c`. -/
theorem append_head_tail {α : Type*} {p : ℕ} (c : Fin (1 + p) → α) :
    Fin.append ![c 0] (fun j : Fin p => c (Fin.natAdd 1 j)) = c := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Fin.eq_zero j]; rfl
  · rw [Fin.append_right]

/-- Local volume is invariant under `castVFCode`. -/
theorem castVFCode_volL {p q a b : ℕ} (h : a = b) (c : VFCode p q a) (L : PointedLocalField)
    (u : Fin p → L.carrier) (t : Fin q → L.RV) :
    (castVFCode h c).volL L u t = c.volL L u t := by
  subst h
  rfl

/-- Evaluating a zero-point-coordinate `paramFibreCode` recovers the volume of the original code. -/
theorem paramFibreCode_zero_volL {p k : ℕ} (c : VFCode p 0 (0 + k)) (hcq : c.IsQF)
    (L : PointedLocalField) (u : Fin p → L.carrier) :
    (paramFibreCode c).volL L (Fin.append u Fin.elim0) Fin.elim0 = c.volL L u Fin.elim0 := by
  have h := param_volL_eq_lintegral_fibre c hcq L u
  have hconst : (fun a : Fin 0 → L.carrier =>
      (paramFibreCode c).volL L (Fin.append u a) Fin.elim0) =
      fun _ => (paramFibreCode c).volL L (Fin.append u Fin.elim0) Fin.elim0 := by
    funext a
    rw [Subsingleton.elim a Fin.elim0]
  rw [hconst, lintegral_const, haarPi_univ_zero, mul_one] at h
  exact h.symm

end RootGuards

/-! ### Additional transport lemmas for affine maps and Jacobians -/

section ExtraTransport

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- `transportSettingFun` is additive. -/
theorem transportSettingFun_add {S₁ S₂ : Setting M} (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ} (f g : S₁.Fun n) :
    transportSettingFun τ hS (f + g) =
      transportSettingFun τ hS f + transportSettingFun τ hS g :=
  transportFnRaw_add S₁.hc τ hS f g

/-- `transportSettingFun` along `τ.symm` is a left inverse to `transportSettingFun` along `τ`. -/
theorem transportSettingFun_symm {S₁ S₂ : Setting M} (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ} (f : S₁.Fun n) :
    transportSettingFun τ.symm (image_symm_eq τ hS) (transportSettingFun τ hS f) = f :=
  transportFnRaw_symm S₁.hc τ hS f

/-- Two `RootedLocalField P` structures over the same `PointedLocalField` with equal roots are
equal. -/
theorem rootedLocalField_mk_eq {P : Polynomial ℤ} {L : PointedLocalField}
    {y₁ y₂ : L.carrier} (hy₁ : P.eval₂ (Int.castRingHom L.carrier) y₁ = 0)
    (hy₂ : P.eval₂ (Int.castRingHom L.carrier) y₂ = 0) (h : y₁ = y₂) :
    (⟨L, y₁, hy₁⟩ : RootedLocalField P) = ⟨L, y₂, hy₂⟩ := by
  subst h
  rfl

/-- `transportSettingFun` commutes with `Setting.Fun.affine`. -/
theorem transportSettingFun_affine {S₁ S₂ : Setting M} (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ}
    (Mat : Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ i j, (Mat i j).val ∈ (S₁.C.base : Set M)) (hdet : Mat.det ≠ 0)
    (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S₁.C.base : Set M))
    (f : S₁.Fun n) :
    let Mat' : Matrix (Fin n) (Fin n) (VF M) := Mat.map (autVFRingEquiv τ)
    let w' : Fin n → VF M := fun j => autVF τ (w j)
    let hMat' : ∀ i j, (Mat' i j).val ∈ (S₂.C.base : Set M) :=
      fun i j => hS ▸ Set.mem_image_of_mem τ (hMat i j)
    let hdet' : Mat'.det ≠ 0 := by
      have hd : Mat'.det = autVFRingEquiv τ Mat.det :=
        ((autVFRingEquiv τ).toRingHom.map_det Mat).symm
      rw [hd]
      intro h0
      exact hdet ((autVFRingEquiv τ).injective (h0.trans (autVFRingEquiv τ).map_zero.symm))
    let hw' : ∀ j, (w' j).val ∈ (S₂.C.base : Set M) :=
      fun j => hS ▸ Set.mem_image_of_mem τ (hw j)
    transportSettingFun τ hS (Setting.Fun.affine S₁ Mat hMat hdet w hw f) =
      Setting.Fun.affine S₂ Mat' hMat' hdet' w' hw' (transportSettingFun τ hS f) := by
  intro Mat' w' hMat' hdet' hw'
  refine Setting.Fun.ext fun y' => ?_
  let trans' := S₂.affineTransport Mat' hMat' hdet' w' hw'
  let x' : Fin n → VF M := trans'.pt y'
  have hx'y' : Mat' *ᵥ x' + w' = y' := S₂.affineTransport_pt Mat' hMat' hdet' w' hw' y'
  let y : Fin n → VF M := fun i => autVF' τ.symm (y' i)
  let x : Fin n → VF M := fun i => autVF' τ.symm (x' i)
  have hy' : (fun i => autVF' τ (y i)) = y' := funext fun i => autVF'_symm_apply τ (y' i)
  have hx' : (fun i => autVF' τ (x i)) = x' := funext fun i => autVF'_symm_apply τ (x' i)
  have hxy : Mat *ᵥ x + w = y := by
    funext i
    apply (autVFRingEquiv τ).injective
    have hi := congrFun hx'y' i
    change autVFRingEquiv τ ((∑ j : Fin n, Mat i j * x j) + w i) = autVFRingEquiv τ (y i)
    rw [map_add, map_sum]
    have hsum : (∑ j : Fin n, autVFRingEquiv τ (Mat i j * x j)) =
        ∑ j : Fin n, Mat' i j * x' j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      exact congrArg (Mat' i j * ·) (autVF'_symm_apply τ (x' j))
    rw [hsum]
    exact hi.trans (autVF'_symm_apply τ (y' i)).symm
  have h1 : Agr S₁.hc (Setting.Fun.value S₁ (Setting.Fun.affine S₁ Mat hMat hdet w hw f) y)
      (Setting.Fun.value S₁ f x) :=
    Setting.Fun.affine_value Mat hMat hdet w hw f x y hxy
  have h2 : Agr S₂.hc
      (Setting.Fun.value S₂ (Setting.Fun.affine S₂ Mat' hMat' hdet' w' hw'
        (transportSettingFun τ hS f)) y')
      (Setting.Fun.value S₂ (transportSettingFun τ hS f) x') :=
    Setting.Fun.affine_value Mat' hMat' hdet' w' hw' (transportSettingFun τ hS f) x' y' hx'y'
  have h1' := (transportKRCEquiv_agr_iff S₁.hc τ
    (image_adjoinPt' τ hS y) (image_adjoinPt' τ hS x) _ _).mpr h1
  rw [← transportSettingFun_value τ hS (Setting.Fun.affine S₁ Mat hMat hdet w hw f) y,
    ← transportSettingFun_value τ hS f x, hy', hx'] at h1'
  exact Agr.eq (h1'.trans h2.symm (by rw [Set.union_self]; exact trans'.definable y'))

/-- `transportKRC` sends `S₁.jac a` to `S₂.jac (autVF τ a)`. -/
theorem transportKRC_jac {S₁ S₂ : Setting M} (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M))
    (a : VF M) (ha0 : a ≠ 0) (haS : a.val ∈ (S₁.C.base : Set M)) :
    let a' : VF M := autVF τ a
    let ha'0 : a' ≠ 0 :=
      fun h0 => ha0 ((autVFRingEquiv τ).injective (h0.trans (autVFRingEquiv τ).map_zero.symm))
    let ha'S : a'.val ∈ (S₂.C.base : Set M) := hS ▸ Set.mem_image_of_mem τ haS
    transportKRC S₁.hc τ hS (S₁.jac a ha0 haS) = S₂.jac a' ha'0 ha'S := by
  intro a' ha'0 ha'S
  change transportKRCEquiv S₁.hc τ hS
      (Bounded.toKRC S₁.hc (ModelValueGroup M) (S₁.C.base : Set M)
        (Bounded.cls S₁.hc (Bounded.ptObj S₁.hc (S₁.value_named a ha0 haS)))) =
    Bounded.toKRC S₂.hc (ModelValueGroup M) (S₂.C.base : Set M)
      (Bounded.cls S₂.hc (Bounded.ptObj S₂.hc (S₂.value_named a' ha'0 ha'S)))
  rw [transportKRCEquiv_cls_obj]
  congr 2
  refine Bounded.obj_ext rfl (fun p => ?_) (fun p hA hB => ?_)
  · rw [transportObj_carrier]
    change p ∈ autMixed' τ rfl '' Set.univ ↔ p ∈ Set.univ
    rw [Set.image_univ, (autMixed'_bijective τ rfl).2.range_eq]
  · let q := autMixed' τ.symm rfl p
    have hqp : autMixed' τ rfl q = p := autMixed'_symm_apply τ rfl p
    have hsub : (⟨p, hA⟩ : (transportObj τ hS (Bounded.ptObj S₁.hc (S₁.value_named a ha0 haS))).carrier.carrier) =
        ⟨autMixed' τ rfl q, hqp.symm ▸ hA⟩ := Subtype.ext hqp.symm
    rw [hsub, transportObj_form_value τ hS _ q (Set.mem_univ q)]
    change autGamma' τ ((1 : DiamondIntegral.Section2.Gamma M) * DiamondIntegral.Section2.finiteValue a ha0) =
      (1 : DiamondIntegral.Section2.Gamma M) * DiamondIntegral.Section2.finiteValue a' ha'0
    rw [one_mul, one_mul]
    apply Subtype.ext
    change autGammaTop' τ (DiamondIntegral.Section2.vfValue a) = DiamondIntegral.Section2.vfValue a'
    exact autGammaTop'_vfValue τ a

omit [M ⊨ Axioms.ACVF] in
/-- Image of a set under `Equiv.refl LRV M`. -/
theorem image_equiv_refl (s : Set M) :
    (FirstOrder.Language.Equiv.refl LRV M) '' s = s :=
  Set.image_id s

omit [M ⊨ Axioms.ACVF] in
/-- `autVF` of `Equiv.refl` is the identity. -/
theorem autVF_refl (x : VF M) : autVF (FirstOrder.Language.Equiv.refl LRV M) x = x := rfl

private theorem setting_affine_congr {S : Setting M} {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) (VF M)} (hM : M₁ = M₂)
    {w₁ w₂ : Fin n → VF M} (hw : w₁ = w₂)
    (hM₁ : ∀ i j, (M₁ i j).val ∈ (S.C.base : Set M)) (hdet₁ : M₁.det ≠ 0)
    (hw₁ : ∀ j, (w₁ j).val ∈ (S.C.base : Set M))
    (hM₂ : ∀ i j, (M₂ i j).val ∈ (S.C.base : Set M)) (hdet₂ : M₂.det ≠ 0)
    (hw₂ : ∀ j, (w₂ j).val ∈ (S.C.base : Set M))
    (f : S.Fun n) :
    Setting.Fun.affine S M₁ hM₁ hdet₁ w₁ hw₁ f = Setting.Fun.affine S M₂ hM₂ hdet₂ w₂ hw₂ f := by
  subst hM; subst hw; rfl

end ExtraTransport

/-! ### The setting `𝕊_{E,ϖ}⟨b⟩` and canonical root conjugation -/

/-- The setting `𝕊_{E,ϖ}⟨b⟩` obtained by extending `fourierSetting hc S` by `b : Fin p → VF M`. -/
abbrev settingAtE {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    {p : ℕ} (b : Fin p → VF M) : Setting M :=
  (fourierSetting hc S).extendVF b

section RootConj

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hU hθ S in
private theorem exists_rootConjAut_aux {p : ℕ} (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    ∃ τ : M ≃[LRV] M, τ ϖ = ϖ ∧ τ θ = (c 0).val ∧
      ((c 0).val = θ → τ = FirstOrder.Language.Equiv.refl LRV M) := by
  by_cases h : (c 0).val = θ
  · exact ⟨FirstOrder.Language.Equiv.refl LRV M, rfl, h.symm, fun _ => rfl⟩
  · have hyRoot : IsRootAt ϖ D.P (c 0).val := by
      change (rootFormula D.P (0 : Fin 1)).Realize (M := Pointed M ϖ) ![(c 0).val]
      have h1 : (rootFormula D.P (Sum.inl (0 : Fin (1 + p)))).Realize (M := Pointed M ϖ)
          (vfAssign c) := hcRoot
      rw [rootFormula, Formula.realize_relabel] at h1 ⊢
      exact h1
    obtain ⟨τ, hϖ, hθy⟩ := exists_root_conjugate D hU S.uncountable S.homogeneous hθ hyRoot
    exact ⟨τ, hϖ, hθy, fun heq => (h heq).elim⟩

/-- Chosen root-conjugation automorphism sending `θ ↦ (c 0).val` and fixing `ϖ`, normalized to
`Equiv.refl` whenever `(c 0).val = θ`. -/
def rootConjAut {p : ℕ} (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) : M ≃[LRV] M :=
  Classical.choose (exists_rootConjAut_aux D ϖ θ hU hθ S c hcRoot)

theorem rootConjAut_ϖ {p : ℕ} (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjAut D ϖ θ hU hθ S c hcRoot ϖ = ϖ :=
  (Classical.choose_spec (exists_rootConjAut_aux D ϖ θ hU hθ S c hcRoot)).1

theorem rootConjAut_θ {p : ℕ} (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjAut D ϖ θ hU hθ S c hcRoot θ = (c 0).val :=
  (Classical.choose_spec (exists_rootConjAut_aux D ϖ θ hU hθ S c hcRoot)).2.1

theorem rootConjAut_eq_refl {p : ℕ} (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) (h : (c 0).val = θ) :
    rootConjAut D ϖ θ hU hθ S c hcRoot = FirstOrder.Language.Equiv.refl LRV M :=
  (Classical.choose_spec (exists_rootConjAut_aux D ϖ θ hU hθ S c hcRoot)).2.2 h

/-- The preimage tail `b' : Fin p → VF M` under `rootConjAut`. -/
def rootConjTail {p : ℕ} (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) : Fin p → VF M :=
  fun j => autVF (rootConjAut D ϖ θ hU hθ S c hcRoot).symm (c (Fin.natAdd 1 j))

theorem rootConj_append {p : ℕ} (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    (fun i => autVF (rootConjAut D ϖ θ hU hθ S c hcRoot)
      (Fin.append ![⟨θ, hθ.iVF⟩] (rootConjTail D ϖ θ hU hθ S c hcRoot) i)) = c := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Fin.eq_zero j]
    exact Subtype.ext (rootConjAut_θ D ϖ θ hU hθ S c hcRoot)
  · rw [Fin.append_right]
    exact autVF'_symm_apply (rootConjAut D ϖ θ hU hθ S c hcRoot) (c (Fin.natAdd 1 j))

theorem rootConjTail_at_θ {p : ℕ} (b : Fin p → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b))) :
    rootConjTail D ϖ θ hU hθ S (Fin.append ![⟨θ, hθ.iVF⟩] b) hcRoot = b := by
  have h0 : (Fin.append ![⟨θ, hθ.iVF⟩] b (0 : Fin (1 + p))).val = θ := by
    have : (0 : Fin (1 + p)) = Fin.castAdd p (0 : Fin 1) := rfl
    rw [this, Fin.append_left]; rfl
  have hrefl := rootConjAut_eq_refl D ϖ θ hU hθ S (Fin.append ![⟨θ, hθ.iVF⟩] b) hcRoot h0
  funext j
  unfold rootConjTail
  rw [hrefl, Fin.append_right]
  rfl

include hS in
/-- `rootConjAut` carries the real base of `settingAtE hc S (rootConjTail c)` onto the real base
of `settingAt hc (pointedBaseOf hc ϖ hU S) c`. -/
theorem rootConjBase {p : ℕ} (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    let τ := rootConjAut D ϖ θ hU hθ S c hcRoot
    let b' := rootConjTail D ϖ θ hU hθ S c hcRoot
    τ '' ((settingAtE hc S b').C.base : Set M) =
      ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) := by
  intro τ b'
  rw [extendVF_rootBase_eq hc ϖ θ hU hθ.iVF S hS b',
    image_rootBase_extend hc τ (rootConjAut_ϖ D ϖ θ hU hθ S c hcRoot)
      (rootConjAut_θ D ϖ θ hU hθ S c hcRoot) b',
    ← append_head_tail c,
    settingAt_append_root_base_eq hc ϖ hU (pointedBaseOf hc ϖ hU S)
      (pointedBaseOf_base hc ϖ hU S) (c 0) (fun j => c (Fin.natAdd 1 j))]
  congr 2
  ext z
  simp only [Set.mem_range, b', rootConjTail]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, congrArg Subtype.val (autVF'_symm_apply τ (c (Fin.natAdd 1 j))).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, congrArg Subtype.val (autVF'_symm_apply τ (c (Fin.natAdd 1 j)))⟩

include hS in
/-- At `c = Fin.append ![θv] b`, `settingAtE hc S b` and `settingAt hc (pointedBaseOf hc ϖ hU S) c`
have the exact same real base. -/
theorem settingAtE_base_eq_settingAt {p : ℕ} (b : Fin p → VF M) :
    ((settingAtE hc S b).C.base : Set M) =
      ((settingAt hc (pointedBaseOf hc ϖ hU S) (Fin.append ![⟨θ, hθ.iVF⟩] b)).C.base : Set M) := by
  rw [extendVF_rootBase_eq hc ϖ θ hU hθ.iVF S hS b,
    settingAt_append_root_base_eq hc ϖ hU (pointedBaseOf hc ϖ hU S)
      (pointedBaseOf_base hc ϖ hU S) ⟨θ, hθ.iVF⟩ b]

/-- `rootConjAut` preserves and reflects any formula `C` in `Fin (1 + p) ⊕ Fin 0`. -/
theorem rootConj_holds_iff {p : ℕ} (C : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0))
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    Holds ϖ C (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] (rootConjTail D ϖ θ hU hθ S c hcRoot))) ↔
      Holds ϖ C (vfAssign c) := by
  let τ := rootConjAut D ϖ θ hU hθ S c hcRoot
  have hcomp : τ ∘ vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] (rootConjTail D ϖ θ hU hθ S c hcRoot)) =
      vfAssign c := by
    funext u
    rcases u with i | j
    · exact congrArg Subtype.val (congrFun (rootConj_append D ϖ θ hU hθ S c hcRoot) i)
    · exact j.elim0
  have h := holds_equiv τ C (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩]
    (rootConjTail D ϖ θ hU hθ S c hcRoot))) (ϖ := ϖ)
  rw [rootConjAut_ϖ D ϖ θ hU hθ S c hcRoot, hcomp] at h
  exact h.symm

/-- Conjugated function family over `𝕊_ϖ⟨c⟩` associated to a family over `𝕊_{E,ϖ}⟨b⟩`. -/
def rootConjFun {p n : ℕ}
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun n)
    (c : Fin (1 + p) → VF M) : (settingAt hc (pointedBaseOf hc ϖ hU S) c).Fun n :=
  if hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c) then
    transportSettingFun (rootConjAut D ϖ θ hU hθ S c hcRoot)
      (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
      (f (rootConjTail D ϖ θ hU hθ S c hcRoot))
  else 0

theorem rootConjFun_of_root {p n : ℕ}
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun n)
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjFun hc D ϖ θ hU hθ S hS f c =
      transportSettingFun (rootConjAut D ϖ θ hU hθ S c hcRoot)
        (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
        (f (rootConjTail D ϖ θ hU hθ S c hcRoot)) :=
  dite_eq_left hcRoot

include hS in
theorem rootConjFun_representsAt {p n : ℕ} (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0))
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun n) (H : KRCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M,
      Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (c : Fin (1 + p) → VF M) (hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c)) :
    H.RepresentsAt hc ϖ c (settingAt hc (pointedBaseOf hc ϖ hU S) c)
      (rootConjFun hc D ϖ θ hU hθ S hS f c) := by
  obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
  rw [rootConjFun_of_root hc D ϖ θ hU hθ S hS f c hcRoot]
  have hγ' : Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩]
      (rootConjTail D ϖ θ hU hθ S c hcRoot))) :=
    (rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ
  have hrep := (hH _ hγ').transport hc ϖ (rootConjAut D ϖ θ hU hθ S c hcRoot)
    (rootConjAut_ϖ D ϖ θ hU hθ S c hcRoot) (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
  rwa [rootConj_append D ϖ θ hU hθ S c hcRoot] at hrep

include hS in
theorem rootConjFun_add {p n : ℕ}
    (f g : (b : Fin p → VF M) → (settingAtE hc S b).Fun n)
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjFun hc D ϖ θ hU hθ S hS (fun b => f b + g b) c =
      rootConjFun hc D ϖ θ hU hθ S hS f c + rootConjFun hc D ϖ θ hU hθ S hS g c := by
  rw [rootConjFun_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjFun_of_root hc D ϖ θ hU hθ S hS f c hcRoot,
    rootConjFun_of_root hc D ϖ θ hU hθ S hS g c hcRoot]
  exact transportFnRaw_add hc _ _ _ _

include hS in
theorem rootConjFun_mul {p n : ℕ}
    (f g : (b : Fin p → VF M) → (settingAtE hc S b).Fun n)
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjFun hc D ϖ θ hU hθ S hS (fun b => f b * g b) c =
      rootConjFun hc D ϖ θ hU hθ S hS f c * rootConjFun hc D ϖ θ hU hθ S hS g c := by
  rw [rootConjFun_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjFun_of_root hc D ϖ θ hU hθ S hS f c hcRoot,
    rootConjFun_of_root hc D ϖ θ hU hθ S hS g c hcRoot]
  exact transportSettingFun_mul _ _ _ _

include hS in
theorem rootConjFun_prPerm {p n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun (n + m))
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjFun hc D ϖ θ hU hθ S hS (fun b => Setting.Fun.prPerm (settingAtE hc S b) σ (f b)) c =
      Setting.Fun.prPerm (settingAt hc (pointedBaseOf hc ϖ hU S) c) σ
        (rootConjFun hc D ϖ θ hU hθ S hS f c) := by
  rw [rootConjFun_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjFun_of_root hc D ϖ θ hU hθ S hS f c hcRoot]
  exact transportSettingFun_prPerm _ _ σ _

include hS in
theorem rootConjFun_insideOn {p n : ℕ} (α : LRVpt.Formula (Fin ((1 + p) + n) ⊕ Fin 0))
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun n)
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c))
    (hf : Setting.Fun.InsideOn (settingAtE hc S (rootConjTail D ϖ θ hU hθ S c hcRoot))
      {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append
        (Fin.append ![⟨θ, hθ.iVF⟩] (rootConjTail D ϖ θ hU hθ S c hcRoot)) a))}
      (f (rootConjTail D ϖ θ hU hθ S c hcRoot))) :
    Setting.Fun.InsideOn (settingAt hc (pointedBaseOf hc ϖ hU S) c)
      {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append c a))}
      (rootConjFun hc D ϖ θ hU hθ S hS f c) := by
  rw [rootConjFun_of_root hc D ϖ θ hU hθ S hS f c hcRoot]
  let τ := rootConjAut D ϖ θ hU hθ S c hcRoot
  let b' := rootConjTail D ϖ θ hU hθ S c hcRoot
  have hImg : (fun x : Fin n → VF M => fun i => autVF τ (x i)) ''
      {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b') a))} =
      {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append c a))} := by
    ext a'
    let a : Fin n → VF M := fun i => autVF τ.symm (a' i)
    have ha' : (fun i => autVF τ (a i)) = a' := funext fun i => autVF'_symm_apply τ (a' i)
    have hcomp : τ ∘ vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b') a) =
        vfAssign (Fin.append c a') := by
      funext u
      rcases u with k | j
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
        · simp only [Function.comp_apply, vfAssign, Sum.elim_inl, Fin.append_left]
          exact congrArg Subtype.val (congrFun (rootConj_append D ϖ θ hU hθ S c hcRoot) i)
        · simp only [Function.comp_apply, vfAssign, Sum.elim_inl, Fin.append_right]
          exact congrArg Subtype.val (congrFun ha' i)
      · exact j.elim0
    have hiff : Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b') a)) ↔
        Holds ϖ α (vfAssign (Fin.append c a')) := by
      have h := holds_equiv τ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b') a)) (ϖ := ϖ)
      rw [rootConjAut_ϖ D ϖ θ hU hθ S c hcRoot, hcomp] at h
      exact h.symm
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxa : x = a := funext fun i => (autVF'_apply_symm τ (x i)).symm
      exact hiff.mp (hxa ▸ hx)
    · intro h
      exact ⟨a, hiff.mpr h, ha'⟩
  rw [← hImg]
  exact transportSettingFun_insideOn τ (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot) hf

include hS in
/-- At `c = Fin.append ![⟨θ, hθ.iVF⟩] b`, transporting a function back along `Equiv.refl` from
`settingAt hc (pointedBaseOf hc ϖ hU S) c` to `settingAtE hc S b` recovers `f b` from
`rootConjFun f c`. -/
theorem transportBack_rootConjFun_at_θ {p n : ℕ}
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun n) (b : Fin p → VF M) :
    let c := Fin.append ![⟨θ, hθ.iVF⟩] b
    let hEq : (FirstOrder.Language.Equiv.refl LRV M) ''
        ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) =
        ((settingAtE hc S b).C.base : Set M) := by
      rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
    transportSettingFun (FirstOrder.Language.Equiv.refl LRV M) hEq
      (rootConjFun hc D ϖ θ hU hθ S hS f c) = f b := by
  intro c hEq
  have hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c) :=
    holds_rootFormula_append hθ b
  rw [rootConjFun_of_root hc D ϖ θ hU hθ S hS f c hcRoot]
  have h0 : (c (0 : Fin (1 + p))).val = θ := by
    have : (0 : Fin (1 + p)) = Fin.castAdd p (0 : Fin 1) := rfl
    rw [this]; simp [c]
  have hrefl : rootConjAut D ϖ θ hU hθ S c hcRoot = FirstOrder.Language.Equiv.refl LRV M :=
    rootConjAut_eq_refl D ϖ θ hU hθ S c hcRoot h0
  have htail : rootConjTail D ϖ θ hU hθ S c hcRoot = b :=
    rootConjTail_at_θ D ϖ θ hU hθ S b hcRoot
  have hcongr : transportSettingFun (rootConjAut D ϖ θ hU hθ S c hcRoot)
      (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
      (f (rootConjTail D ϖ θ hU hθ S c hcRoot)) =
      transportSettingFun (FirstOrder.Language.Equiv.refl LRV M)
        (by rw [image_equiv_refl]; exact settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b)
        (f b) := by
    have h1 : transportFnRaw hc (rootConjAut D ϖ θ hU hθ S c hcRoot)
        (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
        (f (rootConjTail D ϖ θ hU hθ S c hcRoot)) =
        transportFnRaw hc (FirstOrder.Language.Equiv.refl LRV M)
          (by
            rw [← hrefl]
            exact rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
          (f (rootConjTail D ϖ θ hU hθ S c hcRoot)) :=
      transportFnRaw_congr hc _ _ _ _ (fun s _ => by rw [hrefl]) _
    change transportFnRaw hc _ _ _ = _
    rw [h1]
    generalize_proofs hbase
    revert hbase
    rw [htail]
    intro hbase
    rfl
  rw [hcongr]
  exact transportFnRaw_symm hc (FirstOrder.Language.Equiv.refl LRV M)
    (by rw [image_equiv_refl]; exact settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b) (f b)

/-- Conjugated matrix family over `𝕊_ϖ⟨c⟩` associated to a family of invertible matrices over
`𝕊_{E,ϖ}⟨b⟩`. -/
def rootConjMat {p n : ℕ} (Mat : (b : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (c : Fin (1 + p) → VF M) : Matrix (Fin n) (Fin n) (VF M) :=
  if hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c) then
    (Mat (rootConjTail D ϖ θ hU hθ S c hcRoot)).map
      (autVFRingEquiv (rootConjAut D ϖ θ hU hθ S c hcRoot))
  else 1

/-- Conjugated vector family over `𝕊_ϖ⟨c⟩` associated to a family of vectors over `𝕊_{E,ϖ}⟨b⟩`. -/
def rootConjVec {p n : ℕ} (w : (b : Fin p → VF M) → Fin n → VF M)
    (c : Fin (1 + p) → VF M) : Fin n → VF M :=
  if hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c) then
    fun j => autVF (rootConjAut D ϖ θ hU hθ S c hcRoot)
      (w (rootConjTail D ϖ θ hU hθ S c hcRoot) j)
  else 0

include hS in
theorem rootConjMat_mem {p n : ℕ}
    (Mat : (b : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ b i j, ((Mat b) i j).val ∈ ((settingAtE hc S b).C.base : Set M))
    (c : Fin (1 + p) → VF M) (i j : Fin n) :
    (rootConjMat D ϖ θ hU hθ S Mat c i j).val ∈
      ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) := by
  unfold rootConjMat
  split_ifs with hcRoot
  · have hBase := rootConjBase hc D ϖ θ hU hθ S hS c hcRoot
    exact hBase ▸ Set.mem_image_of_mem (rootConjAut D ϖ θ hU hθ S c hcRoot) (hMat _ i j)
  · simp only [Matrix.one_apply]
    split_ifs
    · exact (settingAt hc (pointedBaseOf hc ϖ hU S) c).one_mem_base
    · exact (settingAt hc (pointedBaseOf hc ϖ hU S) c).zero_mem_base

include hS in
theorem rootConjVec_mem {p n : ℕ}
    (w : (b : Fin p → VF M) → Fin n → VF M)
    (hw : ∀ b j, (w b j).val ∈ ((settingAtE hc S b).C.base : Set M))
    (c : Fin (1 + p) → VF M) (j : Fin n) :
    (rootConjVec D ϖ θ hU hθ S w c j).val ∈
      ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) := by
  unfold rootConjVec
  split_ifs with hcRoot
  · have hBase := rootConjBase hc D ϖ θ hU hθ S hS c hcRoot
    exact hBase ▸ Set.mem_image_of_mem (rootConjAut D ϖ θ hU hθ S c hcRoot) (hw _ j)
  · exact (settingAt hc (pointedBaseOf hc ϖ hU S) c).zero_mem_base

theorem rootConjMat_det_ne_zero {p n : ℕ}
    (Mat : (b : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (hdet : ∀ b, (Mat b).det ≠ 0) (c : Fin (1 + p) → VF M) :
    (rootConjMat D ϖ θ hU hθ S Mat c).det ≠ 0 := by
  unfold rootConjMat
  split_ifs with hcRoot
  · have hd : ((Mat (rootConjTail D ϖ θ hU hθ S c hcRoot)).map
        (autVFRingEquiv (rootConjAut D ϖ θ hU hθ S c hcRoot))).det =
        autVFRingEquiv (rootConjAut D ϖ θ hU hθ S c hcRoot)
          (Mat (rootConjTail D ϖ θ hU hθ S c hcRoot)).det :=
      ((autVFRingEquiv (rootConjAut D ϖ θ hU hθ S c hcRoot)).toRingHom.map_det _).symm
    rw [hd]
    intro h0
    let e := autVFRingEquiv (rootConjAut D ϖ θ hU hθ S c hcRoot)
    exact hdet _ (e.injective (h0.trans e.map_zero.symm))
  · rw [Matrix.det_one]
    exact one_ne_zero

theorem rootConj_snoc_holds_iff {p : ℕ} (φ : LRVpt.Formula (Fin ((1 + p) + 1) ⊕ Fin 0))
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c))
    (z : VF M) :
    Holds ϖ φ (vfAssign (Fin.snoc c z)) ↔
      Holds ϖ φ (vfAssign (Fin.snoc
        (Fin.append ![⟨θ, hθ.iVF⟩] (rootConjTail D ϖ θ hU hθ S c hcRoot))
        (autVF (rootConjAut D ϖ θ hU hθ S c hcRoot).symm z))) := by
  let τ := rootConjAut D ϖ θ hU hθ S c hcRoot
  let b' := rootConjTail D ϖ θ hU hθ S c hcRoot
  have hcomp : τ ∘ vfAssign (Fin.snoc (Fin.append ![⟨θ, hθ.iVF⟩] b') (autVF τ.symm z)) =
      vfAssign (Fin.snoc c z) := by
    funext u
    rcases u with k | j
    · refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [Function.comp_apply, vfAssign, Sum.elim_inl, Fin.snoc_last]
        exact congrArg Subtype.val (autVF'_symm_apply τ z)
      · simp only [Function.comp_apply, vfAssign, Sum.elim_inl, Fin.snoc_castSucc]
        exact congrArg Subtype.val (congrFun (rootConj_append D ϖ θ hU hθ S c hcRoot) i)
    · exact j.elim0
  have h := holds_equiv τ φ (vfAssign (Fin.snoc (Fin.append ![⟨θ, hθ.iVF⟩] b')
    (autVF τ.symm z))) (ϖ := ϖ)
  rw [rootConjAut_ϖ D ϖ θ hU hθ S c hcRoot, hcomp] at h
  exact h

theorem rootConjMat_graph {p n : ℕ} (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0))
    (Mat : (b : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (μ : Fin n → Fin n → LRVpt.Formula (Fin ((1 + p) + 1) ⊕ Fin 0))
    (hμ : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      ∀ i j (z : VF M), Holds ϖ (μ i j) (vfAssign (Fin.snoc (Fin.append ![⟨θ, hθ.iVF⟩] b) z)) ↔
        z = Mat b i j)
    (c : Fin (1 + p) → VF M) (hc : Holds ϖ (rootGuard D.P γ) (vfAssign c))
    (i j : Fin n) (z : VF M) :
    Holds ϖ (μ i j) (vfAssign (Fin.snoc c z)) ↔ z = rootConjMat D ϖ θ hU hθ S Mat c i j := by
  obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hc
  have hγ' := (rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ
  rw [rootConj_snoc_holds_iff D ϖ θ hU hθ S (μ i j) c hcRoot z,
    hμ _ hγ' i j _, rootConjMat, dite_eq_left hcRoot]
  let τ := rootConjAut D ϖ θ hU hθ S c hcRoot
  change autVF' τ.symm z = Mat _ i j ↔ z = autVF' τ (Mat _ i j)
  constructor
  · intro h; rw [← h, autVF'_symm_apply]
  · intro h; rw [h, autVF'_apply_symm]

theorem rootConjVec_graph {p n : ℕ} (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0))
    (w : (b : Fin p → VF M) → Fin n → VF M)
    (ν : Fin n → LRVpt.Formula (Fin ((1 + p) + 1) ⊕ Fin 0))
    (hν : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      ∀ j (z : VF M), Holds ϖ (ν j) (vfAssign (Fin.snoc (Fin.append ![⟨θ, hθ.iVF⟩] b) z)) ↔
        z = w b j)
    (c : Fin (1 + p) → VF M) (hc : Holds ϖ (rootGuard D.P γ) (vfAssign c))
    (j : Fin n) (z : VF M) :
    Holds ϖ (ν j) (vfAssign (Fin.snoc c z)) ↔ z = rootConjVec D ϖ θ hU hθ S w c j := by
  obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hc
  have hγ' := (rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ
  rw [rootConj_snoc_holds_iff D ϖ θ hU hθ S (ν j) c hcRoot z,
    hν _ hγ' j _, rootConjVec, dite_eq_left hcRoot]
  let τ := rootConjAut D ϖ θ hU hθ S c hcRoot
  change autVF' τ.symm z = w _ j ↔ z = autVF' τ (w _ j)
  constructor
  · intro h; rw [← h, autVF'_symm_apply]
  · intro h; rw [h, autVF'_apply_symm]

include hS in
theorem rootConjFun_affine {p n : ℕ}
    (Mat : (b : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (w : (b : Fin p → VF M) → Fin n → VF M)
    (hMat : ∀ b i j, ((Mat b) i j).val ∈ ((settingAtE hc S b).C.base : Set M))
    (hw : ∀ b j, (w b j).val ∈ ((settingAtE hc S b).C.base : Set M))
    (hdet : ∀ b, (Mat b).det ≠ 0)
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun n)
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjFun hc D ϖ θ hU hθ S hS
        (fun b => Setting.Fun.affine (settingAtE hc S b) (Mat b) (hMat b) (hdet b) (w b) (hw b) (f b)) c =
      Setting.Fun.affine (settingAt hc (pointedBaseOf hc ϖ hU S) c)
        (rootConjMat D ϖ θ hU hθ S Mat c)
        (rootConjMat_mem hc D ϖ θ hU hθ S hS Mat hMat c)
        (rootConjMat_det_ne_zero D ϖ θ hU hθ S Mat hdet c)
        (rootConjVec D ϖ θ hU hθ S w c)
        (rootConjVec_mem hc D ϖ θ hU hθ S hS w hw c)
        (rootConjFun hc D ϖ θ hU hθ S hS f c) := by
  rw [rootConjFun_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjFun_of_root hc D ϖ θ hU hθ S hS f c hcRoot]
  have haff := transportSettingFun_affine (rootConjAut D ϖ θ hU hθ S c hcRoot)
    (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
    (Mat (rootConjTail D ϖ θ hU hθ S c hcRoot)) (hMat _) (hdet _)
    (w (rootConjTail D ϖ θ hU hθ S c hcRoot)) (hw _)
    (f (rootConjTail D ϖ θ hU hθ S c hcRoot))
  have hM : (Mat (rootConjTail D ϖ θ hU hθ S c hcRoot)).map
        (autVFRingEquiv (rootConjAut D ϖ θ hU hθ S c hcRoot)) =
      rootConjMat D ϖ θ hU hθ S Mat c := by
    rw [rootConjMat, dite_eq_left hcRoot]
  have hw' : (fun j => autVF (rootConjAut D ϖ θ hU hθ S c hcRoot)
        (w (rootConjTail D ϖ θ hU hθ S c hcRoot) j)) =
      rootConjVec D ϖ θ hU hθ S w c := by
    rw [rootConjVec, dite_eq_left hcRoot]
  exact haff.trans (setting_affine_congr hM hw' _ _ _ _ _ _ _)

include hS in
theorem rootConj_jac {p n : ℕ}
    (Mat : (b : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ b i j, ((Mat b) i j).val ∈ ((settingAtE hc S b).C.base : Set M))
    (hdet : ∀ b, (Mat b).det ≠ 0)
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    transportKRC hc (rootConjAut D ϖ θ hU hθ S c hcRoot)
        (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
        ((settingAtE hc S (rootConjTail D ϖ θ hU hθ S c hcRoot)).jac
          (Mat (rootConjTail D ϖ θ hU hθ S c hcRoot)).det (hdet _)
          ((settingAtE hc S _).det_mem (Mat _) (hMat _))) =
      (settingAt hc (pointedBaseOf hc ϖ hU S) c).jac
        (rootConjMat D ϖ θ hU hθ S Mat c).det
        (rootConjMat_det_ne_zero D ϖ θ hU hθ S Mat hdet c)
        ((settingAt hc (pointedBaseOf hc ϖ hU S) c).det_mem _
          (rootConjMat_mem hc D ϖ θ hU hθ S hS Mat hMat c)) := by
  have h := transportKRC_jac (rootConjAut D ϖ θ hU hθ S c hcRoot)
    (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
    (Mat (rootConjTail D ϖ θ hU hθ S c hcRoot)).det (hdet _)
    ((settingAtE hc S _).det_mem (Mat _) (hMat _))
  have hd : autVF (rootConjAut D ϖ θ hU hθ S c hcRoot)
      (Mat (rootConjTail D ϖ θ hU hθ S c hcRoot)).det =
      (rootConjMat D ϖ θ hU hθ S Mat c).det := by
    rw [rootConjMat, dite_eq_left hcRoot]
    exact (autVFRingEquiv (rootConjAut D ϖ θ hU hθ S c hcRoot)).toRingHom.map_det _
  refine h.trans ?_
  generalize_proofs h0 h1
  revert h0 h1
  rw [hd]
  intro h0 h1
  rfl

include hS in
theorem transportBack_rootConj_jac_at_θ {p n : ℕ}
    (Mat : (b : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ b i j, ((Mat b) i j).val ∈ ((settingAtE hc S b).C.base : Set M))
    (hdet : ∀ b, (Mat b).det ≠ 0) (b : Fin p → VF M) :
    let c := Fin.append ![⟨θ, hθ.iVF⟩] b
    let hEq : (FirstOrder.Language.Equiv.refl LRV M) ''
        ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) =
        ((settingAtE hc S b).C.base : Set M) := by
      rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
    transportKRC hc (FirstOrder.Language.Equiv.refl LRV M) hEq
      ((settingAt hc (pointedBaseOf hc ϖ hU S) c).jac
        (rootConjMat D ϖ θ hU hθ S Mat c).det
        (rootConjMat_det_ne_zero D ϖ θ hU hθ S Mat hdet c)
        ((settingAt hc (pointedBaseOf hc ϖ hU S) c).det_mem _
          (rootConjMat_mem hc D ϖ θ hU hθ S hS Mat hMat c))) =
      (settingAtE hc S b).jac (Mat b).det (hdet b)
        ((settingAtE hc S b).det_mem (Mat b) (hMat b)) := by
  intro c hEq
  have hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c) :=
    holds_rootFormula_append hθ b
  have h0 : (c (0 : Fin (1 + p))).val = θ := by
    have : (0 : Fin (1 + p)) = Fin.castAdd p (0 : Fin 1) := rfl
    rw [this]; simp [c]
  have hrefl : rootConjAut D ϖ θ hU hθ S c hcRoot = FirstOrder.Language.Equiv.refl LRV M :=
    rootConjAut_eq_refl D ϖ θ hU hθ S c hcRoot h0
  have htail : rootConjTail D ϖ θ hU hθ S c hcRoot = b :=
    rootConjTail_at_θ D ϖ θ hU hθ S b hcRoot
  have hMatEq : rootConjMat D ϖ θ hU hθ S Mat c = Mat b := by
    rw [rootConjMat, dite_eq_left hcRoot, htail, hrefl]
    ext i j
    rfl
  have hjac := transportKRC_jac (FirstOrder.Language.Equiv.refl LRV M) hEq
    (rootConjMat D ϖ θ hU hθ S Mat c).det
    (rootConjMat_det_ne_zero D ϖ θ hU hθ S Mat hdet c)
    ((settingAt hc (pointedBaseOf hc ϖ hU S) c).det_mem _
      (rootConjMat_mem hc D ϖ θ hU hθ S hS Mat hMat c))
  refine hjac.trans ?_
  have hd : autVF (FirstOrder.Language.Equiv.refl LRV M) (rootConjMat D ϖ θ hU hθ S Mat c).det =
      (Mat b).det := by
    change (rootConjMat D ϖ θ hU hθ S Mat c).det = (Mat b).det
    rw [hMatEq]
  generalize_proofs h1 h2
  revert h1 h2
  rw [hd]
  intro h1 h2
  rfl

/-! #### Single-root (`p = 0`, `Fin 1`) conjugation helpers -/

include hS in
theorem rootConjBase_one (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot) '' ((fourierSetting hc S).C.base : Set M) =
      ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) := by
  rw [fourierSetting_base hc S, hS, image_rootBase hc _
    (rootConjAut_ϖ (p := 0) D ϖ θ hU hθ S c hcRoot)
    (rootConjAut_θ (p := 0) D ϖ θ hU hθ S c hcRoot),
    ← settingAt_one_base_eq hc ϖ hU (pointedBaseOf hc ϖ hU S) (pointedBaseOf_base hc ϖ hU S) (c 0),
    show ![c 0] = c from by funext i; rw [Fin.eq_zero i]; rfl]

/-- Conjugated single function over `𝕊_ϖ⟨c⟩` (`c : Fin 1 → VF M`) from a function over `𝕊_{E,ϖ}`. -/
def rootConjFun_one {n : ℕ} (f : (fourierSetting hc S).Fun n)
    (c : Fin 1 → VF M) : (settingAt hc (pointedBaseOf hc ϖ hU S) c).Fun n :=
  if hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c) then
    transportSettingFun (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
      (rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot) f
  else 0

theorem rootConjFun_one_of_root {n : ℕ} (f : (fourierSetting hc S).Fun n) (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    rootConjFun_one hc D ϖ θ hU hθ S hS f c =
      transportSettingFun (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
        (rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot) f :=
  dite_eq_left hcRoot

include hS in
theorem rootConjFun_one_representsAt {n : ℕ} (f : (fourierSetting hc S).Fun n)
    (H : KRCFamily 1 n)
    (hH : H.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩] (fourierSetting hc S) f)
    (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    H.RepresentsAt hc ϖ c (settingAt hc (pointedBaseOf hc ϖ hU S) c)
      (rootConjFun_one hc D ϖ θ hU hθ S hS f c) := by
  rw [rootConjFun_one_of_root hc D ϖ θ hU hθ S hS f c hcRoot]
  have hR := hH.transport hc ϖ (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
    (rootConjAut_ϖ (p := 0) D ϖ θ hU hθ S c hcRoot)
    (rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot)
  have hτc : (fun i : Fin 1 => autVF (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
      ((![⟨θ, hθ.iVF⟩] : Fin 1 → VF M) i)) = c := by
    funext i; rw [Fin.eq_zero i]
    exact Subtype.ext (rootConjAut_θ (p := 0) D ϖ θ hU hθ S c hcRoot)
  rwa [hτc] at hR

/-- Conjugated matrix over `𝕊_ϖ⟨c⟩` (`c : Fin 1 → VF M`) from a matrix over `𝕊_{E,ϖ}`. -/
def rootConjMat_one {n : ℕ} (Mat : Matrix (Fin n) (Fin n) (VF M))
    (c : Fin 1 → VF M) : Matrix (Fin n) (Fin n) (VF M) :=
  if hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c) then
    Mat.map (autVFRingEquiv (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot))
  else 1

/-- Conjugated vector over `𝕊_ϖ⟨c⟩` (`c : Fin 1 → VF M`) from a vector over `𝕊_{E,ϖ}`. -/
def rootConjVec_one {n : ℕ} (w : Fin n → VF M)
    (c : Fin 1 → VF M) : Fin n → VF M :=
  if hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c) then
    fun j => autVF (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot) (w j)
  else 0

include hS in
theorem rootConjMat_one_mem {n : ℕ} (Mat : Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ i j, (Mat i j).val ∈ (S.base : Set M)) (c : Fin 1 → VF M) (i j : Fin n) :
    (rootConjMat_one D ϖ θ hU hθ S Mat c i j).val ∈
      ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) := by
  unfold rootConjMat_one
  split_ifs with hcRoot
  · exact rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot ▸ Set.mem_image_of_mem _ (hMat i j)
  · simp only [Matrix.one_apply]
    split_ifs
    · exact (settingAt hc (pointedBaseOf hc ϖ hU S) c).one_mem_base
    · exact (settingAt hc (pointedBaseOf hc ϖ hU S) c).zero_mem_base

include hS in
theorem rootConjVec_one_mem {n : ℕ} (w : Fin n → VF M)
    (hw : ∀ j, (w j).val ∈ (S.base : Set M)) (c : Fin 1 → VF M) (j : Fin n) :
    (rootConjVec_one D ϖ θ hU hθ S w c j).val ∈
      ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) := by
  unfold rootConjVec_one
  split_ifs with hcRoot
  · exact rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot ▸ Set.mem_image_of_mem _ (hw j)
  · exact (settingAt hc (pointedBaseOf hc ϖ hU S) c).zero_mem_base

theorem rootConjMat_one_det_ne_zero {n : ℕ} (Mat : Matrix (Fin n) (Fin n) (VF M))
    (hdet : Mat.det ≠ 0) (c : Fin 1 → VF M) :
    (rootConjMat_one D ϖ θ hU hθ S Mat c).det ≠ 0 := by
  unfold rootConjMat_one
  split_ifs with hcRoot
  · let e := autVFRingEquiv (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
    have hd : (Mat.map e).det = e Mat.det := (e.toRingHom.map_det Mat).symm
    rw [hd]
    intro h0; exact hdet (e.injective (h0.trans e.map_zero.symm))
  · rw [Matrix.det_one]; exact one_ne_zero

theorem rootConjMat_one_graph {n : ℕ} (Mat : Matrix (Fin n) (Fin n) (VF M))
    (μ : Fin n → Fin n → LRVpt.Formula (Fin 2 ⊕ Fin 0))
    (hμM : ∀ i j (y : VF M), Holds ϖ (μ i j) (Sum.elim ![θ, y.val] Fin.elim0) ↔ y = Mat i j)
    (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c))
    (i j : Fin n) (z : VF M) :
    Holds ϖ (μ i j) (vfAssign (Fin.snoc c z)) ↔ z = rootConjMat_one D ϖ θ hU hθ S Mat c i j := by
  have hsnoc : vfAssign (Fin.snoc c z) =
      Sum.elim ![rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot θ, z.val] Fin.elim0 := by
    rw [rootConjAut_θ (p := 0) D ϖ θ hU hθ S c hcRoot]
    funext u; rcases u with k | k
    · fin_cases k <;> rfl
    · exact k.elim0
  rw [hsnoc, IsSpecOfE.holds_of_aut (hμM i j) (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
    (rootConjAut_ϖ (p := 0) D ϖ θ hU hθ S c hcRoot) z]
  simp only [rootConjMat_one, dite_eq_left hcRoot]
  rfl

theorem rootConjVec_one_graph {n : ℕ} (w : Fin n → VF M)
    (ν : Fin n → LRVpt.Formula (Fin 2 ⊕ Fin 0))
    (hνM : ∀ j (y : VF M), Holds ϖ (ν j) (Sum.elim ![θ, y.val] Fin.elim0) ↔ y = w j)
    (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c))
    (j : Fin n) (z : VF M) :
    Holds ϖ (ν j) (vfAssign (Fin.snoc c z)) ↔ z = rootConjVec_one D ϖ θ hU hθ S w c j := by
  have hsnoc : vfAssign (Fin.snoc c z) =
      Sum.elim ![rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot θ, z.val] Fin.elim0 := by
    rw [rootConjAut_θ (p := 0) D ϖ θ hU hθ S c hcRoot]
    funext u; rcases u with k | k
    · fin_cases k <;> rfl
    · exact k.elim0
  rw [hsnoc, IsSpecOfE.holds_of_aut (hνM j) (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
    (rootConjAut_ϖ (p := 0) D ϖ θ hU hθ S c hcRoot) z]
  simp only [rootConjVec_one, dite_eq_left hcRoot]

include hS in
theorem rootConjFun_one_affine {n : ℕ} (Mat : Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ i j, (Mat i j).val ∈ (S.base : Set M)) (hdet : Mat.det ≠ 0)
    (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.base : Set M))
    (f : (fourierSetting hc S).Fun n) (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    rootConjFun_one hc D ϖ θ hU hθ S hS
        (Setting.Fun.affine (fourierSetting hc S) Mat hMat hdet w hw f) c =
      Setting.Fun.affine (settingAt hc (pointedBaseOf hc ϖ hU S) c)
        (rootConjMat_one D ϖ θ hU hθ S Mat c)
        (rootConjMat_one_mem hc D ϖ θ hU hθ S hS Mat hMat c)
        (rootConjMat_one_det_ne_zero D ϖ θ hU hθ S Mat hdet c)
        (rootConjVec_one D ϖ θ hU hθ S w c)
        (rootConjVec_one_mem hc D ϖ θ hU hθ S hS w hw c)
        (rootConjFun_one hc D ϖ θ hU hθ S hS f c) := by
  rw [rootConjFun_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjFun_one_of_root hc D ϖ θ hU hθ S hS f c hcRoot]
  have haff := transportSettingFun_affine (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
    (rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot) Mat hMat hdet w hw f
  have hM : Mat.map (autVFRingEquiv (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)) =
      rootConjMat_one D ϖ θ hU hθ S Mat c := by
    rw [rootConjMat_one, dite_eq_left hcRoot]
  have hw' : (fun j => autVF (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot) (w j)) =
      rootConjVec_one D ϖ θ hU hθ S w c := by
    rw [rootConjVec_one, dite_eq_left hcRoot]
  exact haff.trans (setting_affine_congr hM hw' _ _ _ _ _ _ _)

include hS in
theorem rootConj_one_jac {n : ℕ} (Mat : Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ i j, (Mat i j).val ∈ (S.base : Set M)) (hdet : Mat.det ≠ 0)
    (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    transportKRC hc (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
        (rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot)
        ((fourierSetting hc S).jac Mat.det hdet ((fourierSetting hc S).det_mem Mat hMat)) =
      (settingAt hc (pointedBaseOf hc ϖ hU S) c).jac
        (rootConjMat_one D ϖ θ hU hθ S Mat c).det
        (rootConjMat_one_det_ne_zero D ϖ θ hU hθ S Mat hdet c)
        ((settingAt hc (pointedBaseOf hc ϖ hU S) c).det_mem _
          (rootConjMat_one_mem hc D ϖ θ hU hθ S hS Mat hMat c)) := by
  have h := transportKRC_jac (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
    (rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot)
    Mat.det hdet ((fourierSetting hc S).det_mem Mat hMat)
  have hd : autVF (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot) Mat.det =
      (rootConjMat_one D ϖ θ hU hθ S Mat c).det := by
    rw [rootConjMat_one, dite_eq_left hcRoot]
    exact (autVFRingEquiv (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)).toRingHom.map_det Mat
  refine h.trans ?_
  generalize_proofs h0 h1
  revert h0 h1
  rw [hd]
  intro h0 h1
  rfl

end RootConj

end SpecializingHK.PaperIII.Section6
