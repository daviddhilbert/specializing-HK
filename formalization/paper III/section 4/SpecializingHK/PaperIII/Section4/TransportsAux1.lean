import SpecializingHK.PaperIII.Section3.Basic
import SpecializingHK.PaperI.Section4.PointedBase

/-!
# Auxiliary definitions and lemmas for §4.5 (Part 1): automorphism actions and definable geometry

This file develops the action of an `L_RV`-automorphism `τ : M ≃[LRV] M` on:
* the sorts `VF`, `RV_∞`, `Γ_∞`, `Γ`, and `Mixed`, including the ring automorphism and
  homeomorphism on `VF`, and the ordered-group automorphism on `Γ`;
* first-order definability (`Set.Definable`, `definableClosure`);
* definable spaces (`SpaceAut`), definable sets (`transportDefSet`), definable maps
  (`transportMap`), and `VF`-dimension (`vfDim`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6
open FourierSection2

namespace SpecializingHK.PaperIII.Section4.TransportsAux

/-! ### Action of `τ : M ≃[LRV] M` on `LRV` primitives -/

section LRVPrimitives

variable {M : Type} [LRV.Structure M]

/-- An `LRV`-automorphism preserves the `VF` sort predicate `iVF`. -/
theorem map_iVF (τ : M ≃[LRV] M) (x : M) : iVF (τ x) ↔ iVF x := by
  have h := τ.map_rel Rel.memVF ![x]
  have hv : τ ∘ ![x] = ![τ x] := by funext i; fin_cases i; rfl
  rwa [hv] at h

/-- An `LRV`-automorphism preserves the `RV` sort predicate `iRV`. -/
theorem map_iRV (τ : M ≃[LRV] M) (x : M) : iRV (τ x) ↔ iRV x := by
  have h := τ.map_rel Rel.memRV ![x]
  have hv : τ ∘ ![x] = ![τ x] := by funext i; fin_cases i; rfl
  rwa [hv] at h

/-- An `LRV`-automorphism preserves the value-preorder relation `iLe` on `RV`. -/
theorem map_iLe (τ : M ≃[LRV] M) (x y : M) : iLe (τ x) (τ y) ↔ iLe x y := by
  have h := τ.map_rel Rel.rvLe ![x, y]
  have hv : τ ∘ ![x, y] = ![τ x, τ y] := by funext i; fin_cases i <;> rfl
  rwa [hv] at h

/-- An `LRV`-automorphism commutes with `VF` addition `iVFAdd`. -/
theorem map_iVFAdd (τ : M ≃[LRV] M) (x y : M) : τ (iVFAdd x y) = iVFAdd (τ x) (τ y) := by
  have h := τ.map_fun Fn.vfAdd ![x, y]
  have hv : τ ∘ ![x, y] = ![τ x, τ y] := by funext i; fin_cases i <;> rfl
  rwa [hv] at h

/-- An `LRV`-automorphism commutes with `VF` negation `iVFNeg`. -/
theorem map_iVFNeg (τ : M ≃[LRV] M) (x : M) : τ (iVFNeg x) = iVFNeg (τ x) := by
  have h := τ.map_fun Fn.vfNeg ![x]
  have hv : τ ∘ ![x] = ![τ x] := by funext i; fin_cases i; rfl
  rwa [hv] at h

/-- An `LRV`-automorphism commutes with `VF` multiplication `iVFMul`. -/
theorem map_iVFMul (τ : M ≃[LRV] M) (x y : M) : τ (iVFMul x y) = iVFMul (τ x) (τ y) := by
  have h := τ.map_fun Fn.vfMul ![x, y]
  have hv : τ ∘ ![x, y] = ![τ x, τ y] := by funext i; fin_cases i <;> rfl
  rwa [hv] at h

/-- An `LRV`-automorphism fixes the `VF` additive identity `iVFZero`. -/
theorem map_iVFZero (τ : M ≃[LRV] M) : τ (iVFZero (M := M)) = iVFZero (M := M) := by
  have h := τ.map_fun Fn.vfZero Fin.elim0
  exact h.trans (congrArg (Structure.funMap (L := LRV) Fn.vfZero) (Subsingleton.elim _ _))

/-- An `LRV`-automorphism fixes the `VF` multiplicative identity `iVFOne`. -/
theorem map_iVFOne (τ : M ≃[LRV] M) : τ (iVFOne (M := M)) = iVFOne (M := M) := by
  have h := τ.map_fun Fn.vfOne Fin.elim0
  exact h.trans (congrArg (Structure.funMap (L := LRV) Fn.vfOne) (Subsingleton.elim _ _))

/-- An `LRV`-automorphism commutes with the `rv` projection `iRv`. -/
theorem map_iRv (τ : M ≃[LRV] M) (x : M) : τ (iRv x) = iRv (τ x) := by
  have h := τ.map_fun Fn.rvMap ![x]
  have hv : τ ∘ ![x] = ![τ x] := by funext i; fin_cases i; rfl
  rwa [hv] at h

/-- An `LRV`-automorphism commutes with `RV` multiplication `iRVMul`. -/
theorem map_iRVMul (τ : M ≃[LRV] M) (x y : M) : τ (iRVMul x y) = iRVMul (τ x) (τ y) := by
  have h := τ.map_fun Fn.rvMul ![x, y]
  have hv : τ ∘ ![x, y] = ![τ x, τ y] := by funext i; fin_cases i <;> rfl
  rwa [hv] at h

/-- An `LRV`-automorphism fixes the `RV` zero element `iRVZero`. -/
theorem map_iRVZero (τ : M ≃[LRV] M) : τ (iRVZero (M := M)) = iRVZero (M := M) := by
  have h := τ.map_fun Fn.rvZero Fin.elim0
  exact h.trans (congrArg (Structure.funMap (L := LRV) Fn.rvZero) (Subsingleton.elim _ _))

/-- An `LRV`-automorphism fixes the `RV` multiplicative identity `iRVOne`. -/
theorem map_iRVOne (τ : M ≃[LRV] M) : τ (iRVOne (M := M)) = iRVOne (M := M) := by
  have h := τ.map_fun Fn.rvOne Fin.elim0
  exact h.trans (congrArg (Structure.funMap (L := LRV) Fn.rvOne) (Subsingleton.elim _ _))

end LRVPrimitives

/-! ### Action on the sorts `VF`, `RV_∞`, `Γ_∞`, `Γ`, `Mixed` -/

section SortActions

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

omit [M ⊨ Axioms.ACVF] in
/-- Proof obligation for `autVF`: `τ` preserves `VF`. -/
theorem autVF_mem (τ : M ≃[LRV] M) (x : VFType (M := M)) : iVF (τ x.val) :=
  (map_iVF τ x.val).mpr x.property

omit [M ⊨ Axioms.ACVF] in
/-- Proof obligation for `autRV`: `τ` preserves `RV_∞`. -/
theorem autRV_mem (τ : M ≃[LRV] M) (t : RVInfinity M) : iRV (τ t.val) :=
  (map_iRV τ t.val).mpr t.property

/-- Internal copy of `autVF` (definitionally equal to `Transports.autVF`). -/
def autVF' (τ : M ≃[LRV] M) (x : VFType (M := M)) : VFType (M := M) :=
  ⟨τ x.val, autVF_mem τ x⟩

/-- Internal copy of `autRV` (definitionally equal to `Transports.autRV`). -/
def autRV' (τ : M ≃[LRV] M) (t : RVInfinity M) : RVInfinity M :=
  ⟨τ t.val, autRV_mem τ t⟩

omit [M ⊨ Axioms.ACVF] in
/-- Proof obligation for `autGammaTop`: `autRV` respects `sameValue`. -/
theorem autRV_respects_sameValue (τ : M ≃[LRV] M) (a b : RVInfinity M)
    (h : Values.sameValue a b) : Values.sameValue (autRV' τ a) (autRV' τ b) :=
  ⟨(map_iLe τ a.val b.val).mpr h.1, (map_iLe τ b.val a.val).mpr h.2⟩

/-- Internal copy of `autGammaTop` (definitionally equal to `Transports.autGammaTop`). -/
def autGammaTop' (τ : M ≃[LRV] M) : Values.GammaTop (M := M) → Values.GammaTop (M := M) :=
  Quotient.map (autRV' τ) (autRV_respects_sameValue τ)

/-- `autGammaTop'` commutes with the valuation projection `Values.vrv`. -/
theorem autGammaTop'_vrv (τ : M ≃[LRV] M) (t : RVInfinity M) :
    autGammaTop' τ (Values.vrv t) = Values.vrv (autRV' τ t) := rfl

/-- `autGammaTop'` fixes the point at infinity. -/
theorem autGammaTop'_infinity (τ : M ≃[LRV] M) :
    autGammaTop' τ (Values.infinity (M := M)) = Values.infinity (M := M) := by
  change Values.vrv (autRV' τ ⟨iRVZero, rv_zero_mem inferInstance⟩) = Values.infinity
  apply congrArg Values.vrv
  exact Subtype.ext (map_iRVZero τ)

/-- `autGammaTop' τ γ` is infinity if and only if `γ` is infinity. -/
theorem autGammaTop'_eq_infinity_iff (τ : M ≃[LRV] M) (γ : Values.GammaTop (M := M)) :
    autGammaTop' τ γ = Values.infinity ↔ γ = Values.infinity := by
  refine Quotient.inductionOn γ fun t => ?_
  change Values.vrv (autRV' τ t) = Values.infinity ↔ Values.vrv t = Values.infinity
  rw [Values.vrv_eq_infinity_iff, Values.vrv_eq_infinity_iff]
  show τ t.val = iRVZero ↔ t.val = iRVZero
  conv_lhs => rw [← map_iRVZero τ]
  exact τ.injective.eq_iff

/-- Proof obligation for `autGamma`: `autGammaTop` preserves finite values. -/
theorem autGamma_ne_infinity (τ : M ≃[LRV] M) (γ : Gamma M) :
    autGammaTop' τ γ.val ≠ Values.infinity :=
  fun h => γ.property ((autGammaTop'_eq_infinity_iff τ γ.val).mp h)

/-- Internal copy of `autGamma` (definitionally equal to `Transports.autGamma`). -/
def autGamma' (τ : M ≃[LRV] M) (γ : Gamma M) : Gamma M :=
  ⟨autGammaTop' τ γ.val, autGamma_ne_infinity τ γ⟩

/-- Internal copy of `autMixed` (definitionally equal to `Transports.autMixed`). -/
def autMixed' (τ : M ≃[LRV] M) {n m m' : ℕ} (h : m = m') (p : Mixed M n m) : Mixed M n m' :=
  (fun i => autVF' τ (p.1 i), fun j => autRV' τ (p.2 (Fin.cast h.symm j)))

/-! ### Functoriality and algebraic / order properties of the sort actions -/

omit [M ⊨ Axioms.ACVF] in
/-- The underlying element of `autVF' τ x` is `τ x.val`. -/
@[simp] theorem autVF'_val (τ : M ≃[LRV] M) (x : VFType (M := M)) : (autVF' τ x).val = τ x.val := rfl

omit [M ⊨ Axioms.ACVF] in
/-- The underlying element of `autRV' τ t` is `τ t.val`. -/
@[simp] theorem autRV'_val (τ : M ≃[LRV] M) (t : RVInfinity M) : (autRV' τ t).val = τ t.val := rfl

/-- The underlying element of `autGamma' τ γ` is `autGammaTop' τ γ.val`. -/
@[simp] theorem autGamma'_val (τ : M ≃[LRV] M) (γ : Gamma M) : (autGamma' τ γ).val = autGammaTop' τ γ.val := rfl

omit [M ⊨ Axioms.ACVF] in
/-- `autVF' τ` and `autVF' τ.symm` are right-inverses. -/
@[simp] theorem autVF'_symm_apply (τ : M ≃[LRV] M) (x : VFType (M := M)) :
    autVF' τ (autVF' τ.symm x) = x := Subtype.ext (τ.apply_symm_apply x.val)

omit [M ⊨ Axioms.ACVF] in
/-- `autVF' τ` and `autVF' τ.symm` are left-inverses. -/
@[simp] theorem autVF'_apply_symm (τ : M ≃[LRV] M) (x : VFType (M := M)) :
    autVF' τ.symm (autVF' τ x) = x := Subtype.ext (τ.symm_apply_apply x.val)

omit [M ⊨ Axioms.ACVF] in
/-- `autVF'` is functorial with respect to composition of automorphisms. -/
theorem autVF'_comp (τ₁ τ₂ : M ≃[LRV] M) (x : VFType (M := M)) :
    autVF' (τ₂.comp τ₁) x = autVF' τ₂ (autVF' τ₁ x) := rfl

omit [M ⊨ Axioms.ACVF] in
/-- The identity automorphism acts identically on `VF`. -/
@[simp] theorem autVF'_refl (x : VFType (M := M)) : autVF' (Language.Equiv.refl LRV M) x = x := rfl

omit [M ⊨ Axioms.ACVF] in
/-- `autRV' τ` and `autRV' τ.symm` are right-inverses. -/
@[simp] theorem autRV'_symm_apply (τ : M ≃[LRV] M) (t : RVInfinity M) :
    autRV' τ (autRV' τ.symm t) = t := Subtype.ext (τ.apply_symm_apply t.val)

omit [M ⊨ Axioms.ACVF] in
/-- `autRV' τ` and `autRV' τ.symm` are left-inverses. -/
@[simp] theorem autRV'_apply_symm (τ : M ≃[LRV] M) (t : RVInfinity M) :
    autRV' τ.symm (autRV' τ t) = t := Subtype.ext (τ.symm_apply_apply t.val)

omit [M ⊨ Axioms.ACVF] in
/-- `autRV'` is functorial with respect to composition of automorphisms. -/
theorem autRV'_comp (τ₁ τ₂ : M ≃[LRV] M) (t : RVInfinity M) :
    autRV' (τ₂.comp τ₁) t = autRV' τ₂ (autRV' τ₁ t) := rfl

/-- `autVF` as a ring automorphism of `VF`. -/
def autVFRingEquiv (τ : M ≃[LRV] M) : VFType (M := M) ≃+* VFType (M := M) where
  toFun := autVF' τ
  invFun := autVF' τ.symm
  left_inv := autVF'_apply_symm τ
  right_inv := autVF'_symm_apply τ
  map_mul' x y := Subtype.ext (map_iVFMul τ x.val y.val)
  map_add' x y := Subtype.ext (map_iVFAdd τ x.val y.val)

/-- Evaluation of `autVFRingEquiv τ` agrees with `autVF' τ`. -/
@[simp] theorem autVFRingEquiv_apply (τ : M ≃[LRV] M) (x : VFType (M := M)) :
    autVFRingEquiv τ x = autVF' τ x := rfl

/-- The inverse of `autVFRingEquiv τ` is `autVFRingEquiv τ.symm`. -/
@[simp] theorem autVFRingEquiv_symm (τ : M ≃[LRV] M) :
    (autVFRingEquiv τ).symm = autVFRingEquiv τ.symm := rfl

/-- `autVF'` preserves `0`. -/
theorem autVF'_zero (τ : M ≃[LRV] M) : autVF' τ 0 = 0 := (autVFRingEquiv τ).map_zero
/-- `autVF'` preserves `1`. -/
theorem autVF'_one (τ : M ≃[LRV] M) : autVF' τ 1 = 1 := (autVFRingEquiv τ).map_one
/-- `autVF'` preserves addition. -/
theorem autVF'_add (τ : M ≃[LRV] M) (x y : VFType (M := M)) : autVF' τ (x + y) = autVF' τ x + autVF' τ y :=
  (autVFRingEquiv τ).map_add x y
/-- `autVF'` preserves subtraction. -/
theorem autVF'_sub (τ : M ≃[LRV] M) (x y : VFType (M := M)) : autVF' τ (x - y) = autVF' τ x - autVF' τ y :=
  (autVFRingEquiv τ).map_sub x y
/-- `autVF'` preserves negation. -/
theorem autVF'_neg (τ : M ≃[LRV] M) (x : VFType (M := M)) : autVF' τ (-x) = -autVF' τ x :=
  (autVFRingEquiv τ).map_neg x
/-- `autVF'` preserves multiplication. -/
theorem autVF'_mul (τ : M ≃[LRV] M) (x y : VFType (M := M)) : autVF' τ (x * y) = autVF' τ x * autVF' τ y :=
  (autVFRingEquiv τ).map_mul x y
/-- `autVF'` preserves division. -/
theorem autVF'_div (τ : M ≃[LRV] M) (x y : VFType (M := M)) : autVF' τ (x / y) = autVF' τ x / autVF' τ y :=
  map_div₀ (autVFRingEquiv τ) x y
/-- `autVF'` preserves natural-number powers. -/
theorem autVF'_pow (τ : M ≃[LRV] M) (x : VFType (M := M)) (n : ℕ) : autVF' τ (x ^ n) = autVF' τ x ^ n :=
  map_pow (autVFRingEquiv τ) x n
/-- `autVF'` preserves integer powers. -/
theorem autVF'_zpow (τ : M ≃[LRV] M) (x : VFType (M := M)) (n : ℤ) : autVF' τ (x ^ n) = autVF' τ x ^ n :=
  map_zpow₀ (autVFRingEquiv τ) x n
/-- `autVF'` is injective. -/
theorem autVF'_injective (τ : M ≃[LRV] M) : Function.Injective (autVF' τ) :=
  (autVFRingEquiv τ).injective

/-- `autRV'` commutes with the encoded `rv` map from `VF` to `RV_∞`. -/
theorem autRV'_encodedRv (τ : M ≃[LRV] M) (x : VFType (M := M)) :
    autRV' τ (CanonicalRV.encodedRv x) = CanonicalRV.encodedRv (autVF' τ x) :=
  Subtype.ext (map_iRv τ x.val)

omit [M ⊨ Axioms.ACVF] in
/-- `autVF'` preserves the valuation divisibility predicate `VFValued.predV`. -/
theorem autVF'_predV_iff (τ : M ≃[LRV] M) (x y : VFType (M := M)) :
    VFValued.predV (autVF' τ x) (autVF' τ y) ↔ VFValued.predV x y := by
  change iLe (iRv (τ y.val)) (iRv (τ x.val)) ↔ iLe (iRv y.val) (iRv x.val)
  rw [← map_iRv τ y.val, ← map_iRv τ x.val]
  exact map_iLe τ (iRv y.val) (iRv x.val)

/-- `autVF'` preserves non-strict inequalities of `ambientValuation`. -/
theorem autVF'_ambientValuation_le_iff (τ : M ≃[LRV] M) (x y : VFType (M := M)) :
    PaperI.Section3.ambientValuation (autVF' τ x) ≤ PaperI.Section3.ambientValuation (autVF' τ y) ↔
      PaperI.Section3.ambientValuation x ≤ PaperI.Section3.ambientValuation y := by
  change Values.presentationValuation (autVF' τ x) ≤ Values.presentationValuation (autVF' τ y) ↔
    Values.presentationValuation x ≤ Values.presentationValuation y
  rw [← Values.presentation_compatible, ← Values.presentation_compatible]
  exact autVF'_predV_iff τ x y

/-- `autVF'` preserves strict inequalities of `ambientValuation`. -/
theorem autVF'_ambientValuation_lt_iff (τ : M ≃[LRV] M) (x y : VFType (M := M)) :
    PaperI.Section3.ambientValuation (autVF' τ x) < PaperI.Section3.ambientValuation (autVF' τ y) ↔
      PaperI.Section3.ambientValuation x < PaperI.Section3.ambientValuation y := by
  simp only [lt_iff_not_ge, autVF'_ambientValuation_le_iff]

/-- `autVF'` preserves membership in the valuation ring (`ambientValuation ≤ 1`). -/
theorem autVF'_ambientValuation_le_one_iff (τ : M ≃[LRV] M) (x : VFType (M := M)) :
    PaperI.Section3.ambientValuation (autVF' τ x) ≤ 1 ↔ PaperI.Section3.ambientValuation x ≤ 1 := by
  have h := autVF'_ambientValuation_le_iff τ x 1
  rwa [autVF'_one, map_one] at h

/-- `autVF'` preserves membership in the maximal ideal (`ambientValuation < 1`). -/
theorem autVF'_ambientValuation_lt_one_iff (τ : M ≃[LRV] M) (x : VFType (M := M)) :
    PaperI.Section3.ambientValuation (autVF' τ x) < 1 ↔ PaperI.Section3.ambientValuation x < 1 := by
  have h := autVF'_ambientValuation_lt_iff τ x 1
  rwa [autVF'_one, map_one] at h

/-! ### Order and group properties of `autGammaTop'` and `autGamma'` -/

/-- `autGammaTop' τ` and `autGammaTop' τ.symm` are right-inverses. -/
@[simp] theorem autGammaTop'_symm_apply (τ : M ≃[LRV] M) (γ : Values.GammaTop (M := M)) :
    autGammaTop' τ (autGammaTop' τ.symm γ) = γ := by
  refine Quotient.inductionOn γ fun t => ?_
  change Values.vrv (autRV' τ (autRV' τ.symm t)) = Values.vrv t
  rw [autRV'_symm_apply]

/-- `autGammaTop' τ` and `autGammaTop' τ.symm` are left-inverses. -/
@[simp] theorem autGammaTop'_apply_symm (τ : M ≃[LRV] M) (γ : Values.GammaTop (M := M)) :
    autGammaTop' τ.symm (autGammaTop' τ γ) = γ := by
  refine Quotient.inductionOn γ fun t => ?_
  change Values.vrv (autRV' τ.symm (autRV' τ t)) = Values.vrv t
  rw [autRV'_apply_symm]

/-- `autGammaTop'` is functorial with respect to composition of automorphisms. -/
theorem autGammaTop'_comp (τ₁ τ₂ : M ≃[LRV] M) (γ : Values.GammaTop (M := M)) :
    autGammaTop' (τ₂.comp τ₁) γ = autGammaTop' τ₂ (autGammaTop' τ₁ γ) := by
  refine Quotient.inductionOn γ fun t => rfl

/-- `autGammaTop'` preserves the non-strict order on `Γ_∞`. -/
theorem autGammaTop'_le_iff (τ : M ≃[LRV] M) (a b : Values.GammaTop (M := M)) :
    autGammaTop' τ a ≤ autGammaTop' τ b ↔ a ≤ b := by
  refine Quotient.inductionOn₂ a b fun t u => ?_
  change Values.vrv (autRV' τ t) ≤ Values.vrv (autRV' τ u) ↔ Values.vrv t ≤ Values.vrv u
  rw [Values.vrv_le_iff, Values.vrv_le_iff]
  exact map_iLe τ t.val u.val

/-- `autGammaTop'` preserves the strict order on `Γ_∞`. -/
theorem autGammaTop'_lt_iff (τ : M ≃[LRV] M) (a b : Values.GammaTop (M := M)) :
    autGammaTop' τ a < autGammaTop' τ b ↔ a < b := by
  simp only [lt_iff_not_ge, autGammaTop'_le_iff]

/-- `autGammaTop'` commutes with the valuation `Values.vfValueHom`. -/
theorem autGammaTop'_vfValue (τ : M ≃[LRV] M) (x : VFType (M := M)) :
    autGammaTop' τ (Values.vfValueHom x) = Values.vfValueHom (autVF' τ x) := by
  change Values.vrv (autRV' τ (CanonicalRV.encodedRv x)) = Values.vrv (CanonicalRV.encodedRv (autVF' τ x))
  rw [autRV'_encodedRv]

/-- `autGammaTop'` fixes `0` in `Γ_∞`. -/
theorem autGammaTop'_zero (τ : M ≃[LRV] M) : autGammaTop' τ (0 : Values.GammaTop (M := M)) = 0 := by
  rw [← Values.infinity_eq_zero]
  exact autGammaTop'_infinity τ

/-- `autGammaTop'` fixes `1` in `Γ_∞`. -/
theorem autGammaTop'_one (τ : M ≃[LRV] M) : autGammaTop' τ (1 : Values.GammaTop (M := M)) = 1 := by
  rw [← Values.vf_value_one (M := M)]
  change autGammaTop' τ (Values.vfValueHom (1 : VFType (M := M))) = Values.vfValueHom (1 : VFType (M := M))
  rw [autGammaTop'_vfValue, autVF'_one]

/-- `autGammaTop'` preserves multiplication in `Γ_∞`. -/
theorem autGammaTop'_mul (τ : M ≃[LRV] M) (a b : Values.GammaTop (M := M)) :
    autGammaTop' τ (a * b) = autGammaTop' τ a * autGammaTop' τ b := by
  refine Quotient.inductionOn₂ a b fun t u => ?_
  obtain ⟨x, hx⟩ := CanonicalRV.encodedRv_surjective (M := M) t
  obtain ⟨y, hy⟩ := CanonicalRV.encodedRv_surjective (M := M) u
  subst hx; subst hy
  change autGammaTop' τ (Values.vfValueHom x * Values.vfValueHom y) =
    autGammaTop' τ (Values.vfValueHom x) * autGammaTop' τ (Values.vfValueHom y)
  rw [← map_mul, autGammaTop'_vfValue, autVF'_mul, map_mul, autGammaTop'_vfValue, autGammaTop'_vfValue]

/-- `autGamma' τ` and `autGamma' τ.symm` are right-inverses. -/
@[simp] theorem autGamma'_symm_apply (τ : M ≃[LRV] M) (γ : Gamma M) :
    autGamma' τ (autGamma' τ.symm γ) = γ := Subtype.ext (autGammaTop'_symm_apply τ γ.val)

/-- `autGamma' τ` and `autGamma' τ.symm` are left-inverses. -/
@[simp] theorem autGamma'_apply_symm (τ : M ≃[LRV] M) (γ : Gamma M) :
    autGamma' τ.symm (autGamma' τ γ) = γ := Subtype.ext (autGammaTop'_apply_symm τ γ.val)

/-- `autGamma'` is functorial with respect to composition of automorphisms. -/
theorem autGamma'_comp (τ₁ τ₂ : M ≃[LRV] M) (γ : Gamma M) :
    autGamma' (τ₂.comp τ₁) γ = autGamma' τ₂ (autGamma' τ₁ γ) :=
  Subtype.ext (autGammaTop'_comp τ₁ τ₂ γ.val)

/-- `autGamma'` preserves the non-strict order on `Γ`. -/
theorem autGamma'_le_iff (τ : M ≃[LRV] M) (a b : Gamma M) :
    autGamma' τ a ≤ autGamma' τ b ↔ a ≤ b :=
  autGammaTop'_le_iff τ a.val b.val

/-- `autGamma'` preserves the strict order on `Γ`. -/
theorem autGamma'_lt_iff (τ : M ≃[LRV] M) (a b : Gamma M) :
    autGamma' τ a < autGamma' τ b ↔ a < b :=
  autGammaTop'_lt_iff τ a.val b.val

/-- `autGamma` as a multiplicative equivalence of `Γ`. -/
def autGammaMulEquiv (τ : M ≃[LRV] M) : Gamma M ≃* Gamma M where
  toFun := autGamma' τ
  invFun := autGamma' τ.symm
  left_inv := autGamma'_apply_symm τ
  right_inv := autGamma'_symm_apply τ
  map_mul' a b := Subtype.ext (autGammaTop'_mul τ a.val b.val)

/-- `autGamma'` fixes `1`. -/
theorem autGamma'_one (τ : M ≃[LRV] M) : autGamma' τ 1 = 1 := (autGammaMulEquiv τ).map_one
/-- `autGamma'` preserves multiplication. -/
theorem autGamma'_mul (τ : M ≃[LRV] M) (a b : Gamma M) : autGamma' τ (a * b) = autGamma' τ a * autGamma' τ b :=
  (autGammaMulEquiv τ).map_mul a b
/-- `autGamma'` preserves inverses. -/
theorem autGamma'_inv (τ : M ≃[LRV] M) (a : Gamma M) : autGamma' τ a⁻¹ = (autGamma' τ a)⁻¹ :=
  (autGammaMulEquiv τ).map_inv a
/-- `autGamma'` preserves division. -/
theorem autGamma'_div (τ : M ≃[LRV] M) (a b : Gamma M) : autGamma' τ (a / b) = autGamma' τ a / autGamma' τ b :=
  (autGammaMulEquiv τ).map_div a b
/-- `autGamma'` preserves integer powers. -/
theorem autGamma'_zpow (τ : M ≃[LRV] M) (a : Gamma M) (n : ℤ) : autGamma' τ (a ^ n) = autGamma' τ a ^ n :=
  map_zpow (autGammaMulEquiv τ) a n

/-- `autGamma'` commutes with the finite valuation `vfFiniteValue`. -/
theorem autGamma'_vfFiniteValue (τ : M ≃[LRV] M) (x : VFType (M := M)) (hx : x ≠ 0) :
    autGamma' τ (PaperI.Section4.vfFiniteValue x hx) =
      PaperI.Section4.vfFiniteValue (autVF' τ x) (fun h => hx ((autVF'_injective τ) (h.trans (autVF'_zero τ).symm))) := by
  apply Subtype.ext
  change autGammaTop' τ (Values.vfValueHom x) = Values.vfValueHom (autVF' τ x)
  exact autGammaTop'_vfValue τ x

/-- `autGamma'` commutes with `Values.gammaOf`. -/
theorem autGamma'_gammaOf (τ : M ≃[LRV] M) (t : RVInfinity M) (ht : t.val ≠ iRVZero) :
    autGamma' τ (Values.gammaOf t ht) =
      Values.gammaOf (autRV' τ t) (fun h => ht (τ.injective (h.trans (map_iRVZero τ).symm))) := rfl

omit [M ⊨ Axioms.ACVF] in
/-- An `LRV`-automorphism preserves the predicate `NonzeroRV`. -/
theorem nonzeroRV_map_iff (τ : M ≃[LRV] M) (x : M) :
    GammaParameters.NonzeroRV (τ x) ↔ GammaParameters.NonzeroRV x := by
  unfold GammaParameters.NonzeroRV
  rw [map_iRV]
  refine and_congr Iff.rfl ?_
  conv_lhs => rw [← map_iRVZero τ]
  exact τ.injective.ne_iff

/-- `autGamma'` commutes with `GammaParameters.codeValue` on nonzero `RV` elements. -/
theorem codeValue_map (τ : M ≃[LRV] M) (x : M) (hx : GammaParameters.NonzeroRV x) :
    GammaParameters.codeValue (τ x) = autGamma' τ (GammaParameters.codeValue x) := by
  have hx' : GammaParameters.NonzeroRV (τ x) := (nonzeroRV_map_iff τ x).mpr hx
  rw [GammaParameters.codeValue, dite_eq_left hx', GammaParameters.codeValue, dite_eq_left hx]
  rfl

/-- An `LRV`-automorphism transports the `RV`-pullback of a singleton in `Γ`. -/
theorem mem_gammaPullback_singleton_iff (τ : M ≃[LRV] M) (γ : Gamma M) (x : M) :
    τ x ∈ Values.gammaPullback {autGamma' τ γ} ↔ x ∈ Values.gammaPullback {γ} := by
  constructor
  · rintro ⟨hRV, h0, hγ⟩
    have hx : GammaParameters.NonzeroRV x := (nonzeroRV_map_iff τ x).mp ⟨hRV, h0⟩
    refine ⟨hx.1, hx.2, ?_⟩
    have h1 : autGamma' τ (Values.gammaOf ⟨x, hx.1⟩ hx.2) = autGamma' τ γ := hγ
    exact (autGammaMulEquiv τ).injective h1
  · rintro ⟨hRV, h0, hγ⟩
    have hx' : GammaParameters.NonzeroRV (τ x) := (nonzeroRV_map_iff τ x).mpr ⟨hRV, h0⟩
    refine ⟨hx'.1, hx'.2, ?_⟩
    exact congrArg (autGamma' τ) hγ

/-! ### Homeomorphism on `VF` for the `Valued` topology -/

private theorem valued_valueGroup_surj (γ : (Valued.v (R := VF M) (Γ₀ := ModelValueGroup M)).ValueGroup₀ˣ) :
    ∃ c : VF M, c ≠ 0 ∧ (Valued.v (R := VF M)).restrict c = γ.val := by
  obtain ⟨c, hc⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
    (f := (Valued.v (R := VF M) (Γ₀ := ModelValueGroup M) : VF M →*₀ ModelValueGroup M)) γ.val
  have hc0 : c ≠ 0 := by
    intro h
    have : γ.val = 0 := by rw [← hc, h, map_zero]
    exact γ.ne_zero this
  exact ⟨c, hc0, hc⟩

/-- `autVF' τ` is continuous for the `Valued` topology on `VF M`. -/
theorem autVF'_continuous (τ : M ≃[LRV] M) : Continuous (autVF' τ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Filter.tendsto_def]
  intro s hs
  rw [Valued.mem_nhds] at hs ⊢
  obtain ⟨γ, hγ⟩ := hs
  obtain ⟨c, hc0, hc⟩ := valued_valueGroup_surj γ
  let c' : VF M := autVF' τ.symm c
  have hc'0 : c' ≠ 0 := fun h => hc0 ((autVF'_injective τ.symm) (h.trans (autVF'_zero τ.symm).symm))
  have hrc' : (Valued.v (R := VF M)).restrict c' ≠ 0 := by
    intro h
    have : Valued.v (R := VF M) c' = 0 := by
      have := congrArg MonoidWithZeroHom.ValueGroup₀.embedding h
      simpa using this
    exact hc'0 ((Valuation.zero_iff _).mp this)
  refine ⟨Units.mk0 _ hrc', fun y hy => hγ ?_⟩
  change (Valued.v (R := VF M)).restrict (autVF' τ y - autVF' τ x) < γ.val
  rw [← hc, ← autVF'_sub]
  rw [Valuation.restrict_lt_iff]
  change (Valued.v (R := VF M)).restrict (y - x) < (Valued.v (R := VF M)).restrict c' at hy
  rw [Valuation.restrict_lt_iff] at hy
  have hlt : Valued.v (R := VF M) (y - x) < Valued.v (R := VF M) c' := hy
  have hlt' := (autVF'_ambientValuation_lt_iff τ (y - x) c').mpr hlt
  rw [show autVF' τ c' = c from autVF'_symm_apply τ c] at hlt'
  exact hlt'

/-- `autVF` as a homeomorphism of `VF` with the `Valued` topology. -/
def autVFHomeomorph (τ : M ≃[LRV] M) : VF M ≃ₜ VF M where
  toFun := autVF' τ
  invFun := autVF' τ.symm
  left_inv := autVF'_apply_symm τ
  right_inv := autVF'_symm_apply τ
  continuous_toFun := autVF'_continuous τ
  continuous_invFun := autVF'_continuous τ.symm

/-- Coordinatewise action of `τ` on `Fin n → VF M` as a homeomorphism. -/
def autVFTupleHomeomorph (τ : M ≃[LRV] M) (n : ℕ) : (Fin n → VF M) ≃ₜ (Fin n → VF M) :=
  Homeomorph.piCongrRight (fun _ => autVFHomeomorph τ)

omit [M ⊨ Axioms.ACVF] in
/-- `autMixed' τ h` and `autMixed' τ.symm h.symm` are right-inverses. -/
theorem autMixed'_symm_apply (τ : M ≃[LRV] M) {n m m' : ℕ} (h : m = m') (p : Mixed M n m') :
    autMixed' τ h (autMixed' τ.symm h.symm p) = p := by
  refine Prod.ext (funext fun i => autVF'_symm_apply τ _) (funext fun j => ?_)
  simp [autMixed']

omit [M ⊨ Axioms.ACVF] in
/-- `autMixed' τ h` and `autMixed' τ.symm h.symm` are left-inverses. -/
theorem autMixed'_apply_symm (τ : M ≃[LRV] M) {n m m' : ℕ} (h : m = m') (p : Mixed M n m) :
    autMixed' τ.symm h.symm (autMixed' τ h p) = p := by
  refine Prod.ext (funext fun i => autVF'_apply_symm τ _) (funext fun j => ?_)
  simp [autMixed']

omit [M ⊨ Axioms.ACVF] in
/-- `autMixed' τ h` is bijective. -/
theorem autMixed'_bijective (τ : M ≃[LRV] M) {n m m' : ℕ} (h : m = m') :
    Function.Bijective (autMixed' τ (n := n) h) :=
  ⟨fun p q hpq => by
      have := congrArg (autMixed' τ.symm h.symm) hpq
      rwa [autMixed'_apply_symm, autMixed'_apply_symm] at this,
    fun q => ⟨autMixed' τ.symm h.symm q, autMixed'_symm_apply τ h q⟩⟩

omit [M ⊨ Axioms.ACVF] in
/-- Transport of `Bounded.adjoinPt S a` along `τ`. -/
theorem image_adjoinPt' (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (a : Fin n → VFType (M := M)) :
    τ '' Bounded.adjoinPt S a = Bounded.adjoinPt T (fun i => autVF' τ (a i)) := by
  unfold Bounded.adjoinPt
  rw [Set.image_union, hST]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range, vfValues, autVF'_val]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(a i).val, ⟨i, rfl⟩, rfl⟩

end SortActions

/-! ### Model-theoretic transport of definability and definable closure -/

section Definability

variable {L : Language} {M : Type} [L.Structure M]

/-- An `L`-automorphism carries `S`-definable sets to `(τ '' S)`-definable sets. -/
theorem definable_image_comp (τ : M ≃[L] M) {S T : Set M} (hST : τ '' S = T) {α : Type*}
    {X : Set (α → M)} (hX : S.Definable L X) :
    T.Definable L ((fun v : α → M => τ ∘ v) '' X) := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hX
  rw [Set.definable_iff_exists_formula_sum]
  let eS : S ≃ T :=
    { toFun := fun s => ⟨τ s.val, hST ▸ Set.mem_image_of_mem τ s.property⟩
      invFun := fun t => ⟨τ.symm t.val, by
        have ht : t.val ∈ τ '' S := hST.symm ▸ t.property
        obtain ⟨s, hs, hst⟩ := ht
        rwa [← hst, τ.symm_apply_apply]⟩
      left_inv := fun s => Subtype.ext (τ.symm_apply_apply s.val)
      right_inv := fun t => Subtype.ext (τ.apply_symm_apply t.val) }
  refine ⟨φ.relabel (Sum.map eS id), ?_⟩
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq, Formula.realize_relabel]
  have hv : Sum.elim ((↑) : T → M) w ∘ Sum.map eS id =
      τ ∘ Sum.elim ((↑) : S → M) (τ.symm ∘ w) := by
    funext z
    cases z with
    | inl s => rfl
    | inr i => exact (τ.apply_symm_apply (w i)).symm
  rw [hv, StrongHomClass.realize_formula τ φ]
  have hmem : φ.Realize (Sum.elim (↑) (τ.symm ∘ w)) ↔ τ.symm ∘ w ∈ X := by
    rw [hφ]; rfl
  rw [hmem]
  constructor
  · rintro ⟨v, hvX, rfl⟩
    have : τ.symm ∘ (τ ∘ v) = v := by funext i; exact τ.symm_apply_apply (v i)
    rwa [this]
  · intro hw
    exact ⟨τ.symm ∘ w, hw, by funext i; exact τ.apply_symm_apply (w i)⟩

/-- An `L`-automorphism fixing `S` pointwise preserves every `S`-definable set. -/
theorem definable_fixed_iff (τ : M ≃[L] M) {S : Set M} (hfix : ∀ s ∈ S, τ s = s) {α : Type*}
    {X : Set (α → M)} (hX : S.Definable L X) (v : α → M) :
    τ ∘ v ∈ X ↔ v ∈ X := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hX
  rw [hφ]
  have hv : τ ∘ Sum.elim ((↑) : S → M) v = Sum.elim ((↑) : S → M) (τ ∘ v) := by
    funext z
    cases z with
    | inl s => exact hfix s.val s.property
    | inr i => rfl
  have he := StrongHomClass.realize_formula τ φ (v := Sum.elim ((↑) : S → M) v)
  rw [hv] at he
  exact he

/-- An `L`-automorphism carries unary `S`-definable sets to unary `(τ '' S)`-definable sets. -/
theorem definable₁_image (τ : M ≃[L] M) {S T : Set M} (hST : τ '' S = T)
    {A : Set M} (hA : S.Definable₁ L A) : T.Definable₁ L (τ '' A) := by
  have h := definable_image_comp τ hST hA
  change T.Definable L {x : Fin 1 → M | x 0 ∈ τ '' A}
  convert h using 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, hv⟩
    refine ⟨fun _ => a, ha, ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    exact hv
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u 0, hu, rfl⟩

/-- An `L`-automorphism fixing `S` pointwise preserves every unary `S`-definable set. -/
theorem definable₁_fixed_iff (τ : M ≃[L] M) {S : Set M} (hfix : ∀ s ∈ S, τ s = s)
    {A : Set M} (hA : S.Definable₁ L A) (x : M) : τ x ∈ A ↔ x ∈ A := by
  have h := definable_fixed_iff τ hfix hA (fun _ : Fin 1 => x)
  exact h

end Definability

section DefinableClosureTransport

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Definable closure commutes with automorphisms. -/
theorem image_definableClosure (hc : CanonicalStructure.IsCanonical (M := M))
    (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) :
    τ '' definableClosure S = definableClosure T := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_definableClosure_iff_raw hc] at hx ⊢
    simpa only [Set.image_singleton] using definable₁_image τ hST hx
  · intro hy
    refine ⟨τ.symm y, ?_, τ.apply_symm_apply y⟩
    rw [mem_definableClosure_iff_raw hc] at hy ⊢
    have hTS : τ.symm '' T = S := by
      rw [← hST, Set.image_image]
      simp [Set.image_id']
    simpa only [Set.image_singleton] using definable₁_image τ.symm hTS hy

/-- Two automorphisms agreeing on `S` agree on `definableClosure S`. -/
theorem eqOn_definableClosure (hc : CanonicalStructure.IsCanonical (M := M))
    (τ τ' : M ≃[LRV] M) {S : Set M} (h : ∀ s ∈ S, τ s = τ' s) :
    ∀ x ∈ definableClosure S, τ x = τ' x := by
  intro x hx
  rw [mem_definableClosure_iff_raw hc] at hx
  let σ : M ≃[LRV] M := τ'.symm.comp τ
  have hfix : ∀ s ∈ S, σ s = s := fun s hs => by
    show τ'.symm (τ s) = s
    rw [h s hs, τ'.symm_apply_apply]
  have hσx : σ x ∈ ({x} : Set M) := (definable₁_fixed_iff σ hfix hx x).mpr rfl
  have he : τ'.symm (τ x) = x := Set.mem_singleton_iff.mp hσx
  calc τ x = τ' (τ'.symm (τ x)) := (τ'.apply_symm_apply (τ x)).symm
    _ = τ' x := congrArg τ' he

end DefinableClosureTransport

/-! ### Automorphism action on definable spaces, sets, maps, and `VF`-dimension -/

section SpaceAut

variable {M : Type} [LRV.Structure M]

/-- An action of `τ : M ≃[LRV] M` on a definable presentation `Space LRV M`, compatible with
`domain` and `decode`. -/
structure SpaceAut (τ : M ≃[LRV] M) (P : Space LRV M) where
  equiv : P.Carrier ≃ P.Carrier
  mem_domain : ∀ z : P.Index → M, z ∈ P.domain ↔ τ ∘ z ∈ P.domain
  decode_comp : ∀ (z : P.Index → M) (hz : z ∈ P.domain),
    P.decode ⟨τ ∘ z, (mem_domain z).mp hz⟩ = equiv (P.decode ⟨z, hz⟩)

namespace SpaceAut

variable {τ : M ≃[LRV] M} {P Q : Space LRV M}

/-- Compatibility of `P.decode` with `τ.symm` and `e.equiv.symm`. -/
theorem decode_symm_comp (e : SpaceAut τ P) (z : P.Index → M) (hz : z ∈ P.domain) :
    P.decode ⟨τ.symm ∘ z, (e.mem_domain (τ.symm ∘ z)).mpr (by
      have h : τ ∘ (τ.symm ∘ z) = z := by funext i; exact τ.apply_symm_apply (z i)
      rwa [h])⟩ = e.equiv.symm (P.decode ⟨z, hz⟩) := by
  apply e.equiv.injective
  rw [e.equiv.apply_symm_apply, ← e.decode_comp]
  congr 1
  apply Subtype.ext
  funext i
  exact τ.apply_symm_apply (z i)

/-- The inverse `SpaceAut` along `τ.symm`. -/
def symm (e : SpaceAut τ P) : SpaceAut τ.symm P where
  equiv := e.equiv.symm
  mem_domain z := by
    have h := e.mem_domain (τ.symm ∘ z)
    have hcomp : τ ∘ (τ.symm ∘ z) = z := by funext i; exact τ.apply_symm_apply (z i)
    rw [hcomp] at h
    exact h.symm
  decode_comp z hz := e.decode_symm_comp z hz

/-- Product of `SpaceAut`s. -/
def prod (eP : SpaceAut τ P) (eQ : SpaceAut τ Q) : SpaceAut τ (P.prod Q) where
  equiv := eP.equiv.prodCongr eQ.equiv
  mem_domain z := and_congr (eP.mem_domain (z ∘ Sum.inl)) (eQ.mem_domain (z ∘ Sum.inr))
  decode_comp z hz := Prod.ext (eP.decode_comp (z ∘ Sum.inl) hz.1) (eQ.decode_comp (z ∘ Sum.inr) hz.2)

/-- Finite power of a `SpaceAut`. -/
def power (eP : SpaceAut τ P) (ι : Type) [Finite ι] : SpaceAut τ (P.power ι) where
  equiv := Equiv.piCongrRight (fun _ => eP.equiv)
  mem_domain z := forall_congr' fun i => eP.mem_domain (fun j => z (i, j))
  decode_comp z hz := funext fun i => eP.decode_comp (fun j => z (i, j)) (hz i)

/-- Transport of a `DefSet` along `τ`. -/
def transportDefSet (e : SpaceAut τ P) {S T : Set M} (hST : τ '' S = T) (A : DefSet P S) :
    DefSet P T where
  carrier := e.equiv '' A.carrier
  definable := by
    have h := definable_image_comp τ hST A.definable
    change T.Definable LRV (P.preimage (e.equiv '' A.carrier))
    convert h using 1
    ext w
    constructor
    · rintro ⟨hw, x, hxA, hwx⟩
      have hw' : τ.symm ∘ w ∈ P.domain := (e.symm.mem_domain w).mp hw
      refine ⟨τ.symm ∘ w, ⟨hw', ?_⟩, by funext i; exact τ.apply_symm_apply (w i)⟩
      rw [e.decode_symm_comp w hw, ← hwx, e.equiv.symm_apply_apply]
      exact hxA
    · rintro ⟨z, ⟨hz, hzA⟩, rfl⟩
      exact ⟨(e.mem_domain z).mp hz, P.decode ⟨z, hz⟩, hzA, (e.decode_comp z hz).symm⟩

/-- The carrier of a transported `DefSet` is the image of its carrier under `e.equiv`. -/
@[simp] theorem transportDefSet_carrier (e : SpaceAut τ P) {S T : Set M} (hST : τ '' S = T)
    (A : DefSet P S) : (e.transportDefSet hST A).carrier = e.equiv '' A.carrier := rfl

/-- Extensionality for `DefSet`: two definable sets with the same carrier are equal. -/
theorem defSet_ext {P : Space LRV M} {S : Set M} {A B : DefSet P S} (h : A.carrier = B.carrier) :
    A = B := by
  cases A; cases B; cases h; rfl

/-- Transport of the ambient definable set `DefSet.univ` is `DefSet.univ`. -/
theorem transportDefSet_univ (e : SpaceAut τ P) {S T : Set M} (hST : τ '' S = T) :
    e.transportDefSet hST (DefSet.univ P S) = DefSet.univ P T := by
  apply defSet_ext
  simp [DefSet.univ, e.equiv.surjective.range_eq]

/-- Transport of a `Map` along `τ`. -/
def transportMap (eP : SpaceAut τ P) (eQ : SpaceAut τ Q) {S T : Set M} (hST : τ '' S = T)
    {A : DefSet P S} {B : DefSet Q S} (f : Map A B) :
    Map (eP.transportDefSet hST A) (eQ.transportDefSet hST B) where
  toFun q :=
    have hq : eP.equiv.symm q.val ∈ A.carrier := by
      obtain ⟨p, hp, hpq⟩ := q.property
      rwa [← hpq, eP.equiv.symm_apply_apply]
    ⟨eQ.equiv (f ⟨eP.equiv.symm q.val, hq⟩).val,
      Set.mem_image_of_mem eQ.equiv (f ⟨eP.equiv.symm q.val, hq⟩).property⟩
  graph_definable := by
    have h := definable_image_comp τ hST f.graph_definable
    change T.Definable LRV (P.relation Q _)
    convert h using 1
    ext w
    constructor
    · rintro ⟨hwl, hwr, q, hql, hqr⟩
      have hwl' : τ.symm ∘ (w ∘ Sum.inl) ∈ P.domain := (eP.symm.mem_domain _).mp hwl
      have hwr' : τ.symm ∘ (w ∘ Sum.inr) ∈ Q.domain := (eQ.symm.mem_domain _).mp hwr
      refine ⟨τ.symm ∘ w, ⟨hwl', hwr', ?_⟩, by funext i; exact τ.apply_symm_apply (w i)⟩
      have hqA : eP.equiv.symm q.val ∈ A.carrier := by
        obtain ⟨p, hp, hpq⟩ := q.property
        rwa [← hpq, eP.equiv.symm_apply_apply]
      refine ⟨⟨eP.equiv.symm q.val, hqA⟩, ?_, ?_⟩
      · show eP.equiv.symm q.val = P.decode ⟨τ.symm ∘ (w ∘ Sum.inl), hwl'⟩
        rw [eP.decode_symm_comp _ hwl, hql]
      · show (f ⟨eP.equiv.symm q.val, hqA⟩).val = Q.decode ⟨τ.symm ∘ (w ∘ Sum.inr), hwr'⟩
        rw [eQ.decode_symm_comp _ hwr, ← hqr]
        exact (eQ.equiv.symm_apply_apply _).symm
    · rintro ⟨z, ⟨hzl, hzr, a, hal, har⟩, rfl⟩
      have hwl : (τ ∘ z) ∘ Sum.inl ∈ P.domain := (eP.mem_domain _).mp hzl
      have hwr : (τ ∘ z) ∘ Sum.inr ∈ Q.domain := (eQ.mem_domain _).mp hzr
      refine ⟨hwl, hwr, ⟨eP.equiv a.val, Set.mem_image_of_mem eP.equiv a.property⟩, ?_, ?_⟩
      · show eP.equiv a.val = P.decode ⟨τ ∘ (z ∘ Sum.inl), hwl⟩
        rw [eP.decode_comp _ hzl, hal]
      · show eQ.equiv (f ⟨eP.equiv.symm (eP.equiv a.val), _⟩).val =
          Q.decode ⟨τ ∘ (z ∘ Sum.inr), hwr⟩
        rw [eQ.decode_comp _ hzr, ← har]
        exact congrArg eQ.equiv (congrArg Subtype.val (congrArg f (Subtype.ext (eP.equiv.symm_apply_apply a.val))))

/-- Value of a transported definable map at a transported point `eP.equiv p`. -/
theorem transportMap_apply (eP : SpaceAut τ P) (eQ : SpaceAut τ Q) {S T : Set M} (hST : τ '' S = T)
    {A : DefSet P S} {B : DefSet Q S} (f : Map A B) (p : A) :
    (eP.transportMap eQ hST f ⟨eP.equiv p.val, Set.mem_image_of_mem eP.equiv p.property⟩).val =
      eQ.equiv (f p).val := by
  change eQ.equiv (f ⟨eP.equiv.symm (eP.equiv p.val), _⟩).val = eQ.equiv (f p).val
  exact congrArg eQ.equiv (congrArg Subtype.val (congrArg f (Subtype.ext (eP.equiv.symm_apply_apply p.val))))

/-- Value of a transported definable map at an arbitrary point `q` of the transported domain. -/
theorem transportMap_apply_val (eP : SpaceAut τ P) (eQ : SpaceAut τ Q) {S T : Set M} (hST : τ '' S = T)
    {A : DefSet P S} {B : DefSet Q S} (f : Map A B) (q : eP.transportDefSet hST A)
    (hq : eP.equiv.symm q.val ∈ A.carrier) :
    (eP.transportMap eQ hST f q).val = eQ.equiv (f ⟨eP.equiv.symm q.val, hq⟩).val := rfl

/-- Transport of the identity map is the identity map. -/
theorem transportMap_id (eP : SpaceAut τ P) {S T : Set M} (hST : τ '' S = T) (A : DefSet P S) :
    eP.transportMap eP hST (Map.id A) = Map.id (eP.transportDefSet hST A) := by
  apply Map.ext
  intro q
  apply Subtype.ext
  exact eP.equiv.apply_symm_apply q.val

/-- Transport of definable maps preserves composition. -/
theorem transportMap_comp (eP : SpaceAut τ P) (eQ : SpaceAut τ Q) {R : Space LRV M}
    (eR : SpaceAut τ R) {S T : Set M} (hST : τ '' S = T)
    {A : DefSet P S} {B : DefSet Q S} {C : DefSet R S} (f : Map A B) (g : Map B C) :
    eP.transportMap eR hST (g.comp f) =
      (eQ.transportMap eR hST g).comp (eP.transportMap eQ hST f) := by
  apply Map.ext
  intro q
  apply Subtype.ext
  change eR.equiv (g (f _)).val = eR.equiv (g ⟨eQ.equiv.symm (eQ.equiv (f _).val), _⟩).val
  exact congrArg eR.equiv (congrArg Subtype.val (congrArg g (Subtype.ext (eQ.equiv.symm_apply_apply _).symm)))

/-- Transport preserves bijectivity of definable maps. -/
theorem transportMap_bijective (eP : SpaceAut τ P) (eQ : SpaceAut τ Q) {S T : Set M} (hST : τ '' S = T)
    {A : DefSet P S} {B : DefSet Q S} {f : Map A B} (hf : Function.Bijective f) :
    Function.Bijective (eP.transportMap eQ hST f) := by
  constructor
  · intro q₁ q₂ hq
    have hval := congrArg Subtype.val hq
    have h1 : (f ⟨eP.equiv.symm q₁.val, _⟩).val = (f ⟨eP.equiv.symm q₂.val, _⟩).val :=
      eQ.equiv.injective hval
    have h2 : (⟨eP.equiv.symm q₁.val, _⟩ : A) = ⟨eP.equiv.symm q₂.val, _⟩ :=
      hf.1 (Subtype.ext h1)
    exact Subtype.ext (eP.equiv.symm.injective (congrArg Subtype.val h2))
  · intro r
    obtain ⟨b, hb, hbr⟩ := r.property
    obtain ⟨a, ha⟩ := hf.2 ⟨b, hb⟩
    refine ⟨⟨eP.equiv a.val, Set.mem_image_of_mem eP.equiv a.property⟩, Subtype.ext ?_⟩
    rw [eP.transportMap_apply eQ hST f a, ha, hbr]

/-- Transport commutes with taking the inverse of a bijective definable map. -/
theorem transportMap_inverse (eP : SpaceAut τ P) (eQ : SpaceAut τ Q) {S T : Set M} (hST : τ '' S = T)
    {A : DefSet P S} {B : DefSet Q S} (f : Map A B) (hf : Function.Bijective f) :
    (eP.transportMap eQ hST f).inverse (eP.transportMap_bijective eQ hST hf) =
      eQ.transportMap eP hST (f.inverse hf) := by
  apply Map.ext
  intro r
  apply (eP.transportMap_bijective eQ hST hf).1
  rw [Map.apply_inverse]
  obtain ⟨b, hb, hbr⟩ := r.property
  have hinv_mem : eQ.equiv.symm r.val ∈ B.carrier := by
    rwa [← hbr, eQ.equiv.symm_apply_apply]
  have hval : (eQ.transportMap eP hST (f.inverse hf) r).val =
      eP.equiv (f.inverse hf ⟨eQ.equiv.symm r.val, hinv_mem⟩).val := rfl
  let a : A := f.inverse hf ⟨eQ.equiv.symm r.val, hinv_mem⟩
  have h1 : eQ.transportMap eP hST (f.inverse hf) r =
      ⟨eP.equiv a.val, Set.mem_image_of_mem eP.equiv a.property⟩ := Subtype.ext hval
  rw [h1]
  apply Subtype.ext
  rw [eP.transportMap_apply eQ hST f a]
  show r.val = eQ.equiv (f (f.inverse hf ⟨eQ.equiv.symm r.val, hinv_mem⟩)).val
  rw [Map.apply_inverse]
  exact (eQ.equiv.apply_symm_apply r.val).symm

/-- Transport preserves the finite-fibres property of definable maps. -/
theorem transportMap_finiteFibres (eP : SpaceAut τ P) (eQ : SpaceAut τ Q) {S T : Set M}
    (hST : τ '' S = T) {A : DefSet P S} {B : DefSet Q S} {f : Map A B} (hf : f.FiniteFibres) :
    (eP.transportMap eQ hST f).FiniteFibres := by
  intro r
  have hrB : eQ.equiv.symm r.val ∈ B.carrier := by
    obtain ⟨b, hb, hbr⟩ := r.property
    rwa [← hbr, eQ.equiv.symm_apply_apply]
  let b : B := ⟨eQ.equiv.symm r.val, hrB⟩
  have hsub : {q : eP.transportDefSet hST A | eP.transportMap eQ hST f q = r} ⊆
      (fun a : A => (⟨eP.equiv a.val, Set.mem_image_of_mem eP.equiv a.property⟩ :
        eP.transportDefSet hST A)) '' {a : A | f a = b} := by
    intro q hq
    have hqA : eP.equiv.symm q.val ∈ A.carrier := by
      obtain ⟨a, ha, haq⟩ := q.property
      rwa [← haq, eP.equiv.symm_apply_apply]
    refine ⟨⟨eP.equiv.symm q.val, hqA⟩, ?_, Subtype.ext (eP.equiv.apply_symm_apply q.val)⟩
    apply Subtype.ext
    have hq' := congrArg Subtype.val hq
    change eQ.equiv (f ⟨eP.equiv.symm q.val, hqA⟩).val = r.val at hq'
    exact (eQ.equiv.symm_apply_eq.mpr hq'.symm).symm
  exact ((hf b).image _).subset hsub

/-- If `τ` fixes `S` pointwise, every `S`-definable set in `P` is invariant under `e.equiv`. -/
theorem fixed_mem_iff (e : SpaceAut τ P) {S : Set M} (hfix : ∀ s ∈ S, τ s = s)
    (A : DefSet P S) (x : P.Carrier) : e.equiv x ∈ A.carrier ↔ x ∈ A.carrier := by
  obtain ⟨z, rfl⟩ := P.onto x
  rw [← e.decode_comp z.val z.property]
  have h1 : (P.decode ⟨τ ∘ z.val, (e.mem_domain z.val).mp z.property⟩ ∈ A.carrier) ↔
      (τ ∘ z.val ∈ P.preimage A.carrier) := (P.preimage_decode A.carrier _).symm
  have h2 : (P.decode z ∈ A.carrier) ↔ (z.val ∈ P.preimage A.carrier) :=
    (P.preimage_decode A.carrier z).symm
  rw [h1, h2]
  exact definable_fixed_iff τ hfix A.definable z.val

/-- If `τ` fixes `S` pointwise, every `S`-definable map commutes with `eP.equiv` and `eQ.equiv`. -/
theorem fixed_map (eP : SpaceAut τ P) (eQ : SpaceAut τ Q) {S : Set M} (hfix : ∀ s ∈ S, τ s = s)
    {A : DefSet P S} {B : DefSet Q S} (f : Map A B) (a : A) :
    eQ.equiv (f a).val = (f ⟨eP.equiv a.val, (eP.fixed_mem_iff hfix A a.val).mpr a.property⟩).val := by
  obtain ⟨za, hza⟩ := P.onto a.val
  obtain ⟨zb, hzb⟩ := Q.onto (f a).val
  have hmem : Sum.elim za.val zb.val ∈ P.relation Q f.graph := by
    rw [P.relation_decode Q f.graph za zb, hza, hzb]
    exact ⟨a, rfl, rfl⟩
  have hmem' := (definable_fixed_iff τ hfix f.graph_definable (Sum.elim za.val zb.val)).mpr hmem
  have hcomp : τ ∘ Sum.elim za.val zb.val = Sum.elim (τ ∘ za.val) (τ ∘ zb.val) := by
    funext i; cases i <;> rfl
  rw [hcomp] at hmem'
  have hza' : τ ∘ za.val ∈ P.domain := (eP.mem_domain za.val).mp za.property
  have hzb' : τ ∘ zb.val ∈ Q.domain := (eQ.mem_domain zb.val).mp zb.property
  have hg := (P.relation_decode Q f.graph ⟨τ ∘ za.val, hza'⟩ ⟨τ ∘ zb.val, hzb'⟩).mp hmem'
  rw [eP.decode_comp za.val za.property, hza, eQ.decode_comp zb.val zb.property, hzb] at hg
  obtain ⟨a', ha', hfa'⟩ := hg
  have ha'_eq : a' = ⟨eP.equiv a.val, (eP.fixed_mem_iff hfix A a.val).mpr a.property⟩ :=
    Subtype.ext ha'
  rw [ha'_eq] at hfa'
  exact hfa'.symm

end SpaceAut

variable [M ⊨ Axioms.ACVF]

/-- `SpaceAut` for `rawVFSpace n`. -/
def rawVFSpaceAut (τ : M ≃[LRV] M) (n : ℕ) : SpaceAut τ (rawVFSpace (M := M) n) where
  equiv := Equiv.piCongrRight (fun _ => (autVFRingEquiv τ).toEquiv)
  mem_domain z := by
    change (z ∈ Set.range (vfValues (M := M) (n := n))) ↔
      (τ ∘ z ∈ Set.range (vfValues (M := M) (n := n)))
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fun i => autVF' τ (x i), rfl⟩
    · rintro ⟨y, hy⟩
      refine ⟨fun i => autVF' τ.symm (y i), ?_⟩
      funext i
      have hi : (y i).val = τ (z i) := congrFun hy i
      show τ.symm (y i).val = z i
      rw [hi, τ.symm_apply_apply]
  decode_comp z hz := by
    apply vfValues_injective
    have hz' : τ ∘ z ∈ (rawVFSpace (M := M) n).domain := by
      obtain ⟨x, hx⟩ := hz
      exact ⟨fun i => autVF' τ (x i), funext fun i => congrArg τ (congrFun hx i)⟩
    have h1 : vfValues ((rawVFSpace (M := M) n).decode ⟨τ ∘ z, hz'⟩) = τ ∘ z :=
      Space.ofEmbedding_decode (vfValues (M := M) (n := n)) vfValues_injective _ ⟨τ ∘ z, hz'⟩
    have h2 : vfValues ((rawVFSpace (M := M) n).decode ⟨z, hz⟩) = z :=
      Space.ofEmbedding_decode (vfValues (M := M) (n := n)) vfValues_injective _ ⟨z, hz⟩
    exact h1.trans (funext fun i => congrArg τ (congrFun h2 i).symm)

/-- `SpaceAut` for `rawRVSpace n`. -/
def rawRVSpaceAut (τ : M ≃[LRV] M) (n : ℕ) : SpaceAut τ (rawRVSpace (M := M) n) where
  equiv := Equiv.piCongrRight (fun _ =>
    { toFun := autRV' τ
      invFun := autRV' τ.symm
      left_inv := autRV'_apply_symm τ
      right_inv := autRV'_symm_apply τ })
  mem_domain z := by
    change (z ∈ Set.range (rvValues (M := M) (n := n))) ↔
      (τ ∘ z ∈ Set.range (rvValues (M := M) (n := n)))
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fun i => autRV' τ (x i), rfl⟩
    · rintro ⟨y, hy⟩
      refine ⟨fun i => autRV' τ.symm (y i), ?_⟩
      funext i
      have hi : (y i).val = τ (z i) := congrFun hy i
      show τ.symm (y i).val = z i
      rw [hi, τ.symm_apply_apply]
  decode_comp z hz := by
    apply rvValues_injective
    have hz' : τ ∘ z ∈ (rawRVSpace (M := M) n).domain := by
      obtain ⟨x, hx⟩ := hz
      exact ⟨fun i => autRV' τ (x i), funext fun i => congrArg τ (congrFun hx i)⟩
    have h1 : rvValues ((rawRVSpace (M := M) n).decode ⟨τ ∘ z, hz'⟩) = τ ∘ z :=
      Space.ofEmbedding_decode (rvValues (M := M) (n := n)) rvValues_injective _ ⟨τ ∘ z, hz'⟩
    have h2 : rvValues ((rawRVSpace (M := M) n).decode ⟨z, hz⟩) = z :=
      Space.ofEmbedding_decode (rvValues (M := M) (n := n)) rvValues_injective _ ⟨z, hz⟩
    exact h1.trans (funext fun i => congrArg τ (congrFun h2 i).symm)

/-- `SpaceAut` for `rawMixedSpace n r`. -/
def rawMixedSpaceAut (τ : M ≃[LRV] M) (n r : ℕ) : SpaceAut τ (rawMixedSpace (M := M) n r) :=
  (rawVFSpaceAut τ n).prod (rawRVSpaceAut τ r)

/-- The equivalence on `rawMixedSpace n r` agrees with `autMixed' τ rfl`. -/
@[simp] theorem rawMixedSpaceAut_equiv (τ : M ≃[LRV] M) (n r : ℕ) (p : Mixed M n r) :
    (rawMixedSpaceAut τ n r).equiv p = autMixed' τ rfl p := rfl

/-- The inverse equivalence on `rawMixedSpace n r` agrees with `autMixed' τ.symm rfl`. -/
@[simp] theorem rawMixedSpaceAut_equiv_symm (τ : M ≃[LRV] M) (n r : ℕ) (p : Mixed M n r) :
    (rawMixedSpaceAut τ n r).equiv.symm p = autMixed' τ.symm rfl p := rfl

/-- `SpaceAut` for `rawGammaPresentation`. -/
def rawGammaPresentationAut (τ : M ≃[LRV] M) : SpaceAut τ (rawGammaPresentation (M := M)) where
  equiv := (autGammaMulEquiv τ).toEquiv
  mem_domain z := (nonzeroRV_map_iff τ (z (0 : Fin 1))).symm
  decode_comp z hz := codeValue_map τ (z (0 : Fin 1)) hz

/-- The equivalence on `rawGammaPresentation` agrees with `autGamma' τ`. -/
@[simp] theorem rawGammaPresentationAut_equiv (τ : M ≃[LRV] M) (γ : Gamma M) :
    (rawGammaPresentationAut τ).equiv γ = autGamma' τ γ := rfl

/-- `SpaceAut` for `i.space (rawRVSpace 1)` (used for `vfDim`). -/
def auxCoordAut (τ : M ≃[LRV] M) :
    (i : AuxiliaryCoordinates) → SpaceAut τ (i.space (rawRVSpace (M := M) 1))
  | .rv n => rawRVSpaceAut τ n
  | .gamma n => (rawRVSpaceAut τ 1).power (Fin n)
  | .prod a b => (auxCoordAut τ a).prod (auxCoordAut τ b)

/-- `HasVFDimLE` is preserved under automorphism transport. -/
theorem hasVFDimLE_transport (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n r k : ℕ}
    (A : DefSet (rawMixedSpace (M := M) n r) S)
    (h : HasVFDimLE (rawRVSpace (M := M) 1) A k) :
    HasVFDimLE (rawRVSpace (M := M) 1) ((rawMixedSpaceAut τ n r).transportDefSet hST A) k := by
  obtain ⟨k', hk', i, f, hf⟩ := h
  let eOut := (rawVFSpaceAut τ k').prod (auxCoordAut τ i)
  let g' := (rawMixedSpaceAut τ n r).transportMap eOut hST f
  refine ⟨k', hk', i, g'.toUniv, fun b => ?_⟩
  have hg := (rawMixedSpaceAut τ n r).transportMap_finiteFibres eOut hST hf
  by_cases hb : b.val ∈ (eOut.transportDefSet hST (DefSet.univ _ S)).carrier
  · refine (hg ⟨b.val, hb⟩).subset fun a ha => ?_
    change g'.toUniv a = b at ha
    exact Subtype.ext (congrArg (fun x : DefSet.univ ((rawVFSpace k').prod (i.space (rawRVSpace 1))) T => x.val) ha)
  · exact Set.finite_empty.subset fun a ha => False.elim (hb (by
      change g'.toUniv a = b at ha
      have hval : (g' a).val = b.val := congrArg (fun x : DefSet.univ ((rawVFSpace k').prod (i.space (rawRVSpace 1))) T => x.val) ha
      exact hval ▸ (g' a).property))

/-- `vfDim` is preserved under automorphism transport. -/
theorem vfDim_transport_le (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n r : ℕ}
    (A : DefSet (rawMixedSpace (M := M) n r) S) :
    vfDim (rawRVSpace (M := M) 1) ((rawMixedSpaceAut τ n r).transportDefSet hST A) ≤
      vfDim (rawRVSpace (M := M) 1) A :=
  (vfDim_le_iff _ _ _).mpr (hasVFDimLE_transport τ hST A ((vfDim_le_iff _ A _).mp le_rfl))

end SpaceAut

end SpecializingHK.PaperIII.Section4.TransportsAux
