import SpecializingHK.PaperIII.Section4.Exp
import FourierSection3.BoundedT35Laws
import Section4.ResiduePolynomialFunctions

/-! Residue roots and the indicator of their inverse image under reduction. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4.ResiduePurity
open DiamondIntegral.Section2
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open SpecializingHK.PaperI.Section3

namespace SpecializingHK.PaperIII.Section4

/-- Passing to the exponential Grothendieck ring assigns phase zero to the class of a
constructible set over its base. -/
theorem toExp_consClass {k : Type} [Field k] {D D' : ConsSet k} (ρ : ConsSet.Hom D' D) :
    K0.toExp D (K0.consClass (e := false) ρ) = K0.consClass (e := true) ρ := by
  have hpush (a : K0 D' false) :
      K0.toExp D (K0.push ρ a) = K0.push ρ (K0.toExp D' a) := by
    induction a using K0.induction_on with
    | zero => simp
    | neg a ha => simp [ha]
    | add a b ha hb => simp [ha, hb]
    | cls A => rw [K0.push_cls, K0.toExp_cls, K0.toExp_cls, K0.push_cls]; rfl
  rw [K0.consClass, hpush, map_one]
  rfl

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The residue-field roots of the polynomial `z^2 + 1`, in one coordinate. -/
def residueQuadraticRoots (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] :
    Set (Fin 1 → Res M) := {z | z 0 ^ 2 + 1 = 0}

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- The residue-field roots of `z^2 + 1` are definable over the Laurent base. -/
theorem residueQuadraticRoots_definable (L : LaurentSetting ℚ M) :
    ResDef (L.S.base : Set M) (residueQuadraticRoots M) := by
  let E := residueParameterField L.S.base
  have hD : Relative.Def E (residueQuadraticRoots M) := by
    exact (((Relative.projection (E := E) (0 : Fin 1)).pow 2).add
      (Relative.constant 1 E.one_mem)).eq_const 0 E.zero_mem
  let A := residueRVSet L.hc E (L.S.base : Set M)
    (residueParameterField_le_definableField L.S.base) (residueQuadraticRoots M) hD
  refine ⟨A, Set.ext (fun x => ?_)⟩
  change x ∈ residueQuadraticRoots M ↔ (residueRV ∘ x) ∈ (fun z => residueRV ∘ z) '' residueQuadraticRoots M
  constructor
  · exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, h⟩
    have heq : z = x := funext fun i => residueRV_injective (congrFun h i)
    exact heq ▸ hz

/-- The inverse image of the residue roots is the valuation locus of the example. -/
theorem mem_redPreimage_quadratic (x : Fin 1 → VF M) :
    x ∈ LaurentSetting.redPreimage (residueQuadraticRoots M) ↔
      ambientValuation (x 0) ≤ 1 ∧ ambientValuation (x 0 ^ 2 + 1) < 1 := by
  let v := Values.presentationValuation (M := M)
  change (∃ hx : ∀ i, x i ∈ v.valuationSubring,
    (IsLocalRing.residue _ (⟨x 0, hx 0⟩ : v.valuationSubring)) ^ 2 + 1 = 0) ↔
      v (x 0) ≤ 1 ∧ v (x 0 ^ 2 + 1) < 1
  have hroot (hx : x 0 ∈ v.valuationSubring) :
      (IsLocalRing.residue _ (⟨x 0, hx⟩ : v.valuationSubring)) ^ 2 + 1 = 0 ↔
        v (x 0 ^ 2 + 1) < 1 := by
    rw [← map_pow, ← map_one (IsLocalRing.residue v.valuationSubring), ← map_add,
      IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨(Valuation.mem_valuationSubring_iff _ _).mp (hx 0), (hroot (hx 0)).mp h⟩
  · rintro ⟨hx, h⟩
    let hx' := (Valuation.mem_valuationSubring_iff _ _).mpr hx
    exact ⟨fun i => Subsingleton.elim (0 : Fin 1) i ▸ hx', (hroot hx').mpr h⟩

variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-- The indicator of a residue set pulled back to the valuation ring, represented by the
product of its trivial-form object with the maximal ideal in the phase coordinate. -/
def redIndicator (Y : Set (Fin 1 → Res M)) (hY : ResDef (L.S.base : Set M) Y) :
    IFn L.SetK 1 :=
  embIFn L.SetK 1 (indFun L.SetK (L.redObject Y hY))

variable [CharZero (VF M)]

/-- The indicator takes value one on the inverse image under reduction and zero elsewhere. -/
theorem valueKCC_redIndicator (Y : Set (Fin 1 → Res M)) (hY : ResDef (L.S.base : Set M) Y)
    (x : Fin 1 → VF M) :
    valueKCC (redIndicator L Y hY) x = if x ∈ LaurentSetting.redPreimage Y then 1 else 0 := by
  let S := L.SetK
  let D : DiamondIntegral.Section6.DiamondCategory.VFObject (S.C.base : Set M) 1 :=
    L.redObject Y hY
  let F := prodFun S (mmFun S) (indFun S D)
  have hD : IsPlain D := ⟨rfl, fun z hz => L.redObject_form Y hY ⟨z, hz⟩⟩
  have hmem : MemObj D x ↔ x ∈ LaurentSetting.redPreimage Y := L.redObject_mem Y hY x
  change kccAt ⟨F, firstInv_prodFun_mm _⟩ x = _
  by_cases hx : x ∈ LaurentSetting.redPreimage Y
  · have hs : lastSlice S F x = mmFun (ext0 S x) := by
      refine lastSlice_eq_of_agr _ x _ fun d => ?_
      rw [show F = prodFun S (mmFun S) (indFun S D) from rfl, prodFun_value,
        indFun_value_mem (S := S) D hD x (hmem.mpr hx), map_one, mul_one]
      by_cases hd : d 0 ∈ mmSet
      · rw [mmFun_value_mem d hd, mmFun_value_mem d hd, map_one]
        exact Agr.one
      · rw [mmFun_value_not_mem d hd, mmFun_value_not_mem d hd, map_zero]
        exact Agr.zero
    rw [kccAt, ite_eq_left hx]
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ (1 : FnOmega (ext0 S x))
    congr 1
    exact Subtype.ext hs
  · have hs : lastSlice S F x = 0 := by
      refine lastSlice_eq_of_agr _ x _ fun d => ?_
      rw [show F = prodFun S (mmFun S) (indFun S D) from rfl, prodFun_value,
        indFun_value_not_mem (S := S) D x (hx ∘ hmem.mp), map_zero, mul_zero, Setting.Fun.value_zero]
      exact Agr.zero
    rw [kccAt, ite_eq_right hx]
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ (0 : FnOmega (ext0 S x))
    congr 1
    exact Subtype.ext hs

omit [CharZero (VF M)] in
/-- The integral of the indicator is the exponential-ring image of the unnormalized
trivial-form class of the inverse image under reduction. -/
theorem integral_redIndicator (Y : Set (Fin 1 → Res M)) (hY : ResDef (L.S.base : Set M) Y) :
    integralIFn L.SetK 1 (redIndicator L Y hY) =
      toKCC L.SetK (L.toKRC (Bounded.cls L.hc (L.redObject Y hY))) := by
  rw [redIndicator]
  change integralIFn L.SetK 1
    (Submodule.Quotient.mk ⟨_, firstInv_prodFun_mm (indFun L.SetK (L.redObject Y hY))⟩) = _
  rw [integralIFn_mk, toKCC, RingHom.comp_apply]
  refine congrArg _ (Subtype.ext ?_)
  rw [algebraMap_val]
  show leb (prodFun L.SetK (mmFun L.SetK) (indFun L.SetK (L.redObject Y hY))) = _
  rw [leb, pint_prodFun, indFun_integral]
  rfl

/-- The realization of the integral multiplies the residue class by the volume of one
residue ball. -/
theorem muExpK_integral_redIndicator (Y : Set (Fin 1 → Res M)) (hY : ResDef (L.S.base : Set M) Y) :
    letI := L.residueAlgebra
    L.muExpK (integralIFn L.SetK 1 (redIndicator L Y hY)) =
      KL _ true (-1 / 2) *
        Kι _ true (K0.toExp _ (resClass L.hc L.S.model00 L.S.base L.setup_residueField Y hY)) := by
  let := L.residueAlgebra
  have hvol : L.toKRC (Bounded.cls L.hc (L.redObject Y hY)) =
      L.toKRC (L.oK 0) * L.resBracket Y hY := by
    have hone : L.toKRC (L.oK 0) * (↑L.isUnit_toKRC_oK0.unit⁻¹ : L.KRCK) = 1 :=
      (congrArg (· * (↑L.isUnit_toKRC_oK0.unit⁻¹ : L.KRCK))
        L.isUnit_toKRC_oK0.unit_spec.symm).trans L.isUnit_toKRC_oK0.unit.val_inv
    rw [LaurentSetting.resBracket, pow_one, ← mul_assoc, hone, one_mul]
  rw [integral_redIndicator, L.theorem_4_11.2.1, hvol, map_mul, L.proposition_4_6_4 Y hY,
    L.muKRC_toKRC_v, L.proposition_4_6_1.1, KR.toExp, map_mul]
  rw [show KL (ConsSet.pt k) false (-1 / 2) = KR.L _ (-1 / 2) from rfl, KR.map_L,
    show Kι (ConsSet.pt k) false _ = KR.ι _ _ from rfl, KR.map_ι]
  rfl

end SpecializingHK.PaperIII.Section4

end
