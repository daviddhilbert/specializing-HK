import SpecializingHK.PaperIII.Section4.JetFormulaAux1

/-! Compatibility of Laurent jets with coefficient-field extensions. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4.ResiduePurity
open SpecializingHK.PaperI.Section2
open DiamondIntegral.Section2

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

/-- Extending the coefficients of a Laurent polynomial extends every coefficient of its jet. -/
theorem jetSeries_map {F F' : Type} [Field F] [Field F'] (φ : F →+* F') {d : ℕ}
    (l : ℤ) (z : Fin d → F) :
    jetSeries l (fun j => φ (z j)) = (jetSeries l z).map φ := by
  ext m
  simp only [jetSeries, HahnSeries.map_coeff, HahnSeries.coeff_sum, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  classical
  rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] {L : LaurentSetting k M}
variable {F F' : Type} [Field F] [CharZero F] [Algebra k F]
variable [Field F'] [CharZero F'] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']

/-- A tower of Laurent coefficient-field extensions determines an extension of the original
Laurent field. -/
def Ext.transForJets (E : L.Ext F) (E' : E.LF.Ext F') : L.Ext F' where
  LF := E'.LF
  comp a := by
    have hmap : a.map (algebraMap k F') = (a.map (algebraMap k F)).map (algebraMap F F') := by
      ext m
      simp [IsScalarTower.algebraMap_apply k F F']
    rw [hmap, E'.comp, E.comp]
  base_le := E.base_le.trans E'.base_le

/-- Mapping jet coefficients through the next field in a tower leaves the corresponding point
of the ambient model unchanged. -/
theorem Ext.jetPoint_transForJets (E : L.Ext F) (E' : E.LF.Ext F') {n m : ℕ}
    (l N : ℤ) (γ : Fin m → WithTop ℤ) (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin m → F) :
    jetPoint (E.transForJets E') l N γ (fun i j => algebraMap F F' (z i j))
      (fun i => algebraMap F F' (ξ i)) = jetPoint E l N γ z ξ := by
  refine Prod.ext (funext (fun i => ?_)) (funext (fun i => ?_))
  · change E'.LF.ι (jetSeries l (fun j => algebraMap F F' (z i j))) = E.LF.ι (jetSeries l (z i))
    rw [jetSeries_map, E'.comp]
  · apply Subtype.ext
    change (E'.LF.rvtPow (γ i) * residueRV (E'.LF.residueHom (algebraMap F F' (ξ i)))).val =
      (E.LF.rvtPow (γ i) * residueRV (E.LF.residueHom (ξ i))).val
    rw [E'.residueHom_comp]
    cases γ i using WithTop.recTopCoe with
    | top => rfl
    | coe j =>
      change (CanonicalRV.encodedRv E'.LF.t ^ j * _).val = (CanonicalRV.encodedRv E.LF.t ^ j * _).val
      rw [E'.t_eq]

end SpecializingHK.PaperIII.Section4.LaurentSetting
