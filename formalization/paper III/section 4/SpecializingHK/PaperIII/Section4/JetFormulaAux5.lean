import SpecializingHK.PaperIII.Section4.CoefficientLoci
import SpecializingHK.PaperIII.Section4.JetFormulaAux3

/-! RV coordinates of Laurent points, written as an order and a nonzero leading coefficient. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3
open DiamondIntegral.Section6

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-- The RV class of a Laurent monomial of a specified order and nonzero coefficient. -/
def monomialRV (p : ℤ × kˣ) : CanonicalRV.RVSort M :=
  CanonicalRV.encodedRv (L.ι (HahnSeries.single p.1 (p.2 : k)))

/-- The RV class of a nonzero monomial is the power of the uniformizer times its coefficient
read in the residue field. -/
theorem monomialRV_eq (p : ℤ × kˣ) :
    L.monomialRV p = CanonicalRV.encodedRv L.t ^ p.1 * residueRV (L.residueHom (p.2 : k)) :=
  CoefficientLoci.encodedRv_laurentSingle L.ι p.1 _ (L.ambientValuation_const p.2.ne_zero)

/-- An RV class of a nonzero monomial is named in the Laurent base. -/
theorem monomialRV_mem_base (p : ℤ × kˣ) : (L.monomialRV p).val ∈ L.S.base := by
  change iRv (L.ι (HahnSeries.single p.1 (p.2 : k))).val ∈ L.S.base
  apply L.S.base.fun_mem Fn.rvMap ![(L.ι (HahnSeries.single p.1 (p.2 : k))).val]
  intro i
  rw [Fin.eq_zero i]
  exact (L.base_vf _).mpr ⟨_, rfl⟩

/-- An RV class of a Laurent monomial with nonzero coefficient is nonzero. -/
theorem monomialRV_ne_zero (p : ℤ × kˣ) : L.monomialRV p ≠ 0 := by
  intro h
  have hz : L.ι (HahnSeries.single p.1 (p.2 : k)) = 0 :=
    (CanonicalRV.encodedRv_zero_iff _).mp (by
      simpa only [monomialRV, CanonicalRV.encodedRv, RVOperations.zero_val] using
        congrArg Subtype.val h)
  exact (map_ne_zero L.ι).mpr (HahnSeries.single_ne_zero p.2.ne_zero) hz

/-- The RV class of a Laurent monomial determines its order and nonzero coefficient. -/
theorem monomialRV_injective : Function.Injective L.monomialRV := by
  intro p q h
  have hr := (CanonicalRV.same_fibers ambientValuation Values.presentation_compatible
    (L.ι (HahnSeries.single p.1 (p.2 : k))) (L.ι (HahnSeries.single q.1 (q.2 : k)))).mpr h
  have hv := congrArg (RVCalc.vrv ambientValuation) hr
  rw [RVCalc.vrv_rv, RVCalc.vrv_rv,
    L.val_ι _ (HahnSeries.single_ne_zero p.2.ne_zero),
    L.val_ι _ (HahnSeries.single_ne_zero q.2.ne_zero),
    HahnSeries.order_single p.2.ne_zero, HahnSeries.order_single q.2.ne_zero] at hv
  have hpq : p.1 = q.1 := (zpow_right_strictAnti₀
    (pos_iff_ne_zero.mpr (ambientValuation.ne_zero_iff.mpr L.t_ne_zero))
    L.ambientValuation_t_lt_one).injective hv
  refine Prod.ext hpq (Units.ext ?_)
  rw [L.monomialRV_eq p, L.monomialRV_eq q, hpq] at h
  have ht : CanonicalRV.encodedRv L.t ≠ 0 := fun he =>
    L.t_ne_zero ((CanonicalRV.encodedRv_zero_iff _).mp (by
      simpa only [CanonicalRV.encodedRv, RVOperations.zero_val] using congrArg Subtype.val he))
  exact L.residueHom.injective (residueRV_injective (mul_left_cancel₀ (zpow_ne_zero _ ht) h))

/-- Every named nonzero RV element of the Laurent base is the class of a nonzero Laurent
monomial. -/
theorem exists_monomialRV (u : CanonicalRV.RVSort M) (hu : u.val ∈ L.S.base) (hu0 : u ≠ 0) :
    ∃ p : ℤ × kˣ, L.monomialRV p = u := by
  obtain ⟨x, hx, hVF, hxRV⟩ := L.henselian.vfGenerated u.val hu u.property
  let v : DiamondIntegral.Section2.VF M := ⟨x, hVF⟩
  obtain ⟨a, ha⟩ := (L.base_vf v).mp hx
  have he : CanonicalRV.encodedRv (L.ι a) = u := (congrArg CanonicalRV.encodedRv ha).trans
    (Subtype.ext hxRV)
  have ha0 : a ≠ 0 := by
    intro h
    change RVOperations.rvHom (L.ι a) = u at he
    rw [h, map_zero, map_zero] at he
    exact hu0 he.symm
  refine ⟨(a.order, Units.mk0 a.leadingCoeff (HahnSeries.leadingCoeff_ne_zero.mpr ha0)), ?_⟩
  exact (CoefficientLoci.encodedRv_laurentLeadingMonomial L.ι L.ambientValuation_t_lt_one
    L.val_ι a ha0).symm.trans he

/-- When the scales are the prescribed uniformizer powers, a named nonzero RV element has
unique coefficient data in the chart used to define the coefficient loci. -/
theorem existsUnique_rvCoordinates
    (hpow : ∀ j : ℤ, L.rvtPow (j : WithTop ℤ) = CanonicalRV.encodedRv L.t ^ j)
    (u : CanonicalRV.RVSort M) (hu : u.val ∈ L.S.base) (hu0 : u ≠ 0) :
    ∃! p : ℤ × kˣ, L.rvtPow (p.1 : WithTop ℤ) * residueRV (L.residueHom (p.2 : k)) = u := by
  obtain ⟨p, hp⟩ := L.exists_monomialRV u hu hu0
  refine ⟨p, ?_, ?_⟩
  · simpa only [hpow, ← L.monomialRV_eq] using hp
  · intro q hq
    have hq' : L.monomialRV q = u := by simpa only [hpow, ← L.monomialRV_eq] using hq
    exact L.monomialRV_injective (hq'.trans hp.symm)

variable {L}

/-- Under the prescribed normalization, the coordinates of a Laurent-coefficient jet belong
to the Laurent base over its coefficient field. -/
theorem Ext.jetPoint_named_coordinates {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F)
    (hpow : ∀ j : ℤ, E.LF.rvtPow (j : WithTop ℤ) = CanonicalRV.encodedRv E.LF.t ^ j)
    {n r : ℕ} (l N : ℤ) (γ : Fin r → WithTop ℤ)
    (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin r → F) (i : Fin n ⊕ Fin r) :
    mixedValues (jetPoint E l N γ z ξ) i ∈ E.LF.S.base := by
  classical
  cases i with
  | inl i =>
    exact (E.LF.base_vf _).mpr ⟨_, rfl⟩
  | inr i =>
    change (E.LF.rvtPow (γ i) * residueRV (E.LF.residueHom (ξ i))).val ∈ E.LF.S.base
    by_cases hξ : ξ i = 0
    · rw [hξ, map_zero, residueRV_zero, mul_zero]
      simpa only [RVOperations.zero_val] using SubstructureRVGroup.rvZero_mem E.LF.S.base
    cases hγ : γ i using WithTop.recTopCoe with
    | top =>
      change ((0 : CanonicalRV.RVSort M) * _).val ∈ E.LF.S.base
      rw [zero_mul]
      simpa only [RVOperations.zero_val] using SubstructureRVGroup.rvZero_mem E.LF.S.base
    | coe j =>
      let p : ℤ × Fˣ := (j, Units.mk0 (ξ i) hξ)
      have h := E.LF.monomialRV_mem_base p
      rw [E.LF.monomialRV_eq] at h
      rw [hpow]
      exact h

/-- Under the prescribed normalization, any tuple of named nonzero RV elements supplies
integer valuation and nonzero residue coordinates for a jet. -/
theorem Ext.exists_rvJet {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F)
    (hpow : ∀ j : ℤ, E.LF.rvtPow (j : WithTop ℤ) = CanonicalRV.encodedRv E.LF.t ^ j)
    {n r : ℕ} (l N : ℤ) (z : Fin n → Fin (N - l).toNat → F)
    (u : Fin r → CanonicalRV.RVSort M)
    (hu : ∀ i, (u i).val ∈ E.LF.S.base) (hu0 : ∀ i, u i ≠ 0) :
    ∃ (γ : Fin r → WithTop ℤ) (ξ : Fin r → F),
      (∀ i, γ i ≠ ⊤) ∧ (∀ i, ξ i ≠ 0) ∧ (jetPoint E l N γ z ξ).2 = u := by
  choose p hp using fun i => (E.LF.existsUnique_rvCoordinates hpow (u i) (hu i) (hu0 i)).exists
  refine ⟨fun i => ((p i).1 : WithTop ℤ), fun i => (p i).2, fun i => WithTop.coe_ne_top,
    fun i => (p i).2.ne_zero, ?_⟩
  funext i
  apply Subtype.ext
  exact congrArg Subtype.val (hp i)

/-- A mixed definable map over the Laurent base sends a point over a Laurent coefficient-field
extension to another point over that extension. This is definable closedness of the henselian
Laurent field. -/
theorem Ext.mixed_map_mem_base {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) {n r s : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) (L.S.base : Set M)}
    {B : DefSet (rawMixedSpace (M := M) n s) (L.S.base : Set M)} (f : Map A B) (p : A)
    (hp : ∀ i, mixedValues p.val i ∈ E.LF.S.base) (i : Fin n ⊕ Fin s) :
    mixedValues (f p).val i ∈ E.LF.S.base :=
  E.LF.henselian.definableClosure_subset E.LF.hc E.LF.S.model00
    ((mem_definableClosure_iff_raw E.LF.hc _ _).mpr
      (mixed_map_named_coordinates f E.base_le p hp i))

/-- A centripetal focus belongs to the henselian Laurent extension named by the complementary
valued-field coordinates and the RV labels of its input. -/
theorem Ext.centripetal_focus_mem_base {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) {n r : ℕ} {A : DefSet (rawMixedSpace (M := M) n r) (L.S.base : Set M)}
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    (D : CentripetalData (G := G) A) (p : A)
    (hp : ∀ i : Fin n ⊕ Fin r, i ≠ Sum.inl D.coordinate → mixedValues p.val i ∈ E.LF.S.base) :
    (D.extendedFocus p.val).val ∈ E.LF.S.base := by
  by_cases hactive : p.val.2 ∈ D.activeTags.carrier
  · exact E.LF.henselian.definableClosure_subset E.LF.hc E.LF.S.model00
      ((mem_definableClosure_iff_raw E.LF.hc _ _).mpr
        (centripetal_focus_named D E.base_le ⟨p.val, p.property, hactive⟩ hp))
  · rw [D.extendedFocus_inactive hactive]
    exact (E.LF.base_vf 0).mpr ⟨0, map_zero E.LF.ι⟩

/-- On a branch of a centripetal map, the translated coordinate is obtained by adding a
Laurent series from the coefficient-field extension of the other coordinates. -/
theorem Ext.centripetal_translation {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) {n r : ℕ} {A : DefSet (rawMixedSpace (M := M) n r) (L.S.base : Set M)}
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    (D : CentripetalData (G := G) A) (p : A)
    (hp : ∀ i : Fin n ⊕ Fin r, i ≠ Sum.inl D.coordinate → mixedValues p.val i ∈ E.LF.S.base) :
    ∃ c : LaurentSeries F,
      (D.point p.val).1 D.coordinate = p.val.1 D.coordinate + E.LF.ι c := by
  obtain ⟨a, ha⟩ := (E.LF.base_vf (D.extendedFocus p.val)).mp (E.centripetal_focus_mem_base D p hp)
  have hcoef := E.LF.henselian.definableClosure_subset E.LF.hc E.LF.S.model00
    ((mem_definableClosure_iff_raw E.LF.hc _ _).mpr (D.coefficient_definable.mono E.base_le))
  obtain ⟨b, hb⟩ := (E.LF.base_vf D.coefficient).mp hcoef
  refine ⟨-a + if D.core p.val then b * a else 0, ?_⟩
  have he : E.LF.ι (if D.core p.val then b * a else 0) =
      if D.core p.val then D.coefficient * D.extendedFocus p.val else 0 := by
    split <;> simp_all only [map_mul, map_zero]
  simp only [CentripetalData.point, Function.update_self, map_add, map_neg, ha, he,
    sub_eq_add_neg, add_assoc]

/-- The offset on each branch of a zero-centered map is a tuple of Laurent series named over
the original Laurent base. -/
theorem zeroCentered_translation {n r : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) (L.S.base : Set M)}
    (D : ZeroCenteredData A) (b : Fin n → Bool) :
    ∃ c : Fin n → LaurentSeries k, ∀ i, D.shift b i = L.ι (c i) := by
  have hcenter := L.henselian.definableClosure_subset L.hc L.S.model00
    ((mem_definableClosure_iff_raw L.hc _ _).mpr D.center_definable)
  obtain ⟨a, ha⟩ := (L.base_vf D.center).mp hcenter
  refine ⟨fun i => if b i then a else 0, fun i => ?_⟩
  simp only [ZeroCenteredData.shift]
  split <;> simp_all only [map_zero]

end SpecializingHK.PaperIII.Section4.LaurentSetting
