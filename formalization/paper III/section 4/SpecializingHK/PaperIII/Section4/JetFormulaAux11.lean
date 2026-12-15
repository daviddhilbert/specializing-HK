import SpecializingHK.PaperIII.Section4.JetFormulaAux5
import SpecializingHK.PaperIII.Section4.JetFormulaAux6

/-! The branch label of a centripetal map has valuation zero. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section4.ResiduePurity
open SpecializingHK.PaperI.Section2
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondTransport
open FourierSection2

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)
variable {n r : ℕ} {A : DefSet (rawMixedSpace (M := M) n r) (L.S.base : Set M)}

/-- The coefficient of a branch label is minus one on the core and one off the core. -/
def tagCoefficient {F : Type} [Field F] (b : Bool) : F := if b then -1 else 1

/-- The coefficient of either branch label is nonzero. -/
theorem tagCoefficient_ne_zero {F : Type} [Field F] (b : Bool) :
    (tagCoefficient b : F) ≠ 0 := by cases b <;> simp [tagCoefficient]

omit [CharZero (VF M)] in
/-- The branch label is the leading term of its coefficient viewed as a constant Laurent series. -/
theorem monomialRV_tag (b : Bool) :
    L.monomialRV (0, Units.mk0 (tagCoefficient b) (tagCoefficient_ne_zero b)) = branchTag b := by
  change CanonicalRV.encodedRv (L.ι (HahnSeries.C (tagCoefficient b))) = branchTag b
  cases b
  · change CanonicalRV.encodedRv (L.ι (HahnSeries.C 1)) = rv M 1
    rw [map_one, map_one]
    rfl
  · change CanonicalRV.encodedRv (L.ι (HahnSeries.C (-1))) = rv M (-1)
    rw [map_neg, map_neg, map_one, map_one]
    rfl

omit [CharZero (VF M)] in
/-- A nonzero normalized Laurent jet label equal to a branch label has order zero and
its coefficient is the coefficient of that branch. -/
theorem jetTag_eq {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (γ : WithTop ℤ) (a : F) (hγ : γ ≠ ⊤) (ha : a ≠ 0) (b : Bool)
    (he : E.LF.rvtPow γ * residueRV (E.LF.residueHom a) = branchTag b) :
    γ = 0 ∧ a = tagCoefficient b := by
  lift γ to ℤ using hγ
  have hp := E.LF.monomialRV_injective (show
    E.LF.monomialRV (γ, Units.mk0 a ha) =
      E.LF.monomialRV (0, Units.mk0 (tagCoefficient b) (tagCoefficient_ne_zero b)) by
    rw [E.LF.monomialRV_eq, E.LF.monomialRV_tag]
    exact he)
  exact ⟨congrArg (fun p : ℤ × Fˣ => (p.1 : WithTop ℤ)) hp,
    congrArg (fun p : ℤ × Fˣ => (p.2 : F)) hp⟩

omit [CharZero (VF M)] in
/-- Encoding the coefficient of a branch at order zero gives the branch label. -/
theorem jetTag_value {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (b : Bool) : E.LF.rvtPow 0 * residueRV (E.LF.residueHom (tagCoefficient b)) = branchTag b := by
  rw [← E.LF.monomialRV_tag b, E.LF.monomialRV_eq]
  rfl

private def prependBranchOrder (r : ℕ) : (Fin r → WithTop ℤ) ↪ (Fin (1 + r) → WithTop ℤ) where
  toFun γ := Fin.append (fun _ => 0) γ
  inj' _ _ h := funext (fun i => by simpa only [Fin.append_right] using congrFun h (Fin.natAdd 1 i))

private theorem centripetalOrders_mem_range (D : CentripetalData (G := ModelValueGroup M) A)
    (Y : ObjOn D.map.image) (l N : ℤ) (γ : Fin (1 + r) → WithTop ℤ) (w : ℚ)
    (h : (L.coeffLocus Y.obj l N γ w).carrier.Nonempty) :
    γ ∈ Set.range (prependBranchOrder r) := by
  let E := Ext.algebraicClosure (L := L)
  obtain ⟨z, ξ, hξ, _, hq, _⟩ := (L.coeffLocus_nonempty_iff Y.obj l N γ w).mp h
  change jetPoint E l N γ z ξ ∈ D.map.image.carrier at hq
  rw [D.image_carrier] at hq
  obtain ⟨p, _, hp⟩ := hq
  let i := Fin.castAdd r (0 : Fin 1)
  have he := congrFun (congrArg Prod.snd hp) i
  change Fin.append (fun _ : Fin 1 => branchTag (D.core p)) p.2 (Fin.castAdd r 0) =
    (jetPoint E l N γ z ξ).2 i at he
  rw [Fin.append_left] at he
  have he' : E.LF.rvtPow (γ i) * residueRV (E.LF.residueHom (ξ i)) = branchTag (D.core p) := he.symm
  have hi : γ i ≠ ⊤ := by
    intro hγ
    rw [hγ] at he'
    change (0 : CanonicalRV.RVSort M) * _ = _ at he'
    rw [zero_mul] at he'
    exact branchTag_nonzero _ (he'.symm.trans (Subtype.ext RVOperations.zero_val))
  have h0 := (L.jetTag_eq E (γ i) (ξ i) hi (hξ i hi) (D.core p) he').1
  refine ⟨γ ∘ Fin.natAdd 1, funext (fun j => Fin.addCases (fun a => ?_) (fun a => ?_) j)⟩
  · change Fin.append (fun _ : Fin 1 => (0 : WithTop ℤ)) (γ ∘ Fin.natAdd 1)
      (Fin.castAdd r a) = γ (Fin.castAdd r a)
    rw [Fin.append_left, Fin.eq_zero a]
    exact h0.symm
  · exact Fin.append_right (fun _ : Fin 1 => (0 : WithTop ℤ)) (γ ∘ Fin.natAdd 1) a

private theorem centripetalLocalized_coeffClass (D : CentripetalData (G := ModelValueGroup M) A)
    (X : ObjOn A) (Y : ObjOn D.map.image) (l N : ℤ) (w : ℚ)
    (h : ∀ γ : Fin r → WithTop ℤ,
      Kι _ false (K0.consClass (L.coeffLocus X.obj l N γ w).toPt) =
        Kι _ false (K0.consClass (L.coeffLocus Y.obj l N (prependBranchOrder r γ) w).toPt)) :
    Kι _ false (L.coeffClass X.obj l N w) = Kι _ false (L.coeffClass Y.obj l N w) := by
  unfold coeffClass
  rw [map_finsum (Kι _ false) (L.coeffLocus_class_finiteSupport X.obj l N w),
    map_finsum (Kι _ false) (L.coeffLocus_class_finiteSupport Y.obj l N w)]
  let f (γ : Fin (1+r) → WithTop ℤ) : KVarPt k :=
    Kι _ false (K0.consClass (L.coeffLocus Y.obj l N γ w).toPt)
  refine (finsum_congr h).trans ((finsum_mem_range (f := f) (prependBranchOrder r).injective).symm.trans ?_)
  change (∑ᶠ γ ∈ Set.range (prependBranchOrder r), f γ) = ∑ᶠ γ, f γ
  refine (finsum_mem_inter_support_eq' f (Set.range (prependBranchOrder r)) Set.univ ?_).trans
    (finsum_mem_univ f)
  intro γ hγ
  refine ⟨fun _ => Set.mem_univ _, fun _ => L.centripetalOrders_mem_range D Y l N γ w ?_⟩
  by_contra hn
  apply hγ
  exact (congrArg (Kι _ false) (L.coeffLocus_class_zero Y.obj l N γ w hn)).trans (map_zero _)

/-- Comparing the localized coefficient classes at the matching valuation tuples compares the
jet sums before and after a centripetal map. -/
theorem jetSumCore_centripetal_of_matching_orders (D : CentripetalData (G := ModelValueGroup M) A)
    (X : ObjOn A) (Y : ObjOn D.map.image) (l N : ℤ)
    (h : ∀ (γ : Fin r → WithTop ℤ) (w : ℚ),
      Kι _ false (K0.consClass (L.coeffLocus X.obj l N γ w).toPt) =
        Kι _ false (K0.consClass (L.coeffLocus Y.obj l N
          (Fin.append (fun _ : Fin 1 => 0) γ) w).toPt)) :
    L.jetSumCore X.obj l N = L.jetSumCore Y.obj l N := by
  have h' (w : ℚ) : Kι _ false (L.coeffClass X.obj l N w) = Kι _ false (L.coeffClass Y.obj l N w) :=
    L.centripetalLocalized_coeffClass D X Y l N w (fun γ => h γ w)
  simp only [jetSumCore, h']

end SpecializingHK.PaperIII.Section4.LaurentSetting
