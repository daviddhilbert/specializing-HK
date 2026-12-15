import SpecializingHK.PaperIII.Section4.Setting
import SpecializingHK.PaperIII.Section4.CoefficientLociAux1
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Laurent settings over the algebraic closure of the coefficient field

The existing embedding of Laurent series with algebraically closed coefficients gives a second
small base. This makes it possible to test constructible coefficient loci at algebraic points.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

private theorem vf_or_rv (a : M) : iVF a ∨ iRV a := by
  have hm : Axioms.sdCover ∈ Axioms.ACVF := by
    simp [Axioms.ACVF, Axioms.sortAxioms, Axioms.ofList]
  have h := sentence_realize (inferInstance : M ⊨ Axioms.ACVF) hm
  simp only [Axioms.sdCover, allOne, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_sup, pVF_realize, pRVsort_realize, RVCalc.realize_var_inr] at h
  exact h ![a]

private theorem laurent_cardinal_le :
    Cardinal.mk (LaurentSeries (AlgebraicClosure k)) ≤ Cardinal.mk (LaurentSeries k) := by
  classical
  have h : Cardinal.mk (AlgebraicClosure k) ≤ Cardinal.mk k :=
    (Algebra.IsAlgebraic.cardinalMk_le_max k (AlgebraicClosure k)).trans_eq
      (max_eq_left (Cardinal.aleph0_le_mk k))
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  let f : ZeroHom (AlgebraicClosure k) k :=
    ⟨fun c => Equiv.swap (e 0) (0 : k) (e c), Equiv.swap_apply_left _ _⟩
  have hf : Function.Injective f := (Equiv.swap (e 0) (0 : k)).injective.comp e.injective
  apply Cardinal.mk_le_of_injective (f := fun a : LaurentSeries (AlgebraicClosure k) => a.map f)
  intro a b h
  exact HahnSeries.ext (funext fun j => hf (congrArg (fun x : LaurentSeries k => x.coeff j) h))

private theorem laurent_cardinal_le_base : Cardinal.mk (LaurentSeries k) ≤ Cardinal.mk L.S.base :=
  Cardinal.mk_le_of_injective
    (f := fun a : LaurentSeries k => (⟨(L.ι a).val, (L.base_vf _).mpr ⟨a, rfl⟩⟩ : L.S.base))
    (fun _ _ h => L.ι.injective (Subtype.ext (congrArg (fun a : L.S.base => a.val) h)))

private theorem algebraic_closure_base_small : Cardinal.mk L.S' < L.S.κ := by
  let j (a : LaurentSeries (AlgebraicClosure k)) : L.S' :=
    ⟨(L.ι' a).val, (L.base'_vf _).mpr ⟨a, rfl⟩⟩
  let jr (a : LaurentSeries (AlgebraicClosure k)) : L.S' :=
    ⟨iRv (L.ι' a).val, L.S'.fun_mem Fn.rvMap ![(L.ι' a).val] (fun i => by
      rw [Fin.eq_zero i]
      exact (j a).property)⟩
  have hj : Function.Surjective (Sum.elim j jr) := by
    intro u
    rcases vf_or_rv u.val with h | h
    · obtain ⟨a, ha⟩ := (L.base'_vf ⟨u.val, h⟩).mp u.property
      exact ⟨.inl a, Subtype.ext (congrArg (fun w : VFType (M := M) => w.val) ha)⟩
    · obtain ⟨v, hv, hVF, he⟩ := L.henselian'.vfGenerated u.val u.property h
      obtain ⟨a, ha⟩ := (L.base'_vf ⟨v, hVF⟩).mp hv
      exact ⟨.inr a, Subtype.ext ((congrArg (fun w : VFType (M := M) => iRv w.val) ha).trans he)⟩
  have hd := Cardinal.mk_le_of_surjective hj
  simp only [Cardinal.mk_sum, Cardinal.lift_id] at hd
  have hi : Cardinal.aleph0 ≤ Cardinal.mk (LaurentSeries (AlgebraicClosure k)) :=
    (Cardinal.aleph0_le_mk (AlgebraicClosure k)).trans
      (Cardinal.mk_le_of_injective (HahnSeries.single_injective (0 : ℤ)))
  rw [Cardinal.add_eq_max hi, max_self] at hd
  exact (hd.trans (laurent_cardinal_le.trans (laurent_cardinal_le_base L))).trans_lt L.S.small

private theorem base_le_algebraic_closure : L.S.base ≤ L.S' := by
  have hf (a : VFType (M := M)) (ha : a.val ∈ L.S.base) : a.val ∈ L.S' := by
    obtain ⟨x, hx⟩ := (L.base_vf a).mp ha
    exact (L.base'_vf a).mpr ⟨x.map (algebraMap k (AlgebraicClosure k)), (L.ext x).trans hx⟩
  intro a ha
  rcases vf_or_rv a with hVF | hRV
  · exact hf ⟨a, hVF⟩ ha
  · obtain ⟨v, hv, hVF, he⟩ := L.henselian.vfGenerated a ha hRV
    rw [← he]
    exact L.S'.fun_mem Fn.rvMap ![v] (fun i => by
      rw [Fin.eq_zero i]
      exact hf ⟨v, hVF⟩ hv)

private def coefficientClosureEquiv (F : Type) [Field F] [IsAlgClosed F] :
    F ≃+* AlgebraicClosure F :=
  RingEquiv.ofBijective (algebraMap F (AlgebraicClosure F)) IsAlgClosed.algebraMap_bijective_of_isIntegral

open CoefficientLoci (mapLaurentCoeffs mapLaurentCoeffs_single)

private theorem mapLaurentCoeffs_t {F G : Type} [Field F] [Field G] (f : F →+* G) :
    mapLaurentCoeffs f (laurentT F) = laurentT G := by
  rw [laurentT, mapLaurentCoeffs_single, map_one]

private theorem mapLaurentCoeffs_order {F G : Type} [Field F] [Field G] (f : F →+* G)
    (a : LaurentSeries F) (ha : a ≠ 0) : (mapLaurentCoeffs f a).order = a.order := by
  have hmap : mapLaurentCoeffs f a ≠ 0 := (map_ne_zero _).mpr ha
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    exact (map_ne_zero f).mpr (HahnSeries.coeff_order_eq_zero.not.mpr ha)
  · apply HahnSeries.order_le_of_coeff_ne_zero
    intro h
    apply HahnSeries.coeff_order_eq_zero.not.mpr hmap
    change f (a.coeff (mapLaurentCoeffs f a).order) = 0
    rw [h, map_zero]

/-- The embedding of Laurent series with coefficients in the algebraic closure of the coefficient
field determines a Laurent setting over that algebraic closure. -/
def algebraicClosureSetting : LaurentSetting (AlgebraicClosure k) M := by
  let F := AlgebraicClosure k
  let e := coefficientClosureEquiv F
  let f := mapLaurentCoeffs e.symm.toRingHom
  have hright (a : LaurentSeries F) : f (a.map (algebraMap F (AlgebraicClosure F))) = a := by
    apply HahnSeries.ext
    funext j
    exact e.symm_apply_apply (a.coeff j)
  refine {
    hc := L.hc
    S := PaperBase.ofHenselian L.hc L.S.model00 L.S.κ L.S.uncountable L.S.saturated
      L.S.homogeneous L.S' (algebraic_closure_base_small L) L.henselian'
    henselian := L.henselian'
    ι := L.ι'
    base_vf := L.base'_vf
    val_ι := L.val_ι'
    S' := L.S'
    henselian' := L.henselian'
    ι' := L.ι'.comp f
    ext := fun a => congrArg L.ι' (hright a)
    base'_vf := ?_
    val_ι' := ?_
  }
  · intro x
    rw [L.base'_vf]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.map (algebraMap F (AlgebraicClosure F)), congrArg L.ι' (hright a)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨f a, rfl⟩
  · intro a ha
    change ambientValuation (L.ι' (f a)) = ambientValuation (L.ι' (f (laurentT _))) ^ a.order
    rw [L.val_ι' _ ((map_ne_zero f).mpr ha), mapLaurentCoeffs_t, mapLaurentCoeffs_order _ _ ha]

/-- The embedding for the algebraic closure setting restricts to the original embedding on Laurent
series over the original coefficient field. -/
theorem algebraicClosureSetting_comp (a : LaurentSeries k) :
    L.algebraicClosureSetting.ι (a.map (algebraMap k (AlgebraicClosure k))) = L.ι a :=
  L.ext a

/-- The original base is contained in the base of the Laurent setting over the algebraic closure. -/
theorem algebraicClosureSetting_base_le : L.S.base ≤ L.algebraicClosureSetting.S.base :=
  base_le_algebraic_closure L

end SpecializingHK.PaperIII.Section4.LaurentSetting
