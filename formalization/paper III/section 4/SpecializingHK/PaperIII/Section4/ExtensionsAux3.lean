import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.LaurentSeries
import HilbertMathlib.Foundation.ModelTheory.QESaturatedExtension
import Section3.ModelContext
import Section6.ConcreteExtension
import Theorem23

/-!
# Cardinal bounds and saturation for Laurent series field extensions
-/

set_option autoImplicit false

namespace SpecializingHK.PaperIII.Section4

/-- An inequality between the cardinalities of the coefficient types gives the same inequality
between the cardinalities of their Laurent series. -/
theorem laurentSeries_card_le {F k : Type} [Zero F] [Zero k]
    (h : Cardinal.mk F ≤ Cardinal.mk k) :
    Cardinal.mk (LaurentSeries F) ≤ Cardinal.mk (LaurentSeries k) := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  let f : ZeroHom F k := ⟨fun c => Equiv.swap (e 0) 0 (e c), Equiv.swap_apply_left _ _⟩
  have hf : Function.Injective f := (Equiv.swap (e 0) 0).injective.comp e.injective
  exact Cardinal.mk_le_of_injective (f := fun a : LaurentSeries F => a.map f) fun _ _ hab =>
    HahnSeries.ext (funext fun j => hf (congrArg (fun a : LaurentSeries k => a.coeff j) hab))

/-- If a field has cardinality at most that of an infinite field `k`, the algebraic closure of
the Laurent series field over its algebraic closure has cardinality at most that of `k((t))`. -/
theorem algebraicClosure_laurentSeries_card_le {k F : Type} [Field k] [Infinite k] [Field F]
    (hF : Cardinal.mk F ≤ Cardinal.mk k) :
    Cardinal.mk (AlgebraicClosure (LaurentSeries (AlgebraicClosure F))) ≤
      Cardinal.mk (LaurentSeries k) := by
  have hk : Cardinal.aleph0 ≤ Cardinal.mk k := Cardinal.aleph0_le_mk k
  have hcoeff : Cardinal.mk (AlgebraicClosure F) ≤ Cardinal.mk k :=
    (Algebra.IsAlgebraic.cardinalMk_le_max F (AlgebraicClosure F)).trans (max_le hF hk)
  have hLaurent : Cardinal.mk k ≤ Cardinal.mk (LaurentSeries k) :=
    Cardinal.mk_le_of_injective (HahnSeries.single_injective (R := k) (0 : ℤ))
  exact (Algebra.IsAlgebraic.cardinalMk_le_max _ _).trans
    (max_le (laurentSeries_card_le hcoeff) (hk.trans hLaurent))

open SpecialTransformations.Section6

/-- The valued field sort and the leading-term sort together have cardinality at most that of
the underlying infinite field, since every leading term has a field representative. -/
theorem concreteValued_card_le {K Γ : Type} [Field K] [Infinite K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) :
    Cardinal.mk (ConcreteValued.Carrier v) ≤ Cardinal.mk K := by
  have hrv := Cardinal.mk_le_of_surjective (ConcreteValued.rv_surjective v)
  rw [ConcreteValued.Carrier, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
    Cardinal.add_eq_max (Cardinal.aleph0_le_mk K), max_eq_left hrv]

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3

private theorem satAt_of_saturated {M : Type} [LRV.Structure M] {κ : Cardinal}
    (hs : Saturated M κ) : MarkerBridge.SatAt LRV M κ := by
  intro A g hA p hp
  let bind (φ : LRV.Formula (A ⊕ Unit)) : LRV.BoundedFormula A 1 :=
    BoundedFormula.relabel (Sum.elim Sum.inl (fun _ : Unit => Sum.inr 0)) φ
  have hbind (φ : LRV.Formula (A ⊕ Unit)) (x : Fin 1 → M) :
      (bind φ).Realize g x ↔ φ.Realize (Sum.elim g (fun _ => x 0)) := by
    dsimp only [bind]
    rw [BoundedFormula.realize_relabel, Formula.boundedFormula_realize_eq_realize]
    have heq : Sum.elim g (x ∘ Fin.castAdd 0) ∘
        Sum.elim Sum.inl (fun _ : Unit => Sum.inr (0 : Fin 1)) =
          Sum.elim g (fun _ => x 0) := by
      funext a
      cases a <;> rfl
    rw [heq]
  have hfin : FinitelySatisfiable g (bind '' p) := by
    intro l hl
    let φ (ψ : {ψ // ψ ∈ l}) : LRV.Formula (A ⊕ Unit) := (hl ψ.val ψ.property).choose
    let : Finite {ψ // ψ ∈ l} := l.finite_toSet
    have hφ (ψ : {ψ // ψ ∈ l}) : φ ψ ∈ p ∧ bind (φ ψ) = ψ.val :=
      (hl ψ.val ψ.property).choose_spec
    have hsub : Set.range φ ⊆ p := by
      rintro _ ⟨ψ, rfl⟩
      exact (hφ ψ).1
    obtain ⟨b, hb⟩ := hp (Set.range φ) (Set.finite_range φ) hsub
    refine ⟨fun _ => b, fun ψ hψ => ?_⟩
    let a : {ψ // ψ ∈ l} := ⟨ψ, hψ⟩
    change a.val.Realize g (fun _ => b)
    rw [← (hφ a).2]
    exact (hbind (φ a) (fun _ => b)).mpr (hb _ ⟨a, rfl⟩)
  obtain ⟨x, hx⟩ := hs A g hA _ hfin
  exact ⟨x 0, fun φ hφ => (hbind φ x).mp (hx _ ⟨φ, hφ, rfl⟩)⟩

/-- An embedding of a substructure of a small canonical model of algebraically closed valued
fields into a saturated canonical model extends to the entire small model. -/
theorem exists_embedding_of_small {U M : Type} [LRV.Structure U] [LRV.Structure M]
    (hU : U ⊨ CanonicalTheory.CanonicalACVF) (hM : M ⊨ CanonicalTheory.CanonicalACVF)
    {κ : Cardinal} (hs : Saturated M κ) (hcard : Cardinal.mk U < κ)
    (S : LRV.Substructure U) (f : S ↪[LRV] M) :
    ∃ e : U ↪[LRV] M, ∀ x : S, e x = f x := by
  apply QESaturatedExtension.extension_of_fullQE LocalAssembly.fullQE U M hU hM ?_ S f
  intro A g hA
  exact satAt_of_saturated hs A g (hA.trans_le (Order.succ_le_of_lt hcard))

end SpecializingHK.PaperIII.Section4
