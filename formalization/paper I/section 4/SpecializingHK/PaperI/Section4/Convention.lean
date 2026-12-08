import SpecializingHK.PaperI.Section4.FormulaKit

/-!
# Paper I, Convention 4.2: traces and independence of the formulas

* `holds_substructure_iff_of_isQF` (`FormulaKit.lean`): for `K = 𝕄 ⊨ HEN₀` (a henselian
  substructure of `𝕌`), the set defined in `𝕄` by a quantifier-free formula is the trace of the
  set it defines in `𝕌`.
* `eventually_holdsAt_iff`: for `K = L ∈ 𝔏`, the set `X(L)` depends on the quantifier-free formula
  chosen for `X`, but only for finitely many values of `p_L`: two quantifier-free formulas that
  define the same set in `𝕌` (a model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`) define the same set in every `L`
  with `p_L` large.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

/-- **Convention 4.2**: two quantifier-free formulas with parameter variables `Fin p ⊕ Fin q` that
define the same family of sets in `𝕌` define the same sets in all `L ∈ 𝔏` with `p_L` large,
uniformly in the parameters. -/
theorem eventually_holdsAt_iff {U : Type} [LRV.Structure U] {ϖU : U}
    (hU : ModelsTheory ϖU ACVFpt) {p q n m : ℕ}
    (φ φ' : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m))) (hφ : φ.IsQF) (hφ' : φ'.IsQF)
    (h : ∀ (b : Fin p ⊕ Fin q → U) (x : Fin n ⊕ Fin m → U), IsSorted b → IsSorted x →
      (Holds ϖU φ (Sum.elim b x) ↔ Holds ϖU φ' (Sum.elim b x))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV) (x : Fin n → L.carrier) (t : Fin m → L.RV),
        L.HoldsAt₂ φ b c x t ↔ L.HoldsAt₂ φ' b c x t := by
  let lift : ((Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m)) →
      (Empty ⊕ (Fin p ⊕ Fin q)) ⊕ (Fin n ⊕ Fin m) :=
    Sum.elim (fun i => Sum.inl (Sum.inr i)) Sum.inr
  let ψ := (φ.iff φ').relabel lift
  let σ : LRVpt.Sentence := allT (allT ψ)
  have hψ : ψ.IsQF := isQF_relabel ((hφ.imp hφ').inf (hφ'.imp hφ)) lift
  have holdsψ {K : Type} [LRV.Structure K] (ϖ : K) (a : Empty → K)
      (b : Fin p ⊕ Fin q → K) (x : Fin n ⊕ Fin m → K) :
      Holds ϖ ψ (Sum.elim (Sum.elim a b) x) ↔
        (Holds ϖ φ (Sum.elim b x) ↔ Holds ϖ φ' (Sum.elim b x)) := by
    have hcomp : (Sum.elim (Sum.elim a b) x) ∘ lift = Sum.elim b x := by
      funext i
      cases i <;> rfl
    calc
      Holds ϖ ψ (Sum.elim (Sum.elim a b) x) ↔
          Holds ϖ (φ.iff φ') ((Sum.elim (Sum.elim a b) x) ∘ lift) :=
        Formula.realize_relabel (M := Pointed K ϖ)
      _ ↔ (Holds ϖ φ (Sum.elim b x) ↔ Holds ϖ φ' (Sum.elim b x)) := by
        rw [hcomp]
        exact Formula.realize_iff (M := Pointed K ϖ)
  have hσ : Models ϖU σ := by
    change Holds ϖU (allT (allT ψ)) (default : Empty → U)
    apply (holds_allT ϖU (allT ψ) _).mpr
    intro b hb
    apply (holds_allT ϖU ψ _).mpr
    intro x hx
    exact (holdsψ ϖU _ b x).mpr (h b x hb hx)
  obtain ⟨N, hN⟩ := eventually_of_downward (downward_of_isQF hψ).allT.allT hU hσ
  refine ⟨N, fun L hL b c x t => ?_⟩
  let a : Empty → Pointed L.K L.pt := default
  have hlocal : Holds L.pt (allT (allT ψ)) a := hN L hL
  have hb := (PointedLocalField.holds_allT L (allT ψ) a).mp hlocal b c
  have hx := (PointedLocalField.holds_allT L ψ _).mp hb x t
  exact (holdsψ L.pt _ (L.assign b c) (L.assign x t)).mp hx

end SpecializingHK.PaperI.Section4
