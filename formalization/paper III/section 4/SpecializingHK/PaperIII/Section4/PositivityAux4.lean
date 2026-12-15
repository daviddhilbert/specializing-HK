import FourierSection3.BoundedIntegrable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section4 (vfValues)
open DiamondIntegral.Section2
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (S : Setting M)

/-- The zero vector has all its coordinates in the base. -/
theorem zero_vec_mem {n : ℕ} (i : Fin n) :
    ((0 : Fin n → VF M) i).val ∈ (S.C.base : Set M) := S.zero_mem_base

/-- Adjoining a phase and other coordinates defines the negation of the phase over the same base. -/
theorem append_neg_definable {n : ℕ} (d : Fin 1 → VF M) (x : Fin n → VF M) :
    ∀ b ∈ Bounded.adjoinPt (S.C.base : Set M) (Fin.append (-d) x),
      (Bounded.adjoinPt (S.C.base : Set M) (Fin.append d x)).Definable₁ LRV {b} := by
  refine adjoinPt_definable (Bounded.subset_adjoinPt _ _) _ (fun i => ?_)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, Pi.neg_apply]
    apply vf_neg_mem_closure
    exact mem_closure_of_mem (Or.inr ⟨Fin.castAdd n j, by simp [vfValues, Fin.append_left]⟩)
  · simp only [Fin.append_right]
    exact mem_closure_of_mem (Or.inr ⟨Fin.natAdd 1 j, by simp [vfValues, Fin.append_right]⟩)

/-- Negating the phase preserves invariance under a set of translations closed under negation. -/
theorem firstInv_of_negPhaseValue {n : ℕ} {W : Set (VF M)} {F H : S.Fun (1 + n)}
    (hW : ∀ a ∈ W, -a ∈ W) (hF : FirstInv S W F)
    (h : ∀ d : Fin 1 → VF M, ∀ x : Fin n → VF M,
      Agr S.hc (Setting.Fun.value S H (Fin.append d x))
        (Setting.Fun.value S F (Fin.append (-d) x))) :
    FirstInv S W H := by
  intro d d' x hd
  have hn : (-d) 0 - (-d') 0 ∈ W := by
    simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using hW _ hd
  exact ((h d x).trans (hF (-d) (-d') x hn)
    (fun b hb => (append_neg_definable S d x b hb).mono Set.subset_union_left)).trans (h d' x).symm
    (fun b hb => (append_neg_definable S d' x b hb).mono Set.subset_union_right)

end SpecializingHK.PaperIII.Section4
