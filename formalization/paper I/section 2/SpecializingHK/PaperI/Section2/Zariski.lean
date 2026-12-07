import SpecializingHK.PaperI.Section2.Inputs

/-!
# Lemma 2.3: a polynomial over `VF(𝕊)` vanishing on a small definable set

If `A ⊆ VF^n` is definable over the base `𝕊` and `dim_VF(A) < n`, then some nonzero polynomial
with coefficients in `VF(𝕊)` vanishes on `A`. Sets `A ⊆ VF^n` are encoded as
`DefSet (rawMixedSpace n 0) 𝕊` (no RV coordinates).
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry

namespace SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **Lemma 2.3.** The hypothesis `dim_VF(A) < n` of the paper, with `dim_VF(∅) = -∞`, is
`vfDim A < n ∨ A = ∅` (special-transformations' `vfDim` is `ℕ`-valued, with value `0` on `∅`). -/
theorem exists_polynomial_vanishing (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {n : ℕ} (A : DefSet (rawMixedSpace (M := M) n 0) (S.base : Set M))
    (hA : vfDim (rawRVSpace (M := M) 1) A < n ∨ A.carrier = ∅) :
    ∃ P : MvPolynomial (Fin n) (VFType (M := M)), P ≠ 0 ∧
      (∀ d, (P.coeff d).val ∈ S.base) ∧ ∀ a : A, P.eval a.val.1 = 0 := by
  rcases hA with hdim | hempty
  · let E := vfParameterField (M := M) (S.base : Set M)
    -- The identity selection keeps all VF coordinates. Saturation combines the
    -- pointwise algebraic dependencies into one equation over the parameter field.
    obtain ⟨p, hp, hvanishes⟩ := exists_polynomial_vanishing_on_selection
      S.saturated S.small A (id : Fin n → Fin n)
      (selection_dependent_of_arity_gt_vfDim hc _ (rawRVSpace_rvCoded 1) A id hdim)
    have hinj := MvPolynomial.map_injective (σ := Fin n) E.subtype Subtype.val_injective
    refine ⟨p.map E.subtype, ?_, ?_, ?_⟩
    · intro hzero
      apply hp
      exact hinj (hzero.trans (map_zero (MvPolynomial.map E.subtype)).symm)
    · intro d
      rw [MvPolynomial.coeff_map]
      exact S.isBase.dclClosed
        ⟨.vf, vfParameterField_le_definableClosureField (S.base : Set M) (p.coeff d).property⟩
    · intro a
      exact (MvPolynomial.eval_map E.subtype a.val.1 p).trans (hvanishes a)
  · refine ⟨1, one_ne_zero, ?_, ?_⟩
    · intro d
      rw [MvPolynomial.coeff_one]
      split
      · exact S.base.fun_mem Fn.vfOne Fin.elim0 (fun i => i.elim0)
      · exact S.base.fun_mem Fn.vfZero Fin.elim0 (fun i => i.elim0)
    · intro a
      have ha : a.val ∈ (∅ : Set _) :=
        Eq.mp (congrArg (fun s => a.val ∈ s) hempty) a.property
      exact ((Set.mem_empty_iff_false _).mp ha).elim

end SpecializingHK.PaperI.Section2
