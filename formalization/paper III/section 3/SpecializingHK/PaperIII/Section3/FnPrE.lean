import SpecializingHK.PaperIII.Section3.Fn
import SpecializingHK.PaperIII.Section3.SchwartzAuxRep

/-!
# Paper III, Corollary 3.4 (2): partial integrals over any set of coordinates

Fourier-ACVF's `pr_E f` for a set `E` of `n` of the `n + m` coordinates is `Fun.prPerm σ f` for a permutation `σ`
sending the first `n` coordinates into `E` (`Fun.prE`, `Fun.prSet`, `permOf`): the partial integral over the last `m`
coordinates of `y ↦ f(y ∘ σ⁻¹)`. Its specialization is `a ↦ ∫ f_L((a, y) ∘ σ⁻¹) dy`, the integral over the coordinates
outside `E` with `a` on the coordinates in `E` (`corollary_3_4_2_prPerm`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped Matrix
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open FourierSection2

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

/-- **Corollary 3.4 (2), `pr_E` for any set of coordinates.** For a permutation `σ` of the `n + m` coordinates,
the partial integral `Fun.prPerm σ f` (Fourier-ACVF; `pr_E f` with `E = σ(first n coordinates)`) specializes to
`a ↦ ∫_{L^m} f_L((a, y) ∘ σ⁻¹) dy`, for `p_L` large, uniformly in `a`, for any representatives `R` of `f` and `R'` of
`pr_E f`. -/
theorem corollary_3_4_2_prPerm {n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (R : Bounded.Rep (M := M) (S.base : Set M) (n + m)) (R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (hR' : (Quotient.mk _ R' : (fourierSetting hc S).Fun n) =
      Setting.Fun.prPerm (fourierSetting hc S) σ (Quotient.mk _ R)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
      repLocal hc ϖ hU S hS R' L a =
        ∫ y, repLocal hc ϖ hU S hS R L ((Fin.append a y) ∘ σ.symm) ∂(dxMeasure L.carrier m) := by
  let T := fourierSetting hc S
  let A := σ.permMatrix (VF M)
  let A_L (L : PointedLocalField) := σ.permMatrix L.carrier
  have hA (i j : Fin (n + m)) : IsSpecOf ϖ (A i j) (fun L => A_L L i j) := by
    simp only [A, A_L, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    split_ifs
    · exact SchwartzAux.isSpecOf_one ϖ
    · exact SchwartzAux.isSpecOf_zero ϖ
  let τ := T.affineTransport A (T.permMatrix_mem σ) (Setting.permMatrix_det_ne σ)
    0 (fun _ => T.zero_mem_base)
  let P := Bounded.Rep.push τ R
  have hP : (Quotient.mk _ R' : T.Fun n) = Quotient.mk _ (Bounded.Rep.pint P) := hR'
  obtain ⟨Nrep, hrep⟩ := SchwartzAux.repLocal_eq_of_mk_eq hc ϖ hU S hS R' (Bounded.Rep.pint P) hP
  obtain ⟨Nint, hint⟩ := corollary_3_4_2_pint hc ϖ hU S hS P
  obtain ⟨Nperm, hperm⟩ := SchwartzAux.repLocal_affine' hc ϖ hU S hS A (T.permMatrix_mem σ)
    (Setting.permMatrix_det_ne σ) 0 (fun _ => T.zero_mem_base) A_L hA
    (fun _ => 0) (fun _ => SchwartzAux.isSpecOf_zero ϖ) R
  refine ⟨max Nrep (max Nint Nperm), fun L hL a => ?_⟩
  obtain ⟨hrepL, hL'⟩ := max_lt_iff.mp hL
  obtain ⟨hintL, hpermL⟩ := max_lt_iff.mp hL'
  rw [hrep L hrepL, hint L hintL]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  have h := hperm L hpermL ((Fin.append a y) ∘ σ.symm)
  change repLocal hc ϖ hU S hS P L (A_L L *ᵥ ((Fin.append a y) ∘ σ.symm) + 0) = _ at h
  simpa only [A_L, add_zero, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mulVec,
    Function.comp_def, Equiv.symm_apply_apply] using h

end Pointed

end SpecializingHK.PaperIII.Section3
