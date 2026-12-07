import SpecializingHK.PaperI.Section2.Local.RVCount

/-!
# The integration test of the blueprint

Blueprint, "Order of work", step 1: the quantifier-free disc formula `discFormula` of
`L_RV(ϖ)`, interpreted in a pointed local field `(L, ϖ_L)` and in a model of `ACVF`; the mass of
the RV fibres defined by `rvFibreFormula`, which is equation (4.1); the empty VF tuple; and a
distinguished point of order two.
-/

open ValuativeRel MeasureTheory FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0
open scoped ENNReal

namespace SpecializingHK.PaperI.Section2

section Local

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- In `(L, ϖ)` the disc formula defines `{(x, a) | val(x - a) > val ϖ}`. -/
theorem local_definedSet_discFormula (ϖ : L) (hϖ : ϖ ≠ 0) :
    definedSet (vL L) ϖ discFormula = {p | ordZ L ϖ < ordZ L (p.1 0 - p.1 1) ∨ p.1 0 = p.1 1} := by
  rw [definedSet_discFormula]
  ext p
  simp only [Set.mem_ofPred_eq]
  by_cases heq : p.1 0 = p.1 1
  · simp [heq, (vL L).pos_iff, hϖ]
  · simp only [heq, or_false, vL_lt_iff (sub_ne_zero.mpr heq) hϖ]

variable [MeasurableSpace L] [BorelSpace L]

/-- The fibre of the disc formula over `a`, in `(L, ϖ)`, has measure `q_L^{-val ϖ}`. -/
theorem local_measure_discFormula (ϖ a : L) (hϖ : ϖ ≠ 0) :
    haar L {x | (![x, a], (Fin.elim0 : Fin 0 → RVL L)) ∈ definedSet (vL L) ϖ discFormula} =
      (q L : ℝ≥0∞) ^ (-ordZ L ϖ) := by
  rw [definedSet_discFormula]
  exact haar_openDisc L a ϖ hϖ

/-- The point of order two: there is a point `ϖ_L` with `val ϖ_L = 2`, and for it the disc
formula defines discs of measure `q_L^{-2}`. -/
theorem local_measure_discFormula_ord_two :
    ∃ ϖ : L, IsPoint L ϖ ∧ ordZ L ϖ = 2 ∧ ∀ a : L,
      haar L {x | (![x, a], (Fin.elim0 : Fin 0 → RVL L)) ∈ definedSet (vL L) ϖ discFormula} =
        (q L : ℝ≥0∞) ^ (-2 : ℤ) := by
  obtain ⟨ϖ, hϖ, hord⟩ := exists_isPoint_ordZ_eq_two (L := L)
  refine ⟨ϖ, hϖ, hord, fun a => ?_⟩
  rw [local_measure_discFormula L ϖ a hϖ.1, hord]

/-- Equation (4.1) through the formula: the fibre of `rvFibreFormula k` over `t ∈ RV(L)^k` has
measure `q_L^{-Σ vrv(t_i)}`. -/
theorem local_measure_rvFibreFormula {k : ℕ} (t : Fin k → RVLUnit L) :
    haarPi L k {x | (x, fun i => some (t i)) ∈ definedSetLRV (vL L) (rvFibreFormula k)} =
      (q L : ℝ≥0∞) ^ (-∑ i, vrvZ L (t i)) := by
  rw [definedSetLRV_rvFibreFormula]
  exact haarPi_rvFibre L t

/-- The empty VF tuple: for `k = 0` the RV-fibre formula defines a set of mass `1`. -/
theorem local_measure_rvFibreFormula_zero (t : Fin 0 → RVL L) :
    haarPi L 0 {x | (x, t) ∈ definedSetLRV (vL L) (rvFibreFormula 0)} = 1 := by
  rw [definedSetLRV_rvFibreFormula]
  exact haarPi_rvFibre_zero L t

end Local

section ACVF

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- In the concrete model of `ACVF` given by an algebraically closed, nontrivially valued field
`(K, v)` with a point `ϖ`, the same disc formula defines the open disc
`{(x, a) | v(x - a) < v ϖ}`. -/
theorem acvf_definedSet_discFormula [IsAlgClosed K] (hnt : ∃ x : K, x ≠ 0 ∧ v x < 1) (ϖ : K) :
    VFRV v ⊨ Axioms.ACVF ∧
      definedSet v ϖ discFormula = {p | v (p.1 0 - p.1 1) < v ϖ} :=
  ⟨vfrv_model_ACVF v hnt, definedSet_discFormula v ϖ⟩

end ACVF

end SpecializingHK.PaperI.Section2
