import SpecializingHK.PaperI.Section2.Local.Haar
import ConcreteRVAxioms

/-!
# The mass of an RV fibre: equation (4.1)

Paper I, §4.1, equation (4.1): for `t ∈ RV(L)^k`,
`μ_L(t^♯(L)) = q_L^{-Σ_i vrv(t_i)}`.
With `q_L^{-∞} = 0` the same holds for `t ∈ (RV(L) ∪ {∞})^k`: a degenerate polydisc has
measure `0`. For `k = 0` both sides are `1`.
-/

open ValuativeRel MeasureTheory
open scoped ENNReal Pointwise Topology

namespace SpecializingHK.PaperI.Section2

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- The RV polydisc `t^♯(L) = {x ∈ L^k | rv(x_i) = t_i for all i}`. -/
def rvFibre {k : ℕ} (t : Fin k → RVL L) : Set (Fin k → L) := {x | ∀ i, rvL L (x i) = t i}

section

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L]

private theorem rvFibre_eq_pi {k : ℕ} (t : Fin k → RVL L) :
    rvFibre L t = Set.univ.pi (fun i => rvL L ⁻¹' {t i}) := by
  ext x
  simp [rvFibre]

private theorem rvL_fibre_none_eq : rvL L ⁻¹' {none} = {0} := by
  ext x
  exact RVCalc.rv_eq_none_iff

private theorem rvL_fibre_eq_openDisc {c : L} (hc : c ≠ 0) :
    rvL L ⁻¹' {rvL L c} = {x | vL L (x - c) < vL L c} := by
  ext x
  exact ACVFQE.Models.ConcreteValued.rv_eq_iff_close (vL L) x c hc

private theorem openDisc_eq_vadd_smul (a : L) {ϖ : L} (hϖ : ϖ ≠ 0) :
    {x | vL L (x - a) < vL L ϖ} = a +ᵥ (ϖ • maxIdeal L) := by
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
    Set.mem_smul_set_iff_inv_smul_mem₀ hϖ]
  change vL L (x - a) < vL L ϖ ↔ vL L (ϖ⁻¹ * (x - a)) < 1
  rw [← div_eq_inv_mul, Valuation.map_div, div_lt_one₀ ((vL L).pos_iff.mpr hϖ)]

end

variable [MeasurableSpace L] [BorelSpace L]

theorem measurableSet_rvL_fibre (t : RVL L) : MeasurableSet (rvL L ⁻¹' {t}) := by
  cases t with
  | none =>
    rw [rvL_fibre_none_eq L]
    exact measurableSet_singleton 0
  | some t =>
    obtain ⟨c, hc, hrv⟩ := RVCalc.rv_surjective (vL L) t
    rw [← hrv, rvL_fibre_eq_openDisc L hc, openDisc_eq_vadd_smul L c hc]
    exact (((isOpen_maxIdeal L).smul₀ hc).vadd c).measurableSet

-- Keep the section instances in the original signature.
set_option linter.unusedSectionVars false in
/-- A nonzero RV fibre is a multiplicative translate of `1 + 𝔪_L`:
`rv⁻¹(rv c) = c (1 + 𝔪_L)` for `c ≠ 0`. -/
theorem rvL_fibre_eq_smul {c : L} (hc : c ≠ 0) :
    rvL L ⁻¹' {rvL L c} = c • ((1 : L) +ᵥ maxIdeal L) := by
  rw [rvL_fibre_eq_openDisc L hc, openDisc_eq_vadd_smul L c hc]
  change (c + ·) '' ((c * ·) '' maxIdeal L) = (c * ·) '' ((1 + ·) '' maxIdeal L)
  simp only [Set.image_image, mul_add, mul_one]

/-- Equation (4.1) for `k = 1`: `μ_L(t^♯(L)) = q_L^{-vrv t}`. -/
theorem haar_rvL_fibre (t : RVLUnit L) :
    haar L (rvL L ⁻¹' {some t}) = (q L : ℝ≥0∞) ^ (-vrvZ L t) := by
  obtain ⟨c, hc, hrv⟩ := RVCalc.rv_surjective (vL L) t
  have hord := vrvZ_rv hc hrv
  rw [← hrv, rvL_fibre_eq_smul L hc, haar_smul L c hc, haar_one_add_maxIdeal L,
    mul_one, hord]

/-- `μ_L(∞^♯(L)) = μ_L({0}) = 0`. -/
theorem haar_rvL_fibre_none : haar L (rvL L ⁻¹' {none}) = 0 := by
  rw [rvL_fibre_none_eq L]
  have : (𝓝[≠] (0 : L)).NeBot := by
    refine (IsValuativeTopology.hasBasis_nhds_zero' L).inf_principal_neBot_iff.mpr ?_
    intro γ hγ
    obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective γ
    obtain ⟨b, hb, hbval⟩ := Valuation.IsNontrivial.exists_lt_one (v := vL L)
    have ha₀ : a ≠ 0 := (vL L).ne_zero_iff.mp (ha.trans_ne hγ)
    refine ⟨a * b, ?_, by simpa using mul_ne_zero ha₀ hb⟩
    change vL L (a * b) < γ
    rw [map_mul, ha]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hbval (pos_iff_ne_zero.mpr hγ)
  exact measure_singleton 0

/-- Equation (4.1) on `(RV(L) ∪ {∞})^k`, with `q_L^{-∞} = 0`. -/
theorem haarPi_rvFibre_withTop {k : ℕ} (t : Fin k → RVL L) :
    haarPi L k (rvFibre L t) = qpow L (∑ i, vrv L (t i)) := by
  rw [rvFibre_eq_pi L, haarPi_pi L]
  let qpowHom : Multiplicative (WithTop ℤ) →* ℝ≥0∞ :=
    { toFun := fun a => qpow L a.toAdd
      map_one' := qpow_zero
      map_mul' := fun a b => qpow_add a.toAdd b.toAdd }
  change (∏ i, haar L (rvL L ⁻¹' {t i})) = qpowHom (Multiplicative.ofAdd (∑ i, vrv L (t i)))
  rw [ofAdd_sum, map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  change haar L (rvL L ⁻¹' {t i}) = qpow L (vrv L (t i))
  cases t i with
  | none => exact haar_rvL_fibre_none L
  | some u => exact haar_rvL_fibre L u

/-- **Equation (4.1).** For `t ∈ RV(L)^k`, `μ_L(t^♯(L)) = q_L^{-Σ_i vrv(t_i)}`. -/
theorem haarPi_rvFibre {k : ℕ} (t : Fin k → RVLUnit L) :
    haarPi L k (rvFibre L (fun i => some (t i))) = (q L : ℝ≥0∞) ^ (-∑ i, vrvZ L (t i)) := by
  rw [haarPi_rvFibre_withTop L]
  change qpow L (∑ i, WithTop.addHom (vrvZ L (t i))) = _
  rw [← map_sum]
  rfl

/-- The empty VF tuple: `μ_L(t^♯(L)) = 1 = q_L^{0}` for `k = 0`. -/
theorem haarPi_rvFibre_zero (t : Fin 0 → RVL L) : haarPi L 0 (rvFibre L t) = 1 := by
  apply haarPi_zero L
  exact ⟨fun _ => 0, fun i => Fin.elim0 i⟩

/-- The open disc `𝔬(a, val ϖ) = {x | val(x - a) > val ϖ}` has measure `q_L^{-val ϖ}`. -/
theorem haar_openDisc (a ϖ : L) (hϖ : ϖ ≠ 0) :
    haar L {x | vL L (x - a) < vL L ϖ} = (q L : ℝ≥0∞) ^ (-ordZ L ϖ) := by
  rw [openDisc_eq_vadd_smul L a hϖ, haar_vadd L, haar_smul L ϖ hϖ, haar_maxIdeal L,
    mul_one]

end SpecializingHK.PaperI.Section2
