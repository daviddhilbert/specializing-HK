import SpecializingHK.PaperII.Section5.Analysis
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Paper II, §5.2: the zero set of a nonzero polynomial has measure zero

For an arbitrary nonarchimedean local field `K`, we prove `zeroSetNull` (`ZeroSetNull K`):
for every nonzero polynomial `G ∈ K[y_1, …, y_n]`, the zero locus `{y ∈ K^n | G(y) = 0}` has
`haarPi K n`-measure zero.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ValuativeRel
open scoped ENNReal Pointwise

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI.Section2

section Local

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

/-- **§5.2** (before equation (5.2)): "the zero set of `G` has measure zero".

Let:
* `K` be a nonarchimedean local field with Haar measure `haarPi K n` on `K^n`;
* `n : ℕ` and `G : MvPolynomial (Fin n) K` with `G ≠ 0`.

Then
```
haarPi K n {y | MvPolynomial.eval y G = 0} = 0.
``` -/
def ZeroSetNull : Prop :=
  ∀ {n : ℕ} (G : MvPolynomial (Fin n) K), G ≠ 0 →
    haarPi K n {y : Fin n → K | MvPolynomial.eval y G = 0} = 0

omit [MeasurableSpace K] [BorelSpace K] in
private theorem secondCountableTopology_localField : SecondCountableTopology K := by
  let _ : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  have _ : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup (G := K)
  let _ : (Valued.v (R := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K).comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let _ : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField K (ValuativeRel.ValueGroupWithZero K)
  have _ : ProperSpace K :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  exact secondCountable_of_proper (α := K)

private theorem haar_singleton_zero : haar K {(0 : K)} = 0 := by
  obtain ⟨π, hπ, hπOrd⟩ := exists_uniformizer (L := K)
  have hsmul : π • ({(0 : K)} : Set K) = {0} := by
    ext x
    simp
  have hscale : haar K {(0 : K)} = (q K : ℝ≥0∞) ^ (-ordZ K π) * haar K {0} := by
    simpa only [hsmul] using (haar_smul K π hπ {0})
  rw [hπOrd, zpow_neg_one] at hscale
  have hfin : haar K {(0 : K)} ≠ ⊤ := by
    have hle : haar K {(0 : K)} ≤ haar K (maxIdeal K) :=
      measure_mono (Set.singleton_subset_iff.mpr (by simp [maxIdeal]))
    exact ne_top_of_le_ne_top (by rw [haar_maxIdeal]; exact ENNReal.one_ne_top) hle
  have htoReal : (haar K {(0 : K)}).toReal = (q K : ℝ)⁻¹ * (haar K {0}).toReal := by
    have h1 := congrArg ENNReal.toReal hscale
    rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h1
  have hq1 : (1 : ℝ) < (q K : ℝ) := by exact_mod_cast one_lt_q K
  have hinv_ne_one : (q K : ℝ)⁻¹ ≠ 1 := (inv_lt_one_of_one_lt₀ hq1).ne
  have hzero_real : (haar K {(0 : K)}).toReal = 0 := by
    have hmul : ((q K : ℝ)⁻¹ - 1) * (haar K {0}).toReal = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hinv_ne_one)
  exact (ENNReal.toReal_eq_zero_iff (haar K {0})).mp hzero_real |>.resolve_right hfin

private theorem nullSingletonClass_haar : NullSingletonClass (haar K) := by
  refine ⟨fun x => ?_⟩
  have hEq : ({x} : Set K) = x +ᵥ ({(0 : K)} : Set K) := by
    ext y
    simp [eq_comm]
  rw [hEq, haar_vadd, haar_singleton_zero]

private theorem zeroSetNull_aux :
    ∀ (n : ℕ) (G : MvPolynomial (Fin n) K), G ≠ 0 →
      haarPi K n {y : Fin n → K | MvPolynomial.eval y G = 0} = 0
  | 0, G, hG => by
    have hEmpty : {y : Fin 0 → K | MvPolynomial.eval y G = 0} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hy
      apply hG
      have hEq : ∀ p : MvPolynomial (Fin 0) K, p = MvPolynomial.C (MvPolynomial.eval y p) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [map_add, ← hp, ← hq]
        | mul_X _ i => exact Fin.elim0 i
      rw [hEq G, hy, map_zero]
    rw [hEmpty, measure_empty]
  | n + 1, G, hG => by
    have _ : SecondCountableTopology K := secondCountableTopology_localField K
    have _ : NullSingletonClass (haar K) := nullSingletonClass_haar K
    let P : Polynomial (MvPolynomial (Fin n) K) := MvPolynomial.finSuccEquiv K n G
    have hP : P ≠ 0 := fun h0 => hG ((MvPolynomial.finSuccEquiv K n).map_eq_zero_iff.mp h0)
    let H : MvPolynomial (Fin n) K := P.leadingCoeff
    have hH : H ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    let Z : Set (Fin (n + 1) → K) := {y | MvPolynomial.eval y G = 0}
    have hZ_meas : MeasurableSet Z :=
      (isClosed_singleton.preimage (MvPolynomial.continuous_eval G)).measurableSet
    let e : (Fin (n + 1) → K) ≃ᵐ K × (Fin n → K) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => K) 0
    have hmp : MeasurePreserving e.symm ((haar K).prod (haarPi K n)) (haarPi K (n + 1)) := by
      simpa [haarPi, e] using
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => haar K) 0).symm
    have hS_meas : MeasurableSet (e.symm ⁻¹' Z) := e.symm.measurable hZ_meas
    rw [← hmp.measure_preimage hZ_meas.nullMeasurableSet, Measure.prod_apply_symm hS_meas]
    have hae : (fun s : Fin n → K => haar K ((fun x : K => (x, s)) ⁻¹' (e.symm ⁻¹' Z))) =ᵐ[haarPi K n]
        fun _ => 0 := by
      have hH_zero : haarPi K n {s : Fin n → K | MvPolynomial.eval s H = 0} = 0 :=
        zeroSetNull_aux n H hH
      have hH_ae : ∀ᵐ s ∂(haarPi K n), MvPolynomial.eval s H ≠ 0 := by
        simpa [ae_iff] using hH_zero
      filter_upwards [hH_ae] with s hs
      have hpre : (fun x : K => (x, s)) ⁻¹' (e.symm ⁻¹' Z) =
          {x : K | Polynomial.IsRoot (Polynomial.map (MvPolynomial.eval s) P) x} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Z, Polynomial.IsRoot]
        have hcons : e.symm (x, s) = Fin.cons x s := by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
        rw [hcons, MvPolynomial.eval_eq_eval_mv_eval']
      rw [hpre]
      have hps_ne : Polynomial.map (MvPolynomial.eval s) P ≠ 0 := by
        intro h0
        apply hs
        have hcoeff := congrArg (fun q : Polynomial K => q.coeff P.natDegree) h0
        simpa [H, Polynomial.coeff_map, Polynomial.coeff_natDegree] using hcoeff
      exact (Polynomial.finite_setOfPred_isRoot hps_ne).measure_zero (haar K)
    rw [lintegral_congr_ae hae, lintegral_zero]

theorem zeroSetNull : ZeroSetNull K := fun G hG => zeroSetNull_aux K _ G hG

end Local

end SpecializingHK.PaperII.Section5
