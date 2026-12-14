import SpecializingHK.PaperII.Section4.Rem44

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer

namespace SpecializingHK.PaperII.Section4

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

/-- Haar measure on `L` normalized so that `𝒪_L` has measure `1`. -/
def normHaar1 (L : PointedLocalField) : Measure L.carrier :=
  ((L.q : ℝ≥0∞))⁻¹ • haar L.carrier

/-- Product Haar measure scaled by the inverse of the measure of the integer points. -/
def normHaar (L : PointedLocalField) (k : ℕ) : Measure (Fin k → L.carrier) :=
  ((L.q : ℝ≥0∞) ^ k)⁻¹ • haarPi L.carrier k

/-- **Remark 4.7 (2).** “The Haar measure is normalized so that `μ_L(m_L) = 1`.
For the normalization in which `O_L` has measure 1 the integral is to be divided by `q_L^k`.”

* `normHaar1 L` gives `𝒪_L` measure `1`.
* Its `k`-fold product measure is `normHaar L k`, which gives `𝒪_L^k` measure `1`.
* Dividing by `q_L^k` applies to all nonnegative integrands and to both forms of the integral of
  Corollary 4.6. -/
def Rem47Scaling : Prop :=
  ∀ (L : PointedLocalField) (k : ℕ),
    normHaar1 L (integers L.carrier) = 1 ∧
    Measure.pi (fun _ : Fin k => normHaar1 L) = normHaar L k ∧
    normHaar L k (intPoints L k) = 1 ∧
    (∀ f : (Fin k → L.carrier) → ℝ≥0∞,
      (∫⁻ x in intPoints L k, f x ∂(normHaar L k)) =
        (∫⁻ x in intPoints L k, f x ∂(haarPi L.carrier k)) / (L.q : ℝ≥0∞) ^ k) ∧
    (∀ {l : ℕ} (F : Fin l → MvPolynomial (Fin k) ℤ) (s : Fin l → ℝ),
      (∫⁻ x in intPoints L k, ∏ j, absL L (MvPolynomial.aeval x (F j)) ^ (s j)
        ∂(normHaar L k)) = denefIntegral0 L F s / (L.q : ℝ≥0∞) ^ k) ∧
    (∀ {p l : ℕ} (F : Fin l → MvPolynomial (Fin (p + k)) ℤ) (b : Fin p → L.carrier)
        (s : Fin l → ℝ),
      (∫⁻ x in intPoints L k, ∏ j, absL L (polyAt L (F j) b x) ^ (s j) ∂(normHaar L k)) =
        denefIntegral L F b s / (L.q : ℝ≥0∞) ^ k)

theorem rem47Scaling : Rem47Scaling := by
  intro L k
  have hq : (L.q : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
  have h1 : normHaar1 L (integers L.carrier) = 1 := by
    rw [normHaar1, Measure.smul_apply, smul_eq_mul, haar_integers L.carrier]
    exact ENNReal.inv_mul_cancel hq (ENNReal.natCast_ne_top _)
  have hpi : Measure.pi (fun _ : Fin k => normHaar1 L) = normHaar L k := by
    have hq1 : (1 : ℝ≥0∞) ≤ (L.q : ℝ≥0∞) := by
      exact_mod_cast (one_lt_q L.carrier).le
    have hle : normHaar1 L ≤ haar L.carrier :=
      Measure.le_iff.mpr fun s _ => by
        rw [normHaar1, Measure.smul_apply, smul_eq_mul]
        calc ((L.q : ℝ≥0∞))⁻¹ * haar L.carrier s
            ≤ 1 * haar L.carrier s := by gcongr; exact ENNReal.inv_le_one.mpr hq1
          _ = haar L.carrier s := one_mul _
    have : SigmaFinite (normHaar1 L) := Measure.sigmaFinite_of_le (haar L.carrier) hle
    refine Measure.pi_eq fun s _ => ?_
    rw [normHaar, Measure.smul_apply, smul_eq_mul, haarPi_pi L.carrier]
    simp only [normHaar1, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_fin, ENNReal.inv_pow]
  have hscale (f : (Fin k → L.carrier) → ℝ≥0∞) :
      (∫⁻ x in intPoints L k, f x ∂(normHaar L k)) =
        (∫⁻ x in intPoints L k, f x ∂(haarPi L.carrier k)) / (L.q : ℝ≥0∞) ^ k := by
    rw [normHaar, setLIntegral_smul_measure, smul_eq_mul, div_eq_mul_inv, mul_comm]
  refine ⟨h1, hpi, ?_, hscale, fun F s => hscale _, fun F b s => hscale _⟩
  rw [normHaar, Measure.smul_apply, smul_eq_mul, rem47Normalization L k]
  exact ENNReal.inv_mul_cancel (pow_ne_zero k hq) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))

/-- **Remark 4.7 (3).** “For example, for `F_1 = 1` every factor has `β_ν = 0` and
the integral is the constant `q_L^k`, which has no poles at all.”

* For every `s ∈ ℝ`, the integral equals `q_L^k`.
* The constant function `s ↦ q_L^k` is analytic on `ℂ` and agrees with the integral for `s > 0`.
* Every meromorphic function `Z` on `ℂ` that agrees with the integral at every real `s > 0`
  has no pole anywhere (`0 ≤ meromorphicOrderAt Z s` for all `s ∈ ℂ`). -/
def Rem47One : Prop :=
  ∀ (L : PointedLocalField) (k : ℕ),
    (∀ s : Fin 1 → ℝ,
      denefIntegral0 L (fun _ : Fin 1 => (1 : MvPolynomial (Fin k) ℤ)) s =
        (L.q : ℝ≥0∞) ^ k) ∧
    (∀ s : ℂ, AnalyticAt ℂ (fun _ : ℂ => (L.q : ℂ) ^ k) s) ∧
    (∀ s : ℝ, 0 < s →
      (fun _ : ℂ => (L.q : ℂ) ^ k) s =
        ((denefIntegral0 L (fun _ : Fin 1 => (1 : MvPolynomial (Fin k) ℤ))
          (fun _ => s)).toReal : ℂ)) ∧
    (∀ Z : ℂ → ℂ, MeromorphicOn Z Set.univ →
      (∀ s : ℝ, 0 < s →
        Z s = ((denefIntegral0 L (fun _ : Fin 1 => (1 : MvPolynomial (Fin k) ℤ))
          (fun _ => s)).toReal : ℂ)) →
      ∀ s : ℂ, 0 ≤ meromorphicOrderAt Z s)

theorem rem47One : Rem47One := by
  intro L k
  have h (s : Fin 1 → ℝ) :
      denefIntegral0 L (fun _ : Fin 1 => (1 : MvPolynomial (Fin k) ℤ)) s =
        (L.q : ℝ≥0∞) ^ k := by
    have hone : absL L 1 = 1 := by simp [absL, ord, qpow]
    simp only [denefIntegral0, map_one, hone, ENNReal.one_rpow, Finset.prod_const_one,
      lintegral_const, Measure.restrict_apply_univ, one_mul]
    exact rem47Normalization L k
  have hreal (s : ℝ) (_ : 0 < s) :
      (L.q : ℂ) ^ k =
        ((denefIntegral0 L (fun _ : Fin 1 => (1 : MvPolynomial (Fin k) ℤ))
          (fun _ => s)).toReal : ℂ) := by
    rw [h]
    simp
  refine ⟨h, fun _ => analyticAt_const, hreal, ?_⟩
  intro Z hZ hEq
  let c : ℂ := (L.q : ℂ) ^ k
  let f : ℂ → ℂ := fun z => Z z - c
  have hf : Meromorphic f := meromorphicOn_univ.1 (hZ.fun_sub (MeromorphicOn.const c))
  have hfreq : ∃ᶠ z in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, f z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let t : ℝ := 1 + ε / 2
    have ht0 : 0 < t := by positivity
    have htne : (t : ℂ) ≠ 1 := by
      intro h1
      have : 1 + ε / 2 = 1 := Complex.ofReal_inj.mp h1
      linarith
    have hdist : dist (t : ℂ) 1 < ε := by
      rw [Complex.dist_eq, show (t : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by simp [t],
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    refine ⟨(t : ℂ), hball ⟨hdist, htne⟩, ?_⟩
    change Z (t : ℂ) - c = 0
    rw [hEq t ht0, ← hreal t ht0, sub_self]
  have hord1 : meromorphicOrderAt f 1 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr ((hf 1).frequently_zero_iff_eventuallyEq_zero.mp hfreq)
  have hord_all : ∀ s : ℂ, meromorphicOrderAt f s = ⊤ :=
    hf.exists_meromorphicOrderAt_eq_top_iff_forall.mp ⟨1, hord1⟩
  have hc0 : c ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne')
  intro s
  have hevfs : f =ᶠ[nhdsWithin s {s}ᶜ] 0 := meromorphicOrderAt_eq_top_iff.mp (hord_all s)
  have hZeq : Z =ᶠ[nhdsWithin s {s}ᶜ] fun _ => c :=
    hevfs.mono fun z hz => sub_eq_zero.mp hz
  rw [meromorphicOrderAt_congr hZeq, meromorphicOrderAt_const]
  simp [hc0]

/-- **Remark 4.7 (3)**, the example `F_1 = 1`: “a factor with `β_ν = 0` is the nonzero constant
`1 - q_L^{-a_ν}` and gives no pole. For example, for `F_1 = 1` every factor has `β_ν = 0` and
the integral is the constant `q_L^k`, which has no poles at all.”

The conclusion of Corollary 4.6 holds for `F_1 = 1` with data having at least one denominator
factor (`0 < τ.d`), every factor satisfying `β_ν = 0`, and an empty set of candidate poles.
Specifically, the single term `X^{k - 1} (1 - X^{-1})^{-1}` with `ℓ = 1` contributes
```
(q_L - 1) · q_L^{k - 1} (1 - q_L^{-1})^{-1} = q_L^k.
``` -/
def Rem47OneData : Prop :=
  ∀ k : ℕ, ∃ (N r : ℕ) (m : Fin r → ℕ)
      (V : (i : Fin r) → LRVpt.Formula ((Fin 0 ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin (m i))))
      (ℓ : Fin r → ℕ) (R : Fin r → List (DenefTerm 1)),
      (∀ i, (V i).IsQF) ∧
      (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt → ∀ i, VrvConstFibres ϖ ⊤ (V i)) ∧
      (∃ i, ∃ τ ∈ R i, 0 < τ.d) ∧
      (∀ i, ∀ τ ∈ R i, ∀ ν, τ.β ν = 0) ∧
      (⋃ i, denefPoles (R i)) = ∅ ∧
      ∀ L : PointedLocalField, N < L.p → ordZ L.carrier L.point = 1 →
        (∀ i, VrvConstL (V i) L Fin.elim0) ∧
        ∀ s : Fin 1 → ℝ, (∀ j, 0 < s j) →
          denefIntegral0 L (fun _ : Fin 1 => (1 : MvPolynomial (Fin k) ℤ)) s =
            ∑ i, denefTermL L (V i) (ℓ i) (R i) Fin.elim0 s

theorem rem47OneData : Rem47OneData := by
  intro k
  let V : (i : Fin 1) → LRVpt.Formula ((Fin 0 ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin 0)) := fun _ => ⊤
  let τ : DenefTerm 1 := ⟨(k : ℤ) - 1, 0, 1, ![1], ![0]⟩
  refine ⟨0, 1, fun _ => 0, V, fun _ => 1, fun _ => [τ], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact BoundedFormula.IsQF.top
  · intro K _ ϖ _ _ b _
    refine ⟨fun u _ _ => ⟨?_, fun j => j.elim0⟩, fun _ _ _ _ _ _ j => j.elim0⟩
    exact (Formula.realize_top (M := SpecializingHK.PaperI.Section2.Pointed K ϖ)
      (v := SpecializingHK.PaperI.Section2.Pointed.mk ϖ ∘ b)).mpr trivial
  · exact ⟨0, τ, List.mem_singleton_self τ, Nat.one_pos⟩
  · intro _ τ' hτ' ν
    rcases List.mem_singleton.mp hτ' with rfl
    simp [τ]
  · ext x
    simp [denefPoles, τ]
  · intro L _ _
    refine ⟨fun _ => ⟨fun _ _ j => j.elim0, fun _ _ _ _ j => j.elim0⟩, ?_⟩
    intro s _
    rw [(rem47One L k).1 s, Fin.sum_univ_one]
    have hfib : fibreRVL (V 0) L Fin.elim0 = {Fin.elim0} := by
      ext u
      simp only [fibreRVL, Set.mem_ofPred_eq, Set.mem_singleton_iff, PointedLocalField.HoldsAt₂, V]
      refine ⟨fun _ => funext fun j => j.elim0, fun _ => ?_⟩
      exact (Formula.realize_top (M := SpecializingHK.PaperI.Section2.Pointed L.K L.pt)
        (v := SpecializingHK.PaperI.Section2.Pointed.mk L.pt ∘ _)).mpr trivial
    have hq1 : (1 : ℝ) < (L.q : ℝ) := by exact_mod_cast one_lt_q L.carrier
    have hq0 : (L.q : ℝ) ≠ 0 := by linarith
    have hqsub : (0 : ℝ) < (L.q : ℝ) - 1 := by linarith
    have heval : ((L.q : ℝ) - 1) * denefEval [τ] (L.q : ℝ) (qPowNeg L s) = (L.q : ℝ) ^ k := by
      have hterm : denefEval [τ] (L.q : ℝ) (qPowNeg L s) =
          (L.q : ℝ) ^ ((k : ℤ) - 1) * (1 - (L.q : ℝ)⁻¹)⁻¹ := by
        simp [denefEval, DenefTerm.eval, monoT, τ]
      rw [hterm, zpow_sub₀ hq0, zpow_natCast, zpow_one]
      have hden : (1 : ℝ) - (L.q : ℝ)⁻¹ ≠ 0 := by
        have : (L.q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
        linarith
      field_simp [hq0, hden]
    have hsub : ((L.q : ℝ≥0∞) - 1) = ENNReal.ofReal ((L.q : ℝ) - 1) := by
      rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [denefTermL, hfib, Set.encard_singleton, ENat.toENNReal_one, one_mul, pow_one, hsub,
      ← ENNReal.ofReal_mul hqsub.le, heval, ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_natCast]

end SpecializingHK.PaperII.Section4
