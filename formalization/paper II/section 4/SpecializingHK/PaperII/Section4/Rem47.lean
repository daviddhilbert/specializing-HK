import SpecializingHK.PaperII.Section4.Statements

/-!
# Paper II, Remark 4.7 (3)

Deduction of Remark 4.7 (3) (`Rem47Poles`) from Corollary 4.6 (`Cor46`): for `l = 1`, taking the
data `(N, V_i, ℓ_i, R_i)` given by Corollary 4.6, the set `⋃ i, denefPoles (R i)` of candidate
poles `-a_ν / β_ν` with `β_ν > 0` is finite and independent of `L`. For every `L ∈ 𝔏` with
`p_L > N` and uniformizer `ϖ_L`, the integral `denefIntegral0 L F (fun _ => s)` extends to a
meromorphic function `Z` on `ℂ` defined via complex exponentials `exp((a - s β) log q_L)`, which
agrees with the integral on `s > 0` and is analytic at every `s ∈ ℂ` whose real part does not lie
in `⋃ i, denefPoles (R i)`.
-/

set_option autoImplicit false

noncomputable section

open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer

namespace SpecializingHK.PaperII.Section4

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

/-! ## Finiteness of the set of candidate poles -/

private theorem finite_denefPoles (R : List (DenefTerm 1)) : (denefPoles R).Finite := by
  induction R with
  | nil =>
    have hnil : denefPoles [] = ∅ := by
      ext x
      simp [denefPoles]
    rw [hnil]
    exact Set.finite_empty
  | cons τ R ih =>
    have hsub : denefPoles (τ :: R) ⊆
        Set.range (fun ν : Fin τ.d => -((τ.a ν : ℕ) : ℝ) / (τ.β ν 0 : ℝ)) ∪ denefPoles R := by
      rintro x ⟨τ', hτ', ν, hβ, rfl⟩
      rcases List.mem_cons.mp hτ' with rfl | hmem
      · exact Or.inl ⟨ν, rfl⟩
      · exact Or.inr ⟨τ', hmem, ν, hβ, rfl⟩
    exact ((Set.finite_range _).union ih).subset hsub

/-! ## Complex meromorphic extension of a `DenefTerm 1` -/

/-- The denominator factor `1 - q^{-a - s β}` as a function of `s ∈ ℂ`. -/
private def denefFactorC (q : ℝ) (a : ℕ+) (β : ℕ) (s : ℂ) : ℂ :=
  1 - Complex.exp ((-((a : ℕ) : ℂ) - s * (β : ℂ)) * (Real.log q : ℂ))

/-- The complex extension `q^{a₀ - s β₀} ∏_ν (1 - q^{-a_ν - s β_ν})⁻¹` of a `DenefTerm 1`. -/
private def denefTermC (q : ℝ) (τ : DenefTerm 1) (s : ℂ) : ℂ :=
  Complex.exp (((τ.a0 : ℂ) - s * (τ.β0 0 : ℂ)) * (Real.log q : ℂ)) *
    ∏ ν : Fin τ.d, (denefFactorC q (τ.a ν) (τ.β ν 0) s)⁻¹

/-- The complex extension of `denefEval R` for `l = 1`. -/
private def denefEvalC (q : ℝ) (R : List (DenefTerm 1)) (s : ℂ) : ℂ :=
  (R.map fun τ => denefTermC q τ s).sum

private lemma analyticAt_denefHead (q : ℝ) (a0 : ℤ) (β0 : ℕ) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => Complex.exp (((a0 : ℂ) - z * (β0 : ℂ)) * (Real.log q : ℂ))) s :=
  (((analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).mul analyticAt_const)).cexp

private lemma analyticAt_denefFactorC (q : ℝ) (a : ℕ+) (β : ℕ) (s : ℂ) :
    AnalyticAt ℂ (denefFactorC q a β) s := by
  unfold denefFactorC
  exact analyticAt_const.sub
    (((analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).mul analyticAt_const).cexp)

private lemma denefFactorC_ne_zero {q : ℝ} (hq : 1 < q) (a : ℕ+) (β : ℕ) {s : ℂ}
    (hs : 0 < β → s.re ≠ -((a : ℕ) : ℝ) / (β : ℝ)) :
    denefFactorC q a β s ≠ 0 := by
  intro hzero
  unfold denefFactorC at hzero
  have hexp : Complex.exp ((-((a : ℕ) : ℂ) - s * (β : ℂ)) * (Real.log q : ℂ)) = 1 :=
    (sub_eq_zero.mp hzero).symm
  have hnorm : ‖Complex.exp ((-((a : ℕ) : ℂ) - s * (β : ℂ)) * (Real.log q : ℂ))‖ = 1 := by
    rw [hexp, norm_one]
  rw [Complex.norm_exp] at hnorm
  have hre : ((-((a : ℕ) : ℂ) - s * (β : ℂ)) * (Real.log q : ℂ)).re = 0 :=
    Real.exp_injective (by simpa [Real.exp_zero] using hnorm)
  have hre' : (-((a : ℕ) : ℝ) - s.re * (β : ℝ)) * Real.log q = 0 := by
    simpa [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im] using hre
  have hlog_ne : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have hlin : -((a : ℕ) : ℝ) - s.re * (β : ℝ) = 0 :=
    (mul_eq_zero.mp hre').resolve_right hlog_ne
  rcases Nat.eq_zero_or_pos β with rfl | hβ
  · simp only [Nat.cast_zero, mul_zero, sub_zero, neg_eq_zero, Nat.cast_eq_zero] at hlin
    exact a.ne_zero hlin
  · have hβ_ne : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hβ.ne'
    have hsre : s.re = -((a : ℕ) : ℝ) / (β : ℝ) := by
      rw [eq_div_iff hβ_ne]
      linarith
    exact hs hβ hsre

private lemma meromorphicOn_denefTermC (q : ℝ) (τ : DenefTerm 1) :
    MeromorphicOn (denefTermC q τ) Set.univ := by
  intro s _
  unfold denefTermC
  refine (analyticAt_denefHead q τ.a0 (τ.β0 0) s).meromorphicAt.fun_mul ?_
  refine MeromorphicAt.fun_prod fun ν _ => ?_
  exact (analyticAt_denefFactorC q (τ.a ν) (τ.β ν 0) s).meromorphicAt.fun_inv

private lemma meromorphicOn_denefEvalC (q : ℝ) (R : List (DenefTerm 1)) :
    MeromorphicOn (denefEvalC q R) Set.univ := by
  induction R with
  | nil =>
    have hfun : denefEvalC q [] = fun _ => 0 := by
      ext s
      simp [denefEvalC]
    rw [hfun]
    exact MeromorphicOn.const (0 : ℂ)
  | cons τ R ih =>
    have hfun : denefEvalC q (τ :: R) = fun s => denefTermC q τ s + denefEvalC q R s := by
      ext s
      simp [denefEvalC]
    rw [hfun]
    exact (meromorphicOn_denefTermC q τ).fun_add ih

private lemma analyticAt_denefTermC {q : ℝ} (hq : 1 < q) (τ : DenefTerm 1) {s : ℂ}
    (hs : ∀ ν : Fin τ.d, 0 < τ.β ν 0 → s.re ≠ -((τ.a ν : ℕ) : ℝ) / (τ.β ν 0 : ℝ)) :
    AnalyticAt ℂ (denefTermC q τ) s := by
  unfold denefTermC
  refine (analyticAt_denefHead q τ.a0 (τ.β0 0) s).mul ?_
  refine Finset.analyticAt_fun_prod _ fun ν _ => ?_
  exact (analyticAt_denefFactorC q (τ.a ν) (τ.β ν 0) s).inv
    (denefFactorC_ne_zero hq (τ.a ν) (τ.β ν 0) (hs ν))

private lemma analyticAt_denefEvalC {q : ℝ} (hq : 1 < q) (R : List (DenefTerm 1)) {s : ℂ}
    (hs : s.re ∉ denefPoles R) :
    AnalyticAt ℂ (denefEvalC q R) s := by
  induction R with
  | nil =>
    have hfun : denefEvalC q [] = fun _ => 0 := by
      ext z
      simp [denefEvalC]
    rw [hfun]
    exact analyticAt_const
  | cons τ R ih =>
    have hfun : denefEvalC q (τ :: R) = fun z => denefTermC q τ z + denefEvalC q R z := by
      ext z
      simp [denefEvalC]
    rw [hfun]
    refine (analyticAt_denefTermC hq τ ?_).add (ih ?_)
    · intro ν hβ heq
      exact hs ⟨τ, List.mem_cons_self, ν, hβ, heq⟩
    · intro hmem
      rcases hmem with ⟨τ', hτ', ν, hβ, heq⟩
      exact hs ⟨τ', List.mem_cons_of_mem τ hτ', ν, hβ, heq⟩

/-! ## Evaluation at real arguments and nonnegativity -/

private lemma q_zpow_mul_monoT_eq_exp (L : PointedLocalField) (m : ℤ) (β : Fin 1 → ℕ) (s : ℝ) :
    (L.q : ℝ) ^ m * monoT (qPowNeg L (fun _ => s)) β =
      Real.exp (((m : ℝ) - s * (β 0 : ℝ)) * Real.log (L.q : ℝ)) := by
  have hq0 : (0 : ℝ) < (L.q : ℝ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  have hmono : monoT (qPowNeg L (fun _ => s)) β = ((L.q : ℝ) ^ (-s)) ^ (β 0) := by
    simp [monoT, qPowNeg]
  rw [hmono, ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le,
    Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hq0, ← Real.exp_add]
  congr 1
  ring

private lemma denefTermC_ofReal (L : PointedLocalField) (τ : DenefTerm 1) (s : ℝ) :
    denefTermC (L.q : ℝ) τ (s : ℂ) = ((τ.eval (L.q : ℝ) (qPowNeg L (fun _ => s)) : ℝ) : ℂ) := by
  unfold denefTermC denefFactorC DenefTerm.eval
  have hhead : Complex.exp (((τ.a0 : ℂ) - (s : ℂ) * (τ.β0 0 : ℂ)) * (Real.log (L.q : ℝ) : ℂ)) =
      (((L.q : ℝ) ^ τ.a0 * monoT (qPowNeg L (fun _ => s)) τ.β0 : ℝ) : ℂ) := by
    rw [q_zpow_mul_monoT_eq_exp L τ.a0 τ.β0 s, Complex.ofReal_exp]
    congr 1
    push_cast
    rfl
  have hfac (ν : Fin τ.d) :
      1 - Complex.exp ((-((τ.a ν : ℕ) : ℂ) - (s : ℂ) * (τ.β ν 0 : ℂ)) * (Real.log (L.q : ℝ) : ℂ)) =
      ((1 - (L.q : ℝ) ^ (-((τ.a ν : ℕ) : ℤ)) * monoT (qPowNeg L (fun _ => s)) (τ.β ν) : ℝ) : ℂ) := by
    rw [q_zpow_mul_monoT_eq_exp L (-((τ.a ν : ℕ) : ℤ)) (τ.β ν) s]
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
    congr 2
    push_cast
    rfl
  rw [hhead]
  simp_rw [hfac, ← Complex.ofReal_inv]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul]

private lemma denefEvalC_ofReal (L : PointedLocalField) (R : List (DenefTerm 1)) (s : ℝ) :
    denefEvalC (L.q : ℝ) R (s : ℂ) = ((denefEval R (L.q : ℝ) (qPowNeg L (fun _ => s)) : ℝ) : ℂ) := by
  induction R with
  | nil => simp [denefEvalC, denefEval]
  | cons τ R ih =>
    simp only [denefEvalC, denefEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [denefTermC_ofReal, ih, Complex.ofReal_add]

private lemma denefTerm_eval_nonneg (L : PointedLocalField) (τ : DenefTerm 1) {s : ℝ}
    (hs : 0 ≤ s) :
    0 ≤ τ.eval (L.q : ℝ) (qPowNeg L (fun _ => s)) := by
  have hq1 : (1 : ℝ) < (L.q : ℝ) := Nat.one_lt_cast.mpr (one_lt_q L.carrier)
  have hlog : 0 < Real.log (L.q : ℝ) := Real.log_pos hq1
  unfold DenefTerm.eval
  refine mul_nonneg ?_ (Finset.prod_nonneg fun ν _ => ?_)
  · rw [q_zpow_mul_monoT_eq_exp L τ.a0 τ.β0 s]
    exact (Real.exp_pos _).le
  · rw [q_zpow_mul_monoT_eq_exp L (-((τ.a ν : ℕ) : ℤ)) (τ.β ν) s]
    refine inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_lt_one_iff.mpr ?_).le)
    have ha1 : (1 : ℝ) ≤ (τ.a ν : ℕ) := by exact_mod_cast (τ.a ν).pos
    have hsβ : 0 ≤ s * (τ.β ν 0 : ℝ) := mul_nonneg hs (Nat.cast_nonneg _)
    have hneg : (((-((τ.a ν : ℕ) : ℤ) : ℤ) : ℝ) - s * (τ.β ν 0 : ℝ)) < 0 := by
      push_cast
      linarith
    exact mul_neg_of_neg_of_pos hneg hlog

private lemma denefEval_nonneg (L : PointedLocalField) (R : List (DenefTerm 1)) {s : ℝ}
    (hs : 0 ≤ s) :
    0 ≤ denefEval R (L.q : ℝ) (qPowNeg L (fun _ => s)) := by
  induction R with
  | nil => simp [denefEval]
  | cons τ R ih =>
    simp only [denefEval, List.map_cons, List.sum_cons]
    exact add_nonneg (denefTerm_eval_nonneg L τ hs) ih

/-! ## Remark 4.7 (3) -/

/-- **Remark 4.7 (3)** deduced from Corollary 4.6 (`Cor46`). -/
theorem rem47Poles_of (h : Cor46) : Rem47Poles := by
  intro k F hF
  obtain ⟨N, r, m, V, ℓ, R, hQF, hVC, hL⟩ := h F hF
  refine ⟨N, r, m, V, ℓ, R, Set.finite_iUnion fun i => finite_denefPoles (R i), hQF, hVC, ?_⟩
  intro L hp hϖ
  obtain ⟨hVL, heq, P, Q, hrat⟩ := hL L hp hϖ
  refine ⟨hVL, heq, ?_⟩
  let coeff : Fin r → ℝ := fun i =>
    ((fibreRVL (V i) L Fin.elim0).encard : ℝ≥0∞).toReal * ((L.q : ℝ) - 1) ^ (ℓ i)
  refine ⟨fun s => ∑ i : Fin r, (coeff i : ℂ) * denefEvalC (L.q : ℝ) (R i) s, ?_, ?_, ?_⟩
  · refine MeromorphicOn.fun_sum fun i _ => ?_
    exact (MeromorphicOn.const (coeff i : ℂ)).fun_mul (meromorphicOn_denefEvalC (L.q : ℝ) (R i))
  · intro s hs
    have hs1 : ∀ j : Fin 1, 0 < (fun _ : Fin 1 => s) j := fun _ => hs
    have hne_top : denefIntegral0 L F (fun _ => s) ≠ ⊤ := (hrat (fun _ => s) hs1).2.1
    rw [heq (fun _ => s) hs1] at hne_top ⊢
    have hterm_ne_top :
        ∀ i ∈ (Finset.univ : Finset (Fin r)),
          denefTermL L (V i) (ℓ i) (R i) Fin.elim0 (fun _ => s) ≠ ⊤ :=
      fun i hi => (ENNReal.sum_lt_top.mp hne_top.lt_top i hi).ne
    rw [ENNReal.toReal_sum hterm_ne_top, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hq1 : (1 : ℝ≥0∞) ≤ (L.q : ℝ≥0∞) := by
      exact_mod_cast (one_lt_q L.carrier).le
    have hsub : ((L.q : ℝ≥0∞) - 1).toReal = (L.q : ℝ) - 1 := by
      rw [ENNReal.toReal_sub_of_le hq1 (ENNReal.natCast_ne_top L.q),
        ENNReal.toReal_natCast, ENNReal.toReal_one]
    rw [denefTermL, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, hsub,
      ENNReal.toReal_ofReal (denefEval_nonneg L (R i) hs.le), denefEvalC_ofReal L (R i) s]
    simp [coeff]
  · intro s hs
    have hq1 : (1 : ℝ) < (L.q : ℝ) := Nat.one_lt_cast.mpr (one_lt_q L.carrier)
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    refine analyticAt_const.mul (analyticAt_denefEvalC hq1 (R i) ?_)
    exact fun hi => hs (Set.mem_iUnion.mpr ⟨i, hi⟩)

end SpecializingHK.PaperII.Section4
