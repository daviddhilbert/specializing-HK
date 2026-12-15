import SpecializingHK.PaperIII.Section3.Uniform

/-! Local integration in the fibre variables of codes with VF parameters. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4
open private codeDensity measurable_codeDensity volL_eq_tsum_lintegral form_valueL_relabel
  countableRV measurable_lintegral_append lintegral_append from SpecializingHK.PaperIII.Section3.FnAuxIntegral

private theorem paramFibre_assignL {p n k : ℕ} (c : VFCode p 0 (n + k)) (L : PointedLocalField)
    (b : Fin p → L.carrier) (a : Fin n → L.carrier) (u : Fin k → L.carrier) (t : Fin c.m → L.RV) :
    (paramFibreCode c).assignL L (Fin.append b a) Fin.elim0 u t ∘ paramFibreVars p n k c.m =
      c.assignL L b Fin.elim0 (Fin.append a u) t := by
  funext i
  rcases i with (i | i) | (i | i)
  · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_left]
  · exact i.elim0
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_right,
        Fin.append_left]
    · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_right]
  · rfl

private theorem paramFibre_density {p n k : ℕ} (c : VFCode p 0 (n + k)) (L : PointedLocalField)
    (b : Fin p → L.carrier) (a : Fin n → L.carrier) (u : Fin k → L.carrier) (t : Fin c.m → L.RV) :
    codeDensity (paramFibreCode c) L (Fin.append b a) Fin.elim0 t u =
      codeDensity c L b Fin.elim0 t (Fin.append a u) := by
  have hmem : u ∈ (paramFibreCode c).fibreL L (Fin.append b a) Fin.elim0 t ↔
      Fin.append a u ∈ c.fibreL L b Fin.elim0 t := by
    change Holds L.pt (c.dom.relabel _) _ ↔ Holds L.pt c.dom _
    rw [show Holds L.pt (c.dom.relabel (paramFibreVars p n k c.m))
      ((paramFibreCode c).assignL L (Fin.append b a) Fin.elim0 u t) ↔
      Holds L.pt c.dom ((paramFibreCode c).assignL L (Fin.append b a) Fin.elim0 u t ∘
        paramFibreVars p n k c.m) from Formula.realize_relabel (M := Pointed L.K L.pt),
      paramFibre_assignL]
  have hform : (paramFibreCode c).formL L (Fin.append b a) Fin.elim0 u t =
      c.formL L b Fin.elim0 (Fin.append a u) t := by
    change (c.form.relabel _).valueL L _ = c.form.valueL L _
    rw [form_valueL_relabel, paramFibre_assignL]
  by_cases h : u ∈ (paramFibreCode c).fibreL L (Fin.append b a) Fin.elim0 t
  · rw [codeDensity, codeDensity, Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mp h), hform]
  · rw [codeDensity, codeDensity, Set.indicator_of_notMem h,
      Set.indicator_of_notMem (fun h' => h (hmem.mpr h'))]

private theorem paramFibre_volL_eq_tsum_lintegral {p n k : ℕ} (c : VFCode p 0 (n + k))
    (hc : c.IsQF) (L : PointedLocalField) (b : Fin p → L.carrier) (a : Fin n → L.carrier) :
    (paramFibreCode c).volL L (Fin.append b a) Fin.elim0 =
      ∑' t, ∫⁻ u, codeDensity c L b Fin.elim0 t (Fin.append a u) ∂haarPi L.carrier k := by
  have hqf : (paramFibreCode c).IsQF :=
    ⟨isQF_relabel hc.1 _, fun j => isQF_relabel (hc.2 j) _⟩
  rw [volL_eq_tsum_lintegral _ hqf]
  simp only [paramFibre_density]
  rfl

/-- The fibre volumes of a quantifier-free code are measurable after fixing the parameter tuple. -/
theorem measurable_paramFibre_volL {p n k : ℕ} (c : VFCode p 0 (n + k)) (hc : c.IsQF)
    (L : PointedLocalField) (b : Fin p → L.carrier) :
    Measurable (fun a : Fin n → L.carrier => (paramFibreCode c).volL L (Fin.append b a) Fin.elim0) := by
  let : Countable L.RV := countableRV L
  simp only [paramFibre_volL_eq_tsum_lintegral c hc]
  exact Measurable.tsum fun t => measurable_lintegral_append L (measurable_codeDensity c hc L b _ t)

/-- Tonelli's theorem for a quantifier-free code specialized at a fixed parameter tuple. -/
theorem param_volL_eq_lintegral_fibre {p n k : ℕ} (c : VFCode p 0 (n + k)) (hc : c.IsQF)
    (L : PointedLocalField) (b : Fin p → L.carrier) :
    c.volL L b Fin.elim0 =
      ∫⁻ a, (paramFibreCode c).volL L (Fin.append b a) Fin.elim0 ∂haarPi L.carrier n := by
  rw [volL_eq_tsum_lintegral _ hc]
  let : Countable L.RV := countableRV L
  simp only [paramFibre_volL_eq_tsum_lintegral c hc]
  rw [lintegral_tsum (fun t =>
    (measurable_lintegral_append L (measurable_codeDensity c hc L b _ t)).aemeasurable)]
  exact tsum_congr fun t => lintegral_append L (measurable_codeDensity c hc L b _ t)

/-- Reindex the point coordinates of a code along an equality of dimensions. -/
def reindexParamCode {p j k : ℕ} (h : j = k) (c : VFCode p 0 j) : VFCode p 0 k where
  m := c.m
  dom := h ▸ c.dom
  form := h ▸ c.form

theorem reindexParamCode_isQF {p j k : ℕ} (h : j = k) (c : VFCode p 0 j) (hc : c.IsQF) :
    (reindexParamCode h c).IsQF := by
  cases h
  exact hc

theorem reindexParamCode_realizes {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M} {ϖ : M}
    {p j k : ℕ} (h : j = k) (X : DiamondCategory.VFObject (S.base : Set M) j)
    (c : VFCode p 0 j) (b : Fin p → VF M)
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ (vfAssign b)
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    (reindexParamCode h c).RealizesIn hc S.toGammaGroundContext.base ϖ (vfAssign b)
      (Corollary727.forgetMVF S.toGammaGroundContext hc (h ▸ X)) := by
  cases h
  exact hcX

theorem reindexParamCode_realizes_pint {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M} {ϖ : M}
    {p n m k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) ((n + m) + k))
    (c : VFCode p 0 ((n + m) + k)) (b : Fin p → VF M)
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ (vfAssign b)
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    (reindexParamCode (Nat.add_assoc n m k) c).RealizesIn hc S.toGammaGroundContext.base ϖ (vfAssign b)
      (Corollary727.forgetMVF S.toGammaGroundContext hc
        (Bounded.permObj (finCongr (Nat.add_assoc n m k)) X)) := by
  rw [Bounded.permObj_finCongr]
  exact reindexParamCode_realizes (Nat.add_assoc n m k) X c b hcX

private theorem codeDensity_reindex {p j k : ℕ} (h : j = k) (c : VFCode p 0 j)
    (L : PointedLocalField) (b : Fin p → L.carrier) (v : Fin k → L.carrier) (t : Fin c.m → L.RV) :
    codeDensity (reindexParamCode h c) L b Fin.elim0 t v =
      codeDensity c L b Fin.elim0 t (v ∘ finCongr h) := by
  cases h
  rfl

theorem volL_reindex_paramPint {p n m k : ℕ} (c : VFCode p 0 ((n + m) + k))
    (hc : c.IsQF) (L : PointedLocalField) (b : Fin p → L.carrier) (a : Fin n → L.carrier) :
    (paramFibreCode (reindexParamCode (Nat.add_assoc n m k) c)).volL L (Fin.append b a) Fin.elim0 =
      ∫⁻ y, (paramFibreCode c).volL L (Fin.append b (Fin.append a y)) Fin.elim0 ∂haarPi L.carrier m := by
  let c' := reindexParamCode (Nat.add_assoc n m k) c
  have hc' : c'.IsQF := reindexParamCode_isQF _ c hc
  rw [paramFibre_volL_eq_tsum_lintegral _ hc']
  simp only [paramFibre_volL_eq_tsum_lintegral c hc]
  let : Countable L.RV := countableRV L
  have hm (t : Fin c.m → L.RV) : Measurable (fun y : Fin m → L.carrier =>
      ∫⁻ u, codeDensity c L b Fin.elim0 t (Fin.append (Fin.append a y) u) ∂haarPi L.carrier k) :=
    (measurable_lintegral_append L (measurable_codeDensity c hc L b Fin.elim0 t)).comp (FnIntegral.measurable_append_left L a m)
  rw [lintegral_tsum (fun t => (hm t).aemeasurable)]
  change (∑' (t : Fin c.m → L.RV), _) = _
  apply tsum_congr
  intro t
  have hd : Measurable (fun v : Fin (m + k) → L.carrier =>
      codeDensity c' L b Fin.elim0 t (Fin.append a v)) :=
    (measurable_codeDensity c' hc' L b Fin.elim0 t).comp (FnIntegral.measurable_append_left L a (m + k))
  rw [lintegral_append L hd]
  dsimp only [c']
  simp only [codeDensity_reindex, Fin.append_assoc]
  rfl

/-- Partial integration computes the normalized volume of the reindexed code. -/
theorem integral_paramFibre_pint {p n m k : ℕ} (c : VFCode p 0 ((n + m) + k))
    (hc : c.IsQF) (L : PointedLocalField) (b : Fin p → L.carrier) (a : Fin n → L.carrier)
    (hfib : ∀ y : Fin m → L.carrier,
      (paramFibreCode c).volL L (Fin.append b (Fin.append a y)) Fin.elim0 < ⊤)
    (hpint : (paramFibreCode (reindexParamCode (Nat.add_assoc n m k) c)).volL L
      (Fin.append b a) Fin.elim0 < ⊤) :
    Integrable (fun y => qInvSqrt L.carrier ^ k *
      ((paramFibreCode c).volL L (Fin.append b (Fin.append a y)) Fin.elim0).toReal)
      (dxMeasure L.carrier m) ∧
    (∫ y, qInvSqrt L.carrier ^ k *
      ((paramFibreCode c).volL L (Fin.append b (Fin.append a y)) Fin.elim0).toReal
      ∂dxMeasure L.carrier m) =
      qInvSqrt L.carrier ^ (m + k) *
        ((paramFibreCode (reindexParamCode (Nat.add_assoc n m k) c)).volL L
          (Fin.append b a) Fin.elim0).toReal := by
  have hvol := volL_reindex_paramPint c hc L b a
  have hg := (measurable_paramFibre_volL c hc L b).comp (FnIntegral.measurable_append_left L a m)
  obtain ⟨hi, hv⟩ := FnIntegral.integrate_fibreVolume (k := k) L _ hg hfib (hvol ▸ hpint)
  exact ⟨hi, hv.trans (congrArg (fun v : ℝ≥0∞ => qInvSqrt L.carrier ^ (m + k) * v.toReal) hvol.symm)⟩

/-- Partial integration commutes with finite linear combinations of coded volumes. -/
theorem integral_paramFibre_signedPint {p n m r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (c : (j : Fin r) → VFCode p 0 ((n + m) + k j)) (hc : ∀ j, (c j).IsQF)
    (L : PointedLocalField) (b : Fin p → L.carrier) (a : Fin n → L.carrier)
    (hfib : ∀ (j : Fin r) (y : Fin m → L.carrier),
      (paramFibreCode (c j)).volL L (Fin.append b (Fin.append a y)) Fin.elim0 < ⊤)
    (hpint : ∀ j, (paramFibreCode (reindexParamCode (Nat.add_assoc n m (k j)) (c j))).volL L
      (Fin.append b a) Fin.elim0 < ⊤) :
    (∫ y, ∑ j, (ε j : ℝ) * qInvSqrt L.carrier ^ (k j) *
      ((paramFibreCode (c j)).volL L (Fin.append b (Fin.append a y)) Fin.elim0).toReal
      ∂dxMeasure L.carrier m) =
      ∑ j, (ε j : ℝ) * qInvSqrt L.carrier ^ (m + k j) *
        ((paramFibreCode (reindexParamCode (Nat.add_assoc n m (k j)) (c j))).volL L
          (Fin.append b a) Fin.elim0).toReal := by
  have hj (j : Fin r) := integral_paramFibre_pint (c j) (hc j) L b a (hfib j) (hpint j)
  simp only [mul_assoc]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl (fun j _ => by rw [integral_const_mul, (hj j).2])
  · exact fun j _ => (hj j).1.const_mul _

/-- Reading the last coordinates as fibre variables commutes with taking a signed representative. -/
theorem pint_signedRep {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Set M}
    {n m r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (j : Fin r) → DiamondCategory.VFObject S ((n + m) + k j)) :
    Bounded.Rep.pint (n := n) (m := m) (signedRep k ε X) =
      signedRep (fun j => m + k j) ε
        (fun j => Bounded.permObj (finCongr (Nat.add_assoc n m (k j))) (X j)) := by
  unfold Bounded.Rep.pint signedRep
  simp only [List.map_filterMap]
  congr 1
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j
    split <;> rfl
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j
    split <;> rfl

end SpecializingHK.PaperIII.Section3
