import SpecializingHK.PaperIII.Section3.Bridge

/-!
# Local integration of coded fibres

Tonelli's theorem for the product Haar measure gives the total and partial volumes of coded
fibres. Finite fibre volumes let these identities pass to real integrals with the normalization
`dxMeasure`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal Matrix
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF vfValue)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2

namespace SpecializingHK.PaperIII.Section3.FnIntegral

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

private def haarAppendFn (L : PointedLocalField) (n m : ℕ) :
    ((Fin n → L.carrier) × (Fin m → L.carrier)) ≃ᵐ (Fin (n + m) → L.carrier) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => L.carrier)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m) => L.carrier) finSumFinEquiv)

private theorem haarAppendFn_apply (L : PointedLocalField) (n m : ℕ)
    (z : (Fin n → L.carrier) × (Fin m → L.carrier)) :
    haarAppendFn L n m z = Fin.append z.1 z.2 := by
  funext i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)).surjective i
  change MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m) => L.carrier) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => L.carrier)).symm z)
    (finSumFinEquiv j) = Fin.append z.1 z.2 (finSumFinEquiv j)
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases j with
  | inl i => exact (Fin.append_left z.1 z.2 i).symm
  | inr i => exact (Fin.append_right z.1 z.2 i).symm

private theorem measurePreserving_haarAppendFn (L : PointedLocalField) (n m : ℕ) :
    MeasurePreserving (haarAppendFn L n m)
      ((haarPi L.carrier n).prod (haarPi L.carrier m)) (haarPi L.carrier (n + m)) := by
  exact (measurePreserving_piCongrLeft (fun _ : Fin (n + m) => haar L.carrier)
    (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m))).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin m => haar L.carrier))

private theorem measurable_lintegral_append (L : PointedLocalField) {n m : ℕ}
    {f : (Fin (n + m) → L.carrier) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun a : Fin n → L.carrier => ∫⁻ y, f (Fin.append a y) ∂haarPi L.carrier m) := by
  simpa only [Function.comp_def, haarAppendFn_apply] using
    (hf.comp (haarAppendFn L n m).measurable).lintegral_prod_right' (ν := haarPi L.carrier m)

theorem measurable_append_left (L : PointedLocalField) {n : ℕ}
    (a : Fin n → L.carrier) (m : ℕ) :
    Measurable (fun y : Fin m → L.carrier => Fin.append a y) := by
  simpa only [Function.comp_def, haarAppendFn_apply, id_eq] using
    (haarAppendFn L n m).measurable.comp (measurable_const.prodMk measurable_id)

private theorem lintegral_append (L : PointedLocalField) {n m : ℕ}
    {f : (Fin (n + m) → L.carrier) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂haarPi L.carrier (n + m)) =
      ∫⁻ a, ∫⁻ y, f (Fin.append a y) ∂haarPi L.carrier m ∂haarPi L.carrier n := by
  rw [← (measurePreserving_haarAppendFn L n m).lintegral_comp_emb
    (haarAppendFn L n m).measurableEmbedding]
  simpa only [Function.comp_def, haarAppendFn_apply] using
    lintegral_prod (f ∘ haarAppendFn L n m) (hf.comp (haarAppendFn L n m).measurable).aemeasurable

private def codeDensity {p q k : ℕ} (c : VFCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (r : Fin q → L.RV) (t : Fin c.m → L.RV) :
    (Fin k → L.carrier) → ℝ≥0∞ :=
  (c.fibreL L b r t).indicator (fun z => qpowQ L.carrier (c.formL L b r z t))

private theorem measurable_codeDensity {p q k : ℕ} (c : VFCode p q k) (hc : c.IsQF)
    (L : PointedLocalField) (b : Fin p → L.carrier) (r : Fin q → L.RV) (t : Fin c.m → L.RV) :
    Measurable (codeDensity c L b r t) :=
  (measurable_qpow_formL c hc L b r t).indicator (borel L c.dom hc.1 b r t)

private theorem volL_eq_tsum_lintegral {p q k : ℕ} (c : VFCode p q k) (hc : c.IsQF)
    (L : PointedLocalField) (b : Fin p → L.carrier) (r : Fin q → L.RV) :
    c.volL L b r = ∑' t, ∫⁻ z, codeDensity c L b r t z ∂haarPi L.carrier k := by
  apply tsum_congr
  intro t
  exact (lintegral_indicator (borel L c.dom hc.1 b r t) _).symm

private theorem form_valueL_relabel {α β : Type} (ω : FormCode α) (g : α → β)
    (L : PointedLocalField) (a : β → L.K) :
    (ω.relabel g).valueL L a = ω.valueL L (a ∘ g) := by
  apply Finset.sum_congr rfl
  intro j _
  have h : ((ω.pres j).relabel g).HoldsL L a = (ω.pres j).HoldsL L (a ∘ g) := by
    funext t
    apply propext
    rw [PresCode.HoldsL, PresCode.relabel, PresCode.HoldsL]
    apply (Formula.realize_relabel (M := Pointed L.K L.pt)).trans
    have he : (Sum.elim a (fun _ : Fin 1 => L.rvPt t)) ∘ Sum.map g id =
        Sum.elim (a ∘ g) (fun _ : Fin 1 => L.rvPt t) := by
      funext x
      cases x <;> rfl
    rw [he]
    rfl
  change ((ω.pres j).relabel g).valueL L a = _
  rw [PresCode.valueL, PresCode.valueL, h]
  rfl

private theorem fibre_assignL {n k : ℕ} (c : VFCode 0 0 (n + k)) (L : PointedLocalField)
    (a : Fin n → L.carrier) (u : Fin k → L.carrier) (t : Fin c.m → L.RV) :
    (fibreCode c).assignL L a Fin.elim0 u t ∘ fibreVars n k c.m =
      c.assignL L Fin.elim0 Fin.elim0 (Fin.append a u) t := by
  funext i
  rcases i with (i | i) | (i | i)
  · exact i.elim0
  · exact i.elim0
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [fibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_left]
    · simp [fibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_right]
  · rfl

private theorem fibre_density {n k : ℕ} (c : VFCode 0 0 (n + k)) (L : PointedLocalField)
    (a : Fin n → L.carrier) (u : Fin k → L.carrier) (t : Fin c.m → L.RV) :
    codeDensity (fibreCode c) L a Fin.elim0 t u =
      codeDensity c L Fin.elim0 Fin.elim0 t (Fin.append a u) := by
  have hmem : u ∈ (fibreCode c).fibreL L a Fin.elim0 t ↔
      Fin.append a u ∈ c.fibreL L Fin.elim0 Fin.elim0 t := by
    change Holds L.pt (c.dom.relabel _) _ ↔ Holds L.pt c.dom _
    rw [show Holds L.pt (c.dom.relabel (fibreVars n k c.m))
      ((fibreCode c).assignL L a Fin.elim0 u t) ↔
      Holds L.pt c.dom ((fibreCode c).assignL L a Fin.elim0 u t ∘ fibreVars n k c.m)
      from Formula.realize_relabel (M := Pointed L.K L.pt), fibre_assignL]
  have hform : (fibreCode c).formL L a Fin.elim0 u t =
      c.formL L Fin.elim0 Fin.elim0 (Fin.append a u) t := by
    change (c.form.relabel _).valueL L _ = c.form.valueL L _
    rw [form_valueL_relabel, fibre_assignL]
  by_cases h : u ∈ (fibreCode c).fibreL L a Fin.elim0 t
  · rw [codeDensity, codeDensity, Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mp h), hform]
  · rw [codeDensity, codeDensity, Set.indicator_of_notMem h,
      Set.indicator_of_notMem (fun h' => h (hmem.mpr h'))]

private theorem fibre_volL_eq_tsum_lintegral {n k : ℕ} (c : VFCode 0 0 (n + k))
    (hc : c.IsQF) (L : PointedLocalField) (a : Fin n → L.carrier) :
    (fibreCode c).volL L a Fin.elim0 =
      ∑' t, ∫⁻ u, codeDensity c L Fin.elim0 Fin.elim0 t (Fin.append a u) ∂haarPi L.carrier k := by
  rw [volL_eq_tsum_lintegral _ (fibreCode_isQF c hc)]
  simp only [fibre_density]
  rfl

private theorem countableRV (L : PointedLocalField) : Countable L.RV := by
  let F (s : RVLUnit L.carrier) := rvL L.carrier ⁻¹' {some s}
  have hd : Pairwise (fun s t => Disjoint (F s) (F t)) := by
    intro s t h
    exact Set.disjoint_left.mpr fun x hx hy => h (Option.some.inj (hx.symm.trans hy))
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := haar L.carrier)
    (fun s => measurableSet_rvL_fibre L.carrier (some s)) hd
  have hq : (q L.carrier : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
  have hpos (s : RVLUnit L.carrier) : 0 < haar L.carrier (F s) := by
    change 0 < haar L.carrier (rvL L.carrier ⁻¹' {some s})
    rw [haar_rvL_fibre]
    exact ENNReal.zpow_pos hq (ENNReal.natCast_ne_top _) _
  let : Countable (RVLUnit L.carrier) :=
    Set.countable_univ_iff.mp ((Set.eq_univ_of_forall hpos) ▸ hc)
  exact inferInstanceAs (Countable (Option (RVLUnit L.carrier)))

theorem measurable_fibre_volL {n k : ℕ} (c : VFCode 0 0 (n + k)) (hc : c.IsQF)
    (L : PointedLocalField) :
    Measurable (fun a : Fin n → L.carrier => (fibreCode c).volL L a Fin.elim0) := by
  let : Countable L.RV := countableRV L
  simp only [fibre_volL_eq_tsum_lintegral c hc]
  exact Measurable.tsum fun t => measurable_lintegral_append L (measurable_codeDensity c hc L _ _ t)

theorem volL_eq_lintegral_fibre {n k : ℕ} (c : VFCode 0 0 (n + k)) (hc : c.IsQF)
    (L : PointedLocalField) :
    c.volL L Fin.elim0 Fin.elim0 =
      ∫⁻ a, (fibreCode c).volL L a Fin.elim0 ∂haarPi L.carrier n := by
  rw [volL_eq_tsum_lintegral _ hc]
  let : Countable L.RV := countableRV L
  simp only [fibre_volL_eq_tsum_lintegral c hc]
  rw [lintegral_tsum (fun t =>
    (measurable_lintegral_append L (measurable_codeDensity c hc L _ _ t)).aemeasurable)]
  exact tsum_congr fun t => lintegral_append L (measurable_codeDensity c hc L _ _ t)


def reindexCode {j k : ℕ} (h : j = k) (c : VFCode 0 0 j) : VFCode 0 0 k where
  m := c.m
  dom := h ▸ c.dom
  form := h ▸ c.form

theorem reindexCode_isQF {j k : ℕ} (h : j = k) (c : VFCode 0 0 j) (hc : c.IsQF) :
    (reindexCode h c).IsQF := by
  cases h
  exact hc

private theorem codeDensity_reindex {j k : ℕ} (h : j = k) (c : VFCode 0 0 j)
    (L : PointedLocalField) (v : Fin k → L.carrier) (t : Fin c.m → L.RV) :
    codeDensity (reindexCode h c) L Fin.elim0 Fin.elim0 t v =
      codeDensity c L Fin.elim0 Fin.elim0 t (v ∘ finCongr h) := by
  cases h
  rfl

theorem volL_reindex_pint {n m k : ℕ} (c : VFCode 0 0 ((n + m) + k))
    (hc : c.IsQF) (L : PointedLocalField) (a : Fin n → L.carrier) :
    (fibreCode (reindexCode (Nat.add_assoc n m k) c)).volL L a Fin.elim0 =
      ∫⁻ y, (fibreCode c).volL L (Fin.append a y) Fin.elim0 ∂haarPi L.carrier m := by
  let c' := reindexCode (Nat.add_assoc n m k) c
  have hc' : c'.IsQF := reindexCode_isQF _ c hc
  rw [fibre_volL_eq_tsum_lintegral _ hc']
  simp only [fibre_volL_eq_tsum_lintegral c hc]
  let : Countable L.RV := countableRV L
  have hm (t : Fin c.m → L.RV) : Measurable (fun y : Fin m → L.carrier =>
      ∫⁻ u, codeDensity c L Fin.elim0 Fin.elim0 t (Fin.append (Fin.append a y) u) ∂haarPi L.carrier k) :=
    (measurable_lintegral_append L (measurable_codeDensity c hc L Fin.elim0 Fin.elim0 t)).comp (measurable_append_left L a m)
  rw [lintegral_tsum (fun t => (hm t).aemeasurable)]
  change (∑' (t : Fin c.m → L.RV), _) = _
  apply tsum_congr
  intro t
  have hd : Measurable (fun v : Fin (m + k) → L.carrier =>
      codeDensity c' L Fin.elim0 Fin.elim0 t (Fin.append a v)) :=
    (measurable_codeDensity c' hc' L Fin.elim0 Fin.elim0 t).comp (measurable_append_left L a (m + k))
  rw [lintegral_append L hd]
  dsimp only [c']
  simp only [codeDensity_reindex, Fin.append_assoc]
  rfl

theorem integrate_fibreVolume (L : PointedLocalField) {n k : ℕ}
    (g : (Fin n → L.carrier) → ℝ≥0∞) (hg : Measurable g)
    (hfin : ∀ a, g a < ⊤) (hint : (∫⁻ a, g a ∂haarPi L.carrier n) < ⊤) :
    Integrable (fun a => qInvSqrt L.carrier ^ k * (g a).toReal) (dxMeasure L.carrier n) ∧
      (∫ a, qInvSqrt L.carrier ^ k * (g a).toReal ∂dxMeasure L.carrier n) =
        qInvSqrt L.carrier ^ (n + k) * (∫⁻ a, g a ∂haarPi L.carrier n).toReal := by
  have hq : 0 ≤ qInvSqrt L.carrier ^ n := by
    exact pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  constructor
  · apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    exact (integrable_toReal_of_lintegral_ne_top hg.aemeasurable hint.ne).const_mul _
  · rw [dxMeasure, integral_smul_measure, ENNReal.toReal_ofReal hq, smul_eq_mul,
      integral_const_mul, integral_toReal hg.aemeasurable (Filter.Eventually.of_forall hfin), pow_add]
    ring

theorem integrate_list_sum {α Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (l : List α) (f : α → Ω → ℝ) (g : α → ℝ)
    (h : ∀ X ∈ l, Integrable (f X) μ ∧ (∫ x, f X x ∂μ) = g X) :
    Integrable (fun x => (l.map fun X => f X x).sum) μ ∧
      (∫ x, (l.map fun X => f X x).sum ∂μ) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons X l ih =>
    obtain ⟨hi, hv⟩ := h X (List.mem_cons_self ..)
    obtain ⟨his, hvs⟩ := ih (fun Y hY => h Y (List.mem_cons_of_mem _ hY))
    refine ⟨hi.add his, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add hi his, hv, hvs]

end SpecializingHK.PaperIII.Section3.FnIntegral
