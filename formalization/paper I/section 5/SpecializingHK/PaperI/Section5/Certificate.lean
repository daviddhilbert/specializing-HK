import SpecializingHK.PaperI.Section5.Finiteness

/-!
# Paper I, Lemma 5.3: certifying equality of finite bounded volumes

Let `𝕄 ⊨ HEN₀` (a henselian realization `R`, as in Section 4) and let `𝐀`, `𝐁` be bounded
objects of `μVF[k]_𝕄` with the same class in `K^bdd μVF[k]_𝕄`, defined by quantifier-free codes
`A`, `B` at a (sorted) tuple `m` of `𝕄`. Then the property `vol_L(𝐀) = vol_L(𝐁) < ∞`, where the
objects are those defined in `L` by the same formulas with parameters `m'`, is certified at
`(𝕄, m)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue)

namespace SpecializingHK.PaperI.Section5

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

open private ScopedCert ScopedCert.and ScopedCert.mono ScopedCert.ex WeightChart
  WeightChart.IsQF WeightChart.relabel WeightChart.relabel_qf WeightChart.eval_relabel
  WeightChart.points ChartModel ChartModel.mk ChartModel.relabel
  chartOf chartOf_qf code_model chartEval chartOf_eval certified_valid certified_sum
  certified_moves localView splitIndex append_split assign_left leftIndex
  from SpecializingHK.PaperI.Section4.EvIsp
open private contraction_qf resolution_certified sorted_append fixed_congruence_of_quotient_eq
  certified_relabel from SpecializingHK.PaperI.Section4.VolEv
open private sortsFormula holds_sortsFormula exists_assign_eq
  from SpecializingHK.PaperI.Section4.Compactness
open private holds_relabel holds_inf from SpecializingHK.PaperI.Section4.EvIsp
open private constantChart from SpecializingHK.PaperI.Section4.Germs

private theorem scoped_relabel {R : HenRealization} {α β : Type} {a : α → R.base}
    {b : β → R.base} {P : ∀ L : PointedLocalField, (α → L.K) → Prop}
    (i : α → β) (hi : b ∘ i = a) (h : ScopedCert R a P) :
    ScopedCert R b (fun L u => P L (u ∘ i)) := by
  obtain ⟨φ, hφ, hlocal⟩ := h
  refine ⟨φ.relabel i, (holds_relabel _ _ _ _).mpr (hi.symm ▸ hφ), ?_⟩
  exact fun L u hu => hlocal L _ ((holds_relabel _ _ _ _).mp hu)

private theorem scoped_of_sorted {R : HenRealization} {p q : ℕ}
    {s : Fin p ⊕ Fin q → R.base} {P : LocalProperty p q} (hs : IsSorted s)
    (h : CertifiedAt P R.basePt s) :
    ScopedCert R s (fun L u => ∃ b c, L.assign b c = u ∧ P L b c) := by
  obtain ⟨φ, hφ, hreal⟩ := h
  refine ⟨sortsFormula p q ⊓ φ,
    (holds_inf _ _ _ _).mpr ⟨(holds_sortsFormula _ _).mpr hs, hreal⟩, ?_⟩
  intro L u hu
  obtain ⟨hs, hloc⟩ := (holds_inf _ _ _ _).mp hu
  obtain ⟨b, c, rfl⟩ := exists_assign_eq L u ((holds_sortsFormula _ _).mp hs)
  exact ⟨b, c, rfl, hφ L b c hloc⟩

/-- A weight chart together with the measured RV object it represents at the given parameters. -/
private structure CodedRV (R : HenRealization) (k : ℕ) {α : Type} (s : α → R.base) where
  chart : WeightChart α
  isQF : WeightChart.IsQF chart
  obj : RVCode.Obj R k
  model : ChartModel R chart (Subtype.val ∘ s) obj

private def CodedRV.ofCode {R : HenRealization} {k p q : ℕ} {s : Fin p ⊕ Fin q → R.base}
    (U : RVCode p q k) (hU : U.IsQF) {W : RVCode.Obj R k}
    (hW : U.Realizes R (Subtype.val ∘ s) W) : CodedRV R k s :=
  ⟨chartOf U, chartOf_qf hU, W, code_model hW⟩

private def CodedRV.relabel {R : HenRealization} {k : ℕ} {α β : Type}
    {s : α → R.base} {t : β → R.base} (C : CodedRV R k s) (i : α → β)
    (hi : t ∘ i = s) : CodedRV R k t :=
  ⟨WeightChart.relabel C.chart i, WeightChart.relabel_qf C.isQF i, C.obj,
    ChartModel.relabel i (Subtype.val ∘ t) (hi.symm ▸ C.model)⟩

private theorem CodedRV.eval_relabel {R : HenRealization} {k : ℕ} {α β : Type}
    {s : α → R.base} {t : β → R.base} (C : CodedRV R k s) (i : α → β)
    (hi : t ∘ i = s) :
    ScopedCert R t (fun L u => chartEval (C.relabel i hi).chart L u =
      chartEval C.chart L (u ∘ i)) :=
  let D := C.relabel i hi
  ScopedCert.mono (certified_valid R t D.isQF D.model) fun L u =>
    WeightChart.eval_relabel C.chart i L u

private theorem certified_coprod_eval {R : HenRealization} {k : ℕ} {α : Type}
    {s : α → R.base} (C D W : CodedRV R k s) (hW : W.obj = C.obj.coprod D.obj) :
    ScopedCert R s (fun L u => chartEval W.chart L u =
      chartEval C.chart L u + chartEval D.chart L u) :=
  ScopedCert.mono (certified_sum R s C.isQF D.isQF W.isQF C.model D.model (hW ▸ W.model))
    fun _ _ h => h.2.2

private theorem exists_codedRV (R : HenRealization) {k : ℕ} (W : RVCode.Obj R k) :
    ∃ (p q : ℕ) (s : Fin p ⊕ Fin q → R.base), IsSorted s ∧
      ∃ C : CodedRV R k s, C.obj = W := by
  obtain ⟨p, q, s, U, hs, hU, hW⟩ := exists_rvCode_realizing R W
  exact ⟨p, q, s, hs, CodedRV.ofCode U hU hW, rfl⟩

private theorem resolve_bounded (R : HenRealization) {p q k : ℕ} (A : VFCode p q k)
    (hA : A.IsQF) (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s) (W : BddObj R.hc R.S k)
    (hW : A.Realizes R (Subtype.val ∘ s) W.1) :
    ∃ (a d : ℕ) (t : Fin a ⊕ Fin d → R.base), IsSorted t ∧
      ∃ C : CodedRV R k (appendAssign s t), IntegralEq R W.1 C.obj ∧
        ScopedCert R (appendAssign s t) (fun L u => ∃ b c, L.assign b c = u ∘ leftIndex ∧
          chartEval C.chart L u = A.volL L b c ∧ A.volL L b c < ⊤) := by
  obtain ⟨a, d, T, t, ht, hT, _, hvol, hcert, U, hU, hi⟩ :=
    exists_resolutionCode R A hA s hs W.1 hW
  let D := CodedRV.ofCode T.contraction (contraction_qf T hT) hU
  refine ⟨a, d, t, ht, D, hi, ?_⟩
  have hvol := resolution_certified R A T hT s t hvol hcert
  have hfin := bounded_finite_certified R A hA s hs W.1 hW W.2
  have hfin' := certified_relabel (Fin.castAdd a) (Fin.castAdd d)
    (s := appendAssign s t) (t := s) (by
      funext i
      cases i <;> simp only [appendAssign, Sum.map_inl, Sum.map_inr, Function.comp_apply,
        Sum.elim_inl, Sum.elim_inr, Fin.append_left]) hfin
  have hv := certified_valid R (appendAssign s t) D.isQF D.model
  apply ScopedCert.mono (ScopedCert.and
    (scoped_of_sorted (sorted_append hs ht) (hvol.and hfin')) hv)
  rintro L u ⟨⟨b, c, rfl, hvol, hfin⟩, hv⟩
  exact ⟨_, _, (assign_left L b c).symm, (chartOf_eval _ L b c hv).trans hvol.symm, hfin⟩

private theorem resolved_on_blocks {R : HenRealization} {p q a d k : ℕ} {α : Type}
    {z : α → R.base} (A : VFCode p q k)
    {s : Fin p ⊕ Fin q → R.base} {t : Fin a ⊕ Fin d → R.base}
    (D : CodedRV R k (appendAssign s t))
    (i : (Fin p ⊕ Fin q) ⊕ (Fin a ⊕ Fin d) → α)
    (hi : z ∘ (i ∘ splitIndex) = appendAssign s t)
    (h : ScopedCert R (appendAssign s t) (fun L u => ∃ b c, L.assign b c = u ∘ leftIndex ∧
      chartEval D.chart L u = A.volL L b c ∧ A.volL L b c < ⊤)) :
    ScopedCert R z (fun L u => ∃ b c, L.assign b c = u ∘ i ∘ Sum.inl ∧
      chartEval (D.relabel (i ∘ splitIndex) hi).chart L u = A.volL L b c ∧ A.volL L b c < ⊤) := by
  apply ScopedCert.mono (ScopedCert.and (scoped_relabel (i ∘ splitIndex) hi h)
    (D.eval_relabel (i ∘ splitIndex) hi))
  rintro L u ⟨⟨b, c, he, hvol, hfin⟩, hrel⟩
  have hindex : splitIndex ∘ leftIndex =
      (Sum.inl : (Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) ⊕ (Fin a ⊕ Fin d)) := by
    funext i
    cases i <;> simp only [splitIndex, leftIndex, Function.comp_apply, Sum.map_inl, Sum.map_inr,
      Sum.elim_inl, Sum.elim_inr, Fin.addCases_left]
  exact ⟨b, c, by simpa only [Function.comp_assoc, hindex] using he, hrel.trans hvol, hfin⟩

private abbrev rvQuotClass (R : HenRealization) {k : ℕ} (W : RVCode.Obj R k) :=
  (gammaGroundMeasuredRVSpecialCongruence R.hc R.S.toGammaGroundContext.base).mk'
    (gammaGroundMeasuredRVSemiringClass W)

private theorem rvQuotClass_coprod (R : HenRealization) {k : ℕ} (U V : RVCode.Obj R k) :
    rvQuotClass R (U.coprod V) = rvQuotClass R U + rvQuotClass R V := by
  let f := gammaGroundMeasuredRVKPlusToSemiring (hc := R.hc)
    (ground := R.S.toGammaGroundContext.base) (k := k)
  let q := (gammaGroundMeasuredRVSpecialCongruence R.hc R.S.toGammaGroundContext.base).mk'
  have he : gammaGroundMeasuredRVSemiringClass (U.coprod V) =
      gammaGroundMeasuredRVSemiringClass U + gammaGroundMeasuredRVSemiringClass V := by
    rw [← gammaGroundMeasuredRVKPlusToSemiring_class (U.coprod V),
      gammaGroundMeasuredRVClass_coprod, map_add f,
      gammaGroundMeasuredRVKPlusToSemiring_class, gammaGroundMeasuredRVKPlusToSemiring_class]
  change q (gammaGroundMeasuredRVSemiringClass (U.coprod V)) =
    q (gammaGroundMeasuredRVSemiringClass U) + q (gammaGroundMeasuredRVSemiringClass V)
  rw [he]
  exact q.map_add _ _

private abbrev boundedIntegral (R : HenRealization) (k : ℕ) :=
  let I := gammaGroundMeasuredPositiveIntegral
    (completedGammaGroundMeasuredLiftInput R.S.toGammaGroundContext R.hc R.hv)
  I.toRingHom.toAddMonoidHom.comp (forgetKPlus R.hc R.hv R.S k)

private theorem boundedIntegral_class (R : HenRealization) {k : ℕ} (W : BddObj R.hc R.S k)
    {U : RVCode.Obj R k} (h : IntegralEq R W.1 U) :
    boundedIntegral R k (bddPlusClass R.hc R.hv R.S W) = rvQuotClass R U := by
  change (gammaGroundMeasuredPositiveIntegral
      (completedGammaGroundMeasuredLiftInput R.S.toGammaGroundContext R.hc R.hv))
      (forgetKPlus R.hc R.hv R.S k (bddPlusClass R.hc R.hv R.S W)) = _
  rw [forgetKPlus_class]
  exact h

private theorem certified_finite_coprod {R : HenRealization} {k p q a d : ℕ}
    {s : Fin p ⊕ Fin q → R.base} {t : Fin a ⊕ Fin d → R.base}
    (hs : IsSorted s) (ht : IsSorted t) (C : CodedRV R k s) (D : CodedRV R k t)
    (hC : ScopedCert R s (fun L u => chartEval C.chart L u < ⊤))
    (hD : ScopedCert R t (fun L u => chartEval D.chart L u < ⊤)) :
    ∃ (i j : ℕ) (w : Fin i ⊕ Fin j → R.base), IsSorted w ∧
      ∃ W : CodedRV R k w, W.obj = C.obj.coprod D.obj ∧
        ScopedCert R w (fun L u => chartEval W.chart L u < ⊤) := by
  obtain ⟨i, j, w, hw, W, hW⟩ := exists_codedRV R (C.obj.coprod D.obj)
  refine ⟨i, j, w, hw, W, hW, ?_⟩
  let z := Sum.elim (Sum.elim w s) t
  let C' := C.relabel (t := z) (Sum.inl ∘ Sum.inr) rfl
  let D' := D.relabel (t := z) Sum.inr rfl
  let W' := W.relabel (t := z) (Sum.inl ∘ Sum.inl) rfl
  have hsum := certified_coprod_eval C' D' W' hW
  have hfin := ScopedCert.and (scoped_relabel (b := z) (Sum.inl ∘ Sum.inr) rfl hC)
    (scoped_relabel (b := z) Sum.inr rfl hD)
  have hrel := ScopedCert.and (C.eval_relabel (t := z) (Sum.inl ∘ Sum.inr) rfl)
    (ScopedCert.and (D.eval_relabel (t := z) Sum.inr rfl)
      (W.eval_relabel (t := z) (Sum.inl ∘ Sum.inl) rfl))
  apply ScopedCert.mono (ScopedCert.ex hs (ScopedCert.ex ht
    (ScopedCert.and (ScopedCert.and hsum hfin) hrel)))
  rintro L u ⟨v, x, ⟨hsum, hf, hg⟩, hC, hD, hW⟩
  rw [hC, hD, hW] at hsum
  exact hsum ▸ ENNReal.add_lt_top.mpr ⟨hf, hg⟩

/-- A finite sum of bounded VF classes has an RV representative whose evaluation is certified
finite. -/
private theorem exists_finite_rv_sum (R : HenRealization) {k : ℕ}
    (l : List (BddObj R.hc R.S k)) :
    ∃ (p q : ℕ) (s : Fin p ⊕ Fin q → R.base), IsSorted s ∧
      ∃ C : CodedRV R k s,
        boundedIntegral R k (l.map (bddPlusClass R.hc R.hv R.S)).sum = rvQuotClass R C.obj ∧
          ScopedCert R s (fun L u => chartEval C.chart L u < ⊤) := by
  induction l with
  | nil =>
    let s : Fin 0 ⊕ Fin 0 → R.base := Sum.elim Fin.elim0 Fin.elim0
    let W := GammaGroundMeasuredRVObject.empty R.hc R.S.toGammaGroundContext.base k
    let C := constantChart ⊥
    have hC : ChartModel R C (Subtype.val ∘ s) W :=
      ChartModel.mk rfl (fun _ => ⟨False.elim, Formula.realize_bot.mp⟩)
        (fun w => False.elim w.property) (fun w => False.elim w.property)
    refine ⟨0, 0, s, ⟨fun i => i.elim0, fun i => i.elim0⟩,
      ⟨C, ⟨BoundedFormula.isQF_bot, BoundedFormula.IsQF.top⟩, W, hC⟩, ?_, ?_⟩
    · simp only [List.map_nil, List.sum_nil, map_zero, rvQuotClass, W,
        gammaGroundMeasuredRVSemiringClass_empty]
    · refine ⟨⊤, Formula.realize_top.mpr trivial, fun L u _ => ?_⟩
      change chartEval C L u < ⊤
      unfold chartEval
      let : IsEmpty (WeightChart.points C (localView L) L.pt u) :=
        ⟨fun x => Formula.realize_bot.mp x.property⟩
      rw [tsum_empty]
      exact ENNReal.zero_lt_top
  | cons W l ih =>
    obtain ⟨a, d, t, ht, D, hD, hfD⟩ := ih
    obtain ⟨p, q, s, A, hs, hA, hW⟩ := exists_vfCode_realizing R W.1
    obtain ⟨i, j, u, hu, C, hC, hv⟩ := resolve_bounded R A hA s hs W hW
    have hfC := ScopedCert.mono hv (Q := fun L v => chartEval C.chart L v < ⊤) (by
      rintro L v ⟨b, c, _, he, hf⟩
      exact he.symm ▸ hf)
    obtain ⟨m, n, w, hw, G, hG, hfG⟩ :=
      certified_finite_coprod (sorted_append hs hu) ht C D hfC hfD
    refine ⟨m, n, w, hw, G, ?_, hfG⟩
    rw [List.map_cons, List.sum_cons, map_add, boundedIntegral_class R W hC, hD, hG,
      rvQuotClass_coprod]

private theorem certified_cancel_coprod {R : HenRealization} {k : ℕ} {α : Type}
    {s : α → R.base} (C D E : CodedRV R k s)
    (hfin : ScopedCert R s (fun L u => chartEval E.chart L u < ⊤))
    (heq : rvQuotClass R C.obj + rvQuotClass R E.obj =
      rvQuotClass R D.obj + rvQuotClass R E.obj) :
    ScopedCert R s (fun L u => chartEval C.chart L u = chartEval D.chart L u) := by
  obtain ⟨a, d, t, ht, U, hU⟩ := exists_codedRV R (C.obj.coprod E.obj)
  obtain ⟨i, j, v, hv, V, hV⟩ := exists_codedRV R (D.obj.coprod E.obj)
  let z := Sum.elim (Sum.elim s t) v
  let inc : α → (α ⊕ (Fin a ⊕ Fin d)) ⊕ (Fin i ⊕ Fin j) := Sum.inl ∘ Sum.inl
  let C' := C.relabel (t := z) inc rfl
  let D' := D.relabel (t := z) inc rfl
  let E' := E.relabel (t := z) inc rfl
  let U' := U.relabel (t := z) (Sum.inl ∘ Sum.inr) rfl
  let V' := V.relabel (t := z) Sum.inr rfl
  have hclass : rvQuotClass R U'.obj = rvQuotClass R V'.obj := by
    change rvQuotClass R U.obj = rvQuotClass R V.obj
    rw [hU, hV, rvQuotClass_coprod, rvQuotClass_coprod]
    exact heq
  have hmove := (fixedSpecialCongruence_iff_ispMoves R.S R.hc _ _).mp
    (fixed_congruence_of_quotient_eq R hclass)
  have hcmp := certified_moves R hmove z U'.isQF V'.isQF U'.model V'.model rfl rfl
  have hsum := ScopedCert.and (certified_coprod_eval C' E' U' hU)
    (certified_coprod_eval D' E' V' hV)
  have hf := scoped_relabel (b := z) inc rfl hfin
  have hrel := ScopedCert.and (C.eval_relabel (t := z) inc rfl)
    (ScopedCert.and (D.eval_relabel (t := z) inc rfl) (E.eval_relabel (t := z) inc rfl))
  apply ScopedCert.mono (ScopedCert.ex ht (ScopedCert.ex hv
    (ScopedCert.and hsum (ScopedCert.and hcmp (ScopedCert.and hf hrel)))))
  rintro L u ⟨b, c, ⟨hu, hv⟩, hcmp, hf, hC, hD, hE⟩
  obtain ⟨_, _, he⟩ := hcmp
  rw [hu, hv, hC, hD, hE] at he
  exact (ENNReal.add_left_inj (ne_of_lt hf)).mp he

/-- **Lemma 5.3.** -/
theorem bdd_cert (R : HenRealization) {p q k : ℕ} (A B : VFCode p q k) (hA : A.IsQF)
    (hB : B.IsQF) (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s) (WA WB : BddObj R.hc R.S k)
    (hWA : A.Realizes R (Subtype.val ∘ s) WA.1) (hWB : B.Realizes R (Subtype.val ∘ s) WB.1)
    (h : bddKClass R.hc R.hv R.S WA = bddKClass R.hc R.hv R.S WB) :
    CertifiedAt (fun L b c => A.volL L b c = B.volL L b c ∧ A.volL L b c < ⊤) R.basePt s := by
  let f := AddLocalization.addMonoidOf (⊤ : AddSubmonoid (BddKPlus R.hc R.hv R.S k))
  obtain ⟨x, hx⟩ := f.exists_of_eq h
  obtain ⟨l, hl⟩ := bddKPlus_eq_sum R.hc R.hv R.S x.val
  obtain ⟨i, j, t, ht, E, he, hEf⟩ := exists_finite_rv_sum R l
  obtain ⟨a, d, u, hu, C, hc, hCv⟩ := resolve_bounded R A hA s hs WA hWA
  obtain ⟨a', d', v, hv, D, hd, hDv⟩ := resolve_bounded R B hB s hs WB hWB
  have heq := congrArg (boundedIntegral R k) hx
  rw [map_add, map_add, hl, he, boundedIntegral_class R WA hc, boundedIntegral_class R WB hd]
    at heq
  let α := (((Fin p ⊕ Fin q) ⊕ (Fin a ⊕ Fin d)) ⊕ (Fin a' ⊕ Fin d')) ⊕ (Fin i ⊕ Fin j)
  let z : α → R.base := Sum.elim (Sum.elim (Sum.elim s u) v) t
  let incC : (Fin p ⊕ Fin q) ⊕ (Fin a ⊕ Fin d) → α := Sum.inl ∘ Sum.inl
  let incD : (Fin p ⊕ Fin q) ⊕ (Fin a' ⊕ Fin d') → α :=
    Sum.elim (incC ∘ Sum.inl) (Sum.inl ∘ Sum.inr)
  have hincC : z ∘ (incC ∘ splitIndex) = appendAssign s u := append_split s u
  have hincD : z ∘ (incD ∘ splitIndex) = appendAssign s v := by
    have hproj : z ∘ incD = Sum.elim s v := by funext i; cases i <;> rfl
    exact (congrArg (· ∘ splitIndex) hproj).trans (append_split s v)
  let C' := C.relabel (incC ∘ splitIndex) hincC
  let D' := D.relabel (incD ∘ splitIndex) hincD
  let E' := E.relabel (t := z) Sum.inr rfl
  have hE'f := ScopedCert.mono (ScopedCert.and (scoped_relabel (b := z) Sum.inr rfl hEf)
    (E.eval_relabel (t := z) Sum.inr rfl)) (Q := fun L r => chartEval E'.chart L r < ⊤)
    fun _ _ ⟨hf, he⟩ => he.symm ▸ hf
  have hcmp := certified_cancel_coprod C' D' E' hE'f (by
    change rvQuotClass R C.obj + rvQuotClass R E.obj =
      rvQuotClass R D.obj + rvQuotClass R E.obj
    simpa only [add_comm (rvQuotClass R E.obj)] using heq)
  have hvol := ScopedCert.and (resolved_on_blocks A C incC hincC hCv)
    (resolved_on_blocks B D incD hincD hDv)
  obtain ⟨φ, hφ, hlocal⟩ := ScopedCert.ex hu (ScopedCert.ex hv (ScopedCert.ex ht
    (ScopedCert.and hvol hcmp)))
  refine ⟨φ, ?_, hφ⟩
  intro L b c hL
  obtain ⟨sA, sB, sE, ⟨⟨bA, cA, hAeq, hAvol, hAfin⟩, ⟨bB, cB, hBeq, hBvol, _⟩⟩, hEq⟩ :=
    hlocal L (L.assign b c) hL
  change L.assign bA cA = L.assign b c at hAeq
  change L.assign bB cB = L.assign b c at hBeq
  have hbA : bA = b := funext fun i => Sum.inl.inj (congrFun hAeq (Sum.inl i))
  have hcA : cA = c := funext fun i => Sum.inr.inj (congrFun hAeq (Sum.inr i))
  have hbB : bB = b := funext fun i => Sum.inl.inj (congrFun hBeq (Sum.inl i))
  have hcB : cB = c := funext fun i => Sum.inr.inj (congrFun hBeq (Sum.inr i))
  subst bA cA bB cB
  exact ⟨hAvol.symm.trans (hEq.trans hBvol), hAfin⟩

end SpecializingHK.PaperI.Section5
