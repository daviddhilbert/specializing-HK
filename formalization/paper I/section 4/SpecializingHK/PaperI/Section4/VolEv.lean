import SpecializingHK.PaperI.Section4.ResolutionExists
import SpecializingHK.PaperI.Section4.EvIsp
import «section 3».GammaMeasuredMonotoneBases
import «section 3».GammaMeasuredDegreeKernel
import «section 3».GammaGroundMeasuredVFRelativeComparison

/-!
# Paper I, Lemma 4.12, Theorem 4.13, Remark 4.14, Corollaries 4.15 and 4.16

* `special_cert` (**Lemma 4.12**): over a henselian realization `𝕄`, let quantifier-free codes
  `A` at `s` and `U` at `s'` (tuples of `𝕄`) define an object `𝐀` of `μVF[k]_𝕄` and the contraction
  `𝐔_T` of a resolution `T` of `𝐀` (Section 2, Notation 2.9, with respect to a presentation `P`).
  Then the property `vol_L(𝐀_b) = ev_L((𝐔_T)_{b'})` is certified at `(𝕄, (s, s'))`.
* `vol_ev` (**Theorem 4.13**): for definable families `𝐀` of `μVF[k]` and `𝐔` of `μRV[k]` over `B`,
  if `∫₊^μ [𝐀_b] = [𝐔_b]/μI_sp` over every `𝕄 ⊨ HEN₀` at every `b ∈ B(𝕄)`, then
  `vol_L(𝐀_b) = ev_L(𝐔_b)` for all `L ∈ 𝔏` with `p_L > N` and all `b ∈ B(L)`.
* `remark_4_14_rv`, `remark_4_14_vf` (**Remark 4.14**): the hypotheses of Theorems 4.11 and 4.13
  may be checked over any base `𝕊' ⊆ 𝕄` (in particular `𝕊_ϖ⟨b⟩`): an isomorphism over a base is
  one over every larger base.
* `change_of_variables` (**Corollary 4.15**): if `𝐀_b ≅ 𝐁_b` in `μVF[k]_𝕄` for every `𝕄 ⊨ HEN₀` and
  `b ∈ B(𝕄)`, then `vol_L(𝐀_b) = vol_L(𝐁_b)` for `p_L` large. The integral notation is expanded
  in `change_of_variables_integral` as a sum over RV labels and in
  `change_of_variables_integral_no_rv` as a single integral when both RV arities are zero.
* `null_sets` (**Corollary 4.16**): if `dim_VF(X_b) < k` for all `b`, then `μ_L(X_b(L)) = 0` for
  `p_L` large.

As for Theorem 4.11 (see `EvIsp.lean`), "for every `𝕄 ⊨ HEN₀` and every `b ∈ B(𝕄)`" is read over
the henselian realizations of the models of `HEN₀`, and the objects `𝐀_b`, `𝐔_b` over `𝕄` are the
objects that the codes define (`VFCode.Realizes`, `RVCode.Realizes`). `∫₊^μ [𝐀] = [𝐔]/μI_sp` is
Section 2's form of Theorem 2.6 (`Section2.Resolution.integral_eq_contraction`): the integral of
the class of `𝐀` in the graded semiring `K₊ μVF[*]` is the class of `𝐔` modulo `μI_sp`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section4
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

/-- `∫₊^μ [𝐀] = [𝐔]/μI_sp` over the base `𝕄` of a henselian realization. -/
def IntegralEq (R : HenRealization) {k : ℕ} (W : VFCode.Obj R k) (U : RVCode.Obj R k) : Prop :=
  gammaGroundMeasuredPositiveIntegral
      (completedGammaGroundMeasuredLiftInput R.S.toGammaGroundContext R.hc R.hv)
      (gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W) =
    (gammaGroundMeasuredRVSpecialCongruence R.hc R.S.toGammaGroundContext.base).mk'
      (gammaGroundMeasuredRVSemiringClass U)

private theorem certified_relabel {p q a d : ℕ} {K : Type} [LRV.Structure K]
    {ϖ : K} {s : Fin p ⊕ Fin q → K} {t : Fin a ⊕ Fin d → K}
    {P : LocalProperty a d} (f : Fin a → Fin p) (g : Fin d → Fin q)
    (hst : s ∘ Sum.map f g = t) (h : CertifiedAt P ϖ t) :
    CertifiedAt (fun L b c => P L (b ∘ f) (c ∘ g)) ϖ s := by
  obtain ⟨φ, hφ, ht⟩ := h
  refine ⟨φ.relabel (Sum.map f g), ?_, Formula.realize_relabel.mpr (hst.symm ▸ ht)⟩
  intro L b c hb
  have ha : L.assign b c ∘ Sum.map f g = L.assign (b ∘ f) (c ∘ g) :=
    funext fun i => Sum.casesOn i (fun _ => rfl) (fun _ => rfl)
  apply hφ L (b ∘ f) (c ∘ g)
  change Holds L.pt φ (L.assign (b ∘ f) (c ∘ g))
  rw [← ha]
  exact Formula.realize_relabel.mp hb

private theorem sorted_append {K : Type} [LRV.Structure K] {p q a d : ℕ}
    {s : Fin p ⊕ Fin q → K} {t : Fin a ⊕ Fin d → K} (hs : IsSorted s) (ht : IsSorted t) :
    IsSorted (appendAssign s t) := by
  constructor
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [appendAssign, Sum.elim_inl, Fin.append_left, Function.comp_apply] using hs.1 j
    · simpa only [appendAssign, Sum.elim_inl, Fin.append_right, Function.comp_apply] using ht.1 j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [appendAssign, Sum.elim_inr, Fin.append_left, Function.comp_apply] using hs.2 j
    · simpa only [appendAssign, Sum.elim_inr, Fin.append_right, Function.comp_apply] using ht.2 j

private theorem sorted_in_ambient (R : HenRealization) {p q : ℕ}
    (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s) : IsSorted (Subtype.val ∘ s) := by
  have hrel (r : LRV.Relations 1) (y : R.base) :
      Structure.RelMap r ![(y : R.M)] ↔ Structure.RelMap r ![y] := by
    have he : R.S.base.subtype ∘ (![y] : Fin 1 → R.base) = ![(y : R.M)] := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    rw [← he]
    exact R.S.base.subtype.map_rel r ![y]
  exact ⟨fun i => (hrel Rel.memVF _).mpr (hs.1 i),
    fun i => (hrel Rel.memRV _).mpr (hs.2 i)⟩

private theorem fixed_congruence_of_quotient_eq (R : HenRealization) {k : ℕ}
    {U V : RVCode.Obj R k}
    (h : (gammaGroundMeasuredRVSpecialCongruence R.hc R.S.toGammaGroundContext.base).mk'
          (gammaGroundMeasuredRVSemiringClass U) =
        (gammaGroundMeasuredRVSpecialCongruence R.hc R.S.toGammaGroundContext.base).mk'
          (gammaGroundMeasuredRVSemiringClass V)) :
    gammaGroundMeasuredRVFixedSpecialCongruence R.S.toGammaGroundContext R.hc k
      (gammaGroundMeasuredRVClass U) (gammaGroundMeasuredRVClass V) := by
  change (gammaGroundMeasuredRVSpecialCongruence R.hc R.S.toGammaGroundContext.base).mk'
      (gammaGroundMeasuredRVKPlusToSemiring (gammaGroundMeasuredRVClass U)) =
    (gammaGroundMeasuredRVSpecialCongruence R.hc R.S.toGammaGroundContext.base).mk'
      (gammaGroundMeasuredRVKPlusToSemiring (gammaGroundMeasuredRVClass V))
  simpa only [gammaGroundMeasuredRVKPlusToSemiring_class] using h

private theorem qf_iInf {α ι : Type} [Finite ι] (f : ι → LRVpt.Formula α)
    (hf : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  have fold (xs : List ι) : ((xs.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction xs with
    | nil => exact BoundedFormula.IsQF.top
    | cons i xs ih => exact (hf i).inf ih
  exact fold _

private theorem contraction_qf {p q k : ℕ} (T : ResolutionCode p q k) (hT : T.IsQF) :
    T.contraction.IsQF := by
  refine ⟨?_, ?_, fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF⟩
  · exact hT.2.2.2.2.inf (qf_iInf _ fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF.not)
  · exact qf_iInf _ fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF

private theorem resolution_certified (R : HenRealization) {p q a d k : ℕ} (A : VFCode p q k)
    (T : ResolutionCode (p + a) (q + d) k) (hT : T.IsQF)
    (s : Fin p ⊕ Fin q → R.base) (t : Fin a ⊕ Fin d → R.base)
    (hvol : ∀ L b c, T.vfCode.volL L b c = A.volL L (leftBlock b) (leftBlock c))
    (hcert : Holds R.basePt T.cert (appendAssign s t)) :
    CertifiedAt (fun L b c => A.volL L (leftBlock b) (leftBlock c) = T.contraction.evL L b c)
      R.basePt (appendAssign s t) :=
  ⟨T.cert, fun L b c hb => (hvol L b c).symm.trans (T.volL_eq_evL hT L b c hb), hcert⟩

-- Keep the two input tuples first and use the added resolution parameters last.
private def resolutionIndex {p a t : ℕ} : Fin (p + t) → Fin ((p + a) + t) :=
  Fin.append (Fin.castAdd t ∘ Fin.castAdd a) (Fin.natAdd (p + a))

private def comparisonIndex {p a t : ℕ} : Fin ((p + t) + a) → Fin ((p + a) + t) :=
  Fin.append resolutionIndex (Fin.castAdd t ∘ Fin.natAdd p)

private theorem leftBlock_append {α : Type} {p a : ℕ} (b : Fin p → α) (v : Fin a → α) :
    leftBlock (Fin.append b v) = b := funext (Fin.append_left b v)

private theorem rightBlock_append {α : Type} {p a : ℕ} (b : Fin p → α) (v : Fin a → α) :
    rightBlock (Fin.append b v) = v := funext (Fin.append_right b v)

private theorem resolutionIndex_append {K : Type} {p a t : ℕ}
    (b : Fin p → K) (v : Fin a → K) (w : Fin t → K) :
    Fin.append (Fin.append b v) w ∘ resolutionIndex = Fin.append b w := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [resolutionIndex, Function.comp_apply, Fin.append_left, Fin.append_right]

private theorem comparisonIndex_append {K : Type} {p a t : ℕ}
    (b : Fin p → K) (v : Fin a → K) (w : Fin t → K) :
    Fin.append (Fin.append b v) w ∘ comparisonIndex = Fin.append (Fin.append b w) v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [comparisonIndex, Function.comp_apply, Fin.append_left] using
      congrFun (resolutionIndex_append b v w) j
  · simp only [comparisonIndex, Function.comp_apply, Fin.append_left, Fin.append_right]

private theorem integral_certified (R : HenRealization) {p q a d k : ℕ}
    (A : VFCode p q k) (hA : A.IsQF) (U : RVCode a d k) (hU : U.IsQF)
    (s : Fin p ⊕ Fin q → R.base) (t : Fin a ⊕ Fin d → R.base)
    (hs : IsSorted s) (ht : IsSorted t) (W : VFCode.Obj R k) (V : RVCode.Obj R k)
    (hW : A.Realizes R (Subtype.val ∘ s) W) (hV : U.Realizes R (Subtype.val ∘ t) V)
    (hint : IntegralEq R W V) :
    CertifiedAt (fun L b c => A.volL L (leftBlock b) (leftBlock c) =
        U.evL L (rightBlock b) (rightBlock c)) R.basePt (appendAssign s t) := by
  obtain ⟨i, j, T, u, hu, hT, _, hvol, hcert, Z, hZ, hintZ⟩ :=
    exists_resolutionCode R A hA s hs W hW
  have hfirst := resolution_certified R A T hT s u hvol hcert
  have hsecond := ev_isp_certifiedAt R T.contraction U (contraction_qf T hT) hU
    (appendAssign s u) t (sorted_append hs hu) ht Z V hZ hV
    (fixed_congruence_of_quotient_eq R (hintZ.symm.trans hint))
  have h₁ : appendAssign (appendAssign s t) u ∘
      Sum.map resolutionIndex resolutionIndex = appendAssign s u := by
    funext x
    cases x <;> exact congrFun (resolutionIndex_append _ _ _) _
  have h₂ : appendAssign (appendAssign s t) u ∘
      Sum.map comparisonIndex comparisonIndex = appendAssign (appendAssign s u) t := by
    funext x
    cases x <;> exact congrFun (comparisonIndex_append _ _ _) _
  apply CertifiedAt.of_append (s' := u) _ hu
    ((certified_relabel _ _ h₁ hfirst).and (certified_relabel _ _ h₂ hsecond))
  intro L b c b' c' h
  have hb : Fin.append (leftBlock b) (rightBlock b) = b := Fin.append_castAdd_natAdd
  have hc : Fin.append (leftBlock c) (rightBlock c) = c := Fin.append_castAdd_natAdd
  rw [← hb, ← hc] at h
  simp only [resolutionIndex_append, comparisonIndex_append, leftBlock_append,
    rightBlock_append] at h
  exact h.1.trans h.2

private theorem diagonal_certified {p q : ℕ} {K : Type} [LRV.Structure K] {ϖ : K}
    {s : Fin p ⊕ Fin q → K} {P : LocalProperty (p + p) (q + q)}
    (h : CertifiedAt P ϖ (appendAssign s s)) :
    CertifiedAt (fun L b c => P L (Fin.append b b) (Fin.append c c)) ϖ s := by
  let fold (n : ℕ) : Fin (n + n) → Fin n := Fin.addCases id id
  have hfold {α : Type} {n : ℕ} (b : Fin n → α) : b ∘ fold n = Fin.append b b := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [fold, Function.comp_apply, Fin.addCases_left, Fin.addCases_right,
        Fin.append_left, Fin.append_right, id_eq]
  have hs : s ∘ Sum.map (fold p) (fold q) = appendAssign s s := by
    funext x
    rcases x with i | j
    · exact congrFun (hfold (s ∘ Sum.inl)) i
    · exact congrFun (hfold (s ∘ Sum.inr)) j
  simpa only [hfold] using certified_relabel _ _ hs h

/-! ## Lemma 4.12 -/

/-- **Lemma 4.12.** Let `𝕄 ⊨ HEN₀` (a henselian realization), let quantifier-free codes `A` at `s`
and `U` at `s'` (sorted tuples of `𝕄`) define an object `𝐀` of `μVF[k]_𝕄` and the contraction `𝐔_T`
of a resolution `T` of `𝐀`. Then the property `vol_L(𝐀_b) = ev_L((𝐔_T)_{b'})` of `(L, (b, b'))` is
certified at `(𝕄, (s, s'))`. -/
theorem special_cert (R : HenRealization) {p q p' q' k : ℕ} (A : VFCode p q k) (hA : A.IsQF)
    (U : RVCode p' q' k) (hU : U.IsQF) (s : Fin p ⊕ Fin q → R.base)
    (s' : Fin p' ⊕ Fin q' → R.base) (hs : IsSorted s) (hs' : IsSorted s')
    (W : VFCode.Obj R k) (hW : A.Realizes R (Subtype.val ∘ s) W)
    (P : Section2.Presentation R.hc R.S W.domain W.form)
    (T : Section2.Resolution (Section2.graphTau W P))
    (hUT : U.Realizes R (Subtype.val ∘ s') (Section2.Resolution.contraction (hc := R.hc) T)) :
    CertifiedAt (fun L b c => A.volL L (leftBlock b) (leftBlock c) =
        U.evL L (rightBlock b) (rightBlock c)) R.basePt (appendAssign s s') := by
  exact integral_certified R A hA U hU s s' hs hs' W _ hW hUT (T.integral_eq_contraction R.hv)

/-! ## Theorem 4.13 -/

/-- **Theorem 4.13.** Let `𝐀` and `𝐔` be definable families over `B` of objects of `μVF[k]` and
`μRV[k]`, given by quantifier-free codes. Suppose that, for every `𝕄 ⊨ HEN₀` and every `b ∈ B(𝕄)`,
`∫₊^μ [𝐀_b] = [𝐔_b]/μI_sp` over the base `𝕄`. Then there is an `N` such that
`vol_L(𝐀_b) = ev_L(𝐔_b)` for all `L ∈ 𝔏` with `p_L > N` and all `b ∈ B(L)`. -/
theorem vol_ev {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF) (A : VFCode p q k) (U : RVCode p q k)
    (hA : A.IsQF) (hU : U.IsQF)
    (h : ∀ (R : HenRealization) (s : Fin p ⊕ Fin q → R.M), IsSorted s → (∀ a, s a ∈ R.S.base) →
      Holds R.ϖ B s →
      ∃ (A' : VFCode.Obj R k) (U' : RVCode.Obj R k), A.Realizes R s A' ∧ U.Realizes R s U' ∧
        IntegralEq R A' U') :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c → A.volL L b c = U.evL L b c := by
  apply certified_eventually_of_realizations _ B
  intro R s hs hBs
  obtain ⟨W, V, hW, hV, hint⟩ := h R (Subtype.val ∘ s) (sorted_in_ambient R s hs)
    (fun a => (s a).property) ((holds_substructure_iff_of_isQF R.S.base R.mem hB s).mp hBs)
  simpa only [leftBlock_append, rightBlock_append] using
    diagonal_certified (integral_certified R A hA U hU s s hs hs W V hW hV hint)

/-! ## Remark 4.14 -/

/-- Inclusion of bases in the same ambient model induces inclusion of their value groups. -/
theorem baseGamma_mono (R : HenRealization) (S' : PaperBase R.M)
    (hle : S'.base ≤ R.S.base) :
    S'.toGammaGroundContext.base.gamma ⊆ R.S.toGammaGroundContext.base.gamma := by
  rintro γ ⟨t, ht, rfl⟩
  exact ⟨t, hle ht, rfl⟩

private def measuredVFClass_baseChange (R : HenRealization) (S' : PaperBase R.M)
    (hle : S'.base ≤ R.S.base) (k : ℕ) :
    let C := S'.toGammaGroundContext
    let D := R.S.toGammaGroundContext
    GammaGroundMeasuredVFKPlus (hc := R.hc) (ground := C.base)
        C.uncountable.le C.saturated C.small_real R.hv k →+
      GammaGroundMeasuredVFKPlus (hc := R.hc) (ground := D.base)
        D.uncountable.le D.saturated D.small_real R.hv k := by
  let C := S'.toGammaGroundContext
  let D := R.S.toGammaGroundContext
  have hr : C.base.real ⊆ D.base.real := hle
  have hg : C.base.gamma ⊆ D.base.gamma := baseGamma_mono R S' hle
  let cls := gammaGroundMeasuredVFClass (hc := R.hc) (ground := D.base)
    D.uncountable.le D.saturated D.small_real R.hv (n := k)
  refine PositiveAdditiveGrothendieck.lift
    (gammaGroundMeasuredVFPresentation (hc := R.hc) (ground := C.base)
      C.uncountable.le C.saturated C.small_real R.hv k)
    { toFun := fun U => cls (U.monoBase hle hg)
      iso := ?_
      empty := ?_
      scissor := ?_ }
  · rintro U V ⟨f⟩
    apply gammaGroundMeasuredVFClass_iso
    cases k with
    | zero =>
      change GammaGroundZeroMeasuredVFHom (U.monoBase hle hg) (V.monoBase hle hg)
      change GammaGroundZeroMeasuredVFHom U V at f
      exact ⟨⟨f.bijection.map.monoBase hr hg, f.bijection.bijective⟩, f.preserves⟩
    | succ n =>
      change GammaGroundMeasuredVFGerm D.uncountable.le D.saturated D.small_real R.hv
        (Nat.zero_lt_succ n) (U.monoBase hle hg) (V.monoBase hle hg)
      change GammaGroundMeasuredVFGerm C.uncountable.le C.saturated C.small_real R.hv
        (Nat.zero_lt_succ n) U V at f
      let g := f.property.choose
      exact gammaGroundMeasuredOfRepresentative D.uncountable.le D.saturated D.small_real R.hv
        (Nat.zero_lt_succ n) ⟨g.val.monoBase hr hg, g.val.preserves_monoBase hr hg g.property⟩
  · exact gammaGroundMeasuredVFClass_empty _ _ _ _
  · intro A B E F h
    obtain ⟨W, X, hX, hA, hB, hE, hF⟩ := h
    subst A
    subst B
    subst E
    subst F
    change cls ((W.monoBase hle hg).restrict (X.monoBase hle hg) hX) +
      cls ((W.monoBase hle hg).restrict
        ((W.monoBase hle hg).domain.sdiff (X.monoBase hle hg)) (fun _ h => h.1)) =
      cls (W.monoBase hle hg) + cls (GammaGroundMeasuredVFData.empty R.hc D.base k)
    have hzero : cls (GammaGroundMeasuredVFData.empty R.hc D.base k) = 0 :=
      gammaGroundMeasuredVFClass_empty _ _ _ _
    rw [hzero, add_zero]
    exact gammaGroundMeasuredVFClass_scissor _ _ _ _ _ _ _

/-- Equality of measured VF classes is preserved by enlarging the base in the same ambient model. -/
theorem measuredVFClass_mono (R : HenRealization) (S' : PaperBase R.M)
    (hle : S'.base ≤ R.S.base) {k : ℕ}
    {U V : GammaGroundMeasuredVFData R.hc S'.toGammaGroundContext.base k}
    (h : gammaGroundMeasuredVFClass S'.toGammaGroundContext.uncountable.le
        S'.toGammaGroundContext.saturated S'.toGammaGroundContext.small_real R.hv U =
      gammaGroundMeasuredVFClass S'.toGammaGroundContext.uncountable.le
        S'.toGammaGroundContext.saturated S'.toGammaGroundContext.small_real R.hv V) :
    gammaGroundMeasuredVFClass R.S.toGammaGroundContext.uncountable.le
        R.S.toGammaGroundContext.saturated R.S.toGammaGroundContext.small_real R.hv
        (U.monoBase hle (baseGamma_mono R S' hle)) =
      gammaGroundMeasuredVFClass R.S.toGammaGroundContext.uncountable.le
        R.S.toGammaGroundContext.saturated R.S.toGammaGroundContext.small_real R.hv
        (V.monoBase hle (baseGamma_mono R S' hle)) := by
  simpa only [measuredVFClass_baseChange, gammaGroundMeasuredVFClass, positiveClass,
    PositiveAdditiveGrothendieck.lift_of] using
    congrArg (measuredVFClass_baseChange R S' hle k) h

private theorem rvRealizes_mono (R : HenRealization) (S' : PaperBase R.M)
    (hle : S'.base ≤ R.S.base) {p q k : ℕ} {U : RVCode p q k} {s : Fin p ⊕ Fin q → R.M}
    {W : GammaGroundMeasuredRVObject R.hc S'.toGammaGroundContext.base k}
    (h : U.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ s W) :
    U.Realizes R s (W.monoBase hle (baseGamma_mono R S' hle)) :=
  ⟨h.arity, h.dom, h.graph, h.form⟩

/-- **Remark 4.14** (for Theorem 4.11): if codes define objects over a base `𝕊' ⊆ 𝕄` (a base of the
same ambient model, for instance `𝕊_ϖ⟨b⟩`) whose classes are congruent modulo `μI_sp` there, then
the objects they define over `𝕄` exist and their classes are congruent modulo `μI_sp` over `𝕄`. -/
theorem remark_4_14_rv (R : HenRealization) (S' : PaperBase R.M) (hle : S'.base ≤ R.S.base)
    {p q k : ℕ} (U V : RVCode p q k) (s : Fin p ⊕ Fin q → R.M)
    (U' V' : GammaGroundMeasuredRVObject R.hc S'.toGammaGroundContext.base k)
    (hU' : U.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ s U')
    (hV' : V.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ s V')
    (hcong : gammaGroundMeasuredRVFixedSpecialCongruence S'.toGammaGroundContext R.hc k
      (gammaGroundMeasuredRVClass U') (gammaGroundMeasuredRVClass V')) :
    ∃ U'' V'' : RVCode.Obj R k, U.Realizes R s U'' ∧ V.Realizes R s V'' ∧
      gammaGroundMeasuredRVFixedSpecialCongruence R.S.toGammaGroundContext R.hc k
        (gammaGroundMeasuredRVClass U'') (gammaGroundMeasuredRVClass V'') := by
  let C := S'.toGammaGroundContext
  let D := R.S.toGammaGroundContext
  let hg := baseGamma_mono R S' hle
  let H := completedGammaGroundDegreeMeasuredLiftInput C R.hc R.hv
  let J := completedGammaGroundDegreeMeasuredLiftInput D R.hc R.hv
  refine ⟨U'.monoBase hle hg, V'.monoBase hle hg, rvRealizes_mono R S' hle hU',
    rvRealizes_mono R S' hle hV', ?_⟩
  change gammaGroundMeasuredRVFixedSpecialCongruence C R.hc k _ _ at hcong
  rw [H.kernel k] at hcong
  change H.lift k (gammaGroundMeasuredRVClass U') = H.lift k (gammaGroundMeasuredRVClass V')
    at hcong
  rw [H.lift_class, H.lift_class] at hcong
  rw [J.kernel k]
  change J.lift k (gammaGroundMeasuredRVClass (U'.monoBase hle hg)) =
    J.lift k (gammaGroundMeasuredRVClass (V'.monoBase hle hg))
  rw [J.lift_class, J.lift_class]
  exact measuredVFClass_mono R S' hle hcong

/-- **Remark 4.14** (for Theorem 4.13): if codes define objects `𝐀`, `𝐔` over a base `𝕊' ⊆ 𝕄` with
`∫₊^μ [𝐀] = [𝐔]/μI_sp` there, then the same holds for the objects they define over `𝕄`. -/
theorem remark_4_14_vf (R : HenRealization) (S' : PaperBase R.M) (hle : S'.base ≤ R.S.base)
    {p q k : ℕ} (A : VFCode p q k) (U : RVCode p q k) (s : Fin p ⊕ Fin q → R.M)
    (A' : GammaGroundMeasuredVFData R.hc S'.toGammaGroundContext.base k)
    (U' : GammaGroundMeasuredRVObject R.hc S'.toGammaGroundContext.base k)
    (hA' : A.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ s A')
    (hU' : U.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ s U')
    (hint : gammaGroundMeasuredPositiveIntegral
        (completedGammaGroundMeasuredLiftInput S'.toGammaGroundContext R.hc R.hv)
        (gammaGroundMeasuredVFSemiringClass S'.toGammaGroundContext R.hc R.hv A') =
      (gammaGroundMeasuredRVSpecialCongruence R.hc S'.toGammaGroundContext.base).mk'
        (gammaGroundMeasuredRVSemiringClass U')) :
    ∃ (A'' : VFCode.Obj R k) (U'' : RVCode.Obj R k), A.Realizes R s A'' ∧ U.Realizes R s U'' ∧
      IntegralEq R A'' U'' := by
  let C := S'.toGammaGroundContext
  let D := R.S.toGammaGroundContext
  let hg := baseGamma_mono R S' hle
  let H := completedGammaGroundMeasuredLiftInput C R.hc R.hv
  let J := completedGammaGroundMeasuredLiftInput D R.hc R.hv
  refine ⟨A'.monoBase hle hg, U'.monoBase hle hg, ⟨hA'.arity, hA'.dom, hA'.form⟩,
    rvRealizes_mono R S' hle hU', ?_⟩
  apply (gammaGroundMeasuredPositiveIntegral_characterization J _ _).mpr
  have h := (gammaGroundMeasuredPositiveIntegral_characterization H A' U').mp hint
  simp only [← gammaGroundMeasuredVFKPlusToSemiring_class] at h ⊢
  apply congrArg (gammaGroundMeasuredVFKPlusToSemiring D R.hc R.hv)
  exact measuredVFClass_mono R S' hle (U := A') (V := gammaGroundMeasuredObjectLift U')
    (gammaGroundMeasuredVFKPlusToSemiring_injective H
      (completedGammaGroundDegreeMeasuredLiftInput C R.hc R.hv) k h)

/-! ## Corollaries 4.15 and 4.16 -/

private theorem certified_repeat_left {p q i j : ℕ} {K : Type} [LRV.Structure K] {ϖ : K}
    {s : Fin p ⊕ Fin q → K} {t : Fin i ⊕ Fin j → K}
    {P : LocalProperty (p + (p + i)) (q + (q + j))}
    (h : CertifiedAt P ϖ (appendAssign s (appendAssign s t))) :
    CertifiedAt (fun L b c => P L (Fin.append (leftBlock b) b) (Fin.append (leftBlock c) c))
      ϖ (appendAssign s t) := by
  let repeatLeft (n m : ℕ) : Fin (n + (n + m)) → Fin (n + m) :=
    Fin.append (Fin.castAdd m) id
  have he {α : Type} {n m : ℕ} (b : Fin (n + m) → α) :
      b ∘ repeatLeft n m = Fin.append (leftBlock b) b := by
    funext x
    refine Fin.addCases (fun y => ?_) (fun y => ?_) x <;>
      simp only [repeatLeft, Function.comp_apply, Fin.append_left, Fin.append_right, leftBlock,
        id_eq]
  have hs : appendAssign s t ∘ Sum.map (repeatLeft p i) (repeatLeft q j) =
      appendAssign s (appendAssign s t) := by
    funext x
    rcases x with a | b
    · change (Fin.append (s ∘ Sum.inl) (t ∘ Sum.inl) ∘ repeatLeft p i) a =
        Fin.append (s ∘ Sum.inl) (Fin.append (s ∘ Sum.inl) (t ∘ Sum.inl)) a
      simpa only [leftBlock_append] using
        congrFun (he (Fin.append (s ∘ Sum.inl) (t ∘ Sum.inl))) a
    · change (Fin.append (s ∘ Sum.inr) (t ∘ Sum.inr) ∘ repeatLeft q j) b =
        Fin.append (s ∘ Sum.inr) (Fin.append (s ∘ Sum.inr) (t ∘ Sum.inr)) b
      simpa only [leftBlock_append] using
        congrFun (he (Fin.append (s ∘ Sum.inr) (t ∘ Sum.inr))) b
  simpa only [he] using certified_relabel _ _ hs h

/-- **Corollary 4.15 (change of variables).** Let `𝐀`, `𝐁` be definable families over `B` of
objects of `μVF[k]`, given by quantifier-free codes, such that `𝐀_b` and `𝐁_b` are isomorphic in
`μVF[k]_𝕄` (their classes in `K₊ μVF[*]` are equal) for every `𝕄 ⊨ HEN₀` and every `b ∈ B(𝕄)`.
Then there is an `N` such that `vol_L(𝐀_b) = vol_L(𝐁_b)` for all `L ∈ 𝔏` with `p_L > N` and all
`b ∈ B(L)`. -/
theorem change_of_variables {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF) (A A₂ : VFCode p q k) (hA : A.IsQF)
    (hA₂ : A₂.IsQF)
    (h : ∀ (R : HenRealization) (s : Fin p ⊕ Fin q → R.M), IsSorted s → (∀ a, s a ∈ R.S.base) →
      Holds R.ϖ B s →
      ∃ W W₂ : VFCode.Obj R k, A.Realizes R s W ∧ A₂.Realizes R s W₂ ∧
        gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W =
          gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W₂) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c → A.volL L b c = A₂.volL L b c := by
  apply certified_eventually_of_realizations _ B
  intro R s hs hBs
  obtain ⟨W, W₂, hW, hW₂, hclass⟩ := h R (Subtype.val ∘ s) (sorted_in_ambient R s hs)
    (fun a => (s a).property) ((holds_substructure_iff_of_isQF R.S.base R.mem hB s).mp hBs)
  obtain ⟨i, j, T, t, ht, hT, _, hvol, hcert, V, hV, hintV⟩ :=
    exists_resolutionCode R A₂ hA₂ s hs W₂ hW₂
  have hint : IntegralEq R W V := by
    unfold IntegralEq
    rw [hclass]
    exact hintV
  have h₁ := certified_repeat_left (integral_certified R A hA T.contraction (contraction_qf T hT)
    s (appendAssign s t) hs (sorted_append hs ht) W V hW hV hint)
  have h₂ := resolution_certified R A₂ T hT s t hvol hcert
  apply CertifiedAt.of_append (s' := t) _ ht (h₁.and h₂)
  intro L b c b' c' hb
  simp only [leftBlock_append, rightBlock_append] at hb
  exact hb.1.trans hb.2.symm

/-- **Corollary 4.15**, in terms of integrals. Each integral over a mixed VF–RV set is the sum
of the integrals over its VF fibres, as in Definition 4.10. -/
theorem change_of_variables_integral {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF) (A A₂ : VFCode p q k) (hA : A.IsQF)
    (hA₂ : A₂.IsQF)
    (h : ∀ (R : HenRealization) (s : Fin p ⊕ Fin q → R.M), IsSorted s → (∀ a, s a ∈ R.S.base) →
      Holds R.ϖ B s →
      ∃ W W₂ : VFCode.Obj R k, A.Realizes R s W ∧ A₂.Realizes R s W₂ ∧
        gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W =
          gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W₂) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c →
        (∑' u, ∫⁻ y in A₂.fibreL L b c u, qpowQ L.carrier (A₂.formL L b c y u)
          ∂(haarPi L.carrier k)) =
        ∑' t, ∫⁻ x in A.fibreL L b c t, qpowQ L.carrier (A.formL L b c x t)
          ∂(haarPi L.carrier k) := by
  obtain ⟨N, hN⟩ := change_of_variables B hB A A₂ hA hA₂ h
  exact ⟨N, fun L hp b c hb => (hN L hp b c hb).symm⟩

private theorem volL_no_rv {p q k : ℕ} (A : VFCode p q k) (hm : A.m = 0)
    (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV) :
    A.volL L b c =
      ∫⁻ x in A.fibreL L b c (fun j => (hm ▸ j).elim0),
        qpowQ L.carrier (A.formL L b c x (fun j => (hm ▸ j).elim0)) ∂(haarPi L.carrier k) := by
  unfold VFCode.volL
  let t₀ : Fin A.m → L.RV := fun j => (hm ▸ j).elim0
  rw [tsum_eq_single t₀]
  intro t ht
  exact (ht (funext fun j => (hm ▸ j).elim0)).elim

/-- **Corollary 4.15**, in terms of integrals: for families of sets `A_b, B_b ⊆ VF^k` (no RV
coordinates) with forms `ω`, `σ`, under the hypothesis of `change_of_variables`,
`∫_{B_b(L)} q_L^{-σ(y)} dμ_L(y) = ∫_{A_b(L)} q_L^{-ω(x)} dμ_L(x)` for `p_L` large. -/
theorem change_of_variables_integral_no_rv {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF) (A A₂ : VFCode p q k) (hA : A.IsQF)
    (hA₂ : A₂.IsQF) (hm : A.m = 0) (hm₂ : A₂.m = 0)
    (h : ∀ (R : HenRealization) (s : Fin p ⊕ Fin q → R.M), IsSorted s → (∀ a, s a ∈ R.S.base) →
      Holds R.ϖ B s →
      ∃ W W₂ : VFCode.Obj R k, A.Realizes R s W ∧ A₂.Realizes R s W₂ ∧
        gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W =
          gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W₂) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c →
        ∫⁻ y in A₂.fibreL L b c (fun j => (hm₂ ▸ j).elim0),
            qpowQ L.carrier (A₂.formL L b c y (fun j => (hm₂ ▸ j).elim0)) ∂(haarPi L.carrier k) =
          ∫⁻ x in A.fibreL L b c (fun j => (hm ▸ j).elim0),
            qpowQ L.carrier (A.formL L b c x (fun j => (hm ▸ j).elim0)) ∂(haarPi L.carrier k) := by
  obtain ⟨N, hN⟩ := change_of_variables B hB A A₂ hA hA₂ h
  refine ⟨N, fun L hp b c hb => ?_⟩
  rw [← volL_no_rv A hm, ← volL_no_rv A₂ hm₂]
  exact (hN L hp b c hb).symm

private theorem definable_pointed_fibre (R : HenRealization) {α β : Type}
    (X : LRVpt.Formula (α ⊕ β)) (s : α → R.M) (hs : ∀ a, s a ∈ R.S.base) :
    (R.S.base : Set R.M).Definable LRV {z | Holds R.ϖ X (Sum.elim s z)} := by
  let e : LRVpt →ᴸ LRV[[R.base]] := LRV.lhomWithConstantsMap (fun _ => R.basePt)
  let substParams : α ⊕ β → LRV[[R.base]].Term β :=
    Sum.elim (fun a => (LRV.con (⟨s a, hs a⟩ : R.base)).term) Term.var
  let _ : (constantsOn R.base).Structure R.M := constantsOn.structure Subtype.val
  let _ : (constantsOn Unit).Structure R.M := constantsOn.structure (fun _ => R.ϖ)
  have _ : e.IsExpansionOn R.M := by
    constructor
    · intro n f _
      rcases f with f | f
      · rfl
      · cases n with
        | zero => rfl
        | succ n => exact isEmptyElim f
    · intro n r _
      rcases r with r | r
      · rfl
      · exact isEmptyElim r
  refine ⟨(e.onFormula X).subst substParams, ?_⟩
  ext z
  change Holds R.ϖ X (Sum.elim s z) ↔ Formula.Realize ((e.onFormula X).subst substParams) z
  have hz : (fun i => (substParams i).realize z) = Sum.elim s z := by
    funext i
    rcases i with a | b
    · exact Term.realize_constants
    · rfl
  unfold Formula.Realize
  rw [BoundedFormula.realize_subst, hz]
  exact (e.realize_onFormula (M := R.M) X (v := Sum.elim s z)).symm

private def nullSetDomain (R : HenRealization) {p q k : ℕ}
    (X : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (s : Fin p ⊕ Fin q → R.M) (hs : ∀ a, s a ∈ R.S.base) :
    GammaGroundDefSet R.hc R.S.toGammaGroundContext.base (rawMixedSpace k 0) := by
  let Q := rawMixedSpace (M := R.M) k 0
  let Y : Set Q.Carrier := {x | Holds R.ϖ X (Sum.elim s (mixedValues x))}
  refine GammaGroundDefSet.ofReal ⟨Y, ?_⟩
  change (R.S.base : Set R.M).Definable LRV (Q.preimage Y)
  have he : Q.preimage Y = Q.domain ∩ {z | Holds R.ϖ X (Sum.elim s z)} := by
    ext z
    constructor
    · rintro ⟨hz, hY⟩
      refine ⟨hz, ?_⟩
      change Holds R.ϖ X (Sum.elim s (mixedValues (Q.decode ⟨z, hz⟩))) at hY
      rw [show mixedValues (Q.decode ⟨z, hz⟩) = z from mixedValues_decode ⟨z, hz⟩] at hY
      exact hY
    · rintro ⟨hz, hX⟩
      refine ⟨hz, ?_⟩
      change Holds R.ϖ X (Sum.elim s (mixedValues (Q.decode ⟨z, hz⟩)))
      rw [mixedValues_decode]
      exact hX
  rw [he]
  exact (Q.domain_definable.mono (Set.empty_subset _)).inter
    (definable_pointed_fibre R X s hs)

private theorem small_vf_class (R : HenRealization) {k : ℕ} (W : VFCode.Obj R k)
    (h : DiamondIntegral.Section2.vfDimension W.domain.carrier < (k : WithBot ℕ)) :
    gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W =
      gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv
        (GammaGroundMeasuredVFData.empty R.hc R.S.toGammaGroundContext.base k) := by
  let C := R.S.toGammaGroundContext
  let E := GammaGroundMeasuredVFData.empty R.hc C.base k
  let S := GammaGroundDefSet.empty R.hc C.base (rawMixedSpace k W.arity)
  let f : GammaGroundMap S E.domain := GammaGroundMap.emptyTo E.domain
  have hbij : Function.Bijective f :=
    ⟨fun x => False.elim x.property, fun y => False.elim y.property⟩
  apply gammaGroundMeasuredVFSemiringClass_iso
  cases k with
  | zero =>
    have hzero : DiamondIntegral.Section2.vfDimension W.domain.carrier = ⊥ := by
      exact (WithBot.lt_zero_iff_eq_bot _).mp h
    have he : W.domain.carrier = ∅ :=
      (DiamondIntegral.Section2.vfDimension_eq_bot_iff _).mp hzero
    have hS : W.domain = S := by
      have eq_of_carrier (A B : GammaGroundDefSet R.hc C.base (rawMixedSpace 0 W.arity))
          (hAB : A.carrier = B.carrier) : A = B := by
        cases A
        cases B
        cases hAB
        rfl
      exact eq_of_carrier _ _ he
    change GammaGroundZeroMeasuredVFHom W E
    exact ⟨hS.symm ▸ (⟨f, hbij⟩ : GammaGroundBijection S E.domain),
      fun a => False.elim (show a.val ∈ (∅ : Set _) from he ▸ a.property)⟩
  | succ k =>
    let g : GammaGroundEssentialVFMap W.domain E.domain :=
      ⟨S, E.domain, Set.empty_subset _, Set.Subset.rfl,
        by simpa only [show (W.domain.sdiff S).carrier = W.domain.carrier from Set.sdiff_empty]
          using h,
        by
          rw [show (E.domain.sdiff E.domain).carrier = ∅ from Set.sdiff_self]
          change DiamondIntegral.Section2.vfDimension
            (∅ : Set (DiamondIntegral.Section2.Mixed R.M (k + 1) 0)) < _
          rw [DiamondIntegral.Section2.vfDimension_empty]
          exact WithBot.bot_lt_coe _,
        f, hbij⟩
    exact gammaGroundMeasuredOfRepresentative C.uncountable.le C.saturated C.small_real R.hv
      (Nat.zero_lt_succ k) ⟨g, fun a => False.elim a.property⟩

/-- **Corollary 4.16.** Let `X ⊆ B × VF^k` be a definable family of sets, given by a
quantifier-free formula, with `dim_VF(X_b) < k` for every `b ∈ B` (in every `𝕄 ⊨ HEN₀`,
`b ∈ B(𝕄)`; `dim_VF` is diamond-integral's `vfDimension`, `dim ∅ = −∞`). Then there is an `N`
such that `μ_L(X_b(L)) = 0` for all `L ∈ 𝔏` with `p_L > N` and all `b ∈ B(L)`. -/
theorem null_sets {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF)
    (X : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0))) (hX : X.IsQF)
    (hdim : ∀ (R : HenRealization) (s : Fin p ⊕ Fin q → R.M), IsSorted s →
      (∀ a, s a ∈ R.S.base) → Holds R.ϖ B s →
      DiamondIntegral.Section2.vfDimension
          {x : DiamondIntegral.Section2.Mixed R.M k 0 |
            Holds R.ϖ X (Sum.elim s (Sum.elim (fun i => (x.1 i).val) Fin.elim0))} <
        (k : WithBot ℕ)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c →
        haarPi L.carrier k {x | L.HoldsAt₂ X b c x Fin.elim0} = 0 := by
  let A : VFCode p q k := ⟨0, X, FormCode.zero⟩
  let E : VFCode p q k := ⟨0, ⊥, FormCode.zero⟩
  have hA : A.IsQF := ⟨hX, fun j => j.elim0⟩
  have hE : E.IsQF := ⟨BoundedFormula.isQF_bot, fun j => j.elim0⟩
  have hreal (R : HenRealization) (s : Fin p ⊕ Fin q → R.M) (hs : IsSorted s)
      (hmem : ∀ a, s a ∈ R.S.base) (hB' : Holds R.ϖ B s) :
      ∃ W W₂ : VFCode.Obj R k, A.Realizes R s W ∧ E.Realizes R s W₂ ∧
        gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W =
          gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W₂ := by
    let D := nullSetDomain R X s hmem
    let W : VFCode.Obj R k :=
      ⟨0, D, fun _ => Set.Subsingleton.finite (fun _ _ _ _ => Subsingleton.elim _ _),
        gammaGroundOneForm D⟩
    let W₂ : VFCode.Obj R k := GammaGroundMeasuredVFData.empty R.hc R.S.toGammaGroundContext.base k
    refine ⟨W, W₂, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ?_⟩
    · intro x t
      rfl
    · intro w
      exact ⟨Fin.elim0, fun j => j.elim0, by
        change gammaGroundFormValue (gammaGroundOneForm D) w =
          ∏ j : Fin 0, (Fin.elim0 j : Γ R.M)
        rw [gammaGroundOneForm_value, Fin.prod_univ_zero]⟩
    · intro x t
      exact Formula.realize_bot.symm
    · intro w
      exact False.elim w.property
    · apply small_vf_class
      have he : D.carrier =
          {x : DiamondIntegral.Section2.Mixed R.M k 0 |
            Holds R.ϖ X (Sum.elim s (Sum.elim (fun i => (x.1 i).val) Fin.elim0))} := by
        ext x
        change Holds R.ϖ X (Sum.elim s (mixedValues x)) ↔ _
        rw [show mixedValues x =
          Sum.elim (fun i => (x.1 i).val) Fin.elim0 from
          congrArg (Sum.elim fun i => (x.1 i).val) (Subsingleton.elim _ _)]
        rfl
      change DiamondIntegral.Section2.vfDimension D.carrier < (k : WithBot ℕ)
      rw [he]
      exact hdim R s hs hmem hB'
  obtain ⟨N, hN⟩ := change_of_variables B hB A E hA hE hreal
  refine ⟨N, fun L hp b c hb => ?_⟩
  have he := hN L hp b c hb
  rw [volL_no_rv A rfl, volL_no_rv E rfl] at he
  change (∫⁻ x in A.fibreL L b c Fin.elim0, qpowQ L.carrier (A.formL L b c x Fin.elim0)
      ∂(haarPi L.carrier k)) =
    ∫⁻ x in E.fibreL L b c Fin.elim0, qpowQ L.carrier (E.formL L b c x Fin.elim0)
      ∂(haarPi L.carrier k) at he
  have hzero (x : Fin k → L.carrier) (t : Fin 0 → L.RV) :
      A.formL L b c x t = 0 := Fin.sum_univ_zero (Fin.elim0 : Fin 0 → WithTop ℚ)
  have hfibre (t : Fin 0 → L.RV) : E.fibreL L b c t = ∅ := by
    ext x
    exact Formula.realize_bot
  simp only [hfibre, setLIntegral_empty, hzero] at he
  have hq : qpowQ L.carrier 0 = 1 := by
    simpa only [Int.cast_zero, WithTop.coe_zero, qpow_zero] using
      (qpowQ_coe_int (L := L.carrier) 0)
  rw [hq, setLIntegral_one] at he
  exact he

end SpecializingHK.PaperI.Section4
