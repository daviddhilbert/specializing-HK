import SpecializingHK.PaperIII.Section3.AfterProp37

/-!
# Paper III, §3.4: the regular distribution of an almost integrable function on a bounded range

"For an almost integrable function or a distribution that is not uniform, the argument applies to the restriction to
each bounded range of boxes and radii, but the bound `N` may depend on the range." For an almost integrable function
`h`, the boxes of a bounded range lie in the largest one, `|x| ≤ |e₁|` with `e₁ ∈ VF(𝕊_ϖ)`, where `h` is the one function
`h_{e₁}` over `𝕊_ϖ` (`almostInt_one_box_spec`). Here: on the cubes in that box with radii between `v(c₂)` and
`v(c₁) ≤ v(e₁)`, a function over `𝕊_ϖ` describing the regular distribution of `h` on the range (as given by its local
uniformity) specializes to the integrals of the specialization of `h_{e₁}` over the cubes (Proposition 3.7 (3) on the
range).
-/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language Filter MeasureTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat cube)
open scoped ENNReal
open SpecializingHK.PaperII.Section5.CertificateCodes
open UniformAux
open ACVFQE.Models.ConcreteValued (rvMap_eq rvZero_eq rvOne_eq le_inr vfNeg_eq vfAdd_eq value_one)
open private holds_and holds_not holds_iInf holds_le holds_rvEqZero holds_radius
  ptValue_rv ptValue_var ptValue_vfSub ptValue_rvOne
  from SpecializingHK.PaperI.Section4.Transfer
open private isQF_iInf from SpecializingHK.PaperI.Section4.Guards
open private vfAssign_one local_assign_one fibre_volL_finite
  from SpecializingHK.PaperIII.Section3.Fn
open private ballCosets_finite from SpecializingHK.PaperIII.Section3.KCC
open private formCode_relabel_valueL from SpecializingHK.PaperIII.Section3.KCCAux
open private bridge_four_families relabelParams_realizesIn spPsi_sub_eq_zero uniformInBoxL_iff
  valAt_mk_eq_irepSliceOmega irepSliceOmega irepRaw_eq_signed
  nonzeroFormula nonzeroFormula_isQF model_nonzeroFormula local_nonzeroFormula
  from SpecializingHK.PaperIII.Section3.Uniform
open private repTerm repSign repSign_spec signedRep_repTerm repLocal_eq_signed
  charSelect comp_charSelect selectedFibreCode selectedFibreCode_volL selectedFibreCode_realizesIn
  singletonAt holds_singletonAt
  from SpecializingHK.PaperIII.Section3.AfterProp37AuxRange

private theorem nonzero_of_IsSpecOf {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {ϖ : M} (hU : ModelsTheory ϖ ACVFpt) {a : VF M} (ha : a ≠ 0)
    {aL : ∀ L : PointedLocalField, L.carrier} (haL : IsSpecOf ϖ a aL) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → aL L ≠ 0 := by
  obtain ⟨φ, hφ, hφM, hφL⟩ := haL
  obtain ⟨N₀, hN₀⟩ := (eventually_largeP_iff _).mp hφL
  let y : Fin 1 ⊕ Fin 0 := Sum.inl 0
  let s : LRVpt.Formula (Fin 1 ⊕ Fin 0) := PtTerm.isVF (Term.var y)
  let ψ := s.imp (φ.imp (nonzeroFormula y))
  have hψ : ψ.IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF.imp
    (hφ.imp (nonzeroFormula_isQF y))
  have hsort {K : Type} [LRV.Structure K] {pt : K} (z : Fin 1 ⊕ Fin 0 → K) :
      Holds pt s z ↔ iVF (z y) := Formula.realize_rel₁
  have himp {K : Type} [LRV.Structure K] {pt : K} (z : Fin 1 ⊕ Fin 0 → K) :
      Holds pt ψ z ↔ (iVF (z y) → Holds pt φ z → Holds pt (nonzeroFormula y) z) := by
    simp only [Holds, ψ]
    change (Holds pt s z → Holds pt φ z → Holds pt (nonzeroFormula y) z) ↔ _
    rw [hsort]
    rfl
  have hM (z : Fin 1 ⊕ Fin 0 → M) : Holds ϖ ψ z := by
    refine (himp z).mpr fun hz hzφ => ?_
    let b : VF M := ⟨z y, hz⟩
    have hz' : z = vfAssign ![b] := by
      funext i
      rcases i with i | i
      · rw [Subsingleton.elim i 0]
        rfl
      · exact i.elim0
    have hb : b = a := (hφM b).mp (hz' ▸ hzφ)
    exact (model_nonzeroFormula ϖ z y b rfl).mpr (fun h => ha (hb.symm.trans h))
  obtain ⟨N₁, hN₁⟩ := (eventually_largeP_iff _).mp (AffineAux.eventually_holds hU hψ hM)
  refine ⟨max N₀ N₁, fun L hL => ?_⟩
  let z := L.assign ![aL L] Fin.elim0
  have hz : z y = Sum.inl (aL L) := rfl
  exact (local_nonzeroFormula L z y (aL L) hz).mp <|
    (himp z).mp (hN₁ L ((le_max_right _ _).trans_lt hL) z)
      (hz.symm ▸ ACVFQE.Models.ConcreteValued.vf_inl (vL L.carrier) (aL L))
      ((hN₀ L ((le_max_left _ _).trans_lt hL) (aL L)).mpr rfl)

private theorem auxParamFibreCode_zero_volL {m k : ℕ} (c : VFCode 0 0 (m + k))
    (L : PointedLocalField) (x : Fin m → L.carrier) :
    (auxParamFibreCode c).volL L (Fin.append Fin.elim0 x) Fin.elim0 =
      (fibreCode c).volL L x Fin.elim0 := by
  have hass (z : Fin k → L.carrier) (t : Fin c.m → L.RV) :
      (auxParamFibreCode c).assignL L (Fin.append Fin.elim0 x) Fin.elim0 z t ∘
        auxParamFibreVars 0 m k c.m =
      (fibreCode c).assignL L x Fin.elim0 z t ∘ fibreVars m k c.m := by
    funext u
    rcases u with (i | i) | (i | i)
    · exact i.elim0
    · exact i.elim0
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · change (auxParamFibreCode c).assignL L (Fin.append Fin.elim0 x) Fin.elim0 z t
            (auxParamFibreVars 0 m k c.m (Sum.inr (Sum.inl (Fin.castAdd k j)))) =
          (fibreCode c).assignL L x Fin.elim0 z t
            (fibreVars m k c.m (Sum.inr (Sum.inl (Fin.castAdd k j))))
        simp only [auxParamFibreVars, fibreVars, Sum.elim_inr, Sum.elim_inl, Fin.addCases_left]
        change Sum.inl (Fin.append Fin.elim0 x (Fin.natAdd 0 j)) = Sum.inl (x j)
        rw [Fin.append_right]
      · change (auxParamFibreCode c).assignL L (Fin.append Fin.elim0 x) Fin.elim0 z t
            (auxParamFibreVars 0 m k c.m (Sum.inr (Sum.inl (Fin.natAdd m j)))) =
          (fibreCode c).assignL L x Fin.elim0 z t
            (fibreVars m k c.m (Sum.inr (Sum.inl (Fin.natAdd m j))))
        simp only [auxParamFibreVars, fibreVars, Sum.elim_inr, Sum.elim_inl, Fin.addCases_right]
        rfl
    · rfl
  unfold VFCode.volL
  refine tsum_congr fun t => ?_
  have hset : (auxParamFibreCode c).fibreL L (Fin.append Fin.elim0 x) Fin.elim0 t =
      (fibreCode c).fibreL L x Fin.elim0 t := by
    ext z
    change Holds L.pt (c.dom.relabel _) _ ↔ Holds L.pt (c.dom.relabel _) _
    erw [AffineAux.holds_relabel, AffineAux.holds_relabel]
    exact (congrArg (Holds L.pt c.dom) (hass z t)).to_iff
  rw [hset]
  refine lintegral_congr fun z => congrArg (qpowQ L.carrier) ?_
  change (c.form.relabel _).valueL L _ = (c.form.relabel _).valueL L _
  erw [formCode_relabel_valueL, formCode_relabel_valueL]
  exact congrArg (c.form.valueL L) (hass z t)

private def distBallSelect (n : ℕ) (dIdx : Fin (6 + n)) :
    Fin ((0 + 2) + n) → Fin (6 + n) :=
  Fin.addCases
    (Fin.addCases Fin.elim0 (Fin.cases (Fin.castAdd n 0) (fun _ => dIdx)))
    (Fin.natAdd 6)

private theorem distBallSelect_eq {K : Type} {n : ℕ} (b : Fin (6 + n) → K) (dIdx : Fin (6 + n)) :
    b ∘ distBallSelect n dIdx =
      Fin.append (Fin.append Fin.elim0 ![b (Fin.castAdd n 0), b dIdx]) (b ∘ Fin.natAdd 6) := by
  funext u
  refine Fin.addCases (fun j => ?_) (fun j => ?_) u
  · refine Fin.addCases (fun l => l.elim0) (fun l => ?_) j
    fin_cases l <;> rfl
  · simp [distBallSelect]

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

set_option maxHeartbeats 2400000 in
include hU hS in
/-- **The regular distribution of an almost integrable function on a bounded range** of boxes and radii: `h_{e₁}` is
represented by `R₁`, and `R` represents a function over `𝕊_ϖ` of `(c, x)` that agrees with the pieces `(h.dist)_{c,e₁}`
for `v(c₂) ≤ v(c) ≤ v(c₁)`, where `v(c₁) ≤ v(e₁)` (the cubes lie in the box of `e₁`). Then, for `p_L` larger than a bound
depending on the range, the specialization of `R` at `(c, a)` is the integral of the specialization of `h_{e₁}` over the
cube `𝔬(a, v_L(c))`, for `a` in the box of `e₁` and `v_L(c)` in the range. -/
theorem almostInt_bounded_range_dist {n : ℕ} (h : AlmostInt (fourierSetting hc S) n)
    (e₁ c₁ c₂ : VF M) (he₁ : e₁ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁S : e₁.val ∈ (S.base : Set M)) (hc₁S : c₁.val ∈ (S.base : Set M)) (hc₂S : c₂.val ∈ (S.base : Set M))
    (hce : Valued.v c₁ ≤ Valued.v e₁)
    (F₁ : IRep (fourierSetting hc S) n) (R₁ : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hF₁ : (Submodule.Quotient.mk F₁ : IFn (fourierSetting hc S) n) =
      h.on (fourierSetting hc S) subset_rfl e₁ he₁ he₁S)
    (hR₁ : Quotient.mk _ R₁ = F₁.1)
    (F : IRep (fourierSetting hc S) (1 + n)) (R : Bounded.Rep (M := M) (S.base : Set M) (1 + (1 + n)))
    (hR : Quotient.mk _ R = F.1)
    (hF : ∀ (T : Setting M) (hST : ((fourierSetting hc S).C.base : Set M) ⊆ T.C.base)
      (c : VF M) (hc0 : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
      (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)),
      Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox e₁ x →
        valAt (ifnBc hST (Submodule.Quotient.mk F)) (Fin.append (fun _ : Fin 1 => c) x)
          (append_mem_base (fun _ => hcT) hx) =
        valAt (ifnBc (sce_le hST hcT (hST he₁S)) (h.dist.fam c e₁ hc0 he₁)) x hx)
    (e₁L c₁L c₂L : ∀ L : PointedLocalField, L.carrier)
    (he₁L : IsSpecOf ϖ e₁ e₁L) (hc₁L : IsSpecOf ϖ c₁ c₁L) (hc₂L : IsSpecOf ϖ c₂ c₂L) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : L.carrier, c ≠ 0 →
      vL L.carrier (c₂L L) ≤ vL L.carrier c → vL L.carrier c ≤ vL L.carrier (c₁L L) →
      ∀ a : Fin n → L.carrier, InBoxL (e₁L L) a →
        locC hc ϖ hU S hS R L ψ (Fin.append ![c] a) =
          ∫ x in cube L.carrier a (ordZ L.carrier c), locC hc ϖ hU S hS R₁ L ψ x ∂(dxMeasure L.carrier n) := by
  obtain ⟨Ne0, hNe0⟩ := nonzero_of_IsSpecOf hU he₁ he₁L
  obtain ⟨φe, hφe, hφeM, hφeL⟩ := he₁L
  obtain ⟨φ₁, hφ₁, hφ₁M, hφ₁L⟩ := hc₁L
  obtain ⟨φ₂, hφ₂, hφ₂M, hφ₂L⟩ := hc₂L
  obtain ⟨Ne, hNe⟩ := (eventually_largeP_iff _).mp (hφeL.and (hφ₁L.and hφ₂L))
  let t (i : Fin (6 + n)) : LRVpt.Term (Fin (6 + n) ⊕ Fin 0) := Term.var (Sum.inl i)
  let cI : Fin (6 + n) := Fin.castAdd n 0
  let eI : Fin (6 + n) := Fin.castAdd n 1
  let c₁I : Fin (6 + n) := Fin.castAdd n 2
  let c₂I : Fin (6 + n) := Fin.castAdd n 3
  let dI : Fin (6 + n) := Fin.castAdd n 4
  let d'I : Fin (6 + n) := Fin.castAdd n 5
  let aI : Fin n → Fin (6 + n) := Fin.natAdd 6
  let caI : Fin (1 + n) → Fin (6 + n) := charSelect cI aI
  let β₀ : LRVpt.Formula (Fin (6 + n) ⊕ Fin 0) :=
    (∼ ((PtTerm.rv (t cI)).equal PtTerm.rvZero)) ⊓
      ((PtTerm.le (PtTerm.rv (t cI)) (PtTerm.rv (t c₂I))) ⊓
        ((PtTerm.le (PtTerm.rv (t c₁I)) (PtTerm.rv (t cI))) ⊓
          ((Formula.iInf fun i : Fin n => PtTerm.le (PtTerm.rv (t eI)) (PtTerm.rv (t (aI i)))) ⊓
            PtTerm.le PtTerm.rvOne (PtTerm.rv (PtTerm.vfSub (t dI) (t d'I))))))
  let β : LRVpt.Formula (Fin (6 + n) ⊕ Fin 0) :=
    β₀ ⊓ (singletonAt φe eI ⊓ (singletonAt φ₁ c₁I ⊓ singletonAt φ₂ c₂I))
  have hβ₀ : β₀.IsQF := by
    dsimp only [β₀]
    refine .inf (.not (.of_isAtomic (.equal _ _))) (.inf (.of_isAtomic (.rel _ _))
      (.inf (.of_isAtomic (.rel _ _))
        (.inf (isQF_iInf _ fun _ => .of_isAtomic (.rel _ _)) (.of_isAtomic (.rel _ _)))))
  have hβ : β.IsQF := hβ₀.inf ((hφe.relabel _).inf ((hφ₁.relabel _).inf (hφ₂.relabel _)))
  have hβM (b : Fin (6 + n) → VF M) (hb : Holds ϖ β (vfAssign b)) :
      b cI ≠ 0 ∧ Valued.v c₂ ≤ Valued.v (b cI) ∧ Valued.v (b cI) ≤ Valued.v c₁ ∧
        InBox e₁ (fun i => b (aI i)) ∧ b dI - b d'I ∈ ooSet := by
    have hsem := (holds_and _ _ _).mp hb
    have hends := hsem.2
    simp only [holds_and, holds_singletonAt, vfAssign, Sum.elim_inl] at hends
    obtain ⟨hbe, hb₁, hb₂⟩ := hends
    have heq : b eI = e₁ := (hφeM _).mp (by simpa only [vfAssign_one] using hbe)
    have h₁ : b c₁I = c₁ := (hφ₁M _).mp (by simpa only [vfAssign_one] using hb₁)
    have h₂ : b c₂I = c₂ := (hφ₂M _).mp (by simpa only [vfAssign_one] using hb₂)
    have hs := hsem.1
    simp only [β₀, t, holds_and, holds_iInf, holds_le, ptValue_rv, ptValue_var,
      ptValue_rvOne, ptValue_vfSub, vfAssign, Sum.elim_inl] at hs
    obtain ⟨hc0, hlo, hhi, hbox, hdd⟩ := hs
    have hsub : iVFAdd (b dI).val (iVFNeg (b d'I).val) = (b dI - b d'I).val := by
      rw [sub_eq_add_neg]; rfl
    refine ⟨(holds_radius (vfAssign b) (Sum.inl cI) (b cI) rfl).mp hc0,
      h₂ ▸ (modelValued_compatible _ _).mp hlo, h₁ ▸ (modelValued_compatible _ _).mp hhi,
      heq ▸ (fun i => (modelValued_compatible _ _).mp (hbox i)), ?_⟩
    rw [hsub, ← SpecialTransformations.Milestone0.RVCalc.rv_one
      (show M ⊨ Axioms.ACVF from inferInstance)] at hdd
    exact (mem_ooSet_iff_v _).mpr ((modelValued_compatible _ (1 : VF M)).mp hdd |>.trans_eq (Valuation.map_one _))
  let k₁ := fun j => (repTerm R j).1
  let ε₁ := repSign R
  let X := fun j => (repTerm R j).2
  let k₂ := fun j => (repTerm R₁ j).1
  let ε₂ := repSign R₁
  let X₁ := fun j => (repTerm R₁ j).2
  let U (b : Fin (6 + n) → VF M) := ext0 (fourierSetting hc S) b
  let hadj₁ (b : Fin (6 + n) → VF M) (q : Fin (6 + n)) :
      Bounded.adjoinPt (S.base : Set M) (Fin.append ![b q] (b ∘ caI)) ⊆
        ((U b).C.base : Set M) :=
    adjoinPt_sub_base (base_subset_ext0 (fourierSetting hc S) b) (Fin.append ![b q] (b ∘ caI))
      (Fin.addCases
        (fun i => by
          rw [Subsingleton.elim i 0]
          simpa only [Fin.append_left, Matrix.cons_val_zero] using
            coord_mem_ext0 (S := fourierSetting hc S) b q)
        (fun i => by
          simpa only [Fin.append_right, Function.comp_apply] using
            coord_mem_ext0 (S := fourierSetting hc S) b (caI i)))
  let hadjD (b : Fin (6 + n) → VF M) (q : Fin (6 + n)) :=
    adjoinPt_sub_base (S := U b) subset_rfl ![b q]
      (fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b q)
  let A₁ (j : Fin (R.pos.length + R.neg.length)) :=
    selectedFibreCode (codeOf hc ϖ hU S hS (X j)) dI caI
  let A₁' (j : Fin (R.pos.length + R.neg.length)) :=
    selectedFibreCode (codeOf hc ϖ hU S hS (X j)) d'I caI
  let A₂ (j : Fin (R₁.pos.length + R₁.neg.length)) :=
    relabelParams (ballPintCode (codeOf hc ϖ hU S hS (X₁ j))) (Sum.map (distBallSelect n dI) id)
  let A₂' (j : Fin (R₁.pos.length + R₁.neg.length)) :=
    relabelParams (ballPintCode (codeOf hc ϖ hU S hS (X₁ j))) (Sum.map (distBallSelect n d'I) id)
  obtain ⟨N₀, hN₀⟩ := bridge_four_families hc ϖ hU S hS β hβ
    k₁ ε₁ (repSign_spec R) A₁ A₁'
    (fun j => relabelParams_qf (fibreCode_isQF _ (codeOf_spec hc ϖ hU S hS (X j)).1) _)
    (fun j => relabelParams_qf (fibreCode_isQF _ (codeOf_spec hc ϖ hU S hS (X j)).1) _)
    (fun j => n + k₂ j) ε₂ (repSign_spec R₁) A₂ A₂'
    (fun j => relabelParams_qf (ballPintCode_isQF (codeOf_spec hc ϖ hU S hS (X₁ j)).1) _)
    (fun j => relabelParams_qf (ballPintCode_isQF (codeOf_spec hc ϖ hU S hS (X₁ j)).1) _)
    (fun b _ j => Bounded.extObj (hadj₁ b dI) (Bounded.fibreObject (X j) (Fin.append ![b dI] (b ∘ caI))))
    (fun b _ j => Bounded.extObj (hadj₁ b d'I) (Bounded.fibreObject (X j) (Fin.append ![b d'I] (b ∘ caI))))
    (fun b hb j => Bounded.extObj (hadjD b dI) (Bounded.fibreObject
      (Bounded.permObj (finCongr (Nat.add_assoc 1 n (k₂ j)))
        (restrictBallObj (U b) (fun i => b (aI i)) (b cI) (hβM b hb).1
          (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI)
          (Bounded.extObj (base_subset_ext0 (fourierSetting hc S) b) (X₁ j))))
      ![b dI]))
    (fun b hb j => Bounded.extObj (hadjD b d'I) (Bounded.fibreObject
      (Bounded.permObj (finCongr (Nat.add_assoc 1 n (k₂ j)))
        (restrictBallObj (U b) (fun i => b (aI i)) (b cI) (hβM b hb).1
          (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI)
          (Bounded.extObj (base_subset_ext0 (fourierSetting hc S) b) (X₁ j))))
      ![b d'I]))
    (fun b _ j C hC => selectedFibreCode_realizesIn hc ϖ hU S hS b dI caI (X j) C hC)
    (fun b _ j C hC => selectedFibreCode_realizesIn hc ϖ hU S hS b d'I caI (X j) C hC)
    (fun b hb j C hC => by
      apply relabelParams_realizesIn
      have hsel : vfAssign b ∘ Sum.map (distBallSelect n dI) id =
          vfAssign (Fin.append (Fin.append (Fin.elim0 : Fin 0 → VF M) ![b cI, b dI]) (fun i => b (aI i))) := by
        change vfAssign b ∘ Sum.map (distBallSelect n dI) id =
          vfAssign (Fin.append (Fin.append Fin.elim0 ![b (Fin.castAdd n 0), b dI]) (b ∘ Fin.natAdd 6))
        rw [← distBallSelect_eq b dI]
        funext u; cases u with | inl l => rfl | inr l => exact l.elim0
      rw [hsel, Bounded.extObj_comp]
      refine ballPintCode_realizesIn hc ϖ (T := U b) (Fin.elim0 : Fin 0 → VF M) (b cI) (b dI)
        (fun i => b (aI i)) (hβM b hb).1 (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI)
        _ (codeOf hc ϖ hU S hS (X₁ j)) C ((hadjD b dI).trans hC) ?_
      have h0 : vfAssign (Fin.elim0 : Fin 0 → VF M) = noParams := by
        funext u; rcases u with u | u <;> exact u.elim0
      rw [h0]
      have hspec := (codeOf_spec hc ϖ hU S hS (X₁ j)).2
      exact ⟨hspec.arity, hspec.dom, fun w => hspec.form ⟨w.val, w.property⟩⟩)
    (fun b hb j C hC => by
      apply relabelParams_realizesIn
      have hsel : vfAssign b ∘ Sum.map (distBallSelect n d'I) id =
          vfAssign (Fin.append (Fin.append (Fin.elim0 : Fin 0 → VF M) ![b cI, b d'I]) (fun i => b (aI i))) := by
        change vfAssign b ∘ Sum.map (distBallSelect n d'I) id =
          vfAssign (Fin.append (Fin.append Fin.elim0 ![b (Fin.castAdd n 0), b d'I]) (b ∘ Fin.natAdd 6))
        rw [← distBallSelect_eq b d'I]
        funext u; cases u with | inl l => rfl | inr l => exact l.elim0
      rw [hsel, Bounded.extObj_comp]
      refine ballPintCode_realizesIn hc ϖ (T := U b) (Fin.elim0 : Fin 0 → VF M) (b cI) (b d'I)
        (fun i => b (aI i)) (hβM b hb).1 (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI)
        _ (codeOf hc ϖ hU S hS (X₁ j)) C ((hadjD b d'I).trans hC) ?_
      have h0 : vfAssign (Fin.elim0 : Fin 0 → VF M) = noParams := by
        funext u; rcases u with u | u <;> exact u.elim0
      rw [h0]
      have hspec := (codeOf_spec hc ϖ hU S hS (X₁ j)).2
      exact ⟨hspec.arity, hspec.dom, fun w => hspec.form ⟨w.val, w.property⟩⟩)
    (fun b hb => by
      obtain ⟨hc0, hlo, hhi, hbox, hdd⟩ := hβM b hb
      have hSU := base_subset_ext0 (fourierSetting hc S) b
      have hvalF := hF (U b) hSU (b cI) hc0 (coord_mem_ext0 _ cI) (fun i => b (aI i))
        (fun i => coord_mem_ext0 _ (aI i)) hlo hhi hbox
      have hvalD := almostInt_val_dist_anyBox h (U b) hSU (fun i => b (aI i))
        (fun i => coord_mem_ext0 _ (aI i)) (b cI) e₁ e₁ hc0 he₁ he₁
        (coord_mem_ext0 _ cI) (hSU he₁S) (hSU he₁S) hbox hbox (hhi.trans hce)
      have hon : h.on (U b) hSU e₁ he₁ (hSU he₁S) = ifnBc hSU (Submodule.Quotient.mk F₁) := by
        rw [hF₁]
        unfold AlmostInt.on
        rw [FourierSection5.Bdd.ifnBc_ifnBc]
      have hca : Fin.append (fun _ : Fin 1 => b cI) (fun i => b (aI i)) = b ∘ caI := by
        rw [comp_charSelect]
        congr 1
        funext i; fin_cases i; rfl
      have heqKCC :
          valAt (ifnBc hSU (Submodule.Quotient.mk F)) (b ∘ caI)
            (fun i => coord_mem_ext0 (S := fourierSetting hc S) b (caI i)) =
          integralIFn (U b) n (mulIFn (U b) n
            (indBall (U b) (fun i => b (aI i)) (b cI) hc0
              (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI))
            (ifnBc hSU (Submodule.Quotient.mk F₁))) := by
        have h1 : valAt (ifnBc hSU (Submodule.Quotient.mk F)) (b ∘ caI)
            (fun i => coord_mem_ext0 (S := fourierSetting hc S) b (caI i)) =
            valAt (ifnBc hSU (Submodule.Quotient.mk F))
              (Fin.append (fun _ : Fin 1 => b cI) (fun i => b (aI i)))
              (append_mem_base (fun _ => coord_mem_ext0 (S := fourierSetting hc S) b cI)
                (fun i => coord_mem_ext0 (S := fourierSetting hc S) b (aI i))) := by
          congr 1; exact hca.symm
        rw [h1, hvalF, ← hon]
        exact hvalD
      have hrepF : F.1 = Quotient.mk _ (signedRep k₁ ε₁ X) := by
        simp only [k₁, ε₁, X, signedRep_repTerm, hR]
      have hrep₁ : F₁.1 = Quotient.mk _ (auxSignedRep k₂ ε₂ X₁) := by
        change F₁.1 = Quotient.mk _ (signedRep k₂ ε₂ X₁)
        simp only [k₂, ε₂, X₁, signedRep_repTerm, hR₁]
      obtain ⟨Grep, hG1, hG2⟩ := irep_restrictBall hSU F₁ k₂ ε₂ X₁ (repSign_spec R₁) hrep₁
        (fun i => b (aI i)) (b cI) hc0 (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI)
      rw [valAt_mk_eq_irepSliceOmega, ← hG2, integralIFn_mk] at heqKCC
      have hd_mem : ∀ i : Fin 1, (![b dI] i).val ∈ ((U b).C.base : Set M) :=
        fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 _ dI
      have hd'_mem : ∀ i : Fin 1, (![b d'I] i).val ∈ ((U b).C.base : Set M) :=
        fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 _ d'I
      have hvalEq := valU_eq_of_kcc_eq _ _ heqKCC ![b dI] ![b d'I] hd_mem hd'_mem hdd
      have hL (q : Fin (6 + n)) (hq : ∀ i : Fin 1, (![b q] i).val ∈ ((U b).C.base : Set M)) :
          valU (irepSliceOmega F (b ∘ caI) hSU
            (fun i => coord_mem_ext0 (S := fourierSetting hc S) b (caI i))) ![b q] hq =
          ∑ j, (ε₁ j : KR (U b)) * Bounded.toKRC hc (ModelValueGroup M) _
            (Bounded.cls hc (Bounded.extObj (hadj₁ b q)
              (Bounded.fibreObject (X j) (Fin.append ![b q] (b ∘ caI))))) := by
        unfold valU
        rw [irepRaw_eq_signed F (b ∘ caI) hSU
          (fun i => coord_mem_ext0 (S := fourierSetting hc S) b (caI i)) ![b q] hq
          k₁ ε₁ X (repSign_spec R) hrepF]
        simp only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls]
        rfl
      rw [hL dI hd_mem, hL d'I hd'_mem,
        valU_leb_signedRep Grep k₂ ε₂ _ (repSign_spec R₁) hG1 ![b dI] hd_mem,
        valU_leb_signedRep Grep k₂ ε₂ _ (repSign_spec R₁) hG1 ![b d'I] hd'_mem] at hvalEq
      exact hvalEq)
  obtain ⟨m₁, N₁, hN₁⟩ := KCCAux.support_radius_spec hc ϖ hU S hS R
  obtain ⟨m₂, N₂, hN₂⟩ := KCCAux.support_radius_spec hc ϖ hU S hS R₁
  have hfin_each (j : Fin (R₁.pos.length + R₁.neg.length)) :=
    fibre_volL_finite hc ϖ hU S hS (X₁ j) (codeOf hc ϖ hU S hS (X₁ j))
      (codeOf_spec hc ϖ hU S hS (X₁ j)).1 (codeOf_spec hc ϖ hU S hS (X₁ j)).2
  choose N₃_each hN₃_each using hfin_each
  let N₃ := Finset.univ.sup N₃_each
  let bounds : Fin 6 → ℕ := ![Ne0, Ne, N₀, N₁, N₂, N₃]
  refine ⟨Finset.univ.sup bounds, fun L hL ψ hψ c hc0 hc₂ hc₁ a hae => ?_⟩
  have hlarge (i : Fin 6) : bounds i < L.p :=
    (Finset.le_sup (f := bounds) (Finset.mem_univ i)).trans_lt hL
  have he0 : e₁L L ≠ 0 := hNe0 L (hlarge 0)
  obtain ⟨heL, h₁L, h₂L⟩ := hNe L (hlarge 1)
  have hL0 : N₀ < L.p := hlarge 2
  have hL1 : N₁ < L.p := hlarge 3
  have hL2 : N₂ < L.p := hlarge 4
  have hL3 (j : Fin (R₁.pos.length + R₁.neg.length)) : N₃_each j < L.p :=
    (Finset.le_sup (f := N₃_each) (Finset.mem_univ j)).trans_lt (hlarge 5)
  let S₂ : Finset (L.carrier ⧸ mmSub L.carrier) :=
    (ballCosets_finite (K := L.carrier) (m₂ * SpecializingHK.PaperIII.Section3.eL L)).toFinset
  have hS₂_supp : ∀ x ∈ cube L.carrier a (ordZ L.carrier c),
      ∀ q : L.carrier ⧸ mmSub L.carrier, q ∉ S₂ →
        repLocal hc ϖ hU S hS R₁ L (Fin.append ![Quotient.out q] x) = 0 := by
    intro x _ q hq
    have hnot : ¬ (((m₂ * SpecializingHK.PaperIII.Section3.eL L : ℤ) : WithTop ℤ) <
        ord L.carrier (Quotient.out q)) := by
      intro hlt
      exact hq ((Set.Finite.mem_toFinset _).mpr hlt)
    exact hN₂ L hL2 _ ⟨Fin.castAdd n 0, by
      simpa only [Fin.append_left, Matrix.cons_val_zero] using hnot⟩
  have hbL_of (d v : L.carrier) (hv : vL L.carrier v ≤ 1) :
      L.HoldsAt β (Fin.append ![c, e₁L L, c₁L L, c₂L L, d + v, d] a) Fin.elim0 := by
    let b : Fin (6 + n) → L.carrier := Fin.append ![c, e₁L L, c₁L L, c₂L L, d + v, d] a
    have hbc : b cI = c := by simp [b, cI, Fin.append_left]
    have hbe : b eI = e₁L L := by simp [b, eI, Fin.append_left]
    have hbc₁ : b c₁I = c₁L L := by simp [b, c₁I, Fin.append_left]
    have hbc₂ : b c₂I = c₂L L := by simp [b, c₂I, Fin.append_left]
    have hbd : b dI = d + v := by simp [b, dI, Fin.append_left]
    have hbd' : b d'I = d := by simp [b, d'I, Fin.append_left]
    have hpt : (fun i => b (aI i)) = a := funext (Fin.append_right _ a)
    change Holds L.pt β (L.assign b Fin.elim0)
    refine (holds_and _ _ _).mpr ⟨?_, ?_⟩
    · simp only [β₀, t, holds_and, holds_not, holds_iInf, holds_le, holds_rvEqZero, ptValue_rv,
        ptValue_var, ptValue_rvOne, ptValue_vfSub, PointedLocalField.assign, mixedAssign,
        Sum.elim_inl, rvMap_eq, rvZero_eq, rvOne_eq, le_inr, vfNeg_eq, vfAdd_eq,
        _root_.RVCalc.vrv_rv, _root_.RVCalc.rv_eq_none_iff, Sum.inr.injEq, value_one,
        ← sub_eq_add_neg, hbc, hbe, hbc₁, hbc₂, hbd, hbd']
      refine ⟨hc0, hc₂, hc₁,
        fun i => by rw [congrFun hpt i]; exact ((uniformInBoxL_iff he0 a).mp hae) i, ?_⟩
      rw [add_sub_cancel_left]
      exact hv
    · simp only [holds_and, holds_singletonAt, PointedLocalField.assign, mixedAssign, Sum.elim_inl,
        hbe, hbc₁, hbc₂]
      refine ⟨?_, ?_, ?_⟩
      · rw [← local_assign_one L (e₁L L)]; exact (heL _).mpr rfl
      · rw [← local_assign_one L (c₁L L)]; exact (h₁L _).mpr rfl
      · rw [← local_assign_one L (c₂L L)]; exact (h₂L _).mpr rfl
  have hA2_vol (j : Fin (R₁.pos.length + R₁.neg.length)) (d v : L.carrier) :
      (A₂ j).volL L (Fin.append ![c, e₁L L, c₁L L, c₂L L, d + v, d] a) Fin.elim0 =
        (ballPintCode (codeOf hc ϖ hU S hS (X₁ j))).volL L
          (Fin.append (Fin.append Fin.elim0 ![c, d + v]) a) Fin.elim0 := by
    dsimp only [A₂]
    apply relabelParams_vol
    have hcomp : Fin.append ![c, e₁L L, c₁L L, c₂L L, d + v, d] a ∘ distBallSelect n dI =
        Fin.append (Fin.append Fin.elim0 ![c, d + v]) a := by
      rw [distBallSelect_eq]
      have hpt : Fin.append ![c, e₁L L, c₁L L, c₂L L, d + v, d] a ∘ Fin.natAdd 6 = a :=
        funext (Fin.append_right _ a)
      rw [hpt]
      congr 1
    rw [← hcomp]
    funext u; cases u with | inl l => rfl | inr l => exact l.elim0
  have hA2'_vol (j : Fin (R₁.pos.length + R₁.neg.length)) (d v : L.carrier) :
      (A₂' j).volL L (Fin.append ![c, e₁L L, c₁L L, c₂L L, d + v, d] a) Fin.elim0 =
        (ballPintCode (codeOf hc ϖ hU S hS (X₁ j))).volL L
          (Fin.append (Fin.append Fin.elim0 ![c, d]) a) Fin.elim0 := by
    dsimp only [A₂']
    apply relabelParams_vol
    have hcomp : Fin.append ![c, e₁L L, c₁L L, c₂L L, d + v, d] a ∘ distBallSelect n d'I =
        Fin.append (Fin.append Fin.elim0 ![c, d]) a := by
      rw [distBallSelect_eq]
      have hpt : Fin.append ![c, e₁L L, c₁L L, c₂L L, d + v, d] a ∘ Fin.natAdd 6 = a :=
        funext (Fin.append_right _ a)
      rw [hpt]
      congr 1
    rw [← hcomp]
    funext u; cases u with | inl l => rfl | inr l => exact l.elim0
  have hint_d (d : L.carrier) :
      IntegrableOn (fun x => repLocal hc ϖ hU S hS R₁ L (Fin.append ![d] x))
        (cube L.carrier a (ordZ L.carrier c)) (dxMeasure L.carrier n) ∧
      ∫ x in cube L.carrier a (ordZ L.carrier c),
          repLocal hc ϖ hU S hS R₁ L (Fin.append ![d] x) ∂(dxMeasure L.carrier n) =
        ∑ j, (ε₂ j : ℝ) * qInvSqrt L.carrier ^ (n + k₂ j) *
          ((ballPintCode (codeOf hc ϖ hU S hS (X₁ j))).volL L
            (Fin.append (Fin.append Fin.elim0 ![c, d]) a) Fin.elim0).toReal := by
    have hbridge := hN₀ L hL0 (Fin.append ![c, e₁L L, c₁L L, c₂L L, d + 0, d] a)
      (hbL_of d 0 (by simp [zero_le]))
    have hterm (j : Fin (R₁.pos.length + R₁.neg.length)) :=
      ballPintCode_integrable (codeOf hc ϖ hU S hS (X₁ j))
        (codeOf_spec hc ϖ hU S hS (X₁ j)).1 L Fin.elim0 hc0 d a
        (by rw [← hA2'_vol j d 0]; exact hbridge.1.2.2.2 j)
        (fun x _ => by
          rw [auxParamFibreCode_zero_volL]
          exact hN₃_each j L (hL3 j) (Fin.append ![d] x))
    simp_rw [auxParamFibreCode_zero_volL] at hterm
    have hfun : (fun x => repLocal hc ϖ hU S hS R₁ L (Fin.append ![d] x)) =
        fun x => ∑ j, (ε₂ j : ℝ) * (qInvSqrt L.carrier ^ k₂ j *
          ((fibreCode (codeOf hc ϖ hU S hS (X₁ j))).volL L (Fin.append ![d] x) Fin.elim0).toReal) := by
      funext x
      rw [repLocal_eq_signed hc ϖ hU S hS R₁]
      rfl
    rw [hfun]
    refine ⟨?_, ?_⟩
    · exact integrable_finsetSum Finset.univ fun j _ => (hterm j).1.const_mul (ε₂ j : ℝ)
    · rw [integral_finsetSum Finset.univ (fun j _ => (hterm j).1.const_mul (ε₂ j : ℝ))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, (hterm j).2, mul_assoc]
  have hRHS := integral_spPsi_eq_spPsi_integral L.carrier ψ
    (measurableSet_cube L.carrier a (ordZ L.carrier c))
    (fun d x => repLocal hc ϖ hU S hS R₁ L (Fin.append ![d] x))
    S₂ hS₂_supp (fun q _ => (hint_d (Quotient.out q)).1)
  change spPsi (fun d => repLocal hc ϖ hU S hS R L (Fin.append ![d] (Fin.append ![c] a))) ψ =
    ∫ x in cube L.carrier a (ordZ L.carrier c),
      spPsi (fun d => repLocal hc ϖ hU S hS R₁ L (Fin.append ![d] x)) ψ ∂(dxMeasure L.carrier n)
  rw [hRHS.1]
  have hfin₁ : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out q] (Fin.append ![c] a))).Finite :=
    (ballCosets_finite (K := L.carrier) (m₁ * SpecializingHK.PaperIII.Section3.eL L)).subset fun q hq => by
      by_contra hnot
      rw [Set.mem_ofPred_eq] at hnot
      exact hq (hN₁ L hL1 _ ⟨Fin.castAdd (1 + n) 0, by
        simpa only [Fin.append_left, Matrix.cons_val_zero] using hnot⟩)
  refine spPsi_sub_eq_zero hfin₁ hRHS.2 (fun d v hv => ?_) hψ
  let b : Fin (6 + n) → L.carrier := Fin.append ![c, e₁L L, c₁L L, c₂L L, d + v, d] a
  have hbc : b cI = c := by simp [b, cI, Fin.append_left]
  have hbd : b dI = d + v := by simp [b, dI, Fin.append_left]
  have hbd' : b d'I = d := by simp [b, d'I, Fin.append_left]
  have hpt : b ∘ aI = a := funext (Fin.append_right _ a)
  have hcaL : b ∘ caI = Fin.append ![c] a := by
    rw [comp_charSelect, hbc, hpt]
  have hbr := (hN₀ L hL0 b (hbL_of d v hv)).2
  simp_rw [A₁, A₁', selectedFibreCode_volL, hbd, hbd', hcaL] at hbr
  change ∑ j, (ε₁ j : ℝ) * qInvSqrt L.carrier ^ k₁ j *
      ((fibreCode (codeOf hc ϖ hU S hS (X j))).volL L
        (Fin.append ![d + v] (Fin.append ![c] a)) Fin.elim0).toReal -
      ∑ j, (ε₂ j : ℝ) * qInvSqrt L.carrier ^ (n + k₂ j) *
        ((A₂ j).volL L (Fin.append ![c, e₁L L, c₁L L, c₂L L, d + v, d] a) Fin.elim0).toReal =
    ∑ j, (ε₁ j : ℝ) * qInvSqrt L.carrier ^ k₁ j *
      ((fibreCode (codeOf hc ϖ hU S hS (X j))).volL L
        (Fin.append ![d] (Fin.append ![c] a)) Fin.elim0).toReal -
      ∑ j, (ε₂ j : ℝ) * qInvSqrt L.carrier ^ (n + k₂ j) *
        ((A₂' j).volL L (Fin.append ![c, e₁L L, c₁L L, c₂L L, d + v, d] a) Fin.elim0).toReal at hbr
  simp_rw [hA2_vol, hA2'_vol] at hbr
  rw [(hint_d (d + v)).2, (hint_d d).2]
  simpa only [repLocal_eq_signed hc ϖ hU S hS R, homLocal, ← mul_assoc, k₁, ε₁, X] using hbr

end Pointed

end SpecializingHK.PaperIII.Section3
