import SpecializingHK.PaperIII.Section3.AfterProp37AuxRange

/-!
# Coherence on a bounded range

A bounded representative determines a family by taking its fibres at the radius coordinate.
The guarded coherence identity transfers for this family on the chosen box and radius interval.
-/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language Filter MeasureTheory
open scoped ENNReal Pointwise
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi cube)
open SpecializingHK.PaperII.Section5.CertificateCodes
open UniformAux
open ACVFQE.Models.ConcreteValued (rvMap_eq rvZero_eq rvOne_eq le_inr vfNeg_eq vfAdd_eq value_one)
open private holds_and holds_not holds_iInf holds_le holds_rvEqZero holds_radius
  ptValue_rv ptValue_var ptValue_vfSub ptValue_rvOne from SpecializingHK.PaperI.Section4.Transfer
open private isQF_iInf from SpecializingHK.PaperI.Section4.Guards
open private vfAssign_one local_assign_one from SpecializingHK.PaperIII.Section3.Fn
open private nonzeroUniformParam nonzeroUniformParam_qf nonzeroUniformParam_model nonzeroUniformParam_local
  familyFibreSupport_bound_eventually familyFibreVol_finite_eventually
  relabelParams_realizesIn bridge_four_families
  familyLocalCoeff distFibreCode distFibreCode_isQF distFibreCode_realizesIn distFibreCode_volL
  uniformInBoxL_iff auxParamFibreCode_eq spPsi_sub_eq_zero
  valAt_mk_eq_irepSliceOmega irepSliceOmega irepRaw_eq_signed
  from SpecializingHK.PaperIII.Section3.Uniform

open private pullVFCode pullVFCode_isQF pullVFCode_realizes_permObj fibreCode_pullVFCode_assignL
  formCode_relabel_valueL fibreVars_assignL from SpecializingHK.PaperIII.Section3.KCCAux
open private repTerm repSign repSign_spec signedRep_repTerm repLocal_eq_signed
  singletonAt holds_singletonAt from SpecializingHK.PaperIII.Section3.AfterProp37AuxRange

private def radiusFirst (n k : ℕ) : Fin ((1 + (1 + n)) + k) ≃ Fin (1 + ((1 + n) + k)) :=
  (liftEquiv (frontEquiv 1 n) k).trans (finCongr (Nat.add_assoc 1 (1 + n) k))

private def radiusCode {n k : ℕ} (c : VFCode 0 0 ((1 + (1 + n)) + k)) :
    VFCode 1 0 ((1 + n) + k) :=
  fibreCode (pullVFCode (radiusFirst n k) c)

private theorem radiusCode_isQF {n k : ℕ} {c : VFCode 0 0 ((1 + (1 + n)) + k)} (hc : c.IsQF) :
    (radiusCode c).IsQF := fibreCode_isQF _ (pullVFCode_isQF _ hc)

private theorem append_radiusFirst {K : Type} {n k : ℕ} (c d : K) (x : Fin n → K) (z : Fin k → K) :
    Fin.append ![c] (Fin.append (Fin.append ![d] x) z) ∘ radiusFirst n k =
      Fin.append (Fin.append ![d] (Fin.append ![c] x)) z := by
  have hassoc : Fin.append ![c] (Fin.append (Fin.append ![d] x) z) ∘
      finCongr (Nat.add_assoc 1 (1 + n) k) = Fin.append (Fin.append ![c] (Fin.append ![d] x)) z := by
    exact (Fin.append_assoc ![c] (Fin.append ![d] x) z).symm
  change (Fin.append ![c] (Fin.append (Fin.append ![d] x) z) ∘
    finCongr (Nat.add_assoc 1 (1 + n) k)) ∘ liftEquiv (frontEquiv 1 n) k = _
  rw [hassoc, append_liftEquiv, append_frontEquiv]

private theorem radiusCode_volL {n k : ℕ} (A : VFCode 0 0 ((1 + (1 + n)) + k))
    (L : PointedLocalField) (c d : L.carrier) (x : Fin n → L.carrier) :
    (paramFibreCode (radiusCode A)).volL L (Fin.append ![c] (Fin.append ![d] x)) Fin.elim0 =
      (fibreCode A).volL L (Fin.append ![d] (Fin.append ![c] x)) Fin.elim0 := by
  let p := Fin.append ![c] (Fin.append ![d] x)
  let q := Fin.append ![d] (Fin.append ![c] x)
  have hass (z : Fin k → L.carrier) (t : Fin A.m → L.RV) :
      (((paramFibreCode (radiusCode A)).assignL L p Fin.elim0 z t ∘
        paramFibreVars 1 (1 + n) k A.m) ∘ fibreVars 1 ((1 + n) + k) A.m) ∘
        Sum.map id (Sum.map (radiusFirst n k) id) =
      (fibreCode A).assignL L q Fin.elim0 z t ∘ fibreVars (1 + (1 + n)) k A.m := by
    have hsplit : (paramFibreCode (radiusCode A)).assignL L p Fin.elim0 z t ∘
        paramFibreVars 1 (1 + n) k A.m =
        (radiusCode A).assignL L ![c] Fin.elim0 (Fin.append (Fin.append ![d] x) z) t := by
      funext i
      rcases i with (i | i) | (i | i)
      · change Sum.inl (p (Fin.castAdd (1 + n) i)) = Sum.inl (![c] i)
        simp only [p, Fin.append_left]
      · exact i.elim0
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · have hvar : paramFibreVars 1 (1 + n) k A.m (Sum.inr (Sum.inl (Fin.castAdd k j))) =
              Sum.inl (Sum.inl (Fin.natAdd 1 j)) := by
            simp only [paramFibreVars, Sum.elim_inr, Sum.elim_inl, Fin.addCases_left]
          erw [Function.comp_apply, hvar]
          change Sum.inl (p (Fin.natAdd 1 j)) =
            Sum.inl (Fin.append (Fin.append ![d] x) z (Fin.castAdd k j))
          simp only [p, Fin.append_right, Fin.append_left]
        · have hvar : paramFibreVars 1 (1 + n) k A.m
              (Sum.inr (Sum.inl (Fin.natAdd (1 + n) j))) =
              Sum.inr (Sum.inl j) := by
            simp only [paramFibreVars, Sum.elim_inr, Sum.elim_inl, Fin.addCases_right]
          erw [Function.comp_apply, hvar]
          change Sum.inl (z j) =
            Sum.inl (Fin.append (Fin.append ![d] x) z (Fin.natAdd (1 + n) j))
          rw [Fin.append_right]
      · rfl
    rw [hsplit]
    change ((fibreCode (pullVFCode (radiusFirst n k) A)).assignL L ![c] Fin.elim0
       (Fin.append (Fin.append ![d] x) z) t ∘ fibreVars 1 ((1 + n) + k) A.m) ∘ _ = _
    erw [fibreCode_pullVFCode_assignL, append_radiusFirst, fibreVars_assignL]
    rfl
  unfold VFCode.volL
  refine tsum_congr fun t => ?_
  have hset : (paramFibreCode (radiusCode A)).fibreL L p Fin.elim0 t =
      (fibreCode A).fibreL L q Fin.elim0 t := by
    ext z
    change Holds L.pt (((A.dom.relabel _).relabel _).relabel _) _ ↔
      Holds L.pt (A.dom.relabel _) _
    erw [AffineAux.holds_relabel, AffineAux.holds_relabel, AffineAux.holds_relabel,
      AffineAux.holds_relabel]
    exact (congrArg (Holds L.pt A.dom) (hass z t)).to_iff
  rw [hset]
  refine lintegral_congr fun z => congrArg (qpowQ L.carrier) ?_
  change (((A.form.relabel _).relabel _).relabel _).valueL L _ = (A.form.relabel _).valueL L _
  erw [formCode_relabel_valueL, formCode_relabel_valueL, formCode_relabel_valueL,
    formCode_relabel_valueL]
  exact congrArg (A.form.valueL L) (hass z t)

private theorem fibreRep_signedRep {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {S : Setting M} {n r : ℕ} (F : S.Fun (1 + (1 + n))) (a : Fin 1 → VF M)
    (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (i : Fin r) → VFObject (S.C.base : Set M) ((1 + (1 + n)) + k i))
    (hF : F = Quotient.mk _ (signedRep k ε X)) :
    fibreRep S F a = Quotient.mk _ (signedRep k ε
      (fun i => (S.reduce.sliceHom a (reindexHom (S := S) (frontEquiv 1 n) ⟨k i, X i⟩)).2)) := by
  rw [hF]
  change Quotient.mk _ (S.reduce.sliceRep a (reindexRep (S := S) (frontEquiv 1 n) (signedRep k ε X))) = _
  apply congrArg (Quotient.mk _)
  simp only [Setting.sliceRep, reindexRep, signedRep, List.map_filterMap]
  congr 1 <;> erw [List.map_filterMap] <;> apply List.filterMap_congr <;> intro i hi <;> by_cases h : ε i = 1 <;>
    simp [h, reindexHom, Setting.sliceHom] <;> rfl

private theorem rangeCoh_fibre {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {S : Setting M} {n : ℕ} (D : Dist S n) (F : IRep S (1 + n)) (e c₁ c₂ : VF M)
    (he : e ≠ 0) (heS : e.val ∈ (S.C.base : Set M))
    (hF : ∀ (U : Setting M) (hSU : (S.C.base : Set M) ⊆ U.C.base) (b : VF M) (hb : b ≠ 0)
      (hbU : b.val ∈ (U.C.base : Set M)) (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)),
      Valued.v c₂ ≤ Valued.v b → Valued.v b ≤ Valued.v c₁ → InBox e x →
        valAt (ifnBc hSU (Submodule.Quotient.mk F)) (Fin.append (fun _ => b) x)
          (fun i => Fin.addCases (fun _ => by simpa [Fin.append_left] using hbU)
            (fun j => by simpa [Fin.append_right] using hx j) i) =
          valAt (ifnBc (sce_le hSU hbU (hSU heS)) (D.fam b e hb he)) x hx)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (c c' : VF M) (hc : c ≠ 0) (hc' : c' ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (hc'T : c'.val ∈ (T.C.base : Set M)) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (h₂ : Valued.v c₂ ≤ Valued.v c') (hcc : Valued.v c' ≤ Valued.v c)
    (h₁ : Valued.v c ≤ Valued.v c₁) (hbox : InBox e a) (hce : Valued.v c ≤ Valued.v e) :
    toKCC T (oPow' T n c' hc' hc'T) *
        valAt (ifnBc hST (Submodule.Quotient.mk F)) (Fin.append (fun _ => c) a)
          (fun i => Fin.addCases (fun _ => by simpa [Fin.append_left] using hcT)
            (fun j => by simpa [Fin.append_right] using ha j) i) =
      integralIFn T n (mulIFn T n (indBall T a c hc ha hcT)
        (ifnBc (sbox_le hST hc'T) (fibreIFn F (fun _ : Fin 1 => c')))) := by
  have hmul : mulIFn T n (indBall T a c hc ha hcT)
        (ifnBc (sbox_le hST hc'T) (fibreIFn F (fun _ : Fin 1 => c'))) =
      mulIFn T n (indBall T a c hc ha hcT)
        (ifnBc (sce_le hST hc'T (hST heS)) (D.fam c' e hc' he)) := by
    refine ifn_ext_valAt fun x => ?_
    let U := ext0 T x
    have hTU : (T.C.base : Set M) ⊆ U.C.base := base_subset_ext0 T x
    have hx : ∀ i, (x i).val ∈ (U.C.base : Set M) := coord_mem_ext0 x
    rw [ifnBc_mulIFn, ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn, ifnBc_indBall]
    by_cases hxa : ∀ i, Valued.v (x i - a i) < Valued.v c
    · have hxbox : InBox e x :=
        by_contra fun hout => AlmostInt.ballInBox hbox hce x hout hxa
      rw [FourierSection5.Bdd.ifnBc_ifnBc, FourierSection5.Bdd.ifnBc_ifnBc, valAt_fibreIFn]
      exact congrArg (_ * ·) (hF U (hST.trans hTU) c' hc' (hTU hc'T) x hx h₂ (hcc.trans h₁) hxbox)
    · rw [valAt_indBall_not_mem _ _ _ _ _ _ _ hxa, zero_mul, zero_mul]
  rw [hmul, hF T hST c hc hcT a ha (h₂.trans hcc) h₁ hbox]
  exact D.coh T hST c c' e hc hc' he hcT hc'T (hST heS) a ha hcc hbox hce


section Pointed
variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

private theorem radiusCode_realizes {n : ℕ} (X : Bounded.HomRep (S.base : Set M) (1 + (1 + n)))
    (a : Fin 1 → VF M) (C : DiamondIntegral.Section3.GammaGroundContext M)
    (hC : ((ext0 (fourierSetting hc S) a).C.base : Set M) ⊆ (C.real : Set M)) :
    (radiusCode (codeOf hc ϖ hU S hS X.2)).RealizesIn hc C.base ϖ (vfAssign a)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC
        (((fourierSetting hc S).reduce.sliceHom a (reindexHom (S := fourierSetting hc S)
          (frontEquiv 1 n) X)).2))) := by
  unfold radiusCode
  have hperm : Bounded.permObj (finCongr (Nat.add_assoc 1 (1 + n) X.1))
      (Bounded.permObj (liftEquiv (frontEquiv 1 n) X.1) X.2) =
        Bounded.permObj (radiusFirst n X.1) X.2 := by
    exact Bounded.permObj_trans _ _ _
  change (fibreCode (pullVFCode (radiusFirst n X.1) (codeOf hc ϖ hU S hS X.2))).RealizesIn
    hc C.base ϖ (vfAssign a) (Corollary727.forgetMVF C hc
      (Bounded.extObj hC (Bounded.extObj _ (Bounded.fibreObject
        (Bounded.permObj (finCongr (Nat.add_assoc 1 (1 + n) X.1))
          (Bounded.permObj (liftEquiv (frontEquiv 1 n) X.1) X.2)) a))))
  rw [hperm]
  erw [Bounded.extObj_comp]
  exact fibreCode_realizes hc ϖ S _ _ (pullVFCode_realizes_permObj hc ϖ S _ X.2 _
    (codeOf_spec hc ϖ hU S hS X.2).2) a C _

private theorem rangeFamilySupport_bound_eventually {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {n : ℕ} (H : KCCFamily 2 n)
    (V : ∀ c e : VF M, IFn (sce (fourierSetting hc S) c e) n)
    (hH : ∀ c e : VF M, c ≠ 0 → e ≠ 0 →
      H.RepresentsAt hc ϖ ![c, e] (sce (fourierSetting hc S) c e) (V c e)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c e : L.carrier, c ≠ 0 → e ≠ 0 →
      ∃ u : L.carrier, ∀ (x : Fin n → L.carrier) (d : L.carrier),
        ¬ vL L.carrier d ≤ vL L.carrier u → familyLocalCoeff H L ![c, e] x d = 0 := by
  let β : LRVpt.Formula (Fin 2 ⊕ Fin 0) :=
    nonzeroUniformParam (0 : Fin 2) ⊓ nonzeroUniformParam (1 : Fin 2)
  have hβ : β.IsQF := (nonzeroUniformParam_qf _).inf (nonzeroUniformParam_qf _)
  have hcert (i : Fin H.r) := familyFibreSupport_bound_eventually hc ϖ hU S hS β hβ
    (H.code i) (H.qf i) (by
      intro b hb V hV hbV
      obtain ⟨hb0, hb1⟩ := (holds_and _ _ _).mp hb
      have hc0 : b 0 ≠ 0 := (nonzeroUniformParam_model ϖ b 0).mp hb0
      have he0 : b 1 ≠ 0 := (nonzeroUniformParam_model ϖ b 1).mp hb1
      obtain ⟨X, _, _, _, hcode⟩ := hH (b 0) (b 1) hc0 he0
      have hST : ((fourierSetting hc S).C.base : Set M) ⊆ (fourierSetting hc V).C.base := by
        rw [fourierSetting_base, fourierSetting_base]; exact hV
      have hbc : (b 0).val ∈ ((fourierSetting hc V).C.base : Set M) := by
        rw [fourierSetting_base]; exact hbV 0
      have hbe : (b 1).val ∈ ((fourierSetting hc V).C.base : Set M) := by
        rw [fourierSetting_base]; exact hbV 1
      have hsub := sce_le hST hbc hbe
      have hsub' : ((sce (fourierSetting hc S) (b 0) (b 1)).C.base : Set M) ⊆
          (V.toGammaGroundContext.real : Set M) := by
        rwa [fourierSetting_base] at hsub
      have hb' : ![b 0, b 1] = b := by funext j; fin_cases j <;> rfl
      refine ⟨Bounded.extObj hsub' (X i), ?_⟩
      rw [← congrArg vfAssign hb']
      exact hcode i V.toGammaGroundContext hsub')
  choose N hN using hcert
  refine ⟨Finset.univ.sup N, fun L hL c e hc0 he0 => ?_⟩
  have hβL : L.HoldsAt β ![c, e] Fin.elim0 :=
    (holds_and _ _ _).mpr ⟨(nonzeroUniformParam_local L ![c, e] 0).mpr hc0,
      (nonzeroUniformParam_local L ![c, e] 1).mpr he0⟩
  have hui (i : Fin H.r) := hN i L ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans_lt hL) ![c, e] hβL
  choose ui hui using hui
  let U : Option (Fin H.r) → L.carrier := fun o => o.elim 1 ui
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun o => vL L.carrier (U o))
    ⟨none, Finset.mem_univ _⟩
  refine ⟨U j, fun x d hd => ?_⟩
  unfold familyLocalCoeff
  refine Finset.sum_eq_zero fun i _ => ?_
  have hdi : ¬ vL L.carrier d ≤ vL L.carrier (ui i) := fun hle =>
    hd (hle.trans (hj (some i) (Finset.mem_univ _)))
  rw [hui i x d hdi, mul_zero]

private theorem rangeFamilyVol_finite_eventually {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {n : ℕ} (H : KCCFamily 2 n)
    (V : ∀ c e : VF M, IFn (sce (fourierSetting hc S) c e) n)
    (hH : ∀ c e : VF M, c ≠ 0 → e ≠ 0 →
      H.RepresentsAt hc ϖ ![c, e] (sce (fourierSetting hc S) c e) (V c e)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c e : L.carrier, c ≠ 0 → e ≠ 0 →
      ∀ (i : Fin H.r) (d : L.carrier) (x : Fin n → L.carrier),
        (paramFibreCode (H.code i)).volL L (Fin.append ![c, e] (Fin.append ![d] x)) Fin.elim0 < ⊤ := by
  let β : LRVpt.Formula (Fin 2 ⊕ Fin 0) :=
    nonzeroUniformParam (0 : Fin 2) ⊓ nonzeroUniformParam (1 : Fin 2)
  have hβ : β.IsQF := (nonzeroUniformParam_qf _).inf (nonzeroUniformParam_qf _)
  have hi (i : Fin H.r) := familyFibreVol_finite_eventually hc ϖ hU S hS β hβ
    (H.code i) (H.qf i) (by
      intro b hb
      obtain ⟨hb0, hb1⟩ := (holds_and _ _ _).mp hb
      have hc0 : b 0 ≠ 0 := (nonzeroUniformParam_model ϖ b 0).mp hb0
      have he0 : b 1 ≠ 0 := (nonzeroUniformParam_model ϖ b 1).mp hb1
      obtain ⟨X, _, _, _, hcode⟩ := hH (b 0) (b 1) hc0 he0
      have hb' : ![b 0, b 1] = b := by funext j; fin_cases j <;> rfl
      have hsub : ((sce (fourierSetting hc S) (b 0) (b 1)).C.base : Set M) ⊆
          ((ext0 (fourierSetting hc S) b).C.base : Set M) :=
        sce_le (base_subset_ext0 _ b) (coord_mem_ext0 _ 0) (coord_mem_ext0 _ 1)
      refine ⟨Bounded.extObj hsub (X i), fun C hC => ?_⟩
      rw [Bounded.extObj_comp, ← congrArg vfAssign hb']
      exact hcode i C (hsub.trans hC))
  choose N hN using hi
  exact ⟨Finset.univ.sup N, fun L hL c e hc0 he0 i d x =>
    hN i L ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans_lt hL) ![c, e]
      ((holds_and _ _ _).mpr ⟨(nonzeroUniformParam_local L ![c, e] 0).mpr hc0,
        (nonzeroUniformParam_local L ![c, e] 1).mpr he0⟩) d x⟩

private def rangeBallSelect (n : ℕ) (dIdx : Fin (7 + n)) :
    Fin ((2 + 2) + n) → Fin (7 + n) :=
  Fin.addCases
    (Fin.addCases
      (Fin.cases (Fin.castAdd n 1) (fun _ => Fin.castAdd n 2))
      (Fin.cases (Fin.castAdd n 0) (fun _ => dIdx)))
    (Fin.natAdd 7)

private theorem rangeBallSelect_eq {K : Type} {n : ℕ} (b : Fin (7 + n) → K) (dIdx : Fin (7 + n)) :
    b ∘ rangeBallSelect n dIdx =
      Fin.append (Fin.append ![b (Fin.castAdd n 1), b (Fin.castAdd n 2)]
        ![b (Fin.castAdd n 0), b dIdx]) (b ∘ Fin.natAdd 7) := by
  funext u
  refine Fin.addCases (fun j => ?_) (fun j => ?_) u
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> (fin_cases l <;> rfl)
  · simp [rangeBallSelect]

set_option maxHeartbeats 3200000 in
include hU hS in
/-- Specialization of `Dist.coh`:
`((dxMeasure n (cube 0 (ordZ c'))).toReal : ℂ) * H.loc L ψ ![c, eL L] a = ∫ x in cube a (ordZ c), H.loc L ψ ![c', eL L] x ∂dx`. -/
private theorem rangeCohLoc_eventually {n : ℕ} (H : KCCFamily 2 n)
    (V : ∀ c e : VF M, IFn (sce (fourierSetting hc S) c e) n)
    (hH : ∀ c e : VF M, c ≠ 0 → e ≠ 0 →
      H.RepresentsAt hc ϖ ![c, e] (sce (fourierSetting hc S) c e) (V c e))
    (e c₁ c₂ : VF M) (eL c₁L c₂L : ∀ L : PointedLocalField, L.carrier)
    (heSpec : IsSpecOf ϖ e eL) (h₁Spec : IsSpecOf ϖ c₁ c₁L) (h₂Spec : IsSpecOf ϖ c₂ c₂L)
    (hCoh : ∀ (T : Setting M) (hST : ((fourierSetting hc S).C.base : Set M) ⊆ T.C.base)
      (c c' : VF M) (hc : c ≠ 0) (hc' : c' ≠ 0)
      (hcT : c.val ∈ (T.C.base : Set M)) (hc'T : c'.val ∈ (T.C.base : Set M))
      (heT : e.val ∈ (T.C.base : Set M)) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)),
      Valued.v c₂ ≤ Valued.v c' → Valued.v c' ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ →
      InBox e a → Valued.v c ≤ Valued.v e →
      toKCC T (oPow' T n c' hc' hc'T) * valAt (ifnBc (sce_le hST hcT heT) (V c e)) a ha =
        integralIFn T n (mulIFn T n (indBall T a c hc ha hcT) (ifnBc (sce_le hST hc'T heT) (V c' e)))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
      ∀ (c c' : L.carrier) (a : Fin n → L.carrier),
        c ≠ 0 → c' ≠ 0 → eL L ≠ 0 →
        vL L.carrier (c₂L L) ≤ vL L.carrier c' → vL L.carrier c ≤ vL L.carrier (c₁L L) →
        vL L.carrier c' ≤ vL L.carrier c → vL L.carrier c ≤ vL L.carrier (eL L) → InBoxL (eL L) a →
        ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c'))).toReal : ℂ) *
          H.loc L ψ ![c, eL L] a =
        ∫ x in cube L.carrier a (ordZ L.carrier c), H.loc L ψ ![c', eL L] x ∂(dxMeasure L.carrier n) := by
  obtain ⟨φe, hφe, hφeM, hφeL⟩ := heSpec
  obtain ⟨φ₁, hφ₁, hφ₁M, hφ₁L⟩ := h₁Spec
  obtain ⟨φ₂, hφ₂, hφ₂M, hφ₂L⟩ := h₂Spec
  obtain ⟨Ne, hNe⟩ := (eventually_largeP_iff _).mp (hφeL.and (hφ₁L.and hφ₂L))
  let t (i : Fin (7 + n)) : LRVpt.Term (Fin (7 + n) ⊕ Fin 0) := Term.var (Sum.inl i)
  let cI : Fin (7 + n) := Fin.castAdd n 0
  let c'I : Fin (7 + n) := Fin.castAdd n 1
  let eI : Fin (7 + n) := Fin.castAdd n 2
  let dI : Fin (7 + n) := Fin.castAdd n 3
  let d'I : Fin (7 + n) := Fin.castAdd n 4
  let c₁I : Fin (7 + n) := Fin.castAdd n 5
  let c₂I : Fin (7 + n) := Fin.castAdd n 6
  let aI : Fin n → Fin (7 + n) := Fin.natAdd 7
  let geom : LRVpt.Formula (Fin (7 + n) ⊕ Fin 0) :=
    (∼ ((PtTerm.rv (t cI)).equal PtTerm.rvZero)) ⊓
      ((∼ ((PtTerm.rv (t c'I)).equal PtTerm.rvZero)) ⊓
        ((∼ ((PtTerm.rv (t eI)).equal PtTerm.rvZero)) ⊓
          ((PtTerm.le (PtTerm.rv (t cI)) (PtTerm.rv (t c'I))) ⊓
            ((PtTerm.le (PtTerm.rv (t eI)) (PtTerm.rv (t cI))) ⊓
              ((Formula.iInf fun i : Fin n => PtTerm.le (PtTerm.rv (t eI)) (PtTerm.rv (t (aI i)))) ⊓
                PtTerm.le PtTerm.rvOne (PtTerm.rv (PtTerm.vfSub (t dI) (t d'I))))))))
  have hgeom : geom.IsQF := by
    dsimp only [geom]
    refine .inf (.not (.of_isAtomic (.equal _ _))) (.inf (.not (.of_isAtomic (.equal _ _)))
      (.inf (.not (.of_isAtomic (.equal _ _))) (.inf (.of_isAtomic (.rel _ _))
        (.inf (.of_isAtomic (.rel _ _)) (.inf (isQF_iInf _ fun _ => (.of_isAtomic (.rel _ _)))
          (.of_isAtomic (.rel _ _)))))))
  let ranges := (singletonAt φe eI) ⊓ ((singletonAt φ₁ c₁I) ⊓ ((singletonAt φ₂ c₂I) ⊓
    ((PtTerm.le (PtTerm.rv (t c'I)) (PtTerm.rv (t c₂I))) ⊓
      (PtTerm.le (PtTerm.rv (t c₁I)) (PtTerm.rv (t cI))))))
  let β := geom ⊓ ranges
  have hβ : β.IsQF := hgeom.inf ((isQF_relabel hφe _).inf ((isQF_relabel hφ₁ _).inf
    ((isQF_relabel hφ₂ _).inf ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
      (BoundedFormula.IsAtomic.rel _ _).isQF))))
  have hrangesM (b : Fin (7 + n) → VF M) (hb : Holds ϖ β (vfAssign b)) :
      b eI = e ∧ Valued.v c₂ ≤ Valued.v (b c'I) ∧ Valued.v (b cI) ≤ Valued.v c₁ := by
    have hr := ((holds_and _ _ _).mp hb).2
    simp only [ranges, t, holds_and, holds_singletonAt, holds_le, ptValue_rv, ptValue_var,
      vfAssign, Sum.elim_inl] at hr
    have he := (hφeM (b eI)).mp (by rw [vfAssign_one]; exact hr.1)
    have h₁ := (hφ₁M (b c₁I)).mp (by rw [vfAssign_one]; exact hr.2.1)
    have h₂ := (hφ₂M (b c₂I)).mp (by rw [vfAssign_one]; exact hr.2.2.1)
    exact ⟨he, h₂ ▸ (modelValued_compatible _ _).mp hr.2.2.2.1,
      h₁ ▸ (modelValued_compatible _ _).mp hr.2.2.2.2⟩
  have hβM (b : Fin (7 + n) → VF M) (hb' : Holds ϖ β (vfAssign b)) :
      b cI ≠ 0 ∧ b c'I ≠ 0 ∧ b eI ≠ 0 ∧ Valued.v (b c'I) ≤ Valued.v (b cI) ∧
      Valued.v (b cI) ≤ Valued.v (b eI) ∧ InBox (b eI) (fun i => b (aI i)) ∧
      b dI - b d'I ∈ ooSet := by
    have hb := ((holds_and _ _ _).mp hb').1
    simp only [geom, t, holds_and, holds_iInf, holds_le, ptValue_rv, ptValue_var, ptValue_rvOne,
      ptValue_vfSub, vfAssign, Sum.elim_inl] at hb
    have hs : iVFAdd (b dI).val (iVFNeg (b d'I).val) = (b dI - b d'I).val := by
      rw [sub_eq_add_neg]; rfl
    refine ⟨(holds_radius (vfAssign b) (Sum.inl cI) (b cI) rfl).mp hb.1,
      (holds_radius (vfAssign b) (Sum.inl c'I) (b c'I) rfl).mp hb.2.1,
      (holds_radius (vfAssign b) (Sum.inl eI) (b eI) rfl).mp hb.2.2.1,
      (modelValued_compatible (b c'I) (b cI)).mp hb.2.2.2.1,
      (modelValued_compatible (b cI) (b eI)).mp hb.2.2.2.2.1,
      fun i => (modelValued_compatible _ _).mp (hb.2.2.2.2.2.1 i), ?_⟩
    have hdd := hb.2.2.2.2.2.2
    rw [hs, ← SpecialTransformations.Milestone0.RVCalc.rv_one
      (show M ⊨ Axioms.ACVF from inferInstance)] at hdd
    exact (mem_ooSet_iff_v _).mpr ((modelValued_compatible _ (1 : VF M)).mp hdd |>.trans_eq (Valuation.map_one _))
  unfold KCCFamily.RepresentsAt at hH
  choose X F hF hrep hreal using hH
  let U (b : Fin (7 + n) → VF M) := ext0 (fourierSetting hc S) b
  let hce₁ (b : Fin (7 + n) → VF M) :=
    sce_le (base_subset_ext0 (fourierSetting hc S) b) (coord_mem_ext0 _ cI) (coord_mem_ext0 _ eI)
  let hce₂ (b : Fin (7 + n) → VF M) :=
    sce_le (base_subset_ext0 (fourierSetting hc S) b) (coord_mem_ext0 _ c'I) (coord_mem_ext0 _ eI)
  let hadj₁ (b : Fin (7 + n) → VF M) (q : Fin (7 + n)) :=
    adjoinPt_sub_base (hce₁ b) (Fin.append ![b q] (fun i => b (aI i)))
      (Fin.addCases (fun i => by rw [Subsingleton.elim i 0]; simpa [Fin.append_left] using coord_mem_ext0 (S := fourierSetting hc S) b q)
        (fun i => by simpa [Fin.append_right] using coord_mem_ext0 (S := fourierSetting hc S) b (aI i)))
  let hadjD (b : Fin (7 + n) → VF M) (q : Fin (7 + n)) :=
    adjoinPt_sub_base (S := U b) subset_rfl ![b q]
      (fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b q)
  let A₁ (j : Fin H.r) := mulOPowCode n c'I (distFibreCode (H.code j) cI eI dI aI)
  let A₁' (j : Fin H.r) := mulOPowCode n c'I (distFibreCode (H.code j) cI eI d'I aI)
  let A₂ (j : Fin H.r) := relabelParams (ballPintCode (H.code j)) (Sum.map (rangeBallSelect n dI) id)
  let A₂' (j : Fin H.r) := relabelParams (ballPintCode (H.code j)) (Sum.map (rangeBallSelect n d'I) id)
  obtain ⟨N₀, hN₀⟩ := bridge_four_families hc ϖ hU S hS β hβ
    (fun j => n + H.k j) H.ε H.hε A₁ A₁'
    (fun j => mulOPowCode_isQF n c'I (distFibreCode_isQF (H.qf j) _ _ _ _))
    (fun j => mulOPowCode_isQF n c'I (distFibreCode_isQF (H.qf j) _ _ _ _))
    (fun j => n + H.k j) H.ε H.hε A₂ A₂'
    (fun j => relabelParams_qf (ballPintCode_isQF (H.qf j)) _)
    (fun j => relabelParams_qf (ballPintCode_isQF (H.qf j)) _)
    (fun b hb j => DiamondProduct.VFObject.product hc
      (oPowObj (U b) n (b c'I) (hβM b hb).2.1 (coord_mem_ext0 _ c'I))
      (Bounded.extObj (hadj₁ b dI) (Bounded.fibreObject
        (X (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.2.1 j) (Fin.append ![b dI] (fun i => b (aI i))))))
    (fun b hb j => DiamondProduct.VFObject.product hc
      (oPowObj (U b) n (b c'I) (hβM b hb).2.1 (coord_mem_ext0 _ c'I))
      (Bounded.extObj (hadj₁ b d'I) (Bounded.fibreObject
        (X (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.2.1 j) (Fin.append ![b d'I] (fun i => b (aI i))))))
    (fun b hb j => Bounded.extObj (hadjD b dI) (Bounded.fibreObject
      (Bounded.permObj (finCongr (Nat.add_assoc 1 n (H.k j)))
        (restrictBallObj (U b) (fun i => b (aI i)) (b cI) (hβM b hb).1
          (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI)
          (Bounded.extObj (hce₂ b) (X (b c'I) (b eI) (hβM b hb).2.1 (hβM b hb).2.2.1 j))))
      ![b dI]))
    (fun b hb j => Bounded.extObj (hadjD b d'I) (Bounded.fibreObject
      (Bounded.permObj (finCongr (Nat.add_assoc 1 n (H.k j)))
        (restrictBallObj (U b) (fun i => b (aI i)) (b cI) (hβM b hb).1
          (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI)
          (Bounded.extObj (hce₂ b) (X (b c'I) (b eI) (hβM b hb).2.1 (hβM b hb).2.2.1 j))))
      ![b d'I]))
    (fun b hb j C hC => mulOPowCode_realizesIn hc ϖ (U b) n c'I b (hβM b hb).2.1
      (coord_mem_ext0 _ c'I) _ _ C hC
      (distFibreCode_realizesIn hc ϖ S b cI eI dI aI _ (H.code j) C hC
        (hreal _ _ (hβM b hb).1 (hβM b hb).2.2.1 j)))
    (fun b hb j C hC => mulOPowCode_realizesIn hc ϖ (U b) n c'I b (hβM b hb).2.1
      (coord_mem_ext0 _ c'I) _ _ C hC
      (distFibreCode_realizesIn hc ϖ S b cI eI d'I aI _ (H.code j) C hC
        (hreal _ _ (hβM b hb).1 (hβM b hb).2.2.1 j)))
    (fun b hb j C hC => by
      apply relabelParams_realizesIn
      have hsel : vfAssign b ∘ Sum.map (rangeBallSelect n dI) id =
          vfAssign (Fin.append (Fin.append ![b c'I, b eI] ![b cI, b dI]) (fun i => b (aI i))) := by
        change vfAssign b ∘ Sum.map (rangeBallSelect n dI) id =
          vfAssign (Fin.append (Fin.append ![b (Fin.castAdd n 1), b (Fin.castAdd n 2)]
            ![b (Fin.castAdd n 0), b dI]) (b ∘ Fin.natAdd 7))
        rw [← rangeBallSelect_eq b dI]
        funext u; cases u with | inl l => rfl | inr l => exact l.elim0
      rw [hsel, Bounded.extObj_comp]
      exact ballPintCode_realizesIn hc ϖ (T := U b) ![b c'I, b eI] (b cI) (b dI) (fun i => b (aI i))
        (hβM b hb).1 (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI) _ (H.code j) C
        ((hadjD b dI).trans hC) (by
          rw [Bounded.extObj_comp]
          exact hreal (b c'I) (b eI) (hβM b hb).2.1 (hβM b hb).2.2.1 j C
            ((hce₂ b).trans ((Bounded.subset_adjoinPt _ _).trans ((hadjD b dI).trans hC)))))
    (fun b hb j C hC => by
      apply relabelParams_realizesIn
      have hsel : vfAssign b ∘ Sum.map (rangeBallSelect n d'I) id =
          vfAssign (Fin.append (Fin.append ![b c'I, b eI] ![b cI, b d'I]) (fun i => b (aI i))) := by
        change vfAssign b ∘ Sum.map (rangeBallSelect n d'I) id =
          vfAssign (Fin.append (Fin.append ![b (Fin.castAdd n 1), b (Fin.castAdd n 2)]
            ![b (Fin.castAdd n 0), b d'I]) (b ∘ Fin.natAdd 7))
        rw [← rangeBallSelect_eq b d'I]
        funext u; cases u with | inl l => rfl | inr l => exact l.elim0
      rw [hsel, Bounded.extObj_comp]
      exact ballPintCode_realizesIn hc ϖ (T := U b) ![b c'I, b eI] (b cI) (b d'I) (fun i => b (aI i))
        (hβM b hb).1 (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI) _ (H.code j) C
        ((hadjD b d'I).trans hC) (by
          rw [Bounded.extObj_comp]
          exact hreal (b c'I) (b eI) (hβM b hb).2.1 (hβM b hb).2.2.1 j C
            ((hce₂ b).trans ((Bounded.subset_adjoinPt _ _).trans ((hadjD b d'I).trans hC)))))
    (fun b hb => by
      have hm := hβM b hb
      obtain ⟨heq, h₂, h₁⟩ := hrangesM b hb
      have hCohAt (ee : VF M) (hEq : ee = e) (hmem : ee.val ∈ ((U b).C.base : Set M))
          (hbox : InBox ee (fun i => b (aI i))) (hce : Valued.v (b cI) ≤ Valued.v ee) :
          toKCC (U b) (oPow' (U b) n (b c'I) hm.2.1 (coord_mem_ext0 _ c'I)) *
            valAt (ifnBc (sce_le (base_subset_ext0 _ b) (coord_mem_ext0 _ cI) hmem) (V (b cI) ee))
              (fun i => b (aI i)) (fun i => coord_mem_ext0 _ (aI i)) =
          integralIFn (U b) n (mulIFn (U b) n (indBall (U b) (fun i => b (aI i)) (b cI) hm.1
            (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI))
            (ifnBc (sce_le (base_subset_ext0 _ b) (coord_mem_ext0 _ c'I) hmem) (V (b c'I) ee))) := by
        subst ee
        exact hCoh (U b) (base_subset_ext0 _ b) (b cI) (b c'I) hm.1 hm.2.1
          (coord_mem_ext0 _ cI) (coord_mem_ext0 _ c'I) hmem
          (fun i => b (aI i)) (fun i => coord_mem_ext0 _ (aI i)) h₂ hm.2.2.2.1 h₁ hbox hce
      have hcoh := hCohAt (b eI) heq (coord_mem_ext0 _ eI) hm.2.2.2.2.2.1 hm.2.2.2.2.1
      rw [← hF (b cI) (b eI) hm.1 hm.2.2.1, ← hF (b c'I) (b eI) hm.2.1 hm.2.2.1] at hcoh
      obtain ⟨Grep, hG1, hG2⟩ := irep_restrictBall (hce₂ b) (F (b c'I) (b eI) hm.2.1 hm.2.2.1)
        H.k H.ε (X _ _ hm.2.1 hm.2.2.1) H.hε (hrep _ _ hm.2.1 hm.2.2.1)
        (fun i => b (aI i)) (b cI) hm.1 (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI)
      rw [valAt_mk_eq_irepSliceOmega, ← hG2, integralIFn_mk] at hcoh
      have hmk : Ideal.Quotient.mk (fnVOIdeal (U b))
          (algebraMap (KR (U b)) (FnOmega (U b)) (oPow' (U b) n (b c'I) hm.2.1 (coord_mem_ext0 _ c'I)) *
            irepSliceOmega (F (b cI) (b eI) hm.1 hm.2.2.1) (fun i => b (aI i)) (hce₁ b)
              (fun i => coord_mem_ext0 _ (aI i))) =
          Ideal.Quotient.mk (fnVOIdeal (U b)) ⟨leb Grep.1, leb_inv Grep.2⟩ := by
        simpa only [toKCC, RingHom.comp_apply, map_mul] using hcoh
      have hd_mem : ∀ i : Fin 1, (![b dI] i).val ∈ ((U b).C.base : Set M) :=
        fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 _ dI
      have hd'_mem : ∀ i : Fin 1, (![b d'I] i).val ∈ ((U b).C.base : Set M) :=
        fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 _ d'I
      have hvalEq := valU_eq_of_kcc_eq _ _ hmk ![b dI] ![b d'I] hd_mem hd'_mem hm.2.2.2.2.2.2
      have hL (q : Fin (7 + n)) (hq : ∀ i : Fin 1, (![b q] i).val ∈ ((U b).C.base : Set M)) :
          valU (irepSliceOmega (F (b cI) (b eI) hm.1 hm.2.2.1) (fun i => b (aI i)) (hce₁ b)
            (fun i => coord_mem_ext0 _ (aI i))) ![b q] hq =
          ∑ j, (H.ε j : KR (U b)) * Bounded.toKRC hc (ModelValueGroup M) _
            (Bounded.cls hc (Bounded.extObj (hadj₁ b q)
              (Bounded.fibreObject (X (b cI) (b eI) hm.1 hm.2.2.1 j)
                (Fin.append ![b q] (fun i => b (aI i)))))) := by
        unfold valU
        rw [irepRaw_eq_signed (F _ _ hm.1 hm.2.2.1) (fun i => b (aI i)) (hce₁ b)
          (fun i => coord_mem_ext0 _ (aI i)) ![b q] hq H.k H.ε (X _ _ hm.1 hm.2.2.1) H.hε
          (hrep _ _ hm.1 hm.2.2.1)]
        simp only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls]
      rw [valU_smul_oPow _ (b c'I) hm.2.1 (coord_mem_ext0 _ c'I) ![b dI] hd_mem _ _ _ (hL dI hd_mem),
        valU_smul_oPow _ (b c'I) hm.2.1 (coord_mem_ext0 _ c'I) ![b d'I] hd'_mem _ _ _ (hL d'I hd'_mem),
        valU_leb_signedRep Grep H.k H.ε _ H.hε hG1 ![b dI] hd_mem,
        valU_leb_signedRep Grep H.k H.ε _ H.hε hG1 ![b d'I] hd'_mem] at hvalEq
      exact hvalEq)
  obtain ⟨N₁, hN₁⟩ := rangeFamilySupport_bound_eventually hc ϖ hU S hS H V (fun c e hc he => ⟨_, _, hF c e hc he, hrep c e hc he, hreal c e hc he⟩)
  obtain ⟨N₂, hN₂⟩ := rangeFamilyVol_finite_eventually hc ϖ hU S hS H V (fun c e hc he => ⟨_, _, hF c e hc he, hrep c e hc he, hreal c e hc he⟩)
  refine ⟨max Ne (max N₀ (max N₁ N₂)), fun L hL ψ hψ c c' a hc0 hc'0 he0 hc₂ hc₁ hcc' hce hae => ?_⟩
  let e := eL L
  have hLeft : max N₀ (max N₁ N₂) < L.p := (le_max_right _ _).trans_lt hL
  have hL0 : N₀ < L.p := (le_max_left _ _).trans_lt hLeft
  have hL1 : N₁ < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hLeft
  have hL2 : N₂ < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hLeft
  obtain ⟨heL, h₁L, h₂L⟩ := hNe L ((le_max_left _ _).trans_lt hL)
  obtain ⟨u₁, hu₁⟩ := hN₁ L hL1 c e hc0 he0
  obtain ⟨u₂, hu₂⟩ := hN₁ L hL1 c' e hc'0 he0
  let S₂ : Finset (L.carrier ⧸ mmSub L.carrier) := (closedBall_cosets_finite u₂).toFinset
  have hS₂_supp : ∀ x ∈ cube L.carrier a (ordZ L.carrier c),
      ∀ q : L.carrier ⧸ mmSub L.carrier, q ∉ S₂ → familyLocalCoeff H L ![c', e] x (Quotient.out q) = 0 := by
    intro x _ q hq
    apply hu₂ x (Quotient.out q)
    intro hle
    exact hq ((Set.Finite.mem_toFinset _).mpr hle)
  have hbL_of (d v : L.carrier) (hv : vL L.carrier v ≤ 1) :
      L.HoldsAt β (Fin.append ![c, c', e, d + v, d, c₁L L, c₂L L] a) Fin.elim0 := by
    let b : Fin (7 + n) → L.carrier := Fin.append ![c, c', e, d + v, d, c₁L L, c₂L L] a
    have hbc : b cI = c := by simp [b, cI, Fin.append_left]
    have hbc' : b c'I = c' := by simp [b, c'I, Fin.append_left]
    have hbe : b eI = e := by simp [b, eI, Fin.append_left]
    have hbd : b dI = d + v := by simp [b, dI, Fin.append_left]
    have hbd' : b d'I = d := by simp [b, d'I, Fin.append_left]
    have hpt : (fun i => b (aI i)) = a := funext (Fin.append_right _ a)
    change Holds L.pt β (L.assign b Fin.elim0)
    refine (holds_and _ _ _).mpr ⟨?_, ?_⟩
    · simp only [geom, t, holds_and, holds_not, holds_iInf, holds_le, holds_rvEqZero, ptValue_rv,
        ptValue_var, ptValue_rvOne, ptValue_vfSub, PointedLocalField.assign, mixedAssign,
        Sum.elim_inl, rvMap_eq, rvZero_eq, rvOne_eq, le_inr, vfNeg_eq, vfAdd_eq,
        _root_.RVCalc.vrv_rv, _root_.RVCalc.rv_eq_none_iff, Sum.inr.injEq, value_one,
        ← sub_eq_add_neg, hbc, hbc', hbe, hbd, hbd']
      refine ⟨hc0, hc'0, he0, hcc', hce,
        fun i => by rw [congrFun hpt i]; exact ((uniformInBoxL_iff he0 a).mp hae) i, ?_⟩
      rw [add_sub_cancel_left]
      exact hv
    · simp only [ranges, t, holds_and, holds_singletonAt, holds_le, ptValue_rv, ptValue_var,
        PointedLocalField.assign, mixedAssign, Sum.elim_inl, rvMap_eq, le_inr, _root_.RVCalc.vrv_rv,
        hbc, hbc', hbe]
      have h₁b : b c₁I = c₁L L := by simp [b, c₁I, Fin.append_left]
      have h₂b : b c₂I = c₂L L := by simp [b, c₂I, Fin.append_left]
      rw [h₁b, h₂b]
      refine ⟨?_, ?_, ?_, hc₂, hc₁⟩
      · rw [← local_assign_one L e]; exact (heL _).mpr rfl
      · rw [← local_assign_one L (c₁L L)]; exact (h₁L _).mpr rfl
      · rw [← local_assign_one L (c₂L L)]; exact (h₂L _).mpr rfl
  have hA2_vol (j : Fin H.r) (d v : L.carrier) :
      (A₂ j).volL L (Fin.append ![c, c', e, d + v, d, c₁L L, c₂L L] a) Fin.elim0 =
        (ballPintCode (H.code j)).volL L (Fin.append (Fin.append ![c', e] ![c, d + v]) a) Fin.elim0 := by
    dsimp only [A₂]
    apply relabelParams_vol
    have hcomp : Fin.append ![c, c', e, d + v, d, c₁L L, c₂L L] a ∘ rangeBallSelect n dI =
        Fin.append (Fin.append ![c', e] ![c, d + v]) a := by
      rw [rangeBallSelect_eq]
      have hpt : Fin.append ![c, c', e, d + v, d, c₁L L, c₂L L] a ∘ Fin.natAdd 7 = a := funext (Fin.append_right _ a)
      rw [hpt]
      congr 1
    rw [← hcomp]
    funext u; cases u with | inl l => rfl | inr l => exact l.elim0
  have hA2'_vol (j : Fin H.r) (d v : L.carrier) :
      (A₂' j).volL L (Fin.append ![c, c', e, d + v, d, c₁L L, c₂L L] a) Fin.elim0 =
        (ballPintCode (H.code j)).volL L (Fin.append (Fin.append ![c', e] ![c, d]) a) Fin.elim0 := by
    dsimp only [A₂']
    apply relabelParams_vol
    have hcomp : Fin.append ![c, c', e, d + v, d, c₁L L, c₂L L] a ∘ rangeBallSelect n d'I =
        Fin.append (Fin.append ![c', e] ![c, d]) a := by
      rw [rangeBallSelect_eq]
      have hpt : Fin.append ![c, c', e, d + v, d, c₁L L, c₂L L] a ∘ Fin.natAdd 7 = a := funext (Fin.append_right _ a)
      rw [hpt]
      congr 1
    rw [← hcomp]
    funext u; cases u with | inl l => rfl | inr l => exact l.elim0
  have hint_d (d : L.carrier) :
      IntegrableOn (fun x => familyLocalCoeff H L ![c', e] x d)
        (cube L.carrier a (ordZ L.carrier c)) (dxMeasure L.carrier n) ∧
      ∫ x in cube L.carrier a (ordZ L.carrier c), familyLocalCoeff H L ![c', e] x d ∂(dxMeasure L.carrier n) =
        ∑ j, (H.ε j : ℝ) * qInvSqrt L.carrier ^ (n + H.k j) *
          ((ballPintCode (H.code j)).volL L (Fin.append (Fin.append ![c', e] ![c, d]) a) Fin.elim0).toReal := by
    have hbridge := hN₀ L hL0 (Fin.append ![c, c', e, d + 0, d, c₁L L, c₂L L] a)
      (hbL_of d 0 (by simp [zero_le]))
    have hterm (j : Fin H.r) :=
      ballPintCode_integrable (H.code j) (H.qf j) L ![c', e] hc0 d a
        (by rw [← hA2'_vol j d 0]; exact hbridge.1.2.2.2 j)
        (fun x _ => hN₂ L hL2 c' e hc'0 he0 j d x)
    simp_rw [auxParamFibreCode_eq] at hterm
    refine ⟨?_, ?_⟩
    · unfold familyLocalCoeff
      refine integrable_finsetSum Finset.univ fun j _ => ?_
      have := (hterm j).1.const_mul (H.ε j : ℝ)
      simpa only [mul_assoc] using this
    · unfold familyLocalCoeff
      rw [integral_finsetSum Finset.univ (fun j _ => by
        have := (hterm j).1.const_mul (H.ε j : ℝ); simpa only [mul_assoc] using this)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq := (hterm j).2
      calc ∫ x in cube L.carrier a (ordZ L.carrier c),
            (H.ε j : ℝ) * qInvSqrt L.carrier ^ H.k j *
              ((paramFibreCode (H.code j)).volL L (Fin.append ![c', e] (Fin.append ![d] x)) Fin.elim0).toReal
            ∂(dxMeasure L.carrier n)
          = (H.ε j : ℝ) * ∫ x in cube L.carrier a (ordZ L.carrier c),
              qInvSqrt L.carrier ^ H.k j *
                ((paramFibreCode (H.code j)).volL L (Fin.append ![c', e] (Fin.append ![d] x)) Fin.elim0).toReal
              ∂(dxMeasure L.carrier n) := by
            simp_rw [mul_assoc]; exact integral_const_mul (H.ε j : ℝ) _
        _ = (H.ε j : ℝ) * (qInvSqrt L.carrier ^ (n + H.k j) *
              ((ballPintCode (H.code j)).volL L (Fin.append (Fin.append ![c', e] ![c, d]) a) Fin.elim0).toReal) := by
            rw [heq]
        _ = (H.ε j : ℝ) * qInvSqrt L.carrier ^ (n + H.k j) *
              ((ballPintCode (H.code j)).volL L (Fin.append (Fin.append ![c', e] ![c, d]) a) Fin.elim0).toReal := by
            ring
  have hRHS := integral_spPsi_eq_spPsi_integral L.carrier ψ (measurableSet_cube L.carrier a (ordZ L.carrier c))
    (fun d x => familyLocalCoeff H L ![c', e] x d) S₂ hS₂_supp (fun q _ => (hint_d (Quotient.out q)).1)
  change ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c'))).toReal : ℂ) *
      spPsi (fun d => familyLocalCoeff H L ![c, e] a d) ψ =
    ∫ x in cube L.carrier a (ordZ L.carrier c), spPsi (fun d => familyLocalCoeff H L ![c', e] x d) ψ
      ∂(dxMeasure L.carrier n)
  rw [spPsi_mul_left L.carrier, hRHS.1]
  have hfin₁ : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      (dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c'))).toReal *
        familyLocalCoeff H L ![c, e] a (Quotient.out q)).Finite :=
    (closedBall_cosets_finite u₁).subset fun q hq => by
      by_contra hnot; exact hq (by simp [hu₁ a (Quotient.out q) hnot])
  refine spPsi_sub_eq_zero hfin₁ hRHS.2 (fun d v hv => ?_) hψ
  have hbr := (hN₀ L hL0 (Fin.append ![c, c', e, d + v, d, c₁L L, c₂L L] a) (hbL_of d v hv)).2
  have hLHS_eq (w : L.carrier) (q : Fin (7 + n)) (hq : (Fin.append ![c, c', e, d + v, d, c₁L L, c₂L L] a) q = w) :
      (∑ j, (H.ε j : ℝ) * qInvSqrt L.carrier ^ (n + H.k j) *
        ((mulOPowCode n c'I (distFibreCode (H.code j) cI eI q aI)).volL L
          (Fin.append ![c, c', e, d + v, d, c₁L L, c₂L L] a) Fin.elim0).toReal) =
      (dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c'))).toReal *
        familyLocalCoeff H L ![c, e] a w := by
    let b : Fin (7 + n) → L.carrier := Fin.append ![c, c', e, d + v, d, c₁L L, c₂L L] a
    have hbc : b cI = c := by simp [b, cI, Fin.append_left]
    have hbc' : b c'I = c' := by simp [b, c'I, Fin.append_left]
    have hbe : b eI = e := by simp [b, eI, Fin.append_left]
    have hpt : (fun i => b (aI i)) = a := funext (Fin.append_right _ a)
    have hq' : b q = w := hq
    unfold familyLocalCoeff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (H.ε j : ℝ) * qInvSqrt L.carrier ^ (n + H.k j) *
      ((mulOPowCode n c'I (distFibreCode (H.code j) cI eI q aI)).volL L b Fin.elim0).toReal = _
    rw [mul_assoc, mulOPowCode_volL_dx n c'I (distFibreCode_isQF (H.qf j) _ _ _ _) L b
        (by rw [hbc']; exact hc'0),
      distFibreCode_volL, hbc, hbc', hbe, hq', hpt]
    ring
  rw [hLHS_eq (d + v) dI (by simp [dI, Fin.append_left]),
    hLHS_eq d d'I (by simp [d'I, Fin.append_left])] at hbr
  simp_rw [hA2_vol, hA2'_vol] at hbr
  rw [(hint_d (d + v)).2, (hint_d d).2]
  exact hbr

private def dropBoxParam : Fin 1 ⊕ Fin 0 → Fin 2 ⊕ Fin 0 := Sum.map (fun _ => 0) id

private theorem dropBoxParam_volL {n k : ℕ} (A : VFCode 1 0 ((1 + n) + k))
    (L : PointedLocalField) (c e d : L.carrier) (x : Fin n → L.carrier) :
    (paramFibreCode (relabelParams A dropBoxParam)).volL L (Fin.append ![c, e] (Fin.append ![d] x)) Fin.elim0 =
      (paramFibreCode A).volL L (Fin.append ![c] (Fin.append ![d] x)) Fin.elim0 := by
  let p := Fin.append ![c, e] (Fin.append ![d] x)
  let q := Fin.append ![c] (Fin.append ![d] x)
  have hass (z : Fin k → L.carrier) (t : Fin A.m → L.RV) :
      ((paramFibreCode (relabelParams A dropBoxParam)).assignL L p Fin.elim0 z t ∘
        paramFibreVars 2 (1 + n) k A.m) ∘ Sum.map dropBoxParam id =
      (paramFibreCode A).assignL L q Fin.elim0 z t ∘ paramFibreVars 1 (1 + n) k A.m := by
    funext i
    rcases i with (i | i) | (i | i)
    · rw [Subsingleton.elim i 0]
      rfl
    · exact i.elim0
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have hvar (m : ℕ) :
            paramFibreVars m (1 + n) k A.m (Sum.inr (Sum.inl (Fin.castAdd k j))) =
              Sum.inl (Sum.inl (Fin.natAdd m j)) := by
            simp only [paramFibreVars, Sum.elim_inr, Sum.elim_inl, Fin.addCases_left]
        change (paramFibreCode (relabelParams A dropBoxParam)).assignL L p Fin.elim0 z t
            (paramFibreVars 2 (1 + n) k A.m (Sum.inr (Sum.inl (Fin.castAdd k j)))) =
          (paramFibreCode A).assignL L q Fin.elim0 z t
            (paramFibreVars 1 (1 + n) k A.m (Sum.inr (Sum.inl (Fin.castAdd k j))))
        erw [hvar 2, hvar 1]
        change Sum.inl (p (Fin.natAdd 2 j)) = Sum.inl (q (Fin.natAdd 1 j))
        simp only [p, q, Fin.append_right]
      · have hvar (m : ℕ) :
            paramFibreVars m (1 + n) k A.m (Sum.inr (Sum.inl (Fin.natAdd (1 + n) j))) =
              Sum.inr (Sum.inl j) := by
            simp only [paramFibreVars, Sum.elim_inr, Sum.elim_inl, Fin.addCases_right]
        change (paramFibreCode (relabelParams A dropBoxParam)).assignL L p Fin.elim0 z t
            (paramFibreVars 2 (1 + n) k A.m (Sum.inr (Sum.inl (Fin.natAdd (1 + n) j)))) =
          (paramFibreCode A).assignL L q Fin.elim0 z t
            (paramFibreVars 1 (1 + n) k A.m (Sum.inr (Sum.inl (Fin.natAdd (1 + n) j))))
        erw [hvar 2, hvar 1]
        rfl
    · rfl
  unfold VFCode.volL
  refine tsum_congr fun t => ?_
  have hset : (paramFibreCode (relabelParams A dropBoxParam)).fibreL L p Fin.elim0 t =
      (paramFibreCode A).fibreL L q Fin.elim0 t := by
    ext z
    change Holds L.pt ((A.dom.relabel _).relabel _) _ ↔ Holds L.pt (A.dom.relabel _) _
    erw [AffineAux.holds_relabel, AffineAux.holds_relabel, AffineAux.holds_relabel]
    exact (congrArg (Holds L.pt A.dom) (hass z t)).to_iff
  rw [hset]
  refine lintegral_congr fun z => congrArg (qpowQ L.carrier) ?_
  change ((A.form.relabel _).relabel _).valueL L _ = (A.form.relabel _).valueL L _
  erw [formCode_relabel_valueL, formCode_relabel_valueL, formCode_relabel_valueL]
  exact congrArg (A.form.valueL L) (hass z t)

private def boundedRangeFamily {n : ℕ} (R : Bounded.Rep (S.base : Set M) (1 + (1 + n))) :
    KCCFamily 2 n where
  r := R.pos.length + R.neg.length
  k := fun j => (repTerm R j).1
  ε := repSign R
  hε := repSign_spec R
  code j := relabelParams (radiusCode (codeOf hc ϖ hU S hS (repTerm R j).2)) dropBoxParam
  qf j := relabelParams_qf (radiusCode_isQF (codeOf_spec hc ϖ hU S hS (repTerm R j).2).1) _

private def boundedRangeSlice {n : ℕ} (F : IRep (fourierSetting hc S) (1 + n)) (c e : VF M) :
    IFn (sce (fourierSetting hc S) c e) n :=
  ifnBc (sbox_le (base_subset_ext0 (fourierSetting hc S) _) (c_mem_sce (fourierSetting hc S) c e))
    (fibreIFn F (fun _ : Fin 1 => c))

private theorem rangeFamily_represents {n : ℕ} (F : IRep (fourierSetting hc S) (1 + n))
    (R : Bounded.Rep (S.base : Set M) (1 + (1 + n))) (hR : Quotient.mk _ R = F.1)
    (c e : VF M) :
    (boundedRangeFamily hc ϖ hU S hS R).RepresentsAt hc ϖ ![c, e] (sce (fourierSetting hc S) c e)
      (boundedRangeSlice hc S F c e) := by
  let Sf := fourierSetting hc S
  let hbase := sbox_le (base_subset_ext0 Sf _) (c_mem_sce Sf c e)
  let Z := fun j => (Sf.reduce.sliceHom (fun _ : Fin 1 => c) (reindexHom (S := Sf) (frontEquiv 1 n) (repTerm R j))).2
  let F' : IRep (sbox Sf c) n := ⟨fibreRep Sf F.1 (fun _ : Fin 1 => c), firstInv_fibreRep F.2 (fun _ : Fin 1 => c)⟩
  refine ⟨fun j => Bounded.extObj hbase (Z j), irepBc hbase F', rfl, ?_, ?_⟩
  · have hF : F.1 = Quotient.mk _ (signedRep (fun j => (repTerm R j).1) (repSign R) (fun j => (repTerm R j).2)) :=
      (congrArg (Quotient.mk _) (signedRep_repTerm R)).trans hR |>.symm
    have hZ : F'.1 = Quotient.mk _ (signedRep (fun j => (repTerm R j).1) (repSign R) Z) :=
      fibreRep_signedRep F.1 (fun _ : Fin 1 => c) _ _ _ hF
    change funBc _ _ hbase F'.1 = _
    rw [hZ]
    change Quotient.mk _ (bcRep hbase (signedRep _ _ _)) = _
    apply congrArg (Quotient.mk _)
    simp only [bcRep, signedRep, List.map_filterMap]
    congr 1 <;> apply List.filterMap_congr <;> intro j hj <;>
      by_cases h : repSign R j = 1 <;> simp [boundedRangeFamily, h, bcHom]
  · intro j C hC
    change (relabelParams (radiusCode (codeOf hc ϖ hU S hS (repTerm R j).2)) dropBoxParam).RealizesIn
      hc C.base ϖ (vfAssign ![c, e])
        (Corollary727.forgetMVF C hc (Bounded.extObj hC (Bounded.extObj hbase (Z j))))
    erw [Bounded.extObj_comp]
    apply relabelParams_realizesIn
    have heq : vfAssign ![c, e] ∘ dropBoxParam = vfAssign (fun _ : Fin 1 => c) := by
      funext i
      rcases i with i | i
      · rw [Subsingleton.elim i 0]
        rfl
      · exact i.elim0
    rw [heq]
    exact radiusCode_realizes hc ϖ hU S hS (repTerm R j) (fun _ : Fin 1 => c) C (hbase.trans hC)

private theorem rangeFamily_loc {n : ℕ} (R : Bounded.Rep (S.base : Set M) (1 + (1 + n)))
    (L : PointedLocalField) (ψ : AddChar L.carrier ℂ) (c e : L.carrier) (x : Fin n → L.carrier) :
    (boundedRangeFamily hc ϖ hU S hS R).loc L ψ ![c, e] x =
      locC hc ϖ hU S hS R L ψ (Fin.append ![c] x) := by
  unfold KCCFamily.loc locC
  apply finsum_congr
  intro d
  congr 2
  rw [repLocal_eq_signed hc ϖ hU S hS R]
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold boundedRangeFamily homLocal
  dsimp only
  rw [dropBoxParam_volL, radiusCode_volL, mul_assoc]

omit [CharZero (VF M)] in
private theorem boundedRangeSlice_coh {n : ℕ} (D : Dist (fourierSetting hc S) n)
    (F : IRep (fourierSetting hc S) (1 + n)) (e c₁ c₂ : VF M)
    (he : e ≠ 0) (heS : e.val ∈ (S.base : Set M))
    (hF : ∀ (T : Setting M) (hST : ((fourierSetting hc S).C.base : Set M) ⊆ T.C.base)
      (c : VF M) (hc0 : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (x : Fin n → VF M)
      (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)), Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ →
      InBox e x →
      valAt (ifnBc hST (Submodule.Quotient.mk F)) (Fin.append (fun _ : Fin 1 => c) x)
          (Fin.addCases (fun _ => by simpa only [Fin.append_left] using hcT)
            (fun i => by simpa only [Fin.append_right] using hx i)) =
        valAt (ifnBc (sce_le hST hcT (hST heS)) (D.fam c e hc0 he)) x hx)
    (T : Setting M) (hST : ((fourierSetting hc S).C.base : Set M) ⊆ T.C.base)
    (c c' : VF M) (hc0 : c ≠ 0) (hc' : c' ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (hc'T : c'.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (h₂ : Valued.v c₂ ≤ Valued.v c') (hcc : Valued.v c' ≤ Valued.v c) (h₁ : Valued.v c ≤ Valued.v c₁)
    (hbox : InBox e a) (hce : Valued.v c ≤ Valued.v e) :
    toKCC T (oPow' T n c' hc' hc'T) *
      valAt (ifnBc (sce_le hST hcT heT) (boundedRangeSlice hc S F c e)) a ha =
      integralIFn T n (mulIFn T n (indBall T a c hc0 ha hcT)
        (ifnBc (sce_le hST hc'T heT) (boundedRangeSlice hc S F c' e))) := by
  simp only [boundedRangeSlice, FourierSection5.Bdd.ifnBc_ifnBc]
  rw [valAt_fibreIFn]
  exact rangeCoh_fibre D F e c₁ c₂ he heS hF T hST c c' hc0 hc' hcT hc'T a ha h₂ hcc h₁ hbox hce

/-- Local transfer of the coherence identity for the bounded representative of `D`. -/
theorem boundedRange_coherence_spec {n : ℕ} (D : Dist (fourierSetting hc S) n)
    (F : IRep (fourierSetting hc S) (1 + n)) (R : Bounded.Rep (S.base : Set M) (1 + (1 + n)))
    (hR : Quotient.mk _ R = F.1) (e c₁ c₂ : VF M)
    (he : e ≠ 0) (heS : e.val ∈ (S.base : Set M))
    (hF : ∀ (T : Setting M) (hST : ((fourierSetting hc S).C.base : Set M) ⊆ T.C.base)
      (c : VF M) (hc0 : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (x : Fin n → VF M)
      (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)), Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ →
      InBox e x →
      valAt (ifnBc hST (Submodule.Quotient.mk F)) (Fin.append (fun _ : Fin 1 => c) x)
          (Fin.addCases (fun _ => by simpa only [Fin.append_left] using hcT)
            (fun i => by simpa only [Fin.append_right] using hx i)) =
        valAt (ifnBc (sce_le hST hcT (hST heS)) (D.fam c e hc0 he)) x hx)
    (eL c₁L c₂L : ∀ L : PointedLocalField, L.carrier)
    (heSpec : IsSpecOf ϖ e eL) (h₁Spec : IsSpecOf ϖ c₁ c₁L) (h₂Spec : IsSpecOf ϖ c₂ c₂L) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
      ∀ (c c' : L.carrier) (a : Fin n → L.carrier),
        c ≠ 0 → c' ≠ 0 → eL L ≠ 0 →
        vL L.carrier (c₂L L) ≤ vL L.carrier c' → vL L.carrier c ≤ vL L.carrier (c₁L L) →
        vL L.carrier c' ≤ vL L.carrier c → vL L.carrier c ≤ vL L.carrier (eL L) → InBoxL (eL L) a →
          ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c'))).toReal : ℂ) *
            locC hc ϖ hU S hS R L ψ (Fin.append ![c] a) =
            ∫ x in cube L.carrier a (ordZ L.carrier c),
              locC hc ϖ hU S hS R L ψ (Fin.append ![c'] x) ∂(dxMeasure L.carrier n) := by
  obtain ⟨N, hN⟩ := rangeCohLoc_eventually hc ϖ hU S hS (boundedRangeFamily hc ϖ hU S hS R)
    (boundedRangeSlice hc S F) (fun c e _ _ => rangeFamily_represents hc ϖ hU S hS F R hR c e)
    e c₁ c₂ eL c₁L c₂L heSpec h₁Spec h₂Spec (boundedRangeSlice_coh hc S D F e c₁ c₂ he heS hF)
  simp_rw [rangeFamily_loc hc ϖ hU S hS R] at hN
  exact ⟨N, hN⟩

end Pointed

end SpecializingHK.PaperIII.Section3
