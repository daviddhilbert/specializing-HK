import SpecializingHK.PaperIII.Section3.Uniform

/-! Center and radius invariance of specialized distribution values on a bounded range. -/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi)

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

open private signed_compatibility bridge_four_families relabelParams_realizesIn spPsi_sub_eq_zero
  from SpecializingHK.PaperIII.Section3.Uniform
open SpecializingHK.PaperII.Section5.CertificateCodes

private def repTerm {A : Set M} {n : ℕ} (R : Bounded.Rep A n) :
    Fin (R.pos.length + R.neg.length) → Bounded.HomRep A n :=
  Fin.addCases (fun i => R.pos[↑i]) (fun i => R.neg[↑i])

private def repSign {A : Set M} {n : ℕ} (R : Bounded.Rep A n) :
    Fin (R.pos.length + R.neg.length) → ℤ :=
  Fin.addCases (fun _ => 1) (fun _ => -1)

omit [CharZero (VF M)] in
private theorem repSign_spec {A : Set M} {n : ℕ} (R : Bounded.Rep A n)
    (i : Fin (R.pos.length + R.neg.length)) : repSign R i = 1 ∨ repSign R i = -1 := by
  refine Fin.addCases (motive := fun j => repSign R j = 1 ∨ repSign R j = -1) ?_ ?_ i
  · intro j
    exact Or.inl (by simp [repSign])
  · intro j
    exact Or.inr (by simp [repSign])

omit [CharZero (VF M)] in
private theorem signedRep_repTerm {A : Set M} {n : ℕ} (R : Bounded.Rep A n) :
    signedRep (fun i => (repTerm R i).1) (repSign R) (fun i => (repTerm R i).2) = R := by
  cases R with
  | mk pos neg =>
    have hcast (i : Fin pos.length) :
        Fin.castLE (Nat.le_add_right pos.length neg.length) i = Fin.castAdd neg.length i := rfl
    simp only [signedRep, ← List.ofFn_id]
    rw [List.ofFn_add]
    simp only [hcast, List.filterMap_append, List.ofFn_eq_map, List.filterMap_map, Function.comp_def]
    simp [repSign, repTerm, List.filterMap_eq_map', ← List.ofFn_eq_map]

private theorem repLocal_eq_signed {n : ℕ} (R : Bounded.Rep (S.base : Set M) n)
    (L : PointedLocalField) (b : Fin n → L.carrier) :
    repLocal hc ϖ hU S hS R L b =
      ∑ j, (repSign R j : ℝ) * homLocal hc ϖ hU S hS (repTerm R j) L b := by
  rw [Fin.sum_univ_add]
  simp only [repTerm, repSign, Fin.addCases_left, Fin.addCases_right, Int.cast_one, Int.cast_neg, Fin.getElem_fin,
    one_mul, neg_mul, Finset.sum_neg_distrib, ← List.sum_ofFn]
  rw [List.ofFn_getElem_eq_map R.pos (fun X => homLocal hc ϖ hU S hS X L b),
    List.ofFn_getElem_eq_map R.neg (fun X => homLocal hc ϖ hU S hS X L b)]
  unfold repLocal
  rw [sub_eq_add_neg]

private def charSelect {p n : ℕ} (d : Fin p) (x : Fin n → Fin p) : Fin (1 + n) → Fin p :=
  Fin.addCases (fun _ => d) x

private theorem comp_charSelect {K : Type} {p n : ℕ}
    (b : Fin p → K) (d : Fin p) (x : Fin n → Fin p) :
    b ∘ charSelect d x = Fin.append ![b d] (b ∘ x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    simp [charSelect]
  · simp [charSelect]

private def selectedFibreCode {p n k : ℕ} (c : VFCode 0 0 ((1 + n) + k))
    (d : Fin p) (x : Fin n → Fin p) : VFCode p 0 k :=
  relabelParams (fibreCode c) (Sum.map (charSelect d x) id)

private theorem selectedFibreCode_volL {p n k : ℕ} (c : VFCode 0 0 ((1 + n) + k))
    (L : PointedLocalField) (b : Fin p → L.carrier) (d : Fin p) (x : Fin n → Fin p) :
    (selectedFibreCode c d x).volL L b Fin.elim0 =
      (fibreCode c).volL L (Fin.append ![b d] (b ∘ x)) Fin.elim0 := by
  unfold selectedFibreCode
  apply relabelParams_vol
  rw [← comp_charSelect]
  funext i
  cases i with
  | inl j => rfl
  | inr j => exact j.elim0

private theorem selectedFibreCode_realizesIn {p n k : ℕ}
    (b : Fin p → VF M) (d : Fin p) (x : Fin n → Fin p)
    (X : DiamondCategory.VFObject (S.base : Set M) ((1 + n) + k))
    (C : DiamondIntegral.Section3.GammaGroundContext M)
    (hC : ((ext0 (fourierSetting hc S) b).C.base : Set M) ⊆ (C.real : Set M)) :
    let hadj : Bounded.adjoinPt (S.base : Set M) (Fin.append ![b d] (b ∘ x)) ⊆
        ((ext0 (fourierSetting hc S) b).C.base : Set M) :=
      adjoinPt_sub_base (base_subset_ext0 (fourierSetting hc S) b) (Fin.append ![b d] (b ∘ x))
      (Fin.addCases (fun j => by
        rw [Subsingleton.elim j 0]
        simpa only [Fin.append_left, Matrix.cons_val_zero] using coord_mem_ext0 (S := fourierSetting hc S) b d)
        (fun j => by simpa only [Fin.append_right, Function.comp_apply] using coord_mem_ext0 (S := fourierSetting hc S) b (x j)))
    (selectedFibreCode (codeOf hc ϖ hU S hS X) d x).RealizesIn hc C.base ϖ (vfAssign b)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (Bounded.extObj hadj
        (Bounded.fibreObject X (Fin.append ![b d] (b ∘ x)))))) := by
  intro hadj
  unfold selectedFibreCode
  apply relabelParams_realizesIn
  have hsel : vfAssign b ∘ Sum.map (charSelect d x) id = vfAssign (Fin.append ![b d] (b ∘ x)) := by
    rw [← comp_charSelect]
    funext i
    cases i with
    | inl j => rfl
    | inr j => exact j.elim0
  rw [hsel, Bounded.extObj_comp]
  exact fibreCode_realizes hc ϖ S X _ (codeOf_spec hc ϖ hU S hS X).2 _ C (hadj.trans hC)

set_option maxHeartbeats 1200000 in
/-- Transfer the invariance in the character coordinate of a guarded difference of two values. -/
private theorem repLocal_difference_inv {p n : ℕ}
    (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (F : IRep (fourierSetting hc S) n) (R : Bounded.Rep (S.base : Set M) (1 + n))
    (hR : Quotient.mk _ R = F.1)
    (d d' : Fin p) (x x' : Fin n → Fin p)
    (hdd' : ∀ b : Fin p → VF M, Holds ϖ β (vfAssign b) → b d - b d' ∈ ooSet)
    (heq : ∀ b : Fin p → VF M, Holds ϖ β (vfAssign b) →
      valAt (ifnBc (base_subset_ext0 (fourierSetting hc S) b) (Submodule.Quotient.mk F))
          (b ∘ x) (fun i => coord_mem_ext0 (S := fourierSetting hc S) b (x i)) =
        valAt (ifnBc (base_subset_ext0 (fourierSetting hc S) b) (Submodule.Quotient.mk F))
          (b ∘ x') (fun i => coord_mem_ext0 (S := fourierSetting hc S) b (x' i))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ b : Fin p → L.carrier,
      L.HoldsAt β b Fin.elim0 →
      repLocal hc ϖ hU S hS R L (Fin.append ![b d] (b ∘ x)) -
        repLocal hc ϖ hU S hS R L (Fin.append ![b d] (b ∘ x')) =
      repLocal hc ϖ hU S hS R L (Fin.append ![b d'] (b ∘ x)) -
        repLocal hc ϖ hU S hS R L (Fin.append ![b d'] (b ∘ x')) := by
  let k := fun j => (repTerm R j).1
  let ε := repSign R
  let X := fun j => (repTerm R j).2
  let C (q : Fin p) (y : Fin n → Fin p) (j : Fin (R.pos.length + R.neg.length)) :=
    selectedFibreCode (codeOf hc ϖ hU S hS (X j)) q y
  have hCqf (q : Fin p) (y : Fin n → Fin p) (j : Fin (R.pos.length + R.neg.length)) :
      (C q y j).IsQF :=
    relabelParams_qf (fibreCode_isQF _ (codeOf_spec hc ϖ hU S hS (X j)).1) _
  let adj (b : Fin p → VF M) (q : Fin p) (y : Fin n → Fin p) :
      Bounded.adjoinPt (S.base : Set M) (Fin.append ![b q] (b ∘ y)) ⊆
        ((ext0 (fourierSetting hc S) b).C.base : Set M) :=
    adjoinPt_sub_base (base_subset_ext0 (fourierSetting hc S) b) (Fin.append ![b q] (b ∘ y))
      (Fin.addCases (fun j => by
        rw [Subsingleton.elim j 0]
        simpa only [Fin.append_left, Matrix.cons_val_zero] using coord_mem_ext0 (S := fourierSetting hc S) b q)
        (fun j => by simpa only [Fin.append_right, Function.comp_apply] using coord_mem_ext0 (S := fourierSetting hc S) b (y j)))
  let U (b : Fin p → VF M) (q : Fin p) (y : Fin n → Fin p) (j : Fin (R.pos.length + R.neg.length)) :=
    Bounded.extObj (adj b q y) (Bounded.fibreObject (X j) (Fin.append ![b q] (b ∘ y)))
  obtain ⟨N, hN⟩ := bridge_four_families hc ϖ hU S hS β hβ
    k ε (repSign_spec R) (C d x) (C d' x) (hCqf d x) (hCqf d' x)
    k ε (repSign_spec R) (C d x') (C d' x') (hCqf d x') (hCqf d' x')
    (fun b _ => U b d x) (fun b _ => U b d' x)
    (fun b _ => U b d x') (fun b _ => U b d' x')
    (fun b _ j D hD => selectedFibreCode_realizesIn hc ϖ hU S hS b d x (X j) D hD)
    (fun b _ j D hD => selectedFibreCode_realizesIn hc ϖ hU S hS b d' x (X j) D hD)
    (fun b _ j D hD => selectedFibreCode_realizesIn hc ϖ hU S hS b d x' (X j) D hD)
    (fun b _ j D hD => selectedFibreCode_realizesIn hc ϖ hU S hS b d' x' (X j) D hD)
    (fun b hb => by
      have hrep : F.1 = Quotient.mk _ (signedRep k ε X) := by
        simp only [k, ε, X, signedRep_repTerm, hR]
      have hinv := signed_compatibility F F (b ∘ x) (b ∘ x')
        (base_subset_ext0 (fourierSetting hc S) b) (base_subset_ext0 (fourierSetting hc S) b)
        (fun i => coord_mem_ext0 (S := fourierSetting hc S) b (x i))
        (fun i => coord_mem_ext0 (S := fourierSetting hc S) b (x' i))
        (heq b hb) ![b d] ![b d']
        (fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b d)
        (fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b d')
        (hdd' b hb) k ε X (repSign_spec R) hrep k ε X (repSign_spec R) hrep
      simp only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls] at hinv
      exact hinv)
  refine ⟨N, fun L hL b hb => ?_⟩
  have h := (hN L hL b hb).2
  simpa only [C, selectedFibreCode_volL, repLocal_eq_signed, homLocal, ← mul_assoc, k, ε, X] using h

open SpecializingHK.PaperII.Section5 (cube)
open SpecializingHK.PaperIII.Section3.UniformAux
open ACVFQE.Models.ConcreteValued (rvMap_eq rvZero_eq rvOne_eq le_inr vfNeg_eq vfAdd_eq value_one)
open private holds_and holds_not holds_iInf holds_le holds_rvEqZero holds_radius
  ptValue_rv ptValue_var ptValue_vfSub ptValue_rvOne
  from SpecializingHK.PaperI.Section4.Transfer
open private isQF_iInf from SpecializingHK.PaperI.Section4.Guards
open private uniformInBoxL_iff from SpecializingHK.PaperIII.Section3.Uniform
open private ballCosets_finite from SpecializingHK.PaperIII.Section3.KCC
open private vfAssign_one local_assign_one from SpecializingHK.PaperIII.Section3.Fn

private def singletonAt {p : ℕ} (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)) (i : Fin p) :
    LRVpt.Formula (Fin p ⊕ Fin 0) :=
  φ.relabel (Sum.map (fun _ => i) id)

private theorem holds_singletonAt {K : Type} [LRV.Structure K] {pt : K} {p : ℕ}
    (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)) (i : Fin p) (b : Fin p ⊕ Fin 0 → K) :
    Holds pt (singletonAt φ i) b ↔ Holds pt φ (Sum.elim ![b (Sum.inl i)] Fin.elim0) := by
  rw [singletonAt, AffineAux.holds_relabel]
  apply Iff.of_eq
  apply congrArg (Holds pt φ)
  funext j
  rcases j with j | j
  · fin_cases j
    rfl
  · exact j.elim0

set_option maxHeartbeats 1600000 in
/-- Specialization preserves the center and radius invariance of the distribution on the chosen range. -/
theorem dist_bounded_range_invariance {n : ℕ} (D : Dist (fourierSetting hc S) n)
    (e c₁ c₂ : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.base : Set M))
    (eL c₁L c₂L : ∀ L : PointedLocalField, L.carrier)
    (heL : IsSpecOf ϖ e eL) (hc₁L : IsSpecOf ϖ c₁ c₁L) (hc₂L : IsSpecOf ϖ c₂ c₂L)
    (F : IRep (fourierSetting hc S) (1 + n))
    (hF : ∀ (T : Setting M) (hST : ((fourierSetting hc S).C.base : Set M) ⊆ T.C.base)
      (c : VF M) (hc0 : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (x : Fin n → VF M)
      (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)), Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ →
      InBox e x →
      valAt (ifnBc hST (Submodule.Quotient.mk F)) (Fin.append (fun _ : Fin 1 => c) x)
          (Fin.addCases (fun _ => by simpa only [Fin.append_left] using hcT)
            (fun i => by simpa only [Fin.append_right] using hx i)) =
        valAt (ifnBc (sce_le hST hcT (hST heS)) (D.fam c e hc0 he)) x hx)
    (R : Bounded.Rep (S.base : Set M) (1 + (1 + n))) (hR : Quotient.mk _ R = F.1) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
      ∀ (c c' : L.carrier) (a a' : Fin n → L.carrier),
        eL L ≠ 0 → c ≠ 0 → c' ≠ 0 → vL L.carrier (c₂L L) ≤ vL L.carrier c →
        vL L.carrier c ≤ vL L.carrier (c₁L L) → vL L.carrier c = vL L.carrier c' →
        InBoxL (eL L) a → InBoxL (eL L) a' → a' ∈ cube L.carrier a (ordZ L.carrier c) →
        locC hc ϖ hU S hS R L ψ (Fin.append ![c] a) =
          locC hc ϖ hU S hS R L ψ (Fin.append ![c'] a') := by
  obtain ⟨φe, hφe, hφeM, hφeL⟩ := heL
  obtain ⟨φ₁, hφ₁, hφ₁M, hφ₁L⟩ := hc₁L
  obtain ⟨φ₂, hφ₂, hφ₂M, hφ₂L⟩ := hc₂L
  obtain ⟨N₁, hN₁⟩ := (eventually_largeP_iff _).mp (hφeL.and (hφ₁L.and hφ₂L))
  let p := (7 + n) + n
  let t (i : Fin p) : LRVpt.Term (Fin p ⊕ Fin 0) := Term.var (Sum.inl i)
  let idx (i : Fin 7) : Fin p := Fin.castAdd n (Fin.castAdd n i)
  let aI : Fin n → Fin p := fun i => Fin.castAdd n (Fin.natAdd 7 i)
  let a'I : Fin n → Fin p := Fin.natAdd (7 + n)
  let cI := idx 0
  let c'I := idx 1
  let eI := idx 2
  let c₁I := idx 3
  let c₂I := idx 4
  let dI := idx 5
  let d'I := idx 6
  let left : Fin (1 + n) → Fin p := charSelect cI aI
  let right : Fin (1 + n) → Fin p := charSelect c'I a'I
  let β₀ : LRVpt.Formula (Fin p ⊕ Fin 0) :=
    (∼ ((PtTerm.rv (t cI)).equal PtTerm.rvZero)) ⊓
      ((∼ ((PtTerm.rv (t c'I)).equal PtTerm.rvZero)) ⊓
        (PtTerm.le (PtTerm.rv (t cI)) (PtTerm.rv (t c₂I)) ⊓
          (PtTerm.le (PtTerm.rv (t c₁I)) (PtTerm.rv (t cI)) ⊓
            (PtTerm.le (PtTerm.rv (t cI)) (PtTerm.rv (t c'I)) ⊓
              (PtTerm.le (PtTerm.rv (t c'I)) (PtTerm.rv (t cI)) ⊓
                ((Formula.iInf fun i : Fin n => PtTerm.le (PtTerm.rv (t eI)) (PtTerm.rv (t (aI i)))) ⊓
                  ((Formula.iInf fun i : Fin n => PtTerm.le (PtTerm.rv (t eI)) (PtTerm.rv (t (a'I i)))) ⊓
                    ((Formula.iInf fun i : Fin n =>
                      ∼ (PtTerm.le (PtTerm.rv (PtTerm.vfSub (t (aI i)) (t (a'I i)))) (PtTerm.rv (t cI)))) ⊓
                      PtTerm.le PtTerm.rvOne (PtTerm.rv (PtTerm.vfSub (t dI) (t d'I)))))))))))
  let β : LRVpt.Formula (Fin p ⊕ Fin 0) :=
    β₀ ⊓ (singletonAt φe eI ⊓ (singletonAt φ₁ c₁I ⊓ singletonAt φ₂ c₂I))
  have hβ₀ : β₀.IsQF := by
    dsimp only [β₀]
    refine .inf (.not (.of_isAtomic (.equal _ _))) ?_
    refine .inf (.not (.of_isAtomic (.equal _ _))) ?_
    refine .inf (.of_isAtomic (.rel _ _)) ?_
    refine .inf (.of_isAtomic (.rel _ _)) ?_
    refine .inf (.of_isAtomic (.rel _ _)) ?_
    refine .inf (.of_isAtomic (.rel _ _)) ?_
    refine .inf (isQF_iInf _ fun _ => .of_isAtomic (.rel _ _)) ?_
    refine .inf (isQF_iInf _ fun _ => .of_isAtomic (.rel _ _)) ?_
    exact .inf (isQF_iInf _ fun _ => .not (.of_isAtomic (.rel _ _))) (.of_isAtomic (.rel _ _))
  have hβ : β.IsQF := hβ₀.inf ((hφe.relabel _).inf ((hφ₁.relabel _).inf (hφ₂.relabel _)))
  have ambient (b : Fin p → VF M) (hb : Holds ϖ β (vfAssign b)) :
      b cI ≠ 0 ∧ b c'I ≠ 0 ∧ Valued.v c₂ ≤ Valued.v (b cI) ∧ Valued.v (b cI) ≤ Valued.v c₁ ∧
        Valued.v (b cI) = Valued.v (b c'I) ∧ InBox e (b ∘ aI) ∧ InBox e (b ∘ a'I) ∧
        (∀ i, Valued.v (b (aI i) - b (a'I i)) < Valued.v (b cI)) ∧ b dI - b d'I ∈ ooSet := by
    have hsem := (holds_and _ _ _).mp hb
    have hends := hsem.2
    simp only [holds_and, holds_singletonAt, vfAssign, Sum.elim_inl] at hends
    obtain ⟨hbe, hb₁, hb₂⟩ := hends
    have heq : b eI = e := (hφeM _).mp (by simpa only [vfAssign_one] using hbe)
    have h₁ : b c₁I = c₁ := (hφ₁M _).mp (by simpa only [vfAssign_one] using hb₁)
    have h₂ : b c₂I = c₂ := (hφ₂M _).mp (by simpa only [vfAssign_one] using hb₂)
    have hs := hsem.1
    simp only [β₀, t, holds_and, holds_iInf, holds_le, ptValue_rv, ptValue_var,
      ptValue_rvOne, ptValue_vfSub, vfAssign, Sum.elim_inl] at hs
    obtain ⟨hc, hc', hlo, hhi, hle, hge, hbox, hbox', hclose, hdd⟩ := hs
    have hsub (u w : VF M) : iVFAdd u.val (iVFNeg w.val) = (u - w).val := by
      rw [sub_eq_add_neg]
      rfl
    refine ⟨(holds_radius (vfAssign b) (Sum.inl cI) (b cI) rfl).mp hc,
      (holds_radius (vfAssign b) (Sum.inl c'I) (b c'I) rfl).mp hc',
      h₂ ▸ (modelValued_compatible _ _).mp hlo, h₁ ▸ (modelValued_compatible _ _).mp hhi,
      le_antisymm ((modelValued_compatible _ _).mp hge) ((modelValued_compatible _ _).mp hle),
      heq ▸ (fun i => (modelValued_compatible _ _).mp (hbox i)),
      heq ▸ (fun i => (modelValued_compatible _ _).mp (hbox' i)), fun i => ?_, ?_⟩
    · exact (v_lt_iff_not_iLe _ _).mpr (by
        simpa only [holds_not, holds_le, ptValue_rv, ptValue_var, ptValue_vfSub, Sum.elim_inl, hsub]
          using hclose i)
    · rw [hsub, ← SpecialTransformations.Milestone0.RVCalc.rv_one
        (show M ⊨ Axioms.ACVF from inferInstance)] at hdd
      exact (mem_ooSet_iff_v _).mpr ((modelValued_compatible _ (1 : VF M)).mp hdd |>.trans_eq (Valuation.map_one _))
  obtain ⟨N₂, hN₂⟩ := repLocal_difference_inv hc ϖ hU S hS β hβ F R hR dI d'I left right
    (fun b hb => (ambient b hb).2.2.2.2.2.2.2.2) (fun b hb => by
      obtain ⟨hc0, hc'0, hlo, hhi, hcc', hbox, hbox', hclose, _⟩ := ambient b hb
      have hST := base_subset_ext0 (fourierSetting hc S) b
      have hm := coord_mem_ext0 (S := fourierSetting hc S) b
      have hInv := D.inv _ hST (b cI) e hc0 he (hm cI) (hST heS) (b ∘ aI) (b ∘ a'I)
        (fun i => hm (aI i)) (fun i => hm (a'I i)) hbox hbox' hclose
      have hCompat := D.compat _ hST (b cI) (b c'I) e e hc0 hc'0 he he (hm cI) (hm c'I)
        (hST heS) (hST heS) hcc' (b ∘ a'I) (fun i => hm (a'I i)) hbox' hbox'
      have hsingle (z : VF M) : ![z] = fun _ : Fin 1 => z := by
        funext i
        fin_cases i
        rfl
      simpa only [left, right, comp_charSelect, hsingle] using (hF _ hST _ hc0 (hm cI) _ _ hlo hhi hbox).trans
        (hInv.trans (hCompat.trans (hF _ hST _ hc'0 (hm c'I) _ _
          (hcc' ▸ hlo) (hcc' ▸ hhi) hbox').symm)))
  obtain ⟨m, N₃, hN₃⟩ := KCCAux.support_radius_spec hc ϖ hU S hS R
  refine ⟨max N₁ (max N₂ N₃), fun L hL ψ hψ c c' a a' he0 hc0 hc'0 hlo hhi hcc' ha ha' haa' => ?_⟩
  have hL₁ : N₁ < L.p := (le_max_left _ _).trans_lt hL
  have hL₂ : N₂ < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  have hL₃ : N₃ < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL
  have hfin (y : Fin (1 + n) → L.carrier) : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out q] y)).Finite :=
    (ballCosets_finite (K := L.carrier) (m * SpecializingHK.PaperIII.Section3.eL L)).subset fun q hq => by
      by_contra hnot
      rw [Set.mem_ofPred_eq] at hnot
      exact hq (hN₃ L hL₃ _ ⟨Fin.castAdd (1 + n) 0, by
        simpa only [Fin.append_left, Matrix.cons_val_zero] using hnot⟩)
  change spPsi (fun d => repLocal hc ϖ hU S hS R L (Fin.append ![d] (Fin.append ![c] a))) ψ =
    spPsi (fun d => repLocal hc ϖ hU S hS R L (Fin.append ![d] (Fin.append ![c'] a'))) ψ
  refine spPsi_sub_eq_zero (hfin _) (hfin _) (fun d w hw => ?_) hψ
  let b : Fin p → L.carrier := Fin.append (Fin.append ![c, c', eL L, c₁L L, c₂L L, d + w, d] a) a'
  have hidx (j : Fin 7) : b (idx j) = ![c, c', eL L, c₁L L, c₂L L, d + w, d] j := by
    simp [b, idx]
  have hba : b ∘ aI = a := funext fun i => by simp [b, aI]
  have hba' : b ∘ a'I = a' := funext fun i => by simp [b, a'I]
  have hbc : b cI = c := hidx 0
  have hbc' : b c'I = c' := hidx 1
  have hbe : b eI = eL L := hidx 2
  have hbc₁ : b c₁I = c₁L L := hidx 3
  have hbc₂ : b c₂I = c₂L L := hidx 4
  have hbd : b dI = d + w := hidx 5
  have hbd' : b d'I = d := hidx 6
  have hbL : L.HoldsAt β b Fin.elim0 := by
    change Holds L.pt β (L.assign b Fin.elim0)
    simp only [β, holds_and, holds_singletonAt, PointedLocalField.assign, mixedAssign, Sum.elim_inl]
    have hends := hN₁ L hL₁
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Holds L.pt β₀ (L.assign b Fin.elim0)
      simp only [β₀, t, holds_and, holds_not, holds_iInf, holds_le, holds_rvEqZero, ptValue_rv,
        ptValue_var, ptValue_rvOne, ptValue_vfSub, PointedLocalField.assign, mixedAssign, Sum.elim_inl,
        rvMap_eq, rvZero_eq, rvOne_eq, le_inr, vfNeg_eq, vfAdd_eq, _root_.RVCalc.vrv_rv,
        _root_.RVCalc.rv_eq_none_iff, Sum.inr.injEq, value_one, ← sub_eq_add_neg, not_le]
      refine ⟨hbc.symm ▸ hc0, hbc'.symm ▸ hc'0, by simpa only [hbc, hbc₂] using hlo,
        by simpa only [hbc, hbc₁] using hhi, by simpa only [hbc, hbc'] using hcc'.ge,
        by simpa only [hbc, hbc'] using hcc'.le, fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
      · rw [hbe, show b (aI i) = a i from congrFun hba i]
        exact (uniformInBoxL_iff he0 a).mp ha i
      · rw [hbe, show b (a'I i) = a' i from congrFun hba' i]
        exact (uniformInBoxL_iff he0 a').mp ha' i
      · rw [hbc, show b (aI i) = a i from congrFun hba i, show b (a'I i) = a' i from congrFun hba' i]
        have hlt := (cube_mem_iff_vL_lt L.carrier a hc0 a').mp haa' i
        rwa [show a i - a' i = -(a' i - a i) by ring, Valuation.map_neg]
      · rw [hbd, hbd', add_sub_cancel_left]
        exact hw
    · rw [hbe]
      simpa only [PointedLocalField.HoldsAt, local_assign_one] using (hends.1 _).mpr rfl
    · rw [hbc₁]
      simpa only [PointedLocalField.HoldsAt, local_assign_one] using (hends.2.1 _).mpr rfl
    · rw [hbc₂]
      simpa only [PointedLocalField.HoldsAt, local_assign_one] using (hends.2.2 _).mpr rfl
  have h := hN₂ L hL₂ b hbL
  simpa only [left, right, comp_charSelect, hbc, hbc', hba, hba', hbd, hbd'] using h

end Pointed

end SpecializingHK.PaperIII.Section3
