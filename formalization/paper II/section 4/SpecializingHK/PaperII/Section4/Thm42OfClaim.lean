import SpecializingHK.PaperII.Section4.Statements

/-!
# Paper II, Theorem 4.2 from the Claim

This file proves the deduction "The theorem follows from the claim" in the proof of Theorem 4.2
(`paper/uniform-integration.tex`, §4.2): given `Claim42`, we deduce `Thm42` using an
`ℵ₁`-saturated model of `ACVFpt` and paper I's Lemma 4.8 (`qf_guard_1`, `qf_guard_2`), together
with downward transfer (`eventually_of_downward`) for the uniform side conditions on the `c_i` and
`V_i` from `UnifTerm.Valid`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer

namespace SpecializingHK.PaperII.Section4

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

private theorem isQF_iInf {L : Language} {A I : Type} [Finite I]
    (φ : I → L.Formula A) (hφ : ∀ i, (φ i).IsQF) : (Formula.iInf φ).IsQF := by
  have fold (xs : List I) : ((xs.map φ).foldr (· ⊓ ·) ⊤).IsQF := by
    induction xs with
    | nil => exact BoundedFormula.IsQF.top
    | cons i xs ih => exact (hφ i).inf ih
  exact fold _

private theorem holds_inf {K α : Type} [LRV.Structure K] (pt : K)
    (φ ψ : LRVpt.Formula α) (a : α → K) :
    Holds pt (φ ⊓ ψ) a ↔ Holds pt φ a ∧ Holds pt ψ a :=
  Formula.realize_inf

private theorem holds_not {K α : Type} [LRV.Structure K] (pt : K)
    (φ : LRVpt.Formula α) (a : α → K) :
    Holds pt (∼φ) a ↔ ¬ Holds pt φ a :=
  Formula.realize_not

private theorem holds_iInf {K α ι : Type} [LRV.Structure K] [Finite ι] (pt : K)
    (φ : ι → LRVpt.Formula α) (a : α → K) :
    Holds pt (Formula.iInf φ) a ↔ ∀ i, Holds pt (φ i) a :=
  Formula.realize_iInf

private theorem holds_relabel {K α β : Type} [LRV.Structure K] (pt : K)
    (φ : LRVpt.Formula α) (g : α → β) (a : β → K) :
    Holds pt (φ.relabel g) a ↔ Holds pt φ (a ∘ g) :=
  Formula.realize_relabel

private theorem holds_equal {K α : Type} [LRV.Structure K] (pt : K)
    (s t : LRVpt.Term α) (a : α → K) :
    Holds pt (s.equal t) a ↔
      s.realize (M := Section2.Pointed K pt) (Section2.Pointed.mk pt ∘ a) =
        t.realize (M := Section2.Pointed K pt) (Section2.Pointed.mk pt ∘ a) :=
  Formula.realize_equal (M := Section2.Pointed K pt)

private theorem holds_le {K α : Type} [LRV.Structure K] (pt : K)
    (s t : LRVpt.Term α) (a : α → K) :
    Holds pt (PtTerm.le s t) a ↔
      iLe (M := K) (s.realize (M := Section2.Pointed K pt) (Section2.Pointed.mk pt ∘ a))
        (t.realize (M := Section2.Pointed K pt) (Section2.Pointed.mk pt ∘ a)) :=
  Formula.realize_rel₂ (L := LRVpt) (M := Section2.Pointed K pt) (R := Sum.inl Rel.rvLe)

private theorem pointed_reduct_structure (M : Type) [S : LRVpt.Structure M] :
    letI := incl.reduct M
    let ϖ : M := LRV.con ()
    (inferInstance : LRVpt.Structure (Pointed M ϖ)) = S := by
  cases S with
  | mk f r =>
    change Structure.mk _ _ = Structure.mk f r
    apply Structure.ext
    · funext n F x
      cases F with
      | inl F => rfl
      | inr F =>
        cases n with
        | zero =>
          cases F
          exact congrArg (f (n := 0) (Sum.inr ())) (Subsingleton.elim _ x)
        | succ n => exact isEmptyElim F
    · funext n R x
      cases R with
      | inl R => rfl
      | inr R => exact isEmptyElim R

/-- There exists an `ℵ₁`-saturated model of `ACVFpt`. -/
private theorem exists_aleph1Saturated_ACVFpt :
    ∃ (U : Type) (_ : LRV.Structure U) (ϖU : U),
      ModelsTheory ϖU ACVFpt ∧ Aleph1Saturated ϖU := by
  obtain ⟨M⟩ := acvfpt_isComplete.1
  obtain ⟨U, S, hsat, ⟨f⟩⟩ :=
    CountableSaturatedExtension.exists_saturated_elementary_extension LRVpt M.Carrier
  let _ : LRVpt.Structure U := S
  let _ := incl.reduct U
  let ϖU : U := LRV.con ()
  have hS : (inferInstance : LRVpt.Structure (Pointed U ϖU)) = S := pointed_reduct_structure U
  have hU : ModelsTheory ϖU ACVFpt :=
    Eq.mpr (congrArg (fun S => @Theory.Model _ U S ACVFpt) hS)
      ((f.theory_model_iff ACVFpt).mp M.is_model)
  have hsat' : Aleph1Saturated ϖU := Eq.mpr
    (congrArg (fun S => @MarkerBridge.SatAt _ U S (Order.succ Cardinal.aleph0)) hS) hsat
  exact ⟨U, inferInstance, ϖU, hU, hsat'⟩

/-! ## Disjointification of quantifier-free guards -/

/-- The formula `φ_m ∧ ⋀_{m' < m} ¬φ_{m'}` selecting the first index `m` where `φ_m` holds. -/
private def firstGuard {A : Type} {e : ℕ} (φ : Fin e → LRVpt.Formula A) (m : Fin e) :
    LRVpt.Formula A :=
  φ m ⊓ Formula.iInf (fun m' : {m' : Fin e // m' < m} => ∼(φ m'.val))

private theorem isQF_firstGuard {A : Type} {e : ℕ} (φ : Fin e → LRVpt.Formula A)
    (hφ : ∀ m, (φ m).IsQF) (m : Fin e) : (firstGuard φ m).IsQF :=
  (hφ m).inf (isQF_iInf _ fun m' => (hφ m'.val).not)

private theorem holds_firstGuard {A K : Type} [LRV.Structure K] (pt : K) {e : ℕ}
    (φ : Fin e → LRVpt.Formula A) (m : Fin e) (s : A → K) :
    Holds pt (firstGuard φ m) s ↔ Holds pt (φ m) s ∧ ∀ m' < m, ¬ Holds pt (φ m') s := by
  simp only [firstGuard, holds_inf, holds_iInf, holds_not]
  exact and_congr_right fun _ =>
    ⟨fun h m' hm' => h ⟨m', hm'⟩, fun h m' => h m'.val m'.property⟩

private theorem exists_first {e : ℕ} {P : Fin e → Prop} (h : ∃ m, P m) :
    ∃! m, P m ∧ ∀ m' < m, ¬ P m' := by
  classical
  let S := Finset.univ.filter P
  have hs : S.Nonempty := h.imp fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
  let m := S.min' hs
  have hm : P m := (Finset.mem_filter.mp (Finset.min'_mem S hs)).2
  have hl : ∀ m' < m, ¬ P m' := fun m' hlt hm' =>
    (not_le_of_gt hlt) (Finset.min'_le S m' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩))
  exact ⟨m, ⟨hm, hl⟩, fun m' hm' => le_antisymm
    (le_of_not_gt fun hgt => hm'.2 m hgt hm)
    (le_of_not_gt fun hlt => hl m' hlt hm'.1)⟩

/-- Evaluation of `unifRHS` on a sigma family reindexed to `Fin` when a unique guard holds. -/
private theorem unifRHS_reindexed {p l e : ℕ} (count : Fin e → ℕ)
    (eqv : (Σ m : Fin e, Fin (count m)) ≃ Fin (∑ m, count m))
    (β' : Fin e → LRVpt.Formula (Fin p ⊕ Fin 0))
    (fam : (m : Fin e) → Fin (count m) → UnifTerm p l)
    (L : PointedLocalField) (b : Fin p → L.carrier) (s : Fin l → ℝ)
    (m₀ : Fin e) (hm₀ : L.HoldsAt (β' m₀) b Fin.elim0)
    (huniq : ∀ m, L.HoldsAt (β' m) b Fin.elim0 → m = m₀) :
    unifRHS (fun i => β' (eqv.symm i).1) (fun i => fam (eqv.symm i).1 (eqv.symm i).2) L b s =
      ∑ k : Fin (count m₀), (fam m₀ k).valueL L b s := by
  classical
  unfold unifRHS
  rw [← Equiv.sum_comp eqv]
  have hterm :
      (∑ x : Σ m : Fin e, Fin (count m),
        if L.HoldsAt (β' (eqv.symm (eqv x)).1) b Fin.elim0 then
          (fam (eqv.symm (eqv x)).1 (eqv.symm (eqv x)).2).valueL L b s else 0) =
      ∑ x : Σ m : Fin e, Fin (count m),
        if L.HoldsAt (β' x.1) b Fin.elim0 then (fam x.1 x.2).valueL L b s else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [eqv.symm_apply_apply]
  rw [hterm, Fintype.sum_sigma, Finset.sum_eq_single m₀]
  · simp only [hm₀, ↓reduceIte]
  · intro m _ hm
    have hnot : ¬ L.HoldsAt (β' m) b Fin.elim0 := fun h => hm (huniq m h)
    simp only [hnot, ↓reduceIte, Finset.sum_const_zero]
  · intro h
    exact (h (Finset.mem_univ m₀)).elim

/-! ## Local-field transfer of `UnifTerm.Valid` -/

private def vfZeroT {α : Type} : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfZero) Fin.elim0

private theorem realize_vfZeroT {K α : Type} [LRV.Structure K] (pt : K) (a : α → K) :
    (vfZeroT : LRVpt.Term α).realize (M := Section2.Pointed K pt) (Section2.Pointed.mk pt ∘ a) =
      iVFZero :=
  (Term.realize_func (L := LRVpt) (M := Section2.Pointed K pt) (Section2.Pointed.mk pt ∘ a)
    (Sum.inl Fn.vfZero) Fin.elim0).trans
    (congrArg (Structure.funMap (L := LRV) (M := K) Fn.vfZero) (Subsingleton.elim _ _))

private theorem realize_rvZeroT {K α : Type} [LRV.Structure K] (pt : K) (a : α → K) :
    (PtTerm.rvZero : LRVpt.Term α).realize (M := Section2.Pointed K pt) (Section2.Pointed.mk pt ∘ a) =
      iRVZero :=
  (Term.realize_func (L := LRVpt) (M := Section2.Pointed K pt) (Section2.Pointed.mk pt ∘ a)
    (Sum.inl Fn.rvZero) Fin.elim0).trans
    (congrArg (Structure.funMap (L := LRV) (M := K) Fn.rvZero) (Subsingleton.elim _ _))

private theorem vrv_eq_of_val_eq (L : PointedLocalField) (u v : L.RV)
    (h : RVCalc.vrv (vL L.carrier) u = RVCalc.vrv (vL L.carrier) v) :
    vrv L.carrier u = vrv L.carrier v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v =>
      obtain ⟨y, hy, hrv⟩ := RVCalc.rv_surjective (vL L.carrier) v
      rw [← hrv, RVCalc.vrv_rv] at h
      exact (((vL L.carrier).ne_zero_iff.mpr hy) h.symm).elim
  | some u =>
    obtain ⟨x, hx, hux⟩ := RVCalc.rv_surjective (vL L.carrier) u
    cases v with
    | none =>
      rw [← hux, RVCalc.vrv_rv] at h
      exact (((vL L.carrier).ne_zero_iff.mpr hx) h).elim
    | some v =>
      obtain ⟨y, hy, hvy⟩ := RVCalc.rv_surjective (vL L.carrier) v
      rw [← hux, ← hvy, RVCalc.vrv_rv, RVCalc.vrv_rv] at h
      change (vrvZ L.carrier u : WithTop ℤ) = (vrvZ L.carrier v : WithTop ℤ)
      rw [vrvZ_rv hx hux, vrvZ_rv hy hvy, (vL_eq_iff hx hy).mp h]

private theorem eventually_definesNonzeroVFL_of_valid {U : Type} [LRV.Structure U] {ϖU : U}
    (hU : ModelsTheory ϖU ACVFpt) {p l : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin 0)) (hB : B.IsQF)
    (D : UnifTerm p l) (hD : D.Valid B) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ b : Fin p → L.carrier, L.HoldsAt B b Fin.elim0 →
        DefinesNonzeroVFL D.c L (L.assign b Fin.elim0) := by
  let α := Fin p ⊕ Fin 0
  let γ := Fin D.r ⊕ Fin 0
  let B' : LRVpt.Formula (Empty ⊕ α) := B.relabel Sum.inr
  let C' : LRVpt.Formula ((Empty ⊕ α) ⊕ γ) := D.c.relabel (Sum.map Sum.inr id)
  let nzVF : LRVpt.Formula ((Empty ⊕ α) ⊕ γ) :=
    Formula.iInf fun i : Fin D.r => ∼((Term.var (Sum.inr (Sum.inl i))).equal vfZeroT)
  have hB' : B'.IsQF := isQF_relabel hB Sum.inr
  have hC' : C'.IsQF := isQF_relabel hD.2.1 (Sum.map Sum.inr id)
  have hnzVF : nzVF.IsQF := isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF.not
  let θ : LRVpt.Formula (Empty ⊕ α) := B'.imp (exUniqueT C' ⊓ allT (C'.imp nzVF))
  let σ : LRVpt.Sentence := allT θ
  have hdown : Downward σ :=
    (Downward.imp_of_isQF hB'
      ((downward_exUniqueT hC').inf (downward_of_isQF (hC'.imp hnzVF)).allT)).allT
  have hC'_iff {K : Type} [LRV.Structure K] (pt : K) (e : Empty → K) (b : α → K) (z : γ → K) :
      Holds pt C' (Sum.elim (Sum.elim e b) z) ↔ Holds pt D.c (Sum.elim b z) := by
    rw [holds_relabel]
    have hcomp : Sum.elim (Sum.elim e b) z ∘ Sum.map Sum.inr id = Sum.elim b z := by
      funext x
      cases x <;> rfl
    exact (congrArg (Holds pt D.c) hcomp).to_iff
  have hnzVF_iff {K : Type} [LRV.Structure K] (pt : K) (e : Empty → K) (b : α → K) (z : γ → K) :
      Holds pt nzVF (Sum.elim (Sum.elim e b) z) ↔ ∀ i : Fin D.r, z (Sum.inl i) ≠ iVFZero := by
    simp only [nzVF, holds_iInf, holds_not, holds_equal, Term.realize_var,
      Function.comp_apply, Sum.elim_inr, realize_vfZeroT]
    rfl
  have hB'_iff {K : Type} [LRV.Structure K] (pt : K) (e : Empty → K) (b : α → K) :
      Holds pt B' (Sum.elim e b) ↔ Holds pt B b :=
    holds_relabel pt B Sum.inr (Sum.elim e b)
  have hσU : Models ϖU σ := by
    change Holds ϖU (allT θ) (default : Empty → U)
    apply (holds_allT ϖU θ default).mpr
    intro b hbS
    apply Formula.realize_imp.mpr
    intro hbB
    obtain ⟨z, hz, hcz, huniq⟩ := (hD.2.2 U ϖU hU).2 b hbS ((hB'_iff ϖU default b).mp hbB)
    have hsortz : IsSorted (Sum.elim z Fin.elim0 : γ → U) :=
      ⟨fun i => (hz i).1, fun j => j.elim0⟩
    have hdecomp (w : γ → U) : w = Sum.elim (w ∘ Sum.inl) Fin.elim0 := by
      funext x
      rcases x with i | j
      · rfl
      · exact j.elim0
    apply Formula.realize_inf.mpr
    constructor
    · apply (holds_exUniqueT ϖU C' _).mpr
      refine ⟨⟨Sum.elim z Fin.elim0, hsortz⟩, (hC'_iff ϖU default b _).mpr hcz, ?_⟩
      rintro ⟨w, hwS⟩ hwC
      apply Subtype.ext
      have hwC' : Holds ϖU D.c (Sum.elim b (Sum.elim (w ∘ Sum.inl) Fin.elim0)) := by
        rw [← hdecomp w]
        exact (hC'_iff ϖU default b w).mp hwC
      have heq : w ∘ Sum.inl = z := huniq (w ∘ Sum.inl) hwS.1 hwC'
      exact (hdecomp w).trans (congrArg (fun u => Sum.elim u Fin.elim0) heq)
    · apply (holds_allT ϖU (C'.imp nzVF) _).mpr
      intro w hwS
      apply Formula.realize_imp.mpr
      intro hwC
      have hwC' : Holds ϖU D.c (Sum.elim b (Sum.elim (w ∘ Sum.inl) Fin.elim0)) := by
        rw [← hdecomp w]
        exact (hC'_iff ϖU default b w).mp hwC
      have heq : w ∘ Sum.inl = z := huniq (w ∘ Sum.inl) hwS.1 hwC'
      apply (hnzVF_iff ϖU default b w).mpr
      intro i
      change (w ∘ Sum.inl) i ≠ iVFZero
      rw [heq]
      exact (hz i).2
  obtain ⟨N, hN⟩ := eventually_of_downward hdown hU hσU
  refine ⟨N, fun L hp b hbB => ?_⟩
  let e : Empty → Pointed L.K L.pt := default
  have hσL : Holds L.pt (allT θ) e := hN L hp
  have hb' := (PointedLocalField.holds_allT L θ e).mp hσL b Fin.elim0
  obtain ⟨hexU, hallNz⟩ :=
    Formula.realize_inf.mp (Formula.realize_imp.mp hb' ((hB'_iff L.pt e _).mpr hbB))
  obtain ⟨⟨z, z0⟩, hzC, hzUniq⟩ := (PointedLocalField.holds_exUniqueT L C' _).mp hexU
  have hz0 : z0 = Fin.elim0 := Subsingleton.elim _ _
  subst hz0
  have hzC' : Holds L.pt D.c (Sum.elim (L.assign b Fin.elim0) (L.assign z Fin.elim0)) :=
    (hC'_iff L.pt e _ _).mp hzC
  have hzNz : ∀ i : Fin D.r, z i ≠ 0 := by
    have h1 := (PointedLocalField.holds_allT L (C'.imp nzVF) _).mp hallNz z Fin.elim0
    have h2 := (hnzVF_iff L.pt e _ _).mp (Formula.realize_imp.mp h1 hzC)
    intro i
    have hi := h2 i
    change (Sum.inl (z i) : L.K) ≠ iVFZero at hi
    rw [ACVFQE.Models.ConcreteValued.vfZero_eq (vL L.carrier)] at hi
    exact fun h0 => hi (congrArg Sum.inl h0)
  refine ⟨z, hzNz, hzC', fun z' hz' => ?_⟩
  exact congrArg Prod.fst (hzUniq (z', Fin.elim0) ((hC'_iff L.pt e _ _).mpr hz'))

private theorem eventually_vrvConstL_of_valid {U : Type} [LRV.Structure U] {ϖU : U}
    (hU : ModelsTheory ϖU ACVFpt) {p l : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin 0))
    (D : UnifTerm p l) (hD : D.Valid B) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ b : Fin p → L.carrier, VrvConstL D.V L b := by
  let α := Fin p ⊕ Fin 0
  let γ := Fin 0 ⊕ Fin D.m
  -- First sentence: every point of `V` has nonzero (`≠ ∞`) RV coordinates.
  let V₁ : LRVpt.Formula ((Empty ⊕ α) ⊕ γ) := D.V.relabel (Sum.map Sum.inr id)
  let nzRV : LRVpt.Formula ((Empty ⊕ α) ⊕ γ) :=
    Formula.iInf fun j : Fin D.m => ∼((Term.var (Sum.inr (Sum.inr j))).equal PtTerm.rvZero)
  let σ₁ : LRVpt.Sentence := allT (allT (V₁.imp nzRV))
  have hV₁ : V₁.IsQF := isQF_relabel hD.1 (Sum.map Sum.inr id)
  have hnzRV : nzRV.IsQF := isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF.not
  have hV₁_iff {K : Type} [LRV.Structure K] (pt : K) (e : Empty → K) (b : α → K) (u : γ → K) :
      Holds pt V₁ (Sum.elim (Sum.elim e b) u) ↔ Holds pt D.V (Sum.elim b u) := by
    rw [holds_relabel]
    have hcomp : Sum.elim (Sum.elim e b) u ∘ Sum.map Sum.inr id = Sum.elim b u := by
      funext x
      cases x <;> rfl
    exact (congrArg (Holds pt D.V) hcomp).to_iff
  have hnzRV_iff {K : Type} [LRV.Structure K] (pt : K) (e : Empty → K) (b : α → K) (u : γ → K) :
      Holds pt nzRV (Sum.elim (Sum.elim e b) u) ↔ ∀ j : Fin D.m, u (Sum.inr j) ≠ iRVZero := by
    simp only [nzRV, holds_iInf, holds_not, holds_equal, Term.realize_var,
      Function.comp_apply, Sum.elim_inr, realize_rvZeroT]
    rfl
  have hdecompRV {K : Type} (u : γ → K) : u = Sum.elim Fin.elim0 (u ∘ Sum.inr) := by
    funext x
    rcases x with i | j
    · exact i.elim0
    · rfl
  have hσ₁U : Models ϖU σ₁ := by
    change Holds ϖU (allT (allT (V₁.imp nzRV))) (default : Empty → U)
    apply (holds_allT ϖU _ default).mpr
    intro b hbS
    apply (holds_allT ϖU _ _).mpr
    intro u huS
    apply Formula.realize_imp.mpr
    intro huV
    have huV' : Holds ϖU D.V (Sum.elim b (Sum.elim Fin.elim0 (u ∘ Sum.inr))) := by
      rw [← hdecompRV u]
      exact (hV₁_iff ϖU default b u).mp huV
    have hnz := ((hD.2.2 U ϖU hU).1 b hbS).1 (u ∘ Sum.inr) huS.2 huV'
    exact (hnzRV_iff ϖU default b u).mpr hnz.2
  obtain ⟨N₁, hN₁⟩ := eventually_of_downward (downward_of_isQF (hV₁.imp hnzRV)).allT.allT hU hσ₁U
  -- Second sentence: `vrv` is constant on every fibre `V_b`.
  let f₂₁ : α ⊕ γ → ((Empty ⊕ α) ⊕ γ) ⊕ γ :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)
  let f₂₂ : α ⊕ γ → ((Empty ⊕ α) ⊕ γ) ⊕ γ :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inr) Sum.inr
  let V₂₁ : LRVpt.Formula (((Empty ⊕ α) ⊕ γ) ⊕ γ) := D.V.relabel f₂₁
  let V₂₂ : LRVpt.Formula (((Empty ⊕ α) ⊕ γ) ⊕ γ) := D.V.relabel f₂₂
  let sameVrv : LRVpt.Formula (((Empty ⊕ α) ⊕ γ) ⊕ γ) :=
    Formula.iInf fun j : Fin D.m =>
      vrvEqF (Term.var (Sum.inl (Sum.inr (Sum.inr j)))) (Term.var (Sum.inr (Sum.inr j)))
  let σ₂ : LRVpt.Sentence := allT (allT (allT ((V₂₁ ⊓ V₂₂).imp sameVrv)))
  have hV₂₁ : V₂₁.IsQF := isQF_relabel hD.1 f₂₁
  have hV₂₂ : V₂₂.IsQF := isQF_relabel hD.1 f₂₂
  have hsameVrv : sameVrv.IsQF := isQF_iInf _ fun _ =>
    ((BoundedFormula.IsAtomic.rel (L := LRVpt) (Sum.inl Rel.rvLe) _).isQF).inf
      (BoundedFormula.IsAtomic.rel (L := LRVpt) (Sum.inl Rel.rvLe) _).isQF
  have hV₂₁_iff {K : Type} [LRV.Structure K] (pt : K) (e : Empty → K) (b : α → K)
      (u u' : γ → K) :
      Holds pt V₂₁ (Sum.elim (Sum.elim (Sum.elim e b) u) u') ↔ Holds pt D.V (Sum.elim b u) := by
    rw [holds_relabel]
    have hcomp : Sum.elim (Sum.elim (Sum.elim e b) u) u' ∘ f₂₁ = Sum.elim b u := by
      funext x
      cases x <;> rfl
    exact (congrArg (Holds pt D.V) hcomp).to_iff
  have hV₂₂_iff {K : Type} [LRV.Structure K] (pt : K) (e : Empty → K) (b : α → K)
      (u u' : γ → K) :
      Holds pt V₂₂ (Sum.elim (Sum.elim (Sum.elim e b) u) u') ↔ Holds pt D.V (Sum.elim b u') := by
    rw [holds_relabel]
    have hcomp : Sum.elim (Sum.elim (Sum.elim e b) u) u' ∘ f₂₂ = Sum.elim b u' := by
      funext x
      cases x <;> rfl
    exact (congrArg (Holds pt D.V) hcomp).to_iff
  have hvrvEq_iff {K : Type} [LRV.Structure K] (pt : K) {β : Type} (a : β → K) (i₁ i₂ : β) :
      Holds pt (vrvEqF (Term.var i₁) (Term.var i₂)) a ↔
        iLe (M := K) (a i₁) (a i₂) ∧ iLe (M := K) (a i₂) (a i₁) := by
    simp only [vrvEqF, holds_inf, holds_le, Term.realize_var, Function.comp_apply]
    rfl
  have hsameVrv_iff {K : Type} [LRV.Structure K] (pt : K) (e : Empty → K) (b : α → K)
      (u u' : γ → K) :
      Holds pt sameVrv (Sum.elim (Sum.elim (Sum.elim e b) u) u') ↔
        ∀ j : Fin D.m, iLe (M := K) (u (Sum.inr j)) (u' (Sum.inr j)) ∧
          iLe (M := K) (u' (Sum.inr j)) (u (Sum.inr j)) := by
    rw [holds_iInf]
    refine forall_congr' fun j => ?_
    simpa only [Sum.elim_inl, Sum.elim_inr] using
      hvrvEq_iff pt (Sum.elim (Sum.elim (Sum.elim e b) u) u')
        (Sum.inl (Sum.inr (Sum.inr j))) (Sum.inr (Sum.inr j))
  have hσ₂U : Models ϖU σ₂ := by
    change Holds ϖU (allT (allT (allT ((V₂₁ ⊓ V₂₂).imp sameVrv)))) (default : Empty → U)
    apply (holds_allT ϖU _ default).mpr
    intro b hbS
    apply (holds_allT ϖU _ _).mpr
    intro u huS
    apply (holds_allT ϖU _ _).mpr
    intro u' hu'S
    apply Formula.realize_imp.mpr
    intro hboth
    obtain ⟨huV, hu'V⟩ := Formula.realize_inf.mp hboth
    have huV' : Holds ϖU D.V (Sum.elim b (Sum.elim Fin.elim0 (u ∘ Sum.inr))) := by
      rw [← hdecompRV u]
      exact (hV₂₁_iff ϖU default b u u').mp huV
    have hu'V' : Holds ϖU D.V (Sum.elim b (Sum.elim Fin.elim0 (u' ∘ Sum.inr))) := by
      rw [← hdecompRV u']
      exact (hV₂₂_iff ϖU default b u u').mp hu'V
    have hconst := ((hD.2.2 U ϖU hU).1 b hbS).2 (u ∘ Sum.inr) (u' ∘ Sum.inr) huS.2 hu'S.2 huV' hu'V'
    apply (hsameVrv_iff ϖU default b u u').mpr
    intro j
    exact (hvrvEq_iff ϖU ![u (Sum.inr j), u' (Sum.inr j)] 0 1).mp (hconst j)
  obtain ⟨N₂, hN₂⟩ :=
    eventually_of_downward (downward_of_isQF ((hV₂₁.inf hV₂₂).imp hsameVrv)).allT.allT.allT hU hσ₂U
  refine ⟨max N₁ N₂, fun L hp b => ?_⟩
  let e : Empty → Pointed L.K L.pt := default
  constructor
  · intro u hu j
    have h1 : Holds L.pt (allT (allT (V₁.imp nzRV))) e := hN₁ L ((le_max_left _ _).trans_lt hp)
    have h2 := (PointedLocalField.holds_allT L _ e).mp h1 b Fin.elim0
    have h3 := (PointedLocalField.holds_allT L _ _).mp h2 Fin.elim0 u
    have h4 := (hnzRV_iff L.pt e _ _).mp (Formula.realize_imp.mp h3 ((hV₁_iff L.pt e _ _).mpr hu)) j
    change (Sum.inr (u j) : L.K) ≠ iRVZero at h4
    rw [ACVFQE.Models.ConcreteValued.rvZero_eq (vL L.carrier)] at h4
    exact fun hnone => h4 (congrArg Sum.inr hnone)
  · intro u hu u' hu' j
    have h1 : Holds L.pt (allT (allT (allT ((V₂₁ ⊓ V₂₂).imp sameVrv)))) e :=
      hN₂ L ((le_max_right _ _).trans_lt hp)
    have h2 := (PointedLocalField.holds_allT L _ e).mp h1 b Fin.elim0
    have h3 := (PointedLocalField.holds_allT L _ _).mp h2 Fin.elim0 u
    have h4 := (PointedLocalField.holds_allT L _ _).mp h3 Fin.elim0 u'
    have hboth : Holds L.pt (V₂₁ ⊓ V₂₂)
        (Sum.elim (Sum.elim (Sum.elim e (L.assign b Fin.elim0)) (L.assign Fin.elim0 u))
          (L.assign Fin.elim0 u')) :=
      Formula.realize_inf.mpr ⟨(hV₂₁_iff L.pt e _ _ _).mpr hu, (hV₂₂_iff L.pt e _ _ _).mpr hu'⟩
    have hle := (hsameVrv_iff L.pt e _ _ _).mp (Formula.realize_imp.mp h4 hboth) j
    have hle₁ : RVCalc.vrv (vL L.carrier) (u' j) ≤ RVCalc.vrv (vL L.carrier) (u j) :=
      (ACVFQE.Models.ConcreteValued.le_inr (vL L.carrier) (u j) (u' j)).mp hle.1
    have hle₂ : RVCalc.vrv (vL L.carrier) (u j) ≤ RVCalc.vrv (vL L.carrier) (u' j) :=
      (ACVFQE.Models.ConcreteValued.le_inr (vL L.carrier) (u' j) (u j)).mp hle.2
    exact vrv_eq_of_val_eq L (u j) (u' j) (le_antisymm hle₂ hle₁)

/-! ## Theorem 4.2 from the Claim -/

/-- **Theorem 4.2** follows from **Claim 4.2** (`paper/uniform-integration.tex`, line 372). -/
theorem thm42_of_claim42 (hClaim : Claim42) : Thm42 := by
  classical
  intro p k l B A G hHyp
  have hB : B.IsQF := hHyp.1
  obtain ⟨U, sU, ϖU, hU, hsat⟩ := exists_aleph1Saturated_ACVFpt
  let _ : LRV.Structure U := sU
  let J := {b : Fin p ⊕ Fin 0 → U // IsSorted b ∧ Holds ϖU B b}
  have hstep (j : J) :
      ∃ (r : ℕ) (D : Fin r → UnifTerm p l) (Θ φ : LRVpt.Formula (Fin p ⊕ Fin 0)),
        (∀ i, (D i).Valid B) ∧ IsCertificate (PD A G D) Θ ∧
        φ.IsQF ∧ Holds ϖU φ j.val ∧
        ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
          ∀ b' : Fin p ⊕ Fin 0 → K, IsSorted b' → Holds ϖ φ b' → Holds ϖ Θ b' := by
    obtain ⟨r, D, Θ, hvalid, hcert, hΘ⟩ :=
      hClaim B A G hHyp U ϖU hU j.val j.property.1 j.property.2
    obtain ⟨φ, hφQF, hφb, hφΘ⟩ := qf_guard_1 ϖU j.val j.property.1 Θ
      (fun K _ ϖ hK b' hb' hiff => hΘ K ϖ hK b' hb' fun ψ hψ => (hiff ψ hψ).symm)
    exact ⟨r, D, Θ, φ, hvalid, hcert, hφQF, hφb, hφΘ⟩
  choose rj Dj Θj φj hvalidj hcertj hφQFj hφbj hφΘj using hstep
  obtain ⟨N₀, js, hguard⟩ := qf_guard_2 ϖU hU hsat B hB φj Θj hφQFj hφΘj
    (fun b hbS hbB => ⟨⟨b, hbS, hbB⟩, hφbj ⟨b, hbS, hbB⟩⟩)
  let e : ℕ := Fintype.card js
  let E : Fin e ≃ js := (Fintype.equivFin js).symm
  let idx (m : Fin e) : J := (E m).val
  let φ (m : Fin e) : LRVpt.Formula (Fin p ⊕ Fin 0) := φj (idx m)
  let Θ (m : Fin e) : LRVpt.Formula (Fin p ⊕ Fin 0) := Θj (idx m)
  let count (m : Fin e) : ℕ := rj (idx m)
  let fam (m : Fin e) : Fin (count m) → UnifTerm p l := Dj (idx m)
  let β' (m : Fin e) : LRVpt.Formula (Fin p ⊕ Fin 0) := firstGuard φ m
  let r : ℕ := ∑ m : Fin e, count m
  let eqv : (Σ m : Fin e, Fin (count m)) ≃ Fin r := finSigmaFinEquiv
  let β (i : Fin r) : LRVpt.Formula (Fin p ⊕ Fin 0) := β' (eqv.symm i).1
  let D (i : Fin r) : UnifTerm p l := fam (eqv.symm i).1 (eqv.symm i).2
  have hβQF (i : Fin r) : (β i).IsQF :=
    isQF_firstGuard φ (fun m => hφQFj (idx m)) (eqv.symm i).1
  have hDvalid (i : Fin r) : (D i).Valid B :=
    hvalidj (idx (eqv.symm i).1) (eqv.symm i).2
  have hNc (i : Fin r) :
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
        ∀ b : Fin p → L.carrier, L.HoldsAt B b Fin.elim0 →
          DefinesNonzeroVFL (D i).c L (L.assign b Fin.elim0) :=
    eventually_definesNonzeroVFL_of_valid hU B hB (D i) (hDvalid i)
  have hNV (i : Fin r) :
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
        ∀ b : Fin p → L.carrier, VrvConstL (D i).V L b :=
    eventually_vrvConstL_of_valid hU B (D i) (hDvalid i)
  choose Nc hNc using hNc
  choose NV hNV using hNV
  let N : ℕ := max N₀ (max (Finset.univ.sup Nc) (Finset.univ.sup NV))
  refine ⟨N, r, β, D, hβQF, hDvalid, fun L hp b hbB => ?_⟩
  have hp₀ : N₀ < L.p := (le_max_left _ _).trans_lt hp
  have hpC (i : Fin r) : Nc i < L.p :=
    ((Finset.le_sup (Finset.mem_univ i)).trans
      ((le_max_left _ _).trans (le_max_right _ _))).trans_lt hp
  have hpV (i : Fin r) : NV i < L.p :=
    ((Finset.le_sup (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hp
  obtain ⟨hcov, himp⟩ := hguard L hp₀
  obtain ⟨j, hj, hφL⟩ := hcov b Fin.elim0 hbB
  have hex : ∃ m : Fin e, L.HoldsAt (φ m) b Fin.elim0 := by
    refine ⟨E.symm ⟨j, hj⟩, ?_⟩
    simpa only [φ, idx, Equiv.apply_symm_apply] using hφL
  obtain ⟨m₀, hm₀, hm₀Uniq⟩ := exists_first hex
  have hβ'm₀ : L.HoldsAt (β' m₀) b Fin.elim0 :=
    (holds_firstGuard L.pt φ m₀ (L.assign b Fin.elim0)).mpr hm₀
  have hβ'uniq (m : Fin e) (hm : L.HoldsAt (β' m) b Fin.elim0) : m = m₀ :=
    hm₀Uniq m ((holds_firstGuard L.pt φ m (L.assign b Fin.elim0)).mp hm)
  have hΘm₀ : L.HoldsAt (Θ m₀) b Fin.elim0 :=
    himp (idx m₀) (E m₀).property b Fin.elim0 hm₀.1
  have hPD : PD A G (fam m₀) L b Fin.elim0 :=
    hcertj (idx m₀) L b Fin.elim0 hΘm₀
  refine ⟨fun i => hNc i L (hpC i) b hbB, fun i => hNV i L (hpV i) b, hPD.2.2.1, ?_, ?_⟩
  · intro i hβi
    change L.HoldsAt (β' (eqv.symm i).1) b Fin.elim0 at hβi
    change ExpWitness A G (fam (eqv.symm i).1 (eqv.symm i).2) L b
    generalize eqv.symm i = x at hβi ⊢
    rcases x with ⟨m, k'⟩
    have hm : m = m₀ := hβ'uniq m hβi
    subst hm
    exact hPD.2.2.2.1 k'
  · intro s hs
    rw [hPD.2.2.2.2 s hs]
    exact (unifRHS_reindexed count eqv β' fam L b s m₀ hβ'm₀ hβ'uniq).symm

end SpecializingHK.PaperII.Section4
