import SpecializingHK.PaperIII.Section3.Uniform

/-! Quantifier-free codes with field parameters over a henselian realization. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 FourierSection2

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4
open SpecializingHK.PaperII.Section5.CertificateCodes

private theorem subst_isQF {α β : Type} {φ : LRVpt.Formula α}
    (hφ : φ.IsQF) (f : α → LRVpt.Term β) : (φ.subst f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ h₁ h₂ => exact h₁.imp h₂

/-- Apply a term substitution to the left variables, keeping the right variables. -/
private def extendSubst {α β γ : Type} (f : α → LRVpt.Term β) :
    α ⊕ γ → LRVpt.Term (β ⊕ γ) :=
  Sum.elim (fun i => (f i).relabel Sum.inl) (Term.var ∘ Sum.inr)

private theorem realize_extendSubst {M α β γ : Type} [LRV.Structure M] (pt : M)
    (f : α → LRVpt.Term β) (a : β → M) (b : γ → M) :
    (fun i => (extendSubst f i).realize (M := Pointed M pt) (Sum.elim a b)) =
      Sum.elim (fun i => (f i).realize (M := Pointed M pt) a) b := by
  funext i
  rcases i with i | i
  · simp [extendSubst, Term.realize_relabel]
  · rfl

private theorem holds_subst {M α β : Type} [LRV.Structure M] (pt : M)
    (φ : LRVpt.Formula α) (f : α → LRVpt.Term β) (v : β → M) :
    Holds pt (φ.subst f) v ↔ Holds pt φ (fun i => (f i).realize (M := Pointed M pt) v) :=
  BoundedFormula.realize_subst

private def vfParameterSubst (p q : ℕ) :
    (Fin p ⊕ Fin q) → LRVpt.Term (Fin (p + q) ⊕ Fin 0) :=
  Sum.elim (fun j => Term.var (Sum.inl (Fin.castAdd q j)))
    (fun j => PtTerm.rv (Term.var (Sum.inl (Fin.natAdd p j))))

private def vfParameterCode {p q k : ℕ} (A : VFCode p q k) : VFCode (p + q) 0 k where
  m := A.m
  dom := A.dom.subst (extendSubst (vfParameterSubst p q))
  form := ⟨A.form.r, fun j =>
    ⟨(A.form.pres j).n, (A.form.pres j).pos,
      (A.form.pres j).graph.subst (extendSubst (extendSubst (vfParameterSubst p q)))⟩⟩

private theorem base_rel_one (R : HenRealization) (r : LRV.Relations 1) (x : R.base) :
    Structure.RelMap (L := LRV) r ![x.val] ↔ Structure.RelMap (L := LRV) r ![x] := by
  have h : R.S.base.subtype ∘ ![x] = ![x.val] := by
    funext i
    fin_cases i
    rfl
  simpa only [h] using R.S.base.subtype.map_rel r ![x]

/-- Every measured VF object over a henselian realization has a quantifier-free code with
parameters drawn only from its VF sort. -/
theorem exists_vfCode_realizing_vf (R : HenRealization) {k : ℕ} (W : VFCode.Obj R k) :
    ∃ (p : ℕ) (m : Fin p → VF R.M) (A : VFCode p 0 k),
      (∀ j, (m j).val ∈ R.S.base) ∧ A.IsQF ∧ A.Realizes R (vfAssign m) W := by
  obtain ⟨p, q, s, A, hs, hA, hW⟩ := exists_vfCode_realizing R W
  have sortedVF (j : Fin p) : iVF (s (Sum.inl j)).val :=
    (base_rel_one R Rel.memVF _).mpr (hs.1 j)
  have sortedRV (j : Fin q) : iRV (s (Sum.inr j)).val :=
    (base_rel_one R Rel.memRV _).mpr (hs.2 j)
  have hLift (j : Fin q) : ∃ a : R.M, a ∈ R.S.base ∧ iVF a ∧ iRv a = (s (Sum.inr j)).val :=
    R.hens.vfGenerated _ (s (Sum.inr j)).property (sortedRV j)
  choose a ha hVF hrv using hLift
  let v (j : Fin p) : VF R.M := ⟨(s (Sum.inl j)).val, sortedVF j⟩
  let w (j : Fin q) : VF R.M := ⟨a j, hVF j⟩
  let m := Fin.append v w
  have hm (j : Fin (p + q)) : (m j).val ∈ R.S.base := by
    refine Fin.addCases (fun l => ?_) (fun r => ?_) j
    · simpa only [m, Fin.append_left] using (s (Sum.inl l)).property
    · simpa only [m, Fin.append_right] using ha r
  have hSub :
      (fun i => (vfParameterSubst p q i).realize (M := Pointed R.M R.ϖ) (vfAssign m)) =
        Subtype.val ∘ s := by
    funext i
    rcases i with i | i
    · simp [vfParameterSubst, vfAssign, m, v]
    · change (PtTerm.rv (Term.var (Sum.inl (Fin.natAdd p i)))).realize
        (M := Pointed R.M R.ϖ) (vfAssign m) = (s (Sum.inr i)).val
      rw [show (PtTerm.rv (Term.var (Sum.inl (Fin.natAdd p i)))).realize
          (M := Pointed R.M R.ϖ) (vfAssign m) = iRv ((m (Fin.natAdd p i)).val) from
        Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvMap)]
      simpa only [m, Fin.append_right, w] using hrv i
  refine ⟨p + q, m, vfParameterCode A, hm, ⟨subst_isQF hA.1 _, fun j => subst_isQF (hA.2 j) _⟩,
    ⟨hW.arity, ?_, ?_⟩⟩
  · intro x t
    refine (hW.dom x t).trans ?_
    simp only [vfParameterCode, holds_subst, realize_extendSubst, hSub]
  · intro z
    obtain ⟨γ, hγ, hform⟩ := hW.form z
    refine ⟨γ, fun j => ?_, hform⟩
    obtain ⟨t, ht, hγj⟩ := hγ j
    refine ⟨t, fun t' ht' => ?_, hγj⟩
    simpa only [vfParameterCode, holds_subst, realize_extendSubst, hSub] using ht t' ht'

/-- Collect a finite family of VF tuples into a single tuple. -/
theorem exists_common_vf_params (R : HenRealization) {ι : Type} [Fintype ι]
    (p : ι → ℕ) (m : ∀ i, Fin (p i) → VF R.M)
    (hm : ∀ i j, (m i j).val ∈ R.S.base) :
    ∃ (n : ℕ) (b : Fin n → VF R.M) (f : ∀ i, Fin (p i) → Fin n),
      (∀ j, (b j).val ∈ R.S.base) ∧ ∀ i j, b (f i j) = m i j := by
  let index := Σ i, Fin (p i)
  let e := Fintype.equivFin index
  let b (j : Fin (Fintype.card index)) : VF R.M := m (e.symm j).1 (e.symm j).2
  refine ⟨_, b, fun i j => e ⟨i, j⟩, fun j => hm _ _, fun i j => ?_⟩
  exact congrArg (fun j : index => m j.1 j.2) (e.symm_apply_apply ⟨i, j⟩)

/-- Relabel a VF-only code along a map of parameter indices. -/
theorem relabel_vfParams_realizes (R : HenRealization) {p n k : ℕ} {A : VFCode p 0 k}
    {W : VFCode.Obj R k} {m : Fin p → VF R.M} {b : Fin n → VF R.M}
    (f : Fin p → Fin n) (hf : ∀ j, b (f j) = m j) (hA : A.Realizes R (vfAssign m) W) :
    (relabelParams A (Sum.map f id)).Realizes R (vfAssign b) W := by
  apply relabelParams_realizes R
  have h : vfAssign b ∘ Sum.map f id = vfAssign m := by
    funext j
    rcases j with j | j
    · exact congrArg Subtype.val (hf j)
    · exact j.elim0
  rwa [h]

/-- A finite family of measured VF objects has quantifier-free codes over a common VF tuple. -/
theorem exists_vfCodes_realizing_vf (R : HenRealization) {ι : Type} [Fintype ι]
    (k : ι → ℕ) (W : ∀ i, VFCode.Obj R (k i)) :
    ∃ (p : ℕ) (m : Fin p → VF R.M) (A : ∀ i, VFCode p 0 (k i)),
      (∀ j, (m j).val ∈ R.S.base) ∧ ∀ i, (A i).IsQF ∧ (A i).Realizes R (vfAssign m) (W i) := by
  choose p m A hm hqf hA using fun i => exists_vfCode_realizing_vf R (W i)
  obtain ⟨n, b, f, hb, hbf⟩ := exists_common_vf_params R p m hm
  refine ⟨n, b, fun i => relabelParams (A i) (Sum.map (f i) id), hb, fun i =>
    ⟨relabelParams_qf (hqf i) _, relabel_vfParams_realizes R _ (hbf i) (hA i)⟩⟩

private theorem signed_list_sum {ι A : Type} [Ring A] (l : List ι) (ε : ι → ℤ) (f : ι → A)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (l.filterMap fun i => if ε i = 1 then some (f i) else none).sum -
      (l.filterMap fun i => if ε i = 1 then none else some (f i)).sum =
      (l.map fun i => (ε i : A) * f i).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    rcases hε j with hj | hj <;> simp [hj] <;> abel

/-- Interpreting the positive and negative lists of `signedRep` gives the associated signed sum. -/
theorem signedRep_sum {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {T : Set M}
    {n r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : ∀ j, DiamondCategory.VFObject T (n + k j)) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    {A : Type} [Ring A] (f : Bounded.HomRep (M := M) T n → A) :
    ((signedRep k ε X).pos.map f).sum - ((signedRep k ε X).neg.map f).sum =
      ∑ j, (ε j : A) * f ⟨k j, X j⟩ := by
  simp only [signedRep, List.map_filterMap]
  have hpos (j : Fin r) :
      (if ε j = 1 then some (⟨k j, X j⟩ : Bounded.HomRep (M := M) T n) else none).map f =
        if ε j = 1 then some (f ⟨k j, X j⟩) else none := by
    split <;> rfl
  have hneg (j : Fin r) :
      (if ε j = 1 then none else some (⟨k j, X j⟩ : Bounded.HomRep (M := M) T n)).map f =
        if ε j = 1 then none else some (f ⟨k j, X j⟩) := by
    split <;> rfl
  simp_rw [hpos, hneg]
  rw [signed_list_sum _ _ _ hε, ← List.sum_toFinset _ (List.nodup_finRange r), List.toFinset_finRange]

/-- Every representative can be indexed by one finite family with signs. -/
theorem exists_signedRep {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {T : Set M}
    {n : ℕ} (R : Bounded.Rep (M := M) T n) :
    ∃ (r : ℕ) (k : Fin r → ℕ) (ε : Fin r → ℤ) (X : ∀ j, DiamondCategory.VFObject T (n + k j)),
      (∀ j, ε j = 1 ∨ ε j = -1) ∧ signedRep k ε X = R := by
  let H := Bounded.HomRep (M := M) T n
  let w : Fin (R.pos.length + R.neg.length) → H := Fin.append R.pos.get R.neg.get
  let ε : Fin (R.pos.length + R.neg.length) → ℤ := Fin.append (fun _ => 1) (fun _ => -1)
  refine ⟨_, fun j => (w j).1, ε, fun j => (w j).2, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact Or.inl (Fin.append_left _ _ _)
    · exact Or.inr (Fin.append_right _ _ _)
  have hlist : (List.finRange (R.pos.length + R.neg.length)).map (fun j => (ε j, w j)) =
      R.pos.map (fun x => ((1 : ℤ), x)) ++ R.neg.map (fun x => ((-1 : ℤ), x)) := by
    rw [← List.ofFn_eq_map, List.ofFn_add]
    simp only [ε, w, Fin.append_left', Fin.append_right]
    exact congrArg₂ List.append (List.ofFn_getElem_eq_map R.pos _)
      (List.ofFn_getElem_eq_map R.neg _)
  let pos (x : ℤ × H) : Option H := if x.1 = 1 then some x.2 else none
  let neg (x : ℤ × H) : Option H := if x.1 = 1 then none else some x.2
  have hp := congrArg (List.filterMap pos) hlist
  have hn := congrArg (List.filterMap neg) hlist
  simp [List.filterMap_map, pos] at hp
  simp [List.filterMap_map, neg] at hn
  change Bounded.Rep.mk _ _ = R
  exact congrArg₂ Bounded.Rep.mk hp hn

end SpecializingHK.PaperIII.Section3
