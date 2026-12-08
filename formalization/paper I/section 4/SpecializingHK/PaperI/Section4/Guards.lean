import SpecializingHK.PaperI.Section4.FormulaKit

/-!
# Paper I, Lemma 4.8: quantifier-free guards

* `qf_guard_1`, `qf_guard_2` (**Lemma 4.8 (1), (2)**). `B` is a definable set over `𝕊_ϖ`,
  given by a quantifier-free formula; the ambient `𝕌` is a model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`
  (with `ϖ` named), `ℵ₁`-saturated in (2) ("`𝕌` is saturated").
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

private theorem isQF_iInf {L : Language} {A I : Type} [Finite I]
    (φ : I → L.Formula A) (hφ : ∀ i, (φ i).IsQF) : (Formula.iInf φ).IsQF := by
  have fold (xs : List I) : ((xs.map φ).foldr (· ⊓ ·) ⊤).IsQF := by
    induction xs with
    | nil => exact BoundedFormula.IsQF.top
    | cons i xs ih => exact (hφ i).inf ih
  exact fold _

private theorem isQF_iSup {L : Language} {A I : Type} [Finite I]
    (φ : I → L.Formula A) (hφ : ∀ i, (φ i).IsQF) : (Formula.iSup φ).IsQF := by
  have fold (xs : List I) : ((xs.map φ).foldr (· ⊔ ·) ⊥).IsQF := by
    induction xs with
    | nil => exact BoundedFormula.isQF_bot
    | cons i xs ih => exact (hφ i).sup ih
  exact fold _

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

private def sortsFormula (p q : ℕ) : LRVpt.Formula (Fin p ⊕ Fin q) :=
  (Formula.iInf fun i : Fin p => PtTerm.isVF (Term.var (Sum.inl i))) ⊓
    (Formula.iInf fun j : Fin q =>
      Relations.formula₁ (Sum.inl Rel.memRV) (Term.var (Sum.inr j)))

private theorem isQF_sortsFormula (p q : ℕ) : (sortsFormula p q).IsQF := by
  unfold sortsFormula
  refine (isQF_iInf _ fun i => ?_).inf (isQF_iInf _ fun j => ?_)
  · exact (BoundedFormula.IsAtomic.rel (L := LRVpt) (Sum.inl Rel.memVF) _).isQF
  · exact (BoundedFormula.IsAtomic.rel (L := LRVpt) (Sum.inl Rel.memRV) _).isQF

private theorem holds_sortsFormula {p q : ℕ} {K : Type} [LRV.Structure K]
    (ϖ : K) (s : Fin p ⊕ Fin q → K) : Holds ϖ (sortsFormula p q) s ↔ IsSorted s := by
  change (sortsFormula p q).Realize (Section2.Pointed.mk ϖ ∘ s) ↔ IsSorted s
  simp only [sortsFormula, Formula.realize_inf, Formula.realize_iInf, PtTerm.isVF]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · exact Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖ)
      (R := Sum.inl Rel.memVF) (t := Term.var (Sum.inl i))
  · exact Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖ)
      (R := Sum.inl Rel.memRV) (t := Term.var (Sum.inr j))

/-- **Lemma 4.8 (1).** Let `b ∈ B` (a tuple of the ambient `𝕌`) and let `Θ(y)` be an
`L_RV(ϖ)`-formula such that `𝕄 ⊨ Θ(b')` for every `𝕄 ⊨ HEN₀` and every tuple `b'` in `𝕄`
that satisfies the same quantifier-free `L_RV(ϖ)`-formulas as `b`. Then there is a
quantifier-free formula `φ(y)` such that `φ(b)` holds and `HEN₀ ⊨ ∀ y (φ(y) → Θ(y))`. -/
theorem qf_guard_1 {U : Type} [LRV.Structure U] (ϖU : U) {p q : ℕ}
    (b : Fin p ⊕ Fin q → U) (hb : IsSorted b) (Θ : LRVpt.Formula (Fin p ⊕ Fin q))
    (h : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
      ∀ b' : Fin p ⊕ Fin q → K, IsSorted b' →
        (∀ φ : LRVpt.Formula (Fin p ⊕ Fin q),
          φ.IsQF → (Holds ϖ φ b' ↔ Holds ϖU φ b)) →
        Holds ϖ Θ b') :
    ∃ φ : LRVpt.Formula (Fin p ⊕ Fin q), φ.IsQF ∧ Holds ϖU φ b ∧
      ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
        ∀ b' : Fin p ⊕ Fin q → K, IsSorted b' → Holds ϖ φ b' → Holds ϖ Θ b' := by
  classical
  by_contra hguard
  let A := Fin p ⊕ Fin q
  let inc : LRVpt →ᴸ LRVpt[[A]] := LRVpt.lhomWithConstants A
  let name : LRVpt.Formula A ≃ LRVpt[[A]].Sentence := Formula.equivSentence
  -- True quantifier-free formulas also record which formulas fail, via negation.
  let W : Set (LRVpt.Formula A) := {φ | φ.IsQF ∧ Holds ϖU φ b}
  let T : LRVpt[[A]].Theory := inc.onTheory HEN0 ∪ {name (∼Θ)} ∪ name '' W
  obtain ⟨M⟩ : T.IsSatisfiable := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr (by
    intro Δ hΔ
    let ΔW := Δ.finite_toSet.inter_of_left (name '' W)
    obtain ⟨F, hF, _, hFimage⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn W ΔW.toFinset
      (fun _ hτ => (ΔW.mem_toFinset.mp hτ).2)
    let guard : LRVpt.Formula A := Formula.iInf fun φ : F => φ.val
    have hqf : guard.IsQF := isQF_iInf _ fun φ => (hF φ.property).1
    have hbguard : Holds ϖU guard b :=
      Formula.realize_iInf.mpr fun φ : F => (hF φ.property).2
    have hfail : ¬ ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
        ∀ b' : A → K, IsSorted b' → Holds ϖ guard b' → Holds ϖ Θ b' :=
      fun hg => hguard ⟨guard, hqf, hbguard, hg⟩
    push Not at hfail
    obtain ⟨K, S, ϖ, hK, b', _, hg, hn⟩ := hfail
    let _ : LRV.Structure K := S
    let P := Pointed K ϖ
    let _ : LRVpt.Structure P := inferInstanceAs (LRVpt.Structure (Pointed K ϖ))
    let a : A → P := b'
    let _ := constantsOn.structure a
    let _ : LRVpt[[A]].Structure P := LRVpt.withConstantsStructure A
    let _ : inc.IsExpansionOn P := LRVpt.withConstants_expansion A
    have hname (θ : LRVpt.Formula A) : P ⊨ name θ ↔ θ.Realize a :=
      Formula.realize_equivSentence P θ
    let _ : P ⊨ (Δ : LRVpt[[A]].Theory) := ⟨fun τ hτ => by
      rcases hΔ hτ with (hτ0 | hτneg) | hτW
      · obtain ⟨σ, hσ, rfl⟩ := hτ0
        exact (inc.realize_onSentence (M := P) σ).mpr (hK.realize_of_mem σ hσ)
      · rw [Set.mem_singleton_iff] at hτneg
        rw [hτneg]
        exact (hname (∼Θ)).mpr (Formula.realize_not.mpr hn)
      · have hm : τ ∈ F.image name := hFimage ▸ ΔW.mem_toFinset.mpr ⟨hτ, hτW⟩
        obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hm
        exact (hname θ).mpr (Formula.realize_iInf.mp hg ⟨θ, hθ⟩)⟩
    let _ : Nonempty P := ⟨ϖ⟩
    exact Theory.Model.isSatisfiable P)
  let _ := inc.reduct M.Carrier
  let a : A → M.Carrier := fun i => LRVpt.con i
  have hbase : M.Carrier ⊨ HEN0 :=
    (inc.onTheory_model HEN0).mp (M.is_model.mono fun _ hσ => Or.inl (Or.inl hσ))
  let _ := incl.reduct M.Carrier
  let ϖ : M.Carrier := LRV.con ()
  have hS : (inferInstance : LRVpt.Structure (Pointed M.Carrier ϖ)) =
      inc.reduct M.Carrier := pointed_reduct_structure M.Carrier
  have hK : ModelsTheory ϖ HEN0 :=
    Eq.mpr (congrArg (fun S => @Theory.Model _ M.Carrier S HEN0) hS) hbase
  have hreal (θ : LRVpt.Formula A) : Holds ϖ θ a ↔ M.Carrier ⊨ name θ :=
    (congrArg (fun S => @Formula.Realize _ M.Carrier S _ θ a) hS).to_iff.trans
      (Formula.realize_equivSentence (M := M.Carrier) θ).symm
  have hn := (hreal (∼Θ)).mpr (M.is_model.realize_of_mem _ (Or.inl (Or.inr rfl)))
  have hW (θ : LRVpt.Formula A) (hθ : θ.IsQF) (hbθ : Holds ϖU θ b) : Holds ϖ θ a :=
    (hreal θ).mpr (M.is_model.realize_of_mem _ (Or.inr ⟨θ, ⟨hθ, hbθ⟩, rfl⟩))
  have hs : IsSorted a := (holds_sortsFormula ϖ a).mp
    (hW (sortsFormula p q) (isQF_sortsFormula p q) ((holds_sortsFormula ϖU b).mpr hb))
  apply Formula.realize_not.mp hn
  apply h M.Carrier ϖ hK a hs
  intro θ hθ
  refine ⟨fun ha => ?_, hW θ hθ⟩
  by_contra hbθ
  exact (Formula.realize_not.mp (hW (∼θ) hθ.not (Formula.realize_not.mpr hbθ))) ha

/-- Realize a finitely satisfiable family in a finite tuple over countably many parameters.
In the induction step, project each finite conjunction onto the last coordinate. Once that
coordinate is realized, every finite conjunction still has a witness in the remaining variables. -/
private theorem satAt_fin {L : Language} {M : Type} [L.Structure M]
    (hsat : MarkerBridge.SatAt L M (Order.succ Cardinal.aleph0)) (n : ℕ)
    {A I : Type} [Countable A] (g : A → M) (φ : I → L.Formula (A ⊕ Fin n))
    (hfin : ∀ J : Finset I, ∃ u : Fin n → M, ∀ i ∈ J, (φ i).Realize (Sum.elim g u)) :
    ∃ u : Fin n → M, ∀ i, (φ i).Realize (Sum.elim g u) := by
  classical
  induction n generalizing A with
  | zero =>
    refine ⟨Fin.elim0, fun i => ?_⟩
    obtain ⟨u, hu⟩ := hfin {i}
    rw [Subsingleton.elim (Fin.elim0 : Fin 0 → M) u]
    exact hu i (Finset.mem_singleton_self i)
  | succ n ih =>
    let move : A ⊕ Fin (n + 1) → (A ⊕ Unit) ⊕ Fin n :=
      Sum.elim (Sum.inl ∘ Sum.inl) (Fin.lastCases (Sum.inl (Sum.inr ())) Sum.inr)
    let ψ (i : I) := (φ i).relabel move
    let params (x : M) : A ⊕ Unit → M := Sum.elim g (fun _ => x)
    have hψ (i : I) (x : M) (u : Fin n → M) :
        (ψ i).Realize (Sum.elim (params x) u) ↔ (φ i).Realize (Sum.elim g (Fin.snoc u x)) := by
      dsimp only [ψ]
      rw [Formula.realize_relabel]
      suffices Sum.elim (params x) u ∘ move = Sum.elim g (Fin.snoc u x) by rw [this]
      funext a
      rcases a with a | a
      · rfl
      · refine Fin.lastCases ?_ (fun j => ?_) a
        · simp only [move, params, Function.comp_apply, Sum.elim_inr, Fin.lastCases_last,
            Sum.elim_inl, Fin.snoc_last]
        · simp only [move, Function.comp_apply, Sum.elim_inr, Fin.lastCases_castSucc,
            Fin.snoc_castSucc]
    let project (J : Finset I) : L.Formula (A ⊕ Unit) :=
      (Formula.iInf (fun i : J => ψ i)).iExs (Fin n)
    have hproject (J : Finset I) (x : M) :
        (project J).Realize (params x) ↔
          ∃ u : Fin n → M, ∀ i ∈ J, (ψ i).Realize (Sum.elim (params x) u) := by
      simp only [project, Formula.realize_iExs, Formula.realize_iInf, Subtype.forall]
    have hA : Cardinal.mk A < Order.succ Cardinal.aleph0 :=
      Order.lt_succ_iff.mpr (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
    obtain ⟨x, hx⟩ := hsat A g hA (Set.range project) (by
      intro p₀ hp₀ hsub
      have hlift : (Set.univ : Set (Finset I)).SurjOn project hp₀.toFinset :=
        fun _ hχ => Set.image_univ.symm ▸ hsub (hp₀.mem_toFinset.mp hχ)
      obtain ⟨D, _, _, hD⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hlift
      obtain ⟨u, hu⟩ := hfin (D.biUnion id)
      refine ⟨u (Fin.last n), fun χ hχ => ?_⟩
      have hm : χ ∈ D.image project := hD ▸ hp₀.mem_toFinset.mpr hχ
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hm
      refine (hproject J _).mpr ⟨Fin.init u, fun i hi => (hψ i _ _).mpr ?_⟩
      rw [Fin.snoc_init_self]
      exact hu i (Finset.mem_biUnion.mpr ⟨J, hJ, hi⟩))
    obtain ⟨u, hu⟩ := ih (params x) ψ fun J => (hproject J x).mp (hx _ ⟨J, rfl⟩)
    exact ⟨Fin.snoc u x, fun i => (hψ i x u).mp (hu i)⟩

private theorem satAt_tuple {K : Type} [LRV.Structure K] {ϖ : K}
    (hsat : Aleph1Saturated ϖ) {p q : ℕ} {I : Type}
    (φ : I → LRVpt.Formula (Fin p ⊕ Fin q))
    (hfin : ∀ F : Finset I, ∃ b : Fin p ⊕ Fin q → K, ∀ i ∈ F, Holds ϖ (φ i) b) :
    ∃ b : Fin p ⊕ Fin q → K, ∀ i, Holds ϖ (φ i) b := by
  let e : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv
  let g : Empty → Pointed K ϖ := Empty.elim
  have hrename (i : I) (u : Fin (p + q) → Pointed K ϖ) :
      ((φ i).relabel (Sum.inr ∘ e)).Realize (Sum.elim g u) ↔ Holds ϖ (φ i) (u ∘ e) :=
    Formula.realize_relabel (M := Pointed K ϖ)
  obtain ⟨u, hu⟩ := satAt_fin (M := Pointed K ϖ) hsat (p + q) g
    (fun i => (φ i).relabel (Sum.inr ∘ e)) (by
      intro F
      obtain ⟨b, hb⟩ := hfin F
      refine ⟨b ∘ e.symm, fun i hi => (hrename i _).mpr ?_⟩
      change Holds ϖ (φ i) (fun a => b (e.symm (e a)))
      simpa only [Equiv.symm_apply_apply] using hb i hi)
  exact ⟨u ∘ e, fun i => (hrename i u).mp (hu i)⟩

private theorem holds_relabel_inr {K : Type} [LRV.Structure K] (ϖ : K) {A D : Type}
    (φ : LRVpt.Formula D) (a : A → K) (b : D → K) :
    Holds ϖ (φ.relabel Sum.inr) (Sum.elim a b) ↔ Holds ϖ φ b :=
  Formula.realize_relabel (M := Pointed K ϖ)

private theorem models_allSorted {K : Type} [LRV.Structure K] (ϖ : K) {p q : ℕ}
    (φ : LRVpt.Formula (Fin p ⊕ Fin q)) :
    Models ϖ (allT (φ.relabel Sum.inr)) ↔
      ∀ b : Fin p ⊕ Fin q → K, IsSorted b → Holds ϖ φ b := by
  change Holds ϖ _ (default : Empty → K) ↔ _
  simp only [holds_allT, holds_relabel_inr]

/-- **Lemma 4.8 (2).** Let `B` be given by a quantifier-free formula and `(φ_j, Θ_j)_{j ∈
J}` pairs of formulas, `φ_j` quantifier-free, with `HEN₀ ⊨ ∀ y (φ_j(y) → Θ_j(y))` for every
`j`, such that every `b ∈ B` (in the saturated ambient `𝕌`) satisfies some `φ_j`. Then there
are `N` and finitely many `j_1, …, j_e` such that for every `L ∈ 𝔏` with `p_L > N` every `b
∈ B(L)` satisfies some `φ_{j_i}`, and `L ⊨ ∀ y (φ_{j_i}(y) → Θ_{j_i}(y))` for every `i`. -/
theorem qf_guard_2 {U : Type} [LRV.Structure U] (ϖU : U) (hU : ModelsTheory ϖU ACVFpt)
    (hsat : Aleph1Saturated ϖU) {p q : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF)
    {J : Type} (φ Θ : J → LRVpt.Formula (Fin p ⊕ Fin q)) (hφ : ∀ j, (φ j).IsQF)
    (hφΘ : ∀ j, ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 →
      ∀ b' : Fin p ⊕ Fin q → K, IsSorted b' → Holds ϖ (φ j) b' → Holds ϖ (Θ j) b')
    (hcover : ∀ b : Fin p ⊕ Fin q → U,
      IsSorted b → Holds ϖU B b → ∃ j, Holds ϖU (φ j) b) :
    ∃ (N : ℕ) (js : Finset J), ∀ L : PointedLocalField, N < L.p →
      (∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
        ∃ j ∈ js, L.HoldsAt (φ j) b c) ∧
      ∀ j ∈ js, ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
        L.HoldsAt (φ j) b c → L.HoldsAt (Θ j) b c := by
  classical
  let A := Fin p ⊕ Fin q
  have hfinite : ∃ js : Finset J, ∀ b : A → U, IsSorted b → Holds ϖU B b →
      ∃ j ∈ js, Holds ϖU (φ j) b := by
    by_contra hnone
    let ψ : Option J → LRVpt.Formula A :=
      fun i => i.elim (sortsFormula p q ⊓ B) (fun j => ∼(φ j))
    obtain ⟨b, hb⟩ := satAt_tuple hsat ψ (by
      intro F
      let js := F.filterMap id (fun _ _ _ h₁ h₂ => h₁.trans h₂.symm)
      have hfail : ¬ ∀ b : A → U, IsSorted b → Holds ϖU B b →
          ∃ j ∈ js, Holds ϖU (φ j) b := fun hc => hnone ⟨js, hc⟩
      push Not at hfail
      obtain ⟨b, hs, hB, havoid⟩ := hfail
      refine ⟨b, fun i hi => ?_⟩
      cases i with
      | none => exact Formula.realize_inf.mpr ⟨(holds_sortsFormula ϖU b).mpr hs, hB⟩
      | some j =>
        have hj : j ∈ js := (Finset.mem_filterMap id).mpr ⟨some j, hi, rfl⟩
        exact Formula.realize_not.mpr (havoid j hj))
    obtain ⟨hs, hB⟩ := Formula.realize_inf.mp (hb none)
    obtain ⟨j, hj⟩ := hcover b ((holds_sortsFormula ϖU b).mp hs) hB
    exact Formula.realize_not.mp (hb (some j)) hj
  obtain ⟨js, hjs⟩ := hfinite
  let disj : LRVpt.Formula A := Formula.iSup fun j : js => φ j
  let cover : LRVpt.Formula A := B.imp disj
  let implications : LRVpt.Formula A := Formula.iInf fun j : js => (φ j).imp (Θ j)
  have hqf : cover.IsQF := hB.imp (isQF_iSup _ fun j : js => hφ j)
  have hUcover : Models ϖU (allT (cover.relabel Sum.inr)) := by
    apply (models_allSorted ϖU cover).mpr
    intro b hs
    apply Formula.realize_imp.mpr
    intro hb
    obtain ⟨j, hj, hjb⟩ := hjs b hs hb
    exact Formula.realize_iSup.mpr ⟨⟨j, hj⟩, hjb⟩
  have hHEN := models_HEN0_of_downward
    (downward_of_isQF (isQF_relabel hqf Sum.inr)).allT hU hUcover
  let matrix : LRVpt.Formula (Empty ⊕ A) := (cover ⊓ implications).relabel Sum.inr
  obtain ⟨N, hN⟩ := eventually_models_of_HEN0 (σ := allT matrix) (by
      intro K _ ϖ hK
      apply (models_allSorted ϖ (cover ⊓ implications)).mpr
      intro b hs
      refine Formula.realize_inf.mpr ⟨(models_allSorted ϖ cover).mp (hHEN K ϖ hK) b hs, ?_⟩
      exact Formula.realize_iInf.mpr fun j : js => Formula.realize_imp.mpr (hφΘ j K ϖ hK b hs))
  refine ⟨N, js, fun L hp => ?_⟩
  have hlocal (b : Fin p → L.carrier) (c : Fin q → L.RV) :
      L.HoldsAt cover b c ∧ L.HoldsAt implications b c := by
    let a : Empty → Pointed L.K L.pt := default
    have hσ : Holds L.pt (allT matrix) a := hN L hp
    have hL := (PointedLocalField.holds_allT L matrix a).mp hσ b c
    exact Formula.realize_inf.mp ((holds_relabel_inr L.pt _ _ _).mp hL)
  constructor
  · intro b c hb
    obtain ⟨j, hj⟩ := Formula.realize_iSup.mp (Formula.realize_imp.mp (hlocal b c).1 hb)
    exact ⟨j.val, j.property, hj⟩
  · intro j hj b c hb
    exact Formula.realize_imp.mp (Formula.realize_iInf.mp (hlocal b c).2 ⟨j, hj⟩) hb

end SpecializingHK.PaperI.Section4
