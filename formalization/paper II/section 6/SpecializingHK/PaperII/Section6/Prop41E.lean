import SpecializingHK.PaperII.Section6.Statements

/-!
# Paper II, Section 6: Proposition 4.1 over `𝕊_{E,ϖ}`

The sentence before Proposition 4.1, Proposition 4.1 (1)–(3) and the example after it, for objects
of `μRV[r]` and `μΓ[m]` given by formulas in the root of `P`.

Each hypothesis over `𝕊_{E,ϖ}` holds in every model of `ACVFpt` at every root `y` of `P`.
Passing to a general quantifier-free parameter base `B ⊆ VF^p`, the first-order conditions give
`Downward` `L_RV(ϖ)`-sentences universally quantified over `b ∈ B`, which transfer to every
`L ∈ 𝔏` with `p_L` large and every `b ∈ B(L)`. Instantiating at `B = {y | P(y) = 0}` yields the
statements for every rooted local field `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L` large. For the
non-invariance example, the parameter-free codes are relabeled to ignore the root parameter.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal ValuativeRel
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3

namespace SpecializingHK.PaperII.Section6

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section6
open SpecializingHK.PaperII.Section4 (vrvEqF rvMulT rvPowT rvProdT)

/-! ## Section 1: Formula, `Downward`, and parameterized `ACVFpt → 𝔏` transfer helpers -/

section LogicHelpers

private theorem holds_relabel {K : Type} [LRV.Structure K] (ϖ : K) {α β : Type}
    (φ : LRVpt.Formula α) (g : α → β) (a : β → K) :
    Holds ϖ (φ.relabel g) a ↔ Holds ϖ φ (a ∘ g) :=
  Formula.realize_relabel (M := Section2.Pointed K ϖ)

private theorem holds_inf {K : Type} [LRV.Structure K] (ϖ : K) {α : Type}
    (φ ψ : LRVpt.Formula α) (a : α → K) :
    Holds ϖ (φ ⊓ ψ) a ↔ Holds ϖ φ a ∧ Holds ϖ ψ a :=
  Formula.realize_inf (M := Section2.Pointed K ϖ)

private theorem holds_imp {K : Type} [LRV.Structure K] (ϖ : K) {α : Type}
    (φ ψ : LRVpt.Formula α) (a : α → K) :
    Holds ϖ (φ.imp ψ) a ↔ (Holds ϖ φ a → Holds ϖ ψ a) :=
  Formula.realize_imp (M := Section2.Pointed K ϖ)

private theorem holds_not {K : Type} [LRV.Structure K] (ϖ : K) {α : Type}
    (φ : LRVpt.Formula α) (a : α → K) :
    Holds ϖ (∼φ) a ↔ ¬ Holds ϖ φ a :=
  Formula.realize_not (M := Section2.Pointed K ϖ)

private theorem holds_iInf {K : Type} [LRV.Structure K] (ϖ : K) {α : Type} {n : ℕ}
    (f : Fin n → LRVpt.Formula α) (a : α → K) :
    Holds ϖ (Formula.iInf f) a ↔ ∀ i, Holds ϖ (f i) a :=
  Formula.realize_iInf (M := Section2.Pointed K ϖ)

private theorem holds_equal {K : Type} [LRV.Structure K] (ϖ : K) {α : Type}
    (s t : LRVpt.Term α) (a : α → K) :
    Holds ϖ (s.equal t) a ↔
      (s.realize (M := Section2.Pointed K ϖ) a : K) =
        (t.realize (M := Section2.Pointed K ϖ) a : K) :=
  Formula.realize_equal (M := Section2.Pointed K ϖ)

private theorem realize_var_pt {K : Type} [LRV.Structure K] (ϖ : K) {α : Type}
    (k : α) (a : α → K) :
    ((Term.var k : LRVpt.Term α).realize (M := Section2.Pointed K ϖ) a : K) = a k := rfl

private theorem isQF_iInf {α : Type} {n : ℕ} (f : Fin n → LRVpt.Formula α)
    (hf : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  have fold (l : List (Fin n)) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons i l ih => exact (hf i).inf ih
  exact fold _

private theorem isQF_equal {α : Type} (s t : LRVpt.Term α) : (s.equal t).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

private theorem isQF_le {α : Type} (s t : LRVpt.Term α) : (PtTerm.le s t).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem isQF_vrvEqF {α : Type} (s t : LRVpt.Term α) : (vrvEqF s t).IsQF :=
  (isQF_le s t).inf (isQF_le t s)

private def neRVZeroF {α : Type} (t : LRVpt.Term α) : LRVpt.Formula α :=
  ∼(t.equal PtTerm.rvZero)

private theorem isQF_neRVZeroF {α : Type} (t : LRVpt.Term α) : (neRVZeroF t).IsQF :=
  (isQF_equal t PtTerm.rvZero).not

private theorem realize_rvZero_abstract {K : Type} [LRV.Structure K] (ϖ : K) {α : Type}
    (a : α → K) :
    ((PtTerm.rvZero : LRVpt.Term α).realize (M := Section2.Pointed K ϖ) a : K) =
      iRVZero (M := K) := by
  change Structure.funMap (L := LRV) Fn.rvZero _ = iRVZero (M := K)
  exact congrArg (Structure.funMap (L := LRV) Fn.rvZero) (Subsingleton.elim _ _)

private theorem holds_neRVZeroF {K : Type} [LRV.Structure K] (ϖ : K) {α : Type}
    (t : LRVpt.Term α) (a : α → K) :
    Holds ϖ (neRVZeroF t) a ↔
      (t.realize (M := Section2.Pointed K ϖ) a : K) ≠ iRVZero (M := K) := by
  rw [neRVZeroF, holds_not, holds_equal, realize_rvZero_abstract]

private theorem holds_neRVZeroF_var {K : Type} [LRV.Structure K] (ϖ : K) {α : Type}
    (i : α) (a : α → K) :
    Holds ϖ (neRVZeroF (Term.var i)) a ↔ a i ≠ iRVZero (M := K) :=
  holds_neRVZeroF ϖ (Term.var i) a

private theorem holds_le_abstract {K : Type} [LRV.Structure K] (ϖ : K) {α : Type}
    (s t : LRVpt.Term α) (a : α → K) :
    Holds ϖ (PtTerm.le s t) a ↔
      iLe (M := K) (s.realize (M := Section2.Pointed K ϖ) a)
        (t.realize (M := Section2.Pointed K ϖ) a) :=
  Formula.realize_rel₂ (L := LRVpt) (M := Section2.Pointed K ϖ)
    (R := Sum.inl Rel.rvLe) (t₁ := s) (t₂ := t)

private theorem holds_vrvEqF_abstract {K : Type} [LRV.Structure K] (ϖ : K) {α : Type}
    (s t : LRVpt.Term α) (a : α → K) :
    Holds ϖ (vrvEqF s t) a ↔
      iLe (M := K) (s.realize (M := Section2.Pointed K ϖ) a)
          (t.realize (M := Section2.Pointed K ϖ) a) ∧
        iLe (M := K) (t.realize (M := Section2.Pointed K ϖ) a)
          (s.realize (M := Section2.Pointed K ϖ) a) := by
  rw [vrvEqF, holds_inf, holds_le_abstract, holds_le_abstract]

private theorem holds_vrvEqF_vars {K : Type} [LRV.Structure K] (ϖ : K) {α : Type}
    (i j : α) (a : α → K) :
    Holds ϖ (vrvEqF (Term.var i) (Term.var j)) a ↔ iLe (a i) (a j) ∧ iLe (a j) (a i) :=
  holds_vrvEqF_abstract ϖ (Term.var i) (Term.var j) a

private theorem holds_vrvEqF_pair {K : Type} [LRV.Structure K] (ϖ : K) (x y : K) :
    Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![x, y] ↔ iLe x y ∧ iLe y x := by
  rw [holds_vrvEqF_vars]
  rfl

private theorem realize_rvMulT_abstract {K : Type} [LRV.Structure K] (ϖ : K) {α : Type}
    (s t : LRVpt.Term α) (a : α → K) :
    ((rvMulT s t).realize (M := Section2.Pointed K ϖ) a : K) =
      iRVMul (M := K) (s.realize (M := Section2.Pointed K ϖ) a)
        (t.realize (M := Section2.Pointed K ϖ) a) :=
  Term.realize_functions_apply₂ (L := LRVpt) (M := Section2.Pointed K ϖ) (f := Sum.inl Fn.rvMul)
    (t₁ := s) (t₂ := t) (v := a)

private theorem downward_relabel {α β : Type} {φ : LRVpt.Formula α} (hφ : Downward φ)
    (g : α → β) : Downward (φ.relabel g) := by
  intro M _ _ hc h00 N hN ϖ hϖ a h
  rw [holds_relabel] at h ⊢
  exact hφ M hc h00 N hN ϖ hϖ (a ∘ g) h

/-- `∀ u ∈ RV_∞^m, φ(a, u)`. -/
private def allRV {α : Type} {m : ℕ} (φ : LRVpt.Formula (α ⊕ Fin m)) : LRVpt.Formula α :=
  allT (n := 0) (m := m) (φ.relabel (Sum.map id Sum.inr))

/-- `∃! u ∈ RV_∞^m, φ(a, u)`. -/
private def exUniqueRV {α : Type} {m : ℕ} (φ : LRVpt.Formula (α ⊕ Fin m)) : LRVpt.Formula α :=
  exUniqueT (n := 0) (m := m) (φ.relabel (Sum.map id Sum.inr))

private theorem sorted_rv_elim0 {K : Type} [LRV.Structure K] {m : ℕ} (u : Fin m → K) :
    IsSorted (Sum.elim (Fin.elim0 : Fin 0 → K) u) ↔ ∀ j, iRV (u j) :=
  ⟨fun h => h.2, fun h => ⟨fun i => Fin.elim0 i, h⟩⟩

private theorem holds_allRV {K : Type} [LRV.Structure K] (ϖ : K) {α : Type} {m : ℕ}
    (φ : LRVpt.Formula (α ⊕ Fin m)) (a : α → K) :
    Holds ϖ (allRV φ) a ↔ ∀ u : Fin m → K, (∀ j, iRV (u j)) → Holds ϖ φ (Sum.elim a u) := by
  rw [allRV, holds_allT]
  constructor
  · intro h u hu
    have h' := h (Sum.elim Fin.elim0 u) ((sorted_rv_elim0 u).mpr hu)
    rw [holds_relabel] at h'
    have heq : Sum.elim a (Sum.elim Fin.elim0 u) ∘ Sum.map id Sum.inr = Sum.elim a u := by
      funext x; rcases x with x | x <;> rfl
    rwa [heq] at h'
  · intro h x hx
    rw [holds_relabel]
    have heq : Sum.elim a x ∘ Sum.map id Sum.inr = Sum.elim a (x ∘ Sum.inr) := by
      funext y; rcases y with y | y <;> rfl
    rw [heq]
    exact h (x ∘ Sum.inr) hx.2

private theorem holds_exUniqueRV {K : Type} [LRV.Structure K] (ϖ : K) {α : Type} {m : ℕ}
    (φ : LRVpt.Formula (α ⊕ Fin m)) (a : α → K) :
    Holds ϖ (exUniqueRV φ) a ↔
      ∃! u : {u : Fin m → K // ∀ j, iRV (u j)}, Holds ϖ φ (Sum.elim a u.val) := by
  rw [exUniqueRV, holds_exUniqueT]
  let e : {u : Fin m → K // ∀ j, iRV (u j)} ≃ {x : Fin 0 ⊕ Fin m → K // IsSorted x} :=
    { toFun := fun u => ⟨Sum.elim Fin.elim0 u.val, (sorted_rv_elim0 u.val).mpr u.property⟩
      invFun := fun x => ⟨x.val ∘ Sum.inr, x.property.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun x => Subtype.ext (funext fun y => by
        rcases y with y | y
        · exact Fin.elim0 y
        · rfl) }
  refine (e.existsUnique_congr_right).symm.trans (existsUnique_congr fun u => ?_)
  dsimp only [e, Equiv.coe_fn_mk]
  rw [holds_relabel]
  have heq : Sum.elim a (Sum.elim Fin.elim0 u.val) ∘ Sum.map id Sum.inr = Sum.elim a u.val := by
    funext x; rcases x with x | x <;> rfl
  rw [heq]

private theorem local_holds_allRV (L : PointedLocalField) {α : Type} {m : ℕ}
    (φ : LRVpt.Formula (α ⊕ Fin m)) (a : α → L.K) :
    Holds L.pt (allRV φ) a ↔
      ∀ u : Fin m → L.RV, Holds L.pt φ (Sum.elim a (L.rvAssign u)) := by
  rw [allRV, PointedLocalField.holds_allT]
  constructor
  · intro h u
    have h' := h Fin.elim0 u
    rw [holds_relabel] at h'
    have heq : Sum.elim a (L.assign Fin.elim0 u) ∘ Sum.map id Sum.inr =
        Sum.elim a (L.rvAssign u) := by
      funext x; rcases x with x | x <;> rfl
    rwa [heq] at h'
  · intro h x u
    rw [holds_relabel]
    have heq : Sum.elim a (L.assign x u) ∘ Sum.map id Sum.inr = Sum.elim a (L.rvAssign u) := by
      funext y; rcases y with y | y <;> rfl
    rw [heq]
    exact h u

private theorem local_holds_exUniqueRV (L : PointedLocalField) {α : Type} {m : ℕ}
    (φ : LRVpt.Formula (α ⊕ Fin m)) (a : α → L.K) :
    Holds L.pt (exUniqueRV φ) a ↔
      ∃! u : Fin m → L.RV, Holds L.pt φ (Sum.elim a (L.rvAssign u)) := by
  rw [exUniqueRV, PointedLocalField.holds_exUniqueT]
  let e : (Fin m → L.RV) ≃ ((Fin 0 → L.carrier) × (Fin m → L.RV)) :=
    { toFun := fun u => (Fin.elim0, u)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl }
  refine (e.existsUnique_congr_right).symm.trans (existsUnique_congr fun u => ?_)
  dsimp only [e, Equiv.coe_fn_mk]
  rw [holds_relabel]
  have heq : Sum.elim a (L.assign Fin.elim0 u) ∘ Sum.map id Sum.inr =
      Sum.elim a (L.rvAssign u) := by
    funext x; rcases x with x | x <;> rfl
  rw [heq]

private theorem Downward.allRV {α : Type} {m : ℕ} {φ : LRVpt.Formula (α ⊕ Fin m)}
    (hφ : Downward φ) : Downward (allRV φ) :=
  (downward_relabel hφ _).allT

private theorem downward_exUniqueRV {α : Type} {m : ℕ} {φ : LRVpt.Formula (α ⊕ Fin m)}
    (hφ : φ.IsQF) : Downward (exUniqueRV φ) :=
  downward_exUniqueT (isQF_relabel hφ _)

/-- A `Downward` sentence that holds in every model of `ACVFpt` holds in all `L ∈ 𝔏` with
`p_L` large. -/
private theorem eventually_of_downward_ACVFpt {σ : LRVpt.Sentence} (hσ : Downward σ)
    (h : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt → Models ϖ σ) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → L.Models σ := by
  apply eventually_models_of_HEN0
  intro K _ ϖ hK
  obtain ⟨V, sV, hV, ϖV, hptV, e, he, hens⟩ := exists_henselian_embedding ϖ hK
  obtain ⟨h00, hcan, _⟩ := (modelsTheory_ACVFpt_iff ϖV).mp hptV
  have hVσ : Models ϖV σ := h V ϖV hptV
  let ϖN : e.toHom.range := e.equivRange ϖ
  have hNσ : Holds ϖN σ (e.equivRange ∘ (default : Empty → K)) := by
    apply hσ V (canonical_of_native hcan) h00 e.toHom.range hens
    change Holds (e ϖ) σ (Subtype.val ∘ (e.equivRange ∘ (default : Empty → K)))
    rw [he, Unique.eq_default (Subtype.val ∘ (e.equivRange ∘ (default : Empty → K)))]
    exact hVσ
  exact (holds_equiv e.equivRange σ default).mp hNσ

/-- Universal closure of a formula over a VF parameter base `B` and `m` RV variables into a
sentence. -/
private def allRVOver {p m : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0))
    (φ : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin m)) : LRVpt.Sentence :=
  allT (n := p) (m := 0)
    ((B.relabel (Sum.inr : Fin p ⊕ Fin 0 → Empty ⊕ (Fin p ⊕ Fin 0))).imp
      (allRV (φ.relabel (Sum.map (Sum.inr : Fin p ⊕ Fin 0 → Empty ⊕ (Fin p ⊕ Fin 0)) id))))

/-- A `Downward` formula with `p` VF parameters and `m` RV variables that holds on all sorted
points of a quantifier-free base `B` in every model of `ACVFpt` holds on all points of `B(L)` in
every `L ∈ 𝔏` with `p_L` large. -/
private theorem eventually_allRV_over {p m : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0)) (hB : B.IsQF)
    (φ : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin m)) (hφ : Downward φ)
    (h : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin 0 → K, IsSorted s → Holds ϖ B s →
        ∀ u : Fin m → K, (∀ j, iRV (u j)) → Holds ϖ φ (Sum.elim s u)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ b : Fin p → L.carrier, L.HoldsAt B b Fin.elim0 →
        ∀ u : Fin m → L.RV, Holds L.pt φ (Sum.elim (L.assign b Fin.elim0) (L.rvAssign u)) := by
  have hσ : Downward (allRVOver B φ) :=
    Downward.allT (Downward.imp_of_isQF (isQF_relabel hB _)
      (Downward.allRV (downward_relabel hφ _)))
  obtain ⟨N, hN⟩ := eventually_of_downward_ACVFpt (σ := allRVOver B φ) hσ (by
    intro K _ ϖ hK
    change Holds ϖ (allRVOver B φ) default
    rw [allRVOver, holds_allT]
    intro s hs
    rw [holds_imp, holds_relabel, holds_allRV]
    intro hBs u hu
    rw [holds_relabel]
    have heq : Sum.elim (Sum.elim (default : Empty → K) s) u ∘ Sum.map Sum.inr id =
        Sum.elim s u := by
      funext x; rcases x with _ | _ <;> rfl
    rw [heq]
    exact h K ϖ hK s hs hBs u hu)
  refine ⟨N, fun L hp b hBb u => ?_⟩
  have hL : Holds L.pt (allRVOver B φ) Empty.elim := by
    have h0 : Formula.Realize (M := Section2.Pointed L.K L.pt) (allRVOver B φ) default := hN L hp
    rwa [Subsingleton.elim (default : Empty → Section2.Pointed L.K L.pt) Empty.elim] at h0
  rw [allRVOver, PointedLocalField.holds_allT] at hL
  have hLb := hL b Fin.elim0
  rw [holds_imp, holds_relabel, local_holds_allRV] at hLb
  have hLu := hLb hBb u
  rw [holds_relabel] at hLu
  have heq : Sum.elim (Sum.elim Empty.elim (L.assign b Fin.elim0)) (L.rvAssign u) ∘
      Sum.map Sum.inr id = Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) := by
    funext x; rcases x with _ | _ <;> rfl
  rwa [heq] at hLu

private theorem sum_elim_comp_map_id {α β γ δ : Type} (s : α → δ) (u : γ → δ) (g : β → γ) :
    Sum.elim s u ∘ Sum.map id g = Sum.elim s (u ∘ g) := by
  funext x; cases x <;> rfl

private theorem sum_elim_comp_pres {α β γ δ : Type} (s : α → δ) (u : γ → δ)
    (g : β → γ) (idx : γ) :
    Sum.elim s u ∘ Sum.elim (Sum.map id g) (fun _ : Fin 1 => Sum.inr idx) =
      Sum.elim (Sum.elim s (u ∘ g)) (fun _ : Fin 1 => u idx) := by
  funext x; rcases x with (_ | _) | _ <;> rfl

private theorem comp_addCases {α : Type} {m₁ m₂ n : ℕ} (u : Fin n → α)
    (f₁ : Fin m₁ → Fin n) (f₂ : Fin m₂ → Fin n) :
    u ∘ Fin.addCases f₁ f₂ = Fin.append (u ∘ f₁) (u ∘ f₂) := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left]
  · simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right]

private theorem sum_elim_comp_splitApp {α δ : Type} {m₁ m₂ : ℕ}
    (s : α → δ) (u : Fin m₁ → δ) (v : Fin m₂ → δ) :
    Sum.elim (Sum.elim s u) v ∘
        Sum.elim (Sum.inl ∘ Sum.inl) (Fin.addCases (Sum.inl ∘ Sum.inr) Sum.inr) =
      Sum.elim s (Fin.append u v) := by
  funext x
  rcases x with _ | j
  · rfl
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Function.comp_apply, Sum.elim_inr, Fin.addCases_left, Sum.elim_inl,
        Fin.append_left]
    · simp only [Function.comp_apply, Sum.elim_inr, Fin.addCases_right, Fin.append_right]

private theorem sum_elim_comp_splitAppSwap {α δ : Type} {m₁ m₂ : ℕ}
    (s : α → δ) (u : Fin m₁ → δ) (v : Fin m₂ → δ) :
    Sum.elim (Sum.elim s v) u ∘
        Sum.elim (Sum.inl ∘ Sum.inl) (Fin.addCases Sum.inr (Sum.inl ∘ Sum.inr)) =
      Sum.elim s (Fin.append u v) := by
  funext x
  rcases x with _ | j
  · rfl
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Function.comp_apply, Sum.elim_inr, Fin.addCases_left, Fin.append_left]
    · simp only [Function.comp_apply, Sum.elim_inr, Fin.addCases_right, Sum.elim_inl,
        Fin.append_right]

private theorem rvAssign_append (L : PointedLocalField) {m₁ m₂ : ℕ}
    (u : Fin m₁ → L.RV) (v : Fin m₂ → L.RV) :
    L.rvAssign (Fin.append u v) = Fin.append (L.rvAssign u) (L.rvAssign v) := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [PointedLocalField.rvAssign, Fin.append_left]
  · simp only [PointedLocalField.rvAssign, Fin.append_right]

/-- The quantifier-free base `{y | P(y) = 0}` in one VF parameter. -/
private abbrev rootBaseF (P : Polynomial ℤ) : LRVpt.Formula (Fin 1 ⊕ Fin 0) :=
  familyBaseE P (⊤ : LRVpt.Formula (Params (0 + 1) 0))

private theorem rootBaseF_isQF (P : Polynomial ℤ) : (rootBaseF P).IsQF :=
  familyBaseE_isQF P BoundedFormula.IsQF.top

private theorem pack_eq_rootAssign {K : Type} (y : K) (s : Params 0 0 → K) :
    pack y s = rootAssign y := by
  funext x
  rcases x with i | j
  · rw [Fin.eq_zero i]; rfl
  · exact Fin.elim0 j

private theorem all_sorted_rootBaseF {K : Type} [LRV.Structure K] {ϖ : K} (P : Polynomial ℤ)
    {Q : (Fin 1 ⊕ Fin 0 → K) → Prop} (h : ∀ y : K, IsRootAt ϖ P y → Q (rootAssign y)) :
    ∀ s : Fin 1 ⊕ Fin 0 → K, IsSorted s → Holds ϖ (rootBaseF P) s → Q s := by
  refine (onRootFibres_iff (ϖ := ϖ) (P := P)
    (C := (⊤ : LRVpt.Formula (Params (0 + 1) 0))) (Q := Q)).mp ?_
  intro y hy s _ _
  rw [pack_eq_rootAssign]
  exact h y hy

private theorem holdsAt_rootBaseF_theta {P : Polynomial ℤ} (T : RootedLocalField P) :
    T.toPointedLocalField.HoldsAt (rootBaseF P) ![T.theta] Fin.elim0 := by
  have hcons : (Fin.cons T.theta Fin.elim0 : Fin 1 → T.toPointedLocalField.carrier) =
      ![T.theta] := by
    funext i; rw [Fin.eq_zero i]; rfl
  rw [← hcons]
  exact (holdsAt_familyBaseE_iff T.toPointedLocalField P
    (⊤ : LRVpt.Formula (Params (0 + 1) 0)) T.theta Fin.elim0 Fin.elim0).mpr
    ⟨T.root_eq, Formula.realize_top.mpr trivial⟩

end LogicHelpers

/-! ## Section 2: Local-field semantics of RV terms, `vrvEqF`, `qpowQ`, and `vrvZ` fibres -/

section LocalHelpers

private theorem qpowQ_add_local (L : PointedLocalField) (a b : WithTop ℚ) :
    qpowQ L.carrier (a + b) = qpowQ L.carrier a * qpowQ L.carrier b := by
  have hq : (Section2.q L.carrier : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;>
    simp only [WithTop.top_add, WithTop.add_top, ← WithTop.coe_add, qpowQ, zero_mul, mul_zero]
  rw [Rat.cast_add, neg_add, ENNReal.rpow_add _ _ hq (ENNReal.natCast_ne_top _)]

private theorem vrvZ_one (L : PointedLocalField) : vrvZ L.carrier 1 = 0 := by
  simpa only [ordZ_one] using
    vrvZ_rv (L := L.carrier) one_ne_zero (ACVFQE.Models.ConcreteValued.rv_one (vL L.carrier))

private theorem vrvZ_pow (L : PointedLocalField) (x : RVLUnit L.carrier) (e : ℕ) :
    vrvZ L.carrier (x ^ e) = (e : ℤ) * vrvZ L.carrier x := by
  induction e with
  | zero =>
    rw [pow_zero, vrvZ_one, Nat.cast_zero, zero_mul]
  | succ e ih =>
    rw [pow_succ, vrvZ_mul, ih, Nat.cast_succ, add_mul, one_mul]

private theorem realize_rvOne_local (L : PointedLocalField) {α : Type} (a : α → L.K) :
    ((PtTerm.rvOne : LRVpt.Term α).realize (M := Section2.Pointed L.K L.pt) a : L.K) =
      L.rvPt 1 := by
  have h : ((PtTerm.rvOne : LRVpt.Term α).realize (M := Section2.Pointed L.K L.pt) a : L.K) =
      iRVOne (M := L.K) := by
    change Structure.funMap (L := LRV) Fn.rvOne
      (fun i : Fin 0 => ((Fin.elim0 i : LRVpt.Term α).realize
        (M := Section2.Pointed L.K L.pt) a : L.K)) = iRVOne (M := L.K)
    exact congrArg (Structure.funMap (L := LRV) Fn.rvOne) (Subsingleton.elim _ _)
  exact h.trans (ACVFQE.Models.ConcreteValued.rvOne_eq (vL L.carrier))

private theorem realize_rvMulT_local (L : PointedLocalField) {α : Type} (a : α → L.K)
    (s t : LRVpt.Term α) (r u : L.RV)
    (hs : (s.realize (M := Section2.Pointed L.K L.pt) a : L.K) = Sum.inr r)
    (ht : (t.realize (M := Section2.Pointed L.K L.pt) a : L.K) = Sum.inr u) :
    ((rvMulT s t).realize (M := Section2.Pointed L.K L.pt) a : L.K) =
      Sum.inr (RVCalc.rvMul (vL L.carrier) r u) := by
  rw [realize_rvMulT_abstract, hs, ht]
  exact ACVFQE.Models.ConcreteValued.rvMul_eq (vL L.carrier) r u

private theorem realize_rvMulT_unit (L : PointedLocalField) {α : Type} (a : α → L.K)
    (s t : LRVpt.Term α) (x y : RVLUnit L.carrier)
    (hs : (s.realize (M := Section2.Pointed L.K L.pt) a : L.K) = L.rvPt x)
    (ht : (t.realize (M := Section2.Pointed L.K L.pt) a : L.K) = L.rvPt y) :
    ((rvMulT s t).realize (M := Section2.Pointed L.K L.pt) a : L.K) = L.rvPt (x * y) :=
  realize_rvMulT_local L a s t (some x) (some y) hs ht

private theorem realize_rvPowT_unit (L : PointedLocalField) {α : Type} (a : α → L.K)
    (t : LRVpt.Term α) (x : RVLUnit L.carrier)
    (ht : (t.realize (M := Section2.Pointed L.K L.pt) a : L.K) = L.rvPt x) (e : ℕ) :
    ((rvPowT t e).realize (M := Section2.Pointed L.K L.pt) a : L.K) = L.rvPt (x ^ e) := by
  induction e with
  | zero =>
    rw [rvPowT, pow_zero]
    exact realize_rvOne_local L a
  | succ e ih =>
    rw [rvPowT, pow_succ]
    exact realize_rvMulT_unit L a (rvPowT t e) t (x ^ e) x ih ht

private theorem realize_rvProdT_unit (L : PointedLocalField) {α : Type} (a : α → L.K)
    {n : ℕ} (t : Fin n → LRVpt.Term α) (e : Fin n → ℕ) (x : Fin n → RVLUnit L.carrier)
    (ht : ∀ i, ((t i).realize (M := Section2.Pointed L.K L.pt) a : L.K) = L.rvPt (x i)) :
    ∃ u : RVLUnit L.carrier,
      ((rvProdT t e).realize (M := Section2.Pointed L.K L.pt) a : L.K) = L.rvPt u ∧
      vrvZ L.carrier u = ∑ i, (e i : ℤ) * vrvZ L.carrier (x i) := by
  have hfold (l : List (Fin n)) :
      ∃ u : RVLUnit L.carrier,
        ((l.foldr (fun i acc => rvMulT (rvPowT (t i) (e i)) acc) PtTerm.rvOne).realize
          (M := Section2.Pointed L.K L.pt) a : L.K) = L.rvPt u ∧
        vrvZ L.carrier u = (l.map fun i => (e i : ℤ) * vrvZ L.carrier (x i)).sum := by
    induction l with
    | nil =>
      exact ⟨1, realize_rvOne_local L a, vrvZ_one L⟩
    | cons i l ih =>
      obtain ⟨u, hu, hv⟩ := ih
      refine ⟨x i ^ e i * u, ?_, ?_⟩
      · exact realize_rvMulT_unit L a _ _ _ _ (realize_rvPowT_unit L a (t i) (x i) (ht i) (e i)) hu
      · rw [vrvZ_mul, vrvZ_pow, hv, List.map_cons, List.sum_cons]
  obtain ⟨u, hu, hv⟩ := hfold (List.finRange n)
  refine ⟨u, hu, hv.trans ?_⟩
  rw [← Fin.sum_univ_def]

private theorem holds_vrvEqF_unit (L : PointedLocalField) {α : Type} (a : α → L.K)
    (s t : LRVpt.Term α) (x y : RVLUnit L.carrier)
    (hs : (s.realize (M := Section2.Pointed L.K L.pt) a : L.K) = L.rvPt x)
    (ht : (t.realize (M := Section2.Pointed L.K L.pt) a : L.K) = L.rvPt y) :
    Holds L.pt (vrvEqF s t) a ↔ vrvZ L.carrier x = vrvZ L.carrier y := by
  rw [holds_vrvEqF_abstract, hs, ht]
  change iLe (M := L.K) (Sum.inr (some x)) (Sum.inr (some y)) ∧
    iLe (M := L.K) (Sum.inr (some y)) (Sum.inr (some x)) ↔ _
  rw [ACVFQE.Models.ConcreteValued.le_inr, ACVFQE.Models.ConcreteValued.le_inr,
    ← le_antisymm_iff]
  obtain ⟨cx, hcx, hrx⟩ := RVCalc.rv_surjective (vL L.carrier) x
  obtain ⟨cy, hcy, hry⟩ := RVCalc.rv_surjective (vL L.carrier) y
  rw [← hrx, ← hry, RVCalc.vrv_rv, RVCalc.vrv_rv, vrvZ_rv hcx hrx, vrvZ_rv hcy hry,
    eq_comm (a := vL L.carrier cy), vL_eq_iff hcx hcy]

private noncomputable def rvOrderFibreEquiv (L : PointedLocalField) (j : ℤ) :
    (𝓀[L.carrier])ˣ ≃ {s : RVLUnit L.carrier // vrvZ L.carrier s = j} := by
  have h := ordZ_surjective (L := L.carrier) j
  let x := h.choose
  have hx : x ≠ 0 := h.choose_spec.1
  have hord : ordZ L.carrier x = j := h.choose_spec.2
  let r := QuotientGroup.mk' (RVCalc.principalUnits (vL L.carrier)) (Units.mk0 x hx)
  have hr : vrvZ L.carrier r = j :=
    (vrvZ_rv hx (RVCalc.rv_of_ne hx)).trans hord
  have e₀ : (RVCalc.vrvUnit (vL L.carrier)).ker ≃
      {s : RVLUnit L.carrier // vrvZ L.carrier s = 0} :=
    Equiv.subtypeEquivRight fun s => by
      obtain ⟨y, hy, hs⟩ := RVCalc.rv_surjective (vL L.carrier) s
      rw [vrvZ_rv hy hs, ← vL_eq_one_iff hy]
      change RVCalc.vrv (vL L.carrier) (some s) = 1 ↔ _
      rw [← hs, RVCalc.vrv_rv]
  refine (RVKernelResidue.equiv (vL L.carrier)).symm.toEquiv.trans (e₀.trans ?_)
  refine (Equiv.mulLeft r).subtypeEquiv fun s => ?_
  change vrvZ L.carrier s = 0 ↔ vrvZ L.carrier (r * s) = j
  rw [vrvZ_mul, hr]
  omega

private noncomputable def rvOrderTupleFibreEquiv (L : PointedLocalField) {m : ℕ}
    (γ : Fin m → ℤ) :
    (Fin m → (𝓀[L.carrier])ˣ) ≃
      {w : Fin m → RVLUnit L.carrier // ∀ i, vrvZ L.carrier (w i) = γ i} :=
  (Equiv.piCongrRight fun i => rvOrderFibreEquiv L (γ i)).trans (Equiv.subtypePiEquivPi.symm)

private theorem tsum_vrvZ_fibre_const (L : PointedLocalField) {m : ℕ} (γ : Fin m → ℤ)
    (c : ℝ≥0∞) :
    (∑' _ : {w : Fin m → RVLUnit L.carrier // ∀ i, vrvZ L.carrier (w i) = γ i}, c) =
      ((L.q : ℝ≥0∞) - 1) ^ m * c := by
  rw [← (rvOrderTupleFibreEquiv L γ).tsum_eq]
  let _ := Fintype.ofFinite (𝓀[L.carrier])ˣ
  have hcard : (Fintype.card (𝓀[L.carrier])ˣ : ℝ≥0∞) = (L.q : ℝ≥0∞) - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units]
    change ((L.q - 1 : ℕ) : ℝ≥0∞) = (L.q : ℝ≥0∞) - 1
    rw [ENNReal.natCast_sub, Nat.cast_one]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, hcard]

private theorem qSubOnePow_ne_zero (L : PointedLocalField) (m : ℕ) :
    ((L.q : ℝ≥0∞) - 1) ^ m ≠ 0 := by
  have hq : (1 : ℝ≥0∞) < (L.q : ℝ≥0∞) := by
    exact_mod_cast one_lt_q L.carrier
  exact pow_ne_zero m (tsub_pos_of_lt hq).ne'

private theorem qSubOnePow_ne_top (L : PointedLocalField) (m : ℕ) :
    ((L.q : ℝ≥0∞) - 1) ^ m ≠ ⊤ :=
  ENNReal.pow_ne_top (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) tsub_le_self)

private theorem presValueL_relabel {α β : Type} (τ : PresCode α) (g : α → β)
    (L : PointedLocalField) (a : β → L.K) :
    (τ.relabel g).valueL L a = τ.valueL L (a ∘ g) := by
  have h : (τ.relabel g).HoldsL L a = τ.HoldsL L (a ∘ g) := by
    funext t
    apply propext
    unfold PresCode.HoldsL PresCode.relabel
    rw [holds_relabel]
    apply iff_of_eq
    apply congrArg (Holds L.pt τ.graph)
    funext j; cases j <;> rfl
  rw [PresCode.valueL, PresCode.valueL, h]
  rfl

private theorem sum_cast_vrvZ (L : PointedLocalField) {m : ℕ} (w : Fin m → RVLUnit L.carrier) :
    (∑ i : Fin m, (((vrvZ L.carrier (w i) : ℤ) : ℚ) : WithTop ℚ)) =
      (((∑ i : Fin m, vrvZ L.carrier (w i) : ℤ) : ℚ) : WithTop ℚ) := by
  let castOrder : ℤ →+ WithTop ℚ := WithTop.addHom.comp (Int.castAddHom ℚ)
  exact (map_sum castOrder (fun i => vrvZ L.carrier (w i)) Finset.univ).symm

end LocalHelpers

/-! ## Section 3: Transfer of `GammaCodeP.IsObject` and `GammaWellDefinedE` -/

section GammaObjectLocal

/-- The points `(w, τ) ∈ I^♯(L)` at parameters `b`, with `w ∈ RV(L)^m` and `τ ∈ RV_∞(L)^a`. -/
private abbrev GammaSharpLP {p m : ℕ} (I : GammaCodeP p m) (L : PointedLocalField)
    (b : Fin p → L.carrier) : Type :=
  {q : (Fin m → RVLUnit L.carrier) × (Fin I.a → L.RV) // Holds L.pt I.dom (I.assignL L b q.1 q.2)}

/-- The local-field consequences of `GammaCodeP.IsObject` at parameters `b`. -/
private structure GammaObjLocalP {p m : ℕ} (I : GammaCodeP p m) (L : PointedLocalField)
    (b : Fin p → L.carrier) : Prop where
  ne_none : ∀ (w : Fin m → L.RV) (τ : Fin I.a → L.RV),
    Holds L.pt I.dom (Sum.elim (L.assign b Fin.elim0) (L.rvAssign (Fin.append w τ))) →
    ∀ i, w i ≠ none
  vrv_closed : ∀ (w w' : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV),
    Holds L.pt I.dom (I.assignL L b w τ) →
    (∀ i, vrvZ L.carrier (w i) = vrvZ L.carrier (w' i)) →
    Holds L.pt I.dom (I.assignL L b w' τ)
  pres_unique : ∀ (w : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV),
    Holds L.pt I.dom (I.assignL L b w τ) →
    ∃ t : RVLUnit L.carrier, ∀ t' : L.RV,
      Holds L.pt I.pres.graph (Sum.elim (I.assignL L b w τ) (fun _ => Sum.inr t')) ↔ t' = some t
  pres_vrv_indep : ∀ (w w' : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV)
    (t t' : RVLUnit L.carrier),
    Holds L.pt I.dom (I.assignL L b w τ) → Holds L.pt I.dom (I.assignL L b w' τ) →
    (∀ i, vrvZ L.carrier (w i) = vrvZ L.carrier (w' i)) →
    I.pres.HoldsL L (I.assignL L b w τ) t → I.pres.HoldsL L (I.assignL L b w' τ) t' →
    vrvZ L.carrier t = vrvZ L.carrier t'

private theorem gammaObjLocalP_eventually {p m : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0))
    (hB : B.IsQF) (I : GammaCodeP p m) (hI : I.IsQF)
    (hObj : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin 0 → K, IsSorted s → Holds ϖ B s → I.IsObject ϖ s) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ b : Fin p → L.carrier, L.HoldsAt B b Fin.elim0 → GammaObjLocalP I L b := by
  -- 1. `w_i ≠ ∞` on `I^♯`
  let φ₁ : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin (m + I.a)) :=
    I.dom.imp (Formula.iInf fun i : Fin m => neRVZeroF (Term.var (Sum.inr (Fin.castAdd I.a i))))
  have hφ₁_qf : φ₁.IsQF :=
    hI.1.imp (isQF_iInf _ fun _ => isQF_neRVZeroF _)
  obtain ⟨N₁, hN₁⟩ := eventually_allRV_over B hB φ₁ (downward_of_isQF hφ₁_qf) (by
    intro K _ ϖ hK s hs hBs u hu
    rw [holds_imp, holds_iInf]
    intro hdom i
    rw [holds_neRVZeroF_var]
    let w : Fin m → K := fun j => u (Fin.castAdd I.a j)
    let τ : Fin I.a → K := fun j => u (Fin.natAdd m j)
    have happ : Fin.append w τ = u := by
      funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [w, τ]
    have hdom' : Holds ϖ I.dom (I.assignK s w τ) := by
      simpa only [GammaCodeP.assignK, happ] using hdom
    exact (hObj K ϖ hK s hs hBs).2.1 w τ (fun j => hu _) (fun j => hu _) hdom' i)
  -- 2. Closure under `vrv`-fibres
  let wIdx₁ (j : Fin m) : Fin ((m + m) + I.a) := Fin.castAdd I.a (Fin.castAdd m j)
  let wIdx₂ (j : Fin m) : Fin ((m + m) + I.a) := Fin.castAdd I.a (Fin.natAdd m j)
  let τIdx (j : Fin I.a) : Fin ((m + m) + I.a) := Fin.natAdd (m + m) j
  let toW1τ : (Fin p ⊕ Fin 0) ⊕ Fin (m + I.a) → (Fin p ⊕ Fin 0) ⊕ Fin ((m + m) + I.a) :=
    Sum.map id (Fin.addCases wIdx₁ τIdx)
  let toW2τ : (Fin p ⊕ Fin 0) ⊕ Fin (m + I.a) → (Fin p ⊕ Fin 0) ⊕ Fin ((m + m) + I.a) :=
    Sum.map id (Fin.addCases wIdx₂ τIdx)
  let φ₂ : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin ((m + m) + I.a)) :=
    ((Formula.iInf fun j : Fin m => neRVZeroF (Term.var (Sum.inr (wIdx₂ j)))) ⊓
      I.dom.relabel toW1τ ⊓
      (Formula.iInf fun j : Fin m =>
        vrvEqF (Term.var (Sum.inr (wIdx₁ j))) (Term.var (Sum.inr (wIdx₂ j))))).imp
      (I.dom.relabel toW2τ)
  have hφ₂_qf : φ₂.IsQF :=
    (((isQF_iInf _ fun _ => isQF_neRVZeroF _).inf (isQF_relabel hI.1 _)).inf
      (isQF_iInf _ fun _ => isQF_vrvEqF _ _)).imp (isQF_relabel hI.1 _)
  obtain ⟨N₂, hN₂⟩ := eventually_allRV_over B hB φ₂ (downward_of_isQF hφ₂_qf) (by
    intro K _ ϖ hK s hs hBs u hu
    rw [holds_imp, holds_inf, holds_inf, holds_iInf, holds_relabel, holds_iInf, holds_relabel]
    rintro ⟨⟨hne, hdom⟩, hveq⟩
    rw [sum_elim_comp_map_id, comp_addCases] at hdom ⊢
    refine (hObj K ϖ hK s hs hBs).2.2.1 (u ∘ wIdx₁) (u ∘ wIdx₂) (u ∘ τIdx)
      (fun j => hu _) (fun j => hu _) (fun j => hu _)
      (fun j => (holds_neRVZeroF_var ϖ (Sum.inr (wIdx₂ j)) (Sum.elim s u)).mp (hne j)) hdom
      (fun j => (holds_vrvEqF_pair ϖ (u (wIdx₁ j)) (u (wIdx₂ j))).mpr
        ((holds_vrvEqF_vars ϖ (Sum.inr (wIdx₁ j)) (Sum.inr (wIdx₂ j)) (Sum.elim s u)).mp (hveq j))))
  -- 3a. Presentation existence & uniqueness in `RV_∞`
  let φ₃a : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin (m + I.a)) :=
    I.dom.imp (exUniqueRV (m := 1) I.pres.graph)
  have hφ₃a_down : Downward φ₃a :=
    Downward.imp_of_isQF hI.1 (downward_exUniqueRV hI.2)
  obtain ⟨N₃a, hN₃a⟩ := eventually_allRV_over B hB φ₃a hφ₃a_down (by
    intro K _ ϖ hK s hs hBs u hu
    rw [holds_imp, holds_exUniqueRV]
    intro hdom
    let w : Fin m → K := fun j => u (Fin.castAdd I.a j)
    let τ : Fin I.a → K := fun j => u (Fin.natAdd m j)
    have happ : Fin.append w τ = u := by
      funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [w, τ]
    have hdom' : Holds ϖ I.dom (I.assignK s w τ) := by
      simpa only [GammaCodeP.assignK, happ] using hdom
    obtain ⟨t, htRV, _, htg, htuniq⟩ := (hObj K ϖ hK s hs hBs).2.2.2.1 w τ
      (fun j => hu _) (fun j => hu _) hdom'
    refine ⟨⟨fun _ => t, fun _ => htRV⟩, ?_, ?_⟩
    · simpa only [GammaCodeP.assignK, happ] using htg
    · rintro ⟨t', ht'RV⟩ ht'g
      have ht'eq : t' = fun _ : Fin 1 => t' 0 := funext fun k => by rw [Fin.eq_zero k]
      have ht'g' : Holds ϖ I.pres.graph (Sum.elim (I.assignK s w τ) (fun _ => t' 0)) := by
        simpa only [GammaCodeP.assignK, happ, ← ht'eq] using ht'g
      have h0 := htuniq (t' 0) (ht'RV 0) ht'g'
      exact Subtype.ext (funext fun k => by change t' k = t; rw [Fin.eq_zero k, h0]))
  -- 3b. Presentation value is `≠ ∞`
  let φ₃b : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin ((m + I.a) + 1)) :=
    (I.dom.relabel (Sum.map id (Fin.castAdd 1)) ⊓
      I.pres.graph.relabel (Sum.elim (Sum.map id (Fin.castAdd 1))
        (fun k => Sum.inr (Fin.natAdd (m + I.a) k)))).imp
      (neRVZeroF (Term.var (Sum.inr (Fin.natAdd (m + I.a) 0))))
  have hφ₃b_qf : φ₃b.IsQF :=
    ((isQF_relabel hI.1 _).inf (isQF_relabel hI.2 _)).imp (isQF_neRVZeroF _)
  obtain ⟨N₃b, hN₃b⟩ := eventually_allRV_over B hB φ₃b (downward_of_isQF hφ₃b_qf) (by
    intro K _ ϖ hK s hs hBs u hu
    rw [holds_imp, holds_inf, holds_relabel, holds_relabel, holds_neRVZeroF_var]
    rintro ⟨hdom, hgr⟩
    let w : Fin m → K := fun j => u (Fin.castAdd 1 (Fin.castAdd I.a j))
    let τ : Fin I.a → K := fun j => u (Fin.castAdd 1 (Fin.natAdd m j))
    let t : K := u (Fin.natAdd (m + I.a) 0)
    have hcast : u ∘ Fin.castAdd 1 = Fin.append w τ := by
      funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [Function.comp_apply, Fin.append_left, w]
      · simp only [Function.comp_apply, Fin.append_right, τ]
    rw [sum_elim_comp_map_id, hcast] at hdom
    have hgr' : Holds ϖ I.pres.graph (Sum.elim (I.assignK s w τ) (fun _ => t)) := by
      have heq : Sum.elim s u ∘ Sum.elim (Sum.map id (Fin.castAdd 1))
          (fun k => Sum.inr (Fin.natAdd (m + I.a) k)) =
          Sum.elim (I.assignK s w τ) (fun _ => t) := by
        funext x; rcases x with (_ | j) | k
        · rfl
        · exact congrFun hcast j
        · simp [Fin.eq_zero k, t]
      rwa [heq] at hgr
    obtain ⟨t₀, _, ht₀ne, _, ht₀uniq⟩ := (hObj K ϖ hK s hs hBs).2.2.2.1 w τ
      (fun j => hu _) (fun j => hu _) hdom
    have heq : t = t₀ := ht₀uniq t (hu _) hgr'
    change t ≠ iRVZero
    rw [heq]
    exact ht₀ne)
  -- 4. Independence of `vrv(t)` on `vrv`-fibres
  let idxW1 (j : Fin m) : Fin (((m + m) + I.a) + 2) := Fin.castAdd 2 (wIdx₁ j)
  let idxW2 (j : Fin m) : Fin (((m + m) + I.a) + 2) := Fin.castAdd 2 (wIdx₂ j)
  let idxTau (j : Fin I.a) : Fin (((m + m) + I.a) + 2) := Fin.castAdd 2 (τIdx j)
  let idxT1 : Fin (((m + m) + I.a) + 2) := Fin.natAdd ((m + m) + I.a) 0
  let idxT2 : Fin (((m + m) + I.a) + 2) := Fin.natAdd ((m + m) + I.a) 1
  let map1 : (Fin p ⊕ Fin 0) ⊕ Fin (m + I.a) → (Fin p ⊕ Fin 0) ⊕ Fin (((m + m) + I.a) + 2) :=
    Sum.map id (Fin.addCases idxW1 idxTau)
  let map2 : (Fin p ⊕ Fin 0) ⊕ Fin (m + I.a) → (Fin p ⊕ Fin 0) ⊕ Fin (((m + m) + I.a) + 2) :=
    Sum.map id (Fin.addCases idxW2 idxTau)
  let φ₄ : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin (((m + m) + I.a) + 2)) :=
    (I.dom.relabel map1 ⊓ I.dom.relabel map2 ⊓
      (Formula.iInf fun j : Fin m =>
        vrvEqF (Term.var (Sum.inr (idxW1 j))) (Term.var (Sum.inr (idxW2 j)))) ⊓
      I.pres.graph.relabel (Sum.elim map1 (fun _ => Sum.inr idxT1)) ⊓
      I.pres.graph.relabel (Sum.elim map2 (fun _ => Sum.inr idxT2))).imp
      (vrvEqF (Term.var (Sum.inr idxT1)) (Term.var (Sum.inr idxT2)))
  have hφ₄_qf : φ₄.IsQF :=
    (((((isQF_relabel hI.1 _).inf (isQF_relabel hI.1 _)).inf
      (isQF_iInf _ fun _ => isQF_vrvEqF _ _)).inf
      (isQF_relabel hI.2 _)).inf (isQF_relabel hI.2 _)).imp (isQF_vrvEqF _ _)
  obtain ⟨N₄, hN₄⟩ := eventually_allRV_over B hB φ₄ (downward_of_isQF hφ₄_qf) (by
    intro K _ ϖ hK s hs hBs u hu
    rw [holds_imp, holds_inf, holds_inf, holds_inf, holds_inf,
      holds_relabel, holds_relabel, holds_iInf, holds_relabel, holds_relabel,
      holds_vrvEqF_vars]
    rintro ⟨⟨⟨⟨hdom1, hdom2⟩, hveq⟩, hgr1⟩, hgr2⟩
    rw [sum_elim_comp_map_id, comp_addCases] at hdom1 hdom2
    rw [sum_elim_comp_pres, comp_addCases] at hgr1 hgr2
    exact (holds_vrvEqF_pair ϖ (u idxT1) (u idxT2)).mp
      ((hObj K ϖ hK s hs hBs).2.2.2.2 (u ∘ idxW1) (u ∘ idxW2) (u ∘ idxTau) (u idxT1) (u idxT2)
        (fun j => hu _) (fun j => hu _) (fun j => hu _) (hu _) (hu _)
        hdom1 hdom2
        (fun j => (holds_vrvEqF_pair ϖ (u (idxW1 j)) (u (idxW2 j))).mpr
          ((holds_vrvEqF_vars ϖ (Sum.inr (idxW1 j)) (Sum.inr (idxW2 j)) (Sum.elim s u)).mp (hveq j)))
        hgr1 hgr2))
  refine ⟨max (max N₁ N₂) (max (max N₃a N₃b) N₄), fun L hp b hBb => ?_⟩
  have hp1 : N₁ < L.p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hp
  have hp2 : N₂ < L.p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hp
  have hp3a : N₃a < L.p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hp
  have hp3b : N₃b < L.p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hp
  have hp4 : N₄ < L.p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- ne_none
    intro w τ hdom i
    have h := hN₁ L hp1 b hBb (Fin.append w τ)
    rw [holds_imp, holds_iInf] at h
    have hi := h hdom i
    rw [holds_neRVZeroF_var] at hi
    change (Sum.inr (Fin.append w τ (Fin.castAdd I.a i)) : L.K) ≠ iRVZero at hi
    rw [Fin.append_left, ACVFQE.Models.ConcreteValued.rvZero_eq] at hi
    exact fun hnone => hi (congrArg Sum.inr hnone)
  · -- vrv_closed
    intro w w' τ hdom hv
    let u : Fin ((m + m) + I.a) → L.RV :=
      Fin.append (Fin.append (fun j => some (w j)) (fun j => some (w' j))) τ
    have h := hN₂ L hp2 b hBb u
    rw [holds_imp, holds_inf, holds_inf, holds_iInf, holds_relabel, holds_iInf, holds_relabel] at h
    have hu_w1 (j : Fin m) : u (wIdx₁ j) = some (w j) := by
      simp only [u, wIdx₁, Fin.append_left]
    have hu_w2 (j : Fin m) : u (wIdx₂ j) = some (w' j) := by
      simp only [u, wIdx₂, Fin.append_left, Fin.append_right]
    have hu_τ (j : Fin I.a) : u (τIdx j) = τ j := by
      simp only [u, τIdx, Fin.append_right]
    have hu1 : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘ toW1τ = I.assignL L b w τ := by
      rw [sum_elim_comp_map_id]
      congr 1; funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [Function.comp_apply, Fin.addCases_left, PointedLocalField.rvAssign, hu_w1,
          Fin.append_left]
      · simp only [Function.comp_apply, Fin.addCases_right, PointedLocalField.rvAssign, hu_τ,
          Fin.append_right]
    have hu2 : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘ toW2τ = I.assignL L b w' τ := by
      rw [sum_elim_comp_map_id]
      congr 1; funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [Function.comp_apply, Fin.addCases_left, PointedLocalField.rvAssign, hu_w2,
          Fin.append_left]
      · simp only [Function.comp_apply, Fin.addCases_right, PointedLocalField.rvAssign, hu_τ,
          Fin.append_right]
    rw [hu1, hu2] at h
    apply h
    refine ⟨⟨fun j => ?_, hdom⟩, fun j => ?_⟩
    · rw [holds_neRVZeroF_var]
      change (Sum.inr (u (wIdx₂ j)) : L.K) ≠ iRVZero
      rw [hu_w2, ACVFQE.Models.ConcreteValued.rvZero_eq]
      simp
    · exact (holds_vrvEqF_unit L (Sum.elim (L.assign b Fin.elim0) (L.rvAssign u)) _ _ (w j) (w' j)
        (by rw [realize_var_pt]; exact congrArg Sum.inr (hu_w1 j))
        (by rw [realize_var_pt]; exact congrArg Sum.inr (hu_w2 j))).mpr (hv j)
  · -- pres_unique
    intro w τ hdom
    let u : Fin (m + I.a) → L.RV := Fin.append (fun j => some (w j)) τ
    have h3a := hN₃a L hp3a b hBb u
    rw [holds_imp, local_holds_exUniqueRV] at h3a
    obtain ⟨tFn, htFn, htFnUniq⟩ := h3a hdom
    have hgr0 : Holds L.pt I.pres.graph
        (Sum.elim (I.assignL L b w τ) (fun _ => Sum.inr (tFn 0))) := by
      have hfn : (fun _ : Fin 1 => tFn 0) = tFn := funext fun k => by rw [Fin.eq_zero k]
      change Holds L.pt I.pres.graph (Sum.elim (I.assignL L b w τ) (L.rvAssign fun _ => tFn 0))
      rw [hfn]
      exact htFn
    have htne : tFn 0 ≠ none := by
      have h3b := hN₃b L hp3b b hBb (Fin.append u ![tFn 0])
      rw [holds_imp, holds_inf, holds_relabel, holds_relabel, holds_neRVZeroF_var] at h3b
      have hcast : L.rvAssign (Fin.append u ![tFn 0]) ∘ Fin.castAdd 1 = L.rvAssign u := by
        funext j; simp only [Function.comp_apply, PointedLocalField.rvAssign, Fin.append_left]
      have h1 : Sum.elim (L.assign b Fin.elim0) (L.rvAssign (Fin.append u ![tFn 0])) ∘
          Sum.map id (Fin.castAdd 1) = I.assignL L b w τ := by
        rw [sum_elim_comp_map_id, hcast]; rfl
      have h2 : Sum.elim (L.assign b Fin.elim0) (L.rvAssign (Fin.append u ![tFn 0])) ∘
          Sum.elim (Sum.map id (Fin.castAdd 1)) (fun k => Sum.inr (Fin.natAdd (m + I.a) k)) =
          Sum.elim (I.assignL L b w τ) (fun _ => Sum.inr (tFn 0)) := by
        funext x; rcases x with (_ | j) | k
        · rfl
        · exact congrFun hcast j
        · simp [Fin.eq_zero k, PointedLocalField.rvAssign]
      rw [h1, h2] at h3b
      have hne := h3b ⟨hdom, hgr0⟩
      change (Sum.inr (Fin.append u ![tFn 0] (Fin.natAdd (m + I.a) 0)) : L.K) ≠ iRVZero at hne
      rw [Fin.append_right, ACVFQE.Models.ConcreteValued.rvZero_eq] at hne
      exact fun hnone => hne (congrArg Sum.inr hnone)
    cases ht0 : tFn 0 with
    | none => exact (htne ht0).elim
    | some t =>
      refine ⟨t, fun t' => ⟨fun hgr' => ?_, fun heq => heq ▸ (ht0 ▸ hgr0)⟩⟩
      have hfn := htFnUniq (fun _ => t') hgr'
      exact (congrFun hfn 0).trans ht0
  · -- pres_vrv_indep
    intro w w' τ t t' hdom hdom' hv hgr hgr'
    let u : Fin (((m + m) + I.a) + 2) → L.RV :=
      Fin.append (Fin.append (Fin.append (fun j => some (w j)) (fun j => some (w' j))) τ)
        ![some t, some t']
    have hu_w1 (j : Fin m) : u (idxW1 j) = some (w j) := by
      simp only [u, idxW1, wIdx₁, Fin.append_left]
    have hu_w2 (j : Fin m) : u (idxW2 j) = some (w' j) := by
      simp only [u, idxW2, wIdx₂, Fin.append_left, Fin.append_right]
    have hu_τ (j : Fin I.a) : u (idxTau j) = τ j := by
      simp only [u, idxTau, τIdx, Fin.append_left, Fin.append_right]
    have hu_t1 : u idxT1 = some t := by
      simp only [u, idxT1, Fin.append_right, Matrix.cons_val_zero]
    have hu_t2 : u idxT2 = some t' := by
      simp only [u, idxT2, Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h4 := hN₄ L hp4 b hBb u
    rw [holds_imp, holds_inf, holds_inf, holds_inf, holds_inf,
      holds_relabel, holds_relabel, holds_iInf, holds_relabel, holds_relabel] at h4
    have hm1 : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘ map1 = I.assignL L b w τ := by
      rw [sum_elim_comp_map_id]
      congr 1; funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [Function.comp_apply, Fin.addCases_left, PointedLocalField.rvAssign, hu_w1,
          Fin.append_left]
      · simp only [Function.comp_apply, Fin.addCases_right, PointedLocalField.rvAssign, hu_τ,
          Fin.append_right]
    have hm2 : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘ map2 = I.assignL L b w' τ := by
      rw [sum_elim_comp_map_id]
      congr 1; funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [Function.comp_apply, Fin.addCases_left, PointedLocalField.rvAssign, hu_w2,
          Fin.append_left]
      · simp only [Function.comp_apply, Fin.addCases_right, PointedLocalField.rvAssign, hu_τ,
          Fin.append_right]
    have hg1 : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘
        Sum.elim map1 (fun _ : Fin 1 => Sum.inr idxT1) =
        Sum.elim (I.assignL L b w τ) (fun _ : Fin 1 => L.rvPt t) := by
      funext x; rcases x with x | _
      · exact congrFun hm1 x
      · exact congrArg Sum.inr hu_t1
    have hg2 : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘
        Sum.elim map2 (fun _ : Fin 1 => Sum.inr idxT2) =
        Sum.elim (I.assignL L b w' τ) (fun _ : Fin 1 => L.rvPt t') := by
      funext x; rcases x with x | _
      · exact congrFun hm2 x
      · exact congrArg Sum.inr hu_t2
    rw [hm1, hm2, hg1, hg2] at h4
    have hveq := h4 ⟨⟨⟨⟨hdom, hdom'⟩, fun j =>
      (holds_vrvEqF_unit L (Sum.elim (L.assign b Fin.elim0) (L.rvAssign u)) _ _ (w j) (w' j)
        (by rw [realize_var_pt]; exact congrArg Sum.inr (hu_w1 j))
        (by rw [realize_var_pt]; exact congrArg Sum.inr (hu_w2 j))).mpr (hv j)⟩,
      hgr⟩, hgr'⟩
    exact (holds_vrvEqF_unit L (Sum.elim (L.assign b Fin.elim0) (L.rvAssign u)) _ _ t t'
      (by rw [realize_var_pt]; exact congrArg Sum.inr hu_t1)
      (by rw [realize_var_pt]; exact congrArg Sum.inr hu_t2)).mp hveq

private theorem GammaObjLocalP.pres_valueL_eq {p m : ℕ} {I : GammaCodeP p m}
    {L : PointedLocalField} {b : Fin p → L.carrier} (hI : GammaObjLocalP I L b)
    {w : Fin m → RVLUnit L.carrier} {τ : Fin I.a → L.RV}
    (hdom : Holds L.pt I.dom (I.assignL L b w τ)) {t : RVLUnit L.carrier}
    (ht : I.pres.HoldsL L (I.assignL L b w τ) t) :
    I.pres.valueL L (I.assignL L b w τ) =
      (((vrvZ L.carrier t : ℚ) / (I.pres.n : ℚ) : ℚ) : WithTop ℚ) := by
  obtain ⟨t₀, ht₀⟩ := hI.pres_unique w τ hdom
  have ht_eq : t = t₀ := Option.some.inj ((ht₀ (some t)).mp ht)
  have hu : ∃! r : RVLUnit L.carrier, I.pres.HoldsL L (I.assignL L b w τ) r :=
    ⟨t₀, (ht₀ (some t₀)).mpr rfl, fun r hr => Option.some.inj ((ht₀ (some r)).mp hr)⟩
  rw [PresCode.valueL, dite_eq_left hu]
  have hch : hu.choose = t :=
    (Option.some.inj ((ht₀ (some hu.choose)).mp hu.choose_spec.1)).trans ht_eq.symm
  rw [hch]

private theorem GammaObjLocalP.pres_valueL_eq_of_vrvZ {p m : ℕ} {I : GammaCodeP p m}
    {L : PointedLocalField} {b : Fin p → L.carrier} (hI : GammaObjLocalP I L b)
    {w w' : Fin m → RVLUnit L.carrier} {τ : Fin I.a → L.RV}
    (hdom : Holds L.pt I.dom (I.assignL L b w τ))
    (hdom' : Holds L.pt I.dom (I.assignL L b w' τ))
    (hv : ∀ i, vrvZ L.carrier (w i) = vrvZ L.carrier (w' i)) :
    I.pres.valueL L (I.assignL L b w τ) = I.pres.valueL L (I.assignL L b w' τ) := by
  obtain ⟨t, ht⟩ := hI.pres_unique w τ hdom
  obtain ⟨t', ht'⟩ := hI.pres_unique w' τ hdom'
  have hgr : I.pres.HoldsL L (I.assignL L b w τ) t := (ht (some t)).mpr rfl
  have hgr' : I.pres.HoldsL L (I.assignL L b w' τ) t' := (ht' (some t')).mpr rfl
  rw [hI.pres_valueL_eq hdom hgr, hI.pres_valueL_eq hdom' hgr',
    hI.pres_vrv_indep w w' τ t t' hdom hdom' hv hgr hgr']

private theorem GammaObjLocalP.sigmaL_eq {p m : ℕ} {I : GammaCodeP p m}
    {L : PointedLocalField} {b : Fin p → L.carrier} (hI : GammaObjLocalP I L b)
    {w : Fin m → RVLUnit L.carrier} {τ : Fin I.a → L.RV}
    (hdom : Holds L.pt I.dom (I.assignL L b w τ)) :
    I.sigmaL L b (τ, fun i => vrvZ L.carrier (w i)) = I.pres.valueL L (I.assignL L b w τ) := by
  have hx : (τ, fun i => vrvZ L.carrier (w i)) ∈ I.pointsL L b := ⟨w, hdom, fun _ => rfl⟩
  rw [GammaCodeP.sigmaL, dite_eq_left hx]
  exact hI.pres_valueL_eq_of_vrvZ hx.choose_spec.1 hdom hx.choose_spec.2

/-- **The sentence before Proposition 4.1, over `𝕊_{E,ϖ}`.** -/
theorem gammaWellDefinedE (P : Polynomial ℤ) : GammaWellDefinedE P := by
  intro m I hI hObj
  obtain ⟨N, hN⟩ := gammaObjLocalP_eventually (rootBaseF P) (rootBaseF_isQF P) I hI
    (fun K _ ϖ hK => all_sorted_rootBaseF P (hObj K ϖ hK))
  exact ⟨N, fun T hp w w' τ hdom hdom' hv =>
    (hN T.toPointedLocalField hp ![T.theta] (holdsAt_rootBaseF_theta T)).pres_valueL_eq_of_vrvZ
      hdom hdom' hv⟩

/-- Decomposition of `I^♯(L)` at parameters `b` into `vrv`-fibres over `I(L)`. -/
private noncomputable def gammaSharpFibreEquivP {p m : ℕ} (I : GammaCodeP p m)
    (L : PointedLocalField) (b : Fin p → L.carrier) (hI : GammaObjLocalP I L b) :
    GammaSharpLP I L b ≃
      Σ x : I.pointsL L b, {w : Fin m → RVLUnit L.carrier // ∀ i, vrvZ L.carrier (w i) = x.1.2 i} where
  toFun q :=
    ⟨⟨(q.1.2, fun i => vrvZ L.carrier (q.1.1 i)), ⟨q.1.1, q.2, fun _ => rfl⟩⟩,
      ⟨q.1.1, fun _ => rfl⟩⟩
  invFun s :=
    ⟨(s.2.1, s.1.1.1), by
      obtain ⟨w₀, hdom₀, hv₀⟩ := s.1.2
      exact hI.vrv_closed w₀ s.2.1 s.1.1.1 hdom₀ (fun i => (hv₀ i).trans (s.2.2 i).symm)⟩
  left_inv _ := Subtype.ext rfl
  right_inv s := by
    rcases s with ⟨⟨⟨τ, γ⟩, hx⟩, ⟨w, hw⟩⟩
    have hγ : (fun i => vrvZ L.carrier (w i)) = γ := funext hw
    subst hγ
    rfl

private theorem tsum_sharp_eq_mul_evGammaLP {p m : ℕ} (I : GammaCodeP p m)
    (L : PointedLocalField) (b : Fin p → L.carrier) (hI : GammaObjLocalP I L b) :
    (∑' q : GammaSharpLP I L b,
      qpowQ L.carrier (I.pres.valueL L (I.assignL L b q.1.1 q.1.2) +
        (((∑ i, vrvZ L.carrier (q.1.1 i) : ℤ) : ℚ) : WithTop ℚ))) =
      ((L.q : ℝ≥0∞) - 1) ^ m * I.evGammaL L b := by
  let e := gammaSharpFibreEquivP I L b hI
  rw [← e.symm.tsum_eq, ENNReal.tsum_sigma']
  unfold GammaCodeP.evGammaL
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  have hterm (w : {w : Fin m → RVLUnit L.carrier // ∀ i, vrvZ L.carrier (w i) = x.1.2 i}) :
      qpowQ L.carrier (I.pres.valueL L (I.assignL L b (e.symm ⟨x, w⟩).1.1 (e.symm ⟨x, w⟩).1.2) +
        (((∑ i, vrvZ L.carrier ((e.symm ⟨x, w⟩).1.1 i) : ℤ) : ℚ) : WithTop ℚ)) =
      qpowQ L.carrier (I.sigmaL L b x + (((∑ i, x.1.2 i : ℤ) : ℚ) : WithTop ℚ)) := by
    have hdom : Holds L.pt I.dom (I.assignL L b w.1 x.1.1) := (e.symm ⟨x, w⟩).2
    have hsig : I.sigmaL L b x = I.pres.valueL L (I.assignL L b w.1 x.1.1) := by
      have hx : x.1 = (x.1.1, fun i => vrvZ L.carrier (w.1 i)) :=
        Prod.ext rfl (funext fun i => (w.2 i).symm)
      exact (congrArg (I.sigmaL L b) hx).trans (hI.sigmaL_eq hdom)
    have hsum : (∑ i, vrvZ L.carrier (w.1 i)) = ∑ i, x.1.2 i :=
      Finset.sum_congr rfl fun i _ => w.2 i
    change qpowQ L.carrier (I.pres.valueL L (I.assignL L b w.1 x.1.1) +
      (((∑ i, vrvZ L.carrier (w.1 i) : ℤ) : ℚ) : WithTop ℚ)) = _
    rw [hsig, hsum]
  simp_rw [hterm]
  exact tsum_vrvZ_fibre_const L x.1.2 _

private theorem evGammaLP_eq_of_sharp_equiv {p m : ℕ} (I J : GammaCodeP p m)
    (L : PointedLocalField) (b : Fin p → L.carrier)
    (hI : GammaObjLocalP I L b) (hJ : GammaObjLocalP J L b)
    (e : GammaSharpLP I L b ≃ GammaSharpLP J L b)
    (hwt : ∀ q : GammaSharpLP I L b,
      J.pres.valueL L (J.assignL L b (e q).1.1 (e q).1.2) +
        (((∑ j, vrvZ L.carrier ((e q).1.1 j) : ℤ) : ℚ) : WithTop ℚ) =
      I.pres.valueL L (I.assignL L b q.1.1 q.1.2) +
        (((∑ j, vrvZ L.carrier (q.1.1 j) : ℤ) : ℚ) : WithTop ℚ)) :
    I.evGammaL L b = J.evGammaL L b := by
  have hmul : ((L.q : ℝ≥0∞) - 1) ^ m * I.evGammaL L b =
      ((L.q : ℝ≥0∞) - 1) ^ m * J.evGammaL L b := by
    rw [← tsum_sharp_eq_mul_evGammaLP I L b hI, ← tsum_sharp_eq_mul_evGammaLP J L b hJ, ← e.tsum_eq]
    exact tsum_congr fun q => congrArg (qpowQ L.carrier) (hwt q).symm
  exact (ENNReal.mul_right_inj (qSubOnePow_ne_zero L m) (qSubOnePow_ne_top L m)).mp hmul

end GammaObjectLocal

/-! ## Section 4: Proposition 4.1 (1) over `𝕊_{E,ϖ}` -/

section Prop41Part1

private theorem tensorP_mem_iff {p r m : ℕ} (X : RVCode p 0 r) (I : GammaCodeP p m)
    (L : PointedLocalField) (b : Fin p → L.carrier) (v : Fin (X.m + (m + I.a)) → L.RV) :
    v ∈ (tensorP X I).pointsL L b Fin.elim0 ↔
      (fun j => v (Fin.castAdd (m + I.a) j)) ∈ X.pointsL L b Fin.elim0 ∧
      Holds L.pt I.dom
        (Sum.elim (L.assign b Fin.elim0) (L.rvAssign fun j => v (Fin.natAdd X.m j))) := by
  change Holds L.pt ((tensorP X I).dom) ((tensorP X I).assignL L b Fin.elim0 v) ↔ _
  simp only [tensorP, holds_inf, holds_relabel]
  apply and_congr
  · apply iff_of_eq
    apply congrArg (Holds L.pt X.dom)
    funext x; rcases x with x | j <;> rfl
  · apply iff_of_eq
    apply congrArg (Holds L.pt I.dom)
    funext x; rcases x with x | j <;> rfl

private noncomputable def tensorPPointsEquiv {p r m : ℕ} (X : RVCode p 0 r) (I : GammaCodeP p m)
    (L : PointedLocalField) (b : Fin p → L.carrier) (hI : GammaObjLocalP I L b) :
    (tensorP X I).pointsL L b Fin.elim0 ≃
      X.pointsL L b Fin.elim0 × GammaSharpLP I L b where
  toFun v :=
    let h := (tensorP_mem_iff X I L b v.1).mp v.2
    let u : Fin X.m → L.RV := fun j => v.1 (Fin.castAdd (m + I.a) j)
    let wRaw : Fin m → L.RV := fun i => v.1 (Fin.natAdd X.m (Fin.castAdd I.a i))
    let τ : Fin I.a → L.RV := fun k => v.1 (Fin.natAdd X.m (Fin.natAdd m k))
    have happ : Fin.append wRaw τ = fun j => v.1 (Fin.natAdd X.m j) := by
      funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [Fin.append_left, wRaw]
      · simp only [Fin.append_right, τ]
    have hdomRaw : Holds L.pt I.dom
        (Sum.elim (L.assign b Fin.elim0) (L.rvAssign (Fin.append wRaw τ))) := by
      simpa only [happ] using h.2
    have hne := hI.ne_none wRaw τ hdomRaw
    let w : Fin m → RVLUnit L.carrier :=
      fun i => (wRaw i).get (Option.isSome_iff_ne_none.mpr (hne i))
    have hw : (fun i => some (w i)) = wRaw := funext fun i => Option.some_get _
    (⟨u, h.1⟩, ⟨(w, τ), by simpa only [GammaCodeP.assignL, hw] using hdomRaw⟩)
  invFun q :=
    let v : Fin (X.m + (m + I.a)) → L.RV :=
      Fin.append q.1.1 (Fin.append (fun i => some (q.2.1.1 i)) q.2.1.2)
    ⟨v, (tensorP_mem_iff X I L b v).mpr ⟨by
        have hu : (fun j => v (Fin.castAdd (m + I.a) j)) = q.1.1 :=
          funext fun j => Fin.append_left _ _ j
        simpa only [hu] using q.1.2,
      by
        have hi : (fun j => v (Fin.natAdd X.m j)) =
            Fin.append (fun i => some (q.2.1.1 i)) q.2.1.2 :=
          funext fun j => Fin.append_right _ _ j
        simpa only [hi, GammaCodeP.assignL] using q.2.2⟩⟩
  left_inv v := by
    apply Subtype.ext
    funext idx
    refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
    · simp only [Fin.append_left]
    · refine Fin.addCases (fun i => ?_) (fun k => ?_) j
      · simp only [Fin.append_right, Fin.append_left, Option.some_get]
      · simp only [Fin.append_right]
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      funext j
      simp only [Fin.append_left]
    · apply Subtype.ext
      apply Prod.ext
      · funext i
        simp only [Fin.append_right, Fin.append_left, Option.get_some]
      · funext k
        simp only [Fin.append_right]

private theorem tensorP_graph_iff {p r m : ℕ} (X : RVCode p 0 r) (I : GammaCodeP p m)
    (L : PointedLocalField) (b : Fin p → L.carrier) (u : Fin X.m → L.RV)
    (w : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV) (s : Fin (r + m) → RVLUnit L.carrier) :
    Holds L.pt (tensorP X I).graph
        (Sum.elim ((tensorP X I).assignL L b Fin.elim0
          (Fin.append u (Fin.append (fun i => some (w i)) τ)))
          (fun i => L.rvPt (s i))) ↔
      Holds L.pt X.graph
        (Sum.elim (X.assignL L b Fin.elim0 u) (fun i => L.rvPt (s (Fin.castAdd m i)))) ∧
      ∀ i : Fin m, s (Fin.natAdd r i) = w i := by
  simp only [tensorP, holds_inf, holds_relabel, holds_iInf, holds_equal, realize_var_pt]
  apply and_congr
  · apply iff_of_eq
    apply congrArg (Holds L.pt X.graph)
    funext x
    rcases x with ((a | j) | i)
    · rfl
    · simp only [Function.comp_apply, Sum.elim_inl, RVCode.assignL, Sum.elim_inr,
        PointedLocalField.rvAssign, Fin.append_left]
    · rfl
  · refine forall_congr' fun i => ?_
    change L.rvPt (s (Fin.natAdd r i)) =
      Sum.inr (Fin.append u (Fin.append (fun k => some (w k)) τ)
        (Fin.natAdd X.m (Fin.castAdd I.a i))) ↔ _
    rw [Fin.append_right, Fin.append_left]
    change (Sum.inr (some (s (Fin.natAdd r i))) : L.K) = Sum.inr (some (w i)) ↔ _
    rw [Sum.inr.injEq, Option.some.injEq]

private theorem tensorP_formL_eq {p r m : ℕ} (X : RVCode p 0 r) (I : GammaCodeP p m)
    (L : PointedLocalField) (b : Fin p → L.carrier) (u : Fin X.m → L.RV)
    (w : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV) :
    (tensorP X I).formL L b Fin.elim0 (Fin.append u (Fin.append (fun i => some (w i)) τ)) =
      X.formL L b Fin.elim0 u + I.pres.valueL L (I.assignL L b w τ) := by
  let v := Fin.append u (Fin.append (fun i => some (w i)) τ)
  unfold RVCode.formL FormCode.valueL
  change (∑ j : Fin (X.form.r + 1), ((tensorP X I).form.pres j).valueL L
      ((tensorP X I).assignL L b Fin.elim0 v)) = _
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [tensorP, Fin.lastCases_castSucc]
    rw [presValueL_relabel]
    apply congrArg (PresCode.valueL (X.form.pres j) L)
    funext x
    rcases x with x | k
    · rfl
    · simp only [Function.comp_apply, Sum.elim_inr, RVCode.assignL, PointedLocalField.rvAssign,
        v, Fin.append_left]
  · simp only [tensorP, Fin.lastCases_last]
    rw [presValueL_relabel]
    apply congrArg (PresCode.valueL I.pres L)
    funext x
    rcases x with x | k
    · rfl
    · simp only [Function.comp_apply, Sum.elim_inr, RVCode.assignL, PointedLocalField.rvAssign,
        v, Fin.append_right, GammaCodeP.assignL]

private theorem tensorP_weightL_eq {p r m : ℕ} (X : RVCode p 0 r) (I : GammaCodeP p m)
    (L : PointedLocalField) (b : Fin p → L.carrier) (u : Fin X.m → L.RV)
    (w : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV) :
    (tensorP X I).weightL L b Fin.elim0
        (Fin.append u (Fin.append (fun i => some (w i)) τ)) =
      X.weightL L b Fin.elim0 u +
        (I.pres.valueL L (I.assignL L b w τ) +
          (((∑ i, vrvZ L.carrier (w i) : ℤ) : ℚ) : WithTop ℚ)) := by
  let v := Fin.append u (Fin.append (fun i => some (w i)) τ)
  have huniq_iff :
      (∃! s : Fin (r + m) → RVLUnit L.carrier,
        Holds L.pt (tensorP X I).graph
          (Sum.elim ((tensorP X I).assignL L b Fin.elim0 v) (fun i => L.rvPt (s i)))) ↔
      (∃! s₁ : Fin r → RVLUnit L.carrier,
        Holds L.pt X.graph
          (Sum.elim (X.assignL L b Fin.elim0 u) (fun i => L.rvPt (s₁ i)))) := by
    constructor
    · rintro ⟨s, hs, hsu⟩
      obtain ⟨hs1, hs2⟩ := (tensorP_graph_iff X I L b u w τ s).mp hs
      refine ⟨fun i => s (Fin.castAdd m i), hs1, fun s₁ hs₁ => ?_⟩
      have heq := hsu (Fin.append s₁ w) ((tensorP_graph_iff X I L b u w τ _).mpr
        ⟨by simpa only [Fin.append_left] using hs₁, fun i => Fin.append_right _ _ i⟩)
      funext i
      have hi := congrFun heq (Fin.castAdd m i)
      simpa only [Fin.append_left] using hi
    · rintro ⟨s₁, hs₁, hs₁u⟩
      refine ⟨Fin.append s₁ w,
        (tensorP_graph_iff X I L b u w τ _).mpr
          ⟨by simpa only [Fin.append_left] using hs₁, fun i => Fin.append_right _ _ i⟩,
        fun s hs => ?_⟩
      obtain ⟨h1, h2⟩ := (tensorP_graph_iff X I L b u w τ s).mp hs
      have heq1 := hs₁u (fun i => s (Fin.castAdd m i)) h1
      funext idx
      refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
      · rw [Fin.append_left]; exact congrFun heq1 i
      · rw [Fin.append_right]; exact h2 i
  by_cases hX : ∃! s₁ : Fin r → RVLUnit L.carrier,
      Holds L.pt X.graph (Sum.elim (X.assignL L b Fin.elim0 u) (fun i => L.rvPt (s₁ i)))
  · have hT := huniq_iff.mpr hX
    have hfX : X.fL L b Fin.elim0 u = some hX.choose := by
      rw [RVCode.fL, graphValueL, dite_eq_left hX]
    have hTchoose : hT.choose = Fin.append hX.choose w :=
      (hT.choose_spec.2 (Fin.append hX.choose w) ((tensorP_graph_iff X I L b u w τ _).mpr
        ⟨by simpa only [Fin.append_left] using hX.choose_spec.1,
          fun i => Fin.append_right _ _ i⟩)).symm
    have hfT : (tensorP X I).fL L b Fin.elim0 v = some (Fin.append hX.choose w) := by
      unfold RVCode.fL graphValueL
      rw [dite_eq_left hT, hTchoose]
    unfold RVCode.weightL
    rw [hfT, hfX]
    change (tensorP X I).formL L b Fin.elim0 v +
        (∑ i : Fin (r + m), (((vrvZ L.carrier (Fin.append hX.choose w i) : ℤ) : ℚ) : WithTop ℚ)) =
      (X.formL L b Fin.elim0 u +
        ∑ i : Fin r, (((vrvZ L.carrier (hX.choose i) : ℤ) : ℚ) : WithTop ℚ)) + _
    rw [tensorP_formL_eq, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [sum_cast_vrvZ L w, add_add_add_comm]
  · have hT : ¬ ∃! s : Fin (r + m) → RVLUnit L.carrier,
        Holds L.pt (tensorP X I).graph
          (Sum.elim ((tensorP X I).assignL L b Fin.elim0 v) (fun i => L.rvPt (s i))) :=
      fun h => hX (huniq_iff.mp h)
    have hfX : X.fL L b Fin.elim0 u = none := by
      unfold RVCode.fL graphValueL
      rw [dite_eq_right hX]
    have hfT : (tensorP X I).fL L b Fin.elim0 v = none := by
      unfold RVCode.fL graphValueL
      rw [dite_eq_right hT]
    unfold RVCode.weightL
    rw [hfT, hfX, WithTop.top_add]

private theorem prop41_1_family {p r m : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0)) (hB : B.IsQF)
    (X : RVCode p 0 r) (I : GammaCodeP p m) (hI : I.IsQF)
    (hObj : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin 0 → K, IsSorted s → Holds ϖ B s → I.IsObject ϖ s) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ b : Fin p → L.carrier, L.HoldsAt B b Fin.elim0 →
        (tensorP X I).evL L b Fin.elim0 =
          X.evL L b Fin.elim0 * ((L.q : ℝ≥0∞) - 1) ^ m * I.evGammaL L b := by
  obtain ⟨N, hN⟩ := gammaObjLocalP_eventually B hB I hI hObj
  refine ⟨N, fun L hp b hBb => ?_⟩
  have hILoc := hN L hp b hBb
  let e := tensorPPointsEquiv X I L b hILoc
  unfold RVCode.evL
  rw [← e.symm.tsum_eq, ENNReal.tsum_prod']
  have hterm (u : X.pointsL L b Fin.elim0) (q : GammaSharpLP I L b) :
      qpowQ L.carrier ((tensorP X I).weightL L b Fin.elim0 (e.symm (u, q)).1) =
        qpowQ L.carrier (X.weightL L b Fin.elim0 u.1) *
          qpowQ L.carrier (I.pres.valueL L (I.assignL L b q.1.1 q.1.2) +
            (((∑ i, vrvZ L.carrier (q.1.1 i) : ℤ) : ℚ) : WithTop ℚ)) := by
    exact (congrArg (qpowQ L.carrier) (tensorP_weightL_eq X I L b u.1 q.1.1 q.1.2)).trans
      (qpowQ_add_local L _ _)
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
    tsum_sharp_eq_mul_evGammaLP I L b hILoc, mul_assoc]

/-- **Proposition 4.1 (1) over `𝕊_{E,ϖ}`.** -/
theorem prop41_1E (P : Polynomial ℤ) : Prop41_1E P := by
  intro r m X I _ hI hHyp
  obtain ⟨N, hN⟩ := prop41_1_family (rootBaseF P) (rootBaseF_isQF P) X I hI
    (fun K _ ϖ hK => all_sorted_rootBaseF P (fun y hy => (hHyp K ϖ hK y hy).2))
  exact ⟨N, fun T hp => hN T.toPointedLocalField hp ![T.theta] (holdsAt_rootBaseF_theta T)⟩

end Prop41Part1

/-! ## Section 5: Proposition 4.1 (2) over `𝕊_{E,ϖ}` -/

section Prop41Part2

private theorem prop41_2_weight_rat {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (t t' s s' : ℤ)
    (heq : (n₂ : ℤ) * t + ((n₁ * n₂ : ℕ) : ℤ) * s =
      (n₁ : ℤ) * t' + ((n₁ * n₂ : ℕ) : ℤ) * s') :
    (t' : ℚ) / (n₂ : ℚ) + (s' : ℚ) = (t : ℚ) / (n₁ : ℚ) + (s : ℚ) := by
  have h1 : (n₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn₁)
  have h2 : (n₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn₂)
  have hq : (n₂ : ℚ) * (t : ℚ) + (n₁ : ℚ) * (n₂ : ℚ) * (s : ℚ) =
      (n₁ : ℚ) * (t' : ℚ) + (n₁ : ℚ) * (n₂ : ℚ) * (s' : ℚ) := by
    have := congrArg (Int.cast : ℤ → ℚ) heq
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using this
  field_simp [h1, h2]
  linarith

private theorem prop41_2_family {p m : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0)) (hB : B.IsQF)
    (I J : GammaCodeP p m)
    (θ : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin ((m + I.a) + (m + J.a))))
    (hI : I.IsQF) (hJ : J.IsQF) (hθ : θ.IsQF)
    (hHyp : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin 0 → K, IsSorted s → Holds ϖ B s →
        I.IsObject ϖ s ∧ J.IsObject ϖ s ∧ IsGammaIsoP I J θ ϖ s) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ b : Fin p → L.carrier, L.HoldsAt B b Fin.elim0 →
        I.evGammaL L b = J.evGammaL L b := by
  obtain ⟨N_I, hN_I⟩ := gammaObjLocalP_eventually B hB I hI
    (fun K _ ϖ hK s hs hBs => (hHyp K ϖ hK s hs hBs).1)
  obtain ⟨N_J, hN_J⟩ := gammaObjLocalP_eventually B hB J hJ
    (fun K _ ϖ hK s hs hBs => (hHyp K ϖ hK s hs hBs).2.1)
  -- Transfer (A1): forward existence & uniqueness
  let gA1 : (Fin p ⊕ Fin 0) ⊕ Fin ((m + I.a) + (m + J.a)) →
      ((Fin p ⊕ Fin 0) ⊕ Fin (m + I.a)) ⊕ Fin (m + J.a) :=
    Sum.elim (Sum.inl ∘ Sum.inl) (Fin.addCases (Sum.inl ∘ Sum.inr) Sum.inr)
  let φA1 : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin (m + I.a)) :=
    I.dom.imp (exUniqueRV (m := m + J.a) (θ.relabel gA1))
  have hφA1_down : Downward φA1 :=
    Downward.imp_of_isQF hI.1 (downward_exUniqueRV (isQF_relabel hθ _))
  obtain ⟨N_A1, hN_A1⟩ := eventually_allRV_over B hB φA1 hφA1_down (by
    intro K _ ϖ hK s hs hBs u hu
    rw [holds_imp, holds_exUniqueRV]
    intro hdom
    let w : {v : Fin m → K // ∀ i, iRV (v i)} := ⟨fun i => u (Fin.castAdd I.a i), fun i => hu _⟩
    let τ : {v : Fin I.a → K // ∀ i, iRV (v i)} := ⟨fun i => u (Fin.natAdd m i), fun i => hu _⟩
    have happ : Fin.append w.1 τ.1 = u := by
      funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [w, τ]
    have hdom' : Holds ϖ I.dom (I.assignK s w.1 τ.1) := by
      simpa only [GammaCodeP.assignK, happ] using hdom
    obtain ⟨w', τ', _, hgr, huniq⟩ := (hHyp K ϖ hK s hs hBs).2.2.1 w τ hdom'
    refine ⟨⟨Fin.append w'.1 τ'.1, fun j =>
        Fin.addCases (fun k => by rw [Fin.append_left]; exact w'.2 k)
          (fun k => by rw [Fin.append_right]; exact τ'.2 k) j⟩,
      ?_, ?_⟩
    · dsimp only
      rw [holds_relabel, sum_elim_comp_splitApp, ← happ]
      exact hgr
    · rintro ⟨v, hv⟩ hgv
      dsimp only at hgv
      rw [holds_relabel, sum_elim_comp_splitApp] at hgv
      let w'' : {v : Fin m → K // ∀ i, iRV (v i)} :=
        ⟨fun i => v (Fin.castAdd J.a i), fun i => hv _⟩
      let τ'' : {v : Fin J.a → K // ∀ i, iRV (v i)} :=
        ⟨fun i => v (Fin.natAdd m i), fun i => hv _⟩
      have hvapp : Fin.append w''.1 τ''.1 = v := by
        funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [w'', τ'']
      rw [← happ, ← hvapp] at hgv
      obtain ⟨hw'', hτ''⟩ := huniq w'' τ'' hgv
      exact Subtype.ext (by change v = Fin.append w'.1 τ'.1; rw [← hvapp, hw'', hτ'']))
  -- Transfer (A2): image lies in `J^♯`
  let φA2 : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin ((m + I.a) + (m + J.a))) :=
    (I.dom.relabel (Sum.map id (Fin.castAdd (m + J.a))) ⊓ θ).imp
      (J.dom.relabel (Sum.map id (Fin.natAdd (m + I.a))))
  have hφA2_qf : φA2.IsQF := ((isQF_relabel hI.1 _).inf hθ).imp (isQF_relabel hJ.1 _)
  obtain ⟨N_A2, hN_A2⟩ := eventually_allRV_over B hB φA2 (downward_of_isQF hφA2_qf) (by
    intro K _ ϖ hK s hs hBs u hu
    rw [holds_imp, holds_inf, holds_relabel, holds_relabel, sum_elim_comp_map_id,
      sum_elim_comp_map_id]
    rintro ⟨hdom, hgr⟩
    let w : {v : Fin m → K // ∀ i, iRV (v i)} :=
      ⟨fun i => u (Fin.castAdd (m + J.a) (Fin.castAdd I.a i)), fun i => hu _⟩
    let τ : {v : Fin I.a → K // ∀ i, iRV (v i)} :=
      ⟨fun i => u (Fin.castAdd (m + J.a) (Fin.natAdd m i)), fun i => hu _⟩
    let w'' : {v : Fin m → K // ∀ i, iRV (v i)} :=
      ⟨fun i => u (Fin.natAdd (m + I.a) (Fin.castAdd J.a i)), fun i => hu _⟩
    let τ'' : {v : Fin J.a → K // ∀ i, iRV (v i)} :=
      ⟨fun i => u (Fin.natAdd (m + I.a) (Fin.natAdd m i)), fun i => hu _⟩
    have h1 : u ∘ Fin.castAdd (m + J.a) = Fin.append w.1 τ.1 := by
      funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [w, τ]
    have h2 : u ∘ Fin.natAdd (m + I.a) = Fin.append w''.1 τ''.1 := by
      funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [w'', τ'']
    have huapp : Fin.append (Fin.append w.1 τ.1) (Fin.append w''.1 τ''.1) = u := by
      funext j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · rw [Fin.append_left]; refine Fin.addCases (fun l => ?_) (fun l => ?_) k <;> simp [w, τ]
      · rw [Fin.append_right]; refine Fin.addCases (fun l => ?_) (fun l => ?_) k <;> simp [w'', τ'']
    rw [h1] at hdom; rw [h2]; rw [← huapp] at hgr
    obtain ⟨w', τ', hdomJ, _, huniq⟩ := (hHyp K ϖ hK s hs hBs).2.2.1 w τ hdom
    obtain ⟨hw, hτ⟩ := huniq w'' τ'' hgr
    simpa only [hw, hτ, GammaCodeP.assignK] using hdomJ)
  -- Transfer (B): backward existence & uniqueness
  let gB_I : (Fin p ⊕ Fin 0) ⊕ Fin (m + I.a) →
      ((Fin p ⊕ Fin 0) ⊕ Fin (m + J.a)) ⊕ Fin (m + I.a) :=
    Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let gB_θ : (Fin p ⊕ Fin 0) ⊕ Fin ((m + I.a) + (m + J.a)) →
      ((Fin p ⊕ Fin 0) ⊕ Fin (m + J.a)) ⊕ Fin (m + I.a) :=
    Sum.elim (Sum.inl ∘ Sum.inl) (Fin.addCases Sum.inr (Sum.inl ∘ Sum.inr))
  let φB : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin (m + J.a)) :=
    J.dom.imp (exUniqueRV (m := m + I.a) (I.dom.relabel gB_I ⊓ θ.relabel gB_θ))
  have hφB_down : Downward φB :=
    Downward.imp_of_isQF hJ.1
      (downward_exUniqueRV ((isQF_relabel hI.1 _).inf (isQF_relabel hθ _)))
  obtain ⟨N_B, hN_B⟩ := eventually_allRV_over B hB φB hφB_down (by
    intro K _ ϖ hK s hs hBs u hu
    rw [holds_imp, holds_exUniqueRV]
    intro hdomJ
    let w' : {v : Fin m → K // ∀ i, iRV (v i)} := ⟨fun i => u (Fin.castAdd J.a i), fun i => hu _⟩
    let τ' : {v : Fin J.a → K // ∀ i, iRV (v i)} := ⟨fun i => u (Fin.natAdd m i), fun i => hu _⟩
    have happ : Fin.append w'.1 τ'.1 = u := by
      funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [w', τ']
    have hdomJ' : Holds ϖ J.dom (J.assignK s w'.1 τ'.1) := by
      simpa only [GammaCodeP.assignK, happ] using hdomJ
    obtain ⟨w, τ, hdomI, hgr, huniq⟩ := (hHyp K ϖ hK s hs hBs).2.2.2.1 w' τ' hdomJ'
    refine ⟨⟨Fin.append w.1 τ.1, fun j =>
        Fin.addCases (fun k => by rw [Fin.append_left]; exact w.2 k)
          (fun k => by rw [Fin.append_right]; exact τ.2 k) j⟩,
      ?_, ?_⟩
    · dsimp only
      rw [holds_inf, holds_relabel, holds_relabel, sum_elim_comp_splitAppSwap]
      have h1 : Sum.elim (Sum.elim s u) (Fin.append w.1 τ.1) ∘ gB_I = I.assignK s w.1 τ.1 := by
        funext x; rcases x with _ | _ <;> rfl
      rw [h1, ← happ]
      exact ⟨hdomI, hgr⟩
    · rintro ⟨v, hv⟩ hgv
      dsimp only at hgv
      rw [holds_inf, holds_relabel, holds_relabel, sum_elim_comp_splitAppSwap] at hgv
      let w'' : {v : Fin m → K // ∀ i, iRV (v i)} :=
        ⟨fun i => v (Fin.castAdd I.a i), fun i => hv _⟩
      let τ'' : {v : Fin I.a → K // ∀ i, iRV (v i)} :=
        ⟨fun i => v (Fin.natAdd m i), fun i => hv _⟩
      have hvapp : Fin.append w''.1 τ''.1 = v := by
        funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [w'', τ'']
      have h1 : Sum.elim (Sum.elim s u) v ∘ gB_I = I.assignK s w''.1 τ''.1 := by
        funext x; rcases x with _ | j
        · rfl
        · simp only [Function.comp_apply, gB_I, Sum.elim_inr, GammaCodeP.assignK, hvapp]
      rw [h1, ← happ, ← hvapp] at hgv
      obtain ⟨hw'', hτ''⟩ := huniq w'' τ'' hgv.1 hgv.2
      exact Subtype.ext (by change v = Fin.append w.1 τ.1; rw [← hvapp, hw'', hτ'']))
  -- Transfer (D): combined weight preservation
  let M := (m + I.a) + (m + J.a)
  let mapI : (Fin p ⊕ Fin 0) ⊕ Fin (m + I.a) → (Fin p ⊕ Fin 0) ⊕ Fin (M + 2) :=
    Sum.map id (Fin.castAdd 2 ∘ Fin.castAdd (m + J.a))
  let mapJ : (Fin p ⊕ Fin 0) ⊕ Fin (m + J.a) → (Fin p ⊕ Fin 0) ⊕ Fin (M + 2) :=
    Sum.map id (Fin.castAdd 2 ∘ Fin.natAdd (m + I.a))
  let idxW (i : Fin m) : Fin (M + 2) := Fin.castAdd 2 (Fin.castAdd (m + J.a) (Fin.castAdd I.a i))
  let idxW' (i : Fin m) : Fin (M + 2) := Fin.castAdd 2 (Fin.natAdd (m + I.a) (Fin.castAdd J.a i))
  let idxT : Fin (M + 2) := Fin.natAdd M 0
  let idxT' : Fin (M + 2) := Fin.natAdd M 1
  let eqWt : LRVpt.Formula (Fin (2 + m + m)) :=
    vrvEqF
      (rvMulT (rvPowT (Term.var (0 : Fin (2 + m + m))) J.pres.n)
        (rvProdT (fun i => Term.var (Fin.castAdd m (Fin.natAdd 2 i)))
          (fun _ => I.pres.n * J.pres.n)))
      (rvMulT (rvPowT (Term.var 1) I.pres.n)
        (rvProdT (fun i => Term.var (Fin.natAdd (2 + m) i)) (fun _ => I.pres.n * J.pres.n)))
  let toWtRV : Fin (2 + m + m) → Fin (M + 2) :=
    Fin.addCases (Fin.addCases (fun k : Fin 2 => Fin.natAdd M k) idxW) idxW'
  let toWt : Fin (2 + m + m) → (Fin p ⊕ Fin 0) ⊕ Fin (M + 2) := Sum.inr ∘ toWtRV
  let φD : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin (M + 2)) :=
    (I.dom.relabel mapI ⊓ θ.relabel (Sum.map id (Fin.castAdd 2)) ⊓
      I.pres.graph.relabel (Sum.elim mapI (fun _ => Sum.inr idxT)) ⊓
      J.pres.graph.relabel (Sum.elim mapJ (fun _ => Sum.inr idxT'))).imp
      (eqWt.relabel toWt)
  have hφD_qf : φD.IsQF :=
    ((((isQF_relabel hI.1 _).inf (isQF_relabel hθ _)).inf
      (isQF_relabel hI.2 _)).inf (isQF_relabel hJ.2 _)).imp
      (isQF_relabel (isQF_vrvEqF _ _) _)
  obtain ⟨N_D, hN_D⟩ := eventually_allRV_over B hB φD (downward_of_isQF hφD_qf) (by
    intro K _ ϖ hK s hs hBs u hu
    rw [holds_imp, holds_inf, holds_inf, holds_inf,
      holds_relabel, holds_relabel, holds_relabel, holds_relabel, holds_relabel]
    rintro ⟨⟨⟨hdomI, hgr⟩, hprI⟩, hprJ⟩
    let w : {v : Fin m → K // ∀ i, iRV (v i)} := ⟨fun i => u (idxW i), fun i => hu _⟩
    let τ : {v : Fin I.a → K // ∀ i, iRV (v i)} :=
      ⟨fun i => u (Fin.castAdd 2 (Fin.castAdd (m + J.a) (Fin.natAdd m i))), fun i => hu _⟩
    let w' : {v : Fin m → K // ∀ i, iRV (v i)} := ⟨fun i => u (idxW' i), fun i => hu _⟩
    let τ' : {v : Fin J.a → K // ∀ i, iRV (v i)} :=
      ⟨fun i => u (Fin.castAdd 2 (Fin.natAdd (m + I.a) (Fin.natAdd m i))), fun i => hu _⟩
    let t : K := u idxT
    let t' : K := u idxT'
    have hmI : Sum.elim s u ∘ mapI = I.assignK s w.1 τ.1 := by
      rw [sum_elim_comp_map_id]
      congr 1; funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [Function.comp_apply, Fin.append_left, w, idxW]
      · simp only [Function.comp_apply, Fin.append_right, τ]
    have hmJ : Sum.elim s u ∘ mapJ = J.assignK s w'.1 τ'.1 := by
      rw [sum_elim_comp_map_id]
      congr 1; funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [Function.comp_apply, Fin.append_left, w', idxW']
      · simp only [Function.comp_apply, Fin.append_right, τ']
    have hθu : Sum.elim s u ∘ Sum.map id (Fin.castAdd 2) =
        Sum.elim s (Fin.append (Fin.append w.1 τ.1) (Fin.append w'.1 τ'.1)) := by
      rw [sum_elim_comp_map_id]
      congr 1; funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · rw [Fin.append_left]; refine Fin.addCases (fun l => ?_) (fun l => ?_) k <;> simp [w, τ, idxW]
      · rw [Fin.append_right]; refine Fin.addCases (fun l => ?_) (fun l => ?_) k <;> simp [w', τ', idxW']
    have hgpI : Sum.elim s u ∘ Sum.elim mapI (fun _ : Fin 1 => Sum.inr idxT) =
        Sum.elim (I.assignK s w.1 τ.1) (fun _ : Fin 1 => t) := by
      funext x; rcases x with x | _
      · exact congrFun hmI x
      · rfl
    have hgpJ : Sum.elim s u ∘ Sum.elim mapJ (fun _ : Fin 1 => Sum.inr idxT') =
        Sum.elim (J.assignK s w'.1 τ'.1) (fun _ : Fin 1 => t') := by
      funext x; rcases x with x | _
      · exact congrFun hmJ x
      · rfl
    have hwtu : Sum.elim s u ∘ toWt = Fin.append (Fin.append ![t, t'] w.1) w'.1 := by
      funext j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · rw [Fin.append_left]
        refine Fin.addCases (fun l => ?_) (fun l => ?_) k
        · simp only [Function.comp_apply, toWt, toWtRV, Sum.elim_inr, Fin.addCases_left,
            Fin.append_left]
          fin_cases l <;> rfl
        · simp only [Function.comp_apply, toWt, toWtRV, Sum.elim_inr, Fin.addCases_left,
            Fin.addCases_right, Fin.append_right, w]
      · simp only [Function.comp_apply, toWt, toWtRV, Sum.elim_inr, Fin.addCases_right,
          Fin.append_right, w']
    rw [hmI] at hdomI; rw [hθu] at hgr; rw [hgpI] at hprI; rw [hgpJ] at hprJ; rw [hwtu]
    exact (hHyp K ϖ hK s hs hBs).2.2.2.2.2 w w' τ τ' t t' (hu _) (hu _) hdomI hgr hprI hprJ)
  refine ⟨max (max N_I N_J) (max (max N_A1 N_A2) (max N_B N_D)), fun L hp b hBb => ?_⟩
  have hpI : N_I < L.p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hp
  have hpJ : N_J < L.p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hp
  have hpA1 : N_A1 < L.p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hp
  have hpA2 : N_A2 < L.p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hp
  have hpB : N_B < L.p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hp
  have hpD : N_D < L.p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hp
  have hILoc := hN_I L hpI b hBb
  have hJLoc := hN_J L hpJ b hBb
  let graphL (w : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV)
      (w' : Fin m → RVLUnit L.carrier) (τ' : Fin J.a → L.RV) : Prop :=
    Holds L.pt θ (Sum.elim (L.assign b Fin.elim0)
      (L.rvAssign (Fin.append (Fin.append (fun i => some (w i)) τ)
        (Fin.append (fun i => some (w' i)) τ'))))
  have hFwd (q : GammaSharpLP I L b) :
      ∃! r : GammaSharpLP J L b, graphL q.1.1 q.1.2 r.1.1 r.1.2 := by
    let uI : Fin (m + I.a) → L.RV := Fin.append (fun i => some (q.1.1 i)) q.1.2
    have hA1 := hN_A1 L hpA1 b hBb uI
    rw [holds_imp, local_holds_exUniqueRV] at hA1
    obtain ⟨uJ, huJ, huJuniq⟩ := hA1 q.2
    have hθ_eq (v : Fin (m + J.a) → L.RV) :
        Holds L.pt (θ.relabel gA1)
          (Sum.elim (Sum.elim (L.assign b Fin.elim0) (L.rvAssign uI)) (L.rvAssign v)) ↔
        Holds L.pt θ (Sum.elim (L.assign b Fin.elim0) (L.rvAssign (Fin.append uI v))) := by
      rw [holds_relabel, sum_elim_comp_splitApp, ← rvAssign_append]
    have hgr0 : Holds L.pt θ (Sum.elim (L.assign b Fin.elim0) (L.rvAssign (Fin.append uI uJ))) :=
      (hθ_eq uJ).mp huJ
    have hdomJ_raw : Holds L.pt J.dom
        (Sum.elim (L.assign b Fin.elim0) (L.rvAssign uJ)) := by
      have hA2 := hN_A2 L hpA2 b hBb (Fin.append uI uJ)
      rw [holds_imp, holds_inf, holds_relabel, holds_relabel, sum_elim_comp_map_id,
        sum_elim_comp_map_id] at hA2
      have h1 : L.rvAssign (Fin.append uI uJ) ∘ Fin.castAdd (m + J.a) = L.rvAssign uI := by
        funext j; simp only [Function.comp_apply, PointedLocalField.rvAssign, Fin.append_left]
      have h2 : L.rvAssign (Fin.append uI uJ) ∘ Fin.natAdd (m + I.a) = L.rvAssign uJ := by
        funext j; simp only [Function.comp_apply, PointedLocalField.rvAssign, Fin.append_right]
      rw [h1, h2] at hA2
      exact hA2 ⟨q.2, hgr0⟩
    let w'Raw : Fin m → L.RV := fun i => uJ (Fin.castAdd J.a i)
    let τ' : Fin J.a → L.RV := fun i => uJ (Fin.natAdd m i)
    have huJapp : Fin.append w'Raw τ' = uJ := by
      funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [w'Raw, τ']
    have hdomJ_app : Holds L.pt J.dom
        (Sum.elim (L.assign b Fin.elim0) (L.rvAssign (Fin.append w'Raw τ'))) := by
      simpa only [huJapp] using hdomJ_raw
    have hne := hJLoc.ne_none w'Raw τ' hdomJ_app
    let w' : Fin m → RVLUnit L.carrier :=
      fun i => (w'Raw i).get (Option.isSome_iff_ne_none.mpr (hne i))
    have hw' : (fun i => some (w' i)) = w'Raw := funext fun i => Option.some_get _
    have huJeq : Fin.append (fun i => some (w' i)) τ' = uJ := by rw [hw', huJapp]
    refine ⟨⟨(w', τ'), by simpa only [GammaCodeP.assignL, hw'] using hdomJ_app⟩,
      by simpa only [graphL, uI, huJeq] using hgr0,
      fun r hr => ?_⟩
    have hr_eq := huJuniq (Fin.append (fun i => some (r.1.1 i)) r.1.2) ((hθ_eq _).mpr hr)
    rw [← huJeq] at hr_eq
    apply Subtype.ext; apply Prod.ext
    · funext i
      have hi := congrFun hr_eq (Fin.castAdd J.a i)
      simp only [Fin.append_left, Option.some.injEq] at hi
      exact hi
    · funext i
      have hi := congrFun hr_eq (Fin.natAdd m i)
      simp only [Fin.append_right] at hi
      exact hi
  have hBwd (r : GammaSharpLP J L b) :
      ∃! q : GammaSharpLP I L b, graphL q.1.1 q.1.2 r.1.1 r.1.2 := by
    let uJ : Fin (m + J.a) → L.RV := Fin.append (fun i => some (r.1.1 i)) r.1.2
    have hB := hN_B L hpB b hBb uJ
    rw [holds_imp, local_holds_exUniqueRV] at hB
    obtain ⟨uI, huI, huIuniq⟩ := hB r.2
    have hbody (v : Fin (m + I.a) → L.RV) :
        Holds L.pt (I.dom.relabel gB_I ⊓ θ.relabel gB_θ)
          (Sum.elim (Sum.elim (L.assign b Fin.elim0) (L.rvAssign uJ)) (L.rvAssign v)) ↔
        Holds L.pt I.dom (Sum.elim (L.assign b Fin.elim0) (L.rvAssign v)) ∧
        Holds L.pt θ (Sum.elim (L.assign b Fin.elim0) (L.rvAssign (Fin.append v uJ))) := by
      rw [holds_inf, holds_relabel, holds_relabel, sum_elim_comp_splitAppSwap, ← rvAssign_append]
      have h1 : Sum.elim (Sum.elim (L.assign b Fin.elim0) (L.rvAssign uJ)) (L.rvAssign v) ∘ gB_I =
          Sum.elim (L.assign b Fin.elim0) (L.rvAssign v) := by
        funext x; rcases x with _ | _ <;> rfl
      rw [h1]
    obtain ⟨hdomI_raw, hgr0⟩ := (hbody uI).mp huI
    let wRaw : Fin m → L.RV := fun i => uI (Fin.castAdd I.a i)
    let τ : Fin I.a → L.RV := fun i => uI (Fin.natAdd m i)
    have huIapp : Fin.append wRaw τ = uI := by
      funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [wRaw, τ]
    have hdomI_app : Holds L.pt I.dom
        (Sum.elim (L.assign b Fin.elim0) (L.rvAssign (Fin.append wRaw τ))) := by
      simpa only [huIapp] using hdomI_raw
    have hne := hILoc.ne_none wRaw τ hdomI_app
    let w : Fin m → RVLUnit L.carrier :=
      fun i => (wRaw i).get (Option.isSome_iff_ne_none.mpr (hne i))
    have hw : (fun i => some (w i)) = wRaw := funext fun i => Option.some_get _
    have huIeq : Fin.append (fun i => some (w i)) τ = uI := by rw [hw, huIapp]
    refine ⟨⟨(w, τ), by simpa only [GammaCodeP.assignL, hw] using hdomI_app⟩,
      by simpa only [graphL, uJ, huIeq] using hgr0,
      fun q hq => ?_⟩
    have hq_eq := huIuniq (Fin.append (fun i => some (q.1.1 i)) q.1.2) ((hbody _).mpr ⟨q.2, hq⟩)
    rw [← huIeq] at hq_eq
    apply Subtype.ext; apply Prod.ext
    · funext i
      have hi := congrFun hq_eq (Fin.castAdd I.a i)
      simp only [Fin.append_left, Option.some.injEq] at hi
      exact hi
    · funext i
      have hi := congrFun hq_eq (Fin.natAdd m i)
      simp only [Fin.append_right] at hi
      exact hi
  let e : GammaSharpLP I L b ≃ GammaSharpLP J L b :=
    { toFun := fun q => (hFwd q).choose
      invFun := fun r => (hBwd r).choose
      left_inv := fun q => ((hBwd (hFwd q).choose).choose_spec.2 q (hFwd q).choose_spec.1).symm
      right_inv := fun r => ((hFwd (hBwd r).choose).choose_spec.2 r (hBwd r).choose_spec.1).symm }
  apply evGammaLP_eq_of_sharp_equiv I J L b hILoc hJLoc e
  intro q
  let r := e q
  have hgr : graphL q.1.1 q.1.2 r.1.1 r.1.2 := (hFwd q).choose_spec.1
  obtain ⟨t, ht⟩ := hILoc.pres_unique q.1.1 q.1.2 q.2
  obtain ⟨t', ht'⟩ := hJLoc.pres_unique r.1.1 r.1.2 r.2
  have hgrI : I.pres.HoldsL L (I.assignL L b q.1.1 q.1.2) t := (ht (some t)).mpr rfl
  have hgrJ : J.pres.HoldsL L (J.assignL L b r.1.1 r.1.2) t' := (ht' (some t')).mpr rfl
  rw [hILoc.pres_valueL_eq q.2 hgrI, hJLoc.pres_valueL_eq r.2 hgrJ]
  change ((((vrvZ L.carrier t' : ℚ) / (J.pres.n : ℚ) : ℚ) : WithTop ℚ) +
      (((∑ j, vrvZ L.carrier (r.1.1 j) : ℤ) : ℚ) : WithTop ℚ)) =
    ((((vrvZ L.carrier t : ℚ) / (I.pres.n : ℚ) : ℚ) : WithTop ℚ) +
      (((∑ j, vrvZ L.carrier (q.1.1 j) : ℤ) : ℚ) : WithTop ℚ))
  rw [← WithTop.coe_add, ← WithTop.coe_add]
  apply congrArg (fun x : ℚ => (x : WithTop ℚ))
  -- Evaluate `φD` at `u`
  let uPair : Fin M → L.RV :=
    Fin.append (Fin.append (fun i => some (q.1.1 i)) q.1.2)
      (Fin.append (fun i => some (r.1.1 i)) r.1.2)
  let u : Fin (M + 2) → L.RV := Fin.append uPair ![some t, some t']
  have hD := hN_D L hpD b hBb u
  rw [holds_imp, holds_inf, holds_inf, holds_inf,
    holds_relabel, holds_relabel, holds_relabel, holds_relabel, holds_relabel] at hD
  have hmI : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘ mapI = I.assignL L b q.1.1 q.1.2 := by
    rw [sum_elim_comp_map_id]
    congr 1; funext j; simp only [Function.comp_apply, PointedLocalField.rvAssign, u, uPair,
      Fin.append_left]
  have hmJ : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘ mapJ = J.assignL L b r.1.1 r.1.2 := by
    rw [sum_elim_comp_map_id]
    congr 1; funext j; simp only [Function.comp_apply, PointedLocalField.rvAssign, u, uPair,
      Fin.append_left, Fin.append_right]
  have hθu : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘ Sum.map id (Fin.castAdd 2) =
      Sum.elim (L.assign b Fin.elim0) (L.rvAssign uPair) := by
    rw [sum_elim_comp_map_id]
    congr 1; funext j; simp only [Function.comp_apply, PointedLocalField.rvAssign, u, Fin.append_left]
  have hgpI : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘
      Sum.elim mapI (fun _ : Fin 1 => Sum.inr idxT) =
      Sum.elim (I.assignL L b q.1.1 q.1.2) (fun _ : Fin 1 => L.rvPt t) := by
    funext x; rcases x with x | _
    · exact congrFun hmI x
    · simp only [Function.comp_apply, Sum.elim_inr, PointedLocalField.rvAssign, u, idxT,
        Fin.append_right, Matrix.cons_val_zero, PointedLocalField.rvPt]
  have hgpJ : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘
      Sum.elim mapJ (fun _ : Fin 1 => Sum.inr idxT') =
      Sum.elim (J.assignL L b r.1.1 r.1.2) (fun _ : Fin 1 => L.rvPt t') := by
    funext x; rcases x with x | _
    · exact congrFun hmJ x
    · simp only [Function.comp_apply, Sum.elim_inr, PointedLocalField.rvAssign, u, idxT',
        Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_zero, PointedLocalField.rvPt]
  rw [hmI, hθu, hgpI, hgpJ] at hD
  have hEqWt : Holds L.pt eqWt (L.rvAssign u ∘ toWtRV) := hD ⟨⟨⟨q.2, hgr⟩, hgrI⟩, hgrJ⟩
  let a : Fin (2 + m + m) → L.K := L.rvAssign u ∘ toWtRV
  have ha0 : ((Term.var (0 : Fin (2 + m + m)) : LRVpt.Term _).realize
      (M := Section2.Pointed L.K L.pt) a : L.K) = L.rvPt t := by
    change L.rvAssign u (toWtRV 0) = L.rvPt t
    have h0 : toWtRV 0 = idxT := by
      change toWtRV (Fin.castAdd m (Fin.castAdd m (0 : Fin 2))) = idxT
      simp only [toWtRV, Fin.addCases_left, idxT]
    rw [h0]
    simp only [PointedLocalField.rvAssign, u, idxT, Fin.append_right, Matrix.cons_val_zero,
      PointedLocalField.rvPt]
  have ha1 : ((Term.var (1 : Fin (2 + m + m)) : LRVpt.Term _).realize
      (M := Section2.Pointed L.K L.pt) a : L.K) = L.rvPt t' := by
    change L.rvAssign u (toWtRV 1) = L.rvPt t'
    have h1eq : (1 : Fin (2 + m + m)) = Fin.castAdd m (Fin.castAdd m (1 : Fin 2)) := by
      apply Fin.ext
      change 1 % (2 + m + m) = (1 : Fin 2).val
      rw [Nat.mod_eq_of_lt (by omega)]
      rfl
    have h1 : toWtRV 1 = idxT' := by
      rw [h1eq]
      simp only [toWtRV, Fin.addCases_left, idxT']
    rw [h1]
    simp only [PointedLocalField.rvAssign, u, idxT', Fin.append_right, Matrix.cons_val_one,
      Matrix.cons_val_zero, PointedLocalField.rvPt]
  have haW (i : Fin m) : ((Term.var (Fin.castAdd m (Fin.natAdd 2 i)) : LRVpt.Term _).realize
      (M := Section2.Pointed L.K L.pt) a : L.K) = L.rvPt (q.1.1 i) := by
    change L.rvAssign u (toWtRV (Fin.castAdd m (Fin.natAdd 2 i))) = L.rvPt (q.1.1 i)
    simp only [toWtRV, Fin.addCases_left, Fin.addCases_right, idxW, PointedLocalField.rvAssign,
      u, uPair, Fin.append_left, PointedLocalField.rvPt]
  have haW' (i : Fin m) : ((Term.var (Fin.natAdd (2 + m) i) : LRVpt.Term _).realize
      (M := Section2.Pointed L.K L.pt) a : L.K) = L.rvPt (r.1.1 i) := by
    change L.rvAssign u (toWtRV (Fin.natAdd (2 + m) i)) = L.rvPt (r.1.1 i)
    simp only [toWtRV, Fin.addCases_right, idxW', PointedLocalField.rvAssign,
      u, uPair, Fin.append_left, Fin.append_right, PointedLocalField.rvPt]
  obtain ⟨prodW, hprodW, hvProdW⟩ :=
    realize_rvProdT_unit L a (fun i => Term.var (Fin.castAdd m (Fin.natAdd 2 i)))
      (fun _ => I.pres.n * J.pres.n) q.1.1 haW
  obtain ⟨prodW', hprodW', hvProdW'⟩ :=
    realize_rvProdT_unit L a (fun i => Term.var (Fin.natAdd (2 + m) i))
      (fun _ => I.pres.n * J.pres.n) r.1.1 haW'
  have hLHS := realize_rvMulT_unit L a _ _ (t ^ J.pres.n) prodW
    (realize_rvPowT_unit L a _ t ha0 J.pres.n) hprodW
  have hRHS := realize_rvMulT_unit L a _ _ (t' ^ I.pres.n) prodW'
    (realize_rvPowT_unit L a _ t' ha1 I.pres.n) hprodW'
  have hvEq := (holds_vrvEqF_unit L a _ _ _ _ hLHS hRHS).mp hEqWt
  rw [vrvZ_mul, vrvZ_mul, vrvZ_pow, vrvZ_pow, hvProdW, hvProdW',
    ← Finset.mul_sum, ← Finset.mul_sum] at hvEq
  exact prop41_2_weight_rat I.pres.pos J.pres.pos
    (vrvZ L.carrier t) (vrvZ L.carrier t')
    (∑ i, vrvZ L.carrier (q.1.1 i)) (∑ i, vrvZ L.carrier (r.1.1 i)) hvEq

/-- **Proposition 4.1 (2) over `𝕊_{E,ϖ}`.** -/
theorem prop41_2E (P : Polynomial ℤ) : Prop41_2E P := by
  intro m I J θ hI hJ hθ hHyp
  obtain ⟨N, hN⟩ := prop41_2_family (rootBaseF P) (rootBaseF_isQF P) I J θ hI hJ hθ
    (fun K _ ϖ hK => all_sorted_rootBaseF P (hHyp K ϖ hK))
  exact ⟨N, fun T hp => hN T.toPointedLocalField hp ![T.theta] (holdsAt_rootBaseF_theta T)⟩

end Prop41Part2

/-! ## Section 6: Proposition 4.1 (3) over `𝕊_{E,ϖ}` -/

section Prop41Part3

private theorem prop41_3_weight_rat {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (t t' d s s' : ℤ)
    (hwt : (n₁ : ℤ) * t' + ((n₁ * n₂ : ℕ) : ℤ) * d = (n₂ : ℤ) * t)
    (hsum : s' = s + d) :
    (t' : ℚ) / (n₂ : ℚ) + (s' : ℚ) = (t : ℚ) / (n₁ : ℚ) + (s : ℚ) := by
  have h1 : (n₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn₁)
  have h2 : (n₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn₂)
  have hq : (n₁ : ℚ) * (t' : ℚ) + (n₁ : ℚ) * (n₂ : ℚ) * (d : ℚ) = (n₂ : ℚ) * (t : ℚ) := by
    have := congrArg (Int.cast : ℤ → ℚ) hwt
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using this
  have hsq : (s' : ℚ) = (s : ℚ) + (d : ℚ) := by exact_mod_cast hsum
  rw [hsq]
  field_simp [h1, h2]
  linarith

/-- In a model of `ACVF`, if `w * d = w₀ * d₀` in `RV` with `vrv(d) = vrv(d₀) ≠ ∞`, then
`vrv(w) = vrv(w₀)`. -/
private theorem acvf_vrv_eq_of_mul_eq {K : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF]
    (ϖ : K) {w w₀ d d₀ : K} (hw : iRV w) (hw₀ : iRV w₀) (hd : iRV d) (hd₀ : iRV d₀)
    (hdne : d ≠ iRVZero)
    (hmul : iRVMul w d = iRVMul w₀ d₀)
    (hdv : Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![d₀, d]) :
    Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![w₀, w] := by
  let a : CanonicalRV.RVSort K := ⟨w₀, hw₀⟩
  let b : CanonicalRV.RVSort K := ⟨w, hw⟩
  let c : CanonicalRV.RVSort K := ⟨d₀, hd₀⟩
  let e : CanonicalRV.RVSort K := ⟨d, hd⟩
  have hce : Values.vrv c = Values.vrv e :=
    (Values.vrv_eq_iff c e).mpr ((holds_vrvEqF_pair ϖ d₀ d).mp hdv)
  have hene : Values.vrv e ≠ 0 := by
    intro hz
    rw [← Values.infinity_eq_zero, Values.vrv_eq_infinity_iff] at hz
    exact hdne hz
  have hbe : Values.vrv b * Values.vrv e = Values.vrv a * Values.vrv c := by
    rw [← Values.vrv_mul b e, ← Values.vrv_mul a c]
    exact congrArg Values.vrv (Subtype.ext hmul)
  rw [hce] at hbe
  have hab : Values.vrv a = Values.vrv b := (mul_right_cancel₀ hene hbe).symm
  exact (holds_vrvEqF_pair ϖ w₀ w).mpr ((Values.vrv_eq_iff a b).mp hab)

private theorem prop41_3_family {p r m : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0)) (hB : B.IsQF)
    (X : RVCode p 0 r) (I J : GammaCodeP p m) (hJ : J.a = I.a)
    (δS : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin 1))
    (i : Fin m) (c : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin (X.m + 1)))
    (hX : X.IsQF) (hI : I.IsQF) (hJqf : J.IsQF) (hδS : δS.IsQF) (hc : c.IsQF)
    (hHyp : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin 0 → K, IsSorted s → Holds ϖ B s →
        I.IsObject ϖ s ∧ J.IsObject ϖ s ∧ IsGammaPointP δS ϖ s ∧ IsTranslateP I J hJ δS i ϖ s ∧
        ∀ u : Fin X.m → K, (∀ j, iRV (u j)) → Holds ϖ X.dom (Sum.elim s u) →
          ∃ d : K, iRV d ∧ Holds ϖ δS (Sum.elim s ![d]) ∧
            Holds ϖ c (Sum.elim s (Fin.append u ![d])) ∧
            ∀ d' : K, iRV d' → Holds ϖ c (Sum.elim s (Fin.append u ![d'])) → d' = d) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ b : Fin p → L.carrier, L.HoldsAt B b Fin.elim0 →
        X.pointsL L b Fin.elim0 = ∅ ∨
          ((∃ d : RVLUnit L.carrier,
              Holds L.pt δS (Sum.elim (L.assign b Fin.elim0) ![L.rvPt d])) ∧
            J.evGammaL L b = I.evGammaL L b) := by
  classical
  obtain ⟨N_I, hN_I⟩ := gammaObjLocalP_eventually B hB I hI
    (fun K _ ϖ hK s hs hBs => (hHyp K ϖ hK s hs hBs).1)
  obtain ⟨N_J, hN_J⟩ := gammaObjLocalP_eventually B hB J hJqf
    (fun K _ ϖ hK s hs hBs => (hHyp K ϖ hK s hs hBs).2.1)
  -- Transfer 1: `δS(s; d) → d ≠ ∞`
  let φδ : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin 1) := δS.imp (neRVZeroF (Term.var (Sum.inr 0)))
  obtain ⟨N_δ, hN_δ⟩ := eventually_allRV_over B hB φδ
    (downward_of_isQF (hδS.imp (isQF_neRVZeroF _))) (by
    intro K _ ϖ hK s hs hBs u hu
    rw [holds_imp, holds_neRVZeroF_var]
    intro hδ
    have hu1 : u = ![u 0] := funext fun k => by rw [Fin.eq_zero k]; rfl
    rw [hu1] at hδ
    exact (hHyp K ϖ hK s hs hBs).2.2.1.2.1 (u 0) (hu 0) hδ)
  -- Transfer 2a: `X.dom(s; u) → ∃! d, c(s; u, d)`
  let gc1 : (Fin p ⊕ Fin 0) ⊕ Fin (X.m + 1) → ((Fin p ⊕ Fin 0) ⊕ Fin X.m) ⊕ Fin 1 :=
    Sum.elim (Sum.inl ∘ Sum.inl) (Fin.addCases (Sum.inl ∘ Sum.inr) Sum.inr)
  let φc1 : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin X.m) :=
    X.dom.imp (exUniqueRV (m := 1) (c.relabel gc1))
  have hφc1_down : Downward φc1 :=
    Downward.imp_of_isQF hX.1 (downward_exUniqueRV (isQF_relabel hc _))
  obtain ⟨N_c1, hN_c1⟩ := eventually_allRV_over B hB φc1 hφc1_down (by
    intro K _ ϖ hK s hs hBs u hu
    rw [holds_imp, holds_exUniqueRV]
    intro hdom
    obtain ⟨d, hdRV, _, hcd, hduniq⟩ := (hHyp K ϖ hK s hs hBs).2.2.2.2 u hu hdom
    refine ⟨⟨![d], fun k => by rw [Fin.eq_zero k]; exact hdRV⟩, ?_, ?_⟩
    · dsimp only
      rw [holds_relabel, sum_elim_comp_splitApp]
      exact hcd
    · rintro ⟨d', hd'RV⟩ hcd'
      dsimp only at hcd'
      rw [holds_relabel, sum_elim_comp_splitApp] at hcd'
      have hd'1 : d' = ![d' 0] := funext fun k => by rw [Fin.eq_zero k]; rfl
      rw [hd'1] at hcd'
      have h0 := hduniq (d' 0) (hd'RV 0) hcd'
      exact Subtype.ext (by change d' = ![d]; rw [hd'1, h0]))
  -- Transfer 2b: `X.dom(s; u) ∧ c(s; u, d) → δS(s; d)`
  let φc2 : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin (X.m + 1)) :=
    (X.dom.relabel (Sum.map id (Fin.castAdd 1)) ⊓ c).imp
      (δS.relabel (Sum.map id (Fin.natAdd X.m)))
  have hφc2_qf : φc2.IsQF :=
    ((isQF_relabel hX.1 _).inf hc).imp (isQF_relabel hδS _)
  obtain ⟨N_c2, hN_c2⟩ := eventually_allRV_over B hB φc2 (downward_of_isQF hφc2_qf) (by
    intro K _ ϖ hK s hs hBs u hu
    rw [holds_imp, holds_inf, holds_relabel, holds_relabel, sum_elim_comp_map_id,
      sum_elim_comp_map_id]
    rintro ⟨hdom, hcd⟩
    let u₀ : Fin X.m → K := fun j => u (Fin.castAdd 1 j)
    let d : K := u (Fin.natAdd X.m 0)
    have happ : Fin.append u₀ ![d] = u := by
      funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [Fin.append_left, u₀]
      · simp only [Fin.append_right, Fin.eq_zero k, Matrix.cons_val_zero, d]
    have hcd' : Holds ϖ c (Sum.elim s (Fin.append u₀ ![d])) := by rwa [happ]
    obtain ⟨d₀, _, hd₀δ, _, hd₀uniq⟩ := (hHyp K ϖ hK s hs hBs).2.2.2.2 u₀ (fun j => hu _) hdom
    have hdeq : d = d₀ := hd₀uniq d (hu _) hcd'
    have huδ : u ∘ Fin.natAdd X.m = ![d₀] := by
      funext k; rw [Fin.eq_zero k]; exact hdeq
    rw [huδ]
    exact hd₀δ)
  -- Shared index scheme for translation formulas: `((w : m) + (w' : m)) + (τ : I.a) + (d : 1)`
  let N := ((m + m) + I.a) + 1
  let idxW1 (j : Fin m) : Fin N := Fin.castAdd 1 (Fin.castAdd I.a (Fin.castAdd m j))
  let idxW2 (j : Fin m) : Fin N := Fin.castAdd 1 (Fin.castAdd I.a (Fin.natAdd m j))
  let idxTau (j : Fin I.a) : Fin N := Fin.castAdd 1 (Fin.natAdd (m + m) j)
  let idxD : Fin N := Fin.natAdd ((m + m) + I.a) 0
  let mapI : (Fin p ⊕ Fin 0) ⊕ Fin (m + I.a) → (Fin p ⊕ Fin 0) ⊕ Fin N :=
    Sum.map id (Fin.addCases idxW1 idxTau)
  let mapJ : (Fin p ⊕ Fin 0) ⊕ Fin (m + J.a) → (Fin p ⊕ Fin 0) ⊕ Fin N :=
    Sum.map id (Fin.addCases idxW2 (fun k => idxTau (Fin.cast hJ k)))
  let mulRel : LRVpt.Formula (Fin N) :=
    Formula.iInf fun j : Fin m =>
      if j = i then (Term.var (idxW2 j)).equal (rvMulT (Term.var (idxW1 j)) (Term.var idxD))
      else (Term.var (idxW2 j)).equal (Term.var (idxW1 j))
  have hmulRel_qf : mulRel.IsQF := isQF_iInf _ fun j => by
    split_ifs <;> exact isQF_equal _ _
  have holds_mulRel_iff {K : Type} [LRV.Structure K] (ϖ : K) (u : Fin N → K) :
      Holds ϖ mulRel u ↔
        (fun j => u (idxW2 j)) =
          Function.update (fun j => u (idxW1 j)) i
            (Structure.funMap (L := LRV) Fn.rvMul ![u (idxW1 i), u idxD]) := by
    dsimp only [mulRel]
    rw [holds_iInf, funext_iff]
    refine forall_congr' fun j => ?_
    by_cases hji : j = i
    · subst hji
      simp only [ite_true, holds_equal, realize_var_pt, realize_rvMulT_abstract,
        Function.update_self]
      rfl
    · simp only [hji, ite_false, holds_equal, realize_var_pt, Function.update_of_ne hji]
  -- Transfer 3: forward translation
  let φFwd : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin N) :=
    (δS.relabel (Sum.map id (fun _ => idxD)) ⊓ I.dom.relabel mapI ⊓
      mulRel.relabel Sum.inr).imp (J.dom.relabel mapJ)
  have hφFwd_qf : φFwd.IsQF :=
    (((isQF_relabel hδS _).inf (isQF_relabel hI.1 _)).inf (isQF_relabel hmulRel_qf _)).imp
      (isQF_relabel hJqf.1 _)
  obtain ⟨N_fwd, hN_fwd⟩ := eventually_allRV_over B hB φFwd (downward_of_isQF hφFwd_qf) (by
    intro K _ ϖ hK s hs hBs u hu
    rw [holds_imp, holds_inf, holds_inf, holds_relabel, holds_relabel, holds_relabel,
      holds_relabel, sum_elim_comp_map_id, sum_elim_comp_map_id, sum_elim_comp_map_id,
      comp_addCases, comp_addCases]
    rintro ⟨⟨hδ, hdomI⟩, hmul⟩
    have hmul' := (holds_mulRel_iff ϖ u).mp hmul
    have hδ' : Holds ϖ δS (Sum.elim s ![u idxD]) := by
      have heq : u ∘ (fun _ : Fin 1 => idxD) = ![u idxD] :=
        funext fun k => by rw [Fin.eq_zero k]; rfl
      rwa [heq] at hδ
    exact ((hHyp K ϖ hK s hs hBs).2.2.2.1.1 (u ∘ idxW2) (u ∘ idxTau)
      (fun j => hu _) (fun j => hu _)).mpr
      ⟨u ∘ idxW1, u idxD, fun j => hu _, hu _, hδ', hdomI, hmul'⟩)
  -- Transfer 4: backward translation
  let φBwd : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin N) :=
    ((Formula.iInf fun j : Fin m => neRVZeroF (Term.var (Sum.inr (idxW1 j)))) ⊓
      δS.relabel (Sum.map id (fun _ => idxD)) ⊓ J.dom.relabel mapJ ⊓
      mulRel.relabel Sum.inr).imp (I.dom.relabel mapI)
  have hφBwd_qf : φBwd.IsQF :=
    ((((isQF_iInf _ fun _ => isQF_neRVZeroF _).inf (isQF_relabel hδS _)).inf
      (isQF_relabel hJqf.1 _)).inf (isQF_relabel hmulRel_qf _)).imp (isQF_relabel hI.1 _)
  obtain ⟨N_bwd, hN_bwd⟩ := eventually_allRV_over B hB φBwd (downward_of_isQF hφBwd_qf) (by
    intro K _ ϖ hK s hs hBs u hu
    have : K ⊨ Axioms.ACVF := model_acvf_of_model00 ((modelsTheory_ACVFpt_iff ϖ).mp hK).1
    rw [holds_imp, holds_inf, holds_inf, holds_inf, holds_iInf,
      holds_relabel, holds_relabel, holds_relabel, holds_relabel,
      sum_elim_comp_map_id, sum_elim_comp_map_id, sum_elim_comp_map_id,
      comp_addCases, comp_addCases]
    rintro ⟨⟨⟨hwne, hδ⟩, hdomJ⟩, hmul⟩
    have hmul' := (holds_mulRel_iff ϖ u).mp hmul
    let w : Fin m → K := fun j => u (idxW1 j)
    let w' : Fin m → K := fun j => u (idxW2 j)
    let τ : Fin I.a → K := fun j => u (idxTau j)
    let d : K := u idxD
    have hδ' : Holds ϖ δS (Sum.elim s ![d]) := by
      have heq : u ∘ (fun _ : Fin 1 => idxD) = ![d] :=
        funext fun k => by rw [Fin.eq_zero k]; rfl
      rwa [heq] at hδ
    obtain ⟨w₀, d₀, hw₀RV, hd₀RV, hd₀δ, hdomI₀, hmul₀⟩ :=
      ((hHyp K ϖ hK s hs hBs).2.2.2.1.1 w' τ (fun j => hu _) (fun j => hu _)).mp hdomJ
    have hδpt := (hHyp K ϖ hK s hs hBs).2.2.1
    have hdne : d ≠ iRVZero := hδpt.2.1 d (hu _) hδ'
    have hdv : Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![d₀, d] :=
      hδpt.2.2.1 d₀ d hd₀RV (hu _) hd₀δ hδ'
    have hsameV : ∀ j, Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![w₀ j, w j] := by
      intro j
      by_cases hji : j = i
      · subst hji
        have hmEq : iRVMul (w j) d = iRVMul (w₀ j) d₀ := by
          have h1 := congrFun (hmul'.symm.trans hmul₀) j
          simp only [Function.update_self] at h1
          exact h1
        exact acvf_vrv_eq_of_mul_eq ϖ (hu _) (hw₀RV j) (hu _) hd₀RV hdne hmEq hdv
      · have hwEq : w j = w₀ j := by
          have h1 := congrFun (hmul'.symm.trans hmul₀) j
          simpa only [Function.update_of_ne hji] using h1
        rw [← hwEq, holds_vrvEqF_pair]
        have hrfl : Values.vrv (⟨w j, hu _⟩ : CanonicalRV.RVSort K) =
            Values.vrv (⟨w j, hu _⟩ : CanonicalRV.RVSort K) := rfl
        exact (Values.vrv_eq_iff _ _).mp hrfl
    exact (hHyp K ϖ hK s hs hBs).1.2.2.1 w₀ w τ hw₀RV (fun j => hu _) (fun j => hu _)
      (fun j => (holds_neRVZeroF_var ϖ (Sum.inr (idxW1 j)) (Sum.elim s u)).mp (hwne j))
      hdomI₀ hsameV)
  -- Transfer 5: presentation weight under translation
  let idxT : Fin (N + 2) := Fin.natAdd N 0
  let idxT' : Fin (N + 2) := Fin.natAdd N 1
  let mapI2 : (Fin p ⊕ Fin 0) ⊕ Fin (m + I.a) → (Fin p ⊕ Fin 0) ⊕ Fin (N + 2) :=
    Sum.map id (Fin.castAdd 2 ∘ Fin.addCases idxW1 idxTau)
  let mapJ2 : (Fin p ⊕ Fin 0) ⊕ Fin (m + J.a) → (Fin p ⊕ Fin 0) ⊕ Fin (N + 2) :=
    Sum.map id (Fin.castAdd 2 ∘ Fin.addCases idxW2 (fun k => idxTau (Fin.cast hJ k)))
  let wtFormula : LRVpt.Formula (Fin 3) :=
    vrvEqF (rvMulT (rvPowT (Term.var (0 : Fin 3)) I.pres.n)
      (rvPowT (Term.var 2) (I.pres.n * J.pres.n))) (rvPowT (Term.var 1) J.pres.n)
  let toWt3RV : Fin 3 → Fin (N + 2) := ![idxT', idxT, Fin.castAdd 2 idxD]
  let toWt3 : Fin 3 → (Fin p ⊕ Fin 0) ⊕ Fin (N + 2) := Sum.inr ∘ toWt3RV
  let φWt : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin (N + 2)) :=
    (δS.relabel (Sum.map id (fun _ => Fin.castAdd 2 idxD)) ⊓ I.dom.relabel mapI2 ⊓
      mulRel.relabel (Sum.inr ∘ Fin.castAdd 2) ⊓
      I.pres.graph.relabel (Sum.elim mapI2 (fun _ => Sum.inr idxT)) ⊓
      J.pres.graph.relabel (Sum.elim mapJ2 (fun _ => Sum.inr idxT'))).imp
      (wtFormula.relabel toWt3)
  have hφWt_qf : φWt.IsQF :=
    (((((isQF_relabel hδS _).inf (isQF_relabel hI.1 _)).inf (isQF_relabel hmulRel_qf _)).inf
      (isQF_relabel hI.2 _)).inf (isQF_relabel hJqf.2 _)).imp
      (isQF_relabel (isQF_vrvEqF _ _) _)
  obtain ⟨N_wt, hN_wt⟩ := eventually_allRV_over B hB φWt (downward_of_isQF hφWt_qf) (by
    intro K _ ϖ hK s hs hBs u hu
    rw [holds_imp, holds_inf, holds_inf, holds_inf, holds_inf,
      holds_relabel, holds_relabel, holds_relabel, holds_relabel, holds_relabel, holds_relabel]
    rintro ⟨⟨⟨⟨hδ, hdomI⟩, hmul⟩, hgrI⟩, hgrJ⟩
    let u₀ : Fin N → K := u ∘ Fin.castAdd 2
    have hmul' := (holds_mulRel_iff ϖ u₀).mp hmul
    let w : Fin m → K := fun j => u₀ (idxW1 j)
    let w' : Fin m → K := fun j => u₀ (idxW2 j)
    let τ : Fin I.a → K := fun j => u₀ (idxTau j)
    let d : K := u₀ idxD
    let t : K := u idxT
    let t' : K := u idxT'
    have hmI : Sum.elim s u ∘ mapI2 = I.assignK s w τ := by
      rw [sum_elim_comp_map_id]
      congr 1; exact comp_addCases u₀ idxW1 idxTau
    have hmJ : Sum.elim s u ∘ mapJ2 = J.assignK s w' (τ ∘ Fin.cast hJ) := by
      rw [sum_elim_comp_map_id]
      congr 1; exact comp_addCases u₀ idxW2 (fun k => idxTau (Fin.cast hJ k))
    have hδ' : Holds ϖ δS (Sum.elim s ![d]) := by
      rw [sum_elim_comp_map_id] at hδ
      have heq : u ∘ (fun _ : Fin 1 => Fin.castAdd 2 idxD) = ![d] :=
        funext fun k => by rw [Fin.eq_zero k]; rfl
      rwa [heq] at hδ
    have hgI' : Sum.elim s u ∘ Sum.elim mapI2 (fun _ : Fin 1 => Sum.inr idxT) =
        Sum.elim (I.assignK s w τ) (fun _ : Fin 1 => t) := by
      funext x; rcases x with x | _
      · exact congrFun hmI x
      · rfl
    have hgJ' : Sum.elim s u ∘ Sum.elim mapJ2 (fun _ : Fin 1 => Sum.inr idxT') =
        Sum.elim (J.assignK s w' (τ ∘ Fin.cast hJ)) (fun _ : Fin 1 => t') := by
      funext x; rcases x with x | _
      · exact congrFun hmJ x
      · rfl
    have hwtu : Sum.elim s u ∘ toWt3 = ![t', t, d] := by
      funext k; fin_cases k <;> rfl
    rw [hmI] at hdomI; rw [hgI'] at hgrI; rw [hgJ'] at hgrJ; rw [hwtu]
    have hgrJ'' : Holds ϖ J.pres.graph
        (Sum.elim (J.assignK s (Function.update w i (Structure.funMap (L := LRV) Fn.rvMul ![w i, d]))
          (τ ∘ Fin.cast hJ)) (fun _ => t')) := by
      rw [← hmul']
      exact hgrJ
    exact (hHyp K ϖ hK s hs hBs).2.2.2.1.2 w τ d t t' (fun j => hu _) (fun j => hu _)
      (hu _) (hu _) (hu _) hδ' hdomI hgrI hgrJ'')
  refine ⟨max (max (max N_I N_J) (max N_δ (max N_c1 N_c2))) (max (max N_fwd N_bwd) N_wt),
    fun L hp b hBb => ?_⟩
  have hpI : N_I < L.p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hp
  have hpJ : N_J < L.p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hp
  have hpδ : N_δ < L.p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hp
  have hpc1 : N_c1 < L.p :=
    lt_of_le_of_lt ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_left _ _)) hp
  have hpc2 : N_c2 < L.p :=
    lt_of_le_of_lt ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_left _ _)) hp
  have hpFwd : N_fwd < L.p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hp
  have hpBwd : N_bwd < L.p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hp
  have hpWt : N_wt < L.p :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hp
  by_cases hEmpty : X.pointsL L b Fin.elim0 = ∅
  · exact Or.inl hEmpty
  · right
    obtain ⟨uX, huX⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
    -- Extract `d ∈ RV(L)` with `L ⊨ δS(b; d)` from `c(b; uX, ·)`
    have hc1 := hN_c1 L hpc1 b hBb uX
    rw [holds_imp, local_holds_exUniqueRV] at hc1
    obtain ⟨dFn, hdFn, _⟩ := hc1 huX
    rw [holds_relabel, sum_elim_comp_splitApp, ← rvAssign_append] at hdFn
    have hc2 := hN_c2 L hpc2 b hBb (Fin.append uX dFn)
    rw [holds_imp, holds_inf, holds_relabel, holds_relabel, sum_elim_comp_map_id,
      sum_elim_comp_map_id] at hc2
    have hdomX' : Holds L.pt X.dom
        (Sum.elim (L.assign b Fin.elim0) (L.rvAssign (Fin.append uX dFn) ∘ Fin.castAdd 1)) := by
      have heq : L.rvAssign (Fin.append uX dFn) ∘ Fin.castAdd 1 = L.rvAssign uX := by
        funext j; simp only [Function.comp_apply, PointedLocalField.rvAssign, Fin.append_left]
      rw [heq]; exact huX
    have hδRaw : Holds L.pt δS (Sum.elim (L.assign b Fin.elim0) (L.rvAssign dFn)) := by
      have heq : L.rvAssign (Fin.append uX dFn) ∘ Fin.natAdd X.m = L.rvAssign dFn := by
        funext k; simp only [Function.comp_apply, PointedLocalField.rvAssign, Fin.append_right]
      rw [← heq]
      exact hc2 ⟨hdomX', hdFn⟩
    have hdne : dFn 0 ≠ none := by
      have hδne := hN_δ L hpδ b hBb dFn
      rw [holds_imp, holds_neRVZeroF_var] at hδne
      have hne := hδne hδRaw
      change (Sum.inr (dFn 0) : L.K) ≠ iRVZero at hne
      rw [ACVFQE.Models.ConcreteValued.rvZero_eq] at hne
      exact fun hnone => hne (congrArg Sum.inr hnone)
    cases hd0 : dFn 0 with
    | none => exact (hdne hd0).elim
    | some d =>
      have hdδ : Holds L.pt δS (Sum.elim (L.assign b Fin.elim0) ![L.rvPt d]) := by
        have heq : L.rvAssign dFn = ![L.rvPt d] := by
          funext k; rw [Fin.eq_zero k]
          simp only [PointedLocalField.rvAssign, hd0, Matrix.cons_val_zero, PointedLocalField.rvPt]
        rwa [heq] at hδRaw
      refine ⟨⟨d, hdδ⟩, ?_⟩
      -- Prove `J.evGammaL L b = I.evGammaL L b` via translation bijection on `I^♯(L)` and `J^♯(L)`
      have hILoc := hN_I L hpI b hBb
      have hJLoc := hN_J L hpJ b hBb
      let mkU (w w' : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV) : Fin N → L.RV :=
        Fin.append (Fin.append (Fin.append (fun j => some (w j)) (fun j => some (w' j))) τ) ![some d]
      have hmkU_w1 (w w' : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV) (j : Fin m) :
          mkU w w' τ (idxW1 j) = some (w j) := by
        simp only [mkU, idxW1, Fin.append_left]
      have hmkU_w2 (w w' : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV) (j : Fin m) :
          mkU w w' τ (idxW2 j) = some (w' j) := by
        simp only [mkU, idxW2, Fin.append_left, Fin.append_right]
      have hmkU_τ (w w' : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV) (j : Fin I.a) :
          mkU w w' τ (idxTau j) = τ j := by
        simp only [mkU, idxTau, Fin.append_left, Fin.append_right]
      have hmkU_d (w w' : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV) :
          mkU w w' τ idxD = some d := by
        simp only [mkU, idxD, Fin.append_right, Matrix.cons_val_zero]
      have hmkU_mapI (w w' : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV) :
          Sum.elim (L.assign b Fin.elim0) (L.rvAssign (mkU w w' τ)) ∘ mapI = I.assignL L b w τ := by
        rw [sum_elim_comp_map_id]
        congr 1; funext j; refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · simp only [Function.comp_apply, Fin.addCases_left, PointedLocalField.rvAssign, hmkU_w1,
            Fin.append_left]
        · simp only [Function.comp_apply, Fin.addCases_right, PointedLocalField.rvAssign, hmkU_τ,
            Fin.append_right]
      have hmkU_mapJ (w w' : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV) :
          Sum.elim (L.assign b Fin.elim0) (L.rvAssign (mkU w w' τ)) ∘ mapJ =
            J.assignL L b w' (τ ∘ Fin.cast hJ) := by
        rw [sum_elim_comp_map_id]
        congr 1; funext j; refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · simp only [Function.comp_apply, Fin.addCases_left, PointedLocalField.rvAssign, hmkU_w2,
            Fin.append_left]
        · simp only [Function.comp_apply, Fin.addCases_right, PointedLocalField.rvAssign, hmkU_τ,
            Fin.append_right]
      have hmkU_δ (w w' : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV) :
          Sum.elim (L.assign b Fin.elim0) (L.rvAssign (mkU w w' τ)) ∘
            Sum.map id (fun _ : Fin 1 => idxD) =
            Sum.elim (L.assign b Fin.elim0) ![L.rvPt d] := by
        rw [sum_elim_comp_map_id]
        congr 1; funext k; rw [Fin.eq_zero k]
        simp only [Function.comp_apply, PointedLocalField.rvAssign, hmkU_d,
          Matrix.cons_val_zero, PointedLocalField.rvPt]
      have hmkU_mul (w : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV) :
          Holds L.pt mulRel (L.rvAssign (mkU w (Function.update w i (w i * d)) τ)) := by
        rw [holds_mulRel_iff]
        funext j
        by_cases hji : j = i
        · subst hji
          simp only [PointedLocalField.rvAssign, hmkU_w2, hmkU_w1, hmkU_d, Function.update_self]
          exact (ACVFQE.Models.ConcreteValued.rvMul_eq (vL L.carrier) (some (w j)) (some d)).symm
        · simp only [PointedLocalField.rvAssign, hmkU_w2, hmkU_w1, Function.update_of_ne hji]
      let e : GammaSharpLP I L b ≃ GammaSharpLP J L b :=
        { toFun := fun q =>
            ⟨(Function.update q.1.1 i (q.1.1 i * d), q.1.2 ∘ Fin.cast hJ), by
              have hF := hN_fwd L hpFwd b hBb
                (mkU q.1.1 (Function.update q.1.1 i (q.1.1 i * d)) q.1.2)
              rw [holds_imp, holds_inf, holds_inf, holds_relabel, holds_relabel, holds_relabel,
                holds_relabel, hmkU_δ, hmkU_mapI, hmkU_mapJ] at hF
              exact hF ⟨⟨hdδ, q.2⟩, hmkU_mul q.1.1 q.1.2⟩⟩
          invFun := fun r =>
            let w : Fin m → RVLUnit L.carrier := Function.update r.1.1 i (r.1.1 i * d⁻¹)
            let τ : Fin I.a → L.RV := r.1.2 ∘ Fin.cast hJ.symm
            ⟨(w, τ), by
              have hw' : Function.update w i (w i * d) = r.1.1 := by
                funext j
                by_cases hji : j = i
                · subst hji; simp [w]
                · simp [w, hji]
              have hτ' : τ ∘ Fin.cast hJ = r.1.2 := by
                funext k; simp [τ]
              have hB := hN_bwd L hpBwd b hBb (mkU w r.1.1 τ)
              rw [holds_imp, holds_inf, holds_inf, holds_inf, holds_iInf,
                holds_relabel, holds_relabel, holds_relabel, holds_relabel,
                hmkU_δ, hmkU_mapI, hmkU_mapJ, hτ'] at hB
              refine hB ⟨⟨⟨fun j => ?_, hdδ⟩, r.2⟩, ?_⟩
              · rw [holds_neRVZeroF_var]
                change (Sum.inr (mkU w r.1.1 τ (idxW1 j)) : L.K) ≠ iRVZero
                rw [hmkU_w1, ACVFQE.Models.ConcreteValued.rvZero_eq]
                simp
              · rw [← hw']
                exact hmkU_mul w τ⟩
          left_inv := fun q => by
            apply Subtype.ext; apply Prod.ext
            · funext j
              by_cases hji : j = i
              · subst hji; simp
              · simp [hji]
            · funext k; simp
          right_inv := fun r => by
            apply Subtype.ext; apply Prod.ext
            · funext j
              by_cases hji : j = i
              · subst hji; simp
              · simp [hji]
            · funext k; simp }
      refine (evGammaLP_eq_of_sharp_equiv I J L b hILoc hJLoc e ?_).symm
      intro q
      let w := q.1.1
      let τ := q.1.2
      let w' := Function.update w i (w i * d)
      let τ' := τ ∘ Fin.cast hJ
      have hdomJ : Holds L.pt J.dom (J.assignL L b w' τ') := (e q).2
      obtain ⟨t, ht⟩ := hILoc.pres_unique w τ q.2
      obtain ⟨t', ht'⟩ := hJLoc.pres_unique w' τ' hdomJ
      have hgrI : I.pres.HoldsL L (I.assignL L b w τ) t := (ht (some t)).mpr rfl
      have hgrJ : J.pres.HoldsL L (J.assignL L b w' τ') t' := (ht' (some t')).mpr rfl
      change J.pres.valueL L (J.assignL L b w' τ') +
          (((∑ j, vrvZ L.carrier (w' j) : ℤ) : ℚ) : WithTop ℚ) =
        I.pres.valueL L (I.assignL L b w τ) +
          (((∑ j, vrvZ L.carrier (w j) : ℤ) : ℚ) : WithTop ℚ)
      rw [hILoc.pres_valueL_eq q.2 hgrI, hJLoc.pres_valueL_eq hdomJ hgrJ,
        ← WithTop.coe_add, ← WithTop.coe_add]
      apply congrArg (fun x : ℚ => (x : WithTop ℚ))
      have hsum : (∑ j : Fin m, vrvZ L.carrier (w' j)) =
          (∑ j : Fin m, vrvZ L.carrier (w j)) + vrvZ L.carrier d := by
        have hfn : (fun j => vrvZ L.carrier (w' j)) =
            Function.update (fun j => vrvZ L.carrier (w j)) i
              (vrvZ L.carrier (w i) + vrvZ L.carrier d) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [w', vrvZ_mul]
          · simp [w', hji]
        rw [hfn, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
        have hadd := Finset.add_sum_erase Finset.univ (fun j => vrvZ L.carrier (w j))
          (Finset.mem_univ i)
        linarith
      -- Evaluate `φWt`
      let u : Fin (N + 2) → L.RV := Fin.append (mkU w w' τ) ![some t, some t']
      have hW := hN_wt L hpWt b hBb u
      rw [holds_imp, holds_inf, holds_inf, holds_inf, holds_inf,
        holds_relabel, holds_relabel, holds_relabel, holds_relabel, holds_relabel,
        holds_relabel] at hW
      have hu0 : L.rvAssign u ∘ Fin.castAdd 2 = L.rvAssign (mkU w w' τ) := by
        funext j; simp only [Function.comp_apply, PointedLocalField.rvAssign, u, Fin.append_left]
      have hu_δ : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘
          Sum.map id (fun _ : Fin 1 => Fin.castAdd 2 idxD) =
          Sum.elim (L.assign b Fin.elim0) ![L.rvPt d] := by
        rw [sum_elim_comp_map_id]
        congr 1; funext k; rw [Fin.eq_zero k]
        simp only [Function.comp_apply, PointedLocalField.rvAssign, u, Fin.append_left, hmkU_d,
          Matrix.cons_val_zero, PointedLocalField.rvPt]
      have hu_mapI : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘ mapI2 = I.assignL L b w τ := by
        rw [sum_elim_comp_map_id]
        change Sum.elim (L.assign b Fin.elim0)
          ((L.rvAssign u ∘ Fin.castAdd 2) ∘ Fin.addCases idxW1 idxTau) = _
        rw [hu0, ← sum_elim_comp_map_id]
        exact hmkU_mapI w w' τ
      have hu_mapJ : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘ mapJ2 =
          J.assignL L b w' τ' := by
        rw [sum_elim_comp_map_id]
        change Sum.elim (L.assign b Fin.elim0)
          ((L.rvAssign u ∘ Fin.castAdd 2) ∘ Fin.addCases idxW2 (fun k => idxTau (Fin.cast hJ k))) = _
        rw [hu0, ← sum_elim_comp_map_id]
        exact hmkU_mapJ w w' τ
      have hu_grI : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘
          Sum.elim mapI2 (fun _ : Fin 1 => Sum.inr idxT) =
          Sum.elim (I.assignL L b w τ) (fun _ : Fin 1 => L.rvPt t) := by
        funext x; rcases x with x | _
        · exact congrFun hu_mapI x
        · simp only [Function.comp_apply, Sum.elim_inr, PointedLocalField.rvAssign, u, idxT,
            Fin.append_right, Matrix.cons_val_zero, PointedLocalField.rvPt]
      have hu_grJ : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘
          Sum.elim mapJ2 (fun _ : Fin 1 => Sum.inr idxT') =
          Sum.elim (J.assignL L b w' τ') (fun _ : Fin 1 => L.rvPt t') := by
        funext x; rcases x with x | _
        · exact congrFun hu_mapJ x
        · simp only [Function.comp_apply, Sum.elim_inr, PointedLocalField.rvAssign, u, idxT',
            Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_zero, PointedLocalField.rvPt]
      have hu_mul : Sum.elim (L.assign b Fin.elim0) (L.rvAssign u) ∘ (Sum.inr ∘ Fin.castAdd 2) =
          L.rvAssign (mkU w w' τ) := hu0
      rw [hu_δ, hu_mapI, hu_mul, hu_grI, hu_grJ] at hW
      have hWtHold : Holds L.pt wtFormula (L.rvAssign u ∘ toWt3RV) :=
        hW ⟨⟨⟨⟨hdδ, q.2⟩, hmkU_mul w τ⟩, hgrI⟩, hgrJ⟩
      let a3 : Fin 3 → L.K := L.rvAssign u ∘ toWt3RV
      have ha3_0 : ((Term.var (0 : Fin 3) : LRVpt.Term _).realize
          (M := Section2.Pointed L.K L.pt) a3 : L.K) = L.rvPt t' := by
        change L.rvAssign u idxT' = L.rvPt t'
        simp only [PointedLocalField.rvAssign, u, idxT', Fin.append_right, Matrix.cons_val_one,
          Matrix.cons_val_zero, PointedLocalField.rvPt]
      have ha3_1 : ((Term.var (1 : Fin 3) : LRVpt.Term _).realize
          (M := Section2.Pointed L.K L.pt) a3 : L.K) = L.rvPt t := by
        change L.rvAssign u idxT = L.rvPt t
        simp only [PointedLocalField.rvAssign, u, idxT, Fin.append_right, Matrix.cons_val_zero,
          PointedLocalField.rvPt]
      have ha3_2 : ((Term.var (2 : Fin 3) : LRVpt.Term _).realize
          (M := Section2.Pointed L.K L.pt) a3 : L.K) = L.rvPt d := by
        change L.rvAssign u (Fin.castAdd 2 idxD) = L.rvPt d
        simp only [PointedLocalField.rvAssign, u, Fin.append_left, hmkU_d, PointedLocalField.rvPt]
      have hLHS := realize_rvMulT_unit L a3 _ _ (t' ^ I.pres.n) (d ^ (I.pres.n * J.pres.n))
        (realize_rvPowT_unit L a3 _ t' ha3_0 I.pres.n)
        (realize_rvPowT_unit L a3 _ d ha3_2 (I.pres.n * J.pres.n))
      have hRHS := realize_rvPowT_unit L a3 _ t ha3_1 J.pres.n
      have hvEq := (holds_vrvEqF_unit L a3 _ _ _ _ hLHS hRHS).mp hWtHold
      rw [vrvZ_mul, vrvZ_pow, vrvZ_pow, vrvZ_pow] at hvEq
      exact prop41_3_weight_rat I.pres.pos J.pres.pos
        (vrvZ L.carrier t) (vrvZ L.carrier t') (vrvZ L.carrier d)
        (∑ j, vrvZ L.carrier (w j)) (∑ j, vrvZ L.carrier (w' j)) hvEq hsum

/-- **Proposition 4.1 (3) over `𝕊_{E,ϖ}`.** -/
theorem prop41_3E (P : Polynomial ℤ) : Prop41_3E P := by
  intro r m X I J hJ δS i c hX hI hJqf hδS hc hHyp
  obtain ⟨N, hN⟩ := prop41_3_family (rootBaseF P) (rootBaseF_isQF P) X I J hJ δS i c
    hX hI hJqf hδS hc (fun K _ ϖ hK => all_sorted_rootBaseF P (fun y hy => (hHyp K ϖ hK y hy).2))
  exact ⟨N, fun T hp => hN T.toPointedLocalField hp ![T.theta] (holdsAt_rootBaseF_theta T)⟩

end Prop41Part3

/-! ## Section 7: Non-invariance under translations over `𝕊_{E,ϖ}` -/

section Prop41NotInvariant

private def liftParamMap {p n : ℕ} : (Fin 0 ⊕ Fin 0) ⊕ Fin n → (Fin p ⊕ Fin 0) ⊕ Fin n :=
  Sum.elim (Sum.elim Fin.elim0 Fin.elim0) Sum.inr

/-- Adjoin `p` unused VF parameters to a parameter-free `GammaCode`. -/
private def liftGammaCode {p m : ℕ} (I : Section4.GammaCode m) : GammaCodeP p m where
  a := I.a
  dom := I.dom.relabel liftParamMap
  pres := I.pres.relabel liftParamMap

private theorem liftGammaCode_isQF {p m : ℕ} {I : Section4.GammaCode m} (hI : I.IsQF) :
    (liftGammaCode (p := p) I).IsQF :=
  ⟨isQF_relabel hI.1 _, isQF_relabel hI.2 _⟩

private theorem liftGammaCode_assignK_comp {p m : ℕ} (I : Section4.GammaCode m) {K : Type}
    (s : Fin p ⊕ Fin 0 → K) (w : Fin m → K) (τ : Fin I.a → K) :
    (liftGammaCode I).assignK s w τ ∘ liftParamMap = I.assignK w τ := by
  funext x
  rcases x with (i | i) | j
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · rfl

private theorem liftGammaCode_dom_iff {p m : ℕ} (I : Section4.GammaCode m) {K : Type}
    [LRV.Structure K] (ϖ : K) (s : Fin p ⊕ Fin 0 → K) (w : Fin m → K) (τ : Fin I.a → K) :
    Holds ϖ (liftGammaCode I).dom ((liftGammaCode I).assignK s w τ) ↔
      Holds ϖ I.dom (I.assignK w τ) := by
  change Holds ϖ (I.dom.relabel liftParamMap) ((liftGammaCode I).assignK s w τ) ↔ _
  rw [holds_relabel, liftGammaCode_assignK_comp]

private theorem liftGammaCode_pres_iff {p m : ℕ} (I : Section4.GammaCode m) {K : Type}
    [LRV.Structure K] (ϖ : K) (s : Fin p ⊕ Fin 0 → K) (w : Fin m → K) (τ : Fin I.a → K)
    (t : K) :
    Holds ϖ (liftGammaCode I).pres.graph (Sum.elim ((liftGammaCode I).assignK s w τ) fun _ => t) ↔
      Holds ϖ I.pres.graph (Sum.elim (I.assignK w τ) fun _ => t) := by
  change Holds ϖ (I.pres.graph.relabel (Sum.map liftParamMap id)) _ ↔ _
  rw [holds_relabel]
  have heq : Sum.elim ((liftGammaCode I).assignK s w τ) (fun _ : Fin 1 => t) ∘
      Sum.map liftParamMap id = Sum.elim (I.assignK w τ) (fun _ : Fin 1 => t) := by
    funext x
    rcases x with ((i | i) | j) | k
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · rfl
    · rfl
  rw [heq]

private theorem liftGammaCode_isObject {p m : ℕ} (I : Section4.GammaCode m) {K : Type}
    [LRV.Structure K] (ϖ : K) (s : Fin p ⊕ Fin 0 → K) (h : I.IsObject ϖ) :
    (liftGammaCode I).IsObject ϖ s := by
  simp only [GammaCodeP.IsObject, liftGammaCode_dom_iff, liftGammaCode_pres_iff]
  exact h

private theorem liftDeltaS_iff {p : ℕ} (δS : LRVpt.Formula (Fin 1)) {K : Type} [LRV.Structure K]
    (ϖ : K) (s : Fin p ⊕ Fin 0 → K) (d : K) :
    Holds ϖ (δS.relabel (Sum.inr : Fin 1 → (Fin p ⊕ Fin 0) ⊕ Fin 1)) (Sum.elim s ![d]) ↔
      Holds ϖ δS ![d] := by
  rw [holds_relabel]
  rfl

private theorem liftGammaPoint {p : ℕ} (δS : LRVpt.Formula (Fin 1)) {K : Type} [LRV.Structure K]
    (ϖ : K) (s : Fin p ⊕ Fin 0 → K) (h : Section4.IsGammaPoint δS ϖ) :
    IsGammaPointP (δS.relabel (Sum.inr : Fin 1 → (Fin p ⊕ Fin 0) ⊕ Fin 1)) ϖ s := by
  simp only [IsGammaPointP, liftDeltaS_iff]
  exact h

private theorem liftTranslate {p m : ℕ} (I J : Section4.GammaCode m) (hJ : J.a = I.a)
    (δS : LRVpt.Formula (Fin 1)) (i : Fin m) {K : Type} [LRV.Structure K]
    (ϖ : K) (s : Fin p ⊕ Fin 0 → K) (h : Section4.IsTranslate I J hJ δS i ϖ) :
    IsTranslateP (liftGammaCode I) (liftGammaCode J) hJ
      (δS.relabel (Sum.inr : Fin 1 → (Fin p ⊕ Fin 0) ⊕ Fin 1)) i ϖ s := by
  simp only [IsTranslateP, liftGammaCode_dom_iff, liftGammaCode_pres_iff, liftDeltaS_iff]
  exact h

private theorem liftGammaCode_assignL_comp {p m : ℕ} (I : Section4.GammaCode m)
    (L : PointedLocalField) (b : Fin p → L.carrier) (w : Fin m → RVLUnit L.carrier)
    (τ : Fin I.a → L.RV) :
    (liftGammaCode I).assignL L b w τ ∘ liftParamMap = I.assignL L w τ := by
  funext x
  rcases x with (i | i) | j
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · rfl

private theorem liftGammaCode_dom_local_iff {p m : ℕ} (I : Section4.GammaCode m)
    (L : PointedLocalField) (b : Fin p → L.carrier) (w : Fin m → RVLUnit L.carrier)
    (τ : Fin I.a → L.RV) :
    Holds L.pt (liftGammaCode I).dom ((liftGammaCode I).assignL L b w τ) ↔
      Holds L.pt I.dom (I.assignL L w τ) := by
  change Holds L.pt (I.dom.relabel liftParamMap) ((liftGammaCode I).assignL L b w τ) ↔ _
  rw [holds_relabel, liftGammaCode_assignL_comp]

private theorem liftGammaCode_pointsL {p m : ℕ} (I : Section4.GammaCode m)
    (L : PointedLocalField) (b : Fin p → L.carrier) :
    (liftGammaCode I).pointsL L b = I.pointsL L := by
  ext x
  exact exists_congr fun w => and_congr_left' (liftGammaCode_dom_local_iff I L b w x.1)

private theorem liftGammaCode_sigmaL {p m : ℕ} (I : Section4.GammaCode m)
    (L : PointedLocalField) (b : Fin p → L.carrier) (x : (Fin I.a → L.RV) × (Fin m → ℤ)) :
    (liftGammaCode I).sigmaL L b x = I.sigmaL L x := by
  classical
  unfold GammaCodeP.sigmaL Section4.GammaCode.sigmaL
  have hval (w : Fin m → RVLUnit L.carrier) :
      (liftGammaCode I).pres.valueL L ((liftGammaCode I).assignL L b w x.1) =
        I.pres.valueL L (I.assignL L w x.1) := by
    change (I.pres.relabel liftParamMap).valueL L ((liftGammaCode I).assignL L b w x.1) = _
    rw [presValueL_relabel, liftGammaCode_assignL_comp]
  have hpred : (fun w : Fin m → RVLUnit L.carrier =>
      Holds L.pt (liftGammaCode I).dom ((liftGammaCode I).assignL L b w x.1) ∧
        ∀ i, vrvZ L.carrier (w i) = x.2 i) =
      (fun w : Fin m → RVLUnit L.carrier =>
        Holds L.pt I.dom (I.assignL L w x.1) ∧ ∀ i, vrvZ L.carrier (w i) = x.2 i) := by
    funext w
    exact propext (and_congr_left' (liftGammaCode_dom_local_iff I L b w x.1))
  change (if h : ∃ w, (fun w : Fin m → RVLUnit L.carrier =>
        Holds L.pt (liftGammaCode I).dom ((liftGammaCode I).assignL L b w x.1) ∧
          ∀ i, vrvZ L.carrier (w i) = x.2 i) w
      then (liftGammaCode I).pres.valueL L ((liftGammaCode I).assignL L b h.choose x.1) else ⊤) =
    if h : ∃ w, (fun w : Fin m → RVLUnit L.carrier =>
        Holds L.pt I.dom (I.assignL L w x.1) ∧ ∀ i, vrvZ L.carrier (w i) = x.2 i) w
      then I.pres.valueL L (I.assignL L h.choose x.1) else ⊤
  simp_rw [hval]
  rw [hpred]

private theorem liftGammaCode_evGammaL {p m : ℕ} (I : Section4.GammaCode m)
    (L : PointedLocalField) (b : Fin p → L.carrier) :
    (liftGammaCode I).evGammaL L b = I.evGammaL L := by
  unfold GammaCodeP.evGammaL Section4.GammaCode.evGammaL
  let e : (liftGammaCode I).pointsL L b ≃ I.pointsL L :=
    Equiv.subtypeEquivRight fun x => Set.ext_iff.mp (liftGammaCode_pointsL I L b) x
  refine (tsum_congr fun x => ?_).trans (e.tsum_eq _)
  exact congrArg (fun z => qpowQ L.carrier (z + (((∑ i, x.1.2 i : ℤ) : ℚ) : WithTop ℚ)))
    (liftGammaCode_sigmaL I L b x.1)

/-- **The text after Proposition 4.1, over `𝕊_{E,ϖ}`.** -/
theorem prop41NotInvariantE (P : Polynomial ℤ) : Prop41NotInvariantE P := by
  obtain ⟨I₀, J₀, hJ₀, δS₀, hI₀, hJ₀qf, hδS₀, hMod, hLoc⟩ := Section4.prop41NotInvariant
  refine ⟨liftGammaCode I₀, liftGammaCode J₀, hJ₀,
    δS₀.relabel (Sum.inr : Fin 1 → (Fin 1 ⊕ Fin 0) ⊕ Fin 1),
    liftGammaCode_isQF hI₀, liftGammaCode_isQF hJ₀qf, isQF_relabel hδS₀ _, ?_, ?_⟩
  · intro K _ ϖ hK y _
    obtain ⟨h1, h2, h3, h4⟩ := hMod K ϖ hK
    exact ⟨liftGammaCode_isObject I₀ ϖ (rootAssign y) h1,
      liftGammaCode_isObject J₀ ϖ (rootAssign y) h2,
      liftGammaPoint δS₀ ϖ (rootAssign y) h3,
      liftTranslate I₀ J₀ hJ₀ δS₀ 0 ϖ (rootAssign y) h4⟩
  · intro T hord
    rw [liftGammaCode_evGammaL, liftGammaCode_evGammaL]
    exact hLoc T.toPointedLocalField hord

end Prop41NotInvariant

end SpecializingHK.PaperII.Section6
