import SpecializingHK.PaperII.Section3.Statements
import SpecializingHK.PaperI.Section4.FormulaKit

/-!
# Theorem 3.6 (2)

Proposition 3.5 gives decomposition certificates in henselian realizations. Each ambient graph
is guarded by a quantifier-free formula for its commuting-bijection property. Compactness gives a
finite cover by certificates over local fields of sufficiently large residue characteristic, and
the first valid certificate selects the pieces.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section6
open SpecializingHK.PaperI SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

namespace SpecializingHK.PaperII.Section3

namespace Thm36Two

private theorem qfSubst {α β : Type} {n : ℕ} {φ : LRV.BoundedFormula α n}
    (hφ : φ.IsQF) (f : α ⊕ Fin n → LRVpt.Term β) :
    ((incl.onFormula φ.toFormula).subst f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ h₁ h₂ => exact h₁.imp h₂

private theorem pointedQE {α : Type} (φ : LRVpt.Formula α) :
    ∃ ψ : LRVpt.Formula α, ψ.IsQF ∧
      ∀ (K : Type) [LRV.Structure K] (pt : K), ModelsTheory pt ACVFpt →
        ∀ a, Holds pt ψ a ↔ Holds pt φ a := by
  let ρ : LRV.Formula (Unit ⊕ α) := BoundedFormula.constantsVarsEquiv φ
  obtain ⟨χ, hχ, hqe⟩ := LocalAssembly.fullQE _ 0 ρ
  let f : (Unit ⊕ α) ⊕ Fin 0 → LRVpt.Term α :=
    Sum.elim (Sum.elim (fun _ => tPt) Term.var) Fin.elim0
  refine ⟨(incl.onFormula χ.toFormula).subst f, qfSubst hχ f, ?_⟩
  intro K _ pt hK a
  change ((incl.onBoundedFormula χ.toFormula).subst f).Realize
    (M := Pointed K pt) a default ↔ φ.Realize (M := Pointed K pt) a
  rw [BoundedFormula.realize_subst (M := Pointed K pt), LHom.realize_onBoundedFormula]
  have he : (fun i => (f i).realize (M := Pointed K pt) a) =
      Sum.elim (Sum.elim (fun _ => pt) a) Fin.elim0 := by
    funext i
    rcases i with (i | i) | i
    · rfl
    · rfl
    · exact i.elim0
  rw [he]
  change χ.toFormula.Realize (M := K) (Sum.elim (Sum.elim (fun _ => pt) a) Fin.elim0) ↔ _
  rw [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact (hqe K (canonicalACVF_of_ACVFpt hK) _ Fin.elim0).symm.trans
    (BoundedFormula.realize_constantsVarsEquiv (M := Pointed K pt) (φ := φ)
      (v := a) (xs := default))

private def emptyReduct : Expanded Language.empty →ᴸ LRV where
  onFunction := fun {_} => Sum.elim id Empty.elim
  onRelation := fun {_} => Sum.elim id Empty.elim

private instance emptyExpansion (K : Type) [LRV.Structure K] :
    (Expanded Language.empty).Structure K := by
  letI : Language.empty.Structure K := Language.emptyStructure
  infer_instance

private instance emptyInclusion (K : Type) [LRV.Structure K] :
    (LHom.sumInl : LRV →ᴸ Expanded Language.empty).IsExpansionOn K where
  map_onFunction _ _ := rfl
  map_onRelation _ _ := rfl

private instance emptyReductExpansion (K : Type) [LRV.Structure K] :
    emptyReduct.IsExpansionOn K where
  map_onFunction f _ := by cases f with | inl f => rfl | inr f => exact f.elim
  map_onRelation r _ := by cases r with | inl r => rfl | inr r => exact r.elim

private theorem models_emptyExtra (K : Type) [LRV.Structure K] :
    K ⊨ HenselianTheory.extraSortAxioms Language.empty := by
  constructor
  rintro σ ((⟨n, f, _⟩ | ⟨n, f, _⟩) | ⟨n, f, _⟩) <;> exact f.elim

private def generators {K A : Type} (pt : K) (s : A → K) : Unit ⊕ A → K :=
  Sum.elim (fun _ => pt) s

private theorem term_of_generated {K A : Type} [LRV.Structure K] (pt : K) (s : A → K)
    {a : K} (ha : a ∈ Substructure.closure LRV (Set.range (generators pt s))) :
    ∃ t : LRV.Term (Unit ⊕ A), t.realize (generators pt s) = a := by
  obtain ⟨t, ht⟩ := Substructure.mem_closure_iff_exists_term.mp ha
  let pick : Set.range (generators pt s) → Unit ⊕ A := fun b => Classical.choose b.property
  refine ⟨t.relabel pick, ?_⟩
  rw [Term.realize_relabel]
  have he : generators pt s ∘ pick = Subtype.val :=
    funext fun b => Classical.choose_spec b.property
  exact he ▸ ht

/-- Replace every named element of a generated substructure by a term in its generators. -/
private theorem formula_of_generated {K A I : Type} [LRV.Structure K] (pt : K) (s : A → K)
    {D : Set K} (hD : D ⊆ Substructure.closure LRV (Set.range (generators pt s)))
    {X : Set (I → K)} (hX : D.Definable LRV X) :
    ∃ φ : LRVpt.Formula (A ⊕ I), ∀ x, Holds pt φ (Sum.elim s x) ↔ x ∈ X := by
  obtain ⟨ρ, hρ⟩ := Set.definable_iff_exists_formula_sum.mp hX
  choose t ht using fun d : D => term_of_generated pt s (hD d.property)
  let v : Unit ⊕ A → LRVpt.Term (A ⊕ I) :=
    Sum.elim (fun _ => tPt) (Term.var ∘ Sum.inl)
  let f : D ⊕ I → LRVpt.Term (A ⊕ I) :=
    Sum.elim (fun d => (incl.onTerm (t d)).subst v) (Term.var ∘ Sum.inr)
  refine ⟨(incl.onFormula ρ).subst f, fun x => ?_⟩
  have he : (fun i => (f i).realize (M := Pointed K pt) (Sum.elim s x)) =
      Sum.elim Subtype.val x := by
    funext i
    rcases i with d | i
    · change ((incl.onTerm (t d)).subst v).realize (M := Pointed K pt) (Sum.elim s x) = d.val
      rw [Term.realize_subst, LHom.realize_onTerm]
      have hv : (fun a => (v a).realize (M := Pointed K pt) (Sum.elim s x)) =
          generators pt s := funext fun a => by cases a <;> rfl
      rw [hv]
      exact ht d
    · rfl
  change ((incl.onBoundedFormula ρ).subst f).Realize (M := Pointed K pt) (Sum.elim s x) default ↔ _
  rw [BoundedFormula.realize_subst, LHom.realize_onBoundedFormula, he]
  exact (Set.ext_iff.mp hρ x).symm

/-- At fixed generators a pointed formula is definable over any set containing them. -/
private theorem definable_at {K A I : Type} [LRV.Structure K] (pt : K) (s : A → K)
    {D : Set K} (hD : Set.range (generators pt s) ⊆ D) (φ : LRVpt.Formula (A ⊕ I)) :
    D.Definable (Expanded Language.empty) {x | Holds pt φ (Sum.elim s x)} := by
  let g : Unit ⊕ (A ⊕ I) → D ⊕ I
    | .inl u => .inl ⟨pt, hD ⟨.inl u, rfl⟩⟩
    | .inr (.inl a) => .inl ⟨s a, hD ⟨.inr a, rfl⟩⟩
    | .inr (.inr i) => .inr i
  let ρ : LRV.Formula (Unit ⊕ (A ⊕ I)) := BoundedFormula.constantsVarsEquiv φ
  refine Set.definable_iff_exists_formula_sum.mpr
    ⟨(LHom.sumInl : LRV →ᴸ Expanded Language.empty).onFormula (ρ.relabel g), ?_⟩
  ext x
  change Holds pt φ (Sum.elim s x) ↔
    ((LHom.sumInl : LRV →ᴸ Expanded Language.empty).onFormula (ρ.relabel g)).Realize
      (Sum.elim Subtype.val x)
  rw [LHom.realize_onFormula, Formula.realize_relabel]
  have hv : Sum.elim Subtype.val x ∘ g = Sum.elim (fun _ : Unit => pt) (Sum.elim s x) := by
    funext i
    rcases i with _ | (_ | _) <;> rfl
  rw [hv]
  exact (BoundedFormula.realize_constantsVarsEquiv (M := Pointed K pt)
    (φ := φ) (v := Sum.elim s x) (xs := default)).symm

private theorem definable_emptyReduct {K I : Type} [LRV.Structure K] {D : Set K}
    {X : Set (I → K)} (hX : D.Definable (Expanded Language.empty) X) : D.Definable LRV X := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hX
  refine Set.definable_iff_exists_formula_sum.mpr ⟨emptyReduct.onFormula φ, ?_⟩
  simpa only [LHom.realize_onFormula] using hφ

/-! ## Formulas for the graph conditions and the decomposition certificate -/

section Syntax

variable {A I J K : Type} [LRV.Structure K] (pt : K)

private theorem holds_relabel (φ : LRVpt.Formula A) (f : A → I) (a : I → K) :
    Holds pt (φ.relabel f) a ↔ Holds pt φ (a ∘ f) :=
  Formula.realize_relabel

private theorem holds_inf (φ ψ : LRVpt.Formula A) (a : A → K) :
    Holds pt (φ ⊓ ψ) a ↔ Holds pt φ a ∧ Holds pt ψ a :=
  Formula.realize_inf

private theorem holds_iff (φ ψ : LRVpt.Formula A) (a : A → K) :
    Holds pt (φ.iff ψ) a ↔ (Holds pt φ a ↔ Holds pt ψ a) :=
  Formula.realize_iff

private theorem holds_imp (φ ψ : LRVpt.Formula A) (a : A → K) :
    Holds pt (φ.imp ψ) a ↔ (Holds pt φ a → Holds pt ψ a) :=
  Formula.realize_imp

private theorem holds_not (φ : LRVpt.Formula A) (a : A → K) :
    Holds pt (∼φ) a ↔ ¬ Holds pt φ a :=
  Formula.realize_not

private theorem holds_iInf [Finite I] (φ : I → LRVpt.Formula A) (a : A → K) :
    Holds pt (Formula.iInf φ) a ↔ ∀ i, Holds pt (φ i) a :=
  BoundedFormula.realize_iInf

private theorem holds_iSup [Finite I] (φ : I → LRVpt.Formula A) (a : A → K) :
    Holds pt (Formula.iSup φ) a ↔ ∃ i, Holds pt (φ i) a :=
  BoundedFormula.realize_iSup

private theorem holds_iAlls [Finite I] (φ : LRVpt.Formula (A ⊕ I)) (a : A → K) :
    Holds pt (Formula.iAlls I φ) a ↔ ∀ x, Holds pt φ (Sum.elim a x) :=
  Formula.realize_iAlls

private def tupleEq [Finite I] (f g : I → A) : LRVpt.Formula A :=
  Formula.iInf fun i => (Term.var (f i)).equal (Term.var (g i))

private theorem holds_tupleEq [Finite I] (f g : I → A) (a : A → K) :
    Holds pt (tupleEq f g) a ↔ a ∘ f = a ∘ g := by
  rw [tupleEq, holds_iInf, funext_iff]
  rfl

private def sortGuard {n m : ℕ} (f : Fin n ⊕ Fin m → A) : LRVpt.Formula A :=
  (Formula.iInf fun i : Fin n => PtTerm.isVF (Term.var (f (.inl i)))) ⊓
    (Formula.iInf fun j : Fin m =>
      Relations.formula₁ (Sum.inl Rel.memRV) (Term.var (f (.inr j))))

private theorem holds_sortGuard {n m : ℕ} (f : Fin n ⊕ Fin m → A) (a : A → K) :
    Holds pt (sortGuard f) a ↔ IsSorted (a ∘ f) := by
  simp only [sortGuard, holds_inf, holds_iInf]
  exact and_congr
    (forall_congr' fun _ => Formula.realize_rel₁ (L := LRVpt) (M := Pointed K pt))
    (forall_congr' fun _ => Formula.realize_rel₁ (L := LRVpt) (M := Pointed K pt))

private def nonzeroRV [Finite I] (f : I → A) : LRVpt.Formula A :=
  Formula.iInf fun j => ∼((Term.var (f j)).equal PtTerm.rvZero)

private theorem holds_nonzeroRV [Finite I] (f : I → A) (a : A → K) :
    Holds pt (nonzeroRV f) a ↔ ∀ j, a (f j) ≠ Structure.funMap (L := LRV) Fn.rvZero Fin.elim0 := by
  rw [nonzeroRV, holds_iInf]
  refine forall_congr' fun j => ?_
  rw [holds_not]
  change ¬ ((Term.var (f j)).equal PtTerm.rvZero).Realize (M := Pointed K pt) a ↔ _
  rw [Formula.realize_equal, Term.realize_var]
  have hz : (PtTerm.rvZero : LRVpt.Term A).realize (M := Pointed K pt) a =
      Structure.funMap (L := LRV) Fn.rvZero Fin.elim0 := by
    change Structure.funMap (L := LRV) Fn.rvZero _ = _
    congr 1
    exact Subsingleton.elim _ _
  rw [hz]

private def functional [Finite I] [Finite J] (φ : LRVpt.Formula (A ⊕ (I ⊕ J))) :
    LRVpt.Formula A :=
  let f : I ⊕ J → I ⊕ (J ⊕ J) := Sum.map id Sum.inl
  let g : I ⊕ J → I ⊕ (J ⊕ J) := Sum.map id Sum.inr
  Formula.iAlls (I ⊕ (J ⊕ J))
    ((φ.relabel (Sum.map id f) ⊓ φ.relabel (Sum.map id g)).imp
      (tupleEq (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr)))

private theorem holds_functional [Finite I] [Finite J] (φ : LRVpt.Formula (A ⊕ (I ⊕ J)))
    (a : A → K) :
    Holds pt (functional φ) a ↔ ∀ (x : I → K) (y y' : J → K),
      Holds pt φ (Sum.elim a (Sum.elim x y)) → Holds pt φ (Sum.elim a (Sum.elim x y')) → y = y' := by
  have hmap (w : I ⊕ (J ⊕ J) → K) (j : J → J ⊕ J) :
      w ∘ Sum.map id j = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr ∘ j) := by
    funext i
    cases i <;> rfl
  simp only [functional, holds_iAlls, holds_imp, holds_inf, holds_relabel, holds_tupleEq,
    Sum.elim_comp_map, Function.comp_id, hmap, ← Function.comp_assoc, Sum.elim_comp_inr]
  constructor
  · intro h x y y' hy hy'
    exact h (Sum.elim x (Sum.elim y y')) ⟨hy, hy'⟩
  · intro h w hw
    exact h (w ∘ Sum.inl) (w ∘ Sum.inr ∘ Sum.inl) (w ∘ Sum.inr ∘ Sum.inr) hw.1 hw.2

private def swapGraph (φ : LRVpt.Formula (A ⊕ (I ⊕ J))) : LRVpt.Formula (A ⊕ (J ⊕ I)) :=
  φ.relabel (Sum.map id Sum.swap)

private theorem holds_swapGraph (φ : LRVpt.Formula (A ⊕ (I ⊕ J))) (s : A → K)
    (x : I → K) (y : J → K) :
    Holds pt (swapGraph φ) (Sum.elim s (Sum.elim y x)) ↔
      Holds pt φ (Sum.elim s (Sum.elim x y)) := by
  rw [swapGraph, holds_relabel, Sum.elim_comp_map, Function.comp_id]
  have he : Sum.elim y x ∘ Sum.swap = Sum.elim x y := by
    funext i
    cases i <;> rfl
  rw [he]

end Syntax

private abbrev VFVars (k : ℕ) := Fin k ⊕ Fin 0
private abbrev RVVars (l : ℕ) := Fin 0 ⊕ Fin l

private theorem map_append {α β : Type} {n m : ℕ} (f : α → β) (v : Fin n → α) (w : Fin m → α) :
    Fin.append (f ∘ v) (f ∘ w) = f ∘ Fin.append v w := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, Function.comp_apply]
  · change Fin.append (f ∘ v) (f ∘ w) (Fin.natAdd n j) = f (Fin.append v w (Fin.natAdd n j))
    simp only [Fin.append_right, Function.comp_apply]

private def vfPair {A : Type} {k : ℕ} (φ : LRVpt.Formula (A ⊕ VFVars (k + k))) :
    LRVpt.Formula (A ⊕ (VFVars k ⊕ VFVars k)) :=
  φ.relabel <| Sum.map id <| Sum.elim
    (Fin.addCases (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl)) Fin.elim0

private theorem holds_vfPair {A K : Type} [LRV.Structure K] (pt : K) {k : ℕ}
    (φ : LRVpt.Formula (A ⊕ VFVars (k + k))) (s : A → K) (x y : VFVars k → K) :
    Holds pt (vfPair φ) (Sum.elim s (Sum.elim x y)) ↔
      Holds pt φ (Sum.elim s (Sum.elim (Fin.append (x ∘ Sum.inl) (y ∘ Sum.inl)) Fin.elim0)) := by
  rw [vfPair, holds_relabel]
  apply iff_of_eq
  apply congrArg (Holds pt _)
  funext a
  rcases a with a | (i | i)
  · rfl
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, Function.comp_def, -Fin.natAdd_eq_addNat]
  · exact i.elim0

private def graphPair {A : Type} {k l : ℕ}
    (θ : LRVpt.Formula (A ⊕ (Fin (k + k) ⊕ Fin (l + l)))) :
    LRVpt.Formula (A ⊕ ((Fin k ⊕ Fin l) ⊕ (Fin k ⊕ Fin l))) :=
  θ.relabel <| Sum.map id <| Sum.elim
    (Fin.addCases (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
    (Fin.addCases (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr))

private theorem holds_graphPair {A K : Type} [LRV.Structure K] (pt : K) {k l : ℕ}
    (θ : LRVpt.Formula (A ⊕ (Fin (k + k) ⊕ Fin (l + l)))) (s : A → K)
    (x y : Fin k ⊕ Fin l → K) :
    Holds pt (graphPair θ) (Sum.elim s (Sum.elim x y)) ↔
      Holds pt θ (Sum.elim s (Sum.elim
        (Fin.append (x ∘ Sum.inl) (y ∘ Sum.inl))
        (Fin.append (x ∘ Sum.inr) (y ∘ Sum.inr)))) := by
  rw [graphPair, holds_relabel]
  apply iff_of_eq
  apply congrArg (Holds pt _)
  funext a
  rcases a with a | (i | i)
  · rfl
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, Function.comp_def, -Fin.natAdd_eq_addNat]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, Function.comp_def, -Fin.natAdd_eq_addNat]

private def commutingGuard {A : Type} {k l : ℕ}
    (θ : LRVpt.Formula (A ⊕ (Fin (k + k) ⊕ Fin (l + l)))) : LRVpt.Formula A :=
  let G := graphPair θ
  Formula.iAlls ((Fin k ⊕ Fin l) ⊕ (Fin k ⊕ Fin l)) (G.imp
    (sortGuard (Sum.inr ∘ Sum.inl) ⊓ (sortGuard (Sum.inr ∘ Sum.inr) ⊓
      tupleEq (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl ∘ Sum.inr)))) ⊓
    (functional G ⊓ functional (swapGraph G))

private theorem holds_commutingGuard {A K : Type} [LRV.Structure K] (pt : K) {k l : ℕ}
    (θ : LRVpt.Formula (A ⊕ (Fin (k + k) ⊕ Fin (l + l)))) (s : A → K) :
    Holds pt (commutingGuard θ) s ↔ IsCommutingBij pt s θ := by
  simp only [commutingGuard, holds_inf, holds_iAlls, holds_imp, holds_sortGuard, holds_tupleEq,
    holds_functional, holds_swapGraph, holds_graphPair]
  constructor
  · rintro ⟨hs, hf, hi⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x z y z' h
      obtain ⟨⟨hx, hz⟩, ⟨hy, _⟩, he⟩ := hs (Sum.elim (Sum.elim x z) (Sum.elim y z'))
        ((holds_graphPair pt θ s _ _).mpr h)
      exact ⟨hx, hy, hz, he⟩
    · intro x z y z' y' z'' h h'
      have he := hf (Sum.elim x z) (Sum.elim y z') (Sum.elim y' z'') h h'
      exact ⟨congrArg (· ∘ Sum.inl) he, congrArg (· ∘ Sum.inr) he⟩
    · intro x z x' z'' y z' h h'
      have he := hi (Sum.elim y z') (Sum.elim x z) (Sum.elim x' z'') h h'
      exact ⟨congrArg (· ∘ Sum.inl) he, congrArg (· ∘ Sum.inr) he⟩
  · rintro ⟨hs, hf, hi⟩
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      let u := w ∘ Sum.inl
      let v := w ∘ Sum.inr
      have hw' : Holds pt (graphPair θ) (Sum.elim s (Sum.elim u v)) := by
        simpa only [u, v, Sum.elim_comp_inl_inr] using hw
      obtain ⟨hx, hy, hz, he⟩ := hs _ _ _ _ ((holds_graphPair pt θ s u v).mp hw')
      exact ⟨⟨hx, hz⟩, ⟨hy, fun j => (congrFun he j).symm ▸ hz j⟩, he⟩
    · intro u v v' h h'
      obtain ⟨he, hz⟩ := hf _ _ _ _ _ _ h h'
      exact funext (Sum.rec (congrFun he) (congrFun hz))
    · intro v u u' h h'
      obtain ⟨he, hz⟩ := hi _ _ _ _ _ _ h h'
      exact funext (Sum.rec (congrFun he) (congrFun hz))

private theorem guardedGraph {A K : Type} [LRV.Structure K] {pt : K}
    (hK : ModelsTheory pt ACVFpt) {k l : ℕ}
    (φ : LRVpt.Formula (A ⊕ (Fin (k + k) ⊕ Fin (l + l)))) (s : A → K)
    (hφ : IsCommutingBij pt s φ) :
    ∃ θ : LRVpt.Formula (A ⊕ (Fin (k + k) ⊕ Fin (l + l))), θ.IsQF ∧
      (∀ (M : Type) [LRV.Structure M] (π : M), ModelsTheory π ACVFpt →
        ∀ a, IsCommutingBij π a θ) ∧
      ∀ w, Holds pt θ (Sum.elim s w) ↔ Holds pt φ (Sum.elim s w) := by
  obtain ⟨ψ, hψ, heψ⟩ := pointedQE φ
  have hψs : IsCommutingBij pt s ψ := by
    obtain ⟨hs, hf, hi⟩ := hφ
    refine ⟨fun _ _ _ _ h => hs _ _ _ _ ((heψ K pt hK _).mp h), ?_, ?_⟩
    · intro x z y z' y' z'' h h'
      exact hf x z y z' y' z'' ((heψ K pt hK _).mp h) ((heψ K pt hK _).mp h')
    · intro x z x' z'' y z' h h'
      exact hi x z x' z'' y z' ((heψ K pt hK _).mp h) ((heψ K pt hK _).mp h')
  obtain ⟨β, hβ, heβ⟩ := pointedQE (commutingGuard ψ)
  refine ⟨ψ ⊓ β.relabel Sum.inl, hψ.inf (isQF_relabel hβ _), ?_, ?_⟩
  · intro M _ π hM a
    have hread (w) : Holds π (ψ ⊓ β.relabel Sum.inl) (Sum.elim a w) ↔
        Holds π ψ (Sum.elim a w) ∧ Holds π β a := by
      simp only [holds_inf, holds_relabel, Sum.elim_comp_inl]
    refine ⟨?_, ?_, ?_⟩
    · intro x z y z' h
      obtain ⟨hg, hb⟩ := (hread _).mp h
      exact ((holds_commutingGuard π ψ a).mp ((heβ M π hM a).mp hb)).1 x z y z' hg
    · intro x z y z' y' z'' h h'
      obtain ⟨hg, hb⟩ := (hread _).mp h
      exact ((holds_commutingGuard π ψ a).mp ((heβ M π hM a).mp hb)).2.1
        x z y z' y' z'' hg ((hread _).mp h').1
    · intro x z x' z'' y z' h h'
      obtain ⟨hg, hb⟩ := (hread _).mp h
      exact ((holds_commutingGuard π ψ a).mp ((heβ M π hM a).mp hb)).2.2
        x z x' z'' y z' hg ((hread _).mp h').1
  · intro w
    have hb := (heβ K pt hK s).mpr ((holds_commutingGuard pt ψ s).mpr hψs)
    simp only [holds_inf, holds_relabel, Sum.elim_comp_inl, hb, and_true]
    exact heψ K pt hK _


/-- The formula asserting that the relation is a bijection between the sorted fibres. -/
private def bijGuard {A : Type} {k : ℕ}
    (X Y : LRVpt.Formula (A ⊕ VFVars k)) (F : LRVpt.Formula (A ⊕ VFVars (k + k))) :
    LRVpt.Formula A :=
  let G := vfPair F
  let left : A ⊕ (VFVars k ⊕ VFVars k) → (A ⊕ VFVars k) ⊕ VFVars k :=
    Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)
  let right : A ⊕ VFVars k → (A ⊕ VFVars k) ⊕ VFVars k :=
    Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  allT (X.imp (exUniqueT (G.relabel left))) ⊓
    (allT (Y.imp (exUniqueT ((swapGraph G).relabel left))) ⊓
    allT (allT ((G.relabel left).imp (X.relabel Sum.inl ⊓ Y.relabel right))))

private abbrev SortedVF (K : Type) [LRV.Structure K] (k : ℕ) :=
  {x : VFVars k → K // IsSorted x}

private theorem holds_bijGuard {A K : Type} [LRV.Structure K] (pt : K) {k : ℕ}
    (X Y : LRVpt.Formula (A ⊕ VFVars k)) (F : LRVpt.Formula (A ⊕ VFVars (k + k))) (s : A → K) :
    let G := fun x y : SortedVF K k => Holds pt (vfPair F) (Sum.elim s (Sum.elim x.val y.val))
    let X' := fun x : SortedVF K k => Holds pt X (Sum.elim s x.val)
    let Y' := fun y : SortedVF K k => Holds pt Y (Sum.elim s y.val)
    Holds pt (bijGuard X Y F) s ↔
      (∀ x, X' x → ∃! y, G x y) ∧ (∀ y, Y' y → ∃! x, G x y) ∧
      ∀ x y, G x y → X' x ∧ Y' y := by
  simp only [bijGuard, holds_inf, holds_allT, holds_imp, holds_exUniqueT, holds_relabel,
    Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr, holds_swapGraph]
  constructor
  · rintro ⟨hx, hy, hg⟩
    exact ⟨fun x => hx x.val x.property, fun y => hy y.val y.property,
      fun x y => hg x.val x.property y.val y.property⟩
  · rintro ⟨hx, hy, hg⟩
    exact ⟨fun x hs => hx ⟨x, hs⟩, fun y hs => hy ⟨y, hs⟩,
      fun x hx y hy => hg ⟨x, hx⟩ ⟨y, hy⟩⟩

private theorem bijOn_of_graph {X Y : Type} [Nonempty Y] (A : Set X) (B : Set Y)
    (G : X → Y → Prop)
    (hx : ∀ x ∈ A, ∃! y, G x y) (hy : ∀ y ∈ B, ∃! x, G x y)
    (hg : ∀ x y, G x y → x ∈ A ∧ y ∈ B) :
    ∃ F : X → Y, Set.BijOn F A B ∧ ∀ x y, G x y ↔ x ∈ A ∧ y = F x := by
  classical
  let F (x : X) : Y := if h : x ∈ A then (hx x h).choose else Classical.choice inferInstance
  have hF (x : X) (h : x ∈ A) : G x (F x) := by
    simp only [F, dite_eq_left h]
    exact (hx x h).choose_spec.1
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x h
    exact (hg x (F x) (hF x h)).2
  · intro x hx' x' hx'' he
    have h1 := hF x hx'
    have h2 : G x' (F x) := he ▸ hF x' hx''
    obtain ⟨w, _, hu⟩ := hy (F x) (hg _ _ h1).2
    exact (hu x h1).trans (hu x' h2).symm
  · intro y h
    obtain ⟨x, hxy, _⟩ := hy y h
    have hax := (hg x y hxy).1
    refine ⟨x, hax, ?_⟩
    exact (hx x hax).unique (hF x hax) hxy
  · intro x y
    constructor
    · intro h
      have hax := (hg x y h).1
      exact ⟨hax, by simpa only [F, dite_eq_left hax] using (hx x hax).choose_spec.2 y h⟩
    · rintro ⟨h, rfl⟩
      exact hF x h

private structure Candidate (A : Type) (k : ℕ) where
  count : ℕ
  length : Fin count → ℕ
  piece : Fin count → LRVpt.Formula (A ⊕ VFVars k)
  label : (i : Fin count) → LRVpt.Formula (A ⊕ (Fin k ⊕ Fin (length i)))
  graph : (i : Fin count) →
    LRVpt.Formula (A ⊕ (Fin (k + k) ⊕ Fin (length i + length i)))
  isQF : ∀ i, (graph i).IsQF
  commuting : ∀ (K : Type) [LRV.Structure K] (pt : K), ModelsTheory pt ACVFpt →
    ∀ s, ∀ i, IsCommutingBij pt s (graph i)

private def partitionFormula {A : Type} {k r : ℕ}
    (X : LRVpt.Formula (A ⊕ VFVars k)) (P : Fin r → LRVpt.Formula (A ⊕ VFVars k)) :
    LRVpt.Formula A :=
  allT ((X.iff (Formula.iSup P)) ⊓
    Formula.iInf fun i : Fin r => Formula.iInf fun j : {j : Fin r // j ≠ i} => ∼(P i ⊓ P j.val))

private theorem holds_partitionFormula {A K : Type} [LRV.Structure K] (pt : K) {k r : ℕ}
    (X : LRVpt.Formula (A ⊕ VFVars k)) (P : Fin r → LRVpt.Formula (A ⊕ VFVars k))
    (s : A → K) :
    Holds pt (partitionFormula X P) s ↔
      (∀ x : SortedVF K k, ∀ i, Holds pt (P i) (Sum.elim s x.val) → Holds pt X (Sum.elim s x.val)) ∧
      (∀ x : SortedVF K k, Holds pt X (Sum.elim s x.val) →
        ∃! i, Holds pt (P i) (Sum.elim s x.val)) := by
  classical
  simp only [partitionFormula, holds_allT, holds_inf, holds_iff, holds_iSup, holds_iInf, holds_not]
  constructor
  · intro h
    refine ⟨fun x i hi => (h x.val x.property).1.mpr ⟨i, hi⟩, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := (h x.val x.property).1.mp hx
    exact ⟨i, hi, fun j hj => by
      by_contra hji
      exact (h x.val x.property).2 i ⟨j, hji⟩ ⟨hi, hj⟩⟩
  · rintro ⟨hsub, hpart⟩ x hs
    refine ⟨⟨fun hx => (hpart ⟨x, hs⟩ hx).exists, ?_⟩, ?_⟩
    · rintro ⟨i, hi⟩
      exact hsub ⟨x, hs⟩ i hi
    · rintro i ⟨j, hji⟩ ⟨hi, hj⟩
      obtain ⟨t, _, ht⟩ := hpart ⟨x, hs⟩ (hsub ⟨x, hs⟩ i hi)
      exact hji ((ht j hj).trans (ht i hi).symm)

private def labelSplit {A : Type} {k l : ℕ} (E : LRVpt.Formula (A ⊕ (Fin k ⊕ Fin l))) :
    LRVpt.Formula ((A ⊕ VFVars k) ⊕ RVVars l) :=
  E.relabel fun
    | .inl a => .inl (.inl a)
    | .inr (.inl x) => .inl (.inr (.inl x))
    | .inr (.inr z) => .inr (.inr z)

private theorem holds_labelSplit {A K : Type} [LRV.Structure K] (pt : K) {k l : ℕ}
    (E : LRVpt.Formula (A ⊕ (Fin k ⊕ Fin l))) (s : A → K)
    (x : VFVars k → K) (z : RVVars l → K) :
    Holds pt (labelSplit E) (Sum.elim (Sum.elim s x) z) ↔
      Holds pt E (Sum.elim s (Sum.elim (x ∘ Sum.inl) (z ∘ Sum.inr))) := by
  rw [labelSplit, holds_relabel]
  apply iff_of_eq
  apply congrArg (Holds pt E)
  funext i
  rcases i with i | (i | i) <;> rfl

private def agreement {A : Type} {k l : ℕ} (F : LRVpt.Formula (A ⊕ VFVars (k + k)))
    (P : LRVpt.Formula (A ⊕ VFVars k)) (E : LRVpt.Formula (A ⊕ (Fin k ⊕ Fin l)))
    (H : LRVpt.Formula (A ⊕ (Fin (k + k) ⊕ Fin (l + l)))) : LRVpt.Formula A :=
  let a : A → (((A ⊕ VFVars k) ⊕ RVVars l) ⊕ VFVars k) := Sum.inl ∘ Sum.inl ∘ Sum.inl
  let x : VFVars k → _ := Sum.inl ∘ Sum.inl ∘ Sum.inr
  let y : VFVars k → _ := Sum.inr
  let z : RVVars l → _ := Sum.inl ∘ Sum.inr
  let g : Fin (k + k) → _ := Fin.addCases (x ∘ Sum.inl) (y ∘ Sum.inl)
  let w : Fin l → _ := z ∘ Sum.inr
  allT (allT (allT
    ((P.relabel (Sum.elim a x) ⊓ ((labelSplit E).relabel Sum.inl ⊓
      (vfPair F).relabel (Sum.elim a (Sum.elim x y)))).imp
      (nonzeroRV w ⊓ H.relabel (Sum.elim a (Sum.elim g (Fin.addCases w w)))))))

private theorem holds_agreement {A K : Type} [LRV.Structure K] (pt : K) {k l : ℕ}
    (F : LRVpt.Formula (A ⊕ VFVars (k + k))) (P : LRVpt.Formula (A ⊕ VFVars k))
    (E : LRVpt.Formula (A ⊕ (Fin k ⊕ Fin l)))
    (H : LRVpt.Formula (A ⊕ (Fin (k + k) ⊕ Fin (l + l)))) (s : A → K) :
    Holds pt (agreement F P E H) s ↔
      ∀ (x : VFVars k → K), IsSorted x → ∀ (z : RVVars l → K), IsSorted z →
      ∀ (y : VFVars k → K), IsSorted y →
      Holds pt P (Sum.elim s x) →
      Holds pt (labelSplit E) (Sum.elim (Sum.elim s x) z) →
      Holds pt (vfPair F) (Sum.elim s (Sum.elim x y)) →
      (∀ j, z (Sum.inr j) ≠ Structure.funMap (L := LRV) Fn.rvZero Fin.elim0) ∧
        Holds pt H (Sum.elim s (Sum.elim
          (Fin.append (x ∘ Sum.inl) (y ∘ Sum.inl))
          (Fin.append (z ∘ Sum.inr) (z ∘ Sum.inr)))) := by
  simp only [agreement, holds_allT, holds_inf, holds_imp, holds_relabel, holds_nonzeroRV]
  refine forall_congr' fun x => imp_congr_right fun _ =>
    forall_congr' fun z => imp_congr_right fun _ =>
    forall_congr' fun y => imp_congr_right fun _ => ?_
  have he : Sum.elim (Sum.elim (Sum.elim s x) z) y ∘
      Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl)
        (Sum.elim (Fin.addCases (Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
          (Fin.addCases (Sum.inl ∘ Sum.inr ∘ Sum.inr) (Sum.inl ∘ Sum.inr ∘ Sum.inr))) =
      Sum.elim s (Sum.elim (Fin.append (x ∘ Sum.inl) (y ∘ Sum.inl))
        (Fin.append (z ∘ Sum.inr) (z ∘ Sum.inr))) := by
    funext i
    rcases i with i | (i | i)
    · rfl
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, Function.comp_def, -Fin.natAdd_eq_addNat]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, Function.comp_def, -Fin.natAdd_eq_addNat]
  erw [he]
  simp only [Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact ⟨fun h hp hz hf => h ⟨hp, hz, hf⟩, fun h ⟨hp, hz, hf⟩ => h hp hz hf⟩

private def certificate {A : Type} {k : ℕ}
    (X : LRVpt.Formula (A ⊕ VFVars k)) (F : LRVpt.Formula (A ⊕ VFVars (k + k)))
    (T : Candidate A k) : LRVpt.Formula A :=
  partitionFormula X T.piece ⊓ Formula.iInf fun i =>
    allT ((T.piece i).imp (exUniqueT (labelSplit (T.label i)))) ⊓
      agreement F (T.piece i) (T.label i) (T.graph i)


/-! ## Applying Proposition 3.5 in a henselian realization -/

private theorem sorted_substructure {K : Type} [LRV.Structure K] (M : LRV.Substructure K)
    {n m : ℕ} (x : Fin n ⊕ Fin m → M) : IsSorted (Subtype.val ∘ x) ↔ IsSorted x := by
  have h (r : Rel 1) (a : M) :
      Structure.RelMap (L := LRV) r ![(a : K)] ↔ Structure.RelMap (L := LRV) r ![a] := by
    have he : M.subtype ∘ ![a] = ![(a : K)] := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    rw [← he]
    exact M.subtype.map_rel r ![a]
  exact and_congr (forall_congr' fun _ => h Rel.memVF _) (forall_congr' fun _ => h Rel.memRV _)

private def vfTuple {K : Type} {k : ℕ} (x : Fin k → K) : VFVars k → K := Sum.elim x Fin.elim0

private theorem vfTuple_eta {K : Type} {k : ℕ} (x : VFVars k → K) :
    vfTuple (x ∘ Sum.inl) = x := by
  funext i
  rcases i with i | i
  · rfl
  · exact i.elim0

private def unpairGraph {A : Type} {k l : ℕ}
    (φ : LRVpt.Formula (A ⊕ ((VFVars k ⊕ Fin l) ⊕ (VFVars k ⊕ Fin l)))) :
    LRVpt.Formula (A ⊕ (Fin (k + k) ⊕ Fin (l + l))) :=
  let vf : VFVars k → Fin (k + k) ⊕ Fin (l + l) := Sum.elim (Sum.inl ∘ Fin.castAdd k) Fin.elim0
  let vf' : VFVars k → Fin (k + k) ⊕ Fin (l + l) := Sum.elim (Sum.inl ∘ Fin.natAdd k) Fin.elim0
  φ.relabel (Sum.map id (Sum.elim (Sum.elim vf (Sum.inr ∘ Fin.castAdd l))
    (Sum.elim vf' (Sum.inr ∘ Fin.natAdd l))))

private theorem holds_unpairGraph {A K : Type} [LRV.Structure K] (pt : K) {k l : ℕ}
    (φ : LRVpt.Formula (A ⊕ ((VFVars k ⊕ Fin l) ⊕ (VFVars k ⊕ Fin l)))) (s : A → K)
    (x y : Fin k → K) (z z' : Fin l → K) :
    Holds pt (unpairGraph φ) (Sum.elim s (Sum.elim (Fin.append x y) (Fin.append z z'))) ↔
      Holds pt φ (Sum.elim s (Sum.elim (Sum.elim (vfTuple x) z) (Sum.elim (vfTuple y) z'))) := by
  rw [unpairGraph, holds_relabel]
  apply iff_of_eq
  apply congrArg (Holds pt _)
  funext i
  rcases i with i | ((i | i) | i) | ((i | i) | i)
  · rfl
  · exact Fin.append_left _ _ _
  · exact i.elim0
  · exact Fin.append_left _ _ _
  · exact Fin.append_right _ _ _
  · exact i.elim0
  · exact Fin.append_right _ _ _

private theorem commuting_of_set {A K : Type} [LRV.Structure K] (pt : K) {k l : ℕ}
    (φ : LRVpt.Formula (A ⊕ ((VFVars k ⊕ Fin l) ⊕ (VFVars k ⊕ Fin l)))) (s : A → K)
    (G : Set (((VFVars k ⊕ Fin l) ⊕ (VFVars k ⊕ Fin l)) → K))
    (hG : IsCommutingBijGraph G)
    (hφ : ∀ w, Holds pt φ (Sum.elim s w) ↔ w ∈ G) :
    IsCommutingBij pt s (unpairGraph φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x z y z' h
    obtain ⟨hx, hz, hy, he⟩ := hG.1 _ ((hφ _).mp ((holds_unpairGraph pt φ s x y z z').mp h))
    exact ⟨hx.1, hy.1, hz, funext he⟩
  · intro x z y z' y' z'' h h'
    have he := hG.2.1 _ _ _
      ((hφ _).mp ((holds_unpairGraph pt φ s x y z z').mp h))
      ((hφ _).mp ((holds_unpairGraph pt φ s x y' z z'').mp h'))
    exact ⟨congrArg (· ∘ Sum.inl ∘ Sum.inl) he, congrArg (· ∘ Sum.inr) he⟩
  · intro x z x' z'' y z' h h'
    have he := hG.2.2 _ _ _
      ((hφ _).mp ((holds_unpairGraph pt φ s x y z z').mp h))
      ((hφ _).mp ((holds_unpairGraph pt φ s x' y z'' z').mp h'))
    exact ⟨congrArg (· ∘ Sum.inl ∘ Sum.inl) he, congrArg (· ∘ Sum.inr) he⟩

private theorem realization_candidate (h : Prop35) (R : HenRealization)
    {A : Type} {k : ℕ} (X Y : LRVpt.Formula (A ⊕ VFVars k))
    (F : LRVpt.Formula (A ⊕ VFVars (k + k))) (s : A → R.base)
    (hF : Holds R.basePt (bijGuard X Y F) s) :
    ∃ T : Candidate A k, Holds R.basePt (certificate X F T) s := by
  classical
  let a := Subtype.val ∘ s
  let S := Substructure.closure LRV (Set.range (generators R.ϖ a))
  let D : Set R.base := Subtype.val ⁻¹' (S : Set R.M)
  let j : R.base →[LRV] R.M := R.S.base.subtype.toHom
  have hrange : Set.range (generators R.ϖ a) =
      j '' Set.range (generators R.basePt s) := by
    rw [← Set.range_comp]
    congr 1
    exact funext fun i => by cases i <;> rfl
  have hSD : Set.range (generators R.basePt s) ⊆ D := by
    rintro _ ⟨i, rfl⟩
    exact Substructure.subset_closure ⟨i, by cases i <;> rfl⟩
  have hS : S ≤ R.S.base := Substructure.closure_le.mpr (by
    rintro _ ⟨i, rfl⟩
    cases i with | inl _ => exact R.mem | inr i => exact (s i).property)
  have hD : D ⊆ Substructure.closure LRV (Set.range (generators R.basePt s)) := by
    intro x hx
    change (x : R.M) ∈ S at hx
    have hmap : S = (Substructure.closure LRV (Set.range (generators R.basePt s))).map j :=
      (congrArg (Substructure.closure LRV) hrange).trans (Substructure.closure_image j)
    rw [hmap] at hx
    obtain ⟨y, hy, he⟩ := Substructure.mem_map.mp hx
    have : y = x := Subtype.ext he
    exact this ▸ hy
  let pt := R.basePt
  let XF := sortGuard (A := A ⊕ VFVars k) Sum.inr ⊓ X
  let YF := sortGuard (A := A ⊕ VFVars k) Sum.inr ⊓ Y
  let U := fun x : VFVars k → R.base => Holds pt XF (Sum.elim s x)
  let V := fun y : VFVars k → R.base => Holds pt YF (Sum.elim s y)
  have hU (x) : U x ↔ IsSorted x ∧ Holds pt X (Sum.elim s x) := by
    simp only [U, XF, holds_inf, holds_sortGuard, Sum.elim_comp_inr]
  have hV (y) : V y ↔ IsSorted y ∧ Holds pt Y (Sum.elim s y) := by
    simp only [V, YF, holds_inf, holds_sortGuard, Sum.elim_comp_inr]
  let GF := sortGuard (A := A ⊕ (VFVars k ⊕ VFVars k)) (Sum.inr ∘ Sum.inl) ⊓
    (sortGuard (Sum.inr ∘ Sum.inr) ⊓ vfPair F)
  let G := fun x y : VFVars k → R.base => Holds pt GF (Sum.elim s (Sum.elim x y))
  have hG (x y) : G x y ↔ IsSorted x ∧ IsSorted y ∧
      Holds pt (vfPair F) (Sum.elim s (Sum.elim x y)) := by
    simp only [G, GF, holds_inf, holds_sortGuard, ← Function.comp_assoc, Sum.elim_comp_inr,
      Sum.elim_comp_inl]
  obtain ⟨hx, hy, hg⟩ := (holds_bijGuard pt X Y F s).mp hF
  let _ : Nonempty (VFVars k → R.base) := ⟨fun _ => pt⟩
  obtain ⟨f, hf, hrel⟩ := bijOn_of_graph (Set.ofPred U) (Set.ofPred V) G (by
    intro x h
    obtain ⟨hs, hu⟩ := (hU x).mp h
    obtain ⟨y, hxy, hy⟩ := hx ⟨x, hs⟩ hu
    exact ⟨y.val, (hG x y.val).mpr ⟨hs, y.property, hxy⟩, fun z hz => by
      obtain ⟨_, hz', hgz⟩ := (hG x z).mp hz
      exact congrArg Subtype.val (hy ⟨z, hz'⟩ hgz)⟩) (by
    intro y h
    obtain ⟨hs, hu⟩ := (hV y).mp h
    obtain ⟨x, hxy, hx⟩ := hy ⟨y, hs⟩ hu
    exact ⟨x.val, (hG x.val y).mpr ⟨x.property, hs, hxy⟩, fun z hz => by
      obtain ⟨hz', _, hgz⟩ := (hG z y).mp hz
      exact congrArg Subtype.val (hx ⟨z, hz'⟩ hgz)⟩) (by
    intro x y h
    obtain ⟨hx, hy, hxy⟩ := (hG x y).mp h
    obtain ⟨hxu, hyv⟩ := hg ⟨x, hx⟩ ⟨y, hy⟩ hxy
    exact ⟨(hU x).mpr ⟨hx, hxu⟩, (hV y).mpr ⟨hy, hyv⟩⟩)
  have hfdef : D.Definable (Expanded Language.empty)
        {w : VFVars k ⊕ VFVars k → R.base | w ∘ Sum.inl ∈ Set.ofPred U ∧ w ∘ Sum.inr = f (w ∘ Sum.inl)} := by
    have heq : {w : VFVars k ⊕ VFVars k → R.base |
        w ∘ Sum.inl ∈ Set.ofPred U ∧ w ∘ Sum.inr = f (w ∘ Sum.inl)} =
        {w | Holds pt GF (Sum.elim s w)} := by
      ext w
      exact (hrel (w ∘ Sum.inl) (w ∘ Sum.inr)).symm.trans (by
        simp only [G, Sum.elim_comp_inl_inr]
        rfl)
    rw [heq]
    exact definable_at pt s hSD GF
  obtain ⟨r, P, l, e, H, hsub, hpart, hp, hunit, he, hH, hcomm, happ⟩ :=
    h R.hc R.S.model00 R.S.base R.hens Language.empty (models_emptyExtra R.base) S hS
      (Set.ofPred U) (Set.ofPred V) (fun x hx => ((hU x).mp hx).1) (fun y hy => ((hV y).mp hy).1)
      (definable_at pt s hSD XF) (definable_at pt s hSD YF) f hf hfdef
  choose ξ hξ using fun i => formula_of_generated pt s hD (definable_emptyReduct (hp i))
  choose η hη using fun i => formula_of_generated pt s hD (definable_emptyReduct (he i))
  choose ψ hψ using fun i => formula_of_generated R.ϖ a (fun _ hx => hx) (hH i)
  let E (i : Fin r) : LRVpt.Formula (A ⊕ (Fin k ⊕ Fin (l i))) :=
    (η i).relabel (Sum.map id (Sum.map (Sum.elim id Fin.elim0) id))
  have hE (i : Fin r) (x : VFVars k → R.base) (z : RVVars (l i) → R.base) :
      Holds pt (labelSplit (E i)) (Sum.elim (Sum.elim s x) z) ↔
        x ∈ P i ∧ z ∘ Sum.inr = e i x := by
    rw [holds_labelSplit]
    unfold E
    simp only [holds_relabel, Sum.elim_comp_map, Function.comp_id]
    have hx : (x ∘ Sum.inl) ∘ Sum.elim id Fin.elim0 = x := by
      funext a
      rcases a with a | a
      · rfl
      · exact a.elim0
    rw [hx, hη]
    rfl
  choose θ hθq hθc hθ using fun i =>
    guardedGraph R.models_ACVFpt (unpairGraph (ψ i)) a
      (commuting_of_set R.ϖ (ψ i) a (H i) (hcomm i) (hψ i))
  let T : Candidate A k := ⟨r, l, ξ, E, θ, hθq, fun K _ π hK w i => hθc i K π hK w⟩
  refine ⟨T, ?_⟩
  apply (holds_inf _ _ _ _).mpr
  refine ⟨(holds_partitionFormula pt X ξ s).mpr ⟨?_, ?_⟩, ?_⟩
  · intro x i hx
    exact ((hU x.val).mp (hsub i ((hξ i x.val).mp hx))).2
  · intro x hx
    exact existsUnique_congr (fun i => (hξ i x.val).symm) |>.mp
      (hpart x.val ((hU x.val).mpr ⟨x.property, hx⟩))
  · apply (holds_iInf _ _ _).mpr
    intro i
    apply (holds_inf _ _ _ _).mpr
    constructor
    · apply (holds_allT _ _ _).mpr
      intro x _
      apply (holds_imp _ _ _ _).mpr
      intro hpx
      have hp' := (hξ i x).mp hpx
      let z : RVVars (l i) → R.base := Sum.elim Fin.elim0 (e i x)
      have hz : IsSorted z :=
        ⟨fun j => j.elim0, ((sorted_substructure R.S.base z).mp
          ⟨fun j => j.elim0, fun j => (hunit i x hp' j).1⟩).2⟩
      exact (holds_exUniqueT _ _ _).mpr
        ⟨⟨z, hz⟩, (hE i x z).mpr ⟨hp', rfl⟩, fun z' h => Subtype.ext
          (funext (Sum.rec (fun j => j.elim0) (congrFun ((hE i x z'.val).mp h).2)))⟩
    · apply (holds_agreement pt F (ξ i) (E i) (θ i) s).mpr
      intro x hxs z _ y hys hpx hex hxy
      obtain ⟨hp', heq⟩ := (hE i x z).mp hex
      have hyf := ((hrel x y).mp ((hG x y).mpr ⟨hxs, hys, hxy⟩)).2
      subst y
      refine ⟨?_, ?_⟩
      · intro j hj
        apply (hunit i x hp' j).2
        have hzj : z (.inr j) = e i x j := congrFun heq j
        rw [← hzj, hj]
        have hmap := R.S.base.subtype.map_fun Fn.rvZero Fin.elim0
        rw [show R.S.base.subtype ∘ (Fin.elim0 : Fin 0 → R.base) =
          (Fin.elim0 : Fin 0 → R.M) from Subsingleton.elim _ _] at hmap
        exact hmap
      · apply (holds_substructure_iff_of_isQF R.S.base R.mem (hθq i) _).mpr
        simp only [Sum.comp_elim, ← map_append]
        apply (hθ i _).mpr
        apply (holds_unpairGraph R.ϖ (ψ i) a _ _ _ _).mpr
        have hx : vfTuple (Subtype.val ∘ (x ∘ Sum.inl)) = Subtype.val ∘ x :=
          vfTuple_eta (Subtype.val ∘ x)
        have hy : vfTuple (Subtype.val ∘ (f x ∘ Sum.inl)) = Subtype.val ∘ f x :=
          vfTuple_eta (Subtype.val ∘ f x)
        rw [hx, hy, heq]
        exact (hψ i _).mpr (happ i x hp')

/-! ## Transfer and selection over the local fields -/

/-- A quantifier-free commuting graph remains commuting when restricted to a substructure. -/
private theorem commutingBij_substructure {A M : Type} [LRV.Structure M]
    (S : LRV.Substructure M) {pt : M} (hpt : pt ∈ S) {k l : ℕ}
    {θ : LRVpt.Formula (A ⊕ (Fin (k + k) ⊕ Fin (l + l)))} (hθ : θ.IsQF)
    (s : A → S) (h : IsCommutingBij pt (Subtype.val ∘ s) θ) :
    IsCommutingBij (⟨pt, hpt⟩ : S) s θ := by
  have liftGraph (x y : Fin k → S) (z z' : Fin l → S)
      (hg : Holds (⟨pt, hpt⟩ : S) θ (Sum.elim s (Sum.elim (Fin.append x y) (Fin.append z z')))) :
      Holds pt θ (Sum.elim (Subtype.val ∘ s) (Sum.elim
        (Fin.append (Subtype.val ∘ x) (Subtype.val ∘ y))
        (Fin.append (Subtype.val ∘ z) (Subtype.val ∘ z')))) := by
    simpa only [Sum.comp_elim, map_append] using
      (holds_substructure_iff_of_isQF S hpt hθ _).mp hg
  have reflectEq {n : ℕ} {u v : Fin n → S} (he : Subtype.val ∘ u = Subtype.val ∘ v) : u = v :=
    funext fun i => Subtype.ext (congrFun he i)
  obtain ⟨hs, hf, hi⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x z y z' hg
    obtain ⟨hx, hy, hz, he⟩ := hs _ _ _ _ (liftGraph x y z z' hg)
    obtain ⟨hx', hz'⟩ := (sorted_substructure S (Sum.elim x z)).mp ⟨hx, hz⟩
    have hy' := ((sorted_substructure S (Sum.elim y z)).mp ⟨hy, hz⟩).1
    exact ⟨hx', hy', hz', reflectEq he⟩
  · intro x z y z' y' z'' hg hg'
    obtain ⟨hy, hz⟩ := hf _ _ _ _ _ _ (liftGraph x y z z' hg) (liftGraph x y' z z'' hg')
    exact ⟨reflectEq hy, reflectEq hz⟩
  · intro x z x' z'' y z' hg hg'
    obtain ⟨hx, hz⟩ := hi _ _ _ _ _ _ (liftGraph x y z z' hg) (liftGraph x' y z'' z' hg')
    exact ⟨reflectEq hx, reflectEq hz⟩

private theorem commuting_eventually {p q k : ℕ} {I : Type} [Finite I] {l : I → ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q))
    (θ : (i : I) → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l i + l i))))
    (hQF : ∀ i, (θ i).IsQF)
    (h : ∀ (K : Type) [LRV.Structure K] (pt : K), ModelsTheory pt ACVFpt →
      ∀ s i, IsCommutingBij pt s (θ i)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c → ∀ i, IsCommutingBij L.pt (L.assign b c) (θ i) := by
  apply certified_eventually_of_realizations
    (fun L b c => ∀ i, IsCommutingBij L.pt (L.assign b c) (θ i)) B
  intro R s _ _
  refine ⟨Formula.iInf fun i => commutingGuard (θ i), ?_, ?_⟩
  · intro L b c hcert i
    exact (holds_commutingGuard L.pt (θ i) _).mp ((holds_iInf L.pt _ _).mp hcert i)
  · apply (holds_iInf R.basePt _ s).mpr
    intro i
    exact (holds_commutingGuard R.basePt (θ i) s).mpr
      (commutingBij_substructure R.S.base R.mem (hQF i) s
        (h R.M R.ϖ R.models_ACVFpt (Subtype.val ∘ s) i))

private def localVF (L : PointedLocalField) {k : ℕ} (x : Fin k → L.carrier) : SortedVF L.K k :=
  ⟨L.assign x Fin.elim0, (Section4.PointedLocalField.isSorted_iff L _).mpr ⟨x, Fin.elim0, rfl⟩⟩

private theorem localVF_surjective (L : PointedLocalField) {k : ℕ} :
    Function.Surjective (localVF L (k := k)) := by
  intro x
  obtain ⟨v, z, he⟩ := (Section4.PointedLocalField.isSorted_iff L _).mp x.property
  have hz : z = Fin.elim0 := Subsingleton.elim _ _
  exact ⟨v, Subtype.ext (he.trans (congrArg (L.assign v) hz)).symm⟩

private theorem local_vfPair {p q k : ℕ} (L : PointedLocalField)
    (F : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ VFVars (k + k)))
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (x y : Fin k → L.carrier) :
    Holds L.pt (vfPair F) (Sum.elim (L.assign b c)
      (Sum.elim (localVF L x).val (localVF L y).val)) ↔
    L.HoldsAt₂ F b c (Fin.append x y) Fin.elim0 := by
  rw [holds_vfPair]
  have he : Fin.append ((localVF L x).val ∘ Sum.inl) ((localVF L y).val ∘ Sum.inl) =
      (L.assign (Fin.append x y) (Fin.elim0 : Fin 0 → L.RV)) ∘ Sum.inl :=
    map_append Sum.inl x y
  rw [he]
  change Holds L.pt F (Sum.elim _ (vfTuple (_ ∘ Sum.inl))) ↔ _
  rw [vfTuple_eta]
  rfl

private theorem local_bijGuard {p q k : ℕ} (L : PointedLocalField)
    {X Y : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ VFVars k)}
    {F : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ VFVars (k + k))}
    {b : Fin p → L.carrier} {c : Fin q → L.RV} {f : (Fin k → L.carrier) → (Fin k → L.carrier)}
    (hf : IsBijGraphL L X Y F b c f) : L.HoldsAt (bijGuard X Y F) b c := by
  apply (holds_bijGuard L.pt X Y F _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨x, rfl⟩ := localVF_surjective L x
    intro hx
    refine ⟨localVF L (f x), (local_vfPair L F b c x (f x)).mpr ((hf.1 _ _).mpr ⟨hx, rfl⟩), ?_⟩
    intro y hy
    obtain ⟨y, rfl⟩ := localVF_surjective L y
    exact congrArg _ ((hf.1 _ _).mp ((local_vfPair L F b c x y).mp hy)).2
  · intro y
    obtain ⟨y, rfl⟩ := localVF_surjective L y
    intro hy
    obtain ⟨x, hx, hxy⟩ := hf.2.surjOn hy
    refine ⟨localVF L x, (local_vfPair L F b c x y).mpr ((hf.1 _ _).mpr ⟨hx, hxy.symm⟩), ?_⟩
    intro x' hc
    obtain ⟨x', rfl⟩ := localVF_surjective L x'
    obtain ⟨hx', hxy'⟩ := (hf.1 _ _).mp ((local_vfPair L F b c x' y).mp hc)
    exact congrArg _ (hf.2.injOn hx' hx (hxy'.symm.trans hxy.symm))
  · intro x y
    obtain ⟨x, rfl⟩ := localVF_surjective L x
    obtain ⟨y, rfl⟩ := localVF_surjective L y
    intro h
    obtain ⟨hx, rfl⟩ := (hf.1 _ _).mp ((local_vfPair L F b c x y).mp h)
    exact ⟨hx, hf.2.mapsTo hx⟩

private theorem local_certificate {p q k : ℕ} (L : PointedLocalField)
    {X Y : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ VFVars k)}
    {F : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ VFVars (k + k))}
    {b : Fin p → L.carrier} {c : Fin q → L.RV} {f : (Fin k → L.carrier) → (Fin k → L.carrier)}
    (T : Candidate (Fin p ⊕ Fin q) k) (hf : IsBijGraphL L X Y F b c f)
    (h : L.HoldsAt (certificate X F T) b c) :
    (∀ i x, L.HoldsAt₂ (T.piece i) b c x Fin.elim0 → L.HoldsAt₂ X b c x Fin.elim0) ∧
    (∀ x, L.HoldsAt₂ X b c x Fin.elim0 → ∃! i, L.HoldsAt₂ (T.piece i) b c x Fin.elim0) ∧
    (∀ i x, L.HoldsAt₂ (T.piece i) b c x Fin.elim0 →
      ∃! z : Fin (T.length i) → L.RV, L.HoldsAt₂ (T.label i) b c x z) ∧
    (∀ i x (z : Fin (T.length i) → L.RV), L.HoldsAt₂ (T.piece i) b c x Fin.elim0 →
      L.HoldsAt₂ (T.label i) b c x z →
      (∀ j, z j ≠ rvL L.carrier 0) ∧
        L.HoldsAt₂ (T.graph i) b c (Fin.append x (f x)) (Fin.append z z)) := by
  let s := L.assign b c
  obtain ⟨hpart, hrest⟩ := (holds_inf L.pt _ _ s).mp h
  obtain ⟨hs, hp⟩ := (holds_partitionFormula L.pt X T.piece s).mp hpart
  have hcert i := (holds_inf L.pt _ _ s).mp ((holds_iInf L.pt _ s).mp hrest i)
  have hlabel (i : Fin T.count) (x : Fin k → L.carrier) (z : Fin (T.length i) → L.RV) :
      Holds L.pt (labelSplit (T.label i)) (Sum.elim (Sum.elim s (localVF L x).val)
        (L.assign Fin.elim0 z)) ↔ L.HoldsAt₂ (T.label i) b c x z :=
    holds_labelSplit L.pt _ _ _ _
  refine ⟨fun i x => hs (localVF L x) i, fun x => hp (localVF L x), ?_, ?_⟩
  · intro i x hx
    have he := (holds_imp L.pt _ _ _).mp
      ((holds_allT L.pt _ s).mp (hcert i).1 _ (localVF L x).property) hx
    obtain ⟨⟨v, z⟩, hz, hu⟩ := (Section4.PointedLocalField.holds_exUniqueT L _ _).mp he
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst v
    exact ⟨z, (hlabel i x z).mp hz, fun z' hz' =>
      congrArg Prod.snd (hu (Fin.elim0, z') ((hlabel i x z').mpr hz'))⟩
  · intro i x z hx hz
    have hzs : IsSorted (L.assign (Fin.elim0 : Fin 0 → L.carrier) z) :=
      (Section4.PointedLocalField.isSorted_iff L _).mpr ⟨Fin.elim0, z, rfl⟩
    obtain ⟨hn, hg⟩ := (holds_agreement L.pt F _ _ _ s).mp (hcert i).2
      _ (localVF L x).property _ hzs _ (localVF L (f x)).property hx ((hlabel i x z).mpr hz)
      ((local_vfPair L F b c x (f x)).mpr ((hf.1 _ _).mpr
        ⟨hs (localVF L x) i hx, rfl⟩))
    have hzero : rvL L.carrier 0 = (none : L.RV) := by
      simp [rvL, RVCalc.rv]
    refine ⟨fun j h => hn j (congrArg Sum.inr (h.trans hzero)), ?_⟩
    change Holds L.pt (T.graph i) (Sum.elim s (Sum.elim
      (Fin.append (Sum.inl ∘ x) (Sum.inl ∘ f x)) (Fin.append (Sum.inr ∘ z) (Sum.inr ∘ z)))) at hg
    rw [map_append, map_append] at hg
    exact hg

private def firstGuard {A : Type} {n : ℕ} (W : Fin n → LRVpt.Formula A) (i : Fin n) :
    LRVpt.Formula A :=
  W i ⊓ Formula.iInf (fun j : {j : Fin n // j < i} => ∼(W j.val))

private theorem holds_firstGuard {A K : Type} [LRV.Structure K] (pt : K) {n : ℕ}
    (W : Fin n → LRVpt.Formula A) (i : Fin n) (s : A → K) :
    Holds pt (firstGuard W i) s ↔ Holds pt (W i) s ∧ ∀ j < i, ¬ Holds pt (W j) s := by
  simp only [firstGuard, holds_inf, holds_iInf, holds_not]
  exact and_congr_right (fun _ => ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.val j.property⟩)

private theorem exists_first {n : ℕ} {P : Fin n → Prop} (h : ∃ i, P i) :
    ∃! i, P i ∧ ∀ j < i, ¬ P j := by
  classical
  let S := Finset.univ.filter P
  have hs : S.Nonempty := h.imp fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  let i := S.min' hs
  have hi : P i := (Finset.mem_filter.mp (Finset.min'_mem S hs)).2
  have hl : ∀ j < i, ¬ P j := fun j hji hj =>
    (not_le_of_gt hji) (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  exact ⟨i, ⟨hi, hl⟩, fun j hj => le_antisymm
    (le_of_not_gt fun hij => hj.2 i hij hi)
    (le_of_not_gt fun hji => hl j hji hj.1)⟩

end Thm36Two

open Thm36Two in
/-- Proposition 3.5 yields a uniform finite family of decompositions over local fields. -/
theorem thm36_2_of_prop35 (h : Prop35) : Thm36_2 := by
  classical
  intro p q k B _ X Y F
  let A := Fin p ⊕ Fin q
  let W : Set (LRVpt.Formula A) := Set.range (certificate X F)
  obtain ⟨N, W₀, hfin, hsub, hcover⟩ := compact_cover (B ⊓ bijGuard X Y F) W (by
    intro K _ pt hK _ s _ hp
    have hg := ((holds_inf pt _ _ s).mp hp).2
    obtain ⟨R, e, he⟩ := exists_henRealization pt hK
    have hg' := (holds_equiv e (bijGuard X Y F) s).mpr hg
    rw [he] at hg'
    obtain ⟨T, hT⟩ := realization_candidate h R X Y F (e ∘ s) hg'
    refine ⟨certificate X F T, ⟨T, rfl⟩, (holds_equiv e _ s).mp ?_⟩
    rwa [he])
  let _ : Fintype W₀ := hfin.fintype
  let E := (Fintype.equivFin W₀).symm
  let C (t : Fin (Fintype.card W₀)) := (E t).val
  have hT t : ∃ T : Candidate A k, certificate X F T = C t := hsub (E t).property
  choose T hT using hT
  let I := Σ t : Fin (Fintype.card W₀), Fin (T t).count
  let e := (Fintype.equivFin I).symm
  let piece (i : I) := (T i.1).piece i.2 ⊓ (firstGuard C i.1).relabel Sum.inl
  obtain ⟨Ncomm, hcomm⟩ := commuting_eventually (k := k) B (fun i : I => (T i.1).graph i.2)
    (fun i => (T i.1).isQF i.2) (fun K _ pt hK s i => (T i.1).commuting K pt hK s i.2)
  refine ⟨max N Ncomm, Fintype.card I, fun i => (T (e i).1).length (e i).2,
    fun i => piece (e i), fun i => (T (e i).1).label (e i).2,
    fun i => (T (e i).1).graph (e i).2, ?_, ?_, ?_⟩
  · exact fun i => (T (e i).1).isQF (e i).2
  · intro K _ pt hK s _ _ i
    exact (T (e i).1).commuting K pt hK s (e i).2
  · intro L hN b c hB
    refine ⟨fun i => hcomm L ((le_max_right N Ncomm).trans_lt hN) b c hB (e i), ?_⟩
    intro f hf
    obtain ⟨φ, hφ, hL⟩ := hcover L ((le_max_left N Ncomm).trans_lt hN) b c
      ((holds_inf L.pt _ _ _).mpr ⟨hB, local_bijGuard L hf⟩)
    have hex : ∃ t, L.HoldsAt (C t) b c := by
      obtain ⟨t, ht⟩ := E.surjective ⟨φ, hφ⟩
      exact ⟨t, by simpa only [C, ht] using hL⟩
    obtain ⟨t, ht, hu⟩ := exists_first hex
    obtain ⟨hs, hp, hlabel, hgraph⟩ := local_certificate L (T t) hf (hT t ▸ ht.1)
    have hpiece (i : I) (x : Fin k → L.carrier) :
        L.HoldsAt₂ (piece i) b c x Fin.elim0 ↔
          L.HoldsAt₂ ((T i.1).piece i.2) b c x Fin.elim0 ∧ i.1 = t := by
      simp only [piece, PointedLocalField.HoldsAt₂, holds_inf, holds_relabel,
        Sum.elim_comp_inl, holds_firstGuard]
      exact and_congr_right fun _ => ⟨hu i.1, fun he => he.symm ▸ ht⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i x h
      obtain ⟨j, hij⟩ := (hpiece (e i) x).mp h
      generalize e i = w at j hij
      rcases w with ⟨u, j'⟩
      change u = t at hij
      subst u
      exact hs j' x j
    · intro x hx
      obtain ⟨j, hj, hju⟩ := hp x hx
      refine ⟨e.symm ⟨t, j⟩, ?_, ?_⟩
      · change L.HoldsAt₂ (piece (e (e.symm ⟨t, j⟩))) b c x Fin.elim0
        rw [e.apply_symm_apply]
        exact (hpiece _ x).mpr ⟨hj, rfl⟩
      · intro i hi
        obtain ⟨hi, hit⟩ := (hpiece (e i) x).mp hi
        apply e.injective
        rw [e.apply_symm_apply]
        generalize e i = w at hi hit ⊢
        rcases w with ⟨u, j'⟩
        change u = t at hit
        subst u
        exact congrArg (Sigma.mk t) (hju j' hi)
    · suffices ∀ (w : I) x, L.HoldsAt₂ (piece w) b c x Fin.elim0 →
          ∃! z : Fin ((T w.1).length w.2) → L.RV, L.HoldsAt₂ ((T w.1).label w.2) b c x z
        from fun i => this (e i)
      rintro ⟨u, j⟩ x hi
      obtain ⟨hj, hit⟩ := (hpiece ⟨u, j⟩ x).mp hi
      change u = t at hit
      subst u
      exact hlabel j x hj
    · suffices ∀ (w : I) x (z : Fin ((T w.1).length w.2) → L.RV),
          L.HoldsAt₂ (piece w) b c x Fin.elim0 → L.HoldsAt₂ ((T w.1).label w.2) b c x z →
          (∀ j, z j ≠ rvL L.carrier 0) ∧
            L.HoldsAt₂ ((T w.1).graph w.2) b c (Fin.append x (f x)) (Fin.append z z)
        from fun i => this (e i)
      rintro ⟨u, j⟩ x z hi hz
      obtain ⟨hj, hit⟩ := (hpiece ⟨u, j⟩ x).mp hi
      change u = t at hit
      subst u
      exact hgraph j x z hj hz

end SpecializingHK.PaperII.Section3
