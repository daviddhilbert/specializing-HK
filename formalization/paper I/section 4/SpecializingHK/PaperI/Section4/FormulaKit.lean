import SpecializingHK.PaperI.Section4.Models
import SpecializingHK.PaperI.Section4.Compactness

/-!
# Formulas for certificates, and their transfer to henselian substructures

The certificates of Theorems 4.11 and 4.13 say that given formulas define functions and bijections
between given sets ("The basic source of certificates is Fact 3.2", §4.3). This file provides
the formula constructors and their semantics:

* `allT φ`, `exT φ`, `exUniqueT φ`: `∀`, `∃`, `∃!` over a tuple of `n` variables of sort `VF` and
  `m` of sort `RV` (guarded by the sort predicates), with their meaning in every `L_RV`-structure
  (`holds_allT`, `holds_exT`, `holds_exUniqueT`) and in every `L ∈ 𝔏`, where the sorted tuples are
  exactly the points `(x, t) ∈ L^n × RV(L)^m` (`PointedLocalField.holds_allT`, …).
* `Downward φ`: truth of `φ` in a canonical model `M` of `ACVF(0,0)` with parameters in a henselian
  substructure `N ∋ ϖ` implies its truth in `N` with the induced structure. Quantifier-free
  formulas are absolute (`holds_substructure_iff_of_isQF`). `Downward` is closed under `⊓`, `⊔`
  and `allT`, and contains `exUniqueT ψ` for quantifier-free `ψ`. A unique witness in `M` is
  definable over `N`, hence lies in `N` by Fact 3.2 (`downward_exUniqueT`).
* `models_HEN0_of_downward`, `eventually_of_downward`: a `Downward` sentence that holds in a
  model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` holds in every model of `HEN₀` by Lemma 4.1, hence in every
  `L ∈ 𝔏` with `p_L` large, as in Lemmas 4.7 (1), (3), 4.8 (2) and Corollary 4.17.
* `certified_eventually_of_realizations`: Lemma 4.6 (1) with the certification checked at the
  henselian realizations `R.base` of the models of `HEN₀` (by `exists_henRealization`).
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

/-! ## Sorted quantifiers -/

section Quantifiers

variable {α : Type} {n m : ℕ}

private def tupleSorts : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m)) :=
  (Formula.iInf fun i : Fin n => PtTerm.isVF (Term.var (Sum.inr (Sum.inl i)))) ⊓
    (Formula.iInf fun j : Fin m =>
      Relations.formula₁ (Sum.inl Rel.memRV) (Term.var (Sum.inr (Sum.inr j))))

/-- `∀ x ∈ VF^n × RV^m, φ(a, x)`. -/
def allT (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))) : LRVpt.Formula α :=
  Formula.iAlls (Fin n ⊕ Fin m) (tupleSorts.imp φ)

/-- `∃ x ∈ VF^n × RV^m, φ(a, x)`. -/
def exT (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))) : LRVpt.Formula α :=
  Formula.iExs (Fin n ⊕ Fin m) (tupleSorts ⊓ φ)

/-- `∃! x ∈ VF^n × RV^m, φ(a, x)`. -/
def exUniqueT (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))) : LRVpt.Formula α :=
  Formula.iExsUnique (Fin n ⊕ Fin m) (tupleSorts ⊓ φ)

variable {K : Type} [LRV.Structure K] (ϖ : K)

private theorem holds_tupleSorts (a : α → K) (x : Fin n ⊕ Fin m → K) :
    Holds ϖ tupleSorts (Sum.elim a x) ↔ IsSorted x := by
  change (tupleSorts (α := α)).Realize (M := Pointed K ϖ) (Sum.elim a x) ↔ _
  simp only [tupleSorts, Formula.realize_inf, Formula.realize_iInf, PtTerm.isVF]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · exact Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖ)
      (R := Sum.inl Rel.memVF) (t := Term.var (Sum.inr (Sum.inl i)))
  · exact Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖ)
      (R := Sum.inl Rel.memRV) (t := Term.var (Sum.inr (Sum.inr j)))

theorem holds_allT (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))) (a : α → K) :
    Holds ϖ (allT φ) a ↔ ∀ x : Fin n ⊕ Fin m → K, IsSorted x → Holds ϖ φ (Sum.elim a x) := by
  change (allT φ).Realize (Section2.Pointed.mk ϖ ∘ a) ↔ _
  rw [allT, Formula.realize_iAlls]
  simp only [Formula.realize_imp]
  exact forall_congr' fun x => imp_congr (holds_tupleSorts ϖ a x) Iff.rfl

theorem holds_exT (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))) (a : α → K) :
    Holds ϖ (exT φ) a ↔ ∃ x : Fin n ⊕ Fin m → K, IsSorted x ∧ Holds ϖ φ (Sum.elim a x) := by
  change (exT φ).Realize (Section2.Pointed.mk ϖ ∘ a) ↔ _
  rw [exT, Formula.realize_iExs]
  simp only [Formula.realize_inf]
  exact exists_congr fun x => and_congr (holds_tupleSorts ϖ a x) Iff.rfl

theorem holds_exUniqueT (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))) (a : α → K) :
    Holds ϖ (exUniqueT φ) a ↔
      ∃! x : {x : Fin n ⊕ Fin m → K // IsSorted x}, Holds ϖ φ (Sum.elim a x.val) := by
  have hr : Holds ϖ (exUniqueT φ) a ↔
      ∃! x : Fin n ⊕ Fin m → K, IsSorted x ∧ Holds ϖ φ (Sum.elim a x) := by
    change (exUniqueT φ).Realize (Section2.Pointed.mk ϖ ∘ a) ↔ _
    rw [exUniqueT, Formula.realize_iExsUnique]
    simp only [Formula.realize_inf]
    exact existsUnique_congr fun x => and_congr (holds_tupleSorts ϖ a x) Iff.rfl
  rw [hr]
  constructor
  · rintro ⟨x, ⟨hs, hx⟩, hu⟩
    exact ⟨⟨x, hs⟩, hx, fun y hy => Subtype.ext (hu y.val ⟨y.property, hy⟩)⟩
  · rintro ⟨x, hx, hu⟩
    exact ⟨x.val, ⟨x.property, hx⟩,
      fun y ⟨hs, hy⟩ => congrArg Subtype.val (hu ⟨y, hs⟩ hy)⟩

theorem isQF_relabel {β : Type} {φ : LRVpt.Formula α} (hφ : φ.IsQF) (g : α → β) :
    (φ.relabel g).IsQF := by
  exact hφ.relabel (Sum.inl ∘ g)

end Quantifiers

/-! ## Sorted tuples of a local field -/

private theorem isSorted_localAssign {n m : ℕ} (L : PointedLocalField)
    (x : Fin n → L.carrier) (t : Fin m → L.RV) : IsSorted (L.assign x t) :=
  ⟨fun i => ACVFQE.Models.ConcreteValued.vf_inl (vL L.carrier) (x i),
    fun j => ACVFQE.Models.ConcreteValued.rv_inr (vL L.carrier) (t j)⟩

/-- The sorted tuples of `L.K` are exactly the points of `L^n × RV(L)^m`. -/
theorem PointedLocalField.isSorted_iff {n m : ℕ} (L : PointedLocalField)
    (s : Fin n ⊕ Fin m → L.K) :
    IsSorted s ↔ ∃ (x : Fin n → L.carrier) (t : Fin m → L.RV), s = L.assign x t := by
  constructor
  · rintro ⟨hVF, hRV⟩
    choose x hx using fun i => ACVFQE.Models.ConcreteValued.of_vf (vL L.carrier) _ (hVF i)
    choose t ht using fun j => ACVFQE.Models.ConcreteValued.of_rv (vL L.carrier) _ (hRV j)
    exact ⟨x, t, funext (Sum.rec hx ht)⟩
  · rintro ⟨x, t, rfl⟩
    exact isSorted_localAssign L x t

theorem PointedLocalField.holds_allT {α : Type} {n m : ℕ} (L : PointedLocalField)
    (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))) (a : α → L.K) :
    Holds L.pt (allT φ) a ↔
      ∀ (x : Fin n → L.carrier) (t : Fin m → L.RV), Holds L.pt φ (Sum.elim a (L.assign x t)) := by
  rw [Section4.holds_allT]
  constructor
  · intro h x t
    exact h _ (isSorted_localAssign L x t)
  · intro h s hs
    obtain ⟨x, t, rfl⟩ := (PointedLocalField.isSorted_iff L s).mp hs
    exact h x t

theorem PointedLocalField.holds_exT {α : Type} {n m : ℕ} (L : PointedLocalField)
    (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))) (a : α → L.K) :
    Holds L.pt (exT φ) a ↔
      ∃ (x : Fin n → L.carrier) (t : Fin m → L.RV), Holds L.pt φ (Sum.elim a (L.assign x t)) := by
  rw [Section4.holds_exT]
  constructor
  · rintro ⟨s, hs, hφ⟩
    obtain ⟨x, t, rfl⟩ := (PointedLocalField.isSorted_iff L s).mp hs
    exact ⟨x, t, hφ⟩
  · rintro ⟨x, t, hφ⟩
    exact ⟨_, isSorted_localAssign L x t, hφ⟩

private def localAssignEquiv {n m : ℕ} (L : PointedLocalField) :
    ((Fin n → L.carrier) × (Fin m → L.RV)) ≃
      {s : Fin n ⊕ Fin m → L.K // IsSorted s} :=
  Equiv.ofBijective (fun xt => ⟨L.assign xt.1 xt.2, isSorted_localAssign L xt.1 xt.2⟩) (by
    constructor
    · intro xt yt h
      have he := congrArg Subtype.val h
      exact Prod.ext (funext fun i => Sum.inl.inj (congrFun he (Sum.inl i)))
        (funext fun j => Sum.inr.inj (congrFun he (Sum.inr j)))
    · intro s
      obtain ⟨x, t, he⟩ := (PointedLocalField.isSorted_iff L s.val).mp s.property
      exact ⟨(x, t), Subtype.ext he.symm⟩)

theorem PointedLocalField.holds_exUniqueT {α : Type} {n m : ℕ} (L : PointedLocalField)
    (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))) (a : α → L.K) :
    Holds L.pt (exUniqueT φ) a ↔
      ∃! xt : (Fin n → L.carrier) × (Fin m → L.RV),
        Holds L.pt φ (Sum.elim a (L.assign xt.1 xt.2)) := by
  rw [Section4.holds_exUniqueT]
  exact (localAssignEquiv L).existsUnique_congr_right.symm

/-! ## Transfer to henselian substructures -/

/-- Quantifier-free formulas have the same truth value in a substructure containing `ϖ` (with the
induced structure) and in the ambient structure. -/
theorem holds_substructure_iff_of_isQF {M : Type} [LRV.Structure M] (N : LRV.Substructure M)
    {ϖ : M} (hϖ : ϖ ∈ N) {α : Type} {φ : LRVpt.Formula α} (hφ : φ.IsQF) (a : α → N) :
    Holds (⟨ϖ, hϖ⟩ : N) φ a ↔ Holds ϖ φ (Subtype.val ∘ a) := by
  let e : Pointed N (⟨ϖ, hϖ⟩ : N) ↪[LRVpt] Pointed M ϖ :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_fun' := fun {k} f x => by
        rcases f with f | f
        · exact N.subtype.map_fun f x
        · cases k with
          | zero => rfl
          | succ k => exact isEmptyElim f
      map_rel' := fun r x => by
        rcases r with r | r
        · exact N.subtype.map_rel r x
        · exact isEmptyElim r }
  have he := hφ.realize_embedding e
    (v := Section2.Pointed.mk (⟨ϖ, hϖ⟩ : N) ∘ a) (xs := default)
  rw [Unique.eq_default (e ∘ default : Fin 0 → Pointed M ϖ)] at he
  exact he.symm

/-- `φ` transfers from a canonical model `M` of `ACVF(0,0)` to its henselian substructures
containing `ϖ`, for parameters in the substructure. -/
def Downward {α : Type} (φ : LRVpt.Formula α) : Prop :=
  ∀ (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF], CanonicalStructure.IsCanonical (M := M) →
    M ⊨ Axioms.ACVF00 → ∀ (N : LRV.Substructure M), Section3.IsHenselian N →
      ∀ (ϖ : M) (hϖ : ϖ ∈ N) (a : α → N), Holds ϖ φ (Subtype.val ∘ a) →
        Holds (⟨ϖ, hϖ⟩ : N) φ a

theorem downward_of_isQF {α : Type} {φ : LRVpt.Formula α} (hφ : φ.IsQF) : Downward φ := by
  intro M _ _ _ _ N _ ϖ hϖ a h
  exact (holds_substructure_iff_of_isQF N hϖ hφ a).mpr h

theorem Downward.inf {α : Type} {φ ψ : LRVpt.Formula α} (hφ : Downward φ) (hψ : Downward ψ) :
    Downward (φ ⊓ ψ) := by
  intro M _ _ hc h00 N hN ϖ hϖ a h
  obtain ⟨hf, hg⟩ := Formula.realize_inf.mp h
  exact Formula.realize_inf.mpr
    ⟨hφ M hc h00 N hN ϖ hϖ a hf, hψ M hc h00 N hN ϖ hϖ a hg⟩

theorem Downward.sup {α : Type} {φ ψ : LRVpt.Formula α} (hφ : Downward φ) (hψ : Downward ψ) :
    Downward (φ ⊔ ψ) := by
  intro M _ _ hc h00 N hN ϖ hϖ a h
  exact Formula.realize_sup.mpr ((Formula.realize_sup.mp h).imp
    (hφ M hc h00 N hN ϖ hϖ a) (hψ M hc h00 N hN ϖ hϖ a))

private theorem isSorted_embedding_iff {K M : Type} [LRV.Structure K] [LRV.Structure M]
    (e : K ↪[LRV] M) {n m : ℕ} (x : Fin n ⊕ Fin m → K) :
    IsSorted (e ∘ x) ↔ IsSorted x := by
  have hrel (r : LRV.Relations 1) (y : K) :
      Structure.RelMap r ![e y] ↔ Structure.RelMap r ![y] := by
    have he : e ∘ (![y] : Fin 1 → K) = ![e y] := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    rw [← he]
    exact e.map_rel r ![y]
  exact and_congr (forall_congr' fun i => hrel Rel.memVF (x (Sum.inl i)))
    (forall_congr' fun j => hrel Rel.memRV (x (Sum.inr j)))

theorem Downward.allT {α : Type} {n m : ℕ} {φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))}
    (hφ : Downward φ) : Downward (allT φ) := by
  intro M _ _ hc h00 N hN ϖ hϖ a h
  apply (holds_allT _ φ a).mpr
  intro x hx
  apply hφ M hc h00 N hN ϖ hϖ (Sum.elim a x)
  rw [Sum.comp_elim]
  exact (holds_allT ϖ φ _).mp h _ ((isSorted_embedding_iff N.subtype x).mpr hx)

private theorem definable_coordinate_of_unique {M : Type} [LRV.Structure M]
    (N : LRV.Substructure M) {ϖ : M} (hϖ : ϖ ∈ N) {α : Type} {n m : ℕ}
    {φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))} (a : α → N)
    (x : {x : Fin n ⊕ Fin m → M // IsSorted x})
    (hx : Holds ϖ φ (Sum.elim (Subtype.val ∘ a) x.val))
    (hu : ∀ y : {y : Fin n ⊕ Fin m → M // IsSorted y},
      Holds ϖ φ (Sum.elim (Subtype.val ∘ a) y.val) → y = x)
    (i : Fin n ⊕ Fin m) : (N : Set M).Definable₁ LRV {x.val i} := by
  let lift : α ⊕ (Fin n ⊕ Fin m) → (α ⊕ Fin 1) ⊕ (Fin n ⊕ Fin m) :=
    Sum.map Sum.inl id
  let eqCoord : LRVpt.Formula ((α ⊕ Fin 1) ⊕ (Fin n ⊕ Fin m)) :=
    (Term.var (Sum.inl (Sum.inr 0))).equal (Term.var (Sum.inr i))
  let ψ := exT (φ.relabel lift ⊓ eqCoord)
  have hproj (v : Fin 1 → M) :
      Holds ϖ ψ (Sum.elim (Subtype.val ∘ a) v) ↔ v 0 = x.val i := by
    change Holds ϖ (exT _) _ ↔ _
    rw [holds_exT]
    have hbody (y : Fin n ⊕ Fin m → M) :
        Holds ϖ (φ.relabel lift ⊓ eqCoord) (Sum.elim (Sum.elim (Subtype.val ∘ a) v) y) ↔
          Holds ϖ φ (Sum.elim (Subtype.val ∘ a) y) ∧ v 0 = y i := by
      have he : (Section2.Pointed.mk ϖ ∘ Sum.elim (Sum.elim (Subtype.val ∘ a) v) y) ∘ lift =
          Section2.Pointed.mk ϖ ∘ Sum.elim (Subtype.val ∘ a) y := by
        funext z
        cases z <;> rfl
      change (φ.relabel lift ⊓ eqCoord).Realize
        (Section2.Pointed.mk ϖ ∘ Sum.elim (Sum.elim (Subtype.val ∘ a) v) y) ↔ _
      simp only [eqCoord, Formula.realize_inf, Formula.realize_relabel, he,
        Formula.realize_equal, Term.realize_var, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
      rfl
    simp only [hbody]
    constructor
    · rintro ⟨y, hs, hy, he⟩
      exact he.trans (congrArg (fun z => z.val i) (hu ⟨y, hs⟩ hy))
    · intro he
      exact ⟨x.val, x.property, hx, he⟩
  -- Regard the named point and the assignment as parameters from the substructure.
  let param : Unit ⊕ (α ⊕ Fin 1) → N ⊕ Fin 1 :=
    Sum.elim (fun _ => Sum.inl ⟨ϖ, hϖ⟩) (Sum.map a id)
  let ψ₀ : LRV.Formula (Unit ⊕ (α ⊕ Fin 1)) := BoundedFormula.constantsVarsEquiv ψ
  unfold Set.Definable₁
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨ψ₀.relabel param, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.realize_relabel]
  have hparam : Sum.elim (Subtype.val : N → M) v ∘ param =
      Sum.elim (fun _ => ϖ) (Sum.elim (Subtype.val ∘ a) v) := by
    funext z
    rcases z with _ | (_ | _) <;> rfl
  refine (hproj v).symm.trans (Iff.symm ?_)
  refine (congrArg (ψ₀.Realize (M := M)) hparam).to_iff.trans ?_
  exact BoundedFormula.realize_constantsVarsEquiv (M := Pointed M ϖ) (φ := ψ)
    (v := Section2.Pointed.mk ϖ ∘ Sum.elim (Subtype.val ∘ a) v) (xs := default)

/-- A unique witness in `M` of a quantifier-free formula with parameters in a henselian
substructure `N` is definable over `N`, hence lies in `N` (Fact 3.2). -/
theorem downward_exUniqueT {α : Type} {n m : ℕ} {φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))}
    (hφ : φ.IsQF) : Downward (exUniqueT φ) := by
  intro M _ _ hc h00 N hN ϖ hϖ a h
  obtain ⟨x, hx, hu⟩ := (holds_exUniqueT ϖ φ _).mp h
  have hxN (i : Fin n ⊕ Fin m) : x.val i ∈ N :=
    hN.definableClosure_subset hc h00
      ((SpecialTransformations.Section3.mem_definableClosure_iff_raw hc (N : Set M) _).mpr
        (definable_coordinate_of_unique N hϖ a x hx hu i))
  let xN : Fin n ⊕ Fin m → N := fun i => ⟨x.val i, hxN i⟩
  have hsortN : IsSorted xN := (isSorted_embedding_iff N.subtype xN).mp x.property
  apply (holds_exUniqueT _ φ a).mpr
  refine ⟨⟨xN, hsortN⟩, ?_, ?_⟩
  · apply (holds_substructure_iff_of_isQF N hϖ hφ _).mpr
    rw [Sum.comp_elim]
    exact hx
  · intro y hy
    have hyM := (holds_substructure_iff_of_isQF N hϖ hφ _).mp hy
    rw [Sum.comp_elim] at hyM
    have hsM := (isSorted_embedding_iff N.subtype y.val).mpr y.property
    have he := congrArg Subtype.val (hu ⟨Subtype.val ∘ y.val, hsM⟩ hyM)
    exact Subtype.ext (funext fun i => Subtype.ext (congrFun he i))

/-- `Downward` for implications whose premise is quantifier-free. -/
theorem Downward.imp_of_isQF {α : Type} {φ ψ : LRVpt.Formula α} (hφ : φ.IsQF)
    (hψ : Downward ψ) : Downward (φ.imp ψ) := by
  intro M _ _ hc h00 N hN ϖ hϖ a h
  apply Formula.realize_imp.mpr
  intro hf
  exact hψ M hc h00 N hN ϖ hϖ a (Formula.realize_imp.mp h
    ((holds_substructure_iff_of_isQF N hϖ hφ a).mp hf))

/-- The point `ϖ` of a henselian realization lies in its base, and truth at the realization's base
is truth in the substructure. -/
theorem HenRealization.holds_base_of_downward (R : HenRealization) {α : Type}
    {φ : LRVpt.Formula α} (hφ : Downward φ) (a : α → R.base) (h : Holds R.ϖ φ (Subtype.val ∘ a)) :
    Holds R.basePt φ a := by
  exact hφ R.M R.hc R.S.model00 R.S.base R.hens R.ϖ R.mem a h

/-! ## Transfer to the models of `HEN₀` and to the local fields -/

private theorem isCanonical_of_modelNative {M : Type} [LRV.Structure M]
    (h : M ⊨ ACVFQE.Models.HenselianTheory.canonicalNative) :
    CanonicalStructure.IsCanonical (M := M) := by
  constructor
  · intro n f
    exact (CanonicalTheory.functionAxiom_realize f).mp
      (h.realize_of_mem _ (Or.inl ⟨n, f, rfl⟩))
  · intro x hx hr
    have hs := h.realize_of_mem _ (Or.inr ⟨2, Rel.rvLe, rfl⟩)
    simp only [ACVFQE.Models.HenselianTheory.nativeRelationSort, Sentence.Realize,
      BoundedFormula.realize_alls, BoundedFormula.realize_imp,
      SpecialTransformations.Milestone0.Transfer.sortedHyps_realize] at hs
    exact hx (hs x hr)

/-- A `Downward` sentence true in one model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` holds in every model of
`HEN₀`. -/
theorem models_HEN0_of_downward {σ : LRVpt.Sentence} (hσ : Downward σ) {U : Type}
    [LRV.Structure U] {ϖU : U} (hU : ModelsTheory ϖU ACVFpt) (h : Models ϖU σ) :
    ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 → Models ϖ σ := by
  intro K _ ϖ hK
  obtain ⟨V, sV, hV, ϖV, hptV, e, he, hens⟩ := exists_henselian_embedding ϖ hK
  obtain ⟨h00, hcan, _⟩ := (modelsTheory_ACVFpt_iff ϖV).mp hptV
  have hVσ : Models ϖV σ := (models_iff_of_ACVFpt hU hptV σ).mp h
  let ϖN : e.toHom.range := e.equivRange ϖ
  have hNσ : Holds ϖN σ (e.equivRange ∘ (default : Empty → K)) := by
    apply hσ V (isCanonical_of_modelNative hcan) h00 e.toHom.range hens
    change Holds (e ϖ) σ (Subtype.val ∘ (e.equivRange ∘ (default : Empty → K)))
    rw [he, Unique.eq_default (Subtype.val ∘ (e.equivRange ∘ (default : Empty → K)))]
    exact hVσ
  exact (holds_equiv e.equivRange σ default).mp hNσ

/-- A `Downward` sentence true in one model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` holds in all `L ∈ 𝔏` with
`p_L` large. -/
theorem eventually_of_downward {σ : LRVpt.Sentence} (hσ : Downward σ) {U : Type}
    [LRV.Structure U] {ϖU : U} (hU : ModelsTheory ϖU ACVFpt) (h : Models ϖU σ) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → L.Models σ := by
  exact eventually_models_of_HEN0 (models_HEN0_of_downward hσ hU h)

/-- **Lemma 4.6 (1)** with certification checked at henselian realizations: if `𝒫` is certified
at `(𝕄, b)` for every henselian realization `𝕄 = R.base` and every `b ∈ β(𝕄)`, then there is an
`N` such that `𝒫(L, b)` holds for all `L ∈ 𝔏` with `p_L > N` and all `b ∈ β(L)`. -/
theorem certified_eventually_of_realizations {p q : ℕ}
    (P : LocalProperty p q) (β : LRVpt.Formula (Fin p ⊕ Fin q))
    (h : ∀ (R : HenRealization) (s : Fin p ⊕ Fin q → R.base), IsSorted s →
      Holds R.basePt β s → CertifiedAt P R.basePt s) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt β b c → P L b c := by
  apply certified_eventually P β
  intro K _ ϖ hK _ s hs hβ
  obtain ⟨R, e, he⟩ := exists_henRealization ϖ hK
  have hβ' : Holds R.basePt β (e ∘ s) := he ▸ (holds_equiv e β s).mpr hβ
  obtain ⟨Θ, hΘ, hholds⟩ := h R (e ∘ s) ((isSorted_embedding_iff e.toEmbedding s).mpr hs) hβ'
  exact ⟨Θ, hΘ, (holds_equiv e Θ s).mp (he.symm ▸ hholds)⟩

/-- The first block of an appended tuple. -/
def leftBlock {α : Type} {p p' : ℕ} (b : Fin (p + p') → α) : Fin p → α :=
  fun i => b (Fin.castAdd p' i)

/-- The second block of an appended tuple. -/
def rightBlock {α : Type} {p p' : ℕ} (b : Fin (p + p') → α) : Fin p' → α :=
  fun i => b (Fin.natAdd p i)

end SpecializingHK.PaperI.Section4
