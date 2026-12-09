import SpecializingHK.PaperII.Section3.Statements

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section6

namespace SpecializingHK.PaperII.Section3

namespace FieldQE

open RVTermSupport ExpandedLogic

variable {E : Language} {I M : Type}

private def zeroSymbol (s : SortTag) : (Expanded E).Functions 0 :=
  match s with
  | .vf => .inl Fn.vfZero
  | .rv => .inl Fn.rvZero

private def zeroValue [(Expanded E).Structure M] (s : SortTag) : M :=
  Structure.funMap (zeroSymbol (E := E) s) Fin.elim0

private structure SortLaws (E : Language) (M : Type) [(Expanded E).Structure M] : Prop where
  unique {s t : SortTag} {a : M} : tagEval (E := E) s a → tagEval (E := E) t a → s = t
  func {k : ℕ} (f : (Expanded E).Functions k) (z : Fin k → M) :
    (∀ i, tagEval (E := E) (argumentSort f i) (z i)) →
      tagEval (E := E) (resultSort f) (Structure.funMap f z)
  junk {k : ℕ} (f : (Expanded E).Functions k) (z : Fin k → M) :
    ¬ (∀ i, tagEval (E := E) (argumentSort f i) (z i)) →
      Structure.funMap f z = zeroValue (E := E) (resultSort f)
  rel {k : ℕ} (r : (Expanded E).Relations k) (z : Fin k → M) :
    Structure.RelMap r z → ∀ i, tagEval (E := E) (relationSort r i) (z i)

private theorem sortLaws [(Expanded E).Structure M]
    (hEnv : UniformNormalizedElimination.NativeEnvelopes E)
    (hM : M ⊨ HenselianTheory.expanded E) : SortLaws E M := by
  let incl : LRV →ᴸ Expanded E := LHom.sumInl
  let := incl.reduct M
  have extra := ExtraSortSemantics.laws_of_henselian_model hM
  cases hEnv M hM with
  | @in_model U _ hU _ hcan j _ =>
    have sorts (s : SortTag) (m : M) := NativeImageTransport.sorts_preserved (E := E) j s m
    have mapFun {k : ℕ} (f : Fn k) (z : Fin k → M) :
        j (Structure.funMap (L := Expanded E) (.inl f) z) =
          Structure.funMap (L := LRV) f (j ∘ z) :=
      (congrArg j (incl.map_onFunction f z)).trans (j.map_fun f z)
    have mapZero (s : SortTag) : j (zeroValue (E := E) s) = CanonicalStructure.sortZero s := by
      have hEmpty : j ∘ (Fin.elim0 : Fin 0 → M) = (Fin.elim0 : Fin 0 → U) :=
        Subsingleton.elim _ _
      cases s
      · change j (Structure.funMap (L := Expanded E) (.inl Fn.vfZero) Fin.elim0) = _
        rw [mapFun, hEmpty]
        rfl
      · change j (Structure.funMap (L := Expanded E) (.inl Fn.rvZero) Fin.elim0) = _
        rw [mapFun, hEmpty]
        rfl
    refine ⟨fun hs ht => CanonicalStructure.sort_unique hU ((sorts _ _).mpr hs)
      ((sorts _ _).mpr ht), ?_, ?_, ?_⟩
    · rintro k (f | f) z hz
      · apply (sorts _ _).mp
        rw [mapFun]
        exact CanonicalStructure.function_sort hU f _ (fun i => (sorts _ _).mpr (hz i))
      · exact extra.functions f z hz
    · rintro k (f | f) z hz
      · apply j.injective
        rw [mapFun, mapZero]
        exact hcan.1 f _ (fun hs => hz (fun i => (sorts _ _).mp (hs i)))
      · exact extra.junk f z hz
    · rintro k (r | r) z hz i
      · have hz' := (j.map_rel r z).mpr (Eq.mp (incl.map_onRelation r z).symm hz)
        exact (sorts _ _).mp (CanonicalStructure.relation_sorted hU hcan r _ hz' i)
      · exact extra.relations r z hz i

private def tag (s : I → SortTag) : (Expanded E).Term I → SortTag
  | .var i => s i
  | .func f _ => resultSort f

-- A wrong-sort application evaluates to the named zero of its result sort.
private noncomputable def sortedTerm (s : I → SortTag) : (Expanded E).Term I → (Expanded E).Term I
  | .var i => .var i
  | .func f ts =>
    if ∀ i, tag s (ts i) = argumentSort f i then
      .func f (fun i => sortedTerm s (ts i))
    else
      .func (zeroSymbol (resultSort f)) Fin.elim0

private theorem sortedTerm_sort (s : I → SortTag) (t : (Expanded E).Term I) :
    termSort s (sortedTerm s t) = some (tag s t) := by
  induction t with
  | var => rfl
  | func f ts ih =>
    simp only [sortedTerm, tag]
    split
    · rename_i h
      exact (termSort_func s f _).mpr ⟨fun i => (ih i).trans (congrArg some (h i)), rfl⟩
    · apply (termSort_func s _ _).mpr
      exact ⟨fun i => i.elim0, by cases resultSort f <;> rfl⟩

private theorem sortedTerm_realize [(Expanded E).Structure M] (laws : SortLaws E M)
    (s : I → SortTag) (v : I → M) (hv : ∀ i, tagEval (E := E) (s i) (v i))
    (t : (Expanded E).Term I) :
    (sortedTerm s t).realize v = t.realize v ∧ tagEval (E := E) (tag s t) (t.realize v) := by
  induction t with
  | var i => exact ⟨rfl, hv i⟩
  | func f ts ih =>
    let z := fun i => (ts i).realize v
    simp only [sortedTerm, tag, Term.realize_func]
    split
    · rename_i h
      have he : (fun i => (sortedTerm s (ts i)).realize v) = z := funext fun i => (ih i).1
      rw [Term.realize_func, he]
      exact ⟨rfl, laws.func f z (fun i => h i ▸ (ih i).2)⟩
    · rename_i h
      have hz : Structure.funMap f z = zeroValue (E := E) (resultSort f) :=
        laws.junk f z (fun hall => h fun i => laws.unique (ih i).2 (hall i))
      change (Term.func (zeroSymbol (resultSort f)) Fin.elim0).realize v =
        Structure.funMap f z ∧ tagEval (E := E) (resultSort f) (Structure.funMap f z)
      rw [hz]
      constructor
      · unfold zeroValue
        rw [Term.realize_func]
        congr 1
        exact Subsingleton.elim _ _
      · unfold zeroValue
        have he : resultSort (zeroSymbol (E := E) (resultSort f)) = resultSort f := by
          cases resultSort f <;> rfl
        have hzero := laws.func (zeroSymbol (E := E) (resultSort f)) Fin.elim0 (fun i => i.elim0)
        rw [he] at hzero
        exact hzero

private theorem atomicSorting (hEnv : UniformNormalizedElimination.NativeEnvelopes E) :
    ExpandedRawLogic.AtomicSorting (HenselianTheory.expanded E) := by
  classical
  intro I s n sn φ hφ
  let sorts := Sum.elim s sn
  have sorted (t : (Expanded E).Term (I ⊕ Fin n)) := sortedTerm_sort sorts t
  have realize (M : Type) [(Expanded E).Structure M] (hM : M ⊨ HenselianTheory.expanded E)
      (v : I → M) (x : Fin n → M) (hv : ∀ i, tagEval (E := E) (s i) (v i))
      (hx : ∀ i, tagEval (E := E) (sn i) (x i)) (t : (Expanded E).Term (I ⊕ Fin n)) :=
    sortedTerm_realize (sortLaws hEnv hM) sorts (Sum.elim v x)
      (by rintro (i | i); exacts [hv i, hx i]) t
  cases hφ with
  | equal t u =>
    by_cases h : tag sorts t = tag sorts u
    · refine ⟨.equal (sortedTerm sorts t) (sortedTerm sorts u), .of_isAtomic (.equal _ _),
        .equal ((sorted t).trans (congrArg some h)) (sorted u), ?_⟩
      intro M _ hM v x hv hx
      change _ ↔ (sortedTerm sorts t).realize _ = (sortedTerm sorts u).realize _
      rw [(realize M hM v x hv hx t).1, (realize M hM v x hv hx u).1]
      rfl
    · refine ⟨⊥, .falsum, .falsum _, ?_⟩
      intro M _ hM v x hv hx
      refine ⟨fun he => h ?_, False.elim⟩
      have ht := (realize M hM v x hv hx t).2
      rw [show t.realize (Sum.elim v x) = u.realize (Sum.elim v x) from he] at ht
      exact (sortLaws hEnv hM).unique ht (realize M hM v x hv hx u).2
  | rel r ts =>
    by_cases h : ∀ i, tag sorts (ts i) = relationSort r i
    · refine ⟨.rel r (fun i => sortedTerm sorts (ts i)), .of_isAtomic (.rel _ _),
        .rel r _ (fun i => (sorted (ts i)).trans (congrArg some (h i))), ?_⟩
      intro M _ hM v x hv hx
      change _ ↔ Structure.RelMap r (fun i => (sortedTerm sorts (ts i)).realize (Sum.elim v x))
      rw [show (fun i => (sortedTerm sorts (ts i)).realize (Sum.elim v x)) =
        (fun i => (ts i).realize (Sum.elim v x)) from funext (fun i => (realize M hM v x hv hx (ts i)).1)]
      rfl
    · refine ⟨⊥, .falsum, .falsum _, ?_⟩
      intro M _ hM v x hv hx
      refine ⟨fun hr => h ?_, False.elim⟩
      intro i
      have laws := sortLaws hEnv hM
      exact laws.unique (realize M hM v x hv hx (ts i)).2 (laws.rel r _ hr i)

end FieldQE

/-- Raw field quantifier elimination with the constants of the base named. -/
theorem fact31Raw : Fact31Raw := by
  classical
  intro C _ E S sS hS I sI n sn φ
  let hEnv := UniformNormalizedElimination.nativeEnvelopes E
  let hEarlier := EnvelopeUniformity.earlierPreparation
  let hNormal := HenselianElimination.rvLiteralNormalForm_of_nativeEnvelopes hEnv
  let φ' := BoundedFormula.constantsVarsEquiv φ
  have hQE : ∃ θ, ExpandedLogic.IsVFQF θ ∧ ExpandedLogic.WellSorted (Sum.elim sS sI) sn θ ∧
      ExpandedRawLogic.Equivalent (HenselianTheory.expanded E) (Sum.elim sS sI) sn φ' θ := by
    by_cases hRel : E.IsRelational
    · exact @HenselianRelationalSorting.eliminate E hRel _ _ hEarlier hEnv hNormal _ sn φ'
    · exact ExpandedRawLogic.eliminate (HenselianTheory.expanded E)
        (HenselianNativeSyntax.sortCover E hEnv) (FieldQE.atomicSorting hEnv)
        (HenselianElimination.hasVFQE E hEarlier hEnv hNormal) _ φ' sn
  obtain ⟨θ, hqθ, hsθ, heθ⟩ := hQE
  let ψ : (Expanded E)[[(S : Set C)]].BoundedFormula I n :=
    BoundedFormula.constantsVarsEquiv.symm θ
  have hopen : BoundedFormula.constantsVarsEquiv ψ = θ := Equiv.apply_symm_apply _ _
  refine ⟨ψ, by simpa only [NamedLogic.IsVFQF, hopen] using hqθ,
    by simpa only [NamedLogic.WellSorted, hopen] using hsθ, ?_⟩
  intro M _ _ _ hM v x hv hx
  have hExpanded : M ⊨ HenselianTheory.expanded E :=
    (LHom.onTheory_model _ _).mp ⟨fun σ hσ => hM.realize_of_mem σ (Or.inl hσ)⟩
  let z := Sum.elim (fun b : (S : Set C) => ((Expanded E).con b : M)) v
  have hz : ∀ i, ExpandedLogic.tagEval (E := E) (Sum.elim sS sI i) (z i) := by
    rintro (b | i)
    · exact NamedLogic.named_sorts E S sS hS M hM b
    · exact hv i
  have hleft := BoundedFormula.realize_constantsVarsEquiv (φ := φ) (v := v) (xs := x)
  have hright := BoundedFormula.realize_constantsVarsEquiv (φ := ψ) (v := v) (xs := x)
  rw [hopen] at hright
  exact hleft.symm.trans ((heθ M hExpanded z x hz hx).trans hright)

end SpecializingHK.PaperII.Section3
