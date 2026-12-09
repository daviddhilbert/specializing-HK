import SpecializingHK.PaperII.Section3.Statements
import SpecializingHK.PaperII.Section3.FieldQE
import Section6.ExpandedRestriction
import Section6.FiniteSortContext

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section6

namespace SpecializingHK.PaperII.Section3

private theorem nameVFPoly {E : Language} {B X : Type} (sB : B → SortTag)
    {p : (Expanded E).Term (FiniteSortContext.VFPart sB ⊕ X)} (hp : IsVFPolyTerm p) :
    IsVFPoly sB ((p.relabel (Sum.map Subtype.val id)).varsToConstants) := by
  induction hp with
  | var a =>
    rcases a with b | i
    · exact .const b.val b.property
    · exact .var i
  | func f hf ts _ ih => exact .func f hf _ ih

private theorem realize_namedRV {E : Language} {B X M : Type} (sB : B → SortTag)
    [(Expanded E).Structure M] [(Expanded E)[[B]].Structure M]
    [((Expanded E).lhomWithConstants B).IsExpansionOn M]
    (p : (Expanded E).Term (FiniteSortContext.VFPart sB ⊕ X)) (x : X → M) :
    (rvTerm ((p.relabel (Sum.map Subtype.val id)).varsToConstants)).realize x =
      (rvTermE p).realize (Sum.elim (fun b : FiniteSortContext.VFPart sB =>
        ((Expanded E).con b.val : M)) x) := by
  have hterm : ((rvTermE p).relabel (Sum.map Subtype.val id)).varsToConstants =
      rvTerm ((p.relabel (Sum.map Subtype.val id)).varsToConstants) := by
    simp only [rvTermE, Term.relabel, Term.varsToConstants, rvTerm]
    congr 1
    funext i
    simp only [Matrix.cons_val_fin_one]
  rw [← hterm, Term.realize_varsToConstants, Term.realize_relabel, Sum.elim_comp_map,
    Function.comp_id]
  rfl

/-- The normal form yields Proposition 3.2 over a named base. -/
theorem prop32_of_normalForm (h : NormalFormVFQF) : Prop32 := by
  intro C _ E S sS hS n m χ
  let B := ↥(S : Set C)
  let sI : Fin n ⊕ Fin m → SortTag := Sum.elim (fun _ => .vf) (fun _ => .rv)
  obtain ⟨θ, hqθ, hsθ, heθ⟩ := fact31Raw E S sS hS _ sI 0 Fin.elim0 χ
  let V := FiniteSortContext.VFPart sS
  let U := FiniteSortContext.RVPart sS
  let A := V ⊕ Fin n
  let R := U ⊕ Fin m
  let e : B ⊕ (Fin n ⊕ Fin m) ≃ A ⊕ R :=
    ((FiniteSortContext.partition sS).sumCongr (Equiv.refl _)).trans
      (Equiv.sumSumSumComm V U (Fin n) (Fin m))
  let splitSort : A ⊕ R → SortTag := Sum.elim (fun _ => .vf) (fun _ => .rv)
  have heSort : ∀ i, splitSort (e i) = Sum.elim sS sI i := by
    intro i
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    rw [Equiv.apply_symm_apply]
    rcases j with (b | i) | (b | j)
    · exact b.property.symm
    · rfl
    · exact b.property.symm
    · rfl
  let φ : (Expanded E).Formula (A ⊕ R) :=
    BoundedFormula.relabelEquiv e (BoundedFormula.constantsVarsEquiv θ)
  obtain ⟨r, p, η, hp, hqη, hsη, heη⟩ := h E φ
    (ExpandedRenaming.isVFQF e _ hqθ)
    (ExpandedRenaming.wellSorted e _ splitSort heSort Fin.elim0 _ hsθ)
  let P : Fin r → (Expanded E)[[B]].Term (Fin n) := fun i =>
    ((p i).relabel (Sum.map Subtype.val id)).varsToConstants
  -- Return the RV parameters to the named language and put the new coordinates first.
  let rvVar : R ⊕ Fin r → B ⊕ (Fin r ⊕ Fin m)
    | .inl (.inl b) => .inl b.val
    | .inl (.inr j) => .inr (.inr j)
    | .inr i => .inr (.inl i)
  have hrvVar : ∀ j, Sum.elim sS (fun _ => SortTag.rv) (rvVar j) = SortTag.rv := by
    rintro ((b | j) | i)
    · exact b.property
    · rfl
    · rfl
  let ψ : (Expanded E)[[B]].Formula (Fin r ⊕ Fin m) :=
    BoundedFormula.constantsVarsEquiv.symm (ExpandedFreeRenaming.rename rvVar η)
  have hopen : BoundedFormula.constantsVarsEquiv ψ = ExpandedFreeRenaming.rename rvVar η :=
    Equiv.apply_symm_apply _ _
  refine ⟨r, P, ψ, fun i => nameVFPoly sS (hp i), ?_, ?_, ?_⟩
  · simpa only [NamedLogic.IsVFQF, hopen] using ExpandedFreeRenaming.isVFQF rvVar η hqη
  · simpa only [NamedLogic.WellSorted, hopen] using
      ExpandedFreeRenaming.wellSorted rvVar (fun _ => .rv) _ hrvVar Fin.elim0 η hsη
  intro M _ _ _ hM x t hx ht
  have hExpanded : M ⊨ HenselianTheory.expanded E :=
    (LHom.onTheory_model _ _).mp ⟨fun σ hσ => hM.realize_of_mem σ (Or.inl hσ)⟩
  let c : B → M := fun b => ((Expanded E).con b : M)
  have hc : ∀ b, ExpandedLogic.tagEval (E := E) (sS b) (c b) :=
    NamedLogic.named_sorts E S sS hS M hM
  let a : A → M := Sum.elim (fun b : V => c b.val) x
  let u : R → M := Sum.elim (fun b : U => c b.val) t
  have ha : ∀ i, ExpandedLogic.tagEval (E := E) .vf (a i) := by
    rintro (b | i)
    · change ExpandedLogic.tagEval (E := E) .vf (c b.val)
      simpa only [b.property] using hc b.val
    · exact hx i
  have hu : ∀ j, ExpandedLogic.tagEval (E := E) .rv (u j) := by
    rintro (b | j)
    · change ExpandedLogic.tagEval (E := E) .rv (c b.val)
      simpa only [b.property] using hc b.val
    · exact ht j
  have hinput : Sum.elim a u ∘ e = Sum.elim c (Sum.elim x t) := by
    funext i
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    rcases j with (_ | _) | (_ | _) <;> rfl
  have hχθ : χ.Realize (Sum.elim x t) ↔ Formula.Realize θ (Sum.elim x t) := by
    refine heθ M hM _ default ?_ (fun i => i.elim0)
    rintro (i | j)
    · exact hx i
    · exact ht j
  have hθφ : Formula.Realize θ (Sum.elim x t) ↔ φ.Realize (Sum.elim a u) := by
    unfold Formula.Realize φ
    rw [BoundedFormula.realize_relabelEquiv, hinput]
    exact BoundedFormula.realize_constantsVarsEquiv.symm
  let v := Sum.elim (fun i => (rvTerm (P i)).realize x) t
  have houtput : Sum.elim c v ∘ rvVar =
      Sum.elim u (fun i => (rvTermE (p i)).realize a) := by
    funext j
    rcases j with (_ | _) | i
    · rfl
    · rfl
    · exact realize_namedRV sS (p i) x
  have hηψ : η.Realize (Sum.elim u (fun i => (rvTermE (p i)).realize a)) ↔ ψ.Realize v := by
    have hclose := BoundedFormula.realize_constantsVarsEquiv (φ := ψ) (v := v)
      (xs := (default : Fin 0 → M))
    rw [hopen, ExpandedFreeRenaming.realize] at hclose
    change η.Realize (Sum.elim c v ∘ rvVar) ↔ ψ.Realize v at hclose
    rw [houtput] at hclose
    exact hclose
  exact hχθ.trans (hθφ.trans ((heη M hExpanded a u ha hu).trans hηψ))

end SpecializingHK.PaperII.Section3
