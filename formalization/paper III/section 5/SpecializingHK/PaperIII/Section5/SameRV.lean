import SpecializingHK.PaperIII.Section5.Basic

/-!
# Paper III, Section 5: substructures with the same `RV` part

Step 4 of the proof of Proposition 5.1 compares two models of `HEN₀` whose sorts `RV` are
identified. Here both are substructures `A`, `B` of one `L_RV`-structure `V` with the same elements
of sort `RV`. A formula without quantifiers of sort `VF` (special-transformations' `IsVFQF`: every
quantifier is `∀ z, z ∈ RV → ψ`) has the same truth value in `A` and in `B` at assignments with
the same values in `V`: its atoms are computed in `V`, and its quantifiers range over the common
`RV` part.

The formulas are those of `L_RV ⊕ ∅` (special-transformations' `Expanded` with the empty
expansion), the form in which its elimination of `VF`-quantifiers returns them; an
`L_RV`-structure is an `L_RV ⊕ ∅`-structure through `emptyExpandedStructure`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section6

namespace SpecializingHK.PaperIII.Section5

/-- The empty expansion of `L_RV`. -/
abbrev EmptyLang : _root_.FirstOrder.Language.{0, 0} := FirstOrder.Language.empty

/-- An `L_RV`-structure as an `L_RV ⊕ ∅`-structure. -/
@[instance_reducible]
def emptyExpandedStructure (K : Type) [LRV.Structure K] :
    (RVTermSupport.Expanded EmptyLang).Structure K :=
  @FirstOrder.Language.sumStructure LRV EmptyLang K _ Language.emptyStructure

private def emptyExpandedSubtype {V : Type} [LRV.Structure V] (A : LRV.Substructure V) :
    @Language.Embedding (RVTermSupport.Expanded EmptyLang) A V
      (emptyExpandedStructure A) (emptyExpandedStructure V) where
  toFun := Subtype.val
  inj' := Subtype.coe_injective
  map_fun' := by
    intro n f x
    cases f with
    | inl f => rfl
    | inr f => exact Empty.elim f
  map_rel' := by
    intro n r x
    cases r with
    | inl r => rfl
    | inr r => exact Empty.elim r

private theorem tagEval_rv_subtype {V : Type} [LRV.Structure V] (A : LRV.Substructure V)
    (a : A) :
    @ExpandedLogic.tagEval EmptyLang A (emptyExpandedStructure A) .rv a ↔ iRV (a : V) := by
  have htuple : (fun i => ((![a] : Fin 1 → A) i : V)) = ![(a : V)] := by
    funext i
    fin_cases i
    rfl
  change Structure.RelMap (L := LRV) Rel.memRV (fun i => ((![a] : Fin 1 → A) i : V)) ↔
    Structure.RelMap (L := LRV) Rel.memRV ![(a : V)]
  rw [htuple]

/-- **Same `RV` part.** Let `A` and `B` be substructures of an `L_RV`-structure `V` with the same
elements of sort `RV`. A `VF`-quantifier-free formula of `L_RV ⊕ ∅` has the same truth value in `A`
and in `B` (as `L_RV ⊕ ∅`-structures through `emptyExpandedStructure`) at assignments with the same
values in `V`. -/
theorem realize_iff_of_rv_eq {V : Type} [LRV.Structure V] (A B : LRV.Substructure V)
    (hAB : ∀ x : V, iRV x → (x ∈ A ↔ x ∈ B))
    {α : Type} {n : ℕ} (φ : (RVTermSupport.Expanded EmptyLang).BoundedFormula α n)
    (hφ : ExpandedLogic.IsVFQF φ) (v : α → A) (w : α → B) (hvw : ∀ a, (v a : V) = w a)
    (xs : Fin n → A) (ys : Fin n → B) (hxy : ∀ i, (xs i : V) = ys i) :
    @BoundedFormula.Realize _ A (emptyExpandedStructure A) _ _ φ v xs ↔
      @BoundedFormula.Realize _ B (emptyExpandedStructure B) _ _ φ w ys := by
  induction hφ with
  | falsum => rfl
  | atomic hAtom =>
      let : (RVTermSupport.Expanded EmptyLang).Structure A := emptyExpandedStructure A
      let : (RVTermSupport.Expanded EmptyLang).Structure B := emptyExpandedStructure B
      let : (RVTermSupport.Expanded EmptyLang).Structure V := emptyExpandedStructure V
      have hv : emptyExpandedSubtype A ∘ v = emptyExpandedSubtype B ∘ w := funext hvw
      have hx : emptyExpandedSubtype A ∘ xs = emptyExpandedSubtype B ∘ ys := funext hxy
      refine ((hAtom.isQF.realize_embedding (emptyExpandedSubtype A)).symm).trans ?_
      rw [hv, hx]
      exact hAtom.isQF.realize_embedding (emptyExpandedSubtype B)
  | imp _ _ ih₁ ih₂ =>
      exact imp_congr (ih₁ xs ys hxy) (ih₂ xs ys hxy)
  | @all_rv n φ _ ih =>
      rw [@ExpandedLogic.allSorted_realize EmptyLang α A (emptyExpandedStructure A) n .rv φ v xs,
        @ExpandedLogic.allSorted_realize EmptyLang α B (emptyExpandedStructure B) n .rv φ w ys]
      have hsnoc (a : A) (b : B) (hab : (a : V) = b) (i : Fin (n + 1)) :
          (Fin.snoc (α := fun _ => A) xs a i : V) = (Fin.snoc (α := fun _ => B) ys b i : B) := by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last] using hab
        · simpa only [Fin.snoc_castSucc] using hxy j
      constructor
      · intro h b hb
        have hbRV := (tagEval_rv_subtype B b).mp hb
        let a : A := ⟨b, (hAB b hbRV).mpr b.property⟩
        exact (ih (Fin.snoc xs a) (Fin.snoc ys b) (hsnoc a b rfl)).mp
          (h a ((tagEval_rv_subtype A a).mpr hbRV))
      · intro h a ha
        have haRV := (tagEval_rv_subtype A a).mp ha
        let b : B := ⟨a, (hAB a haRV).mp a.property⟩
        exact (ih (Fin.snoc xs a) (Fin.snoc ys b) (hsnoc a b rfl)).mpr
          (h b ((tagEval_rv_subtype B b).mpr haRV))

end SpecializingHK.PaperIII.Section5
