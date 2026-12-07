import SpecializingHK.PaperI.Section2.Setting
import Integration7.SmallDefinableClosures
import Section3.AclFieldImages
import «section 2».RVFibrePoints

/-! The extension of a base by a finite VF tuple in Paper I, §2.1. -/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open DiamondIntegral.Section2 (ParameterBase RVInfinity adjoinRV lemma_2_21 rvRawFibre
  rvRawFibre_definable rvRawFibre_isOpenDisc rvZero)

namespace SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- The substructure `S⟨a⟩` of Paper I, §2.1 has carrier `dcl(S ∪ range a)`. -/
noncomputable def dclSubstructure (hc : CanonicalStructure.IsCanonical (M := M))
    (S : Set M) {n : ℕ} (a : Fin n → M) : LRV.Substructure M :=
  definableClosureSubstructure hc (S ∪ Set.range a)

/-- The carrier of `S⟨a⟩` in Paper I, §2.1 is the set `dclWith S a`. -/
@[simp] theorem coe_dclSubstructure (hc : CanonicalStructure.IsCanonical (M := M))
    (S : Set M) {n : ℕ} (a : Fin n → M) :
    (dclSubstructure hc S a : Set M) = dclWith S a := rfl

/-- The closure `S⟨a⟩` of Paper I, §2.1 contains the old parameters and all tuple coordinates. -/
theorem subset_dclWith (S : Set M) {n : ℕ} (a : Fin n → M) :
    S ∪ Set.range a ⊆ dclWith S a :=
  subset_definableClosure _

/-- The definable closedness required for a base in Paper I, §2.1 follows from idempotence of
`dcl`. -/
theorem definableClosure_dclWith (S : Set M) {n : ℕ} (a : Fin n → M) :
    definableClosure (dclWith S a) = dclWith S a :=
  definableClosure_idempotent _

private theorem definableClosure_isVFGenerated (h00 : M ⊨ Axioms.ACVF00)
    (A : Set M) (hA : ∀ x ∈ A, iVF x) : IsVFGenerated (definableClosure A) := by
  intro t ht htRV
  let r : RVInfinity M := ⟨t, htRV⟩
  by_cases hr : r = rvZero M
  · have hzero : DefinableClosureAt A .vf iVFZero :=
      definableClosureAt_function_symbol A Fn.vfZero Fin.elim0 (fun i => i.elim0)
        (fun i => i.elim0)
    exact ⟨iVFZero, ⟨.vf, hzero⟩, hzero.algebraic.sorted,
      (RVCalc.rv_zero_eq hM).trans (congrArg Subtype.val hr).symm⟩
  obtain ⟨σ, htDef⟩ := ht
  have hs : σ = .rv := CanonicalStructure.sort_unique hM htDef.algebraic.sorted htRV
  subst σ
  -- An algebraic lift gives a finite definable set that meets the fibre.
  obtain ⟨x, hx⟩ := (rv_algebraicClosure_iff_lift h00 A hA r).mp htDef.algebraic
  obtain ⟨E, hE, hfin, hxE⟩ := (mem_vfAlgebraicClosureField A x.val).mp x.property
  let B : ParameterBase M := ⟨A, ∅⟩
  have hEB : GammaParameters.DefinableAtBase (adjoinRV B r) .vf E :=
    (GammaParameters.at_base_empty_iff (insert t A) .vf E).mpr (hE.mono (Set.subset_insert _ _))
  have hopen := rvRawFibre_isOpenDisc r hr
  have hne : (E ∩ rvRawFibre r).Nonempty :=
    ⟨x.val.val, hxE, x.val.property, congrArg Subtype.val hx⟩
  have hproper : E ∩ rvRawFibre r ⊂ rvRawFibre r :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_right,
      fun he => hopen.infinite (he ▸ hfin.inter_of_left _)⟩
  obtain ⟨y, hy, hyDef⟩ := lemma_2_21 h00 (adjoinRV B r) E (rvRawFibre r) hEB
    (rvRawFibre_definable B r) hopen.isBall hne hproper
  -- The RV parameter used to name the fibre is already definable over A.
  have hyA := (GammaParameters.dcl_base_empty_iff (insert t A) .vf y).mp hyDef
  refine ⟨y, ⟨.vf, hyA.eliminate_sorted_definable_params ?_⟩, hy.1, hy.2⟩
  intro b hb
  rcases Set.mem_insert_iff.mp hb with rfl | hb
  · exact ⟨.rv, htDef⟩
  · exact subset_definableClosure A hb

namespace PaperBase

private theorem dclWith_eq_vfFieldNames (S : PaperBase M) {n : ℕ} (a : Fin n → M) :
    dclWith (S.base : Set M) a =
      definableClosure (vfFieldNames S.fieldBase.field ∪ Set.range a) := by
  apply Set.Subset.antisymm
  · rintro x ⟨σ, hx⟩
    refine ⟨σ, hx.eliminate_sorted_definable_params ?_⟩
    rintro b (hb | hb)
    · obtain ⟨τ, hd⟩ := S.fieldBase.definable_over_fieldNames b hb
      exact ⟨τ, hd.mono Set.subset_union_left⟩
    · exact subset_definableClosure _ (Or.inr hb)
  · exact definableClosure_mono
      (Set.union_subset_union S.fieldBase.fieldNames_subset (Set.Subset.refl _))

/-- The VF-generation condition of Paper I, §2.1 holds for `S⟨a⟩` when all coordinates of `a`
lie in VF. Every RV point, including `∞`, is the leading term of a VF point of `S⟨a⟩`. -/
theorem dclWith_vfGenerated (S : PaperBase M) {n : ℕ} (a : Fin n → M)
    (ha : ∀ i, iVF (a i)) : IsVFGenerated (dclWith (S.base : Set M) a) := by
  rw [dclWith_eq_vfFieldNames S a]
  apply definableClosure_isVFGenerated S.model00
  rintro x (⟨b, _, rfl⟩ | ⟨i, rfl⟩)
  · exact b.property
  · exact ha i

/-- The closure `S⟨a⟩` of Paper I, §2.1 stays below the ambient cardinal `S.κ`. -/
theorem dclWith_small (S : PaperBase M) (hc : CanonicalStructure.IsCanonical (M := M))
    {n : ℕ} (a : Fin n → M) : Cardinal.mk (dclWith (S.base : Set M) a) < S.κ :=
  IntegrationInACVF.Section7.small_definable_closure hc S.uncountable _
    (small_union_range S.uncountable.le (S.base : Set M) S.small a)

/-- The inclusion `Γ(S) ⊆ Γ(S⟨a⟩)` preserves witnesses to nontriviality in Paper I, §2.1. -/
theorem valueGroup_subset_dclWith (S : PaperBase M) {n : ℕ} (a : Fin n → M) :
    valueGroup (S.base : Set M) ⊆ valueGroup (dclWith (S.base : Set M) a) := by
  rintro γ ⟨t, ht, hγ⟩
  exact ⟨t, subset_dclWith (S.base : Set M) a (Or.inl ht), hγ⟩

/-- The substructure `S⟨a⟩` of Paper I, §2.1 is VF-generated, definably closed, and has
nontrivial value group when `a` is a VF tuple. -/
theorem dclSubstructure_isBase (S : PaperBase M) (hc : CanonicalStructure.IsCanonical (M := M))
    {n : ℕ} (a : Fin n → M) (ha : ∀ i, iVF (a i)) :
    IsBase (dclSubstructure hc (S.base : Set M) a) where
  vfGenerated := S.dclWith_vfGenerated a ha
  dclClosed := (definableClosure_dclWith (S.base : Set M) a).le
  nontrivial := by
    obtain ⟨γ, hγ, hne⟩ := S.isBase.nontrivial
    exact ⟨γ, S.valueGroup_subset_dclWith a hγ, hne⟩

/-- Adjoining a VF tuple to a base gives the base `S⟨a⟩` of Paper I, §2.1 in the same
ambient model and at the same saturation cardinal. -/
noncomputable def extend (S : PaperBase M) (hc : CanonicalStructure.IsCanonical (M := M))
    {n : ℕ} (a : Fin n → M) (ha : ∀ i, iVF (a i)) : PaperBase M :=
  { S with
    base := dclSubstructure hc (S.base : Set M) a
    small := S.dclWith_small hc a
    isBase := S.dclSubstructure_isBase hc a ha }

/-- The carrier of the extended base in Paper I, §2.1 is `dcl(S ∪ range a)`. -/
@[simp] theorem coe_extend_base (S : PaperBase M) (hc : CanonicalStructure.IsCanonical (M := M))
    {n : ℕ} (a : Fin n → M) (ha : ∀ i, iVF (a i)) :
    ((S.extend hc a ha).base : Set M) = dclWith (S.base : Set M) a := rfl

/-- The finite VF extension `S⟨a⟩` in Paper I, §2.1 satisfies the paper's base conditions. -/
theorem extend_isBase (S : PaperBase M) (hc : CanonicalStructure.IsCanonical (M := M))
    {n : ℕ} (a : Fin n → M) (ha : ∀ i, iVF (a i)) : IsBase (S.extend hc a ha).base :=
  (S.extend hc a ha).isBase

/-- In Paper I, §2.1 the original base embeds by inclusion into `S⟨a⟩`. -/
theorem le_extend (S : PaperBase M) (hc : CanonicalStructure.IsCanonical (M := M))
    {n : ℕ} (a : Fin n → M) (ha : ∀ i, iVF (a i)) : S.base ≤ (S.extend hc a ha).base :=
  fun _ hx => subset_dclWith (S.base : Set M) a (Or.inl hx)

/-- In Paper I, §2.1 every coordinate of `a` belongs to `S⟨a⟩`. -/
theorem mem_extend (S : PaperBase M) (hc : CanonicalStructure.IsCanonical (M := M))
    {n : ℕ} (a : Fin n → M) (ha : ∀ i, iVF (a i)) (i : Fin n) : a i ∈ (S.extend hc a ha).base :=
  subset_dclWith (S.base : Set M) a (Or.inr (Set.mem_range_self i))

end PaperBase

end SpecializingHK.PaperI.Section2
