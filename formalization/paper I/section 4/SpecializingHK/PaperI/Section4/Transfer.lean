import SpecializingHK.PaperI.Section4.Families
import SpecializingHK.PaperI.Section4.VolEv
import Section3.Compactness

/-!
# Transfer from a pointed ambient model

The family conditions of Definition 4.3 and the dimension hypothesis of Corollary 4.16
are checked in the ambient model. Theorems 4.11 and 4.13 and Corollary 4.15 state their
class relations over the henselian base.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

section Formulas

variable {K : Type} [LRV.Structure K] {ϖ : K} {α β : Type}

private theorem holds_and (φ ψ : LRVpt.Formula α) (a : α → K) :
    Holds ϖ (φ ⊓ ψ) a ↔ Holds ϖ φ a ∧ Holds ϖ ψ a :=
  Formula.realize_inf

private theorem holds_imp (φ ψ : LRVpt.Formula α) (a : α → K) :
    Holds ϖ (φ.imp ψ) a ↔ (Holds ϖ φ a → Holds ϖ ψ a) :=
  Formula.realize_imp

private theorem holds_not (φ : LRVpt.Formula α) (a : α → K) :
    Holds ϖ (∼φ) a ↔ ¬ Holds ϖ φ a :=
  Formula.realize_not

private theorem holds_iInf {ι : Type} [Finite ι] (φ : ι → LRVpt.Formula α) (a : α → K) :
    Holds ϖ (Formula.iInf φ) a ↔ ∀ i, Holds ϖ (φ i) a :=
  Formula.realize_iInf

private theorem holds_iSup {ι : Type} [Finite ι] (φ : ι → LRVpt.Formula α) (a : α → K) :
    Holds ϖ (Formula.iSup φ) a ↔ ∃ i, Holds ϖ (φ i) a :=
  Formula.realize_iSup

private theorem holds_relabel (φ : LRVpt.Formula α) (g : α → β) (a : β → K) :
    Holds ϖ (φ.relabel g) a ↔ Holds ϖ φ (a ∘ g) :=
  Formula.realize_relabel

private theorem holds_iAlls [Finite β] (φ : LRVpt.Formula (α ⊕ β)) (a : α → K) :
    Holds ϖ (φ.iAlls β) a ↔ ∀ t : β → K, Holds ϖ φ (Sum.elim a t) :=
  Formula.realize_iAlls

private theorem holds_iExs [Finite β] (φ : LRVpt.Formula (α ⊕ β)) (a : α → K) :
    Holds ϖ (φ.iExs β) a ↔ ∃ t : β → K, Holds ϖ φ (Sum.elim a t) :=
  Formula.realize_iExs

private theorem holds_iExsUnique [Finite β] (φ : LRVpt.Formula (α ⊕ β)) (a : α → K) :
    Holds ϖ (φ.iExsUnique β) a ↔ ∃! t : β → K, Holds ϖ φ (Sum.elim a t) :=
  Formula.realize_iExsUnique

/-- Completeness of `ACVFpt` transfers universal truth of an `L_RV(ϖ)`-formula over a finite
variable type between any two models of `ACVFpt`. -/
theorem transfer_forall [Finite α] {M : Type} [LRV.Structure M] {ϖM : M}
    (hM : ModelsTheory ϖM ACVFpt) (hK : ModelsTheory ϖ ACVFpt) (φ : LRVpt.Formula α)
    (h : ∀ a, Holds ϖM φ a) : ∀ a, Holds ϖ φ a := by
  let σ : LRVpt.Sentence := ((φ.relabel Sum.inr).iAlls α)
  have realize (P : Type) [LRV.Structure P] (pt : P) :
      Models pt σ ↔ ∀ a, Holds pt φ a := by
    change Holds pt σ (default : Empty → P) ↔ _
    simp only [σ, holds_iAlls, holds_relabel, Sum.elim_comp_inr]
  exact (realize K ϖ).mp ((models_iff_of_ACVFpt hM hK σ).mp ((realize M ϖM).mpr h))

private def vfSorts {n : ℕ} (idx : Fin n → α) : LRVpt.Formula α :=
  Formula.iInf fun i => PtTerm.isVF (Term.var (idx i))

private def rvSorts {n : ℕ} (idx : Fin n → α) : LRVpt.Formula α :=
  Formula.iInf fun i => Relations.formula₁ (Sum.inl Rel.memRV) (Term.var (idx i))

private theorem holds_vfSorts {n : ℕ} (idx : Fin n → α) (a : α → K) :
    Holds ϖ (vfSorts idx) a ↔ ∀ i, iVF (a (idx i)) := by
  rw [vfSorts, holds_iInf]
  exact forall_congr' fun i => Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖ)
    (R := Sum.inl Rel.memVF) (t := Term.var (idx i)) (v := a)

private theorem holds_rvSorts {n : ℕ} (idx : Fin n → α) (a : α → K) :
    Holds ϖ (rvSorts idx) a ↔ ∀ i, iRV (a (idx i)) := by
  rw [rvSorts, holds_iInf]
  exact forall_congr' fun i => Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖ)
    (R := Sum.inl Rel.memRV) (t := Term.var (idx i)) (v := a)

private def ptValue (ϖ : K) (a : α → K) (t : LRVpt.Term α) : K :=
  t.realize (M := Pointed K ϖ) (Section2.Pointed.mk ϖ ∘ a)

private theorem ptValue_var (a : α → K) (i : α) :
    ptValue ϖ a (Term.var i) = a i :=
  rfl

private theorem ptValue_rvZero (a : α → K) : ptValue ϖ a PtTerm.rvZero = iRVZero := by
  change Structure.funMap (L := LRV) (M := K) Fn.rvZero _ = (iRVZero : K)
  exact congrArg (Structure.funMap (L := LRV) Fn.rvZero) (Subsingleton.elim _ _)

private theorem ptValue_rvOne (a : α → K) : ptValue ϖ a PtTerm.rvOne = iRVOne := by
  change Structure.funMap (L := LRV) (M := K) Fn.rvOne _ = (iRVOne : K)
  exact congrArg (Structure.funMap (L := LRV) Fn.rvOne) (Subsingleton.elim _ _)

private theorem ptValue_rv (a : α → K) (x : LRVpt.Term α) :
    ptValue ϖ a (PtTerm.rv x) = iRv (ptValue ϖ a x) :=
  Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvMap) (t := x)
    (v := Section2.Pointed.mk ϖ ∘ a)

private theorem ptValue_vfSub (a : α → K) (x y : LRVpt.Term α) :
    ptValue ϖ a (PtTerm.vfSub x y) = iVFAdd (ptValue ϖ a x) (iVFNeg (ptValue ϖ a y)) := by
  let negY : LRVpt.Term α := Term.func (Sum.inl Fn.vfNeg) ![y]
  have hneg : ptValue ϖ a negY = iVFNeg (ptValue ϖ a y) :=
    Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.vfNeg) (t := y)
      (v := Section2.Pointed.mk ϖ ∘ a)
  calc
    ptValue ϖ a (PtTerm.vfSub x y) = iVFAdd (ptValue ϖ a x) (ptValue ϖ a negY) :=
      Term.realize_functions_apply₂ (L := LRVpt) (f := Sum.inl Fn.vfAdd) (t₁ := x) (t₂ := negY)
        (v := Section2.Pointed.mk ϖ ∘ a)
    _ = _ := congrArg (iVFAdd (ptValue ϖ a x)) hneg

private theorem holds_le (x y : LRVpt.Term α) (a : α → K) :
    Holds ϖ (PtTerm.le x y) a ↔ iLe (ptValue ϖ a x) (ptValue ϖ a y) :=
  Formula.realize_rel₂ (L := LRVpt) (M := Pointed K ϖ) (R := Sum.inl Rel.rvLe)
    (v := Section2.Pointed.mk ϖ ∘ a)

private theorem holds_eq (x y : LRVpt.Term α) (a : α → K) :
    Holds ϖ (x.equal y) a ↔ ptValue ϖ a x = ptValue ϖ a y :=
  Formula.realize_equal (M := Pointed K ϖ) (x := Section2.Pointed.mk ϖ ∘ a)

private theorem holds_rvEqZero (x : LRVpt.Term α) (a : α → K) :
    Holds ϖ ((PtTerm.rv x).equal PtTerm.rvZero) a ↔
      iRv (ptValue ϖ a x) = iRVZero := by
  rw [holds_eq, ptValue_rv, ptValue_rvZero]

private def sortedFormula (p q : ℕ) : LRVpt.Formula (Fin p ⊕ Fin q) :=
  vfSorts Sum.inl ⊓ rvSorts Sum.inr

private theorem holds_sortedFormula {p q : ℕ} (a : Fin p ⊕ Fin q → K) :
    Holds ϖ (sortedFormula p q) a ↔ IsSorted a := by
  rw [sortedFormula, holds_and, holds_vfSorts, holds_rvSorts, IsSorted]

private theorem holds_varEq (i j : α) (a : α → K) :
    Holds ϖ ((Term.var i).equal (Term.var j)) a ↔ a i = a j :=
  Formula.realize_equal (M := Pointed K ϖ)

private theorem holds_varEqRVZero (i : α) (a : α → K) :
    Holds ϖ ((Term.var i).equal PtTerm.rvZero) a ↔ a i = iRVZero := by
  rw [holds_eq, ptValue_var, ptValue_rvZero]

/-- A graph on a sorted domain has exactly one RV-sorted output, with finite RV coordinates. -/
private def rvMapLaw {n : ℕ} (graph : LRVpt.Formula (α ⊕ Fin n)) : LRVpt.Formula α :=
  let output := rvSorts Sum.inr ⊓ graph
  output.iExsUnique (Fin n) ⊓
    (output.imp (Formula.iInf fun i : Fin n =>
      ∼ ((Term.var (Sum.inr i)).equal PtTerm.rvZero))).iAlls (Fin n)

private theorem holds_rvMapLaw {n : ℕ} (graph : LRVpt.Formula (α ⊕ Fin n)) (a : α → K) :
    Holds ϖ (rvMapLaw graph) a ↔
      (∃! t : Fin n → K, (∀ i, iRV (t i)) ∧ Holds ϖ graph (Sum.elim a t)) ∧
      ∀ t : Fin n → K, (∀ i, iRV (t i)) → Holds ϖ graph (Sum.elim a t) →
        ∀ i, t i ≠ iRVZero := by
  simp only [rvMapLaw, holds_and, holds_iExsUnique, holds_iAlls, holds_imp, holds_rvSorts,
    holds_iInf, holds_not, holds_varEqRVZero, Sum.elim_inr, and_imp]

private theorem holds_presLaw (graph : LRVpt.Formula (α ⊕ Fin 1)) (a : α → K) :
    Holds ϖ (rvMapLaw graph) a ↔
      (∃! t : K, iRV t ∧ Holds ϖ graph (Sum.elim a (fun _ => t))) ∧
      ∀ t : K, iRV t → Holds ϖ graph (Sum.elim a (fun _ => t)) → t ≠ iRVZero := by
  rw [holds_rvMapLaw]
  let e : K ≃ (Fin 1 → K) := (Equiv.funUnique (Fin 1) K).symm
  have he (t : K) : e t = fun _ => t := rfl
  rw [← e.existsUnique_congr_right, ← e.forall_congr_right]
  simp only [he, forall_const]

private def familyLaws [Finite β] (B : LRVpt.Formula α)
    (dom law : LRVpt.Formula (α ⊕ β)) : LRVpt.Formula α :=
  (dom.imp (B.relabel Sum.inl)).iAlls β ⊓ (B.imp ((dom.imp law).iAlls β))

private theorem holds_familyLaws [Finite β] (B : LRVpt.Formula α)
    (dom law : LRVpt.Formula (α ⊕ β)) (a : α → K) :
    Holds ϖ (familyLaws B dom law) a ↔
      (∀ x, Holds ϖ dom (Sum.elim a x) → Holds ϖ B a) ∧
      (Holds ϖ B a → ∀ x, Holds ϖ dom (Sum.elim a x) → Holds ϖ law (Sum.elim a x)) := by
  simp only [familyLaws, holds_and, holds_iAlls, holds_imp, holds_relabel, Sum.elim_comp_inl]

end Formulas

/-! ## Uniform finite fibres -/

section FiniteFibres

variable {α β : Type} [Finite β]
variable {K : Type} [LRV.Structure K] {ϖ : K}

/-- The fibre given by `φ(a, -)` contains at least `n + 1` distinct tuples. -/
private def hasMore (φ : LRVpt.Formula (α ⊕ β)) (n : ℕ) : LRVpt.Formula α :=
  let coord (i : Fin (n + 1)) (j : β) : LRVpt.Term (α ⊕ (Fin (n + 1) × β)) :=
    Term.var (Sum.inr (i, j))
  ((Formula.iInf fun ij : {ij : Fin (n + 1) × Fin (n + 1) // ij.1 ≠ ij.2} =>
      Formula.iSup fun j => ∼ ((coord ij.val.1 j).equal (coord ij.val.2 j))) ⊓
    (Formula.iInf fun i : Fin (n + 1) => φ.relabel (Sum.map id (fun j => (i, j))))).iExs _

private theorem holds_hasMore (φ : LRVpt.Formula (α ⊕ β)) (n : ℕ) (a : α → K) :
    Holds ϖ (hasMore φ n) a ↔
      ∃ f : Fin (n + 1) → β → K, Function.Injective f ∧
        ∀ i, Holds ϖ φ (Sum.elim a (f i)) := by
  classical
  simp only [hasMore, holds_iExs, holds_and, holds_iInf, holds_iSup, holds_not, holds_varEq,
    Sum.elim_inr, holds_relabel]
  constructor
  · rintro ⟨u, hu, hf⟩
    refine ⟨fun i j => u (i, j), ?_, ?_⟩
    · intro i j eq
      by_contra ne
      obtain ⟨l, hl⟩ := hu ⟨(i, j), ne⟩
      exact hl (congrFun eq l)
    · intro i
      have he : Sum.elim a u ∘ Sum.map id (fun j => (i, j)) =
          Sum.elim a (fun j => u (i, j)) := by
        funext x
        cases x <;> rfl
      exact he ▸ hf i
  · rintro ⟨f, hf, hφ⟩
    refine ⟨fun ij => f ij.1 ij.2, ?_, ?_⟩
    · rintro ⟨⟨i, j⟩, hij⟩
      by_contra! he
      exact hij (hf (funext he))
    · intro i
      have he : Sum.elim a (fun ij : Fin (n + 1) × β => f ij.1 ij.2) ∘
          Sum.map id (fun j => (i, j)) = Sum.elim a (f i) := by
        funext x
        cases x <;> rfl
      exact he.symm ▸ hφ i

private theorem holds_fibreBound (φ : LRVpt.Formula (α ⊕ β)) (n : ℕ) (a : α → K) :
    Holds ϖ (∼ (hasMore φ n)) a ↔
      {u | Holds ϖ φ (Sum.elim a u)}.Finite ∧ {u | Holds ϖ φ (Sum.elim a u)}.ncard ≤ n := by
  let S := {u | Holds ϖ φ (Sum.elim a u)}
  have hcard : Holds ϖ (hasMore φ n) a ↔ ((n + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    rw [holds_hasMore, Set.le_encard_iff_exists_fin_injective]
    simp only [S, Set.mem_ofPred_eq, and_comm]
  rw [holds_not, hcard, ENat.natCast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top n), not_lt,
    Set.encard_le_coe_iff_finite_ncard_le]

/-- Regard the distinguished constant as a single parameter for unpointed saturation. -/
private def formulaWithPoint {d : ℕ} (φ : LRVpt.Formula (Fin d)) : LRV.BoundedFormula Unit d :=
  (BoundedFormula.constantsVarsEquiv φ).relabel (Sum.elim Sum.inl Sum.inr)

private theorem realize_formulaWithPoint {d : ℕ} (φ : LRVpt.Formula (Fin d)) (a : Fin d → K) :
    (formulaWithPoint φ).Realize (fun _ => ϖ) a ↔ Holds ϖ φ a := by
  have h := BoundedFormula.realize_constantsVarsEquiv (M := Pointed K ϖ)
    (φ := φ) (v := a) (xs := default)
  change (BoundedFormula.constantsVarsEquiv φ).Realize (Sum.elim (fun _ => ϖ) a) default ↔ _ at h
  have hx : a ∘ (Fin.natAdd d : Fin 0 → Fin (d + 0)) = default := Subsingleton.elim _ _
  have hargs : Sum.elim (fun _ : Unit => ϖ) (a ∘ Fin.castAdd 0) ∘ Sum.elim Sum.inl Sum.inr =
      Sum.elim (fun _ => ϖ) a := by
    funext z
    cases z <;> rfl
  rw [formulaWithPoint, BoundedFormula.realize_relabel, hargs, hx]
  exact h

variable [Finite α]

private theorem uniform_fibre_bound {κ : Cardinal} (hκ : 1 < κ) (hsat : Saturated K κ)
    (guard : LRVpt.Formula α) (φ : LRVpt.Formula (α ⊕ β))
    (hfinite : ∀ a, Holds ϖ guard a → {u | Holds ϖ φ (Sum.elim a u)}.Finite) :
    ∃ n : ℕ, ∀ a, Holds ϖ guard a → Holds ϖ (∼ (hasMore φ n)) a := by
  classical
  let _ := Fintype.ofFinite α
  let e := Fintype.equivFin α
  let θ := formulaWithPoint (guard.relabel e)
  let bound (n : ℕ) := formulaWithPoint (Formula.relabel e (∼ (hasMore φ n)))
  have hθ (x : Fin (Fintype.card α) → K) :
      θ.Realize (fun _ => ϖ) x ↔ Holds ϖ guard (x ∘ e) :=
    (realize_formulaWithPoint _ _).trans Formula.realize_relabel
  have hbound (n : ℕ) (x : Fin (Fintype.card α) → K) :
      (bound n).Realize (fun _ => ϖ) x ↔ Holds ϖ (∼ (hasMore φ n)) (x ∘ e) :=
    (realize_formulaWithPoint _ _).trans Formula.realize_relabel
  have hunit : Cardinal.mk Unit < κ := by simpa using hκ
  obtain ⟨F, hF, hcover⟩ := hsat.finite_subcover (fun _ => ϖ) hunit θ (Set.range bound) (by
    intro x hx
    let S := {u | Holds ϖ φ (Sum.elim (x ∘ e) u)}
    exact ⟨bound S.ncard, Set.mem_range_self _,
      (hbound _ _).mpr ((holds_fibreBound _ _ _).mpr ⟨hfinite _ ((hθ _).mp hx), le_rfl⟩)⟩)
  choose index hindex using fun f : F => hF f f.property
  refine ⟨Finset.univ.sup index, fun a ha => ?_⟩
  let x := a ∘ e.symm
  have hxa : x ∘ e = a := funext fun i => congrArg a (e.symm_apply_apply i)
  obtain ⟨f, hf, hfx⟩ := hcover x ((hθ _).mpr (hxa.symm ▸ ha))
  let f' : F := ⟨f, hf⟩
  have hb := (hbound (index f') x).mp (hindex f' ▸ hfx)
  rw [hxa] at hb
  obtain ⟨hfin, hn⟩ := (holds_fibreBound _ _ _).mp hb
  exact (holds_fibreBound _ _ _).mpr ⟨hfin, hn.trans (Finset.le_sup (Finset.mem_univ f'))⟩

private theorem transfer_finite_fibres {M : Type} [LRV.Structure M] {ϖM : M}
    {κ : Cardinal} (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖM ACVFpt) (hK : ModelsTheory ϖ ACVFpt)
    (guard : LRVpt.Formula α) (φ : LRVpt.Formula (α ⊕ β))
    (h : ∀ a, Holds ϖM guard a → {u | Holds ϖM φ (Sum.elim a u)}.Finite) :
    ∀ a, Holds ϖ guard a → {u | Holds ϖ φ (Sum.elim a u)}.Finite := by
  obtain ⟨n, hn⟩ := uniform_fibre_bound hκ hsat guard φ h
  have hbound := transfer_forall hM hK (guard.imp (∼ (hasMore φ n))) (fun a =>
    Formula.realize_imp.mpr (hn a))
  exact fun a ha => ((holds_fibreBound _ _ _).mp (Formula.realize_imp.mp (hbound a) ha)).1

end FiniteFibres

/-! ## Definition 4.3 -/

section Families

variable {p q k : ℕ} {K : Type} [LRV.Structure K] {ϖ : K}
variable (B : LRVpt.Formula (Fin p ⊕ Fin q))

/-- The formula asserting that a parameter tuple is sorted and satisfies `B`. -/
def familyBase : LRVpt.Formula (Fin p ⊕ Fin q) :=
  sortedFormula p q ⊓ B

theorem holds_familyBase (s : Fin p ⊕ Fin q → K) :
    Holds ϖ (familyBase B) s ↔ IsSorted s ∧ Holds ϖ B s := by
  rw [familyBase, holds_and, holds_sortedFormula]

private def rvFamilyLaws (U : RVCode p q k) : LRVpt.Formula (Fin p ⊕ Fin q) :=
  (sortedFormula p q).imp (familyLaws B (rvSorts Sum.inr ⊓ U.dom)
    (rvMapLaw U.graph ⊓ Formula.iInf fun j => rvMapLaw (U.form.pres j).graph))

private def rvFibreGuard : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ Fin k) :=
  (familyBase B).relabel Sum.inl ⊓ rvSorts Sum.inr

private def rvFibre (U : RVCode p q k) : LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ Fin k) ⊕ Fin U.m) :=
  let domIndex := Sum.map Sum.inl id
  let graphIndex := Sum.elim domIndex (Sum.inl ∘ Sum.inr)
  rvSorts Sum.inr ⊓ U.dom.relabel domIndex ⊓ U.graph.relabel graphIndex

private theorem rvFamily_iff (U : RVCode p q k) :
    U.IsFamily B ϖ ↔
      (∀ s, Holds ϖ (rvFamilyLaws B U) s) ∧
      (∀ a, Holds ϖ (rvFibreGuard B) a → {u | Holds ϖ (rvFibre U) (Sum.elim a u)}.Finite) := by
  have guard (s : Fin p ⊕ Fin q → K) (t : Fin k → K) :
      Holds ϖ (rvFibreGuard B) (Sum.elim s t) ↔
        (IsSorted s ∧ Holds ϖ B s) ∧ ∀ i, iRV (t i) := by
    simp only [rvFibreGuard, holds_and, holds_relabel, Sum.elim_comp_inl, holds_familyBase,
      holds_rvSorts, Sum.elim_inr]
  have fibre (s : Fin p ⊕ Fin q → K) (t : Fin k → K) (u : Fin U.m → K) :
      Holds ϖ (rvFibre U) (Sum.elim (Sum.elim s t) u) ↔
        (∀ j, iRV (u j)) ∧ Holds ϖ U.dom (Sum.elim s u) ∧
          Holds ϖ U.graph (Sum.elim (Sum.elim s u) t) := by
    have he : Sum.elim (Sum.elim s t) u ∘ Sum.map Sum.inl id = Sum.elim s u := by
      funext i
      cases i <;> rfl
    have he' : Sum.elim (Sum.elim s t) u ∘
        Sum.elim (Sum.map Sum.inl id) (Sum.inl ∘ Sum.inr) = Sum.elim (Sum.elim s u) t := by
      funext i
      rcases i with (i | i) | i <;> rfl
    simp only [rvFibre, holds_and, holds_relabel, holds_rvSorts, Sum.elim_inr, he, he', and_assoc]
  simp only [rvFamilyLaws, holds_imp, holds_sortedFormula, holds_familyLaws, holds_and,
    holds_rvSorts, Sum.elim_inr, and_imp, holds_iInf, holds_presLaw]
  simp only [holds_rvMapLaw]
  constructor
  · intro h
    refine ⟨fun s hs => ⟨(h s hs).1, fun hB u hu hd => ?_⟩, ?_⟩
    · exact ⟨((h s hs).2 hB).1 u hu hd, fun j => ((h s hs).2 hB).2.2 j u hu hd⟩
    · intro a ha
      rw [← Sum.elim_comp_inl_inr a] at ha ⊢
      obtain ⟨⟨hs, hB⟩, ht⟩ := (guard _ _).mp ha
      simpa only [fibre] using ((h _ hs).2 hB).2.1 _ ht
  · rintro ⟨hlaws, hfinite⟩ s hs
    refine ⟨(hlaws s hs).1, fun hB => ⟨?_, ?_, ?_⟩⟩
    · exact fun u hu hd => ((hlaws s hs).2 hB u hu hd).1
    · intro t ht
      simpa only [fibre] using hfinite _ ((guard s t).mpr ⟨⟨hs, hB⟩, ht⟩)
    · exact fun j u hu hd => ((hlaws s hs).2 hB u hu hd).2 j

private def vfFamilyLaws (A : VFCode p q k) : LRVpt.Formula (Fin p ⊕ Fin q) :=
  (sortedFormula p q).imp (familyLaws B ((sortedFormula k A.m).relabel Sum.inr ⊓ A.dom)
    (Formula.iInf fun j => rvMapLaw (A.form.pres j).graph))

private def vfFibreGuard : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ Fin k) :=
  (familyBase B).relabel Sum.inl ⊓ vfSorts Sum.inr

private def vfFibre (A : VFCode p q k) : LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ Fin k) ⊕ Fin A.m) :=
  rvSorts Sum.inr ⊓ A.dom.relabel (Equiv.sumAssoc _ _ _).symm

private theorem vfFamily_iff (A : VFCode p q k) :
    A.IsFamily B ϖ ↔
      (∀ s, Holds ϖ (vfFamilyLaws B A) s) ∧
      (∀ a, Holds ϖ (vfFibreGuard B) a → {t | Holds ϖ (vfFibre A) (Sum.elim a t)}.Finite) := by
  have guard (s : Fin p ⊕ Fin q → K) (x : Fin k → K) :
      Holds ϖ (vfFibreGuard B) (Sum.elim s x) ↔
        (IsSorted s ∧ Holds ϖ B s) ∧ ∀ i, iVF (x i) := by
    simp only [vfFibreGuard, holds_and, holds_relabel, Sum.elim_comp_inl, holds_familyBase,
      holds_vfSorts, Sum.elim_inr]
  have fibre (s : Fin p ⊕ Fin q → K) (x : Fin k → K) (t : Fin A.m → K) :
      Holds ϖ (vfFibre A) (Sum.elim (Sum.elim s x) t) ↔
        (∀ j, iRV (t j)) ∧ Holds ϖ A.dom (Sum.elim s (Sum.elim x t)) := by
    have he : Sum.elim (Sum.elim s x) t ∘ (Equiv.sumAssoc _ _ _).symm =
        Sum.elim s (Sum.elim x t) := by
      funext i
      rcases i with i | i | i <;> rfl
    simp only [vfFibre, holds_and, holds_relabel, holds_rvSorts, Sum.elim_inr, he]
  simp only [vfFamilyLaws, holds_imp, holds_sortedFormula, holds_familyLaws, holds_and,
    holds_relabel, Sum.elim_comp_inr, and_imp, holds_iInf, holds_presLaw]
  constructor
  · intro h
    refine ⟨fun s hs => ⟨(h s hs).1, fun hB x hx hd j => ((h s hs).2 hB).2 j x hx hd⟩, ?_⟩
    intro a ha
    rw [← Sum.elim_comp_inl_inr a] at ha ⊢
    obtain ⟨⟨hs, hB⟩, hx⟩ := (guard _ _).mp ha
    simpa only [fibre] using ((h _ hs).2 hB).1 _ hx
  · rintro ⟨hlaws, hfinite⟩ s hs
    refine ⟨(hlaws s hs).1, fun hB => ⟨?_, fun j x hx hd => (hlaws s hs).2 hB x hx hd j⟩⟩
    intro x hx
    simpa only [fibre] using hfinite _ ((guard s x).mpr ⟨⟨hs, hB⟩, hx⟩)

end Families

section FamilyTransfer

variable {p q k : ℕ} {M K : Type} [LRV.Structure M] [LRV.Structure K] {ϖM : M} {ϖK : K}
variable {κ : Cardinal}

/-- An RV family in a saturated pointed ambient model is a family in every pointed model. -/
theorem RVCode.IsFamily.transfer {U : RVCode p q k} {B : LRVpt.Formula (Fin p ⊕ Fin q)}
    (h : U.IsFamily B ϖM) (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖM ACVFpt) (hK : ModelsTheory ϖK ACVFpt) :
    U.IsFamily B ϖK := by
  obtain ⟨hlaws, hfinite⟩ := (rvFamily_iff B U).mp h
  exact (rvFamily_iff B U).mpr ⟨transfer_forall hM hK _ hlaws,
    transfer_finite_fibres hκ hsat hM hK _ _ hfinite⟩

/-- A VF family in a saturated pointed ambient model is a family in every pointed model. -/
theorem VFCode.IsFamily.transfer {A : VFCode p q k} {B : LRVpt.Formula (Fin p ⊕ Fin q)}
    (h : A.IsFamily B ϖM) (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖM ACVFpt) (hK : ModelsTheory ϖK ACVFpt) :
    A.IsFamily B ϖK := by
  obtain ⟨hlaws, hfinite⟩ := (vfFamily_iff B A).mp h
  exact (vfFamily_iff B A).mpr ⟨transfer_forall hM hK _ hlaws,
    transfer_finite_fibres hκ hsat hM hK _ _ hfinite⟩

/-- Transfer of Definition 4.3 with the quantifier-free codes of Convention 4.2. -/
theorem RVCode.PaperFamily.transfer {U : RVCode p q k} {B : LRVpt.Formula (Fin p ⊕ Fin q)}
    (h : U.PaperFamily B ϖM) (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖM ACVFpt) (hK : ModelsTheory ϖK ACVFpt) :
    U.PaperFamily B ϖK :=
  ⟨h.base_isQF, h.code_isQF, h.isFamily.transfer hκ hsat hM hK⟩

/-- Transfer of Definition 4.3 for VF, with the quantifier-free codes of Convention 4.2. -/
theorem VFCode.PaperFamily.transfer {A : VFCode p q k} {B : LRVpt.Formula (Fin p ⊕ Fin q)}
    (h : A.PaperFamily B ϖM) (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖM ACVFpt) (hK : ModelsTheory ϖK ACVFpt) :
    A.PaperFamily B ϖK :=
  ⟨h.base_isQF, h.code_isQF, h.isFamily.transfer hκ hsat hM hK⟩

end FamilyTransfer

/-- The ambient pointed structure of a henselian realization is a model of the complete theory. -/
theorem HenRealization.models_ACVFpt (R : HenRealization) : ModelsTheory R.ϖ ACVFpt := by
  have hp : Holds R.ϖ pointAxiom (default : Empty → R.M) := R.point
  simp only [pointAxiom, holds_and, holds_not, holds_rvEqZero, holds_le, ptValue_rv,
    ptValue_rvOne] at hp
  have hVF : iVF R.ϖ :=
    (Formula.realize_rel₁ (L := LRVpt) (M := Pointed R.M R.ϖ) (R := Sum.inl Rel.memVF)
      (t := tPt) (v := Section2.Pointed.mk R.ϖ ∘ (default : Empty → R.M))).mp hp.1.1
  let a : VFType (M := R.M) := ⟨R.ϖ, hVF⟩
  have ha : a ≠ 0 := fun hz => hp.1.2 ((CanonicalRV.encodedRv_zero_iff a).mpr hz)
  have hone : iRv (1 : VFType (M := R.M)).val = iRVOne := RVCalc.rv_one R.acvf
  have hlt : ¬ VFValued.predV 1 a := fun h => hp.2.2 (hone ▸ h)
  change ModelsTheory a.val ACVFpt
  apply modelsTheory_ACVFpt_of_pointed R.hc R.S.model00 ha
  rw [← not_le, ← map_one (Section3.ambientValuation (M := R.M)),
    ← Values.presentation_compatible]
  exact hlt

/-! ## VF dimension -/

section Dimension

open DiamondIntegral.Section2
open SpecialTransformations.Section4 (ValuedPolydisc)

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {ϖ : M}
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {α : Type} {k m : ℕ}

private def openDiscFormula (x c r : LRVpt.Term α) : LRVpt.Formula α :=
  ∼ (PtTerm.le (PtTerm.rv (PtTerm.vfSub x c)) (PtTerm.rv r))

private theorem holds_openDisc (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (a : α → M) (ix ic ir : α) (x c r : VF M)
    (hx : a ix = x.val) (hc : a ic = c.val) (hr : a ir = r.val) :
    Holds ϖ (openDiscFormula (.var ix) (.var ic) (.var ir)) a ↔
      Valued.v (x - c) < Valued.v r := by
  simp only [openDiscFormula, holds_not, holds_le, ptValue_rv, ptValue_vfSub, ptValue_var, hx, hc, hr]
  have hd : iVFAdd x.val (iVFNeg c.val) = (x - c).val := by
    rw [sub_eq_add_neg]
    rfl
  rw [hd]
  exact (not_congr (hv r (x - c))).trans not_le

private theorem holds_radius (a : α → M) (i : α) (r : VF M) (hr : a i = r.val) :
    Holds ϖ (∼ ((PtTerm.rv (.var i)).equal PtTerm.rvZero)) a ↔ r ≠ 0 := by
  rw [holds_not, holds_rvEqZero, ptValue_var, hr]
  exact not_congr (CanonicalRV.encodedRv_zero_iff r)

/-- Some RV fibre contains a polydisc with a VF centre and nonzero VF radius in each coordinate. -/
private def hasFibrePolydisc (X : LRVpt.Formula (α ⊕ (Fin k ⊕ Fin m))) : LRVpt.Formula α :=
  let I := α ⊕ (Fin m ⊕ (Fin k ⊕ Fin k))
  let label (i : Fin m) : I := Sum.inr (Sum.inl i)
  let centre (i : Fin k) : I := Sum.inr (Sum.inr (Sum.inl i))
  let radius (i : Fin k) : I := Sum.inr (Sum.inr (Sum.inr i))
  let pointIndex : α ⊕ (Fin k ⊕ Fin m) → I ⊕ Fin k :=
    Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ label))
  let nonzero := Formula.iInf fun i =>
    ∼ ((PtTerm.rv (Term.var (radius i))).equal PtTerm.rvZero)
  let inside := Formula.iInf fun i : Fin k =>
    openDiscFormula (.var (Sum.inr i)) (.var (Sum.inl (centre i))) (.var (Sum.inl (radius i)))
  ((rvSorts label ⊓ vfSorts centre ⊓ vfSorts radius ⊓ nonzero) ⊓
    (((vfSorts Sum.inr ⊓ inside).imp (X.relabel pointIndex)).iAlls (Fin k))).iExs _

private theorem holds_hasFibrePolydisc
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (X : LRVpt.Formula (α ⊕ (Fin k ⊕ Fin m))) (s : α → M) :
    Holds ϖ (hasFibrePolydisc X) s ↔
      vfDimension {x : Mixed M k m |
        Holds ϖ X (Sum.elim s (Sum.elim (fun i => (x.1 i).val) (fun j => (x.2 j).val)))} =
      (k : WithBot ℕ) := by
  let I := Fin m ⊕ (Fin k ⊕ Fin k)
  let label : Fin m → I := Sum.inl
  let centre : Fin k → I := Sum.inr ∘ Sum.inl
  let radius : Fin k → I := Sum.inr ∘ Sum.inr
  have pointAssign (w : I → M) (x : Fin k → M) :
      Sum.elim (Sum.elim s w) x ∘
          Sum.elim (Sum.inl ∘ Sum.inl)
            (Sum.elim Sum.inr (Sum.inl ∘ fun j : Fin m => Sum.inr (Sum.inl j))) =
        Sum.elim s (Sum.elim x (w ∘ label)) := by
    funext i
    rcases i with i | i | i <;> rfl
  rw [lemma_2_17]
  simp only [hasFibrePolydisc, holds_iExs, holds_iAlls, holds_and, holds_imp, holds_iInf,
    holds_vfSorts, holds_rvSorts, holds_relabel, and_imp, Sum.elim_inr, and_assoc]
  constructor
  · rintro ⟨w, ht, hc, hr, hn, hdisc⟩
    let t : Fin m → RVInfinity M := fun j => ⟨w (label j), ht j⟩
    let c : Fin k → VF M := fun i => ⟨w (centre i), hc i⟩
    let r : Fin k → VF M := fun i => ⟨w (radius i), hr i⟩
    let D : ValuedPolydisc (Valued.v : Valuation (VF M) G) k :=
      ⟨c, r, fun i => (holds_radius (Sum.elim s w) _ (r i) rfl).mp (hn i)⟩
    refine ⟨t, D, fun x hx => ?_⟩
    have h := hdisc (fun i => (x i).val) (fun i => (x i).property) (fun i =>
      (holds_openDisc hv (Sum.elim (Sum.elim s w) (fun j => (x j).val)) (Sum.inr i)
        (Sum.inl (Sum.inr (centre i))) (Sum.inl (Sum.inr (radius i)))
        (x i) (c i) (r i) rfl rfl rfl).mpr (hx i))
    rw [pointAssign w (fun i => (x i).val)] at h
    exact h
  · rintro ⟨t, D, hD⟩
    let w : I → M := Sum.elim (fun j => (t j).val)
      (Sum.elim (fun i => (D.centre i).val) (fun i => (D.step i).val))
    refine ⟨w, fun j => (t j).property, fun i => (D.centre i).property,
      fun i => (D.step i).property,
      fun i => (holds_radius (Sum.elim s w) _ (D.step i) rfl).mpr (D.step_ne_zero i), ?_⟩
    intro x hx hb
    let y : Fin k → VF M := fun i => ⟨x i, hx i⟩
    have hy : y ∈ D.carrier := fun i =>
      (holds_openDisc hv (Sum.elim (Sum.elim s w) x) (Sum.inr i)
        (Sum.inl (Sum.inr (centre i))) (Sum.inl (Sum.inr (radius i)))
        (y i) (D.centre i) (D.step i) rfl rfl rfl).mp (hb i)
    rw [pointAssign w x]
    exact hD hy

private theorem vfDimension_le_arity (A : Set (Mixed M k m)) : vfDimension A ≤ (k : WithBot ℕ) := by
  classical
  unfold vfDimension
  apply Finset.sup_le
  intro i _
  split
  · exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ i.isLt)
  · exact bot_le

private theorem holds_noFibrePolydisc
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (X : LRVpt.Formula (α ⊕ (Fin k ⊕ Fin m))) (s : α → M) :
    Holds ϖ (∼ (hasFibrePolydisc X)) s ↔
      vfDimension {x : Mixed M k m |
        Holds ϖ X (Sum.elim s (Sum.elim (fun i => (x.1 i).val) (fun j => (x.2 j).val)))} <
      (k : WithBot ℕ) := by
  rw [holds_not, holds_hasFibrePolydisc hv]
  exact ⟨lt_of_le_of_ne (vfDimension_le_arity _), ne_of_lt⟩

/-- The dimension hypothesis of Corollary 4.16 transfers to every model of the
complete pointed theory. For mixed sets the full-dimension test is applied to
each fibre over the RV coordinates. In VF arity zero this tests emptiness. -/
theorem vfDimension_lt_transfer {K : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF]
    {G' : Type} [LinearOrderedCommGroupWithZero G'] [Valued (VF K) G'] {ϖK : K}
    (hM : ModelsTheory ϖ ACVFpt) (hK : ModelsTheory ϖK ACVFpt)
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (hvK : ∀ x y : VF K, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    {p q : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q))
    (X : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m)))
    (h : ∀ s : Fin p ⊕ Fin q → M, IsSorted s → Holds ϖ B s →
      vfDimension {x : Mixed M k m |
        Holds ϖ X (Sum.elim s (Sum.elim (fun i => (x.1 i).val) (fun j => (x.2 j).val)))} <
        (k : WithBot ℕ)) :
    ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖK B s →
      vfDimension {x : Mixed K k m |
        Holds ϖK X (Sum.elim s (Sum.elim (fun i => (x.1 i).val) (fun j => (x.2 j).val)))} <
        (k : WithBot ℕ) := by
  have hs := transfer_forall hM hK ((familyBase B).imp (∼ (hasFibrePolydisc X))) (fun s =>
    (holds_imp _ _ _).mpr (fun hB =>
      (holds_noFibrePolydisc hv X s).mpr (h s ((holds_familyBase B s).mp hB).1
        ((holds_familyBase B s).mp hB).2)))
  intro s hsort hB
  exact (holds_noFibrePolydisc hvK X s).mp ((holds_imp _ _ _).mp (hs s)
    ((holds_familyBase B s).mpr ⟨hsort, hB⟩))

end Dimension

/-! ## The specialization theorems with ambient family hypotheses -/

section Specialization

variable {p q k : ℕ} {M : Type} [LRV.Structure M] {ϖ : M} {κ : Cardinal}

/-- **Theorem 4.11**, with the family conditions checked in one saturated
pointed ambient model. The congruence is over each henselian base. -/
theorem ev_isp_of_ambient_families (hM : ModelsTheory ϖ ACVFpt)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (U V : RVCode p q k)
    (hU : U.PaperFamily B ϖ) (hV : V.PaperFamily B ϖ)
    (h : ∀ (R : HenRealization) (s : Fin p ⊕ Fin q → R.M), IsSorted s → (∀ a, s a ∈ R.S.base) →
      Holds R.ϖ B s → ∀ (U' V' : RVCode.Obj R k), U.Realizes R s U' → V.Realizes R s V' →
        gammaGroundMeasuredRVFixedSpecialCongruence R.S.toGammaGroundContext R.hc k
          (gammaGroundMeasuredRVClass U') (gammaGroundMeasuredRVClass V')) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c → U.evL L b c = V.evL L b c := by
  apply ev_isp B hU.base_isQF U V hU.code_isQF hV.code_isQF
  intro R s hs hmem hB
  obtain ⟨U', hU'⟩ := RVCode.exists_realizesIn R.hc R.S R.ϖ R.mem B U
    (hU.isFamily.transfer hκ hsat hM R.models_ACVFpt) s hs hmem hB
  obtain ⟨V', hV'⟩ := RVCode.exists_realizesIn R.hc R.S R.ϖ R.mem B V
    (hV.isFamily.transfer hκ hsat hM R.models_ACVFpt) s hs hmem hB
  exact ⟨U', V', hU', hV', h R s hs hmem hB U' V' hU' hV'⟩

/-- **Theorem 4.13**, with the family conditions checked in one saturated
pointed ambient model. The integral identity is over each henselian base. -/
theorem vol_ev_of_ambient_families (hM : ModelsTheory ϖ ACVFpt)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (A : VFCode p q k) (U : RVCode p q k)
    (hA : A.PaperFamily B ϖ) (hU : U.PaperFamily B ϖ)
    (h : ∀ (R : HenRealization) (s : Fin p ⊕ Fin q → R.M), IsSorted s → (∀ a, s a ∈ R.S.base) →
      Holds R.ϖ B s → ∀ (A' : VFCode.Obj R k) (U' : RVCode.Obj R k),
        A.Realizes R s A' → U.Realizes R s U' → IntegralEq R A' U') :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c → A.volL L b c = U.evL L b c := by
  apply vol_ev B hA.base_isQF A U hA.code_isQF hU.code_isQF
  intro R s hs hmem hB
  obtain ⟨A', hA'⟩ := VFCode.exists_realizesIn R.hc R.S R.ϖ R.mem B A
    (hA.isFamily.transfer hκ hsat hM R.models_ACVFpt) s hs hmem hB
  obtain ⟨U', hU'⟩ := RVCode.exists_realizesIn R.hc R.S R.ϖ R.mem B U
    (hU.isFamily.transfer hκ hsat hM R.models_ACVFpt) s hs hmem hB
  exact ⟨A', U', hA', hU', h R s hs hmem hB A' U' hA' hU'⟩

/-- **Corollary 4.15**, with the family conditions checked in one saturated
pointed ambient model. The measured VF class equality is over each henselian base. -/
theorem change_of_variables_of_ambient_families (hM : ModelsTheory ϖ ACVFpt)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (A A₂ : VFCode p q k)
    (hA : A.PaperFamily B ϖ) (hA₂ : A₂.PaperFamily B ϖ)
    (h : ∀ (R : HenRealization) (s : Fin p ⊕ Fin q → R.M), IsSorted s → (∀ a, s a ∈ R.S.base) →
      Holds R.ϖ B s → ∀ (W W₂ : VFCode.Obj R k), A.Realizes R s W → A₂.Realizes R s W₂ →
        gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W =
          gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W₂) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c → A.volL L b c = A₂.volL L b c := by
  apply change_of_variables B hA.base_isQF A A₂ hA.code_isQF hA₂.code_isQF
  intro R s hs hmem hB
  obtain ⟨W, hW⟩ := VFCode.exists_realizesIn R.hc R.S R.ϖ R.mem B A
    (hA.isFamily.transfer hκ hsat hM R.models_ACVFpt) s hs hmem hB
  obtain ⟨W₂, hW₂⟩ := VFCode.exists_realizesIn R.hc R.S R.ϖ R.mem B A₂
    (hA₂.isFamily.transfer hκ hsat hM R.models_ACVFpt) s hs hmem hB
  exact ⟨W, W₂, hW, hW₂, h R s hs hmem hB W W₂ hW hW₂⟩

end Specialization

open DiamondIntegral.Section2 (VF Mixed vfDimension)

/-- **Corollary 4.16**, with the dimension hypothesis in one pointed ambient model. -/
theorem null_sets_single_model {p q k : ℕ} {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G] {ϖ : M}
    (hM : ModelsTheory ϖ ACVFpt)
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF)
    (X : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0))) (hX : X.IsQF)
    (hdim : ∀ s : Fin p ⊕ Fin q → M, IsSorted s → Holds ϖ B s →
      vfDimension {x : Mixed M k 0 |
        Holds ϖ X (Sum.elim s (Sum.elim (fun i => (x.1 i).val) Fin.elim0))} < (k : WithBot ℕ)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c →
        haarPi L.carrier k {x | L.HoldsAt₂ X b c x Fin.elim0} = 0 := by
  apply null_sets B hB X hX
  intro R s hs _ hsB
  have hr (K : Type) [LRV.Structure K] (pt : K) (t : Fin p ⊕ Fin q → K) :
      {x : Mixed K k 0 |
        Holds pt X (Sum.elim t (Sum.elim (fun i => (x.1 i).val) (fun j => (x.2 j).val)))} =
      {x : Mixed K k 0 | Holds pt X (Sum.elim t (Sum.elim (fun i => (x.1 i).val) Fin.elim0))} := by
    ext x
    have he : (fun j : Fin 0 => (x.2 j).val) = (Fin.elim0 : Fin 0 → K) := Subsingleton.elim _ _
    exact Iff.of_eq (congrArg (fun rv => Holds pt X (Sum.elim t (Sum.elim (fun i => (x.1 i).val) rv))) he)
  rw [← hr R.M R.ϖ s]
  apply vfDimension_lt_transfer hM R.models_ACVFpt hv R.hv B X _ s hs hsB
  intro t ht htB
  rw [hr]
  exact hdim t ht htB

end SpecializingHK.PaperI.Section4
