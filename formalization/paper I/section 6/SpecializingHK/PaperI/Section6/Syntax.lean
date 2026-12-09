import SpecializingHK.PaperI.Section4.Syntax
import Section6.NativeHenselian
import Mathlib.RingTheory.Polynomial.Content

/-!
# Paper I, §6: a root as a VF parameter

The polynomial equation is an `L_RV(ϖ)` formula with an extra free VF variable. Conjoining
it with the formula for a family base gives the paper's `B_C`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section6
open ACVFQE.Models.HenselianTheory (FieldInterpretation)

namespace SpecializingHK.PaperI.Section6

open Section2 Section4

/-- The primitive integer polynomial for the chosen generator of the number field, normalized
to have positive leading coefficient. -/
structure PrimitivePolynomial where
  /-- The polynomial with integer coefficients. -/
  P : Polynomial ℤ
  /-- The coefficients have unit content. -/
  prim : P.IsPrimitive
  /-- The sign of the primitive multiple is fixed by its leading coefficient. -/
  lead_pos : 0 < P.leadingCoeff
  /-- The primitive multiple is irreducible over `ℚ`. -/
  irrQ : Irreducible (P.map (Int.castRingHom ℚ))

/-- The defining polynomial has positive degree. -/
theorem PrimitivePolynomial.natDegree_pos (D : PrimitivePolynomial) : 0 < D.P.natDegree := by
  simpa only [Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ)
    Int.cast_injective]
    using D.irrQ.natDegree_pos

section PolynomialTerms

variable {α : Type}

private def vfZeroT : LRVpt.Term α := Term.func (Sum.inl Fn.vfZero) Fin.elim0
private def vfOneT : LRVpt.Term α := Term.func (Sum.inl Fn.vfOne) Fin.elim0
private def vfNegT (a : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfNeg) ![a]
private def vfAddT (a b : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfAdd) ![a, b]
private def vfMulT (a b : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfMul) ![a, b]

private def vfNatT : ℕ → LRVpt.Term α
  | 0 => vfZeroT
  | n + 1 => vfAddT (vfNatT n) vfOneT

private def vfIntT : ℤ → LRVpt.Term α
  | .ofNat n => vfNatT n
  | .negSucc n => vfNegT (vfNatT (n + 1))

private def vfPowT (x : LRVpt.Term α) : ℕ → LRVpt.Term α
  | 0 => vfOneT
  | n + 1 => vfMulT (vfPowT x n) x

private def vfSumT (f : ℕ → LRVpt.Term α) : ℕ → LRVpt.Term α
  | 0 => vfZeroT
  | n + 1 => vfAddT (vfSumT f n) (f n)

/-- The VF term for `P(x)`, formed by summing the monomials through `P.natDegree`. -/
def intPolyTerm (P : Polynomial ℤ) (x : LRVpt.Term α) : LRVpt.Term α :=
  vfSumT (fun n => vfMulT (vfIntT (P.coeff n)) (vfPowT x n)) (P.natDegree + 1)

private def unaryRootFormula (P : Polynomial ℤ) : LRVpt.Formula (Fin 1) :=
  PtTerm.isVF (.var 0) ⊓ (intPolyTerm P (.var 0)).equal vfZeroT

/-- The formula saying that variable `i` lies in VF and is a root of `P`. -/
def rootFormula (P : Polynomial ℤ) (i : α) : LRVpt.Formula α :=
  (unaryRootFormula P).relabel (fun _ => i)

/-- The root condition is quantifier-free. -/
theorem rootFormula_isQF (P : Polynomial ℤ) (i : α) : (rootFormula P i).IsQF := by
  have h : (unaryRootFormula P).IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF
  exact h.relabel (fun _ => Sum.inl i)

variable {K Γ M : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure M]
  {v : Valuation K Γ} (F : FieldInterpretation (M := M) v) (ϖ : M) (s : α → M)

private theorem realize_zeroT : (vfZeroT : LRVpt.Term α).realize
    (M := Pointed M ϖ) s = F.pack 0 := by
  change Structure.funMap (L := LRV) (M := M) Fn.vfZero _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfZero)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))).trans F.zero.symm

private theorem realize_oneT : (vfOneT : LRVpt.Term α).realize
    (M := Pointed M ϖ) s = F.pack 1 := by
  change Structure.funMap (L := LRV) (M := M) Fn.vfOne _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfOne)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))).trans F.one.symm

private theorem realize_addT {a b : LRVpt.Term α} {x y : K}
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x)
    (hb : b.realize (M := Pointed M ϖ) s = F.pack y) :
    (vfAddT a b).realize (M := Pointed M ϖ) s = F.pack (x + y) := by
  refine (Term.realize_functions_apply₂ (M := Pointed M ϖ) (f := Sum.inl Fn.vfAdd)
    (t₁ := a) (t₂ := b) (v := s)).trans ?_
  exact (congrArg₂ iVFAdd ha hb).trans (F.add x y).symm

private theorem realize_mulT {a b : LRVpt.Term α} {x y : K}
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x)
    (hb : b.realize (M := Pointed M ϖ) s = F.pack y) :
    (vfMulT a b).realize (M := Pointed M ϖ) s = F.pack (x * y) := by
  refine (Term.realize_functions_apply₂ (M := Pointed M ϖ) (f := Sum.inl Fn.vfMul)
    (t₁ := a) (t₂ := b) (v := s)).trans ?_
  exact (congrArg₂ iVFMul ha hb).trans (F.mul x y).symm

private theorem realize_negT {a : LRVpt.Term α} {x : K}
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x) :
    (vfNegT a).realize (M := Pointed M ϖ) s = F.pack (-x) := by
  refine (Term.realize_functions_apply₁ (M := Pointed M ϖ) (f := Sum.inl Fn.vfNeg)
    (t := a) (v := s)).trans ?_
  exact (congrArg iVFNeg ha).trans (F.neg x).symm

private theorem realize_natT (n : ℕ) :
    (vfNatT n : LRVpt.Term α).realize (M := Pointed M ϖ) s = F.pack (n : K) := by
  induction n with
  | zero => rw [vfNatT, Nat.cast_zero, realize_zeroT F]
  | succ n ih => rw [vfNatT, Nat.cast_succ, realize_addT F ϖ s ih (realize_oneT F ϖ s)]

private theorem realize_intT (n : ℤ) :
    (vfIntT n : LRVpt.Term α).realize (M := Pointed M ϖ) s = F.pack (n : K) := by
  cases n with
  | ofNat n =>
    simpa only [vfIntT, Int.ofNat_eq_natCast, Int.cast_natCast] using realize_natT F ϖ s n
  | negSucc n =>
    rw [vfIntT, Int.cast_negSucc, realize_negT F ϖ s (realize_natT F ϖ s (n + 1))]

private theorem realize_powT {a : LRVpt.Term α} {x : K}
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x) (n : ℕ) :
    (vfPowT a n).realize (M := Pointed M ϖ) s = F.pack (x ^ n) := by
  induction n with
  | zero => rw [vfPowT, pow_zero, realize_oneT F]
  | succ n ih => rw [vfPowT, pow_succ, realize_mulT F ϖ s ih ha]

private theorem realize_sumT (f : ℕ → LRVpt.Term α) (g : ℕ → K)
    (hg : ∀ n, (f n).realize (M := Pointed M ϖ) s = F.pack (g n)) (n : ℕ) :
    (vfSumT f n).realize (M := Pointed M ϖ) s = F.pack (∑ j ∈ Finset.range n, g j) := by
  induction n with
  | zero => rw [vfSumT, Finset.sum_range_zero, realize_zeroT F]
  | succ n ih => rw [vfSumT, Finset.sum_range_succ, realize_addT F ϖ s ih (hg n)]

/-- The compiled term realizes polynomial evaluation in the interpreted VF field. -/
theorem realize_intPolyTerm (P : Polynomial ℤ) {x : LRVpt.Term α} {a : K}
    (hx : x.realize (M := Pointed M ϖ) s = F.pack a) :
    (intPolyTerm P x).realize (M := Pointed M ϖ) s =
      F.pack (P.eval₂ (Int.castRingHom K) a) := by
  rw [intPolyTerm, Polynomial.eval₂_eq_sum_range]
  exact realize_sumT F ϖ s _ _ (fun n =>
    realize_mulT F ϖ s (realize_intT F ϖ s (P.coeff n)) (realize_powT F ϖ s hx n)) _

/-- The root formula checks the VF tag and an equation in the interpreted field. -/
theorem holds_rootFormula_iff_of_fieldInterpretation (P : Polynomial ℤ) (i : α) :
    Holds ϖ (rootFormula P i) s ↔
      ∃ a : K, F.pack a = s i ∧ P.eval₂ (Int.castRingHom K) a = 0 := by
  let u : Fin 1 → M := fun _ => s i
  change (rootFormula P i).Realize (M := Pointed M ϖ) s ↔ _
  rw [rootFormula, Formula.realize_relabel]
  change (unaryRootFormula P).Realize (M := Pointed M ϖ) u ↔ _
  rw [unaryRootFormula, Formula.realize_inf, Formula.realize_equal]
  have hsort : (PtTerm.isVF (.var 0)).Realize (M := Pointed M ϖ) u ↔ iVF (s i) :=
    Formula.realize_rel₁ (L := LRVpt) (M := Pointed M ϖ) (R := Sum.inl Rel.memVF)
      (t := .var 0) (v := u)
  rw [hsort]
  have heval (a : K) (ha : F.pack a = s i) :
      (intPolyTerm P (.var 0)).realize (M := Pointed M ϖ) u =
        vfZeroT.realize (M := Pointed M ϖ) u ↔ P.eval₂ (Int.castRingHom K) a = 0 := by
    rw [realize_intPolyTerm F ϖ u P (show (Term.var 0).realize (M := Pointed M ϖ) u =
      F.pack a from ha.symm), realize_zeroT F, F.injective.eq_iff]
  constructor
  · rintro ⟨hi, hz⟩
    obtain ⟨a, ha⟩ := (F.sort _).mp hi
    exact ⟨a, ha, (heval a ha).mp hz⟩
  · rintro ⟨a, ha, hz⟩
    exact ⟨(F.sort _).mpr ⟨a, ha⟩, (heval a ha).mpr hz⟩

end PolynomialTerms

/-- In a model of the valued-field core, the root condition gives a VF tag and the polynomial
equation at the resulting element of the model's VF field. -/
theorem holds_rootFormula_iff {α M : Type} [LRV.Structure M]
    [M ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField]
    (ϖ : M) (P : Polynomial ℤ) (i : α) (s : α → M) :
    Holds ϖ (rootFormula P i) s ↔
      ∃ h : iVF (s i), P.eval₂ (Int.castRingHom (NativeField.VF M)) ⟨s i, h⟩ = 0 := by
  obtain ⟨_, _, v, hv⟩ := NativeValuation.exists_valuation_predV (M := M)
  let F : FieldInterpretation (M := M) v :=
    { pack := Subtype.val
      injective := Subtype.val_injective
      sort := fun z => ⟨fun h => ⟨⟨z, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.property⟩
      zero := rfl
      one := rfl
      add := fun _ _ => rfl
      neg := fun _ => rfl
      mul := fun _ _ => rfl
      rvOne := NativeRV.rv_one
      compare := hv }
  rw [holds_rootFormula_iff_of_fieldInterpretation F]
  constructor
  · rintro ⟨⟨a, h⟩, ha, hz⟩
    change a = s i at ha
    subst a
    exact ⟨h, hz⟩
  · rintro ⟨h, hz⟩
    exact ⟨⟨s i, h⟩, rfl, hz⟩

/-- A tagged element `y` satisfies the unary VF root condition with `ϖ` named. -/
def IsRootAt {M : Type} [LRV.Structure M] (ϖ : M) (P : Polynomial ℤ) (y : M) : Prop :=
  Holds ϖ (rootFormula P (0 : Fin 1)) ![y]

/-- Unfold the root condition at a single tagged element. -/
theorem isRootAt_iff {M : Type} [LRV.Structure M] (ϖ : M) (P : Polynomial ℤ) (y : M) :
    IsRootAt ϖ P y ↔ Holds ϖ (rootFormula P (0 : Fin 1)) ![y] :=
  Iff.rfl

/-! ## The family base `B_C` -/

/-- Variable indices for `p` VF parameters and `q` RV parameters. -/
abbrev Params (p q : ℕ) := Fin p ⊕ Fin q

/-- Prepend the tagged element `y` to the VF block of the assignment `s`. -/
def pack {K : Type} {p q : ℕ} (y : K) (s : Params p q → K) : Params (p + 1) q → K :=
  Sum.elim (Fin.cons y (s ∘ Sum.inl)) (s ∘ Sum.inr)

/-- The defining formula of `B_C` in the language with just `ϖ` named. -/
def familyBaseE {p q : ℕ} (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q)) :
    LRVpt.Formula (Params (p + 1) q) :=
  rootFormula P (Sum.inl 0) ⊓ C

/-- Conjoining the root condition preserves quantifier-freeness. -/
theorem familyBaseE_isQF {p q : ℕ} (P : Polynomial ℤ)
    {C : LRVpt.Formula (Params (p + 1) q)} (hC : C.IsQF) : (familyBaseE P C).IsQF :=
  (rootFormula_isQF P _).inf hC

/-- The packed tuple is sorted exactly when the new coordinate is VF and the tail is sorted. -/
theorem isSorted_pack_iff {M : Type} [LRV.Structure M] {p q : ℕ}
    (y : M) (s : Params p q → M) : IsSorted (pack y s) ↔ iVF y ∧ IsSorted s := by
  simp only [IsSorted, pack, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ, Function.comp_apply, and_assoc]

/-- All coordinates of the packed tuple lie in a base `S` exactly when `y` and all coordinates
of the tail do. -/
theorem pack_mem_iff {K : Type} {p q : ℕ} (S : Set K) (y : K) (s : Params p q → K) :
    (∀ i, pack y s i ∈ S) ↔ y ∈ S ∧ ∀ i, s i ∈ S := by
  simp only [Sum.forall, pack, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ, Function.comp_apply, and_assoc]

/-- A packed tuple satisfies `B_C` exactly when its new coordinate is a root and it satisfies
the family formula. -/
theorem holds_familyBaseE_pack_iff {M : Type} [LRV.Structure M] {p q : ℕ}
    (ϖ : M) (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q))
    (y : M) (s : Params p q → M) :
    Holds ϖ (familyBaseE P C) (pack y s) ↔ IsRootAt ϖ P y ∧ Holds ϖ C (pack y s) := by
  change (familyBaseE P C).Realize (M := Pointed M ϖ) (pack y s) ↔ _
  rw [familyBaseE, Formula.realize_inf]
  refine and_congr_left' ?_
  change (rootFormula P (Sum.inl 0)).Realize (M := Pointed M ϖ) (pack y s) ↔
    (rootFormula P (0 : Fin 1)).Realize (M := Pointed M ϖ) ![y]
  rw [rootFormula, rootFormula, Formula.realize_relabel, Formula.realize_relabel]
  rfl

end SpecializingHK.PaperI.Section6
