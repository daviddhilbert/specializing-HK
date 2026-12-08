import ConcreteACVF

/-!
# The languages `L_RV` and `L_RV(ϖ)`, and the `L_RV`-structure of a valued field

Paper I, §2.1 and the opening of §4.1. This file fixes the encodings that the later sections
use.

* The language `L_RV` is the one of special-transformations and ACVF-QE
  (`SpecialTransformations.Milestone0.LRV`): one tagged carrier with the sort predicates
  `VF` and `RV`, with RV inversion named (see `LANGUAGE-ERRATA.md` of ACVF-QE). Its RV preorder
  `≤` is the paper's order: `s ≤ t` iff `val s ≤ val t`, that is `v t ≤ v s` for Mathlib's
  multiplicative valuation `v`, which is order-reversing.
* The `L_RV`-structure of a valued field `(K, v)` is ACVF-QE's concrete structure
  `ConcreteValued.nativeStructure v` on `VFRV v = K ⊕ RV_∞(K)`, with
  `RV_∞(K) = RV(K) ∪ {∞} = K^×/(1 + 𝔪) ∪ {∞}` (`RVCalc.RV v`, `none = ∞ = rv 0`).
* `L_RV(ϖ)` is `L_RV[[Unit]]`: `L_RV` with one new constant, interpreted in a VF element.
  `Pointed M ϖ` is the type `M` with `ϖ` named.
* A formula in `n` variables of sort `VF` and `m` of sort `RV` is an
  `LRVpt.Formula (Fin n ⊕ Fin m)`; it is evaluated at `Sum.elim (inl ∘ x) (inr ∘ t)`
  (`mixedAssign`), and `definedSet` is the set it defines in a pointed valued field.

The integration test of the blueprint is the disc formula `discFormula`, the open disc
`𝔬(a, val ϖ) = {x | val(x - a) > val ϖ}`, and the RV-fibre formula `rvFibreFormula`, which
defines `t^♯ = {x | rv(x_i) = t_i}`. Both are quantifier-free, and their sets are computed here
in every valued field: in particular in a local field (`Local/IntegrationTest.lean`) and in
the concrete model of ACVF given by an algebraically closed nontrivially valued field.
-/

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI.Section2

/-! ## The `L_RV`-structure of a valued field -/

section ValuedField

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- The two sorts of a valued field `(K, v)` on one tagged carrier: `VF = K` and
`RV_∞ = RV ∪ {∞} = K^×/(1+𝔪) ∪ {∞}`. -/
abbrev VFRV : Type := ACVFQE.Models.ConcreteValued.Carrier v

/-- The `L_RV`-structure of a valued field (ACVF-QE's concrete structure). -/
noncomputable instance instLRVStructureVFRV : LRV.Structure (VFRV v) :=
  ACVFQE.Models.ConcreteValued.nativeStructure v

/-- An algebraically closed, nontrivially valued field is a model of `ACVF`
(ACVF-QE, `ConcreteValued.model_ACVF`). -/
theorem vfrv_model_ACVF [IsAlgClosed K] (hnt : ∃ x : K, x ≠ 0 ∧ v x < 1) :
    VFRV v ⊨ Axioms.ACVF :=
  ACVFQE.Models.ConcreteValued.model_ACVF v hnt

end ValuedField

/-! ## The pointed language `L_RV(ϖ)` -/

/-- The language `L_RV(ϖ)`: `L_RV` with one new constant symbol `ϖ`. -/
abbrev LRVpt : Language := LRV[[Unit]]

/-- The constant `ϖ` of `L_RV(ϖ)`, as a term. -/
def tPt {α : Type} : LRVpt.Term α := (Language.con LRV ()).term

/-- The type `M` with the element `ϖ` named. -/
def Pointed (M : Type) (_ϖ : M) : Type := M

namespace Pointed

variable {M : Type} (ϖ : M)

instance instLRVStructure [LRV.Structure M] : LRV.Structure (Pointed M ϖ) :=
  inferInstanceAs (LRV.Structure M)

instance instConstantsStructure : (constantsOn Unit).Structure (Pointed M ϖ) :=
  constantsOn.structure fun _ => ϖ

/-- The identity map, from `M` to `Pointed M ϖ`. -/
def mk (x : M) : Pointed M ϖ := x

end Pointed

/-! ## Mixed variables and defined sets -/

section Mixed

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- The assignment of `n` VF values and `m` RV values to the variables `Fin n ⊕ Fin m`. -/
def mixedAssign {n m : ℕ} (x : Fin n → K) (t : Fin m → RVCalc.RV v) :
    Fin n ⊕ Fin m → VFRV v :=
  Sum.elim (fun i => Sum.inl (x i)) (fun j => Sum.inr (t j))

/-- The set defined by an `L_RV(ϖ)`-formula with `n` VF and `m` RV variables in the pointed
valued field `(K, v, ϖ)`. -/
def definedSet (ϖ : K) {n m : ℕ} (φ : LRVpt.Formula (Fin n ⊕ Fin m)) :
    Set ((Fin n → K) × (Fin m → RVCalc.RV v)) :=
  {p | φ.Realize (M := Pointed (VFRV v) (Sum.inl ϖ)) (mixedAssign v p.1 p.2)}

/-- The set defined by an `L_RV`-formula (no constant) in the valued field `(K, v)`. -/
def definedSetLRV {n m : ℕ} (φ : LRV.Formula (Fin n ⊕ Fin m)) :
    Set ((Fin n → K) × (Fin m → RVCalc.RV v)) :=
  {p | φ.Realize (M := VFRV v) (mixedAssign v p.1 p.2)}

end Mixed

/-! ## Terms of `L_RV(ϖ)` -/

namespace PtTerm

variable {α : Type}

/-- `x - y` in the VF sort. -/
def vfSub (x y : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfAdd) ![x, Term.func (Sum.inl Fn.vfNeg) ![y] ]

/-- `rv x`. -/
def rv (x : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.rvMap) ![x]

/-- The constant `1` of the RV sort. -/
def rvOne : LRVpt.Term α := Term.func (Sum.inl Fn.rvOne) Fin.elim0

/-- The constant `0 = ∞ = rv 0` of the RV sort. -/
def rvZero : LRVpt.Term α := Term.func (Sum.inl Fn.rvZero) Fin.elim0

/-- The RV preorder `s ≤ t`: in the concrete structure `s ≤ t` iff `v t ≤ v s` for the
multiplicative valuation `v`, that is `val s ≤ val t` in the paper's additive notation. -/
def le (s t : LRVpt.Term α) : LRVpt.Formula α := Relations.formula₂ (Sum.inl Rel.rvLe) s t

/-- `x ∈ VF`. -/
def isVF (x : LRVpt.Term α) : LRVpt.Formula α := Relations.formula₁ (Sum.inl Rel.memVF) x

end PtTerm

/-! ## The formulas of the integration test -/

open PtTerm in
/-- The point axiom of `L_RV(ϖ)`: `ϖ` is a nonzero element of the maximal ideal, that is,
`ϖ ∈ VF`, `rv ϖ ≠ ∞` and `rv ϖ > 1` in the (multiplicative) RV order
(`1 ≤ rv ϖ` and not `rv ϖ ≤ 1`). -/
def pointAxiom : LRVpt.Sentence :=
  isVF tPt ⊓ ∼ (Term.equal (rv tPt) rvZero) ⊓ (le rvOne (rv tPt) ⊓ ∼ (le (rv tPt) rvOne))

open PtTerm in
/-- The open disc `𝔬(a, val ϖ)`: in the variables `x = 0` and `a = 1` of sort VF,
`¬ (rv(x - a) ≤ rv ϖ)` in the RV order, that is, `val(x - a) > val ϖ`. -/
def discFormula : LRVpt.Formula (Fin 2 ⊕ Fin 0) :=
  ∼ (le (rv (vfSub (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))) (rv tPt))

/-- The RV fibre `t^♯`: in VF variables `x_i` and RV variables `t_i` (`i < k`),
`⋀_i rv(x_i) = t_i`. -/
noncomputable def rvFibreFormula (k : ℕ) : LRV.Formula (Fin k ⊕ Fin k) :=
  BoundedFormula.iInf fun i : Fin k =>
    Term.equal (Term.func Fn.rvMap ![Term.var (Sum.inl i)]) (Term.var (Sum.inr i))

theorem pointAxiom_isQF : pointAxiom.IsQF := by
  unfold pointAxiom
  refine ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
    (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf ?_
  exact (BoundedFormula.IsAtomic.rel _ _).isQF.inf
    (BoundedFormula.IsAtomic.rel _ _).isQF.not

theorem discFormula_isQF : discFormula.IsQF := by
  unfold discFormula
  exact (BoundedFormula.IsAtomic.rel _ _).isQF.not

theorem rvFibreFormula_isQF (k : ℕ) : (rvFibreFormula k).IsQF := by
  have foldQF (f : Fin k → LRV.Formula (Fin k ⊕ Fin k)) (hf : ∀ i, (f i).IsQF)
      (indices : List (Fin k)) : ((indices.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction indices with
    | nil => exact BoundedFormula.IsQF.top
    | cons i indices ih => exact (hf i).inf ih
  unfold rvFibreFormula BoundedFormula.iInf
  exact foldQF _ (fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF) _

section PointedRealization

variable {M α : Type} [LRV.Structure M] {ϖ : M} (s : α → Pointed M ϖ)

private theorem realize_tPt : tPt.realize s = Pointed.mk ϖ ϖ := rfl

private theorem realize_ptRv (x : LRVpt.Term α) :
    (PtTerm.rv x).realize s = Pointed.mk ϖ (iRv (x.realize (M := Pointed M ϖ) s : M)) :=
  Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvMap) (t := x) (v := s)

private theorem realize_ptVFSub (x y : LRVpt.Term α) :
    (PtTerm.vfSub x y).realize s =
      Pointed.mk ϖ (iVFAdd (x.realize (M := Pointed M ϖ) s : M)
        (iVFNeg (y.realize (M := Pointed M ϖ) s : M))) := by
  let negY : LRVpt.Term α := Term.func (Sum.inl Fn.vfNeg) ![y]
  have hneg : negY.realize s = Pointed.mk ϖ (iVFNeg (y.realize (M := Pointed M ϖ) s : M)) :=
    Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.vfNeg) (t := y) (v := s)
  calc
    (PtTerm.vfSub x y).realize s =
        Pointed.mk ϖ (iVFAdd (x.realize (M := Pointed M ϖ) s : M)
          (negY.realize (M := Pointed M ϖ) s)) :=
      Term.realize_functions_apply₂ (L := LRVpt) (f := Sum.inl Fn.vfAdd) (t₁ := x) (t₂ := negY)
        (v := s)
    _ = _ := congrArg (fun z : Pointed M ϖ =>
      Pointed.mk ϖ (iVFAdd (x.realize (M := Pointed M ϖ) s : M) z)) hneg

private theorem realize_ptLe (x y : LRVpt.Term α) :
    (PtTerm.le x y).Realize s ↔
      iLe (x.realize (M := Pointed M ϖ) s : M) (y.realize (M := Pointed M ϖ) s) :=
  Formula.realize_rel₂ (L := LRVpt) (R := Sum.inl Rel.rvLe) (t₁ := x) (t₂ := y) (v := s)

private theorem realize_ptIsVF (x : LRVpt.Term α) :
    (PtTerm.isVF x).Realize s ↔ iVF (x.realize (M := Pointed M ϖ) s : M) :=
  Formula.realize_rel₁ (L := LRVpt) (R := Sum.inl Rel.memVF) (t := x) (v := s)

end PointedRealization

private theorem realize_discFormula_assign {M : Type} [LRV.Structure M] (ϖ : M)
    (s : Fin 2 ⊕ Fin 0 → Pointed M ϖ) :
    discFormula.Realize s ↔
      ¬ iLe (M := M) (iRv (iVFAdd (s (Sum.inl 0)) (iVFNeg (s (Sum.inl 1))))) (iRv ϖ) := by
  simp only [discFormula, Formula.realize_not, realize_ptLe, realize_ptRv, realize_ptVFSub,
    realize_tPt, Term.realize_var]
  rfl

section Semantics

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

open ACVFQE.Models.ConcreteValued

/-- The point axiom holds in `(K, v, ϖ)` iff `ϖ` is a nonzero element of the maximal ideal. -/
theorem realize_pointAxiom (ϖ : K) :
    Pointed (VFRV v) (Sum.inl ϖ) ⊨ pointAxiom ↔ ϖ ≠ 0 ∧ v ϖ < 1 := by
  simp only [Sentence.Realize, pointAxiom, Formula.realize_inf, Formula.realize_not,
    realize_ptIsVF, realize_ptLe, Formula.realize_equal, realize_ptRv, realize_tPt]
  change (iVF (Sum.inl ϖ : VFRV v) ∧ iRv (Sum.inl ϖ : VFRV v) ≠ iRVZero) ∧
    (iLe iRVOne (iRv (Sum.inl ϖ : VFRV v)) ∧ ¬ iLe (iRv (Sum.inl ϖ : VFRV v)) iRVOne) ↔
    ϖ ≠ 0 ∧ v ϖ < 1
  simp only [vf_inl, true_and, rvMap_eq, rvZero_eq, rvOne_eq, ne_eq, Sum.inr.injEq,
    RVCalc.rv_eq_none_iff, le_inr, value_one, RVCalc.vrv_rv, not_le]
  exact and_congr_right fun _ => ⟨And.right, fun h => ⟨le_of_lt h, h⟩⟩

/-- In every valued field, `discFormula` defines `{(x, a) | v(x - a) < v ϖ}`, that is,
`val(x - a) > val ϖ` in the paper's additive notation. -/
theorem definedSet_discFormula (ϖ : K) :
    definedSet v ϖ discFormula = {p | v (p.1 0 - p.1 1) < v ϖ} := by
  ext p
  refine (realize_discFormula_assign (M := VFRV v) (Sum.inl ϖ)
    (Pointed.mk (Sum.inl ϖ) ∘ mixedAssign v p.1 p.2)).trans ?_
  simp only [Function.comp_apply, Pointed.mk, mixedAssign, Sum.elim_inl, vfNeg_eq, vfAdd_eq,
    rvMap_eq, le_inr, RVCalc.vrv_rv, not_le, sub_eq_add_neg, Set.mem_ofPred_eq]

/-- In every valued field, `rvFibreFormula k` defines `{(x, t) | ∀ i, rv(x_i) = t_i}`. -/
theorem definedSetLRV_rvFibreFormula (k : ℕ) :
    definedSetLRV v (rvFibreFormula k) = {p | ∀ i, RVCalc.rv v (p.1 i) = p.2 i} := by
  ext p
  change (Formula.iInf _).Realize (mixedAssign v p.1 p.2) ↔ _
  simp only [Formula.realize_iInf, Formula.realize_equal, Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  have hrv : (Term.func Fn.rvMap ![Term.var (Sum.inl i)] : LRV.Term (Fin k ⊕ Fin k)).realize
      (mixedAssign v p.1 p.2) = iRv (Sum.inl (p.1 i) : VFRV v) :=
    Term.realize_functions_apply₁ (L := LRV) (f := Fn.rvMap) (t := Term.var (Sum.inl i))
      (v := mixedAssign v p.1 p.2)
  exact (congrArg (· = (Sum.inr (p.2 i) : VFRV v)) (hrv.trans (rvMap_eq v _))).to_iff.trans
    (Sum.inr.injEq _ _).to_iff

end Semantics

/-- In an abstract model `M` of `ACVF` (the tagged one-sorted carrier), with `ϖ` named, the disc
formula holds at `(x, a)` iff `¬ (rv(x - a) ≤ rv ϖ)` in the RV preorder. -/
theorem realize_discFormula_model {M : Type} [LRV.Structure M] (ϖ x a : M) :
    discFormula.Realize (M := Pointed M ϖ)
        (Sum.elim ![Pointed.mk ϖ x, Pointed.mk ϖ a] Fin.elim0) ↔
      ¬ SpecialTransformations.Milestone0.iLe
          (SpecialTransformations.Milestone0.iRv
            (SpecialTransformations.Milestone0.iVFAdd x
              (SpecialTransformations.Milestone0.iVFNeg a)))
          (SpecialTransformations.Milestone0.iRv ϖ) := by
  exact realize_discFormula_assign ϖ (Sum.elim ![Pointed.mk ϖ x, Pointed.mk ϖ a] Fin.elim0)

end SpecializingHK.PaperI.Section2
