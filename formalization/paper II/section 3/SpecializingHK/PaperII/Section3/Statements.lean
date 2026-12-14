import SpecializingHK.PaperI.Section6.Paper
import Section6.PaperResults
import Section6.DenefPasInterpretation
import Mathlib.RingTheory.LaurentSeries
import Section9.VFJacobian
import Section9.LimitGeometry

/-!
# Paper II, Section 3: the encodings and the statements

This module fixes the vocabulary in which the results of Section 3 of paper II
(`paper/uniform-integration.tex`, "Definable sets over henselian fields") are stated, and states
each result as a proposition (`Fact31Raw`, `Prop32`, `Lemma33`, `Prop35`, `Thm36_1`, `Thm36_2`, …).
The paper-facing theorems in `SpecializingHK.PaperII.Section3.Paper` prove these propositions.

Encodings (on top of those of paper I and of special-transformations):

* `L_RV^+` is special-transformations' `Expanded E = L_RV ⊕ E` for a language `E`; its henselian
  theory `HenselianTheory.expanded E` requires the symbols of `E` to live on the sort `RV`
  (`HenselianTheory.extraSortAxioms`). The paper's expansions by relation symbols on `RV` are the
  case where `E` has no function symbols. `T^+_𝕊` is `HenselianTheory.named E 𝕊`: the expanded
  henselian theory of residue characteristic `0` with the constants of `𝕊` and the atomic diagram
  of `𝕊`.
* A polynomial in `x` with coefficients in `VF(𝕊)` is a term built from the variables, the
  constants of `𝕊` of sort `VF`, and the ring operations of `VF` (`IsVFPoly`); `L_RV` has no other
  function symbols on `VF`, so every `VF`-term of `L_RV^+(𝕊)` with variables of sort `VF` is one.
* A formula "all of whose variables, free or bound, are of the sort `RV`" is a formula that is
  well sorted with all free variables of sort `RV` and has no quantifier of sort `VF`
  (special-transformations' `IsVFQF` and `WellSorted`).
* For `L_RV(ϖ)` (paper I's `LRVpt`), a formula in the sort `RV` is `IsRVFormula`: its atoms are
  relations of the sort `RV` between `RV`-terms, its quantifiers are guarded by the sort `RV`, and
  its only `VF`-terms are polynomials in `ϖ` over `ℤ` (under `rv`).
* `dcl⁺(𝕊, a)` and `dcl(𝕊, a, e)` are expressed with Mathlib's `Set.Definable` (definability of
  a singleton with parameters), in `𝕄⁺` and in `𝕌` respectively.
* `RV(𝕄) = RV_∞(𝕄) \ {∞}` (paper I, §2.1); `IsRVUnit` says that an element lies there.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section6

namespace SpecializingHK.PaperII.Section3

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

/-- `L_RV^+`: special-transformations' expansion `L_RV ⊕ E` of `L_RV`. -/
abbrev Expanded (E : _root_.FirstOrder.Language.{0, 0}) : Language := RVTermSupport.Expanded E

/-! ## Function symbols by sort -/

/-- The ring operations `0, 1, +, -, ×` of the sort `VF`. -/
def VFRingOp : {l : ℕ} → Fn l → Prop
  | _, .vfZero => True
  | _, .vfOne => True
  | _, .vfAdd => True
  | _, .vfNeg => True
  | _, .vfMul => True
  | _, _ => False

/-- The function symbols of `L_RV` from `RV` to `RV`: `1`, `∞`, `×`, the inverse, and the
residue-field `+`, `-`. -/
def RVOp : {l : ℕ} → Fn l → Prop
  | _, .rvOne => True
  | _, .rvZero => True
  | _, .rvMul => True
  | _, .rvInv => True
  | _, .kAdd => True
  | _, .kNeg => True
  | _, _ => False

/-- The relation symbols of `L_RV` on the sort `RV`: the sort predicate, `K^×` and `≤`. -/
def RVRel : {l : ℕ} → Rel l → Prop
  | _, .memRV => True
  | _, .memUnits => True
  | _, .rvLe => True
  | _, _ => False

/-! ## Polynomials and `rv` in `L_RV^+(𝕊)` -/

/-- `t` is a polynomial in its variables with coefficients in `VF(𝕊)`: it is built from the
variables, the constants of `𝕊` of sort `VF` and the ring operations of `VF`. -/
inductive IsVFPoly {E : _root_.FirstOrder.Language.{0, 0}} {B : Type} (sB : B → SortTag) {α : Type} :
    (Expanded E)[[B]].Term α → Prop
  | var (a : α) : IsVFPoly sB (Term.var a)
  | const (b : B) (hb : sB b = .vf) : IsVFPoly sB ((Expanded E).con b).term
  | func {l : ℕ} (f : Fn l) (hf : VFRingOp f) (ts : Fin l → (Expanded E)[[B]].Term α)
      (h : ∀ i, IsVFPoly sB (ts i)) : IsVFPoly sB (Term.func (Sum.inl (Sum.inl f)) ts)

/-- The term `rv(t)` of `L_RV^+(𝕊)`. -/
def rvTerm {E : _root_.FirstOrder.Language.{0, 0}} {B : Type} {α : Type} (t : (Expanded E)[[B]].Term α) :
    (Expanded E)[[B]].Term α :=
  Term.func (Sum.inl (Sum.inl Fn.rvMap)) ![t]

/-! ## Formulas in the sort `RV` of `L_RV(ϖ)` -/

/-- A term of sort `VF` of `L_RV(ϖ)` without variables: a polynomial in `ϖ` with integer
coefficients. -/
inductive IsPtPolyTerm {α : Type} : LRVpt.Term α → Prop
  | pt : IsPtPolyTerm tPt
  | func {l : ℕ} (f : Fn l) (hf : VFRingOp f) (ts : Fin l → LRVpt.Term α)
      (h : ∀ i, IsPtPolyTerm (ts i)) : IsPtPolyTerm (Term.func (Sum.inl f) ts)

/-- A term of sort `RV` of `L_RV(ϖ)` all of whose variables have sort `RV`. -/
inductive IsRVTerm {α : Type} : LRVpt.Term α → Prop
  | var (a : α) : IsRVTerm (Term.var a)
  | rv (ts : Fin 1 → LRVpt.Term α) (h : IsPtPolyTerm (ts 0)) :
      IsRVTerm (Term.func (Sum.inl Fn.rvMap) ts)
  | func {l : ℕ} (f : Fn l) (hf : RVOp f) (ts : Fin l → LRVpt.Term α)
      (h : ∀ i, IsRVTerm (ts i)) : IsRVTerm (Term.func (Sum.inl f) ts)

/-- A formula of `L_RV(ϖ)` in the sort `RV`: all its variables, free or bound, have sort `RV`.
The atoms are equalities of `RV`-terms and relations of the sort `RV` on `RV`-terms, and every
quantifier ranges over `RV` (`∀ z, z ∈ RV → φ`). -/
inductive IsRVFormula {α : Type} : {n : ℕ} → LRVpt.BoundedFormula α n → Prop
  | falsum {n : ℕ} : IsRVFormula (⊥ : LRVpt.BoundedFormula α n)
  | equal {n : ℕ} (t u : LRVpt.Term (α ⊕ Fin n)) (ht : IsRVTerm t) (hu : IsRVTerm u) :
      IsRVFormula (BoundedFormula.equal t u)
  | rel {n l : ℕ} (R : Rel l) (hR : RVRel R) (ts : Fin l → LRVpt.Term (α ⊕ Fin n))
      (h : ∀ i, IsRVTerm (ts i)) : IsRVFormula (BoundedFormula.rel (Sum.inl R) ts)
  | imp {n : ℕ} {φ ψ : LRVpt.BoundedFormula α n} (hφ : IsRVFormula φ) (hψ : IsRVFormula ψ) :
      IsRVFormula (φ.imp ψ)
  | all {n : ℕ} {φ : LRVpt.BoundedFormula α (n + 1)} (hφ : IsRVFormula φ) :
      IsRVFormula (((BoundedFormula.rel (Sum.inl Rel.memRV)
        ![Term.var (Sum.inr (Fin.last n))]) : LRVpt.BoundedFormula α (n + 1)).imp φ).all

/-! ## Elements of `RV` and bijections commuting with a projection -/

/-- `x ∈ RV = RV_∞ \ {∞}`. -/
def IsRVUnit {K : Type} [LRV.Structure K] (x : K) : Prop :=
  iRV x ∧ x ≠ Structure.funMap (L := LRV) Fn.rvZero Fin.elim0

/-- The set `G` of tuples `((x, z), (y, z'))` is the graph of a bijection `H : D → D'`, with
`D ⊆ VF^n × RV_∞^m × RV_∞^l` and `D' ⊆ VF^n' × RV_∞^m' × RV_∞^l` (tuples of the right sorts), that
commutes with the projections to the last `l` coordinates (`z' = z`). `D` and `D'` are the two
projections of `G`. -/
def IsCommutingBijGraph {K : Type} [LRV.Structure K] {n m n' m' l : ℕ}
    (G : Set (((Fin n ⊕ Fin m) ⊕ Fin l) ⊕ ((Fin n' ⊕ Fin m') ⊕ Fin l) → K)) : Prop :=
  (∀ w ∈ G, IsSorted (w ∘ Sum.inl ∘ Sum.inl) ∧ (∀ j, iRV (w (Sum.inl (Sum.inr j)))) ∧
      IsSorted (w ∘ Sum.inr ∘ Sum.inl) ∧
      ∀ j, w (Sum.inr (Sum.inr j)) = w (Sum.inl (Sum.inr j))) ∧
  (∀ (u : (Fin n ⊕ Fin m) ⊕ Fin l → K) (v v' : (Fin n' ⊕ Fin m') ⊕ Fin l → K),
      Sum.elim u v ∈ G → Sum.elim u v' ∈ G → v = v') ∧
  (∀ (u u' : (Fin n ⊕ Fin m) ⊕ Fin l → K) (v : (Fin n' ⊕ Fin m') ⊕ Fin l → K),
      Sum.elim u v ∈ G → Sum.elim u' v ∈ G → u = u')

/-- The `L_RV(ϖ)`-formula `θ(s; x, y; z, z')` defines, at the parameters `s` in `K`, the graph of a
bijection `H : D → D'` with `D ⊆ VF^n × RV_∞^l`, `D' ⊆ VF^n' × RV_∞^l`, `H(x, z) = (y, z')`,
commuting with the projections to the last `l` coordinates. -/
def IsCommutingBij {K : Type} [LRV.Structure K] (ϖ : K) {α : Type} (s : α → K) {n n' l : ℕ}
    (θ : LRVpt.Formula (α ⊕ (Fin (n + n') ⊕ Fin (l + l)))) : Prop :=
  let G := fun (x : Fin n → K) (z : Fin l → K) (y : Fin n' → K) (z' : Fin l → K) =>
    Holds ϖ θ (Sum.elim s (Sum.elim (Fin.append x y) (Fin.append z z')))
  (∀ x z y z', G x z y z' →
      (∀ i, iVF (x i)) ∧ (∀ i, iVF (y i)) ∧ (∀ j, iRV (z j)) ∧ z' = z) ∧
  (∀ x z y z' y' z'', G x z y z' → G x z y' z'' → y = y' ∧ z' = z'') ∧
  (∀ x z x' z'' y z', G x z y z' → G x' z'' y z' → x = x' ∧ z = z'')

/-! ## Fact 3.1, raw form

Fact 3.1 itself is special-transformations' Proposition 6.4 (`proposition_6_4`), for the formulas
of the many-sorted language, that is, the well-sorted ones. In the one-sorted encoding a formula
may also quantify over both sorts at once; the raw form covers all formulas, on assignments of the
declared sorts. -/

/-- **Fact 3.1** for every formula of the one-sorted encoding: every `L_RV^+(𝕊)`-formula is
equivalent modulo `T^+_𝕊` (on tuples of the declared sorts) to a well-sorted formula without
quantifiers of the sort `VF`. -/
def Fact31Raw : Prop :=
  ∀ {C : Type} [LRV.Structure C] (E : _root_.FirstOrder.Language.{0, 0}) (S : LRV.Substructure C)
    (sS : ↥(S : Set C) → SortTag), (∀ s, sortEval (sS s) (s : C)) →
    ∀ (I : Type) (sI : I → SortTag) (n : ℕ) (sn : Fin n → SortTag)
      (φ : (Expanded E)[[(S : Set C)]].BoundedFormula I n),
      ∃ ψ : (Expanded E)[[(S : Set C)]].BoundedFormula I n,
        NamedLogic.IsVFQF ψ ∧ NamedLogic.WellSorted sS sI sn ψ ∧
        ∀ (M : Type) [(Expanded E).Structure M] [(Expanded E)[[(S : Set C)]].Structure M]
          [((Expanded E).lhomWithConstants (S : Set C)).IsExpansionOn M],
          M ⊨ HenselianTheory.named E S →
          ∀ (v : I → M) (x : Fin n → M),
            (∀ i, ExpandedLogic.tagEval (E := E) (sI i) (v i)) →
            (∀ i, ExpandedLogic.tagEval (E := E) (sn i) (x i)) →
            (φ.Realize v x ↔ ψ.Realize v x)

/-! ## The normal form behind Proposition 3.2 (an auxiliary statement)

The syntactic step of the proof of Proposition 3.2, stated without named constants (the
constants of `𝕊`, the point `ϖ` and the parameters become free variables of sort `VF` or `RV`).
Both Proposition 3.2 and Theorem 3.6 (1) are derived from it. -/

/-- A term of `L_RV^+` built from the variables and the ring operations of `VF`. -/
inductive IsVFPolyTerm {E : _root_.FirstOrder.Language.{0, 0}} {α : Type} :
    (Expanded E).Term α → Prop
  | var (a : α) : IsVFPolyTerm (Term.var a)
  | func {l : ℕ} (f : Fn l) (hf : VFRingOp f) (ts : Fin l → (Expanded E).Term α)
      (h : ∀ i, IsVFPolyTerm (ts i)) : IsVFPolyTerm (Term.func (Sum.inl f) ts)

/-- The term `rv(t)` of `L_RV^+`. -/
def rvTermE {E : _root_.FirstOrder.Language.{0, 0}} {α : Type} (t : (Expanded E).Term α) :
    (Expanded E).Term α :=
  Term.func (Sum.inl Fn.rvMap) ![t]

/-- In a well-sorted `L_RV^+`-formula without quantifiers of sort `VF`, with free variables `a` of
sort `VF` and `t` of sort `RV`, the variables `a` occur only through finitely many terms
`rv(P_i(a))` with `P_i` polynomial: the formula is equivalent, modulo the expanded henselian
theory, to `ψ(t, rv(P_1(a)), …, rv(P_r(a)))` with `ψ` all of whose variables, free or bound, are of
sort `RV`. -/
def NormalFormVFQF : Prop :=
  ∀ (E : _root_.FirstOrder.Language.{0, 0}) {A R : Type} (φ : (Expanded E).Formula (A ⊕ R)),
    ExpandedLogic.IsVFQF φ →
    ExpandedLogic.WellSorted (Sum.elim (fun _ => SortTag.vf) (fun _ => SortTag.rv)) (n := 0)
      Fin.elim0 φ →
    ∃ (r : ℕ) (P : Fin r → (Expanded E).Term A) (ψ : (Expanded E).Formula (R ⊕ Fin r)),
      (∀ i, IsVFPolyTerm (P i)) ∧ ExpandedLogic.IsVFQF ψ ∧
      ExpandedLogic.WellSorted (fun _ => SortTag.rv) (n := 0) Fin.elim0 ψ ∧
      ∀ (M : Type) [(Expanded E).Structure M], M ⊨ HenselianTheory.expanded E →
        ∀ (a : A → M) (t : R → M),
          (∀ i, ExpandedLogic.tagEval (E := E) .vf (a i)) →
          (∀ j, ExpandedLogic.tagEval (E := E) .rv (t j)) →
          (φ.Realize (Sum.elim a t) ↔
            ψ.Realize (Sum.elim t (fun i => (rvTermE (P i)).realize a)))

/-! ## Proposition 3.2 -/

/-- **Proposition 3.2.** For an `L_RV^+(𝕊)`-formula `χ(x, t)` (`x` of sort `VF`, `t` of sort `RV`)
there are polynomials `P_1, …, P_r` in `x` over `VF(𝕊)` and an `L_RV^+(𝕊)`-formula `ψ(s, t)` all of
whose variables, free or bound, are of the sort `RV`, such that
`T^+_𝕊 ⊨ χ(x, t) ↔ ψ(rv(P_1(x)), …, rv(P_r(x)), t)`. -/
def Prop32 : Prop :=
  ∀ {C : Type} [LRV.Structure C] (E : _root_.FirstOrder.Language.{0, 0}) (S : LRV.Substructure C)
    (sS : ↥(S : Set C) → SortTag), (∀ s, sortEval (sS s) (s : C)) →
    ∀ {n m : ℕ} (χ : (Expanded E)[[(S : Set C)]].Formula (Fin n ⊕ Fin m)),
    ∃ (r : ℕ) (P : Fin r → (Expanded E)[[(S : Set C)]].Term (Fin n))
      (ψ : (Expanded E)[[(S : Set C)]].Formula (Fin r ⊕ Fin m)),
      (∀ i, IsVFPoly sS (P i)) ∧ NamedLogic.IsVFQF ψ ∧
      NamedLogic.WellSorted sS (fun _ => SortTag.rv) (n := 0) Fin.elim0 ψ ∧
      ∀ (M : Type) [(Expanded E).Structure M] [(Expanded E)[[(S : Set C)]].Structure M]
        [((Expanded E).lhomWithConstants (S : Set C)).IsExpansionOn M],
        M ⊨ HenselianTheory.named E S →
        ∀ (x : Fin n → M) (t : Fin m → M),
          (∀ i, ExpandedLogic.tagEval (E := E) .vf (x i)) →
          (∀ j, ExpandedLogic.tagEval (E := E) .rv (t j)) →
          (χ.Realize (Sum.elim x t) ↔
            ψ.Realize (Sum.elim (fun i => (rvTerm (P i)).realize x) t))

/-- **Proposition 3.2**, second sentence: every set definable over `𝕊` in a model `M` of `T^+_𝕊` is
the pullback, along the map `(x, t) ↦ (rv(P_1(x)), …, rv(P_r(x)), t)` (quantifier-free definable in
`L_RV` over `𝕊`), of a set definable in the sort `RV` (by a formula all of whose variables, free or
bound, are of the sort `RV`). Tuples are of the declared sorts. -/
def Prop32Pullback : Prop :=
  ∀ {C : Type} [LRV.Structure C] (E : _root_.FirstOrder.Language.{0, 0}) (S : LRV.Substructure C)
    (sS : ↥(S : Set C) → SortTag), (∀ s, sortEval (sS s) (s : C)) →
    ∀ {n m : ℕ} (χ : (Expanded E)[[(S : Set C)]].Formula (Fin n ⊕ Fin m)),
    ∃ (r : ℕ) (P : Fin r → (Expanded E)[[(S : Set C)]].Term (Fin n))
      (ψ : (Expanded E)[[(S : Set C)]].Formula (Fin r ⊕ Fin m)),
      (∀ i, IsVFPoly sS (P i)) ∧ NamedLogic.IsVFQF ψ ∧
      NamedLogic.WellSorted sS (fun _ => SortTag.rv) (n := 0) Fin.elim0 ψ ∧
      ∀ (M : Type) [(Expanded E).Structure M] [(Expanded E)[[(S : Set C)]].Structure M]
        [((Expanded E).lhomWithConstants (S : Set C)).IsExpansionOn M],
        M ⊨ HenselianTheory.named E S →
        let Sorted : Set (Fin n ⊕ Fin m → M) := {w | (∀ i, ExpandedLogic.tagEval (E := E) .vf
          (w (Sum.inl i))) ∧ ∀ j, ExpandedLogic.tagEval (E := E) .rv (w (Sum.inr j))}
        {w | w ∈ Sorted ∧ χ.Realize w} =
          Sorted ∩ (fun w : Fin n ⊕ Fin m → M =>
            Sum.elim (fun i => (rvTerm (P i)).realize (w ∘ Sum.inl)) (w ∘ Sum.inr)) ⁻¹'
              {u | ψ.Realize u}

/-! ## Lemma 3.3 and Proposition 3.5

The setting of §§3.1–3.2: `𝕌 ⊨ ACVF(0,0)` (canonical tagged encoding), a henselian substructure
`𝕄` of `𝕌` (paper I, Definition 3.1), an expansion `𝕄⁺` of `𝕄` by symbols on `RV`
(`extraSortAxioms`), and a substructure `𝕊 ⊆ 𝕄`. Since `VF(𝕌)` is algebraically closed, `𝕌`
contains the algebraic closure of `VF(𝕄)`, as the paper assumes. -/

/-- **Lemma 3.3.** If `b ∈ dcl⁺(𝕊, a)` for tuples `a`, `b` in `𝕄`, then there is a tuple `e` in
`RV(𝕄) ∩ dcl⁺(𝕊, a)` with `b ∈ dcl(𝕊, a, e)`. -/
def Lemma33 : Prop :=
  ∀ {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF],
    CanonicalStructure.IsCanonical (M := U) → U ⊨ Axioms.ACVF00 →
    ∀ (Mb : LRV.Substructure U), Section3.IsHenselian Mb →
    ∀ (E : _root_.FirstOrder.Language.{0, 0}) [(Expanded E).Structure Mb]
      [(LHom.sumInl : LRV →ᴸ Expanded E).IsExpansionOn Mb],
      Mb ⊨ HenselianTheory.extraSortAxioms E →
    ∀ (S : LRV.Substructure U), S ≤ Mb →
    ∀ {n k : ℕ} (a : Fin n → Mb) (b : Fin k → Mb),
      (Subtype.val ⁻¹' (S : Set U) ∪ Set.range a : Set Mb).Definable (Expanded E) {b} →
      ∃ (l : ℕ) (e : Fin l → Mb), (∀ j, IsRVUnit (e j : U)) ∧
        (Subtype.val ⁻¹' (S : Set U) ∪ Set.range a : Set Mb).Definable (Expanded E) {e} ∧
        ((S : Set U) ∪ Set.range (fun i => (a i : U)) ∪ Set.range (fun j => (e j : U))).Definable
          LRV {fun i => (b i : U)}

/-- **Proposition 3.5.** A bijection `F : X → Y` definable in `𝕄⁺` over `𝕊`, with
`X ⊆ VF(𝕄)^n × RV_∞(𝕄)^m` and `Y ⊆ VF(𝕄)^n' × RV_∞(𝕄)^m'`, is piecewise the trace of a bijection
definable in `𝕌` over `𝕊`: there are a finite partition of `X` into sets `X_i` definable in `𝕄⁺`
over `𝕊`, functions `ε_i : X_i → RV(𝕄)^{l_i}` definable in `𝕄⁺` over `𝕊`, and bijections
`H_i : D_i → D'_i` definable in `𝕌` over `𝕊` (given by their graphs), with
`D_i ⊆ VF^n × RV_∞^m × RV_∞^{l_i}` and `D'_i ⊆ VF^n' × RV_∞^m' × RV_∞^{l_i}`, commuting with the
projections to the last `l_i` coordinates, such that `(x, ε_i(x)) ∈ D_i` and
`H_i(x, ε_i(x)) = (F(x), ε_i(x))` for `x ∈ X_i`. -/
def Prop35 : Prop :=
  ∀ {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF],
    CanonicalStructure.IsCanonical (M := U) → U ⊨ Axioms.ACVF00 →
    ∀ (Mb : LRV.Substructure U), Section3.IsHenselian Mb →
    ∀ (E : _root_.FirstOrder.Language.{0, 0}) [(Expanded E).Structure Mb]
      [(LHom.sumInl : LRV →ᴸ Expanded E).IsExpansionOn Mb],
      Mb ⊨ HenselianTheory.extraSortAxioms E →
    ∀ (S : LRV.Substructure U), S ≤ Mb →
    ∀ {n m n' m' : ℕ} (X : Set (Fin n ⊕ Fin m → Mb)) (Y : Set (Fin n' ⊕ Fin m' → Mb)),
      (∀ x ∈ X, IsSorted x) → (∀ y ∈ Y, IsSorted y) →
      (Subtype.val ⁻¹' (S : Set U) : Set Mb).Definable (Expanded E) X →
      (Subtype.val ⁻¹' (S : Set U) : Set Mb).Definable (Expanded E) Y →
    ∀ (F : (Fin n ⊕ Fin m → Mb) → (Fin n' ⊕ Fin m' → Mb)), Set.BijOn F X Y →
      (Subtype.val ⁻¹' (S : Set U) : Set Mb).Definable (Expanded E)
        {w : (Fin n ⊕ Fin m) ⊕ (Fin n' ⊕ Fin m') → Mb |
          w ∘ Sum.inl ∈ X ∧ w ∘ Sum.inr = F (w ∘ Sum.inl)} →
    ∃ (r : ℕ) (Xi : Fin r → Set (Fin n ⊕ Fin m → Mb)) (l : Fin r → ℕ)
      (ε : (i : Fin r) → (Fin n ⊕ Fin m → Mb) → (Fin (l i) → Mb))
      (G : (i : Fin r) →
        Set (((Fin n ⊕ Fin m) ⊕ Fin (l i)) ⊕ ((Fin n' ⊕ Fin m') ⊕ Fin (l i)) → U)),
      (∀ i, Xi i ⊆ X) ∧ (∀ x ∈ X, ∃! i, x ∈ Xi i) ∧
      (∀ i, (Subtype.val ⁻¹' (S : Set U) : Set Mb).Definable (Expanded E) (Xi i)) ∧
      (∀ i, ∀ x ∈ Xi i, ∀ j, IsRVUnit (ε i x j : U)) ∧
      (∀ i, (Subtype.val ⁻¹' (S : Set U) : Set Mb).Definable (Expanded E)
        {w : (Fin n ⊕ Fin m) ⊕ Fin (l i) → Mb |
          w ∘ Sum.inl ∈ Xi i ∧ w ∘ Sum.inr = ε i (w ∘ Sum.inl)}) ∧
      (∀ i, (S : Set U).Definable LRV (G i)) ∧
      (∀ i, IsCommutingBijGraph (G i)) ∧
      ∀ i, ∀ x ∈ Xi i,
        Sum.elim (Sum.elim (fun a => (x a : U)) (fun j => (ε i x j : U)))
          (Sum.elim (fun a => (F x a : U)) (fun j => (ε i x j : U))) ∈ G i

/-! ## Theorem 3.6, family form

The formulas take parameters `(b, c)` in a quantifier-free definable set `B ⊆ VF^p × RV_∞^q`
(paper I's convention for families); the paper's statement is the case `p = q = 0`, where `B` is a
point. One `N` serves all `L ∈ 𝔏` with `p_L > N` and all `(b, c) ∈ B(L)`. -/

/-- **Theorem 3.6 (1)**, family form. There are polynomials `P_1, …, P_r ∈ ℤ[ϖ][b][x]` and a
formula `ψ(c, s)` in the sort `RV` such that `X_{L,b,c} = {x | L ⊨ ψ(c, rv(P_1(b, x)), …)}` for
`p_L > N`; in particular `X_{L,b,c}` is Borel and is the disjoint union, over the tuples `s` in
`RV_∞(L)` that satisfy `ψ(c, ·)`, of the sets `A_{b,s}(L) = {x | rv(P_i(b, x)) = s_i}`, which form
a quantifier-free definable family: the quantifier-free formula `α(b, s; x)` defines
`{x | rv(P_i(ϖ, b, x)) = s_i for all i}` in every valued field with a point `ϖ` (so in `𝕌` and in
every `L`). -/
def Thm36_1 : Prop :=
  ∀ {p q k : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q)), B.IsQF →
  ∀ (χX : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0))),
  ∃ (N r : ℕ) (P : Fin r → MvPolynomial (Option (Fin (p + k))) ℤ)
    (ψ : LRVpt.Formula (Fin q ⊕ Fin r)) (α : LRVpt.Formula ((Fin p ⊕ Fin r) ⊕ (Fin k ⊕ Fin 0))),
    IsRVFormula ψ ∧ α.IsQF ∧
    (∀ {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (ϖ : F)
        (b : Fin p → F) (s : Fin r → RVCalc.RV v) (x : Fin k → F),
      Holds (Sum.inl ϖ : VFRV v) α (Sum.elim (mixedAssign v b s) (mixedAssign v x Fin.elim0)) ↔
        ∀ i, RVCalc.rv v (polyEval ϖ (Fin.append b x) (P i)) = s i) ∧
    (∀ (L : PointedLocalField) (b : Fin p → L.carrier) (s : Fin r → L.RV)
        (x : Fin k → L.carrier),
      L.HoldsAt₂ α b s x Fin.elim0 ↔
        ∀ i, rvL L.carrier (polyEval L.point (Fin.append b x) (P i)) = s i) ∧
    ∀ L : PointedLocalField, N < L.p →
    ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
      (∀ x : Fin k → L.carrier, L.HoldsAt₂ χX b c x Fin.elim0 ↔
        Holds L.pt ψ (Sum.elim (L.rvAssign c)
          (L.rvAssign (fun i => rvL L.carrier (polyEval L.point (Fin.append b x) (P i)))))) ∧
      MeasurableSet {x : Fin k → L.carrier | L.HoldsAt₂ χX b c x Fin.elim0} ∧
      {x : Fin k → L.carrier | L.HoldsAt₂ χX b c x Fin.elim0} =
        ⋃ s ∈ {s : Fin r → L.RV | Holds L.pt ψ (Sum.elim (L.rvAssign c) (L.rvAssign s))},
          {x | L.HoldsAt₂ α b s x Fin.elim0} ∧
      Set.PairwiseDisjoint
        {s : Fin r → L.RV | Holds L.pt ψ (Sum.elim (L.rvAssign c) (L.rvAssign s))}
        (fun s => {x : Fin k → L.carrier | L.HoldsAt₂ α b s x Fin.elim0})

/-- `χ_F(L)` (at the parameters `(b, c)`) is the graph of the function `F` on `X_L`, and `F` is a
bijection `X_L → Y_L`. -/
def IsBijGraphL (L : PointedLocalField) {p q k : ℕ}
    (χX χY : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (χF : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin 0)))
    (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (F : (Fin k → L.carrier) → (Fin k → L.carrier)) : Prop :=
  (∀ x y : Fin k → L.carrier, L.HoldsAt₂ χF b c (Fin.append x y) Fin.elim0 ↔
      L.HoldsAt₂ χX b c x Fin.elim0 ∧ y = F x) ∧
  Set.BijOn F {x | L.HoldsAt₂ χX b c x Fin.elim0} {y | L.HoldsAt₂ χY b c y Fin.elim0}

/-- The property of the data `(ξ_i, ε_i, H_i)` in **Theorem 3.6 (2)** (family form), with `H_i`
given by a quantifier-free graph formula `θ_i(b, c; x, y; z, z')`:
* in every model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` (paper I's `ACVFpt`; the paper's `𝕌`) and at every
  `(b, c) ∈ B`, `θ_i` is the graph of a bijection `H_i : D_i → D'_i`, `D_i, D'_i ⊆ VF^k × RV_∞^{l_i}`,
  commuting with the projections to the last `l_i` coordinates (as in Proposition 3.5);
* for every `L ∈ 𝔏` with `p_L > N` and every `(b, c) ∈ B(L)`, `θ_i` is also the graph of a bijection
  commuting with the projections in `L` (so `H_i` is read in `L` through `θ_i`), and for every
  bijection `F_L : X_L → Y_L` whose graph is `χ_F(L)`: the sets `X_{L,i} = ξ_i(L)` form a partition of `X_L`, `ε_i` defines a
  function `ε_{L,i} : X_{L,i} → RV(L)^{l_i}`, and `H_i(x, ε_{L,i}(x)) = (F_L(x), ε_{L,i}(x))` for
  `x ∈ X_{L,i}` (read in `L` through `θ_i`). -/
def Thm36Data {p q k : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q))
    (χX χY : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (χF : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin 0)))
    (N r : ℕ) (l : Fin r → ℕ) (ξ : Fin r → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (ε : (i : Fin r) → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))))
    (θ : (i : Fin r) → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l i + l i)))) :
    Prop :=
  (∀ i, (θ i).IsQF) ∧
  (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
    ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → ∀ i, IsCommutingBij ϖ s (θ i)) ∧
  ∀ L : PointedLocalField, N < L.p →
  ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
  (∀ i, IsCommutingBij L.pt (L.assign b c) (θ i)) ∧
  ∀ F : (Fin k → L.carrier) → (Fin k → L.carrier), IsBijGraphL L χX χY χF b c F →
    (∀ i x, L.HoldsAt₂ (ξ i) b c x Fin.elim0 → L.HoldsAt₂ χX b c x Fin.elim0) ∧
    (∀ x, L.HoldsAt₂ χX b c x Fin.elim0 → ∃! i, L.HoldsAt₂ (ξ i) b c x Fin.elim0) ∧
    (∀ i x, L.HoldsAt₂ (ξ i) b c x Fin.elim0 →
      ∃! z : Fin (l i) → L.RV, L.HoldsAt₂ (ε i) b c x z) ∧
    (∀ i x (z : Fin (l i) → L.RV), L.HoldsAt₂ (ξ i) b c x Fin.elim0 →
      L.HoldsAt₂ (ε i) b c x z →
      (∀ j, z j ≠ rvL L.carrier 0) ∧
        L.HoldsAt₂ (θ i) b c (Fin.append x (F x)) (Fin.append z z))

/-- **Theorem 3.6 (2)**, family form: for `L_RV(ϖ)`-formulas `χ_X`, `χ_Y`, `χ_F` there are `N` and
finitely many triples `(ξ_i, ε_i, H_i)` with the property `Thm36Data`. -/
def Thm36_2 : Prop :=
  ∀ {p q k : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q)), B.IsQF →
  ∀ (χX χY : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (χF : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin 0))),
  ∃ (N r : ℕ) (l : Fin r → ℕ) (ξ : Fin r → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (ε : (i : Fin r) → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))))
    (θ : (i : Fin r) → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l i + l i)))),
    Thm36Data B χX χY χF N r l ξ ε θ

/-! ## Theorem 3.6 (3)

`J_H(x) = vv(Jac H(x))` if the Jacobian of `H` is defined and nonzero at `x`, and `0` otherwise. For
the bijections `H_{i,z}` induced by `H_i` between the fibres over `z`, the function
`(x, z) ↦ J_{H_{i,z}}(x)` is `vv ∘ g_i` for a quantifier-free graph `g_i(b, c; x, z; d)` of a
function into `VF^×` (the canonical presentation `(1, rv ∘ g_i)` in the sense of Lemma I.2.2):
`g_i(x, z)` is the Jacobian of `H_{i,z}` at `x` when it is defined and nonzero, and `1` otherwise.
Arbitrary presentations are treated in the next section. The Jacobian is
special-transformations' `HasVFJacobianAt` (determinant of the partial derivatives), applied to a
local function that agrees with `H_{i,z}` on a ball around `x` contained in the fibre of `D_i`. -/

section JacobianDefs

open SpecialTransformations.Milestone0.Transfer SpecialTransformations.Section3
  SpecialTransformations.Section8

/-- In `K`, at the parameters `s`, the fibre map `H_z : x ↦ y` of the graph formula
`θ(s; x, y; z, z)` has Jacobian `j` at `x`: it agrees on a ball around `x` with a function `F`
(the ball lies in the fibre of the domain over `z`) whose Jacobian at `x` is `j`. -/
def HasFibreJacobian {K : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K) {α : Type}
    (s : α → K) {k l : ℕ} (θ : LRVpt.Formula (α ⊕ (Fin (k + k) ⊕ Fin (l + l))))
    (z : Fin l → K) (x : Fin k → VFType (M := K))
    (j : VFType (M := K)) : Prop :=
  ∃ (F : (Fin k → VFType (M := K)) →
      Fin k → VFType (M := K))
    (ρ : Values.Gamma (M := K)),
    (∀ x' ∈ SpecialTransformations.Section9.vfBall x ρ,
      Holds ϖ θ (Sum.elim s (Sum.elim (Fin.append (fun i => (x' i).val) (fun i => (F x' i).val))
        (Fin.append z z)))) ∧
    SpecialTransformations.Section9.HasVFJacobianAt F x j

/-- In `K`, at the parameters `s`, the graph `g(s; x, z; d)` presents the function
`(x, z) ↦ g(x, z)` on the domain `D` of `θ`, with `g(x, z)` the Jacobian of `H_z` at `x` if it is
defined and nonzero, and `1` otherwise; so `vv ∘ g` is `(x, z) ↦ J_{H_z}(x)`. -/
def PresentsFibreJacobian {K : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K) {α : Type}
    (s : α → K) {k l : ℕ} (θ : LRVpt.Formula (α ⊕ (Fin (k + k) ⊕ Fin (l + l))))
    (g : LRVpt.Formula ((α ⊕ (Fin k ⊕ Fin l)) ⊕ (Fin 1 ⊕ Fin 0))) : Prop :=
  ∀ (x : Fin k → VFType (M := K)) (z : Fin l → K),
    (∃ y : Fin k → K, Holds ϖ θ (Sum.elim s (Sum.elim (Fin.append (fun i => (x i).val) y)
      (Fin.append z z)))) →
    ∀ d : VFType (M := K),
      Holds ϖ g (Sum.elim (Sum.elim s (Sum.elim (fun i => (x i).val) z))
        (Sum.elim (fun _ => d.val) Fin.elim0)) ↔
      ((∃ j, j ≠ 0 ∧ HasFibreJacobian ϖ s θ z x j) →
          d ≠ 0 ∧ HasFibreJacobian ϖ s θ z x d) ∧
        ((¬ ∃ j, j ≠ 0 ∧ HasFibreJacobian ϖ s θ z x j) → d = 1)

end JacobianDefs

/-- In `K`, at the parameters `s`, the form code `σ` defines a function `VF^k → Γ`: each of its
presentations takes a unique value, and it lies in `RV = RV_∞ \ {∞}`. -/
def FormCode.IsTotalIn {K : Type} [LRV.Structure K] (ϖ : K) {α : Type} (s : α → K) {k : ℕ}
    (σ : FormCode (α ⊕ (Fin k ⊕ Fin 0))) : Prop :=
  ∀ y : Fin k → K, (∀ i, iVF (y i)) → ∀ j : Fin σ.r,
    ∃ t : K, IsRVUnit t ∧
      Holds ϖ (σ.pres j).graph (Sum.elim (Sum.elim s (Sum.elim y Fin.elim0)) (fun _ => t)) ∧
      ∀ t' : K, iRV t' →
        Holds ϖ (σ.pres j).graph (Sum.elim (Sum.elim s (Sum.elim y Fin.elim0)) (fun _ => t')) →
          t' = t

open Classical in
/-- `J_L(x)`: for the piece `X_{L,i}` containing `x` and `z = ε_{L,i}(x)`, the normalized valuation
of the value `g_i(b, c; x, z)` in `L` (Convention I.4.2: `∞` if the formulas do not define these
values uniquely, or the value is `0`). -/
def jacobianL (L : PointedLocalField) {p q k r : ℕ} {l : Fin r → ℕ}
    (ξ : Fin r → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (ε : (i : Fin r) → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))))
    (g : (i : Fin r) → LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))) ⊕ (Fin 1 ⊕ Fin 0)))
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (x : Fin k → L.carrier) : WithTop ℚ :=
  if hi : ∃! i, L.HoldsAt₂ (ξ i) b c x Fin.elim0 then
    if hz : ∃! z : Fin (l hi.choose) → L.RV, L.HoldsAt₂ (ε hi.choose) b c x z then
      if hd : ∃! d : L.carrier, Holds L.pt (g hi.choose)
          (Sum.elim (Sum.elim (L.assign b c) (L.assign x hz.choose))
            (L.assign (fun _ => d) Fin.elim0)) then
        if hd.choose = 0 then ⊤ else ((Section2.ordZ L.carrier hd.choose : ℚ) : WithTop ℚ)
      else ⊤
    else ⊤
  else ⊤

/-- **Theorem 3.6 (3)** with the canonical presentations (the form proved first), family form, for
any data `(ξ_i, ε_i, H_i)` as in (2):
* the functions `(x, z) ↦ J_{H_{i,z}}(x)` have quantifier-free presentations `vv ∘ g_i`, where
  `g_i` is the graph of the function `(x, z) ↦` the Jacobian of `H_{i,z}` at `x` if it is defined
  and nonzero, and `1` otherwise (`PresentsFibreJacobian`);
* for such graphs and every definable function `σ : VF^k → Γ` (a quantifier-free form code that
  defines a function in `𝕌` at every point of `B`) there is `N_σ` such that for all `L ∈ 𝔏` with
  `p_L > N_σ`, all `(b, c) ∈ B(L)` and every bijection `F_L : X_L → Y_L` with graph `χ_F(L)`:
  `σ` is a function `L^k → ℚ`, `J_L` is a function `X_L → ℚ` (no value `∞`), and
  ```
  ∫_{Y_L} q_L^{-σ(y)} dμ_L(y) = ∫_{X_L} q_L^{-σ(F_L(x)) - J_L(x)} dμ_L(x).
  ```
The statement for arbitrary presentations, as in the paper, is `Thm36_3`. -/
def Thm36_3Graph : Prop :=
  ∀ {p q k : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q)), B.IsQF →
  ∀ (χX χY : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (χF : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin 0)))
    (N r : ℕ) (l : Fin r → ℕ) (ξ : Fin r → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (ε : (i : Fin r) → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))))
    (θ : (i : Fin r) → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l i + l i)))),
    Thm36Data B χX χY χF N r l ξ ε θ →
    (∃ g : (i : Fin r) →
        LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))) ⊕ (Fin 1 ⊕ Fin 0)),
      (∀ i, (g i).IsQF) ∧
      ∀ (K : Type) [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K), ModelsTheory ϖ ACVFpt →
        ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s →
          ∀ i, PresentsFibreJacobian ϖ s (θ i) (g i)) ∧
    ∀ (g : (i : Fin r) →
        LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))) ⊕ (Fin 1 ⊕ Fin 0))),
      (∀ i, (g i).IsQF) →
      (∀ (K : Type) [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K), ModelsTheory ϖ ACVFpt →
        ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s →
          ∀ i, PresentsFibreJacobian ϖ s (θ i) (g i)) →
    ∀ σ : FormCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)), σ.IsQF →
      (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
        ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → FormCode.IsTotalIn ϖ s σ) →
    ∃ Nσ : ℕ, ∀ L : PointedLocalField, Nσ < L.p →
    ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
    ∀ F : (Fin k → L.carrier) → (Fin k → L.carrier), IsBijGraphL L χX χY χF b c F →
      (∀ y : Fin k → L.carrier,
        σ.valueL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0)) ≠ ⊤) ∧
      (∀ x, L.HoldsAt₂ χX b c x Fin.elim0 → jacobianL L ξ ε g b c x ≠ ⊤) ∧
      ∫⁻ y in {y : Fin k → L.carrier | L.HoldsAt₂ χY b c y Fin.elim0},
          qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0)))
            ∂(haarPi L.carrier k) =
        ∫⁻ x in {x : Fin k → L.carrier | L.HoldsAt₂ χX b c x Fin.elim0},
          qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign b c) (L.assign (F x) Fin.elim0)) +
            jacobianL L ξ ε g b c x) ∂(haarPi L.carrier k)

/-! ## Theorem 3.6 (3) for arbitrary presentations

The paper fixes a presentation of the function `(x, z) ↦ J_{H_{i,z}}(x)` on `D_i` in the sense of
Lemma I.2.2: an integer `n ≥ 1` and a definable function `τ : D_i → RV` with
```
n · J_{H_{i,z}}(x) = vrv(τ(x, z)).
```
In Lean such a presentation is a `PresCode` (the integer `n` and a quantifier-free graph of `τ`),
and `J_L(x)` is its value at `(x, ε_{L,i}(x))` in `L` in the sense of Convention I.4.2
(`PresCode.valueL`). -/

section JacobianPresentations

open SpecialTransformations.Milestone0.Transfer SpecialTransformations.Section3
  SpecialTransformations.Section8

/-- In `K`, at the parameters `s`, the presentation `τ = (n, τ)` presents the function
`(x, z) ↦ J_{H_z}(x)` on the domain `D` of the graph `θ` (Lemma I.2.2). That is, for every
`(x, z) ∈ D`:
* there is a unique `t ∈ RV` with `τ(s; x, z; t)` (and `τ` holds at no other point of `RV_∞`);
* `vrv(t) = n · J_{H_z}(x)`, where `J_{H_z}(x) = vv(d)`, with `d` the Jacobian of `H_z` at `x` if it
  is defined and nonzero, and `d = 1` otherwise.

The value group is written multiplicatively: the last two conditions say `γ = vv(d)` and
`γ^n = vrv(t)`. -/
def PresentsFibreJacobianVal {K : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K) {α : Type}
    (s : α → K) {k l : ℕ} (θ : LRVpt.Formula (α ⊕ (Fin (k + k) ⊕ Fin (l + l))))
    (τ : PresCode (α ⊕ (Fin k ⊕ Fin l))) : Prop :=
  ∀ (x : Fin k → VFType (M := K)) (z : Fin l → K),
    (∃ y : Fin k → K, Holds ϖ θ (Sum.elim s (Sum.elim (Fin.append (fun i => (x i).val) y)
      (Fin.append z z)))) →
    ∃ (t : DiamondIntegral.Section2.RV K) (d : VFType (M := K)) (γ : Section2.Γ K),
      (∀ t' : K, iRV t' →
        (Holds ϖ τ.graph (Sum.elim (Sum.elim s (Sum.elim (fun i => (x i).val) z))
          (fun _ => t')) ↔ t' = t.val.val)) ∧
      d ≠ 0 ∧
      ((∃ j, j ≠ 0 ∧ HasFibreJacobian ϖ s θ z x j) → HasFibreJacobian ϖ s θ z x d) ∧
      ((¬ ∃ j, j ≠ 0 ∧ HasFibreJacobian ϖ s θ z x j) → d = 1) ∧
      γ.val = Values.vfValueHom d ∧
      γ ^ τ.n = DiamondIntegral.Section2.rvFiniteValue t

end JacobianPresentations

/-- The presentations `τ_i` of the functions `(x, z) ↦ J_{H_{i,z}}(x)`, for the graphs `θ_i` of
the bijections `H_i`, are valid over `B`:
* every `τ_i` is quantifier-free (Convention I.4.2);
* in every model of `ACVFpt` and at every point of `B`, `τ_i` presents `(x, z) ↦ J_{H_{i,z}}(x)` on
  the domain of `θ_i` (`PresentsFibreJacobianVal`). -/
def JacPresValid {p q k r : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q)) {l : Fin r → ℕ}
    (θ : (i : Fin r) → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l i + l i))))
    (τ : (i : Fin r) → PresCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i)))) : Prop :=
  (∀ i, (τ i).IsQF) ∧
  ∀ (K : Type) [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K), ModelsTheory ϖ ACVFpt →
    ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s →
      ∀ i, PresentsFibreJacobianVal ϖ s (θ i) (τ i)

open Classical in
/-- `J_L(x)` for presentations `τ_i` of `(x, z) ↦ J_{H_{i,z}}(x)`: for the piece `X_{L,i}` containing
`x` and `z = ε_{L,i}(x)`, the value of `τ_i` at `(x, z)` in `L` in the sense of Convention I.4.2
(`PresCode.valueL`: `vrv(t)/n` for the unique `t ∈ RV(L)` with `L ⊨ τ_i(b, c; x, z; t)`, and `∞`
if there is no such `t` or more than one). It is `∞` if `x` lies in no piece or in several, or if
`ε_i` does not define a unique value at `x`. -/
def jacobianPresL (L : PointedLocalField) {p q k r : ℕ} {l : Fin r → ℕ}
    (ξ : Fin r → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (ε : (i : Fin r) → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))))
    (τ : (i : Fin r) → PresCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))))
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (x : Fin k → L.carrier) : WithTop ℚ :=
  if hi : ∃! i, L.HoldsAt₂ (ξ i) b c x Fin.elim0 then
    if hz : ∃! z : Fin (l hi.choose) → L.RV, L.HoldsAt₂ (ε hi.choose) b c x z then
      (τ hi.choose).valueL L (Sum.elim (L.assign b c) (L.assign x hz.choose))
    else ⊤
  else ⊤

/-- **Theorem 3.6 (3)**, family form, for any data `(ξ_i, ε_i, H_i)` as in (2).
* The functions `(x, z) ↦ J_{H_{i,z}}(x)` on `D_i` are definable over `𝕊_ϖ`: they have valid
  presentations (Lemma I.2.2, `JacPresValid`).
* Fix valid presentations `τ_i`, and let `J_L` be their value (`jacobianPresL`). For every function
  `σ : VF^k → Γ` definable over `𝕊_ϖ` and given with a presentation as in Convention I.4.2 (a
  quantifier-free form code that defines a function in `𝕌` at every point of `B`) there is
  `N_σ ≥ N` such that for all `L ∈ 𝔏` with `p_L > N_σ`, all `(b, c) ∈ B(L)` and every bijection
  `F_L : X_L → Y_L` with graph `χ_F(L)`:
  (a) `σ` takes values in `ℚ` on `L^k`, and `J_L` takes values in `ℚ` on `X_L`;
  (b) the change of variables formula holds:
  ```
  ∫_{Y_L} q_L^{-σ(y)} dμ_L(y) = ∫_{X_L} q_L^{-σ(F_L(x)) - J_L(x)} dμ_L(x).
  ```
The last sentence of (3), on another choice of the presentations, is `Thm36_3Indep`. -/
def Thm36_3 : Prop :=
  ∀ {p q k : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q)), B.IsQF →
  ∀ (χX χY : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (χF : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin 0)))
    (N r : ℕ) (l : Fin r → ℕ) (ξ : Fin r → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (ε : (i : Fin r) → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))))
    (θ : (i : Fin r) → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l i + l i)))),
    Thm36Data B χX χY χF N r l ξ ε θ →
    (∃ τ : (i : Fin r) → PresCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))),
      JacPresValid B θ τ) ∧
    ∀ τ : (i : Fin r) → PresCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))),
      JacPresValid B θ τ →
    ∀ σ : FormCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)), σ.IsQF →
      (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
        ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → FormCode.IsTotalIn ϖ s σ) →
    ∃ Nσ : ℕ, N ≤ Nσ ∧ ∀ L : PointedLocalField, Nσ < L.p →
    ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
    ∀ F : (Fin k → L.carrier) → (Fin k → L.carrier), IsBijGraphL L χX χY χF b c F →
      ((∀ y : Fin k → L.carrier,
          σ.valueL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0)) ≠ ⊤) ∧
        (∀ x, L.HoldsAt₂ χX b c x Fin.elim0 → jacobianPresL L ξ ε τ b c x ≠ ⊤)) ∧
      ∫⁻ y in {y : Fin k → L.carrier | L.HoldsAt₂ χY b c y Fin.elim0},
          qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign b c) (L.assign y Fin.elim0)))
            ∂(haarPi L.carrier k) =
        ∫⁻ x in {x : Fin k → L.carrier | L.HoldsAt₂ χX b c x Fin.elim0},
          qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign b c) (L.assign (F x) Fin.elim0)) +
            jacobianPresL L ξ ε τ b c x) ∂(haarPi L.carrier k)

/-- **Theorem 3.6 (3)**, last sentence, family form: another choice of the presentations changes
`J_L` only for finitely many values of `p_L`. For data `(ξ_i, ε_i, H_i)` as in (2) and two valid
families of presentations `τ¹`, `τ²` there is `N'` such that for all `L ∈ 𝔏` with `p_L > N'` and all
`(b, c) ∈ B(L)`:
* for every `i` and every `(x, z) ∈ D_i(L)` (that is, `L ⊨ θ_i(b, c; x, y; z, z)` for some
  `y ∈ L^k`), the two presentations take the same value at `(x, z)` in `L`;
* in particular, for every bijection `F_L : X_L → Y_L` with graph `χ_F(L)`, the two functions
  `J_L` agree on `X_L`. -/
def Thm36_3Indep : Prop :=
  ∀ {p q k : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q)), B.IsQF →
  ∀ (χX χY : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (χF : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin 0)))
    (N r : ℕ) (l : Fin r → ℕ) (ξ : Fin r → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (ε : (i : Fin r) → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))))
    (θ : (i : Fin r) → LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l i + l i)))),
    Thm36Data B χX χY χF N r l ξ ε θ →
    ∀ τ₁ τ₂ : (i : Fin r) → PresCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))),
      JacPresValid B θ τ₁ → JacPresValid B θ τ₂ →
    ∃ N' : ℕ, ∀ L : PointedLocalField, N' < L.p →
    ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
      (∀ i (x y : Fin k → L.carrier) (z : Fin (l i) → L.RV),
        L.HoldsAt₂ (θ i) b c (Fin.append x y) (Fin.append z z) →
        (τ₁ i).valueL L (Sum.elim (L.assign b c) (L.assign x z)) =
          (τ₂ i).valueL L (Sum.elim (L.assign b c) (L.assign x z))) ∧
      ∀ F : (Fin k → L.carrier) → (Fin k → L.carrier), IsBijGraphL L χX χY χF b c F →
        ∀ x, L.HoldsAt₂ χX b c x Fin.elim0 →
          jacobianPresL L ξ ε τ₁ b c x = jacobianPresL L ξ ε τ₂ b c x

/-! ## Remark 3.4 -/

/-- **Remark 3.4** (the example): over `ℚ((t))` the origin is the only rational point of the curve
`y₁² = 2 y₂²`, and it is not isolated: already over `ℝ((t)) ⊇ ℚ((t))` (with the `t`-adic
valuation, `HahnSeries.order`) the curve has nonzero points of arbitrarily large valuation. -/
def Rem34 : Prop :=
  (∀ y₁ y₂ : LaurentSeries ℚ, y₁ ^ 2 = 2 * y₂ ^ 2 → y₁ = 0 ∧ y₂ = 0) ∧
  ∀ N : ℤ, ∃ y₁ y₂ : LaurentSeries ℝ, y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ y₁ ^ 2 = 2 * y₂ ^ 2 ∧
    N ≤ y₁.order ∧ N ≤ y₂.order

end SpecializingHK.PaperII.Section3
