import SpecializingHK.PaperII.Section3.Statements
import Section6.ExpandedRestriction
import Section6.NativeRV

/-!
# Paper II, Section 3: normal form for VF-quantifier-free formulas

Proves `SpecializingHK.PaperII.Section3.NormalFormVFQF` (`normalFormVFQF`): in a well-sorted
formula of `Expanded E = L_RV ⊕ E` without quantifiers of sort `VF`, with free variables `a : A`
of sort `VF` and `t : R` of sort `RV`, every `VF`-term is a polynomial term in `a`, every
`VF`-equation `P = Q` is equivalent in models of `HenselianTheory.expanded E` to `rv(P - Q) = 0`,
and `memVF(P)` holds on sorted assignments. Replacing the finitely many occurring terms `rv(P_i(a))`
by fresh `RV` free variables yields an equivalent `IsVFQF` formula all of whose variables have
sort `RV`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section6

namespace SpecializingHK.PaperII.Section3

private abbrev VFPoly (E : _root_.FirstOrder.Language.{0, 0}) (A : Type) : Type :=
  {p : (Expanded E).Term A // IsVFPolyTerm p}

private def vfZeroTerm {E : _root_.FirstOrder.Language.{0, 0}} {α : Type} : (Expanded E).Term α :=
  Term.func (Sum.inl Fn.vfZero) Fin.elim0

private def rvZeroTerm {E : _root_.FirstOrder.Language.{0, 0}} {α : Type} : (Expanded E).Term α :=
  Term.func (Sum.inl Fn.rvZero) Fin.elim0

private def vfSubTerm {E : _root_.FirstOrder.Language.{0, 0}} {α : Type}
    (p q : (Expanded E).Term α) : (Expanded E).Term α :=
  Term.func (Sum.inl Fn.vfAdd) ![p, Term.func (Sum.inl Fn.vfNeg) ![q] ]

private theorem isVFPolyTerm_vfZero {E : _root_.FirstOrder.Language.{0, 0}} {α : Type} :
    IsVFPolyTerm (vfZeroTerm (E := E) (α := α)) :=
  IsVFPolyTerm.func Fn.vfZero trivial Fin.elim0 (fun i => i.elim0)

private theorem isVFPolyTerm_vfSub {E : _root_.FirstOrder.Language.{0, 0}} {α : Type}
    {p q : (Expanded E).Term α} (hp : IsVFPolyTerm p) (hq : IsVFPolyTerm q) :
    IsVFPolyTerm (vfSubTerm p q) := by
  refine IsVFPolyTerm.func Fn.vfAdd trivial _ (fun i => ?_)
  fin_cases i
  · exact hp
  · refine IsVFPolyTerm.func Fn.vfNeg trivial _ (fun j => ?_)
    fin_cases j
    exact hq

/-- Extract the underlying `VF` polynomial term in the `A`-variables from a term whose
`RV` and bound variables have sort `RV`. Non-`VF` branches are sent to `0` and are unreachable
for well-sorted `VF` terms. -/
private def polyTerm {E : _root_.FirstOrder.Language.{0, 0}} {A R : Type} {n : ℕ} :
    (Expanded E).Term ((A ⊕ R) ⊕ Fin n) → (Expanded E).Term A
  | .var (.inl (.inl a)) => .var a
  | .var _ => vfZeroTerm
  | .func f ts =>
    match f with
    | .inr _ => vfZeroTerm
    | .inl .vfZero => .func (.inl .vfZero) (fun i => polyTerm (ts i))
    | .inl .vfOne => .func (.inl .vfOne) (fun i => polyTerm (ts i))
    | .inl .vfAdd => .func (.inl .vfAdd) (fun i => polyTerm (ts i))
    | .inl .vfNeg => .func (.inl .vfNeg) (fun i => polyTerm (ts i))
    | .inl .vfMul => .func (.inl .vfMul) (fun i => polyTerm (ts i))
    | .inl _ => vfZeroTerm

private theorem isVFPolyTerm_polyTerm {E : _root_.FirstOrder.Language.{0, 0}} {A R : Type} {n : ℕ}
    (t : (Expanded E).Term ((A ⊕ R) ⊕ Fin n)) : IsVFPolyTerm (polyTerm t) := by
  induction t with
  | var i =>
    rcases i with (a | r) | i
    · exact IsVFPolyTerm.var a
    · exact isVFPolyTerm_vfZero
    · exact isVFPolyTerm_vfZero
  | func f ts ih =>
    cases f with
    | inr f => exact isVFPolyTerm_vfZero
    | inl f =>
      cases f with
      | vfZero => exact IsVFPolyTerm.func .vfZero trivial _ ih
      | vfOne => exact IsVFPolyTerm.func .vfOne trivial _ ih
      | vfAdd => exact IsVFPolyTerm.func .vfAdd trivial _ ih
      | vfNeg => exact IsVFPolyTerm.func .vfNeg trivial _ ih
      | vfMul => exact IsVFPolyTerm.func .vfMul trivial _ ih
      | rvOne | rvZero | rvMul | rvInv | kAdd | kNeg | rvMap => exact isVFPolyTerm_vfZero

private def mkPoly {E : _root_.FirstOrder.Language.{0, 0}} {A R : Type} {n : ℕ}
    (t : (Expanded E).Term ((A ⊕ R) ⊕ Fin n)) : VFPoly E A :=
  ⟨polyTerm t, isVFPolyTerm_polyTerm t⟩

private def mkPolySub {E : _root_.FirstOrder.Language.{0, 0}} {A R : Type} {n : ℕ}
    (t u : (Expanded E).Term ((A ⊕ R) ⊕ Fin n)) : VFPoly E A :=
  ⟨vfSubTerm (polyTerm t) (polyTerm u),
    isVFPolyTerm_vfSub (isVFPolyTerm_polyTerm t) (isVFPolyTerm_polyTerm u)⟩

private theorem polyTerm_realize {E : _root_.FirstOrder.Language.{0, 0}} {A R M : Type} {n : ℕ}
    [(Expanded E).Structure M]
    (t : (Expanded E).Term ((A ⊕ R) ⊕ Fin n))
    (ht : RVTermSupport.termSort RVAbstraction.sourceSort t = some .vf)
    (a : A → M) (tR : R → M) (x : Fin n → M) :
    (polyTerm t).realize a = t.realize (Sum.elim (Sum.elim a tR) x) := by
  induction t with
  | var i =>
    rcases i with (a₀ | r) | i
    · rfl
    · cases ht
    · cases ht
  | func f ts ih =>
    obtain ⟨harg, hres⟩ := (RVTermSupport.termSort_func RVAbstraction.sourceSort f ts).mp ht
    cases f with
    | inr f => cases hres
    | inl f =>
      cases f with
      | vfZero | vfOne =>
        change Structure.funMap (L := Expanded E) (.inl _) _ =
          Structure.funMap (L := Expanded E) (.inl _) _
        congr 1
        funext i
        exact i.elim0
      | vfAdd | vfNeg | vfMul =>
        change Structure.funMap (L := Expanded E) (.inl _) _ =
          Structure.funMap (L := Expanded E) (.inl _) _
        congr 1
        funext i
        exact ih i (harg i)
      | rvOne | rvZero | rvMul | rvInv | kAdd | kNeg | rvMap => cases hres

/-- Replace every `rv(P)` inside an `RV`-sorted term by the fresh `RV` free variable naming `P`. -/
private def trTerm {E : _root_.FirstOrder.Language.{0, 0}} {A R : Type} {n : ℕ} :
    (Expanded E).Term ((A ⊕ R) ⊕ Fin n) → (Expanded E).Term ((R ⊕ VFPoly E A) ⊕ Fin n)
  | .var (.inl (.inl _)) => rvZeroTerm
  | .var (.inl (.inr r)) => .var (.inl (.inl r))
  | .var (.inr i) => .var (.inr i)
  | .func f ts =>
    match f with
    | .inr f => .func (.inr f) (fun i => trTerm (ts i))
    | .inl .rvMap => .var (.inl (.inr (mkPoly (ts 0))))
    | .inl .rvZero => .func (.inl .rvZero) (fun i => trTerm (ts i))
    | .inl .rvOne => .func (.inl .rvOne) (fun i => trTerm (ts i))
    | .inl .rvMul => .func (.inl .rvMul) (fun i => trTerm (ts i))
    | .inl .rvInv => .func (.inl .rvInv) (fun i => trTerm (ts i))
    | .inl .kAdd => .func (.inl .kAdd) (fun i => trTerm (ts i))
    | .inl .kNeg => .func (.inl .kNeg) (fun i => trTerm (ts i))
    | .inl _ => rvZeroTerm

private theorem termSort_rvZero {E : _root_.FirstOrder.Language.{0, 0}} {α : Type}
    (s : α → SortTag) : RVTermSupport.termSort s (rvZeroTerm (E := E)) = some .rv :=
  (RVTermSupport.termSort_func s (.inl Fn.rvZero) Fin.elim0).mpr ⟨fun i => i.elim0, rfl⟩

private theorem trTerm_sort {E : _root_.FirstOrder.Language.{0, 0}} {A R : Type} {n : ℕ}
    (t : (Expanded E).Term ((A ⊕ R) ⊕ Fin n)) :
    RVTermSupport.termSort
      (Sum.elim (fun _ : R ⊕ VFPoly E A => SortTag.rv) (fun _ : Fin n => SortTag.rv))
      (trTerm t) = some .rv := by
  induction t with
  | var i =>
    rcases i with (a | r) | i
    · exact termSort_rvZero _
    · rfl
    · rfl
  | func f ts ih =>
    cases f with
    | inr f =>
      exact (RVTermSupport.termSort_func _ (.inr f) _).mpr ⟨ih, rfl⟩
    | inl f =>
      cases f with
      | vfZero | vfOne | vfAdd | vfNeg | vfMul => exact termSort_rvZero _
      | rvMap => rfl
      | rvZero =>
        exact (RVTermSupport.termSort_func _ (.inl .rvZero) _).mpr ⟨fun i => i.elim0, rfl⟩
      | rvOne =>
        exact (RVTermSupport.termSort_func _ (.inl .rvOne) _).mpr ⟨fun i => i.elim0, rfl⟩
      | rvMul =>
        exact (RVTermSupport.termSort_func _ (.inl .rvMul) _).mpr ⟨ih, rfl⟩
      | rvInv =>
        exact (RVTermSupport.termSort_func _ (.inl .rvInv) _).mpr ⟨ih, rfl⟩
      | kAdd =>
        exact (RVTermSupport.termSort_func _ (.inl .kAdd) _).mpr ⟨ih, rfl⟩
      | kNeg =>
        exact (RVTermSupport.termSort_func _ (.inl .kNeg) _).mpr ⟨ih, rfl⟩

private theorem trTerm_realize {E : _root_.FirstOrder.Language.{0, 0}} {A R M : Type} {n : ℕ}
    [(Expanded E).Structure M]
    (t : (Expanded E).Term ((A ⊕ R) ⊕ Fin n))
    (ht : RVTermSupport.termSort RVAbstraction.sourceSort t = some .rv)
    (a : A → M) (tR : R → M) (x : Fin n → M) :
    (trTerm t).realize (Sum.elim (Sum.elim tR (fun p => (rvTermE p.val).realize a)) x) =
      t.realize (Sum.elim (Sum.elim a tR) x) := by
  induction t with
  | var i =>
    rcases i with (a₀ | r) | i
    · cases ht
    · rfl
    · rfl
  | func f ts ih =>
    obtain ⟨harg, hres⟩ := (RVTermSupport.termSort_func RVAbstraction.sourceSort f ts).mp ht
    cases f with
    | inr f =>
      change Structure.funMap (L := Expanded E) (.inr f) _ =
        Structure.funMap (L := Expanded E) (.inr f) _
      congr 1
      funext i
      exact ih i (harg i)
    | inl f =>
      cases f with
      | vfZero | vfOne | vfAdd | vfNeg | vfMul => cases hres
      | rvZero | rvOne =>
        change Structure.funMap (L := Expanded E) (.inl _) _ =
          Structure.funMap (L := Expanded E) (.inl _) _
        congr 1
        funext i
        exact i.elim0
      | rvMul | rvInv | kAdd | kNeg =>
        change Structure.funMap (L := Expanded E) (.inl _) _ =
          Structure.funMap (L := Expanded E) (.inl _) _
        congr 1
        funext i
        exact ih i (harg i)
      | rvMap =>
        change (rvTermE (polyTerm (ts 0))).realize a =
          Structure.funMap (L := Expanded E) (.inl Fn.rvMap) _
        change Structure.funMap (L := Expanded E) (.inl Fn.rvMap) _ =
          Structure.funMap (L := Expanded E) (.inl Fn.rvMap) _
        congr 1
        funext i
        fin_cases i
        exact polyTerm_realize (ts 0) (harg 0) a tR x

private theorem models_valuedField {E : _root_.FirstOrder.Language.{0, 0}} {M : Type}
    [(Expanded E).Structure M] (hM : M ⊨ HenselianTheory.expanded E) :
    let _ : LRV.Structure M := (LHom.sumInl : LRV →ᴸ Expanded E).reduct M
    M ⊨ HenselianTheory.valuedField := by
  let i : LRV →ᴸ Expanded E := LHom.sumInl
  let _ : LRV.Structure M := i.reduct M
  have hcan : M ⊨ HenselianTheory.canonicalHen00 :=
    (LHom.onTheory_model i HenselianTheory.canonicalHen00).mp (hM.mono Set.subset_union_left)
  exact hcan.mono (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h))))

private theorem isVFPolyTerm_tagEval {E : _root_.FirstOrder.Language.{0, 0}} {A M : Type}
    [(Expanded E).Structure M] (hM : M ⊨ HenselianTheory.expanded E)
    (a : A → M) (ha : ∀ i, ExpandedLogic.tagEval (E := E) .vf (a i))
    {p : (Expanded E).Term A} (hp : IsVFPolyTerm p) :
    ExpandedLogic.tagEval (E := E) .vf (p.realize a) := by
  let _ : LRV.Structure M := (LHom.sumInl : LRV →ᴸ Expanded E).reduct M
  have hvf : M ⊨ HenselianTheory.valuedField := models_valuedField hM
  induction hp with
  | var i => exact ha i
  | func f hf ts _ ih =>
    cases f with
    | vfZero =>
      have h0 : (Term.func (L := Expanded E) (.inl Fn.vfZero) ts).realize a =
          Transfer.iVFZero (M := M) := by
        change Structure.funMap (L := LRV) Fn.vfZero _ = Structure.funMap (L := LRV) Fn.vfZero _
        congr 1
        exact Subsingleton.elim _ _
      rw [h0]
      exact NativeField.vf_zero_mem hvf
    | vfOne =>
      have h1 : (Term.func (L := Expanded E) (.inl Fn.vfOne) ts).realize a =
          Transfer.iVFOne (M := M) := by
        change Structure.funMap (L := LRV) Fn.vfOne _ = Structure.funMap (L := LRV) Fn.vfOne _
        congr 1
        exact Subsingleton.elim _ _
      rw [h1]
      exact NativeField.vf_one_mem hvf
    | vfAdd =>
      have hadd : (Term.func (L := Expanded E) (.inl Fn.vfAdd) ts).realize a =
          iVFAdd ((ts 0).realize a) ((ts 1).realize a) := by
        change Structure.funMap (L := LRV) Fn.vfAdd _ = Structure.funMap (L := LRV) Fn.vfAdd _
        congr 1
        funext i
        fin_cases i <;> rfl
      rw [hadd]
      exact NativeField.vf_add_mem hvf (ih 0) (ih 1)
    | vfNeg =>
      have hneg : (Term.func (L := Expanded E) (.inl Fn.vfNeg) ts).realize a =
          iVFNeg ((ts 0).realize a) := by
        change Structure.funMap (L := LRV) Fn.vfNeg _ = Structure.funMap (L := LRV) Fn.vfNeg _
        congr 1
        funext i
        fin_cases i
        rfl
      rw [hneg]
      exact NativeField.vf_neg_mem hvf (ih 0)
    | vfMul =>
      have hmul : (Term.func (L := Expanded E) (.inl Fn.vfMul) ts).realize a =
          iVFMul ((ts 0).realize a) ((ts 1).realize a) := by
        change Structure.funMap (L := LRV) Fn.vfMul _ = Structure.funMap (L := LRV) Fn.vfMul _
        congr 1
        funext i
        fin_cases i <;> rfl
      rw [hmul]
      exact NativeField.vf_mul_mem hvf (ih 0) (ih 1)
    | rvOne | rvZero | rvMul | rvInv | kAdd | kNeg | rvMap => exact False.elim hf

private theorem vf_eq_iff_rv_sub_eq_rvZero {E : _root_.FirstOrder.Language.{0, 0}} {A M : Type}
    [(Expanded E).Structure M] (hM : M ⊨ HenselianTheory.expanded E)
    (a : A → M) (ha : ∀ i, ExpandedLogic.tagEval (E := E) .vf (a i))
    {p q : (Expanded E).Term A} (hp : IsVFPolyTerm p) (hq : IsVFPolyTerm q) :
    p.realize a = q.realize a ↔
      (rvTermE (vfSubTerm p q)).realize a =
        Structure.funMap (L := Expanded E) (.inl Fn.rvZero) Fin.elim0 := by
  let _ : LRV.Structure M := (LHom.sumInl : LRV →ᴸ Expanded E).reduct M
  have _ : M ⊨ HenselianTheory.valuedField := models_valuedField hM
  let _ : Field (NativeField.VF M) := NativeField.vfFieldOfModel
  let x : NativeField.VF M := ⟨p.realize a, isVFPolyTerm_tagEval hM a ha hp⟩
  let y : NativeField.VF M := ⟨q.realize a, isVFPolyTerm_tagEval hM a ha hq⟩
  have hsub : (rvTermE (vfSubTerm p q)).realize a = iRv (x + -y).1 := by
    change Structure.funMap (L := LRV) Fn.rvMap _ = Structure.funMap (L := LRV) Fn.rvMap _
    congr 1
    funext i
    fin_cases i
    change Structure.funMap (L := LRV) Fn.vfAdd _ = Structure.funMap (L := LRV) Fn.vfAdd _
    congr 1
    funext j
    fin_cases j
    · rfl
    · change Structure.funMap (L := LRV) Fn.vfNeg _ = Structure.funMap (L := LRV) Fn.vfNeg _
      congr 1
      funext k
      fin_cases k
      rfl
  rw [hsub]
  change x.1 = y.1 ↔ iRv (x + -y).1 = iRVZero
  have hxy : x.1 = y.1 ↔ x = y := Subtype.ext_iff.symm
  have hsub0 : x = y ↔ x + -y = 0 := (add_neg_eq_zero (a := x) (b := y)).symm
  exact hxy.trans (hsub0.trans (NativeRV.encodedRv_zero_iff (x + -y)).symm)

private theorem snoc_rv {n : ℕ} :
    Fin.snoc (α := fun _ => SortTag) (fun _ : Fin n => SortTag.rv) SortTag.rv =
      fun _ => SortTag.rv := by
  funext i
  cases i using Fin.lastCases <;> simp

private theorem normalForm_rvRel {E : _root_.FirstOrder.Language.{0, 0}} {A R : Type} {n k : ℕ}
    (r : (Expanded E).Relations k) (hr : ∀ i, ExpandedLogic.relationSort r i = .rv)
    (ts : Fin k → (Expanded E).Term ((A ⊕ R) ⊕ Fin n))
    (hs : ∀ i, RVTermSupport.termSort RVAbstraction.sourceSort (ts i) =
      some (ExpandedLogic.relationSort r i)) :
    ∃ ψ : (Expanded E).BoundedFormula (R ⊕ VFPoly E A) n,
      ExpandedLogic.IsVFQF ψ ∧
      ExpandedLogic.WellSorted (fun _ => SortTag.rv) (fun _ => SortTag.rv) ψ ∧
      ∀ (M : Type) [(Expanded E).Structure M], M ⊨ HenselianTheory.expanded E →
        ∀ (a : A → M) (t : R → M) (x : Fin n → M),
          (∀ i, ExpandedLogic.tagEval (E := E) .vf (a i)) →
          (∀ j, ExpandedLogic.tagEval (E := E) .rv (t j)) →
          (∀ j, ExpandedLogic.tagEval (E := E) .rv (x j)) →
          ((BoundedFormula.rel r ts).Realize (Sum.elim a t) x ↔
            ψ.Realize (Sum.elim t (fun p => (rvTermE p.val).realize a)) x) := by
  refine ⟨.rel r (fun i => trTerm (ts i)), .atomic (.rel _ _),
    .rel r _ (fun i => by rw [hr i]; exact trTerm_sort (ts i)), ?_⟩
  intro M _ _ a tR x _ _ _
  change Structure.RelMap (L := Expanded E) r _ ↔ Structure.RelMap (L := Expanded E) r _
  have he : (fun i => (ts i).realize (Sum.elim (Sum.elim a tR) x)) =
      fun i => (trTerm (ts i)).realize
        (Sum.elim (Sum.elim tR (fun p => (rvTermE p.val).realize a)) x) :=
    funext fun i => (trTerm_realize (ts i) (by rw [← hr i]; exact hs i) a tR x).symm
  rw [he]

private theorem normalForm_bounded {E : _root_.FirstOrder.Language.{0, 0}} {A R : Type} {n : ℕ}
    (φ : (Expanded E).BoundedFormula (A ⊕ R) n)
    (hQ : ExpandedLogic.IsVFQF φ)
    (hS : ExpandedLogic.WellSorted
      (Sum.elim (fun _ => SortTag.vf) (fun _ => SortTag.rv))
      (fun _ => SortTag.rv) φ) :
    ∃ ψ : (Expanded E).BoundedFormula (R ⊕ VFPoly E A) n,
      ExpandedLogic.IsVFQF ψ ∧
      ExpandedLogic.WellSorted (fun _ => SortTag.rv) (fun _ => SortTag.rv) ψ ∧
      ∀ (M : Type) [(Expanded E).Structure M], M ⊨ HenselianTheory.expanded E →
        ∀ (a : A → M) (t : R → M) (x : Fin n → M),
          (∀ i, ExpandedLogic.tagEval (E := E) .vf (a i)) →
          (∀ j, ExpandedLogic.tagEval (E := E) .rv (t j)) →
          (∀ k, ExpandedLogic.tagEval (E := E) .rv (x k)) →
          (φ.Realize (Sum.elim a t) x ↔
            ψ.Realize (Sum.elim t (fun p => (rvTermE p.val).realize a)) x) := by
  induction hQ with
  | falsum =>
    exact ⟨⊥, .falsum, .falsum _, fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | atomic h =>
    cases h with
    | equal t u =>
      cases hS with
      | @equal _ _ s _ _ ht hu =>
        cases s with
        | rv =>
          refine ⟨.equal (trTerm t) (trTerm u), .atomic (.equal _ _),
            .equal (trTerm_sort t) (trTerm_sort u), ?_⟩
          intro M _ _ a tR x _ _ _
          change t.realize _ = u.realize _ ↔ (trTerm t).realize _ = (trTerm u).realize _
          rw [trTerm_realize t ht a tR x, trTerm_realize u hu a tR x]
        | vf =>
          refine ⟨.equal (.var (.inl (.inr (mkPolySub t u)))) rvZeroTerm,
            .atomic (.equal _ _), .equal rfl (termSort_rvZero _), ?_⟩
          intro M _ hM a tR x ha _ _
          change t.realize _ = u.realize _ ↔
            (rvTermE (vfSubTerm (polyTerm t) (polyTerm u))).realize a =
              (rvZeroTerm (E := E)).realize _
          rw [← polyTerm_realize t ht a tR x, ← polyTerm_realize u hu a tR x]
          have hz : (rvZeroTerm (E := E)).realize
              (Sum.elim (Sum.elim tR (fun p : VFPoly E A => (rvTermE p.val).realize a)) x) =
              Structure.funMap (L := Expanded E) (.inl Fn.rvZero) Fin.elim0 := by
            change Structure.funMap (L := Expanded E) (.inl Fn.rvZero) _ = _
            congr 1
            exact Subsingleton.elim _ _
          rw [hz]
          exact vf_eq_iff_rv_sub_eq_rvZero hM a ha
            (isVFPolyTerm_polyTerm t) (isVFPolyTerm_polyTerm u)
    | rel r ts =>
      cases hS with
      | rel r ts hs =>
        cases r with
        | inr rE => exact normalForm_rvRel (.inr rE) (fun _ => rfl) ts hs
        | inl rL =>
          cases rL with
          | memVF =>
            refine ⟨⊥ ⟹ ⊥, .imp .falsum .falsum, .imp (.falsum _) (.falsum _), ?_⟩
            intro M _ hM a tR x ha _ _
            have hval : (fun i : Fin 1 => (ts i).realize (Sum.elim (Sum.elim a tR) x)) =
                ![(polyTerm (ts 0)).realize a] := by
              funext i
              fin_cases i
              exact (polyTerm_realize (ts 0) (hs 0) a tR x).symm
            have hmem : Structure.RelMap (L := Expanded E) (.inl Rel.memVF)
                (fun i : Fin 1 => (ts i).realize (Sum.elim (Sum.elim a tR) x)) := by
              rw [hval]
              exact isVFPolyTerm_tagEval hM a ha (isVFPolyTerm_polyTerm (ts 0))
            exact iff_of_true hmem (fun h => h)
          | memRV => exact normalForm_rvRel (.inl .memRV) (fun _ => rfl) ts hs
          | memUnits => exact normalForm_rvRel (.inl .memUnits) (fun _ => rfl) ts hs
          | rvLe => exact normalForm_rvRel (.inl .rvLe) (fun _ => rfl) ts hs
  | imp _ _ ih₁ ih₂ =>
    cases hS with
    | imp h₁ h₂ =>
      obtain ⟨ψ₁, hQ₁, hS₁, hE₁⟩ := ih₁ h₁
      obtain ⟨ψ₂, hQ₂, hS₂, hE₂⟩ := ih₂ h₂
      refine ⟨ψ₁.imp ψ₂, .imp hQ₁ hQ₂, .imp hS₁ hS₂, ?_⟩
      intro M _ hM a tR x ha ht hx
      exact imp_congr (hE₁ M hM a tR x ha ht hx) (hE₂ M hM a tR x ha ht hx)
  | @all_rv m φ _ ih =>
    generalize heq : ExpandedLogic.allSorted .rv φ = θ at hS
    cases hS with
    | falsum | equal | rel | imp => cases heq
    | @all _ _ s χ hχ =>
      have hφχ : φ = χ := by
        unfold ExpandedLogic.allSorted at heq
        injection heq with _ hb
        exact (BoundedFormula.imp.inj hb).2
      subst χ
      have hs : s = .rv := by
        cases s with
        | rv => rfl
        | vf =>
          unfold ExpandedLogic.allSorted ExpandedLogic.guardAtom ExpandedLogic.sortRelation at heq
          cases heq
      subst s
      rw [snoc_rv] at hχ
      obtain ⟨ψ, hQψ, hSψ, hEψ⟩ := ih hχ
      refine ⟨ExpandedLogic.allSorted .rv ψ, .all_rv hQψ,
        .all (by rw [snoc_rv]; exact hSψ), ?_⟩
      intro M _ hM a tR x ha ht hx
      simp only [ExpandedLogic.allSorted_realize]
      exact forall_congr' fun b => imp_congr_right fun hb =>
        hEψ M hM a tR (Fin.snoc x b) ha ht
          (by simpa only [snoc_rv] using ExpandedLogic.sorted_snoc hx hb)

/-- In a well-sorted `L_RV^+`-formula without quantifiers of sort `VF`, with free variables `a` of
sort `VF` and `t` of sort `RV`, the variables `a` occur only through finitely many terms
`rv(P_i(a))` with `P_i` polynomial: the formula is equivalent, modulo the expanded henselian
theory, to `ψ(t, rv(P_1(a)), …, rv(P_r(a)))` with `ψ` all of whose variables, free or bound, are of
sort `RV`. -/
theorem normalFormVFQF : NormalFormVFQF := by
  classical
  intro E A R φ hQ hS
  have h0 : (Fin.elim0 : Fin 0 → SortTag) = fun _ => SortTag.rv := Subsingleton.elim _ _
  rw [h0] at hS
  obtain ⟨ρ, hQρ, hSρ, hEρ⟩ := normalForm_bounded φ hQ hS
  let S := ρ.freeVarFinset.toRight
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let P : Fin (Fintype.card S) → (Expanded E).Term A := fun i => (e.symm i).val.val
  let g : ρ.freeVarFinset → R ⊕ Fin (Fintype.card S) := fun v =>
    match hv : v.val with
    | .inl j => .inl j
    | .inr p => .inr (e ⟨p, Finset.mem_toRight.mpr (hv ▸ v.property)⟩)
  refine ⟨Fintype.card S, P, ρ.restrictFreeVar g,
    fun i => (e.symm i).val.property,
    ExpandedRestriction.isVFQF ρ hQρ g,
    ExpandedRestriction.wellSorted (fun _ => .rv) (fun _ => .rv) Fin.elim0 ρ (h0 ▸ hSρ) g
      (fun _ => rfl), ?_⟩
  intro M _ hM a t ha ht
  refine (hEρ M hM a t default ha ht (fun i => i.elim0)).trans ?_
  refine (BoundedFormula.realize_restrictFreeVar (f := g)
    (Sum.elim t (fun p : VFPoly E A => (rvTermE p.val).realize a)) ?_).symm
  rintro ⟨j | p, hv⟩
  · simp only [g, Sum.elim_inl]
  · simp only [g, P, Sum.elim_inr, Equiv.symm_apply_apply]

end SpecializingHK.PaperII.Section3
