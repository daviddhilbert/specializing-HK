import SpecializingHK.PaperII.Section4.Statements

/-!
# Paper II, Corollary 4.3

Deduction of Corollary 4.3 from Theorem 4.2 (`cor43_of_thm42`): apply Theorem 4.2 to `B = VF^{n₀}`
(the formula `⊤`), `A = {(b, x) | x ∈ 𝒪^k, F_j(b, x) ≠ 0 for all j}` (with `m = 0` RV coordinates
and the zero form `ω = 0`), and the graphs `G_j(b, x; z) := z = F_j(b, x)`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open ACVFQE.Models.HenselianTheory (FieldInterpretation)

namespace SpecializingHK.PaperII.Section4

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

/-! ## Multivariate integer polynomial terms -/

section MvPolyTerms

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

private def vfProdListT {ι : Type} (f : ι → LRVpt.Term α) : List ι → LRVpt.Term α
  | [] => vfOneT
  | i :: l => vfMulT (f i) (vfProdListT f l)

private def vfSumListT {ι : Type} (f : ι → LRVpt.Term α) : List ι → LRVpt.Term α
  | [] => vfZeroT
  | i :: l => vfAddT (f i) (vfSumListT f l)

/-- The VF term for a monomial `∏_i v_i^{d_i}`. -/
def vfMonoT {n : ℕ} (v : Fin n → LRVpt.Term α) (d : Fin n →₀ ℕ) : LRVpt.Term α :=
  vfProdListT (fun i => vfPowT (v i) (d i)) (List.finRange n)

/-- The VF term for a multivariate integer polynomial `P ∈ ℤ[X_0, …, X_{n-1}]` evaluated at `v`. -/
def mvPolyTerm {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (v : Fin n → LRVpt.Term α) : LRVpt.Term α :=
  vfSumListT (fun d => vfMulT (vfIntT (P.coeff d)) (vfMonoT v d)) P.support.toList

section Realize

variable {K Γ M : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure M]
  {v : Valuation K Γ} (FI : FieldInterpretation (M := M) v) (ϖ : M) (s : α → M)

private theorem realize_vfZeroT :
    (vfZeroT : LRVpt.Term α).realize (M := Pointed M ϖ) s = FI.pack 0 := by
  change Structure.funMap (L := LRV) (M := M) Fn.vfZero _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfZero)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))).trans FI.zero.symm

private theorem realize_vfOneT :
    (vfOneT : LRVpt.Term α).realize (M := Pointed M ϖ) s = FI.pack 1 := by
  change Structure.funMap (L := LRV) (M := M) Fn.vfOne _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfOne)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))).trans FI.one.symm

private theorem realize_vfAddT {a b : LRVpt.Term α} {x y : K}
    (ha : a.realize (M := Pointed M ϖ) s = FI.pack x)
    (hb : b.realize (M := Pointed M ϖ) s = FI.pack y) :
    (vfAddT a b).realize (M := Pointed M ϖ) s = FI.pack (x + y) := by
  refine (Term.realize_functions_apply₂ (M := Pointed M ϖ) (f := Sum.inl Fn.vfAdd)
    (t₁ := a) (t₂ := b) (v := s)).trans ?_
  exact (congrArg₂ iVFAdd ha hb).trans (FI.add x y).symm

private theorem realize_vfMulT {a b : LRVpt.Term α} {x y : K}
    (ha : a.realize (M := Pointed M ϖ) s = FI.pack x)
    (hb : b.realize (M := Pointed M ϖ) s = FI.pack y) :
    (vfMulT a b).realize (M := Pointed M ϖ) s = FI.pack (x * y) := by
  refine (Term.realize_functions_apply₂ (M := Pointed M ϖ) (f := Sum.inl Fn.vfMul)
    (t₁ := a) (t₂ := b) (v := s)).trans ?_
  exact (congrArg₂ iVFMul ha hb).trans (FI.mul x y).symm

private theorem realize_vfNegT {a : LRVpt.Term α} {x : K}
    (ha : a.realize (M := Pointed M ϖ) s = FI.pack x) :
    (vfNegT a).realize (M := Pointed M ϖ) s = FI.pack (-x) := by
  refine (Term.realize_functions_apply₁ (M := Pointed M ϖ) (f := Sum.inl Fn.vfNeg)
    (t := a) (v := s)).trans ?_
  exact (congrArg iVFNeg ha).trans (FI.neg x).symm

private theorem realize_vfNatT (n : ℕ) :
    (vfNatT n : LRVpt.Term α).realize (M := Pointed M ϖ) s = FI.pack (n : K) := by
  induction n with
  | zero => rw [vfNatT, Nat.cast_zero, realize_vfZeroT FI]
  | succ n ih => rw [vfNatT, Nat.cast_succ, realize_vfAddT FI ϖ s ih (realize_vfOneT FI ϖ s)]

private theorem realize_vfIntT (n : ℤ) :
    (vfIntT n : LRVpt.Term α).realize (M := Pointed M ϖ) s = FI.pack (n : K) := by
  cases n with
  | ofNat n =>
    simpa only [vfIntT, Int.ofNat_eq_natCast, Int.cast_natCast] using realize_vfNatT FI ϖ s n
  | negSucc n =>
    rw [vfIntT, Int.cast_negSucc, realize_vfNegT FI ϖ s (realize_vfNatT FI ϖ s (n + 1))]

private theorem realize_vfPowT {a : LRVpt.Term α} {x : K}
    (ha : a.realize (M := Pointed M ϖ) s = FI.pack x) (n : ℕ) :
    (vfPowT a n).realize (M := Pointed M ϖ) s = FI.pack (x ^ n) := by
  induction n with
  | zero => rw [vfPowT, pow_zero, realize_vfOneT FI]
  | succ n ih => rw [vfPowT, pow_succ, realize_vfMulT FI ϖ s ih ha]

private theorem realize_vfProdListT {ι : Type} (f : ι → LRVpt.Term α) (g : ι → K)
    (hg : ∀ i, (f i).realize (M := Pointed M ϖ) s = FI.pack (g i)) (l : List ι) :
    (vfProdListT f l).realize (M := Pointed M ϖ) s = FI.pack (l.map g).prod := by
  induction l with
  | nil => rw [vfProdListT, List.map_nil, List.prod_nil, realize_vfOneT FI]
  | cons i l ih =>
    rw [vfProdListT, List.map_cons, List.prod_cons, realize_vfMulT FI ϖ s (hg i) ih]

private theorem realize_vfSumListT {ι : Type} (f : ι → LRVpt.Term α) (g : ι → K)
    (hg : ∀ i, (f i).realize (M := Pointed M ϖ) s = FI.pack (g i)) (l : List ι) :
    (vfSumListT f l).realize (M := Pointed M ϖ) s = FI.pack (l.map g).sum := by
  induction l with
  | nil => rw [vfSumListT, List.map_nil, List.sum_nil, realize_vfZeroT FI]
  | cons i l ih =>
    rw [vfSumListT, List.map_cons, List.sum_cons, realize_vfAddT FI ϖ s (hg i) ih]

private theorem realize_vfMonoT {n : ℕ} (t : Fin n → LRVpt.Term α) (a : Fin n → K)
    (ha : ∀ i, (t i).realize (M := Pointed M ϖ) s = FI.pack (a i)) (d : Fin n →₀ ℕ) :
    (vfMonoT t d).realize (M := Pointed M ϖ) s = FI.pack (∏ i : Fin n, a i ^ d i) := by
  rw [vfMonoT, realize_vfProdListT FI ϖ s _ (fun i => a i ^ d i)
    (fun i => realize_vfPowT FI ϖ s (ha i) (d i)), Fin.prod_univ_def]

/-- The compiled term realizes multivariate polynomial evaluation in the interpreted VF field. -/
theorem realize_mvPolyTerm {n : ℕ} (P : MvPolynomial (Fin n) ℤ)
    (t : Fin n → LRVpt.Term α) (a : Fin n → K)
    (ha : ∀ i, (t i).realize (M := Pointed M ϖ) s = FI.pack (a i)) :
    (mvPolyTerm P t).realize (M := Pointed M ϖ) s = FI.pack (MvPolynomial.aeval a P) := by
  rw [mvPolyTerm, realize_vfSumListT FI ϖ s _
    (fun d => (P.coeff d : K) * ∏ i : Fin n, a i ^ d i)
    (fun d => realize_vfMulT FI ϖ s (realize_vfIntT FI ϖ s (P.coeff d))
      (realize_vfMonoT FI ϖ s t a ha d))]
  congr 1
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  change ∑ d ∈ P.support, (P.coeff d : K) * ∏ i : Fin n, a i ^ d i = _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eq_intCast]

end Realize

end MvPolyTerms

/-! ## The code and graphs for Corollary 4.3 -/

private theorem isQF_iInf {α β : Type} [Finite β] (f : β → LRVpt.Formula α)
    (hf : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  have fold (l : List β) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons a l ih => exact (hf a).inf ih
  unfold Formula.iInf BoundedFormula.iInf
  exact fold _

private theorem holds_top {K α : Type} [LRV.Structure K] (ϖ : K) (s : α → K) :
    Holds ϖ ⊤ s :=
  (Formula.realize_top (L := LRVpt) (M := Pointed K ϖ) (v := Section2.Pointed.mk ϖ ∘ s)).mpr trivial

/-- The variables `(b_0, …, b_{n₀-1}, x_0, …, x_{k-1})` in `A.dom`. -/
private def paramVar {n₀ k : ℕ} :
    Fin (n₀ + k) → LRVpt.Term ((Fin n₀ ⊕ Fin 0) ⊕ (Fin k ⊕ Fin 0)) :=
  Fin.addCases
    (fun i => Term.var (Sum.inl (Sum.inl i)))
    (fun j => Term.var (Sum.inr (Sum.inl j)))

/-- The domain formula `x ∈ 𝒪^k ∧ ⋀_j F_j(b, x) ≠ 0`. -/
private def igusaDom {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ) :
    LRVpt.Formula ((Fin n₀ ⊕ Fin 0) ⊕ (Fin k ⊕ Fin 0)) :=
  (Formula.iInf fun i : Fin k =>
    PtTerm.le PtTerm.rvOne (PtTerm.rv (Term.var (Sum.inr (Sum.inl i))))) ⊓
  (Formula.iInf fun j : Fin l =>
    ∼((mvPolyTerm (F j) paramVar).equal vfZeroT))

/-- The VF code `(A, 0)` for Corollary 4.3, with `m = 0` RV coordinates and zero form. -/
private def igusaCode {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ) :
    VFCode n₀ 0 k where
  m := 0
  dom := igusaDom F
  form := FormCode.zero

/-- The graph formulas `G_j(b, x; z) := z = F_j(b, x)` for Corollary 4.3. -/
private def igusaGraph {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ) :
    Fin l → LRVpt.Formula (((Fin n₀ ⊕ Fin 0) ⊕ (Fin k ⊕ Fin (igusaCode F).m)) ⊕ (Fin 1 ⊕ Fin 0)) :=
  fun j => (Term.var (Sum.inr (Sum.inl 0))).equal ((mvPolyTerm (F j) paramVar).relabel Sum.inl)

private theorem igusaDom_isQF {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ) :
    (igusaDom F).IsQF :=
  (isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF).inf
    (isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF.not)

private theorem igusaCode_isQF {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ) :
    (igusaCode F).IsQF :=
  ⟨igusaDom_isQF F, fun j => j.elim0⟩

private theorem igusaGraph_isQF {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ)
    (j : Fin l) : (igusaGraph F j).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

section Semantics

variable {K Γ M : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure M]
  {v : Valuation K Γ} (FI : FieldInterpretation (M := M) v) (ϖ : M)

private theorem realize_paramVar {n₀ k : ℕ}
    (s : (Fin n₀ ⊕ Fin 0) ⊕ (Fin k ⊕ Fin 0) → M)
    (b : Fin n₀ → K) (x : Fin k → K)
    (hb : ∀ i, s (Sum.inl (Sum.inl i)) = FI.pack (b i))
    (hx : ∀ i, s (Sum.inr (Sum.inl i)) = FI.pack (x i))
    (idx : Fin (n₀ + k)) :
    (paramVar idx).realize (M := Pointed M ϖ) s = FI.pack (Fin.append b x idx) := by
  refine Fin.addCases ?_ ?_ idx
  · intro i
    simp only [paramVar, Fin.addCases_left, Fin.append_left]
    exact hb i
  · intro j
    simp only [paramVar, Fin.addCases_right, Fin.append_right]
    exact hx j

private theorem holds_igusaDom_iff {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ)
    (s : (Fin n₀ ⊕ Fin 0) ⊕ (Fin k ⊕ Fin 0) → M)
    (b : Fin n₀ → K) (x : Fin k → K)
    (hb : ∀ i, s (Sum.inl (Sum.inl i)) = FI.pack (b i))
    (hx : ∀ i, s (Sum.inr (Sum.inl i)) = FI.pack (x i)) :
    Holds ϖ (igusaDom F) s ↔
      (∀ i, v (x i) ≤ 1) ∧ ∀ j, MvPolynomial.aeval (Fin.append b x) (F j) ≠ 0 := by
  let s' : (Fin n₀ ⊕ Fin 0) ⊕ (Fin k ⊕ Fin 0) → Pointed M ϖ := Section2.Pointed.mk ϖ ∘ s
  change (igusaDom F).Realize (M := Pointed M ϖ) s' ↔ _
  simp only [igusaDom, Formula.realize_inf, Formula.realize_iInf, Formula.realize_not,
    Formula.realize_equal]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · have hle : (PtTerm.le PtTerm.rvOne (PtTerm.rv (Term.var (Sum.inr (Sum.inl i))))).Realize
        (M := Pointed M ϖ) s' ↔
        iLe (M := M) (PtTerm.rvOne.realize (M := Pointed M ϖ) s')
          ((PtTerm.rv (Term.var (Sum.inr (Sum.inl i)))).realize (M := Pointed M ϖ) s') :=
      Formula.realize_rel₂ (L := LRVpt) (R := Sum.inl Rel.rvLe)
    have hrv : (PtTerm.rv (Term.var (Sum.inr (Sum.inl i)))).realize (M := Pointed M ϖ) s' =
        Section2.Pointed.mk ϖ (iRv (FI.pack (x i))) := by
      refine (Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed M ϖ)
        (f := Sum.inl Fn.rvMap) (t := Term.var (Sum.inr (Sum.inl i))) (v := s')).trans ?_
      exact congrArg (fun z : M => Section2.Pointed.mk ϖ (iRv z)) (hx i)
    have hone : (PtTerm.rvOne : LRVpt.Term _).realize (M := Pointed M ϖ) s' =
        Section2.Pointed.mk ϖ (iRv (FI.pack 1)) := by
      change Structure.funMap (L := LRV) (M := M) Fn.rvOne _ = iRv (FI.pack 1)
      rw [FI.rvOne]
      exact congrArg (Structure.funMap (L := LRV) (M := M) Fn.rvOne)
        (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))
    rw [hle, hone, hrv]
    change iLe (M := M) (iRv (FI.pack 1)) (iRv (FI.pack (x i))) ↔ _
    rw [FI.compare (x i) 1, map_one]
  · change (mvPolyTerm (F j) paramVar).realize (M := Pointed M ϖ) s ≠
        vfZeroT.realize (M := Pointed M ϖ) s ↔ _
    rw [realize_mvPolyTerm FI ϖ s (F j) paramVar (Fin.append b x)
      (realize_paramVar FI ϖ s b x hb hx), realize_vfZeroT FI ϖ s]
    change (FI.pack (MvPolynomial.aeval (Fin.append b x) (F j)) : M) ≠ FI.pack 0 ↔ _
    exact not_congr FI.injective.eq_iff

private theorem holds_igusaGraph_iff {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ)
    (s : (Fin n₀ ⊕ Fin 0) ⊕ (Fin k ⊕ Fin 0) → M)
    (b : Fin n₀ → K) (x : Fin k → K)
    (hb : ∀ i, s (Sum.inl (Sum.inl i)) = FI.pack (b i))
    (hx : ∀ i, s (Sum.inr (Sum.inl i)) = FI.pack (x i))
    (j : Fin l) (z : Fin 1 ⊕ Fin 0 → M) (c : K) (hc : z (Sum.inl 0) = FI.pack c) :
    Holds ϖ (igusaGraph F j) (Sum.elim s z) ↔ c = MvPolynomial.aeval (Fin.append b x) (F j) := by
  let s' : (Fin n₀ ⊕ Fin 0) ⊕ (Fin k ⊕ Fin 0) → Pointed M ϖ := Section2.Pointed.mk ϖ ∘ s
  let z' : Fin 1 ⊕ Fin 0 → Pointed M ϖ := Section2.Pointed.mk ϖ ∘ z
  change ((Term.var (Sum.inr (Sum.inl 0))).equal
    ((mvPolyTerm (F j) paramVar).relabel Sum.inl)).Realize (M := Pointed M ϖ) (Sum.elim s' z') ↔ _
  rw [Formula.realize_equal, Term.realize_var, Sum.elim_inr, Term.realize_relabel]
  have hcomp : Sum.elim s' z' ∘ Sum.inl = s' := rfl
  rw [hcomp]
  change z (Sum.inl 0) = (mvPolyTerm (F j) paramVar).realize (M := Pointed M ϖ) s ↔ _
  rw [hc, realize_mvPolyTerm FI ϖ s (F j) paramVar (Fin.append b x)
    (realize_paramVar FI ϖ s b x hb hx), FI.injective.eq_iff]

end Semantics

/-! ## Checking `UnifHyp` -/

private theorem unifHyp_igusa {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ) :
    UnifHyp ⊤ (igusaCode F) (igusaGraph F) := by
  refine ⟨BoundedFormula.IsQF.top, igusaCode_isQF F, igusaGraph_isQF F, ?_⟩
  intro K _ ϖ hACVF
  have h00 : K ⊨ Axioms.ACVF00 := ((modelsTheory_ACVFpt_iff ϖ).mp hACVF).1
  have : K ⊨ Axioms.ACVF := model_acvf_of_model00 h00
  let FI := ambientField (K := K)
  refine ⟨?_, ?_⟩
  · -- `(igusaCode F).IsFamily ⊤ ϖ`
    intro s _
    refine ⟨fun _ _ _ => holds_top ϖ s, fun _ => ⟨?_, fun j => j.elim0⟩⟩
    intro a _
    change {t : Fin 0 → K | (∀ j, iRV (t j)) ∧
      Holds ϖ (igusaDom F) (Sum.elim s (Sum.elim a t))}.Finite
    exact Set.toFinite _
  · -- `DefinesNonzeroVF ϖ (igusaGraph F j) (Sum.elim b x)`
    intro b hb _ x hx hdom j
    let b₀ : Fin n₀ → VFType (M := K) := fun i => ⟨b (Sum.inl i), hb.1 i⟩
    let x₀ : Fin k → VFType (M := K) := fun i => ⟨x (Sum.inl i), hx.1 i⟩
    have hdom' := (holds_igusaDom_iff FI ϖ F (Sum.elim b x) b₀ x₀
      (fun _ => rfl) (fun _ => rfl)).mp hdom
    let val : VFType (M := K) := MvPolynomial.aeval (Fin.append b₀ x₀) (F j)
    have hval_ne : val ≠ 0 := hdom'.2 j
    refine ⟨fun _ => FI.pack val, ?_, ?_, ?_⟩
    · intro _
      refine ⟨FI.pack_sort val, fun hzero => hval_ne ?_⟩
      exact FI.injective (hzero.trans FI.zero.symm)
    · exact (holds_igusaGraph_iff FI ϖ F (Sum.elim b x) b₀ x₀ (fun _ => rfl) (fun _ => rfl)
        j (Sum.elim (fun _ => FI.pack val) Fin.elim0) val rfl).mpr rfl
    · intro z' hz' hG'
      obtain ⟨c, hc⟩ := (FI.sort (z' 0)).mp (hz' 0)
      have hcz : c = val :=
        (holds_igusaGraph_iff FI ϖ F (Sum.elim b x) b₀ x₀ (fun _ => rfl) (fun _ => rfl)
          j (Sum.elim z' Fin.elim0) c hc.symm).mp hG'
      funext i
      rw [Subsingleton.elim i 0, ← hc, hcz]

/-! ## Local translations in `L ∈ 𝔏` -/

private theorem igusaCode_fibreL {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ)
    (L : PointedLocalField) (b : Fin n₀ → L.carrier) (t : Fin (igusaCode F).m → L.RV) :
    (igusaCode F).fibreL L b Fin.elim0 t =
      {x | x ∈ intPoints L k ∧ ∀ j, polyAt L (F j) b x ≠ 0} := by
  let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
  ext x
  exact holds_igusaDom_iff FL L.pt F ((igusaCode F).assignL L b Fin.elim0 x t) b x
    (fun _ => rfl) (fun _ => rfl)

private theorem igusaCode_formL {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ)
    (L : PointedLocalField) (b : Fin n₀ → L.carrier) (x : Fin k → L.carrier)
    (t : Fin (igusaCode F).m → L.RV) :
    (igusaCode F).formL L b Fin.elim0 x t = 0 :=
  Fin.sum_univ_zero (f := fun j : Fin 0 =>
    (FormCode.zero.pres j).valueL L ((igusaCode F).assignL L b Fin.elim0 x t))

private theorem holds_igusaGraph_local_iff {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ)
    (L : PointedLocalField) (b : Fin n₀ → L.carrier) (x : Fin k → L.carrier)
    (t : Fin (igusaCode F).m → L.RV) (j : Fin l) (z : Fin 1 → L.carrier) :
    Holds L.pt (igusaGraph F j)
      (Sum.elim ((igusaCode F).assignL L b Fin.elim0 x t) (L.assign z Fin.elim0)) ↔
      z 0 = polyAt L (F j) b x := by
  let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
  exact holds_igusaGraph_iff FL L.pt F ((igusaCode F).assignL L b Fin.elim0 x t) b x
    (fun _ => rfl) (fun _ => rfl) j (L.assign z Fin.elim0) (z 0) rfl

private theorem absGraphL_igusaGraph {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ)
    (L : PointedLocalField) (b : Fin n₀ → L.carrier) (x : Fin k → L.carrier)
    (t : Fin (igusaCode F).m → L.RV) (j : Fin l) :
    absGraphL (igusaGraph F j) L ((igusaCode F).assignL L b Fin.elim0 x t) =
      absL L (polyAt L (F j) b x) := by
  have huniq : ∃! z : Fin 1 → L.carrier,
      Holds L.pt (igusaGraph F j)
        (Sum.elim ((igusaCode F).assignL L b Fin.elim0 x t) (L.assign z Fin.elim0)) := by
    refine ⟨fun _ => polyAt L (F j) b x,
      (holds_igusaGraph_local_iff F L b x t j _).mpr rfl, ?_⟩
    intro z hz
    funext i
    rw [Subsingleton.elim i 0]
    exact (holds_igusaGraph_local_iff F L b x t j z).mp hz
  have hvf : vfTupleL (igusaGraph F j) L ((igusaCode F).assignL L b Fin.elim0 x t) =
      some huniq.choose := by
    unfold vfTupleL
    rw [dite_eq_left huniq]
  rw [absGraphL, hvf]
  exact congrArg (absL L) ((holds_igusaGraph_local_iff F L b x t j huniq.choose).mp
    huniq.choose_spec.1)

private theorem unifLHS_igusa {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ)
    (L : PointedLocalField) (b : Fin n₀ → L.carrier) (s : Fin l → ℝ) :
    unifLHS (igusaCode F) (igusaGraph F) L b s = igusaIntegral L F b s := by
  unfold unifLHS igusaIntegral
  change (∑' t : Fin 0 → L.RV,
    ∫⁻ x in (igusaCode F).fibreL L b Fin.elim0 t,
      integrandL (igusaCode F) (igusaGraph F) L b s x t ∂(haarPi L.carrier k)) = _
  rw [tsum_eq_single (Fin.elim0 : Fin 0 → L.RV)
    (fun t ht => (ht (Subsingleton.elim t _)).elim)]
  rw [igusaCode_fibreL F L b Fin.elim0]
  congr 1
  funext x
  unfold integrandL
  rw [igusaCode_formL F L b x Fin.elim0]
  have hq0 : qpowQ L.carrier 0 = 1 := by
    change qpowQ L.carrier ((0 : ℚ) : WithTop ℚ) = 1
    simp only [qpowQ, Rat.cast_zero, neg_zero, ENNReal.rpow_zero]
  rw [hq0, one_mul]
  exact Finset.prod_congr rfl fun j _ =>
    congrArg (· ^ s j) (absGraphL_igusaGraph F L b x Fin.elim0 j)

/-! ## Corollary 4.3 from Theorem 4.2 -/

/-- **Corollary 4.3** follows from Theorem 4.2. -/
theorem cor43_of_thm42 (h : Thm42) : Cor43 := by
  intro n₀ k l F
  obtain ⟨N, r, β, D, hβ, hD, hL⟩ := h ⊤ (igusaCode F) (igusaGraph F) (unifHyp_igusa F)
  refine ⟨N, r, β, D, hβ, hD, ?_⟩
  intro L hp b
  obtain ⟨hc, hV, _, hExp, hEq⟩ := hL L hp b (holds_top L.pt (L.assign b Fin.elim0))
  refine ⟨hc, hV, ?_, ?_⟩
  · intro i hβi hne γ hγ
    obtain ⟨t, x, n, hx, hform, hg⟩ := hExp i hβi hne γ hγ
    rw [igusaCode_formL F L b x t, zero_add] at hform
    have hn : linForm (D i).h (Fin.append γ ((D i).expL L b)) = (n : ℚ) :=
      (WithTop.coe_inj.mp hform).symm
    rw [igusaCode_fibreL F L b t] at hx
    refine ⟨⟨n, hn⟩, x, hx.1, hx.2, fun j => ?_⟩
    obtain ⟨z, _, hzG, hzord⟩ := hg j
    have hz : z = polyAt L (F j) b x :=
      (holds_igusaGraph_local_iff F L b x t j ![z]).mp hzG
    rw [hzord, hz]
  · intro s hs
    rw [← unifLHS_igusa F L b s]
    exact hEq s hs

end SpecializingHK.PaperII.Section4
