import SpecializingHK.PaperIII.Section5.Paper

/-!
# Paper III, Section 5: the claims stated after Proposition 5.1

The paragraph after Proposition 5.1 makes the following claims, formalized here:
* in (2) the condition on `ϖ` cannot be dropped: if `φ` contains the equation `y_i² = ϖ`, then
  `v(ϖ) ∈ 2Γ_F` in `𝕌` and `v_L(ϖ_L)` is even at every point of a local field (an instance satisfying
  the other hypotheses of (2) is in `RemarkNecessary.lean`);
* a complete quantifier-free type need not be realized in any local field, for instance if
  `0 < n v(ϖ) < v(b)` for all `n`;
* a unit `u ∈ F` may always be taken as the first coordinate: `u = h(b)` for a definable function
  `h`, whose graph is quantifier-free definable and can be added to `φ`, without changing `F`;
The claim on algebraic tuples is in `RemarkAlgebraic.lean`, the example of a tuple with
`Γ_F ⊇ ℤ[1/3] v(ϖ)` in `Example.lean`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

namespace SpecializingHK.PaperIII

open Section5

/-- The quantifier-free `L_RV(ϖ)`-formula `y_i · y_i = ϖ`. -/
def sqEqPt {n : ℕ} (i : Fin n) : LRVpt.Formula (Fin n) :=
  Term.equal (Term.func (Sum.inl Fn.vfMul) ![Term.var i, Term.var i]) tPt

private theorem holds_inf {K α : Type} [LRV.Structure K] (w : K)
    (φ ψ : LRVpt.Formula α) (s : α → K) :
    Holds w (φ ⊓ ψ) s ↔ Holds w φ s ∧ Holds w ψ s :=
  Formula.realize_inf (L := LRVpt) (M := PaperI.Section2.Pointed K w)
    (v := PaperI.Section2.Pointed.mk w ∘ s)

private theorem holds_relabel {K α β : Type} [LRV.Structure K] (w : K) (f : α → β)
    (φ : LRVpt.Formula α) (s : β → K) :
    Holds w (φ.relabel f) s ↔ Holds w φ (s ∘ f) :=
  Formula.realize_relabel (L := LRVpt) (M := PaperI.Section2.Pointed K w)
    (v := PaperI.Section2.Pointed.mk w ∘ s)

private theorem holds_sqEqPt {K : Type} [LRV.Structure K] (w : K) {n : ℕ} (i : Fin n)
    (s : Fin n → K) :
    Holds w (sqEqPt i) s ↔ iVFMul (s i) (s i) = w := by
  let v : Fin n → PaperI.Section2.Pointed K w := PaperI.Section2.Pointed.mk w ∘ s
  refine (Formula.realize_equal (L := LRVpt) (M := PaperI.Section2.Pointed K w)
    (t₁ := Term.func (Sum.inl Fn.vfMul) ![Term.var i, Term.var i]) (t₂ := tPt) (x := v)).trans ?_
  have hmul : (Term.func (L := LRVpt) (Sum.inl Fn.vfMul) ![Term.var i, Term.var i]).realize
      (M := PaperI.Section2.Pointed K w) v = PaperI.Section2.Pointed.mk w (iVFMul (s i) (s i)) :=
    Term.realize_functions_apply₂ (L := LRVpt) (M := PaperI.Section2.Pointed K w)
      (f := Sum.inl Fn.vfMul) (t₁ := Term.var i) (t₂ := Term.var i) (v := v)
  rw [hmul]
  rfl

private theorem vf_point_of_models {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (ϖ : VFType (M := U)) (hϖ : Models ϖ.val pointAxiom) :
    ϖ ≠ 0 ∧ SpecializingHK.PaperI.Section3.ambientValuation ϖ < 1 := by
  have hv (x y : SpecialTransformations.Section6.NativeField.VF U) :
      SpecialTransformations.Section6.NativeValuation.predV x y ↔
        nativeValuation U x ≤ nativeValuation U y :=
    SpecialTransformations.Section3.Values.presentation_compatible
      (nativeVFEquiv U x) (nativeVFEquiv U y)
  obtain ⟨a, ha, ha0, ha1⟩ := (models_point_iff_native (nativeValuation U) hv ϖ.val).mp hϖ
  have he : a = (nativeVFEquiv U).symm ϖ :=
    Subtype.ext (ha.trans (nativeVFEquiv_symm_val ϖ).symm)
  subst he
  refine ⟨fun h0 => ha0 (by rw [h0]; exact (nativeVFEquiv U).symm.map_zero), ?_⟩
  change SpecializingHK.PaperI.Section3.ambientValuation
    ((nativeVFEquiv U) ((nativeVFEquiv U).symm ϖ)) < 1 at ha1
  rwa [(nativeVFEquiv U).apply_symm_apply] at ha1

/-- **After Proposition 5.1: the condition on `ϖ` in (2) cannot be dropped.** If `φ` contains the
equation `y_i² = ϖ`, then at every tuple `b` of `𝕌` satisfying it `v(ϖ) ∈ 2Γ_F`
(`F = VF(𝕊_ϖ⟨b⟩)`), and at every point `b'` of a local field `L ∈ 𝔏` satisfying it `v_L(ϖ_L)` is
even: `v_L(ϖ_L) = 2 v_L(b'_i)`. An instance where all the other hypotheses of Proposition 5.1 (2) hold
is `remark_5_1_condition_necessary_instance`. -/
theorem remark_5_1_condition_necessary {n : ℕ} (ψ : LRVpt.Formula (Fin n)) (i : Fin n) :
    (∀ {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
        (hc : CanonicalStructure.IsCanonical (M := U)) (ϖ : VFType (M := U))
        (b : Fin n → VFType (M := U)), ModelsTheory ϖ.val ACVFpt →
        Holds ϖ.val (ψ ⊓ sqEqPt i) (fun j => (b j).val) →
        ∃ y : VFType (M := U), y.val ∈ generatedBase hc ϖ.val (fun j => (b j).val) ∧ y ≠ 0 ∧
          SpecializingHK.PaperI.Section3.ambientValuation ϖ =
            SpecializingHK.PaperI.Section3.ambientValuation y ^ 2) ∧
    ∀ (L : PointedLocalField) (b' : Fin n → L.carrier),
      Holds L.pt (ψ ⊓ sqEqPt i) (fun j => (Sum.inl (b' j) : L.K)) →
        vL L.carrier L.point = vL L.carrier (b' i) ^ 2 := by
  constructor
  · intro U _ _ hc ϖ b hU hholds
    have hsq : iVFMul (b i).val (b i).val = ϖ.val :=
      (holds_sqEqPt ϖ.val i (fun j => (b j).val)).mp
        ((holds_inf ϖ.val ψ (sqEqPt i) (fun j => (b j).val)).mp hholds).2
    have hmul : b i * b i = ϖ := Subtype.ext hsq
    have hϖ0 : ϖ ≠ 0 :=
      (vf_point_of_models ϖ ((modelsTheory_ACVFpt_iff ϖ.val).mp hU).2.2).1
    refine ⟨b i, ?_, ?_, ?_⟩
    · exact SpecialTransformations.Section3.subset_definableClosure
        (insert ϖ.val (Set.range fun j => (b j).val))
        (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    · intro hb0
      exact hϖ0 (hmul.symm.trans (by rw [hb0]; exact zero_mul (0 : VFType (M := U))))
    · rw [← hmul, map_mul, pow_two]
  · intro L b' hholds
    have hsq : iVFMul (Sum.inl (b' i) : L.K) (Sum.inl (b' i) : L.K) = L.pt :=
      (holds_sqEqPt L.pt i (fun j => (Sum.inl (b' j) : L.K))).mp
        ((holds_inf L.pt ψ (sqEqPt i) (fun j => (Sum.inl (b' j) : L.K))).mp hholds).2
    rw [ACVFQE.Models.ConcreteValued.vfMul_eq] at hsq
    have hpt : b' i * b' i = L.point := Sum.inl.inj hsq
    rw [← hpt, map_mul, pow_two]

private def vfPowTerm {α : Type} (t : LRV.Term α) : ℕ → LRV.Term α
  | 0 => Term.func Fn.vfOne Fin.elim0
  | k + 1 => Term.func Fn.vfMul ![vfPowTerm t k, t]

private theorem realize_vfPowTerm_acvf {U α : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (t : LRV.Term α) (v : α → U) (x : VFType (M := U)) (ht : t.realize v = x.val) :
    ∀ k : ℕ, (vfPowTerm t k).realize v = (x ^ k).val
  | 0 => by
    rw [pow_zero]
    change Structure.funMap (L := LRV) Fn.vfOne _ = iVFOne
    exact congrArg (Structure.funMap (L := LRV) Fn.vfOne) (Subsingleton.elim _ _)
  | k + 1 => by
    rw [pow_succ]
    have hmul : (vfPowTerm t (k + 1)).realize v =
        iVFMul ((vfPowTerm t k).realize v) (t.realize v) :=
      Term.realize_functions_apply₂ (L := LRV) (M := U)
        (f := Fn.vfMul) (t₁ := vfPowTerm t k) (t₂ := t) (v := v)
    rw [hmul, realize_vfPowTerm_acvf t v x ht k, ht]
    rfl

private def ptPowTerm {α : Type} (t : LRVpt.Term α) : ℕ → LRVpt.Term α
  | 0 => Term.func (Sum.inl Fn.vfOne) Fin.elim0
  | k + 1 => Term.func (Sum.inl Fn.vfMul) ![ptPowTerm t k, t]

private theorem realize_ptPowTerm_acvf {U α : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (ϖ : VFType (M := U)) (s : α → U) :
    ∀ k : ℕ, (ptPowTerm tPt k).realize (M := PaperI.Section2.Pointed U ϖ.val)
      (PaperI.Section2.Pointed.mk ϖ.val ∘ s) = PaperI.Section2.Pointed.mk ϖ.val (ϖ ^ k).val
  | 0 => by
    rw [pow_zero]
    change Structure.funMap (L := LRV) Fn.vfOne _ = iVFOne
    exact congrArg (Structure.funMap (L := LRV) Fn.vfOne) (Subsingleton.elim _ _)
  | k + 1 => by
    rw [pow_succ]
    let v : α → PaperI.Section2.Pointed U ϖ.val := PaperI.Section2.Pointed.mk ϖ.val ∘ s
    have hmul : (ptPowTerm tPt (k + 1)).realize (M := PaperI.Section2.Pointed U ϖ.val) v =
        PaperI.Section2.Pointed.mk ϖ.val
          (iVFMul ((ptPowTerm tPt k).realize (M := PaperI.Section2.Pointed U ϖ.val) v)
            (tPt.realize (M := PaperI.Section2.Pointed U ϖ.val) v)) :=
      Term.realize_functions_apply₂ (L := LRVpt) (M := PaperI.Section2.Pointed U ϖ.val)
        (f := Sum.inl Fn.vfMul) (t₁ := ptPowTerm tPt k) (t₂ := tPt) (v := v)
    rw [hmul, realize_ptPowTerm_acvf ϖ s k]
    rfl

private theorem realize_ptPowTerm_vfrv {K Γ : Type} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (ϖ : K) {α : Type} (s : α → VFRV v) :
    ∀ k : ℕ, (ptPowTerm tPt k).realize (M := PaperI.Section2.Pointed (VFRV v) (Sum.inl ϖ))
      (PaperI.Section2.Pointed.mk (Sum.inl ϖ) ∘ s) =
      PaperI.Section2.Pointed.mk (Sum.inl ϖ) (Sum.inl (ϖ ^ k))
  | 0 => by
    rw [pow_zero]
    exact ACVFQE.Models.ConcreteValued.function_of_sorted v .vfOne
      (fun i : Fin 0 => Term.realize (L := LRVpt)
        (M := PaperI.Section2.Pointed (VFRV v) (Sum.inl ϖ))
        (PaperI.Section2.Pointed.mk (Sum.inl ϖ) ∘ s) (Fin.elim0 i))
      (fun i => i.elim0)
  | k + 1 => by
    rw [pow_succ]
    let vs : α → PaperI.Section2.Pointed (VFRV v) (Sum.inl ϖ) :=
      PaperI.Section2.Pointed.mk (Sum.inl ϖ) ∘ s
    have hmul : (ptPowTerm tPt (k + 1)).realize
          (M := PaperI.Section2.Pointed (VFRV v) (Sum.inl ϖ)) vs =
        PaperI.Section2.Pointed.mk (Sum.inl ϖ)
          (iVFMul ((ptPowTerm tPt k).realize
              (M := PaperI.Section2.Pointed (VFRV v) (Sum.inl ϖ)) vs)
            (tPt.realize (M := PaperI.Section2.Pointed (VFRV v) (Sum.inl ϖ)) vs)) :=
      Term.realize_functions_apply₂ (L := LRVpt)
        (M := PaperI.Section2.Pointed (VFRV v) (Sum.inl ϖ))
        (f := Sum.inl Fn.vfMul) (t₁ := ptPowTerm tPt k) (t₂ := tPt) (v := vs)
    rw [hmul, realize_ptPowTerm_vfrv v ϖ s k]
    change iVFMul (Sum.inl (ϖ ^ k) : VFRV v) (Sum.inl ϖ) = Sum.inl (ϖ ^ k * ϖ)
    exact ACVFQE.Models.ConcreteValued.vfMul_eq v (ϖ ^ k) ϖ

private def ptNeZeroFormula : LRVpt.Formula (Fin 1) :=
  ∼ (Term.equal (Term.var 0) (Term.func (Sum.inl Fn.vfZero) Fin.elim0))

private def ptLtPowFormula (k : ℕ) : LRVpt.Formula (Fin 1) :=
  ∼ (PtTerm.le (PtTerm.rv (Term.var 0)) (PtTerm.rv (ptPowTerm tPt k)))

private theorem ptNeZeroFormula_isQF : ptNeZeroFormula.IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF.not

private theorem ptLtPowFormula_isQF (k : ℕ) : (ptLtPowFormula k).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF.not

private theorem holds_ptNeZeroFormula_iff {K : Type} [LRV.Structure K] (w x : K) :
    Holds w ptNeZeroFormula ![x] ↔ x ≠ iVFZero := by
  let v : Fin 1 → PaperI.Section2.Pointed K w := PaperI.Section2.Pointed.mk w ∘ ![x]
  refine (Formula.realize_not (L := LRVpt) (M := PaperI.Section2.Pointed K w)
    (φ := Term.equal (Term.var 0) (Term.func (Sum.inl Fn.vfZero) Fin.elim0)) (v := v)).trans ?_
  rw [Formula.realize_equal]
  have hz : (Term.func (L := LRVpt) (Sum.inl Fn.vfZero) Fin.elim0).realize
      (M := PaperI.Section2.Pointed K w) v = PaperI.Section2.Pointed.mk w (iVFZero (M := K)) := by
    change Structure.funMap (L := LRV) Fn.vfZero _ = iVFZero (M := K)
    exact congrArg (Structure.funMap (L := LRV) Fn.vfZero) (Subsingleton.elim _ _)
  rw [hz]
  rfl

private theorem holds_ptLtPowFormula_acvf {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (ϖ b : VFType (M := U)) (k : ℕ) :
    Holds ϖ.val (ptLtPowFormula k) ![b.val] ↔
      SpecializingHK.PaperI.Section3.ambientValuation b <
        SpecializingHK.PaperI.Section3.ambientValuation ϖ ^ k := by
  let v : Fin 1 → PaperI.Section2.Pointed U ϖ.val := PaperI.Section2.Pointed.mk ϖ.val ∘ ![b.val]
  refine (Formula.realize_not (L := LRVpt) (M := PaperI.Section2.Pointed U ϖ.val)
    (φ := PtTerm.le (PtTerm.rv (Term.var 0)) (PtTerm.rv (ptPowTerm tPt k))) (v := v)).trans ?_
  have hle : (PtTerm.le (PtTerm.rv (Term.var 0)) (PtTerm.rv (ptPowTerm tPt k))).Realize
      (M := PaperI.Section2.Pointed U ϖ.val) v ↔
      iLe (M := U)
        ((PtTerm.rv (Term.var 0)).realize (M := PaperI.Section2.Pointed U ϖ.val) v)
        ((PtTerm.rv (ptPowTerm tPt k)).realize (M := PaperI.Section2.Pointed U ϖ.val) v) :=
    Formula.realize_rel₂ (L := LRVpt) (M := PaperI.Section2.Pointed U ϖ.val) (R := Sum.inl Rel.rvLe)
  have hrv1 : (PtTerm.rv (Term.var 0)).realize (M := PaperI.Section2.Pointed U ϖ.val) v =
      PaperI.Section2.Pointed.mk ϖ.val (iRv b.val) :=
    Term.realize_functions_apply₁ (L := LRVpt) (M := PaperI.Section2.Pointed U ϖ.val)
      (f := Sum.inl Fn.rvMap) (t := Term.var 0) (v := v)
  have hrv2 : (PtTerm.rv (ptPowTerm tPt k)).realize (M := PaperI.Section2.Pointed U ϖ.val) v =
      PaperI.Section2.Pointed.mk ϖ.val
        (iRv ((ptPowTerm tPt k).realize (M := PaperI.Section2.Pointed U ϖ.val) v)) :=
    Term.realize_functions_apply₁ (L := LRVpt) (M := PaperI.Section2.Pointed U ϖ.val)
      (f := Sum.inl Fn.rvMap) (t := ptPowTerm tPt k) (v := v)
  rw [hle, hrv1, hrv2, realize_ptPowTerm_acvf ϖ ![b.val] k]
  change ¬ SpecialTransformations.Milestone0.VFValued.predV (ϖ ^ k) b ↔ _
  rw [SpecialTransformations.Section3.Values.presentation_compatible, not_le, map_pow]

private theorem holds_ptLtPowFormula_local (L : PointedLocalField) (b' : L.carrier) (k : ℕ) :
    Holds L.pt (ptLtPowFormula k) ![(Sum.inl b' : L.K)] ↔
      vL L.carrier b' < vL L.carrier L.point ^ k := by
  let v : Fin 1 → PaperI.Section2.Pointed L.K L.pt :=
    PaperI.Section2.Pointed.mk L.pt ∘ ![(Sum.inl b' : L.K)]
  refine (Formula.realize_not (L := LRVpt) (M := PaperI.Section2.Pointed L.K L.pt)
    (φ := PtTerm.le (PtTerm.rv (Term.var 0)) (PtTerm.rv (ptPowTerm tPt k))) (v := v)).trans ?_
  have hle : (PtTerm.le (PtTerm.rv (Term.var 0)) (PtTerm.rv (ptPowTerm tPt k))).Realize
      (M := PaperI.Section2.Pointed L.K L.pt) v ↔
      iLe (M := L.K)
        ((PtTerm.rv (Term.var 0)).realize (M := PaperI.Section2.Pointed L.K L.pt) v)
        ((PtTerm.rv (ptPowTerm tPt k)).realize (M := PaperI.Section2.Pointed L.K L.pt) v) :=
    Formula.realize_rel₂ (L := LRVpt) (M := PaperI.Section2.Pointed L.K L.pt) (R := Sum.inl Rel.rvLe)
  have hrv1 : (PtTerm.rv (Term.var 0)).realize (M := PaperI.Section2.Pointed L.K L.pt) v =
      PaperI.Section2.Pointed.mk L.pt (iRv (Sum.inl b' : L.K)) :=
    Term.realize_functions_apply₁ (L := LRVpt) (M := PaperI.Section2.Pointed L.K L.pt)
      (f := Sum.inl Fn.rvMap) (t := Term.var 0) (v := v)
  have hrv2 : (PtTerm.rv (ptPowTerm tPt k)).realize (M := PaperI.Section2.Pointed L.K L.pt) v =
      PaperI.Section2.Pointed.mk L.pt
        (iRv ((ptPowTerm tPt k).realize (M := PaperI.Section2.Pointed L.K L.pt) v)) :=
    Term.realize_functions_apply₁ (L := LRVpt) (M := PaperI.Section2.Pointed L.K L.pt)
      (f := Sum.inl Fn.rvMap) (t := ptPowTerm tPt k) (v := v)
  rw [hle, hrv1, hrv2]
  have hpow : (ptPowTerm tPt k).realize (M := PaperI.Section2.Pointed L.K L.pt) v =
      PaperI.Section2.Pointed.mk L.pt (Sum.inl (L.point ^ k) : L.K) :=
    realize_ptPowTerm_vfrv (vL L.carrier) L.point ![(Sum.inl b' : L.K)] k
  rw [hpow]
  change ¬ iLe (iRv (Sum.inl b' : L.K)) (iRv (Sum.inl (L.point ^ k) : L.K)) ↔ _
  rw [ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvMap_eq,
    ACVFQE.Models.ConcreteValued.le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv, not_le, map_pow]

private def typeVFFormula : LRV.Formula (Unit ⊕ Unit) :=
  Relations.formula₁ Rel.memVF (Term.var (Sum.inr ()))

private def typeNeZeroFormula : LRV.Formula (Unit ⊕ Unit) :=
  ∼ (Term.equal (Term.var (Sum.inr ())) (Term.func Fn.vfZero Fin.elim0))

private def typeLtPowFormula (k : ℕ) : LRV.Formula (Unit ⊕ Unit) :=
  ∼ (Relations.formula₂ Rel.rvLe
    (Term.func Fn.rvMap ![Term.var (Sum.inr ())])
    (Term.func Fn.rvMap ![vfPowTerm (Term.var (Sum.inl ())) k]))

private theorem realize_typeLtPowFormula {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (ϖ x : VFType (M := U)) (k : ℕ) :
    (typeLtPowFormula k).Realize (Sum.elim (fun _ : Unit => ϖ.val) (fun _ : Unit => x.val)) ↔
      SpecializingHK.PaperI.Section3.ambientValuation x <
        SpecializingHK.PaperI.Section3.ambientValuation ϖ ^ k := by
  let v : Unit ⊕ Unit → U := Sum.elim (fun _ : Unit => ϖ.val) (fun _ : Unit => x.val)
  refine (Formula.realize_not (L := LRV) (M := U)
    (φ := Relations.formula₂ (L := LRV) Rel.rvLe
      (Term.func Fn.rvMap ![Term.var (Sum.inr ())])
      (Term.func Fn.rvMap ![vfPowTerm (Term.var (Sum.inl ())) k])) (v := v)).trans ?_
  have hle : (Relations.formula₂ (L := LRV) Rel.rvLe
      (Term.func Fn.rvMap ![Term.var (Sum.inr ())])
      (Term.func Fn.rvMap ![vfPowTerm (Term.var (Sum.inl ())) k])).Realize v ↔
      iLe ((Term.func (L := LRV) Fn.rvMap ![Term.var (Sum.inr ())]).realize v)
        ((Term.func (L := LRV) Fn.rvMap ![vfPowTerm (Term.var (Sum.inl ())) k]).realize v) :=
    Formula.realize_rel₂ (L := LRV) (M := U) (R := Rel.rvLe)
  have hrv1 : (Term.func (L := LRV) Fn.rvMap ![Term.var (Sum.inr ())]).realize v = iRv x.val :=
    Term.realize_functions_apply₁ (L := LRV) (M := U)
      (f := Fn.rvMap) (t := Term.var (Sum.inr ())) (v := v)
  have hrv2 : (Term.func (L := LRV) Fn.rvMap
      ![vfPowTerm (Term.var (Sum.inl ())) k]).realize v =
      iRv ((vfPowTerm (Term.var (Sum.inl ())) k).realize v) :=
    Term.realize_functions_apply₁ (L := LRV) (M := U)
      (f := Fn.rvMap) (t := vfPowTerm (Term.var (Sum.inl ())) k) (v := v)
  rw [hle, hrv1, hrv2, realize_vfPowTerm_acvf (Term.var (Sum.inl ())) v ϖ rfl k]
  change ¬ SpecialTransformations.Milestone0.VFValued.predV (ϖ ^ k) x ↔ _
  rw [SpecialTransformations.Section3.Values.presentation_compatible, not_le, map_pow]

/-- **After Proposition 5.1: a complete quantifier-free type need not be realized in any local
field.** There are a model `𝕌` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` and `b ∈ VF(𝕌)` with `b ≠ 0` and
`0 < n v(ϖ) < v(b)` for every `n` (multiplicatively, `v(b) < v(ϖ)^n`), such that no `b'` in any
`L ∈ 𝔏` satisfies every quantifier-free `L_RV(ϖ)`-formula that `b` satisfies. -/
theorem remark_5_1_type_not_realized :
    ∃ (U : Type) (_ : LRV.Structure U) (_ : U ⊨ Axioms.ACVF) (ϖ b : VFType (M := U)),
      ModelsTheory ϖ.val ACVFpt ∧ b ≠ 0 ∧
      (∀ k : ℕ, SpecializingHK.PaperI.Section3.ambientValuation b <
        SpecializingHK.PaperI.Section3.ambientValuation ϖ ^ k) ∧
      ∀ (L : PointedLocalField) (b' : L.carrier),
        ¬ ∀ φ : LRVpt.Formula (Fin 1), φ.IsQF → Holds ϖ.val φ ![b.val] →
          Holds L.pt φ ![(Sum.inl b' : L.K)] := by
  classical
  let F := LaurentSeries ℚ
  let K := AlgebraicClosure F
  let f : PowerSeries ℚ →+* K := (algebraMap F K).comp (HahnSeries.ofPowerSeries ℤ ℚ)
  obtain ⟨A, hmax, hunit⟩ := ACVFQE.Models.exists_dominating_valuation f
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hX : PowerSeries.X ∈ IsLocalRing.maximalIdeal (PowerSeries ℚ) := by
    intro hu
    have := (PowerSeries.isUnit_iff_constantCoeff (φ := (PowerSeries.X : PowerSeries ℚ))).mp hu
    simp at this
  have hfX0 : f PowerSeries.X ≠ 0 := by
    intro h0
    have hinj : Function.Injective f :=
      (algebraMap F K).injective.comp HahnSeries.ofPowerSeries_injective
    exact PowerSeries.X_ne_zero (hinj (h0.trans (map_zero f).symm))
  have hfX1 : A.valuation (f PowerSeries.X) < 1 := hmax _ hX
  let M := VFRV A.valuation
  have hM00 : M ⊨ Axioms.ACVF00 := by
    refine ACVFQE.Models.ConcreteValued.model_ACVF00_of A.valuation
      ⟨f PowerSeries.X, hfX0, hfX1⟩ ?_
    intro p hp
    have hu : IsUnit (p : PowerSeries ℚ) := by
      rw [← map_natCast (PowerSeries.C (R := ℚ)) p]
      exact (IsUnit.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)).map _
    have h1 := hunit _ hu
    rw [map_natCast] at h1
    rw [h1]
    exact lt_irrefl 1
  have hMcan : M ⊨ ACVFQE.Models.HenselianTheory.canonicalNative :=
    ACVFQE.Models.ConcreteValued.model_canonicalNative A.valuation
  have : Nonempty M := ⟨Sum.inl 0⟩
  obtain ⟨U, sU, g, hsat, _⟩ :=
    DiamondIntegral.Section5.MonsterModels.exists_saturated_homogeneous_extension (L := LRV)
      M (Order.succ Cardinal.aleph0) (Cardinal.isRegular_succ le_rfl)
  have hU00 : U ⊨ Axioms.ACVF00 := (g.theory_model_iff Axioms.ACVF00).mp hM00
  have hU : U ⊨ Axioms.ACVF := model_acvf_of_model00 hU00
  have hUcan : U ⊨ ACVFQE.Models.HenselianTheory.canonicalNative :=
    (g.theory_model_iff ACVFQE.Models.HenselianTheory.canonicalNative).mp hMcan
  have hc : CanonicalStructure.IsCanonical (M := U) := canonical_of_native hUcan
  let ge : M ↪[LRV] U := g.toEmbedding
  let ϖ : VFType (M := U) :=
    ⟨ge (Sum.inl (f PowerSeries.X) : M),
      (map_iVF ge _).mpr (ACVFQE.Models.ConcreteValued.vf_inl A.valuation _)⟩
  have hg0 : ge (Sum.inl 0 : M) = iVFZero := by
    rw [← ACVFQE.Models.ConcreteValued.vfZero_eq A.valuation]
    have hm := ge.map_fun Fn.vfZero (fun i : Fin 0 => i.elim0)
    simpa only [iVFZero, show (ge : M → U) ∘ (fun i : Fin 0 => i.elim0) = (fun i : Fin 0 => i.elim0)
      from Subsingleton.elim _ _] using hm
  have hg1 : ge (Sum.inl 1 : M) = iVFOne := by
    rw [← ACVFQE.Models.ConcreteValued.vfOne_eq A.valuation]
    have hm := ge.map_fun Fn.vfOne (fun i : Fin 0 => i.elim0)
    simpa only [iVFOne, show (ge : M → U) ∘ (fun i : Fin 0 => i.elim0) = (fun i : Fin 0 => i.elim0)
      from Subsingleton.elim _ _] using hm
  have hϖ0 : ϖ ≠ 0 := by
    intro h0
    have heq : ge (Sum.inl (f PowerSeries.X) : M) = ge (Sum.inl 0 : M) :=
      (congrArg Subtype.val h0).trans hg0.symm
    exact hfX0 (Sum.inl.inj (ge.injective heq))
  have hϖ1 : SpecializingHK.PaperI.Section3.ambientValuation ϖ < 1 := by
    rw [← not_le, ← map_one (SpecializingHK.PaperI.Section3.ambientValuation (M := U)),
      ← SpecialTransformations.Section3.Values.presentation_compatible]
    change ¬ iLe (iRv ϖ.val) (iRv iVFOne)
    rw [← hg1]
    have hrv (z : M) : ge (iRv z) = iRv (ge z) := by
      have h : (ge : M → U) ∘ ![z] = ![ge z] := by funext i; fin_cases i; rfl
      simpa only [iRv, h] using ge.map_fun Fn.rvMap ![z]
    have hle (x y : M) : iLe (ge x) (ge y) ↔ iLe x y := by
      have h : (ge : M → U) ∘ ![x, y] = ![ge x, ge y] := by funext i; fin_cases i <;> rfl
      simpa only [iLe, h] using ge.map_rel Rel.rvLe ![x, y]
    change ¬ iLe (iRv (ge (Sum.inl (f PowerSeries.X) : M))) (iRv (ge (Sum.inl 1 : M)))
    rw [← hrv, ← hrv, hle, ACVFQE.Models.ConcreteValued.rvMap_eq,
      ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.le_inr,
      RVCalc.vrv_rv, RVCalc.vrv_rv, map_one, not_le]
    exact hfX1
  have hpt : ModelsTheory ϖ.val ACVFpt := modelsTheory_ACVFpt_of_pointed hc hU00 hϖ0 hϖ1
  let p : MarkerBridge.TypeOver LRV Unit :=
    insert typeVFFormula (insert typeNeZeroFormula (Set.range typeLtPowFormula))
  have hcard : Cardinal.mk Unit < Order.succ Cardinal.aleph0 :=
    (Cardinal.mk_lt_aleph0 (α := Unit)).trans (Order.lt_succ Cardinal.aleph0)
  have hfin : MarkerBridge.FinSat (fun _ : Unit => ϖ.val) p := by
    intro p₀ hp₀ hp₀sub
    let idx : LRV.Formula (Unit ⊕ Unit) → ℕ :=
      fun φ => if h : ∃ k, φ = typeLtPowFormula k then h.choose else 0
    let K : ℕ := (hp₀.toFinset.image idx).sup id + 1
    refine ⟨(ϖ ^ K).val, fun φ hφ => ?_⟩
    rcases hp₀sub hφ with rfl | rfl | ⟨k, rfl⟩
    · exact (Formula.realize_rel₁ (L := LRV) (R := Rel.memVF)).mpr (ϖ ^ K).property
    · rw [typeNeZeroFormula, Formula.realize_not, Formula.realize_equal]
      have hz : (Term.func (L := LRV) Fn.vfZero Fin.elim0).realize
          (Sum.elim (fun _ : Unit => ϖ.val) (fun _ : Unit => (ϖ ^ K).val)) = iVFZero := by
        change Structure.funMap (L := LRV) Fn.vfZero _ = iVFZero
        exact congrArg (Structure.funMap (L := LRV) Fn.vfZero) (Subsingleton.elim _ _)
      rw [hz]
      intro h0
      exact pow_ne_zero K hϖ0 (Subtype.ext h0)
    · have hex : ∃ m, typeLtPowFormula k = typeLtPowFormula m := ⟨k, rfl⟩
      have heq : typeLtPowFormula k = typeLtPowFormula hex.choose := hex.choose_spec
      have hmem : hex.choose ∈ hp₀.toFinset.image idx := by
        refine Finset.mem_image.mpr ⟨typeLtPowFormula k, hp₀.mem_toFinset.mpr hφ, ?_⟩
        exact dite_eq_left hex
      have hlt : hex.choose < K :=
        Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem)
      rw [heq, realize_typeLtPowFormula, map_pow]
      exact pow_lt_pow_right_of_lt_one₀
        (pos_iff_ne_zero.mpr ((SpecializingHK.PaperI.Section3.ambientValuation).ne_zero_iff.mpr hϖ0))
        hϖ1 hlt
  obtain ⟨bVal, hbVal⟩ := satAt_of_isSat hsat Unit (fun _ => ϖ.val) hcard p hfin
  have hbVF : iVF bVal :=
    (Formula.realize_rel₁ (L := LRV) (R := Rel.memVF)).mp (hbVal typeVFFormula (Set.mem_insert _ _))
  let b : VFType (M := U) := ⟨bVal, hbVF⟩
  have hb0 : b ≠ 0 := by
    have hne := hbVal typeNeZeroFormula (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    rw [typeNeZeroFormula, Formula.realize_not, Formula.realize_equal] at hne
    have hz : (Term.func (L := LRV) Fn.vfZero Fin.elim0).realize
        (Sum.elim (fun _ : Unit => ϖ.val) (fun _ : Unit => b.val)) = iVFZero := by
      change Structure.funMap (L := LRV) Fn.vfZero _ = iVFZero
      exact congrArg (Structure.funMap (L := LRV) Fn.vfZero) (Subsingleton.elim _ _)
    rw [hz] at hne
    exact fun h => hne (congrArg Subtype.val h)
  have hblt : ∀ k : ℕ, SpecializingHK.PaperI.Section3.ambientValuation b <
      SpecializingHK.PaperI.Section3.ambientValuation ϖ ^ k := fun k =>
    (realize_typeLtPowFormula ϖ b k).mp
      (hbVal (typeLtPowFormula k) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)))
  refine ⟨U, sU, hU, ϖ, b, hpt, hb0, hblt, fun L b' hreal => ?_⟩
  have hb'0 : b' ≠ 0 := by
    have hU0 : Holds ϖ.val ptNeZeroFormula ![b.val] :=
      (holds_ptNeZeroFormula_iff ϖ.val b.val).mpr fun h => hb0 (Subtype.ext h)
    have hL0 := (holds_ptNeZeroFormula_iff L.pt (Sum.inl b' : L.K)).mp
      (hreal ptNeZeroFormula ptNeZeroFormula_isQF hU0)
    rw [ACVFQE.Models.ConcreteValued.vfZero_eq] at hL0
    exact fun h => hL0 (congrArg Sum.inl h)
  let k : ℕ := (ordZ L.carrier b').natAbs
  have hUk : Holds ϖ.val (ptLtPowFormula k) ![b.val] :=
    (holds_ptLtPowFormula_acvf ϖ b k).mpr (hblt k)
  have hLk : vL L.carrier b' < vL L.carrier L.point ^ k :=
    (holds_ptLtPowFormula_local L b' k).mp (hreal (ptLtPowFormula k) (ptLtPowFormula_isQF k) hUk)
  rw [← map_pow] at hLk
  have hord : ordZ L.carrier (L.point ^ k) < ordZ L.carrier b' :=
    (vL_lt_iff hb'0 (pow_ne_zero k L.isPoint.1)).mp hLk
  rw [ordZ_pow] at hord
  have he : 1 ≤ ordZ L.carrier L.point := ordZ_pos_of_isPoint L.isPoint
  have hk1 : (k : ℤ) ≤ (k : ℤ) * ordZ L.carrier L.point :=
    le_mul_of_one_le_right (Nat.cast_nonneg k) he
  have hk2 : ordZ L.carrier b' ≤ (k : ℤ) := Int.le_natAbs
  omega

/-- **After Proposition 5.1: a unit `u ∈ F` may be taken as the first coordinate.** For `u` in
`F = VF(𝕊_ϖ⟨b⟩)` there is a quantifier-free `L_RV(ϖ)`-formula `φ'(y₀, y)` (the graph of the
definable function `h` with `u = h(b)`, added to `φ`): `(y₀, b)` satisfies it exactly for `y₀ = u`, it
implies `φ(y)`, and `𝕊_ϖ⟨u, b⟩ = 𝕊_ϖ⟨b⟩`, so that `F` and the hypotheses of Proposition 5.1 (2) are
unchanged. -/
theorem remark_5_1_unit_first {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) (ϖ : VFType (M := U)) {n : ℕ}
    (φ : LRVpt.Formula (Fin n)) (hφ : φ.IsQF) (b : Fin n → VFType (M := U))
    (hφb : Holds ϖ.val φ (fun i => (b i).val)) (u : VFType (M := U))
    (hu : u.val ∈ generatedBase hc ϖ.val (fun i => (b i).val)) :
    ∃ φ' : LRVpt.Formula (Fin (n + 1)), φ'.IsQF ∧
      Holds ϖ.val φ' (Fin.cons u.val (fun i => (b i).val)) ∧
      (∀ x : U, Holds ϖ.val φ' (Fin.cons x (fun i => (b i).val)) ↔ x = u.val) ∧
      (∀ (K : Type) [LRV.Structure K] (w : K) (s : Fin (n + 1) → K),
        Holds w φ' s → Holds w φ (Fin.tail s)) ∧
      ∀ x : U, x ∈ generatedBase hc ϖ.val (Fin.cons u.val (fun i => (b i).val)) ↔
        x ∈ generatedBase hc ϖ.val (fun i => (b i).val) := by
  obtain ⟨θ, hθqf, hθ⟩ := singletonFormula_tuple hc (fun i => (b i).val) hu
  let g : Fin n ⊕ Fin 1 → Fin (n + 1) := Sum.elim Fin.succ (fun _ => 0)
  let φ' : LRVpt.Formula (Fin (n + 1)) := θ.relabel g ⊓ φ.relabel Fin.succ
  refine ⟨φ', (isQF_relabel hθqf g).inf (isQF_relabel hφ Fin.succ), ?_, ?_, ?_, ?_⟩
  · rw [holds_inf, holds_relabel, holds_relabel]
    constructor
    · have hg : Fin.cons u.val (fun i => (b i).val) ∘ g =
          Sum.elim (fun i => (b i).val) (fun _ : Fin 1 => u.val) := by
        funext j
        cases j <;> rfl
      rw [hg]
      exact (hθ (fun _ => u.val)).mpr rfl
    · have hs : Fin.cons u.val (fun i => (b i).val) ∘ Fin.succ = fun i => (b i).val := by
        funext i
        rfl
      rw [hs]
      exact hφb
  · intro x
    rw [holds_inf, holds_relabel, holds_relabel]
    have hg : Fin.cons x (fun i => (b i).val) ∘ g =
        Sum.elim (fun i => (b i).val) (fun _ : Fin 1 => x) := by
      funext j
      cases j <;> rfl
    have hs : Fin.cons x (fun i => (b i).val) ∘ Fin.succ = fun i => (b i).val := by
      funext i
      rfl
    rw [hg, hs, hθ]
    exact ⟨fun h => h.1, fun h => ⟨h, hφb⟩⟩
  · intro K _ w s hs
    exact (holds_relabel w Fin.succ φ s).mp ((holds_inf w _ _ s).mp hs).2
  · intro x
    let S : Set U := insert ϖ.val (Set.range fun i => (b i).val)
    let T : Set U := insert ϖ.val (Set.range (Fin.cons u.val (fun i => (b i).val)))
    have hST : S ⊆ T := by
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | ⟨i, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨Fin.succ i, rfl⟩
    have hTS : T ⊆ SpecialTransformations.Section3.definableClosure S := by
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | ⟨j, rfl⟩
      · exact SpecialTransformations.Section3.subset_definableClosure S (Set.mem_insert _ _)
      · refine Fin.cases ?_ ?_ j
        · exact hu
        · intro i
          exact SpecialTransformations.Section3.subset_definableClosure S
            (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    constructor
    · intro hx
      have hx' := SpecialTransformations.Section3.definableClosure_mono hTS hx
      rwa [SpecialTransformations.Section3.definableClosure_idempotent] at hx'
    · exact fun hx => SpecialTransformations.Section3.definableClosure_mono hST hx

end SpecializingHK.PaperIII
