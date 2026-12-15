import SpecializingHK.PaperIII.Section3.SchwartzAuxRep

/-!
# Auxiliary lemmas for Proposition 3.6 (2), (3), and the example

1. `shearAddMatrix`, `shearAddRep`, `repLocal_shearAddRep`: block affine shear `(a, b) ↦ (a - embedVec I b, b)`
   used for both `kerInt` in `fourierRep` and `shearN` in `convIFn`.
2. `kernelFormula`, `kernelRep`, `repLocal_kernelRep`: quantifier-free code and local specialization
   of Fourier-ACVF's kernel `E(y, x, b) = 𝟙_𝔐(y - x · b) 𝟙_{𝔬(0, mα v(ϖ))}(x) 𝟙_{𝔬(0, mε v(ϖ))}(b)`.
3. `proposition_3_6_2_aux`: specialization of `fourierIFn` to `fourierDx`.
4. `proposition_3_6_3_aux`: specialization of `convIFn` to `convDx`.
5. `proposition_3_6_example_first`: specialization of `charIFn` for `𝟙_𝔐` to `𝟙_{𝔪_L}`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory ValuativeRel
open scoped ENNReal Matrix
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace SpecializingHK.PaperIII.Section3.SchwartzAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat cube fracIdeal dot
  lt_ord_iff_add_one_le_ord fracIdeal_one fracIdeal_zero add_mem_fracIdeal neg_mem_fracIdeal ord_mul)

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

/-! ### Block affine shear `(a, b) ↦ (a - embedVec I b, b)` -/

/-- The shear matrix on `Fin (k + r)` sending `(a, b) ↦ (a + embedVec I b, b)`. -/
def shearAddMatrix {K : Type*} [Ring K] {k r : ℕ} (I : Fin r → Fin k) :
    Matrix (Fin (k + r)) (Fin (k + r)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K)
      (fun j l => if I l = j then (1 : K) else 0)
      (0 : Matrix (Fin r) (Fin k) K)
      (1 : Matrix (Fin r) (Fin r) K))

theorem shearAddMatrix_det {K : Type*} [CommRing K] {k r : ℕ} (I : Fin r → Fin k) :
    (shearAddMatrix (K := K) I).det = 1 := by
  unfold shearAddMatrix
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

theorem shearAddMatrix_mulVec {K : Type*} [CommRing K] {k r : ℕ} (I : Fin r → Fin k)
    (a : Fin k → K) (b : Fin r → K) :
    shearAddMatrix (K := K) I *ᵥ Fin.append a b = Fin.append (a + embedVec I b) b := by
  funext u
  refine Fin.addCases (fun j => ?_) (fun j => ?_) u
  · rw [Fin.append_left, Pi.add_apply]
    change (∑ v : Fin (k + r), shearAddMatrix (K := K) I (Fin.castAdd r j) v * Fin.append a b v) = _
    rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin k, shearAddMatrix (K := K) I (Fin.castAdd r j) (Fin.castAdd r i) *
        Fin.append a b (Fin.castAdd r i)) = a j := by
      simp only [shearAddMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_castAdd', Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Fin.append_left]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have h2 : (∑ l : Fin r, shearAddMatrix (K := K) I (Fin.castAdd r j) (Fin.natAdd k l) *
        Fin.append a b (Fin.natAdd k l)) = embedVec I b j := by
      simp only [shearAddMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_castAdd', finSumFinEquiv_symm_natAdd', Matrix.fromBlocks_apply₁₂,
        Fin.append_right, embedVec]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [h1, h2]
  · rw [Fin.append_right]
    change (∑ v : Fin (k + r), shearAddMatrix (K := K) I (Fin.natAdd k j) v * Fin.append a b v) = _
    rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin k, shearAddMatrix (K := K) I (Fin.natAdd k j) (Fin.castAdd r i) *
        Fin.append a b (Fin.castAdd r i)) = 0 := by
      simp [shearAddMatrix]
    have h2 : (∑ l : Fin r, shearAddMatrix (K := K) I (Fin.natAdd k j) (Fin.natAdd k l) *
        Fin.append a b (Fin.natAdd k l)) = b j := by
      simp only [shearAddMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_natAdd', Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Fin.append_right]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [h1, h2, zero_add]

include hc in
omit [CharZero (VF M)] in
private theorem shearAddMatrix_mem_base {k r : ℕ} (I : Fin r → Fin k) :
    ∀ i j, ((shearAddMatrix (K := VF M) I) i j).val ∈ (S.base : Set M) := by
  let Sf := fourierSetting hc S
  intro i j
  simp only [shearAddMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    split_ifs
    · exact Sf.one_mem_base
    · exact Sf.zero_mem_base
  · simp only [Matrix.fromBlocks_apply₁₂]
    split_ifs
    · exact Sf.one_mem_base
    · exact Sf.zero_mem_base
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact Sf.zero_mem_base
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    split_ifs
    · exact Sf.one_mem_base
    · exact Sf.zero_mem_base

omit [CharZero (VF M)] in
private theorem shearAddMatrix_det_ne_zero {k r : ℕ} (I : Fin r → Fin k) :
    (shearAddMatrix (K := VF M) I).det ≠ 0 := by
  rw [shearAddMatrix_det]
  exact one_ne_zero

omit [CharZero (VF M)] in
private theorem shearAddMatrix_isSpecOf {k r : ℕ} (I : Fin r → Fin k) :
    ∀ i j, IsSpecOf ϖ ((shearAddMatrix (K := VF M) I) i j)
      (fun L => (shearAddMatrix (K := L.carrier) I) i j) := by
  intro i j
  simp only [shearAddMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    split_ifs
    · exact isSpecOf_one ϖ
    · exact isSpecOf_zero ϖ
  · simp only [Matrix.fromBlocks_apply₁₂]
    split_ifs
    · exact isSpecOf_one ϖ
    · exact isSpecOf_zero ϖ
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact isSpecOf_zero ϖ
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    split_ifs
    · exact isSpecOf_one ϖ
    · exact isSpecOf_zero ϖ

include hc in
/-- Transport along `shearAddMatrix I`, sending `R` to `(a, b) ↦ R(a - embedVec I b, b)`. -/
def shearAddTransport {k r : ℕ} (I : Fin r → Fin k) :
    Bounded.Transport (M := M) (S.base : Set M) (k + r) :=
  (fourierSetting hc S).affineTransport (shearAddMatrix I) (shearAddMatrix_mem_base hc S I)
    (shearAddMatrix_det_ne_zero I) 0 (fun _ => (fourierSetting hc S).zero_mem_base)

include hc in
omit [CharZero (VF M)] in
theorem shearAddTransport_pt {k r : ℕ} (I : Fin r → Fin k) (a : Fin k → VF M) (b : Fin r → VF M) :
    (shearAddTransport hc S I).pt (Fin.append a b) = Fin.append (a - embedVec I b) b := by
  let Mat : Matrix (Fin (k + r)) (Fin (k + r)) (VF M) := shearAddMatrix I
  have hmul := (fourierSetting hc S).affineTransport_pt Mat (shearAddMatrix_mem_base hc S I)
    (shearAddMatrix_det_ne_zero I) 0 (fun _ => (fourierSetting hc S).zero_mem_base) (Fin.append a b)
  simp only [add_zero] at hmul
  have hmul' : Mat *ᵥ Fin.append (a - embedVec I b) b = Fin.append a b := by
    dsimp only [Mat]
    rw [shearAddMatrix_mulVec, sub_add_cancel]
  have hinj : Function.Injective (Mat.mulVec) := by
    have hu : IsUnit Mat.det := isUnit_iff_ne_zero.mpr (shearAddMatrix_det_ne_zero I)
    intro x y hxy
    have h := congrArg (Mat⁻¹.mulVec) hxy
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using h
  exact hinj (hmul.trans hmul'.symm)

include hc in
def shearAddRep {k r : ℕ} (I : Fin r → Fin k) (R : Bounded.Rep (M := M) (S.base : Set M) (k + r)) :
    Bounded.Rep (M := M) (S.base : Set M) (k + r) :=
  Bounded.Rep.push (shearAddTransport hc S I) R

omit [CharZero (VF M)] in
theorem shearAddRep_value {k r : ℕ} (I : Fin r → Fin k)
    (R : Bounded.Rep (M := M) (S.base : Set M) (k + r)) (a : Fin k → VF M) (b : Fin r → VF M) :
    Agr hc ((shearAddRep hc S I R).value hc (ModelValueGroup M) (Fin.append a b))
      (R.value hc (ModelValueGroup M) (Fin.append (a - embedVec I b) b)) := by
  rw [← shearAddTransport_pt hc S I a b]
  exact Bounded.Rep.value_push hc (ModelValueGroup M) (shearAddTransport hc S I) R (Fin.append a b)

include hU hS in
theorem repLocal_shearAddRep {k r : ℕ} (I : Fin r → Fin k)
    (R : Bounded.Rep (M := M) (S.base : Set M) (k + r)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (a : Fin k → L.carrier) (b : Fin r → L.carrier),
        repLocal hc ϖ hU S hS (shearAddRep hc S I R) L (Fin.append a b) =
          repLocal hc ϖ hU S hS R L (Fin.append (a - embedVec I b) b) := by
  obtain ⟨N, hN⟩ := repLocal_affine' hc ϖ hU S hS (shearAddMatrix I)
    (shearAddMatrix_mem_base hc S I) (shearAddMatrix_det_ne_zero I) 0
    (fun _ => (fourierSetting hc S).zero_mem_base)
    (fun L => shearAddMatrix I) (shearAddMatrix_isSpecOf ϖ I)
    (fun _ => 0) (fun _ => isSpecOf_zero ϖ) R
  refine ⟨N, fun L hL a b => ?_⟩
  have h := hN L hL (Fin.append (a - embedVec I b) b)
  simp only [shearAddMatrix_mulVec, sub_add_cancel, add_zero] at h
  exact h

/-! ### Quantifier-free formula and local specialization for `kernelObj` -/

private def vfZeroT {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfZero) Fin.elim0
private def vfAddT {α : Type} (t₁ t₂ : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfAdd) ![t₁, t₂]
private def vfMulT {α : Type} (t₁ t₂ : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfMul) ![t₁, t₂]
private def vfNegT {α : Type} (t : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfNeg) ![t]
private def rvOneT {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.rvOne) Fin.elim0

private theorem realize_vfZeroT {K U α : Type} [Zero K] [LRV.Structure U]
    (pack : K → U) (hzero : Structure.funMap (L := LRV) (M := U) Fn.vfZero Fin.elim0 = pack 0)
    (pt : U) (s : α → U) :
    (vfZeroT : LRVpt.Term α).realize (M := PaperI.Section2.Pointed U pt) s = pack 0 := by
  change Structure.funMap (L := LRV) (M := U) Fn.vfZero _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := U) Fn.vfZero)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → U))).trans hzero

private theorem realize_vfAddT {K U α : Type} [Add K] [LRV.Structure U]
    (pack : K → U) (hadd : ∀ x₁ x₂ : K, iVFAdd (pack x₁) (pack x₂) = pack (x₁ + x₂))
    (pt : U) (s : α → U) (t₁ t₂ : LRVpt.Term α) (x₁ x₂ : K)
    (h₁ : t₁.realize (M := PaperI.Section2.Pointed U pt) s = pack x₁)
    (h₂ : t₂.realize (M := PaperI.Section2.Pointed U pt) s = pack x₂) :
    (vfAddT t₁ t₂).realize (M := PaperI.Section2.Pointed U pt) s = pack (x₁ + x₂) := by
  refine (Term.realize_functions_apply₂ (M := PaperI.Section2.Pointed U pt) (f := Sum.inl Fn.vfAdd)
    (t₁ := t₁) (t₂ := t₂) (v := s)).trans ?_
  change iVFAdd (t₁.realize (M := PaperI.Section2.Pointed U pt) s)
    (t₂.realize (M := PaperI.Section2.Pointed U pt) s) = _
  rw [h₁, h₂, hadd]

private theorem realize_vfMulT {K U α : Type} [Mul K] [LRV.Structure U]
    (pack : K → U) (hmul : ∀ x₁ x₂ : K, iVFMul (pack x₁) (pack x₂) = pack (x₁ * x₂))
    (pt : U) (s : α → U) (t₁ t₂ : LRVpt.Term α) (x₁ x₂ : K)
    (h₁ : t₁.realize (M := PaperI.Section2.Pointed U pt) s = pack x₁)
    (h₂ : t₂.realize (M := PaperI.Section2.Pointed U pt) s = pack x₂) :
    (vfMulT t₁ t₂).realize (M := PaperI.Section2.Pointed U pt) s = pack (x₁ * x₂) := by
  refine (Term.realize_functions_apply₂ (M := PaperI.Section2.Pointed U pt) (f := Sum.inl Fn.vfMul)
    (t₁ := t₁) (t₂ := t₂) (v := s)).trans ?_
  change iVFMul (t₁.realize (M := PaperI.Section2.Pointed U pt) s)
    (t₂.realize (M := PaperI.Section2.Pointed U pt) s) = _
  rw [h₁, h₂, hmul]

private theorem realize_vfNegT {K U α : Type} [Neg K] [LRV.Structure U]
    (pack : K → U) (hneg : ∀ x : K, iVFNeg (pack x) = pack (-x))
    (pt : U) (s : α → U) (t : LRVpt.Term α) (x : K)
    (ht : t.realize (M := PaperI.Section2.Pointed U pt) s = pack x) :
    (vfNegT t).realize (M := PaperI.Section2.Pointed U pt) s = pack (-x) := by
  refine (Term.realize_functions_apply₁ (M := PaperI.Section2.Pointed U pt) (f := Sum.inl Fn.vfNeg)
    (t := t) (v := s)).trans ?_
  change iVFNeg (t.realize (M := PaperI.Section2.Pointed U pt) s) = _
  rw [ht, hneg]

private def dotTerm (n : ℕ) : List (Fin n) → LRVpt.Term (Fin (1 + (n + n)) ⊕ Fin 0)
  | [] => vfZeroT
  | i :: l => vfAddT (vfMulT (Term.var (Sum.inl (xK i))) (Term.var (Sum.inl (bK i)))) (dotTerm n l)

private def polyTerm (n : ℕ) : LRVpt.Term (Fin (1 + (n + n)) ⊕ Fin 0) :=
  vfAddT (Term.var (Sum.inl (yI n))) (vfNegT (dotTerm n (List.finRange n)))

private theorem realize_dotTerm {K U : Type} [CommRing K] [LRV.Structure U]
    (pack : K → U)
    (hzero : Structure.funMap (L := LRV) (M := U) Fn.vfZero Fin.elim0 = pack 0)
    (hadd : ∀ x₁ x₂ : K, iVFAdd (pack x₁) (pack x₂) = pack (x₁ + x₂))
    (hmul : ∀ x₁ x₂ : K, iVFMul (pack x₁) (pack x₂) = pack (x₁ * x₂))
    (pt : U) {n : ℕ} (p : Fin (1 + (n + n)) → K) (s : Fin (1 + (n + n)) ⊕ Fin 0 → U)
    (hs : ∀ k, s (Sum.inl k) = pack (p k)) :
    ∀ l : List (Fin n),
      (dotTerm n l).realize (M := PaperI.Section2.Pointed U pt) s =
        pack (l.map fun i => p (xK i) * p (bK i)).sum
  | [] => realize_vfZeroT pack hzero pt s
  | i :: l => by
      rw [dotTerm, List.map_cons, List.sum_cons]
      exact realize_vfAddT pack hadd pt s _ _ _ _
        (realize_vfMulT pack hmul pt s _ _ _ _
          ((Term.realize_var _ _).trans (hs (xK i)))
          ((Term.realize_var _ _).trans (hs (bK i))))
        (realize_dotTerm pack hzero hadd hmul pt p s hs l)

private theorem realize_polyTerm {K U : Type} [CommRing K] [LRV.Structure U]
    (pack : K → U)
    (hzero : Structure.funMap (L := LRV) (M := U) Fn.vfZero Fin.elim0 = pack 0)
    (hadd : ∀ x₁ x₂ : K, iVFAdd (pack x₁) (pack x₂) = pack (x₁ + x₂))
    (hmul : ∀ x₁ x₂ : K, iVFMul (pack x₁) (pack x₂) = pack (x₁ * x₂))
    (hneg : ∀ x : K, iVFNeg (pack x) = pack (-x))
    (pt : U) {n : ℕ} (p : Fin (1 + (n + n)) → K) (s : Fin (1 + (n + n)) ⊕ Fin 0 → U)
    (hs : ∀ k, s (Sum.inl k) = pack (p k)) :
    (polyTerm n).realize (M := PaperI.Section2.Pointed U pt) s =
      pack (p (yI n) - ∑ i, p (xK i) * p (bK i)) := by
  rw [polyTerm, sub_eq_add_neg, Fin.sum_univ_def]
  exact realize_vfAddT pack hadd pt s _ _ _ _
    ((Term.realize_var _ _).trans (hs (yI n)))
    (realize_vfNegT pack hneg pt s _ _ (realize_dotTerm pack hzero hadd hmul pt p s hs (List.finRange n)))

/-- Quantifier-free formula for `K(e₁, e₂)` with `e₁ = ϖ^{mα}`, `e₂ = ϖ^{mε}`. -/
def kernelFormula (n : ℕ) (mα mε : ℤ) : LRVpt.Formula (Fin (1 + (n + n)) ⊕ Fin 0) :=
  ∼(PtTerm.le (PtTerm.rv (polyTerm n)) rvOneT) ⊓
    ((openPolyFormula n mα).relabel (Sum.elim (fun i => Sum.inl (xK i)) Fin.elim0) ⊓
     (openPolyFormula n mε).relabel (Sum.elim (fun i => Sum.inl (bK i)) Fin.elim0))

theorem kernelFormula_isQF (n : ℕ) (mα mε : ℤ) : (kernelFormula n mα mε).IsQF :=
  ((BoundedFormula.IsAtomic.rel _ _).isQF.not).inf
    ((BoundedFormula.IsQF.relabel (openPolyFormula_isQF n mα) _).inf
      (BoundedFormula.IsQF.relabel (openPolyFormula_isQF n mε) _))

private theorem realize_rvOneT {U α : Type} [LRV.Structure U] (pt : U) (s : α → U) :
    (rvOneT : LRVpt.Term α).realize (M := PaperI.Section2.Pointed U pt) s = iRVOne := by
  change Structure.funMap (L := LRV) (M := U) Fn.rvOne _ = iRVOne
  exact congrArg (Structure.funMap (L := LRV) (M := U) Fn.rvOne)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → U))

private theorem realize_ptRV_any {U α : Type} [LRV.Structure U] (pt : U) (t : LRVpt.Term α) (s : α → U) :
    ((PtTerm.rv t).realize (M := PaperI.Section2.Pointed U pt) s : U) =
      iRv (t.realize (M := PaperI.Section2.Pointed U pt) s) := by
  change Structure.funMap (L := LRV) (M := U) Fn.rvMap
      (fun i : Fin 1 => (![t] i).realize (M := PaperI.Section2.Pointed U pt) s) =
    Structure.funMap (L := LRV) (M := U) Fn.rvMap
      ![t.realize (M := PaperI.Section2.Pointed U pt) s]
  congr 1; funext i; rw [Subsingleton.elim i 0]; rfl

private theorem realize_ptLe_any {U α : Type} [LRV.Structure U] (pt : U) (t₁ t₂ : LRVpt.Term α) (s : α → U) :
    (PtTerm.le t₁ t₂).Realize (M := PaperI.Section2.Pointed U pt) s ↔
      iLe (t₁.realize (M := PaperI.Section2.Pointed U pt) s)
          (t₂.realize (M := PaperI.Section2.Pointed U pt) s) := by
  unfold PtTerm.le
  rw [Formula.realize_rel₂]
  rfl

omit [CharZero (VF M)] in
theorem holds_kernelFormula_model {n : ℕ} (mα mε : ℤ) (p : Fin (1 + (n + n)) → VF M) :
    Holds ϖ (kernelFormula n mα mε) (vfAssign p) ↔
      p ∈ KSet (ptVF ϖ hU ^ mα) (ptVF ϖ hU ^ mε) := by
  unfold kernelFormula Holds KSet
  simp only [Formula.realize_inf, Formula.realize_not, Formula.realize_relabel, Set.mem_ofPred_eq]
  have h1 : (¬ (PtTerm.le (PtTerm.rv (polyTerm n)) rvOneT).Realize
        (M := PaperI.Section2.Pointed M ϖ) (vfAssign p)) ↔
      Valued.v (p (yI n) - ∑ i, p (xK i) * p (bK i)) < 1 := by
    let FM := ambientField (K := M)
    rw [realize_ptLe_any, realize_ptRV_any, realize_rvOneT,
      realize_polyTerm FM.pack FM.zero.symm (fun a b => (FM.add a b).symm)
        (fun a b => (FM.mul a b).symm) (fun a => (FM.neg a).symm) ϖ p (vfAssign p) (fun _ => rfl)]
    have h1eq : (iRVOne : M) = iRv (1 : VF M).val := by
      rw [← RVOperations.one_val, ← map_one RVOperations.rvHom]
      rfl
    rw [h1eq]
    have hv := v_lt_iff_not_iLe (p (yI n) - ∑ i, p (xK i) * p (bK i)) (1 : VF M)
    rw [map_one] at hv
    exact hv.symm
  have h2 : (openPolyFormula n mα).Realize (M := PaperI.Section2.Pointed M ϖ)
        (vfAssign p ∘ Sum.elim (fun i => Sum.inl (xK i)) Fin.elim0) ↔
      ∀ i, Valued.v (p (xK i)) < Valued.v (ptVF ϖ hU ^ mα) := by
    have hcomp : vfAssign p ∘ Sum.elim (fun i : Fin n => (Sum.inl (xK i) : Fin (1 + (n + n)) ⊕ Fin 0)) Fin.elim0 =
        vfAssign (fun i => p (xK i)) := by
      funext j
      rcases j with j | j
      · rfl
      · exact j.elim0
    rw [hcomp]
    exact holds_openPolyFormula_model_v ϖ hU mα (fun i => p (xK i))
  have h3 : (openPolyFormula n mε).Realize (M := PaperI.Section2.Pointed M ϖ)
        (vfAssign p ∘ Sum.elim (fun i => Sum.inl (bK i)) Fin.elim0) ↔
      ∀ i, Valued.v (p (bK i)) < Valued.v (ptVF ϖ hU ^ mε) := by
    have hcomp : vfAssign p ∘ Sum.elim (fun i : Fin n => (Sum.inl (bK i) : Fin (1 + (n + n)) ⊕ Fin 0)) Fin.elim0 =
        vfAssign (fun i => p (bK i)) := by
      funext j
      rcases j with j | j
      · rfl
      · exact j.elim0
    rw [hcomp]
    exact holds_openPolyFormula_model_v ϖ hU mε (fun i => p (bK i))
  exact and_congr h1 (and_congr h2 h3)

theorem holdsAt_kernelFormula_local (L : PointedLocalField) {n : ℕ} (mα mε : ℤ)
    (p : Fin (1 + (n + n)) → L.carrier) :
    L.HoldsAt (kernelFormula n mα mε) p Fin.elim0 ↔
      (p (yI n) - ∑ i, p (xK i) * p (bK i) ∈ maxIdeal L.carrier) ∧
      (∀ i, ((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (p (xK i))) ∧
      (∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (p (bK i))) := by
  change Holds L.pt (kernelFormula n mα mε) (L.assign p Fin.elim0) ↔ _
  unfold kernelFormula Holds
  simp only [Formula.realize_inf, Formula.realize_not, Formula.realize_relabel]
  let FL := SpecialTransformations.Section6.ConcreteValued.fieldInterpretation (vL L.carrier)
  have h1 : (¬ (PtTerm.le (PtTerm.rv (polyTerm n)) rvOneT).Realize
        (M := PaperI.Section2.Pointed L.K L.pt) (L.assign p Fin.elim0)) ↔
      p (yI n) - ∑ i, p (xK i) * p (bK i) ∈ maxIdeal L.carrier := by
    rw [realize_ptLe_any, realize_ptRV_any, realize_rvOneT,
      realize_polyTerm FL.pack FL.zero.symm (fun a b => (FL.add a b).symm)
        (fun a b => (FL.mul a b).symm) (fun a => (FL.neg a).symm) L.pt p (L.assign p Fin.elim0) (fun _ => rfl)]
    change ¬ iLe (iRv (Sum.inl (p (yI n) - ∑ i, p (xK i) * p (bK i)) : L.K)) (iRVOne : L.K) ↔ _
    rw [ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier),
      ACVFQE.Models.ConcreteValued.rvOne_eq (vL L.carrier),
      ACVFQE.Models.ConcreteValued.le_inr, not_le, _root_.RVCalc.vrv_rv, _root_.RVCalc.vrv_some,
      map_one]
    rfl
  have h2 : (openPolyFormula n mα).Realize (M := PaperI.Section2.Pointed L.K L.pt)
        (L.assign p Fin.elim0 ∘ Sum.elim (fun i => Sum.inl (xK i)) Fin.elim0) ↔
      ∀ i, ((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (p (xK i)) := by
    have hcomp : L.assign p Fin.elim0 ∘ Sum.elim (fun i : Fin n => (Sum.inl (xK i) : Fin (1 + (n + n)) ⊕ Fin 0)) Fin.elim0 =
        L.assign (fun i => p (xK i)) Fin.elim0 := by
      funext j
      rcases j with j | j
      · rfl
      · exact j.elim0
    rw [hcomp]
    exact holdsAt_openPolyFormula_local L mα (fun i => p (xK i))
  have h3 : (openPolyFormula n mε).Realize (M := PaperI.Section2.Pointed L.K L.pt)
        (L.assign p Fin.elim0 ∘ Sum.elim (fun i => Sum.inl (bK i)) Fin.elim0) ↔
      ∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (p (bK i)) := by
    have hcomp : L.assign p Fin.elim0 ∘ Sum.elim (fun i : Fin n => (Sum.inl (bK i) : Fin (1 + (n + n)) ⊕ Fin 0)) Fin.elim0 =
        L.assign (fun i => p (bK i)) Fin.elim0 := by
      funext j
      rcases j with j | j
      · rfl
      · exact j.elim0
    rw [hcomp]
    exact holdsAt_openPolyFormula_local L mε (fun i => p (bK i))
  exact and_congr h1 (and_congr h2 h3)

include hU hS in
/-- Single-term representative of `kernelFun` with radii `ϖ^{mα}`, `ϖ^{mε}`. -/
def kernelRep (n : ℕ) (mα mε : ℤ) : Bounded.Rep (M := M) (S.base : Set M) (1 + (n + n)) :=
  ⟨[⟨0, kernelObj (fourierSetting hc S)
      (zpow_ne_zero mα (ptVF_ne_zero ϖ hU)) (zpow_ne_zero mε (ptVF_ne_zero ϖ hU))
      (ptVF_zpow_mem_base hc ϖ hU S hS mα) (ptVF_zpow_mem_base hc ϖ hU S hS mε)⟩], []⟩

include hU hS in
theorem repLocal_kernelRep (n : ℕ) (mα mε : ℤ) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (y : L.carrier) (x b : Fin n → L.carrier),
        repLocal hc ϖ hU S hS (kernelRep hc ϖ hU S hS n mα mε) L (Fin.append ![y] (Fin.append x b)) =
          if y - dot L.carrier x b ∈ maxIdeal L.carrier ∧
             (∀ i, ((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (x i)) ∧
             (∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i))
          then 1 else 0 := by
  let X : DiamondCategory.VFObject (S.base : Set M) ((1 + (n + n)) + 0) :=
    kernelObj (fourierSetting hc S)
      (zpow_ne_zero mα (ptVF_ne_zero ϖ hU)) (zpow_ne_zero mε (ptVF_ne_zero ϖ hU))
      (ptVF_zpow_mem_base hc ϖ hU S hS mα) (ptVF_zpow_mem_base hc ϖ hU S hS mε)
  let c := codeOf hc ϖ hU S hS X
  have hc' := codeOf_spec hc ϖ hU S hS X
  have hreal : (zeroDegCode (kernelFormula n mα mε)).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc X) :=
    zeroDegCode_realizes_plain hc ϖ S (kernelFormula n mα mε) X rfl (fun _ => rfl) (fun p t => by
      change p ∈ KSet (ptVF ϖ hU ^ mα) (ptVF ϖ hU ^ mε) ↔ _
      rw [holds_kernelFormula_model ϖ hU mα mε]
      rfl)
  obtain ⟨N, hN⟩ := fibre_volL_code_indep hc ϖ hU S hS X c (zeroDegCode (kernelFormula n mα mε))
    hc'.1 (zeroDegCode_isQF (kernelFormula_isQF n mα mε)) hc'.2 hreal
  refine ⟨N, fun L hL y x b => ?_⟩
  let p : Fin (1 + (n + n)) → L.carrier := Fin.append ![y] (Fin.append x b)
  have hrep : repLocal hc ϖ hU S hS (kernelRep hc ϖ hU S hS n mα mε) L p =
      qInvSqrt L.carrier ^ 0 * ((fibreCode c).volL L p Fin.elim0).toReal := by
    simp [kernelRep, repLocal, homLocal, c, X]
  rw [hrep, pow_zero, one_mul, hN L hL p, fibre_zeroDegCode_volL, holdsAt_kernelFormula_local L mα mε p]
  have hyI : p (yI n) = y := by simp [p, yI]
  have hxK (i : Fin n) : p (xK i) = x i := by simp [p, xK]
  have hbK (i : Fin n) : p (bK i) = b i := by
    have h1 : p (bK i) = Fin.append x b (Fin.addNat i n) := by simp [p, bK]
    rw [h1, show Fin.addNat i n = Fin.natAdd n i from Fin.ext (Nat.add_comm _ _), Fin.append_right]
  have hdot : (∑ i : Fin n, p (xK i) * p (bK i)) = dot L.carrier x b := by
    unfold dot
    exact Finset.sum_congr rfl fun i _ => by rw [hxK i, hbK i]
  rw [hyI, hdot]
  simp only [hxK, hbK]
  split_ifs <;> simp

/-! ### Proposition 3.6 (2): Fourier transform -/

include hU hS in
omit [CharZero (VF M)] in
private theorem fourierIFn_eq_of_radii {n : ℕ} (F : IRep (fourierSetting hc S) n)
    (mα mβ : ℤ) (hsupp : XSupp (ptVF ϖ hU ^ mα) F.1) (hconst : XConst (ptVF ϖ hU ^ mβ) F.1) :
    let Sf := fourierSetting hc S
    let mε : ℤ := -mβ - 1
    fourierIFn Sf n (Submodule.Quotient.mk F) =
      Submodule.Quotient.mk ⟨fourierRep Sf (zpow_ne_zero mα (ptVF_ne_zero ϖ hU))
          (zpow_ne_zero mε (ptVF_ne_zero ϖ hU))
          (ptVF_zpow_mem_base hc ϖ hU S hS mα) (ptVF_zpow_mem_base hc ϖ hU S hS mε) F.1,
        firstInv_fourierRep F.1 F.2 hsupp⟩ := by
  intro Sf mε
  let e₁ := ptVF ϖ hU ^ mα
  let r := ptVF ϖ hU ^ mβ
  let e₂ := ptVF ϖ hU ^ mε
  have he₁0 : e₁ ≠ 0 := zpow_ne_zero mα (ptVF_ne_zero ϖ hU)
  have hr0 : r ≠ 0 := zpow_ne_zero mβ (ptVF_ne_zero ϖ hU)
  have he₂0 : e₂ ≠ 0 := zpow_ne_zero mε (ptVF_ne_zero ϖ hU)
  have he₁ : e₁.val ∈ (Sf.C.base : Set M) := ptVF_zpow_mem_base hc ϖ hU S hS mα
  have he₂ : e₂.val ∈ (Sf.C.base : Set M) := ptVF_zpow_mem_base hc ϖ hU S hS mε
  have hout_large : ∀ {t : VF M}, Valued.v e₂ ≤ Valued.v t → 1 < Valued.v t * Valued.v r := by
    intro t ht
    have hϖ0 : ptVF ϖ hU ≠ 0 := ptVF_ne_zero ϖ hU
    have hϖpos : 0 < Valued.v (ptVF ϖ hU) := v_pos hϖ0
    have hϖlt : Valued.v (ptVF ϖ hU) < 1 := ptVF_v_lt_one ϖ hU
    have he₂r : e₂ * r = (ptVF ϖ hU)⁻¹ := by
      dsimp only [e₂, r, mε]
      rw [← zpow_add₀ hϖ0]
      have hexp : (-mβ - 1) + mβ = (-1 : ℤ) := by omega
      rw [hexp, zpow_neg_one]
    have hve₂r : Valued.v e₂ * Valued.v r = (Valued.v (ptVF ϖ hU))⁻¹ := by
      rw [← map_mul, he₂r, map_inv₀]
    calc (1 : ModelValueGroup M) < (Valued.v (ptVF ϖ hU))⁻¹ := (one_lt_inv₀ hϖpos).mpr hϖlt
      _ = Valued.v e₂ * Valued.v r := hve₂r.symm
      _ ≤ Valued.v t * Valued.v r := mul_le_mul_of_nonneg_right ht zero_le
  refine ifn_ext fun b => ?_
  rw [valueKCC_fourierIFn, valueKCC_mk, ifnBc_mk, fourierAt_mk, kccAt]
  by_cases hb : ∀ i, Valued.v (b i) < Valued.v e₂
  · congr 2
    exact (lastSlice_fourierRep F.1 F.2 hsupp b hb).symm
  · push Not at hb
    obtain ⟨i₀, hi₀⟩ := hb
    have hz := fourierAt_eq_zero (ext0 Sf b) (coord_mem_ext0 (S := Sf) b)
      (irepBc (base_subset_ext0 Sf b) F) (hconst.funBc (base_subset_ext0 Sf b)) i₀ (hout_large hi₀)
    rw [fourierAt_mk] at hz
    rw [hz]
    symm
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    show Inv _ ooSet (lastSlice Sf (fourierRep Sf he₁0 he₂0 he₁ he₂ F.1) b)
    rw [lastSlice_fourierRep_out F.1 b (fun h => not_lt.mpr hi₀ (h i₀))]
    exact inv_zero ooSet

private theorem dot_mem_fracIdeal {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n : ℕ} {x b : Fin n → K} {m₁ m₂ : ℤ}
    (hx : ∀ i, (m₁ : WithTop ℤ) ≤ ord K (x i)) (hb : ∀ i, (m₂ : WithTop ℤ) ≤ ord K (b i)) :
    dot K x b ∈ fracIdeal K (m₁ + m₂) := by
  unfold dot
  refine Finset.sum_induction (fun i => x i * b i) (fun z => z ∈ fracIdeal K (m₁ + m₂))
    (fun _ _ ha hb' => add_mem_fracIdeal K ha hb')
    (by change ((m₁ + m₂ : ℤ) : WithTop ℤ) ≤ ord K 0; rw [ord_zero]; exact le_top)
    (fun i _ => ?_)
  change ((m₁ + m₂ : ℤ) : WithTop ℤ) ≤ ord K (x i * b i)
  rw [ord_mul K (x i) (b i), WithTop.coe_add]
  exact add_le_add (hx i) (hb i)

private theorem quotient_out_add_sub_mem_maxIdeal {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (q : K ⧸ mmSub K) (c : K) :
    Quotient.out (q + QuotientAddGroup.mk (s := mmSub K) c) - c - Quotient.out q ∈ maxIdeal K := by
  let qc : K ⧸ mmSub K := QuotientAddGroup.mk (s := mmSub K) c
  have h1 : Quotient.out (q + qc) - (Quotient.out q + Quotient.out qc) ∈ maxIdeal K := by
    have hmk : QuotientAddGroup.mk (s := mmSub K) (Quotient.out q + Quotient.out qc) = q + qc := by
      rw [QuotientAddGroup.mk_add]
      exact congrArg₂ (· + ·) (Quotient.out_eq q) (Quotient.out_eq qc)
    rw [← hmk]
    exact quotient_out_sub_mem_maxIdeal K _
  have h2 : Quotient.out qc - c ∈ maxIdeal K := quotient_out_sub_mem_maxIdeal K c
  have hadd := (mmSub K).add_mem (show _ ∈ mmSub K from h1) (show _ ∈ mmSub K from h2)
  have heq : (Quotient.out (q + qc) - (Quotient.out q + Quotient.out qc)) + (Quotient.out qc - c) =
      Quotient.out (q + qc) - c - Quotient.out q := by ring
  rw [heq] at hadd
  exact hadd

omit [CharZero (VF M)] in
private theorem pullFun_eq_reindexFun {n m : ℕ} (e : Fin n ≃ Fin m)
    (f : (fourierSetting hc S).Fun n) :
    pullFun e e.surjective (fourierSetting hc S) f = reindexFun (fourierSetting hc S) e f := by
  refine Setting.Fun.ext fun p => ?_
  have h1 := pullFun_value e e.surjective f p
  have h2 := reindexFun_value e f p
  refine Agr.eq (h1.trans h2.symm ?_)
  intro c hc'
  rw [adjoinPt_comp_eq e e.surjective] at hc'
  exact Bounded.definable₁_of_mem (Or.inl hc')

include hU hS in
theorem proposition_3_6_2_aux {n : ℕ} (F Fhat : IRep (fourierSetting hc S) n)
    (hF : (Submodule.Quotient.mk Fhat : IFn (fourierSetting hc S) n) =
      fourierIFn (fourierSetting hc S) n (Submodule.Quotient.mk F))
    (R Rhat : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (hR : Quotient.mk _ R = F.1)
    (hRhat : Quotient.mk _ Rhat = Fhat.1) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ y : Fin n → L.carrier,
      locC hc ϖ hU S hS Rhat L ψ y = fourierDx L.carrier ψ (locC hc ϖ hU S hS R L ψ) y := by
  let Sf := fourierSetting hc S
  obtain ⟨mα, mβ, hXSupp, hXConst, N_rad, hN_rad⟩ := repLocal_irep_radii hc ϖ hU S hS F R hR
  obtain ⟨m_dR, _, N_dR, hN_dR⟩ := repLocal_vanish_const hc ϖ hU S hS R
  let mε : ℤ := -mβ - 1
  have he₁0 : ptVF ϖ hU ^ mα ≠ 0 := zpow_ne_zero mα (ptVF_ne_zero ϖ hU)
  have he₂0 : ptVF ϖ hU ^ mε ≠ 0 := zpow_ne_zero mε (ptVF_ne_zero ϖ hU)
  have he₁ : (ptVF ϖ hU ^ mα).val ∈ (Sf.C.base : Set M) := ptVF_zpow_mem_base hc ϖ hU S hS mα
  have he₂ : (ptVF ϖ hU ^ mε).val ∈ (Sf.C.base : Set M) := ptVF_zpow_mem_base hc ϖ hU S hS mε
  -- Build explicit representative `R_hat'` for `fourierRep`
  let R_E := kernelRep hc ϖ hU S hS n mα mε
  let R_prod := prodRep Sf R R_E
  let R_pre := pullRep (cK n) cK_surjective Sf R_prod
  let I_d : Fin 1 → Fin (1 + (n + n)) := fun _ => Fin.castAdd (n + n) 0
  let R_int := shearAddRep hc S I_d R_pre
  let R_K := Bounded.Rep.mulObj hc (closedUnitObj hc S) (Bounded.Rep.pint R_int)
  let R_Gr := pullRep (swapXB n) (swapXB n).surjective Sf R_K
  let R_hat' := Bounded.Rep.pint R_Gr
  have hmk_E : (Quotient.mk _ R_E : Sf.Fun (1 + (n + n))) = kernelFun Sf he₁0 he₂0 he₁ he₂ := rfl
  have hmk_prod : (Quotient.mk _ R_prod : Sf.Fun ((1 + n) + (1 + (n + n)))) =
      prodFun Sf F.1 (kernelFun Sf he₁0 he₂0 he₁ he₂) := by
    rw [← hR, ← hmk_E]; rfl
  have hmk_pre : (Quotient.mk _ R_pre : Sf.Fun ((1 + (n + n)) + 1)) =
      kerPre Sf F.1 (kernelFun Sf he₁0 he₂0 he₁ he₂) := by
    rw [kerPre, ← hmk_prod]; rfl
  have hI_d_embed {K : Type} [CommRing K] (d y : Fin 1 → K) (x b : Fin n → K) :
      Fin.append d (Fin.append x b) - embedVec I_d y = Fin.append (d - y) (Fin.append x b) := by
    funext u
    refine Fin.addCases (fun j => ?_) (fun j => ?_) u
    · rw [Subsingleton.elim j 0, Pi.sub_apply, Fin.append_left, Fin.append_left, Pi.sub_apply]
      have hemb : embedVec I_d y (Fin.castAdd (n + n) 0) = y 0 := by
        unfold embedVec
        rw [Fin.sum_univ_one]
        simp [I_d]
      rw [hemb]
    · rw [Pi.sub_apply, Fin.append_right, Fin.append_right]
      have hemb : embedVec I_d y (Fin.natAdd 1 j) = 0 := by
        apply embedVec_apply_not_mem
        intro l h
        have := congrArg Fin.val h
        simp [I_d] at this
        omega
      rw [hemb, sub_zero]
  have hmk_int : (Quotient.mk _ R_int : Sf.Fun ((1 + (n + n)) + 1)) =
      kerInt Sf F.1 (kernelFun Sf he₁0 he₂0 he₁ he₂) := by
    refine Setting.Fun.ext fun p => ?_
    obtain ⟨q, y, rfl⟩ := exists_append p
    obtain ⟨d, xb, rfl⟩ := exists_append q
    obtain ⟨x, b, rfl⟩ := exists_append xb
    have h1 := shearAddRep_value hc S I_d R_pre (Fin.append d (Fin.append x b)) y
    rw [hI_d_embed d y x b] at h1
    have h2 : Agr hc (Setting.Fun.value Sf (kerInt Sf F.1 (kernelFun Sf he₁0 he₂0 he₁ he₂))
          (Fin.append (Fin.append d (Fin.append x b)) y))
        (Setting.Fun.value Sf (kerPre Sf F.1 (kernelFun Sf he₁0 he₂0 he₁ he₂))
          (Bounded.unaryPt (dQ n) (yQ n) (1 : VF M) 1 (Fin.append (Fin.append d (Fin.append x b)) y))) :=
      Setting.Fun.unary_value (S := Sf) (dQ n) (yQ n) yQ_ne_dQ 1 1 one_ne_zero Sf.one_mem_base
        Sf.one_mem_base (kerPre Sf F.1 (kernelFun Sf he₁0 he₂0 he₁ he₂)) _
    rw [unaryPt_dQ, ← hmk_pre] at h2
    refine Agr.eq (h1.trans h2.symm ?_)
    have hpt : Fin.append (Fin.append (d - y) (Fin.append x b)) y =
        (shearAddTransport hc S I_d).pt (Fin.append (Fin.append d (Fin.append x b)) y) := by
      rw [shearAddTransport_pt, hI_d_embed d y x b]
    rw [hpt]
    exact fun c hc' => ((shearAddTransport hc S I_d).definable _ c hc').mono Set.subset_union_left
  have hmk_K : (Quotient.mk _ R_K : Sf.Fun (1 + (n + n))) =
      kerK Sf F.1 (kernelFun Sf he₁0 he₂0 he₁ he₂) := by
    rw [mk_mulObj_O, kerK, ← hmk_int]
    rfl
  have hmk_Gr : (Quotient.mk _ R_Gr : Sf.Fun ((1 + n) + n)) =
      reindexFun Sf (swapXB n) (kerK Sf F.1 (kernelFun Sf he₁0 he₂0 he₁ he₂)) := by
    rw [← pullFun_eq_reindexFun hc S (swapXB n), ← hmk_K]
    rfl
  have hmk_hat' : (Quotient.mk _ R_hat' : Sf.Fun (1 + n)) =
      fourierRep Sf he₁0 he₂0 he₁ he₂ F.1 := by
    rw [fourierRep, ← hmk_Gr]
    rfl
  let Fhat' : IRep Sf n := ⟨fourierRep Sf he₁0 he₂0 he₁ he₂ F.1, firstInv_fourierRep F.1 F.2 hXSupp⟩
  have hIFn_eq : (Submodule.Quotient.mk Fhat : IFn Sf n) = Submodule.Quotient.mk Fhat' :=
    hF.trans (fourierIFn_eq_of_radii hc ϖ hU S hS F mα mβ hXSupp hXConst)
  -- Collect all local bounds
  obtain ⟨N_congr, hN_congr⟩ := locC_congr_of_ifn_eq hc ϖ hU S hS Fhat Fhat' Rhat R_hat' hRhat hmk_hat' hIFn_eq
  obtain ⟨N_E, hN_E⟩ := repLocal_kernelRep hc ϖ hU S hS n mα mε
  obtain ⟨N_prod, hN_prod⟩ := repLocal_prodRep hc ϖ hU S hS R R_E
  obtain ⟨N_pre, hN_pre⟩ := repLocal_pullRep hc ϖ hU S hS (cK n) cK_surjective R_prod
  obtain ⟨N_int, hN_int⟩ := repLocal_shearAddRep hc ϖ hU S hS I_d R_pre
  obtain ⟨N_pint1, hN_pint1⟩ := corollary_3_4_2_pint hc ϖ hU S hS R_int
  obtain ⟨N_O, hN_O⟩ := repLocal_mulObj_O hc ϖ hU S hS (Bounded.Rep.pint R_int)
  obtain ⟨N_Gr, hN_Gr⟩ := repLocal_pullRep hc ϖ hU S hS (swapXB n) (swapXB n).surjective R_K
  obtain ⟨N_pint2, hN_pint2⟩ := corollary_3_4_2_pint hc ϖ hU S hS R_Gr
  let N := max (max (max N_congr N_rad) (max N_dR N_E))
    (max (max (max N_prod N_pre) (max N_int N_pint1)) (max (max N_O N_Gr) N_pint2))
  refine ⟨N, fun L hL ψ hψ b => ?_⟩
  have hL_congr : N_congr < L.p := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hL
  have hL_rad : N_rad < L.p := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hL
  have hL_dR : N_dR < L.p := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hL
  have hL_E : N_E < L.p := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hL
  have hL_prod : N_prod < L.p := lt_of_le_of_lt ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)) hL
  have hL_pre : N_pre < L.p := lt_of_le_of_lt ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)) hL
  have hL_int : N_int < L.p := lt_of_le_of_lt ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)) hL
  have hL_pint1 : N_pint1 < L.p := lt_of_le_of_lt ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)) hL
  have hL_O : N_O < L.p := lt_of_le_of_lt ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hL
  have hL_Gr : N_Gr < L.p := lt_of_le_of_lt ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hL
  have hL_pint2 : N_pint2 < L.p := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hL
  obtain ⟨hR_supp, hR_const, hR_mm⟩ := hN_rad L hL_rad
  have hR_dvan : ∀ (d : L.carrier) (x : Fin n → L.carrier),
      ¬ (((m_dR * eL L : ℤ) : WithTop ℤ) < ord L.carrier d) →
        repLocal hc ϖ hU S hS R L (Fin.append ![d] x) = 0 := fun d x hd =>
    (hN_dR L hL_dR).1 (Fin.append ![d] x) ⟨Fin.castAdd n 0, by simpa using hd⟩
  rw [hN_congr L hL_congr ψ hψ b]
  -- Evaluate `repLocal R_K L`
  have hRK (d : L.carrier) (x : Fin n → L.carrier) :
      repLocal hc ϖ hU S hS R_K L (Fin.append ![d] (Fin.append x b)) =
        if ∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)
        then repLocal hc ϖ hU S hS R L (Fin.append ![d - dot L.carrier x b] x)
        else 0 := by
    rw [hN_O L hL_O, hN_pint1 L hL_pint1]
    have hfun : (fun u : Fin 1 → L.carrier =>
          repLocal hc ϖ hU S hS R_int L (Fin.append (Fin.append ![d] (Fin.append x b)) u)) =
        fun u => if (∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)) ∧
            (∀ i, ((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (x i))
          then (if u 0 - dot L.carrier x b ∈ maxIdeal L.carrier
            then repLocal hc ϖ hU S hS R L (Fin.append ![d - u 0] x) else 0)
          else 0 := by
      funext u
      have hu : u = ![u 0] := funext fun j => by rw [Subsingleton.elim j 0]; rfl
      conv_lhs => rw [hu]
      rw [hN_int L hL_int, hI_d_embed ![d] ![u 0] x b, hN_pre L hL_pre, comp_cK, hN_prod L hL_prod, hN_E L hL_E]
      have hsub1 : (![d] : Fin 1 → L.carrier) - ![u 0] = ![d - u 0] :=
        funext fun j => by rw [Subsingleton.elim j 0]; simp
      rw [hsub1]
      by_cases hbx : (∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)) ∧
          (∀ i, ((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (x i))
      · by_cases hdu : u 0 - dot L.carrier x b ∈ maxIdeal L.carrier
        · have h3 : u 0 - dot L.carrier x b ∈ maxIdeal L.carrier ∧
              (∀ i, ((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (x i)) ∧
              (∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)) := ⟨hdu, hbx.2, hbx.1⟩
          rw [ite_eq_left_iff.mpr fun h => (h h3).elim,
            ite_eq_left_iff.mpr fun h => (h hbx).elim,
            ite_eq_left_iff.mpr fun h => (h hdu).elim, mul_one]
        · have h3 : ¬ (u 0 - dot L.carrier x b ∈ maxIdeal L.carrier ∧
              (∀ i, ((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (x i)) ∧
              (∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i))) := fun h => hdu h.1
          rw [ite_eq_right_iff.mpr fun h => (h3 h).elim,
            ite_eq_left_iff.mpr fun h => (h hbx).elim,
            ite_eq_right_iff.mpr fun h => (hdu h).elim, mul_zero]
      · have hnot : ¬ (u 0 - dot L.carrier x b ∈ maxIdeal L.carrier ∧
            (∀ i, ((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (x i)) ∧
            (∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i))) :=
          fun h => hbx ⟨h.2.2, h.2.1⟩
        simp only [hbx, hnot, ite_false, mul_zero]
    rw [hfun]
    by_cases hb : ∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)
    · rw [ite_eq_left_iff.mpr fun h => (h hb).elim]
      by_cases hx : ∀ i, ((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (x i)
      · have hbx : (∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)) ∧
            (∀ i, ((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (x i)) := ⟨hb, hx⟩
        simp_rw [ite_eq_left_iff.mpr fun h => (h hbx).elim]
        refine integral_dx1_single_coset L.carrier (dot L.carrier x b)
          (g := fun u => repLocal hc ϖ hU S hS R L (Fin.append ![d - u] x)) (fun u e he => ?_)
        have heq : d - (u + e) = (d - u) + (-e) := by ring
        rw [heq]
        exact hR_mm (d - u) (-e) x ((mmSub L.carrier).neg_mem he)
      · have hnot : ¬ ((∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)) ∧
            (∀ i, ((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (x i))) := fun h => hx h.2
        simp_rw [ite_eq_right_iff.mpr fun h => (hnot h).elim]
        rw [integral_zero, mul_zero]
        exact (hR_supp (d - dot L.carrier x b) x (not_forall.mp hx)).symm
    · have hnot : ¬ ((∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)) ∧
          (∀ i, ((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (x i))) := fun h => hb h.1
      simp_rw [ite_eq_right_iff.mpr fun h => (hnot h).elim]
      rw [ite_eq_right_iff.mpr fun h => (hb h).elim, integral_zero, mul_zero]
  -- Evaluate `repLocal R_hat' L`
  have hRhat' (d : L.carrier) :
      repLocal hc ϖ hU S hS R_hat' L (Fin.append ![d] b) =
        if ∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)
        then ∫ x, repLocal hc ϖ hU S hS R L (Fin.append ![d - dot L.carrier x b] x) ∂(dxMeasure L.carrier n)
        else 0 := by
    rw [hN_pint2 L hL_pint2]
    have hfun : (fun x : Fin n → L.carrier =>
          repLocal hc ϖ hU S hS R_Gr L (Fin.append (Fin.append ![d] b) x)) =
        fun x => if ∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)
          then repLocal hc ϖ hU S hS R L (Fin.append ![d - dot L.carrier x b] x)
          else 0 := by
      funext x
      rw [hN_Gr L hL_Gr, comp_swapXB, hRK d x]
    rw [hfun]
    by_cases hb : ∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)
    · simp_rw [ite_eq_left_iff.mpr fun h => (h hb).elim]
    · simp_rw [ite_eq_right_iff.mpr fun h => (hb h).elim]; rw [integral_zero]
  -- Split into `b` inside or outside the box `mε * eL L`
  by_cases hb : ∀ i, ((mε * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)
  · -- Inside the box: interchange finite sum over `L/𝔪_L` and `∫ x ∂dx`
    let M₀ : ℤ := min (m_dR * eL L + 1) ((mα + mε) * eL L)
    have hfin := finite_quotient_fracIdeal L.carrier M₀
    let S_d : Finset (L.carrier ⧸ mmSub L.carrier) := hfin.toFinset
    have hmemS (q : L.carrier ⧸ mmSub L.carrier) : q ∈ S_d ↔ Quotient.out q ∈ fracIdeal L.carrier M₀ :=
      Set.Finite.mem_toFinset hfin
    have hvan_out (q : L.carrier ⧸ mmSub L.carrier) (hq : q ∉ S_d) (x : Fin n → L.carrier) :
        repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out q - dot L.carrier x b] x) = 0 := by
      by_cases hx : ∀ i, ((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (x i)
      · apply hR_dvan
        intro hlt
        have h1 : Quotient.out q - dot L.carrier x b ∈ fracIdeal L.carrier M₀ :=
          fracIdeal_mono L.carrier (min_le_left _ _) ((lt_ord_iff_add_one_le_ord L.carrier _ _).mp hlt)
        have h2 : dot L.carrier x b ∈ fracIdeal L.carrier M₀ := by
          have hdot' : dot L.carrier x b ∈ fracIdeal L.carrier (mα * eL L + mε * eL L) :=
            dot_mem_fracIdeal (fun i => (hx i).le) (fun i => (hb i).le)
          have hadd : mα * eL L + mε * eL L = (mα + mε) * eL L := by ring
          rw [hadd] at hdot'
          exact fracIdeal_mono L.carrier (min_le_right _ _) hdot'
        have hqmem : Quotient.out q ∈ fracIdeal L.carrier M₀ := by
          have heq : Quotient.out q = (Quotient.out q - dot L.carrier x b) + dot L.carrier x b := by ring
          rw [heq]
          exact add_mem_fracIdeal L.carrier h1 h2
        exact hq ((hmemS q).mpr hqmem)
      · exact hR_supp _ x (not_forall.mp hx)
    have hloc_int (q : L.carrier ⧸ mmSub L.carrier) :
        Integrable (fun x : Fin n → L.carrier =>
          (repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out q - dot L.carrier x b] x) : ℂ) *
            ψ (Quotient.out q)) (dxMeasure L.carrier n) := by
      let γloc : ℤ := max (mβ * eL L) (-mε * eL L)
      refine integrable_of_vanish_const L.carrier (mα * eL L) γloc (fun x hx => ?_) (fun x e he => ?_)
      · rw [hR_supp _ x hx]; simp
      · have he_b : ∀ i, ((mβ * eL L : ℤ) : WithTop ℤ) < ord L.carrier (e i) := fun i =>
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr (le_max_left _ _)) (he i)
        have he_dot : dot L.carrier e b ∈ maxIdeal L.carrier := by
          rw [← fracIdeal_one L.carrier]
          have hdot' : dot L.carrier e b ∈ fracIdeal L.carrier ((-mε * eL L + 1) + mε * eL L) :=
            dot_mem_fracIdeal
              (fun i => (lt_ord_iff_add_one_le_ord L.carrier _ _).mp
                (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (le_max_right _ _)) (he i)))
              (fun i => (hb i).le)
          have h1 : (-mε * eL L + 1) + mε * eL L = 1 := by ring
          rwa [h1] at hdot'
        have hdot_add : dot L.carrier (x + e) b = dot L.carrier x b + dot L.carrier e b := by
          unfold dot
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        have heq : Quotient.out q - dot L.carrier (x + e) b =
            (Quotient.out q - dot L.carrier x b) + (-dot L.carrier e b) := by
          rw [hdot_add]; ring
        rw [heq, hR_mm _ _ _ ((mmSub L.carrier).neg_mem he_dot), hR_const _ x e he_b]
    -- Compute `locC R_hat' L ψ b`
    unfold locC
    have hhat_term (q : L.carrier ⧸ mmSub L.carrier) :
        (repLocal hc ϖ hU S hS R_hat' L (Fin.append ![Quotient.out q] b) : ℂ) * ψ (Quotient.out q) =
          ∫ x, (repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out q - dot L.carrier x b] x) : ℂ) *
            ψ (Quotient.out q) ∂(dxMeasure L.carrier n) := by
      rw [hRhat' (Quotient.out q), ite_eq_left_iff.mpr fun h => (h hb).elim,
        ← integral_complex_ofReal, ← integral_mul_const]
    simp_rw [hhat_term]
    rw [finsum_eq_sum_of_support_subset (s := S_d) _ (fun q hq => by
      by_contra hnot
      apply hq
      dsimp only
      exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => by
        dsimp only; rw [hvan_out q hnot x]; simp))]
    rw [← integral_finsetSum S_d (fun q _ => hloc_int q)]
    unfold fourierDx
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    -- Pointwise in `x`: shift `q` by `mk (dot x b)`
    dsimp only
    rw [← finsum_eq_sum_of_support_subset (s := S_d) _ (fun q hq => by
      by_contra hnot
      exact hq (by dsimp only; rw [hvan_out q hnot x]; simp))]
    let qdot : L.carrier ⧸ mmSub L.carrier := QuotientAddGroup.mk (s := mmSub L.carrier) (dot L.carrier x b)
    rw [← finsum_comp_equiv (Equiv.addRight qdot)]
    have hshift (q : L.carrier ⧸ mmSub L.carrier) :
        (repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out (q + qdot) - dot L.carrier x b] x) : ℂ) *
            ψ (Quotient.out (q + qdot)) =
          ((repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out q] x) : ℂ) * ψ (Quotient.out q)) *
            ψ (dot L.carrier x b) := by
      have hdiff := quotient_out_add_sub_mem_maxIdeal q (dot L.carrier x b)
      have heq : Quotient.out (q + qdot) - dot L.carrier x b =
          Quotient.out q + (Quotient.out (q + qdot) - dot L.carrier x b - Quotient.out q) := by ring
      rw [heq, hR_mm _ _ _ hdiff, psi_quotient_out_add L.carrier hψ q qdot]
      have hψdot : ψ (Quotient.out qdot) = ψ (dot L.carrier x b) := by
        have hsub := quotient_out_sub_mem_maxIdeal L.carrier (dot L.carrier x b)
        have h1 : Quotient.out qdot = dot L.carrier x b + (Quotient.out qdot - dot L.carrier x b) := by ring
        rw [h1, psi_add_maxIdeal L.carrier hψ hsub]
      rw [hψdot]
      ring
    simp_rw [Equiv.coe_addRight, hshift]
    let hfinR := finite_quotient_fracIdeal L.carrier (m_dR * eL L + 1)
    let S_dR : Finset (L.carrier ⧸ mmSub L.carrier) := hfinR.toFinset
    have hvanR (q : L.carrier ⧸ mmSub L.carrier) (hq : q ∉ S_dR) :
        repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out q] x) = 0 := by
      apply hR_dvan
      intro hlt
      exact hq ((Set.Finite.mem_toFinset hfinR).mpr ((lt_ord_iff_add_one_le_ord L.carrier _ _).mp hlt))
    rw [finsum_eq_sum_of_support_subset (s := S_dR) _ (fun q hq => by
          by_contra hnot; exact hq (by dsimp only; rw [hvanR q hnot]; simp)),
        ← Finset.sum_mul]
    congr 1
    exact (finsum_eq_sum_of_support_subset (s := S_dR) _ (fun q hq => by
      by_contra hnot; exact hq (by dsimp only; rw [hvanR q hnot]; simp))).symm
  · -- Outside the box: both sides vanish
    have hLHS : locC hc ϖ hU S hS R_hat' L ψ b = 0 := by
      unfold locC
      have hz (q : L.carrier ⧸ mmSub L.carrier) :
          (repLocal hc ϖ hU S hS R_hat' L (Fin.append ![Quotient.out q] b) : ℂ) * ψ (Quotient.out q) = 0 := by
        rw [hRhat' (Quotient.out q), ite_eq_right_iff.mpr fun h => (hb h).elim]
        simp
      simp_rw [hz]
      exact finsum_zero
    rw [hLHS]
    symm
    push Not at hb
    obtain ⟨i₀, hi₀⟩ := hb
    have hinv_loc : ∀ x e : Fin n → L.carrier,
        (∀ i, ((mβ * eL L : ℤ) : WithTop ℤ) < ord L.carrier (e i)) →
          locC hc ϖ hU S hS R L ψ (x + e) = locC hc ϖ hU S hS R L ψ x := fun x e he => by
      unfold locC
      exact finsum_congr fun q => by rw [hR_const (Quotient.out q) x e he]
    refine fourierDx_eq_zero_of_const_ball L.carrier hψ hinv_loc ⟨i₀, ?_⟩
    intro hle
    have hlt : ((mε * eL L : ℤ) : WithTop ℤ) < ((-(mβ * eL L) : ℤ) : WithTop ℤ) := by
      rw [WithTop.coe_lt_coe]
      have hepos := eL_pos L
      dsimp only [mε]
      nlinarith
    exact not_lt_of_ge hi₀ (lt_of_lt_of_le hlt hle)

/-! ### Proposition 3.6 (3): Convolution -/

include hU hS in
theorem proposition_3_6_3_aux {n : ℕ} (F G H : IRep (fourierSetting hc S) n)
    (hH : (Submodule.Quotient.mk H : IFn (fourierSetting hc S) n) =
      convIFn (fourierSetting hc S) n (Submodule.Quotient.mk F) (Submodule.Quotient.mk G))
    (R R' R'' : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (hR : Quotient.mk _ R = F.1)
    (hR' : Quotient.mk _ R' = G.1) (hR'' : Quotient.mk _ R'' = H.1) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ a : Fin n → L.carrier,
      locC hc ϖ hU S hS R'' L ψ a =
        convDx L.carrier (locC hc ϖ hU S hS R L ψ) (locC hc ϖ hU S hS R' L ψ) a := by
  let Sf := fourierSetting hc S
  -- Build explicit representative `R_qconv` for `ifnConv Sf F.1 G.1`
  let R_prod := prodRep Sf R' R
  let R_W := shearAddRep hc S (id : Fin (1 + n) → Fin (1 + n)) R_prod
  let R_conv := Bounded.Rep.pint R_W
  let R_qconv := Bounded.Rep.mulObj hc (closedUnitObj hc S) R_conv
  have hmk_prod : (Quotient.mk _ R_prod : Sf.Fun ((1 + n) + (1 + n))) = prodFun Sf G.1 F.1 := by
    rw [← hR, ← hR']; rfl
  have hmk_W : (Quotient.mk _ R_W : Sf.Fun ((1 + n) + (1 + n))) =
      shearN Sf (prodFun Sf G.1 F.1) := by
    refine Setting.Fun.ext fun p => ?_
    obtain ⟨w, v, rfl⟩ := exists_append p
    have h1 := shearAddRep_value hc S (id : Fin (1 + n) → Fin (1 + n)) R_prod w v
    have hemb : embedVec (id : Fin (1 + n) → Fin (1 + n)) v = v :=
      funext fun i => embedVec_apply_eq Function.injective_id v i
    rw [hemb] at h1
    have h1' : Agr hc (Setting.Fun.value Sf (Quotient.mk _ R_W) (Fin.append w v))
        (Setting.Fun.value Sf (prodFun Sf G.1 F.1) (Fin.append (w - v) v)) := by
      rw [← hmk_prod]
      exact h1
    have h2 := shearN_value (prodFun Sf G.1 F.1) w v
    exact Agr.eq (h1'.trans h2.symm (shearN_params w v Set.subset_union_left))
  have hmk_conv : (Quotient.mk _ R_conv : Sf.Fun (1 + n)) = convN Sf F.1 G.1 := by
    rw [convN, ← hmk_W]; rfl
  have hmk_qconv : (Quotient.mk _ R_qconv : Sf.Fun (1 + n)) = (convIRepR Sf n F G).1 := by
    change Quotient.mk _ (Bounded.Rep.mulObj hc (closedUnitObj hc S) R_conv) = qS Sf • convN Sf F.1 G.1
    rw [mk_mulObj_O, hmk_conv]
  -- Collect local bounds
  obtain ⟨N_congr, hN_congr⟩ := locC_congr_of_ifn_eq hc ϖ hU S hS H (convIRepR Sf n F G) R'' R_qconv
    hR'' hmk_qconv (hH.trans (convIFn_mk F G))
  obtain ⟨N_prod, hN_prod⟩ := repLocal_prodRep hc ϖ hU S hS R' R
  obtain ⟨N_W, hN_W⟩ := repLocal_shearAddRep hc ϖ hU S hS (id : Fin (1 + n) → Fin (1 + n)) R_prod
  obtain ⟨N_pint, hN_pint⟩ := corollary_3_4_2_pint hc ϖ hU S hS R_W
  obtain ⟨N_O, hN_O⟩ := repLocal_mulObj_O hc ϖ hU S hS R_conv
  obtain ⟨mα₁, mβ₁, N_vc₁, hN_vc₁⟩ := repLocal_vanish_const hc ϖ hU S hS R
  obtain ⟨mα₂, mβ₂, N_vc₂, hN_vc₂⟩ := repLocal_vanish_const hc ϖ hU S hS R'
  obtain ⟨_, _, _, _, N_mm₁, hN_mm₁⟩ := repLocal_irep_radii hc ϖ hU S hS F R hR
  obtain ⟨_, _, _, _, N_mm₂, hN_mm₂⟩ := repLocal_irep_radii hc ϖ hU S hS G R' hR'
  let N := max (max (max N_congr N_prod) (max N_W N_pint))
    (max (max N_O N_vc₁) (max (max N_vc₂ N_mm₁) N_mm₂))
  refine ⟨N, fun L hL ψ hψ a => ?_⟩
  have hL_congr : N_congr < L.p := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hL
  have hL_prod : N_prod < L.p := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hL
  have hL_W : N_W < L.p := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hL
  have hL_pint : N_pint < L.p := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hL
  have hL_O : N_O < L.p := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hL
  have hL_vc₁ : N_vc₁ < L.p := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hL
  have hL_vc₂ : N_vc₂ < L.p := lt_of_le_of_lt ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hL
  have hL_mm₁ : N_mm₁ < L.p := lt_of_le_of_lt ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hL
  have hL_mm₂ : N_mm₂ < L.p := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hL
  obtain ⟨hR₁_supp, hR₁_const⟩ := hN_vc₁ L hL_vc₁
  obtain ⟨hR₂_supp, hR₂_const⟩ := hN_vc₂ L hL_vc₂
  have hR₁_mm := (hN_mm₁ L hL_mm₁).2.2
  have hR₂_mm := (hN_mm₂ L hL_mm₂).2.2
  rw [hN_congr L hL_congr ψ hψ a]
  -- Common finite quotient set `S_u` covering both `d`-supports
  let m_d : ℤ := min (mα₁ * eL L + 1) (mα₂ * eL L + 1)
  have hfin := finite_quotient_fracIdeal L.carrier m_d
  let S_u : Finset (L.carrier ⧸ mmSub L.carrier) := hfin.toFinset
  have hmemS (q : L.carrier ⧸ mmSub L.carrier) : q ∈ S_u ↔ Quotient.out q ∈ fracIdeal L.carrier m_d :=
    Set.Finite.mem_toFinset hfin
  have hR₁_dvan (u : L.carrier) (x : Fin n → L.carrier) (hu : u ∉ fracIdeal L.carrier m_d) :
      repLocal hc ϖ hU S hS R L (Fin.append ![u] x) = 0 := by
    apply hR₁_supp
    refine ⟨Fin.castAdd n 0, fun hlt => hu ?_⟩
    rw [Fin.append_left, Matrix.cons_val_zero] at hlt
    exact fracIdeal_mono L.carrier (min_le_left _ _) ((lt_ord_iff_add_one_le_ord L.carrier _ _).mp hlt)
  have hR₂_dvan (u : L.carrier) (x : Fin n → L.carrier) (hu : u ∉ fracIdeal L.carrier m_d) :
      repLocal hc ϖ hU S hS R' L (Fin.append ![u] x) = 0 := by
    apply hR₂_supp
    refine ⟨Fin.castAdd n 0, fun hlt => hu ?_⟩
    rw [Fin.append_left, Matrix.cons_val_zero] at hlt
    exact fracIdeal_mono L.carrier (min_le_right _ _) ((lt_ord_iff_add_one_le_ord L.carrier _ _).mp hlt)
  -- Helper: split `Fin.append ![d] a - Fin.append u x`
  have hsub_app (d : L.carrier) (u : Fin 1 → L.carrier) (x : Fin n → L.carrier) :
      Fin.append ![d] a - Fin.append u x = Fin.append ![d - u 0] (a - x) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Subsingleton.elim j 0]; simp
    · simp
  -- Step 1: evaluate `repLocal R_qconv L (Fin.append ![d] a)` via Fubini + `integral_dx1`
  have hRqconv (d : L.carrier) :
      repLocal hc ϖ hU S hS R_qconv L (Fin.append ![d] a) =
        ∫ x, (∑ u ∈ S_u,
          repLocal hc ϖ hU S hS R' L (Fin.append ![d - Quotient.out u] (a - x)) *
          repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out u] x)) ∂(dxMeasure L.carrier n) := by
    rw [hN_O L hL_O, hN_pint L hL_pint]
    have hfun : (fun v : Fin (1 + n) → L.carrier =>
          repLocal hc ϖ hU S hS R_W L (Fin.append (Fin.append ![d] a) v)) =
        fun v => repLocal hc ϖ hU S hS R' L (Fin.append ![d] a - v) *
          repLocal hc ϖ hU S hS R L v := by
      funext v
      have hemb : embedVec (id : Fin (1 + n) → Fin (1 + n)) v = v :=
        funext fun i => embedVec_apply_eq Function.injective_id v i
      rw [hN_W L hL_W, hemb, hN_prod L hL_prod]
    rw [hfun]
    have hint_v : Integrable (fun v : Fin (1 + n) → L.carrier =>
        repLocal hc ϖ hU S hS R' L (Fin.append ![d] a - v) * repLocal hc ϖ hU S hS R L v)
        (dxMeasure L.carrier (1 + n)) := by
      refine integrable_of_vanish_const L.carrier (mα₁ * eL L) (max (mβ₁ * eL L) (mβ₂ * eL L))
        (fun v hv => by rw [hR₁_supp v hv, mul_zero]) (fun v e he => ?_)
      have he₁' : ∀ i, ((mβ₁ * eL L : ℤ) : WithTop ℤ) < ord L.carrier (e i) := fun i =>
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr (le_max_left _ _)) (he i)
      have he₂' : ∀ i, ((mβ₂ * eL L : ℤ) : WithTop ℤ) < ord L.carrier ((-e) i) := fun i => by
        rw [Pi.neg_apply, ord_neg' L.carrier]
        exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (le_max_right _ _)) (he i)
      have hsube : Fin.append ![d] a - (v + e) = (Fin.append ![d] a - v) + (-e) := by abel
      rw [hsube, hR₂_const _ _ he₂', hR₁_const _ _ he₁']
    rw [integral_dxMeasure_append_comm L.carrier hint_v, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hinner : (fun u : Fin 1 → L.carrier =>
          repLocal hc ϖ hU S hS R' L (Fin.append ![d] a - Fin.append u x) *
          repLocal hc ϖ hU S hS R L (Fin.append u x)) =
        fun u => repLocal hc ϖ hU S hS R' L (Fin.append ![d - u 0] (a - x)) *
          repLocal hc ϖ hU S hS R L (Fin.append ![u 0] x) := by
      funext u
      have hu : u = ![u 0] := funext fun j => by rw [Subsingleton.elim j 0]; rfl
      rw [hsub_app d u x]
      exact congrArg₂ (· * ·) rfl (congrArg (repLocal hc ϖ hU S hS R L) (congrArg (fun w => Fin.append w x) hu))
    dsimp only
    rw [hinner]
    rw [integral_dx1_mul_inv_qInvSqrt_eq_finsum L.carrier
      (f := fun u => repLocal hc ϖ hU S hS R' L (Fin.append ![d - u] (a - x)) *
          repLocal hc ϖ hU S hS R L (Fin.append ![u] x))
      (fun u e he => by
        have h1 : d - (u + e) = (d - u) + (-e) := by ring
        rw [h1, hR₂_mm (d - u) (-e) (a - x) ((mmSub L.carrier).neg_mem he), hR₁_mm u e x he])
      m_d (fun u hu => by rw [hR₁_dvan u x hu, mul_zero])]
    exact finsum_eq_sum_of_support_subset (s := S_u) _ (fun u hu => by
      by_contra hnot
      exact hu (by dsimp only; rw [hR₁_dvan (Quotient.out u) x (fun h => hnot ((hmemS u).mpr h)), mul_zero]))
  -- Step 2: integrability in `x` for each `(q, u)`
  have hint_qu (q u : L.carrier ⧸ mmSub L.carrier) :
      Integrable (fun x : Fin n → L.carrier =>
        ((repLocal hc ϖ hU S hS R' L (Fin.append ![Quotient.out q - Quotient.out u] (a - x)) : ℂ) *
          (repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out u] x) : ℂ)) * ψ (Quotient.out q))
        (dxMeasure L.carrier n) := by
    refine integrable_of_vanish_const L.carrier (mα₁ * eL L) (max (mβ₁ * eL L) (mβ₂ * eL L))
      (fun x hx => ?_) (fun x e he => ?_)
    · have h0 : repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out u] x) = 0 := by
        obtain ⟨i, hi⟩ := hx
        exact hR₁_supp _ ⟨Fin.natAdd 1 i, by simpa using hi⟩
      rw [h0]; simp
    · have hadd1 : Fin.append ![Quotient.out u] (x + e) =
          Fin.append ![Quotient.out u] x + Fin.append ![0] e := by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      have hadd2 : Fin.append ![Quotient.out q - Quotient.out u] (a - (x + e)) =
          Fin.append ![Quotient.out q - Quotient.out u] (a - x) + Fin.append ![0] (-e) := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp
        · simp only [Fin.append_right, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; abel
      have he₁' : ∀ i : Fin (1 + n), ((mβ₁ * eL L : ℤ) : WithTop ℤ) < ord L.carrier (Fin.append ![0] e i) := by
        intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Subsingleton.elim j 0]; simp only [Fin.append_left, Matrix.cons_val_zero, ord_zero]; exact WithTop.coe_lt_top _
        · simpa using lt_of_le_of_lt (WithTop.coe_le_coe.mpr (le_max_left _ _)) (he j)
      have he₂' : ∀ i : Fin (1 + n), ((mβ₂ * eL L : ℤ) : WithTop ℤ) < ord L.carrier (Fin.append ![0] (-e) i) := by
        intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Subsingleton.elim j 0]; simp only [Fin.append_left, Matrix.cons_val_zero, ord_zero]; exact WithTop.coe_lt_top _
        · simp only [Fin.append_right, Pi.neg_apply, ord_neg' L.carrier]
          exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (le_max_right _ _)) (he j)
      rw [hadd1, hadd2, hR₁_const _ _ he₁', hR₂_const _ _ he₂']
  -- Step 3: vanishing for `q ∉ S_u`
  have hq_van (q : L.carrier ⧸ mmSub L.carrier) (hq : q ∉ S_u) (u : L.carrier ⧸ mmSub L.carrier)
      (x : Fin n → L.carrier) :
      repLocal hc ϖ hU S hS R' L (Fin.append ![Quotient.out q - Quotient.out u] (a - x)) *
        repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out u] x) = 0 := by
    by_cases hu : Quotient.out u ∈ fracIdeal L.carrier m_d
    · have hqu : Quotient.out q - Quotient.out u ∉ fracIdeal L.carrier m_d := by
        intro hmem
        have heq : Quotient.out q = (Quotient.out q - Quotient.out u) + Quotient.out u := by ring
        exact hq ((hmemS q).mpr (heq ▸ add_mem_fracIdeal L.carrier hmem hu))
      rw [hR₂_dvan _ _ hqu, zero_mul]
    · rw [hR₁_dvan _ _ hu, mul_zero]
  -- Step 4: assemble `locC R_qconv L ψ a = convDx L (locC R L ψ) (locC R' L ψ) a`
  unfold locC
  have hterm (q : L.carrier ⧸ mmSub L.carrier) :
      (repLocal hc ϖ hU S hS R_qconv L (Fin.append ![Quotient.out q] a) : ℂ) * ψ (Quotient.out q) =
        ∫ x, (∑ u ∈ S_u,
          ((repLocal hc ϖ hU S hS R' L (Fin.append ![Quotient.out q - Quotient.out u] (a - x)) : ℂ) *
            (repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out u] x) : ℂ)) * ψ (Quotient.out q))
          ∂(dxMeasure L.carrier n) := by
    rw [hRqconv (Quotient.out q), ← integral_complex_ofReal, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  simp_rw [hterm]
  rw [finsum_eq_sum_of_support_subset (s := S_u) _ (fun q hq => by
    by_contra hnot
    apply hq
    dsimp only
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => Finset.sum_eq_zero fun u _ => by
      rw [← Complex.ofReal_mul, hq_van q hnot u x]; simp))]
  rw [← integral_finsetSum S_u (fun q _ => integrable_finsetSum S_u fun u _ => hint_qu q u)]
  unfold convDx
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Finset.sum_comm]
  have hinner_u (u : L.carrier ⧸ mmSub L.carrier) :
      ∑ q ∈ S_u,
        ((repLocal hc ϖ hU S hS R' L (Fin.append ![Quotient.out q - Quotient.out u] (a - x)) : ℂ) *
          (repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out u] x) : ℂ)) * ψ (Quotient.out q) =
      ((repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out u] x) : ℂ) * ψ (Quotient.out u)) *
        (∑ q' ∈ S_u,
          (repLocal hc ϖ hU S hS R' L (Fin.append ![Quotient.out q'] (a - x)) : ℂ) * ψ (Quotient.out q')) := by
    rw [← finsum_eq_sum_of_support_subset (s := S_u) _ (fun q hq => by
      by_contra hnot
      exact hq (by dsimp only; rw [← Complex.ofReal_mul, hq_van q hnot u x]; simp))]
    rw [← finsum_comp_equiv (Equiv.addRight u)]
    have hsh (q' : L.carrier ⧸ mmSub L.carrier) :
        ((repLocal hc ϖ hU S hS R' L (Fin.append ![Quotient.out (q' + u) - Quotient.out u] (a - x)) : ℂ) *
            (repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out u] x) : ℂ)) * ψ (Quotient.out (q' + u)) =
        ((repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out u] x) : ℂ) * ψ (Quotient.out u)) *
          ((repLocal hc ϖ hU S hS R' L (Fin.append ![Quotient.out q'] (a - x)) : ℂ) * ψ (Quotient.out q')) := by
      have hdiff : Quotient.out (q' + u) - Quotient.out u - Quotient.out q' ∈ maxIdeal L.carrier := by
        have hmk : QuotientAddGroup.mk (s := mmSub L.carrier) (Quotient.out u) = u := Quotient.out_eq u
        have h := quotient_out_add_sub_mem_maxIdeal q' (Quotient.out u)
        rwa [hmk] at h
      have heq : Quotient.out (q' + u) - Quotient.out u =
          Quotient.out q' + (Quotient.out (q' + u) - Quotient.out u - Quotient.out q') := by ring
      rw [heq, hR₂_mm _ _ _ hdiff, psi_quotient_out_add L.carrier hψ q' u]
      ring
    simp_rw [Equiv.coe_addRight, hsh]
    rw [finsum_eq_sum_of_support_subset (s := S_u) _ (fun q' hq' => by
      by_contra hnot
      exact hq' (by dsimp only; rw [hR₂_dvan (Quotient.out q') (a - x) (fun h => hnot ((hmemS q').mpr h))]; simp))]
    rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun u _ => hinner_u u, ← Finset.sum_mul]
  congr 1
  · exact (finsum_eq_sum_of_support_subset (s := S_u) _ (fun u hu => by
      by_contra hnot
      exact hu (by dsimp only; rw [hR₁_dvan (Quotient.out u) x (fun h => hnot ((hmemS u).mpr h))]; simp))).symm
  · exact (finsum_eq_sum_of_support_subset (s := S_u) _ (fun q' hq' => by
      by_contra hnot
      exact hq' (by dsimp only; rw [hR₂_dvan (Quotient.out q') (a - x) (fun h => hnot ((hmemS q').mpr h))]; simp))).symm

/-! ### Proposition 3.6, the example (first conjunct) -/

include hU hS in
theorem proposition_3_6_example_first (F : IRep (fourierSetting hc S) 1)
    [(fourierSetting hc S).FieldGenerated]
    (hF : (Submodule.Quotient.mk F : IFn (fourierSetting hc S) 1) =
      FourierSection3.Bdd.Paper.charIFn (fourierSetting hc S) 0 0 (fun _ => (fourierSetting hc S).zero_mem_base)
        (fun _ => (fourierSetting hc S).zero_mem_base) (fun _ => 1) (fun _ => false) 0
        (fourierSetting hc S).zero_mem_base)
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + 1)) (hR : Quotient.mk _ R = F.1) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ y : Fin 1 → L.carrier,
      locC hc ϖ hU S hS R L ψ y = {x : Fin 1 → L.carrier | x 0 ∈ maxIdeal L.carrier}.indicator 1 y := by
  let Sf := fourierSetting hc S
  let D := FourierSection3.Bdd.Paper.charData (n := 1) Sf 0 0 (fun _ => Sf.zero_mem_base)
    (fun _ => Sf.zero_mem_base) (fun _ => 1) (fun _ => false)
  let R_M := polyDiscRep hc ϖ hU S hS (1 + 1) 0
  have hmk_M : (Quotient.mk _ R_M : Sf.Fun (1 + 1)) = charNGNm Sf 1 D 0 Sf.zero_mem_base := by
    refine Setting.Fun.ext fun p => ?_
    obtain ⟨d, x, rfl⟩ := exists_append p
    change R_M.value hc (ModelValueGroup M) (Fin.append d x) =
      Setting.Fun.value Sf (charNGNm Sf 1 D 0 Sf.zero_mem_base) (Fin.append d x)
    rw [polyDiscRep_value hc ϖ hU S hS (1 + 1) 0 (Fin.append d x), charN_valueGNm]
    have hiff : (∀ i : Fin (1 + 1), (ptVal ϖ hU ^ (0 : ℤ)).val < vfValue (Fin.append d x i)) ↔
        charCondGNm D 0 d x := by
      simp only [zpow_zero, charCondGNm, D, FourierSection3.Bdd.Paper.charData, Pi.zero_apply,
        zero_mul, Finset.sum_const_zero, sub_zero, Fin.forall_fin_one]
      have hrad : inD false (x 0) (FourierSection3.Bdd.Paper.radiusPt (1 : Sf.Gam).val) ↔
          (1 : Gamma M).val < vfValue (x 0) := by
        show Valued.v (x 0) < Valued.v (FourierSection3.Bdd.Paper.radiusPt (1 : Sf.Gam).val) ↔ _
        rw [← vlt_iff, FourierSection3.Bdd.Paper.radiusPt_spec]
        rfl
      rw [hrad]
      constructor
      · intro h
        exact ⟨by have h0 := h (Fin.castAdd 1 0); rw [Fin.append_left] at h0; exact h0,
          by have h1 := h (Fin.natAdd 1 0); rw [Fin.append_right] at h1; exact h1⟩
      · rintro ⟨hd, hx⟩ i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Subsingleton.elim j 0, Fin.append_left]; exact hd
        · rw [Subsingleton.elim j 0, Fin.append_right]; exact hx
    simp only [hiff]
  let F_M : IRep Sf 1 := ⟨charNGNm Sf 1 D 0 Sf.zero_mem_base, firstInv_charNGNm D 0 Sf.zero_mem_base⟩
  have hIFn_eq : (Submodule.Quotient.mk F : IFn Sf 1) = Submodule.Quotient.mk F_M := hF
  obtain ⟨N₁, hN₁⟩ := locC_congr_of_ifn_eq hc ϖ hU S hS F F_M R R_M hR hmk_M hIFn_eq
  obtain ⟨N₂, hN₂⟩ := repLocal_polyDiscRep hc ϖ hU S hS (1 + 1) 0
  refine ⟨max N₁ N₂, fun L hL ψ hψ y => ?_⟩
  rw [hN₁ L (lt_of_le_of_lt (le_max_left _ _) hL) ψ hψ y]
  unfold locC
  have hterm (q : L.carrier ⧸ mmSub L.carrier) :
      (repLocal hc ϖ hU S hS R_M L (Fin.append ![Quotient.out q] y) : ℂ) * ψ (Quotient.out q) =
        if q = 0 then {x : Fin 1 → L.carrier | x 0 ∈ maxIdeal L.carrier}.indicator 1 y else 0 := by
    rw [hN₂ L (lt_of_le_of_lt (le_max_right _ _) hL) (Fin.append ![Quotient.out q] y)]
    have hcond : (∀ i : Fin (1 + 1), (((0 : ℤ) * eL L : ℤ) : WithTop ℤ) <
          ord L.carrier (Fin.append ![Quotient.out q] y i)) ↔
        q = 0 ∧ y 0 ∈ maxIdeal L.carrier := by
      simp only [zero_mul, lt_ord_iff_add_one_le_ord, zero_add]
      change (∀ i : Fin (1 + 1), Fin.append ![Quotient.out q] y i ∈ fracIdeal L.carrier 1) ↔ _
      simp only [fracIdeal_one L.carrier]
      constructor
      · intro h
        refine ⟨(quotient_out_eq_zero_iff L.carrier q).mp ?_, ?_⟩
        · simpa only [Fin.append_left, Matrix.cons_val_zero] using h (Fin.castAdd 1 0)
        · simpa only [Fin.append_right] using h (Fin.natAdd 1 0)
      · rintro ⟨hq0, hy0⟩ i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Subsingleton.elim j 0, Fin.append_left, Matrix.cons_val_zero]
          exact (quotient_out_eq_zero_iff L.carrier q).mpr hq0
        · rw [Subsingleton.elim j 0, Fin.append_right]
          exact hy0
    by_cases hq : q = 0
    · subst hq
      by_cases hy : y 0 ∈ maxIdeal L.carrier
      · have htrue : ∀ i : Fin (1 + 1), (((0 : ℤ) * eL L : ℤ) : WithTop ℤ) <
            ord L.carrier (Fin.append ![Quotient.out (0 : L.carrier ⧸ mmSub L.carrier)] y i) :=
          hcond.mpr ⟨rfl, hy⟩
        rw [ite_eq_left_iff.mpr fun h => (h htrue).elim, ite_eq_left_iff.mpr fun h => (h rfl).elim,
          Set.indicator_of_mem (show y ∈ {x : Fin 1 → L.carrier | x 0 ∈ maxIdeal L.carrier} from hy),
          Pi.one_apply, hψ.1 _ (quotient_out_zero_mem_maxIdeal L.carrier)]
        simp
      · have hfalse : ¬ ∀ i : Fin (1 + 1), (((0 : ℤ) * eL L : ℤ) : WithTop ℤ) <
            ord L.carrier (Fin.append ![Quotient.out (0 : L.carrier ⧸ mmSub L.carrier)] y i) :=
          fun h => hy (hcond.mp h).2
        rw [ite_eq_right_iff.mpr fun h => (hfalse h).elim, ite_eq_left_iff.mpr fun h => (h rfl).elim,
          Set.indicator_of_notMem (show y ∉ {x : Fin 1 → L.carrier | x 0 ∈ maxIdeal L.carrier} from hy)]
        simp
    · have hfalse : ¬ ∀ i : Fin (1 + 1), (((0 : ℤ) * eL L : ℤ) : WithTop ℤ) <
          ord L.carrier (Fin.append ![Quotient.out q] y i) :=
        fun h => hq (hcond.mp h).1
      rw [ite_eq_right_iff.mpr fun h => (hfalse h).elim, ite_eq_right_iff.mpr fun h => (hq h).elim]
      simp
  simp_rw [hterm]
  rw [finsum_eq_single _ (0 : L.carrier ⧸ mmSub L.carrier)
    (fun q hq => ite_eq_right_iff.mpr fun h => (hq h).elim),
    ite_eq_left_iff.mpr fun h => (h rfl).elim]

end Pointed

end SpecializingHK.PaperIII.Section3.SchwartzAux
