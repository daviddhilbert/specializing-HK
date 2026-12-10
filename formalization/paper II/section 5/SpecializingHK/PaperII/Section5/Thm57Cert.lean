import SpecializingHK.PaperII.Section5.Interfaces
import SpecializingHK.PaperII.Section5.Thm54CertConstructions
import SpecializingHK.PaperII.Section4.Cor43
import SpecializingHK.PaperI.Section5.Paper

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue finiteValue)
open ACVFQE.Models.HenselianTheory (FieldInterpretation)

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section3 (ambientValuation)
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section4 (mvPolyTerm realize_mvPolyTerm)
open CertificateCodes
open private codedMap codedDefinable from SpecializingHK.PaperI.Section4.Families
open private isSorted_embedding_iff from SpecializingHK.PaperI.Section4.FormulaKit

/-!
# Certificates for Theorem 5.7

Polynomial terms give the fibres and weights of the Bernstein data and their shifts. Over a
henselian realization the class relation of Theorem 5.6 specializes by Lemma I.5.3. The
radius graph and the guarded volume certificates then give the uniform conclusion by
Lemma I.4.6.
-/

namespace BernsteinCertificate

open MvPolynomial

/-- The generic polynomial with a separate parameter for each monomial in the specified list. -/
def generic {p n : ℕ} (ν : Fin p → Fin n →₀ ℕ) : MvPolynomial (Fin p ⊕ Fin n) ℤ :=
  ∑ i, X (Sum.inl i) * rename Sum.inr (monomial (ν i) 1)

theorem specPoly_generic {p n : ℕ} {K : Type} [CommRing K]
    (ν : Fin p → Fin n →₀ ℕ) (b : Fin p → K) :
    specPoly (generic ν) b = ∑ i, monomial (ν i) (b i) := by
  unfold specPoly generic
  simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, aeval_rename]
  apply Finset.sum_congr rfl
  intro i _
  rw [aeval_def, eval₂_monomial]
  simp [monomial_eq]

theorem coeff_specPoly_generic {p n : ℕ} {K : Type} [CommRing K]
    (ν : Fin p → Fin n →₀ ℕ) (hν : Function.Injective ν) (b : Fin p → K) (i : Fin p) :
    (specPoly (generic ν) b).coeff (ν i) = b i := by
  classical
  rw [specPoly_generic, coeff_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [coeff_monomial, ite_eq_right (fun h => hji (hν h))]
  · simp

/-- The list of degrees at most `d` can be used uniformly over every coefficient ring. -/
theorem exists_degree_list (n d : ℕ) :
    ∃ (p : ℕ) (ν : Fin p → Fin n →₀ ℕ), Function.Injective ν ∧
      ∀ {K : Type} [CommRing K] (G : MvPolynomial (Fin n) K),
        G.totalDegree ≤ d → ∃ b : Fin p → K, specPoly (generic ν) b = G := by
  classical
  let I := {s : Fin n →₀ ℕ // s.sum (fun _ e => e) ≤ d}
  have hbound (i : I) (j : Fin n) : i.val j < d + 1 := by
    apply Nat.lt_succ_of_le
    refine le_trans ?_ i.property
    by_cases hj : j ∈ i.val.support
    · exact Finset.single_le_sum (fun x _ => Nat.zero_le (i.val x)) hj
    · simp [Finsupp.notMem_support_iff.mp hj]
  let f (i : I) (j : Fin n) : Fin (d + 1) := ⟨i.val j, hbound i j⟩
  have : Finite I := Finite.of_injective f (fun i j h => Subtype.ext
    (Finsupp.ext fun k => congrArg Fin.val (congrFun h k)))
  let _ := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let ν (i : Fin (Fintype.card I)) := (e.symm i).val
  refine ⟨_, ν, Subtype.val_injective.comp e.symm.injective, ?_⟩
  intro K _ G hG
  refine ⟨fun i => G.coeff (ν i), ?_⟩
  rw [specPoly_generic]
  ext s
  rw [coeff_sum]
  by_cases hs : s ∈ G.support
  · let i := e ⟨s, (le_totalDegree hs).trans hG⟩
    have hi : ν i = s := congrArg Subtype.val (e.symm_apply_apply _)
    rw [Finset.sum_eq_single i, hi]
    · simp
    · intro j _ hj
      have hne : ν j ≠ s := fun h => hj (e.symm.injective (Subtype.ext (h.trans hi.symm)))
      simp [coeff_monomial, hne]
    · simp
  · rw [notMem_support_iff.mp hs]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_monomial]
    split
    · exact (congrArg G.coeff ‹ν i = s›).trans (notMem_support_iff.mp hs)
    · rfl

theorem eval_specPoly_as_aeval {p n : ℕ} {K : Type} [CommRing K]
    (G : MvPolynomial (Fin p ⊕ Fin n) ℤ) (b : Fin p → K) (y : Fin n → K) :
    eval y (specPoly G b) = aeval (Sum.elim b y) G := by
  let F : MvPolynomial (Fin p ⊕ Fin n) ℤ →+* K :=
    (eval y).comp (aeval (Sum.elim (fun i => C (b i)) X)).toRingHom
  have he : F = (aeval (Sum.elim b y)).toRingHom := by
    apply ringHom_ext
    · intro z
      simp [F, map_intCast]
    · intro i
      cases i <;> simp [F]
  exact DFunLike.congr_fun he G

private def valLE {α : Type} (x y : LRVpt.Term α) : LRVpt.Formula α :=
  PtTerm.le (PtTerm.rv x) (PtTerm.rv y)

private def valLT {α : Type} (x y : LRVpt.Term α) : LRVpt.Formula α := ∼(valLE y x)

private def oneT {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfOne) Fin.elim0

private def mulT {α : Type} (x y : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfMul) ![x, y]

section FieldSemantics

variable {K Γ M α : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure M]
  {v : Valuation K Γ} (F : FieldInterpretation (M := M) v) (pt : M) (s : α → M)

private theorem term_one :
    (oneT : LRVpt.Term α).realize (M := Pointed M pt) s = F.pack 1 := by
  change Structure.funMap (L := LRV) (M := M) Fn.vfOne _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfOne)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))).trans F.one.symm

private theorem term_mul {x y : LRVpt.Term α} {a b : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a)
    (hy : y.realize (M := Pointed M pt) s = F.pack b) :
    (mulT x y).realize (M := Pointed M pt) s = F.pack (a * b) := by
  exact (Term.realize_functions_apply₂ (M := Pointed M pt) (f := Sum.inl Fn.vfMul)
    (t₁ := x) (t₂ := y) (v := s)).trans
    ((congrArg₂ iVFMul hx hy).trans (F.mul a b).symm)

private theorem term_sub {x y : LRVpt.Term α} {a b : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a)
    (hy : y.realize (M := Pointed M pt) s = F.pack b) :
    (PtTerm.vfSub x y).realize (M := Pointed M pt) s = F.pack (a - b) := by
  have hn := Term.realize_functions_apply₁ (M := Pointed M pt) (f := Sum.inl Fn.vfNeg)
    (t := y) (v := s)
  have ha := Term.realize_functions_apply₂ (M := Pointed M pt) (f := Sum.inl Fn.vfAdd)
    (t₁ := x) (t₂ := Term.func (Sum.inl Fn.vfNeg) ![y]) (v := s)
  change (PtTerm.vfSub x y).realize (M := Pointed M pt) s = F.pack (a - b)
  exact ha.trans ((congrArg₂ iVFAdd hx (hn.trans ((congrArg iVFNeg hy).trans
    (F.neg b).symm))).trans (by rw [sub_eq_add_neg, F.add]))

private theorem term_rv {x : LRVpt.Term α} {a : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a) :
    (PtTerm.rv x).realize (M := Pointed M pt) s = iRv (F.pack a) := by
  change (Term.func (Sum.inl Fn.rvMap) ![x]).realize (M := Pointed M pt) s = _
  exact (Term.realize_functions_apply₁ (M := Pointed M pt) (f := Sum.inl Fn.rvMap)
    (t := x) (v := s)).trans (congrArg iRv hx)

private theorem holds_valLE {x y : LRVpt.Term α} {a b : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a)
    (hy : y.realize (M := Pointed M pt) s = F.pack b) :
    Holds pt (valLE x y) s ↔ v b ≤ v a := by
  change (PtTerm.le _ _).Realize (M := Pointed M pt) s ↔ _
  rw [show (PtTerm.le (PtTerm.rv x) (PtTerm.rv y)).Realize (M := Pointed M pt) s ↔
    iLe ((PtTerm.rv x).realize (M := Pointed M pt) s)
      ((PtTerm.rv y).realize (M := Pointed M pt) s) from
        Formula.realize_rel₂ (L := LRVpt) (R := Sum.inl Rel.rvLe)]
  rw [term_rv F pt s hx, term_rv F pt s hy]
  exact F.compare b a

private theorem holds_valLT {x y : LRVpt.Term α} {a b : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a)
    (hy : y.realize (M := Pointed M pt) s = F.pack b) :
    Holds pt (valLT x y) s ↔ v b < v a := by
  change (show LRVpt.Formula α from ∼ (valLE y x)).Realize (M := Pointed M pt) s ↔ _
  rw [Formula.realize_not]
  change (¬ Holds pt (valLE y x) s) ↔ _
  rw [holds_valLE F pt s hy hx, not_le]

private theorem holds_ne_zero {x : LRVpt.Term α} {a : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a) :
    Holds pt (∼ (x.equal (Term.func (Sum.inl Fn.vfZero) Fin.elim0))) s ↔ a ≠ 0 := by
  change (show LRVpt.Formula α from ∼ (x.equal _)).Realize (M := Pointed M pt) s ↔ _
  rw [Formula.realize_not, Formula.realize_equal, hx]
  have hzero : (Term.func (Sum.inl Fn.vfZero) (Fin.elim0 : Fin 0 → LRVpt.Term α)).realize
      (M := Pointed M pt) s = F.pack 0 := by
    change Structure.funMap (L := LRV) (M := M) Fn.vfZero _ = _
    exact (congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfZero)
      (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))).trans F.zero.symm
  rw [hzero]
  exact not_congr F.injective.eq_iff

end FieldSemantics

private theorem qf_iInf {α β : Type} [Finite β] (f : β → LRVpt.Formula α)
    (hf : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  classical
  have h (l : List β) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons a l ih => exact (hf a).inf ih
  exact h _

private theorem polyT_realize {p n : ℕ} {K Γ M α : Type} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [LRV.Structure M] {v : Valuation K Γ}
    (F : FieldInterpretation (M := M) v) (pt : M) (s : α → M)
    (G : MvPolynomial (Fin p ⊕ Fin n) ℤ) (u : Fin p → LRVpt.Term α)
    (w : Fin n → LRVpt.Term α) (b : Fin p → K) (y : Fin n → K)
    (hb : ∀ i, (u i).realize (M := Pointed M pt) s = F.pack (b i))
    (hy : ∀ i, (w i).realize (M := Pointed M pt) s = F.pack (y i)) :
    (mvPolyTerm (rename finSumFinEquiv G) (Fin.addCases u w)).realize (M := Pointed M pt) s =
      F.pack (eval y (specPoly G b)) := by
  rw [realize_mvPolyTerm F pt s _ _ (Fin.append b y), aeval_rename, eval_specPoly_as_aeval]
  · congr 3
    funext i
    cases i with
    | inl i => exact Fin.append_left b y i
    | inr i => exact Fin.append_right b y i
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.addCases_left, Fin.append_left] using hb j
    · simpa only [Fin.addCases_right, Fin.append_right] using hy j

private def zeroT {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfZero) Fin.elim0

private def neZero {α : Type} (t : LRVpt.Term α) : LRVpt.Formula α := ∼ (t.equal zeroT)

private def nonzeroCoeffs (p q : ℕ) : LRVpt.Formula (Fin p ⊕ Fin q) :=
  ∼ (Formula.iInf fun i : Fin p => (Term.var (Sum.inl i)).equal zeroT)

private theorem nonzeroCoeffs_qf (p q : ℕ) : (nonzeroCoeffs p q).IsQF :=
  (qf_iInf _ (fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF)).not

private theorem holds_nonzeroCoeffs {p q : ℕ} {K Γ M : Type}
    [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure M] {v : Valuation K Γ}
    (F : FieldInterpretation (M := M) v) (pt : M) (s : Fin p ⊕ Fin q → M) (b : Fin p → K)
    (hb : ∀ i, s (Sum.inl i) = F.pack (b i)) :
    Holds pt (nonzeroCoeffs p q) s ↔ ∃ i, b i ≠ 0 := by
  classical
  change (nonzeroCoeffs p q).Realize (M := Pointed M pt) s ↔ _
  unfold nonzeroCoeffs
  rw [Formula.realize_not, Formula.realize_iInf, not_forall]
  exact exists_congr fun i => holds_ne_zero F pt s (x := Term.var (Sum.inl i)) (hb i)

private theorem ambient_valLE {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x y : VF M) : ambientValuation y ≤ ambientValuation x ↔ vfValue x ≤ vfValue y :=
  (Values.presentation_compatible y x).symm.trans (Values.vf_pred_iff_gamma_le y x)

private theorem local_ordLE (L : PointedLocalField) (x y : L.carrier) :
    vL L.carrier y ≤ vL L.carrier x ↔ ord L.carrier x ≤ ord L.carrier y := by
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · simp [hy]
    · simp [ord_of_ne_zero hy, (vL L.carrier).ne_zero_iff.mpr hy]
  by_cases hy : y = 0
  · simp [hy]
  rw [ord_of_ne_zero hx, ord_of_ne_zero hy, WithTop.coe_le_coe]
  exact vL_le_iff hy hx

private theorem local_ordLT (L : PointedLocalField) (x y : L.carrier) :
    vL L.carrier y < vL L.carrier x ↔ ord L.carrier x < ord L.carrier y := by
  simpa only [not_le] using (local_ordLE L y x).not

private theorem ambient_bern_bound {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (r y : VF M) (hr : r ≠ 0) :
    ambientValuation (r * y) ≤ 1 ↔ ((finiteValue r hr)⁻¹).val ≤ vfValue y := by
  have h := ambient_valLE r⁻¹ y
  rw [map_inv₀] at h
  have he : vfValue r⁻¹ = ((finiteValue r hr)⁻¹).val := by
    change Values.vfValueHom r⁻¹ = _
    rw [map_inv₀, Values.gamma_val_inv]
    rfl
  rw [he] at h
  rw [← h, map_mul]
  exact (by simpa only [mul_one] using
    (le_inv_mul_iff₀ (a := ambientValuation y) (b := 1)
      (pos_iff_ne_zero.mpr ((ambientValuation (M := M)).ne_zero_iff.mpr hr))).symm :
        ambientValuation r * ambientValuation y ≤ 1 ↔ _)

private theorem local_bern_bound (L : PointedLocalField) (r y : L.carrier) (hr : r ≠ 0) :
    vL L.carrier (r * y) ≤ 1 ↔ ((-ordZ L.carrier r : ℤ) : WithTop ℤ) ≤ ord L.carrier y := by
  by_cases hy : y = 0
  · simp [hy]
  rw [vL_le_one_iff (mul_ne_zero hr hy), ordZ_mul hr hy, ord_of_ne_zero hy, WithTop.coe_le_coe]
  omega


variable {p q k : ℕ}

/-- The product with `𝔪^j` has the same specialized volume as the original code. -/
theorem volL_mPow_prod (A : VFCode p q k) (hA : A.IsQF) (j : ℕ)
    (L : PointedLocalField) (b : Fin p → L.carrier) (m : Fin q → L.RV) :
    ((mPowCode p q j).prod A).volL L b m = A.volL L b m := by
  rw [volL_prod _ _ (mPowCode_qf j) hA, mPowCode_vol, one_mul]

/-- The four shifted volumes in the order used in the proof of Theorem 5.7. -/
def ShiftBalance (A B : Fin 2 → VFCode p q k) : LocalProperty p q := fun L b m =>
  (A 0).volL L b m < ⊤ ∧ (B 0).volL L b m < ⊤ ∧
  (A 1).volL L b m < ⊤ ∧ (B 1).volL L b m < ⊤ ∧
  (A 0).volL L b m + (B 1).volL L b m = (B 0).volL L b m + (A 1).volL L b m

/-- Apply Lemma I.5.3 to the two coproducts in the signed equality of (5.1). -/
theorem certified_shift_balance (R : HenRealization) (s : Fin p ⊕ Fin q → R.base)
    (hs : IsSorted s) (A B : Fin 2 → VFCode p q k)
    (U V : Fin 2 → BddObj R.hc R.S k)
    (hA : ∀ i, (A i).IsQF) (hB : ∀ i, (B i).IsQF)
    (hU : ∀ i, (A i).Realizes R (Subtype.val ∘ s) (U i).1)
    (hV : ∀ i, (B i).Realizes R (Subtype.val ∘ s) (V i).1)
    (j : ℕ)
    (heq : ∑ i : Fin 2, (![1, -1] : Fin 2 → ℤ) i •
          bddKClass R.hc R.hv R.S (bddProduct R.hc R.S (mPow R.hc R.S j) (U i)) =
        ∑ i : Fin 2, (![1, -1] : Fin 2 → ℤ) i •
          bddKClass R.hc R.hv R.S (bddProduct R.hc R.S (mPow R.hc R.S j) (V i))) :
    CertifiedAt (ShiftBalance A B) R.basePt s := by
  let M := mPowCode p q j
  let Z := mPow R.hc R.S j
  let AL i := M.prod (A i)
  let BL i := M.prod (B i)
  let UL i := bddProduct R.hc R.S Z (U i)
  let VL i := bddProduct R.hc R.S Z (V i)
  have hAL i : (AL i).IsQF := VFCode.prod_isQF (mPowCode_qf j) (hA i)
  have hBL i : (BL i).IsQF := VFCode.prod_isQF (mPowCode_qf j) (hB i)
  have hUL i : (AL i).Realizes R (Subtype.val ∘ s) (UL i).1 :=
    prod_realizes R (mPowCode_realizes R _ j) (hU i)
  have hVL i : (BL i).Realizes R (Subtype.val ∘ s) (VL i).1 :=
    prod_realizes R (mPowCode_realizes R _ j) (hV i)
  have addClass (X Y : BddObj R.hc R.S (j + k)) :
      bddKClass R.hc R.hv R.S (bddCoprod R.hc R.S X Y) =
        bddKClass R.hc R.hv R.S X + bddKClass R.hc R.hv R.S Y := by
    change Algebra.GrothendieckAddGroup.of (bddPlusClass R.hc R.hv R.S
      (bddCoprod R.hc R.S X Y)) = _
    rw [bddPlusClass_coprod, map_add]
    rfl
  let X := bddCoprod R.hc R.S (UL 0) (VL 1)
  let Y := bddCoprod R.hc R.S (VL 0) (UL 1)
  have hXY : bddKClass R.hc R.hv R.S X = bddKClass R.hc R.hv R.S Y := by
    dsimp only [X, Y]
    rw [addClass, addClass]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_zsmul, neg_zsmul, ← sub_eq_add_neg] at heq
    exact (sub_eq_sub_iff_add_eq_add).mp heq
  obtain ⟨θ, hθ, hholds⟩ := lemma_5_3 R (coprodCode (AL 0) (BL 1)) (coprodCode (BL 0) (AL 1))
    (coprodCode_qf (hAL 0) (hBL 1)) (coprodCode_qf (hBL 0) (hAL 1)) s hs X Y
    (coprodCode_realizes R (hUL 0) (hVL 1)) (coprodCode_realizes R (hVL 0) (hUL 1)) hXY
  refine ⟨θ, ?_, hholds⟩
  intro L b m hL
  have hh := hθ L b m hL
  simp only [coprodCode_vol, AL, BL, M, volL_mPow_prod _ (hA _), volL_mPow_prod _ (hB _)] at hh
  have hh' := hh.1 ▸ hh.2
  exact ⟨(ENNReal.add_lt_top.mp hh.2).1, (ENNReal.add_lt_top.mp hh').1,
    (ENNReal.add_lt_top.mp hh').2, (ENNReal.add_lt_top.mp hh.2).2, hh.1⟩

private theorem ext_eq_of_mem {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    {n : ℕ} (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ S.base) :
    ext hc S a = S := by
  have h : (ext hc S a).base = S.base := le_antisymm
    (fun x hx => S.isBase.dclClosed
      (definableClosure_mono (Set.union_subset Set.Subset.rfl (Set.range_subset_iff.mpr ha)) hx))
    (le_ext hc S a)
  cases S
  unfold ext PaperBase.extend at *
  congr

/-- At a pair of base elements the extension by the shift and its translation is trivial. -/
theorem cond51_at_base (R : HenRealization) (E : Fin 2 → ExpDatum R.hc R.S k)
    (c t : VF R.M) (hc : c.val ∈ R.S.base) (ht : t.val ∈ R.S.base) (j : ℕ)
    (h : Cond51 R.hc R.hv (le_refl R.S.base) E ![1, -1] c t j) :
    Cond51Over R.hc R.hv R.S (le_refl R.S.base) E ![1, -1] c t j := by
  have he : ext R.hc R.S ![c, t] = R.S :=
    ext_eq_of_mem R.hc R.S _ (fun i => by fin_cases i <;> assumption)
  unfold Cond51 at h
  have transport (T : PaperBase R.M) (hST : R.S.base ≤ T.base) (heq : T = R.S)
      (hT : Cond51Over R.hc R.hv T hST E ![1, -1] c t j) :
      Cond51Over R.hc R.hv R.S (le_refl R.S.base) E ![1, -1] c t j := by
    subst T
    exact hT
  exact transport _ _ he h

/-- The coordinates used in a specialization of the Bernstein code. -/
structure DatumCoordinates (p q l n : ℕ) where
  coeff : Fin l → Fin p
  center : Fin n → Fin p
  radius : Fin p

private abbrev DatumVars (p q n : ℕ) := (Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin 0)

private def datumParam {p q n : ℕ} (i : Fin p) : LRVpt.Term (DatumVars p q n) :=
  Term.var (Sum.inl (Sum.inl i))

private def datumPoint {p q n : ℕ} (i : Fin n) : LRVpt.Term (DatumVars p q n) :=
  Term.var (Sum.inr (Sum.inl i))

private def polynomialT {p q l n : ℕ} (G : MvPolynomial (Fin l ⊕ Fin n) ℤ)
    (I : DatumCoordinates p q l n) : LRVpt.Term (DatumVars p q n) :=
  mvPolyTerm (rename finSumFinEquiv G) (Fin.addCases (datumParam ∘ I.coeff) datumPoint)

private def dotPoly (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℤ :=
  ∑ i, X (Sum.inl i) * X (Sum.inr i)

private def phaseT {p q l n : ℕ} (I : DatumCoordinates p q l n) : LRVpt.Term (DatumVars p q n) :=
  mvPolyTerm (rename finSumFinEquiv (dotPoly n)) (Fin.addCases (datumParam ∘ I.center) datumPoint)

private def shiftCondition {p q l n : ℕ} (I : DatumCoordinates p q l n)
    (c : LRVpt.Term (DatumVars p q n)) : LRVpt.Formula (DatumVars p q n) :=
  valLT oneT (PtTerm.vfSub (phaseT I) c)

private def bernsteinDom {p q l n : ℕ} (G : MvPolynomial (Fin l ⊕ Fin n) ℤ)
    (I : DatumCoordinates p q l n) : LRVpt.Formula (DatumVars p q n) :=
  neZero (polynomialT G I) ⊓ Formula.iInf (fun i : Fin n =>
    valLE oneT (mulT (datumParam I.radius) (datumPoint i)))

private def bernsteinForm {p q l n : ℕ} (G : MvPolynomial (Fin l ⊕ Fin n) ℤ)
    (I : DatumCoordinates p q l n) : FormCode (DatumVars p q n) :=
  ⟨1, fun _ => ⟨1, Nat.one_pos,
    (Term.var (Sum.inr 0)).equal (PtTerm.rv ((polynomialT G I).relabel Sum.inl))⟩⟩

/-- Quantifier-free VF code of the weighted Bernstein domain, with an optional shift condition. -/
def bernsteinCode {p q l n : ℕ} (G : MvPolynomial (Fin l ⊕ Fin n) ℤ)
    (I : DatumCoordinates p q l n) (c : Option (LRVpt.Term (DatumVars p q n))) : VFCode p q n :=
  ⟨0, bernsteinDom G I ⊓ c.elim ⊤ (shiftCondition I), bernsteinForm G I⟩

theorem bernsteinCode_qf {p q l n : ℕ} (G : MvPolynomial (Fin l ⊕ Fin n) ℤ)
    (I : DatumCoordinates p q l n) (c : Option (LRVpt.Term (DatumVars p q n))) :
    (bernsteinCode G I c).IsQF := by
  have hDom : (bernsteinDom G I).IsQF :=
    ((BoundedFormula.IsAtomic.equal _ _).isQF.not).inf
      (qf_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF)
  refine ⟨hDom.inf ?_, fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF⟩
  cases c
  · exact BoundedFormula.IsQF.top
  · exact (BoundedFormula.IsAtomic.rel _ _).isQF.not

section InterpretedDatum

variable {K Γ M : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure M]
  {v : Valuation K Γ} {l n : ℕ} (F : FieldInterpretation (M := M) v)
  (pt : M) (s : DatumVars p q n → M) (I : DatumCoordinates p q l n)
  (b : Fin p → K) (y : Fin n → K)
  (hb : ∀ i, s (Sum.inl (Sum.inl i)) = F.pack (b i))
  (hy : ∀ i, s (Sum.inr (Sum.inl i)) = F.pack (y i))

include F hb hy

private theorem polynomialT_realize (G : MvPolynomial (Fin l ⊕ Fin n) ℤ) :
    (polynomialT G I).realize (M := Pointed M pt) s = F.pack (eval y (specPoly G (b ∘ I.coeff))) :=
  polyT_realize F pt s G _ _ _ _ (fun i => hb (I.coeff i)) hy

private theorem phaseT_realize :
    (phaseT I).realize (M := Pointed M pt) s = F.pack (∑ i, b (I.center i) * y i) := by
  rw [phaseT, polyT_realize F pt s _ (datumParam ∘ I.center) datumPoint (b ∘ I.center) y (fun i => hb (I.center i)) hy,
    eval_specPoly_as_aeval]
  simp [dotPoly]

private theorem holds_bernsteinDom (G : MvPolynomial (Fin l ⊕ Fin n) ℤ) :
    Holds pt (bernsteinDom G I) s ↔
      eval y (specPoly G (b ∘ I.coeff)) ≠ 0 ∧ ∀ i, v (b I.radius * y i) ≤ 1 := by
  change (bernsteinDom G I).Realize (M := Pointed M pt) s ↔ _
  simp only [bernsteinDom, Formula.realize_inf, Formula.realize_iInf]
  exact and_congr (holds_ne_zero F pt s (polynomialT_realize F pt s I b y hb hy G))
    (forall_congr' fun i => (holds_valLE F pt s (term_one F pt s)
      (term_mul F pt s (x := datumParam I.radius) (y := datumPoint i) (hb I.radius) (hy i))).trans
        (by rw [map_one]))

private theorem holds_shiftCondition (c : LRVpt.Term (DatumVars p q n)) (z : K)
    (hz : c.realize (M := Pointed M pt) s = F.pack z) :
    Holds pt (shiftCondition I c) s ↔ v ((∑ i, b (I.center i) * y i) - z) < 1 :=
  (holds_valLT F pt s (term_one F pt s) (term_sub F pt s (phaseT_realize F pt s I b y hb hy) hz)).trans
    (by rw [map_one])

private theorem holds_bernsteinForm (G : MvPolynomial (Fin l ⊕ Fin n) ℤ)
    (t : M) (j : Fin (bernsteinForm G I).r) :
    Holds pt ((bernsteinForm G I).pres j).graph (Sum.elim s (fun _ => t)) ↔
      t = iRv (F.pack (eval y (specPoly G (b ∘ I.coeff)))) := by
  change ((Term.var (Sum.inr 0)).equal (PtTerm.rv ((polynomialT G I).relabel Sum.inl))).Realize
    (M := Pointed M pt) (Sum.elim s (fun _ => t)) ↔ _
  rw [Formula.realize_equal, Term.realize_var]
  change t = (PtTerm.rv ((polynomialT G I).relabel Sum.inl)).realize
    (M := Pointed M pt) (Sum.elim s (fun _ : Fin 1 => t)) ↔ _
  exact congrArg (fun z : M => t = z) (term_rv F pt _
    (by rw [Term.realize_relabel]; exact polynomialT_realize F pt s I b y hb hy G)) |>.to_iff

end InterpretedDatum


private theorem local_form {l n : ℕ} (G : MvPolynomial (Fin l ⊕ Fin n) ℤ)
    (I : DatumCoordinates p q l n) (L : PointedLocalField) (b : Fin p → L.carrier)
    (m : Fin q → L.RV) (y : Fin n → L.carrier)
    (h : eval y (specPoly G (b ∘ I.coeff)) ≠ 0) :
    (bernsteinForm G I).valueL L (Sum.elim (L.assign b m) (L.assign y Fin.elim0)) =
      ((ordZ L.carrier (eval y (specPoly G (b ∘ I.coeff))) : ℚ) : WithTop ℚ) := by
  let a := Sum.elim (L.assign b m) (L.assign y Fin.elim0)
  let x := eval y (specPoly G (b ∘ I.coeff))
  obtain ⟨t, ht⟩ : ∃ u : RVLUnit L.carrier, rvL L.carrier x = some u :=
    ⟨_, RVCalc.rv_of_ne h⟩
  let P := (bernsteinForm G I).pres (0 : Fin 1)
  have hg (u : RVLUnit L.carrier) : P.HoldsL L a u ↔ u = t := by
    rw [PresCode.HoldsL, holds_bernsteinForm
      (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)) L.pt a I b y
      (fun _ => rfl) (fun _ => rfl) G (L.rvPt u) (0 : Fin 1)]
    change (Sum.inr (some u) : L.K) = iRv (Sum.inl x) ↔ _
    rw [ACVFQE.Models.ConcreteValued.rvMap_eq]
    change (Sum.inr (some u) : L.K) = Sum.inr (rvL L.carrier x) ↔ _
    rw [ht, Sum.inr.injEq, Option.some.injEq]
  have hu : ∃! u, P.HoldsL L a u := ⟨t, (hg t).mpr rfl, fun u hu => (hg u).mp hu⟩
  change (∑ j : Fin 1, ((bernsteinForm G I).pres j).valueL L a) = _
  rw [Fin.sum_univ_one]
  change P.valueL L a = _
  rw [PresCode.valueL, dite_eq_left hu, (hg _).mp hu.choose_spec.1, vrvZ_rv h ht]
  simp [P, bernsteinForm]

private theorem local_fibre {l n : ℕ} (G : MvPolynomial (Fin l ⊕ Fin n) ℤ)
    (I : DatumCoordinates p q l n) (L : PointedLocalField) (b : Fin p → L.carrier)
    (m : Fin q → L.RV) (c : Option (LRVpt.Term (DatumVars p q n)))
    (z : L.carrier) (hz : ∀ t ∈ c, ∀ y : Fin n → L.carrier,
      t.realize (M := Pointed L.K L.pt) (Sum.elim (L.assign b m) (L.assign y Fin.elim0)) =
        (Sum.inl z : L.K))
    (hr : b I.radius ≠ 0) :
    (bernsteinCode G I c).fibreL L b m Fin.elim0 =
      {y | y ∈ bernY L.carrier (specPoly G (b ∘ I.coeff)) (ordZ L.carrier (b I.radius)) ∧
        (∀ _ ∈ c, dot L.carrier (b ∘ I.center) y - z ∈ maxIdeal L.carrier)} := by
  let F := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
  ext y
  let a := Sum.elim (L.assign b m) (L.assign y Fin.elim0)
  change (bernsteinCode G I c).dom.Realize (M := Pointed L.K L.pt) a ↔ _
  simp only [bernsteinCode, Formula.realize_inf, Set.mem_ofPred_eq]
  change (Holds L.pt (bernsteinDom G I) a ∧ Holds L.pt (c.elim ⊤ (shiftCondition I)) a) ↔ _
  rw [holds_bernsteinDom F L.pt a I b y (fun _ => rfl) (fun _ => rfl)]
  refine and_congr (and_congr_right fun _ => forall_congr' fun i => local_bern_bound L _ _ hr) ?_
  cases c with
  | none => simp [Holds]
  | some c =>
    change Holds L.pt (shiftCondition I c) a ↔ _
    rw [holds_shiftCondition F L.pt a I b y (fun _ => rfl) (fun _ => rfl) c z
      (hz c (by simp) y)]
    simp [maxIdeal, dot]

/-- Specialization of a Bernstein domain code gives the stated weighted integral. -/
theorem volL_bernsteinCode {l n : ℕ} (G : MvPolynomial (Fin l ⊕ Fin n) ℤ)
    (I : DatumCoordinates p q l n) (L : PointedLocalField) (b : Fin p → L.carrier)
    (m : Fin q → L.RV) (hr : b I.radius ≠ 0) (c : Option (LRVpt.Term (DatumVars p q n)))
    (z : L.carrier) (hz : ∀ t ∈ c, ∀ y : Fin n → L.carrier,
      t.realize (M := Pointed L.K L.pt) (Sum.elim (L.assign b m) (L.assign y Fin.elim0)) =
        (Sum.inl z : L.K)) :
    (bernsteinCode G I c).volL L b m =
      c.elim (bernVol L.carrier (specPoly G (b ∘ I.coeff)) (ordZ L.carrier (b I.radius)))
        (fun _ => bernShiftVol L.carrier (specPoly G (b ∘ I.coeff))
          (b ∘ I.center) (ordZ L.carrier (b I.radius)) z) := by
  let D := bernsteinCode G I c
  have h := local_fibre G I L b m c z hz hr
  change (∑' t : Fin 0 → L.RV, ∫⁻ y in D.fibreL L b m t,
    qpowQ L.carrier (D.formL L b m y t) ∂(haarPi L.carrier n)) = _
  rw [tsum_eq_single (Fin.elim0 : Fin 0 → L.RV) (fun t ht => (ht (Subsingleton.elim _ _)).elim)]
  calc
    _ = ∫⁻ y in D.fibreL L b m Fin.elim0,
        qpow L.carrier (ord L.carrier (eval y (specPoly G (b ∘ I.coeff)))) ∂(haarPi L.carrier n) := by
      apply setLIntegral_congr_fun
      · exact borel L D.dom (bernsteinCode_qf G I c).1 b m Fin.elim0
      · intro y hy
        have hne : eval y (specPoly G (b ∘ I.coeff)) ≠ 0 := by
          rw [h] at hy
          exact hy.1.1
        dsimp only
        rw [show D.formL L b m y Fin.elim0 = _ from local_form G I L b m y hne,
          ord_of_ne_zero hne, qpowQ_coe_int]
    _ = _ := by
      rw [h]
      cases c <;> simp [bernVol, bernShiftVol]

private theorem value_mem_base (R : HenRealization) (u : VF R.M) (hu : u ≠ 0)
    (hm : u.val ∈ R.S.base) : finiteValue u hu ∈ R.S.valueSubgroup := by
  let t := DiamondIntegral.Section2.rv R.M u
  refine ⟨⟨t, fun h => hu ((CanonicalRV.encodedRv_zero_iff u).mp (congrArg Subtype.val h))⟩, ?_, rfl⟩
  exact R.S.base.fun_mem Fn.rvMap ![u.val] (fun i => by fin_cases i; exact hm)

private theorem specPoly_coeffsIn (R : HenRealization) {l n : ℕ}
    (G : MvPolynomial (Fin l ⊕ Fin n) ℤ) (b : Fin l → VF R.M)
    (hb : ∀ i, (b i).val ∈ R.S.base) : CoeffsIn R.S (specPoly G b) := by
  let K := SpecializingHK.PaperI.Section3.vfSubfield R.S.base R.hens.isField
  let b₀ (i : Fin l) : K := ⟨b i, hb i⟩
  let F : MvPolynomial (Fin l ⊕ Fin n) ℤ →+* MvPolynomial (Fin n) K :=
    (aeval (Sum.elim (fun i => C (b₀ i)) X)).toRingHom
  let H : MvPolynomial (Fin l ⊕ Fin n) ℤ →+* MvPolynomial (Fin n) (VF R.M) :=
    (aeval (Sum.elim (fun i => C (b i)) X)).toRingHom
  have h : map K.subtype (specPoly G b₀) = specPoly G b := by
    have he : (map K.subtype).comp F = H := by
      apply ringHom_ext
      · intro z
        simp
      · intro i
        cases i <;> simp [F, H, b₀]
    exact DFunLike.congr_fun he G
  intro d
  rw [← h, coeff_map]
  exact ((specPoly G b₀).coeff d).property

private theorem polynomial_bounded (R : HenRealization) {l n : ℕ}
    (G : MvPolynomial (Fin l ⊕ Fin n) ℤ) (b : Fin l → VF R.M)
    (hb : ∀ i, (b i).val ∈ R.S.base)
    (r : VF R.M) (hr : r ≠ 0) (hrS : r.val ∈ R.S.base) :
    ∃ u : VF R.M, u ≠ 0 ∧ u.val ∈ R.S.base ∧
      ∀ y : Fin n → VF R.M, (∀ i, ambientValuation (r * y i) ≤ 1) →
        ambientValuation (eval y (specPoly G b)) ≤ ambientValuation u := by
  let K := SpecializingHK.PaperI.Section3.vfSubfield R.S.base R.hens.isField
  simp only [eval_specPoly_as_aeval]
  induction G using MvPolynomial.induction_on with
  | C a =>
    by_cases ha : (a : VF R.M) = 0
    · exact ⟨1, one_ne_zero, show (1 : VF R.M) ∈ K from K.one_mem, fun y _ => by simp [ha]⟩
    · exact ⟨a, ha, show (a : VF R.M) ∈ K from K.intCast_mem a, fun y _ => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨u, hu, huS, hP⟩ := hP
    obtain ⟨w, hw, hwS, hQ⟩ := hQ
    have hbound (z : VF R.M) (hz : ambientValuation u ≤ ambientValuation z)
        (hz' : ambientValuation w ≤ ambientValuation z)
        (y : Fin n → VF R.M) (hy : ∀ i, ambientValuation (r * y i) ≤ 1) :
        ambientValuation (aeval (Sum.elim b y) (P + Q)) ≤ ambientValuation z := by
      rw [map_add]
      exact ambientValuation.map_add_le (le_trans (hP y hy) hz) (le_trans (hQ y hy) hz')
    rcases le_total (ambientValuation u) (ambientValuation w) with h | h
    · exact ⟨w, hw, hwS, hbound w h le_rfl⟩
    · exact ⟨u, hu, huS, hbound u le_rfl h⟩
  | mul_X P i hP =>
    obtain ⟨u, hu, huS, hP⟩ := hP
    rcases i with i | i
    · by_cases hi : b i = 0
      · exact ⟨u, hu, huS, fun y hy => by simp [hi]⟩
      · refine ⟨u * b i, mul_ne_zero hu hi, K.mul_mem huS (hb i), fun y hy => ?_⟩
        rw [map_mul, aeval_X, Sum.elim_inl, map_mul, map_mul]
        exact mul_le_mul' (hP y hy) le_rfl
    · refine ⟨u * r⁻¹, mul_ne_zero hu (inv_ne_zero hr), K.mul_mem huS (K.inv_mem hrS),
        fun y hy => ?_⟩
      have hy' := (ambient_bern_bound r (y i) hr).mp (hy i)
      have h := (ambient_valLE r⁻¹ (y i)).mpr (by
        simpa only [DiamondIntegral.Section2.vfValue_inv_finite r hr] using hy')
      rw [map_mul, aeval_X, Sum.elim_inr, map_mul, map_mul]
      exact mul_le_mul' (hP y hy) h

private theorem holds_ambient_dom (R : HenRealization) {l n : ℕ}
    (G : MvPolynomial (Fin l ⊕ Fin n) ℤ) (I : DatumCoordinates p q l n)
    (s : Fin p ⊕ Fin q → R.M) (b : Fin p → VF R.M)
    (hb : ∀ i, s (Sum.inl i) = (b i).val)
    (y : Fin n → VF R.M) (t : Fin 0 → CanonicalRV.RVSort R.M) :
    Holds R.ϖ (bernsteinDom G I) (Sum.elim s (mixedValues (y, t))) ↔
      eval y (specPoly G (b ∘ I.coeff)) ≠ 0 ∧ ∀ i, ambientValuation (b I.radius * y i) ≤ 1 :=
  holds_bernsteinDom ambientField R.ϖ (Sum.elim s (mixedValues (y, t))) I b y hb (fun _ => rfl) G

private theorem ambient_family (R : HenRealization) {l n : ℕ}
    (G : MvPolynomial (Fin l ⊕ Fin n) ℤ) (I : DatumCoordinates p q l n) :
    (bernsteinCode G I none).IsFamily ⊤ R.ϖ := by
  intro s hs
  refine ⟨fun _ _ _ => Formula.realize_top.mpr trivial, fun _ => ⟨?_, ?_⟩⟩
  · intro x _
    change {t : Fin 0 → R.M | _}.Finite
    exact Set.toFinite _
  intro j x hx h
  change (bernsteinDom G I ⊓ ⊤).Realize (M := Pointed R.M R.ϖ) (Sum.elim s x) at h
  have hdom := (Formula.realize_inf.mp h).1
  let b : Fin p → VF R.M := fun i => ⟨s (Sum.inl i), hs.1 i⟩
  let y : Fin n → VF R.M := fun i => ⟨x (Sum.inl i), hx.1 i⟩
  have hne := (holds_bernsteinDom ambientField R.ϖ (Sum.elim s x) I b y
    (fun _ => rfl) (fun _ => rfl) G).mp hdom |>.1
  let u := DiamondIntegral.Section2.rv R.M (eval y (specPoly G (b ∘ I.coeff)))
  have hgraph (t : R.M) : Holds R.ϖ ((bernsteinForm G I).pres j).graph
      (Sum.elim (Sum.elim s x) (fun _ => t)) ↔ t = u.val :=
    holds_bernsteinForm ambientField R.ϖ (Sum.elim s x) I b y (fun _ => rfl) (fun _ => rfl) G t j
  exact ⟨⟨u.val, ⟨u.property, (hgraph _).mpr rfl⟩, fun t ht => (hgraph t).mp ht.2⟩,
    fun t _ ht hzero => hne ((CanonicalRV.encodedRv_zero_iff _).mp (((hgraph t).mp ht).symm.trans hzero))⟩

/-- The quantifier-free code realizes a bounded Bernstein exponential datum over the base. -/
theorem exists_bernsteinDatum (R : HenRealization) {l n : ℕ}
    (G : MvPolynomial (Fin l ⊕ Fin n) ℤ) (I : DatumCoordinates p q l n)
    (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s)
    (b : Fin p → VF R.M) (hb : ∀ i, (s (Sum.inl i)).val = (b i).val) (hr : b I.radius ≠ 0) :
    ∃ D : ExpDatum R.hc R.S n,
      IsBernD R.hc (specPoly G (b ∘ I.coeff)) (b ∘ I.center) (finiteValue (b I.radius) hr) D ∧
      (bernsteinCode G I none).Realizes R (Subtype.val ∘ s) D.obj.1 := by
  let C := bernsteinCode G I none
  let a := Subtype.val ∘ s
  obtain ⟨⟨m, Y, hfin, ω⟩, hY⟩ := C.exists_realizes R ⊤ (bernsteinCode_qf G I none)
    (ambient_family R G I) s hs (Formula.realize_top.mpr trivial)
  have hm : m = 0 := hY.arity
  subst m
  let W : VFCode.Obj R n := ⟨0, Y, hfin, ω⟩
  have hW : C.Realizes R a W := hY
  have hdom (y : (rawMixedSpace (M := R.M) n 0).Carrier) :
      y ∈ Y.carrier ↔
        eval y.1 (specPoly G (b ∘ I.coeff)) ≠ 0 ∧ ∀ i, ambientValuation (b I.radius * y.1 i) ≤ 1 := by
    have h := hW.dom y.1 y.2
    change (_, fun j => y.2 (Fin.cast hW.arity j)) ∈ Y.carrier ↔ _ at h
    simp only [Fin.cast_eq_self, Prod.eta] at h
    rw [h]
    change Holds R.ϖ (bernsteinDom G I ⊓ ⊤) _ ↔ _
    refine Formula.realize_inf.trans ?_
    exact ⟨fun hx => (holds_ambient_dom R G I a b hb y.1 y.2).mp hx.1,
      fun hx => ⟨(holds_ambient_dom R G I a b hb y.1 y.2).mpr hx, Formula.realize_top.mpr trivial⟩⟩
  have hform (y : Y) : (gammaGroundFormValue W.form y).val =
      vfValue (eval y.val.1 (specPoly G (b ∘ I.coeff))) := by
    obtain ⟨g, hg, hw⟩ := hW.form y
    obtain ⟨t, ht, htg⟩ := hg (0 : Fin 1)
    have hrt := (holds_bernsteinForm ambientField R.ϖ _ I b y.val.1 hb (fun _ => rfl) G t.val.val (0 : Fin 1)).mp
      ((ht t.val.val t.val.property).mpr rfl)
    change g (0 : Fin 1) ^ 1 = DiamondIntegral.Section2.rvFiniteValue t at htg
    rw [pow_one] at htg
    rw [hw]
    change (∏ j : Fin 1, g j).val = _
    rw [Fin.prod_univ_one, htg]
    exact congrArg (fun u : CanonicalRV.RVSort R.M => Values.vrv u) (Subtype.ext hrt)
  have hbS (i : Fin p) : (b i).val ∈ R.S.base := hb i ▸ (s (Sum.inl i)).property
  obtain ⟨u, hu, huS, hub⟩ := polynomial_bounded R G (b ∘ I.coeff)
    (fun i => hbS (I.coeff i)) _ hr (hbS I.radius)
  let α := (finiteValue (b I.radius) hr)⁻¹
  let β := finiteValue u hu
  have hbound : IsBounded R.hc R.S W := by
    refine ⟨min α β, ?_, fun y => ?_⟩
    · exact min_rec' (fun δ => δ ∈ R.S.valueSubgroup)
        (R.S.valueSubgroup.inv_mem (value_mem_base R _ hr (hbS I.radius)))
        (value_mem_base R _ hu huS)
    · have hy := (hdom y.val).mp y.property
      constructor
      · intro i
        exact (show (min α β).val ≤ α.val from min_le_left _ _).trans
          ((ambient_bern_bound _ _ hr).mp (hy.2 i))
      · have hβ : β ≤ gammaGroundFormValue W.form y := by
          change vfValue u ≤ (gammaGroundFormValue W.form y).val
          rw [hform]
          exact (ambient_valLE u _).mp (hub y.val.1 hy.2)
        exact (min_le_right _ _).trans hβ
  let φ : LRVpt.Formula ((DatumVars p q n) ⊕ Fin 1) :=
    (Term.var (Sum.inr 0)).equal ((phaseT I).relabel Sum.inl)
  let f (y : Y) : Fin 1 → VF R.M := fun _ => dotVF (b ∘ I.center) y.val.1
  have hf (y : Y) (z : Fin 1 → VF R.M) :
      Holds R.ϖ φ (Sum.elim (Sum.elim a (mixedValues y.val)) (vfValues z)) ↔ f y = z := by
    change φ.Realize (M := Pointed R.M R.ϖ) _ ↔ _
    rw [Formula.realize_equal, Term.realize_var, Term.realize_relabel]
    change (z 0).val = (phaseT I).realize (M := Pointed R.M R.ϖ)
      (Sum.elim a (mixedValues y.val)) ↔ _
    rw [phaseT_realize ambientField R.ϖ _ I b y.val.1 hb (fun _ => rfl)]
    refine ⟨fun h => funext fun i => ?_, fun h => congrArg (fun z => (z 0).val) h.symm⟩
    rw [Fin.eq_zero i]
    exact Subtype.ext h.symm
  let phase := codedMap R.hc R.S R.ϖ R.mem a (fun i => (s i).property) (Q := rawVFSpace 1) Y φ
    mixedValues vfValues mixedValues_decode vfValues_decode f hf
  let D : ExpDatum R.hc R.S n := ⟨⟨W, hbound⟩, phase⟩
  refine ⟨D, ⟨rfl, ?_, hform, fun _ => rfl⟩, hW⟩
  intro y
  exact (hdom y).trans (and_congr_right fun _ => forall_congr' fun i => ambient_bern_bound _ _ hr)

/-- Restrict a Bernstein datum to its shift by the value of a term in the parameters. -/
theorem exists_bernsteinShift (R : HenRealization) {l n : ℕ}
    (G : MvPolynomial (Fin l ⊕ Fin n) ℤ) (I : DatumCoordinates p q l n)
    (s : Fin p ⊕ Fin q → R.base) (b : Fin p → VF R.M)
    (hb : ∀ i, (s (Sum.inl i)).val = (b i).val) (hr : b I.radius ≠ 0)
    (D : ExpDatum R.hc R.S n)
    (hD : IsBernD R.hc (specPoly G (b ∘ I.coeff)) (b ∘ I.center) (finiteValue (b I.radius) hr) D)
    (hC : (bernsteinCode G I none).Realizes R (Subtype.val ∘ s) D.obj.1)
    (c : LRVpt.Term (DatumVars p q n)) (z : VF R.M)
    (hz : ∀ y : Fin n → VF R.M, ∀ t : Fin 0 → CanonicalRV.RVSort R.M,
      c.realize (M := Pointed R.M R.ϖ) (Sum.elim (Subtype.val ∘ s) (mixedValues (y, t))) = z.val) :
    ∃ W : BddObj R.hc R.S n, IsShift (le_refl R.S.base) D z W.1 ∧
      (bernsteinCode G I (some c)).Realizes R (Subtype.val ∘ s) W.1 := by
  let a := Subtype.val ∘ s
  have hshift (y : Fin n → VF R.M) (t : Fin 0 → CanonicalRV.RVSort R.M) :
      Holds R.ϖ (shiftCondition I c) (Sum.elim a (mixedValues (y, t))) ↔
        InMax (dotVF (b ∘ I.center) y - z) := by
    rw [holds_shiftCondition ambientField R.ϖ _ I b y hb (fun _ => rfl) c z (hz y t)]
    rw [← map_one (ambientValuation (M := R.M)), ← not_le, ambient_valLE, not_le]
    change vfValue (1 : VF R.M) < _ ↔ (1 : Γ R.M).val < _
    change Values.vfValueHom (1 : VF R.M) < _ ↔ (1 : Γ R.M).val < _
    rw [map_one, Values.gamma_val_one]
    rfl
  have hdom (y : Fin n → VF R.M) (t : Fin 0 → CanonicalRV.RVSort R.M) :
      Holds R.ϖ (bernsteinCode G I (some c)).dom (Sum.elim a (mixedValues (y, t))) ↔
        (y, t ∘ Fin.cast hC.arity) ∈ D.shiftSet z := by
    change (bernsteinDom G I ⊓ shiftCondition I c).Realize (M := Pointed R.M R.ϖ)
      (Sum.elim a (mixedValues (y, t))) ↔ _
    rw [Formula.realize_inf]
    change (Holds R.ϖ (bernsteinDom G I) _ ∧ Holds R.ϖ (shiftCondition I c) _) ↔ _
    rw [hshift]
    have hmem := hC.dom y t
    change _ ↔ (bernsteinDom G I ⊓ ⊤).Realize (M := Pointed R.M R.ϖ) _ at hmem
    rw [Formula.realize_inf, Formula.realize_top, and_true] at hmem
    change _ ↔ Holds R.ϖ (bernsteinDom G I) _ at hmem
    change (_, t ∘ Fin.cast hC.arity) ∈ D.obj.1.domain.carrier ↔
      Holds R.ϖ (bernsteinDom G I) (Sum.elim a (mixedValues (y, t))) at hmem
    rw [← hmem]
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨hp, (hD.2.2.2 ⟨_, hp⟩).symm ▸ h⟩
    · rintro ⟨hp, h⟩
      exact ⟨hp, hD.2.2.2 ⟨_, hp⟩ ▸ h⟩
  let g : (Fin n ⊕ Fin 0) → (Fin n ⊕ Fin D.obj.1.arity) := Sum.map id (Fin.cast hC.arity.symm)
  let X : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base
      (rawMixedSpace (M := R.M) n D.obj.1.arity) :=
    ⟨D.shiftSet z, codedDefinable R.hc R.S R.ϖ R.mem a (fun i => (s i).property)
      ((bernsteinCode G I (some c)).dom.relabel (Sum.map id g)) (fun u => by
        have hrel : Holds R.ϖ ((bernsteinCode G I (some c)).dom.relabel (Sum.map id g))
            (Sum.elim a u.val) ↔ Holds R.ϖ (bernsteinCode G I (some c)).dom
              (Sum.elim a u.val ∘ Sum.map id g) := Formula.realize_relabel
        rw [hrel, Sum.elim_comp_map, Function.comp_id]
        rw [← mixedValues_decode u]
        let x := (rawMixedSpace n D.obj.1.arity).decode u
        have hg : mixedValues x ∘ g = mixedValues (x.1, x.2 ∘ Fin.cast hC.arity.symm) := by
          funext i
          cases i <;> rfl
        change x ∈ D.shiftSet z ↔ Holds R.ϖ _ (Sum.elim a (mixedValues x ∘ g))
        rw [hg, hdom]
        obtain ⟨x, t⟩ := x
        have ht : (t ∘ Fin.cast hC.arity.symm) ∘ Fin.cast hC.arity = t := by
          funext i
          rw [Function.comp_apply, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
        rw [ht])⟩
  have hX : X.carrier ⊆ D.obj.1.domain.carrier := fun _ h => h.choose
  let W := D.obj.1.restrict X hX
  refine ⟨⟨W, isBounded_restrict R.hc R.S D.obj.2 X hX⟩, ⟨X, hX, rfl, rfl⟩,
    hC.arity, fun y t => (hdom y t).symm, fun w => ?_⟩
  exact hC.form ⟨w.val, hX w.property⟩


private def addT {α : Type} (x y : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfAdd) ![x, y]

private theorem term_add {K Γ M α : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LRV.Structure M] {v : Valuation K Γ} (F : FieldInterpretation (M := M) v)
    (pt : M) (s : α → M) {x y : LRVpt.Term α} {a b : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a)
    (hy : y.realize (M := Pointed M pt) s = F.pack b) :
    (addT x y).realize (M := Pointed M pt) s = F.pack (a + b) := by
  change (Term.func (Sum.inl Fn.vfAdd) ![x, y]).realize (M := Pointed M pt) s = _
  exact (Term.realize_functions_apply₂ (M := Pointed M pt) (f := Sum.inl Fn.vfAdd)
    (t₁ := x) (t₂ := y) (v := s)).trans ((congrArg₂ iVFAdd hx hy).trans (F.add a b).symm)

private theorem certificate_imp {K : Type} [LRV.Structure K] {pt : K} {s : Fin p ⊕ Fin q → K}
    {P Q : LocalProperty p q} (h : CertifiedAt P pt s)
    (himp : ∀ L b m, P L b m → Q L b m) : CertifiedAt Q pt s := by
  obtain ⟨θ, hθ, hs⟩ := h
  exact ⟨θ, fun L b m h => himp L b m (hθ L b m h), hs⟩

/-- The four shift volumes and the two unshifted volumes at one tuple from the guard. -/
def VolumesAt {l n : ℕ} (G : MvPolynomial (Fin l ⊕ Fin n) ℤ)
    (I : Fin 2 → DatumCoordinates p q l n) (c t : Fin p) : LocalProperty p q := fun L b _ =>
  let F i := specPoly G (b ∘ (I i).coeff)
  let a i := b ∘ (I i).center
  let r i := ordZ L.carrier (b (I i).radius)
  let V i z := bernShiftVol L.carrier (F i) (a i) (r i) z
  V 0 (b c) < ⊤ ∧ V 0 (b c + b t) < ⊤ ∧ V 1 (b c) < ⊤ ∧ V 1 (b c + b t) < ⊤ ∧
  V 0 (b c) + V 1 (b c + b t) = V 0 (b c + b t) + V 1 (b c) ∧
  bernVol L.carrier (F 0) (r 0) < ⊤ ∧ bernVol L.carrier (F 1) (r 1) < ⊤

-- Compare the unshifted code supplied by BernCode with the explicit polynomial presentation.
private theorem certified_unshifted_finite (hcode : BernCode) (R : HenRealization) {l n : ℕ}
    (G : MvPolynomial (Fin l ⊕ Fin n) ℤ) (I : DatumCoordinates p q l n)
    (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s)
    (b : Fin p → VF R.M) (hb : ∀ i, (s (Sum.inl i)).val = (b i).val) (hr : b I.radius ≠ 0)
    (D : ExpDatum R.hc R.S n)
    (hD : IsBernD R.hc (specPoly G (b ∘ I.coeff)) (b ∘ I.center) (finiteValue (b I.radius) hr) D)
    (hC : (bernsteinCode G I none).Realizes R (Subtype.val ∘ s) D.obj.1) :
    CertifiedAt (fun L b m => (bernsteinCode G I none).volL L b m < ⊤) R.basePt s := by
  obtain ⟨E, hE, _, hreal, _⟩ := hcode G
  let f : Fin (l + n + 1) ⊕ Fin 0 → Fin p ⊕ Fin q :=
    Sum.elim (Sum.inl ∘ Fin.snoc (Fin.append I.coeff I.center) I.radius) Fin.elim0
  have hf : (Subtype.val ∘ s) ∘ f =
      Sum.elim (Fin.append (Fin.append (vfTup (b ∘ I.coeff)) (vfTup (b ∘ I.center)))
        ![(b I.radius).val]) Fin.elim0 := by
    simp only [Fin.append_right_eq_snoc, Matrix.cons_val_zero]
    funext i
    rcases i with i | i
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [f, Function.comp_apply, Sum.elim_inl, Fin.snoc_last] using hb I.radius
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa only [f, Function.comp_apply, Sum.elim_inl, Fin.snoc_castSucc, Fin.append_left, vfTup] using hb (I.coeff j)
        · simpa only [f, Function.comp_apply, Sum.elim_inl, Fin.snoc_castSucc, Fin.append_left,
            Fin.append_right, vfTup] using hb (I.center j)
    · exact i.elim0
  have hm (i : Fin p) : (b i).val ∈ R.S.base := hb i ▸ (s (Sum.inl i)).property
  have hE' := (hreal R.hc R.S R.ϖ R.mem R.models_ACVFpt (b ∘ I.coeff) (b ∘ I.center)
    (b I.radius) hr (fun i => hm (I.coeff i)) (fun i => hm (I.center i)) (hm I.radius) D hD).choose
  let A := relabelParams E.A f
  have hA : A.Realizes R (Subtype.val ∘ s) D.obj.1 :=
    relabelParams_realizes R f (hf.symm ▸ hE')
  have hq : A.IsQF := relabelParams_qf hE f
  have heq := lemma_5_3 R (bernsteinCode G I none) A (bernsteinCode_qf G I none) hq
    s hs D.obj D.obj hC hA rfl
  have hfinite := lemma_5_3_finite R A hq s hs D.obj.1 hA D.obj.2
  exact certificate_imp (heq.and hfinite) (fun _ _ _ h => h.1.1.symm ▸ h.2)

/-- A single tuple in `𝕄` yields a certificate for the Bernstein volume assertions in `L`. -/
theorem certified_bernstein_volumes (hcode : BernCode) (R : HenRealization) {l n : ℕ}
    (G : MvPolynomial (Fin l ⊕ Fin n) ℤ) (I : Fin 2 → DatumCoordinates p q l n)
    (c t : Fin p) (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s)
    (b : Fin p → VF R.M) (hb : ∀ i, (s (Sum.inl i)).val = (b i).val)
    (hr : ∀ i, b (I i).radius ≠ 0)
    (h : ∀ D : Fin 2 → ExpDatum R.hc R.S n,
      (∀ i, IsBernD R.hc (specPoly G (b ∘ (I i).coeff)) (b ∘ (I i).center)
        (finiteValue (b (I i).radius) (hr i)) (D i)) →
      Cond51 R.hc R.hv (le_refl R.S.base) D ![1, -1] (b c) (b t) n) :
    CertifiedAt (VolumesAt G I c t) R.basePt s := by
  classical
  let C i := bernsteinCode G (I i) none
  let A i := bernsteinCode G (I i) (some (datumParam c))
  let B i := bernsteinCode G (I i) (some (addT (datumParam c) (datumParam t)))
  choose D hD hC using fun i => exists_bernsteinDatum R G (I i) s hs b hb (hr i)
  choose U hU hA using fun i => exists_bernsteinShift R G (I i) s b hb (hr i) (D i) (hD i) (hC i)
    (datumParam c) (b c) (fun _ _ => hb c)
  choose V hV hB using fun i => exists_bernsteinShift R G (I i) s b hb (hr i) (D i) (hD i) (hC i)
    (addT (datumParam c) (datumParam t)) (b c + b t)
    (fun y z => term_add ambientField R.ϖ (Sum.elim (Subtype.val ∘ s) (mixedValues (y, z)))
      (x := datumParam c) (y := datumParam t) (hb c) (hb t))
  have hmem (i : Fin p) : (b i).val ∈ R.S.base := hb i ▸ (s (Sum.inl i)).property
  have heq := cond51_at_base R D (b c) (b t) (hmem c) (hmem t) n (h D hD) U V hU hV
  have hbal := certified_shift_balance R s hs A B U V
    (fun i => bernsteinCode_qf G (I i) _) (fun i => bernsteinCode_qf G (I i) _) hA hB n heq
  have hfin (i : Fin 2) := certified_unshifted_finite hcode R G (I i) s hs b hb
    (hr i) (D i) (hD i) (hC i)
  let θ : LRVpt.Formula (Fin p ⊕ Fin q) :=
    Formula.iInf fun i : Fin 2 => neZero (Term.var (Sum.inl (I i).radius))
  have hθqf : θ.IsQF := qf_iInf _ (fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF.not)
  have hθ : Holds R.basePt θ s := by
    apply (holds_substructure_iff_of_isQF R.S.base R.mem hθqf s).mpr
    apply Formula.realize_iInf.mpr
    intro i
    exact (holds_ne_zero ambientField R.ϖ (Subtype.val ∘ s)
      (x := Term.var (Sum.inl (I i).radius)) (hb (I i).radius)).mpr (hr i)
  have hnz : CertifiedAt (fun L b _ => ∀ i, b (I i).radius ≠ 0) R.basePt s := by
    refine ⟨θ, ?_, hθ⟩
    intro L b m h i
    exact (holds_ne_zero (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier))
      L.pt (L.assign b m) (x := Term.var (Sum.inl (I i).radius)) rfl).mp
      (Formula.realize_iInf.mp h i)
  apply certificate_imp (hbal.and ((hfin 0).and ((hfin 1).and hnz)))
  intro L b m hs
  obtain ⟨hs, h0, h1, hr⟩ := hs
  have hA (i : Fin 2) : (A i).volL L b m =
      bernShiftVol L.carrier (specPoly G (b ∘ (I i).coeff)) (b ∘ (I i).center)
        (ordZ L.carrier (b (I i).radius)) (b c) :=
    volL_bernsteinCode G (I i) L b m (hr i) _ (b c) (fun x hx y => by
      rw [show x = datumParam c by simpa using Eq.symm hx]
      rfl)
  have hB (i : Fin 2) : (B i).volL L b m =
      bernShiftVol L.carrier (specPoly G (b ∘ (I i).coeff)) (b ∘ (I i).center)
        (ordZ L.carrier (b (I i).radius)) (b c + b t) :=
    volL_bernsteinCode G (I i) L b m (hr i) _ (b c + b t) (fun x hx y => by
      rw [show x = addT (datumParam c) (datumParam t) by simpa using Eq.symm hx]
      exact term_add (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)) L.pt _
        (x := datumParam c) (y := datumParam t) rfl rfl)
  have hC (i : Fin 2) : (C i).volL L b m =
      bernVol L.carrier (specPoly G (b ∘ (I i).coeff)) (ordZ L.carrier (b (I i).radius)) :=
    volL_bernsteinCode G (I i) L b m (hr i) none 0 (fun x hx => by simp at hx)
  simp only [ShiftBalance, hA, hB] at hs
  rw [hC] at h0 h1
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2, h0, h1⟩


/-- The local property attached to a coefficient tuple for the generic polynomial. -/
def LocalBernstein {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ) : LocalProperty p 0 :=
  fun L b _ => ∃ (P : MvPolynomial (Fin n) L.carrier) (V : Set (Fin n → L.carrier))
    (ρ : (Fin n → L.carrier) → ℤ), Thm57Hyp L.carrier (specPoly G b) P V ρ

/-- Uniformity in the residue characteristic follows from certification at individual coefficient
tuples in saturated models. -/
theorem thm57Cert_of_generic_certified
    (h : ∀ {p n : ℕ} (ν : Fin p → Fin n →₀ ℕ), Function.Injective ν →
      ∀ (K : Type) [LRV.Structure K] (pt : K), ModelsTheory pt HEN0 → Aleph1Saturated pt →
      ∀ s : Fin p ⊕ Fin 0 → K, IsSorted s → Holds pt (nonzeroCoeffs p 0) s →
        CertifiedAt (LocalBernstein (generic ν)) pt s) :
    Thm57Cert := by
  intro n d _ _
  obtain ⟨p, ν, hν, hcoeff⟩ := exists_degree_list n d
  obtain ⟨N, hN⟩ := certified_eventually (LocalBernstein (generic ν)) (nonzeroCoeffs p 0) (h ν hν)
  refine ⟨N, fun L hp G hG hd => ?_⟩
  obtain ⟨b, hb⟩ := hcoeff G hd
  have hne : ∃ i, b i ≠ 0 := by
    by_contra! hzero
    apply hG
    rw [← hb, specPoly_generic]
    simp [hzero]
  have hβ : L.HoldsAt (nonzeroCoeffs p 0) b Fin.elim0 :=
    (holds_nonzeroCoeffs (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier))
      L.pt (L.assign b Fin.elim0) b (fun _ => rfl)).mpr hne
  simpa only [LocalBernstein, hb] using hN L hp b Fin.elim0 hβ


/-- The instance of (5.1) furnished by Theorem 5.6 descends to the original base when the
centers and radii already belong to that base. -/
theorem bernstein_cond51_of_base_tuple (R : HenRealization) {n : ℕ}
    (G : MvPolynomial (Fin n) (VF R.M)) (a a' : Fin n → VF R.M) (r r' : VF R.M)
    (hr : r ≠ 0) (hr' : r' ≠ 0)
    (ha : ∀ i, (a i).val ∈ R.S.base) (ha' : ∀ i, (a' i).val ∈ R.S.base)
    (hrS : r'.val ∈ R.S.base)
    (h : let T := ext R.hc R.S (Fin.append (Fin.append a a') ![r'])
      ∀ D₁ D₂ : ExpDatum R.hc T n,
        IsBernD R.hc G a' (finiteValue r' hr') D₁ → IsBernD R.hc G a (finiteValue r hr) D₂ →
          (∀ c t : VF R.M, InO t → Cond51 R.hc R.hv (le_refl _) ![D₁, D₂] ![1, -1] c t n) ∧
          StablyNegligible R.hc R.hv T ![D₁, D₂] ![1, -1]) :
    ∀ D₁ D₂ : ExpDatum R.hc R.S n,
      IsBernD R.hc G a' (finiteValue r' hr') D₁ → IsBernD R.hc G a (finiteValue r hr) D₂ →
        ∀ c t : VF R.M, InO t → Cond51 R.hc R.hv (le_refl _) ![D₁, D₂] ![1, -1] c t n := by
  have he := ext_eq_of_mem R.hc R.S (Fin.append (Fin.append a a') ![r']) (fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simpa only [Fin.append_left] using ha k
      · simpa only [Fin.append_left, Fin.append_right] using ha' k
    · simpa only [Fin.append_right, Fin.eq_zero j, Matrix.cons_val_zero] using hrS)
  dsimp only at h
  rw [he] at h
  intro D₁ D₂ h₁ h₂
  exact (h D₁ D₂ h₁ h₂).1

/-- A choice of a finite parameter tuple and a quantifier-free graph for the radius representative
in Theorem 5.6. -/
theorem exists_radius_graph (R : HenRealization) {n : ℕ}
    (P : MvPolynomial (Fin n) (VF R.M)) (e : (Fin n → VF R.M) → VF R.M)
    (he : DefinableFunOn R.S {x | eval x P ≠ 0} e) :
    ∃ (p q : ℕ) (s : Fin p ⊕ Fin q → R.base)
      (φ : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (n + 1) ⊕ Fin 0))),
      IsSorted s ∧ φ.IsQF ∧
      ∀ (x : Fin n → VF R.M) (r : VF R.M),
        Holds R.ϖ φ (Sum.elim (Subtype.val ∘ s) (Sum.elim (vfTup (Fin.snoc x r)) Fin.elim0)) ↔
          eval x P ≠ 0 ∧ r = e x := by
  let W := rawMixedSpace (M := R.M) (n + 1) 0
  let Z : Set W.Carrier := {z | ∃ x : Fin n → VF R.M, eval x P ≠ 0 ∧ z.1 = Fin.snoc x (e x)}
  have hdef : GammaGroundDefinable R.hc R.S.toGammaGroundContext.base W Z := by
    apply (gammaGroundDefinable_iff_real R.S).mpr
    have hd := he.preimage_comp (Sum.inl : Fin (n + 1) → Fin (n + 1) ⊕ Fin 0)
    change (R.S.base : Set R.M).Definable LRV (W.preimage Z)
    suffices H : W.preimage Z = (fun v : Fin (n + 1) ⊕ Fin 0 → R.M => v ∘ Sum.inl) ⁻¹'
        Set.range (fun a : {x : Fin n → VF R.M // eval x P ≠ 0} => Fin.snoc (vfTup a.val) (e a.val).val) by
      rw [H]
      exact hd
    ext u
    constructor
    · rintro ⟨hu, hz⟩
      let y := W.decode ⟨u, hu⟩
      obtain ⟨x, hx, heq⟩ := hz
      refine ⟨⟨x, hx⟩, ?_⟩
      have hdec := mixedValues_decode (n := n + 1) (r := 0) ⟨u, hu⟩
      change Fin.snoc (vfTup x) (e x).val = u ∘ Sum.inl
      funext i
      have hi := congrFun hdec (Sum.inl i)
      change (y.1 i).val = u (Sum.inl i) at hi
      change _ = u (Sum.inl i)
      rw [← hi]
      rw [show y.1 = Fin.snoc x (e x) from heq]
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [vfTup]
    · rintro ⟨x, hx⟩
      change Fin.snoc (vfTup x.val) (e x.val).val = u ∘ Sum.inl at hx
      have hl : vfTup (Fin.snoc x.val (e x.val)) = u ∘ Sum.inl := by
        rw [← hx]
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [vfTup]
      have hu : mixedValues (Fin.snoc x.val (e x.val), (Fin.elim0 : Fin 0 → CanonicalRV.RVSort R.M)) = u := by
        funext i
        rcases i with i | i
        · exact congrFun hl i
        · exact i.elim0
      rw [← hu]
      exact ⟨mixedValues_mem_domain _, by
        change (rawMixedSpace _ _).decode ⟨_, _⟩ ∈ Z
        rw [decode_mixedValues]
        exact ⟨x.val, x.property, rfl⟩⟩
  obtain ⟨p, q, s, φ, hs, hq, hφ⟩ := exists_code_of_mixed R ⟨Z, hdef⟩
  refine ⟨p, q, s, φ, hs, hq, fun x r => ?_⟩
  have h := hφ (Fin.snoc x r, Fin.elim0)
  change (∃ y : Fin n → VF R.M, eval y P ≠ 0 ∧ (Fin.snoc x r : Fin (n + 1) → VF R.M) = (Fin.snoc y (e y) : Fin (n + 1) → VF R.M)) ↔ _ at h
  have heq : mixedValues (Fin.snoc x r, (Fin.elim0 : Fin 0 → CanonicalRV.RVSort R.M)) =
      Sum.elim (vfTup (Fin.snoc x r)) Fin.elim0 := by
    funext i
    rcases i with i | i
    · rfl
    · exact i.elim0
  rw [heq] at h
  rw [← h]
  constructor
  · rintro ⟨y, hy, heq⟩
    have he : x = y := funext fun i => by
      simpa only [Fin.snoc_castSucc] using congrFun heq (Fin.castSucc i)
    subst y
    exact ⟨hy, by simpa only [Fin.snoc_last] using congrFun heq (Fin.last n)⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

private abbrev Step (n : ℕ) := ((n + 1) + n) + 3
private abbrev VFVars (n : ℕ) := Fin n ⊕ Fin 0

private def stepBase {n : ℕ} (i : Fin (n + 1)) : Fin (Step n) :=
  Fin.castAdd 3 (Fin.castAdd n i)

private def stepNear {n : ℕ} (i : Fin n) : Fin (Step n) :=
  Fin.castAdd 3 (Fin.natAdd (n + 1) i)

private def stepExtra {n : ℕ} (i : Fin 3) : Fin (Step n) :=
  Fin.natAdd ((n + 1) + n) i

private def stepTuple {K : Type} {n : ℕ} (a : Fin n → K) (r : K)
    (a' : Fin n → K) (r' c t : K) : Fin (Step n) → K :=
  Fin.append (Fin.append (Fin.snoc a r) a') ![r', c, t]

private theorem stepTuple_base {K : Type} {n : ℕ} (a : Fin n → K) (r : K)
    (a' : Fin n → K) (r' c t : K) :
    stepTuple a r a' r' c t ∘ stepBase = Fin.snoc a r := by
  funext i
  simp only [stepTuple, stepBase, Function.comp_apply, Fin.append_left]

private theorem stepTuple_near {K : Type} {n : ℕ} (a : Fin n → K) (r : K)
    (a' : Fin n → K) (r' c t : K) :
    stepTuple a r a' r' c t ∘ stepNear = a' := by
  funext i
  simp only [stepTuple, stepNear, Function.comp_apply, Fin.append_left, Fin.append_right]

private theorem stepTuple_extra {K : Type} {n : ℕ} (a : Fin n → K) (r : K)
    (a' : Fin n → K) (r' c t : K) :
    stepTuple a r a' r' c t ∘ stepExtra = ![r', c, t] := by
  funext i
  simp only [stepTuple, stepExtra, Function.comp_apply, Fin.append_right]

private def stepVar {α : Type} {n : ℕ} (i : Fin (Step n)) : LRVpt.Term (α ⊕ VFVars (Step n)) :=
  Term.var (Sum.inr (Sum.inl i))

private def stepBall {α : Type} (n : ℕ) : LRVpt.Formula (α ⊕ VFVars (Step n)) :=
  Formula.iInf fun i : Fin n =>
    valLT (stepVar (stepBase (Fin.last n))) (PtTerm.vfSub
      (stepVar (stepNear i)) (stepVar (stepBase (Fin.castSucc i))))

private def radiusConstraints {α : Type} (n : ℕ) : LRVpt.Formula (α ⊕ VFVars (Step n)) :=
  neZero (stepVar (stepExtra 0)) ⊓ (valLE (stepVar (stepBase (Fin.last n)))
    (stepVar (stepExtra 0)) ⊓ valLE oneT (stepVar (stepExtra 2)))

private def onStepGraph {α : Type} {n : ℕ} (φ : LRVpt.Formula (α ⊕ VFVars (n + 1))) :
    LRVpt.Formula (α ⊕ VFVars (Step n)) :=
  φ.relabel (Sum.map id (Sum.map stepBase id))

private def onStepNear {α : Type} {n : ℕ} (φ : LRVpt.Formula (α ⊕ VFVars n)) :
    LRVpt.Formula (α ⊕ VFVars (Step n)) :=
  φ.relabel (Sum.map id (Sum.map stepNear id))

private theorem holds_onStepGraph {α K : Type} [LRV.Structure K] (pt : K) {n : ℕ}
    (φ : LRVpt.Formula (α ⊕ VFVars (n + 1))) (s : α → K) (u : VFVars (Step n) → K) :
    Holds pt (onStepGraph φ) (Sum.elim s u) ↔
      Holds pt φ (Sum.elim s (u ∘ Sum.map stepBase id)) := by
  have h : Sum.elim s u ∘ Sum.map id (Sum.map stepBase id) =
      Sum.elim s (u ∘ Sum.map stepBase id) := by
    funext i
    cases i <;> rfl
  change Holds pt (φ.relabel _) _ ↔ _
  exact Formula.realize_relabel.trans ((congrArg (Holds pt φ) h).to_iff)

private theorem holds_onStepNear {α K : Type} [LRV.Structure K] (pt : K) {n : ℕ}
    (φ : LRVpt.Formula (α ⊕ VFVars n)) (s : α → K) (u : VFVars (Step n) → K) :
    Holds pt (onStepNear φ) (Sum.elim s u) ↔
      Holds pt φ (Sum.elim s (u ∘ Sum.map stepNear id)) := by
  have h : Sum.elim s u ∘ Sum.map id (Sum.map stepNear id) =
      Sum.elim s (u ∘ Sum.map stepNear id) := by
    funext i
    cases i <;> rfl
  change Holds pt (φ.relabel _) _ ↔ _
  exact Formula.realize_relabel.trans ((congrArg (Holds pt φ) h).to_iff)

private theorem holds_stepBall {α K Γ M : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LRV.Structure M] {v : Valuation K Γ} (F : FieldInterpretation (M := M) v)
    (pt : M) {n : ℕ} (s : α ⊕ VFVars (Step n) → M) (u : Fin (Step n) → K)
    (hu : ∀ i, s (Sum.inr (Sum.inl i)) = F.pack (u i)) :
    Holds pt (stepBall n) s ↔ ∀ i : Fin n,
      v (u (stepNear i) - u (stepBase (Fin.castSucc i))) < v (u (stepBase (Fin.last n))) := by
  change (stepBall n).Realize (M := Pointed M pt) s ↔ _
  unfold stepBall
  rw [Formula.realize_iInf]
  exact forall_congr' fun i => holds_valLT F pt s (x := stepVar _) (hu _)
    (term_sub F pt s (x := stepVar _) (y := stepVar _) (hu _) (hu _))

private theorem holds_radiusConstraints {α K Γ M : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LRV.Structure M] {v : Valuation K Γ} (F : FieldInterpretation (M := M) v)
    (pt : M) {n : ℕ} (s : α ⊕ VFVars (Step n) → M) (u : Fin (Step n) → K)
    (hu : ∀ i, s (Sum.inr (Sum.inl i)) = F.pack (u i)) :
    Holds pt (radiusConstraints n) s ↔ u (stepExtra 0) ≠ 0 ∧
      v (u (stepExtra 0)) ≤ v (u (stepBase (Fin.last n))) ∧ v (u (stepExtra 2)) ≤ 1 := by
  change (radiusConstraints n).Realize (M := Pointed M pt) s ↔ _
  simp only [radiusConstraints, Formula.realize_inf]
  exact and_congr (holds_ne_zero F pt s (x := stepVar _) (hu _))
    (and_congr (holds_valLE F pt s (x := stepVar _) (y := stepVar _) (hu _) (hu _))
      ((holds_valLE F pt s (term_one F pt s) (y := stepVar _) (hu _)).trans
        (by rw [map_one])))

private def graphAtPoint {α : Type} {n : ℕ} (φ : LRVpt.Formula (α ⊕ VFVars (n + 1))) :
    LRVpt.Formula ((α ⊕ VFVars n) ⊕ VFVars 1) :=
  φ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim
    (Fin.lastCases (Sum.inr (Sum.inl 0)) (fun i => Sum.inl (Sum.inr (Sum.inl i)))) Fin.elim0))

private theorem holds_graphAtPoint {α K : Type} [LRV.Structure K] (pt : K) {n : ℕ}
    (φ : LRVpt.Formula (α ⊕ VFVars (n + 1))) (s : α → K) (a : Fin n → K) (r : K) :
    Holds pt (graphAtPoint φ) (Sum.elim (Sum.elim s (Sum.elim a Fin.elim0)) (Sum.elim ![r] Fin.elim0)) ↔
      Holds pt φ (Sum.elim s (Sum.elim (Fin.snoc a r) Fin.elim0)) := by
  change Holds pt (φ.relabel _) _ ↔ _
  refine Formula.realize_relabel.trans ((congrArg (Holds pt φ) ?_).to_iff)
  funext i
  rcases i with i | (i | i)
  · rfl
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
  · exact i.elim0


private def radiusGraph {α : Type} {n : ℕ} (φ : LRVpt.Formula (α ⊕ VFVars (n + 1))) :
    LRVpt.Formula ((α ⊕ VFVars n) ⊕ VFVars 1) :=
  graphAtPoint φ ⊓ neZero (Term.var (Sum.inr (Sum.inl 0)))

private def thetaGeometry {α : Type} {n : ℕ} (dom : LRVpt.Formula (α ⊕ VFVars n))
    (φ : LRVpt.Formula (α ⊕ VFVars (n + 1))) : LRVpt.Formula α :=
  allT (dom.imp (exUniqueT (radiusGraph φ))) ⊓
    allT ((onStepGraph φ ⊓ stepBall n).imp (onStepNear dom))

private theorem thetaGeometry_downward {α : Type} {n : ℕ}
    {dom : LRVpt.Formula (α ⊕ VFVars n)} {φ : LRVpt.Formula (α ⊕ VFVars (n + 1))}
    (hd : dom.IsQF) (hφ : φ.IsQF) : Downward (thetaGeometry dom φ) := by
  refine (Downward.allT (Downward.imp_of_isQF hd (downward_exUniqueT ?_))).inf
    (Downward.allT (Downward.imp_of_isQF ?_ (downward_of_isQF (isQF_relabel hd _))))
  · exact (isQF_relabel hφ _).inf (BoundedFormula.IsAtomic.equal _ _).isQF.not
  · exact (isQF_relabel hφ _).inf (qf_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF.not)

private def asVF {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {n m : ℕ}
    (s : Fin n ⊕ Fin m → M) (hs : IsSorted s) (i : Fin n) : VF M :=
  ⟨s (Sum.inl i), hs.1 i⟩

private theorem asVF_assign {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {n : ℕ}
    (s : VFVars n → M) (hs : IsSorted s) : Sum.elim (vfTup (asVF s hs)) Fin.elim0 = s := by
  funext i
  rcases i with i | i
  · rfl
  · exact i.elim0

private theorem holds_thetaGeometry_ambient (R : HenRealization) {α : Type} {n : ℕ}
    (s : α → R.base) (P : MvPolynomial (Fin n) (VF R.M)) (e : (Fin n → VF R.M) → VF R.M)
    (dom : LRVpt.Formula (α ⊕ VFVars n)) (φ : LRVpt.Formula (α ⊕ VFVars (n + 1)))
    (hd : ∀ a : Fin n → VF R.M, Holds R.ϖ dom (Sum.elim (Subtype.val ∘ s)
      (Sum.elim (vfTup a) Fin.elim0)) ↔ eval a P ≠ 0)
    (hφ : ∀ (a : Fin n → VF R.M) (r : VF R.M), Holds R.ϖ φ (Sum.elim (Subtype.val ∘ s)
      (Sum.elim (vfTup (Fin.snoc a r)) Fin.elim0)) ↔ eval a P ≠ 0 ∧ r = e a)
    (hne : ∀ a, eval a P ≠ 0 → e a ≠ 0)
    (hball : ∀ a, eval a P ≠ 0 → ∀ x ∈ ball a (e a), eval x P ≠ 0) :
    Holds R.ϖ (thetaGeometry dom φ) (Subtype.val ∘ s) := by
  let S := Subtype.val ∘ s
  apply Formula.realize_inf.mpr
  constructor
  · apply (holds_allT _ _ _).mpr
    intro x hx
    let a := asVF x hx
    have hx' : Sum.elim (vfTup a) Fin.elim0 = x := asVF_assign x hx
    apply Formula.realize_imp.mpr
    intro H
    have ha := (hd a).mp (hx'.symm ▸ H)
    apply (holds_exUniqueT _ _ _).mpr
    let output (r : VF R.M) : VFVars 1 → R.M := Sum.elim ![r.val] Fin.elim0
    have hsort (r : VF R.M) : IsSorted (output r) :=
      ⟨fun i => by rw [Fin.eq_zero i]; exact r.property, fun i => i.elim0⟩
    have hgraph (r : VF R.M) :
        Holds R.ϖ (radiusGraph φ) (Sum.elim (Sum.elim S x) (output r)) ↔
          (eval a P ≠ 0 ∧ r = e a) ∧ r ≠ 0 := by
      change (radiusGraph φ).Realize (M := Pointed R.M R.ϖ) _ ↔ _
      simp only [radiusGraph, Formula.realize_inf]
      change (Holds R.ϖ (graphAtPoint φ) _ ∧ Holds R.ϖ (neZero _) _) ↔ _
      rw [← hx', holds_graphAtPoint, show Fin.snoc (vfTup a) r.val = vfTup (Fin.snoc a r) by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [vfTup] ]
      exact and_congr (hφ a r) (holds_ne_zero ambientField R.ϖ _
        (x := Term.var (Sum.inr (Sum.inl 0))) (a := r) rfl)
    refine ⟨⟨output (e a), hsort (e a)⟩, (hgraph (e a)).mpr ⟨⟨ha, rfl⟩, hne a ha⟩, ?_⟩
    intro z hz
    let r : VF R.M := asVF z.val z.property 0
    have hz' : output r = z.val := by
      funext i
      rcases i with i | i
      · rw [Fin.eq_zero i]
        rfl
      · exact i.elim0
    have hr := ((hgraph r).mp (hz'.symm ▸ hz)).1.2
    exact Subtype.ext (hz'.symm.trans (congrArg output hr))
  · apply (holds_allT _ _ _).mpr
    intro x hx
    let u := asVF x hx
    let a (i : Fin n) := u (stepBase (Fin.castSucc i))
    let r := u (stepBase (Fin.last n))
    let a' := u ∘ stepNear
    have hbase : x ∘ Sum.map stepBase id = Sum.elim (vfTup (Fin.snoc a r)) Fin.elim0 := by
      funext i
      rcases i with i | i
      · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [a, r, u, vfTup, asVF]
      · exact i.elim0
    have hnear : x ∘ Sum.map stepNear id = Sum.elim (vfTup a') Fin.elim0 := by
      funext i
      rcases i with i | i
      · rfl
      · exact i.elim0
    apply Formula.realize_imp.mpr
    intro H
    obtain ⟨hg, hbal⟩ := Formula.realize_inf.mp H
    have h := (hφ a r).mp (hbase ▸ (holds_onStepGraph R.ϖ φ S x).mp hg)
    have hb := (holds_stepBall ambientField R.ϖ (Sum.elim S x) u (fun _ => rfl)).mp hbal
    have hb' : a' ∈ ball a (e a) := by
      intro i
      rw [← h.2, ← not_le, ← ambient_valLE, not_le]
      exact hb i
    exact (holds_onStepNear R.ϖ dom S x).mpr
      (hnear.symm ▸ (hd a').mpr (hball a h.1 a' hb'))

private theorem local_geometry (L : PointedLocalField) {α : Type} {n : ℕ}
    (s : α → L.K) (P : MvPolynomial (Fin n) L.carrier)
    (dom : LRVpt.Formula (α ⊕ VFVars n)) (φ : LRVpt.Formula (α ⊕ VFVars (n + 1)))
    (hd : ∀ a : Fin n → L.carrier, Holds L.pt dom (Sum.elim s (L.assign a Fin.elim0)) ↔ eval a P ≠ 0)
    (H : Holds L.pt (thetaGeometry dom φ) s) :
    ∃ ρ : (Fin n → L.carrier) → ℤ,
      (∀ a, eval a P ≠ 0 → ∃ r : L.carrier, r ≠ 0 ∧ ordZ L.carrier r = ρ a ∧
        Holds L.pt φ (Sum.elim s (L.assign (Fin.snoc a r) Fin.elim0))) ∧
      ∀ a, eval a P ≠ 0 → ∀ a' ∈ cube L.carrier a (ρ a), eval a' P ≠ 0 := by
  classical
  obtain ⟨ht, hc⟩ := Formula.realize_inf.mp H
  have ht' (a : Fin n → L.carrier) (ha : eval a P ≠ 0) :
      ∃ r : L.carrier, r ≠ 0 ∧ Holds L.pt φ (Sum.elim s (L.assign (Fin.snoc a r) Fin.elim0)) := by
    have hy := (Section4.PointedLocalField.holds_allT L _ _).mp ht a Fin.elim0
    have hx := Formula.realize_imp.mp hy ((hd a).mpr ha)
    obtain ⟨⟨r, u⟩, hr, _⟩ := (Section4.PointedLocalField.holds_exUniqueT L _ _).mp hx
    have hv : u = Fin.elim0 := Subsingleton.elim _ _
    subst u
    have h1 : r = ![r 0] := funext fun i => by rw [Fin.eq_zero i]; rfl
    rw [h1] at hr
    obtain ⟨hg, hn⟩ := Formula.realize_inf.mp hr
    have hassign (k : ℕ) (b : Fin k → L.carrier) :
        L.assign b Fin.elim0 = Sum.elim (fun i => (Sum.inl (b i) : L.K)) Fin.elim0 := by
      funext i
      rcases i with i | i
      · rfl
      · exact i.elim0
    have hsng : L.assign ![r 0] Fin.elim0 = Sum.elim ![(Sum.inl (r 0) : L.K)] Fin.elim0 := by
      funext i
      rcases i with i | i
      · rw [Fin.eq_zero i]
        rfl
      · exact i.elim0
    have ha' : Holds L.pt φ (Sum.elim s (L.assign (Fin.snoc a (r 0)) Fin.elim0)) := by
      rw [hassign]
      have hv : (fun i => (Sum.inl ((Fin.snoc a (r 0) : Fin (n + 1) → L.carrier) i) : L.K)) =
          Fin.snoc (fun i => Sum.inl (a i)) (Sum.inl (r 0)) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hv]
      apply (holds_graphAtPoint L.pt φ s (fun i => Sum.inl (a i)) (Sum.inl (r 0))).mp
      rw [← hassign, ← hsng]
      exact hg
    exact ⟨r 0, (holds_ne_zero (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier))
      L.pt _ (x := Term.var (Sum.inr (Sum.inl 0))) (a := r 0) rfl).mp hn,
      ha'⟩
  let radius (a : Fin n → L.carrier) := if h : eval a P ≠ 0 then (ht' a h).choose else 1
  have hrad (a : Fin n → L.carrier) (ha : eval a P ≠ 0) :
      radius a ≠ 0 ∧ Holds L.pt φ (Sum.elim s (L.assign (Fin.snoc a (radius a)) Fin.elim0)) := by
    simpa only [radius, dite_eq_left ha] using (ht' a ha).choose_spec
  refine ⟨fun a => ordZ L.carrier (radius a), fun a ha => ⟨radius a, (hrad a ha).1, rfl,
    (hrad a ha).2⟩, ?_⟩
  intro a ha a' ha'
  let u := stepTuple a (radius a) a' (1 : L.carrier) 0 0
  apply (hd a').mp
  have hnear : L.assign u Fin.elim0 ∘ Sum.map stepNear id = L.assign a' Fin.elim0 := by
    funext i
    rcases i with i | i
    · exact congrArg Sum.inl (congrFun (stepTuple_near a (radius a) a' 1 0 0) i)
    · exact i.elim0
  rw [← hnear]
  apply (holds_onStepNear L.pt dom s (L.assign u Fin.elim0)).mp
  apply Formula.realize_imp.mp ((Section4.PointedLocalField.holds_allT L _ _).mp hc u Fin.elim0)
  apply Formula.realize_inf.mpr
  constructor
  · apply (holds_onStepGraph L.pt φ s (L.assign u Fin.elim0)).mpr
    have hbase : L.assign u Fin.elim0 ∘ Sum.map stepBase id =
        L.assign (Fin.snoc a (radius a)) Fin.elim0 := by
      funext i
      rcases i with i | i
      · exact congrArg Sum.inl (congrFun (stepTuple_base a (radius a) a' 1 0 0) i)
      · exact i.elim0
    rw [hbase]
    exact (hrad a ha).2
  · apply (holds_stepBall (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier))
      L.pt _ u (fun _ => rfl)).mpr
    intro i
    apply (local_ordLT L _ _).mpr
    have hlt : (ordZ L.carrier (radius a) : WithTop ℤ) < ord L.carrier (a' i - a i) := ha' i
    simpa only [u, show u (stepNear i) = a' i from
      congrFun (stepTuple_near a (radius a) a' 1 0 0) i,
      show u (stepBase (Fin.castSucc i)) = a i from
        (congrFun (stepTuple_base a (radius a) a' 1 0 0) (Fin.castSucc i)).trans (Fin.snoc_castSucc _ _ _),
      show u (stepBase (Fin.last n)) = radius a from
        (congrFun (stepTuple_base a (radius a) a' 1 0 0) (Fin.last n)).trans (Fin.snoc_last _ _),
      ord_of_ne_zero (hrad a ha).1] using hlt


private def nestedGuard {α : Type} {n : ℕ} (φ : LRVpt.Formula (α ⊕ VFVars (n + 1))) :
    LRVpt.Formula (α ⊕ VFVars (Step n)) :=
  onStepGraph φ ⊓ (stepBall n ⊓ radiusConstraints n)

private def mergeStep {p q n : ℕ} :
    (Fin p ⊕ Fin q) ⊕ VFVars (Step n) → Fin (p + Step n) ⊕ Fin q :=
  Sum.elim (Sum.map (Fin.castAdd (Step n)) id) (Sum.elim (Sum.inl ∘ Fin.natAdd p) Fin.elim0)

private def stepGuard {p q n : ℕ}
    (φ : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ VFVars (n + 1))) :
    LRVpt.Formula (Fin (p + Step n) ⊕ Fin q) :=
  (nestedGuard φ).relabel mergeStep

private theorem holds_stepGuard {K : Type} [LRV.Structure K] (pt : K) {p q n : ℕ}
    (φ : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ VFVars (n + 1)))
    (s : Fin p ⊕ Fin q → K) (x : VFVars (Step n) → K) :
    Holds pt (stepGuard φ) (appendAssign s x) ↔ Holds pt (nestedGuard φ) (Sum.elim s x) := by
  have h : appendAssign s x ∘ mergeStep = Sum.elim s x := by
    funext i
    rcases i with (i | i) | (i | i)
    · exact Fin.append_left _ _ _
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
    · exact i.elim0
  change Holds pt ((nestedGuard φ).relabel _) _ ↔ _
  exact Formula.realize_relabel.trans ((congrArg (Holds pt (nestedGuard φ)) h).to_iff)

private def stepCoordinates {p q l n : ℕ} (coeff : Fin l → Fin p) :
    Fin 2 → DatumCoordinates (p + Step n) q l n :=
  ![⟨Fin.castAdd (Step n) ∘ coeff, Fin.natAdd p ∘ stepNear,
      Fin.natAdd p (stepExtra 0)⟩,
    ⟨Fin.castAdd (Step n) ∘ coeff, Fin.natAdd p ∘ stepBase ∘ Fin.castSucc,
      Fin.natAdd p (stepBase (Fin.last n))⟩]

private def stepVolumes {p q l n : ℕ} (G : MvPolynomial (Fin l ⊕ Fin n) ℤ) (coeff : Fin l → Fin p) :
    LocalProperty (p + Step n) q :=
  VolumesAt G (stepCoordinates coeff) (Fin.natAdd p (stepExtra 1)) (Fin.natAdd p (stepExtra 2))

private def openOfPolynomial {p q l n : ℕ} (P : MvPolynomial (Fin l ⊕ Fin n) ℤ) (j : Fin l → Fin p) :
    LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ VFVars n) :=
  neZero (mvPolyTerm (rename finSumFinEquiv P) (Fin.addCases (datumParam ∘ j) datumPoint))

private theorem holds_openOfPolynomial {p q l n : ℕ} {K Γ M : Type} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [LRV.Structure M] {v : Valuation K Γ}
    (F : FieldInterpretation (M := M) v) (pt : M) (s : (Fin p ⊕ Fin q) ⊕ VFVars n → M)
    (P : MvPolynomial (Fin l ⊕ Fin n) ℤ) (j : Fin l → Fin p) (b : Fin p → K) (a : Fin n → K)
    (hb : ∀ i, s (Sum.inl (Sum.inl i)) = F.pack (b i))
    (ha : ∀ i, s (Sum.inr (Sum.inl i)) = F.pack (a i)) :
    Holds pt (openOfPolynomial P j) s ↔ eval a (specPoly P (b ∘ j)) ≠ 0 :=
  holds_ne_zero F pt s (polyT_realize F pt s P (datumParam ∘ j) datumPoint (b ∘ j) a
    (fun i => hb (j i)) ha)

open private assign_append from SpecializingHK.PaperI.Section4.Compactness

private theorem local_stepGuard (L : PointedLocalField) {p q n : ℕ}
    (φ : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ VFVars (n + 1)))
    (b : Fin p → L.carrier) (m : Fin q → L.RV)
    (a a' : Fin n → L.carrier) (r r' c t : L.carrier)
    (hg : Holds L.pt φ (Sum.elim (L.assign b m) (L.assign (Fin.snoc a r) Fin.elim0)))
    (hr : r ≠ 0) (hr' : r' ≠ 0) (ha : a' ∈ cube L.carrier a (ordZ L.carrier r))
    (hle : ordZ L.carrier r ≤ ordZ L.carrier r') (ht : t ∈ integers L.carrier) :
    L.HoldsAt (stepGuard φ) (Fin.append b (stepTuple a r a' r' c t)) m := by
  let u := stepTuple a r a' r' c t
  let s := L.assign b m
  let x := L.assign u Fin.elim0
  have happ : appendAssign s x = L.assign (Fin.append b u) m := by
    rw [assign_append, show Fin.append m (Fin.elim0 : Fin 0 → L.RV) = m from
      funext fun i => Fin.append_left _ _ _]
  change Holds L.pt (stepGuard φ) (L.assign _ _)
  rw [← happ, holds_stepGuard]
  apply Formula.realize_inf.mpr
  constructor
  · apply (holds_onStepGraph L.pt φ s x).mpr
    have hx : x ∘ Sum.map stepBase id = L.assign (Fin.snoc a r) Fin.elim0 := by
      funext i
      rcases i with i | i
      · exact congrArg Sum.inl (congrFun (stepTuple_base a r a' r' c t) i)
      · exact i.elim0
    rwa [hx]
  apply Formula.realize_inf.mpr
  have hbase (i : Fin (n + 1)) : u (stepBase i) = (Fin.snoc a r : Fin (n + 1) → L.carrier) i :=
    congrFun (stepTuple_base a r a' r' c t) i
  have hnear (i : Fin n) : u (stepNear i) = a' i := congrFun (stepTuple_near a r a' r' c t) i
  have he (i : Fin 3) : u (stepExtra i) = ![r', c, t] i :=
    congrFun (stepTuple_extra a r a' r' c t) i
  let F := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
  constructor
  · apply (holds_stepBall F L.pt (Sum.elim s x) u (fun _ => rfl)).mpr
    intro i
    rw [hbase, hbase, hnear, Fin.snoc_last, Fin.snoc_castSucc, local_ordLT, ord_of_ne_zero hr]
    exact ha i
  · apply (holds_radiusConstraints F L.pt (Sum.elim s x) u (fun _ => rfl)).mpr
    rw [he, he, hbase, Fin.snoc_last]
    exact ⟨hr', (vL_le_iff hr' hr).mpr hle, ht⟩

private theorem stepVolumes_local {p q l n : ℕ} (G : MvPolynomial (Fin l ⊕ Fin n) ℤ)
    (coeff : Fin l → Fin p) (L : PointedLocalField) (b : Fin p → L.carrier)
    (m : Fin q → L.RV) (a a' : Fin n → L.carrier) (r r' c t : L.carrier)
    (H : stepVolumes G coeff L (Fin.append b (stepTuple a r a' r' c t)) m) :
    let F := specPoly G (b ∘ coeff)
    let V₀ := bernShiftVol L.carrier F a' (ordZ L.carrier r')
    let V₁ := bernShiftVol L.carrier F a (ordZ L.carrier r)
    V₀ c < ⊤ ∧ V₀ (c + t) < ⊤ ∧ V₁ c < ⊤ ∧ V₁ (c + t) < ⊤ ∧
    V₀ c + V₁ (c + t) = V₀ (c + t) + V₁ c ∧
    bernVol L.carrier F (ordZ L.carrier r') < ⊤ ∧ bernVol L.carrier F (ordZ L.carrier r) < ⊤ := by
  have hcoeff : Fin.append b (stepTuple a r a' r' c t) ∘ Fin.castAdd (Step n) ∘ coeff = b ∘ coeff :=
    funext fun i => Fin.append_left _ _ _
  have hbase (i : Fin (n + 1)) : stepTuple a r a' r' c t (stepBase i) = (Fin.snoc a r : Fin (n + 1) → L.carrier) i :=
    congrFun (stepTuple_base a r a' r' c t) i
  have hnear : stepTuple a r a' r' c t ∘ stepNear = a' := stepTuple_near a r a' r' c t
  have hcent : Fin.append b (stepTuple a r a' r' c t) ∘ Fin.natAdd p ∘ stepBase ∘ Fin.castSucc = a :=
    funext fun i => by simp only [Function.comp_apply, Fin.append_right, hbase, Fin.snoc_castSucc]
  have hnear' : Fin.append b (stepTuple a r a' r' c t) ∘ Fin.natAdd p ∘ stepNear = a' :=
    funext fun i => (Fin.append_right _ _ _).trans (congrFun hnear i)
  have he (i : Fin 3) : stepTuple a r a' r' c t (stepExtra i) = ![r', c, t] i :=
    congrFun (stepTuple_extra a r a' r' c t) i
  simpa only [stepVolumes, VolumesAt, stepCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one,
    hcoeff, hcent, hnear', Fin.append_right, hbase, Fin.snoc_last, he, show ![r', c, t] (2 : Fin 3) = t from rfl] using H

private theorem certified_open_and_volumes {p q l h n : ℕ}
    (G : MvPolynomial (Fin l ⊕ Fin n) ℤ) (iG : Fin l → Fin p)
    (ν : Fin h → Fin n →₀ ℕ) (hν : Function.Injective ν) (iP : Fin h → Fin p)
    (φ : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ VFVars (n + 1)))
    {K : Type} [LRV.Structure K] (pt : K) (hK : ModelsTheory pt HEN0) (hsat : Aleph1Saturated pt)
    (s : Fin p ⊕ Fin q → K) (hs : IsSorted s)
    (hP : Holds pt ((nonzeroCoeffs h 0).relabel (Sum.elim (Sum.inl ∘ iP) Fin.elim0)) s)
    (hgeo : Holds pt (thetaGeometry (openOfPolynomial (generic ν) iP) φ) s)
    (hstep : ∀ x : VFVars (Step n) → K, IsSorted x → Holds pt (nestedGuard φ) (Sum.elim s x) →
      CertifiedAt (stepVolumes G iG) pt (appendAssign s x)) :
    CertifiedAt (fun L b _ => ∃ P V ρ, Thm57Hyp L.carrier (specPoly G (b ∘ iG)) P V ρ) pt s := by
  let β : LRVpt.Formula (Fin p ⊕ Fin q) := (nonzeroCoeffs h 0).relabel (Sum.elim (Sum.inl ∘ iP) Fin.elim0)
  have hP' : CertifiedAt (fun L b _ => specPoly (generic ν) (b ∘ iP) ≠ 0) pt s := by
    refine ⟨β, ?_, hP⟩
    intro L b m hL
    have hβ' : Holds L.pt (nonzeroCoeffs h 0) (L.assign (b ∘ iP) Fin.elim0) := by
      have ha : L.assign b m ∘ Sum.elim (Sum.inl ∘ iP) Fin.elim0 =
          L.assign (b ∘ iP) Fin.elim0 := by
        funext i
        rcases i with i | i
        · rfl
        · exact i.elim0
      exact ha ▸ Formula.realize_relabel.mp hL
    obtain ⟨i, hi⟩ := (holds_nonzeroCoeffs
      (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)) L.pt _ _ (fun _ => rfl)).mp hβ'
    intro H
    apply hi
    rw [← coeff_specPoly_generic ν hν (b ∘ iP) i, H]
    simp
  have hGeo' : CertifiedAt (fun L b m =>
      Holds L.pt (thetaGeometry (openOfPolynomial (generic ν) iP) φ) (L.assign b m)) pt s :=
    ⟨_, fun _ _ _ H => H, hgeo⟩
  have hu := certifiedAt_forall (p' := Step n) (q' := 0) (stepVolumes G iG) (stepGuard φ)
    pt hK hsat s hs (fun x hx h => hstep x hx ((holds_stepGuard pt φ s x).mp h))
  apply certificate_imp (hP'.and (hGeo'.and hu))
  intro L b m H
  let P := specPoly (generic ν) (b ∘ iP)
  let V := {a : Fin n → L.carrier | eval a P ≠ 0}
  obtain ⟨ρ, hρ, hball⟩ := local_geometry L (L.assign b m) P
    (openOfPolynomial (generic ν) iP) φ (fun a =>
      holds_openOfPolynomial (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier))
        L.pt _ (generic ν) iP b a (fun _ => rfl) (fun _ => rfl)) H.2.1
  refine ⟨P, V, ρ, H.1, Set.Subset.rfl, hball, ?_⟩
  intro a ha a' ha' γ hγ c t ht
  obtain ⟨r, hr, hrρ, hg⟩ := hρ a ha
  obtain ⟨r', hr', hr'γ⟩ := ordZ_surjective (L := L.carrier) γ
  have hδ := local_stepGuard L φ b m a a' r r' c t hg hr hr' (hrρ.symm ▸ ha')
    (hrρ.symm ▸ hr'γ.symm ▸ hγ) ht
  have hrv : Fin.append m (Fin.elim0 : Fin 0 → L.RV) = m :=
    funext fun i => Fin.append_left _ _ _
  have hV := H.2.2 (stepTuple a r a' r' c t) Fin.elim0 (hrv.symm ▸ hδ)
  rw [hrv] at hV
  simpa only [hrρ, hr'γ] using stepVolumes_local G iG L b m a a' r r' c t hV


open private sorted_append from SpecializingHK.PaperI.Section4.VolEv

private theorem appendAssign_comp {K K' : Type} (f : K → K') {p q p' q' : ℕ}
    (s : Fin p ⊕ Fin q → K) (x : Fin p' ⊕ Fin q' → K) :
    f ∘ appendAssign s x = appendAssign (f ∘ s) (f ∘ x) := by
  funext i
  rcases i with i | i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [appendAssign, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
      Fin.append_left, Fin.append_right]

private theorem certified_equiv_back {K M : Type} [LRV.Structure K] [LRV.Structure M]
    (e : K ≃[LRV] M) {pt : K} {pt' : M} (he : e pt = pt') (s : Fin p ⊕ Fin q → K)
    {P : LocalProperty p q} (h : CertifiedAt P pt' (e ∘ s)) : CertifiedAt P pt s := by
  obtain ⟨θ, hθ, hs⟩ := h
  exact ⟨θ, hθ, (holds_equiv e θ s).mp (he.symm ▸ hs)⟩

private theorem cert_step_at_base (hcode : BernCode) (R : HenRealization) {p q l n : ℕ}
    (G : MvPolynomial (Fin l ⊕ Fin n) ℤ) (iG : Fin l → Fin p)
    (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s)
    (b : Fin p → VF R.M) (hb : ∀ i, (s (Sum.inl i)).val = (b i).val)
    (P : MvPolynomial (Fin n) (VF R.M)) (e : (Fin n → VF R.M) → VF R.M)
    (he : ∀ a, eval a P ≠ 0 → e a ≠ 0)
    (hstable : ∀ a (ha : eval a P ≠ 0), ∀ a' ∈ ball a (e a), ∀ (r' : VF R.M) (hr' : r' ≠ 0),
      vfValue (e a) ≤ vfValue r' →
        let T := ext R.hc R.S (Fin.append (Fin.append a a') ![r'])
        ∀ D₁ D₂ : ExpDatum R.hc T n,
          IsBernD R.hc (specPoly G (b ∘ iG)) a' (finiteValue r' hr') D₁ →
          IsBernD R.hc (specPoly G (b ∘ iG)) a (finiteValue (e a) (he a ha)) D₂ →
            (∀ c t : VF R.M, InO t → Cond51 R.hc R.hv (le_refl _) ![D₁, D₂] ![1, -1] c t n) ∧
            StablyNegligible R.hc R.hv T ![D₁, D₂] ![1, -1])
    (φ : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ VFVars (n + 1)))
    (hφ : φ.IsQF)
    (hgraph : ∀ (a : Fin n → VF R.M) (r : VF R.M),
      Holds R.ϖ φ (Sum.elim (Subtype.val ∘ s) (Sum.elim (vfTup (Fin.snoc a r)) Fin.elim0)) ↔
        eval a P ≠ 0 ∧ r = e a)
    (x : VFVars (Step n) → R.base) (hx : IsSorted x)
    (hguard : Holds R.basePt (nestedGuard φ) (Sum.elim s x)) :
    CertifiedAt (stepVolumes G iG) R.basePt (appendAssign s x) := by
  let S := Subtype.val ∘ s
  let X := Subtype.val ∘ x
  have hX := (isSorted_embedding_iff R.S.base.subtype x).mpr hx
  let u := asVF X hX
  let a (i : Fin n) := u (stepBase (Fin.castSucc i))
  let a' := u ∘ stepNear
  let r := u (stepBase (Fin.last n))
  let r' := u (stepExtra 0)
  let c := u (stepExtra 1)
  let t := u (stepExtra 2)
  have hu (i : Fin (Step n)) : (u i).val ∈ R.S.base := (x (Sum.inl i)).property
  have hq : (nestedGuard φ).IsQF :=
    (isQF_relabel hφ _).inf ((qf_iInf _ (fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF.not)).inf
      ((BoundedFormula.IsAtomic.equal _ _).isQF.not.inf
        ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF)))
  have hG : Holds R.ϖ (nestedGuard φ) (Sum.elim S X) := by
    change Holds R.ϖ (nestedGuard φ) (Sum.elim (Subtype.val ∘ s) (Subtype.val ∘ x))
    rw [← Sum.comp_elim]
    exact (holds_substructure_iff_of_isQF R.S.base R.mem hq _).mp hguard
  obtain ⟨hg, hrest⟩ := Formula.realize_inf.mp hG
  obtain ⟨hball, hconstraints⟩ := Formula.realize_inf.mp hrest
  have hbase : X ∘ Sum.map stepBase id = Sum.elim (vfTup (Fin.snoc a r)) Fin.elim0 := by
    funext i
    rcases i with i | i
    · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [a, r, u, vfTup, asVF]
    · exact i.elim0
  have ⟨ha, hr⟩ := (hgraph a r).mp (hbase ▸ (holds_onStepGraph R.ϖ φ S X).mp hg)
  have hxball : a' ∈ ball a (e a) := by
    intro i
    rw [← hr, ← not_le, ← ambient_valLE, not_le]
    exact (holds_stepBall ambientField R.ϖ (Sum.elim S X) u (fun _ => rfl)).mp hball i
  obtain ⟨hr', hle, ht⟩ :=
    (holds_radiusConstraints ambientField R.ϖ (Sum.elim S X) u (fun _ => rfl)).mp hconstraints
  have hle' : vfValue (e a) ≤ vfValue r' :=
    hr ▸ (ambient_valLE r r').mp hle
  have ht' : InO t := by
    have h := (ambient_valLE (1 : VF R.M) t).mp (by rwa [map_one])
    change (1 : Γ R.M).val ≤ vfValue t
    change Values.vfValueHom (1 : VF R.M) ≤ vfValue t at h
    simpa only [map_one, Values.gamma_val_one] using h
  have he' : r ≠ 0 := hr.symm ▸ he a ha
  have hstable' := bernstein_cond51_of_base_tuple R (specPoly G (b ∘ iG)) a a' (e a) r'
    (he a ha) hr' (fun i => hu _) (fun i => hu _) (hu _)
    (hstable a ha a' hxball r' hr' hle')
  let f := Fin.append b u
  have hf (i : Fin (p + Step n)) : (appendAssign s x (Sum.inl i)).val = (f i).val := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [appendAssign, Sum.elim_inl, Fin.append_left, Function.comp_apply, f] using hb j
    · simp only [appendAssign, Sum.elim_inl, Fin.append_right, Function.comp_apply, f, u, asVF, X]
  have hI (i : Fin 2) : f ((stepCoordinates (q := q) (n := n) iG i).radius) ≠ 0 := by
    fin_cases i
    · change f (Fin.natAdd p (stepExtra 0)) ≠ 0
      simpa only [f, Fin.append_right] using hr'
    · change f (Fin.natAdd p (stepBase (Fin.last n))) ≠ 0
      simpa only [f, Fin.append_right] using he'
  unfold stepVolumes
  apply certified_bernstein_volumes hcode R G (stepCoordinates iG) _ _ _ (sorted_append hs hx) f hf hI
  intro D hd
  have h0 : IsBernD R.hc (specPoly G (b ∘ iG)) a' (finiteValue r' hr') (D 0) := by
    have hcoeff : f ∘ Fin.castAdd (Step n) ∘ iG = b ∘ iG := funext fun i => Fin.append_left _ _ _
    have hcent : f ∘ Fin.natAdd p ∘ stepNear = a' := funext fun i => Fin.append_right _ _ _
    simpa only [stepCoordinates, Matrix.cons_val_zero, hcoeff, hcent, f, Fin.append_right] using hd 0
  have h1 : IsBernD R.hc (specPoly G (b ∘ iG)) a (finiteValue (e a) (he a ha)) (D 1) := by
    have hcoeff : f ∘ Fin.castAdd (Step n) ∘ iG = b ∘ iG := funext fun i => Fin.append_left _ _ _
    have hcent : f ∘ Fin.natAdd p ∘ stepBase ∘ Fin.castSucc = a :=
      funext fun i => Fin.append_right _ _ _
    have hv : finiteValue (f ((stepCoordinates (q := q) (n := n) iG 1).radius)) (hI 1) =
        finiteValue (e a) (he a ha) := by
      apply Subtype.ext
      change vfValue (f (Fin.natAdd p (stepBase (Fin.last n)))) = vfValue (e a)
      rw [show f (Fin.natAdd p (stepBase (Fin.last n))) = r from Fin.append_right _ _ _]
      exact congrArg vfValue hr
    have hd' := hd 1
    rw [hv] at hd'
    simpa only [stepCoordinates, Matrix.cons_val_one, Matrix.cons_val_zero, hcoeff, hcent] using hd'
  have heq : ![D 0, D 1] = D := by
    funext i
    fin_cases i <;> rfl
  rw [show f (Fin.natAdd p (stepExtra 1)) = c from Fin.append_right _ _ _,
    show f (Fin.natAdd p (stepExtra 2)) = t from Fin.append_right _ _ _, ← heq]
  exact hstable' _ _ h0 h1 c t ht'


/-- Theorem 5.6 is available for each ambient model of a henselian realization. -/
abbrev AmbientThm56 : Prop :=
  ∀ {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] [Valued (VF M) Γ₀]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y), Thm56 hc hv

private theorem generic_certified (h56 : AmbientThm56) (hcode : BernCode) {p n : ℕ}
    (ν : Fin p → Fin n →₀ ℕ) (hν : Function.Injective ν)
    (K : Type) [LRV.Structure K] (pt : K) (hK : ModelsTheory pt HEN0) (hsat : Aleph1Saturated pt)
    (s : Fin p ⊕ Fin 0 → K) (hs : IsSorted s) (hβ : Holds pt (nonzeroCoeffs p 0) s) :
    CertifiedAt (LocalBernstein (generic ν)) pt s := by
  classical
  obtain ⟨R, E, hE⟩ := exists_henRealization pt hK
  let S := E ∘ s
  have hS := (isSorted_embedding_iff E.toEmbedding s).mpr hs
  have hSa := (isSorted_embedding_iff R.S.base.subtype S).mpr hS
  let b := asVF (Subtype.val ∘ S) hSa
  have hb (i : Fin p) : (b i).val ∈ R.S.base := (S (Sum.inl i)).property
  have hβR : Holds R.basePt (nonzeroCoeffs p 0) S := hE ▸ (holds_equiv E _ _).mpr hβ
  have hβM := (holds_substructure_iff_of_isQF R.S.base R.mem (nonzeroCoeffs_qf p 0) S).mp hβR
  obtain ⟨i, hi⟩ := (holds_nonzeroCoeffs ambientField R.ϖ (Subtype.val ∘ S) b (fun _ => rfl)).mp hβM
  have hG : specPoly (generic ν) b ≠ 0 := by
    intro hz
    apply hi
    rw [← coeff_specPoly_generic ν hν b i, hz]
    simp
  obtain ⟨P, e, hP, hPS, heDef, he, h56data⟩ :=
    h56 R.hc R.hv R.S (specPoly (generic ν) b) hG (specPoly_coeffsIn R _ b hb)
  obtain ⟨m, q, w, φ, hw, hφ, hφM⟩ := exists_radius_graph R P e heDef
  obtain ⟨l, π, hπ, hcoeff⟩ := exists_degree_list n P.totalDegree
  obtain ⟨aP, haP⟩ := hcoeff P le_rfl
  have haPS (i : Fin l) : (aP i).val ∈ R.S.base := by
    rw [← coeff_specPoly_generic π hπ aP i, haP]
    exact hPS (π i)
  let aB : Fin l → R.base := fun i => ⟨(aP i).val, haPS i⟩
  let z : Fin (l + m) ⊕ Fin q → R.base :=
    Sum.elim (Fin.append aB (w ∘ Sum.inl)) (w ∘ Sum.inr)
  have hz : IsSorted z := by
    constructor
    · refine Fin.addCases (fun i => ?_) (fun i => ?_)
      · simpa only [z, Sum.elim_inl, Fin.append_left, aB] using
          ((isSorted_embedding_iff R.S.base.subtype
            (Sum.elim aB (Fin.elim0 : Fin 0 → R.base))).mp
              ⟨fun j => (aP j).property, fun j => j.elim0⟩).1 i
      · simpa only [z, Sum.elim_inl, Fin.append_right, Function.comp_apply] using hw.1 i
    · exact hw.2
  let Z := appendAssign S z
  have hZ := sorted_append hS hz
  have hZa := (isSorted_embedding_iff R.S.base.subtype Z).mpr hZ
  let B := asVF (Subtype.val ∘ Z) hZa
  let iG : Fin p → Fin (p + (l + m)) := Fin.castAdd (l + m)
  let iP : Fin l → Fin (p + (l + m)) := Fin.natAdd p ∘ Fin.castAdd m
  have hBG : B ∘ iG = b := by
    funext i
    apply Subtype.ext
    simp only [B, b, iG, Z, asVF, Function.comp_apply, appendAssign, Sum.elim_inl, Fin.append_left]
  have hBP : B ∘ iP = aP := by
    funext i
    apply Subtype.ext
    simp only [B, iP, Z, asVF, Function.comp_apply, appendAssign, Sum.elim_inl, Fin.append_right,
      Fin.append_left, z, aB]
  let j : Fin m ⊕ Fin q → Fin (p + (l + m)) ⊕ Fin (0 + q) :=
    Sum.map (Fin.natAdd p ∘ Fin.natAdd l) (Fin.natAdd 0)
  let ψ := φ.relabel (Sum.map j id)
  have hj : Z ∘ j = w := by
    funext i
    rcases i with i | i
    · simp only [Z, j, Sum.map_inl, Function.comp_apply, appendAssign, Sum.elim_inl,
        Fin.append_right, z]
    · simp only [Z, j, Sum.map_inr, Function.comp_apply, appendAssign, Sum.elim_inr,
        Fin.append_right, z]
  have hψ (a : Fin n → VF R.M) (r : VF R.M) :
      Holds R.ϖ ψ (Sum.elim (Subtype.val ∘ Z) (Sum.elim (vfTup (Fin.snoc a r)) Fin.elim0)) ↔
        eval a P ≠ 0 ∧ r = e a := by
    change Holds R.ϖ (φ.relabel _) _ ↔ _
    refine Formula.realize_relabel.trans ?_
    rw [Sum.elim_comp_map, Function.comp_id, show (Subtype.val ∘ Z) ∘ j = Subtype.val ∘ w from
      congrArg (Subtype.val ∘ ·) hj]
    exact hφM a r
  let dom := openOfPolynomial (generic π) iP (q := 0 + q)
  have hdom (a : Fin n → VF R.M) :
      Holds R.ϖ dom (Sum.elim (Subtype.val ∘ Z) (Sum.elim (vfTup a) Fin.elim0)) ↔ eval a P ≠ 0 := by
    simpa only [hBP, haP] using holds_openOfPolynomial ambientField R.ϖ _
      (generic π) iP B a (fun _ => rfl) (fun _ => rfl)
  have hψq : ψ.IsQF := isQF_relabel hφ _
  have hdq : dom.IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF.not
  have hgeom : Holds R.basePt (thetaGeometry dom ψ) Z :=
    R.holds_base_of_downward (thetaGeometry_downward hdq hψq) Z
      (holds_thetaGeometry_ambient R Z P e dom ψ hdom hψ he (fun a ha => (h56data a ha).1))
  have hnonzero : ∃ i, aP i ≠ 0 := by
    by_contra! ht
    apply hP
    rw [← haP, specPoly_generic]
    simp [ht]
  let β : LRVpt.Formula (Fin (p + (l + m)) ⊕ Fin (0 + q)) :=
    (nonzeroCoeffs l 0).relabel (Sum.elim (Sum.inl ∘ iP) Fin.elim0)
  have hβZ : Holds R.basePt β Z := by
    apply (holds_substructure_iff_of_isQF R.S.base R.mem (isQF_relabel (nonzeroCoeffs_qf l 0) _) Z).mpr
    apply Formula.realize_relabel.mpr
    exact (holds_nonzeroCoeffs ambientField R.ϖ _ (B ∘ iP) (fun _ => rfl)).mpr (hBP.symm ▸ hnonzero)
  let zK := E.symm ∘ z
  let ZK := appendAssign s zK
  have hZK : E ∘ ZK = Z := by
    change E ∘ appendAssign s zK = _
    rw [appendAssign_comp]
    have hzK : E ∘ zK = z := funext fun i => E.apply_symm_apply (z i)
    rw [hzK]
  have hzKs : IsSorted zK := (isSorted_embedding_iff E.symm.toEmbedding z).mpr hz
  have hvol := certified_open_and_volumes (generic ν) iG π hπ iP ψ pt hK hsat ZK (sorted_append hs hzKs)
    ((holds_equiv E β ZK).mp (hZK.symm ▸ hE.symm ▸ hβZ))
    ((holds_equiv E _ ZK).mp (hZK.symm ▸ hE.symm ▸ hgeom)) (by
      intro x hx H
      have hHx : Holds R.basePt (nestedGuard ψ) (Sum.elim Z (E ∘ x)) := by
        rw [← hZK, ← Sum.comp_elim]
        exact hE ▸ (holds_equiv E _ _).mpr H
      have h := cert_step_at_base hcode R (generic ν) iG Z hZ B (fun _ => rfl) P e he
        (hBG.symm ▸ fun a ha => (h56data a ha).2) ψ hψq hψ (E ∘ x)
        ((isSorted_embedding_iff E.toEmbedding x).mpr hx) hHx
      apply certified_equiv_back E hE
      rw [appendAssign_comp, hZK]
      exact h)
  apply CertifiedAt.of_append (s' := zK) ?_ hzKs hvol
  intro L b0 m0 b1 m1 H
  have hG' : Fin.append b0 b1 ∘ iG = b0 := funext fun i => Fin.append_left _ _ _
  simpa only [LocalBernstein, hG'] using H

end BernsteinCertificate

/-- The certificate part of Theorem 5.7. The explicit code in this proof supplies the fibre and
form identities for both unshifted and shifted data. -/
theorem thm57Cert_of (h56 : BernsteinCertificate.AmbientThm56) (hcode : BernCode) : Thm57Cert :=
  BernsteinCertificate.thm57Cert_of_generic_certified (BernsteinCertificate.generic_certified h56 hcode)

end SpecializingHK.PaperII.Section5
