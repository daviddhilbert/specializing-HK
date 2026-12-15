import SpecializingHK.PaperIII.Section4.Rel
import SpecializingHK.PaperIII.Section4.FiniteField
import SpecializingHK.PaperIII.Section4.PositivityAux1
import SpecializingHK.PaperIII.Section4.PositivityAux4
import SpecializingHK.PaperIII.Section4.PositivityAux3

/-!
# §4.5: the involution `*` and positivity (Proposition 4.17)

* `starFn`, `starKCC`: the involution `*` of `KCC` over a base, `Φ*(d) = Φ(-d)` in the phase
  variable; it preserves the normalized convolution (it is a ring isomorphism) and the functions
  invariant under `𝒪`, fixes `KRC`, and sends `exp(a)` to `exp(-a)`.
* `starIFn`: `Φ ↦ Φ*`, `Φ*(x) = Φ(x)^*`, on `fn(A, KCC)` (`starIFn_valueKCC`).
* On `𝐊^exp_D` the involution is `KR.star`, `[Y → D, g]^* = [Y → D, -g]` (`KRings.lean`); the
  finite-field realizations are in `FiniteField.lean`.
* **Proposition 4.17** (`proposition_4_17_1`, `_2`, `_3`).
* The example after Proposition 4.17 is in `PositivityExample.lean`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language Polynomial
open AlgebraicGeometry CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecializingHK.PaperI.Section2
open FourierSection2
open FourierSection3.Bdd (IFn IRep irepO integralIFn innerIFn FnOmega fnVOIdeal KCC toKCC kccExp)
open FourierSection4.Bdd (valueKCC mulIFn)

namespace SpecializingHK.PaperIII.Section4

/-! ### The involution `*` on `KCC` and on `fn(A, KCC)` -/

section Star

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (S : FourierSection2.Setting M)

section ScalarStar

open FourierSection3.Bdd
open DiamondIntegral.Section2

private theorem phaseMatrix_mem (i j : Fin 1) :
    ((-1 : Matrix (Fin 1) (Fin 1) (VF M)) i j).val ∈ (S.C.base : Set M) := by
  rw [Subsingleton.elim j i]
  simpa using S.neg_one_mem_base

private theorem phaseMatrix_det : (-1 : Matrix (Fin 1) (Fin 1) (VF M)).det = -1 := by
  rw [Matrix.det_fin_one]
  simp

private theorem phaseMatrix_mulVec (x : Fin 1 → VF M) :
    (-1 : Matrix (Fin 1) (Fin 1) (VF M)).mulVec x = -x := by
  rw [Matrix.neg_mulVec, Matrix.one_mulVec]

private def reflectPhase (f : S.Fun 1) : S.Fun 1 :=
  Setting.Fun.affine S (-1 : Matrix (Fin 1) (Fin 1) (VF M)) (phaseMatrix_mem S)
    (by rw [phaseMatrix_det]; exact neg_ne_zero.mpr one_ne_zero) 0 (fun _ => S.zero_mem_base) f

private theorem reflectPhase_value (f : S.Fun 1) (x : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value S (reflectPhase S f) x) (Setting.Fun.value S f (-x)) :=
  Setting.Fun.affine_value _ _ _ _ _ f (-x) x (by rw [phaseMatrix_mulVec, add_zero, neg_neg])

private theorem negPoint_definable {A B : Set M} (x : Fin 1 → VF M)
    (h : Bounded.adjoinPt A x ⊆ B) : ∀ b ∈ Bounded.adjoinPt A (-x), B.Definable₁ LRV {b} :=
  adjoinPt_definable ((Bounded.subset_adjoinPt A x).trans h) (-x)
    (fun i => vf_neg_mem_closure (mem_closure_of_mem (h (coord_mem_adjoinPt x i))))

private theorem reflectPhase_inv {W : Set (VF M)} (f : S.Fun 1) (hf : Inv S W f) :
    Inv S W (reflectPhase S f) := by
  intro x y hxy
  have hv := hf (-y) (-x) (by simpa only [Pi.neg_apply, neg_sub_neg] using hxy)
  exact ((reflectPhase_value S f x).trans hv.symm
    (negPoint_definable x Set.subset_union_left)).trans (reflectPhase_value S f y).symm
    (negPoint_definable y Set.subset_union_right)

/-- `Φ ↦ (d ↦ Φ(-d))` on `fn^b(Ω)`, through Fourier-ACVF's `Fun.affine` with `x ↦ -x`. -/
def starFnFun (f : FnOmega S) : FnOmega S :=
  ⟨Setting.Fun.affine S (-1 : Matrix (Fin 1) (Fin 1) (DiamondIntegral.Section2.VF M))
      (phaseMatrix_mem S) (by rw [phaseMatrix_det]; exact neg_ne_zero.mpr one_ne_zero) 0
      (fun _ => S.zero_mem_base) f.1, reflectPhase_inv S f.1 f.2⟩

private theorem reflectPhase_involutive (f : S.Fun 1) :
    reflectPhase S (reflectPhase S f) = f := by
  refine Setting.Fun.ext fun x => Agr.eq ?_
  have h := reflectPhase_value S f (-x)
  rw [neg_neg] at h
  exact (reflectPhase_value S (reflectPhase S f) x).trans h
    (negPoint_definable x Set.subset_union_left)

private theorem reflectPhase_add (f g : S.Fun 1) :
    reflectPhase S (f + g) = reflectPhase S f + reflectPhase S g := by
  refine Setting.Fun.ext fun x => Agr.eq_of_def (reflectPhase_value S (f + g) x) ?_
    (negPoint_definable x subset_rfl)
  rw [Setting.Fun.value_add, Setting.Fun.value_add]
  exact (reflectPhase_value S f x).add (reflectPhase_value S g x)

private theorem reflectPhase_smul (c : FourierSection3.Bdd.KR S) (f : S.Fun 1) :
    reflectPhase S (c • f) = c • reflectPhase S f := by
  refine Setting.Fun.ext fun x => Agr.eq_of_def (reflectPhase_value S (c • f) x) ?_
    (negPoint_definable x subset_rfl)
  rw [smul_value, smul_value]
  exact (Agr.scalar _ _ c).mul (reflectPhase_value S f x)

private theorem reflectPhase_integral (f : S.Fun 1) :
    Setting.Fun.integral S (reflectPhase S f) = Setting.Fun.integral S f := by
  rw [reflectPhase, Setting.Fun.integral_affine,
    Setting.jac_congr (phaseMatrix_det (M := M))
      (hc0' := neg_ne_zero.mpr one_ne_zero) (hcS' := S.neg_one_mem_base),
    jac_neg_one, one_mul]

private theorem reflectPhase_convIntegrand (f g : S.Fun 1) (a x : Fin 1 → VF M) :
    Agr S.hc
      (Setting.Fun.value S (shearFun S (prodFun S (reflectPhase S g) (reflectPhase S f))) (pt2 a x))
      (Setting.Fun.value S (shearFun S (prodFun S g f)) (pt2 (-a) (-x))) := by
  let Y := Bounded.adjoinPt (S.C.base : Set M) (pt2 a x)
  have hbase : (S.C.base : Set M) ⊆ cl Y := fun _ hb => subset_cl Y (Or.inl hb)
  have ha : (a 0).val ∈ cl Y := subset_cl Y (mem_adjoinPt_pt2_left a x)
  have hx : (x 0).val ∈ cl Y := subset_cl Y (mem_adjoinPt_pt2_right a x)
  have hsub : ((a - x) 0).val ∈ cl Y := vf_sub_mem_closure' ha hx
  have hpt (p q : Fin 1 → VF M) (hp : (p 0).val ∈ cl Y) (hq : (q 0).val ∈ cl Y) :
      Bounded.adjoinPt (S.C.base : Set M) (pt2 p q) ⊆ cl Y :=
    adjoinPt_sub_cl hbase _ (pt2_closure hp hq)
  have hsingle (p : Fin 1 → VF M) (hp : (p 0).val ∈ cl Y) :
      Bounded.adjoinPt (S.C.base : Set M) p ⊆ cl Y :=
    adjoinPt_sub_cl hbase _ (fun i => Subsingleton.elim (0 : Fin 1) i ▸ hp)
  have hneg : (-a) - (-x) = -(a - x) := by
    funext i
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  have left := convIntegrand_value (reflectPhase S f) (reflectPhase S g) a x
  have right := convIntegrand_value f g (-a) (-x)
  rw [hneg] at right
  have hL := hpt (a - x) x hsub hx
  have hR := hpt (-(a - x)) (-x) (vf_neg_mem_closure hsub) (vf_neg_mem_closure hx)
  have hX := hpt (-a) (-x) (vf_neg_mem_closure ha) (vf_neg_mem_closure hx)
  refine agr_via Y (subset_cl Y) hX Set.subset_union_left ?_
  rw [left.bc_eq (subset_cl Y) hL, right.bc_eq hX hR, map_mul, map_mul,
    baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC,
    baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC]
  rw [(reflectPhase_value S g (a - x)).bc_eq (hsingle _ hsub) (hsingle _ (vf_neg_mem_closure hsub)),
    (reflectPhase_value S f x).bc_eq (hsingle _ hx) (hsingle _ (vf_neg_mem_closure hx))]

private theorem reflectPhase_conv (f g : S.Fun 1) :
    reflectPhase S (convFun S f g) = convFun S (reflectPhase S f) (reflectPhase S g) := by
  refine Setting.Fun.ext fun a => Agr.eq_of_def (reflectPhase_value S (convFun S f g) a) ?_
    (negPoint_definable a subset_rfl)
  let F := shearFun S (prodFun S g f)
  let F' := shearFun S (prodFun S (reflectPhase S g) (reflectPhase S f))
  let T := ext0 S (pt2 a (-a))
  have ha : ((ext0 S a).C.base : Set M) ⊆ T.C.base := extendVF_mono_left S.reduce a (-a)
  have hna : ((ext0 S (-a)).C.base : Set M) ⊆ T.C.base := extendVF_mono_right S.reduce a (-a)
  have hslice : funBc (ext0 S a) T ha (Setting.Fun.slice S.reduce a F') =
      reflectPhase T (funBc (ext0 S (-a)) T hna (Setting.Fun.slice S.reduce (-a) F)) := by
    refine Setting.Fun.ext fun x => Agr.eq_of_def ?_ (reflectPhase_value T _ x)
      (negPoint_definable x subset_rfl)
    rw [funBc_value, funBc_value]
    apply Agr.mono
    exact ((slice_agr F' a x).trans_sub (reflectPhase_convIntegrand S f g a x)
      ((S.reduce.adjoinPt_append_subset a x).trans Set.subset_union_left)).trans_sub
        (slice_agr F (-a) (-x)).symm
        ((S.reduce.adjoinPt_append_subset (-a) (-x)).trans Set.subset_union_right)
  have hint := congrArg (Setting.Fun.integral T) hslice
  rw [reflectPhase_integral, funBc_integral, funBc_integral] at hint
  change Agr S.hc (Setting.Fun.value S (Setting.Fun.pint S F') a)
    (Setting.Fun.value S (Setting.Fun.pint S F) (-a))
  have h := (pint_agr_slice F' a).bc_eq ((adjoinPt_subset_ext0 S a).trans ha) ha
  have hn := (pint_agr_slice F (-a)).bc_eq ((adjoinPt_subset_ext0 S (-a)).trans hna) hna
  exact agr_of_bc_eq _ _ (jointBase_definable S a (-a)) (h.trans (hint.trans hn.symm))

private theorem reflectPhase_starFun (f g : S.Fun 1) :
    reflectPhase S (starFun S f g) = starFun S (reflectPhase S f) (reflectPhase S g) := by
  simp only [starFun, reflectPhase_smul, reflectPhase_conv]

/-- **The involution `*` of `fn^b(Ω)`**: `Φ*(d) = Φ(-d)`; it preserves the normalized
convolution. -/
def starFn : FnOmega S ≃+* FnOmega S where
  toFun := starFnFun S
  invFun := starFnFun S
  left_inv := fun f => Subtype.ext (reflectPhase_involutive S f.1)
  right_inv := fun f => Subtype.ext (reflectPhase_involutive S f.1)
  map_mul' := fun f g => Subtype.ext (reflectPhase_starFun S f.1 g.1)
  map_add' := fun f g => Subtype.ext (reflectPhase_add S f.1 g.1)

/-- The value of `Φ*` at `-x` is the value of `Φ` at `x` (over the base with both points). -/
theorem starFn_value (f : FnOmega S) (x y : Fin 1 → DiamondIntegral.Section2.VF M)
    (hxy : y = -x) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M)
        (Bounded.subset_pairBase_left (S.C.base : Set M) y x)
        (Setting.Fun.value S (starFn S f).1 y) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M)
        (Bounded.subset_pairBase_right (S.C.base : Set M) y x) (Setting.Fun.value S f.1 x) := by
  subst y
  have h := reflectPhase_value S f.1 (-x)
  rw [neg_neg] at h
  exact h

/-- `*` preserves the functions invariant under `𝒪`. -/
theorem starFn_mem_fnVOIdeal (f : FnOmega S) : starFn S f ∈ fnVOIdeal S ↔ f ∈ fnVOIdeal S := by
  change Inv S ooSet (reflectPhase S f.1) ↔ Inv S ooSet f.1
  refine ⟨fun h => ?_, reflectPhase_inv S f.1⟩
  simpa only [reflectPhase_involutive] using reflectPhase_inv S _ h

/-- **The involution `*` of `KCC`.** -/
def starKCC : KCC S ≃+* KCC S :=
  Ideal.quotientEquiv (fnVOIdeal S) (fnVOIdeal S) (starFn S) (by
    ext f
    rw [Ideal.mem_map_iff_of_surjective (↑(starFn S) : FnOmega S →+* FnOmega S) (starFn S).surjective]
    constructor
    · intro hf
      refine ⟨starFn S f, (starFn_mem_fnVOIdeal S f).2 hf, ?_⟩
      exact (starFn S).left_inv f
    · rintro ⟨g, hg, rfl⟩
      exact (starFn_mem_fnVOIdeal S g).2 hg)

theorem starKCC_mk (f : FnOmega S) :
    starKCC S (Ideal.Quotient.mk (fnVOIdeal S) f) = Ideal.Quotient.mk (fnVOIdeal S) (starFn S f) :=
  rfl

theorem starKCC_starKCC (x : KCC S) : starKCC S (starKCC S x) = x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [starKCC_mk, starKCC_mk]
  exact congrArg (Ideal.Quotient.mk (fnVOIdeal S)) ((starFn S).left_inv f)

private theorem reflectPhase_ecFun (a : VF M) (ha : a.val ∈ (S.C.base : Set M)) :
    reflectPhase S (ecFun S a ha) = ecFun S (-a) (neg_mem_base ha) := by
  refine Setting.Fun.ext fun x => Agr.eq_of_def (reflectPhase_value S (ecFun S a ha) x) ?_
    (negPoint_definable x subset_rfl)
  have hneg : (-x) 0 - a = -(x 0 - -a) := by simp only [Pi.neg_apply]; ring
  have hiff : (-x) 0 - a ∈ mmSet ↔ x 0 - -a ∈ mmSet := by
    rw [hneg]
    exact ⟨fun h => by simpa using neg_mem_mmSet h, neg_mem_mmSet⟩
  by_cases hx : x 0 - -a ∈ mmSet
  · rw [ecFun_value_mem _ _ _ hx, ecFun_value_mem _ _ _ (hiff.mpr hx)]
    exact Agr.one
  · rw [ecFun_value_not_mem _ _ _ hx, ecFun_value_not_mem _ _ _ (fun h => hx (hiff.mp h))]
    exact Agr.zero

/-- `*` fixes `KRC ⊆ KCC`. -/
theorem starKCC_toKCC (x : FourierSection3.Bdd.KR S) : starKCC S (toKCC S x) = toKCC S x := by
  change starKCC S (Ideal.Quotient.mk (fnVOIdeal S) _) = Ideal.Quotient.mk (fnVOIdeal S) _
  rw [starKCC_mk]
  apply congrArg (Ideal.Quotient.mk (fnVOIdeal S))
  apply Subtype.ext
  change reflectPhase S (x • mmFun S) = x • mmFun S
  rw [reflectPhase_smul, ← ecFun_zero (S := S), reflectPhase_ecFun]
  simp

/-- `exp(a)^* = exp(-a)`. -/
theorem starKCC_exp (a : DiamondIntegral.Section2.VF M) (ha : a.val ∈ (S.C.base : Set M)) :
    starKCC S (kccExp S a ha) = kccExp S (-a) (neg_mem_base ha) := by
  rw [kccExp, kccExp, starKCC_mk]
  exact congrArg (Ideal.Quotient.mk (fnVOIdeal S)) (Subtype.ext (reflectPhase_ecFun S a ha))

end ScalarStar

/-- The matrix `diag(-1, 1, …, 1)` on `VF^{1+n}` (phase variable first). -/
def negFirst (n : ℕ) : Matrix (Fin (1 + n)) (Fin (1 + n)) (DiamondIntegral.Section2.VF M) :=
  Matrix.diagonal (Fin.append (fun _ : Fin 1 => (-1 : DiamondIntegral.Section2.VF M)) fun _ => 1)

open DiamondIntegral.Section2 FourierSection3.Bdd FourierSection4.Bdd
open scoped Matrix

private theorem negFirst_coeff_mem {n : ℕ} (i : Fin (1 + n)) :
    (Fin.append (fun _ : Fin 1 => (-1 : VF M)) (fun _ : Fin n => 1) i).val ∈
      (S.C.base : Set M) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using S.neg_one_mem_base
  · simpa only [Fin.append_right] using S.one_mem_base

/-- The entries of the phase negation matrix belong to the base. -/
theorem negFirst_mem {n : ℕ} (i j : Fin (1 + n)) :
    (negFirst (M := M) n i j).val ∈ (S.C.base : Set M) := by
  by_cases h : i = j
  · subst j
    simpa only [negFirst, Matrix.diagonal_apply_eq] using negFirst_coeff_mem S i
  · simpa only [negFirst, Matrix.diagonal_apply_ne _ h] using S.zero_mem_base

/-- The determinant of the phase negation matrix is nonzero. -/
theorem negFirst_det_ne (n : ℕ) : (negFirst (M := M) n).det ≠ 0 := by
  simp [negFirst, Matrix.det_diagonal, Fin.prod_univ_add]

/-- Multiplication by the phase negation matrix negates the first coordinate. -/
theorem negFirst_mulVec {n : ℕ} (d : Fin 1 → VF M) (x : Fin n → VF M) :
    negFirst n *ᵥ Fin.append d x = Fin.append (-d) x := by
  funext i
  rw [negFirst, Matrix.mulVec_diagonal]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

private theorem negFirst_affine_value {n : ℕ} (F : S.Fun (1 + n))
    (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Agr S.hc
      (Setting.Fun.value S
        (Setting.Fun.affine S (negFirst n) (negFirst_mem S) (negFirst_det_ne n) 0 (zero_vec_mem S) F)
        (Fin.append d x))
      (Setting.Fun.value S F (Fin.append (-d) x)) := by
  exact Setting.Fun.affine_value _ _ _ _ _ _ _ _ (by rw [add_zero, negFirst_mulVec, neg_neg])

/-- `(d, x) ↦ F(-d, x)` on representatives. -/
def starIRep {n : ℕ} (F : IRep S n) : IRep S n :=
  ⟨Setting.Fun.affine S (negFirst n) (by exact negFirst_mem S) (by exact negFirst_det_ne n)
      0 (by exact zero_vec_mem S) F.1, by
    refine firstInv_of_negPhaseValue S (fun a ha => ?_) F.2 (negFirst_affine_value S F.1)
    simpa only [mem_mmSet_iff_v, Valuation.map_neg] using ha⟩

/-- At each point the starred representative agrees with the original at the negated phase. -/
theorem starIRep_value {n : ℕ} (F : IRep S n) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (starIRep S F).1 (Fin.append d x))
      (Setting.Fun.value S F.1 (Fin.append (-d) x)) :=
  negFirst_affine_value S F.1 d x

/-- Transporting the objects in a representative by phase negation gives the starred function. -/
theorem starIRep_phaseNeg {n : ℕ} (F : IRep S n) :
    (starIRep S F).1 = Bounded.Fn.push S.hc (ModelValueGroup M) (phaseNegTransport S n) F.1 := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨d, x, rfl⟩ := exists_append p
  have h := Bounded.Fn.push_value S.hc (ModelValueGroup M) (phaseNegTransport S n) F.1
    (Fin.append d x)
  change Agr S.hc
    (Setting.Fun.value S (Bounded.Fn.push S.hc (ModelValueGroup M) (phaseNegTransport S n) F.1)
      (Fin.append d x))
    (Setting.Fun.value S F.1 ((phaseNegTransport S n).pt (Fin.append d x))) at h
  rw [phaseNegTransport_pt_append] at h
  exact Agr.eq ((starIRep_value S F d x).trans h.symm
    (fun b hb => (append_neg_definable S d x b hb).mono Set.subset_union_left))

/-- **`Φ ↦ Φ*`** on `fn(VFⁿ, KCC)`. -/
def starIFn {n : ℕ} : IFn S n →ₗ[FourierSection3.Bdd.KR S] IFn S n :=
  Submodule.mapQ (irepO S n) (irepO S n)
    { toFun := starIRep S
      map_add' := by
        intro F H
        refine Subtype.ext (Setting.Fun.ext fun p => ?_)
        obtain ⟨d, x, rfl⟩ := exists_append p
        change Setting.Fun.value S (starIRep S (F + H)).1 (Fin.append d x) =
          Setting.Fun.value S ((starIRep S F).1 + (starIRep S H).1) (Fin.append d x)
        rw [Setting.Fun.value_add]
        have h := starIRep_value S (F + H) d x
        change Agr S.hc _ (Setting.Fun.value S (F.1 + H.1) (Fin.append (-d) x)) at h
        rw [Setting.Fun.value_add] at h
        exact Agr.eq (h.trans ((starIRep_value S F d x).add (starIRep_value S H d x)).symm
          (fun b hb => (append_neg_definable S d x b hb).mono Set.subset_union_left))
      map_smul' := by
        intro c F
        refine Subtype.ext (Setting.Fun.ext fun p => ?_)
        obtain ⟨d, x, rfl⟩ := exists_append p
        change Setting.Fun.value S (starIRep S (c • F)).1 (Fin.append d x) =
          Setting.Fun.value S (c • (starIRep S F).1) (Fin.append d x)
        rw [Setting.Fun.smul_value]
        have h := starIRep_value S (c • F) d x
        change Agr S.hc _ (Setting.Fun.value S (c • F.1) (Fin.append (-d) x)) at h
        rw [Setting.Fun.smul_value] at h
        exact Agr.eq (h.trans ((Agr.scalar _ _ c).mul (starIRep_value S F d x)).symm
          (fun b hb => (append_neg_definable S d x b hb).mono Set.subset_union_left)) } (by
    intro F hF
    change FirstInv S ooSet (starIRep S F).1
    refine firstInv_of_negPhaseValue S (fun a ha => ?_) hF (negFirst_affine_value S F.1)
    simpa only [mem_ooSet_iff_v, Valuation.map_neg] using ha)

/-- The involution on the quotient is induced by negating the phase of a representative. -/
theorem starIFn_mk {n : ℕ} (F : IRep S n) :
    starIFn S (Submodule.Quotient.mk F) = Submodule.Quotient.mk (starIRep S F) := rfl

private theorem lastSlice_starIRep {n : ℕ} (F : IRep S n) (x : Fin n → VF M) :
    lastSlice S (starIRep S F).1 x =
      (starFn (ext0 S x) ⟨lastSlice S F.1 x, (firstInv_iff_lastSlice mmSet F.1).mp F.2 x⟩).1 := by
  refine lastSlice_eq_of_agr _ x _ fun d => ?_
  have h₁ := starIRep_value S F d x
  have h₂ := (lastSlice_value F.1 x (-d)).symm
  have h₃ := starFn_value (ext0 S x)
    ⟨lastSlice S F.1 x, (firstInv_iff_lastSlice mmSet F.1).mp F.2 x⟩ (-d) d (by simp)
  refine (h₁.trans_sub h₂ (fun b hb => Or.inr (adjoinPt_append_dx x (-d) hb))).trans
    (Agr.symm h₃) ?_
  refine adjoinPt_definable (fun b hb => Or.inr (Or.inl hb)) _ (fun i => ?_)
  simp only [Pi.neg_apply]
  exact vf_neg_mem_closure (mem_closure_of_mem (Or.inr (Or.inr ⟨i, rfl⟩)))

/-- **`Φ*(x) = Φ(x)^*`.** -/
theorem starIFn_valueKCC {n : ℕ} (f : IFn S n) (x : Fin n → DiamondIntegral.Section2.VF M) :
    valueKCC (starIFn S f) x = starKCC _ (valueKCC f x) := by
  induction f using Submodule.Quotient.induction_on with
  | _ F =>
    rw [starIFn_mk, valueKCC_mk, valueKCC_mk, kccAt, kccAt, starKCC_mk]
    exact congrArg (Ideal.Quotient.mk (fnVOIdeal (ext0 S x)))
      (Subtype.ext (lastSlice_starIRep S F x))

/-- Negating the phase twice fixes a function with values in the exponential ring. -/
theorem starIFn_starIFn {n : ℕ} (f : IFn S n) : starIFn S (starIFn S f) = f := by
  refine ifn_ext fun x => ?_
  rw [starIFn_valueKCC, starIFn_valueKCC, starKCC_starKCC]

/-- Negation of the phase preserves the product given by normalized convolution. -/
theorem starIFn_mulIFn {n : ℕ} (f g : IFn S n) :
    starIFn S (mulIFn S n f g) = mulIFn S n (starIFn S f) (starIFn S g) := by
  refine ifn_ext fun x => ?_
  rw [starIFn_valueKCC, valueKCC_mulIFn, map_mul, valueKCC_mulIFn,
    starIFn_valueKCC, starIFn_valueKCC]

end Star

/-! ### Proposition 4.17 -/

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- A box that works for a function also works for its involution, and the relative realizations
are related by phase negation. -/
theorem muExpRel_star {m : ℕ} (f : IFn L.SetK m) (B : Box m) (h : L.Works f B) :
    ∃ hs : L.Works (starIFn L.SetK f) B,
      L.muExpRel (starIFn L.SetK f) B hs = KR.star _ (L.muExpRel f B h) := by
  let d := h.some
  let ds : L.WorkData (starIFn L.SetK f) B :=
    { F := starIRep L.SetK d.F
      hF := by rw [← starIFn_mk, d.hF]
      R := Bounded.Rep.push (phaseNegTransport L.SetK m) d.R
      hR := by rw [starIRep_phaseNeg, d.hR]; rfl
      lΦ := d.lΦ
      HΦ := d.HΦ
      hΦ := d.hΦ
      hl := d.hl
      hH := d.hH
      l' := d.l'
      N := d.N
      works := L.worksB_phaseNeg d.R _ d.l' d.N d.works }
  refine ⟨⟨ds⟩, ?_⟩
  rw [L.proposition_4_15_1_indep _ B _ ds, L.proposition_4_15_1_indep f B h d]
  exact L.muExpRelOf_phaseNeg d.R B d.lΦ d.HΦ d.hΦ d.hl d.hH d.l' d.N

/-- **Proposition 4.17 (1).** Let `Φ ∈ fn(A, KCC)` over `K`, `A ⊆ VF^m`, let `(l_A, H_A)` work for
`Φ`, and `Z = μ^exp_{/D_A}(Φ)`. Then `(l_A, H_A)` works for `Φ^*` and `ΦΦ^*`,
`μ^exp_{/D_A}(Φ^*) = Z^*`, `μ^exp_{/D_A}(ΦΦ^*) = Z Z^*`, and
`μ^exp_K(∫_A ΦΦ^*) = 𝕃^{m(1/2 - H_A)} π_!(Z Z^*)`. -/
theorem proposition_4_17_1 {m : ℕ} (f : IFn L.SetK m) (lA HA : ℤ) (hA : lA < HA)
    (h : L.Works f (Box.const m lA HA hA)) :
    ∃ (hs : L.Works (starIFn L.SetK f) (Box.const m lA HA hA))
      (hp : L.Works (mulIFn L.SetK m f (starIFn L.SetK f)) (Box.const m lA HA hA)),
      L.muExpRel (starIFn L.SetK f) _ hs = KR.star _ (L.muExpRel f _ h) ∧
      L.muExpRel (mulIFn L.SetK m f (starIFn L.SetK f)) _ hp =
        L.muExpRel f _ h * KR.star _ (L.muExpRel f _ h) ∧
      L.muExpK (integralIFn L.SetK m (mulIFn L.SetK m f (starIFn L.SetK f))) =
        KL _ true ((m : ℚ) * (1 / 2 - HA)) *
          KR.pi _ (L.muExpRel f _ h * KR.star _ (L.muExpRel f _ h)) := by
  obtain ⟨hs, hstar⟩ := L.muExpRel_star f _ h
  obtain ⟨hp, hproduct⟩ := (L.proposition_4_15_2 f (starIFn L.SetK f) _ h hs).2
  rw [hstar] at hproduct
  refine ⟨hs, hp, hstar, hproduct, ?_⟩
  rw [L.proposition_4_15_3_integral _ lA HA hA hp, hproduct]

/-- **Proposition 4.17 (2).** On models over `R` of `Z = μ^exp_{/D_A}(Φ)` and of
`μ^exp_K(∫_A ΦΦ^*)`, after enlarging `R` and inverting one nonzero element, for every ring
homomorphism `φ : R → 𝔽_q` and every nontrivial additive character `ψ` of `𝔽_q`,
`T_{q,ψ}(μ^exp_K(∫_A ΦΦ^*)) = q^{m(1/2 - H_A)} ∑_{y ∈ D_A(𝔽_q)} |T_{q,ψ}(Z)(y)|^2 ≥ 0`. -/
theorem proposition_4_17_2 {m : ℕ} (f : IFn L.SetK m) (lA HA : ℤ) (hA : lA < HA)
    (h : L.Works f (Box.const m lA HA hA)) {R : Subring k}
    (XZ : ExpModel R (Box.const m lA HA hA).dim) (hXZ : XZ.cls = L.muExpRel f _ h)
    (XI : ExpModel R 0)
    (hXI : XI.cls = L.muExpK (integralIFn L.SetK m (mulIFn L.SetK m f (starIFn L.SetK f)))) :
    ∃ (s : Finset k) (g : Subring.extend R s), g ≠ 0 ∧
      ∀ (F : Type) [Field F] [Fintype F] (φ : Subring.extend R s →+* F), φ g ≠ 0 →
        ∀ ψ : AddChar F ℂ, ψ ≠ 1 →
          XI.T (φ.comp (Subring.inclusion (Subring.le_extend R s))) ψ Fin.elim0 =
            (((Fintype.card F : ℝ) ^ ((m : ℝ) * (1 / 2 - HA)) *
              ∑ y : Fin (Box.const m lA HA hA).dim → F,
                Complex.normSq (XZ.T (φ.comp (Subring.inclusion (Subring.le_extend R s))) ψ y) :
              ℝ) : ℂ) ∧
          0 ≤ (Fintype.card F : ℝ) ^ ((m : ℝ) * (1 / 2 - HA)) *
              ∑ y : Fin (Box.const m lA HA hA).dim → F,
                Complex.normSq (XZ.T (φ.comp (Subring.inclusion (Subring.le_extend R s))) ψ y) := by
  classical
  obtain ⟨_, _, _, _, hI⟩ := L.proposition_4_17_1 f lA HA hA h
  let r : ℚ := (m : ℚ) * (1 / 2 - HA)
  let Y := (ExpModel.lPow r : ExpModel R 0).mul (XZ.mul XZ.star).pi
  have hY : XI.cls = Y.cls := by
    dsimp only [Y]
    rw [hXI, hI, ExpModel.cls_mul, ExpModel.cls_lPow, ExpModel.cls_pi,
      ExpModel.cls_mul, ExpModel.cls_star, hXZ]
  obtain ⟨s, g, hg, hT⟩ := XI.T_eq_of_cls_eq Y hY
  refine ⟨s, g, hg, fun F _ _ φ hφ ψ hψ => ⟨?_, ?_⟩⟩
  · rw [hT F φ hφ ψ hψ Fin.elim0]
    dsimp only [Y]
    rw [ExpModel.T_mul, ExpModel.T_lPow, ExpModel.T_pi]
    have hr : (r : ℝ) = (m : ℝ) * (1 / 2 - HA) := by norm_num [r]
    rw [hr, Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    rw [ExpModel.T_mul, ExpModel.T_star, Complex.mul_conj]
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

open Classical in
/-- **Proposition 4.17 (3).** In the situation of Proposition 4.15 (3) (`f ∈ fn(C, KCC)`,
`C ⊆ VF^{m'} × VF^m`, the variables of `B` first), with `Z = μ^exp_{/D_B × D_A}(f)`:
* the box works for `f^*`, `μ^exp(f^*) = Z^*`, `∫_A ff^*` works with the box of `B`, and
  `μ^exp_{/D_B}(∫_A ff^*) = 𝕃^{m(1/2 - H_A)} (pr_{D_B})_!(Z Z^*)`;
* on models over `R` (one model for the whole family), after enlarging `R` and inverting one
  nonzero element, at every `b ∈ D_B(𝔽_q)`,
  `T_{q,ψ}(μ^exp_{/D_B}(∫_A ff^*))(b) = q^{m(1/2 - H_A)} ∑_{y ∈ D_A(𝔽_q)} |T_{q,ψ}(Z)(b, y)|^2`. -/
theorem proposition_4_17_3 {m m' : ℕ} (f : IFn L.SetK (m' + m)) (BB : Box m') (lA HA : ℤ)
    (hA : lA < HA) (h : L.Works f (Box.append BB (Box.const m lA HA hA))) :
    (∃ (hs : L.Works (starIFn L.SetK f) (Box.append BB (Box.const m lA HA hA)))
      (hp : L.Works (innerIFn L.SetK m' m (mulIFn L.SetK (m' + m) f (starIFn L.SetK f))) BB),
      L.muExpRel (starIFn L.SetK f) _ hs = KR.star _ (L.muExpRel f _ h) ∧
      L.muExpRel (innerIFn L.SetK m' m (mulIFn L.SetK (m' + m) f (starIFn L.SetK f))) BB hp =
        KL _ true ((m : ℚ) * (1 / 2 - HA)) *
          KR.push (projFirst BB (Box.const m lA HA hA))
            (L.muExpRel f _ h * KR.star _ (L.muExpRel f _ h))) ∧
    ∀ (hp : L.Works (innerIFn L.SetK m' m (mulIFn L.SetK (m' + m) f (starIFn L.SetK f))) BB)
      {R : Subring k} (XZ : ExpModel R (Box.append BB (Box.const m lA HA hA)).dim)
      (hXZ : XZ.cls = L.muExpRel f _ h) (XI : ExpModel R BB.dim)
      (hXI : XI.cls =
        L.muExpRel (innerIFn L.SetK m' m (mulIFn L.SetK (m' + m) f (starIFn L.SetK f))) BB hp),
      ∃ (s : Finset k) (g : Subring.extend R s), g ≠ 0 ∧
        ∀ (F : Type) [Field F] [Fintype F] (φ : Subring.extend R s →+* F), φ g ≠ 0 →
          ∀ ψ : AddChar F ℂ, ψ ≠ 1 → ∀ b : Fin BB.dim → F,
            XI.T (φ.comp (Subring.inclusion (Subring.le_extend R s))) ψ b =
              (((Fintype.card F : ℝ) ^ ((m : ℝ) * (1 / 2 - HA)) *
                ∑ z : {z : Fin (Box.append BB (Box.const m lA HA hA)).dim → F //
                    ∀ c, z (Box.appendLeftIdx BB (Box.const m lA HA hA) c) = b c},
                  Complex.normSq
                    (XZ.T (φ.comp (Subring.inclusion (Subring.le_extend R s))) ψ z.1) : ℝ) : ℂ) := by
  let BA := Box.const m lA HA hA
  let B := Box.append BB BA
  let g := mulIFn L.SetK (m' + m) f (starIFn L.SetK f)
  obtain ⟨hs, hstar⟩ := L.muExpRel_star f B h
  obtain ⟨hprod, hmul⟩ := (L.proposition_4_15_2 f (starIFn L.SetK f) B h hs).2
  obtain ⟨hp, hI⟩ := L.proposition_4_15_3 g BB lA HA hA hprod
  rw [hmul, hstar] at hI
  refine ⟨⟨hs, hp, hstar, hI⟩, ?_⟩
  intro hp' R XZ hXZ XI hXI
  let r : ℚ := (m : ℚ) * (1 / 2 - HA)
  let i := Box.appendLeftIdx BB BA
  let Y := (ExpModel.lPow r : ExpModel R BB.dim).mul ((XZ.mul XZ.star).coordPush i)
  have hY : XI.cls = Y.cls := by
    dsimp only [Y]
    rw [hXI, hI, ExpModel.cls_mul, ExpModel.cls_lPow, ExpModel.cls_coordPush,
      ExpModel.cls_mul, ExpModel.cls_star, hXZ]
    rfl
  obtain ⟨s, g₀, hg₀, hT⟩ := XI.T_eq_of_cls_eq Y hY
  refine ⟨s, g₀, hg₀, fun F _ _ φ hφ ψ hψ b => ?_⟩
  rw [hT F φ hφ ψ hψ b]
  dsimp only [Y]
  rw [ExpModel.T_mul, ExpModel.T_lPow, ExpModel.T_coordPush]
  have hr : (r : ℝ) = (m : ℝ) * (1 / 2 - HA) := by norm_num [r]
  rw [hr, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  rw [ExpModel.T_mul, ExpModel.T_star, Complex.mul_conj]

end LaurentSetting

end SpecializingHK.PaperIII.Section4

end
