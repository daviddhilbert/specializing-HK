import SpecializingHK.PaperIII.Section3.SchwartzFamiliesAuxFourier

/-!
# Auxiliary proof of Proposition 3.6 (3) for definable families

Convolution in a subset of the variables (`proposition_3_6_3_families_aux`):
1. `shearTransport`: the `Bounded.Transport` realizing `FourierSection3.Bdd.shearN` over `T`.
2. `prodFun_signedRep` and `ifnConv_signedRep`: explicit `signedRep` representation of
   `ifnConv T (F_H) (F_G)` via `prodObj`, `shearTransport.push`, `permObj`, and `mulObj _ (closedUnitObjT T)`.
3. `shearCode`, `convPairCode`, `convPintCode`, `qConvCode`: uniform quantifier-free codes with
   parameters `c` realizing `ifnConv` with exact local fibre volumes.
4. `proposition_3_6_3_families_aux`: specializes `convIFn_mk` via `bridge_fixed_base_codes'` to
   `𝒪`-invariance of `Hfg_coeff - qConv_coeff`, expresses `qConv_coeff` as a `(1 + n)`-dimensional
   `dx`-integral via `integral_paramFibre_pint`, gets `n`-dimensional slice integrability via
   `integrable_slice_of_mmInv`, applies Fubini + `integral_dx1_mul_inv_qInvSqrt_eq_finsum`, and
   interchanges the finite character sum with the `dx`-integral.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section3 DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3.SchwartzFamiliesAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi fracIdeal add_mem_fracIdeal)
open SpecializingHK.PaperII.Section5.CertificateCodes
open SpecializingHK.PaperIII.Section3.SchwartzAux

/-! ### The shear transport and `ifnConv` on `signedRep` -/

section ShearTransport

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- List-iterated shear transport corresponding to `unaryL id 1 1`. -/
def shearTransportL (T : Setting M) {N : ℕ} :
    List (Fin N) → Bounded.Transport (M := M) (T.C.base : Set M) (N + N)
  | [] => Bounded.Transport.id
  | i :: l =>
      (T.unaryTransport (Fin.castAdd N i) (Fin.natAdd N i) (blk_ne i i)
        1 1 one_ne_zero T.one_mem_base T.one_mem_base).comp
        (shearTransportL T l)

/-- The shear transport corresponding to `FourierSection3.Bdd.shearN`. -/
def shearTransport (T : Setting M) {N : ℕ} :
    Bounded.Transport (M := M) (T.C.base : Set M) (N + N) :=
  shearTransportL T (List.finRange N)

theorem shearTransportL_pt (T : Setting M) {N : ℕ} (l : List (Fin N)) (p : Fin (N + N) → VF M) :
    (shearTransportL T l).pt p = ptL id (1 : VF M) 1 l p := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih => exact ih _

theorem shearTransport_pt (T : Setting M) {N : ℕ} (w v : Fin N → VF M) :
    (shearTransport T).pt (Fin.append w v) = Fin.append (w - v) v := by
  rw [shearTransport, shearTransportL_pt, ptL_shear]

theorem unaryL_shear_eq_push (T : Setting M) {N : ℕ} (l : List (Fin N)) (F : T.Fun (N + N)) :
    unaryL id (1 : VF M) 1 T one_ne_zero T.one_mem_base T.one_mem_base l F =
      Bounded.Fn.push T.hc (ModelValueGroup M) (shearTransportL T l) F := by
  induction l with
  | nil => exact (fn_push_id T.hc F).symm
  | cons i l ih =>
      rw [unaryL, Setting.Fun.unary, shearTransportL, fn_push_comp, ih]
      rfl

theorem shearN_eq_push (T : Setting M) {N : ℕ} (F : T.Fun (N + N)) :
    shearN T F = Bounded.Fn.push T.hc (ModelValueGroup M) (shearTransport T) F :=
  unaryL_shear_eq_push T (List.finRange N) F

/-- Product index equivalence `Fin (r₁ * r₂) ≃ Fin r₁ × Fin r₂`. -/
abbrev convIdx {r₁ r₂ : ℕ} (u : Fin (r₁ * r₂)) : Fin r₁ × Fin r₂ :=
  finProdFinEquiv.symm u

theorem prodFun_signedRep (T : Setting M) {n m r₁ r₂ : ℕ}
    (k₁ : Fin r₁ → ℕ) (ε₁ : Fin r₁ → ℤ) (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1)
    (X : (i : Fin r₁) → DiamondCategory.VFObject (T.C.base : Set M) (n + k₁ i))
    (k₂ : Fin r₂ → ℕ) (ε₂ : Fin r₂ → ℤ) (hε₂ : ∀ j, ε₂ j = 1 ∨ ε₂ j = -1)
    (Y : (j : Fin r₂) → DiamondCategory.VFObject (T.C.base : Set M) (m + k₂ j)) :
    prodFun T (Quotient.mk _ (signedRep k₁ ε₁ X)) (Quotient.mk _ (signedRep k₂ ε₂ Y)) =
      Quotient.mk _ (signedRep
        (fun u : Fin (r₁ * r₂) => k₁ (convIdx u).1 + k₂ (convIdx u).2)
        (fun u : Fin (r₁ * r₂) => ε₁ (convIdx u).1 * ε₂ (convIdx u).2)
        (fun u : Fin (r₁ * r₂) => prodObj T.hc (X (convIdx u).1) (Y (convIdx u).2))) := by
  have hεp (u : Fin (r₁ * r₂)) : ε₁ (convIdx u).1 * ε₂ (convIdx u).2 = 1 ∨
      ε₁ (convIdx u).1 * ε₂ (convIdx u).2 = -1 := by
    rcases hε₁ (convIdx u).1 with h1 | h1 <;> rcases hε₂ (convIdx u).2 with h2 | h2 <;>
      · rw [h1, h2]; norm_num
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨a, b, rfl⟩ := exists_append p
  rw [prodFun_value]
  change Bounded.baseChangeKRC T.hc (ModelValueGroup M) (adjoinPt_append_left a b)
      (((signedRep k₁ ε₁ X).pos.map fun Z => Bounded.valueAt T.hc (ModelValueGroup M) Z.2 a).sum -
        ((signedRep k₁ ε₁ X).neg.map fun Z => Bounded.valueAt T.hc (ModelValueGroup M) Z.2 a).sum) *
    Bounded.baseChangeKRC T.hc (ModelValueGroup M) (adjoinPt_append_right a b)
      (((signedRep k₂ ε₂ Y).pos.map fun Z => Bounded.valueAt T.hc (ModelValueGroup M) Z.2 b).sum -
        ((signedRep k₂ ε₂ Y).neg.map fun Z => Bounded.valueAt T.hc (ModelValueGroup M) Z.2 b).sum) =
    ((signedRep
        (fun u : Fin (r₁ * r₂) => k₁ (convIdx u).1 + k₂ (convIdx u).2)
        (fun u : Fin (r₁ * r₂) => ε₁ (convIdx u).1 * ε₂ (convIdx u).2)
        (fun u : Fin (r₁ * r₂) => prodObj T.hc (X (convIdx u).1) (Y (convIdx u).2))).pos.map fun Z =>
        Bounded.valueAt T.hc (ModelValueGroup M) Z.2 (Fin.append a b)).sum -
      ((signedRep
        (fun u : Fin (r₁ * r₂) => k₁ (convIdx u).1 + k₂ (convIdx u).2)
        (fun u : Fin (r₁ * r₂) => ε₁ (convIdx u).1 * ε₂ (convIdx u).2)
        (fun u : Fin (r₁ * r₂) => prodObj T.hc (X (convIdx u).1) (Y (convIdx u).2))).neg.map fun Z =>
        Bounded.valueAt T.hc (ModelValueGroup M) Z.2 (Fin.append a b)).sum
  rw [signedRep_sum k₁ ε₁ X hε₁, signedRep_sum k₂ ε₂ Y hε₂,
    signedRep_sum (fun u : Fin (r₁ * r₂) => k₁ (convIdx u).1 + k₂ (convIdx u).2)
      (fun u : Fin (r₁ * r₂) => ε₁ (convIdx u).1 * ε₂ (convIdx u).2)
      (fun u : Fin (r₁ * r₂) => prodObj T.hc (X (convIdx u).1) (Y (convIdx u).2)) hεp]
  rw [sum_finProdFinEquiv (f := fun ij : Fin r₁ × Fin r₂ =>
    ((ε₁ ij.1 * ε₂ ij.2 : ℤ) : _) *
      Bounded.valueAt T.hc (ModelValueGroup M) (prodObj T.hc (X ij.1) (Y ij.2)) (Fin.append a b))]
  simp only [map_sum, map_mul, map_intCast, valueAt_prodObj, Int.cast_mul]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem ifnConv_signedRep (T : Setting M) {n rH rG : ℕ}
    (kH : Fin rH → ℕ) (εH : Fin rH → ℤ) (hεH : ∀ i, εH i = 1 ∨ εH i = -1)
    (XH : (i : Fin rH) → DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + kH i))
    (kG : Fin rG → ℕ) (εG : Fin rG → ℤ) (hεG : ∀ j, εG j = 1 ∨ εG j = -1)
    (XG : (j : Fin rG) → DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + kG j)) :
    ifnConv T (Quotient.mk _ (signedRep kH εH XH)) (Quotient.mk _ (signedRep kG εG XG)) =
      Quotient.mk _ (signedRep
        (fun u : Fin (rG * rH) => ((1 + n) + (kG (convIdx u).1 + kH (convIdx u).2)) + 1)
        (fun u : Fin (rG * rH) => εG (convIdx u).1 * εH (convIdx u).2)
        (fun u : Fin (rG * rH) =>
          Bounded.mulObj T.hc
            (Bounded.permObj (finCongr (Nat.add_assoc (1 + n) (1 + n)
              (kG (convIdx u).1 + kH (convIdx u).2)))
              ((shearTransport T).push (kG (convIdx u).1 + kH (convIdx u).2)
                (prodObj T.hc (XG (convIdx u).1) (XH (convIdx u).2))))
            (closedUnitObjT T))) := by
  rw [ifnConv, convN, prodFun_signedRep T kG εG hεG XG kH εH hεH XH, shearN_eq_push]
  change HSMul.hSMul (α := KR T) (β := T.Fun (1 + n)) (qS T)
    (Setting.Fun.pint T (n := 1 + n) (m := 1 + n)
      (Quotient.mk _ (Bounded.Rep.push (shearTransport T)
        (signedRep (fun u : Fin (rG * rH) => kG (convIdx u).1 + kH (convIdx u).2)
          (fun u : Fin (rG * rH) => εG (convIdx u).1 * εH (convIdx u).2)
          (fun u : Fin (rG * rH) => prodObj T.hc (XG (convIdx u).1) (XH (convIdx u).2)))))) = _
  rw [push_signedRep]
  have hpint := pint_signedRep (S := (T.C.base : Set M))
    (n := 1 + n) (m := 1 + n)
    (fun u : Fin (rG * rH) => kG (convIdx u).1 + kH (convIdx u).2)
    (fun u : Fin (rG * rH) => εG (convIdx u).1 * εH (convIdx u).2)
    (fun u : Fin (rG * rH) =>
      (shearTransport T).push (kG (convIdx u).1 + kH (convIdx u).2)
        (prodObj T.hc (XG (convIdx u).1) (XH (convIdx u).2)))
  change HSMul.hSMul (α := KR T) (β := T.Fun (1 + n)) (qS T)
    (Quotient.mk _ (Bounded.Rep.pint (n := 1 + n) (m := 1 + n) _)) = _
  rw [hpint, ← mk_mulObj_closedUnitObjT T, mulObj_signedRep]

end ShearTransport

/-! ### Uniform quantifier-free codes for shear and convolution -/

section ShearCode

private abbrev ShearCtx (m N : ℕ) := (Fin m ⊕ Fin 0) ⊕ (Fin (N + N) ⊕ Fin 0)

/-- Identity parameter substitution `c ↦ c`. -/
def shearParamSubst (m : ℕ) : Fin m → LRVpt.Term (Fin m ⊕ Fin 0) :=
  fun i => Term.var (Sum.inl i)

/-- VF substitution sending `(c; w, v) ↦ (w - v, v)`. -/
def shearVFSubst (m N : ℕ) : Fin (N + N) → LRVpt.Term (ShearCtx m N) :=
  Fin.addCases
    (fun i => vfAddT' (Term.var (Sum.inr (Sum.inl (Fin.castAdd N i))))
      (vfNegT' (Term.var (Sum.inr (Sum.inl (Fin.natAdd N i))))))
    (fun i => Term.var (Sum.inr (Sum.inl (Fin.natAdd N i))))

/-- Uniform quantifier-free code for the sheared object `(w, v) ↦ X(w - v, v)`. -/
def shearCode {m N k : ℕ} (c : VFCode m 0 ((N + N) + k)) : VFCode m 0 ((N + N) + k) :=
  substTransportCode c (shearParamSubst m) (shearVFSubst m N)

theorem shearCode_isQF {m N k : ℕ} {c : VFCode m 0 ((N + N) + k)} (hcq : c.IsQF) :
    (shearCode c).IsQF :=
  substTransportCode_isQF hcq _ _

theorem shearCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (T : Setting M) {m N k : ℕ} (c₀ : Fin m → VF M)
    (X : DiamondCategory.VFObject (T.C.base : Set M) ((N + N) + k))
    (code : VFCode m 0 ((N + N) + k))
    (C : GammaGroundContext M) (hC : (T.C.base : Set M) ⊆ (C.real : Set M))
    (hcX : code.RealizesIn hc C.base ϖ (vfAssign c₀)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC X))) :
    (shearCode code).RealizesIn hc C.base ϖ (vfAssign c₀)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC ((shearTransport T).push k X))) := by
  let FM := ambientField (K := M)
  refine substTransportCode_realizesIn hc ϖ code (shearParamSubst m) (shearVFSubst m N)
    (shearTransport T) c₀ c₀ ?_ ?_ X C hC hcX
  · intro i
    simp [shearParamSubst, vfAssign]
  · intro wv i
    let w : Fin N → VF M := wv ∘ Fin.castAdd N
    let v : Fin N → VF M := wv ∘ Fin.natAdd N
    have hwv : Fin.append w v = wv := Fin.append_castAdd_natAdd (f := wv)
    rw [← hwv, shearTransport_pt]
    let s : ShearCtx m N → M :=
      Sum.elim (Sum.elim (FM.pack ∘ c₀) Fin.elim0)
               (Sum.elim (FM.pack ∘ Fin.append w v) Fin.elim0)
    have hassign :
        Sum.elim (vfAssign c₀) (Sum.elim (fun j => (Fin.append w v j).val) Fin.elim0) = s := by
      funext u
      rcases u with (j | j) | (j | j)
      · rfl
      · exact j.elim0
      · rfl
      · exact j.elim0
    rw [hassign]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [shearVFSubst, Fin.addCases_left, Fin.append_left, Pi.sub_apply]
      have hwj : (Term.var (Sum.inr (Sum.inl (Fin.castAdd N j))) : LRVpt.Term (ShearCtx m N)).realize
          (M := Pointed M ϖ) s = FM.pack (w j) := by
        simp [s, Term.realize_var, Fin.append_left]
      have hvj : (Term.var (Sum.inr (Sum.inl (Fin.natAdd N j))) : LRVpt.Term (ShearCtx m N)).realize
          (M := Pointed M ϖ) s = FM.pack (v j) := by
        simp only [s, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Function.comp_apply, Fin.append_right]
      have hneg := realize_vfNegT' FM.pack (fun a => (FM.neg a).symm) ϖ s _ _ hvj
      have hadd := realize_vfAddT' FM.pack (fun a b => (FM.add a b).symm) ϖ s _ _ _ _ hwj hneg
      rw [← sub_eq_add_neg] at hadd
      exact hadd
    · simp only [shearVFSubst, Fin.addCases_right, Fin.append_right, Term.realize_var, s,
        Sum.elim_inr, Sum.elim_inl, Function.comp_apply]
      rfl

theorem paramFibreCode_shearCode_volL {m N k : ℕ} (code : VFCode m 0 ((N + N) + k))
    (L : PointedLocalField) (c : Fin m → L.carrier)
    (w v : Fin N → L.carrier) :
    (paramFibreCode (shearCode code)).volL L (Fin.append c (Fin.append w v)) Fin.elim0 =
      (paramFibreCode code).volL L (Fin.append c (Fin.append (w - v) v)) Fin.elim0 := by
  let FL := SpecialTransformations.Section6.ConcreteValued.fieldInterpretation (vL L.carrier)
  refine paramFibreCode_substTransportCode_volL code (shearParamSubst m) (shearVFSubst m N) L
    c c (Fin.append w v) (Fin.append (w - v) v) ?_ ?_
  · intro i
    simp [shearParamSubst, PointedLocalField.assign, mixedAssign]
  · intro i
    let s : ShearCtx m N → L.K :=
      Sum.elim (Sum.elim (FL.pack ∘ c) Fin.elim0)
               (Sum.elim (FL.pack ∘ Fin.append w v) Fin.elim0)
    have hassign :
        Sum.elim (L.assign c Fin.elim0) (L.assign (Fin.append w v) Fin.elim0) = s := by
      funext u
      rcases u with (j | j) | (j | j)
      · rfl
      · exact j.elim0
      · rfl
      · exact j.elim0
    rw [hassign]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [shearVFSubst, Fin.addCases_left, Fin.append_left, Pi.sub_apply]
      have hwj : (Term.var (Sum.inr (Sum.inl (Fin.castAdd N j))) : LRVpt.Term (ShearCtx m N)).realize
          (M := Pointed L.K L.pt) s = FL.pack (w j) := by
        simp [s, Term.realize_var, Fin.append_left]
      have hvj : (Term.var (Sum.inr (Sum.inl (Fin.natAdd N j))) : LRVpt.Term (ShearCtx m N)).realize
          (M := Pointed L.K L.pt) s = FL.pack (v j) := by
        simp only [s, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Function.comp_apply, Fin.append_right]
      have hneg := realize_vfNegT' FL.pack (fun a => (FL.neg a).symm) L.pt s _ _ hvj
      have hadd := realize_vfAddT' FL.pack (fun a b => (FL.add a b).symm) L.pt s _ _ _ _ hwj hneg
      rw [← sub_eq_add_neg] at hadd
      exact hadd
    · simp only [shearVFSubst, Fin.addCases_right, Fin.append_right, Term.realize_var, s,
        Sum.elim_inr, Sum.elim_inl, Function.comp_apply]
      rfl

/-- Sheared external product code for the `(j, i)` term of `shearN (prodFun G H)`. -/
def convPairCode {m n : ℕ} (G H : KCCFamily m n) (u : Fin (G.r * H.r)) :
    VFCode m 0 (((1 + n) + (1 + n)) + (G.k (convIdx u).1 + H.k (convIdx u).2)) :=
  shearCode (paramExtProdCode (G.code (convIdx u).1) (H.code (convIdx u).2))

/-- Partial-integral code for the `(j, i)` term of `convN H G`. -/
def convPintCode {m n : ℕ} (G H : KCCFamily m n) (u : Fin (G.r * H.r)) :
    VFCode m 0 ((1 + n) + ((1 + n) + (G.k (convIdx u).1 + H.k (convIdx u).2))) :=
  reindexParamCode (Nat.add_assoc (1 + n) (1 + n) (G.k (convIdx u).1 + H.k (convIdx u).2))
    (convPairCode G H u)

/-- Normalized convolution code for the `(j, i)` term of `ifnConv H G = qS • convN H G`. -/
def qConvCode {m n : ℕ} (G H : KCCFamily m n) (u : Fin (G.r * H.r)) :
    VFCode m 0 ((1 + n) + (((1 + n) + (G.k (convIdx u).1 + H.k (convIdx u).2)) + 1)) :=
  paramMulObjCode (convPintCode G H u) codeO

theorem convPairCode_isQF {m n : ℕ} (G H : KCCFamily m n) (u : Fin (G.r * H.r)) :
    (convPairCode G H u).IsQF :=
  shearCode_isQF (paramExtProdCode_isQF (G.qf _) (H.qf _))

theorem convPintCode_isQF {m n : ℕ} (G H : KCCFamily m n) (u : Fin (G.r * H.r)) :
    (convPintCode G H u).IsQF :=
  reindexParamCode_isQF _ _ (convPairCode_isQF G H u)

theorem qConvCode_isQF {m n : ℕ} (G H : KCCFamily m n) (u : Fin (G.r * H.r)) :
    (qConvCode G H u).IsQF :=
  paramMulObjCode_isQF (convPintCode_isQF G H u) codeO_isQF

/-- The real coefficient of the normalized convolution `ifnConv H G`. -/
def qConvCoeff {m n : ℕ} (G H : KCCFamily m n) (L : PointedLocalField)
    (c : Fin m → L.carrier) (d : L.carrier) (a : Fin n → L.carrier) : ℝ :=
  ∑ u : Fin (G.r * H.r),
    ((G.ε (convIdx u).1 * H.ε (convIdx u).2 : ℤ) : ℝ) *
      qInvSqrt L.carrier ^ (((1 + n) + (G.k (convIdx u).1 + H.k (convIdx u).2)) + 1) *
      ((paramFibreCode (qConvCode G H u)).volL L (Fin.append c (Fin.append ![d] a)) Fin.elim0).toReal

theorem qConvCode_term_eq {m n : ℕ} (G H : KCCFamily m n) (u : Fin (G.r * H.r))
    (L : PointedLocalField) (c : Fin m → L.carrier) (w : Fin (1 + n) → L.carrier) :
    qInvSqrt L.carrier ^ (((1 + n) + (G.k (convIdx u).1 + H.k (convIdx u).2)) + 1) *
        ((paramFibreCode (qConvCode G H u)).volL L (Fin.append c w) Fin.elim0).toReal =
      (qInvSqrt L.carrier)⁻¹ *
        (qInvSqrt L.carrier ^ ((1 + n) + (G.k (convIdx u).1 + H.k (convIdx u).2)) *
          ((paramFibreCode (convPintCode G H u)).volL L (Fin.append c w) Fin.elim0).toReal) := by
  rw [qConvCode, paramFibreCode_paramMulObjCode_volL _ _ (convPintCode_isQF G H u) codeO_isQF,
    codeO_volL, ENNReal.toReal_mul, ENNReal.toReal_natCast, pow_succ]
  have hq := qInvSqrt_mul_qL L
  calc qInvSqrt L.carrier ^ ((1 + n) + (G.k (convIdx u).1 + H.k (convIdx u).2)) *
          qInvSqrt L.carrier *
          (((paramFibreCode (convPintCode G H u)).volL L (Fin.append c w) Fin.elim0).toReal *
            (L.q : ℝ))
      = (qInvSqrt L.carrier * (L.q : ℝ)) *
          (qInvSqrt L.carrier ^ ((1 + n) + (G.k (convIdx u).1 + H.k (convIdx u).2)) *
            ((paramFibreCode (convPintCode G H u)).volL L (Fin.append c w) Fin.elim0).toReal) := by
        ring
    _ = _ := by rw [hq]

end ShearCode

/-! ### `𝒪`-invariance bridge and proof of `proposition_3_6_3_families` -/

section ConvBridge

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

set_option maxHeartbeats 1600000 in
include hU hS in
private theorem conv_ooInv_eventually {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f g : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n)
    (H G Hfg : KCCFamily m n)
    (hH : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c))
    (hG : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      G.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (g c))
    (hHfg : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      Hfg.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (convIFn _ n (f c) (g c))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 → ∀ (a : Fin n → L.carrier) (d t : L.carrier),
        t ∈ integers L.carrier →
        familyCoeff Hfg L c (d + t) a - qConvCoeff G H L c (d + t) a =
          familyCoeff Hfg L c d a - qConvCoeff G H L c d a := by
  unfold KCCFamily.RepresentsAt at hH hG hHfg
  choose XH FH hFH hrepH hrealH using hH
  choose XG FG hFG hrepG hrealG using hG
  choose Xfg Ffg hFfg hrepfg hrealfg using hHfg
  let U (b : Fin (m + (n + 2)) → VF M) : Setting M := ext0 (fourierSetting hc S) b
  let cOf (b : Fin (m + (n + 2)) → VF M) : Fin m → VF M := b ∘ Fin.castAdd (n + 2)
  let aOf (b : Fin (m + (n + 2)) → VF M) : Fin n → VF M := fun i => b (Fin.natAdd m (Fin.castAdd 2 i))
  let dOf (b : Fin (m + (n + 2)) → VF M) (s : Fin 2) : Fin 1 → VF M := ![b (Fin.natAdd m (Fin.natAdd n s))]
  have hcU (b : Fin (m + (n + 2)) → VF M) (j : Fin m) :
      (cOf b j).val ∈ ((U b).C.base : Set M) := coord_mem_ext0 (S := fourierSetting hc S) b _
  have haU (b : Fin (m + (n + 2)) → VF M) (i : Fin n) :
      (aOf b i).val ∈ ((U b).C.base : Set M) := coord_mem_ext0 (S := fourierSetting hc S) b _
  have hdU (b : Fin (m + (n + 2)) → VF M) (s : Fin 2) (j : Fin 1) :
      (dOf b s j).val ∈ ((U b).C.base : Set M) := by
    rw [Subsingleton.elim j 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b _
  let Tc (b : Fin (m + (n + 2)) → VF M) : Setting M := (fourierSetting hc S).extendVF (cOf b)
  have hTcU (b : Fin (m + (n + 2)) → VF M) : ((Tc b).C.base : Set M) ⊆ ((U b).C.base : Set M) :=
    extendVF_fourierSetting_le hc S (base_subset_ext0 (fourierSetting hc S) b) (cOf b) (hcU b)
  have hsub (b : Fin (m + (n + 2)) → VF M) (s : Fin 2) :
      Bounded.adjoinPt ((Tc b).C.base : Set M) (Fin.append (dOf b s) (aOf b)) ⊆ ((U b).C.base : Set M) :=
    adjoinPt_sub_base (hTcU b) (Fin.append (dOf b s) (aOf b))
      (Fin.addCases (fun j => by simpa only [Fin.append_left] using hdU b s j)
        (fun j => by simpa only [Fin.append_right] using haU b j))
  let kQ (u : Fin (G.r * H.r)) : ℕ := ((1 + n) + (G.k (convIdx u).1 + H.k (convIdx u).2)) + 1
  let epsQ (u : Fin (G.r * H.r)) : ℤ := G.ε (convIdx u).1 * H.ε (convIdx u).2
  have hepsQ (u : Fin (G.r * H.r)) : epsQ u = 1 ∨ epsQ u = -1 := by
    dsimp only [epsQ]
    rcases G.hε (convIdx u).1 with h1 | h1 <;> rcases H.hε (convIdx u).2 with h2 | h2 <;>
      · rw [h1, h2]; norm_num
  let ZQ (b : Fin (m + (n + 2)) → VF M) (hγc : Holds ϖ γ (vfAssign (cOf b))) (u : Fin (G.r * H.r)) :
      DiamondCategory.VFObject ((Tc b).C.base : Set M) ((1 + n) + kQ u) :=
    Bounded.mulObj hc
      (Bounded.permObj (finCongr (Nat.add_assoc (1 + n) (1 + n) (G.k (convIdx u).1 + H.k (convIdx u).2)))
        ((shearTransport (Tc b)).push (G.k (convIdx u).1 + H.k (convIdx u).2)
          (prodObj hc (XG (cOf b) hγc (convIdx u).1) (XH (cOf b) hγc (convIdx u).2))))
      (closedUnitObjT (Tc b))
  let eFg : Fin 2 × Fin Hfg.r ≃ Fin (2 * Hfg.r) := finProdFinEquiv
  let eQ : Fin 2 × Fin (G.r * H.r) ≃ Fin (2 * (G.r * H.r)) := finProdFinEquiv
  let degSum : Fin (2 * Hfg.r) ⊕ Fin (2 * (G.r * H.r)) → ℕ :=
    Sum.elim (fun v => Hfg.k (eFg.symm v).2) (fun v => kQ (eQ.symm v).2)
  let epsSum : Fin (2 * Hfg.r) ⊕ Fin (2 * (G.r * H.r)) → ℤ :=
    Sum.elim
      (fun v => sgn2 (eFg.symm v).1 * Hfg.ε (eFg.symm v).2)
      (fun v => -(sgn2 (eQ.symm v).1 * epsQ (eQ.symm v).2))
  let degAll (u : Fin (2 * Hfg.r + 2 * (G.r * H.r))) : ℕ := degSum (finSumFinEquiv.symm u)
  let epsAll (u : Fin (2 * Hfg.r + 2 * (G.r * H.r))) : ℤ := epsSum (finSumFinEquiv.symm u)
  have hepsAll (u : Fin (2 * Hfg.r + 2 * (G.r * H.r))) : epsAll u = 1 ∨ epsAll u = -1 := by
    dsimp only [epsAll, epsSum]
    cases finSumFinEquiv.symm u with
    | inl v =>
      rcases sgn2_eq (eFg.symm v).1 with h1 | h1 <;>
        rcases Hfg.hε (eFg.symm v).2 with h2 | h2 <;> simp [h1, h2]
    | inr v =>
      rcases sgn2_eq (eQ.symm v).1 with h1 | h1 <;>
        rcases hepsQ (eQ.symm v).2 with h2 | h2 <;> simp [h1, h2]
  let codeFg (j : Fin 2 × Fin Hfg.r) : VFCode (m + (n + 2)) 0 (Hfg.k j.2) :=
    relabelParams (paramFibreCode (Hfg.code j.2)) (Sum.map (hatSelect j.1) id)
  let codeQ (j : Fin 2 × Fin (G.r * H.r)) : VFCode (m + (n + 2)) 0 (kQ j.2) :=
    relabelParams (paramFibreCode (qConvCode G H j.2)) (Sum.map (hatSelect j.1) id)
  let codeSum : (s : Fin (2 * Hfg.r) ⊕ Fin (2 * (G.r * H.r))) → VFCode (m + (n + 2)) 0 (degSum s)
    | Sum.inl v => codeFg (eFg.symm v)
    | Sum.inr v => codeQ (eQ.symm v)
  let codeAll (u : Fin (2 * Hfg.r + 2 * (G.r * H.r))) : VFCode (m + (n + 2)) 0 (degAll u) :=
    codeSum (finSumFinEquiv.symm u)
  have hcodeAllQF (u : Fin (2 * Hfg.r + 2 * (G.r * H.r))) : (codeAll u).IsQF := by
    have hsum : ∀ s : Fin (2 * Hfg.r) ⊕ Fin (2 * (G.r * H.r)), (codeSum s).IsQF := by
      rintro (v | v)
      · exact relabelParams_qf (paramFibreCode_isQF _ (Hfg.qf _)) _
      · exact relabelParams_qf (paramFibreCode_isQF _ (qConvCode_isQF G H _)) _
    exact hsum (finSumFinEquiv.symm u)
  let DFg (b : Fin (m + (n + 2)) → VF M) (hb : Holds ϖ (ooGuard (n := n) γ) (vfAssign b))
      (j : Fin 2 × Fin Hfg.r) : DiamondCategory.VFObject ((U b).C.base : Set M) (Hfg.k j.2) :=
    Bounded.extObj (hsub b j.1)
      (Bounded.fibreObject (Xfg (cOf b) ((ooGuard_ambient ϖ γ b).mp hb).1 j.2)
        (Fin.append (dOf b j.1) (aOf b)))
  let DQ (b : Fin (m + (n + 2)) → VF M) (hb : Holds ϖ (ooGuard (n := n) γ) (vfAssign b))
      (j : Fin 2 × Fin (G.r * H.r)) : DiamondCategory.VFObject ((U b).C.base : Set M) (kQ j.2) :=
    Bounded.extObj (hsub b j.1)
      (Bounded.fibreObject (ZQ b ((ooGuard_ambient ϖ γ b).mp hb).1 j.2)
        (Fin.append (dOf b j.1) (aOf b)))
  let DSum (b : Fin (m + (n + 2)) → VF M) (hb : Holds ϖ (ooGuard (n := n) γ) (vfAssign b)) :
      (s : Fin (2 * Hfg.r) ⊕ Fin (2 * (G.r * H.r))) → DiamondCategory.VFObject ((U b).C.base : Set M) (degSum s)
    | Sum.inl v => DFg b hb (eFg.symm v)
    | Sum.inr v => DQ b hb (eQ.symm v)
  let DAll (b : Fin (m + (n + 2)) → VF M) (hb : Holds ϖ (ooGuard (n := n) γ) (vfAssign b))
      (u : Fin (2 * Hfg.r + 2 * (G.r * H.r))) : DiamondCategory.VFObject ((U b).C.base : Set M) (degAll u) :=
    DSum b hb (finSumFinEquiv.symm u)
  obtain ⟨N, hN⟩ := bridge_fixed_base_codes' hc ϖ hU S hS (ooGuard (n := n) γ) (ooGuard_isQF hγ)
    degAll epsAll hepsAll codeAll hcodeAllQF
    (fun b => ((U b).C.base : Set M))
    (fun V b hSV hb => reduce_extendVF_le (fourierSetting hc S) (fourierSetting hc V) b hSV hb)
    DAll
    (fun b hb u C hC => by
      have hsum : ∀ s : Fin (2 * Hfg.r) ⊕ Fin (2 * (G.r * H.r)),
          (codeSum s).RealizesIn hc C.base ϖ (vfAssign b)
            (Corollary727.forgetMVF C hc (Bounded.extObj hC (DSum b hb s))) := by
        rintro (v | v)
        · dsimp only [codeSum, DSum, codeFg, DFg]
          apply relabelParams_realizesIn'
          have hsel : vfAssign b ∘ Sum.map (hatSelect (eFg.symm v).1) id =
              vfAssign (Fin.append (cOf b) (Fin.append (dOf b (eFg.symm v).1) (aOf b))) := by
            rw [← hatSelect_comp b (eFg.symm v).1]
            funext w
            rcases w with w | w
            · rfl
            · exact w.elim0
          rw [hsel, Bounded.extObj_comp]
          apply paramFibreCode_realizesIn'
          exact hrealfg (cOf b) ((ooGuard_ambient ϖ γ b).mp hb).1 (eFg.symm v).2 C ((hTcU b).trans hC)
        · dsimp only [codeSum, DSum, codeQ, DQ]
          apply relabelParams_realizesIn'
          have hsel : vfAssign b ∘ Sum.map (hatSelect (eQ.symm v).1) id =
              vfAssign (Fin.append (cOf b) (Fin.append (dOf b (eQ.symm v).1) (aOf b))) := by
            rw [← hatSelect_comp b (eQ.symm v).1]
            funext w
            rcases w with w | w
            · rfl
            · exact w.elim0
          rw [hsel, Bounded.extObj_comp]
          apply paramFibreCode_realizesIn'
          dsimp only [ZQ, qConvCode]
          refine paramMulObjCode_realizesIn hc ϖ (cOf b) _ _ _ _ C ((hTcU b).trans hC) ?_
            (codeO_realizesIn_any hc ϖ S (Tc b) C ((hTcU b).trans hC))
          apply reindexParamCode_realizesIn_pint
          apply shearCode_realizesIn hc ϖ (Tc b) (cOf b)
          exact paramExtProdCode_realizesIn hc ϖ (cOf b) _ _ _ _ C ((hTcU b).trans hC)
            (hrealG (cOf b) ((ooGuard_ambient ϖ γ b).mp hb).1 _ C ((hTcU b).trans hC))
            (hrealH (cOf b) ((ooGuard_ambient ϖ γ b).mp hb).1 _ C ((hTcU b).trans hC))
      exact hsum (finSumFinEquiv.symm u))
    (fun b hb => by
      have hγc := ((ooGuard_ambient ϖ γ b).mp hb).1
      have hdd := ((ooGuard_ambient ϖ γ b).mp hb).2
      have hquot : (Submodule.Quotient.mk (Ffg (cOf b) hγc) : IFn (Tc b) n) =
          Submodule.Quotient.mk (convIRepR (Tc b) n (FH (cOf b) hγc) (FG (cOf b) hγc)) := by
        rw [hFfg (cOf b) hγc, ← hFH (cOf b) hγc, ← hFG (cOf b) hγc, convIFn_mk]
      have hmemO : Ffg (cOf b) hγc - convIRepR (Tc b) n (FH (cOf b) hγc) (FG (cOf b) hγc) ∈ irepO (Tc b) n :=
        (Submodule.Quotient.eq (irepO (Tc b) n)).mp hquot
      have hinv : FirstInv (Tc b) ooSet
          ((Ffg (cOf b) hγc).1 - ifnConv (Tc b) (FH (cOf b) hγc).1 (FG (cOf b) hγc).1) := hmemO
      have hinv_dd := hinv (dOf b 0) (dOf b 1) (aOf b) hdd
      simp only [FourierSection4.Bdd.value_sub_fun] at hinv_dd
      have hbc := hinv_dd.bc_eq (hsub b 0) (hsub b 1)
      simp only [map_sub] at hbc
      have hFgVal (s : Fin 2) :
          Bounded.baseChangeKRC hc (ModelValueGroup M) (hsub b s)
              (Setting.Fun.value (Tc b) (Ffg (cOf b) hγc).1 (Fin.append (dOf b s) (aOf b))) =
            ∑ j : Fin Hfg.r, (Hfg.ε j : KR (U b)) *
              Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (DFg b hb (s, j))) := by
        rw [hrepfg (cOf b) hγc]
        change Bounded.baseChangeKRC hc (ModelValueGroup M) (hsub b s)
          (((signedRep Hfg.k Hfg.ε (Xfg (cOf b) hγc)).pos.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (Fin.append (dOf b s) (aOf b))).sum -
            ((signedRep Hfg.k Hfg.ε (Xfg (cOf b) hγc)).neg.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (Fin.append (dOf b s) (aOf b))).sum) = _
        rw [signedRep_sum Hfg.k Hfg.ε (Xfg (cOf b) hγc) Hfg.hε]
        simp only [map_sum, map_mul, map_intCast, Bounded.valueAt, Tc, Bounded.baseChangeKRC_toKRC,
          Bounded.baseChange_cls]
        rfl
      have hQVal (s : Fin 2) :
          Bounded.baseChangeKRC hc (ModelValueGroup M) (hsub b s)
              (Setting.Fun.value (Tc b)
                (ifnConv (Tc b) (FH (cOf b) hγc).1 (FG (cOf b) hγc).1)
                (Fin.append (dOf b s) (aOf b))) =
            ∑ u : Fin (G.r * H.r), (epsQ u : KR (U b)) *
              Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (DQ b hb (s, u))) := by
        rw [hrepH (cOf b) hγc, hrepG (cOf b) hγc,
          ifnConv_signedRep (Tc b) H.k H.ε H.hε (XH (cOf b) hγc) G.k G.ε G.hε (XG (cOf b) hγc)]
        change Bounded.baseChangeKRC hc (ModelValueGroup M) (hsub b s)
          (((signedRep kQ epsQ (ZQ b hγc)).pos.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (Fin.append (dOf b s) (aOf b))).sum -
            ((signedRep kQ epsQ (ZQ b hγc)).neg.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (Fin.append (dOf b s) (aOf b))).sum) = _
        rw [signedRep_sum kQ epsQ (ZQ b hγc) hepsQ]
        simp only [map_sum, map_mul, map_intCast, Bounded.valueAt, Tc, Bounded.baseChangeKRC_toKRC,
          Bounded.baseChange_cls]
        rfl
      rw [hFgVal 0, hFgVal 1, hQVal 0, hQVal 1] at hbc
      rw [sum_finSumFinEquiv (f := fun s : Fin (2 * Hfg.r) ⊕ Fin (2 * (G.r * H.r)) =>
        (epsSum s : KR (U b)) * Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (DSum b hb s)))]
      dsimp only [epsSum, DSum, Sum.elim_inl, Sum.elim_inr]
      rw [sum_finProdFinEquiv (f := fun j : Fin 2 × Fin Hfg.r =>
            ((sgn2 j.1 * Hfg.ε j.2 : ℤ) : KR (U b)) *
              Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (DFg b hb j))),
          sum_finProdFinEquiv (f := fun j : Fin 2 × Fin (G.r * H.r) =>
            ((-(sgn2 j.1 * epsQ j.2) : ℤ) : KR (U b)) *
              Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (DQ b hb j)))]
      simp only [Fin.sum_univ_two, sgn2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, neg_mul,
        Int.cast_neg, Finset.sum_neg_distrib]
      have hbc' := sub_eq_zero.mpr hbc
      linear_combination hbc')
  refine ⟨N, fun L hL c hcL a d t ht => ?_⟩
  let b : Fin (m + (n + 2)) → L.carrier := Fin.append c (Fin.append a ![d + t, d])
  have hb : L.HoldsAt (ooGuard (n := n) γ) b Fin.elim0 := by
    apply (ooGuard_local γ L b).mpr
    refine ⟨?_, ?_⟩
    · have hc_eq : b ∘ Fin.castAdd (n + 2) = c := funext fun j => Fin.append_left c _ j
      rwa [hc_eq]
    · have hd0 : b (Fin.natAdd m (Fin.natAdd n 0)) = d + t := by simp [b, Fin.append_right]
      have hd1 : b (Fin.natAdd m (Fin.natAdd n 1)) = d := by simp [b, Fin.append_right]
      rw [hd0, hd1, add_sub_cancel_left]
      exact ht
  have hid := (hN L hL b hb).2
  simp only [mul_assoc] at hid
  rw [sum_finSumFinEquiv (f := fun s : Fin (2 * Hfg.r) ⊕ Fin (2 * (G.r * H.r)) =>
    (epsSum s : ℝ) * (qInvSqrt L.carrier ^ degSum s * ((codeSum s).volL L b Fin.elim0).toReal))] at hid
  dsimp only [epsSum, degSum, codeSum, Sum.elim_inl, Sum.elim_inr] at hid
  rw [sum_finProdFinEquiv (f := fun j : Fin 2 × Fin Hfg.r =>
        ((sgn2 j.1 * Hfg.ε j.2 : ℤ) : ℝ) *
          (qInvSqrt L.carrier ^ Hfg.k j.2 * ((codeFg j).volL L b Fin.elim0).toReal)),
      sum_finProdFinEquiv (f := fun j : Fin 2 × Fin (G.r * H.r) =>
        ((-(sgn2 j.1 * epsQ j.2) : ℤ) : ℝ) *
          (qInvSqrt L.carrier ^ kQ j.2 * ((codeQ j).volL L b Fin.elim0).toReal))] at hid
  simp only [Fin.sum_univ_two, sgn2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, neg_mul,
    Int.cast_neg, Finset.sum_neg_distrib] at hid
  have hc_eq : b ∘ Fin.castAdd (n + 2) = c := funext fun j => Fin.append_left c _ j
  have ha_eq : (fun j : Fin n => b (Fin.natAdd m (Fin.castAdd 2 j))) = a := by
    funext j; simp [b, Fin.append_right, Fin.append_left]
  have hd0 : b (Fin.natAdd m (Fin.natAdd n 0)) = d + t := by simp [b, Fin.append_right]
  have hd1 : b (Fin.natAdd m (Fin.natAdd n 1)) = d := by simp [b, Fin.append_right]
  have hvolFg (s : Fin 2) (j : Fin Hfg.r) :
      (codeFg (s, j)).volL L b Fin.elim0 =
        (paramFibreCode (Hfg.code j)).volL L
          (Fin.append c (Fin.append ![b (Fin.natAdd m (Fin.natAdd n s))] a)) Fin.elim0 := by
    apply relabelParams_vol
    have hcomp := hatSelect_comp b s
    rw [hc_eq, ha_eq] at hcomp
    funext u
    rcases u with u | u
    · change Sum.inl ((b ∘ hatSelect s) u) = _; rw [hcomp]; rfl
    · exact u.elim0
  have hvolQ (s : Fin 2) (u : Fin (G.r * H.r)) :
      (codeQ (s, u)).volL L b Fin.elim0 =
        (paramFibreCode (qConvCode G H u)).volL L
          (Fin.append c (Fin.append ![b (Fin.natAdd m (Fin.natAdd n s))] a)) Fin.elim0 := by
    apply relabelParams_vol
    have hcomp := hatSelect_comp b s
    rw [hc_eq, ha_eq] at hcomp
    funext w
    rcases w with w | w
    · change Sum.inl ((b ∘ hatSelect s) w) = _; rw [hcomp]; rfl
    · exact w.elim0
  simp only [hvolFg, hvolQ, hd0, hd1] at hid
  unfold familyCoeff qConvCoeff
  simp only [mul_assoc]
  linear_combination hid

set_option maxHeartbeats 1600000 in
include hU hS in
/-- **Proposition 3.6 (3) for definable families** (proved). -/
theorem proposition_3_6_3_families_aux {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f g : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n)
    (H G Hfg : KCCFamily m n)
    (hH : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c))
    (hG : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      G.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (g c))
    (hHfg : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      Hfg.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (convIFn _ n (f c) (g c))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 → ∀ a : Fin n → L.carrier,
        Hfg.loc L ψ c a = convDx L.carrier (H.loc L ψ c) (G.loc L ψ c) a := by
  have hH' := hH
  have hG' := hG
  unfold KCCFamily.RepresentsAt at hH' hG'
  choose XH FH hFH hrepH hrealH using hH'
  choose XG FG hFG hrepG hrealG using hG'
  -- Bound 1 & 2: `𝔪_L`-invariance of `H` and `G`
  obtain ⟨N_mmH, hN_mmH⟩ := familyMMInv_eventually hc ϖ hU S hS γ hγ f H hH
  obtain ⟨N_mmG, hN_mmG⟩ := familyMMInv_eventually hc ϖ hU S hS γ hγ g G hG
  -- Bound 3: `𝒪`-invariance of `Hfg - qConv`
  obtain ⟨N_oo, hN_oo⟩ := conv_ooInv_eventually hc ϖ hU S hS γ hγ f g H G Hfg hH hG hHfg
  -- Bound 4, 5, 6: support radii of `H`, `G`, and `Hfg`
  obtain ⟨N_suppH, hN_suppH⟩ := kccFamilySupportRadius_eventually hc ϖ hU S hS γ hγ H.k H.code H.qf
    (fun c hcM V hV hcV i => by
      have hsub : (((fourierSetting hc S).extendVF c).C.base : Set M) ⊆ (V.base : Set M) :=
        extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hV c hcV
      exact ⟨Bounded.extObj hsub (XH c hcM i), hrealH c hcM i V.toGammaGroundContext hsub⟩)
  obtain ⟨N_suppG, hN_suppG⟩ := kccFamilySupportRadius_eventually hc ϖ hU S hS γ hγ G.k G.code G.qf
    (fun c hcM V hV hcV j => by
      have hsub : (((fourierSetting hc S).extendVF c).C.base : Set M) ⊆ (V.base : Set M) :=
        extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hV c hcV
      exact ⟨Bounded.extObj hsub (XG c hcM j), hrealG c hcM j V.toGammaGroundContext hsub⟩)
  obtain ⟨N_suppFg, hN_suppFg⟩ := kccFamilySupportRadius_eventually hc ϖ hU S hS γ hγ
    Hfg.k Hfg.code Hfg.qf (fun c hcM V hV hcV j => by
      obtain ⟨Xfg, _, _, _, hrealfg⟩ := hHfg c hcM
      have hsub : (((fourierSetting hc S).extendVF c).C.base : Set M) ⊆ (V.base : Set M) :=
        extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hV c hcV
      exact ⟨Bounded.extObj hsub (Xfg j), hrealfg j V.toGammaGroundContext hsub⟩)
  -- Bound 7: finiteness of `convPairCode G H u` fibre volumes
  have hfin_pair (u : Fin (G.r * H.r)) := familyVolFinite_eventually hc ϖ hU S hS γ hγ
    (convPairCode G H u) (convPairCode_isQF G H u)
    (fun c => (((fourierSetting hc S).extendVF c).C.base : Set M))
    (fun V c hSV hcV => extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hSV c hcV)
    (fun c hcM =>
      (shearTransport ((fourierSetting hc S).extendVF c)).push
        (G.k (convIdx u).1 + H.k (convIdx u).2)
        (prodObj hc (XG c hcM (convIdx u).1) (XH c hcM (convIdx u).2)))
    (fun c hcM C hC => by
      apply shearCode_realizesIn hc ϖ ((fourierSetting hc S).extendVF c) c
      exact paramExtProdCode_realizesIn hc ϖ c _ _ _ _ C hC
        (hrealG c hcM (convIdx u).1 C hC) (hrealH c hcM (convIdx u).2 C hC))
  choose N_finPair hN_finPair using hfin_pair
  -- Bound 8: finiteness of `convPintCode G H u` fibre volumes
  have hfin_pint (u : Fin (G.r * H.r)) := familyVolFinite_eventually hc ϖ hU S hS γ hγ
    (convPintCode G H u) (convPintCode_isQF G H u)
    (fun c => (((fourierSetting hc S).extendVF c).C.base : Set M))
    (fun V c hSV hcV => extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hSV c hcV)
    (fun c hcM =>
      Bounded.permObj (finCongr (Nat.add_assoc (1 + n) (1 + n) (G.k (convIdx u).1 + H.k (convIdx u).2)))
        ((shearTransport ((fourierSetting hc S).extendVF c)).push
          (G.k (convIdx u).1 + H.k (convIdx u).2)
          (prodObj hc (XG c hcM (convIdx u).1) (XH c hcM (convIdx u).2))))
    (fun c hcM C hC => by
      apply reindexParamCode_realizesIn_pint
      apply shearCode_realizesIn hc ϖ ((fourierSetting hc S).extendVF c) c
      exact paramExtProdCode_realizesIn hc ϖ c _ _ _ _ C hC
        (hrealG c hcM (convIdx u).1 C hC) (hrealH c hcM (convIdx u).2 C hC))
  choose N_finPint hN_finPint using hfin_pint
  let N := max (max (max N_mmH N_mmG) (max N_oo N_suppFg))
    (max (max N_suppH N_suppG) (max (Finset.univ.sup N_finPair) (Finset.univ.sup N_finPint)))
  refine ⟨N, fun L hL ψ hψ c hcL a => ?_⟩
  have hL_mmH : N_mmH < L.p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hL
  have hL_mmG : N_mmG < L.p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hL
  have hL_oo : N_oo < L.p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hL
  have hL_suppFg : N_suppFg < L.p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hL
  have hL_suppH : N_suppH < L.p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hL
  have hL_suppG : N_suppG < L.p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hL
  have hL_finPair (u : Fin (G.r * H.r)) : N_finPair u < L.p :=
    lt_of_le_of_lt ((Finset.le_sup (f := N_finPair) (Finset.mem_univ u)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hL
  have hL_finPint (u : Fin (G.r * H.r)) : N_finPint u < L.p :=
    lt_of_le_of_lt ((Finset.le_sup (f := N_finPint) (Finset.mem_univ u)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hL
  have hH_mm := hN_mmH L hL_mmH c hcL
  have hG_mm := hN_mmG L hL_mmG c hcL
  have hoo := hN_oo L hL_oo c hcL a
  obtain ⟨uH, huH_ne, _, huH⟩ := hN_suppH L hL_suppH c hcL
  obtain ⟨uG, huG_ne, _, huG⟩ := hN_suppG L hL_suppG c hcL
  obtain ⟨uFg, huFg_ne, _, huFg⟩ := hN_suppFg L hL_suppFg c hcL
  -- Common support radius `u0` for `H` and `G`
  let u0 : L.carrier := if vL L.carrier uH ≤ vL L.carrier uG then uG else uH
  have hu0_ne : u0 ≠ 0 := by dsimp only [u0]; split_ifs <;> assumption
  have huH_le : vL L.carrier uH ≤ vL L.carrier u0 := by
    dsimp only [u0]; split_ifs with hle; exact hle; exact le_rfl
  have huG_le : vL L.carrier uG ≤ vL L.carrier u0 := by
    dsimp only [u0]; split_ifs with hle; exact le_rfl; exact le_of_not_ge hle
  let m_d : ℤ := ordZ L.carrier u0
  have hH_dvan (d : L.carrier) (x : Fin n → L.carrier) (hd : d ∉ fracIdeal L.carrier m_d) :
      familyCoeff H L c d x = 0 := by
    have hlt : vL L.carrier uH < vL L.carrier d :=
      lt_of_le_of_lt huH_le (not_le.mp fun hle => hd ((mem_fracIdeal_ordZ_iff hu0_ne d).mpr hle))
    unfold familyCoeff
    exact Finset.sum_eq_zero fun i _ => by rw [huH i d x hlt]; simp
  have hG_dvan (d : L.carrier) (x : Fin n → L.carrier) (hd : d ∉ fracIdeal L.carrier m_d) :
      familyCoeff G L c d x = 0 := by
    have hlt : vL L.carrier uG < vL L.carrier d :=
      lt_of_le_of_lt huG_le (not_le.mp fun hle => hd ((mem_fracIdeal_ordZ_iff hu0_ne d).mpr hle))
    unfold familyCoeff
    exact Finset.sum_eq_zero fun j _ => by rw [huG j d x hlt]; simp
  let hfinU := finite_quotient_fracIdeal L.carrier m_d
  let S_u : Finset (L.carrier ⧸ mmSub L.carrier) := hfinU.toFinset
  have hmemS (q : L.carrier ⧸ mmSub L.carrier) : q ∈ S_u ↔ Quotient.out q ∈ fracIdeal L.carrier m_d :=
    Set.Finite.mem_toFinset hfinU
  -- Step 1: express `qConvCoeff` as `(qInvSqrt)⁻¹ * ∫ v, G((d, a) - v) * H(v) ∂dx`
  let Fprod (d : L.carrier) (v : Fin (1 + n) → L.carrier) : ℝ :=
    familyCoeff G L c ((Fin.append ![d] a - v) 0) ((Fin.append ![d] a - v) ∘ Fin.natAdd 1) *
      familyCoeff H L c (v 0) (v ∘ Fin.natAdd 1)
  have hSplit (w : Fin (1 + n) → L.carrier) : Fin.append ![w 0] (w ∘ Fin.natAdd 1) = w := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Subsingleton.elim j 0]
      simp only [Fin.append_left, Matrix.cons_val_zero]
      congr 1
    · simp [Fin.append_right]
  have hPint (d : L.carrier) :
      Integrable (Fprod d) (dxMeasure L.carrier (1 + n)) ∧
      qConvCoeff G H L c d a =
        (qInvSqrt L.carrier)⁻¹ * ∫ v, Fprod d v ∂(dxMeasure L.carrier (1 + n)) := by
    have hterm (u : Fin (G.r * H.r)) := integral_paramFibre_pint (convPairCode G H u)
      (convPairCode_isQF G H u) L c (Fin.append ![d] a)
      (fun v => hN_finPair u L (hL_finPair u) c hcL (Fin.append (Fin.append ![d] a) v))
      (hN_finPint u L (hL_finPint u) c hcL (Fin.append ![d] a))
    have hFprod_eq : Fprod d = fun v =>
        ∑ u : Fin (G.r * H.r),
          ((G.ε (convIdx u).1 * H.ε (convIdx u).2 : ℤ) : ℝ) *
            (qInvSqrt L.carrier ^ (G.k (convIdx u).1 + H.k (convIdx u).2) *
              ((paramFibreCode (convPairCode G H u)).volL L
                (Fin.append c (Fin.append (Fin.append ![d] a) v)) Fin.elim0).toReal) := by
      funext v
      simp only [convPairCode]
      rw [sum_finProdFinEquiv (f := fun ij : Fin G.r × Fin H.r =>
        ((G.ε ij.1 * H.ε ij.2 : ℤ) : ℝ) *
          (qInvSqrt L.carrier ^ (G.k ij.1 + H.k ij.2) *
            ((paramFibreCode (shearCode (paramExtProdCode (G.code ij.1) (H.code ij.2)))).volL L
              (Fin.append c (Fin.append (Fin.append ![d] a) v)) Fin.elim0).toReal))]
      dsimp only [Fprod]
      unfold familyCoeff
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [paramFibreCode_shearCode_volL,
        paramFibreCode_paramExtProdCode_volL _ _ (G.qf j) (H.qf i),
        hSplit (Fin.append ![d] a - v), hSplit v,
        ENNReal.toReal_mul, pow_add, Int.cast_mul]
      ring
    rw [hFprod_eq]
    refine ⟨integrable_finsetSum Finset.univ fun u _ => (hterm u).1.const_mul _, ?_⟩
    rw [integral_finsetSum Finset.univ fun u _ => (hterm u).1.const_mul _, Finset.mul_sum]
    unfold qConvCoeff
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_assoc, qConvCode_term_eq, integral_const_mul, (hterm u).2]
    unfold convPintCode
    ring
  -- Step 2: `Fprod d (Fin.append ![u] x) = familyCoeff G L c (d - u) (a - x) * familyCoeff H L c u x`
  have hsub_app (d u : L.carrier) (x : Fin n → L.carrier) :
      Fin.append ![d] a - Fin.append ![u] x = Fin.append ![d - u] (a - x) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Subsingleton.elim j 0]; simp [Fin.append_left]
    · simp [Fin.append_right]
  have hFprod_app (d u : L.carrier) (x : Fin n → L.carrier) :
      Fprod d (Fin.append ![u] x) =
        familyCoeff G L c (d - u) (a - x) * familyCoeff H L c u x := by
    dsimp only [Fprod]
    rw [hsub_app d u x]
    have h0 (t : L.carrier) (z : Fin n → L.carrier) : (Fin.append ![t] z) 0 = t := rfl
    have h1 (t : L.carrier) (z : Fin n → L.carrier) : (Fin.append ![t] z) ∘ Fin.natAdd 1 = z :=
      funext (Fin.append_right ![t] z)
    rw [h0, h1, h0, h1]
  -- Step 3: slice integrability in `x` via `integrable_slice_of_mmInv`
  have hint_slice (d u₀ : L.carrier) :
      Integrable (fun x : Fin n → L.carrier =>
        familyCoeff G L c (d - u₀) (a - x) * familyCoeff H L c u₀ x) (dxMeasure L.carrier n) := by
    have h := integrable_slice_of_mmInv (hPint d).1 (fun u e x he => by
      rw [hFprod_app, hFprod_app]
      have h1 : d - (u + e) = (d - u) + (-e) := by ring
      rw [h1, hG_mm (d - u) (-e) (a - x) ((mmSub L.carrier).neg_mem he), hH_mm u e x he]) u₀
    simpa only [hFprod_app] using h
  -- Step 4: rewrite `qConvCoeff G H L c d a` as `∫ x, ∑ u ∈ S_u, G(d - out u, a - x) * H(out u, x)`
  have hqConv_int (d : L.carrier) :
      qConvCoeff G H L c d a =
        ∫ x : Fin n → L.carrier,
          (∑ u ∈ S_u, familyCoeff G L c (d - Quotient.out u) (a - x) *
            familyCoeff H L c (Quotient.out u) x) ∂(dxMeasure L.carrier n) := by
    rw [(hPint d).2, integral_dxMeasure_append_comm L.carrier (hPint d).1, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hinner : (fun u : Fin 1 → L.carrier => Fprod d (Fin.append u x)) =
        fun u => familyCoeff G L c (d - u 0) (a - x) * familyCoeff H L c (u 0) x := by
      funext u
      have hu : u = ![u 0] := funext fun j => by rw [Subsingleton.elim j 0]; rfl
      conv_lhs => rw [hu, hFprod_app]
    dsimp only
    rw [hinner]
    rw [integral_dx1_mul_inv_qInvSqrt_eq_finsum L.carrier
      (f := fun u => familyCoeff G L c (d - u) (a - x) * familyCoeff H L c u x)
      (fun u e he => by
        have h1 : d - (u + e) = (d - u) + (-e) := by ring
        rw [h1, hG_mm (d - u) (-e) (a - x) ((mmSub L.carrier).neg_mem he), hH_mm u e x he])
      m_d (fun u hu => by rw [hH_dvan u x hu, mul_zero])]
    exact finsum_eq_sum_of_support_subset (s := S_u) _ (fun u hu => by
      by_contra hnot
      exact hu (by dsimp only; rw [hH_dvan (Quotient.out u) x (fun h => hnot ((hmemS u).mpr h)), mul_zero]))
  -- Step 5: vanishing for `q ∉ S_u`
  have hq_van (q : L.carrier ⧸ mmSub L.carrier) (hq : q ∉ S_u) (u : L.carrier ⧸ mmSub L.carrier)
      (x : Fin n → L.carrier) :
      familyCoeff G L c (Quotient.out q - Quotient.out u) (a - x) *
        familyCoeff H L c (Quotient.out u) x = 0 := by
    by_cases hu : Quotient.out u ∈ fracIdeal L.carrier m_d
    · have hqu : Quotient.out q - Quotient.out u ∉ fracIdeal L.carrier m_d := by
        intro hmem
        have heq : Quotient.out q = (Quotient.out q - Quotient.out u) + Quotient.out u := by ring
        exact hq ((hmemS q).mpr (heq ▸ add_mem_fracIdeal L.carrier hmem hu))
      rw [hG_dvan _ _ hqu, zero_mul]
    · rw [hH_dvan _ _ hu, mul_zero]
  -- Step 6: `Hfg.loc L ψ c a = spPsi (fun d => qConvCoeff G H L c d a) ψ` via `𝒪`-invariance
  let hfinFg := finite_quotient_fracIdeal L.carrier (ordZ L.carrier uFg)
  let S_Fg : Finset (L.carrier ⧸ mmSub L.carrier) := hfinFg.toFinset
  have hsuppFg : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      familyCoeff Hfg L c (Quotient.out q) a).Finite :=
    S_Fg.finite_toSet.subset fun q hq => by
      by_contra hnot
      have hlt : vL L.carrier uFg < vL L.carrier (Quotient.out q) :=
        not_le.mp (fun hle => hnot (hfinFg.mem_toFinset.mpr ((mem_fracIdeal_ordZ_iff huFg_ne _).mpr hle)))
      apply hq
      unfold familyCoeff
      exact Finset.sum_eq_zero fun j _ => by rw [huFg j (Quotient.out q) a hlt]; simp
  have hsuppQ : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      qConvCoeff G H L c (Quotient.out q) a).Finite :=
    S_u.finite_toSet.subset fun q hq => by
      by_contra hnot
      apply hq
      dsimp only
      rw [hqConv_int (Quotient.out q)]
      exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => by
        dsimp only
        exact Finset.sum_eq_zero fun u _ => hq_van q hnot u x)
  rw [loc_eq_spPsi, spPsi_eq_of_sub_invariant (g := fun d => qConvCoeff G H L c d a) hsuppFg hsuppQ hoo hψ]
  -- Step 7: interchange finite sums over `S_u` with `∫ x ∂dx` and shift `q ↦ q' + u`
  unfold spPsi
  have htermC (q : L.carrier ⧸ mmSub L.carrier) :
      (qConvCoeff G H L c (Quotient.out q) a : ℂ) * ψ (Quotient.out q) =
        ∫ x : Fin n → L.carrier,
          (∑ u ∈ S_u,
            ((familyCoeff G L c (Quotient.out q - Quotient.out u) (a - x) : ℂ) *
              (familyCoeff H L c (Quotient.out u) x : ℂ)) * ψ (Quotient.out q))
          ∂(dxMeasure L.carrier n) := by
    rw [hqConv_int (Quotient.out q), ← integral_complex_ofReal, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  have hint_qu (q u : L.carrier ⧸ mmSub L.carrier) :
      Integrable (fun x : Fin n → L.carrier =>
        ((familyCoeff G L c (Quotient.out q - Quotient.out u) (a - x) : ℂ) *
          (familyCoeff H L c (Quotient.out u) x : ℂ)) * ψ (Quotient.out q))
        (dxMeasure L.carrier n) := by
    have h := (Complex.ofRealCLM.integrable_comp (hint_slice (Quotient.out q) (Quotient.out u))).mul_const
      (ψ (Quotient.out q))
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul] using h
  simp_rw [htermC]
  rw [finsum_eq_sum_of_support_subset (s := S_u) _ (fun q hq => by
    by_contra hnot
    apply hq
    dsimp only
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => by
      dsimp only
      exact Finset.sum_eq_zero fun u _ => by
        rw [← Complex.ofReal_mul, hq_van q hnot u x]; simp))]
  rw [← integral_finsetSum S_u (fun q _ => integrable_finsetSum S_u fun u _ => hint_qu q u)]
  unfold convDx
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Finset.sum_comm]
  have hinner_u (u : L.carrier ⧸ mmSub L.carrier) :
      ∑ q ∈ S_u,
        ((familyCoeff G L c (Quotient.out q - Quotient.out u) (a - x) : ℂ) *
          (familyCoeff H L c (Quotient.out u) x : ℂ)) * ψ (Quotient.out q) =
      ((familyCoeff H L c (Quotient.out u) x : ℂ) * ψ (Quotient.out u)) *
        (∑ q' ∈ S_u,
          (familyCoeff G L c (Quotient.out q') (a - x) : ℂ) * ψ (Quotient.out q')) := by
    rw [← finsum_eq_sum_of_support_subset (s := S_u) _ (fun q hq => by
      by_contra hnot
      exact hq (by dsimp only; rw [← Complex.ofReal_mul, hq_van q hnot u x]; simp))]
    rw [← finsum_comp_equiv (Equiv.addRight u)]
    have hsh (q' : L.carrier ⧸ mmSub L.carrier) :
        ((familyCoeff G L c (Quotient.out (q' + u) - Quotient.out u) (a - x) : ℂ) *
            (familyCoeff H L c (Quotient.out u) x : ℂ)) * ψ (Quotient.out (q' + u)) =
        ((familyCoeff H L c (Quotient.out u) x : ℂ) * ψ (Quotient.out u)) *
          ((familyCoeff G L c (Quotient.out q') (a - x) : ℂ) * ψ (Quotient.out q')) := by
      have hdiff : Quotient.out (q' + u) - Quotient.out u - Quotient.out q' ∈ maxIdeal L.carrier := by
        have hmk : QuotientAddGroup.mk (s := mmSub L.carrier) (Quotient.out u) = u := Quotient.out_eq u
        have h := quotient_out_add_sub_mem_maxIdeal' q' (Quotient.out u)
        rwa [hmk] at h
      have heq : Quotient.out (q' + u) - Quotient.out u =
          Quotient.out q' + (Quotient.out (q' + u) - Quotient.out u - Quotient.out q') := by ring
      rw [heq, hG_mm _ _ _ hdiff, psi_quotient_out_add L.carrier hψ q' u]
      ring
    simp_rw [Equiv.coe_addRight, hsh]
    rw [finsum_eq_sum_of_support_subset (s := S_u) _ (fun q' hq' => by
      by_contra hnot
      exact hq' (by dsimp only; rw [hG_dvan (Quotient.out q') (a - x) (fun h => hnot ((hmemS q').mpr h))]; simp))]
    rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun u _ => hinner_u u, ← Finset.sum_mul]
  congr 1
  · rw [loc_eq_spPsi]
    exact (finsum_eq_sum_of_support_subset (s := S_u) _ (fun u hu => by
      by_contra hnot
      exact hu (by dsimp only; rw [hH_dvan (Quotient.out u) x (fun h => hnot ((hmemS u).mpr h))]; simp))).symm
  · rw [loc_eq_spPsi]
    exact (finsum_eq_sum_of_support_subset (s := S_u) _ (fun q' hq' => by
      by_contra hnot
      exact hq' (by dsimp only; rw [hG_dvan (Quotient.out q') (a - x) (fun h => hnot ((hmemS q').mpr h))]; simp))).symm

end ConvBridge

end SpecializingHK.PaperIII.Section3.SchwartzFamiliesAux
