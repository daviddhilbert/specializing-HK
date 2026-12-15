import SpecializingHK.PaperIII.Section3.SchwartzFamiliesAuxCodes

/-!
# Auxiliary proof of Proposition 3.6 (2) for definable families

Fourier transform in a subset of the variables (`proposition_3_6_2_families_aux`):
1. `twistTransport`: the `Bounded.Transport` realizing `FourierSection4.Bdd.twist` over `T`.
2. `twistCode` and `twistPintCode`: uniform quantifier-free codes with parameters `(c, y)` for
   the twisted objects and their `x`-partial integrals (`leb (twist ...)`), with exact ambient
   realization and exact local fibre volumes.
3. `proposition_3_6_2_families_aux`: specializes `valueKCC_fourierIFn` via `bridge_fixed_base_codes'`
   to `𝒪`-invariance of `Hhat_coeff - T_coeff`, uses `integral_paramFibre_signedPint` to identify
   `T_coeff` with the `dx`-integral, and interchanges the finite character sum with the integral.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section3 DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace SpecializingHK.PaperIII.Section3.SchwartzFamiliesAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi fracIdeal dot)
open SpecializingHK.PaperII.Section5.CertificateCodes
open SpecializingHK.PaperIII.Section3.SchwartzAux

/-! ### The twist transport -/

section TwistTransport

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- List-iterated twist transport corresponding to `FourierSection4.Bdd.twistL`. -/
def twistTransportL (T : Setting M) {n : ℕ} (y : Fin n → VF M)
    (hy : ∀ i, (y i).val ∈ (T.C.base : Set M)) :
    List (Fin n) → Bounded.Transport (M := M) (T.C.base : Set M) (1 + n)
  | [] => Bounded.Transport.id
  | i :: l =>
      (T.unaryTransport (dI n) (xI i) (xI_ne_dI i) 1 (y i) one_ne_zero T.one_mem_base (hy i)).comp
        (twistTransportL T y hy l)

/-- The twist transport corresponding to `FourierSection4.Bdd.twist`. -/
def twistTransport (T : Setting M) {n : ℕ} (y : Fin n → VF M)
    (hy : ∀ i, (y i).val ∈ (T.C.base : Set M)) :
    Bounded.Transport (M := M) (T.C.base : Set M) (1 + n) :=
  twistTransportL T y hy (List.finRange n)

theorem twistTransportL_pt (T : Setting M) {n : ℕ} (y : Fin n → VF M)
    (hy : ∀ i, (y i).val ∈ (T.C.base : Set M)) (l : List (Fin n)) (p : Fin (1 + n) → VF M) :
    (twistTransportL T y hy l).pt p = twPt y l p := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih => exact ih _

theorem twistTransport_pt (T : Setting M) {n : ℕ} (y : Fin n → VF M)
    (hy : ∀ i, (y i).val ∈ (T.C.base : Set M)) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    (twistTransport T y hy).pt (Fin.append d x) =
      Fin.append (cst (d 0 - ∑ i, y i * x i)) x := by
  rw [twistTransport, twistTransportL_pt, twPt_append, sum_finRange_eq]

theorem twistL_eq_push (T : Setting M) {n : ℕ} (y : Fin n → VF M)
    (hy : ∀ i, (y i).val ∈ (T.C.base : Set M)) (l : List (Fin n)) (F : T.Fun (1 + n)) :
    twistL T y hy l F =
      Bounded.Fn.push T.hc (ModelValueGroup M) (twistTransportL T y hy l) F := by
  induction l with
  | nil => exact (fn_push_id T.hc F).symm
  | cons i l ih =>
      rw [twistL, Setting.Fun.unary, twistTransportL, fn_push_comp, ih]

theorem leb_twist_signedRep (T : Setting M) {n r : ℕ} (y : Fin n → VF M)
    (hy : ∀ i, (y i).val ∈ (T.C.base : Set M))
    (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (j : Fin r) → DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + k j)) :
    leb (FourierSection4.Bdd.twist T y hy (Quotient.mk _ (signedRep k ε X))) =
      Quotient.mk _ (signedRep (fun j => n + k j) ε
        (fun j => Bounded.permObj (finCongr (Nat.add_assoc 1 n (k j)))
          ((twistTransport T y hy).push (k j) (X j)))) := by
  rw [leb, FourierSection4.Bdd.twist, twistL_eq_push]
  change Setting.Fun.pint T (n := 1) (m := n)
    (Quotient.mk _ (Bounded.Rep.push (twistTransport T y hy) (signedRep k ε X))) = _
  rw [push_signedRep]
  exact congrArg (Quotient.mk _) (pint_signedRep k ε (fun j => (twistTransport T y hy).push (k j) (X j)))

end TwistTransport

/-! ### Uniform quantifier-free code for the twist -/

section TwistCode

def vfZeroT' {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfZero) Fin.elim0
def vfAddT' {α : Type} (t₁ t₂ : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfAdd) ![t₁, t₂]
def vfMulT' {α : Type} (t₁ t₂ : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfMul) ![t₁, t₂]
def vfNegT' {α : Type} (t : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfNeg) ![t]

theorem realize_vfZeroT' {K U α : Type} [Zero K] [LRV.Structure U]
    (pack : K → U) (hzero : Structure.funMap (L := LRV) (M := U) Fn.vfZero Fin.elim0 = pack 0)
    (pt : U) (s : α → U) :
    (vfZeroT' : LRVpt.Term α).realize (M := Pointed U pt) s = pack 0 := by
  change Structure.funMap (L := LRV) (M := U) Fn.vfZero _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := U) Fn.vfZero)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → U))).trans hzero

theorem realize_vfAddT' {K U α : Type} [Add K] [LRV.Structure U]
    (pack : K → U) (hadd : ∀ x₁ x₂ : K, iVFAdd (pack x₁) (pack x₂) = pack (x₁ + x₂))
    (pt : U) (s : α → U) (t₁ t₂ : LRVpt.Term α) (x₁ x₂ : K)
    (h₁ : t₁.realize (M := Pointed U pt) s = pack x₁)
    (h₂ : t₂.realize (M := Pointed U pt) s = pack x₂) :
    (vfAddT' t₁ t₂).realize (M := Pointed U pt) s = pack (x₁ + x₂) := by
  refine (Term.realize_functions_apply₂ (M := Pointed U pt) (f := Sum.inl Fn.vfAdd)
    (t₁ := t₁) (t₂ := t₂) (v := s)).trans ?_
  change iVFAdd (t₁.realize (M := Pointed U pt) s) (t₂.realize (M := Pointed U pt) s) = _
  rw [h₁, h₂, hadd]

theorem realize_vfMulT' {K U α : Type} [Mul K] [LRV.Structure U]
    (pack : K → U) (hmul : ∀ x₁ x₂ : K, iVFMul (pack x₁) (pack x₂) = pack (x₁ * x₂))
    (pt : U) (s : α → U) (t₁ t₂ : LRVpt.Term α) (x₁ x₂ : K)
    (h₁ : t₁.realize (M := Pointed U pt) s = pack x₁)
    (h₂ : t₂.realize (M := Pointed U pt) s = pack x₂) :
    (vfMulT' t₁ t₂).realize (M := Pointed U pt) s = pack (x₁ * x₂) := by
  refine (Term.realize_functions_apply₂ (M := Pointed U pt) (f := Sum.inl Fn.vfMul)
    (t₁ := t₁) (t₂ := t₂) (v := s)).trans ?_
  change iVFMul (t₁.realize (M := Pointed U pt) s) (t₂.realize (M := Pointed U pt) s) = _
  rw [h₁, h₂, hmul]

theorem realize_vfNegT' {K U α : Type} [Neg K] [LRV.Structure U]
    (pack : K → U) (hneg : ∀ x : K, iVFNeg (pack x) = pack (-x))
    (pt : U) (s : α → U) (t : LRVpt.Term α) (x : K)
    (ht : t.realize (M := Pointed U pt) s = pack x) :
    (vfNegT' t).realize (M := Pointed U pt) s = pack (-x) := by
  refine (Term.realize_functions_apply₁ (M := Pointed U pt) (f := Sum.inl Fn.vfNeg)
    (t := t) (v := s)).trans ?_
  change iVFNeg (t.realize (M := Pointed U pt) s) = _
  rw [ht, hneg]

private abbrev TwistCtx (m n : ℕ) := (Fin (m + n) ⊕ Fin 0) ⊕ (Fin (1 + n) ⊕ Fin 0)

private def twistDotTerm (m n : ℕ) : List (Fin n) → LRVpt.Term (TwistCtx m n)
  | [] => vfZeroT'
  | i :: l =>
      vfAddT'
        (vfMulT' (Term.var (Sum.inl (Sum.inl (Fin.natAdd m i))))
                 (Term.var (Sum.inr (Sum.inl (Fin.natAdd 1 i)))))
        (twistDotTerm m n l)

private theorem realize_twistDotTerm {K U : Type} [CommRing K] [LRV.Structure U]
    (pack : K → U)
    (hzero : Structure.funMap (L := LRV) (M := U) Fn.vfZero Fin.elim0 = pack 0)
    (hadd : ∀ x₁ x₂ : K, iVFAdd (pack x₁) (pack x₂) = pack (x₁ + x₂))
    (hmul : ∀ x₁ x₂ : K, iVFMul (pack x₁) (pack x₂) = pack (x₁ * x₂))
    (pt : U) {m n : ℕ} (c : Fin m → K) (y : Fin n → K) (d : Fin 1 → K) (x : Fin n → K) :
    ∀ l : List (Fin n),
      (twistDotTerm m n l).realize (M := Pointed U pt)
          (Sum.elim (Sum.elim (pack ∘ Fin.append c y) Fin.elim0)
                    (Sum.elim (pack ∘ Fin.append d x) Fin.elim0)) =
        pack (l.map fun i => y i * x i).sum
  | [] => realize_vfZeroT' pack hzero pt _
  | i :: l => by
      rw [twistDotTerm, List.map_cons, List.sum_cons]
      refine realize_vfAddT' pack hadd pt _ _ _ _ _ ?_
        (realize_twistDotTerm pack hzero hadd hmul pt c y d x l)
      refine realize_vfMulT' pack hmul pt _ _ _ _ _ ?_ ?_
      · simp [Term.realize_var, Fin.append_right]
      · simp [Term.realize_var, Fin.append_right]

/-- Parameter substitution projecting `(c, y) ↦ c`. -/
def twistParamSubst (m n : ℕ) : Fin m → LRVpt.Term (Fin (m + n) ⊕ Fin 0) :=
  fun i => Term.var (Sum.inl (Fin.castAdd n i))

/-- VF substitution sending `(c, y; d, x) ↦ (d - ∑ i, y i * x i, x)`. -/
def twistVFSubst (m n : ℕ) : Fin (1 + n) → LRVpt.Term (TwistCtx m n) :=
  Fin.addCases
    (fun _ => vfAddT' (Term.var (Sum.inr (Sum.inl (Fin.castAdd n 0))))
      (vfNegT' (twistDotTerm m n (List.finRange n))))
    (fun i => Term.var (Sum.inr (Sum.inl (Fin.natAdd 1 i))))

/-- Uniform quantifier-free code with parameters `(c, y)` for the twisted object. -/
def twistCode {m n k : ℕ} (c : VFCode m 0 ((1 + n) + k)) : VFCode (m + n) 0 ((1 + n) + k) :=
  substTransportCode c (twistParamSubst m n) (twistVFSubst m n)

/-- Uniform quantifier-free code with parameters `(c, y)` for `leb (twist ...)`. -/
def twistPintCode {m n k : ℕ} (c : VFCode m 0 ((1 + n) + k)) : VFCode (m + n) 0 (1 + (n + k)) :=
  reindexParamCode (Nat.add_assoc 1 n k) (twistCode c)

theorem twistCode_isQF {m n k : ℕ} {c : VFCode m 0 ((1 + n) + k)} (hcq : c.IsQF) :
    (twistCode c).IsQF :=
  substTransportCode_isQF hcq _ _

theorem twistPintCode_isQF {m n k : ℕ} {c : VFCode m 0 ((1 + n) + k)} (hcq : c.IsQF) :
    (twistPintCode c).IsQF :=
  reindexParamCode_isQF _ _ (twistCode_isQF hcq)

theorem twistCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (T : Setting M) {m n k : ℕ} (c₀ : Fin m → VF M) (y : Fin n → VF M)
    (hy : ∀ i, (y i).val ∈ (T.C.base : Set M))
    (X : DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + k))
    (code : VFCode m 0 ((1 + n) + k))
    (C : GammaGroundContext M) (hC : (T.C.base : Set M) ⊆ (C.real : Set M))
    (hcX : code.RealizesIn hc C.base ϖ (vfAssign c₀)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC X))) :
    (twistCode code).RealizesIn hc C.base ϖ (vfAssign (Fin.append c₀ y))
      (Corollary727.forgetMVF C hc (Bounded.extObj hC ((twistTransport T y hy).push k X))) := by
  let FM := ambientField (K := M)
  refine substTransportCode_realizesIn hc ϖ code (twistParamSubst m n) (twistVFSubst m n)
    (twistTransport T y hy) (Fin.append c₀ y) c₀ ?_ ?_ X C hC hcX
  · intro i
    simp [twistParamSubst, vfAssign, Fin.append_left]
  · intro dx i
    let d : Fin 1 → VF M := dx ∘ Fin.castAdd n
    let x : Fin n → VF M := dx ∘ Fin.natAdd 1
    have hdx : Fin.append d x = dx := Fin.append_castAdd_natAdd (f := dx)
    rw [← hdx, twistTransport_pt]
    let s : TwistCtx m n → M :=
      Sum.elim (Sum.elim (FM.pack ∘ Fin.append c₀ y) Fin.elim0)
               (Sum.elim (FM.pack ∘ Fin.append d x) Fin.elim0)
    have hassign :
        Sum.elim (vfAssign (Fin.append c₀ y)) (Sum.elim (fun j => (Fin.append d x j).val) Fin.elim0) = s := by
      funext u; rcases u with (j | j) | (j | j)
      · rfl
      · exact j.elim0
      · rfl
      · exact j.elim0
    rw [hassign]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Subsingleton.elim j 0]
      simp only [twistVFSubst, Fin.addCases_left, Fin.append_left, cst]
      have hdot := realize_twistDotTerm FM.pack FM.zero.symm (fun a b => (FM.add a b).symm)
        (fun a b => (FM.mul a b).symm) ϖ c₀ y d x (List.finRange n)
      rw [← Fin.sum_univ_def] at hdot
      have hneg := realize_vfNegT' FM.pack (fun a => (FM.neg a).symm) ϖ s _ _ hdot
      have hd0 : (Term.var (Sum.inr (Sum.inl (Fin.castAdd n 0))) : LRVpt.Term (TwistCtx m n)).realize
          (M := Pointed M ϖ) s = FM.pack (d 0) := by
        simp [s, Term.realize_var, Fin.append_left]
      have hadd := realize_vfAddT' FM.pack (fun a b => (FM.add a b).symm) ϖ s _ _ _ _ hd0 hneg
      rw [← sub_eq_add_neg] at hadd
      exact hadd
    · simp only [twistVFSubst, Fin.addCases_right, Fin.append_right, Term.realize_var, s,
        Sum.elim_inr, Sum.elim_inl, Function.comp_apply]
      rfl

theorem reindexParamCode_realizesIn_eq {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) {T : Set M}
    {p a b : ℕ} (h : a = b) (X : DiamondCategory.VFObject T a)
    (code : VFCode p 0 a) (c : Fin p → VF M)
    (C : GammaGroundContext M) (hC : T ⊆ (C.real : Set M))
    (hcX : code.RealizesIn hc C.base ϖ (vfAssign c)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC X))) :
    (reindexParamCode h code).RealizesIn hc C.base ϖ (vfAssign c)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (Bounded.permObj (finCongr h) X))) := by
  subst h
  rw [Bounded.permObj_finCongr]
  exact hcX

theorem reindexParamCode_realizesIn_pint {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) {T : Set M}
    {p n₁ n₂ k : ℕ} (X : DiamondCategory.VFObject T ((n₁ + n₂) + k))
    (code : VFCode p 0 ((n₁ + n₂) + k)) (b : Fin p → VF M)
    (C : GammaGroundContext M) (hC : T ⊆ (C.real : Set M))
    (hcX : code.RealizesIn hc C.base ϖ (vfAssign b)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC X))) :
    (reindexParamCode (Nat.add_assoc n₁ n₂ k) code).RealizesIn hc C.base ϖ (vfAssign b)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC
        (Bounded.permObj (finCongr (Nat.add_assoc n₁ n₂ k)) X))) :=
  reindexParamCode_realizesIn_eq hc ϖ (Nat.add_assoc n₁ n₂ k) X code b C hC hcX

theorem paramFibreCode_twistCode_volL {m n k : ℕ} (code : VFCode m 0 ((1 + n) + k))
    (L : PointedLocalField) (c : Fin m → L.carrier) (y : Fin n → L.carrier)
    (d : L.carrier) (x : Fin n → L.carrier) :
    (paramFibreCode (twistCode code)).volL L
        (Fin.append (Fin.append c y) (Fin.append ![d] x)) Fin.elim0 =
      (paramFibreCode code).volL L
        (Fin.append c (Fin.append ![d - dot L.carrier x y] x)) Fin.elim0 := by
  let FL := SpecialTransformations.Section6.ConcreteValued.fieldInterpretation (vL L.carrier)
  refine paramFibreCode_substTransportCode_volL code (twistParamSubst m n) (twistVFSubst m n) L
    (Fin.append c y) c (Fin.append ![d] x) (Fin.append ![d - dot L.carrier x y] x) ?_ ?_
  · intro i
    simp [twistParamSubst, PointedLocalField.assign, mixedAssign, Fin.append_left]
  · intro i
    let s : TwistCtx m n → L.K :=
      Sum.elim (Sum.elim (FL.pack ∘ Fin.append c y) Fin.elim0)
               (Sum.elim (FL.pack ∘ Fin.append ![d] x) Fin.elim0)
    have hassign :
        Sum.elim (L.assign (Fin.append c y) Fin.elim0) (L.assign (Fin.append ![d] x) Fin.elim0) = s := by
      funext u; rcases u with (j | j) | (j | j)
      · rfl
      · exact j.elim0
      · rfl
      · exact j.elim0
    rw [hassign]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Subsingleton.elim j 0]
      simp only [twistVFSubst, Fin.addCases_left, Fin.append_left, Matrix.cons_val_zero]
      have hdot := realize_twistDotTerm FL.pack FL.zero.symm (fun a b => (FL.add a b).symm)
        (fun a b => (FL.mul a b).symm) L.pt c y ![d] x (List.finRange n)
      rw [← Fin.sum_univ_def] at hdot
      have hdot' : (∑ i : Fin n, y i * x i) = dot L.carrier x y :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hdot'] at hdot
      have hneg := realize_vfNegT' FL.pack (fun a => (FL.neg a).symm) L.pt s _ _ hdot
      have hd0 : (Term.var (Sum.inr (Sum.inl (Fin.castAdd n 0))) : LRVpt.Term (TwistCtx m n)).realize
          (M := Pointed L.K L.pt) s = FL.pack d := by
        simp [s, Term.realize_var, Fin.append_left]
      have hadd := realize_vfAddT' FL.pack (fun a b => (FL.add a b).symm) L.pt s _ _ _ _ hd0 hneg
      rw [← sub_eq_add_neg] at hadd
      exact hadd
    · simp only [twistVFSubst, Fin.addCases_right, Fin.append_right, Term.realize_var, s,
        Sum.elim_inr, Sum.elim_inl, Function.comp_apply]
      rfl

end TwistCode

/-! ### `𝒪`-invariance guard and index selectors for `proposition_3_6_2_families` -/

section FourierBridge

open private holds_and holds_le ptValue_rv ptValue_var ptValue_vfSub ptValue_rvOne
  from SpecializingHK.PaperI.Section4.Transfer
open ACVFQE.Models.ConcreteValued (rvMap_eq rvOne_eq le_inr vfNeg_eq vfAdd_eq)

/-- Guard `γ(c) ∧ v(d - d') ≤ 1` on parameters `(c, y, d, d') ∈ VF^{m + (n + 2)}`. -/
def ooGuard {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) :
    LRVpt.Formula (Fin (m + (n + 2)) ⊕ Fin 0) :=
  let t (i : Fin (m + (n + 2))) : LRVpt.Term (Fin (m + (n + 2)) ⊕ Fin 0) := Term.var (Sum.inl i)
  let d := t (Fin.natAdd m (Fin.natAdd n 0))
  let d' := t (Fin.natAdd m (Fin.natAdd n 1))
  γ.relabel (Sum.map (Fin.castAdd (n + 2)) id) ⊓
    PtTerm.le PtTerm.rvOne (PtTerm.rv (PtTerm.vfSub d d'))

theorem ooGuard_isQF {m n : ℕ} {γ : LRVpt.Formula (Fin m ⊕ Fin 0)} (hγ : γ.IsQF) :
    (ooGuard (n := n) γ).IsQF :=
  (isQF_relabel hγ _).inf (BoundedFormula.IsAtomic.rel _ _).isQF

theorem ooGuard_ambient {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (ϖ : M)
    {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (b : Fin (m + (n + 2)) → VF M) :
    Holds ϖ (ooGuard (n := n) γ) (vfAssign b) ↔
      Holds ϖ γ (vfAssign (b ∘ Fin.castAdd (n + 2))) ∧
        b (Fin.natAdd m (Fin.natAdd n 0)) - b (Fin.natAdd m (Fin.natAdd n 1)) ∈ ooSet := by
  unfold ooGuard
  rw [holds_and, AffineAux.holds_relabel, holds_le, ptValue_rvOne, ptValue_rv, ptValue_vfSub,
    ptValue_var, ptValue_var]
  have hcomp : vfAssign b ∘ Sum.map (Fin.castAdd (n + 2)) id =
      vfAssign (b ∘ Fin.castAdd (n + 2)) := by
    funext u
    rcases u with j | j
    · rfl
    · exact j.elim0
  rw [hcomp]
  refine and_congr Iff.rfl ?_
  have hs (x y : VF M) : iVFAdd x.val (iVFNeg y.val) = (x - y).val := by
    rw [sub_eq_add_neg]; rfl
  change iLe iRVOne (iRv (iVFAdd (b _).val (iVFNeg (b _).val))) ↔ _
  rw [hs, ← SpecialTransformations.Milestone0.RVCalc.rv_one (show M ⊨ Axioms.ACVF from inferInstance)]
  change iLe (iRv (1 : VF M).val)
      (iRv (b (Fin.natAdd m (Fin.natAdd n 0)) - b (Fin.natAdd m (Fin.natAdd n 1))).val) ↔ _
  exact (modelValued_compatible _ (1 : VF M)).trans (by rw [map_one]; exact (mem_ooSet_iff_v _).symm)

theorem ooGuard_local {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0))
    (L : PointedLocalField) (b : Fin (m + (n + 2)) → L.carrier) :
    L.HoldsAt (ooGuard (n := n) γ) b Fin.elim0 ↔
      L.HoldsAt γ (b ∘ Fin.castAdd (n + 2)) Fin.elim0 ∧
        b (Fin.natAdd m (Fin.natAdd n 0)) - b (Fin.natAdd m (Fin.natAdd n 1)) ∈ integers L.carrier := by
  change Holds L.pt (ooGuard (n := n) γ) (L.assign b Fin.elim0) ↔ _
  unfold ooGuard
  rw [holds_and, AffineAux.holds_relabel, holds_le, ptValue_rvOne, ptValue_rv, ptValue_vfSub,
    ptValue_var, ptValue_var]
  have hcomp : L.assign b Fin.elim0 ∘ Sum.map (Fin.castAdd (n + 2)) id =
      L.assign (b ∘ Fin.castAdd (n + 2)) Fin.elim0 := by
    funext u; rcases u with j | j
    · simp [PointedLocalField.assign, mixedAssign]
    · exact j.elim0
  rw [hcomp]
  refine and_congr Iff.rfl ?_
  change iLe iRVOne (iRv (iVFAdd (Sum.inl (b _)) (iVFNeg (Sum.inl (b _))))) ↔ _
  rw [vfNeg_eq, vfAdd_eq, rvMap_eq, rvOne_eq, le_inr, _root_.RVCalc.vrv_rv, _root_.RVCalc.vrv_some,
    map_one, ← sub_eq_add_neg]
  rfl

def hatSelect {m n : ℕ} (s : Fin 2) : Fin (m + (1 + n)) → Fin (m + (n + 2)) :=
  Fin.addCases (Fin.castAdd (n + 2))
    (Fin.addCases (fun _ => Fin.natAdd m (Fin.natAdd n s))
      (fun i => Fin.natAdd m (Fin.castAdd 2 i)))

private def twistSelect {m n : ℕ} (s : Fin 2) : Fin ((m + n) + 1) → Fin (m + (n + 2)) :=
  Fin.addCases
    (Fin.addCases (Fin.castAdd (n + 2)) (fun i => Fin.natAdd m (Fin.castAdd 2 i)))
    (fun _ => Fin.natAdd m (Fin.natAdd n s))

theorem hatSelect_comp {K : Type} {m n : ℕ} (b : Fin (m + (n + 2)) → K) (s : Fin 2) :
    b ∘ hatSelect s =
      Fin.append (b ∘ Fin.castAdd (n + 2))
        (Fin.append ![b (Fin.natAdd m (Fin.natAdd n s))] (fun i => b (Fin.natAdd m (Fin.castAdd 2 i)))) := by
  funext u
  refine Fin.addCases (fun j => ?_) (fun j => ?_) u
  · simp [hatSelect]
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · rw [Subsingleton.elim l 0]; simp [hatSelect]
    · simp [hatSelect]

private theorem twistSelect_comp {K : Type} {m n : ℕ} (b : Fin (m + (n + 2)) → K) (s : Fin 2) :
    b ∘ twistSelect s =
      Fin.append (Fin.append (b ∘ Fin.castAdd (n + 2)) (fun i => b (Fin.natAdd m (Fin.castAdd 2 i))))
        ![b (Fin.natAdd m (Fin.natAdd n s))] := by
  funext u
  refine Fin.addCases (fun j => ?_) (fun j => ?_) u
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> simp [twistSelect]
  · rw [Subsingleton.elim j 0]; simp [twistSelect]

def sgn2 (s : Fin 2) : ℤ := ![1, -1] s

theorem sgn2_eq (s : Fin 2) : sgn2 s = 1 ∨ sgn2 s = -1 := by
  fin_cases s <;> simp [sgn2]

/-- The real coefficient of the twisted partial integral `T_coeff(L, c, y, d)`. -/
def twistPintCoeff {m n : ℕ} (H : KCCFamily m n) (L : PointedLocalField)
    (c : Fin m → L.carrier) (y : Fin n → L.carrier) (d : L.carrier) : ℝ :=
  ∑ i, (H.ε i : ℝ) * qInvSqrt L.carrier ^ (n + H.k i) *
    ((paramFibreCode (twistPintCode (H.code i))).volL L
      (Fin.append (Fin.append c y) ![d]) Fin.elim0).toReal

theorem quotient_out_add_sub_mem_maxIdeal' {K : Type} [Field K] [ValuativeRel K]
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

theorem sum_finSumFinEquiv {a b : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin a ⊕ Fin b → M) :
    (∑ i : Fin (a + b), f (finSumFinEquiv.symm i)) =
      (∑ i : Fin a, f (Sum.inl i)) + (∑ j : Fin b, f (Sum.inr j)) := by
  rw [← finSumFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

set_option maxHeartbeats 1600000 in
include hU hS in
private theorem fourier_ooInv_eventually {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H Hhat : KCCFamily m n)
    (hH : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c))
    (hHhat : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      Hhat.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c)
        (FourierSection4.Bdd.fourierIFn _ n (f c))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 → ∀ (y : Fin n → L.carrier) (d t : L.carrier),
        t ∈ integers L.carrier →
        familyCoeff Hhat L c (d + t) y - twistPintCoeff H L c y (d + t) =
          familyCoeff Hhat L c d y - twistPintCoeff H L c y d := by
  unfold KCCFamily.RepresentsAt at hH hHhat
  choose X F hF hrep hreal using hH
  choose Xhat Fhat hFhat hrephat hrealhat using hHhat
  let U (b : Fin (m + (n + 2)) → VF M) : Setting M := ext0 (fourierSetting hc S) b
  let cOf (b : Fin (m + (n + 2)) → VF M) : Fin m → VF M := b ∘ Fin.castAdd (n + 2)
  let yOf (b : Fin (m + (n + 2)) → VF M) : Fin n → VF M := fun i => b (Fin.natAdd m (Fin.castAdd 2 i))
  let dOf (b : Fin (m + (n + 2)) → VF M) (s : Fin 2) : Fin 1 → VF M := ![b (Fin.natAdd m (Fin.natAdd n s))]
  have hcU (b : Fin (m + (n + 2)) → VF M) (j : Fin m) :
      (cOf b j).val ∈ ((U b).C.base : Set M) := coord_mem_ext0 (S := fourierSetting hc S) b _
  have hyU (b : Fin (m + (n + 2)) → VF M) (i : Fin n) :
      (yOf b i).val ∈ ((U b).C.base : Set M) := coord_mem_ext0 (S := fourierSetting hc S) b _
  have hdU (b : Fin (m + (n + 2)) → VF M) (s : Fin 2) (j : Fin 1) :
      (dOf b s j).val ∈ ((U b).C.base : Set M) := by
    rw [Subsingleton.elim j 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b _
  let Tc (b : Fin (m + (n + 2)) → VF M) : Setting M := (fourierSetting hc S).extendVF (cOf b)
  let Tcy (b : Fin (m + (n + 2)) → VF M) : Setting M := ext0 (Tc b) (yOf b)
  have hTcTcy (b : Fin (m + (n + 2)) → VF M) : ((Tc b).C.base : Set M) ⊆ ((Tcy b).C.base : Set M) :=
    base_subset_ext0 (Tc b) (yOf b)
  have hTcU (b : Fin (m + (n + 2)) → VF M) : ((Tc b).C.base : Set M) ⊆ ((U b).C.base : Set M) :=
    extendVF_fourierSetting_le hc S (base_subset_ext0 (fourierSetting hc S) b) (cOf b) (hcU b)
  have hTcyU (b : Fin (m + (n + 2)) → VF M) : ((Tcy b).C.base : Set M) ⊆ ((U b).C.base : Set M) :=
    ext0_extendVF_le hc S (base_subset_ext0 (fourierSetting hc S) b) (cOf b) (yOf b) (hcU b) (hyU b)
  have hsubHat (b : Fin (m + (n + 2)) → VF M) (s : Fin 2) :
      Bounded.adjoinPt ((Tc b).C.base : Set M) (Fin.append (dOf b s) (yOf b)) ⊆ ((U b).C.base : Set M) :=
    adjoinPt_sub_base (hTcU b) (Fin.append (dOf b s) (yOf b))
      (Fin.addCases (fun j => by simpa only [Fin.append_left] using hdU b s j)
        (fun j => by simpa only [Fin.append_right] using hyU b j))
  have hsubT (b : Fin (m + (n + 2)) → VF M) (s : Fin 2) :
      Bounded.adjoinPt ((Tcy b).C.base : Set M) (dOf b s) ⊆ ((U b).C.base : Set M) :=
    adjoinPt_sub_base (hTcyU b) (dOf b s) (hdU b s)
  let Z (b : Fin (m + (n + 2)) → VF M) (hγc : Holds ϖ γ (vfAssign (cOf b))) (i : Fin H.r) :
      DiamondCategory.VFObject ((Tcy b).C.base : Set M) (1 + (n + H.k i)) :=
    Bounded.permObj (finCongr (Nat.add_assoc 1 n (H.k i)))
      ((twistTransport (Tcy b) (yOf b) (coord_mem_ext0 (S := Tc b) (yOf b))).push (H.k i)
        (Bounded.extObj (hTcTcy b) (X (cOf b) hγc i)))
  let eHat : Fin 2 × Fin Hhat.r ≃ Fin (2 * Hhat.r) := finProdFinEquiv
  let eT : Fin 2 × Fin H.r ≃ Fin (2 * H.r) := finProdFinEquiv
  let degSum : Fin (2 * Hhat.r) ⊕ Fin (2 * H.r) → ℕ :=
    Sum.elim (fun u => Hhat.k (eHat.symm u).2) (fun u => n + H.k (eT.symm u).2)
  let epsSum : Fin (2 * Hhat.r) ⊕ Fin (2 * H.r) → ℤ :=
    Sum.elim
      (fun u => sgn2 (eHat.symm u).1 * Hhat.ε (eHat.symm u).2)
      (fun u => -(sgn2 (eT.symm u).1 * H.ε (eT.symm u).2))
  let degAll (u : Fin (2 * Hhat.r + 2 * H.r)) : ℕ := degSum (finSumFinEquiv.symm u)
  let epsAll (u : Fin (2 * Hhat.r + 2 * H.r)) : ℤ := epsSum (finSumFinEquiv.symm u)
  have hepsAll (u : Fin (2 * Hhat.r + 2 * H.r)) : epsAll u = 1 ∨ epsAll u = -1 := by
    dsimp only [epsAll, epsSum]
    cases finSumFinEquiv.symm u with
    | inl v =>
      rcases sgn2_eq (eHat.symm v).1 with h1 | h1 <;>
        rcases Hhat.hε (eHat.symm v).2 with h2 | h2 <;> simp [h1, h2]
    | inr v =>
      rcases sgn2_eq (eT.symm v).1 with h1 | h1 <;>
        rcases H.hε (eT.symm v).2 with h2 | h2 <;> simp [h1, h2]
  let codeHat (j : Fin 2 × Fin Hhat.r) : VFCode (m + (n + 2)) 0 (Hhat.k j.2) :=
    relabelParams (paramFibreCode (Hhat.code j.2)) (Sum.map (hatSelect j.1) id)
  let codeT (j : Fin 2 × Fin H.r) : VFCode (m + (n + 2)) 0 (n + H.k j.2) :=
    relabelParams (paramFibreCode (twistPintCode (H.code j.2))) (Sum.map (twistSelect j.1) id)
  let codeSum : (s : Fin (2 * Hhat.r) ⊕ Fin (2 * H.r)) → VFCode (m + (n + 2)) 0 (degSum s)
    | Sum.inl v => codeHat (eHat.symm v)
    | Sum.inr v => codeT (eT.symm v)
  let codeAll (u : Fin (2 * Hhat.r + 2 * H.r)) : VFCode (m + (n + 2)) 0 (degAll u) :=
    codeSum (finSumFinEquiv.symm u)
  have hcodeAllQF (u : Fin (2 * Hhat.r + 2 * H.r)) : (codeAll u).IsQF := by
    have hsum : ∀ s : Fin (2 * Hhat.r) ⊕ Fin (2 * H.r), (codeSum s).IsQF := by
      rintro (v | v)
      · exact relabelParams_qf (paramFibreCode_isQF _ (Hhat.qf _)) _
      · exact relabelParams_qf (paramFibreCode_isQF _ (twistPintCode_isQF (H.qf _))) _
    exact hsum (finSumFinEquiv.symm u)
  let Dhat (b : Fin (m + (n + 2)) → VF M) (hb : Holds ϖ (ooGuard (n := n) γ) (vfAssign b))
      (j : Fin 2 × Fin Hhat.r) : DiamondCategory.VFObject ((U b).C.base : Set M) (Hhat.k j.2) :=
    Bounded.extObj (hsubHat b j.1)
      (Bounded.fibreObject (Xhat (cOf b) ((ooGuard_ambient ϖ γ b).mp hb).1 j.2)
        (Fin.append (dOf b j.1) (yOf b)))
  let DT (b : Fin (m + (n + 2)) → VF M) (hb : Holds ϖ (ooGuard (n := n) γ) (vfAssign b))
      (j : Fin 2 × Fin H.r) : DiamondCategory.VFObject ((U b).C.base : Set M) (n + H.k j.2) :=
    Bounded.extObj (hsubT b j.1)
      (Bounded.fibreObject (Z b ((ooGuard_ambient ϖ γ b).mp hb).1 j.2) (dOf b j.1))
  let DSum (b : Fin (m + (n + 2)) → VF M) (hb : Holds ϖ (ooGuard (n := n) γ) (vfAssign b)) :
      (s : Fin (2 * Hhat.r) ⊕ Fin (2 * H.r)) → DiamondCategory.VFObject ((U b).C.base : Set M) (degSum s)
    | Sum.inl v => Dhat b hb (eHat.symm v)
    | Sum.inr v => DT b hb (eT.symm v)
  let DAll (b : Fin (m + (n + 2)) → VF M) (hb : Holds ϖ (ooGuard (n := n) γ) (vfAssign b))
      (u : Fin (2 * Hhat.r + 2 * H.r)) : DiamondCategory.VFObject ((U b).C.base : Set M) (degAll u) :=
    DSum b hb (finSumFinEquiv.symm u)
  obtain ⟨N, hN⟩ := bridge_fixed_base_codes' hc ϖ hU S hS (ooGuard (n := n) γ) (ooGuard_isQF hγ)
    degAll epsAll hepsAll codeAll hcodeAllQF
    (fun b => ((U b).C.base : Set M))
    (fun V b hSV hb => reduce_extendVF_le (fourierSetting hc S) (fourierSetting hc V) b hSV hb)
    DAll
    (fun b hb u C hC => by
      have hsum : ∀ s : Fin (2 * Hhat.r) ⊕ Fin (2 * H.r),
          (codeSum s).RealizesIn hc C.base ϖ (vfAssign b)
            (Corollary727.forgetMVF C hc (Bounded.extObj hC (DSum b hb s))) := by
        rintro (v | v)
        · dsimp only [codeSum, DSum, codeHat, Dhat]
          apply relabelParams_realizesIn'
          have hsel : vfAssign b ∘ Sum.map (hatSelect (eHat.symm v).1) id =
              vfAssign (Fin.append (cOf b) (Fin.append (dOf b (eHat.symm v).1) (yOf b))) := by
            rw [← hatSelect_comp b (eHat.symm v).1]
            funext w
            rcases w with w | w
            · rfl
            · exact w.elim0
          rw [hsel, Bounded.extObj_comp]
          apply paramFibreCode_realizesIn'
          exact hrealhat (cOf b) ((ooGuard_ambient ϖ γ b).mp hb).1 (eHat.symm v).2 C ((hTcU b).trans hC)
        · dsimp only [codeSum, DSum, codeT, DT]
          apply relabelParams_realizesIn'
          have hsel : vfAssign b ∘ Sum.map (twistSelect (eT.symm v).1) id =
              vfAssign (Fin.append (Fin.append (cOf b) (yOf b)) (dOf b (eT.symm v).1)) := by
            rw [← twistSelect_comp b (eT.symm v).1]
            funext w
            rcases w with w | w
            · rfl
            · exact w.elim0
          rw [hsel, Bounded.extObj_comp]
          apply paramFibreCode_realizesIn'
          dsimp only [Z]
          apply reindexParamCode_realizesIn_pint
          apply twistCode_realizesIn hc ϖ (Tcy b) (cOf b) (yOf b)
            (coord_mem_ext0 (S := Tc b) (yOf b))
          rw [Bounded.extObj_comp]
          exact hreal (cOf b) ((ooGuard_ambient ϖ γ b).mp hb).1 (eT.symm v).2 C
            ((hTcTcy b).trans ((hTcyU b).trans hC))
      exact hsum (finSumFinEquiv.symm u))
    (fun b hb => by
      have hγc := ((ooGuard_ambient ϖ γ b).mp hb).1
      have hdd := ((ooGuard_ambient ϖ γ b).mp hb).2
      have hval_eq : valueKCC (Submodule.Quotient.mk (Fhat (cOf b) hγc)) (yOf b) =
          fourierAt (Tcy b) (yOf b) (coord_mem_ext0 (S := Tc b) (yOf b))
            (ifnBc (hTcTcy b) (Submodule.Quotient.mk (F (cOf b) hγc))) := by
        rw [hFhat (cOf b) hγc, valueKCC_fourierIFn, ← hF (cOf b) hγc]
      rw [valueKCC_mk, kccAt, ifnBc_mk, fourierAt_mk, Ideal.Quotient.eq] at hval_eq
      have hinv : FourierSection3.Bdd.Inv (Tcy b) ooSet
          (lastSlice (Tc b) (Fhat (cOf b) hγc).1 (yOf b) -
            leb (FourierSection4.Bdd.twist (Tcy b) (yOf b) (coord_mem_ext0 (S := Tc b) (yOf b))
              (funBc (Tc b) (Tcy b) (hTcTcy b) (F (cOf b) hγc).1))) :=
        (mem_fnVOIdeal _).mp hval_eq
      have hinv_dd := hinv (dOf b 0) (dOf b 1) hdd
      simp only [value_sub_fun] at hinv_dd
      have hbc := hinv_dd.bc_eq (hsubT b 0) (hsubT b 1)
      simp only [map_sub] at hbc
      have hHatVal (s : Fin 2) :
          Bounded.baseChangeKRC hc (ModelValueGroup M) (hsubT b s)
              (Setting.Fun.value (Tcy b) (lastSlice (Tc b) (Fhat (cOf b) hγc).1 (yOf b)) (dOf b s)) =
            ∑ j : Fin Hhat.r, (Hhat.ε j : KR (U b)) *
              Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (Dhat b hb (s, j))) := by
        have hsl := (lastSlice_value (Fhat (cOf b) hγc).1 (yOf b) (dOf b s)).bc_eq
          (hsubT b s) (hsubHat b s)
        rw [hsl, hrephat (cOf b) hγc]
        change Bounded.baseChangeKRC hc (ModelValueGroup M) (hsubHat b s)
          (((signedRep Hhat.k Hhat.ε (Xhat (cOf b) hγc)).pos.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (Fin.append (dOf b s) (yOf b))).sum -
            ((signedRep Hhat.k Hhat.ε (Xhat (cOf b) hγc)).neg.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (Fin.append (dOf b s) (yOf b))).sum) = _
        rw [signedRep_sum Hhat.k Hhat.ε (Xhat (cOf b) hγc) Hhat.hε]
        simp only [map_sum, map_mul, map_intCast, Bounded.valueAt, Tc, Bounded.baseChangeKRC_toKRC,
          Bounded.baseChange_cls]
        rfl
      have hTVal (s : Fin 2) :
          Bounded.baseChangeKRC hc (ModelValueGroup M) (hsubT b s)
              (Setting.Fun.value (Tcy b)
                (leb (FourierSection4.Bdd.twist (Tcy b) (yOf b) (coord_mem_ext0 (S := Tc b) (yOf b))
                  (funBc (Tc b) (Tcy b) (hTcTcy b) (F (cOf b) hγc).1))) (dOf b s)) =
            ∑ i : Fin H.r, (H.ε i : KR (U b)) *
              Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (DT b hb (s, i))) := by
        rw [hrep (cOf b) hγc, funBc_signedRep, leb_twist_signedRep]
        change Bounded.baseChangeKRC hc (ModelValueGroup M) (hsubT b s)
          (((signedRep (fun i => n + H.k i) H.ε (Z b hγc)).pos.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (dOf b s)).sum -
            ((signedRep (fun i => n + H.k i) H.ε (Z b hγc)).neg.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (dOf b s)).sum) = _
        rw [signedRep_sum (fun i => n + H.k i) H.ε (Z b hγc) H.hε]
        simp only [map_sum, map_mul, map_intCast, Bounded.valueAt, Tcy, Tc, Bounded.baseChangeKRC_toKRC,
          Bounded.baseChange_cls]
        rfl
      rw [hHatVal 0, hHatVal 1, hTVal 0, hTVal 1] at hbc
      rw [sum_finSumFinEquiv (f := fun s : Fin (2 * Hhat.r) ⊕ Fin (2 * H.r) =>
        (epsSum s : KR (U b)) * Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (DSum b hb s)))]
      dsimp only [epsSum, DSum, Sum.elim_inl, Sum.elim_inr]
      rw [sum_finProdFinEquiv (f := fun j : Fin 2 × Fin Hhat.r =>
            ((sgn2 j.1 * Hhat.ε j.2 : ℤ) : KR (U b)) *
              Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (Dhat b hb j))),
          sum_finProdFinEquiv (f := fun j : Fin 2 × Fin H.r =>
            ((-(sgn2 j.1 * H.ε j.2) : ℤ) : KR (U b)) *
              Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (DT b hb j)))]
      simp only [Fin.sum_univ_two, sgn2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, neg_mul,
        Int.cast_neg, Finset.sum_neg_distrib]
      have hbc' := sub_eq_zero.mpr hbc
      linear_combination hbc')
  refine ⟨N, fun L hL c hcL y d t ht => ?_⟩
  let b : Fin (m + (n + 2)) → L.carrier := Fin.append c (Fin.append y ![d + t, d])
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
  rw [sum_finSumFinEquiv (f := fun s : Fin (2 * Hhat.r) ⊕ Fin (2 * H.r) =>
    (epsSum s : ℝ) * (qInvSqrt L.carrier ^ degSum s * ((codeSum s).volL L b Fin.elim0).toReal))] at hid
  dsimp only [epsSum, degSum, codeSum, Sum.elim_inl, Sum.elim_inr] at hid
  rw [sum_finProdFinEquiv (f := fun j : Fin 2 × Fin Hhat.r =>
        ((sgn2 j.1 * Hhat.ε j.2 : ℤ) : ℝ) *
          (qInvSqrt L.carrier ^ Hhat.k j.2 * ((codeHat j).volL L b Fin.elim0).toReal)),
      sum_finProdFinEquiv (f := fun j : Fin 2 × Fin H.r =>
        ((-(sgn2 j.1 * H.ε j.2) : ℤ) : ℝ) *
          (qInvSqrt L.carrier ^ (n + H.k j.2) * ((codeT j).volL L b Fin.elim0).toReal))] at hid
  simp only [Fin.sum_univ_two, sgn2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, neg_mul,
    Int.cast_neg, Finset.sum_neg_distrib] at hid
  have hc_eq : b ∘ Fin.castAdd (n + 2) = c := funext fun j => Fin.append_left c _ j
  have hy_eq : (fun j : Fin n => b (Fin.natAdd m (Fin.castAdd 2 j))) = y := by
    funext j; simp [b, Fin.append_right, Fin.append_left]
  have hd0 : b (Fin.natAdd m (Fin.natAdd n 0)) = d + t := by simp [b, Fin.append_right]
  have hd1 : b (Fin.natAdd m (Fin.natAdd n 1)) = d := by simp [b, Fin.append_right]
  have hvolHat (s : Fin 2) (j : Fin Hhat.r) :
      (codeHat (s, j)).volL L b Fin.elim0 =
        (paramFibreCode (Hhat.code j)).volL L
          (Fin.append c (Fin.append ![b (Fin.natAdd m (Fin.natAdd n s))] y)) Fin.elim0 := by
    apply relabelParams_vol
    have hcomp := hatSelect_comp b s
    rw [hc_eq, hy_eq] at hcomp
    funext u; rcases u with u | u
    · change Sum.inl ((b ∘ hatSelect s) u) = _; rw [hcomp]; rfl
    · exact u.elim0
  have hvolT (s : Fin 2) (i : Fin H.r) :
      (codeT (s, i)).volL L b Fin.elim0 =
        (paramFibreCode (twistPintCode (H.code i))).volL L
          (Fin.append (Fin.append c y) ![b (Fin.natAdd m (Fin.natAdd n s))]) Fin.elim0 := by
    apply relabelParams_vol
    have hcomp := twistSelect_comp b s
    rw [hc_eq, hy_eq] at hcomp
    funext u; rcases u with u | u
    · change Sum.inl ((b ∘ twistSelect s) u) = _; rw [hcomp]; rfl
    · exact u.elim0
  simp only [hvolHat, hvolT, hd0, hd1] at hid
  unfold familyCoeff twistPintCoeff
  simp only [mul_assoc]
  linear_combination hid

set_option maxHeartbeats 1600000 in
include hU hS in
/-- **Proposition 3.6 (2) for definable families** (proved). -/
theorem proposition_3_6_2_families_aux {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H Hhat : KCCFamily m n)
    (hH : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c))
    (hHhat : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      Hhat.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c)
        (FourierSection4.Bdd.fourierIFn _ n (f c))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 → ∀ y : Fin n → L.carrier,
        Hhat.loc L ψ c y = fourierDx L.carrier ψ (H.loc L ψ c) y := by
  let γ' : LRVpt.Formula (Fin (m + n) ⊕ Fin 0) := γ.relabel (Sum.map (Fin.castAdd n) id)
  have hγ' : γ'.IsQF := isQF_relabel hγ _
  have hγ'_model (q : Fin (m + n) → VF M) (hq : Holds ϖ γ' (vfAssign q)) :
      Holds ϖ γ (vfAssign (q ∘ Fin.castAdd n)) := by
    rw [AffineAux.holds_relabel] at hq
    have he : vfAssign q ∘ Sum.map (Fin.castAdd n) id = vfAssign (q ∘ Fin.castAdd n) := by
      funext u
      rcases u with j | j
      · rfl
      · exact j.elim0
    rwa [he] at hq
  have hγ'_local (L : PointedLocalField) (c : Fin m → L.carrier) (y : Fin n → L.carrier)
      (hcL : L.HoldsAt γ c Fin.elim0) : L.HoldsAt γ' (Fin.append c y) Fin.elim0 := by
    change Holds L.pt (γ.relabel (Sum.map (Fin.castAdd n) id)) (L.assign (Fin.append c y) Fin.elim0)
    rw [AffineAux.holds_relabel]
    have he : L.assign (Fin.append c y) Fin.elim0 ∘ Sum.map (Fin.castAdd n) id = L.assign c Fin.elim0 := by
      funext u; rcases u with j | j
      · simp [PointedLocalField.assign, mixedAssign, Fin.append_left]
      · exact j.elim0
    rwa [he]
  -- Extract witnesses from `hH` and `hHhat`
  have hH' := hH
  unfold KCCFamily.RepresentsAt at hH'
  choose X F hF hrep hreal using hH'
  -- Bound 1: `𝔪_L`-invariance of `H`
  obtain ⟨N_mm, hN_mm⟩ := familyMMInv_eventually hc ϖ hU S hS γ hγ f H hH
  -- Bound 2: `𝒪`-invariance of `Hhat - T`
  obtain ⟨N_oo, hN_oo⟩ := fourier_ooInv_eventually hc ϖ hU S hS γ hγ f H Hhat hH hHhat
  -- Bound 3: support radius of `H`
  obtain ⟨N_suppH, hN_suppH⟩ := kccFamilySupportRadius_eventually hc ϖ hU S hS γ hγ H.k H.code H.qf
    (fun c hcM V hV hcV i => by
      have hsub : (((fourierSetting hc S).extendVF c).C.base : Set M) ⊆ (V.base : Set M) :=
        extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hV c hcV
      exact ⟨Bounded.extObj hsub (X c hcM i), hreal c hcM i V.toGammaGroundContext hsub⟩)
  -- Bound 4: support radius of `Hhat`
  obtain ⟨N_suppHat, hN_suppHat⟩ := kccFamilySupportRadius_eventually hc ϖ hU S hS γ hγ
    Hhat.k Hhat.code Hhat.qf (fun c hcM V hV hcV j => by
      obtain ⟨Xhat, _, _, _, hrealhat⟩ := hHhat c hcM
      have hsub : (((fourierSetting hc S).extendVF c).C.base : Set M) ⊆ (V.base : Set M) :=
        extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hV c hcV
      exact ⟨Bounded.extObj hsub (Xhat j), hrealhat j V.toGammaGroundContext hsub⟩)
  -- Bound 5: support radius of `twistCode (H.code i)` (independent of `x`)
  obtain ⟨N_suppT, hN_suppT⟩ := kccFamilySupportRadius_eventually hc ϖ hU S hS γ' hγ' H.k
    (fun i => twistCode (H.code i)) (fun i => twistCode_isQF (H.qf i))
    (fun q hq V hV hqV i => by
      let c := q ∘ Fin.castAdd n
      let y := q ∘ Fin.natAdd m
      have hqeq : Fin.append c y = q := Fin.append_castAdd_natAdd (f := q)
      have hvfq : vfAssign q = vfAssign (Fin.append c y) := congrArg vfAssign hqeq.symm
      have hγc : Holds ϖ γ (vfAssign c) := hγ'_model q hq
      let Tc := (fourierSetting hc S).extendVF c
      let Tcy := ext0 Tc y
      have hTcyV : (Tcy.C.base : Set M) ⊆ (V.base : Set M) :=
        ext0_extendVF_le hc S (V := fourierSetting hc V) hV c y (fun j => hqV _) (fun j => hqV _)
      let Y := (twistTransport Tcy y (coord_mem_ext0 (S := Tc) y)).push (H.k i)
        (Bounded.extObj (base_subset_ext0 Tc y) (X c hγc i))
      refine ⟨Bounded.extObj hTcyV Y, ?_⟩
      rw [hvfq]
      apply twistCode_realizesIn hc ϖ Tcy c y (coord_mem_ext0 (S := Tc) y)
      rw [Bounded.extObj_comp]
      exact hreal c hγc i V.toGammaGroundContext ((base_subset_ext0 Tc y).trans hTcyV))
  -- Bound 6: finiteness of `twistCode (H.code i)` fibre volumes
  have hfin_tw (i : Fin H.r) := familyVolFinite_eventually hc ϖ hU S hS γ' hγ'
    (twistCode (H.code i)) (twistCode_isQF (H.qf i))
    (fun q => ((ext0 ((fourierSetting hc S).extendVF (q ∘ Fin.castAdd n)) (q ∘ Fin.natAdd m)).C.base : Set M))
    (fun V q hSV hq => ext0_extendVF_le hc S (V := fourierSetting hc V) hSV (q ∘ Fin.castAdd n) (q ∘ Fin.natAdd m)
      (fun j => hq _) (fun j => hq _))
    (fun q hq =>
      let Tc := (fourierSetting hc S).extendVF (q ∘ Fin.castAdd n)
      let Tcy := ext0 Tc (q ∘ Fin.natAdd m)
      (twistTransport Tcy (q ∘ Fin.natAdd m) (coord_mem_ext0 (S := Tc) (q ∘ Fin.natAdd m))).push (H.k i)
        (Bounded.extObj (base_subset_ext0 Tc (q ∘ Fin.natAdd m)) (X (q ∘ Fin.castAdd n) (hγ'_model q hq) i)))
    (fun q hq C hC => by
      let c := q ∘ Fin.castAdd n
      let y := q ∘ Fin.natAdd m
      have hqeq : Fin.append c y = q := Fin.append_castAdd_natAdd (f := q)
      have hvfq : vfAssign q = vfAssign (Fin.append c y) := congrArg vfAssign hqeq.symm
      rw [hvfq]
      apply twistCode_realizesIn hc ϖ (ext0 ((fourierSetting hc S).extendVF c) y) c y
        (coord_mem_ext0 (S := (fourierSetting hc S).extendVF c) y)
      rw [Bounded.extObj_comp]
      exact hreal c (hγ'_model q hq) i C ((base_subset_ext0 _ y).trans hC))
  choose N_finTw hN_finTw using hfin_tw
  -- Bound 7: finiteness of `twistPintCode (H.code i)` fibre volumes
  have hfin_pt (i : Fin H.r) := familyVolFinite_eventually hc ϖ hU S hS γ' hγ'
    (twistPintCode (H.code i)) (twistPintCode_isQF (H.qf i))
    (fun q => ((ext0 ((fourierSetting hc S).extendVF (q ∘ Fin.castAdd n)) (q ∘ Fin.natAdd m)).C.base : Set M))
    (fun V q hSV hq => ext0_extendVF_le hc S (V := fourierSetting hc V) hSV (q ∘ Fin.castAdd n) (q ∘ Fin.natAdd m)
      (fun j => hq _) (fun j => hq _))
    (fun q hq =>
      let Tc := (fourierSetting hc S).extendVF (q ∘ Fin.castAdd n)
      let Tcy := ext0 Tc (q ∘ Fin.natAdd m)
      Bounded.permObj (finCongr (Nat.add_assoc 1 n (H.k i)))
        ((twistTransport Tcy (q ∘ Fin.natAdd m) (coord_mem_ext0 (S := Tc) (q ∘ Fin.natAdd m))).push (H.k i)
          (Bounded.extObj (base_subset_ext0 Tc (q ∘ Fin.natAdd m)) (X (q ∘ Fin.castAdd n) (hγ'_model q hq) i))))
    (fun q hq C hC => by
      let c := q ∘ Fin.castAdd n
      let y := q ∘ Fin.natAdd m
      have hqeq : Fin.append c y = q := Fin.append_castAdd_natAdd (f := q)
      have hvfq : vfAssign q = vfAssign (Fin.append c y) := congrArg vfAssign hqeq.symm
      rw [hvfq]
      apply reindexParamCode_realizesIn_pint
      apply twistCode_realizesIn hc ϖ (ext0 ((fourierSetting hc S).extendVF c) y) c y
        (coord_mem_ext0 (S := (fourierSetting hc S).extendVF c) y)
      rw [Bounded.extObj_comp]
      exact hreal c (hγ'_model q hq) i C ((base_subset_ext0 _ y).trans hC))
  choose N_finPt hN_finPt using hfin_pt
  let N := max (max (max N_mm N_oo) (max N_suppH N_suppHat))
    (max N_suppT (max (Finset.univ.sup N_finTw) (Finset.univ.sup N_finPt)))
  refine ⟨N, fun L hL ψ hψ c hcL y => ?_⟩
  have hL_mm : N_mm < L.p := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hL
  have hL_oo : N_oo < L.p := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hL
  have hL_suppH : N_suppH < L.p := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hL
  have hL_suppHat : N_suppHat < L.p := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hL
  have hL_suppT : N_suppT < L.p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hL
  have hL_finTw (i : Fin H.r) : N_finTw i < L.p :=
    lt_of_le_of_lt ((Finset.le_sup (f := N_finTw) (Finset.mem_univ i)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hL
  have hL_finPt (i : Fin H.r) : N_finPt i < L.p :=
    lt_of_le_of_lt ((Finset.le_sup (f := N_finPt) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hL
  have hγcy : L.HoldsAt γ' (Fin.append c y) Fin.elim0 := hγ'_local L c y hcL
  have hH_mm := hN_mm L hL_mm c hcL
  have hoo := hN_oo L hL_oo c hcL y
  obtain ⟨uH, huH_ne, _, huH⟩ := hN_suppH L hL_suppH c hcL
  obtain ⟨uHat, huHat_ne, _, huHat⟩ := hN_suppHat L hL_suppHat c hcL
  obtain ⟨uT, huT_ne, _, huT⟩ := hN_suppT L hL_suppT (Fin.append c y) hγcy
  -- Step 1: express `twistPintCoeff` as the `dx`-integral of `familyCoeff H` and get integrability
  have hPint (d : L.carrier) :
      Integrable (fun x : Fin n → L.carrier =>
        familyCoeff H L c (d - dot L.carrier x y) x) (dxMeasure L.carrier n) ∧
      (∫ x : Fin n → L.carrier,
        familyCoeff H L c (d - dot L.carrier x y) x ∂(dxMeasure L.carrier n)) =
        twistPintCoeff H L c y d := by
    have hterm (i : Fin H.r) := integral_paramFibre_pint (twistCode (H.code i))
      (twistCode_isQF (H.qf i)) L (Fin.append c y) ![d]
      (fun x => hN_finTw i L (hL_finTw i) (Fin.append c y) hγcy (Fin.append ![d] x))
      (hN_finPt i L (hL_finPt i) (Fin.append c y) hγcy ![d])
    have hrew (x : Fin n → L.carrier) :
        familyCoeff H L c (d - dot L.carrier x y) x =
          ∑ i : Fin H.r, (H.ε i : ℝ) * (qInvSqrt L.carrier ^ (H.k i) *
            ((paramFibreCode (twistCode (H.code i))).volL L
              (Fin.append (Fin.append c y) (Fin.append ![d] x)) Fin.elim0).toReal) := by
      unfold familyCoeff
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [paramFibreCode_twistCode_volL, mul_assoc]
    have hfun : (fun x : Fin n → L.carrier => familyCoeff H L c (d - dot L.carrier x y) x) =
        fun x => ∑ i : Fin H.r, (H.ε i : ℝ) * (qInvSqrt L.carrier ^ (H.k i) *
          ((paramFibreCode (twistCode (H.code i))).volL L
            (Fin.append (Fin.append c y) (Fin.append ![d] x)) Fin.elim0).toReal) := funext hrew
    rw [hfun]
    refine ⟨integrable_finsetSum Finset.univ fun i _ => (hterm i).1.const_mul _, ?_⟩
    rw [integral_finsetSum Finset.univ fun i _ => (hterm i).1.const_mul _]
    unfold twistPintCoeff twistPintCode
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, (hterm i).2, mul_assoc]
  -- Step 2: finite quotient sets for `H`, `Hhat`, and `T`
  let hfinH := finite_quotient_fracIdeal L.carrier (ordZ L.carrier uH)
  let S_H : Finset (L.carrier ⧸ mmSub L.carrier) := hfinH.toFinset
  have hvanH (q : L.carrier ⧸ mmSub L.carrier) (hq : q ∉ S_H) (x : Fin n → L.carrier) :
      familyCoeff H L c (Quotient.out q) x = 0 := by
    have hlt : vL L.carrier uH < vL L.carrier (Quotient.out q) :=
      not_le.mp (fun hle => hq (hfinH.mem_toFinset.mpr ((mem_fracIdeal_ordZ_iff huH_ne _).mpr hle)))
    unfold familyCoeff
    exact Finset.sum_eq_zero fun i _ => by rw [huH i (Quotient.out q) x hlt]; simp
  let hfinHat := finite_quotient_fracIdeal L.carrier (ordZ L.carrier uHat)
  let S_Hat : Finset (L.carrier ⧸ mmSub L.carrier) := hfinHat.toFinset
  have hvanHat (q : L.carrier ⧸ mmSub L.carrier) (hq : q ∉ S_Hat) :
      familyCoeff Hhat L c (Quotient.out q) y = 0 := by
    have hlt : vL L.carrier uHat < vL L.carrier (Quotient.out q) :=
      not_le.mp (fun hle => hq (hfinHat.mem_toFinset.mpr ((mem_fracIdeal_ordZ_iff huHat_ne _).mpr hle)))
    unfold familyCoeff
    exact Finset.sum_eq_zero fun j _ => by rw [huHat j (Quotient.out q) y hlt]; simp
  let hfinT := finite_quotient_fracIdeal L.carrier (ordZ L.carrier uT)
  let S_T : Finset (L.carrier ⧸ mmSub L.carrier) := hfinT.toFinset
  have hvanTx (q : L.carrier ⧸ mmSub L.carrier) (hq : q ∉ S_T) (x : Fin n → L.carrier) :
      familyCoeff H L c (Quotient.out q - dot L.carrier x y) x = 0 := by
    have hlt : vL L.carrier uT < vL L.carrier (Quotient.out q) :=
      not_le.mp (fun hle => hq (hfinT.mem_toFinset.mpr ((mem_fracIdeal_ordZ_iff huT_ne _).mpr hle)))
    unfold familyCoeff
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← paramFibreCode_twistCode_volL, huT i (Quotient.out q) x hlt]; simp
  have hvanT (q : L.carrier ⧸ mmSub L.carrier) (hq : q ∉ S_T) :
      twistPintCoeff H L c y (Quotient.out q) = 0 := by
    rw [← (hPint (Quotient.out q)).2]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => hvanTx q hq x)
  -- Step 3: `Hhat.loc L ψ c y = spPsi (twistPintCoeff H L c y) ψ` via `𝒪`-invariance
  have hsuppHat : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      familyCoeff Hhat L c (Quotient.out q) y).Finite :=
    S_Hat.finite_toSet.subset fun q hq => by by_contra hnot; exact hq (hvanHat q hnot)
  have hsuppT : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      twistPintCoeff H L c y (Quotient.out q)).Finite :=
    S_T.finite_toSet.subset fun q hq => by by_contra hnot; exact hq (hvanT q hnot)
  rw [loc_eq_spPsi, spPsi_eq_of_sub_invariant hsuppHat hsuppT hoo hψ]
  -- Step 4: interchange finite sum over `S_T` and `dx`-integral, then shift by `dot x y`
  unfold spPsi
  have htermC (q : L.carrier ⧸ mmSub L.carrier) :
      (twistPintCoeff H L c y (Quotient.out q) : ℂ) * ψ (Quotient.out q) =
        ∫ x : Fin n → L.carrier,
          (familyCoeff H L c (Quotient.out q - dot L.carrier x y) x : ℂ) * ψ (Quotient.out q)
          ∂(dxMeasure L.carrier n) := by
    rw [← (hPint (Quotient.out q)).2, ← integral_complex_ofReal, ← integral_mul_const]
  have hintC (q : L.carrier ⧸ mmSub L.carrier) :
      Integrable (fun x : Fin n → L.carrier =>
        (familyCoeff H L c (Quotient.out q - dot L.carrier x y) x : ℂ) * ψ (Quotient.out q))
        (dxMeasure L.carrier n) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.integrable_comp (hPint (Quotient.out q)).1).mul_const (ψ (Quotient.out q))
  simp_rw [htermC]
  rw [finsum_eq_sum_of_support_subset (s := S_T) _ (fun q hq => by
    by_contra hnot
    apply hq
    dsimp only
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [hvanTx q hnot x]; simp))]
  rw [← integral_finsetSum S_T (fun q _ => hintC q)]
  unfold fourierDx
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← finsum_eq_sum_of_support_subset (s := S_T) _ (fun q hq => by
    by_contra hnot
    exact hq (by dsimp only; rw [hvanTx q hnot x]; simp))]
  let qdot : L.carrier ⧸ mmSub L.carrier :=
    QuotientAddGroup.mk (s := mmSub L.carrier) (dot L.carrier x y)
  rw [← finsum_comp_equiv (Equiv.addRight qdot)]
  have hshift (q : L.carrier ⧸ mmSub L.carrier) :
      (familyCoeff H L c (Quotient.out (q + qdot) - dot L.carrier x y) x : ℂ) *
          ψ (Quotient.out (q + qdot)) =
        ((familyCoeff H L c (Quotient.out q) x : ℂ) * ψ (Quotient.out q)) *
          ψ (dot L.carrier x y) := by
    have hdiff := quotient_out_add_sub_mem_maxIdeal' q (dot L.carrier x y)
    have heq : Quotient.out (q + qdot) - dot L.carrier x y =
        Quotient.out q + (Quotient.out (q + qdot) - dot L.carrier x y - Quotient.out q) := by ring
    rw [heq, hH_mm _ _ x hdiff, psi_quotient_out_add L.carrier hψ q qdot]
    have hψdot : ψ (Quotient.out qdot) = ψ (dot L.carrier x y) := by
      have hsub := quotient_out_sub_mem_maxIdeal L.carrier (dot L.carrier x y)
      have h1 : Quotient.out qdot = dot L.carrier x y + (Quotient.out qdot - dot L.carrier x y) := by ring
      rw [h1, psi_add_maxIdeal L.carrier hψ hsub]
    rw [hψdot]; ring
  simp_rw [Equiv.coe_addRight, hshift]
  rw [finsum_eq_sum_of_support_subset (s := S_H) _ (fun q hq => by
        by_contra hnot; exact hq (by dsimp only; rw [hvanH q hnot x]; simp)),
      ← Finset.sum_mul]
  congr 1
  rw [loc_eq_spPsi]
  exact (finsum_eq_sum_of_support_subset (s := S_H) _ (fun q hq => by
    by_contra hnot; exact hq (by dsimp only; rw [hvanH q hnot x]; simp))).symm

end FourierBridge

end SpecializingHK.PaperIII.Section3.SchwartzFamiliesAux
