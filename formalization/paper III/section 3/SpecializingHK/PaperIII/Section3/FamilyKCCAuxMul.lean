import SpecializingHK.PaperIII.Section3.FamilyKCCAuxIndep

/-!
# Auxiliary lemmas for `FamilyKCC`: Proposition 3.5 (5) for products in definable families

Constructs an explicit uniform `KCCFamily` `qMulFamily H G` representing the pointwise product
`mulIFn _ n (f c) (g c)` of two families represented by `H` and `G`:

1. `paramPullCode` (`_isQF`, `_realizesIn`, `paramFibreCode_paramPullCode_volL`): parameterized
   coordinate pullback along a surjection `c : Fin k → Fin n`;
2. `mulUnaryTransport`, `mulShearCode` (`_isQF`, `_realizesIn`, `paramFibreCode_mulShearCode_volL`):
   single unary shear `(d, a, y) ↦ (d - y, a, y)`;
3. `pullRep_signedRep`, `mulFun_signedRep`, `qMulFamily`, `qMulFamily_representsAt`:
   explicit signed representative and `KCCFamily` for `mulIFn`;
4. `proposition_3_5_family_mul_aux`: compares `Hm` with `qMulFamily H G` via
   `proposition_3_5_family_indep_aux`, evaluates `familyCoeff (qMulFamily H G)` as a 1D `dx`-integral
   via `integral_paramFibre_signedPint`, converts to a `finsum` over `L ⧸ 𝔪_L` via
   `integral_dx1_mul_inv_qInvSqrt_eq_finsum`, and finishes by `spPsi_eq_mul_of_convolution`.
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

namespace SpecializingHK.PaperIII.Section3.FamilyKCCAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi lt_ord_iff_add_one_le_ord)
open SpecializingHK.PaperII.Section5.CertificateCodes
open SpecializingHK.PaperIII.Section3.SchwartzAux
open SpecializingHK.PaperIII.Section3.SchwartzFamiliesAux

/-! ### Parameterized coordinate pullbacks -/

section ParamPull

private def paramPullVars {p k n m r : ℕ} (c : Fin k → Fin n) :
    (Fin p ⊕ Fin 0) ⊕ (Fin (k + m) ⊕ Fin r) →
      (Fin p ⊕ Fin 0) ⊕ (Fin (n + m) ⊕ Fin r) :=
  Sum.map id (Sum.map (liftC c m) id)

/-- Parameterized coordinate pullback code along `c : Fin k → Fin n`. -/
def paramPullCode {p k n m : ℕ} (c : Fin k → Fin n) (A : VFCode p 0 (k + m)) :
    VFCode p 0 (n + m) where
  m := A.m
  dom := A.dom.relabel (paramPullVars c)
  form := A.form.relabel (paramPullVars c)

theorem paramPullCode_isQF {p k n m : ℕ} (c : Fin k → Fin n) {A : VFCode p 0 (k + m)}
    (hA : A.IsQF) : (paramPullCode c A).IsQF :=
  ⟨hA.1.relabel (Sum.inl ∘ _), fun j => (hA.2 j).relabel (Sum.inl ∘ _)⟩

theorem paramPullCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (T : Setting M) (ϖ : M) {p k n m : ℕ} (c : Fin k → Fin n) (hsurj : Function.Surjective c)
    (b : Fin p → VF M)
    (X : DiamondCategory.VFObject (T.C.base : Set M) (k + m))
    (A : VFCode p 0 (k + m))
    (C : GammaGroundContext M) (hC : (T.C.base : Set M) ⊆ (C.real : Set M))
    (hA : A.RealizesIn T.hc C.base ϖ (vfAssign b)
      (Corollary727.forgetMVF C T.hc (Bounded.extObj hC X))) :
    (paramPullCode c A).RealizesIn T.hc C.base ϖ (vfAssign b)
      (Corollary727.forgetMVF C T.hc (Bounded.extObj hC
        (Bounded.pullObj T.C.model00 T.hc T.C.uncountable T.C.saturated modelValued_compatible
          (liftC c m) (liftC_surjective c hsurj m) X))) := by
  rcases A with ⟨r, A, ω⟩
  have hr : X.labels = r := hA.arity
  subst r
  refine ⟨rfl, ?_, ?_⟩
  · intro x t
    change (x ∘ liftC c m, t) ∈ X.carrier.carrier ↔
      Holds ϖ (A.relabel (paramPullVars c))
        (Sum.elim (vfAssign b) (Sum.elim (fun i => (x i).val) (fun i => (t i).val)))
    rw [Holds, Formula.realize_relabel]
    simp only [paramPullVars, Sum.elim_comp_map, Function.comp_id]
    exact hA.dom (x ∘ liftC c m) t
  · rintro ⟨⟨x, t⟩, hp⟩
    have hp' : (x ∘ liftC c m, t) ∈ X.carrier.carrier := hp
    obtain ⟨γ, hγ, hω⟩ := hA.form ⟨(x ∘ liftC c m, t), hp'⟩
    refine ⟨γ, fun j => ?_, ?_⟩
    · obtain ⟨u, hu, hv⟩ := hγ j
      refine ⟨u, fun u' hu' => ?_, hv⟩
      simp only [paramPullCode, FormCode.relabel, PresCode.relabel, Holds, Formula.realize_relabel,
        paramPullVars, Sum.elim_comp_map, Function.comp_id]
      exact hu u' hu'
    · exact (Bounded.pullObj_form T.C.model00 T.hc T.C.uncountable T.C.saturated modelValued_compatible
        (liftC c m) (liftC_surjective c hsurj m) X (x, t) hp).trans hω

theorem paramFibreCode_paramPullCode_volL {p k n m : ℕ} (c : Fin k → Fin n)
    (A : VFCode p 0 (k + m)) (L : PointedLocalField)
    (b : Fin p → L.carrier) (a : Fin n → L.carrier) :
    (paramFibreCode (paramPullCode c A)).volL L (Fin.append b a) Fin.elim0 =
      (paramFibreCode A).volL L (Fin.append b (a ∘ c)) Fin.elim0 := by
  rcases A with ⟨r, dom, form⟩
  have hass (u : Fin m → L.carrier) (t : Fin r → L.RV) :
      ((paramFibreCode (paramPullCode c ⟨r, dom, form⟩)).assignL L (Fin.append b a) Fin.elim0 u t ∘
          paramFibreVars p n m r) ∘ paramPullVars c =
        (paramFibreCode ⟨r, dom, form⟩).assignL L (Fin.append b (a ∘ c)) Fin.elim0 u t ∘
          paramFibreVars p k m r := by
    funext i
    rcases i with (j | j) | (j | j)
    · simp [paramPullVars, paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign]
    · exact j.elim0
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp [paramPullVars, paramFibreVars, liftC, VFCode.assignL, PointedLocalField.assign, mixedAssign]
    · rfl
  unfold VFCode.volL
  show (∑' t : Fin r → L.RV, _) = (∑' t : Fin r → L.RV, _)
  congr 1; funext t
  have hdom : (paramFibreCode (paramPullCode c ⟨r, dom, form⟩)).fibreL L (Fin.append b a) Fin.elim0 t =
      (paramFibreCode ⟨r, dom, form⟩).fibreL L (Fin.append b (a ∘ c)) Fin.elim0 t := by
    ext u
    change Holds L.pt ((dom.relabel _).relabel _) _ ↔ Holds L.pt (dom.relabel _) _
    rw [Holds, Formula.realize_relabel, Formula.realize_relabel, Holds, Formula.realize_relabel]
    exact (congrArg (Formula.Realize (M := Pointed L.K L.pt) dom) (hass u t)).to_iff
  rw [hdom]
  congr 1; funext u; congr 1
  unfold VFCode.formL
  show (∑ j : Fin form.r,
      (((form.pres j).relabel (paramPullVars c)).relabel (paramFibreVars p n m r)).valueL L
        ((paramFibreCode (paramPullCode c ⟨r, dom, form⟩)).assignL L (Fin.append b a) Fin.elim0 u t)) =
    (∑ j : Fin form.r,
      ((form.pres j).relabel (paramFibreVars p k m r)).valueL L
        ((paramFibreCode ⟨r, dom, form⟩).assignL L (Fin.append b (a ∘ c)) Fin.elim0 u t))
  apply Finset.sum_congr rfl; intro j _
  rw [valueL_relabel', valueL_relabel', valueL_relabel', hass]

end ParamPull

/-! ### Unary shear transport and `mulFun` on `signedRep` -/

section MulTransport

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The single unary transport `((d, a), y) ↦ ((d - y, a), y)` used in `mulInt`. -/
def mulUnaryTransport (T : Setting M) (n : ℕ) :
    Bounded.Transport (M := M) (T.C.base : Set M) ((1 + n) + 1) :=
  T.unaryTransport (dM n) (yM n) yM_ne_dM 1 1 one_ne_zero T.one_mem_base T.one_mem_base

theorem pullRep_signedRep (T : Setting M) {k n r : ℕ} (c : Fin k → Fin n)
    (hsurj : Function.Surjective c) (deg : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (j : Fin r) → DiamondCategory.VFObject (T.C.base : Set M) (k + deg j)) :
    pullRep c hsurj T (signedRep deg ε X) =
      signedRep deg ε (fun j => Bounded.pullObj T.C.model00 T.hc T.C.uncountable T.C.saturated
        modelValued_compatible (liftC c (deg j)) (liftC_surjective c hsurj (deg j)) (X j)) := by
  unfold pullRep signedRep
  simp only [List.map_filterMap]
  congr 1
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j; split <;> rfl
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j; split <;> rfl

theorem mulFun_signedRep (T : Setting M) {n rH rG : ℕ}
    (kH : Fin rH → ℕ) (εH : Fin rH → ℤ) (hεH : ∀ i, εH i = 1 ∨ εH i = -1)
    (XH : (i : Fin rH) → DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + kH i))
    (kG : Fin rG → ℕ) (εG : Fin rG → ℤ) (hεG : ∀ j, εG j = 1 ∨ εG j = -1)
    (XG : (j : Fin rG) → DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + kG j)) :
    mulFun T (Quotient.mk _ (signedRep kH εH XH)) (Quotient.mk _ (signedRep kG εG XG)) =
      Quotient.mk _ (signedRep
        (fun u : Fin (rH * rG) => (1 + (kH (convIdx u).1 + kG (convIdx u).2)) + 1)
        (fun u : Fin (rH * rG) => εH (convIdx u).1 * εG (convIdx u).2)
        (fun u : Fin (rH * rG) =>
          Bounded.mulObj T.hc
            (Bounded.permObj (finCongr (Nat.add_assoc (1 + n) 1 (kH (convIdx u).1 + kG (convIdx u).2)))
              ((mulUnaryTransport T n).push (kH (convIdx u).1 + kG (convIdx u).2)
                (Bounded.pullObj T.C.model00 T.hc T.C.uncountable T.C.saturated modelValued_compatible
                  (liftC (cM n) (kH (convIdx u).1 + kG (convIdx u).2))
                  (liftC_surjective (cM n) cM_surjective _)
                  (prodObj T.hc (XH (convIdx u).1) (XG (convIdx u).2)))))
            (closedUnitObjT T))) := by
  rw [mulFun, mulInt, mulPre, prodFun_signedRep T kH εH hεH XH kG εG hεG XG]
  change HSMul.hSMul (α := KR T) (β := T.Fun (1 + n)) (qS T)
    (Setting.Fun.pint T (n := 1 + n) (m := 1)
      (Bounded.Fn.push T.hc (ModelValueGroup M) (mulUnaryTransport T n)
        (Quotient.mk _ (pullRep (cM n) cM_surjective T
          (signedRep (fun u : Fin (rH * rG) => kH (convIdx u).1 + kG (convIdx u).2)
            (fun u : Fin (rH * rG) => εH (convIdx u).1 * εG (convIdx u).2)
            (fun u : Fin (rH * rG) => prodObj T.hc (XH (convIdx u).1) (XG (convIdx u).2))))))) = _
  rw [pullRep_signedRep]
  change HSMul.hSMul (α := KR T) (β := T.Fun (1 + n)) (qS T)
    (Setting.Fun.pint T (n := 1 + n) (m := 1)
      (Quotient.mk _ (Bounded.Rep.push (mulUnaryTransport T n) _))) = _
  rw [push_signedRep]
  have hpint := pint_signedRep (S := (T.C.base : Set M)) (n := 1 + n) (m := 1)
    (fun u : Fin (rH * rG) => kH (convIdx u).1 + kG (convIdx u).2)
    (fun u : Fin (rH * rG) => εH (convIdx u).1 * εG (convIdx u).2)
    (fun u : Fin (rH * rG) =>
      (mulUnaryTransport T n).push (kH (convIdx u).1 + kG (convIdx u).2)
        (Bounded.pullObj T.C.model00 T.hc T.C.uncountable T.C.saturated modelValued_compatible
          (liftC (cM n) (kH (convIdx u).1 + kG (convIdx u).2))
          (liftC_surjective (cM n) cM_surjective _)
          (prodObj T.hc (XH (convIdx u).1) (XG (convIdx u).2))))
  change HSMul.hSMul (α := KR T) (β := T.Fun (1 + n)) (qS T)
    (Quotient.mk _ (Bounded.Rep.pint (n := 1 + n) (m := 1) _)) = _
  rw [hpint, ← mk_mulObj_closedUnitObjT T, mulObj_signedRep]

end MulTransport

/-! ### Uniform quantifier-free codes and `qMulFamily` -/

section MulCodes

private abbrev MulShearCtx (m n : ℕ) := (Fin m ⊕ Fin 0) ⊕ (Fin ((1 + n) + 1) ⊕ Fin 0)

/-- VF substitution sending `(c; (d, a), y) ↦ ((d - y, a), y)`. -/
def mulShearVFSubst (m n : ℕ) : Fin ((1 + n) + 1) → LRVpt.Term (MulShearCtx m n) :=
  Fin.addCases
    (Fin.addCases
      (fun _ => vfAddT'
        (Term.var (Sum.inr (Sum.inl (dM n))))
        (vfNegT' (Term.var (Sum.inr (Sum.inl (yM n))))))
      (fun i => Term.var (Sum.inr (Sum.inl (Fin.castAdd 1 (Fin.natAdd 1 i))))))
    (fun j => Term.var (Sum.inr (Sum.inl (Fin.natAdd (1 + n) j))))

/-- Uniform quantifier-free code for the unary shear `((d, a), y) ↦ X((d - y, a), y)`. -/
def mulShearCode {m n k : ℕ} (c : VFCode m 0 (((1 + n) + 1) + k)) :
    VFCode m 0 (((1 + n) + 1) + k) :=
  substTransportCode c (shearParamSubst m) (mulShearVFSubst m n)

theorem mulShearCode_isQF {m n k : ℕ} {c : VFCode m 0 (((1 + n) + 1) + k)} (hcq : c.IsQF) :
    (mulShearCode c).IsQF :=
  substTransportCode_isQF hcq _ _

theorem mulShearCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (T : Setting M) {m n k : ℕ} (c₀ : Fin m → VF M)
    (X : DiamondCategory.VFObject (T.C.base : Set M) (((1 + n) + 1) + k))
    (code : VFCode m 0 (((1 + n) + 1) + k))
    (C : GammaGroundContext M) (hC : (T.C.base : Set M) ⊆ (C.real : Set M))
    (hcX : code.RealizesIn hc C.base ϖ (vfAssign c₀)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC X))) :
    (mulShearCode code).RealizesIn hc C.base ϖ (vfAssign c₀)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC ((mulUnaryTransport T n).push k X))) := by
  let FM := ambientField (K := M)
  refine substTransportCode_realizesIn hc ϖ code (shearParamSubst m) (mulShearVFSubst m n)
    (mulUnaryTransport T n) c₀ c₀ ?_ ?_ X C hC hcX
  · intro i; simp [shearParamSubst, vfAssign]
  · intro w i
    let da : Fin (1 + n) → VF M := w ∘ Fin.castAdd 1
    let d : Fin 1 → VF M := da ∘ Fin.castAdd n
    let a : Fin n → VF M := da ∘ Fin.natAdd 1
    let y : Fin 1 → VF M := w ∘ Fin.natAdd (1 + n)
    have hda : Fin.append d a = da := Fin.append_castAdd_natAdd (f := da)
    have hw : Fin.append (Fin.append d a) y = w := by
      rw [hda]; exact Fin.append_castAdd_natAdd (f := w)
    rw [← hw]
    change (mulShearVFSubst m n i).realize (M := Pointed M ϖ) _ =
      (Bounded.unaryPt (dM n) (yM n) (1 : VF M) 1 (Fin.append (Fin.append d a) y) i).val
    rw [unaryPt_dM]
    let s : MulShearCtx m n → M :=
      Sum.elim (Sum.elim (FM.pack ∘ c₀) Fin.elim0)
               (Sum.elim (FM.pack ∘ Fin.append (Fin.append d a) y) Fin.elim0)
    have hassign :
        Sum.elim (vfAssign c₀) (Sum.elim (fun j => (Fin.append (Fin.append d a) y j).val) Fin.elim0) = s := by
      funext u; rcases u with (j | j) | (j | j)
      · rfl
      · exact j.elim0
      · rfl
      · exact j.elim0
    rw [hassign]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
      · rw [Subsingleton.elim j 0]
        simp only [mulShearVFSubst, Fin.addCases_left, Fin.append_left, Pi.sub_apply]
        have hd0 : (Term.var (Sum.inr (Sum.inl (dM n))) : LRVpt.Term (MulShearCtx m n)).realize
            (M := Pointed M ϖ) s = FM.pack (d 0) := by
          simp [s, dM, Term.realize_var, Fin.append_left]
        have hy0 : (Term.var (Sum.inr (Sum.inl (yM n))) : LRVpt.Term (MulShearCtx m n)).realize
            (M := Pointed M ϖ) s = FM.pack (y 0) := by
          simp [s, yM, Term.realize_var, Fin.append_right]
        have hneg := realize_vfNegT' FM.pack (fun z => (FM.neg z).symm) ϖ s _ _ hy0
        have hadd := realize_vfAddT' FM.pack (fun z₁ z₂ => (FM.add z₁ z₂).symm) ϖ s _ _ _ _ hd0 hneg
        rw [← sub_eq_add_neg] at hadd
        exact hadd
      · simp [mulShearVFSubst, s, Term.realize_var, Fin.append_left, Fin.append_right]; rfl
    · simp [mulShearVFSubst, s, Term.realize_var, Fin.append_right]; rfl

theorem paramFibreCode_mulShearCode_volL {m n k : ℕ} (code : VFCode m 0 (((1 + n) + 1) + k))
    (L : PointedLocalField) (c : Fin m → L.carrier)
    (d y : L.carrier) (a : Fin n → L.carrier) :
    (paramFibreCode (mulShearCode code)).volL L
        (Fin.append c (Fin.append (Fin.append ![d] a) ![y])) Fin.elim0 =
      (paramFibreCode code).volL L
        (Fin.append c (Fin.append (Fin.append ![d - y] a) ![y])) Fin.elim0 := by
  let FL := SpecialTransformations.Section6.ConcreteValued.fieldInterpretation (vL L.carrier)
  refine paramFibreCode_substTransportCode_volL code (shearParamSubst m) (mulShearVFSubst m n) L
    c c (Fin.append (Fin.append ![d] a) ![y]) (Fin.append (Fin.append ![d - y] a) ![y]) ?_ ?_
  · intro i; simp [shearParamSubst, PointedLocalField.assign, mixedAssign]
  · intro i
    let s : MulShearCtx m n → L.K :=
      Sum.elim (Sum.elim (FL.pack ∘ c) Fin.elim0)
               (Sum.elim (FL.pack ∘ Fin.append (Fin.append ![d] a) ![y]) Fin.elim0)
    have hassign :
        Sum.elim (L.assign c Fin.elim0) (L.assign (Fin.append (Fin.append ![d] a) ![y]) Fin.elim0) = s := by
      funext u; rcases u with (j | j) | (j | j)
      · rfl
      · exact j.elim0
      · rfl
      · exact j.elim0
    rw [hassign]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
      · rw [Subsingleton.elim j 0]
        simp only [mulShearVFSubst, Fin.addCases_left, Fin.append_left, Matrix.cons_val_zero]
        have hd0 : (Term.var (Sum.inr (Sum.inl (dM n))) : LRVpt.Term (MulShearCtx m n)).realize
            (M := Pointed L.K L.pt) s = FL.pack d := by
          simp [s, dM, Term.realize_var, Fin.append_left]
        have hy0 : (Term.var (Sum.inr (Sum.inl (yM n))) : LRVpt.Term (MulShearCtx m n)).realize
            (M := Pointed L.K L.pt) s = FL.pack y := by
          simp [s, yM, Term.realize_var, Fin.append_right]
        have hneg := realize_vfNegT' FL.pack (fun z => (FL.neg z).symm) L.pt s _ _ hy0
        have hadd := realize_vfAddT' FL.pack (fun z₁ z₂ => (FL.add z₁ z₂).symm) L.pt s _ _ _ _ hd0 hneg
        rw [← sub_eq_add_neg] at hadd
        exact hadd
      · simp [mulShearVFSubst, s, Term.realize_var, Fin.append_left, Fin.append_right]; rfl
    · simp [mulShearVFSubst, s, Term.realize_var, Fin.append_right]; rfl

/-- Pre-integration code for the `(i, j)` term of `mulInt H G`. -/
def mulPairCode {m n : ℕ} (H G : KCCFamily m n) (u : Fin (H.r * G.r)) :
    VFCode m 0 (((1 + n) + 1) + (H.k (convIdx u).1 + G.k (convIdx u).2)) :=
  mulShearCode (paramPullCode (cM n) (paramExtProdCode (H.code (convIdx u).1) (G.code (convIdx u).2)))

/-- Partial-integral code for the `(i, j)` term of `pint (mulInt H G)`. -/
def mulPintCode {m n : ℕ} (H G : KCCFamily m n) (u : Fin (H.r * G.r)) :
    VFCode m 0 ((1 + n) + (1 + (H.k (convIdx u).1 + G.k (convIdx u).2))) :=
  reindexParamCode (Nat.add_assoc (1 + n) 1 (H.k (convIdx u).1 + G.k (convIdx u).2))
    (mulPairCode H G u)

theorem mulPairCode_isQF {m n : ℕ} (H G : KCCFamily m n) (u : Fin (H.r * G.r)) :
    (mulPairCode H G u).IsQF :=
  mulShearCode_isQF (paramPullCode_isQF (cM n) (paramExtProdCode_isQF (H.qf _) (G.qf _)))

theorem mulPintCode_isQF {m n : ℕ} (H G : KCCFamily m n) (u : Fin (H.r * G.r)) :
    (mulPintCode H G u).IsQF :=
  reindexParamCode_isQF _ _ (mulPairCode_isQF H G u)

/-- Uniform `KCCFamily` representing the pointwise product `mulIFn` of `H` and `G`. -/
def qMulFamily {m n : ℕ} (H G : KCCFamily m n) : KCCFamily m n where
  r := H.r * G.r
  k u := (1 + (H.k (convIdx u).1 + G.k (convIdx u).2)) + 1
  ε u := H.ε (convIdx u).1 * G.ε (convIdx u).2
  hε u := by
    rcases H.hε (convIdx u).1 with h1 | h1 <;> rcases G.hε (convIdx u).2 with h2 | h2 <;>
      · rw [h1, h2]; norm_num
  code u := paramMulObjCode (mulPintCode H G u) codeO
  qf u := paramMulObjCode_isQF (mulPintCode_isQF H G u) codeO_isQF

theorem qMulCode_term_eq {m n : ℕ} (H G : KCCFamily m n) (u : Fin (H.r * G.r))
    (L : PointedLocalField) (c : Fin m → L.carrier) (w : Fin (1 + n) → L.carrier) :
    qInvSqrt L.carrier ^ ((1 + (H.k (convIdx u).1 + G.k (convIdx u).2)) + 1) *
        ((paramFibreCode ((qMulFamily H G).code u)).volL L (Fin.append c w) Fin.elim0).toReal =
      (qInvSqrt L.carrier)⁻¹ *
        (qInvSqrt L.carrier ^ (1 + (H.k (convIdx u).1 + G.k (convIdx u).2)) *
          ((paramFibreCode (mulPintCode H G u)).volL L (Fin.append c w) Fin.elim0).toReal) := by
  change qInvSqrt L.carrier ^ ((1 + (H.k (convIdx u).1 + G.k (convIdx u).2)) + 1) *
      ((paramFibreCode (paramMulObjCode (mulPintCode H G u) codeO)).volL L (Fin.append c w) Fin.elim0).toReal = _
  rw [paramFibreCode_paramMulObjCode_volL _ _ (mulPintCode_isQF H G u) codeO_isQF,
    codeO_volL, ENNReal.toReal_mul, ENNReal.toReal_natCast, pow_succ]
  have hq := qInvSqrt_mul_qL L
  calc qInvSqrt L.carrier ^ (1 + (H.k (convIdx u).1 + G.k (convIdx u).2)) *
          qInvSqrt L.carrier *
          (((paramFibreCode (mulPintCode H G u)).volL L (Fin.append c w) Fin.elim0).toReal *
            (L.q : ℝ))
      = (qInvSqrt L.carrier * (L.q : ℝ)) *
          (qInvSqrt L.carrier ^ (1 + (H.k (convIdx u).1 + G.k (convIdx u).2)) *
            ((paramFibreCode (mulPintCode H G u)).volL L (Fin.append c w) Fin.elim0).toReal) := by
        ring
    _ = _ := by rw [hq]

end MulCodes

/-! ### Representation and specialization of `qMulFamily` -/

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

omit [CharZero (VF M)] in
theorem qMulFamily_representsAt {m n : ℕ} (c : Fin m → VF M)
    (f g : IFn ((fourierSetting hc S).extendVF c) n) (H G : KCCFamily m n)
    (hH : H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) f)
    (hG : G.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) g) :
    (qMulFamily H G).RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c)
      (mulIFn ((fourierSetting hc S).extendVF c) n f g) := by
  let Tc := (fourierSetting hc S).extendVF c
  obtain ⟨XH, FH, hFH, hrepH, hrealH⟩ := hH
  obtain ⟨XG, FG, hFG, hrepG, hrealG⟩ := hG
  let Z (u : Fin (H.r * G.r)) :
      DiamondCategory.VFObject (Tc.C.base : Set M) ((1 + n) + (qMulFamily H G).k u) :=
    Bounded.mulObj hc
      (Bounded.permObj (finCongr (Nat.add_assoc (1 + n) 1 (H.k (convIdx u).1 + G.k (convIdx u).2)))
        ((mulUnaryTransport Tc n).push (H.k (convIdx u).1 + G.k (convIdx u).2)
          (Bounded.pullObj Tc.C.model00 hc Tc.C.uncountable Tc.C.saturated modelValued_compatible
            (liftC (cM n) (H.k (convIdx u).1 + G.k (convIdx u).2))
            (liftC_surjective (cM n) cM_surjective _)
            (prodObj hc (XH (convIdx u).1) (XG (convIdx u).2)))))
      (closedUnitObjT Tc)
  refine ⟨Z, mulIRep FH FG, ?_, ?_, ?_⟩
  · rw [← hFH, ← hFG, mulIFn_mk]
  · change mulFun Tc FH.1 FG.1 = _
    rw [hrepH, hrepG]
    exact mulFun_signedRep Tc H.k H.ε H.hε XH G.k G.ε G.hε XG
  · intro u C hC
    change (paramMulObjCode (mulPintCode H G u) codeO).RealizesIn hc C.base ϖ (vfAssign c) _
    refine paramMulObjCode_realizesIn hc ϖ c _ _ _ _ C hC ?_
      (codeO_realizesIn_any hc ϖ S Tc C hC)
    apply reindexParamCode_realizesIn_pint
    apply mulShearCode_realizesIn hc ϖ Tc c
    apply paramPullCode_realizesIn Tc ϖ (cM n) cM_surjective c
    exact paramExtProdCode_realizesIn hc ϖ c _ _ _ _ C hC
      (hrealH (convIdx u).1 C hC) (hrealG (convIdx u).2 C hC)

set_option maxHeartbeats 1600000 in
include hU hS in
/-- **Proposition 3.5 (5) for families, product of values** (proved). -/
theorem proposition_3_5_family_mul_aux {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f g : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H G Hm : KCCFamily m n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c))
    (hG : ∀ c, Holds ϖ γ (vfAssign c) → G.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (g c))
    (hHm : ∀ c, Holds ϖ γ (vfAssign c) →
      Hm.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (mulIFn _ n (f c) (g c))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 → ∀ a : Fin n → L.carrier,
        Hm.loc L ψ c a = H.loc L ψ c a * G.loc L ψ c a := by
  have hH' := hH
  have hG' := hG
  unfold KCCFamily.RepresentsAt at hH' hG'
  choose XH FH hFH hrepH hrealH using hH'
  choose XG FG hFG hrepG hrealG using hG'
  have hQrep : ∀ c, Holds ϖ γ (vfAssign c) →
      (qMulFamily H G).RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (mulIFn _ n (f c) (g c)) :=
    fun c hcM => qMulFamily_representsAt hc ϖ S c (f c) (g c) H G (hH c hcM) (hG c hcM)
  -- Bound 1: `Hm.loc = (qMulFamily H G).loc`
  obtain ⟨N_ind, hN_ind⟩ := proposition_3_5_family_indep_aux hc ϖ hU S hS γ hγ
    (fun c => mulIFn _ n (f c) (g c)) Hm (qMulFamily H G) hHm hQrep
  -- Bound 2 & 3: `𝔪_L`-invariance of `H` and `G`
  obtain ⟨N_mmH, hN_mmH⟩ := familyMMInv_eventually hc ϖ hU S hS γ hγ f H hH
  obtain ⟨N_mmG, hN_mmG⟩ := familyMMInv_eventually hc ϖ hU S hS γ hγ g G hG
  -- Bound 4, 5, 6: support bounds and finite quotient support of `H`, `G`, `qMulFamily H G`
  obtain ⟨N_suppH, hN_suppH⟩ := family_finite_support_eventually hc ϖ hU S hS γ hγ f H hH
  obtain ⟨N_suppG, hN_suppG⟩ := family_finite_support_eventually hc ϖ hU S hS γ hγ g G hG
  obtain ⟨N_suppQ, hN_suppQ⟩ := family_finite_support_eventually hc ϖ hU S hS γ hγ
    (fun c => mulIFn _ n (f c) (g c)) (qMulFamily H G) hQrep
  -- Bound 7: finiteness of `mulPairCode H G u` fibre volumes
  have hfin_pair (u : Fin (H.r * G.r)) := familyVolFinite_eventually hc ϖ hU S hS γ hγ
    (mulPairCode H G u) (mulPairCode_isQF H G u)
    (fun c => (((fourierSetting hc S).extendVF c).C.base : Set M))
    (fun V c hSV hcV => extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hSV c hcV)
    (fun c hcM =>
      let Tc := (fourierSetting hc S).extendVF c
      (mulUnaryTransport Tc n).push (H.k (convIdx u).1 + G.k (convIdx u).2)
        (Bounded.pullObj Tc.C.model00 hc Tc.C.uncountable Tc.C.saturated modelValued_compatible
          (liftC (cM n) (H.k (convIdx u).1 + G.k (convIdx u).2))
          (liftC_surjective (cM n) cM_surjective _)
          (prodObj hc (XH c hcM (convIdx u).1) (XG c hcM (convIdx u).2))))
    (fun c hcM C hC => by
      let Tc := (fourierSetting hc S).extendVF c
      apply mulShearCode_realizesIn hc ϖ Tc c
      apply paramPullCode_realizesIn Tc ϖ (cM n) cM_surjective c
      exact paramExtProdCode_realizesIn hc ϖ c _ _ _ _ C hC
        (hrealH c hcM (convIdx u).1 C hC) (hrealG c hcM (convIdx u).2 C hC))
  choose N_finPair hN_finPair using hfin_pair
  -- Bound 8: finiteness of `mulPintCode H G u` fibre volumes
  have hfin_pint (u : Fin (H.r * G.r)) := familyVolFinite_eventually hc ϖ hU S hS γ hγ
    (mulPintCode H G u) (mulPintCode_isQF H G u)
    (fun c => (((fourierSetting hc S).extendVF c).C.base : Set M))
    (fun V c hSV hcV => extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hSV c hcV)
    (fun c hcM =>
      let Tc := (fourierSetting hc S).extendVF c
      Bounded.permObj (finCongr (Nat.add_assoc (1 + n) 1 (H.k (convIdx u).1 + G.k (convIdx u).2)))
        ((mulUnaryTransport Tc n).push (H.k (convIdx u).1 + G.k (convIdx u).2)
          (Bounded.pullObj Tc.C.model00 hc Tc.C.uncountable Tc.C.saturated modelValued_compatible
            (liftC (cM n) (H.k (convIdx u).1 + G.k (convIdx u).2))
            (liftC_surjective (cM n) cM_surjective _)
            (prodObj hc (XH c hcM (convIdx u).1) (XG c hcM (convIdx u).2)))))
    (fun c hcM C hC => by
      let Tc := (fourierSetting hc S).extendVF c
      apply reindexParamCode_realizesIn_pint
      apply mulShearCode_realizesIn hc ϖ Tc c
      apply paramPullCode_realizesIn Tc ϖ (cM n) cM_surjective c
      exact paramExtProdCode_realizesIn hc ϖ c _ _ _ _ C hC
        (hrealH c hcM (convIdx u).1 C hC) (hrealG c hcM (convIdx u).2 C hC))
  choose N_finPint hN_finPint using hfin_pint
  let N := max (max (max N_ind N_mmH) (max N_mmG N_suppH))
    (max (max N_suppG N_suppQ) (max (Finset.univ.sup N_finPair) (Finset.univ.sup N_finPint)))
  refine ⟨N, fun L hL ψ hψ c hcL a => ?_⟩
  have hL_ind : N_ind < L.p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hL
  have hL_mmH : N_mmH < L.p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hL
  have hL_mmG : N_mmG < L.p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hL
  have hL_suppH : N_suppH < L.p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hL
  have hL_suppG : N_suppG < L.p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hL
  have hL_suppQ : N_suppQ < L.p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hL
  have hL_finPair (u : Fin (H.r * G.r)) : N_finPair u < L.p :=
    lt_of_le_of_lt ((Finset.le_sup (f := N_finPair) (Finset.mem_univ u)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hL
  have hL_finPint (u : Fin (H.r * G.r)) : N_finPint u < L.p :=
    lt_of_le_of_lt ((Finset.le_sup (f := N_finPint) (Finset.mem_univ u)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hL
  rw [hN_ind L hL_ind ψ hψ c hcL a]
  have hH_mm := hN_mmH L hL_mmH c hcL
  have hG_mm := hN_mmG L hL_mmG c hcL
  obtain ⟨_, _, hfinH⟩ := hN_suppH L hL_suppH c hcL
  obtain ⟨jG, hjG, hfinG⟩ := hN_suppG L hL_suppG c hcL
  obtain ⟨_, _, hfinQ⟩ := hN_suppQ L hL_suppQ c hcL
  have hconv (d : L.carrier) :
      familyCoeff (qMulFamily H G) L c d a =
        ∑ᶠ x : L.carrier ⧸ mmSub L.carrier,
          familyCoeff G L c (Quotient.out x) a * familyCoeff H L c (d - Quotient.out x) a := by
    have hEqInt :
        (qInvSqrt L.carrier)⁻¹ *
          (∫ y : Fin 1 → L.carrier,
            familyCoeff G L c (y 0) a * familyCoeff H L c (d - y 0) a ∂(dxMeasure L.carrier 1)) =
        familyCoeff (qMulFamily H G) L c d a := by
      have hfun : (fun y : Fin 1 → L.carrier =>
            familyCoeff G L c (y 0) a * familyCoeff H L c (d - y 0) a) =
          fun y => ∑ u : Fin (H.r * G.r),
            ((H.ε (convIdx u).1 * G.ε (convIdx u).2 : ℤ) : ℝ) *
              qInvSqrt L.carrier ^ (H.k (convIdx u).1 + G.k (convIdx u).2) *
              ((paramFibreCode (mulPairCode H G u)).volL L
                (Fin.append c (Fin.append (Fin.append ![d] a) y)) Fin.elim0).toReal := by
        funext y
        have hy : y = ![y 0] := funext fun j => by rw [Subsingleton.elim j 0]; rfl
        conv_rhs => rw [hy]
        simp only [mulPairCode]
        rw [sum_finProdFinEquiv (f := fun ij : Fin H.r × Fin G.r =>
          ((H.ε ij.1 * G.ε ij.2 : ℤ) : ℝ) *
            qInvSqrt L.carrier ^ (H.k ij.1 + G.k ij.2) *
            ((paramFibreCode (mulShearCode (paramPullCode (cM n)
              (paramExtProdCode (H.code ij.1) (G.code ij.2))))).volL L
                (Fin.append c (Fin.append (Fin.append ![d] a) ![y 0])) Fin.elim0).toReal)]
        unfold familyCoeff
        rw [mul_comm, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [paramFibreCode_mulShearCode_volL, paramFibreCode_paramPullCode_volL, comp_cM,
          paramFibreCode_paramExtProdCode_volL _ _ (H.qf i) (G.qf j),
          ENNReal.toReal_mul, pow_add, Int.cast_mul]
        ring
      rw [hfun]
      rw [integral_paramFibre_signedPint
        (fun u : Fin (H.r * G.r) => H.k (convIdx u).1 + G.k (convIdx u).2)
        (fun u : Fin (H.r * G.r) => H.ε (convIdx u).1 * G.ε (convIdx u).2)
        (mulPairCode H G) (mulPairCode_isQF H G) L c (Fin.append ![d] a)
        (fun u y => hN_finPair u L (hL_finPair u) c hcL (Fin.append (Fin.append ![d] a) y))
        (fun u => hN_finPint u L (hL_finPint u) c hcL (Fin.append ![d] a))]
      rw [Finset.mul_sum]
      unfold familyCoeff
      refine Finset.sum_congr rfl fun u _ => ?_
      change (qInvSqrt L.carrier)⁻¹ *
          (((H.ε (convIdx u).1 * G.ε (convIdx u).2 : ℤ) : ℝ) *
            qInvSqrt L.carrier ^ (1 + (H.k (convIdx u).1 + G.k (convIdx u).2)) *
            ((paramFibreCode (mulPintCode H G u)).volL L
              (Fin.append c (Fin.append ![d] a)) Fin.elim0).toReal) =
        ((H.ε (convIdx u).1 * G.ε (convIdx u).2 : ℤ) : ℝ) *
          qInvSqrt L.carrier ^ ((1 + (H.k (convIdx u).1 + G.k (convIdx u).2)) + 1) *
          ((paramFibreCode ((qMulFamily H G).code u)).volL L
            (Fin.append c (Fin.append ![d] a)) Fin.elim0).toReal
      simp only [mul_assoc]
      rw [qMulCode_term_eq]
      ring
    rw [← hEqInt]
    exact integral_dx1_mul_inv_qInvSqrt_eq_finsum L.carrier
      (f := fun y => familyCoeff G L c y a * familyCoeff H L c (d - y) a)
      (fun y e he => by
        have h1 : d - (y + e) = (d - y) + (-e) := by ring
        rw [h1, hG_mm y e a he, hH_mm (d - y) (-e) a ((mmSub L.carrier).neg_mem he)])
      (jG + 1)
      (fun y hy => by
        have hnot : ¬ ((jG : WithTop ℤ) < ord L.carrier y) := fun hlt =>
          hy ((lt_ord_iff_add_one_le_ord L.carrier jG y).mp hlt)
        rw [hjG a y hnot, zero_mul])
  rw [loc_eq_spPsi, loc_eq_spPsi, loc_eq_spPsi, mul_comm]
  exact spPsi_eq_mul_of_convolution (hfinG a) (hfinH a) (hfinQ a)
    (fun d e he => hH_mm d e a he) hconv hψ.1

end Pointed

end SpecializingHK.PaperIII.Section3.FamilyKCCAux
