import SpecializingHK.PaperIII.Section3.SchwartzAuxRadii
import SpecializingHK.PaperIII.Section3.SchwartzAuxLocal

/-!
# Auxiliary lemmas for Proposition 3.6: local specialization of representative operations

All results here work over `𝕊_ϖ = pointedBase hc ϖ` **without** `IsHenselian S.base`:
* `repLocal_eq_of_value_eq`, `repLocal_eq_zero_of_value_eq_zero`, `repLocal_eq_of_mk_eq`;
* `isSpecOf_zero`, `isSpecOf_one`, `isSpecOf_neg_one`, and `repLocal_affine'` (via `AffineAux.affine_code`);
* `repLocal_prodRep` (external products `prodRep`);
* `repLocal_pullRep` (coordinate pullbacks `pullRep`);
* `repLocal_mulObj_O` (multiplication by `𝐪 = [𝒪]`);
* `polyDiscRep`, `repLocal_polyDiscRep` (indicators of open polydiscs `𝔬(0, m v(ϖ))^n`, including `𝔐` and `𝔐²`);
* `exists_spC` and `locC_congr_of_ifn_eq` (via Proposition 3.5 (1)–(3) and (5)(a));
* `repLocal_translate_inv` (general translation invariance along an injective coordinate embedding `I : Fin r → Fin k`),
  yielding `repLocal_vanish_const`, `repLocal_x_vanish_const`, and `repLocal_mm_inv`.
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
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3.SchwartzAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat cube fracIdeal)

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

/-! ### Bridge equality for `repLocal` -/

private theorem list_sum_get' {T B : Type*} [AddCommMonoid B] (l : List T) (v : T → B) :
    (∑ i : Fin l.length, v l[↑i]) = (l.map v).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l v)

include hU hS in
theorem repLocal_eq_of_value_eq {n : ℕ} (α : LRVpt.Formula (Fin n ⊕ Fin 0)) (hα : α.IsQF)
    (R R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (h : ∀ a : Fin n → VF M, Holds ϖ α (vfAssign a) →
      R.value hc (ModelValueGroup M) a = R'.value hc (ModelValueGroup M) a) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
      L.HoldsAt α a Fin.elim0 →
        repLocal hc ϖ hU S hS R L a = repLocal hc ϖ hU S hS R' L a := by
  let P := R.pos ++ R'.neg
  let Q := R.neg ++ R'.pos
  let F : Fin (P.length + Q.length) → Bounded.HomRep (M := M) (S.base : Set M) n :=
    Fin.addCases (fun i => P[↑i]) (fun i => Q[↑i])
  have hF₁ (i : Fin P.length) : F (Fin.castAdd Q.length i) = P[↑i] := by simp [F]
  have hF₂ (i : Fin Q.length) : F (Fin.natAdd P.length i) = Q[↑i] := by simp [F]
  let ε : Fin (P.length + Q.length) → ℤ := Fin.addCases (fun _ => 1) (fun _ => -1)
  have hε (i : Fin (P.length + Q.length)) : ε i = 1 ∨ ε i = -1 := by
    refine Fin.addCases (motive := fun j => ε j = 1 ∨ ε j = -1) ?_ ?_ i
    · intro j; exact Or.inl (by simp [ε])
    · intro j; exact Or.inr (by simp [ε])
  obtain ⟨N, hN⟩ := bridge_fixed hc ϖ hU S hS α hα (fun i => (F i).1) ε hε
    (fun i => (F i).2) (fun i => codeOf hc ϖ hU S hS (F i).2)
    (fun i => (codeOf_spec hc ϖ hU S hS (F i).2).1)
    (fun i => (codeOf_spec hc ϖ hU S hS (F i).2).2) (by
      intro a ha
      let v (X : Bounded.HomRep (M := M) (S.base : Set M) n) :=
        Bounded.valueAt hc (ModelValueGroup M) X.2 a
      change (∑ i, (ε i : KRC hc (Bounded.adjoinPt (S.base : Set M) a)) * v (F i)) = 0
      rw [Fin.sum_univ_add]
      simp only [hF₁, hF₂, ε, Fin.addCases_left, Fin.addCases_right, Int.cast_one, Int.cast_neg,
        one_mul, neg_mul, Finset.sum_neg_distrib]
      rw [list_sum_get' P v, list_sum_get' Q v]
      simp only [P, Q, v, List.map_append, List.sum_append]
      have he := h a ha
      unfold Bounded.Rep.value at he
      rw [← sub_eq_zero] at he
      linear_combination he)
  refine ⟨N, fun L hL a ha => ?_⟩
  have he := (hN L hL a ha).2
  simp only [mul_assoc] at he
  change (∑ i, (ε i : ℝ) * homLocal hc ϖ hU S hS (F i) L a) = 0 at he
  rw [Fin.sum_univ_add] at he
  simp only [hF₁, hF₂, ε, Fin.addCases_left, Fin.addCases_right, Int.cast_one, Int.cast_neg,
    one_mul, neg_mul, Finset.sum_neg_distrib] at he
  rw [list_sum_get' P (fun X => homLocal hc ϖ hU S hS X L a),
    list_sum_get' Q (fun X => homLocal hc ϖ hU S hS X L a)] at he
  simp only [P, Q, List.map_append, List.sum_append] at he
  rw [← sub_eq_zero]
  unfold repLocal
  linear_combination he

include hU hS in
theorem repLocal_eq_zero_of_value_eq_zero {n : ℕ} (α : LRVpt.Formula (Fin n ⊕ Fin 0)) (hα : α.IsQF)
    (R : Bounded.Rep (M := M) (S.base : Set M) n)
    (h : ∀ a : Fin n → VF M, Holds ϖ α (vfAssign a) →
      R.value hc (ModelValueGroup M) a = 0) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
      L.HoldsAt α a Fin.elim0 → repLocal hc ϖ hU S hS R L a = 0 := by
  obtain ⟨N, hN⟩ := repLocal_eq_of_value_eq hc ϖ hU S hS α hα R Bounded.Rep.zero (fun a ha => by
    rw [Bounded.Rep.value_zero]; exact h a ha)
  refine ⟨N, fun L hL a ha => ?_⟩
  simpa [repLocal, Bounded.Rep.zero] using hN L hL a ha

include hU hS in
theorem repLocal_eq_of_mk_eq {n : ℕ} (R R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (h : (Quotient.mk _ R : (fourierSetting hc S).Fun n) = Quotient.mk _ R') :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
      repLocal hc ϖ hU S hS R L a = repLocal hc ϖ hU S hS R' L a := by
  have heq : ∀ a : Fin n → VF M, R.value hc (ModelValueGroup M) a = R'.value hc (ModelValueGroup M) a :=
    Quotient.exact h
  obtain ⟨N, hN⟩ := repLocal_eq_of_value_eq hc ϖ hU S hS ⊤ BoundedFormula.IsQF.top R R'
    (fun a _ => heq a)
  exact ⟨N, fun L hL a => hN L hL a (by simp [PointedLocalField.HoldsAt, Holds])⟩

/-! ### `IsSpecOf` for `0`, `1`, `-1` and affine transport without `hhens` -/

private def vfZeroTerm {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfZero) Fin.elim0
private def vfOneTerm {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfOne) Fin.elim0
private def vfNegTerm {α : Type} (t : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfNeg) ![t]

private theorem realize_vfZeroTerm_gen {K U α : Type} [Zero K] [LRV.Structure U]
    (pack : K → U) (hzero : Structure.funMap (L := LRV) (M := U) Fn.vfZero Fin.elim0 = pack 0)
    (pt : U) (s : α → U) :
    (vfZeroTerm : LRVpt.Term α).realize (M := PaperI.Section2.Pointed U pt) s = pack 0 := by
  change Structure.funMap (L := LRV) (M := U) Fn.vfZero _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := U) Fn.vfZero)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → U))).trans hzero

private theorem realize_vfOneTerm_gen {K U α : Type} [One K] [LRV.Structure U]
    (pack : K → U) (hone : Structure.funMap (L := LRV) (M := U) Fn.vfOne Fin.elim0 = pack 1)
    (pt : U) (s : α → U) :
    (vfOneTerm : LRVpt.Term α).realize (M := PaperI.Section2.Pointed U pt) s = pack 1 := by
  change Structure.funMap (L := LRV) (M := U) Fn.vfOne _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := U) Fn.vfOne)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → U))).trans hone

private theorem realize_vfNegTerm_gen {K U α : Type} [Neg K] [LRV.Structure U]
    (pack : K → U) (hneg : ∀ x : K, iVFNeg (pack x) = pack (-x))
    (pt : U) (s : α → U) (t : LRVpt.Term α) (x : K)
    (ht : t.realize (M := PaperI.Section2.Pointed U pt) s = pack x) :
    (vfNegTerm t).realize (M := PaperI.Section2.Pointed U pt) s = pack (-x) := by
  refine (Term.realize_functions_apply₁ (M := PaperI.Section2.Pointed U pt) (f := Sum.inl Fn.vfNeg)
    (t := t) (v := s)).trans ?_
  change iVFNeg (t.realize (M := PaperI.Section2.Pointed U pt) s) = _
  exact (congrArg iVFNeg ht).trans (hneg x)

omit [CharZero (VF M)] in
theorem isSpecOf_zero : IsSpecOf ϖ (0 : VF M) (fun _ => 0) := by
  let φ : LRVpt.Formula (Fin 1 ⊕ Fin 0) := (Term.var (Sum.inl 0)).equal vfZeroTerm
  refine ⟨φ, (BoundedFormula.IsAtomic.equal _ _).isQF, fun y => ?_, Filter.Eventually.of_forall fun L y => ?_⟩
  · unfold Holds
    dsimp only [φ]
    rw [Formula.realize_equal, Term.realize_var,
      realize_vfZeroTerm_gen (ambientField (K := M)).pack (ambientField (K := M)).zero.symm]
    exact Subtype.val_inj
  · unfold PointedLocalField.HoldsAt Holds
    dsimp only [φ]
    let FL := SpecialTransformations.Section6.ConcreteValued.fieldInterpretation (vL L.carrier)
    rw [Formula.realize_equal, Term.realize_var, realize_vfZeroTerm_gen FL.pack FL.zero.symm]
    exact FL.injective.eq_iff

omit [CharZero (VF M)] in
theorem isSpecOf_one : IsSpecOf ϖ (1 : VF M) (fun _ => 1) := by
  let φ : LRVpt.Formula (Fin 1 ⊕ Fin 0) := (Term.var (Sum.inl 0)).equal vfOneTerm
  refine ⟨φ, (BoundedFormula.IsAtomic.equal _ _).isQF, fun y => ?_, Filter.Eventually.of_forall fun L y => ?_⟩
  · unfold Holds
    dsimp only [φ]
    rw [Formula.realize_equal, Term.realize_var,
      realize_vfOneTerm_gen (ambientField (K := M)).pack (ambientField (K := M)).one.symm]
    exact Subtype.val_inj
  · unfold PointedLocalField.HoldsAt Holds
    dsimp only [φ]
    let FL := SpecialTransformations.Section6.ConcreteValued.fieldInterpretation (vL L.carrier)
    rw [Formula.realize_equal, Term.realize_var, realize_vfOneTerm_gen FL.pack FL.one.symm]
    exact FL.injective.eq_iff

omit [CharZero (VF M)] in
theorem isSpecOf_neg_one : IsSpecOf ϖ (-1 : VF M) (fun _ => -1) := by
  let φ : LRVpt.Formula (Fin 1 ⊕ Fin 0) := (Term.var (Sum.inl 0)).equal (vfNegTerm vfOneTerm)
  refine ⟨φ, (BoundedFormula.IsAtomic.equal _ _).isQF, fun y => ?_, Filter.Eventually.of_forall fun L y => ?_⟩
  · unfold Holds
    dsimp only [φ]
    let FM := ambientField (K := M)
    rw [Formula.realize_equal, Term.realize_var,
      realize_vfNegTerm_gen FM.pack (fun x => (FM.neg x).symm) ϖ _ vfOneTerm 1
        (realize_vfOneTerm_gen FM.pack FM.one.symm ϖ _)]
    exact Subtype.val_inj
  · unfold PointedLocalField.HoldsAt Holds
    dsimp only [φ]
    let FL := SpecialTransformations.Section6.ConcreteValued.fieldInterpretation (vL L.carrier)
    rw [Formula.realize_equal, Term.realize_var,
      realize_vfNegTerm_gen FL.pack (fun x => (FL.neg x).symm) L.pt _ vfOneTerm 1
        (realize_vfOneTerm_gen FL.pack FL.one.symm L.pt _)]
    exact FL.injective.eq_iff

include hU hS in
theorem repLocal_affine' {n : ℕ} (Mat : Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ i j, (Mat i j).val ∈ (S.base : Set M)) (hdet : Mat.det ≠ 0)
    (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.base : Set M))
    (ML : ∀ L : PointedLocalField, Matrix (Fin n) (Fin n) L.carrier)
    (hML : ∀ i j, IsSpecOf ϖ (Mat i j) (fun L => ML L i j))
    (wL : ∀ L : PointedLocalField, Fin n → L.carrier) (hwL : ∀ j, IsSpecOf ϖ (w j) (fun L => wL L j))
    (R : Bounded.Rep (M := M) (S.base : Set M) n) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ x : Fin n → L.carrier,
      repLocal hc ϖ hU S hS
          (Bounded.Rep.push ((fourierSetting hc S).affineTransport Mat hMat hdet w hw) R) L
          (ML L *ᵥ x + wL L) = repLocal hc ϖ hU S hS R L x := by
  let τ := (fourierSetting hc S).affineTransport Mat hMat hdet w hw
  have hτ := (fourierSetting hc S).affineTransport_pt Mat hMat hdet w hw
  have hterm (X : Bounded.HomRep (S.base : Set M) n) : ∀ᶠ L in largeP, ∀ x : Fin n → L.carrier,
      homLocal hc ϖ hU S hS (Bounded.HomRep.push τ X) L (ML L *ᵥ x + wL L) =
        homLocal hc ϖ hU S hS X L x := by
    let c := codeOf hc ϖ hU S hS X.2
    let Y := (Bounded.HomRep.push τ X).2
    let d := codeOf hc ϖ hU S hS Y
    have hc' := codeOf_spec hc ϖ hU S hS X.2
    have hd := codeOf_spec hc ϖ hU S hS Y
    obtain ⟨d', hd'q, hd'Y, hv⟩ := AffineAux.affine_code hc hU S Mat w hdet ML wL hML hwL
      τ hτ X.2 c hc'.1 hc'.2
    have hcomp := (eventually_largeP_iff _).mpr
      (fibre_volL_code_indep hc ϖ hU S hS Y d d' hd.1 hd'q hd.2 hd'Y)
    filter_upwards [hcomp, hv] with L hcomp hv x
    change qInvSqrt L.carrier ^ X.1 * ((fibreCode d).volL L (ML L *ᵥ x + wL L) Fin.elim0).toReal =
      qInvSqrt L.carrier ^ X.1 * ((fibreCode c).volL L x Fin.elim0).toReal
    rw [hcomp, hv]
  have hterms := (Filter.eventually_all_finset (R.pos ++ R.neg).toFinset).mpr (fun X _ => hterm X)
  apply (eventually_largeP_iff _).mp
  filter_upwards [hterms] with L hL x
  have hs (l : List (Bounded.HomRep (S.base : Set M) n)) (hl : ∀ X ∈ l, X ∈ R.pos ++ R.neg) :
      (l.map (fun X => homLocal hc ϖ hU S hS (Bounded.HomRep.push τ X) L (ML L *ᵥ x + wL L))).sum =
        (l.map (fun X => homLocal hc ϖ hU S hS X L x)).sum := by
    exact congrArg List.sum (List.map_congr_left fun X hX => hL X (List.mem_toFinset.mpr (hl X hX)) x)
  change repLocal hc ϖ hU S hS (Bounded.Rep.push τ R) L (ML L *ᵥ x + wL L) = _
  simp only [repLocal, Bounded.Rep.push, List.map_map, Function.comp_def]
  rw [hs R.pos (fun X hX => List.mem_append_left _ hX),
    hs R.neg (fun X hX => List.mem_append_right _ hX)]

/-! ### Code combinators: `prodRep`, `pullRep`, `mulObj`, and degree-0 indicators -/

private theorem valueL_relabel' {I J : Type} (τ : PresCode I) (f : I → J)
    (L : PointedLocalField) (a : J → L.K) :
    (τ.relabel f).valueL L a = τ.valueL L (a ∘ f) := by
  have h : (τ.relabel f).HoldsL L a = τ.HoldsL L (a ∘ f) := by
    funext t
    apply propext
    unfold PresCode.HoldsL PresCode.relabel Holds
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  rw [PresCode.valueL, PresCode.valueL, h]
  rfl

private def codeVars' {i j r s : ℕ} (f : Fin i → Fin j) (g : Fin r → Fin s) :
    (Fin 0 ⊕ Fin 0) ⊕ (Fin i ⊕ Fin r) → (Fin 0 ⊕ Fin 0) ⊕ (Fin j ⊕ Fin s) :=
  Sum.map id (Sum.map f g)

/-! #### External product `prodRep` -/

private def extProdLeft {n k m l r s : ℕ} :
    (Fin 0 ⊕ Fin 0) ⊕ (Fin (n + k) ⊕ Fin r) →
      (Fin 0 ⊕ Fin 0) ⊕ (Fin ((n + m) + (k + l)) ⊕ Fin (r + s)) :=
  codeVars' (shuffle n k m l ∘ Fin.castAdd (m + l)) (Fin.castAdd s)

private def extProdRight {n k m l r s : ℕ} :
    (Fin 0 ⊕ Fin 0) ⊕ (Fin (m + l) ⊕ Fin s) →
      (Fin 0 ⊕ Fin 0) ⊕ (Fin ((n + m) + (k + l)) ⊕ Fin (r + s)) :=
  codeVars' (shuffle n k m l ∘ Fin.natAdd (n + k)) (Fin.natAdd r)

private def extProdCode {n k m l : ℕ} (A : VFCode 0 0 (n + k)) (B : VFCode 0 0 (m + l)) :
    VFCode 0 0 ((n + m) + (k + l)) where
  m := A.m + B.m
  dom := A.dom.relabel extProdLeft ⊓ B.dom.relabel extProdRight
  form := ⟨A.form.r + B.form.r, Fin.append
    (A.form.relabel extProdLeft).pres (B.form.relabel extProdRight).pres⟩

private theorem extProdCode_isQF {n k m l : ℕ}
    {A : VFCode 0 0 (n + k)} {B : VFCode 0 0 (m + l)} (hA : A.IsQF) (hB : B.IsQF) :
    (extProdCode A B).IsQF := by
  refine ⟨(hA.1.relabel (Sum.inl ∘ _)).inf (hB.1.relabel (Sum.inl ∘ _)), ?_⟩
  intro j
  change (Fin.append (fun i => (A.form.pres i).relabel extProdLeft)
    (fun i => (B.form.pres i).relabel extProdRight) j).IsQF
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact (hA.2 i).relabel (Sum.inl ∘ _)
  · rw [Fin.append_right]; exact (hB.2 i).relabel (Sum.inl ∘ _)

omit [CharZero (VF M)] in
private theorem extProdCode_realizes {n k m l : ℕ}
    (X : DiamondCategory.VFObject (S.base : Set M) (n + k))
    (Y : DiamondCategory.VFObject (S.base : Set M) (m + l))
    (A : VFCode 0 0 (n + k)) (B : VFCode 0 0 (m + l))
    (hA : A.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc X))
    (hB : B.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc Y)) :
    (extProdCode A B).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc (prodObj hc X Y)) := by
  rcases A with ⟨r, A, ω⟩
  rcases B with ⟨s, B, η⟩
  have hr : X.labels = r := hA.arity
  have hs : Y.labels = s := hB.arity
  subst r
  subst s
  refine ⟨rfl, ?_, ?_⟩
  · intro x t
    change (x ∘ shuffle n k m l, t) ∈ (mixedProductDomain X.carrier Y.carrier).carrier ↔
      Holds ϖ (A.relabel extProdLeft ⊓ B.relabel extProdRight)
        (Sum.elim noParams (Sum.elim (fun i => (x i).val) (fun i => (t i).val)))
    rw [mem_mixedProductDomain]
    simp only [Holds, Formula.realize_inf, Formula.realize_relabel, extProdLeft, extProdRight,
      codeVars', Sum.elim_comp_map, Function.comp_id]
    exact and_congr (hA.dom ((x ∘ shuffle n k m l) ∘ Fin.castAdd (m + l)) (t ∘ Fin.castAdd Y.labels))
      (hB.dom ((x ∘ shuffle n k m l) ∘ Fin.natAdd (n + k)) (t ∘ Fin.natAdd X.labels))
  · rintro ⟨⟨x, t⟩, hp⟩
    have hp' : (x ∘ shuffle n k m l, t) ∈ (mixedProductDomain X.carrier Y.carrier).carrier := hp
    obtain ⟨hx, hy⟩ := (mem_mixedProductDomain _ _ _).mp hp'
    obtain ⟨γ, hγ, hω⟩ := hA.form ⟨((x ∘ shuffle n k m l) ∘ Fin.castAdd (m + l),
      t ∘ Fin.castAdd Y.labels), hx⟩
    obtain ⟨δ, hδ, hη⟩ := hB.form ⟨((x ∘ shuffle n k m l) ∘ Fin.natAdd (n + k),
      t ∘ Fin.natAdd X.labels), hy⟩
    refine ⟨Fin.append γ δ, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · obtain ⟨u, hu, hv⟩ := hγ i
        refine ⟨u, fun u' hu' => ?_, ?_⟩
        · simp only [extProdCode, Fin.append_left, FormCode.relabel, PresCode.relabel,
            Holds, Formula.realize_relabel, extProdLeft, codeVars', Sum.elim_comp_map,
            Function.comp_id, Fin.cast_eq_self]
          exact hu u' hu'
        · simpa only [extProdCode, Fin.append_left, FormCode.relabel, PresCode.relabel] using hv
      · obtain ⟨u, hu, hv⟩ := hδ i
        refine ⟨u, fun u' hu' => ?_, ?_⟩
        · simp only [extProdCode, Fin.append_right, FormCode.relabel, PresCode.relabel,
            Holds, Formula.realize_relabel, extProdRight, codeVars', Sum.elim_comp_map,
            Function.comp_id, Fin.cast_eq_self]
          exact hu u' hu'
        · simpa only [extProdCode, Fin.append_right, FormCode.relabel, PresCode.relabel] using hv
    · change gammaMapValue (prodObj hc X Y).form ⟨(x, t), hp⟩ = ∏ j, Fin.append γ δ j
      refine (DiamondProduct.productForm_value hc X Y (x ∘ shuffle n k m l) t hp').trans ?_
      simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
      exact congrArg₂ (· * ·) hω hη

private def padLeftCode {n m k : ℕ} (c : VFCode n 0 k) : VFCode (n + m) 0 k where
  m := c.m
  dom := c.dom.relabel (Sum.map (Sum.map (Fin.castAdd m) id) id)
  form := c.form.relabel (Sum.map (Sum.map (Fin.castAdd m) id) id)

private def padRightCode {n m l : ℕ} (c : VFCode m 0 l) : VFCode (n + m) 0 l where
  m := c.m
  dom := c.dom.relabel (Sum.map (Sum.map (Fin.natAdd n) id) id)
  form := c.form.relabel (Sum.map (Sum.map (Fin.natAdd n) id) id)

private theorem padLeftCode_isQF {n m k : ℕ} {c : VFCode n 0 k} (hcq : c.IsQF) :
    (padLeftCode (m := m) c).IsQF :=
  ⟨hcq.1.relabel (Sum.inl ∘ _), fun j => (hcq.2 j).relabel (Sum.inl ∘ _)⟩

private theorem padRightCode_isQF {n m l : ℕ} {c : VFCode m 0 l} (hcq : c.IsQF) :
    (padRightCode (n := n) c).IsQF :=
  ⟨hcq.1.relabel (Sum.inl ∘ _), fun j => (hcq.2 j).relabel (Sum.inl ∘ _)⟩

private theorem padLeftCode_volL {n m k : ℕ} (c : VFCode n 0 k) (L : PointedLocalField)
    (a : Fin n → L.carrier) (b : Fin m → L.carrier) :
    (padLeftCode (m := m) c).volL L (Fin.append a b) Fin.elim0 = c.volL L a Fin.elim0 := by
  have hass (x : Fin k → L.carrier) (t : Fin c.m → L.RV) :
      (padLeftCode (m := m) c).assignL L (Fin.append a b) Fin.elim0 x t ∘
        Sum.map (Sum.map (Fin.castAdd m) id) id = c.assignL L a Fin.elim0 x t := by
    funext i
    rcases i with (i | i) | (i | i)
    · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_left]
    · exact i.elim0
    · rfl
    · rfl
  unfold VFCode.volL
  congr 1; funext t
  have hdom : (padLeftCode (m := m) c).fibreL L (Fin.append a b) Fin.elim0 t =
      c.fibreL L a Fin.elim0 t := by
    ext x
    change Holds L.pt (c.dom.relabel _) _ ↔ Holds L.pt c.dom _
    rw [Holds, Formula.realize_relabel, hass]; rfl
  rw [hdom]
  congr 1; funext x; congr 1
  unfold VFCode.formL
  apply Finset.sum_congr rfl; intro j _
  change ((c.form.pres j).relabel _).valueL L _ = _
  rw [valueL_relabel', hass]

private theorem padRightCode_volL {n m l : ℕ} (c : VFCode m 0 l) (L : PointedLocalField)
    (a : Fin n → L.carrier) (b : Fin m → L.carrier) :
    (padRightCode (n := n) c).volL L (Fin.append a b) Fin.elim0 = c.volL L b Fin.elim0 := by
  have hass (x : Fin l → L.carrier) (t : Fin c.m → L.RV) :
      (padRightCode (n := n) c).assignL L (Fin.append a b) Fin.elim0 x t ∘
        Sum.map (Sum.map (Fin.natAdd n) id) id = c.assignL L b Fin.elim0 x t := by
    funext i
    rcases i with (i | i) | (i | i)
    · simp [VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_right]
    · exact i.elim0
    · rfl
    · rfl
  unfold VFCode.volL
  congr 1; funext t
  have hdom : (padRightCode (n := n) c).fibreL L (Fin.append a b) Fin.elim0 t =
      c.fibreL L b Fin.elim0 t := by
    ext x
    change Holds L.pt (c.dom.relabel _) _ ↔ Holds L.pt c.dom _
    rw [Holds, Formula.realize_relabel, hass]; rfl
  rw [hdom]
  congr 1; funext x; congr 1
  unfold VFCode.formL
  apply Finset.sum_congr rfl; intro j _
  change ((c.form.pres j).relabel _).valueL L _ = _
  rw [valueL_relabel', hass]

private theorem fibreVars_extProdLeft {n k m l r s : ℕ} :
    fibreVars (n + m) (k + l) (r + s) ∘ extProdLeft =
      Sum.map id (Sum.map (Fin.castAdd l) (Fin.castAdd s)) ∘
        Sum.map (Sum.map (Fin.castAdd m) id) id ∘ fibreVars n k r := by
  funext i
  rcases i with (j | j) | (j | j)
  · exact j.elim0
  · exact j.elim0
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp [fibreVars, extProdLeft, codeVars', shuffle, Function.comp_def]
  · rfl

private theorem fibreVars_extProdRight {n k m l r s : ℕ} :
    fibreVars (n + m) (k + l) (r + s) ∘ extProdRight =
      Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd r)) ∘
        Sum.map (Sum.map (Fin.natAdd n) id) id ∘ fibreVars m l s := by
  funext i
  rcases i with (j | j) | (j | j)
  · exact j.elim0
  · exact j.elim0
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp [fibreVars, extProdRight, codeVars', shuffle, Function.comp_def]
  · rfl

private theorem fibre_extProdCode_volL {n k m l : ℕ}
    (A : VFCode 0 0 (n + k)) (B : VFCode 0 0 (m + l))
    (L : PointedLocalField) (a : Fin n → L.carrier) (b : Fin m → L.carrier) :
    (fibreCode (extProdCode A B)).volL L (Fin.append a b) Fin.elim0 =
      ((padLeftCode (m := m) (fibreCode A)).prod (padRightCode (n := n) (fibreCode B))).volL
        L (Fin.append a b) Fin.elim0 := by
  unfold VFCode.volL
  congr 1; funext t
  have hdom : (fibreCode (extProdCode A B)).fibreL L (Fin.append a b) Fin.elim0 t =
      ((padLeftCode (m := m) (fibreCode A)).prod (padRightCode (n := n) (fibreCode B))).fibreL
        L (Fin.append a b) Fin.elim0 t := by
    ext x
    let z := (fibreCode (extProdCode A B)).assignL L (Fin.append a b) Fin.elim0 x t
    change Holds L.pt ((A.dom.relabel extProdLeft ⊓ B.dom.relabel extProdRight).relabel
      (fibreVars (n + m) (k + l) (A.m + B.m))) z ↔
      Holds L.pt (((A.dom.relabel (fibreVars n k A.m)).relabel
        (Sum.map (Sum.map (Fin.castAdd m) id) id)).relabel
          (Sum.map id (Sum.map (Fin.castAdd l) (Fin.castAdd B.m))) ⊓
        ((B.dom.relabel (fibreVars m l B.m)).relabel
          (Sum.map (Sum.map (Fin.natAdd n) id) id)).relabel
            (Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd A.m)))) z
    simp only [Holds, Formula.realize_relabel, Formula.realize_inf,
      Function.comp_assoc, fibreVars_extProdLeft, fibreVars_extProdRight]
  rw [hdom]
  congr 1; funext x; congr 1
  unfold VFCode.formL
  let z := (fibreCode (extProdCode A B)).assignL L (Fin.append a b) Fin.elim0 x t
  show (∑ j : Fin (A.form.r + B.form.r),
      ((Fin.append (fun i => (A.form.pres i).relabel extProdLeft)
        (fun i => (B.form.pres i).relabel extProdRight) j).relabel
        (fibreVars (n + m) (k + l) (A.m + B.m))).valueL L z) =
    (∑ j : Fin (A.form.r + B.form.r),
      (Fin.append
        (fun i => (((A.form.pres i).relabel (fibreVars n k A.m)).relabel
          (Sum.map (Sum.map (Fin.castAdd m) id) id)).relabel
            (Sum.map id (Sum.map (Fin.castAdd l) (Fin.castAdd B.m))))
        (fun i => (((B.form.pres i).relabel (fibreVars m l B.m)).relabel
          (Sum.map (Sum.map (Fin.natAdd n) id) id)).relabel
            (Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd A.m)))) j).valueL L z)
  apply Finset.sum_congr rfl
  intro j _
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, Fin.append_left]
    simp only [valueL_relabel', Function.comp_assoc, fibreVars_extProdLeft]
  · rw [Fin.append_right, Fin.append_right]
    simp only [valueL_relabel', Function.comp_assoc, fibreVars_extProdRight]

include hU hS in
private theorem homLocal_prodHom {n m : ℕ}
    (X : Bounded.HomRep (S.base : Set M) n) (Y : Bounded.HomRep (S.base : Set M) m) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (a : Fin n → L.carrier) (b : Fin m → L.carrier),
        homLocal hc ϖ hU S hS (prodHom (fourierSetting hc S) X Y) L (Fin.append a b) =
          homLocal hc ϖ hU S hS X L a * homLocal hc ϖ hU S hS Y L b := by
  let A := codeOf hc ϖ hU S hS X.2
  let B := codeOf hc ϖ hU S hS Y.2
  let Z := (prodHom (fourierSetting hc S) X Y).2
  let C := codeOf hc ϖ hU S hS Z
  have hA := codeOf_spec hc ϖ hU S hS X.2
  have hB := codeOf_spec hc ϖ hU S hS Y.2
  have hC := codeOf_spec hc ϖ hU S hS Z
  obtain ⟨N, hN⟩ := fibre_volL_code_indep hc ϖ hU S hS Z C (extProdCode A B) hC.1
    (extProdCode_isQF hA.1 hB.1) hC.2 (extProdCode_realizes hc ϖ S X.2 Y.2 A B hA.2 hB.2)
  refine ⟨N, fun L hL a b => ?_⟩
  change qInvSqrt L.carrier ^ (X.1 + Y.1) * ((fibreCode C).volL L (Fin.append a b) Fin.elim0).toReal =
    (qInvSqrt L.carrier ^ X.1 * ((fibreCode A).volL L a Fin.elim0).toReal) *
      (qInvSqrt L.carrier ^ Y.1 * ((fibreCode B).volL L b Fin.elim0).toReal)
  rw [hN L hL (Fin.append a b), fibre_extProdCode_volL,
    volL_prod _ _ (padLeftCode_isQF (fibreCode_isQF A hA.1))
      (padRightCode_isQF (fibreCode_isQF B hB.1)),
    padLeftCode_volL, padRightCode_volL, ENNReal.toReal_mul, pow_add]
  ring

include hU hS in
theorem repLocal_prodRep {n m : ℕ}
    (R : Bounded.Rep (M := M) (S.base : Set M) n)
    (R' : Bounded.Rep (M := M) (S.base : Set M) m) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (a : Fin n → L.carrier) (b : Fin m → L.carrier),
        repLocal hc ϖ hU S hS (prodRep (fourierSetting hc S) R R') L (Fin.append a b) =
          repLocal hc ϖ hU S hS R L a * repLocal hc ϖ hU S hS R' L b := by
  let pairs := (R.pos ++ R.neg).flatMap fun X => (R'.pos ++ R'.neg).map fun Y => (X, Y)
  have hpair : ∀ p ∈ pairs.toFinset, ∀ᶠ L in largeP, ∀ a b,
      homLocal hc ϖ hU S hS (prodHom (fourierSetting hc S) p.1 p.2) L (Fin.append a b) =
        homLocal hc ϖ hU S hS p.1 L a * homLocal hc ϖ hU S hS p.2 L b := fun p _ =>
    (eventually_largeP_iff _).mpr (homLocal_prodHom hc ϖ hU S hS p.1 p.2)
  apply (eventually_largeP_iff _).mp
  filter_upwards [(Filter.eventually_all_finset pairs.toFinset).mpr hpair] with L hL a b
  have hlist (U : List (Bounded.HomRep (S.base : Set M) n))
      (V : List (Bounded.HomRep (S.base : Set M) m))
      (hU' : ∀ X ∈ U, X ∈ R.pos ++ R.neg) (hV' : ∀ Y ∈ V, Y ∈ R'.pos ++ R'.neg) :
      ((prodList (fourierSetting hc S) U V).map fun Z =>
          homLocal hc ϖ hU S hS Z L (Fin.append a b)).sum =
        (U.map fun X => homLocal hc ϖ hU S hS X L a).sum *
          (V.map fun Y => homLocal hc ϖ hU S hS Y L b).sum := by
    induction U with
    | nil => simp [prodList]
    | cons X U ih =>
        have hXmem : X ∈ R.pos ++ R.neg := hU' X List.mem_cons_self
        have hVmap : ∀ (W : List (Bounded.HomRep (S.base : Set M) m)),
            (∀ Y ∈ W, Y ∈ R'.pos ++ R'.neg) →
            ((W.map fun Y => prodHom (fourierSetting hc S) X Y).map fun Z =>
              homLocal hc ϖ hU S hS Z L (Fin.append a b)).sum =
              homLocal hc ϖ hU S hS X L a * (W.map fun Y => homLocal hc ϖ hU S hS Y L b).sum := by
          intro W
          induction W with
          | nil => intro _; simp
          | cons Y W ihW =>
              intro hW
              have hXY : (X, Y) ∈ pairs.toFinset := by
                rw [List.mem_toFinset]
                exact List.mem_flatMap.mpr ⟨X, hXmem,
                  List.mem_map.mpr ⟨Y, hW Y List.mem_cons_self, rfl⟩⟩
              simp only [List.map_cons, List.sum_cons, mul_add]
              rw [hL (X, Y) hXY a b, ihW (fun Z hZ => hW Z (List.mem_cons_of_mem _ hZ))]
        rw [prodList, List.flatMap_cons, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons, add_mul, hVmap V hV']
        change _ + ((prodList (fourierSetting hc S) U V).map fun Z =>
            homLocal hc ϖ hU S hS Z L (Fin.append a b)).sum = _
        rw [ih (fun Z hZ => hU' Z (List.mem_cons_of_mem _ hZ))]
  change ((prodList (fourierSetting hc S) R.pos R'.pos ++
      prodList (fourierSetting hc S) R.neg R'.neg).map
        fun Z => homLocal hc ϖ hU S hS Z L (Fin.append a b)).sum -
      ((prodList (fourierSetting hc S) R.pos R'.neg ++
        prodList (fourierSetting hc S) R.neg R'.pos).map
          fun Z => homLocal hc ϖ hU S hS Z L (Fin.append a b)).sum = _
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append,
    hlist R.pos R'.pos (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h),
    hlist R.neg R'.neg (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_right _ h),
    hlist R.pos R'.neg (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h),
    hlist R.neg R'.pos (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_left _ h)]
  unfold repLocal
  ring

/-! #### Coordinate pullbacks `pullRep` -/

private def pullCode {k n m : ℕ} (c : Fin k → Fin n) (A : VFCode 0 0 (k + m)) :
    VFCode 0 0 (n + m) where
  m := A.m
  dom := A.dom.relabel (codeVars' (FourierSection4.Bdd.liftC c m) id)
  form := A.form.relabel (codeVars' (FourierSection4.Bdd.liftC c m) id)

private theorem pullCode_isQF {k n m : ℕ} (c : Fin k → Fin n) {A : VFCode 0 0 (k + m)}
    (hA : A.IsQF) : (pullCode c A).IsQF :=
  ⟨hA.1.relabel (Sum.inl ∘ _), fun j => (hA.2 j).relabel (Sum.inl ∘ _)⟩

omit [CharZero (VF M)] in
private theorem pullCode_realizes {k n m : ℕ} (c : Fin k → Fin n) (hsurj : Function.Surjective c)
    (X : DiamondCategory.VFObject (S.base : Set M) (k + m)) (A : VFCode 0 0 (k + m))
    (hA : A.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    (pullCode c A).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc
        (Bounded.pullObj S.model00 hc S.uncountable S.saturated modelValued_compatible
          (FourierSection4.Bdd.liftC c m) (FourierSection4.Bdd.liftC_surjective c hsurj m) X)) := by
  rcases A with ⟨r, A, ω⟩
  have hr : X.labels = r := hA.arity
  subst r
  refine ⟨rfl, ?_, ?_⟩
  · intro x t
    change (x ∘ FourierSection4.Bdd.liftC c m, t) ∈ X.carrier.carrier ↔
      Holds ϖ (A.relabel (codeVars' (FourierSection4.Bdd.liftC c m) id))
        (Sum.elim noParams (Sum.elim (fun i => (x i).val) (fun i => (t i).val)))
    rw [Holds, Formula.realize_relabel]
    simp only [codeVars', Sum.elim_comp_map, Function.comp_id]
    exact hA.dom (x ∘ FourierSection4.Bdd.liftC c m) t
  · rintro ⟨⟨x, t⟩, hp⟩
    have hp' : (x ∘ FourierSection4.Bdd.liftC c m, t) ∈ X.carrier.carrier := hp
    obtain ⟨γ, hγ, hω⟩ := hA.form ⟨(x ∘ FourierSection4.Bdd.liftC c m, t), hp'⟩
    refine ⟨γ, fun j => ?_, ?_⟩
    · obtain ⟨u, hu, hv⟩ := hγ j
      refine ⟨u, fun u' hu' => ?_, hv⟩
      simp only [pullCode, FormCode.relabel, PresCode.relabel, Holds, Formula.realize_relabel,
        codeVars', Sum.elim_comp_map, Function.comp_id]
      exact hu u' hu'
    · exact (Bounded.pullObj_form S.model00 hc S.uncountable S.saturated modelValued_compatible
        (FourierSection4.Bdd.liftC c m) (FourierSection4.Bdd.liftC_surjective c hsurj m)
        X (x, t) hp).trans hω

private theorem fibre_pullCode_volL {k n m : ℕ} (c : Fin k → Fin n) (A : VFCode 0 0 (k + m))
    (L : PointedLocalField) (a : Fin n → L.carrier) :
    (fibreCode (pullCode c A)).volL L a Fin.elim0 = (fibreCode A).volL L (a ∘ c) Fin.elim0 := by
  rcases A with ⟨r, dom, form⟩
  have hass (u : Fin m → L.carrier) (t : Fin r → L.RV) :
      ((fibreCode (pullCode c ⟨r, dom, form⟩)).assignL L a Fin.elim0 u t ∘ fibreVars n m r) ∘
        codeVars' (FourierSection4.Bdd.liftC c m) id =
      (fibreCode ⟨r, dom, form⟩).assignL L (a ∘ c) Fin.elim0 u t ∘ fibreVars k m r := by
    funext i
    rcases i with (j | j) | (j | j)
    · exact j.elim0
    · exact j.elim0
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp [fibreVars, codeVars', FourierSection4.Bdd.liftC, VFCode.assignL,
          PointedLocalField.assign, mixedAssign]
    · rfl
  unfold VFCode.volL
  show (∑' t : Fin r → L.RV, _) = (∑' t : Fin r → L.RV, _)
  congr 1; funext t
  have hdom : (fibreCode (pullCode c ⟨r, dom, form⟩)).fibreL L a Fin.elim0 t =
      (fibreCode ⟨r, dom, form⟩).fibreL L (a ∘ c) Fin.elim0 t := by
    ext u
    change Holds L.pt ((dom.relabel _).relabel _) _ ↔ Holds L.pt (dom.relabel _) _
    rw [Holds, Formula.realize_relabel, Formula.realize_relabel, Holds, Formula.realize_relabel]
    exact (congrArg (Formula.Realize (M := PaperI.Section2.Pointed L.K L.pt) dom) (hass u t)).to_iff
  rw [hdom]
  congr 1; funext u; congr 1
  unfold VFCode.formL
  show (∑ j : Fin form.r,
      (((form.pres j).relabel (codeVars' (FourierSection4.Bdd.liftC c m) id)).relabel
        (fibreVars n m r)).valueL L ((fibreCode (pullCode c ⟨r, dom, form⟩)).assignL L a Fin.elim0 u t)) =
    (∑ j : Fin form.r,
      ((form.pres j).relabel (fibreVars k m r)).valueL L
        ((fibreCode ⟨r, dom, form⟩).assignL L (a ∘ c) Fin.elim0 u t))
  apply Finset.sum_congr rfl; intro j _
  rw [valueL_relabel', valueL_relabel', valueL_relabel', hass]

include hU hS in
theorem repLocal_pullRep {k n : ℕ} (c : Fin k → Fin n) (hsurj : Function.Surjective c)
    (R : Bounded.Rep (M := M) (S.base : Set M) k) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
      repLocal hc ϖ hU S hS (FourierSection4.Bdd.pullRep c hsurj (fourierSetting hc S) R) L a =
        repLocal hc ϖ hU S hS R L (a ∘ c) := by
  have hterm (X : Bounded.HomRep (S.base : Set M) k) : ∀ᶠ L in largeP, ∀ a : Fin n → L.carrier,
      homLocal hc ϖ hU S hS (FourierSection4.Bdd.pullHom c hsurj (fourierSetting hc S) X) L a =
        homLocal hc ϖ hU S hS X L (a ∘ c) := by
    let A := codeOf hc ϖ hU S hS X.2
    let Y := (FourierSection4.Bdd.pullHom c hsurj (fourierSetting hc S) X).2
    let B := codeOf hc ϖ hU S hS Y
    have hA := codeOf_spec hc ϖ hU S hS X.2
    have hB := codeOf_spec hc ϖ hU S hS Y
    have hcomp := (eventually_largeP_iff _).mpr
      (fibre_volL_code_indep hc ϖ hU S hS Y B (pullCode c A) hB.1 (pullCode_isQF c hA.1)
        hB.2 (pullCode_realizes hc ϖ S c hsurj X.2 A hA.2))
    filter_upwards [hcomp] with L hL a
    change qInvSqrt L.carrier ^ X.1 * ((fibreCode B).volL L a Fin.elim0).toReal =
      qInvSqrt L.carrier ^ X.1 * ((fibreCode A).volL L (a ∘ c) Fin.elim0).toReal
    rw [hL a, fibre_pullCode_volL]
  have hterms := (Filter.eventually_all_finset (R.pos ++ R.neg).toFinset).mpr (fun X _ => hterm X)
  apply (eventually_largeP_iff _).mp
  filter_upwards [hterms] with L hL a
  have hs (l : List (Bounded.HomRep (S.base : Set M) k)) (hl : ∀ X ∈ l, X ∈ R.pos ++ R.neg) :
      (l.map fun X => homLocal hc ϖ hU S hS
        (FourierSection4.Bdd.pullHom c hsurj (fourierSetting hc S) X) L a).sum =
      (l.map fun X => homLocal hc ϖ hU S hS X L (a ∘ c)).sum :=
    congrArg List.sum (List.map_congr_left fun X hX => hL X (List.mem_toFinset.mpr (hl X hX)) a)
  change repLocal hc ϖ hU S hS (FourierSection4.Bdd.pullRep c hsurj (fourierSetting hc S) R) L a = _
  simp only [repLocal, FourierSection4.Bdd.pullRep, List.map_map, Function.comp_def]
  rw [hs R.pos (fun X hX => List.mem_append_left _ hX),
    hs R.neg (fun X hX => List.mem_append_right _ hX)]
  rfl

/-! #### Multiplication by `𝐪 = [𝒪]` (`Bounded.Rep.mulObj`) -/

private def mulObjLeft {n k d r s : ℕ} :
    (Fin 0 ⊕ Fin 0) ⊕ (Fin (n + k) ⊕ Fin r) →
      (Fin 0 ⊕ Fin 0) ⊕ (Fin (n + (k + d)) ⊕ Fin (r + s)) :=
  codeVars' (finCongr (Nat.add_assoc n k d) ∘ Fin.castAdd d) (Fin.castAdd s)

private def mulObjRight {n k d r s : ℕ} :
    (Fin 0 ⊕ Fin 0) ⊕ (Fin d ⊕ Fin s) →
      (Fin 0 ⊕ Fin 0) ⊕ (Fin (n + (k + d)) ⊕ Fin (r + s)) :=
  codeVars' (finCongr (Nat.add_assoc n k d) ∘ Fin.natAdd (n + k)) (Fin.natAdd r)

private def mulObjCode {n k d : ℕ} (A : VFCode 0 0 (n + k)) (B : VFCode 0 0 d) :
    VFCode 0 0 (n + (k + d)) where
  m := A.m + B.m
  dom := A.dom.relabel mulObjLeft ⊓ B.dom.relabel mulObjRight
  form := ⟨A.form.r + B.form.r, Fin.append
    (A.form.relabel mulObjLeft).pres (B.form.relabel mulObjRight).pres⟩

private theorem mulObjCode_isQF {n k d : ℕ} {A : VFCode 0 0 (n + k)} {B : VFCode 0 0 d}
    (hA : A.IsQF) (hB : B.IsQF) : (mulObjCode A B).IsQF := by
  refine ⟨(hA.1.relabel (Sum.inl ∘ _)).inf (hB.1.relabel (Sum.inl ∘ _)), ?_⟩
  intro j
  change (Fin.append (fun i => (A.form.pres i).relabel mulObjLeft)
    (fun i => (B.form.pres i).relabel mulObjRight) j).IsQF
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact (hA.2 i).relabel (Sum.inl ∘ _)
  · rw [Fin.append_right]; exact (hB.2 i).relabel (Sum.inl ∘ _)

omit [CharZero (VF M)] in
private theorem mulObjCode_realizes {n k d : ℕ}
    (X : DiamondCategory.VFObject (S.base : Set M) (n + k))
    (U : DiamondCategory.VFObject (S.base : Set M) d)
    (A : VFCode 0 0 (n + k)) (B : VFCode 0 0 d)
    (hA : A.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc X))
    (hB : B.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc U)) :
    (mulObjCode A B).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc (Bounded.mulObj hc X U)) := by
  rcases A with ⟨r, A, ω⟩
  rcases B with ⟨s, B, η⟩
  have hr : X.labels = r := hA.arity
  have hs : U.labels = s := hB.arity
  subst r
  subst s
  refine ⟨rfl, ?_, ?_⟩
  · intro x t
    change (x ∘ finCongr (Nat.add_assoc n k d), t) ∈ (mixedProductDomain X.carrier U.carrier).carrier ↔
      Holds ϖ (A.relabel mulObjLeft ⊓ B.relabel mulObjRight)
        (Sum.elim noParams (Sum.elim (fun i => (x i).val) (fun i => (t i).val)))
    rw [mem_mixedProductDomain]
    simp only [Holds, Formula.realize_inf, Formula.realize_relabel, mulObjLeft, mulObjRight,
      codeVars', Sum.elim_comp_map, Function.comp_id]
    exact and_congr (hA.dom ((x ∘ finCongr (Nat.add_assoc n k d)) ∘ Fin.castAdd d) (t ∘ Fin.castAdd U.labels))
      (hB.dom ((x ∘ finCongr (Nat.add_assoc n k d)) ∘ Fin.natAdd (n + k)) (t ∘ Fin.natAdd X.labels))
  · rintro ⟨⟨x, t⟩, hp⟩
    have hp' : (x ∘ finCongr (Nat.add_assoc n k d), t) ∈ (mixedProductDomain X.carrier U.carrier).carrier := hp
    obtain ⟨hx, hu⟩ := (mem_mixedProductDomain _ _ _).mp hp'
    obtain ⟨γ, hγ, hω⟩ := hA.form ⟨((x ∘ finCongr (Nat.add_assoc n k d)) ∘ Fin.castAdd d,
      t ∘ Fin.castAdd U.labels), hx⟩
    obtain ⟨δ, hδ, hη⟩ := hB.form ⟨((x ∘ finCongr (Nat.add_assoc n k d)) ∘ Fin.natAdd (n + k),
      t ∘ Fin.natAdd X.labels), hu⟩
    refine ⟨Fin.append γ δ, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · obtain ⟨u, hu', hv⟩ := hγ i
        refine ⟨u, fun u' hu'' => ?_, ?_⟩
        · simp only [mulObjCode, Fin.append_left, FormCode.relabel, PresCode.relabel,
            Holds, Formula.realize_relabel, mulObjLeft, codeVars', Sum.elim_comp_map,
            Function.comp_id, Fin.cast_eq_self]
          exact hu' u' hu''
        · simpa only [mulObjCode, Fin.append_left, FormCode.relabel, PresCode.relabel] using hv
      · obtain ⟨u, hu', hv⟩ := hδ i
        refine ⟨u, fun u' hu'' => ?_, ?_⟩
        · simp only [mulObjCode, Fin.append_right, FormCode.relabel, PresCode.relabel,
            Holds, Formula.realize_relabel, mulObjRight, codeVars', Sum.elim_comp_map,
            Function.comp_id, Fin.cast_eq_self]
          exact hu' u' hu''
        · simpa only [mulObjCode, Fin.append_right, FormCode.relabel, PresCode.relabel] using hv
    · change gammaMapValue (Bounded.mulObj hc X U).form ⟨(x, t), hp⟩ = ∏ j, Fin.append γ δ j
      refine (DiamondProduct.productForm_value hc X U (x ∘ finCongr (Nat.add_assoc n k d)) t hp').trans ?_
      simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
      exact congrArg₂ (· * ·) hω hη

private theorem fibreVars_mulObjLeft {n k d r s : ℕ} :
    fibreVars n (k + d) (r + s) ∘ mulObjLeft =
      Sum.map id (Sum.map (Fin.castAdd d) (Fin.castAdd s)) ∘ fibreVars n k r := by
  funext i
  rcases i with (j | j) | (j | j)
  · exact j.elim0
  · exact j.elim0
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [fibreVars, mulObjLeft, codeVars', Function.comp_def, Sum.map_inr, Sum.map_inl,
        Sum.elim_inr, Sum.elim_inl, finCongr_apply]
      have hfin : Fin.cast (Nat.add_assoc n k d) (Fin.castAdd d (Fin.castAdd k i)) = Fin.castAdd (k + d) i := by
        ext; simp
      rw [hfin]
      simp [Fin.addCases_left]
    · simp only [fibreVars, mulObjLeft, codeVars', Function.comp_def, Sum.map_inr, Sum.map_inl,
        Sum.elim_inr, Sum.elim_inl, finCongr_apply]
      have hfin : Fin.cast (Nat.add_assoc n k d) (Fin.castAdd d (Fin.natAdd n i)) = Fin.natAdd n (Fin.castAdd d i) := by
        ext; simp
      rw [hfin]
      simp [Fin.addCases_right]
  · rfl

private theorem fibreVars_mulObjRight {n k d r s : ℕ} :
    fibreVars n (k + d) (r + s) ∘ mulObjRight =
      Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd r)) ∘
        Sum.map (Sum.map Fin.elim0 id) id := by
  funext i
  rcases i with (j | j) | (j | j)
  · exact j.elim0
  · exact j.elim0
  · simp only [fibreVars, mulObjRight, codeVars', Function.comp_def, Sum.map_inr, Sum.map_inl,
      Sum.elim_inr, Sum.elim_inl, finCongr_apply]
    have hfin : Fin.cast (Nat.add_assoc n k d) (Fin.natAdd (n + k) j) = Fin.natAdd n (Fin.natAdd k j) := by
      ext; simp [Nat.add_assoc]
    rw [hfin]
    simp [Fin.addCases_right]
  · rfl

private def constParamCode {n d : ℕ} (B : VFCode 0 0 d) : VFCode n 0 d where
  m := B.m
  dom := B.dom.relabel (Sum.map (Sum.map Fin.elim0 id) id)
  form := B.form.relabel (Sum.map (Sum.map Fin.elim0 id) id)

private theorem constParamCode_isQF {n d : ℕ} {B : VFCode 0 0 d} (hB : B.IsQF) :
    (constParamCode (n := n) B).IsQF :=
  ⟨hB.1.relabel (Sum.inl ∘ _), fun j => (hB.2 j).relabel (Sum.inl ∘ _)⟩

private theorem constParamCode_volL {n d : ℕ} (B : VFCode 0 0 d) (L : PointedLocalField)
    (a : Fin n → L.carrier) :
    (constParamCode (n := n) B).volL L a Fin.elim0 = B.volL L Fin.elim0 Fin.elim0 := by
  have hass (x : Fin d → L.carrier) (t : Fin B.m → L.RV) :
      (constParamCode (n := n) B).assignL L a Fin.elim0 x t ∘ Sum.map (Sum.map Fin.elim0 id) id =
        B.assignL L Fin.elim0 Fin.elim0 x t := by
    funext i
    rcases i with (i | i) | (i | i)
    · exact i.elim0
    · exact i.elim0
    · rfl
    · rfl
  unfold VFCode.volL
  congr 1; funext t
  have hdom : (constParamCode (n := n) B).fibreL L a Fin.elim0 t =
      B.fibreL L Fin.elim0 Fin.elim0 t := by
    ext x
    change Holds L.pt (B.dom.relabel _) _ ↔ Holds L.pt B.dom _
    rw [Holds, Formula.realize_relabel, hass]; rfl
  rw [hdom]
  congr 1; funext x; congr 1
  unfold VFCode.formL
  apply Finset.sum_congr rfl; intro j _
  change ((B.form.pres j).relabel _).valueL L _ = _
  rw [valueL_relabel', hass]

private theorem fibre_mulObjCode_volL {n k d : ℕ} (A : VFCode 0 0 (n + k)) (B : VFCode 0 0 d)
    (L : PointedLocalField) (a : Fin n → L.carrier) :
    (fibreCode (mulObjCode A B)).volL L a Fin.elim0 =
      ((fibreCode A).prod (constParamCode (n := n) B)).volL L a Fin.elim0 := by
  unfold VFCode.volL
  congr 1; funext t
  have hdom : (fibreCode (mulObjCode A B)).fibreL L a Fin.elim0 t =
      ((fibreCode A).prod (constParamCode (n := n) B)).fibreL L a Fin.elim0 t := by
    ext x
    let z := (fibreCode (mulObjCode A B)).assignL L a Fin.elim0 x t
    change Holds L.pt ((A.dom.relabel mulObjLeft ⊓ B.dom.relabel mulObjRight).relabel
      (fibreVars n (k + d) (A.m + B.m))) z ↔
      Holds L.pt (((A.dom.relabel (fibreVars n k A.m)).relabel
        (Sum.map id (Sum.map (Fin.castAdd d) (Fin.castAdd B.m)))) ⊓
        ((B.dom.relabel (Sum.map (Sum.map Fin.elim0 id) id)).relabel
          (Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd A.m))))) z
    simp only [Holds, Formula.realize_relabel, Formula.realize_inf,
      Function.comp_assoc, fibreVars_mulObjLeft, fibreVars_mulObjRight]
  rw [hdom]
  congr 1; funext x; congr 1
  unfold VFCode.formL
  let z := (fibreCode (mulObjCode A B)).assignL L a Fin.elim0 x t
  show (∑ j : Fin (A.form.r + B.form.r),
      ((Fin.append (fun i => (A.form.pres i).relabel mulObjLeft)
        (fun i => (B.form.pres i).relabel mulObjRight) j).relabel
        (fibreVars n (k + d) (A.m + B.m))).valueL L z) =
    (∑ j : Fin (A.form.r + B.form.r),
      (Fin.append
        (fun i => ((A.form.pres i).relabel (fibreVars n k A.m)).relabel
          (Sum.map id (Sum.map (Fin.castAdd d) (Fin.castAdd B.m))))
        (fun i => ((B.form.pres i).relabel (Sum.map (Sum.map Fin.elim0 id) id)).relabel
          (Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd A.m)))) j).valueL L z)
  apply Finset.sum_congr rfl
  intro j _
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, Fin.append_left]
    simp only [valueL_relabel', Function.comp_assoc, fibreVars_mulObjLeft]
  · rw [Fin.append_right, Fin.append_right]
    simp only [valueL_relabel', Function.comp_assoc, fibreVars_mulObjRight]

/-- The closed unit disc object `𝒪` over `S.base`. -/
def closedUnitObj : DiamondCategory.VFObject (S.base : Set M) 1 :=
  Bounded.closedDiscObject hc (Bounded.gammaNamed_one hc (S.base : Set M))

omit [CharZero (VF M)] in
theorem mk_mulObj_O {n : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) n) :
    (Quotient.mk _ (Bounded.Rep.mulObj hc (closedUnitObj hc S) R) : (fourierSetting hc S).Fun n) =
      HSMul.hSMul (α := KR (fourierSetting hc S)) (β := (fourierSetting hc S).Fun n)
        (qS (fourierSetting hc S)) (Quotient.mk _ R) := by
  refine Setting.Fun.ext fun a => ?_
  rw [smul_value]
  change (Bounded.Rep.mulObj hc (closedUnitObj hc S) R).value hc (ModelValueGroup M) a =
    Bounded.baseChangeKRC hc (ModelValueGroup M) (Bounded.subset_adjoinPt (S.base : Set M) a)
      (qS (fourierSetting hc S)) * R.value hc (ModelValueGroup M) a
  rw [Bounded.Rep.value_mulObj, mul_comm]
  rfl

include hU hS in
theorem repLocal_mulObj_O {n : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) n) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
      repLocal hc ϖ hU S hS (Bounded.Rep.mulObj hc (closedUnitObj hc S) R) L a =
        (qInvSqrt L.carrier)⁻¹ * repLocal hc ϖ hU S hS R L a := by
  have hO_real : codeO.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc (closedUnitObj hc S)) := by
    have h := codeO_realizes hc S ϖ
    exact ⟨rfl, h.dom, fun _ => ⟨Fin.elim0, fun j => j.elim0,
      (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩
  have hO_vol (L : PointedLocalField) : codeO.volL L Fin.elim0 Fin.elim0 = (L.q : ℝ≥0∞) := by
    have h := codeOM_volL L
    rw [volL_prod codeO codeM codeO_isQF codeM_isQF, codeM_volL, mul_one] at h
    exact h
  have hqmul (L : PointedLocalField) : qInvSqrt L.carrier * (L.q : ℝ) = (qInvSqrt L.carrier)⁻¹ := by
    have hqpos : (0 : ℝ) < ((q L.carrier : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.zero_lt_one.trans (one_lt_q L.carrier))
    unfold qInvSqrt PointedLocalField.q
    rw [show ((q L.carrier : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((q L.carrier : ℕ) : ℝ) =
        ((q L.carrier : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((q L.carrier : ℕ) : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hqpos, ← Real.rpow_neg hqpos.le]
    congr 1; norm_num
  have hterm (X : Bounded.HomRep (S.base : Set M) n) : ∀ᶠ L in largeP, ∀ a : Fin n → L.carrier,
      homLocal hc ϖ hU S hS (Bounded.HomRep.mulObj hc (closedUnitObj hc S) X) L a =
        (qInvSqrt L.carrier)⁻¹ * homLocal hc ϖ hU S hS X L a := by
    let A := codeOf hc ϖ hU S hS X.2
    let Y := (Bounded.HomRep.mulObj hc (closedUnitObj hc S) X).2
    let C := codeOf hc ϖ hU S hS Y
    have hA := codeOf_spec hc ϖ hU S hS X.2
    have hC := codeOf_spec hc ϖ hU S hS Y
    have hcomp := (eventually_largeP_iff _).mpr
      (fibre_volL_code_indep hc ϖ hU S hS Y C (mulObjCode A codeO) hC.1
        (mulObjCode_isQF hA.1 codeO_isQF) hC.2
        (mulObjCode_realizes hc ϖ S X.2 (closedUnitObj hc S) A codeO hA.2 hO_real))
    filter_upwards [hcomp] with L hL a
    change qInvSqrt L.carrier ^ (X.1 + 1) * ((fibreCode C).volL L a Fin.elim0).toReal =
      (qInvSqrt L.carrier)⁻¹ * (qInvSqrt L.carrier ^ X.1 * ((fibreCode A).volL L a Fin.elim0).toReal)
    rw [hL a, fibre_mulObjCode_volL,
      volL_prod _ _ (fibreCode_isQF A hA.1) (constParamCode_isQF codeO_isQF),
      constParamCode_volL, hO_vol L, ENNReal.toReal_mul, ENNReal.toReal_natCast, pow_succ]
    calc qInvSqrt L.carrier ^ X.1 * qInvSqrt L.carrier *
          (((fibreCode A).volL L a Fin.elim0).toReal * (L.q : ℝ))
        = (qInvSqrt L.carrier * (L.q : ℝ)) *
            (qInvSqrt L.carrier ^ X.1 * ((fibreCode A).volL L a Fin.elim0).toReal) := by ring
      _ = _ := by rw [hqmul L]
  have hterms := (Filter.eventually_all_finset (R.pos ++ R.neg).toFinset).mpr (fun X _ => hterm X)
  apply (eventually_largeP_iff _).mp
  filter_upwards [hterms] with L hL a
  have hs (l : List (Bounded.HomRep (S.base : Set M) n)) (hl : ∀ X ∈ l, X ∈ R.pos ++ R.neg) :
      (l.map fun X => homLocal hc ϖ hU S hS
        (Bounded.HomRep.mulObj hc (closedUnitObj hc S) X) L a).sum =
      (qInvSqrt L.carrier)⁻¹ * (l.map fun X => homLocal hc ϖ hU S hS X L a).sum := by
    induction l with
    | nil => simp
    | cons X l ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        rw [hL X (List.mem_toFinset.mpr (hl X List.mem_cons_self)) a,
          ih (fun Z hZ => hl Z (List.mem_cons_of_mem _ hZ))]
  change repLocal hc ϖ hU S hS (Bounded.Rep.mulObj hc (closedUnitObj hc S) R) L a = _
  simp only [repLocal, Bounded.Rep.mulObj, List.map_map, Function.comp_def]
  rw [hs R.pos (fun X hX => List.mem_append_left _ hX),
    hs R.neg (fun X hX => List.mem_append_right _ hX), mul_sub]

/-! #### Degree-0 indicator codes and `polyDiscRep` -/

/-- A parameter-free `VFCode 0 0 (n + 0)` with `m = 0` and zero form built from a formula on `Fin n`. -/
def zeroDegCode {n : ℕ} (φ : LRVpt.Formula (Fin n ⊕ Fin 0)) : VFCode 0 0 (n + 0) where
  m := 0
  dom := φ.relabel (Sum.elim (fun i => Sum.inr (Sum.inl (Fin.castAdd 0 i))) Fin.elim0)
  form := FormCode.zero

theorem zeroDegCode_isQF {n : ℕ} {φ : LRVpt.Formula (Fin n ⊕ Fin 0)} (hφ : φ.IsQF) :
    (zeroDegCode φ).IsQF :=
  ⟨hφ.relabel (Sum.inl ∘ _), fun j => j.elim0⟩

theorem fibre_zeroDegCode_volL {n : ℕ} (φ : LRVpt.Formula (Fin n ⊕ Fin 0))
    (L : PointedLocalField) (a : Fin n → L.carrier) :
    (fibreCode (zeroDegCode φ)).volL L a Fin.elim0 =
      if L.HoldsAt φ a Fin.elim0 then 1 else 0 := by
  let : Unique (Fin (fibreCode (zeroDegCode φ)).m → L.RV) :=
    inferInstanceAs (Unique (Fin 0 → L.RV))
  rw [VFCode.volL, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  have hform (x : Fin 0 → L.carrier) :
      (fibreCode (zeroDegCode φ)).formL L a Fin.elim0 x Fin.elim0 = 0 := by
    unfold VFCode.formL
    have : IsEmpty (Fin (fibreCode (zeroDegCode φ)).form.r) := inferInstanceAs (IsEmpty (Fin 0))
    exact Finset.sum_of_isEmpty _
  have hq : qpowQ L.carrier 0 = 1 := (qpowQ_coe_int (L := L.carrier) 0).trans qpow_zero
  change (∫⁻ x in (fibreCode (zeroDegCode φ)).fibreL L a Fin.elim0 Fin.elim0,
    qpowQ L.carrier ((fibreCode (zeroDegCode φ)).formL L a Fin.elim0 x Fin.elim0)
      ∂haarPi L.carrier 0) = _
  simp_rw [hform, hq]
  rw [setLIntegral_one]
  have hmem (x : Fin 0 → L.carrier) :
      x ∈ (fibreCode (zeroDegCode φ)).fibreL L a Fin.elim0 Fin.elim0 ↔
        L.HoldsAt φ a Fin.elim0 := by
    change Holds L.pt ((φ.relabel _).relabel (fibreVars n 0 0)) _ ↔ Holds L.pt φ _
    unfold Holds
    rw [Formula.realize_relabel, Formula.realize_relabel]
    have hcomp :
        ((fibreCode (zeroDegCode φ)).assignL L a Fin.elim0 x Fin.elim0 ∘ fibreVars n 0 0) ∘
          Sum.elim (fun i : Fin n => Sum.inr (Sum.inl (Fin.castAdd 0 i))) Fin.elim0 =
        L.assign a Fin.elim0 := by
      funext i
      rcases i with i | i
      · simp only [fibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign,
          Function.comp_def, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left]
      · exact i.elim0
    rw [hcomp]
  by_cases h : L.HoldsAt φ a Fin.elim0
  · rw [ite_eq_left_iff.mpr fun h' => (h' h).elim]
    have huniv : (fibreCode (zeroDegCode φ)).fibreL L a Fin.elim0 Fin.elim0 = Set.univ :=
      Set.eq_univ_of_forall fun x => (hmem x).mpr h
    rw [huniv, haarPi_univ_zero]
  · rw [ite_eq_right_iff.mpr fun h' => (h h').elim]
    have hempty : (fibreCode (zeroDegCode φ)).fibreL L a Fin.elim0 Fin.elim0 = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => h ((hmem x).mp hx)
    rw [hempty, measure_empty]

omit [CharZero (VF M)] in
theorem zeroDegCode_realizes_plain {n : ℕ} (φ : LRVpt.Formula (Fin n ⊕ Fin 0))
    (X : DiamondCategory.VFObject (S.base : Set M) (n + 0))
    (hlab : X.labels = 0)
    (hform : ∀ p, gammaMapValue X.form p = 1)
    (hdom : ∀ (x : Fin (n + 0) → VF M) (t : Fin X.labels → DiamondIntegral.Section2.RVInfinity M),
      (x, t) ∈ X.carrier.carrier ↔ Holds ϖ φ (vfAssign (x ∘ Fin.castAdd 0))) :
    (zeroDegCode φ).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc X) := by
  rcases X with ⟨r, carrier, form, proper⟩
  dsimp only at hlab hform hdom
  subst r
  refine ⟨rfl, fun x t => ?_, fun w => ⟨Fin.elim0, fun j => j.elim0, ?_⟩⟩
  · refine (hdom x t).trans ?_
    change Holds ϖ φ (vfAssign (x ∘ Fin.castAdd 0)) ↔ Holds ϖ (φ.relabel _) _
    unfold Holds
    rw [Formula.realize_relabel]
    have hcomp :
        Sum.elim noParams (Sum.elim (fun i => (x i).val) (fun i => (t i).val)) ∘
          Sum.elim (fun i : Fin n => Sum.inr (Sum.inl (Fin.castAdd 0 i))) Fin.elim0 =
        vfAssign (x ∘ Fin.castAdd 0) := by
      funext i
      rcases i with i | i
      · rfl
      · exact i.elim0
    rw [hcomp]
  · change gammaMapValue form w = ∏ j : Fin 0, Fin.elim0 j
    rw [Finset.prod_of_isEmpty _, hform w]

include hU hS in
/-- Single-term representative of the indicator of `𝔬(0, m v(ϖ))^n`. -/
def polyDiscRep (n : ℕ) (m : ℤ) : Bounded.Rep (M := M) (S.base : Set M) n :=
  have hγ : Bounded.GammaNamed (S.base : Set M) (ptVal ϖ hU ^ m) :=
    gammaNamed_zpow hc ϖ hU S hS (ptVF ϖ hU) rfl (ptVF_ne_zero ϖ hU) m
  ⟨[⟨0, Bounded.polyDiscObject hc hγ n⟩], []⟩

omit [CharZero (VF M)] in
private theorem polyDiscObject_labels {T : Set M} {γ : Gamma M} (hγ : Bounded.GammaNamed T γ) :
    ∀ n : ℕ, (Bounded.polyDiscObject hc hγ n).labels = 0
  | 0 => rfl
  | n + 1 => by
      change (Bounded.polyDiscObject hc hγ n).labels + (Bounded.openDiscObject hc hγ).labels = 0
      rw [polyDiscObject_labels hγ n]; rfl

omit [CharZero (VF M)] in
private theorem polyDiscObject_form {T : Set M} {γ : Gamma M} (hγ : Bounded.GammaNamed T γ) :
    ∀ (n : ℕ) (p : (Bounded.polyDiscObject hc hγ n).carrier),
      gammaMapValue (Bounded.polyDiscObject hc hγ n).form p = 1
  | 0, _ => rfl
  | n + 1, ⟨⟨x, t⟩, hp⟩ => by
      refine (DiamondProduct.productForm_value hc (Bounded.polyDiscObject hc hγ n)
        (Bounded.openDiscObject hc hγ) x t hp).trans ?_
      rw [polyDiscObject_form hγ n, one_mul]
      rfl

include hU hS in
theorem polyDiscRep_value (n : ℕ) (m : ℤ) (a : Fin n → VF M) :
    (polyDiscRep hc ϖ hU S hS n m).value hc (ModelValueGroup M) a =
      if ∀ i, (ptVal ϖ hU ^ m).val < vfValue (a i) then 1 else 0 := by
  have hγ : Bounded.GammaNamed (S.base : Set M) (ptVal ϖ hU ^ m) :=
    gammaNamed_zpow hc ϖ hU S hS (ptVF ϖ hU) rfl (ptVF_ne_zero ϖ hU) m
  have hv : (polyDiscRep hc ϖ hU S hS n m).value hc (ModelValueGroup M) a =
      Bounded.valueAt hc (ModelValueGroup M) (n := n) (k := 0) (Bounded.polyDiscObject hc hγ n) a := by
    simp [polyDiscRep, Bounded.Rep.value]
  rw [hv]
  by_cases ha : ∀ i, (ptVal ϖ hU ^ m).val < vfValue (a i)
  · rw [ite_eq_left_iff.mpr fun h => (h ha).elim]
    show Bounded.toKRC hc (ModelValueGroup M) _
      (Bounded.cls hc (Bounded.fibreObject (n := n) (k := 0) (Bounded.polyDiscObject hc hγ n) a)) = 1
    have hpt : Bounded.fibreObject (n := n) (k := 0) (Bounded.polyDiscObject hc hγ n) a =
        Bounded.pointObject hc (Bounded.adjoinPt (S.base : Set M) a) := by
      refine Bounded.obj_ext (polyDiscObject_labels hc hγ n) ?_ ?_
      · rintro ⟨x, t⟩
        show (Fin.append a x, t) ∈ (Bounded.polyDiscObject hc hγ n).carrier.carrier ↔ True
        rw [Bounded.mem_polyDiscObject]
        refine ⟨fun _ => trivial, fun _ i => ?_⟩
        have heq : Fin.append a x i = a (Fin.cast (Nat.add_zero n) i) := by
          change Fin.append a x (Fin.castAdd 0 (Fin.cast (Nat.add_zero n) i)) = _
          rw [Fin.append_left]
        rw [heq]; exact ha _
      · rintro ⟨x, t⟩ hA _
        exact polyDiscObject_form hc hγ n _
    rw [hpt]
    have h1 : (Bounded.cls hc (Bounded.pointObject hc (Bounded.adjoinPt (S.base : Set M) a)) :
        KD hc (Bounded.adjoinPt (S.base : Set M) a)) = 1 :=
      DiamondRing.ringClass_one _ _ _
    rw [h1, map_one]
  · rw [ite_eq_right_iff.mpr fun h => (ha h).elim]
    show Bounded.toKRC hc (ModelValueGroup M) _
      (Bounded.cls hc (Bounded.fibreObject (n := n) (k := 0) (Bounded.polyDiscObject hc hγ n) a)) = 0
    rw [Bounded.cls_of_empty hc (ModelValueGroup M) _ ?_, map_zero]
    refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨x, t⟩ hp => ha fun i => ?_
    have h := (Bounded.mem_polyDiscObject hc hγ n (Fin.append a x) t).mp hp (Fin.castAdd 0 i)
    rwa [Fin.append_left] at h

include hU hS in
theorem repLocal_polyDiscRep (n : ℕ) (m : ℤ) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
      repLocal hc ϖ hU S hS (polyDiscRep hc ϖ hU S hS n m) L a =
        if ∀ i, ((m * eL L : ℤ) : WithTop ℤ) < ord L.carrier (a i) then 1 else 0 := by
  have hγ : Bounded.GammaNamed (S.base : Set M) (ptVal ϖ hU ^ m) :=
    gammaNamed_zpow hc ϖ hU S hS (ptVF ϖ hU) rfl (ptVF_ne_zero ϖ hU) m
  let X : DiamondCategory.VFObject (S.base : Set M) (n + 0) := Bounded.polyDiscObject hc hγ n
  let c := codeOf hc ϖ hU S hS X
  have hc' := codeOf_spec hc ϖ hU S hS X
  have hreal : (zeroDegCode (openPolyFormula n m)).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc X) :=
    zeroDegCode_realizes_plain hc ϖ S (openPolyFormula n m) X (polyDiscObject_labels hc hγ n)
      (polyDiscObject_form hc hγ n) (fun x t => by
        rw [Bounded.mem_polyDiscObject, holds_openPolyFormula_model ϖ hU m]
        exact ⟨fun h i => h (Fin.castAdd 0 i), fun h i => by
          have hi : i = Fin.castAdd 0 (Fin.cast (Nat.add_zero n) i) := rfl
          rw [hi]; exact h _⟩)
  obtain ⟨N, hN⟩ := fibre_volL_code_indep hc ϖ hU S hS X c (zeroDegCode (openPolyFormula n m))
    hc'.1 (zeroDegCode_isQF (openPolyFormula_isQF n m)) hc'.2 hreal
  refine ⟨N, fun L hL a => ?_⟩
  have hrep : repLocal hc ϖ hU S hS (polyDiscRep hc ϖ hU S hS n m) L a =
      qInvSqrt L.carrier ^ 0 * ((fibreCode c).volL L a Fin.elim0).toReal := by
    simp [polyDiscRep, repLocal, homLocal, c, X]
  rw [hrep, pow_zero, one_mul, hN L hL a, fibre_zeroDegCode_volL,
    holdsAt_openPolyFormula_local L m a]
  split_ifs <;> simp

/-! ### Constructing `spC` without `hhens`, and representative independence of `locC` -/

include hU hS in
theorem exists_spC :
    ∃ spC : KCC (fourierSetting hc S) →+* Filter.Germ largePP ℂ,
      ∀ (Φ : FnOmega (fourierSetting hc S)) (R : Bounded.Rep (M := M) (S.base : Set M) 1),
        Quotient.mk _ R = Φ.1 →
          spC (Ideal.Quotient.mk _ Φ) =
            ↑(fun x : CharPair => spPsi (loc1 hc ϖ hU S hS R x.1) (x.2 : AddChar x.1.carrier ℂ)) := by
  let Sf := fourierSetting hc S
  let fRep (Φ : FnOmega Sf) : Bounded.Rep (M := M) (S.base : Set M) 1 :=
    Classical.choose (Quotient.exists_rep Φ.1)
  have hfRep (Φ : FnOmega Sf) : Quotient.mk _ (fRep Φ) = Φ.1 :=
    Classical.choose_spec (Quotient.exists_rep Φ.1)
  have hval_indep (Φ : FnOmega Sf) (R R' : Bounded.Rep (M := M) (S.base : Set M) 1)
      (hR : Quotient.mk _ R = Φ.1) (hR' : Quotient.mk _ R' = Φ.1) :
      (↑(fun x : CharPair => spPsi (loc1 hc ϖ hU S hS R x.1) (x.2 : AddChar x.1.carrier ℂ)) :
          Filter.Germ largePP ℂ) =
        ↑(fun x : CharPair => spPsi (loc1 hc ϖ hU S hS R' x.1) (x.2 : AddChar x.1.carrier ℂ)) := by
    obtain ⟨N, hN⟩ := repLocal_eq_of_mk_eq hc ϖ hU S hS R R' (hR.trans hR'.symm)
    apply Filter.Germ.coe_eq.mpr
    apply (eventually_largePP_iff _).mpr
    refine ⟨N, fun x hx => ?_⟩
    unfold spPsi loc1
    exact finsum_congr fun q => by rw [hN x.1 hx ![Quotient.out q] ]
  let gFun : FnOmega Sf → Filter.Germ largePP ℂ := fun Φ =>
    ↑(fun x : CharPair => spPsi (loc1 hc ϖ hU S hS (fRep Φ) x.1) (x.2 : AddChar x.1.carrier ℂ))
  have hgFun_eq (Φ : FnOmega Sf) (R : Bounded.Rep (M := M) (S.base : Set M) 1)
      (hR : Quotient.mk _ R = Φ.1) :
      gFun Φ = ↑(fun x : CharPair => spPsi (loc1 hc ϖ hU S hS R x.1) (x.2 : AddChar x.1.carrier ℂ)) :=
    hval_indep Φ (fRep Φ) R (hfRep Φ) hR
  let gHom : FnOmega Sf →+* Filter.Germ largePP ℂ :=
    { toFun := gFun
      map_one' := by
        let R1 := polyDiscRep hc ϖ hU S hS 1 0
        have hR1 : Quotient.mk _ R1 = (1 : FnOmega Sf).1 := by
          refine Setting.Fun.ext fun a => ?_
          change R1.value hc (ModelValueGroup M) a = Setting.Fun.value Sf (mmFun Sf) a
          rw [polyDiscRep_value hc ϖ hU S hS 1 0 a]
          have hiff : (∀ i : Fin 1, (ptVal ϖ hU ^ (0 : ℤ)).val < vfValue (a i)) ↔ a 0 ∈ mmSet := by
            simp only [Fin.forall_fin_one, zpow_zero]
            rfl
          by_cases ha : a 0 ∈ mmSet
          · rw [ite_eq_left_iff.mpr fun h => (h (hiff.mpr ha)).elim, mmFun_value_mem a ha]
          · rw [ite_eq_right_iff.mpr fun h => (ha (hiff.mp h)).elim, mmFun_value_not_mem a ha]
        rw [hgFun_eq 1 R1 hR1]
        obtain ⟨N, hN⟩ := repLocal_polyDiscRep hc ϖ hU S hS 1 0
        apply Filter.Germ.coe_eq.mpr
        apply (eventually_largePP_iff _).mpr
        refine ⟨N, fun ⟨L, ψ, hψ⟩ hx => ?_⟩
        unfold spPsi loc1
        have hterm (q : L.carrier ⧸ mmSub L.carrier) :
            (repLocal hc ϖ hU S hS R1 L ![Quotient.out q] : ℂ) * ψ (Quotient.out q) =
              if q = 0 then 1 else 0 := by
          rw [hN L hx ![Quotient.out q] ]
          have hiff : (∀ i : Fin 1, (((0 : ℤ) * eL L : ℤ) : WithTop ℤ) < ord L.carrier ((![Quotient.out q] : Fin 1 → L.carrier) i)) ↔
              q = 0 := by
            rw [Fin.forall_fin_one, zero_mul, Matrix.cons_val_zero,
              SpecializingHK.PaperII.Section5.lt_ord_iff_add_one_le_ord, zero_add]
            change Quotient.out q ∈ fracIdeal L.carrier 1 ↔ q = 0
            rw [SpecializingHK.PaperII.Section5.fracIdeal_one]
            exact quotient_out_eq_zero_iff L.carrier q
          by_cases hq : q = 0
          · rw [ite_eq_left_iff.mpr fun h => (h (hiff.mpr hq)).elim,
              ite_eq_left_iff.mpr fun h => (h hq).elim]
            subst hq
            simp [hψ.1 _ (quotient_out_zero_mem_maxIdeal L.carrier)]
          · rw [ite_eq_right_iff.mpr fun h => (hq (hiff.mp h)).elim,
              ite_eq_right_iff.mpr fun h => (hq h).elim]
            simp
        simp_rw [hterm]
        rw [finsum_eq_single _ (0 : L.carrier ⧸ mmSub L.carrier)
            (fun q hq => ite_eq_right_iff.mpr fun h => (hq h).elim),
          ite_eq_left_iff.mpr fun h => (h rfl).elim]
      map_zero' := by
        have h0 : Quotient.mk _ (Bounded.Rep.zero (M := M) (S := (S.base : Set M)) (n := 1)) = (0 : FnOmega Sf).1 := rfl
        rw [hgFun_eq 0 Bounded.Rep.zero h0]
        apply Filter.Germ.coe_eq.mpr
        apply Filter.Eventually.of_forall
        intro x
        simp [spPsi, loc1, repLocal, Bounded.Rep.zero]
      map_add' := fun Φ Ψ => by
        let R := fRep Φ
        let R' := fRep Ψ
        have hadd : Quotient.mk _ (R.add R') = (Φ + Ψ).1 := by
          show Quotient.mk _ (R.add R') = Φ.1 + Ψ.1
          rw [← hfRep Φ, ← hfRep Ψ]; rfl
        rw [hgFun_eq (Φ + Ψ) (R.add R') hadd, hgFun_eq Φ R (hfRep Φ), hgFun_eq Ψ R' (hfRep Ψ)]
        obtain ⟨_, N₁, hN₁⟩ := proposition_3_5_1 hc ϖ hU S hS Φ R (hfRep Φ)
        obtain ⟨_, N₂, hN₂⟩ := proposition_3_5_1 hc ϖ hU S hS Ψ R' (hfRep Ψ)
        apply Filter.Germ.coe_eq.mpr
        apply (eventually_largePP_iff _).mpr
        refine ⟨max N₁ N₂, fun x hx => ?_⟩
        have h1 := (hN₁ x.1 (lt_of_le_of_lt (le_max_left _ _) hx)).2.2
        have h2 := (hN₂ x.1 (lt_of_le_of_lt (le_max_right _ _) hx)).2.2
        have hs1 : (Function.support fun d : x.1.carrier ⧸ mmSub x.1.carrier =>
            (loc1 hc ϖ hU S hS R x.1 (Quotient.out d) : ℂ) * (x.2 : AddChar x.1.carrier ℂ) (Quotient.out d)).Finite :=
          h1.subset fun d hd h0 => hd (by simp [h0])
        have hs2 : (Function.support fun d : x.1.carrier ⧸ mmSub x.1.carrier =>
            (loc1 hc ϖ hU S hS R' x.1 (Quotient.out d) : ℂ) * (x.2 : AddChar x.1.carrier ℂ) (Quotient.out d)).Finite :=
          h2.subset fun d hd h0 => hd (by simp [h0])
        have hloc (d : x.1.carrier) :
            loc1 hc ϖ hU S hS (R.add R') x.1 d =
              loc1 hc ϖ hU S hS R x.1 d + loc1 hc ϖ hU S hS R' x.1 d := by
          simp only [loc1, repLocal, Bounded.Rep.add, List.map_append, List.sum_append]
          ring
        change spPsi (loc1 hc ϖ hU S hS (R.add R') x.1) _ =
          spPsi (loc1 hc ϖ hU S hS R x.1) _ + spPsi (loc1 hc ϖ hU S hS R' x.1) _
        unfold spPsi
        simp_rw [hloc, Complex.ofReal_add, add_mul]
        exact finsum_add_distrib hs1 hs2
      map_mul' := fun Φ Ψ => by
        let R := fRep Φ
        let R' := fRep Ψ
        let R'' := fRep (Φ * Ψ)
        obtain ⟨N, hN⟩ := proposition_3_5_3 hc ϖ hU S hS Φ Ψ R R' R'' (hfRep Φ) (hfRep Ψ) (hfRep (Φ * Ψ))
        rw [hgFun_eq (Φ * Ψ) R'' (hfRep (Φ * Ψ)), hgFun_eq Φ R (hfRep Φ), hgFun_eq Ψ R' (hfRep Ψ)]
        apply Filter.Germ.coe_eq.mpr
        apply (eventually_largePP_iff _).mpr
        exact ⟨N, fun x hx => (hN x.1 hx).2 x.2.1 x.2.2⟩ }
  refine ⟨Ideal.Quotient.lift (fnVOIdeal Sf) gHom (fun Φ hΦ => ?_), fun Φ R hR => ?_⟩
  · obtain ⟨N, hN⟩ := proposition_3_5_2 hc ϖ hU S hS Φ hΦ (fRep Φ) (hfRep Φ)
    change gFun Φ = 0
    apply Filter.Germ.coe_eq.mpr
    apply (eventually_largePP_iff _).mpr
    exact ⟨N, fun x hx => hN x.1 hx x.2.1 x.2.2⟩
  · exact hgFun_eq Φ R hR

include hU hS in
theorem locC_congr_of_ifn_eq {n : ℕ} (F F' : IRep (fourierSetting hc S) n)
    (R R' : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hR : Quotient.mk _ R = F.1) (hR' : Quotient.mk _ R' = F'.1)
    (heq : (Submodule.Quotient.mk F : IFn (fourierSetting hc S) n) = Submodule.Quotient.mk F') :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ a : Fin n → L.carrier,
      locC hc ϖ hU S hS R L ψ a = locC hc ϖ hU S hS R' L ψ a := by
  obtain ⟨spC, hspC⟩ := exists_spC hc ϖ hU S hS
  have h5 := (proposition_3_5_5 hc ϖ hU S hS (n := n) ⊤ BoundedFormula.IsQF.top Set.univ
    (by ext a; simp [Holds]) spC hspC).1 F F' R R' hR hR' heq
  obtain ⟨N, hN⟩ := h5
  exact ⟨N, fun L hL ψ hψ a => hN L hL ψ hψ a (by simp [PointedLocalField.HoldsAt, Holds])⟩

/-! ### General translation invariance and vanishing/constancy of `repLocal` -/

/-- The coordinate embedding vector `∑_{l : I l = j} b l` for an injective `I : Fin r → Fin k`. -/
def embedVec {K : Type*} [AddCommMonoid K] {k r : ℕ} (I : Fin r → Fin k)
    (b : Fin r → K) : Fin k → K :=
  fun j => ∑ l : Fin r, if I l = j then b l else 0

theorem embedVec_apply_eq {K : Type*} [AddCommMonoid K] {k r : ℕ} {I : Fin r → Fin k}
    (hI : Function.Injective I) (b : Fin r → K) (l : Fin r) :
    embedVec I b (I l) = b l := by
  unfold embedVec
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hne; exact ite_eq_right_iff.mpr fun h => (hne (hI h)).elim
  · intro h; exact (h (Finset.mem_univ l)).elim

theorem embedVec_apply_not_mem {K : Type*} [AddCommMonoid K] {k r : ℕ} {I : Fin r → Fin k}
    (b : Fin r → K) {j : Fin k} (hj : ∀ l, I l ≠ j) :
    embedVec I b j = 0 := by
  unfold embedVec
  exact Finset.sum_eq_zero fun l _ => ite_eq_right_iff.mpr fun h => (hj l h).elim

/-- The shear matrix on `Fin (k + r)` sending `(a, b) ↦ (a - embedVec I b, b)`. -/
def shearEmbedMatrix {K : Type*} [Ring K] {k r : ℕ} (I : Fin r → Fin k) :
    Matrix (Fin (k + r)) (Fin (k + r)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K)
      (fun j l => if I l = j then (-1 : K) else 0)
      (0 : Matrix (Fin r) (Fin k) K)
      (1 : Matrix (Fin r) (Fin r) K))

theorem shearEmbedMatrix_det {K : Type*} [CommRing K] {k r : ℕ} (I : Fin r → Fin k) :
    (shearEmbedMatrix (K := K) I).det = 1 := by
  unfold shearEmbedMatrix
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

theorem finSumFinEquiv_symm_castAdd' {k r : ℕ} (j : Fin k) :
    (finSumFinEquiv (m := k) (n := r)).symm (Fin.castAdd r j) = Sum.inl j :=
  finSumFinEquiv.injective (by simp)

theorem finSumFinEquiv_symm_natAdd' {k r : ℕ} (l : Fin r) :
    (finSumFinEquiv (m := k) (n := r)).symm (Fin.natAdd k l) = Sum.inr l :=
  finSumFinEquiv.injective (by simp)

theorem shearEmbedMatrix_mulVec {K : Type*} [CommRing K] {k r : ℕ} (I : Fin r → Fin k)
    (a : Fin k → K) (b : Fin r → K) :
    shearEmbedMatrix (K := K) I *ᵥ Fin.append a b = Fin.append (a - embedVec I b) b := by
  funext u
  refine Fin.addCases (fun j => ?_) (fun j => ?_) u
  · rw [Fin.append_left, Pi.sub_apply]
    change (∑ v : Fin (k + r), shearEmbedMatrix (K := K) I (Fin.castAdd r j) v * Fin.append a b v) = _
    rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin k, shearEmbedMatrix (K := K) I (Fin.castAdd r j) (Fin.castAdd r i) *
        Fin.append a b (Fin.castAdd r i)) = a j := by
      simp only [shearEmbedMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_castAdd', Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Fin.append_left]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have h2 : (∑ l : Fin r, shearEmbedMatrix (K := K) I (Fin.castAdd r j) (Fin.natAdd k l) *
        Fin.append a b (Fin.natAdd k l)) = -embedVec I b j := by
      simp only [shearEmbedMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_castAdd', finSumFinEquiv_symm_natAdd', Matrix.fromBlocks_apply₁₂,
        Fin.append_right, embedVec, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [h1, h2, sub_eq_add_neg]
  · rw [Fin.append_right]
    change (∑ v : Fin (k + r), shearEmbedMatrix (K := K) I (Fin.natAdd k j) v * Fin.append a b v) = _
    rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin k, shearEmbedMatrix (K := K) I (Fin.natAdd k j) (Fin.castAdd r i) *
        Fin.append a b (Fin.castAdd r i)) = 0 := by
      simp [shearEmbedMatrix]
    have h2 : (∑ l : Fin r, shearEmbedMatrix (K := K) I (Fin.natAdd k j) (Fin.natAdd k l) *
        Fin.append a b (Fin.natAdd k l)) = b j := by
      simp only [shearEmbedMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_natAdd', Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Fin.append_right]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [h1, h2, zero_add]

include hU hS in
theorem repLocal_translate_inv {k r : ℕ} (I : Fin r → Fin k)
    (R : Bounded.Rep (M := M) (S.base : Set M) k) (m : ℤ)
    (hinv : ∀ (a : Fin k → VF M) (b : Fin r → VF M),
      (∀ l, (ptVal ϖ hU ^ m).val < vfValue (b l)) →
        Agr hc (R.value hc (ModelValueGroup M) a)
          (R.value hc (ModelValueGroup M) (a + embedVec I b))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (a : Fin k → L.carrier) (b : Fin r → L.carrier),
        (∀ l, ((m * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b l)) →
          repLocal hc ϖ hU S hS R L (a + embedVec I b) = repLocal hc ϖ hU S hS R L a := by
  let Sf := fourierSetting hc S
  let Rdisc := polyDiscRep hc ϖ hU S hS r m
  let R1 := prodRep Sf R Rdisc
  let Mat : Matrix (Fin (k + r)) (Fin (k + r)) (VF M) := shearEmbedMatrix I
  let ML : ∀ L : PointedLocalField, Matrix (Fin (k + r)) (Fin (k + r)) L.carrier :=
    fun _ => shearEmbedMatrix I
  have hMat : ∀ i j, (Mat i j).val ∈ (S.base : Set M) := by
    intro i j
    simp only [Mat, shearEmbedMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      split_ifs
      · exact Sf.one_mem_base
      · exact Sf.zero_mem_base
    · simp only [Matrix.fromBlocks_apply₁₂]
      split_ifs
      · exact Sf.neg_one_mem_base
      · exact Sf.zero_mem_base
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact Sf.zero_mem_base
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs
      · exact Sf.one_mem_base
      · exact Sf.zero_mem_base
  have hdet : Mat.det ≠ 0 := by
    rw [show Mat.det = 1 from shearEmbedMatrix_det I]
    exact one_ne_zero
  have hML : ∀ i j, IsSpecOf ϖ (Mat i j) (fun L => ML L i j) := by
    intro i j
    simp only [Mat, ML, shearEmbedMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      split_ifs
      · exact isSpecOf_one ϖ
      · exact isSpecOf_zero ϖ
    · simp only [Matrix.fromBlocks_apply₁₂]
      split_ifs
      · exact isSpecOf_neg_one ϖ
      · exact isSpecOf_zero ϖ
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact isSpecOf_zero ϖ
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs
      · exact isSpecOf_one ϖ
      · exact isSpecOf_zero ϖ
  let w : Fin (k + r) → VF M := 0
  have hw : ∀ j, (w j).val ∈ (S.base : Set M) := fun _ => Sf.zero_mem_base
  have hwL : ∀ j, IsSpecOf ϖ (w j) (fun _ => (0 : _)) := fun _ => isSpecOf_zero ϖ
  let τ := Sf.affineTransport Mat hMat hdet w hw
  have hτ_pt (a : Fin k → VF M) (b : Fin r → VF M) :
      τ.pt (Fin.append a b) = Fin.append (a + embedVec I b) b := by
    have hmul := Sf.affineTransport_pt Mat hMat hdet w hw (Fin.append a b)
    simp only [w, add_zero] at hmul
    have hmul' : Mat *ᵥ Fin.append (a + embedVec I b) b = Fin.append a b := by
      dsimp only [Mat]
      rw [shearEmbedMatrix_mulVec, add_sub_cancel_right]
    have hinj : Function.Injective (Mat.mulVec) := by
      have hu : IsUnit Mat.det := isUnit_iff_ne_zero.mpr hdet
      intro x y hxy
      have h := congrArg (Mat⁻¹.mulVec) hxy
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using h
    exact hinj (hmul.trans hmul'.symm)
  let R2 := Bounded.Rep.push τ R1
  have hR12 : (Quotient.mk _ R2 : Sf.Fun (k + r)) = Quotient.mk _ R1 := by
    refine Setting.Fun.ext fun p => ?_
    obtain ⟨a, b, rfl⟩ := exists_append p
    change R2.value hc (ModelValueGroup M) (Fin.append a b) =
      R1.value hc (ModelValueGroup M) (Fin.append a b)
    have hpush : Agr hc (R2.value hc (ModelValueGroup M) (Fin.append a b))
        (R1.value hc (ModelValueGroup M) (Fin.append (a + embedVec I b) b)) := by
      rw [← hτ_pt a b]
      exact Bounded.Rep.value_push hc (ModelValueGroup M) τ R1 (Fin.append a b)
    have hv1 : R1.value hc (ModelValueGroup M) (Fin.append a b) =
        Bounded.baseChangeKRC hc (ModelValueGroup M) (adjoinPt_append_left (S := (Sf.C.base : Set M)) a b)
          (Bounded.Rep.value (S := (Sf.C.base : Set M)) hc (ModelValueGroup M) R a) *
        Bounded.baseChangeKRC hc (ModelValueGroup M) (adjoinPt_append_right (S := (Sf.C.base : Set M)) a b)
          (Bounded.Rep.value (S := (Sf.C.base : Set M)) hc (ModelValueGroup M) Rdisc b) :=
      prodRep_value Sf R Rdisc a b
    have hv2 : R1.value hc (ModelValueGroup M) (Fin.append (a + embedVec I b) b) =
        Bounded.baseChangeKRC hc (ModelValueGroup M) (adjoinPt_append_left (S := (Sf.C.base : Set M)) (a + embedVec I b) b)
          (Bounded.Rep.value (S := (Sf.C.base : Set M)) hc (ModelValueGroup M) R (a + embedVec I b)) *
        Bounded.baseChangeKRC hc (ModelValueGroup M) (adjoinPt_append_right (S := (Sf.C.base : Set M)) (a + embedVec I b) b)
          (Bounded.Rep.value (S := (Sf.C.base : Set M)) hc (ModelValueGroup M) Rdisc b) :=
      prodRep_value Sf R Rdisc (a + embedVec I b) b
    by_cases hb : ∀ l, (ptVal ϖ hU ^ m).val < vfValue (b l)
    · have hdisc : Bounded.Rep.value (S := (Sf.C.base : Set M)) hc (ModelValueGroup M) Rdisc b = 1 := by
        rw [polyDiscRep_value, ite_eq_left_iff.mpr fun h => (h hb).elim]
      rw [hdisc, map_one, mul_one] at hv1 hv2
      have hagr_ab : Agr hc
          (Bounded.Rep.value (S := (Sf.C.base : Set M)) hc (ModelValueGroup M) R a)
          (Bounded.Rep.value (S := (Sf.C.base : Set M)) hc (ModelValueGroup M) R (a + embedVec I b)) :=
        hinv a b hb
      set Y := Bounded.adjoinPt (Sf.C.base : Set M) (Fin.append a b)
      have hB : (Sf.C.base : Set M) ⊆ cl Y := fun c hc' => subset_cl Y (Or.inl hc')
      have hab_cl : ∀ j, (Fin.append a b j).val ∈ cl Y := fun j =>
        subset_cl Y (coord_mem_adjoinPt _ j)
      have ha_cl : ∀ j, (a j).val ∈ cl Y := fun j => by
        simpa only [Fin.append_left] using hab_cl (Fin.castAdd r j)
      have hb_cl : ∀ l, (b l).val ∈ cl Y := fun l => by
        simpa only [Fin.append_right] using hab_cl (Fin.natAdd k l)
      have hemb_cl : ∀ j, (embedVec I b j).val ∈ cl Y := fun j =>
        vf_sum_mem_closure Finset.univ (fun l => if I l = j then b l else 0)
          (hB Sf.zero_mem_base) (fun l _ => by
            split_ifs
            · exact hb_cl l
            · exact hB Sf.zero_mem_base)
      have hap_cl : ∀ j, ((a + embedVec I b) j).val ∈ cl Y := fun j =>
        vf_add_mem_closure (ha_cl j) (hemb_cl j)
      have hS1 : Bounded.adjoinPt (Sf.C.base : Set M) (Fin.append a b) ⊆ cl Y := subset_cl Y
      have hS2 : Bounded.adjoinPt (Sf.C.base : Set M) (Fin.append (a + embedVec I b) b) ⊆ cl Y :=
        adjoinPt_sub_cl hB _ (append_closure hap_cl hb_cl)
      have hSa : Bounded.adjoinPt (Sf.C.base : Set M) a ⊆ cl Y := adjoinPt_sub_cl hB _ ha_cl
      have hSap : Bounded.adjoinPt (Sf.C.base : Set M) (a + embedVec I b) ⊆ cl Y :=
        adjoinPt_sub_cl hB _ hap_cl
      refine Agr.eq (agr_via Y hS1 hS1 (fun c hc' => Or.inl hc') ?_)
      rw [hpush.bc_eq hS1 hS2, hv1, hv2, baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC]
      exact (hagr_ab.bc_eq hSa hSap).symm
    · have hdisc : Rdisc.value hc (ModelValueGroup M) b = 0 := by
        rw [polyDiscRep_value, ite_eq_right_iff.mpr fun h => (hb h).elim]
      rw [hdisc, map_zero, mul_zero] at hv1 hv2
      rw [hv2] at hpush
      rw [hv1]
      exact Agr.eq_of_def hpush Agr.zero (by
        rw [← hτ_pt a b]
        exact τ.definable (Fin.append a b))
  obtain ⟨N₁, hN₁⟩ := repLocal_eq_of_mk_eq hc ϖ hU S hS R2 R1 hR12
  obtain ⟨N₂, hN₂⟩ := repLocal_affine' hc ϖ hU S hS Mat hMat hdet w hw ML hML (fun _ => 0) hwL R1
  obtain ⟨N₃, hN₃⟩ := repLocal_prodRep hc ϖ hU S hS R Rdisc
  obtain ⟨N₄, hN₄⟩ := repLocal_polyDiscRep hc ϖ hU S hS r m
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun L hL a b hb => ?_⟩
  have hL₁ : N₁ < L.p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hL
  have hL₂ : N₂ < L.p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hL
  have hL₃ : N₃ < L.p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hL
  have hL₄ : N₄ < L.p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hL
  have haff := hN₂ L hL₂ (Fin.append (a + embedVec I b) b)
  simp only [add_zero, ML, shearEmbedMatrix_mulVec, add_sub_cancel_right] at haff
  have heq := haff.symm.trans (hN₁ L hL₁ (Fin.append a b))
  rw [hN₃ L hL₃ (a + embedVec I b) b, hN₃ L hL₃ a b, hN₄ L hL₄ b,
    ite_eq_left_iff.mpr fun h => (h hb).elim, mul_one, mul_one] at heq
  exact heq

include hU hS in
/-- Every `R : Bounded.Rep S.base k` vanishes outside a ball `𝔬(0, mα v(ϖ))(L)^k` and is constant
on cosets of `𝔬(0, mβ v(ϖ))(L)^k` for `p_L` large. -/
theorem repLocal_vanish_const {k : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) k) :
    ∃ mα mβ : ℤ, ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      (∀ a : Fin k → L.carrier, (∃ i, ¬ (((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (a i))) →
        repLocal hc ϖ hU S hS R L a = 0) ∧
      (∀ a b : Fin k → L.carrier, (∀ i, ((mβ * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)) →
        repLocal hc ϖ hU S hS R L (a + b) = repLocal hc ϖ hU S hS R L a) := by
  let Sf := fourierSetting hc S
  let f : Sf.Fun k := Quotient.mk _ R
  obtain ⟨e, he0, heS, he⟩ := FourierSection4.Bdd.exists_support_radius f
  obtain ⟨mα, hmα⟩ := exists_zpow_le_of_gammaNamed hc ϖ hU S hS (Sf.finiteValue_named_of_mem e he0 heS)
  obtain ⟨δ, hδnamed, -, hδconst⟩ := FourierSection3.Bdd.exists_definable_radius f
  obtain ⟨mβ, hmβ⟩ := exists_le_zpow_of_gammaNamed hc ϖ hU S hS hδnamed
  have hvanish : ∀ a : Fin k → VF M, Holds ϖ (openPolyFormula k mα).not (vfAssign a) →
      R.value hc (ModelValueGroup M) a = 0 := by
    intro a ha
    have hnot : ¬ ∀ i, (ptVal ϖ hU ^ mα).val < vfValue (a i) := by
      rw [← holds_openPolyFormula_model ϖ hU mα a]
      exact (Formula.realize_not (M := PaperI.Section2.Pointed M ϖ)).mp ha
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    have hle : vfValue (a j) ≤ (finiteValue e he0).val := hj.trans hmα
    have hv : Valued.v e ≤ Valued.v (a j) := (vle_iff (a j) e).mp (by rwa [← finiteValue_val e he0])
    exact he a ⟨j, hv⟩
  obtain ⟨N₁, hN₁⟩ := repLocal_eq_zero_of_value_eq_zero hc ϖ hU S hS
    (openPolyFormula k mα).not (openPolyFormula_isQF k mα).not R hvanish
  have hconst_M : ∀ (a b : Fin k → VF M), (∀ i, (ptVal ϖ hU ^ mβ).val < vfValue (b i)) →
      Agr hc (R.value hc (ModelValueGroup M) a)
        (R.value hc (ModelValueGroup M) (a + embedVec id b)) := by
    intro a b hb
    have hemb : embedVec id b = b := funext fun i => embedVec_apply_eq Function.injective_id b i
    rw [hemb]
    refine hδconst a (a + b) (fun i => ?_)
    have hsub : a i - (a + b) i = -b i := by simp [Pi.add_apply]
    rw [hsub]
    have hneg : vfValue (-b i) = vfValue (b i) :=
      (DiamondIntegral.Section7.Lemma720.vfValue_eq_iff modelValued_compatible (-b i) (b i)).mpr
        (Valuation.map_neg _ _)
    rw [hneg]
    exact lt_of_le_of_lt hmβ (hb i)
  obtain ⟨N₂, hN₂⟩ := repLocal_translate_inv hc ϖ hU S hS id R mβ hconst_M
  refine ⟨mα, mβ, max N₁ N₂, fun L hL => ⟨fun a ha => ?_, fun a b hb => ?_⟩⟩
  · apply hN₁ L (lt_of_le_of_lt (le_max_left _ _) hL) a
    change ¬ L.HoldsAt (openPolyFormula k mα) a Fin.elim0
    rw [holdsAt_openPolyFormula_local L mα a]
    push Not
    simpa only [not_lt] using ha
  · have hemb : embedVec id b = b := funext fun i => embedVec_apply_eq Function.injective_id b i
    simpa only [hemb] using hN₂ L (lt_of_le_of_lt (le_max_right _ _) hL) a b hb

include hU hS in
/-- For `F : IRep Sf n` with representative `R`, there exist `mα, mβ : ℤ` such that:
* in `M`, `XSupp (ptVF ^ mα) F.1` and `XConst (ptVF ^ mβ) F.1`;
* in `L` (for `p_L > N`), `repLocal R L (d, a)` vanishes outside `mα * eL L` in `a` and is
  invariant under `a ↦ a + b` for `b` in `mβ * eL L`, and invariant under `d ↦ d + e` for `e ∈ 𝔪_L`. -/
theorem repLocal_irep_radii {n : ℕ} (F : IRep (fourierSetting hc S) n)
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (hR : Quotient.mk _ R = F.1) :
    ∃ mα mβ : ℤ,
      FourierSection4.Bdd.XSupp (ptVF ϖ hU ^ mα) F.1 ∧
      FourierSection4.Bdd.XConst (ptVF ϖ hU ^ mβ) F.1 ∧
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
        (∀ (d : L.carrier) (a : Fin n → L.carrier),
          (∃ i, ¬ (((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (a i))) →
            repLocal hc ϖ hU S hS R L (Fin.append ![d] a) = 0) ∧
        (∀ (d : L.carrier) (a b : Fin n → L.carrier),
          (∀ i, ((mβ * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)) →
            repLocal hc ϖ hU S hS R L (Fin.append ![d] (a + b)) =
              repLocal hc ϖ hU S hS R L (Fin.append ![d] a)) ∧
        (∀ (d e : L.carrier) (a : Fin n → L.carrier), e ∈ maxIdeal L.carrier →
          repLocal hc ϖ hU S hS R L (Fin.append ![d + e] a) =
            repLocal hc ϖ hU S hS R L (Fin.append ![d] a)) := by
  let Sf := fourierSetting hc S
  obtain ⟨e₁, he₁0, he₁S, hsupp₁⟩ := FourierSection4.Bdd.exists_xsupp F.1
  obtain ⟨mα, hmα⟩ := exists_zpow_le_of_gammaNamed hc ϖ hU S hS (Sf.finiteValue_named_of_mem e₁ he₁0 he₁S)
  obtain ⟨r, hr0, hrS, hconst₁⟩ := FourierSection4.Bdd.exists_xconst F.1
  obtain ⟨mβ, hmβ⟩ := exists_le_zpow_of_gammaNamed hc ϖ hU S hS (Sf.finiteValue_named_of_mem r hr0 hrS)
  have hXSupp : FourierSection4.Bdd.XSupp (ptVF ϖ hU ^ mα) F.1 := by
    intro d x hx
    apply hsupp₁ d x
    intro h
    apply hx
    intro i
    have hv : Valued.v e₁ ≤ Valued.v (ptVF ϖ hU ^ mα) :=
      (vle_iff (ptVF ϖ hU ^ mα) e₁).mp (by
        rw [← finiteValue_val (ptVF ϖ hU ^ mα) (zpow_ne_zero mα (ptVF_ne_zero ϖ hU)),
          ← finiteValue_val e₁ he₁0, ptVF_zpow_finiteValue ϖ hU mα]
        exact hmα)
    exact lt_of_lt_of_le (h i) hv
  have hXConst : FourierSection4.Bdd.XConst (ptVF ϖ hU ^ mβ) F.1 := by
    intro d x x' hxx
    apply hconst₁ d x x'
    intro i
    have hv : Valued.v (ptVF ϖ hU ^ mβ) ≤ Valued.v r :=
      (vle_iff r (ptVF ϖ hU ^ mβ)).mp (by
        rw [← finiteValue_val (ptVF ϖ hU ^ mβ) (zpow_ne_zero mβ (ptVF_ne_zero ϖ hU)),
          ← finiteValue_val r hr0, ptVF_zpow_finiteValue ϖ hU mβ]
        exact hmβ)
    exact lt_of_lt_of_le (hxx i) hv
  -- Vanishing in `x` outside `mα`
  let φsupp : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0) :=
    ((openPolyFormula n mα).relabel (Sum.elim (fun i => Sum.inl (Fin.natAdd 1 i)) Fin.elim0)).not
  have hφsupp : φsupp.IsQF := (BoundedFormula.IsQF.relabel (openPolyFormula_isQF n mα) _).not
  have hvan : ∀ p : Fin (1 + n) → VF M, Holds ϖ φsupp (vfAssign p) →
      R.value hc (ModelValueGroup M) p = 0 := by
    intro p hp
    obtain ⟨d, x, rfl⟩ := exists_append p
    have hnot : ¬ ∀ i, Valued.v (x i) < Valued.v (ptVF ϖ hU ^ mα) := by
      rw [← holds_openPolyFormula_model_v ϖ hU mα x]
      have hrel := (Formula.realize_not (M := PaperI.Section2.Pointed M ϖ)).mp hp
      rw [Formula.realize_relabel] at hrel
      have hcomp : vfAssign (Fin.append d x) ∘
          Sum.elim (fun i : Fin n => (Sum.inl (Fin.natAdd 1 i) : Fin (1 + n) ⊕ Fin 0)) Fin.elim0 =
          vfAssign x := by
        funext i
        rcases i with i | i
        · simp [vfAssign, Fin.append_right]
        · exact i.elim0
      rwa [hcomp] at hrel
    have hval : Setting.Fun.value Sf F.1 (Fin.append d x) = 0 := hXSupp d x hnot
    rwa [← hR] at hval
  obtain ⟨N₁, hN₁⟩ := repLocal_eq_zero_of_value_eq_zero hc ϖ hU S hS φsupp hφsupp R hvan
  -- Constancy in `x` on `mβ`
  have hconst_x : ∀ (p : Fin (1 + n) → VF M) (b : Fin n → VF M),
      (∀ i, (ptVal ϖ hU ^ mβ).val < vfValue (b i)) →
        Agr hc (R.value hc (ModelValueGroup M) p)
          (R.value hc (ModelValueGroup M) (p + embedVec (Fin.natAdd 1) b)) := by
    intro p b hb
    obtain ⟨d, x, rfl⟩ := exists_append p
    have hadd : Fin.append d x + embedVec (Fin.natAdd 1) b = Fin.append d (x + b) := by
      funext u
      refine Fin.addCases (fun i => ?_) (fun i => ?_) u
      · rw [Pi.add_apply, Fin.append_left, Fin.append_left, embedVec_apply_not_mem b (fun l h => by
          have := congrArg Fin.val h; simp at this), add_zero]
      · rw [Pi.add_apply, Fin.append_right, Fin.append_right, Pi.add_apply,
          embedVec_apply_eq (Fin.natAdd_injective n 1) b i]
    rw [hadd]
    have hval : Agr hc (Setting.Fun.value Sf F.1 (Fin.append d x))
        (Setting.Fun.value Sf F.1 (Fin.append d (x + b))) := by
      apply hXConst d x (x + b)
      intro i
      have hsub : x i - (x + b) i = -b i := by simp [Pi.add_apply]
      rw [hsub, Valuation.map_neg]
      exact (vlt_iff (ptVF ϖ hU ^ mβ) (b i)).mp (by
        rw [← finiteValue_val (ptVF ϖ hU ^ mβ) (zpow_ne_zero mβ (ptVF_ne_zero ϖ hU)),
          ptVF_zpow_finiteValue ϖ hU mβ]
        exact hb i)
    rwa [← hR] at hval
  obtain ⟨N₂, hN₂⟩ := repLocal_translate_inv hc ϖ hU S hS (Fin.natAdd 1) R mβ hconst_x
  -- Invariance in `d` under `𝔪_L`
  have hconst_d : ∀ (p : Fin (1 + n) → VF M) (e : Fin 1 → VF M),
      (∀ i, (ptVal ϖ hU ^ (0 : ℤ)).val < vfValue (e i)) →
        Agr hc (R.value hc (ModelValueGroup M) p)
          (R.value hc (ModelValueGroup M) (p + embedVec (Fin.castAdd n) e)) := by
    intro p e he
    obtain ⟨d, x, rfl⟩ := exists_append p
    have hadd : Fin.append d x + embedVec (Fin.castAdd n) e = Fin.append (d + e) x := by
      funext u
      refine Fin.addCases (fun i => ?_) (fun i => ?_) u
      · rw [Pi.add_apply, Fin.append_left, Fin.append_left, Pi.add_apply,
          embedVec_apply_eq (Fin.castAdd_injective 1 n) e i]
      · rw [Pi.add_apply, Fin.append_right, Fin.append_right, embedVec_apply_not_mem e (fun l h => by
          have := congrArg Fin.val h; simp at this; omega), add_zero]
    rw [hadd]
    have hval : Agr hc (Setting.Fun.value Sf F.1 (Fin.append d x))
        (Setting.Fun.value Sf F.1 (Fin.append (d + e) x)) := by
      apply F.2 d (d + e) x
      show d 0 - (d + e) 0 ∈ mmSet
      have hsub : d 0 - (d + e) 0 = -e 0 := by simp [Pi.add_apply]
      rw [hsub]
      apply neg_mem_mmSet
      have h0 := he 0
      rwa [zpow_zero] at h0
    rwa [← hR] at hval
  obtain ⟨N₃, hN₃⟩ := repLocal_translate_inv hc ϖ hU S hS (Fin.castAdd n) R 0 hconst_d
  refine ⟨mα, mβ, hXSupp, hXConst, max (max N₁ N₂) N₃, fun L hL => ⟨?_, ?_, ?_⟩⟩
  · intro d a ha
    apply hN₁ L (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hL) (Fin.append ![d] a)
    change ¬ Holds L.pt ((openPolyFormula n mα).relabel _) (L.assign (Fin.append ![d] a) Fin.elim0)
    rw [Holds, Formula.realize_relabel]
    have hcomp : L.assign (Fin.append ![d] a) Fin.elim0 ∘
        Sum.elim (fun i : Fin n => (Sum.inl (Fin.natAdd 1 i) : Fin (1 + n) ⊕ Fin 0)) Fin.elim0 =
        L.assign a Fin.elim0 := by
      funext i
      rcases i with i | i
      · simp [PointedLocalField.assign, mixedAssign, Fin.append_right]
      · exact i.elim0
    rw [hcomp]
    change ¬ L.HoldsAt (openPolyFormula n mα) a Fin.elim0
    rw [holdsAt_openPolyFormula_local L mα a]
    push Not
    simpa only [not_lt] using ha
  · intro d a b hb
    have hadd : Fin.append ![d] a + embedVec (Fin.natAdd 1) b = Fin.append ![d] (a + b) := by
      funext u
      refine Fin.addCases (fun i => ?_) (fun i => ?_) u
      · rw [Pi.add_apply, Fin.append_left, Fin.append_left, embedVec_apply_not_mem b (fun l h => by
          have := congrArg Fin.val h; simp at this), add_zero]
      · rw [Pi.add_apply, Fin.append_right, Fin.append_right, Pi.add_apply,
          embedVec_apply_eq (Fin.natAdd_injective n 1) b i]
    rw [← hadd]
    exact hN₂ L (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hL) (Fin.append ![d] a) b hb
  · intro d e a he
    have hadd : Fin.append ![d] a + embedVec (Fin.castAdd n) ![e] = Fin.append ![d + e] a := by
      funext u
      refine Fin.addCases (fun i => ?_) (fun i => ?_) u
      · rw [Subsingleton.elim i 0, Pi.add_apply, Fin.append_left, Fin.append_left,
          embedVec_apply_eq (Fin.castAdd_injective 1 n) ![e] 0]
        simp
      · rw [Pi.add_apply, Fin.append_right, Fin.append_right, embedVec_apply_not_mem ![e] (fun l h => by
          have := congrArg Fin.val h; simp at this; omega), add_zero]
    rw [← hadd]
    refine hN₃ L (lt_of_le_of_lt (le_max_right _ _) hL) (Fin.append ![d] a) ![e] (fun i => ?_)
    rw [Subsingleton.elim i 0, Matrix.cons_val_zero, zero_mul,
      SpecializingHK.PaperII.Section5.lt_ord_iff_add_one_le_ord, zero_add]
    change e ∈ fracIdeal L.carrier 1
    rw [SpecializingHK.PaperII.Section5.fracIdeal_one]
    exact he

end Pointed

end SpecializingHK.PaperIII.Section3.SchwartzAux
