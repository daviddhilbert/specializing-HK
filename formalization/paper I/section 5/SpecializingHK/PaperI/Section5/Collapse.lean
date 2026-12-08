import SpecializingHK.PaperI.Section5.Objects
import SpecializingHK.PaperI.Section5.BoundedRing

/-!
# Paper I, Remark 5.2: collapse after groupification of all objects

Over any base `𝕊`, use the objects `𝐌 = (𝔪, 0)`, `𝐎 = (𝒪, 0)`,
`𝐎^× = (𝒪 \ 𝔪, 0)`, and `𝐓 = (𝔪 \ 0, -vv)` from `Objects.lean`.

  `[𝐓][𝐌] = [𝐎][𝐌] + [𝐓][𝐌]`  in `K₊ μVF[2]`  (`collapse`),

The class of `𝐎 × 𝐌` vanishes in the groupification of `K₊ μVF[2]`
(`collapse_groupification`) and of `K₊ μVF[*]` (`collapse_ring`).
Its local volume is `q_L` for every `L ∈ 𝔏` (`codeOM_volL`). Over any base `𝕊`, this obstructs
additive maps agreeing with the volume germs on eventually finite-volume coded generators
(`no_vol_hom_general`, `no_vol_hom_ring_general`), and in particular over `𝕊_ϖ`
(`no_vol_hom`, `no_vol_hom_ring`).
The local volume identity in the positive semiring reads `∞ = q_L + ∞`.

The `RV` side of the remark (the retractions of Forey–Yin, Proposition 4.7) is
`input_unbounded_retraction` in `Diamond.lean`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section9
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue)

namespace SpecializingHK.PaperI.Section5

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (S : PaperBase M)

/-- The presentation of `K₊ μVF[k]_𝕊` (diamond-integral). -/
abbrev vfPresentation (k : ℕ) :=
  gammaGroundMeasuredVFPresentation (hc := hc) (ground := S.toGammaGroundContext.base)
    S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
    S.toGammaGroundContext.small_real hv k

private abbrev Plane (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] :=
  rawMixedSpace (M := M) 2 0

private abbrev PlaneSet := GammaGroundDefSet hc S.toGammaGroundContext.base (Plane M)

private def formulaSet {Q : Space LRV M} (A : Set Q.Carrier) (φ : LRV.Formula Q.Index)
    (h : ∀ z : Q.domain, φ.Realize z.val ↔ Q.decode z ∈ A) :
    GammaGroundDefSet hc S.toGammaGroundContext.base Q where
  carrier := A
  definable := by
    apply GammaGroundDefinable.of_real
    have he : Q.preimage A = Q.domain ∩ {z | φ.Realize z} := by
      ext z
      exact ⟨fun ⟨hz, hm⟩ => ⟨hz, (h ⟨z, hz⟩).mpr hm⟩,
        fun ⟨hz, hm⟩ => ⟨hz, (h ⟨z, hz⟩).mp hm⟩⟩
    have hd : (∅ : Set M).Definable LRV {z | φ.Realize z} :=
      Set.empty_definable_iff.mpr ⟨φ, rfl⟩
    change Set.Definable _ LRV (Q.preimage A)
    rw [he]
    exact (Q.domain_definable.inter hd).mono (Set.empty_subset _)

private def vfCoord (i : Fin 2) : (Plane M).Index := (Sum.inl i : Fin 2 ⊕ Fin 0)

private theorem decode_vfCoord (z : (Plane M).domain) (i : Fin 2) :
    (((Plane M).decode z).1 i).val = z.val (vfCoord i) :=
  congrFun (mixedValues_decode z) (Sum.inl i)

private def rvOf {α : Type} (t : LRV.Term α) : LRV.Term α := Term.func Fn.rvMap ![t]

private def leRV {α : Type} (s t : LRV.Term α) : LRV.Formula α :=
  Relations.formula₂ Rel.rvLe s t

omit [M ⊨ Axioms.ACVF] in
private theorem realize_leRV {α : Type} (s t : LRV.Term α) (z : α → M) :
    (leRV s t).Realize z ↔ iLe (s.realize z) (t.realize z) :=
  Formula.realize_rel₂ (L := LRV) (R := Rel.rvLe) (t₁ := s) (t₂ := t) (v := z)

omit [M ⊨ Axioms.ACVF] in
private theorem realize_rvOf {α : Type} (t : LRV.Term α) (z : α → M) :
    (rvOf t).realize z = iRv (t.realize z) :=
  Term.realize_functions_apply₁ (L := LRV) (f := Fn.rvMap) (t := t) (v := z)

private theorem compare_vals (a b : VF M) :
    iLe (iRv a.val) (iRv b.val) ↔ vfValue a ≤ vfValue b :=
  (Values.vrv_le_iff (DiamondIntegral.Section2.rv M a) (DiamondIntegral.Section2.rv M b)).symm

private def smaller (i j : Fin 2) : PlaneSet hc S :=
  formulaSet hc S {z | vfValue (z.1 i) < vfValue (z.1 j)}
    (∼(leRV (rvOf (Term.var (vfCoord j))) (rvOf (Term.var (vfCoord i))))) (by
      intro z
      rw [Formula.realize_not, realize_leRV, realize_rvOf, realize_rvOf,
        Term.realize_var, Term.realize_var, ← decode_vfCoord, ← decode_vfCoord,
        compare_vals, not_le]
      rfl)

private def inMaxIdeal (i : Fin 2) : PlaneSet hc S :=
  formulaSet hc S {z | (1 : Γ M).val < vfValue (z.1 i)}
    (∼(leRV (rvOf (Term.var (vfCoord i))) (Term.func Fn.rvOne Fin.elim0))) (by
      intro z
      rw [Formula.realize_not, realize_leRV, realize_rvOf, Term.realize_var,
        ← decode_vfCoord]
      have ho : (Term.func Fn.rvOne Fin.elim0 : LRV.Term (Plane M).Index).realize z.val =
          iRVOne := by
        change Structure.funMap (L := LRV) Fn.rvOne _ =
          Structure.funMap (L := LRV) Fn.rvOne _
        congr
        funext k
        exact k.elim0
      rw [ho, ← RVOperations.one_val, ← RVOperations.rv_one]
      change ¬iLe (iRv (((Plane M).decode z).1 i).val) (iRv (1 : VF M).val) ↔ _
      rw [compare_vals, not_le]
      exact Iff.of_eq (congrArg (fun t => t < vfValue (((Plane M).decode z).1 i))
        Values.vf_value_one))

private def nonzeroCoord (i : Fin 2) : PlaneSet hc S :=
  formulaSet hc S {z | z.1 i ≠ 0}
    (∼(Term.equal (rvOf (Term.var (vfCoord i))) (Term.func Fn.rvZero Fin.elim0))) (by
      intro z
      rw [Formula.realize_not, Formula.realize_equal, realize_rvOf, Term.realize_var,
        ← decode_vfCoord]
      have hz : (Term.func Fn.rvZero Fin.elim0 : LRV.Term (Plane M).Index).realize z.val =
          iRVZero := by
        change Structure.funMap (L := LRV) Fn.rvZero _ =
          Structure.funMap (L := LRV) Fn.rvZero _
        congr
        funext k
        exact k.elim0
      rw [hz]
      exact not_congr (CanonicalRV.encodedRv_zero_iff (((Plane M).decode z).1 i)))

-- Removing the axes leaves every point with algebraically independent VF coordinates.
private def withoutAxes (A : PlaneSet hc S) : PlaneSet hc S :=
  A.inter ((nonzeroCoord hc S 0).inter (nonzeroCoord hc S 1))

include hv in
private theorem withoutAxes_small (A : PlaneSet hc S) :
    DiamondIntegral.Section2.vfDimension (A.sdiff (withoutAxes hc S A)).carrier <
      (2 : WithBot ℕ) := by
  apply gammaGround_small_complement_of_generic A _
    S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
    S.toGammaGroundContext.small_real hv (by decide : 0 < 2)
  intro a
  exact ⟨a.val.property, a.property.ne_zero 0, a.property.ne_zero 1⟩

private def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private theorem other_ne (i : Fin 2) : other i ≠ i := by
  fin_cases i <;> decide

private theorem eq_or_other (i j : Fin 2) : j = i ∨ j = other i := by
  fin_cases i <;> fin_cases j <;> decide

private def shear (i : Fin 2) (x : Fin 2 → VF M) (j : Fin 2) : VF M :=
  if j = i then x j else x i * x j

private def unshear (i : Fin 2) (x : Fin 2 → VF M) (j : Fin 2) : VF M :=
  if j = i then x j else x j / x i

private theorem shear_unshear (i : Fin 2) (x : Fin 2 → VF M) (h : x i ≠ 0) :
    shear i (unshear i x) = x := by
  funext j
  by_cases hj : j = i
  · simp only [shear, unshear, hj, ite_true]
  · simp only [shear, unshear, ite_eq_right hj, ite_true]
    rw [mul_comm, div_mul_cancel₀ _ h]

private theorem unshear_shear (i : Fin 2) (x : Fin 2 → VF M) (h : x i ≠ 0) :
    unshear i (shear i x) = x := by
  funext j
  by_cases hj : j = i
  · simp only [shear, unshear, hj, ite_true]
  · simp only [shear, unshear, ite_eq_right hj, ite_true]
    rw [mul_comm, mul_div_cancel_right₀ _ h]

private def shearPoint (i : Fin 2) (x : (Plane M).Carrier) : (Plane M).Carrier :=
  (shear i x.1, x.2)

private def unshearPoint (i : Fin 2) (x : (Plane M).Carrier) : (Plane M).Carrier :=
  (unshear i x.1, x.2)

private theorem shearGraph (i : Fin 2) :
    GammaGroundDefinable hc S.toGammaGroundContext.base ((Plane M).prod (Plane M))
      {z | shearPoint i z.1 = z.2} := by
  let x (k : Fin 2) : LRV.Term ((Plane M).prod (Plane M)).Index :=
    Term.var (Sum.inl (vfCoord k))
  let y (k : Fin 2) : LRV.Term ((Plane M).prod (Plane M)).Index :=
    Term.var (Sum.inr (vfCoord k))
  let φ := (y i).equal (x i) ⊓ (y (other i)).equal
    (Term.func Fn.vfMul ![x i, x (other i)])
  apply (formulaSet hc S _ φ ?_).definable
  intro z
  let a := (Plane M).decode ⟨z.val ∘ Sum.inl, z.property.1⟩
  let b := (Plane M).decode ⟨z.val ∘ Sum.inr, z.property.2⟩
  have hx (k : Fin 2) : (x k).realize z.val = (a.1 k).val :=
    (decode_vfCoord ⟨z.val ∘ Sum.inl, z.property.1⟩ k).symm
  have hy (k : Fin 2) : (y k).realize z.val = (b.1 k).val :=
    (decode_vfCoord ⟨z.val ∘ Sum.inr, z.property.2⟩ k).symm
  have hm : (Term.func Fn.vfMul ![x i, x (other i)]).realize z.val =
      (a.1 i * a.1 (other i)).val := by
    rw [show (Term.func Fn.vfMul ![x i, x (other i)]).realize z.val =
      iVFMul ((x i).realize z.val) ((x (other i)).realize z.val) from
        Term.realize_functions_apply₂ (L := LRV) (f := Fn.vfMul) (v := z.val), hx, hx]
    rfl
  simp only [φ, Formula.realize_inf, Formula.realize_equal, hy, hx, hm]
  change _ ↔ shearPoint i a = b
  constructor
  · rintro ⟨h₁, h₂⟩
    apply Prod.ext
    · funext j
      rcases eq_or_other i j with rfl | rfl
      · simpa only [shearPoint, shear, ite_true] using (Subtype.ext h₁).symm
      · simpa only [shearPoint, shear, ite_eq_right (other_ne i)] using (Subtype.ext h₂).symm
    · exact Subsingleton.elim _ _
  · intro h
    have h' := congrArg (fun c : (Plane M).Carrier => c.1) h
    exact ⟨(congrArg Subtype.val (congrFun h' i)).symm.trans (by simp [shearPoint, shear]),
      (congrArg Subtype.val (congrFun h' (other i))).symm.trans
        (by simp [shearPoint, shear, other_ne])⟩

private theorem shearDerivative (i : Fin 2) (a : Fin 2 → VF M) :
    HasVFJacobianAt (M := M) (shear i) a (a i) := by
  let P (k : Fin 2) : MvPolynomial (Fin 2) (VF M) :=
    if k = i then MvPolynomial.X k else MvPolynomial.X i * MvPolynomial.X k
  have hP : (fun (x : Fin 2 → VF M) k => MvPolynomial.aeval x (P k)) = shear i := by
    funext x k
    by_cases h : k = i <;> simp only [P, shear, h, ite_true, ite_false, map_mul,
      MvPolynomial.aeval_X]
  have hd := (hasVFDerivativeAt_aeval P a).hasJacobianAt
  rw [hP, LinearMap.toMatrix'_toLin', Matrix.det_fin_two] at hd
  convert hd using 1
  fin_cases i <;>
    simp [P, MvPolynomial.pderiv_X]

private def planeObject (A : PlaneSet hc S)
    (ω : GammaGroundVolumeForm hc S.toGammaGroundContext.base A) : Obj hc S 2 where
  arity := 0
  domain := A
  finite _ := Set.toFinite _
  form := ω

private theorem axisFree_shear (i : Fin 2) (x : (Plane M).Carrier)
    (h : ∀ j, x.1 j ≠ 0) (j : Fin 2) : (shearPoint i x).1 j ≠ 0 := by
  by_cases hji : j = i
  · simpa only [shearPoint, shear, ite_eq_left hji] using h j
  · simpa only [shearPoint, shear, ite_eq_right hji] using mul_ne_zero (h i) (h j)

private theorem axisFree_unshear (i : Fin 2) (x : (Plane M).Carrier)
    (h : ∀ j, x.1 j ≠ 0) (j : Fin 2) : (unshearPoint i x).1 j ≠ 0 := by
  by_cases hji : j = i
  · simpa only [unshearPoint, unshear, ite_eq_left hji] using h j
  · simpa only [unshearPoint, unshear, ite_eq_right hji] using div_ne_zero (h j) (h i)

private theorem nonzeroBoth {x : (Plane M).Carrier} (h₀ : x.1 0 ≠ 0) (h₁ : x.1 1 ≠ 0) :
    ∀ j, x.1 j ≠ 0 := by
  intro j
  fin_cases j
  · exact h₀
  · exact h₁

include hv in
/-- The shear scales one coordinate by the other, with that other coordinate as determinant. -/
private theorem shear_class (i : Fin 2) (A D : PlaneSet hc S)
    (ω : GammaGroundVolumeForm hc S.toGammaGroundContext.base A)
    (σ : GammaGroundVolumeForm hc S.toGammaGroundContext.base D)
    (hm : ∀ x : (Plane M).Carrier, x.1 0 ≠ 0 → x.1 1 ≠ 0 →
      (x ∈ A.carrier ↔ shearPoint i x ∈ D.carrier))
    (hw : ∀ (x : A) (y : D), y.val = shearPoint i x.val → x.val.1 i ≠ 0 →
      (gammaGroundFormValue ω x).val =
        (gammaGroundFormValue σ y).val * vfValue (x.val.1 i)) :
    positiveClass (vfPresentation hc hv S 2) (planeObject hc S A ω) =
      positiveClass (vfPresentation hc hv S 2) (planeObject hc S D σ) := by
  let A' := withoutAxes hc S A
  let D' := withoutAxes hc S D
  have hmap (p : A') : shearPoint i p.val ∈ D'.carrier := by
    obtain ⟨hp, h₀, h₁⟩ := p.property
    have hn := axisFree_shear i p.val (nonzeroBoth h₀ h₁)
    exact ⟨(hm p.val h₀ h₁).mp hp, hn 0, hn 1⟩
  let F : GammaGroundMap A' D' :=
    { toFun := fun p => ⟨shearPoint i p.val, hmap p⟩
      graph_definable := by
        have hd := A'.definable.preimage
          (universalProductFst (Plane M) (Plane M) S.toGammaGroundContext.base.real)
        apply (hd.inter (shearGraph hc S i)).congr
        intro z
        constructor
        · rintro ⟨hz, he⟩
          exact ⟨⟨z.1, hz⟩, rfl, he⟩
        · rintro ⟨p, hp, he⟩
          change z.1 ∈ A'.carrier ∧ shearPoint i z.1 = z.2
          rw [← hp]
          exact ⟨p.property, he⟩ }
  have hbij : Function.Bijective F := by
    constructor
    · intro p q he
      apply Subtype.ext
      have h : shearPoint i p.val = shearPoint i q.val := congrArg Subtype.val he
      have hl (z : A') : unshearPoint i (shearPoint i z.val) = z.val :=
        Prod.ext (unshear_shear i z.val.1 (nonzeroBoth z.property.2.1 z.property.2.2 i)) rfl
      exact (hl p).symm.trans ((congrArg (unshearPoint i) h).trans (hl q))
    · intro q
      let p := unshearPoint i q.val
      have hn := axisFree_unshear i q.val (nonzeroBoth q.property.2.1 q.property.2.2)
      have he : shearPoint i p = q.val :=
        Prod.ext (shear_unshear i q.val.1 (nonzeroBoth q.property.2.1 q.property.2.2 i)) rfl
      have hp : p ∈ A'.carrier :=
        ⟨(hm p (hn 0) (hn 1)).mpr (he.symm ▸ q.property.1), hn 0, hn 1⟩
      exact ⟨⟨p, hp⟩, Subtype.ext he⟩
  let E : GammaGroundEssentialVFMap A D :=
    ⟨A', D', fun _ h => h.1, fun _ h => h.1,
      withoutAxes_small hc hv S A, withoutAxes_small hc hv S D, F, hbij⟩
  have hκ := S.toGammaGroundContext.uncountable.le
  have hs := S.toGammaGroundContext.saturated
  have hS := S.toGammaGroundContext.small_real
  have hE : E.PreservesGeneric Values.vfValueHom (fun p => (gammaGroundFormValue ω p).val)
      (fun q => (gammaGroundFormValue σ q).val) := by
    intro p hp
    obtain ⟨_, _, ⟨ρ, hρ⟩, _⟩ :=
      gammaGround_differentiable_of_independent hκ hs hS hv F p hp
    have hchart : IsVFChartAt F p (shear i) := by
      refine ⟨ρ, fun x hx => ?_⟩
      obtain ⟨hxA, _⟩ := hρ x hx
      exact ⟨hxA, rfl⟩
    exact ⟨p.val.1 i, ⟨_, hchart, shearDerivative i p.val.1⟩,
      hw _ _ rfl (hp.ne_zero i)⟩
  obtain ⟨J, hJ, _⟩ := E.exists_pointwise_preserving hκ hs hS hv (by decide) ω σ hE
  exact positiveClass_iso (vfPresentation hc hv S 2)
    ⟨gammaGroundMeasuredOfRepresentative hκ hs hS hv (by decide : 0 < 2) ⟨J, hJ⟩⟩

private theorem shear_value (a b : VF M) (ha : a ≠ 0) (hb : b ≠ 0) :
    (vfValue a < vfValue (a * b) ↔ (1 : Γ M).val < vfValue b) ∧
    (vfValue (a * b) = vfValue a ↔ vfValue b = (1 : Γ M).val) := by
  let A := DiamondIntegral.Section2.finiteValue a ha
  let B := DiamondIntegral.Section2.finiteValue b hb
  rw [show vfValue (a*b) = (A * B).val from Values.vf_value_mul a b]
  constructor
  · change A < A * B ↔ 1 < B
    calc
      A < A * B ↔ A * 1 < A * B := by rw [mul_one]
      _ ↔ 1 < B := mul_lt_mul_iff_left A
  · change (A * B).val = A.val ↔ B.val = (1 : Γ M).val
    constructor
    · intro h
      have he : A * B = A := Subtype.ext h
      have hb' : B = (1 : Γ M) := mul_left_cancel (he.trans (mul_one A).symm)
      exact congrArg Subtype.val hb'
    · intro h
      have hb' : B = (1 : Γ M) := Subtype.ext h
      exact congrArg Subtype.val ((congrArg (A * ·) hb').trans (mul_one A))

private theorem inv_form_cancel (γ : Γ M) (a : VF M)
    (h : γ⁻¹.val = vfValue a) : γ.val * vfValue a = (1 : Γ M).val := by
  rw [← h, ← Values.gamma_val_mul, mul_inv_cancel]

private theorem shear_form (γ δ : Γ M) (a b : VF M) (ha : a ≠ 0)
    (hγ : γ⁻¹.val = vfValue b) (hδ : δ⁻¹.val = vfValue (a * b)) :
    γ.val = δ.val * vfValue a := by
  let A := DiamondIntegral.Section2.finiteValue a ha
  have h : δ⁻¹ = A * γ⁻¹ := Subtype.ext
    (hδ.trans ((Values.vf_value_mul a b).trans (congrArg (A.val * ·) hγ.symm)))
  have he : γ = δ * A := by
    apply inv_injective
    rw [mul_inv_rev, h, ← mul_assoc, inv_mul_cancel, one_mul]
  exact (congrArg Subtype.val he).trans (Values.gamma_val_mul δ A)

private def planeDomain (A : Obj hc S 2) (ha : A.arity = 0) : PlaneSet hc S := by
  cases A with
  | mk n D hD ω =>
    dsimp only at ha
    subst n
    exact D

private theorem mem_planeDomain (A : Obj hc S 2) (ha : A.arity = 0) (p : (Plane M).Carrier) :
    p ∈ (planeDomain hc S A ha).carrier ↔
      (p.1, fun j => p.2 (Fin.cast ha j)) ∈ A.domain.carrier := by
  cases A with
  | mk n D hD ω =>
    dsimp only at ha
    subst n
    rfl

private def planeForm (A : Obj hc S 2) (ha : A.arity = 0) :
    GammaGroundVolumeForm hc S.toGammaGroundContext.base (planeDomain hc S A ha) := by
  cases A with
  | mk n D hD ω =>
    dsimp only at ha
    subst n
    exact ω

private theorem planeForm_value (A : Obj hc S 2) (ha : A.arity = 0)
    (p : planeDomain hc S A ha) :
    gammaGroundFormValue (planeForm hc S A ha) p =
      gammaGroundFormValue A.form ⟨(p.val.1, fun j => p.val.2 (Fin.cast ha j)),
        (mem_planeDomain hc S A ha p.val).mp p.property⟩ := by
  cases A with
  | mk n D hD ω =>
    dsimp only at ha
    subst n
    rfl

private theorem planeObject_eq (A : Obj hc S 2) (ha : A.arity = 0) :
    planeObject hc S (planeDomain hc S A ha) (planeForm hc S A ha) = A := by
  cases A with
  | mk n D hD ω =>
    dsimp only at ha
    subst n
    rfl

private def TM : Obj hc S 2 := (objT hc S).product (objM hc S)

private def OM : Obj hc S 2 := (objO hc S).product (objM hc S)

private theorem TM_arity : (TM hc S).arity = 0 := by
  change (objT hc S).arity + (objM hc S).arity = 0
  rw [objT_arity, objM_arity]

private theorem OM_arity : (OM hc S).arity = 0 := by
  change (objO hc S).arity + (objM hc S).arity = 0
  rw [objO_arity, objM_arity]

private def TMDomain : PlaneSet hc S := planeDomain hc S (TM hc S) (TM_arity hc S)
private def OMDomain : PlaneSet hc S := planeDomain hc S (OM hc S) (OM_arity hc S)

private theorem tm_mem (p : (Plane M).Carrier) :
    p ∈ (TMDomain hc S).carrier ↔
      (p.1 0 ≠ 0 ∧ (1 : Γ M).val < vfValue (p.1 0)) ∧ (1 : Γ M).val < vfValue (p.1 1) :=
  (mem_planeDomain hc S _ (TM_arity hc S) p).trans
    ((mem_gammaGroundMixedProductDomain (objT hc S).domain (objM hc S).domain _).trans
      (and_congr (objT_mem hc S _) (objM_mem hc S _)))

private theorem om_mem (p : (Plane M).Carrier) :
    p ∈ (OMDomain hc S).carrier ↔
      (1 : Γ M).val ≤ vfValue (p.1 0) ∧ (1 : Γ M).val < vfValue (p.1 1) :=
  (mem_planeDomain hc S _ (OM_arity hc S) p).trans
    ((mem_gammaGroundMixedProductDomain (objO hc S).domain (objM hc S).domain _).trans
      (and_congr (objO_mem hc S _) (objM_mem hc S _)))

private def TMForm : GammaGroundVolumeForm hc S.toGammaGroundContext.base (TMDomain hc S) :=
  planeForm hc S (TM hc S) (TM_arity hc S)

private def OMForm : GammaGroundVolumeForm hc S.toGammaGroundContext.base (OMDomain hc S) :=
  planeForm hc S (OM hc S) (OM_arity hc S)

private theorem tm_form (p : TMDomain hc S) :
    (gammaGroundFormValue (TMForm hc S) p)⁻¹.val = vfValue (p.val.1 0) := by
  rw [TMForm, planeForm_value]
  change (gammaGroundFormValue ((objT hc S).product (objM hc S)).form _)⁻¹.val = _
  rw [GammaGroundMeasuredVFData.product_form, objM_form, mul_one]
  let u : (TM hc S).domain :=
    ⟨(p.val.1, fun j => p.val.2 (Fin.cast (TM_arity hc S) j)),
      (mem_planeDomain hc S _ (TM_arity hc S) p.val).mp p.property⟩
  refine (objT_form hc S (gammaGroundMeasuredVFProductLeft (objT hc S) (objM hc S) u)).trans ?_
  change vfValue ((gammaGroundMixedUnpack (objT hc S).domain (objM hc S).domain u).val.1.1 0)
    = vfValue (p.val.1 0)
  rw [gammaMixedUnpack_value]
  rfl

private theorem om_form (p : OMDomain hc S) : gammaGroundFormValue (OMForm hc S) p = 1 := by
  rw [OMForm, planeForm_value]
  change gammaGroundFormValue ((objO hc S).product (objM hc S)).form _ = _
  rw [GammaGroundMeasuredVFData.product_form, objO_form, objM_form, one_mul]

private def cut (A : PlaneSet hc S) (D : PlaneSet hc S) : PlaneSet hc S := A.inter D

private def cutForm {A D : PlaneSet hc S}
    (ω : GammaGroundVolumeForm hc S.toGammaGroundContext.base A)
    (h : D.carrier ⊆ A.carrier) : GammaGroundVolumeForm hc S.toGammaGroundContext.base D :=
  ω.comp (GammaGroundMap.inclusion h)

include hv in
private theorem plane_scissor (A D : PlaneSet hc S)
    (ω : GammaGroundVolumeForm hc S.toGammaGroundContext.base A) :
    positiveClass (vfPresentation hc hv S 2)
        (planeObject hc S (cut hc S A D) (cutForm hc S ω (fun _ h => h.1))) +
      positiveClass (vfPresentation hc hv S 2)
        (planeObject hc S (A.sdiff D) (cutForm hc S ω (fun _ h => h.1))) =
      positiveClass (vfPresentation hc hv S 2) (planeObject hc S A ω) := by
  let U := planeObject hc S A ω
  have h := gammaGroundMeasuredVFClass_scissor S.toGammaGroundContext.uncountable.le
    S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv U
    (cut hc S A D) (fun _ h => h.1)
  have he : A.sdiff (cut hc S A D) = A.sdiff D := by
    have hExt (X Y : PlaneSet hc S) (hXY : X.carrier = Y.carrier) : X = Y := by
      cases X
      cases Y
      cases hXY
      rfl
    apply hExt
    ext x
    change (x ∈ A.carrier ∧ ¬(x ∈ A.carrier ∧ x ∈ D.carrier)) ↔
      (x ∈ A.carrier ∧ x ∉ D.carrier)
    exact ⟨fun ⟨hx, hn⟩ => ⟨hx, fun hd => hn ⟨hx, hd⟩⟩,
      fun ⟨hx, hn⟩ => ⟨hx, fun hp => hn hp.2⟩⟩
  have hh : (U.restrict (U.domain.sdiff (cut hc S A D)) (fun _ h => h.1)) =
      planeObject hc S (A.sdiff D) (cutForm hc S ω (fun _ h => h.1)) := by
    let res (X : {D : PlaneSet hc S // D.carrier ⊆ A.carrier}) :=
      U.restrict X.val X.property
    have hsub : (⟨A.sdiff (cut hc S A D), fun _ h => h.1⟩ :
      {X : PlaneSet hc S // X.carrier ⊆ A.carrier}) = ⟨A.sdiff D, fun _ h => h.1⟩ :=
      Subtype.ext he
    exact congrArg res hsub
  rw [hh] at h
  exact h

private theorem shear_zero (p : (Plane M).Carrier) :
    (shearPoint 0 p).1 0 = p.1 0 ∧ (shearPoint 0 p).1 1 = p.1 0 * p.1 1 :=
  ⟨rfl, rfl⟩

private theorem shear_one (p : (Plane M).Carrier) :
    (shearPoint 1 p).1 0 = p.1 1 * p.1 0 ∧ (shearPoint 1 p).1 1 = p.1 1 :=
  ⟨rfl, rfl⟩

/-- **Remark 5.2**. The identity (5.1) holds in `K₊ μVF[2]`. -/
theorem collapse :
    positiveClass (vfPresentation hc hv S 2) ((objT hc S).product (objM hc S)) =
      positiveClass (vfPresentation hc hv S 2) ((objO hc S).product (objM hc S)) +
        positiveClass (vfPresentation hc hv S 2) ((objT hc S).product (objM hc S)) := by
  let A := TMDomain hc S
  let B := OMDomain hc S
  let C := smaller hc S 0 1
  let C' := smaller hc S 1 0
  let V := inMaxIdeal hc S 0
  let A₁ := cut hc S A C
  let R := A.sdiff C
  let A₂ := cut hc S R C'
  let A₃ := R.sdiff C'
  let B₁ := cut hc S B V
  let B₂ := B.sdiff V
  let τ := TMForm hc S
  let ω := OMForm hc S
  let τR := cutForm hc S τ (D := R) (fun _ h => h.1)
  let τ₁ := cutForm hc S τ (D := A₁) (fun _ h => h.1)
  let τ₂ := cutForm hc S τR (D := A₂) (fun _ h => h.1)
  let τ₃ := cutForm hc S τR (D := A₃) (fun _ h => h.1)
  let ω₁ := cutForm hc S ω (D := B₁) (fun _ h => h.1)
  let ω₂ := cutForm hc S ω (D := B₂) (fun _ h => h.1)
  let cls (D : PlaneSet hc S) (f : GammaGroundVolumeForm hc S.toGammaGroundContext.base D) :=
    positiveClass (vfPresentation hc hv S 2) (planeObject hc S D f)
  -- Multiply the second coordinate on the maximal-ideal part of `𝐎 × 𝐌`.
  have h₁ : cls B₁ ω₁ = cls A₁ τ₁ := by
    apply shear_class hc hv S 0
    · intro p hp₀ hp₁
      have hlt := (shear_value (p.1 0) (p.1 1) hp₀ hp₁).1
      change (p ∈ B.carrier ∧ (1 : Γ M).val < vfValue (p.1 0)) ↔
        ((shearPoint 0 p) ∈ A.carrier ∧
          vfValue ((shearPoint 0 p).1 0) < vfValue ((shearPoint 0 p).1 1))
      rw [om_mem, tm_mem, (shear_zero p).1, (shear_zero p).2, hlt]
      constructor
      · rintro ⟨⟨_, h₁⟩, h₀⟩
        exact ⟨⟨⟨hp₀, h₀⟩, h₀.trans (hlt.mpr h₁)⟩, h₁⟩
      · rintro ⟨⟨⟨_, h₀⟩, _⟩, h₁⟩
        exact ⟨⟨h₀.le, h₁⟩, h₀⟩
    · intro p q h _
      change (gammaGroundFormValue ω ⟨p.val, p.property.1⟩).val =
        (gammaGroundFormValue τ₁ q).val * vfValue (p.val.1 0)
      rw [om_form]
      symm
      apply inv_form_cancel
      have ht := tm_form hc S ⟨q.val, q.property.1⟩
      change (gammaGroundFormValue τ₁ q)⁻¹.val = vfValue (q.val.1 0) at ht
      rwa [h, (shear_zero p.val).1] at ht
  -- Multiply the first coordinate for the strict inequality `vv(d) < vv(a)`.
  have h₂ : cls A τ = cls A₂ τ₂ := by
    apply shear_class hc hv S 1
    · intro p hp₀ hp₁
      have hlt := (shear_value (p.1 1) (p.1 0) hp₁ hp₀).1
      change p ∈ A.carrier ↔
        (((shearPoint 1 p) ∈ A.carrier ∧ ¬vfValue ((shearPoint 1 p).1 0) <
          vfValue ((shearPoint 1 p).1 1)) ∧
          vfValue ((shearPoint 1 p).1 1) < vfValue ((shearPoint 1 p).1 0))
      rw [tm_mem, tm_mem, (shear_one p).1, (shear_one p).2]
      constructor
      · rintro ⟨⟨_, h₀⟩, h₁⟩
        have h := hlt.mpr h₀
        exact ⟨⟨⟨⟨mul_ne_zero hp₁ hp₀, h₁.trans h⟩, h₁⟩, h.not_gt⟩, h⟩
      · rintro ⟨⟨⟨_, h₁⟩, _⟩, h⟩
        exact ⟨⟨hp₀, hlt.mp h⟩, h₁⟩
    · intro p q h hn
      apply shear_form _ _ _ (p.val.1 0) hn (tm_form hc S p)
      have ht := tm_form hc S ⟨q.val, q.property.1.1⟩
      change (gammaGroundFormValue τ₂ q)⁻¹.val = vfValue (q.val.1 0) at ht
      rwa [h, (shear_one p.val).1] at ht
  -- The same map sends the unit part of `𝐎 × 𝐌` to the equal-valuation piece.
  have h₃ : cls B₂ ω₂ = cls A₃ τ₃ := by
    apply shear_class hc hv S 1
    · intro p hp₀ hp₁
      have heq := (shear_value (p.1 1) (p.1 0) hp₁ hp₀).2
      change (p ∈ B.carrier ∧ ¬ (1 : Γ M).val < vfValue (p.1 0)) ↔
        (((shearPoint 1 p) ∈ A.carrier ∧ ¬vfValue ((shearPoint 1 p).1 0) <
          vfValue ((shearPoint 1 p).1 1)) ∧
          ¬vfValue ((shearPoint 1 p).1 1) < vfValue ((shearPoint 1 p).1 0))
      rw [om_mem, tm_mem, (shear_one p).1, (shear_one p).2]
      constructor
      · rintro ⟨⟨h₀, h₁⟩, hn⟩
        have h := heq.mpr (le_antisymm (le_of_not_gt hn) h₀)
        rw [h]
        exact ⟨⟨⟨⟨mul_ne_zero hp₁ hp₀, h₁⟩, h₁⟩, lt_irrefl _⟩, lt_irrefl _⟩
      · rintro ⟨⟨⟨_, h₁⟩, h₀⟩, hn⟩
        have h := heq.mp (le_antisymm (le_of_not_gt hn) (le_of_not_gt h₀))
        rw [h]
        exact ⟨⟨le_rfl, h₁⟩, lt_irrefl _⟩
    · intro p q h _
      change (gammaGroundFormValue ω ⟨p.val, p.property.1⟩).val =
        (gammaGroundFormValue τ₃ q).val * vfValue (p.val.1 1)
      rw [om_form]
      symm
      apply inv_form_cancel
      have ht := tm_form hc S ⟨q.val, q.property.1.1⟩
      change (gammaGroundFormValue τ₃ q)⁻¹.val = vfValue (q.val.1 0) at ht
      have he : vfValue (q.val.1 0) = vfValue (q.val.1 1) :=
        le_antisymm (le_of_not_gt q.property.2) (le_of_not_gt q.property.1.2)
      rwa [he, h, (shear_one p.val).2] at ht
  have hA : cls A₁ τ₁ + cls R τR = cls A τ := plane_scissor hc hv S A C τ
  have hR : cls A₂ τ₂ + cls A₃ τ₃ = cls R τR := plane_scissor hc hv S R C' τR
  have hB : cls B₁ ω₁ + cls B₂ ω₂ = cls B ω := plane_scissor hc hv S B V ω
  have h : cls A τ = cls B ω + cls A τ := calc
    cls A τ = cls A₁ τ₁ + (cls A₂ τ₂ + cls A₃ τ₃) :=
      hA.symm.trans (congrArg (cls A₁ τ₁ + ·) hR.symm)
    _ = cls B₁ ω₁ + (cls A τ + cls B₂ ω₂) := by rw [h₁, h₂, h₃]
    _ = cls B ω + cls A τ := by rw [← hB]; ac_rfl
  let cl := positiveClass (vfPresentation hc hv S 2)
  have hTA : cls A τ = cl (TM hc S) :=
    congrArg cl (planeObject_eq hc S (TM hc S) (TM_arity hc S))
  have hOB : cls B ω = cl (OM hc S) :=
    congrArg cl (planeObject_eq hc S (OM hc S) (OM_arity hc S))
  exact hTA.symm.trans (h.trans (congrArg₂ (· + ·) hOB hTA))

/-- The identity (5.1) in the graded semiring `K₊ μVF[*]`. -/
theorem collapse_semiring :
    gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv (objT hc S) *
        gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv (objM hc S) =
      gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv (objO hc S) *
          gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv (objM hc S) +
        gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv (objT hc S) *
          gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv (objM hc S) := by
  have he := congrArg (gammaGroundMeasuredVFKPlusToSemiring S.toGammaGroundContext hc hv)
    (collapse hc hv S)
  change gammaGroundMeasuredVFKPlusToSemiring _ hc hv
    (gammaGroundMeasuredVFClass _ _ _ hv ((objT hc S).product (objM hc S))) =
    gammaGroundMeasuredVFKPlusToSemiring _ hc hv
      (gammaGroundMeasuredVFClass _ _ _ hv ((objO hc S).product (objM hc S)) +
       gammaGroundMeasuredVFClass _ _ _ hv ((objT hc S).product (objM hc S))) at he
  simpa only [map_add, gammaGroundMeasuredVFKPlusToSemiring_class,
    gammaGroundMeasuredVFSemiringClass_product] using he

/-- The class of `𝐎 × 𝐌` vanishes in the groupification of `K₊ μVF[2]`. -/
theorem collapse_groupification :
    groupClass (vfPresentation hc hv S 2) ((objO hc S).product (objM hc S)) = 0 := by
  have he := congrArg (Algebra.GrothendieckAddGroup.of :
    KPlus (vfPresentation hc hv S 2) →+ KGroup (vfPresentation hc hv S 2)) (collapse hc hv S)
  rw [map_add] at he
  exact add_right_cancel (he.symm.trans (zero_add _).symm)

/-- The class of `𝐎 × 𝐌` vanishes in the groupification of `K₊ μVF[*]`. -/
theorem collapse_ring :
    (Algebra.GrothendieckAddGroup.of
        (gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv
          ((objO hc S).product (objM hc S))) :
      GammaGroundMeasuredVFGrothendieckRing S.toGammaGroundContext hc hv) = 0 := by
  have hs := collapse_semiring hc hv S
  simp only [← gammaGroundMeasuredVFSemiringClass_product] at hs
  have he := congrArg (Algebra.GrothendieckAddGroup.of : _ →+
    GammaGroundMeasuredVFGrothendieckRing S.toGammaGroundContext hc hv) hs
  rw [map_add] at he
  exact add_right_cancel (he.symm.trans (zero_add _).symm)

/-- `vol_L(𝐓 × 𝐌) = ∞` for every `L ∈ 𝔏`. -/
theorem codeTM_volL (L : PointedLocalField) :
    (codeT.prod codeM).volL L Fin.elim0 Fin.elim0 = ⊤ := by
  rw [volL_prod codeT codeM codeT_isQF codeM_isQF, codeT_volL, codeM_volL, mul_one]

private theorem codeOM_germ_ne_zero :
    ((fun L : PointedLocalField => ((codeO.prod codeM).volL L Fin.elim0 Fin.elim0).toReal :
      PointedLocalField → ℝ) : Filter.Germ largeP ℝ) ≠ 0 := by
  intro he
  have hh : ∀ᶠ L : PointedLocalField in largeP, (L.q : ℝ) = 0 := by
    filter_upwards [Filter.Germ.coe_eq.mp he] with L hL
    change ((codeO.prod codeM).volL L Fin.elim0 Fin.elim0).toReal = 0 at hL
    simpa only [codeOM_volL, ENNReal.toReal_natCast] using hL
  let : largeP.NeBot := largeP_neBot
  obtain ⟨L, hL⟩ := hh.exists
  exact (Nat.ne_of_gt (Nat.zero_lt_one.trans (one_lt_q L.carrier))) (by exact_mod_cast hL)

/-- **Remark 5.2.** Over any base `𝕊`, no additive map on the groupification of `K₊ μVF[2]`
agrees with the germs of `vol_L` on the eventually finite-volume parameter-free coded generators
(even restricting to codes whose realization does not depend on the constant `ϖ`). Such a map
would send the zero class of `𝐎 × 𝐌` to the nonzero germ of `L ↦ q_L`. -/
theorem no_vol_hom_general :
    ¬ ∃ f : KGroup (vfPresentation hc hv S 2) →+ Filter.Germ largeP ℝ,
      ∀ (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base 2) (c : VFCode 0 0 2),
        c.IsQF → (∀ ϖ : M, c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A) →
        (∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤) →
        f (groupClass (vfPresentation hc hv S 2) A) =
          ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
            PointedLocalField → ℝ) : Filter.Germ largeP ℝ) := by
  rintro ⟨f, hf⟩
  have he := hf ((objO hc S).product (objM hc S)) (codeO.prod codeM)
    (VFCode.prod_isQF codeO_isQF codeM_isQF) (codeOM_realizes hc S)
    (Filter.Eventually.of_forall fun L => by rw [codeOM_volL]; exact ENNReal.natCast_lt_top _)
  rw [collapse_groupification hc hv S, map_zero] at he
  exact codeOM_germ_ne_zero he.symm

/-- **Remark 5.2.** Over any base `𝕊`, no additive map on the Grothendieck ring of all measured
VF objects agrees with the germs of `vol_L` on the eventually finite-volume parameter-free coded
generators (even restricting to codes whose realization does not depend on the constant `ϖ`). -/
theorem no_vol_hom_ring_general :
    ¬ ∃ f : GammaGroundMeasuredVFGrothendieckRing S.toGammaGroundContext hc hv →+
        Filter.Germ largeP ℝ,
      ∀ {k : ℕ} (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k)
        (c : VFCode 0 0 k),
        c.IsQF → (∀ ϖ : M, c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A) →
        (∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤) →
        f (Algebra.GrothendieckAddGroup.of
          (gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv A)) =
          ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
            PointedLocalField → ℝ) : Filter.Germ largeP ℝ) := by
  rintro ⟨f, hf⟩
  have he := hf ((objO hc S).product (objM hc S)) (codeO.prod codeM)
    (VFCode.prod_isQF codeO_isQF codeM_isQF) (codeOM_realizes hc S)
    (Filter.Eventually.of_forall fun L => by rw [codeOM_volL]; exact ENNReal.natCast_lt_top _)
  rw [collapse_ring hc hv S, map_zero] at he
  exact codeOM_germ_ne_zero he.symm

section Pointed

variable (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (hS : S.base = pointedBase hc ϖ)
  (hhens : Section3.IsHenselian S.base)

set_option linter.unusedSectionVars false in
include hU hS hhens in
/-- **Remark 5.2.** Over `𝕊_ϖ`, the `vol_L` do not induce an additive map on the groupification
of `K₊ μVF[2]`. Such a map would send the zero class of `𝐎 × 𝐌` to the
nonzero germ of `L ↦ q_L`. -/
theorem no_vol_hom :
    ¬ ∃ f : KGroup (vfPresentation hc hv S 2) →+ Filter.Germ largeP ℝ,
      ∀ (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base 2) (c : VFCode 0 0 2),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A →
        (∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤) →
        f (groupClass (vfPresentation hc hv S 2) A) =
          ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
            PointedLocalField → ℝ) : Filter.Germ largeP ℝ) :=
  fun ⟨f, hf⟩ =>
    no_vol_hom_general hc hv S ⟨f, fun A c hcq hcA hfin => hf A c hcq (hcA ϖ) hfin⟩

include hU hS hhens in
/-- **Remark 5.2.** Over `𝕊_ϖ`, the local volumes of eventually finite-volume codes
cannot be induced by an additive map on the Grothendieck ring of all measured VF objects. -/
theorem no_vol_hom_ring :
    ¬ ∃ f : GammaGroundMeasuredVFGrothendieckRing S.toGammaGroundContext hc hv →+
        Filter.Germ largeP ℝ,
      ∀ {k : ℕ} (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k)
        (c : VFCode 0 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A →
        (∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤) →
        f (Algebra.GrothendieckAddGroup.of
          (gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv A)) =
          ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
            PointedLocalField → ℝ) : Filter.Germ largeP ℝ) :=
  fun ⟨f, hf⟩ =>
    no_vol_hom_ring_general hc hv S ⟨f, fun A c hcq hcA hfin => hf A c hcq (hcA ϖ) hfin⟩

end Pointed

end SpecializingHK.PaperI.Section5
