import SpecializingHK.PaperIII.Section4.CoefficientLoci
import SpecializingHK.PaperIII.Section4.RealizationAux
import SpecializingHK.PaperIII.Section4.PointsAux1

/-!
# Truncation and cutoff independence for the jet formula
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language AlgebraicGeometry CategoryTheory Topology
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3
open DiamondIntegral.Section2 DiamondIntegral.Section5 DiamondIntegral.Section6
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

section Geometry

variable {k : Type} [Field k] [CharZero k]

/-- A bijection on geometric points given by polynomial coordinates preserves the
constructible class over the point. -/
theorem consClass_eq_of_polynomial_bijection (C D : ConsSet k)
    (p : Fin D.dim → MvPolynomial (Fin C.dim) k)
    (f : {v : Fin C.dim → AlgebraicClosure k // tuplePoint (k := k) v ∈ C.carrier} ≃
      {w : Fin D.dim → AlgebraicClosure k // tuplePoint (k := k) w ∈ D.carrier})
    (hf : ∀ v i, (f v).val i = MvPolynomial.aeval v.val (p i)) :
    K0.consClass C.toPt = (K0.consClass D.toPt : K0Var (ConsSet.pt k)) := by
  let Y : Set (Fin C.dim → AlgebraicClosure k) := {v | tuplePoint (k := k) v ∈ C.carrier}
  let Z : Set (Fin D.dim → AlgebraicClosure k) := {w | tuplePoint (k := k) w ∈ D.carrier}
  let hY : KDef k Y := constructible_kdef C.carrier C.isConstructible
  let hZ : KDef k Z := constructible_kdef D.carrier D.isConstructible
  let q (i : Fin D.dim) : MvPolynomial (Fin (C.dim + D.dim)) k :=
    MvPolynomial.rename (Fin.castAdd D.dim) (p i)
  have heval (w : Fin (C.dim + D.dim) → AlgebraicClosure k) (i : Fin D.dim) :
      MvPolynomial.aeval w (q i) = MvPolynomial.aeval (w ∘ Fin.castAdd D.dim) (p i) := by
    exact MvPolynomial.aeval_rename _ _ _
  have hcoords (i : Fin D.dim) : KDef k {w : Fin (C.dim + D.dim) → AlgebraicClosure k |
      w (Fin.natAdd C.dim i) = MvPolynomial.aeval (w ∘ Fin.castAdd D.dim) (p i)} := by
    simpa only [heval] using KDef.coord_eq_poly (𝕂 := AlgebraicClosure k) (Fin.natAdd C.dim i) (q i)
  have hgraph : KDef k {w : Fin (C.dim + D.dim) → AlgebraicClosure k |
      ∃ v : Y, w = Fin.append v.val (f v).val} := by
    have hd := (hY.preimage_comp (Fin.castAdd D.dim)).inter (KDef.iInter_of_finite hcoords)
    convert hd using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    constructor
    · rintro ⟨v, rfl⟩
      have hleft : Fin.append v.val (f v).val ∘ Fin.castAdd D.dim = v.val := by
        funext i
        exact Fin.append_left v.val (f v).val i
      rw [hleft]
      exact ⟨v.property, fun i => (Fin.append_right v.val (f v).val i).trans (hf v i)⟩
    · rintro ⟨hw, hright⟩
      let v : Y := ⟨w ∘ Fin.castAdd D.dim, hw⟩
      refine ⟨v, ?_⟩
      funext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp [v]
      · simpa only [Fin.append_right, hf, v] using hright b
  have he := defClass_iso (ptDefOverIso hY hZ f hgraph)
  rw [defClass_ptDefOver hY C.carrier C.isConstructible (fun _ => Iff.rfl),
    defClass_ptDefOver hZ D.carrier D.isConstructible (fun _ => Iff.rfl)] at he
  exact he

/-- The constructible cylinder obtained by appending one unrestricted coordinate. -/
def ConsSet.cylinder (C : ConsSet k) : ConsSet k :=
  ⟨C.dim + 1, affProjInit C.dim ⁻¹' C.carrier,
    isConstructible_preimage_specMap _ C.isConstructible⟩

/-- The projection of a constructible cylinder onto its base. -/
def ConsSet.cylinderProj (C : ConsSet k) : ConsSet.Hom C.cylinder C :=
  ⟨affProjInit C.dim, affProjInit_over C.dim, fun _ h => h⟩

/-- The class of a cylinder is the class of its base multiplied by the affine line. -/
theorem consClass_cylinder (C : ConsSet k) :
    (K0.consClass C.cylinder.toPt : K0Var (ConsSet.pt k)) =
      K0.L (ConsSet.pt k) false * K0.consClass C.toPt := by
  let V (i : C.partition.index) : RelVar C := (C.pieceAdm false i).1
  let P (i : C.partition.index) := (V i).timesLine0.Y
  let a (i : C.partition.index) := reducedPullbackMap (V i).Y.str (affStr k 1)
    (affStr k C.dim) (affStr k 1) (V i).map (𝟙 (Aff k 1)) (V i).over.symm (Category.id_comp _).symm
  let f (i : C.partition.index) : (P i).X ⟶ Aff k (C.dim + 1) :=
    a i ≫ (affProdLineIsoRed C.dim).hom
  have hproj (i : C.partition.index) :
      f i ≫ affProjInit C.dim = reducedPullbackFst (V i).Y.str (affStr k 1) ≫ (V i).map := by
    dsimp only [f]
    rw [Category.assoc, affProdLineIsoRed_hom_projInit]
    exact reducedPullbackMap_fst _ _ _ _ _ _ _ _
  have hover (i : C.partition.index) : f i ≫ affStr k C.cylinder.dim = (P i).str := by
    change f i ≫ affStr k (C.dim + 1) = _
    rw [← affProjInit_over, ← Category.assoc, hproj, Category.assoc, (V i).over]
    rfl
  have himm : ∀ i, IsImmersion (f i) := by
    intro i
    have : IsImmersion (V i).map := reducedLocallyClosedInclusion_isImmersion _ _
    have : IsImmersion (a i) := reducedPullbackMap_immersion _ _ _ _ _ _ _ _
    exact IsImmersion.comp _ _
  have hrange (i : C.partition.index) :
      Set.range (f i) = affProjInit C.dim ⁻¹' C.partition.piece i := by
    let e := affProdLineIsoRed (F := k) C.dim
    have hr : Set.range (a i) =
        reducedPullbackFst (affStr k C.dim) (affStr k 1) ⁻¹' C.partition.piece i := by
      dsimp only [a]
      have hid : Set.range (𝟙 (Aff k 1) : Aff k 1 ⟶ Aff k 1) = Set.univ := Set.range_id
      rw [reducedPullbackMap_range, hid, Set.preimage_univ, Set.inter_univ]
      congr 1
      exact reducedLocallyClosedInclusion_range _ _
    have hfst (x : Aff k C.cylinder.dim) :
        reducedPullbackFst (affStr k C.dim) (affStr k 1) (e.inv x) = affProjInit C.dim x :=
      congrArg (fun g => g x) (affProdLineIsoRed_inv_fst C.dim)
    ext x
    change (∃ y, e.hom (a i y) = x) ↔ affProjInit C.dim x ∈ C.partition.piece i
    have hi (y : (P i).X) : e.hom (a i y) = x ↔ a i y = e.inv x := by
      constructor
      · intro h
        rw [← h]
        exact (congrArg (fun m => m (a i y)) e.hom_inv_id).symm
      · intro h
        rw [h]
        exact congrArg (fun m => m x) e.inv_hom_id
    simp only [hi]
    change e.inv x ∈ Set.range (a i) ↔ _
    rw [hr, Set.mem_preimage, hfst]
  have hsub (i : C.partition.index) : Set.range (f i) ⊆ C.cylinder.carrier := by
    rw [hrange]
    exact Set.preimage_mono (C.partition_subset i)
  have hpart (x : Aff k C.cylinder.dim) :
      x ∈ C.cylinder.carrier ↔ ∃! i, x ∈ Set.range (f i) := by
    change affProjInit C.dim x ∈ C.carrier ↔ _
    simp only [hrange, Set.mem_preimage]
    exact C.partition.partition _
  let : ∀ i, IsImmersion (f i) := himm
  have h := K0.phased_immersed_partition (e := false) C.cylinder 0 (fun _ => rfl)
    P f hover hsub hpart
  rw [K0.phased_zero] at h
  have hc : (K0.consClass C.cylinderProj : K0 C false) = K0.L C false := by
    rw [K0.consClass, h, map_sum, K0.L]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [K0.push_cls]
    apply K0.cls_iso
    refine ⟨CategoryTheory.Iso.refl _, ?_, ?_⟩
    · change 𝟙 _ ≫ (V i).timesLine0.map = f i ≫ affProjInit C.dim
      rw [Category.id_comp, hproj]
      rfl
    · change ((𝟙 (P i).X : (P i).X ⟶ (P i).X).appTop).hom
        (((reducedPullbackFst (V i).Y.str (affStr k 1)).appTop).hom (V i).phase) =
          ((f i).appTop).hom (polyPhase 0)
      simp [V, ConsSet.pieceAdm, ConsSet.pieceVar, polyPhase]
      exact map_zero _
  have hp' : (C.cylinderProj.comp C.toPt).hom = C.cylinder.toPt.hom := by
    change affProjInit C.dim ≫ (affStr k C.dim ≫ inv (affStr k 0)) =
      affStr k (C.dim + 1) ≫ inv (affStr k 0)
    rw [← Category.assoc, affProjInit_over]
  have hp : C.cylinderProj.comp C.toPt = C.cylinder.toPt := by
    generalize C.cylinderProj.comp C.toPt = u at hp' ⊢
    generalize C.cylinder.toPt = v at hp' ⊢
    cases u
    cases v
    cases hp'
    rfl
  rw [← hp, K0.consClass, K0.push_comp]
  change K0.push C.toPt (K0.consClass C.cylinderProj) = _
  rw [hc, ← mul_one (K0.L C false), K0.push_L_mul, K0.consClass]

omit [CharZero k] in
private theorem consSet_eq_carrier {m : ℕ} {Z T : Set (Aff k m)}
    (hZ : IsConstructible Z) (hT : IsConstructible T) (h : Z = T) :
    (⟨m, Z, hZ⟩ : ConsSet k) = ⟨m, T, hT⟩ := by
  subst h
  rfl

/-- The constructible cylinder obtained by appending a block of unrestricted coordinates. -/
def ConsSet.addFree (C : ConsSet k) (d : ℕ) : ConsSet k :=
  ⟨C.dim + d, renameMap (k := k) (Fin.castAdd d) ⁻¹' C.carrier,
    isConstructible_preimage_specMap _ C.isConstructible⟩

omit [CharZero k] in
/-- A point of the cylinder belongs to it precisely when its original coordinates belong to the base. -/
theorem ConsSet.mem_addFree {F : Type} [Field F] [Algebra k F] (C : ConsSet k) (d : ℕ)
    (w : Fin (C.dim + d) → F) :
    tuplePoint (k := k) w ∈ (C.addFree d).carrier ↔
      tuplePoint (k := k) (w ∘ Fin.castAdd d) ∈ C.carrier := by
  change renameMap (k := k) (Fin.castAdd d) (tuplePoint (k := k) w) ∈ C.carrier ↔ _
  rw [renameMap_tuplePoint]

/-- Appending a block of free coordinates multiplies the class by the corresponding power of the
affine line. -/
theorem consClass_addFree (C : ConsSet k) (d : ℕ) :
    (K0.consClass (C.addFree d).toPt : K0Var (ConsSet.pt k)) =
      K0.L (ConsSet.pt k) false ^ d * K0.consClass C.toPt := by
  induction d with
  | zero =>
    have he : C.addFree 0 = C := by
      cases C with
      | mk m S hS =>
        let C : ConsSet k := ⟨m, S, hS⟩
        have hm : (C.addFree 0).carrier = S := by
          apply constructible_eq_of_tuplePoints (k := k) (𝕂 := AlgebraicClosure k)
            _ _ (C.addFree 0).isConstructible hS
          intro w
          rw [ConsSet.mem_addFree]
          rfl
        exact consSet_eq_carrier (C.addFree 0).isConstructible hS hm
    rw [he, pow_zero, one_mul]
  | succ d ih =>
    have he : C.addFree (d + 1) = (C.addFree d).cylinder := by
      have hc : (C.addFree (d + 1)).carrier = (C.addFree d).cylinder.carrier := by
        apply constructible_eq_of_tuplePoints (k := k) (𝕂 := AlgebraicClosure k)
          (C.addFree (d + 1)).carrier (C.addFree d).cylinder.carrier
          (C.addFree (d + 1)).isConstructible (C.addFree d).cylinder.isConstructible
        intro w
        rw [ConsSet.mem_addFree]
        change _ ↔ affProjInit (C.dim + d) (tuplePoint (k := k) w) ∈ (C.addFree d).carrier
        rw [affProjInit_tuplePoint, ConsSet.mem_addFree]
        rfl
      exact consSet_eq_carrier (C.addFree (d + 1)).isConstructible
        (C.addFree d).cylinder.isConstructible hc
    rw [he, consClass_cylinder, ih, pow_succ', mul_assoc]

/-- Appending prescribed polynomial coordinates preserves the class of a constructible set. -/
theorem consClass_eq_of_graph (C D : ConsSet k) (e : Fin C.dim ↪ Fin D.dim)
    (p : Fin D.dim → MvPolynomial (Fin C.dim) k)
    (h : ∀ w : Fin D.dim → AlgebraicClosure k, tuplePoint (k := k) w ∈ D.carrier ↔
      tuplePoint (k := k) (w ∘ e) ∈ C.carrier ∧
        ∀ i ∉ Set.range e, w i = MvPolynomial.aeval (w ∘ e) (p i)) :
    K0.consClass D.toPt = (K0.consClass C.toPt : K0Var (ConsSet.pt k)) := by
  classical
  let a := e.toEquivRange
  let sectionOf (v : Fin C.dim → AlgebraicClosure k) (i : Fin D.dim) :=
    if hi : i ∈ Set.range e then v (a.symm ⟨i, hi⟩) else MvPolynomial.aeval v (p i)
  have hleft (v : Fin C.dim → AlgebraicClosure k) : sectionOf v ∘ e = v := by
    funext i
    simp [sectionOf, a]
  let f : {w : Fin D.dim → AlgebraicClosure k // tuplePoint (k := k) w ∈ D.carrier} ≃
      {v : Fin C.dim → AlgebraicClosure k // tuplePoint (k := k) v ∈ C.carrier} :=
    { toFun := fun w => ⟨w.val ∘ e, ((h w.val).mp w.property).1⟩
      invFun := fun v => ⟨sectionOf v.val, (h _).mpr ⟨by rw [hleft]; exact v.property,
        fun i hi => by rw [hleft]; exact dite_eq_right hi⟩⟩
      left_inv := fun w => Subtype.ext (by
        funext i
        by_cases hi : i ∈ Set.range e
        · change sectionOf (w.val ∘ e) i = w.val i
          dsimp only [sectionOf]; rw [dite_eq_left hi]
          exact congrArg w.val (congrArg Subtype.val (a.apply_symm_apply ⟨i, hi⟩))
        · change sectionOf (w.val ∘ e) i = w.val i
          dsimp only [sectionOf]; rw [dite_eq_right hi]
          exact (((h w.val).mp w.property).2 i hi).symm)
      right_inv := fun v => Subtype.ext (hleft v.val) }
  exact consClass_eq_of_polynomial_bijection D C (fun i => MvPolynomial.X (e i)) f (by
    intro v i
    simp [f])

/-- Pulling back along a coordinate projection multiplies the class by the affine space of omitted
coordinates. -/
theorem consClass_eq_of_projection (C D : ConsSet k) (e : Fin C.dim ↪ Fin D.dim) (d : ℕ)
    (hd : D.dim = C.dim + d)
    (h : ∀ w : Fin D.dim → AlgebraicClosure k, tuplePoint (k := k) w ∈ D.carrier ↔
      tuplePoint (k := k) (w ∘ e) ∈ C.carrier) :
    (K0.consClass D.toPt : K0Var (ConsSet.pt k)) =
      K0.L (ConsSet.pt k) false ^ d * K0.consClass C.toPt := by
  classical
  let H := (Set.range e)ᶜ
  let a := e.toEquivRange
  let b : Fin C.dim ⊕ H ≃ Fin D.dim := (Equiv.sumCongr a (Equiv.refl H)).trans (Equiv.Set.sumCompl _)
  have hcard := Fintype.card_congr b
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have hH : Fintype.card H = d := by omega
  let b' : Fin d ≃ H := (finCongr hH.symm).trans (Fintype.equivFin H).symm
  let q : Fin (C.dim + d) ≃ Fin D.dim :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) b').trans b)
  have hq (i : Fin C.dim) : q (Fin.castAdd d i) = e i := by
    simp [q, b, a]
    rfl
  let f : {w : Fin D.dim → AlgebraicClosure k // tuplePoint (k := k) w ∈ D.carrier} ≃
      {v : Fin (C.addFree d).dim → AlgebraicClosure k //
        tuplePoint (k := k) v ∈ (C.addFree d).carrier} :=
    { toFun := fun w => ⟨w.val ∘ q, (C.mem_addFree d _).mpr (by
        have he : (w.val ∘ q) ∘ Fin.castAdd d = w.val ∘ e := by
          funext i
          exact congrArg w.val (hq i)
        rw [he]
        exact (h _).mp w.property)⟩
      invFun := fun v => ⟨v.val ∘ q.symm, (h _).mpr (by
        have he : (v.val ∘ q.symm) ∘ e = v.val ∘ Fin.castAdd d := by
          funext i
          change v.val (q.symm (e i)) = v.val (Fin.castAdd d i)
          rw [← hq, Equiv.symm_apply_apply]
        rw [he]
        exact (C.mem_addFree d _).mp v.property)⟩
      left_inv := fun w => Subtype.ext (funext fun i => by simp)
      right_inv := fun v => Subtype.ext (funext fun i => by simp) }
  have he := consClass_eq_of_polynomial_bijection D (C.addFree d)
    (fun i => MvPolynomial.X (q i)) f (by intro v i; simp [f])
  rw [he, consClass_addFree]

end Geometry

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k]

namespace LaurentSetting

/-- The Laurent polynomial with the indicated consecutive coefficients starting in degree `l`. -/
def jetSeries {F : Type} [Field F] {d : ℕ} (l : ℤ) (z : Fin d → F) : LaurentSeries F :=
  ∑ j : Fin d, HahnSeries.single (l + j) (z j)

/-- Each coefficient in the interval defining a jet is the corresponding entry of its vector. -/
theorem jetSeries_coeff {F : Type} [Field F] {d : ℕ} (l : ℤ) (z : Fin d → F) (j : Fin d) :
    (jetSeries l z).coeff (l + j) = z j := by
  classical
  rw [jetSeries, HahnSeries.coeff_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    apply HahnSeries.coeff_single_of_ne
    intro h
    apply hij
    apply Fin.ext
    have hj := j.isLt
    have hi := i.isLt
    omega
  · simp

/-- A jet has zero coefficients outside its defining interval. -/
theorem jetSeries_coeff_of_outside {F : Type} [Field F] {d : ℕ} (l : ℤ) (z : Fin d → F)
    (j : ℤ) (hj : j < l ∨ l + d ≤ j) : (jetSeries l z).coeff j = 0 := by
  rw [jetSeries, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply HahnSeries.coeff_single_of_ne
  have hi := i.isLt
  omega

/-- The omitted part of a Laurent series bounded below by `l` has order at least `N`. -/
theorem jetSeries_truncation {F : Type} [Field F] (l N : ℤ) (x : LaurentSeries F)
    (hl : (l : WithTop ℤ) ≤ x.orderTop) :
    (N : WithTop ℤ) ≤
      (x - jetSeries l (fun j : Fin (N - l).toNat => x.coeff (l + j))).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  rw [WithTop.coe_lt_coe] at hj
  rw [HahnSeries.coeff_sub]
  by_cases hjl : j < l
  · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hjl).trans_le hl),
      jetSeries_coeff_of_outside _ _ _ (Or.inl hjl), sub_zero]
  · let i : Fin (N - l).toNat := ⟨(j - l).toNat, by omega⟩
    have hi : j = l + (i : ℕ) := by dsimp [i]; omega
    conv_lhs => rw [hi, jetSeries_coeff, sub_self]

variable (L : LaurentSetting k M)

omit [CharZero (VF M)] in
/-- An integer bound on the ambient valuation of a Laurent series is a bound on its order. -/
theorem valuation_le_ι_iff_orderTop (j : ℤ) (a : LaurentSeries k) :
    (L.vt ^ j).val ≤ vfValue (L.ι a) ↔ (j : WithTop ℤ) ≤ a.orderTop := by
  by_cases ha : a = 0
  · simp only [ha, map_zero, HahnSeries.orderTop_zero, le_top, iff_true]
    rw [(vfValue_eq_infinity_iff (0 : VF M)).mpr rfl]
    exact Values.le_infinity _
  have hpow : (L.vt ^ j).val = vfValue (L.t ^ j) := by
    change (L.vt ^ j).val = Values.vfValueHom (L.t ^ j)
    rw [DiamondIntegral.Section5.GammaQE.gamma_val_zpow, map_zpow₀]
    rfl
  rw [hpow]
  change Values.vfValueHom (L.t ^ j) ≤ Values.vfValueHom (L.ι a) ↔ _
  rw [← Values.vf_pred_iff_gamma_le, Values.presentation_compatible]
  change ambientValuation (L.ι a) ≤ ambientValuation (L.t ^ j) ↔ _
  rw [map_zpow₀, L.val_ι a ha, ← HahnSeries.order_eq_orderTop_of_ne_zero ha, WithTop.coe_le_coe]
  exact (zpow_right_strictAnti₀ ((ambientValuation (M := M)).pos_iff.mpr L.t_ne_zero)
    L.ambientValuation_t_lt_one).le_iff_ge

omit [CharZero (VF M)] in
/-- The uniformizer has the same value in a Laurent coefficient-field extension. -/
theorem Ext.vt_eq' {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) : E.LF.vt = L.vt := by
  have ht := E.t_eq
  unfold LaurentSetting.vt
  generalize E.LF.t_ne_zero = hF
  generalize L.t_ne_zero = hk
  congr

omit [CharZero (VF M)] in
/-- The cutoff comparison applies directly to two tuples whose difference has valuation at least
the cutoff, with the same secondary coordinates. -/
theorem IsCutoff.compare {n : ℕ} {A : DiamondCategory.VFObject (L.S.base : Set M) n} {l N : ℤ}
    (h : L.IsCutoff A l N) (x y : Fin n → VF M) (s : Fin A.labels → RVInfinity M)
    (hxy : ∀ i, (L.vt ^ N).val ≤ vfValue (y i - x i)) :
    (((x, s) ∈ A.carrier.carrier ↔ (y, s) ∈ A.carrier.carrier) ∧
      ∀ (hx : (x, s) ∈ A.carrier.carrier) (hy : (y, s) ∈ A.carrier.carrier),
        gammaMapValue A.form ⟨(x, s), hx⟩ = gammaMapValue A.form ⟨(y, s), hy⟩) := by
  simpa only [add_sub_cancel] using h.2.2 x (y - x) s hxy

/-- The normalized sum of the classes of the coefficient loci. -/
def jetSumCore {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (l N : ℤ) : KVarPt k :=
  KL _ false ((n : ℚ) / 2) *
    ∑ᶠ r : ℚ, Kι _ false (L.coeffClass A l N r) * KL _ false (-((n : ℚ) * N) - r)

/-- The indices of the smaller Laurent window inside those of a larger window. -/
private def windowEmbedding {l N l' N' : ℤ} (hl : l' ≤ l) (hN : N ≤ N') :
    Fin (N - l).toNat ↪ Fin (N' - l').toNat where
  toFun j := ⟨(l - l').toNat + j.val, by have := j.isLt; omega⟩
  inj' i j h := Fin.ext (by have h := congrArg Fin.val h; dsimp at h; omega)

private theorem windowEmbedding_degree {l N l' N' : ℤ} (hl : l' ≤ l) (hN : N ≤ N')
    (j : Fin (N - l).toNat) :
    l' + ((windowEmbedding hl hN j : Fin (N' - l').toNat) : ℕ) = l + (j : ℕ) := by
  dsimp [windowEmbedding]
  omega

private theorem windowEmbedding_mem_range {l N l' N' : ℤ} (hl : l' ≤ l) (hN : N ≤ N')
    (j : Fin (N' - l').toNat) :
    j ∈ Set.range (windowEmbedding hl hN) ↔
      l ≤ l' + (j : ℕ) ∧ l' + (j : ℕ) < N := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [windowEmbedding_degree]
    have := i.isLt
    omega
  · rintro ⟨ha, hb⟩
    let i : Fin (N - l).toNat := ⟨(l' + (j : ℕ) - l).toNat, by omega⟩
    refine ⟨i, Fin.ext ?_⟩
    dsimp [windowEmbedding, i]
    omega

private def jetIndexEquiv (n d m : ℕ) : (Fin n × Fin d) ⊕ Fin m ≃ Fin (n * d + m) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

private def cutoffCoeffEmbedding (n m : ℕ) {l N l' N' : ℤ} (hl : l' ≤ l) (hN : N ≤ N') :
    Fin (n * (N - l).toNat + m) ↪ Fin (n * (N' - l').toNat + m) :=
  (jetIndexEquiv _ _ _).symm.toEmbedding.trans
    ((((Function.Embedding.refl _).prodMap (windowEmbedding hl hN)).sumMap
      (Function.Embedding.refl _)).trans (jetIndexEquiv _ _ _).toEmbedding)

private theorem cutoffCoeffEmbedding_coords {F : Type} {n m : ℕ} {l N l' N' : ℤ}
    (hl : l' ≤ l) (hN : N ≤ N') (z : Fin n → Fin (N' - l').toNat → F) (ξ : Fin m → F) :
    jetCoords l' N' z ξ ∘ cutoffCoeffEmbedding n m hl hN =
      jetCoords l N (fun i j => z i (windowEmbedding hl hN j)) ξ := by
  funext a
  obtain ⟨b, rfl⟩ := (jetIndexEquiv n (N - l).toNat m).surjective a
  cases b with
  | inl b =>
    have he : cutoffCoeffEmbedding n m hl hN
        (jetIndexEquiv n (N - l).toNat m (.inl b)) =
        jetIndexEquiv n (N' - l').toNat m (.inl (b.1, windowEmbedding hl hN b.2)) := by
      simp only [cutoffCoeffEmbedding, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
        Equiv.symm_apply_apply]
      rfl
    change jetCoords l' N' z ξ (cutoffCoeffEmbedding n m hl hN (jetIndexEquiv _ _ _ (.inl b))) =
      jetCoords l N (fun i j => z i (windowEmbedding hl hN j)) ξ (jetIndexEquiv _ _ _ (.inl b))
    rw [he]
    simp only [jetIndexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inl, finSumFinEquiv_apply_left, jetCoords, Fin.append_left, Equiv.symm_apply_apply]
  | inr b =>
    simp [cutoffCoeffEmbedding, jetIndexEquiv, jetCoords]

private theorem cutoffCoeffEmbedding_zero {F : Type} [Field F] {n m : ℕ} {l N l' N' : ℤ}
    (hl : l' ≤ l) (hN : N ≤ N') (z : Fin n → Fin (N' - l').toNat → F) (ξ : Fin m → F) :
    (∀ i ∉ Set.range (cutoffCoeffEmbedding n m hl hN), jetCoords l' N' z ξ i = 0) ↔
      ∀ i j, j ∉ Set.range (windowEmbedding hl hN) → z i j = 0 := by
  have hs (a : (Fin n × Fin (N' - l').toNat) ⊕ Fin m) :
      jetIndexEquiv _ _ _ a ∈ Set.range (cutoffCoeffEmbedding n m hl hN) ↔
      a ∈ Set.range ((((Function.Embedding.refl _).prodMap (windowEmbedding hl hN)).sumMap
        (Function.Embedding.refl _)) : ((Fin n × Fin (N - l).toNat) ⊕ Fin m) ↪ _) := by
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨(jetIndexEquiv n (N - l).toNat m).symm b, (jetIndexEquiv n (N' - l').toNat m).injective hb⟩
    · rintro ⟨b, rfl⟩
      exact ⟨jetIndexEquiv _ _ _ b, by simp [cutoffCoeffEmbedding]⟩
  have hleft (i : Fin n) (j : Fin (N' - l').toNat) :
      jetIndexEquiv _ _ _ (.inl (i, j)) ∈ Set.range (cutoffCoeffEmbedding n m hl hN) ↔
        j ∈ Set.range (windowEmbedding hl hN) := by
    rw [hs]
    constructor
    · rintro ⟨b, hb⟩
      cases b with
      | inl b =>
        exact ⟨b.2, by simpa using congrArg Prod.snd (Sum.inl.inj hb)⟩
      | inr b => cases hb
    · rintro ⟨b, rfl⟩
      exact ⟨.inl (i, b), rfl⟩
  have hr (j : Fin m) :
      jetIndexEquiv n (N' - l').toNat m (.inr j) ∈ Set.range (cutoffCoeffEmbedding n m hl hN) := by
    exact (hs _).mpr ⟨.inr j, rfl⟩
  constructor
  · intro h i j hj
    simpa only [jetIndexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, jetCoords, Fin.append_left, Equiv.symm_apply_apply] using
      h (jetIndexEquiv _ _ _ (.inl (i, j))) (fun hm => hj ((hleft i j).mp hm))
  · intro h a ha
    obtain ⟨b, rfl⟩ := (jetIndexEquiv n (N' - l').toNat m).surjective a
    cases b with
    | inl b =>
      simpa only [jetIndexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
        finSumFinEquiv_apply_left, jetCoords, Fin.append_left, Equiv.symm_apply_apply] using
        h b.1 b.2 (fun hm => ha ((hleft b.1 b.2).mpr hm))
    | inr b => exact (ha (hr b)).elim

private theorem jetCoords_unpack {F : Type} {n m : ℕ} (l N : ℤ)
    (w : Fin (n * (N - l).toNat + m) → F) :
    ∃ (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin m → F), w = jetCoords l N z ξ := by
  refine ⟨fun i j => w (Fin.castAdd m (finProdFinEquiv (i, j))),
    fun i => w (Fin.natAdd _ i), ?_⟩
  funext a
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · simp only [jetCoords, Fin.append_left, Prod.eta, Equiv.apply_symm_apply]
  · simp only [jetCoords, Fin.append_right]

private theorem jetSeries_order_lower {F : Type} [Field F] {d : ℕ} (l : ℤ) (z : Fin d → F) :
    (l : WithTop ℤ) ≤ (jetSeries l z).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  exact fun j hj => jetSeries_coeff_of_outside l z j (Or.inl (WithTop.coe_lt_coe.mp hj))

private theorem upper_truncation {F : Type} [Field F] {l N N' : ℤ} (hN : N ≤ N')
    (z : Fin (N' - l).toNat → F) :
    (N : WithTop ℤ) ≤
      (jetSeries l z - jetSeries l (fun j => z (windowEmbedding le_rfl hN j))).orderTop := by
  have hread : (fun j : Fin (N - l).toNat => (jetSeries l z).coeff (l + (j : ℕ))) =
      (fun j => z (windowEmbedding le_rfl hN j)) := by
    funext j
    rw [← windowEmbedding_degree (l' := l) le_rfl hN j, jetSeries_coeff]
  simpa only [hread] using jetSeries_truncation l N (jetSeries l z) (jetSeries_order_lower l z)

private theorem lower_truncation {F : Type} [Field F] {l N l' : ℤ} (hl : l' ≤ l) (hlN : l < N)
    (z : Fin (N - l').toNat → F)
    (hzero : ∀ j ∉ Set.range (windowEmbedding hl (le_refl N)), z j = 0) :
    jetSeries l' z = jetSeries l (fun j => z (windowEmbedding hl (le_refl N) j)) := by
  ext a
  by_cases ha : l' ≤ a ∧ a < N
  · let j : Fin (N - l').toNat := ⟨(a - l').toNat, by omega⟩
    have hj : a = l' + (j : ℕ) := by dsimp [j]; omega
    conv_lhs => rw [hj, jetSeries_coeff]
    by_cases hm : j ∈ Set.range (windowEmbedding hl (le_refl N))
    · obtain ⟨i, hi⟩ := hm
      rw [hj, ← hi, windowEmbedding_degree hl (le_refl N) i, jetSeries_coeff]
    · rw [hzero j hm, jetSeries_coeff_of_outside]
      have hh : ¬ (l ≤ l' + (j : ℕ) ∧ l' + (j : ℕ) < N) :=
        fun h => hm ((windowEmbedding_mem_range hl (le_refl N) j).mpr h)
      omega
  · rw [jetSeries_coeff_of_outside, jetSeries_coeff_of_outside] <;> omega

private theorem coeffLocus_widen_upper {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    {l N N' : ℤ} (h : L.IsCutoff A l N) (hN : N ≤ N')
    (γ : Fin A.labels → WithTop ℤ) (r : ℚ) :
    K0.consClass (L.coeffLocus A l N' γ r).toPt =
      K0.L (ConsSet.pt k) false ^ (n * (N' - N).toNat) *
        K0.consClass (L.coeffLocus A l N γ r).toPt := by
  apply consClass_eq_of_projection _ _ (cutoffCoeffEmbedding n A.labels le_rfl hN) (n * (N' - N).toNat)
  · change n * (N' - l).toNat + A.labels =
      n * (N - l).toNat + A.labels + n * (N' - N).toNat
    have hlen : (N' - l).toNat = (N - l).toNat + (N' - N).toNat := by have := h.1; omega
    rw [hlen, Nat.mul_add]
    omega
  intro w
  obtain ⟨z, ξ, rfl⟩ := jetCoords_unpack l N' w
  change tuplePoint (jetCoords l N' z ξ) ∈ L.coeffSet A l N' γ r ↔
    tuplePoint (jetCoords l N' z ξ ∘ cutoffCoeffEmbedding n A.labels le_rfl hN) ∈ L.coeffSet A l N γ r
  rw [cutoffCoeffEmbedding_coords]
  let F := AlgebraicClosure k
  let E := Ext.algebraicClosure (L := L)
  let z₀ (i : Fin n) (j : Fin (N - l).toNat) := z i (windowEmbedding le_rfl hN j)
  let p := jetPoint E l N' γ z ξ
  let q := jetPoint E l N γ z₀ ξ
  have hcompare := h.compare L q.1 p.1 p.2 (fun i => by
    change (L.vt ^ N).val ≤ vfValue (E.LF.ι (jetSeries l (z i)) - E.LF.ι (jetSeries l (z₀ i)))
    rw [← E.vt_eq' L, ← map_sub, E.LF.valuation_le_ι_iff_orderTop]
    exact upper_truncation hN (z i))
  change tuplePoint (jetCoords l N' z ξ) ∈ L.coeffSet A l N' γ r ↔
    tuplePoint (jetCoords l N z₀ ξ) ∈ L.coeffSet A l N γ r
  rw [(L.coeffSet_spec A l N' γ r).2 F E z ξ, (L.coeffSet_spec A l N γ r).2 F E z₀ ξ]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  change (∃ hp : p ∈ A.carrier.carrier, gammaMapValue A.form ⟨p, hp⟩ = E.LF.ratValue r) ↔
    ∃ hq : q ∈ A.carrier.carrier, gammaMapValue A.form ⟨q, hq⟩ = E.LF.ratValue r
  constructor
  · rintro ⟨hp, hv⟩
    have hq : q ∈ A.carrier.carrier := hcompare.1.mpr hp
    exact ⟨hq, (hcompare.2 hq hp).trans hv⟩
  · rintro ⟨hq, hv⟩
    have hp : p ∈ A.carrier.carrier := hcompare.1.mp hq
    exact ⟨hp, (hcompare.2 hq hp).symm.trans hv⟩

private theorem coeffLocus_widen_lower {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    {l N l' : ℤ} (h : L.IsCutoff A l N) (hl : l' ≤ l)
    (γ : Fin A.labels → WithTop ℤ) (r : ℚ) :
    K0.consClass (L.coeffLocus A l' N γ r).toPt =
      (K0.consClass (L.coeffLocus A l N γ r).toPt : K0Var (ConsSet.pt k)) := by
  apply consClass_eq_of_graph _ _ (cutoffCoeffEmbedding n A.labels hl (le_refl N)) (fun _ => 0)
  intro w
  obtain ⟨z, ξ, rfl⟩ := jetCoords_unpack l' N w
  change tuplePoint (jetCoords l' N z ξ) ∈ L.coeffSet A l' N γ r ↔
    tuplePoint (jetCoords l' N z ξ ∘ cutoffCoeffEmbedding n A.labels hl (le_refl N)) ∈ L.coeffSet A l N γ r ∧
      ∀ i ∉ Set.range (cutoffCoeffEmbedding n A.labels hl (le_refl N)), jetCoords l' N z ξ i =
        MvPolynomial.aeval (jetCoords l' N z ξ ∘ cutoffCoeffEmbedding n A.labels hl (le_refl N)) (0 : MvPolynomial _ k)
  rw [cutoffCoeffEmbedding_coords]
  let z₀ (i : Fin n) (j : Fin (N - l).toNat) := z i (windowEmbedding hl (le_refl N) j)
  change tuplePoint (jetCoords l' N z ξ) ∈ L.coeffSet A l' N γ r ↔
    tuplePoint (jetCoords l N z₀ ξ) ∈ L.coeffSet A l N γ r ∧
      ∀ i ∉ Set.range (cutoffCoeffEmbedding n A.labels hl (le_refl N)), jetCoords l' N z ξ i = _
  simp only [map_zero]
  rw [cutoffCoeffEmbedding_zero]
  let F := AlgebraicClosure k
  let E := Ext.algebraicClosure (L := L)
  let p := jetPoint E l' N γ z ξ
  let q := jetPoint E l N γ z₀ ξ
  have hpq (hz : ∀ i j, j ∉ Set.range (windowEmbedding hl (le_refl N)) → z i j = 0) : p = q := by
    apply Prod.ext
    · funext i
      exact congrArg E.LF.ι (lower_truncation hl h.1 (z i) (hz i))
    · rfl
  rw [(L.coeffSet_spec A l' N γ r).2 F E z ξ, (L.coeffSet_spec A l N γ r).2 F E z₀ ξ]
  constructor
  · rintro ⟨hξ, hξ', hp, hv⟩
    have hz (i j) (hj : j ∉ Set.range (windowEmbedding hl (le_refl N))) : z i j = 0 := by
      have hbound := h.2.1 p hp i
      change (L.vt ^ l).val ≤ vfValue (E.LF.ι (jetSeries l' (z i))) at hbound
      rw [← E.vt_eq' L, E.LF.valuation_le_ι_iff_orderTop] at hbound
      have hj' : l' + (j : ℕ) < l := by
        by_contra! hn
        apply hj
        apply (windowEmbedding_mem_range hl (le_refl N) j).mpr
        have hbelow := j.isLt
        have hnonneg : l' < N := hl.trans_lt h.1
        exact ⟨hn, by omega⟩
      rw [← jetSeries_coeff l' (z i) j]
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj').trans_le hbound)
    refine ⟨⟨hξ, hξ', ?_⟩, hz⟩
    change ∃ hq : q ∈ A.carrier.carrier, gammaMapValue A.form ⟨q, hq⟩ = E.LF.ratValue r
    rw [← hpq hz]
    exact ⟨hp, hv⟩
  · rintro ⟨⟨hξ, hξ', hq, hv⟩, hz⟩
    refine ⟨hξ, hξ', ?_⟩
    change ∃ hp : p ∈ A.carrier.carrier, gammaMapValue A.form ⟨p, hp⟩ = E.LF.ratValue r
    rw [hpq hz]
    exact ⟨hq, hv⟩

/-- The constructible class of a coefficient locus vanishes when the locus is empty. -/
theorem coeffLocus_class_zero {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    (l N : ℤ) (γ : Fin A.labels → WithTop ℤ) (r : ℚ)
    (h : ¬ (L.coeffLocus A l N γ r).carrier.Nonempty) :
    (K0.consClass (L.coeffLocus A l N γ r).toPt : K0Var (ConsSet.pt k)) = 0 := by
  have he := Set.not_nonempty_iff_eq_empty.mp h
  have he' : L.coeffLocus A l N γ r =
      (⟨(L.coeffLocus A l N γ r).dim, ∅, IsConstructible.empty⟩ : ConsSet k) :=
    consSet_eq_carrier (L.coeffLocus A l N γ r).isConstructible IsConstructible.empty he
  rw [he']
  exact K0_consClass_empty k _ _

/-- For a fixed form value, only finitely many valuation tuples contribute to the coefficient class. -/
theorem coeffLocus_class_finiteSupport {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    (l N : ℤ) (r : ℚ) :
    Function.HasFiniteSupport (fun γ : Fin A.labels → WithTop ℤ =>
      (K0.consClass (L.coeffLocus A l N γ r).toPt : K0Var (ConsSet.pt k))) := by
  refine ((L.coeffLocus_finite A l N).preimage_embedding
    ⟨fun γ => (γ, r), fun _ _ h => congrArg Prod.fst h⟩).subset ?_
  intro γ hγ
  by_contra hn
  exact hγ (L.coeffLocus_class_zero A l N γ r hn)

private theorem coeffClass_widen_upper {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    {l N N' : ℤ} (h : L.IsCutoff A l N) (hN : N ≤ N') (r : ℚ) :
    L.coeffClass A l N' r =
      K0.L (ConsSet.pt k) false ^ (n * (N' - N).toNat) * L.coeffClass A l N r := by
  simp only [coeffClass, coeffLocus_widen_upper L A h hN]
  exact (mul_finsum' _ _ (L.coeffLocus_class_finiteSupport A l N r)).symm

private theorem coeffClass_widen_lower {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    {l N l' : ℤ} (h : L.IsCutoff A l N) (hl : l' ≤ l) (r : ℚ) :
    L.coeffClass A l' N r = L.coeffClass A l N r := by
  simp only [coeffClass, coeffLocus_widen_lower L A h hl]

private theorem jetSum_widen_upper {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    {l N N' : ℤ} (h : L.IsCutoff A l N) (hN : N ≤ N') :
    L.jetSumCore A l N' = L.jetSumCore A l N := by
  unfold jetSumCore
  congr 1
  apply congrArg finsum
  funext r
  rw [coeffClass_widen_upper L A h hN, map_mul, map_pow, ← K0.algebraMap_X,
    ← KR.L_natCast, mul_comm _ (Kι _ false (L.coeffClass A l N r)), mul_assoc, ← KR.L_add]
  congr 2
  have hcast : ((N' - N).toNat : ℚ) = (N' : ℚ) - (N : ℚ) := by
    exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hN))
  push_cast
  rw [hcast]
  ring

private theorem jetSum_widen_lower {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    {l N l' : ℤ} (h : L.IsCutoff A l N) (hl : l' ≤ l) :
    L.jetSumCore A l' N = L.jetSumCore A l N := by
  simp only [jetSumCore, coeffClass_widen_lower L A h hl]

/-- The normalized coefficient sum agrees for any two cutoff windows of the same object. -/
theorem jetSum_cutoff_indep_aux {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    {l N l' N' : ℤ} (h : L.IsCutoff A l N) (h' : L.IsCutoff A l' N') :
    L.jetSumCore A l N = L.jetSumCore A l' N' := by
  have hwiden {a b c d : ℤ} (ha : L.IsCutoff A a b) (hc : c ≤ a) (hd : b ≤ d) :
      L.jetSumCore A c d = L.jetSumCore A a b :=
    (jetSum_widen_lower L A (ha.mono L le_rfl hd) hc).trans (jetSum_widen_upper L A ha hd)
  exact (hwiden h (min_le_left _ _) (le_max_left _ _)).symm.trans
    (hwiden h' (min_le_right _ _) (le_max_right _ _))

end LaurentSetting

end SpecializingHK.PaperIII.Section4
