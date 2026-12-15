import SpecializingHK.PaperIII.Section4.JetFormulaAux5
import SpecializingHK.PaperIII.Section4.JetFormulaAux6
import SpecializingHK.PaperIII.Section4.JetFormulaAux11
import SpecializingHK.PaperIII.Section4.JetFormulaAux12
import SpecializingHK.PaperIII.Section4.JetFormulaAux13
import SpecializingHK.PaperIII.Section4.Extensions
import SpecializingHK.PaperIII.Section4.RelClassAux1

/-! Fibrewise comparison of the coefficient loci for a centripetal map. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry Topology
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.Section4.ResiduePurity
open SpecializingHK.PaperI.Section2
open DiamondIntegral.Section2 DiamondIntegral.Section6
open DiamondIntegral.Section6.DiamondCategory DiamondIntegral.Section6.DiamondTransport
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

section Geometry

variable {k : Type} [Field k] [CharZero k]

private def reorder (C : ConsSet k) {m : ℕ} (e : Fin C.dim ≃ Fin m) : ConsSet k :=
  ⟨m, renameMap e ⁻¹' C.carrier, isConstructible_preimage_specMap _ C.isConstructible⟩

omit [CharZero k] in
private theorem mem_reorder (C : ConsSet k) {m : ℕ} (e : Fin C.dim ≃ Fin m)
    {F : Type} [Field F] [Algebra k F] (w : Fin m → F) :
    tuplePoint (k := k) w ∈ (reorder C e).carrier ↔ tuplePoint (k := k) (w ∘ e) ∈ C.carrier := by
  change renameMap e (tuplePoint (k := k) w) ∈ C.carrier ↔ _
  rw [renameMap_tuplePoint]

private theorem class_reorder (C : ConsSet k) {m : ℕ} (e : Fin C.dim ≃ Fin m) :
    K0.consClass (e := false) (reorder C e).toPt = K0.consClass C.toPt := by
  let f : {w : Fin m → AlgebraicClosure k // tuplePoint (k := k) w ∈ (reorder C e).carrier} ≃
      {v : Fin C.dim → AlgebraicClosure k // tuplePoint (k := k) v ∈ C.carrier} :=
    { toFun := fun w => ⟨w.val ∘ e, (mem_reorder C e w.val).mp w.property⟩
      invFun := fun v => ⟨v.val ∘ e.symm, (mem_reorder C e _).mpr (by
        simpa only [Function.comp_def, Equiv.symm_apply_apply] using v.property)⟩
      left_inv := fun w => Subtype.ext (by ext i; simp)
      right_inv := fun v => Subtype.ext (by ext i; simp) }
  exact consClass_eq_of_polynomial_bijection (reorder C e) C (fun i => MvPolynomial.X (e i)) f
    (fun _ _ => by simp [f])

private def affineFibreMap {m : ℕ} (p : Aff k m) (d : ℕ) :
    MvPolynomial (Fin (m + d)) k →+* MvPolynomial (Fin d) (ResField m p) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k (ResField m p)))
    (Fin.append (fun i => MvPolynomial.C (residueCoordinate p (MvPolynomial.X i))) MvPolynomial.X)

private def affineFibre {m d : ℕ} (Z : Set (Aff k (m + d))) (hZ : IsConstructible Z)
    (p : Aff k m) : ConsSet (ResField m p) :=
  ⟨d, (Spec.map (CommRingCat.ofHom (affineFibreMap p d))) ⁻¹' Z, by
    have := aff_noetherianSpace (ResField m p) d
    exact hZ.preimage (Spec.map (CommRingCat.ofHom (affineFibreMap p d))).continuous
      (fun _ _ _ _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _)⟩

omit [CharZero k] in
private theorem mem_affineFibre {m d : ℕ} (Z : Set (Aff k (m + d))) (hZ : IsConstructible Z)
    (p : Aff k m) {F : Type} [Field F] [Algebra (ResField m p) F] [Algebra k F]
    [IsScalarTower k (ResField m p) F] (w : Fin d → F) :
    tuplePoint (k := ResField m p) w ∈ (affineFibre Z hZ p).carrier ↔
      tuplePoint (k := k) (Fin.append (fun i => algebraMap (ResField m p) F
        (residueCoordinate p (MvPolynomial.X i))) w) ∈ Z := by
  let u := Fin.append (fun i => algebraMap (ResField m p) F (residueCoordinate p (MvPolynomial.X i))) w
  have he : (MvPolynomial.aeval w).toRingHom.comp (affineFibreMap p d) =
      (MvPolynomial.aeval u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [affineFibreMap, ← IsScalarTower.algebraMap_apply]
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [affineFibreMap, u]
      · simp [affineFibreMap, u]
  change (Spec.map (CommRingCat.ofHom (affineFibreMap p d)))
      (tuplePoint (k := ResField m p) w) ∈ Z ↔ tuplePoint (k := k) u ∈ Z
  have hp : (Spec.map (CommRingCat.ofHom (affineFibreMap p d)))
      (tuplePoint (k := ResField m p) w) = tuplePoint (k := k) u := by
    apply PrimeSpectrum.ext
    change Ideal.comap (affineFibreMap p d) (RingHom.ker (MvPolynomial.aeval w).toRingHom) =
      RingHom.ker (MvPolynomial.aeval u).toRingHom
    exact congrArg RingHom.ker he
  rw [hp]

private theorem class_eq_of_affineFibres {m a b : ℕ} (C : Set (Aff k (m + a)))
    (D : Set (Aff k (m + b))) (hC : IsConstructible C) (hD : IsConstructible D)
    (h : ∀ p : Aff k m, K0.consClass (e := false) (affineFibre C hC p).toPt =
      K0.consClass (affineFibre D hD p).toPt) :
    Kι _ false (K0.consClass (⟨m + a, C, hC⟩ : ConsSet k).toPt) =
      Kι _ false (K0.consClass (⟨m + b, D, hD⟩ : ConsSet k).toPt) := by
  let B := ConsSet.univ k m
  let ρC : ConsSet.Hom ⟨m + a, C, hC⟩ B :=
    ⟨affProj m a, affProj_over m a, fun _ _ => Set.mem_univ _⟩
  let ρD : ConsSet.Hom ⟨m + b, D, hD⟩ B :=
    ⟨affProj m b, affProj_over m b, fun _ _ => Set.mem_univ _⟩
  have he : Kι B false (K0.consClass ρC) = Kι B false (K0.consClass ρD) := by
    apply KVar.eq_of_fibre
    intro p
    let F := ResField m p.1
    let F' := AlgebraicClosure F
    let : CharZero F' := Algebra.charZero_of_charZero F F'
    rw [KR.fibre, KR.map_ι, KR.map_ι]
    change Kι _ false (K0.fibre p (K0.consClass ρC)) = Kι _ false (K0.fibre p (K0.consClass ρD))
    rw [K0.fibre_consClass_proj C hC p _ (affineFibre C hC p.1).isConstructible
        (fun w : Fin a → F' => mem_affineFibre C hC p.1 w),
      K0.fibre_consClass_proj D hD p _ (affineFibre D hD p.1).isConstructible
        (fun w : Fin b → F' => mem_affineFibre D hD p.1 w)]
    exact congrArg (Kι (ConsSet.pt F) false) (h p.1)
  have hpi {S : ConsSet k} (ρ : ConsSet.Hom S B) :
      KR.pi B (Kι B false (K0.consClass ρ)) = Kι _ false (K0.consClass S.toPt) := by
    simpa only [KR.L_zero_eq_one, mul_one, K0.pi_consClass] using
      KR.pi_mul_L B (K0.consClass (e := false) ρ) 0
  have hp := congrArg (KR.pi (e := false) B) he
  exact (hpi ρC).symm.trans (hp.trans (hpi ρD))

end Geometry

namespace LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)
variable {n r : ℕ} {A : DefSet (rawMixedSpace (M := M) n r) (L.S.base : Set M)}

omit [CharZero (VF M)] in
private theorem fibreOffsets {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (D : CentripetalData (G := ModelValueGroup M) A)
    (x : Fin n → VF M) (s : Fin r → RVInfinity M)
    (hx : ∀ j ≠ D.coordinate, (x j).val ∈ E.LF.S.base)
    (hs : ∀ j, (s j).val ∈ E.LF.S.base) :
    ∃ c : Bool → LaurentSeries F, ∀ p : A, p.val.2 = s →
      (∀ j ≠ D.coordinate, p.val.1 j = x j) →
      (D.point p.val).1 D.coordinate = p.val.1 D.coordinate + E.LF.ι (c (D.core p.val)) := by
  classical
  have hExists (b : Bool) : ∃ c : LaurentSeries F, ∀ p : A, p.val.2 = s →
      (∀ j ≠ D.coordinate, p.val.1 j = x j) → D.core p.val = b →
      (D.point p.val).1 D.coordinate = p.val.1 D.coordinate + E.LF.ι c := by
    by_cases h : ∃ q : A, q.val.2 = s ∧ (∀ j ≠ D.coordinate, q.val.1 j = x j) ∧ D.core q.val = b
    · obtain ⟨q, hq, hqx, hqb⟩ := h
      obtain ⟨c, hc⟩ := E.centripetal_translation D q (by
        intro j hj
        rcases j with j | j
        · change (q.val.1 j).val ∈ E.LF.S.base
          have hj' : j ≠ D.coordinate := fun he => hj (congrArg Sum.inl he)
          rw [hqx j hj']
          exact hx j hj'
        · change (q.val.2 j).val ∈ E.LF.S.base
          rw [hq]
          exact hs j)
      refine ⟨c, fun p hp hpx hpb => ?_⟩
      have hf := D.extendedFocus_same_other p.property q.property (hp.trans hq.symm)
        (fun j hj => (hpx j hj).trans (hqx j hj).symm)
      simp only [CentripetalData.point, Function.update_self, hf, hpb, hqb] at hc ⊢
      linear_combination hc
    · exact ⟨0, fun p hp hpx hpb => (h ⟨p, hp, hpx, hpb⟩).elim⟩
  choose c hc using hExists
  exact ⟨c, fun p hp hpx => hc (D.core p.val) p hp hpx rfl⟩

private def truncateCoeffs {F : Type} [Field F] (l N : ℤ) (a : LaurentSeries F) :
    Fin (N - l).toNat → F := fun j => a.coeff (l + j)

private theorem jetSeries_add {F : Type} [Field F] {d : ℕ} (l : ℤ) (a b : Fin d → F) :
    jetSeries l (a + b) = jetSeries l a + jetSeries l b := by
  simp only [jetSeries, Pi.add_apply, HahnSeries.single_add, Finset.sum_add_distrib]

private theorem jetSeries_sub {F : Type} [Field F] {d : ℕ} (l : ℤ) (a b : Fin d → F) :
    jetSeries l (a - b) = jetSeries l a - jetSeries l b := by
  have h := jetSeries_add l (a - b) b
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

omit [CharZero (VF M)] in
private theorem truncation_close {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) (l N : ℤ) (a : LaurentSeries F) (ha : (L.vt ^ l).val ≤ vfValue (E.LF.ι a)) :
    (L.vt ^ N).val ≤ vfValue (E.LF.ι a - E.LF.ι (jetSeries l (truncateCoeffs l N a))) := by
  rw [← E.vt_eq'] at ha ⊢
  rw [← map_sub, E.LF.valuation_le_ι_iff_orderTop]
  exact jetSeries_truncation l N a ((E.LF.valuation_le_ι_iff_orderTop l a).mp ha)

private theorem branch_interpolation {F : Type} [Field F] [CharZero F] (b : Bool) (x y : F) :
    x + (1 - tagCoefficient b) / 2 * (y - x) = if b then y else x := by
  cases b
  · simp [tagCoefficient]
  · simp [tagCoefficient, show (1 : F) - -1 = 2 by ring]

variable {L} in
private def fibreJet {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (i : Fin n) (l N : ℤ) (x : Fin n → VF M) {s : ℕ} (u : Fin s → RVInfinity M)
    (a : Fin (N - l).toNat → F) : Mixed M n s :=
  (Function.update x i (E.LF.ι (jetSeries l a)), u)

omit [CharZero (VF M)] in
private theorem near_zero (N : ℤ) : (L.vt ^ N).val ≤ vfValue (0 : VF M) := by
  rw [(vfValue_eq_infinity_iff (0 : VF M)).mpr rfl]
  exact Values.le_infinity _

omit [CharZero (VF M)] in
private theorem offset_bounded {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (l : ℤ) (a : LaurentSeries F) (x y : VF M) (h : y = x + E.LF.ι a)
    (hx : (L.vt ^ l).val ≤ vfValue x) (hy : (L.vt ^ l).val ≤ vfValue y) :
    (L.vt ^ l).val ≤ vfValue (E.LF.ι a) := by
  rw [show E.LF.ι a = y - x by rw [h]; abel]
  exact (le_min hy hx).trans (vfValue_min_le_sub y x)

omit [CharZero (VF M)] in
private theorem fibreJet_forward {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (D : CentripetalData (G := ModelValueGroup M) A)
    (X : ObjOn A) (Y : ObjOn D.map.image)
    (hform : ∀ p, gammaMapValue Y.form (D.bijection p) = gammaMapValue X.form p)
    {l N : ℤ} (hX : L.IsCutoff X.obj l N) (hY : L.IsCutoff Y.obj l N)
    (x : Fin n → VF M) (s : Fin r → RVInfinity M) (a : Fin (N - l).toNat → F)
    (hp : fibreJet E D.coordinate l N x s a ∈ A.carrier) (c : LaurentSeries F)
    (hc : (D.point (fibreJet E D.coordinate l N x s a)).1 D.coordinate =
      E.LF.ι (jetSeries l a) + E.LF.ι c) :
    let p : A := ⟨fibreJet E D.coordinate l N x s a, hp⟩
    let q := fibreJet E D.coordinate l N x
      (Fin.append (fun _ : Fin 1 => branchTag (D.core p.val)) s) (a + truncateCoeffs l N c)
    ∃ hq : q ∈ D.map.image.carrier, gammaMapValue Y.form ⟨q, hq⟩ = gammaMapValue X.form p := by
  intro p q
  let t := D.bijection p
  have ht : t.val = D.point p.val := rfl
  have htags : q.2 = t.val.2 := rfl
  have hl : (L.vt ^ l).val ≤ vfValue (E.LF.ι c) :=
    L.offset_bounded E l c _ _ hc (by simpa [p, fibreJet] using hX.2.1 _ hp D.coordinate)
      (by rw [← ht]; exact hY.2.1 _ t.property D.coordinate)
  have hv := L.truncation_close E l N c hl
  have hNear (j : Fin n) : (L.vt ^ N).val ≤ vfValue (q.1 j - t.val.1 j) := by
    by_cases hj : j = D.coordinate
    · subst j
      rw [ht, hc]
      simp only [q, fibreJet, Function.update_self]
      rw [jetSeries_add, map_add, show E.LF.ι (jetSeries l a) +
        E.LF.ι (jetSeries l (truncateCoeffs l N c)) - (E.LF.ι (jetSeries l a) + E.LF.ι c) =
        -(E.LF.ι c - E.LF.ι (jetSeries l (truncateCoeffs l N c))) by abel]
      change (L.vt ^ N).val ≤ Values.vfValueHom (-(E.LF.ι c - E.LF.ι (jetSeries l (truncateCoeffs l N c))))
      rwa [vfValue_neg]
    · rw [ht, centripetal_other_coordinate D _ hj]
      simp only [q, p, fibreJet, Function.update_of_ne hj, sub_self]
      exact L.near_zero N
  obtain ⟨hmem, hvol⟩ := hY.compare L t.val.1 q.1 t.val.2 hNear
  have heq : (q.1, t.val.2) = q := Prod.ext rfl htags.symm
  have hq : q ∈ D.map.image.carrier := heq ▸ hmem.mp t.property
  have htq : (⟨(q.1, t.val.2), hmem.mp t.property⟩ : D.map.image) = ⟨q, hq⟩ := Subtype.ext heq
  exact ⟨hq, (congrArg (gammaMapValue Y.form) htq.symm).trans
    ((hvol t.property (hmem.mp t.property)).symm.trans (hform p))⟩

omit [CharZero (VF M)] in
private theorem fibreJet_backward {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (D : CentripetalData (G := ModelValueGroup M) A)
    (X : ObjOn A) (Y : ObjOn D.map.image)
    (hform : ∀ p, gammaMapValue Y.form (D.bijection p) = gammaMapValue X.form p)
    {l N : ℤ} (hX : L.IsCutoff X.obj l N) (hY : L.IsCutoff Y.obj l N)
    (x : Fin n → VF M) (s : Fin r → RVInfinity M) (a : Fin (N - l).toNat → F)
    (p : A) (hother : ∀ j ≠ D.coordinate, p.val.1 j = x j) (hs : p.val.2 = s)
    (hq : (D.point p.val).1 D.coordinate = E.LF.ι (jetSeries l a))
    (c : LaurentSeries F) (hc : (D.point p.val).1 D.coordinate = p.val.1 D.coordinate + E.LF.ι c) :
    let v := fibreJet E D.coordinate l N x s (a - truncateCoeffs l N c)
    ∃ hv : v ∈ A.carrier, D.core v = D.core p.val ∧
      gammaMapValue X.form ⟨v, hv⟩ = gammaMapValue Y.form (D.bijection p) := by
  intro v
  let q := D.bijection p
  have hqval : q.val = D.point p.val := rfl
  let px : Fin n → VF M := fun j => p.val.1 j
  let qx : Fin n → VF M := fun j => q.val.1 j
  let e : Fin n → VF M := fun j => v.1 j - px j
  have he (j : Fin n) (hj : j ≠ D.coordinate) : e j = 0 := by
    simp only [e, px, v, fibreJet, Function.update_of_ne hj, hother j hj, sub_self]
  have hl : (L.vt ^ l).val ≤ vfValue (E.LF.ι c) :=
    L.offset_bounded E l c _ _ hc (hX.2.1 _ p.property D.coordinate)
      (by rw [← hqval]; exact hY.2.1 _ q.property D.coordinate)
  have hNear (j : Fin n) : (L.vt ^ N).val ≤ vfValue (e j) := by
    by_cases hj : j = D.coordinate
    · subst j
      have hsrc : p.val.1 D.coordinate = E.LF.ι (jetSeries l a) - E.LF.ι c :=
        eq_sub_of_add_eq (hc.symm.trans hq)
      simp only [e, px, v, fibreJet, Function.update_self, jetSeries_sub, map_sub, hsrc]
      rw [show E.LF.ι (jetSeries l a) - E.LF.ι (jetSeries l (truncateCoeffs l N c)) -
        (E.LF.ι (jetSeries l a) - E.LF.ι c) =
        E.LF.ι c - E.LF.ι (jetSeries l (truncateCoeffs l N c)) by abel]
      exact L.truncation_close E l N c hl
    · rw [he j hj]
      exact L.near_zero N
  obtain ⟨hm, hf⟩ := hY.2.2 qx e q.val.2 hNear
  have hout : (qx + e, q.val.2) ∈ D.map.image.carrier := hm.mp q.property
  obtain ⟨hpre, hpoint⟩ := centripetal_perturbation L.S.model00 D p.property e he hout
  have hpre_eq : (px + e, p.val.2) = v := by
    refine Prod.ext ?_ hs
    funext j
    change p.val.1 j + (v.1 j - p.val.1 j) = v.1 j
    abel
  have hv : v ∈ A.carrier := hpre_eq ▸ hpre
  rw [hpre_eq] at hpoint
  have hb : D.core v = D.core p.val := branchTag_injective L.S.model00 (by
    have htags := congrArg (fun w : Mixed M n (1 + r) => w.2 (Fin.castAdd r (0 : Fin 1))) hpoint
    simpa only [hqval, CentripetalData.point, Fin.append_left] using htags)
  have hval : D.bijection ⟨v, hv⟩ = (⟨(qx + e, q.val.2), hout⟩ : D.map.image) :=
    Subtype.ext hpoint
  exact ⟨hv, hb, (hform ⟨v, hv⟩).symm.trans
    ((congrArg (gammaMapValue Y.form) hval).trans (hf q.property hout).symm)⟩

private def readTag {F : Type} {d : ℕ} (w : Fin (d + 1) → F) : F := w (Fin.natAdd d 0)

private def readRow {F : Type} {d : ℕ} (w : Fin (d + 1) → F) : Fin d → F :=
  w ∘ Fin.castAdd 1

variable {L} in
private def tagRV {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (u : F) : RVInfinity M := E.LF.rvtPow 0 * residueRV (E.LF.residueHom u)

omit [CharZero (VF M)] in
set_option maxHeartbeats 1000000 in
private theorem fibreJet_classes {F : Type} [Field F] [CharZero F] [CharZero (AlgebraicClosure F)]
    [Algebra k (AlgebraicClosure F)] (E : L.Ext (AlgebraicClosure F))
    (D : CentripetalData (G := ModelValueGroup M) A) (X : ObjOn A) (Y : ObjOn D.map.image)
    (hform : ∀ p, gammaMapValue Y.form (D.bijection p) = gammaMapValue X.form p)
    {l N : ℤ} (hX : L.IsCutoff X.obj l N) (hY : L.IsCutoff Y.obj l N)
    (x : Fin n → VF M) (s : Fin r → RVInfinity M) (g : Prop) (ω : Γ M)
    (c : Bool → LaurentSeries (AlgebraicClosure F)) (δ : Bool → Fin (N - l).toNat → F)
    (hδ : ∀ b j, algebraMap F (AlgebraicClosure F) (δ b j) = truncateCoeffs l N (c b) j)
    (hoffset : ∀ p : A, p.val.2 = s → (∀ j ≠ D.coordinate, p.val.1 j = x j) →
      (D.point p.val).1 D.coordinate = p.val.1 D.coordinate + E.LF.ι (c (D.core p.val)))
    (S : Set (Aff F (N - l).toNat)) (T : Set (Aff F ((N - l).toNat + 1)))
    (hSc : IsConstructible S) (hTc : IsConstructible T)
    (hS : ∀ a : Fin (N - l).toNat → AlgebraicClosure F, tuplePoint (k := F) a ∈ S ↔
      g ∧ ∃ hp : fibreJet E D.coordinate l N x s a ∈ A.carrier,
        gammaMapValue X.form ⟨_, hp⟩ = ω)
    (hT : ∀ w : Fin ((N - l).toNat + 1) → AlgebraicClosure F, tuplePoint (k := F) w ∈ T ↔
      g ∧ readTag w ≠ 0 ∧
        ∃ hq : fibreJet E D.coordinate l N x
          (Fin.append (fun _ : Fin 1 => tagRV E (readTag w)) s) (readRow w) ∈ D.map.image.carrier,
          gammaMapValue Y.form ⟨_, hq⟩ = ω) :
    K0.consClass (e := false) (⟨(N - l).toNat + 1, T, hTc⟩ : ConsSet F).toPt =
      K0.consClass (⟨(N - l).toNat, S, hSc⟩ : ConsSet F).toPt := by
  classical
  let P := fibreJet E D.coordinate l N x s
  let d := (N - l).toNat
  let F' := AlgebraicClosure F
  let poly (j : Fin d) : MvPolynomial (Fin (d + 1)) F := MvPolynomial.X (Fin.castAdd 1 j) -
    (MvPolynomial.C (δ false j) + (1 - MvPolynomial.X (Fin.natAdd d 0)) *
      MvPolynomial.C ((2 : F)⁻¹) * MvPolynomial.C (δ true j - δ false j))
  let inverse (w : Fin (d + 1) → F') (j : Fin d) := MvPolynomial.aeval w (poly j)
  have hinverse (w : Fin (d + 1) → F') (b : Bool) (hb : readTag w = tagCoefficient b) :
      inverse w = readRow w - truncateCoeffs l N (c b) := by
    funext j
    dsimp only [inverse, poly]
    simp only [map_sub, map_add, map_mul, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      map_inv₀, map_ofNat, Pi.sub_apply]
    change readRow w j - (algebraMap F F' (δ false j) + (1 - readTag w) * (2 : F')⁻¹ *
      (algebraMap F F' (δ true j) - algebraMap F F' (δ false j))) = _
    rw [hb, ← div_eq_mul_inv, branch_interpolation]
    cases b <;> simp [F', hδ]
  have htarget (w : Fin (d + 1) → F') (hw : tuplePoint (k := F) w ∈ T) :
      tuplePoint (k := F) (inverse w) ∈ S ∧ readTag w = tagCoefficient (D.core (P (inverse w))) := by
    obtain ⟨hg, hu, hq, hf⟩ := (hT w).mp hw
    let q := fibreJet E D.coordinate l N x (Fin.append (fun _ : Fin 1 => tagRV E (readTag w)) s)
      (readRow w)
    have hq' : q ∈ D.map.image.carrier := hq
    rw [D.image_carrier] at hq'
    obtain ⟨p₀, hp₀, he⟩ := hq'
    let p : A := ⟨p₀, hp₀⟩
    have hs : p.val.2 = s := by
      funext j
      simpa only [CentripetalData.point, q, fibreJet, Fin.append_right] using
        congrArg (fun z : Mixed M n (1 + r) => z.2 (Fin.natAdd 1 j)) he
    have hother (j : Fin n) (hj : j ≠ D.coordinate) : p.val.1 j = x j := by
      simpa only [centripetal_other_coordinate D _ hj, q, fibreJet, Function.update_of_ne hj] using
        congrArg (fun z : Mixed M n (1 + r) => z.1 j) he
    have hcentral : (D.point p.val).1 D.coordinate = E.LF.ι (jetSeries l (readRow w)) := by
      simpa only [q, fibreJet, Function.update_self] using
        congrArg (fun z : Mixed M n (1 + r) => z.1 D.coordinate) he
    let b := D.core p.val
    have htag : tagRV E (readTag w) = branchTag b := by
      simpa only [CentripetalData.point, q, fibreJet, Fin.append_left, b] using
        (congrArg (fun z : Mixed M n (1 + r) => z.2 (Fin.castAdd r (0 : Fin 1))) he).symm
    have htag' : readTag w = tagCoefficient b := (L.jetTag_eq E 0 _ (by simp) hu b htag).2
    have hv := L.fibreJet_backward E D X Y hform hX hY x s (readRow w) p hother hs hcentral
      (c b) (hoffset p hs hother)
    obtain ⟨hpre, hcore, hvol⟩ := hv
    have hqeq : D.bijection p = (⟨q, hq⟩ : D.map.image) := Subtype.ext he
    have hvol' : gammaMapValue X.form ⟨_, hpre⟩ = ω :=
      hvol.trans ((congrArg (gammaMapValue Y.form) hqeq).trans hf)
    rw [hinverse w b htag']
    exact ⟨(hS _).mpr ⟨hg, hpre, hvol'⟩, htag'.trans (congrArg tagCoefficient hcore.symm)⟩
  let f : {w : Fin (d + 1) → F' // tuplePoint (k := F) w ∈ T} →
      {a : Fin d → F' // tuplePoint (k := F) a ∈ S} :=
    fun w => ⟨inverse w.val, (htarget w.val w.property).1⟩
  have hinj : Function.Injective f := by
    intro v w he
    have hval : inverse v.val = inverse w.val := congrArg Subtype.val he
    let b := D.core (P (inverse w.val))
    have hw := (htarget w.val w.property).2
    have hv := (htarget v.val v.property).2
    rw [hval] at hv
    have hr := (hinverse v.val b hv).symm.trans (hval.trans (hinverse w.val b hw))
    apply Subtype.ext
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact sub_left_injective (congrFun hr i)
    · rw [Fin.eq_zero i]
      exact hv.trans hw.symm
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨hg, hp, hvol⟩ := (hS a.val).mp a.property
    let p : A := ⟨P a.val, hp⟩
    let b := D.core p.val
    have hother (j : Fin n) (hj : j ≠ D.coordinate) : p.val.1 j = x j :=
      Function.update_of_ne hj _ _
    have hc := hoffset p rfl hother
    rw [show p.val.1 D.coordinate = E.LF.ι (jetSeries l a.val) from Function.update_self ..] at hc
    obtain ⟨hq, hf⟩ := L.fibreJet_forward E D X Y hform hX hY x s a.val hp (c b) hc
    let w := Fin.append (a.val + truncateCoeffs l N (c b)) (fun _ : Fin 1 => (tagCoefficient b : F'))
    have hwrow : readRow w = a.val + truncateCoeffs l N (c b) := by funext j; simp [readRow, w]
    have hwtag : readTag w = tagCoefficient b := Fin.append_right _ _ _
    have hw : tuplePoint (k := F) w ∈ T := by
      refine (hT w).mpr ⟨hg, hwtag.symm ▸ tagCoefficient_ne_zero b, ?_⟩
      rw [hwrow, hwtag, show tagRV E (tagCoefficient b) = branchTag b from L.jetTag_value E b]
      exact ⟨hq, hf.trans hvol⟩
    refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
    change inverse w = a.val
    rw [hinverse w b hwtag, hwrow, add_sub_cancel_right]
  exact consClass_eq_of_polynomial_bijection ⟨d + 1, T, hTc⟩ ⟨d, S, hSc⟩ poly
    (Equiv.ofBijective f ⟨hinj, hsurj⟩) (fun _ _ => rfl)

set_option maxHeartbeats 1200000 in
private theorem centripetal_class (D : CentripetalData (G := ModelValueGroup M) A)
    (X : ObjOn A) (Y : ObjOn D.map.image)
    (hform : ∀ p, gammaMapValue Y.form (D.bijection p) = gammaMapValue X.form p)
    {l N : ℤ} (hX : L.IsCutoff X.obj l N) (hY : L.IsCutoff Y.obj l N)
    (γ : Fin r → WithTop ℤ) (w : ℚ) :
    Kι _ false (K0.consClass (L.coeffLocus X.obj l N γ w).toPt) =
      Kι _ false (K0.consClass (L.coeffLocus Y.obj l N (Fin.append (fun _ : Fin 1 => 0) γ) w).toPt) := by
  classical
  let i := D.coordinate
  let d := (N - l).toNat
  let m := Fintype.card (FixedCoordinates i d r)
  let γ' := Fin.append (fun _ : Fin 1 => (0 : WithTop ℤ)) γ
  let C := L.coeffLocus X.obj l N γ w
  let T := L.coeffLocus Y.obj l N γ' w
  let C' := reorder C (sourceOrder i d r)
  let T' := reorder T (targetOrder i d r)
  have hC := class_reorder C (sourceOrder i d r)
  have hT := class_reorder T (targetOrder i d r)
  change Kι _ false (K0.consClass C.toPt) = Kι _ false (K0.consClass T.toPt)
  rw [← hC, ← hT]
  apply class_eq_of_affineFibres C'.carrier T'.carrier C'.isConstructible T'.isConstructible
  intro p
  let F := ResField m p
  let F' := AlgebraicClosure F
  let : CharZero F' := Algebra.charZero_of_charZero F F'
  obtain ⟨E⟩ := L.exists_ext_resField m p
  obtain ⟨E'⟩ := E.LF.exists_ext F' (cardinal_algebraicClosure_le F)
  let Ec : L.Ext F' := E.transForJets E'
  let v (j : Fin m) : F := residueCoordinate p (MvPolynomial.X j)
  let v' (j : Fin m) : F' := algebraMap F F' (v j)
  let z : Fin n → Fin d → F := fixedJets i v
  let ξ : Fin r → F := fixedLabels i v
  let z' : Fin n → Fin d → F' := fixedJets i v'
  let ξ' : Fin r → F' := fixedLabels i v'
  let P := jetPoint E l N γ z ξ
  have hz (j : Fin n) (a : Fin d) : z' j a = algebraMap F F' (z j a) := by
    by_cases hj : j = i <;> simp [z, z', fixedJets, v', hj]
  have hbase : jetPoint Ec l N γ z' ξ' = P := by
    rw [show z' = fun j a => algebraMap F F' (z j a) from funext fun j => funext (hz j)]
    exact E.jetPoint_transForJets E' l N γ z ξ
  have hP (a : Fin d → F') :
      jetPoint Ec l N γ (Function.update z' i a) ξ' = fibreJet Ec i l N P.1 P.2 a := by
    apply Prod.ext
    · funext j
      by_cases hj : j = i
      · subst j
        simp only [jetPoint, fibreJet, Function.update_self, jetSeries]
      · simpa only [jetPoint, fibreJet, Function.update_of_ne hj] using congrFun (congrArg Prod.fst hbase) j
    · change (jetPoint Ec l N γ z' ξ').2 = P.2
      exact congrArg Prod.snd hbase
  have hQ (a : Fin d → F') (b : F') :
      jetPoint Ec l N γ' (Function.update z' i a) (Fin.append (fun _ : Fin 1 => b) ξ') =
        fibreJet Ec i l N P.1 (Fin.append (fun _ : Fin 1 => tagRV Ec b) P.2) a := by
    apply Prod.ext
    · change (jetPoint Ec l N γ (Function.update z' i a) ξ').1 = (fibreJet Ec i l N P.1 P.2 a).1
      exact congrArg Prod.fst (hP a)
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [jetPoint, γ', fibreJet, Fin.append_left, tagRV]
      rfl
    · simpa only [jetPoint, γ', fibreJet, Fin.append_right] using congrFun (congrArg Prod.snd hbase) j
  have hnamed (j : Fin n ⊕ Fin r) : mixedValues P j ∈ E.LF.S.base :=
    E.jetPoint_named_coordinates (fun _ => rfl) l N γ z ξ j
  obtain ⟨c, hc⟩ := L.fibreOffsets E D P.1 P.2
    (fun j _ => hnamed (Sum.inl j)) (fun j => hnamed (Sum.inr j))
  let c' (b : Bool) := (c b).map (algebraMap F F')
  let g := (∀ j, γ j ≠ ⊤ → ξ' j ≠ 0) ∧ (∀ j, γ j = ⊤ → ξ' j = 0)
  have hgs (b : F') :
      ((∀ j, γ' j ≠ ⊤ → Fin.append (fun _ : Fin 1 => b) ξ' j ≠ 0) ∧
        (∀ j, γ' j = ⊤ → Fin.append (fun _ : Fin 1 => b) ξ' j = 0)) ↔ g ∧ b ≠ 0 := by
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
      · simpa only [γ', Fin.append_right] using h₁ (Fin.natAdd 1 j) (by simpa [γ'] using hj)
      · simpa only [γ', Fin.append_right] using h₂ (Fin.natAdd 1 j) (by simpa [γ'] using hj)
      · simpa only [Fin.append_left] using h₁ (Fin.castAdd r (0 : Fin 1)) (by simp [γ'])
    · rintro ⟨⟨h₁, h₂⟩, hb⟩
      exact ⟨fun j => Fin.addCases (fun a => by simpa [γ'] using hb)
        (fun a => by simpa [γ'] using h₁ a) j,
        fun j => Fin.addCases (fun a => by simp [γ']) (fun a => by simpa [γ'] using h₂ a) j⟩
  have hc' (u : A) (hu : u.val.2 = P.2) (hother : ∀ j ≠ i, u.val.1 j = P.1 j) :
      (D.point u.val).1 i = u.val.1 i + Ec.LF.ι (c' (D.core u.val)) := by
    have hm : Ec.LF.ι (c' (D.core u.val)) = E.LF.ι (c (D.core u.val)) := E'.comp _
    rw [hm]
    exact hc u hu hother
  have hδ (b : Bool) (j : Fin d) :
      algebraMap F F' (truncateCoeffs l N (c b) j) = truncateCoeffs l N (c' b) j := by
    simp only [truncateCoeffs, c', HahnSeries.map_coeff] <;> rfl
  let CS := affineFibre C'.carrier C'.isConstructible p
  let TS := affineFibre T'.carrier T'.isConstructible p
  refine (L.fibreJet_classes Ec D X Y hform hX hY P.1 P.2 g (Ec.LF.ratValue w) c'
    (fun b => truncateCoeffs l N (c b)) hδ hc' CS.carrier TS.carrier
    CS.isConstructible TS.isConstructible ?_ ?_).symm
  · intro a
    rw [mem_affineFibre C'.carrier C'.isConstructible p, mem_reorder C (sourceOrder i d r)]
    change tuplePoint (k := k) (Fin.append v' a ∘ sourceOrder i d r) ∈ L.coeffSet X.obj l N γ w ↔ _
    rw [sourceOrder_jetCoords i l N v' a, (L.coeffSet_spec X.obj l N γ w).2 F' Ec, hP]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, h₃⟩, fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩
  · intro u
    have hu : Fin.append (readRow u) (fun _ : Fin 1 => readTag u) = u := by
      funext j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simp only [Fin.append_left, readRow, Function.comp_apply]
      · rw [Fin.append_right, Fin.eq_zero b]
        rfl
    have hvec : Fin.append v' u ∘ targetOrder i d r =
        jetCoords l N (Function.update z' i (readRow u)) (Fin.append (fun _ : Fin 1 => readTag u) ξ') :=
      (congrArg (fun y => Fin.append v' y ∘ targetOrder i d r) hu.symm).trans
        (targetOrder_jetCoords i l N v' (readRow u) (fun _ => readTag u))
    rw [mem_affineFibre T'.carrier T'.isConstructible p, mem_reorder T (targetOrder i d r)]
    change tuplePoint (k := k) (Fin.append v' u ∘ targetOrder i d r) ∈ L.coeffSet Y.obj l N γ' w ↔ _
    rw [hvec, (L.coeffSet_spec Y.obj l N γ' w).2 F' Ec, hQ]
    exact ⟨fun ⟨ha, hb, h⟩ => ⟨((hgs _).mp ⟨ha, hb⟩).1, ((hgs _).mp ⟨ha, hb⟩).2, h⟩,
      fun ⟨ha, hb, h⟩ => ⟨((hgs _).mpr ⟨ha, hb⟩).1, ((hgs _).mpr ⟨ha, hb⟩).2, h⟩⟩

/-- A centripetal step preserves the jet sum by translation on the fibres over the fixed
coefficients and retained RV labels. -/
theorem preservesJetSum_centripetal (D : CentripetalData (G := ModelValueGroup M) A) :
    L.PreservesJetSum D.bijection := by
  apply L.preservesJetSum_of_common_cutoff
  intro X Y hform l N hX hY
  exact L.jetSumCore_centripetal_of_matching_orders D X Y l N
    (fun γ w => L.centripetal_class D X Y hform hX hY γ w)

end LaurentSetting

end SpecializingHK.PaperIII.Section4
