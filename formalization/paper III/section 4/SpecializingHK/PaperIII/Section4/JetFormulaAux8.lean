import SpecializingHK.PaperIII.Section4.JetFormulaAux2
import SpecializingHK.PaperIII.Section4.JetFormulaAux6
import SpecializingHK.PaperIII.Section4.FibreDetectionAux4

/-! Regularization adds leading coefficients to the jet loci without changing their classes. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language AlgebraicGeometry CategoryTheory Topology
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondTransport
open FourierSection2

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

private def regProjection (m n r : ℕ) : Fin (m + r) ↪ Fin (m + (n + r)) where
  toFun := Fin.addCases (Fin.castAdd (n + r)) (Fin.natAdd m ∘ Fin.natAdd n)
  inj' := by
    intro a b hab
    revert hab
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;>
      simp only [Fin.addCases_left, Fin.addCases_right, Function.comp_apply]
    · exact fun h => congrArg (Fin.castAdd r) (Fin.ext (congrArg (fun i : Fin (m + (n + r)) => i.val) h))
    · intro h
      have hv := congrArg Fin.val h
      have ha := a.isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    · intro h
      have hv := congrArg Fin.val h
      have hb := b.isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    · intro h
      apply congrArg (Fin.natAdd m)
      apply Fin.ext
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd] at hv
      omega

private theorem regProjection_jetCoords {F : Type} {n r : ℕ} (l N : ℤ)
    (z : Fin n → Fin (N-l).toNat → F) (ξ : Fin (n+r) → F) :
    jetCoords l N z ξ ∘ regProjection (n * (N-l).toNat) n r =
      jetCoords l N z (ξ ∘ Fin.natAdd n) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [jetCoords, regProjection]
  · simp [jetCoords, regProjection]

private theorem jetCoords_read {F : Type} {n r : ℕ} (l N : ℤ)
    (v : Fin (n * (N-l).toNat + r) → F) :
    jetCoords l N
      (fun (i : Fin n) (j : Fin (N-l).toNat) => v (Fin.castAdd r (finProdFinEquiv (i,j))))
      (v ∘ Fin.natAdd (n * (N-l).toNat)) = v := by
  simpa only [jetCoords, Prod.eta, Equiv.apply_symm_apply, Function.comp_def] using Fin.append_castAdd_natAdd (f := v)

private def regLeadPoly {k : Type} [Field k] {n r : ℕ} (l N : ℤ)
    (α : WithTop ℤ) (i : Fin n) : MvPolynomial (Fin (n * (N-l).toNat + r)) k :=
  ∑ j : Fin (N-l).toNat, if ((l + (j : ℕ) : ℤ) : WithTop ℤ) = α then
    MvPolynomial.X (Fin.castAdd r (finProdFinEquiv (i,j))) else 0

private theorem regLeadPoly_eval {k F : Type} [Field k] [Field F] [Algebra k F] {n r : ℕ}
    (l N : ℤ) (j : ℤ) (i : Fin n) (z : Fin n → Fin (N-l).toNat → F) (ξ : Fin r → F) :
    MvPolynomial.aeval (jetCoords l N z ξ) (regLeadPoly (k := k) l N j i) =
      (jetSeries l (z i)).coeff j := by
  classical
  rw [regLeadPoly, map_sum, jetSeries, HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : (l + (b : ℕ) : ℤ) = j
  · rw [ite_eq_left (congrArg (fun j : ℤ => (j : WithTop ℤ)) h), MvPolynomial.aeval_X]
    simp only [jetCoords, Fin.append_left, Equiv.symm_apply_apply, h]
    simp
  · rw [ite_eq_right (fun e => h (WithTop.coe_injective e)), map_zero,
      HahnSeries.coeff_single_of_ne (Ne.symm h)]

private def regPolynomial {k : Type} [Field k] {n r : ℕ} (l N : ℤ)
    (α : Fin n → WithTop ℤ) :
    Fin (n * (N-l).toNat + (n+r)) → MvPolynomial (Fin (n * (N-l).toNat + r)) k :=
  Fin.addCases (fun j => MvPolynomial.X (Fin.castAdd r j))
    (Fin.addCases (fun i => regLeadPoly l N (α i) i)
      (fun i => MvPolynomial.X (Fin.natAdd (n * (N-l).toNat) i)))

private theorem regPolynomial_eval {k F : Type} [Field k] [Field F] [Algebra k F] {n r : ℕ}
    (l N : ℤ) (α : Fin n → WithTop ℤ) (z : Fin n → Fin (N-l).toNat → F) (ξ : Fin r → F) :
    (fun j => MvPolynomial.aeval (jetCoords l N z ξ) (regPolynomial (k := k) l N α j)) =
      jetCoords l N z (Fin.append (fun i =>
        MvPolynomial.aeval (jetCoords l N z ξ) (regLeadPoly (k := k) l N (α i) i)) ξ) := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · simp [regPolynomial, jetCoords]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · simp only [regPolynomial, Fin.addCases_right, Fin.addCases_left, jetCoords, Fin.append_right,
        Fin.append_left]
    · simp [regPolynomial, jetCoords]

private theorem polynomialPreimage_tuplePoint {k F : Type} [Field k] [Field F] [Algebra k F]
    {m n : ℕ} (p : Fin n → MvPolynomial (Fin m) k) (v : Fin m → F) :
    (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval p).toRingHom)) (tuplePoint (k := k) v) =
      tuplePoint (k := k) (fun i => MvPolynomial.aeval v (p i)) := by
  simpa only [MvPolynomial.aeval_X] using
    specMap_algHom_tuplePoint (k := k) (MvPolynomial.aeval p) v


variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

omit [CharZero (VF M)] in
private theorem jetRV_eq_leading {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) (a : LaurentSeries F) (α : WithTop ℤ) (ξ : F)
    (hξ : α ≠ ⊤ → ξ ≠ 0) (hξ' : α = ⊤ → ξ = 0) :
    CanonicalRV.encodedRv (E.LF.ι a) =
        E.LF.rvtPow α * residueRV (E.LF.residueHom ξ) ↔
      a.orderTop = α ∧ ξ = a.leadingCoeff := by
  cases α using WithTop.recTopCoe with
  | top =>
    have hξ₀ := hξ' rfl
    change CanonicalRV.encodedRv (E.LF.ι a) = 0 * _ ↔ _
    rw [zero_mul, HahnSeries.orderTop_eq_top]
    constructor
    · intro h
      have ha : a = 0 := (map_eq_zero_iff E.LF.ι E.LF.ι.injective).mp
        ((CanonicalRV.encodedRv_zero_iff _).mp (by
          simpa only [CanonicalRV.encodedRv, RVOperations.zero_val] using congrArg Subtype.val h))
      simp [ha, hξ₀]
    · rintro ⟨rfl, _⟩
      change RVOperations.rvHom (E.LF.ι 0) = 0
      simp
  | coe j =>
    have hc := hξ WithTop.coe_ne_top
    rw [show E.LF.rvtPow (j : WithTop ℤ) = CanonicalRV.encodedRv E.LF.t ^ j from rfl,
      E.LF.encodedRv_ι_eq_monomial_iff a j hc]
    exact and_congr_right fun h => by
      have hne : a.orderTop ≠ ⊤ := h.trans_ne WithTop.coe_ne_top
      have he : a.coeff j = a.leadingCoeff := by
        simpa only [h, WithTop.untop_coe] using HahnSeries.coeff_untop_eq_leadingCoeff hne
      rw [← he]
      exact eq_comm

omit [CharZero k] in
private theorem leadingCoeff_eq_regLeadPoly {F : Type} [Field F] [Algebra k F] {n r : ℕ}
    (l N : ℤ) (i : Fin n) (z : Fin n → Fin (N-l).toNat → F) (ξ : Fin r → F) :
    MvPolynomial.aeval (jetCoords l N z ξ)
        (regLeadPoly (k := k) l N (jetSeries l (z i)).orderTop i) =
      (jetSeries l (z i)).leadingCoeff := by
  classical
  cases hα : (jetSeries l (z i)).orderTop using WithTop.recTopCoe with
  | top =>
    rw [HahnSeries.orderTop_eq_top] at hα
    simp [regLeadPoly, hα]
  | coe j =>
    rw [regLeadPoly_eval]
    have hne : (jetSeries l (z i)).orderTop ≠ ⊤ := hα.trans_ne WithTop.coe_ne_top
    have he := HahnSeries.coeff_untop_eq_leadingCoeff hne
    simpa only [hα, WithTop.untop_coe] using he

variable {n r : ℕ}
variable {A : DefSet (rawMixedSpace (M := M) n r) (L.S.base : Set M)}

private theorem regularized_coeffSet_iff
    (X : ObjOn A) (Y : ObjOn (regularizeMap A).image)
    (hform : ∀ p, gammaMapValue Y.form (regularization A p) = gammaMapValue X.form p)
    {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (l N : ℤ) (δ : Fin (n+r) → WithTop ℤ) (w : ℚ)
    (z : Fin n → Fin (N-l).toNat → F) (ξ : Fin (n+r) → F) :
    tuplePoint (k := k) (jetCoords l N z ξ) ∈ L.coeffSet Y.obj l N δ w ↔
      tuplePoint (k := k) (jetCoords l N z (ξ ∘ Fin.natAdd n)) ∈
        L.coeffSet X.obj l N (δ ∘ Fin.natAdd n) w ∧
      (∀ i : Fin n, (jetSeries l (z i)).orderTop = δ (Fin.castAdd r i) ∧
        ξ (Fin.castAdd r i) = (jetSeries l (z i)).leadingCoeff) := by
  let p := jetPoint E l N (δ ∘ Fin.natAdd n) z (ξ ∘ Fin.natAdd n)
  let q := jetPoint E l N δ z ξ
  have hpq (i : Fin r) : p.2 i = q.2 (Fin.natAdd n i) := rfl
  have hfield : p.1 = q.1 := rfl
  have hhead (i : Fin n) (hn : δ (Fin.castAdd r i) ≠ ⊤ → ξ (Fin.castAdd r i) ≠ 0)
      (hz : δ (Fin.castAdd r i) = ⊤ → ξ (Fin.castAdd r i) = 0) :
      (regularize p).2 (Fin.castAdd r i) = q.2 (Fin.castAdd r i) ↔
        (jetSeries l (z i)).orderTop = δ (Fin.castAdd r i) ∧
          ξ (Fin.castAdd r i) = (jetSeries l (z i)).leadingCoeff := by
    rw [show (regularize p).2 (Fin.castAdd r i) =
      CanonicalRV.encodedRv (E.LF.ι (jetSeries l (z i))) from Fin.append_left _ _ _]
    exact L.jetRV_eq_leading E (jetSeries l (z i)) _ _ hn hz
  rw [(L.coeffSet_spec Y.obj l N δ w).2 F E z ξ,
    (L.coeffSet_spec X.obj l N (δ ∘ Fin.natAdd n) w).2 F E z (ξ ∘ Fin.natAdd n)]
  change ((∀ i, δ i ≠ ⊤ → ξ i ≠ 0) ∧ (∀ i, δ i = ⊤ → ξ i = 0) ∧
    ∃ hq : q ∈ (regularizeMap A).image.carrier, gammaMapValue Y.form ⟨q, hq⟩ = E.LF.ratValue w) ↔
    ((∀ i, δ (Fin.natAdd n i) ≠ ⊤ → ξ (Fin.natAdd n i) ≠ 0) ∧
    (∀ i, δ (Fin.natAdd n i) = ⊤ → ξ (Fin.natAdd n i) = 0) ∧
    ∃ hp : p ∈ A.carrier, gammaMapValue X.form ⟨p, hp⟩ = E.LF.ratValue w) ∧ _
  constructor
  · rintro ⟨hneq, hzero, hq, hw⟩
    obtain ⟨p', h'⟩ := (regularization_bijective A).surjective ⟨q, hq⟩
    have he := congrArg Subtype.val h'
    change regularize p'.val = q at he
    have hpp' : p'.val = p := by
      apply Prod.ext
      · exact (congrArg Prod.fst he).trans hfield.symm
      · funext i
        rw [hpq]
        simpa only [regularize, Fin.append_right] using
          congrArg (fun q : Mixed M n (n+r) => q.2 (Fin.natAdd n i)) he
    refine ⟨⟨fun i => hneq _, fun i => hzero _, hpp' ▸ p'.property, ?_⟩, ?_⟩
    · change gammaMapValue X.form (⟨p, hpp' ▸ p'.property⟩ : A) = E.LF.ratValue w
      rw [show (⟨p, hpp' ▸ p'.property⟩ : A) = p' from Subtype.ext hpp'.symm,
        ← hform p', h']
      exact hw
    · intro i
      exact (hhead i (hneq _) (hzero _)).mp
        (congrArg (fun q : Mixed M n (n+r) => q.2 (Fin.castAdd r i)) (hpp' ▸ he))
  · rintro ⟨⟨hne, hz, hp, hw⟩, hα⟩
    have hneq (i : Fin (n+r)) : δ i ≠ ⊤ → ξ i ≠ 0 := by
      refine Fin.addCases (fun i hi => ?_) hne i
      have ho := (hα i).1
      have ha := HahnSeries.orderTop_ne_top.mp (ho.trans_ne hi)
      rw [(hα i).2]
      exact HahnSeries.leadingCoeff_ne_zero.mpr ha
    have hzero (i : Fin (n+r)) : δ i = ⊤ → ξ i = 0 := by
      refine Fin.addCases (fun i hi => ?_) hz i
      have ha := HahnSeries.orderTop_eq_top.mp ((hα i).1.trans hi)
      rw [(hα i).2, ha, HahnSeries.leadingCoeff_zero]
    have he : regularize p = q := by
      refine Prod.ext hfield (funext fun i => ?_)
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact (hhead i (hneq _) (hzero _)).mpr (hα i)
      · simpa only [regularize, Fin.append_right] using hpq i
    let u : A := ⟨p, hp⟩
    let v := regularization A u
    have hv : v.val = q := he
    refine ⟨hneq, hzero, hv ▸ v.property, ?_⟩
    rw [show (⟨q, hv ▸ v.property⟩ : (regularizeMap A).image) = v from Subtype.ext hv.symm]
    exact (hform u).trans hw


omit [CharZero k] in
private theorem regProjected_expanded (l N : ℤ) (α : Fin n → WithTop ℤ)
    (v : Fin (n * (N-l).toNat + r) → AlgebraicClosure k) :
    (fun j => MvPolynomial.aeval v (regPolynomial (k := k) l N α j)) ∘
      regProjection (n * (N-l).toNat) n r = v := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp [regProjection, regPolynomial]
  · simp [regProjection, regPolynomial]

private def regPiece (Y : ObjOn (regularizeMap A).image) (l N : ℤ)
    (δ : Fin (n+r) → WithTop ℤ) (w : ℚ) : ConsSet k :=
  let p := regPolynomial (k := k) (r := r) l N (δ ∘ Fin.castAdd r)
  ⟨n * (N-l).toNat + r,
    (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval p).toRingHom)) ⁻¹' L.coeffSet Y.obj l N δ w,
    isConstructible_preimage_specMap _ (L.coeffSet_spec Y.obj l N δ w).1⟩

private theorem regPiece_mem (Y : ObjOn (regularizeMap A).image) (l N : ℤ)
    (δ : Fin (n+r) → WithTop ℤ) (w : ℚ) (v : Fin (n * (N-l).toNat + r) → AlgebraicClosure k) :
    tuplePoint (k := k) v ∈ (L.regPiece Y l N δ w).carrier ↔
      tuplePoint (k := k) (fun j => MvPolynomial.aeval v
        (regPolynomial (k := k) l N (δ ∘ Fin.castAdd r) j)) ∈ L.coeffSet Y.obj l N δ w := by
  simp only [regPiece, Set.mem_preimage]
  exact Iff.of_eq (congrArg (fun x => x ∈ L.coeffSet Y.obj l N δ w)
    (polynomialPreimage_tuplePoint (regPolynomial (k := k) (r := r) l N (δ ∘ Fin.castAdd r)) v))

private theorem regPiece_spec (X : ObjOn A) (Y : ObjOn (regularizeMap A).image)
    (hform : ∀ p, gammaMapValue Y.form (regularization A p) = gammaMapValue X.form p)
    (l N : ℤ) (δ : Fin (n+r) → WithTop ℤ) (w : ℚ)
    (z : Fin n → Fin (N-l).toNat → AlgebraicClosure k) (ξ : Fin r → AlgebraicClosure k) :
    tuplePoint (k := k) (jetCoords l N z ξ) ∈ (L.regPiece Y l N δ w).carrier ↔
      tuplePoint (k := k) (jetCoords l N z ξ) ∈ L.coeffSet X.obj l N (δ ∘ Fin.natAdd n) w ∧
      ∀ i : Fin n, (jetSeries l (z i)).orderTop = δ (Fin.castAdd r i) := by
  rw [L.regPiece_mem, regPolynomial_eval,
    L.regularized_coeffSet_iff X Y hform (Ext.algebraicClosure (L := L))]
  simp only [Function.comp_def, Fin.append_right, Fin.append_left]
  refine and_congr_right fun _ => ⟨fun h i => (h i).1, fun h i => ⟨h i, ?_⟩⟩
  rw [← h i, leadingCoeff_eq_regLeadPoly]

set_option maxHeartbeats 700000 in
private theorem regPiece_class (X : ObjOn A) (Y : ObjOn (regularizeMap A).image)
    (hform : ∀ p, gammaMapValue Y.form (regularization A p) = gammaMapValue X.form p)
    (l N : ℤ) (δ : Fin (n+r) → WithTop ℤ) (w : ℚ) :
    (K0.consClass (L.coeffLocus Y.obj l N δ w).toPt : K0Var (ConsSet.pt k)) =
      K0.consClass (L.regPiece Y l N δ w).toPt := by
  let D := L.coeffLocus Y.obj l N δ w
  let C := L.regPiece Y l N δ w
  let e := regProjection (n * (N-l).toNat) n r
  let p := regPolynomial (k := k) (r := r) l N (δ ∘ Fin.castAdd r)
  apply consClass_eq_of_graph C D e p
  intro v
  change tuplePoint (k := k) v ∈ L.coeffSet Y.obj l N δ w ↔
    tuplePoint (k := k) (v ∘ e) ∈ C.carrier ∧
      ∀ j ∉ Set.range e, v j = MvPolynomial.aeval (v ∘ e) (p j)
  constructor
  · intro hv
    let z (i : Fin n) (j : Fin (N-l).toNat) :=
      v (Fin.castAdd (n+r) (finProdFinEquiv (i,j)))
    let ξ : Fin (n+r) → AlgebraicClosure k := v ∘ Fin.natAdd (n * (N-l).toNat)
    have hvz : jetCoords l N z ξ = v := jetCoords_read l N v
    have he : v ∘ e = jetCoords l N z (ξ ∘ Fin.natAdd n) :=
      hvz ▸ regProjection_jetCoords l N z ξ
    have hα := ((L.regularized_coeffSet_iff X Y hform (Ext.algebraicClosure (L := L))
      l N δ w z ξ).mp (hvz.symm ▸ hv)).2
    have hp : (fun j => MvPolynomial.aeval (v ∘ e) (p j)) = v := by
      rw [he, show p = regPolynomial l N (δ ∘ Fin.castAdd r) from rfl, regPolynomial_eval, ← hvz]
      congr 1
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        change MvPolynomial.aeval (jetCoords l N z (ξ ∘ Fin.natAdd n))
          (regLeadPoly (k := k) l N (δ (Fin.castAdd r i)) i) = ξ (Fin.castAdd r i)
        rw [← (hα i).1, leadingCoeff_eq_regLeadPoly, (hα i).2]
      · simp
    exact ⟨(L.regPiece_mem Y l N δ w _).mpr (hp.symm ▸ hv),
      fun j _ => (congrFun hp j).symm⟩
  · rintro ⟨hv, he⟩
    have hp : (fun j => MvPolynomial.aeval (v ∘ e) (p j)) = v := by
      funext j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        exact congrFun (regProjected_expanded l N (δ ∘ Fin.castAdd r) (v ∘ e)) i
      · exact (he j hj).symm
    have h := (L.regPiece_mem Y l N δ w _).mp hv
    exact hp ▸ h


/-- The classes of a finite constructible partition sum to the class of its union.
It suffices to check that the sets partition the geometric points. -/
theorem consClass_eq_sum_of_geo_partition
    (C : ConsSet k) {I : Type} [Fintype I] (S : I → Set (Aff k C.dim))
    (hS : ∀ i, IsConstructible (S i))
    (hsub : ∀ i (v : Fin C.dim → AlgebraicClosure k),
      tuplePoint (k := k) v ∈ S i → tuplePoint (k := k) v ∈ C.carrier)
    (hpart : ∀ v : Fin C.dim → AlgebraicClosure k,
      tuplePoint (k := k) v ∈ C.carrier ↔ ∃! i, tuplePoint (k := k) v ∈ S i) :
    (K0.consClass C.toPt : K0Var (ConsSet.pt k)) =
      ∑ i, K0.consClass (⟨C.dim, S i, hS i⟩ : ConsSet k).toPt := by
  obtain ⟨hsub', hpart'⟩ := constructible_partition_of_tuplePoints
    (k := k) (𝕂 := AlgebraicClosure k) C.isConstructible hS hsub hpart
  have h := K0.sum_indicator (e := false) C S hS hsub' hpart'
  change K0.push (e := false) C.toPt 1 = _
  rw [← h, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let B : ConsSet k := ⟨C.dim, S i, hS i⟩
  let σ : ConsSet.Hom B C := ⟨𝟙 _, Category.id_comp _, hsub' i⟩
  change K0.push C.toPt (K0.push σ 1) = K0.push B.toPt 1
  rw [← K0.push_comp]
  have he : σ.comp C.toPt = B.toPt := by
    change (⟨𝟙 _ ≫ C.toPt.hom, _, _⟩ : ConsSet.Hom B (ConsSet.pt k)) =
      ⟨B.toPt.hom, _, _⟩
    congr 1
  rw [he]

private theorem regPiece_partition (X : ObjOn A) (Y : ObjOn (regularizeMap A).image)
    (hform : ∀ p, gammaMapValue Y.form (regularization A p) = gammaMapValue X.form p)
    (l N : ℤ) (γ : Fin r → WithTop ℤ) (w : ℚ)
    (T : Finset (Fin (n+r) → WithTop ℤ))
    [DecidableEq (Fin r → WithTop ℤ)]
    (hT : ∀ δ, (L.coeffLocus Y.obj l N δ w).carrier.Nonempty → δ ∈ T)
    (v : Fin (n * (N-l).toNat + r) → AlgebraicClosure k) :
    tuplePoint (k := k) v ∈ L.coeffSet X.obj l N γ w ↔
      ∃! i : {δ // δ ∈ T.filter (fun δ => δ ∘ Fin.natAdd n = γ)},
        tuplePoint (k := k) v ∈ (L.regPiece Y l N i.val w).carrier := by
  classical
  let z (i : Fin n) (j : Fin (N-l).toNat) := v (Fin.castAdd r (finProdFinEquiv (i,j)))
  let ξ : Fin r → AlgebraicClosure k := v ∘ Fin.natAdd (n * (N-l).toNat)
  have hv : jetCoords l N z ξ = v := jetCoords_read l N v
  let δ : Fin (n+r) → WithTop ℤ := Fin.append (fun i => (jetSeries l (z i)).orderTop) γ
  have htail : δ ∘ Fin.natAdd n = γ := by funext i; simp [δ]
  have hhead : ∀ i : Fin n, (jetSeries l (z i)).orderTop = δ (Fin.castAdd r i) := by
    intro i
    simp [δ]
  constructor
  · intro hx
    have hp : tuplePoint (k := k) v ∈ (L.regPiece Y l N δ w).carrier := by
      rw [← hv, L.regPiece_spec X Y hform, htail]
      exact ⟨hv.symm ▸ hx, hhead⟩
    have hn : (L.coeffLocus Y.obj l N δ w).carrier.Nonempty :=
      ⟨_, (L.regPiece_mem Y l N δ w v).mp hp⟩
    let i₀ : {i // i ∈ T.filter (fun i => i ∘ Fin.natAdd n = γ)} :=
      ⟨δ, Finset.mem_filter.mpr ⟨hT δ hn, htail⟩⟩
    refine ⟨i₀, hp, fun i hi => Subtype.ext ?_⟩
    have hi' := (L.regPiece_spec X Y hform l N i.val w z ξ).mp (hv.symm ▸ hi)
    have hit := (Finset.mem_filter.mp i.property).2
    change i.val = δ
    funext a
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · exact (hi'.2 j).symm.trans (hhead j)
    · exact (congrFun hit j).trans (congrFun htail j).symm
  · rintro ⟨i, hi, _⟩
    have hi' := (L.regPiece_spec X Y hform l N i.val w z ξ).mp (hv.symm ▸ hi)
    rw [(Finset.mem_filter.mp i.property).2, hv] at hi'
    exact hi'.1

set_option maxHeartbeats 700000 in
private theorem regularization_coeffClass (X : ObjOn A) (Y : ObjOn (regularizeMap A).image)
    (hform : ∀ p, gammaMapValue Y.form (regularization A p) = gammaMapValue X.form p)
    (l N : ℤ) (w : ℚ) :
    L.coeffClass X.obj l N w = L.coeffClass Y.obj l N w := by
  classical
  have hfin : {δ : Fin (n+r) → WithTop ℤ |
      (L.coeffLocus Y.obj l N δ w).carrier.Nonempty}.Finite :=
    (L.coeffLocus_finite Y.obj l N).preimage_embedding
      ⟨fun δ => (δ, w), fun _ _ h => congrArg Prod.fst h⟩
  let T := hfin.toFinset
  let tail (δ : Fin (n+r) → WithTop ℤ) := δ ∘ Fin.natAdd n
  have hT (δ) (hδ : (L.coeffLocus Y.obj l N δ w).carrier.Nonempty) : δ ∈ T :=
    hfin.mem_toFinset.mpr hδ
  have hsrc (γ : Fin r → WithTop ℤ) (hγ : (L.coeffLocus X.obj l N γ w).carrier.Nonempty) :
      γ ∈ T.image tail := by
    obtain ⟨z, ξ, h⟩ := (L.coeffLocus_nonempty_iff X.obj l N γ w).mp hγ
    have hx := ((L.coeffSet_spec X.obj l N γ w).2 (AlgebraicClosure k)
      (Ext.algebraicClosure (L := L)) z ξ).mpr h
    obtain ⟨δ, _, _⟩ := (L.regPiece_partition X Y hform l N γ w T hT _).mp hx
    have hi := Finset.mem_filter.mp δ.property
    exact Finset.mem_image.mpr ⟨δ.val, hi.1, hi.2⟩
  let a (γ : Fin r → WithTop ℤ) : K0Var (ConsSet.pt k) :=
    K0.consClass (L.coeffLocus X.obj l N γ w).toPt
  let b (δ : Fin (n+r) → WithTop ℤ) : K0Var (ConsSet.pt k) :=
    K0.consClass (L.coeffLocus Y.obj l N δ w).toPt
  change (∑ᶠ γ, a γ) = ∑ᶠ δ, b δ
  rw [finsum_eq_finsetSum_of_support_subset a (s := T.image tail) (fun γ hγ => by
    apply hsrc
    by_contra he
    exact hγ (L.coeffLocus_class_zero X.obj l N γ w he)),
    finsum_eq_finsetSum_of_support_subset b (s := T) (fun δ hδ => by
      apply hT
      by_contra he
      exact hδ (L.coeffLocus_class_zero Y.obj l N δ w he))]
  rw [← Finset.sum_fiberwise_of_maps_to (g := tail) (fun δ hδ =>
    Finset.mem_image_of_mem _ hδ)]
  apply Finset.sum_congr rfl
  intro γ _
  let Tγ := T.filter (fun δ => tail δ = γ)
  let C := L.coeffLocus X.obj l N γ w
  change K0.consClass C.toPt = ∑ δ ∈ Tγ, (K0.consClass (L.coeffLocus Y.obj l N δ w).toPt :
    K0Var (ConsSet.pt k))
  rw [← Finset.sum_coe_sort Tγ]
  calc
    _ = ∑ δ : Tγ, K0.consClass (L.regPiece Y l N δ.val w).toPt := by
      apply consClass_eq_sum_of_geo_partition C (fun δ : Tγ => (L.regPiece Y l N δ.val w).carrier)
        (fun δ => (L.regPiece Y l N δ.val w).isConstructible)
      · intro δ v hv
        let z (i : Fin n) (j : Fin (N-l).toNat) := v (Fin.castAdd r (finProdFinEquiv (i,j)))
        let ξ : Fin r → AlgebraicClosure k := v ∘ Fin.natAdd (n * (N-l).toNat)
        have he : jetCoords l N z ξ = v := jetCoords_read l N v
        have ht : δ.val ∘ Fin.natAdd n = γ := (Finset.mem_filter.mp δ.property).2
        have hx := ((L.regPiece_spec X Y hform l N δ.val w z ξ).mp (he.symm ▸ hv)).1
        rwa [he, ht] at hx
      · exact L.regPiece_partition X Y hform l N γ w T hT
    _ = _ := Finset.sum_congr rfl (fun δ _ => (L.regPiece_class X Y hform l N δ.val w).symm)

/-- Regularization preserves the jet sum. On each stratum it appends
the leading coefficients prescribed by the orders of the valued-field coordinates. -/
theorem preservesJetSum_regularization (A : DefSet (rawMixedSpace (M := M) n r) (L.S.base : Set M)) :
    L.PreservesJetSum (regularization A) := by
  apply L.preservesJetSum_of_common_cutoff
  intro X Y hform l N _ _
  simp only [jetSumCore, L.regularization_coeffClass X Y hform]

end SpecializingHK.PaperIII.Section4.LaurentSetting
