import SpecializingHK.PaperIII.Section4.JetFormulaAux1
import SpecializingHK.PaperIII.Section4.JetFormulaAux4

/-! Passage from elementary jet comparisons to special covariant chains. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language AlgebraicGeometry
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section4
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section5
open DiamondIntegral.Section2 DiamondIntegral.Section6
open DiamondIntegral.Section6.DiamondCategory DiamondIntegral.Section6.DiamondSurjectivity
open DiamondIntegral.Section6.DiamondLift
open DiamondIntegral.Section6.DiamondTransport
open FourierSection2

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)
variable {n r s : ℕ}
variable {A : DefSet (rawMixedSpace (M := M) n r) (L.S.base : Set M)}
variable {B : DefSet (rawMixedSpace (M := M) n s) (L.S.base : Set M)}

private theorem coeffSet_eq_of_forms (X Y : ObjOn A)
    (hform : ∀ p, gammaMapValue X.form p = gammaMapValue Y.form p)
    (l N : ℤ) (γ : Fin r → WithTop ℤ) (w : ℚ) :
    L.coeffSet X.obj l N γ w = L.coeffSet Y.obj l N γ w := by
  let E := Ext.algebraicClosure (L := L)
  have hX := L.coeffSet_spec X.obj l N γ w
  have hY := L.coeffSet_spec Y.obj l N γ w
  apply constructible_eq_of_points (k := k) (𝕂 := AlgebraicClosure k)
    (A := MvPolynomial (Fin (n * (N - l).toNat + r)) k) _ _ hX.1 hY.1
  intro φ
  let q (i : Fin (n * (N - l).toNat + r)) := φ (MvPolynomial.X i)
  let z (i : Fin n) (j : Fin (N - l).toNat) := q (Fin.castAdd r (finProdFinEquiv (i, j)))
  let ξ (i : Fin r) := q (Fin.natAdd (n * (N - l).toNat) i)
  have hcoords : jetCoords l N z ξ = q := by
    simpa only [jetCoords, z, ξ, Prod.eta, Equiv.apply_symm_apply] using
      (Fin.append_castAdd_natAdd (f := q))
  rw [← tuplePoint_algHom φ]
  change tuplePoint q ∈ L.coeffSet X.obj l N γ w ↔ tuplePoint q ∈ L.coeffSet Y.obj l N γ w
  rw [← hcoords, hX.2 (AlgebraicClosure k) E z ξ, hY.2 (AlgebraicClosure k) E z ξ]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  refine exists_congr (fun hp => ?_)
  let p : A := ⟨jetPoint E l N γ z ξ, hp⟩
  exact ⟨fun he => (hform p).symm.trans he, fun he => (hform p).trans he⟩

private theorem jetSumCore_eq_of_forms (X Y : ObjOn A)
    (hform : ∀ p, gammaMapValue X.form p = gammaMapValue Y.form p) (l N : ℤ) :
    L.jetSumCore X.obj l N = L.jetSumCore Y.obj l N := by
  have hclass (w : ℚ) : L.coeffClass X.obj l N w = L.coeffClass Y.obj l N w := by
    unfold coeffClass
    apply finsum_congr
    intro γ
    apply congrArg (fun D : ConsSet k => K0.consClass D.toPt)
    unfold coeffLocus
    congr 1
    exact L.coeffSet_eq_of_forms X Y hform l N γ w
  simp only [jetSumCore, hclass]

omit [CharZero (VF M)] in
private theorem cutoff_of_forms (X Y : ObjOn A)
    (hform : ∀ p, gammaMapValue X.form p = gammaMapValue Y.form p)
    {l N : ℤ} (h : L.IsCutoff X.obj l N) : L.IsCutoff Y.obj l N := by
  refine ⟨h.1, h.2.1, fun x y z hy => ⟨(h.2.2 x y z hy).1, fun hx hxy => ?_⟩⟩
  exact (hform ⟨_, hx⟩).symm.trans (((h.2.2 x y z hy).2 hx hxy).trans (hform ⟨_, hxy⟩))

/-- A map preserves the jet sum when its source and target structures have transported forms
and their jet sums agree at every choice of cutoffs. -/
def PreservesJetSum (f : Map A B) : Prop :=
  ∀ (X : ObjOn A) (Y : ObjOn B),
    (∀ p, gammaMapValue Y.form (f p) = gammaMapValue X.form p) →
    ∀ {l N l' N' : ℤ}, L.IsCutoff X.obj l N → L.IsCutoff Y.obj l' N' →
      L.jetSumCore X.obj l N = L.jetSumCore Y.obj l' N'

/-- A comparison at common cutoffs proves invariance at any cutoffs of the two objects. -/
theorem preservesJetSum_of_common_cutoff {f : Map A B}
    (h : ∀ (X : ObjOn A) (Y : ObjOn B),
      (∀ p, gammaMapValue Y.form (f p) = gammaMapValue X.form p) →
      ∀ {l N : ℤ}, L.IsCutoff X.obj l N → L.IsCutoff Y.obj l N →
        L.jetSumCore X.obj l N = L.jetSumCore Y.obj l N) : L.PreservesJetSum f := by
  intro X Y hform l N l' N' hX hY
  have hX' := hX.mono L (min_le_left l l') (le_max_left N N')
  have hY' := hY.mono L (min_le_right l l') (le_max_right N N')
  exact (L.jetSum_cutoff_indep_aux X.obj hX hX').trans
    ((h X Y hform hX' hY').trans (L.jetSum_cutoff_indep_aux Y.obj hY' hY))

/-- Invariance under the elementary steps implies invariance along a special covariant chain. -/
theorem preservesJetSum_special {f : Map A B}
    (H : SpecialCovariantChain (G := ModelValueGroup M) A B f)
    (hReg : ∀ {a : ℕ} (C : DefSet (rawMixedSpace (M := M) n a) (L.S.base : Set M))
      (_ : ProperInvariant (L.S.base : Set M) C.carrier) (_ : VFDoublyBounded C.carrier),
        L.PreservesJetSum (regularization C))
    (hCent : ∀ {a : ℕ} {C : DefSet (rawMixedSpace (M := M) n a) (L.S.base : Set M)}
      (D : CentripetalData (G := ModelValueGroup M) C), L.PreservesJetSum D.bijection)
    (hZero : ∀ {a : ℕ} {C : DefSet (rawMixedSpace (M := M) n a) (L.S.base : Set M)}
      (D : ZeroCenteredData C), L.PreservesJetSum D.bijection) : L.PreservesJetSum f := by
  induction H with
  | identity C _ =>
    intro X Y hform l N l' N' hX hY
    have hXY (p : C) : gammaMapValue X.form p = gammaMapValue Y.form p := (hform p).symm
    exact (L.jetSumCore_eq_of_forms X Y hXY l N).trans
      (L.jetSum_cutoff_indep_aux Y.obj (L.cutoff_of_forms X Y hXY hX) hY)
  | regularize C hC hVF => exact hReg C hC hVF
  | centripetal _ D => exact hCent D
  | zeroCentered _ D => exact hZero D
  | comp hf _ ihf ihg =>
    intro X Y hform l N l' N' hX hY
    obtain ⟨Z, _, hZ⟩ := special_objects L.S.model00 L.hc
      DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine L.S.uncountable L.S.saturated
      modelValued_compatible L.S.small L.S.nontrivialDefinableGamma hf X
    obtain ⟨l₀, N₀, h₀⟩ := L.exists_cutoff Z.obj
    refine (ihf X Z hZ hX h₀).trans (ihg Z Y ?_ h₀ hY)
    intro q
    obtain ⟨p, rfl⟩ := (hf.bijective L.S.model00).surjective q
    exact (hform p).trans (hZ p).symm

/-- The jet formula follows from its value on doubly bounded lifts and invariance under
special covariant chains. -/
theorem jetFormula_of_lifts {n : ℕ} (X : VFObject (L.S.base : Set M) n) (l N : ℤ)
    (hX : L.IsCutoff X l N)
    (hLift : ∀ (U : MeasuredRVObject (M := M) (L.S.base : Set M) n), U.doublyBounded →
      ∀ (hP : ProperInvariant (L.S.base : Set M) (rvLift U.object).carrier) {a b : ℤ},
        L.IsCutoff (liftObject U hP) a b →
          L.muK (Bounded.cls L.hc (liftObject U hP)) = L.jetSumCore (liftObject U hP) a b)
    (hSpecial : ∀ {r s : ℕ}
      {C : DefSet (rawMixedSpace (M := M) n r) (L.S.base : Set M)}
      {D : DefSet (rawMixedSpace (M := M) n s) (L.S.base : Set M)} {f : Map C D},
      SpecialCovariantChain (G := ModelValueGroup M) C D f → L.PreservesJetSum f) :
    L.muK (Bounded.cls L.hc X) = L.jetSumCore X l N := by
  obtain ⟨U, hU, hP, f, hChain, hform, hcls⟩ := L.exists_special_lift X
  obtain ⟨a, b, hcut⟩ := L.exists_cutoff (liftObject U hP)
  rw [hcls, hLift U hU hP hcut]
  exact ((hSpecial hChain) (ofObject X) (ofObject (liftObject U hP)) hform hX hcut).symm

end SpecializingHK.PaperIII.Section4.LaurentSetting
