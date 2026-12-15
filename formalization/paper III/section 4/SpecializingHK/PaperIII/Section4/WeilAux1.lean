import SpecializingHK.PaperIII.Section4.Comparison
import SpecializingHK.PaperIII.Section4.ValuesAux1
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Auxiliary lemmas for `Section4.Weil`: the unit `[𝔸^1_k, a z^2]` (Example 4.12)

For a field `k` of characteristic zero and `a ∈ k^×`, this file proves in `K_0^exp(Var_k)` that
`[𝔸^1, a z^2] · [𝔸^1, -a z^2] = [𝔸^2, a (z^2 - w^2)] = [𝔸^2, a z w] = 𝕃`:

* `phased_eq_cls_affPhased`: `[𝔸^n_k, φ]` as the class of a single variety `Variety.aff n`.
* `affPhased_mul`: `[𝔸^1, φ] · [𝔸^1, ψ] = [𝔸^2, φ(z) + ψ(w)]`.
* `affPhased_quad_eq_prod`: linear change of variables `(z, w) ↦ (z + w, z - w)` gives
  `[𝔸^2, a z^2 - a w^2] = [𝔸^2, a z w]`.
* `affPhased_prod_eq_L`: cutting `𝔸^2` along `{z = 0}` and `{z ≠ 0}` gives
  `[𝔸^1, 0] + [𝔾_m × 𝔸^1, pr₂] = 𝕃 + 0 = 𝕃`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TensorProduct
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

section WeilUnit

variable {k : Type} [Field k]

attribute [local instance] schemeReduction_isReduced schemeReductionMap_isClosedImmersion

/-- The affine space `𝔸^n_k` over `Spec k` with polynomial phase `φ`. -/
def affPhased (n : ℕ) (φ : MvPolynomial (Fin n) k) : RelVar (ConsSet.pt k) :=
  RelVar.ofVariety (Variety.aff n) (polyPhase φ)

/-- The affine space `𝔸^n_k` with polynomial phase `φ` as an admissible generator of `K_0^exp(Var_k)`. -/
def affPhasedAdm (n : ℕ) (φ : MvPolynomial (Fin n) k) : Adm (ConsSet.pt k) true :=
  (affPhased n φ).admExp

/-- Pushing forward the phased class of `𝔸^n_k` to `Spec k` gives the single class `affPhasedAdm n φ`. -/
theorem phased_eq_cls_affPhased [CharZero k] (n : ℕ) (φ : MvPolynomial (Fin n) k) :
    K0.push (ConsSet.univ k n).toPt
        (K0.phased (ConsSet.univ k n) φ (fun h => by simp at h)) =
      K0.cls (affPhasedAdm n φ) := by
  have hpart := K0.phased_immersed_partition (e := true) (ConsSet.univ k n) φ
    (fun h => by simp at h) (J := Unit) (fun _ => Variety.aff n) (fun _ => 𝟙 (Aff k n))
    (fun _ => Category.id_comp _) (fun _ => Set.subset_univ _)
    (fun x => ⟨fun _ => ⟨(), ⟨x, rfl⟩, fun _ _ => rfl⟩, fun _ => Set.mem_univ x⟩)
  rw [hpart, Fintype.sum_unique, K0.push_cls]
  apply K0.cls_iso
  refine { iso := Iso.refl _, «over» := ?_, phase := ?_ }
  · change 𝟙 _ ≫ (affStr k n ≫ inv (affStr k 0)) = 𝟙 _ ≫ (affStr k n ≫ inv (affStr k 0))
    rfl
  · rfl

/-- Helper: `reducedPullback f g ≅ W` from a pullback isomorphism `pullback f g ≅ W` with `W` reduced. -/
private def reducedPullbackIsoOfPullbackIso {X Y Z W : Scheme.{0}} [IsReduced W]
    {f : X ⟶ Z} {g : Y ⟶ Z} (e : pullback f g ≅ W) :
    reducedPullback f g ≅ W where
  hom := schemeReductionMap (pullback f g) ≫ e.hom
  inv := schemeReductionLift e.inv
  hom_inv_id := by
    apply (cancel_mono (schemeReductionMap (pullback f g))).mp
    rw [Category.assoc, schemeReductionLift_fac, Category.assoc, e.hom_inv_id, Category.comp_id,
      Category.id_comp]
  inv_hom_id := by
    rw [← Category.assoc, schemeReductionLift_fac, e.inv_hom_id]

private theorem reducedPullbackIsoOfPullbackIso_hom_fst {X Y Z W : Scheme.{0}} [IsReduced W]
    {f : X ⟶ Z} {g : Y ⟶ Z} (e : pullback f g ≅ W) :
    (reducedPullbackIsoOfPullbackIso e).inv ≫ reducedPullbackFst f g =
      e.inv ≫ pullback.fst f g := by
  change schemeReductionLift e.inv ≫ (schemeReductionMap (pullback f g) ≫ pullback.fst f g) = _
  rw [← Category.assoc, schemeReductionLift_fac]

private theorem reducedPullbackIsoOfPullbackIso_hom_snd {X Y Z W : Scheme.{0}} [IsReduced W]
    {f : X ⟶ Z} {g : Y ⟶ Z} (e : pullback f g ≅ W) :
    (reducedPullbackIsoOfPullbackIso e).inv ≫ reducedPullbackSnd f g =
      e.inv ≫ pullback.snd f g := by
  change schemeReductionLift e.inv ≫ (schemeReductionMap (pullback f g) ≫ pullback.snd f g) = _
  rw [← Category.assoc, schemeReductionLift_fac]

/-- Pullback along a postcomposition with an isomorphism `i : Z ≅ Z'` is isomorphic to the original pullback. -/
private def pullbackCompIso {X Y Z Z' : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z) (i : Z ≅ Z') :
    pullback (f ≫ i.hom) (g ≫ i.hom) ≅ pullback f g where
  hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _)
    (by
      apply (cancel_mono i.hom).mp
      rw [Category.assoc, Category.assoc, pullback.condition])
  inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _)
    (by rw [← Category.assoc, ← Category.assoc, pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

/-- Product of two phased affine lines: `[𝔸^1, φ] · [𝔸^1, ψ] = [𝔸^2, φ(X_0) + ψ(X_1)]`. -/
theorem affPhased_mul (φ ψ : MvPolynomial (Fin 1) k) :
    K0.cls (affPhasedAdm 1 φ) * K0.cls (affPhasedAdm 1 ψ) =
      K0.cls (affPhasedAdm 2
        (MvPolynomial.rename (fun _ : Fin 1 => (0 : Fin 2)) φ +
          MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2)) ψ)) := by
  rw [K0.cls_mul_cls]
  let i0 : Spec (CommRingCat.of k) ≅ Aff k 0 := (asIso (affStr k 0)).symm
  let f : Aff k 1 ⟶ Aff k 0 := affStr k 1 ≫ i0.hom
  let ePull : pullback f f ≅ Aff k 2 :=
    pullbackCompIso (affStr k 1) (affStr k 1) i0 ≪≫ affProdLineIso (k := k) 1
  have hred : IsReduced (Aff k 2) := (Variety.aff (k := k) 2).red
  let eRed : reducedPullback f f ≅ Aff k 2 := reducedPullbackIsoOfPullbackIso ePull
  have he_fst : eRed.inv ≫ reducedPullbackFst f f = renameMap (k := k) Fin.castSucc := by
    rw [reducedPullbackIsoOfPullbackIso_hom_fst]
    change ((affProdLineIso (k := k) 1).inv ≫ (pullbackCompIso (affStr k 1) (affStr k 1) i0).inv) ≫
        pullback.fst f f = _
    rw [Category.assoc]
    have h1 : (pullbackCompIso (affStr k 1) (affStr k 1) i0).inv ≫ pullback.fst f f =
        pullback.fst (affStr k 1) (affStr k 1) :=
      pullback.lift_fst _ _ _
    rw [h1, affProdLineIso_inv_fst]
  have he_snd : eRed.inv ≫ reducedPullbackSnd f f =
      renameMap (k := k) (fun _ : Fin 1 => Fin.last 1) := by
    rw [reducedPullbackIsoOfPullbackIso_hom_snd]
    change ((affProdLineIso (k := k) 1).inv ≫ (pullbackCompIso (affStr k 1) (affStr k 1) i0).inv) ≫
        pullback.snd f f = _
    rw [Category.assoc]
    have h1 : (pullbackCompIso (affStr k 1) (affStr k 1) i0).inv ≫ pullback.snd f f =
        pullback.snd (affStr k 1) (affStr k 1) :=
      pullback.lift_snd _ _ _
    rw [h1, affProdLineIso_inv_snd]
  have hcast : (Fin.castSucc : Fin 1 → Fin 2) = fun _ => (0 : Fin 2) := by
    funext j; fin_cases j; rfl
  have hlast : (fun _ : Fin 1 => Fin.last 1) = (fun _ : Fin 1 => (1 : Fin 2)) := rfl
  apply K0.cls_iso
  refine { iso := eRed, «over» := ?_, phase := ?_ }
  · apply (cancel_mono (affStr k 0)).mp
    change (eRed.hom ≫ (affStr k 2 ≫ inv (affStr k 0))) ≫ affStr k 0 =
      (reducedPullbackFst f f ≫ (affStr k 1 ≫ inv (affStr k 0))) ≫ affStr k 0
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← Iso.eq_inv_comp, ← Category.assoc, he_fst, renameMap_over]
  · have hphase_inv : (eRed.inv.appTop).hom
        (((reducedPullbackFst f f).appTop).hom (polyPhase φ) +
          ((reducedPullbackSnd f f).appTop).hom (polyPhase ψ)) =
        polyPhase (MvPolynomial.rename (fun _ : Fin 1 => (0 : Fin 2)) φ +
          MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2)) ψ) := by
      rw [map_add, ← appTop_comp_apply, ← appTop_comp_apply, he_fst, he_snd, hcast, hlast]
      change ((renameMap (k := k) (fun _ => (0 : Fin 2))).appTop).hom (polyGlobal φ) +
          ((renameMap (k := k) (fun _ => (1 : Fin 2))).appTop).hom (polyGlobal ψ) =
        polyGlobal _
      rw [renameMap_appTop_polyGlobal, renameMap_appTop_polyGlobal, polyGlobal_add]
    have hcomp : (eRed.hom.appTop).hom ((eRed.inv.appTop).hom
        (((reducedPullbackFst f f).appTop).hom (polyPhase φ) +
          ((reducedPullbackSnd f f).appTop).hom (polyPhase ψ))) =
        ((reducedPullbackFst f f).appTop).hom (polyPhase φ) +
          ((reducedPullbackSnd f f).appTop).hom (polyPhase ψ) := by
      rw [← appTop_comp_apply, eRed.hom_inv_id, Scheme.Hom.id_appTop,
        CommRingCat.hom_id, RingHom.id_apply]
    change (eRed.hom.appTop).hom (polyPhase _) = _
    rw [← hphase_inv]
    exact hcomp

private theorem half_add_half_mul {R : Type*} [CommRing R] [Algebra k R] [CharZero k] (x : R) :
    algebraMap k R ((2 : k)⁻¹) * (x + x) = x := by
  rw [← two_mul, ← mul_assoc]
  have h2 : algebraMap k R ((2 : k)⁻¹) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap k R) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  rw [h2, one_mul]

/-- Linear change of variables `X_0 ↦ X_0 + X_1`, `X_1 ↦ X_0 - X_1` on `k[X_0, X_1]` (for `char k = 0`). -/
def quadChangeEquiv [CharZero k] :
    MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.X 1,
      MvPolynomial.X 0 - MvPolynomial.X 1])
    (MvPolynomial.aeval ![MvPolynomial.C ((2 : k)⁻¹) * (MvPolynomial.X 0 + MvPolynomial.X 1),
      MvPolynomial.C ((2 : k)⁻¹) * (MvPolynomial.X 0 - MvPolynomial.X 1)])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
      fin_cases i
      · change MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.X 1,
            MvPolynomial.X 0 - MvPolynomial.X 1]
            (MvPolynomial.C (2 : k)⁻¹ * (MvPolynomial.X 0 + MvPolynomial.X 1)) = MvPolynomial.X 0
        rw [map_mul, MvPolynomial.aeval_C, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [show (MvPolynomial.X 0 + MvPolynomial.X 1) + (MvPolynomial.X 0 - MvPolynomial.X 1) =
            (MvPolynomial.X 0 + MvPolynomial.X 0 : MvPolynomial (Fin 2) k) from by abel]
        exact half_add_half_mul (k := k) _
      · change MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.X 1,
            MvPolynomial.X 0 - MvPolynomial.X 1]
            (MvPolynomial.C (2 : k)⁻¹ * (MvPolynomial.X 0 - MvPolynomial.X 1)) = MvPolynomial.X 1
        rw [map_mul, MvPolynomial.aeval_C, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [show (MvPolynomial.X 0 + MvPolynomial.X 1) - (MvPolynomial.X 0 - MvPolynomial.X 1) =
            (MvPolynomial.X 1 + MvPolynomial.X 1 : MvPolynomial (Fin 2) k) from by abel]
        exact half_add_half_mul (k := k) _)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
      fin_cases i
      · change MvPolynomial.aeval ![MvPolynomial.C (2 : k)⁻¹ * (MvPolynomial.X 0 + MvPolynomial.X 1),
            MvPolynomial.C (2 : k)⁻¹ * (MvPolynomial.X 0 - MvPolynomial.X 1)]
            (MvPolynomial.X 0 + MvPolynomial.X 1) = MvPolynomial.X 0
        rw [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [← mul_add, ← MvPolynomial.algebraMap_eq,
          show (MvPolynomial.X 0 + MvPolynomial.X 1) + (MvPolynomial.X 0 - MvPolynomial.X 1) =
            (MvPolynomial.X 0 + MvPolynomial.X 0 : MvPolynomial (Fin 2) k) from by abel]
        exact half_add_half_mul (k := k) _
      · change MvPolynomial.aeval ![MvPolynomial.C (2 : k)⁻¹ * (MvPolynomial.X 0 + MvPolynomial.X 1),
            MvPolynomial.C (2 : k)⁻¹ * (MvPolynomial.X 0 - MvPolynomial.X 1)]
            (MvPolynomial.X 0 - MvPolynomial.X 1) = MvPolynomial.X 1
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [← mul_sub, ← MvPolynomial.algebraMap_eq,
          show (MvPolynomial.X 0 + MvPolynomial.X 1) - (MvPolynomial.X 0 - MvPolynomial.X 1) =
            (MvPolynomial.X 1 + MvPolynomial.X 1 : MvPolynomial (Fin 2) k) from by abel]
        exact half_add_half_mul (k := k) _)

/-- Linear change of variables on `𝔸^2_k`: `[𝔸^2, a z^2 - a w^2] = [𝔸^2, a z w]`. -/
theorem affPhased_quad_eq_prod [CharZero k] (a : k) :
    K0.cls (affPhasedAdm 2
        (MvPolynomial.C a * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (-a) * MvPolynomial.X 1 ^ 2)) =
      K0.cls (affPhasedAdm 2 (MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 1)) := by
  let e : Aff k 2 ≅ Aff k 2 :=
    Scheme.Spec.mapIso (quadChangeEquiv (k := k)).toRingEquiv.toCommRingCatIso.op
  have he_over : e.hom ≫ affStr k 2 = affStr k 2 := by
    change Spec.map (CommRingCat.ofHom (quadChangeEquiv (k := k)).toAlgHom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k))) = _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => (quadChangeEquiv (k := k)).commutes x)
  apply K0.cls_iso
  refine { iso := e, «over» := ?_, phase := ?_ }
  · change e.hom ≫ (affStr k 2 ≫ inv (affStr k 0)) = affStr k 2 ≫ inv (affStr k 0)
    rw [← Category.assoc, he_over]
  · change ((Spec.map (CommRingCat.ofHom (quadChangeEquiv (k := k)).toAlgHom.toRingHom)).appTop).hom
        (polyGlobal (MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 1)) =
      polyGlobal (MvPolynomial.C a * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (-a) * MvPolynomial.X 1 ^ 2)
    rw [specMap_appTop_polyGlobal]
    congr 1
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, AlgEquiv.coe_toAlgHom]
    have hCa : quadChangeEquiv (k := k) (MvPolynomial.C a) = MvPolynomial.C a := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    have hX0 : quadChangeEquiv (k := k) (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
      simp [quadChangeEquiv]
    have hX1 : quadChangeEquiv (k := k) (MvPolynomial.X 1) = MvPolynomial.X 0 - MvPolynomial.X 1 := by
      simp [quadChangeEquiv]
    rw [hCa, hX0, hX1, map_neg]
    ring

/-- The class of `[𝔸^1_k, 0]` in `K_0^exp(Var_k)` is `𝕃`. -/
theorem affPhased_one_zero_eq_L [CharZero k] :
    K0.cls (affPhasedAdm (k := k) 1 0) = K0.L (ConsSet.pt k) true := by
  rw [← phased_eq_cls_affPhased 1 0, K0.phased_zero]
  change K0.consClass (e := true) (ConsSet.univ k 1).toPt = K0.L (ConsSet.pt k) true
  have htoExp : K0.toExp (ConsSet.pt k) (K0.consClass (e := false) (ConsSet.univ k 1).toPt) =
      K0.consClass (e := true) (ConsSet.univ k 1).toPt := by
    let U := ConsSet.univ k 1
    change K0.toExp (ConsSet.pt k) (K0.push U.toPt (∑ i, K0.cls (U.pieceAdm false i))) =
      K0.push U.toPt (∑ i, K0.cls (U.pieceAdm true i))
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [K0.push_cls, K0.toExp_cls, K0.push_cls]
    exact congrArg K0.cls (Subtype.ext rfl)
  rw [← htoExp, consClass_univ_one, K0.toExp_L]

/-- The localized coordinate ring `k[X_0, X_0⁻¹]` of `𝔾_m`. -/
private abbrev GmRing (k : Type) [Field k] : Type :=
  Localization.Away (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k)

/-- The localized coordinate ring `k[X_0, X_1, X_0⁻¹]` of `𝔾_m × 𝔸^1`. -/
private abbrev GmLineRing (k : Type) [Field k] : Type :=
  Localization.Away (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k)

private instance : IsDomain (GmRing k) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors
    (R := MvPolynomial (Fin 1) k)
    (M := Submonoid.powers (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k))
    (GmRing k)
    (le_nonZeroDivisors_of_noZeroDivisors (by
      rintro ⟨n, hn⟩
      exact pow_ne_zero n (MvPolynomial.X_ne_zero (0 : Fin 1)) hn))

private instance : IsDomain (GmLineRing k) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors
    (R := MvPolynomial (Fin 2) k)
    (M := Submonoid.powers (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k))
    (GmLineRing k)
    (le_nonZeroDivisors_of_noZeroDivisors (by
      rintro ⟨n, hn⟩
      exact pow_ne_zero n (MvPolynomial.X_ne_zero (0 : Fin 2)) hn))

/-- Twisted `k`-algebra isomorphism `k[X_0, X_0⁻¹] ⊗_k k[T] ≃ k[X_0, X_1, X_0⁻¹]` sending
`X_0 ⊗ 1 ↦ X_0` and `1 ⊗ T ↦ a X_0 X_1`. -/
private def gmLineTwistEquiv (a : k) (ha : a ≠ 0) :
    GmRing k ⊗[k] MvPolynomial (Fin 1) k ≃ₐ[k] GmLineRing k := by
  let ren0 : MvPolynomial (Fin 1) k →ₐ[k] GmLineRing k :=
    (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (GmLineRing k)).comp
      (MvPolynomial.rename (fun _ : Fin 1 => (0 : Fin 2)))
  have hu0 : IsUnit (ren0 (MvPolynomial.X 0)) := by
    have hval : ren0 (MvPolynomial.X 0) =
        algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) (MvPolynomial.X 0) := by
      simp [ren0]
    rw [hval]
    exact IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X (0 : Fin 2))
  let toLRing : GmRing k →+* GmLineRing k :=
    IsLocalization.Away.lift (MvPolynomial.X (0 : Fin 1)) hu0
  let toL : GmRing k →ₐ[k] GmLineRing k :=
    { toLRing with
      commutes' := fun c => by
        change toLRing (algebraMap (MvPolynomial (Fin 1) k) (GmRing k)
            (algebraMap k (MvPolynomial (Fin 1) k) c)) = _
        rw [IsLocalization.Away.lift_eq (MvPolynomial.X (0 : Fin 1)) hu0]
        exact ren0.commutes c }
  let toR : MvPolynomial (Fin 1) k →ₐ[k] GmLineRing k :=
    MvPolynomial.aeval (fun _ : Fin 1 =>
      algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k)
        (MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 1))
  let fwd : GmRing k ⊗[k] MvPolynomial (Fin 1) k →ₐ[k] GmLineRing k :=
    Algebra.TensorProduct.lift toL toR (fun _ _ => Commute.all _ _)
  let x0T : GmRing k ⊗[k] MvPolynomial (Fin 1) k :=
    algebraMap (MvPolynomial (Fin 1) k) (GmRing k) (MvPolynomial.X 0) ⊗ₜ[k] 1
  let invX0 : GmRing k :=
    IsLocalization.Away.invSelf (S := GmRing k) (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k)
  let invX0T : GmRing k ⊗[k] MvPolynomial (Fin 1) k := invX0 ⊗ₜ[k] 1
  have hx0_mul : x0T * invX0T = 1 := by
    dsimp only [x0T, invX0T]
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      IsLocalization.Away.mul_invSelf]
    rfl
  have hinv_mul : invX0T * x0T = 1 := by
    rw [mul_comm]; exact hx0_mul
  have hx0_unit : IsUnit x0T := ⟨⟨x0T, invX0T, hx0_mul, hinv_mul⟩, rfl⟩
  let bwd0 : MvPolynomial (Fin 2) k →ₐ[k] GmRing k ⊗[k] MvPolynomial (Fin 1) k :=
    MvPolynomial.aeval ![x0T,
      (algebraMap k (GmRing k) a⁻¹ * invX0) ⊗ₜ[k] MvPolynomial.X 0]
  have hbwd_unit : IsUnit (bwd0 (MvPolynomial.X 0)) := by
    simpa [bwd0] using hx0_unit
  let bwdRing : GmLineRing k →+* GmRing k ⊗[k] MvPolynomial (Fin 1) k :=
    IsLocalization.Away.lift (MvPolynomial.X (0 : Fin 2)) hbwd_unit
  let bwd : GmLineRing k →ₐ[k] GmRing k ⊗[k] MvPolynomial (Fin 1) k :=
    { bwdRing with
      commutes' := fun c => by
        change bwdRing (algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k)
            (algebraMap k (MvPolynomial (Fin 2) k) c)) = _
        rw [IsLocalization.Away.lift_eq (MvPolynomial.X (0 : Fin 2)) hbwd_unit]
        exact bwd0.commutes c }
  have htoL_alg : ∀ p : MvPolynomial (Fin 1) k,
      toL (algebraMap (MvPolynomial (Fin 1) k) (GmRing k) p) =
        algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k)
          (MvPolynomial.rename (fun _ : Fin 1 => (0 : Fin 2)) p) := fun p =>
    IsLocalization.Away.lift_eq (MvPolynomial.X (0 : Fin 1)) hu0 p
  have htoL_inv : toL invX0 =
      IsLocalization.Away.invSelf (S := GmLineRing k) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) := by
    apply (IsLocalization.Away.algebraMap_isUnit (S := GmLineRing k)
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k)).mul_left_cancel
    calc algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) (MvPolynomial.X 0) * toL invX0
        = toL (algebraMap (MvPolynomial (Fin 1) k) (GmRing k) (MvPolynomial.X 0)) * toL invX0 := by
            rw [htoL_alg]; simp
      _ = toL (algebraMap (MvPolynomial (Fin 1) k) (GmRing k) (MvPolynomial.X 0) * invX0) :=
            (map_mul toL _ _).symm
      _ = 1 := by rw [IsLocalization.Away.mul_invSelf, map_one]
      _ = algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) (MvPolynomial.X 0) *
            IsLocalization.Away.invSelf (S := GmLineRing k) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) := by
            rw [IsLocalization.Away.mul_invSelf]
  have hbwd_alg : ∀ p : MvPolynomial (Fin 2) k,
      bwd (algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) p) = bwd0 p := fun p =>
    IsLocalization.Away.lift_eq (MvPolynomial.X (0 : Fin 2)) hbwd_unit p
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k))
    have hcomp : ((fwd.comp bwd).toRingHom.comp (algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k))) =
        ((AlgHom.id k (GmLineRing k)).toRingHom.comp
          (algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k))) := by
      have h1 : (((fwd.comp bwd).comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (GmLineRing k))) :
          MvPolynomial (Fin 2) k →ₐ[k] GmLineRing k) =
          IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (GmLineRing k) := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · change fwd (bwd (algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) (MvPolynomial.X 0))) =
            algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) (MvPolynomial.X 0)
          rw [hbwd_alg]
          simp only [bwd0, MvPolynomial.aeval_X, Matrix.cons_val_zero, x0T, fwd,
            Algebra.TensorProduct.lift_tmul, map_one, mul_one, htoL_alg, MvPolynomial.rename_X]
        · change fwd (bwd (algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) (MvPolynomial.X 1))) =
            algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) (MvPolynomial.X 1)
          rw [hbwd_alg]
          simp only [bwd0, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one, fwd,
            Algebra.TensorProduct.lift_tmul, map_mul, AlgHom.commutes, htoL_inv, toR]
          have hCa : algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) (MvPolynomial.C a) =
              algebraMap k (GmLineRing k) a := by
            rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
          rw [hCa]
          calc algebraMap k (GmLineRing k) a⁻¹ *
                IsLocalization.Away.invSelf (S := GmLineRing k)
                  (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) *
                (algebraMap k (GmLineRing k) a *
                  algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) (MvPolynomial.X 0) *
                  algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) (MvPolynomial.X 1))
              = (algebraMap k (GmLineRing k) a⁻¹ * algebraMap k (GmLineRing k) a) *
                (algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) (MvPolynomial.X 0) *
                  IsLocalization.Away.invSelf (S := GmLineRing k)
                    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k)) *
                algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) (MvPolynomial.X 1) := by ring
            _ = algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) (MvPolynomial.X 1) := by
                rw [← map_mul, inv_mul_cancel₀ ha, map_one,
                  IsLocalization.Away.mul_invSelf, one_mul, one_mul]
      exact congrArg AlgHom.toRingHom h1
    exact hcomp
  · apply Algebra.TensorProduct.ext
    · apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k))
      have h1 : (((bwd.comp fwd).comp Algebra.TensorProduct.includeLeft).comp
            (IsScalarTower.toAlgHom k (MvPolynomial (Fin 1) k) (GmRing k)) :
          MvPolynomial (Fin 1) k →ₐ[k] GmRing k ⊗[k] MvPolynomial (Fin 1) k) =
          (Algebra.TensorProduct.includeLeft : GmRing k →ₐ[k] _).comp
            (IsScalarTower.toAlgHom k (MvPolynomial (Fin 1) k) (GmRing k)) := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        change bwd (fwd (algebraMap (MvPolynomial (Fin 1) k) (GmRing k) (MvPolynomial.X 0) ⊗ₜ[k] 1)) =
          algebraMap (MvPolynomial (Fin 1) k) (GmRing k) (MvPolynomial.X 0) ⊗ₜ[k] 1
        simp only [fwd, Algebra.TensorProduct.lift_tmul, map_one, mul_one, htoL_alg,
          MvPolynomial.rename_X, hbwd_alg, bwd0, MvPolynomial.aeval_X, Matrix.cons_val_zero, x0T]
      exact congrArg AlgHom.toRingHom h1
    · apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      change bwd (fwd (1 ⊗ₜ[k] MvPolynomial.X 0)) = 1 ⊗ₜ[k] MvPolynomial.X 0
      simp only [fwd, Algebra.TensorProduct.lift_tmul, map_one, one_mul, toR, MvPolynomial.aeval_X,
        hbwd_alg, map_mul, bwd0, MvPolynomial.aeval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, x0T]
      have h1 : algebraMap k (GmRing k ⊗[k] MvPolynomial (Fin 1) k) a =
          algebraMap k (GmRing k) a ⊗ₜ[k] 1 := rfl
      rw [h1, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      simp only [mul_one, one_mul]
      have hcoef : algebraMap k (GmRing k) a *
          algebraMap (MvPolynomial (Fin 1) k) (GmRing k) (MvPolynomial.X 0) *
          (algebraMap k (GmRing k) a⁻¹ * invX0) = 1 := by
        calc algebraMap k (GmRing k) a *
              algebraMap (MvPolynomial (Fin 1) k) (GmRing k) (MvPolynomial.X 0) *
              (algebraMap k (GmRing k) a⁻¹ * invX0)
            = (algebraMap k (GmRing k) a * algebraMap k (GmRing k) a⁻¹) *
              (algebraMap (MvPolynomial (Fin 1) k) (GmRing k) (MvPolynomial.X 0) * invX0) := by ring
          _ = 1 := by
              rw [← map_mul, mul_inv_cancel₀ ha, map_one,
                IsLocalization.Away.mul_invSelf, mul_one]
      rw [hcoef]

/-- Over `k`, `[𝔸^2, a z w] = 𝕃` for every `a ≠ 0`. -/
theorem affPhased_prod_eq_L [CharZero k] (a : k) (ha : a ≠ 0) :
    K0.cls (affPhasedAdm 2 (MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 1)) =
      K0.L (ConsSet.pt k) true := by
  let φ : MvPolynomial (Fin 2) k := MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 1
  -- Closed piece `{X_0 = 0} ≅ 𝔸^1_k` with phase `0`.
  let iAlg : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 1) k :=
    MvPolynomial.aeval ![0, MvPolynomial.X 0]
  let iMap : Aff k 1 ⟶ Aff k 2 := Spec.map (CommRingCat.ofHom iAlg.toRingHom)
  have hi_surj : Function.Surjective iAlg := by
    intro p
    refine ⟨MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2)) p, ?_⟩
    have hcomp : iAlg.comp (MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2))) =
        AlgHom.id k (MvPolynomial (Fin 1) k) := by
      apply MvPolynomial.algHom_ext
      intro j
      fin_cases j
      simp [iAlg]
    exact congrArg (fun f : MvPolynomial (Fin 1) k →ₐ[k] _ => f p) hcomp
  have hi_closed : IsClosedImmersion iMap := IsClosedImmersion.spec_of_surjective _ hi_surj
  have hi_over : iMap ≫ affStr k 2 = affStr k 1 := by
    unfold iMap affStr
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => iAlg.commutes x)
  have hi_phase : (iMap.appTop).hom (polyPhase φ) = polyPhase (0 : MvPolynomial (Fin 1) k) := by
    change ((Spec.map (CommRingCat.ofHom iAlg.toRingHom)).appTop).hom (polyGlobal φ) = polyGlobal 0
    rw [specMap_appTop_polyGlobal]
    have h0 : iAlg φ = 0 := by simp [φ, iAlg]
    change (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) k))).inv.hom (iAlg φ) = polyGlobal 0
    rw [h0]
  have hi_range : Set.range iMap = {p : Aff k 2 | MvPolynomial.X (0 : Fin 2) ∈ p.asIdeal} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      change iAlg (MvPolynomial.X 0) ∈ q.asIdeal
      simp [iAlg]
    · intro hp
      let q : Aff k 1 := PrimeSpectrum.comap
        (MvPolynomial.rename (R := k) (fun _ : Fin 1 => (1 : Fin 2))).toRingHom p
      refine ⟨q, ?_⟩
      apply PrimeSpectrum.ext
      ext f
      change iAlg f ∈ q.asIdeal ↔ f ∈ p.asIdeal
      change MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2)) (iAlg f) ∈ p.asIdeal ↔ f ∈ p.asIdeal
      have hdiff : f - MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2)) (iAlg f) ∈ p.asIdeal := by
        have hker : ∀ g : MvPolynomial (Fin 2) k,
            g - MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2)) (iAlg g) ∈
              Ideal.span ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) k)) := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C c =>
            simp [iAlg]
          | add g₁ g₂ h₁ h₂ =>
            have he : g₁ + g₂ - MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2)) (iAlg (g₁ + g₂)) =
                (g₁ - MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2)) (iAlg g₁)) +
                  (g₂ - MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2)) (iAlg g₂)) := by
              rw [map_add, map_add]; ring
            rw [he]
            exact Ideal.add_mem _ h₁ h₂
          | mul_X g j hg =>
            fin_cases j
            · change g * MvPolynomial.X (0 : Fin 2) -
                  MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2))
                    (iAlg (g * MvPolynomial.X (0 : Fin 2))) ∈ _
              have he : g * MvPolynomial.X (0 : Fin 2) -
                  MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2))
                    (iAlg (g * MvPolynomial.X (0 : Fin 2))) =
                  g * MvPolynomial.X (0 : Fin 2) := by
                simp [iAlg]
              rw [he]
              exact Ideal.mul_mem_left _ g (Ideal.subset_span rfl)
            · change g * MvPolynomial.X (1 : Fin 2) -
                  MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2))
                    (iAlg (g * MvPolynomial.X (1 : Fin 2))) ∈ _
              have he : g * MvPolynomial.X (1 : Fin 2) -
                  MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2))
                    (iAlg (g * MvPolynomial.X (1 : Fin 2))) =
                  (g - MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2)) (iAlg g)) *
                    MvPolynomial.X (1 : Fin 2) := by
                simp only [map_mul, iAlg, MvPolynomial.aeval_X, Matrix.cons_val_one,
                  Matrix.cons_val_fin_one, MvPolynomial.rename_X]
                ring
              rw [he]
              exact Ideal.mul_mem_right _ _ hg
        exact (Ideal.span_singleton_le_iff_mem p.asIdeal).mpr hp (hker f)
      constructor
      · intro hq
        have hsum := p.asIdeal.add_mem hdiff hq
        simpa using hsum
      · intro hf
        have hsub := p.asIdeal.sub_mem hf hdiff
        simpa using hsub
  -- Open piece `{X_0 ≠ 0} = Spec (GmLineRing k)`.
  let j2 : Spec (CommRingCat.of (GmLineRing k)) ⟶ Aff k 2 :=
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k)))
  have hj2_open : IsOpenImmersion j2 :=
    IsOpenImmersion.of_isLocalization (MvPolynomial.X (0 : Fin 2))
  have hj2_red : IsReduced (Spec (CommRingCat.of (GmLineRing k))) := by
    have : _root_.IsReduced (CommRingCat.of (GmLineRing k)) :=
      inferInstanceAs (_root_.IsReduced (GmLineRing k))
    infer_instance
  have hj2_compl : Set.range j2 = (Set.range iMap)ᶜ := by
    rw [hi_range]
    change Set.range (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k))) = _
    rw [PrimeSpectrum.localization_away_comap_range (GmLineRing k) (MvPolynomial.X (0 : Fin 2))]
    ext p
    simp only [PrimeSpectrum.basicOpen, SetLike.mem_coe, Set.mem_compl_iff]
    rfl
  let Z : RelVar (ConsSet.pt k) := (affPhased 2 φ).ofImmersion j2
  -- Scissor relation `[𝔸^2, a X_0 X_1] = [𝔸^1, 0] + [Z]`.
  have hsc : K0.cls (affPhasedAdm 2 φ) = K0.cls (affPhasedAdm 1 0) + K0.cls Z.admExp := by
    apply K0.cls_scissor (affPhasedAdm 2 φ) (affPhasedAdm 1 0) Z.admExp
    refine
      { i :=
          { hom := iMap
            «over» := by
              change iMap ≫ (affStr k 2 ≫ inv (affStr k 0)) = affStr k 1 ≫ inv (affStr k 0)
              rw [← Category.assoc, hi_over]
            phase := hi_phase }
        j := (affPhased 2 φ).ofImmersionHom j2
        closed := hi_closed
        open_ := hj2_open
        compl := hj2_compl }
  -- Show `[Z] = 0` via `Z ≅ (𝔾_m, 0).timesLine`.
  let j1 : Spec (CommRingCat.of (GmRing k)) ⟶ Aff k 1 :=
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 1) k) (GmRing k)))
  have hj1_open : IsOpenImmersion j1 :=
    IsOpenImmersion.of_isLocalization (MvPolynomial.X (0 : Fin 1))
  have hj1_red : IsReduced (Spec (CommRingCat.of (GmRing k))) := by
    have : _root_.IsReduced (CommRingCat.of (GmRing k)) :=
      inferInstanceAs (_root_.IsReduced (GmRing k))
    infer_instance
  let Gm : Variety k := (Variety.aff 1).ofImmersion j1
  let GmVar : RelVar (ConsSet.pt k) := RelVar.ofVariety Gm 0
  have hGm_str : Gm.str = Spec.map (CommRingCat.ofHom (algebraMap k (GmRing k))) := by
    change j1 ≫ affStr k 1 = _
    unfold j1 affStr
    rw [← Spec.map_comp]
    congr 1
  let eTwist := gmLineTwistEquiv a ha
  let eSpec : pullback (Spec.map (CommRingCat.ofHom (algebraMap k (GmRing k)))) (affStr k 1) ≅
      Spec (CommRingCat.of (GmLineRing k)) :=
    pullbackSpecIso k (GmRing k) (MvPolynomial (Fin 1) k) ≪≫
      Scheme.Spec.mapIso eTwist.symm.toRingEquiv.toCommRingCatIso.op
  let ePull : pullback Gm.str (affStr k 1) ≅ Spec (CommRingCat.of (GmLineRing k)) :=
    pullback.congrHom hGm_str rfl ≪≫ eSpec
  let eRed : reducedPullback Gm.str (affStr k 1) ≅ Spec (CommRingCat.of (GmLineRing k)) :=
    reducedPullbackIsoOfPullbackIso ePull
  have he_snd : eRed.inv ≫ reducedPullbackSnd Gm.str (affStr k 1) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (fun _ : Fin 1 =>
        algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) φ)).toRingHom) := by
    rw [reducedPullbackIsoOfPullbackIso_hom_snd]
    change (eSpec.inv ≫ (pullback.congrHom hGm_str rfl).inv) ≫ pullback.snd Gm.str (affStr k 1) = _
    rw [Category.assoc]
    have hcongr_snd : (pullback.congrHom hGm_str rfl).inv ≫ pullback.snd Gm.str (affStr k 1) =
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k (GmRing k)))) (affStr k 1) := by
      simp
    rw [hcongr_snd]
    change (Spec.map (CommRingCat.ofHom eTwist.toAlgHom.toRingHom) ≫
        (pullbackSpecIso k (GmRing k) (MvPolynomial (Fin 1) k)).inv) ≫
        pullback.snd _ (affStr k 1) = _
    rw [Category.assoc]
    unfold affStr
    rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change eTwist (1 ⊗ₜ[k] p) = _
    have h1 : (eTwist.toAlgHom.comp (Algebra.TensorProduct.includeRight (R := k) (A := GmRing k)
        (B := MvPolynomial (Fin 1) k))) =
        MvPolynomial.aeval (fun _ : Fin 1 =>
          algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k) φ) := by
      apply MvPolynomial.algHom_ext
      intro r
      fin_cases r
      simp [eTwist, gmLineTwistEquiv, φ]
    exact congrArg (fun f : MvPolynomial (Fin 1) k →ₐ[k] _ => f p) h1
  have hZ_iso : RelVar.Iso Z GmVar.timesLine := by
    refine { iso := eRed.symm, «over» := ?_, phase := ?_ }
    · apply (cancel_mono (affStr k 0)).mp
      change (eRed.inv ≫ (reducedPullbackFst Gm.str (affStr k 1) ≫
          (Gm.str ≫ inv (affStr k 0)))) ≫ affStr k 0 =
        (j2 ≫ (affStr k 2 ≫ inv (affStr k 0))) ≫ affStr k 0
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      rw [reducedPullback_condition, ← Category.assoc, he_snd]
      unfold j2 affStr
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      change (MvPolynomial.aeval _ : MvPolynomial (Fin 1) k →ₐ[k] GmLineRing k)
          (algebraMap k (MvPolynomial (Fin 1) k) c) =
        algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k)
          (algebraMap k (MvPolynomial (Fin 2) k) c)
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    · change (eRed.inv.appTop).hom
          (((reducedPullbackFst Gm.str (affStr k 1)).appTop).hom (0 : Γ(Gm.X, ⊤)) +
            ((reducedPullbackSnd Gm.str (affStr k 1)).appTop).hom lineCoord) =
        (j2.appTop).hom (polyGlobal φ)
      rw [map_zero, zero_add, ← appTop_comp_apply, he_snd]
      change ((Spec.map _).appTop).hom (polyGlobal (MvPolynomial.X 0)) =
        ((Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k) (GmLineRing k)))).appTop).hom
          (polyGlobal φ)
      rw [specMap_appTop_polyGlobal, specMap_appTop_polyGlobal]
      congr 1
      simp
  have hZ0 : K0.cls Z.admExp = 0 := by
    rw [K0.cls_iso Z.admExp ⟨GmVar.timesLine, Or.inl rfl⟩ hZ_iso]
    exact K0.cls_timesLine rfl GmVar.admExp
  rw [hsc, hZ0, add_zero, affPhased_one_zero_eq_L]

/-- **Example 4.12 (unit)** in `𝐊^exp_k`: `[𝔸^1, a z^2] · [𝔸^1, -a z^2] = 𝕃` and `[𝔸^1, a z^2]` is a unit. -/
theorem example_4_12_unit_aux [CharZero k] (a : k) (ha : a ≠ 0) :
    let φp : MvPolynomial (Fin 1) k := MvPolynomial.C a * MvPolynomial.X 0 ^ 2
    let φm : MvPolynomial (Fin 1) k := MvPolynomial.C (-a) * MvPolynomial.X 0 ^ 2
    Kι _ true (K0.push (ConsSet.univ k 1).toPt (K0.phased (ConsSet.univ k 1) φp (fun h => by simp at h))) *
      Kι _ true (K0.push (ConsSet.univ k 1).toPt (K0.phased (ConsSet.univ k 1) φm (fun h => by simp at h))) =
      KL _ true 1 ∧
    IsUnit (Kι _ true (K0.push (ConsSet.univ k 1).toPt
      (K0.phased (ConsSet.univ k 1) φp (fun h => by simp at h)))) := by
  intro φp φm
  have hmul : Kι _ true (K0.push (ConsSet.univ k 1).toPt
        (K0.phased (ConsSet.univ k 1) φp (fun h => by simp at h))) *
      Kι _ true (K0.push (ConsSet.univ k 1).toPt
        (K0.phased (ConsSet.univ k 1) φm (fun h => by simp at h))) =
      KL _ true 1 := by
    rw [phased_eq_cls_affPhased 1 φp, phased_eq_cls_affPhased 1 φm, ← map_mul, affPhased_mul,
      KL_one_eq_Kι_L]
    congr 1
    have hren :
        MvPolynomial.rename (fun _ : Fin 1 => (0 : Fin 2)) φp +
          MvPolynomial.rename (fun _ : Fin 1 => (1 : Fin 2)) φm =
        MvPolynomial.C a * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (-a) * MvPolynomial.X 1 ^ 2 := by
      simp [φp, φm, map_mul, map_pow]
    rw [hren, affPhased_quad_eq_prod a, affPhased_prod_eq_L a ha]
  refine ⟨hmul, ?_⟩
  rw [isUnit_iff_exists_inv]
  refine ⟨Kι _ true (K0.push (ConsSet.univ k 1).toPt
      (K0.phased (ConsSet.univ k 1) φm (fun h => by simp at h))) *
      KL _ true (-1), ?_⟩
  rw [← mul_assoc, hmul, KR.L_mul_L_neg]

end WeilUnit

end SpecializingHK.PaperIII.Section4
