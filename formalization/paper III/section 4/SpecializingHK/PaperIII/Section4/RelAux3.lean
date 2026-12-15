import SpecializingHK.PaperIII.Section4.Exp

/-! # Compatibility of relative class operations with powers of the affine line and pull-back -/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DiamondIntegral.Section5
open Polynomial TensorProduct

namespace SpecializingHK.PaperIII.Section4

private theorem KR_L_mul_of {A : Type*} [CommRing A] [Algebra ℤ[X] A] (q r : ℚ) (a : A) :
    KR.L A q * KRm.of r a = KRm.of (q + r) a := by
  simp only [KR.L, KRm.of, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Lam.L_add]

private theorem KRm_map_L_mul {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℤ[X] A] [Algebra ℤ[X] B] (f : A →ₗ[ℤ[X]] B) (q : ℚ) (x : KR A) :
    KRm.map f (KR.L A q * x) = KR.L B q * KRm.map f x := by
  obtain ⟨n, s, a, _, rfl⟩ := KRm.exists_decomp x
  simp only [Finset.mul_sum, map_sum, KR_L_mul_of, KRm.map_of]

variable {k : Type} [Field k] {e : Bool} {D D' : ConsSet k}

/-- Push-forward commutes with multiplication by any rational power of the affine-line class. -/
theorem KR.push_KL_mul (ρ : ConsSet.Hom D' D) (q : ℚ) (x : KR (K0 D' e)) :
    KR.push ρ (KL D' e q * x) = KL D e q * KR.push ρ x :=
  KRm_map_L_mul (K0.pushLin ρ) q x

/-- The phase map commutes with multiplication by any rational power of the affine-line class. -/
theorem KR.phasePush_KL_mul (π : ConsSet.Hom D D') (φ : MvPolynomial (Fin D.dim) k)
    (q : ℚ) (x : KR (K0 D e)) :
    KR.phasePush π φ (KL D e q * x) = KL D' true q * KR.phasePush π φ x :=
  KRm_map_L_mul (K0.phasePushLin π φ) q x

attribute [local instance] reducedPullback_isReduced reducedLocallyClosedInclusion_isImmersion

/-- Affine space as a variety over itself, with zero phase. -/
def RelVar.affineBase (k : Type) [Field k] (n : ℕ) : RelVar (ConsSet.univ k n) where
  Y := Variety.aff n
  map := 𝟙 _
  «over» := Category.id_comp _
  mem := fun _ => Set.mem_univ _
  phase := 0

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a class to affine space takes its reduced fibre product with that space. -/
theorem K0.pull_cls_affine {n : ℕ} (ρ : ConsSet.Hom (ConsSet.univ k n) D) (Y : Adm D e) :
    K0.pull ρ (K0.cls Y) = K0.cls (Y.pullPiece ρ (RelVar.affineBase k n)) := by
  change K0.pullAdd ρ (K0.cls Y) = _
  rw [K0.pullAdd_cls]
  let C := ConsSet.univ k n
  let W := RelVar.affineBase k n
  let g (j : C.partition.index) := (C.pieceAdm e j).1.map
  have hg (j : C.partition.index) : g j ≫ ρ.hom = g j ≫ (W.map ≫ ρ.hom) := by
    change g j ≫ ρ.hom = g j ≫ (𝟙 _ ≫ ρ.hom)
    rw [Category.id_comp]
  let i (j : C.partition.index) :
      RelVar.Hom (Y.pullPiece ρ (C.pieceAdm e j).1).1 (Y.pullPiece ρ W).1 :=
    { hom := reducedPullbackMap Y.1.map (g j ≫ ρ.hom) Y.1.map (W.map ≫ ρ.hom)
        (𝟙 _) (g j) (Category.id_comp _).symm (hg j)
      «over» := by
        change reducedPullbackMap _ _ _ _ _ _ _ _ ≫
            (reducedPullbackSnd Y.1.map (W.map ≫ ρ.hom) ≫ W.map) =
          reducedPullbackSnd Y.1.map (g j ≫ ρ.hom) ≫ g j
        rw [← Category.assoc, reducedPullbackMap_snd, Category.assoc]
        change _ ≫ (g j ≫ 𝟙 _) = _
        rw [Category.comp_id]
      phase := by
        change (reducedPullbackMap _ _ _ _ _ _ _ _).appTop.hom
            ((reducedPullbackFst Y.1.map (W.map ≫ ρ.hom)).appTop.hom Y.1.phase) =
          (reducedPullbackFst Y.1.map (g j ≫ ρ.hom)).appTop.hom Y.1.phase
        rw [appTop_comp_apply', reducedPullbackMap_fst, Category.comp_id] }
  have hgImm (j : C.partition.index) : IsImmersion (g j) := by
    apply reducedLocallyClosedInclusion_isImmersion
  have hiImm (j : C.partition.index) : IsImmersion (i j).hom := by
    let _ := hgImm j
    change IsImmersion (reducedPullbackMap Y.1.map (g j ≫ ρ.hom) Y.1.map (W.map ≫ ρ.hom)
      (𝟙 _) (g j) (Category.id_comp _).symm (hg j))
    exact reducedPullbackMap_immersion _ _ _ _ _ _ _ _
  symm
  apply K0.cls_immersed_partition _ (fun j => Y.pullPiece ρ (C.pieceAdm e j).1) i
  intro x
  have hrange (j : C.partition.index) : x ∈ Set.range (i j).hom ↔
      reducedPullbackSnd Y.1.map (W.map ≫ ρ.hom) x ∈ C.partition.piece j := by
    change x ∈ Set.range (reducedPullbackMap Y.1.map (g j ≫ ρ.hom) Y.1.map (W.map ≫ ρ.hom)
      (𝟙 _) (g j) (Category.id_comp _).symm (hg j)) ↔ _
    rw [reducedPullbackMap_range, Scheme.Hom.id_base, TopCat.coe_id, Set.range_id,
      Set.preimage_univ, Set.univ_inter]
    have hgj : Set.range (g j) = C.partition.piece j :=
      reducedLocallyClosedInclusion_range (C.partition.piece j) (C.partition.locallyClosed j)
    exact Iff.of_eq (congrArg (fun S : Set (Aff k C.dim) =>
      reducedPullbackSnd Y.1.map (W.map ≫ ρ.hom) x ∈ S) hgj)
  obtain ⟨j, hj, hu⟩ :=
    (C.partition.partition (reducedPullbackSnd Y.1.map (W.map ≫ ρ.hom) x)).mp (Set.mem_univ _)
  exact ⟨j, (hrange j).2 hj, fun l hl => hu l ((hrange l).1 hl)⟩

attribute [local instance] schemeReduction_isReduced schemeReductionMap_isClosedImmersion

set_option backward.isDefEq.respectTransparency false in
private theorem reducedPullback_paste {X Z Z' T T' : Scheme.{0}} (f : X ⟶ Z)
    {g : Z' ⟶ Z} {h : Z' ⟶ T'} {p : Z ⟶ T} {q : T' ⟶ T} (s : IsPullback g h p q) :
    ∃ i : reducedPullback f g ≅ reducedPullback (f ≫ p) q,
      i.hom ≫ reducedPullbackFst (f ≫ p) q = reducedPullbackFst f g ∧
      i.hom ≫ reducedPullbackSnd (f ≫ p) q = reducedPullbackSnd f g ≫ h := by
  let e := ((IsPullback.of_hasPullback f g).paste_vert s).isoPullback
  let a := schemeReductionLift (schemeReductionMap _ ≫ e.hom)
  let b := schemeReductionLift (schemeReductionMap _ ≫ e.inv)
  have ha : a ≫ schemeReductionMap _ = schemeReductionMap _ ≫ e.hom := schemeReductionLift_fac _
  have hb : b ≫ schemeReductionMap _ = schemeReductionMap _ ≫ e.inv := schemeReductionLift_fac _
  let i : reducedPullback f g ≅ reducedPullback (f ≫ p) q :=
    { hom := a
      inv := b
      hom_inv_id := by
        apply (cancel_mono (schemeReductionMap (pullback f g))).mp
        rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, e.hom_inv_id, Category.comp_id,
          Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono (schemeReductionMap (pullback (f ≫ p) q))).mp
        rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, e.inv_hom_id, Category.comp_id,
          Category.id_comp] }
  refine ⟨i, ?_, ?_⟩
  · change a ≫ _ = _
    rw [reducedPullbackFst, ← Category.assoc, ha, Category.assoc]
    exact congrArg (schemeReductionMap _ ≫ ·) (IsPullback.isoPullback_hom_fst _)
  · change a ≫ _ = _
    rw [reducedPullbackSnd, ← Category.assoc, ha, Category.assoc]
    exact congrArg (schemeReductionMap _ ≫ ·) (IsPullback.isoPullback_hom_snd _)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem phasePush_pull₀ {m m' n n' : ℕ}
    (π : ConsSet.Hom (ConsSet.univ k m) (ConsSet.univ k n))
    (π' : ConsSet.Hom (ConsSet.univ k m') (ConsSet.univ k n'))
    (τ : ConsSet.Hom (ConsSet.univ k m') (ConsSet.univ k m))
    (ρ : ConsSet.Hom (ConsSet.univ k n') (ConsSet.univ k n))
    (s : IsPullback τ.hom π'.hom π.hom ρ.hom)
    (φ : MvPolynomial (Fin m) k) (φ' : MvPolynomial (Fin m') k)
    (hφ : τ.hom.appTop.hom (polyPhase φ) = polyPhase φ') (x : K0 (ConsSet.univ k m) e) :
    K0.phasePush π' φ' (K0.pull τ x) = K0.pull ρ (K0.phasePush π φ x) := by
  induction x using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]
  | cls Y =>
    rw [K0.pull_cls_affine, K0.phasePush_cls, K0.phasePush_cls, K0.pull_cls_affine]
    have s' : IsPullback ((RelVar.affineBase k m').map ≫ τ.hom) ((RelVar.affineBase k m').map ≫ π'.hom)
        π.hom ((RelVar.affineBase k n').map ≫ ρ.hom) := by
      change IsPullback (𝟙 _ ≫ τ.hom) (𝟙 _ ≫ π'.hom) π.hom (𝟙 _ ≫ ρ.hom)
      simp only [Category.id_comp]
      exact s
    obtain ⟨i, hi₁, hi₂⟩ := reducedPullback_paste Y.1.map s'
    apply K0.cls_iso
    refine { iso := i, «over» := ?_, phase := ?_ }
    · change i.hom ≫ (reducedPullbackSnd (Y.1.map ≫ π.hom) ((RelVar.affineBase k n').map ≫ ρ.hom) ≫
          (RelVar.affineBase k n').map) =
        (reducedPullbackSnd Y.1.map ((RelVar.affineBase k m').map ≫ τ.hom) ≫
          (RelVar.affineBase k m').map) ≫ π'.hom
      rw [← Category.assoc, hi₂, Category.assoc]
      simp only [RelVar.affineBase, Category.comp_id, Category.id_comp]
    · let f := reducedPullbackFst Y.1.map ((RelVar.affineBase k m').map ≫ τ.hom)
      let g := reducedPullbackSnd Y.1.map ((RelVar.affineBase k m').map ≫ τ.hom)
      let f' := reducedPullbackFst (Y.1.map ≫ π.hom) ((RelVar.affineBase k n').map ≫ ρ.hom)
      change i.hom.appTop.hom (f'.appTop.hom
          (Y.1.phase + Y.1.map.appTop.hom (polyPhase φ))) =
        f.appTop.hom Y.1.phase + (g ≫ (RelVar.affineBase k m').map).appTop.hom (polyPhase φ')
      have hf : i.hom ≫ f' = f := hi₁
      have hg : f ≫ Y.1.map = (g ≫ (RelVar.affineBase k m').map) ≫ τ.hom := by
        rw [Category.assoc]
        exact reducedPullback_condition _ _
      rw [appTop_comp_apply', hf, map_add, appTop_comp_apply', hg, ← appTop_comp_apply', hφ]

/-- In a cartesian square of affine spaces, pull-back commutes with adding a phase and pushing forward. -/
theorem KR.phasePush_pull {m m' n n' : ℕ}
    (π : ConsSet.Hom (ConsSet.univ k m) (ConsSet.univ k n))
    (π' : ConsSet.Hom (ConsSet.univ k m') (ConsSet.univ k n'))
    (τ : ConsSet.Hom (ConsSet.univ k m') (ConsSet.univ k m))
    (ρ : ConsSet.Hom (ConsSet.univ k n') (ConsSet.univ k n))
    (s : IsPullback τ.hom π'.hom π.hom ρ.hom)
    (φ : MvPolynomial (Fin m) k) (φ' : MvPolynomial (Fin m') k)
    (hφ : τ.hom.appTop.hom (polyPhase φ) = polyPhase φ') (x : KR (K0 (ConsSet.univ k m) e)) :
    KR.phasePush π' φ' (KR.pull τ x) = KR.pull ρ (KR.phasePush π φ x) := by
  obtain ⟨n₀, s₀, a, _, rfl⟩ := KRm.exists_decomp x
  simp only [KR.phasePush, KR.pull, map_sum, KRm.map_of]
  refine Finset.sum_congr rfl fun r _ => congrArg (KRm.of ((r : ℚ) - n₀)) ?_
  exact phasePush_pull₀ π π' τ ρ s φ φ' hφ (a r)

end SpecializingHK.PaperIII.Section4
