import SpecializingHK.PaperIII.Section4.RelAux3
import SpecializingHK.PaperIII.Section4.RelAux4

/-! # Pulling back constructible coefficient loci along polynomial maps -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k]

/-- Extend a polynomial map by the identity on a final block of coordinates. -/
def liftPolyAlg {m m' : ℕ} (g : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin m') k)
    (d : ℕ) : MvPolynomial (Fin (m + d)) k →ₐ[k] MvPolynomial (Fin (m' + d)) k :=
  MvPolynomial.aeval (Fin.append
    (fun i => MvPolynomial.rename (Fin.castAdd d) (g (MvPolynomial.X i)))
    (fun i => MvPolynomial.X (Fin.natAdd m' i)))

/-- A polynomial map over the ground field induces a morphism of its affine spaces. -/
theorem specMap_algHom_over {m m' : ℕ}
    (g : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin m') k) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ affStr k m = affStr k m' := by
  rw [affStr, affStr, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext g.commutes)

/-- The lifted polynomial map acts on the first coordinates and preserves the final coordinates. -/
theorem liftPoly_tuplePoint {m m' d : ℕ} {F : Type} [Field F] [Algebra k F]
    (g : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin m') k)
    (v : Fin m' → F) (w : Fin d → F) :
    (Spec.map (CommRingCat.ofHom (liftPolyAlg g d).toRingHom)) (tuplePoint (Fin.append v w)) =
      tuplePoint (k := k) (Fin.append (fun i => MvPolynomial.aeval v (g (MvPolynomial.X i))) w) := by
  rw [specMap_algHom_tuplePoint]
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [liftPolyAlg, MvPolynomial.aeval_rename, Function.comp_def]
  · simp [liftPolyAlg]

private theorem liftPoly_pushout {m m' : ℕ}
    (g : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin m') k) (d : ℕ) :
    IsPushout
      (CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castAdd d : Fin m → Fin (m + d))).toRingHom)
      (CommRingCat.ofHom g.toRingHom)
      (CommRingCat.ofHom (liftPolyAlg g d).toRingHom)
      (CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castAdd d : Fin m' → Fin (m' + d))).toRingHom) := by
  have hcomm :
      CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castAdd d : Fin m → Fin (m + d))).toRingHom ≫
          CommRingCat.ofHom (liftPolyAlg g d).toRingHom =
        CommRingCat.ofHom g.toRingHom ≫
          CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castAdd d : Fin m' → Fin (m' + d))).toRingHom := by
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro x; simp
    · intro i; simp [liftPolyAlg]
  let t : PushoutCocone
      (CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castAdd d : Fin m → Fin (m + d))).toRingHom)
      (CommRingCat.ofHom g.toRingHom) := PushoutCocone.mk _ _ hcomm
  apply IsPushout.of_isColimit (c := t)
  apply PushoutCocone.isColimitAux'
  intro s
  let desc : MvPolynomial (Fin (m' + d)) k →+* s.pt :=
    MvPolynomial.eval₂Hom (s.inr.hom.comp MvPolynomial.C)
      (Fin.append (fun i => s.inr.hom (MvPolynomial.X i))
        (fun j => s.inl.hom (MvPolynomial.X (Fin.natAdd m j))))
  have hs (f : MvPolynomial (Fin m) k) :
      s.inl.hom (MvPolynomial.rename (Fin.castAdd d) f) = s.inr.hom (g f) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) f
  have hdesc (f : MvPolynomial (Fin m') k) :
      desc (MvPolynomial.rename (Fin.castAdd d) f) = s.inr.hom f := by
    have he : desc.comp (MvPolynomial.rename (Fin.castAdd d)).toRingHom = s.inr.hom := by
      apply MvPolynomial.ringHom_ext
      · intro x; simp [desc]
      · intro i; simp [desc]
    exact DFunLike.congr_fun he f
  refine ⟨CommRingCat.ofHom desc, ?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro x
      simpa [t, desc] using (hs (MvPolynomial.C x)).symm
    · intro i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simpa [t, liftPolyAlg, hdesc] using (hs (MvPolynomial.X i)).symm
      · simp [t, desc, liftPolyAlg]
  · exact CommRingCat.hom_ext (RingHom.ext hdesc)
  · intro f hl hr
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro x
      simpa [t, desc] using DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) (MvPolynomial.C x)
    · intro i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simpa [t, desc] using
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) (MvPolynomial.X i)
      · simpa [t, desc, liftPolyAlg] using
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hl) (MvPolynomial.X (Fin.natAdd m j))

/-- Extending a polynomial map by the identity induces a pullback square of affine spaces. -/
theorem liftPoly_isPullback {m m' : ℕ}
    (g : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin m') k) (d : ℕ) :
    IsPullback (Spec.map (CommRingCat.ofHom (liftPolyAlg g d).toRingHom))
      (affProj (k := k) m' d) (affProj (k := k) m d) (Spec.map (CommRingCat.ofHom g.toRingHom)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (liftPoly_pushout g d)

variable [CharZero k]

attribute [local instance] reducedLocallyClosedScheme_isReduced
  reducedLocallyClosedInclusion_isImmersion reducedPullback_isReduced
  schemeReductionMap_isClosedImmersion

set_option maxHeartbeats 1500000 in
/-- In a pullback square of affine spaces, the pullback of a constructible class is the class
of the inverse image of its constructible set. -/
theorem K0.pull_consClass_of_isPullback {m m' : ℕ} {C C' : ConsSet k}
    (ρ : ConsSet.Hom (ConsSet.univ k m') (ConsSet.univ k m))
    (π : ConsSet.Hom C (ConsSet.univ k m)) (π' : ConsSet.Hom C' (ConsSet.univ k m'))
    (τ : Aff k C'.dim ⟶ Aff k C.dim) (s : IsPullback τ π'.hom π.hom ρ.hom)
    (hC : C'.carrier = τ ⁻¹' C.carrier) :
    K0.pull ρ (K0.consClass (e := false) π) = K0.consClass π' := by
  let D' := ConsSet.univ k m'
  let I := C.partition.index
  let B (i : I) : Adm C false := C.pieceAdm false i
  let W := RelVar.affineBase k m'
  let j (i : I) : (B i).1.Y.X ⟶ Aff k C.dim := (B i).1.map
  have hjImm (i : I) : IsImmersion (j i) :=
    reducedLocallyClosedInclusion_isImmersion _ _
  have hjRange (i : I) : Set.range (j i) = C.partition.piece i :=
    reducedLocallyClosedInclusion_range _ _
  let A (i : I) : Adm D' false := ((B i).push π).pullPiece ρ W
  let emb (i : I) : (A i).1.Y.X ⟶ Aff k C'.dim :=
    reducedPullbackMap (j i ≫ π.hom) (W.map ≫ ρ.hom)
        π.hom ρ.hom (j i) W.map rfl rfl ≫
      schemeReductionMap _ ≫ s.isoPullback.inv
  have hembImm (i : I) : IsImmersion (emb i) := by
    dsimp only [emb]
    have := hjImm i
    have : IsImmersion W.map := by dsimp [W, RelVar.affineBase]; infer_instance
    have := reducedPullbackMap_immersion (j i ≫ π.hom) (W.map ≫ ρ.hom)
      π.hom ρ.hom (j i) W.map rfl rfl
    infer_instance
  have hembOver (i : I) : emb i ≫ π'.hom = (A i).1.map := by
    dsimp only [emb]
    rw [Category.assoc, Category.assoc, s.isoPullback_inv_snd]
    change _ ≫ reducedPullbackSnd π.hom ρ.hom = _
    rw [reducedPullbackMap_snd]
    rfl
  have hembRange (i : I) : Set.range (emb i) = τ ⁻¹' C.partition.piece i := by
    let μ := pullback.map (j i ≫ π.hom) (W.map ≫ ρ.hom)
      π.hom ρ.hom (j i) W.map (𝟙 _) (Category.comp_id _) (Category.comp_id _)
    have heq : emb i = schemeReductionMap _ ≫ μ ≫ s.isoPullback.inv := by
      dsimp only [emb]
      rw [← Category.assoc, reducedPullbackMap_reduction, Category.assoc]
    rw [heq]
    change Set.range ((s.isoPullback.inv ∘ μ) ∘ schemeReductionMap _) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr (schemeReductionMap_surjective _), Set.image_univ,
      Set.range_comp, Scheme.Pullback.range_map, hjRange,
      show Set.range W.map = Set.univ from Set.range_id,
      Set.preimage_univ, Set.inter_univ]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa only [Set.mem_preimage, ← Scheme.Hom.comp_apply, s.isoPullback_inv_fst] using hu
    · intro hx
      refine ⟨s.isoPullback.hom x, ?_, ?_⟩
      · simpa only [Set.mem_preimage, ← Scheme.Hom.comp_apply, s.isoPullback_hom_fst] using hx
      · rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
        rfl
  have hmem (i : I) (y : (A i).1.Y.X) : emb i y ∈ C'.carrier := by
    have hy : emb i y ∈ Set.range (emb i) := ⟨y, rfl⟩
    rw [hembRange] at hy
    rw [hC]
    exact C.partition_subset i hy
  have hpart (x : Aff k C'.dim) : x ∈ C'.carrier ↔ ∃! i, x ∈ Set.range (emb i) := by
    simp_rw [hC, hembRange, Set.mem_preimage]
    exact C.partition.partition (τ x)
  let P (i : I) : Adm C' false :=
    ⟨⟨(A i).1.Y, emb i, by rw [← π'.over, ← Category.assoc, hembOver, (A i).1.over],
      hmem i, 0⟩, Or.inr rfl⟩
  have hP : (1 : K0 C' false) = ∑ i, K0.cls (P i) := by
    rw [← K0.phased_zero]
    have h := K0.phased_immersed_partition (e := false) C' 0 (fun _ => rfl)
      (fun i => (A i).1.Y) emb (fun i => (P i).1.over)
      (fun i => by rintro _ ⟨y, rfl⟩; exact hmem i y) hpart
    simpa only [polyPhase, map_zero] using h
  rw [K0.consClass, K0.consClass, hP, map_sum]
  change K0.pull ρ (K0.push π (∑ i, K0.cls (B i))) =
    ∑ i, K0.push π' (K0.cls (P i))
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [K0.push_cls, K0.push_cls, K0.pull_cls_affine]
  apply K0.cls_iso
  refine ⟨Iso.refl _, ?_, ?_⟩
  · change 𝟙 _ ≫ (emb i ≫ π'.hom) = (A i).1.map
    rw [Category.id_comp, hembOver]
  · change (𝟙 _ : (A i).1.Y.X ⟶ _).appTop.hom 0 = (A i).1.phase
    rw [map_zero]
    exact ((A i).2.resolve_left (by decide)).symm

end SpecializingHK.PaperIII.Section4
