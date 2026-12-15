import SpecializingHK.PaperIII.Section4.BaseChangeK

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] reducedPullback_isReduced

private def reducedPullbackCancelMonoIso {X Y Z W : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (i : Z ⟶ W) [Mono i] (w : Y ⟶ W) (hw : w = g ≫ i) :
    { I : reducedPullback (f ≫ i) w ≅ reducedPullback f g //
      I.hom ≫ reducedPullbackFst f g = reducedPullbackFst (f ≫ i) w ∧
      I.hom ≫ reducedPullbackSnd f g = reducedPullbackSnd (f ≫ i) w } := by
  let a := reducedPullbackLift f g (reducedPullbackFst (f ≫ i) w)
    (reducedPullbackSnd (f ≫ i) w) (by
      apply (cancel_mono i).mp
      rw [Category.assoc, Category.assoc, ← hw, reducedPullback_condition])
  let b := reducedPullbackLift (f ≫ i) w (reducedPullbackFst f g) (reducedPullbackSnd f g) (by
    rw [hw, ← Category.assoc, ← Category.assoc, reducedPullback_condition])
  have ha₁ : a ≫ reducedPullbackFst f g = reducedPullbackFst (f ≫ i) w :=
    reducedPullbackLift_fst _ _ _ _ _
  have ha₂ : a ≫ reducedPullbackSnd f g = reducedPullbackSnd (f ≫ i) w :=
    reducedPullbackLift_snd _ _ _ _ _
  have hb₁ : b ≫ reducedPullbackFst (f ≫ i) w = reducedPullbackFst f g :=
    reducedPullbackLift_fst _ _ _ _ _
  have hb₂ : b ≫ reducedPullbackSnd (f ≫ i) w = reducedPullbackSnd f g :=
    reducedPullbackLift_snd _ _ _ _ _
  refine ⟨⟨a, b, ?_, ?_⟩, ha₁, ha₂⟩
  · apply reducedPullback_hom_ext (f ≫ i) w
    · rw [Category.id_comp, Category.assoc, hb₁, ha₁]
    · rw [Category.id_comp, Category.assoc, hb₂, ha₂]
  · apply reducedPullback_hom_ext f g
    · rw [Category.id_comp, Category.assoc, ha₁, hb₁]
    · rw [Category.id_comp, Category.assoc, ha₂, hb₂]

/-- Pulling back along a composite gives the iterated reduced pullback, with the same maps to the source and the final base. -/
def reducedPullbackCompIso {X Y Z W : Scheme.{0}}
    (f : X ⟶ Z) (g : Y ⟶ Z) (h : W ⟶ Y) (w : W ⟶ Z) (hw : w = h ≫ g) :
    { I : reducedPullback f w ≅ reducedPullback (reducedPullbackSnd f g) h //
      I.hom ≫ reducedPullbackFst (reducedPullbackSnd f g) h ≫ reducedPullbackFst f g =
        reducedPullbackFst f w ∧
      I.hom ≫ reducedPullbackSnd (reducedPullbackSnd f g) h = reducedPullbackSnd f w } := by
  let a := reducedPullbackLift f g (reducedPullbackFst f w) (reducedPullbackSnd f w ≫ h) (by
    rw [Category.assoc, ← hw, reducedPullback_condition])
  have ha₁ : a ≫ reducedPullbackFst f g = reducedPullbackFst f w :=
    reducedPullbackLift_fst _ _ _ _ _
  have ha₂ : a ≫ reducedPullbackSnd f g = reducedPullbackSnd f w ≫ h :=
    reducedPullbackLift_snd _ _ _ _ _
  let b := reducedPullbackLift (reducedPullbackSnd f g) h a (reducedPullbackSnd f w) ha₂
  have hb₁ : b ≫ reducedPullbackFst (reducedPullbackSnd f g) h = a :=
    reducedPullbackLift_fst _ _ _ _ _
  have hb₂ : b ≫ reducedPullbackSnd (reducedPullbackSnd f g) h = reducedPullbackSnd f w :=
    reducedPullbackLift_snd _ _ _ _ _
  let c := reducedPullbackLift f w
    (reducedPullbackFst (reducedPullbackSnd f g) h ≫ reducedPullbackFst f g)
    (reducedPullbackSnd (reducedPullbackSnd f g) h) (by
      rw [Category.assoc, reducedPullback_condition, ← Category.assoc,
        reducedPullback_condition, Category.assoc, ← hw])
  have hc₁ : c ≫ reducedPullbackFst f w =
      reducedPullbackFst (reducedPullbackSnd f g) h ≫ reducedPullbackFst f g :=
    reducedPullbackLift_fst _ _ _ _ _
  have hc₂ : c ≫ reducedPullbackSnd f w = reducedPullbackSnd (reducedPullbackSnd f g) h :=
    reducedPullbackLift_snd _ _ _ _ _
  have hbc₁ : b ≫ reducedPullbackFst (reducedPullbackSnd f g) h ≫ reducedPullbackFst f g =
      reducedPullbackFst f w := by rw [← Category.assoc, hb₁, ha₁]
  refine ⟨⟨b, c, ?_, ?_⟩, hbc₁, hb₂⟩
  · apply reducedPullback_hom_ext f w
    · rw [Category.id_comp, Category.assoc, hc₁, hbc₁]
    · rw [Category.id_comp, Category.assoc, hc₂, hb₂]
  · apply reducedPullback_hom_ext (reducedPullbackSnd f g) h
    · rw [Category.id_comp, Category.assoc, hb₁]
      apply reducedPullback_hom_ext f g
      · rw [Category.assoc, ha₁, hc₁]
      · rw [Category.assoc, ha₂, ← Category.assoc, hc₂, reducedPullback_condition]
    · rw [Category.id_comp, Category.assoc, hb₂, hc₂]

/-- The fibre of a relative variety at the image of a point, extended to the residue field of the point, is a reduced pullback. -/
def RelVar.fibreBaseChangeIso {k : Type} [Field k] {D : ConsSet k} (Y : RelVar D)
    {Z : Scheme.{0}} (ρ : Z ⟶ Aff k D.dim) (q : Z) :
    letI : Algebra (ResField D.dim (ρ q)) (Z.residueField q) := (ρ.residueFieldMap q).hom.toAlgebra
    { I : reducedPullback Y.map (Z.fromSpecResidueField q ≫ ρ) ≅
        ((Y.fibre (ρ q)).baseChange (Z.residueField q)).Y.X //
      I.hom ≫ (Y.fibre (ρ q) |>.baseChange (Z.residueField q)).Y.str =
        reducedPullbackSnd Y.map (Z.fromSpecResidueField q ≫ ρ) ∧
      I.hom ≫ reducedPullbackFst (Y.fibre (ρ q)).Y.str (Spec.map (ρ.residueFieldMap q)) ≫
        reducedPullbackFst Y.map ((Aff k D.dim).fromSpecResidueField (ρ q)) =
          reducedPullbackFst Y.map (Z.fromSpecResidueField q ≫ ρ) } := by
  dsimp only
  let I := reducedPullbackCompIso Y.map ((Aff k D.dim).fromSpecResidueField (ρ q))
    (Spec.map (ρ.residueFieldMap q)) (Z.fromSpecResidueField q ≫ ρ)
    (ρ.SpecMap_residueFieldMap_fromSpecResidueField q).symm
  exact ⟨I.1, I.2.2, I.2.1⟩

set_option maxHeartbeats 1000000 in
private def pullPieceFibreIso {k : Type} [Field k] {D D' : ConsSet k}
    (ρ : ConsSet.Hom D' D) (Y : RelVar D) (W : RelVar D') [IsImmersion W.map]
    (p' : Aff k D'.dim) (hp' : p' ∈ Set.range W.map) :
    letI : Algebra (ResField D.dim (ρ.hom p')) (ResField D'.dim p') :=
      (ρ.hom.residueFieldMap p').hom.toAlgebra
    RelVar.Iso ((Y.pullPiece ρ W).fibre p') ((Y.fibre (ρ.hom p')).baseChange (ResField D'.dim p')) := by
  letI : Algebra (ResField D.dim (ρ.hom p')) (ResField D'.dim p') :=
    (ρ.hom.residueFieldMap p').hom.toAlgebra
  let s := (Aff k D'.dim).fromSpecResidueField p'
  letI : IsReduced W.Y.X := W.Y.red
  let j := reducedImmersionLift W.map s (by
    rintro _ ⟨x, rfl⟩
    simpa only [s, Scheme.fromSpecResidueField_apply] using hp')
  have hj : j ≫ W.map = s := reducedImmersionLift_fac _ _ _
  let t := W.map ≫ ρ.hom
  have ht : s ≫ ρ.hom = j ≫ t := by rw [← hj, Category.assoc]
  let I := reducedPullbackCancelMonoIso (reducedPullbackSnd Y.map t) j W.map s hj.symm
  let J := reducedPullbackCompIso Y.map t j (s ≫ ρ.hom) ht
  let K := Y.fibreBaseChangeIso ρ.hom p'
  have hJ₁ : J.1.inv ≫ reducedPullbackFst Y.map (s ≫ ρ.hom) =
      reducedPullbackFst (reducedPullbackSnd Y.map t) j ≫ reducedPullbackFst Y.map t :=
    J.1.inv_comp_eq.mpr J.2.1.symm
  have hJ₂ : J.1.inv ≫ reducedPullbackSnd Y.map (s ≫ ρ.hom) =
      reducedPullbackSnd (reducedPullbackSnd Y.map t) j := J.1.inv_comp_eq.mpr J.2.2.symm
  have hstr : I.1.hom ≫ J.1.inv ≫ K.1.hom ≫
      ((Y.fibre (ρ.hom p')).baseChange (ResField D'.dim p')).Y.str =
        reducedPullbackSnd (reducedPullbackSnd Y.map t ≫ W.map) s := by
    rw [K.2.1, hJ₂, I.2.2]
  let a : ((Y.fibre (ρ.hom p')).baseChange (ResField D'.dim p')).Y.X ⟶
      (Y.fibre (ρ.hom p')).Y.X :=
    reducedPullbackFst (Y.fibre (ρ.hom p')).Y.str (Spec.map (ρ.hom.residueFieldMap p'))
  let b : (Y.fibre (ρ.hom p')).Y.X ⟶ Y.Y.X :=
    reducedPullbackFst Y.map ((Aff k D.dim).fromSpecResidueField (ρ.hom p'))
  have hK : K.1.hom ≫ a ≫ b = reducedPullbackFst Y.map (s ≫ ρ.hom) := K.2.2
  have hfst : (I.1.hom ≫ J.1.inv ≫ K.1.hom) ≫ a ≫ b =
      reducedPullbackFst (reducedPullbackSnd Y.map t ≫ W.map) s ≫ reducedPullbackFst Y.map t := by
    simp only [Category.assoc]
    rw [hK, hJ₁, ← Category.assoc I.1.hom, I.2.1]
  refine ⟨I.1.trans (J.1.symm.trans K.1), ?_, ?_⟩
  · change (I.1.hom ≫ J.1.inv ≫ K.1.hom) ≫
        (((Y.fibre (ρ.hom p')).baseChange (ResField D'.dim p')).Y.str ≫
          inv (affStr (ResField D'.dim p') 0)) =
      reducedPullbackSnd (reducedPullbackSnd Y.map t ≫ W.map) s ≫ _
    simpa only [Category.assoc] using
      congrArg (fun f => f ≫ inv (affStr (ResField D'.dim p') 0)) hstr
  · change (I.1.hom ≫ J.1.inv ≫ K.1.hom).appTop.hom
      (a.appTop.hom (b.appTop.hom Y.phase)) =
      (reducedPullbackFst (reducedPullbackSnd Y.map t ≫ W.map) s).appTop.hom
        ((reducedPullbackFst Y.map t).appTop.hom Y.phase)
    simp only [appTop_comp_apply', hfst]

/-- On a pulled-back relative class, the fibre at a point is scalar extension of the fibre at its image. -/
theorem K0.fibre_pull {k : Type} [Field k] {D D' : ConsSet k} {e : Bool}
    (ρ : ConsSet.Hom D' D) (p' : D'.carrier) (x : K0 D e) :
    letI : Algebra (ResField D.dim (ρ.hom p'.1)) (ResField D'.dim p'.1) :=
      (ρ.hom.residueFieldMap p'.1).hom.toAlgebra
    fibre p' (pull ρ x) = K0.baseChange (ResField D'.dim p'.1)
      (fibre ⟨ρ.hom p'.1, ρ.mapsTo _ p'.2⟩ x) := by
  let : Algebra (ResField D.dim (ρ.hom p'.1)) (ResField D'.dim p'.1) :=
    (ρ.hom.residueFieldMap p'.1).hom.toAlgebra
  change _ = K0.baseChange (ResField D'.dim p'.1) (fibre ⟨ρ.hom p'.1, ρ.mapsTo _ p'.2⟩ x)
  induction x using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]
  | cls Y =>
    have hpull : pull ρ (cls Y) = ∑ i : D'.partition.index,
        cls (Y.pullPiece ρ (D'.pieceAdm e i).1) := pullAdd_cls ρ Y
    rw [hpull, map_sum, fibre_cls ⟨ρ.hom p'.1, ρ.mapsTo _ p'.2⟩, K0.baseChange_cls]
    obtain ⟨i, hi, huniq⟩ := (D'.partition.partition p'.1).mp p'.2
    let W := (D'.pieceAdm e i).1
    have hW : IsImmersion W.map :=
      reducedLocallyClosedInclusion_isImmersion (D'.partition.piece i) (D'.partition.locallyClosed i)
    have hi' : p'.1 ∈ Set.range W.map := by
      change p'.1 ∈ Set.range (reducedLocallyClosedInclusion (D'.partition.piece i)
        (D'.partition.locallyClosed i))
      rw [reducedLocallyClosedInclusion_range]
      exact hi
    rw [Finset.sum_eq_single i]
    · rw [fibre_cls]
      exact cls_iso _ _ (pullPieceFibreIso ρ Y.1 W p'.1 hi')
    · intro j _ hji
      rw [fibre_cls]
      apply cls_empty
      apply RelVar.fibre_isEmpty_of_not_mem
      rintro ⟨z, hz⟩
      apply hji
      apply huniq
      have himage : p'.1 ∈ Set.range (D'.pieceAdm e j).1.map :=
        ⟨reducedPullbackSnd _ _ z, hz⟩
      change p'.1 ∈ Set.range (reducedLocallyClosedInclusion (D'.partition.piece j)
        (D'.partition.locallyClosed j)) at himage
      rwa [reducedLocallyClosedInclusion_range] at himage
    · simp

end SpecializingHK.PaperIII.Section4
