import SpecializingHK.PaperIII.Section4.RelClassAux1

/-! Classes of constructible presentations for fibre products and zero-phase affine spaces. -/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] [CharZero k] {D : ConsSet k}

private def presentationPart (P : ConsPres D true) (i : P.set.partition.index) :
    {Y : RelVar D // true = true ∨ Y.phase = 0} :=
  Adm.push P.proj
    ({ (P.set.pieceAdm true i).1 with
       phase := (P.set.pieceAdm true i).1.map.appTop.hom (polyPhase P.phase) } : RelVar P.set).admExp

private def presentationPartHom (P : ConsPres D true) (i : P.set.partition.index) :
    (presentationPart P i).1.Y.X ⟶ Aff k (D.dim + P.N) :=
  (P.set.pieceAdm true i).1.map

private instance (P : ConsPres D true) (i : P.set.partition.index) :
    IsImmersion (presentationPartHom P i) :=
  reducedLocallyClosedInclusion_isImmersion _ _

private theorem presentationPartHom_range (P : ConsPres D true) (i : P.set.partition.index) :
    Set.range (presentationPartHom P i) = P.set.partition.piece i :=
  reducedLocallyClosedInclusion_range _ _

private theorem presentationPartHom_partition (P : ConsPres D true) (x : Aff k (D.dim + P.N)) :
    x ∈ P.Z ↔ ∃! i, x ∈ Set.range (presentationPartHom P i) := by
  simp only [presentationPartHom_range]
  exact P.set.partition.partition x

private theorem cls_eq_presentationParts (P : ConsPres D true) :
    P.cls = ∑ i, K0.cls (presentationPart P i) :=
  P.cls_eq_sum (presentationPart P) (presentationPartHom P) (fun _ => rfl) (fun _ => rfl)
    (fun i y => (P.set.pieceAdm true i).1.mem y) (presentationPartHom_partition P)

attribute [local instance] schemeReduction_isReduced schemeReductionMap_isClosedImmersion

private def reducedIsoOfPullback {X Y Z W : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {l : W ⟶ X} {r : W ⟶ Y} [IsReduced W] (h : IsPullback l r f g) :
    reducedPullback f g ≅ W := by
  let f₀ : reducedPullback f g ⟶ pullback f g := schemeReductionMap (pullback f g)
  letI : IsReduced (pullback f g) := isReduced_of_isOpenImmersion h.isoPullback.inv
  let g₀ : pullback f g ⟶ reducedPullback f g := schemeReductionLift (𝟙 (pullback f g))
  have hg : g₀ ≫ f₀ = 𝟙 _ := schemeReductionLift_fac _
  letI : Mono f₀ := inferInstanceAs (Mono (schemeReductionMap (pullback f g)))
  let i : reducedPullback f g ≅ pullback f g :=
    ⟨f₀, g₀, (cancel_mono f₀).mp (by rw [Category.assoc, hg, Category.comp_id, Category.id_comp]), hg⟩
  exact i ≪≫ h.isoPullback.symm

private theorem reducedIsoOfPullback_fst {X Y Z W : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {l : W ⟶ X} {r : W ⟶ Y} [IsReduced W] (h : IsPullback l r f g) :
    (reducedIsoOfPullback h).hom ≫ l = reducedPullbackFst f g := by
  change (schemeReductionMap (pullback f g) ≫ h.isoPullback.inv) ≫ l = _
  rw [Category.assoc, h.isoPullback_inv_fst]
  rfl

private theorem reducedIsoOfPullback_snd {X Y Z W : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {l : W ⟶ X} {r : W ⟶ Y} [IsReduced W] (h : IsPullback l r f g) :
    (reducedIsoOfPullback h).hom ≫ r = reducedPullbackSnd f g := by
  change (schemeReductionMap (pullback f g) ≫ h.isoPullback.inv) ≫ r = _
  rw [Category.assoc, h.isoPullback_inv_snd]
  rfl

set_option maxHeartbeats 1600000 in
/-- A presentation on the affine fibre product represents the product of the two classes when
its carrier is the intersection of the pullbacks and its phase is the sum of the pullbacks. -/
theorem ConsPres.cls_eq_mul_of_coordinates (P Q W : ConsPres D true)
    (l : Aff k (D.dim + W.N) ⟶ Aff k (D.dim + P.N))
    (r : Aff k (D.dim + W.N) ⟶ Aff k (D.dim + Q.N))
    (hpb : IsPullback l r P.proj.hom Q.proj.hom)
    (hb : l ≫ P.proj.hom = W.proj.hom)
    (hZ : W.Z = l ⁻¹' P.Z ∩ r ⁻¹' Q.Z)
    (hphase : polyPhase W.phase =
      l.appTop.hom (polyPhase P.phase) + r.appTop.hom (polyPhase Q.phase)) :
    W.cls = P.cls * Q.cls := by
  have : IsReduced (Aff k (D.dim + W.N)) := by
    apply (affine_isReduced_iff _).mpr
    change _root_.IsReduced (MvPolynomial (Fin (D.dim + W.N)) k)
    infer_instance
  change IsPullback l r (affProj D.dim P.N) (affProj D.dim Q.N) at hpb
  change l ≫ affProj D.dim P.N = affProj D.dim W.N at hb
  let I := P.set.partition.index × Q.set.partition.index
  let A (i : I) : {Y : RelVar D // true = true ∨ Y.phase = 0} :=
    ⟨(presentationPart P i.1).1.prod (presentationPart Q i.2).1, Or.inl rfl⟩
  let iso := reducedIsoOfPullback hpb
  let m (i : I) := reducedPullbackMap (presentationPart P i.1).1.map
    (presentationPart Q i.2).1.map (affProj D.dim P.N) (affProj D.dim Q.N)
    (presentationPartHom P i.1) (presentationPartHom Q i.2) rfl rfl
  let h (i : I) : (A i).1.Y.X ⟶ Aff k (D.dim + W.N) := m i ≫ iso.hom
  have hi (i : I) : IsImmersion (h i) := by
    have hm : IsImmersion (m i) := reducedPullbackMap_immersion (presentationPart P i.1).1.map
      (presentationPart Q i.2).1.map (affProj D.dim P.N) (affProj D.dim Q.N)
      (presentationPartHom P i.1) (presentationPartHom Q i.2) rfl rfl
    change IsImmersion (m i ≫ iso.hom)
    infer_instance
  have hl (i : I) : h i ≫ l = RelVar.prodFst (presentationPart P i.1).1
      (presentationPart Q i.2).1 ≫ presentationPartHom P i.1 := by
    change (m i ≫ (reducedIsoOfPullback hpb).hom) ≫ l = _
    erw [Category.assoc, reducedIsoOfPullback_fst hpb]
    dsimp only [m]
    erw [reducedPullbackMap_fst]
    rfl
  have hr (i : I) : h i ≫ r = RelVar.prodSnd (presentationPart P i.1).1
      (presentationPart Q i.2).1 ≫ presentationPartHom Q i.2 := by
    change (m i ≫ (reducedIsoOfPullback hpb).hom) ≫ r = _
    erw [Category.assoc, reducedIsoOfPullback_snd hpb]
    dsimp only [m]
    erw [reducedPullbackMap_snd]
    rfl
  have hrange (i : I) : Set.range (h i) =
      l ⁻¹' Set.range (presentationPartHom P i.1) ∩ r ⁻¹' Set.range (presentationPartHom Q i.2) := by
    change Set.range (iso.hom ∘ m i) = _
    rw [Set.range_comp]
    have h₁ : (presentationPart P i.1).1.map = presentationPartHom P i.1 ≫ affProj D.dim P.N := rfl
    have h₂ : (presentationPart Q i.2).1.map = presentationPartHom Q i.2 ≫ affProj D.dim Q.N := rfl
    have hh := reducedPullbackMap_range _ _ _ _ _ _ h₁ h₂
    calc
      _ = iso.hom '' (_ ⁻¹' Set.range (presentationPartHom P i.1) ∩
          _ ⁻¹' Set.range (presentationPartHom Q i.2)) := congrArg (iso.hom '' ·) hh
      _ = _ := by
        rw [← reducedIsoOfPullback_fst hpb, ← reducedIsoOfPullback_snd hpb]
        change iso.hom '' (iso.hom ⁻¹'
          (l ⁻¹' Set.range (presentationPartHom P i.1) ∩ r ⁻¹' Set.range (presentationPartHom Q i.2))) = _
        exact Set.image_preimage_eq _ iso.hom.surjective
  have hpart (z : Aff k (D.dim + W.N)) : z ∈ W.Z ↔ ∃! i, z ∈ Set.range (h i) := by
    simp only [hZ, Set.mem_inter_iff, Set.mem_preimage, hrange]
    constructor
    · rintro ⟨hP, hQ⟩
      obtain ⟨i, hi, huniq⟩ := (presentationPartHom_partition P (l z)).mp hP
      obtain ⟨j, hj, huniq'⟩ := (presentationPartHom_partition Q (r z)).mp hQ
      exact ⟨(i, j), ⟨hi, hj⟩, fun ij hij => Prod.ext (huniq _ hij.1) (huniq' _ hij.2)⟩
    · rintro ⟨ij, hij, _⟩
      exact ⟨P.set.partition_subset ij.1 ((presentationPartHom_range P ij.1).subset hij.1),
        Q.set.partition_subset ij.2 ((presentationPartHom_range Q ij.2).subset hij.2)⟩
  rw [W.cls_eq_sum A h, cls_eq_presentationParts P, cls_eq_presentationParts Q,
    Finset.sum_mul_sum]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact (K0.cls_mul_cls _ _).symm
  · intro i
    change h i ≫ affProj D.dim W.N = _
    erw [← hb, ← Category.assoc, hl, Category.assoc]
    rfl
  · intro i
    rw [hphase, map_add]
    have hf := congrArg
      (fun f : (A i).1.Y.X ⟶ Aff k (D.dim + P.N) => f.appTop.hom (polyPhase P.phase)) (hl i)
    have hg := congrArg
      (fun f : (A i).1.Y.X ⟶ Aff k (D.dim + Q.N) => f.appTop.hom (polyPhase Q.phase)) (hr i)
    exact congrArg₂ (· + ·)
      ((appTop_comp_apply (h i) l (polyPhase P.phase)).symm.trans
        (hf.trans (appTop_comp_apply _ _ _)))
      ((appTop_comp_apply (h i) r (polyPhase Q.phase)).symm.trans
        (hg.trans (appTop_comp_apply _ _ _)))
  · intro i y
    have hm : h i y ∈ Set.range (h i) := Set.mem_range_self y
    rw [hrange] at hm
    rw [hZ]
    exact ⟨P.set.partition_subset i.1 ((presentationPartHom_range P i.1).subset hm.1),
      Q.set.partition_subset i.2 ((presentationPartHom_range Q i.2).subset hm.2)⟩
  · exact hpart

omit [CharZero k] in
private theorem push_id {e : Bool} (a : K0 D e) :
    K0.push (ConsSet.Hom.id D) a = a := by
  induction a using K0.induction_on with
  | zero => exact map_zero _
  | add a b ha hb => rw [map_add, ha, hb]
  | neg a ha => rw [map_neg, ha]
  | cls Y =>
    rw [K0.push_cls]
    apply K0.cls_iso
    exact ⟨Iso.refl _, by change 𝟙 _ ≫ Y.1.map = Y.1.map ≫ 𝟙 _; simp, rfl⟩

/-- A zero-phase presentation whose carrier is its whole base and whose projection is the
identity represents the multiplicative unit. -/
theorem ConsPres.cls_univ_zero_of_id {d : ℕ} (P : ConsPres (ConsSet.univ k d) true)
    (hN : P.N = 0)
    (hZ : P.Z = Set.univ)
    (hphase : P.phase = 0) : P.cls = 1 := by
  obtain ⟨N, Z, hZc, hZover, phase, hPhaseZero⟩ := P
  cases hN
  change Z = Set.univ at hZ
  change phase = 0 at hphase
  subst Z
  subst phase
  let P : ConsPres (ConsSet.univ k d) true := ⟨0, Set.univ, hZc, hZover, 0, hPhaseZero⟩
  have hproj : P.proj = ConsSet.Hom.id (ConsSet.univ k d) := by
    have h : affProj (k := k) d 0 = 𝟙 (Aff k d) := by
      rw [affProj, ← Spec.map_id]
      congr 1
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro x
        simp
      · intro i
        simp
    change @ConsSet.Hom.mk k _ (ConsSet.univ k d) (ConsSet.univ k d) (affProj d 0) _ _ =
      @ConsSet.Hom.mk k _ (ConsSet.univ k d) (ConsSet.univ k d) (𝟙 (Aff k d)) _ _
    congr 1
  change K0.push P.proj (K0.phased P.set 0 (fun _ => rfl)) = 1
  rw [K0.phased_zero, hproj]
  exact push_id 1


set_option maxHeartbeats 900000 in
/-- A zero-phase cylinder over a constructible base represents the affine-line class. -/
theorem ConsPres.cls_line_of_cylinder (P : ConsPres D true)
    (hN : P.N = 1) (hZ : P.Z = P.proj.hom ⁻¹' D.carrier) (hphase : P.phase = 0) :
    P.cls = K0.L D true := by
  obtain ⟨N, Z, hZc, hZover, phase, hPhaseZero⟩ := P
  cases hN
  change Z = affProj D.dim 1 ⁻¹' D.carrier at hZ
  change phase = 0 at hphase
  subst phase
  let P : ConsPres D true := ⟨1, Z, hZc, hZover, 0, hPhaseZero⟩
  let A (i : D.partition.index) : {Y : RelVar D // true = true ∨ Y.phase = 0} :=
    ⟨(D.pieceAdm true i).1.timesLine0, Or.inl rfl⟩
  let ι (i : D.partition.index) := (D.pieceAdm true i).1.map
  let f (i : D.partition.index) : (A i).1.Y.X ⟶ Aff k (D.dim + 1) :=
    timesLineToAff _ (ι i) (D.pieceAdm true i).1.over
  have hf (i : D.partition.index) : IsImmersion (f i) := by
    have hi : IsImmersion (ι i) := reducedLocallyClosedInclusion_isImmersion _ _
    exact timesLineToAff_isImmersion _ _ _
  have hproj (i : D.partition.index) : f i ≫ affProj D.dim 1 = (A i).1.map := by
    change f i ≫ renameMap (k := k) Fin.castSucc = _
    exact timesLineToAff_fst _ _ _
  have hrange (i : D.partition.index) : Set.range (f i) =
      (affProj (k := k) D.dim 1) ⁻¹' D.partition.piece i := by
    apply (timesLineToAff_range _ (ι i) _).trans
    exact congrArg (affProj (k := k) D.dim 1 ⁻¹' ·) (reducedLocallyClosedInclusion_range _ _)
  change P.cls = _
  rw [P.cls_eq_sum A f]
  · rfl
  · exact hproj
  · intro i
    change (f i).appTop.hom (polyPhase 0) =
      (RelVar.timesLineFst (D.pieceAdm true i).1).appTop.hom 0
    simp [polyPhase]
    rfl
  · intro i y
    change f i y ∈ Z
    rw [hZ]
    exact Set.preimage_mono (D.partition_subset i) ((hrange i).subset (Set.mem_range_self y))
  · intro x
    change x ∈ Z ↔ _
    simp_rw [hZ, hrange, Set.mem_preimage]
    exact D.partition.partition _

end SpecializingHK.PaperIII.Section4
