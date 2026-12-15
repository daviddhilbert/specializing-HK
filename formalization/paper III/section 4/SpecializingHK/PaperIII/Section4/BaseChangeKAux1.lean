import SpecializingHK.PaperIII.Section4.Functorial

/-!
# Auxiliary lemmas for `BaseChangeK.lean` (Part 1: varieties and `K_0` base change)

This file develops the geometric base change of varieties and constructible sets along a field
extension `k → k'`:

* functoriality, isomorphism invariance, scissor compatibility, `× 𝔸^1` compatibility, product
  compatibility, and point preservation for `RelVar.baseChange`;
* the additive base-change map `K0.baseChangeAdd : K0 (pt k) e →+ K0 (pt k') e` and its
  multiplicativity and preservation of `1` and `𝕃`;
* the base-change morphism `affBaseChange k' m : 𝔸^m_{k'} → 𝔸^m_k`, its universal property as
  `𝔸^m_k ×_{Spec k} Spec k'`, the base change `ConsSet.baseChange k' Z` of a constructible set,
  and compatibility of `K0.baseChangeAdd` with `K0.consClass`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] reducedLocallyClosedScheme_isReduced
  reducedLocallyClosedInclusion_isImmersion
  reducedPullback_isReduced
  schemeReduction_isReduced
  schemeReductionMap_isClosedImmersion

variable {k : Type} [Field k] (k' : Type) [Field k'] [Algebra k k'] {e : Bool}

/-! ### Base change of `RelVar (ConsSet.pt k)` -/

namespace RelVar

/-- Admissibility of `Y.baseChange k'` when `Y` is admissible. -/
theorem baseChange_admissible (Y : RelVar (ConsSet.pt k)) (hY : e = true ∨ Y.phase = 0) :
    e = true ∨ (Y.baseChange k').phase = 0 := by
  rcases hY with h | h
  · exact Or.inl h
  · exact Or.inr (by simp [baseChange, ofVariety, h])

/-- Over the point `Spec k`, the map to `𝔸^0_k` is the structure morphism composed with the inverse
of `affStr k 0`. -/
theorem pt_map_eq_str_comp_inv (Y : RelVar (ConsSet.pt k)) :
    Y.map = Y.Y.str ≫ inv (affStr k 0) := by
  have h : Y.map ≫ affStr k 0 = Y.Y.str := Y.over
  rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- A morphism of varieties over `Spec k` commutes with the structure morphisms to `Spec k`. -/
theorem Hom.str_eq {Y Y' : RelVar (ConsSet.pt k)} (f : Hom Y Y') :
    f.hom ≫ Y'.Y.str = Y.Y.str := by
  rw [← Y'.over, ← Category.assoc, f.over, Y.over]

/-- Functoriality of base change along morphisms of varieties over `Spec k`. -/
def baseChangeHom {Y Y' : RelVar (ConsSet.pt k)} (f : Hom Y Y') :
    Hom (Y.baseChange k') (Y'.baseChange k') where
  hom := reducedPullbackMap Y.Y.str (Spec.map (CommRingCat.ofHom (algebraMap k k')))
    Y'.Y.str (Spec.map (CommRingCat.ofHom (algebraMap k k')))
    f.hom (𝟙 _) f.str_eq.symm (Category.id_comp _).symm
  over := by
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    change reducedPullbackMap Y.Y.str sp Y'.Y.str sp f.hom (𝟙 _) f.str_eq.symm
        (Category.id_comp _).symm ≫
        (reducedPullbackSnd Y'.Y.str sp ≫ inv (affStr k' 0)) =
      reducedPullbackSnd Y.Y.str sp ≫ inv (affStr k' 0)
    rw [← Category.assoc]
    congr 1
    rw [reducedPullbackMap_snd, Category.comp_id]
  phase := by
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    change ((reducedPullbackMap Y.Y.str sp Y'.Y.str sp f.hom (𝟙 _) f.str_eq.symm
        (Category.id_comp _).symm).appTop).hom
        (((reducedPullbackFst Y'.Y.str sp).appTop).hom Y'.phase) =
      ((reducedPullbackFst Y.Y.str sp).appTop).hom Y.phase
    rw [appTop_comp_apply', reducedPullbackMap_fst, ← appTop_comp_apply', f.phase]

/-- Functoriality of base change along isomorphisms of varieties over `Spec k`. -/
def baseChangeIso {Y Y' : RelVar (ConsSet.pt k)} (f : Iso Y Y') :
    Iso (Y.baseChange k') (Y'.baseChange k') where
  iso :=
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    let a : (Y.baseChange k').Y.X ⟶ (Y'.baseChange k').Y.X := (baseChangeHom k' f.toHom).hom
    let b : (Y'.baseChange k').Y.X ⟶ (Y.baseChange k').Y.X := (baseChangeHom k' f.symm.toHom).hom
    { hom := a
      inv := b
      hom_inv_id := by
        apply reducedPullback_hom_ext
        · rw [Category.id_comp, Category.assoc]
          have hb : b ≫ reducedPullbackFst Y.Y.str sp = reducedPullbackFst Y'.Y.str sp ≫ f.iso.inv :=
            reducedPullbackMap_fst Y'.Y.str sp Y.Y.str sp f.iso.inv (𝟙 _)
              f.symm.toHom.str_eq.symm (Category.id_comp _).symm
          have ha : a ≫ reducedPullbackFst Y'.Y.str sp = reducedPullbackFst Y.Y.str sp ≫ f.iso.hom :=
            reducedPullbackMap_fst Y.Y.str sp Y'.Y.str sp f.iso.hom (𝟙 _)
              f.toHom.str_eq.symm (Category.id_comp _).symm
          rw [hb, ← Category.assoc, ha, Category.assoc, f.iso.hom_inv_id, Category.comp_id]
        · rw [Category.id_comp, Category.assoc]
          have hb : b ≫ reducedPullbackSnd Y.Y.str sp = reducedPullbackSnd Y'.Y.str sp :=
            (reducedPullbackMap_snd Y'.Y.str sp Y.Y.str sp f.iso.inv (𝟙 _)
              f.symm.toHom.str_eq.symm (Category.id_comp _).symm).trans (Category.comp_id _)
          have ha : a ≫ reducedPullbackSnd Y'.Y.str sp = reducedPullbackSnd Y.Y.str sp :=
            (reducedPullbackMap_snd Y.Y.str sp Y'.Y.str sp f.iso.hom (𝟙 _)
              f.toHom.str_eq.symm (Category.id_comp _).symm).trans (Category.comp_id _)
          rw [hb, ha]
      inv_hom_id := by
        apply reducedPullback_hom_ext
        · rw [Category.id_comp, Category.assoc]
          have ha : a ≫ reducedPullbackFst Y'.Y.str sp = reducedPullbackFst Y.Y.str sp ≫ f.iso.hom :=
            reducedPullbackMap_fst Y.Y.str sp Y'.Y.str sp f.iso.hom (𝟙 _)
              f.toHom.str_eq.symm (Category.id_comp _).symm
          have hb : b ≫ reducedPullbackFst Y.Y.str sp = reducedPullbackFst Y'.Y.str sp ≫ f.iso.inv :=
            reducedPullbackMap_fst Y'.Y.str sp Y.Y.str sp f.iso.inv (𝟙 _)
              f.symm.toHom.str_eq.symm (Category.id_comp _).symm
          rw [ha, ← Category.assoc, hb, Category.assoc, f.iso.inv_hom_id, Category.comp_id]
        · rw [Category.id_comp, Category.assoc]
          have ha : a ≫ reducedPullbackSnd Y'.Y.str sp = reducedPullbackSnd Y.Y.str sp :=
            (reducedPullbackMap_snd Y.Y.str sp Y'.Y.str sp f.iso.hom (𝟙 _)
              f.toHom.str_eq.symm (Category.id_comp _).symm).trans (Category.comp_id _)
          have hb : b ≫ reducedPullbackSnd Y.Y.str sp = reducedPullbackSnd Y'.Y.str sp :=
            (reducedPullbackMap_snd Y'.Y.str sp Y.Y.str sp f.iso.inv (𝟙 _)
              f.symm.toHom.str_eq.symm (Category.id_comp _).symm).trans (Category.comp_id _)
          rw [ha, hb] }
  over := (baseChangeHom k' f.toHom).over
  phase := (baseChangeHom k' f.toHom).phase

/-- Base change preserves scissor data. -/
def baseChangeScissor {X Y Z : RelVar (ConsSet.pt k)} (c : Scissor X Y Z) :
    Scissor (X.baseChange k') (Y.baseChange k') (Z.baseChange k') where
  i := baseChangeHom k' c.i
  j := baseChangeHom k' c.j
  closed := by
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    have := c.closed
    have : IsImmersion (baseChangeHom k' c.i).hom :=
      reducedPullbackMap_immersion Y.Y.str sp X.Y.str sp c.i.hom (𝟙 _)
        c.i.str_eq.symm (Category.id_comp _).symm
    apply reduced_immersion_closed_of_range
    change IsClosed (Set.range (reducedPullbackMap Y.Y.str sp X.Y.str sp c.i.hom (𝟙 _)
      c.i.str_eq.symm (Category.id_comp _).symm))
    rw [reducedPullbackMap_range]
    have h1 : Set.range (𝟙 (Spec (CommRingCat.of k'))) = Set.univ := Set.range_id
    rw [h1, Set.preimage_univ, Set.inter_univ]
    exact c.i.hom.isClosedEmbedding.isClosed_range.preimage (reducedPullbackFst _ _).continuous
  open_ := by
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    have := c.open_
    have : IsImmersion (baseChangeHom k' c.j).hom :=
      reducedPullbackMap_immersion Z.Y.str sp X.Y.str sp c.j.hom (𝟙 _)
        c.j.str_eq.symm (Category.id_comp _).symm
    apply reduced_immersion_open_of_range
    change IsOpen (Set.range (reducedPullbackMap Z.Y.str sp X.Y.str sp c.j.hom (𝟙 _)
      c.j.str_eq.symm (Category.id_comp _).symm))
    rw [reducedPullbackMap_range]
    have h1 : Set.range (𝟙 (Spec (CommRingCat.of k'))) = Set.univ := Set.range_id
    rw [h1, Set.preimage_univ, Set.inter_univ]
    exact c.j.hom.isOpenEmbedding.isOpen_range.preimage (reducedPullbackFst _ _).continuous
  compl := by
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    change Set.range (reducedPullbackMap Z.Y.str sp X.Y.str sp c.j.hom (𝟙 _)
        c.j.str_eq.symm (Category.id_comp _).symm) =
      (Set.range (reducedPullbackMap Y.Y.str sp X.Y.str sp c.i.hom (𝟙 _)
        c.i.str_eq.symm (Category.id_comp _).symm))ᶜ
    rw [reducedPullbackMap_range, reducedPullbackMap_range]
    have h1 : Set.range (𝟙 (Spec (CommRingCat.of k'))) = Set.univ := Set.range_id
    rw [h1, Set.preimage_univ, Set.inter_univ, Set.inter_univ, c.compl]
    rfl

/-- Scheme isomorphism `((Y ×_k 𝔸^1_k)_red ×_k Spec k')_red ≅ ((Y ×_k Spec k')_red ×_{k'} 𝔸^1_{k'})_red`. -/
def baseChangeTimesLineSchemeIso (Y : RelVar (ConsSet.pt k)) :
    (Y.timesLine.baseChange k').Y.X ≅ ((Y.baseChange k').timesLine).Y.X := by
  let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
  let q2 : Y.timesLine.Y.X ⟶ Aff k 1 := reducedPullbackSnd Y.Y.str (affStr k 1)
  let p1 : (Y.timesLine.baseChange k').Y.X ⟶ Y.timesLine.Y.X :=
    reducedPullbackFst Y.timesLine.Y.str sp
  let p2 : (Y.timesLine.baseChange k').Y.X ⟶ Spec (CommRingCat.of k') :=
    reducedPullbackSnd Y.timesLine.Y.str sp
  let toBC : (Y.timesLine.baseChange k').Y.X ⟶ (Y.baseChange k').Y.X :=
    reducedPullbackLift Y.Y.str sp (p1 ≫ q1) p2 (by
      rw [Category.assoc]
      exact reducedPullback_condition Y.timesLine.Y.str sp)
  let toLine : (Y.timesLine.baseChange k').Y.X ⟶ Aff k' 1 :=
    affLineBaseChangeLift (k := k) k' p2 (p1 ≫ q2)
  have hcomm_fwd : (p1 ≫ q2) ≫ affStr k 1 = p2 ≫ sp := by
    calc (p1 ≫ q2) ≫ affStr k 1
        = p1 ≫ (q2 ≫ affStr k 1) := Category.assoc _ _ _
      _ = p1 ≫ (q1 ≫ Y.Y.str) := by rw [← reducedPullback_condition Y.Y.str (affStr k 1)]
      _ = p2 ≫ sp := reducedPullback_condition Y.timesLine.Y.str sp
  let fwd : (Y.timesLine.baseChange k').Y.X ⟶ ((Y.baseChange k').timesLine).Y.X :=
    reducedPullbackLift (Y.baseChange k').Y.str (affStr k' 1) toBC toLine (by
      change toBC ≫ reducedPullbackSnd Y.Y.str sp = toLine ≫ affStr k' 1
      rw [reducedPullbackLift_snd, affLineBaseChangeLift_str])
  let r1 : ((Y.baseChange k').timesLine).Y.X ⟶ (Y.baseChange k').Y.X :=
    reducedPullbackFst (Y.baseChange k').Y.str (affStr k' 1)
  let r2 : ((Y.baseChange k').timesLine).Y.X ⟶ Aff k' 1 :=
    reducedPullbackSnd (Y.baseChange k').Y.str (affStr k' 1)
  let s1 : (Y.baseChange k').Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str sp
  let s2 : (Y.baseChange k').Y.X ⟶ Spec (CommRingCat.of k') := reducedPullbackSnd Y.Y.str sp
  let toTimesLine : ((Y.baseChange k').timesLine).Y.X ⟶ Y.timesLine.Y.X :=
    reducedPullbackLift Y.Y.str (affStr k 1) (r1 ≫ s1) (r2 ≫ affLineBaseChange (k := k) k') (by
      calc (r1 ≫ s1) ≫ Y.Y.str
          = r1 ≫ (s1 ≫ Y.Y.str) := Category.assoc _ _ _
        _ = r1 ≫ (s2 ≫ sp) := by rw [reducedPullback_condition Y.Y.str sp]
        _ = (r1 ≫ s2) ≫ sp := (Category.assoc _ _ _).symm
        _ = (r2 ≫ affStr k' 1) ≫ sp := by
          have hcond : r1 ≫ s2 = r2 ≫ affStr k' 1 :=
            reducedPullback_condition (Y.baseChange k').Y.str (affStr k' 1)
          rw [hcond]
        _ = r2 ≫ (affStr k' 1 ≫ sp) := Category.assoc _ _ _
        _ = r2 ≫ (affLineBaseChange (k := k) k' ≫ affStr k 1) := by
          rw [← affLineBaseChange_over]
        _ = (r2 ≫ affLineBaseChange (k := k) k') ≫ affStr k 1 := (Category.assoc _ _ _).symm)
  let bwd : ((Y.baseChange k').timesLine).Y.X ⟶ (Y.timesLine.baseChange k').Y.X :=
    reducedPullbackLift Y.timesLine.Y.str sp toTimesLine (r1 ≫ s2) (by
      change toTimesLine ≫ (q1 ≫ Y.Y.str) = (r1 ≫ s2) ≫ sp
      rw [← Category.assoc, reducedPullbackLift_fst, Category.assoc,
        reducedPullback_condition Y.Y.str sp, Category.assoc])
  refine
    { hom := fwd
      inv := bwd
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply reducedPullback_hom_ext
    · rw [Category.id_comp, Category.assoc]
      change fwd ≫ bwd ≫ p1 = p1
      have hb1 : bwd ≫ p1 = toTimesLine := reducedPullbackLift_fst _ _ _ _ _
      rw [hb1]
      apply reducedPullback_hom_ext
      · rw [Category.assoc]
        change fwd ≫ toTimesLine ≫ q1 = p1 ≫ q1
        rw [reducedPullbackLift_fst, ← Category.assoc, reducedPullbackLift_fst,
          reducedPullbackLift_fst]
      · rw [Category.assoc]
        change fwd ≫ toTimesLine ≫ q2 = p1 ≫ q2
        rw [reducedPullbackLift_snd, ← Category.assoc, reducedPullbackLift_snd]
        exact affLineBaseChangeLift_base k' p2 (p1 ≫ q2) hcomm_fwd
    · rw [Category.id_comp, Category.assoc]
      change fwd ≫ bwd ≫ p2 = p2
      have hb2 : bwd ≫ p2 = r1 ≫ s2 := reducedPullbackLift_snd _ _ _ _ _
      rw [hb2, ← Category.assoc]
      change (fwd ≫ r1) ≫ s2 = p2
      rw [reducedPullbackLift_fst, reducedPullbackLift_snd]
  · apply reducedPullback_hom_ext
    · rw [Category.id_comp, Category.assoc]
      change bwd ≫ fwd ≫ r1 = r1
      have hf1 : fwd ≫ r1 = toBC := reducedPullbackLift_fst _ _ _ _ _
      rw [hf1]
      apply reducedPullback_hom_ext
      · rw [Category.assoc]
        change bwd ≫ toBC ≫ s1 = r1 ≫ s1
        rw [reducedPullbackLift_fst, ← Category.assoc, reducedPullbackLift_fst,
          reducedPullbackLift_fst]
      · rw [Category.assoc]
        change bwd ≫ toBC ≫ s2 = r1 ≫ s2
        rw [reducedPullbackLift_snd]
        exact reducedPullbackLift_snd _ _ _ _ _
    · rw [Category.id_comp, Category.assoc]
      change bwd ≫ fwd ≫ r2 = r2
      have hf2 : fwd ≫ r2 = toLine := reducedPullbackLift_snd _ _ _ _ _
      rw [hf2]
      apply affLineBaseChange_hom_ext (k := k) k'
      · rw [Category.assoc, affLineBaseChangeLift_str]
        rw [reducedPullbackLift_snd]
        exact reducedPullback_condition (Y.baseChange k').Y.str (affStr k' 1)
      · rw [Category.assoc, affLineBaseChangeLift_base k' p2 (p1 ≫ q2) hcomm_fwd,
          ← Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_snd]

/-- `baseChangeTimesLineSchemeIso` commutes with the projections to `Y`. -/
theorem baseChangeTimesLineSchemeIso_fst_fst (Y : RelVar (ConsSet.pt k)) :
    (baseChangeTimesLineSchemeIso k' Y).hom ≫
        (reducedPullbackFst (Y.baseChange k').Y.str (affStr k' 1) :
          ((Y.baseChange k').timesLine).Y.X ⟶ (Y.baseChange k').Y.X) ≫
        (reducedPullbackFst Y.Y.str (Spec.map (CommRingCat.ofHom (algebraMap k k'))) :
          (Y.baseChange k').Y.X ⟶ Y.Y.X) =
      (reducedPullbackFst Y.timesLine.Y.str (Spec.map (CommRingCat.ofHom (algebraMap k k'))) :
          (Y.timesLine.baseChange k').Y.X ⟶ Y.timesLine.Y.X) ≫
        (reducedPullbackFst Y.Y.str (affStr k 1) : Y.timesLine.Y.X ⟶ Y.Y.X) := by
  unfold baseChangeTimesLineSchemeIso
  dsimp only
  rw [← Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_fst]

/-- `baseChangeTimesLineSchemeIso` commutes with the projections to `Spec k'`. -/
theorem baseChangeTimesLineSchemeIso_fst_snd (Y : RelVar (ConsSet.pt k)) :
    (baseChangeTimesLineSchemeIso k' Y).hom ≫
        (reducedPullbackFst (Y.baseChange k').Y.str (affStr k' 1) :
          ((Y.baseChange k').timesLine).Y.X ⟶ (Y.baseChange k').Y.X) ≫
        (reducedPullbackSnd Y.Y.str (Spec.map (CommRingCat.ofHom (algebraMap k k'))) :
          (Y.baseChange k').Y.X ⟶ Spec (CommRingCat.of k')) =
      reducedPullbackSnd Y.timesLine.Y.str (Spec.map (CommRingCat.ofHom (algebraMap k k'))) := by
  unfold baseChangeTimesLineSchemeIso
  dsimp only
  rw [← Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_snd]

/-- `baseChangeTimesLineSchemeIso` commutes with the projections to `𝔸^1_k`. -/
theorem baseChangeTimesLineSchemeIso_snd_base (Y : RelVar (ConsSet.pt k)) :
    (baseChangeTimesLineSchemeIso k' Y).hom ≫
        (reducedPullbackSnd (Y.baseChange k').Y.str (affStr k' 1) :
          ((Y.baseChange k').timesLine).Y.X ⟶ Aff k' 1) ≫
        affLineBaseChange (k := k) k' =
      (reducedPullbackFst Y.timesLine.Y.str (Spec.map (CommRingCat.ofHom (algebraMap k k'))) :
          (Y.timesLine.baseChange k').Y.X ⟶ Y.timesLine.Y.X) ≫
        (reducedPullbackSnd Y.Y.str (affStr k 1) : Y.timesLine.Y.X ⟶ Aff k 1) := by
  let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
  let q2 : Y.timesLine.Y.X ⟶ Aff k 1 := reducedPullbackSnd Y.Y.str (affStr k 1)
  let p1 : (Y.timesLine.baseChange k').Y.X ⟶ Y.timesLine.Y.X :=
    reducedPullbackFst Y.timesLine.Y.str sp
  let p2 : (Y.timesLine.baseChange k').Y.X ⟶ Spec (CommRingCat.of k') :=
    reducedPullbackSnd Y.timesLine.Y.str sp
  unfold baseChangeTimesLineSchemeIso
  dsimp only
  rw [← Category.assoc, reducedPullbackLift_snd]
  apply affLineBaseChangeLift_base
  calc (p1 ≫ q2) ≫ affStr k 1
      = p1 ≫ (q2 ≫ affStr k 1) := Category.assoc _ _ _
    _ = p1 ≫ (q1 ≫ Y.Y.str) := by rw [← reducedPullback_condition Y.Y.str (affStr k 1)]
    _ = p2 ≫ sp := reducedPullback_condition Y.timesLine.Y.str sp

/-- Base change of `Y.timesLine` is isomorphic to `(Y.baseChange k').timesLine`. -/
def baseChangeTimesLineIso (Y : RelVar (ConsSet.pt k)) :
    Iso (Y.timesLine.baseChange k') ((Y.baseChange k').timesLine) where
  iso := baseChangeTimesLineSchemeIso k' Y
  over := by
    let e := baseChangeTimesLineSchemeIso k' Y
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    let r1 : ((Y.baseChange k').timesLine).Y.X ⟶ (Y.baseChange k').Y.X :=
      reducedPullbackFst (Y.baseChange k').Y.str (affStr k' 1)
    let s2 : (Y.baseChange k').Y.X ⟶ Spec (CommRingCat.of k') :=
      reducedPullbackSnd Y.Y.str sp
    change e.hom ≫ (r1 ≫ (s2 ≫ inv (affStr k' 0))) =
      reducedPullbackSnd Y.timesLine.Y.str sp ≫ inv (affStr k' 0)
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [Category.assoc]
    exact baseChangeTimesLineSchemeIso_fst_snd k' Y
  phase := by
    let e := baseChangeTimesLineSchemeIso k' Y
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    let r1 : ((Y.baseChange k').timesLine).Y.X ⟶ (Y.baseChange k').Y.X :=
      reducedPullbackFst (Y.baseChange k').Y.str (affStr k' 1)
    let r2 : ((Y.baseChange k').timesLine).Y.X ⟶ Aff k' 1 :=
      reducedPullbackSnd (Y.baseChange k').Y.str (affStr k' 1)
    let s1 : (Y.baseChange k').Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str sp
    let p1 : (Y.timesLine.baseChange k').Y.X ⟶ Y.timesLine.Y.X :=
      reducedPullbackFst Y.timesLine.Y.str sp
    let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
    let q2 : Y.timesLine.Y.X ⟶ Aff k 1 := reducedPullbackSnd Y.Y.str (affStr k 1)
    change (e.hom.appTop).hom
        ((r1.appTop).hom ((s1.appTop).hom Y.phase) +
          (r2.appTop).hom (lineCoord (k := k'))) =
      (p1.appTop).hom ((q1.appTop).hom Y.phase + (q2.appTop).hom (lineCoord (k := k)))
    rw [map_add, map_add]
    congr 1
    · rw [appTop_comp_apply', appTop_comp_apply', Category.assoc,
        baseChangeTimesLineSchemeIso_fst_fst k' Y, ← appTop_comp_apply']
    · rw [← affLineBaseChange_lineCoord (k := k) k',
        appTop_comp_apply', appTop_comp_apply', Category.assoc,
        baseChangeTimesLineSchemeIso_snd_base k' Y, ← appTop_comp_apply']

/-- Base change of `Y.timesLine0` is isomorphic to `(Y.baseChange k').timesLine0`. -/
def baseChangeTimesLine0Iso (Y : RelVar (ConsSet.pt k)) :
    Iso (Y.timesLine0.baseChange k') ((Y.baseChange k').timesLine0) where
  iso := baseChangeTimesLineSchemeIso k' Y
  over := (baseChangeTimesLineIso k' Y).over
  phase := by
    let e := baseChangeTimesLineSchemeIso k' Y
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    let r1 : ((Y.baseChange k').timesLine).Y.X ⟶ (Y.baseChange k').Y.X :=
      reducedPullbackFst (Y.baseChange k').Y.str (affStr k' 1)
    let s1 : (Y.baseChange k').Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str sp
    let p1 : (Y.timesLine.baseChange k').Y.X ⟶ Y.timesLine.Y.X :=
      reducedPullbackFst Y.timesLine.Y.str sp
    let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
    change (e.hom.appTop).hom ((r1.appTop).hom ((s1.appTop).hom Y.phase)) =
      (p1.appTop).hom ((q1.appTop).hom Y.phase)
    rw [appTop_comp_apply', appTop_comp_apply', Category.assoc,
      baseChangeTimesLineSchemeIso_fst_fst k' Y, ← appTop_comp_apply']

/-- Base change of a product `Y.prod Y'` is isomorphic to
`(Y.baseChange k').prod (Y'.baseChange k')`. -/
def baseChangeProdIso (Y Y' : RelVar (ConsSet.pt k)) :
    Iso ((Y.prod Y').baseChange k') ((Y.baseChange k').prod (Y'.baseChange k')) := by
  let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let q1 : (Y.prod Y').Y.X ⟶ Y.Y.X := reducedPullbackFst Y.map Y'.map
  let q2 : (Y.prod Y').Y.X ⟶ Y'.Y.X := reducedPullbackSnd Y.map Y'.map
  let p1 : ((Y.prod Y').baseChange k').Y.X ⟶ (Y.prod Y').Y.X :=
    reducedPullbackFst (Y.prod Y').Y.str sp
  let p2 : ((Y.prod Y').baseChange k').Y.X ⟶ Spec (CommRingCat.of k') :=
    reducedPullbackSnd (Y.prod Y').Y.str sp
  have hq : q1 ≫ Y.Y.str = q2 ≫ Y'.Y.str := by
    rw [← Y.over, ← Y'.over, ← Category.assoc, ← Category.assoc,
      reducedPullback_condition Y.map Y'.map]
  let toB1 : ((Y.prod Y').baseChange k').Y.X ⟶ (Y.baseChange k').Y.X :=
    reducedPullbackLift Y.Y.str sp (p1 ≫ q1) p2 (by
      rw [Category.assoc]
      exact reducedPullback_condition (Y.prod Y').Y.str sp)
  let toB2 : ((Y.prod Y').baseChange k').Y.X ⟶ (Y'.baseChange k').Y.X :=
    reducedPullbackLift Y'.Y.str sp (p1 ≫ q2) p2 (by
      rw [Category.assoc, ← hq]
      exact reducedPullback_condition (Y.prod Y').Y.str sp)
  let fwd : ((Y.prod Y').baseChange k').Y.X ⟶
      ((Y.baseChange k').prod (Y'.baseChange k')).Y.X :=
    reducedPullbackLift (Y.baseChange k').map (Y'.baseChange k').map toB1 toB2 (by
      change toB1 ≫ (reducedPullbackSnd Y.Y.str sp ≫ inv (affStr k' 0)) =
        toB2 ≫ (reducedPullbackSnd Y'.Y.str sp ≫ inv (affStr k' 0))
      rw [← Category.assoc, ← Category.assoc, reducedPullbackLift_snd, reducedPullbackLift_snd])
  let r1 : ((Y.baseChange k').prod (Y'.baseChange k')).Y.X ⟶ (Y.baseChange k').Y.X :=
    reducedPullbackFst (Y.baseChange k').map (Y'.baseChange k').map
  let r2 : ((Y.baseChange k').prod (Y'.baseChange k')).Y.X ⟶ (Y'.baseChange k').Y.X :=
    reducedPullbackSnd (Y.baseChange k').map (Y'.baseChange k').map
  let s1 : (Y.baseChange k').Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str sp
  let s2 : (Y.baseChange k').Y.X ⟶ Spec (CommRingCat.of k') := reducedPullbackSnd Y.Y.str sp
  let t1 : (Y'.baseChange k').Y.X ⟶ Y'.Y.X := reducedPullbackFst Y'.Y.str sp
  let t2 : (Y'.baseChange k').Y.X ⟶ Spec (CommRingCat.of k') := reducedPullbackSnd Y'.Y.str sp
  have hrs : r1 ≫ s2 = r2 ≫ t2 := by
    have h := reducedPullback_condition (Y.baseChange k').map (Y'.baseChange k').map
    change r1 ≫ (s2 ≫ inv (affStr k' 0)) = r2 ≫ (t2 ≫ inv (affStr k' 0)) at h
    rw [← Category.assoc, ← Category.assoc] at h
    exact (cancel_mono (inv (affStr k' 0))).mp h
  let toProd : ((Y.baseChange k').prod (Y'.baseChange k')).Y.X ⟶ (Y.prod Y').Y.X :=
    reducedPullbackLift Y.map Y'.map (r1 ≫ s1) (r2 ≫ t1) (by
      rw [Y.pt_map_eq_str_comp_inv, Y'.pt_map_eq_str_comp_inv,
        ← Category.assoc, ← Category.assoc]
      congr 1
      rw [Category.assoc, Category.assoc, reducedPullback_condition Y.Y.str sp,
        reducedPullback_condition Y'.Y.str sp, ← Category.assoc, ← Category.assoc, hrs])
  let bwd : ((Y.baseChange k').prod (Y'.baseChange k')).Y.X ⟶
      ((Y.prod Y').baseChange k').Y.X :=
    reducedPullbackLift (Y.prod Y').Y.str sp toProd (r1 ≫ s2) (by
      change toProd ≫ (q1 ≫ Y.Y.str) = (r1 ≫ s2) ≫ sp
      rw [← Category.assoc, reducedPullbackLift_fst, Category.assoc,
        reducedPullback_condition Y.Y.str sp, Category.assoc])
  refine
    { iso :=
        { hom := fwd
          inv := bwd
          hom_inv_id := ?_
          inv_hom_id := ?_ }
      over := ?_
      phase := ?_ }
  · apply reducedPullback_hom_ext
    · rw [Category.id_comp, Category.assoc]
      change fwd ≫ bwd ≫ p1 = p1
      have hb1 : bwd ≫ p1 = toProd := reducedPullbackLift_fst _ _ _ _ _
      rw [hb1]
      apply reducedPullback_hom_ext
      · rw [Category.assoc]
        change fwd ≫ toProd ≫ q1 = p1 ≫ q1
        rw [reducedPullbackLift_fst, ← Category.assoc, reducedPullbackLift_fst,
          reducedPullbackLift_fst]
      · rw [Category.assoc]
        change fwd ≫ toProd ≫ q2 = p1 ≫ q2
        rw [reducedPullbackLift_snd, ← Category.assoc, reducedPullbackLift_snd,
          reducedPullbackLift_fst]
    · rw [Category.id_comp, Category.assoc]
      change fwd ≫ bwd ≫ p2 = p2
      have hb2 : bwd ≫ p2 = r1 ≫ s2 := reducedPullbackLift_snd _ _ _ _ _
      rw [hb2, ← Category.assoc]
      change (fwd ≫ r1) ≫ s2 = p2
      rw [reducedPullbackLift_fst, reducedPullbackLift_snd]
  · apply reducedPullback_hom_ext
    · rw [Category.id_comp, Category.assoc]
      change bwd ≫ fwd ≫ r1 = r1
      have hf1 : fwd ≫ r1 = toB1 := reducedPullbackLift_fst _ _ _ _ _
      rw [hf1]
      apply reducedPullback_hom_ext
      · rw [Category.assoc]
        change bwd ≫ toB1 ≫ s1 = r1 ≫ s1
        rw [reducedPullbackLift_fst, ← Category.assoc, reducedPullbackLift_fst,
          reducedPullbackLift_fst]
      · rw [Category.assoc]
        change bwd ≫ toB1 ≫ s2 = r1 ≫ s2
        rw [reducedPullbackLift_snd]
        exact reducedPullbackLift_snd _ _ _ _ _
    · rw [Category.id_comp, Category.assoc]
      change bwd ≫ fwd ≫ r2 = r2
      have hf2 : fwd ≫ r2 = toB2 := reducedPullbackLift_snd _ _ _ _ _
      rw [hf2]
      apply reducedPullback_hom_ext
      · rw [Category.assoc]
        change bwd ≫ toB2 ≫ t1 = r2 ≫ t1
        rw [reducedPullbackLift_fst, ← Category.assoc, reducedPullbackLift_fst,
          reducedPullbackLift_snd]
      · rw [Category.assoc]
        change bwd ≫ toB2 ≫ t2 = r2 ≫ t2
        rw [reducedPullbackLift_snd]
        exact (reducedPullbackLift_snd _ _ _ _ _).trans hrs
  · change fwd ≫ (r1 ≫ (s2 ≫ inv (affStr k' 0))) = p2 ≫ inv (affStr k' 0)
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [reducedPullbackLift_fst, reducedPullbackLift_snd]
  · change (fwd.appTop).hom
        ((r1.appTop).hom ((s1.appTop).hom Y.phase) + (r2.appTop).hom ((t1.appTop).hom Y'.phase)) =
      (p1.appTop).hom ((q1.appTop).hom Y.phase + (q2.appTop).hom Y'.phase)
    rw [map_add, map_add]
    congr 1
    · rw [appTop_comp_apply', appTop_comp_apply', appTop_comp_apply']
      have h : (fwd ≫ r1) ≫ s1 = p1 ≫ q1 := by
        rw [reducedPullbackLift_fst, reducedPullbackLift_fst]
      rw [h]
    · rw [appTop_comp_apply', appTop_comp_apply', appTop_comp_apply']
      have h : (fwd ≫ r2) ≫ t1 = p1 ≫ q2 := by
        rw [reducedPullbackLift_snd, reducedPullbackLift_fst]
      rw [h]

/-- Base change of the point `ConsSet.ptAdm k e` is isomorphic to `ConsSet.ptAdm k' e`. -/
def baseChangePtIso :
    Iso ((ConsSet.ptAdm k e).1.baseChange k') (ConsSet.ptAdm k' e).1 := by
  let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let p1 : ((ConsSet.ptAdm k e).1.baseChange k').Y.X ⟶ Aff k 0 :=
    reducedPullbackFst (affStr k 0) sp
  let p2 : ((ConsSet.ptAdm k e).1.baseChange k').Y.X ⟶ Spec (CommRingCat.of k') :=
    reducedPullbackSnd (affStr k 0) sp
  let fwd : ((ConsSet.ptAdm k e).1.baseChange k').Y.X ⟶ Aff k' 0 :=
    p2 ≫ inv (affStr k' 0)
  let bwd : Aff k' 0 ⟶ ((ConsSet.ptAdm k e).1.baseChange k').Y.X :=
    reducedPullbackLift (affStr k 0) sp (affStr k' 0 ≫ sp ≫ inv (affStr k 0)) (affStr k' 0) (by
      simp)
  exact
    { iso :=
        { hom := fwd
          inv := bwd
          hom_inv_id := by
            apply reducedPullback_hom_ext
            · rw [Category.id_comp, Category.assoc]
              change fwd ≫ bwd ≫ p1 = p1
              rw [reducedPullbackLift_fst]
              change (p2 ≫ inv (affStr k' 0)) ≫ affStr k' 0 ≫ sp ≫ inv (affStr k 0) = p1
              rw [Category.assoc, IsIso.inv_hom_id_assoc, ← Category.assoc,
                ← reducedPullback_condition (affStr k 0) sp, Category.assoc,
                IsIso.hom_inv_id, Category.comp_id]
            · rw [Category.id_comp, Category.assoc]
              change fwd ≫ bwd ≫ p2 = p2
              rw [reducedPullbackLift_snd]
              change (p2 ≫ inv (affStr k' 0)) ≫ affStr k' 0 = p2
              rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
          inv_hom_id := by
            change bwd ≫ (p2 ≫ inv (affStr k' 0)) = 𝟙 (Aff k' 0)
            rw [← Category.assoc, reducedPullbackLift_snd, IsIso.hom_inv_id] }
      over := Category.comp_id _
      phase := by
        change (fwd.appTop).hom (0 : Γ(Aff k' 0, ⊤)) = (p1.appTop).hom (0 : Γ(Aff k 0, ⊤))
        rw [map_zero, map_zero] }

end RelVar

/-! ### The additive base change `K0 (pt k) e →+ K0 (pt k') e` and its ring properties -/

/-- The base change of an admissible generator over `Spec k`. -/
def Adm.baseChange (Y : Adm (ConsSet.pt k) e) : Adm (ConsSet.pt k') e :=
  ⟨Y.1.baseChange k', RelVar.baseChange_admissible k' Y.1 Y.2⟩

namespace K0

/-- Base change of Grothendieck groups over a point, as an additive homomorphism. -/
def baseChangeAdd : K0 (ConsSet.pt k) e →+ K0 (ConsSet.pt k') e :=
  lift (fun Y => cls (Y.baseChange k')) (by
    intro r hr
    cases hr with
    | iso Y Y' f =>
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact cls_iso _ _ (RelVar.baseChangeIso k' f)
    | empty Y h =>
      rw [FreeAbelianGroup.lift_apply_of]
      apply cls_empty
      exact ⟨fun z => h.elim (reducedPullbackFst Y.1.Y.str
        (Spec.map (CommRingCat.ofHom (algebraMap k k'))) z)⟩
    | scissor X Y Z c =>
      rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
      exact cls_scissor _ _ _ (RelVar.baseChangeScissor k' c)
    | exp he Y =>
      rw [FreeAbelianGroup.lift_apply_of]
      have hiso := RelVar.baseChangeTimesLineIso k' Y.1
      rw [cls_iso _ ⟨(Y.1.baseChange k').timesLine, Or.inl he⟩ hiso]
      exact cls_timesLine he (Y.baseChange k'))

/-- `baseChangeAdd` sends `[Y]` to `[(Y ×_k k')_red]`. -/
theorem baseChangeAdd_cls (Y : Adm (ConsSet.pt k) e) :
    baseChangeAdd k' (cls Y) = cls (Y.baseChange k') :=
  lift_cls _ _ Y

/-- `baseChangeAdd` preserves `1`. -/
theorem baseChangeAdd_one : baseChangeAdd (k := k) (e := e) k' 1 = 1 := by
  rw [one_pt_eq_cls k e, one_pt_eq_cls k' e, baseChangeAdd_cls]
  exact cls_iso _ _ (RelVar.baseChangePtIso k')

/-- `baseChangeAdd` preserves products. -/
theorem baseChangeAdd_mul (x y : K0 (ConsSet.pt k) e) :
    baseChangeAdd k' (x * y) = baseChangeAdd k' x * baseChangeAdd k' y := by
  induction x using induction_on with
  | zero => simp
  | add a b ha hb => simp [add_mul, map_add, ha, hb]
  | neg a ha => simp [neg_mul, map_neg, ha]
  | cls Y =>
    induction y using induction_on with
    | zero => simp
    | add a b ha hb => simp [mul_add, map_add, ha, hb]
    | neg a ha => simp [mul_neg, map_neg, ha]
    | cls Y' =>
      rw [cls_mul_cls, baseChangeAdd_cls, baseChangeAdd_cls, baseChangeAdd_cls, cls_mul_cls]
      exact cls_iso _ _ (RelVar.baseChangeProdIso k' Y.1 Y'.1)

/-- `baseChangeAdd` sends `𝕃_k` to `𝕃_{k'}`. -/
theorem baseChangeAdd_L :
    baseChangeAdd (k := k) (e := e) k' (L (ConsSet.pt k) e) = L (ConsSet.pt k') e := by
  have h1 : L (ConsSet.pt k) e = cls (ConsSet.ptAdm k e).timesLine0 := by
    rw [← mul_one (L (ConsSet.pt k) e), one_pt_eq_cls k e, L_mul_cls]
    rfl
  have h2 : L (ConsSet.pt k') e = cls (ConsSet.ptAdm k' e).timesLine0 := by
    rw [← mul_one (L (ConsSet.pt k') e), one_pt_eq_cls k' e, L_mul_cls]
    rfl
  rw [h1, h2, baseChangeAdd_cls]
  rw [cls_iso _ ((ConsSet.ptAdm k e).baseChange k').timesLine0
    (RelVar.baseChangeTimesLine0Iso k' (ConsSet.ptAdm k e).1)]
  have hL1 : cls ((ConsSet.ptAdm k e).baseChange k').timesLine0 =
      L (ConsSet.pt k') e * cls ((ConsSet.ptAdm k e).baseChange k') :=
    (L_mul_cls ((ConsSet.ptAdm k e).baseChange k')).symm
  rw [hL1, cls_iso _ (ConsSet.ptAdm k' e) (RelVar.baseChangePtIso k'),
    ← one_pt_eq_cls k' e, mul_one, h2]

end K0

/-! ### Base change of affine spaces `𝔸^m` and constructible sets -/

/-- The base-change morphism `𝔸^m_{k'} → 𝔸^m_k` for a field extension `k → k'`. -/
def affBaseChange (m : ℕ) : Aff k' m ⟶ Aff k m :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k k')))

/-- `𝔸^m_{k'} → 𝔸^m_k` commutes with the structure morphisms to `Spec k' → Spec k`. -/
theorem affBaseChange_over (m : ℕ) :
    affBaseChange (k := k) k' m ≫ affStr k m =
      affStr k' m ≫ Spec.map (CommRingCat.ofHom (algebraMap k k')) := by
  unfold affBaseChange affStr
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  simp [MvPolynomial.algebraMap_eq]

/-- Universal property of `𝔸^m_{k'} ≅ 𝔸^m_k ×_{Spec k} Spec k'`: a morphism `W → 𝔸^m_{k'}`
induced by morphisms `W → Spec k'` and `W → 𝔸^m_k`. -/
def affBaseChangeLift {W : Scheme.{0}} (m : ℕ)
    (s : W ⟶ Spec (CommRingCat.of k')) (t : W ⟶ Aff k m) : W ⟶ Aff k' m :=
  let φ : k' →+* Γ(W, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of k')).inv ≫ s.appTop).hom
  let g : Fin m → Γ(W, ⊤) := fun i =>
    (t.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) k))).inv.hom
      (MvPolynomial.X i))
  let ψ : CommRingCat.of (MvPolynomial (Fin m) k') ⟶ Γ(W, ⊤) :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom φ g)
  (ΓSpec.adjunction.homEquiv W (Opposite.op (CommRingCat.of (MvPolynomial (Fin m) k')))) ψ.op

omit [Algebra k k'] in
/-- The universal lift `affBaseChangeLift` commutes with the structure morphism to `Spec k'`. -/
theorem affBaseChangeLift_str {W : Scheme.{0}} (m : ℕ)
    (s : W ⟶ Spec (CommRingCat.of k')) (t : W ⟶ Aff k m) :
    affBaseChangeLift (k := k) k' m s t ≫ affStr k' m = s := by
  apply AlgebraicGeometry.ext_to_Spec
  change (Scheme.ΓSpecIso (CommRingCat.of k')).inv ≫
      (affBaseChangeLift (k := k) k' m s t ≫ affStr k' m).appTop =
    (Scheme.ΓSpecIso (CommRingCat.of k')).inv ≫ s.appTop
  rw [Scheme.Hom.comp_appTop, ← Category.assoc]
  unfold affStr
  rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  unfold affBaseChangeLift
  dsimp only
  rw [ΓSpecIso_inv_ΓSpec_adjunction_homEquiv]
  ext x
  simp [MvPolynomial.algebraMap_eq]

/-- Composing `affBaseChangeLift` with `𝔸^m_{k'} → 𝔸^m_k` recovers `t` when `s` and `t` commute
over `Spec k`. -/
theorem affBaseChangeLift_base {W : Scheme.{0}} (m : ℕ)
    (s : W ⟶ Spec (CommRingCat.of k')) (t : W ⟶ Aff k m)
    (h : t ≫ affStr k m = s ≫ Spec.map (CommRingCat.ofHom (algebraMap k k'))) :
    affBaseChangeLift (k := k) k' m s t ≫ affBaseChange (k := k) k' m = t := by
  apply AlgebraicGeometry.ext_to_Spec
  change (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) k))).inv ≫
      (affBaseChangeLift (k := k) k' m s t ≫ affBaseChange (k := k) k' m).appTop =
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) k))).inv ≫ t.appTop
  rw [Scheme.Hom.comp_appTop, ← Category.assoc]
  unfold affBaseChange
  rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  unfold affBaseChangeLift
  dsimp only
  rw [ΓSpecIso_inv_ΓSpec_adjunction_homEquiv]
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    have h' : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (t ≫ affStr k m).appTop =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          (s ≫ Spec.map (CommRingCat.ofHom (algebraMap k k'))).appTop := by
      rw [h]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc] at h'
    unfold affStr at h'
    rw [← Scheme.ΓSpecIso_inv_naturality, ← Scheme.ΓSpecIso_inv_naturality] at h'
    have ha := congrArg (fun m => m.hom a) h'
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C] at ha ⊢
    exact ha.symm
  · intro i
    simp

/-- Uniqueness for morphisms into `𝔸^m_{k'}` determined by their projections to `Spec k'` and
`𝔸^m_k`. -/
theorem affBaseChange_hom_ext {W : Scheme.{0}} (m : ℕ) (u v : W ⟶ Aff k' m)
    (hstr : u ≫ affStr k' m = v ≫ affStr k' m)
    (hbase : u ≫ affBaseChange (k := k) k' m = v ≫ affBaseChange (k := k) k' m) :
    u = v := by
  apply AlgebraicGeometry.ext_to_Spec
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    have h' : (Scheme.ΓSpecIso (CommRingCat.of k')).inv ≫ (u ≫ affStr k' m).appTop =
        (Scheme.ΓSpecIso (CommRingCat.of k')).inv ≫ (v ≫ affStr k' m).appTop := by
      rw [hstr]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc] at h'
    unfold affStr at h'
    rw [← Scheme.ΓSpecIso_inv_naturality] at h'
    have hc := congrArg (fun m => m.hom c) h'
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      MvPolynomial.algebraMap_eq] at hc ⊢
    exact hc
  · intro i
    have h' : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) k))).inv ≫
        (u ≫ affBaseChange (k := k) k' m).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) k))).inv ≫
        (v ≫ affBaseChange (k := k) k' m).appTop := by
      rw [hbase]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc] at h'
    unfold affBaseChange at h'
    rw [← Scheme.ΓSpecIso_inv_naturality] at h'
    have hx := congrArg (fun m => m.hom (MvPolynomial.X i)) h'
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      MvPolynomial.map_X] at hx ⊢
    exact hx

/-- The base change of a constructible set `Z ⊆ 𝔸^m_k` along `k → k'`: its preimage under
`𝔸^m_{k'} → 𝔸^m_k`. -/
def ConsSet.baseChange (Z : ConsSet k) : ConsSet k' where
  dim := Z.dim
  carrier := (affBaseChange (k := k) k' Z.dim) ⁻¹' Z.carrier
  isConstructible := IsConstructible.preimage (affBaseChange (k := k) k' Z.dim).continuous
    (fun _ _ _ => by
      intro _ _ _
      exact (TopologicalSpace.noetherianSpace_iff_isCompact.mp (aff_noetherianSpace k' Z.dim) _))
    Z.isConstructible

/-- The base change of a locally closed piece `S ⊆ Z` viewed over `Spec k` is isomorphic to the
preimage locally closed piece in `Z.baseChange k'` viewed over `Spec k'`. -/
def RelVar.baseChange_piece_iso (Z : ConsSet k) (S : Set (Aff k Z.dim)) (hS : IsLocallyClosed S)
    (hSZ : S ⊆ Z.carrier) :
    RelVar.Iso (((Z.pieceVar S hS hSZ).push Z.toPt).baseChange k')
      (((Z.baseChange k').pieceVar (affBaseChange (k := k) k' Z.dim ⁻¹' S)
        (hS.preimage (affBaseChange (k := k) k' Z.dim).continuous)
        (Set.preimage_mono hSZ)).push (Z.baseChange k').toPt) := by
  let m := Z.dim
  let f : Aff k' m ⟶ Aff k m := affBaseChange (k := k) k' m
  let sp : Spec (CommRingCat.of k') ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let i : reducedLocallyClosedScheme S hS ⟶ Aff k m := reducedLocallyClosedInclusion S hS
  let S' : Set (Aff k' m) := f ⁻¹' S
  let hS' : IsLocallyClosed S' := hS.preimage f.continuous
  let i' : reducedLocallyClosedScheme S' hS' ⟶ Aff k' m := reducedLocallyClosedInclusion S' hS'
  let p1 : reducedPullback (i ≫ affStr k m) sp ⟶ reducedLocallyClosedScheme S hS :=
    reducedPullbackFst (i ≫ affStr k m) sp
  let p2 : reducedPullback (i ≫ affStr k m) sp ⟶ Spec (CommRingCat.of k') :=
    reducedPullbackSnd (i ≫ affStr k m) sp
  let toAff : reducedPullback (i ≫ affStr k m) sp ⟶ Aff k' m :=
    affBaseChangeLift (k := k) k' m p2 (p1 ≫ i)
  have hcomm : (p1 ≫ i) ≫ affStr k m = p2 ≫ sp := by
    rw [Category.assoc]
    exact reducedPullback_condition (i ≫ affStr k m) sp
  let fwd : reducedPullback (i ≫ affStr k m) sp ⟶ reducedPullback i f :=
    reducedPullbackLift i f p1 toAff (by
      exact (affBaseChangeLift_base (k := k) k' m p2 (p1 ≫ i) hcomm).symm)
  let q1 : reducedPullback i f ⟶ reducedLocallyClosedScheme S hS := reducedPullbackFst i f
  let q2 : reducedPullback i f ⟶ Aff k' m := reducedPullbackSnd i f
  let bwd : reducedPullback i f ⟶ reducedPullback (i ≫ affStr k m) sp :=
    reducedPullbackLift (i ≫ affStr k m) sp q1 (q2 ≫ affStr k' m) (by
      calc q1 ≫ (i ≫ affStr k m)
          = (q1 ≫ i) ≫ affStr k m := (Category.assoc _ _ _).symm
        _ = (q2 ≫ f) ≫ affStr k m := by rw [reducedPullback_condition i f]
        _ = q2 ≫ (f ≫ affStr k m) := Category.assoc _ _ _
        _ = q2 ≫ (affStr k' m ≫ sp) := by rw [affBaseChange_over]
        _ = (q2 ≫ affStr k' m) ≫ sp := (Category.assoc _ _ _).symm)
  let e1 : reducedPullback (i ≫ affStr k m) sp ≅ reducedPullback i f :=
    { hom := fwd
      inv := bwd
      hom_inv_id := by
        apply reducedPullback_hom_ext
        · rw [Category.id_comp, Category.assoc]
          change fwd ≫ bwd ≫ p1 = p1
          rw [reducedPullbackLift_fst, reducedPullbackLift_fst]
        · rw [Category.id_comp, Category.assoc]
          change fwd ≫ bwd ≫ p2 = p2
          rw [reducedPullbackLift_snd, ← Category.assoc, reducedPullbackLift_snd,
            affBaseChangeLift_str]
      inv_hom_id := by
        apply reducedPullback_hom_ext
        · rw [Category.id_comp, Category.assoc]
          change bwd ≫ fwd ≫ q1 = q1
          rw [reducedPullbackLift_fst, reducedPullbackLift_fst]
        · rw [Category.id_comp, Category.assoc]
          change bwd ≫ fwd ≫ q2 = q2
          rw [reducedPullbackLift_snd]
          apply affBaseChange_hom_ext (k := k) k' m
          · rw [Category.assoc, affBaseChangeLift_str]
            exact reducedPullbackLift_snd _ _ _ _ _
          · rw [Category.assoc, affBaseChangeLift_base (k := k) k' m p2 (p1 ≫ i) hcomm,
              ← Category.assoc, reducedPullbackLift_fst]
            exact reducedPullback_condition i f }
  have hq2_imm : IsImmersion q2 := reducedPullbackSnd_isImmersion i f
  have hrange : Set.range q2 = Set.range i' := by
    rw [reducedPullbackSnd_range, reducedLocallyClosedInclusion_range,
      reducedLocallyClosedInclusion_range]
  let e2 : reducedPullback i f ≅ reducedLocallyClosedScheme S' hS' :=
    reducedImmersionIso q2 i' hrange
  refine
    { iso := e1.trans e2
      over := ?_
      phase := ?_ }
  · change (e1.hom ≫ e2.hom) ≫ (i' ≫ (affStr k' m ≫ inv (affStr k' 0))) =
      p2 ≫ inv (affStr k' 0)
    rw [Category.assoc, ← Category.assoc e2.hom i', reducedImmersionIso_fac,
      ← Category.assoc e1.hom q2, ← Category.assoc (e1.hom ≫ q2)]
    congr 1
    change (fwd ≫ q2) ≫ affStr k' m = p2
    rw [reducedPullbackLift_snd, affBaseChangeLift_str]
  · change ((e1.trans e2).hom.appTop).hom (0 : Γ(reducedLocallyClosedScheme S' hS', ⊤)) =
      (p1.appTop).hom (0 : Γ(reducedLocallyClosedScheme S hS, ⊤))
    rw [map_zero, map_zero]

/-- Base change sends the constructible class `[Z]` of `Z ⊆ 𝔸^m_k` to `[Z.baseChange k']`. -/
theorem K0.baseChangeAdd_consClass (Z : ConsSet k) :
    K0.baseChangeAdd (e := e) k' (K0.consClass Z.toPt) =
      K0.consClass (Z.baseChange k').toPt := by
  let f : Aff k' Z.dim ⟶ Aff k Z.dim := affBaseChange (k := k) k' Z.dim
  let Z' : ConsSet k' := Z.baseChange k'
  let P' : Z'.Partition :=
    { index := Z.partition.index
      piece := fun i => f ⁻¹' Z.partition.piece i
      locallyClosed := fun i => (Z.partition.locallyClosed i).preimage f.continuous
      partition := fun x => Z.partition.partition (f x) }
  have hsub' : ∀ i : P'.index, P'.piece i ⊆ Z'.carrier := fun i =>
    Set.preimage_mono (Z.partition_subset i)
  unfold K0.consClass
  rw [K0.one_eq_partition P' hsub']
  change K0.baseChangeAdd k' (K0.push Z.toPt (∑ i, K0.cls (Z.pieceAdm e i))) =
    K0.push Z'.toPt (∑ i, K0.cls (⟨Z'.pieceVar (P'.piece i) (P'.locallyClosed i) (hsub' i),
      Or.inr rfl⟩ : Adm Z' e))
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K0.push_cls, K0.baseChangeAdd_cls, K0.push_cls]
  exact K0.cls_iso _ _
    (RelVar.baseChange_piece_iso k' Z (Z.partition.piece i) (Z.partition.locallyClosed i)
      (Z.partition_subset i))

end SpecializingHK.PaperIII.Section4
