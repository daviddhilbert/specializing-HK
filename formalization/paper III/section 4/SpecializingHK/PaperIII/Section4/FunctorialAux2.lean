import SpecializingHK.PaperIII.Section4.FunctorialAux1

/-!
# Auxiliary lemmas for `Functorial.lean` (Part 2: pull-back and phase involution `*`)

This file provides:
* `RelVar.pullPiece`: reduced base change `(Y ×_{𝔸^m} W)_red` of a variety `Y` over `D` along a
  morphism of constructible sets `ρ : D' → D` and a variety `W` over `D'`, with functoriality,
  scissor compatibility, `timesLine`/`timesLine0` compatibility, and product compatibility;
* `K0.pullAdd` and the ring homomorphism, `𝕃`-preservation, identity, and composition laws for
  pull-back;
* the negation automorphism of `𝔸^1_k`, `RelVar.negPhase`, and `K0.starAdd` with its ring
  homomorphism laws.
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

variable {k : Type} [Field k] {D D' D'' : ConsSet k} {e : Bool}

/-! ### Pull-back along a piece `W` over `D'` -/

namespace RelVar

/-- Reduced base change `(Y ×_{𝔸^m} W)_red` of a variety `Y` over `D` along `ρ : D' → D` and a
variety `W` over `D'`, viewed over `D'` via `W` with pulled-back phase `g ∘ pr₁`. -/
def pullPiece (ρ : ConsSet.Hom D' D) (Y : RelVar D) (W : RelVar D') : RelVar D' where
  Y := Variety.reducedProd Y.Y W.Y (affStr k D.dim) Y.map (W.map ≫ ρ.hom) Y.over
    (by rw [Category.assoc, ρ.over, W.over])
  map := reducedPullbackSnd Y.map (W.map ≫ ρ.hom) ≫ W.map
  over := by
    change (reducedPullbackSnd Y.map (W.map ≫ ρ.hom) ≫ W.map) ≫ affStr k D'.dim =
      reducedPullbackFst Y.map (W.map ≫ ρ.hom) ≫ Y.Y.str
    calc (reducedPullbackSnd Y.map (W.map ≫ ρ.hom) ≫ W.map) ≫ affStr k D'.dim
        = reducedPullbackSnd Y.map (W.map ≫ ρ.hom) ≫ (W.map ≫ affStr k D'.dim) :=
          Category.assoc _ _ _
      _ = reducedPullbackSnd Y.map (W.map ≫ ρ.hom) ≫ (W.map ≫ (ρ.hom ≫ affStr k D.dim)) := by
          rw [ρ.over]
      _ = (reducedPullbackSnd Y.map (W.map ≫ ρ.hom) ≫ (W.map ≫ ρ.hom)) ≫ affStr k D.dim := by
          simp only [Category.assoc]
      _ = (reducedPullbackFst Y.map (W.map ≫ ρ.hom) ≫ Y.map) ≫ affStr k D.dim := by
          rw [reducedPullback_condition Y.map (W.map ≫ ρ.hom)]
      _ = reducedPullbackFst Y.map (W.map ≫ ρ.hom) ≫ Y.Y.str := by
          rw [Category.assoc, Y.over]
  mem := fun z => W.mem _
  phase := ((reducedPullbackFst Y.map (W.map ≫ ρ.hom)).appTop).hom Y.phase

/-- Pulling back a phase along `pullPiece` preserves admissibility. -/
theorem pullPiece_admissible (ρ : ConsSet.Hom D' D) (Y : RelVar D) (hY : e = true ∨ Y.phase = 0)
    (W : RelVar D') : e = true ∨ (Y.pullPiece ρ W).phase = 0 := by
  rcases hY with h | h
  · exact Or.inl h
  · exact Or.inr (by simp [pullPiece, h])

/-- Functoriality of `pullPiece` in `Y`. -/
def pullPieceHom (ρ : ConsSet.Hom D' D) {Y Y' : RelVar D} (f : Hom Y Y') (W : RelVar D') :
    Hom (Y.pullPiece ρ W) (Y'.pullPiece ρ W) where
  hom := reducedPullbackMap Y.map (W.map ≫ ρ.hom) Y'.map (W.map ≫ ρ.hom)
    f.hom (𝟙 W.Y.X) f.over.symm (Category.id_comp _).symm
  over := by
    let gW := W.map ≫ ρ.hom
    change reducedPullbackMap Y.map gW Y'.map gW f.hom (𝟙 W.Y.X) f.over.symm (Category.id_comp _).symm ≫
        (reducedPullbackSnd Y'.map gW ≫ W.map) =
      reducedPullbackSnd Y.map gW ≫ W.map
    rw [← Category.assoc]
    congr 1
    rw [reducedPullbackMap_snd, Category.comp_id]
  phase := by
    let gW := W.map ≫ ρ.hom
    change ((reducedPullbackMap Y.map gW Y'.map gW f.hom (𝟙 W.Y.X) f.over.symm
        (Category.id_comp _).symm).appTop).hom
        (((reducedPullbackFst Y'.map gW).appTop).hom Y'.phase) =
      ((reducedPullbackFst Y.map gW).appTop).hom Y.phase
    rw [appTop_comp_apply', reducedPullbackMap_fst, ← appTop_comp_apply', f.phase]

/-- Functoriality of `pullPiece` on isomorphisms in `Y`. -/
def pullPieceIso (ρ : ConsSet.Hom D' D) {Y Y' : RelVar D} (f : Iso Y Y') (W : RelVar D') :
    Iso (Y.pullPiece ρ W) (Y'.pullPiece ρ W) where
  iso :=
    let gW := W.map ≫ ρ.hom
    let a : (Y.pullPiece ρ W).Y.X ⟶ (Y'.pullPiece ρ W).Y.X := (pullPieceHom ρ f.toHom W).hom
    let b : (Y'.pullPiece ρ W).Y.X ⟶ (Y.pullPiece ρ W).Y.X := (pullPieceHom ρ f.symm.toHom W).hom
    { hom := a
      inv := b
      hom_inv_id := by
        apply reducedPullback_hom_ext
        · rw [Category.id_comp, Category.assoc]
          have hb : b ≫ reducedPullbackFst Y.map gW = reducedPullbackFst Y'.map gW ≫ f.iso.inv :=
            reducedPullbackMap_fst Y'.map gW Y.map gW f.iso.inv (𝟙 W.Y.X) f.symm.over.symm (Category.id_comp _).symm
          have ha : a ≫ reducedPullbackFst Y'.map gW = reducedPullbackFst Y.map gW ≫ f.iso.hom :=
            reducedPullbackMap_fst Y.map gW Y'.map gW f.iso.hom (𝟙 W.Y.X) f.over.symm (Category.id_comp _).symm
          rw [hb, ← Category.assoc, ha, Category.assoc, f.iso.hom_inv_id, Category.comp_id]
        · rw [Category.id_comp, Category.assoc]
          have hb : b ≫ reducedPullbackSnd Y.map gW = reducedPullbackSnd Y'.map gW :=
            (reducedPullbackMap_snd Y'.map gW Y.map gW f.iso.inv (𝟙 W.Y.X) f.symm.over.symm (Category.id_comp _).symm).trans
              (Category.comp_id _)
          have ha : a ≫ reducedPullbackSnd Y'.map gW = reducedPullbackSnd Y.map gW :=
            (reducedPullbackMap_snd Y.map gW Y'.map gW f.iso.hom (𝟙 W.Y.X) f.over.symm (Category.id_comp _).symm).trans
              (Category.comp_id _)
          rw [hb, ha]
      inv_hom_id := by
        apply reducedPullback_hom_ext
        · rw [Category.id_comp, Category.assoc]
          have ha : a ≫ reducedPullbackFst Y'.map gW = reducedPullbackFst Y.map gW ≫ f.iso.hom :=
            reducedPullbackMap_fst Y.map gW Y'.map gW f.iso.hom (𝟙 W.Y.X) f.over.symm (Category.id_comp _).symm
          have hb : b ≫ reducedPullbackFst Y.map gW = reducedPullbackFst Y'.map gW ≫ f.iso.inv :=
            reducedPullbackMap_fst Y'.map gW Y.map gW f.iso.inv (𝟙 W.Y.X) f.symm.over.symm (Category.id_comp _).symm
          rw [ha, ← Category.assoc, hb, Category.assoc, f.iso.inv_hom_id, Category.comp_id]
        · rw [Category.id_comp, Category.assoc]
          have ha : a ≫ reducedPullbackSnd Y'.map gW = reducedPullbackSnd Y.map gW :=
            (reducedPullbackMap_snd Y.map gW Y'.map gW f.iso.hom (𝟙 W.Y.X) f.over.symm (Category.id_comp _).symm).trans
              (Category.comp_id _)
          have hb : b ≫ reducedPullbackSnd Y.map gW = reducedPullbackSnd Y'.map gW :=
            (reducedPullbackMap_snd Y'.map gW Y.map gW f.iso.inv (𝟙 W.Y.X) f.symm.over.symm (Category.id_comp _).symm).trans
              (Category.comp_id _)
          rw [ha, hb] }
  over := (pullPieceHom ρ f.toHom W).over
  phase := (pullPieceHom ρ f.toHom W).phase

/-- `pullPiece` preserves scissor data in `Y`. -/
def pullPieceScissor (ρ : ConsSet.Hom D' D) {X Y Z : RelVar D} (c : Scissor X Y Z)
    (W : RelVar D') : Scissor (X.pullPiece ρ W) (Y.pullPiece ρ W) (Z.pullPiece ρ W) where
  i := pullPieceHom ρ c.i W
  j := pullPieceHom ρ c.j W
  closed := by
    have := c.closed
    have : IsImmersion (pullPieceHom ρ c.i W).hom :=
      reducedPullbackMap_immersion Y.map (W.map ≫ ρ.hom) X.map (W.map ≫ ρ.hom)
        c.i.hom (𝟙 W.Y.X) c.i.over.symm (Category.id_comp _).symm
    apply reduced_immersion_closed_of_range
    change IsClosed (Set.range (reducedPullbackMap Y.map (W.map ≫ ρ.hom) X.map (W.map ≫ ρ.hom)
      c.i.hom (𝟙 W.Y.X) c.i.over.symm (Category.id_comp _).symm))
    rw [reducedPullbackMap_range]
    have h1 : Set.range (𝟙 W.Y.X) = Set.univ := Set.range_id
    rw [h1, Set.preimage_univ, Set.inter_univ]
    exact c.i.hom.isClosedEmbedding.isClosed_range.preimage (reducedPullbackFst _ _).continuous
  open_ := by
    have := c.open_
    have : IsImmersion (pullPieceHom ρ c.j W).hom :=
      reducedPullbackMap_immersion Z.map (W.map ≫ ρ.hom) X.map (W.map ≫ ρ.hom)
        c.j.hom (𝟙 W.Y.X) c.j.over.symm (Category.id_comp _).symm
    apply reduced_immersion_open_of_range
    change IsOpen (Set.range (reducedPullbackMap Z.map (W.map ≫ ρ.hom) X.map (W.map ≫ ρ.hom)
      c.j.hom (𝟙 W.Y.X) c.j.over.symm (Category.id_comp _).symm))
    rw [reducedPullbackMap_range]
    have h1 : Set.range (𝟙 W.Y.X) = Set.univ := Set.range_id
    rw [h1, Set.preimage_univ, Set.inter_univ]
    exact c.j.hom.isOpenEmbedding.isOpen_range.preimage (reducedPullbackFst _ _).continuous
  compl := by
    change Set.range (reducedPullbackMap Z.map (W.map ≫ ρ.hom) X.map (W.map ≫ ρ.hom)
      c.j.hom (𝟙 W.Y.X) c.j.over.symm (Category.id_comp _).symm) =
      (Set.range (reducedPullbackMap Y.map (W.map ≫ ρ.hom) X.map (W.map ≫ ρ.hom)
        c.i.hom (𝟙 W.Y.X) c.i.over.symm (Category.id_comp _).symm))ᶜ
    rw [reducedPullbackMap_range, reducedPullbackMap_range]
    have h1 : Set.range (𝟙 W.Y.X) = Set.univ := Set.range_id
    rw [h1, Set.preimage_univ, Set.inter_univ, Set.inter_univ, c.compl]
    rfl

/-- Scheme isomorphism `((Y ×_k 𝔸^1_k)_red ×_{𝔸^m} W)_red ≅ ((Y ×_{𝔸^m} W)_red ×_k 𝔸^1_k)_red`. -/
def pullPieceTimesLineSchemeIso (ρ : ConsSet.Hom D' D) (Y : RelVar D) (W : RelVar D') :
    (Y.timesLine.pullPiece ρ W).Y.X ≅ ((Y.pullPiece ρ W).timesLine).Y.X := by
  let gW : W.Y.X ⟶ Aff k D.dim := W.map ≫ ρ.hom
  let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
  let q2 : Y.timesLine.Y.X ⟶ Aff k 1 := reducedPullbackSnd Y.Y.str (affStr k 1)
  let p1 : (Y.timesLine.pullPiece ρ W).Y.X ⟶ Y.timesLine.Y.X :=
    reducedPullbackFst Y.timesLine.map gW
  let p2 : (Y.timesLine.pullPiece ρ W).Y.X ⟶ W.Y.X :=
    reducedPullbackSnd Y.timesLine.map gW
  let toPW : (Y.timesLine.pullPiece ρ W).Y.X ⟶ (Y.pullPiece ρ W).Y.X :=
    reducedPullbackLift Y.map gW (p1 ≫ q1) p2 (by
      rw [Category.assoc]
      exact reducedPullback_condition Y.timesLine.map gW)
  let fwd : (Y.timesLine.pullPiece ρ W).Y.X ⟶ ((Y.pullPiece ρ W).timesLine).Y.X :=
    reducedPullbackLift (Y.pullPiece ρ W).Y.str (affStr k 1) toPW (p1 ≫ q2) (by
      change toPW ≫ (reducedPullbackFst Y.map gW ≫ Y.Y.str) = (p1 ≫ q2) ≫ affStr k 1
      rw [← Category.assoc, reducedPullbackLift_fst, Category.assoc, Category.assoc,
        reducedPullback_condition Y.Y.str (affStr k 1)])
  let r1 : ((Y.pullPiece ρ W).timesLine).Y.X ⟶ (Y.pullPiece ρ W).Y.X :=
    reducedPullbackFst (Y.pullPiece ρ W).Y.str (affStr k 1)
  let r2 : ((Y.pullPiece ρ W).timesLine).Y.X ⟶ Aff k 1 :=
    reducedPullbackSnd (Y.pullPiece ρ W).Y.str (affStr k 1)
  let s1 : (Y.pullPiece ρ W).Y.X ⟶ Y.Y.X := reducedPullbackFst Y.map gW
  let s2 : (Y.pullPiece ρ W).Y.X ⟶ W.Y.X := reducedPullbackSnd Y.map gW
  let toTL : ((Y.pullPiece ρ W).timesLine).Y.X ⟶ Y.timesLine.Y.X :=
    reducedPullbackLift Y.Y.str (affStr k 1) (r1 ≫ s1) r2 (by
      rw [Category.assoc]
      exact reducedPullback_condition (Y.pullPiece ρ W).Y.str (affStr k 1))
  let bwd : ((Y.pullPiece ρ W).timesLine).Y.X ⟶ (Y.timesLine.pullPiece ρ W).Y.X :=
    reducedPullbackLift Y.timesLine.map gW toTL (r1 ≫ s2) (by
      change toTL ≫ (q1 ≫ Y.map) = (r1 ≫ s2) ≫ gW
      rw [← Category.assoc, reducedPullbackLift_fst, Category.assoc, Category.assoc,
        reducedPullback_condition Y.map gW])
  refine
    { hom := fwd
      inv := bwd
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply reducedPullback_hom_ext
    · rw [Category.id_comp, Category.assoc]
      change fwd ≫ bwd ≫ p1 = p1
      have hb1 : bwd ≫ p1 = toTL := reducedPullbackLift_fst _ _ _ _ _
      rw [hb1]
      apply reducedPullback_hom_ext
      · rw [Category.assoc]
        change fwd ≫ toTL ≫ q1 = p1 ≫ q1
        rw [reducedPullbackLift_fst, ← Category.assoc]
        rw [reducedPullbackLift_fst, reducedPullbackLift_fst]
      · rw [Category.assoc]
        change fwd ≫ toTL ≫ q2 = p1 ≫ q2
        rw [reducedPullbackLift_snd]
        exact reducedPullbackLift_snd _ _ _ _ _
    · rw [Category.id_comp, Category.assoc]
      change fwd ≫ bwd ≫ p2 = p2
      have hb2 : bwd ≫ p2 = r1 ≫ s2 := reducedPullbackLift_snd _ _ _ _ _
      rw [hb2, ← Category.assoc]
      change (fwd ≫ r1) ≫ s2 = p2
      rw [reducedPullbackLift_fst, reducedPullbackLift_snd]
  · apply reducedPullback_hom_ext
    · rw [Category.id_comp, Category.assoc]
      change bwd ≫ fwd ≫ r1 = r1
      have hf1 : fwd ≫ r1 = toPW := reducedPullbackLift_fst _ _ _ _ _
      rw [hf1]
      apply reducedPullback_hom_ext
      · rw [Category.assoc]
        change bwd ≫ toPW ≫ s1 = r1 ≫ s1
        rw [reducedPullbackLift_fst, ← Category.assoc]
        rw [reducedPullbackLift_fst, reducedPullbackLift_fst]
      · rw [Category.assoc]
        change bwd ≫ toPW ≫ s2 = r1 ≫ s2
        rw [reducedPullbackLift_snd]
        exact reducedPullbackLift_snd _ _ _ _ _
    · rw [Category.id_comp, Category.assoc]
      change bwd ≫ fwd ≫ r2 = r2
      have hf2 : fwd ≫ r2 = p1 ≫ q2 := reducedPullbackLift_snd _ _ _ _ _
      rw [hf2, ← Category.assoc]
      change (bwd ≫ p1) ≫ q2 = r2
      rw [reducedPullbackLift_fst, reducedPullbackLift_snd]

/-- The scheme isomorphism `pullPieceTimesLineSchemeIso` commutes with the projections to `Y`. -/
theorem pullPieceTimesLineSchemeIso_fst_fst (ρ : ConsSet.Hom D' D) (Y : RelVar D) (W : RelVar D') :
    (pullPieceTimesLineSchemeIso ρ Y W).hom ≫
        (reducedPullbackFst (Y.pullPiece ρ W).Y.str (affStr k 1) :
          ((Y.pullPiece ρ W).timesLine).Y.X ⟶ (Y.pullPiece ρ W).Y.X) ≫
        (reducedPullbackFst Y.map (W.map ≫ ρ.hom) : (Y.pullPiece ρ W).Y.X ⟶ Y.Y.X) =
      (reducedPullbackFst Y.timesLine.map (W.map ≫ ρ.hom) :
          (Y.timesLine.pullPiece ρ W).Y.X ⟶ Y.timesLine.Y.X) ≫
        (reducedPullbackFst Y.Y.str (affStr k 1) : Y.timesLine.Y.X ⟶ Y.Y.X) := by
  unfold pullPieceTimesLineSchemeIso
  dsimp only
  rw [← Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_fst]

/-- The scheme isomorphism `pullPieceTimesLineSchemeIso` commutes with the projections to `W`. -/
theorem pullPieceTimesLineSchemeIso_fst_snd (ρ : ConsSet.Hom D' D) (Y : RelVar D) (W : RelVar D') :
    (pullPieceTimesLineSchemeIso ρ Y W).hom ≫
        (reducedPullbackFst (Y.pullPiece ρ W).Y.str (affStr k 1) :
          ((Y.pullPiece ρ W).timesLine).Y.X ⟶ (Y.pullPiece ρ W).Y.X) ≫
        (reducedPullbackSnd Y.map (W.map ≫ ρ.hom) : (Y.pullPiece ρ W).Y.X ⟶ W.Y.X) =
      reducedPullbackSnd Y.timesLine.map (W.map ≫ ρ.hom) := by
  unfold pullPieceTimesLineSchemeIso
  dsimp only
  rw [← Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_snd]

/-- The scheme isomorphism `pullPieceTimesLineSchemeIso` commutes with the projections to `𝔸^1_k`. -/
theorem pullPieceTimesLineSchemeIso_snd (ρ : ConsSet.Hom D' D) (Y : RelVar D) (W : RelVar D') :
    (pullPieceTimesLineSchemeIso ρ Y W).hom ≫
        (reducedPullbackSnd (Y.pullPiece ρ W).Y.str (affStr k 1) :
          ((Y.pullPiece ρ W).timesLine).Y.X ⟶ Aff k 1) =
      (reducedPullbackFst Y.timesLine.map (W.map ≫ ρ.hom) :
          (Y.timesLine.pullPiece ρ W).Y.X ⟶ Y.timesLine.Y.X) ≫
        (reducedPullbackSnd Y.Y.str (affStr k 1) : Y.timesLine.Y.X ⟶ Aff k 1) := by
  unfold pullPieceTimesLineSchemeIso
  dsimp only
  exact reducedPullbackLift_snd _ _ _ _ _

/-- `pullPiece` commutes with `timesLine`. -/
def pullPieceTimesLineIso (ρ : ConsSet.Hom D' D) (Y : RelVar D) (W : RelVar D') :
    Iso (Y.timesLine.pullPiece ρ W) ((Y.pullPiece ρ W).timesLine) where
  iso := pullPieceTimesLineSchemeIso ρ Y W
  over := by
    let e := pullPieceTimesLineSchemeIso ρ Y W
    let r1 : ((Y.pullPiece ρ W).timesLine).Y.X ⟶ (Y.pullPiece ρ W).Y.X :=
      reducedPullbackFst (Y.pullPiece ρ W).Y.str (affStr k 1)
    let s2 : (Y.pullPiece ρ W).Y.X ⟶ W.Y.X := reducedPullbackSnd Y.map (W.map ≫ ρ.hom)
    change e.hom ≫ (r1 ≫ (s2 ≫ W.map)) =
      reducedPullbackSnd Y.timesLine.map (W.map ≫ ρ.hom) ≫ W.map
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [Category.assoc]
    exact pullPieceTimesLineSchemeIso_fst_snd ρ Y W
  phase := by
    let e := pullPieceTimesLineSchemeIso ρ Y W
    let r1 : ((Y.pullPiece ρ W).timesLine).Y.X ⟶ (Y.pullPiece ρ W).Y.X :=
      reducedPullbackFst (Y.pullPiece ρ W).Y.str (affStr k 1)
    let r2 : ((Y.pullPiece ρ W).timesLine).Y.X ⟶ Aff k 1 :=
      reducedPullbackSnd (Y.pullPiece ρ W).Y.str (affStr k 1)
    let s1 : (Y.pullPiece ρ W).Y.X ⟶ Y.Y.X := reducedPullbackFst Y.map (W.map ≫ ρ.hom)
    let p1 : (Y.timesLine.pullPiece ρ W).Y.X ⟶ Y.timesLine.Y.X :=
      reducedPullbackFst Y.timesLine.map (W.map ≫ ρ.hom)
    let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
    let q2 : Y.timesLine.Y.X ⟶ Aff k 1 := reducedPullbackSnd Y.Y.str (affStr k 1)
    change (e.hom.appTop).hom
      ((r1.appTop).hom ((s1.appTop).hom Y.phase) + (r2.appTop).hom (lineCoord (k := k))) =
      (p1.appTop).hom ((q1.appTop).hom Y.phase + (q2.appTop).hom (lineCoord (k := k)))
    rw [map_add, map_add]
    congr 1
    · rw [appTop_comp_apply', appTop_comp_apply', Category.assoc,
        pullPieceTimesLineSchemeIso_fst_fst ρ Y W, ← appTop_comp_apply']
    · rw [appTop_comp_apply', pullPieceTimesLineSchemeIso_snd ρ Y W, ← appTop_comp_apply']

/-- `pullPiece` commutes with `timesLine0`. -/
def pullPieceTimesLine0Iso (ρ : ConsSet.Hom D' D) (Y : RelVar D) (W : RelVar D') :
    Iso (Y.timesLine0.pullPiece ρ W) ((Y.pullPiece ρ W).timesLine0) where
  iso := pullPieceTimesLineSchemeIso ρ Y W
  over := (pullPieceTimesLineIso ρ Y W).over
  phase := by
    let e := pullPieceTimesLineSchemeIso ρ Y W
    let r1 : ((Y.pullPiece ρ W).timesLine).Y.X ⟶ (Y.pullPiece ρ W).Y.X :=
      reducedPullbackFst (Y.pullPiece ρ W).Y.str (affStr k 1)
    let s1 : (Y.pullPiece ρ W).Y.X ⟶ Y.Y.X := reducedPullbackFst Y.map (W.map ≫ ρ.hom)
    let p1 : (Y.timesLine.pullPiece ρ W).Y.X ⟶ Y.timesLine.Y.X :=
      reducedPullbackFst Y.timesLine.map (W.map ≫ ρ.hom)
    let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
    change (e.hom.appTop).hom ((r1.appTop).hom ((s1.appTop).hom Y.phase)) =
      (p1.appTop).hom ((q1.appTop).hom Y.phase)
    rw [appTop_comp_apply', appTop_comp_apply', Category.assoc,
      pullPieceTimesLineSchemeIso_fst_fst ρ Y W, ← appTop_comp_apply']

/-- When `W.map` is an immersion, `pullPiece ρ _ W` preserves products. -/
def pullPieceProdIso (ρ : ConsSet.Hom D' D) (Y Y' : RelVar D) (W : RelVar D')
    [IsImmersion W.map] :
    Iso ((Y.prod Y').pullPiece ρ W) ((Y.pullPiece ρ W).prod (Y'.pullPiece ρ W)) := by
  let gW : W.Y.X ⟶ Aff k D.dim := W.map ≫ ρ.hom
  let q1 : (Y.prod Y').Y.X ⟶ Y.Y.X := reducedPullbackFst Y.map Y'.map
  let q2 : (Y.prod Y').Y.X ⟶ Y'.Y.X := reducedPullbackSnd Y.map Y'.map
  let p1 : ((Y.prod Y').pullPiece ρ W).Y.X ⟶ (Y.prod Y').Y.X :=
    reducedPullbackFst (Y.prod Y').map gW
  let p2 : ((Y.prod Y').pullPiece ρ W).Y.X ⟶ W.Y.X :=
    reducedPullbackSnd (Y.prod Y').map gW
  let toP1 : ((Y.prod Y').pullPiece ρ W).Y.X ⟶ (Y.pullPiece ρ W).Y.X :=
    reducedPullbackLift Y.map gW (p1 ≫ q1) p2 (by
      rw [Category.assoc]
      exact reducedPullback_condition (Y.prod Y').map gW)
  let toP2 : ((Y.prod Y').pullPiece ρ W).Y.X ⟶ (Y'.pullPiece ρ W).Y.X :=
    reducedPullbackLift Y'.map gW (p1 ≫ q2) p2 (by
      rw [Category.assoc, ← reducedPullback_condition Y.map Y'.map]
      exact reducedPullback_condition (Y.prod Y').map gW)
  let fwd : ((Y.prod Y').pullPiece ρ W).Y.X ⟶ ((Y.pullPiece ρ W).prod (Y'.pullPiece ρ W)).Y.X :=
    reducedPullbackLift (Y.pullPiece ρ W).map (Y'.pullPiece ρ W).map toP1 toP2 (by
      change toP1 ≫ (reducedPullbackSnd Y.map gW ≫ W.map) =
        toP2 ≫ (reducedPullbackSnd Y'.map gW ≫ W.map)
      rw [← Category.assoc, ← Category.assoc, reducedPullbackLift_snd, reducedPullbackLift_snd])
  let r1 : ((Y.pullPiece ρ W).prod (Y'.pullPiece ρ W)).Y.X ⟶ (Y.pullPiece ρ W).Y.X :=
    reducedPullbackFst (Y.pullPiece ρ W).map (Y'.pullPiece ρ W).map
  let r2 : ((Y.pullPiece ρ W).prod (Y'.pullPiece ρ W)).Y.X ⟶ (Y'.pullPiece ρ W).Y.X :=
    reducedPullbackSnd (Y.pullPiece ρ W).map (Y'.pullPiece ρ W).map
  let s1 : (Y.pullPiece ρ W).Y.X ⟶ Y.Y.X := reducedPullbackFst Y.map gW
  let s2 : (Y.pullPiece ρ W).Y.X ⟶ W.Y.X := reducedPullbackSnd Y.map gW
  let t1 : (Y'.pullPiece ρ W).Y.X ⟶ Y'.Y.X := reducedPullbackFst Y'.map gW
  let t2 : (Y'.pullPiece ρ W).Y.X ⟶ W.Y.X := reducedPullbackSnd Y'.map gW
  have hrs : r1 ≫ s2 = r2 ≫ t2 := by
    have h := reducedPullback_condition (Y.pullPiece ρ W).map (Y'.pullPiece ρ W).map
    change r1 ≫ (s2 ≫ W.map) = r2 ≫ (t2 ≫ W.map) at h
    rw [← Category.assoc, ← Category.assoc] at h
    exact (cancel_mono W.map).mp h
  let toProd : ((Y.pullPiece ρ W).prod (Y'.pullPiece ρ W)).Y.X ⟶ (Y.prod Y').Y.X :=
    reducedPullbackLift Y.map Y'.map (r1 ≫ s1) (r2 ≫ t1) (by
      calc (r1 ≫ s1) ≫ Y.map
          = r1 ≫ (s1 ≫ Y.map) := Category.assoc _ _ _
        _ = r1 ≫ (s2 ≫ gW) := by rw [reducedPullback_condition Y.map gW]
        _ = (r1 ≫ s2) ≫ gW := (Category.assoc _ _ _).symm
        _ = (r2 ≫ t2) ≫ gW := by rw [hrs]
        _ = r2 ≫ (t2 ≫ gW) := Category.assoc _ _ _
        _ = r2 ≫ (t1 ≫ Y'.map) := by rw [← reducedPullback_condition Y'.map gW]
        _ = (r2 ≫ t1) ≫ Y'.map := (Category.assoc _ _ _).symm)
  let bwd : ((Y.pullPiece ρ W).prod (Y'.pullPiece ρ W)).Y.X ⟶ ((Y.prod Y').pullPiece ρ W).Y.X :=
    reducedPullbackLift (Y.prod Y').map gW toProd (r1 ≫ s2) (by
      change toProd ≫ (q1 ≫ Y.map) = (r1 ≫ s2) ≫ gW
      rw [← Category.assoc, reducedPullbackLift_fst, Category.assoc,
        reducedPullback_condition Y.map gW, Category.assoc])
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
        rw [reducedPullbackLift_fst, ← Category.assoc]
        rw [reducedPullbackLift_fst, reducedPullbackLift_fst]
      · rw [Category.assoc]
        change fwd ≫ toProd ≫ q2 = p1 ≫ q2
        rw [reducedPullbackLift_snd, ← Category.assoc]
        rw [reducedPullbackLift_snd, reducedPullbackLift_fst]
    · rw [Category.id_comp, Category.assoc]
      change fwd ≫ bwd ≫ p2 = p2
      have hb2 : bwd ≫ p2 = r1 ≫ s2 := reducedPullbackLift_snd _ _ _ _ _
      rw [hb2, ← Category.assoc]
      change (fwd ≫ r1) ≫ s2 = p2
      rw [reducedPullbackLift_fst, reducedPullbackLift_snd]
  · apply reducedPullback_hom_ext
    · rw [Category.id_comp, Category.assoc]
      change bwd ≫ fwd ≫ r1 = r1
      have hf1 : fwd ≫ r1 = toP1 := reducedPullbackLift_fst _ _ _ _ _
      rw [hf1]
      apply reducedPullback_hom_ext
      · rw [Category.assoc]
        change bwd ≫ toP1 ≫ s1 = r1 ≫ s1
        rw [reducedPullbackLift_fst, ← Category.assoc]
        rw [reducedPullbackLift_fst, reducedPullbackLift_fst]
      · rw [Category.assoc]
        change bwd ≫ toP1 ≫ s2 = r1 ≫ s2
        rw [reducedPullbackLift_snd]
        exact reducedPullbackLift_snd _ _ _ _ _
    · rw [Category.id_comp, Category.assoc]
      change bwd ≫ fwd ≫ r2 = r2
      have hf2 : fwd ≫ r2 = toP2 := reducedPullbackLift_snd _ _ _ _ _
      rw [hf2]
      apply reducedPullback_hom_ext
      · rw [Category.assoc]
        change bwd ≫ toP2 ≫ t1 = r2 ≫ t1
        rw [reducedPullbackLift_fst, ← Category.assoc]
        rw [reducedPullbackLift_fst, reducedPullbackLift_snd]
      · rw [Category.assoc]
        change bwd ≫ toP2 ≫ t2 = r2 ≫ t2
        rw [reducedPullbackLift_snd]
        exact (reducedPullbackLift_snd _ _ _ _ _).trans hrs
  · change fwd ≫ (r1 ≫ (s2 ≫ W.map)) = p2 ≫ W.map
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

/-- Products of pull-backs over disjoint pieces of `D'` are empty. -/
theorem pullPiece_prod_isEmpty_of_disjoint (ρ : ConsSet.Hom D' D) (Y Y' : RelVar D)
    (W₁ W₂ : RelVar D') (hdisj : Disjoint (Set.range W₁.map) (Set.range W₂.map)) :
    IsEmpty ((Y.pullPiece ρ W₁).prod (Y'.pullPiece ρ W₂)).Y.X := by
  refine ⟨fun z => ?_⟩
  have h := congrArg (fun m => m z)
    (reducedPullback_condition (Y.pullPiece ρ W₁).map (Y'.pullPiece ρ W₂).map)
  have h1 : ((Y.pullPiece ρ W₁).map
      (reducedPullbackFst (Y.pullPiece ρ W₁).map (Y'.pullPiece ρ W₂).map z)) ∈ Set.range W₁.map :=
    ⟨reducedPullbackSnd Y.map (W₁.map ≫ ρ.hom)
      (reducedPullbackFst (Y.pullPiece ρ W₁).map (Y'.pullPiece ρ W₂).map z), rfl⟩
  have h2 : ((Y'.pullPiece ρ W₂).map
      (reducedPullbackSnd (Y.pullPiece ρ W₁).map (Y'.pullPiece ρ W₂).map z)) ∈ Set.range W₂.map :=
    ⟨reducedPullbackSnd Y'.map (W₂.map ≫ ρ.hom)
      (reducedPullbackSnd (Y.pullPiece ρ W₁).map (Y'.pullPiece ρ W₂).map z), rfl⟩
  change (Y.pullPiece ρ W₁).map (reducedPullbackFst _ _ z) =
    (Y'.pullPiece ρ W₂).map (reducedPullbackSnd _ _ z) at h
  rw [← h] at h2
  exact Set.disjoint_left.mp hdisj h1 h2

end RelVar

/-- Admissible pull-back of a generator along `ρ` and a variety `W` over `D'`. -/
def Adm.pullPiece (ρ : ConsSet.Hom D' D) (Y : Adm D e) (W : RelVar D') : Adm D' e :=
  ⟨Y.1.pullPiece ρ W, RelVar.pullPiece_admissible ρ Y.1 Y.2 W⟩

namespace K0

/-- Additive pull-back to a fixed variety `W` over `D'`. -/
def pullPieceAdd (ρ : ConsSet.Hom D' D) (W : RelVar D') : K0 D e →+ K0 D' e :=
  lift (fun Y => cls (Y.pullPiece ρ W)) (by
    intro r hr
    cases hr with
    | iso Y Y' f =>
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact cls_iso _ _ (RelVar.pullPieceIso ρ f W)
    | empty Y h =>
      rw [FreeAbelianGroup.lift_apply_of]
      apply cls_empty
      exact ⟨fun z => h.elim (reducedPullbackFst Y.1.map (W.map ≫ ρ.hom) z)⟩
    | scissor X Y Z c =>
      rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
      exact cls_scissor _ _ _ (RelVar.pullPieceScissor ρ c W)
    | exp he Y =>
      rw [FreeAbelianGroup.lift_apply_of]
      have hiso := RelVar.pullPieceTimesLineIso ρ Y.1 W
      rw [cls_iso _ ⟨(Y.1.pullPiece ρ W).timesLine, Or.inl he⟩ hiso]
      exact cls_timesLine he (Y.pullPiece ρ W))

/-- Evaluation of `pullPieceAdd` on the class of an admissible variety. -/
theorem pullPieceAdd_cls (ρ : ConsSet.Hom D' D) (W : RelVar D') (Y : Adm D e) :
    pullPieceAdd ρ W (cls Y) = cls (Y.pullPiece ρ W) :=
  lift_cls _ _ Y

/-- The additive pull-back map `K0 D e →+ K0 D' e`, summing `pullPieceAdd` over the pieces of
`D'.partition`. -/
def pullAdd (ρ : ConsSet.Hom D' D) : K0 D e →+ K0 D' e :=
  ∑ j : D'.partition.index, pullPieceAdd ρ (D'.pieceAdm e j).1

/-- Evaluation of `pullAdd` on the class of an admissible variety as a sum over `D'.partition`. -/
theorem pullAdd_cls (ρ : ConsSet.Hom D' D) (Y : Adm D e) :
    pullAdd ρ (cls Y) = ∑ j : D'.partition.index, cls (Y.pullPiece ρ (D'.pieceAdm e j).1) := by
  change (∑ j : D'.partition.index, pullPieceAdd ρ (D'.pieceAdm e j).1) (cls Y) = _
  rw [AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact pullPieceAdd_cls ρ (D'.pieceAdm e j).1 Y

/-- `pullAdd ρ` sends `1_D` to `1_{D'}`. -/
theorem pullAdd_one (ρ : ConsSet.Hom D' D) : pullAdd ρ (1 : K0 D e) = 1 := by
  change pullAdd ρ (∑ i : D.partition.index, cls (D.pieceAdm e i)) =
    ∑ j : D'.partition.index, cls (D'.pieceAdm e j)
  rw [map_sum]
  simp_rw [pullAdd_cls]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let W := D'.pieceAdm e j
  let hproj (i : D.partition.index) :
      RelVar.Hom ((D.pieceAdm e i).pullPiece ρ W.1).1 W.1 :=
    { hom := reducedPullbackSnd (D.pieceAdm e i).1.map (W.1.map ≫ ρ.hom)
      over := rfl
      phase := by
        change ((reducedPullbackSnd (D.pieceAdm e i).1.map (W.1.map ≫ ρ.hom)).appTop).hom W.1.phase =
          ((reducedPullbackFst (D.pieceAdm e i).1.map (W.1.map ≫ ρ.hom)).appTop).hom (D.pieceAdm e i).1.phase
        have h1 : W.1.phase = 0 := rfl
        have h2 : (D.pieceAdm e i).1.phase = 0 := rfl
        simp [h1, h2] }
  have himm (i : D.partition.index) : IsImmersion (hproj i).hom := by
    have : IsImmersion (D.pieceAdm e i).1.map :=
      reducedLocallyClosedInclusion_isImmersion (D.partition.piece i) (D.partition.locallyClosed i)
    change IsImmersion (reducedPullbackSnd (D.pieceAdm e i).1.map (W.1.map ≫ ρ.hom))
    unfold reducedPullbackSnd
    infer_instance
  symm
  apply cls_immersed_partition W (fun i => (D.pieceAdm e i).pullPiece ρ W.1) hproj
  intro w
  have hwD : ρ.hom (W.1.map w) ∈ D.carrier := ρ.mapsTo _ (W.1.mem w)
  obtain ⟨i, hi, huniq⟩ := (D.partition.partition (ρ.hom (W.1.map w))).mp hwD
  have hrange (l : D.partition.index) :
      w ∈ Set.range (hproj l).hom ↔ ρ.hom (W.1.map w) ∈ D.partition.piece l := by
    change w ∈ Set.range (reducedPullbackSnd (D.pieceAdm e l).1.map (W.1.map ≫ ρ.hom)) ↔ _
    rw [reducedPullbackSnd_range]
    change (W.1.map ≫ ρ.hom) w ∈
      Set.range (reducedLocallyClosedInclusion (D.partition.piece l) (D.partition.locallyClosed l)) ↔ _
    rw [reducedLocallyClosedInclusion_range]
    rfl
  exact ⟨i, (hrange i).mpr hi, fun l hl => huniq l ((hrange l).mp hl)⟩

/-- `pullAdd ρ` is multiplicative. -/
theorem pullAdd_mul (ρ : ConsSet.Hom D' D) (x y : K0 D e) :
    pullAdd ρ (x * y) = pullAdd ρ x * pullAdd ρ y := by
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
      rw [cls_mul_cls, pullAdd_cls, pullAdd_cls, pullAdd_cls, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      rw [Finset.sum_eq_single j]
      · rw [cls_mul_cls]
        have : IsImmersion (D'.pieceAdm e j).1.map :=
          reducedLocallyClosedInclusion_isImmersion (D'.partition.piece j) (D'.partition.locallyClosed j)
        exact cls_iso _ _ (RelVar.pullPieceProdIso ρ Y.1 Y'.1 (D'.pieceAdm e j).1)
      · intro l _ hlj
        rw [cls_mul_cls]
        apply cls_empty
        apply RelVar.pullPiece_prod_isEmpty_of_disjoint
        change Disjoint
          (Set.range (reducedLocallyClosedInclusion (D'.partition.piece j) (D'.partition.locallyClosed j)))
          (Set.range (reducedLocallyClosedInclusion (D'.partition.piece l) (D'.partition.locallyClosed l)))
        rw [reducedLocallyClosedInclusion_range, reducedLocallyClosedInclusion_range]
        exact D'.partition_piece_disjoint hlj.symm
      · intro h
        exact absurd (Finset.mem_univ j) h

/-- Multiplication by `𝕃_D` written with the explicit admissibility witness `Adm.timesLine0`. -/
theorem L_mul_cls_adm (Y : Adm D e) : L D e * cls Y = cls Y.timesLine0 :=
  L_mul_cls Y

/-- `pullAdd ρ` sends `𝕃_D` to `𝕃_{D'}`. -/
theorem pullAdd_L (ρ : ConsSet.Hom D' D) : pullAdd ρ (L D e) = L D' e := by
  have htimes (Y : Adm D e) : pullAdd ρ (cls Y.timesLine0) = L D' e * pullAdd ρ (cls Y) := by
    rw [pullAdd_cls, pullAdd_cls, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cls_iso _ (Y.pullPiece ρ (D'.pieceAdm e j).1).timesLine0
      (RelVar.pullPieceTimesLine0Iso ρ Y.1 (D'.pieceAdm e j).1)]
    exact (L_mul_cls_adm (Y.pullPiece ρ (D'.pieceAdm e j).1)).symm
  change pullAdd ρ (∑ i : D.partition.index, cls (D.pieceAdm e i).timesLine0) = L D' e
  rw [map_sum]
  simp_rw [htimes]
  rw [← Finset.mul_sum, ← map_sum]
  change L D' e * pullAdd ρ 1 = L D' e
  rw [pullAdd_one, mul_one]

/-- Pull-back along any morphism whose ambient map is the identity is the identity on `K0 D e`. -/
theorem pullAdd_id_aux (ρ : ConsSet.Hom D D) (hρ : ρ.hom = 𝟙 (Aff k D.dim)) (x : K0 D e) :
    pullAdd ρ x = x := by
  induction x using induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | neg a ha => simp [map_neg, ha]
  | cls Y =>
    rw [pullAdd_cls]
    let hproj (j : D.partition.index) :
        RelVar.Hom (Y.pullPiece ρ (D.pieceAdm e j).1).1 Y.1 :=
      { hom := reducedPullbackFst Y.1.map ((D.pieceAdm e j).1.map ≫ ρ.hom)
        over := by
          change reducedPullbackFst Y.1.map ((D.pieceAdm e j).1.map ≫ ρ.hom) ≫ Y.1.map =
            reducedPullbackSnd Y.1.map ((D.pieceAdm e j).1.map ≫ ρ.hom) ≫ (D.pieceAdm e j).1.map
          rw [reducedPullback_condition, hρ, Category.comp_id]
        phase := rfl }
    have himm (j : D.partition.index) : IsImmersion (hproj j).hom := by
      have : IsImmersion ((D.pieceAdm e j).1.map ≫ ρ.hom) := by
        rw [hρ, Category.comp_id]
        exact reducedLocallyClosedInclusion_isImmersion (D.partition.piece j) (D.partition.locallyClosed j)
      change IsImmersion (reducedPullbackFst Y.1.map ((D.pieceAdm e j).1.map ≫ ρ.hom))
      unfold reducedPullbackFst
      infer_instance
    symm
    apply cls_immersed_partition Y (fun j => Y.pullPiece ρ (D.pieceAdm e j).1) hproj
    intro y
    have hyD : Y.1.map y ∈ D.carrier := Y.1.mem y
    obtain ⟨j, hj, huniq⟩ := (D.partition.partition (Y.1.map y)).mp hyD
    have hrange (l : D.partition.index) :
        y ∈ Set.range (hproj l).hom ↔ Y.1.map y ∈ D.partition.piece l := by
      change y ∈ Set.range (reducedPullbackFst Y.1.map ((D.pieceAdm e l).1.map ≫ ρ.hom)) ↔ _
      rw [reducedPullbackFst_range, hρ, Category.comp_id]
      change Y.1.map y ∈
        Set.range (reducedLocallyClosedInclusion (D.partition.piece l) (D.partition.locallyClosed l)) ↔ _
      rw [reducedLocallyClosedInclusion_range]
    exact ⟨j, (hrange j).mpr hj, fun l hl => huniq l ((hrange l).mp hl)⟩

/-- Functoriality of pull-back under composition of morphisms of constructible sets. -/
theorem pullAdd_comp_aux (σ : ConsSet.Hom D'' D') (ρ : ConsSet.Hom D' D) (τ : ConsSet.Hom D'' D)
    (hτ : τ.hom = σ.hom ≫ ρ.hom) (x : K0 D e) :
    pullAdd τ x = pullAdd σ (pullAdd ρ x) := by
  induction x using induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | neg a ha => simp [map_neg, ha]
  | cls Y =>
    rw [pullAdd_cls, pullAdd_cls, map_sum]
    simp_rw [pullAdd_cls]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    let U : RelVar D'' := (D''.pieceAdm e l).1
    let A : RelVar D'' := Y.1.pullPiece τ U
    let gU : U.Y.X ⟶ Aff k D.dim := U.map ≫ τ.hom
    let gU' : U.Y.X ⟶ Aff k D'.dim := U.map ≫ σ.hom
    let pr1A : A.Y.X ⟶ Y.1.Y.X := reducedPullbackFst Y.1.map gU
    let pr2A : A.Y.X ⟶ U.Y.X := reducedPullbackSnd Y.1.map gU
    let B (j : D'.partition.index) : Adm D'' e :=
      (Y.pullPiece ρ (D'.pieceAdm e j).1).pullPiece σ U
    let φ (j : D'.partition.index) : RelVar.Hom (B j).1 A :=
      let S : RelVar D' := (D'.pieceAdm e j).1
      let YS : RelVar D' := Y.1.pullPiece ρ S
      let q1 : YS.Y.X ⟶ Y.1.Y.X := reducedPullbackFst Y.1.map (S.map ≫ ρ.hom)
      let q2 : YS.Y.X ⟶ S.Y.X := reducedPullbackSnd Y.1.map (S.map ≫ ρ.hom)
      let p1 : (YS.pullPiece σ U).Y.X ⟶ YS.Y.X := reducedPullbackFst YS.map gU'
      let p2 : (YS.pullPiece σ U).Y.X ⟶ U.Y.X := reducedPullbackSnd YS.map gU'
      let m : (YS.pullPiece σ U).Y.X ⟶ A.Y.X :=
        reducedPullbackLift Y.1.map gU (p1 ≫ q1) p2 (by
          calc (p1 ≫ q1) ≫ Y.1.map
              = p1 ≫ (q1 ≫ Y.1.map) := Category.assoc _ _ _
            _ = p1 ≫ (q2 ≫ (S.map ≫ ρ.hom)) := by rw [reducedPullback_condition Y.1.map (S.map ≫ ρ.hom)]
            _ = (p1 ≫ YS.map) ≫ ρ.hom := by simp only [YS, RelVar.pullPiece, q2, Category.assoc]
            _ = (p2 ≫ gU') ≫ ρ.hom := by rw [reducedPullback_condition YS.map gU']
            _ = p2 ≫ gU := by simp only [gU, gU', hτ, Category.assoc])
      { hom := m
        over := by
          change m ≫ (pr2A ≫ U.map) = p2 ≫ U.map
          rw [← Category.assoc]
          congr 1
          exact reducedPullbackLift_snd _ _ _ _ _
        phase := by
          change (m.appTop).hom ((pr1A.appTop).hom Y.1.phase) =
            (p1.appTop).hom ((q1.appTop).hom Y.1.phase)
          rw [appTop_comp_apply', reducedPullbackLift_fst, ← appTop_comp_apply'] }
    have hBC (j : D'.partition.index) :
        ∃ (eiso : (B j).1.Y.X ≅ reducedPullback (pr2A ≫ gU') (D'.pieceAdm e j).1.map),
          eiso.hom ≫ reducedPullbackFst (pr2A ≫ gU') (D'.pieceAdm e j).1.map = (φ j).hom := by
      let S : RelVar D' := (D'.pieceAdm e j).1
      let YS : RelVar D' := Y.1.pullPiece ρ S
      let q1 : YS.Y.X ⟶ Y.1.Y.X := reducedPullbackFst Y.1.map (S.map ≫ ρ.hom)
      let q2 : YS.Y.X ⟶ S.Y.X := reducedPullbackSnd Y.1.map (S.map ≫ ρ.hom)
      let p1 : (YS.pullPiece σ U).Y.X ⟶ YS.Y.X := reducedPullbackFst YS.map gU'
      let p2 : (YS.pullPiece σ U).Y.X ⟶ U.Y.X := reducedPullbackSnd YS.map gU'
      let c1 : reducedPullback (pr2A ≫ gU') S.map ⟶ A.Y.X := reducedPullbackFst (pr2A ≫ gU') S.map
      let c2 : reducedPullback (pr2A ≫ gU') S.map ⟶ S.Y.X := reducedPullbackSnd (pr2A ≫ gU') S.map
      let fwd : (YS.pullPiece σ U).Y.X ⟶ reducedPullback (pr2A ≫ gU') S.map :=
        reducedPullbackLift (pr2A ≫ gU') S.map (φ j).hom (p1 ≫ q2) (by
          calc (φ j).hom ≫ (pr2A ≫ gU')
              = ((φ j).hom ≫ pr2A) ≫ gU' := (Category.assoc _ _ _).symm
            _ = p2 ≫ gU' := by
                have hφ2 : (φ j).hom ≫ pr2A = p2 := reducedPullbackLift_snd _ _ _ _ _
                rw [hφ2]
            _ = p1 ≫ YS.map := (reducedPullback_condition YS.map gU').symm
            _ = (p1 ≫ q2) ≫ S.map := by simp only [YS, RelVar.pullPiece, q2, Category.assoc])
      let toYS : reducedPullback (pr2A ≫ gU') S.map ⟶ YS.Y.X :=
        reducedPullbackLift Y.1.map (S.map ≫ ρ.hom) (c1 ≫ pr1A) c2 (by
          calc (c1 ≫ pr1A) ≫ Y.1.map
              = c1 ≫ (pr1A ≫ Y.1.map) := Category.assoc _ _ _
            _ = c1 ≫ (pr2A ≫ gU) := by rw [reducedPullback_condition Y.1.map gU]
            _ = (c1 ≫ (pr2A ≫ gU')) ≫ ρ.hom := by simp only [gU, gU', hτ, Category.assoc]
            _ = (c2 ≫ S.map) ≫ ρ.hom := by rw [reducedPullback_condition (pr2A ≫ gU') S.map]
            _ = c2 ≫ (S.map ≫ ρ.hom) := Category.assoc _ _ _)
      let bwd : reducedPullback (pr2A ≫ gU') S.map ⟶ (YS.pullPiece σ U).Y.X :=
        reducedPullbackLift YS.map gU' toYS (c1 ≫ pr2A) (by
          calc toYS ≫ YS.map
              = (toYS ≫ q2) ≫ S.map := by simp only [YS, RelVar.pullPiece, q2, Category.assoc]
            _ = c2 ≫ S.map := by rw [reducedPullbackLift_snd]
            _ = c1 ≫ (pr2A ≫ gU') := (reducedPullback_condition (pr2A ≫ gU') S.map).symm
            _ = (c1 ≫ pr2A) ≫ gU' := (Category.assoc _ _ _).symm)
      refine ⟨{ hom := fwd, inv := bwd, hom_inv_id := ?_, inv_hom_id := ?_ },
        reducedPullbackLift_fst _ _ _ _ _⟩
      · apply reducedPullback_hom_ext
        · rw [Category.id_comp, Category.assoc]
          change fwd ≫ bwd ≫ p1 = p1
          have hb1 : bwd ≫ p1 = toYS := reducedPullbackLift_fst _ _ _ _ _
          rw [hb1]
          apply reducedPullback_hom_ext
          · calc (fwd ≫ toYS) ≫ q1
                = fwd ≫ (toYS ≫ q1) := Category.assoc _ _ _
              _ = fwd ≫ (c1 ≫ pr1A) := by rw [reducedPullbackLift_fst]
              _ = (fwd ≫ c1) ≫ pr1A := (Category.assoc _ _ _).symm
              _ = (φ j).hom ≫ pr1A := by rw [reducedPullbackLift_fst]
              _ = p1 ≫ q1 := reducedPullbackLift_fst _ _ _ _ _
          · calc (fwd ≫ toYS) ≫ q2
                = fwd ≫ (toYS ≫ q2) := Category.assoc _ _ _
              _ = fwd ≫ c2 := by rw [reducedPullbackLift_snd]
              _ = p1 ≫ q2 := reducedPullbackLift_snd _ _ _ _ _
        · calc (fwd ≫ bwd) ≫ p2
              = fwd ≫ (bwd ≫ p2) := Category.assoc _ _ _
            _ = fwd ≫ (c1 ≫ pr2A) := by rw [reducedPullbackLift_snd]
            _ = (fwd ≫ c1) ≫ pr2A := (Category.assoc _ _ _).symm
            _ = (φ j).hom ≫ pr2A := by rw [reducedPullbackLift_fst]
            _ = p2 := reducedPullbackLift_snd _ _ _ _ _
            _ = 𝟙 _ ≫ p2 := (Category.id_comp _).symm
      · apply reducedPullback_hom_ext
        · rw [Category.id_comp, Category.assoc]
          change bwd ≫ fwd ≫ c1 = c1
          have hf1 : fwd ≫ c1 = (φ j).hom := reducedPullbackLift_fst _ _ _ _ _
          rw [hf1]
          apply reducedPullback_hom_ext
          · calc (bwd ≫ (φ j).hom) ≫ pr1A
                = bwd ≫ ((φ j).hom ≫ pr1A) := Category.assoc _ _ _
              _ = bwd ≫ (p1 ≫ q1) := by
                  have hφ1 : (φ j).hom ≫ pr1A = p1 ≫ q1 := reducedPullbackLift_fst _ _ _ _ _
                  rw [hφ1]
              _ = (bwd ≫ p1) ≫ q1 := (Category.assoc _ _ _).symm
              _ = toYS ≫ q1 := by rw [reducedPullbackLift_fst]
              _ = c1 ≫ pr1A := reducedPullbackLift_fst _ _ _ _ _
          · calc (bwd ≫ (φ j).hom) ≫ pr2A
                = bwd ≫ ((φ j).hom ≫ pr2A) := Category.assoc _ _ _
              _ = bwd ≫ p2 := by
                  have hφ2 : (φ j).hom ≫ pr2A = p2 := reducedPullbackLift_snd _ _ _ _ _
                  rw [hφ2]
              _ = c1 ≫ pr2A := reducedPullbackLift_snd _ _ _ _ _
        · calc (bwd ≫ fwd) ≫ c2
              = bwd ≫ (fwd ≫ c2) := Category.assoc _ _ _
            _ = bwd ≫ (p1 ≫ q2) := by rw [reducedPullbackLift_snd]
            _ = (bwd ≫ p1) ≫ q2 := (Category.assoc _ _ _).symm
            _ = toYS ≫ q2 := by rw [reducedPullbackLift_fst]
            _ = c2 := reducedPullbackLift_snd _ _ _ _ _
            _ = 𝟙 _ ≫ c2 := (Category.id_comp _).symm
    have himm (j : D'.partition.index) : IsImmersion (φ j).hom := by
      obtain ⟨eiso, heiso⟩ := hBC j
      have : IsImmersion (D'.pieceAdm e j).1.map :=
        reducedLocallyClosedInclusion_isImmersion (D'.partition.piece j) (D'.partition.locallyClosed j)
      have : IsImmersion (reducedPullbackFst (pr2A ≫ gU') (D'.pieceAdm e j).1.map) := by
        unfold reducedPullbackFst
        infer_instance
      rw [← heiso]
      infer_instance
    apply cls_immersed_partition (Y.pullPiece τ U) B φ
    intro a
    have haD' : σ.hom (U.map (pr2A a)) ∈ D'.carrier := σ.mapsTo _ (U.mem _)
    obtain ⟨j, hj, huniq⟩ := (D'.partition.partition (σ.hom (U.map (pr2A a)))).mp haD'
    have hrange (m : D'.partition.index) :
        a ∈ Set.range (φ m).hom ↔ σ.hom (U.map (pr2A a)) ∈ D'.partition.piece m := by
      obtain ⟨eiso, heiso⟩ := hBC m
      rw [← heiso, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      have hsurj : Function.Surjective eiso.hom := by
        intro c
        refine ⟨eiso.inv c, ?_⟩
        exact congrArg (fun f => f c) eiso.inv_hom_id
      rw [Set.range_eq_univ.mpr hsurj, Set.image_univ, reducedPullbackFst_range]
      change (pr2A ≫ gU') a ∈
        Set.range (reducedLocallyClosedInclusion (D'.partition.piece m) (D'.partition.locallyClosed m)) ↔ _
      rw [reducedLocallyClosedInclusion_range]
      rfl
    exact ⟨j, (hrange j).mpr hj, fun m hm => huniq m ((hrange m).mp hm)⟩

end K0

/-! ### Negation automorphism of `𝔸^1` and the phase involution `*` -/

/-- Negating the phase of a variety over `D`. -/
def RelVar.negPhase (Y : RelVar D) : RelVar D :=
  { Y with phase := -Y.phase }

/-- The `k`-automorphism `T ↦ -T` of `𝔸^1_k`. -/
def lineNegHom (k : Type) [Field k] : Aff k 1 ⟶ Aff k 1 :=
  Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom (MvPolynomial.C : k →+* MvPolynomial (Fin 1) k)
      (fun _ => -MvPolynomial.X 0)))

/-- The negation morphism `T ↦ -T` of `𝔸^1_k` is an involution. -/
theorem lineNegHom_comp_self (k : Type) [Field k] :
    lineNegHom k ≫ lineNegHom k = 𝟙 (Aff k 1) := by
  unfold lineNegHom
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    simp
  · intro i
    fin_cases i
    simp

/-- The negation morphism `T ↦ -T` of `𝔸^1_k` is a morphism over `Spec k`. -/
theorem lineNegHom_over (k : Type) [Field k] :
    lineNegHom k ≫ affStr k 1 = affStr k 1 := by
  unfold lineNegHom affStr
  rw [← Spec.map_comp]
  congr 1
  ext a
  simp [MvPolynomial.algebraMap_eq]

/-- Pulling back the coordinate `T` of `𝔸^1_k` along `lineNegHom` negates it. -/
theorem lineNegHom_lineCoord (k : Type) [Field k] :
    ((lineNegHom k).appTop).hom (lineCoord (k := k)) = -(lineCoord (k := k)) := by
  unfold lineNegHom lineCoord
  let f : MvPolynomial (Fin 1) k →+* MvPolynomial (Fin 1) k :=
    MvPolynomial.eval₂Hom (MvPolynomial.C : k →+* MvPolynomial (Fin 1) k)
      (fun _ => -MvPolynomial.X 0)
  have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
  have h := congrArg (fun m => m.hom (MvPolynomial.X 0)) hnat
  simpa only [f, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    MvPolynomial.eval₂Hom_X', map_neg] using h.symm

namespace RelVar

/-- Negating the phase on `Y × 𝔸^1` is isomorphic (via `z ↦ -z` on `𝔸^1`) to negating the phase
on `Y` first. -/
def timesLineNegPhaseIso (Y : RelVar D) : Iso Y.timesLine.negPhase Y.negPhase.timesLine := by
  let φ : Y.timesLine.Y.X ⟶ Y.timesLine.Y.X :=
    reducedPullbackMap Y.Y.str (affStr k 1) Y.Y.str (affStr k 1)
      (𝟙 Y.Y.X) (lineNegHom k) (Category.id_comp _).symm (lineNegHom_over k).symm
  have hφ1 : φ ≫ reducedPullbackFst Y.Y.str (affStr k 1) =
      reducedPullbackFst Y.Y.str (affStr k 1) := by
    change reducedPullbackMap _ _ _ _ (𝟙 Y.Y.X) (lineNegHom k) _ _ ≫ reducedPullbackFst _ _ = _
    rw [reducedPullbackMap_fst, Category.comp_id]
  have hφ2 : φ ≫ reducedPullbackSnd Y.Y.str (affStr k 1) =
      reducedPullbackSnd Y.Y.str (affStr k 1) ≫ lineNegHom k :=
    reducedPullbackMap_snd _ _ _ _ _ _ _ _
  have hφsq : φ ≫ φ = 𝟙 Y.timesLine.Y.X := by
    apply reducedPullback_hom_ext
    · rw [Category.assoc, hφ1, hφ1, Category.id_comp]
    · rw [Category.assoc, hφ2, ← Category.assoc, hφ2, Category.assoc, lineNegHom_comp_self,
        Category.comp_id, Category.id_comp]
  refine
    { iso :=
        { hom := φ
          inv := φ
          hom_inv_id := hφsq
          inv_hom_id := hφsq }
      over := by
        change φ ≫ (reducedPullbackFst Y.Y.str (affStr k 1) ≫ Y.map) =
          reducedPullbackFst Y.Y.str (affStr k 1) ≫ Y.map
        rw [← Category.assoc, hφ1]
      phase := by
        let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
        let q2 : Y.timesLine.Y.X ⟶ Aff k 1 := reducedPullbackSnd Y.Y.str (affStr k 1)
        change (φ.appTop).hom
          ((q1.appTop).hom (-Y.phase) + (q2.appTop).hom (lineCoord (k := k))) =
          -((q1.appTop).hom Y.phase + (q2.appTop).hom (lineCoord (k := k)))
        rw [map_add, neg_add]
        congr 1
        · rw [appTop_comp_apply']
          have h1 : φ ≫ q1 = q1 := hφ1
          rw [h1, map_neg]
        · rw [appTop_comp_apply']
          have h2 : φ ≫ q2 = q2 ≫ lineNegHom k := hφ2
          rw [h2, ← appTop_comp_apply', lineNegHom_lineCoord, map_neg] }

/-- Negating the phase distributes over the product of varieties over `D`. -/
def prodNegPhaseIso (Y Y' : RelVar D) : Iso (Y.prod Y').negPhase (Y.negPhase.prod Y'.negPhase) where
  iso := CategoryTheory.Iso.refl _
  over := Category.id_comp _
  phase := by
    let X : Scheme.{0} := reducedPullback Y.map Y'.map
    let f1 : X ⟶ Y.Y.X := reducedPullbackFst Y.map Y'.map
    let f2 : X ⟶ Y'.Y.X := reducedPullbackSnd Y.map Y'.map
    change ((Scheme.Hom.appTop (𝟙 X)).hom
        ((f1.appTop).hom (-Y.phase) + (f2.appTop).hom (-Y'.phase))) =
      -((f1.appTop).hom Y.phase + (f2.appTop).hom Y'.phase)
    rw [Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply, map_neg, map_neg, neg_add]

end RelVar

namespace K0

/-- Additive phase-negation map on `K_0^exp(Var_D)`. -/
def starAdd (D : ConsSet k) : K0ExpVar D →+ K0ExpVar D :=
  lift (fun Y => cls Y.1.negPhase.admExp) (by
    intro r hr
    cases hr with
    | iso Y Y' f =>
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      apply cls_iso
      exact
        { iso := f.iso
          over := f.over
          phase := by
            change (f.iso.hom.appTop).hom (-Y'.1.phase) = -Y.1.phase
            rw [map_neg, f.phase] }
    | empty Y h =>
      rw [FreeAbelianGroup.lift_apply_of]
      exact cls_empty _ h
    | scissor X Y Z c =>
      rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
      apply cls_scissor
      exact
        { i :=
            { hom := c.i.hom
              over := c.i.over
              phase := by
                change (c.i.hom.appTop).hom (-X.1.phase) = -Y.1.phase
                rw [map_neg, c.i.phase] }
          j :=
            { hom := c.j.hom
              over := c.j.over
              phase := by
                change (c.j.hom.appTop).hom (-X.1.phase) = -Z.1.phase
                rw [map_neg, c.j.phase] }
          closed := c.closed
          open_ := c.open_
          compl := c.compl }
    | exp he Y =>
      rw [FreeAbelianGroup.lift_apply_of]
      rw [cls_iso _ Y.1.negPhase.timesLine.admExp (RelVar.timesLineNegPhaseIso Y.1)]
      exact cls_timesLine he Y.1.negPhase.admExp)

/-- Evaluation of `starAdd` on the class of an admissible exponential variety. -/
theorem starAdd_cls (D : ConsSet k) (Y : Adm D true) :
    starAdd D (cls Y) = cls Y.1.negPhase.admExp :=
  lift_cls _ _ Y

/-- `starAdd D` fixes the unit `1`. -/
theorem starAdd_one (D : ConsSet k) : starAdd D (1 : K0ExpVar D) = 1 := by
  change starAdd D (∑ i : D.partition.index, cls (D.pieceAdm true i)) =
    ∑ i : D.partition.index, cls (D.pieceAdm true i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [starAdd_cls]
  apply cls_iso
  exact
    { iso := CategoryTheory.Iso.refl _
      over := Category.id_comp _
      phase := by
        have h0 : (D.pieceAdm true i).1.phase = 0 := rfl
        simp [RelVar.negPhase, RelVar.admExp, h0] }

/-- `starAdd D` is multiplicative. -/
theorem starAdd_mul (D : ConsSet k) (x y : K0ExpVar D) :
    starAdd D (x * y) = starAdd D x * starAdd D y := by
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
      rw [cls_mul_cls, starAdd_cls, starAdd_cls, starAdd_cls, cls_mul_cls]
      exact cls_iso _ _ (RelVar.prodNegPhaseIso Y.1 Y'.1)

end K0

end SpecializingHK.PaperIII.Section4
