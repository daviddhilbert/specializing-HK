import SpecializingHK.PaperIII.Section4.Scissors
import FubiniTheorems.Decomposition.ReducedPullbackMaps

/-!
# Paper III, Section 4: auxiliary lemmas for the ring structure of `K_0(Var_D)`

This file collects geometric and categorical helper lemmas for `K0Ring.lean`:

* Affine spaces `𝔸^m_k` are locally of finite type, separated, and Noetherian, so reduced locally
  closed subschemes of `𝔸^m_k` are quasi-compact.
* Every constructible subset of a topological space admits a finite partition into locally closed
  subsets contained in it.
* Functoriality, preservation of scissor data, commutativity, associativity, and compatibility with
  `× 𝔸^1` for the reduced fibre product `RelVar.prod`.
* Immersions `(P ×_D Y) → Y` induced by base change of an immersion `P → 𝔸^m_k`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] {D : ConsSet k}

attribute [local instance] reducedLocallyClosedScheme_isReduced
  reducedLocallyClosedInclusion_isImmersion reducedPullback_isReduced
  schemeReduction_isReduced schemeReductionMap_isClosedImmersion

/-! ### Global sections and compositions -/

/-- Pullback of a global section along a composition of scheme morphisms. -/
theorem appTop_comp_apply {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (s : Γ(Z, ⊤)) :
    ((f ≫ g).appTop).hom s = (f.appTop).hom ((g.appTop).hom s) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]

/-- Pullback of a global section along the identity morphism. -/
theorem appTop_id_apply {X : Scheme.{0}} (s : Γ(X, ⊤)) :
    ((𝟙 X : X ⟶ X).appTop).hom s = s := by
  rw [Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply]

/-! ### Variety properties of affine spaces and locally closed pieces -/

/-- The structure morphism `𝔸^m_k → Spec k` is locally of finite type. -/
theorem aff_locallyOfFiniteType (k : Type) [Field k] (m : ℕ) :
    LocallyOfFiniteType (affStr k m) := by
  unfold affStr
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- The structure morphism `𝔸^m_k → Spec k` is separated. -/
theorem aff_isSeparated (k : Type) [Field k] (m : ℕ) :
    IsSeparated (affStr k m) := by
  unfold affStr
  infer_instance

/-- The affine space `𝔸^m_k` is a Noetherian topological space. -/
theorem aff_noetherianSpace (k : Type) [Field k] (m : ℕ) :
    TopologicalSpace.NoetherianSpace (Aff k m) := by
  have : LocallyOfFiniteType (affStr k m) := aff_locallyOfFiniteType k m
  have : IsLocallyNoetherian (Aff k m) := LocallyOfFiniteType.isLocallyNoetherian (affStr k m)
  have : IsNoetherian (Aff k m) := ⟨⟩
  infer_instance

/-- Every reduced locally closed subscheme of `𝔸^m_k` is quasi-compact. -/
theorem reducedLocallyClosed_aff_compact (k : Type) [Field k] (m : ℕ)
    (S : Set (Aff k m)) (hS : IsLocallyClosed S) :
    CompactSpace (reducedLocallyClosedScheme S hS) := by
  have := aff_noetherianSpace k m
  have : TopologicalSpace.NoetherianSpace (reducedLocallyClosedScheme S hS) :=
    (reducedLocallyClosedInclusion S hS).isEmbedding.isInducing.noetherianSpace
  infer_instance

/-! ### Finite locally closed partitions of constructible sets -/

/-- Every constructible subset of a topological space is a finite disjoint union of locally closed
subsets contained in it. -/
theorem exists_locallyClosed_partition {X : Type} [TopologicalSpace X]
    (U : Set X) (hU : IsConstructible U) :
    ∃ (n : ℕ) (S : Fin n → Set X),
      (∀ i, IsLocallyClosed (S i)) ∧
      (∀ i, S i ⊆ U) ∧
      (∀ x, x ∈ U ↔ ∃! i, x ∈ S i) := by
  obtain ⟨n, S, hloc, hsub, _, hpart, _⟩ :=
    finite_invariant_constructible_substrata
      (G := PUnit) (J := Empty) (1 : PUnit →* (X ≃ₜ X))
      U hU (fun _ _ => Iff.rfl) Empty.elim (fun j => j.elim)
  exact ⟨n, S, hloc, hsub, hpart⟩

/-! ### Base change of immersions along reduced fibre products -/

/-- The second projection of a reduced fibre product along an immersion is an immersion. -/
theorem reducedPullbackSnd_isImmersion {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsImmersion f] : IsImmersion (reducedPullbackSnd f g) := by
  unfold reducedPullbackSnd
  have : IsImmersion (pullback.snd f g) :=
    MorphismProperty.pullback_snd f g inferInstance
  infer_instance

/-! ### Functoriality and scissor preservation of `RelVar.prod` -/

namespace RelVar

/-- The first projection `(Y ×_D W) → Y`. -/
def prodFst (Y W : RelVar D) : (Y.prod W).Y.X ⟶ Y.Y.X :=
  reducedPullbackFst Y.map W.map

/-- The second projection `(Y ×_D W) → W`. -/
def prodSnd (Y W : RelVar D) : (Y.prod W).Y.X ⟶ W.Y.X :=
  reducedPullbackSnd Y.map W.map

/-- The two projections of `Y ×_D W` agree after mapping to the ambient affine space. -/
theorem prod_condition (Y W : RelVar D) : prodFst Y W ≫ Y.map = prodSnd Y W ≫ W.map :=
  reducedPullback_condition Y.map W.map

/-- The first projection `(Y × 𝔸^1) → Y`. -/
def timesLineFst (Y : RelVar D) : Y.timesLine.Y.X ⟶ Y.Y.X :=
  reducedPullbackFst Y.Y.str (affStr k 1)

/-- The second projection `(Y × 𝔸^1) → 𝔸^1`. -/
def timesLineSnd (Y : RelVar D) : Y.timesLine.Y.X ⟶ Aff k 1 :=
  reducedPullbackSnd Y.Y.str (affStr k 1)

/-- The two projections of `Y × 𝔸^1` agree over `Spec k`. -/
theorem timesLine_condition (Y : RelVar D) :
    timesLineFst Y ≫ Y.Y.str = timesLineSnd Y ≫ affStr k 1 :=
  reducedPullback_condition Y.Y.str (affStr k 1)

/-- Functoriality of `RelVar.prod` in the first variable. -/
def prodHomLeft {Y X : RelVar D} (f : Hom Y X) (W : RelVar D) : Hom (Y.prod W) (X.prod W) where
  hom := reducedPullbackMap Y.map W.map X.map W.map f.hom (𝟙 W.Y.X)
    f.over.symm (Category.id_comp _).symm
  over := by
    change reducedPullbackMap Y.map W.map X.map W.map f.hom (𝟙 W.Y.X)
        f.over.symm (Category.id_comp _).symm ≫
        (reducedPullbackFst X.map W.map ≫ X.map) =
      reducedPullbackFst Y.map W.map ≫ Y.map
    rw [← Category.assoc, reducedPullbackMap_fst, Category.assoc, f.over]
  phase := by
    change ((reducedPullbackMap Y.map W.map X.map W.map f.hom (𝟙 W.Y.X)
        f.over.symm (Category.id_comp _).symm).appTop).hom
        (((reducedPullbackFst X.map W.map).appTop).hom X.phase +
          ((reducedPullbackSnd X.map W.map).appTop).hom W.phase) =
      ((reducedPullbackFst Y.map W.map).appTop).hom Y.phase +
        ((reducedPullbackSnd Y.map W.map).appTop).hom W.phase
    rw [map_add, ← appTop_comp_apply, ← appTop_comp_apply,
      reducedPullbackMap_fst, reducedPullbackMap_snd,
      appTop_comp_apply, f.phase, Category.comp_id]

/-- An isomorphism in the first variable induces an isomorphism of products. -/
def prodIsoLeft {Y₁ Y₂ : RelVar D} (f : Iso Y₁ Y₂) (W : RelVar D) :
    Iso (Y₁.prod W) (Y₂.prod W) := by
  have hinv_over : f.iso.inv ≫ Y₁.map = Y₂.map := by
    rw [← f.over, ← Category.assoc, f.iso.inv_hom_id, Category.id_comp]
  let fwd := reducedPullbackMap Y₁.map W.map Y₂.map W.map f.iso.hom (𝟙 W.Y.X)
    f.over.symm (Category.id_comp _).symm
  let bwd := reducedPullbackMap Y₂.map W.map Y₁.map W.map f.iso.inv (𝟙 W.Y.X)
    hinv_over.symm (Category.id_comp _).symm
  refine
    { iso :=
        { hom := fwd
          inv := bwd
          hom_inv_id := by
            apply reducedPullback_hom_ext
            · rw [Category.assoc, reducedPullbackMap_fst, ← Category.assoc,
                reducedPullbackMap_fst, Category.assoc, f.iso.hom_inv_id,
                Category.comp_id, Category.id_comp]
            · rw [Category.assoc, reducedPullbackMap_snd, ← Category.assoc,
                reducedPullbackMap_snd, Category.comp_id, Category.comp_id, Category.id_comp]
          inv_hom_id := by
            apply reducedPullback_hom_ext
            · rw [Category.assoc, reducedPullbackMap_fst, ← Category.assoc,
                reducedPullbackMap_fst, Category.assoc, f.iso.inv_hom_id,
                Category.comp_id, Category.id_comp]
            · rw [Category.assoc, reducedPullbackMap_snd, ← Category.assoc,
                reducedPullbackMap_snd, Category.comp_id, Category.comp_id, Category.id_comp] }
      over := by
        change fwd ≫ (reducedPullbackFst Y₂.map W.map ≫ Y₂.map) =
          reducedPullbackFst Y₁.map W.map ≫ Y₁.map
        rw [← Category.assoc, reducedPullbackMap_fst, Category.assoc, f.over]
      phase := by
        change (fwd.appTop).hom
            (((reducedPullbackFst Y₂.map W.map).appTop).hom Y₂.phase +
              ((reducedPullbackSnd Y₂.map W.map).appTop).hom W.phase) =
          ((reducedPullbackFst Y₁.map W.map).appTop).hom Y₁.phase +
            ((reducedPullbackSnd Y₁.map W.map).appTop).hom W.phase
        rw [map_add, ← appTop_comp_apply, ← appTop_comp_apply,
          reducedPullbackMap_fst, reducedPullbackMap_snd,
          appTop_comp_apply, f.phase, Category.comp_id] }

/-- The image of `prodHomLeft f W` is the preimage of `Set.range f.hom` under the first
projection. -/
theorem prodHomLeft_range {Y X : RelVar D} (f : Hom Y X) (W : RelVar D) :
    Set.range (prodHomLeft f W).hom =
      reducedPullbackFst X.map W.map ⁻¹' Set.range f.hom := by
  change Set.range (reducedPullbackMap Y.map W.map X.map W.map f.hom (𝟙 W.Y.X)
      f.over.symm (Category.id_comp _).symm) = _
  rw [reducedPullbackMap_range]
  have h1 : Set.range (𝟙 W.Y.X : W.Y.X ⟶ W.Y.X) = Set.univ := Set.range_id
  rw [h1, Set.preimage_univ, Set.inter_univ]

/-- Product with a fixed variety `W` preserves scissor data in the first variable. -/
def prodScissorLeft {X Y Z : RelVar D} (c : Scissor X Y Z) (W : RelVar D) :
    Scissor (X.prod W) (Y.prod W) (Z.prod W) where
  i := prodHomLeft c.i W
  j := prodHomLeft c.j W
  closed := by
    have := c.closed
    have : IsImmersion (prodHomLeft c.i W).hom :=
      reducedPullbackMap_immersion Y.map W.map X.map W.map c.i.hom (𝟙 W.Y.X)
        c.i.over.symm (Category.id_comp _).symm
    apply reduced_immersion_closed_of_range
    rw [prodHomLeft_range]
    exact c.i.hom.isClosedEmbedding.isClosed_range.preimage
      (reducedPullbackFst X.map W.map).continuous
  open_ := by
    have := c.open_
    have : IsImmersion (prodHomLeft c.j W).hom :=
      reducedPullbackMap_immersion Z.map W.map X.map W.map c.j.hom (𝟙 W.Y.X)
        c.j.over.symm (Category.id_comp _).symm
    apply reduced_immersion_open_of_range
    rw [prodHomLeft_range]
    exact c.j.hom.isOpenEmbedding.isOpen_range.preimage
      (reducedPullbackFst X.map W.map).continuous
  compl := by
    rw [prodHomLeft_range, prodHomLeft_range, c.compl, Set.preimage_compl]

/-! ### Commutativity and associativity of `RelVar.prod` -/

/-- Symmetry isomorphism `Y ×_D Y' ≅ Y' ×_D Y`. -/
def prodSymm (Y Y' : RelVar D) : Iso (Y.prod Y') (Y'.prod Y) where
  iso :=
    { hom := reducedPullbackLift Y'.map Y.map
        (reducedPullbackSnd Y.map Y'.map) (reducedPullbackFst Y.map Y'.map)
        (reducedPullback_condition Y.map Y'.map).symm
      inv := reducedPullbackLift Y.map Y'.map
        (reducedPullbackSnd Y'.map Y.map) (reducedPullbackFst Y'.map Y.map)
        (reducedPullback_condition Y'.map Y.map).symm
      hom_inv_id := by
        apply reducedPullback_hom_ext
        · rw [Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_snd, Category.id_comp]
        · rw [Category.assoc, reducedPullbackLift_snd, reducedPullbackLift_fst, Category.id_comp]
      inv_hom_id := by
        apply reducedPullback_hom_ext
        · rw [Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_snd, Category.id_comp]
        · rw [Category.assoc, reducedPullbackLift_snd, reducedPullbackLift_fst, Category.id_comp] }
  over := by
    change reducedPullbackLift Y'.map Y.map _ _ _ ≫
        (reducedPullbackFst Y'.map Y.map ≫ Y'.map) =
      reducedPullbackFst Y.map Y'.map ≫ Y.map
    rw [← Category.assoc, reducedPullbackLift_fst, reducedPullback_condition]
  phase := by
    change ((reducedPullbackLift Y'.map Y.map _ _ _).appTop).hom
        (((reducedPullbackFst Y'.map Y.map).appTop).hom Y'.phase +
          ((reducedPullbackSnd Y'.map Y.map).appTop).hom Y.phase) =
      ((reducedPullbackFst Y.map Y'.map).appTop).hom Y.phase +
        ((reducedPullbackSnd Y.map Y'.map).appTop).hom Y'.phase
    rw [map_add, ← appTop_comp_apply, ← appTop_comp_apply,
      reducedPullbackLift_fst, reducedPullbackLift_snd, add_comm]

/-- Associativity isomorphism `(X ×_D Y) ×_D Z ≅ X ×_D (Y ×_D Z)`. -/
def prodAssoc (X Y Z : RelVar D) : Iso ((X.prod Y).prod Z) (X.prod (Y.prod Z)) := by
  let pX : ((X.prod Y).prod Z).Y.X ⟶ X.Y.X := prodFst (X.prod Y) Z ≫ prodFst X Y
  let pY : ((X.prod Y).prod Z).Y.X ⟶ Y.Y.X := prodFst (X.prod Y) Z ≫ prodSnd X Y
  let pZ : ((X.prod Y).prod Z).Y.X ⟶ Z.Y.X := prodSnd (X.prod Y) Z
  have hpYZ : pY ≫ Y.map = pZ ≫ Z.map := by
    change (reducedPullbackFst (X.prod Y).map Z.map ≫ reducedPullbackSnd X.map Y.map) ≫ Y.map =
      reducedPullbackSnd (X.prod Y).map Z.map ≫ Z.map
    rw [Category.assoc, ← reducedPullback_condition X.map Y.map]
    exact reducedPullback_condition (X.prod Y).map Z.map
  let pYZ : ((X.prod Y).prod Z).Y.X ⟶ (Y.prod Z).Y.X :=
    reducedPullbackLift Y.map Z.map pY pZ hpYZ
  have hfwd : pX ≫ X.map = pYZ ≫ (Y.prod Z).map := by
    change (reducedPullbackFst (X.prod Y).map Z.map ≫ reducedPullbackFst X.map Y.map) ≫ X.map =
      pYZ ≫ (reducedPullbackFst Y.map Z.map ≫ Y.map)
    rw [← Category.assoc, reducedPullbackLift_fst]
    change (reducedPullbackFst (X.prod Y).map Z.map ≫ reducedPullbackFst X.map Y.map) ≫ X.map =
      (reducedPullbackFst (X.prod Y).map Z.map ≫ reducedPullbackSnd X.map Y.map) ≫ Y.map
    rw [Category.assoc, Category.assoc, reducedPullback_condition X.map Y.map]
  let fwd : ((X.prod Y).prod Z).Y.X ⟶ (X.prod (Y.prod Z)).Y.X :=
    reducedPullbackLift X.map (Y.prod Z).map pX pYZ hfwd
  let qX : (X.prod (Y.prod Z)).Y.X ⟶ X.Y.X := prodFst X (Y.prod Z)
  let qY : (X.prod (Y.prod Z)).Y.X ⟶ Y.Y.X := prodSnd X (Y.prod Z) ≫ prodFst Y Z
  let qZ : (X.prod (Y.prod Z)).Y.X ⟶ Z.Y.X := prodSnd X (Y.prod Z) ≫ prodSnd Y Z
  have hqXY : qX ≫ X.map = qY ≫ Y.map := by
    change reducedPullbackFst X.map (Y.prod Z).map ≫ X.map =
      (reducedPullbackSnd X.map (Y.prod Z).map ≫ reducedPullbackFst Y.map Z.map) ≫ Y.map
    rw [Category.assoc]
    exact reducedPullback_condition X.map (Y.prod Z).map
  let qXY : (X.prod (Y.prod Z)).Y.X ⟶ (X.prod Y).Y.X :=
    reducedPullbackLift X.map Y.map qX qY hqXY
  have hbwd : qXY ≫ (X.prod Y).map = qZ ≫ Z.map := by
    change qXY ≫ (reducedPullbackFst X.map Y.map ≫ X.map) =
      (reducedPullbackSnd X.map (Y.prod Z).map ≫ reducedPullbackSnd Y.map Z.map) ≫ Z.map
    rw [← Category.assoc, reducedPullbackLift_fst, Category.assoc,
      ← reducedPullback_condition Y.map Z.map]
    exact reducedPullback_condition X.map (Y.prod Z).map
  let bwd : (X.prod (Y.prod Z)).Y.X ⟶ ((X.prod Y).prod Z).Y.X :=
    reducedPullbackLift (X.prod Y).map Z.map qXY qZ hbwd
  have hfwd_X : fwd ≫ prodFst X (Y.prod Z) = pX := reducedPullbackLift_fst _ _ _ _ _
  have hfwd_YZ : fwd ≫ prodSnd X (Y.prod Z) = pYZ := reducedPullbackLift_snd _ _ _ _ _
  have hpYZ_Y : pYZ ≫ prodFst Y Z = pY := reducedPullbackLift_fst _ _ _ _ _
  have hpYZ_Z : pYZ ≫ prodSnd Y Z = pZ := reducedPullbackLift_snd _ _ _ _ _
  have hbwd_XY : bwd ≫ prodFst (X.prod Y) Z = qXY := reducedPullbackLift_fst _ _ _ _ _
  have hbwd_Z : bwd ≫ prodSnd (X.prod Y) Z = qZ := reducedPullbackLift_snd _ _ _ _ _
  have hqXY_X : qXY ≫ prodFst X Y = qX := reducedPullbackLift_fst _ _ _ _ _
  have hqXY_Y : qXY ≫ prodSnd X Y = qY := reducedPullbackLift_snd _ _ _ _ _
  refine
    { iso :=
        { hom := fwd
          inv := bwd
          hom_inv_id := by
            apply reducedPullback_hom_ext
            · apply reducedPullback_hom_ext
              · change ((fwd ≫ bwd) ≫ prodFst (X.prod Y) Z) ≫ prodFst X Y =
                  (𝟙 _ ≫ prodFst (X.prod Y) Z) ≫ prodFst X Y
                rw [Category.assoc fwd bwd, hbwd_XY, Category.assoc fwd qXY, hqXY_X, hfwd_X,
                  Category.id_comp]
              · change ((fwd ≫ bwd) ≫ prodFst (X.prod Y) Z) ≫ prodSnd X Y =
                  (𝟙 _ ≫ prodFst (X.prod Y) Z) ≫ prodSnd X Y
                rw [Category.assoc fwd bwd, hbwd_XY, Category.assoc fwd qXY, hqXY_Y,
                  ← Category.assoc fwd, hfwd_YZ, hpYZ_Y, Category.id_comp]
            · change (fwd ≫ bwd) ≫ prodSnd (X.prod Y) Z = 𝟙 _ ≫ prodSnd (X.prod Y) Z
              rw [Category.assoc, hbwd_Z, ← Category.assoc, hfwd_YZ, hpYZ_Z, Category.id_comp]
          inv_hom_id := by
            apply reducedPullback_hom_ext
            · change (bwd ≫ fwd) ≫ prodFst X (Y.prod Z) = 𝟙 _ ≫ prodFst X (Y.prod Z)
              rw [Category.assoc, hfwd_X, ← Category.assoc, hbwd_XY, hqXY_X, Category.id_comp]
            · apply reducedPullback_hom_ext
              · change ((bwd ≫ fwd) ≫ prodSnd X (Y.prod Z)) ≫ prodFst Y Z =
                  (𝟙 _ ≫ prodSnd X (Y.prod Z)) ≫ prodFst Y Z
                rw [Category.assoc bwd fwd, hfwd_YZ, Category.assoc bwd pYZ, hpYZ_Y,
                  ← Category.assoc bwd, hbwd_XY, hqXY_Y, Category.id_comp]
              · change ((bwd ≫ fwd) ≫ prodSnd X (Y.prod Z)) ≫ prodSnd Y Z =
                  (𝟙 _ ≫ prodSnd X (Y.prod Z)) ≫ prodSnd Y Z
                rw [Category.assoc bwd fwd, hfwd_YZ, Category.assoc bwd pYZ, hpYZ_Z, hbwd_Z,
                  Category.id_comp] }
      over := by
        change fwd ≫ (prodFst X (Y.prod Z) ≫ X.map) = pX ≫ X.map
        rw [← Category.assoc, hfwd_X]
      phase := by
        change (fwd.appTop).hom
            (((prodFst X (Y.prod Z)).appTop).hom X.phase +
              ((prodSnd X (Y.prod Z)).appTop).hom
                (((prodFst Y Z).appTop).hom Y.phase + ((prodSnd Y Z).appTop).hom Z.phase)) =
          ((prodFst (X.prod Y) Z).appTop).hom
              (((prodFst X Y).appTop).hom X.phase + ((prodSnd X Y).appTop).hom Y.phase) +
            ((prodSnd (X.prod Y) Z).appTop).hom Z.phase
        simp only [map_add, ← appTop_comp_apply]
        rw [hfwd_X, ← Category.assoc fwd, hfwd_YZ, hpYZ_Y,
          ← Category.assoc fwd, hfwd_YZ, hpYZ_Z, add_assoc] }

/-! ### Compatibility of `RelVar.prod` with `× 𝔸^1` -/

/-- The canonical scheme isomorphism `(Y × 𝔸^1) ×_D W ≅ (Y ×_D W) × 𝔸^1`. -/
def timesLineProdSchemeIso (Y W : RelVar D) :
    (Y.timesLine.prod W).Y.X ≅ (Y.prod W).timesLine.Y.X := by
  let pY : (Y.timesLine.prod W).Y.X ⟶ Y.Y.X := prodFst Y.timesLine W ≫ timesLineFst Y
  let pA : (Y.timesLine.prod W).Y.X ⟶ Aff k 1 := prodFst Y.timesLine W ≫ timesLineSnd Y
  let pW : (Y.timesLine.prod W).Y.X ⟶ W.Y.X := prodSnd Y.timesLine W
  have hpYW : pY ≫ Y.map = pW ≫ W.map := by
    change (prodFst Y.timesLine W ≫ timesLineFst Y) ≫ Y.map = prodSnd Y.timesLine W ≫ W.map
    rw [Category.assoc]
    exact prod_condition Y.timesLine W
  let pYW : (Y.timesLine.prod W).Y.X ⟶ (Y.prod W).Y.X :=
    reducedPullbackLift Y.map W.map pY pW hpYW
  have hpYW_Y : pYW ≫ prodFst Y W = pY := reducedPullbackLift_fst _ _ _ _ _
  have hpYW_W : pYW ≫ prodSnd Y W = pW := reducedPullbackLift_snd _ _ _ _ _
  have hfwd : pYW ≫ (Y.prod W).Y.str = pA ≫ affStr k 1 := by
    change pYW ≫ (prodFst Y W ≫ Y.Y.str) = (prodFst Y.timesLine W ≫ timesLineSnd Y) ≫ affStr k 1
    rw [← Category.assoc, hpYW_Y, Category.assoc, Category.assoc, timesLine_condition Y]
  let fwd : (Y.timesLine.prod W).Y.X ⟶ (Y.prod W).timesLine.Y.X :=
    reducedPullbackLift (Y.prod W).Y.str (affStr k 1) pYW pA hfwd
  let qY : (Y.prod W).timesLine.Y.X ⟶ Y.Y.X := timesLineFst (Y.prod W) ≫ prodFst Y W
  let qW : (Y.prod W).timesLine.Y.X ⟶ W.Y.X := timesLineFst (Y.prod W) ≫ prodSnd Y W
  let qA : (Y.prod W).timesLine.Y.X ⟶ Aff k 1 := timesLineSnd (Y.prod W)
  have hqYA : qY ≫ Y.Y.str = qA ≫ affStr k 1 := by
    change (timesLineFst (Y.prod W) ≫ prodFst Y W) ≫ Y.Y.str =
      timesLineSnd (Y.prod W) ≫ affStr k 1
    rw [Category.assoc]
    exact timesLine_condition (Y.prod W)
  let qYA : (Y.prod W).timesLine.Y.X ⟶ Y.timesLine.Y.X :=
    reducedPullbackLift Y.Y.str (affStr k 1) qY qA hqYA
  have hqYA_Y : qYA ≫ timesLineFst Y = qY := reducedPullbackLift_fst _ _ _ _ _
  have hqYA_A : qYA ≫ timesLineSnd Y = qA := reducedPullbackLift_snd _ _ _ _ _
  have hbwd : qYA ≫ Y.timesLine.map = qW ≫ W.map := by
    change qYA ≫ (timesLineFst Y ≫ Y.map) = (timesLineFst (Y.prod W) ≫ prodSnd Y W) ≫ W.map
    rw [← Category.assoc, hqYA_Y, Category.assoc, Category.assoc, prod_condition Y W]
  let bwd : (Y.prod W).timesLine.Y.X ⟶ (Y.timesLine.prod W).Y.X :=
    reducedPullbackLift Y.timesLine.map W.map qYA qW hbwd
  have hfwd_YW : fwd ≫ timesLineFst (Y.prod W) = pYW := reducedPullbackLift_fst _ _ _ _ _
  have hfwd_A : fwd ≫ timesLineSnd (Y.prod W) = pA := reducedPullbackLift_snd _ _ _ _ _
  have hbwd_YA : bwd ≫ prodFst Y.timesLine W = qYA := reducedPullbackLift_fst _ _ _ _ _
  have hbwd_W : bwd ≫ prodSnd Y.timesLine W = qW := reducedPullbackLift_snd _ _ _ _ _
  exact
    { hom := fwd
      inv := bwd
      hom_inv_id := by
        apply reducedPullback_hom_ext
        · apply reducedPullback_hom_ext
          · change ((fwd ≫ bwd) ≫ prodFst Y.timesLine W) ≫ timesLineFst Y =
              (𝟙 _ ≫ prodFst Y.timesLine W) ≫ timesLineFst Y
            rw [Category.assoc fwd bwd, hbwd_YA, Category.assoc fwd qYA, hqYA_Y,
              ← Category.assoc fwd, hfwd_YW, hpYW_Y, Category.id_comp]
          · change ((fwd ≫ bwd) ≫ prodFst Y.timesLine W) ≫ timesLineSnd Y =
              (𝟙 _ ≫ prodFst Y.timesLine W) ≫ timesLineSnd Y
            rw [Category.assoc fwd bwd, hbwd_YA, Category.assoc fwd qYA, hqYA_A, hfwd_A,
              Category.id_comp]
        · change (fwd ≫ bwd) ≫ prodSnd Y.timesLine W = 𝟙 _ ≫ prodSnd Y.timesLine W
          rw [Category.assoc, hbwd_W, ← Category.assoc, hfwd_YW, hpYW_W, Category.id_comp]
      inv_hom_id := by
        apply reducedPullback_hom_ext
        · apply reducedPullback_hom_ext
          · change ((bwd ≫ fwd) ≫ timesLineFst (Y.prod W)) ≫ prodFst Y W =
              (𝟙 _ ≫ timesLineFst (Y.prod W)) ≫ prodFst Y W
            rw [Category.assoc bwd fwd, hfwd_YW, Category.assoc bwd pYW, hpYW_Y,
              ← Category.assoc bwd, hbwd_YA, hqYA_Y, Category.id_comp]
          · change ((bwd ≫ fwd) ≫ timesLineFst (Y.prod W)) ≫ prodSnd Y W =
              (𝟙 _ ≫ timesLineFst (Y.prod W)) ≫ prodSnd Y W
            rw [Category.assoc bwd fwd, hfwd_YW, Category.assoc bwd pYW, hpYW_W, hbwd_W,
              Category.id_comp]
        · change (bwd ≫ fwd) ≫ timesLineSnd (Y.prod W) = 𝟙 _ ≫ timesLineSnd (Y.prod W)
          rw [Category.assoc, hfwd_A, ← Category.assoc, hbwd_YA, hqYA_A, Category.id_comp] }

/-- Projection onto `Y` after `timesLineProdSchemeIso`. -/
theorem timesLineProdSchemeIso_hom_Y (Y W : RelVar D) :
    (timesLineProdSchemeIso Y W).hom ≫ timesLineFst (Y.prod W) ≫ prodFst Y W =
      prodFst Y.timesLine W ≫ timesLineFst Y := by
  rw [← Category.assoc]
  unfold timesLineProdSchemeIso
  dsimp only
  exact (congrArg (· ≫ prodFst Y W) (reducedPullbackLift_fst _ _ _ _ _)).trans
    (reducedPullbackLift_fst _ _ _ _ _)

/-- Projection onto `W` after `timesLineProdSchemeIso`. -/
theorem timesLineProdSchemeIso_hom_W (Y W : RelVar D) :
    (timesLineProdSchemeIso Y W).hom ≫ timesLineFst (Y.prod W) ≫ prodSnd Y W =
      prodSnd Y.timesLine W := by
  rw [← Category.assoc]
  unfold timesLineProdSchemeIso
  dsimp only
  exact (congrArg (· ≫ prodSnd Y W) (reducedPullbackLift_fst _ _ _ _ _)).trans
    (reducedPullbackLift_snd _ _ _ _ _)

/-- Projection onto `𝔸^1` after `timesLineProdSchemeIso`. -/
theorem timesLineProdSchemeIso_hom_line (Y W : RelVar D) :
    (timesLineProdSchemeIso Y W).hom ≫ timesLineSnd (Y.prod W) =
      prodFst Y.timesLine W ≫ timesLineSnd Y := by
  unfold timesLineProdSchemeIso
  dsimp only
  exact reducedPullbackLift_snd _ _ _ _ _

/-- Isomorphism `(Y × 𝔸^1) ×_D W ≅ (Y ×_D W) × 𝔸^1` over `D`, preserving the exponential phase. -/
def timesLineProdIso (Y W : RelVar D) : Iso (Y.timesLine.prod W) (Y.prod W).timesLine where
  iso := timesLineProdSchemeIso Y W
  over := by
    change (timesLineProdSchemeIso Y W).hom ≫
        (timesLineFst (Y.prod W) ≫ (prodFst Y W ≫ Y.map)) =
      prodFst Y.timesLine W ≫ (timesLineFst Y ≫ Y.map)
    rw [← Category.assoc (timesLineFst (Y.prod W)), ← Category.assoc,
      ← Category.assoc (prodFst Y.timesLine W), timesLineProdSchemeIso_hom_Y]
  phase := by
    change ((timesLineProdSchemeIso Y W).hom.appTop).hom
        (((timesLineFst (Y.prod W)).appTop).hom
            (((prodFst Y W).appTop).hom Y.phase + ((prodSnd Y W).appTop).hom W.phase) +
          ((timesLineSnd (Y.prod W)).appTop).hom lineCoord) =
      ((prodFst Y.timesLine W).appTop).hom
          (((timesLineFst Y).appTop).hom Y.phase + ((timesLineSnd Y).appTop).hom lineCoord) +
        ((prodSnd Y.timesLine W).appTop).hom W.phase
    simp only [map_add, ← appTop_comp_apply]
    rw [timesLineProdSchemeIso_hom_Y, timesLineProdSchemeIso_hom_W,
      timesLineProdSchemeIso_hom_line, add_right_comm]

/-! ### Projection from a product with a phase-zero piece -/

/-- When `P` has phase `0`, the second projection `P ×_D Y → Y` is a morphism of varieties over `D`
preserving phases. -/
def prodPieceHom (P Y : RelVar D) (hP : P.phase = 0) : Hom (P.prod Y) Y where
  hom := reducedPullbackSnd P.map Y.map
  over := (reducedPullback_condition P.map Y.map).symm
  phase := by
    change ((reducedPullbackSnd P.map Y.map).appTop).hom Y.phase =
      ((reducedPullbackFst P.map Y.map).appTop).hom P.phase +
        ((reducedPullbackSnd P.map Y.map).appTop).hom Y.phase
    rw [hP, map_zero, zero_add]

/-- The image of `prodPieceHom P Y hP` is the preimage of `Set.range P.map` under `Y.map`. -/
theorem prodPieceHom_range (P Y : RelVar D) (hP : P.phase = 0) :
    Set.range (prodPieceHom P Y hP).hom = Y.map ⁻¹' Set.range P.map :=
  reducedPullbackSnd_range P.map Y.map

/-- If `P.map` is an immersion, then `prodPieceHom P Y hP` is an immersion. -/
theorem prodPieceHom_isImmersion (P Y : RelVar D) (hP : P.phase = 0) [IsImmersion P.map] :
    IsImmersion (prodPieceHom P Y hP).hom :=
  reducedPullbackSnd_isImmersion P.map Y.map

end RelVar

end SpecializingHK.PaperIII.Section4
