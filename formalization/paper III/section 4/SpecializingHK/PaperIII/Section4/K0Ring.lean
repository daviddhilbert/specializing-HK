import SpecializingHK.PaperIII.Section4.Scissors
import SpecializingHK.PaperIII.Section4.K0RingAux

/-!
# Paper III, Section 4: the ring structure of `K_0(Var_D)` and `K_0^exp(Var_D)`

The product of `[Y → D, g]` and `[Y' → D, g']` is the class of the reduced fibre product
`Y ×_D Y'` (over the ambient affine space, equivalently over `D`) with the phase
`g ∘ pr₁ + g' ∘ pr₂` (`RelVar.prod`). It respects the defining relations in each variable, so it
is a biadditive map on `K0 D e`; it is associative and commutative by the universal property of
reduced fibre products. The unit `1_D` is the class of `D` itself: the sum of the classes of the
reduced locally closed pieces of a finite partition of `D` (with phase `0`).

`𝕃_D` is the class of `D × 𝔸^1` (with phase `0`); multiplication by `𝕃_D` is `[Y] ↦ [Y × 𝔸^1]`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] {D : ConsSet k} {e : Bool}

attribute [local instance] reducedLocallyClosedScheme_isReduced
  reducedLocallyClosedInclusion_isImmersion

/-! ### Partitions of a constructible set -/

/-- A finite partition of a constructible set `D` into locally closed subsets of its ambient affine
space. -/
structure ConsSet.Partition (D : ConsSet k) where
  /-- the index type -/
  index : Type
  [fintype : Fintype index]
  /-- the pieces -/
  piece : index → Set (Aff k D.dim)
  locallyClosed : ∀ i, IsLocallyClosed (piece i)
  partition : ∀ x, x ∈ D.carrier ↔ ∃! i, x ∈ piece i

attribute [instance] ConsSet.Partition.fintype

/-- Every constructible set admits a finite partition into locally closed pieces contained in it. -/
theorem ConsSet.exists_partition_subset (D : ConsSet k) :
    ∃ P : D.Partition, ∀ i, P.piece i ⊆ D.carrier := by
  obtain ⟨n, S, hloc, hsub, hpart⟩ := exists_locallyClosed_partition D.carrier D.isConstructible
  exact ⟨⟨Fin n, S, hloc, hpart⟩, hsub⟩

/-- Every constructible set has a finite partition into locally closed pieces. -/
theorem ConsSet.Partition.nonempty (D : ConsSet k) : Nonempty D.Partition :=
  let ⟨P, _⟩ := ConsSet.exists_partition_subset D
  ⟨P⟩

/-- A chosen partition. -/
def ConsSet.partition (D : ConsSet k) : D.Partition :=
  Classical.choose (ConsSet.exists_partition_subset D)

/-- Every piece of the chosen partition is contained in `D`. -/
theorem ConsSet.partition_subset (D : ConsSet k) (i : D.partition.index) :
    D.partition.piece i ⊆ D.carrier :=
  Classical.choose_spec (ConsSet.exists_partition_subset D) i

/-- The reduced locally closed subscheme of `𝔸^m_k` on a locally closed subset contained in `D`,
as a variety over `D` (phase `0`). -/
def ConsSet.pieceVar (D : ConsSet k) (S : Set (Aff k D.dim)) (hS : IsLocallyClosed S)
    (hSD : S ⊆ D.carrier) : RelVar D where
  Y :=
    { X := reducedLocallyClosedScheme S hS
      str := reducedLocallyClosedInclusion S hS ≫ affStr k D.dim
      lft := by
        have := aff_locallyOfFiniteType k D.dim
        infer_instance
      compact := reducedLocallyClosed_aff_compact k D.dim S hS
      sep := by
        have := aff_isSeparated k D.dim
        infer_instance
      red := inferInstance }
  map := reducedLocallyClosedInclusion S hS
  over := rfl
  mem := fun y => hSD ((reducedLocallyClosedInclusion_range S hS).subset (Set.mem_range_self y))
  phase := 0

/-- The pieces of the chosen partition, as admissible generators. -/
def ConsSet.pieceAdm (D : ConsSet k) (e : Bool) (i : D.partition.index) : Adm D e :=
  ⟨D.pieceVar (D.partition.piece i) (D.partition.locallyClosed i)
    (fun x hx => (D.partition.partition x).mpr ⟨i, hx, fun j hj => by
      obtain ⟨r, _, huniq⟩ := (D.partition.partition x).mp (D.partition_subset i hx)
      exact (huniq j hj).trans (huniq i hx).symm⟩), Or.inr rfl⟩

/-! ### The product -/

/-- The product of two admissible varieties over `D` is admissible. -/
theorem RelVar.prod_admissible (Y Y' : RelVar D) (hY : e = true ∨ Y.phase = 0)
    (hY' : e = true ∨ Y'.phase = 0) : e = true ∨ (Y.prod Y').phase = 0 := by
  rcases hY with he | hY
  · exact Or.inl he
  · rcases hY' with he | hY'
    · exact Or.inl he
    · refine Or.inr ?_
      dsimp only [RelVar.prod]
      rw [hY, hY', map_zero, map_zero, add_zero]

/-- The product of two admissible generators. -/
def Adm.mul (Y Y' : Adm D e) : Adm D e :=
  ⟨Y.1.prod Y'.1, RelVar.prod_admissible Y.1 Y'.1 Y.2 Y'.2⟩

/-- The underlying relative variety of `Y.mul Y'` is `Y.1.prod Y'.1`. -/
theorem Adm.mul_val (Y Y' : Adm D e) : (Y.mul Y').1 = Y.1.prod Y'.1 := rfl

namespace K0

/-- Classes of admissible generators whose underlying relative varieties are isomorphic via given
equalities are equal in `K0 D e`. -/
theorem cls_eq_of_iso {X Y : Adm D e} {A B : RelVar D} (hX : X.1 = A) (hY : Y.1 = B)
    (f : RelVar.Iso A B) : cls X = cls Y := by
  let A' : Adm D e := ⟨A, hX ▸ X.2⟩
  let B' : Adm D e := ⟨B, hY ▸ Y.2⟩
  have h1 : X = A' := Subtype.ext hX
  have h2 : Y = B' := Subtype.ext hY
  rw [h1, h2]
  exact cls_iso A' B' f

/-- Multiplication of admissible generators is commutative in `K0 D e`. -/
theorem cls_mul_comm (Y Y' : Adm D e) : cls (Y.mul Y') = cls (Y'.mul Y) :=
  cls_eq_of_iso (Adm.mul_val Y Y') (Adm.mul_val Y' Y) (RelVar.prodSymm Y.1 Y'.1)

/-- Multiplication of admissible generators is associative in `K0 D e`. -/
theorem cls_mul_assoc (X Y Z : Adm D e) : cls ((X.mul Y).mul Z) = cls (X.mul (Y.mul Z)) :=
  cls_eq_of_iso (by rw [Adm.mul_val, Adm.mul_val]) (by rw [Adm.mul_val, Adm.mul_val])
    (RelVar.prodAssoc X.1 Y.1 Z.1)

/-- Multiplication by a fixed generator on the right respects the relations. -/
theorem mulRight_rel (Y' : Adm D e) (r : FreeAbelianGroup (Adm D e)) (hr : K0Rel D e r) :
    FreeAbelianGroup.lift (fun Y => cls (Y.mul Y')) r = 0 := by
  cases hr with
  | iso Y₁ Y₂ f =>
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    exact cls_eq_of_iso (Adm.mul_val Y₁ Y') (Adm.mul_val Y₂ Y') (RelVar.prodIsoLeft f Y'.1)
  | empty Y h =>
    simp only [FreeAbelianGroup.lift_apply_of]
    exact cls_empty (Y.mul Y') ⟨fun z => h.false (reducedPullbackFst Y.1.map Y'.1.map z)⟩
  | scissor X Y Z c =>
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
    exact cls_scissor (X.mul Y') (Y.mul Y') (Z.mul Y') (RelVar.prodScissorLeft c Y'.1)
  | exp he Y =>
    simp only [FreeAbelianGroup.lift_apply_of]
    have h1 := cls_eq_of_iso
      (X := Adm.mul ⟨Y.1.timesLine, Or.inl he⟩ Y')
      (Y := (⟨(Y.1.prod Y'.1).timesLine, Or.inl he⟩ : Adm D e))
      (A := Y.1.timesLine.prod Y'.1) (B := (Y.1.prod Y'.1).timesLine)
      (by rw [Adm.mul_val]) rfl (RelVar.timesLineProdIso Y.1 Y'.1)
    have h2 : cls (⟨(Y.1.prod Y'.1).timesLine, Or.inl he⟩ : Adm D e) =
        cls (⟨(Y.mul Y').1.timesLine, Or.inl he⟩ : Adm D e) :=
      congrArg cls (Subtype.ext (by rw [Adm.mul_val]))
    exact h1.trans (h2.trans (cls_timesLine he (Y.mul Y')))

/-- Right multiplication by a generator. -/
def mulRight (Y' : Adm D e) : K0 D e →+ K0 D e :=
  lift (fun Y => cls (Y.mul Y')) (mulRight_rel Y')

/-- Right multiplication respects the relations in the second variable. -/
theorem mulLeft_rel (r : FreeAbelianGroup (Adm D e)) (hr : K0Rel D e r) :
    FreeAbelianGroup.lift (fun Y' => mulRight Y') r = 0 := by
  apply hom_ext
  intro Y
  have hcomp : (AddMonoidHom.eval (cls Y)).comp (FreeAbelianGroup.lift (fun Y' => mulRight Y')) =
      FreeAbelianGroup.lift (fun Y' => cls (Y'.mul Y)) := by
    apply FreeAbelianGroup.lift_ext
    intro Y'
    simp only [AddMonoidHom.comp_apply, FreeAbelianGroup.lift_apply_of]
    change mulRight Y' (cls Y) = cls (Y'.mul Y)
    rw [mulRight, lift_cls, cls_mul_comm]
  change ((AddMonoidHom.eval (cls Y)).comp (FreeAbelianGroup.lift (fun Y' => mulRight Y'))) r = 0
  rw [hcomp]
  exact mulRight_rel Y r hr

/-- The product, a biadditive map. -/
def mulHom : K0 D e →+ K0 D e →+ K0 D e :=
  lift (fun Y' => mulRight Y') mulLeft_rel |>.flip

/-- The unit `1_D`, the class of `D`. -/
def one : K0 D e := ∑ i, cls (D.pieceAdm e i)

instance : Mul (K0 D e) := ⟨fun x y => mulHom x y⟩
instance : One (K0 D e) := ⟨one⟩

theorem cls_mul_cls (Y Y' : Adm D e) : cls Y * cls Y' = cls (Y.mul Y') := by
  change mulHom (cls Y) (cls Y') = cls (Y.mul Y')
  simp [mulHom, mulRight]

theorem mul_comm' (x y : K0 D e) : x * y = y * x := by
  have h : (mulHom (D := D) (e := e)) = mulHom.flip := by
    apply hom_ext
    intro Y
    apply hom_ext
    intro Y'
    change cls Y * cls Y' = cls Y' * cls Y
    rw [cls_mul_cls, cls_mul_cls, cls_mul_comm]
  exact congrArg (fun f => f x y) h

theorem left_distrib' (x y z : K0 D e) : x * (y + z) = x * y + x * z :=
  (mulHom x).map_add y z

theorem right_distrib' (x y z : K0 D e) : (x + y) * z = x * z + y * z := by
  change mulHom (x + y) z = mulHom x z + mulHom y z
  rw [map_add, AddMonoidHom.add_apply]

theorem zero_mul' (x : K0 D e) : 0 * x = 0 := by
  change mulHom 0 x = 0
  rw [map_zero, AddMonoidHom.zero_apply]

theorem mul_zero' (x : K0 D e) : x * 0 = 0 :=
  (mulHom x).map_zero

theorem mul_assoc' (x y z : K0 D e) : x * y * z = x * (y * z) := by
  have neg_mul' (a b : K0 D e) : (-a) * b = -(a * b) := by
    change mulHom (-a) b = -(mulHom a b)
    rw [map_neg, AddMonoidHom.neg_apply]
  have mul_neg' (a b : K0 D e) : a * (-b) = -(a * b) := (mulHom a).map_neg b
  induction x using induction_on with
  | zero => simp only [zero_mul']
  | neg a ha => simp only [neg_mul', ha]
  | add a b ha hb => simp only [right_distrib', ha, hb]
  | cls X =>
    induction y using induction_on with
    | zero => simp only [mul_zero', zero_mul']
    | neg a ha => simp only [mul_neg', neg_mul', ha]
    | add a b ha hb => simp only [left_distrib', right_distrib', ha, hb]
    | cls Y =>
      induction z using induction_on with
      | zero => simp only [mul_zero']
      | neg a ha => simp only [mul_neg', ha]
      | add a b ha hb => simp only [left_distrib', ha, hb]
      | cls Z =>
        rw [cls_mul_cls, cls_mul_cls, cls_mul_cls, cls_mul_cls, cls_mul_assoc]

theorem one_mul' (x : K0 D e) : 1 * x = x := by
  have h : mulHom (1 : K0 D e) = AddMonoidHom.id (K0 D e) := by
    apply hom_ext
    intro Y
    change (∑ i, cls (D.pieceAdm e i)) * cls Y = cls Y
    have hsum : (∑ i, cls (D.pieceAdm e i)) * cls Y =
        ∑ i, cls ((D.pieceAdm e i).mul Y) := by
      change (mulHom.flip (cls Y)) (∑ i, cls (D.pieceAdm e i)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact cls_mul_cls (D.pieceAdm e i) Y
    rw [hsum]
    let f : ∀ i, RelVar.Hom ((D.pieceAdm e i).mul Y).1 Y.1 :=
      fun i => RelVar.prodPieceHom (D.pieceAdm e i).1 Y.1 rfl
    have : ∀ i, IsImmersion (f i).hom := fun i => by
      have : IsImmersion (D.pieceAdm e i).1.map :=
        reducedLocallyClosedInclusion_isImmersion (D.partition.piece i) (D.partition.locallyClosed i)
      exact RelVar.prodPieceHom_isImmersion (D.pieceAdm e i).1 Y.1 rfl
    have hpart : ∀ y : Y.1.Y.X, ∃! i, y ∈ Set.range (f i).hom := by
      intro y
      have hy : ∃! i, Y.1.map y ∈ D.partition.piece i :=
        (D.partition.partition (Y.1.map y)).mp (Y.1.mem y)
      refine hy.imp fun i hi => ?_
      have hrange : ∀ j, y ∈ Set.range (f j).hom ↔ Y.1.map y ∈ D.partition.piece j := by
        intro j
        change y ∈ Set.range (RelVar.prodPieceHom (D.pieceAdm e j).1 Y.1 rfl).hom ↔ _
        rw [RelVar.prodPieceHom_range]
        change Y.1.map y ∈ Set.range (reducedLocallyClosedInclusion
            (D.partition.piece j) (D.partition.locallyClosed j)) ↔ _
        rw [reducedLocallyClosedInclusion_range]
      exact ⟨(hrange i).mpr hi.1, fun j hj => hi.2 j ((hrange j).mp hj)⟩
    exact (cls_immersed_partition Y (fun i => (D.pieceAdm e i).mul Y) f hpart).symm
  exact congrArg (fun φ => φ x) h

/-- `K0 D e` is a commutative ring. -/
instance : CommRing (K0 D e) :=
  { (inferInstance : AddCommGroup (K0 D e)) with
    mul := (· * ·)
    one := 1
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := fun x => by rw [mul_comm', one_mul']
    left_distrib := left_distrib'
    right_distrib := right_distrib'
    zero_mul := zero_mul'
    mul_zero := mul_zero'
    mul_comm := mul_comm' }

end K0

/-! ### The class of the affine line -/

/-- `Y × 𝔸^1` over `D` with the phase `g ∘ pr₁` (multiplication by `𝕃`). -/
def RelVar.timesLine0 (Y : RelVar D) : RelVar D :=
  { Y.timesLine with
    phase := ((reducedPullbackFst Y.Y.str (affStr k 1)).appTop).hom Y.phase }

/-- Isomorphism `(Y × 𝔸^1) ×_D W ≅ (Y ×_D W) × 𝔸^1` over `D`, preserving the pulled-back phase
without the extra affine line coordinate. -/
def RelVar.timesLine0ProdIso (Y W : RelVar D) :
    RelVar.Iso (Y.timesLine0.prod W) (Y.prod W).timesLine0 where
  iso := RelVar.timesLineProdSchemeIso Y W
  over := (RelVar.timesLineProdIso Y W).over
  phase := by
    change ((RelVar.timesLineProdSchemeIso Y W).hom.appTop).hom
        (((RelVar.timesLineFst (Y.prod W)).appTop).hom
            (((RelVar.prodFst Y W).appTop).hom Y.phase +
              ((RelVar.prodSnd Y W).appTop).hom W.phase)) =
      ((RelVar.prodFst Y.timesLine W).appTop).hom
          (((RelVar.timesLineFst Y).appTop).hom Y.phase) +
        ((RelVar.prodSnd Y.timesLine W).appTop).hom W.phase
    simp only [map_add, ← appTop_comp_apply]
    rw [RelVar.timesLineProdSchemeIso_hom_Y, RelVar.timesLineProdSchemeIso_hom_W]

/-- Functoriality of `RelVar.timesLine0` along a morphism of varieties over `D`. -/
def RelVar.timesLine0Map {Y X : RelVar D} (f : RelVar.Hom Y X) :
    RelVar.Hom Y.timesLine0 X.timesLine0 where
  hom := reducedPullbackMap Y.Y.str (affStr k 1) X.Y.str (affStr k 1)
    f.hom (𝟙 (Aff k 1)) (by rw [← X.over, ← Category.assoc, f.over, Y.over])
    (Category.id_comp _).symm
  over := by
    change reducedPullbackMap Y.Y.str (affStr k 1) X.Y.str (affStr k 1)
        f.hom (𝟙 (Aff k 1)) (by rw [← X.over, ← Category.assoc, f.over, Y.over])
        (Category.id_comp _).symm ≫
        (reducedPullbackFst X.Y.str (affStr k 1) ≫ X.map) =
      reducedPullbackFst Y.Y.str (affStr k 1) ≫ Y.map
    rw [← Category.assoc, reducedPullbackMap_fst, Category.assoc, f.over]
  phase := by
    change ((reducedPullbackMap Y.Y.str (affStr k 1) X.Y.str (affStr k 1)
        f.hom (𝟙 (Aff k 1)) (by rw [← X.over, ← Category.assoc, f.over, Y.over])
        (Category.id_comp _).symm).appTop).hom
        (((reducedPullbackFst X.Y.str (affStr k 1)).appTop).hom X.phase) =
      ((reducedPullbackFst Y.Y.str (affStr k 1)).appTop).hom Y.phase
    rw [← appTop_comp_apply, reducedPullbackMap_fst, appTop_comp_apply, f.phase]

/-- `RelVar.timesLine0Map` preserves immersions. -/
theorem RelVar.timesLine0Map_isImmersion {Y X : RelVar D} (f : RelVar.Hom Y X)
    [IsImmersion f.hom] : IsImmersion (RelVar.timesLine0Map f).hom :=
  reducedPullbackMap_immersion Y.Y.str (affStr k 1) X.Y.str (affStr k 1)
    f.hom (𝟙 (Aff k 1)) (by rw [← X.over, ← Category.assoc, f.over, Y.over])
    (Category.id_comp _).symm

/-- The image of `RelVar.timesLine0Map f` is the preimage of `Set.range f.hom` under the first
projection. -/
theorem RelVar.timesLine0Map_range {Y X : RelVar D} (f : RelVar.Hom Y X) :
    Set.range (RelVar.timesLine0Map f).hom =
      reducedPullbackFst X.Y.str (affStr k 1) ⁻¹' Set.range f.hom := by
  change Set.range (reducedPullbackMap Y.Y.str (affStr k 1) X.Y.str (affStr k 1)
      f.hom (𝟙 (Aff k 1)) (by rw [← X.over, ← Category.assoc, f.over, Y.over])
      (Category.id_comp _).symm) = _
  rw [reducedPullbackMap_range]
  have h1 : Set.range (𝟙 (Aff k 1) : Aff k 1 ⟶ Aff k 1) = Set.univ := Set.range_id
  rw [h1, Set.preimage_univ, Set.inter_univ]

/-- `Y × 𝔸^1` with pulled-back phase keeps admissibility. -/
theorem RelVar.timesLine0_admissible (Y : RelVar D) (hY : e = true ∨ Y.phase = 0) :
    e = true ∨ Y.timesLine0.phase = 0 := by
  rcases hY with he | hY
  · exact Or.inl he
  · refine Or.inr ?_
    dsimp only [RelVar.timesLine0]
    rw [hY, map_zero]

/-- `𝕃_D`, the class of `D × 𝔸^1` with phase `0`. -/
def K0.L (D : ConsSet k) (e : Bool) : K0 D e :=
  ∑ i, K0.cls (⟨(D.pieceAdm e i).1.timesLine0,
    RelVar.timesLine0_admissible _ (D.pieceAdm e i).2⟩ : Adm D e)

/-- Multiplication by `𝕃_D` is `[Y] ↦ [Y × 𝔸^1]`. -/
theorem K0.L_mul_cls (Y : Adm D e) :
    K0.L D e * K0.cls Y =
      K0.cls (⟨Y.1.timesLine0, RelVar.timesLine0_admissible Y.1 Y.2⟩ : Adm D e) := by
  let YL : Adm D e := ⟨Y.1.timesLine0, RelVar.timesLine0_admissible Y.1 Y.2⟩
  let P : D.partition.index → Adm D e := fun i =>
    ⟨((D.pieceAdm e i).1.prod Y.1).timesLine0,
      RelVar.timesLine0_admissible _ ((D.pieceAdm e i).mul Y).2⟩
  have hsum : K0.L D e * K0.cls Y = ∑ i, K0.cls (P i) := by
    change (K0.mulHom.flip (K0.cls Y)) (∑ i, K0.cls (⟨(D.pieceAdm e i).1.timesLine0,
      RelVar.timesLine0_admissible _ (D.pieceAdm e i).2⟩ : Adm D e)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change K0.cls (⟨(D.pieceAdm e i).1.timesLine0,
      RelVar.timesLine0_admissible _ (D.pieceAdm e i).2⟩ : Adm D e) * K0.cls Y = K0.cls (P i)
    rw [K0.cls_mul_cls]
    exact K0.cls_eq_of_iso (Adm.mul_val _ Y) rfl (RelVar.timesLine0ProdIso (D.pieceAdm e i).1 Y.1)
  rw [hsum]
  let f : ∀ i, RelVar.Hom (P i).1 YL.1 :=
    fun i => RelVar.timesLine0Map (RelVar.prodPieceHom (D.pieceAdm e i).1 Y.1 rfl)
  have : ∀ i, IsImmersion (f i).hom := fun i => by
    have : IsImmersion (D.pieceAdm e i).1.map :=
      reducedLocallyClosedInclusion_isImmersion (D.partition.piece i) (D.partition.locallyClosed i)
    have : IsImmersion (RelVar.prodPieceHom (D.pieceAdm e i).1 Y.1 rfl).hom :=
      RelVar.prodPieceHom_isImmersion (D.pieceAdm e i).1 Y.1 rfl
    exact RelVar.timesLine0Map_isImmersion _
  have hpart : ∀ z : YL.1.Y.X, ∃! i, z ∈ Set.range (f i).hom := by
    intro z
    let y : Y.1.Y.X := reducedPullbackFst Y.1.Y.str (affStr k 1) z
    have hy : ∃! i, Y.1.map y ∈ D.partition.piece i :=
      (D.partition.partition (Y.1.map y)).mp (Y.1.mem y)
    refine hy.imp fun i hi => ?_
    have hrange : ∀ j, z ∈ Set.range (f j).hom ↔ Y.1.map y ∈ D.partition.piece j := by
      intro j
      change z ∈ Set.range (RelVar.timesLine0Map _).hom ↔ _
      rw [RelVar.timesLine0Map_range, Set.mem_preimage, RelVar.prodPieceHom_range]
      change Y.1.map y ∈ Set.range (reducedLocallyClosedInclusion
          (D.partition.piece j) (D.partition.locallyClosed j)) ↔ _
      rw [reducedLocallyClosedInclusion_range]
    exact ⟨(hrange i).mpr hi.1, fun j hj => hi.2 j ((hrange j).mp hj)⟩
  exact (K0.cls_immersed_partition YL P f hpart).symm

/-- The additive map `K_0(Var_D) → K_0^exp(Var_D)`, `[Y] ↦ [Y, 0]`. -/
def K0.toExpAdd (D : ConsSet k) : K0Var D →+ K0ExpVar D :=
  K0.lift (fun Y => K0.cls (⟨Y.1, Or.inl rfl⟩ : Adm D true)) (by
    intro r hr
    cases hr with
    | iso Y₁ Y₂ f =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact K0.cls_iso ⟨Y₁.1, Or.inl rfl⟩ ⟨Y₂.1, Or.inl rfl⟩ f
    | empty Y h =>
      simp only [FreeAbelianGroup.lift_apply_of]
      exact K0.cls_empty ⟨Y.1, Or.inl rfl⟩ h
    | scissor X Y Z c =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
      exact K0.cls_scissor ⟨X.1, Or.inl rfl⟩ ⟨Y.1, Or.inl rfl⟩ ⟨Z.1, Or.inl rfl⟩ c
    | exp he _ => exact Bool.noConfusion he)

/-- The ring homomorphism `K_0(Var_D) → K_0^exp(Var_D)`, `[Y] ↦ [Y, 0]`. -/
def K0.toExp (D : ConsSet k) : K0Var D →+* K0ExpVar D :=
  { toFun := K0.toExpAdd D
    map_one' := by
      change K0.toExpAdd D (∑ i, K0.cls (D.pieceAdm false i)) = ∑ i, K0.cls (D.pieceAdm true i)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [K0.toExpAdd, K0.lift_cls]
      exact congrArg K0.cls (Subtype.ext rfl)
    map_mul' := by
      intro x y
      induction x using K0.induction_on with
      | zero => simp
      | neg a ha => simp [ha]
      | add a b ha hb => simp [add_mul, ha, hb]
      | cls X =>
        induction y using K0.induction_on with
        | zero => simp
        | neg a ha => simp [ha]
        | add a b ha hb => simp [mul_add, ha, hb]
        | cls Y =>
          rw [K0.cls_mul_cls, K0.toExpAdd, K0.lift_cls, K0.lift_cls, K0.lift_cls, K0.cls_mul_cls]
          exact congrArg K0.cls (Subtype.ext (by rw [Adm.mul_val, Adm.mul_val]))
    map_zero' := (K0.toExpAdd D).map_zero
    map_add' := (K0.toExpAdd D).map_add }

theorem K0.toExp_cls (Y : Adm D false) :
    K0.toExp D (K0.cls Y) = K0.cls (⟨Y.1, Or.inl rfl⟩ : Adm D true) := by
  change K0.toExpAdd D (K0.cls Y) = _
  rw [K0.toExpAdd, K0.lift_cls]

theorem K0.toExp_L (D : ConsSet k) : K0.toExp D (K0.L D false) = K0.L D true := by
  unfold K0.L
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K0.toExp_cls]
  exact congrArg K0.cls (Subtype.ext rfl)

end SpecializingHK.PaperIII.Section4
