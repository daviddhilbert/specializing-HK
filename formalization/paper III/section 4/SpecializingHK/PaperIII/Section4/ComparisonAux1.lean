import SpecializingHK.PaperIII.Section4.Functorial
import SpecializingHK.PaperIII.Section4.RationalGraphs

/-!
# Paper III, Section 4: auxiliary lemmas for comparison (part 1)

* Affine spaces as varieties (`Variety.aff`), global polynomial functions (`polyGlobal`), and
  coordinate renamings (`renameMap`) with their action on `𝕂`-points and global sections.
* Constructibility of locally closed subsets and preimages in affine spaces, and detection of
  inclusions and partitions of constructible sets from `𝕂`-points
  (`constructible_subset_of_tuplePoints`, `constructible_partition_of_tuplePoints`).
* Partition-independence for phased constructible sets with explicit containment
  (`K0.phased_immersed_partition`).
* Convenience closure lemmas for `k`-definable sets (`KDef`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology FirstOrder FirstOrder.Language
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
attribute [local instance] reducedLocallyClosedScheme_isReduced
  reducedLocallyClosedInclusion_isImmersion
  reducedPullback_isReduced
  schemeReductionMap_isClosedImmersion

section AffineAndPolyPhase

variable {k : Type} [Field k] {e : Bool}

/-- The affine space `𝔸^m_k` as a variety over `k`. -/
def Variety.aff (m : ℕ) : Variety k where
  X := Aff k m
  str := affStr k m
  lft := by
    unfold affStr
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  compact := inferInstance
  sep := by
    unfold affStr
    infer_instance
  red := by
    have : _root_.IsReduced (CommRingCat.of (MvPolynomial (Fin m) k)) :=
      inferInstanceAs (_root_.IsReduced (MvPolynomial (Fin m) k))
    infer_instance

/-- The global regular function on `𝔸^m_k` associated with a polynomial `φ ∈ k[X_0, …, X_{m-1}]`. -/
abbrev polyGlobal {m : ℕ} (φ : MvPolynomial (Fin m) k) : Γ(Aff k m, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) k))).inv.hom φ

/-- The global regular function associated with the zero polynomial is zero. -/
theorem polyGlobal_zero {m : ℕ} : polyGlobal (k := k) (0 : MvPolynomial (Fin m) k) = 0 :=
  RingHom.map_zero _

/-- The global regular function map `polyGlobal` preserves addition. -/
theorem polyGlobal_add {m : ℕ} (φ ψ : MvPolynomial (Fin m) k) :
    polyGlobal (φ + ψ) = polyGlobal φ + polyGlobal ψ :=
  RingHom.map_add _ φ ψ

/-- The global regular function map `polyGlobal` preserves subtraction. -/
theorem polyGlobal_sub {m : ℕ} (φ ψ : MvPolynomial (Fin m) k) :
    polyGlobal (φ - ψ) = polyGlobal φ - polyGlobal ψ :=
  RingHom.map_sub _ φ ψ

/-- Pulling back a polynomial phase along a morphism into `𝔸^m_k` preserves admissibility. -/
theorem polyGlobal_pullback_admissible {m : ℕ} {X : Scheme.{0}} (f : X ⟶ Aff k m)
    (φ : MvPolynomial (Fin m) k) (hφ : e = false → φ = 0) :
    e = true ∨ (f.appTop).hom (polyGlobal φ) = 0 := by
  cases he : e
  · right
    rw [hφ he, polyGlobal_zero, map_zero]
  · exact Or.inl rfl

/-- Naturality of `polyGlobal` under `Spec.map`. -/
theorem specMap_appTop_polyGlobal {m : ℕ} {R : Type} [CommRing R]
    (g : MvPolynomial (Fin m) k →+* R) (φ : MvPolynomial (Fin m) k) :
    ((Spec.map (CommRingCat.ofHom g)).appTop).hom (polyGlobal φ) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (g φ) := by
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g)
  have h' := congrArg (fun f => f.hom φ) h
  simpa only [polyGlobal, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] using h'.symm

/-- The affine-space morphism `𝔸^n_k → 𝔸^m_k` induced by renaming coordinates along `σ : Fin m → Fin n`. -/
def renameMap {m n : ℕ} (σ : Fin m → Fin n) : Aff k n ⟶ Aff k m :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k) σ).toRingHom)

/-- Every coordinate-renaming morphism is a morphism over `Spec k`. -/
theorem renameMap_over {m n : ℕ} (σ : Fin m → Fin n) :
    renameMap (k := k) σ ≫ affStr k m = affStr k n := by
  unfold renameMap affStr
  rw [← Spec.map_comp]
  congr 1
  ext x
  simp [MvPolynomial.algebraMap_eq]

/-- Pulling back a polynomial global function along a coordinate-renaming morphism renames the
polynomial. -/
theorem renameMap_appTop_polyGlobal {m n : ℕ} (σ : Fin m → Fin n) (φ : MvPolynomial (Fin m) k) :
    ((renameMap (k := k) σ).appTop).hom (polyGlobal φ) =
      polyGlobal (MvPolynomial.rename σ φ) :=
  specMap_appTop_polyGlobal (MvPolynomial.rename (R := k) σ).toRingHom φ

/-- Action of a general `Spec.map` of a `k`-algebra homomorphism on `tuplePoint`. -/
theorem specMap_algHom_tuplePoint {𝕂 : Type} [Field 𝕂] [Algebra k 𝕂] {m n : ℕ}
    (g : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin n) k) (v : Fin n → 𝕂) :
    (Spec.map (CommRingCat.ofHom g.toRingHom)) (tuplePoint (k := k) v) =
      tuplePoint (k := k) (fun i => MvPolynomial.aeval v (g (MvPolynomial.X i))) := by
  apply PrimeSpectrum.ext
  ext p
  have hcomp : (MvPolynomial.aeval v).comp g =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval v (g (MvPolynomial.X i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  change p ∈ RingHom.ker ((MvPolynomial.aeval v).comp g).toRingHom ↔
    p ∈ RingHom.ker (MvPolynomial.aeval (fun i => MvPolynomial.aeval v (g (MvPolynomial.X i)))).toRingHom
  rw [hcomp]

/-- Action of a coordinate-renaming morphism on `𝕂`-points. -/
theorem renameMap_tuplePoint {𝕂 : Type} [Field 𝕂] [Algebra k 𝕂] {m n : ℕ}
    (σ : Fin m → Fin n) (v : Fin n → 𝕂) :
    renameMap (k := k) σ (tuplePoint (k := k) v) = tuplePoint (k := k) (v ∘ σ) := by
  simpa [renameMap, Function.comp_def] using
    specMap_algHom_tuplePoint (k := k) (MvPolynomial.rename (R := k) σ) v

end AffineAndPolyPhase

section ConstructibleHelpers

variable {k 𝕂 : Type} [Field k] [Field 𝕂] [IsAlgClosed 𝕂] [Algebra k 𝕂]

/-- In a Noetherian topological space, every open set is constructible. -/
theorem isConstructible_of_isOpen_noetherian {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {U : Set X} (hU : IsOpen U) : IsConstructible U :=
  IsRetrocompact.isConstructible hU (fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _)

/-- In a Noetherian topological space, every locally closed set is constructible. -/
theorem isConstructible_of_isLocallyClosed_noetherian {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {S : Set X} (hS : IsLocallyClosed S) :
    IsConstructible S := by
  rcases hS with ⟨U, Z, hU, hZ, rfl⟩
  exact (isConstructible_of_isOpen_noetherian hU).inter
    (isConstructible_of_isOpen_noetherian hZ.isOpen_compl).of_compl

/-- The range of any immersion into `𝔸^m_k` is constructible. -/
theorem isConstructible_range_immersion {m : ℕ} {X : Scheme.{0}} (f : X ⟶ Aff k m)
    [IsImmersion f] : IsConstructible (Set.range f) := by
  have : TopologicalSpace.NoetherianSpace (Aff k m) := (Variety.aff (k := k) m).noetherianSpace
  exact isConstructible_of_isLocallyClosed_noetherian f.isLocallyClosed_range

/-- The preimage of a constructible subset of `𝔸^m_k` under an affine morphism `𝔸^n_k → 𝔸^m_k`
is constructible. -/
theorem isConstructible_preimage_specMap {m n : ℕ}
    (g : MvPolynomial (Fin m) k →+* MvPolynomial (Fin n) k)
    {S : Set (Aff k m)} (hS : IsConstructible S) :
    IsConstructible ((Spec.map (CommRingCat.ofHom g)) ⁻¹' S) := by
  have : TopologicalSpace.NoetherianSpace (Aff k n) := (Variety.aff (k := k) n).noetherianSpace
  exact hS.preimage (Spec.map (CommRingCat.ofHom g)).continuous
    (fun _ _ _ => fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _)

/-- Inclusion of constructible subsets of `𝔸^m_k` is detected on `𝕂`-points. -/
theorem constructible_subset_of_tuplePoints {m : ℕ} {C E : Set (Aff k m)}
    (hC : IsConstructible C) (hE : IsConstructible E)
    (h : ∀ v : Fin m → 𝕂, tuplePoint (k := k) v ∈ C → tuplePoint (k := k) v ∈ E) :
    C ⊆ E := by
  have heq : C ∩ E = C := by
    apply constructible_eq_of_tuplePoints (k := k) (𝕂 := 𝕂) (C ∩ E) C (hC.inter hE) hC
    intro v
    exact ⟨fun hv => hv.1, fun hv => ⟨hv, h v hv⟩⟩
  intro x hx
  exact (heq ▸ hx).2

/-- A finite family of constructible subsets of `𝔸^m_k` partitions a constructible subset `C`
on scheme points as soon as it does so on `𝕂`-points. -/
theorem constructible_partition_of_tuplePoints {m : ℕ} {J : Type} [Fintype J]
    {C : Set (Aff k m)} (hC : IsConstructible C)
    {S : J → Set (Aff k m)} (hS : ∀ j, IsConstructible (S j))
    (hsub : ∀ j (v : Fin m → 𝕂), tuplePoint (k := k) v ∈ S j → tuplePoint (k := k) v ∈ C)
    (hpart : ∀ v : Fin m → 𝕂, tuplePoint (k := k) v ∈ C ↔ ∃! j, tuplePoint (k := k) v ∈ S j) :
    (∀ j, S j ⊆ C) ∧ ∀ x, x ∈ C ↔ ∃! j, x ∈ S j := by
  have hSsub (j : J) : S j ⊆ C :=
    constructible_subset_of_tuplePoints (k := k) (𝕂 := 𝕂) (hS j) hC (hsub j)
  have hunion : (⋃ j, S j) = C := by
    apply constructible_eq_of_tuplePoints (k := k) (𝕂 := 𝕂) (⋃ j, S j) C
      (IsConstructible.iUnion hS) hC
    intro v
    constructor
    · intro hv
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
      exact hsub j v hj
    · intro hv
      obtain ⟨j, hj, _⟩ := (hpart v).mp hv
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
  have hdisj (i j : J) (hne : i ≠ j) : S i ∩ S j = ∅ := by
    apply constructible_eq_of_tuplePoints (k := k) (𝕂 := 𝕂) (S i ∩ S j) ∅
      ((hS i).inter (hS j)) IsConstructible.empty
    intro v
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hvi hvj
    obtain ⟨l, _, huniq⟩ := (hpart v).mp (hsub i v hvi)
    exact hne ((huniq i hvi).trans (huniq j hvj).symm)
  refine ⟨hSsub, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hunion.symm ▸ hx)
    refine ⟨j, hj, fun i hi => ?_⟩
    by_contra hne
    have hmem : x ∈ S i ∩ S j := ⟨hi, hj⟩
    rw [hdisj i j hne] at hmem
    exact hmem
  · rintro ⟨j, hj, _⟩
    exact hSsub j hj

end ConstructibleHelpers

section PhasedPartition

variable {k : Type} [Field k] {e : Bool}

/-- The `i`-th piece of `D.partition`, equipped with the restriction of a polynomial phase `φ`. -/
def phasedPieceAdm (D : ConsSet k) (φ : MvPolynomial (Fin D.dim) k)
    (hφ : e = false → φ = 0) (i : D.partition.index) : Adm D e :=
  ⟨{ D.pieceVar (D.partition.piece i) (D.partition.locallyClosed i)
        (D.partition_piece_subset i) with
      phase := ((reducedLocallyClosedInclusion _ (D.partition.locallyClosed i)).appTop).hom
        (polyGlobal φ) },
    polyGlobal_pullback_admissible
      (reducedLocallyClosedInclusion _ (D.partition.locallyClosed i)) φ hφ⟩

private theorem reducedPullbackFst_immersion_aff {m : ℕ} {X Y : Scheme.{0}}
    (f : X ⟶ Aff k m) (g : Y ⟶ Aff k m) [IsImmersion g] :
    IsImmersion (reducedPullbackFst f g) := by
  unfold reducedPullbackFst
  infer_instance

private theorem reducedPullbackSnd_immersion_aff {m : ℕ} {X Y : Scheme.{0}}
    (f : X ⟶ Aff k m) (g : Y ⟶ Aff k m) [IsImmersion f] :
    IsImmersion (reducedPullbackSnd f g) := by
  unfold reducedPullbackSnd
  infer_instance

/-- **Immersed partitions of a phased constructible set (with explicit containment).**
If immersions `f_j : P_j → 𝔸^m_k` over `k` from varieties have images contained in `D` and
partitioning `D`, then the phased sum over `D.partition` equals `∑_j [P_j, f_j^* φ]`. -/
theorem phased_sum_eq_immersed_partition (D : ConsSet k) (φ : MvPolynomial (Fin D.dim) k)
    (hφ : e = false → φ = 0) {J : Type} [Fintype J] (P : J → Variety k)
    (f : ∀ j, (P j).X ⟶ Aff k D.dim) [∀ j, IsImmersion (f j)]
    (hf : ∀ j, f j ≫ affStr k D.dim = (P j).str)
    (hsub : ∀ j, Set.range (f j) ⊆ D.carrier)
    (hpart : ∀ x, x ∈ D.carrier ↔ ∃! j, x ∈ Set.range (f j)) :
    (∑ i, K0.cls (phasedPieceAdm (e := e) D φ hφ i)) =
      ∑ j, K0.cls (⟨⟨P j, f j, hf j, fun y => hsub j ⟨y, rfl⟩,
        ((f j).appTop).hom (polyGlobal φ)⟩,
        polyGlobal_pullback_admissible (f j) φ hφ⟩ : Adm D e) := by
  let S : D.partition.index → Adm D e := phasedPieceAdm (e := e) D φ hφ
  let Q : J → Adm D e := fun j =>
    ⟨⟨P j, f j, hf j, fun y => hsub j ⟨y, rfl⟩, ((f j).appTop).hom (polyGlobal φ)⟩,
      polyGlobal_pullback_admissible (f j) φ hφ⟩
  let ι : ∀ i, (S i).1.Y.X ⟶ Aff k D.dim := fun i =>
    reducedLocallyClosedInclusion (D.partition.piece i) (D.partition.locallyClosed i)
  have (i : D.partition.index) : IsImmersion (ι i) :=
    reducedLocallyClosedInclusion_isImmersion _ _
  have (i : D.partition.index) (j : J) : IsImmersion (reducedPullbackFst (ι i) (f j)) :=
    reducedPullbackFst_immersion_aff (ι i) (f j)
  have (i : D.partition.index) (j : J) : IsImmersion (reducedPullbackSnd (ι i) (f j)) :=
    reducedPullbackSnd_immersion_aff (ι i) (f j)
  let W : D.partition.index → J → Adm D e := fun i j =>
    ⟨(S i).1.ofImmersion (reducedPullbackFst (ι i) (f j)),
      RelVar.ofImmersion_admissible (S i).1 (S i).2 (reducedPullbackFst (ι i) (f j))⟩
  let leftHom (i : D.partition.index) (j : J) : RelVar.Hom (W i j).1 (S i).1 :=
    (S i).1.ofImmersionHom (reducedPullbackFst (ι i) (f j))
  let rightHom (i : D.partition.index) (j : J) : RelVar.Hom (W i j).1 (Q j).1 :=
    ⟨reducedPullbackSnd (ι i) (f j),
      by
        change reducedPullbackSnd (ι i) (f j) ≫ f j = reducedPullbackFst (ι i) (f j) ≫ ι i
        exact (reducedPullback_condition (ι i) (f j)).symm,
      by
        change ((reducedPullbackSnd (ι i) (f j)).appTop).hom (((f j).appTop).hom (polyGlobal φ)) =
          ((reducedPullbackFst (ι i) (f j)).appTop).hom (((ι i).appTop).hom (polyGlobal φ))
        have h := congrArg
          (fun m : reducedPullback (ι i) (f j) ⟶ Aff k D.dim => (m.appTop).hom (polyGlobal φ))
          (reducedPullback_condition (ι i) (f j))
        simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using h.symm⟩
  have hS (i : D.partition.index) : K0.cls (S i) = ∑ j, K0.cls (W i j) := by
    have (j : J) : IsImmersion (leftHom i j).hom :=
      reducedPullbackFst_immersion_aff (ι i) (f j)
    apply K0.cls_immersed_partition (S i) (W i) (leftHom i)
    intro x
    have hxD : ι i x ∈ D.carrier := (S i).1.mem x
    obtain ⟨j, hj, huniq⟩ := (hpart (ι i x)).mp hxD
    have he (l : J) : x ∈ Set.range (leftHom i l).hom ↔ ι i x ∈ Set.range (f l) := by
      change x ∈ Set.range (reducedPullbackFst (ι i) (f l)) ↔ _
      rw [reducedPullbackFst_range]
      rfl
    exact ⟨j, (he j).mpr hj, fun l hl => huniq l ((he l).mp hl)⟩
  have hQ (j : J) : K0.cls (Q j) = ∑ i, K0.cls (W i j) := by
    have (i : D.partition.index) : IsImmersion (rightHom i j).hom :=
      reducedPullbackSnd_immersion_aff (ι i) (f j)
    apply K0.cls_immersed_partition (Q j) (fun i => W i j) (fun i => rightHom i j)
    intro y
    have hyD : f j y ∈ D.carrier := hsub j ⟨y, rfl⟩
    obtain ⟨i, hi, huniq⟩ := (D.partition.partition (f j y)).mp hyD
    have he (l : D.partition.index) :
        y ∈ Set.range (rightHom l j).hom ↔ f j y ∈ D.partition.piece l := by
      change y ∈ Set.range (reducedPullbackSnd (ι l) (f j)) ↔ _
      rw [reducedPullbackSnd_range, Set.mem_preimage]
      change f j y ∈ Set.range (reducedLocallyClosedInclusion _ _) ↔ _
      rw [reducedLocallyClosedInclusion_range]
    exact ⟨i, (he i).mpr hi, fun l hl => huniq l ((he l).mp hl)⟩
  change (∑ i, K0.cls (S i)) = ∑ j, K0.cls (Q j)
  simp_rw [hS, hQ]
  exact Finset.sum_comm

end PhasedPartition

section KDefHelpers

variable {k 𝕂 : Type} [Field k] [Field 𝕂] [Algebra k 𝕂]

/-- Precomposition along any map of index types preserves `k`-definability. -/
theorem KDef.preimage_comp {α β : Type} {S : Set (α → 𝕂)} (hS : KDef k S) (f : α → β) :
    KDef k ((fun v : β → 𝕂 => v ∘ f) ⁻¹' S) :=
  Set.Definable.preimage_comp f hS

/-- Intersection preserves `k`-definability. -/
theorem KDef.inter {α : Type} {S T : Set (α → 𝕂)} (hS : KDef k S) (hT : KDef k T) :
    KDef k (S ∩ T) :=
  Set.Definable.inter hS hT

/-- Union preserves `k`-definability. -/
theorem KDef.union {α : Type} {S T : Set (α → 𝕂)} (hS : KDef k S) (hT : KDef k T) :
    KDef k (S ∪ T) :=
  Set.Definable.union hS hT

/-- Finite intersections preserve `k`-definability. -/
theorem KDef.iInter_of_finite {α ι : Type} [Finite ι] {S : ι → Set (α → 𝕂)}
    (hS : ∀ i, KDef k (S i)) : KDef k (⋂ i, S i) :=
  Set.definable_iInter_of_finite hS

/-- Finite existential projection preserves `k`-definability. -/
theorem KDef.exists_of_finite {α β : Type} [Finite β] {S : Set (α ⊕ β → 𝕂)} (hS : KDef k S) :
    KDef k {v : α → 𝕂 | ∃ u : β → 𝕂, Sum.elim v u ∈ S} :=
  Set.Definable.exists_of_finite hS

/-- The locus where a single coordinate vanishes is `k`-definable. -/
theorem KDef.coord_eq_zero {α : Type} (i : α) :
    KDef k {v : α → 𝕂 | v i = 0} := by
  simpa using polynomial_zeroSet_kdef (k := k) (𝕂 := 𝕂) (MvPolynomial.X i)

/-- The locus where a single coordinate equals `1` is `k`-definable. -/
theorem KDef.coord_eq_one {α : Type} (i : α) :
    KDef k {v : α → 𝕂 | v i = 1} := by
  have h := polynomial_zeroSet_kdef (k := k) (𝕂 := 𝕂) (MvPolynomial.X i - 1)
  convert h using 1
  ext v
  simp [sub_eq_zero]

/-- The locus where a coordinate equals a polynomial in the remaining coordinates is `k`-definable. -/
theorem KDef.coord_eq_poly {α : Type} (i : α) (p : MvPolynomial α k) :
    KDef k {v : α → 𝕂 | v i = MvPolynomial.aeval v p} := by
  have h := polynomial_zeroSet_kdef (k := k) (𝕂 := 𝕂) (MvPolynomial.X i - p)
  convert h using 1
  ext v
  simp [sub_eq_zero]

end KDefHelpers

end SpecializingHK.PaperIII.Section4
