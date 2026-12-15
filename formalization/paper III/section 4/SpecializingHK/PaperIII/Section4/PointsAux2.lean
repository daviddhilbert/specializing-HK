import SpecializingHK.PaperIII.Section4.PointsAux1

/-!
# Paper III, Section 4: auxiliary constructions for `K0.pts` (part 2)

This file develops affine presentations of varieties over `Spec F` (`AffPres`) and constructs the
additive invariant `admPts` on generators of `K0 (ConsSet.pt F) e`:

* `AffPres Y`: a finite partition of a variety `Y` over `F` into immersed reduced varieties
  embedded into affine spaces `𝔸^{n_i}_F`, with polynomial phases pulling back to the phase of `Y`.
* `AffPres.value`: the sum in `DefRing F N e` of the classes of the `N`-points of the pieces.
* `AffPres.value_eq`: independence of the presentation, via common reduced refinements and
  `consDefObj_iso_of_immersions`.
* `AffPres.nonempty`: existence of an affine presentation for every admissible variety over `Spec F`
  (finite affine open cover, disjointification into locally closed subsets, finite-type embeddings).
* `admPts` and `admPts_rel`: verification of all four defining relations of `K0 (ConsSet.pt F) e`
  (isomorphisms, empty variety, scissors, and `× 𝔸^1` with additive phase).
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
  schemeReductionMap_isClosedImmersion

/-! ### Affine presentations of varieties over `Spec F` -/

section AffPresSection

variable {F : Type} [Field F] {e : Bool}

/-- An **affine presentation** of an admissible variety `Y` over `Spec F`: finitely many varieties
immersed in `Y` over `F` whose images partition `Y`, each immersed into an affine space `𝔸^{n_i}_F`
over `F` with a polynomial phase pulling back to the phase of `Y`. -/
structure AffPres (Y : Adm (ConsSet.pt F) e) where
  /-- the finite index type of pieces -/
  index : Type
  [fintype : Fintype index]
  /-- the immersed varieties -/
  piece : index → Variety F
  /-- the immersions into `Y` -/
  incl : ∀ i, (piece i).X ⟶ Y.1.Y.X
  incl_immersion : ∀ i, IsImmersion (incl i)
  incl_over : ∀ i, incl i ≫ Y.1.Y.str = (piece i).str
  partition : ∀ x : Y.1.Y.X, ∃! i, x ∈ Set.range (incl i)
  /-- ambient affine space dimensions -/
  dim : index → ℕ
  /-- immersions of the pieces into affine spaces -/
  emb : ∀ i, (piece i).X ⟶ Aff F (dim i)
  emb_immersion : ∀ i, IsImmersion (emb i)
  emb_over : ∀ i, emb i ≫ affStr F (dim i) = (piece i).str
  /-- polynomial phases on the ambient affine spaces -/
  phase : ∀ i, MvPolynomial (Fin (dim i)) F
  phase_zero : ∀ i, e = false → phase i = 0
  phase_eq : ∀ i,
    ((emb i).appTop).hom (polyPhase (phase i)) = ((incl i).appTop).hom Y.1.phase

attribute [instance] AffPres.fintype

namespace AffPres

variable {N : Type} [Field N] [Algebra F N]

/-- The `DefObj` of `N`-points of the `i`-th piece of an affine presentation. -/
def pieceObj {Y : Adm (ConsSet.pt F) e} (P : AffPres Y) (i : P.index) : DefObj F N e :=
  haveI := P.emb_immersion i
  consDefObj (Set.range (P.emb i)) (isConstructible_range_aff (P.emb i)) (P.phase i)
    (P.phase_zero i)

/-- The value in `DefRing F N e` of an affine presentation: the sum of the classes of its pieces. -/
def value {Y : Adm (ConsSet.pt F) e} (P : AffPres Y) : DefRing F N e :=
  ∑ i : P.index, DefRing.cls (P.pieceObj (N := N) i)

/-- Two affine presentations of the same variety over `Spec F` have the same value in
`DefRing F N e`. -/
theorem value_eq {Y : Adm (ConsSet.pt F) e} (P Q : AffPres Y) :
    P.value (N := N) = Q.value (N := N) := by
  have : ∀ i : P.index, IsImmersion (P.incl i) := P.incl_immersion
  have : ∀ i : P.index, IsImmersion (P.emb i) := P.emb_immersion
  have : ∀ j : Q.index, IsImmersion (Q.incl j) := Q.incl_immersion
  have : ∀ j : Q.index, IsImmersion (Q.emb j) := Q.emb_immersion
  let R (i : P.index) (j : Q.index) : Scheme.{0} := reducedPullback (P.incl i) (Q.incl j)
  let p1 (i : P.index) (j : Q.index) : R i j ⟶ (P.piece i).X :=
    reducedPullbackFst (P.incl i) (Q.incl j)
  let p2 (i : P.index) (j : Q.index) : R i j ⟶ (Q.piece j).X :=
    reducedPullbackSnd (P.incl i) (Q.incl j)
  have : ∀ i j, IsImmersion (p1 i j) := fun i j => by
    unfold p1 reducedPullbackFst; infer_instance
  have : ∀ i j, IsImmersion (p2 i j) := fun i j => by
    unfold p2 reducedPullbackSnd; infer_instance
  let f (i : P.index) (j : Q.index) : R i j ⟶ Aff F (P.dim i) := p1 i j ≫ P.emb i
  let g (i : P.index) (j : Q.index) : R i j ⟶ Aff F (Q.dim j) := p2 i j ≫ Q.emb j
  have : ∀ i j, IsImmersion (f i j) := fun _ _ => inferInstance
  have : ∀ i j, IsImmersion (g i j) := fun _ _ => inferInstance
  let strR (i : P.index) (j : Q.index) : R i j ⟶ Spec (CommRingCat.of F) :=
    p1 i j ≫ (P.piece i).str
  have hf_over (i : P.index) (j : Q.index) : f i j ≫ affStr F (P.dim i) = strR i j := by
    change (p1 i j ≫ P.emb i) ≫ affStr F (P.dim i) = p1 i j ≫ (P.piece i).str
    rw [Category.assoc, P.emb_over i]
  have hg_over (i : P.index) (j : Q.index) : g i j ≫ affStr F (Q.dim j) = strR i j := by
    change (p2 i j ≫ Q.emb j) ≫ affStr F (Q.dim j) = p1 i j ≫ (P.piece i).str
    rw [Category.assoc, Q.emb_over j, ← Q.incl_over j, ← P.incl_over i,
      ← Category.assoc, ← Category.assoc, reducedPullback_condition]
  have hphase (i : P.index) (j : Q.index) :
      ((f i j).appTop).hom (polyPhase (P.phase i)) =
        ((g i j).appTop).hom (polyPhase (Q.phase j)) := by
    change ((p1 i j ≫ P.emb i).appTop).hom (polyPhase (P.phase i)) =
      ((p2 i j ≫ Q.emb j).appTop).hom (polyPhase (Q.phase j))
    rw [appTop_comp_apply, appTop_comp_apply, P.phase_eq i, Q.phase_eq j,
      ← appTop_comp_apply, ← appTop_comp_apply]
    exact congrArg (fun m : R i j ⟶ Y.1.Y.X => (m.appTop).hom Y.1.phase)
      (reducedPullback_condition (P.incl i) (Q.incl j))
  have hpair (i : P.index) (j : Q.index) :
      DefRing.cls (consDefObj (N := N) (Set.range (f i j)) (isConstructible_range_aff (f i j))
        (P.phase i) (P.phase_zero i)) =
      DefRing.cls (consDefObj (N := N) (Set.range (g i j)) (isConstructible_range_aff (g i j))
        (Q.phase j) (Q.phase_zero j)) :=
    DefRing.cls_iso (consDefObj_iso_of_immersions (f i j) (hf_over i j) (g i j) (hg_over i j)
      (P.phase i) (P.phase_zero i) (Q.phase j) (Q.phase_zero j) (hphase i j))
  have hP (i : P.index) :
      DefRing.cls (P.pieceObj (N := N) i) =
        ∑ j : Q.index, DefRing.cls (consDefObj (N := N) (Set.range (f i j))
          (isConstructible_range_aff (f i j)) (P.phase i) (P.phase_zero i)) := by
    let S (j : Q.index) : Set (Fin (P.dim i) → N) :=
      {v | tuplePoint (k := F) v ∈ Set.range (f i j)}
    have hS (j : Q.index) : FDef F N (S j) :=
      constructible_kdef (k := F) (𝕂 := N) (Set.range (f i j)) (isConstructible_range_aff (f i j))
    have hsub (j : Q.index) : S j ⊆ (P.pieceObj (N := N) i).carrier := by
      rintro v ⟨r, hr⟩
      exact ⟨p1 i j r, hr⟩
    have hpart : ∀ v, v ∈ (P.pieceObj (N := N) i).carrier ↔ ∃! j : Q.index, v ∈ S j := by
      intro v
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨j, hj, huniq⟩ := Q.partition (P.incl i x)
        have hmem (l : Q.index) : v ∈ S l ↔ P.incl i x ∈ Set.range (Q.incl l) := by
          change tuplePoint (k := F) v ∈ Set.range (p1 i l ≫ P.emb i) ↔ _
          rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, ← hx]
          constructor
          · rintro ⟨x', hx', heq⟩
            have hxx' : x' = x := (P.emb i).isEmbedding.injective heq
            subst hxx'
            exact (reducedPullbackFst_range (P.incl i) (Q.incl l)).subset hx'
          · intro hxl
            exact ⟨x, (reducedPullbackFst_range (P.incl i) (Q.incl l)).superset hxl, rfl⟩
        exact ⟨j, (hmem j).mpr hj, fun l hl => huniq l ((hmem l).mp hl)⟩
      · rintro ⟨j, hj, _⟩
        exact hsub j hj
    rw [defRing_cls_partition (P.pieceObj (N := N) i) S hS hsub hpart]
    apply Finset.sum_congr rfl
    intro j _
    apply DefRing.cls_iso
    exact defObj_isoOfEq rfl (fun _ => Iff.rfl) (fun _ _ => rfl)
  have hQ (j : Q.index) :
      DefRing.cls (Q.pieceObj (N := N) j) =
        ∑ i : P.index, DefRing.cls (consDefObj (N := N) (Set.range (g i j))
          (isConstructible_range_aff (g i j)) (Q.phase j) (Q.phase_zero j)) := by
    let S (i : P.index) : Set (Fin (Q.dim j) → N) :=
      {v | tuplePoint (k := F) v ∈ Set.range (g i j)}
    have hS (i : P.index) : FDef F N (S i) :=
      constructible_kdef (k := F) (𝕂 := N) (Set.range (g i j)) (isConstructible_range_aff (g i j))
    have hsub (i : P.index) : S i ⊆ (Q.pieceObj (N := N) j).carrier := by
      rintro v ⟨r, hr⟩
      exact ⟨p2 i j r, hr⟩
    have hpart : ∀ v, v ∈ (Q.pieceObj (N := N) j).carrier ↔ ∃! i : P.index, v ∈ S i := by
      intro v
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨i, hi, huniq⟩ := P.partition (Q.incl j x)
        have hmem (l : P.index) : v ∈ S l ↔ Q.incl j x ∈ Set.range (P.incl l) := by
          change tuplePoint (k := F) v ∈ Set.range (p2 l j ≫ Q.emb j) ↔ _
          rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, ← hx]
          constructor
          · rintro ⟨x', hx', heq⟩
            have hxx' : x' = x := (Q.emb j).isEmbedding.injective heq
            subst hxx'
            exact (reducedPullbackSnd_range (P.incl l) (Q.incl j)).subset hx'
          · intro hxl
            exact ⟨x, (reducedPullbackSnd_range (P.incl l) (Q.incl j)).superset hxl, rfl⟩
        exact ⟨i, (hmem i).mpr hi, fun l hl => huniq l ((hmem l).mp hl)⟩
      · rintro ⟨i, hi, _⟩
        exact hsub i hi
    rw [defRing_cls_partition (Q.pieceObj (N := N) j) S hS hsub hpart]
    apply Finset.sum_congr rfl
    intro i _
    apply DefRing.cls_iso
    exact defObj_isoOfEq rfl (fun _ => Iff.rfl) (fun _ _ => rfl)
  change (∑ i : P.index, DefRing.cls (P.pieceObj (N := N) i)) =
    ∑ j : Q.index, DefRing.cls (Q.pieceObj (N := N) j)
  simp_rw [hP, hQ, hpair]
  exact Finset.sum_comm

/-- Every admissible variety over `Spec F` admits an affine presentation. -/
theorem nonempty (Y : Adm (ConsSet.pt F) e) : Nonempty (AffPres Y) := by
  classical
  let 𝒰 := Y.1.Y.X.affineOpenCover
  have hsubcov :=
    @CompactSpace.elim_nhds_subcover _ _ Y.1.Y.compact
      (fun x : Y.1.Y.X => Set.range (𝒰.f (𝒰.idx x)))
      (fun x => (IsOpenImmersion.isOpen_range (𝒰.f (𝒰.idx x))).mem_nhds (𝒰.covers x))
  let t : Finset Y.1.Y.X := hsubcov.choose
  have ht : ∀ x : Y.1.Y.X, ∃ y : ↥t, x ∈ Set.range (𝒰.f (𝒰.idx y.1)) := by
    intro x
    have hx : x ∈ (⊤ : Set Y.1.Y.X) := trivial
    rw [← hsubcov.choose_spec, Set.mem_iUnion] at hx
    rcases hx with ⟨y, hy⟩
    rw [Set.mem_iUnion] at hy
    rcases hy with ⟨hyt, hxy⟩
    exact ⟨⟨y, hyt⟩, hxy⟩
  let k : ℕ := Fintype.card ↥t
  let enum : Fin k ≃ ↥t := (Fintype.equivFin ↥t).symm
  let R : Fin k → CommRingCat.{0} := fun i => 𝒰.X (𝒰.idx (enum i).1)
  let u : ∀ i : Fin k, Spec (R i) ⟶ Y.1.Y.X := fun i => 𝒰.f (𝒰.idx (enum i).1)
  have : ∀ i : Fin k, IsOpenImmersion (u i) := fun i => 𝒰.map_prop (𝒰.idx (enum i).1)
  let W : Fin k → Set Y.1.Y.X := fun i => Set.range (u i)
  have hW_open (i : Fin k) : IsOpen (W i) := IsOpenImmersion.isOpen_range (u i)
  have hW_cov (x : Y.1.Y.X) : ∃ i : Fin k, x ∈ W i := by
    obtain ⟨y, hy⟩ := ht x
    have he : enum (enum.symm y) = y := enum.apply_symm_apply y
    refine ⟨enum.symm y, ?_⟩
    change x ∈ Set.range (𝒰.f (𝒰.idx (enum (enum.symm y)).1))
    rw [he]
    exact hy
  let V : Fin k → Set Y.1.Y.X := fun i => W i \ ⋃ (j : Fin k) (_ : j < i), W j
  have hV_lc (i : Fin k) : IsLocallyClosed (V i) := by
    have hprev : IsOpen (⋃ (j : Fin k) (_ : j < i), W j) :=
      isOpen_iUnion fun j => isOpen_iUnion fun _ => hW_open j
    exact (hW_open i).isLocallyClosed.inter hprev.isClosed_compl.isLocallyClosed
  have hV_sub (i : Fin k) : V i ⊆ W i := Set.sdiff_subset
  have hV_part (x : Y.1.Y.X) : ∃! i : Fin k, x ∈ V i := by
    let s : Finset (Fin k) := Finset.univ.filter (fun i => x ∈ W i)
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := hW_cov x
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ : Fin k := s.min' hs
    have hi₀_mem : x ∈ W i₀ := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
    have hi₀_V : x ∈ V i₀ := by
      refine ⟨hi₀_mem, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro j hj hxj
      have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
      exact (not_le_of_gt hj) (Finset.min'_le s j hjs)
    refine ⟨i₀, hi₀_V, ?_⟩
    intro i hi
    have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.1⟩
    have hle : i₀ ≤ i := Finset.min'_le s i his
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact False.elim (hi.2 (Set.mem_iUnion.mpr ⟨i₀, Set.mem_iUnion.mpr ⟨hlt, hi₀_mem⟩⟩))
  -- For each `i`, choose a finite-type presentation of `R i` over `F` and a polynomial lifting the phase.
  have hgen (i : Fin k) :
      ∃ (n : ℕ) (embSpec : Spec (R i) ⟶ Aff F n) (φ : MvPolynomial (Fin n) F),
        IsClosedImmersion embSpec ∧
        embSpec ≫ affStr F n = u i ≫ Y.1.Y.str ∧
        (e = false → φ = 0) ∧
        ((embSpec.appTop).hom (polyPhase φ) = ((u i).appTop).hom Y.1.phase) := by
    let α : CommRingCat.of F ⟶ R i := Spec.preimage (u i ≫ Y.1.Y.str)
    have hα : Spec.map α = u i ≫ Y.1.Y.str := Spec.map_preimage _
    have hft_morph : LocallyOfFiniteType (Spec.map α) := by
      rw [hα]
      infer_instance
    have hft_hom : α.hom.FiniteType :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft_morph
    let : Algebra F (R i) := α.hom.toAlgebra
    have : Algebra.FiniteType F (R i) := RingHom.finiteType_algebraMap.mp hft_hom
    obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
      (inferInstance : Algebra.FiniteType F (R i))
    let πHom : CommRingCat.of (MvPolynomial (Fin n) F) ⟶ R i := CommRingCat.ofHom π.toRingHom
    let embSpec : Spec (R i) ⟶ Aff F n := Spec.map πHom
    have hclosed : IsClosedImmersion embSpec :=
      IsClosedImmersion.spec_of_surjective πHom hπ
    have hover : embSpec ≫ affStr F n = u i ≫ Y.1.Y.str := by
      rw [← hα]
      unfold embSpec affStr
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      ext c
      exact π.commutes c
    let r : R i := (Scheme.ΓSpecIso (R i)).hom.hom (((u i).appTop).hom Y.1.phase)
    have hφ_ex : ∃ φ : MvPolynomial (Fin n) F, (e = false → φ = 0) ∧ π φ = r := by
      cases he : e
      · refine ⟨0, fun _ => rfl, ?_⟩
        have hY0 : Y.1.phase = 0 := Y.2.resolve_left (by simp [he])
        simp [r, hY0]
      · obtain ⟨φ, hφ⟩ := hπ r
        exact ⟨φ, fun h => Bool.noConfusion h, hφ⟩
    obtain ⟨φ, hφ0, hπφ⟩ := hφ_ex
    have hph : (embSpec.appTop).hom (polyPhase φ) = ((u i).appTop).hom Y.1.phase := by
      unfold embSpec polyPhase
      have hnat := congrArg (fun g => g.hom φ) (Scheme.ΓSpecIso_inv_naturality πHom)
      have hnat' : ((Spec.map πHom).appTop).hom
            ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv.hom φ) =
          (Scheme.ΓSpecIso (R i)).inv.hom (π φ) := by
        simpa only [CommRingCat.hom_comp, RingHom.comp_apply, πHom, CommRingCat.hom_ofHom,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hnat.symm
      rw [hnat', hπφ]
      exact congrArg (fun g : Γ(Spec (R i), ⊤) ⟶ Γ(Spec (R i), ⊤) =>
          g.hom (((u i).appTop).hom Y.1.phase))
        (Scheme.ΓSpecIso (R i)).hom_inv_id
    exact ⟨n, embSpec, φ, hclosed, hover, hφ0, hph⟩
  choose n embSpec φ hclosed hover hφ0 hph using hgen
  let piece : Fin k → Variety F := fun i =>
    Y.1.Y.ofImmersion (reducedLocallyClosedInclusion (V i) (hV_lc i))
  let incl : ∀ i : Fin k, (piece i).X ⟶ Y.1.Y.X := fun i =>
    reducedLocallyClosedInclusion (V i) (hV_lc i)
  let lift : ∀ i : Fin k, (piece i).X ⟶ Spec (R i) := fun i =>
    IsOpenImmersion.lift (u i) (incl i) (by
      change Set.range (reducedLocallyClosedInclusion (V i) (hV_lc i)) ⊆ W i
      rw [reducedLocallyClosedInclusion_range]
      exact hV_sub i)
  have hlift_fac (i : Fin k) : lift i ≫ u i = incl i := IsOpenImmersion.lift_fac _ _ _
  have hlift_imm (i : Fin k) : IsImmersion (lift i) := by
    have : IsImmersion (lift i ≫ u i) := by
      rw [hlift_fac i]
      exact reducedLocallyClosedInclusion_isImmersion (V i) (hV_lc i)
    exact IsImmersion.of_comp (lift i) (u i)
  refine ⟨{
    index := Fin k
    fintype := inferInstance
    piece := piece
    incl := incl
    incl_immersion := fun i => reducedLocallyClosedInclusion_isImmersion (V i) (hV_lc i)
    incl_over := fun _ => rfl
    partition := fun x =>
      (hV_part x).imp fun i hi =>
        ⟨(reducedLocallyClosedInclusion_range (V i) (hV_lc i)).superset hi.1,
         fun j hj => hi.2 j ((reducedLocallyClosedInclusion_range (V j) (hV_lc j)).subset hj)⟩
    dim := n
    emb := fun i => lift i ≫ embSpec i
    emb_immersion := fun i => by
      have := hlift_imm i
      have := hclosed i
      infer_instance
    emb_over := fun i => by
      rw [Category.assoc, hover i, ← Category.assoc, hlift_fac i]
      rfl
    phase := φ
    phase_zero := hφ0
    phase_eq := fun i => by
      rw [appTop_comp_apply, hph i, ← appTop_comp_apply, hlift_fac i] }⟩

end AffPres

end AffPresSection

/-! ### The points invariant on generators and verification of `K0` relations -/

section AdmPts

variable {F N : Type} [Field F] [Field N] [Algebra F N] {e : Bool}

/-- The class in `DefRing F N e` of the `N`-points of an admissible variety over `Spec F`, computed
using a chosen affine presentation. -/
def admPts (Y : Adm (ConsSet.pt F) e) : DefRing F N e :=
  (Classical.choice (AffPres.nonempty Y)).value (N := N)

/-- `admPts Y` equals the value of any affine presentation of `Y`. -/
theorem admPts_eq_value (Y : Adm (ConsSet.pt F) e) (P : AffPres Y) :
    admPts (N := N) Y = P.value (N := N) :=
  AffPres.value_eq _ P

/-- `admPts` on a variety equipped with a single immersion into `𝔸^n_F` and a polynomial phase. -/
theorem admPts_of_affImmersion (Y : Adm (ConsSet.pt F) e) {n : ℕ}
    (emb : Y.1.Y.X ⟶ Aff F n) [IsImmersion emb] (hemb : emb ≫ affStr F n = Y.1.Y.str)
    (φ : MvPolynomial (Fin n) F) (hφ : e = false → φ = 0)
    (hphase : (emb.appTop).hom (polyPhase φ) = Y.1.phase) :
    admPts (N := N) Y =
      DefRing.cls (consDefObj (N := N) (Set.range emb) (isConstructible_range_aff emb) φ hφ) := by
  let P : AffPres Y :=
    { index := PUnit
      fintype := inferInstance
      piece := fun _ => Y.1.Y
      incl := fun _ => 𝟙 Y.1.Y.X
      incl_immersion := fun _ => inferInstance
      incl_over := fun _ => Category.id_comp _
      partition := fun x => ⟨PUnit.unit, ⟨x, rfl⟩, fun _ _ => Subsingleton.elim _ _⟩
      dim := fun _ => n
      emb := fun _ => emb
      emb_immersion := fun _ => inferInstance
      emb_over := fun _ => hemb
      phase := fun _ => φ
      phase_zero := fun _ => hφ
      phase_eq := fun _ => by simpa only [appTop_id_apply] using hphase }
  rw [admPts_eq_value Y P]
  simp [AffPres.value, AffPres.pieceObj, P]

/-- `admPts` respects isomorphisms of varieties over `Spec F` preserving phases. -/
theorem admPts_iso {Y Y' : Adm (ConsSet.pt F) e} (f : RelVar.Iso Y.1 Y'.1) :
    admPts (N := N) Y = admPts (N := N) Y' := by
  let P := Classical.choice (AffPres.nonempty Y)
  have hf_str : f.iso.hom ≫ Y'.1.Y.str = Y.1.Y.str := by
    rw [← Y'.1.over, ← Category.assoc, f.over, Y.1.over]
  let P' : AffPres Y' :=
    { index := P.index
      fintype := P.fintype
      piece := P.piece
      incl := fun i => P.incl i ≫ f.iso.hom
      incl_immersion := fun i => by
        have := P.incl_immersion i
        infer_instance
      incl_over := fun i => by rw [Category.assoc, hf_str, P.incl_over i]
      partition := fun x' => by
        have hmem (i : P.index) :
            x' ∈ Set.range (P.incl i ≫ f.iso.hom) ↔ f.iso.inv x' ∈ Set.range (P.incl i) := by
          rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hinv : f.iso.inv (f.iso.hom x) = x := congrArg (fun m => m x) f.iso.hom_inv_id
            rwa [hinv]
          · intro hx
            exact ⟨f.iso.inv x', hx, congrArg (fun m => m x') f.iso.inv_hom_id⟩
        simpa only [hmem] using P.partition (f.iso.inv x')
      dim := P.dim
      emb := P.emb
      emb_immersion := P.emb_immersion
      emb_over := P.emb_over
      phase := P.phase
      phase_zero := P.phase_zero
      phase_eq := fun i => by
        rw [appTop_comp_apply, f.phase, P.phase_eq i] }
  rw [admPts_eq_value Y P, admPts_eq_value Y' P']
  rfl

/-- `admPts` vanishes on empty varieties. -/
theorem admPts_empty (Y : Adm (ConsSet.pt F) e) (h : IsEmpty Y.1.Y.X) :
    admPts (N := N) Y = 0 := by
  let P : AffPres Y :=
    { index := Fin 0
      fintype := inferInstance
      piece := Fin.elim0
      incl := fun i => Fin.elim0 i
      incl_immersion := fun i => Fin.elim0 i
      incl_over := fun i => Fin.elim0 i
      partition := fun x => h.elim x
      dim := Fin.elim0
      emb := fun i => Fin.elim0 i
      emb_immersion := fun i => Fin.elim0 i
      emb_over := fun i => Fin.elim0 i
      phase := fun i => Fin.elim0 i
      phase_zero := fun i => Fin.elim0 i
      phase_eq := fun i => Fin.elim0 i }
  rw [admPts_eq_value Y P]
  simp [AffPres.value, P]

/-- `admPts` satisfies the cut-and-paste relation. -/
theorem admPts_scissor {X Y Z : Adm (ConsSet.pt F) e} (c : RelVar.Scissor X.1 Y.1 Z.1) :
    admPts (N := N) X = admPts (N := N) Y + admPts (N := N) Z := by
  let PY := Classical.choice (AffPres.nonempty Y)
  let PZ := Classical.choice (AffPres.nonempty Z)
  have : IsClosedImmersion c.i.hom := c.closed
  have : IsOpenImmersion c.j.hom := c.open_
  have hi_str : c.i.hom ≫ X.1.Y.str = Y.1.Y.str := by
    rw [← X.1.over, ← Category.assoc, c.i.over, Y.1.over]
  have hj_str : c.j.hom ≫ X.1.Y.str = Z.1.Y.str := by
    rw [← X.1.over, ← Category.assoc, c.j.over, Z.1.over]
  let PX : AffPres X :=
    { index := PY.index ⊕ PZ.index
      fintype := inferInstance
      piece := Sum.elim PY.piece PZ.piece
      incl := fun k => Sum.casesOn k (fun i => PY.incl i ≫ c.i.hom) (fun j => PZ.incl j ≫ c.j.hom)
      incl_immersion := fun k => by
        cases k with
        | inl i => have := PY.incl_immersion i; infer_instance
        | inr j => have := PZ.incl_immersion j; infer_instance
      incl_over := fun k => by
        cases k with
        | inl i => change (PY.incl i ≫ c.i.hom) ≫ X.1.Y.str = (PY.piece i).str
                   rw [Category.assoc, hi_str, PY.incl_over i]
        | inr j => change (PZ.incl j ≫ c.j.hom) ≫ X.1.Y.str = (PZ.piece j).str
                   rw [Category.assoc, hj_str, PZ.incl_over j]
      partition := fun x => by
        by_cases hx : x ∈ Set.range c.i.hom
        · obtain ⟨y, rfl⟩ := hx
          obtain ⟨i, hi, huniq⟩ := PY.partition y
          refine ⟨Sum.inl i, ?_, ?_⟩
          · obtain ⟨p, rfl⟩ := hi
            exact ⟨p, rfl⟩
          · intro k hk
            cases k with
            | inl i' =>
              obtain ⟨p, hp⟩ := hk
              have hp' : PY.incl i' p = y := c.i.hom.isClosedEmbedding.injective hp
              exact congrArg Sum.inl (huniq i' ⟨p, hp'⟩)
            | inr j' =>
              obtain ⟨p, hp⟩ := hk
              have hjmem : c.i.hom y ∈ Set.range c.j.hom := ⟨PZ.incl j' p, hp⟩
              rw [c.compl] at hjmem
              exact False.elim (hjmem ⟨y, rfl⟩)
        · have hxj : x ∈ Set.range c.j.hom := by rw [c.compl]; exact hx
          obtain ⟨z, rfl⟩ := hxj
          obtain ⟨j, hj, huniq⟩ := PZ.partition z
          refine ⟨Sum.inr j, ?_, ?_⟩
          · obtain ⟨p, rfl⟩ := hj
            exact ⟨p, rfl⟩
          · intro k hk
            cases k with
            | inl i' =>
              obtain ⟨p, hp⟩ := hk
              exact False.elim (hx ⟨PY.incl i' p, hp⟩)
            | inr j' =>
              obtain ⟨p, hp⟩ := hk
              have hp' : PZ.incl j' p = z := c.j.hom.isOpenEmbedding.injective hp
              exact congrArg Sum.inr (huniq j' ⟨p, hp'⟩)
      dim := Sum.elim PY.dim PZ.dim
      emb := fun k => Sum.casesOn k PY.emb PZ.emb
      emb_immersion := fun k => by
        cases k with
        | inl i => exact PY.emb_immersion i
        | inr j => exact PZ.emb_immersion j
      emb_over := fun k => by
        cases k with
        | inl i => exact PY.emb_over i
        | inr j => exact PZ.emb_over j
      phase := fun k => Sum.casesOn k PY.phase PZ.phase
      phase_zero := fun k => by
        cases k with
        | inl i => exact PY.phase_zero i
        | inr j => exact PZ.phase_zero j
      phase_eq := fun k => by
        cases k with
        | inl i =>
          change ((PY.emb i).appTop).hom (polyPhase (PY.phase i)) =
            ((PY.incl i ≫ c.i.hom).appTop).hom X.1.phase
          rw [appTop_comp_apply, c.i.phase, PY.phase_eq i]
        | inr j =>
          change ((PZ.emb j).appTop).hom (polyPhase (PZ.phase j)) =
            ((PZ.incl j ≫ c.j.hom).appTop).hom X.1.phase
          rw [appTop_comp_apply, c.j.phase, PZ.phase_eq j] }
  rw [admPts_eq_value X PX, admPts_eq_value Y PY, admPts_eq_value Z PZ]
  change (∑ k : PY.index ⊕ PZ.index, DefRing.cls (PX.pieceObj (N := N) k)) = _
  rw [Fintype.sum_sum_type]
  rfl

private theorem polyPhase_add_aux {F : Type} [Field F] {n : ℕ}
    (a b : MvPolynomial (Fin n) F) :
    polyPhase (a + b) = polyPhase a + polyPhase b :=
  RingHom.map_add (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv.hom a b

private theorem timesLine_phase_eq_aux {F : Type} [Field F] {X Y : Scheme.{0}}
    {strX : X ⟶ Spec (CommRingCat.of F)} {strY : Y ⟶ Spec (CommRingCat.of F)}
    {n : ℕ} (incl : X ⟶ Y) (hincl : incl ≫ strY = strX)
    (emb : X ⟶ Aff F n) (hemb : emb ≫ affStr F n = strX)
    (φ : MvPolynomial (Fin n) F) (gY : Γ(Y, ⊤))
    (hph : (emb.appTop).hom (polyPhase φ) = (incl.appTop).hom gY) :
    ((reducedPullbackMap strX (affStr F 1) (affStr F n) (affStr F 1) emb (𝟙 (Aff F 1))
        hemb.symm (Category.id_comp _).symm ≫ (affProdLineIsoRed n).hom).appTop).hom
        (polyPhase (MvPolynomial.rename Fin.castSucc φ + MvPolynomial.X (Fin.last n))) =
      ((reducedPullbackMap strX (affStr F 1) strY (affStr F 1) incl (𝟙 (Aff F 1))
        hincl.symm (Category.id_comp _).symm).appTop).hom
        (((reducedPullbackFst strY (affStr F 1)).appTop).hom gY +
          ((reducedPullbackSnd strY (affStr F 1)).appTop).hom lineCoord) := by
  let emb' := reducedPullbackMap strX (affStr F 1) (affStr F n) (affStr F 1) emb (𝟙 (Aff F 1))
    hemb.symm (Category.id_comp _).symm ≫ (affProdLineIsoRed n).hom
  let incl' := reducedPullbackMap strX (affStr F 1) strY (affStr F 1) incl (𝟙 (Aff F 1))
    hincl.symm (Category.id_comp _).symm
  have hemb_init : emb' ≫ affProjInit n = reducedPullbackFst strX (affStr F 1) ≫ emb := by
    dsimp only [emb']
    rw [Category.assoc, affProdLineIsoRed_hom_projInit]
    exact reducedPullbackMap_fst _ _ _ _ _ _ _ _
  have hemb_last : emb' ≫ affProjLast n = reducedPullbackSnd strX (affStr F 1) := by
    dsimp only [emb']
    rw [Category.assoc, affProdLineIsoRed_hom_projLast]
    exact (reducedPullbackMap_snd _ _ _ _ _ _ _ _).trans (Category.comp_id _)
  have h1 : polyPhase (MvPolynomial.rename Fin.castSucc φ) =
      ((affProjInit n).appTop).hom (polyPhase φ) :=
    (specMap_appTop_polyPhase (MvPolynomial.rename Fin.castSucc).toRingHom φ).symm
  have h2 : polyPhase (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) F) =
      ((affProjLast n).appTop).hom lineCoord := by
    rw [← MvPolynomial.rename_X (fun _ : Fin 1 => Fin.last n) (0 : Fin 1)]
    change polyPhase ((MvPolynomial.rename (fun _ : Fin 1 => Fin.last n)).toRingHom (MvPolynomial.X 0)) =
      ((affProjLast n).appTop).hom (polyPhase (MvPolynomial.X 0))
    exact (specMap_appTop_polyPhase
      (MvPolynomial.rename (fun _ : Fin 1 => Fin.last n)).toRingHom (MvPolynomial.X 0)).symm
  have hpoly : polyPhase (MvPolynomial.rename Fin.castSucc φ + MvPolynomial.X (Fin.last n)) =
      ((affProjInit n).appTop).hom (polyPhase φ) + ((affProjLast n).appTop).hom lineCoord := by
    rw [polyPhase_add_aux, h1, h2]
  change (emb'.appTop).hom (polyPhase (MvPolynomial.rename Fin.castSucc φ + MvPolynomial.X (Fin.last n))) =
    (incl'.appTop).hom
      (((reducedPullbackFst strY (affStr F 1)).appTop).hom gY +
        ((reducedPullbackSnd strY (affStr F 1)).appTop).hom lineCoord)
  rw [hpoly, RingHom.map_add, RingHom.map_add,
    ← appTop_comp_apply, ← appTop_comp_apply, hemb_init, hemb_last,
    ← appTop_comp_apply, ← appTop_comp_apply]
  dsimp only [incl']
  rw [reducedPullbackMap_fst, reducedPullbackMap_snd, Category.comp_id,
    appTop_comp_apply, appTop_comp_apply, hph]

/-- `admPts` vanishes on `Y × 𝔸^1` with the additive exponential phase `g ∘ pr₁ + pr₂`. -/
theorem admPts_timesLine (he : e = true) (Y : Adm (ConsSet.pt F) e) :
    admPts (N := N) (⟨Y.1.timesLine, Or.inl he⟩ : Adm (ConsSet.pt F) e) = 0 := by
  subst he
  let P := Classical.choice (AffPres.nonempty Y)
  let piece' : P.index → Variety F := fun i =>
    Variety.reducedProd (P.piece i) (Variety.line (k := F)) (𝟙 _) (P.piece i).str (affStr F 1)
      (Category.comp_id _) (Category.comp_id _)
  let incl' : ∀ i : P.index, (piece' i).X ⟶ Y.1.timesLine.Y.X := fun i =>
    reducedPullbackMap (P.piece i).str (affStr F 1) Y.1.Y.str (affStr F 1)
      (P.incl i) (𝟙 (Aff F 1)) (P.incl_over i).symm (Category.id_comp _).symm
  let embMap : ∀ i : P.index,
      (piece' i).X ⟶ reducedPullback (affStr F (P.dim i)) (affStr F 1) := fun i =>
    reducedPullbackMap (P.piece i).str (affStr F 1) (affStr F (P.dim i)) (affStr F 1)
      (P.emb i) (𝟙 (Aff F 1)) (P.emb_over i).symm (Category.id_comp _).symm
  let emb' : ∀ i : P.index, (piece' i).X ⟶ Aff F (P.dim i + 1) := fun i =>
    embMap i ≫ (affProdLineIsoRed (P.dim i)).hom
  let phase' : ∀ i : P.index, MvPolynomial (Fin (P.dim i + 1)) F := fun i =>
    MvPolynomial.rename Fin.castSucc (P.phase i) + MvPolynomial.X (Fin.last (P.dim i))
  have hemb_init (i : P.index) :
      emb' i ≫ affProjInit (P.dim i) =
        reducedPullbackFst (P.piece i).str (affStr F 1) ≫ P.emb i := by
    change embMap i ≫ (affProdLineIsoRed (P.dim i)).hom ≫ affProjInit (P.dim i) = _
    rw [affProdLineIsoRed_hom_projInit]
    exact reducedPullbackMap_fst _ _ _ _ _ _ _ _
  let P' : AffPres (⟨Y.1.timesLine, Or.inl rfl⟩ : Adm (ConsSet.pt F) true) :=
    { index := P.index
      fintype := P.fintype
      piece := piece'
      incl := incl'
      incl_immersion := fun i => by
        have := P.incl_immersion i
        exact reducedPullbackMap_immersion _ _ _ _ _ _ _ _
      incl_over := fun i => by
        change incl' i ≫ (reducedPullbackFst Y.1.Y.str (affStr F 1) ≫ Y.1.Y.str) =
          reducedPullbackFst (P.piece i).str (affStr F 1) ≫ (P.piece i).str
        rw [← Category.assoc, reducedPullbackMap_fst, Category.assoc, P.incl_over i]
      partition := fun z => by
        have hrange (i : P.index) :
            z ∈ Set.range (incl' i) ↔
              reducedPullbackFst Y.1.Y.str (affStr F 1) z ∈ Set.range (P.incl i) := by
          change z ∈ Set.range (reducedPullbackMap (P.piece i).str (affStr F 1)
            Y.1.Y.str (affStr F 1) (P.incl i) (𝟙 (Aff F 1)) (P.incl_over i).symm
            (Category.id_comp _).symm) ↔ _
          rw [reducedPullbackMap_range]
          simp [Set.range_id]
        exact (P.partition (reducedPullbackFst Y.1.Y.str (affStr F 1) z)).imp fun i hi =>
          ⟨(hrange i).mpr hi.1, fun j hj => hi.2 j ((hrange j).mp hj)⟩
      dim := fun i => P.dim i + 1
      emb := emb'
      emb_immersion := fun i => by
        have := P.emb_immersion i
        have : IsImmersion (embMap i) := reducedPullbackMap_immersion _ _ _ _ _ _ _ _
        infer_instance
      emb_over := fun i => by
        rw [← affProjInit_over (P.dim i), ← Category.assoc, hemb_init i, Category.assoc,
          P.emb_over i]
        rfl
      phase := phase'
      phase_zero := fun _ h => Bool.noConfusion h
      phase_eq := fun i =>
        timesLine_phase_eq_aux (P.incl i) (P.incl_over i) (P.emb i) (P.emb_over i)
          (P.phase i) Y.1.phase (P.phase_eq i) }
  rw [admPts_eq_value _ P']
  change (∑ i : P.index, DefRing.cls (P'.pieceObj (N := N) i)) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  have hpiece : DefRing.cls (P'.pieceObj (N := N) i) =
      DefRing.cls (P.pieceObj (N := N) i).timesLine := by
    apply DefRing.cls_iso
    refine defObj_isoOfEq rfl ?_ ?_
    · intro v
      let w : Fin (P.dim i + 1) → N := v
      change tuplePoint (k := F) w ∈ Set.range (emb' i) ↔
        tuplePoint (k := F) (Fin.init w) ∈ Set.range (P.emb i)
      have hrange : tuplePoint (k := F) w ∈ Set.range (emb' i) ↔
          (affProdLineIsoRed (P.dim i)).inv (tuplePoint (k := F) w) ∈ Set.range (embMap i) := by
        constructor
        · rintro ⟨x, hx⟩
          refine ⟨x, ?_⟩
          have h' : (affProdLineIsoRed (P.dim i)).inv (emb' i x) = embMap i x :=
            congrArg (fun m => m (embMap i x)) (affProdLineIsoRed (P.dim i)).hom_inv_id
          rw [← hx]
          exact h'.symm
        · rintro ⟨x, hx⟩
          refine ⟨x, ?_⟩
          have h' : (affProdLineIsoRed (P.dim i)).hom ((affProdLineIsoRed (P.dim i)).inv (tuplePoint (k := F) w)) =
              tuplePoint (k := F) w :=
            congrArg (fun m => m (tuplePoint (k := F) w)) (affProdLineIsoRed (P.dim i)).inv_hom_id
          change (affProdLineIsoRed (P.dim i)).hom (embMap i x) = tuplePoint (k := F) w
          rw [hx, h']
      rw [hrange]
      change (affProdLineIsoRed (P.dim i)).inv (tuplePoint (k := F) w) ∈
          Set.range (reducedPullbackMap (P.piece i).str (affStr F 1) (affStr F (P.dim i)) (affStr F 1)
            (P.emb i) (𝟙 (Aff F 1)) (P.emb_over i).symm (Category.id_comp _).symm) ↔ _
      rw [reducedPullbackMap_range]
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      have hfst : reducedPullbackFst (affStr F (P.dim i)) (affStr F 1)
          ((affProdLineIsoRed (P.dim i)).inv (tuplePoint (k := F) w)) =
          tuplePoint (k := F) (Fin.init w) := by
        have h := congrArg (fun m => m (tuplePoint (k := F) w)) (affProdLineIsoRed_inv_fst (F := F) (P.dim i))
        exact h.trans (affProjInit_tuplePoint w)
      rw [hfst]
      exact and_iff_left ⟨_, rfl⟩
    · intro v _
      let w : Fin (P.dim i + 1) → N := v
      change MvPolynomial.aeval (Fin.init w) (P.phase i) + w (Fin.last (P.dim i)) =
        MvPolynomial.aeval w (phase' i)
      dsimp only [phase']
      rw [map_add, MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
      rfl
  rw [hpiece]
  exact DefRing.cls_timesLine _

/-- `admPts` vanishes on all defining relations of `K0 (ConsSet.pt F) e`. -/
theorem admPts_rel (r : FreeAbelianGroup (Adm (ConsSet.pt F) e))
    (hr : K0Rel (ConsSet.pt F) e r) :
    FreeAbelianGroup.lift (admPts (N := N)) r = 0 := by
  cases hr with
  | iso Y Y' f =>
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    exact admPts_iso (N := N) f
  | empty Y h =>
    simp only [FreeAbelianGroup.lift_apply_of]
    exact admPts_empty (N := N) Y h
  | scissor X Y Z c =>
    rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
      FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
    exact admPts_scissor (N := N) c
  | exp he Y =>
    simp only [FreeAbelianGroup.lift_apply_of]
    exact admPts_timesLine (N := N) he Y

end AdmPts

end SpecializingHK.PaperIII.Section4
