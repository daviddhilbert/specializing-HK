import SpecializingHK.PaperIII.Section4.K0Ring
import FubiniTheorems.Decomposition.ReducedPullbackMaps

/-!
# Auxiliary lemmas for `Functorial.lean` (Part 1: partitions, base change of `𝔸^1`, fibres)

This file provides:
* containment and pairwise disjointness for the chosen partition `D.partition`,
  partition-independence of `1_D` for contained partitions, and the single-piece description of
  `1_{pt}`;
* base change of the affine line `𝔸^1_k` along a field extension `k → F`, with its universal
  property;
* functoriality, scissor compatibility, `timesLine` / `timesLine0` compatibility, and product
  compatibility for `RelVar.fibre`.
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

variable {k : Type} [Field k] {D : ConsSet k} {e : Bool}

/-! ### Basic `RelVar.Iso`, `appTop`, and `Adm` helpers -/

/-- Applying `appTop` twice along composable morphisms equals applying `appTop` of the composite. -/
theorem appTop_comp_apply' {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Γ(Z, ⊤)) :
    (f.appTop).hom ((g.appTop).hom a) = ((f ≫ g).appTop).hom a := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]

namespace RelVar

/-- Reflexivity of isomorphism of varieties over `D`. -/
def Iso.refl (Y : RelVar D) : Iso Y Y where
  iso := CategoryTheory.Iso.refl _
  over := Category.id_comp _
  phase := by simp

/-- Symmetry of isomorphism of varieties over `D`. -/
def Iso.symm {Y Y' : RelVar D} (f : Iso Y Y') : Iso Y' Y where
  iso := f.iso.symm
  over := by
    change f.iso.inv ≫ Y.map = Y'.map
    rw [← f.over, ← Category.assoc, CategoryTheory.Iso.inv_hom_id, Category.id_comp]
  phase := by
    have h := congrArg (f.iso.inv.appTop).hom f.phase
    rw [appTop_comp_apply', CategoryTheory.Iso.inv_hom_id] at h
    simpa using h.symm

/-- Transitivity of isomorphism of varieties over `D`. -/
def Iso.trans {X Y Z : RelVar D} (f : Iso X Y) (g : Iso Y Z) : Iso X Z where
  iso := f.iso.trans g.iso
  over := by
    change (f.iso.hom ≫ g.iso.hom) ≫ Z.map = X.map
    rw [Category.assoc, g.over, f.over]
  phase := by
    change ((f.iso.hom ≫ g.iso.hom).appTop).hom Z.phase = X.phase
    rw [← appTop_comp_apply', g.phase, f.phase]

/-- Admissibility of `Y.fibre p` when `Y` is admissible. -/
theorem fibre_admissible (Y : RelVar D) (hY : e = true ∨ Y.phase = 0) (p : Aff k D.dim) :
    e = true ∨ (Y.fibre p).phase = 0 := by
  rcases hY with h | h
  · exact Or.inl h
  · exact Or.inr (by simp [fibre, h])

end RelVar

/-- `Y × 𝔸^1` with phase `g ∘ pr₁` as an admissible generator. -/
def Adm.timesLine0 (Y : Adm D e) : Adm D e :=
  ⟨Y.1.timesLine0, RelVar.timesLine0_admissible Y.1 Y.2⟩

/-! ### Properties of the chosen partition and `1` -/

/-- Every piece of the chosen partition `D.partition` is contained in `D.carrier`. -/
theorem ConsSet.partition_piece_subset (D : ConsSet k) (i : D.partition.index) :
    D.partition.piece i ⊆ D.carrier := by
  intro x hx
  obtain ⟨y, hy⟩ := (reducedLocallyClosedInclusion_range (D.partition.piece i)
    (D.partition.locallyClosed i)).superset hx
  rw [← hy]
  exact (D.pieceAdm false i).1.mem y

/-- Distinct pieces of the chosen partition `D.partition` are disjoint. -/
theorem ConsSet.partition_piece_disjoint (D : ConsSet k) {i j : D.partition.index}
    (h : i ≠ j) : Disjoint (D.partition.piece i) (D.partition.piece j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hxD : x ∈ D.carrier := D.partition_piece_subset i hxi
  obtain ⟨l, _, huniq⟩ := (D.partition.partition x).mp hxD
  exact h ((huniq i hxi).trans (huniq j hxj).symm)

/-- The unit `1_D` equals the sum of the pieces of any partition of `D` whose pieces are contained
in `D`. -/
theorem K0.one_eq_partition_of_contained (P : D.Partition) (hsub : ∀ i, P.piece i ⊆ D.carrier) :
    (1 : K0 D e) =
      ∑ i, K0.cls (⟨D.pieceVar (P.piece i) (P.locallyClosed i) (hsub i), Or.inr rfl⟩ : Adm D e) := by
  let A : D.partition.index → Adm D e := fun i => D.pieceAdm e i
  let B : P.index → Adm D e := fun j =>
    ⟨D.pieceVar (P.piece j) (P.locallyClosed j) (hsub j), Or.inr rfl⟩
  have hAimm (i : D.partition.index) : IsImmersion (A i).1.map :=
    reducedLocallyClosedInclusion_isImmersion (D.partition.piece i) (D.partition.locallyClosed i)
  have hBimm (j : P.index) : IsImmersion (B j).1.map :=
    reducedLocallyClosedInclusion_isImmersion (P.piece j) (P.locallyClosed j)
  have hFstImm (i : D.partition.index) (j : P.index) :
      IsImmersion (reducedPullbackFst (A i).1.map (B j).1.map) := by
    have := hBimm j
    unfold reducedPullbackFst
    infer_instance
  have hSndImm (i : D.partition.index) (j : P.index) :
      IsImmersion (reducedPullbackSnd (A i).1.map (B j).1.map) := by
    have := hAimm i
    unfold reducedPullbackSnd
    infer_instance
  let Q : D.partition.index → P.index → Adm D e := fun i j =>
    have := hFstImm i j
    ⟨(A i).1.ofImmersion (reducedPullbackFst (A i).1.map (B j).1.map),
      RelVar.ofImmersion_admissible (A i).1 (A i).2 _⟩
  let qLeft (i : D.partition.index) (j : P.index) : RelVar.Hom (Q i j).1 (A i).1 :=
    have := hFstImm i j
    (A i).1.ofImmersionHom (reducedPullbackFst (A i).1.map (B j).1.map)
  let qRight (i : D.partition.index) (j : P.index) : RelVar.Hom (Q i j).1 (B j).1 :=
    { hom := reducedPullbackSnd (A i).1.map (B j).1.map
      over := (reducedPullback_condition (A i).1.map (B j).1.map).symm
      phase := by
        change ((reducedPullbackSnd (A i).1.map (B j).1.map).appTop).hom (B j).1.phase =
          ((reducedPullbackFst (A i).1.map (B j).1.map).appTop).hom (A i).1.phase
        have h1 : (A i).1.phase = 0 := rfl
        have h2 : (B j).1.phase = 0 := rfl
        simp [h1, h2] }
  have hAeq (i : D.partition.index) : K0.cls (A i) = ∑ j, K0.cls (Q i j) := by
    have (j : P.index) : IsImmersion (qLeft i j).hom := hFstImm i j
    apply K0.cls_immersed_partition (A i) (Q i) (qLeft i)
    intro x
    have hxD : (A i).1.map x ∈ D.carrier := (A i).1.mem x
    obtain ⟨j, hj, huniq⟩ := (P.partition ((A i).1.map x)).mp hxD
    have hrange (l : P.index) :
        x ∈ Set.range (qLeft i l).hom ↔ (A i).1.map x ∈ P.piece l := by
      change x ∈ Set.range (reducedPullbackFst (A i).1.map (B l).1.map) ↔ _
      rw [reducedPullbackFst_range]
      change (A i).1.map x ∈ Set.range (reducedLocallyClosedInclusion (P.piece l) (P.locallyClosed l)) ↔ _
      rw [reducedLocallyClosedInclusion_range]
    exact ⟨j, (hrange j).mpr hj, fun l hl => huniq l ((hrange l).mp hl)⟩
  have hBeq (j : P.index) : K0.cls (B j) = ∑ i, K0.cls (Q i j) := by
    have (i : D.partition.index) : IsImmersion (qRight i j).hom := hSndImm i j
    apply K0.cls_immersed_partition (B j) (fun i => Q i j) (fun i => qRight i j)
    intro y
    have hyD : (B j).1.map y ∈ D.carrier := (B j).1.mem y
    obtain ⟨i, hi, huniq⟩ := (D.partition.partition ((B j).1.map y)).mp hyD
    have hrange (l : D.partition.index) :
        y ∈ Set.range (qRight l j).hom ↔ (B j).1.map y ∈ D.partition.piece l := by
      change y ∈ Set.range (reducedPullbackSnd (A l).1.map (B j).1.map) ↔ _
      rw [reducedPullbackSnd_range]
      change (B j).1.map y ∈
        Set.range (reducedLocallyClosedInclusion (D.partition.piece l) (D.partition.locallyClosed l)) ↔ _
      rw [reducedLocallyClosedInclusion_range]
    exact ⟨i, (hrange i).mpr hi, fun l hl => huniq l ((hrange l).mp hl)⟩
  change (∑ i, K0.cls (A i)) = ∑ j, K0.cls (B j)
  simp_rw [hAeq, hBeq]
  exact Finset.sum_comm

/-- The affine 0-space `𝔸^0_F ≅ Spec F` as an admissible variety over the point `ConsSet.pt F`
with phase `0`. -/
def ConsSet.ptAdm (F : Type) [Field F] (e : Bool) : Adm (ConsSet.pt F) e :=
  ⟨{ Y :=
      { X := Aff F 0
        str := affStr F 0
        lft := inferInstance
        compact := inferInstance
        sep := inferInstance
        red := by
          have : _root_.IsReduced (CommRingCat.of (MvPolynomial (Fin 0) F)) :=
            inferInstanceAs (_root_.IsReduced (MvPolynomial (Fin 0) F))
          infer_instance }
     map := 𝟙 (Aff F 0)
     over := Category.id_comp _
     mem := fun _ => Set.mem_univ _
     phase := 0 }, Or.inr rfl⟩

/-- The unit `1` of `K0 (ConsSet.pt F) e` is the class of the point `ConsSet.ptAdm F e`. -/
theorem K0.one_pt_eq_cls (F : Type) [Field F] (e : Bool) :
    (1 : K0 (ConsSet.pt F) e) = K0.cls (ConsSet.ptAdm F e) := by
  let P := (ConsSet.pt F).partition
  let f : ∀ i : P.index, RelVar.Hom ((ConsSet.pt F).pieceAdm e i).1 (ConsSet.ptAdm F e).1 :=
    fun i =>
      { hom := ((ConsSet.pt F).pieceAdm e i).1.map
        over := Category.comp_id _
        phase := by
          change (((ConsSet.pt F).pieceAdm e i).1.map.appTop).hom (0 : Γ(Aff F 0, ⊤)) = 0
          exact map_zero _ }
  have hf (i : P.index) : IsImmersion (f i).hom :=
    reducedLocallyClosedInclusion_isImmersion (P.piece i) (P.locallyClosed i)
  symm
  exact K0.cls_immersed_partition (ConsSet.ptAdm F e) (fun i => (ConsSet.pt F).pieceAdm e i) f
    (fun x => by
      have hx := (P.partition x).mp (Set.mem_univ x)
      refine existsUnique_congr (fun i => ?_) |>.mp hx
      change x ∈ P.piece i ↔
        x ∈ Set.range (reducedLocallyClosedInclusion (P.piece i) (P.locallyClosed i))
      rw [reducedLocallyClosedInclusion_range])

/-! ### Base change of the affine line `𝔸^1` along a field extension -/

/-- The base-change morphism `𝔸^1_F → 𝔸^1_k` for a field extension `k → F`. -/
def affLineBaseChange (F : Type) [Field F] [Algebra k F] : Aff F 1 ⟶ Aff k 1 :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k F)))

/-- `𝔸^1_F → 𝔸^1_k` commutes with the structure morphisms to `Spec F → Spec k`. -/
theorem affLineBaseChange_over (F : Type) [Field F] [Algebra k F] :
    affLineBaseChange (k := k) F ≫ affStr k 1 =
      affStr F 1 ≫ Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
  unfold affLineBaseChange affStr
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  simp [MvPolynomial.algebraMap_eq]

/-- Pulling back the coordinate `T` of `𝔸^1_k` along `𝔸^1_F → 𝔸^1_k` yields the coordinate of
`𝔸^1_F`. -/
theorem affLineBaseChange_lineCoord (F : Type) [Field F] [Algebra k F] :
    ((affLineBaseChange (k := k) F).appTop).hom (lineCoord (k := k)) = lineCoord (k := F) := by
  unfold affLineBaseChange lineCoord
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (MvPolynomial.map (algebraMap k F) :
      MvPolynomial (Fin 1) k →+* MvPolynomial (Fin 1) F))
  have h := congrArg (fun m => m.hom (MvPolynomial.X 0)) hnat
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    MvPolynomial.map_X] using h.symm

/-- Universal property of `𝔸^1_F ≅ 𝔸^1_k ×_{Spec k} Spec F`: a morphism `W → 𝔸^1_F` induced by
morphisms `W → Spec F` and `W → 𝔸^1_k`. -/
def affLineBaseChangeLift {W : Scheme.{0}} (F : Type) [Field F] [Algebra k F]
    (s : W ⟶ Spec (CommRingCat.of F)) (t : W ⟶ Aff k 1) : W ⟶ Aff F 1 :=
  let φ : F →+* Γ(W, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ s.appTop).hom
  let g : Γ(W, ⊤) := (t.appTop).hom (lineCoord (k := k))
  let ψ : CommRingCat.of (MvPolynomial (Fin 1) F) ⟶ Γ(W, ⊤) :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom φ (fun _ => g))
  (ΓSpec.adjunction.homEquiv W (Opposite.op (CommRingCat.of (MvPolynomial (Fin 1) F)))) ψ.op

/-- The universal lift `affLineBaseChangeLift F s t` commutes with the structure morphism to
`Spec F`. -/
theorem affLineBaseChangeLift_str {W : Scheme.{0}} (F : Type) [Field F] [Algebra k F]
    (s : W ⟶ Spec (CommRingCat.of F)) (t : W ⟶ Aff k 1) :
    affLineBaseChangeLift (k := k) F s t ≫ affStr F 1 = s := by
  apply AlgebraicGeometry.ext_to_Spec
  change (Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫
      (affLineBaseChangeLift (k := k) F s t ≫ affStr F 1).appTop =
    (Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ s.appTop
  rw [Scheme.Hom.comp_appTop, ← Category.assoc]
  unfold affStr
  rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  unfold affLineBaseChangeLift
  dsimp only
  rw [ΓSpecIso_inv_ΓSpec_adjunction_homEquiv]
  ext x
  simp [MvPolynomial.algebraMap_eq]

/-- Composing the universal lift `affLineBaseChangeLift F s t` with `𝔸^1_F → 𝔸^1_k` recovers `t`
when `s` and `t` commute over `Spec k`. -/
theorem affLineBaseChangeLift_base {W : Scheme.{0}} (F : Type) [Field F] [Algebra k F]
    (s : W ⟶ Spec (CommRingCat.of F)) (t : W ⟶ Aff k 1)
    (h : t ≫ affStr k 1 = s ≫ Spec.map (CommRingCat.ofHom (algebraMap k F))) :
    affLineBaseChangeLift (k := k) F s t ≫ affLineBaseChange (k := k) F = t := by
  apply AlgebraicGeometry.ext_to_Spec
  change (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) k))).inv ≫
      (affLineBaseChangeLift (k := k) F s t ≫ affLineBaseChange (k := k) F).appTop =
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) k))).inv ≫ t.appTop
  rw [Scheme.Hom.comp_appTop, ← Category.assoc]
  unfold affLineBaseChange
  rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  unfold affLineBaseChangeLift
  dsimp only
  rw [ΓSpecIso_inv_ΓSpec_adjunction_homEquiv]
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    have h' : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (t ≫ affStr k 1).appTop =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          (s ≫ Spec.map (CommRingCat.ofHom (algebraMap k F))).appTop := by
      rw [h]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc] at h'
    unfold affStr at h'
    rw [← Scheme.ΓSpecIso_inv_naturality, ← Scheme.ΓSpecIso_inv_naturality] at h'
    have ha := congrArg (fun m => m.hom a) h'
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C] at ha ⊢
    exact ha.symm
  · intro i
    fin_cases i
    simp [lineCoord]

/-- Uniqueness for morphisms into `𝔸^1_F` determined by their projections to `Spec F` and
`𝔸^1_k`. -/
theorem affLineBaseChange_hom_ext {W : Scheme.{0}} (F : Type) [Field F] [Algebra k F]
    (u v : W ⟶ Aff F 1)
    (hstr : u ≫ affStr F 1 = v ≫ affStr F 1)
    (hbase : u ≫ affLineBaseChange (k := k) F = v ≫ affLineBaseChange (k := k) F) :
    u = v := by
  apply AlgebraicGeometry.ext_to_Spec
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    have h' : (Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ (u ≫ affStr F 1).appTop =
        (Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ (v ≫ affStr F 1).appTop := by
      rw [hstr]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc] at h'
    unfold affStr at h'
    rw [← Scheme.ΓSpecIso_inv_naturality] at h'
    have hc := congrArg (fun m => m.hom c) h'
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      MvPolynomial.algebraMap_eq] at hc ⊢
    exact hc
  · intro i
    fin_cases i
    have h' : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) k))).inv ≫
        (u ≫ affLineBaseChange (k := k) F).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) k))).inv ≫
        (v ≫ affLineBaseChange (k := k) F).appTop := by
      rw [hbase]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc] at h'
    unfold affLineBaseChange at h'
    rw [← Scheme.ΓSpecIso_inv_naturality] at h'
    have hx := congrArg (fun m => m.hom (MvPolynomial.X 0)) h'
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      MvPolynomial.map_X] at hx ⊢
    exact hx

/-! ### Functoriality, scissors, `timesLine`, and products for `RelVar.fibre` -/

namespace RelVar

/-- Functoriality of fibres along morphisms of varieties over `D`. -/
def fibreHom {Y Y' : RelVar D} (f : Hom Y Y') (p : Aff k D.dim) :
    Hom (Y.fibre p) (Y'.fibre p) where
  hom := reducedPullbackMap Y.map ((Aff k D.dim).fromSpecResidueField p)
    Y'.map ((Aff k D.dim).fromSpecResidueField p)
    f.hom (𝟙 _) f.over.symm (Category.id_comp _).symm
  over := by
    let fp := (Aff k D.dim).fromSpecResidueField p
    change reducedPullbackMap Y.map fp Y'.map fp f.hom (𝟙 _) f.over.symm (Category.id_comp _).symm ≫
        (reducedPullbackSnd Y'.map fp ≫ inv (affStr (ResField D.dim p) 0)) =
      reducedPullbackSnd Y.map fp ≫ inv (affStr (ResField D.dim p) 0)
    rw [← Category.assoc]
    congr 1
    rw [reducedPullbackMap_snd, Category.comp_id]
  phase := by
    let fp := (Aff k D.dim).fromSpecResidueField p
    change ((reducedPullbackMap Y.map fp Y'.map fp f.hom (𝟙 _) f.over.symm
        (Category.id_comp _).symm).appTop).hom
        (((reducedPullbackFst Y'.map fp).appTop).hom Y'.phase) =
      ((reducedPullbackFst Y.map fp).appTop).hom Y.phase
    rw [appTop_comp_apply', reducedPullbackMap_fst, ← appTop_comp_apply', f.phase]

/-- Functoriality of fibres along isomorphisms of varieties over `D`. -/
def fibreIso {Y Y' : RelVar D} (f : Iso Y Y') (p : Aff k D.dim) :
    Iso (Y.fibre p) (Y'.fibre p) where
  iso :=
    let fp := (Aff k D.dim).fromSpecResidueField p
    let a : (Y.fibre p).Y.X ⟶ (Y'.fibre p).Y.X := (fibreHom f.toHom p).hom
    let b : (Y'.fibre p).Y.X ⟶ (Y.fibre p).Y.X := (fibreHom f.symm.toHom p).hom
    { hom := a
      inv := b
      hom_inv_id := by
        apply reducedPullback_hom_ext
        · rw [Category.id_comp, Category.assoc]
          have hb : b ≫ reducedPullbackFst Y.map fp = reducedPullbackFst Y'.map fp ≫ f.iso.inv :=
            reducedPullbackMap_fst Y'.map fp Y.map fp f.iso.inv (𝟙 _) f.symm.over.symm (Category.id_comp _).symm
          have ha : a ≫ reducedPullbackFst Y'.map fp = reducedPullbackFst Y.map fp ≫ f.iso.hom :=
            reducedPullbackMap_fst Y.map fp Y'.map fp f.iso.hom (𝟙 _) f.over.symm (Category.id_comp _).symm
          rw [hb, ← Category.assoc, ha, Category.assoc, f.iso.hom_inv_id, Category.comp_id]
        · rw [Category.id_comp, Category.assoc]
          have hb : b ≫ reducedPullbackSnd Y.map fp = reducedPullbackSnd Y'.map fp :=
            (reducedPullbackMap_snd Y'.map fp Y.map fp f.iso.inv (𝟙 _) f.symm.over.symm (Category.id_comp _).symm).trans
              (Category.comp_id _)
          have ha : a ≫ reducedPullbackSnd Y'.map fp = reducedPullbackSnd Y.map fp :=
            (reducedPullbackMap_snd Y.map fp Y'.map fp f.iso.hom (𝟙 _) f.over.symm (Category.id_comp _).symm).trans
              (Category.comp_id _)
          rw [hb, ha]
      inv_hom_id := by
        apply reducedPullback_hom_ext
        · rw [Category.id_comp, Category.assoc]
          have ha : a ≫ reducedPullbackFst Y'.map fp = reducedPullbackFst Y.map fp ≫ f.iso.hom :=
            reducedPullbackMap_fst Y.map fp Y'.map fp f.iso.hom (𝟙 _) f.over.symm (Category.id_comp _).symm
          have hb : b ≫ reducedPullbackFst Y.map fp = reducedPullbackFst Y'.map fp ≫ f.iso.inv :=
            reducedPullbackMap_fst Y'.map fp Y.map fp f.iso.inv (𝟙 _) f.symm.over.symm (Category.id_comp _).symm
          rw [ha, ← Category.assoc, hb, Category.assoc, f.iso.inv_hom_id, Category.comp_id]
        · rw [Category.id_comp, Category.assoc]
          have ha : a ≫ reducedPullbackSnd Y'.map fp = reducedPullbackSnd Y.map fp :=
            (reducedPullbackMap_snd Y.map fp Y'.map fp f.iso.hom (𝟙 _) f.over.symm (Category.id_comp _).symm).trans
              (Category.comp_id _)
          have hb : b ≫ reducedPullbackSnd Y.map fp = reducedPullbackSnd Y'.map fp :=
            (reducedPullbackMap_snd Y'.map fp Y.map fp f.iso.inv (𝟙 _) f.symm.over.symm (Category.id_comp _).symm).trans
              (Category.comp_id _)
          rw [ha, hb] }
  over := (fibreHom f.toHom p).over
  phase := (fibreHom f.toHom p).phase

/-- Taking the fibre at `p` preserves scissor data. -/
def fibreScissor {X Y Z : RelVar D} (c : Scissor X Y Z) (p : Aff k D.dim) :
    Scissor (X.fibre p) (Y.fibre p) (Z.fibre p) where
  i := fibreHom c.i p
  j := fibreHom c.j p
  closed := by
    have := c.closed
    have : IsImmersion (fibreHom c.i p).hom :=
      reducedPullbackMap_immersion Y.map ((Aff k D.dim).fromSpecResidueField p)
        X.map ((Aff k D.dim).fromSpecResidueField p)
        c.i.hom (𝟙 _) c.i.over.symm (Category.id_comp _).symm
    apply reduced_immersion_closed_of_range
    change IsClosed (Set.range (reducedPullbackMap Y.map ((Aff k D.dim).fromSpecResidueField p)
      X.map ((Aff k D.dim).fromSpecResidueField p)
      c.i.hom (𝟙 _) c.i.over.symm (Category.id_comp _).symm))
    rw [reducedPullbackMap_range]
    have h1 : Set.range (𝟙 (Spec ((Aff k D.dim).residueField p))) = Set.univ := Set.range_id
    rw [h1, Set.preimage_univ, Set.inter_univ]
    exact c.i.hom.isClosedEmbedding.isClosed_range.preimage (reducedPullbackFst _ _).continuous
  open_ := by
    have := c.open_
    have : IsImmersion (fibreHom c.j p).hom :=
      reducedPullbackMap_immersion Z.map ((Aff k D.dim).fromSpecResidueField p)
        X.map ((Aff k D.dim).fromSpecResidueField p)
        c.j.hom (𝟙 _) c.j.over.symm (Category.id_comp _).symm
    apply reduced_immersion_open_of_range
    change IsOpen (Set.range (reducedPullbackMap Z.map ((Aff k D.dim).fromSpecResidueField p)
      X.map ((Aff k D.dim).fromSpecResidueField p)
      c.j.hom (𝟙 _) c.j.over.symm (Category.id_comp _).symm))
    rw [reducedPullbackMap_range]
    have h1 : Set.range (𝟙 (Spec ((Aff k D.dim).residueField p))) = Set.univ := Set.range_id
    rw [h1, Set.preimage_univ, Set.inter_univ]
    exact c.j.hom.isOpenEmbedding.isOpen_range.preimage (reducedPullbackFst _ _).continuous
  compl := by
    change Set.range (reducedPullbackMap Z.map ((Aff k D.dim).fromSpecResidueField p)
      X.map ((Aff k D.dim).fromSpecResidueField p)
      c.j.hom (𝟙 _) c.j.over.symm (Category.id_comp _).symm) =
      (Set.range (reducedPullbackMap Y.map ((Aff k D.dim).fromSpecResidueField p)
        X.map ((Aff k D.dim).fromSpecResidueField p)
        c.i.hom (𝟙 _) c.i.over.symm (Category.id_comp _).symm))ᶜ
    rw [reducedPullbackMap_range, reducedPullbackMap_range]
    have h1 : Set.range (𝟙 (Spec ((Aff k D.dim).residueField p))) = Set.univ := Set.range_id
    rw [h1, Set.preimage_univ, Set.inter_univ, Set.inter_univ, c.compl]
    rfl

/-- Scheme isomorphism `((Y ×_k 𝔸^1_k)_red ×_{𝔸^m} Spec κ(p))_red ≅ ((Y ×_{𝔸^m} Spec κ(p))_red ×_{κ(p)} 𝔸^1_{κ(p)})_red`. -/
def fibreTimesLineSchemeIso (Y : RelVar D) (p : Aff k D.dim) :
    (Y.timesLine.fibre p).Y.X ≅ ((Y.fibre p).timesLine).Y.X := by
  let fp : Spec (CommRingCat.of (ResField D.dim p)) ⟶ Aff k D.dim :=
    (Aff k D.dim).fromSpecResidueField p
  let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
  let q2 : Y.timesLine.Y.X ⟶ Aff k 1 := reducedPullbackSnd Y.Y.str (affStr k 1)
  let p1 : (Y.timesLine.fibre p).Y.X ⟶ Y.timesLine.Y.X :=
    reducedPullbackFst Y.timesLine.map fp
  let p2 : (Y.timesLine.fibre p).Y.X ⟶ Spec (CommRingCat.of (ResField D.dim p)) :=
    reducedPullbackSnd Y.timesLine.map fp
  let toFib : (Y.timesLine.fibre p).Y.X ⟶ (Y.fibre p).Y.X :=
    reducedPullbackLift Y.map fp (p1 ≫ q1) p2 (by
      rw [Category.assoc]
      exact reducedPullback_condition Y.timesLine.map fp)
  let toLine : (Y.timesLine.fibre p).Y.X ⟶ Aff (ResField D.dim p) 1 :=
    affLineBaseChangeLift (k := k) (ResField D.dim p) p2 (p1 ≫ q2)
  have hcomm_fwd : (p1 ≫ q2) ≫ affStr k 1 =
      p2 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (ResField D.dim p))) := by
    calc (p1 ≫ q2) ≫ affStr k 1
        = p1 ≫ (q2 ≫ affStr k 1) := Category.assoc _ _ _
      _ = p1 ≫ (q1 ≫ Y.Y.str) := by rw [← reducedPullback_condition Y.Y.str (affStr k 1)]
      _ = p1 ≫ (q1 ≫ (Y.map ≫ affStr k D.dim)) := by rw [Y.over]
      _ = (p1 ≫ Y.timesLine.map) ≫ affStr k D.dim := by simp only [RelVar.timesLine, q1, Category.assoc]
      _ = (p2 ≫ fp) ≫ affStr k D.dim := by rw [reducedPullback_condition Y.timesLine.map fp]
      _ = p2 ≫ (fp ≫ affStr k D.dim) := Category.assoc _ _ _
      _ = p2 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (ResField D.dim p))) := by
        rw [fromSpecResidueField_over]
  let fwd : (Y.timesLine.fibre p).Y.X ⟶ ((Y.fibre p).timesLine).Y.X :=
    reducedPullbackLift (Y.fibre p).Y.str (affStr (ResField D.dim p) 1) toFib toLine (by
      change toFib ≫ reducedPullbackSnd Y.map fp = toLine ≫ affStr (ResField D.dim p) 1
      rw [reducedPullbackLift_snd, affLineBaseChangeLift_str])
  let r1 : ((Y.fibre p).timesLine).Y.X ⟶ (Y.fibre p).Y.X :=
    reducedPullbackFst (Y.fibre p).Y.str (affStr (ResField D.dim p) 1)
  let r2 : ((Y.fibre p).timesLine).Y.X ⟶ Aff (ResField D.dim p) 1 :=
    reducedPullbackSnd (Y.fibre p).Y.str (affStr (ResField D.dim p) 1)
  let s1 : (Y.fibre p).Y.X ⟶ Y.Y.X := reducedPullbackFst Y.map fp
  let s2 : (Y.fibre p).Y.X ⟶ Spec (CommRingCat.of (ResField D.dim p)) :=
    reducedPullbackSnd Y.map fp
  let toTimesLine : ((Y.fibre p).timesLine).Y.X ⟶ Y.timesLine.Y.X :=
    reducedPullbackLift Y.Y.str (affStr k 1) (r1 ≫ s1)
      (r2 ≫ affLineBaseChange (k := k) (ResField D.dim p)) (by
      calc (r1 ≫ s1) ≫ Y.Y.str
          = r1 ≫ (s1 ≫ (Y.map ≫ affStr k D.dim)) := by rw [Category.assoc, Y.over]
        _ = r1 ≫ ((s1 ≫ Y.map) ≫ affStr k D.dim) := by rw [Category.assoc]
        _ = r1 ≫ ((s2 ≫ fp) ≫ affStr k D.dim) := by rw [reducedPullback_condition Y.map fp]
        _ = (r1 ≫ s2) ≫ (fp ≫ affStr k D.dim) := by simp only [Category.assoc]
        _ = (r2 ≫ affStr (ResField D.dim p) 1) ≫
            Spec.map (CommRingCat.ofHom (algebraMap k (ResField D.dim p))) := by
          rw [fromSpecResidueField_over]
          have hcond : r1 ≫ s2 = r2 ≫ affStr (ResField D.dim p) 1 :=
            reducedPullback_condition (Y.fibre p).Y.str (affStr (ResField D.dim p) 1)
          rw [hcond]
        _ = r2 ≫ (affStr (ResField D.dim p) 1 ≫
            Spec.map (CommRingCat.ofHom (algebraMap k (ResField D.dim p)))) := Category.assoc _ _ _
        _ = r2 ≫ (affLineBaseChange (k := k) (ResField D.dim p) ≫ affStr k 1) := by
          rw [← affLineBaseChange_over]
        _ = (r2 ≫ affLineBaseChange (k := k) (ResField D.dim p)) ≫ affStr k 1 :=
          (Category.assoc _ _ _).symm)
  let bwd : ((Y.fibre p).timesLine).Y.X ⟶ (Y.timesLine.fibre p).Y.X :=
    reducedPullbackLift Y.timesLine.map fp toTimesLine (r1 ≫ s2) (by
      change toTimesLine ≫ (q1 ≫ Y.map) = (r1 ≫ s2) ≫ fp
      rw [← Category.assoc, reducedPullbackLift_fst, Category.assoc,
        reducedPullback_condition Y.map fp, Category.assoc])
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
        rw [reducedPullbackLift_fst, ← Category.assoc]
        rw [reducedPullbackLift_fst, reducedPullbackLift_fst]
      · rw [Category.assoc]
        change fwd ≫ toTimesLine ≫ q2 = p1 ≫ q2
        rw [reducedPullbackLift_snd, ← Category.assoc]
        rw [reducedPullbackLift_snd]
        exact affLineBaseChangeLift_base (ResField D.dim p) p2 (p1 ≫ q2) hcomm_fwd
    · rw [Category.id_comp, Category.assoc]
      change fwd ≫ bwd ≫ p2 = p2
      have hb2 : bwd ≫ p2 = r1 ≫ s2 := reducedPullbackLift_snd _ _ _ _ _
      rw [hb2, ← Category.assoc]
      change (fwd ≫ r1) ≫ s2 = p2
      rw [reducedPullbackLift_fst, reducedPullbackLift_snd]
  · apply reducedPullback_hom_ext
    · rw [Category.id_comp, Category.assoc]
      change bwd ≫ fwd ≫ r1 = r1
      have hf1 : fwd ≫ r1 = toFib := reducedPullbackLift_fst _ _ _ _ _
      rw [hf1]
      apply reducedPullback_hom_ext
      · rw [Category.assoc]
        change bwd ≫ toFib ≫ s1 = r1 ≫ s1
        rw [reducedPullbackLift_fst, ← Category.assoc]
        rw [reducedPullbackLift_fst, reducedPullbackLift_fst]
      · rw [Category.assoc]
        change bwd ≫ toFib ≫ s2 = r1 ≫ s2
        rw [reducedPullbackLift_snd]
        exact reducedPullbackLift_snd _ _ _ _ _
    · rw [Category.id_comp, Category.assoc]
      change bwd ≫ fwd ≫ r2 = r2
      have hf2 : fwd ≫ r2 = toLine := reducedPullbackLift_snd _ _ _ _ _
      rw [hf2]
      apply affLineBaseChange_hom_ext (k := k) (ResField D.dim p)
      · rw [Category.assoc, affLineBaseChangeLift_str]
        change bwd ≫ p2 = r2 ≫ affStr (ResField D.dim p) 1
        rw [reducedPullbackLift_snd]
        exact reducedPullback_condition (Y.fibre p).Y.str (affStr (ResField D.dim p) 1)
      · rw [Category.assoc, affLineBaseChangeLift_base (ResField D.dim p) p2 (p1 ≫ q2) hcomm_fwd,
          ← Category.assoc]
        rw [reducedPullbackLift_fst, reducedPullbackLift_snd]

/-- The scheme isomorphism `fibreTimesLineSchemeIso` commutes with the projections to `Y`. -/
theorem fibreTimesLineSchemeIso_fst_fst (Y : RelVar D) (p : Aff k D.dim) :
    (fibreTimesLineSchemeIso Y p).hom ≫
        (reducedPullbackFst (Y.fibre p).Y.str (affStr (ResField D.dim p) 1) :
          ((Y.fibre p).timesLine).Y.X ⟶ (Y.fibre p).Y.X) ≫
        (reducedPullbackFst Y.map ((Aff k D.dim).fromSpecResidueField p) :
          (Y.fibre p).Y.X ⟶ Y.Y.X) =
      (reducedPullbackFst Y.timesLine.map ((Aff k D.dim).fromSpecResidueField p) :
          (Y.timesLine.fibre p).Y.X ⟶ Y.timesLine.Y.X) ≫
        (reducedPullbackFst Y.Y.str (affStr k 1) : Y.timesLine.Y.X ⟶ Y.Y.X) := by
  unfold fibreTimesLineSchemeIso
  dsimp only
  rw [← Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_fst]

/-- The scheme isomorphism `fibreTimesLineSchemeIso` commutes with the projections to `Spec κ(p)`. -/
theorem fibreTimesLineSchemeIso_fst_snd (Y : RelVar D) (p : Aff k D.dim) :
    (fibreTimesLineSchemeIso Y p).hom ≫
        (reducedPullbackFst (Y.fibre p).Y.str (affStr (ResField D.dim p) 1) :
          ((Y.fibre p).timesLine).Y.X ⟶ (Y.fibre p).Y.X) ≫
        (reducedPullbackSnd Y.map ((Aff k D.dim).fromSpecResidueField p) :
          (Y.fibre p).Y.X ⟶ Spec (CommRingCat.of (ResField D.dim p))) =
      reducedPullbackSnd Y.timesLine.map ((Aff k D.dim).fromSpecResidueField p) := by
  unfold fibreTimesLineSchemeIso
  dsimp only
  rw [← Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_snd]

/-- The scheme isomorphism `fibreTimesLineSchemeIso` commutes with the projections to `𝔸^1_k`. -/
theorem fibreTimesLineSchemeIso_snd_base (Y : RelVar D) (p : Aff k D.dim) :
    (fibreTimesLineSchemeIso Y p).hom ≫
        (reducedPullbackSnd (Y.fibre p).Y.str (affStr (ResField D.dim p) 1) :
          ((Y.fibre p).timesLine).Y.X ⟶ Aff (ResField D.dim p) 1) ≫
        affLineBaseChange (k := k) (ResField D.dim p) =
      (reducedPullbackFst Y.timesLine.map ((Aff k D.dim).fromSpecResidueField p) :
          (Y.timesLine.fibre p).Y.X ⟶ Y.timesLine.Y.X) ≫
        (reducedPullbackSnd Y.Y.str (affStr k 1) : Y.timesLine.Y.X ⟶ Aff k 1) := by
  let fp : Spec (CommRingCat.of (ResField D.dim p)) ⟶ Aff k D.dim :=
    (Aff k D.dim).fromSpecResidueField p
  let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
  let q2 : Y.timesLine.Y.X ⟶ Aff k 1 := reducedPullbackSnd Y.Y.str (affStr k 1)
  let p1 : (Y.timesLine.fibre p).Y.X ⟶ Y.timesLine.Y.X :=
    reducedPullbackFst Y.timesLine.map fp
  let p2 : (Y.timesLine.fibre p).Y.X ⟶ Spec (CommRingCat.of (ResField D.dim p)) :=
    reducedPullbackSnd Y.timesLine.map fp
  unfold fibreTimesLineSchemeIso
  dsimp only
  rw [← Category.assoc, reducedPullbackLift_snd]
  apply affLineBaseChangeLift_base
  calc (p1 ≫ q2) ≫ affStr k 1
      = p1 ≫ (q2 ≫ affStr k 1) := Category.assoc _ _ _
    _ = p1 ≫ (q1 ≫ Y.Y.str) := by rw [← reducedPullback_condition Y.Y.str (affStr k 1)]
    _ = p1 ≫ (q1 ≫ (Y.map ≫ affStr k D.dim)) := by rw [Y.over]
    _ = (p1 ≫ Y.timesLine.map) ≫ affStr k D.dim := by simp only [RelVar.timesLine, q1, Category.assoc]
    _ = (p2 ≫ fp) ≫ affStr k D.dim := by rw [reducedPullback_condition Y.timesLine.map fp]
    _ = p2 ≫ (fp ≫ affStr k D.dim) := Category.assoc _ _ _
    _ = p2 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (ResField D.dim p))) := by
      rw [fromSpecResidueField_over]

/-- Fibre of `Y.timesLine` is isomorphic to `(Y.fibre p).timesLine`. -/
def fibreTimesLineIso (Y : RelVar D) (p : Aff k D.dim) :
    Iso (Y.timesLine.fibre p) ((Y.fibre p).timesLine) where
  iso := fibreTimesLineSchemeIso Y p
  over := by
    let e := fibreTimesLineSchemeIso Y p
    let r1 : ((Y.fibre p).timesLine).Y.X ⟶ (Y.fibre p).Y.X :=
      reducedPullbackFst (Y.fibre p).Y.str (affStr (ResField D.dim p) 1)
    let s2 : (Y.fibre p).Y.X ⟶ Spec (CommRingCat.of (ResField D.dim p)) :=
      reducedPullbackSnd Y.map ((Aff k D.dim).fromSpecResidueField p)
    change e.hom ≫ (r1 ≫ (s2 ≫ inv (affStr (ResField D.dim p) 0))) =
      reducedPullbackSnd Y.timesLine.map ((Aff k D.dim).fromSpecResidueField p) ≫
        inv (affStr (ResField D.dim p) 0)
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [Category.assoc]
    exact fibreTimesLineSchemeIso_fst_snd Y p
  phase := by
    let e := fibreTimesLineSchemeIso Y p
    let r1 : ((Y.fibre p).timesLine).Y.X ⟶ (Y.fibre p).Y.X :=
      reducedPullbackFst (Y.fibre p).Y.str (affStr (ResField D.dim p) 1)
    let r2 : ((Y.fibre p).timesLine).Y.X ⟶ Aff (ResField D.dim p) 1 :=
      reducedPullbackSnd (Y.fibre p).Y.str (affStr (ResField D.dim p) 1)
    let s1 : (Y.fibre p).Y.X ⟶ Y.Y.X :=
      reducedPullbackFst Y.map ((Aff k D.dim).fromSpecResidueField p)
    let p1 : (Y.timesLine.fibre p).Y.X ⟶ Y.timesLine.Y.X :=
      reducedPullbackFst Y.timesLine.map ((Aff k D.dim).fromSpecResidueField p)
    let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
    let q2 : Y.timesLine.Y.X ⟶ Aff k 1 := reducedPullbackSnd Y.Y.str (affStr k 1)
    change (e.hom.appTop).hom
      ((r1.appTop).hom ((s1.appTop).hom Y.phase) +
        (r2.appTop).hom (lineCoord (k := ResField D.dim p))) =
      (p1.appTop).hom ((q1.appTop).hom Y.phase + (q2.appTop).hom (lineCoord (k := k)))
    rw [map_add, map_add]
    congr 1
    · rw [appTop_comp_apply', appTop_comp_apply', Category.assoc,
        fibreTimesLineSchemeIso_fst_fst Y p, ← appTop_comp_apply']
    · rw [← affLineBaseChange_lineCoord (k := k) (ResField D.dim p),
        appTop_comp_apply', appTop_comp_apply', Category.assoc,
        fibreTimesLineSchemeIso_snd_base Y p, ← appTop_comp_apply']

/-- Fibre of `Y.timesLine0` is isomorphic to `(Y.fibre p).timesLine0`. -/
def fibreTimesLine0Iso (Y : RelVar D) (p : Aff k D.dim) :
    Iso (Y.timesLine0.fibre p) ((Y.fibre p).timesLine0) where
  iso := fibreTimesLineSchemeIso Y p
  over := (fibreTimesLineIso Y p).over
  phase := by
    let e := fibreTimesLineSchemeIso Y p
    let r1 : ((Y.fibre p).timesLine).Y.X ⟶ (Y.fibre p).Y.X :=
      reducedPullbackFst (Y.fibre p).Y.str (affStr (ResField D.dim p) 1)
    let s1 : (Y.fibre p).Y.X ⟶ Y.Y.X :=
      reducedPullbackFst Y.map ((Aff k D.dim).fromSpecResidueField p)
    let p1 : (Y.timesLine.fibre p).Y.X ⟶ Y.timesLine.Y.X :=
      reducedPullbackFst Y.timesLine.map ((Aff k D.dim).fromSpecResidueField p)
    let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
    change (e.hom.appTop).hom ((r1.appTop).hom ((s1.appTop).hom Y.phase)) =
      (p1.appTop).hom ((q1.appTop).hom Y.phase)
    rw [appTop_comp_apply', appTop_comp_apply', Category.assoc,
      fibreTimesLineSchemeIso_fst_fst Y p, ← appTop_comp_apply']

/-- Fibre of a product `Y.prod Y'` is isomorphic to `(Y.fibre p).prod (Y'.fibre p)`. -/
def fibreProdIso (Y Y' : RelVar D) (p : Aff k D.dim) :
    Iso ((Y.prod Y').fibre p) ((Y.fibre p).prod (Y'.fibre p)) := by
  let fp : Spec (CommRingCat.of (ResField D.dim p)) ⟶ Aff k D.dim :=
    (Aff k D.dim).fromSpecResidueField p
  let q1 : (Y.prod Y').Y.X ⟶ Y.Y.X := reducedPullbackFst Y.map Y'.map
  let q2 : (Y.prod Y').Y.X ⟶ Y'.Y.X := reducedPullbackSnd Y.map Y'.map
  let p1 : ((Y.prod Y').fibre p).Y.X ⟶ (Y.prod Y').Y.X :=
    reducedPullbackFst (Y.prod Y').map fp
  let p2 : ((Y.prod Y').fibre p).Y.X ⟶ Spec (CommRingCat.of (ResField D.dim p)) :=
    reducedPullbackSnd (Y.prod Y').map fp
  let toF1 : ((Y.prod Y').fibre p).Y.X ⟶ (Y.fibre p).Y.X :=
    reducedPullbackLift Y.map fp (p1 ≫ q1) p2 (by
      rw [Category.assoc]
      exact reducedPullback_condition (Y.prod Y').map fp)
  let toF2 : ((Y.prod Y').fibre p).Y.X ⟶ (Y'.fibre p).Y.X :=
    reducedPullbackLift Y'.map fp (p1 ≫ q2) p2 (by
      rw [Category.assoc, ← reducedPullback_condition Y.map Y'.map]
      exact reducedPullback_condition (Y.prod Y').map fp)
  let fwd : ((Y.prod Y').fibre p).Y.X ⟶ ((Y.fibre p).prod (Y'.fibre p)).Y.X :=
    reducedPullbackLift (Y.fibre p).map (Y'.fibre p).map toF1 toF2 (by
      change toF1 ≫ (reducedPullbackSnd Y.map fp ≫ inv (affStr (ResField D.dim p) 0)) =
        toF2 ≫ (reducedPullbackSnd Y'.map fp ≫ inv (affStr (ResField D.dim p) 0))
      rw [← Category.assoc, ← Category.assoc, reducedPullbackLift_snd, reducedPullbackLift_snd])
  let r1 : ((Y.fibre p).prod (Y'.fibre p)).Y.X ⟶ (Y.fibre p).Y.X :=
    reducedPullbackFst (Y.fibre p).map (Y'.fibre p).map
  let r2 : ((Y.fibre p).prod (Y'.fibre p)).Y.X ⟶ (Y'.fibre p).Y.X :=
    reducedPullbackSnd (Y.fibre p).map (Y'.fibre p).map
  let s1 : (Y.fibre p).Y.X ⟶ Y.Y.X := reducedPullbackFst Y.map fp
  let s2 : (Y.fibre p).Y.X ⟶ Spec (CommRingCat.of (ResField D.dim p)) :=
    reducedPullbackSnd Y.map fp
  let t1 : (Y'.fibre p).Y.X ⟶ Y'.Y.X := reducedPullbackFst Y'.map fp
  let t2 : (Y'.fibre p).Y.X ⟶ Spec (CommRingCat.of (ResField D.dim p)) :=
    reducedPullbackSnd Y'.map fp
  have hrs : r1 ≫ s2 = r2 ≫ t2 := by
    have h := reducedPullback_condition (Y.fibre p).map (Y'.fibre p).map
    change r1 ≫ (s2 ≫ inv (affStr (ResField D.dim p) 0)) =
      r2 ≫ (t2 ≫ inv (affStr (ResField D.dim p) 0)) at h
    rw [← Category.assoc, ← Category.assoc] at h
    exact (cancel_mono (inv (affStr (ResField D.dim p) 0))).mp h
  let toProd : ((Y.fibre p).prod (Y'.fibre p)).Y.X ⟶ (Y.prod Y').Y.X :=
    reducedPullbackLift Y.map Y'.map (r1 ≫ s1) (r2 ≫ t1) (by
      rw [Category.assoc, Category.assoc, reducedPullback_condition Y.map fp,
        reducedPullback_condition Y'.map fp, ← Category.assoc, ← Category.assoc, hrs])
  let bwd : ((Y.fibre p).prod (Y'.fibre p)).Y.X ⟶ ((Y.prod Y').fibre p).Y.X :=
    reducedPullbackLift (Y.prod Y').map fp toProd (r1 ≫ s2) (by
      change toProd ≫ (q1 ≫ Y.map) = (r1 ≫ s2) ≫ fp
      rw [← Category.assoc, reducedPullbackLift_fst, Category.assoc,
        reducedPullback_condition Y.map fp, Category.assoc])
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
      have hf1 : fwd ≫ r1 = toF1 := reducedPullbackLift_fst _ _ _ _ _
      rw [hf1]
      apply reducedPullback_hom_ext
      · rw [Category.assoc]
        change bwd ≫ toF1 ≫ s1 = r1 ≫ s1
        rw [reducedPullbackLift_fst, ← Category.assoc]
        rw [reducedPullbackLift_fst, reducedPullbackLift_fst]
      · rw [Category.assoc]
        change bwd ≫ toF1 ≫ s2 = r1 ≫ s2
        rw [reducedPullbackLift_snd]
        exact reducedPullbackLift_snd _ _ _ _ _
    · rw [Category.id_comp, Category.assoc]
      change bwd ≫ fwd ≫ r2 = r2
      have hf2 : fwd ≫ r2 = toF2 := reducedPullbackLift_snd _ _ _ _ _
      rw [hf2]
      apply reducedPullback_hom_ext
      · rw [Category.assoc]
        change bwd ≫ toF2 ≫ t1 = r2 ≫ t1
        rw [reducedPullbackLift_fst, ← Category.assoc]
        rw [reducedPullbackLift_fst, reducedPullbackLift_snd]
      · rw [Category.assoc]
        change bwd ≫ toF2 ≫ t2 = r2 ≫ t2
        rw [reducedPullbackLift_snd]
        exact (reducedPullbackLift_snd _ _ _ _ _).trans hrs
  · change fwd ≫ (r1 ≫ (s2 ≫ inv (affStr (ResField D.dim p) 0))) =
      p2 ≫ inv (affStr (ResField D.dim p) 0)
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

/-- The fibre of `Y` at a point `p` outside the image of `Y.map` is empty. -/
theorem fibre_isEmpty_of_not_mem (Y : RelVar D) (p : Aff k D.dim) (hp : p ∉ Set.range Y.map) :
    IsEmpty (Y.fibre p).Y.X := by
  refine ⟨fun z => hp ?_⟩
  refine ⟨reducedPullbackFst Y.map ((Aff k D.dim).fromSpecResidueField p) z, ?_⟩
  have h := congrArg (fun m => m z)
    (reducedPullback_condition Y.map ((Aff k D.dim).fromSpecResidueField p))
  change Y.map (reducedPullbackFst _ _ z) =
    (Aff k D.dim).fromSpecResidueField p (reducedPullbackSnd _ _ z) at h
  rw [Scheme.fromSpecResidueField_apply] at h
  exact h

/-- The fibre of a locally closed piece `D.pieceAdm e i` at a point `p` inside the piece is
isomorphic to the point `ConsSet.ptAdm κ(p) e` in `K0`. -/
theorem fibre_piece_cls_of_mem (i : D.partition.index) (p : Aff k D.dim)
    (hp : p ∈ D.partition.piece i) :
    K0.cls (⟨(D.pieceAdm e i).1.fibre p,
        RelVar.fibre_admissible _ (D.pieceAdm e i).2 p⟩ : Adm (ConsSet.pt (ResField D.dim p)) e) =
      K0.cls (ConsSet.ptAdm (ResField D.dim p) e) := by
  let Y := D.pieceAdm e i
  have hYimm : IsImmersion Y.1.map :=
    reducedLocallyClosedInclusion_isImmersion (D.partition.piece i) (D.partition.locallyClosed i)
  have hSndImm : IsImmersion (reducedPullbackSnd Y.1.map ((Aff k D.dim).fromSpecResidueField p)) := by
    unfold reducedPullbackSnd
    infer_instance
  let f : RelVar.Hom (Y.1.fibre p) (ConsSet.ptAdm (ResField D.dim p) e).1 :=
    { hom := (Y.1.fibre p).map
      over := Category.comp_id _
      phase := by
        change (((Y.1.fibre p).map).appTop).hom (0 : Γ(Aff (ResField D.dim p) 0, ⊤)) =
          ((reducedPullbackFst Y.1.map _).appTop).hom Y.1.phase
        have h0 : Y.1.phase = 0 := rfl
        simp [h0] }
  have hfImm : IsImmersion f.hom := by
    change IsImmersion
      (reducedPullbackSnd Y.1.map ((Aff k D.dim).fromSpecResidueField p) ≫
        inv (affStr (ResField D.dim p) 0))
    infer_instance
  have hfSurj : Function.Surjective f.hom := by
    rw [← Set.range_eq_univ]
    change Set.range (reducedPullbackSnd Y.1.map ((Aff k D.dim).fromSpecResidueField p) ≫
      inv (affStr (ResField D.dim p) 0)) = Set.univ
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, reducedPullbackSnd_range]
    have hpre : (Aff k D.dim).fromSpecResidueField p ⁻¹' Set.range Y.1.map = Set.univ := by
      ext s
      simp only [Set.mem_preimage, Scheme.fromSpecResidueField_apply, Set.mem_univ, iff_true]
      change p ∈ Set.range (reducedLocallyClosedInclusion (D.partition.piece i)
        (D.partition.locallyClosed i))
      rw [reducedLocallyClosedInclusion_range]
      exact hp
    rw [hpre, Set.image_univ, Set.range_eq_univ]
    intro x
    refine ⟨affStr (ResField D.dim p) 0 x, ?_⟩
    have h := congrArg (fun m => m x) (IsIso.hom_inv_id (affStr (ResField D.dim p) 0))
    exact h
  symm
  exact K0.cls_eq_of_immersion_surjective (ConsSet.ptAdm (ResField D.dim p) e)
    ⟨Y.1.fibre p, RelVar.fibre_admissible _ Y.2 p⟩ f hfSurj

end RelVar

end SpecializingHK.PaperIII.Section4
