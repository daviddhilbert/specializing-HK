import SpecializingHK.PaperIII.Section4.K0
import FubiniTheorems.Decomposition.LocallyClosedScissorAdditivity
import FubiniTheorems.Decomposition.InvariantConstructibleSubstrata
import FubiniTheorems.Decomposition.ReducedImmersionRangeProperties

/-!
# Paper III, Section 4: immersed partitions and constructible classes

* `K0.cls_immersed_partition`: if finitely many immersions of varieties over `D` into `X`
  (preserving the phases) have images that partition `X`, then `[X]` is the sum of the classes of
  the pieces. This uses only the defining relations (isomorphisms and closed/open scissors), by
  Noetherian induction.
* `ImmersedPresentation X S`: a finite family of immersions into `X` whose images partition the
  subset `S`; every constructible `S` has one, and its value `∑ [piece]` does not depend on it
  (common reduced refinements).
* `constructibleClass X S`: the class of a constructible subset `S` of a variety `X` over `D`,
  with the restricted phase. This gives the classes `[Z]` of constructible sets in Lemma 4.1 (1)
  and the coefficient loci.

This generalizes the non-equivariant part of the corresponding constructions over `ℂ` in the
pinned Fubini-theorems library to any field and to varieties with phases over a constructible
set.

Source notice: parts of this file are adapted, and generalized from `ℂ` to arbitrary fields, from the
Fubini-theorems library (pinned in `lake-manifest.json`), modules `FubiniTheorems.Corollaries.VarietySubsetScissors`, `VarietySubsetObjects` and
`VarietyCommonRefinements`, and `FubiniTheorems.Decomposition.ConstructibleVarietyClasses` and
`ConstructibleClassScissors`.
That library is distributed under the MIT License, Copyright (c) 2026 Yimu Yin; the permission notice
is in its `LICENSE` file.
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
  reducedPullback_isReduced
  schemeReductionMap_isClosedImmersion

namespace RelVar

/-- The identity morphism on a variety over `D`. -/
def Hom.id (Y : RelVar D) : Hom Y Y where
  hom := 𝟙 Y.Y.X
  over := Category.id_comp _
  phase := by simp

/-- The identity morphism on a variety over `D` is an immersion. -/
instance Hom.id_isImmersion (Y : RelVar D) : IsImmersion (Hom.id Y).hom := by
  unfold Hom.id
  infer_instance

/-- Composition of morphisms of varieties over `D`. -/
def Hom.comp {X Y Z : RelVar D} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  hom := f.hom ≫ g.hom
  over := by rw [Category.assoc, g.over, f.over]
  phase := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, g.phase, f.phase]

/-- Forget invertibility of an isomorphism of varieties over `D`. -/
def Iso.toHom {Y Y' : RelVar D} (f : Iso Y Y') : Hom Y Y' where
  hom := f.iso.hom
  over := f.over
  phase := f.phase

/-- The restriction of a phase along an immersion keeps admissibility. -/
theorem ofImmersion_admissible (Y : RelVar D) (hY : e = true ∨ Y.phase = 0) {Z : Scheme.{0}}
    [IsReduced Z] (f : Z ⟶ Y.Y.X) [IsImmersion f] : e = true ∨ (Y.ofImmersion f).phase = 0 := by
  rcases hY with h | h
  · exact Or.inl h
  · exact Or.inr (by simp [ofImmersion, h])

/-- The variety over `D` on a locally closed subset `S` of a variety `Y` over `D` (the reduced
induced subscheme, with the restricted map and phase). -/
def subset (Y : RelVar D) (S : Set Y.Y.X) (hS : IsLocallyClosed S) : RelVar D :=
  Y.ofImmersion (reducedLocallyClosedInclusion S hS)

/-- The inclusion of `Y.subset S` into `Y`. -/
def subsetHom (Y : RelVar D) (S : Set Y.Y.X) (hS : IsLocallyClosed S) : Hom (Y.subset S hS) Y :=
  Y.ofImmersionHom (reducedLocallyClosedInclusion S hS)

instance (Y : RelVar D) (S : Set Y.Y.X) (hS : IsLocallyClosed S) :
    IsImmersion (Y.subsetHom S hS).hom := by
  exact reducedLocallyClosedInclusion_isImmersion S hS

theorem subsetHom_range (Y : RelVar D) (S : Set Y.Y.X) (hS : IsLocallyClosed S) :
    Set.range (Y.subsetHom S hS).hom = S := by
  exact reducedLocallyClosedInclusion_range S hS

/-- Two immersions of varieties over `D` into the same ambient variety with equal images induce an
isomorphism of varieties over `D`. -/
def immersedIso {X Y Z : RelVar D} (f : Hom Y X) (g : Hom Z X)
    [IsImmersion f.hom] [IsImmersion g.hom] (h : Set.range f.hom = Set.range g.hom) :
    Iso Y Z where
  iso := reducedImmersionIso f.hom g.hom h
  over := by rw [← g.over, ← Category.assoc, reducedImmersionIso_fac, f.over]
  phase := by
    rw [← g.phase, ← f.phase]
    have hfac := congrArg (fun m : Y.Y.X ⟶ X.Y.X => (m.appTop).hom X.phase)
      (reducedImmersionIso_fac f.hom g.hom h)
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using hfac

/-- The inclusion morphism between two locally closed subvarieties `A ⊆ B` of `X`. -/
def subsetMorphism (X : RelVar D) {A B : Set X.Y.X}
    (hA : IsLocallyClosed A) (hB : IsLocallyClosed B) (hAB : A ⊆ B) :
    Hom (X.subset A hA) (X.subset B hB) := by
  let f := X.subsetHom A hA
  let g := X.subsetHom B hB
  let L := reducedImmersionLift g.hom f.hom (by
    rw [subsetHom_range, subsetHom_range]
    exact hAB)
  have hL : L ≫ g.hom = f.hom := reducedImmersionLift_fac _ _ _
  exact {
    hom := L
    over := by rw [← g.over, ← Category.assoc, hL, f.over]
    phase := by
      rw [← g.phase, ← f.phase]
      have hfac := congrArg (fun m : (X.subset A hA).Y.X ⟶ X.Y.X => (m.appTop).hom X.phase) hL
      simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using hfac }

/-- The inclusion `A ⊆ B` commutes with the ambient inclusions into `X`. -/
theorem subsetMorphism_fac (X : RelVar D) {A B : Set X.Y.X}
    (hA : IsLocallyClosed A) (hB : IsLocallyClosed B) (hAB : A ⊆ B) :
    (X.subsetMorphism hA hB hAB).hom ≫ (X.subsetHom B hB).hom = (X.subsetHom A hA).hom :=
  reducedImmersionLift_fac (X.subsetHom B hB).hom (X.subsetHom A hA).hom (by
    rw [subsetHom_range, subsetHom_range]
    exact hAB)

/-- The image of the inclusion `A ⊆ B` in `X.subset B` is the preimage of `A`. -/
theorem subsetMorphism_range (X : RelVar D) {A B : Set X.Y.X}
    (hA : IsLocallyClosed A) (hB : IsLocallyClosed B) (hAB : A ⊆ B) :
    Set.range (X.subsetMorphism hA hB hAB).hom = (X.subsetHom B hB).hom ⁻¹' A := by
  let f := X.subsetMorphism hA hB hAB
  let i := X.subsetHom A hA
  let j := X.subsetHom B hB
  have hfi : f.hom ≫ j.hom = i.hom := X.subsetMorphism_fac hA hB hAB
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    have he := congrArg (fun m => m a) hfi
    change j.hom (f.hom a) = i.hom a at he
    change j.hom (f.hom a) ∈ A
    rw [he]
    exact (X.subsetHom_range A hA).subset ⟨a, rfl⟩
  · intro hb
    change j.hom b ∈ A at hb
    obtain ⟨a, ha⟩ := (X.subsetHom_range A hA).superset hb
    refine ⟨a, j.hom.isEmbedding.injective ?_⟩
    have he := congrArg (fun m => m a) hfi
    exact he.trans ha

/-- The inclusion between two locally closed subvarieties is an immersion. -/
theorem subsetMorphism_immersion (X : RelVar D) {A B : Set X.Y.X}
    (hA : IsLocallyClosed A) (hB : IsLocallyClosed B) (hAB : A ⊆ B) :
    IsImmersion (X.subsetMorphism hA hB hAB).hom := by
  have hcomp : IsImmersion ((X.subsetMorphism hA hB hAB).hom ≫ (X.subsetHom B hB).hom) := by
    rw [subsetMorphism_fac]
    infer_instance
  exact IsImmersion.of_comp _ (X.subsetHom B hB).hom

end RelVar

/-- The admissible generator of a locally closed subset of an admissible generator. -/
def Adm.subset (Y : Adm D e) (S : Set Y.1.Y.X) (hS : IsLocallyClosed S) : Adm D e :=
  ⟨Y.1.subset S hS, RelVar.ofImmersion_admissible Y.1 Y.2 (reducedLocallyClosedInclusion S hS)⟩

namespace K0

/-- Two immersions of admissible varieties into the same ambient variety with equal images
define equal classes in `K0 D e`. -/
theorem cls_immersed_eq {X Y Z : Adm D e} (f : RelVar.Hom Y.1 X.1) (g : RelVar.Hom Z.1 X.1)
    [IsImmersion f.hom] [IsImmersion g.hom] (h : Set.range f.hom = Set.range g.hom) :
    cls Y = cls Z :=
  cls_iso Y Z (RelVar.immersedIso f g h)

/-- The class of a subset of `X` in `K0 D e`, equal to `[X.subset S]` when `S` is locally closed
and `0` otherwise. -/
private def subsetClass (X : Adm D e) (S : Set X.1.Y.X) : K0 D e := by
  classical
  exact if h : IsLocallyClosed S then cls (X.subset S h) else 0

private theorem subsetClass_of_locallyClosed (X : Adm D e) (S : Set X.1.Y.X)
    (hS : IsLocallyClosed S) : subsetClass X S = cls (X.subset S hS) := by
  simp [subsetClass, hS]

private theorem subsetClass_empty (X : Adm D e) : subsetClass X ∅ = 0 := by
  rw [subsetClass_of_locallyClosed X ∅ isClosed_empty.isLocallyClosed]
  apply cls_empty
  refine ⟨fun x => ?_⟩
  exact (X.1.subsetHom_range ∅ isClosed_empty.isLocallyClosed).subset ⟨x, rfl⟩

private theorem subsetClass_univ (X : Adm D e) : subsetClass X Set.univ = cls X := by
  rw [subsetClass_of_locallyClosed X Set.univ isClosed_univ.isLocallyClosed]
  exact cls_immersed_eq (X.1.subsetHom Set.univ isClosed_univ.isLocallyClosed) (RelVar.Hom.id X.1)
    (by
      change Set.range (X.1.subsetHom Set.univ isClosed_univ.isLocallyClosed).hom =
        Set.range (𝟙 X.1.Y.X)
      rw [RelVar.subsetHom_range]
      exact Set.range_id.symm)

private theorem subsetClass_split (X : Adm D e) (S Z : Set X.1.Y.X)
    (hS : IsLocallyClosed S) (hZ : IsClosed Z) :
    subsetClass X S = subsetClass X (S ∩ Z) + subsetClass X (S \ Z) := by
  have hC : IsLocallyClosed (S ∩ Z) := hS.inter hZ.isLocallyClosed
  have hU : IsLocallyClosed (S \ Z) := hS.inter hZ.isOpen_compl.isLocallyClosed
  let i := X.1.subsetMorphism hC hS Set.inter_subset_left
  let j := X.1.subsetMorphism hU hS Set.sdiff_subset
  let b := (X.1.subsetHom S hS).hom
  have : IsImmersion i.hom := X.1.subsetMorphism_immersion hC hS Set.inter_subset_left
  have : IsImmersion j.hom := X.1.subsetMorphism_immersion hU hS Set.sdiff_subset
  have hrC : Set.range i.hom = b ⁻¹' Z := by
    rw [RelVar.subsetMorphism_range]
    ext x
    have hx : b x ∈ S := (X.1.subsetHom_range S hS).subset ⟨x, rfl⟩
    exact and_iff_right hx
  have hrU : Set.range j.hom = b ⁻¹' Zᶜ := by
    rw [RelVar.subsetMorphism_range]
    ext x
    have hx : b x ∈ S := (X.1.subsetHom_range S hS).subset ⟨x, rfl⟩
    exact and_iff_right hx
  have hc : IsClosedImmersion i.hom := reduced_immersion_closed_of_range i.hom (by
    rw [hrC]
    exact hZ.preimage b.continuous)
  have hu : IsOpenImmersion j.hom := reduced_immersion_open_of_range j.hom (by
    rw [hrU]
    exact hZ.isOpen_compl.preimage b.continuous)
  have hcompl : Set.range j.hom = (Set.range i.hom)ᶜ := by
    rw [hrU, hrC]
    rfl
  rw [subsetClass_of_locallyClosed X S hS,
    subsetClass_of_locallyClosed X (S ∩ Z) hC,
    subsetClass_of_locallyClosed X (S \ Z) hU]
  exact cls_scissor (X.subset S hS) (X.subset (S ∩ Z) hC) (X.subset (S \ Z) hU)
    ⟨i, j, hc, hu, hcompl⟩

private def geometricScissorFunction (X : Adm D e) :
    LocallyClosedScissorFunction X.1.Y.X (K0 D e) where
  admissible := fun _ => True
  empty_admissible := trivial
  inter_admissible := fun _ _ => trivial
  sdiff_admissible := fun _ _ => trivial
  closure_admissible := fun _ => trivial
  value := subsetClass X
  empty := subsetClass_empty X
  split := fun S Z hS _ hZ _ => subsetClass_split X S Z hS hZ

private theorem subsetClass_finite_partition (X : Adm D e) {ι : Type*} [Fintype ι]
    (P : ι → Set X.1.Y.X) (hP : ∀ i, IsLocallyClosed (P i))
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hcov : ∀ x : X.1.Y.X, ∃ i, x ∈ P i) :
    cls X = ∑ i, subsetClass X (P i) := by
  classical
  rw [← subsetClass_univ X]
  exact finite_locallyClosed_scissor_partition (geometricScissorFunction X) Finset.univ Set.univ P
    isClosed_univ.isLocallyClosed trivial
    (fun i _ => hP i) (fun _ _ => trivial) (fun _ _ => Set.subset_univ _)
    (fun i _ j _ hne => hdisj hne) (fun x _ => by
      obtain ⟨i, hi⟩ := hcov x
      exact ⟨i, Finset.mem_univ i, hi⟩)

private theorem cls_eq_subsetClass {X Y : Adm D e} (f : RelVar.Hom Y.1 X.1)
    [IsImmersion f.hom] : cls Y = subsetClass X (Set.range f.hom) := by
  have hS : IsLocallyClosed (Set.range f.hom) := f.hom.isLocallyClosed_range
  rw [subsetClass_of_locallyClosed X (Set.range f.hom) hS]
  exact cls_immersed_eq f (X.1.subsetHom (Set.range f.hom) hS)
    (X.1.subsetHom_range (Set.range f.hom) hS).symm

/-- **Scissors for immersed partitions.** If finitely many immersions `P i → X` over `D`, preserving
the phases, have images that partition `X`, then `[X] = ∑ [P i]` in `K0 D e`. -/
theorem cls_immersed_partition (X : Adm D e) {ι : Type} [Fintype ι] (P : ι → Adm D e)
    (f : ∀ i, RelVar.Hom (P i).1 X.1) [∀ i, IsImmersion (f i).hom]
    (hpart : ∀ x, ∃! i, x ∈ Set.range (f i).hom) :
    cls X = ∑ i, cls (P i) := by
  have hp := subsetClass_finite_partition X (fun i => Set.range (f i).hom)
    (fun i => (f i).hom.isLocallyClosed_range)
    (by
      intro i j hne
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      obtain ⟨k, _, huniq⟩ := hpart x
      exact hne ((huniq i hxi).trans (huniq j hxj).symm))
    (fun x => let ⟨i, hi, _⟩ := hpart x; ⟨i, hi⟩)
  rw [hp]
  apply Finset.sum_congr rfl
  intro i _
  exact (cls_eq_subsetClass (f i)).symm

/-- An immersion over `D` that is surjective (on points) is an equality of classes. -/
theorem cls_eq_of_immersion_surjective (X Y : Adm D e) (f : RelVar.Hom Y.1 X.1)
    [IsImmersion f.hom] (hf : Function.Surjective f.hom) : cls X = cls Y := by
  exact cls_immersed_eq (RelVar.Hom.id X.1) f (by
    change Set.range (𝟙 X.1.Y.X) = Set.range f.hom
    rw [Set.range_eq_univ.mpr hf]
    exact Set.range_id)

end K0

/-- An **immersed presentation** of a subset `S` of a variety `X` over `D`: finitely many varieties
over `D` with immersions into `X` over `D`, preserving the phases, whose images lie in `S` and
partition it. -/
structure ImmersedPresentation (X : Adm D e) (S : Set X.1.Y.X) where
  /-- the index type -/
  index : Type
  [fintype : Fintype index]
  /-- the pieces -/
  piece : index → Adm D e
  /-- the immersions -/
  inclusion : ∀ i, RelVar.Hom (piece i).1 X.1
  immersion : ∀ i, IsImmersion (inclusion i).hom
  contained : ∀ i, Set.range (inclusion i).hom ⊆ S
  partition : ∀ x, x ∈ S ↔ ∃! i, x ∈ Set.range (inclusion i).hom

attribute [instance] ImmersedPresentation.fintype

namespace ImmersedPresentation

variable {X : Adm D e} {S : Set X.1.Y.X}

private theorem reducedPullbackFst_immersion {Y Z : Adm D e}
    (f : RelVar.Hom Y.1 X.1) (g : RelVar.Hom Z.1 X.1) [IsImmersion g.hom] :
    IsImmersion (reducedPullbackFst f.hom g.hom) := by
  unfold reducedPullbackFst
  infer_instance

private theorem reducedPullbackSnd_immersion {Y Z : Adm D e}
    (f : RelVar.Hom Y.1 X.1) (g : RelVar.Hom Z.1 X.1) [IsImmersion f.hom] :
    IsImmersion (reducedPullbackSnd f.hom g.hom) := by
  unfold reducedPullbackSnd
  infer_instance

attribute [local instance] reducedPullbackFst_immersion reducedPullbackSnd_immersion

/-- The reduced fibre product of two immersed pieces over `X`, as an admissible variety over `D`. -/
private def commonObj {Y Z : Adm D e} (f : RelVar.Hom Y.1 X.1) (g : RelVar.Hom Z.1 X.1)
    [IsImmersion g.hom] : Adm D e :=
  ⟨Y.1.ofImmersion (reducedPullbackFst f.hom g.hom),
    RelVar.ofImmersion_admissible Y.1 Y.2 (reducedPullbackFst f.hom g.hom)⟩

/-- The projection from the common refinement to the first piece. -/
private def commonLeft {Y Z : Adm D e} (f : RelVar.Hom Y.1 X.1) (g : RelVar.Hom Z.1 X.1)
    [IsImmersion g.hom] : RelVar.Hom (commonObj f g).1 Y.1 :=
  Y.1.ofImmersionHom (reducedPullbackFst f.hom g.hom)

/-- The projection from the common refinement to the second piece. -/
private def commonRight {Y Z : Adm D e} (f : RelVar.Hom Y.1 X.1) (g : RelVar.Hom Z.1 X.1)
    [IsImmersion g.hom] : RelVar.Hom (commonObj f g).1 Z.1 where
  hom := reducedPullbackSnd f.hom g.hom
  over := by
    change reducedPullbackSnd f.hom g.hom ≫ Z.1.map = reducedPullbackFst f.hom g.hom ≫ Y.1.map
    rw [← g.over, ← f.over, ← Category.assoc, ← Category.assoc, reducedPullback_condition]
  phase := by
    change ((reducedPullbackSnd f.hom g.hom).appTop).hom Z.1.phase =
      ((reducedPullbackFst f.hom g.hom).appTop).hom Y.1.phase
    rw [← g.phase, ← f.phase]
    have h := congrArg
      (fun m : reducedPullback f.hom g.hom ⟶ X.1.Y.X => (m.appTop).hom X.1.phase)
      (reducedPullback_condition f.hom g.hom)
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using h.symm

/-- The value `∑ [piece]` of a presentation. -/
def value (c : ImmersedPresentation X S) : K0 D e := ∑ i, K0.cls (c.piece i)

/-- The value does not depend on the presentation. -/
theorem value_eq (c d : ImmersedPresentation X S) : c.value = d.value := by
  have (i : c.index) : IsImmersion (c.inclusion i).hom := c.immersion i
  have (j : d.index) : IsImmersion (d.inclusion j).hom := d.immersion j
  let P := fun i j => commonObj (c.inclusion i) (d.inclusion j)
  have hc (i : c.index) : K0.cls (c.piece i) = ∑ j, K0.cls (P i j) := by
    have (j : d.index) : IsImmersion (commonLeft (c.inclusion i) (d.inclusion j)).hom :=
      reducedPullbackFst_immersion _ _
    apply K0.cls_immersed_partition (c.piece i) (P i)
      (fun j => commonLeft (c.inclusion i) (d.inclusion j))
    intro x
    have hxS := c.contained i (Set.mem_range_self x)
    have hp := (d.partition ((c.inclusion i).hom x)).mp hxS
    have he (j : d.index) :
        x ∈ Set.range (commonLeft (c.inclusion i) (d.inclusion j)).hom ↔
          (c.inclusion i).hom x ∈ Set.range (d.inclusion j).hom := by
      change x ∈ Set.range (reducedPullbackFst (c.inclusion i).hom (d.inclusion j).hom) ↔ _
      rw [reducedPullbackFst_range]
      rfl
    obtain ⟨j, hj, huniq⟩ := hp
    exact ⟨j, (he j).mpr hj, fun k hk => huniq k ((he k).mp hk)⟩
  have hd (j : d.index) : K0.cls (d.piece j) = ∑ i, K0.cls (P i j) := by
    have (i : c.index) : IsImmersion (commonRight (c.inclusion i) (d.inclusion j)).hom :=
      reducedPullbackSnd_immersion _ _
    apply K0.cls_immersed_partition (d.piece j) (fun i => P i j)
      (fun i => commonRight (c.inclusion i) (d.inclusion j))
    intro y
    have hyS := d.contained j (Set.mem_range_self y)
    have hp := (c.partition ((d.inclusion j).hom y)).mp hyS
    have he (i : c.index) :
        y ∈ Set.range (commonRight (c.inclusion i) (d.inclusion j)).hom ↔
          (d.inclusion j).hom y ∈ Set.range (c.inclusion i).hom := by
      change y ∈ Set.range (reducedPullbackSnd (c.inclusion i).hom (d.inclusion j).hom) ↔ _
      rw [reducedPullbackSnd_range]
      rfl
    obtain ⟨i, hi, huniq⟩ := hp
    exact ⟨i, (he i).mpr hi, fun k hk => huniq k ((he k).mp hk)⟩
  change (∑ i, K0.cls (c.piece i)) = ∑ j, K0.cls (d.piece j)
  simp_rw [hc, hd]
  exact Finset.sum_comm

/-- Every constructible subset of a variety over `D` has an immersed presentation (by
locally closed pieces). -/
theorem nonempty (S : Set X.1.Y.X) (hS : IsConstructible S) :
    Nonempty (ImmersedPresentation X S) := by
  let ρ : PUnit →* (X.1.Y.X ≃ₜ X.1.Y.X) := 1
  obtain ⟨n, T, hT, hTS, _, hpart, _⟩ := finite_invariant_constructible_substrata
    ρ S hS (fun _ _ => Iff.rfl) (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
  refine ⟨{
    index := Fin n
    fintype := inferInstance
    piece := fun i => X.subset (T i) (hT i)
    inclusion := fun i => X.1.subsetHom (T i) (hT i)
    immersion := fun i => inferInstance
    contained := fun i => (X.1.subsetHom_range (T i) (hT i)).subset.trans (hTS i)
    partition := fun x =>
      (hpart x).trans <| existsUnique_congr fun i =>
        ⟨fun h => (X.1.subsetHom_range (T i) (hT i)).superset h,
         fun h => (X.1.subsetHom_range (T i) (hT i)).subset h⟩ }⟩

/-- The one-piece presentation of the image of an immersion into `X`. -/
def singleton {Y : Adm D e} (f : RelVar.Hom Y.1 X.1) [IsImmersion f.hom] :
    ImmersedPresentation X (Set.range f.hom) where
  index := PUnit
  fintype := inferInstance
  piece := fun _ => Y
  inclusion := fun _ => f
  immersion := fun _ => inferInstance
  contained := fun _ => Set.Subset.refl _
  partition := fun _ => by
    constructor
    · intro hx
      exact ⟨PUnit.unit, hx, fun _ _ => Subsingleton.elim _ _⟩
    · rintro ⟨_, hx, _⟩
      exact hx

/-- The empty presentation of `∅ ⊆ X`. -/
def empty (X : Adm D e) : ImmersedPresentation X ∅ where
  index := Fin 0
  fintype := inferInstance
  piece := Fin.elim0
  inclusion := fun i => Fin.elim0 i
  immersion := fun i => Fin.elim0 i
  contained := fun i => Fin.elim0 i
  partition := fun _ => by simp

/-- The disjoint union of two presentations of disjoint subsets `S, T ⊆ X`. -/
def append {S T : Set X.1.Y.X} (c : ImmersedPresentation X S) (d : ImmersedPresentation X T)
    (hST : Disjoint S T) : ImmersedPresentation X (S ∪ T) where
  index := c.index ⊕ d.index
  fintype := inferInstance
  piece := Sum.elim c.piece d.piece
  inclusion := fun j => Sum.casesOn j c.inclusion d.inclusion
  immersion := fun j => by
    cases j with
    | inl i => exact c.immersion i
    | inr i => exact d.immersion i
  contained := fun j => by
    cases j with
    | inl i => exact (c.contained i).trans Set.subset_union_left
    | inr i => exact (d.contained i).trans Set.subset_union_right
  partition := fun x => by
    constructor
    · rintro (hx | hx)
      · obtain ⟨i, hi, huniq⟩ := (c.partition x).mp hx
        refine ⟨Sum.inl i, hi, ?_⟩
        intro j hj
        cases j with
        | inl j => exact congrArg Sum.inl (huniq j hj)
        | inr j => exact False.elim (Set.disjoint_left.mp hST hx (d.contained j hj))
      · obtain ⟨i, hi, huniq⟩ := (d.partition x).mp hx
        refine ⟨Sum.inr i, hi, ?_⟩
        intro j hj
        cases j with
        | inl j => exact False.elim (Set.disjoint_left.mp hST (c.contained j hj) hx)
        | inr j => exact congrArg Sum.inr (huniq j hj)
    · rintro ⟨j, hj, _⟩
      cases j with
      | inl i => exact Or.inl (c.contained i hj)
      | inr i => exact Or.inr (d.contained i hj)

/-- Transport a presentation of `S ⊆ X` along an isomorphism `f : X ≅ X'` over `D`. -/
def mapIso {X' : Adm D e} (f : RelVar.Iso X.1 X'.1) (c : ImmersedPresentation X S) :
    ImmersedPresentation X' (f.iso.hom '' S) where
  index := c.index
  fintype := c.fintype
  piece := c.piece
  inclusion := fun i => (c.inclusion i).comp f.toHom
  immersion := fun i => by
    have : IsImmersion (c.inclusion i).hom := c.immersion i
    change IsImmersion ((c.inclusion i).hom ≫ f.iso.hom)
    infer_instance
  contained := fun i => by
    change Set.range ((c.inclusion i).hom ≫ f.iso.hom) ⊆ f.iso.hom '' S
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact Set.image_mono (c.contained i)
  partition := fun x' => by
    have hinv_hom : ∀ y', f.iso.hom (f.iso.inv y') = y' := fun y' => by
      have h := congrArg (fun m => m y') f.iso.inv_hom_id
      exact h
    have hhom_inv : ∀ y, f.iso.inv (f.iso.hom y) = y := fun y => by
      have h := congrArg (fun m => m y) f.iso.hom_inv_id
      exact h
    have himg : ∀ (A : Set X.1.Y.X), x' ∈ f.iso.hom '' A ↔ f.iso.inv x' ∈ A := fun A => by
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [hhom_inv]
      · intro hx
        exact ⟨f.iso.inv x', hx, hinv_hom x'⟩
    have hrange (i : c.index) :
        Set.range ((c.inclusion i).comp f.toHom).hom = f.iso.hom '' Set.range (c.inclusion i).hom := by
      change Set.range ((c.inclusion i).hom ≫ f.iso.hom) = _
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    simp_rw [hrange, himg]
    exact c.partition (f.iso.inv x')

end ImmersedPresentation

/-- The **class of a constructible subset** `S` of a variety `X` over `D`, with the restricted
phase: the value of any immersed presentation of `S`. -/
def constructibleClass (X : Adm D e) (S : Set X.1.Y.X) (hS : IsConstructible S) : K0 D e :=
  (Classical.choice (ImmersedPresentation.nonempty S hS)).value

theorem constructibleClass_eq_value (X : Adm D e) (S : Set X.1.Y.X) (hS : IsConstructible S)
    (c : ImmersedPresentation X S) : constructibleClass X S hS = c.value :=
  ImmersedPresentation.value_eq _ c

theorem constructibleClass_univ (X : Adm D e) :
    constructibleClass X Set.univ IsConstructible.univ = K0.cls X := by
  let c : ImmersedPresentation X Set.univ :=
    { index := PUnit
      fintype := inferInstance
      piece := fun _ => X
      inclusion := fun _ => RelVar.Hom.id X.1
      immersion := fun _ => inferInstance
      contained := fun _ => Set.subset_univ _
      partition := fun x => by
        simp only [RelVar.Hom.id, Set.mem_univ, true_iff]
        refine ⟨PUnit.unit, ⟨x, rfl⟩, fun _ _ => Subsingleton.elim _ _⟩ }
  rw [constructibleClass_eq_value X Set.univ IsConstructible.univ c]
  simp [ImmersedPresentation.value, c]

theorem constructibleClass_empty (X : Adm D e) :
    constructibleClass X ∅ IsConstructible.empty = 0 := by
  rw [constructibleClass_eq_value X ∅ IsConstructible.empty (ImmersedPresentation.empty X)]
  simp [ImmersedPresentation.value, ImmersedPresentation.empty]

/-- Additivity on disjoint constructible subsets. -/
theorem constructibleClass_union (X : Adm D e) (S T : Set X.1.Y.X) (hS : IsConstructible S)
    (hT : IsConstructible T) (hST : Disjoint S T) :
    constructibleClass X (S ∪ T) (hS.union hT) =
      constructibleClass X S hS + constructibleClass X T hT := by
  let c := Classical.choice (ImmersedPresentation.nonempty (X := X) S hS)
  let d := Classical.choice (ImmersedPresentation.nonempty (X := X) T hT)
  rw [constructibleClass_eq_value X (S ∪ T) (hS.union hT) (c.append d hST),
    constructibleClass_eq_value X S hS c, constructibleClass_eq_value X T hT d]
  change (∑ j : c.index ⊕ d.index, K0.cls (Sum.elim c.piece d.piece j)) = _
  exact Fintype.sum_sum_type _

/-- The class of the image of an immersion over `D` is the class of the source. -/
theorem constructibleClass_range (X Y : Adm D e) (f : RelVar.Hom Y.1 X.1) [IsImmersion f.hom]
    (h : IsConstructible (Set.range f.hom)) :
    constructibleClass X (Set.range f.hom) h = K0.cls Y := by
  rw [constructibleClass_eq_value X (Set.range f.hom) h (ImmersedPresentation.singleton f)]
  simp [ImmersedPresentation.value, ImmersedPresentation.singleton]

/-- The class of a locally closed subset is the class of the reduced induced subvariety. -/
theorem constructibleClass_locallyClosed (X : Adm D e) (S : Set X.1.Y.X)
    (hS : IsLocallyClosed S) (hS' : IsConstructible S) :
    constructibleClass X S hS' = K0.cls (X.subset S hS) := by
  have hr : Set.range (X.1.subsetHom S hS).hom = S := X.1.subsetHom_range S hS
  let c : ImmersedPresentation X S :=
    { index := PUnit
      fintype := inferInstance
      piece := fun _ => X.subset S hS
      inclusion := fun _ => X.1.subsetHom S hS
      immersion := fun _ => inferInstance
      contained := fun _ => hr.subset
      partition := fun x => by
        constructor
        · intro hx
          exact ⟨PUnit.unit, hr.superset hx, fun _ _ => Subsingleton.elim _ _⟩
        · rintro ⟨_, hx, _⟩
          exact hr.subset hx }
  rw [constructibleClass_eq_value X S hS' c]
  simp [ImmersedPresentation.value, c]

/-- Transport along an isomorphism over `D`. -/
theorem constructibleClass_iso (X X' : Adm D e) (f : RelVar.Iso X.1 X'.1) (S : Set X.1.Y.X)
    (hS : IsConstructible S) (hS' : IsConstructible (f.iso.hom '' S)) :
    constructibleClass X S hS = constructibleClass X' (f.iso.hom '' S) hS' := by
  let c := Classical.choice (ImmersedPresentation.nonempty (X := X) S hS)
  rw [constructibleClass_eq_value X S hS c,
    constructibleClass_eq_value X' (f.iso.hom '' S) hS' (c.mapIso f)]
  rfl

end SpecializingHK.PaperIII.Section4
