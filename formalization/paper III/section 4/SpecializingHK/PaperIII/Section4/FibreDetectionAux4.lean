import SpecializingHK.PaperIII.Section4.Presentation
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Restriction to constructible subsets

Multiplication by the class of a constructible subset restricts a presentation to that
subset. The classes of the members of a finite constructible partition sum to the unit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] {D : ConsSet k} {e : Bool}

attribute [local instance] reducedLocallyClosedInclusion_isImmersion

private def baseSubset (D : ConsSet k) (S : Set (Aff k D.dim)) (hS : IsConstructible S) :
    ConsSet k :=
  ⟨D.dim, S, hS⟩

private def baseInclusion (D : ConsSet k) (S : Set (Aff k D.dim)) (hS : IsConstructible S)
    (hSD : S ⊆ D.carrier) : ConsSet.Hom (baseSubset D S hS) D :=
  ⟨𝟙 _, Category.id_comp _, hSD⟩

/-- The class over the base of a constructible subset with zero phase. -/
def K0.indicator (D : ConsSet k) (S : Set (Aff k D.dim)) (hS : IsConstructible S)
    (hSD : S ⊆ D.carrier) : K0 D e :=
  K0.consClass (baseInclusion D S hS hSD)

private def indicatorPiece (D : ConsSet k) (S : Set (Aff k D.dim)) (hS : IsConstructible S)
    (hSD : S ⊆ D.carrier) (i : (baseSubset D S hS).partition.index) : Adm D e :=
  ((baseSubset D S hS).pieceAdm e i).push (baseInclusion D S hS hSD)

private theorem indicator_eq_sum (D : ConsSet k) (S : Set (Aff k D.dim)) (hS : IsConstructible S)
    (hSD : S ⊆ D.carrier) :
    K0.indicator (e := e) D S hS hSD = ∑ i, K0.cls (indicatorPiece (e := e) D S hS hSD i) := by
  change K0.push (baseInclusion D S hS hSD) (∑ i, K0.cls ((baseSubset D S hS).pieceAdm e i)) = _
  simp only [map_sum, K0.push_cls, indicatorPiece]

namespace ConsPres

variable [CharZero k]

/-- Restrict a presentation to the points whose base lies in a constructible subset. -/
def cut (P : ConsPres D e) (S : Set (Aff k D.dim)) (hS : IsConstructible S) :
    ConsPres D e where
  N := P.N
  Z := P.Z ∩ affProj D.dim P.N ⁻¹' S
  isConstructible := P.isConstructible.inter ((affProj D.dim P.N).isConstructible_preimage hS)
  liesOver := fun x hx => P.liesOver x hx.1
  phase := P.phase
  phase_zero := P.phase_zero

private def partitionVar (P : ConsPres D e) (j : P.set.partition.index) : RelVar P.set :=
  P.set.pieceVar (P.set.partition.piece j) (P.set.partition.locallyClosed j)
    (P.set.partition_subset j)

omit [CharZero k] in
private theorem partitionVar_range (P : ConsPres D e) (j : P.set.partition.index) :
    Set.range (partitionVar P j).map = P.set.partition.piece j :=
  reducedLocallyClosedInclusion_range _ _

private def partitionPiece (P : ConsPres D e) (j : P.set.partition.index) : Adm D e :=
  Adm.push P.proj
    (⟨{ partitionVar P j with phase := (partitionVar P j).map.appTop.hom (polyPhase P.phase) },
    by
      by_cases he : e = false
      · right
        simp only [P.phase_zero he, polyPhase, map_zero]
      · exact Or.inl (Bool.eq_true_of_not_eq_false he)⟩ : Adm P.set e)

private theorem cls_eq_partition (P : ConsPres D e) :
    P.cls = ∑ j, K0.cls (partitionPiece P j) := by
  let f (j : P.set.partition.index) : (partitionPiece P j).1.Y.X ⟶ Aff k (D.dim + P.N) :=
    (partitionVar P j).map
  have hf (j) : IsImmersion (f j) := reducedLocallyClosedInclusion_isImmersion _ _
  have hr (j) : Set.range (f j) = P.set.partition.piece j := partitionVar_range P j
  exact @ConsPres.cls_eq_sum k _ _ e D P _ _ (partitionPiece P) f hf (fun _ => rfl) (fun _ => rfl)
    (fun j y => P.set.partition_subset j ((hr j).subset ⟨y, rfl⟩))
    (fun x => by
      simp only [hr]
      exact P.set.partition.partition x)

set_option maxHeartbeats 900000 in
/-- The class of a restricted presentation is the original class times the class of the subset. -/
theorem cls_cut (P : ConsPres D e) (S : Set (Aff k D.dim)) (hS : IsConstructible S)
    (hSD : S ⊆ D.carrier) :
    (P.cut S hS).cls = K0.indicator D S hS hSD * P.cls := by
  classical
  let T := baseSubset D S hS
  let I := T.partition.index × P.set.partition.index
  let B (i : T.partition.index) : Adm D e := indicatorPiece D S hS hSD i
  let A (p : I) : Adm D e := (B p.1).mul (partitionPiece P p.2)
  let g (p : I) : RelVar.Hom (A p).1 (partitionPiece P p.2).1 :=
    RelVar.prodPieceHom (B p.1).1 (partitionPiece P p.2).1 rfl
  let f (p : I) : (A p).1.Y.X ⟶ Aff k (D.dim + P.N) :=
    (g p).hom ≫ (partitionVar P p.2).map
  have hf (p : I) : IsImmersion (f p) := by
    have : IsImmersion (B p.1).1.map := by
      change IsImmersion ((T.pieceAdm e p.1).1.map ≫ 𝟙 _)
      rw [Category.comp_id]
      exact reducedLocallyClosedInclusion_isImmersion _ _
    exact @IsImmersion.comp _ _ _ (g p).hom (partitionVar P p.2).map
      (RelVar.prodPieceHom_isImmersion _ _ rfl) (reducedLocallyClosedInclusion_isImmersion _ _)
  have hmap (p : I) : f p ≫ (P.cut S hS).proj.hom = (A p).1.map := by
    change ((g p).hom ≫ (partitionVar P p.2).map) ≫ P.proj.hom = _
    rw [Category.assoc]
    exact (g p).over
  have hphase (p : I) : (f p).appTop.hom (polyPhase (P.cut S hS).phase) = (A p).1.phase := by
    change ((g p).hom ≫ (partitionVar P p.2).map).appTop.hom (polyPhase P.phase) = _
    rw [appTop_comp_apply]
    exact (g p).phase
  have hrange (p : I) : Set.range (f p) =
      affProj D.dim P.N ⁻¹' T.partition.piece p.1 ∩ P.set.partition.piece p.2 := by
    have hB : Set.range (B p.1).1.map = T.partition.piece p.1 := by
      change Set.range ((T.pieceAdm e p.1).1.map ≫ 𝟙 _) = _
      rw [Category.comp_id]
      exact reducedLocallyClosedInclusion_range _ _
    have hg : Set.range (g p).hom = (partitionPiece P p.2).1.map ⁻¹' Set.range (B p.1).1.map :=
      RelVar.prodPieceHom_range _ _ rfl
    change Set.range ((partitionVar P p.2).map ∘ (g p).hom) = _
    rw [Set.range_comp, hg, hB]
    change (partitionVar P p.2).map '' (((affProj D.dim P.N) ∘ (partitionVar P p.2).map)
      ⁻¹' T.partition.piece p.1) = _
    rw [Set.preimage_comp, Set.image_preimage_eq_inter_range, partitionVar_range]
  have hmem (p : I) (y : (A p).1.Y.X) : f p y ∈ (P.cut S hS).Z := by
    have hy : f p y ∈ Set.range (f p) := ⟨y, rfl⟩
    rw [hrange] at hy
    exact ⟨P.set.partition_subset _ hy.2, T.partition_subset _ hy.1⟩
  have hpart (x : Aff k (D.dim + P.N)) :
      x ∈ (P.cut S hS).Z ↔ ∃! p : I, x ∈ Set.range (f p) := by
    constructor
    · rintro ⟨hx, hs⟩
      obtain ⟨i, hi, hui⟩ := (T.partition.partition (affProj D.dim P.N x)).mp hs
      obtain ⟨j, hj, huj⟩ := (P.set.partition.partition x).mp hx
      refine ⟨(i, j), ?_, ?_⟩
      · change x ∈ Set.range (f (i, j))
        rw [hrange]
        exact ⟨hi, hj⟩
      · rintro ⟨i', j'⟩ hp
        rw [hrange] at hp
        exact Prod.ext (hui _ hp.1) (huj _ hp.2)
    · rintro ⟨p, ⟨y, rfl⟩, _⟩
      exact hmem p y
  rw [@ConsPres.cls_eq_sum k _ _ e D (P.cut S hS) I _ A f hf hmap hphase hmem hpart,
    indicator_eq_sum, cls_eq_partition]
  change (∑ p : I, K0.cls ((B p.1).mul (partitionPiece P p.2))) =
    (∑ i, K0.cls (B i)) * ∑ j, K0.cls (partitionPiece P j)
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, K0.cls_mul_cls]
  exact Fintype.sum_prod_type (fun p : I => K0.cls ((B p.1).mul (partitionPiece P p.2)))

end ConsPres

private theorem affProj_zero (m : ℕ) : affProj (k := k) m 0 = 𝟙 _ := by
  have h : (Fin.castAdd 0 : Fin m → Fin (m + 0)) = id := by
    funext i
    exact Fin.ext rfl
  unfold affProj
  rw [h, MvPolynomial.rename_id]
  exact Spec.map_id _

private theorem push_eq_id {ρ : ConsSet.Hom D D} (hρ : ρ.hom = 𝟙 _) :
    K0.push (e := e) ρ = AddMonoidHom.id (K0 D e) := by
  apply K0.hom_ext
  intro A
  rw [K0.push_cls, AddMonoidHom.id_apply]
  apply K0.cls_iso
  refine ⟨CategoryTheory.Iso.refl _, ?_, ?_⟩
  · change 𝟙 _ ≫ A.1.map = A.1.map ≫ ρ.hom
    rw [hρ, Category.id_comp, Category.comp_id]
  · change (𝟙 A.1.Y.X : A.1.Y.X ⟶ A.1.Y.X).appTop.hom A.1.phase = A.1.phase
    exact appTop_id_apply _

set_option maxHeartbeats 700000 in
/-- The classes of the members of a finite constructible partition sum to the unit. -/
theorem K0.sum_indicator [CharZero k] (D : ConsSet k) {ι : Type} [Fintype ι] (S : ι → Set (Aff k D.dim))
    (hS : ∀ i, IsConstructible (S i)) (hSD : ∀ i, S i ⊆ D.carrier)
    (hpart : ∀ x, x ∈ D.carrier ↔ ∃! i, x ∈ S i) :
    ∑ i, K0.indicator (e := e) D (S i) (hS i) (hSD i) = 1 := by
  let T (i : ι) := baseSubset D (S i) (hS i)
  let ι' := Σ i : ι, (T i).partition.index
  let C (p : ι') : Set (Aff k D.dim) := (T p.1).partition.piece p.2
  have hC (p : ι') : IsLocallyClosed (C p) := (T p.1).partition.locallyClosed p.2
  have hCD (p : ι') : C p ⊆ D.carrier :=
    ((T p.1).partition_subset p.2).trans (hSD p.1)
  have hCpart (x : Aff k D.dim) : x ∈ D.carrier ↔ ∃! p : ι', x ∈ C p := by
    constructor
    · intro hx
      obtain ⟨i, hi, hui⟩ := (hpart x).mp hx
      obtain ⟨j, hj, huj⟩ := ((T i).partition.partition x).mp hi
      refine ⟨⟨i, j⟩, hj, ?_⟩
      rintro ⟨i', j'⟩ hp
      have h : i' = i := hui i' ((T i').partition_subset j' hp)
      subst i'
      exact congrArg (Sigma.mk i) (huj j' hp)
    · rintro ⟨p, hp, _⟩
      exact hCD p hp
  let P : ConsPres D e :=
    ⟨0, D.carrier, D.isConstructible, fun x hx => by
      rw [affProj_zero]
      exact hx, 0, fun _ => rfl⟩
  have hproj : P.proj.hom = 𝟙 (Aff k D.dim) := affProj_zero D.dim
  have hcls : P.cls = 1 := by
    change K0.push P.proj (K0.phased P.set 0 (fun _ => rfl)) = 1
    rw [K0.phased_zero]
    exact DFunLike.congr_fun (push_eq_id (D := D) (e := e) hproj) (1 : K0 D e)
  let A (p : ι') := indicatorPiece (e := e) D (S p.1) (hS p.1) (hSD p.1) p.2
  let f (p : ι') : (A p).1.Y.X ⟶ Aff k (D.dim + P.N) :=
    reducedLocallyClosedInclusion (C p) (hC p)
  have hImmersion (p : ι') : IsImmersion (f p) := reducedLocallyClosedInclusion_isImmersion _ _
  have hf (p : ι') : Set.range (f p) = C p := reducedLocallyClosedInclusion_range _ _
  have hp : P.cls = ∑ p, K0.cls (A p) := by
    apply @ConsPres.cls_eq_sum k _ _ e D P ι' _ A f hImmersion
    · intro p
      change f p ≫ P.proj.hom = f p ≫ 𝟙 _
      rw [hproj]
      exact Category.comp_id (f p)
    · intro p
      change (f p).appTop.hom (polyPhase 0) = 0
      simp only [polyPhase, map_zero]
    · intro p y
      exact hCD p ((hf p).subset ⟨y, rfl⟩)
    · intro x
      simpa only [hf] using hCpart x
  calc
    _ = ∑ p, K0.cls (A p) := by
      simp only [indicator_eq_sum, A]
      exact (Fintype.sum_sigma (fun p : ι' => K0.cls (A p))).symm
    _ = 1 := hp.symm.trans hcls

end SpecializingHK.PaperIII.Section4
