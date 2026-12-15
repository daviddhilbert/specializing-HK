import SpecializingHK.PaperIII.Section4.FibreDetection
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Auxiliary scheme and Grothendieck-ring lemmas for `RelClass`

* `cardinal_algebraicClosure_le`: for a field `F` of characteristic zero, `|F^a| ≤ |F|`.
* `residueCoordinate_eq_Γevaluation`: `residueCoordinate p f` agrees with evaluation via
  `ΓSpecIso.inv` and `Γevaluation p`.
* `K0.consClass_empty`, `K0.pi_consClass`, `K0.consClass_closedImmersion_image`,
  `K0.consClass_cylinder`: invariance of constructible classes under empty sets, push-forward to
  the point, closed immersions of ambient affine spaces, and taking affine cylinders (`× 𝔸^r`).
* `K0.pull_consClass_renameMap`: pull-back of `[Z → 𝔸^m]` along a coordinate renaming
  `𝔸^{m'} → 𝔸^m` is the class of the preimage constructible set over `𝔸^{m'}`.
* `K0.fibre_consClass_proj`: fibre at a scheme point `p` of `[Z → 𝔸^m]` is the class of the
  corresponding fibre constructible set over `κ(p)`, characterized by its points over an
  algebraically closed extension of `κ(p)`.
* `KR` helpers: `KR.push_mul_L`, `KR.pi_mul_L`, `KR.ι_L_pow`, `KR.L_zero_eq_one`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Polynomial TensorProduct
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] reducedLocallyClosedScheme_isReduced
  reducedLocallyClosedInclusion_isImmersion
  reducedPullback_isReduced
  schemeReductionMap_isClosedImmersion

/-! ### Cardinality of the algebraic closure -/

/-- For a field `F` of characteristic zero, the algebraic closure has cardinality at most `|F|`. -/
theorem cardinal_algebraicClosure_le (F : Type) [Field F] [CharZero F] :
    Cardinal.mk (AlgebraicClosure F) ≤ Cardinal.mk F := by
  have h1 : Cardinal.mk (AlgebraicClosure F) ≤ max (Cardinal.mk F) Cardinal.aleph0 :=
    Algebra.IsAlgebraic.cardinalMk_le_max F (AlgebraicClosure F)
  have h2 : Cardinal.aleph0 ≤ Cardinal.mk F := Cardinal.aleph0_le_mk F
  exact h1.trans (max_le le_rfl h2)

/-! ### Residue coordinates and `tuplePoint` -/

section ResidueCoords

variable {k : Type} [Field k]

/-- `residueCoordinate p f` agrees with evaluating `f` via `ΓSpecIso.inv` and `Γevaluation p`. -/
theorem residueCoordinate_eq_Γevaluation {m : ℕ} (p : Aff k m) (f : MvPolynomial (Fin m) k) :
    residueCoordinate p f =
      ((Aff k m).Γevaluation p).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) k))).inv.hom f) := by
  let R : CommRingCat := CommRingCat.of (MvPolynomial (Fin m) k)
  have h := Scheme.Spec.algebraMap_residueFieldIso_inv R p
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) f

/-- `residueCoordinate p` preserves `k`-constants. -/
theorem residueCoordinate_C {m : ℕ} (p : Aff k m) (x : k) :
    residueCoordinate p (MvPolynomial.C x) = algebraMap k (ResField m p) x := by
  rw [residueCoordinate_eq_Γevaluation]
  rfl

/-- Evaluating a polynomial at the image in an extension field `N` of the residue coordinates of `p`
equals applying `algebraMap (ResField m p) N ∘ residueCoordinate p`. -/
theorem aeval_residueCoords {m : ℕ} (p : Aff k m) {N : Type} [Field N]
    [Algebra (ResField m p) N] [Algebra k N] [IsScalarTower k (ResField m p) N]
    (f : MvPolynomial (Fin m) k) :
    MvPolynomial.aeval (fun i => algebraMap (ResField m p) N (residueCoordinate p (MvPolynomial.X i))) f =
      algebraMap (ResField m p) N (residueCoordinate p f) := by
  have hcomp :
      (MvPolynomial.aeval (fun i =>
        algebraMap (ResField m p) N (residueCoordinate p (MvPolynomial.X i)))).toRingHom =
      (algebraMap (ResField m p) N).comp (residueCoordinate p) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
        RingHom.comp_apply, residueCoordinate_C, IsScalarTower.algebraMap_apply k (ResField m p) N]
    · intro i
      simp
  exact DFunLike.congr_fun hcomp f

/-- Every scheme point `p` of `𝔸^m_k` is the `tuplePoint` of its residue coordinates in any
extension field `N` of `κ(p)`. -/
theorem tuplePoint_residueCoords {m : ℕ} (p : Aff k m) {N : Type} [Field N]
    [Algebra (ResField m p) N] [Algebra k N] [IsScalarTower k (ResField m p) N] :
    tuplePoint (k := k)
      (fun i => algebraMap (ResField m p) N (residueCoordinate p (MvPolynomial.X i))) = p := by
  apply PrimeSpectrum.ext
  ext f
  change MvPolynomial.aeval _ f = 0 ↔ f ∈ p.asIdeal
  rw [aeval_residueCoords p f, map_eq_zero_iff _ (algebraMap (ResField m p) N).injective]
  let R : CommRingCat := CommRingCat.of (MvPolynomial (Fin m) k)
  let e := (Scheme.Spec.residueFieldIso R p).commRingCatIsoToRingEquiv.symm
  change e (algebraMap (MvPolynomial (Fin m) k) p.asIdeal.ResidueField f) = 0 ↔ f ∈ p.asIdeal
  rw [map_eq_zero_iff _ e.injective, ← Ideal.algebraMap_quotient_residueField_mk,
    map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin m) k ⧸ p.asIdeal)
      p.asIdeal.ResidueField)]
  exact Ideal.Quotient.eq_zero_iff_mem

private theorem residueCoordinate_cast_div {m : ℕ} {p q : Aff k m} (h : q = p)
    (f g : MvPolynomial (Fin m) k) :
    (h ▸ (residueCoordinate p f / residueCoordinate p g) : ResField m q) =
      residueCoordinate q f / residueCoordinate q g := by
  subst h
  rfl

/-- The `tupleResidueHom` for the residue coordinates of `p` in an extension field `N` agrees with
`algebraMap (ResField m p) N` (transported along `tuplePoint_residueCoords`). -/
theorem tupleResidueHom_residueCoords {m : ℕ} (p : Aff k m) {N : Type} [Field N]
    [Algebra (ResField m p) N] [Algebra k N] [IsScalarTower k (ResField m p) N]
    (c : ResField m p) :
    let a : Fin m → N := fun i =>
      algebraMap (ResField m p) N (residueCoordinate p (MvPolynomial.X i))
    let hp : tuplePoint (k := k) a = p := tuplePoint_residueCoords p
    tupleResidueHom a (hp ▸ c) = algebraMap (ResField m p) N c := by
  intro a hp
  let R : CommRingCat := CommRingCat.of (MvPolynomial (Fin m) k)
  let i := Scheme.Spec.residueFieldIso R p
  obtain ⟨f, g, hg, he⟩ :=
    IsFractionRing.div_surjective (MvPolynomial (Fin m) k ⧸ p.asIdeal) (i.hom c)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
  have hc : c = residueCoordinate p f / residueCoordinate p g := by
    let E := i.commRingCatIsoToRingEquiv
    apply E.injective
    change E c = E (E.symm (algebraMap (MvPolynomial (Fin m) k) _ f) /
      E.symm (algebraMap (MvPolynomial (Fin m) k) _ g))
    rw [map_div₀, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    change i.hom c = _
    rw [← Ideal.algebraMap_quotient_residueField_mk, ← Ideal.algebraMap_quotient_residueField_mk]
    exact he.symm
  rw [hc, residueCoordinate_cast_div hp f g, map_div₀, tupleResidueHom_coordinate,
    tupleResidueHom_coordinate, aeval_residueCoords, aeval_residueCoords, map_div₀]

end ResidueCoords

/-! ### Constructible classes in `K0` -/

section ConsClassLemmas

variable {k : Type} [Field k] [CharZero k] {e : Bool}

omit [CharZero k] in
/-- The class of an empty constructible set over `D` is zero. -/
theorem K0.consClass_empty {D' D : ConsSet k} (ρ : ConsSet.Hom D' D) (h : D'.carrier = ∅) :
    K0.consClass (e := e) ρ = 0 := by
  have h1 : (1 : K0 D' e) = 0 := by
    change ∑ i : D'.partition.index, K0.cls (D'.pieceAdm e i) = 0
    refine Finset.sum_eq_zero fun i _ => K0.cls_empty _ ⟨fun y => ?_⟩
    have hy : (D'.pieceAdm e i).1.map y ∈ D'.carrier := (D'.pieceAdm e i).1.mem y
    rw [h] at hy
    exact hy
  rw [K0.consClass, h1, map_zero]

omit [CharZero k] in
/-- Any two morphisms from a constructible set to the point `Spec k` are equal. -/
theorem ConsSet.Hom.eq_toPt {D' : ConsSet k} (ρ : ConsSet.Hom D' (ConsSet.pt k)) :
    ρ = D'.toPt := by
  cases ρ with
  | mk hom hover hmaps =>
    congr 1
    apply (cancel_mono (affStr k 0)).mp
    exact hover.trans D'.toPt.over.symm

omit [CharZero k] in
/-- Pushing `[D' → D]` forward to the point forgets the map to `D`. -/
theorem K0.pi_consClass {D' D : ConsSet k} (ρ : ConsSet.Hom D' D) :
    K0.pi D (K0.consClass (e := e) ρ) = K0.consClass D'.toPt := by
  rw [K0.pi, K0.consClass, ← K0.push_comp, ConsSet.Hom.eq_toPt (ρ.comp D.toPt), K0.consClass]

/-- A closed immersion of ambient affine spaces over `D` that maps `D₁` onto `D₂` identifies their
classes over `D`. -/
theorem K0.consClass_closedImmersion_image {D₁ D₂ D : ConsSet k}
    (ρ₁ : ConsSet.Hom D₁ D) (ρ₂ : ConsSet.Hom D₂ D)
    (f : Aff k D₁.dim ⟶ Aff k D₂.dim) [IsClosedImmersion f]
    (hf : f ≫ ρ₂.hom = ρ₁.hom) (him : D₂.carrier = f '' D₁.carrier) :
    K0.consClass (e := e) ρ₁ = K0.consClass ρ₂ := by
  let I := D₁.partition.index
  let P : I → Variety k := fun i => (D₁.pieceAdm e i).1.Y
  let ι : ∀ i, (P i).X ⟶ Aff k D₁.dim := fun i => (D₁.pieceAdm e i).1.map
  have hι_imm (i : I) : IsImmersion (ι i) :=
    reducedLocallyClosedInclusion_isImmersion (D₁.partition.piece i) (D₁.partition.locallyClosed i)
  let g : ∀ i, (P i).X ⟶ Aff k D₂.dim := fun i => ι i ≫ f
  have hg_imm (i : I) : IsImmersion (g i) := by
    dsimp only [g]
    have := hι_imm i
    infer_instance
  have hg_over (i : I) : g i ≫ affStr k D₂.dim = (P i).str := by
    dsimp only [g]
    rw [← ρ₂.over, ← Category.assoc, Category.assoc (ι i), hf, Category.assoc, ρ₁.over]
    exact (D₁.pieceAdm e i).1.over
  have hrange (i : I) : Set.range (g i) = f '' D₁.partition.piece i := by
    change Set.range (f ∘ ι i) = _
    rw [Set.range_comp]
    exact congrArg (f '' ·)
      (reducedLocallyClosedInclusion_range (D₁.partition.piece i) (D₁.partition.locallyClosed i))
  have hsub (i : I) : Set.range (g i) ⊆ D₂.carrier := by
    rw [hrange i, him]
    exact Set.image_mono (D₁.partition_subset i)
  have hinj : Function.Injective f := (inferInstance : IsClosedImmersion f).isClosedEmbedding.injective
  have hpart (x : Aff k D₂.dim) : x ∈ D₂.carrier ↔ ∃! i : I, x ∈ Set.range (g i) := by
    simp_rw [hrange]
    rw [him]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi, hu⟩ := (D₁.partition.partition y).mp hy
      refine ⟨i, ⟨y, hi, rfl⟩, ?_⟩
      rintro j ⟨z, hz, heq⟩
      exact hu j (hinj heq ▸ hz)
    · rintro ⟨i, ⟨y, hy, rfl⟩, _⟩
      exact ⟨y, D₁.partition_subset i hy, rfl⟩
  have h1_D₂ : (1 : K0 D₂ e) =
      ∑ i : I, K0.cls (⟨⟨P i, g i, hg_over i, fun y => hsub i ⟨y, rfl⟩,
        ((g i).appTop).hom (polyPhase (0 : MvPolynomial (Fin D₂.dim) k))⟩,
        polyGlobal_pullback_admissible (g i) 0 (fun _ => rfl)⟩ : Adm D₂ e) := by
    rw [← K0.phased_zero (e := e) D₂]
    exact K0.phased_immersed_partition D₂ 0 (fun _ => rfl) P g hg_over hsub hpart
  change K0.push ρ₁ (∑ i : I, K0.cls (D₁.pieceAdm e i)) = K0.push ρ₂ 1
  rw [h1_D₂, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K0.push_cls, K0.push_cls]
  apply K0.cls_iso
  refine ⟨Iso.refl _, ?_, ?_⟩
  · change 𝟙 _ ≫ (g i ≫ ρ₂.hom) = ι i ≫ ρ₁.hom
    rw [Category.id_comp]
    dsimp only [g]
    rw [Category.assoc, hf]
  · change ((𝟙 (P i).X : (P i).X ⟶ (P i).X).appTop).hom (((g i).appTop).hom (polyPhase 0)) =
      (D₁.pieceAdm e i).1.phase
    rw [Scheme.Hom.id_appTop, polyPhase, map_zero, map_zero]
    rfl

/-- Taking the cylinder `C × 𝔸^1` multiplies the class `[C]` in `K_0(Var_k)` by `𝕃`. -/
theorem K0.consClass_timesLine (C : ConsSet k) :
    K0.consClass (e := false)
      (⟨C.dim + 1, renameMap (k := k) Fin.castSucc ⁻¹' C.carrier,
        isConstructible_preimage_specMap _ C.isConstructible⟩ : ConsSet k).toPt =
      K0.L (ConsSet.pt k) false * K0.consClass C.toPt := by
  let C' : ConsSet k :=
    ⟨C.dim + 1, renameMap (k := k) Fin.castSucc ⁻¹' C.carrier,
      isConstructible_preimage_specMap _ C.isConstructible⟩
  let I := C.partition.index
  let P : I → Variety k := fun i => ((C.pieceAdm false i).push C.toPt).timesLine0.1.Y
  let ι : ∀ i, (C.pieceAdm false i).1.Y.X ⟶ Aff k C.dim := fun i => (C.pieceAdm false i).1.map
  have hι_imm (i : I) : IsImmersion (ι i) :=
    reducedLocallyClosedInclusion_isImmersion (C.partition.piece i) (C.partition.locallyClosed i)
  let g : ∀ i, (P i).X ⟶ Aff k (C.dim + 1) := fun i =>
    timesLineToAff (C.pieceAdm false i).1.Y (ι i) (C.pieceAdm false i).1.over
  have hg_imm (i : I) : IsImmersion (g i) := by
    dsimp only [g]
    have := hι_imm i
    exact timesLineToAff_isImmersion _ _ _
  have hg_over (i : I) : g i ≫ affStr k (C.dim + 1) = (P i).str :=
    timesLineToAff_over _ _ _
  have hrange (i : I) : Set.range (g i) = renameMap (k := k) Fin.castSucc ⁻¹' C.partition.piece i := by
    refine (timesLineToAff_range (C.pieceAdm false i).1.Y (ι i) (C.pieceAdm false i).1.over).trans ?_
    exact congrArg (renameMap (k := k) Fin.castSucc ⁻¹' ·)
      (reducedLocallyClosedInclusion_range (C.partition.piece i) (C.partition.locallyClosed i))
  have hsub (i : I) : Set.range (g i) ⊆ C'.carrier := by
    rw [hrange i]
    exact Set.preimage_mono (C.partition_subset i)
  have hpart (x : Aff k (C.dim + 1)) : x ∈ C'.carrier ↔ ∃! i : I, x ∈ Set.range (g i) := by
    simp_rw [hrange, Set.mem_preimage]
    exact C.partition.partition (renameMap (k := k) Fin.castSucc x)
  have h1_C' : (1 : K0Var C') =
      ∑ i : I, K0.cls (⟨⟨P i, g i, hg_over i, fun y => hsub i ⟨y, rfl⟩,
        ((g i).appTop).hom (polyPhase (0 : MvPolynomial (Fin (C.dim + 1)) k))⟩,
        polyGlobal_pullback_admissible (g i) 0 (fun _ => rfl)⟩ : Adm C' false) := by
    rw [← K0.phased_zero (e := false) C']
    exact K0.phased_immersed_partition C' 0 (fun _ => rfl) P g hg_over hsub hpart
  change K0.push C'.toPt 1 =
    K0.L (ConsSet.pt k) false * K0.push C.toPt (∑ i : I, K0.cls (C.pieceAdm false i))
  rw [h1_C', map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K0.push_cls, K0.push_cls, K0.L_mul_cls_adm]
  apply K0.cls_iso
  refine ⟨Iso.refl _, ?_, ?_⟩
  · change 𝟙 _ ≫ (((C.pieceAdm false i).push C.toPt).timesLine0.1.map) = g i ≫ C'.toPt.hom
    rw [Category.id_comp]
    apply (cancel_mono (affStr k 0)).mp
    have h1 : (((C.pieceAdm false i).push C.toPt).timesLine0.1.map) ≫ affStr k 0 = (P i).str :=
      ((C.pieceAdm false i).push C.toPt).timesLine0.1.over
    have h2 : (g i ≫ C'.toPt.hom) ≫ affStr k 0 = (P i).str := by
      rw [Category.assoc]
      exact (congrArg (g i ≫ ·) C'.toPt.over).trans (hg_over i)
    exact h1.trans h2.symm
  · change ((𝟙 (P i).X : (P i).X ⟶ (P i).X).appTop).hom
        (((C.pieceAdm false i).push C.toPt).timesLine0.1.phase) =
      ((g i).appTop).hom (polyPhase 0)
    rw [Scheme.Hom.id_appTop, polyPhase, map_zero, map_zero]
    exact ((C.pieceAdm false i).push C.toPt).timesLine0.2.resolve_left (by decide)

/-- Taking the cylinder `C × 𝔸^r` multiplies the class `[C]` in `K_0(Var_k)` by `𝕃^r`. -/
theorem K0.consClass_cylinder (C : ConsSet k) (r : ℕ) :
    K0.consClass (e := false)
      (⟨C.dim + r, affProj (k := k) C.dim r ⁻¹' C.carrier,
        isConstructible_preimage_specMap _ C.isConstructible⟩ : ConsSet k).toPt =
      K0.L (ConsSet.pt k) false ^ r * K0.consClass C.toPt := by
  induction r with
  | zero =>
    rw [pow_zero, one_mul]
    have heq : affProj (k := k) C.dim 0 = 𝟙 (Aff k C.dim) := by
      rw [affProj, ← Spec.map_id]
      congr 1
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro x; simp
      · intro i; simp
    have hcar : affProj (k := k) C.dim 0 ⁻¹' C.carrier = C.carrier := by
      rw [heq]
      rfl
    have hset : (⟨C.dim + 0, affProj (k := k) C.dim 0 ⁻¹' C.carrier,
        isConstructible_preimage_specMap _ C.isConstructible⟩ : ConsSet k) = C := by
      cases C
      simp only [Nat.add_zero] at hcar ⊢
      congr 1
    rw [hset]
  | succ r ih =>
    let Cr : ConsSet k :=
      ⟨C.dim + r, affProj (k := k) C.dim r ⁻¹' C.carrier,
        isConstructible_preimage_specMap _ C.isConstructible⟩
    have hcomp : renameMap (k := k) (Fin.castSucc : Fin (C.dim + r) → Fin (C.dim + r + 1)) ≫
        affProj (k := k) C.dim r = affProj (k := k) C.dim (r + 1) := by
      rw [renameMap, affProj, affProj, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro x
        change MvPolynomial.rename Fin.castSucc (MvPolynomial.rename (Fin.castAdd r) (MvPolynomial.C x)) =
          MvPolynomial.rename (Fin.castAdd (r + 1)) (MvPolynomial.C x)
        simp only [MvPolynomial.rename_C]
        rfl
      · intro i
        change MvPolynomial.rename Fin.castSucc (MvPolynomial.rename (Fin.castAdd r) (MvPolynomial.X i)) =
          MvPolynomial.rename (Fin.castAdd (r + 1)) (MvPolynomial.X i)
        simp only [MvPolynomial.rename_X, Fin.castSucc_castAdd]
    have hcar : affProj (k := k) C.dim (r + 1) ⁻¹' C.carrier =
        renameMap (k := k) Fin.castSucc ⁻¹' Cr.carrier := by
      ext x
      simp only [Set.mem_preimage, Cr, ← hcomp, Scheme.Hom.comp_apply]
      rfl
    have hset : (⟨C.dim + (r + 1), affProj (k := k) C.dim (r + 1) ⁻¹' C.carrier,
        isConstructible_preimage_specMap _ C.isConstructible⟩ : ConsSet k) =
      ⟨Cr.dim + 1, renameMap (k := k) Fin.castSucc ⁻¹' Cr.carrier,
        isConstructible_preimage_specMap _ Cr.isConstructible⟩ := by
      simp only [Cr]
      congr 1
    rw [hset, K0.consClass_timesLine Cr, ih, pow_succ', mul_assoc]

/-! ### Pull-back of constructible sets along coordinate renamings -/

/-- Lifting an index map `σ : Fin m → Fin m'` by the identity on `d` fibre coordinates. -/
def liftRenameIdx {m m' : ℕ} (σ : Fin m → Fin m') (d : ℕ) : Fin (m + d) → Fin (m' + d) :=
  Fin.addCases (fun i => Fin.castAdd d (σ i)) (fun j => Fin.natAdd m' j)

omit [CharZero k] in
private theorem liftRename_pushout {m m' : ℕ} (σ : Fin m → Fin m') (d : ℕ) :
    IsPushout
      (CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castAdd d : Fin m → Fin (m + d))).toRingHom)
      (CommRingCat.ofHom (MvPolynomial.rename (R := k) σ).toRingHom)
      (CommRingCat.ofHom (MvPolynomial.rename (R := k) (liftRenameIdx σ d)).toRingHom)
      (CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castAdd d : Fin m' → Fin (m' + d))).toRingHom) := by
  have hcomm :
      CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castAdd d : Fin m → Fin (m + d))).toRingHom ≫
        CommRingCat.ofHom (MvPolynomial.rename (R := k) (liftRenameIdx σ d)).toRingHom =
      CommRingCat.ofHom (MvPolynomial.rename (R := k) σ).toRingHom ≫
        CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castAdd d : Fin m' → Fin (m' + d))).toRingHom := by
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro x; simp
    · intro i; simp [liftRenameIdx]
  let t : PushoutCocone
      (CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castAdd d : Fin m → Fin (m + d))).toRingHom)
      (CommRingCat.ofHom (MvPolynomial.rename (R := k) σ).toRingHom) :=
    PushoutCocone.mk _ _ hcomm
  apply IsPushout.of_isColimit (c := t)
  apply PushoutCocone.isColimitAux'
  intro s
  let desc : MvPolynomial (Fin (m' + d)) k →+* s.pt :=
    MvPolynomial.eval₂Hom (s.inr.hom.comp MvPolynomial.C)
      (Fin.addCases (fun i => s.inr.hom (MvPolynomial.X i))
        (fun j => s.inl.hom (MvPolynomial.X (Fin.natAdd m j))))
  have hs (f : MvPolynomial (Fin m) k) :
      s.inl.hom (MvPolynomial.rename (Fin.castAdd d) f) =
        s.inr.hom (MvPolynomial.rename σ f) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) f
  refine ⟨CommRingCat.ofHom desc, ?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro x
      simpa [t, desc] using (hs (MvPolynomial.C x)).symm
    · intro i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · have h := hs (MvPolynomial.X i)
        simp only [MvPolynomial.rename_X] at h
        simpa [t, desc, liftRenameIdx] using h.symm
      · simp [t, desc, liftRenameIdx]
  · apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro x; simp [t, desc]
    · intro i; simp [t, desc]
  · intro f hl hr
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro x
      simpa [t, desc] using DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) (MvPolynomial.C x)
    · intro i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simpa [t, desc] using
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) (MvPolynomial.X i)
      · have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hl) (MvPolynomial.X (Fin.natAdd m j))
        simpa [t, desc, liftRenameIdx] using h

omit [CharZero k] in
/-- The cartesian square of affine spaces induced by lifting a coordinate renaming. -/
theorem liftRename_isPullback {m m' : ℕ} (σ : Fin m → Fin m') (d : ℕ) :
    IsPullback (renameMap (k := k) (liftRenameIdx σ d)) (affProj (k := k) m' d)
      (affProj (k := k) m d) (renameMap (k := k) σ) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (liftRename_pushout σ d)

set_option maxHeartbeats 800000 in
/-- Pulling back `[Z → 𝔸^m]` along a coordinate renaming `ρ : 𝔸^{m'} → 𝔸^m` yields the class of the
preimage constructible set over `𝔸^{m'}`. -/
theorem K0.pull_consClass_renameMap {m m' d : ℕ} (σ : Fin m → Fin m')
    (Z : Set (Aff k (m + d))) (hZ : IsConstructible Z) :
    let D : ConsSet k := ConsSet.univ k m
    let D' : ConsSet k := ConsSet.univ k m'
    let ρ : ConsSet.Hom D' D := ⟨renameMap (k := k) σ, renameMap_over σ, fun _ _ => Set.mem_univ _⟩
    let C : ConsSet k := ⟨m + d, Z, hZ⟩
    let C' : ConsSet k :=
      ⟨m' + d, renameMap (k := k) (liftRenameIdx σ d) ⁻¹' Z,
        isConstructible_preimage_specMap _ hZ⟩
    let π : ConsSet.Hom C D := ⟨affProj m d, affProj_over m d, fun _ _ => Set.mem_univ _⟩
    let π' : ConsSet.Hom C' D' := ⟨affProj m' d, affProj_over m' d, fun _ _ => Set.mem_univ _⟩
    K0.pull ρ (K0.consClass (e := false) π) = K0.consClass π' := by
  intro D D' ρ C C' π π'
  let s := liftRename_isPullback (k := k) σ d
  let I := C.partition.index
  let J := D'.partition.index
  let B (i : I) : Adm C false := C.pieceAdm false i
  let W (l : J) : Adm D' false := D'.pieceAdm false l
  let j (i : I) : (B i).1.Y.X ⟶ Aff k (m + d) := (B i).1.map
  let w (l : J) : (W l).1.Y.X ⟶ Aff k m' := (W l).1.map
  have hj_imm (i : I) : IsImmersion (j i) :=
    reducedLocallyClosedInclusion_isImmersion (C.partition.piece i) (C.partition.locallyClosed i)
  have hw_imm (l : J) : IsImmersion (w l) :=
    reducedLocallyClosedInclusion_isImmersion (D'.partition.piece l) (D'.partition.locallyClosed l)
  have hj_range (i : I) : Set.range (j i) = C.partition.piece i :=
    reducedLocallyClosedInclusion_range _ _
  have hw_range (l : J) : Set.range (w l) = D'.partition.piece l :=
    reducedLocallyClosedInclusion_range _ _
  let A (p : I × J) : Adm D' false := ((B p.1).push π).pullPiece ρ (W p.2).1
  let emb (p : I × J) : (A p).1.Y.X ⟶ Aff k (m' + d) :=
    reducedPullbackMap (j p.1 ≫ affProj m d) (w p.2 ≫ renameMap σ)
        (affProj m d) (renameMap σ) (j p.1) (w p.2) rfl rfl ≫
      schemeReductionMap _ ≫ s.isoPullback.inv
  have hemb_imm (p : I × J) : IsImmersion (emb p) := by
    dsimp only [emb]
    have := hj_imm p.1
    have := hw_imm p.2
    have := reducedPullbackMap_immersion (j p.1 ≫ affProj m d) (w p.2 ≫ renameMap σ)
      (affProj m d) (renameMap σ) (j p.1) (w p.2) rfl rfl
    infer_instance
  have hemb_snd (p : I × J) : emb p ≫ affProj m' d = (A p).1.map := by
    dsimp only [emb]
    rw [Category.assoc, Category.assoc, s.isoPullback_inv_snd]
    change _ ≫ reducedPullbackSnd (affProj m d) (renameMap σ) = _
    rw [reducedPullbackMap_snd]
    rfl
  have hemb_range (p : I × J) :
      Set.range (emb p) =
        renameMap (k := k) (liftRenameIdx σ d) ⁻¹' Set.range (j p.1) ∩
          affProj (k := k) m' d ⁻¹' Set.range (w p.2) := by
    let μ := pullback.map (j p.1 ≫ affProj m d) (w p.2 ≫ renameMap σ)
      (affProj m d) (renameMap σ) (j p.1) (w p.2) (𝟙 _)
      (Category.comp_id _) (Category.comp_id _)
    have heq : emb p = schemeReductionMap _ ≫ μ ≫ s.isoPullback.inv := by
      dsimp only [emb]
      rw [← Category.assoc, reducedPullbackMap_reduction, Category.assoc]
    rw [heq]
    change Set.range ((s.isoPullback.inv ∘ μ) ∘ schemeReductionMap _) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr (schemeReductionMap_surjective _), Set.image_univ,
      Set.range_comp, Scheme.Pullback.range_map]
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa only [Set.mem_preimage, ← Scheme.Hom.comp_apply, s.isoPullback_inv_fst] using hu.1
      · simpa only [Set.mem_preimage, ← Scheme.Hom.comp_apply, s.isoPullback_inv_snd] using hu.2
    · rintro ⟨hz1, hz2⟩
      refine ⟨s.isoPullback.hom z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [Set.mem_preimage, ← Scheme.Hom.comp_apply, s.isoPullback_hom_fst] using hz1
      · simpa only [Set.mem_preimage, ← Scheme.Hom.comp_apply, s.isoPullback_hom_snd] using hz2
      · rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
        rfl
  let P' : ConsPres D' false :=
    ⟨d, C'.carrier, C'.isConstructible, fun _ _ => Set.mem_univ _, 0, fun _ => rfl⟩
  have hP'_cls : P'.cls = K0.consClass π' := by
    unfold ConsPres.cls K0.consClass
    rw [K0.phased_zero]
    rfl
  rw [← hP'_cls]
  have hpart (x : Aff k (m' + d)) : x ∈ P'.Z ↔ ∃! p : I × J, x ∈ Set.range (emb p) := by
    simp_rw [hemb_range, hj_range, hw_range]
    change renameMap (k := k) (liftRenameIdx σ d) x ∈ C.carrier ↔ _
    constructor
    · intro hx
      obtain ⟨i, hi, hui⟩ := (C.partition.partition _).mp hx
      obtain ⟨l, hl, hul⟩ := (D'.partition.partition (affProj m' d x)).mp (Set.mem_univ _)
      refine ⟨(i, l), ⟨hi, hl⟩, ?_⟩
      rintro ⟨i', l'⟩ ⟨hi', hl'⟩
      exact Prod.ext (hui i' hi') (hul l' hl')
    · rintro ⟨⟨i, l⟩, ⟨hi, _⟩, _⟩
      exact C.partition_subset i hi
  have hsum := P'.cls_eq_sum A emb hemb_snd
    (fun p => by
      change (emb p).appTop.hom (polyPhase 0) = (A p).1.phase
      rw [polyPhase, map_zero, map_zero]
      exact ((A p).2.resolve_left (by decide)).symm)
    (fun p y => by
      have hy : emb p y ∈ Set.range (emb p) := ⟨y, rfl⟩
      rw [hemb_range, hj_range] at hy
      exact C.partition_subset p.1 hy.1)
    hpart
  rw [hsum]
  change K0.pull ρ (K0.push π (∑ i : I, K0.cls (B i))) = ∑ p : I × J, K0.cls (A p)
  rw [map_sum, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K0.push_cls]
  exact K0.pullAdd_cls ρ ((B i).push π)

/-! ### Fibres of constructible classes -/

private theorem mem_cast_set {α : Type*} {m n : ℕ} (h : m = n) (S : Set (Fin m → α))
    (y : Fin n → α) :
    y ∈ (h ▸ S : Set (Fin n → α)) ↔ (fun i => y (Fin.cast h i)) ∈ S := by
  cases h
  rfl

private theorem fibrePoints_mem_of_eq {D : ConsSet k}
    (P : ConsPres D false)
    {F' : Type} [Field F'] [IsAlgClosed F'] [CharZero F'] [Algebra k F']
    (a : Fin D.dim → F') (p₀ : Aff k D.dim) (hp₀ : tuplePoint (k := k) a = p₀)
    (inst : Algebra (ResField D.dim p₀) F')
    (hinst : ∀ x : ResField D.dim (tuplePoint (k := k) a),
      @algebraMap (ResField D.dim (tuplePoint (k := k) a)) F' _ _
        (ConsPres.tupleResidueAlgebra (k := k) (D := D) a) x =
      @algebraMap (ResField D.dim p₀) F' _ _ inst (hp₀ ▸ x))
    (w : Fin (0 + P.N) → F') :
    let e0 : Fin (0 + P.N) ≃ Fin P.N := finCongr (Nat.zero_add P.N)
    @tuplePoint (ResField D.dim p₀) F' _ _ inst (Fin (0 + P.N)) w ∈ (P.fibreAt p₀).Z ↔
      tuplePoint (k := k) (Fin.append a (w ∘ e0.symm)) ∈ P.Z := by
  intro e0
  subst hp₀
  have hinst_eq : ConsPres.tupleResidueAlgebra (k := k) (D := D) a = inst := by
    apply Algebra.algebra_ext
    exact hinst
  subst hinst_eq
  have hw_eq : (fun i : Fin (0 + P.N) => (w ∘ e0.symm) (Fin.cast (Nat.zero_add P.N) i)) = w := by
    funext i
    simp [e0]
  have hfm := P.fibrePoints_mem (N := F') a (w ∘ e0.symm)
  let _ := ConsPres.tupleResidueAlgebra (k := k) (D := D) a
  change (w ∘ e0.symm) ∈ (P.fibrePoints a).carrier ↔ _ at hfm
  have hcar : (w ∘ e0.symm) ∈ (P.fibrePoints a).carrier ↔
      tuplePoint (k := ResField D.dim (tuplePoint (k := k) a)) w ∈
        (P.fibreAt (tuplePoint (k := k) a)).Z := by
    have hm := mem_cast_set (Nat.zero_add P.N)
      {v : Fin (0 + P.N) → F' |
        tuplePoint (k := ResField D.dim (tuplePoint (k := k) a)) v ∈
          (P.fibreAt (tuplePoint (k := k) a)).Z}
      (w ∘ e0.symm)
    rw [hw_eq] at hm
    exact hm
  exact hcar.symm.trans hfm

/-- The fibre at `p ∈ 𝔸^m_k` of `[Z → 𝔸^m_k]` is the class over `κ(p)` of any constructible set
`Z_p ⊆ 𝔸^d_{κ(p)}` whose points over an algebraically closed extension `F'` of `κ(p)` are the
fibres of `Z` over the residue coordinates of `p`. -/
theorem K0.fibre_consClass_proj {m d : ℕ}
    (Z : Set (Aff k (m + d))) (hZ : IsConstructible Z)
    (p : (ConsSet.univ k m).carrier)
    (Zp : Set (Aff (ResField m p.1) d)) (hZp : IsConstructible Zp)
    {F' : Type} [Field F'] [IsAlgClosed F'] [CharZero F']
    [Algebra (ResField m p.1) F'] [Algebra k F'] [IsScalarTower k (ResField m p.1) F']
    (hpt : ∀ y : Fin d → F',
      tuplePoint (k := ResField m p.1) y ∈ Zp ↔
        tuplePoint (k := k)
          (Fin.append (fun i => algebraMap (ResField m p.1) F'
            (residueCoordinate p.1 (MvPolynomial.X i))) y) ∈ Z) :
    K0.fibre p (K0.consClass (e := false)
      (⟨affProj m d, affProj_over m d, fun _ _ => Set.mem_univ _⟩ :
        ConsSet.Hom ⟨m + d, Z, hZ⟩ (ConsSet.univ k m))) =
      K0.consClass (⟨d, Zp, hZp⟩ : ConsSet (ResField m p.1)).toPt := by
  let instF : Algebra (ResField (ConsSet.univ k m).dim p.1) F' :=
    inferInstanceAs (Algebra (ResField m p.1) F')
  let _ : IsScalarTower k (ResField (ConsSet.univ k m).dim p.1) F' :=
    inferInstanceAs (IsScalarTower k (ResField m p.1) F')
  let P : ConsPres (ConsSet.univ k m) false :=
    ⟨d, Z, hZ, fun _ _ => Set.mem_univ _, 0, fun _ => rfl⟩
  have hP : K0.consClass (e := false)
      (⟨affProj m d, affProj_over m d, fun _ _ => Set.mem_univ _⟩ :
        ConsSet.Hom ⟨m + d, Z, hZ⟩ (ConsSet.univ k m)) = P.cls := by
    unfold ConsPres.cls K0.consClass
    rw [K0.phased_zero]
    rfl
  rw [hP, P.fibreAt_cls p]
  let Q : ConsPres (ConsSet.pt (ResField (ConsSet.univ k m).dim p.1)) false := P.fibreAt p.1
  have hQ_cls : Q.cls = K0.consClass Q.set.toPt := by
    change K0.push Q.proj (K0.phased (e := false) Q.set Q.phase Q.phase_zero) =
      K0.push Q.set.toPt 1
    have hq0 : Q.phase = 0 := Q.phase_zero rfl
    have hph : K0.phased (e := false) Q.set Q.phase Q.phase_zero = 1 := by
      convert K0.phased_zero (e := false) Q.set
    rw [hph, ConsSet.Hom.eq_toPt Q.proj]
  rw [hQ_cls]
  let a : Fin (ConsSet.univ k m).dim → F' := fun i =>
    algebraMap (ResField (ConsSet.univ k m).dim p.1) F' (residueCoordinate p.1 (MvPolynomial.X i))
  have hp : tuplePoint (k := k) a = p.1 := tuplePoint_residueCoords p.1
  let e0 : Fin (0 + d) ≃ Fin d := finCongr (Nat.zero_add d)
  let f : Aff (ResField (ConsSet.univ k m).dim p.1) d ⟶
      Aff (ResField (ConsSet.univ k m).dim p.1) (0 + d) :=
    renameMap (k := ResField (ConsSet.univ k m).dim p.1) e0
  have hf_closed : IsClosedImmersion f :=
    IsClosedImmersion.spec_of_surjective _ (MvPolynomial.rename_surjective _ e0.surjective)
  have hf_img : Q.set.carrier = f '' Zp := by
    have hcons : IsConstructible (f '' Zp) := by
      have hNoeth :
          TopologicalSpace.NoetherianSpace (Aff (ResField (ConsSet.univ k m).dim p.1) (0 + d)) :=
        aff_noetherianSpace (ResField (ConsSet.univ k m).dim p.1) (0 + d)
      exact IsConstructible.image_of_isClosedEmbedding hf_closed.isClosedEmbedding
        (fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _) hZp
    apply constructible_eq_of_tuplePoints (k := ResField (ConsSet.univ k m).dim p.1) (𝕂 := F')
      Q.set.carrier (f '' Zp) Q.set.isConstructible hcons
    intro w
    have hmem_img :
        tuplePoint (k := ResField (ConsSet.univ k m).dim p.1) w ∈ f '' Zp ↔
          tuplePoint (k := ResField (ConsSet.univ k m).dim p.1) (w ∘ e0.symm) ∈ Zp := by
      constructor
      · rintro ⟨x, hx, hfx⟩
        have hcomp : f ≫ renameMap (k := ResField (ConsSet.univ k m).dim p.1) e0.symm =
            𝟙 (Aff (ResField (ConsSet.univ k m).dim p.1) d) := by
          dsimp only [f]
          rw [renameMap, renameMap, ← Spec.map_comp, ← Spec.map_id]
          congr 1
          apply CommRingCat.hom_ext
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro i; simp
        have hx' : x = renameMap (k := ResField (ConsSet.univ k m).dim p.1) e0.symm
            (tuplePoint (k := ResField (ConsSet.univ k m).dim p.1) w) := by
          rw [← hfx, ← Scheme.Hom.comp_apply, hcomp]
          rfl
        rw [renameMap_tuplePoint] at hx'
        exact hx' ▸ hx
      · intro hw
        refine ⟨tuplePoint (k := ResField (ConsSet.univ k m).dim p.1) (w ∘ e0.symm), hw, ?_⟩
        dsimp only [f]
        rw [renameMap_tuplePoint]
        have : (w ∘ e0.symm) ∘ e0 = w := by funext i; simp
        rw [this]
    rw [hmem_img, hpt (w ∘ e0.symm)]
    have halg : ∀ x : ResField (ConsSet.univ k m).dim (tuplePoint (k := k) a),
        @algebraMap (ResField (ConsSet.univ k m).dim (tuplePoint (k := k) a)) F' _ _
          (ConsPres.tupleResidueAlgebra (k := k) (D := ConsSet.univ k m) a) x =
        @algebraMap (ResField (ConsSet.univ k m).dim p.1) F' _ _ instF (hp ▸ x) := by
      intro x
      have hx := tupleResidueHom_residueCoords (m := (ConsSet.univ k m).dim) p.1 (N := F') (hp ▸ x)
      dsimp only at hx
      have hcast : ∀ (p₀ : Aff k (ConsSet.univ k m).dim) (h₀ : tuplePoint (k := k) a = p₀)
          (y : ResField (ConsSet.univ k m).dim (tuplePoint (k := k) a)),
          (h₀ ▸ (h₀ ▸ y : ResField (ConsSet.univ k m).dim p₀) :
            ResField (ConsSet.univ k m).dim (tuplePoint (k := k) a)) = y := by
        intro p₀ h₀ y
        subst h₀
        rfl
      rw [hcast p.1 hp x] at hx
      exact hx
    exact fibrePoints_mem_of_eq P a p.1 hp instF halg w
  symm
  exact K0.consClass_closedImmersion_image
    (⟨d, Zp, hZp⟩ : ConsSet (ResField (ConsSet.univ k m).dim p.1)).toPt Q.set.toPt f
    (by
      apply (cancel_mono (affStr (ResField (ConsSet.univ k m).dim p.1) 0)).mp
      rw [Category.assoc]
      have h1 : f ≫ (Q.set.toPt.hom ≫ affStr (ResField (ConsSet.univ k m).dim p.1) 0) =
          affStr (ResField (ConsSet.univ k m).dim p.1) d :=
        (congrArg (f ≫ ·) Q.set.toPt.over).trans (renameMap_over e0)
      have h2 : (⟨d, Zp, hZp⟩ : ConsSet (ResField (ConsSet.univ k m).dim p.1)).toPt.hom ≫
          affStr (ResField (ConsSet.univ k m).dim p.1) 0 =
          affStr (ResField (ConsSet.univ k m).dim p.1) d :=
        (⟨d, Zp, hZp⟩ : ConsSet (ResField (ConsSet.univ k m).dim p.1)).toPt.over
      exact h1.trans h2.symm)
    hf_img

end ConsClassLemmas

/-! ### Algebraic helpers in `KR` -/

section KRHelpers

variable {k : Type} [Field k] {e : Bool}

/-- `𝕃^0 = 1` in `KR (K0 D e)`. -/
theorem KR.L_zero_eq_one (D : ConsSet k) : KL D e 0 = 1 := rfl

/-- `Kι` sends `𝕃^r` to `KL r`. -/
theorem KR.ι_L_pow (D : ConsSet k) (r : ℕ) :
    Kι D e (K0.L D e ^ r) = KL D e (r : ℚ) := by
  rw [map_pow, ← K0.algebraMap_X, ← KR.L_natCast]

/-- `Kι a * KL q` is the pure tensor `KRm.of q a`. -/
theorem KR.ι_mul_L (D : ConsSet k) (a : K0 D e) (q : ℚ) :
    Kι D e a * KL D e q = KRm.of q a := by
  change (1 ⊗ₜ[ℤ[X]] a) * (Lam.L q ⊗ₜ[ℤ[X]] (1 : K0 D e)) = Lam.L q ⊗ₜ[ℤ[X]] a
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- `KR.push` commutes with multiplication by `KL q`. -/
theorem KR.push_mul_L {D' D : ConsSet k} (ρ : ConsSet.Hom D' D) (a : K0 D' e) (q : ℚ) :
    KR.push ρ (Kι D' e a * KL D' e q) = Kι D e (K0.push ρ a) * KL D e q := by
  rw [KR.ι_mul_L, KR.ι_mul_L, KR.push, KRm.map_of]
  rfl

/-- `KR.pi` commutes with multiplication by `KL q`. -/
theorem KR.pi_mul_L (D : ConsSet k) (a : K0 D e) (q : ℚ) :
    KR.pi D (Kι D e a * KL D e q) = Kι (ConsSet.pt k) e (K0.pi D a) * KL (ConsSet.pt k) e q :=
  KR.push_mul_L D.toPt a q

end KRHelpers

end SpecializingHK.PaperIII.Section4
