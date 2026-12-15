import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Paper III, Section 4: algebraic geometry of basic constructible sets and rational graphs

This auxiliary file generalizes the algebraic-geometry side of the Fubini-theorems rational graph
machinery from `ℂ` to an arbitrary base field `k` and an algebraically closed field `𝕂` extending
`k`:

* `tuplePoint` and `algebraPoint`: prime-spectrum points attached to `𝕂`-tuples and
  `k`-algebra homomorphisms into `𝕂`.
* Nullstellensatz separation (`points_separate_zero`, `points_separate`, `points_isUnit`) and
  existence of `𝕂`-points in nonempty constructible subsets (`basic_constructible_point`,
  `constructible_point`, `constructible_eq_of_points`).
* Reduced affine schemes of basic constructible sets (`basicConstructibleScheme`,
  `basicConstructibleInclusion`, `basicConstructibleInclusion_isImmersion`,
  `basicConstructibleInclusion_range`).
* Graph projection immersions (`polynomialGraphMap`, `principalGraphSection`,
  `rational_graph_projection_isImmersion`, `basicGraphLeft`, `basicGraphRight`,
  `basicGraphLeft_isImmersion`, `basicGraphRight_isImmersion`).

Source notice: parts of this file are adapted, and generalized from `ℂ` to arbitrary fields, from the
Fubini-theorems library (pinned in `lake-manifest.json`), modules `FubiniTheorems.Decomposition.BasicConstructibleSchemes`, `RationalSpectrumGraphs`,
`BasicGraphProjectionImmersions`, `GraphProjectionImmersions` and `BasicGraphInverseProjectionImmersions`.
That library is distributed under the MIT License, Copyright (c) 2026 Yimu Yin; the permission notice
is in its `LICENSE` file.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SpecializingHK.PaperIII.Section4

open Classical AlgebraicGeometry CategoryTheory Topology

/-! ### `𝕂`-points and Nullstellensatz separation -/

section Points

variable {k 𝕂 : Type} [Field k] [Field 𝕂] [Algebra k 𝕂]

/-- The scheme point of the affine space over `k` given by a `𝕂`-tuple: the kernel of evaluation. -/
def tuplePoint {ι : Type} (v : ι → 𝕂) : PrimeSpectrum (MvPolynomial ι k) :=
  ⟨RingHom.ker (MvPolynomial.aeval v : MvPolynomial ι k →ₐ[k] 𝕂).toRingHom, RingHom.ker_isPrime _⟩

/-- The prime-spectrum point attached to a `k`-algebra homomorphism into `𝕂`. -/
def algebraPoint {A : Type*} [CommRing A] [Algebra k A] (φ : A →ₐ[k] 𝕂) : PrimeSpectrum A :=
  ⟨RingHom.ker φ.toRingHom, RingHom.ker_isPrime _⟩

/-- Every `k`-algebra homomorphism from a polynomial ring into `𝕂` determines the same spectrum
point as the tuple of images of its variables. -/
theorem tuplePoint_algHom {ι : Type} (φ : MvPolynomial ι k →ₐ[k] 𝕂) :
    tuplePoint (fun i => φ (MvPolynomial.X i)) = algebraPoint φ := by
  have he : MvPolynomial.aeval (fun i => φ (MvPolynomial.X i)) = φ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  apply PrimeSpectrum.ext
  change RingHom.ker (MvPolynomial.aeval (fun i => φ (MvPolynomial.X i))).toRingHom =
    RingHom.ker φ.toRingHom
  rw [he]

variable [IsAlgClosed 𝕂]

/-- In a reduced finite-type `k`-algebra, an element vanishing at every `𝕂`-point is zero. -/
theorem points_separate_zero {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [IsReduced A] (a : A) (ha : ∀ φ : A →ₐ[k] 𝕂, φ a = 0) : a = 0 := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  obtain ⟨p, hp⟩ := hf a
  have hrad : p ∈ (RingHom.ker f.toRingHom).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical
      (k := k) (K := 𝕂) (RingHom.ker f.toRingHom)]
    intro x hx
    let φ : A →ₐ[k] 𝕂 := AlgHom.liftOfSurjective f hf (MvPolynomial.aeval x)
      (fun q hq => hx q hq)
    have h := ha φ
    rw [← hp] at h
    exact (AlgHom.liftOfSurjective_apply f hf _ _ p).symm.trans h
  obtain ⟨m, hm⟩ := hrad
  have hnil : IsNilpotent a := by
    refine ⟨m, ?_⟩
    rw [← hp, ← map_pow]
    exact hm
  exact hnil.eq_zero

/-- In a reduced finite-type `k`-algebra, `𝕂`-points separate elements. -/
theorem points_separate {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [IsReduced A] (a b : A) (h : ∀ φ : A →ₐ[k] 𝕂, φ a = φ b) : a = b := by
  apply sub_eq_zero.mp
  exact points_separate_zero (k := k) (𝕂 := 𝕂) (a - b) (fun φ => by rw [map_sub, h φ, sub_self])

/-- Every nonempty basic constructible subset of a finite-type affine `k`-scheme contains a
`𝕂`-point. -/
theorem basic_constructible_point {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (D : PrimeSpectrum.BasicConstructibleSetData A) (hne : D.toSet.Nonempty) :
    ∃ φ : A →ₐ[k] 𝕂, algebraPoint φ ∈ D.toSet := by
  obtain ⟨x, hx⟩ := hne
  let I : Ideal A := Ideal.span (Set.range D.g)
  let J := I.radical
  have hg (i : Fin D.n) : D.g i ∈ x.asIdeal := hx.1 ⟨i, rfl⟩
  have hf : D.f ∉ x.asIdeal := by
    simpa [PrimeSpectrum.mem_zeroLocus] using hx.2
  have hI : I ≤ x.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hg i)
  have hJ : J ≤ x.asIdeal := (Ideal.radical_mono hI).trans_eq x.isPrime.isRadical.radical
  have : IsReduced (A ⧸ J) := (Ideal.isRadical_iff_quotient_reduced J).mp I.radical_isRadical
  have hn : Ideal.Quotient.mk J D.f ≠ 0 := by
    intro h
    exact hf (hJ (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hex : ∃ φ : (A ⧸ J) →ₐ[k] 𝕂, φ (Ideal.Quotient.mk J D.f) ≠ 0 := by
    by_contra! h
    exact hn (points_separate_zero (k := k) (𝕂 := 𝕂) _ h)
  obtain ⟨φ, hφ⟩ := hex
  let ψ : A →ₐ[k] 𝕂 := φ.comp (Ideal.Quotient.mkₐ k J)
  refine ⟨ψ, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := ha
    change φ (Ideal.Quotient.mk J (D.g i)) = 0
    have hmem : D.g i ∈ J := Ideal.le_radical (Ideal.subset_span (Set.mem_range_self i))
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  · simpa [PrimeSpectrum.mem_zeroLocus, algebraPoint, RingHom.mem_ker, ψ] using hφ

/-- Every nonempty constructible subset of a finite-type affine `k`-scheme contains a `𝕂`-point. -/
theorem constructible_point {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (D : Set (PrimeSpectrum A)) (hD : IsConstructible D) (hne : D.Nonempty) :
    ∃ φ : A →ₐ[k] 𝕂, algebraPoint φ ∈ D := by
  obtain ⟨S, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hD
  obtain ⟨x, hx⟩ := hne
  obtain ⟨d, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hd, hxd⟩ := Set.mem_iUnion.mp hx
  obtain ⟨φ, hφ⟩ := basic_constructible_point (k := k) (𝕂 := 𝕂) d ⟨x, hxd⟩
  exact ⟨φ, Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hd, hφ⟩⟩⟩

/-- Two constructible subsets of a finite-type affine `k`-scheme with the same `𝕂`-points are
equal. -/
theorem constructible_eq_of_points {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (D E : Set (PrimeSpectrum A)) (hD : IsConstructible D) (hE : IsConstructible E)
    (he : ∀ φ : A →ₐ[k] 𝕂, algebraPoint φ ∈ D ↔ algebraPoint φ ∈ E) : D = E := by
  have hsub (S T : Set (PrimeSpectrum A)) (hS : IsConstructible S) (hT : IsConstructible T)
      (hst : ∀ φ : A →ₐ[k] 𝕂, algebraPoint φ ∈ S → algebraPoint φ ∈ T) : S ⊆ T := by
    intro x hx
    by_contra hn
    obtain ⟨φ, hφ⟩ := constructible_point (k := k) (𝕂 := 𝕂) (S \ T) (hS.sdiff hT) ⟨x, hx, hn⟩
    exact hφ.2 (hst φ hφ.1)
  exact Set.Subset.antisymm (hsub D E hD hE (fun φ => (he φ).mp))
    (hsub E D hE hD (fun φ => (he φ).mpr))

/-- Nonvanishing at every `𝕂`-point detects units in any finite-type `k`-algebra. -/
theorem points_isUnit {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (a : A) :
    IsUnit a ↔ ∀ φ : A →ₐ[k] 𝕂, φ a ≠ 0 := by
  constructor
  · intro ha φ
    exact isUnit_iff_ne_zero.mp (ha.map φ.toRingHom)
  · intro ha
    by_contra hn
    have hI : Ideal.span ({a} : Set A) ≠ ⊤ := by
      intro htop
      exact hn (Ideal.span_singleton_eq_top.mp htop)
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hI
    let D : PrimeSpectrum.BasicConstructibleSetData A := ⟨1, 1, fun _ => a⟩
    have hne : D.toSet.Nonempty := by
      refine ⟨⟨m, hm.isPrime⟩, ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact hle (Ideal.subset_span (Set.mem_singleton a))
      · intro h
        exact hm.isPrime.one_notMem (h (Set.mem_singleton 1))
    obtain ⟨φ, hφ⟩ := basic_constructible_point (k := k) (𝕂 := 𝕂) D hne
    exact ha φ (hφ.1 ⟨0, rfl⟩)

end Points

/-! ### Reduced affine schemes of basic constructible sets -/

section BasicConstructibleSchemes

/-- The radical ideal generated by the defining equations of a basic constructible set. -/
def basicConstructibleIdeal {A : Type*} [CommRing A]
    (D : PrimeSpectrum.BasicConstructibleSetData A) : Ideal A :=
  (Ideal.span (Set.range D.g)).radical

/-- The reduced coordinate ring of the closed locus `V(D.g)`. -/
abbrev BasicClosedCoordinateRing {A : Type*} [CommRing A]
    (D : PrimeSpectrum.BasicConstructibleSetData A) :=
  A ⧸ basicConstructibleIdeal D

/-- The reduced coordinate ring of the basic constructible set `V(D.g) \ V(D.f)`. -/
abbrev BasicConstructibleCoordinateRing {A : Type*} [CommRing A]
    (D : PrimeSpectrum.BasicConstructibleSetData A) :=
  Localization.Away (Ideal.Quotient.mk (basicConstructibleIdeal D) D.f)

/-- The closed coordinate ring `BasicClosedCoordinateRing D` is reduced. -/
theorem basicClosedCoordinate_reduced {A : Type*} [CommRing A]
    (D : PrimeSpectrum.BasicConstructibleSetData A) :
    IsReduced (BasicClosedCoordinateRing D) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)

attribute [local instance] basicClosedCoordinate_reduced

/-- The coordinate ring `BasicConstructibleCoordinateRing D` is reduced. -/
theorem basicConstructibleCoordinate_reduced {A : Type*} [CommRing A]
    (D : PrimeSpectrum.BasicConstructibleSetData A) :
    IsReduced (BasicConstructibleCoordinateRing D) := inferInstance

/-- If `A` is of finite type over `k`, then `BasicConstructibleCoordinateRing D` is of finite
type over `k`. -/
theorem basicConstructibleCoordinate_finiteType {k : Type*} [CommRing k] {A : Type*} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A]
    (D : PrimeSpectrum.BasicConstructibleSetData A) :
    Algebra.FiniteType k (BasicConstructibleCoordinateRing D) := inferInstance

/-- The canonical ring homomorphism from `A` to `BasicConstructibleCoordinateRing D`. -/
def basicConstructibleRingHom {A : Type*} [CommRing A]
    (D : PrimeSpectrum.BasicConstructibleSetData A) :
    A →+* BasicConstructibleCoordinateRing D :=
  (algebraMap (BasicClosedCoordinateRing D) (BasicConstructibleCoordinateRing D)).comp
    (Ideal.Quotient.mk (basicConstructibleIdeal D))

/-- The canonical `k`-algebra homomorphism from `A` to `BasicConstructibleCoordinateRing D`. -/
def basicConstructibleCoordinateMap (k : Type*) [CommRing k] {A : Type*} [CommRing A]
    [Algebra k A] (D : PrimeSpectrum.BasicConstructibleSetData A) :
    A →ₐ[k] BasicConstructibleCoordinateRing D :=
  (IsScalarTower.toAlgHom k (BasicClosedCoordinateRing D) (BasicConstructibleCoordinateRing D)).comp
    (Ideal.Quotient.mkₐ k (basicConstructibleIdeal D))

/-- The defining equations of `D` vanish in `BasicConstructibleCoordinateRing D`. -/
theorem basicConstructibleCoordinateMap_equation (k : Type*) [CommRing k] {A : Type*} [CommRing A]
    [Algebra k A] (D : PrimeSpectrum.BasicConstructibleSetData A) (i : Fin D.n) :
    basicConstructibleCoordinateMap k D (D.g i) = 0 := by
  change algebraMap (BasicClosedCoordinateRing D) (BasicConstructibleCoordinateRing D)
    (Ideal.Quotient.mk (basicConstructibleIdeal D) (D.g i)) = 0
  have h : D.g i ∈ basicConstructibleIdeal D :=
    Ideal.le_radical (Ideal.subset_span (Set.mem_range_self i))
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]

/-- The distinguished nonvanishing element `D.f` becomes a unit in
`BasicConstructibleCoordinateRing D`. -/
theorem basicConstructibleCoordinateMap_denominator (k : Type*) [CommRing k] {A : Type*}
    [CommRing A] [Algebra k A] (D : PrimeSpectrum.BasicConstructibleSetData A) :
    IsUnit (basicConstructibleCoordinateMap k D D.f) := by
  change IsUnit (algebraMap (BasicClosedCoordinateRing D) (BasicConstructibleCoordinateRing D)
    (Ideal.Quotient.mk (basicConstructibleIdeal D) D.f))
  exact IsLocalization.Away.algebraMap_isUnit _

/-- Every `𝕂`-point of `BasicConstructibleCoordinateRing D` maps into `D.toSet`. -/
theorem basicConstructiblePoint_mem {k 𝕂 : Type} [Field k] [Field 𝕂] [Algebra k 𝕂]
    {A : Type*} [CommRing A] [Algebra k A]
    (D : PrimeSpectrum.BasicConstructibleSetData A)
    (φ : BasicConstructibleCoordinateRing D →ₐ[k] 𝕂) :
    algebraPoint (φ.comp (basicConstructibleCoordinateMap k D)) ∈ D.toSet := by
  constructor
  · rintro _ ⟨i, rfl⟩
    change φ (basicConstructibleCoordinateMap k D (D.g i)) = 0
    rw [basicConstructibleCoordinateMap_equation, map_zero]
  · have h := (basicConstructibleCoordinateMap_denominator k D).map φ.toRingHom
    simpa [PrimeSpectrum.mem_zeroLocus, algebraPoint, RingHom.mem_ker] using
      (isUnit_iff_ne_zero.mp h)

/-- The reduced affine scheme attached to a basic constructible set datum `D`. -/
def basicConstructibleScheme {A : Type*} [CommRing A]
    (D : PrimeSpectrum.BasicConstructibleSetData A) : Scheme :=
  Spec (.of (BasicConstructibleCoordinateRing D))

/-- The affine scheme `basicConstructibleScheme D` is reduced. -/
theorem basicConstructibleScheme_isReduced {A : Type*} [CommRing A]
    (D : PrimeSpectrum.BasicConstructibleSetData A) :
    AlgebraicGeometry.IsReduced (basicConstructibleScheme D) := by
  have := basicConstructibleCoordinate_reduced D
  unfold basicConstructibleScheme
  infer_instance

/-- The canonical locally closed immersion from `basicConstructibleScheme D` to `Spec A`. -/
def basicConstructibleInclusion {A : Type*} [CommRing A]
    (D : PrimeSpectrum.BasicConstructibleSetData A) :
    basicConstructibleScheme D ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (basicConstructibleRingHom D))

/-- The morphism `basicConstructibleInclusion D` is a locally closed immersion. -/
theorem basicConstructibleInclusion_isImmersion {A : Type*} [CommRing A]
    (D : PrimeSpectrum.BasicConstructibleSetData A) :
    IsImmersion (basicConstructibleInclusion D) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (basicConstructibleIdeal D)))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (BasicClosedCoordinateRing D) (BasicConstructibleCoordinateRing D)))) :=
    IsOpenImmersion.of_isLocalization (Ideal.Quotient.mk (basicConstructibleIdeal D) D.f)
  change IsImmersion (Spec.map (CommRingCat.ofHom
    ((algebraMap (BasicClosedCoordinateRing D) (BasicConstructibleCoordinateRing D)).comp
      (Ideal.Quotient.mk (basicConstructibleIdeal D)))))
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  infer_instance

/-- The set-theoretic range of `basicConstructibleInclusion D` is `D.toSet`. -/
theorem basicConstructibleInclusion_range {A : Type*} [CommRing A]
    (D : PrimeSpectrum.BasicConstructibleSetData A) :
    Set.range (basicConstructibleInclusion D) = D.toSet := by
  let I := basicConstructibleIdeal D
  let q := Ideal.Quotient.mk I D.f
  change Set.range (PrimeSpectrum.comap
    ((algebraMap (A ⧸ I) (Localization.Away q)).comp (Ideal.Quotient.mk I))) = _
  rw [PrimeSpectrum.comap_comp, Set.range_comp,
    PrimeSpectrum.localization_away_comap_range (Localization.Away q) q]
  have he : (PrimeSpectrum.basicOpen q : Set (PrimeSpectrum (A ⧸ I))) =
      PrimeSpectrum.comap (Ideal.Quotient.mk I) ⁻¹' (PrimeSpectrum.basicOpen D.f : Set _) := rfl
  rw [he, Set.image_preimage_eq_inter_range, range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker]
  have hI : PrimeSpectrum.zeroLocus (I : Set A) = PrimeSpectrum.zeroLocus (Set.range D.g) := by
    dsimp only [I, basicConstructibleIdeal]
    rw [PrimeSpectrum.zeroLocus_radical, PrimeSpectrum.zeroLocus_span]
  rw [hI]
  ext x
  simp only [Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus,
    Set.mem_sdiff, PrimeSpectrum.BasicConstructibleSetData.toSet, Set.singleton_subset_iff]
  tauto

/-- Every basic constructible set datum defines a constructible subset of the prime spectrum. -/
theorem basicConstructibleData_isConstructible {A : Type*} [CommRing A]
    (D : PrimeSpectrum.BasicConstructibleSetData A) : IsConstructible D.toSet := by
  have h := ({D} : PrimeSpectrum.ConstructibleSetData A).isConstructible_toSet
  simpa [PrimeSpectrum.ConstructibleSetData.toSet] using h

/-- An element of `A` that does not vanish at any prime in `D.toSet` maps to a unit in
`BasicConstructibleCoordinateRing D`. -/
theorem basicConstructibleRingHom_isUnit_of_subset {A : Type*} [CommRing A]
    (D : PrimeSpectrum.BasicConstructibleSetData A) (q : A)
    (hq : D.toSet ⊆ (PrimeSpectrum.zeroLocus {q})ᶜ) :
    IsUnit (basicConstructibleRingHom D q) := by
  by_contra hn
  have hI : Ideal.span ({basicConstructibleRingHom D q} : Set (BasicConstructibleCoordinateRing D)) ≠ ⊤ := by
    intro htop
    exact hn (Ideal.span_singleton_eq_top.mp htop)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hI
  let p : PrimeSpectrum (BasicConstructibleCoordinateRing D) := ⟨m, hm.isPrime⟩
  have hp : PrimeSpectrum.comap (basicConstructibleRingHom D) p ∈ D.toSet := by
    rw [← basicConstructibleInclusion_range D]
    exact ⟨p, rfl⟩
  have hnot := hq hp
  apply hnot
  intro a ha
  rcases Set.mem_singleton_iff.mp ha with rfl
  exact hle (Ideal.subset_span (Set.mem_singleton _))

end BasicConstructibleSchemes

/-! ### Graph projection immersions -/

section GraphProjectionImmersions

set_option maxHeartbeats 800000 in
/-- The graph algebra homomorphism `k[X_1, …, X_n, Y_1, …, Y_m] →ₐ[k] A` pairing `f` and `g`. -/
def polynomialGraphMap {k : Type} [CommRing k] {A : Type} [CommRing A] [Algebra k A] {n m : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] A) (g : MvPolynomial (Fin m) k →ₐ[k] A) :
    MvPolynomial (Fin n ⊕ Fin m) k →ₐ[k] A :=
  MvPolynomial.aeval (Sum.elim (fun i => f (MvPolynomial.X i)) (fun j => g (MvPolynomial.X j)))

/-- The rational graph section `k[X, Y] →ₐ[k] k[X]_q` sending `Y_j ↦ p_j / q`. -/
def principalGraphSection {k : Type} [CommRing k] {n m : ℕ}
    (p : Fin m → MvPolynomial (Fin n) k) (q : MvPolynomial (Fin n) k) :
    MvPolynomial (Fin n ⊕ Fin m) k →ₐ[k] Localization.Away q :=
  MvPolynomial.aeval (Sum.elim
    (fun i => algebraMap (MvPolynomial (Fin n) k) (Localization.Away q) (MvPolynomial.X i))
    (fun j => algebraMap _ _ (p j) * IsLocalization.Away.invSelf q))

/-- The localization lift `k[X]_q →ₐ[k] A` of `f` when `f q` is a unit. -/
def graphLocalizationLift {k : Type} [CommRing k] {A : Type} [CommRing A] [Algebra k A] {n : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] A) (q : MvPolynomial (Fin n) k) (hq : IsUnit (f q)) :
    Localization.Away q →ₐ[k] A :=
  IsLocalization.Away.liftAlgHom q hq

/-- The rational section composed with the localization lift recovers `polynomialGraphMap f g`. -/
theorem principalGraphSection_square {k : Type} [CommRing k] {A : Type} [CommRing A] [Algebra k A]
    {n m : ℕ} (f : MvPolynomial (Fin n) k →ₐ[k] A) (g : MvPolynomial (Fin m) k →ₐ[k] A)
    (p : Fin m → MvPolynomial (Fin n) k) (q : MvPolynomial (Fin n) k)
    (hq : IsUnit (f q)) (hr : ∀ j, g (MvPolynomial.X j) * f q = f (p j)) :
    (graphLocalizationLift f q hq).comp (principalGraphSection p q) = polynomialGraphMap f g := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i with
  | inl i =>
    simp only [AlgHom.comp_apply, principalGraphSection, polynomialGraphMap, MvPolynomial.aeval_X,
      Sum.elim_inl, graphLocalizationLift, IsLocalization.Away.liftAlgHom_apply,
      IsLocalization.Away.lift_eq]
    rfl
  | inr j =>
    simp only [AlgHom.comp_apply, principalGraphSection, polynomialGraphMap, MvPolynomial.aeval_X,
      Sum.elim_inr, map_mul, graphLocalizationLift, IsLocalization.Away.liftAlgHom_apply,
      IsLocalization.Away.lift_eq]
    have h := congrArg (IsLocalization.Away.lift q (g := f.toRingHom) hq)
      (IsLocalization.Away.mul_invSelf q (S := Localization.Away q))
    rw [map_mul, map_one, IsLocalization.Away.lift_eq] at h
    change f q * (IsLocalization.Away.lift q (g := f.toRingHom) hq) (IsLocalization.Away.invSelf q) = 1 at h
    change f (p j) * (IsLocalization.Away.lift q (g := f.toRingHom) hq) (IsLocalization.Away.invSelf q) = g (MvPolynomial.X j)
    rw [← hr j, mul_assoc, h, mul_one]

set_option maxHeartbeats 800000 in
/-- A coordinate projection of an immersed graph is an immersion when the remaining coordinates
satisfy a rational relation with invertible denominator. -/
theorem rational_graph_projection_isImmersion {k : Type} [CommRing k] {A : Type} [CommRing A]
    [Algebra k A] {n m : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] A) (g : MvPolynomial (Fin m) k →ₐ[k] A)
    (p : Fin m → MvPolynomial (Fin n) k) (q : MvPolynomial (Fin n) k)
    (hq : IsUnit (f q)) (hr : ∀ j, g (MvPolynomial.X j) * f q = f (p j))
    (hgraph : IsImmersion (Spec.map (CommRingCat.ofHom (polynomialGraphMap f g).toRingHom))) :
    IsImmersion (Spec.map (CommRingCat.ofHom f.toRingHom)) := by
  let L := graphLocalizationLift f q hq
  let S := principalGraphSection p q
  have hsquare : Spec.map (CommRingCat.ofHom L.toRingHom) ≫
      Spec.map (CommRingCat.ofHom S.toRingHom) =
      Spec.map (CommRingCat.ofHom (polynomialGraphMap f g).toRingHom) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (congrArg
      (fun a : MvPolynomial (Fin n ⊕ Fin m) k →ₐ[k] A => CommRingCat.ofHom a.toRingHom)
      (principalGraphSection_square f g p q hq hr))
  have : IsImmersion (Spec.map (CommRingCat.ofHom L.toRingHom)) := by
    have : IsImmersion (Spec.map (CommRingCat.ofHom L.toRingHom) ≫
        Spec.map (CommRingCat.ofHom S.toRingHom)) := hsquare.symm ▸ hgraph
    exact IsImmersion.of_comp (Spec.map (CommRingCat.ofHom L.toRingHom))
      (Spec.map (CommRingCat.ofHom S.toRingHom))
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (Fin n) k) (Localization.Away q)))) :=
    IsOpenImmersion.of_isLocalization q
  have he : L.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin n) k) (Localization.Away q)) = f := by
    exact AlgHom.ext (fun a => IsLocalization.Away.lift_eq q (g := f.toRingHom) hq a)
  have he' : Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom L.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin n) k) (Localization.Away q))) := by
    rw [← Spec.map_comp]
    exact (congrArg Spec.map (congrArg
      (fun a : MvPolynomial (Fin n) k →ₐ[k] A => CommRingCat.ofHom a.toRingHom) he)).symm
  rw [he']
  infer_instance

end GraphProjectionImmersions

/-! ### Rational spectrum graph loci and basic graph projections -/

section RationalSpectrumGraphs

/-- The locus of `𝕂`-tuples `(x, y)` where `q(x) ≠ 0` and `y_j * q(x) = p_j(x)` for all `j`. -/
def rationalTupleEquationSet {k 𝕂 : Type} [Field k] [Field 𝕂] [Algebra k 𝕂] {n m : ℕ}
    (p : Fin m → MvPolynomial (Fin n) k) (q : MvPolynomial (Fin n) k) :
    Set (Fin n ⊕ Fin m → 𝕂) :=
  {v | MvPolynomial.aeval (fun i => v (.inl i)) q ≠ 0 ∧
    ∀ j, v (.inr j) * MvPolynomial.aeval (fun i => v (.inl i)) q =
      MvPolynomial.aeval (fun i => v (.inl i)) (p j)}

/-- The basic constructible datum on `𝔸^(n+m)_k` cutting out `q(x) ≠ 0` and
`y_j * q(x) - p_j(x) = 0`. -/
def rationalSpectrumGraphData {k : Type} [CommRing k] {n m : ℕ}
    (p : Fin m → MvPolynomial (Fin n) k) (q : MvPolynomial (Fin n) k) :
    PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n ⊕ Fin m) k) where
  f := MvPolynomial.rename Sum.inl q
  n := m
  g j := MvPolynomial.X (Sum.inr j) * MvPolynomial.rename Sum.inl q - MvPolynomial.rename Sum.inl (p j)

/-- A `𝕂`-tuple belongs to `rationalSpectrumGraphData p q` iff it satisfies the corresponding
rational graph equations. -/
theorem rationalSpectrumGraphData_point {k 𝕂 : Type} [Field k] [Field 𝕂] [Algebra k 𝕂] {n m : ℕ}
    (p : Fin m → MvPolynomial (Fin n) k) (q : MvPolynomial (Fin n) k)
    (v : Fin n ⊕ Fin m → 𝕂) :
    tuplePoint v ∈ (rationalSpectrumGraphData p q).toSet ↔
      v ∈ rationalTupleEquationSet p q := by
  simp [rationalSpectrumGraphData, PrimeSpectrum.BasicConstructibleSetData.toSet,
    tuplePoint, PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff,
    RingHom.mem_ker, MvPolynomial.aeval_def, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_rename,
    rationalTupleEquationSet, Function.comp_def, and_comm, sub_eq_zero]

/-- The basic constructible datum on `𝔸^(n+m)_k` cutting out an inverse rational graph
`x_i * q(y) = p_i(y)`, `q(y) ≠ 0`. -/
def inverseRationalSpectrumGraphData {k : Type} [CommRing k] {n m : ℕ}
    (p : Fin n → MvPolynomial (Fin m) k) (q : MvPolynomial (Fin m) k) :
    PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n ⊕ Fin m) k) :=
  (rationalSpectrumGraphData p q).map (MvPolynomial.rename Sum.swap).toRingHom

/-- The nonvanishing polynomial of `inverseRationalSpectrumGraphData p q` is `q` in the second
block of variables. -/
theorem inverseRationalSpectrumGraphData_denominator {k : Type} [CommRing k] {n m : ℕ}
    (p : Fin n → MvPolynomial (Fin m) k) (q : MvPolynomial (Fin m) k) :
    (inverseRationalSpectrumGraphData p q).f = MvPolynomial.rename Sum.inr q := by
  change MvPolynomial.rename Sum.swap (MvPolynomial.rename Sum.inl q) = _
  rw [MvPolynomial.rename_rename]
  rfl

/-- The `i`-th defining equation of `inverseRationalSpectrumGraphData p q` is
`X_i * q(Y) - p_i(Y)`. -/
theorem inverseRationalSpectrumGraphData_equation {k : Type} [CommRing k] {n m : ℕ}
    (p : Fin n → MvPolynomial (Fin m) k) (q : MvPolynomial (Fin m) k) (i : Fin n) :
    (inverseRationalSpectrumGraphData p q).g i =
      MvPolynomial.X (.inl i) * MvPolynomial.rename Sum.inr q - MvPolynomial.rename Sum.inr (p i) := by
  simp only [inverseRationalSpectrumGraphData, PrimeSpectrum.BasicConstructibleSetData.map,
    rationalSpectrumGraphData, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    map_sub, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_rename]
  rfl

/-- A `𝕂`-tuple `(x, y)` belongs to `inverseRationalSpectrumGraphData p q` iff `(y, x)` satisfies
the rational equations given by `(p, q)`. -/
theorem inverseRationalSpectrumGraphData_point {k 𝕂 : Type} [Field k] [Field 𝕂] [Algebra k 𝕂]
    {n m : ℕ} (p : Fin n → MvPolynomial (Fin m) k) (q : MvPolynomial (Fin m) k)
    (x : Fin n → 𝕂) (y : Fin m → 𝕂) :
    tuplePoint (Sum.elim x y) ∈ (inverseRationalSpectrumGraphData p q).toSet ↔
      Sum.elim y x ∈ rationalTupleEquationSet p q := by
  rw [inverseRationalSpectrumGraphData, PrimeSpectrum.BasicConstructibleSetData.toSet_map]
  simp only [Set.mem_preimage]
  have hv : Sum.elim x y ∘ Sum.swap = Sum.elim y x := by
    funext i
    cases i <;> rfl
  have he : PrimeSpectrum.comap (MvPolynomial.rename (R := k) Sum.swap).toRingHom
      (tuplePoint (k := k) (Sum.elim x y)) = tuplePoint (k := k) (Sum.elim y x) := by
    ext P
    simp [tuplePoint, RingHom.mem_ker, MvPolynomial.aeval_def, MvPolynomial.eval₂_rename, hv]
  rw [he]
  exact rationalSpectrumGraphData_point p q _

end RationalSpectrumGraphs

/-! ### Coordinate projections of basic constructible graph pieces -/

section BasicGraphProjections

attribute [local instance] basicConstructibleCoordinate_reduced basicConstructibleCoordinate_finiteType

/-- The first coordinate projection `k[X_1, …, X_n] →ₐ[k] BasicConstructibleCoordinateRing D`. -/
def basicGraphLeft {k : Type} [CommRing k] {n m : ℕ}
    (D : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n ⊕ Fin m) k)) :
    MvPolynomial (Fin n) k →ₐ[k] BasicConstructibleCoordinateRing D :=
  (basicConstructibleCoordinateMap k D).comp (MvPolynomial.rename Sum.inl)

/-- The second coordinate projection `k[Y_1, …, Y_m] →ₐ[k] BasicConstructibleCoordinateRing D`. -/
def basicGraphRight {k : Type} [CommRing k] {n m : ℕ}
    (D : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n ⊕ Fin m) k)) :
    MvPolynomial (Fin m) k →ₐ[k] BasicConstructibleCoordinateRing D :=
  (basicConstructibleCoordinateMap k D).comp (MvPolynomial.rename Sum.inr)

/-- Pairing `basicGraphLeft D` and `basicGraphRight D` recovers the coordinate map of `D`. -/
theorem basicGraphMap_eq {k : Type} [CommRing k] {n m : ℕ}
    (D : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n ⊕ Fin m) k)) :
    polynomialGraphMap (basicGraphLeft D) (basicGraphRight D) =
      basicConstructibleCoordinateMap k D := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i <;> simp [polynomialGraphMap, basicGraphLeft, basicGraphRight]

/-- Pairing `basicGraphRight D` and `basicGraphLeft D` recovers the coordinate map of `D`
precomposed with swapping the two blocks of variables. -/
theorem basicGraphMap_swap_eq {k : Type} [CommRing k] {n m : ℕ}
    (D : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n ⊕ Fin m) k)) :
    polynomialGraphMap (basicGraphRight D) (basicGraphLeft D) =
      (basicConstructibleCoordinateMap k D).comp
        (MvPolynomial.renameEquiv k (Equiv.sumComm (Fin m) (Fin n))).toAlgHom := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i <;> simp [polynomialGraphMap, basicGraphLeft, basicGraphRight, MvPolynomial.renameEquiv]

set_option maxHeartbeats 1000000 in
/-- Containment of `D.toSet` in `rationalSpectrumGraphData p q` yields invertibility of `q` and
the rational graph relations in `BasicConstructibleCoordinateRing D`. -/
theorem basicGraphLeft_rational_relations {k 𝕂 : Type} [Field k] [Field 𝕂] [IsAlgClosed 𝕂]
    [Algebra k 𝕂] {n m : ℕ}
    (D : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n ⊕ Fin m) k))
    (p : Fin m → MvPolynomial (Fin n) k) (q : MvPolynomial (Fin n) k)
    (hD : D.toSet ⊆ (rationalSpectrumGraphData p q).toSet) :
    IsUnit (basicGraphLeft D q) ∧ ∀ j,
      basicGraphRight D (MvPolynomial.X j) * basicGraphLeft D q = basicGraphLeft D (p j) := by
  constructor
  · apply (points_isUnit (k := k) (𝕂 := 𝕂) _).mpr
    intro φ
    have h := (hD (basicConstructiblePoint_mem (𝕂 := 𝕂) D φ)).2
    have hn : (φ.comp (basicConstructibleCoordinateMap k D))
        ((rationalSpectrumGraphData p q).f) ≠ 0 := by
      intro hz
      apply h
      intro a ha
      rcases Set.mem_singleton_iff.mp ha with rfl
      exact hz
    exact hn
  · intro j
    refine points_separate (k := k) (𝕂 := 𝕂) (A := BasicConstructibleCoordinateRing D)
      (basicGraphRight D (MvPolynomial.X j) * basicGraphLeft D q) (basicGraphLeft D (p j)) ?_
    intro φ
    have h : (φ.comp (basicConstructibleCoordinateMap k D))
        ((rationalSpectrumGraphData p q).g j) = 0 :=
      (hD (basicConstructiblePoint_mem (𝕂 := 𝕂) D φ)).1 (Set.mem_range_self j)
    have h0 : φ (basicGraphRight D (MvPolynomial.X j)) * φ (basicGraphLeft D q) -
        φ (basicGraphLeft D (p j)) = 0 := by
      simpa only [rationalSpectrumGraphData, basicGraphLeft, basicGraphRight, AlgHom.comp_apply,
        MvPolynomial.rename_X, map_sub, map_mul] using h
    simpa only [map_mul] using sub_eq_zero.mp h0

set_option maxHeartbeats 1000000 in
/-- If `D.toSet` lies in a forward rational graph locus, the first projection on
`basicConstructibleScheme D` is an immersion. -/
theorem basicGraphLeft_isImmersion {k 𝕂 : Type} [Field k] [Field 𝕂] [IsAlgClosed 𝕂]
    [Algebra k 𝕂] {n m : ℕ}
    (D : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n ⊕ Fin m) k))
    (p : Fin m → MvPolynomial (Fin n) k) (q : MvPolynomial (Fin n) k)
    (hD : D.toSet ⊆ (rationalSpectrumGraphData p q).toSet) :
    IsImmersion (Spec.map (CommRingCat.ofHom (basicGraphLeft D).toRingHom)) := by
  obtain ⟨hq, hr⟩ := basicGraphLeft_rational_relations (𝕂 := 𝕂) D p q hD
  apply rational_graph_projection_isImmersion (basicGraphLeft D) (basicGraphRight D) p q hq hr
  rw [basicGraphMap_eq]
  exact basicConstructibleInclusion_isImmersion D

set_option maxHeartbeats 1000000 in
/-- Containment of `D.toSet` in `inverseRationalSpectrumGraphData p q` yields invertibility of
`q` and the inverse rational graph relations in `BasicConstructibleCoordinateRing D`. -/
theorem basicGraphRight_rational_relations {k 𝕂 : Type} [Field k] [Field 𝕂] [IsAlgClosed 𝕂]
    [Algebra k 𝕂] {n m : ℕ}
    (D : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n ⊕ Fin m) k))
    (p : Fin n → MvPolynomial (Fin m) k) (q : MvPolynomial (Fin m) k)
    (hD : D.toSet ⊆ (inverseRationalSpectrumGraphData p q).toSet) :
    IsUnit (basicGraphRight D q) ∧ ∀ i,
      basicGraphLeft D (MvPolynomial.X i) * basicGraphRight D q = basicGraphRight D (p i) := by
  constructor
  · apply (points_isUnit (k := k) (𝕂 := 𝕂) _).mpr
    intro φ
    have h := (hD (basicConstructiblePoint_mem (𝕂 := 𝕂) D φ)).2
    have hn : (φ.comp (basicConstructibleCoordinateMap k D))
        ((inverseRationalSpectrumGraphData p q).f) ≠ 0 := by
      intro hz
      apply h
      intro a ha
      rcases Set.mem_singleton_iff.mp ha with rfl
      exact hz
    rw [inverseRationalSpectrumGraphData_denominator] at hn
    exact hn
  · intro i
    refine points_separate (k := k) (𝕂 := 𝕂) (A := BasicConstructibleCoordinateRing D)
      (basicGraphLeft D (MvPolynomial.X i) * basicGraphRight D q) (basicGraphRight D (p i)) ?_
    intro φ
    have h := (hD (basicConstructiblePoint_mem (𝕂 := 𝕂) D φ)).1 (Set.mem_range_self i)
    change (φ.comp (basicConstructibleCoordinateMap k D))
      ((inverseRationalSpectrumGraphData p q).g i) = 0 at h
    rw [inverseRationalSpectrumGraphData_equation] at h
    have h0 : φ (basicGraphLeft D (MvPolynomial.X i)) * φ (basicGraphRight D q) -
        φ (basicGraphRight D (p i)) = 0 := by
      simpa only [basicGraphLeft, basicGraphRight, AlgHom.comp_apply, MvPolynomial.rename_X,
        map_sub, map_mul] using h
    simpa only [map_mul] using sub_eq_zero.mp h0

set_option maxHeartbeats 1000000 in
/-- If `D.toSet` lies in an inverse rational graph locus, the second projection on
`basicConstructibleScheme D` is an immersion. -/
theorem basicGraphRight_isImmersion {k 𝕂 : Type} [Field k] [Field 𝕂] [IsAlgClosed 𝕂]
    [Algebra k 𝕂] {n m : ℕ}
    (D : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n ⊕ Fin m) k))
    (p : Fin n → MvPolynomial (Fin m) k) (q : MvPolynomial (Fin m) k)
    (hD : D.toSet ⊆ (inverseRationalSpectrumGraphData p q).toSet) :
    IsImmersion (Spec.map (CommRingCat.ofHom (basicGraphRight D).toRingHom)) := by
  obtain ⟨hq, hr⟩ := basicGraphRight_rational_relations (𝕂 := 𝕂) D p q hD
  apply rational_graph_projection_isImmersion (basicGraphRight D) (basicGraphLeft D) p q hq hr
  rw [basicGraphMap_swap_eq]
  let e := MvPolynomial.renameEquiv k (Equiv.sumComm (Fin m) (Fin n))
  change IsImmersion (Spec.map (CommRingCat.ofHom
    ((basicConstructibleCoordinateMap k D).toRingHom.comp e.toAlgHom.toRingHom)))
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  have : IsImmersion (Spec.map (CommRingCat.ofHom (basicConstructibleCoordinateMap k D).toRingHom)) :=
    basicConstructibleInclusion_isImmersion D
  have : IsIso (CommRingCat.ofHom e.toAlgHom.toRingHom) :=
    inferInstanceAs (IsIso e.toRingEquiv.toCommRingCatIso.hom)
  infer_instance

end BasicGraphProjections

end SpecializingHK.PaperIII.Section4
