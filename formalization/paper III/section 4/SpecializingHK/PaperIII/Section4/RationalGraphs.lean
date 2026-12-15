import SpecializingHK.PaperIII.Section4.RationalGraphsAux1
import SpecializingHK.PaperIII.Section4.RationalGraphsAux2
import FubiniTheorems.Decomposition.SubordinateConstructiblePartitions
import Section7.FieldConstructibility

/-!
# Paper III, Section 4: rational graphs and constructible pieces over a base field `k`

This file generalizes the complex constructible-bijection and rational-graph decomposition
theorems of the pinned `FubiniTheorems` library from `ℂ` to an arbitrary algebraically closed
field `𝕂` of characteristic zero equipped with a subfield of parameters `k`:

* `constructible_eq_of_tuplePoints`: two constructible subsets of `Spec k[X_i]_{i ∈ ι}` (for
  finite `ι`) with the same `𝕂`-points are equal.
* `kdef_constructible` and `constructible_kdef`: equivalence between `k`-definable subsets of
  `𝕂^ι` (`KDef k`) and constructible subsets of `Spec k[X_i]_{i ∈ ι}` via `tuplePoint`.
* `bijection_pieces`: a `k`-definable bijection graph `G ⊆ 𝕂^(n+m)` is partitioned (on
  `𝕂`-points) by finitely many reduced basic constructible affine graph schemes over `k` whose
  left and right projections are immersions.
* `scalar_graph_pieces`: a `k`-definable single-valued scalar graph `Γ ⊆ 𝕂^n × 𝕂` has its
  domain partitioned by finitely many basic constructible pieces over `k` on each of which the
  function equals `p / q` with `p, q ∈ k[X_1, …, X_n]` and `q` nonvanishing everywhere on the piece.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SpecializingHK.PaperIII.Section4

open Classical FirstOrder FirstOrder.Language AlgebraicGeometry CategoryTheory Topology TopologicalSpace

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {k 𝕂 : Type} [Field k] [Field 𝕂] [IsAlgClosed 𝕂] [CharZero 𝕂] [Algebra k 𝕂]

/-! ### (1) Constructible equality from `𝕂`-points -/

omit [CharZero 𝕂] in
/-- Two constructible subsets of `Spec k[X_i]_{i ∈ ι}` (for finite `ι`) that contain the same
`𝕂`-points are equal. -/
theorem constructible_eq_of_tuplePoints {ι : Type} [Fintype ι]
    (C C' : Set (PrimeSpectrum (MvPolynomial ι k)))
    (hC : IsConstructible C) (hC' : IsConstructible C')
    (he : ∀ v : ι → 𝕂, tuplePoint v ∈ C ↔ tuplePoint v ∈ C') : C = C' := by
  apply constructible_eq_of_points (k := k) (𝕂 := 𝕂) C C' hC hC'
  intro φ
  rw [← tuplePoint_algHom φ]
  exact he (fun i => φ (MvPolynomial.X i))

/-! ### (2) Correspondence between `k`-definable sets and constructible sets over `k` -/

/-- The canonical ring isomorphism between `k` and its image subfield in `𝕂`. -/
def fieldRangeRingEquiv (k 𝕂 : Type) [Field k] [Field 𝕂] [Algebra k 𝕂] :
    k ≃+* (algebraMap k 𝕂).fieldRange :=
  RingEquiv.ofBijective
    ({ toFun := fun a => ⟨algebraMap k 𝕂 a, RingHom.mem_fieldRange_self _ a⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun x y => Subtype.ext (map_mul _ x y)
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun x y => Subtype.ext (map_add _ x y) } :
      k →+* (algebraMap k 𝕂).fieldRange)
    ⟨fun _ _ h => (algebraMap k 𝕂).injective (congrArg Subtype.val h),
      fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

omit [CharZero 𝕂] in
/-- Every `k`-definable subset of `𝕂^n` is cut out by a constructible subset of
`Spec k[X_1, …, X_n]`. -/
theorem kdef_constructible_fin {n : ℕ} (X : Set (Fin n → 𝕂)) (hX : KDef k X) :
    ∃ C : Set (PrimeSpectrum (MvPolynomial (Fin n) k)), IsConstructible C ∧
      ∀ v : Fin n → 𝕂, v ∈ X ↔ tuplePoint v ∈ C := by
  let E : Subfield 𝕂 := (algebraMap k 𝕂).fieldRange
  obtain ⟨S, hS, he⟩ := SpecialTransformations.Section7.field_definable_constructible E X hX
  let e : k ≃+* E := fieldRangeRingEquiv k 𝕂
  let f : MvPolynomial (Fin n) E →+* MvPolynomial (Fin n) k := MvPolynomial.map e.symm.toRingHom
  have hC : IsConstructible (PrimeSpectrum.comap f ⁻¹' S) :=
    hS.preimage (PrimeSpectrum.continuous_comap f)
      (fun _ _ _ => fun _ _ _ => NoetherianSpace.isCompact _)
  refine ⟨PrimeSpectrum.comap f ⁻¹' S, hC, ?_⟩
  intro v
  have hp : PrimeSpectrum.comap f (tuplePoint v) =
      SpecialTransformations.Section7.fieldTuplePrime E v := by
    ext p
    have hcomp : (algebraMap k 𝕂).comp e.symm.toRingHom = E.subtype := by
      ext x
      change algebraMap k 𝕂 (e.symm x) = x.val
      exact congrArg Subtype.val (e.apply_symm_apply x)
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, tuplePoint,
      SpecialTransformations.Section7.fieldTuplePrime, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def,
      f, MvPolynomial.eval₂_map, hcomp]
    rfl
  change v ∈ X ↔ PrimeSpectrum.comap f (tuplePoint v) ∈ S
  rw [hp]
  exact he v

omit [CharZero 𝕂] in
/-- Every `k`-definable subset of `𝕂^ι` (for finite `ι`) is cut out by a constructible subset of
`Spec k[X_i]_{i ∈ ι}`. -/
theorem kdef_constructible {ι : Type} [Fintype ι] (X : Set (ι → 𝕂)) (hX : KDef k X) :
    ∃ C : Set (PrimeSpectrum (MvPolynomial ι k)), IsConstructible C ∧
      ∀ v : ι → 𝕂, v ∈ X ↔ tuplePoint v ∈ C := by
  let e := Fintype.equivFin ι
  let X' : Set (Fin (Fintype.card ι) → 𝕂) := {v | v ∘ e ∈ X}
  have hX' : KDef k X' := hX.preimage_comp e
  obtain ⟨C, hC, he⟩ := kdef_constructible_fin (k := k) X' hX'
  let r : MvPolynomial (Fin (Fintype.card ι)) k →+* MvPolynomial ι k :=
    (MvPolynomial.rename e.symm).toRingHom
  have hpre : IsConstructible (PrimeSpectrum.comap r ⁻¹' C) :=
    hC.preimage (PrimeSpectrum.continuous_comap r)
      (fun _ _ _ => fun _ _ _ => NoetherianSpace.isCompact _)
  refine ⟨PrimeSpectrum.comap r ⁻¹' C, hpre, ?_⟩
  intro v
  have hp : PrimeSpectrum.comap r (tuplePoint v) = tuplePoint (v ∘ e.symm) := by
    ext p
    simp [r, tuplePoint, RingHom.mem_ker, MvPolynomial.aeval_def, MvPolynomial.eval₂_rename]
  change v ∈ X ↔ PrimeSpectrum.comap r (tuplePoint v) ∈ C
  rw [hp, ← he]
  have hv : (v ∘ e.symm) ∘ e = v := by
    funext i
    exact congrArg v (e.symm_apply_apply i)
  change v ∈ X ↔ (v ∘ e.symm) ∘ e ∈ X
  rw [hv]

omit [IsAlgClosed 𝕂] [CharZero 𝕂] in
/-- The set of `𝕂`-points of a basic constructible set over `k` is `k`-definable. -/
theorem basicConstructible_kdef {ι : Type}
    (D : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial ι k)) :
    KDef k {v : ι → 𝕂 | tuplePoint v ∈ D.toSet} := by
  have hg : KDef k {v : ι → 𝕂 | ∀ i : Fin D.n, MvPolynomial.aeval v (D.g i) = 0} := by
    rw [Set.ofPred_forall]
    exact Set.definable_iInter_of_finite (fun i => polynomial_zeroSet_kdef (D.g i))
  unfold KDef
  convert hg.inter (polynomial_zeroSet_kdef (k := k) (𝕂 := 𝕂) D.f).compl using 1
  ext v
  simp [PrimeSpectrum.BasicConstructibleSetData.toSet, PrimeSpectrum.mem_zeroLocus,
    tuplePoint, Set.range_subset_iff, RingHom.mem_ker]

omit [IsAlgClosed 𝕂] [CharZero 𝕂] in
/-- The set of `𝕂`-points of any constructible subset of `Spec k[X_i]_{i ∈ ι}` is `k`-definable. -/
theorem constructible_kdef {ι : Type}
    (C : Set (PrimeSpectrum (MvPolynomial ι k))) (hC : IsConstructible C) :
    KDef k {v : ι → 𝕂 | tuplePoint v ∈ C} := by
  obtain ⟨S, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hC
  have h := Set.definable_iUnion_of_finite
    (fun d : S => basicConstructible_kdef (k := k) (𝕂 := 𝕂) d.val)
  unfold KDef
  convert h using 1
  ext v
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨d, hd, hv⟩ => ⟨⟨d, hd⟩, hv⟩, fun ⟨d, hv⟩ => ⟨d.val, d.property, hv⟩⟩

/-! ### (3) Constructible bijection pieces -/

/-- A `k`-definable bijection graph admits a finite disjoint basic constructible partition on the
scheme level, subordinate to fixed forward and inverse rational graph descriptions. -/
theorem bijection_basic_rational_graph_partition {n m : ℕ}
    (G : Set (Fin n ⊕ Fin m → 𝕂)) (hG : KDef k G)
    (hu : ∀ (x : Fin n → 𝕂) (y z : Fin m → 𝕂),
      Sum.elim x y ∈ G → Sum.elim x z ∈ G → y = z)
    (hv : ∀ (y : Fin m → 𝕂) (x z : Fin n → 𝕂),
      Sum.elim x y ∈ G → Sum.elim z y ∈ G → x = z) :
    ∃ Z : Set (PrimeSpectrum (MvPolynomial (Fin n ⊕ Fin m) k)),
      IsConstructible Z ∧ (∀ v, v ∈ G ↔ tuplePoint v ∈ Z) ∧
      ∃ (J : Type) (_ : Fintype J)
        (D : J → PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n ⊕ Fin m) k))
        (r : J → (Fin m → MvPolynomial (Fin n) k) × MvPolynomial (Fin n) k)
        (s : J → (Fin n → MvPolynomial (Fin m) k) × MvPolynomial (Fin m) k),
        (∀ j, (D j).toSet ⊆ Z ∩
          ((rationalSpectrumGraphData (r j).1 (r j).2).toSet ∩
            (inverseRationalSpectrumGraphData (s j).1 (s j).2).toSet)) ∧
        ∀ x, x ∈ Z ↔ ∃! j, x ∈ (D j).toSet := by
  obtain ⟨Z, hZ, heZ⟩ := kdef_constructible (k := k) G hG
  obtain ⟨s, t, hst⟩ := definable_bijection_finite_rational_cover (k := k) G hG hu hv
  let I := ↥s × ↥t
  let C : I → Set (PrimeSpectrum (MvPolynomial (Fin n ⊕ Fin m) k)) := fun i =>
    (rationalSpectrumGraphData i.1.val.1 i.1.val.2).toSet ∩
      (inverseRationalSpectrumGraphData i.2.val.1 i.2.val.2).toSet
  have hC (i : I) : IsConstructible (C i) :=
    (basicConstructibleData_isConstructible _).inter (basicConstructibleData_isConstructible _)
  have hpoint (φ : MvPolynomial (Fin n ⊕ Fin m) k →ₐ[k] 𝕂)
      (hφ : algebraPoint φ ∈ Z) : ∃ i, algebraPoint φ ∈ C i := by
    let x : Fin n → 𝕂 := fun i => φ (MvPolynomial.X (.inl i))
    let y : Fin m → 𝕂 := fun j => φ (MvPolynomial.X (.inr j))
    have htuple : tuplePoint (k := k) (Sum.elim x y) = algebraPoint φ := by
      have he : Sum.elim x y = (fun i => φ (MvPolynomial.X i)) := by
        funext i
        cases i <;> rfl
      rw [he]
      exact tuplePoint_algHom φ
    have hxy : Sum.elim x y ∈ G := (heZ _).mpr (htuple.symm ▸ hφ)
    obtain ⟨r, hr, u, hu, hforward, hinverse⟩ := hst x y hxy
    refine ⟨(⟨r, hr⟩, ⟨u, hu⟩), ?_⟩
    change algebraPoint φ ∈ (rationalSpectrumGraphData r.1 r.2).toSet ∩
      (inverseRationalSpectrumGraphData u.1 u.2).toSet
    rw [← htuple]
    exact ⟨(rationalSpectrumGraphData_point r.1 r.2 _).mpr hforward,
      (inverseRationalSpectrumGraphData_point u.1 u.2 x y).mpr hinverse⟩
  have hfull (x : PrimeSpectrum (MvPolynomial (Fin n ⊕ Fin m) k)) (hx : x ∈ Z) :
      ∃ i, x ∈ C i := by
    by_contra hn
    let U := ⋃ i, C i
    have hU : IsConstructible U := IsConstructible.iUnion hC
    have hnx : x ∉ U := by simpa only [U, Set.mem_iUnion] using hn
    obtain ⟨φ, hφ⟩ := constructible_point (k := k) (𝕂 := 𝕂) (Z \ U) (hZ.sdiff hU) ⟨x, hx, hnx⟩
    obtain ⟨i, hi⟩ := hpoint φ hφ.1
    exact hφ.2 (Set.mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨J, hJ, D, select, hsub, hpartition⟩ :=
    DiamondIntegral.Section5.finite_subordinate_basic_partition Z hZ C hC hfull
  exact ⟨Z, hZ, heZ, J, hJ, D, (fun j => (select j).1.val), (fun j => (select j).2.val),
    hsub, hpartition⟩

/-- Every `k`-definable bijection graph `G ⊆ 𝕂^(n+m)` is partitioned (on `𝕂`-points) by finitely
many reduced basic constructible affine graph schemes over `k` whose left and right projections to
`𝔸^n_k` and `𝔸^m_k` are immersions. -/
theorem bijection_pieces {n m : ℕ}
    (G : Set (Fin n ⊕ Fin m → 𝕂)) (hG : KDef k G)
    (hu : ∀ (x : Fin n → 𝕂) (y z : Fin m → 𝕂),
      Sum.elim x y ∈ G → Sum.elim x z ∈ G → y = z)
    (hv : ∀ (y : Fin m → 𝕂) (x z : Fin n → 𝕂),
      Sum.elim x y ∈ G → Sum.elim z y ∈ G → x = z) :
    ∃ (J : Type) (_ : Fintype J)
      (D : J → PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n ⊕ Fin m) k)),
      (∀ j, IsImmersion (Spec.map (CommRingCat.ofHom (basicGraphLeft (D j)).toRingHom)) ∧
        IsImmersion (Spec.map (CommRingCat.ofHom (basicGraphRight (D j)).toRingHom))) ∧
      (∀ j, AlgebraicGeometry.IsReduced (basicConstructibleScheme (D j))) ∧
      (∀ j v, tuplePoint v ∈ (D j).toSet → v ∈ G) ∧
      ∀ v, v ∈ G ↔ ∃! j, tuplePoint v ∈ (D j).toSet := by
  obtain ⟨Z, hZ, heZ, J, hJ, D, r, s, hsub, hpartition⟩ :=
    bijection_basic_rational_graph_partition (k := k) G hG hu hv
  refine ⟨J, hJ, D, ?_, (fun j => basicConstructibleScheme_isReduced (D j)), ?_, ?_⟩
  · intro j
    exact ⟨basicGraphLeft_isImmersion (𝕂 := 𝕂) (D j) (r j).1 (r j).2 (fun x hx => (hsub j hx).2.1),
      basicGraphRight_isImmersion (𝕂 := 𝕂) (D j) (s j).1 (s j).2 (fun x hx => (hsub j hx).2.2)⟩
  · intro j v hv
    exact (heZ v).mpr (hsub j hv).1
  · intro v
    exact (heZ v).trans (hpartition (tuplePoint v))

/-! ### (4) Scalar rational graph pieces -/

/-- A single-valued `k`-definable scalar graph `Γ ⊆ 𝕂^n × 𝕂` admits a finite partition of its
domain into basic constructible pieces over `k`, on each of which the output is given by a
rational function `p / q` with `p, q ∈ k[X_1, …, X_n]` and `q` nonvanishing everywhere on the
piece. -/
theorem scalar_graph_pieces {n : ℕ}
    (Γ : Set (Fin n ⊕ Fin 1 → 𝕂)) (hΓ : KDef k Γ)
    (hu : ∀ (x : Fin n → 𝕂) (y z : 𝕂),
      Sum.elim x (fun _ => y) ∈ Γ → Sum.elim x (fun _ => z) ∈ Γ → y = z) :
    ∃ (J : Type) (_ : Fintype J)
      (D : J → PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n) k))
      (p q : J → MvPolynomial (Fin n) k),
      (∀ j, (D j).toSet ⊆ (PrimeSpectrum.zeroLocus {q j})ᶜ) ∧
      (∀ j, IsUnit (basicConstructibleCoordinateMap k (D j) (q j))) ∧
      (∀ j (x : Fin n → 𝕂), tuplePoint x ∈ (D j).toSet →
        MvPolynomial.aeval x (q j) ≠ 0 ∧
        Sum.elim x (fun _ => MvPolynomial.aeval x (p j) / MvPolynomial.aeval x (q j)) ∈ Γ ∧
        ∀ y : 𝕂, Sum.elim x (fun _ => y) ∈ Γ →
          y = MvPolynomial.aeval x (p j) / MvPolynomial.aeval x (q j)) ∧
      ∀ x : Fin n → 𝕂, (∃ y : 𝕂, Sum.elim x (fun _ => y) ∈ Γ) ↔
        ∃! j, tuplePoint x ∈ (D j).toSet := by
  let X : Set (Fin n → 𝕂) := {x | ∃ y : 𝕂, Sum.elim x (fun _ => y) ∈ Γ}
  have hX_eq : X = (fun v : Fin n ⊕ Fin 1 → 𝕂 => v ∘ Sum.inl) '' Γ := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨Sum.elim x (fun _ => y), hy, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v (.inr 0), ?_⟩
      convert hv using 1
      funext i
      cases i with
      | inl i => rfl
      | inr l => exact congrArg (fun l => v (.inr l)) (Subsingleton.elim 0 l)
  have hX : KDef k X := hX_eq ▸ hΓ.image_comp Sum.inl
  obtain ⟨Z, hZ, heZ⟩ := kdef_constructible (k := k) X hX
  obtain ⟨s, hs⟩ := definable_scalar_graph_finite_rational_cover (k := k) Γ hΓ hu
  let U : ↥s → Set (Fin n → 𝕂) := fun pq =>
    {x | ∃ y : 𝕂, Sum.elim x (fun _ => y) ∈ Γ ∧
      MvPolynomial.aeval x pq.val.2 ≠ 0 ∧
      y * MvPolynomial.aeval x pq.val.2 = MvPolynomial.aeval x pq.val.1}
  have hU (pq : ↥s) : KDef k (U pq) := by
    have hEq : U pq = (fun v : Fin n ⊕ Fin 1 → 𝕂 => v ∘ Sum.inl) ''
        (Γ ∩ rationalTupleEquationSet (fun _ : Fin 1 => pq.val.1) pq.val.2) := by
      ext x
      constructor
      · rintro ⟨y, hyΓ, hq, hpq⟩
        refine ⟨Sum.elim x (fun _ => y), ⟨hyΓ, hq, fun _ => hpq⟩, rfl⟩
      · rintro ⟨v, ⟨hvΓ, hq, hpq⟩, rfl⟩
        refine ⟨v (.inr 0), ?_, hq, hpq 0⟩
        convert hvΓ using 1
        funext i
        cases i with
        | inl i => rfl
        | inr l => exact congrArg (fun l => v (.inr l)) (Subsingleton.elim 0 l)
    rw [hEq]
    exact (hΓ.inter (rationalTupleEquationSet_kdef _ _)).image_comp Sum.inl
  have hC0_ex (pq : ↥s) := kdef_constructible (k := k) (U pq) (hU pq)
  choose C0 hC0 heC0 using hC0_ex
  let openDom (q : MvPolynomial (Fin n) k) : Set (PrimeSpectrum (MvPolynomial (Fin n) k)) :=
    (PrimeSpectrum.zeroLocus {q})ᶜ
  have hopenDom (q : MvPolynomial (Fin n) k) : IsConstructible (openDom q) := by
    have he : openDom q =
        (⟨q, 0, Fin.elim0⟩ : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n) k)).toSet := by
      ext z
      simp [openDom, PrimeSpectrum.BasicConstructibleSetData.toSet, PrimeSpectrum.mem_zeroLocus]
    rw [he]
    exact basicConstructibleData_isConstructible _
  let C : ↥s → Set (PrimeSpectrum (MvPolynomial (Fin n) k)) := fun pq =>
    C0 pq ∩ openDom pq.val.2
  have hC (pq : ↥s) : IsConstructible (C pq) := (hC0 pq).inter (hopenDom pq.val.2)
  have hC_pt (pq : ↥s) (x : Fin n → 𝕂) : tuplePoint x ∈ C pq ↔ x ∈ U pq := by
    constructor
    · intro hx
      exact (heC0 pq x).mpr hx.1
    · intro hx
      refine ⟨(heC0 pq x).mp hx, ?_⟩
      rcases hx with ⟨_, _, hq, _⟩
      simpa [openDom, PrimeSpectrum.mem_zeroLocus, tuplePoint, RingHom.mem_ker] using hq
  have hfull (z : PrimeSpectrum (MvPolynomial (Fin n) k)) (hz : z ∈ Z) :
      ∃ pq : ↥s, z ∈ C pq := by
    by_contra hn
    let W := ⋃ pq : ↥s, C pq
    have hW : IsConstructible W := IsConstructible.iUnion hC
    have hnz : z ∉ W := by simpa only [W, Set.mem_iUnion] using hn
    obtain ⟨φ, hφ⟩ := constructible_point (k := k) (𝕂 := 𝕂) (Z \ W) (hZ.sdiff hW) ⟨z, hz, hnz⟩
    let x : Fin n → 𝕂 := fun i => φ (MvPolynomial.X i)
    have htx : tuplePoint (k := k) x = algebraPoint φ := tuplePoint_algHom φ
    have hxX : x ∈ X := (heZ x).mpr (htx.symm ▸ hφ.1)
    obtain ⟨y, hy⟩ := hxX
    obtain ⟨pq, hpq, hq, hpq_eq⟩ := hs x y hy
    have hmem : tuplePoint x ∈ C ⟨pq, hpq⟩ := (hC_pt ⟨pq, hpq⟩ x).mpr ⟨y, hy, hq, hpq_eq⟩
    exact hφ.2 (Set.mem_iUnion.mpr ⟨⟨pq, hpq⟩, htx ▸ hmem⟩)
  obtain ⟨J, hJ, D, select, hsub, hpartition⟩ :=
    DiamondIntegral.Section5.finite_subordinate_basic_partition Z hZ C hC hfull
  let p : J → MvPolynomial (Fin n) k := fun j => (select j).val.1
  let q : J → MvPolynomial (Fin n) k := fun j => (select j).val.2
  have hq_sub (j : J) : (D j).toSet ⊆ (PrimeSpectrum.zeroLocus {q j})ᶜ :=
    fun z hz => (hsub j hz).2.2
  refine ⟨J, hJ, D, p, q, hq_sub, ?_, ?_, ?_⟩
  · intro j
    exact basicConstructibleRingHom_isUnit_of_subset (D j) (q j) (hq_sub j)
  · intro j x hx
    have hxU : x ∈ U (select j) := (hC_pt (select j) x).mp (hsub j hx).2
    obtain ⟨y0, hy0, hq0, heq0⟩ := hxU
    have hy0_eq : y0 = MvPolynomial.aeval x (p j) / MvPolynomial.aeval x (q j) :=
      (eq_div_iff hq0).mpr heq0
    refine ⟨hq0, hy0_eq ▸ hy0, ?_⟩
    intro y hy
    exact (hu x y y0 hy hy0).trans hy0_eq
  · intro x
    exact (heZ x).trans (hpartition (tuplePoint x))

end SpecializingHK.PaperIII.Section4
