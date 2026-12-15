import SpecializingHK.PaperIII.Section4.ComparisonAux1

/-!
# Paper III, Section 4: auxiliary lemmas for comparison (part 2)

Geometric building blocks for the comparison theorems in `Comparison.lean`:

* Basic constructible affine graph pieces as varieties (`basicConstructibleVariety`), exact
  characterization of the `𝕂`-points in the ranges of `basicGraphLeft` and `basicGraphRight`
  (`basicGraphLeft_range_tuplePoint`, `basicGraphRight_range_tuplePoint`), and Nullstellensatz
  equality of morphisms and elements (`basicConstructible_eq_of_points`,
  `basicConstructible_specMap_eq_of_points`).
* Zero-padded tagged closed embeddings `padEmb` for `defClass_add`.
* Identification `Aff k m ×_{Spec k} Aff k 1 ≅ Aff k (m + 1)` (`affProdLineIso`), the induced
  immersion of `(Y × 𝔸^1)_red` (`timesLineToAff`), and the shear automorphism `shearIso` for
  `defClass_timesLine`.
* Polynomial graph closed embeddings `polyGraphMap` for `defClass_ofCons`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open DiamondIntegral.Section5
open scoped TensorProduct

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] basicConstructibleCoordinate_reduced
  basicConstructibleCoordinate_finiteType
  basicConstructibleScheme_isReduced
  reducedPullback_isReduced
  schemeReductionMap_isClosedImmersion

/-! ### Basic constructible graph pieces -/

section BasicGraphPieces

variable {k 𝕂 : Type} [Field k] [Field 𝕂] [IsAlgClosed 𝕂] [Algebra k 𝕂]

/-- The reduced basic constructible affine graph scheme `basicConstructibleScheme B` as a variety
over `k`. -/
def basicConstructibleVariety {m₁ m₂ : ℕ}
    (B : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin m₁ ⊕ Fin m₂) k)) :
    Variety k where
  X := basicConstructibleScheme B
  str := Spec.map (CommRingCat.ofHom (algebraMap k (BasicConstructibleCoordinateRing B)))
  lft := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr (basicConstructibleCoordinate_finiteType B)
  compact := by
    unfold basicConstructibleScheme
    infer_instance
  sep := inferInstance
  red := basicConstructibleScheme_isReduced B

/-- The left graph projection from `basicConstructibleScheme B` is a `k`-morphism. -/
theorem basicGraphLeft_over {m₁ m₂ : ℕ}
    (B : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin m₁ ⊕ Fin m₂) k)) :
    Spec.map (CommRingCat.ofHom (basicGraphLeft B).toRingHom) ≫ affStr k m₁ =
      (basicConstructibleVariety B).str := by
  unfold affStr basicConstructibleVariety
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x => (basicGraphLeft B).commutes x)

/-- The right graph projection from `basicConstructibleScheme B` is a `k`-morphism. -/
theorem basicGraphRight_over {m₁ m₂ : ℕ}
    (B : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin m₁ ⊕ Fin m₂) k)) :
    Spec.map (CommRingCat.ofHom (basicGraphRight B).toRingHom) ≫ affStr k m₂ =
      (basicConstructibleVariety B).str := by
  unfold affStr basicConstructibleVariety
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x => (basicGraphRight B).commutes x)

/-- Evaluating `graphLocalizationLift` on `algebraMap _ _ a` recovers `f a`. -/
theorem graphLocalizationLift_algebraMap {A : Type} [CommRing A] [Algebra k A] {n : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] A) (q : MvPolynomial (Fin n) k) (hq : IsUnit (f q))
    (a : MvPolynomial (Fin n) k) :
    graphLocalizationLift f q hq (algebraMap (MvPolynomial (Fin n) k) (Localization.Away q) a) =
      f a :=
  IsLocalization.Away.lift_eq q (g := f.toRingHom) hq a

set_option maxHeartbeats 1200000 in
/-- The `𝕂`-points in the image of `basicGraphLeft B` (on a forward rational graph piece) are
precisely the projections of `𝕂`-points of `B`. -/
theorem basicGraphLeft_range_tuplePoint {m₁ m₂ : ℕ}
    (B : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin m₁ ⊕ Fin m₂) k))
    (p : Fin m₂ → MvPolynomial (Fin m₁) k) (q : MvPolynomial (Fin m₁) k)
    (hB : B.toSet ⊆ (rationalSpectrumGraphData p q).toSet)
    (x : Fin m₁ → 𝕂) :
    tuplePoint (k := k) x ∈
        Set.range (Spec.map (CommRingCat.ofHom (basicGraphLeft B).toRingHom)) ↔
      ∃ y : Fin m₂ → 𝕂, tuplePoint (k := k) (Sum.elim x y) ∈ B.toSet := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hq, hr⟩ := basicGraphLeft_rational_relations (𝕂 := 𝕂) B p q hB
    let L_B := graphLocalizationLift (basicGraphLeft B) q hq
    let S := principalGraphSection p q
    have hLB_S : L_B.comp S = basicConstructibleCoordinateMap k B := by
      rw [principalGraphSection_square (basicGraphLeft B) (basicGraphRight B) p q hq hr,
        basicGraphMap_eq]
    have hLB_alg : L_B.toRingHom.comp (algebraMap (MvPolynomial (Fin m₁) k) (Localization.Away q)) =
        (basicGraphLeft B).toRingHom :=
      RingHom.ext (fun a => graphLocalizationLift_algebraMap (basicGraphLeft B) q hq a)
    have hq_ne : MvPolynomial.aeval x q ≠ 0 := by
      intro h0
      have hmem : q ∈ (tuplePoint (k := k) x).asIdeal := h0
      rw [← hz] at hmem
      have hmem' : basicGraphLeft B q ∈ z.asIdeal := hmem
      exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem z.asIdeal hmem' hq)
    have hq_x : IsUnit (MvPolynomial.aeval x q) := isUnit_iff_ne_zero.mpr hq_ne
    let y : Fin m₂ → 𝕂 := fun j => MvPolynomial.aeval x (p j) / MvPolynomial.aeval x q
    let L_x := graphLocalizationLift (MvPolynomial.aeval x) q hq_x
    have hy_rel : ∀ j, MvPolynomial.aeval (R := k) y (MvPolynomial.X j) * MvPolynomial.aeval x q =
        MvPolynomial.aeval x (p j) := fun j => by
      simp [y, div_mul_cancel₀ _ hq_ne]
    have hLx_S : L_x.comp S = MvPolynomial.aeval (Sum.elim x y) := by
      rw [principalGraphSection_square (MvPolynomial.aeval x) (MvPolynomial.aeval y) p q hq_x hy_rel]
      apply MvPolynomial.algHom_ext
      intro i
      cases i <;> simp [polynomialGraphMap]
    let p₁ : PrimeSpectrum (Localization.Away q) := PrimeSpectrum.comap L_B.toRingHom z
    let p₂ : PrimeSpectrum (Localization.Away q) := algebraPoint L_x
    have hp_eq : p₁ = p₂ := by
      apply PrimeSpectrum.localization_comap_injective (Localization.Away q) (.powers q)
      have h1 : PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin m₁) k) (Localization.Away q)) p₁ =
          tuplePoint (k := k) x := by
        change PrimeSpectrum.comap (algebraMap _ _) (PrimeSpectrum.comap L_B.toRingHom z) = _
        rw [← PrimeSpectrum.comap_comp_apply, hLB_alg]
        exact hz
      have h2 : PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin m₁) k) (Localization.Away q)) p₂ =
          tuplePoint (k := k) x := by
        apply PrimeSpectrum.ext
        ext a
        change L_x (algebraMap _ _ a) = 0 ↔ MvPolynomial.aeval x a = 0
        rw [graphLocalizationLift_algebraMap]
      exact h1.trans h2.symm
    have hq_eq : basicConstructibleInclusion B z = tuplePoint (k := k) (Sum.elim x y) := by
      have h1 : PrimeSpectrum.comap S.toRingHom p₁ = basicConstructibleInclusion B z := by
        have hcomp : L_B.toRingHom.comp S.toRingHom = basicConstructibleRingHom B := by
          exact congrArg AlgHom.toRingHom hLB_S
        change PrimeSpectrum.comap S.toRingHom (PrimeSpectrum.comap L_B.toRingHom z) = _
        rw [← PrimeSpectrum.comap_comp_apply, hcomp]
        rfl
      have h2 : PrimeSpectrum.comap S.toRingHom p₂ = tuplePoint (k := k) (Sum.elim x y) := by
        apply PrimeSpectrum.ext
        ext a
        change L_x (S a) = 0 ↔ MvPolynomial.aeval (Sum.elim x y) a = 0
        have := congrArg (fun f : MvPolynomial (Fin m₁ ⊕ Fin m₂) k →ₐ[k] 𝕂 => f a) hLx_S
        simpa using congrArg (· = 0) this
      rw [← h1, hp_eq, h2]
    refine ⟨y, ?_⟩
    rw [← hq_eq, ← basicConstructibleInclusion_range B]
    exact ⟨z, rfl⟩
  · rintro ⟨y, hxy⟩
    obtain ⟨z, hz⟩ := (basicConstructibleInclusion_range B).superset hxy
    refine ⟨z, ?_⟩
    change PrimeSpectrum.comap ((basicConstructibleRingHom B).comp
      (MvPolynomial.rename (R := k) (Sum.inl : Fin m₁ → Fin m₁ ⊕ Fin m₂)).toRingHom) z =
        tuplePoint (k := k) x
    rw [PrimeSpectrum.comap_comp_apply]
    change PrimeSpectrum.comap (MvPolynomial.rename (R := k) Sum.inl).toRingHom
      (basicConstructibleInclusion B z) = tuplePoint (k := k) x
    rw [hz]
    apply PrimeSpectrum.ext
    ext a
    simp [tuplePoint, RingHom.mem_ker, MvPolynomial.aeval_def, MvPolynomial.eval₂_rename]

set_option maxHeartbeats 1200000 in
/-- The `𝕂`-points in the image of `basicGraphRight B` (on an inverse rational graph piece) are
precisely the projections of `𝕂`-points of `B`. -/
theorem basicGraphRight_range_tuplePoint {m₁ m₂ : ℕ}
    (B : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin m₁ ⊕ Fin m₂) k))
    (p : Fin m₁ → MvPolynomial (Fin m₂) k) (q : MvPolynomial (Fin m₂) k)
    (hB : B.toSet ⊆ (inverseRationalSpectrumGraphData p q).toSet)
    (y : Fin m₂ → 𝕂) :
    tuplePoint (k := k) y ∈
        Set.range (Spec.map (CommRingCat.ofHom (basicGraphRight B).toRingHom)) ↔
      ∃ x : Fin m₁ → 𝕂, tuplePoint (k := k) (Sum.elim x y) ∈ B.toSet := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hq, hr⟩ := basicGraphRight_rational_relations (𝕂 := 𝕂) B p q hB
    let L_B := graphLocalizationLift (basicGraphRight B) q hq
    let S := principalGraphSection p q
    let sw := MvPolynomial.renameEquiv k (Equiv.sumComm (Fin m₂) (Fin m₁))
    have hLB_S : L_B.comp S = (basicConstructibleCoordinateMap k B).comp sw.toAlgHom := by
      rw [principalGraphSection_square (basicGraphRight B) (basicGraphLeft B) p q hq hr,
        basicGraphMap_swap_eq]
    have hLB_alg : L_B.toRingHom.comp (algebraMap (MvPolynomial (Fin m₂) k) (Localization.Away q)) =
        (basicGraphRight B).toRingHom :=
      RingHom.ext (fun a => graphLocalizationLift_algebraMap (basicGraphRight B) q hq a)
    have hq_ne : MvPolynomial.aeval y q ≠ 0 := by
      intro h0
      have hmem : q ∈ (tuplePoint (k := k) y).asIdeal := h0
      rw [← hz] at hmem
      have hmem' : basicGraphRight B q ∈ z.asIdeal := hmem
      exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem z.asIdeal hmem' hq)
    have hq_y : IsUnit (MvPolynomial.aeval y q) := isUnit_iff_ne_zero.mpr hq_ne
    let x : Fin m₁ → 𝕂 := fun i => MvPolynomial.aeval y (p i) / MvPolynomial.aeval y q
    let L_y := graphLocalizationLift (MvPolynomial.aeval y) q hq_y
    have hx_rel : ∀ i, MvPolynomial.aeval (R := k) x (MvPolynomial.X i) * MvPolynomial.aeval y q =
        MvPolynomial.aeval y (p i) := fun i => by
      simp [x, div_mul_cancel₀ _ hq_ne]
    have hLy_S : L_y.comp S = (MvPolynomial.aeval (Sum.elim x y)).comp sw.toAlgHom := by
      rw [principalGraphSection_square (MvPolynomial.aeval y) (MvPolynomial.aeval x) p q hq_y hx_rel]
      apply MvPolynomial.algHom_ext
      intro i
      cases i <;> simp [polynomialGraphMap, sw, MvPolynomial.renameEquiv]
    let p₁ : PrimeSpectrum (Localization.Away q) := PrimeSpectrum.comap L_B.toRingHom z
    let p₂ : PrimeSpectrum (Localization.Away q) := algebraPoint L_y
    have hp_eq : p₁ = p₂ := by
      apply PrimeSpectrum.localization_comap_injective (Localization.Away q) (.powers q)
      have h1 : PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin m₂) k) (Localization.Away q)) p₁ =
          tuplePoint (k := k) y := by
        change PrimeSpectrum.comap (algebraMap _ _) (PrimeSpectrum.comap L_B.toRingHom z) = _
        rw [← PrimeSpectrum.comap_comp_apply, hLB_alg]
        exact hz
      have h2 : PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin m₂) k) (Localization.Away q)) p₂ =
          tuplePoint (k := k) y := by
        apply PrimeSpectrum.ext
        ext a
        change L_y (algebraMap _ _ a) = 0 ↔ MvPolynomial.aeval y a = 0
        rw [graphLocalizationLift_algebraMap]
      exact h1.trans h2.symm
    have hq_eq : basicConstructibleInclusion B z = tuplePoint (k := k) (Sum.elim x y) := by
      apply PrimeSpectrum.comap_injective_of_surjective sw.toAlgHom.toRingHom sw.surjective
      have h1 : PrimeSpectrum.comap sw.toAlgHom.toRingHom (basicConstructibleInclusion B z) =
          PrimeSpectrum.comap S.toRingHom p₁ := by
        have hcomp : L_B.toRingHom.comp S.toRingHom =
            (basicConstructibleRingHom B).comp sw.toAlgHom.toRingHom :=
          congrArg AlgHom.toRingHom hLB_S
        change PrimeSpectrum.comap sw.toAlgHom.toRingHom
            (PrimeSpectrum.comap (basicConstructibleRingHom B) z) =
          PrimeSpectrum.comap S.toRingHom (PrimeSpectrum.comap L_B.toRingHom z)
        rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, hcomp]
      have h2 : PrimeSpectrum.comap sw.toAlgHom.toRingHom (tuplePoint (k := k) (Sum.elim x y)) =
          PrimeSpectrum.comap S.toRingHom p₂ := by
        apply PrimeSpectrum.ext
        ext a
        change MvPolynomial.aeval (Sum.elim x y) (sw a) = 0 ↔ L_y (S a) = 0
        have := congrArg (fun f : MvPolynomial (Fin m₂ ⊕ Fin m₁) k →ₐ[k] 𝕂 => f a) hLy_S
        simpa using (congrArg (· = 0) this).symm
      rw [h1, hp_eq, ← h2]
    refine ⟨x, ?_⟩
    rw [← hq_eq, ← basicConstructibleInclusion_range B]
    exact ⟨z, rfl⟩
  · rintro ⟨x, hxy⟩
    obtain ⟨z, hz⟩ := (basicConstructibleInclusion_range B).superset hxy
    refine ⟨z, ?_⟩
    change PrimeSpectrum.comap ((basicConstructibleRingHom B).comp
      (MvPolynomial.rename (R := k) (Sum.inr : Fin m₂ → Fin m₁ ⊕ Fin m₂)).toRingHom) z =
        tuplePoint (k := k) y
    rw [PrimeSpectrum.comap_comp_apply]
    change PrimeSpectrum.comap (MvPolynomial.rename (R := k) Sum.inr).toRingHom
      (basicConstructibleInclusion B z) = tuplePoint (k := k) y
    rw [hz]
    apply PrimeSpectrum.ext
    ext a
    simp [tuplePoint, RingHom.mem_ker, MvPolynomial.aeval_def, MvPolynomial.eval₂_rename]

/-- Elements of `BasicConstructibleCoordinateRing B` are equal if they agree at every `𝕂`-point
of `B`. -/
theorem basicConstructible_eq_of_points {m₁ m₂ : ℕ}
    (B : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin m₁ ⊕ Fin m₂) k))
    (a b : BasicConstructibleCoordinateRing B)
    (h : ∀ (φ : BasicConstructibleCoordinateRing B →ₐ[k] 𝕂) (v : Fin m₁ ⊕ Fin m₂ → 𝕂),
      (∀ l, φ (basicConstructibleCoordinateMap k B (MvPolynomial.X l)) = v l) →
      tuplePoint (k := k) v ∈ B.toSet → φ a = φ b) : a = b := by
  apply points_separate (k := k) (𝕂 := 𝕂) a b
  intro φ
  let v : Fin m₁ ⊕ Fin m₂ → 𝕂 := fun l => φ (basicConstructibleCoordinateMap k B (MvPolynomial.X l))
  have hv : tuplePoint (k := k) v ∈ B.toSet := by
    have h1 := basicConstructiblePoint_mem (𝕂 := 𝕂) B φ
    have h2 : tuplePoint (k := k) v = algebraPoint (φ.comp (basicConstructibleCoordinateMap k B)) :=
      tuplePoint_algHom (φ.comp (basicConstructibleCoordinateMap k B))
    rw [h2]
    exact h1
  exact h φ v (fun _ => rfl) hv

/-- Two `k`-morphisms from `basicConstructibleScheme B` to `𝔸^r_k` are equal if they agree on
all `𝕂`-points of `B`. -/
theorem basicConstructible_specMap_eq_of_points {m₁ m₂ r : ℕ}
    (B : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin m₁ ⊕ Fin m₂) k))
    (f g : MvPolynomial (Fin r) k →ₐ[k] BasicConstructibleCoordinateRing B)
    (h : ∀ (φ : BasicConstructibleCoordinateRing B →ₐ[k] 𝕂) (v : Fin m₁ ⊕ Fin m₂ → 𝕂),
      (∀ l, φ (basicConstructibleCoordinateMap k B (MvPolynomial.X l)) = v l) →
      tuplePoint (k := k) v ∈ B.toSet → ∀ i, φ (f (MvPolynomial.X i)) = φ (g (MvPolynomial.X i))) :
    Spec.map (CommRingCat.ofHom f.toRingHom) = Spec.map (CommRingCat.ofHom g.toRingHom) := by
  have hfg : f = g := by
    apply MvPolynomial.algHom_ext
    intro i
    exact basicConstructible_eq_of_points (𝕂 := 𝕂) B _ _ (fun φ v hv hmem => h φ v hv hmem i)
  rw [hfg]

end BasicGraphPieces

/-! ### Tagged zero-padded closed embeddings (for `defClass_add`) -/

section PadEmb

variable {k : Type} [Field k]

/-- Index embedding sending the `m_D + n` base/fibre coordinates and the last phase coordinate into
the padded ambient space `Fin (m_D + (N + 1) + 1)`. -/
def padIdx (m_D n N : ℕ) (hn : n ≤ N) (j : Fin (m_D + n + 1)) : Fin (m_D + (N + 1) + 1) :=
  if h : j.1 < m_D + n then ⟨j.1, by omega⟩ else Fin.last (m_D + (N + 1))

/-- Surjective `k`-algebra homomorphism cutting out the zero-padded tagged slice with tag `tag`. -/
def padEmbAlgHom (m_D n N : ℕ) (tag : k) :
    MvPolynomial (Fin (m_D + (N + 1) + 1)) k →ₐ[k] MvPolynomial (Fin (m_D + n + 1)) k :=
  MvPolynomial.aeval fun i =>
    if h1 : i.1 < m_D + n then MvPolynomial.X ⟨i.1, by omega⟩
    else if i.1 < m_D + N then 0
    else if i.1 = m_D + N then MvPolynomial.C tag
    else MvPolynomial.X (Fin.last (m_D + n))

/-- `padEmbAlgHom` is a left inverse to coordinate renaming along `padIdx`. -/
theorem padEmbAlgHom_comp_rename (m_D n N : ℕ) (hn : n ≤ N) (tag : k) :
    (padEmbAlgHom m_D n N tag).comp (MvPolynomial.rename (padIdx m_D n N hn)) =
      AlgHom.id k (MvPolynomial (Fin (m_D + n + 1)) k) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X, AlgHom.id_apply, padIdx, padEmbAlgHom]
  by_cases h1 : j.1 < m_D + n
  · simp only [h1, ↓reduceDIte, MvPolynomial.aeval_X]
  · have hnot1 : ¬ (Fin.last (m_D + (N + 1))).1 < m_D + n := by simp; omega
    have hnot2 : ¬ (Fin.last (m_D + (N + 1))).1 < m_D + N := by simp
    have hnot3 : ¬ (Fin.last (m_D + (N + 1))).1 = m_D + N := by simp
    simp only [h1, ↓reduceDIte, MvPolynomial.aeval_X, hnot1, hnot2, hnot3, ↓reduceIte]
    have hj : j = Fin.last (m_D + n) := by
      ext
      simp only [Fin.val_last]
      omega
    rw [hj]

/-- The closed immersion embedding the graph space of one summand into the tagged disjoint union
graph space. -/
def padEmb (m_D n N : ℕ) (tag : k) :
    Aff k (m_D + n + 1) ⟶ Aff k (m_D + (N + 1) + 1) :=
  Spec.map (CommRingCat.ofHom (padEmbAlgHom m_D n N tag).toRingHom)

/-- The tagged zero-padded embedding `padEmb` is a closed immersion. -/
theorem padEmb_isClosedImmersion (m_D n N : ℕ) (hn : n ≤ N) (tag : k) :
    IsClosedImmersion (padEmb m_D n N tag) := by
  apply IsClosedImmersion.spec_of_surjective
  intro y
  refine ⟨MvPolynomial.rename (padIdx m_D n N hn) y, ?_⟩
  have h := congrArg (fun f : MvPolynomial (Fin (m_D + n + 1)) k →ₐ[k] _ => f y)
    (padEmbAlgHom_comp_rename m_D n N hn tag)
  simpa using h

/-- The projection along `padIdx` is a retraction of `padEmb`. -/
theorem padEmb_retr (m_D n N : ℕ) (hn : n ≤ N) (tag : k) :
    padEmb m_D n N tag ≫ renameMap (padIdx m_D n N hn) = 𝟙 (Aff k (m_D + n + 1)) := by
  unfold padEmb renameMap
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (MvPolynomial.rename (R := k) (padIdx m_D n N hn)).toRingHom ≫
      CommRingCat.ofHom (padEmbAlgHom m_D n N tag).toRingHom = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    exact congrArg (fun f : MvPolynomial (Fin (m_D + n + 1)) k →ₐ[k] _ => f y)
      (padEmbAlgHom_comp_rename m_D n N hn tag)
  rw [h, Spec.map_id]

/-- `padEmb` is a morphism over `Spec k`. -/
theorem padEmb_over (m_D n N : ℕ) (tag : k) :
    padEmb m_D n N tag ≫ affStr k (m_D + (N + 1) + 1) = affStr k (m_D + n + 1) := by
  unfold padEmb affStr
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x => (padEmbAlgHom m_D n N tag).commutes x)

/-- `padEmb` is compatible with the projection to the first `m_D` base coordinates. -/
theorem padEmb_comp_proj (m_D n N : ℕ) (tag : k) :
    padEmb m_D n N tag ≫
        renameMap (fun i : Fin m_D => (Fin.castAdd 1 (Fin.castAdd (N + 1) i) : Fin (m_D + (N + 1) + 1))) =
      renameMap (fun i : Fin m_D => (Fin.castAdd 1 (Fin.castAdd n i) : Fin (m_D + n + 1))) := by
  unfold padEmb renameMap
  rw [← Spec.map_comp]
  congr 1
  have h : (padEmbAlgHom m_D n N tag).comp
      (MvPolynomial.rename (fun i : Fin m_D => (Fin.castAdd 1 (Fin.castAdd (N + 1) i)))) =
      MvPolynomial.rename (fun i : Fin m_D => (Fin.castAdd 1 (Fin.castAdd n i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : (Fin.castAdd 1 (Fin.castAdd (N + 1) i) : Fin (m_D + (N + 1) + 1)).1 < m_D + n := by
      simp only [Fin.val_castAdd]
      omega
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, padEmbAlgHom, MvPolynomial.aeval_X,
      hi, ↓reduceDIte]
    rfl
  exact congrArg (fun f : MvPolynomial (Fin m_D) k →ₐ[k] _ => CommRingCat.ofHom f.toRingHom) h

/-- Pulling back the last (phase) coordinate along `padEmb` recovers the last coordinate of the
source space. -/
theorem padEmb_appTop_last (m_D n N : ℕ) (hn : n ≤ N) (tag : k) :
    ((padEmb m_D n N tag).appTop).hom
        (polyGlobal (MvPolynomial.X (Fin.last (m_D + (N + 1))))) =
      polyGlobal (MvPolynomial.X (Fin.last (m_D + n))) := by
  unfold padEmb
  rw [specMap_appTop_polyGlobal]
  congr 1
  change padEmbAlgHom m_D n N tag (MvPolynomial.X (Fin.last (m_D + (N + 1)))) = _
  simp only [padEmbAlgHom, MvPolynomial.aeval_X, Fin.val_last]
  split_ifs <;> first | omega | rfl

/-- Exact characterization of the `𝕂`-points in the image of `S` under `padEmb`. -/
theorem padEmb_image_tuplePoint {𝕂 : Type} [Field 𝕂] [Algebra k 𝕂]
    (m_D n N : ℕ) (hn : n ≤ N) (tag : k)
    (S : Set (Aff k (m_D + n + 1))) (w : Fin (m_D + (N + 1) + 1) → 𝕂) :
    tuplePoint (k := k) w ∈ padEmb m_D n N tag '' S ↔
      tuplePoint (k := k) (w ∘ padIdx m_D n N hn) ∈ S ∧
      w ⟨m_D + N, by omega⟩ = algebraMap k 𝕂 tag ∧
      ∀ j : Fin (m_D + (N + 1) + 1), m_D + n ≤ j.1 → j.1 < m_D + N → w j = 0 := by
  constructor
  · rintro ⟨p, hpS, hpw⟩
    have hp : p = tuplePoint (k := k) (w ∘ padIdx m_D n N hn) := by
      have h1 := congrArg (fun m => m p) (padEmb_retr (k := k) m_D n N hn tag)
      change renameMap (padIdx m_D n N hn) (padEmb m_D n N tag p) = p at h1
      rw [← h1, hpw, renameMap_tuplePoint]
    refine ⟨hp ▸ hpS, ?_, ?_⟩
    · have hzero : padEmbAlgHom m_D n N tag
          (MvPolynomial.X ⟨m_D + N, by omega⟩ - MvPolynomial.C tag) = 0 := by
        have hnot1 : ¬ (⟨m_D + N, by omega⟩ : Fin (m_D + (N + 1) + 1)).1 < m_D + n := by
          dsimp only; omega
        have hnot2 : ¬ (⟨m_D + N, by omega⟩ : Fin (m_D + (N + 1) + 1)).1 < m_D + N := by
          dsimp only; omega
        simp only [map_sub, padEmbAlgHom, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          hnot1, hnot2, ↓reduceDIte, ↓reduceIte, MvPolynomial.algebraMap_eq, sub_self]
      have hmem : MvPolynomial.X (⟨m_D + N, by omega⟩ : Fin (m_D + (N + 1) + 1)) - MvPolynomial.C tag ∈
          (padEmb m_D n N tag p).asIdeal := by
        change padEmbAlgHom m_D n N tag _ ∈ p.asIdeal
        rw [hzero]
        exact p.asIdeal.zero_mem
      rw [hpw] at hmem
      have h0 : MvPolynomial.aeval w
          (MvPolynomial.X (⟨m_D + N, by omega⟩ : Fin (m_D + (N + 1) + 1)) - MvPolynomial.C tag) = 0 :=
        hmem
      simpa [sub_eq_zero] using h0
    · intro j hj1 hj2
      have hzero : padEmbAlgHom m_D n N tag (MvPolynomial.X j) = 0 := by
        have hnot1 : ¬ j.1 < m_D + n := by omega
        simp only [padEmbAlgHom, MvPolynomial.aeval_X, hnot1, hj2, ↓reduceDIte, ↓reduceIte]
      have hmem : MvPolynomial.X j ∈ (padEmb m_D n N tag p).asIdeal := by
        change padEmbAlgHom m_D n N tag (MvPolynomial.X j) ∈ p.asIdeal
        rw [hzero]
        exact p.asIdeal.zero_mem
      rw [hpw] at hmem
      simpa [tuplePoint, RingHom.mem_ker] using hmem
  · rintro ⟨hwS, htag, hpad⟩
    refine ⟨tuplePoint (k := k) (w ∘ padIdx m_D n N hn), hwS, ?_⟩
    unfold padEmb
    rw [specMap_algHom_tuplePoint]
    congr 1
    funext i
    simp only [padEmbAlgHom, MvPolynomial.aeval_X]
    split_ifs with h1 h2 h3
    · simp only [MvPolynomial.aeval_X, Function.comp_apply, padIdx, h1, ↓reduceDIte]
    · simp only [map_zero]
      exact (hpad i (by omega) h2).symm
    · simp only [MvPolynomial.aeval_C]
      have hi : i = ⟨m_D + N, by omega⟩ := Fin.ext h3
      rw [hi, htag]
    · have hnot : ¬ (Fin.last (m_D + n)).1 < m_D + n := by simp
      have hi : i = Fin.last (m_D + (N + 1)) := by
        ext
        simp only [Fin.val_last]
        omega
      simp only [MvPolynomial.aeval_X, Function.comp_apply, padIdx, hnot, ↓reduceDIte, hi]

end PadEmb

/-! ### Product with `𝔸^1` and shear isomorphism (for `defClass_timesLine`) -/

section TimesLineIso

variable {k : Type} [Field k]

/-- Canonical `k`-algebra isomorphism `k[X_0, …, X_{m-1}] ⊗_k k[T] ≃ k[X_0, …, X_m]`. -/
def mvPolyTensorFin1Equiv (m : ℕ) :
    MvPolynomial (Fin m) k ⊗[k] MvPolynomial (Fin 1) k ≃ₐ[k] MvPolynomial (Fin (m + 1)) k :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift
      (MvPolynomial.rename Fin.castSucc)
      (MvPolynomial.rename (fun _ : Fin 1 => Fin.last m))
      (fun _ _ => Commute.all _ _))
    (MvPolynomial.aeval (Fin.snoc (fun i : Fin m => MvPolynomial.X i ⊗ₜ[k] (1 : MvPolynomial (Fin 1) k))
      ((1 : MvPolynomial (Fin m) k) ⊗ₜ[k] MvPolynomial.X 0)))
    (by
      apply MvPolynomial.algHom_ext
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro i
        simp)
    (by
      apply Algebra.TensorProduct.ext
      · apply MvPolynomial.algHom_ext
        intro i
        simp
      · apply MvPolynomial.algHom_ext
        intro i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp)

/-- The canonical isomorphism `𝔸^m_k ×_{Spec k} 𝔸^1_k ≅ 𝔸^{m+1}_k`. -/
def affProdLineIso (m : ℕ) :
    pullback (affStr k m) (affStr k 1) ≅ Aff k (m + 1) :=
  pullbackSpecIso k (MvPolynomial (Fin m) k) (MvPolynomial (Fin 1) k) ≪≫
    Scheme.Spec.mapIso (mvPolyTensorFin1Equiv (k := k) m).symm.toRingEquiv.toCommRingCatIso.op

/-- Under `affProdLineIso`, the first projection corresponds to forgetting the last coordinate. -/
theorem affProdLineIso_hom_fst (m : ℕ) :
    (affProdLineIso (k := k) m).hom ≫ renameMap Fin.castSucc =
      pullback.fst (affStr k m) (affStr k 1) := by
  unfold affProdLineIso renameMap
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  change (pullbackSpecIso k (MvPolynomial (Fin m) k) (MvPolynomial (Fin 1) k)).hom ≫
      (Spec.map (mvPolyTensorFin1Equiv (k := k) m).symm.toRingEquiv.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom)) = _
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom ≫
      (mvPolyTensorFin1Equiv (k := k) m).symm.toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change (mvPolyTensorFin1Equiv (k := k) m).symm (MvPolynomial.rename Fin.castSucc p) = p ⊗ₜ[k] 1
    apply (mvPolyTensorFin1Equiv (k := k) m).injective
    rw [AlgEquiv.apply_symm_apply]
    simp [mvPolyTensorFin1Equiv]
  rw [h]
  exact pullbackSpecIso_hom_fst k (MvPolynomial (Fin m) k) (MvPolynomial (Fin 1) k)

/-- Under `affProdLineIso`, the second projection corresponds to the last coordinate. -/
theorem affProdLineIso_hom_snd (m : ℕ) :
    (affProdLineIso (k := k) m).hom ≫ renameMap (fun _ : Fin 1 => Fin.last m) =
      pullback.snd (affStr k m) (affStr k 1) := by
  unfold affProdLineIso renameMap
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  change (pullbackSpecIso k (MvPolynomial (Fin m) k) (MvPolynomial (Fin 1) k)).hom ≫
      (Spec.map (mvPolyTensorFin1Equiv (k := k) m).symm.toRingEquiv.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k) (fun _ : Fin 1 => Fin.last m)).toRingHom)) = _
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (MvPolynomial.rename (R := k) (fun _ : Fin 1 => Fin.last m)).toRingHom ≫
      (mvPolyTensorFin1Equiv (k := k) m).symm.toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k) (A := MvPolynomial (Fin m) k)
        (B := MvPolynomial (Fin 1) k)).toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change (mvPolyTensorFin1Equiv (k := k) m).symm (MvPolynomial.rename (fun _ => Fin.last m) p) =
      1 ⊗ₜ[k] p
    apply (mvPolyTensorFin1Equiv (k := k) m).injective
    rw [AlgEquiv.apply_symm_apply]
    simp [mvPolyTensorFin1Equiv]
  rw [h]
  exact pullbackSpecIso_hom_snd k (MvPolynomial (Fin m) k) (MvPolynomial (Fin 1) k)

/-- Composing `(affProdLineIso m).inv` with the first projection forgets the last coordinate. -/
theorem affProdLineIso_inv_fst (m : ℕ) :
    (affProdLineIso (k := k) m).inv ≫ pullback.fst (affStr k m) (affStr k 1) =
      renameMap Fin.castSucc := by
  rw [← affProdLineIso_hom_fst, Iso.inv_hom_id_assoc]

/-- Composing `(affProdLineIso m).inv` with the second projection extracts the last coordinate. -/
theorem affProdLineIso_inv_snd (m : ℕ) :
    (affProdLineIso (k := k) m).inv ≫ pullback.snd (affStr k m) (affStr k 1) =
      renameMap (fun _ : Fin 1 => Fin.last m) := by
  rw [← affProdLineIso_hom_snd, Iso.inv_hom_id_assoc]

/-- For an immersed `k`-variety `ι : Y.X ⟶ 𝔸^m_k`, the induced morphism
`(Y ×_k 𝔸^1)_red ⟶ 𝔸^{m+1}_k`. -/
def timesLineToAff {m : ℕ} (Y : Variety k) (ι : Y.X ⟶ Aff k m)
    (hι : ι ≫ affStr k m = Y.str) :
    reducedPullback Y.str (affStr k 1) ⟶ Aff k (m + 1) :=
  pullback.lift (reducedPullbackFst Y.str (affStr k 1) ≫ ι)
    (reducedPullbackSnd Y.str (affStr k 1))
    (by rw [Category.assoc, hι, reducedPullback_condition]) ≫
    (affProdLineIso m).hom

/-- Composing `timesLineToAff` with projection onto the first `m` coordinates recovers `pr₁ ≫ ι`. -/
theorem timesLineToAff_fst {m : ℕ} (Y : Variety k) (ι : Y.X ⟶ Aff k m)
    (hι : ι ≫ affStr k m = Y.str) :
    timesLineToAff Y ι hι ≫ renameMap Fin.castSucc =
      reducedPullbackFst Y.str (affStr k 1) ≫ ι := by
  unfold timesLineToAff
  rw [Category.assoc, affProdLineIso_hom_fst, pullback.lift_fst]

/-- Composing `timesLineToAff` with projection onto the last coordinate recovers `pr₂`. -/
theorem timesLineToAff_snd {m : ℕ} (Y : Variety k) (ι : Y.X ⟶ Aff k m)
    (hι : ι ≫ affStr k m = Y.str) :
    timesLineToAff Y ι hι ≫ renameMap (fun _ : Fin 1 => Fin.last m) =
      reducedPullbackSnd Y.str (affStr k 1) := by
  unfold timesLineToAff
  rw [Category.assoc, affProdLineIso_hom_snd, pullback.lift_snd]

/-- Canonical isomorphism between `(Y ×_k 𝔸^1)_red` and `(Y ×_{𝔸^m} 𝔸^{m+1})_red`. -/
def timesLineReducedPullbackIso {m : ℕ} (Y : Variety k) (ι : Y.X ⟶ Aff k m)
    (hι : ι ≫ affStr k m = Y.str) :
    reducedPullback Y.str (affStr k 1) ≅ reducedPullback ι (renameMap Fin.castSucc) where
  hom := reducedPullbackLift ι (renameMap Fin.castSucc)
    (reducedPullbackFst Y.str (affStr k 1))
    (timesLineToAff Y ι hι)
    (timesLineToAff_fst Y ι hι).symm
  inv := reducedPullbackLift Y.str (affStr k 1)
    (reducedPullbackFst ι (renameMap Fin.castSucc))
    (reducedPullbackSnd ι (renameMap Fin.castSucc) ≫ renameMap (fun _ : Fin 1 => Fin.last m))
    (by
      rw [← hι, ← Category.assoc, reducedPullback_condition, Category.assoc,
        renameMap_over, Category.assoc, renameMap_over])
  hom_inv_id := by
    apply reducedPullback_hom_ext
    · rw [Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_fst, Category.id_comp]
    · rw [Category.assoc, reducedPullbackLift_snd, ← Category.assoc, reducedPullbackLift_snd,
        timesLineToAff_snd, Category.id_comp]
  inv_hom_id := by
    apply reducedPullback_hom_ext
    · rw [Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_fst, Category.id_comp]
    · rw [Category.assoc, reducedPullbackLift_snd, Category.id_comp]
      apply (cancel_mono (affProdLineIso m).inv).mp
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, affProdLineIso_inv_fst, timesLineToAff_fst,
          ← Category.assoc, reducedPullbackLift_fst, Category.assoc, affProdLineIso_inv_fst,
          reducedPullback_condition]
      · rw [Category.assoc, Category.assoc, affProdLineIso_inv_snd, timesLineToAff_snd,
          reducedPullbackLift_snd, Category.assoc, affProdLineIso_inv_snd]

/-- `timesLineToAff` factors through `timesLineReducedPullbackIso` followed by the second
projection of the reduced pullback over `𝔸^m_k`. -/
theorem timesLineToAff_eq_iso_snd {m : ℕ} (Y : Variety k) (ι : Y.X ⟶ Aff k m)
    (hι : ι ≫ affStr k m = Y.str) :
    timesLineToAff Y ι hι =
      (timesLineReducedPullbackIso Y ι hι).hom ≫ reducedPullbackSnd ι (renameMap Fin.castSucc) :=
  (reducedPullbackLift_snd _ _ _ _ _).symm

/-- If `ι : Y → 𝔸^m_k` is an immersion, then `timesLineToAff : (Y ×_k 𝔸^1)_red → 𝔸^{m+1}_k` is
an immersion. -/
theorem timesLineToAff_isImmersion {m : ℕ} (Y : Variety k) (ι : Y.X ⟶ Aff k m)
    [IsImmersion ι] (hι : ι ≫ affStr k m = Y.str) :
    IsImmersion (timesLineToAff Y ι hι) := by
  rw [timesLineToAff_eq_iso_snd]
  have : IsImmersion (reducedPullbackSnd ι (renameMap Fin.castSucc)) := by
    unfold reducedPullbackSnd
    infer_instance
  infer_instance

/-- The set-theoretic range of `timesLineToAff` is the cylinder over the range of `ι`. -/
theorem timesLineToAff_range {m : ℕ} (Y : Variety k) (ι : Y.X ⟶ Aff k m)
    (hι : ι ≫ affStr k m = Y.str) :
    Set.range (timesLineToAff Y ι hι) = renameMap Fin.castSucc ⁻¹' Set.range ι := by
  rw [timesLineToAff_eq_iso_snd, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have hsurj : Function.Surjective (timesLineReducedPullbackIso Y ι hι).hom :=
    (Scheme.homeoOfIso (timesLineReducedPullbackIso Y ι hι)).surjective
  rw [Set.range_eq_univ.mpr hsurj, Set.image_univ, reducedPullbackSnd_range]

/-- `timesLineToAff` is a morphism over `Spec k`. -/
theorem timesLineToAff_over {m : ℕ} (Y : Variety k) (ι : Y.X ⟶ Aff k m)
    (hι : ι ≫ affStr k m = Y.str) :
    timesLineToAff Y ι hι ≫ affStr k (m + 1) =
      reducedPullbackFst Y.str (affStr k 1) ≫ Y.str := by
  rw [← renameMap_over (Fin.castSucc : Fin m → Fin (m + 1)), ← Category.assoc,
    timesLineToAff_fst, Category.assoc, hι]

/-- The shear `k`-algebra automorphism of `k[x, t, z]` mapping `(x, t, z) ↦ (x, t, y + t)` (so
on `Spec` it maps `(x, y, t) ↦ (x, t, y + t)`). -/
def shearEquiv (n : ℕ) :
    MvPolynomial (Fin (n + 1 + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1 + 1)) k :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (Fin.snoc
      (Fin.snoc (fun r : Fin n => MvPolynomial.X (Fin.castSucc (Fin.castSucc r)))
        (MvPolynomial.X (Fin.last (n + 1))))
      (MvPolynomial.X (Fin.castSucc (Fin.last n)) + MvPolynomial.X (Fin.last (n + 1)))))
    (MvPolynomial.aeval (Fin.snoc
      (Fin.snoc (fun r : Fin n => MvPolynomial.X (Fin.castSucc (Fin.castSucc r)))
        (MvPolynomial.X (Fin.last (n + 1)) - MvPolynomial.X (Fin.castSucc (Fin.last n))))
      (MvPolynomial.X (Fin.castSucc (Fin.last n)))))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro r
          simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro r
          simp)

/-- The shear isomorphism `𝔸^{n+2}_k ≅ 𝔸^{n+2}_k` sending `(x, y, t) ↦ (x, t, y + t)`. -/
def shearIso (n : ℕ) : Aff k (n + 1 + 1) ≅ Aff k (n + 1 + 1) :=
  Scheme.Spec.mapIso (shearEquiv (k := k) n).toRingEquiv.toCommRingCatIso.op

/-- The shear isomorphism `shearIso` is a morphism over `Spec k`. -/
theorem shearIso_hom_over (n : ℕ) :
    (shearIso (k := k) n).hom ≫ affStr k (n + 1 + 1) = affStr k (n + 1 + 1) := by
  change Spec.map (CommRingCat.ofHom (shearEquiv (k := k) n).toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin (n + 1 + 1)) k))) =
    Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin (n + 1 + 1)) k)))
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x => (shearEquiv (k := k) n).commutes x)

/-- The shear isomorphism preserves projection onto the first `m_D` base coordinates. -/
theorem shearIso_hom_comp_proj (m_D n_A : ℕ) :
    (shearIso (k := k) (m_D + n_A)).hom ≫
        renameMap (fun i : Fin m_D => (Fin.castAdd 1 (Fin.castAdd (n_A + 1) i) : Fin (m_D + (n_A + 1) + 1))) =
      renameMap (Fin.castSucc : Fin (m_D + n_A + 1) → Fin (m_D + n_A + 1 + 1)) ≫
        renameMap (fun i : Fin m_D => (Fin.castAdd 1 (Fin.castAdd n_A i) : Fin (m_D + n_A + 1))) := by
  change Spec.map (CommRingCat.ofHom (shearEquiv (k := k) (m_D + n_A)).toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename _).toRingHom) =
    Spec.map (CommRingCat.ofHom (MvPolynomial.rename Fin.castSucc).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename _).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  have h : (shearEquiv (k := k) (m_D + n_A)).toAlgHom.comp
      (MvPolynomial.rename (fun i : Fin m_D => (Fin.castAdd 1 (Fin.castAdd (n_A + 1) i)))) =
      (MvPolynomial.rename Fin.castSucc).comp
        (MvPolynomial.rename (fun i : Fin m_D => (Fin.castAdd 1 (Fin.castAdd n_A i)))) := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : (Fin.castAdd 1 (Fin.castAdd (n_A + 1) i) : Fin (m_D + (n_A + 1) + 1)) =
        Fin.castSucc (Fin.castSucc (Fin.castAdd n_A i)) := by
      ext; simp
    have hi' : (Fin.castSucc (Fin.castAdd 1 (Fin.castAdd n_A i)) : Fin (m_D + n_A + 1 + 1)) =
        Fin.castSucc (Fin.castSucc (Fin.castAdd n_A i)) := by
      ext; simp
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, hi, hi', shearEquiv]
    simp
  exact congrArg (fun f : MvPolynomial (Fin m_D) k →ₐ[k] _ => CommRingCat.ofHom f.toRingHom) h

/-- Pulling back the last coordinate along `shearIso` gives the sum of the last two coordinates. -/
theorem shearIso_hom_appTop_last (n : ℕ) :
    ((shearIso (k := k) n).hom.appTop).hom (polyGlobal (MvPolynomial.X (Fin.last (n + 1)))) =
      polyGlobal (MvPolynomial.X (Fin.castSucc (Fin.last n))) +
        polyGlobal (MvPolynomial.X (Fin.last (n + 1))) := by
  rw [← polyGlobal_add]
  change ((Spec.map (CommRingCat.ofHom (shearEquiv (k := k) n).toAlgHom.toRingHom)).appTop).hom _ = _
  rw [specMap_appTop_polyGlobal]
  congr 1
  simp [shearEquiv]

/-- Action of the inverse shear isomorphism `(shearIso n).inv` on `𝕂`-points:
`(x, t, z) ↦ (x, z - t, t)`. -/
theorem shearIso_inv_tuplePoint {𝕂 : Type} [Field 𝕂] [Algebra k 𝕂] (n : ℕ)
    (w : Fin (n + 1 + 1) → 𝕂) :
    (shearIso (k := k) n).inv (tuplePoint (k := k) w) =
      tuplePoint (k := k) (Fin.snoc
        (Fin.snoc (fun r : Fin n => w (Fin.castSucc (Fin.castSucc r)))
          (w (Fin.last (n + 1)) - w (Fin.castSucc (Fin.last n))))
        (w (Fin.castSucc (Fin.last n)))) := by
  change (Spec.map (CommRingCat.ofHom (shearEquiv (k := k) n).symm.toAlgHom.toRingHom))
    (tuplePoint (k := k) w) = _
  rw [specMap_algHom_tuplePoint]
  congr 1
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [shearEquiv]
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · simp [shearEquiv]
    · intro r
      simp [shearEquiv]

end TimesLineIso

/-! ### Polynomial graph section (for `defClass_ofCons`) -/

section PolyGraphSection

variable {k : Type} [Field k]

/-- The surjective `k`-algebra homomorphism `k[X_0, …, X_{m-1}, Y] →ₐ[k] k[X_0, …, X_{m-1}]`
substituting `Y ↦ φ`. -/
def polyGraphAlgHom {m : ℕ} (φ : MvPolynomial (Fin m) k) :
    MvPolynomial (Fin (m + 1)) k →ₐ[k] MvPolynomial (Fin m) k :=
  MvPolynomial.aeval (Fin.snoc MvPolynomial.X φ)

/-- `polyGraphAlgHom φ` is a left inverse to coordinate renaming `Fin.castSucc`. -/
theorem polyGraphAlgHom_comp_rename {m : ℕ} (φ : MvPolynomial (Fin m) k) :
    (polyGraphAlgHom φ).comp (MvPolynomial.rename Fin.castSucc) =
      AlgHom.id k (MvPolynomial (Fin m) k) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [polyGraphAlgHom]

/-- The graph closed immersion `𝔸^m_k → 𝔸^{m+1}_k` of a polynomial `φ`. -/
def polyGraphMap {m : ℕ} (φ : MvPolynomial (Fin m) k) : Aff k m ⟶ Aff k (m + 1) :=
  Spec.map (CommRingCat.ofHom (polyGraphAlgHom φ).toRingHom)

/-- The polynomial graph morphism `polyGraphMap φ` is a closed immersion. -/
theorem polyGraphMap_isClosedImmersion {m : ℕ} (φ : MvPolynomial (Fin m) k) :
    IsClosedImmersion (polyGraphMap φ) := by
  apply IsClosedImmersion.spec_of_surjective
  intro y
  refine ⟨MvPolynomial.rename Fin.castSucc y, ?_⟩
  have h := congrArg (fun f : MvPolynomial (Fin m) k →ₐ[k] _ => f y)
    (polyGraphAlgHom_comp_rename φ)
  simpa using h

/-- Forgetting the last coordinate is a retraction of `polyGraphMap φ`. -/
theorem polyGraphMap_retr {m : ℕ} (φ : MvPolynomial (Fin m) k) :
    polyGraphMap φ ≫ renameMap Fin.castSucc = 𝟙 (Aff k m) := by
  unfold polyGraphMap renameMap
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom ≫
      CommRingCat.ofHom (polyGraphAlgHom φ).toRingHom = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    exact congrArg (fun f : MvPolynomial (Fin m) k →ₐ[k] _ => f y)
      (polyGraphAlgHom_comp_rename φ)
  rw [h, Spec.map_id]

/-- `polyGraphMap φ` is a morphism over `Spec k`. -/
theorem polyGraphMap_over {m : ℕ} (φ : MvPolynomial (Fin m) k) :
    polyGraphMap φ ≫ affStr k (m + 1) = affStr k m := by
  unfold polyGraphMap affStr
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x => (polyGraphAlgHom φ).commutes x)

/-- Pulling back the last coordinate along `polyGraphMap φ` gives `polyGlobal φ`. -/
theorem polyGraphMap_appTop_last {m : ℕ} (φ : MvPolynomial (Fin m) k) :
    ((polyGraphMap φ).appTop).hom (polyGlobal (MvPolynomial.X (Fin.last m))) = polyGlobal φ := by
  unfold polyGraphMap
  rw [specMap_appTop_polyGlobal]
  congr 1
  simp [polyGraphAlgHom]

/-- Exact characterization of the `𝕂`-points in the image of `S` under `polyGraphMap φ`. -/
theorem polyGraphMap_image_tuplePoint {𝕂 : Type} [Field 𝕂] [Algebra k 𝕂] {m : ℕ}
    (φ : MvPolynomial (Fin m) k) (S : Set (Aff k m)) (w : Fin (m + 1) → 𝕂) :
    tuplePoint (k := k) w ∈ polyGraphMap φ '' S ↔
      tuplePoint (k := k) (Fin.init w) ∈ S ∧ w (Fin.last m) = MvPolynomial.aeval (Fin.init w) φ := by
  constructor
  · rintro ⟨p, hpS, hpw⟩
    have hp : p = tuplePoint (k := k) (Fin.init w) := by
      have h1 := congrArg (fun f => f p) (polyGraphMap_retr φ)
      change renameMap Fin.castSucc (polyGraphMap φ p) = p at h1
      rw [← h1, hpw, renameMap_tuplePoint]
      rfl
    refine ⟨hp ▸ hpS, ?_⟩
    have hzero : polyGraphAlgHom φ
        (MvPolynomial.X (Fin.last m) - MvPolynomial.rename Fin.castSucc φ) = 0 := by
      rw [map_sub]
      have h1 : polyGraphAlgHom φ (MvPolynomial.X (Fin.last m)) = φ := by simp [polyGraphAlgHom]
      have h2 : polyGraphAlgHom φ (MvPolynomial.rename Fin.castSucc φ) = φ :=
        congrArg (fun f : MvPolynomial (Fin m) k →ₐ[k] _ => f φ)
          (polyGraphAlgHom_comp_rename φ)
      rw [h1, h2, sub_self]
    have hmem : MvPolynomial.X (Fin.last m) - MvPolynomial.rename Fin.castSucc φ ∈
        (polyGraphMap φ p).asIdeal := by
      change polyGraphAlgHom φ _ ∈ p.asIdeal
      rw [hzero]
      exact p.asIdeal.zero_mem
    rw [hpw] at hmem
    have h0 : MvPolynomial.aeval w (MvPolynomial.X (Fin.last m) - MvPolynomial.rename Fin.castSucc φ) = 0 :=
      hmem
    have hinit : w ∘ Fin.castSucc = Fin.init w := rfl
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_rename, sub_eq_zero, hinit] using h0
  · rintro ⟨hwS, hlast⟩
    refine ⟨tuplePoint (k := k) (Fin.init w), hwS, ?_⟩
    unfold polyGraphMap
    rw [specMap_algHom_tuplePoint]
    congr 1
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simpa [polyGraphAlgHom] using hlast.symm
    · intro j
      simp [polyGraphAlgHom, Fin.init]

end PolyGraphSection

end SpecializingHK.PaperIII.Section4
