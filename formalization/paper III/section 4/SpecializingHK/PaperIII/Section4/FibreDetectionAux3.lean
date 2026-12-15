import SpecializingHK.PaperIII.Section4.Points
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # Relative classes of the families used in fibre detection -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] [CharZero k] {D : ConsSet k} {e : Bool}

omit [CharZero k] in
private theorem affProj_comp (m n : ℕ) :
    affProj (k := k) (m + n) 1 ≫ affProj m n = affProj m (n + 1) := by
  simp only [affProj, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro f
  change MvPolynomial.rename _ (MvPolynomial.rename _ f) = MvPolynomial.rename _ f
  rw [MvPolynomial.rename_rename]
  rfl

omit [CharZero k] in
/-- A polynomial map on affine spaces acts on tuples by evaluation of its coordinate polynomials. -/
theorem tuplePoint_spec_aeval {K : Type} [Field K] [Algebra k K]
    {n r : ℕ} (v : Fin n → K) (f : Fin r → MvPolynomial (Fin n) k) :
    (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval f).toRingHom)) (tuplePoint v) =
      tuplePoint (k := k) (fun i => MvPolynomial.aeval v (f i)) := by
  apply PrimeSpectrum.ext
  change Ideal.comap (MvPolynomial.aeval f).toRingHom (RingHom.ker (MvPolynomial.aeval v).toRingHom) =
    RingHom.ker (MvPolynomial.aeval (fun i => MvPolynomial.aeval v (f i))).toRingHom
  have h : (MvPolynomial.aeval v).comp (MvPolynomial.aeval f) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval v (f i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [← h]
  rfl

omit [CharZero k] in
/-- The first coordinates of a tuple give its image under the affine projection. -/
theorem affProj_tuplePoint {K : Type} [Field K] [Algebra k K] {m n : ℕ}
    (v : Fin (m + n) → K) :
    affProj (k := k) m n (tuplePoint v) = tuplePoint (fun i => v (Fin.castAdd n i)) := by
  have h : MvPolynomial.rename (R := k) (Fin.castAdd n : Fin m → Fin (m + n)) =
      MvPolynomial.aeval (fun i => MvPolynomial.X (Fin.castAdd n i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [affProj, h, tuplePoint_spec_aeval]
  simp only [MvPolynomial.aeval_X]

omit [CharZero k] in
private theorem polyPhase_spec {n r : ℕ}
    (f : MvPolynomial (Fin r) k →ₐ[k] MvPolynomial (Fin n) k)
    (φ : MvPolynomial (Fin r) k) :
    (Spec.map (CommRingCat.ofHom f.toRingHom)).appTop.hom (polyPhase φ) = polyPhase (f φ) := by
  unfold polyPhase
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  rfl

omit [CharZero k] in
set_option maxHeartbeats 1000000 in
private theorem polyPhase_add {m : ℕ} (p q : MvPolynomial (Fin m) k) :
    polyPhase (p + q) = polyPhase p + polyPhase q :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) k))).inv.hom.map_add p q

private def part (P : ConsPres D e) (i : P.set.partition.index) : Adm D e :=
  let Y := P.set.pieceAdm e i
  Adm.push P.proj ⟨{Y.1 with phase := Y.1.map.appTop.hom (polyPhase P.phase)}, by
    by_cases he : e = false
    · right
      simp [P.phase_zero he, polyPhase]
    · exact Or.inl (Bool.eq_true_of_not_eq_false he)⟩

private def partImm (P : ConsPres D e) (i : P.set.partition.index) :
    (part P i).1.Y.X ⟶ Aff k (D.dim + P.N) := (P.set.pieceAdm e i).1.map

private instance (P : ConsPres D e) (i : P.set.partition.index) :
    IsImmersion (partImm P i) :=
  reducedLocallyClosedInclusion_isImmersion _ _

private theorem partImm_range (P : ConsPres D e) (i : P.set.partition.index) :
    Set.range (partImm P i) = P.set.partition.piece i :=
  reducedLocallyClosedInclusion_range _ _

private theorem part_partition (P : ConsPres D e) (x : Aff k (D.dim + P.N)) :
    x ∈ P.Z ↔ ∃! i, x ∈ Set.range (partImm P i) := by
  change x ∈ P.set.carrier ↔ _
  simpa only [partImm_range] using P.set.partition.partition x

/-- An immersion of ambient affine spaces over the base preserves a presentation class
when its image is the new carrier and it preserves the phase. -/
theorem ConsPres.cls_eq_image (P Q : ConsPres D e)
    (f : Aff k (D.dim + P.N) ⟶ Aff k (D.dim + Q.N)) [IsImmersion f]
    (hZ : Q.Z = f '' P.Z) (hbase : f ≫ Q.proj.hom = P.proj.hom)
    (hphase : f.appTop.hom (polyPhase Q.phase) = polyPhase P.phase) :
    Q.cls = P.cls := by
  calc
    Q.cls = ∑ i, K0.cls (part P i) := by
      apply Q.cls_eq_sum (part P) (fun i => partImm P i ≫ f)
      · intro i
        rw [Category.assoc, hbase]
        rfl
      · intro i
        rw [appTop_comp_apply, hphase]
        rfl
      · intro i y
        rw [hZ]
        exact ⟨partImm P i y, (P.set.pieceAdm e i).1.mem y, rfl⟩
      · intro x
        rw [hZ]
        have hr (i : P.set.partition.index) :
            Set.range (partImm P i ≫ f) = f '' Set.range (partImm P i) := by
          change Set.range (f ∘ partImm P i) = _
          exact Set.range_comp ..
        simp_rw [hr]
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨i, hi, hu⟩ := (part_partition P y).mp hy
          refine ⟨i, ⟨y, hi, rfl⟩, ?_⟩
          rintro j ⟨z, hz, hz'⟩
          exact hu j (f.isEmbedding.injective hz' ▸ hz)
        · rintro ⟨i, ⟨y, hy, rfl⟩, _⟩
          exact ⟨y, P.set.partition_subset i ((partImm_range P i).subset hy), rfl⟩
    _ = P.cls := by
      symm
      exact P.cls_eq_sum (part P) (partImm P) (fun _ => rfl) (fun _ => rfl)
        (fun i y => (P.set.pieceAdm e i).1.mem y) (part_partition P)

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K]

/-- The points of a presentation as a definable family, with the given polynomial phase. -/
def ConsPres.defPoints (P : ConsPres D e) : DefOver K D e where
  n := P.N
  carrier := (consPoints (N := K) P.Z P.isConstructible P.phase P.phase_zero).carrier
  definable := (consPoints (N := K) P.Z P.isConstructible P.phase P.phase_zero).definable
  liesOver v hv := by
    rw [← affProj_tuplePoint]
    exact P.liesOver _ hv
  phase := fun v => MvPolynomial.aeval v P.phase
  phase_definable := (consPoints (N := K) P.Z P.isConstructible P.phase P.phase_zero).phase_definable
  phase_zero he v _ := by simp [P.phase_zero he]

/-- A phase graph gives a presentation by retaining the value of the phase as a coordinate. -/
def DefOver.graphPresentation (A : DefOver K D e) : ConsPres D e where
  N := A.n + 1
  Z := A.graphCarrier
  isConstructible := (A.graphCarrier_spec).1
  liesOver := A.graphProj.mapsTo
  phase := A.graphPhase
  phase_zero := A.graphPhase_zero

/-- The relative class is the class of the phase graph presentation. -/
theorem DefOver.graphPresentation_cls (A : DefOver K D e) :
    A.graphPresentation.cls = defClass A := rfl

private def polyGraphHom {n : ℕ} (φ : MvPolynomial (Fin n) k) :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.aeval (Fin.snoc MvPolynomial.X φ)

private def polyGraph {n : ℕ} (φ : MvPolynomial (Fin n) k) :
    Aff k n ⟶ Aff k (n + 1) :=
  Spec.map (CommRingCat.ofHom (polyGraphHom φ).toRingHom)

omit [CharZero k] in
private theorem polyGraphHom_rename {n : ℕ} (φ : MvPolynomial (Fin n) k) :
    (polyGraphHom φ).comp (MvPolynomial.rename (Fin.castSucc : Fin n → Fin (n + 1))) =
      AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [polyGraphHom]

omit [CharZero k] in
private theorem polyGraph_proj {n : ℕ} (φ : MvPolynomial (Fin n) k) :
    polyGraph φ ≫ affProj n 1 = 𝟙 _ := by
  rw [polyGraph, affProj, ← Spec.map_comp, ← Spec.map_id]
  exact congrArg (fun f : MvPolynomial (Fin n) k →ₐ[k] _ => Spec.map (CommRingCat.ofHom f.toRingHom))
    (polyGraphHom_rename φ)

private instance {n : ℕ} (φ : MvPolynomial (Fin n) k) : IsClosedImmersion (polyGraph φ) :=
  IsClosedImmersion.spec_of_surjective _ fun f =>
    ⟨MvPolynomial.rename Fin.castSucc f, DFunLike.congr_fun (polyGraphHom_rename φ) f⟩

omit [CharZero k] [IsAlgClosed K] [CharZero K] in
private theorem polyGraph_tuplePoint {n : ℕ} (φ : MvPolynomial (Fin n) k) (v : Fin n → K) :
    polyGraph φ (tuplePoint v) = tuplePoint (Fin.snoc v (MvPolynomial.aeval v φ)) := by
  rw [polyGraph, polyGraphHom, tuplePoint_spec_aeval]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- The relative class of the points of a presentation is the class of that presentation. -/
theorem ConsPres.defClass_defPoints (P : ConsPres D e) :
    defClass (P.defPoints (K := K)) = P.cls := by
  let A := P.defPoints (K := K)
  rw [← A.graphPresentation_cls]
  apply P.cls_eq_image A.graphPresentation (polyGraph P.phase)
  · apply constructible_eq_of_tuplePoints (𝕂 := K)
    · exact A.graphPresentation.isConstructible
    · exact IsConstructible.image_of_isClosedEmbedding
        (polyGraph P.phase).isClosedEmbedding
        (fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _) P.isConstructible
    · intro v
      change Fin (D.dim + P.N + 1) → K at v
      change tuplePoint (k := k) v ∈ A.graphCarrier ↔
        tuplePoint (k := k) v ∈ polyGraph P.phase '' P.Z
      rw [(A.graphCarrier_spec).2 v]
      change (tuplePoint (k := k) (Fin.init v) ∈ P.Z ∧
        v (Fin.last (D.dim + P.N)) = MvPolynomial.aeval (Fin.init v) P.phase) ↔ _
      constructor
      · rintro ⟨hv, ht⟩
        refine ⟨tuplePoint (Fin.init v), hv, ?_⟩
        rw [polyGraph_tuplePoint, ← ht, Fin.snoc_init_self]
      · rintro ⟨x, hx, he⟩
        have he' := congrArg (fun z => affProj (k := k) (D.dim + P.N) 1 z) he
        change (polyGraph P.phase ≫ affProj _ 1) x = _ at he'
        rw [polyGraph_proj, affProj_tuplePoint] at he'
        change x = tuplePoint (Fin.init v) at he'
        refine ⟨he' ▸ hx, ?_⟩
        rw [he', polyGraph_tuplePoint] at he
        -- The phase equation follows from the last variable of the polynomial graph.
        have hm : MvPolynomial.X (Fin.last (D.dim + P.N)) -
            MvPolynomial.rename Fin.castSucc P.phase ∈
            (tuplePoint (k := k) v).asIdeal := by
          rw [← he]
          change MvPolynomial.aeval (Fin.snoc (Fin.init v)
            (MvPolynomial.aeval (Fin.init v) P.phase))
              (MvPolynomial.X (Fin.last (D.dim + P.N)) -
                MvPolynomial.rename Fin.castSucc P.phase) = 0
          rw [map_sub, MvPolynomial.aeval_X, Fin.snoc_last, MvPolynomial.aeval_rename]
          simp [Function.comp_def]
        change MvPolynomial.aeval v _ = 0 at hm
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, sub_eq_zero] at hm
        exact hm
  · change polyGraph P.phase ≫ affProj D.dim (P.N + 1) = affProj D.dim P.N
    rw [← affProj_comp, ← Category.assoc, polyGraph_proj, Category.id_comp]
  · change (polyGraph P.phase).appTop.hom (polyPhase (A.graphPhase)) = polyPhase P.phase
    rw [polyGraph, polyPhase_spec]
    congr 1
    cases e
    · simp [DefOver.graphPhase, P.phase_zero]
    · change polyGraphHom P.phase (MvPolynomial.X (Fin.last (D.dim + P.N))) = P.phase
      simp [polyGraphHom]


section AffineLine

open CategoryTheory.Limits Algebra.TensorProduct
open scoped TensorProduct

private def lineProj (m : ℕ) : Aff k (m + 1) ⟶ Aff k 1 :=
  Spec.map (CommRingCat.ofHom
    (MvPolynomial.rename (fun _ : Fin 1 => Fin.last m)).toRingHom)

private def lineTensorEquiv (m : ℕ) :
    MvPolynomial (Fin m) k ⊗[k] MvPolynomial (Fin 1) k ≃ₐ[k] MvPolynomial (Fin (m + 1)) k :=
  (MvPolynomial.tensorEquivSum k (Fin m) (Fin 1) k).trans
    (MvPolynomial.renameEquiv k finSumFinEquiv)

private def linePullbackIso (m : ℕ) :
    Aff k (m + 1) ≅ pullback (affStr k m) (affStr k 1) :=
  (Scheme.Spec.mapIso (lineTensorEquiv (k := k) m).toRingEquiv.toCommRingCatIso.op) ≪≫
    (pullbackSpecIso k (MvPolynomial (Fin m) k) (MvPolynomial (Fin 1) k)).symm

omit [CharZero k] in
set_option maxHeartbeats 1400000 in
private theorem linePullbackIso_fst (m : ℕ) :
    (linePullbackIso (k := k) m).hom ≫ pullback.fst _ _ = affProj m 1 := by
  change (Spec.map _ ≫ (pullbackSpecIso k (MvPolynomial (Fin m) k)
    (MvPolynomial (Fin 1) k)).inv) ≫ pullback.fst _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_fst, affProj, ← Spec.map_comp]
  have h : (lineTensorEquiv (k := k) m).toAlgHom.comp includeLeft =
      MvPolynomial.rename (Fin.castAdd 1 : Fin m → Fin (m + 1)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [lineTensorEquiv]
  exact congrArg (fun f : MvPolynomial (Fin m) k →ₐ[k] _ =>
    Spec.map (CommRingCat.ofHom f.toRingHom)) h

omit [CharZero k] in
set_option maxHeartbeats 1400000 in
private theorem linePullbackIso_snd (m : ℕ) :
    (linePullbackIso (k := k) m).hom ≫ pullback.snd _ _ = lineProj m := by
  change (Spec.map _ ≫ (pullbackSpecIso k (MvPolynomial (Fin m) k)
    (MvPolynomial (Fin 1) k)).inv) ≫ pullback.snd _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_snd, lineProj, ← Spec.map_comp]
  have h : (lineTensorEquiv (k := k) m).toAlgHom.comp includeRight =
      MvPolynomial.rename (fun _ : Fin 1 => Fin.last m) := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [lineTensorEquiv]
    exact Fin.ext rfl
  exact congrArg (fun f : MvPolynomial (Fin 1) k →ₐ[k] _ =>
    Spec.map (CommRingCat.ofHom f.toRingHom)) h

private def lineReducedIso (m : ℕ) :
    reducedPullback (affStr k m) (affStr k 1) ≅ Aff k (m + 1) := by
  haveI : IsReduced (Aff k (m + 1)) := by
    apply (affine_isReduced_iff _).mpr
    change _root_.IsReduced (MvPolynomial (Fin (m + 1)) k)
    infer_instance
  haveI : IsReduced (pullback (affStr k m) (affStr k 1)) :=
    isReduced_of_isOpenImmersion (linePullbackIso (k := k) m).inv
  let f := schemeReductionMap (pullback (affStr k m) (affStr k 1))
  let g := schemeReductionLift (𝟙 (pullback (affStr k m) (affStr k 1)))
  have hg : g ≫ f = 𝟙 _ := schemeReductionLift_fac _
  letI : IsClosedImmersion f := schemeReductionMap_isClosedImmersion _
  let iso : reducedPullback (affStr k m) (affStr k 1) ≅ pullback (affStr k m) (affStr k 1) :=
    ⟨f, g, (cancel_mono f).mp (by rw [Category.assoc, hg, Category.comp_id, Category.id_comp]), hg⟩
  exact iso ≪≫ (linePullbackIso (k := k) m).symm

omit [CharZero k] in
private theorem lineReducedIso_fst (m : ℕ) :
    (lineReducedIso (k := k) m).hom ≫ affProj m 1 =
      reducedPullbackFst (affStr k m) (affStr k 1) := by
  rw [← linePullbackIso_fst, lineReducedIso]
  simp [reducedPullbackFst]

omit [CharZero k] in
private theorem lineReducedIso_snd (m : ℕ) :
    (lineReducedIso (k := k) m).hom ≫ lineProj m =
      reducedPullbackSnd (affStr k m) (affStr k 1) := by
  rw [← linePullbackIso_snd, lineReducedIso]
  simp [reducedPullbackSnd]

/-- Appending one affine coordinate, and adding that coordinate to the phase. -/
def ConsPres.expCylinder (P : ConsPres D true) : ConsPres D true where
  N := P.N + 1
  Z := affProj (D.dim + P.N) 1 ⁻¹' P.Z
  isConstructible := by
    apply P.isConstructible.preimage (affProj (D.dim + P.N) 1).continuous
    intro U hU _
    have := aff_noetherianSpace k (D.dim + P.N + 1)
    exact (TopologicalSpace.NoetherianSpace.isCompact _).isRetrocompact
      (hU.preimage (affProj (D.dim + P.N) 1).continuous)
  liesOver x hx := by
    rw [← affProj_comp]
    exact P.liesOver _ hx
  phase := MvPolynomial.rename Fin.castSucc P.phase + MvPolynomial.X (Fin.last (D.dim + P.N))
  phase_zero h := Bool.noConfusion h

private def linePart (P : ConsPres D true) (i : P.set.partition.index) : Adm D true :=
  ((part P i).1.timesLine).admExp

private def linePartMap (P : ConsPres D true) (i : P.set.partition.index) :
    (linePart P i).1.Y.X ⟶ Aff k (D.dim + P.expCylinder.N) :=
  reducedPullbackMap (part P i).1.Y.str (affStr k 1)
      (affStr k (D.dim + P.N)) (affStr k 1)
      (partImm P i) (𝟙 _) rfl (Category.id_comp _).symm ≫ (lineReducedIso _).hom

private instance (P : ConsPres D true) (i : P.set.partition.index) :
    IsImmersion (linePartMap P i) := by
  unfold linePartMap
  have := reducedPullbackMap_immersion (part P i).1.Y.str (affStr k 1)
    (affStr k (D.dim + P.N)) (affStr k 1) (partImm P i) (𝟙 _) rfl (Category.id_comp _).symm
  infer_instance

private theorem linePartMap_fst (P : ConsPres D true) (i : P.set.partition.index) :
    linePartMap P i ≫ affProj (D.dim + P.N) 1 = RelVar.timesLineFst (part P i).1 ≫ partImm P i := by
  rw [linePartMap, Category.assoc, lineReducedIso_fst, reducedPullbackMap_fst]
  rfl

private theorem linePartMap_snd (P : ConsPres D true) (i : P.set.partition.index) :
    linePartMap P i ≫ lineProj (D.dim + P.N) = RelVar.timesLineSnd (part P i).1 := by
  rw [linePartMap, Category.assoc, lineReducedIso_snd, reducedPullbackMap_snd, Category.comp_id]
  rfl

private theorem linePartMap_range (P : ConsPres D true) (i : P.set.partition.index) :
    Set.range (linePartMap P i) =
      affProj (D.dim + P.N) 1 ⁻¹' Set.range (partImm P i) := by
  rw [linePartMap]
  change Set.range ((lineReducedIso (k := k) (D.dim + P.N)).hom ∘
    reducedPullbackMap _ _ _ _ (partImm P i) (𝟙 _) rfl (Category.id_comp _).symm) = _
  have h : Set.range (𝟙 (Aff k 1) : Aff k 1 ⟶ Aff k 1) = Set.univ := Set.range_id
  rw [Set.range_comp, reducedPullbackMap_range, h, Set.preimage_univ, Set.inter_univ]
  rw [← lineReducedIso_fst]
  change (lineReducedIso (k := k) (D.dim + P.N)).hom ''
    ((lineReducedIso (k := k) (D.dim + P.N)).hom ⁻¹'
      (affProj (D.dim + P.N) 1 ⁻¹' Set.range (partImm P i))) = _
  exact Set.image_preimage_eq _ ((lineReducedIso (k := k) (D.dim + P.N)).hom).surjective

set_option maxHeartbeats 800000 in
/-- The affine cylinder with its added line phase has zero class. -/
theorem ConsPres.cls_expCylinder (P : ConsPres D true) : P.expCylinder.cls = 0 := by
  have hpart (x : Aff k (D.dim + P.expCylinder.N)) :
      x ∈ P.expCylinder.Z ↔ ∃! i, x ∈ Set.range (linePartMap P i) := by
    simp only [linePartMap_range, Set.mem_preimage]
    exact part_partition P _
  rw [P.expCylinder.cls_eq_sum (linePart P) (linePartMap P)]
  · exact Finset.sum_eq_zero fun i _ => K0.cls_timesLine rfl (part P i)
  · intro i
    change linePartMap P i ≫ affProj D.dim (P.N + 1) = _
    rw [← affProj_comp, ← Category.assoc, linePartMap_fst, Category.assoc]
    rfl
  · intro i
    change (linePartMap P i).appTop.hom
      (polyPhase (MvPolynomial.rename Fin.castSucc P.phase + MvPolynomial.X (Fin.last _))) = _
    have h₁ : polyPhase (MvPolynomial.rename Fin.castSucc P.phase) =
        (affProj (k := k) (D.dim + P.N) 1).appTop.hom (polyPhase P.phase) :=
      (polyPhase_spec _ _).symm
    have h₂ : polyPhase (MvPolynomial.X (Fin.last (D.dim + P.N))) =
        (lineProj (k := k) (D.dim + P.N)).appTop.hom lineCoord := by
      change _ = (lineProj (D.dim + P.N)).appTop.hom (polyPhase (MvPolynomial.X 0))
      rw [lineProj, polyPhase_spec, MvPolynomial.rename_X]
    rw [polyPhase_add, map_add, h₁, h₂]
    refine (congrArg₂ (· + ·)
      (appTop_comp_apply (linePartMap P i) (affProj (D.dim + P.N) 1) (polyPhase P.phase)).symm
      (appTop_comp_apply (linePartMap P i) (lineProj (D.dim + P.N)) lineCoord).symm).trans ?_
    have hf := congrArg (fun f : (linePart P i).1.Y.X ⟶ Aff k (D.dim + P.N) =>
      f.appTop.hom (polyPhase P.phase)) (linePartMap_fst P i)
    have hg := congrArg (fun f : (linePart P i).1.Y.X ⟶ Aff k 1 =>
      f.appTop.hom lineCoord) (linePartMap_snd P i)
    exact congrArg₂ (· + ·)
      (hf.trans (appTop_comp_apply (RelVar.timesLineFst (part P i).1) (partImm P i) (polyPhase P.phase)))
      hg
  · intro i y
    change linePartMap P i y ∈ affProj (D.dim + P.N) 1 ⁻¹' P.Z
    exact Set.mem_of_mem_of_subset ((linePartMap_range P i).subset (Set.mem_range_self y))
      (Set.preimage_mono (by
        rw [partImm_range]
        exact P.set.partition_subset i))
  · exact hpart

private def lineGraphForward {m : ℕ} :
    Fin (m + 1 + 1) → MvPolynomial (Fin (m + 1 + 1)) k :=
  Fin.snoc (Fin.snoc (fun i : Fin m => MvPolynomial.X i.castSucc.castSucc)
    (MvPolynomial.X (Fin.last (m + 1))))
    (MvPolynomial.X (Fin.last m).castSucc + MvPolynomial.X (Fin.last (m + 1)))

private def lineGraphBackward {m : ℕ} :
    Fin (m + 1 + 1) → MvPolynomial (Fin (m + 1 + 1)) k :=
  Fin.snoc (Fin.snoc (fun i : Fin m => MvPolynomial.X i.castSucc.castSucc)
    (MvPolynomial.X (Fin.last (m + 1)) - MvPolynomial.X (Fin.last m).castSucc))
    (MvPolynomial.X (Fin.last m).castSucc)

private def lineGraphEquiv (m : ℕ) :
    MvPolynomial (Fin (m + 1 + 1)) k ≃ₐ[k] MvPolynomial (Fin (m + 1 + 1)) k :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval lineGraphForward) (MvPolynomial.aeval lineGraphBackward)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      induction i using Fin.lastCases with
      | last => simp [lineGraphForward, lineGraphBackward]
      | cast i =>
        induction i using Fin.lastCases <;> simp [lineGraphForward, lineGraphBackward])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      induction i using Fin.lastCases with
      | last => simp [lineGraphForward, lineGraphBackward]
      | cast i =>
        induction i using Fin.lastCases <;> simp [lineGraphForward, lineGraphBackward])

private def lineGraphIso (m : ℕ) : Aff k (m + 1 + 1) ≅ Aff k (m + 1 + 1) :=
  Scheme.Spec.mapIso (lineGraphEquiv (k := k) m).toRingEquiv.toCommRingCatIso.op

omit [CharZero k] [IsAlgClosed K] [CharZero K] in
set_option maxHeartbeats 1400000 in
private theorem lineGraphIso_inv_tuplePoint {m : ℕ} (v : Fin (m + 1 + 1) → K) :
    (lineGraphIso (k := k) m).inv (tuplePoint v) =
      tuplePoint (Fin.snoc (Fin.snoc (Fin.init (Fin.init v))
        (v (Fin.last (m + 1)) - v (Fin.last m).castSucc)) (v (Fin.last m).castSucc)) := by
  change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) (lineGraphBackward (k := k) (m := m))).toRingHom) _ = _
  rw [tuplePoint_spec_aeval]
  congr 1
  funext i
  induction i using Fin.lastCases with
  | last => simp [lineGraphBackward]
  | cast i =>
    induction i using Fin.lastCases <;> simp [lineGraphBackward, Fin.init]

private theorem lineGraphIso_over (A : DefOver K D true) :
    (lineGraphIso (k := k) (D.dim + A.n)).hom ≫ affProj D.dim (A.n + 1 + 1) =
      affProj D.dim (A.n + 1 + 1) := by
  change Spec.map (CommRingCat.ofHom (lineGraphEquiv (D.dim + A.n)).toAlgHom.toRingHom) ≫ _ = _
  rw [affProj, ← Spec.map_comp]
  have h : (lineGraphEquiv (k := k) (D.dim + A.n)).toAlgHom.comp
      (MvPolynomial.rename (Fin.castAdd (A.n + 1 + 1))) =
      MvPolynomial.rename (Fin.castAdd (A.n + 1 + 1) : Fin D.dim → _) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
    change MvPolynomial.aeval lineGraphForward (MvPolynomial.X (Fin.castAdd (A.n + 1 + 1) i)) = _
    have he : Fin.castAdd (A.n + 1 + 1) i = (Fin.castAdd A.n i).castSucc.castSucc := Fin.ext rfl
    have hh : MvPolynomial.rename (R := k) (Fin.castAdd (A.n + 1 + 1))
        (MvPolynomial.X i) = MvPolynomial.X ((Fin.castAdd A.n i).castSucc.castSucc) :=
      (MvPolynomial.rename_X _ _).trans (congrArg MvPolynomial.X he)
    apply Eq.trans ?_ hh.symm
    exact (congrArg (fun j => MvPolynomial.aeval lineGraphForward (MvPolynomial.X j)) he).trans
      (by simp [lineGraphForward])
  exact congrArg (fun p : MvPolynomial (Fin D.dim) k →ₐ[k] _ =>
    Spec.map (CommRingCat.ofHom p.toRingHom)) h

/-- A presentation of the graph of the phase after adding one line coordinate to it. -/
def DefOver.lineGraphPresentation (A : DefOver K D true) : ConsPres D true where
  N := A.n + 1 + 1
  Z := (lineGraphIso (D.dim + A.n)).inv ⁻¹' A.graphPresentation.expCylinder.Z
  isConstructible := by
    apply IsConstructible.preimage (lineGraphIso (D.dim + A.n)).inv.continuous
    · intro U hU _
      have := aff_noetherianSpace k (D.dim + A.n + 1 + 1)
      exact (TopologicalSpace.NoetherianSpace.isCompact _).isRetrocompact
        (hU.preimage (lineGraphIso (D.dim + A.n)).inv.continuous)
    · exact A.graphPresentation.expCylinder.isConstructible
  liesOver x hx := by
    have h := A.graphPresentation.expCylinder.liesOver _ hx
    have he : (lineGraphIso (k := k) (D.dim + A.n)).inv ≫
        affProj D.dim (A.n + 1 + 1) = affProj D.dim (A.n + 1 + 1) := by
      calc
        _ = (lineGraphIso (k := k) (D.dim + A.n)).inv ≫
            ((lineGraphIso (D.dim + A.n)).hom ≫ affProj D.dim (A.n + 1 + 1)) :=
          congrArg _ (lineGraphIso_over A).symm
        _ = _ := Iso.inv_hom_id_assoc _ _
    exact (congrArg (fun f => f x) he) ▸ h
  phase := MvPolynomial.X (Fin.last (D.dim + A.n + 1))
  phase_zero h := Bool.noConfusion h

/-- A tuple in the graph of the cylinder has the old phase obtained by subtracting
the new line coordinate from the phase coordinate. -/
theorem DefOver.lineGraphPresentation_mem (A : DefOver K D true)
    (v : Fin (D.dim + A.n + 1 + 1) → K) :
    tuplePoint (k := k) v ∈ A.lineGraphPresentation.Z ↔
      tuplePoint (k := k) (Fin.snoc (Fin.init (Fin.init v))
        (v (Fin.last (D.dim + A.n + 1)) - v (Fin.last (D.dim + A.n)).castSucc))
          ∈ A.graphCarrier := by
  change affProj (D.dim + A.n + 1) 1
    ((lineGraphIso (k := k) (D.dim + A.n)).inv (tuplePoint v)) ∈ A.graphCarrier ↔ _
  rw [lineGraphIso_inv_tuplePoint, affProj_tuplePoint]
  have h (i : Fin (D.dim + A.n + 1)) : Fin.castAdd 1 i = i.castSucc := Fin.ext rfl
  simp only [h, Fin.snoc_castSucc]

/-- Adding the line coordinate to the phase makes the graph presentation class zero. -/
theorem DefOver.lineGraphPresentation_cls (A : DefOver K D true) :
    A.lineGraphPresentation.cls = 0 := by
  let P := A.graphPresentation.expCylinder
  let f := (lineGraphIso (k := k) (D.dim + A.n)).hom
  have hZ : A.lineGraphPresentation.Z = f '' P.Z := by
    ext x
    let E := Scheme.homeoOfIso (lineGraphIso (k := k) (D.dim + A.n))
    change E.symm x ∈ P.Z ↔ x ∈ E '' P.Z
    constructor
    · intro hx
      exact ⟨E.symm x, hx, E.apply_symm_apply x⟩
    · rintro ⟨y, hy, he⟩
      exact (E.symm_apply_eq.mpr he.symm) ▸ hy
  apply (P.cls_eq_image A.lineGraphPresentation f hZ (lineGraphIso_over A) ?_).trans
    A.graphPresentation.cls_expCylinder
  change (Spec.map (CommRingCat.ofHom (lineGraphEquiv (D.dim + A.n)).toAlgHom.toRingHom)).appTop.hom
    (polyPhase (MvPolynomial.X (Fin.last (D.dim + A.n + 1)))) = _
  rw [polyPhase_spec]
  congr 1
  change MvPolynomial.aeval lineGraphForward (MvPolynomial.X (Fin.last (D.dim + A.n + 1))) =
    MvPolynomial.rename Fin.castSucc (MvPolynomial.X (Fin.last (D.dim + A.n))) +
      MvPolynomial.X (Fin.last (D.dim + A.n + 1))
  simp [lineGraphForward]

end AffineLine

end SpecializingHK.PaperIII.Section4
