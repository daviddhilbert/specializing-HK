import SpecializingHK.PaperIII.Section4.FibreDetectionAux2
import SpecializingHK.PaperIII.Section4.FibreDetectionAux3

/-! Tagged unions of the phase graphs in a cancellation witness. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory Topology
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] [CharZero k] {D : ConsSet k} {e : Bool}

private def part (P : ConsPres D e) (i : P.set.partition.index) : Adm D e :=
  let B := P.set.pieceAdm e i
  Adm.push P.proj ⟨{B.1 with phase := B.1.map.appTop.hom (polyPhase P.phase)}, by
    by_cases he : e = false
    · exact Or.inr (by simp [P.phase_zero he, polyPhase])
    · exact Or.inl (Bool.eq_true_of_not_eq_false he)⟩

private def partImm (P : ConsPres D e) (i : P.set.partition.index) :
    (part P i).1.Y.X ⟶ Aff k (D.dim + P.N) := (P.set.pieceAdm e i).1.map

private instance (P : ConsPres D e) (i : P.set.partition.index) : IsImmersion (partImm P i) :=
  reducedLocallyClosedInclusion_isImmersion _ _

private theorem partImm_range (P : ConsPres D e) (i : P.set.partition.index) :
    Set.range (partImm P i) = P.set.partition.piece i := reducedLocallyClosedInclusion_range _ _

private theorem part_partition (P : ConsPres D e) (x : Aff k (D.dim + P.N)) :
    x ∈ P.Z ↔ ∃! i, x ∈ Set.range (partImm P i) := by
  change x ∈ P.set.carrier ↔ _
  simpa only [partImm_range] using P.set.partition.partition x

private theorem parts_cls (P : ConsPres D e) : P.cls = ∑ i, K0.cls (part P i) :=
  P.cls_eq_sum (part P) (partImm P) (fun _ => rfl) (fun _ => rfl)
    (fun i y => (P.set.pieceAdm e i).1.mem y) (part_partition P)

private theorem image_partition (P R : ConsPres D e)
    (f : Aff k (D.dim + P.N) ⟶ Aff k (D.dim + R.N)) [IsImmersion f]
    (x : Aff k (D.dim + R.N)) :
    x ∈ f '' P.Z ↔ ∃! i, x ∈ Set.range (partImm P i ≫ f) := by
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

set_option maxHeartbeats 700000 in
private theorem cls_union_images (P Q R : ConsPres D e)
    (f : Aff k (D.dim + P.N) ⟶ Aff k (D.dim + R.N))
    (g : Aff k (D.dim + Q.N) ⟶ Aff k (D.dim + R.N)) [IsImmersion f] [IsImmersion g]
    (hZ : R.Z = f '' P.Z ∪ g '' Q.Z) (hd : Disjoint (f '' P.Z) (g '' Q.Z))
    (hf : f ≫ R.proj.hom = P.proj.hom) (hg : g ≫ R.proj.hom = Q.proj.hom)
    (hp : f.appTop.hom (polyPhase R.phase) = polyPhase P.phase)
    (hq : g.appTop.hom (polyPhase R.phase) = polyPhase Q.phase) :
    R.cls = P.cls + Q.cls := by
  let I := P.set.partition.index ⊕ Q.set.partition.index
  let B : I → Adm D e := Sum.elim (part P) (part Q)
  let j : ∀ i : I, (B i).1.Y.X ⟶ Aff k (D.dim + R.N) :=
    fun i => Sum.casesOn i (fun i => partImm P i ≫ f) (fun i => partImm Q i ≫ g)
  have hj (i : I) : IsImmersion (j i) := by
    cases i <;> dsimp [j, B] <;> infer_instance
  rw [parts_cls P, parts_cls Q]
  trans ∑ i : I, K0.cls (B i)
  · refine @ConsPres.cls_eq_sum _ _ _ _ _ R I _ B j hj ?_ ?_ ?_ ?_
    · intro i
      cases i <;> dsimp [j, B] <;> rw [Category.assoc]
      · rw [hf]
        rfl
      · rw [hg]
        rfl
    · intro i
      cases i with
      | inl i =>
        change (partImm P i ≫ f).appTop.hom (polyPhase R.phase) = (part P i).1.phase
        rw [appTop_comp_apply, hp]
        rfl
      | inr i =>
        change (partImm Q i ≫ g).appTop.hom (polyPhase R.phase) = (part Q i).1.phase
        rw [appTop_comp_apply, hq]
        rfl
    · intro i y
      rw [hZ]
      cases i with
      | inl i => exact Or.inl ⟨partImm P i y, (P.set.pieceAdm e i).1.mem y, rfl⟩
      | inr i => exact Or.inr ⟨partImm Q i y, (Q.set.pieceAdm e i).1.mem y, rfl⟩
    · intro x
      rw [hZ]
      constructor
      · rintro (hx | hx)
        · obtain ⟨i, hi, hu⟩ := (image_partition P R f x).mp hx
          refine ⟨Sum.inl i, hi, ?_⟩
          intro j' hj'
          cases j' with
          | inl i' => exact congrArg Sum.inl (hu i' hj')
          | inr i' =>
            obtain ⟨y, hy⟩ := hj'
            exact (Set.disjoint_left.mp hd hx ⟨partImm Q i' y, (Q.set.pieceAdm e i').1.mem y, hy⟩).elim
        · obtain ⟨i, hi, hu⟩ := (image_partition Q R g x).mp hx
          refine ⟨Sum.inr i, hi, ?_⟩
          intro j' hj'
          cases j' with
          | inl i' =>
            obtain ⟨y, hy⟩ := hj'
            exact (Set.disjoint_left.mp hd ⟨partImm P i' y, (P.set.pieceAdm e i').1.mem y, hy⟩ hx).elim
          | inr i' => exact congrArg Sum.inr (hu i' hj')
      · rintro ⟨i, ⟨y, rfl⟩, _⟩
        cases i with
        | inl i => exact Or.inl ⟨partImm P i y, (P.set.pieceAdm e i).1.mem y, rfl⟩
        | inr i => exact Or.inr ⟨partImm Q i y, (Q.set.pieceAdm e i).1.mem y, rfl⟩
  · exact Fintype.sum_sum_type _

section Pad

variable {m n d c : ℕ}

private def castTuple {M : Type} (h : c = d + 1) (v : Fin (d + 1) → M) : Fin c → M :=
  v ∘ Fin.cast h

private def padCoords (m n d : ℕ) (t : k) (h : c = d + 1) :
    Fin (m + (c + 1)) → MvPolynomial (Fin (m + (n + 1))) k :=
  Fin.append (fun i => MvPolynomial.X (Fin.castAdd (n + 1) i))
    (Fin.snoc (castTuple h (FibreFormula.pad (MvPolynomial.C t)
      (fun i => MvPolynomial.X (Fin.natAdd m i.castSucc))))
      (MvPolynomial.X (Fin.natAdd m (Fin.last n))))

private def padHom (m n d : ℕ) (t : k) (h : c = d + 1) :
    Aff k (m + (n + 1)) ⟶ Aff k (m + (c + 1)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (padCoords m n d t h)).toRingHom)

private def readPad (h : c = d + 1) (hn : n ≤ d) : Fin (n + 1) → Fin (c + 1) :=
  Fin.lastCases (Fin.last c) (fun i => (Fin.cast h.symm (Fin.castLE hn i).castSucc).castSucc)

omit [CharZero k] in
private theorem padCoords_read (t : k) (h : c = d + 1) (hn : n ≤ d) (i : Fin (n + 1)) :
    padCoords m n d t h (Fin.natAdd m (readPad h hn i)) = MvPolynomial.X (Fin.natAdd m i) := by
  induction i using Fin.lastCases with
  | last => simp only [padCoords, readPad, Fin.lastCases_last, Fin.append_right, Fin.snoc_last]
  | cast i =>
    simp only [padCoords, readPad, Fin.lastCases_castSucc, Fin.append_right, Fin.snoc_castSucc,
      castTuple, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, FibreFormula.pad,
      Fin.val_castLE, i.isLt, dite_true, Fin.eta]

omit [CharZero k] in
private theorem padCoords_surjective (t : k) (h : c = d + 1) (hn : n ≤ d) :
    Function.Surjective (MvPolynomial.aeval (R := k) (padCoords m n d t h)) := by
  intro f
  refine ⟨MvPolynomial.rename (Fin.append (Fin.castAdd (c + 1))
    (fun i => Fin.natAdd m (readPad h hn i))) f, ?_⟩
  rw [MvPolynomial.aeval_rename]
  have he : padCoords m n d t h ∘ Fin.append (Fin.castAdd (c + 1))
      (fun i => Fin.natAdd m (readPad h hn i)) = MvPolynomial.X := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [padCoords]
    · simp [padCoords_read t h hn]
  rw [he, MvPolynomial.aeval_X_left_apply]

omit [CharZero k] in
private theorem padHom_closed (t : k) (h : c = d + 1) (hn : n ≤ d) :
    IsClosedImmersion (padHom m n d t h) :=
  IsClosedImmersion.spec_of_surjective _ (padCoords_surjective t h hn)

omit [CharZero k] in
private theorem padHom_proj (t : k) (h : c = d + 1) :
    padHom m n d t h ≫ affProj m (c + 1) = affProj m (n + 1) := by
  rw [padHom, affProj, affProj, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro x
    simp
  · intro i
    simp [padCoords]

omit [CharZero k] in
private theorem padHom_disjoint {r : ℕ} (h : c = d + 1) :
    Disjoint (Set.range (padHom (k := k) m n d 0 h)) (Set.range (padHom (k := k) m r d 1 h)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, he⟩
  let i := Fin.natAdd m (Fin.cast h.symm (Fin.last d)).castSucc
  have hcoord (s : ℕ) (t : k) : padCoords m s d t h i = MvPolynomial.C t := by
    simp [i, padCoords, castTuple, FibreFormula.pad]
  have hmem : MvPolynomial.X i ∈ (padHom m n d (0 : k) h x).asIdeal := by
    change MvPolynomial.aeval (padCoords m n d (0 : k) h) (MvPolynomial.X i) ∈ x.asIdeal
    simp [hcoord]
  rw [← he] at hmem
  change MvPolynomial.aeval (padCoords m r d (1 : k) h) (MvPolynomial.X i) ∈ y.asIdeal at hmem
  have hone : (1 : MvPolynomial (Fin (m + (r + 1))) k) ∈ y.asIdeal := by
    simpa [hcoord] using hmem
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)

omit [CharZero k] in
private theorem padHom_phase (t : k) (h : c = d + 1) (e : Bool) :
    (padHom m n d t h).appTop.hom
      (polyPhase (if e = true then MvPolynomial.X (Fin.last (m + c)) else 0)) =
    polyPhase (if e = true then MvPolynomial.X (Fin.last (m + n)) else 0) := by
  have hp : MvPolynomial.aeval (padCoords m n d t h)
      (if e = true then MvPolynomial.X (R := k) (Fin.last (m + c)) else 0) =
    (if e = true then MvPolynomial.X (R := k) (Fin.last (m + n)) else 0) := by
    by_cases he : e = true
    · simp only [he, ite_true, MvPolynomial.aeval_X]
      change padCoords m n d t h (Fin.natAdd m (Fin.last c)) =
        MvPolynomial.X (Fin.natAdd m (Fin.last n))
      simp only [padCoords, Fin.append_right, Fin.snoc_last]
    · simp [he]
  unfold padHom polyPhase
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  exact congrArg (Scheme.ΓSpecIso _).inv hp

omit [CharZero k] in
private theorem spec_image_tuple {K : Type} [Field K] [Algebra k K] {r s : ℕ}
    (f : Fin s → MvPolynomial (Fin r) k) (hf : Function.Surjective (MvPolynomial.aeval (R := k) f))
    (Z : Set (Aff k r)) (w : Fin s → K) :
    tuplePoint (k := k) w ∈ Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) f).toRingHom) '' Z ↔
      ∃ v : Fin r → K, tuplePoint (k := k) v ∈ Z ∧ (fun i => MvPolynomial.aeval v (f i)) = w := by
  let j := Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) f).toRingHom)
  have hj : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ hf
  constructor
  · rintro ⟨y, hy, he⟩
    have hk : RingHom.ker (MvPolynomial.aeval (R := k) f).toRingHom ≤
        RingHom.ker (MvPolynomial.aeval (R := k) w).toRingHom := by
      intro z hz
      change z ∈ (tuplePoint (k := k) w).asIdeal
      rw [← he]
      change MvPolynomial.aeval (R := k) f z ∈ y.asIdeal
      rw [show MvPolynomial.aeval (R := k) f z = 0 from hz]
      exact Ideal.zero_mem _
    let g := AlgHom.liftOfSurjective (MvPolynomial.aeval (R := k) f) hf (MvPolynomial.aeval (R := k) w) hk
    let v := fun i => g (MvPolynomial.X i)
    have hvg : MvPolynomial.aeval v = g := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [v]
    have hv : (fun i => MvPolynomial.aeval v (f i)) = w := by
      funext i
      rw [hvg]
      calc
        g (f i) = g (MvPolynomial.aeval (R := k) f (MvPolynomial.X i)) := by
          rw [MvPolynomial.aeval_X]
        _ = MvPolynomial.aeval (R := k) w (MvPolynomial.X i) :=
          AlgHom.liftOfSurjective_apply _ hf _ hk _
        _ = w i := MvPolynomial.aeval_X w i
    refine ⟨v, ?_, hv⟩
    have h : tuplePoint (k := k) v = y := hj.isClosedEmbedding.injective (by
      change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) f).toRingHom) (tuplePoint v) = _
      rw [tuplePoint_spec_aeval, hv]
      exact he.symm)
    rwa [h]
  · rintro ⟨v, hv, he⟩
    exact ⟨tuplePoint v, hv, (tuplePoint_spec_aeval v f).trans (congrArg tuplePoint he)⟩

omit [CharZero k] in
private theorem padCoords_eval {K : Type} [Field K] [Algebra k K]
    (t : k) (h : c = d + 1) (a : Fin m → K) (x : Fin n → K) (z : K) :
    (fun i => MvPolynomial.aeval (Fin.append a (Fin.snoc x z)) (padCoords m n d t h i)) =
      Fin.append a (Fin.snoc (castTuple h (FibreFormula.pad (algebraMap k K t) x)) z) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [padCoords]
  · induction i using Fin.lastCases with
    | last => simp only [padCoords, Fin.append_right, Fin.snoc_last, MvPolynomial.aeval_X]
    | cast i =>
      simp only [padCoords, Fin.append_right, Fin.snoc_castSucc, castTuple, Function.comp_apply]
      let j := Fin.cast h i
      change MvPolynomial.aeval (Fin.append a (Fin.snoc x z))
        (FibreFormula.pad (MvPolynomial.C t) _ j) =
          FibreFormula.pad (algebraMap k K t) x j
      induction j using Fin.lastCases with
      | last => simp [FibreFormula.pad]
      | cast j =>
        by_cases hj : (j : ℕ) < n
        · simp only [FibreFormula.pad, Fin.snoc_castSucc, hj, dite_true, MvPolynomial.aeval_X,
            Fin.append_right]
        · simp [FibreFormula.pad, hj]

private theorem append_snoc_decomp {M : Type} (w : Fin (m + (n + 1)) → M) :
    ∃ a : Fin m → M, ∃ x : Fin n → M, ∃ z : M, w = Fin.append a (Fin.snoc x z) := by
  refine ⟨fun i => w (Fin.castAdd (n + 1) i), fun i => w (Fin.natAdd m i.castSucc),
    w (Fin.natAdd m (Fin.last n)), ?_⟩
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp
  · induction i using Fin.lastCases <;> simp only [Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc]

private theorem padHom_image_tuple {K : Type} [Field K] [Algebra k K]
    (t : k) (h : c = d + 1) (hn : n ≤ d) (Z : Set (Aff k (m + (n + 1))))
    (a : Fin m → K) (v : Fin c → K) (z : K) :
    tuplePoint (k := k) (Fin.append a (Fin.snoc v z)) ∈ padHom m n d t h '' Z ↔
      ∃ x : Fin n → K, tuplePoint (k := k) (Fin.append a (Fin.snoc x z)) ∈ Z ∧
        v = castTuple h (FibreFormula.pad (algebraMap k K t) x) := by
  rw [padHom, spec_image_tuple _ (padCoords_surjective t h hn)]
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨a', x, z', rfl⟩ := append_snoc_decomp w
    rw [padCoords_eval] at he
    have ha : a' = a := by
      funext i
      simpa only [Fin.append_left] using congrFun he (Fin.castAdd (c + 1) i)
    have hz : z' = z := by
      simpa only [Fin.append_right, Fin.snoc_last] using congrFun he (Fin.natAdd m (Fin.last c))
    have hv : v = castTuple h (FibreFormula.pad (algebraMap k K t) x) := by
      funext i
      simpa only [Fin.append_right, Fin.snoc_castSucc] using
        (congrFun he (Fin.natAdd m i.castSucc)).symm
    exact ⟨x, ha ▸ hz ▸ hw, hv⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Fin.append a (Fin.snoc x z), hx, padCoords_eval t h a x z⟩

end Pad

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K]

set_option maxHeartbeats 700000 in
/-- A phase graph formed as a tagged union has class equal to the sum of the two classes. -/
theorem DefOver.defClass_eq_add_of_paddedGraph (A B C : DefOver K D e)
    (hc : C.n = max A.n B.n + 1)
    (hgraph : ∀ (a : Fin D.dim → K) (v : Fin C.n → K) (z : K),
      tuplePoint (k := k) (Fin.append a (Fin.snoc v z)) ∈ C.graphCarrier ↔
        (∃ x : Fin A.n → K, tuplePoint (k := k) (Fin.append a (Fin.snoc x z)) ∈ A.graphCarrier ∧
          v = FibreFormula.pad 0 x ∘ Fin.cast hc) ∨
        (∃ y : Fin B.n → K, tuplePoint (k := k) (Fin.append a (Fin.snoc y z)) ∈ B.graphCarrier ∧
          v = FibreFormula.pad 1 y ∘ Fin.cast hc)) :
    defClass C = defClass A + defClass B := by
  let f := padHom (k := k) D.dim A.n (max A.n B.n) 0 hc
  let g := padHom (k := k) D.dim B.n (max A.n B.n) 1 hc
  let hf : IsClosedImmersion f := padHom_closed 0 hc (le_max_left _ _)
  let hg : IsClosedImmersion g := padHom_closed 1 hc (le_max_right _ _)
  have hZ : C.graphCarrier = f '' A.graphCarrier ∪ g '' B.graphCarrier := by
    have hn := aff_noetherianSpace k (D.dim + (C.n + 1))
    have hcomp : IsRetrocompact ((Set.range f)ᶜ : Set (Aff k (D.dim + (C.n + 1)))) :=
      fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _
    have hcomp' : IsRetrocompact ((Set.range g)ᶜ : Set (Aff k (D.dim + (C.n + 1)))) :=
      fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _
    apply constructible_eq_of_tuplePoints (𝕂 := K) _ _ (C.graphCarrier_spec).1
      ((IsConstructible.image_of_isClosedEmbedding hf.isClosedEmbedding
          hcomp (A.graphCarrier_spec).1).union
        (IsConstructible.image_of_isClosedEmbedding hg.isClosedEmbedding
          hcomp' (B.graphCarrier_spec).1))
    intro w
    obtain ⟨a, v, z, rfl⟩ := append_snoc_decomp (m := D.dim) (n := C.n) w
    rw [hgraph a v z, Set.mem_union]
    change _ ↔
      tuplePoint (k := k) (Fin.append a (Fin.snoc v z)) ∈
          padHom D.dim A.n (max A.n B.n) (0 : k) hc '' A.graphCarrier ∨
        tuplePoint (k := k) (Fin.append a (Fin.snoc v z)) ∈
          padHom D.dim B.n (max A.n B.n) (1 : k) hc '' B.graphCarrier
    rw [padHom_image_tuple 0 hc (le_max_left _ _), padHom_image_tuple 1 hc (le_max_right _ _)]
    simp [castTuple]
  rw [← A.graphPresentation_cls, ← B.graphPresentation_cls, ← C.graphPresentation_cls]
  apply cls_union_images _ _ _ f g hZ
  · exact (padHom_disjoint hc).mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)
  · exact padHom_proj 0 hc
  · exact padHom_proj 1 hc
  · exact padHom_phase 0 hc e
  · exact padHom_phase 1 hc e

end SpecializingHK.PaperIII.Section4
