import SpecializingHK.PaperIII.Section4.Comparison
import SpecializingHK.PaperIII.Section4.PresentationAux1

/-!
# Paper III, Section 4: classes of varieties are classes of constructible sets

Every variety `Y` over a constructible set `D ⊆ 𝔸^m_k` with a phase is a finite disjoint union of
locally closed affine pieces; each piece, embedded in `𝔸^{m+N}_k` by the map to `𝔸^m_k`, generators
of its coordinate ring and its phase, is isomorphic to a constructible subset `Z` of `𝔸^{m+N}_k`
lying over `D`, with a phase given by a coordinate. So every element of `K0 D e` is a difference of
classes `ρ_!(phased Z φ)` of constructible sets with polynomial phases (`K0.exists_cons_sub`).

These are the "affine presentations" used to compare classes of varieties with classes of definable
sets (`Section4.Points`) and to prove fibre detection (`Section4.FibreDetection`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] [CharZero k] {e : Bool}

/-- The projection `𝔸^{m+N}_k → 𝔸^m_k` onto the first `m` coordinates. -/
def affProj (m N : ℕ) : Aff k (m + N) ⟶ Aff k m :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.rename (Fin.castAdd N : Fin m → Fin (m + N))).toRingHom)

theorem affProj_over (m N : ℕ) : affProj (k := k) m N ≫ affStr k m = affStr k (m + N) := by
  rw [affProj, affStr, ← Spec.map_comp, affStr]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (MvPolynomial.rename (Fin.castAdd N : Fin m → Fin (m + N))).commutes x

/-- A **constructible presentation over `D`**: a constructible subset `Z ⊆ 𝔸^{m+N}_k` lying over
`D` (`m = D.dim`) with a polynomial phase (`0` unless `e = true`). -/
structure ConsPres (D : ConsSet k) (e : Bool) where
  /-- the number of extra coordinates -/
  N : ℕ
  /-- the set -/
  Z : Set (Aff k (D.dim + N))
  isConstructible : IsConstructible Z
  liesOver : ∀ z ∈ Z, affProj D.dim N z ∈ D.carrier
  /-- the phase -/
  phase : MvPolynomial (Fin (D.dim + N)) k
  phase_zero : e = false → phase = 0

namespace ConsPres

variable {D : ConsSet k}

/-- `Z` as a constructible set over `k`. -/
def set (P : ConsPres D e) : ConsSet k := ⟨D.dim + P.N, P.Z, P.isConstructible⟩

/-- The projection `Z → D`. -/
def proj (P : ConsPres D e) : ConsSet.Hom P.set D :=
  ⟨affProj D.dim P.N, affProj_over D.dim P.N, P.liesOver⟩

/-- The class `[Z → D, φ] = ρ_!(phased Z φ)`. -/
def cls (P : ConsPres D e) : K0 D e := K0.push P.proj (K0.phased P.set P.phase P.phase_zero)

set_option maxHeartbeats 800000 in
/-- The class of a presentation is the sum of the classes of any immersed partition
over the base and with the indicated phase. -/
theorem cls_eq_sum (P : ConsPres D e) {ι : Type} [Fintype ι] (A : ι → Adm D e)
    (f : ∀ i, (A i).1.Y.X ⟶ Aff k (D.dim + P.N)) [∀ i, IsImmersion (f i)]
    (hmap : ∀ i, f i ≫ P.proj.hom = (A i).1.map)
    (hphase : ∀ i, (f i).appTop.hom (polyPhase P.phase) = (A i).1.phase)
    (hmem : ∀ i y, f i y ∈ P.Z)
    (hpart : ∀ x, x ∈ P.Z ↔ ∃! i, x ∈ Set.range (f i)) :
    P.cls = ∑ i, K0.cls (A i) := by
  have hf (i : ι) : f i ≫ affStr k P.set.dim = (A i).1.Y.str := by
    rw [← P.proj.over, ← Category.assoc, hmap, (A i).1.over]
  have hB (i : ι) : e = true ∨ (f i).appTop.hom (polyPhase P.phase) = 0 :=
    (A i).2.elim Or.inl (fun hp => Or.inr ((hphase i).trans hp))
  let B (i : ι) : Adm P.set e :=
    ⟨⟨(A i).1.Y, f i, hf i, hmem i, (f i).appTop.hom (polyPhase P.phase)⟩, hB i⟩
  have hphased : K0.phased P.set P.phase P.phase_zero = ∑ i, K0.cls (B i) :=
    K0.phased_immersed_partition P.set P.phase P.phase_zero (fun i => (A i).1.Y) f hf
      (fun i => by rintro _ ⟨y, rfl⟩; exact hmem i y) hpart
  rw [cls, hphased, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [K0.push_cls]
  apply K0.cls_iso
  refine ⟨Iso.refl _, ?_, ?_⟩
  · change 𝟙 _ ≫ (A i).1.map = f i ≫ P.proj.hom
    rw [Category.id_comp, hmap]
  · change (𝟙 ((A i).1.Y.X) :).appTop.hom (A i).1.phase = _
    rw [Scheme.Hom.id_appTop]
    exact (hphase i).symm

section TaggedUnion

omit [CharZero k]

private def tagEval {n M : ℕ} (c : k) :
    MvPolynomial (Fin (M + 1)) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.aeval fun i =>
    if hi : i.val < n then MvPolynomial.X ⟨i.val, hi⟩
    else if i = Fin.last M then MvPolynomial.C c else 0

private theorem tagEval_rename {n M : ℕ} (h : n ≤ M) (c : k)
    (p : MvPolynomial (Fin n) k) :
    tagEval (M := M) c (MvPolynomial.rename (Fin.castLE (h.trans (Nat.le_succ M))) p) = p := by
  unfold tagEval
  rw [MvPolynomial.aeval_rename]
  have hv : (fun (i : Fin (M + 1)) =>
      if hi : i.val < n then MvPolynomial.X ⟨i.val, hi⟩
      else if i = Fin.last M then MvPolynomial.C c else 0) ∘
        Fin.castLE (h.trans (Nat.le_succ M)) = MvPolynomial.X := by
    funext i
    simp [i.isLt]
  rw [hv, MvPolynomial.aeval_X_left_apply]

private theorem tagEval_last {n M : ℕ} (h : n ≤ M) (c : k) :
    tagEval (n := n) c (MvPolynomial.X (Fin.last M)) = MvPolynomial.C c := by
  simp [tagEval, Nat.not_lt.mpr h]

private def tagged (n M : ℕ) (c : k) : Aff k n ⟶ Aff k (M + 1) :=
  Spec.map (CommRingCat.ofHom (tagEval c).toRingHom)

private theorem tagged_closed {n M : ℕ} (h : n ≤ M) (c : k) :
    IsClosedImmersion (tagged n M c) :=
  IsClosedImmersion.spec_of_surjective _ fun p =>
    ⟨MvPolynomial.rename (Fin.castLE (h.trans (Nat.le_succ M))) p, tagEval_rename h c p⟩

private theorem tagged_proj {m n M : ℕ} (c : k) :
    tagged (m + n) (m + M) c ≫ affProj m (M + 1) = affProj m n := by
  rw [tagged, affProj, affProj, ← Spec.map_comp]
  have eq : (tagEval c).comp
      (MvPolynomial.rename (Fin.castAdd (M + 1) : Fin m → Fin (m + M + 1))) =
        MvPolynomial.rename (Fin.castAdd n) := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i.val < m + n := i.isLt.trans_le (Nat.le_add_right _ _)
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, tagEval, MvPolynomial.aeval_X,
      Fin.val_castAdd, dite_eq_left hi]
    rfl
  exact congrArg (fun f : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin (m + n)) k =>
    Spec.map (CommRingCat.ofHom f.toRingHom)) eq

private theorem tagged_disjoint {n n' M : ℕ} (h : n ≤ M) (h' : n' ≤ M) :
    Disjoint (Set.range (tagged (k := k) n M 0)) (Set.range (tagged n' M 1)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, heq⟩
  have hz : MvPolynomial.X (Fin.last M) ∈ (tagged n M (0 : k) x : PrimeSpectrum _).asIdeal := by
    change tagEval (0 : k) (MvPolynomial.X (Fin.last M)) ∈ (x : PrimeSpectrum _).asIdeal
    rw [tagEval_last h, map_zero]
    exact Ideal.zero_mem _
  rw [← heq] at hz
  change tagEval (1 : k) (MvPolynomial.X (Fin.last M)) ∈ (y : PrimeSpectrum _).asIdeal at hz
  rw [tagEval_last h', map_one] at hz
  exact (y : PrimeSpectrum _).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz isUnit_one)

private def taggedPhase {n n' M : ℕ} (h : n ≤ M) (h' : n' ≤ M)
    (p : MvPolynomial (Fin n) k) (q : MvPolynomial (Fin n') k) :
    MvPolynomial (Fin (M + 1)) k :=
  (1 - MvPolynomial.X (Fin.last M)) *
      MvPolynomial.rename (Fin.castLE (h.trans (Nat.le_succ M))) p +
    MvPolynomial.X (Fin.last M) *
      MvPolynomial.rename (Fin.castLE (h'.trans (Nat.le_succ M))) q

private theorem tagEval_phase_left {n n' M : ℕ} (h : n ≤ M) (h' : n' ≤ M)
    (p : MvPolynomial (Fin n) k) (q : MvPolynomial (Fin n') k) :
    tagEval 0 (taggedPhase h h' p q) = p := by
  simp only [taggedPhase, map_add, map_mul, map_sub, map_one, tagEval_last h,
    map_zero, sub_zero, one_mul, zero_mul, add_zero, tagEval_rename h]

private theorem tagEval_phase_right {n n' M : ℕ} (h : n ≤ M) (h' : n' ≤ M)
    (p : MvPolynomial (Fin n) k) (q : MvPolynomial (Fin n') k) :
    tagEval 1 (taggedPhase h h' p q) = q := by
  simp only [taggedPhase, map_add, map_mul, map_sub, map_one, tagEval_last h',
    sub_self, zero_mul, one_mul, zero_add, tagEval_rename h']

private theorem tagged_pullback {n M : ℕ} (c : k) (p : MvPolynomial (Fin (M + 1)) k) :
    (tagged n M c).appTop.hom (polyPhase p) = polyPhase (tagEval c p) := by
  unfold tagged polyPhase
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  rfl

private theorem tagged_constructible {n M : ℕ} (h : n ≤ M) (c : k)
    {S : Set (Aff k n)} (hS : IsConstructible S) :
    IsConstructible (tagged n M c '' S) := by
  have hNoeth : TopologicalSpace.NoetherianSpace (Aff k (M + 1)) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum (MvPolynomial (Fin (M + 1)) k)))
  exact IsConstructible.image_of_isClosedEmbedding (tagged_closed h c).isClosedEmbedding
    (fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _) hS

private theorem le_add_max_left (m n n' : ℕ) : m + n ≤ m + max n n' :=
  Nat.add_le_add_left (le_max_left _ _) _

private theorem le_add_max_right (m n n' : ℕ) : m + n' ≤ m + max n n' :=
  Nat.add_le_add_left (le_max_right _ _) _

/-- Disjoint union of presentations (one extra tag coordinate, zero padding). -/
def add (P Q : ConsPres D e) : ConsPres D e where
  N := max P.N Q.N + 1
  Z := tagged (D.dim + P.N) (D.dim + max P.N Q.N) 0 '' P.Z ∪
    tagged (D.dim + Q.N) (D.dim + max P.N Q.N) 1 '' Q.Z
  isConstructible :=
    (tagged_constructible (le_add_max_left D.dim P.N Q.N) 0 P.isConstructible).union
      (tagged_constructible (le_add_max_right D.dim P.N Q.N) 1 Q.isConstructible)
  liesOver := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · change (tagged (D.dim + P.N) (D.dim + max P.N Q.N) (0 : k) ≫
        affProj D.dim (max P.N Q.N + 1)) x ∈ D.carrier
      rw [tagged_proj]
      exact P.liesOver x hx
    · change (tagged (D.dim + Q.N) (D.dim + max P.N Q.N) (1 : k) ≫
        affProj D.dim (max P.N Q.N + 1)) x ∈ D.carrier
      rw [tagged_proj]
      exact Q.liesOver x hx
  phase := taggedPhase (le_add_max_left D.dim P.N Q.N) (le_add_max_right D.dim P.N Q.N)
    P.phase Q.phase
  phase_zero he := by simp [taggedPhase, P.phase_zero he, Q.phase_zero he]

end TaggedUnion

open DiamondIntegral.Section5

private def partAdm (P : ConsPres D e) (i : P.set.partition.index) : Adm D e :=
  let part := P.set.pieceAdm e i
  Adm.push P.proj (⟨{part.1 with phase := part.1.map.appTop.hom (polyPhase P.phase)}, by
    by_cases he : e = false
    · right
      simp [P.phase_zero he, polyPhase]
    · exact Or.inl (Bool.eq_true_of_not_eq_false he)⟩ : Adm P.set e)

private def partMap (P : ConsPres D e) (i : P.set.partition.index) :
    (P.partAdm i).1.Y.X ⟶ Aff k (D.dim + P.N) := (P.set.pieceAdm e i).1.map

private instance partMap_immersion (P : ConsPres D e) (i : P.set.partition.index) :
    IsImmersion (P.partMap i) :=
  reducedLocallyClosedInclusion_isImmersion _ _

private theorem partMap_range (P : ConsPres D e) (i : P.set.partition.index) :
    Set.range (P.partMap i) = P.set.partition.piece i :=
  reducedLocallyClosedInclusion_range _ _

private theorem cls_eq_parts (P : ConsPres D e) :
    P.cls = ∑ i, K0.cls (P.partAdm i) :=
  P.cls_eq_sum P.partAdm P.partMap (fun _ => rfl) (fun _ => rfl)
    (fun i y => (P.set.pieceAdm e i).1.mem y)
    (fun x => (P.set.partition.partition x).trans
      (existsUnique_congr fun i => by rw [P.partMap_range i]))

private theorem tagged_partMap_image {M : ℕ} (P : ConsPres D e) (c : k)
    (i : P.set.partition.index) :
    Set.range (P.partMap i ≫ tagged (D.dim + P.N) M c) =
      tagged (D.dim + P.N) M c '' P.set.partition.piece i := by
  change Set.range (tagged (D.dim + P.N) M c ∘ P.partMap i) = _
  rw [Set.range_comp, partMap_range]

private theorem tagged_partition {M : ℕ} (P : ConsPres D e) (h : D.dim + P.N ≤ M)
    (c : k) (x : Aff k (M + 1)) :
    x ∈ tagged (D.dim + P.N) M c '' P.Z ↔
      ∃! i, x ∈ Set.range (P.partMap i ≫ tagged (D.dim + P.N) M c) := by
  simp only [tagged_partMap_image]
  have hinj := (tagged_closed h c).isClosedEmbedding.injective
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, hi, hu⟩ := (P.set.partition.partition y).mp hy
    refine ⟨i, ⟨y, hi, rfl⟩, ?_⟩
    rintro j ⟨z, hz, heq⟩
    exact hu _ (hinj heq ▸ hz)
  · rintro ⟨i, ⟨y, hy, rfl⟩, _⟩
    obtain ⟨z, rfl⟩ : y ∈ Set.range (P.partMap i) := (P.partMap_range i).symm ▸ hy
    exact ⟨_, (P.set.pieceAdm e i).1.mem z, rfl⟩

theorem cls_add (P Q : ConsPres D e) : (P.add Q).cls = P.cls + Q.cls := by
  classical
  let M := D.dim + max P.N Q.N
  let L := tagged (D.dim + P.N) M (0 : k)
  let R := tagged (D.dim + Q.N) M (1 : k)
  have hl : D.dim + P.N ≤ M := le_add_max_left D.dim P.N Q.N
  have hr : D.dim + Q.N ≤ M := le_add_max_right D.dim P.N Q.N
  let A : P.set.partition.index ⊕ Q.set.partition.index → Adm D e :=
    Sum.elim P.partAdm Q.partAdm
  let f (i : P.set.partition.index ⊕ Q.set.partition.index) :
      (A i).1.Y.X ⟶ Aff k (D.dim + (P.add Q).N) :=
    match i with
    | .inl j => P.partMap j ≫ L
    | .inr j => Q.partMap j ≫ R
  have hL : IsClosedImmersion L := tagged_closed hl 0
  have hR : IsClosedImmersion R := tagged_closed hr 1
  have (i : P.set.partition.index ⊕ Q.set.partition.index) : IsImmersion (f i) := by
    cases i with
    | inl j =>
      change IsImmersion (P.partMap j ≫ L)
      infer_instance
    | inr j =>
      change IsImmersion (Q.partMap j ≫ R)
      infer_instance
  rw [P.cls_eq_parts, Q.cls_eq_parts, (P.add Q).cls_eq_sum A f]
  · rw [Fintype.sum_sum_type]
    rfl
  · intro i
    cases i with
    | inl j =>
      change (P.partMap j ≫ L) ≫ affProj D.dim (max P.N Q.N + 1) =
        P.partMap j ≫ affProj D.dim P.N
      rw [Category.assoc, tagged_proj]
    | inr j =>
      change (Q.partMap j ≫ R) ≫ affProj D.dim (max P.N Q.N + 1) =
        Q.partMap j ≫ affProj D.dim Q.N
      rw [Category.assoc, tagged_proj]
  · intro i
    cases i with
    | inl j =>
      change (P.partMap j ≫ L).appTop.hom (polyPhase (P.add Q).phase) =
        (P.partMap j).appTop.hom (polyPhase P.phase)
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      change (P.partMap j).appTop.hom ((tagged (D.dim + P.N) M (0 : k)).appTop.hom (polyPhase _)) = _
      rw [tagged_pullback]
      change (P.partMap j).appTop.hom (polyPhase (tagEval 0 (taggedPhase hl hr P.phase Q.phase))) = _
      rw [tagEval_phase_left]
    | inr j =>
      change (Q.partMap j ≫ R).appTop.hom (polyPhase (P.add Q).phase) =
        (Q.partMap j).appTop.hom (polyPhase Q.phase)
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      change (Q.partMap j).appTop.hom ((tagged (D.dim + Q.N) M (1 : k)).appTop.hom (polyPhase _)) = _
      rw [tagged_pullback]
      change (Q.partMap j).appTop.hom (polyPhase (tagEval 1 (taggedPhase hl hr P.phase Q.phase))) = _
      rw [tagEval_phase_right]
  · rintro (i | i) y
    · exact Or.inl ⟨P.partMap i y, (P.set.pieceAdm e i).1.mem y, rfl⟩
    · exact Or.inr ⟨Q.partMap i y, (Q.set.pieceAdm e i).1.mem y, rfl⟩
  · intro x
    change x ∈ L '' P.Z ∪ R '' Q.Z ↔ ∃! i, x ∈ Set.range (f i)
    have hd := Set.disjoint_left.mp (tagged_disjoint (k := k) hl hr)
    have hleft (i : P.set.partition.index) (hx : x ∈ Set.range (f (.inl i))) :
        x ∈ Set.range L := by
      obtain ⟨y, hy⟩ := hx
      exact ⟨P.partMap i y, hy⟩
    have hright (i : Q.set.partition.index) (hx : x ∈ Set.range (f (.inr i))) :
        x ∈ Set.range R := by
      obtain ⟨y, hy⟩ := hx
      exact ⟨Q.partMap i y, hy⟩
    constructor
    · rintro (hx | hx)
      · obtain ⟨i, hi, hu⟩ := (P.tagged_partition hl 0 x).mp hx
        refine ⟨.inl i, hi, ?_⟩
        rintro (j | j) hj
        · exact congrArg Sum.inl (hu j hj)
        · exact (hd (hleft i hi) (hright j hj)).elim
      · obtain ⟨i, hi, hu⟩ := (Q.tagged_partition hr 1 x).mp hx
        refine ⟨.inr i, hi, ?_⟩
        rintro (j | j) hj
        · exact (hd (hleft j hj) (hright i hi)).elim
        · exact congrArg Sum.inr (hu j hj)
    · rintro ⟨i, hi, _⟩
      cases i with
      | inl j =>
        obtain ⟨y, hy⟩ := hi
        exact Or.inl ⟨P.partMap j y, (P.set.pieceAdm e j).1.mem y, hy⟩
      | inr j =>
        obtain ⟨y, hy⟩ := hi
        exact Or.inr ⟨Q.partMap j y, (Q.set.pieceAdm e j).1.mem y, hy⟩

/-- The empty presentation. -/
def empty : ConsPres D e :=
  ⟨0, ∅, IsConstructible.empty, fun _ h => h.elim, 0, fun _ => rfl⟩

theorem cls_empty : (empty : ConsPres D e).cls = 0 := by
  let E : ConsPres D e := empty
  let A : Fin 0 → Adm D e := Fin.elim0
  let f (i : Fin 0) : (A i).1.Y.X ⟶ Aff k (D.dim + E.N) := Fin.elim0 i
  let (i : Fin 0) : IsImmersion (f i) := Fin.elim0 i
  have hpart (x : Aff k (D.dim + E.N)) : x ∈ E.Z ↔ ∃! i, x ∈ Set.range (f i) :=
    ⟨fun hx => hx.elim, fun ⟨i, _⟩ => Fin.elim0 i⟩
  simpa using E.cls_eq_sum A f
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) hpart

private theorem exists_cls_eq_sum {ι : Type} (s : Finset ι) (P : ι → ConsPres D e) :
    ∃ Q : ConsPres D e, (∑ i ∈ s, (P i).cls) = Q.cls := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨empty, by simp [cls_empty]⟩
  | insert i s hi ih =>
    obtain ⟨Q, hQ⟩ := ih
    exact ⟨(P i).add Q, by rw [Finset.sum_insert hi, hQ, cls_add]⟩

end ConsPres

omit [CharZero k] in
/-- An affine variety embeds into affine space using its base coordinates, algebra generators,
and its phase as the last coordinate. -/
private theorem affinePresentationData {D : ConsSet k} (Y : Adm D e) [IsAffine Y.1.Y.X] :
    ∃ (N : ℕ) (f : Y.1.Y.X ⟶ Aff k (D.dim + N))
      (φ : MvPolynomial (Fin (D.dim + N)) k),
      IsClosedImmersion f ∧ f ≫ affProj D.dim N = Y.1.map ∧
        f.appTop (polyPhase φ) = Y.1.phase ∧ (e = false → φ = 0) := by
  let X := Y.1.Y.X
  let structural := Spec.preimage (X.isoSpec.inv ≫ Y.1.Y.str)
  let base := Spec.preimage (X.isoSpec.inv ≫ Y.1.map)
  let : Algebra k Γ(X, ⊤) := structural.hom.toAlgebra
  have hStructural : Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, ⊤))) =
      X.isoSpec.inv ≫ Y.1.Y.str := Spec.map_preimage _
  have hft : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, ⊤)))) := by
    rw [hStructural]
    infer_instance
  have hFiniteType : Algebra.FiniteType k Γ(X, ⊤) := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft)
  let baseAlg : MvPolynomial (Fin D.dim) k →ₐ[k] Γ(X, ⊤) :=
    { base.hom with
      commutes' := fun x => by
        have hcomp : CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin D.dim) k)) ≫ base =
            structural := by
          apply Spec.map_injective
          simp only [Spec.map_comp, base, structural, Spec.map_preimage, Category.assoc]
          rw [← affStr, Y.1.over]
        exact congrArg (fun g => g.hom x) hcomp }
  obtain ⟨n, generators, hSurj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    hFiniteType
  let N := n + 1
  let coords : Fin (D.dim + N) → Γ(X, ⊤) :=
    Fin.append (fun i => baseAlg (MvPolynomial.X i))
      (Fin.snoc (fun i => generators (MvPolynomial.X i)) Y.1.phase)
  let evaluate : MvPolynomial (Fin (D.dim + N)) k →ₐ[k] Γ(X, ⊤) := MvPolynomial.aeval coords
  have hBase : evaluate.comp (MvPolynomial.rename (Fin.castAdd N : Fin D.dim → Fin (D.dim + N))) =
      baseAlg := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [evaluate, coords, AlgHom.comp_apply]
  have hGenerators : evaluate.comp
      (MvPolynomial.rename (fun i : Fin n => Fin.natAdd D.dim i.castSucc)) = generators := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [evaluate, coords, AlgHom.comp_apply]
  have hEvaluate : Function.Surjective evaluate := by
    intro x
    obtain ⟨p, hp⟩ := hSurj x
    refine ⟨MvPolynomial.rename (fun i : Fin n => Fin.natAdd D.dim i.castSucc) p, ?_⟩
    exact (DFunLike.congr_fun hGenerators p).trans hp
  let evaluateRing := CommRingCat.ofHom evaluate.toRingHom
  let F := Spec.map evaluateRing
  let f := X.isoSpec.hom ≫ F
  have hClosedF : IsClosedImmersion F := IsClosedImmersion.spec_of_surjective _ hEvaluate
  have hProjection : f ≫ affProj D.dim N = Y.1.map := by
    change (X.isoSpec.hom ≫ Spec.map evaluateRing) ≫ affProj D.dim N = Y.1.map
    rw [Category.assoc, affProj, ← Spec.map_comp]
    have hRing : CommRingCat.ofHom
          (MvPolynomial.rename (Fin.castAdd N : Fin D.dim → Fin (D.dim + N))).toRingHom ≫
            evaluateRing = base := by
      apply CommRingCat.hom_ext
      exact congrArg AlgHom.toRingHom hBase
    rw [hRing]
    change X.isoSpec.hom ≫ Spec.map (Spec.preimage (X.isoSpec.inv ≫ Y.1.map)) = Y.1.map
    rw [Spec.map_preimage, X.isoSpec.hom_inv_id_assoc]
  let φ : MvPolynomial (Fin (D.dim + N)) k :=
    if e = true then MvPolynomial.X (Fin.natAdd D.dim (Fin.last n)) else 0
  have hAppTop : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin (D.dim + N)) k))).inv ≫
      f.appTop = evaluateRing := by
    change _ ≫ (X.isoSpec.hom ≫ Spec.map evaluateRing).appTop = evaluateRing
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop, Iso.inv_hom_id,
      Category.comp_id]
  have hEvalPhase : evaluate φ = Y.1.phase := by
    cases e with
    | true =>
      simp only [φ, ite_true, evaluate, MvPolynomial.aeval_X, coords, Fin.append_right,
        Fin.snoc_last]
    | false =>
      have hZero : Y.1.phase = 0 := Y.2.resolve_left (by decide)
      simp [φ, hZero]
  refine ⟨N, f, φ, inferInstanceAs (IsClosedImmersion (X.isoSpec.hom ≫ F)), hProjection,
    ?_, ?_⟩
  · exact (congrArg (fun g => g φ) hAppTop).trans hEvalPhase
  · intro h
    simp [φ, h]

/-- The class of an affine variety is the class of its closed image with the polynomial phase. -/
private theorem cls_eq_consPres_of_isAffine {D : ConsSet k} (Y : Adm D e) [IsAffine Y.1.Y.X] :
    ∃ P : ConsPres D e, K0.cls Y = P.cls := by
  obtain ⟨N, f, φ, hClosed, hProjection, hPhase, hPhaseZero⟩ := affinePresentationData Y
  let P : ConsPres D e :=
    { N := N
      Z := Set.range f
      isConstructible := ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
        f.isClosedEmbedding.isClosed_range.isOpen_compl).of_compl
      liesOver := fun z ⟨x, hx⟩ => by
        rw [← hx, ← Scheme.Hom.comp_apply, hProjection]
        exact Y.1.mem x
      phase := φ
      phase_zero := hPhaseZero }
  refine ⟨P, ?_⟩
  let G (_ : Unit) := f
  have hPart (x : Aff k (D.dim + P.N)) : x ∈ P.Z ↔ ∃! i : Unit, x ∈ Set.range (G i) :=
    ⟨fun hx => ⟨(), hx, fun i _ => Subsingleton.elim i ()⟩, fun ⟨_, hx, _⟩ => hx⟩
  simpa using (P.cls_eq_sum (fun _ : Unit => Y) G
    (fun _ => hProjection) (fun _ => hPhase) (fun _ y => ⟨y, rfl⟩) hPart).symm

/-- **Affine presentation of a variety.** The class of every variety over `D` with a phase is the
class of a constructible presentation. -/
theorem K0.cls_eq_consPres {D : ConsSet k} (Y : Adm D e) : ∃ P : ConsPres D e, K0.cls Y = P.cls := by
  classical
  obtain ⟨n, S, hS, hAffine, hpart⟩ := exists_affine_partition Y
  let piece (i : Fin n) := Y.subset (S i) (hS i)
  have hsplit : K0.cls Y = ∑ i, K0.cls (piece i) := by
    apply K0.cls_immersed_partition Y piece (fun i => Y.1.subsetHom (S i) (hS i))
    intro x
    exact (existsUnique_congr fun i => by
      change x ∈ Set.range (Y.1.subsetHom (S i) (hS i)).hom ↔ x ∈ S i
      rw [Y.1.subsetHom_range (S i) (hS i)]).mpr (hpart x)
  have heach (i : Fin n) : ∃ P : ConsPres D e, K0.cls (piece i) = P.cls := by
    let : IsAffine (piece i).1.Y.X := hAffine i
    exact cls_eq_consPres_of_isAffine (piece i)
  choose P hP using heach
  obtain ⟨Q, hQ⟩ := ConsPres.exists_cls_eq_sum Finset.univ P
  refine ⟨Q, hsplit.trans ?_⟩
  simpa only [hP] using hQ

/-- Every element of `K0 D e` is `[P] - [Q]` for constructible presentations `P`, `Q`. -/
theorem K0.exists_cons_sub {D : ConsSet k} (x : K0 D e) :
    ∃ P Q : ConsPres D e, x = P.cls - Q.cls := by
  induction x using K0.induction_on with
  | zero =>
    exact ⟨ConsPres.empty, ConsPres.empty, (sub_self _).symm⟩
  | cls Y =>
    obtain ⟨P, hP⟩ := K0.cls_eq_consPres Y
    exact ⟨P, ConsPres.empty, by rw [ConsPres.cls_empty, sub_zero, hP]⟩
  | add x y hx hy =>
    obtain ⟨P, Q, rfl⟩ := hx
    obtain ⟨R, S, rfl⟩ := hy
    exact ⟨P.add R, Q.add S, by
      rw [ConsPres.cls_add, ConsPres.cls_add, sub_add_sub_comm]⟩
  | neg x hx =>
    obtain ⟨P, Q, rfl⟩ := hx
    exact ⟨Q, P, neg_sub _ _⟩

end SpecializingHK.PaperIII.Section4
