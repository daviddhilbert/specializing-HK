import SpecializingHK.PaperIII.Section4.Functorial
import SpecializingHK.PaperIII.Section4.RationalGraphs
import SpecializingHK.PaperIII.Section4.ComparisonAux1
import SpecializingHK.PaperIII.Section4.ComparisonAux2

/-!
# Paper III, Section 4: classes of definable sets (Lemma 4.1 (2), relative form)

Let `k ⊆ 𝕂` with `𝕂` algebraically closed of characteristic zero, and `D ⊆ 𝔸^m_k` constructible.
A `k`-definable set `A ⊆ 𝕂^{m+n}` lying over `D` (its first `m` coordinates are points of `D`), with
a `k`-definable phase `g : A → 𝕂`, has a class `[A → D, g] ∈ K0 D e` (`defClass`): the graph of `g`
is a `k`-definable subset of `𝕂^{m+n+1}`, hence the set of points of a unique constructible set
`G ⊆ 𝔸^{m+n+1}_k` (quantifier elimination), and `[A → D, g]` is the class of `G` with the phase
"last coordinate", pushed forward to `D`.

* `defClass_iso`: a `k`-definable bijection over `D` that preserves the phases does not change the
  class. This is Lemma 4.1 (2) (for `D` a point and phase `0`), proved by the rational graph pieces
  of `Section4.RationalGraphs` (both projections of each piece are immersions), with no appeal to
  birationality of bijective morphisms.
* `defClass_add`, `defClass_timesLine`, `defClass_points`: disjoint unions, the exponential
  relation, and the class of the points of a constructible set with a polynomial phase.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology FirstOrder FirstOrder.Language
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
attribute [local instance] reducedLocallyClosedScheme_isReduced
  reducedLocallyClosedInclusion_isImmersion

variable {k : Type} [Field k] [CharZero k] {e : Bool}

/-! ### Constructible sets with polynomial phases -/

/-- The phase on `𝔸^m_k` given by a polynomial, as a global function. -/
def polyPhase {m : ℕ} (φ : MvPolynomial (Fin m) k) : Γ(Aff k m, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) k))).inv.hom φ

/-- The class of a constructible set `D` with the phase given by a polynomial `φ` on its ambient
affine space: `∑_i [S_i, φ|S_i]` over the chosen partition of `D` into locally closed pieces
(for `e = false` the phase must be `0`). -/
def K0.phased (D : ConsSet k) (φ : MvPolynomial (Fin D.dim) k) (hφ : e = false → φ = 0) : K0 D e :=
  ∑ i, K0.cls (⟨{ D.pieceVar (D.partition.piece i) (D.partition.locallyClosed i)
      (D.partition_piece_subset i) with
      phase := ((reducedLocallyClosedInclusion _ (D.partition.locallyClosed i)).appTop).hom
        (polyPhase φ) },
    polyGlobal_pullback_admissible
      (reducedLocallyClosedInclusion _ (D.partition.locallyClosed i)) φ hφ⟩ : Adm D e)

omit [CharZero k] in
private theorem relVar_eq_of_fields {D : ConsSet k} {X Y : RelVar D}
    (hY : X.Y = Y.Y) (hmap : HEq X.map Y.map) (hphase : HEq X.phase Y.phase) : X = Y := by
  cases X
  cases Y
  cases hY
  cases hmap
  cases hphase
  rfl

theorem K0.phased_zero (D : ConsSet k) : K0.phased (e := e) D 0 (fun _ => rfl) = 1 := by
  change (∑ i, K0.cls _) = ∑ i, K0.cls (D.pieceAdm e i)
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Subtype.ext
  have hphase : ((reducedLocallyClosedInclusion _ (D.partition.locallyClosed i)).appTop).hom
      (polyPhase (k := k) (0 : MvPolynomial (Fin D.dim) k)) = 0 := by
    simp only [polyPhase, map_zero]
  exact relVar_eq_of_fields rfl HEq.rfl (heq_of_eq hphase)

omit [CharZero k] in
/-- **Immersed partitions of a constructible set (with explicit containment).** If immersions
`f_j : P_j → 𝔸^m_k` (over `k`) from varieties have images contained in `D` and partitioning `D`,
then the class of `D` with the polynomial phase `φ` is `∑_j [P_j, f_j^* φ]`. -/
theorem K0.phased_immersed_partition (D : ConsSet k) (φ : MvPolynomial (Fin D.dim) k)
    (hφ : e = false → φ = 0) {J : Type} [Fintype J] (P : J → Variety k)
    (f : ∀ j, (P j).X ⟶ Aff k D.dim) [∀ j, IsImmersion (f j)]
    (hf : ∀ j, f j ≫ affStr k D.dim = (P j).str)
    (hsub : ∀ j, Set.range (f j) ⊆ D.carrier)
    (hpart : ∀ x, x ∈ D.carrier ↔ ∃! j, x ∈ Set.range (f j)) :
    K0.phased (e := e) D φ hφ = ∑ j, K0.cls (⟨⟨P j, f j, hf j,
      fun y => hsub j ⟨y, rfl⟩,
      ((f j).appTop).hom (polyPhase φ)⟩,
      polyGlobal_pullback_admissible (f j) φ hφ⟩ : Adm D e) :=
  phased_sum_eq_immersed_partition D φ hφ P f hf hsub hpart

/-! ### Definable sets over a constructible set -/

variable (𝕂 : Type) [Field 𝕂] [IsAlgClosed 𝕂] [CharZero 𝕂] [Algebra k 𝕂]

/-- A **`k`-definable set over `D`** with a phase: `A ⊆ 𝕂^{m+n}` (`m = D.dim`), `k`-definable in the
language of rings, whose first `m` coordinates are `𝕂`-points of `D`, with a `k`-definable phase
`g : A → 𝕂` (`0` unless `e = true`). -/
structure DefOver (D : ConsSet k) (e : Bool) where
  /-- the number of fibre coordinates -/
  n : ℕ
  /-- the set -/
  carrier : Set (Fin (D.dim + n) → 𝕂)
  definable : KDef k carrier
  liesOver : ∀ v ∈ carrier, tuplePoint (k := k) (fun i : Fin D.dim => v (Fin.castAdd n i)) ∈ D.carrier
  /-- the phase -/
  phase : (Fin (D.dim + n) → 𝕂) → 𝕂
  phase_definable : KDef k {w : Fin (D.dim + n + 1) → 𝕂 | Fin.init w ∈ carrier ∧
    w (Fin.last _) = phase (Fin.init w)}
  phase_zero : e = false → ∀ v ∈ carrier, phase v = 0

variable {𝕂}

namespace DefOver

variable {D : ConsSet k}

/-- A `k`-definable bijection over `D` (it keeps the first `m` coordinates) preserving the phases. -/
structure Iso (A B : DefOver 𝕂 D e) where
  /-- the bijection -/
  toEquiv : A.carrier ≃ B.carrier
  graph_definable : KDef k {w : Fin ((D.dim + A.n) + (D.dim + B.n)) → 𝕂 |
    ∃ a : A.carrier, w = Fin.append a.1 (toEquiv a).1}
  base : ∀ (a : A.carrier) (i : Fin D.dim), (toEquiv a).1 (Fin.castAdd B.n i) = a.1 (Fin.castAdd A.n i)
  phase : ∀ a : A.carrier, B.phase (toEquiv a) = A.phase a

/-- The graph of the phase as a constructible subset of `𝔸^{m+n+1}_k`: the one whose `𝕂`-points are
the graph (it exists by quantifier elimination, `kdef_constructible`, and is unique,
`constructible_eq_of_tuplePoints`). -/
def graphCarrier (A : DefOver 𝕂 D e) : Set (Aff k (D.dim + A.n + 1)) :=
  Classical.choose (kdef_constructible (k := k) _ A.phase_definable)

theorem graphCarrier_spec (A : DefOver 𝕂 D e) :
    IsConstructible (graphCarrier A) ∧ ∀ w : Fin (D.dim + A.n + 1) → 𝕂,
      tuplePoint (k := k) w ∈ graphCarrier A ↔
        (Fin.init w ∈ A.carrier ∧ w (Fin.last _) = A.phase (Fin.init w)) := by
  obtain ⟨h1, h2⟩ := Classical.choose_spec (kdef_constructible (k := k) _ A.phase_definable)
  exact ⟨h1, fun w => (h2 w).symm⟩

/-- The graph of the phase, as a constructible set over `k`. -/
def graphSet (A : DefOver 𝕂 D e) : ConsSet k :=
  ⟨D.dim + A.n + 1, graphCarrier A, (graphCarrier_spec A).1⟩

/-- The projection of the graph to `D` (forgetting the fibre coordinates and the phase). -/
def graphProj (A : DefOver 𝕂 D e) : ConsSet.Hom (graphSet A) D :=
  ⟨Spec.map (CommRingCat.ofHom (MvPolynomial.rename
    (fun i : Fin D.dim => (Fin.castAdd 1 (Fin.castAdd A.n i) : Fin (D.dim + A.n + 1)))).toRingHom),
    renameMap_over (k := k)
      (fun i : Fin D.dim => (Fin.castAdd 1 (Fin.castAdd A.n i) : Fin (D.dim + A.n + 1))),
    by
      let σ : Fin D.dim → Fin (D.dim + A.n + 1) :=
        fun i => Fin.castAdd 1 (Fin.castAdd A.n i)
      have hpre : IsConstructible (renameMap (k := k) σ ⁻¹' D.carrier) :=
        isConstructible_preimage_specMap (MvPolynomial.rename σ).toRingHom D.isConstructible
      exact constructible_subset_of_tuplePoints (k := k) (𝕂 := 𝕂)
        (graphCarrier_spec A).1 hpre fun w hw => by
          change renameMap (k := k) σ (tuplePoint (k := k) w) ∈ D.carrier
          rw [renameMap_tuplePoint]
          have hinit : Fin.init w ∈ A.carrier := ((graphCarrier_spec A).2 w).mp hw |>.1
          have hfun : (w ∘ σ) = fun i : Fin D.dim => Fin.init w (Fin.castAdd A.n i) := by
            funext i
            exact congrArg w (Fin.ext rfl)
          rw [hfun]
          exact A.liesOver (Fin.init w) hinit⟩

/-- The phase on the ambient space of the graph: the last coordinate (`0` if `e = false`). -/
def graphPhase (A : DefOver 𝕂 D e) : MvPolynomial (Fin (D.dim + A.n + 1)) k :=
  if e = true then MvPolynomial.X (Fin.last _) else 0

theorem graphPhase_zero (A : DefOver 𝕂 D e) : e = false → graphPhase A = 0 := by
  intro he
  simp [graphPhase, he]

/-- Disjoint union over `D` (one tag coordinate after the coordinates of `D`, zero padding). -/
def add (A B : DefOver 𝕂 D e) : DefOver 𝕂 D e where
  n := max A.n B.n + 1
  carrier := {v : Fin (D.dim + (max A.n B.n + 1)) → 𝕂 |
    (v (Fin.last (D.dim + max A.n B.n)) = 0 ∧
      (fun i : Fin (D.dim + A.n) => v ⟨i.1, by omega⟩) ∈ A.carrier ∧
      ∀ j : Fin (D.dim + (max A.n B.n + 1)),
        D.dim + A.n ≤ j.1 → j.1 < D.dim + max A.n B.n → v j = 0) ∨
    (v (Fin.last (D.dim + max A.n B.n)) = 1 ∧
      (fun i : Fin (D.dim + B.n) => v ⟨i.1, by omega⟩) ∈ B.carrier ∧
      ∀ j : Fin (D.dim + (max A.n B.n + 1)),
        D.dim + B.n ≤ j.1 → j.1 < D.dim + max A.n B.n → v j = 0)}
  definable := by
    let pA : Fin (D.dim + A.n) → Fin (D.dim + (max A.n B.n + 1)) := fun i => ⟨i.1, by omega⟩
    let pB : Fin (D.dim + B.n) → Fin (D.dim + (max A.n B.n + 1)) := fun i => ⟨i.1, by omega⟩
    have hA : KDef k {v : Fin (D.dim + (max A.n B.n + 1)) → 𝕂 |
        v (Fin.last (D.dim + max A.n B.n)) = 0 ∧
        (v ∘ pA) ∈ A.carrier ∧
        ∀ j : {j : Fin (D.dim + (max A.n B.n + 1)) // D.dim + A.n ≤ j.1 ∧ j.1 < D.dim + max A.n B.n},
          v j.1 = 0} := by
      have h1 : KDef k {v : Fin (D.dim + (max A.n B.n + 1)) → 𝕂 |
          v (Fin.last (D.dim + max A.n B.n)) = 0} := KDef.coord_eq_zero _
      have h2 : KDef k ((fun v => v ∘ pA) ⁻¹' A.carrier) := A.definable.preimage_comp pA
      have h3 : KDef k (⋂ j : {j : Fin (D.dim + (max A.n B.n + 1)) //
          D.dim + A.n ≤ j.1 ∧ j.1 < D.dim + max A.n B.n},
          {v : Fin (D.dim + (max A.n B.n + 1)) → 𝕂 | v j.1 = 0}) :=
        KDef.iInter_of_finite (fun j => KDef.coord_eq_zero j.1)
      convert h1.inter (h2.inter h3) using 1
      ext v
      simp
    have hB : KDef k {v : Fin (D.dim + (max A.n B.n + 1)) → 𝕂 |
        v (Fin.last (D.dim + max A.n B.n)) = 1 ∧
        (v ∘ pB) ∈ B.carrier ∧
        ∀ j : {j : Fin (D.dim + (max A.n B.n + 1)) // D.dim + B.n ≤ j.1 ∧ j.1 < D.dim + max A.n B.n},
          v j.1 = 0} := by
      have h1 : KDef k {v : Fin (D.dim + (max A.n B.n + 1)) → 𝕂 |
          v (Fin.last (D.dim + max A.n B.n)) = 1} := KDef.coord_eq_one _
      have h2 : KDef k ((fun v => v ∘ pB) ⁻¹' B.carrier) := B.definable.preimage_comp pB
      have h3 : KDef k (⋂ j : {j : Fin (D.dim + (max A.n B.n + 1)) //
          D.dim + B.n ≤ j.1 ∧ j.1 < D.dim + max A.n B.n},
          {v : Fin (D.dim + (max A.n B.n + 1)) → 𝕂 | v j.1 = 0}) :=
        KDef.iInter_of_finite (fun j => KDef.coord_eq_zero j.1)
      convert h1.inter (h2.inter h3) using 1
      ext v
      simp
    convert hA.union hB using 1
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Subtype.forall, and_imp, pA, pB, Function.comp_def]
  liesOver := by
    rintro v (⟨_, hA, _⟩ | ⟨_, hB, _⟩)
    · exact A.liesOver (fun i : Fin (D.dim + A.n) => v ⟨i.1, by omega⟩) hA
    · exact B.liesOver (fun i : Fin (D.dim + B.n) => v ⟨i.1, by omega⟩) hB
  phase := fun v => by
    classical
    exact if v (Fin.last (D.dim + max A.n B.n)) = 0 then
      A.phase (fun i : Fin (D.dim + A.n) => v ⟨i.1, by omega⟩)
    else
      B.phase (fun i : Fin (D.dim + B.n) => v ⟨i.1, by omega⟩)
  phase_definable := by
    classical
    let idxA := padIdx D.dim A.n (max A.n B.n) (le_max_left _ _)
    let idxB := padIdx D.dim B.n (max A.n B.n) (le_max_right _ _)
    have hA : KDef k {w : Fin (D.dim + (max A.n B.n + 1) + 1) → 𝕂 |
        w (Fin.castSucc (Fin.last (D.dim + max A.n B.n))) = 0 ∧
        (w ∘ idxA) ∈ {u : Fin (D.dim + A.n + 1) → 𝕂 | Fin.init u ∈ A.carrier ∧
          u (Fin.last _) = A.phase (Fin.init u)} ∧
        ∀ j : {j : Fin (D.dim + (max A.n B.n + 1)) // D.dim + A.n ≤ j.1 ∧ j.1 < D.dim + max A.n B.n},
          w (Fin.castSucc j.1) = 0} := by
      have h1 : KDef k {w : Fin (D.dim + (max A.n B.n + 1) + 1) → 𝕂 |
          w (Fin.castSucc (Fin.last (D.dim + max A.n B.n))) = 0} := KDef.coord_eq_zero _
      have h2 := A.phase_definable.preimage_comp idxA
      have h3 : KDef k (⋂ j : {j : Fin (D.dim + (max A.n B.n + 1)) //
          D.dim + A.n ≤ j.1 ∧ j.1 < D.dim + max A.n B.n},
          {w : Fin (D.dim + (max A.n B.n + 1) + 1) → 𝕂 | w (Fin.castSucc j.1) = 0}) :=
        KDef.iInter_of_finite (fun j => KDef.coord_eq_zero (Fin.castSucc j.1))
      convert h1.inter (h2.inter h3) using 1
      ext w
      simp
    have hB : KDef k {w : Fin (D.dim + (max A.n B.n + 1) + 1) → 𝕂 |
        w (Fin.castSucc (Fin.last (D.dim + max A.n B.n))) = 1 ∧
        (w ∘ idxB) ∈ {u : Fin (D.dim + B.n + 1) → 𝕂 | Fin.init u ∈ B.carrier ∧
          u (Fin.last _) = B.phase (Fin.init u)} ∧
        ∀ j : {j : Fin (D.dim + (max A.n B.n + 1)) // D.dim + B.n ≤ j.1 ∧ j.1 < D.dim + max A.n B.n},
          w (Fin.castSucc j.1) = 0} := by
      have h1 : KDef k {w : Fin (D.dim + (max A.n B.n + 1) + 1) → 𝕂 |
          w (Fin.castSucc (Fin.last (D.dim + max A.n B.n))) = 1} := KDef.coord_eq_one _
      have h2 := B.phase_definable.preimage_comp idxB
      have h3 : KDef k (⋂ j : {j : Fin (D.dim + (max A.n B.n + 1)) //
          D.dim + B.n ≤ j.1 ∧ j.1 < D.dim + max A.n B.n},
          {w : Fin (D.dim + (max A.n B.n + 1) + 1) → 𝕂 | w (Fin.castSucc j.1) = 0}) :=
        KDef.iInter_of_finite (fun j => KDef.coord_eq_zero (Fin.castSucc j.1))
      convert h1.inter (h2.inter h3) using 1
      ext w
      simp
    convert hA.union hB using 1
    ext w
    have hinitA : Fin.init (w ∘ idxA) = fun i : Fin (D.dim + A.n) => Fin.init w ⟨i.1, by omega⟩ := by
      funext i
      have hi : (Fin.castSucc i).1 < D.dim + A.n := i.2
      simp only [Fin.init, Function.comp_apply, idxA, padIdx, hi, ↓reduceDIte]
      rfl
    have hlastA : (w ∘ idxA) (Fin.last (D.dim + A.n)) = w (Fin.last (D.dim + (max A.n B.n + 1))) := by
      have hnot : ¬ (Fin.last (D.dim + A.n)).1 < D.dim + A.n := by simp
      simp only [Function.comp_apply, idxA, padIdx, hnot, ↓reduceDIte]
    have hinitB : Fin.init (w ∘ idxB) = fun i : Fin (D.dim + B.n) => Fin.init w ⟨i.1, by omega⟩ := by
      funext i
      have hi : (Fin.castSucc i).1 < D.dim + B.n := i.2
      simp only [Fin.init, Function.comp_apply, idxB, padIdx, hi, ↓reduceDIte]
      rfl
    have hlastB : (w ∘ idxB) (Fin.last (D.dim + B.n)) = w (Fin.last (D.dim + (max A.n B.n + 1))) := by
      have hnot : ¬ (Fin.last (D.dim + B.n)).1 < D.dim + B.n := by simp
      simp only [Function.comp_apply, idxB, padIdx, hnot, ↓reduceDIte]
    simp only [Set.mem_union, Set.mem_ofPred_eq, Subtype.forall, hinitA, hlastA, hinitB, hlastB]
    constructor
    · rintro ⟨(⟨h0, hA, hpad⟩ | ⟨h1, hB, hpad⟩), hph⟩
      · left
        have h0' : w (Fin.castSucc (Fin.last (D.dim + max A.n B.n))) = 0 := h0
        refine ⟨h0', ⟨hA, ?_⟩, fun j ⟨hj1, hj2⟩ => hpad j hj1 hj2⟩
        simpa [Fin.init, h0'] using hph
      · right
        have h1' : w (Fin.castSucc (Fin.last (D.dim + max A.n B.n))) = 1 := h1
        have hne : w (Fin.castSucc (Fin.last (D.dim + max A.n B.n))) ≠ 0 := by rw [h1']; exact one_ne_zero
        refine ⟨h1', ⟨hB, ?_⟩, fun j ⟨hj1, hj2⟩ => hpad j hj1 hj2⟩
        simpa [Fin.init, hne] using hph
    · rintro (⟨h0, hA, hpad⟩ | ⟨h1, hB, hpad⟩)
      · exact ⟨Or.inl ⟨h0, hA.1, fun j hj1 hj2 => hpad j ⟨hj1, hj2⟩⟩, by simp [Fin.init, h0, hA.2]⟩
      · have hne : w (Fin.castSucc (Fin.last (D.dim + max A.n B.n))) ≠ 0 := by rw [h1]; exact one_ne_zero
        exact ⟨Or.inr ⟨h1, hB.1, fun j hj1 hj2 => hpad j ⟨hj1, hj2⟩⟩, by simp [Fin.init, hne, hB.2]⟩
  phase_zero := by
    classical
    intro he v hv
    rcases hv with ⟨h0, hA, _⟩ | ⟨h1, hB, _⟩
    · simp [h0, A.phase_zero he _ hA]
    · have hne : v (Fin.last (D.dim + max A.n B.n)) ≠ 0 := by rw [h1]; exact one_ne_zero
      simp [hne, B.phase_zero he _ hB]

/-- `A × 𝕂` over `D` with the phase `g ∘ pr₁ + pr₂`. -/
def timesLine (A : DefOver 𝕂 D true) : DefOver 𝕂 D true where
  n := A.n + 1
  carrier := {v : Fin (D.dim + (A.n + 1)) → 𝕂 | Fin.init v ∈ A.carrier}
  definable := A.definable.preimage_comp Fin.castSucc
  liesOver := fun v hv => A.liesOver (Fin.init v) hv
  phase := fun v => A.phase (Fin.init v) + v (Fin.last (D.dim + A.n))
  phase_definable := by
    let ι : Fin (D.dim + A.n + 1) → Fin (D.dim + (A.n + 1) + 1) ⊕ Fin 1 :=
      Fin.lastCases (Sum.inr 0) (fun i => Sum.inl (Fin.castSucc (Fin.castSucc i)))
    have h1 := A.phase_definable.preimage_comp ι
    have h2 : KDef k {z : Fin (D.dim + (A.n + 1) + 1) ⊕ Fin 1 → 𝕂 |
        z (Sum.inl (Fin.last (D.dim + (A.n + 1)))) =
          z (Sum.inr 0) + z (Sum.inl (Fin.castSucc (Fin.last (D.dim + A.n))))} := by
      have h := polynomial_zeroSet_kdef (k := k) (𝕂 := 𝕂)
        (MvPolynomial.X (Sum.inl (Fin.last (D.dim + (A.n + 1))) :
            Fin (D.dim + (A.n + 1) + 1) ⊕ Fin 1) -
          (MvPolynomial.X (Sum.inr (0 : Fin 1)) +
            MvPolynomial.X (Sum.inl (Fin.castSucc (Fin.last (D.dim + A.n))))))
      convert h using 1
      ext z
      simp [sub_eq_zero]
    have hex := (h1.inter h2).exists_of_finite
    convert hex using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hA, hph⟩
      refine ⟨fun _ => A.phase (Fin.init (Fin.init w)), ⟨?_, ?_⟩, ?_⟩
      · have hinit : Fin.init (Sum.elim w (fun _ => A.phase (Fin.init (Fin.init w))) ∘ ι) =
            Fin.init (Fin.init w) := by
          funext i
          simp [Fin.init, ι]
        rw [hinit]
        exact hA
      · have hinit : Fin.init (Sum.elim w (fun _ => A.phase (Fin.init (Fin.init w))) ∘ ι) =
            Fin.init (Fin.init w) := by
          funext i
          simp [Fin.init, ι]
        rw [hinit]
        simp [ι]
      · simpa [Fin.init] using hph
    · rintro ⟨u, ⟨hA, hu⟩, hsum⟩
      have hinit : Fin.init (Sum.elim w u ∘ ι) = Fin.init (Fin.init w) := by
        funext i
        simp [Fin.init, ι]
      rw [hinit] at hA hu
      have hu0 : u 0 = A.phase (Fin.init (Fin.init w)) := by simpa [ι] using hu
      exact ⟨hA, by simpa [Fin.init, hu0] using hsum⟩
  phase_zero := fun h => absurd h (by decide)

/-- The points of a constructible set `Z ⊆ 𝔸^{m+n}_k` lying over `D`, with a polynomial phase. -/
def ofCons (n : ℕ) (Z : Set (Aff k (D.dim + n))) (hZ : IsConstructible Z)
    (hZD : ∀ z ∈ Z, (Spec.map (CommRingCat.ofHom (MvPolynomial.rename
      (Fin.castAdd n : Fin D.dim → Fin (D.dim + n))).toRingHom)) z ∈ D.carrier)
    (φ : MvPolynomial (Fin (D.dim + n)) k) (hφ : e = false → φ = 0) : DefOver 𝕂 D e where
  n := n
  carrier := {v : Fin (D.dim + n) → 𝕂 | tuplePoint (k := k) v ∈ Z}
  definable := constructible_kdef Z hZ
  liesOver := fun v hv => by
    have h : renameMap (k := k) (Fin.castAdd n : Fin D.dim → Fin (D.dim + n)) (tuplePoint (k := k) v) ∈
        D.carrier := hZD (tuplePoint (k := k) v) hv
    rw [renameMap_tuplePoint] at h
    exact h
  phase := fun v => MvPolynomial.aeval v φ
  phase_definable := by
    have h1 : KDef k ((fun w : Fin (D.dim + n + 1) → 𝕂 => w ∘ Fin.castSucc) ⁻¹'
        {v : Fin (D.dim + n) → 𝕂 | tuplePoint (k := k) v ∈ Z}) :=
      (constructible_kdef Z hZ).preimage_comp Fin.castSucc
    have h2 : KDef k {w : Fin (D.dim + n + 1) → 𝕂 |
        w (Fin.last (D.dim + n)) = MvPolynomial.aeval w (MvPolynomial.rename Fin.castSucc φ)} :=
      KDef.coord_eq_poly (Fin.last (D.dim + n)) (MvPolynomial.rename Fin.castSucc φ)
    convert h1.inter h2 using 1
    ext w
    have hinit : w ∘ Fin.castSucc = Fin.init w := rfl
    simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_rename, hinit]
  phase_zero := fun he v _ => by simp [hφ he]

end DefOver

/-- The **class** `[A → D, g] ∈ K0 D e` of a `k`-definable set over `D` with a phase. -/
def defClass {D : ConsSet k} (A : DefOver 𝕂 D e) : K0 D e :=
  K0.push A.graphProj (K0.phased A.graphSet A.graphPhase A.graphPhase_zero)

/-- **Lemma 4.1 (2), relative form with phases.** A `k`-definable bijection over `D` that preserves
the phases does not change the class. -/
theorem defClass_iso {D : ConsSet k} {A B : DefOver 𝕂 D e} (h : DefOver.Iso A B) :
    defClass A = defClass B := by
  let m₁ := D.dim + A.n + 1
  let m₂ := D.dim + B.n + 1
  let G : Set (Fin m₁ ⊕ Fin m₂ → 𝕂) :=
    {w | ∃ a : A.carrier,
      (fun i => w (.inl i)) = Fin.snoc a.1 (A.phase a.1) ∧
      (fun j => w (.inr j)) = Fin.snoc (h.toEquiv a).1 (B.phase (h.toEquiv a).1)}
  have hG : KDef k G := by
    let idxH : Fin ((D.dim + A.n) + (D.dim + B.n)) → Fin m₁ ⊕ Fin m₂ :=
      Fin.addCases (fun i => Sum.inl (Fin.castSucc i)) (fun j => Sum.inr (Fin.castSucc j))
    have h1 := A.phase_definable.preimage_comp (Sum.inl : Fin m₁ → Fin m₁ ⊕ Fin m₂)
    have h2 := B.phase_definable.preimage_comp (Sum.inr : Fin m₂ → Fin m₁ ⊕ Fin m₂)
    have h3 := h.graph_definable.preimage_comp idxH
    convert (h1.inter h2).inter h3 using 1
    ext w
    simp only [G, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, hL, hR⟩
      have hiL : Fin.init (w ∘ Sum.inl) = a.1 := by
        change Fin.init (fun i => w (.inl i)) = a.1
        rw [hL, Fin.init_snoc]
      have hlL : (w ∘ Sum.inl) (Fin.last _) = A.phase a.1 := by
        change (fun i => w (.inl i)) (Fin.last _) = A.phase a.1
        rw [hL, Fin.snoc_last]
      have hiR : Fin.init (w ∘ Sum.inr) = (h.toEquiv a).1 := by
        change Fin.init (fun j => w (.inr j)) = (h.toEquiv a).1
        rw [hR, Fin.init_snoc]
      have hlR : (w ∘ Sum.inr) (Fin.last _) = B.phase (h.toEquiv a).1 := by
        change (fun j => w (.inr j)) (Fin.last _) = B.phase (h.toEquiv a).1
        rw [hR, Fin.snoc_last]
      refine ⟨⟨⟨hiL.symm ▸ a.2, by rw [hiL, hlL]⟩, ⟨hiR.symm ▸ (h.toEquiv a).2, by rw [hiR, hlR]⟩⟩,
        ⟨a, ?_⟩⟩
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · have hi := congrFun hiL i
        simpa [idxH, Fin.append, Fin.init] using hi
      · have hj := congrFun hiR j
        simpa [idxH, Fin.append, Fin.init] using hj
    · rintro ⟨⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩, ⟨a, ha⟩⟩
      have haL : Fin.init (w ∘ Sum.inl) = a.1 := by
        funext i
        have hi := congrFun ha (Fin.castAdd (D.dim + B.n) i)
        simpa [idxH, Fin.append, Fin.init] using hi
      have haR : Fin.init (w ∘ Sum.inr) = (h.toEquiv a).1 := by
        funext j
        have hj := congrFun ha (Fin.natAdd (D.dim + A.n) j)
        simpa [idxH, Fin.append, Fin.init] using hj
      refine ⟨a, ?_, ?_⟩
      · change (w ∘ Sum.inl) = Fin.snoc a.1 (A.phase a.1)
        have hs := Fin.snoc_init_self (w ∘ Sum.inl)
        rw [haL] at hA2
        rw [← hs, haL, hA2]
      · change (w ∘ Sum.inr) = Fin.snoc (h.toEquiv a).1 (B.phase (h.toEquiv a).1)
        have hs := Fin.snoc_init_self (w ∘ Sum.inr)
        rw [haR] at hB2
        rw [← hs, haR, hB2]
  have hu : ∀ (x : Fin m₁ → 𝕂) (y z : Fin m₂ → 𝕂),
      Sum.elim x y ∈ G → Sum.elim x z ∈ G → y = z := by
    rintro x y z ⟨a, haL, haR⟩ ⟨a', ha'L, ha'R⟩
    have haeq : a = a' := Subtype.ext <| by
      have h1 : Fin.init x = a.1 := by
        have hx : x = Fin.snoc a.1 (A.phase a.1) := haL
        rw [hx, Fin.init_snoc]
      have h2 : Fin.init x = a'.1 := by
        have hx : x = Fin.snoc a'.1 (A.phase a'.1) := ha'L
        rw [hx, Fin.init_snoc]
      exact h1.symm.trans h2
    subst haeq
    exact haR.trans ha'R.symm
  have hv : ∀ (y : Fin m₂ → 𝕂) (x z : Fin m₁ → 𝕂),
      Sum.elim x y ∈ G → Sum.elim z y ∈ G → x = z := by
    rintro y x z ⟨a, haL, haR⟩ ⟨a', ha'L, ha'R⟩
    have haeq : a = a' := h.toEquiv.injective <| Subtype.ext <| by
      have h1 : Fin.init y = (h.toEquiv a).1 := by
        have hy : y = Fin.snoc (h.toEquiv a).1 (B.phase (h.toEquiv a).1) := haR
        rw [hy, Fin.init_snoc]
      have h2 : Fin.init y = (h.toEquiv a').1 := by
        have hy : y = Fin.snoc (h.toEquiv a').1 (B.phase (h.toEquiv a').1) := ha'R
        rw [hy, Fin.init_snoc]
      exact h1.symm.trans h2
    subst haeq
    exact haL.trans ha'L.symm
  obtain ⟨Z, hZ, heZ, J, hJ, Pdata, r, s, hsub, hpartition⟩ :=
    bijection_basic_rational_graph_partition (k := k) G hG hu hv
  let V : J → Variety k := fun j => basicConstructibleVariety (k := k) (Pdata j)
  let fL : ∀ j, (V j).X ⟶ Aff k m₁ :=
    fun j => Spec.map (CommRingCat.ofHom (basicGraphLeft (Pdata j)).toRingHom)
  let fR : ∀ j, (V j).X ⟶ Aff k m₂ :=
    fun j => Spec.map (CommRingCat.ofHom (basicGraphRight (Pdata j)).toRingHom)
  have hfL_imm (j : J) : IsImmersion (fL j) :=
    basicGraphLeft_isImmersion (𝕂 := 𝕂) (Pdata j) (r j).1 (r j).2 (fun x hx => (hsub j hx).2.1)
  have hfR_imm (j : J) : IsImmersion (fR j) :=
    basicGraphRight_isImmersion (𝕂 := 𝕂) (Pdata j) (s j).1 (s j).2 (fun x hx => (hsub j hx).2.2)
  have hL_pt (j : J) (x : Fin m₁ → 𝕂) :
      tuplePoint (k := k) x ∈ Set.range (fL j) ↔
        ∃ y : Fin m₂ → 𝕂, tuplePoint (k := k) (Sum.elim x y) ∈ (Pdata j).toSet :=
    basicGraphLeft_range_tuplePoint (𝕂 := 𝕂) (Pdata j) (r j).1 (r j).2
      (fun p hp => (hsub j hp).2.1) x
  have hR_pt (j : J) (y : Fin m₂ → 𝕂) :
      tuplePoint (k := k) y ∈ Set.range (fR j) ↔
        ∃ x : Fin m₁ → 𝕂, tuplePoint (k := k) (Sum.elim x y) ∈ (Pdata j).toSet :=
    basicGraphRight_range_tuplePoint (𝕂 := 𝕂) (Pdata j) (s j).1 (s j).2
      (fun p hp => (hsub j hp).2.2) y
  have hL_part : (∀ j, Set.range (fL j) ⊆ A.graphSet.carrier) ∧
      ∀ x, x ∈ A.graphSet.carrier ↔ ∃! j, x ∈ Set.range (fL j) := by
    apply constructible_partition_of_tuplePoints (k := k) (𝕂 := 𝕂)
      A.graphSet.isConstructible (fun j => isConstructible_range_immersion (fL j))
    · intro j x hx
      obtain ⟨y, hy⟩ := (hL_pt j x).mp hx
      obtain ⟨a, haL, _⟩ := (heZ _).mpr (hsub j hy).1
      have hx' : x = Fin.snoc a.1 (A.phase a.1) := haL
      change tuplePoint (k := k) x ∈ A.graphCarrier
      rw [(DefOver.graphCarrier_spec A).2, hx']
      exact ⟨by rw [Fin.init_snoc]; exact a.2, by rw [Fin.snoc_last, Fin.init_snoc]⟩
    · intro x
      constructor
      · intro hx
        obtain ⟨hA, hph⟩ := ((DefOver.graphCarrier_spec A).2 x).mp hx
        let a : A.carrier := ⟨Fin.init x, hA⟩
        let y : Fin m₂ → 𝕂 := Fin.snoc (h.toEquiv a).1 (B.phase (h.toEquiv a).1)
        have hxyG : Sum.elim x y ∈ G := ⟨a, by
          change x = Fin.snoc a.1 (A.phase a.1)
          rw [← Fin.snoc_init_self x, hph], rfl⟩
        obtain ⟨j, hj, huniq⟩ := (hpartition _).mp ((heZ _).mp hxyG)
        refine ⟨j, (hL_pt j x).mpr ⟨y, hj⟩, fun i hi => ?_⟩
        obtain ⟨y', hy'⟩ := (hL_pt i x).mp hi
        have hy'G : Sum.elim x y' ∈ G := (heZ _).mpr (hsub i hy').1
        have hy_eq : y' = y := hu x y' y hy'G hxyG
        exact huniq i (hy_eq ▸ hy')
      · rintro ⟨j, hj, _⟩
        obtain ⟨y, hy⟩ := (hL_pt j x).mp hj
        obtain ⟨a, haL, _⟩ := (heZ _).mpr (hsub j hy).1
        have hx' : x = Fin.snoc a.1 (A.phase a.1) := haL
        change tuplePoint (k := k) x ∈ A.graphCarrier
        rw [(DefOver.graphCarrier_spec A).2, hx']
        exact ⟨by rw [Fin.init_snoc]; exact a.2, by rw [Fin.snoc_last, Fin.init_snoc]⟩
  have hR_part : (∀ j, Set.range (fR j) ⊆ B.graphSet.carrier) ∧
      ∀ y, y ∈ B.graphSet.carrier ↔ ∃! j, y ∈ Set.range (fR j) := by
    apply constructible_partition_of_tuplePoints (k := k) (𝕂 := 𝕂)
      B.graphSet.isConstructible (fun j => isConstructible_range_immersion (fR j))
    · intro j y hy
      obtain ⟨x, hx⟩ := (hR_pt j y).mp hy
      obtain ⟨a, _, haR⟩ := (heZ _).mpr (hsub j hx).1
      have hy' : y = Fin.snoc (h.toEquiv a).1 (B.phase (h.toEquiv a).1) := haR
      change tuplePoint (k := k) y ∈ B.graphCarrier
      rw [(DefOver.graphCarrier_spec B).2, hy']
      exact ⟨by rw [Fin.init_snoc]; exact (h.toEquiv a).2, by rw [Fin.snoc_last, Fin.init_snoc]⟩
    · intro y
      constructor
      · intro hy
        obtain ⟨hB, hph⟩ := ((DefOver.graphCarrier_spec B).2 y).mp hy
        let b : B.carrier := ⟨Fin.init y, hB⟩
        let a : A.carrier := h.toEquiv.symm b
        let x : Fin m₁ → 𝕂 := Fin.snoc a.1 (A.phase a.1)
        have hxyG : Sum.elim x y ∈ G := ⟨a, rfl, by
          change y = Fin.snoc (h.toEquiv a).1 (B.phase (h.toEquiv a).1)
          have hab : h.toEquiv a = b := h.toEquiv.apply_symm_apply b
          rw [hab, ← Fin.snoc_init_self y, hph]⟩
        obtain ⟨j, hj, huniq⟩ := (hpartition _).mp ((heZ _).mp hxyG)
        refine ⟨j, (hR_pt j y).mpr ⟨x, hj⟩, fun i hi => ?_⟩
        obtain ⟨x', hx'⟩ := (hR_pt i y).mp hi
        have hx'G : Sum.elim x' y ∈ G := (heZ _).mpr (hsub i hx').1
        have hx_eq : x' = x := hv y x' x hx'G hxyG
        exact huniq i (hx_eq ▸ hx')
      · rintro ⟨j, hj, _⟩
        obtain ⟨x, hx⟩ := (hR_pt j y).mp hj
        obtain ⟨a, _, haR⟩ := (heZ _).mpr (hsub j hx).1
        have hy' : y = Fin.snoc (h.toEquiv a).1 (B.phase (h.toEquiv a).1) := haR
        change tuplePoint (k := k) y ∈ B.graphCarrier
        rw [(DefOver.graphCarrier_spec B).2, hy']
        exact ⟨by rw [Fin.init_snoc]; exact (h.toEquiv a).2, by rw [Fin.snoc_last, Fin.init_snoc]⟩
  unfold defClass
  rw [K0.phased_immersed_partition A.graphSet A.graphPhase A.graphPhase_zero V fL
      (fun j => basicGraphLeft_over (Pdata j)) hL_part.1 hL_part.2,
    K0.phased_immersed_partition B.graphSet B.graphPhase B.graphPhase_zero V fR
      (fun j => basicGraphRight_over (Pdata j)) hR_part.1 hR_part.2,
    map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [K0.push_cls, K0.push_cls]
  congr 1
  apply Subtype.ext
  have hmap : fL j ≫ A.graphProj.hom = fR j ≫ B.graphProj.hom := by
    change Spec.map (CommRingCat.ofHom (basicGraphLeft (Pdata j)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename
          (fun i : Fin D.dim => (Fin.castAdd 1 (Fin.castAdd A.n i) : Fin m₁))).toRingHom) =
      Spec.map (CommRingCat.ofHom (basicGraphRight (Pdata j)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename
          (fun i : Fin D.dim => (Fin.castAdd 1 (Fin.castAdd B.n i) : Fin m₂))).toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply basicConstructible_specMap_eq_of_points (𝕂 := 𝕂) (Pdata j)
      ((basicGraphLeft (Pdata j)).comp (MvPolynomial.rename
        (fun i : Fin D.dim => (Fin.castAdd 1 (Fin.castAdd A.n i) : Fin m₁))))
      ((basicGraphRight (Pdata j)).comp (MvPolynomial.rename
        (fun i : Fin D.dim => (Fin.castAdd 1 (Fin.castAdd B.n i) : Fin m₂))))
    intro φ v hv hmem i
    obtain ⟨a, haL, haR⟩ := (heZ v).mpr (hsub j hmem).1
    have h1 : φ ((basicGraphLeft (Pdata j))
        (MvPolynomial.X (Fin.castAdd 1 (Fin.castAdd A.n i) : Fin m₁))) =
        a.1 (Fin.castAdd A.n i) := by
      have hv1 := hv (Sum.inl (Fin.castAdd 1 (Fin.castAdd A.n i)))
      have ha1 := congrFun haL (Fin.castAdd 1 (Fin.castAdd A.n i))
      have hidx : (Fin.castAdd 1 (Fin.castAdd A.n i) : Fin m₁) = Fin.castSucc (Fin.castAdd A.n i) := by
        ext; simp
      rw [hidx] at ha1
      simpa [basicGraphLeft, hidx] using hv1.trans (ha1.trans (Fin.snoc_castSucc _ _ _))
    have h2 : φ ((basicGraphRight (Pdata j))
        (MvPolynomial.X (Fin.castAdd 1 (Fin.castAdd B.n i) : Fin m₂))) =
        (h.toEquiv a).1 (Fin.castAdd B.n i) := by
      have hv2 := hv (Sum.inr (Fin.castAdd 1 (Fin.castAdd B.n i)))
      have ha2 := congrFun haR (Fin.castAdd 1 (Fin.castAdd B.n i))
      have hidx : (Fin.castAdd 1 (Fin.castAdd B.n i) : Fin m₂) = Fin.castSucc (Fin.castAdd B.n i) := by
        ext; simp
      rw [hidx] at ha2
      simpa [basicGraphRight, hidx] using hv2.trans (ha2.trans (Fin.snoc_castSucc _ _ _))
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, h1, h2]
    exact (h.base a i).symm
  have hphase : ((fL j).appTop).hom (polyPhase A.graphPhase) =
      ((fR j).appTop).hom (polyPhase B.graphPhase) := by
    cases e with
    | false =>
      simp [DefOver.graphPhase, polyPhase]
    | true =>
      simp only [DefOver.graphPhase, ↓reduceIte]
      change ((Spec.map (CommRingCat.ofHom (basicGraphLeft (Pdata j)).toRingHom)).appTop).hom
          (polyGlobal (MvPolynomial.X (Fin.last _))) =
        ((Spec.map (CommRingCat.ofHom (basicGraphRight (Pdata j)).toRingHom)).appTop).hom
          (polyGlobal (MvPolynomial.X (Fin.last _)))
      rw [specMap_appTop_polyGlobal, specMap_appTop_polyGlobal]
      congr 1
      apply basicConstructible_eq_of_points (𝕂 := 𝕂) (Pdata j)
      intro φ v hv hmem
      obtain ⟨a, haL, haR⟩ := (heZ v).mpr (hsub j hmem).1
      have h1 : φ (basicGraphLeft (Pdata j) (MvPolynomial.X (Fin.last _))) = A.phase a.1 := by
        have hv1 := hv (Sum.inl (Fin.last _))
        have ha1 := congrFun haL (Fin.last _)
        simpa [basicGraphLeft] using hv1.trans (ha1.trans (Fin.snoc_last _ _))
      have h2 : φ (basicGraphRight (Pdata j) (MvPolynomial.X (Fin.last _))) =
          B.phase (h.toEquiv a).1 := by
        have hv2 := hv (Sum.inr (Fin.last _))
        have ha2 := congrFun haR (Fin.last _)
        simpa [basicGraphRight] using hv2.trans (ha2.trans (Fin.snoc_last _ _))
      change φ (basicGraphLeft (Pdata j) (MvPolynomial.X (Fin.last _))) =
        φ (basicGraphRight (Pdata j) (MvPolynomial.X (Fin.last _)))
      rw [h1, h2]
      exact (h.phase a).symm
  change RelVar.mk (V j) (fL j ≫ A.graphProj.hom) _ _ (((fL j).appTop).hom (polyPhase A.graphPhase)) =
    RelVar.mk (V j) (fR j ≫ B.graphProj.hom) _ _ (((fR j).appTop).hom (polyPhase B.graphPhase))
  congr 1

theorem defClass_add {D : ConsSet k} (A B : DefOver 𝕂 D e) :
    defClass (A.add B) = defClass A + defClass B := by
  let N := max A.n B.n
  let eA := padEmb (k := k) D.dim A.n N 0
  let eB := padEmb (k := k) D.dim B.n N 1
  have : IsClosedImmersion eA := padEmb_isClosedImmersion D.dim A.n N (le_max_left _ _) 0
  have : IsClosedImmersion eB := padEmb_isClosedImmersion D.dim B.n N (le_max_right _ _) 1
  let J := A.graphSet.partition.index ⊕ B.graphSet.partition.index
  let P : J → Variety k := Sum.elim
    (fun i => (A.graphSet.pieceAdm e i).1.Y)
    (fun j => (B.graphSet.pieceAdm e j).1.Y)
  let f : ∀ l : J, (P l).X ⟶ Aff k (D.dim + (A.add B).n + 1) := fun l =>
    match l with
    | Sum.inl i => reducedLocallyClosedInclusion (A.graphSet.partition.piece i)
        (A.graphSet.partition.locallyClosed i) ≫ eA
    | Sum.inr j => reducedLocallyClosedInclusion (B.graphSet.partition.piece j)
        (B.graphSet.partition.locallyClosed j) ≫ eB
  have hf_imm (l : J) : IsImmersion (f l) := by
    cases l <;> dsimp only [f] <;> infer_instance
  have hf_over (l : J) : f l ≫ affStr k (D.dim + (A.add B).n + 1) = (P l).str := by
    cases l with
    | inl i =>
      change (reducedLocallyClosedInclusion (A.graphSet.partition.piece i)
          (A.graphSet.partition.locallyClosed i) ≫ padEmb D.dim A.n N 0) ≫
          affStr k (D.dim + (N + 1) + 1) =
        reducedLocallyClosedInclusion (A.graphSet.partition.piece i)
          (A.graphSet.partition.locallyClosed i) ≫ affStr k (D.dim + A.n + 1)
      rw [Category.assoc, padEmb_over]
    | inr j =>
      change (reducedLocallyClosedInclusion (B.graphSet.partition.piece j)
          (B.graphSet.partition.locallyClosed j) ≫ padEmb D.dim B.n N 1) ≫
          affStr k (D.dim + (N + 1) + 1) =
        reducedLocallyClosedInclusion (B.graphSet.partition.piece j)
          (B.graphSet.partition.locallyClosed j) ≫ affStr k (D.dim + B.n + 1)
      rw [Category.assoc, padEmb_over]
  have hrange_inl (i : A.graphSet.partition.index) :
      Set.range (f (.inl i)) = eA '' A.graphSet.partition.piece i := by
    change Set.range (reducedLocallyClosedInclusion _ _ ≫ eA) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, reducedLocallyClosedInclusion_range]
  have hrange_inr (j : B.graphSet.partition.index) :
      Set.range (f (.inr j)) = eB '' B.graphSet.partition.piece j := by
    change Set.range (reducedLocallyClosedInclusion _ _ ≫ eB) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, reducedLocallyClosedInclusion_range]
  have hmem_add (w : Fin (D.dim + (N + 1) + 1) → 𝕂) :
      tuplePoint (k := k) w ∈ (A.add B).graphSet.carrier ↔
        (tuplePoint (k := k) (w ∘ padIdx D.dim A.n N (le_max_left _ _)) ∈ A.graphSet.carrier ∧
          w ⟨D.dim + N, by omega⟩ = algebraMap k 𝕂 0 ∧
          ∀ r : Fin (D.dim + (N + 1) + 1), D.dim + A.n ≤ r.1 → r.1 < D.dim + N → w r = 0) ∨
        (tuplePoint (k := k) (w ∘ padIdx D.dim B.n N (le_max_right _ _)) ∈ B.graphSet.carrier ∧
          w ⟨D.dim + N, by omega⟩ = algebraMap k 𝕂 1 ∧
          ∀ r : Fin (D.dim + (N + 1) + 1), D.dim + B.n ≤ r.1 → r.1 < D.dim + N → w r = 0) := by
    classical
    have hinitA : Fin.init (w ∘ padIdx D.dim A.n N (le_max_left _ _)) =
        fun i : Fin (D.dim + A.n) => Fin.init w ⟨i.1, by omega⟩ := by
      funext i
      have hi : (Fin.castSucc i).1 < D.dim + A.n := i.2
      simp only [Fin.init, Function.comp_apply, padIdx, hi, ↓reduceDIte]
      rfl
    have hlastA : (w ∘ padIdx D.dim A.n N (le_max_left _ _)) (Fin.last (D.dim + A.n)) =
        w (Fin.last (D.dim + (N + 1))) := by
      have hnot : ¬ (Fin.last (D.dim + A.n)).1 < D.dim + A.n := by simp
      simp only [Function.comp_apply, padIdx, hnot, ↓reduceDIte]
    have hinitB : Fin.init (w ∘ padIdx D.dim B.n N (le_max_right _ _)) =
        fun i : Fin (D.dim + B.n) => Fin.init w ⟨i.1, by omega⟩ := by
      funext i
      have hi : (Fin.castSucc i).1 < D.dim + B.n := i.2
      simp only [Fin.init, Function.comp_apply, padIdx, hi, ↓reduceDIte]
      rfl
    have hlastB : (w ∘ padIdx D.dim B.n N (le_max_right _ _)) (Fin.last (D.dim + B.n)) =
        w (Fin.last (D.dim + (N + 1))) := by
      have hnot : ¬ (Fin.last (D.dim + B.n)).1 < D.dim + B.n := by simp
      simp only [Function.comp_apply, padIdx, hnot, ↓reduceDIte]
    have htag : Fin.init w (Fin.last (D.dim + max A.n B.n)) = w ⟨D.dim + N, by omega⟩ := rfl
    change tuplePoint (k := k) w ∈ (A.add B).graphCarrier ↔
      (tuplePoint (k := k) (w ∘ padIdx D.dim A.n N (le_max_left _ _)) ∈ A.graphCarrier ∧
        w ⟨D.dim + N, by omega⟩ = algebraMap k 𝕂 0 ∧
        ∀ r : Fin (D.dim + (N + 1) + 1), D.dim + A.n ≤ r.1 → r.1 < D.dim + N → w r = 0) ∨
      (tuplePoint (k := k) (w ∘ padIdx D.dim B.n N (le_max_right _ _)) ∈ B.graphCarrier ∧
        w ⟨D.dim + N, by omega⟩ = algebraMap k 𝕂 1 ∧
        ∀ r : Fin (D.dim + (N + 1) + 1), D.dim + B.n ≤ r.1 → r.1 < D.dim + N → w r = 0)
    rw [(DefOver.graphCarrier_spec (A.add B)).2 w,
      (DefOver.graphCarrier_spec A).2 (w ∘ padIdx D.dim A.n N (le_max_left _ _)),
      (DefOver.graphCarrier_spec B).2 (w ∘ padIdx D.dim B.n N (le_max_right _ _)),
      hinitA, hlastA, hinitB, hlastB]
    simp only [DefOver.add, Set.mem_ofPred_eq, map_zero, map_one, htag]
    constructor
    · rintro ⟨(⟨h0, hA, hpad⟩ | ⟨h1, hB, hpad⟩), hph⟩
      · left
        refine ⟨⟨hA, by simpa [h0] using hph⟩, h0, fun r hr1 hr2 => ?_⟩
        exact hpad ⟨r.1, by omega⟩ hr1 hr2
      · right
        have hne : w ⟨D.dim + N, by omega⟩ ≠ 0 := by rw [h1]; exact one_ne_zero
        refine ⟨⟨hB, by simpa [hne] using hph⟩, h1, fun r hr1 hr2 => ?_⟩
        exact hpad ⟨r.1, by omega⟩ hr1 hr2
    · rintro (⟨⟨hA, hph⟩, h0, hpad⟩ | ⟨⟨hB, hph⟩, h1, hpad⟩)
      · refine ⟨Or.inl ⟨h0, hA, fun r hr1 hr2 => hpad (Fin.castSucc r) hr1 hr2⟩, ?_⟩
        simpa [h0] using hph
      · have hne : w ⟨D.dim + N, by omega⟩ ≠ 0 := by rw [h1]; exact one_ne_zero
        refine ⟨Or.inr ⟨h1, hB, fun r hr1 hr2 => hpad (Fin.castSucc r) hr1 hr2⟩, ?_⟩
        simpa [hne] using hph
  have hpart : (∀ l : J, Set.range (f l) ⊆ (A.add B).graphSet.carrier) ∧
      ∀ x, x ∈ (A.add B).graphSet.carrier ↔ ∃! l : J, x ∈ Set.range (f l) := by
    apply constructible_partition_of_tuplePoints (k := k) (𝕂 := 𝕂)
      (A.add B).graphSet.isConstructible (fun l => isConstructible_range_immersion (f l))
    · intro l w hw
      cases l with
      | inl i =>
        rw [hrange_inl, padEmb_image_tuplePoint D.dim A.n N (le_max_left _ _) 0] at hw
        exact (hmem_add w).mpr (Or.inl ⟨A.graphSet.partition_piece_subset i hw.1, hw.2.1, hw.2.2⟩)
      | inr j =>
        rw [hrange_inr, padEmb_image_tuplePoint D.dim B.n N (le_max_right _ _) 1] at hw
        exact (hmem_add w).mpr (Or.inr ⟨B.graphSet.partition_piece_subset j hw.1, hw.2.1, hw.2.2⟩)
    · intro w
      rw [hmem_add w]
      constructor
      · rintro (⟨hwA, h0, hpad⟩ | ⟨hwB, h1, hpad⟩)
        · obtain ⟨i, hi, huniq⟩ := (A.graphSet.partition.partition _).mp hwA
          refine ⟨Sum.inl i, ?_, fun l hl => ?_⟩
          · dsimp only
            rw [hrange_inl, padEmb_image_tuplePoint D.dim A.n N (le_max_left _ _) 0]
            exact ⟨hi, h0, hpad⟩
          · dsimp only at hl
            cases l with
            | inl i' =>
              rw [hrange_inl, padEmb_image_tuplePoint D.dim A.n N (le_max_left _ _) 0] at hl
              exact congrArg Sum.inl (huniq i' hl.1)
            | inr j =>
              rw [hrange_inr, padEmb_image_tuplePoint D.dim B.n N (le_max_right _ _) 1] at hl
              have h01 : (0 : 𝕂) = 1 := by simpa [map_zero, map_one] using h0.symm.trans hl.2.1
              exact absurd h01 zero_ne_one
        · obtain ⟨j, hj, huniq⟩ := (B.graphSet.partition.partition _).mp hwB
          refine ⟨Sum.inr j, ?_, fun l hl => ?_⟩
          · dsimp only
            rw [hrange_inr, padEmb_image_tuplePoint D.dim B.n N (le_max_right _ _) 1]
            exact ⟨hj, h1, hpad⟩
          · dsimp only at hl
            cases l with
            | inl i =>
              rw [hrange_inl, padEmb_image_tuplePoint D.dim A.n N (le_max_left _ _) 0] at hl
              have h10 : (1 : 𝕂) = 0 := by simpa [map_zero, map_one] using h1.symm.trans hl.2.1
              exact absurd h10 one_ne_zero
            | inr j' =>
              rw [hrange_inr, padEmb_image_tuplePoint D.dim B.n N (le_max_right _ _) 1] at hl
              exact congrArg Sum.inr (huniq j' hl.1)
      · rintro ⟨l, hl, _⟩
        dsimp only at hl
        cases l with
        | inl i =>
          rw [hrange_inl, padEmb_image_tuplePoint D.dim A.n N (le_max_left _ _) 0] at hl
          exact Or.inl ⟨A.graphSet.partition_piece_subset i hl.1, hl.2.1, hl.2.2⟩
        | inr j =>
          rw [hrange_inr, padEmb_image_tuplePoint D.dim B.n N (le_max_right _ _) 1] at hl
          exact Or.inr ⟨B.graphSet.partition_piece_subset j hl.1, hl.2.1, hl.2.2⟩
  unfold defClass
  rw [K0.phased_immersed_partition (A.add B).graphSet (A.add B).graphPhase
      (A.add B).graphPhase_zero P f hf_over hpart.1 hpart.2,
    map_sum, Fintype.sum_sum_type]
  change _ = K0.push A.graphProj (∑ i, K0.cls _) + K0.push B.graphProj (∑ j, K0.cls _)
  rw [map_sum, map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [K0.push_cls, K0.push_cls]
    congr 1
    apply Subtype.ext
    have hmap : f (.inl i) ≫ (A.add B).graphProj.hom =
        reducedLocallyClosedInclusion (A.graphSet.partition.piece i)
          (A.graphSet.partition.locallyClosed i) ≫ A.graphProj.hom := by
      dsimp only [f]
      rw [Category.assoc]
      congr 1
      exact padEmb_comp_proj D.dim A.n N 0
    have hphase : ((f (.inl i)).appTop).hom (polyPhase (A.add B).graphPhase) =
        ((reducedLocallyClosedInclusion (A.graphSet.partition.piece i)
          (A.graphSet.partition.locallyClosed i)).appTop).hom (polyPhase A.graphPhase) := by
      cases e with
      | false =>
        simp [DefOver.graphPhase, polyPhase]
      | true =>
        dsimp only [f]
        rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
        simp only [DefOver.graphPhase, ↓reduceIte]
        congr 1
        exact padEmb_appTop_last D.dim A.n N (le_max_left _ _) 0
    change RelVar.mk (P (.inl i)) (f (.inl i) ≫ (A.add B).graphProj.hom) _ _
        (((f (.inl i)).appTop).hom (polyPhase (A.add B).graphPhase)) =
      RelVar.mk (P (.inl i))
        (reducedLocallyClosedInclusion _ _ ≫ A.graphProj.hom) _ _
        (((reducedLocallyClosedInclusion _ _).appTop).hom (polyPhase A.graphPhase))
    congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [K0.push_cls, K0.push_cls]
    congr 1
    apply Subtype.ext
    have hmap : f (.inr j) ≫ (A.add B).graphProj.hom =
        reducedLocallyClosedInclusion (B.graphSet.partition.piece j)
          (B.graphSet.partition.locallyClosed j) ≫ B.graphProj.hom := by
      dsimp only [f]
      rw [Category.assoc]
      congr 1
      exact padEmb_comp_proj D.dim B.n N 1
    have hphase : ((f (.inr j)).appTop).hom (polyPhase (A.add B).graphPhase) =
        ((reducedLocallyClosedInclusion (B.graphSet.partition.piece j)
          (B.graphSet.partition.locallyClosed j)).appTop).hom (polyPhase B.graphPhase) := by
      cases e with
      | false =>
        simp [DefOver.graphPhase, polyPhase]
      | true =>
        dsimp only [f]
        rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
        simp only [DefOver.graphPhase, ↓reduceIte]
        congr 1
        exact padEmb_appTop_last D.dim B.n N (le_max_right _ _) 1
    change RelVar.mk (P (.inr j)) (f (.inr j) ≫ (A.add B).graphProj.hom) _ _
        (((f (.inr j)).appTop).hom (polyPhase (A.add B).graphPhase)) =
      RelVar.mk (P (.inr j))
        (reducedLocallyClosedInclusion _ _ ≫ B.graphProj.hom) _ _
        (((reducedLocallyClosedInclusion _ _).appTop).hom (polyPhase B.graphPhase))
    congr 1

theorem defClass_timesLine {D : ConsSet k} (A : DefOver 𝕂 D true) :
    defClass A.timesLine = 0 := by
  let I := A.graphSet.partition.index
  let V : I → Variety k := fun i => (A.graphSet.pieceAdm true i).1.Y
  let ι : ∀ i, (V i).X ⟶ Aff k (D.dim + A.n + 1) :=
    fun i => reducedLocallyClosedInclusion (A.graphSet.partition.piece i)
      (A.graphSet.partition.locallyClosed i)
  have hι_over (i : I) : ι i ≫ affStr k (D.dim + A.n + 1) = (V i).str := rfl
  let Y : I → RelVar D := fun i =>
    (phasedPieceAdm (e := true) A.graphSet A.graphPhase A.graphPhase_zero i).1.push A.graphProj
  let P : I → Variety k := fun i => (Y i).timesLine.Y
  let f : ∀ i, (P i).X ⟶ Aff k (D.dim + A.timesLine.n + 1) :=
    fun i => timesLineToAff (V i) (ι i) (hι_over i) ≫ (shearIso (k := k) (D.dim + A.n)).hom
  have hf_imm (i : I) : IsImmersion (f i) := by
    have : IsImmersion (timesLineToAff (V i) (ι i) (hι_over i)) :=
      timesLineToAff_isImmersion (V i) (ι i) (hι_over i)
    dsimp only [f]
    infer_instance
  have hf_over (i : I) : f i ≫ affStr k (D.dim + A.timesLine.n + 1) = (P i).str := by
    change (timesLineToAff (V i) (ι i) (hι_over i) ≫ (shearIso (k := k) (D.dim + A.n)).hom) ≫
        affStr k (D.dim + A.n + 1 + 1) =
      reducedPullbackFst (V i).str (affStr k 1) ≫ (V i).str
    rw [Category.assoc, shearIso_hom_over, timesLineToAff_over]
  let u : (Fin (D.dim + A.timesLine.n + 1) → 𝕂) → (Fin (D.dim + A.n + 1) → 𝕂) := fun w =>
    Fin.snoc (Fin.init (Fin.init w)) (w (Fin.last (D.dim + A.n + 1)) - Fin.init w (Fin.last (D.dim + A.n)))
  have hrange_pt (i : I) (w : Fin (D.dim + A.timesLine.n + 1) → 𝕂) :
      tuplePoint (k := k) w ∈ Set.range (f i) ↔
        tuplePoint (k := k) (u w) ∈ A.graphSet.partition.piece i := by
    have hrange_f : Set.range (f i) =
        (shearIso (k := k) (D.dim + A.n)).hom ''
          (renameMap (k := k) Fin.castSucc ⁻¹' A.graphSet.partition.piece i) := by
      change Set.range (timesLineToAff (V i) (ι i) (hι_over i) ≫
          (shearIso (k := k) (D.dim + A.n)).hom) = _
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, timesLineToAff_range]
      exact congrArg
        (fun S => (shearIso (k := k) (D.dim + A.n)).hom '' (renameMap (k := k) Fin.castSucc ⁻¹' S))
        (reducedLocallyClosedInclusion_range (A.graphSet.partition.piece i)
          (A.graphSet.partition.locallyClosed i))
    rw [hrange_f]
    have himg : ∀ (S : Set (Aff k (D.dim + A.n + 1 + 1))),
        tuplePoint (k := k) w ∈ (shearIso (k := k) (D.dim + A.n)).hom '' S ↔
          (shearIso (k := k) (D.dim + A.n)).inv (tuplePoint (k := k) w) ∈ S := fun S => by
      constructor
      · rintro ⟨x, hx, hxw⟩
        have h1 := congrArg (fun m => m x) (shearIso (k := k) (D.dim + A.n)).hom_inv_id
        change (shearIso (k := k) (D.dim + A.n)).inv ((shearIso (k := k) (D.dim + A.n)).hom x) = x at h1
        rw [← hxw, h1]
        exact hx
      · intro hx
        refine ⟨(shearIso (k := k) (D.dim + A.n)).inv (tuplePoint (k := k) w), hx, ?_⟩
        exact congrArg (fun m => m (tuplePoint (k := k) w))
          (shearIso (k := k) (D.dim + A.n)).inv_hom_id
    rw [himg, Set.mem_preimage, shearIso_inv_tuplePoint, renameMap_tuplePoint]
    have hu_eq : (Fin.snoc
        (Fin.snoc (fun r : Fin (D.dim + A.n) => w (Fin.castSucc (Fin.castSucc r)))
          (w (Fin.last (D.dim + A.n + 1)) - w (Fin.castSucc (Fin.last (D.dim + A.n)))))
        (w (Fin.castSucc (Fin.last (D.dim + A.n)))) ∘ Fin.castSucc) = u w := by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [u, Fin.init]
      · intro r
        simp [u, Fin.init]
    rw [hu_eq]
  have hmem_tl (w : Fin (D.dim + A.timesLine.n + 1) → 𝕂) :
      tuplePoint (k := k) w ∈ A.timesLine.graphSet.carrier ↔
        tuplePoint (k := k) (u w) ∈ A.graphSet.carrier := by
    change tuplePoint (k := k) w ∈ A.timesLine.graphCarrier ↔
      tuplePoint (k := k) (u w) ∈ A.graphCarrier
    rw [(DefOver.graphCarrier_spec A.timesLine).2, (DefOver.graphCarrier_spec A).2]
    have hinit : Fin.init (u w) = Fin.init (Fin.init w) := by simp [u]
    have hlast : u w (Fin.last (D.dim + A.n)) =
        w (Fin.last (D.dim + A.n + 1)) - Fin.init w (Fin.last (D.dim + A.n)) := by simp [u]
    rw [hinit, hlast]
    simp only [DefOver.timesLine, Set.mem_ofPred_eq, sub_eq_iff_eq_add]
    exact Iff.rfl
  have hpart : (∀ i, Set.range (f i) ⊆ A.timesLine.graphSet.carrier) ∧
      ∀ x, x ∈ A.timesLine.graphSet.carrier ↔ ∃! i, x ∈ Set.range (f i) := by
    apply constructible_partition_of_tuplePoints (k := k) (𝕂 := 𝕂)
      A.timesLine.graphSet.isConstructible (fun i => isConstructible_range_immersion (f i))
    · intro i w hw
      rw [hmem_tl]
      exact A.graphSet.partition_piece_subset i ((hrange_pt i w).mp hw)
    · intro w
      rw [hmem_tl, A.graphSet.partition.partition]
      exact existsUnique_congr (fun i => (hrange_pt i w).symm)
  unfold defClass
  rw [K0.phased_immersed_partition A.timesLine.graphSet A.timesLine.graphPhase
      A.timesLine.graphPhase_zero P f hf_over hpart.1 hpart.2,
    map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [K0.push_cls]
  have heq : Adm.push A.timesLine.graphProj (⟨⟨P i, f i, hf_over i, fun y => hpart.1 i ⟨y, rfl⟩,
      ((f i).appTop).hom (polyPhase A.timesLine.graphPhase)⟩,
      polyGlobal_pullback_admissible (f i) A.timesLine.graphPhase A.timesLine.graphPhase_zero⟩ :
      Adm A.timesLine.graphSet true) =
      (⟨(Y i).timesLine, Or.inl rfl⟩ : Adm D true) := by
    apply Subtype.ext
    have hmap : f i ≫ A.timesLine.graphProj.hom = (Y i).timesLine.map := by
      change (timesLineToAff (V i) (ι i) (hι_over i) ≫ (shearIso (k := k) (D.dim + A.n)).hom) ≫
          renameMap (fun j : Fin D.dim =>
            (Fin.castAdd 1 (Fin.castAdd (A.n + 1) j) : Fin (D.dim + (A.n + 1) + 1))) =
        reducedPullbackFst (V i).str (affStr k 1) ≫ (ι i ≫ A.graphProj.hom)
      rw [Category.assoc, shearIso_hom_comp_proj, ← Category.assoc, timesLineToAff_fst,
        Category.assoc]
      rfl
    have hphase : ((f i).appTop).hom (polyPhase A.timesLine.graphPhase) = (Y i).timesLine.phase := by
      dsimp only [f]
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
      simp only [DefOver.graphPhase, ↓reduceIte]
      change ((timesLineToAff (V i) (ι i) (hι_over i)).appTop).hom
          (((shearIso (k := k) (D.dim + A.n)).hom.appTop).hom
            (polyGlobal (MvPolynomial.X (Fin.last (D.dim + A.n + 1))))) = _
      rw [shearIso_hom_appTop_last, map_add]
      have h1 : ((timesLineToAff (V i) (ι i) (hι_over i)).appTop).hom
            (polyGlobal (MvPolynomial.X (Fin.castSucc (Fin.last (D.dim + A.n))))) =
          ((reducedPullbackFst (V i).str (affStr k 1)).appTop).hom (Y i).phase := by
        have hr : polyGlobal (k := k) (MvPolynomial.X (Fin.castSucc (Fin.last (D.dim + A.n)))) =
            ((renameMap (k := k) Fin.castSucc).appTop).hom
              (polyGlobal (MvPolynomial.X (Fin.last (D.dim + A.n)))) := by
          rw [renameMap_appTop_polyGlobal, MvPolynomial.rename_X]
        rw [hr, ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
          timesLineToAff_fst, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
        rfl
      have h2 : ((timesLineToAff (V i) (ι i) (hι_over i)).appTop).hom
            (polyGlobal (MvPolynomial.X (Fin.last (D.dim + A.n + 1)))) =
          ((reducedPullbackSnd (V i).str (affStr k 1)).appTop).hom lineCoord := by
        have hr : polyGlobal (k := k) (MvPolynomial.X (Fin.last (D.dim + A.n + 1))) =
            ((renameMap (k := k) (fun _ : Fin 1 => Fin.last (D.dim + A.n + 1))).appTop).hom
              lineCoord := by
          change polyGlobal _ = ((renameMap _).appTop).hom (polyGlobal (MvPolynomial.X (0 : Fin 1)))
          rw [renameMap_appTop_polyGlobal, MvPolynomial.rename_X]
        rw [hr, ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
          timesLineToAff_snd]
      rw [h1, h2]
      rfl
    change RelVar.mk (P i) (f i ≫ A.timesLine.graphProj.hom) _ _
        (((f i).appTop).hom (polyPhase A.timesLine.graphPhase)) =
      RelVar.mk (P i) (Y i).timesLine.map _ _ (Y i).timesLine.phase
    congr 1
  exact (congrArg K0.cls heq).trans (K0.cls_timesLine rfl ⟨Y i, Or.inl rfl⟩)

/-- The class of the points of a constructible set with a polynomial phase is its class. -/
theorem defClass_ofCons {D : ConsSet k} (n : ℕ) (Z : Set (Aff k (D.dim + n)))
    (hZ : IsConstructible Z) (hZD) (φ : MvPolynomial (Fin (D.dim + n)) k) (hφ : e = false → φ = 0) :
    defClass (DefOver.ofCons (𝕂 := 𝕂) n Z hZ hZD φ hφ) =
      K0.push ⟨Spec.map (CommRingCat.ofHom (MvPolynomial.rename
        (Fin.castAdd n : Fin D.dim → Fin (D.dim + n))).toRingHom),
        by exact renameMap_over (k := k) (Fin.castAdd n : Fin D.dim → Fin (D.dim + n)),
        by exact hZD⟩
        (K0.phased (e := e) ⟨D.dim + n, Z, hZ⟩ φ hφ) := by
  let A := DefOver.ofCons (𝕂 := 𝕂) n Z hZ hZD φ hφ
  let C : ConsSet k := ⟨D.dim + n, Z, hZ⟩
  let ρ : ConsSet.Hom C D :=
    ⟨Spec.map (CommRingCat.ofHom (MvPolynomial.rename
        (Fin.castAdd n : Fin D.dim → Fin (D.dim + n))).toRingHom),
      renameMap_over (k := k) (Fin.castAdd n : Fin D.dim → Fin (D.dim + n)), hZD⟩
  let γ := polyGraphMap (k := k) φ
  have : IsClosedImmersion γ := polyGraphMap_isClosedImmersion φ
  let I := C.partition.index
  let P : I → Variety k := fun i => (C.pieceAdm e i).1.Y
  let ι : ∀ i, (P i).X ⟶ Aff k (D.dim + n) :=
    fun i => reducedLocallyClosedInclusion (C.partition.piece i) (C.partition.locallyClosed i)
  let f : ∀ i, (P i).X ⟶ Aff k (D.dim + n + 1) := fun i => ι i ≫ γ
  have hf_imm (i : I) : IsImmersion (f i) := by
    dsimp only [f]
    infer_instance
  have hf_over (i : I) : f i ≫ affStr k (D.dim + n + 1) = (P i).str := by
    dsimp only [f, P, ConsSet.pieceAdm, ConsSet.pieceVar]
    rw [Category.assoc, polyGraphMap_over]
  have hrange (i : I) : Set.range (f i) = γ '' C.partition.piece i := by
    change Set.range (ι i ≫ γ) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact congrArg (γ '' ·)
      (reducedLocallyClosedInclusion_range (C.partition.piece i) (C.partition.locallyClosed i))
  have hpart : (∀ i, Set.range (f i) ⊆ A.graphSet.carrier) ∧
      ∀ x, x ∈ A.graphSet.carrier ↔ ∃! i, x ∈ Set.range (f i) := by
    apply constructible_partition_of_tuplePoints (k := k) (𝕂 := 𝕂)
      A.graphSet.isConstructible (fun i => isConstructible_range_immersion (f i))
    · intro i (w : Fin (D.dim + n + 1) → 𝕂) hw
      rw [hrange i, polyGraphMap_image_tuplePoint] at hw
      change tuplePoint (k := k) w ∈ A.graphCarrier
      rw [(DefOver.graphCarrier_spec A).2]
      exact ⟨C.partition_piece_subset i hw.1, hw.2⟩
    · intro (w : Fin (D.dim + n + 1) → 𝕂)
      change tuplePoint (k := k) w ∈ A.graphCarrier ↔ ∃! i, tuplePoint (k := k) w ∈ Set.range (f i)
      rw [(DefOver.graphCarrier_spec A).2 w]
      have huniq_eq : (∃! i, tuplePoint (k := k) w ∈ Set.range (f i)) ↔
          ∃! i, tuplePoint (k := k) (Fin.init w) ∈ C.partition.piece i ∧
            w (Fin.last (D.dim + n)) = MvPolynomial.aeval (Fin.init w) φ :=
        existsUnique_congr (fun i => by rw [hrange i, polyGraphMap_image_tuplePoint])
      rw [huniq_eq]
      constructor
      · rintro ⟨hwZ, hlast⟩
        obtain ⟨i, hi, huniq⟩ := (C.partition.partition _).mp hwZ
        exact ⟨i, ⟨hi, hlast⟩, fun j hj => huniq j hj.1⟩
      · rintro ⟨i, ⟨hi, hlast⟩, _⟩
        exact ⟨C.partition_piece_subset i hi, hlast⟩
  change defClass A = K0.push ρ (K0.phased (e := e) C φ hφ)
  unfold defClass
  rw [K0.phased_immersed_partition A.graphSet A.graphPhase A.graphPhase_zero P f hf_over
      hpart.1 hpart.2]
  change K0.push A.graphProj (∑ i, K0.cls _) = K0.push ρ (∑ i, K0.cls _)
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [K0.push_cls, K0.push_cls]
  congr 1
  apply Subtype.ext
  have hmap : f i ≫ A.graphProj.hom = ι i ≫ ρ.hom := by
    dsimp only [f]
    rw [Category.assoc]
    congr 1
    have hproj : A.graphProj.hom = renameMap (k := k) Fin.castSucc ≫ ρ.hom := by
      change Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k)
            (fun j : Fin D.dim => (Fin.castAdd 1 (Fin.castAdd n j) : Fin (D.dim + n + 1)))).toRingHom) =
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k)
            (Fin.castSucc : Fin (D.dim + n) → Fin (D.dim + n + 1))).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k)
            (Fin.castAdd n : Fin D.dim → Fin (D.dim + n))).toRingHom)
      rw [← Spec.map_comp]
      congr 1
      have hcomp : (MvPolynomial.rename (R := k) Fin.castSucc).comp
          (MvPolynomial.rename (Fin.castAdd n : Fin D.dim → Fin (D.dim + n))) =
          MvPolynomial.rename (fun j : Fin D.dim =>
            (Fin.castAdd 1 (Fin.castAdd n j) : Fin (D.dim + n + 1))) := by
        apply MvPolynomial.algHom_ext
        intro j
        simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
        congr 1
      exact (congrArg (fun g : MvPolynomial (Fin D.dim) k →ₐ[k] _ => CommRingCat.ofHom g.toRingHom)
        hcomp).symm
    rw [hproj, ← Category.assoc, polyGraphMap_retr, Category.id_comp]
  have hphase : ((f i).appTop).hom (polyPhase A.graphPhase) = ((ι i).appTop).hom (polyPhase φ) := by
    cases e with
    | false =>
      simp [DefOver.graphPhase, hφ rfl, polyPhase]
    | true =>
      dsimp only [f]
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
      simp only [DefOver.graphPhase, ↓reduceIte]
      congr 1
      exact polyGraphMap_appTop_last φ
  change RelVar.mk (P i) (f i ≫ A.graphProj.hom) _ _ (((f i).appTop).hom (polyPhase A.graphPhase)) =
    RelVar.mk (P i) (ι i ≫ ρ.hom) _ _ (((ι i).appTop).hom (polyPhase φ))
  congr 1

end SpecializingHK.PaperIII.Section4
