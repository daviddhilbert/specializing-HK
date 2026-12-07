import SpecializingHK.PaperI.Section2.Setting
import Section5.Surjectivity
import Section9.SpecialJacobianAE
import Section4.RVLabelCompression

/-!
# Notation 2.9: resolutions and contractions; the existence part of Fact 2.10

Encoding (special-transformations, Section 5): definable sets `X ⊆ VF^k × RV_∞^r` over a set `S`
of parameters are `Section5.DefSet S k r`; the regularization `𝕔(X) = {(a, rv(a), t)}` is
`Section5.canonicalImage X ⊆ VF^k × RV_∞^{k + r}` (the new coordinates `rv(a)` come first); a
special bijection is a `Section5.Chain` (Definition 2.7).

In the paper a resolution of `(A, ω)` with respect to a presentation `(n, τ)` is a special
bijection on `𝕔(A^τ)`, with `A^τ` the graph of `τ`, whose image `A^♭` is an RV-pullback and whose
last component is a regularization. Here the set `X` stands for `A^τ` and `j : Fin r` for the
coordinate carrying `τ`; a resolution is a special bijection `chain : 𝕔(X) → B` followed by the
regularization `B → 𝕔(B) = A^♭`, with `A^♭` an RV-pullback.

* `Resolution.flat` is `A^♭`; `Resolution.labels` is `U = A^♭_RV ⊆ RV_∞^{k + l}`;
  `Resolution.f u` is the first `k` coordinates of `u` (those added by the last regularization),
  so that `A^♭ = ⋃_{u ∈ U} f(u)^♯ × {u}` (`Resolution.flat_eq`);
* `chainRvIndex` tracks an RV coordinate through a chain (special bijections do not change the
  existing RV coordinates), and `Resolution.tauIndex` is the coordinate of `u` that carries `τ`;
* `Resolution.nondegenerate` is `U° = f⁻¹(RV^k)`.

Fact 2.10 (existence): every `X` has a resolution (`exists_resolution`), from Fact 2.8.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3

namespace SpecializingHK.PaperI.Section2

open SpecialTransformations.Section5 (DefSet Chain Primitive SpecialBijection canonicalImage carrier Point
  canonicalImage_carrier canonical_new canonical_old canonical_image_pullback sameRV_iff
  mem_iff_sameRV)

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Where an RV coordinate of the source of a chain sits in its target: a regularization of a
set with `m` RV coordinates puts the old coordinate `i` at `k + i`; a centripetal transformation
keeps the RV coordinates. -/
noncomputable def chainRvIndex {S : Set M} {k : ℕ} :
    {m l : ℕ} → {A : DefSet S k m} → {B : DefSet S k l} → Chain S k A B → Fin m → Fin l
  | _, _, _, _, .nil _ => id
  | _, _, _, _, .cons (.canonical _) tail => fun i => chainRvIndex tail (Fin.natAdd k i)
  | _, _, _, _, .cons (.centripetal _) tail => fun i => chainRvIndex tail i

/-- Special bijections do not change the existing RV coordinates. -/
theorem chain_toMap_rv {S : Set M} {k m l : ℕ} {A : DefSet S k m} {B : DefSet S k l}
    (T : Chain S k A B) (p : A) (i : Fin m) :
    (T.toMap p).val.2 (chainRvIndex T i) = p.val.2 i := by
  induction T with
  | nil _ => rfl
  | @cons m' l' n' A' B' C' step tail ih =>
    cases step with
    | canonical =>
      exact (ih ((Primitive.canonical A').toMap p) (Fin.natAdd k i)).trans
        (canonical_old p.val i)
    | centripetal D =>
      exact (ih ((Primitive.centripetal D).toMap p) i).trans
        (congrFun (D.toFocusGeometry.eta_labels p.val) i)

private theorem isRVPullback_iff_section5 {n m : ℕ} (A : Set (Point (M := M) n m)) :
    IsRVPullback A ↔ SpecialTransformations.Section5.IsRVPullback A := by
  have hhull : rvHull A = SpecialTransformations.Section5.hull A := by
    ext p
    simp only [rvHull, Set.mem_iUnion, SpecialTransformations.Section5.hull, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, s, ⟨q, hq, hqA⟩, hp⟩
      refine ⟨q, hqA, (sameRV_iff q p).mpr ⟨?_, hq.2.trans hp.2.symm⟩⟩
      intro i
      exact congrFun (hq.1.trans hp.1.symm) i
    · rintro ⟨q, hq, hqp⟩
      obtain ⟨hv, hr⟩ := (sameRV_iff q p).mp hqp
      exact ⟨DiamondIntegral.Section2.tupleRV M q.1, q.2, ⟨q, ⟨rfl, rfl⟩, hq⟩,
        ⟨(funext hv).symm, hr.symm⟩⟩
  change (rvHull A = A) ↔ SpecialTransformations.Section5.hull A = A
  rw [hhull]

/-- A set `A ⊆ VF^n × RV_∞^m` is regularized (of the form `𝕔(B)`): `n ≤ m` and the first `n`
RV coordinates of each of its points are the leading terms of its VF coordinates. -/
def IsRegularized {S : Set M} {n m : ℕ} (A : DefSet S n m) : Prop :=
  ∃ h : n ≤ m, ∀ p ∈ carrier A, ∀ i : Fin n,
    p.2 (Fin.castLE h i) = SpecialTransformations.Section5.rv (p.1 i)

theorem isRegularized_canonicalImage {S : Set M} {n m : ℕ} (A : DefSet S n m) :
    IsRegularized (canonicalImage A) := by
  refine ⟨Nat.le_add_right n m, ?_⟩
  rw [canonicalImage_carrier]
  rintro _ ⟨p, _, rfl⟩ i
  exact canonical_new p i

/-- Every centripetal step of the chain is applied to a regularized set. -/
def chainCentripetalRegularized {S : Set M} {k : ℕ} :
    {m l : ℕ} → {A : DefSet S k m} → {B : DefSet S k l} → Chain S k A B → Prop
  | _, _, _, _, .nil _ => True
  | _, _, _, _, .cons (.canonical _) tail => chainCentripetalRegularized tail
  | _, _, A, _, .cons (.centripetal _) tail => IsRegularized A ∧ chainCentripetalRegularized tail

/-- The source must be regularized whenever the previous step permits a centripetal step. -/
private theorem chainCentripetalRegularized_of_alternating {S : Set M} {k m l : ℕ}
    {A : DefSet S k m} {B : DefSet S k l} (c : Chain S k A B) :
    ∀ prev, c.Alternating prev → (prev ≠ some true → IsRegularized A) →
      chainCentripetalRegularized c := by
  induction c with
  | nil _ => exact fun _ _ _ => trivial
  | cons step tail ih =>
    cases step with
    | canonical =>
      intro _ hAlt _
      exact ih (some false) hAlt.2 (fun _ => isRegularized_canonicalImage _)
    | centripetal =>
      intro _ hAlt hRegularized
      exact ⟨hRegularized hAlt.1, ih (some true) hAlt.2 (fun h => (h rfl).elim)⟩

theorem specialBijection_chainCentripetalRegularized {S : Set M} {k m l : ℕ}
    {A : DefSet S k m} {B : DefSet S k l} (T : SpecialBijection A B)
    (hA : IsRegularized A) : chainCentripetalRegularized T.chain :=
  chainCentripetalRegularized_of_alternating T.chain none T.alternating (fun _ => hA)

/-- **Definition 2.7**: a special bijection from `A` to `B`: a finite composition of
regularizations and centripetal transformations (a `Section5.Chain`), in which every centripetal
transformation is applied to a regularized set. Unlike special-transformations'
`SpecialBijection`, the two kinds of steps need not alternate. -/
structure SpecialBij {S : Set M} {k m l : ℕ} (A : DefSet S k m) (B : DefSet S k l) where
  chain : Chain S k A B
  regularized : chainCentripetalRegularized chain

/-- **Notation 2.9**: a resolution of `X ⊆ VF^k × RV_∞^r`: a special bijection
`chain : 𝕔(X) → B` followed by the regularization `B → 𝕔(B)`, whose image `𝕔(B)` is an
RV-pullback. -/
structure Resolution {S : Set M} {k r : ℕ} (X : DefSet S k r) where
  /-- the number of RV coordinates before the last regularization -/
  l : ℕ
  /-- the image before the last regularization -/
  B : DefSet S k l
  chain : SpecialBij (canonicalImage X) B
  pullback : IsRVPullback (carrier (canonicalImage B))

namespace Resolution

variable {S : Set M} {k r : ℕ} {X : DefSet S k r} (T : Resolution X)

/-- `A^♭ = 𝕔(B)`. -/
def flat : Set (SpecialTransformations.Section5.Point (M := M) k (k + T.l)) :=
  carrier (canonicalImage T.B)

/-- `U = A^♭_RV`. -/
def labels : Set (Fin (k + T.l) → SpecialTransformations.Section5.RV (M := M)) :=
  Prod.snd '' T.flat

/-- `f : U → RV_∞^k`, the coordinates added by the last regularization. -/
def f (u : Fin (k + T.l) → SpecialTransformations.Section5.RV (M := M)) :
    Fin k → SpecialTransformations.Section5.RV (M := M) :=
  fun i => u (Fin.castAdd T.l i)

/-- The coordinate of a label `u ∈ U` that carries the RV coordinate `j` of `X`
(for `X = A^τ` and `j` the last coordinate, the one carrying `τ`). -/
noncomputable def tauIndex (j : Fin r) : Fin (k + T.l) :=
  Fin.natAdd k (chainRvIndex T.chain.chain (Fin.natAdd k j))

/-- `A^♭ = ⋃_{u ∈ U} f(u)^♯ × {u}`. -/
theorem flat_eq :
    T.flat = {p | p.2 ∈ T.labels ∧ ∀ i, SpecialTransformations.Section5.rv (p.1 i) = T.f p.2 i} := by
  have htags (p : Point (M := M) k (k + T.l)) (hp : p ∈ T.flat) :
      ∀ i, SpecialTransformations.Section5.rv (p.1 i) = T.f p.2 i := by
    rw [flat, canonicalImage_carrier] at hp
    obtain ⟨q, _, rfl⟩ := hp
    exact fun i => (canonical_new q i).symm
  ext p
  constructor
  · intro hp
    exact ⟨⟨p, hp, rfl⟩, htags p hp⟩
  · rintro ⟨⟨q, hq, hlabel⟩, hp⟩
    have hflat := (isRVPullback_iff_section5 T.flat).mp T.pullback
    refine (mem_iff_sameRV hflat ((sameRV_iff q p).mpr ⟨?_, hlabel⟩)).mp hq
    intro i
    exact (htags q hq i).trans ((congrFun hlabel (Fin.castAdd T.l i)).trans (hp i).symm)

/-- `U° = f⁻¹(RV^k)`: the labels of the nondegenerate RV-polydiscs. -/
def nondegenerate : Set (Fin (k + T.l) → SpecialTransformations.Section5.RV (M := M)) :=
  {u | u ∈ T.labels ∧ ∀ i, T.f u i ≠ 0}

/-- The resolution map of **Notation 2.9** on `𝕔(X)` includes the last regularization. -/
noncomputable def toMap : SpecialTransformations.Section5.Map (canonicalImage X) (canonicalImage T.B) :=
  SpecialTransformations.Section5.Map.comp (Primitive.canonical T.B).toMap T.chain.chain.toMap

/-- The resolution map of **Notation 2.9** is bijective onto `A^♭`. -/
theorem toMap_bijective : Function.Bijective T.toMap :=
  (Primitive.canonical T.B).bijective.comp T.chain.chain.bijective

/-- In **Notation 2.9**, a coordinate of the source reappears at its tracked coordinate in `A^♭`. -/
theorem toMap_rv (p : canonicalImage X) (j : Fin r) :
    (T.toMap p).val.2 (T.tauIndex j) = p.val.2 (Fin.natAdd k j) :=
  (canonical_old (T.chain.chain.toMap p).val _).trans
    (chain_toMap_rv T.chain.chain p (Fin.natAdd k j))

open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section4 SpecialTransformations.Section9

local notation "VF" => VFType (M := M)

/-- For **Fact 2.10**, the resolution map has VF derivative of determinant one at each
VF-algebraically independent point. The last regularization is appended as a chain step. -/
theorem det_one_of_independent [CharZero VF] {G : Type} [LinearOrderedCommGroupWithZero G]
    [Valued VF G] (hc : CanonicalStructure.IsCanonical (M := M))
    {κ : Cardinal} (hκ : Cardinal.aleph0 ≤ κ) (hs : Saturated M κ)
    (hS : Cardinal.mk S < κ)
    (hv : ∀ x y : VF, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (p : canonicalImage X) (hp : AlgebraicIndependent (vfParameterField S) (show Fin k → VF from p.val.1)) :
    ∃ L : (Fin k → VF) →ₗ[VF] (Fin k → VF),
      HasMixedVFDerivativeAt T.toMap p L ∧ (LinearMap.toMatrix' L).det = 1 := by
  let last := Chain.cons (Primitive.canonical T.B) (Chain.nil (canonicalImage T.B))
  have hmap : (T.chain.chain.append last).toMap = T.toMap := by
    rw [Chain.append_toMap]
    rfl
  rw [← hmap]
  exact specialChain_det_one_of_independent hc hκ hs hS hv _ p hp

/-- In positive degree, **Fact 2.10** gives VF-Jacobian one off a
definable subset of `𝕔(X)` of VF-dimension strictly below the degree. -/
theorem jacobian_one_ae [CharZero VF] (hc : CanonicalStructure.IsCanonical (M := M))
    {κ : Cardinal} (hκ : Cardinal.aleph0 ≤ κ) (hs : Saturated M κ)
    (hS : Cardinal.mk S < κ) (hk : 0 < k) :
    ∃ E : SpecialTransformations.DefinableGeometry.DefSet (rawMixedSpace (M := M) k (k + r)) S,
      E.carrier ⊆ carrier (canonicalImage X) ∧ vfDim (rawRVSpace (M := M) 1) E < k ∧
        ∀ p : canonicalImage X, p.val ∉ E.carrier → HasMixedVFJacobianAt T.toMap p 1 := by
  let _ : Valued VF (Values.presentationType (M := M)) := Valued.mk' Values.presentationValuation
  exact exists_mixedJacobianOne_exception hc hs hS hk (rawSpecialMap hc T.toMap)
    (T.det_one_of_independent hc hκ hs hS Values.presentation_compatible)

/-- The VF-Jacobian in **Fact 2.10** is one everywhere in degree zero. -/
theorem jacobian_one_zero {X : DefSet S 0 r} (T : Resolution X) (p : canonicalImage X) :
    HasMixedVFJacobianAt T.toMap p 1 :=
  hasMixedVFJacobianAt_zero_arity T.toMap p

/-- The degenerate preimage in **Fact 2.10** consists of points of `𝕔(X)` sent to
polydiscs with a zero leading-term coordinate. -/
noncomputable def degeneratePreimage (hc : CanonicalStructure.IsCanonical (M := M)) :
    SpecialTransformations.DefinableGeometry.DefSet (rawMixedSpace (M := M) k (k + r)) S := by
  let Q := rawMixedSpace (M := M) k (k + T.l)
  let D : Set Q.Carrier := {b | ∃ i, T.f b.2 i = 0}
  have hD : S.Definable LRV (Q.preimage D) := by
    have hzero : S.Definable LRV {z : Fin k ⊕ Fin (k + T.l) → M |
        ∃ i : Fin k, z (.inr (Fin.castAdd T.l i)) = iRVZero} := by
      convert Set.definable_iUnion_of_finite
        (fun i : Fin k => rvZero_coordinate_definable S (Sum.inr (Fin.castAdd T.l i))) using 1
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    convert (Q.domain_definable.mono (Set.empty_subset S)).inter hzero using 1
    ext z
    change (∃ hz : z ∈ Q.domain, ∃ i : Fin k, T.f (Q.decode ⟨z, hz⟩).2 i = 0) ↔
      z ∈ Q.domain ∧ ∃ i : Fin k, z (.inr (Fin.castAdd T.l i)) = iRVZero
    have he (hz : z ∈ Q.domain) (i : Fin k) :
        (T.f (Q.decode ⟨z, hz⟩).2 i).val = z (.inr (Fin.castAdd T.l i)) :=
      congrFun (mixedValues_decode ⟨z, hz⟩) (.inr (Fin.castAdd T.l i))
    constructor
    · rintro ⟨hz, i, hi⟩
      exact ⟨hz, i, (he hz i).symm.trans ((congrArg Subtype.val hi).trans RVOperations.zero_val)⟩
    · rintro ⟨hz, i, hi⟩
      exact ⟨hz, i, Subtype.ext ((he hz i).trans (hi.trans RVOperations.zero_val.symm))⟩
  exact ⟨{p | ∃ a : canonicalImage X, a.val = p ∧ (T.toMap a).val ∈ D},
    (rawSpecialMap hc T.toMap).definable_preimage hD⟩

/-- Membership in the degenerate preimage of **Fact 2.10** means that an image label
has a zero leading-term coordinate among those added by the last regularization. -/
theorem mem_degeneratePreimage (hc : CanonicalStructure.IsCanonical (M := M))
    (p : canonicalImage X) :
    p.val ∈ (T.degeneratePreimage hc).carrier ↔ ∃ i, T.f (T.toMap p).val.2 i = 0 := by
  change (∃ a : canonicalImage X, a.val = p.val ∧ ∃ i, T.f (T.toMap a).val.2 i = 0) ↔ _
  constructor
  · rintro ⟨a, ha, h⟩
    exact (Subtype.ext ha : a = p) ▸ h
  · intro h
    exact ⟨p, rfl, h⟩

/-- In positive degree, **Fact 2.10** bounds the VF-dimension of the degenerate preimage strictly
below the degree.
A definable bijection carries an independent VF tuple to an independent VF tuple, which has no
zero coordinate. -/
theorem degeneratePreimage_vfDim_lt (hc : CanonicalStructure.IsCanonical (M := M))
    {κ : Cardinal} (hs : Saturated M κ) (hS : Cardinal.mk S < κ) (hk : 0 < k) :
    vfDim (rawRVSpace (M := M) 1) (T.degeneratePreimage hc) < k := by
  apply mixed_vfDim_lt_of_no_independent hc hs hS _ (rawRVSpace_rvCoded 1) hk
  intro p hp
  obtain ⟨a, ha, i, hi⟩ := p.property
  have hAi : AlgebraicIndependent (vfParameterField S) (show Fin k → VF from a.val.1) := ha ▸ hp
  have hBi := independent_map_of_finiteFibres hc (rawSpecialMap hc T.toMap)
    (SpecialTransformations.DefinableGeometry.Map.finiteFibres_of_injective T.toMap_bijective.injective)
    a hAi
  apply hBi.ne_zero i
  have htags := T.flat_eq ▸ (show (T.toMap a).val ∈ T.flat from (T.toMap a).property)
  have hr := htags.2 i
  rw [hi] at hr
  apply (CanonicalRV.encodedRv_zero_iff _).mp
  exact (congrArg Subtype.val hr).trans RVOperations.zero_val

/-- The degenerate preimage in **Fact 2.10** is empty in degree zero. -/
theorem degeneratePreimage_eq_empty_zero {X : DefSet S 0 r} (T : Resolution X)
    (hc : CanonicalStructure.IsCanonical (M := M)) : (T.degeneratePreimage hc).carrier = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨a, ha, i, hi⟩
  exact i.elim0

end Resolution

/-- **Fact 2.10**, first assertion (from Fact 2.8, Yin, *Special transformations*, Corollary 5.6):
every definable `X ⊆ VF^k × RV_∞^r` over a base has a resolution. -/
theorem exists_resolution (S : PaperBase M) {k r : ℕ}
    (X : DefSet (S.base : Set M) k r) : Nonempty (Resolution X) := by
  obtain ⟨l, B, ⟨T⟩, hB⟩ :=
    SpecialTransformations.Section5.Paper.corollary_5_6
      S.saturated S.model00 S.small (canonicalImage X)
  have hT := specialBijection_chainCentripetalRegularized T (isRegularized_canonicalImage X)
  refine ⟨⟨l, B, ⟨T.chain, hT⟩, (isRVPullback_iff_section5 _).mpr ?_⟩⟩
  rw [canonicalImage_carrier]
  exact canonical_image_pullback hB

end SpecializingHK.PaperI.Section2
