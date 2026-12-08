import SpecializingHK.PaperI.Section5.Bounded

/-!
# Paper I, Definition 5.1: the grading of `K^bdd μVF[*]`

`piece S k ⊆ K^bdd μVF[*]` is the image of `K^bdd μVF[k]` under `degreeHom S k` (as a
`ℤ`-submodule). `K^bdd μVF[*]` is a graded commutative ring with these pieces
(`gradedRing`): the unit lies in degree `0`, `piece k * piece l ⊆ piece (k + l)`, and every
element is uniquely a finite sum of elements of the pieces.

To identify the pieces with the actual fixed-degree groups `K^bdd μVF[k]` and `K^bdd μVF[*]`
with the direct sum `⨁ k, K^bdd μVF[k]`, we equip `⨁ k, K₊ μVF^bdd[k]` with the graded
commutative semiring structure induced by the cartesian product `bddProduct` (using coordinate
reindexing isomorphisms of `μVF[k]` and product compatibility with scissors), lift the
resulting comparison map to `BddRing →+ ⨁ k, BddK k`, and deduce:

* `degreeProj`: the degree-`k` projection `K^bdd μVF[*] →+ K^bdd μVF[k]`, a left inverse to
  `degreeHom S k`;
* `degreeHom_injective`: `degreeHom S k : K^bdd μVF[k] →+ K^bdd μVF[*]` is injective;
* `pieceEquivBddK`: `piece S k ≃+ K^bdd μVF[k]` via `degreeHom S k`;
* `bddRingDirectSumEquiv`: `K^bdd μVF[*] ≃+ ⨁ k, K^bdd μVF[k]` compatibly with `degreeHom`
  and `DirectSum.of`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open scoped DirectSum
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue)

namespace SpecializingHK.PaperI.Section5

open SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (S : PaperBase M)

/-- The degree-`k` piece of `K^bdd μVF[*]`: the image of `K^bdd μVF[k]`. -/
def piece (k : ℕ) : Submodule ℤ (BddRing hc hv S) :=
  (degreeHom hc hv S k).range.toIntSubmodule

theorem bddClass_mem_piece {k : ℕ} (A : BddObj hc S k) :
    bddClass hc hv S A ∈ piece hc hv S k :=
  ⟨bddKClass hc hv S A, degreeHom_class hc hv S A⟩

private theorem piece_induction {k : ℕ} {P : BddRing hc hv S → Prop}
    (h0 : P 0)
    (hgen : ∀ A : BddObj hc S k, P (bddClass hc hv S A))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hneg : ∀ x, P x → P (-x))
    {x : BddRing hc hv S} (hx : x ∈ piece hc hv S k) : P x := by
  have hlist : ∀ l : List (BddObj hc S k), P (l.map (bddClass hc hv S)).sum := by
    intro l
    induction l with
    | nil => simpa only [List.map_nil, List.sum_nil] using h0
    | cons A l ih =>
      simpa only [List.map_cons, List.sum_cons] using hadd _ _ (hgen A) ih
  rcases hx with ⟨y, rfl⟩
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of y
  obtain ⟨la, rfl⟩ := bddKPlus_eq_sum hc hv S a
  obtain ⟨lb, rfl⟩ := bddKPlus_eq_sum hc hv S b
  have hmap (l : List (BddObj hc S k)) :
      degreeHom hc hv S k
          (Algebra.GrothendieckAddGroup.of (l.map (bddPlusClass hc hv S)).sum) =
        (l.map (bddClass hc hv S)).sum := by
    rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro A _
    exact degreeHom_class hc hv S A
  rw [map_sub, hmap la, hmap lb, sub_eq_add_neg]
  exact hadd _ _ (hlist la) (hneg _ (hlist lb))

private theorem one_mem_piece : (1 : BddRing hc hv S) ∈ piece hc hv S 0 := by
  rw [← bddClass_unit hc hv S]
  exact bddClass_mem_piece hc hv S (bddUnit hc S)

private theorem mul_mem_piece {k l : ℕ} {x y : BddRing hc hv S}
    (hx : x ∈ piece hc hv S k) (hy : y ∈ piece hc hv S l) :
    x * y ∈ piece hc hv S (k + l) := by
  refine piece_induction hc hv S (P := fun x => x * y ∈ piece hc hv S (k + l)) ?_ ?_ ?_ ?_ hx
  · rw [zero_mul]
    exact zero_mem _
  · intro A
    refine piece_induction hc hv S
      (P := fun y => bddClass hc hv S A * y ∈ piece hc hv S (k + l)) ?_ ?_ ?_ ?_ hy
    · rw [mul_zero]
      exact zero_mem _
    · intro B
      rw [← bddClass_product hc hv S A B]
      exact bddClass_mem_piece hc hv S (bddProduct hc S A B)
    · intro y₁ y₂ hy₁ hy₂
      rw [mul_add]
      exact add_mem hy₁ hy₂
    · intro y₁ hy₁
      rw [mul_neg]
      exact neg_mem hy₁
  · intro x₁ x₂ hx₁ hx₂
    rw [add_mul]
    exact add_mem hx₁ hx₂
  · intro x₁ hx₁
    rw [neg_mul]
    exact neg_mem hx₁

private theorem subring_eq_top_of_bddClass {T : Subring (BddRing hc hv S)}
    (hgen : ∀ {k : ℕ} (A : BddObj hc S k), bddClass hc hv S A ∈ T) : T = ⊤ := by
  have hpos : ∀ z : BddPositive hc hv S, Algebra.GrothendieckAddGroup.of z ∈ T := by
    intro z
    obtain ⟨p, rfl⟩ :=
      (PositiveGrothendieck.congruence (bddSemiringPresentation hc hv S)).mk'_surjective z
    let φ : MvPolynomial (GradedBddObj hc S) ℕ →+* BddRing hc hv S :=
      Algebra.GrothendieckAddGroup.ofRingHom.comp
        (PositiveGrothendieck.quotientHom (bddSemiringPresentation hc hv S))
    change φ p ∈ T
    induction p using MvPolynomial.induction_on with
    | C n =>
      have hC : φ (MvPolynomial.C n) = (n : BddRing hc hv S) := by
        have hnat : (φ.comp MvPolynomial.C) (n : ℕ) = (n : BddRing hc hv S) := by
          rw [← Nat.cast_id n]
          exact map_natCast (φ.comp MvPolynomial.C) n
        exact hnat
      rw [hC]
      exact natCast_mem T n
    | add p q hp hq =>
      rw [φ.map_add]
      exact T.add_mem hp hq
    | mul_X p a hp =>
      rw [φ.map_mul]
      exact T.mul_mem hp (hgen a.2)
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
  exact T.sub_mem (hpos a) (hpos b)

private def coactionInvariant :
    PositiveGrothendieck.Invariant (bddSemiringPresentation hc hv S)
      (R := Polynomial (BddRing hc hv S)) where
  toFun A := Polynomial.C (bddClass hc hv S A.2) * Polynomial.X ^ A.1
  iso := by
    rintro a b ⟨k, x, y, hxy, rfl, rfl⟩
    rw [bddClass_iso hc hv S hxy]
  empty := by
    change Polynomial.C (bddClass hc hv S (bddEmpty hc S 0)) * Polynomial.X ^ 0 = 0
    rw [bddClass_empty, map_zero, zero_mul]
  unit := by
    change Polynomial.C (bddClass hc hv S (bddUnit hc S)) * Polynomial.X ^ 0 = 1
    rw [bddClass_unit, map_one, pow_zero, mul_one]
  product a b := by
    change Polynomial.C (bddClass hc hv S (bddProduct hc S a.2 b.2)) *
        Polynomial.X ^ (a.1 + b.1) =
      (Polynomial.C (bddClass hc hv S a.2) * Polynomial.X ^ a.1) *
        (Polynomial.C (bddClass hc hv S b.2) * Polynomial.X ^ b.1)
    rw [bddClass_product, map_mul, pow_add]
    ring
  scissor := by
    rintro a b c d (⟨k, x, y, z, w, hsc, rfl, rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl, rfl⟩)
    · simp only [← add_mul, ← map_add, bddClass_scissor hc hv S hsc]
    · simp only [bddClass_empty, map_zero, zero_mul, add_zero]

private def coaction : BddRing hc hv S →+* Polynomial (BddRing hc hv S) :=
  Algebra.GrothendieckAddGroup.liftRingHom
    (PositiveGrothendieck.lift (bddSemiringPresentation hc hv S) (coactionInvariant hc hv S))

private theorem coaction_bddClass {k : ℕ} (A : BddObj hc S k) :
    coaction hc hv S (bddClass hc hv S A) =
      Polynomial.C (bddClass hc hv S A) * Polynomial.X ^ k := by
  change Algebra.GrothendieckAddGroup.liftRingHom _
      (Algebra.GrothendieckAddGroup.of (bddPositiveClass hc hv S A)) = _
  rw [Algebra.GrothendieckAddGroup.liftRingHom_apply_of]
  exact PositiveGrothendieck.lift_of (bddSemiringPresentation hc hv S)
    (coactionInvariant hc hv S) ⟨k, A⟩

private theorem eval_one_coaction (x : BddRing hc hv S) :
    (coaction hc hv S x).eval 1 = x := by
  have hcomp :
      (Polynomial.evalRingHom (1 : BddRing hc hv S)).comp (coaction hc hv S) =
        RingHom.id (BddRing hc hv S) := by
    apply Algebra.GrothendieckAddGroup.ringHom_ext
    have hpos :
        ((Polynomial.evalRingHom (1 : BddRing hc hv S)).comp (coaction hc hv S)).comp
            Algebra.GrothendieckAddGroup.ofRingHom =
          (RingHom.id (BddRing hc hv S)).comp Algebra.GrothendieckAddGroup.ofRingHom := by
      apply PositiveGrothendieck.hom_ext
      rintro ⟨k, A⟩
      change (coaction hc hv S (bddClass hc hv S A)).eval 1 = bddClass hc hv S A
      rw [coaction_bddClass, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, one_pow, mul_one]
    intro a
    exact DFunLike.congr_fun hpos a
  exact DFunLike.congr_fun hcomp x

private theorem coaction_of_mem_piece {k : ℕ} {x : BddRing hc hv S}
    (hx : x ∈ piece hc hv S k) :
    coaction hc hv S x = Polynomial.C x * Polynomial.X ^ k := by
  refine piece_induction hc hv S
    (P := fun x => coaction hc hv S x = Polynomial.C x * Polynomial.X ^ k) ?_ ?_ ?_ ?_ hx
  · rw [map_zero, map_zero, zero_mul]
  · intro A
    exact coaction_bddClass hc hv S A
  · intro x₁ x₂ hx₁ hx₂
    rw [map_add, hx₁, hx₂, map_add, add_mul]
  · intro x₁ hx₁
    rw [map_neg, hx₁, map_neg, neg_mul]

private theorem coaction_coeff_mem_piece (x : BddRing hc hv S) (k : ℕ) :
    (coaction hc hv S x).coeff k ∈ piece hc hv S k := by
  let T : Subring (BddRing hc hv S) :=
    { carrier := {y | ∀ n : ℕ, (coaction hc hv S y).coeff n ∈ piece hc hv S n}
      one_mem' := fun n => by
        rw [map_one, Polynomial.coeff_one]
        split_ifs with h
        · subst h
          exact one_mem_piece hc hv S
        · exact zero_mem _
      mul_mem' := fun {y z} hy hz n => by
        rw [map_mul, Polynomial.coeff_mul]
        refine sum_mem fun p hp => ?_
        have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← hsum]
        exact mul_mem_piece hc hv S (hy p.1) (hz p.2)
      zero_mem' := fun n => by
        rw [map_zero, Polynomial.coeff_zero]
        exact zero_mem _
      add_mem' := fun {y z} hy hz n => by
        rw [map_add, Polynomial.coeff_add]
        exact add_mem (hy n) (hz n)
      neg_mem' := fun {y} hy n => by
        rw [map_neg, Polynomial.coeff_neg]
        exact neg_mem (hy n) }
  have htop : T = ⊤ := by
    apply subring_eq_top_of_bddClass hc hv S
    intro m A n
    rw [coaction_bddClass, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      exact bddClass_mem_piece hc hv S A
    · exact zero_mem _
  have hx : x ∈ T := htop.symm ▸ trivial
  exact hx k

private def decomposeFun (x : BddRing hc hv S) : ⨁ k, piece hc hv S k :=
  ∑ k ∈ (coaction hc hv S x).support,
    DirectSum.of (fun k => piece hc hv S k) k
      ⟨(coaction hc hv S x).coeff k, coaction_coeff_mem_piece hc hv S x k⟩

private theorem decomposeFun_apply (x : BddRing hc hv S) (k : ℕ) :
    ((decomposeFun hc hv S x k : piece hc hv S k) : BddRing hc hv S) =
      (coaction hc hv S x).coeff k := by
  unfold decomposeFun
  rw [DFinsupp.finsetSum_apply, Submodule.coe_sum]
  by_cases hk : k ∈ (coaction hc hv S x).support
  · rw [Finset.sum_eq_single k]
    · rw [DirectSum.of_eq_same]
    · intro j _ hjk
      rw [DirectSum.of_eq_of_ne _ _ _ hjk.symm, ZeroMemClass.coe_zero]
    · intro hnot
      exact (hnot hk).elim
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.notMem_support_iff.mp hk).symm
    · intro j hj
      have hjk : k ≠ j := fun h => hk (h ▸ hj)
      rw [DirectSum.of_eq_of_ne _ _ _ hjk, ZeroMemClass.coe_zero]

private def decomposeHom : BddRing hc hv S →+ ⨁ k, piece hc hv S k where
  toFun := decomposeFun hc hv S
  map_zero' := by
    ext k
    change ((decomposeFun hc hv S 0 k : piece hc hv S k) : BddRing hc hv S) = 0
    rw [decomposeFun_apply, map_zero, Polynomial.coeff_zero]
  map_add' x y := by
    ext k
    change ((decomposeFun hc hv S (x + y) k : piece hc hv S k) : BddRing hc hv S) =
      ((decomposeFun hc hv S x k : piece hc hv S k) : BddRing hc hv S) +
        ((decomposeFun hc hv S y k : piece hc hv S k) : BddRing hc hv S)
    rw [decomposeFun_apply, decomposeFun_apply, decomposeFun_apply, map_add,
      Polynomial.coeff_add]

private theorem decomposeHom_left_inv :
    (DirectSum.coeAddMonoidHom (piece hc hv S)).comp (decomposeHom hc hv S) =
      AddMonoidHom.id (BddRing hc hv S) := by
  ext x
  change DirectSum.coeAddMonoidHom (piece hc hv S) (decomposeFun hc hv S x) = x
  unfold decomposeFun
  rw [map_sum]
  have hsum :
      ∑ k ∈ (coaction hc hv S x).support,
          DirectSum.coeAddMonoidHom (piece hc hv S)
            (DirectSum.of (fun k => piece hc hv S k) k
              ⟨(coaction hc hv S x).coeff k, coaction_coeff_mem_piece hc hv S x k⟩) =
        ∑ k ∈ (coaction hc hv S x).support, (coaction hc hv S x).coeff k * 1 ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [DirectSum.coeAddMonoidHom_of, one_pow, mul_one]
  have heval :
      ∑ k ∈ (coaction hc hv S x).support, (coaction hc hv S x).coeff k * 1 ^ k = x := by
    rw [← Polynomial.sum_def (coaction hc hv S x) (fun k a => a * 1 ^ k),
      ← Polynomial.eval_eq_sum]
    exact eval_one_coaction hc hv S x
  exact hsum.trans heval

private theorem decomposeHom_right_inv :
    (decomposeHom hc hv S).comp (DirectSum.coeAddMonoidHom (piece hc hv S)) =
      AddMonoidHom.id (⨁ k, piece hc hv S k) := by
  apply DirectSum.addHom_ext
  intro m y
  ext k
  change ((decomposeFun hc hv S
      (DirectSum.coeAddMonoidHom (piece hc hv S)
        (DirectSum.of (fun k => piece hc hv S k) m y)) k :
      piece hc hv S k) : BddRing hc hv S) =
    ((DirectSum.of (fun k => piece hc hv S k) m y k :
      piece hc hv S k) : BddRing hc hv S)
  rw [DirectSum.coeAddMonoidHom_of, decomposeFun_apply,
    coaction_of_mem_piece hc hv S y.2, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    rw [DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ h, ZeroMemClass.coe_zero]

/-- **Definition 5.1.** `K^bdd μVF[*]` is a graded commutative ring with degree-`k` piece
`piece hc hv S k` (identified with `K^bdd μVF[k]` via `pieceEquivBddK` and
`bddRingDirectSumEquiv` below). -/
instance gradedRing : GradedRing (piece hc hv S) where
  one_mem := one_mem_piece hc hv S
  mul_mem := fun {_ _ _ _} hx hy => mul_mem_piece hc hv S hx hy
  decompose' := decomposeHom hc hv S
  left_inv := DFunLike.congr_fun (decomposeHom_left_inv hc hv S)
  right_inv := DFunLike.congr_fun (decomposeHom_right_inv hc hv S)

/-! ### Identification with the direct sum `⨁ k, K^bdd μVF[k]` -/

section DirectSumIdentification

open SpecialTransformations.DefinableGeometry SpecialTransformations.Section9

private def vfReindexMap (P : Set M) {n m : ℕ} (e : Fin m → Fin n) :
    Map (DefSet.univ (rawVFSpace (M := M) n) P) (DefSet.univ (rawVFSpace (M := M) m) P) := by
  let Sp := rawVFSpace (M := M) n
  let F (z : Sp.Index → M) : Fin m → M := fun i => z (e i)
  have hcode (c : Sp.domain) : vfValues ((Sp.decode c) ∘ e) = F c.val := by
    have h := vfValues_decode (M := M) (n := n) c
    funext i
    simpa only [Sp, vfValues, F, Function.comp_apply] using congrFun h (e i)
  refine Map.ofCodes _ (fun a => a ∘ e) F ?_ (fun c => ⟨(Sp.decode c) ∘ e, hcode c⟩) ?_
  · intro i
    exact Set.DefinableFun.proj LRV
  · intro c
    apply vfValues_injective
    exact (vfValues_decode _).trans (hcode c).symm

private def rvReindexMap (P : Set M) {r s : ℕ} (e : Fin s → Fin r) :
    Map (DefSet.univ (rawRVSpace (M := M) r) P) (DefSet.univ (rawRVSpace (M := M) s) P) := by
  let Sp := rawRVSpace (M := M) r
  let F (z : Sp.Index → M) : Fin s → M := fun i => z (e i)
  have hcode (c : Sp.domain) : rvValues ((Sp.decode c) ∘ e) = F c.val := by
    have h := rvValues_decode (M := M) (n := r) c
    funext i
    simpa only [Sp, rvValues, F, Function.comp_apply] using congrFun h (e i)
  refine Map.ofCodes _ (fun t => t ∘ e) F ?_ (fun c => ⟨(Sp.decode c) ∘ e, hcode c⟩) ?_
  · intro i
    exact Set.DefinableFun.proj LRV
  · intro c
    apply rvValues_injective
    exact (rvValues_decode _).trans (hcode c).symm

private def mixedReindexMap (P : Set M) {n m r s : ℕ} (eVF : Fin m → Fin n) (eRV : Fin s → Fin r) :
    Map (DefSet.univ (rawMixedSpace (M := M) n r) P)
      (DefSet.univ (rawMixedSpace (M := M) m s) P) :=
  Map.prodUnivMap (vfReindexMap P eVF) (rvReindexMap P eRV)

private theorem bddIso_of_reindex {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (U : BddObj hc S m₁) (V : BddObj hc S m₂)
    (eVF : Fin m₂ ≃ Fin m₁) (eRV : Fin V.1.arity ≃ Fin U.1.arity)
    (hdom : ∀ a t, (a, t) ∈ U.1.domain.carrier ↔ (a ∘ eVF, t ∘ eRV) ∈ V.1.domain.carrier)
    (hform : ∀ (p : U.1.domain),
      gammaGroundFormValue U.1.form p =
        gammaGroundFormValue V.1.form
          ⟨(p.val.1 ∘ eVF, p.val.2 ∘ eRV), (hdom p.val.1 p.val.2).mp p.property⟩) :
    BddIso hc hv S (hm ▸ U) V := by
  subst hm
  let fMap : GammaGroundMap U.1.domain V.1.domain :=
    GammaGroundMap.ofGlobal U.1.domain V.1.domain
      (mixedReindexMap S.toGammaGroundContext.base.real eVF eRV)
      (fun p => (hdom p.val.1 p.val.2).mp p.property)
  have hfBij : Function.Bijective fMap := by
    constructor
    · intro p q hpq
      have h1 : p.val.1 ∘ eVF = q.val.1 ∘ eVF :=
        congrArg (fun z : V.1.domain => z.val.1) hpq
      have h2 : p.val.2 ∘ eRV = q.val.2 ∘ eRV :=
        congrArg (fun z : V.1.domain => z.val.2) hpq
      refine Subtype.ext (Prod.ext ?_ ?_)
      · funext i
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h1 (eVF.symm i)
      · funext i
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h2 (eRV.symm i)
    · intro q
      have hmem : (q.val.1 ∘ eVF.symm, q.val.2 ∘ eRV.symm) ∈ U.1.domain.carrier :=
        (hdom _ _).mpr (by
          simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
            (show (q.val.1, q.val.2) ∈ V.1.domain.carrier from q.property))
      refine ⟨⟨(q.val.1 ∘ eVF.symm, q.val.2 ∘ eRV.symm), hmem⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · funext i
        change q.val.1 (eVF.symm (eVF i)) = q.val.1 i
        rw [Equiv.symm_apply_apply]
      · funext i
        change q.val.2 (eRV.symm (eRV i)) = q.val.2 i
        rw [Equiv.symm_apply_apply]
  let fBij : GammaGroundBijection U.1.domain V.1.domain := ⟨fMap, hfBij⟩
  cases m₁ with
  | zero =>
    exact ⟨⟨fBij, fun p => hform p⟩⟩
  | succ k =>
    refine ⟨gammaPositiveMeasuredHomOfBijection
      S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
      S.toGammaGroundContext.small_real hv fBij (fun p hp => ?_)⟩
    obtain ⟨_, _, ⟨ρ, hρ⟩, _⟩ := gammaGround_differentiable_of_independent
      S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
      S.toGammaGroundContext.small_real hv fBij.map p hp
    let L : (Fin (k + 1) → VF M) →ₗ[VF M] (Fin (k + 1) → VF M) :=
      { toFun := fun x => x ∘ eVF
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hchart : IsVFChartAt fBij.map p L :=
      ⟨ρ, fun x hx => ⟨(hρ x hx).1, rfl⟩⟩
    have hder : HasVFDerivativeAt L p.val.1 L := by
      simpa only [add_zero] using hasVFDerivativeAt_affine L 0 p.val.1
    have hmat : LinearMap.toMatrix' L =
        (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (VF M)).submatrix eVF id := by
      ext i j
      simp [L, LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    have hdet : (LinearMap.toMatrix' L).det = ((Equiv.Perm.sign eVF : ℤ) : VF M) := by
      rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one]
    have hval : Values.vfValueHom (LinearMap.toMatrix' L).det = 1 := by
      rw [hdet]
      rcases Int.units_eq_one_or (Equiv.Perm.sign eVF) with h | h
      · rw [h]
        simp only [Units.val_one, Int.cast_one]
        exact map_one Values.vfValueHom
      · rw [h]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        exact (vfValue_neg (1 : VF M)).trans (map_one Values.vfValueHom)
    refine ⟨(LinearMap.toMatrix' L).det, ⟨L, hchart, hder.hasJacobianAt⟩, ?_⟩
    rw [hval, mul_one]
    exact congrArg Subtype.val (hform p)

private theorem bddIso_of_empty_domain {k : ℕ} (U V : BddObj hc S k)
    (hU : U.1.domain.carrier = ∅) (hV : V.1.domain.carrier = ∅) :
    BddIso hc hv S U V := by
  let fMap : GammaGroundMap U.1.domain V.1.domain :=
    { toFun := fun p => False.elim (by rw [hU] at p; exact p.property)
      graph_definable := by
        apply (GammaGroundDefSet.empty hc S.toGammaGroundContext.base
          ((rawMixedSpace (M := M) k U.1.arity).prod (rawMixedSpace k V.1.arity))).definable.congr
        intro z
        constructor
        · intro hz
          exact False.elim hz
        · rintro ⟨a, _, _⟩
          rw [hU] at a
          exact False.elim a.property }
  have hfBij : Function.Bijective fMap :=
    ⟨fun a => False.elim (by rw [hU] at a; exact a.property),
      fun b => False.elim (by rw [hV] at b; exact b.property)⟩
  let fBij : GammaGroundBijection U.1.domain V.1.domain := ⟨fMap, hfBij⟩
  cases k with
  | zero =>
    exact ⟨⟨fBij, fun p => False.elim (by rw [hU] at p; exact p.property)⟩⟩
  | succ k =>
    exact ⟨gammaPositiveMeasuredHomOfBijection
      S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
      S.toGammaGroundContext.small_real hv fBij
      (fun p => False.elim (by rw [hU] at p; exact p.property))⟩

omit [CharZero (VF M)] in
private theorem productLeft_val {k l : ℕ} (U : Obj hc S k) (V : Obj hc S l)
    (p : (U.product V).domain) :
    (gammaGroundMeasuredVFProductLeft U V p).val =
      (p.val.1 ∘ Fin.castAdd l, p.val.2 ∘ Fin.castAdd V.arity) := by
  let z := gammaGroundMixedUnpack U.domain V.domain p
  have hz : (gammaGroundMixedPack U.domain V.domain).toImage z = p :=
    (gammaGroundMixedPack U.domain V.domain).toImage.apply_inverse
      ((gammaGroundMixedPack U.domain V.domain).toImage_bijective
        (gammaGroundMixedPack_injective U.domain V.domain)) p
  have h1 : vfAppend z.val.1.1 z.val.2.1 = p.val.1 :=
    congrArg (fun q : (U.product V).domain => q.val.1) hz
  have h2 : rvAppend z.val.1.2 z.val.2.2 = p.val.2 :=
    congrArg (fun q : (U.product V).domain => q.val.2) hz
  refine Prod.ext ?_ ?_
  · funext i
    change z.val.1.1 i = p.val.1 (Fin.castAdd l i)
    simpa only [vfAppend, Fin.append_left] using congrFun h1 (Fin.castAdd l i)
  · funext i
    change z.val.1.2 i = p.val.2 (Fin.castAdd V.arity i)
    simpa only [rvAppend, Fin.append_left] using congrFun h2 (Fin.castAdd V.arity i)

omit [CharZero (VF M)] in
private theorem productRight_val {k l : ℕ} (U : Obj hc S k) (V : Obj hc S l)
    (p : (U.product V).domain) :
    (gammaGroundMeasuredVFProductRight U V p).val =
      (p.val.1 ∘ Fin.natAdd k, p.val.2 ∘ Fin.natAdd U.arity) := by
  let z := gammaGroundMixedUnpack U.domain V.domain p
  have hz : (gammaGroundMixedPack U.domain V.domain).toImage z = p :=
    (gammaGroundMixedPack U.domain V.domain).toImage.apply_inverse
      ((gammaGroundMixedPack U.domain V.domain).toImage_bijective
        (gammaGroundMixedPack_injective U.domain V.domain)) p
  have h1 : vfAppend z.val.1.1 z.val.2.1 = p.val.1 :=
    congrArg (fun q : (U.product V).domain => q.val.1) hz
  have h2 : rvAppend z.val.1.2 z.val.2.2 = p.val.2 :=
    congrArg (fun q : (U.product V).domain => q.val.2) hz
  refine Prod.ext ?_ ?_
  · funext i
    change z.val.2.1 i = p.val.1 (Fin.natAdd k i)
    simpa only [vfAppend, Fin.append_right] using congrFun h1 (Fin.natAdd k i)
  · funext i
    change z.val.2.2 i = p.val.2 (Fin.natAdd U.arity i)
    simpa only [rvAppend, Fin.append_right] using congrFun h2 (Fin.natAdd U.arity i)

private theorem bddIso_refl {k : ℕ} (A : BddObj hc S k) : BddIso hc hv S A A :=
  ⟨(gammaGroundMeasuredVFGroupoid S.toGammaGroundContext.uncountable.le
    S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv k).id A.1⟩

private theorem bddIso_product {k l : ℕ} {A A' : BddObj hc S k} {B B' : BddObj hc S l}
    (hA : BddIso hc hv S A A') (hB : BddIso hc hv S B B') :
    BddIso hc hv S (bddProduct hc S A B) (bddProduct hc S A' B') :=
  ⟨gammaMeasuredVFProductHom S.toGammaGroundContext.uncountable.le
    S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv hA.some hB.some⟩

private theorem bddIso_empty_product (k : ℕ) {l : ℕ} (B : BddObj hc S l) :
    BddIso hc hv S (bddProduct hc S (bddEmpty hc S k) B) (bddEmpty hc S (k + l)) := by
  apply bddIso_of_empty_domain hc hv S
  · apply Set.eq_empty_of_forall_notMem
    intro p hp
    exact ((mem_gammaGroundMixedProductDomain _ _ p).mp hp).1
  · rfl

private theorem bddIso_product_empty {k : ℕ} (A : BddObj hc S k) (l : ℕ) :
    BddIso hc hv S (bddProduct hc S A (bddEmpty hc S l)) (bddEmpty hc S (k + l)) := by
  apply bddIso_of_empty_domain hc hv S
  · apply Set.eq_empty_of_forall_notMem
    intro p hp
    exact ((mem_gammaGroundMixedProductDomain _ _ p).mp hp).2
  · rfl

private def finAddComm (a b : ℕ) : Fin (b + a) ≃ Fin (a + b) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin b) (Fin a))).trans finSumFinEquiv

private theorem finAddComm_castAdd (a b : ℕ) (j : Fin b) :
    finAddComm a b (Fin.castAdd a j) = Fin.natAdd a j := by
  simp [finAddComm]

private theorem finAddComm_natAdd (a b : ℕ) (i : Fin a) :
    finAddComm a b (Fin.natAdd b i) = Fin.castAdd b i := by
  simp [finAddComm]

private theorem bddIso_comm {k l : ℕ} (A : BddObj hc S k) (B : BddObj hc S l) :
    BddIso hc hv S (Nat.add_comm k l ▸ bddProduct hc S A B) (bddProduct hc S B A) := by
  let eVF := finAddComm k l
  let eRV := finAddComm A.1.arity B.1.arity
  have hcastVF (a : Fin (k + l) → VF M) : (a ∘ eVF) ∘ Fin.castAdd k = a ∘ Fin.natAdd k := by
    funext j; simp only [Function.comp_apply, eVF, finAddComm_castAdd]
  have hnatVF (a : Fin (k + l) → VF M) : (a ∘ eVF) ∘ Fin.natAdd l = a ∘ Fin.castAdd l := by
    funext i; simp only [Function.comp_apply, eVF, finAddComm_natAdd]
  have hcastRV (t : Fin (A.1.arity + B.1.arity) → CanonicalRV.RVSort M) :
      (t ∘ eRV) ∘ Fin.castAdd A.1.arity = t ∘ Fin.natAdd A.1.arity := by
    funext j; simp only [Function.comp_apply, eRV, finAddComm_castAdd]
  have hnatRV (t : Fin (A.1.arity + B.1.arity) → CanonicalRV.RVSort M) :
      (t ∘ eRV) ∘ Fin.natAdd B.1.arity = t ∘ Fin.castAdd B.1.arity := by
    funext i; simp only [Function.comp_apply, eRV, finAddComm_natAdd]
  refine bddIso_of_reindex hc hv S (Nat.add_comm k l) (bddProduct hc S A B) (bddProduct hc S B A)
    eVF eRV ?_ ?_
  · intro a t
    change (a, t) ∈ (gammaGroundMixedProductDomain A.1.domain B.1.domain).carrier ↔
      (a ∘ eVF, t ∘ eRV) ∈ (gammaGroundMixedProductDomain B.1.domain A.1.domain).carrier
    rw [mem_gammaGroundMixedProductDomain, mem_gammaGroundMixedProductDomain,
      hcastVF, hnatVF, hcastRV, hnatRV, and_comm]
  · intro p
    change gammaGroundFormValue (A.1.product B.1).form p =
      gammaGroundFormValue (B.1.product A.1).form ⟨(p.val.1 ∘ eVF, p.val.2 ∘ eRV), _⟩
    rw [GammaGroundMeasuredVFData.product_form, GammaGroundMeasuredVFData.product_form, mul_comm]
    congr 1
    · congr 1
      apply Subtype.ext
      rw [productRight_val, productLeft_val]
      exact Prod.ext (hcastVF p.val.1).symm (hcastRV p.val.2).symm
    · congr 1
      apply Subtype.ext
      rw [productLeft_val, productRight_val]
      exact Prod.ext (hnatVF p.val.1).symm (hnatRV p.val.2).symm

private def finAddAssoc (a b c : ℕ) : Fin (a + (b + c)) ≃ Fin ((a + b) + c) :=
  finCongr (Nat.add_assoc a b c).symm

private theorem finAddAssoc_left (a b c : ℕ) (i : Fin a) :
    finAddAssoc a b c (Fin.castAdd (b + c) i) = Fin.castAdd c (Fin.castAdd b i) :=
  Fin.ext (by simp [finAddAssoc])

private theorem finAddAssoc_mid (a b c : ℕ) (j : Fin b) :
    finAddAssoc a b c (Fin.natAdd a (Fin.castAdd c j)) = Fin.castAdd c (Fin.natAdd a j) :=
  Fin.ext (by simp [finAddAssoc])

private theorem finAddAssoc_right (a b c : ℕ) (w : Fin c) :
    finAddAssoc a b c (Fin.natAdd a (Fin.natAdd b w)) = Fin.natAdd (a + b) w :=
  Fin.ext (by simp [finAddAssoc, Nat.add_assoc])

private theorem bddIso_assoc {k l m : ℕ}
    (A : BddObj hc S k) (B : BddObj hc S l) (C : BddObj hc S m) :
    BddIso hc hv S
      (Nat.add_assoc k l m ▸ bddProduct hc S (bddProduct hc S A B) C)
      (bddProduct hc S A (bddProduct hc S B C)) := by
  let eVF := finAddAssoc k l m
  let eRV := finAddAssoc A.1.arity B.1.arity C.1.arity
  have h1VF (a : Fin ((k + l) + m) → VF M) :
      (a ∘ eVF) ∘ Fin.castAdd (l + m) = (a ∘ Fin.castAdd m) ∘ Fin.castAdd l := by
    funext i; simp only [Function.comp_apply, eVF, finAddAssoc_left]
  have h2VF (a : Fin ((k + l) + m) → VF M) :
      ((a ∘ eVF) ∘ Fin.natAdd k) ∘ Fin.castAdd m = (a ∘ Fin.castAdd m) ∘ Fin.natAdd k := by
    funext j; simp only [Function.comp_apply, eVF, finAddAssoc_mid]
  have h3VF (a : Fin ((k + l) + m) → VF M) :
      ((a ∘ eVF) ∘ Fin.natAdd k) ∘ Fin.natAdd l = a ∘ Fin.natAdd (k + l) := by
    funext w; simp only [Function.comp_apply, eVF, finAddAssoc_right]
  have h1RV (t : Fin ((A.1.arity + B.1.arity) + C.1.arity) → CanonicalRV.RVSort M) :
      (t ∘ eRV) ∘ Fin.castAdd (B.1.arity + C.1.arity) =
        (t ∘ Fin.castAdd C.1.arity) ∘ Fin.castAdd B.1.arity := by
    funext i; simp only [Function.comp_apply, eRV, finAddAssoc_left]
  have h2RV (t : Fin ((A.1.arity + B.1.arity) + C.1.arity) → CanonicalRV.RVSort M) :
      ((t ∘ eRV) ∘ Fin.natAdd A.1.arity) ∘ Fin.castAdd C.1.arity =
        (t ∘ Fin.castAdd C.1.arity) ∘ Fin.natAdd A.1.arity := by
    funext j; simp only [Function.comp_apply, eRV, finAddAssoc_mid]
  have h3RV (t : Fin ((A.1.arity + B.1.arity) + C.1.arity) → CanonicalRV.RVSort M) :
      ((t ∘ eRV) ∘ Fin.natAdd A.1.arity) ∘ Fin.natAdd B.1.arity =
        t ∘ Fin.natAdd (A.1.arity + B.1.arity) := by
    funext w; simp only [Function.comp_apply, eRV, finAddAssoc_right]
  refine bddIso_of_reindex hc hv S (Nat.add_assoc k l m)
    (bddProduct hc S (bddProduct hc S A B) C)
    (bddProduct hc S A (bddProduct hc S B C)) eVF eRV ?_ ?_
  · intro a t
    change (a, t) ∈
        (gammaGroundMixedProductDomain (gammaGroundMixedProductDomain A.1.domain B.1.domain)
          C.1.domain).carrier ↔
      (a ∘ eVF, t ∘ eRV) ∈
        (gammaGroundMixedProductDomain A.1.domain
          (gammaGroundMixedProductDomain B.1.domain C.1.domain)).carrier
    rw [mem_gammaGroundMixedProductDomain, mem_gammaGroundMixedProductDomain,
      mem_gammaGroundMixedProductDomain, mem_gammaGroundMixedProductDomain,
      h1VF, h2VF, h3VF, h1RV, h2RV, h3RV, and_assoc]
  · intro p
    let q : (A.1.product (B.1.product C.1)).domain :=
      ⟨(p.val.1 ∘ eVF, p.val.2 ∘ eRV), by
        have hp := p.property
        change (p.val.1, p.val.2) ∈
          (gammaGroundMixedProductDomain (gammaGroundMixedProductDomain A.1.domain B.1.domain)
            C.1.domain).carrier at hp
        rw [mem_gammaGroundMixedProductDomain, mem_gammaGroundMixedProductDomain] at hp
        change (p.val.1 ∘ eVF, p.val.2 ∘ eRV) ∈
          (gammaGroundMixedProductDomain A.1.domain
            (gammaGroundMixedProductDomain B.1.domain C.1.domain)).carrier
        rw [mem_gammaGroundMixedProductDomain, mem_gammaGroundMixedProductDomain,
          h1VF, h2VF, h3VF, h1RV, h2RV, h3RV]
        exact ⟨hp.1.1, hp.1.2, hp.2⟩⟩
    change gammaGroundFormValue ((A.1.product B.1).product C.1).form p =
      gammaGroundFormValue (A.1.product (B.1.product C.1)).form q
    rw [GammaGroundMeasuredVFData.product_form, GammaGroundMeasuredVFData.product_form,
      GammaGroundMeasuredVFData.product_form, GammaGroundMeasuredVFData.product_form, mul_assoc]
    congr 1
    · congr 1
      apply Subtype.ext
      rw [productLeft_val hc S A.1 B.1, productLeft_val hc S (A.1.product B.1) C.1,
        productLeft_val hc S A.1 (B.1.product C.1)]
      exact Prod.ext (h1VF p.val.1).symm (h1RV p.val.2).symm
    · congr 1
      · congr 1
        apply Subtype.ext
        rw [productRight_val hc S A.1 B.1, productLeft_val hc S (A.1.product B.1) C.1,
          productLeft_val hc S B.1 C.1, productRight_val hc S A.1 (B.1.product C.1)]
        exact Prod.ext (h2VF p.val.1).symm (h2RV p.val.2).symm
      · congr 1
        apply Subtype.ext
        rw [productRight_val hc S (A.1.product B.1) C.1,
          productRight_val hc S B.1 C.1, productRight_val hc S A.1 (B.1.product C.1)]
        exact Prod.ext (h3VF p.val.1).symm (h3RV p.val.2).symm

private def finZeroAdd (a : ℕ) : Fin a ≃ Fin (0 + a) :=
  finCongr (Nat.zero_add a).symm

private theorem finZeroAdd_eq_natAdd (a : ℕ) (i : Fin a) :
    finZeroAdd a i = Fin.natAdd 0 i :=
  Fin.ext (by simp [finZeroAdd])

private theorem bddIso_leftUnit {k : ℕ} (A : BddObj hc S k) :
    BddIso hc hv S (Nat.zero_add k ▸ bddProduct hc S (bddUnit hc S) A) A := by
  let eVF := finZeroAdd k
  let eRV := finZeroAdd A.1.arity
  have hVF (a : Fin (0 + k) → VF M) : a ∘ eVF = a ∘ Fin.natAdd 0 := by
    funext i; simp only [Function.comp_apply, eVF, finZeroAdd_eq_natAdd]
  have hRV (t : Fin (0 + A.1.arity) → CanonicalRV.RVSort M) : t ∘ eRV = t ∘ Fin.natAdd 0 := by
    funext i; simp only [Function.comp_apply, eRV, finZeroAdd_eq_natAdd]
  refine bddIso_of_reindex hc hv S (Nat.zero_add k)
    (bddProduct hc S (bddUnit hc S) A) A eVF eRV ?_ ?_
  · intro a t
    change (a, t) ∈ (gammaGroundMixedProductDomain (bddUnit hc S).1.domain A.1.domain).carrier ↔
      (a ∘ eVF, t ∘ eRV) ∈ A.1.domain.carrier
    rw [mem_gammaGroundMixedProductDomain, hVF, hRV]
    exact ⟨fun h => h.2, fun h => ⟨Set.mem_univ _, h⟩⟩
  · intro p
    change gammaGroundFormValue ((bddUnit hc S).1.product A.1).form p =
      gammaGroundFormValue A.1.form ⟨(p.val.1 ∘ eVF, p.val.2 ∘ eRV), _⟩
    rw [GammaGroundMeasuredVFData.product_form]
    change gammaGroundFormValue (gammaGroundOneForm _) _ * _ = _
    rw [gammaGroundOneForm_value, one_mul]
    congr 1
    apply Subtype.ext
    rw [productRight_val]
    exact Prod.ext (hVF p.val.1).symm (hRV p.val.2).symm

private theorem bddIso_rightUnit {k : ℕ} (A : BddObj hc S k) :
    BddIso hc hv S (bddProduct hc S A (bddUnit hc S)) A := by
  have hcastVF (a : Fin (k + 0) → VF M) : a ∘ Fin.castAdd 0 = a := by
    funext i; exact congrArg a (Fin.ext rfl)
  have hcastRV (t : Fin (A.1.arity + 0) → CanonicalRV.RVSort M) : t ∘ Fin.castAdd 0 = t := by
    funext i; exact congrArg t (Fin.ext rfl)
  refine bddIso_of_reindex hc hv S rfl
    (bddProduct hc S A (bddUnit hc S)) A (Equiv.refl _) (Equiv.refl _) ?_ ?_
  · intro a t
    change (a, t) ∈ (gammaGroundMixedProductDomain A.1.domain (bddUnit hc S).1.domain).carrier ↔
      (a, t) ∈ A.1.domain.carrier
    rw [mem_gammaGroundMixedProductDomain]
    change (a ∘ Fin.castAdd 0, t ∘ Fin.castAdd 0) ∈ A.1.domain.carrier ∧
        (a ∘ Fin.natAdd k, t ∘ Fin.natAdd A.1.arity) ∈ (bddUnit hc S).1.domain.carrier ↔
      (a, t) ∈ A.1.domain.carrier
    rw [hcastVF, hcastRV]
    exact ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩
  · intro p
    dsimp only [bddProduct]
    rw [GammaGroundMeasuredVFData.product_form]
    change _ * gammaGroundFormValue (gammaGroundOneForm _) _ = _
    rw [gammaGroundOneForm_value, mul_one]
    congr 1
    apply Subtype.ext
    rw [productLeft_val]
    change (p.val.1 ∘ Fin.castAdd 0, p.val.2 ∘ Fin.castAdd 0) = (p.val.1, p.val.2)
    rw [hcastVF, hcastRV]

private theorem bddPlusClass_iso {k : ℕ} {A B : BddObj hc S k} (h : BddIso hc hv S A B) :
    bddPlusClass hc hv S A = bddPlusClass hc hv S B :=
  positiveClass_iso (bddPresentation hc hv S k) h

private theorem bddPlusClass_empty (k : ℕ) :
    bddPlusClass hc hv S (bddEmpty hc S k) = 0 :=
  positiveClass_empty (bddPresentation hc hv S k)

private theorem bddPlusClass_scissor {k : ℕ} {A B D E : BddObj hc S k}
    (h : BddScissor hc S A B D E) :
    bddPlusClass hc hv S A + bddPlusClass hc hv S B =
      bddPlusClass hc hv S D + bddPlusClass hc hv S E :=
  positiveClass_scissor (bddPresentation hc hv S k) h

private theorem bddPlusClass_product_scissor_left {k l : ℕ}
    {A B D E : BddObj hc S k} (h : BddScissor hc S A B D E) (V : BddObj hc S l) :
    bddPlusClass hc hv S (bddProduct hc S A V) + bddPlusClass hc hv S (bddProduct hc S B V) =
      bddPlusClass hc hv S (bddProduct hc S D V) + bddPlusClass hc hv S (bddProduct hc S E V) := by
  rcases h with ⟨U, X, hX, hA, hB, hD, hE⟩
  let UV : BddObj hc S (k + l) := bddProduct hc S D V
  let X' : GammaGroundDefSet hc S.toGammaGroundContext.base
      (rawMixedSpace (M := M) (k + l) (D.1.arity + V.1.arity)) :=
    gammaGroundMixedProductDomain (hD ▸ X) V.1.domain
  have hX' : X'.carrier ⊆ UV.1.domain.carrier := by
    intro p hp
    have hp' := (mem_gammaGroundMixedProductDomain _ _ p).mp hp
    exact (mem_gammaGroundMixedProductDomain _ _ p).mpr
      ⟨by cases hD; exact hX hp'.1, hp'.2⟩
  let P₁ : BddObj hc S (k + l) :=
    ⟨UV.1.restrict X' hX', isBounded_restrict hc S UV.2 X' hX'⟩
  let P₂ : BddObj hc S (k + l) :=
    ⟨UV.1.restrict (UV.1.domain.sdiff X') (fun _ hx => hx.1),
      isBounded_restrict hc S UV.2 (UV.1.domain.sdiff X') (fun _ hx => hx.1)⟩
  have hAP₁ : BddIso hc hv S (bddProduct hc S A V) P₁ := by
    cases A with
    | mk A₁ hA₁ =>
      cases D with
      | mk D₁ hD₁ =>
        dsimp only at hA hD
        subst hD
        subst hA
        refine bddIso_of_reindex hc hv S rfl _ _ (Equiv.refl _) (Equiv.refl _)
          (fun a t => Iff.rfl) (fun p => ?_)
        dsimp only [bddProduct]
        rw [GammaGroundMeasuredVFData.product_form]
        change _ = gammaGroundFormValue (D₁.product V.1).form ⟨p.val, hX' p.property⟩
        rw [GammaGroundMeasuredVFData.product_form]
        congr 1
        · change gammaGroundFormValue D₁.form
              ⟨(gammaGroundMeasuredVFProductLeft (D₁.restrict X hX) V.1 p).val,
                hX (gammaGroundMeasuredVFProductLeft (D₁.restrict X hX) V.1 p).property⟩ = _
          congr 1
          apply Subtype.ext
          rw [productLeft_val, productLeft_val]
        · congr 1
          apply Subtype.ext
          rw [productRight_val, productRight_val]
          rfl
  have hBP₂ : BddIso hc hv S (bddProduct hc S B V) P₂ := by
    cases B with
    | mk B₁ hB₁ =>
      cases D with
      | mk D₁ hD₁ =>
        dsimp only at hB hD
        subst hD
        subst hB
        refine bddIso_of_reindex hc hv S rfl _ _ (Equiv.refl _) (Equiv.refl _) ?_ ?_
        · intro a t
          change (a, t) ∈ (gammaGroundMixedProductDomain (D₁.domain.sdiff X) V.1.domain).carrier ↔
            (a, t) ∈ (UV.1.domain.sdiff X').carrier
          rw [mem_gammaGroundMixedProductDomain]
          change ((a ∘ Fin.castAdd l, t ∘ Fin.castAdd V.1.arity) ∈ D₁.domain.carrier ∧
              (a ∘ Fin.castAdd l, t ∘ Fin.castAdd V.1.arity) ∉ X.carrier) ∧
              (a ∘ Fin.natAdd k, t ∘ Fin.natAdd D₁.arity) ∈ V.1.domain.carrier ↔
            (a, t) ∈ (gammaGroundMixedProductDomain D₁.domain V.1.domain).carrier ∧
              (a, t) ∉ (gammaGroundMixedProductDomain X V.1.domain).carrier
          rw [mem_gammaGroundMixedProductDomain, mem_gammaGroundMixedProductDomain]
          tauto
        · intro p
          dsimp only [bddProduct]
          rw [GammaGroundMeasuredVFData.product_form]
          change _ = gammaGroundFormValue (D₁.product V.1).form ⟨p.val, _⟩
          rw [GammaGroundMeasuredVFData.product_form]
          congr 1
          · change gammaGroundFormValue D₁.form ⟨_, _⟩ = _
            congr 1
            apply Subtype.ext
            rw [productLeft_val, productLeft_val]
          · congr 1
            apply Subtype.ext
            rw [productRight_val, productRight_val]
            rfl
  have hE0 : BddIso hc hv S (bddProduct hc S E V) (bddEmpty hc S (k + l)) := by
    cases E with
    | mk E₁ hE₁ =>
      dsimp only at hE
      subst hE
      exact bddIso_empty_product hc hv S k V
  have hsc : BddScissor hc S P₁ P₂ UV (bddEmpty hc S (k + l)) :=
    ⟨UV.1, X', hX', rfl, rfl, rfl, rfl⟩
  rw [bddPlusClass_iso hc hv S hAP₁, bddPlusClass_iso hc hv S hBP₂, bddPlusClass_iso hc hv S hE0]
  exact bddPlusClass_scissor hc hv S hsc

private theorem bddPlusClass_product_scissor_right {k l : ℕ}
    (U : BddObj hc S k) {A B D E : BddObj hc S l} (h : BddScissor hc S A B D E) :
    bddPlusClass hc hv S (bddProduct hc S U A) + bddPlusClass hc hv S (bddProduct hc S U B) =
      bddPlusClass hc hv S (bddProduct hc S U D) + bddPlusClass hc hv S (bddProduct hc S U E) := by
  rcases h with ⟨V, Y, hY, hA, hB, hD, hE⟩
  let UV : BddObj hc S (k + l) := bddProduct hc S U D
  let Y' : GammaGroundDefSet hc S.toGammaGroundContext.base
      (rawMixedSpace (M := M) (k + l) (U.1.arity + D.1.arity)) :=
    gammaGroundMixedProductDomain U.1.domain (hD ▸ Y)
  have hY' : Y'.carrier ⊆ UV.1.domain.carrier := by
    intro p hp
    have hp' := (mem_gammaGroundMixedProductDomain _ _ p).mp hp
    exact (mem_gammaGroundMixedProductDomain _ _ p).mpr
      ⟨hp'.1, by cases hD; exact hY hp'.2⟩
  let P₁ : BddObj hc S (k + l) :=
    ⟨UV.1.restrict Y' hY', isBounded_restrict hc S UV.2 Y' hY'⟩
  let P₂ : BddObj hc S (k + l) :=
    ⟨UV.1.restrict (UV.1.domain.sdiff Y') (fun _ hy => hy.1),
      isBounded_restrict hc S UV.2 (UV.1.domain.sdiff Y') (fun _ hy => hy.1)⟩
  have hAP₁ : BddIso hc hv S (bddProduct hc S U A) P₁ := by
    cases A with
    | mk A₁ hA₁ =>
      cases D with
      | mk D₁ hD₁ =>
        dsimp only at hA hD
        subst hD
        subst hA
        refine bddIso_of_reindex hc hv S rfl _ _ (Equiv.refl _) (Equiv.refl _)
          (fun a t => Iff.rfl) (fun p => ?_)
        dsimp only [bddProduct]
        rw [GammaGroundMeasuredVFData.product_form]
        change _ = gammaGroundFormValue (U.1.product D₁).form ⟨p.val, hY' p.property⟩
        rw [GammaGroundMeasuredVFData.product_form]
        congr 1
        · congr 1
          apply Subtype.ext
          rw [productLeft_val, productLeft_val]
          rfl
        · change gammaGroundFormValue D₁.form
              ⟨(gammaGroundMeasuredVFProductRight U.1 (D₁.restrict Y hY) p).val,
                hY (gammaGroundMeasuredVFProductRight U.1 (D₁.restrict Y hY) p).property⟩ = _
          congr 1
          apply Subtype.ext
          rw [productRight_val, productRight_val]
  have hBP₂ : BddIso hc hv S (bddProduct hc S U B) P₂ := by
    cases B with
    | mk B₁ hB₁ =>
      cases D with
      | mk D₁ hD₁ =>
        dsimp only at hB hD
        subst hD
        subst hB
        refine bddIso_of_reindex hc hv S rfl _ _ (Equiv.refl _) (Equiv.refl _) ?_ ?_
        · intro a t
          change (a, t) ∈ (gammaGroundMixedProductDomain U.1.domain (D₁.domain.sdiff Y)).carrier ↔
            (a, t) ∈ (UV.1.domain.sdiff Y').carrier
          rw [mem_gammaGroundMixedProductDomain]
          change (a ∘ Fin.castAdd l, t ∘ Fin.castAdd D₁.arity) ∈ U.1.domain.carrier ∧
              ((a ∘ Fin.natAdd k, t ∘ Fin.natAdd U.1.arity) ∈ D₁.domain.carrier ∧
                (a ∘ Fin.natAdd k, t ∘ Fin.natAdd U.1.arity) ∉ Y.carrier) ↔
            (a, t) ∈ (gammaGroundMixedProductDomain U.1.domain D₁.domain).carrier ∧
              (a, t) ∉ (gammaGroundMixedProductDomain U.1.domain Y).carrier
          rw [mem_gammaGroundMixedProductDomain, mem_gammaGroundMixedProductDomain]
          tauto
        · intro p
          dsimp only [bddProduct]
          rw [GammaGroundMeasuredVFData.product_form]
          change _ = gammaGroundFormValue (U.1.product D₁).form ⟨p.val, _⟩
          rw [GammaGroundMeasuredVFData.product_form]
          congr 1
          · congr 1
            apply Subtype.ext
            rw [productLeft_val, productLeft_val]
            rfl
          · change gammaGroundFormValue D₁.form ⟨_, _⟩ = _
            congr 1
            apply Subtype.ext
            rw [productRight_val, productRight_val]
  have hE0 : BddIso hc hv S (bddProduct hc S U E) (bddEmpty hc S (k + l)) := by
    cases E with
    | mk E₁ hE₁ =>
      dsimp only at hE
      subst hE
      exact bddIso_product_empty hc hv S U l
  have hsc : BddScissor hc S P₁ P₂ UV (bddEmpty hc S (k + l)) :=
    ⟨UV.1, Y', hY', rfl, rfl, rfl, rfl⟩
  rw [bddPlusClass_iso hc hv S hAP₁, bddPlusClass_iso hc hv S hBP₂, bddPlusClass_iso hc hv S hE0]
  exact bddPlusClass_scissor hc hv S hsc

private def bddKPlusMulLeftObj {k l : ℕ} (A : BddObj hc S k) :
    BddKPlus hc hv S l →+ BddKPlus hc hv S (k + l) :=
  PositiveAdditiveGrothendieck.lift (bddPresentation hc hv S l)
    { toFun := fun B => bddPlusClass hc hv S (bddProduct hc S A B)
      iso := fun h => bddPlusClass_iso hc hv S (bddIso_product hc hv S (bddIso_refl hc hv S A) h)
      empty := (bddPlusClass_iso hc hv S (bddIso_product_empty hc hv S A l)).trans
        (bddPlusClass_empty hc hv S (k + l))
      scissor := fun h => bddPlusClass_product_scissor_right hc hv S A h }

private theorem bddKPlusMulLeftObj_class {k l : ℕ} (A : BddObj hc S k) (B : BddObj hc S l) :
    bddKPlusMulLeftObj hc hv S A (bddPlusClass hc hv S B) =
      bddPlusClass hc hv S (bddProduct hc S A B) :=
  PositiveAdditiveGrothendieck.lift_of (bddPresentation hc hv S l) _ B

private def bddKPlusMul {k l : ℕ} :
    BddKPlus hc hv S k →+ BddKPlus hc hv S l →+ BddKPlus hc hv S (k + l) :=
  PositiveAdditiveGrothendieck.lift (bddPresentation hc hv S k)
    { toFun := bddKPlusMulLeftObj hc hv S
      iso := fun {A A'} h => by
        apply PositiveAdditiveGrothendieck.hom_ext (bddPresentation hc hv S l)
        intro B
        change bddKPlusMulLeftObj hc hv S A (bddPlusClass hc hv S B) =
          bddKPlusMulLeftObj hc hv S A' (bddPlusClass hc hv S B)
        rw [bddKPlusMulLeftObj_class, bddKPlusMulLeftObj_class]
        exact bddPlusClass_iso hc hv S (bddIso_product hc hv S h (bddIso_refl hc hv S B))
      empty := by
        apply PositiveAdditiveGrothendieck.hom_ext (bddPresentation hc hv S l)
        intro B
        change bddKPlusMulLeftObj hc hv S (bddEmpty hc S k) (bddPlusClass hc hv S B) = 0
        rw [bddKPlusMulLeftObj_class]
        exact (bddPlusClass_iso hc hv S (bddIso_empty_product hc hv S k B)).trans
          (bddPlusClass_empty hc hv S (k + l))
      scissor := fun h => by
        apply PositiveAdditiveGrothendieck.hom_ext (bddPresentation hc hv S l)
        intro B
        change bddKPlusMulLeftObj hc hv S _ (bddPlusClass hc hv S B) +
            bddKPlusMulLeftObj hc hv S _ (bddPlusClass hc hv S B) =
          bddKPlusMulLeftObj hc hv S _ (bddPlusClass hc hv S B) +
            bddKPlusMulLeftObj hc hv S _ (bddPlusClass hc hv S B)
        simp only [bddKPlusMulLeftObj_class]
        exact bddPlusClass_product_scissor_left hc hv S h B }

private theorem bddKPlusMul_class {k l : ℕ} (A : BddObj hc S k) (B : BddObj hc S l) :
    bddKPlusMul hc hv S (bddPlusClass hc hv S A) (bddPlusClass hc hv S B) =
      bddPlusClass hc hv S (bddProduct hc S A B) :=
  (congrArg (fun f : BddKPlus hc hv S l →+ BddKPlus hc hv S (k + l) =>
      f (bddPlusClass hc hv S B))
    (PositiveAdditiveGrothendieck.lift_of (bddPresentation hc hv S k) _ A)).trans
    (bddKPlusMulLeftObj_class hc hv S A B)

private def bddKPlusCast {m n : ℕ} (h : m = n) :
    BddKPlus hc hv S m →+ BddKPlus hc hv S n := by
  subst h
  exact AddMonoidHom.id _

private theorem bddKPlusCast_eq_rec {m n : ℕ} (h : m = n) (x : BddKPlus hc hv S m) :
    bddKPlusCast hc hv S h x = h ▸ x := by
  subst h
  rfl

private theorem bddKPlusCast_class {m n : ℕ} (h : m = n) (A : BddObj hc S m) :
    bddKPlusCast hc hv S h (bddPlusClass hc hv S A) = bddPlusClass hc hv S (h ▸ A) := by
  subst h
  rfl

private theorem gradedMonoid_mk_eq {m n : ℕ} (h : m = n)
    {x : BddKPlus hc hv S m} {y : BddKPlus hc hv S n}
    (hxy : bddKPlusCast hc hv S h x = y) :
    GradedMonoid.mk m x = GradedMonoid.mk n y := by
  subst h
  exact congrArg (GradedMonoid.mk m) hxy

private theorem bddKPlusMul_one_left (k : ℕ) (x : BddKPlus hc hv S k) :
    bddKPlusCast hc hv S (Nat.zero_add k)
      (bddKPlusMul hc hv S (bddPlusClass hc hv S (bddUnit hc S)) x) = x := by
  have hhom :
      (bddKPlusCast hc hv S (Nat.zero_add k)).comp
          (bddKPlusMul hc hv S (bddPlusClass hc hv S (bddUnit hc S))) =
        AddMonoidHom.id (BddKPlus hc hv S k) := by
    apply PositiveAdditiveGrothendieck.hom_ext (bddPresentation hc hv S k)
    intro A
    change bddKPlusCast hc hv S (Nat.zero_add k)
        (bddKPlusMul hc hv S (bddPlusClass hc hv S (bddUnit hc S)) (bddPlusClass hc hv S A)) =
      bddPlusClass hc hv S A
    rw [bddKPlusMul_class, bddKPlusCast_class]
    exact positiveClass_iso (bddPresentation hc hv S k) (bddIso_leftUnit hc hv S A)
  exact DFunLike.congr_fun hhom x

private theorem bddKPlusMul_one_right (k : ℕ) (x : BddKPlus hc hv S k) :
    bddKPlusCast hc hv S (Nat.add_zero k)
      (bddKPlusMul hc hv S x (bddPlusClass hc hv S (bddUnit hc S))) = x := by
  have hhom :
      (bddKPlusCast hc hv S (Nat.add_zero k)).comp
          ((bddKPlusMul hc hv S).flip (bddPlusClass hc hv S (bddUnit hc S))) =
        AddMonoidHom.id (BddKPlus hc hv S k) := by
    apply PositiveAdditiveGrothendieck.hom_ext (bddPresentation hc hv S k)
    intro A
    change bddKPlusCast hc hv S (Nat.add_zero k)
        (bddKPlusMul hc hv S (bddPlusClass hc hv S A) (bddPlusClass hc hv S (bddUnit hc S))) =
      bddPlusClass hc hv S A
    rw [bddKPlusMul_class]
    exact positiveClass_iso (bddPresentation hc hv S k) (bddIso_rightUnit hc hv S A)
  exact DFunLike.congr_fun hhom x

private theorem bddKPlusMul_comm {k l : ℕ} (x : BddKPlus hc hv S k) (y : BddKPlus hc hv S l) :
    bddKPlusCast hc hv S (Nat.add_comm k l) (bddKPlusMul hc hv S x y) =
      bddKPlusMul hc hv S y x := by
  have hhom :
      (AddMonoidHom.compHom (bddKPlusCast hc hv S (Nat.add_comm k l))).comp
          (bddKPlusMul hc hv S (k := k) (l := l)) =
        (bddKPlusMul hc hv S (k := l) (l := k)).flip := by
    apply PositiveAdditiveGrothendieck.hom_ext (bddPresentation hc hv S k)
    intro A
    apply PositiveAdditiveGrothendieck.hom_ext (bddPresentation hc hv S l)
    intro B
    change bddKPlusCast hc hv S (Nat.add_comm k l)
        (bddKPlusMul hc hv S (bddPlusClass hc hv S A) (bddPlusClass hc hv S B)) =
      bddKPlusMul hc hv S (bddPlusClass hc hv S B) (bddPlusClass hc hv S A)
    rw [bddKPlusMul_class, bddKPlusMul_class, bddKPlusCast_class]
    exact positiveClass_iso (bddPresentation hc hv S (l + k)) (bddIso_comm hc hv S A B)
  exact DFunLike.congr_fun (DFunLike.congr_fun hhom x) y

private theorem bddKPlusMul_assoc {k l m : ℕ}
    (x : BddKPlus hc hv S k) (y : BddKPlus hc hv S l) (z : BddKPlus hc hv S m) :
    bddKPlusCast hc hv S (Nat.add_assoc k l m)
        (bddKPlusMul hc hv S (bddKPlusMul hc hv S x y) z) =
      bddKPlusMul hc hv S x (bddKPlusMul hc hv S y z) := by
  let lhs : BddKPlus hc hv S k →+ BddKPlus hc hv S l →+ BddKPlus hc hv S m →+
      BddKPlus hc hv S (k + (l + m)) :=
    (AddMonoidHom.compHom
      ((AddMonoidHom.compHom (bddKPlusCast hc hv S (Nat.add_assoc k l m))).comp
        (bddKPlusMul hc hv S (k := k + l) (l := m)))).comp
      (bddKPlusMul hc hv S (k := k) (l := l))
  let rhs : BddKPlus hc hv S k →+ BddKPlus hc hv S l →+ BddKPlus hc hv S m →+
      BddKPlus hc hv S (k + (l + m)) :=
    { toFun := fun a =>
        (AddMonoidHom.compHom (bddKPlusMul hc hv S a)).comp
          (bddKPlusMul hc hv S (k := l) (l := m))
      map_zero' := AddMonoidHom.ext fun b => AddMonoidHom.ext fun c => by
        change bddKPlusMul hc hv S 0 (bddKPlusMul hc hv S b c) = 0
        rw [map_zero]
        rfl
      map_add' := fun a₁ a₂ => AddMonoidHom.ext fun b => AddMonoidHom.ext fun c => by
        change bddKPlusMul hc hv S (a₁ + a₂) (bddKPlusMul hc hv S b c) =
          bddKPlusMul hc hv S a₁ (bddKPlusMul hc hv S b c) +
            bddKPlusMul hc hv S a₂ (bddKPlusMul hc hv S b c)
        rw [map_add]
        rfl }
  have hhom : lhs = rhs := by
    apply PositiveAdditiveGrothendieck.hom_ext (bddPresentation hc hv S k)
    intro A
    apply PositiveAdditiveGrothendieck.hom_ext (bddPresentation hc hv S l)
    intro B
    apply PositiveAdditiveGrothendieck.hom_ext (bddPresentation hc hv S m)
    intro C
    change bddKPlusCast hc hv S (Nat.add_assoc k l m)
        (bddKPlusMul hc hv S
          (bddKPlusMul hc hv S (bddPlusClass hc hv S A) (bddPlusClass hc hv S B))
          (bddPlusClass hc hv S C)) =
      bddKPlusMul hc hv S (bddPlusClass hc hv S A)
        (bddKPlusMul hc hv S (bddPlusClass hc hv S B) (bddPlusClass hc hv S C))
    rw [bddKPlusMul_class, bddKPlusMul_class, bddKPlusMul_class, bddKPlusMul_class,
      bddKPlusCast_class]
    exact bddPlusClass_iso hc hv S (bddIso_assoc hc hv S A B C)
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hhom x) y) z

@[instance_reducible]
private def bddKPlusGOne : GradedMonoid.GOne (BddKPlus hc hv S) where
  one := bddPlusClass hc hv S (bddUnit hc S)

@[instance_reducible]
private def bddKPlusGMul : GradedMonoid.GMul (BddKPlus hc hv S) where
  mul x y := bddKPlusMul hc hv S x y

@[instance_reducible]
private def bddKPlusGCommSemiring : DirectSum.GCommSemiring (BddKPlus hc hv S) := by
  letI := bddKPlusGOne hc hv S
  letI := bddKPlusGMul hc hv S
  exact
    { toGOne := bddKPlusGOne hc hv S
      toGMul := bddKPlusGMul hc hv S
      mul_zero := fun x => (bddKPlusMul hc hv S x).map_zero
      zero_mul := fun y => by
        change bddKPlusMul hc hv S 0 y = 0
        rw [map_zero]
        rfl
      mul_add := fun x y z => (bddKPlusMul hc hv S x).map_add y z
      add_mul := fun x y z => by
        change bddKPlusMul hc hv S (x + y) z = bddKPlusMul hc hv S x z + bddKPlusMul hc hv S y z
        rw [map_add]
        rfl
      one_mul := by
        rintro ⟨k, x⟩
        exact gradedMonoid_mk_eq hc hv S (Nat.zero_add k) (bddKPlusMul_one_left hc hv S k x)
      mul_one := by
        rintro ⟨k, x⟩
        exact gradedMonoid_mk_eq hc hv S (Nat.add_zero k) (bddKPlusMul_one_right hc hv S k x)
      mul_assoc := by
        rintro ⟨k, x⟩ ⟨l, y⟩ ⟨m, z⟩
        exact gradedMonoid_mk_eq hc hv S (Nat.add_assoc k l m) (bddKPlusMul_assoc hc hv S x y z)
      mul_comm := by
        rintro ⟨k, x⟩ ⟨l, y⟩
        exact gradedMonoid_mk_eq hc hv S (Nat.add_comm k l) (bddKPlusMul_comm hc hv S x y)
      natCast := fun n => n • bddPlusClass hc hv S (bddUnit hc S)
      natCast_zero := zero_nsmul _
      natCast_succ := fun n => succ_nsmul _ n }

private def bddPositiveToDirectSum :
    letI := bddKPlusGCommSemiring hc hv S
    BddPositive hc hv S →+* ⨁ k, BddKPlus hc hv S k := by
  letI := bddKPlusGCommSemiring hc hv S
  exact PositiveGrothendieck.lift (bddSemiringPresentation hc hv S)
    { toFun := fun A => DirectSum.of (BddKPlus hc hv S) A.1 (bddPlusClass hc hv S A.2)
      iso := by
        rintro _ _ ⟨k, a, b, h, rfl, rfl⟩
        exact congrArg (DirectSum.of (BddKPlus hc hv S) k) (bddPlusClass_iso hc hv S h)
      empty := by
        change DirectSum.of (BddKPlus hc hv S) 0 (bddPlusClass hc hv S (bddEmpty hc S 0)) = 0
        rw [bddPlusClass_empty, map_zero]
      unit := rfl
      product := fun a b => by
        change DirectSum.of (BddKPlus hc hv S) (a.1 + b.1)
            (bddPlusClass hc hv S (bddProduct hc S a.2 b.2)) =
          DirectSum.of (BddKPlus hc hv S) a.1 (bddPlusClass hc hv S a.2) *
            DirectSum.of (BddKPlus hc hv S) b.1 (bddPlusClass hc hv S b.2)
        rw [DirectSum.of_mul_of]
        exact congrArg (DirectSum.of (BddKPlus hc hv S) (a.1 + b.1))
          (bddKPlusMul_class hc hv S a.2 b.2).symm
      scissor := by
        rintro _ _ _ _ (⟨k, a, b, d, e, h, rfl, rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl, rfl⟩)
        · simp only [← map_add]
          exact congrArg (DirectSum.of (BddKPlus hc hv S) k) (bddPlusClass_scissor hc hv S h)
        · simp only [bddPlusClass_empty, map_zero, add_zero] }

private def bddRingToDirectSum : BddRing hc hv S →+ ⨁ k, BddK hc hv S k :=
  letI := bddKPlusGCommSemiring hc hv S
  Algebra.GrothendieckAddGroup.lift
    ((DirectSum.toAddMonoid fun k =>
      (DirectSum.of (BddK hc hv S) k).comp Algebra.GrothendieckAddGroup.of).comp
      (bddPositiveToDirectSum hc hv S).toAddMonoidHom)

private theorem bddRingToDirectSum_class {k : ℕ} (A : BddObj hc S k) :
    bddRingToDirectSum hc hv S (bddClass hc hv S A) =
      DirectSum.of (BddK hc hv S) k (bddKClass hc hv S A) := by
  let _ := bddKPlusGCommSemiring hc hv S
  unfold bddRingToDirectSum bddClass
  rw [Algebra.GrothendieckAddGroup.lift_apply_of]
  change DirectSum.toAddMonoid _ (bddPositiveToDirectSum hc hv S (bddPositiveClass hc hv S A)) = _
  have hpos :
      bddPositiveToDirectSum hc hv S (bddPositiveClass hc hv S A) =
        DirectSum.of (BddKPlus hc hv S) k (bddPlusClass hc hv S A) :=
    PositiveGrothendieck.lift_of (bddSemiringPresentation hc hv S) _ ⟨k, A⟩
  rw [hpos, DirectSum.toAddMonoid_of]
  rfl

private theorem bddRingToDirectSum_degreeHom (k : ℕ) (x : BddK hc hv S k) :
    bddRingToDirectSum hc hv S (degreeHom hc hv S k x) = DirectSum.of (BddK hc hv S) k x := by
  have hhom :
      (bddRingToDirectSum hc hv S).comp (degreeHom hc hv S k) = DirectSum.of (BddK hc hv S) k := by
    apply (groupUniversalEquiv (bddPresentation hc hv S k)).symm.injective
    apply PositiveAdditiveGrothendieck.Invariant.ext
    intro A
    change bddRingToDirectSum hc hv S (degreeHom hc hv S k (bddKClass hc hv S A)) =
      DirectSum.of (BddK hc hv S) k (bddKClass hc hv S A)
    rw [degreeHom_class, bddRingToDirectSum_class]
  exact DFunLike.congr_fun hhom x

end DirectSumIdentification

/-- The degree-`k` projection `K^bdd μVF[*] →+ K^bdd μVF[k]`, a left inverse to `degreeHom`. -/
def degreeProj (k : ℕ) : BddRing hc hv S →+ BddK hc hv S k where
  toFun x := bddRingToDirectSum hc hv S x k
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

@[simp] theorem degreeProj_degreeHom (k : ℕ) (x : BddK hc hv S k) :
    degreeProj hc hv S k (degreeHom hc hv S k x) = x := by
  change (bddRingToDirectSum hc hv S (degreeHom hc hv S k x)) k = x
  rw [bddRingToDirectSum_degreeHom, DirectSum.of_eq_same]

theorem degreeProj_degreeHom_ne {j k : ℕ} (h : j ≠ k) (x : BddK hc hv S k) :
    degreeProj hc hv S j (degreeHom hc hv S k x) = 0 := by
  change (bddRingToDirectSum hc hv S (degreeHom hc hv S k x)) j = 0
  rw [bddRingToDirectSum_degreeHom, DirectSum.of_eq_of_ne _ _ _ h]

@[simp] theorem degreeProj_class {k : ℕ} (A : BddObj hc S k) :
    degreeProj hc hv S k (bddClass hc hv S A) = bddKClass hc hv S A := by
  rw [← degreeHom_class hc hv S A, degreeProj_degreeHom]

/-- **Definition 5.1.** The degree-`k` map `K^bdd μVF[k] →+ K^bdd μVF[*]` is injective. -/
theorem degreeHom_injective (k : ℕ) : Function.Injective (degreeHom hc hv S k) :=
  Function.LeftInverse.injective (degreeProj_degreeHom hc hv S k)

/-- **Definition 5.1.** The degree-`k` piece of `K^bdd μVF[*]` is canonically isomorphic to
`K^bdd μVF[k]` as an additive group, via `degreeHom`. -/
def pieceEquivBddK (k : ℕ) : piece hc hv S k ≃+ BddK hc hv S k where
  toFun y := degreeProj hc hv S k y.1
  invFun x := ⟨degreeHom hc hv S k x, ⟨x, rfl⟩⟩
  left_inv y := by
    rcases y with ⟨_, ⟨x, rfl⟩⟩
    exact Subtype.ext (congrArg (degreeHom hc hv S k) (degreeProj_degreeHom hc hv S k x))
  right_inv x := degreeProj_degreeHom hc hv S k x
  map_add' y z := (degreeProj hc hv S k).map_add y.1 z.1

@[simp] theorem pieceEquivBddK_apply (k : ℕ) (y : piece hc hv S k) :
    pieceEquivBddK hc hv S k y = degreeProj hc hv S k y.1 := rfl

@[simp] theorem pieceEquivBddK_apply_degreeHom (k : ℕ) (x : BddK hc hv S k) :
    pieceEquivBddK hc hv S k ⟨degreeHom hc hv S k x, ⟨x, rfl⟩⟩ = x :=
  degreeProj_degreeHom hc hv S k x

@[simp] theorem pieceEquivBddK_symm_coe (k : ℕ) (x : BddK hc hv S k) :
    ((pieceEquivBddK hc hv S k).symm x : BddRing hc hv S) = degreeHom hc hv S k x := rfl

@[simp] theorem pieceEquivBddK_class {k : ℕ} (A : BddObj hc S k) :
    pieceEquivBddK hc hv S k ⟨bddClass hc hv S A, bddClass_mem_piece hc hv S A⟩ =
      bddKClass hc hv S A :=
  degreeProj_class hc hv S A

@[simp] theorem pieceEquivBddK_symm_class {k : ℕ} (A : BddObj hc S k) :
    (pieceEquivBddK hc hv S k).symm (bddKClass hc hv S A) =
      ⟨bddClass hc hv S A, bddClass_mem_piece hc hv S A⟩ :=
  Subtype.ext (degreeHom_class hc hv S A)

/-- **Definition 5.1.** `K^bdd μVF[*]` is canonically isomorphic as an additive group to the direct
sum `⨁ k, K^bdd μVF[k]`, compatibly with the inclusions `degreeHom` and `DirectSum.of`. -/
def bddRingDirectSumEquiv : BddRing hc hv S ≃+ ⨁ k, BddK hc hv S k where
  toFun := bddRingToDirectSum hc hv S
  invFun := DirectSum.toAddMonoid (degreeHom hc hv S)
  left_inv x := by
    have hpiece :
        ((DirectSum.toAddMonoid (degreeHom hc hv S)).comp (bddRingToDirectSum hc hv S)).comp
            (DirectSum.coeAddMonoidHom (piece hc hv S)) =
          DirectSum.coeAddMonoidHom (piece hc hv S) := by
      apply DirectSum.addHom_ext
      intro k y
      rcases y with ⟨_, ⟨z, rfl⟩⟩
      change DirectSum.toAddMonoid (degreeHom hc hv S)
          (bddRingToDirectSum hc hv S
            (DirectSum.coeAddMonoidHom (piece hc hv S)
              (DirectSum.of (fun k => piece hc hv S k) k ⟨degreeHom hc hv S k z, ⟨z, rfl⟩⟩))) =
        DirectSum.coeAddMonoidHom (piece hc hv S)
          (DirectSum.of (fun k => piece hc hv S k) k ⟨degreeHom hc hv S k z, ⟨z, rfl⟩⟩)
      rw [DirectSum.coeAddMonoidHom_of, bddRingToDirectSum_degreeHom, DirectSum.toAddMonoid_of]
    have hx :
        DirectSum.coeAddMonoidHom (piece hc hv S) (decomposeHom hc hv S x) = x :=
      DFunLike.congr_fun (decomposeHom_left_inv hc hv S) x
    calc
      DirectSum.toAddMonoid (degreeHom hc hv S) (bddRingToDirectSum hc hv S x)
          = ((DirectSum.toAddMonoid (degreeHom hc hv S)).comp (bddRingToDirectSum hc hv S)).comp
              (DirectSum.coeAddMonoidHom (piece hc hv S)) (decomposeHom hc hv S x) := by
            rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hx]
      _ = DirectSum.coeAddMonoidHom (piece hc hv S) (decomposeHom hc hv S x) := by
            rw [hpiece]
      _ = x := hx
  right_inv y := by
    have hcomp :
        (bddRingToDirectSum hc hv S).comp (DirectSum.toAddMonoid (degreeHom hc hv S)) =
          AddMonoidHom.id (⨁ k, BddK hc hv S k) := by
      apply DirectSum.addHom_ext
      intro k x
      change bddRingToDirectSum hc hv S
          (DirectSum.toAddMonoid (degreeHom hc hv S) (DirectSum.of (BddK hc hv S) k x)) =
        DirectSum.of (BddK hc hv S) k x
      rw [DirectSum.toAddMonoid_of, bddRingToDirectSum_degreeHom]
    exact DFunLike.congr_fun hcomp y
  map_add' := (bddRingToDirectSum hc hv S).map_add

@[simp] theorem bddRingDirectSumEquiv_degreeHom (k : ℕ) (x : BddK hc hv S k) :
    bddRingDirectSumEquiv hc hv S (degreeHom hc hv S k x) = DirectSum.of (BddK hc hv S) k x :=
  bddRingToDirectSum_degreeHom hc hv S k x

@[simp] theorem bddRingDirectSumEquiv_symm_of (k : ℕ) (x : BddK hc hv S k) :
    (bddRingDirectSumEquiv hc hv S).symm (DirectSum.of (BddK hc hv S) k x) =
      degreeHom hc hv S k x :=
  DirectSum.toAddMonoid_of _ k x

@[simp] theorem bddRingDirectSumEquiv_class {k : ℕ} (A : BddObj hc S k) :
    bddRingDirectSumEquiv hc hv S (bddClass hc hv S A) =
      DirectSum.of (BddK hc hv S) k (bddKClass hc hv S A) :=
  bddRingToDirectSum_class hc hv S A

theorem bddRingDirectSumEquiv_apply (x : BddRing hc hv S) (k : ℕ) :
    bddRingDirectSumEquiv hc hv S x k = degreeProj hc hv S k x := rfl

theorem bddRingDirectSumEquiv_decompose (x : BddRing hc hv S) (k : ℕ) :
    pieceEquivBddK hc hv S k (DirectSum.decompose (piece hc hv S) x k) =
      bddRingDirectSumEquiv hc hv S x k := by
  have hx :
      DirectSum.coeAddMonoidHom (piece hc hv S) (DirectSum.decompose (piece hc hv S) x) = x :=
    DFunLike.congr_fun (decomposeHom_left_inv hc hv S) x
  have hcomp :
      ∀ d : ⨁ j, piece hc hv S j,
        bddRingDirectSumEquiv hc hv S (DirectSum.coeAddMonoidHom (piece hc hv S) d) k =
          pieceEquivBddK hc hv S k (d k) := by
    intro d
    induction d using DirectSum.induction_on with
    | zero =>
      rw [map_zero, map_zero, DFinsupp.zero_apply, DFinsupp.zero_apply, pieceEquivBddK_apply]
      exact (map_zero (degreeProj hc hv S k)).symm
    | of j y =>
      rcases y with ⟨_, ⟨z, rfl⟩⟩
      rw [DirectSum.coeAddMonoidHom_of, bddRingDirectSumEquiv_degreeHom]
      by_cases hjk : k = j
      · subst hjk
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same, pieceEquivBddK_apply_degreeHom]
      · rw [DirectSum.of_eq_of_ne _ _ _ hjk, DirectSum.of_eq_of_ne _ _ _ hjk, pieceEquivBddK_apply]
        exact (map_zero (degreeProj hc hv S k)).symm
    | add d₁ d₂ h₁ h₂ =>
      rw [map_add, map_add, DFinsupp.add_apply, DFinsupp.add_apply, h₁, h₂,
        pieceEquivBddK_apply, pieceEquivBddK_apply, pieceEquivBddK_apply]
      exact ((degreeProj hc hv S k).map_add (d₁ k).1 (d₂ k).1).symm
  exact (hcomp (DirectSum.decompose (piece hc hv S) x)).symm.trans (by rw [hx])

end SpecializingHK.PaperI.Section5
