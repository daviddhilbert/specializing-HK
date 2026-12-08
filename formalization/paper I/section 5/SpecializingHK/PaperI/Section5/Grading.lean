import SpecializingHK.PaperI.Section5.Bounded

/-!
# Paper I, Definition 5.1: the grading of `K^bdd μVF[*]`

`piece S k ⊆ K^bdd μVF[*]` is the image of `K^bdd μVF[k]` under `degreeHom S k` (as a
`ℤ`-submodule). `K^bdd μVF[*]` is a graded commutative ring with these pieces
(`gradedRing`): the unit lies in degree `0`, `piece k * piece l ⊆ piece (k + l)`, and every
element is uniquely a finite sum of elements of the pieces.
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

/-- **Definition 5.1.** `K^bdd μVF[*] = ⊕_k K^bdd μVF[k]` is a graded commutative ring. -/
instance gradedRing : GradedRing (piece hc hv S) where
  one_mem := one_mem_piece hc hv S
  mul_mem := fun {_ _ _ _} hx hy => mul_mem_piece hc hv S hx hy
  decompose' := decomposeHom hc hv S
  left_inv := DFunLike.congr_fun (decomposeHom_left_inv hc hv S)
  right_inv := DFunLike.congr_fun (decomposeHom_right_inv hc hv S)

end SpecializingHK.PaperI.Section5
