import SpecializingHK.PaperI.Section5.Bounded

/-!
# Paper I, Theorem 5.6 and the diamond inputs

The lift from doubly bounded RV objects induces the bounded integral. Proper-invariant
measured VF objects forget to bounded measured VF objects over the same base.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section2 (VF Mixed vfValue rvZero rvFiniteValue rvFiniteValue_val)
open DiamondIntegral.Section3
open DiamondIntegral.Section4
open DiamondIntegral.Section6
open DiamondIntegral.Section6.DiamondCategory (Isomorphic)
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section6.DiamondLift
open DiamondIntegral.Section7
open DiamondIntegral.Section7.LiftClasses (BT)

namespace SpecializingHK.PaperI.Section2.PaperBase

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (S : PaperBase M)

/-- The real parameters alone define two distinct values. -/
theorem nontrivialDefinableGamma :
    DiamondIntegral.Section2.NontrivialDefinableGamma (BT S.base) := by
  obtain ⟨_, ⟨t, ht, rfl⟩, hne⟩ := S.isBase.nontrivial
  have ht₀ : t.val ≠ 0 := fun h => t.property (h.trans (Subtype.ext RVOperations.zero_val))
  refine ⟨rvFiniteValue t, 1, ?_, GammaGroupNames.one_definable_base _, hne⟩
  exact real_definableAtBase _ .rv _
    (gamma_value_definable_of_rv_definable _ t.val ht₀
      (definableClosureAt_of_mem ht t.val.property))

/-- The valuation on the VF-generated field base is nontrivial. -/
theorem fieldBase_nontrivial {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) :
    ∃ x : S.fieldBase.field, x ≠ 0 ∧ Valued.v x.val ≠ 1 := by
  obtain ⟨_, ⟨t, ht, rfl⟩, hne⟩ := S.isBase.nontrivial
  obtain ⟨x, hx⟩ := S.fieldBase.rv_lift t.val.val ht t.val.property
  have hrv : DiamondIntegral.Section2.rv M x.val = t.val := Subtype.ext hx
  refine ⟨x, ?_, ?_⟩
  · intro h
    apply t.property
    rw [h, Subfield.coe_zero, DiamondIntegral.Section2.rv_zero] at hrv
    exact hrv.symm
  · intro h
    apply hne
    apply Subtype.ext
    rw [rvFiniteValue_val, ← hrv, Values.gamma_val_one, ← Values.vf_value_one]
    exact (Values.vf_value_eq_iff Valued.v hv x.val 1).mpr (h.trans (map_one _).symm)

end SpecializingHK.PaperI.Section2.PaperBase

namespace SpecializingHK.PaperI.Section5

open SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) (S : PaperBase M)

/-- The lift of a bounded RV chart over a paper base. -/
abbrev diamondLiftObject {k : ℕ} (a : BoundedClasses.Obj (BT S.base) k) :=
  Theorem726.liftOf G S.model00 hc S.uncountable S.saturated hv S.base S.small
    S.nontrivialDefinableGamma a

/-- The unit of the diamond ring over a paper base. -/
abbrev diamondUnit :=
  Theorem726.unitObj G S.model00 hc S.uncountable S.saturated hv S.base S.small
    S.nontrivialDefinableGamma

/-- The map on degree-`k` positive classes induced by the bounded lift. -/
abbrev diamondLiftClass (k : ℕ) :=
  LiftClasses.liftCls (G := G) (k := k) hc S.model00 S.uncountable S.saturated S.base S.small
    S.nontrivialDefinableGamma hv S.fieldBase (S.fieldBase_nontrivial hv)

/-- The graded ring map induced by the bounded lift. -/
abbrev diamondLiftRing :=
  Theorem726.liftRing G S.model00 hc S.uncountable S.saturated hv S.base S.small
    S.nontrivialDefinableGamma S.fieldBase (S.fieldBase_nontrivial hv)
    (Theorem726.liftProductHyp G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma)

/-- The bounded integral, as the isomorphism onto the quotient by `J_var`. -/
abbrev diamondIntegral :=
  Theorem726.theorem_7_26 G S.model00 hc S.uncountable S.saturated hv S.base S.small
    S.nontrivialDefinableGamma S.fieldBase (S.fieldBase_nontrivial hv)

omit [CharZero (VF M)] in
/-- Every proper-invariant object is isomorphic to the lift of a doubly bounded RV chart. -/
theorem exists_diamond_chart_lift {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) :
    ∃ a : BoundedClasses.Obj (BT S.base) k, Isomorphic G A (diamondLiftObject hc hv S a) :=
  Theorem726.exists_chart_lift G S.model00 hc S.uncountable S.saturated hv S.base S.small
    S.nontrivialDefinableGamma S.fieldBase (S.fieldBase_nontrivial hv) A

omit [CharZero (VF M)] in
/-- The bounded integral's inverse agrees with the lift on representatives. -/
theorem diamondIntegral_symm_mk (x : RVBoundedRing.Ring (BT S.base)) :
    (diamondIntegral hc hv S).symm (Ideal.Quotient.mk _ x) = diamondLiftRing hc hv S x :=
  rfl

omit [CharZero (VF M)] in
/-- **Theorem 5.6.** The bounded lift is surjective on positive classes in each degree
and on the graded rings. Its kernel is the homogeneous ideal `J_var`. The bounded
integral `diamondIntegral` is inverse to the lift induced on the quotient. -/
theorem theorem_5_6 :
    (∀ k, Function.Surjective (diamondLiftClass hc hv S k) ∧
      ∀ a : BoundedClasses.Obj (BT S.base) k,
        diamondLiftClass hc hv S k (BoundedClasses.cls a) =
          vfClass G hc (diamondLiftObject hc hv S a)) ∧
    Function.Surjective (diamondLiftRing hc hv S) ∧
    (∀ {k} (a : BoundedClasses.Obj (BT S.base) k),
      diamondLiftRing hc hv S (RVBoundedRing.objectClass a) =
        DiamondRing.degreeHom G hc (diamondUnit hc hv S) k
          (vfClass G hc (diamondLiftObject hc hv S a))) ∧
    RingHom.ker (diamondLiftRing hc hv S) =
      RelativeAnnularGenerators.manuscriptIdeal (BT S.base) ∧
    (RelativeAnnularGenerators.manuscriptIdeal (BT S.base)).IsHomogeneous
      (RVBoundedGrading.gradedPiece (BT S.base)) ∧
    ∀ x : RVBoundedRing.Ring (BT S.base),
      (diamondIntegral hc hv S).symm (Ideal.Quotient.mk _ x) = diamondLiftRing hc hv S x := by
  refine ⟨fun k => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, diamondIntegral_symm_mk hc hv S⟩
  · exact DiamondIntegral.Section7.ChartOfMeasured.liftCls_surjective (k := k) hc
      S.model00 S.uncountable S.saturated S.base S.small S.nontrivialDefinableGamma
      hv S.fieldBase (S.fieldBase_nontrivial hv)
  · intro a
    exact LiftClasses.liftCls_cls hc S.model00 S.uncountable S.saturated S.base S.small
      S.nontrivialDefinableGamma hv S.fieldBase (S.fieldBase_nontrivial hv) a
  · intro y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ((diamondIntegral hc hv S) y)
    exact ⟨x, (diamondIntegral_symm_mk hc hv S x).symm.trans
      ((congrArg (diamondIntegral hc hv S).symm hx).trans
        ((diamondIntegral hc hv S).symm_apply_apply y))⟩
  · intro k a
    rw [DiamondRing.degreeHom_vfClass]
    exact Theorem726.liftRing_objectClass G S.model00 hc S.uncountable S.saturated hv
      S.base S.small S.nontrivialDefinableGamma S.fieldBase (S.fieldBase_nontrivial hv) _ a
  · exact Theorem726.remark_7_25_kernel G S.model00 hc S.uncountable S.saturated hv
      S.base S.small S.nontrivialDefinableGamma S.fieldBase (S.fieldBase_nontrivial hv)
  · rw [← RelativeAnnularConverse.ideal_eq_manuscriptIdeal]
    exact FunctionalApertureCompatibility.ideal_homogeneous _

/-! ## Gradings and the graded homomorphism in Theorem 5.6 -/

/-- The degree-`k` piece of `K μRV^db[*]` (diamond-integral's polynomial-coaction grading). -/
abbrev diamondRVPiece (k : ℕ) : AddSubgroup (RVBoundedRing.Ring (BT S.base)) :=
  RVBoundedGrading.gradedPiece (BT S.base) k

/-- `K μRV^db[*]` is a `ℕ`-graded commutative ring with pieces `diamondRVPiece S`. -/
abbrev diamondRVGradedRing : GradedRing (diamondRVPiece S) :=
  RVBoundedGrading.gradedRing (BT S.base)

omit [CharZero (VF M)] in
private def diamondVFCoactionInvariant :
    DiamondRing.RingInvariant G hc (diamondUnit hc hv S)
      (Polynomial (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
        S.nontrivialDefinableGamma)) where
  value k A := Polynomial.monomial k (DiamondRing.ringClass G hc (diamondUnit hc hv S) A)
  unit := by
    simp only [DiamondRing.ringClass_one, Polynomial.monomial_zero_left, map_one]
  product k l A B := by
    rw [DiamondRing.ringClass_product, Polynomial.monomial_mul_monomial]
  iso k A B h := congrArg (Polynomial.monomial k) (DiamondRing.ringClass_iso G hc _ h)
  empty k := by
    rw [DiamondRing.ringClass_empty, map_zero]
  scissor k U X hX hP := by
    simpa only [map_add] using congrArg (Polynomial.monomial k)
      (DiamondRing.ringClass_scissor G hc _ U X hX hP)

omit [CharZero (VF M)] in
/-- Polynomial grading coaction on `K μVF^◇[*]`: sends each object class `[A]` of degree `k`
to `[A] X^k`. -/
def diamondVFCoaction :
    PolynomialCoactionGrading.Coaction
      (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
        S.nontrivialDefinableGamma) where
  map := DiamondRing.lift (diamondVFCoactionInvariant hc hv S)
  counit := by
    apply DiamondRing.hom_ext
    intro k A
    change Polynomial.eval 1 (DiamondRing.lift (diamondVFCoactionInvariant hc hv S)
      (DiamondRing.ringClass G hc (diamondUnit hc hv S) A)) = _
    rw [DiamondRing.lift_ringClass]
    change Polynomial.eval 1 (Polynomial.monomial k _) = _
    rw [Polynomial.eval_monomial, one_pow, mul_one]
    rfl
  coassoc := by
    apply DiamondRing.hom_ext
    intro k A
    change (DiamondRing.lift (diamondVFCoactionInvariant hc hv S)
        (DiamondRing.ringClass G hc (diamondUnit hc hv S) A)).map
        (DiamondRing.lift (diamondVFCoactionInvariant hc hv S)) =
      PolynomialDiagonal.diagonal (DiamondRing.lift (diamondVFCoactionInvariant hc hv S)
        (DiamondRing.ringClass G hc (diamondUnit hc hv S) A))
    rw [DiamondRing.lift_ringClass]
    change (Polynomial.monomial k (DiamondRing.ringClass G hc (diamondUnit hc hv S) A)).map
        (DiamondRing.lift (diamondVFCoactionInvariant hc hv S)) =
      PolynomialDiagonal.diagonal
        (Polynomial.monomial k (DiamondRing.ringClass G hc (diamondUnit hc hv S) A))
    rw [Polynomial.map_monomial, DiamondRing.lift_ringClass, PolynomialDiagonal.diagonal_monomial]
    rfl

omit [CharZero (VF M)] in
/-- The degree-`k` piece of `K μVF^◇[*]`. -/
def diamondVFPiece (k : ℕ) :
    AddSubgroup (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma) :=
  (diamondVFCoaction hc hv S).piece k

omit [CharZero (VF M)] in
/-- `K μVF^◇[*]` is a `ℕ`-graded commutative ring with pieces `diamondVFPiece hc hv S`. -/
instance diamondVFGradedRing : GradedRing (diamondVFPiece hc hv S) :=
  (diamondVFCoaction hc hv S).grading

omit [CharZero (VF M)] in
/-- The class of a proper-invariant object of degree `k` lies in the degree-`k` piece of
`K μVF^◇[*]`. -/
theorem diamondRingClass_mem_piece {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) :
    DiamondRing.ringClass G hc (diamondUnit hc hv S) A ∈ diamondVFPiece hc hv S k :=
  DiamondRing.lift_ringClass (diamondVFCoactionInvariant hc hv S) A

omit [CharZero (VF M)] in
/-- Every class in the image of `DiamondRing.degreeHom` in degree `k` lies in the degree-`k`
piece of `K μVF^◇[*]`. -/
theorem diamondDegreeHom_mem_piece {k : ℕ}
    (x : DiamondGrothendieck.KPlus (S.base : Set M) G hc k) :
    DiamondRing.degreeHom G hc (diamondUnit hc hv S) k x ∈ diamondVFPiece hc hv S k := by
  let lhs : DiamondGrothendieck.KPlus (S.base : Set M) G hc k →+
      Polynomial (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
        S.nontrivialDefinableGamma) :=
    (diamondVFCoaction hc hv S).map.toAddMonoidHom.comp
      (DiamondRing.degreeHom G hc (diamondUnit hc hv S) k)
  let rhs : DiamondGrothendieck.KPlus (S.base : Set M) G hc k →+
      Polynomial (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
        S.nontrivialDefinableGamma) :=
    (Polynomial.monomial k).toAddMonoidHom.comp
      (DiamondRing.degreeHom G hc (diamondUnit hc hv S) k)
  have heq : lhs = rhs := by
    apply PositiveAdditiveGrothendieck.hom_ext
    intro A
    change (diamondVFCoaction hc hv S).map
        (DiamondRing.degreeHom G hc (diamondUnit hc hv S) k (vfClass G hc A)) =
      Polynomial.monomial k
        (DiamondRing.degreeHom G hc (diamondUnit hc hv S) k (vfClass G hc A))
    rw [DiamondRing.degreeHom_vfClass]
    exact diamondRingClass_mem_piece hc hv S A
  exact DFunLike.congr_fun heq x

omit [CharZero (VF M)] in
/-- The degree-`k` piece of `K μVF^◇[*]` is the additive subgroup generated by the classes of
degree-`k` proper-invariant objects. -/
theorem diamondVFPiece_eq_closure (k : ℕ) :
    diamondVFPiece hc hv S k =
      AddSubgroup.closure
        (Set.range (DiamondRing.ringClass G hc (diamondUnit hc hv S) (k := k))) := by
  let P (n : ℕ) := AddSubgroup.closure
    (Set.range (DiamondRing.ringClass G hc (diamondUnit hc hv S) (k := n)))
  have hmul : ∀ {i j : ℕ} {x y}, x ∈ P i → y ∈ P j → x * y ∈ P (i + j) := by
    intro i j x y hx hy
    refine AddSubgroup.closure_induction (p := fun x _ => x * y ∈ P (i + j)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨A, rfl⟩
      refine AddSubgroup.closure_induction
        (p := fun y _ => DiamondRing.ringClass G hc (diamondUnit hc hv S) A * y ∈ P (i + j))
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨B, rfl⟩
        rw [← DiamondRing.ringClass_product]
        exact AddSubgroup.subset_closure ⟨DiamondProduct.VFObject.product hc A B, rfl⟩
      · rw [mul_zero]
        exact zero_mem _
      · intro y₁ y₂ _ _ hy₁ hy₂
        rw [mul_add]
        exact add_mem hy₁ hy₂
      · intro y₁ _ hy₁
        rw [mul_neg]
        exact neg_mem hy₁
    · rw [zero_mul]
      exact zero_mem _
    · intro x₁ x₂ _ _ hx₁ hx₂
      rw [add_mul]
      exact add_mem hx₁ hx₂
    · intro x₁ _ hx₁
      rw [neg_mul]
      exact neg_mem hx₁
  have hcoeff : ∀ (z : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma) (n : ℕ), ((diamondVFCoaction hc hv S).map z).coeff n ∈ P n := by
    let T : Subring (Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
        S.nontrivialDefinableGamma) :=
      { carrier := {z | ∀ n : ℕ, ((diamondVFCoaction hc hv S).map z).coeff n ∈ P n}
        one_mem' := fun n => by
          rw [map_one, Polynomial.coeff_one]
          split_ifs with h
          · subst h
            rw [← DiamondRing.ringClass_one G hc (diamondUnit hc hv S)]
            exact AddSubgroup.subset_closure ⟨diamondUnit hc hv S, rfl⟩
          · exact zero_mem _
        mul_mem' := fun {y z} hy hz n => by
          rw [map_mul, Polynomial.coeff_mul]
          refine sum_mem fun p hp => ?_
          have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rw [← hsum]
          exact hmul (hy p.1) (hz p.2)
        zero_mem' := fun n => by
          rw [map_zero, Polynomial.coeff_zero]
          exact zero_mem _
        add_mem' := fun {y z} hy hz n => by
          rw [map_add, Polynomial.coeff_add]
          exact add_mem (hy n) (hz n)
        neg_mem' := fun {y} hy n => by
          rw [map_neg, Polynomial.coeff_neg]
          exact neg_mem (hy n) }
    intro z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hf : Ideal.Quotient.mk (DiamondRing.relationIdeal G hc (diamondUnit hc hv S)) f ∈ T := by
      induction f using FreeCommRing.induction_on with
      | neg_one =>
        rw [map_neg, map_one]
        exact T.neg_mem T.one_mem
      | of a =>
        intro n
        change ((diamondVFCoaction hc hv S).map
          (DiamondRing.ringClass G hc (diamondUnit hc hv S) a.2)).coeff n ∈ P n
        have hmem : (diamondVFCoaction hc hv S).map
            (DiamondRing.ringClass G hc (diamondUnit hc hv S) a.2) =
            Polynomial.monomial a.1 (DiamondRing.ringClass G hc (diamondUnit hc hv S) a.2) :=
          diamondRingClass_mem_piece hc hv S a.2
        rw [hmem, Polynomial.coeff_monomial]
        split_ifs with h
        · subst h
          exact AddSubgroup.subset_closure ⟨a.2, rfl⟩
        · exact zero_mem _
      | add x y hx hy =>
        rw [map_add]
        exact T.add_mem hx hy
      | mul x y hx hy =>
        rw [map_mul]
        exact T.mul_mem hx hy
    exact hf
  refine le_antisymm ?_ ?_
  · intro y hy
    have h1 := hcoeff y k
    have hy' : (diamondVFCoaction hc hv S).map y = Polynomial.monomial k y := hy
    rw [hy', Polynomial.coeff_monomial_same] at h1
    exact h1
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨A, rfl⟩
    exact diamondRingClass_mem_piece hc hv S A

omit [CharZero (VF M)] in
/-- The degree-`k` piece of `K μVF^◇[*]` is the image of `K μVF^◇[k]` under the groupification
of `DiamondRing.degreeHom`. -/
theorem diamondVFPiece_eq_range (k : ℕ) :
    diamondVFPiece hc hv S k =
      (Algebra.GrothendieckAddGroup.lift
        (DiamondRing.degreeHom G hc (diamondUnit hc hv S) k)).range := by
  refine le_antisymm ?_ ?_
  · rw [diamondVFPiece_eq_closure hc hv S k, AddSubgroup.closure_le]
    rintro _ ⟨A, rfl⟩
    refine ⟨DiamondIntegral.Section3.groupClass _ A, ?_⟩
    change Algebra.GrothendieckAddGroup.lift (DiamondRing.degreeHom G hc (diamondUnit hc hv S) k)
      (Algebra.GrothendieckAddGroup.of (vfClass G hc A)) = _
    rw [Algebra.GrothendieckAddGroup.lift_apply_of, DiamondRing.degreeHom_vfClass]
  · rintro _ ⟨z, rfl⟩
    obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
    rw [map_sub, Algebra.GrothendieckAddGroup.lift_apply_of,
      Algebra.GrothendieckAddGroup.lift_apply_of]
    exact sub_mem (diamondDegreeHom_mem_piece hc hv S a) (diamondDegreeHom_mem_piece hc hv S b)

omit [CharZero (VF M)] in
/-- The bounded lift intertwines the polynomial grading coactions of `K μRV^db[*]` and
`K μVF^◇[*]`, deduced from its action on object classes (`theorem_5_6`). -/
theorem diamondVFCoaction_comp_liftRing :
    (diamondVFCoaction hc hv S).map.comp (diamondLiftRing hc hv S) =
      (Polynomial.mapRingHom (diamondLiftRing hc hv S)).comp
        (RVBoundedGrading.coaction (BT S.base)) := by
  apply RVBoundedGrading.hom_ext (BT S.base)
  intro k a
  change (diamondVFCoaction hc hv S).map (diamondLiftRing hc hv S (RVBoundedRing.objectClass a)) =
    (RVBoundedGrading.coaction (BT S.base) (RVBoundedRing.objectClass a)).map
      (diamondLiftRing hc hv S)
  have hgen : diamondLiftRing hc hv S (RVBoundedRing.objectClass a) =
      DiamondRing.ringClass G hc (diamondUnit hc hv S) (diamondLiftObject hc hv S a) := by
    rw [← DiamondRing.degreeHom_vfClass]
    exact (theorem_5_6 hc hv S).2.2.1 a
  rw [RVBoundedGrading.coaction_class, Polynomial.map_monomial, hgen]
  exact diamondRingClass_mem_piece hc hv S (diamondLiftObject hc hv S a)

omit [CharZero (VF M)] in
/-- The bounded lift maps every homogeneous element of degree `k` in `K μRV^db[*]` into the
degree-`k` piece of `K μVF^◇[*]`. -/
theorem diamondLiftRing_mem_piece {k : ℕ} {x : RVBoundedRing.Ring (BT S.base)}
    (hx : x ∈ diamondRVPiece S k) :
    diamondLiftRing hc hv S x ∈ diamondVFPiece hc hv S k := by
  change (diamondVFCoaction hc hv S).map (diamondLiftRing hc hv S x) =
    Polynomial.monomial k (diamondLiftRing hc hv S x)
  have h := RingHom.congr_fun (diamondVFCoaction_comp_liftRing hc hv S) x
  change (diamondVFCoaction hc hv S).map (diamondLiftRing hc hv S x) =
    (RVBoundedGrading.coaction (BT S.base) x).map (diamondLiftRing hc hv S) at h
  have hx' : RVBoundedGrading.coaction (BT S.base) x = Polynomial.monomial k x := hx
  rw [h, hx', Polynomial.map_monomial]

omit [CharZero (VF M)] in
/-- The bounded lift as a graded ring homomorphism `K μRV^db[*] →+*ᵍ K μVF^◇[*]`. -/
def diamondLiftGraded :
    GradedRingHom (diamondRVPiece S) (diamondVFPiece hc hv S) where
  toRingHom := diamondLiftRing hc hv S
  map_mem := diamondLiftRing_mem_piece hc hv S

omit [CharZero (VF M)] in
/-- In each degree `k`, the bounded lift maps `diamondRVPiece S k` surjectively onto
`diamondVFPiece hc hv S k`. -/
theorem diamondLiftRing_piece_surjective (k : ℕ)
    {y : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma}
    (hy : y ∈ diamondVFPiece hc hv S k) :
    ∃ x ∈ diamondRVPiece S k, diamondLiftRing hc hv S x = y := by
  obtain ⟨x, hx⟩ := (theorem_5_6 hc hv S).2.1 y
  refine ⟨(RVBoundedGrading.coaction (BT S.base) x).coeff k,
    (RVBoundedGrading.gradingCoaction (BT S.base)).coefficient_mem x k, ?_⟩
  have h := congrArg (fun p => p.coeff k)
    (RingHom.congr_fun (diamondVFCoaction_comp_liftRing hc hv S) x)
  change ((diamondVFCoaction hc hv S).map (diamondLiftRing hc hv S x)).coeff k =
    ((RVBoundedGrading.coaction (BT S.base) x).map (diamondLiftRing hc hv S)).coeff k at h
  have hy' : (diamondVFCoaction hc hv S).map y = Polynomial.monomial k y := hy
  rw [Polynomial.coeff_map, hx, hy', Polynomial.coeff_monomial_same] at h
  exact h.symm

omit [CharZero (VF M)] in
/-- Polynomial grading coaction on `K μRV^db[*] / J_var`, descended along the homogeneous
ideal `J_var`. -/
def diamondQRVCoaction :
    PolynomialCoactionGrading.Coaction (Theorem726.QRV S.base) :=
  (RVBoundedGrading.gradingCoaction (BT S.base)).quotient
    (RelativeAnnularGenerators.manuscriptIdeal (BT S.base))
    ((RVBoundedGrading.gradingCoaction (BT S.base)).homogeneous_ideal_coefficients _
      (by
        rw [← RelativeAnnularConverse.ideal_eq_manuscriptIdeal]
        exact FunctionalApertureCompatibility.ideal_homogeneous _))

omit [CharZero (VF M)] in
/-- The degree-`k` piece of `K μRV^db[*] / J_var`. -/
def diamondQRVPiece (k : ℕ) : AddSubgroup (Theorem726.QRV S.base) :=
  (diamondQRVCoaction S).piece k

omit [CharZero (VF M)] in
/-- `K μRV^db[*] / J_var` is a `ℕ`-graded commutative ring with pieces `diamondQRVPiece S`. -/
instance diamondQRVGradedRing : GradedRing (diamondQRVPiece S) :=
  (diamondQRVCoaction S).grading

omit [CharZero (VF M)] in
/-- The quotient projection `K μRV^db[*] → K μRV^db[*] / J_var` preserves the grading. -/
theorem diamondQRV_mk_mem_piece {k : ℕ} {x : RVBoundedRing.Ring (BT S.base)}
    (hx : x ∈ diamondRVPiece S k) :
    Ideal.Quotient.mk (RelativeAnnularGenerators.manuscriptIdeal (BT S.base)) x ∈
      diamondQRVPiece S k :=
  (RVBoundedGrading.gradingCoaction (BT S.base)).quotient_mem _ _ hx

omit [CharZero (VF M)] in
private theorem diamondQRVCoaction_comp_integral :
    (diamondQRVCoaction S).map.comp (diamondIntegral hc hv S).toRingHom =
      (Polynomial.mapRingHom (diamondIntegral hc hv S).toRingHom).comp
        (diamondVFCoaction hc hv S).map := by
  apply DiamondRing.hom_ext
  intro k A
  obtain ⟨a, ha⟩ := exists_diamond_chart_lift hc hv S A
  have hA : DiamondRing.ringClass G hc (diamondUnit hc hv S) A =
      diamondLiftRing hc hv S (RVBoundedRing.objectClass a) := by
    rw [DiamondRing.ringClass_iso G hc _ ha, ← DiamondRing.degreeHom_vfClass]
    exact ((theorem_5_6 hc hv S).2.2.1 a).symm
  have hint : diamondIntegral hc hv S (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) =
      Ideal.Quotient.mk (RelativeAnnularGenerators.manuscriptIdeal (BT S.base))
        (RVBoundedRing.objectClass a) := by
    rw [hA, ← diamondIntegral_symm_mk hc hv S, RingEquiv.apply_symm_apply]
  change (diamondQRVCoaction S).map
      (diamondIntegral hc hv S (DiamondRing.ringClass G hc (diamondUnit hc hv S) A)) =
    ((diamondVFCoaction hc hv S).map
      (DiamondRing.ringClass G hc (diamondUnit hc hv S) A)).map
      (diamondIntegral hc hv S).toRingHom
  have hmem : (diamondVFCoaction hc hv S).map
      (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) =
      Polynomial.monomial k (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) :=
    diamondRingClass_mem_piece hc hv S A
  rw [hmem, Polynomial.map_monomial]
  change (diamondQRVCoaction S).map
      (diamondIntegral hc hv S (DiamondRing.ringClass G hc (diamondUnit hc hv S) A)) =
    Polynomial.monomial k
      (diamondIntegral hc hv S (DiamondRing.ringClass G hc (diamondUnit hc hv S) A))
  rw [hint]
  exact diamondQRV_mk_mem_piece S (RVBoundedGrading.class_mem (BT S.base) a)

omit [CharZero (VF M)] in
/-- The bounded integral `∫^◇ : K μVF^◇[*] ≃+* K μRV^db[*] / J_var` preserves the grading
in both directions. -/
theorem diamondIntegral_mem_piece_iff {k : ℕ}
    {y : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma} :
    diamondIntegral hc hv S y ∈ diamondQRVPiece S k ↔ y ∈ diamondVFPiece hc hv S k := by
  have h := RingHom.congr_fun (diamondQRVCoaction_comp_integral hc hv S) y
  change (diamondQRVCoaction S).map (diamondIntegral hc hv S y) =
    ((diamondVFCoaction hc hv S).map y).map (diamondIntegral hc hv S).toRingHom at h
  change (diamondQRVCoaction S).map (diamondIntegral hc hv S y) =
      Polynomial.monomial k ((diamondIntegral hc hv S).toRingHom y) ↔
    (diamondVFCoaction hc hv S).map y = Polynomial.monomial k y
  rw [h, ← Polynomial.map_monomial (f := (diamondIntegral hc hv S).toRingHom)]
  exact (Polynomial.map_injective _ (diamondIntegral hc hv S).injective).eq_iff

omit [CharZero (VF M)] in
/-- The bounded integral maps the degree-`k` piece of `K μVF^◇[*]` into the degree-`k` piece
of `K μRV^db[*] / J_var`. -/
theorem diamondIntegral_mem_piece {k : ℕ}
    {y : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma} (hy : y ∈ diamondVFPiece hc hv S k) :
    diamondIntegral hc hv S y ∈ diamondQRVPiece S k :=
  (diamondIntegral_mem_piece_iff hc hv S).mpr hy

omit [CharZero (VF M)] in
/-- The lift induced on `K μRV^db[*] / J_var` maps the degree-`k` piece of `K μRV^db[*] / J_var`
into the degree-`k` piece of `K μVF^◇[*]`. -/
theorem diamondIntegral_symm_mem_piece {k : ℕ} {q : Theorem726.QRV S.base}
    (hq : q ∈ diamondQRVPiece S k) :
    (diamondIntegral hc hv S).symm q ∈ diamondVFPiece hc hv S k :=
  (diamondIntegral_mem_piece_iff hc hv S).mp (by
    simpa only [RingEquiv.apply_symm_apply] using hq)

omit [CharZero (VF M)] in
/-- The bounded integral as a graded ring homomorphism
`K μVF^◇[*] →+*ᵍ K μRV^db[*] / J_var`. -/
def diamondIntegralGraded :
    GradedRingHom (diamondVFPiece hc hv S) (diamondQRVPiece S) where
  toRingHom := (diamondIntegral hc hv S).toRingHom
  map_mem := diamondIntegral_mem_piece hc hv S

omit [CharZero (VF M)] in
/-- The lift on the quotient as a graded ring homomorphism
`K μRV^db[*] / J_var →+*ᵍ K μVF^◇[*]`, inverse to `diamondIntegralGraded`. -/
def diamondLiftQuotGraded :
    GradedRingHom (diamondQRVPiece S) (diamondVFPiece hc hv S) where
  toRingHom := (diamondIntegral hc hv S).symm.toRingHom
  map_mem := diamondIntegral_symm_mem_piece hc hv S

omit [CharZero (VF M)] in
/-- Compatibility of `diamondVFPiece` with diamond-integral's `Theorem726.theorem_7_26_graded`
and `RelativeAnnularQuotient.piece`. -/
theorem theorem_7_26_graded_mem_iff {k : ℕ}
    {y : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma} :
    Theorem726.theorem_7_26_graded G S.model00 hc S.uncountable S.saturated hv S.base S.small
      S.nontrivialDefinableGamma S.fieldBase (S.fieldBase_nontrivial hv) y ∈
        RelativeAnnularQuotient.piece (BT S.base) k ↔ y ∈ diamondVFPiece hc hv S k := by
  let e := Theorem726.theorem_7_26_graded G S.model00 hc S.uncountable S.saturated hv S.base
    S.small S.nontrivialDefinableGamma S.fieldBase (S.fieldBase_nontrivial hv)
  have hcomp :
      (RelativeAnnularQuotient.coaction (BT S.base)).map.comp e.toRingHom =
        (Polynomial.mapRingHom e.toRingHom).comp (diamondVFCoaction hc hv S).map := by
    apply DiamondRing.hom_ext
    intro m A
    change (RelativeAnnularQuotient.coaction (BT S.base)).map
        (e (DiamondRing.ringClass G hc (diamondUnit hc hv S) A)) =
      ((diamondVFCoaction hc hv S).map
        (DiamondRing.ringClass G hc (diamondUnit hc hv S) A)).map e.toRingHom
    have hmem : (diamondVFCoaction hc hv S).map
        (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) =
        Polynomial.monomial m (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) :=
      diamondRingClass_mem_piece hc hv S A
    rw [hmem, Polynomial.map_monomial]
    exact Theorem726.theorem_7_26_graded_mem G S.model00 hc S.uncountable S.saturated hv S.base
      S.small S.nontrivialDefinableGamma S.fieldBase (S.fieldBase_nontrivial hv) A
  have h := RingHom.congr_fun hcomp y
  change (RelativeAnnularQuotient.coaction (BT S.base)).map (e y) =
    ((diamondVFCoaction hc hv S).map y).map e.toRingHom at h
  change (RelativeAnnularQuotient.coaction (BT S.base)).map (e y) =
      Polynomial.monomial k (e.toRingHom y) ↔
    (diamondVFCoaction hc hv S).map y = Polynomial.monomial k y
  rw [h, ← Polynomial.map_monomial (f := e.toRingHom)]
  exact (Polynomial.map_injective _ e.injective).eq_iff

omit [CharZero (VF M)] in
/-- **Theorem 5.6 (graded homomorphism and graded isomorphism).** With the gradings
`diamondRVPiece S` of `K μRV^db[*]`, `diamondVFPiece hc hv S` of `K μVF^◇[*]`, and
`diamondQRVPiece S` of `K μRV^db[*] / J_var`:
1. `diamondLiftRing` maps `diamondRVPiece S k` into `diamondVFPiece hc hv S k` for every `k`
   (bundled as `diamondLiftGraded`), and is surjective in each degree `k`;
2. `diamondVFPiece hc hv S k` is the image of `K μVF^◇[k]` under the groupification of
   `DiamondRing.degreeHom` (and equals the subgroup generated by degree-`k` object classes);
3. the quotient map `K μRV^db[*] → K μRV^db[*] / J_var` maps degree `k` into degree `k`;
4. the bounded integral `diamondIntegral : K μVF^◇[*] ≃+* K μRV^db[*] / J_var` and its inverse
   preserve the grading in every degree `k` (bundled as `diamondIntegralGraded` and
   `diamondLiftQuotGraded`). -/
theorem theorem_5_6_graded :
    (∀ {k : ℕ} {x : RVBoundedRing.Ring (BT S.base)},
      x ∈ diamondRVPiece S k → diamondLiftRing hc hv S x ∈ diamondVFPiece hc hv S k) ∧
    (∀ k : ℕ, ∀ y ∈ diamondVFPiece hc hv S k,
      ∃ x ∈ diamondRVPiece S k, diamondLiftRing hc hv S x = y) ∧
    (∀ k : ℕ, diamondVFPiece hc hv S k =
      (Algebra.GrothendieckAddGroup.lift
        (DiamondRing.degreeHom G hc (diamondUnit hc hv S) k)).range) ∧
    (∀ {k : ℕ} {x : RVBoundedRing.Ring (BT S.base)},
      x ∈ diamondRVPiece S k →
        Ideal.Quotient.mk (RelativeAnnularGenerators.manuscriptIdeal (BT S.base)) x ∈
          diamondQRVPiece S k) ∧
    (∀ {k : ℕ} {y : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
        S.nontrivialDefinableGamma},
      diamondIntegral hc hv S y ∈ diamondQRVPiece S k ↔ y ∈ diamondVFPiece hc hv S k) ∧
    (∀ {k : ℕ} {q : Theorem726.QRV S.base},
      q ∈ diamondQRVPiece S k → (diamondIntegral hc hv S).symm q ∈ diamondVFPiece hc hv S k) :=
  ⟨fun hx => diamondLiftRing_mem_piece hc hv S hx,
    fun k _ hy => diamondLiftRing_piece_surjective hc hv S k hy,
    fun k => diamondVFPiece_eq_range hc hv S k,
    fun hx => diamondQRV_mk_mem_piece S hx,
    fun {_ _} => diamondIntegral_mem_piece_iff hc hv S,
    fun hq => diamondIntegral_symm_mem_piece hc hv S hq⟩

omit [CharZero (VF M)] in
include hc in
/-- The two unbounded measured RV retractions land in the measured residue quotient.
This quotient imposes the value-fibre relations and kills `RESMeasuredReduction.affineClass`,
the sum of the residue torus class and the degree-one residue point class in `RESChartRing`.
Both maps kill `pClass`, the degree-one point minus
the sharp lift of the positive value-group ray with trivial form. -/
theorem input_unbounded_retraction :
    ∃ E_g E_b :
        GradedRingHom (RVGrading.gradedPiece (BT S.base))
          (RESReductionGradings.measuredPiece (BT S.base)),
      E_g ≠ E_b ∧
      E_g (RVMeasuredSpecialClasses.pClass (BT S.base)) = 0 ∧
      E_b (RVMeasuredSpecialClasses.pClass (BT S.base)) = 0 ∧
      (∀ x : RESChartRing.Ring (BT S.base),
        E_g (RVChartMaps.ofRES (BT S.base) x) = RESMeasuredReduction.quotient (BT S.base) x ∧
        E_b (RVChartMaps.ofRES (BT S.base) x) = RESMeasuredReduction.quotient (BT S.base) x) ∧
      E_g (RVMeasuredSpecialClasses.hClass (BT S.base)) =
        RESMeasuredReduction.pointClass (BT S.base) ∧
      E_b (RVMeasuredSpecialClasses.hClass (BT S.base)) = 0 ∧
      RESMeasuredReduction.quotient (BT S.base) (RESMeasuredReduction.affineClass (BT S.base)) =
        0 := by
  have hγ : Cardinal.mk (BT S.base).gamma < S.κ := by
    change Cardinal.mk (∅ : Set (Γ M)) < S.κ
    rw [Cardinal.mk_eq_zero]
    exact Cardinal.aleph0_pos.trans S.uncountable
  obtain ⟨E_g, E_b, hne, hpg, hpb, hres, hhg, hhb⟩ :=
    Section3LinkedRetractionStatements.proposition_4_7_discharged hc S.model00
      S.uncountable.le S.saturated (BT S.base) S.small hγ S.nontrivialDefinableGamma
  refine ⟨E_g, E_b, hne, hpg, hpb, hres, hhg, hhb, ?_⟩
  rw [RESMeasuredReduction.affineClass, map_add]
  exact RESMeasuredReduction.torus_plus_point_zero (BT S.base)

/-! ## Forgetting proper invariance -/

omit [CharZero (VF M)] in
private theorem measuredData_eq {k r : ℕ}
    {D E : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) k r)}
    (hDE : D.carrier = E.carrier)
    (f : GammaGroundVolumeForm hc S.toGammaGroundContext.base D)
    (g : GammaGroundVolumeForm hc S.toGammaGroundContext.base E)
    (hD : ∀ a, {t | (a, t) ∈ D.carrier}.Finite)
    (hE : ∀ a, {t | (a, t) ∈ E.carrier}.Finite)
    (hform : ∀ (p : D) (q : E), p.val = q.val →
      gammaGroundFormValue f p = gammaGroundFormValue g q) :
    (⟨r, D, hD, f⟩ : Obj hc S k) = ⟨r, E, hE, g⟩ := by
  have h : D = E := gammaGroundDefSet_eq_of_carrier_eq hDE
  subst E
  have hfg : f = g := by
    apply GammaGroundMap.ext
    intro p
    apply Subtype.ext
    exact (Equiv.cast (gammaCarrier hc)).injective (hform p p rfl)
  subst g
  rfl

/-- A proper-invariant isomorphism gives an isomorphism of the full measured objects. -/
theorem forgetMVF_iso {k : ℕ} {A B : DiamondCategory.VFObject (S.base : Set M) k}
    (h : Isomorphic G A B) :
    Nonempty (GammaGroundMeasuredVFHom S.uncountable.le S.saturated S.small hv
      (Corollary727.forgetMVF S.toGammaGroundContext hc A)
      (Corollary727.forgetMVF S.toGammaGroundContext hc B)) := by
  let C := S.toGammaGroundContext
  obtain ⟨Φ⟩ := h
  cases k with
  | zero =>
    exact ⟨(⟨⟨GammaGroundMap.ofReal Φ.map, Φ.bijective⟩,
      fun a => Proposition724Zero.morphism_form Φ a⟩ :
        GammaGroundZeroMeasuredVFHom (Corollary727.forgetMVF C hc A)
          (Corollary727.forgetMVF C hc B))⟩
  | succ k =>
    have hn := Nat.zero_lt_succ k
    obtain ⟨g, hg, _⟩ := (Corollary727.essentialOf C hc Φ).exists_pointwise_preserving
      C.uncountable.le C.saturated C.small_real hv hn
      (Corollary727.forgetMVF C hc A).form (Corollary727.forgetMVF C hc B).form
      (Corollary727.essentialOf_preserves C hc Φ)
    exact ⟨gammaGroundMeasuredOfRepresentative C.uncountable.le C.saturated
      C.small_real hv hn ⟨g, hg⟩⟩

omit [CharZero (VF M)] in
/-- Forgetting proper invariance preserves the ordered blocks and form of a product. -/
theorem forgetMVF_product {k l : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k)
    (B : DiamondCategory.VFObject (S.base : Set M) l) :
    Corollary727.forgetMVF S.toGammaGroundContext hc (DiamondProduct.VFObject.product hc A B) =
      (Corollary727.forgetMVF S.toGammaGroundContext hc A).product
        (Corollary727.forgetMVF S.toGammaGroundContext hc B) := by
  let C := S.toGammaGroundContext
  let U := Corollary727.forgetMVF C hc A
  let V := Corollary727.forgetMVF C hc B
  apply measuredData_eq hc S
  · ext p
    exact (mem_mixedProductDomain A.carrier B.carrier p).trans
      (mem_gammaGroundMixedProductDomain U.domain V.domain p).symm
  · intro p q hpq
    change gammaMapValue (DiamondProduct.productForm hc A B) p =
      gammaGroundFormValue (U.product V).form q
    rcases p with ⟨⟨x, t⟩, hp⟩
    rw [DiamondProduct.productForm_value, GammaGroundMeasuredVFData.product_form]
    have hq := gammaMixedUnpack_value U.domain V.domain q
    congr 1
    · apply congrArg (gammaGroundFormValue U.form)
      apply Subtype.ext
      exact (congrArg (fun z : Mixed M (k + l) (A.labels + B.labels) =>
        (z.1 ∘ Fin.castAdd l, z.2 ∘ Fin.castAdd B.labels)) hpq).trans
          (congrArg Prod.fst hq).symm
    · apply congrArg (gammaGroundFormValue V.form)
      apply Subtype.ext
      exact (congrArg (fun z : Mixed M (k + l) (A.labels + B.labels) =>
        (z.1 ∘ Fin.natAdd k, z.2 ∘ Fin.natAdd A.labels)) hpq).trans
          (congrArg Prod.snd hq).symm

omit [CharZero (VF M)] in
/-- Forgetting proper invariance commutes with restriction. -/
theorem forgetMVF_restrict {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k)
    (X : DefSet (rawMixedSpace (M := M) k A.labels) (S.base : Set M))
    (hX : X.carrier ⊆ A.carrier.carrier) (hP : ProperInvariant (S.base : Set M) X.carrier) :
    Corollary727.forgetMVF S.toGammaGroundContext hc (restrictObject A X hX hP) =
      (Corollary727.forgetMVF S.toGammaGroundContext hc A).restrict
        (GammaGroundDefSet.ofReal X) hX := rfl

omit [CharZero (VF M)] in
/-- Forgetting proper invariance commutes with taking the complementary piece. -/
theorem forgetMVF_compl {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k)
    (X : DefSet (rawMixedSpace (M := M) k A.labels) (S.base : Set M))
    (hP : ProperInvariant (S.base : Set M) X.carrier) :
    Corollary727.forgetMVF S.toGammaGroundContext hc (complObject A X hP) =
      (Corollary727.forgetMVF S.toGammaGroundContext hc A).restrict
        ((Corollary727.forgetMVF S.toGammaGroundContext hc A).domain.sdiff
          (GammaGroundDefSet.ofReal X)) (fun _ h => h.1) := rfl

omit [CharZero (VF M)] in
/-- The forgotten empty object is the empty object of the full measured category. -/
theorem forgetMVF_empty (k : ℕ) :
    Corollary727.forgetMVF S.toGammaGroundContext hc (emptyObject hc k) =
      GammaGroundMeasuredVFData.empty hc S.toGammaGroundContext.base k := by
  apply measuredData_eq hc S rfl
  exact fun p _ _ => False.elim p.property

omit [CharZero (VF M)] in
/-- The forgotten unit has no labels, has full carrier in degree zero and has form one. -/
theorem forgetMVF_unit :
    Corollary727.forgetMVF S.toGammaGroundContext hc (diamondUnit hc hv S) =
      GammaGroundMeasuredVFData.unit hc S.toGammaGroundContext.base := by
  apply measuredData_eq hc S
  · exact Corollary727Rings.one_carrier G S.toGammaGroundContext hc hv S.nontrivialDefinableGamma
  · intro p q _
    exact (show gammaGroundFormValue _ p = 1 from rfl).trans
      (gammaGroundOneForm_value _ q).symm

omit [CharZero (VF M)] in
/-- The forgotten lift is the full measured lift of the forgotten RV object. -/
theorem forgetMVF_chartLift {k : ℕ} (a : BoundedClasses.Obj (BT S.base) k) :
    Corollary727.forgetMVF S.toGammaGroundContext hc (diamondLiftObject hc hv S a) =
      gammaGroundMeasuredObjectLift (Corollary727.forgetMRV S.toGammaGroundContext hc
        (LiftClasses.dbObj hc S.model00 S.uncountable S.saturated S.base S.small
          S.nontrivialDefinableGamma a).1) :=
  Corollary727.forgetMVF_lift S.toGammaGroundContext hc _ _

/-- The forgetful maps preserve the measured VF class under isomorphism, preserve
products and scissors, commute with lifts and send the unit and empty objects to their
respective classes. The product and scissor compatibilities hold on objects. -/
theorem input_diamond_forgetful :
    let C := S.toGammaGroundContext
    let F := @Corollary727.forgetMVF M _ _ C hc
    (∀ {k : ℕ} {A B : DiamondCategory.VFObject (S.base : Set M) k}, Isomorphic G A B →
      gammaGroundMeasuredVFSemiringClass C hc hv (F A) =
        gammaGroundMeasuredVFSemiringClass C hc hv (F B)) ∧
    (∀ {k l : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k)
      (B : DiamondCategory.VFObject (S.base : Set M) l),
      gammaGroundMeasuredVFSemiringClass C hc hv (F (DiamondProduct.VFObject.product hc A B)) =
        gammaGroundMeasuredVFSemiringClass C hc hv (F A) *
          gammaGroundMeasuredVFSemiringClass C hc hv (F B)) ∧
    (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k)
      (X : DefSet (rawMixedSpace (M := M) k A.labels) (S.base : Set M))
      (hX : X.carrier ⊆ A.carrier.carrier) (hP : ProperInvariant (S.base : Set M) X.carrier),
      F (restrictObject A X hX hP) = (F A).restrict (GammaGroundDefSet.ofReal X) hX) ∧
    (∀ {k : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k)
      (hP : ProperInvariant (S.base : Set M) (rvLift U.object).carrier),
      F (liftObject U hP) = gammaGroundMeasuredObjectLift (Corollary727.forgetMRV C hc U)) ∧
    gammaGroundMeasuredVFSemiringClass C hc hv (F (diamondUnit hc hv S)) = 1 ∧
    ∀ k, gammaGroundMeasuredVFSemiringClass C hc hv (F (emptyObject hc k)) = 0 := by
  dsimp only
  refine ⟨?_, ?_, forgetMVF_restrict hc S, ?_, ?_, ?_⟩
  · intro k A B h
    have h' := Corollary727.forgetMVF_class_iso S.toGammaGroundContext hc hv h
    simpa only [gammaGroundMeasuredVFKPlusToSemiring_class] using
      congrArg (gammaGroundMeasuredVFKPlusToSemiring S.toGammaGroundContext hc hv) h'
  · intro k l A B
    rw [forgetMVF_product, gammaGroundMeasuredVFSemiringClass_product]
  · intro k U hP
    exact Corollary727.forgetMVF_lift S.toGammaGroundContext hc U hP
  · rw [forgetMVF_unit, gammaGroundMeasuredVFSemiringClass_unit]
  · intro k
    rw [forgetMVF_empty, gammaGroundMeasuredVFSemiringClass_empty]

/-! ## Bounds in the value group of the base -/

open DiamondIntegral.Section2.GammaStable
open DiamondIntegral.Section2 (mixedTuple mixedGammaGraph)
open SpecialTransformations.ModelTheory (definable_binary_at definable_forall_one)

omit [CharZero (VF M)] in
private theorem baseGamma_exists_lt_one :
    ∃ g ∈ S.valueSubgroup, g < 1 := by
  obtain ⟨g, hg, hne⟩ := S.isBase.nontrivial
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨g, hg, h⟩
  · exact ⟨g⁻¹, S.valueSubgroup.inv_mem hg, Left.inv_lt_one_iff.mpr h⟩

omit [CharZero (VF M)] in
private theorem baseGamma_min_mem {x y : Γ M} (hx : x ∈ S.valueSubgroup)
    (hy : y ∈ S.valueSubgroup) : min x y ∈ S.valueSubgroup :=
  (min_choice x y).elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)

omit [CharZero (VF M)] in
private theorem halfspaceBoolean_constant_below {X : Set (Fin 1 → Γ M)}
    (hX : HalfspaceBoolean (valueGroup (S.base : Set M)) X) :
    ∃ g ∈ S.valueSubgroup, ∀ x ≤ g, ((fun _ => x) ∈ X ↔ (fun _ => g) ∈ X) := by
  induction hX with
  | halfspace w δ hδ =>
    obtain ⟨b, hb, hb₁⟩ := baseGamma_exists_lt_one S
    let d := min (min 1 δ) δ⁻¹
    have hd : d ∈ S.valueSubgroup :=
      baseGamma_min_mem S (baseGamma_min_mem S S.valueSubgroup.one_mem hδ)
        (S.valueSubgroup.inv_mem hδ)
    let g := b * d
    have hg : g < d := by
      simpa only [g, one_mul] using mul_lt_mul_left hb₁ d
    have bounds (x : Γ M) (hx : x ≤ g) : x < 1 ∧ x < δ ∧ x < δ⁻¹ :=
      ⟨(hx.trans_lt hg).trans_le ((min_le_left _ _).trans (min_le_left _ _)),
        (hx.trans_lt hg).trans_le ((min_le_left _ _).trans (min_le_right _ _)),
        (hx.trans_lt hg).trans_le (min_le_right _ _)⟩
    refine ⟨g, S.valueSubgroup.mul_mem hb hd, fun x hx => ?_⟩
    simp only [Set.mem_ofPred_eq, Fin.prod_univ_one]
    cases hw : w 0 with
    | ofNat n =>
      change x ^ n ≤ δ ↔ g ^ n ≤ δ
      by_cases hn : n = 0
      · simp only [hn, pow_zero]
      · have hpow (y : Γ M) (hy : y ≤ g) : y ^ n ≤ δ := by
          have h := bounds y hy
          exact (by simpa only [pow_one] using
            pow_le_pow_right_of_le_one' h.1.le (Nat.pos_of_ne_zero hn) :
              y ^ n ≤ y).trans h.2.1.le
        exact iff_of_true (hpow x hx) (hpow g le_rfl)
    | negSucc n =>
      have hpow (y : Γ M) (hy : y ≤ g) : ¬ y ^ Int.negSucc n ≤ δ := by
        have h := bounds y hy
        have hp : y ^ (n + 1) ≤ y := by
          simpa only [pow_one] using
            pow_le_pow_right_of_le_one' h.1.le (Nat.zero_lt_succ n)
        rw [zpow_negSucc]
        have hinv := inv_lt_inv_iff.mpr (hp.trans_lt h.2.2)
        exact not_le_of_gt (by simpa only [inv_inv] using hinv)
      exact iff_of_false (hpow x hx) (hpow g le_rfl)
  | compl _ ih =>
    obtain ⟨g, hg, h⟩ := ih
    exact ⟨g, hg, fun x hx => not_congr (h x hx)⟩
  | inter _ _ ihD ihE =>
    obtain ⟨d, hd, hD⟩ := ihD
    obtain ⟨e, he, hE⟩ := ihE
    let g := min d e
    exact ⟨g, baseGamma_min_mem S hd he, fun x hx =>
      and_congr
        ((hD x (hx.trans (min_le_left _ _))).trans (hD g (min_le_left _ _)).symm)
        ((hE x (hx.trans (min_le_right _ _))).trans (hE g (min_le_right _ _)).symm)⟩
  | univ => exact ⟨1, S.valueSubgroup.one_mem, fun _ _ => Iff.rfl⟩

omit [CharZero (VF M)] in
include hc in
/-- A nonempty definable initial segment of the value group contains a value of the base. -/
private theorem exists_baseGamma_of_lower_set (X : Set (Γ M)) (hne : X.Nonempty)
    (hLower : IsLowerSet X)
    (hX : (S.base : Set M).Definable LRV (codeSet {z : Fin 1 → Γ M | z 0 ∈ X})) :
    ∃ g ∈ S.valueSubgroup, g ∈ X := by
  obtain ⟨g, hg, h⟩ := halfspaceBoolean_constant_below S
    ((SpecializingHK.PaperI.fact_2_14_2 hc S S.base _).mp hX)
  obtain ⟨x, hx⟩ := hne
  exact ⟨g, hg, (h (min x g) (min_le_right _ _)).mp (hLower (min_le_left _ _) hx)⟩

omit [CharZero (VF M)] in
private theorem compare_all_definable (E : Set (Fin 1 → M))
    (hE : (S.base : Set M).Definable LRV E) (R : M → M → Prop)
    (hR : (S.base : Set M).Definable₂ LRV {p | R p.1 p.2}) :
    (S.base : Set M).Definable LRV
      {z : Fin 1 → M | ∀ y : M, (fun _ : Fin 1 => y) ∈ E → R (z 0) y} := by
  apply definable_forall_one
  have h := (hE.preimage_comp (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1)).compl.union
    (definable_binary_at hR (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0))
  convert h using 1
  ext z
  have hz : z ∘ (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1) = fun _ => z (.inr 0) :=
    funext fun i => congrArg (z ∘ Sum.inr) (Subsingleton.elim i 0)
  rw [Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, hz]
  exact imp_iff_not_or

omit [CharZero (VF M)] in
private theorem boundCodes_definable {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) :
    (S.base : Set M).Definable LRV (codeSet
      {z : Fin 1 → Γ M | ∀ p : A.carrier,
        (∀ i, (z 0).val ≤ vfValue (p.val.1 i)) ∧ z 0 ≤ gammaMapValue A.form p}) := by
  let ω := gammaFormExtension A.form
  let V := {z : Fin 1 → M | z 0 ∈ Values.gammaPullback (ω '' A.carrier.carrier)}
  have hV : (S.base : Set M).Definable LRV V := by
    rw [show V = (fun z => z ∘ Sum.inr) '' mixedGammaGraph A.carrier.carrier ω from
      (mixedGammaGraph_image_codes A.carrier.carrier ω).symm]
    exact (gammaFormExtension_graph_definable A.form).image_comp Sum.inr
  let U (i : Fin k) : Set (Fin 1 → M) :=
    (fun z : Fin (k + A.labels) → M => z ∘ (fun _ : Fin 1 => Fin.castAdd A.labels i)) ''
      (mixedTuple '' A.carrier.carrier)
  have hU (i : Fin k) : (S.base : Set M).Definable LRV (U i) :=
    (mixed_tuple_image_definable _ _ A.carrier.definable).image_comp _
  have hform := compare_all_definable S V hV iLe (raw_le_definable _)
  have hvf (i : Fin k) := compare_all_definable S (U i) (hU i)
    (fun a b => iLe a (iRv b))
    (rvCode_compare_definable (Set.DefinableFun.proj (L := LRV) (i := (0 : Fin 2)))
      (rv_scalarCode_definable (Set.DefinableFun.proj (L := LRV) (i := (1 : Fin 2)))))
  convert (nonzero_rv_definable (S.base : Set M)).inter
    ((Set.definable_iInter_of_finite hvf).inter hform) using 1
  ext z
  change (GammaSyntax.Proper z ∧ ∀ p : A.carrier, _ ∧ _) ↔
    (NonzeroRV (z 0) ∧ _ ∈ ⋂ i, _ ∧ _)
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  have hz : GammaSyntax.Proper z ↔ NonzeroRV (z 0) :=
    ⟨fun h => h 0, fun h i => Subsingleton.elim 0 i ▸ h⟩
  rw [← hz]
  apply and_congr_right
  intro h
  have hcoord (i : Fin k) (y : M) :
      (fun _ : Fin 1 => y) ∈ U i ↔ ∃ p : A.carrier, (p.val.1 i).val = y := by
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hp'⟩
      exact ⟨⟨p, hp⟩, by
        simpa only [Function.comp_apply, mixedTuple, Fin.append_left, vfValues]
          using congrFun hp' 0⟩
    · rintro ⟨p, rfl⟩
      refine ⟨mixedTuple p.val, ⟨p.val, p.property, rfl⟩, ?_⟩
      funext j
      simp only [Function.comp_apply, mixedTuple, Fin.append_left]
      rfl
  have hvfLe (p : A.carrier) (i : Fin k) :
      (GammaSyntax.decode z 0).val ≤ vfValue (p.val.1 i) ↔
        iLe (z 0) (iRv (p.val.1 i).val) := by
    rw [decode_val h]
    exact Values.vrv_le_iff (properCode h 0) (DiamondIntegral.Section2.rv M (p.val.1 i))
  have hformLe (p : A.carrier) (y : M) (hy : NonzeroRV y) (he : codeValue y = ω p.val) :
      GammaSyntax.decode z 0 ≤ gammaMapValue A.form p ↔ iLe (z 0) y := by
    have hω : ω p.val = gammaMapValue A.form p := gammaFormExtension_at A.form p
    rw [← hω, ← he]
    exact (original_le_codeValue_iff (z 0) y (h 0) hy).symm
  constructor
  · intro hz'
    refine ⟨fun i y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨p, rfl⟩ := (hcoord i y).mp hy
      exact (hvfLe p i).mp ((hz' p).1 i)
    · have hy₀ : NonzeroRV y := ⟨hy.1, hy.2.1⟩
      obtain ⟨p, hp, he⟩ := (gammaPullback_mem_codeValue_iff _ _ hy₀).mp hy
      exact (hformLe ⟨p, hp⟩ y hy₀ he.symm).mp (hz' ⟨p, hp⟩).2
  · rintro ⟨hvf', hform'⟩ p
    refine ⟨fun i => (hvfLe p i).mpr (hvf' i _ ((hcoord i _).mpr ⟨p, rfl⟩)), ?_⟩
    obtain ⟨y, hy, he⟩ := EndpointLogic.codeValue_surjective (ω p.val)
    exact (hformLe p y hy he).mpr
      (hform' y ((gammaPullback_mem_codeValue_iff _ _ hy).mpr ⟨p.val, p.property, he.symm⟩))

omit [CharZero (VF M)] in
include hv in
/-- VF coordinates and form values of a proper-invariant object have a common lower bound
in `Γ(S)`. Corollary 6.23 supplies the ambient bound on the form. -/
theorem input_diamond_boundedness {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) :
    IsBounded hc S (Corollary727.forgetMVF S.toGammaGroundContext hc A) := by
  let ω := gammaFormExtension A.form
  have hlevels (γ : Γ M) :
      {p | p ∈ A.carrier.carrier ∧ ω p = γ} = A.levelSet γ := by
    ext p
    exact ⟨fun ⟨hp, h⟩ => ⟨hp, (gammaFormExtension_at A.form ⟨p, hp⟩).symm.trans h⟩,
      fun ⟨hp, h⟩ => ⟨hp, (gammaFormExtension_at A.form ⟨p, hp⟩).trans h⟩⟩
  obtain ⟨δ, hδ⟩ := corollary_6_23 S.model00 hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
    S.uncountable S.saturated hv S.small S.nontrivialDefinableGamma A.proper ω
    (gammaFormExtension_graph_definable A.form)
    (fun γ => (hlevels γ).symm ▸ A.levelSet_geometry γ)
  obtain ⟨b, hb⟩ := A.proper.vfBounded
  let X : Set (Γ M) := {g | ∀ p : A.carrier,
    (∀ i, g.val ≤ vfValue (p.val.1 i)) ∧ g ≤ gammaMapValue A.form p}
  have hLower : IsLowerSet X := fun _ _ h ha p =>
    ⟨fun i => le_trans h ((ha p).1 i), h.trans (ha p).2⟩
  have hne : X.Nonempty := ⟨min b δ⁻¹, fun p =>
    ⟨fun i => le_trans (min_le_left b δ⁻¹) (hb p.val p.property i),
      (min_le_right b δ⁻¹).trans
        ((hδ p.val p.property).1.trans_eq (gammaFormExtension_at A.form p))⟩⟩
  exact exists_baseGamma_of_lower_set hc S X hne hLower (boundCodes_definable S A)

/-- The forgotten proper-invariant object, viewed in the bounded category. -/
def diamondBddObj {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) : BddObj hc S k :=
  ⟨Corollary727.forgetMVF S.toGammaGroundContext hc A, input_diamond_boundedness hc hv S A⟩

/-- The inclusion of proper-invariant objects induces a map to the bounded VF ring. -/
def diamondToBdd : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
    S.nontrivialDefinableGamma →+* BddRing hc hv S :=
  DiamondRing.lift
    { value := fun _ A => bddClass hc hv S (diamondBddObj hc hv S A)
      unit := by
        have h : diamondBddObj hc hv S (diamondUnit hc hv S) = bddUnit hc S :=
          Subtype.ext (forgetMVF_unit hc hv S)
        rw [h, bddClass_unit]
      product := fun _ _ A B => by
        have h : diamondBddObj hc hv S (DiamondProduct.VFObject.product hc A B) =
            bddProduct hc S (diamondBddObj hc hv S A) (diamondBddObj hc hv S B) :=
          Subtype.ext (forgetMVF_product hc S A B)
        rw [h, bddClass_product]
      iso := fun _ _ _ h => bddClass_iso hc hv S (forgetMVF_iso hc hv S h)
      empty := fun k => by
        have h : diamondBddObj hc hv S (emptyObject hc k) = bddEmpty hc S k :=
          Subtype.ext (forgetMVF_empty hc S k)
        rw [h, bddClass_empty]
      scissor := fun k A X hX hP => by
        have h : BddScissor hc S
            (diamondBddObj hc hv S (restrictObject A X hX hP))
            (diamondBddObj hc hv S (complObject A X hP))
            (diamondBddObj hc hv S A) (bddEmpty hc S k) :=
          ⟨Corollary727.forgetMVF S.toGammaGroundContext hc A, GammaGroundDefSet.ofReal X,
            hX, forgetMVF_restrict hc S A X hX hP, forgetMVF_compl hc S A X hP, rfl, rfl⟩
        simpa only [bddClass_empty, add_zero] using bddClass_scissor hc hv S h }

/-- The ring map sends a proper-invariant generator to its bounded measured class. -/
theorem diamondToBdd_ringClass {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) :
    diamondToBdd hc hv S (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) =
      bddClass hc hv S (diamondBddObj hc hv S A) :=
  DiamondRing.lift_ringClass _ A

end SpecializingHK.PaperI.Section5
