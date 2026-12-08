import SpecializingHK.PaperI.Section2.Setting
import «section 3».GammaGroundCitedMeasuredIntegral
import «section 3».GammaGroundMeasuredRVGradingConsequences
import «section 3».GammaCompletedMeasuredInputs
import «section 3».GammaMeasuredDegreeKernel
import «section 3».GammaGroundGradedIntegral
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundGammaVolumeCategories
import FubiniTheorems.Prerequisites.Grothendieck.RVAngularQuotient
import HilbertMathlib.Foundation.Grothendieck.PrincipalAdditiveContextDescent

/-! The fixed-degree chains and the lifts of the two generators in Notation 2.5. -/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section2 (VF RVInfinity rv tupleRV vfValue)
open DiamondIntegral.Section3
open scoped BigOperators

namespace SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable (S : PaperBase M) (hc : CanonicalStructure.IsCanonical (M := M))

local notation "B" => S.toGammaGroundContext.base
local notation "K" => GammaGroundMeasuredRVKPlus hc B
local notation "point" => gammaGroundMeasuredRVOne hc B
local notation "cone" => gammaGroundMeasuredRVPositive hc B

/-- **Notation 2.5.** The degree-`k` congruence is the restriction of `μI_sp`
along the homogeneous inclusion into the positive semiring. -/
theorem fixedSpecialCongruence_iff {k : ℕ} (x y : K k) :
    gammaGroundMeasuredRVFixedSpecialCongruence S.toGammaGroundContext hc k x y ↔
      gammaGroundMeasuredRVSpecialCongruence hc B
        (gammaGroundMeasuredRVKPlusToSemiring x) (gammaGroundMeasuredRVKPlusToSemiring y) :=
  (gammaGroundMeasuredRVSpecialCongruence hc B).eq

/-- One forward move of **Notation 2.5** replaces `c + d · [𝟏]` by
`c + d · [𝐑]`. In degree `n + 1`, the coefficient `d` has degree `n`. -/
def IspMove : (k : ℕ) → K k → K k → Prop
  | 0, _, _ => False
  | n + 1, a, b => ∃ (c : K (n + 1)) (d : K n),
      a = c + gammaGroundMeasuredRVClassMul d (gammaGroundMeasuredRVClass point) ∧
      b = c + gammaGroundMeasuredRVClassMul d (gammaGroundMeasuredRVClass cone)

private theorem ispMoves_add_left {k : ℕ} {a b : K k}
    (h : Relation.EqvGen (IspMove S hc k) a b) (z : K k) :
    Relation.EqvGen (IspMove S hc k) (z + a) (z + b) := by
  induction h with
  | rel a b h =>
    apply Relation.EqvGen.rel
    cases k with
    | zero => exact h
    | succ n =>
      obtain ⟨c, d, rfl, rfl⟩ := h
      exact ⟨z + c, d, (add_assoc _ _ _).symm, (add_assoc _ _ _).symm⟩
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private def ispMoveCongruence (k : ℕ) : AddCon (K k) where
  r := Relation.EqvGen (IspMove S hc k)
  iseqv := Relation.EqvGen.is_equivalence _
  add' := by
    intro a b c d hab hcd
    exact Relation.EqvGen.trans _ (b + c) _
      (by simpa only [add_comm c] using ispMoves_add_left S hc hab c)
      (ispMoves_add_left S hc hcd b)

private theorem ispMove_fixedSpecialCongruence {k : ℕ} {a b : K k}
    (h : IspMove S hc k a b) :
    gammaGroundMeasuredRVFixedSpecialCongruence S.toGammaGroundContext hc k a b := by
  cases k with
  | zero => exact h.elim
  | succ n =>
    obtain ⟨c, d, rfl, rfl⟩ := h
    rw [fixedSpecialCongruence_iff]
    simp only [map_add, gammaGroundMeasuredRVKPlusToSemiring_mul,
      gammaGroundMeasuredRVKPlusToSemiring_class]
    exact RingConGen.Rel.add (.refl _) (.mul (.refl _) (.of _ _ ⟨rfl, rfl⟩))

private theorem specialCongruence_component_ispMoves
    {a b : GammaGroundMeasuredRVPositiveSemiring hc B}
    (h : gammaGroundMeasuredRVSpecialCongruence hc B a b) (k : ℕ) :
    Relation.EqvGen (IspMove S hc k)
      (gammaGroundMeasuredRVPresentationToDirectSum a k)
      (gammaGroundMeasuredRVPresentationToDirectSum b k) := by
  -- Compose the degree-k coefficient with the additive quotient by the moves.
  let e := gammaGroundMeasuredRVPresentationToDirectSum (hc := hc) (ground := B)
  let c := ispMoveCongruence S hc k
  let q := c.mk'
  let φ := q.comp ((DFinsupp.evalAddMonoidHom k).comp e.toAddMonoidHom)
  let p := gammaGroundMeasuredRVSemiringClass point
  let r := gammaGroundMeasuredRVSemiringClass cone
  have hp : e p = DirectSum.of K 1 (gammaGroundMeasuredRVClass point) :=
    gammaGroundMeasuredRVPresentationToDirectSum_class _
  have hr : e r = DirectSum.of K 1 (gammaGroundMeasuredRVClass cone) :=
    gammaGroundMeasuredRVPresentationToDirectSum_class _
  have hφ (z : GammaGroundMeasuredRVPositiveSemiring hc B) :
      φ (z * p) = φ (z * r) := by
    change q (e (z * p) k) = q (e (z * r) k)
    rw [map_mul, map_mul, hp, hr]
    generalize e z = s
    induction s using DirectSum.induction_on with
    | zero => rw [zero_mul, zero_mul]
    | of j d =>
      rw [DirectSum.of_mul_of, DirectSum.of_mul_of]
      by_cases hkj : k = j + 1
      · subst k
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
        apply c.eq.mpr
        exact .rel _ _ ⟨0, d, (zero_add _).symm, (zero_add _).symm⟩
      · rw [DirectSum.of_eq_of_ne _ _ _ hkj, DirectSum.of_eq_of_ne _ _ _ hkj]
    | add a b ha hb =>
      rw [add_mul, add_mul, DirectSum.add_apply, DirectSum.add_apply, map_add, map_add, ha, hb]
  exact c.eq.mp (principal_additive_descent (W := c.Quotient) φ p r hφ h)

/-- **Notation 2.5.** Two degree-`k` classes are congruent modulo `μI_sp`
exactly when a finite chain in degree `k` joins them by moves in either direction.
`Relation.EqvGen` expresses the equivalence closure of the forward moves. -/
theorem fixedSpecialCongruence_iff_ispMoves {k : ℕ} (x y : K k) :
    gammaGroundMeasuredRVFixedSpecialCongruence S.toGammaGroundContext hc k x y ↔
      Relation.EqvGen (IspMove S hc k) x y := by
  constructor
  · intro h
    simpa only [gammaGroundMeasuredRVPresentationToDirectSum_fixed, DirectSum.of_eq_same] using
      specialCongruence_component_ispMoves S hc ((fixedSpecialCongruence_iff S hc x y).mp h) k
  · intro h
    let c := gammaGroundMeasuredRVFixedSpecialCongruence S.toGammaGroundContext hc k
    let : IsEquiv (K k) c := c.iseqv.isEquiv
    exact Relation.EqvGen.eqvGen_le (r' := c) (fun _ _ hm => ispMove_fixedSpecialCongruence S hc hm)
      x y h

/-- Notation 2.5: μI_sp is homogeneous: two classes in the positive graded semiring
are congruent exactly when their components in each degree are congruent under the
fixed-degree relation. The semiring equivalence with the direct sum gives the components. -/
theorem specialCongruence_iff_components (a b : GammaGroundMeasuredRVPositiveSemiring hc B) :
    gammaGroundMeasuredRVSpecialCongruence hc B a b ↔
      ∀ k, gammaGroundMeasuredRVFixedSpecialCongruence S.toGammaGroundContext hc k
        (gammaGroundMeasuredRVSemiringEquivDirectSum a k)
        (gammaGroundMeasuredRVSemiringEquivDirectSum b k) := by
  constructor
  · intro h k
    apply (fixedSpecialCongruence_iff_ispMoves S hc _ _).mpr
    exact specialCongruence_component_ispMoves S hc h k
  · classical
    intro h
    let e := gammaGroundMeasuredRVSemiringEquivDirectSum (hc := hc) (ground := B)
    let degrees := (e a).support ∪ (e b).support
    have reassemble (z : GammaGroundMeasuredRVPositiveSemiring hc B)
        (hz : (e z).support ⊆ degrees) :
        (∑ k ∈ degrees, gammaGroundMeasuredRVKPlusToSemiring (e z k)) = z := by
      apply e.injective
      rw [map_sum]
      have hfixed (k : ℕ) (x : K k) :
          e (gammaGroundMeasuredRVKPlusToSemiring x) = DirectSum.of K k x :=
        gammaGroundMeasuredRVPresentationToDirectSum_fixed x
      simp_rw [hfixed]
      calc
        _ = ∑ k ∈ (e z).support, DirectSum.of K k (e z k) :=
          (Finset.sum_subset hz (fun k _ hk => by
            rw [DFinsupp.notMem_support_iff.mp hk, map_zero])).symm
        _ = e z := DirectSum.sum_support_of _
    let c := gammaGroundMeasuredRVSpecialCongruence hc B
    apply c.eq.mp
    change c.mk' a = c.mk' b
    rw [← reassemble a Finset.subset_union_left, ← reassemble b Finset.subset_union_right,
      map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact c.eq.mpr ((fixedSpecialCongruence_iff S hc _ _).mp (h k))

/-- **Notation 2.5.** In degree zero there are no moves, so congruence
modulo `μI_sp` is equality. -/
theorem fixedSpecialCongruence_zero_iff (x y : K 0) :
    gammaGroundMeasuredRVFixedSpecialCongruence S.toGammaGroundContext hc 0 x y ↔ x = y := by
  rw [fixedSpecialCongruence_iff_ispMoves]
  exact ⟨Relation.EqvGen.eqvGen_le (fun _ _ h => h.elim) x y, fun h => h ▸ .refl _⟩

private theorem projVF_objectLift {ground : Base (M := M)}
    {hc : CanonicalStructure.IsCanonical (M := M)} {k : ℕ}
    (U : GammaGroundRVObject hc ground k) :
    projVF (gammaGroundObjectLift U).carrier =
      {a | ∃ u : U.domain, (U.volume u).val = tupleRV M a} := by
  ext a
  constructor
  · rintro ⟨⟨_, _⟩, ⟨u, _, hu⟩, rfl⟩
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨(a, u.val), ⟨u, rfl, hu⟩, rfl⟩

/-- **Notation 2.5.** The lift of `𝟏` projects to the RV fibre of `1`,
the ball `1 + 𝔪`. -/
theorem oneLift_projVF :
    projVF (gammaGroundMeasuredObjectLift (gammaGroundMeasuredRVOne hc B)).domain.carrier =
      {a : Fin 1 → VF M | rv M (a 0) = rv M 1} := by
  change projVF (gammaGroundObjectLift (gammaGroundMeasuredRVOne hc B).underlying).carrier = _
  rw [projVF_objectLift]
  ext a
  change tupleRV M a ∈ Set.range (Subtype.val : rvOneDomain (B).real → _) ↔
    rv M (a 0) = rv M 1
  rw [Subtype.range_coe_subtype]
  constructor
  · rintro ⟨u, hu⟩
    apply Subtype.ext
    exact (congrArg (fun t : Fin 1 → RVInfinity M => (t 0).val) hu).symm.trans
      (RVCalc.rv_one hM).symm
  · intro ha
    refine ⟨⟨Fin.elim0, Set.mem_univ _⟩, ?_⟩
    funext i
    rw [Fin.fin_one_eq_zero i]
    apply Subtype.ext
    exact (RVCalc.rv_one hM).symm.trans (congrArg Subtype.val ha).symm

/-- **Notation 2.5.** The VF projection of the lift of `𝟏` is the open
unit ball about `1`, i.e. `1 + 𝔪`. -/
theorem oneLift_projVF_eq_openCube :
    projVF (gammaGroundMeasuredObjectLift (gammaGroundMeasuredRVOne hc B)).domain.carrier =
      openCube (fun _ : Fin 1 => (1 : VF M)) (1 : Γ M) := by
  rw [oneLift_projVF]
  ext a
  change rv M (a 0) = rv M 1 ↔ ∀ i : Fin 1, (1 : Γ M).val < vfValue (a i - 1)
  rw [Fin.forall_fin_one, Subtype.ext_iff]
  have hclose := CanonicalRV.encoded_eq_iff_close (a 0).property (1 : VF M).property
    (RVCalc.vf_zero_ne_one hM).symm
  have hval : vfValue (1 : VF M) = (1 : Γ M).val := Values.vf_value_one
  rw [← hval, lt_iff_not_ge]
  exact hclose.trans (not_congr (Values.vrv_le_iff (rv M (a 0 - 1)) (rv M 1)).symm)

private theorem rv_codeValue_val (t : RVInfinity M)
    (ht : t.val ≠ iRVZero) :
    (codeValue t.val).val = Values.vrv t :=
  congrArg Subtype.val (codeValue_raw (⟨t, ht⟩ : Code))

/-- **Notation 2.5.** The lift of `𝐑` projects to the punctured maximal ideal.
Strict positivity uses the paper's order on `Values.GammaTop`. -/
theorem positiveLift_projVF :
    projVF (gammaGroundMeasuredObjectLift (gammaGroundMeasuredRVPositive hc B)).domain.carrier =
      {a : Fin 1 → VF M | a 0 ≠ 0 ∧ (1 : Γ M).val < vfValue (a 0)} := by
  change projVF (gammaGroundObjectLift (gammaGroundMeasuredRVPositive hc B).underlying).carrier = _
  rw [projVF_objectLift]
  ext a
  change tupleRV M a ∈ Set.range (Subtype.val : rvPositiveDomain hc (B).real → _) ↔
    (a 0 ≠ 0 ∧ (1 : Γ M).val < vfValue (a 0))
  rw [Subtype.range_coe_subtype]
  let t := rv M (a 0)
  change (t.val ≠ iRVZero ∧ EndpointLogic.codeLt iRVOne t.val) ↔
    (a 0 ≠ 0 ∧ (1 : Γ M).val < vfValue (a 0))
  have hnz : t.val ≠ iRVZero ↔ a 0 ≠ 0 :=
    not_congr (CanonicalRV.encodedRv_zero_iff (a 0))
  rw [hnz]
  apply and_congr_right
  intro ha
  have ht := hnz.mpr ha
  have hOneVal : (1 : RVInfinity M).val = iRVOne := RVOperations.one_val
  have hone : NonzeroRV (iRVOne : M) :=
    ⟨hOneVal ▸ (1 : RVInfinity M).property, RVCalc.rv_one_ne_zero hM⟩
  have hvalue : (codeValue (iRVOne : M)).val = (1 : Γ M).val := by
    rw [← hOneVal, rv_codeValue_val _ (fun hz => hone.2 (hOneVal.symm.trans hz)),
      RVOperations.vrv_one, Values.gamma_val_one]
  rw [EndpointLogic.codeLt_iff _ _ hone ⟨t.property, ht⟩]
  change (codeValue iRVOne).val < (codeValue t.val).val ↔ _
  rw [hvalue, rv_codeValue_val t ht]
  rfl

/-- **Notation 2.5.** Both generator lifts have the constant additive-zero
volume form, written as `1` in the multiplicative value group. -/
theorem generatorLifts_zeroForm :
    (∀ q, gammaGroundFormValue
        (gammaGroundMeasuredObjectLift (gammaGroundMeasuredRVOne hc B)).form q = 1) ∧
      (∀ q, gammaGroundFormValue
        (gammaGroundMeasuredObjectLift (gammaGroundMeasuredRVPositive hc B)).form q = 1) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-! ## Section 2.2 & 2.4 category, grading, degreewise-integral, and monomial lemmas -/

/-- **Section 2.2** (after Definition 2.4): in `μRV[k]`, preservation of combined weight
`ω_f(u) = ω(u) + ∑_i vrv(f_i(u))` is equivalent to the Forey–Yin Jacobian condition
`ω(u) = σ(F(u)) + (∑_i vrv(g_i(F(u))) - ∑_i vrv(f_i(u)))` (written multiplicatively in `Γ`). -/
theorem gammaGroundMeasuredRV_equation_iff {k : ℕ}
    (U V : GammaGroundMeasuredRVObject hc B k)
    (F : GammaGroundBijection U.underlying.domain V.underlying.domain)
    (u : U.underlying.domain) :
    gammaGroundFormValue U.form u =
        gammaGroundFormValue V.form (F.map u) *
          ((∏ i, DiamondIntegral.Section2.rvFiniteValue (V.underlying.target (F.map u) i)) /
            ∏ i, DiamondIntegral.Section2.rvFiniteValue (U.underlying.target u i)) ↔
      U.combinedWeight u = V.combinedWeight (F.map u) := by
  unfold GammaGroundMeasuredRVObject.combinedWeight
  rw [← mul_div_assoc, eq_div_iff_mul_eq']

/-- **Section 2.2**: `μRES[k]` is a groupoid (full subcategory of the groupoid `μRV[k]`). -/
@[instance_reducible] noncomputable def gammaGroundMeasuredRESGroupoid (k : ℕ) :
    CategoryTheory.Groupoid (GammaGroundMeasuredRESObject hc B k) :=
  CategoryTheory.Groupoid.ofFullyFaithfulToGroupoid
    (gammaGroundMeasuredResProperty (hc := hc) (ground := B) (k := k)).ι
    (gammaGroundMeasuredResProperty (hc := hc) (ground := B) (k := k)).fullyFaithfulι

/-- **Section 2.2**: `μΓ^fin[k]` is a groupoid (full subcategory of the groupoid `μΓ[k]`). -/
@[instance_reducible] noncomputable def gammaGroundMeasuredFiniteGammaGroupoid (k : ℕ) :
    CategoryTheory.Groupoid (GammaGroundMeasuredFiniteGammaObject hc B k) :=
  CategoryTheory.Groupoid.ofFullyFaithfulToGroupoid
    (gammaGroundMeasuredFiniteGammaProperty (hc := hc) (ground := B) (k := k)).ι
    (gammaGroundMeasuredFiniteGammaProperty (hc := hc) (ground := B) (k := k)).fullyFaithfulι

/-- The degree-`k` inclusion `(K₊ μRV[k] / μI_sp) →+ (K₊ μRV[*] / μI_sp)`. -/
noncomputable def fixedSpecialQuotientToSemiringQuotient (k : ℕ) :
    (gammaGroundMeasuredRVFixedSpecialCongruence S.toGammaGroundContext hc k).Quotient →+
      (gammaGroundMeasuredRVSpecialCongruence hc B).Quotient :=
  (gammaGroundMeasuredRVFixedSpecialCongruence S.toGammaGroundContext hc k).lift
    (gammaGroundMeasuredRVFixedSpecialHom S.toGammaGroundContext hc k) le_rfl

/-- The degree-`k` inclusion `(K₊ μRV[k] / μI_sp) →+ (K₊ μRV[*] / μI_sp)` is injective. -/
theorem fixedSpecialQuotientToSemiringQuotient_injective (k : ℕ) :
    Function.Injective (fixedSpecialQuotientToSemiringQuotient S hc k) := by
  intro x y h
  obtain ⟨a, rfl⟩ := AddCon.mk'_surjective x
  obtain ⟨b, rfl⟩ := AddCon.mk'_surjective y
  exact (gammaGroundMeasuredRVFixedSpecialCongruence S.toGammaGroundContext hc k).eq.mpr h

/-- **Theorem 2.6**: compatibility of the degreewise integral `gammaGroundDegreeMeasuredIntegral`
with the semiring integral `gammaGroundMeasuredPositiveIntegral` (`theorem_2_6_semiring`). -/
theorem degreeMeasuredIntegral_compat_semiring
    [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) (k : ℕ)
    (x : GammaGroundMeasuredVFKPlus (hc := hc) (ground := B)
      S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
      S.toGammaGroundContext.small_real hv k) :
    gammaGroundMeasuredPositiveIntegral
        (completedGammaGroundMeasuredLiftInput S.toGammaGroundContext hc hv)
        (gammaGroundMeasuredVFKPlusToSemiring S.toGammaGroundContext hc hv x) =
      fixedSpecialQuotientToSemiringQuotient S hc k
        (gammaGroundDegreeMeasuredIntegral
          (completedGammaGroundDegreeMeasuredLiftInput S.toGammaGroundContext hc hv) k x) := by
  let C := S.toGammaGroundContext
  let H := completedGammaGroundMeasuredLiftInput C hc hv
  let D := completedGammaGroundDegreeMeasuredLiftInput C hc hv
  obtain ⟨y, rfl⟩ := D.surjective k x
  have hcompat := DFunLike.congr_fun (gammaGroundMeasuredLift_degree_compat H D k) y
  change H.lift (gammaGroundMeasuredRVKPlusToSemiring y) =
    gammaGroundMeasuredVFKPlusToSemiring C hc hv (D.lift k y) at hcompat
  rw [← hcompat]
  have hlhs : gammaGroundMeasuredPositiveIntegral H
      (H.lift (gammaGroundMeasuredRVKPlusToSemiring y)) =
      gammaGroundMeasuredRVFixedSpecialHom C hc k y :=
    (semiringIntegralFromKernel_characterization H.lift H.surjective _ H.kernel _ _).mpr rfl
  have hrhs : gammaGroundDegreeMeasuredIntegral D k (D.lift k y) =
      (gammaGroundMeasuredRVFixedSpecialCongruence C hc k).mk' y :=
    (integralFromKernel_characterization (D.lift k) (D.surjective k) _ (D.kernel k) _ _).mpr rfl
  rw [hlhs, hrhs]
  rfl

/-- **Theorem 2.6**: compatibility of the degreewise integral `gammaGroundDegreeMeasuredIntegral`
with the graded direct-sum semiring integral `gammaGroundMeasuredGradedIntegral`. -/
theorem degreeMeasuredIntegral_compat_graded
    [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) (k : ℕ)
    (x : GammaGroundMeasuredVFKPlus (hc := hc) (ground := B)
      S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
      S.toGammaGroundContext.small_real hv k) :
    let C := S.toGammaGroundContext
    let H := completedGammaGroundMeasuredLiftInput C hc hv
    let D := completedGammaGroundDegreeMeasuredLiftInput C hc hv
    letI := gammaGroundMeasuredVFDirectSumCommSemiring H D
    gammaGroundMeasuredGradedIntegral H D (DirectSum.of _ k x) =
      fixedSpecialQuotientToSemiringQuotient S hc k
        (gammaGroundDegreeMeasuredIntegral D k x) := by
  intro C H D
  let := gammaGroundMeasuredVFDirectSumCommSemiring H D
  change gammaGroundMeasuredPositiveIntegral H
    (gammaGroundMeasuredVFDirectSumToSemiring (DirectSum.of _ k x)) = _
  rw [gammaGroundMeasuredVFDirectSumToSemiring_of]
  exact degreeMeasuredIntegral_compat_semiring S hc hv k x

/-- **Section 2.4**: for `A ∈ GL_m(ℤ)` and `u ∈ RV^m`, `h_A⁻¹ = h_{A⁻¹}` (`integerMonomialEquiv`)
and `vrv(h_A(u)) = A · vrv(u)` (`monomial_map_value`). -/
theorem monomialMap_vrv {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (u : Fin m → (CanonicalRV.RVSort M)ˣ) :
    rvUnitTupleValues (integerMonomialMap A u) = integerMonomialMap A (rvUnitTupleValues u) :=
  monomial_map_value (rvUnitValueHom (M := M)) A u

/-- **Section 2.4**: for `A ∈ GL_m(ℤ)`, `h_A⁻¹ = h_{A⁻¹}` on `RV^m`. -/
theorem monomialMap_inv {m : ℕ} (A : (Matrix (Fin m) (Fin m) ℤ)ˣ)
    (u : Fin m → (CanonicalRV.RVSort M)ˣ) :
    integerMonomialMap A.inv (integerMonomialMap A.val u) = u ∧
      integerMonomialMap A.val (integerMonomialMap A.inv u) = u :=
  let e := integerMonomialEquiv (G := (CanonicalRV.RVSort M)ˣ) A.val A.inv A.val_inv A.inv_val
  ⟨e.left_inv u, e.right_inv u⟩

end SpecializingHK.PaperI.Section2
