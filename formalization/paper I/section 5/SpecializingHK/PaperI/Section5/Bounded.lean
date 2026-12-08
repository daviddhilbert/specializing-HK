import SpecializingHK.PaperI.Section5.Providers

/-!
# Paper I, Definition 5.1: bounded objects and the ring `K^bdd μVF[*]`

Let `𝕊` be a base (`S : PaperBase M`, with ground `S.toGammaGroundContext.base`). An object
`(A, ω)` of `μVF[k]_𝕊` is *bounded* if there is `γ ∈ Γ(𝕊)` with `vv(a_i) ≥ γ` and
`ω(a, t) ≥ γ` for all `(a, t) ∈ A` and all `i ≤ k` (`IsBounded`).
`Γ` is written multiplicatively with the
paper's order (Section 2), so `vv(a_i) ≥ γ` is `γ.val ≤ vfValue (a i)` and `ω ≥ γ` is
`γ ≤ gammaGroundFormValue A.form _`.

The categories and their positive Grothendieck semigroups are encoded as in the providers
(diamond-integral, Section 3): a Grothendieck semigroup is the positive presentation by
isomorphism and scissor relations, and the graded semiring is the positive presentation by
isomorphism, scissor, unit and product relations.

* `BddObj S k`: the objects of `μVF^bdd[k]`, the full subcategory of the bounded objects
  (morphisms are those of `μVF[k]`).
* `BddKPlus S k`: its Grothendieck semigroup; `BddK S k = K^bdd μVF[k]`, the groupification.
* `BddPositive S`: the graded positive semiring of the bounded objects;
  `BddRing S = K^bdd μVF[*]`, its ring completion, a commutative ring.
* `degreeHom S k : K^bdd μVF[k] → K^bdd μVF[*]`; the grading is in `Grading.lean`.
* `forgetPositive`, `forgetKPlus`: the maps to `K₊ μVF[*]` and its degree pieces that forget
  boundedness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue)

namespace SpecializingHK.PaperI.Section5

open SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))

section Basic

variable (S : PaperBase M)

/-- The objects of `μVF[k]_𝕊`. -/
abbrev Obj (k : ℕ) : Type := GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k

/-- **Definition 5.1.** `(A, ω) ∈ μVF[k]_𝕊` is bounded if some `γ ∈ Γ(𝕊)` satisfies
`vv(a_i) ≥ γ` and `ω(a, t) ≥ γ` for all `(a, t) ∈ A` and all `i`. -/
def IsBounded {k : ℕ} (A : Obj hc S k) : Prop :=
  ∃ γ ∈ valueGroup (S.base : Set M), ∀ (z : A.domain),
    (∀ i, γ.val ≤ vfValue (z.val.1 i)) ∧ γ ≤ gammaGroundFormValue A.form z

/-- The objects of `μVF^bdd[k]`, the full subcategory of the bounded objects. -/
abbrev BddObj (k : ℕ) : Type := {A : Obj hc S k // IsBounded hc S A}

/-- The empty object is bounded. -/
theorem isBounded_empty (k : ℕ) :
    IsBounded hc S (GammaGroundMeasuredVFData.empty hc S.toGammaGroundContext.base k) := by
  refine ⟨1, S.valueSubgroup.one_mem, fun z => ?_⟩
  exact False.elim (show z.val ∈ (∅ : Set _) from z.property)

/-- The unit object (a point of `VF⁰`, form `1`) is bounded. -/
theorem isBounded_unit :
    IsBounded hc S (GammaGroundMeasuredVFData.unit hc S.toGammaGroundContext.base) := by
  refine ⟨1, S.valueSubgroup.one_mem, fun z => ⟨fun i => i.elim0, ?_⟩⟩
  change 1 ≤ gammaGroundFormValue (gammaGroundOneForm _) z
  rw [gammaGroundOneForm_value]

/-- A product of bounded objects is bounded. -/
theorem isBounded_product {k l : ℕ} {A : Obj hc S k} {B : Obj hc S l} (hA : IsBounded hc S A)
    (hB : IsBounded hc S B) : IsBounded hc S (A.product B) := by
  obtain ⟨a, ha, hA⟩ := hA
  obtain ⟨b, hb, hB⟩ := hB
  have min_mem {u v : Γ M} (hu : u ∈ S.valueSubgroup) (hv : v ∈ S.valueSubgroup) :
      min u v ∈ S.valueSubgroup := by
    rcases le_total u v with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  let g := min (min a b) (a * b)
  have hga : g ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hgb : g ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨g, min_mem (min_mem ha hb) (S.valueSubgroup.mul_mem ha hb), fun z => ⟨?_, ?_⟩⟩
  · have hz := (mem_gammaGroundMixedProductDomain A.domain B.domain z.val).mp z.property
    intro i
    refine Fin.addCases (motive := fun i => g.val ≤ vfValue (z.val.1 i))
      (fun j => ?_) (fun j => ?_) i
    · exact le_trans (show g.val ≤ a.val from hga) ((hA ⟨_, hz.1⟩).1 j)
    · exact le_trans (show g.val ≤ b.val from hgb) ((hB ⟨_, hz.2⟩).1 j)
  · rw [GammaGroundMeasuredVFData.product_form]
    exact (min_le_right _ _).trans
      (mul_le_mul' (hA (gammaGroundMeasuredVFProductLeft A B z)).2
        (hB (gammaGroundMeasuredVFProductRight A B z)).2)

/-- A restriction of a bounded object to a definable subset is bounded. -/
theorem isBounded_restrict {k : ℕ} {A : Obj hc S k} (hA : IsBounded hc S A)
    (X : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) k A.arity))
    (hX : X.carrier ⊆ A.domain.carrier) : IsBounded hc S (A.restrict X hX) := by
  obtain ⟨g, hg, hA⟩ := hA
  exact ⟨g, hg, fun z => hA ⟨z.val, hX z.property⟩⟩

/-- The empty object of `μVF^bdd[k]`. -/
def bddEmpty (k : ℕ) : BddObj hc S k :=
  ⟨GammaGroundMeasuredVFData.empty hc S.toGammaGroundContext.base k, isBounded_empty hc S k⟩

/-- The unit object of `μVF^bdd[0]`. -/
def bddUnit : BddObj hc S 0 :=
  ⟨GammaGroundMeasuredVFData.unit hc S.toGammaGroundContext.base, isBounded_unit hc S⟩

/-- The product in `μVF^bdd[*]`. -/
def bddProduct {k l : ℕ} (A : BddObj hc S k) (B : BddObj hc S l) : BddObj hc S (k + l) :=
  ⟨A.1.product B.1, isBounded_product hc S A.2 B.2⟩

end Basic

section Measured

variable [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) (S : PaperBase M)

/-- Isomorphism in `μVF^bdd[k]`: the morphisms are those of `μVF[k]` (a full subcategory). -/
def BddIso {k : ℕ} (A B : BddObj hc S k) : Prop :=
  Nonempty (GammaGroundMeasuredVFHom S.toGammaGroundContext.uncountable.le
    S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv A.1 B.1)

/-- The scissor relation `[U ∩ X] + [U \ X] = [U] + [∅]` among bounded objects. -/
def BddScissor {k : ℕ} (A B D E : BddObj hc S k) : Prop :=
  gammaGroundMeasuredVFScissor A.1 B.1 D.1 E.1

/-- The presentation of the Grothendieck semigroup of `μVF^bdd[k]`. -/
def bddPresentation (k : ℕ) : ScissorPresentation (BddObj hc S k) where
  iso := BddIso hc hv S
  empty := bddEmpty hc S k
  scissor := BddScissor hc S

/-- The Grothendieck semigroup `K₊ μVF^bdd[k]`. -/
abbrev BddKPlus (k : ℕ) : Type := KPlus (bddPresentation hc hv S k)

/-- **Definition 5.1.** `K^bdd μVF[k]`, the groupification of the Grothendieck semigroup of
`μVF^bdd[k]`. -/
abbrev BddK (k : ℕ) : Type := KGroup (bddPresentation hc hv S k)

/-- The class of a bounded object in `K₊ μVF^bdd[k]`. -/
abbrev bddPlusClass {k : ℕ} (A : BddObj hc S k) : BddKPlus hc hv S k :=
  positiveClass (bddPresentation hc hv S k) A

/-- The class of a bounded object in `K^bdd μVF[k]`. -/
abbrev bddKClass {k : ℕ} (A : BddObj hc S k) : BddK hc hv S k :=
  groupClass (bddPresentation hc hv S k) A

/-! ### The graded ring `K^bdd μVF[*]` -/

/-- Bounded objects of all degrees. -/
abbrev GradedBddObj : Type := Σ k, BddObj hc S k

/-- Isomorphism of graded bounded objects (in one degree). -/
def gradedBddIso (A B : GradedBddObj hc S) : Prop :=
  ∃ k, ∃ a b : BddObj hc S k, BddIso hc hv S a b ∧ A = ⟨k, a⟩ ∧ B = ⟨k, b⟩

/-- Scissor relations of graded bounded objects (in one degree), and the identification of the
empty objects of all degrees with `0`. -/
def gradedBddScissor (A B D E : GradedBddObj hc S) : Prop :=
  (∃ k, ∃ a b d e : BddObj hc S k, BddScissor hc S a b d e ∧
      A = ⟨k, a⟩ ∧ B = ⟨k, b⟩ ∧ D = ⟨k, d⟩ ∧ E = ⟨k, e⟩) ∨
    (∃ k, A = ⟨k, bddEmpty hc S k⟩ ∧ B = ⟨0, bddEmpty hc S 0⟩ ∧
      D = ⟨0, bddEmpty hc S 0⟩ ∧ E = ⟨0, bddEmpty hc S 0⟩)

/-- The presentation of the graded positive semiring of the bounded objects (the same relations
as diamond-integral's `gammaGroundMeasuredVFSemiringPresentation`, restricted to bounded
objects). -/
def bddSemiringPresentation : PositiveGrothendieck.Presentation (GradedBddObj hc S) where
  iso := gradedBddIso hc hv S
  empty := ⟨0, bddEmpty hc S 0⟩
  unit := ⟨0, bddUnit hc S⟩
  product A B := ⟨A.1 + B.1, bddProduct hc S A.2 B.2⟩
  scissor := gradedBddScissor hc S

/-- The graded positive semiring `K₊ μVF^bdd[*]`. -/
abbrev BddPositive : Type := PositiveGrothendieck.KPlus (bddSemiringPresentation hc hv S)

/-- **Definition 5.1.** The ring `K^bdd μVF[*]`: the ring completion (groupification) of
`K₊ μVF^bdd[*]`, a commutative ring; its grading by the `K^bdd μVF[k]` is in `Grading.lean`. -/
abbrev BddRing : Type := RingCompletion (BddPositive hc hv S)

/-- The class of a bounded object in `K₊ μVF^bdd[*]`. -/
def bddPositiveClass {k : ℕ} (A : BddObj hc S k) : BddPositive hc hv S :=
  PositiveGrothendieck.of (bddSemiringPresentation hc hv S) ⟨k, A⟩

/-- The class of a bounded object in `K^bdd μVF[*]`. -/
def bddClass {k : ℕ} (A : BddObj hc S k) : BddRing hc hv S :=
  Algebra.GrothendieckAddGroup.of (bddPositiveClass hc hv S A)

instance : CommRing (BddRing hc hv S) := inferInstance

theorem bddClass_iso {k : ℕ} {A B : BddObj hc S k} (h : BddIso hc hv S A B) :
    bddClass hc hv S A = bddClass hc hv S B := by
  exact congrArg Algebra.GrothendieckAddGroup.of
    (PositiveGrothendieck.of_iso (bddSemiringPresentation hc hv S) ⟨k, A, B, h, rfl, rfl⟩)

@[simp] theorem bddClass_empty (k : ℕ) : bddClass hc hv S (bddEmpty hc S k) = 0 := by
  let P := bddSemiringPresentation hc hv S
  have h := PositiveGrothendieck.of_scissor P (Or.inr ⟨k, rfl, rfl, rfl, rfl⟩)
  have he : PositiveGrothendieck.of P ⟨0, bddEmpty hc S 0⟩ = 0 :=
    PositiveGrothendieck.of_empty P
  rw [he, add_zero, add_zero] at h
  change Algebra.GrothendieckAddGroup.of (PositiveGrothendieck.of P ⟨k, bddEmpty hc S k⟩) = 0
  rw [h, map_zero]

theorem bddClass_scissor {k : ℕ} {A B D E : BddObj hc S k} (h : BddScissor hc S A B D E) :
    bddClass hc hv S A + bddClass hc hv S B = bddClass hc hv S D + bddClass hc hv S E := by
  simpa only [bddClass, bddPositiveClass, map_add] using
    congrArg Algebra.GrothendieckAddGroup.of
      (PositiveGrothendieck.of_scissor (bddSemiringPresentation hc hv S)
        (Or.inl ⟨k, A, B, D, E, h, rfl, rfl, rfl, rfl⟩))

@[simp] theorem bddClass_unit : bddClass hc hv S (bddUnit hc S) = 1 := by
  rw [bddClass, Algebra.GrothendieckAddGroup.one_def]
  exact congrArg Algebra.GrothendieckAddGroup.of
    (PositiveGrothendieck.of_unit (bddSemiringPresentation hc hv S))

theorem bddClass_product {k l : ℕ} (A : BddObj hc S k) (B : BddObj hc S l) :
    bddClass hc hv S (bddProduct hc S A B) = bddClass hc hv S A * bddClass hc hv S B := by
  simp only [bddClass, Algebra.GrothendieckAddGroup.of_mul_of]
  exact congrArg Algebra.GrothendieckAddGroup.of
    (PositiveGrothendieck.of_product (bddSemiringPresentation hc hv S) ⟨k, A⟩ ⟨l, B⟩)

/-- The degree-`k` map `K^bdd μVF[k] → K^bdd μVF[*]`. -/
def degreeHom (k : ℕ) : BddK hc hv S k →+ BddRing hc hv S :=
  groupUniversalEquiv (bddPresentation hc hv S k)
    { toFun := bddClass hc hv S
      iso := bddClass_iso hc hv S
      empty := bddClass_empty hc hv S k
      scissor := bddClass_scissor hc hv S }

@[simp] theorem degreeHom_class {k : ℕ} (A : BddObj hc S k) :
    degreeHom hc hv S k (bddKClass hc hv S A) = bddClass hc hv S A := by
  exact groupUniversalEquiv_class (bddPresentation hc hv S k) _ A

/-! ### Forgetting boundedness -/

/-- The semiring map `K₊ μVF^bdd[*] → K₊ μVF[*]` induced by `μVF^bdd ⊆ μVF`. -/
def forgetPositive :
    BddPositive hc hv S →+* GammaGroundMeasuredVFPositiveSemiring S.toGammaGroundContext hc hv :=
  PositiveGrothendieck.lift (bddSemiringPresentation hc hv S)
    { toFun := fun a => gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv a.2.1
      iso := by
        rintro _ _ ⟨k, a, b, ⟨f⟩, rfl, rfl⟩
        exact gammaGroundMeasuredVFSemiringClass_iso _ _ _ f
      empty := gammaGroundMeasuredVFSemiringClass_empty _ _ _
      unit := gammaGroundMeasuredVFSemiringClass_unit _ _ _
      product := fun a b => gammaGroundMeasuredVFSemiringClass_product _ _ _ a.2.1 b.2.1
      scissor := by
        rintro _ _ _ _ (⟨k, a, b, d, e, h, rfl, rfl, rfl, rfl⟩ |
          ⟨k, rfl, rfl, rfl, rfl⟩)
        · exact gammaGroundMeasuredVFSemiringClass_scissor _ _ _ h
        · simp only [bddEmpty, gammaGroundMeasuredVFSemiringClass_empty] }

@[simp] theorem forgetPositive_class {k : ℕ} (A : BddObj hc S k) :
    forgetPositive hc hv S (bddPositiveClass hc hv S A) =
      gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv A.1 := by
  exact PositiveGrothendieck.lift_of (bddSemiringPresentation hc hv S) _ ⟨k, A⟩

/-- The additive map `K₊ μVF^bdd[k] → K₊ μVF[*]` induced by the inclusion. -/
def forgetKPlus (k : ℕ) :
    BddKPlus hc hv S k →+ GammaGroundMeasuredVFPositiveSemiring S.toGammaGroundContext hc hv :=
  PositiveAdditiveGrothendieck.lift (bddPresentation hc hv S k)
    { toFun := fun a => gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv a.1
      iso := fun ⟨f⟩ => gammaGroundMeasuredVFSemiringClass_iso _ _ _ f
      empty := gammaGroundMeasuredVFSemiringClass_empty _ _ _
      scissor := gammaGroundMeasuredVFSemiringClass_scissor _ _ _ }

@[simp] theorem forgetKPlus_class {k : ℕ} (A : BddObj hc S k) :
    forgetKPlus hc hv S k (bddPlusClass hc hv S A) =
      gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv A.1 := by
  exact PositiveAdditiveGrothendieck.lift_of (bddPresentation hc hv S k) _ A

/-- Every element of `K₊ μVF^bdd[k]` is a finite sum of classes of bounded objects. -/
theorem bddKPlus_eq_sum {k : ℕ} (x : BddKPlus hc hv S k) :
    ∃ l : List (BddObj hc S k), x = (l.map (bddPlusClass hc hv S)).sum := by
  classical
  let P := bddPresentation hc hv S k
  obtain ⟨f, rfl⟩ := (PositiveAdditiveGrothendieck.congruence P).mk'_surjective x
  change ∃ l : List (BddObj hc S k),
    PositiveAdditiveGrothendieck.quotientHom P f = (l.map (bddPlusClass hc hv S)).sum
  induction f using Finsupp.induction with
  | zero => exact ⟨[], map_zero _⟩
  | single_add a n f _ _ ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨List.replicate n a ++ l, ?_⟩
    have hsingle : Finsupp.single a n = n • PositiveAdditiveGrothendieck.generator a := by
      rw [PositiveAdditiveGrothendieck.generator, Finsupp.smul_single, nsmul_eq_mul, mul_one]
      rfl
    rw [hsingle, map_add, map_nsmul, hl, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate]
    rfl

end Measured

end SpecializingHK.PaperI.Section5
