import SpecializingHK.PaperI.Section5.Bounded

/-!
# Base change of measured VF classes

An inclusion of paper bases in the same ambient model gives maps on measured VF objects
and their Grothendieck classes. The ambient carriers and forms give the same bounds after
base change. For `S⟨a⟩`, the inclusion argument of every map is `S.le_extend hc a ha`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section5

open SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) {S S' : PaperBase M}
  (hle : S.base ≤ S'.base)

include hle

private theorem baseChange_gamma :
    S.toGammaGroundContext.base.gamma ⊆ S'.toGammaGroundContext.base.gamma := by
  rintro γ ⟨t, ht, rfl⟩
  exact ⟨t, hle ht, rfl⟩

/-- Enlarge the parameters of a measured VF object in the same ambient model. -/
def objBaseChange {k : ℕ} (A : Obj hc S k) : Obj hc S' k :=
  A.monoBase hle (baseChange_gamma hle)

/-- The original bound in `Γ(S)` is also a bound in `Γ(S')`. -/
theorem isBounded_baseChange {k : ℕ} {A : Obj hc S k} (hA : IsBounded hc S A) :
    IsBounded hc S' (objBaseChange hc hle A) := by
  obtain ⟨γ, hγ, hb⟩ := hA
  exact ⟨γ, baseChange_gamma hle hγ, hb⟩

/-- Base change restricted to the full subcategory of bounded objects. -/
def bddObjBaseChange {k : ℕ} (A : BddObj hc S k) : BddObj hc S' k :=
  ⟨objBaseChange hc hle A.1, isBounded_baseChange hc hle A.2⟩

/-- The same cut gives a scissor relation over the larger base. -/
theorem objBaseChange_scissor {k : ℕ} {A B D E : Obj hc S k}
    (h : gammaGroundMeasuredVFScissor A B D E) :
    gammaGroundMeasuredVFScissor (objBaseChange hc hle A) (objBaseChange hc hle B)
      (objBaseChange hc hle D) (objBaseChange hc hle E) := by
  obtain ⟨U, X, hX, hA, hB, hD, hE⟩ := h
  subst A B D E
  have hr : S.toGammaGroundContext.base.real ⊆ S'.toGammaGroundContext.base.real := hle
  exact ⟨objBaseChange hc hle U, X.monoBase hr (baseChange_gamma hle), hX, rfl, rfl, rfl, rfl⟩

variable [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- A measured isomorphism over `S` gives one over `S'`. In positive degree,
a pointwise preserving representative over `S` determines a germ over `S'`. -/
theorem objBaseChange_iso {k : ℕ} {A B : Obj hc S k}
    (h : Nonempty (GammaGroundMeasuredVFHom S.toGammaGroundContext.uncountable.le
      S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv A B)) :
    Nonempty (GammaGroundMeasuredVFHom S'.toGammaGroundContext.uncountable.le
      S'.toGammaGroundContext.saturated S'.toGammaGroundContext.small_real hv
      (objBaseChange hc hle A) (objBaseChange hc hle B)) := by
  obtain ⟨f⟩ := h
  have hr : S.toGammaGroundContext.base.real ⊆ S'.toGammaGroundContext.base.real := hle
  let hg := baseChange_gamma hle
  cases k with
  | zero =>
    change GammaGroundZeroMeasuredVFHom A B at f
    change Nonempty (GammaGroundZeroMeasuredVFHom (A.monoBase hle hg) (B.monoBase hle hg))
    exact ⟨⟨⟨f.bijection.map.monoBase hr hg, f.bijection.bijective⟩, f.preserves⟩⟩
  | succ k =>
    let C := S.toGammaGroundContext
    let C' := S'.toGammaGroundContext
    let hk := Nat.zero_lt_succ k
    change GammaGroundMeasuredVFGerm C.uncountable.le C.saturated C.small_real hv hk A B at f
    change Nonempty (GammaGroundMeasuredVFGerm C'.uncountable.le C'.saturated C'.small_real
      hv hk (A.monoBase hle hg) (B.monoBase hle hg))
    obtain ⟨g, _⟩ := f.property
    exact ⟨gammaGroundMeasuredOfRepresentative C'.uncountable.le C'.saturated C'.small_real
      hv hk ⟨g.val.monoBase hr hg, g.val.preserves_monoBase hr hg g.property⟩⟩

/-- Base change on `K₊ μVF^bdd[k]`. -/
def bddKPlusBaseChange (k : ℕ) : BddKPlus hc hv S k →+ BddKPlus hc hv S' k :=
  let P' := bddPresentation hc hv S' k
  PositiveAdditiveGrothendieck.lift (bddPresentation hc hv S k)
    { toFun := fun A => bddPlusClass hc hv S' (bddObjBaseChange hc hle A)
      iso := fun h => positiveClass_iso P' (objBaseChange_iso hc hle hv h)
      empty := positiveClass_empty P'
      scissor := fun h => positiveClass_scissor P' (objBaseChange_scissor hc hle h) }

@[simp] theorem bddKPlusBaseChange_class {k : ℕ} (A : BddObj hc S k) :
    bddKPlusBaseChange hc hle hv k (bddPlusClass hc hv S A) =
      bddPlusClass hc hv S' (bddObjBaseChange hc hle A) :=
  PositiveAdditiveGrothendieck.lift_of (bddPresentation hc hv S k) _ A

/-- Base change on `K^bdd μVF[k]`, induced by the map of positive classes. -/
def bddKBaseChange (k : ℕ) : BddK hc hv S k →+ BddK hc hv S' k :=
  Algebra.GrothendieckAddGroup.lift
    (Algebra.GrothendieckAddGroup.of.comp (bddKPlusBaseChange hc hle hv k))

@[simp] theorem bddKBaseChange_class {k : ℕ} (A : BddObj hc S k) :
    bddKBaseChange hc hle hv k (bddKClass hc hv S A) =
      bddKClass hc hv S' (bddObjBaseChange hc hle A) := by
  change Algebra.GrothendieckAddGroup.lift _
      (Algebra.GrothendieckAddGroup.of (bddPlusClass hc hv S A)) =
    Algebra.GrothendieckAddGroup.of (bddPlusClass hc hv S' (bddObjBaseChange hc hle A))
  rw [Algebra.GrothendieckAddGroup.lift_apply_of, AddMonoidHom.comp_apply,
    bddKPlusBaseChange_class]

/-- Base change on the graded ring `K^bdd μVF[*]`. -/
def bddRingBaseChange : BddRing hc hv S →+* BddRing hc hv S' :=
  Algebra.GrothendieckAddGroup.liftRingHom
    (PositiveGrothendieck.lift (bddSemiringPresentation hc hv S)
      { toFun := fun A => bddClass hc hv S' (bddObjBaseChange hc hle A.2)
        iso := by
          rintro _ _ ⟨k, A, B, h, rfl, rfl⟩
          exact bddClass_iso hc hv S' (objBaseChange_iso hc hle hv h)
        empty := bddClass_empty hc hv S' 0
        unit := bddClass_unit hc hv S'
        product := fun A B => bddClass_product hc hv S'
          (bddObjBaseChange hc hle A.2) (bddObjBaseChange hc hle B.2)
        scissor := by
          rintro _ _ _ _ (⟨k, A, B, D, E, h, rfl, rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl, rfl⟩)
          · exact bddClass_scissor hc hv S' (objBaseChange_scissor hc hle h)
          · change bddClass hc hv S' (bddEmpty hc S' k) + bddClass hc hv S' (bddEmpty hc S' 0) =
              bddClass hc hv S' (bddEmpty hc S' 0) + bddClass hc hv S' (bddEmpty hc S' 0)
            simp only [bddClass_empty] })

@[simp] theorem bddRingBaseChange_class {k : ℕ} (A : BddObj hc S k) :
    bddRingBaseChange hc hle hv (bddClass hc hv S A) =
      bddClass hc hv S' (bddObjBaseChange hc hle A) := by
  rw [bddRingBaseChange, bddClass, Algebra.GrothendieckAddGroup.liftRingHom_apply_of]
  exact PositiveGrothendieck.lift_of (bddSemiringPresentation hc hv S) _ ⟨k, A⟩

/-- Base change on `K₊ μVF[k]` for all measured objects of degree `k`. -/
def vfKPlusBaseChange (k : ℕ) :
    GammaGroundMeasuredVFKPlus (hc := hc) (ground := S.toGammaGroundContext.base)
      S.uncountable.le S.saturated S.small hv k →+
    GammaGroundMeasuredVFKPlus (hc := hc) (ground := S'.toGammaGroundContext.base)
      S'.uncountable.le S'.saturated S'.small hv k :=
  let P' := gammaGroundMeasuredVFPresentation (hc := hc) (ground := S'.toGammaGroundContext.base)
    S'.uncountable.le S'.saturated S'.small hv k
  PositiveAdditiveGrothendieck.lift
    (gammaGroundMeasuredVFPresentation S.uncountable.le S.saturated S.small hv k)
    { toFun := fun A => positiveClass P' (objBaseChange hc hle A)
      iso := fun h => positiveClass_iso P' (objBaseChange_iso hc hle hv h)
      empty := positiveClass_empty P'
      scissor := fun h => positiveClass_scissor P' (objBaseChange_scissor hc hle h) }

@[simp] theorem vfKPlusBaseChange_class {k : ℕ} (A : Obj hc S k) :
    vfKPlusBaseChange hc hle hv k
        (gammaGroundMeasuredVFClass S.uncountable.le S.saturated S.small hv A) =
      gammaGroundMeasuredVFClass S'.uncountable.le S'.saturated S'.small hv
        (objBaseChange hc hle A) :=
  PositiveAdditiveGrothendieck.lift_of _ _ A

/-- Base change on the positive semiring `K₊ μVF[*]` of all measured objects. -/
def vfPositiveBaseChange :
    GammaGroundMeasuredVFPositiveSemiring S.toGammaGroundContext hc hv →+*
      GammaGroundMeasuredVFPositiveSemiring S'.toGammaGroundContext hc hv :=
  let C' := S'.toGammaGroundContext
  PositiveGrothendieck.lift (gammaGroundMeasuredVFSemiringPresentation S.toGammaGroundContext hc hv)
    { toFun := fun A => gammaGroundMeasuredVFSemiringClass C' hc hv (objBaseChange hc hle A.2)
      iso := by
        rintro _ _ ⟨k, A, B, h, rfl, rfl⟩
        obtain ⟨f⟩ := objBaseChange_iso hc hle hv h
        exact gammaGroundMeasuredVFSemiringClass_iso C' hc hv f
      empty := gammaGroundMeasuredVFSemiringClass_empty C' hc hv
      unit := gammaGroundMeasuredVFSemiringClass_unit C' hc hv
      product := fun A B => gammaGroundMeasuredVFSemiringClass_product C' hc hv
        (objBaseChange hc hle A.2) (objBaseChange hc hle B.2)
      scissor := by
        rintro _ _ _ _ (⟨k, A, B, D, E, h, rfl, rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl, rfl⟩)
        · exact gammaGroundMeasuredVFSemiringClass_scissor C' hc hv
            (objBaseChange_scissor hc hle h)
        · change gammaGroundMeasuredVFSemiringClass C' hc hv
              (GammaGroundMeasuredVFData.empty hc C'.base k) +
            gammaGroundMeasuredVFSemiringClass C' hc hv
              (GammaGroundMeasuredVFData.empty hc C'.base 0) =
            gammaGroundMeasuredVFSemiringClass C' hc hv
              (GammaGroundMeasuredVFData.empty hc C'.base 0) +
            gammaGroundMeasuredVFSemiringClass C' hc hv
              (GammaGroundMeasuredVFData.empty hc C'.base 0)
          simp only [gammaGroundMeasuredVFSemiringClass_empty] }

@[simp] theorem vfPositiveBaseChange_class {k : ℕ} (A : Obj hc S k) :
    vfPositiveBaseChange hc hle hv (gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext
        hc hv A) =
      gammaGroundMeasuredVFSemiringClass S'.toGammaGroundContext hc hv
        (objBaseChange hc hle A) := by
  rw [vfPositiveBaseChange, gammaGroundMeasuredVFSemiringClass, PositiveGrothendieck.lift_of]

omit hle

/-- The bounded ring map to `S⟨a⟩` sends a class to that of the same measured object
over the extended base. The degreewise and positive maps use the same inclusion. -/
theorem bddRingBaseChange_extend_class {n k : ℕ} (a : Fin n → M) (ha : ∀ i, iVF (a i))
    (A : BddObj hc S k) :
    bddRingBaseChange hc (S.le_extend hc a ha) hv (bddClass hc hv S A) =
      bddClass hc hv (S.extend hc a ha) (bddObjBaseChange hc (S.le_extend hc a ha) A) :=
  bddRingBaseChange_class hc (S.le_extend hc a ha) hv A

end SpecializingHK.PaperI.Section5
