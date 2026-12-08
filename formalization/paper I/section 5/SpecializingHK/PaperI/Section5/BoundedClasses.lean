import SpecializingHK.PaperI.Section5.Bounded
import SpecializingHK.PaperI.Section2.VFIsoClasses

/-!
# Positive classes of bounded measured VF objects

The tagged disjoint union keeps the VF coordinates and volume forms of its summands.
It represents addition in the bounded presentation, whose classes are exactly the
isomorphism classes of bounded objects.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section2 (VF vfValue)
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section5

open SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
variable {k : ℕ}

/-- The tagged disjoint union of two bounded objects is bounded. -/
theorem isBounded_coprod {A B : Obj hc S k} (hA : IsBounded hc S A) (hB : IsBounded hc S B) :
    IsBounded hc S (gammaGroundMeasuredVFCoprod A B) := by
  obtain ⟨a, ha, hA⟩ := hA
  obtain ⟨b, hb, hB⟩ := hB
  refine ⟨min a b, ?_, fun z => ?_⟩
  · rcases le_total a b with hab | hba
    · rwa [min_eq_left hab]
    · rwa [min_eq_right hba]
  · rcases (mem_gammaGroundMeasuredVFCoprod A B z.val).mp z.property with ⟨x, hx⟩ | ⟨y, hy⟩
    · have hz : gammaGroundMeasuredVFCoprodInl A B x = z := Subtype.ext hx
      rw [← hz, gammaGroundMeasuredVFCoprod_form_left]
      exact ⟨fun i => (show (min a b).val ≤ a.val from min_le_left a b).trans ((hA x).1 i),
        (min_le_left a b).trans (hA x).2⟩
    · have hz : gammaGroundMeasuredVFCoprodInr A B y = z := Subtype.ext hy
      rw [← hz, gammaGroundMeasuredVFCoprod_form_right]
      exact ⟨fun i => (show (min a b).val ≤ b.val from min_le_right a b).trans ((hB y).1 i),
        (min_le_right a b).trans (hB y).2⟩

/-- Tagged disjoint union in `μVF^bdd[k]`. -/
def bddCoprod (A B : BddObj hc S k) : BddObj hc S k :=
  ⟨gammaGroundMeasuredVFCoprod A.1 B.1, isBounded_coprod hc S A.2 B.2⟩

variable [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- Tagged disjoint union represents addition in `K₊ μVF^bdd[k]`. -/
theorem bddPlusClass_coprod (A B : BddObj hc S k) :
    bddPlusClass hc hv S (bddCoprod hc S A B) = bddPlusClass hc hv S A + bddPlusClass hc hv S B := by
  let T := bddCoprod hc S A B
  let l := gammaGroundMeasuredVFCoprodInl A.1 B.1
  let r := gammaGroundMeasuredVFCoprodInr A.1 B.1
  let X := l.image
  let Y := T.1.domain.sdiff X
  have hX : X.carrier ⊆ T.1.domain.carrier := fun _ ⟨a, ha⟩ => ha ▸ (l a).property
  have hY : Y.carrier = r.image.carrier := by
    ext p
    change (p ∈ T.1.domain.carrier ∧ p ∉ X.carrier) ↔ p ∈ r.image.carrier
    constructor
    · rintro ⟨hp, hn⟩
      exact ((mem_gammaGroundMeasuredVFCoprod A.1 B.1 p).mp hp).resolve_left hn
    · rintro ⟨b, hb⟩
      refine ⟨(mem_gammaGroundMeasuredVFCoprod A.1 B.1 p).mpr (Or.inr ⟨b, hb⟩), ?_⟩
      rintro ⟨a, ha⟩
      exact rvTag_disjoint a.val.2 b.val.2 (congrArg Prod.snd (ha.trans hb.symm))
  let C : BddObj hc S k := ⟨T.1.restrict X hX, isBounded_restrict hc S T.2 X hX⟩
  let D : BddObj hc S k :=
    ⟨T.1.restrict Y (fun _ h => h.1), isBounded_restrict hc S T.2 Y (fun _ h => h.1)⟩
  have isoOfBijective {U V : BddObj hc S k} (f : GammaGroundMap U.1.domain V.1.domain)
      (hf : Function.Bijective f) (hcoord : ∀ a, (f a).val.1 = a.val.1)
      (hform : ∀ a, gammaGroundFormValue V.1.form (f a) = gammaGroundFormValue U.1.form a) :
      BddIso hc hv S U V := by
    let ctx := S.toGammaGroundContext
    let e := gammaEssentialOfBijection (show GammaGroundBijection U.1.domain V.1.domain from ⟨f, hf⟩)
    refine ⟨gammaMeasuredHomOfGenericEssential ctx.uncountable.le ctx.saturated ctx.small_real hv e
      (fun p hp => ?_)⟩
    obtain ⟨J, hJ, hweight⟩ := GammaGroundEssentialVFMap.preservesGeneric_id ctx.uncountable.le
      ctx.saturated ctx.small_real hv Values.vfValueHom (gammaGroundMeasuredVFWeight U.1) p hp
    refine ⟨J, gammaGroundJacobian_transfer_VF ctx.uncountable.le ctx.saturated ctx.small_real hv
      (GammaGroundMap.id U.1.domain) f (fun q => (hcoord q).symm) p hp J hJ, ?_⟩
    change gammaGroundMeasuredVFWeight U.1 p = gammaGroundMeasuredVFWeight V.1 (f p) * _
    rw [show gammaGroundMeasuredVFWeight V.1 (f p) = gammaGroundMeasuredVFWeight U.1 p from
      congrArg Subtype.val (hform p)]
    exact hweight
  have hAC : BddIso hc hv S A C := by
    apply isoOfBijective l.toImage ?_ (fun _ => rfl) (gammaGroundMeasuredVFCoprod_form_left A.1 B.1)
    apply l.toImage_bijective
    intro a a' h
    have he := congrArg Subtype.val h
    have hVF := congrArg Prod.fst he
    exact Subtype.ext (Prod.ext hVF (rvLeftTag_injective B.1.arity (congrArg Prod.snd he)))
  have hBD : BddIso hc hv S B D := by
    let f := r.corestrict (fun b => hY.ge ⟨b, rfl⟩)
    apply isoOfBijective f ?_ (fun _ => rfl) (gammaGroundMeasuredVFCoprod_form_right A.1 B.1)
    constructor
    · intro b b' h
      have he := congrArg Subtype.val h
      have hVF := congrArg Prod.fst he
      exact Subtype.ext (Prod.ext hVF (rvRightTag_injective A.1.arity (congrArg Prod.snd he)))
    · intro p
      obtain ⟨b, hb⟩ := hY.le p.property
      exact ⟨b, Subtype.ext hb⟩
  let P := bddPresentation hc hv S k
  have hcut : P.scissor C D T P.empty := ⟨T.1, X, hX, rfl, rfl, rfl, rfl⟩
  calc
    bddPlusClass hc hv S T = bddPlusClass hc hv S C + bddPlusClass hc hv S D := by
      simpa only [positiveClass_empty, add_zero] using (positiveClass_scissor P hcut).symm
    _ = bddPlusClass hc hv S A + bddPlusClass hc hv S B :=
      (congrArg₂ (· + ·) (positiveClass_iso P hAC) (positiveClass_iso P hBD)).symm

/-- Every element of the bounded positive monoid is the class of a bounded object. -/
theorem bddPlusClass_surjective :
    Function.Surjective (bddPlusClass hc hv S (k := k)) :=
  PositiveAdditiveGrothendieck.of_surjective (bddPresentation hc hv S k)
    (bddCoprod hc S) (bddPlusClass_coprod hc S hv)

/-- Equality of bounded positive classes is exactly isomorphism in `μVF^bdd[k]`. -/
theorem bddPlusClass_eq_iff_iso {A B : BddObj hc S k} :
    bddPlusClass hc hv S A = bddPlusClass hc hv S B ↔ BddIso hc hv S A B := by
  let P := bddPresentation hc hv S k
  let ctx := S.toGammaGroundContext
  let forget : BddKPlus hc hv S k →+
      GammaGroundMeasuredVFKPlus (hc := hc) ctx.uncountable.le ctx.saturated ctx.small_real hv k :=
    PositiveAdditiveGrothendieck.lift P
      { toFun := fun U => gammaGroundMeasuredVFClass ctx.uncountable.le ctx.saturated ctx.small_real hv U.1
        iso := fun ⟨f⟩ => gammaGroundMeasuredVFClass_iso _ _ _ _ f
        empty := gammaGroundMeasuredVFClass_empty _ _ _ _
        scissor := positiveClass_scissor
          (gammaGroundMeasuredVFPresentation ctx.uncountable.le ctx.saturated ctx.small_real hv k) }
  constructor
  · intro h
    have hclass (U : BddObj hc S k) : forget (bddPlusClass hc hv S U) =
        gammaGroundMeasuredVFClass ctx.uncountable.le ctx.saturated ctx.small_real hv U.1 :=
      PositiveAdditiveGrothendieck.lift_of P _ U
    have h' := congrArg forget h
    rw [hclass, hclass] at h'
    exact (gammaGroundMeasuredVFClass_eq_iff_iso ctx.uncountable.le ctx.saturated ctx.small_real hv).mp h'
  · exact positiveClass_iso P

/-- Equal classes in `K^bdd μVF[k]` become isomorphic after adding a common bounded summand. -/
theorem exists_bddCoprod_iso_of_bddKClass_eq {A B : BddObj hc S k}
    (h : bddKClass hc hv S A = bddKClass hc hv S B) :
    ∃ Z : BddObj hc S k, BddIso hc hv S (bddCoprod hc S A Z) (bddCoprod hc S B Z) := by
  let f := AddLocalization.addMonoidOf (⊤ : AddSubmonoid (BddKPlus hc hv S k))
  obtain ⟨x, hx⟩ := f.exists_of_eq h
  obtain ⟨Z, hZ⟩ := bddPlusClass_surjective hc S hv x.val
  refine ⟨Z, (bddPlusClass_eq_iff_iso hc S hv).mp ?_⟩
  simpa only [bddPlusClass_coprod, hZ, add_comm _ x.val] using hx

end SpecializingHK.PaperI.Section5
