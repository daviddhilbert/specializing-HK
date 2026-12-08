import «section 3».GammaGroundMeasuredVFScissors
import «section 3».GammaMeasuredVFProductArrows
import «section 3».GammaGroundJacobianVFTransfer
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVTags
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundFiniteUnions
import HilbertMathlib.Foundation.Grothendieck.PositiveAdditiveRepresentatives

/-!
# Positive classes of measured VF objects

Tagged unions use the RV zero and one tags and leave the VF tuple and volume form on
each summand unchanged. Finite partitions glue essential measured bijections, so the
quotient by isomorphism has addition by tagged union and satisfies the scissor relations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section3

noncomputable section

namespace SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {hc : CanonicalStructure.IsCanonical (M := M)} {ground : GammaParameters.Base (M := M)}
variable {k r s : ℕ}

local notation "VFObj" => GammaGroundMeasuredVFData hc ground k
local notation "Mixed" => DiamondIntegral.Section2.Mixed M k
local notation "MixedSet" => fun r => GammaGroundDefSet hc ground (rawMixedSpace (M := M) k r)

private def tagMixed (X : MixedSet r)
    (tag : GammaGroundMap (GammaGroundDefSet.univ hc ground (rawRVSpace r))
      (GammaGroundDefSet.univ hc ground (rawRVSpace s))) :
    GammaGroundMap X (GammaGroundDefSet.univ hc ground (rawMixedSpace k s)) :=
  let vf := GammaGroundDefSet.univ hc ground (rawVFSpace k)
  let rv := GammaGroundDefSet.univ hc ground (rawRVSpace r)
  ((GammaGroundMap.id vf).prodMap tag).toUniv.restrict
    (show X.carrier ⊆ (vf.prod rv).carrier from fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)

private def tagLeft (X : MixedSet r) (s : ℕ) :=
  tagMixed X (gammaGroundRVLeftTag (GammaGroundDefSet.univ hc ground (rawRVSpace r)) s)

private def tagRight (Y : MixedSet s) (r : ℕ) :=
  tagMixed Y (gammaGroundRVRightTag (GammaGroundDefSet.univ hc ground (rawRVSpace s)) r)

private theorem tagLeft_injective (X : MixedSet r) (s : ℕ) :
    Function.Injective (tagLeft X s) := by
  intro a b h
  have he : (a.val.1, rvLeftTag s a.val.2) = (b.val.1, rvLeftTag s b.val.2) :=
    congrArg Subtype.val h
  have hv := congrArg (fun p : Mixed (1 + (r + s)) => p.1) he
  exact Subtype.ext (Prod.ext hv (rvLeftTag_injective s (congrArg Prod.snd he)))

private theorem tagRight_injective (Y : MixedSet s) (r : ℕ) :
    Function.Injective (tagRight Y r) := by
  intro a b h
  have he : (a.val.1, rvRightTag r a.val.2) = (b.val.1, rvRightTag r b.val.2) :=
    congrArg Subtype.val h
  have hv := congrArg (fun p : Mixed (1 + (r + s)) => p.1) he
  exact Subtype.ext (Prod.ext hv (rvRightTag_injective r (congrArg Prod.snd he)))

private theorem tagImages_disjoint (X : MixedSet r) (Y : MixedSet s) :
    Disjoint (tagLeft X s).image.carrier (tagRight Y r).image.carrier := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, ha⟩ ⟨b, hb⟩
  exact rvTag_disjoint a.val.2 b.val.2 (congrArg Prod.snd (ha.trans hb.symm))

/-- The tagged disjoint union of two measured VF objects in the same degree. -/
def gammaGroundMeasuredVFCoprod (A B : VFObj) : VFObj where
  arity := 1 + (A.arity + B.arity)
  domain := (tagLeft A.domain B.arity).image.union (tagRight B.domain A.arity).image
  finite a := by
    apply (((A.finite a).image (rvLeftTag B.arity)).union
      ((B.finite a).image (rvRightTag A.arity))).subset
    rintro t (⟨⟨⟨x, u⟩, hu⟩, he⟩ | ⟨⟨⟨x, u⟩, hu⟩, he⟩)
    · have h : (x, rvLeftTag B.arity u) = (a, t) := he
      have hx : x = a := congrArg Prod.fst h
      subst x
      exact Or.inl ⟨u, hu, congrArg Prod.snd h⟩
    · have h : (x, rvRightTag A.arity u) = (a, t) := he
      have hx : x = a := congrArg Prod.fst h
      subst x
      exact Or.inr ⟨u, hu, congrArg Prod.snd h⟩
  form := (A.form.comp ((tagLeft A.domain B.arity).toImage.inverse
    ((tagLeft A.domain B.arity).toImage_bijective (tagLeft_injective A.domain B.arity)))).union
    (B.form.comp ((tagRight B.domain A.arity).toImage.inverse
      ((tagRight B.domain A.arity).toImage_bijective (tagRight_injective B.domain A.arity))))

@[simp] theorem gammaGroundMeasuredVFCoprod_arity (A B : VFObj) :
    (gammaGroundMeasuredVFCoprod A B).arity = 1 + (A.arity + B.arity) := rfl

theorem mem_gammaGroundMeasuredVFCoprod (A B : VFObj) (p : Mixed (1 + (A.arity + B.arity))) :
    p ∈ (gammaGroundMeasuredVFCoprod A B).domain.carrier ↔
      (∃ a : A.domain, (a.val.1, rvLeftTag B.arity a.val.2) = p) ∨
        (∃ b : B.domain, (b.val.1, rvRightTag A.arity b.val.2) = p) := Iff.rfl

/-- Include the left summand by adding its RV tag and padding. -/
def gammaGroundMeasuredVFCoprodInl (A B : VFObj) :
    GammaGroundMap A.domain (gammaGroundMeasuredVFCoprod A B).domain :=
  (tagLeft A.domain B.arity).corestrict (fun a => Or.inl ⟨a, rfl⟩)

/-- Include the right summand by adding its RV tag and padding. -/
def gammaGroundMeasuredVFCoprodInr (A B : VFObj) :
    GammaGroundMap B.domain (gammaGroundMeasuredVFCoprod A B).domain :=
  (tagRight B.domain A.arity).corestrict (fun b => Or.inr ⟨b, rfl⟩)

@[simp] theorem gammaGroundMeasuredVFCoprodInl_val (A B : VFObj) (a : A.domain) :
    (gammaGroundMeasuredVFCoprodInl A B a).val = (a.val.1, rvLeftTag B.arity a.val.2) := rfl

@[simp] theorem gammaGroundMeasuredVFCoprodInr_val (A B : VFObj) (b : B.domain) :
    (gammaGroundMeasuredVFCoprodInr A B b).val = (b.val.1, rvRightTag A.arity b.val.2) := rfl

@[simp] theorem gammaGroundMeasuredVFCoprod_form_left (A B : VFObj) (a : A.domain) :
    gammaGroundFormValue (gammaGroundMeasuredVFCoprod A B).form
      (gammaGroundMeasuredVFCoprodInl A B a) = gammaGroundFormValue A.form a := by
  let l := (tagLeft A.domain B.arity).toImage
  let r := (tagRight B.domain A.arity).toImage
  have he : (gammaGroundMeasuredVFCoprod A B).form (gammaGroundMeasuredVFCoprodInl A B a) = A.form a := by
    change ((A.form.comp (l.inverse _)).union (B.form.comp (r.inverse _)))
      ⟨(l a).val, Or.inl (l a).property⟩ = _
    rw [GammaGroundMap.union_on_left, GammaGroundMap.comp_apply, GammaGroundMap.inverse_apply]
  exact congrArg (fun z => cast (gammaCarrier hc) z.val) he

@[simp] theorem gammaGroundMeasuredVFCoprod_form_right (A B : VFObj) (b : B.domain) :
    gammaGroundFormValue (gammaGroundMeasuredVFCoprod A B).form
      (gammaGroundMeasuredVFCoprodInr A B b) = gammaGroundFormValue B.form b := by
  let l := (tagLeft A.domain B.arity).toImage
  let r := (tagRight B.domain A.arity).toImage
  have he : (gammaGroundMeasuredVFCoprod A B).form (gammaGroundMeasuredVFCoprodInr A B b) = B.form b := by
    change ((A.form.comp (l.inverse _)).union (B.form.comp (r.inverse _)))
      ⟨(r b).val, Or.inr (r b).property⟩ = _
    rw [GammaGroundMap.union_on_right _ _ (tagImages_disjoint A.domain B.domain),
      GammaGroundMap.comp_apply, GammaGroundMap.inverse_apply]
  exact congrArg (fun z => cast (gammaCarrier hc) z.val) he

/-! A partition embeds each piece without changing the VF coordinates or its form. RV labels
may be changed by the embedding, but the new label depends only on the old one. This lets us
transport a fixed-label Jacobian chart of a piece to a chart of the glued map. -/

private structure VFPiece (A B : VFObj) where
  map : GammaGroundMap A.domain B.domain
  vf_eq : ∀ a, (map a).val.1 = a.val.1
  rv_eq : ∀ {a b}, a.val.2 = b.val.2 → (map a).val.2 = (map b).val.2
  form_eq : ∀ a, gammaGroundFormValue B.form (map a) = gammaGroundFormValue A.form a

private def VFPiece.id (A : VFObj) : VFPiece A A :=
  ⟨GammaGroundMap.id A.domain, fun _ => rfl, fun h => h, fun _ => rfl⟩

private def VFPiece.comp {A B C : VFObj} (g : VFPiece B C) (f : VFPiece A B) : VFPiece A C :=
  ⟨g.map.comp f.map, fun a => (g.vf_eq (f.map a)).trans (f.vf_eq a),
    fun h => g.rv_eq (f.rv_eq h), fun a => (g.form_eq (f.map a)).trans (f.form_eq a)⟩

private def VFPiece.inl (A B : VFObj) : VFPiece A (gammaGroundMeasuredVFCoprod A B) :=
  ⟨gammaGroundMeasuredVFCoprodInl A B, fun _ => rfl, congrArg (rvLeftTag B.arity),
    gammaGroundMeasuredVFCoprod_form_left A B⟩

private def VFPiece.inr (A B : VFObj) : VFPiece B (gammaGroundMeasuredVFCoprod A B) :=
  ⟨gammaGroundMeasuredVFCoprodInr A B, fun _ => rfl, congrArg (rvRightTag A.arity),
    gammaGroundMeasuredVFCoprod_form_right A B⟩

private def VFPiece.restrict (A : VFObj) (X : MixedSet A.arity) (hX : X.carrier ⊆ A.domain.carrier) :
    VFPiece (A.restrict X hX) A :=
  ⟨GammaGroundMap.inclusion hX, fun _ => rfl, fun h => h, fun _ => rfl⟩

private def VFPiece.corestrict {A B : VFObj} (i : VFPiece A B) {X : MixedSet B.arity}
    (hX : X.carrier ⊆ B.domain.carrier) (h : ∀ a, (i.map a).val ∈ X.carrier) :
    VFPiece A (B.restrict X hX) :=
  ⟨i.map.corestrict h, i.vf_eq, i.rv_eq, i.form_eq⟩

private structure VFPartition {ι : Type} (pieces : ι → VFObj) (A : VFObj) where
  part : ∀ i, VFPiece (pieces i) A
  bijective : Function.Bijective (fun p : Σ i, (pieces i).domain => (part p.1).map p.2)

private def VFPartition.single (A : VFObj) : VFPartition (fun _ : Unit => A) A where
  part _ := VFPiece.id A
  bijective := ⟨by rintro ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩ h; cases h; rfl, fun a => ⟨⟨(), a⟩, rfl⟩⟩

private def VFPartition.reindex {ι ι' : Type} {pieces : ι' → VFObj} {A : VFObj}
    (P : VFPartition pieces A) (e : ι ≃ ι') : VFPartition (pieces ∘ e) A where
  part i := P.part (e i)
  bijective := P.bijective.comp
    (Equiv.sigmaCongrLeft (β := fun i => ↥(pieces i).domain) e).bijective

private def VFPartition.coprod {ι ι' : Type} {As : ι → VFObj} {Bs : ι' → VFObj} {A B : VFObj}
    (P : VFPartition As A) (Q : VFPartition Bs B) :
    VFPartition (Sum.elim As Bs) (gammaGroundMeasuredVFCoprod A B) := by
  let e : A.domain ⊕ B.domain ≃ (gammaGroundMeasuredVFCoprod A B).domain :=
    Equiv.ofBijective (Sum.elim (gammaGroundMeasuredVFCoprodInl A B)
      (gammaGroundMeasuredVFCoprodInr A B)) (by
      constructor
      · intro a b h
        cases a with
        | inl a =>
          cases b with
          | inl b =>
            have he := congrArg (fun p : (gammaGroundMeasuredVFCoprod A B).domain => p.val) h
            exact congrArg Sum.inl (tagLeft_injective A.domain B.arity (Subtype.ext he))
          | inr b => exact (rvTag_disjoint a.val.2 b.val.2 (congrArg (fun p => p.val.2) h)).elim
        | inr a =>
          cases b with
          | inl b => exact (rvTag_disjoint b.val.2 a.val.2 (congrArg (fun p => p.val.2) h.symm)).elim
          | inr b =>
            have he := congrArg (fun p : (gammaGroundMeasuredVFCoprod A B).domain => p.val) h
            exact congrArg Sum.inr (tagRight_injective B.domain A.arity (Subtype.ext he))
      · rintro ⟨z, ⟨a, ha⟩ | ⟨b, hb⟩⟩
        · exact ⟨.inl a, Subtype.ext ha⟩
        · exact ⟨.inr b, Subtype.ext hb⟩)
  let part : ∀ i, VFPiece ((Sum.elim As Bs) i) (gammaGroundMeasuredVFCoprod A B)
    | .inl i => (VFPiece.inl A B).comp (P.part i)
    | .inr i => (VFPiece.inr A B).comp (Q.part i)
  refine ⟨part, ?_⟩
  let split := Equiv.sumSigmaDistrib (fun i => ((Sum.elim As Bs) i).domain)
  let sides := (Equiv.ofBijective _ P.bijective).sumCongr (Equiv.ofBijective _ Q.bijective)
  have he : (fun p : Σ i, ((Sum.elim As Bs) i).domain => (part p.1).map p.2) =
      (split.trans (sides.trans e)).toFun := by
    funext p
    rcases p with ⟨i, p⟩
    cases i <;> rfl
  rw [he]
  exact (split.trans (sides.trans e)).bijective

private def VFPartition.cut (A : VFObj) (X : MixedSet A.arity) (hX : X.carrier ⊆ A.domain.carrier) :
    VFPartition (Sum.elim (fun _ : Unit => A.restrict X hX)
      (fun _ : Unit => A.restrict (A.domain.sdiff X) (fun _ h => h.1))) A where
  part
    | .inl _ => VFPiece.restrict A X hX
    | .inr _ => VFPiece.restrict A (A.domain.sdiff X) (fun _ h => h.1)
  bijective := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ h
      rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩
      · exact congrArg (Sigma.mk (Sum.inl () : Unit ⊕ Unit))
          (Subtype.ext (congrArg (fun p : A.domain => p.val) h))
      · exact (y.property.2 ((congrArg Subtype.val h) ▸ x.property)).elim
      · exact (x.property.2 ((congrArg Subtype.val h).symm ▸ y.property)).elim
      · exact congrArg (Sigma.mk (Sum.inr () : Unit ⊕ Unit))
          (Subtype.ext (congrArg (fun p : A.domain => p.val) h))
    · intro a
      by_cases ha : a.val ∈ X.carrier
      · exact ⟨⟨.inl (), ⟨a.val, ha⟩⟩, rfl⟩
      · exact ⟨⟨.inr (), ⟨a.val, a.property, ha⟩⟩, rfl⟩

section Gluing

variable {ι : Type} [Finite ι] {P Q : Space LRV M} {P' Q' : ι → Space LRV M}
variable {A : GammaGroundDefSet hc ground P} {B : GammaGroundDefSet hc ground Q}
variable {X : ∀ i, GammaGroundDefSet hc ground (P' i)}
variable {Y : ∀ i, GammaGroundDefSet hc ground (Q' i)}

private def unionImages (l : ∀ i, GammaGroundMap (X i) A) : GammaGroundDefSet hc ground P :=
  ⟨⋃ i, (l i).image.carrier, GammaGroundDefinable.iUnion (fun i => (l i).image.definable)⟩

private def unionIn (l : ∀ i, GammaGroundMap (X i) A) (p : Σ i, X i) : unionImages l :=
  ⟨(l p.1 p.2).val, Set.mem_iUnion.mpr ⟨p.1, p.2, rfl⟩⟩

private theorem unionIn_surjective (l : ∀ i, GammaGroundMap (X i) A) :
    Function.Surjective (unionIn l) := by
  rintro ⟨z, hz⟩
  obtain ⟨i, p, hp⟩ := Set.mem_iUnion.mp hz
  exact ⟨⟨i, p⟩, Subtype.ext hp⟩

private theorem glueBijections (l : ∀ i, GammaGroundMap (X i) A) (r : ∀ i, GammaGroundMap (Y i) B)
    (hl : Function.Injective (unionIn l)) (hr : Function.Injective (unionIn r))
    (f : ∀ i, GammaGroundBijection (X i) (Y i)) :
    ∃ F : GammaGroundBijection (unionImages l) (unionImages r),
      ∀ i (p : X i), F.map (unionIn l ⟨i, p⟩) = unionIn r ⟨i, (f i).map p⟩ := by
  let L := Equiv.ofBijective (unionIn l) ⟨hl, unionIn_surjective l⟩
  let R := Equiv.ofBijective (unionIn r) ⟨hr, unionIn_surjective r⟩
  let pieces := Equiv.sigmaCongrRight (fun i => Equiv.ofBijective _ (f i).bijective)
  let e := (L.symm.trans pieces).trans R
  have he (i : ι) (p : X i) : e (unionIn l ⟨i, p⟩) = unionIn r ⟨i, (f i).map p⟩ := by
    change R (pieces (L.symm (L ⟨i, p⟩))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  let pairs i := (l i).pair ((r i).comp (f i).map)
  have hgraph : GammaGroundDefinable hc ground (P.prod Q)
      {z | ∃ p : unionImages l, p.val = z.1 ∧ (e p).val = z.2} := by
    apply (GammaGroundDefinable.iUnion (fun i => (pairs i).image.definable)).congr
    intro z
    constructor
    · intro hz
      obtain ⟨i, p, hp⟩ := Set.mem_iUnion.mp hz
      refine ⟨unionIn l ⟨i, p⟩, congrArg Prod.fst hp, ?_⟩
      rw [he]
      exact congrArg Prod.snd hp
    · rintro ⟨a, ha, hb⟩
      obtain ⟨⟨i, p⟩, rfl⟩ := unionIn_surjective l a
      rw [he] at hb
      exact Set.mem_iUnion.mpr ⟨i, p, Prod.ext ha hb⟩
  exact ⟨⟨⟨e, hgraph⟩, e.bijective⟩, he⟩

end Gluing

section Measured

variable [CharZero (DiamondIntegral.Section2.VF M)] {G : Type} [LinearOrderedCommGroupWithZero G]
variable [Valued (DiamondIntegral.Section2.VF M) G]
variable {κ : Cardinal} (hκ : Cardinal.aleph0 ≤ κ) (hs : Saturated M κ)
variable (hS : Cardinal.mk ground.real < κ)
variable (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

local notation "IsoVF" => fun A B => Nonempty (GammaGroundMeasuredVFHom hκ hs hS hv A B)

private theorem isoRefl (A : VFObj) : IsoVF A A := by
  let _ := gammaGroundMeasuredVFGroupoid (hc := hc) (ground := ground) hκ hs hS hv k
  exact ⟨𝟙 A⟩

private theorem isoSymm {A B : VFObj} (f : IsoVF A B) : IsoVF B A := by
  let _ := gammaGroundMeasuredVFGroupoid (hc := hc) (ground := ground) hκ hs hS hv k
  exact ⟨Groupoid.inv f.some⟩

private theorem isoTrans {A B C : VFObj} (f : IsoVF A B) (g : IsoVF B C) : IsoVF A C := by
  let _ := gammaGroundMeasuredVFGroupoid (hc := hc) (ground := ground) hκ hs hS hv k
  exact ⟨(show A ⟶ B from f.some) ≫ (show B ⟶ C from g.some)⟩

private theorem VFPiece.isoOfBijective {A B : VFObj} (i : VFPiece A B)
    (hi : Function.Bijective i.map) : IsoVF A B := by
  let f := gammaEssentialOfBijection (show GammaGroundBijection A.domain B.domain from ⟨i.map, hi⟩)
  refine ⟨gammaMeasuredHomOfGenericEssential hκ hs hS hv f (fun p hp => ?_)⟩
  obtain ⟨J, hJ, hweight⟩ := GammaGroundEssentialVFMap.preservesGeneric_id hκ hs hS hv
    Values.vfValueHom (gammaGroundMeasuredVFWeight A) p hp
  refine ⟨J, gammaGroundJacobian_transfer_VF hκ hs hS hv (GammaGroundMap.id A.domain) i.map
    (fun q => (i.vf_eq q).symm) p hp J hJ, ?_⟩
  change gammaGroundMeasuredVFWeight A p = gammaGroundMeasuredVFWeight B (i.map p) * _
  rw [show gammaGroundMeasuredVFWeight B (i.map p) = gammaGroundMeasuredVFWeight A p from
    congrArg Subtype.val (i.form_eq p)]
  exact hweight

variable {ι : Type} [Finite ι] {As Bs : ι → GammaGroundMeasuredVFData hc ground k}
variable {A B : GammaGroundMeasuredVFData hc ground k}

private def VFPartition.cutMaps (P : VFPartition As A) (X : ∀ i, MixedSet (As i).arity)
    (hX : ∀ i, (X i).carrier ⊆ (As i).domain.carrier) :=
  fun i => (P.part i).map.restrict (hX i)

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem VFPartition.cutMaps_injective (P : VFPartition As A) (X : ∀ i, MixedSet (As i).arity)
    (hX : ∀ i, (X i).carrier ⊆ (As i).domain.carrier) :
    Function.Injective (unionIn (P.cutMaps X hX)) := by
  let e (p : Σ i, X i) : Σ i, (As i).domain := ⟨p.1, ⟨p.2.val, hX p.1 p.2.property⟩⟩
  intro p q hpq
  have he : e p = e q := P.bijective.injective
    (Subtype.ext (congrArg (fun a : unionImages (P.cutMaps X hX) => a.val) hpq))
  cases p with
  | mk i p =>
    cases q with
    | mk j q =>
      have hij : i = j := congrArg Sigma.fst he
      subst j
      have hab : (⟨p.val, hX i p.property⟩ : (As i).domain) = ⟨q.val, hX i q.property⟩ :=
        eq_of_heq (Sigma.mk.inj_iff.mp he).2
      exact congrArg (Sigma.mk i) (Subtype.ext (congrArg (fun a : (As i).domain => a.val) hab))

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem VFPartition.cutMaps_subset (P : VFPartition As A) (X : ∀ i, MixedSet (As i).arity)
    (hX : ∀ i, (X i).carrier ⊆ (As i).domain.carrier) :
    (unionImages (P.cutMaps X hX)).carrier ⊆ A.domain.carrier := by
  intro a ha
  obtain ⟨i, p, rfl⟩ := Set.mem_iUnion.mp ha
  exact (P.cutMaps X hX i p).property

omit [CharZero (DiamondIntegral.Section2.VF M)] in
include hκ hs hS hv in
private theorem VFPartition.cutMaps_cofull (P : VFPartition As A) (X : ∀ i, MixedSet (As i).arity)
    (hX : ∀ i, (X i).carrier ⊆ (As i).domain.carrier)
    (hsX : ∀ i, DiamondIntegral.Section2.vfDimension ((As i).domain.sdiff (X i)).carrier <
      (k : WithBot ℕ)) :
    DiamondIntegral.Section2.vfDimension (A.domain.sdiff (unionImages (P.cutMaps X hX))).carrier <
      (k : WithBot ℕ) := by
  by_cases hk : k = 0
  · subst k
    have he : (A.domain.sdiff (unionImages (P.cutMaps X hX))).carrier = ∅ := by
      apply Set.sdiff_eq_empty.mpr
      intro z hz
      obtain ⟨⟨i, a⟩, ha⟩ := P.bijective.surjective ⟨z, hz⟩
      have hi := Set.sdiff_eq_empty.mp ((vf_small_zero_iff_empty _).mp (hsX i))
      exact Set.mem_iUnion.mpr ⟨i, ⟨a.val, hi a.property⟩, congrArg Subtype.val ha⟩
    rw [he, DiamondIntegral.Section2.vfDimension_empty]
    exact WithBot.bot_lt_coe 0
  · have hk' := Nat.pos_of_ne_zero hk
    apply gammaGround_small_complement_of_generic A.domain _ hκ hs hS hv hk'
    intro z
    obtain ⟨⟨i, a⟩, ha⟩ := P.bijective.surjective z.val
    have hvaz : a.val.1 = z.val.val.1 := ((P.part i).vf_eq a).symm.trans
      (congrArg (fun p : A.domain => p.val.1) ha)
    have hgen : AlgebraicIndependent (vfParameterField ground.real) a.val.1 := hvaz ▸ z.property
    have haX := gammaGround_mem_of_small_complement (X i) hκ hs hS hv hk' (hsX i) ⟨a, hgen⟩
    exact Set.mem_iUnion.mpr ⟨i, ⟨a.val, haX⟩, congrArg Subtype.val ha⟩

private theorem VFPartition.glueIso (P : VFPartition As A) (Q : VFPartition Bs B)
    (h : ∀ i, IsoVF (As i) (Bs i)) : IsoVF A B := by
  choose f hf using fun i => gammaMeasuredHom_generic_representative hκ hs hS hv (h i).some
  let l := P.cutMaps (fun i => (f i).source) (fun i => (f i).source_subset)
  let r := Q.cutMaps (fun i => (f i).target) (fun i => (f i).target_subset)
  obtain ⟨F, hF⟩ := glueBijections l r (P.cutMaps_injective _ _) (Q.cutMaps_injective _ _)
    (fun i => ⟨(f i).map, (f i).bijective⟩)
  let e : GammaGroundEssentialVFMap A.domain B.domain := {
    source := unionImages l
    target := unionImages r
    source_subset := P.cutMaps_subset _ _
    target_subset := Q.cutMaps_subset _ _
    source_small := P.cutMaps_cofull hκ hs hS hv _ _ (fun i => (f i).source_small)
    target_small := Q.cutMaps_cofull hκ hs hS hv _ _ (fun i => (f i).target_small)
    map := F.map
    bijective := F.bijective }
  refine ⟨gammaMeasuredHomOfGenericEssential hκ hs hS hv e (fun z hz => ?_)⟩
  obtain ⟨⟨i, p⟩, rfl⟩ := unionIn_surjective l z
  let ip (a : (f i).source) : (As i).domain := ⟨a.val, (f i).source_subset a.property⟩
  let iq (b : (f i).target) : (Bs i).domain := ⟨b.val, (f i).target_subset b.property⟩
  have hvp (a : (f i).source) : (unionIn l ⟨i, a⟩).val.1 = a.val.1 := (P.part i).vf_eq (ip a)
  have hp : AlgebraicIndependent (vfParameterField ground.real) p.val.1 := hvp p ▸ hz
  have he (a : (f i).source) : e.map (unionIn l ⟨i, a⟩) = unionIn r ⟨i, (f i).map a⟩ := hF i a
  obtain ⟨J, ⟨chart, ⟨ρ, hρ⟩, hJ⟩, hw⟩ := hf i p hp
  refine ⟨J, ⟨chart, ⟨ρ, fun x hx => ?_⟩, hvp p ▸ hJ⟩, ?_⟩
  · obtain ⟨hxA, hchart⟩ := hρ x (hvp p ▸ hx)
    let a : (f i).source := ⟨(x, p.val.2), hxA⟩
    have ha : (unionIn l ⟨i, a⟩).val = (x, (unionIn l ⟨i, p⟩).val.2) :=
      Prod.ext (hvp a) ((P.part i).rv_eq (a := ip a) (b := ip p) rfl)
    refine ⟨ha ▸ (unionIn l ⟨i, a⟩).property, ?_⟩
    rw [show (⟨(x, (unionIn l ⟨i, p⟩).val.2), _⟩ : e.source) = unionIn l ⟨i, a⟩ from
      Subtype.ext ha.symm, he a, he p]
    have hlabel := congrArg (fun y : Mixed (Bs i).arity => y.2) hchart
    exact Prod.ext (((Q.part i).vf_eq (iq ((f i).map a))).trans (congrArg Prod.fst hchart))
      ((Q.part i).rv_eq hlabel)
  · have hleft := congrArg Subtype.val ((P.part i).form_eq (ip p))
    have hright := congrArg Subtype.val ((Q.part i).form_eq (iq ((f i).map p)))
    have hy : (⟨(e.map (unionIn l ⟨i, p⟩)).val, e.target_subset (e.map _).property⟩ : B.domain) =
        (Q.part i).map (iq ((f i).map p)) :=
      Subtype.ext (congrArg (fun y : e.target => y.val) (he p))
    change gammaGroundMeasuredVFWeight A ((P.part i).map (ip p)) =
      gammaGroundMeasuredVFWeight B ⟨(e.map (unionIn l ⟨i, p⟩)).val, _⟩ * _
    rw [hy]
    exact hleft.trans (hw.trans (congrArg (· * Values.vfValueHom J) hright.symm))

private theorem coprodCut_iso (A : VFObj) (X : MixedSet A.arity) (hX : X.carrier ⊆ A.domain.carrier) :
    IsoVF (gammaGroundMeasuredVFCoprod (A.restrict X hX)
      (A.restrict (A.domain.sdiff X) (fun _ h => h.1))) A := by
  apply VFPartition.glueIso hκ hs hS hv
    ((VFPartition.single _).coprod (VFPartition.single _)) (VFPartition.cut A X hX)
  intro i
  cases i <;> exact isoRefl hκ hs hS hv _

/-- Isomorphisms on the two summands induce an isomorphism of their tagged unions. -/
theorem gammaGroundMeasuredVFCoprod_iso {A A' B B' : VFObj}
    (f : Nonempty (GammaGroundMeasuredVFHom hκ hs hS hv A A'))
    (g : Nonempty (GammaGroundMeasuredVFHom hκ hs hS hv B B')) :
    Nonempty (GammaGroundMeasuredVFHom hκ hs hS hv
      (gammaGroundMeasuredVFCoprod A B) (gammaGroundMeasuredVFCoprod A' B')) := by
  apply VFPartition.glueIso hκ hs hS hv
    ((VFPartition.single A).coprod (VFPartition.single B))
    ((VFPartition.single A').coprod (VFPartition.single B'))
  intro i
  cases i
  · exact f
  · exact g

private theorem coprodComm_iso (A B : VFObj) :
    IsoVF (gammaGroundMeasuredVFCoprod A B) (gammaGroundMeasuredVFCoprod B A) := by
  apply VFPartition.glueIso hκ hs hS hv
    ((VFPartition.single A).coprod (VFPartition.single B))
    (((VFPartition.single B).coprod (VFPartition.single A)).reindex (Equiv.sumComm Unit Unit))
  intro i
  cases i <;> exact isoRefl hκ hs hS hv _

private theorem coprodAssoc_iso (A B C : VFObj) :
    IsoVF (gammaGroundMeasuredVFCoprod (gammaGroundMeasuredVFCoprod A B) C)
      (gammaGroundMeasuredVFCoprod A (gammaGroundMeasuredVFCoprod B C)) := by
  let P := VFPartition.single A
  let Q := VFPartition.single B
  let R := VFPartition.single C
  apply VFPartition.glueIso hκ hs hS hv ((P.coprod Q).coprod R)
    ((P.coprod (Q.coprod R)).reindex (Equiv.sumAssoc Unit Unit Unit))
  rintro ((a | b) | c) <;> exact isoRefl hκ hs hS hv _

private theorem coprodEmpty_iso (A : VFObj) :
    IsoVF (gammaGroundMeasuredVFCoprod A (GammaGroundMeasuredVFData.empty hc ground k)) A := by
  let B := GammaGroundMeasuredVFData.empty hc ground k
  apply isoSymm hκ hs hS hv
  apply VFPiece.isoOfBijective hκ hs hS hv (VFPiece.inl A B)
  constructor
  · intro a b h
    have he := congrArg (fun p : (gammaGroundMeasuredVFCoprod A B).domain => p.val) h
    exact tagLeft_injective A.domain B.arity (Subtype.ext he)
  · rintro ⟨_, ⟨a, ha⟩ | ⟨b, _⟩⟩
    · exact ⟨a, Subtype.ext ha⟩
    · exact b.property.elim

/-- The tagged disjoint union represents addition in the fixed-degree positive VF monoid. -/
theorem gammaGroundMeasuredVFClass_coprod (A B : VFObj) :
    gammaGroundMeasuredVFClass hκ hs hS hv (gammaGroundMeasuredVFCoprod A B) =
      gammaGroundMeasuredVFClass hκ hs hS hv A + gammaGroundMeasuredVFClass hκ hs hS hv B := by
  let T := gammaGroundMeasuredVFCoprod A B
  let X := (tagLeft A.domain B.arity).image
  have hX : X.carrier ⊆ T.domain.carrier := fun _ h => Or.inl h
  have hY : (T.domain.sdiff X).carrier = (tagRight B.domain A.arity).image.carrier := by
    ext p
    constructor
    · rintro ⟨hp, hn⟩
      exact hp.resolve_left hn
    · intro hp
      exact ⟨Or.inr hp, fun hx => Set.disjoint_left.mp (tagImages_disjoint A.domain B.domain) hx hp⟩
  let l := (VFPiece.inl A B).corestrict hX (fun a => ⟨a, rfl⟩)
  let r := (VFPiece.inr A B).corestrict (X := T.domain.sdiff X) (fun _ h => h.1)
    (fun b => hY.ge ⟨b, rfl⟩)
  have hl : Function.Bijective l.map := by
    constructor
    · intro a b h
      exact tagLeft_injective A.domain B.arity (Subtype.ext (congrArg (fun p : X => p.val) h))
    · rintro ⟨_, a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
  have hr : Function.Bijective r.map := by
    constructor
    · intro a b h
      exact tagRight_injective B.domain A.arity
        (Subtype.ext (congrArg (fun p : T.domain.sdiff X => p.val) h))
    · intro p
      obtain ⟨b, hb⟩ := hY.le p.property
      exact ⟨b, Subtype.ext hb⟩
  have hsci := gammaGroundMeasuredVFClass_scissor hκ hs hS hv T X hX
  exact hsci.symm.trans (congrArg₂ (· + ·)
    (gammaGroundMeasuredVFClass_iso hκ hs hS hv (l.isoOfBijective hκ hs hS hv hl).some).symm
    (gammaGroundMeasuredVFClass_iso hκ hs hS hv (r.isoOfBijective hκ hs hS hv hr).some).symm)

/-- Every fixed-degree positive VF class is represented by an object. -/
theorem gammaGroundMeasuredVFClass_surjective :
    Function.Surjective (gammaGroundMeasuredVFClass (hc := hc) (ground := ground) hκ hs hS hv (n := k)) :=
  PositiveAdditiveGrothendieck.of_surjective (gammaGroundMeasuredVFPresentation hκ hs hS hv k)
    gammaGroundMeasuredVFCoprod (gammaGroundMeasuredVFClass_coprod hκ hs hS hv)

/-! The quotient by isomorphism is a commutative additive monoid. Each scissor relation holds
in it by gluing the identity maps of the two pieces. -/

private def vfIsoSetoid : Setoid VFObj where
  r := IsoVF
  iseqv := ⟨isoRefl hκ hs hS hv, isoSymm hκ hs hS hv, isoTrans hκ hs hS hv⟩

private abbrev VFIsoClasses := Quotient (vfIsoSetoid (hc := hc) (k := k) hκ hs hS hv)

private def vfIsoClass (A : VFObj) : VFIsoClasses (hc := hc) (k := k) hκ hs hS hv := Quotient.mk _ A

private instance vfIsoClassesAddCommMonoid : AddCommMonoid (VFIsoClasses (hc := hc) (k := k) hκ hs hS hv) := by
  let S := vfIsoSetoid (hc := hc) (k := k) hκ hs hS hv
  let zero := vfIsoClass hκ hs hS hv (GammaGroundMeasuredVFData.empty hc ground k)
  let add : Quotient S → Quotient S → Quotient S :=
    Quotient.map₂ gammaGroundMeasuredVFCoprod (by
      intro A A' f B B' g
      exact gammaGroundMeasuredVFCoprod_iso hκ hs hS hv (A := A) (A' := A') (B := B) (B' := B') f g)
  exact {
    zero := zero
    add := add
    add_assoc := by
      rintro ⟨A⟩ ⟨B⟩ ⟨C⟩
      exact Quotient.sound (coprodAssoc_iso hκ hs hS hv A B C)
    zero_add := by
      rintro ⟨A⟩
      exact Quotient.sound (isoTrans hκ hs hS hv (coprodComm_iso hκ hs hS hv _ A)
        (coprodEmpty_iso hκ hs hS hv A))
    add_zero := by
      rintro ⟨A⟩
      exact Quotient.sound (coprodEmpty_iso hκ hs hS hv A)
    nsmul := @nsmulRec _ ⟨zero⟩ ⟨add⟩
    add_comm := by
      rintro ⟨A⟩ ⟨B⟩
      exact Quotient.sound (coprodComm_iso hκ hs hS hv A B) }

private def vfKPlusToIsoClasses :
    GammaGroundMeasuredVFKPlus (hc := hc) hκ hs hS hv k →+
      VFIsoClasses (hc := hc) (k := k) hκ hs hS hv :=
  PositiveAdditiveGrothendieck.lift (gammaGroundMeasuredVFPresentation hκ hs hS hv k) {
    toFun := vfIsoClass hκ hs hS hv
    iso := fun h => Quotient.sound h
    empty := by rfl
    scissor := by
      rintro A B D E ⟨U, X, hX, hA, hB, hD, hE⟩
      subst A B D E
      change vfIsoClass hκ hs hS hv _ + vfIsoClass hκ hs hS hv _ = vfIsoClass hκ hs hS hv U + 0
      rw [add_zero]
      exact Quotient.sound (coprodCut_iso hκ hs hS hv U X hX) }

/-- Equality in the fixed-degree positive VF monoid is exactly measured VF isomorphism. -/
theorem gammaGroundMeasuredVFClass_eq_iff_iso {A B : VFObj} :
    gammaGroundMeasuredVFClass hκ hs hS hv A = gammaGroundMeasuredVFClass hκ hs hS hv B ↔
      Nonempty (GammaGroundMeasuredVFHom hκ hs hS hv A B) := by
  constructor
  · intro h
    have hclass (U : VFObj) : vfKPlusToIsoClasses (hc := hc) hκ hs hS hv
        (gammaGroundMeasuredVFClass hκ hs hS hv U) = vfIsoClass hκ hs hS hv U := by
      unfold vfKPlusToIsoClasses
      exact PositiveAdditiveGrothendieck.lift_of (gammaGroundMeasuredVFPresentation hκ hs hS hv k) _ U
    have he := congrArg (vfKPlusToIsoClasses (hc := hc) hκ hs hS hv) h
    rw [hclass, hclass] at he
    exact Quotient.exact he
  · rintro ⟨f⟩
    exact gammaGroundMeasuredVFClass_iso hκ hs hS hv f

end Measured

end SpecializingHK.PaperI.Section2
