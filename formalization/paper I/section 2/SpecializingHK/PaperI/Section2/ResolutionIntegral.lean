import SpecializingHK.PaperI.Section2.Inputs
import SpecializingHK.PaperI.Section2.Resolutions
import SpecializingHK.PaperI.Section2.Bridge
import FubiniTheorems.Prerequisites.Grothendieck.RVZeroStrata
import «section 3».GammaSurjectiveMapDescent
import FubiniTheorems.Fubini.NativeMixedKeyMaps
import Section9.SpecialJacobianGeneric
import «section 3».GammaMeasuredVFProductArrows
import «section 3».GammaCompletedMeasuredInputs
import «section 3».MixedVFJacobianRestriction
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundBijectionRestrictions

/-!
# The contraction of a resolution and its measured integral
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.DefinableGeometry.Space.ofEmbedding
  SpecialTransformations.Section4.rawMixedSpace
  SpecialTransformations.Section4.rawVFSpace SpecialTransformations.Section4.rawRVSpace

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section5 (Primitive canonicalImage canonical_old carrier)
open SpecialTransformations.Section9
open DiamondIntegral.Section3
open DiamondIntegral.Section5 (nativeMixedRVProjection)

noncomputable section

namespace SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M}
/-- A Section 5 definable bijection interpreted over the Γ-ground of the paper's base. -/
def groundSpecialBijection {n m l : ℕ}
    {A : SpecialTransformations.Section5.DefSet (S.base : Set M) n m}
    {D : SpecialTransformations.Section5.DefSet (S.base : Set M) n l}
    (f : SpecialTransformations.Section5.Map A D) (hf : Function.Bijective f) :
    GammaGroundBijection
      (GammaGroundDefSet.ofReal (hc := hc) (ground := S.toGammaGroundContext.base) (rawSpecialSet hc A))
      (GammaGroundDefSet.ofReal (rawSpecialSet hc D)) :=
  ⟨GammaGroundMap.ofReal (rawSpecialMap hc f), hf⟩

namespace Resolution

variable {k r : ℕ} {X : SpecialTransformations.Section5.DefSet (S.base : Set M) k r}
variable (T : Resolution X)

/-- **Notation 2.9.** The resolved set `A^♭`, viewed over the entire Γ-ground. -/
def flatDomain : GammaGroundDefSet hc S.toGammaGroundContext.base
    (rawMixedSpace (M := M) k (k + T.l)) :=
  GammaGroundDefSet.ofReal (rawSpecialSet hc (canonicalImage T.B))

/-- **Notation 2.9.** Projection of the resolved set `A^♭` onto its RV labels `U`. -/
def labelsDomain : GammaGroundDefSet hc S.toGammaGroundContext.base (rawRVSpace (M := M) (k + T.l)) :=
  (nativeMixedRVProjection (T.flatDomain (hc := hc))).image

/-- **Notation 2.9.** The Γ-ground label domain has carrier `U = A^♭_RV`. -/
theorem labelsDomain_carrier : (T.labelsDomain (hc := hc)).carrier = T.labels := by
  ext u
  change (∃ a : T.flatDomain (hc := hc), a.val.2 = u) ↔ u ∈ Prod.snd '' T.flat
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.val, a.property, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, hq⟩, rfl⟩

/-- **Notation 2.9.** The target map `f` reads the first `k` RV coordinates of a flat label. -/
def labelVolume :
    GammaGroundMap (T.labelsDomain (hc := hc))
      (GammaGroundDefSet.univ hc S.toGammaGroundContext.base (rawRVSpace (M := M) k)) :=
  gammaGroundRVSelectCoordinates (Fin.castAdd T.l) _

/-- **Notation 2.9.** The nondegenerate labels `U°` are the labels whose target coordinates
are all different from the RV zero. -/
def nondegenerateDomain : GammaGroundDefSet hc S.toGammaGroundContext.base
    (rawRVSpace (M := M) (k + T.l)) where
  carrier := T.nondegenerate
  definable := by
    classical
    have h := (T.labelVolume (hc := hc)).definable_preimage
      (GammaGroundDefSet.ofReal (hc := hc) (ground := S.toGammaGroundContext.base)
        (rvZeroPattern (S.base : Set M) (∅ : Set (Fin k)))).definable
    apply h.congr
    intro u
    have hu : u ∈ (T.labelsDomain (hc := hc)).carrier ↔ u ∈ T.labels := by
      rw [T.labelsDomain_carrier]
    constructor
    · rintro ⟨a, rfl, ha⟩
      refine ⟨hu.mp a.property, fun i hi => ?_⟩
      exact (ha i).mp ((congrArg Subtype.val hi).trans RVOperations.zero_val)
    · rintro ⟨hU, hNZ⟩
      refine ⟨⟨u, hu.mpr hU⟩, rfl, fun i => ?_⟩
      exact iff_false_intro (fun hi => hNZ i (Subtype.ext (hi.trans RVOperations.zero_val.symm)))

private theorem finiteLabels_of_finiteFlat
    (h : ∀ x, {u | (x, u) ∈ T.flat}.Finite) :
    ∀ t, {u ∈ T.labels | T.f u = t}.Finite := by
  intro t
  obtain ⟨x, hx⟩ := DiamondIntegral.Section2.tupleRV_surjective t
  apply (h x).subset
  intro u hu
  have hu' : u ∈ T.labels ∧ T.f u = t := hu
  rw [Set.mem_ofPred_eq, T.flat_eq]
  refine ⟨hu'.1, fun i => ?_⟩
  exact (congrFun hx i).trans (congrFun hu'.2.symm i)

private theorem nondegenerateDomain_subset_labelsDomain :
    (T.nondegenerateDomain (hc := hc)).carrier ⊆ (T.labelsDomain (hc := hc)).carrier := by
  rw [T.labelsDomain_carrier]
  exact fun _ h => h.1

private def contractionVolume :
    GammaGroundMap (T.nondegenerateDomain (hc := hc))
      (GammaGroundDefSet.univ hc S.toGammaGroundContext.base (rawRVSpace (M := M) k)) :=
  (T.labelVolume (hc := hc)).restrict (T.nondegenerateDomain_subset_labelsDomain (hc := hc))

private def rvObject
    (h : ∀ t, {u ∈ T.labels | T.f u = t}.Finite) :
    GammaGroundRVObject hc S.toGammaGroundContext.base k where
  arity := k + T.l
  domain := T.nondegenerateDomain
  volume := T.contractionVolume
  finite := by
    intro t
    apply ((h t.val).preimage
      (fun _ _ _ _ he => Subtype.ext he : Set.InjOn (Subtype.val (p := (T.nondegenerateDomain (hc := hc)).carrier)) _)).subset
    intro u hu
    exact ⟨u.property.1, congrArg Subtype.val hu⟩
  nonzero u i hi := u.property.2 i (Subtype.ext (hi.trans RVOperations.zero_val.symm))

private theorem mem_rvObject_lift
    (h : ∀ t, {u ∈ T.labels | T.f u = t}.Finite)
    (q : DiamondIntegral.Section2.Mixed M k (k + T.l)) :
    q ∈ (gammaGroundObjectLift (T.rvObject (hc := hc) h)).carrier ↔
      q ∈ T.flat ∧ q.2 ∈ T.nondegenerate := by
  change (∃ u : T.nondegenerateDomain (hc := hc), u.val = q.2 ∧
    T.f u.val = DiamondIntegral.Section2.tupleRV M q.1) ↔ _
  constructor
  · rintro ⟨u, hu, hv⟩
    have hnz := u.property
    change u.val ∈ T.nondegenerate at hnz
    rw [hu] at hnz
    refine ⟨?_, hnz⟩
    rw [T.flat_eq]
    refine ⟨hnz.1, fun i => ?_⟩
    exact ((congrFun hv i).symm).trans (congrArg (fun u => T.f u i) hu)
  · rintro ⟨hq, hnz⟩
    rw [T.flat_eq] at hq
    exact ⟨⟨q.2, hnz⟩, rfl, (funext hq.2).symm⟩


section Presentation

variable {A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k}
variable {P : Presentation hc S A.domain A.form}
variable (T : Resolution (graphTau A P))

/-- **Notation 2.9.** The bijection from `A` to `A^♭` appends the presentation coordinate,
regularizes, and applies the resolution including its last regularization. -/
def resolved : GammaGroundBijection A.domain (T.flatDomain (hc := hc)) :=
  (groundSpecialBijection (hc := hc) (S := S) T.toMap T.toMap_bijective).comp
    ((groundSpecialBijection (hc := hc) (S := S)
      (Primitive.canonical (graphTau A P)).toMap (Primitive.canonical (graphTau A P)).bijective).comp
      (graphTauBijection A P))

theorem resolved_value (x : A.domain) :
    (T.resolved.map x).val =
      (T.toMap ((Primitive.canonical (graphTau A P)).toMap ((graphTauBijection A P).map x))).val :=
  rfl

/-- **Notation 2.9.** Each fibre of the target map `f : U → RV_∞^k` is finite, including
fibres over tuples with a zero coordinate. -/
theorem fibres_finite (t : Fin k → SpecialTransformations.Section5.RV (M := M)) :
    {u ∈ T.labels | T.f u = t}.Finite :=
  T.finiteLabels_of_finiteFlat (finite_rv_fibres_of_bijective hc S
    (realMap S T.resolved.map) T.resolved.bijective A.finite) t

/-- The label of the resolved image of a point of `A`. -/
def resolvedLabel : GammaGroundMap A.domain (T.labelsDomain (hc := hc)) :=
  (nativeMixedRVProjection (T.flatDomain (hc := hc))).toImage.comp T.resolved.map

theorem resolvedLabel_surjective : Function.Surjective T.resolvedLabel := by
  rintro ⟨_, a, rfl⟩
  obtain ⟨x, rfl⟩ := T.resolved.bijective.surjective a
  exact ⟨x, rfl⟩

/-- **Notation 2.9.** The tracked coordinate of a resolved label equals the value of `τ`
at its preimage. -/
theorem resolved_tau (x : A.domain) :
    (T.resolvedLabel x).val (T.tauIndex (Fin.last A.arity)) = (P.map x).val 0 := by
  change (T.resolved.map x).val.2 (T.tauIndex (Fin.last A.arity)) = _
  rw [T.resolved_value, T.toMap_rv]
  change (SpecialTransformations.Section5.canonical ((graphTauBijection A P).map x).val).2
    (Fin.natAdd k (Fin.last A.arity)) = _
  rw [canonical_old, graphTauBijection_value]
  exact Fin.append_right x.val.2 (P.map x).val (0 : Fin 1)

/-- **Notation 2.9.** The coordinate carrying `τ` is different from infinity at each label. -/
theorem tauIndex_ne_infinity (u : T.labelsDomain (hc := hc)) :
    u.val (T.tauIndex (Fin.last A.arity)) ≠ DiamondIntegral.Section2.rvZero M := by
  obtain ⟨x, rfl⟩ := T.resolvedLabel_surjective u
  rw [T.resolved_tau]
  exact P.ne_infinity x

private theorem form_eq_of_resolvedLabel_eq (x y : A.domain)
    (h : T.resolvedLabel x = T.resolvedLabel y) : A.form x = A.form y := by
  have htau := congrArg (fun u : T.labelsDomain (hc := hc) =>
    u.val (T.tauIndex (Fin.last A.arity))) h
  rw [T.resolved_tau, T.resolved_tau] at htau
  have hpow := (P.spec x).trans ((congrArg DiamondIntegral.Section2.rvFiniteValue
    (Subtype.ext htau)).trans (P.spec y).symm)
  have he := (pow_left_strictMono P.exponent_pos.ne').injective hpow
  exact Subtype.ext ((Equiv.cast (gammaCarrier hc)).injective he)

/-- **Notation 2.9.** The form `ω̄` on `U` is the descent of the form `ω` on `A`
along the resolved label map. -/
def omegaBar : GammaGroundVolumeForm hc S.toGammaGroundContext.base (T.labelsDomain (hc := hc)) :=
  gammaGroundSurjectiveDescent T.resolvedLabel T.resolvedLabel_surjective A.form
    T.form_eq_of_resolvedLabel_eq

/-- **Notation 2.9.** If the resolution sends `x` to the polydisc with label `u`,
then `ω̄(u) = ω(x)`. -/
theorem omegaBar_apply (x : A.domain) :
    gammaGroundFormValue T.omegaBar (T.resolvedLabel x) = gammaGroundFormValue A.form x := by
  unfold gammaGroundFormValue omegaBar
  rw [gammaGroundSurjectiveDescent_apply]

/-- **Notation 2.9.** The descended form is the unique `n`-th root of the value of the
coordinate carrying `τ`, where `n` is the positive exponent of the presentation. -/
theorem omegaBar_pow (u : T.labelsDomain (hc := hc)) :
    gammaGroundFormValue T.omegaBar u ^ P.exponent =
      DiamondIntegral.Section2.rvFiniteValue
        ⟨u.val (T.tauIndex (Fin.last A.arity)), T.tauIndex_ne_infinity u⟩ := by
  obtain ⟨x, rfl⟩ := T.resolvedLabel_surjective u
  rw [T.omegaBar_apply]
  exact (P.spec x).trans (congrArg DiamondIntegral.Section2.rvFiniteValue (Subtype.ext (T.resolved_tau x).symm))

/-- **Notation 2.9.** The contraction `U_T` is the measured RV object with domain `U°`,
target map `f|U°`, and form `ω̄|U°`. -/
def contraction : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k :=
  ⟨T.rvObject (hc := hc) T.fibres_finite,
    T.omegaBar.restrict (T.nondegenerateDomain_subset_labelsDomain (hc := hc))⟩

/-- **Notation 2.9.** The target of a label in the contraction is `f(u)`. -/
@[simp] theorem contraction_volume_value (u : T.contraction.underlying.domain) :
    (T.contraction.underlying.volume u).val = T.f u.val :=
  rfl

/-- **Notation 2.9.** The lift of the contraction is the union of the nondegenerate
polydiscs of `A^♭`, with the original resolved labels. -/
theorem mem_contraction_lift (q : DiamondIntegral.Section2.Mixed M k (k + T.l)) :
    q ∈ (gammaGroundMeasuredObjectLift T.contraction).domain.carrier ↔
      q ∈ T.flat ∧ q.2 ∈ T.nondegenerate :=
  T.mem_rvObject_lift T.fibres_finite q

/-- **Notation 2.9.** The form of the contraction at the label of the resolved image
of `x` is the original form at `x` whenever that label is nondegenerate. -/
theorem contraction_form_resolvedLabel (x : A.domain) (hx : (T.resolvedLabel x).val ∈ T.nondegenerate) :
    gammaGroundFormValue T.contraction.form ⟨(T.resolvedLabel x).val, hx⟩ =
      gammaGroundFormValue A.form x :=
  T.omegaBar_apply x

end Presentation

section EssentialMeasure

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {hc : CanonicalStructure.IsCanonical (M := M)} {B : GammaParameters.Base (M := M)}
variable {k r s : ℕ}
variable [CharZero (DiamondIntegral.Section2.VF M)]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
variable {κ : Cardinal} (hκ : Cardinal.aleph0 ≤ κ) (hs : Saturated M κ) (hB : Cardinal.mk B.real < κ)
variable (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

local notation "ΓSet" => GammaGroundDefSet hc B
local notation "VF" => DiamondIntegral.Section2.VF M

include hκ hs hB hv in
private theorem jacobian_one_of_preservesVF
    {X : ΓSet (rawMixedSpace (M := M) k r)} {Y : ΓSet (rawMixedSpace (M := M) k s)}
    (f : GammaGroundMap X Y) (h : ∀ p, (f p).val.1 = p.val.1) (p : X)
    (hp : AlgebraicIndependent (vfParameterField B.real) p.val.1) :
    HasMixedVFJacobianAt f p 1 := by
  obtain ⟨_, _, ⟨ρ, hρ⟩, _⟩ := gammaGround_differentiable_of_independent hκ hs hB hv f p hp
  refine ⟨fun x => x, ⟨ρ, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨ha, he⟩ := hρ x hx
    have hlabel := congrArg (fun z : DiamondIntegral.Section2.Mixed M k s => z.2) he
    exact ⟨ha, Prod.ext (h ⟨(x, p.val.2), ha⟩) hlabel⟩
  · have hId : HasVFDerivativeAt (fun x : Fin k → VF => x) p.val.1 LinearMap.id := by
      simpa only [LinearMap.id_apply, add_zero] using
        hasVFDerivativeAt_affine (LinearMap.id : (Fin k → VF) →ₗ[VF] (Fin k → VF)) 0 p.val.1
    simpa only [LinearMap.toMatrix'_id, Matrix.det_one] using hId.hasJacobianAt

private def essentialMap_of_restriction
    {U V : GammaGroundMeasuredVFData hc B k}
    {Y : ΓSet (rawMixedSpace (M := M) k V.arity)}
    (f : GammaGroundBijection U.domain Y) (hV : V.domain.carrier ⊆ Y.carrier)
    (hsmall : DiamondIntegral.Section2.vfDimension (U.domain.sdiff (f.inverseImage V.domain)).carrier <
      (k : WithBot ℕ)) :
    GammaGroundEssentialVFMap U.domain V.domain :=
  let g := f.restrictTarget V.domain hV
  { source := f.inverseImage V.domain
    target := V.domain
    source_subset := f.inverseImage_subset V.domain
    target_subset := Set.Subset.refl _
    source_small := hsmall
    target_small := by
      rw [show (V.domain.sdiff V.domain).carrier = ∅ from Set.sdiff_self,
        DiamondIntegral.Section2.vfDimension_empty]
      exact WithBot.bot_lt_coe _
    map := g.map
    bijective := g.bijective }

include hκ hs hB hv in
private theorem essentialMap_of_restriction_preservesGeneric
    {U V : GammaGroundMeasuredVFData hc B k}
    {Y : ΓSet (rawMixedSpace (M := M) k V.arity)}
    (f : GammaGroundBijection U.domain Y) (hV : V.domain.carrier ⊆ Y.carrier)
    (hsmall : DiamondIntegral.Section2.vfDimension (U.domain.sdiff (f.inverseImage V.domain)).carrier <
      (k : WithBot ℕ))
    (hjac : ∀ p : U.domain, AlgebraicIndependent (vfParameterField B.real) p.val.1 →
      HasMixedVFJacobianAt f.map p 1)
    (hform : ∀ (p : U.domain) (q : V.domain), (f.map p).val = q.val →
      gammaGroundFormValue U.form p = gammaGroundFormValue V.form q) :
    (essentialMap_of_restriction f hV hsmall).PreservesGeneric Values.vfValueHom
      (gammaGroundMeasuredVFWeight U) (gammaGroundMeasuredVFWeight V) := by
  let F := essentialMap_of_restriction f hV hsmall
  let i (p : f.inverseImage V.domain) : U.domain := ⟨p.val, f.inverseImage_subset V.domain p.property⟩
  intro p hp
  obtain ⟨_, chart, hChart, hDer⟩ := gammaGround_differentiable_of_independent hκ hs hB hv F.map p hp
  have hG := hDer.hasJacobianAt
  have hJ : HasMixedVFJacobianAt F.map p _ := ⟨chart, hChart, hG⟩
  have hval (x : F.source) : (F.map x).val = (f.map (i x)).val := rfl
  have he := mixedJacobian_eq_of_restriction f.map F.map i (fun _ => rfl) hval p (hjac (i p) hp) hJ
  refine ⟨1, he.symm ▸ hJ, ?_⟩
  rw [map_one, mul_one]
  exact congrArg Subtype.val (hform (i p) (F.map p) (hval p).symm)

include hκ hs hB hv in
private theorem jacobian_one_comp {t : ℕ}
    {X : ΓSet (rawMixedSpace (M := M) k r)} {Y : ΓSet (rawMixedSpace (M := M) k s)}
    {D : ΓSet (rawMixedSpace (M := M) k t)}
    (e : GammaGroundBijection X Y) (f : GammaGroundMap Y D) (p : X)
    (hp : AlgebraicIndependent (vfParameterField B.real) p.val.1)
    (he : HasMixedVFJacobianAt e.map p 1) (hf : HasMixedVFJacobianAt f (e.map p) 1) :
    HasMixedVFJacobianAt (f ∘ e.map) p 1 := by
  obtain ⟨J, K, hJ, hK, hcomp⟩ := gammaGround_jacobian_comp_of_independent
    hκ hs hB hv e.map f
    (GammaGroundMap.finiteFibres_of_injective e.bijective.injective) p hp
  simpa only [hJ.unique he, hK.unique hf, one_mul] using hcomp

end EssentialMeasure

section Integral

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S : PaperBase M} {hc : CanonicalStructure.IsCanonical (M := M)} {k : ℕ}
variable [CharZero (DiamondIntegral.Section2.VF M)]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
variable (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable {A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k}
variable {P : Presentation hc S A.domain A.form}
variable (T : Resolution (graphTau A P))

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem contraction_lift_subset_flat :
    (gammaGroundMeasuredObjectLift T.contraction).domain.carrier ⊆ (T.flatDomain (hc := hc)).carrier :=
  fun q hq => ((T.mem_contraction_lift q).mp hq).1

omit [CharZero (DiamondIntegral.Section2.VF M)] in
include hv in
private theorem nondegenerate_complement_small :
    DiamondIntegral.Section2.vfDimension
        (A.domain.sdiff (T.resolved.inverseImage
          (gammaGroundMeasuredObjectLift T.contraction).domain)).carrier <
      (k : WithBot ℕ) := by
  let C := S.toGammaGroundContext
  let c := (groundSpecialBijection (hc := hc) (S := S)
    (SpecialTransformations.Section5.Primitive.canonical (graphTau A P)).toMap
    (SpecialTransformations.Section5.Primitive.canonical (graphTau A P)).bijective).comp
    (graphTauBijection A P)
  let f := groundSpecialBijection (hc := hc) (S := S) T.toMap T.toMap_bijective
  let e := T.resolved
  let V := gammaGroundMeasuredObjectLift T.contraction
  have he (p : A.domain) : (e.map p).val = (f.map (c.map p)).val := T.resolved_value p
  have hretain (p : A.domain) (hp : (c.map p).val ∉ (T.degeneratePreimage hc).carrier) :
      (e.map p).val ∈ V.domain.carrier := by
    apply (T.mem_contraction_lift _).mpr
    refine ⟨(e.map p).property, ⟨⟨(e.map p).val, (e.map p).property, rfl⟩, ?_⟩⟩
    intro i hi
    apply hp ((T.mem_degeneratePreimage hc (c.map p)).mpr ⟨i, ?_⟩)
    change T.f (f.map (c.map p)).val.2 i = 0
    rw [← he p]
    exact hi
  have hind (p : A.domain) (hp : AlgebraicIndependent (vfParameterField C.base.real) p.val.1) :
      AlgebraicIndependent (vfParameterField C.base.real) (c.map p).val.1 :=
    gammaGround_independent_map c.map (GammaGroundMap.finiteFibres_of_injective c.bijective.injective)
      C.uncountable.le C.small_real p hp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show (A.domain.sdiff (e.inverseImage V.domain)).carrier = ∅ by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro q ⟨hq, hn⟩
      refine hn ⟨⟨q, hq⟩, rfl, hretain ⟨q, hq⟩ ?_⟩
      simp [T.degeneratePreimage_eq_empty_zero hc], DiamondIntegral.Section2.vfDimension_empty]
    exact WithBot.bot_lt_coe _
  · apply gammaGround_small_complement_of_generic _ _ C.uncountable.le C.saturated C.small_real hv hk
    intro p
    have hdim := T.degeneratePreimage_vfDim_lt hc S.saturated S.small hk
    have hd := DiamondIntegral.Section3.EssentialVFMap.independent_not_mem hc
      (T.degeneratePreimage hc) hdim (c.map p.val).val (hind p.val p.property)
    exact ⟨p.val, rfl, hretain p.val hd⟩

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- In **Fact 2.10**, the essential bijection `A → 𝕃𝐔_T` obtained by restricting `T.resolved` to
the preimage of the nondegenerate RV-polydiscs. -/
def measuredEssentialMap :
    GammaGroundEssentialVFMap A.domain (gammaGroundMeasuredObjectLift T.contraction).domain :=
  essentialMap_of_restriction T.resolved (T.contraction_lift_subset_flat (hc := hc))
    (T.nondegenerate_complement_small hv)

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- The essential bijection induced by a resolution agrees with `T.resolved` on its source
(the preimage of the nondegenerate RV-polydiscs). -/
theorem measuredEssentialMap_apply (p : (T.measuredEssentialMap hv).source) :
    ((T.measuredEssentialMap hv).map p).val =
      (T.resolved.map ⟨p.val, (T.measuredEssentialMap hv).source_subset p.property⟩).val :=
  rfl

include hv in
private theorem resolved_jacobian_one (p : A.domain)
    (hp : AlgebraicIndependent (vfParameterField S.toGammaGroundContext.base.real) p.val.1) :
    HasMixedVFJacobianAt T.resolved.map p 1 := by
  let C := S.toGammaGroundContext
  let c := (groundSpecialBijection (hc := hc) (S := S)
    (SpecialTransformations.Section5.Primitive.canonical (graphTau A P)).toMap
    (SpecialTransformations.Section5.Primitive.canonical (graphTau A P)).bijective).comp
    (graphTauBijection A P)
  let f := groundSpecialBijection (hc := hc) (S := S) T.toMap T.toMap_bijective
  have hind : AlgebraicIndependent (vfParameterField C.base.real) (c.map p).val.1 :=
    gammaGround_independent_map c.map (GammaGroundMap.finiteFibres_of_injective c.bijective.injective)
      C.uncountable.le C.small_real p hp
  have hcVF (q : A.domain) : (c.map q).val.1 = q.val.1 := by
    change ((graphTauBijection A P).map q).val.1 = q.val.1
    rw [graphTauBijection_value]
  have hJc := jacobian_one_of_preservesVF C.uncountable.le C.saturated C.small_real hv c.map hcVF p hp
  obtain ⟨L, ⟨chart, hChart, hL⟩, hDet⟩ := T.det_one_of_independent hc
    C.uncountable.le S.saturated S.small hv (c.map p) hind
  have hJf : HasMixedVFJacobianAt f.map (c.map p) 1 :=
    ⟨chart, hChart, hDet ▸ hL.hasJacobianAt⟩
  exact jacobian_one_comp C.uncountable.le C.saturated C.small_real hv c f.map p hp hJc hJf

include hv in
private theorem measuredEssentialMap_preservesGeneric :
    (T.measuredEssentialMap hv).PreservesGeneric Values.vfValueHom
      (gammaGroundMeasuredVFWeight A)
      (gammaGroundMeasuredVFWeight (gammaGroundMeasuredObjectLift T.contraction)) := by
  refine essentialMap_of_restriction_preservesGeneric
    (U := A) (V := gammaGroundMeasuredObjectLift T.contraction)
    S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
    S.toGammaGroundContext.small_real hv
    T.resolved (T.contraction_lift_subset_flat (hc := hc)) (T.nondegenerate_complement_small hv)
    (T.resolved_jacobian_one hv) ?_
  intro p q hpq
  have hlabel : q.val.2 ∈ (T.labelsDomain (hc := hc)).carrier := by
    rw [T.labelsDomain_carrier]
    exact ((T.mem_contraction_lift q.val).mp q.property).2.1
  change gammaGroundFormValue A.form p = gammaGroundFormValue T.omegaBar ⟨q.val.2, hlabel⟩
  exact (T.omegaBar_apply p).symm.trans
    (congrArg (gammaGroundFormValue T.omegaBar) (Subtype.ext (congrArg Prod.snd hpq)))

/-- **Fact 2.10**: the measured VF isomorphism `𝐀 → 𝕃𝐔_T` in `μVF[k]` induced by the
resolution `T` (restricting `T.resolved` to the preimage of the nondegenerate RV-polydiscs). -/
def measuredIso :
    GammaGroundMeasuredVFHom S.toGammaGroundContext.uncountable.le
      S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv
      A (gammaGroundMeasuredObjectLift T.contraction) :=
  gammaMeasuredHomOfGenericEssential S.toGammaGroundContext.uncountable.le
    S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv
    (T.measuredEssentialMap hv) (T.measuredEssentialMap_preservesGeneric hv)

/-- In **Fact 2.10** (degree `0`), the underlying bijection of `T.measuredIso hv` agrees with
`T.resolved` at every point of `A`. -/
theorem measuredIso_zero_apply
    {A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base 0}
    {P : Presentation hc S A.domain A.form}
    (T : Resolution (graphTau A P)) (p : A.domain) :
    ((T.measuredIso hv).bijection.map p).val = (T.resolved.map p).val :=
  rfl

/-- In **Fact 2.10** (positive degree), the germ of `T.measuredIso hv` agrees with `T.resolved`
at every generic point of `A`. -/
theorem measuredIso_succ_apply {n : ℕ}
    {A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base (n + 1)}
    {P : Presentation hc S A.domain A.form}
    (T : Resolution (graphTau A P)) (p : GammaGroundGeneric A.domain) :
    ((T.measuredIso hv).val p).val.val = (T.resolved.map p.val).val :=
  rfl

/-- In **Fact 2.10** (positive degree), `T.measuredIso hv` is represented by a pointwise
measure-preserving essential bijection `r : A → 𝕃𝐔_T` whose source lies in the preimage of the
nondegenerate RV-polydiscs and whose underlying map agrees with `T.resolved` on all of its
source. -/
theorem measuredIso_representative {n : ℕ}
    {A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base (n + 1)}
    {P : Presentation hc S A.domain A.form}
    (T : Resolution (graphTau A P)) :
    ∃ r : GammaGroundMeasuredVFRepresentative A (gammaGroundMeasuredObjectLift T.contraction),
      gammaGroundMeasuredOfRepresentative S.toGammaGroundContext.uncountable.le
          S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv
          (Nat.zero_lt_succ n) r = T.measuredIso hv ∧
        r.val.source.carrier ⊆
          (T.resolved.inverseImage (gammaGroundMeasuredObjectLift T.contraction).domain).carrier ∧
        ∀ p : r.val.source,
          (r.val.map p).val = (T.resolved.map ⟨p.val, r.val.source_subset p.property⟩).val := by
  let C := S.toGammaGroundContext
  let hn : 0 < n + 1 := Nat.zero_lt_succ n
  let V := gammaGroundMeasuredObjectLift T.contraction
  let F := T.measuredEssentialMap hv
  have hF := T.measuredEssentialMap_preservesGeneric hv
  let D := gammaGroundRegularMeasureLocus hn F.map (F.sourceForm A.form) (F.targetForm V.form)
  let E := gammaGroundFibreInterior hn D
  have hE : E.carrier ⊆ F.source.carrier :=
    (gammaGroundFibreInterior_subset hn D).trans
      (gammaGroundRegularMeasureLocus_subset hn F.map (F.sourceForm A.form) (F.targetForm V.form))
  have hsmall : DiamondIntegral.Section2.vfDimension (A.domain.sdiff E).carrier <
      ((n + 1 : ℕ) : WithBot ℕ) :=
    gammaGroundFibreInterior_preserves_cofull A.domain D
      C.uncountable.le C.saturated C.small_real hv hn
      (F.regularMeasureLocus_cofull C.uncountable.le C.saturated C.small_real hv hn A.form V.form hF)
  let g := F.restrictSource C.uncountable.le C.saturated C.small_real hv hn E hE hsmall
  have hg : g.Preserves Values.vfValueHom
      (gammaGroundMeasuredVFWeight A) (gammaGroundMeasuredVFWeight V) := by
    intro p
    have hpD := gammaGroundFibreInterior_subset hn D p.property
    obtain ⟨q, hq, L, hL, hw⟩ :=
      (mem_gammaGroundRegularMeasureLocus hn F.map (F.sourceForm A.form) (F.targetForm V.form) p.val).mp hpD
    let p0 : F.source := ⟨p.val, hE p.property⟩
    have hpq : p0 = q := Subtype.ext hq.symm
    have hJ : HasMixedVFJacobianAt F.map p0 (LinearMap.toMatrix' L).det := by
      rw [hpq]
      obtain ⟨chart, hChart, hder⟩ := hL
      exact ⟨chart, hChart, hder.hasJacobianAt⟩
    refine ⟨(LinearMap.toMatrix' L).det,
      F.restrictSource_jacobian C.uncountable.le C.saturated C.small_real hv hn E hE hsmall
        (gammaGroundFibreInterior_open_fibres hn D) p _ hJ, ?_⟩
    rw [← hpq] at hw
    exact hw
  refine ⟨⟨g, hg⟩, Subtype.ext (F.genericEquiv_restrictSource C.uncountable.le C.saturated
    C.small_real hv hn E hE hsmall), hE, fun p => rfl⟩

/-- In **Fact 2.10**, the resolution induces a measured VF isomorphism from the original
object to the lift of its contraction. In positive degree the representative drops the
preimage of the degenerate RV-polydiscs. -/
theorem measuredHom :
    Nonempty (GammaGroundMeasuredVFHom S.toGammaGroundContext.uncountable.le
      S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv
      A (gammaGroundMeasuredObjectLift T.contraction)) :=
  ⟨T.measuredIso hv⟩

/-- In **Fact 2.10**, the positive measured integral of the original object is the
semiring class of its contraction modulo the measured special congruence. -/
theorem integral_eq_contraction :
    gammaGroundMeasuredPositiveIntegral
        (completedGammaGroundMeasuredLiftInput S.toGammaGroundContext hc hv)
        (gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv A) =
      (gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).mk'
        (gammaGroundMeasuredRVSemiringClass T.contraction) := by
  let C := S.toGammaGroundContext
  let H := completedGammaGroundMeasuredLiftInput C hc hv
  exact (gammaGroundMeasuredPositiveIntegral_characterization H A T.contraction).mpr
    (gammaGroundMeasuredVFSemiringClass_iso C hc hv (T.measuredIso hv))

end Integral

end Resolution

/-- The existence assertion of **Fact 2.10** gives each measured VF object a presentation and a resolution of
its presentation graph. -/
theorem exists_measured_resolution {k : ℕ}
    (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k) :
    ∃ P : Presentation hc S A.domain A.form, Nonempty (Resolution (graphTau A P)) := by
  obtain ⟨P⟩ := nonempty_presentation hc S A.domain A.form
  exact ⟨P, exists_resolution S (graphTau A P)⟩

end SpecializingHK.PaperI.Section2
