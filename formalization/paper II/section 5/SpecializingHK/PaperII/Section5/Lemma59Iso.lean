import SpecializingHK.PaperII.Section5.Statements
import SpecializingHK.PaperI.Section2.ResolutionIntegral
import «section 3».GammaGroundEssentialVFMeasure
import «section 3».GammaGroundPointwiseVFMeasure

/-!
# Paper II, Lemma 5.9: Isomorphism of Fibres with Matching Resolved Labels

Given two objects `U, U'` of `μVF[k]_𝕋` with the same `RV` arity `m`, presentations `P, P'` of the
same exponent, and resolutions `Res, Res'` of `graphTau U P` and `graphTau U' P'` with the same
pre-regularization `RV` arity `r_end`, the same tracked `τ`-coordinate index, and the same label set
`Res.labels = Res'.labels`, their flat images coincide (`Res.flat = Res'.flat`) and
`(Res'.resolved)⁻¹ ∘ Res.resolved` restricts to a pointwise measure-preserving essential bijection
`F : U.domain → U'.domain`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section5 (canonicalImage)
open SpecialTransformations.Section9
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF)

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI.Section2
open SpecializingHK.PaperI.Section5

namespace Lemma59Iso

section Helpers

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {hc : CanonicalStructure.IsCanonical (M := M)}
variable {B : GammaParameters.Base (M := M)}
variable {k r s t : ℕ}
variable [CharZero (VF M)]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

private def essentialOfBijection
    {X : GammaGroundDefSet hc B (rawMixedSpace (M := M) k r)}
    {Y : GammaGroundDefSet hc B (rawMixedSpace (M := M) k s)}
    (g : GammaGroundBijection X Y) : GammaGroundEssentialVFMap X Y where
  source := X
  target := Y
  source_subset := Set.Subset.refl _
  target_subset := Set.Subset.refl _
  source_small := by
    rw [show (X.sdiff X).carrier = ∅ from Set.sdiff_self,
      DiamondIntegral.Section2.vfDimension_empty]
    exact WithBot.bot_lt_coe _
  target_small := by
    rw [show (Y.sdiff Y).carrier = ∅ from Set.sdiff_self,
      DiamondIntegral.Section2.vfDimension_empty]
    exact WithBot.bot_lt_coe _
  map := g.map
  bijective := g.bijective

private theorem jacobian_one_of_preservesVF
    {κ : Cardinal} (hκ : Cardinal.aleph0 ≤ κ) (hs : Saturated M κ) (hB : Cardinal.mk B.real < κ)
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    {X : GammaGroundDefSet hc B (rawMixedSpace (M := M) k r)}
    {Y : GammaGroundDefSet hc B (rawMixedSpace (M := M) k s)}
    (f : GammaGroundMap X Y) (h : ∀ p, (f p).val.1 = p.val.1) (p : X)
    (hp : AlgebraicIndependent (vfParameterField B.real) p.val.1) :
    HasMixedVFJacobianAt f p 1 := by
  obtain ⟨_, _, ⟨ρ, hρ⟩, _⟩ := gammaGround_differentiable_of_independent hκ hs hB hv f p hp
  refine ⟨fun x => x, ⟨ρ, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨ha, he⟩ := hρ x hx
    have hlabel := congrArg (fun z : DiamondIntegral.Section2.Mixed M k s => z.2) he
    exact ⟨ha, Prod.ext (h ⟨(x, p.val.2), ha⟩) hlabel⟩
  · have hId : HasVFDerivativeAt (fun x : Fin k → VF M => x) p.val.1 LinearMap.id := by
      simpa only [LinearMap.id_apply, add_zero] using
        hasVFDerivativeAt_affine (LinearMap.id : (Fin k → VF M) →ₗ[VF M] (Fin k → VF M)) 0 p.val.1
    simpa only [LinearMap.toMatrix'_id, Matrix.det_one] using hId.hasJacobianAt

private theorem jacobian_one_comp
    {κ : Cardinal} (hκ : Cardinal.aleph0 ≤ κ) (hs : Saturated M κ) (hB : Cardinal.mk B.real < κ)
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    {X : GammaGroundDefSet hc B (rawMixedSpace (M := M) k r)}
    {Y : GammaGroundDefSet hc B (rawMixedSpace (M := M) k s)}
    {D : GammaGroundDefSet hc B (rawMixedSpace (M := M) k t)}
    (e : GammaGroundBijection X Y) (f : GammaGroundMap Y D) (p : X)
    (hp : AlgebraicIndependent (vfParameterField B.real) p.val.1)
    (he : HasMixedVFJacobianAt e.map p 1) (hf : HasMixedVFJacobianAt f (e.map p) 1) :
    HasMixedVFJacobianAt (f.comp e.map) p 1 := by
  obtain ⟨J, K, hJ, hK, hcomp⟩ := gammaGround_jacobian_comp_of_independent
    hκ hs hB hv e.map f
    (GammaGroundMap.finiteFibres_of_injective e.bijective.injective) p hp
  change HasMixedVFJacobianAt (f.toFun ∘ e.map.toFun) p 1
  simpa only [hJ.unique he, hK.unique hf, one_mul] using hcomp

private theorem jacobian_one_symm
    {κ : Cardinal} (hκ : Cardinal.aleph0 ≤ κ) (hs : Saturated M κ) (hB : Cardinal.mk B.real < κ)
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    {X : GammaGroundDefSet hc B (rawMixedSpace (M := M) k r)}
    {Y : GammaGroundDefSet hc B (rawMixedSpace (M := M) k s)}
    (e : GammaGroundBijection X Y)
    (he : ∀ q : X, AlgebraicIndependent (vfParameterField B.real) q.val.1 →
      HasMixedVFJacobianAt e.map q 1)
    (p : Y) (hp : AlgebraicIndependent (vfParameterField B.real) p.val.1) :
    HasMixedVFJacobianAt e.symm.map p 1 := by
  let q : X := e.symm.map p
  have hq : AlgebraicIndependent (vfParameterField B.real) q.val.1 :=
    gammaGround_independent_map e.symm.map
      (GammaGroundMap.finiteFibres_of_injective e.symm.bijective.injective) hκ hB p hp
  obtain ⟨J, K, hJ, hK, hprod⟩ := gammaGround_jacobian_inverse_of_independent hκ hs hB hv e q hq
  have heq : e.map q = p := e.map.apply_inverse e.bijective p
  rw [heq] at hK
  have hJ1 : J = 1 := hJ.unique (he q hq)
  rw [hJ1, mul_one] at hprod
  exact hprod ▸ hK

private theorem resolved_jacobian_one
    {T : PaperBase M}
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    {U : GammaGroundMeasuredVFData hc T.toGammaGroundContext.base k}
    {P : Presentation hc T U.domain U.form}
    (Res : Resolution (graphTau U P)) (p : U.domain)
    (hp : AlgebraicIndependent (vfParameterField T.toGammaGroundContext.base.real) p.val.1) :
    HasMixedVFJacobianAt Res.resolved.map p 1 := by
  let C := T.toGammaGroundContext
  let c := (groundSpecialBijection (hc := hc) (S := T)
    (SpecialTransformations.Section5.Primitive.canonical (graphTau U P)).toMap
    (SpecialTransformations.Section5.Primitive.canonical (graphTau U P)).bijective).comp
    (graphTauBijection U P)
  let f := groundSpecialBijection (hc := hc) (S := T) Res.toMap Res.toMap_bijective
  have hind : AlgebraicIndependent (vfParameterField C.base.real) (c.map p).val.1 :=
    gammaGround_independent_map c.map (GammaGroundMap.finiteFibres_of_injective c.bijective.injective)
      C.uncountable.le C.small_real p hp
  have hcVF (q : U.domain) : (c.map q).val.1 = q.val.1 := by
    change ((graphTauBijection U P).map q).val.1 = q.val.1
    rw [graphTauBijection_value]
  have hJc := jacobian_one_of_preservesVF C.uncountable.le C.saturated C.small_real hv c.map hcVF p hp
  obtain ⟨L, ⟨chart, hChart, hL⟩, hDet⟩ := Res.det_one_of_independent hc
    C.uncountable.le T.saturated T.small hv (c.map p) hind
  have hJf : HasMixedVFJacobianAt f.map (c.map p) 1 :=
    ⟨chart, hChart, hDet ▸ hL.hasJacobianAt⟩
  exact jacobian_one_comp C.uncountable.le C.saturated C.small_real hv c f.map p hp hJc hJf

end Helpers

/-- When two resolutions of `graphTau U P` and `graphTau U' P'` over `T` have the same target RV
arity `r_end`, the same tracked `τ`-coordinate, and the same label set, `(Res'.resolved)⁻¹ ∘
Res.resolved` restricts to a pointwise measure-preserving essential bijection `U.domain →
U'.domain` whose graph on its source is characterized by equality of `resolved` images. -/
theorem exists_iso_of_same_labels
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (T : PaperBase M) {k m r_end : ℕ}
    (A A' : GammaGroundDefSet hc T.toGammaGroundContext.base (rawMixedSpace (M := M) k m))
    (hfin : ∀ y : Fin k → VF M, {t | (y, t) ∈ A.carrier}.Finite)
    (hfin' : ∀ y : Fin k → VF M, {t | (y, t) ∈ A'.carrier}.Finite)
    (ω : GammaGroundVolumeForm hc T.toGammaGroundContext.base A)
    (ω' : GammaGroundVolumeForm hc T.toGammaGroundContext.base A')
    (P : Presentation hc T A ω)
    (P' : Presentation hc T A' ω')
    (hexp : P.exponent = P'.exponent)
    (B : SpecialTransformations.Section5.DefSet (T.base : Set M) k r_end)
    (chain : SpecialBij (canonicalImage (graphTau (⟨m, A, hfin, ω⟩ : Obj hc T k) P)) B)
    (pullback : IsRVPullback
      (SpecialTransformations.Section5.carrier (canonicalImage B)))
    (B' : SpecialTransformations.Section5.DefSet (T.base : Set M) k r_end)
    (chain' : SpecialBij (canonicalImage (graphTau (⟨m, A', hfin', ω'⟩ : Obj hc T k) P')) B')
    (pullback' : IsRVPullback
      (SpecialTransformations.Section5.carrier (canonicalImage B')))
    (htau : (Resolution.mk r_end B chain pullback).tauIndex (Fin.last m) =
      (Resolution.mk r_end B' chain' pullback').tauIndex (Fin.last m))
    (hlabels : (Resolution.mk r_end B chain pullback).labels =
      (Resolution.mk r_end B' chain' pullback').labels) :
    let U : Obj hc T k := ⟨m, A, hfin, ω⟩
    let U' : Obj hc T k := ⟨m, A', hfin', ω'⟩
    let Res : Resolution (graphTau U P) := ⟨r_end, B, chain, pullback⟩
    let Res' : Resolution (graphTau U' P') := ⟨r_end, B', chain', pullback'⟩
    ∃ F : GammaGroundEssentialVFMap U.domain U'.domain,
      F.Preserves Values.vfValueHom (gammaGroundMeasuredVFWeight U)
        (gammaGroundMeasuredVFWeight U') ∧
      ∀ (x : F.source) (y : (rawMixedSpace (M := M) k m).Carrier),
        (∃ hy : y ∈ U'.domain.carrier,
          (Res.resolved.map ⟨x.val, F.source_subset x.property⟩).val =
            (Res'.resolved.map ⟨y, hy⟩).val) ↔
          y = (F.map x).val := by
  let : CharZero (VF M) := DiamondIntegral.Section6.vf_charZero_of_model00 T.model00
  let C := T.toGammaGroundContext
  let U : Obj hc T k := ⟨m, A, hfin, ω⟩
  let U' : Obj hc T k := ⟨m, A', hfin', ω'⟩
  let Res : Resolution (graphTau U P) := ⟨r_end, B, chain, pullback⟩
  let Res' : Resolution (graphTau U' P') := ⟨r_end, B', chain', pullback'⟩
  have hflat : Res.flat = Res'.flat := by
    rw [Res.flat_eq, Res'.flat_eq, hlabels]
    rfl
  have hflat_sub : (Res.flatDomain (hc := hc)).carrier ⊆ (Res'.flatDomain (hc := hc)).carrier :=
    hflat.le
  have hflat_sub' : (Res'.flatDomain (hc := hc)).carrier ⊆ (Res.flatDomain (hc := hc)).carrier :=
    hflat.ge
  let flatBij : GammaGroundBijection (Res.flatDomain (hc := hc)) (Res'.flatDomain (hc := hc)) :=
    { map := GammaGroundMap.inclusion hflat_sub
      bijective := ⟨fun x y h =>
        Subtype.ext (congrArg (fun z : Res'.flatDomain (hc := hc) => z.val) h),
        fun y => ⟨⟨y.val, hflat_sub' y.property⟩, Subtype.ext rfl⟩⟩ }
  let leftBij : GammaGroundBijection U.domain (Res'.flatDomain (hc := hc)) :=
    flatBij.comp Res.resolved
  let G_bij : GammaGroundBijection U.domain U'.domain :=
    (Res'.resolved).symm.comp leftBij
  have hG_res (x : U.domain) :
      (Res'.resolved.map (G_bij.map x)).val = (Res.resolved.map x).val := by
    have hinv : Res'.resolved.map (G_bij.map x) = leftBij.map x :=
      Res'.resolved.map.apply_inverse Res'.resolved.bijective (leftBij.map x)
    exact congrArg Subtype.val hinv
  have hG_graph (x : U.domain) (y : (rawMixedSpace (M := M) k m).Carrier) :
      (∃ hy : y ∈ U'.domain.carrier,
        (Res.resolved.map x).val = (Res'.resolved.map ⟨y, hy⟩).val) ↔
        y = (G_bij.map x).val := by
    constructor
    · rintro ⟨hy, heq⟩
      have h1 : (Res'.resolved.map ⟨y, hy⟩).val = (Res'.resolved.map (G_bij.map x)).val :=
        heq.symm.trans (hG_res x).symm
      have h2 : (⟨y, hy⟩ : U'.domain) = G_bij.map x :=
        Res'.resolved.bijective.injective (Subtype.ext h1)
      exact congrArg Subtype.val h2
    · rintro rfl
      exact ⟨(G_bij.map x).property, (hG_res x).symm⟩
  have hG_form (x : U.domain) :
      gammaGroundFormValue U.form x = gammaGroundFormValue U'.form (G_bij.map x) := by
    have hlbl : (Res.resolvedLabel x).val = (Res'.resolvedLabel (G_bij.map x)).val :=
      congrArg Prod.snd (hG_res x).symm
    have htau_val : (P.map x).val 0 = (P'.map (G_bij.map x)).val 0 := by
      rw [← Res.resolved_tau x, ← Res'.resolved_tau (G_bij.map x)]
      change (Res.resolvedLabel x).val (Res.tauIndex (Fin.last m)) =
        (Res'.resolvedLabel (G_bij.map x)).val (Res'.tauIndex (Fin.last m))
      rw [hlbl, htau]
    have hpow : gammaGroundFormValue U.form x ^ P.exponent =
        gammaGroundFormValue U'.form (G_bij.map x) ^ P.exponent := by
      calc
        gammaGroundFormValue U.form x ^ P.exponent
            = DiamondIntegral.Section2.rvFiniteValue ⟨(P.map x).val 0, P.ne_infinity x⟩ :=
          P.spec x
        _ = DiamondIntegral.Section2.rvFiniteValue
              ⟨(P'.map (G_bij.map x)).val 0, P'.ne_infinity (G_bij.map x)⟩ :=
          congrArg DiamondIntegral.Section2.rvFiniteValue (Subtype.ext htau_val)
        _ = gammaGroundFormValue U'.form (G_bij.map x) ^ P'.exponent :=
          (P'.spec (G_bij.map x)).symm
        _ = gammaGroundFormValue U'.form (G_bij.map x) ^ P.exponent := by
          rw [hexp]
    exact (pow_left_strictMono P.exponent_pos.ne').injective hpow
  let e₀ : GammaGroundEssentialVFMap U.domain U'.domain := essentialOfBijection G_bij
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨e₀, ?_, fun x y => hG_graph x y⟩
    intro p
    refine ⟨1, hasMixedVFJacobianAt_zero_arity e₀.map p, ?_⟩
    rw [map_one, mul_one]
    exact congrArg Subtype.val (hG_form p)
  · have hG_jac (p : U.domain)
        (hp : AlgebraicIndependent (vfParameterField C.base.real) p.val.1) :
        HasMixedVFJacobianAt G_bij.map p 1 := by
      have hRes_jac := resolved_jacobian_one hv Res p hp
      have hp_res : AlgebraicIndependent (vfParameterField C.base.real)
          (Res.resolved.map p).val.1 :=
        gammaGround_independent_map Res.resolved.map
          (GammaGroundMap.finiteFibres_of_injective Res.resolved.bijective.injective)
          C.uncountable.le C.small_real p hp
      have hFlat_jac := jacobian_one_of_preservesVF C.uncountable.le C.saturated C.small_real hv
        flatBij.map (fun _ => rfl) (Res.resolved.map p) hp_res
      have hLeft_jac : HasMixedVFJacobianAt leftBij.map p 1 :=
        jacobian_one_comp C.uncountable.le C.saturated C.small_real hv
          Res.resolved flatBij.map p hp hRes_jac hFlat_jac
      have hp_left : AlgebraicIndependent (vfParameterField C.base.real) (leftBij.map p).val.1 :=
        gammaGround_independent_map leftBij.map
          (GammaGroundMap.finiteFibres_of_injective leftBij.bijective.injective)
          C.uncountable.le C.small_real p hp
      have hSymm_jac := jacobian_one_symm C.uncountable.le C.saturated C.small_real hv
        Res'.resolved (resolved_jacobian_one hv Res') (leftBij.map p) hp_left
      exact jacobian_one_comp C.uncountable.le C.saturated C.small_real hv
        leftBij (Res'.resolved).symm.map p hp hLeft_jac hSymm_jac
    have he₀ : e₀.PreservesGeneric Values.vfValueHom (gammaGroundMeasuredVFWeight U)
        (gammaGroundMeasuredVFWeight U') := by
      intro p hp
      refine ⟨1, hG_jac p hp, ?_⟩
      rw [map_one, mul_one]
      exact congrArg Subtype.val (hG_form p)
    let D := gammaGroundRegularMeasureLocus hk e₀.map (e₀.sourceForm U.form)
      (e₀.targetForm U'.form)
    let E := gammaGroundFibreInterior hk D
    have hE : E.carrier ⊆ e₀.source.carrier :=
      (gammaGroundFibreInterior_subset hk D).trans
        (gammaGroundRegularMeasureLocus_subset hk e₀.map (e₀.sourceForm U.form)
          (e₀.targetForm U'.form))
    have hsmall : DiamondIntegral.Section2.vfDimension (U.domain.sdiff E).carrier <
        (k : WithBot ℕ) :=
      gammaGroundFibreInterior_preserves_cofull U.domain D C.uncountable.le C.saturated
        C.small_real hv hk
        (GammaGroundEssentialVFMap.regularMeasureLocus_cofull C.uncountable.le C.saturated
          C.small_real hv hk e₀ U.form U'.form he₀)
    let F := e₀.restrictSource C.uncountable.le C.saturated C.small_real hv hk E hE hsmall
    refine ⟨F, ?_, fun x y => hG_graph ⟨x.val, F.source_subset x.property⟩ y⟩
    intro p
    have hpD := gammaGroundFibreInterior_subset hk D p.property
    obtain ⟨q, hq, L, hL, hw⟩ :=
      (mem_gammaGroundRegularMeasureLocus hk e₀.map (e₀.sourceForm U.form)
        (e₀.targetForm U'.form) p.val).mp hpD
    let p0 : e₀.source := ⟨p.val, hE p.property⟩
    have hpq : p0 = q := Subtype.ext hq.symm
    have hJ : HasMixedVFJacobianAt e₀.map p0 (LinearMap.toMatrix' L).det := by
      rw [hpq]
      obtain ⟨F_chart, hF_chart, hder⟩ := hL
      exact ⟨F_chart, hF_chart, hder.hasJacobianAt⟩
    refine ⟨(LinearMap.toMatrix' L).det,
      e₀.restrictSource_jacobian C.uncountable.le C.saturated C.small_real hv hk E hE hsmall
        (gammaGroundFibreInterior_open_fibres hk D) p _ hJ, ?_⟩
    rw [← hpq] at hw
    exact hw

end Lemma59Iso

end SpecializingHK.PaperII.Section5
