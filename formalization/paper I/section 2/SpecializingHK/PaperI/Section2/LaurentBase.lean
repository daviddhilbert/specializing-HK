import SpecializingHK.PaperI.Section2.Tensor
import FubiniTheorems.Comparison.PuiseuxModels.PuiseuxMonsterAmbient
import «section 2».AlgebraicEnvelope
import Section9.HenselianRingTransport
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.LaurentSeries

/-! The Laurent-series base and the tensor counterexamples of Remark 2.12. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open FirstOrder FirstOrder.Language HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4.ResiduePurity
open DiamondIntegral.Section2 (RV rvZero rvFiniteValue vfValue)
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section4.GammaEndpointInvariant (translationSubgroup)
open DiamondIntegral.Section4.Proposition318CubeRoots
  (exists_cube_root value_definable value_mem_translation)

namespace SpecializingHK.PaperI.Section2

noncomputable section

local instance : LRV.Structure Carrier := canonicalInterpret
local instance : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

/-- The embedding of ℂ((t)) in the VF sort of the Puiseux monster. -/
def laurentFieldEmbedding (A : PuiseuxAmbient) : LaurentSeries ℂ →+* VFType (M := A.N) :=
  (ambientPuiseuxFieldHom A.e).comp (laurentToPuiseux (n := 1) Nat.one_pos)

private theorem laurentFieldEmbedding_range (A : PuiseuxAmbient) :
    (laurentFieldEmbedding A).fieldRange = ambientLaurentSubfield A.e := by
  ext x
  change (∃ f, laurentFieldEmbedding A f = x) ↔ x ∈ ambientLaurentSubfield A.e
  rw [ambientLaurentSubfield, Subfield.mem_map]
  exact ⟨fun ⟨f, hf⟩ => ⟨_, ⟨f, rfl⟩, hf⟩, fun ⟨_, ⟨f, rfl⟩, hf⟩ => ⟨f, hf⟩⟩

private theorem laurent_order_in_puiseux (f : LaurentSeries ℂ) :
    (laurentToPuiseux (n := 1) Nat.one_pos f : HahnSeries ℚ ℂ).orderTop =
      WithTop.map (rationalExponentMap 1) f.orderTop := by
  exact orderTop_embDomain

private theorem laurent_order_le_iff (A : PuiseuxAmbient) (f g : LaurentSeries ℂ) :
    Values.vfValueHom (laurentFieldEmbedding A f) ≤ Values.vfValueHom (laurentFieldEmbedding A g) ↔
      f.orderTop ≤ g.orderTop := by
  let a := taggedFieldEquiv.symm (laurentToPuiseux (n := 1) Nat.one_pos f)
  let b := taggedFieldEquiv.symm (laurentToPuiseux (n := 1) Nat.one_pos g)
  change Values.vrv (CanonicalRV.encodedRv (elementaryVFFieldHom A.e a)) ≤
    Values.vrv (CanonicalRV.encodedRv (elementaryVFFieldHom A.e b)) ↔ _
  rw [← elementaryVFFieldHom_rv, ← elementaryVFFieldHom_rv, Values.vrv_le_iff, elementaryRVMap_le,
    ← Values.vrv_le_iff]
  change Values.vfValueHom a ≤ Values.vfValueHom b ↔ _
  rw [← Values.vf_pred_iff_gamma_le, taggedFieldEquiv_valuation]
  simp only [a, b, RingEquiv.apply_symm_apply]
  change (laurentToPuiseux (n := 1) Nat.one_pos f : HahnSeries ℚ ℂ).orderTop ≤
    (laurentToPuiseux (n := 1) Nat.one_pos g : HahnSeries ℚ ℂ).orderTop ↔ _
  rw [laurent_order_in_puiseux, laurent_order_in_puiseux]
  exact WithTop.map_le_iff _ (rationalExponentMap_le Nat.one_pos _ _)

private theorem laurent_order_nonnegative_iff (f : LaurentSeries ℂ) :
    0 ≤ f.orderTop ↔ ∃ F : PowerSeries ℂ, (F : LaurentSeries ℂ) = f := by
  rw [le_orderTop_iff_forall, ← LaurentSeries.val_le_one_iff_eq_coe]
  simpa using (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ℂ (D := 0) (f := f)).symm

private theorem laurent_le_one_iff (A : PuiseuxAmbient) (f : LaurentSeries ℂ) :
    Values.presentationValuation (laurentFieldEmbedding A f) ≤ 1 ↔ 0 ≤ f.orderTop := by
  rw [show (1 : Values.presentationType (M := A.N)) =
      Values.presentationValuation (laurentFieldEmbedding A (1 : LaurentSeries ℂ)) by simp,
    ← Values.presentation_compatible, Values.vf_pred_iff_gamma_le, laurent_order_le_iff, orderTop_one]

/-- The valuation ring on the embedded ℂ((t)) is ℂ[[t]], via the power series inclusion. -/
def laurentValuationRingEquiv (A : PuiseuxAmbient) : PowerSeries ℂ ≃+*
    (Values.presentationValuation.comap (ambientLaurentSubfield A.e).subtype).valuationSubring := by
  let K := ambientLaurentSubfield A.e
  let v := Values.presentationValuation.comap K.subtype
  let e := (laurentFieldEmbedding A).codRestrict K (fun f => by
    change laurentFieldEmbedding A f ∈ ambientLaurentSubfield A.e
    rw [← laurentFieldEmbedding_range]
    exact ⟨f, rfl⟩)
  let j := (e.comp (ofPowerSeries ℤ ℂ)).codRestrict v.valuationSubring (fun F => by
    change Values.presentationValuation (laurentFieldEmbedding A (F : LaurentSeries ℂ)) ≤ 1
    exact (laurent_le_one_iff A _).mpr ((laurent_order_nonnegative_iff _).mpr ⟨F, rfl⟩))
  refine RingEquiv.ofBijective j ⟨?_, ?_⟩
  · intro F G h
    exact ofPowerSeries_injective ((laurentFieldEmbedding A).injective
      (congrArg (fun x : v.valuationSubring => x.val.val) h))
  · intro f
    have hf : (f.val : VFType (M := A.N)) ∈ (laurentFieldEmbedding A).fieldRange := by
      rw [laurentFieldEmbedding_range]
      exact f.val.property
    obtain ⟨g, hg⟩ := hf
    have hval : Values.presentationValuation (laurentFieldEmbedding A g) ≤ 1 := by
      rw [hg]
      exact f.property
    obtain ⟨F, rfl⟩ := (laurent_order_nonnegative_iff g).mp ((laurent_le_one_iff A g).mp hval)
    exact ⟨F, Subtype.ext (Subtype.ext hg)⟩

private theorem powerSeries_henselian : HenselianLocalRing (PowerSeries ℂ) := by
  let : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries ℂ)) (PowerSeries ℂ) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  refine { toIsLocalRing := inferInstance, is_henselian := ?_ }
  intro f hf a ha hu
  exact HenselianRing.is_henselian f hf a ha
    (hu.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (PowerSeries ℂ))))

/-- The element t of the Laurent base in the ambient VF sort. -/
def laurentT (A : PuiseuxAmbient) : VFType (M := A.N) :=
  laurentFieldEmbedding A (single 1 1)

private theorem laurentT_ne_zero (A : PuiseuxAmbient) : laurentT A ≠ 0 :=
  (map_ne_zero (laurentFieldEmbedding A)).mpr (single_ne_zero one_ne_zero)

private theorem laurentT_value_ne_one (A : PuiseuxAmbient) :
    Values.presentationValuation (laurentT A) ≠ 1 := by
  intro h
  have ho' : Values.vfValueHom (laurentT A) ≤
      Values.vfValueHom (laurentFieldEmbedding A (1 : LaurentSeries ℂ)) := by
    rw [← Values.vf_pred_iff_gamma_le, Values.presentation_compatible, map_one, map_one, h]
  have hbad := (laurent_order_le_iff A (single 1 1) (1 : LaurentSeries ℂ)).mp ho'
  rw [orderTop_single one_ne_zero, orderTop_one, WithTop.coe_le_iff] at hbad
  norm_num at hbad

/-- The unit rv(t) of the Laurent base. -/
def laurentRVUnit (A : PuiseuxAmbient) : (CanonicalRV.RVSort A.N)ˣ :=
  Units.map RVOperations.rvHom.toMonoidHom (Units.mk0 (laurentT A) (laurentT_ne_zero A))

/-- The value of rv(t) is the value of t, the positive generator in the paper's order. -/
theorem laurentRVUnit_value (A : PuiseuxAmbient) :
    (rvUnitValueHom (laurentRVUnit A)).val = vfValue (laurentT A) := rfl

/-- Remark 2.12 normalizes val(t) to 1 in additive notation. In the paper's multiplicative
order it is strictly larger than the identity. -/
theorem laurentRVUnit_value_gt_one (A : PuiseuxAmbient) :
    1 < rvUnitValueHom (laurentRVUnit A) := by
  change (1 : Γ A.N).val < Values.vfValueHom (laurentT A)
  rw [Values.gamma_val_one,
    show (1 : Values.GammaTop (M := A.N)) =
      Values.vfValueHom (laurentFieldEmbedding A (1 : LaurentSeries ℂ)) by simp,
    lt_iff_not_ge, laurentT, laurent_order_le_iff, orderTop_single one_ne_zero, orderTop_one,
    WithTop.coe_le_iff]
  norm_num

private theorem laurentT_mem (A : PuiseuxAmbient) : laurentT A ∈ ambientLaurentSubfield A.e := by
  rw [← laurentFieldEmbedding_range]
  exact ⟨_, rfl⟩

private theorem laurentRVUnit_mem (A : PuiseuxAmbient) :
    (laurentRVUnit A).val.val ∈ vfFieldSubstructure A.hc (ambientLaurentSubfield A.e) :=
  (vfFieldCarrier_rv _ _).mpr ⟨laurentT A, laurentT_mem A, rfl⟩

private def finiteRVOfUnit {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (u : (CanonicalRV.RVSort M)ˣ) : RV M :=
  ⟨u.val, fun h => u.ne_zero (h.trans (Subtype.ext RVOperations.zero_val.symm))⟩

/-- The definably closed Laurent base ℂ((t)) of Remark 2.12, with RV part rv(ℂ((t))).
The default ambient is Fubini-theorems' chosen Puiseux monster. -/
def laurentBase (A : PuiseuxAmbient := puiseuxAmbient) : PaperBase A.N where
  model00 := A.G.model00
  κ := A.G.κ
  uncountable := A.G.uncountable
  saturated := A.G.saturated
  homogeneous := A.G.homogeneous
  base := vfFieldSubstructure A.hc (ambientLaurentSubfield A.e)
  small := by
    have h : vfFieldSubstructure A.hc (ambientLaurentSubfield A.e) = A.G.real :=
      Substructure.ext (Set.ext_iff.mp ((ambientLaurent_carrier A.e A.hc).trans A.hB.symm))
    rw [h]
    exact A.G.small_real
  isBase := by
    let B := vfFieldSubstructureBase A.hc (ambientLaurentSubfield A.e)
    refine ⟨?_, ?_, rvUnitValueHom (laurentRVUnit A),
      ⟨finiteRVOfUnit (laurentRVUnit A), laurentRVUnit_mem A, rfl⟩,
      (laurentRVUnit_value_gt_one A).ne'⟩
    · intro t ht hRV
      obtain ⟨a, ha⟩ := B.rv_lift t ht hRV
      exact ⟨a.val.val, (B.mem_iff _).mp a.property, a.val.property, ha⟩
    · let := powerSeries_henselian
      apply (DiamondIntegral.Section2.definableClosure_eq_of_henselian_canonical
        Values.presentationValuation Values.presentation_compatible A.hc A.G.model00 _ B ?_ ?_).le
      · exact ⟨⟨laurentT A, laurentT_mem A⟩,
          fun h => laurentT_ne_zero A (congrArg Subtype.val h), laurentT_value_ne_one A⟩
      · exact SpecialTransformations.Section9.henselian_of_ringEquiv (laurentValuationRingEquiv A)

/-- For the Laurent base of Remark 2.12, Γ(S) consists of the integral powers of val(t). -/
theorem laurentBase_valueGroup (A : PuiseuxAmbient) :
    valueGroup ((laurentBase A).base : Set A.N) =
      Set.range (fun m : ℤ => rvUnitValueHom (laurentRVUnit A) ^ m) := by
  ext γ
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hgroup := vfFieldGamma_values_mem (ambientLaurentSubfield A.e) A.hc r hr
    obtain ⟨x, hx⟩ := hgroup
    have hmem : x.val.val ∈ (laurentFieldEmbedding A).fieldRange := by
      rw [laurentFieldEmbedding_range]
      exact x.val.property
    obtain ⟨f, hf⟩ := hmem
    have hf0 : f ≠ 0 := by
      intro h
      rw [h, map_zero] at hf
      exact x.ne_zero (Subtype.ext hf.symm)
    let m := f.orderTop.untop (orderTop_ne_top.mpr hf0)
    have hm : f.orderTop = (m : WithTop ℤ) := (WithTop.coe_untop _ _).symm
    have horder : f.orderTop = ((single 1 1 : LaurentSeries ℂ) ^ m).orderTop := by
      rw [← RatFunc.single_zpow, orderTop_single one_ne_zero]
      exact hm
    have hval : Values.vfValueHom (laurentFieldEmbedding A f) =
        Values.vfValueHom (laurentFieldEmbedding A ((single 1 1 : LaurentSeries ℂ) ^ m)) :=
      le_antisymm ((laurent_order_le_iff A _ _).mpr horder.le)
        ((laurent_order_le_iff A _ _).mpr horder.ge)
    refine ⟨m, ?_⟩
    rw [← hx]
    apply Subtype.ext
    change Values.gammaValHom (rvUnitValueHom (laurentRVUnit A) ^ m) = Values.vfValueHom x.val.val
    rw [map_zpow, show Values.gammaValHom (rvUnitValueHom (laurentRVUnit A)) =
      Values.vfValueHom (laurentT A) from rfl, ← map_zpow₀, ← hf, hval,
      map_zpow₀ (laurentFieldEmbedding A)]
    rfl
  · rintro ⟨m, rfl⟩
    exact (laurentBase A).valueSubgroup.zpow_mem
      (show rvUnitValueHom (laurentRVUnit A) ∈ (laurentBase A).valueSubgroup from
        ⟨finiteRVOfUnit (laurentRVUnit A), laurentRVUnit_mem A, rfl⟩) m

private theorem groundDefinable_over_base {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)} (S : PaperBase M)
    {Q : Space LRV M} {D : Set Q.Carrier}
    (hD : GammaGroundDefinable hc S.toGammaGroundContext.base Q D) :
    Q.Definable (S.base : Set M) D := by
  classical
  obtain ⟨k, γ, hγ, hD⟩ := hD
  change ∀ i, γ i ∈ valueGroup (S.base : Set M) at hγ
  choose r hr hval using hγ
  let c : ((volumeGammaSpace hc).power (Fin k)).domain :=
    ⟨fun ij => (r ij.1).val.val, fun i =>
      ⟨(r i).val.property, fun h => (r i).property (Subtype.ext h)⟩⟩
  apply (hD.over_real_code c (funext hval)).mono
  rintro _ (h | ⟨i, rfl⟩)
  · exact h
  · exact hr i.1

private theorem rvUnitSingleton_preimage {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (c : Fin 1 → (CanonicalRV.RVSort M)ˣ) :
    (rawRVUnitSpace (M := M) 1).preimage {c} =
      {z : Fin 1 → M | z 0 ∈ ({(c 0).val.val} : Set M)} := by
  ext z
  constructor
  · rintro ⟨hz, hd⟩
    exact congrFun ((rvUnitValues_decode ⟨z, hz⟩).symm.trans
      (congrArg rvUnitValues (Set.mem_singleton_iff.mp hd))) (0 : Fin 1)
  · intro hz
    have he : z = rvUnitValues c := funext fun i => by
      have hi : @Eq (Fin 1) i 0 := Subsingleton.elim (α := Fin 1) i 0
      calc
        z i = z (0 : Fin 1) := congrArg z hi
        _ = rvUnitValues c 0 := hz
        _ = rvUnitValues c i := congrArg (rvUnitValues c) hi.symm
    rw [he]
    exact ⟨Set.mem_range_self c, decode_rvUnitValues c⟩

private theorem groundDefinable_rvUnit_mem {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)} (S : PaperBase M)
    (c : Fin 1 → (CanonicalRV.RVSort M)ˣ)
    (hcdef : GammaGroundDefinable hc S.toGammaGroundContext.base (rawRVUnitSpace 1) {c}) :
    (c 0).val.val ∈ S.base := by
  have hd := groundDefinable_over_base S hcdef
  change (S.base : Set M).Definable LRV ((rawRVUnitSpace 1).preimage {c}) at hd
  rw [rvUnitSingleton_preimage] at hd
  apply S.isBase.dclClosed
  refine ⟨.rv, (definableAt_iff_normalized_raw (S.base : Set M) .rv {(c 0).val.val}).mpr
    ⟨?_, Set.singleton_subset_iff.mpr (c 0).val.property⟩⟩
  rw [SpecialTransformations.Section4.canonical_normalize_eq hc]
  exact hd

/-- The translation constants over a paper base lie in its actual value group Γ(S). -/
theorem translationSubgroup_le_valueSubgroup {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) :
    translationSubgroup hc S.toGammaGroundContext.base ≤ S.valueSubgroup := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨c, hcdef, rfl⟩
  exact ⟨finiteRVOfUnit (c 0), groundDefinable_rvUnit_mem S c hcdef, rfl⟩

/-- The one-coordinate tuple rv(t) is ground-definable by its Laurent base name. -/
theorem laurentRVUnit_groundDefinable (A : PuiseuxAmbient) :
    GammaGroundDefinable A.hc (laurentBase A).toGammaGroundContext.base (rawRVUnitSpace 1)
      {fun _ => laurentRVUnit A} := by
  apply GammaGroundDefinable.of_real
  let c : Fin 1 → (CanonicalRV.RVSort A.N)ˣ := fun _ => laurentRVUnit A
  change ((laurentBase A).base : Set A.N).Definable LRV ((rawRVUnitSpace 1).preimage {c})
  rw [rvUnitSingleton_preimage]
  exact Set.Definable.singleton_of_mem (L := LRV)
    (show (c 0).val.val ∈ (laurentBase A).base from laurentRVUnit_mem A)

/-- The value of rv(t) has no cube root among the translation constants over ℂ((t)). -/
theorem laurentRVUnit_value_noncube (A : PuiseuxAmbient) :
    ∀ γ ∈ translationSubgroup A.hc (laurentBase A).toGammaGroundContext.base,
      γ ^ 3 ≠ rvUnitValueHom (laurentRVUnit A) := by
  intro γ hγ
  have hmem := translationSubgroup_le_valueSubgroup A.hc (laurentBase A) hγ
  change γ ∈ valueGroup ((laurentBase A).base : Set A.N) at hmem
  rw [laurentBase_valueGroup] at hmem
  obtain ⟨m, rfl⟩ := hmem
  let δ := rvUnitValueHom (laurentRVUnit A)
  intro h
  change (δ ^ m) ^ 3 = δ at h
  have he : δ ^ (m * 3 - 1) = 1 := by
    rw [zpow_sub, zpow_mul, zpow_one, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, h]
    exact mul_inv_cancel δ
  have hm := (IsMulTorsionFree.zpow_eq_one_iff_right (laurentRVUnit_value_gt_one A).ne').mp he
  omega

/-- Before Lemma 2.2, the cube root of the value of `rv(t)` is definable over the Laurent base.
It lies outside `Γ(S)`, so it has no representative among the RV units definable over `S`. -/
theorem laurent_rational_points_obstruction (A : PuiseuxAmbient := puiseuxAmbient) :
    ∃ δ : Γ A.N, δ ^ 3 = rvUnitValueHom (laurentRVUnit A) ∧
      GammaDefinableClosureAtBase (laurentBase A).toGammaGroundContext.base δ ∧
      δ ∉ (laurentBase A).valueSubgroup ∧
      ¬ ∃ u : (CanonicalRV.RVSort A.N)ˣ,
        GammaGroundDefinable A.hc (laurentBase A).toGammaGroundContext.base
          (rawRVUnitSpace 1) {fun _ => u} ∧ rvUnitValueHom u = δ := by
  let B := (laurentBase A).toGammaGroundContext.base
  have ht := laurentRVUnit_groundDefinable A
  have hval : translationSubgroup A.hc B = (laurentBase A).valueSubgroup := by
    apply le_antisymm (translationSubgroup_le_valueSubgroup A.hc (laurentBase A))
    intro γ hγ
    change γ ∈ valueGroup ((laurentBase A).base : Set A.N) at hγ
    rw [laurentBase_valueGroup] at hγ
    obtain ⟨m, rfl⟩ := hγ
    exact (translationSubgroup A.hc B).zpow_mem (value_mem_translation _ ht) m
  obtain ⟨s, hs⟩ := exists_cube_root (laurentRVUnit A)
  let δ := rvUnitValueHom s
  have hδ3 : δ ^ 3 = rvUnitValueHom (laurentRVUnit A) := by
    rw [← map_pow, hs]
  have hδ : GammaDefinableClosureAtBase B δ :=
    remark_3_14_converse B 3 (by decide) δ (hδ3 ▸ value_definable _ ht)
  have hδS : δ ∉ (laurentBase A).valueSubgroup := by
    rw [← hval]
    exact fun h => laurentRVUnit_value_noncube A δ h hδ3
  refine ⟨δ, hδ3, hδ, hδS, ?_⟩
  rintro ⟨u, hu, hvalue⟩
  exact hδS (hvalue ▸ translationSubgroup_le_valueSubgroup A.hc (laurentBase A)
    (value_mem_translation (fun _ => u) hu))

/-- **Remark 2.12**, Laurent-series example. The unmeasured tensor map over ℂ((t)) is
noninjective. The noncube input is rv(t), so the provider's coefficient is the set of its
RV cube roots. `RY` is diamond-integral's Reichstein–Youssin input. -/
theorem remark_2_12_laurent (A : PuiseuxAmbient := puiseuxAmbient) [CharZero (ModelResidue A.N)]
    (RY : ∀ (E : Subfield (ModelResidue A.N)), Cardinal.mk E ≤ Cardinal.aleph0 →
      ∀ [IsAlgClosed E] (a b : Fin 1 → (CanonicalRV.RVSort A.N)ˣ),
        ReichsteinYoussinInput E
          (RVOriginalDiagonalWeightGroup (laurentBase A).toGammaGroundContext.base a b)) :
    ¬ Function.Injective (gammaGroundUnmeasuredTensorMap (hc := A.hc)
      (ground := (laurentBase A).toGammaGroundContext.base)) := by
  obtain ⟨a, b, _, hab, hne⟩ := unmeasuredTensorMap_not_injective_of_noncube A.hc (laurentBase A)
    RY (fun _ => laurentRVUnit A) (laurentRVUnit_groundDefinable A) (laurentRVUnit_value_noncube A)
  exact fun hinj => hne (hinj hab)

/-- **Remark 2.12**, Laurent-series example. The measured tensor map `μΨ` over ℂ((t)) is
noninjective, using `rv(t)` whose value has no cube root in the translation subgroup.
`RY` is diamond-integral's Reichstein–Youssin input. -/
theorem remark_2_12_laurent_measured (A : PuiseuxAmbient := puiseuxAmbient)
    [CharZero (ModelResidue A.N)]
    (RY : ∀ (E : Subfield (ModelResidue A.N)), Cardinal.mk E ≤ Cardinal.aleph0 →
      ∀ [IsAlgClosed E] (a b : Fin 1 → (CanonicalRV.RVSort A.N)ˣ),
        ReichsteinYoussinInput E
          (RVOriginalDiagonalWeightGroup (laurentBase A).toGammaGroundContext.base a b)) :
    ¬ Function.Injective (gammaGroundMeasuredTensorMap (hc := A.hc)
      (ground := (laurentBase A).toGammaGroundContext.base)) := by
  obtain ⟨a, b, hne, hab⟩ := measuredTensorMap_not_injective_of_noncube A.hc (laurentBase A)
    RY (fun _ => laurentRVUnit A) (laurentRVUnit_groundDefinable A) (laurentRVUnit_value_noncube A)
  exact fun hinj => hne (hinj hab)

/-- The residue field of every Puiseux ambient has characteristic zero by `ACVF00`. -/
theorem puiseux_residue_charZero (A : PuiseuxAmbient) : CharZero (ModelResidue A.N) :=
  rvResidueField_charZero A.G.model00

attribute [local instance] puiseux_residue_charZero

/-- **Remark 2.12**, Laurent-series example. For `r₀ = rv(t)` the two named measured
tensors are distinct, have the same image under `μΨ`, and forget to the named unmeasured
tensors. `RY` is diamond-integral's Reichstein–Youssin input. -/
theorem remarkTensor_laurent (A : PuiseuxAmbient := puiseuxAmbient)
    (RY : ∀ (E : Subfield (ModelResidue A.N)), Cardinal.mk E ≤ Cardinal.aleph0 →
      ∀ [IsAlgClosed E] (a b : Fin 1 → (CanonicalRV.RVSort A.N)ˣ),
        ReichsteinYoussinInput E
          (RVOriginalDiagonalWeightGroup (laurentBase A).toGammaGroundContext.base a b)) :
    let r₀ : Fin 1 → (CanonicalRV.RVSort A.N)ˣ := fun _ => laurentRVUnit A
    let hr := laurentRVUnit_groundDefinable A
    let left := remarkTensorLeft A.hc (laurentBase A) r₀ hr
    let right := remarkTensorRight A.hc (laurentBase A) r₀ hr
    left ≠ right ∧
      gammaGroundMeasuredTensorMap left = gammaGroundMeasuredTensorMap right ∧
      forgetMeasuredTensor left = remarkTensorLeftUnmeasured A.hc (laurentBase A) r₀ hr ∧
      forgetMeasuredTensor right = remarkTensorRightUnmeasured A.hc (laurentBase A) r₀ hr :=
  ⟨remarkTensor_ne A.hc (laurentBase A) _ (laurentRVUnit_groundDefinable A) RY
      (laurentRVUnit_value_noncube A),
    remarkTensor_map_eq A.hc (laurentBase A) _ (laurentRVUnit_groundDefinable A),
    remarkTensor_forget A.hc (laurentBase A) _ (laurentRVUnit_groundDefinable A)⟩

/-- **Remark 2.12**, Laurent-series example. The unmeasured tensor map over ℂ((t)) is
noninjective, with residue characteristic zero supplied by the Puiseux ambient. -/
theorem remark_2_12_laurent' (A : PuiseuxAmbient := puiseuxAmbient)
    (RY : ∀ (E : Subfield (ModelResidue A.N)), Cardinal.mk E ≤ Cardinal.aleph0 →
      ∀ [IsAlgClosed E] (a b : Fin 1 → (CanonicalRV.RVSort A.N)ˣ),
        ReichsteinYoussinInput E
          (RVOriginalDiagonalWeightGroup (laurentBase A).toGammaGroundContext.base a b)) :
    ¬ Function.Injective (gammaGroundUnmeasuredTensorMap (hc := A.hc)
      (ground := (laurentBase A).toGammaGroundContext.base)) :=
  remark_2_12_laurent A RY

/-- **Remark 2.12**, Laurent-series example. The measured tensor map `μΨ` over ℂ((t)) is
noninjective, with residue characteristic zero supplied by the Puiseux ambient. -/
theorem remark_2_12_laurent_measured' (A : PuiseuxAmbient := puiseuxAmbient)
    (RY : ∀ (E : Subfield (ModelResidue A.N)), Cardinal.mk E ≤ Cardinal.aleph0 →
      ∀ [IsAlgClosed E] (a b : Fin 1 → (CanonicalRV.RVSort A.N)ˣ),
        ReichsteinYoussinInput E
          (RVOriginalDiagonalWeightGroup (laurentBase A).toGammaGroundContext.base a b)) :
    ¬ Function.Injective (gammaGroundMeasuredTensorMap (hc := A.hc)
      (ground := (laurentBase A).toGammaGroundContext.base)) :=
  remark_2_12_laurent_measured A RY

end

/-- The base of `laurentBase A` is the tagged Laurent base `A.G.real` of the Puiseux ambient. -/
theorem laurentBase_base (A : PuiseuxAmbient := puiseuxAmbient) :
    (laurentBase A).base = A.G.real :=
  Substructure.ext (Set.ext_iff.mp ((ambientLaurent_carrier A.e A.hc).trans A.hB.symm))

end SpecializingHK.PaperI.Section2
