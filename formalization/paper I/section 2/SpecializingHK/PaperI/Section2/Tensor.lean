import SpecializingHK.PaperI.Section2.Setting
import SpecializingHK.PaperI.Section2.DivisibleHull
import FubiniTheorems.Prerequisites.Grothendieck.TensorPresentationContext
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundPointTranslations
import FubiniTheorems.Prerequisites.Grothendieck.MeasuredGammaFibreDescent
import «section 4».Proposition318CubeRoots

/-!
# Remark 2.12: when the tensor presentation is an isomorphism, and when it fails

* If every definable value `δ ∈ Γ` is the value of a definable RV point (for instance if `Γ(S)`
  is divisible), the generating pairs of Proposition 2.11 are trivial and `μΨ` is an
  isomorphism (`measuredTensorMap_injective_of_representatives`,
  `measuredTensorMap_injective_of_divisible`).
* It fails in general: over a base with a definable RV unit `r₀` whose value has no cube root
  among the values of definable RV units (for `S = ℂ((t))`, `r₀ = rv(t)`), the cube roots of `r₀`
  give an object `X` of `μRES[0]` such that `[X] ⊗ [((0, ∞), 0)]` and
  `[X] ⊗ [((1/3, ∞), -1/3)]` are distinct in the measured tensor product with the same image
  (`measuredTensorMap_not_injective_of_noncube`). Forgetting the forms gives the distinct
  unmeasured pair from diamond-integral, section 4. Both results carry diamond-integral's
  explicit input on residue-field automorphisms (Reichstein–Youssin), hypothesis `RY`.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem measuredGammaClass_eq_of_point_translation
    {hc : CanonicalStructure.IsCanonical (M := M)} {B : Base (M := M)} {n : ℕ}
    (G H : GammaGroundGammaPiece hc B n)
    (f h : (Fin n → Γ M) → Γ M)
    (hf : FullGammaFunction (integrationGammaBase B) f)
    (hh : FullGammaFunction (integrationGammaBase B) h)
    (c : Fin n → (CanonicalRV.RVSort M)ˣ)
    (hcdef : GammaGroundDefinable hc B (rawRVUnitSpace n) {c})
    (hshift : ∀ g : Fin n → Γ M, g ∈ G.carrier ↔
      (fun j => rvUnitValueHom (c j) * g j) ∈ H.carrier)
    (hweight : ∀ g : Fin n → Γ M, g ∈ G.carrier →
      f g = h (fun j => rvUnitValueHom (c j) * g j)) :
    gammaGroundMeasuredGammaSemiringClass (gammaGroundMeasuredGammaSingleWeight G f hf) =
      gammaGroundMeasuredGammaSemiringClass (gammaGroundMeasuredGammaSingleWeight H h hh) := by
  let F := gammaGroundRVUnitPointTranslation G H c hcdef hshift
  have hval (u : gammaGroundRVUnitGammaPreimage G) :
      rvUnitTupleValues (F.map u).val = fun j => rvUnitValueHom (c j) * rvUnitTupleValues u.val j := by
    funext j
    change rvUnitValueHom (c j * u.val j) = _
    exact map_mul (rvUnitValueHom (M := M)) _ _
  have hF (u v : gammaGroundRVUnitGammaPreimage G) :
      rvUnitTupleValues u.val = rvUnitTupleValues v.val ↔
        rvUnitTupleValues (F.map u).val = rvUnitTupleValues (F.map v).val := by
    rw [hval u, hval v]
    constructor
    · intro he
      rw [he]
    · intro he
      funext j
      exact mul_left_cancel (congrFun he j)
  let e := gammaGroundMeasuredGammaSingleHomOfWeightUnitBijection G H F hF f h hf hh (by
    intro u
    rw [hval u]
    exact hweight _ u.property)
  exact gammaGroundMeasuredGammaSemiringClass_iso (asIso (show _ ⟶ _ from e))

/-- **Remark 2.12**, first sentence: if every value `δ ∈ Γ` that is definable over the base is the
value of a definable RV unit, then `μΨ` is injective (hence, by Proposition 2.11, an
isomorphism). -/
theorem measuredTensorMap_injective_of_representatives
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (hrep : ∀ δ : Γ M, GammaDefinableClosureAtBase S.toGammaGroundContext.base δ →
      ∃ c : Fin 1 → (CanonicalRV.RVSort M)ˣ,
        GammaGroundDefinable hc S.toGammaGroundContext.base (rawRVUnitSpace 1) {c} ∧
          rvUnitValueHom (c 0) = δ) :
    Function.Injective (gammaGroundMeasuredTensorMap (hc := hc)
      (ground := S.toGammaGroundContext.base)) := by
  classical
  let B := S.toGammaGroundContext.base
  have hcoeff : gammaGroundMeasuredCoefficientCongruence (hc := hc) (B := B) ≤ ⊥ := by
    apply RingCon.ringConGen_le.mpr
    intro a b hab
    change a = b
    obtain ⟨r, n, i, X, G, H, f, h, hf, hh, δ, hsparse, hδ, _, hshift, hweight, rfl, rfl⟩ := hab
    obtain ⟨c, hcdef, hcval⟩ := hrep (δ i) (hδ i)
    let C : GammaGroundDefSet hc B (rawRVUnitSpace 1) := ⟨{c}, hcdef⟩
    let p : C := ⟨c, Set.mem_singleton c⟩
    let s := gammaGroundRVUnitSparseTupleMap C i
    let d := (s p).val
    have hddef : GammaGroundDefinable hc B (rawRVUnitSpace n) {d} := by
      have himage : s.image.carrier = {d} := by
        ext z
        constructor
        · rintro ⟨x, rfl⟩
          have hx : x = p := Subtype.ext (show x.val = c from x.property)
          rw [hx]
          exact Set.mem_singleton d
        · rintro (rfl : z = d)
          exact ⟨p, rfl⟩
      rw [← himage]
      exact s.image.definable
    have hdval (j : Fin n) : rvUnitValueHom (d j) = δ j := by
      change rvUnitValueHom ((s p).val j) = δ j
      rw [gammaGroundRVUnitSparseTupleMap_value]
      change rvUnitValueHom (if j = i then c 0 else 1) = δ j
      by_cases hj : j = i
      · subst j
        rw [ite_eq_left rfl]
        exact hcval
      · rw [ite_eq_right hj, map_one, hsparse j hj]
    have he := measuredGammaClass_eq_of_point_translation G H f h hf hh d hddef
      (by simpa only [hdval] using hshift) (by simpa only [hdval] using hweight)
    rw [he]
  intro a b hab
  have hker := (RingCon.ker_apply
    (gammaGroundMeasuredTensorMap (hc := hc) (ground := B))).mpr hab
  rw [← proposition_3_18_measured_kernel S.toGammaGroundContext] at hker
  exact hcoeff hker

open DiamondIntegral.Section2 (RV rvFiniteValue) in
private theorem groundDefinable_over_paperBase
    {hc : CanonicalStructure.IsCanonical (M := M)} (S : PaperBase M)
    {Q : Space LRV M} {A : Set Q.Carrier}
    (hA : GammaGroundDefinable hc S.toGammaGroundContext.base Q A) :
    Q.Definable (S.base : Set M) A := by
  classical
  obtain ⟨k, γ, hγ, hA⟩ := hA
  have hrepr (i : Fin k) : ∃ t : RV M, t.val.val ∈ S.base ∧ rvFiniteValue t = γ i := hγ i
  choose t ht hval using hrepr
  let c : ((volumeGammaSpace hc).power (Fin k)).domain :=
    ⟨fun ij => (t ij.1).val.val, fun i =>
      ⟨(t i).val.property, fun he => (t i).property (Subtype.ext he)⟩⟩
  have hcγ : ((volumeGammaSpace hc).power (Fin k)).decode c = γ := funext hval
  apply (hA.over_real_code c hcγ).mono
  rintro _ (hr | ⟨i, rfl⟩)
  · exact hr
  · exact ht i.1

open DiamondIntegral.Section2 (rvZero rvFiniteValue_val) in
open DiamondIntegral.Section2.GammaStable (codeSet decode_val) in

/-- **Remark 2.12**, first paragraph. If `Γ(S)` is divisible, every ground-definable value
has a ground-definable RV representative, encoded as a singleton tuple of RV units. -/
theorem hrep_of_divisible
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (hdiv : ∀ γ ∈ valueGroup (S.base : Set M), ∀ n : ℕ, 0 < n →
      ∃ β ∈ valueGroup (S.base : Set M), β ^ n = γ) :
    ∀ δ : Γ M, GammaDefinableClosureAtBase S.toGammaGroundContext.base δ →
      ∃ c : Fin 1 → (CanonicalRV.RVSort M)ˣ,
        GammaGroundDefinable hc S.toGammaGroundContext.base (rawRVUnitSpace 1) {c} ∧
          rvUnitValueHom (c 0) = δ := by
  intro δ hδ
  let B := S.toGammaGroundContext.base
  let I : Set (Fin 1 → Γ M) := {fun _ => δ}
  have hI : GammaGroundDefinable hc B ((volumeGammaSpace hc).power (Fin 1)) I := by
    apply (DiamondIntegral.Section4.Section3GammaCodeBridge.native_iff I).mpr
    have hd := (DiamondIntegral.Section4.GammaOrderLogic.unary_definable_iff B {δ}).mpr hδ
    convert hd using 1
    ext z
    simp only [I, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun e => congrFun e 0, fun e => funext fun i => (congrArg z (Subsingleton.elim i 0)).trans e⟩
  let Q := (volumeGammaSpace hc).power (Fin 1)
  have himage : codeSet I = (fun z : Fin 1 × Fin 1 → M => fun i => z (i, 0)) '' Q.preimage I := by
    ext z
    constructor
    · rintro ⟨hz, hval⟩
      let w : Q.domain := ⟨fun ij => z ij.1, hz⟩
      have he : Q.decode w = GammaSyntax.decode z :=
        funext fun i => Subtype.ext (decode_val hz i).symm
      exact ⟨w.val, ⟨w.property, he.symm ▸ hval⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hval⟩, rfl⟩
      refine ⟨hw, ?_⟩
      have he : GammaSyntax.decode (fun i => w (i, 0)) =
          Q.decode ⟨w, hw⟩ := funext fun i => Subtype.ext (decode_val hw i)
      exact he.symm ▸ hval
  have hcode : (S.base : Set M).Definable LRV (codeSet I) := by
    rw [himage]
    exact (groundDefinable_over_paperBase S hI).image_comp (fun i => (i, (0 : Fin 1)))
  obtain ⟨n, hn, hpow⟩ := mem_divisibleHull_of_definable hc S S.base δ hcode
  obtain ⟨β, hβ, hβpow⟩ := hdiv _ hpow n hn
  have he : β = δ := pow_left_injective hn.ne' hβpow
  obtain ⟨t, ht, hval⟩ := he ▸ hβ
  have hzero : rvZero M = (0 : CanonicalRV.RVSort M) := Subtype.ext RVOperations.zero_val.symm
  have ht₀ : t.val ≠ 0 := by
    intro h
    exact t.property (h.trans hzero.symm)
  let c : Fin 1 → (CanonicalRV.RVSort M)ˣ := fun _ => Units.mk0 t.val ht₀
  refine ⟨c, GammaGroundDefinable.of_real ?_, Subtype.ext ?_⟩
  · have hd := Set.Definable.singleton_of_mem (L := LRV) ht
    apply rvUnitSpace_predicate_definable _ (fun x => x ∈ ({c} : Set _))
      (fun z => z 0 ∈ ({t.val.val} : Set M)) hd
    intro x
    simp only [Set.mem_singleton_iff]
    exact ⟨fun e => congrArg (fun x => rvUnitValues x 0) e,
      fun e => rvUnitValues_injective (funext fun i => by
        rw [Subsingleton.elim i 0]
        exact e)⟩
  · exact (rvFiniteValue_val t).symm.trans (congrArg Subtype.val hval)

/-- **Remark 2.12**, first paragraph. Divisibility of `Γ(S)` makes `μΨ` injective.
Proposition 2.11 supplies surjectivity. -/
theorem measuredTensorMap_injective_of_divisible
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (hdiv : ∀ γ ∈ valueGroup (S.base : Set M), ∀ n : ℕ, 0 < n →
      ∃ β ∈ valueGroup (S.base : Set M), β ^ n = γ) :
    Function.Injective (gammaGroundMeasuredTensorMap (hc := hc)
      (ground := S.toGammaGroundContext.base)) :=
  measuredTensorMap_injective_of_representatives hc S (hrep_of_divisible hc S hdiv)

section Forgetting

open scoped TensorProduct

variable {hc : CanonicalStructure.IsCanonical (M := M)} {B : Base (M := M)}

private noncomputable def forgetMeasuredRESObject {k : ℕ} (X : GammaGroundMeasuredRESObject hc B k) :
    GammaGroundRESObject hc B k :=
  ⟨X.obj.underlying, X.property⟩

private noncomputable def forgetMeasuredRESDegree (k : ℕ) :
    GammaGroundMeasuredRESKPlus hc B k →+ GammaGroundRESKPlus hc B k :=
  PositiveAdditiveGrothendieck.lift (gammaGroundMeasuredRESPresentation hc B k) {
    toFun X := gammaGroundRESClass (forgetMeasuredRESObject X)
    iso := by
      intro X Y h
      obtain ⟨e⟩ := h
      let E : X.obj.underlying ≅ Y.obj.underlying :=
        (Groupoid.isoEquivHom X.obj.underlying Y.obj.underlying).symm e.hom.hom.bijection
      exact gammaGroundRESClass_iso ((gammaGroundResProperty (hc := hc) (ground := B) (k := k)).isoMk
        E)
    empty := gammaGroundRESClass_empty
    scissor := by
      intro X Y Z W h
      obtain ⟨U, A, hA, hX, hY, hZ, hW⟩ := h
      apply positiveClass_scissor (gammaGroundRESPresentation hc B k)
      exact ⟨U.underlying, A, hA, congrArg GammaGroundMeasuredRVObject.underlying hX,
        congrArg GammaGroundMeasuredRVObject.underlying hY,
        congrArg GammaGroundMeasuredRVObject.underlying hZ,
        congrArg GammaGroundMeasuredRVObject.underlying hW⟩ }

private theorem forgetMeasuredRESDegree_class {k : ℕ} (X : GammaGroundMeasuredRESObject hc B k) :
    forgetMeasuredRESDegree k (gammaGroundMeasuredRESClass X) =
      gammaGroundRESClass (forgetMeasuredRESObject X) :=
  PositiveAdditiveGrothendieck.lift_of _ _ X

private noncomputable def forgetMeasuredRESAdd :
    GammaGroundMeasuredRESDirectSum hc B →+ GammaGroundRESDirectSum hc B :=
  DirectSum.map forgetMeasuredRESDegree

private noncomputable def forgetMeasuredRES :
    GammaGroundMeasuredRESDirectSum hc B →+* GammaGroundRESDirectSum hc B where
  __ := forgetMeasuredRESAdd
  map_one' := by
    change forgetMeasuredRESAdd (gammaGroundMeasuredRESDirectSumClass
      (GammaGroundMeasuredRESObject.unit hc B)) = 1
    unfold forgetMeasuredRESAdd gammaGroundMeasuredRESDirectSumClass
    rw [DirectSum.map_of, forgetMeasuredRESDegree_class]
    rfl
  map_mul' a b := by
    change forgetMeasuredRESAdd (a * b) = forgetMeasuredRESAdd a * forgetMeasuredRESAdd b
    induction a using DirectSum.induction_on with
    | zero => simp only [zero_mul, map_zero]
    | of k x =>
      induction b using DirectSum.induction_on with
      | zero => simp only [mul_zero, map_zero]
      | of l y =>
        obtain ⟨X, rfl⟩ := gammaGroundMeasuredRESClass_surjective x
        obtain ⟨Y, rfl⟩ := gammaGroundMeasuredRESClass_surjective y
        rw [DirectSum.of_mul_of]
        change forgetMeasuredRESAdd (DirectSum.of _ (k + l)
          (gammaGroundMeasuredRESClassMul (gammaGroundMeasuredRESClass X) (gammaGroundMeasuredRESClass Y))) = _
        simp only [forgetMeasuredRESAdd, gammaGroundMeasuredRESClassMul_class, DirectSum.map_of,
          forgetMeasuredRESDegree_class]
        exact gammaGroundRESDirectSumClass_product (forgetMeasuredRESObject X) (forgetMeasuredRESObject Y)
      | add y z hy hz => simp only [mul_add, map_add, hy, hz]
    | add x z hx hz => simp only [add_mul, map_add, hx, hz]

private theorem forgetMeasuredRES_class {k : ℕ} (X : GammaGroundMeasuredRESObject hc B k) :
    forgetMeasuredRES (gammaGroundMeasuredRESDirectSumClass X) =
      gammaGroundRESDirectSumClass (forgetMeasuredRESObject X) := by
  change forgetMeasuredRESAdd (gammaGroundMeasuredRESDirectSumClass X) = _
  unfold forgetMeasuredRESAdd gammaGroundMeasuredRESDirectSumClass gammaGroundRESDirectSumClass
  rw [DirectSum.map_of, forgetMeasuredRESDegree_class]

private noncomputable def forgetMeasuredGamma :
    GammaGroundMeasuredGammaPositiveSemiring hc B →+* GammaGroundGammaPositiveSemiring hc B :=
  PositiveGrothendieck.lift (gammaGroundMeasuredGammaSemiringPresentation hc B) {
    toFun A := gammaGroundGammaSemiringClass A.2.underlying
    iso := by
      rintro _ _ ⟨k, A, D, ⟨e⟩, rfl, rfl⟩
      exact gammaGroundGammaSemiringClass_iso (asIso e.hom.underlying)
    empty := gammaGroundGammaSemiringClass_empty
    unit := gammaGroundGammaSemiringClass_unit
    product A D := gammaGroundGammaSemiringClass_product A.2.underlying D.2.underlying
    scissor := by
      intro A D E F h
      rcases h with ⟨k, a, d, e, f, hs, rfl, rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl, rfl⟩
      · obtain ⟨U, X, hX, ha, hd, he, hf⟩ := hs
        apply gammaGroundGammaSemiringClass_scissor
        exact ⟨U.underlying, X, hX, congrArg GammaGroundMeasuredGammaObject.underlying ha,
          congrArg GammaGroundMeasuredGammaObject.underlying hd,
          congrArg GammaGroundMeasuredGammaObject.underlying he,
          congrArg GammaGroundMeasuredGammaObject.underlying hf⟩
      · simp only [GammaGroundMeasuredGammaObject.empty, gammaGroundGammaSemiringClass_empty, add_zero] }

private theorem forgetMeasuredGamma_class {k : ℕ} (A : GammaGroundMeasuredGammaObject hc B k) :
    forgetMeasuredGamma (gammaGroundMeasuredGammaSemiringClass A) =
      gammaGroundGammaSemiringClass A.underlying :=
  PositiveGrothendieck.lift_of (gammaGroundMeasuredGammaSemiringPresentation hc B) _ ⟨k, A⟩

set_option maxHeartbeats 600000 in
/-- Forgetting the forms on both factors respects balancing over finite Gamma objects. -/
noncomputable def forgetMeasuredTensor :
    GammaGroundMeasuredPositiveTensor hc B →+* GammaGroundUnmeasuredPositiveTensor hc B :=
  balancedSquareMap (R := GammaGroundMeasuredFiniteGammaPositiveSemiring hc B)
    (V := GammaGroundUnmeasuredPositiveTensor hc B)
    ((Algebra.TensorProduct.includeLeftRingHom (R := GammaGroundFiniteGammaPositiveSemiring hc B)
      (B := GammaGroundGammaPositiveSemiring hc B)).comp forgetMeasuredRES)
    ((Algebra.TensorProduct.includeRight (R := GammaGroundFiniteGammaPositiveSemiring hc B)
      (A := GammaGroundRESDirectSum hc B)).toRingHom.comp forgetMeasuredGamma) (by
      apply PositiveGrothendieck.hom_ext (gammaGroundMeasuredFiniteGammaSemiringPresentation hc B)
      rintro ⟨k, A⟩
      change forgetMeasuredRES (gammaGroundMeasuredFiniteGammaToRESSemiring
          (gammaGroundMeasuredFiniteGammaSemiringClass A)) ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring hc B] 1 =
        1 ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring hc B] forgetMeasuredGamma
          (gammaGroundMeasuredFiniteGammaToGammaSemiring (gammaGroundMeasuredFiniteGammaSemiringClass A))
      rw [gammaGroundMeasuredFiniteGammaToRESSemiring_class, forgetMeasuredRES_class,
        gammaGroundMeasuredFiniteGammaToGammaSemiring_class, forgetMeasuredGamma_class]
      let A₀ : GammaGroundFiniteGammaObject hc B k := ⟨A.obj.underlying, A.property⟩
      change gammaGroundRESDirectSumClass A₀.resLift ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring hc B] 1 =
        1 ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring hc B] gammaGroundGammaSemiringClass A₀.obj
      rw [← gammaGroundFiniteGammaToRESSemiring_class, ← gammaGroundFiniteGammaToGammaSemiring_class]
      exact Algebra.TensorProduct.tmul_one_eq_one_tmul (gammaGroundFiniteGammaSemiringClass A₀))

/-- On a pure tensor of object classes, forgetting the forms takes the underlying class
in each factor. -/
theorem forgetMeasuredTensor_classes {k l : ℕ}
    (X : GammaGroundMeasuredRESObject hc B k) (G : GammaGroundMeasuredGammaObject hc B l) :
    forgetMeasuredTensor (gammaGroundMeasuredRESDirectSumClass X
      ⊗ₜ[GammaGroundMeasuredFiniteGammaPositiveSemiring hc B] gammaGroundMeasuredGammaSemiringClass G) =
      gammaGroundRESDirectSumClass (⟨X.obj.underlying, X.property⟩ : GammaGroundRESObject hc B k)
        ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring hc B] gammaGroundGammaSemiringClass G.underlying := by
  rw [forgetMeasuredTensor, balancedSquareMap_tmul]
  change (forgetMeasuredRES (gammaGroundMeasuredRESDirectSumClass X)
      ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring hc B] 1) *
    (1 ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring hc B]
      forgetMeasuredGamma (gammaGroundMeasuredGammaSemiringClass G)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    forgetMeasuredRES_class, forgetMeasuredGamma_class]
  rfl

end Forgetting

/-- The residue field of the ambient model of any paper base has characteristic zero, by
`ACVF(0,0)`. -/
theorem PaperBase.residue_charZero (S : PaperBase M) : CharZero (ModelResidue M) :=
  rvResidueField_charZero S.model00

/-- Every subfield of the residue field of a paper base's ambient model has characteristic zero. -/
theorem PaperBase.residueSubfield_charZero (S : PaperBase M)
    (E : Subfield (ModelResidue M)) : CharZero E := by
  have : CharZero (ModelResidue M) := S.residue_charZero
  infer_instance

section

open DiamondIntegral.Section4.GammaEndpointInvariant (translationSubgroup)
open DiamondIntegral.Section4.Proposition318Witness (pairLeft pairRight)

variable (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)

local notation "B" => S.toGammaGroundContext.base

/-- Remark 2.12: the unmeasured tensor presentation is not injective (diamond-integral, section 4).
Over ℂ((t)) with r₀ = rv(t) the hypotheses hold; RY is diamond-integral's explicit
Reichstein–Youssin input. -/
theorem unmeasuredTensorMap_kernel_nontrivial
    (RY : ∀ (E : Subfield (ModelResidue M)), Cardinal.mk E ≤ Cardinal.aleph0 →
      ∀ [IsAlgClosed E] (a b : Fin 1 → (CanonicalRV.RVSort M)ˣ),
        @ReichsteinYoussinInput E _ _ (S.residueSubfield_charZero E)
          (RVOriginalDiagonalWeightGroup B a b) _)
    (X : GammaGroundRESObject hc B 0) (hX : Nonempty X.obj.domain)
    (δ : Values.Gamma (M := M)) (hδ : GammaDefinableClosureAtBase B δ)
    (hav : GammaGroundRESAvailableValueTuple X (fun _ : Fin 1 => δ))
    (hδT : δ * δ ∉ translationSubgroup hc B) :
    gammaGroundUnmeasuredCoefficientPair (pairLeft X) (pairRight X δ hδ) ∧
      gammaGroundUnmeasuredTensorMap (pairLeft X) = gammaGroundUnmeasuredTensorMap (pairRight X δ hδ) ∧
      pairLeft X ≠ pairRight X δ hδ := by
  have : CharZero (ModelResidue M) := S.residue_charZero
  exact DiamondIntegral.Section4.Proposition318Witness.proposition_3_18_unmeasured_kernel_nontrivial
    S.toGammaGroundContext.uncountable S.saturated S.model00 S.small
    S.toGammaGroundContext.small_gamma RY X hX δ hδ hav hδT

open scoped TensorProduct
open DiamondIntegral.Section4.Proposition318CubeRoots

section Witnesses

variable (r₀ : Fin 1 → (CanonicalRV.RVSort M)ˣ)

/-- An ambient RV cube root of the parameter, used to present the cube-root coefficient. -/
private noncomputable def remarkCubeRoot : {s : (CanonicalRV.RVSort M)ˣ // s ^ 3 = r₀ 0} :=
  ⟨(exists_cube_root (r₀ 0)).choose, (exists_cube_root (r₀ 0)).choose_spec⟩

/-- The common value of the RV cube roots of the parameter. -/
private noncomputable def remarkCubeValue : Γ M :=
  rvUnitValueHom (remarkCubeRoot r₀).val

local notation "δ" => remarkCubeValue r₀

/-- Cubing the common value recovers the value of the parameter. -/
private theorem remarkCubeValue_pow : δ ^ 3 = rvUnitValueHom (r₀ 0) := by
  rw [remarkCubeValue, ← map_pow, (remarkCubeRoot r₀).property]

/-- The common value is definable over the paper base. -/
private theorem remarkCubeValue_definable
    (hr : GammaGroundDefinable hc B (rawRVUnitSpace 1) {r₀}) : GammaDefinableClosureAtBase B δ :=
  remark_3_14_converse B 3 (by norm_num) δ (remarkCubeValue_pow r₀ ▸ value_definable r₀ hr)

/-- The set of cube roots of the parameter as a degree-zero RES object. -/
private noncomputable def remarkCoefficient
    (hr : GammaGroundDefinable hc B (rawRVUnitSpace 1) {r₀}) : GammaGroundRESObject hc B 0 :=
  cubeRootObject S.model00 r₀ hr (remarkCubeRoot r₀).val (remarkCubeRoot r₀).property

/-- The degree-zero cube-root coefficient with constant form `1`. -/
private noncomputable def remarkMeasuredCoefficient
    (hr : GammaGroundDefinable hc B (rawRVUnitSpace 1) {r₀}) : GammaGroundMeasuredRESObject hc B 0 :=
  let coefficient := remarkCoefficient hc S r₀ hr
  ⟨⟨coefficient.obj, gammaGroundOneForm coefficient.obj.domain⟩, coefficient.property⟩

/-- The combined weight on the right tail is the coordinate multiplied by the form `δ⁻¹`. -/
private theorem remarkRightWeight
    (hr : GammaGroundDefinable hc B (rawRVUnitSpace 1) {r₀}) :
    FullGammaFunction (integrationGammaBase B) (fun g : Fin 1 → Γ M => δ⁻¹ * g 0) :=
  (FullGammaFunction.constant δ (integrationGammaDefinable
    (remarkCubeValue_definable hc S r₀ hr))).inv.mul (FullGammaFunction.proj _ 0)

/-- **Remark 2.12**, left measured tensor. The cube-root coefficient is tensored with the
open tail above `1` with form `1` in multiplicative notation. -/
noncomputable def remarkTensorLeft
    (hr : GammaGroundDefinable hc B (rawRVUnitSpace 1) {r₀}) : GammaGroundMeasuredPositiveTensor hc B :=
  gammaGroundMeasuredRESDirectSumClass (remarkMeasuredCoefficient hc S r₀ hr)
    ⊗ₜ[GammaGroundMeasuredFiniteGammaPositiveSemiring hc B]
      gammaGroundMeasuredGammaSemiringClass
        (gammaGroundMeasuredGammaSingleWeight gammaGroundGammaPositiveTail _
          (FullGammaFunction.proj _ 0))

/-- **Remark 2.12**, right measured tensor. The cube-root coefficient is tensored with the
open tail above `δ` with form `δ⁻¹`, where `δ^3 = value(r₀)`. -/
noncomputable def remarkTensorRight
    (hr : GammaGroundDefinable hc B (rawRVUnitSpace 1) {r₀}) : GammaGroundMeasuredPositiveTensor hc B :=
  gammaGroundMeasuredRESDirectSumClass (remarkMeasuredCoefficient hc S r₀ hr)
    ⊗ₜ[GammaGroundMeasuredFiniteGammaPositiveSemiring hc B]
      gammaGroundMeasuredGammaSemiringClass
        (gammaGroundMeasuredGammaSingleWeight
          (gammaGroundGammaTail δ (remarkCubeValue_definable hc S r₀ hr)) _
          (remarkRightWeight hc S r₀ hr))

/-- **Remark 2.12**, left unmeasured tensor. The cube-root coefficient is tensored with the
open tail above `1`. -/
noncomputable def remarkTensorLeftUnmeasured
    (hr : GammaGroundDefinable hc B (rawRVUnitSpace 1) {r₀}) : GammaGroundUnmeasuredPositiveTensor hc B :=
  pairLeft (remarkCoefficient hc S r₀ hr)

/-- **Remark 2.12**, right unmeasured tensor. The cube-root coefficient is tensored with the
open tail above `δ`, where `δ^3 = value(r₀)`. -/
noncomputable def remarkTensorRightUnmeasured
    (hr : GammaGroundDefinable hc B (rawRVUnitSpace 1) {r₀}) : GammaGroundUnmeasuredPositiveTensor hc B :=
  pairRight (remarkCoefficient hc S r₀ hr) δ (remarkCubeValue_definable hc S r₀ hr)

/-- Forgetting the forms of the two measured tensors gives the two unmeasured tensors. -/
theorem remarkTensor_forget
    (hr : GammaGroundDefinable hc B (rawRVUnitSpace 1) {r₀}) :
    forgetMeasuredTensor (remarkTensorLeft hc S r₀ hr) = remarkTensorLeftUnmeasured hc S r₀ hr ∧
      forgetMeasuredTensor (remarkTensorRight hc S r₀ hr) = remarkTensorRightUnmeasured hc S r₀ hr := by
  constructor
  · rw [remarkTensorLeft, forgetMeasuredTensor_classes]
    rfl
  · rw [remarkTensorRight, forgetMeasuredTensor_classes]
    rfl

/-- The common value of the cube roots is available on the cube-root coefficient. -/
private theorem remarkCoefficient_available
    (hr : GammaGroundDefinable hc B (rawRVUnitSpace 1) {r₀}) :
    GammaGroundRESAvailableValueTuple (remarkCoefficient hc S r₀ hr) (fun _ : Fin 1 => δ) := by
  let R := cubeRoots r₀ hr
  let e := gammaGroundRVUnitPresentationBijection R
  let U := GammaGroundDefSet.univ hc B (rawRVUnitSpace 1)
  let incl : GammaGroundMap R U := GammaGroundMap.inclusion (fun _ _ => Set.mem_univ _)
  refine ⟨incl.comp e.symm.map, ?_⟩
  intro a
  let s := e.symm.map a
  have hs : s.val 0 ^ 3 = r₀ 0 := (mem_cubeRoots r₀ hr _).mp s.property
  funext i
  rw [Subsingleton.elim i 0]
  change rvUnitValueHom (s.val 0) = δ
  have hp : rvUnitValueHom (s.val 0) ^ 3 = δ ^ 3 := by
    rw [← map_pow, hs, remarkCubeValue_pow r₀]
  exact pow_left_injective (by decide : (3 : ℕ) ≠ 0) hp

/-- **Remark 2.12**: multiplication by the RV cube root on the second coordinate
identifies the images of the two measured tensors under `μΨ`. -/
theorem remarkTensor_map_eq
    (hr : GammaGroundDefinable hc B (rawRVUnitSpace 1) {r₀}) :
    gammaGroundMeasuredTensorMap (remarkTensorLeft hc S r₀ hr) =
      gammaGroundMeasuredTensorMap (remarkTensorRight hc S r₀ hr) := by
  have hpair : gammaGroundMeasuredCoefficientPair (remarkTensorLeft hc S r₀ hr)
      (remarkTensorRight hc S r₀ hr) := by
    have hf := FullGammaFunction.proj (integrationGammaBase B) (0 : Fin 1)
    have hδ := remarkCubeValue_definable hc S r₀ hr
    refine ⟨0, 1, 0, remarkMeasuredCoefficient hc S r₀ hr, gammaGroundGammaPositiveTail,
      gammaGroundGammaTail δ hδ, _, _, hf, remarkRightWeight hc S r₀ hr, fun _ => δ,
      fun j hj => absurd (Subsingleton.elim j 0) hj, fun _ => hδ,
      remarkCoefficient_available hc S r₀ hr, ?_, ?_, rfl, rfl⟩
    · intro g
      change 1 < g 0 ↔ δ < δ * g 0
      simpa only [mul_one] using (mul_lt_mul_iff_left δ : δ * 1 < δ * g 0 ↔ 1 < g 0).symm
    · intro g _
      exact (inv_mul_cancel_left δ (g 0)).symm
  have hker : gammaGroundMeasuredCoefficientCongruence
      (remarkTensorLeft hc S r₀ hr) (remarkTensorRight hc S r₀ hr) :=
    RingCon.le_ringConGen _ _ hpair
  rw [proposition_3_18_measured_kernel S.toGammaGroundContext] at hker
  exact hker

/-- **Remark 2.12**: the unmeasured tensors are a coefficient pair with equal images and
distinct classes when the value of `r₀` is a noncube in the translation subgroup. -/
theorem remarkTensor_unmeasured
    (hr : GammaGroundDefinable hc B (rawRVUnitSpace 1) {r₀})
    (RY : ∀ (E : Subfield (ModelResidue M)), Cardinal.mk E ≤ Cardinal.aleph0 →
      ∀ [IsAlgClosed E] (a b : Fin 1 → (CanonicalRV.RVSort M)ˣ),
        @ReichsteinYoussinInput E _ _ (S.residueSubfield_charZero E)
          (RVOriginalDiagonalWeightGroup B a b) _)
    (hcube : ∀ γ ∈ translationSubgroup hc B, γ ^ 3 ≠ rvUnitValueHom (r₀ 0)) :
    gammaGroundUnmeasuredCoefficientPair (remarkTensorLeftUnmeasured hc S r₀ hr)
        (remarkTensorRightUnmeasured hc S r₀ hr) ∧
      gammaGroundUnmeasuredTensorMap (remarkTensorLeftUnmeasured hc S r₀ hr) =
        gammaGroundUnmeasuredTensorMap (remarkTensorRightUnmeasured hc S r₀ hr) ∧
      remarkTensorLeftUnmeasured hc S r₀ hr ≠ remarkTensorRightUnmeasured hc S r₀ hr := by
  have hδ3 := remarkCubeValue_pow r₀
  have hδT : δ * δ ∉ translationSubgroup hc B := by
    intro h
    have he : δ = rvUnitValueHom (r₀ 0) * (δ * δ)⁻¹ := by rw [← hδ3]; group
    have hmem : δ ∈ translationSubgroup hc B :=
      he ▸ (translationSubgroup hc B).mul_mem (value_mem_translation r₀ hr)
        ((translationSubgroup hc B).inv_mem h)
    exact hcube δ hmem hδ3
  let e := gammaGroundRVUnitPresentationBijection (cubeRoots r₀ hr)
  let s := remarkCubeRoot r₀
  let X := remarkCoefficient hc S r₀ hr
  have hX : Nonempty X.obj.domain :=
    ⟨e.map ⟨fun _ => s.val, (mem_cubeRoots r₀ hr _).mpr s.property⟩⟩
  exact unmeasuredTensorMap_kernel_nontrivial hc S RY X hX δ
    (remarkCubeValue_definable hc S r₀ hr) (remarkCoefficient_available hc S r₀ hr) hδT

/-- **Remark 2.12**: the two measured tensors are distinct because their unmeasured
images are distinct. -/
theorem remarkTensor_ne
    (hr : GammaGroundDefinable hc B (rawRVUnitSpace 1) {r₀})
    (RY : ∀ (E : Subfield (ModelResidue M)), Cardinal.mk E ≤ Cardinal.aleph0 →
      ∀ [IsAlgClosed E] (a b : Fin 1 → (CanonicalRV.RVSort M)ˣ),
        @ReichsteinYoussinInput E _ _ (S.residueSubfield_charZero E)
          (RVOriginalDiagonalWeightGroup B a b) _)
    (hcube : ∀ γ ∈ translationSubgroup hc B, γ ^ 3 ≠ rvUnitValueHom (r₀ 0)) :
    remarkTensorLeft hc S r₀ hr ≠ remarkTensorRight hc S r₀ hr := by
  intro he
  have h := congrArg (fun z : GammaGroundMeasuredPositiveTensor hc B => forgetMeasuredTensor z) he
  obtain ⟨hleft, hright⟩ := remarkTensor_forget hc S r₀ hr
  rw [hleft, hright] at h
  exact (remarkTensor_unmeasured hc S r₀ hr RY hcube).2.2 h

end Witnesses

/-- Remark 2.12: the unmeasured tensor presentation is not injective (diamond-integral, section 4).
Over ℂ((t)) with r₀ = rv(t) the hypotheses hold; RY is diamond-integral's explicit
Reichstein–Youssin input. -/
theorem unmeasuredTensorMap_not_injective_of_noncube
    (RY : ∀ (E : Subfield (ModelResidue M)), Cardinal.mk E ≤ Cardinal.aleph0 →
      ∀ [IsAlgClosed E] (a b : Fin 1 → (CanonicalRV.RVSort M)ˣ),
        @ReichsteinYoussinInput E _ _ (S.residueSubfield_charZero E)
          (RVOriginalDiagonalWeightGroup B a b) _)
    (r₀ : Fin 1 → (CanonicalRV.RVSort M)ˣ) (hr : GammaGroundDefinable hc B (rawRVUnitSpace 1) {r₀})
    (hcube : ∀ γ ∈ translationSubgroup hc B, γ ^ 3 ≠ rvUnitValueHom (r₀ 0)) :
    ∃ a b : GammaGroundUnmeasuredPositiveTensor hc B,
      gammaGroundUnmeasuredCoefficientPair a b ∧
        gammaGroundUnmeasuredTensorMap a = gammaGroundUnmeasuredTensorMap b ∧ a ≠ b :=
  ⟨remarkTensorLeftUnmeasured hc S r₀ hr, remarkTensorRightUnmeasured hc S r₀ hr,
    remarkTensor_unmeasured hc S r₀ hr RY hcube⟩

/-- **Remark 2.12**, first paragraph. A definable RV unit whose value is a noncube in the
translation subgroup gives two distinct elements with the same image under `μΨ`.
The witnesses are the cube-root coefficient tensored with the two measured tails, whose forms
are `1` and `δ⁻¹` in multiplicative notation, where `δ` is the cube root of the unit's value.
Forgetting the forms gives diamond-integral's distinct unmeasured witnesses. -/
theorem measuredTensorMap_not_injective_of_noncube
    (RY : ∀ (E : Subfield (ModelResidue M)), Cardinal.mk E ≤ Cardinal.aleph0 →
      ∀ [IsAlgClosed E] (a b : Fin 1 → (CanonicalRV.RVSort M)ˣ),
        @ReichsteinYoussinInput E _ _ (S.residueSubfield_charZero E)
          (RVOriginalDiagonalWeightGroup B a b) _)
    (r₀ : Fin 1 → (CanonicalRV.RVSort M)ˣ) (hr : GammaGroundDefinable hc B (rawRVUnitSpace 1) {r₀})
    (hcube : ∀ γ ∈ translationSubgroup hc B, γ ^ 3 ≠ rvUnitValueHom (r₀ 0)) :
    ∃ a b : GammaGroundMeasuredPositiveTensor hc B,
      a ≠ b ∧ gammaGroundMeasuredTensorMap a = gammaGroundMeasuredTensorMap b :=
  ⟨remarkTensorLeft hc S r₀ hr, remarkTensorRight hc S r₀ hr,
    remarkTensor_ne hc S r₀ hr RY hcube, remarkTensor_map_eq hc S r₀ hr⟩

end

end SpecializingHK.PaperI.Section2
