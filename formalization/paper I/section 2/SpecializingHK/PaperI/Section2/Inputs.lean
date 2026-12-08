import SpecializingHK.PaperI.Section2.Setting
import Section4.VFCategories
import Section4.ZariskiDimensionUpper
import Section4.ZariskiDimensionLower
import Section4.RVFibreInvariance
import Section4.RVFibreDimension
import Section8.GammaRadiusBase
import Section9.PartialDerivativesAE
import Section9.MixedJacobianValue
import Section9.MixedDifferentiationAE
import «section 6».SpecialCovariant

/-!
# Inputs of §2 provided by special-transformations

The `VF`-dimension and its invariance (Forey–Yin, *Bounded integral*, §2; Hrushovski–Kazhdan
§3.8), the Zariski-closure dimension, the generic VF Jacobian, and preservation of finite RV
fibres (Yin, *Special transformations*, Lemma 4.13), specialized to the parameters of a base
`S : PaperBase M`. Definable sets here are special-transformations'
`DefinableGeometry.DefSet (rawMixedSpace n r) S`, the definable subsets of `VF^n × RV_∞^r`
over the parameter set `S`; `vfDim Δ A` is the `VF`-dimension, computed with the auxiliary RV
coordinate space `Δ` (the providers use `rawRVSpace 1`).
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry

namespace SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- `VF`-dimension is invariant under definable bijections (special-transformations,
`Section4.vfDim_eq_of_bijective`). -/
theorem vfDim_invariant (S : PaperBase M) (Δ : Space LRV M) {n r n' r' : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) (S.base : Set M)}
    {B : DefSet (rawMixedSpace (M := M) n' r') (S.base : Set M)}
    (f : Map A B) (hf : Function.Bijective f) : vfDim Δ A = vfDim Δ B :=
  vfDim_eq_of_bijective Δ f hf

/-- The `VF`-dimension of a nonempty definable `A ⊆ VF^n × RV_∞^r` is the Krull dimension of
`VF[x_1, …, x_n] / I(A)`, the coordinate ring of the Zariski closure of `A_VF`
(both inequalities: `Section4.vfZariski_dimension_le`, `Section4.vfDim_le_vfZariski_dimension`). -/
theorem vfDim_eq_zariski (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    {n r : ℕ} (A : DefSet (rawMixedSpace (M := M) n r) (S.base : Set M))
    (hne : A.carrier.Nonempty) :
    (vfDim (rawRVSpace (M := M) 1) A : WithBot ℕ∞) =
      ringKrullDim (MvPolynomial (Fin n) (VFType (M := M)) ⧸ vfVanishingIdeal A) := by
  have hΔ := rawRVSpace_rvCoded (M := M) 1
  exact (vfDim_le_vfZariski_dimension hc S.uncountable.le S.saturated S.small _ hΔ A hne).antisymm
    (vfZariski_dimension_le hc S.saturated S.small _ hΔ A)

open Classical in
/-- The `VF`-dimension, with `dim ∅ = ⊥`, equals the Krull dimension of the coordinate ring
of the Zariski closure of the `VF` projection. -/
theorem vfDim_eq_zariski' (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    {n r : ℕ} (A : DefSet (rawMixedSpace (M := M) n r) (S.base : Set M)) :
    (if A.carrier.Nonempty then (vfDim (rawRVSpace (M := M) 1) A : WithBot ℕ∞) else ⊥) =
      ringKrullDim (MvPolynomial (Fin n) (VFType (M := M)) ⧸ vfVanishingIdeal A) := by
  classical
  by_cases hne : A.carrier.Nonempty
  · simpa only [ite_eq_left hne] using vfDim_eq_zariski hc S A hne
  · have htop : vfVanishingIdeal A = ⊤ := by
      apply top_unique
      intro p _
      exact (mem_vfVanishingIdeal_iff A p).mpr fun a => (hne ⟨a.val, a.property⟩).elim
    rw [ite_eq_right hne, htop, ringKrullDim_eq_bot_of_subsingleton]

/-- A definable bijection preserves the finiteness of all the fibres over the `VF` coordinates
(Yin, *Special transformations*, Lemma 4.13, with the characterization of RV-fibre dimension
zero, `Section4.rvFibreDim_eq_zero_iff_finite_fibres`). -/
theorem finite_rv_fibres_of_bijective (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {n r m s : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) (S.base : Set M)}
    {B : DefSet (rawMixedSpace (M := M) m s) (S.base : Set M)}
    (f : Map A B) (hf : Function.Bijective f)
    (hA : ∀ a, {t | (a, t) ∈ A.carrier}.Finite) :
    ∀ b, {t | (b, t) ∈ B.carrier}.Finite := by
  have hdim := @Paper.lemma_4_13 M _ _ (S.base : Set M) n r m s S.κ
    S.uncountable.le S.saturated S.model00 S.small
  rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical hc] at hdim
  exact (rvFibreDim_eq_zero_iff_finite_fibres B).mp
    ((hdim f hf).symm.trans ((rvFibreDim_eq_zero_iff_finite_fibres A).mpr hA))

open SpecialTransformations.Section8 (vfGraph vfObjectOfRaw)
open SpecialTransformations.Section9 (HasVFPartialAt)

local notation "VF" => VFType (M := M)

/-- The §2 VF-Jacobian input reads generic differentiability as the existence of continuous first
partial derivatives of a map VF^n → VF^m with S-definable graph off an S-definable set `B` of
VF-dimension < n for all n, with `dim ∅ = −∞` expressed by the disjunct `B = ∅`. For `n = 0`
the empty Jacobian is `1` and nothing is excluded. In positive arity the partial derivatives come
from `Section9.continuouslyPartiallyDifferentiable_ae` and give the VF-Jacobian via
`Section9.exists_totalMixedJacobianMap`. -/
theorem vf_jacobian_generic {n m : ℕ} {G : Type} [LinearOrderedCommGroupWithZero G]
    [Valued VF G] [CharZero VF] (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M)
    (hv : ∀ x y : VF, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (f : (Fin n → VF) → Fin m → VF) (hf : (S.base : Set M).Definable LRV (vfGraph f)) :
    ∃ B : Set (Fin n → M), ∃ hB : (S.base : Set M).Definable LRV B,
      (vfDim (rawRVSpace (M := M) 1) (vfObjectOfRaw hB) < n ∨ B = ∅) ∧
      ∀ (j : Fin n) (i : Fin m), ∃ d : (Fin n → VF) → VF,
        (∀ a, vfValues a ∉ B → HasVFPartialAt f a j i (d a)) ∧
        ContinuousOn d {a | vfValues a ∉ B} := by
  cases n with
  | zero => exact ⟨∅, Set.definable_empty, Or.inr rfl, fun j => j.elim0⟩
  | succ n =>
    obtain ⟨B, hB, hdim, hpartial⟩ :=
      SpecialTransformations.Section9.continuouslyPartiallyDifferentiable_ae
        hc S.uncountable.le S.saturated S.small (Nat.succ_pos n) hv f hf
    exact ⟨B, hB, Or.inl hdim, hpartial⟩

/-- **Input (§2, Definition 2.4(1))**: for a definable map `f : A → B` between definable sets
`A ⊆ VF^k × RV_∞^r` and `B ⊆ VF^k × RV_∞^s`, there are a definable function `j : A → VF` and a
definable subset `E ⊆ A` of `VF`-dimension `< k` (empty when `k = 0`) such that `j(p)` is the
`VF`-Jacobian of `f` (`HasMixedVFJacobianAt`) at every `p ∈ A \ E`. -/
theorem mixed_vf_jacobian_ae {k r s : ℕ} {G : Type} [LinearOrderedCommGroupWithZero G]
    [Valued VF G] [CharZero VF] (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M)
    (hv : ∀ x y : VF, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    {A : DefSet (rawMixedSpace (M := M) k r) (S.base : Set M)}
    {B : DefSet (rawMixedSpace (M := M) k s) (S.base : Set M)}
    (f : Map A B) :
    ∃ (j : Map A (DefSet.univ (rawVFSpace (M := M) 1) (S.base : Set M)))
      (E : DefSet (rawMixedSpace (M := M) k r) (S.base : Set M)),
      E.carrier ⊆ A.carrier ∧
      (vfDim (rawRVSpace (M := M) 1) E < k ∨ E.carrier = ∅) ∧
      ∀ p : A, p.val ∉ E.carrier →
        SpecialTransformations.Section9.HasMixedVFJacobianAt f p ((j p).val 0) := by
  obtain ⟨j, hj⟩ := SpecialTransformations.Section9.exists_totalMixedJacobianMap f
  cases k with
  | zero =>
    refine ⟨j, DefSet.empty (rawMixedSpace (M := M) 0 r) (S.base : Set M),
      Set.empty_subset _, Or.inr rfl, fun p _ => ?_⟩
    have hD : SpecialTransformations.Section9.HasMixedVFDerivativeAt f p 0 := by
      let F : (Fin 0 → VF) → Fin 0 → VF := fun _ => (f p).val.1
      refine ⟨F, ⟨1, fun x _ => ?_⟩, fun _ => ⟨1, fun x hx _ => (hx (funext fun i => i.elim0)).elim⟩⟩
      have hx : x = p.val.1 := funext fun i => i.elim0
      subst x
      exact ⟨p.property, rfl⟩
    have hj1 : (j p).val 0 = 1 :=
      (hj p 0 hD).trans Matrix.det_isEmpty
    rw [hj1]
    exact SpecialTransformations.Section9.hasMixedVFJacobianAt_zero_arity f p
  | succ k =>
    have hk : 0 < k + 1 := Nat.succ_pos k
    let P := rawMixedSpace (M := M) (k + 1) r
    let D : DefSet P (S.base : Set M) :=
      ⟨{x | ∃ p : A, p.val = x ∧
          ∃ L, SpecialTransformations.Section9.HasMixedVFDerivativeAt f p L},
        SpecialTransformations.Section9.mixedDifferentiabilityLocus_definable hk f⟩
    let E : DefSet P (S.base : Set M) := ⟨A.carrier \ D.carrier, A.definable.sdiff P D.definable⟩
    refine ⟨j, E, Set.sdiff_subset, Or.inl ?_, fun p hp => ?_⟩
    · apply SpecialTransformations.Section9.mixed_vfDim_lt_of_no_independent hc S.saturated S.small
        _ (rawRVSpace_rvCoded 1) hk E
      intro q hq
      let a : A := ⟨q.val, q.property.1⟩
      exact q.property.2 ⟨a, rfl,
        SpecialTransformations.Section9.mixedDifferentiableAt_of_independent
          hc S.uncountable.le S.saturated S.small hv f a hq⟩
    · have hpD : p.val ∈ D.carrier := by
        by_contra hnot
        exact hp ⟨p.property, hnot⟩
      obtain ⟨q, hq, L, hL⟩ := hpD
      have hqp : q = p := Subtype.ext hq
      subst q
      rw [hj p L hL]
      obtain ⟨F, hF, hDer⟩ := hL
      exact ⟨F, hF, hDer.hasJacobianAt⟩

/-- **Input (§2, Definition 2.4(1))**: the mixed VF-Jacobian theorem with the canonical
presentation valuation and VF characteristic zero supplied by the paper base. -/
theorem mixed_vf_jacobian_ae' {k r s : ℕ} (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M)
    {A : DefSet (rawMixedSpace (M := M) k r) (S.base : Set M)}
    {B : DefSet (rawMixedSpace (M := M) k s) (S.base : Set M)}
    (f : Map A B) :
    ∃ (j : Map A (DefSet.univ (rawVFSpace (M := M) 1) (S.base : Set M)))
      (E : DefSet (rawMixedSpace (M := M) k r) (S.base : Set M)),
      E.carrier ⊆ A.carrier ∧
      (vfDim (rawRVSpace (M := M) 1) E < k ∨ E.carrier = ∅) ∧
      ∀ p : A, p.val ∉ E.carrier →
        SpecialTransformations.Section9.HasMixedVFJacobianAt f p ((j p).val 0) := by
  let : Valued VF (Values.presentationType (M := M)) := Valued.mk' Values.presentationValuation
  have : CharZero VF := DiamondIntegral.Section6.vf_charZero_of_model00 S.model00
  exact mixed_vf_jacobian_ae hc S Values.presentation_compatible f

end SpecializingHK.PaperI.Section2
