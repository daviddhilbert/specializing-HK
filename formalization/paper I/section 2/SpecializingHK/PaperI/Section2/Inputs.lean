import SpecializingHK.PaperI.Section2.Setting
import Section4.VFCategories
import Section4.ZariskiDimensionUpper
import Section4.ZariskiDimensionLower
import Section4.RVFibreInvariance
import Section4.RVFibreDimension
import Section8.GammaRadiusBase
import Section9.PartialDerivativesAE
import Section9.MixedJacobianValue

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

end SpecializingHK.PaperI.Section2
