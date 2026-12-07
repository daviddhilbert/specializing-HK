import SpecializingHK.PaperI.Section3.Henselian
import «section 3».VFDimensionComparison
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Paper I, §3: rational points of lifts and polydiscs (Lemma 3.3 (2), (3))

Over a henselian base `𝕄` (a `S : Section2.PaperBase M` with `IsHenselian S.base`):

* (2) for an object `𝐔 = (U, f, ω)` of `μRV[k]_𝕄`,
  `(𝕃𝐔)(𝕄) = ⋃_{u ∈ U(𝕄)} f(u)^♯(𝕄) × {u}`, and each `f(u)^♯(𝕄)` is a product of `k` infinite
  subsets of `VF(𝕄)`;
* (3) if `X ⊆ VF^k` is `𝕄`-definable with `dim_VF(X) < k` and `t ∈ RV(𝕄)^k` has no coordinate
  `∞`, then `t^♯(𝕄) ⊄ X`.

Sets `X ⊆ VF^k` are encoded as in Lemma 2.3, as `DefSet (rawMixedSpace k 0) 𝕄`, and `X` itself is
`Section2.projVF X.carrier`. `dim_VF` is diamond-integral's `DiamondIntegral.Section2.vfDimension`
(`WithBot ℕ`, with `dim_VF(∅) = ⊥ = −∞`), which needs the topology of a Mathlib valuation on `VF`
compatible with the language (`hv`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section4 (rawMixedSpace rawRVSpace)
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section3

open Section2
open DiamondIntegral.Section2 (VF RVInfinity Mixed rvZero)

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))

/-! ## Lemma 3.3 (2) -/

/-- **Lemma 3.3 (2)**, the trace of a lift: `(𝕃𝐔)(𝕄) = ⋃_{u ∈ U(𝕄)} f(u)^♯(𝕄) × {u}`. -/
theorem lift_trace (S : PaperBase M) {k : ℕ}
    (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k) :
    trace (gammaGroundMeasuredObjectLift U).domain.carrier (S.base : Set M) =
      ⋃ (u : U.underlying.domain) (_ : u.val ∈ rvTrace U.underlying.domain.carrier (S.base : Set M)),
        vfTrace (rvSharp {(U.underlying.volume u).val}) (S.base : Set M) ×ˢ {u.val} := by
  refine Set.ext fun p => ?_
  simp only [trace, gammaGroundMeasuredObjectLift, Set.mem_ofPred_eq,
    Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, vfTrace, rvTrace, rvSharp]
  constructor
  · rintro ⟨⟨u, hu, hvol⟩, hp1, hp2⟩
    refine ⟨u, ⟨u.property, fun j => hu ▸ hp2 j⟩, ⟨hvol.symm, hp1⟩, hu.symm⟩
  · rintro ⟨u, ⟨_, hu2⟩, ⟨hvol, hp1⟩, hp2⟩
    refine ⟨⟨u, hp2.symm, hvol.symm⟩, hp1, fun j => hp2.symm ▸ hu2 j⟩

private theorem exists_vf_lt_one {N : LRV.Substructure M} (hN : IsHenselian N) :
    ∃ y : VF M, y.val ∈ N ∧ y ≠ 0 ∧ ambientValuation y < 1 := by
  obtain ⟨x, hx, hx0, hxv⟩ := hN.nontrivial
  rcases lt_or_gt_of_ne hxv with hlt | hgt
  · exact ⟨x, hx, hx0, hlt⟩
  · refine ⟨x⁻¹, hN.isField x hx, inv_ne_zero hx0, ?_⟩
    rw [map_inv₀]
    have hxv0 : ambientValuation x ≠ 0 := (Valuation.ne_zero_iff ambientValuation).mpr hx0
    calc (ambientValuation x)⁻¹ = (ambientValuation x)⁻¹ * 1 := (mul_one _).symm
      _ < (ambientValuation x)⁻¹ * ambientValuation x :=
        mul_lt_mul_of_pos_left hgt (zero_lt_iff.mpr (inv_ne_zero hxv0))
      _ = 1 := inv_mul_cancel₀ hxv0

private theorem rv_fibre_trace_infinite {N : LRV.Substructure M} (hN : IsHenselian N)
    (s : RVInfinity M) (hs : s.val ∈ N) (hs0 : s ≠ rvZero M) :
    {x : VF M | DiamondIntegral.Section2.rv M x = s ∧ x.val ∈ N}.Infinite := by
  obtain ⟨a, ha, haVF, hrv⟩ := hN.vfGenerated s.val hs s.property
  let c : VF M := ⟨a, haVF⟩
  have hcmem : c.val ∈ N := ha
  have hcrv : DiamondIntegral.Section2.rv M c = s := Subtype.ext hrv
  have hc0 : c ≠ 0 := fun h0 => hs0 (hcrv.symm.trans (by rw [h0, DiamondIntegral.Section2.rv_zero]))
  obtain ⟨y, hymem, hy0, hylt⟩ := exists_vf_lt_one hN
  let v := ambientValuation (M := M)
  let hv := Values.presentation_compatible (M := M)
  have hanti : StrictAnti (fun j : ℕ => v y ^ j) := by
    refine strictAnti_nat_of_succ_lt fun j => ?_
    have hjpos : 0 < v y ^ j :=
      zero_lt_iff.mpr (pow_ne_zero j ((Valuation.ne_zero_iff v).mpr hy0))
    calc v y ^ (j + 1) = v y ^ j * v y := pow_succ (v y) j
      _ < v y ^ j * 1 := mul_lt_mul_of_pos_left hylt hjpos
      _ = v y ^ j := mul_one _
  let f : ℕ → VF M := fun n => c * (1 + y ^ (n + 1))
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have h1 : 1 + y ^ (m + 1) = 1 + y ^ (n + 1) := mul_left_cancel₀ hc0 hmn
    have h2 : y ^ (m + 1) = y ^ (n + 1) := add_left_cancel h1
    have h3 : v y ^ (m + 1) = v y ^ (n + 1) := by rw [← map_pow, ← map_pow, h2]
    exact Nat.succ.inj (hanti.injective h3)
  have hf_mem : ∀ n, f n ∈ {x : VF M | DiamondIntegral.Section2.rv M x = s ∧ x.val ∈ N} := by
    intro n
    have hpow_lt : v y ^ (n + 1) < 1 := by simpa only [pow_zero] using hanti (Nat.succ_pos n)
    have hlt : v (c - f n) < v c := by
      have hsub : c - f n = -(c * y ^ (n + 1)) := by dsimp [f]; ring
      rw [hsub, Valuation.map_neg, map_mul, map_pow]
      have hcpos : 0 < v c := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hc0)
      calc v c * v y ^ (n + 1) < v c * 1 := mul_lt_mul_of_pos_left hpow_lt hcpos
        _ = v c := mul_one _
    have hf0 : f n ≠ 0 := by
      intro h0
      rw [h0, sub_zero] at hlt
      exact lt_irrefl _ hlt
    refine ⟨?_, ?_⟩
    · rw [← hcrv]
      exact ((CanonicalRV.same_fibers v hv c (f n)).mp ((_root_.RVCalc.rv_eq_iff hc0 hf0).mpr hlt)).symm
    · let K := vfSubfield N hN.isField
      have hcK : c ∈ K := (mem_vfSubfield hN.isField c).mpr hcmem
      have hyK : y ∈ K := (mem_vfSubfield hN.isField y).mpr hymem
      exact (mem_vfSubfield hN.isField (f n)).mp
        (K.mul_mem hcK (K.add_mem K.one_mem (K.pow_mem hyK (n + 1))))
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

include hc in
/-- **Lemma 3.3 (2)**: over a henselian base, for `t ∈ RV(𝕄)^k` with no coordinate `∞`, the set
`t^♯(𝕄)` is a product of `k` infinite subsets of `VF(𝕄)`. -/
theorem rvSharp_trace_eq_pi (S : PaperBase M) (hS : IsHenselian S.base) {k : ℕ}
    (t : Fin k → RVInfinity M) (ht : ∀ i, (t i).val ∈ S.base) (hne : ∀ i, t i ≠ rvZero M) :
    ∃ D : Fin k → Set (VF M), (∀ i, (D i).Infinite ∧ ∀ x ∈ D i, x.val ∈ S.base) ∧
      vfTrace (rvSharp {t}) (S.base : Set M) = Set.univ.pi D := by
  let _ := hc
  refine ⟨fun i => {x : VF M | DiamondIntegral.Section2.rv M x = t i ∧ x.val ∈ S.base}, ?_, ?_⟩
  · intro i
    exact ⟨rv_fibre_trace_infinite hS (t i) (ht i) (hne i), fun _ hx => hx.2⟩
  · refine Set.ext fun a => ?_
    simp [vfTrace, rvSharp, DiamondIntegral.Section2.tupleRV, funext_iff, forall_and]

include hc in
/-- **Lemma 3.3 (2)**: for an object `𝐔 = (U, f, ω)` of `μRV[k]` over a henselian base and
`u ∈ U(𝕄)`, the set `f(u)^♯(𝕄)` is a product of `k` infinite subsets of `VF(𝕄)`. -/
theorem lift_fibre_trace_eq_pi (S : PaperBase M) (hS : IsHenselian S.base) {k : ℕ}
    (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k) (u : U.underlying.domain)
    (hu : u.val ∈ rvTrace U.underlying.domain.carrier (S.base : Set M)) :
    ∃ D : Fin k → Set (VF M), (∀ i, (D i).Infinite ∧ ∀ x ∈ D i, x.val ∈ S.base) ∧
      vfTrace (rvSharp {(U.underlying.volume u).val}) (S.base : Set M) = Set.univ.pi D := by
  have hvol := groundRVMap_mem_rvTrace hc S hS U.underlying.volume u hu
  exact rvSharp_trace_eq_pi hc S hS (U.underlying.volume u).val hvol.2
    (fun i hi => U.underlying.nonzero u i (congrArg Subtype.val hi))

/-! ## Lemma 3.3 (3) -/

section Dimension

variable [CharZero (VF M)]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include hc hv in
/-- **Lemma 3.3 (3).** Over a henselian base `𝕄`, if `X ⊆ VF^k` is `𝕄`-definable with
`dim_VF(X) < k` and `t ∈ RV(𝕄)^k` has no coordinate `∞`, then `t^♯(𝕄) ⊄ X`. -/
theorem rvSharp_trace_not_subset (S : PaperBase M) (hS : IsHenselian S.base) {k : ℕ}
    (X : DefSet (rawMixedSpace (M := M) k 0) (S.base : Set M))
    (hX : DiamondIntegral.Section2.vfDimension X.carrier < (k : WithBot ℕ))
    (t : Fin k → RVInfinity M) (ht : ∀ i, (t i).val ∈ S.base) (hne : ∀ i, t i ≠ rvZero M) :
    ¬ vfTrace (rvSharp {t}) (S.base : Set M) ⊆ projVF X.carrier := by
  let _ := (inferInstance : CharZero (VF M))
  have hdim : SpecialTransformations.Section4.vfDim (rawRVSpace (M := M) 1) X < k ∨ X.carrier = ∅ := by
    by_cases hneX : X.carrier.Nonempty
    · left
      rw [vfDimension_eq_companion hc S.saturated S.small hv X hneX] at hX
      exact WithBot.coe_lt_coe.mp hX
    · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp hneX)
  obtain ⟨P, hP0, _, hPvanish⟩ := exists_polynomial_vanishing hc S X hdim
  obtain ⟨D, hD, hDeq⟩ := rvSharp_trace_eq_pi hc S hS t ht hne
  intro hsub
  rw [hDeq] at hsub
  have hF : ∀ i : Fin k, ∃ F : Finset (VF M), (F : Set (VF M)) ⊆ D i ∧ F.card = P.degreeOf i + 1 :=
    fun i => (hD i).1.exists_subset_card_eq (P.degreeOf i + 1)
  choose F hFsub hFcard using hF
  apply hP0
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P F
    (fun i => by rw [hFcard i]; exact Nat.lt_succ_self _) ?_
  intro a ha
  have haD : a ∈ Set.univ.pi D := fun i _ => hFsub i (ha i)
  obtain ⟨p, hp, rfl⟩ := hsub haD
  exact hPvanish ⟨p, hp⟩

end Dimension

end SpecializingHK.PaperI.Section3
