import SpecializingHK.PaperI.Section3.Polydiscs
import Section4.VFRealFibres

/-!
# Paper I, §3: lifts of objects without rational points (the key step of Proposition 3.5)

Over a henselian base `𝕄`: if an object `𝐙` of `μVF[k]` has empty trace `Z(𝕄) = ∅` and
`𝐙 ≅ 𝕃𝐘` in `μVF[k]`, with `𝐘 = (Y, g, σ)`, then `Y(𝕄) = ∅`.

The paper's argument: an isomorphism is an essential bijection `F` defined outside definable
sets `Z₁ ⊆ Z`, `E₁ ⊆ 𝕃𝐘` of VF-dimension `< k`. If `u ∈ Y(𝕄)`, Lemma 3.3 (3), applied to the fibre
of `E₁` over `u`, gives `x ∈ g(u)^♯(𝕄)` with `(x, u) ∉ E₁`, and then `F⁻¹(x, u)` is a point of
`Z(𝕄)` by Fact 3.2. In degree `0` the isomorphism is a genuine bijection and `x` is the empty tuple.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section4 (rawMixedSpace rawRVSpace rawVFSpace fixedRVFibre rvValues)
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section3

open Section2
open DiamondIntegral.Section2 (VF RVInfinity Mixed rvZero vfDimension vfFibre)

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable [CharZero (DiamondIntegral.Section2.VF M)]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
variable (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- Fix a tuple of RV parameters in the base and present the fibre with zero RV coordinates. -/
private def fixedRVFibreAsMixed {B : Set M} {n r : ℕ}
    (A : DefSet (rawMixedSpace (M := M) n r) B)
    (u : Fin r → RVInfinity M) (hu : ∀ i, (u i).val ∈ B) :
    DefSet (rawMixedSpace (M := M) n 0) B where
  carrier := {p | (p.1, u) ∈ A.carrier}
  definable := by
    have hparams : B ∪ Set.range (rvValues u) ⊆ B := by
      rintro _ (hb | ⟨i, rfl⟩)
      · exact hb
      · exact hu i
    have h := (fixedRVFibre A u).definable.mono (rawVFSpace n) hparams
    let p := universalProductFst (rawVFSpace (M := M) n) (rawRVSpace 0) B
    have hcarrier : {q : (rawMixedSpace (M := M) n 0).Carrier | (q.1, u) ∈ A.carrier} =
        {q | ∃ a : DefSet.univ (rawMixedSpace n 0) B,
          a.val = q ∧ (a.val.1, u) ∈ A.carrier} := by
      ext q
      constructor
      · intro hq
        exact ⟨⟨q, Set.mem_univ _⟩, rfl, hq⟩
      · rintro ⟨a, rfl, ha⟩
        exact ha
    rw [hcarrier]
    exact p.definable_preimage h

/-- A fixed RV fibre of a set of dimension less than its VF arity still has smaller dimension. -/
private theorem fixedRVFibreAsMixed_small {B : Set M} {n r : ℕ}
    (A : DefSet (rawMixedSpace (M := M) n r) B)
    (u : Fin r → RVInfinity M) (hu : ∀ i, (u i).val ∈ B)
    (hA : vfDimension A.carrier < (n : WithBot ℕ)) :
    vfDimension (fixedRVFibreAsMixed A u hu).carrier < (n : WithBot ℕ) := by
  apply lt_of_le_of_ne (vf_dimension_le_arity _)
  intro hfull
  obtain ⟨v, hv⟩ := (DiamondIntegral.Section2.vfDimension_eq_full_iff _).mp hfull
  have hfibre : vfFibre (fixedRVFibreAsMixed A u hu).carrier v = vfFibre A.carrier u := rfl
  rw [hfibre] at hv
  exact hA.ne ((DiamondIntegral.Section2.vfDimension_eq_full_iff _).mpr ⟨u, hv⟩)

/-- **Proof of Proposition 3.5**, key step: over a henselian base, if `𝐙 ≅ 𝕃𝐘` in `μVF[k]` and
`Z(𝕄) = ∅`, then `Y(𝕄) = ∅`. -/
theorem rvTrace_eq_empty_of_hom (S : PaperBase M) (hS : IsHenselian S.base) {k : ℕ}
    (Z : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k)
    (Y : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k)
    (F : GammaGroundMeasuredVFHom S.toGammaGroundContext.uncountable.le
      S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv Z
      (gammaGroundMeasuredObjectLift Y))
    (hZ : trace Z.domain.carrier (S.base : Set M) = ∅) :
    rvTrace Y.underlying.domain.carrier (S.base : Set M) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  let u : Y.underlying.domain := ⟨t, ht.1⟩
  have hu : u.val ∈ rvTrace Y.underlying.domain.carrier (S.base : Set M) := ht
  have liftPoint (x : Fin k → VF M)
      (hx : x ∈ vfTrace (rvSharp {(Y.underlying.volume u).val}) (S.base : Set M)) :
      (x, u.val) ∈ trace (gammaGroundMeasuredObjectLift Y).domain.carrier (S.base : Set M) := by
    rw [lift_trace hc S Y]
    exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, hx, rfl⟩⟩
  cases k with
  | zero =>
    change GammaGroundZeroMeasuredVFHom Z (gammaGroundMeasuredObjectLift Y) at F
    obtain ⟨D, _, hD⟩ := lift_fibre_trace_eq_pi hc S hS Y u hu
    let x : Fin 0 → VF M := Fin.elim0
    have hx : x ∈ vfTrace (rvSharp {(Y.underlying.volume u).val}) (S.base : Set M) := by
      rw [hD]
      exact Set.mem_pi.mpr (fun i _ => i.elim0)
    have hp := liftPoint x hx
    have hz := groundMap_mem_trace hc S hS F.bijection.symm.map ⟨(x, u.val), hp.1⟩ hp
    simp only [hZ, Set.mem_empty_iff_false] at hz
  | succ k =>
    change GammaGroundMeasuredVFGerm S.toGammaGroundContext.uncountable.le
      S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv (Nat.zero_lt_succ k)
      Z (gammaGroundMeasuredObjectLift Y) at F
    obtain ⟨f, _⟩ := F.property
    let E := (gammaGroundMeasuredObjectLift Y).domain.sdiff f.val.target
    let X := fixedRVFibreAsMixed (realDomain S E) u.val hu.2
    have hX : vfDimension X.carrier < ((k + 1 : ℕ) : WithBot ℕ) :=
      fixedRVFibreAsMixed_small (realDomain S E) u.val hu.2 f.val.target_small
    have hvol := groundRVMap_mem_rvTrace hc S hS Y.underlying.volume u hu
    have hnz (i : Fin (k + 1)) : (Y.underlying.volume u).val i ≠ rvZero M :=
      fun he => Y.underlying.nonzero u i (congrArg Subtype.val he)
    obtain ⟨x, hx, hxX⟩ := Set.not_subset.mp
      (rvSharp_trace_not_subset hc hv S hS X hX (Y.underlying.volume u).val hvol.2 hnz)
    have hp := liftPoint x hx
    have htarget : (x, u.val) ∈ f.val.target.carrier := by
      by_contra hmiss
      exact hxX ⟨(x, Fin.elim0), ⟨hp.1, hmiss⟩, rfl⟩
    have hpre := groundMap_mem_trace hc S hS (f.val.map.inverse f.val.bijective)
      ⟨(x, u.val), htarget⟩ ⟨htarget, hp.2⟩
    have hz : _ ∈ trace Z.domain.carrier (S.base : Set M) :=
      ⟨f.val.source_subset hpre.1, hpre.2⟩
    simp only [hZ, Set.mem_empty_iff_false] at hz

end SpecializingHK.PaperI.Section3
