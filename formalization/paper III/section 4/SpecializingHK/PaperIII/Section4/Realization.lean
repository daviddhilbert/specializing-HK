import SpecializingHK.PaperIII.Section4.EvZ
import SpecializingHK.PaperIII.Section4.RealizationAux
import SpecializingHK.PaperIII.Section3.Basic

/-!
# Paper III, Section 4: the realization `μ_K` (Theorem 4.5)

By Theorem I.5.6 over the base `K`, the lift `𝕃` induces an isomorphism
`K μRV^db[*]_K / J_var → K μVF^⋄[*]_K` of graded rings. Twisting `ev^ℤ` by `𝕃^{-n/2}` in degree `n`
is compatible with products, and the twisted map vanishes on `J_var` (Lemma 4.4, the generators are
homogeneous), so it descends to a ring homomorphism

  `μ_K : K μVF^⋄[*]_K → 𝐊_k`,   `μ_K([𝕃𝐔]) = 𝕃^{-n/2} ev^ℤ(𝐔)`,

unique since `𝕃` is surjective (`theorem_4_5`). It sends `u = 𝐜_0 𝐨_0` to `1`, so it extends uniquely
to `KRC_K = K^⋄_K / (u - 1)` (Fourier-ACVF's presentation of the zeroth graded piece of
`K^⋄[√u][√u⁻¹]`, paper III §3) with `√u ↦ 1` (`muKRC`).

`K μVF^⋄[*]_K` appears in two presentations: diamond-integral's `Theorem726.KVF` (where Theorem I.5.6
is stated) and Fourier-ACVF's `Bounded.KD` (the ring `K^⋄` of paper III §3); `Bounded.toKVF` maps
the second to the first, class to class. `μ_K` is defined on both.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section4 DiamondIntegral.Section4.RVBoundedCharts
open DiamondIntegral.Section6 DiamondIntegral.Section7
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section5
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- `K μVF^⋄[*]_K` in diamond-integral's presentation (with the model's valuation). -/
abbrev KVFK : Type :=
  Theorem726.KVF (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
    modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma

/-- `K^⋄_K = K μVF^⋄[*]_K` in Fourier-ACVF's presentation (paper III §3's `K^⋄`). -/
abbrev KDK : Type := SpecializingHK.PaperIII.Section3.KD L.hc (L.S.base : Set M)

/-- `KRC_K`. -/
abbrev KRCK : Type := SpecializingHK.PaperIII.Section3.KRC L.hc (L.S.base : Set M)

/-- `𝕃^{-n/2} ev^ℤ`, as an invariant of bounded charts. -/
def evZTwInvariant : RVBoundedRing.Invariant L.baseRV (KVarPt k) where
  value := fun n a => KL _ false (-(n : ℚ) / 2) * L.evZ a
  unit := by
    have h0 : -((0 : ℕ) : ℚ) / 2 = 0 := by norm_num
    have hu : L.evZ (RVBoundedRing.unit L.baseRV) = 1 := L.evZInvariant.unit
    rw [h0, KL_zero (k := k), hu, mul_one]
  product := fun m n a b => by
    have hq : -((n + m : ℕ) : ℚ) / 2 = (-(m : ℚ) / 2) + (-(n : ℚ) / 2) := by
      push_cast
      ring
    have hp : L.evZ (RVBoundedCharts.product a b) = L.evZ a * L.evZ b :=
      L.evZInvariant.product m n a b
    rw [hq, KL, KR.L_add, hp]
    ring
  iso := fun n a b F => by
    have hi : L.evZ a = L.evZ b := L.evZInvariant.iso n a b F
    rw [hi]
  empty := fun n a ha => by
    have he : L.evZ a = 0 := L.evZInvariant.empty n a ha
    rw [he, mul_zero]
  scissor := fun n a b c d h => by
    have hs : L.evZ c + L.evZ d = L.evZ a + L.evZ b := L.evZInvariant.scissor n a b c d h
    rw [← mul_add, ← mul_add, hs]

/-- The twisted realization `[𝐔] ↦ 𝕃^{-n/2} ev^ℤ(𝐔)` on `K μRV^db[*]_K`. -/
def evZTw : RVBoundedRing.Ring L.baseRV →+* KVarPt k :=
  RVBoundedRing.lift L.baseRV L.evZTwInvariant

/-- The twisted realization vanishes on `J_var` (Lemma 4.4). -/
theorem evZTw_jvar :
    RelativeAnnularGenerators.manuscriptIdeal L.baseRV ≤ RingHom.ker L.evZTw := by
  apply Ideal.span_le.mpr
  rintro x ⟨n, D, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, RelativeAnnularGenerators.AnnularDatum.generator,
    map_sub, evZTw, RVBoundedRing.lift_objectClass, RVBoundedRing.lift_objectClass]
  change KL _ false (-((1 + n : ℕ) : ℚ) / 2) * L.evZ D.annularObject -
      KL _ false (-((1 + n : ℕ) : ℚ) / 2) * L.evZ D.source = 0
  have hgen := L.evZRing_generator D
  rw [RelativeAnnularGenerators.AnnularDatum.generator, map_sub,
    L.evZRing_objectClass, L.evZRing_objectClass] at hgen
  rw [← mul_sub, hgen, mul_zero]

/-- **`μ_K : K μVF^⋄[*]_K → 𝐊_k`** (Theorem 4.5), on diamond-integral's presentation. -/
def muKVF : L.KVFK →+* KVarPt k :=
  (Ideal.Quotient.lift (RelativeAnnularGenerators.manuscriptIdeal L.baseRV) L.evZTw
    (fun _ hx => L.evZTw_jvar hx)).comp
    (diamondIntegral L.hc modelValued_compatible L.S).toRingHom

/-- **Theorem 4.5.** `μ_K` is the unique ring homomorphism with
`μ_K([𝕃𝐔]) = 𝕃^{-n/2} ev^ℤ(𝐔)` for every object `𝐔` of `μRV^db[n]` over `K`. -/
theorem theorem_4_5 :
    (∀ (n : ℕ) (a : BoundedChart L.baseRV n),
      L.muKVF (diamondLiftRing L.hc modelValued_compatible L.S
        (RVBoundedRing.objectClass a)) = KL _ false (-(n : ℚ) / 2) * L.evZ a) ∧
    ∀ f : L.KVFK →+* KVarPt k, (∀ (n : ℕ) (a : BoundedChart L.baseRV n),
      f (diamondLiftRing L.hc modelValued_compatible L.S (RVBoundedRing.objectClass a)) =
        KL _ false (-(n : ℚ) / 2) * L.evZ a) → f = L.muKVF := by
  have hval : ∀ (n : ℕ) (a : BoundedChart L.baseRV n),
      L.muKVF (diamondLiftRing L.hc modelValued_compatible L.S
        (RVBoundedRing.objectClass a)) = KL _ false (-(n : ℚ) / 2) * L.evZ a := by
    intro n a
    rw [muKVF, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      ← diamondIntegral_symm_mk L.hc modelValued_compatible L.S,
      RingEquiv.apply_symm_apply, Ideal.Quotient.lift_mk]
    exact RVBoundedRing.lift_objectClass L.baseRV L.evZTwInvariant a
  refine ⟨hval, fun f hf => ?_⟩
  have hcomp :
      f.comp (diamondLiftRing L.hc modelValued_compatible L.S) =
        L.muKVF.comp (diamondLiftRing L.hc modelValued_compatible L.S) := by
    apply Ideal.Quotient.ringHom_ext
    apply FreeCommRing.hom_ext
    rintro ⟨n, a⟩
    exact (hf n a).trans (hval n a).symm
  apply RingHom.ext
  intro y
  obtain ⟨x, rfl⟩ := (theorem_5_6 L.hc modelValued_compatible L.S).2.1 y
  exact RingHom.congr_fun hcomp x

/-- `μ_K` on Fourier-ACVF's presentation `K^⋄_K` (through `Bounded.toKVF`). -/
def muK : L.KDK →+* KVarPt k :=
  L.muKVF.comp (Bounded.toKVF (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
    modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma)

/-- **Theorem 4.5, `μ_K(𝐜_0 𝐨_0) = 1`.** -/
theorem muK_u : L.muK (Bounded.uD L.hc (ModelValueGroup M) (L.S.base : Set M)) = 1 := by
  have hmu_lift : ∀ {n : ℕ} (a : BoundedChart L.baseRV n),
      L.muK (Bounded.cls L.hc (diamondLiftObject L.hc modelValued_compatible L.S a)) =
        KL _ false (-(n : ℚ) / 2) * L.evZ a := by
    intro n a
    rw [muK, RingHom.comp_apply, Bounded.toKVF_cls]
    have hlift : DiamondRing.ringClass (ModelValueGroup M) L.hc
          (diamondUnit L.hc modelValued_compatible L.S)
          (diamondLiftObject L.hc modelValued_compatible L.S a) =
        diamondLiftRing L.hc modelValued_compatible L.S (RVBoundedRing.objectClass a) := by
      rw [← DiamondRing.degreeHom_vfClass]
      exact ((theorem_5_6 L.hc modelValued_compatible L.S).2.2.1 a).symm
    rw [hlift]
    exact L.theorem_4_5.1 n a
  have ho0 : L.muK (Bounded.o0 L.hc (ModelValueGroup M) (L.S.base : Set M)) =
      KL _ false (-1 / 2) := by
    rw [Bounded.o0, Bounded.oD, Bounded.cls,
      DiamondRing.ringClass_iso _ L.hc _
        (Bounded.openDisc_iso_point (ModelValueGroup M) L.S.model00 L.hc
          L.S.uncountable L.S.saturated modelValued_compatible L.S.base L.S.small
          L.S.nontrivialDefinableGamma)]
    change L.muK (Bounded.cls L.hc
        (diamondLiftObject L.hc modelValued_compatible L.S
          (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)))) = _
    have h := hmu_lift (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base))
    rw [L.evZ_pointRES, mul_one, Nat.cast_one] at h
    exact h
  have ha0 : L.muK (Bounded.a0 L.hc (ModelValueGroup M) (L.S.base : Set M)) =
      KL _ false (-1 / 2) * (KL _ false 1 - 1) := by
    rw [Bounded.a0, Bounded.aD, Bounded.cls,
      DiamondRing.ringClass_iso _ L.hc _
        (Bounded.sphere_iso_torus (ModelValueGroup M) L.S.model00 L.hc
          L.S.uncountable L.S.saturated modelValued_compatible L.S.base L.S.small
          L.S.nontrivialDefinableGamma)]
    change L.muK (Bounded.cls L.hc
        (diamondLiftObject L.hc modelValued_compatible L.S
          (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)))) = _
    have h := hmu_lift (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base))
    rw [L.evZ_torusRES, Nat.cast_one] at h
    exact h
  have hc0 : L.muK (Bounded.c0 L.hc (ModelValueGroup M) (L.S.base : Set M)) =
      KL _ false (1 / 2) := by
    rw [Bounded.c0_eq, map_add, ho0, ha0]
    have hsum : KL (ConsSet.pt k) false (-1 / 2) +
        KL (ConsSet.pt k) false (-1 / 2) * (KL (ConsSet.pt k) false 1 - 1) =
        KL (ConsSet.pt k) false (-1 / 2) * KL (ConsSet.pt k) false 1 := by ring
    rw [hsum, KL, ← KR.L_add]
    norm_num
  rw [Bounded.uD, map_mul, hc0, ho0, KL, ← KR.L_add]
  have h0 : (1 / 2 : ℚ) + -1 / 2 = 0 := by norm_num
  rw [h0]
  exact KL_zero (k := k)

/-- **`μ_K : KRC_K → 𝐊_k`**, the extension with `√(𝐜_0 𝐨_0) ↦ 1`. -/
def muKRC : L.KRCK →+* KVarPt k :=
  Bounded.Dehom.lift _ L.muK L.muK_u

/-- **Theorem 4.5, the extension to `KRC_K` is unique.** -/
theorem muKRC_unique (g : L.KRCK →+* KVarPt k)
    (hg : ∀ x : L.KDK, g (Ideal.Quotient.mk _ x) = L.muK x) : g = L.muKRC :=
  Ideal.Quotient.ringHom_ext (RingHom.ext hg)

end LaurentSetting

end SpecializingHK.PaperIII.Section4
