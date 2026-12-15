import SpecializingHK.PaperIII.Section4.BaseChangeKAux1
import SpecializingHK.PaperIII.Section4.Values
import SpecializingHK.PaperIII.Section4.CoefficientLoci

/-!
# Auxiliary lemmas for `BaseChangeK.lean` (Part 2: Laurent settings, charts, and `resClass`)

This file bridges algebraic-geometric base change (`BaseChangeKAux1`) with the Laurent-series
realization (`Values`, `CoefficientLoci`, `EvZ`, `Realization`):

* `affBaseChange_tuplePoint`: base change of affine spaces is compatible with `𝕂`-points
  `tuplePoint` along a scalar tower `k ⊆ k' ⊆ 𝕂`.
* `LaurentSetting.baseChangeAdd_resClass`: for a residue field extension `E : L.Ext k'`, the
  base change of the class `[Y]` over `k` of a `K`-definable residue set `Y ⊆ 𝕂^m` is its class
  over `k'`.
* `extChart`, `extBoundedChart`, and `LaurentSetting.extObj_diamondLiftObject`: a bounded `RV`
  chart over `K` is a bounded `RV` chart over `K_{k'}`, and its diamond lift is the base change
  `Bounded.extObj` of the lift over `K`.
* `LaurentSetting.Ext.evSet_extBoundedChart`, `LaurentSetting.Ext.evClass_extBoundedChart`: the
  residue sets `U_{γ,w}` are unchanged and their classes over `k'` are the base changes of their
  classes over `k`.
* `LaurentSetting.ratValue_neg_half_eq_neg_one`: for `s^2 = t`, `-v(t)/2 = -v(s)` in `Γ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open DiamondIntegral.Section4 DiamondIntegral.Section4.RVMeasuredCharts
open DiamondIntegral.Section4.RVBoundedCharts
open DiamondIntegral.Section6 DiamondIntegral.Section7
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section5
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

/-! ### Compatibility of `affBaseChange` with `tuplePoint` -/

/-- Base change `𝔸^m_{k'} → 𝔸^m_k` sends the `𝕂`-point `tuplePoint (k := k') v` to
`tuplePoint (k := k) v` in a scalar tower `k → k' → 𝕂`. -/
theorem affBaseChange_tuplePoint {k k' 𝕂 : Type} [Field k] [Field k'] [Field 𝕂]
    [Algebra k k'] [Algebra k 𝕂] [Algebra k' 𝕂] [IsScalarTower k k' 𝕂]
    (m : ℕ) (v : Fin m → 𝕂) :
    affBaseChange (k := k) k' m (tuplePoint (k := k') v) = tuplePoint (k := k) v := by
  apply PrimeSpectrum.ext
  ext p
  change (MvPolynomial.aeval (R := k') v) (MvPolynomial.map (algebraMap k k') p) = 0 ↔
    (MvPolynomial.aeval (R := k) v) p = 0
  have hcomp : (MvPolynomial.aeval (R := k') v).toRingHom.comp
      (MvPolynomial.map (algebraMap k k')) = (MvPolynomial.aeval (R := k) v).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [IsScalarTower.algebraMap_apply k k' 𝕂]
    · intro i
      simp
  have h := RingHom.congr_fun hcomp p
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [h]

/-! ### Base change of bounded `RV` charts -/

section ChartBaseChange

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Monotonicity of `DefinableOverBase` with empty `Γ`-parameters under inclusion of real bases. -/
theorem definableOverBase_mono_real {S T : Set M} (hST : S ⊆ T) {n : ℕ}
    {sn : Fin n → SortTag} {A : Set (Fin n → M)}
    (hA : DefinableOverBase (⟨S, ∅⟩ : Base (M := M)) sn A) :
    DefinableOverBase (⟨T, ∅⟩ : Base (M := M)) sn A := by
  obtain ⟨k, γ, hγ, R, hR⟩ := hA
  have hRdef : @Set.Definable M S LRV (CanonicalStructure.normalize (M := M)) _
      {z | (z ∘ Sum.inl, z ∘ Sum.inr) ∈ R.carrier} := R.definable
  have hdef : @Set.Definable M T LRV (CanonicalStructure.normalize (M := M)) _
      {z | (z ∘ Sum.inl, z ∘ Sum.inr) ∈ R.carrier} := by
    let _ : LRV.Structure M := CanonicalStructure.normalize (M := M)
    exact Set.Definable.mono hRdef hST
  exact ⟨k, γ, hγ, ⟨R.carrier, hdef, R.proper, R.invariant⟩, hR⟩

/-- Base change of a measured `RV` chart along an inclusion of real parameter bases. -/
def extChart {S T : Set M} (hST : S ⊆ T) {k : ℕ}
    (a : Chart (⟨S, ∅⟩ : Base (M := M)) k) : Chart (⟨T, ∅⟩ : Base (M := M)) k where
  arity := a.arity
  domain := a.domain
  domain_definable := definableOverBase_mono_real hST a.domain_definable
  coordinate := a.coordinate
  coordinate_definable := definableOverBase_mono_real hST a.coordinate_definable
  coordinate_proper := a.coordinate_proper
  finite_fibres := a.finite_fibres
  volume := a.volume
  volume_definable := definableOverBase_mono_real hST a.volume_definable

/-- Base change of a bounded `RV` chart along an inclusion of real parameter bases. -/
def extBoundedChart {S T : Set M} (hST : S ⊆ T) {k : ℕ}
    (a : BoundedChart (⟨S, ∅⟩ : Base (M := M)) k) : BoundedChart (⟨T, ∅⟩ : Base (M := M)) k where
  toChart := extChart hST a.toChart
  domain_bounded := a.domain_bounded

end ChartBaseChange

/-! ### Laurent-setting base change lemmas -/

section LaurentBaseChange

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- Base change of `K_0(Var_k)` sends the class `resClass` over `k` of a `K`-definable residue
set `Y ⊆ 𝕂^m` to its class over `k'`. -/
theorem baseChangeAdd_resClass (k' : Type) [Field k'] [CharZero k'] [Algebra k k']
    (E : L.Ext k') {m : ℕ} (Y : Set (Fin m → Res M))
    (hY : ResDef (L.S.base : Set M) Y) (hY' : ResDef (E.LF.S.base : Set M) Y) :
    letI := L.residueAlgebra
    letI := E.LF.residueAlgebra
    K0.baseChangeAdd k' (resClass L.hc L.S.model00 L.S.base L.setup_residueField Y hY) =
      resClass E.LF.hc E.LF.S.model00 E.LF.S.base E.LF.setup_residueField Y hY' := by
  let _ := L.residueAlgebra
  let _ := E.LF.residueAlgebra
  have _ : IsScalarTower k k' (Res M) := E.residueAlgebra_isScalarTower
  let Z : ConsSet k := resSet L.hc L.S.model00 L.S.base L.setup_residueField Y hY
  let Z' : ConsSet k' := resSet E.LF.hc E.LF.S.model00 E.LF.S.base E.LF.setup_residueField Y hY'
  have hZ : ∀ x : Fin m → Res M, x ∈ Y ↔ tuplePoint (k := k) x ∈ Z.carrier :=
    (Classical.choose_spec (lemma_4_1_1 L.hc L.S.model00 L.S.base L.setup_residueField Y hY).2).1.2
  have hcarrier : Z'.carrier = (Z.baseChange k').carrier := by
    refine resSet_carrier_eq E.LF.hc E.LF.S.model00 E.LF.S.base E.LF.setup_residueField Y hY'
      (Z.baseChange k').carrier (Z.baseChange k').isConstructible (fun x => ?_)
    change x ∈ Y ↔ affBaseChange (k := k) k' m (tuplePoint (k := k') x) ∈ Z.carrier
    rw [affBaseChange_tuplePoint]
    exact hZ x
  have hcons : Z' = Z.baseChange k' := by
    have hmk : ∀ {A B : Set (Aff k' m)} {hA : IsConstructible A} {hB : IsConstructible B},
        A = B → (⟨m, A, hA⟩ : ConsSet k') = ⟨m, B, hB⟩ := by
      rintro A B hA hB rfl; rfl
    exact hmk hcarrier
  change K0.baseChangeAdd k' (K0.consClass Z.toPt) = K0.consClass Z'.toPt
  rw [hcons]
  exact K0.baseChangeAdd_consClass k' Z

variable {L}

/-- A Laurent extension `E : L.Ext k'` preserves `v(t) ∈ Γ`. -/
theorem Ext.vt_eq_bc {k' : Type} [Field k'] [CharZero k'] [Algebra k k'] (E : L.Ext k') :
    E.LF.vt = L.vt := by
  apply Subtype.ext
  change (PaperI.Section4.vfFiniteValue E.LF.t E.LF.t_ne_zero).val =
    (PaperI.Section4.vfFiniteValue L.t L.t_ne_zero).val
  have ht : E.LF.t = L.t := E.t_eq
  rw [PaperI.Section4.vfFiniteValue, PaperI.Section4.vfFiniteValue,
    DiamondIntegral.Section2.rvFiniteValue_val, DiamondIntegral.Section2.rvFiniteValue_val]
  congr 1
  exact Subtype.ext (by simp [ht])

/-- A Laurent extension `E : L.Ext k'` preserves `rv(t)`. -/
theorem Ext.rvt_eq {k' : Type} [Field k'] [CharZero k'] [Algebra k k'] (E : L.Ext k') :
    E.LF.rvt = L.rvt := by
  unfold rvt
  simp [E.t_eq]

/-- A Laurent extension `E : L.Ext k'` preserves `rv(t)^γ`. -/
theorem Ext.rvtPow_eq {k' : Type} [Field k'] [CharZero k'] [Algebra k k'] (E : L.Ext k')
    (γ : WithTop ℤ) : E.LF.rvtPow γ = L.rvtPow γ := by
  cases γ with
  | top => rfl
  | coe n =>
    change E.LF.rvt ^ n = L.rvt ^ n
    rw [E.rvt_eq]

/-- A Laurent extension `E : L.Ext k'` preserves `ratValue w` for all `w ∈ ℚ`. -/
theorem Ext.ratValue_eq {k' : Type} [Field k'] [CharZero k'] [Algebra k k'] (E : L.Ext k')
    (w : ℚ) : E.LF.ratValue w = L.ratValue w := by
  change E.LF.ratValueAux w = L.ratValueAux w
  rw [L.ratValueAux_eq_iff w (E.LF.ratValueAux w), ← E.vt_eq_bc]
  exact E.LF.ratValueAux_spec w

/-- The residue set `U_{γ,w}` of a bounded chart over `K` is the same subset of `𝕂^m` after base
change to `K_{k'}`. -/
theorem Ext.evSet_extBoundedChart {k' : Type} [Field k'] [CharZero k'] [Algebra k k']
    (E : L.Ext k') {n : ℕ} (a : BoundedChart L.baseRV n)
    (γ : Fin a.arity → WithTop ℤ) (w : ℚ) :
    E.LF.evSet (extBoundedChart E.base_le a) γ w = L.evSet a γ w := by
  ext x
  simp only [evSet, Set.mem_ofPred_eq, E.rvtPow_eq, E.ratValue_eq]
  rfl

/-- The class `[U_{γ,w}]` over `k'` of a base-changed bounded chart is the base change of its class
over `k`. -/
theorem Ext.evClass_extBoundedChart {k' : Type} [Field k'] [CharZero k'] [Algebra k k']
    (E : L.Ext k') {n : ℕ} (a : BoundedChart L.baseRV n)
    (γ : Fin a.arity → WithTop ℤ) (w : ℚ) :
    K0.baseChangeAdd k' (L.evClass a γ w) = E.LF.evClass (extBoundedChart E.base_le a) γ w := by
  unfold evClass
  let _ := L.residueAlgebra
  let _ := E.LF.residueAlgebra
  have hY' : ResDef (E.LF.S.base : Set M) (L.evSet a γ w) := by
    rw [← E.evSet_extBoundedChart a γ w]
    exact E.LF.evSet_resDef (extBoundedChart E.base_le a) γ w
  rw [L.baseChangeAdd_resClass k' E (L.evSet a γ w) (L.evSet_resDef a γ w) hY']
  exact resClass_congr E.LF.hc E.LF.S.model00 E.LF.S.base E.LF.setup_residueField
    (E.evSet_extBoundedChart a γ w).symm hY' (E.LF.evSet_resDef (extBoundedChart E.base_le a) γ w)

/-- Base change `Bounded.extObj` of the diamond lift of a bounded chart over `K` equals the diamond
lift over `K_{k'}` of the extended bounded chart. -/
theorem Ext.extObj_diamondLiftObject [CharZero (DiamondIntegral.Section2.VF M)]
    {k' : Type} [Field k'] [CharZero k'] [Algebra k k'] (E : L.Ext k')
    {n : ℕ} (a : BoundedChart L.baseRV n) :
    Bounded.extObj E.base_le (diamondLiftObject L.hc modelValued_compatible L.S a) =
      diamondLiftObject E.LF.hc modelValued_compatible E.LF.S (extBoundedChart E.base_le a) := by
  refine Bounded.obj_ext rfl (fun p => ?_) (fun p hA hB => ?_)
  · change p ∈ (rvLift (MeasuredRVBridge.toObject L.hc
        (StrictCharts.strictChart L.S.model00 a.toChart))).carrier ↔
      p ∈ (rvLift (MeasuredRVBridge.toObject E.LF.hc
        (StrictCharts.strictChart E.LF.S.model00 (extChart E.base_le a.toChart)))).carrier
    constructor <;>
    · rintro ⟨u, hu, hv⟩
      exact ⟨⟨u.val, u.property⟩, hu, hv⟩
  · rfl

/-- Evaluation of `L.muK` on the diamond lift of a bounded chart `a`:
`μ_K([𝕃a]) = 𝕃^{-n/2} ev^ℤ(a)`. -/
theorem muK_diamondLiftObject [CharZero (DiamondIntegral.Section2.VF M)]
    (L : LaurentSetting k M) {n : ℕ} (a : BoundedChart L.baseRV n) :
    L.muK (Bounded.cls L.hc (diamondLiftObject L.hc modelValued_compatible L.S a)) =
      KL _ false (-(n : ℚ) / 2) * L.evZ a := by
  rw [muK, RingHom.comp_apply, Bounded.toKVF_cls]
  have hlift : DiamondRing.ringClass (ModelValueGroup M) L.hc
        (diamondUnit L.hc modelValued_compatible L.S)
        (diamondLiftObject L.hc modelValued_compatible L.S a) =
      diamondLiftRing L.hc modelValued_compatible L.S (RVBoundedRing.objectClass a) := by
    rw [← DiamondRing.degreeHom_vfClass]
    exact ((theorem_5_6 L.hc modelValued_compatible L.S).2.2.1 a).symm
  rw [hlift]
  exact L.theorem_4_5.1 n a

/-- For a ramified quadratic extension `K_2 = k((s))` with `s^2 = t`, the rational value `-v(t)/2`
of `K` equals the integer value `-v(s)` of `K_2`. -/
theorem ratValue_neg_half_eq_neg_one (L L2 : LaurentSetting k M) (hL2 : L2.t ^ 2 = L.t) :
    L.ratValue (-1 / 2) = L2.ratValue ((-1 : ℤ) : ℚ) := by
  have hvt : L.vt = L2.vt ^ (2 : ℤ) := by
    refine (PaperI.Section4.vfFiniteValue_eq_zpow_iff L.t_ne_zero L2.t_ne_zero 2).mpr ?_
    rw [← hL2, map_pow, zpow_two, sq]
  change L.ratValueAux (-1 / 2) = L2.ratValueAux ((-1 : ℤ) : ℚ)
  rw [L2.ratValueAux_intCast (-1)]
  have hpow : (L2.vt ^ (-1 : ℤ)) ^ (2 : ℕ) = L.vt ^ (-1 : ℤ) := by
    rw [hvt, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    congr 1
  have h := L.ratValueAux_of_pow_eq (L2.vt ^ (-1 : ℤ)) (-1) 2 (by omega) hpow
  have hq : ((-1 : ℤ) : ℚ) / (2 : ℕ) = (-1 / 2 : ℚ) := by norm_num
  rw [hq] at h
  exact h.symm

end LaurentSetting

end LaurentBaseChange

end SpecializingHK.PaperIII.Section4
