import SpecializingHK.PaperIII.Section4.WeilAux2
import SpecializingHK.PaperIII.Section4.RelAux3
import SpecializingHK.PaperIII.Section4.RelAux7
import SpecializingHK.PaperIII.Section4.ValuesAux1

/-!
# Auxiliary lemmas for `Section4.Weil`: Examples 4.12 (`example_4_12_weil` and `example_4_12_half`)

This file computes `L.muExpK (integralIFn L.SetK 1 (L.weilFn_aux c ρ))` via Theorem 4.11
(`L.theorem_4_11`, `L.muExpOf`) and the explicit coefficient loci `L.coeffSetB`:

* `muExpK_weilFn_eq_phasePush`: reduces the exponential realization of `∫ weilFn_aux c ρ` to a
  single coefficient locus term `KL _ true (1 / 2 - N) * Kι _ true (K0.push _ (K0.phased C (X i0) _))`
  for `h = 0` and `(l', N)` with `N - l' = 1`.
* `example_4_12_weil_aux`: for `u ∈ k[[t]]^×`, `c = u`, `ρ = 0`, `l' = 0`, `N = 1`, the locus is
  the parabola `d_0 = (ū / 2) z^2`, giving `𝕃^{-1/2} [𝔸^1_k, ū z^2 / 2]`.
* `example_4_12_half_aux`: for `u ∈ k[[t]]^×`, `c = t u`, `ρ = -1/2`, `l' = -1`, `N = 0`, the locus
  is the origin `(0, 0)`, giving `𝕃^{1/2}`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language AlgebraicGeometry CategoryTheory Topology
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 (VF vfValue Gamma)
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

section Helpers

/-- The phase box `Box.const 1 0 1 _` (`h = 0`, recording only the `t^0`-coefficient `d_0`). -/
private abbrev box0 : Box 1 := Box.const 1 (-(0 : ℕ) : ℤ) 1 (by omega)

omit [CharZero k] in
/-- Any two morphisms from a constructible set to the point `Spec k` are equal. -/
private theorem consSet_hom_toPt_eq {D : ConsSet k} (ρ : ConsSet.Hom D (ConsSet.pt k)) :
    ρ = D.toPt := by
  have hhom : ρ.hom = D.toPt.hom := by
    apply (cancel_mono (affStr k 0)).mp
    exact ρ.over.trans D.toPt.over.symm
  cases ρ
  cases hhom
  rfl

omit [CharZero k] in
/-- `K0.push (ConsSet.pt k).toPt 1 = 1` in `K0 (ConsSet.pt k) true`. -/
private theorem K0_push_pt_one_true :
    K0.push (ConsSet.pt k).toPt (1 : K0ExpVar (ConsSet.pt k)) = 1 := by
  have h : K0.toExp (ConsSet.pt k) (K0.consClass (e := false) (ConsSet.pt k).toPt) =
      K0.push (ConsSet.pt k).toPt (1 : K0ExpVar (ConsSet.pt k)) := by
    let P := ConsSet.pt k
    change K0.toExp P (K0.push P.toPt (∑ i, K0.cls (P.pieceAdm false i))) =
      K0.push P.toPt (∑ i, K0.cls (P.pieceAdm true i))
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [K0.push_cls, K0.toExp_cls, K0.push_cls]
    exact congrArg K0.cls (Subtype.ext rfl)
  rw [← h, consClass_pt, map_one]

omit [CharZero k] in
/-- Every negative-degree coefficient of `HahnSeries.ofPowerSeries ℤ k u` vanishes. -/
private theorem ofPowerSeries_coeff_neg (u : PowerSeries k) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ k u).coeff n = 0 := by
  cases n with
  | ofNat m => exact absurd hn (Int.natCast_nonneg m).not_gt
  | negSucc m =>
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
    simp

omit [CharZero (VF M)] [CharZero k] in
/-- For a power series `u : PowerSeries k` with `IsUnit u`, `c = ofPowerSeries ℤ k u` is nonzero
and has `c.order = 0`. -/
private theorem ofPowerSeries_unit_ne_zero_and_order {u : PowerSeries k} (hu : IsUnit u) :
    let c : LaurentSeries k := HahnSeries.ofPowerSeries ℤ k u
    c ≠ 0 ∧ c.order = 0 := by
  intro c
  have hu0 : PowerSeries.constantCoeff u ≠ 0 := (PowerSeries.isUnit_iff_constantCoeff.mp hu).ne_zero
  have hc0 : c.coeff 0 = PowerSeries.constantCoeff u := by
    change (HahnSeries.ofPowerSeries ℤ k u).coeff (0 : ℕ) = _
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]
  have hne : c ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (hc0.symm ▸ hu0)
  refine ⟨hne, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (hc0.symm ▸ hu0)) ?_⟩
  by_contra hlt
  push Not at hlt
  exact (HahnSeries.coeff_order_eq_zero.not.mpr hne) (ofPowerSeries_coeff_neg u hlt)

omit [CharZero (VF M)] [CharZero k] in
/-- For a power series `u : PowerSeries k` with `IsUnit u`, `t * u` is nonzero and has order `1`. -/
private theorem laurentT_mul_ofPowerSeries_unit_order {u : PowerSeries k} (hu : IsUnit u) :
    let c : LaurentSeries k := laurentT k * HahnSeries.ofPowerSeries ℤ k u
    c ≠ 0 ∧ c.order = 1 := by
  intro c
  obtain ⟨hu_ne, hu_ord⟩ := ofPowerSeries_unit_ne_zero_and_order (k := k) hu
  have ht_ne : laurentT k ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have ht_ord : (laurentT k).order = 1 := HahnSeries.order_single one_ne_zero
  refine ⟨mul_ne_zero ht_ne hu_ne, ?_⟩
  rw [HahnSeries.order_mul ht_ne hu_ne, ht_ord, hu_ord, add_zero]

omit [CharZero (VF M)] in
/-- For `s : LaurentSeries F` with `s.coeff n = 0` for all `n < 0`, we have
`1 < vfValue (LF.ι s) ↔ s.coeff 0 = 0`. -/
private theorem one_lt_vfValue_ι_iff {F : Type} [Field F] [CharZero F] (LF : LaurentSetting F M)
    (s : LaurentSeries F) (hneg : ∀ n : ℤ, n < 0 → s.coeff n = 0) :
    (1 : Gamma M).val < vfValue (LF.ι s) ↔ s.coeff 0 = 0 := by
  by_cases hs : s = 0
  · subst hs
    simp only [map_zero, HahnSeries.coeff_zero, iff_true]
    exact lt_vfValue_zero_w 1
  · rw [LF.vfValue_ι hs]
    have hge0 : 0 ≤ s.order := by
      by_contra hlt
      push Not at hlt
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hs) (hneg s.order hlt)
    have hlt_iff : (1 : Gamma M).val < (LF.vt ^ s.order).val ↔ 0 < s.order := by
      rw [← LF.ratValue_zero, ← LF.ratValue_intCast_v s.order]
      change LF.ratValue 0 < LF.ratValue (s.order : ℚ) ↔ _
      rw [LF.ratValue_strictMono.lt_iff_lt]
      exact Int.cast_pos
    rw [hlt_iff]
    constructor
    · intro hpos
      exact HahnSeries.coeff_eq_zero_of_lt_order hpos
    · intro h0
      refine lt_of_le_of_ne hge0 ?_
      intro heq
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hs) (heq ▸ h0)

end Helpers

section Reduction

/-- General reduction of `L.muExpK (integralIFn L.SetK 1 (L.weilFn_aux c ρ))` to the single
coefficient locus `L.coeffSetB (L.weilPintObj c ρ) box0 l' N Fin.elim0 0`, when `box0` and
`(l', N)` work for `L.weilPintRep c ρ`. -/
theorem muExpK_weilFn_eq_phasePush (c : LaurentSeries k) (ρ : ℚ) (l' N : ℤ)
    (hworks : L.WorksB (L.weilPintRep c ρ) box0 l' N) :
    let X' := L.weilPintObj c ρ
    let C : ConsSet k := ⟨_, L.coeffSetB X' box0 l' N (Fin.elim0 : Fin X'.labels → WithTop ℤ) 0,
      (L.coeffSetB_spec X' box0 l' N (Fin.elim0 : Fin X'.labels → WithTop ℤ) 0).1⟩
    let i0 : Fin C.dim := Fin.castAdd X'.labels
      (Fin.castAdd ((1 + 0) * (N - l').toNat)
        (box0.idx 0 ⟨0, by simp [box0, Box.const]⟩))
    L.muExpK (integralIFn L.SetK 1 (L.weilFn_aux c ρ)) =
      KL _ true (1 / 2 - (N : ℚ)) *
        Kι _ true (K0.push C.toPt
          (K0.phased (e := true) C (MvPolynomial.X i0) (fun h => by simp at h))) := by
  intro X' C i0
  let Φ : FnOmega L.SetK := ⟨leb (L.weilIRep c ρ).1, leb_inv (L.weilIRep c ρ).2⟩
  have h1 := L.theorem_4_11.1 Φ (L.weilPintRep c ρ) 0 l' N (L.leb_weilFun_eq c ρ).symm
    (L.weilPintRep_cosetFibres c ρ) hworks
  change L.muExpK (Ideal.Quotient.mk (fnVOIdeal L.SetK) Φ) = _
  rw [h1]
  unfold muExpOf
  -- Evaluate `relClass` of the single-element representative `weilPintRep`.
  have hrel : L.relClass (L.weilPintRep c ρ) box0 l' N = L.relClassObj X' box0 l' N := by
    change (L.relClassObj X' box0 l' N + 0) - 0 = _
    simp
  rw [hrel]
  -- Collapse `finsum` in `relClassObj` to the single term `(Fin.elim0, 0)`.
  let γ0 : Fin X'.labels → WithTop ℤ := Fin.elim0
  have hsingle : L.relClassObj X' box0 l' N =
      Kι _ false (K0.consClass (L.coeffProjB X' box0 l' N γ0 0)) *
        KL _ false (1 / 2 - (N : ℚ)) := by
    unfold relClassObj
    rw [finsum_eq_single (a := (γ0, (0 : ℚ)))]
    · congr 2
      norm_num
    · rintro ⟨γ, r⟩ hne
      have hγ : γ = γ0 := funext fun i => i.elim0
      have hr : r ≠ 0 := fun hr0 => hne (Prod.ext hγ hr0)
      have hempty : L.coeffSetB X' box0 l' N γ r = ∅ := by
        apply constructible_eq_of_tuplePoints (k := k) (𝕂 := AlgebraicClosure k) _ _
          (L.coeffSetB_spec X' box0 l' N γ r).1 IsConstructible.empty
        intro v
        simp only [Set.mem_empty_iff_false, iff_false]
        let z : (i : Fin 1) → Fin (box0.hi i - box0.lo i).toNat → AlgebraicClosure k :=
          fun i j => v (Fin.castAdd X'.labels (Fin.castAdd ((1 + 0) * (N - l').toNat) (box0.idx i j)))
        let z' : Fin (1 + 0) → Fin (N - l').toNat → AlgebraicClosure k :=
          fun i j => v (Fin.castAdd X'.labels (Fin.natAdd box0.dim (finProdFinEquiv (i, j))))
        let ξ : Fin X'.labels → AlgebraicClosure k :=
          fun i => v (Fin.natAdd (box0.dim + (1 + 0) * (N - l').toNat) i)
        have hv : jetCoordsB box0 l' N z z' ξ = v := by
          funext u
          refine Fin.addCases (fun u₁ => ?_) (fun u₂ => ?_) u
          · refine Fin.addCases (fun a => ?_) (fun b => ?_) u₁
            · simp only [jetCoordsB, Fin.append_left, z, Box.idx, Sigma.eta,
                Equiv.apply_symm_apply]
            · simp only [jetCoordsB, Fin.append_left, Fin.append_right, z', Prod.mk.eta,
                Equiv.apply_symm_apply]
          · simp only [jetCoordsB, Fin.append_right, ξ]
        let E := Ext.algebraicClosure (L := L)
        rw [← hv, (L.coeffSetB_spec X' box0 l' N γ r).2 (AlgebraicClosure k) E z z' ξ]
        rintro ⟨_, _, hmem, hform⟩
        have hform1 : gammaMapValue X'.form ⟨_, hmem⟩ = 1 := rfl
        rw [hform1, ← E.LF.ratValue_zero] at hform
        exact hr (E.LF.ratValue_injective hform.symm)
      rw [K0.consClass_empty (L.coeffProjB X' box0 l' N γ r) hempty, map_zero, zero_mul]
  rw [hsingle, mul_comm, KR.phasePush_KL_mul]
  congr 1
  -- Push `KR.phasePush` through `Kι` and apply `K0.phasePush_consClass`.
  change Kι _ true (K0.phasePush (coeffSpace (k := k) box0).toPt (degreeZeroCoord 0)
      (K0.consClass (L.coeffProjB X' box0 l' N γ0 0))) = _
  congr 1
  have hpull : (L.coeffProjB X' box0 l' N γ0 0).hom.appTop.hom
      (polyPhase (degreeZeroCoord (k := k) 0)) = polyPhase (MvPolynomial.X i0) := by
    change ((renameMap (k := k) (fun i : Fin box0.dim =>
        Fin.castAdd X'.labels (Fin.castAdd ((1 + 0) * (N - l').toNat) i))).appTop).hom
        (polyGlobal (MvPolynomial.X (box0.idx 0 ⟨0, by simp [box0, Box.const]⟩))) =
      polyGlobal (MvPolynomial.X i0)
    rw [renameMap_appTop_polyGlobal, MvPolynomial.rename_X]
  rw [K0.phasePush_consClass (coeffSpace (k := k) box0).toPt
    (L.coeffProjB X' box0 l' N γ0 0) (degreeZeroCoord 0) (MvPolynomial.X i0) hpull]
  have hcomp : (L.coeffProjB X' box0 l' N γ0 0).comp (coeffSpace (k := k) box0).toPt = C.toPt :=
    consSet_hom_toPt_eq _
  rw [hcomp]

/-- For `N - l' = 1`, every coordinate of `Fin (box0.dim + (1 + 0) * (N - l').toNat + 0)` is either
the phase coordinate `i0` or the variable coordinate `i1`, and `i0 ≠ i1`. -/
private theorem coord_dichotomy (l' N : ℤ) (hdiff : N - l' = 1) :
    let d := box0.dim + (1 + 0) * (N - l').toNat + 0
    let i0 : Fin d := Fin.castAdd 0 (Fin.castAdd ((1 + 0) * (N - l').toNat)
      (box0.idx 0 ⟨0, by simp [box0, Box.const]⟩))
    let i1 : Fin d := Fin.castAdd 0 (Fin.natAdd box0.dim
      (finProdFinEquiv ((0 : Fin (1 + 0)), ⟨0, by omega⟩)))
    i1 ≠ i0 ∧ ∀ u : Fin d, u = i0 ∨ u = i1 := by
  intro d i0 i1
  have hBdim : box0.dim = 1 := by simp [box0, Box.dim, Box.const]
  have hhi0 : i0.val < box0.dim := (box0.idx 0 ⟨0, by simp [box0, Box.const]⟩).isLt
  have hlo1 : box0.dim ≤ i1.val := by simp [i1]
  refine ⟨fun h => by omega, fun u => ?_⟩
  refine Fin.addCases (fun u₁ => ?_) (fun u₂ => u₂.elim0) u
  refine Fin.addCases (fun a => Or.inl ?_) (fun b => Or.inr ?_) u₁
  · apply Fin.ext
    have ha : a.val = 0 := by omega
    have hi0 : (box0.idx 0 ⟨0, by simp [box0, Box.const]⟩).val = 0 := by
      have := (box0.idx 0 ⟨0, by simp [box0, Box.const]⟩).isLt
      omega
    simp only [Fin.val_castAdd, i0]
    omega
  · apply Fin.ext
    have hbn : (1 + 0) * (N - l').toNat = 1 := by omega
    have hb : b.val = 0 := by omega
    have hi1 : (finProdFinEquiv ((0 : Fin (1 + 0)), (⟨0, by omega⟩ : Fin (N - l').toNat))).val = 0 := by
      have := (finProdFinEquiv ((0 : Fin (1 + 0)), (⟨0, by omega⟩ : Fin (N - l').toNat))).isLt
      omega
    simp only [Fin.val_castAdd, Fin.val_natAdd, i1]
    omega

/-- For `N - l' = 1`, `jetCoordsB` recovers any tuple `v` from its two coordinates `v i0`, `v i1`. -/
private theorem jetCoordsB_two_eq {F : Type} (l' N : ℤ) (hdiff : N - l' = 1)
    (v : Fin (box0.dim + (1 + 0) * (N - l').toNat + 0) → F) :
    let i0 : Fin (box0.dim + (1 + 0) * (N - l').toNat + 0) :=
      Fin.castAdd 0 (Fin.castAdd ((1 + 0) * (N - l').toNat)
        (box0.idx 0 ⟨0, by simp [box0, Box.const]⟩))
    let i1 : Fin (box0.dim + (1 + 0) * (N - l').toNat + 0) :=
      Fin.castAdd 0 (Fin.natAdd box0.dim
        (finProdFinEquiv ((0 : Fin (1 + 0)), ⟨0, by omega⟩)))
    jetCoordsB box0 l' N (fun _ _ => v i0) (fun _ _ => v i1) Fin.elim0 = v := by
  intro i0 i1
  funext u
  rcases (coord_dichotomy l' N hdiff).2 u with rfl | rfl
  · simp [jetCoordsB, i0, Fin.append_left]
  · simp [jetCoordsB, i1, Fin.append_right]

end Reduction

/-! ### Example 4.12 (1): the Weil index integral -/

section WeilIntegral

/-- **Example 4.12.** For `u ∈ k[[t]]^×` with residue `ū`, the integral of `exp(u x²/2)` over `𝒪`
has image `𝕃^{-1/2} [𝔸^1_k, ū z²/2]`. -/
theorem example_4_12_weil_aux (u : PowerSeries k) (hu : IsUnit u) :
    let c : LaurentSeries k := HahnSeries.ofPowerSeries ℤ k u
    let φ : MvPolynomial (Fin 1) k :=
      MvPolynomial.C (PowerSeries.constantCoeff u / 2) * MvPolynomial.X 0 ^ 2
    L.muExpK (integralIFn L.SetK 1 (L.weilFn_aux c 0)) =
      KL _ true (-1 / 2) *
        Kι _ true (K0.push (ConsSet.univ k 1).toPt
          (K0.phased (ConsSet.univ k 1) φ (fun h => by simp at h))) := by
  intro c φ
  obtain ⟨hc_ne, hc_ord⟩ := ofPowerSeries_unit_ne_zero_and_order (k := k) hu
  have hworks : L.WorksB (L.weilPintRep c 0) box0 0 1 :=
    L.weilPintRep_worksB c 0 0 1 (by omega) (by norm_num) (by norm_num)
      (by rw [hc_ord]; norm_num) (by rw [hc_ord]; norm_num) (by rw [hc_ord]; norm_num)
  rw [L.muExpK_weilFn_eq_phasePush c 0 0 1 hworks]
  rw [show (1 / 2 - ((1 : ℤ) : ℚ) : ℚ) = -1 / 2 by norm_num]
  congr 2
  let X' := L.weilPintObj c 0
  let C : ConsSet k := ⟨_, L.coeffSetB X' box0 0 1 (Fin.elim0 : Fin X'.labels → WithTop ℤ) 0,
    (L.coeffSetB_spec X' box0 0 1 (Fin.elim0 : Fin X'.labels → WithTop ℤ) 0).1⟩
  let i0 : Fin C.dim := Fin.castAdd X'.labels (Fin.castAdd ((1 + 0) * ((1 : ℤ) - 0).toNat)
    (box0.idx 0 ⟨0, by simp [box0, Box.const]⟩))
  let i1 : Fin C.dim := Fin.castAdd X'.labels (Fin.natAdd box0.dim
    (finProdFinEquiv ((0 : Fin (1 + 0)), ⟨0, by omega⟩)))
  have hdich : i1 ≠ i0 ∧ ∀ u : Fin C.dim, u = i0 ∨ u = i1 := coord_dichotomy 0 1 (by omega)
  have hne : i1 ≠ i0 := hdich.1
  let a : k := PowerSeries.constantCoeff u / 2
  -- Closed immersion `f : 𝔸^1_k ⟶ 𝔸^{C.dim}_k` sending `z ↦ (a z^2, z)`.
  let fAlg : MvPolynomial (Fin C.dim) k →ₐ[k] MvPolynomial (Fin 1) k :=
    MvPolynomial.aeval (fun j : Fin C.dim => if j = i0 then φ else MvPolynomial.X 0)
  let f : Aff k 1 ⟶ Aff k C.dim := Spec.map (CommRingCat.ofHom fAlg.toRingHom)
  have hf_surj : Function.Surjective fAlg := by
    intro p
    refine ⟨MvPolynomial.rename (fun _ : Fin 1 => i1) p, ?_⟩
    have hcomp : fAlg.comp (MvPolynomial.rename (fun _ : Fin 1 => i1)) =
        AlgHom.id k (MvPolynomial (Fin 1) k) := by
      apply MvPolynomial.algHom_ext
      intro j
      fin_cases j
      simp [fAlg, hne]
    exact congrArg (fun g : MvPolynomial (Fin 1) k →ₐ[k] _ => g p) hcomp
  have hf_closed : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ hf_surj
  have hf_over : f ≫ affStr k C.dim = affStr k 1 := by
    unfold f affStr
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => fAlg.commutes x)
  have hf_toPt : f ≫ C.toPt.hom = (ConsSet.univ k 1).toPt.hom := by
    apply (cancel_mono (affStr k 0)).mp
    exact (Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) C.toPt.over).trans (hf_over.trans (ConsSet.univ k 1).toPt.over.symm))
  have hf_phase : (f.appTop).hom (polyPhase (MvPolynomial.X i0)) = polyPhase φ := by
    change ((Spec.map (CommRingCat.ofHom fAlg.toRingHom)).appTop).hom (polyGlobal (MvPolynomial.X i0)) =
      polyGlobal φ
    rw [specMap_appTop_polyGlobal]
    congr 1
    simp [fAlg]
  -- Identify `C.carrier = f '' Set.univ` via `AlgebraicClosure k`-points.
  have him : C.carrier = f '' (ConsSet.univ k 1).carrier := by
    have him_cons : IsConstructible (f '' (Set.univ : Set (Aff k 1))) := by
      rw [Set.image_univ]
      exact isConstructible_range_immersion f
    apply constructible_eq_of_tuplePoints (k := k) (𝕂 := AlgebraicClosure k) _ _
      C.isConstructible him_cons
    intro v
    -- Compute the RHS: `tuplePoint v ∈ f '' univ ↔ v i0 = a * (v i1)^2`.
    have hrhs : tuplePoint (k := k) v ∈ f '' (Set.univ : Set (Aff k 1)) ↔
        v i0 = algebraMap k (AlgebraicClosure k) a * (v i1) ^ 2 := by
      constructor
      · rintro ⟨p, _, hpv⟩
        have hker : fAlg (MvPolynomial.X i0 - MvPolynomial.C a * MvPolynomial.X i1 ^ 2) = 0 := by
          simp [fAlg, φ, a, hne]
        have hmem : MvPolynomial.X i0 - MvPolynomial.C a * MvPolynomial.X i1 ^ 2 ∈ (f p).asIdeal := by
          change fAlg _ ∈ p.asIdeal
          rw [hker]
          exact p.asIdeal.zero_mem
        rw [hpv] at hmem
        have h0 : MvPolynomial.aeval v
            (MvPolynomial.X i0 - MvPolynomial.C a * MvPolynomial.X i1 ^ 2) = 0 := hmem
        simpa [sub_eq_zero] using h0
      · intro heq
        refine ⟨tuplePoint (k := k) ![v i1], Set.mem_univ _, ?_⟩
        unfold f
        rw [specMap_algHom_tuplePoint]
        congr 1
        funext j
        rcases hdich.2 j with hj | hj
        · rw [hj]
          simp only [fAlg, MvPolynomial.aeval_X, ↓reduceIte, φ, map_mul, map_pow,
            MvPolynomial.aeval_C, Matrix.cons_val_zero]
          exact heq.symm
        · rw [hj]
          simp only [fAlg, MvPolynomial.aeval_X, hne, ↓reduceIte, Matrix.cons_val_zero]
    -- Compute the LHS: `tuplePoint v ∈ C.carrier ↔ v i0 = a * (v i1)^2`.
    have hlhs : tuplePoint (k := k) v ∈ C.carrier ↔
        v i0 = algebraMap k (AlgebraicClosure k) a * (v i1) ^ 2 := by
      let E := Ext.algebraicClosure (L := L)
      let γ0 : Fin X'.labels → WithTop ℤ := Fin.elim0
      let ξ0 : Fin X'.labels → AlgebraicClosure k := Fin.elim0
      have hv : jetCoordsB box0 0 1 (fun _ _ => v i0) (fun _ _ => v i1) ξ0 = v :=
        jetCoordsB_two_eq 0 1 (by omega) v
      have hspec := (L.coeffSetB_spec X' box0 0 1 γ0 0).2 (AlgebraicClosure k) E
        (fun _ _ => v i0) (fun _ _ => v i1) ξ0
      rw [hv] at hspec
      change tuplePoint (k := k) v ∈ L.coeffSetB X' box0 0 1 γ0 0 ↔ _
      rw [hspec]
      let pt := jetPointB (n := 1 + 0) E box0 0 1 γ0 (fun _ _ => v i0) (fun _ _ => v i1) ξ0
      refine Iff.trans (b := (pt.1, pt.2) ∈ (L.weilPintObj c 0).carrier.carrier)
        ⟨fun ⟨_, _, h, _⟩ => h,
          fun h => ⟨fun i => i.elim0, fun i => i.elim0, h, (E.LF.ratValue_zero).symm⟩⟩ ?_
      rw [L.weilPintObj_mem]
      -- Simplify the two VF-coordinates of `jetPointB`.
      have hp0 : pt.1 0 = E.LF.ι (HahnSeries.C (v i0)) := by
        change E.LF.ι (∑ j : Fin 1, HahnSeries.single ((0 : ℤ) + (j : ℕ)) (v i0)) =
          E.LF.ι (HahnSeries.C (v i0))
        rw [Fin.sum_univ_one]
        simp [HahnSeries.C_apply]
      have hp1 : pt.1 1 = E.LF.ι (HahnSeries.C (v i1)) := by
        change E.LF.ι (∑ j : Fin 1, HahnSeries.single ((0 : ℤ) + (j : ℕ)) (v i1)) =
          E.LF.ι (HahnSeries.C (v i1))
        rw [Fin.sum_univ_one]
        simp [HahnSeries.C_apply]
      rw [hp0, hp1]
      -- First condition: `v(E.LF.ι (C (v i1))) ≥ 0` holds unconditionally.
      have hv1 : (L.ratValue 0).val ≤ vfValue (E.LF.ι (HahnSeries.C (v i1))) := by
        rw [L.ratValue_zero]
        by_cases hz : v i1 = 0
        · rw [hz, map_zero, map_zero]; exact (lt_vfValue_zero_w 1).le
        · rw [E.LF.vfValue_ι (HahnSeries.C_ne_zero hz), HahnSeries.order_C, zpow_zero]
      simp only [hv1, true_and]
      -- Rewrite the second condition as `1 < vfValue (E.LF.ι s)`.
      let cA : LaurentSeries (AlgebraicClosure k) := c.map (algebraMap k (AlgebraicClosure k))
      let s : LaurentSeries (AlgebraicClosure k) :=
        HahnSeries.C (v i0) - cA * HahnSeries.C (v i1) ^ 2 * HahnSeries.C ((2 : AlgebraicClosure k)⁻¹)
      have hs_eq : E.LF.ι (HahnSeries.C (v i0)) - L.ι c * E.LF.ι (HahnSeries.C (v i1)) ^ 2 / 2 =
          E.LF.ι s := by
        have h2 : (2 : VF M) = E.LF.ι (HahnSeries.C (2 : AlgebraicClosure k)) := by
          rw [map_ofNat, map_ofNat]
        have hinv : E.LF.ι (HahnSeries.C ((2 : AlgebraicClosure k)⁻¹)) = (2 : VF M)⁻¹ := by
          have h20 : (2 : VF M) ≠ 0 := by
            rw [h2]; exact (map_ne_zero E.LF.ι).mpr (HahnSeries.C_ne_zero two_ne_zero)
          apply mul_right_cancel₀ h20
          rw [inv_mul_cancel₀ h20, h2, ← map_mul, ← map_mul, inv_mul_cancel₀ two_ne_zero,
            map_one, map_one]
        rw [← E.comp c]
        simp only [s, cA, map_sub, map_mul, map_pow, hinv, div_eq_mul_inv]
      rw [hs_eq]
      have hcA_neg : ∀ n : ℤ, n < 0 → cA.coeff n = 0 := by
        intro n hn
        change algebraMap k (AlgebraicClosure k) (c.coeff n) = 0
        rw [ofPowerSeries_coeff_neg u hn, map_zero]
      have hprod : ∀ n : ℤ, (cA * HahnSeries.C (v i1) ^ 2 *
          HahnSeries.C ((2 : AlgebraicClosure k)⁻¹)).coeff n =
          ((v i1) ^ 2 * (2 : AlgebraicClosure k)⁻¹) * cA.coeff n := fun n => by
        rw [mul_assoc, ← map_pow, ← map_mul, mul_comm cA, HahnSeries.C_apply,
          HahnSeries.coeff_single_zero_mul]
      have hs_neg : ∀ n : ℤ, n < 0 → s.coeff n = 0 := by
        intro n hn
        change (HahnSeries.C (v i0) - cA * HahnSeries.C (v i1) ^ 2 *
          HahnSeries.C ((2 : AlgebraicClosure k)⁻¹)).coeff n = 0
        rw [HahnSeries.coeff_sub, hprod n, hcA_neg n hn, mul_zero, sub_zero, HahnSeries.C_apply,
          HahnSeries.coeff_single_of_ne (ne_of_lt hn)]
      rw [one_lt_vfValue_ι_iff E.LF s hs_neg]
      have hs0 : s.coeff 0 = v i0 - algebraMap k (AlgebraicClosure k) a * (v i1) ^ 2 := by
        have hcA0 : cA.coeff 0 = algebraMap k (AlgebraicClosure k) (PowerSeries.constantCoeff u) := by
          change algebraMap k (AlgebraicClosure k) ((HahnSeries.ofPowerSeries ℤ k u).coeff (0 : ℕ)) = _
          rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]
        change (HahnSeries.C (v i0) - cA * HahnSeries.C (v i1) ^ 2 *
          HahnSeries.C ((2 : AlgebraicClosure k)⁻¹)).coeff 0 = _
        rw [HahnSeries.coeff_sub, hprod 0, hcA0, HahnSeries.C_apply, HahnSeries.coeff_single_same]
        simp only [a, map_div₀, map_ofNat]
        ring
      rw [hs0, sub_eq_zero]
    exact hlhs.trans hrhs.symm
  exact (K0.phased_closedImmersion_image (ConsSet.univ k 1).toPt C.toPt f hf_toPt him φ
    (MvPolynomial.X i0) hf_phase).symm

end WeilIntegral

/-! ### Example 4.12 (2): the integral over `{x | v(x) ≥ -1/2}` -/

section WeilHalf

/-- **Example 4.12.** The integral of `exp(t u x²/2)` over `{x | v(x) ≥ -1/2}` has image `𝕃^{1/2}`. -/
theorem example_4_12_half_aux (u : PowerSeries k) (hu : IsUnit u) :
    let c : LaurentSeries k := laurentT k * HahnSeries.ofPowerSeries ℤ k u
    L.muExpK (integralIFn L.SetK 1 (L.weilFn_aux c (-1 / 2))) = KL _ true (1 / 2) := by
  intro c
  obtain ⟨hc_ne, hc_ord⟩ := laurentT_mul_ofPowerSeries_unit_order (k := k) hu
  have hworks : L.WorksB (L.weilPintRep c (-1 / 2)) box0 (-1) 0 :=
    L.weilPintRep_worksB c (-1 / 2) (-1) 0 (by omega) (by norm_num) (by norm_num)
      (by rw [hc_ord]; norm_num) (by rw [hc_ord]; norm_num) (by rw [hc_ord]; norm_num)
  rw [L.muExpK_weilFn_eq_phasePush c (-1 / 2) (-1) 0 hworks]
  rw [show (1 / 2 - ((0 : ℤ) : ℚ) : ℚ) = 1 / 2 by norm_num]
  let X' := L.weilPintObj c (-1 / 2)
  let C : ConsSet k := ⟨_, L.coeffSetB X' box0 (-1) 0 (Fin.elim0 : Fin X'.labels → WithTop ℤ) 0,
    (L.coeffSetB_spec X' box0 (-1) 0 (Fin.elim0 : Fin X'.labels → WithTop ℤ) 0).1⟩
  let i0 : Fin C.dim := Fin.castAdd X'.labels (Fin.castAdd ((1 + 0) * ((0 : ℤ) - (-1)).toNat)
    (box0.idx 0 ⟨0, by simp [box0, Box.const]⟩))
  let i1 : Fin C.dim := Fin.castAdd X'.labels (Fin.natAdd box0.dim
    (finProdFinEquiv ((0 : Fin (1 + 0)), ⟨0, by omega⟩)))
  have h1 : K0.push C.toPt
      (K0.phased (e := true) C (MvPolynomial.X i0) (fun h => by simp at h)) = 1 := by
    have hdich : i1 ≠ i0 ∧ ∀ u : Fin C.dim, u = i0 ∨ u = i1 := coord_dichotomy (-1) 0 (by omega)
    -- Closed immersion `f : Spec k = 𝔸^0_k ⟶ 𝔸^{C.dim}_k` embedding the origin `(0, 0)`.
    let fAlg : MvPolynomial (Fin C.dim) k →ₐ[k] MvPolynomial (Fin 0) k :=
      MvPolynomial.aeval (fun _ : Fin C.dim => (0 : MvPolynomial (Fin 0) k))
    let f : Aff k 0 ⟶ Aff k C.dim := Spec.map (CommRingCat.ofHom fAlg.toRingHom)
    have hf_surj : Function.Surjective fAlg := by
      intro p
      refine ⟨MvPolynomial.C (MvPolynomial.constantCoeff p), ?_⟩
      have hp : MvPolynomial.C (MvPolynomial.constantCoeff p) = p :=
        (MvPolynomial.eq_C_of_isEmpty p).symm
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, hp]
    have hf_closed : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ hf_surj
    have hf_over : f ≫ affStr k C.dim = affStr k 0 := by
      unfold f affStr
      rw [← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext fun x => fAlg.commutes x)
    have hf_toPt : f ≫ C.toPt.hom = (ConsSet.pt k).toPt.hom := by
      apply (cancel_mono (affStr k 0)).mp
      exact (Category.assoc _ _ _).trans
        ((congrArg (f ≫ ·) C.toPt.over).trans (hf_over.trans (ConsSet.pt k).toPt.over.symm))
    have hf_phase : (f.appTop).hom (polyPhase (MvPolynomial.X i0)) =
        polyPhase (0 : MvPolynomial (Fin 0) k) := by
      change ((Spec.map (CommRingCat.ofHom fAlg.toRingHom)).appTop).hom (polyGlobal (MvPolynomial.X i0)) =
        polyGlobal 0
      rw [specMap_appTop_polyGlobal]
      congr 1
      simp [fAlg]
    -- Identify `C.carrier = f '' Set.univ` (the single point `(0, 0)`) via `AlgebraicClosure k`-points.
    have him : C.carrier = f '' (ConsSet.pt k).carrier := by
      have him_cons : IsConstructible (f '' (Set.univ : Set (Aff k 0))) := by
        rw [Set.image_univ]
        exact isConstructible_range_immersion f
      apply constructible_eq_of_tuplePoints (k := k) (𝕂 := AlgebraicClosure k) _ _
        C.isConstructible him_cons
      intro v
      have hrhs : tuplePoint (k := k) v ∈ f '' (Set.univ : Set (Aff k 0)) ↔
          v i0 = 0 ∧ v i1 = 0 := by
        constructor
        · rintro ⟨p, _, hpv⟩
          have hzero : ∀ j : Fin C.dim, v j = 0 := fun j => by
            have hmem : MvPolynomial.X j ∈ (f p).asIdeal := by
              change fAlg (MvPolynomial.X j) ∈ p.asIdeal
              simp [fAlg]
            rw [hpv] at hmem
            have h0 : MvPolynomial.aeval v (MvPolynomial.X j) = 0 := hmem
            simpa using h0
          exact ⟨hzero i0, hzero i1⟩
        · rintro ⟨h0, h1⟩
          refine ⟨tuplePoint (k := k) (Fin.elim0 : Fin 0 → AlgebraicClosure k), Set.mem_univ _, ?_⟩
          unfold f
          rw [specMap_algHom_tuplePoint]
          congr 1
          funext j
          rcases hdich.2 j with hj | hj
          · rw [hj]; simp [fAlg, h0]
          · rw [hj]; simp [fAlg, h1]
      have hlhs : tuplePoint (k := k) v ∈ C.carrier ↔ v i0 = 0 ∧ v i1 = 0 := by
        let E := Ext.algebraicClosure (L := L)
        let γ0 : Fin X'.labels → WithTop ℤ := Fin.elim0
        let ξ0 : Fin X'.labels → AlgebraicClosure k := Fin.elim0
        have hv : jetCoordsB box0 (-1) 0 (fun _ _ => v i0) (fun _ _ => v i1) ξ0 = v :=
          jetCoordsB_two_eq (-1) 0 (by omega) v
        have hspec := (L.coeffSetB_spec X' box0 (-1) 0 γ0 0).2 (AlgebraicClosure k) E
          (fun _ _ => v i0) (fun _ _ => v i1) ξ0
        rw [hv] at hspec
        change tuplePoint (k := k) v ∈ L.coeffSetB X' box0 (-1) 0 γ0 0 ↔ _
        rw [hspec]
        let pt := jetPointB (n := 1 + 0) E box0 (-1) 0 γ0 (fun _ _ => v i0) (fun _ _ => v i1) ξ0
        refine Iff.trans (b := (pt.1, pt.2) ∈ (L.weilPintObj c (-1 / 2)).carrier.carrier)
          ⟨fun ⟨_, _, h, _⟩ => h,
            fun h => ⟨fun i => i.elim0, fun i => i.elim0, h, (E.LF.ratValue_zero).symm⟩⟩ ?_
        rw [L.weilPintObj_mem]
        have hp0 : pt.1 0 = E.LF.ι (HahnSeries.C (v i0)) := by
          change E.LF.ι (∑ j : Fin 1, HahnSeries.single ((0 : ℤ) + (j : ℕ)) (v i0)) =
            E.LF.ι (HahnSeries.C (v i0))
          rw [Fin.sum_univ_one]
          simp [HahnSeries.C_apply]
        have hp1 : pt.1 1 = E.LF.ι (HahnSeries.single (-1) (v i1)) := by
          change E.LF.ι (∑ j : Fin 1, HahnSeries.single ((-1 : ℤ) + (j : ℕ)) (v i1)) =
            E.LF.ι (HahnSeries.single (-1) (v i1))
          rw [Fin.sum_univ_one]
          simp
        rw [hp0, hp1]
        constructor
        · rintro ⟨hx, hd⟩
          have hv1 : v i1 = 0 := by
            by_contra hne1
            have hs_ne : (HahnSeries.single (-1) (v i1) : LaurentSeries (AlgebraicClosure k)) ≠ 0 :=
              HahnSeries.single_ne_zero hne1
            rw [E.LF.vfValue_ι hs_ne, HahnSeries.order_single hne1, ← E.LF.ratValue_intCast_v (-1),
              ← E.ratValue_eq (-1 / 2)] at hx
            have hlt : (E.LF.ratValue ((-1 : ℤ) : ℚ)).val < (E.LF.ratValue (-1 / 2)).val :=
              E.LF.ratValue_strictMono (by norm_num)
            exact not_le_of_gt hlt hx
          rw [hv1, HahnSeries.single_eq_zero, map_zero, zero_pow two_ne_zero, mul_zero, zero_div,
            sub_zero] at hd
          have hv0 : v i0 = 0 := by
            by_contra hne0
            rw [E.LF.vfValue_ι (HahnSeries.C_ne_zero hne0), HahnSeries.order_C, zpow_zero] at hd
            exact lt_irrefl _ hd
          exact ⟨hv0, hv1⟩
        · rintro ⟨h0, h1⟩
          rw [h0, h1, HahnSeries.C_zero, HahnSeries.single_eq_zero, map_zero, zero_pow two_ne_zero,
            mul_zero, zero_div, sub_zero]
          exact ⟨(lt_vfValue_zero_w _).le, lt_vfValue_zero_w 1⟩
      exact hlhs.trans hrhs.symm
    rw [← K0.phased_closedImmersion_image (ConsSet.pt k).toPt C.toPt f hf_toPt him 0
      (MvPolynomial.X i0) hf_phase, K0.phased_zero]
    exact K0_push_pt_one_true
  change KL _ true (1 / 2) * Kι _ true (K0.push C.toPt
    (K0.phased (e := true) C (MvPolynomial.X i0) (fun h => by simp at h))) = _
  rw [h1, map_one, mul_one]

end WeilHalf

end SpecializingHK.PaperIII.Section4.LaurentSetting
