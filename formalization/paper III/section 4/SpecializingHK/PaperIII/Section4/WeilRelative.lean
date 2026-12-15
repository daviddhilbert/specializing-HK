import SpecializingHK.PaperIII.Section4.Weil

/-! # Paper III, Section 4: the relative Weil class in Example 4.12 -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language AlgebraicGeometry CategoryTheory Topology
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section4
open DiamondIntegral.Section2 (VF vfValue Gamma)
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

private abbrev residueBox : Box 1 := Box.const 1 0 1 (by omega)
private abbrev twoResidueBox : Box 2 := phaseBox 0 1 (by omega) residueBox

private theorem residueBox_dim : residueBox.dim = 1 := by
  simp [residueBox, Box.const, Box.dim]

private theorem twoResidueBox_lo (i : Fin 2) : twoResidueBox.lo i = 0 := by
  fin_cases i <;> rfl

private theorem twoResidueBox_hi (i : Fin 2) : twoResidueBox.hi i = 1 := by
  fin_cases i <;> rfl

private def residueIdx (i : Fin 2) : Fin twoResidueBox.dim :=
  twoResidueBox.idx i ⟨0, by rw [twoResidueBox_hi, twoResidueBox_lo]; decide⟩

private theorem residueIdx_injective : Function.Injective residueIdx := by
  intro i j hij
  exact congrArg Sigma.fst (finSigmaFinEquiv.injective hij)

private theorem residueIdx_surjective : Function.Surjective residueIdx := by
  intro j
  obtain ⟨⟨i, u⟩, hu⟩ := finSigmaFinEquiv.surjective j
  refine ⟨i, hu ▸ ?_⟩
  apply finSigmaFinEquiv.injective.eq_iff.mpr
  apply congrArg (Sigma.mk i)
  apply Fin.ext
  have h := u.isLt
  have hwidth : (twoResidueBox.hi i - twoResidueBox.lo i).toNat = 1 := by
    rw [twoResidueBox_hi, twoResidueBox_lo]; decide
  have hval : u.val < 1 := hwidth ▸ h
  change 0 = u.val
  omega

omit [CharZero k] in
private theorem phase_idx :
    degZeroPhase (k := k) 0 1 (by omega) (by omega) (by omega) residueBox =
      MvPolynomial.X (residueIdx 0) := by
  unfold degZeroPhase
  rfl

private theorem residue_projection (i : Fin residueBox.dim) :
    Box.appendRightIdx residueBox residueBox i = residueIdx 1 := by
  have hi : i = residueBox.idx 0 ⟨0, by decide⟩ := by
    have h := residueBox_dim
    exact Fin.ext (by have hi := i.isLt; have hj := (residueBox.idx 0 ⟨0, by decide⟩).isLt; omega)
  rw [hi]
  rfl

omit [CharZero k] in
private theorem coeff_neg (u : PowerSeries k) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ k u).coeff n = 0 := by
  cases n with
  | ofNat m => exact absurd hn (Int.natCast_nonneg m).not_gt
  | negSucc m =>
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
    simp

omit [CharZero (VF M)] in
private theorem val_gt_one_iff_coeff_zero (s : LaurentSeries k)
    (hs : ∀ n : ℤ, n < 0 → s.coeff n = 0) :
    (1 : Gamma M).val < vfValue (L.ι s) ↔ s.coeff 0 = 0 := by
  by_cases h : s = 0
  · subst s
    simp only [map_zero, HahnSeries.coeff_zero, iff_true]
    exact lt_vfValue_zero_w 1
  have horder : s.coeff s.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr h
  have hnonneg : 0 ≤ s.order := le_of_not_gt (fun hlt => horder (hs s.order hlt))
  rw [L.vfValue_ι h, ← L.ratValue_intCast_v, ← L.ratValue_zero]
  change L.ratValue 0 < L.ratValue (s.order : ℚ) ↔ _
  rw [L.ratValue_strictMono.lt_iff_lt, Int.cast_pos]
  exact ⟨HahnSeries.coeff_eq_zero_of_lt_order,
    fun h0 => lt_of_le_of_ne hnonneg (fun heq => horder (heq ▸ h0))⟩

private theorem residue_membership {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (u : PowerSeries k) (d z : F) :
    (∃ s, (![E.LF.ι (HahnSeries.C d), E.LF.ι (HahnSeries.C z)], s) ∈
      (L.weilObject (HahnSeries.ofPowerSeries ℤ k u) 0).carrier.carrier) ↔
      d = algebraMap k F (PowerSeries.constantCoeff u / 2) * z ^ 2 := by
  rw [L.weilObject_mem]
  have hz : (L.ratValue 0).val ≤ vfValue (E.LF.ι (HahnSeries.C z)) := by
    rw [L.ratValue_zero]
    by_cases h : z = 0
    · rw [h, map_zero, map_zero]
      exact (lt_vfValue_zero_w 1).le
    · rw [E.LF.vfValue_ι (HahnSeries.C_ne_zero h), HahnSeries.order_C, zpow_zero]
  simp only [hz, true_and]
  let c : LaurentSeries k := HahnSeries.ofPowerSeries ℤ k u
  let cF : LaurentSeries F := c.map (algebraMap k F)
  let s : LaurentSeries F := HahnSeries.C d - HahnSeries.C (z ^ 2 / 2) * cF
  have hmap : E.LF.ι s = E.LF.ι (HahnSeries.C d) - L.ι c * E.LF.ι (HahnSeries.C z) ^ 2 / 2 := by
    rw [← E.comp c]
    simp only [s, map_sub, map_mul, map_div₀, map_pow, map_ofNat]
    ring
  change (1 : Gamma M).val < vfValue (_ - L.ι c * _ ^ 2 / 2) ↔ _
  rw [← hmap, val_gt_one_iff_coeff_zero E.LF s]
  · have hc0 : cF.coeff 0 = algebraMap k F (PowerSeries.constantCoeff u) := by
      change algebraMap k F ((HahnSeries.ofPowerSeries ℤ k u).coeff (0 : ℕ)) = _
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]
    change (HahnSeries.C d - HahnSeries.C (z ^ 2 / 2) * cF).coeff 0 = 0 ↔ _
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single_same,
      HahnSeries.coeff_single_zero_mul, hc0, sub_eq_zero]
    simp only [map_div₀, map_ofNat]
    rw [show z ^ 2 / 2 * algebraMap k F (PowerSeries.constantCoeff u) =
      algebraMap k F (PowerSeries.constantCoeff u) / 2 * z ^ 2 by ring]
  · intro n hn
    have hc : cF.coeff n = 0 := by
      change algebraMap k F (c.coeff n) = 0
      rw [coeff_neg u hn, map_zero]
    change (HahnSeries.C d - HahnSeries.C (z ^ 2 / 2) * cF).coeff n = 0
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single_of_ne hn.ne, HahnSeries.coeff_single_zero_mul, hc, mul_zero, sub_zero]

private theorem locus_spec (u : PowerSeries k) (r : ℚ)
    (v : Fin twoResidueBox.dim → AlgebraicClosure k) :
    tuplePoint (k := k) v ∈
      L.coeffSetB (n := 0) (L.weilObject (HahnSeries.ofPowerSeries ℤ k u) 0)
        twoResidueBox 0 1 Fin.elim0 r ↔
      r = 0 ∧ v (residueIdx 0) =
        algebraMap k (AlgebraicClosure k) (PowerSeries.constantCoeff u / 2) * v (residueIdx 1) ^ 2 := by
  let F := AlgebraicClosure k
  let E := Ext.algebraicClosure (L := L)
  let c : LaurentSeries k := HahnSeries.ofPowerSeries ℤ k u
  let X := L.weilObject c 0
  let z : (i : Fin 2) → Fin (twoResidueBox.hi i - twoResidueBox.lo i).toNat → F :=
    fun i _ => v (residueIdx i)
  let z' : Fin 0 → Fin ((1 : ℤ) - 0).toNat → F := Fin.elim0
  let ξ : Fin X.labels → F := Fin.elim0
  have hv : jetCoordsB (n := 0) (r := X.labels) twoResidueBox 0 1 z z' ξ = v := by
    funext j
    obtain ⟨i, rfl⟩ := residueIdx_surjective j
    change jetCoordsB (n := 0) (r := X.labels) twoResidueBox 0 1 z z' ξ
      (Fin.castAdd X.labels (Fin.castAdd (0 * ((1 : ℤ) - 0).toNat) (residueIdx i))) = _
    simp only [jetCoordsB, Fin.append_left, residueIdx, Box.idx, z]
    fin_cases i <;> rfl
  have hs := (L.coeffSetB_spec (n := 0) X twoResidueBox 0 1 Fin.elim0 r).2 F E z z' ξ
  rw [hv] at hs
  change tuplePoint (k := k) v ∈ L.coeffSetB (n := 0) X twoResidueBox 0 1 Fin.elim0 r ↔ _
  rw [hs]
  let pt := jetPointB E twoResidueBox 0 1 (Fin.elim0 : Fin X.labels → WithTop ℤ) z z' ξ
  have hpt : pt.1 = ![E.LF.ι (HahnSeries.C (v (residueIdx 0))),
      E.LF.ι (HahnSeries.C (v (residueIdx 1)))] := by
    funext i
    have hj (j : Fin 2) : pt.1 (Fin.castAdd 0 j) = E.LF.ι (HahnSeries.C (v (residueIdx j))) := by
      simp only [pt, jetPointB, Fin.append_left, jetTuple, z]
      rw [twoResidueBox_hi, twoResidueBox_lo]
      change E.LF.ι (∑ a : Fin 1, HahnSeries.single ((0 : ℤ) + (a : ℕ)) (v (residueIdx j))) = _
      rw [Fin.sum_univ_one]
      simp [HahnSeries.C_apply]
    fin_cases i
    · exact hj 0
    · exact hj 1
  have hm : pt ∈ X.carrier.carrier ↔
      v (residueIdx 0) = algebraMap k F (PowerSeries.constantCoeff u / 2) * v (residueIdx 1) ^ 2 := by
    change (pt.1, pt.2) ∈ X.carrier.carrier ↔ _
    rw [hpt, ← L.residue_membership E u]
    exact ⟨fun h => ⟨pt.2, h⟩, fun ⟨s, h⟩ => by
      have he : s = pt.2 := funext fun i => i.elim0
      rwa [← he]⟩
  refine ⟨fun ⟨_, _, h, hf⟩ => ⟨?_, hm.mp h⟩, fun ⟨hr, h⟩ => ?_⟩
  · exact E.LF.ratValue_injective (hf.symm.trans E.LF.ratValue_zero.symm)
  · exact ⟨fun i => i.elim0, fun i => i.elim0, hm.mpr h, hr ▸ E.LF.ratValue_zero.symm⟩

private theorem phaseClass_eq (u : PowerSeries k) :
    let a : k := PowerSeries.constantCoeff u / 2
    let iz := residueBox.idx 0 ⟨0, by decide⟩
    L.muExpRelOf (L.weilRep (HahnSeries.ofPowerSeries ℤ k u) 0) residueBox
        0 1 (by omega) (by omega) (by omega) 0 1 =
      Kι _ true (K0.push (ConsSet.Hom.id (coeffSpace residueBox))
        (K0.phased (coeffSpace residueBox) (MvPolynomial.C a * MvPolynomial.X iz ^ 2)
          (fun h => Bool.noConfusion h))) := by
  intro a iz
  let X := L.weilObject (HahnSeries.ofPowerSeries ℤ k u) 0
  let ρ := L.coeffProjB (n := 0) X twoResidueBox 0 1 Fin.elim0 0
  let C : ConsSet k := ⟨twoResidueBox.dim, L.coeffSetB (n := 0) X twoResidueBox 0 1 Fin.elim0 0,
    (L.coeffSetB_spec (n := 0) X twoResidueBox 0 1 Fin.elim0 0).1⟩
  let π := dropPhase (k := k) 0 1 (by omega) residueBox
  let φ := MvPolynomial.C a * MvPolynomial.X iz ^ 2
  have hsingle : L.relClassObj (n := 0) X twoResidueBox 0 1 = Kι _ false (K0.consClass ρ) := by
    unfold relClassObj
    let γ₀ : Fin X.labels → WithTop ℤ := Fin.elim0
    rw [finsum_eq_single (a := (γ₀, (0 : ℚ)))]
    · change Kι _ false (K0.consClass ρ) * KL _ false _ = _
      simp [KR.L_zero_eq_one]
    · rintro ⟨γ, r⟩ hne
      have hr : r ≠ 0 := fun hr => hne (Prod.ext (funext fun i => i.elim0) hr)
      have he : L.coeffSetB (n := 0) X twoResidueBox 0 1 γ r = ∅ := by
        have hγ : γ = Fin.elim0 := funext fun i => i.elim0
        subst γ
        apply constructible_eq_of_tuplePoints (k := k) (𝕂 := AlgebraicClosure k) _ _
          (L.coeffSetB_spec (n := 0) X twoResidueBox 0 1 Fin.elim0 r).1 IsConstructible.empty
        intro v
        simp only [Set.mem_empty_iff_false, iff_false]
        exact fun h => hr ((L.locus_spec u r v).mp h).1
      rw [K0.consClass_empty _ he, map_zero, zero_mul]
  have hrel : L.relClass (L.weilRep (HahnSeries.ofPowerSeries ℤ k u) 0) twoResidueBox 0 1 =
      Kι _ false (K0.consClass ρ) := by
    change (L.relClassObj (n := 0) X twoResidueBox 0 1 + 0) - 0 = _
    simpa using hsingle
  unfold muExpRelOf
  rw [hrel, phase_idx]
  have hone : KL (coeffSpace (k := k) residueBox) true (1 - (1 : ℤ)) = 1 := by
    simp [KR.L_zero_eq_one]
  rw [hone, one_mul]
  change Kι _ true (K0.phasePush π (MvPolynomial.X (residueIdx 0)) (K0.consClass ρ)) = _
  congr 1
  have hpull : ρ.hom.appTop.hom (polyPhase (MvPolynomial.X (residueIdx 0))) =
      polyPhase (MvPolynomial.X (residueIdx 0)) := by
    change (renameMap (k := k) (fun i : Fin twoResidueBox.dim =>
      Fin.castAdd 0 (Fin.castAdd 0 i))).appTop.hom (polyGlobal (MvPolynomial.X (residueIdx 0))) = _
    rw [renameMap_appTop_polyGlobal, MvPolynomial.rename_X]
    rfl
  rw [K0.phasePush_consClass π ρ _ _ hpull]
  -- Parametrize the coefficient locus by the residue coordinate of x.
  let fAlg : MvPolynomial (Fin twoResidueBox.dim) k →ₐ[k] MvPolynomial (Fin residueBox.dim) k :=
    MvPolynomial.aeval (fun j : Fin C.dim => if j = residueIdx 0 then φ else MvPolynomial.X iz)
  let f : Aff k residueBox.dim ⟶ Aff k C.dim := Spec.map (CommRingCat.ofHom fAlg.toRingHom)
  have hne : residueIdx 1 ≠ residueIdx 0 := fun h => by
    have := residueIdx_injective h
    omega
  have hiz (i : Fin residueBox.dim) : i = iz := by
    apply Fin.ext
    have hi := i.isLt
    have hz := iz.isLt
    have := residueBox_dim
    omega
  have hf_alg : fAlg.comp (MvPolynomial.rename (fun _ : Fin residueBox.dim => residueIdx 1)) =
      AlgHom.id k (MvPolynomial (Fin residueBox.dim) k) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [fAlg, hne, hiz j]
  have hf_surj : Function.Surjective fAlg := by
    intro p
    exact ⟨MvPolynomial.rename (fun _ : Fin residueBox.dim => residueIdx 1) p,
      congrArg (fun g : MvPolynomial (Fin residueBox.dim) k →ₐ[k] _ => g p) hf_alg⟩
  have hf_closed : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ hf_surj
  have hf_over : f ≫ (ρ.comp π).hom = (ConsSet.Hom.id (coeffSpace residueBox)).hom := by
    change f ≫ (renameMap (fun i : Fin twoResidueBox.dim => Fin.castAdd 0 (Fin.castAdd 0 i)) ≫
      renameMap (Box.appendRightIdx residueBox residueBox)) = 𝟙 _
    rw [renameMap_comp]
    have hcomp : (fun i : Fin twoResidueBox.dim => Fin.castAdd 0 (Fin.castAdd 0 i)) ∘
        Box.appendRightIdx residueBox residueBox = fun _ => residueIdx 1 := by
      funext i
      exact residue_projection i
    rw [hcomp]
    unfold f renameMap
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom hf_alg)
  have hf_phase : f.appTop.hom (polyPhase (MvPolynomial.X (residueIdx 0))) = polyPhase φ := by
    change (Spec.map (CommRingCat.ofHom fAlg.toRingHom)).appTop.hom
      (polyGlobal (MvPolynomial.X (residueIdx 0))) = polyGlobal φ
    rw [specMap_appTop_polyGlobal]
    simp [fAlg]
  have him : C.carrier = f '' (coeffSpace (k := k) residueBox).carrier := by
    have him_cons : IsConstructible (f '' (Set.univ : Set (Aff k residueBox.dim))) := by
      rw [Set.image_univ]
      exact isConstructible_range_immersion f
    apply constructible_eq_of_tuplePoints (k := k) (𝕂 := AlgebraicClosure k) _ _
      C.isConstructible him_cons
    intro v
    change tuplePoint (k := k) v ∈ L.coeffSetB (n := 0) X twoResidueBox 0 1 Fin.elim0 0 ↔
      tuplePoint (k := k) v ∈ f '' Set.univ
    refine (L.locus_spec u 0 v).trans ?_
    constructor
    · rintro ⟨_, heq⟩
      refine ⟨tuplePoint (k := k) (fun _ => v (residueIdx 1)), Set.mem_univ _, ?_⟩
      change f (tuplePoint (k := k) (fun _ => v (residueIdx 1))) = tuplePoint (k := k) v
      unfold f
      rw [specMap_algHom_tuplePoint]
      congr 1
      funext j
      obtain ⟨i, rfl⟩ := residueIdx_surjective j
      fin_cases i
      · simpa [fAlg, φ, a] using heq.symm
      · simp [fAlg, hne]
    · rintro ⟨p, _, hp⟩
      refine ⟨rfl, ?_⟩
      change f p = tuplePoint (k := k) v at hp
      let g := MvPolynomial.X (residueIdx 0) - MvPolynomial.C a * MvPolynomial.X (residueIdx 1) ^ 2
      have hker : fAlg g = 0 := by
        have hconst : fAlg (MvPolynomial.C a) = MvPolynomial.C a := fAlg.commutes a
        simp only [g, map_sub, map_mul, map_pow, hconst]
        simp [fAlg, φ, hne]
      have hm : g ∈ (f p).asIdeal := by
        change fAlg g ∈ p.asIdeal
        rw [hker]
        exact p.asIdeal.zero_mem
      rw [hp] at hm
      change MvPolynomial.aeval (v : Fin twoResidueBox.dim → AlgebraicClosure k) g = 0 at hm
      have heval : v (residueIdx 0) =
          MvPolynomial.aeval v (MvPolynomial.C a) * v (residueIdx 1) ^ 2 := by
        simpa only [g, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, sub_eq_zero] using hm
      exact heval.trans (congrArg (fun b : AlgebraicClosure k => b * v (residueIdx 1) ^ 2)
        ((MvPolynomial.aeval v).commutes a))
  exact (K0.phased_closedImmersion_image (ConsSet.Hom.id (coeffSpace residueBox))
    (ρ.comp π) f hf_over him φ (MvPolynomial.X (residueIdx 0)) hf_phase).symm

private def weilResidueData (u : PowerSeries k) (hu : IsUnit u) :
    L.WorkData (L.weilFn (HahnSeries.ofPowerSeries ℤ k u) 0) residueBox where
  F := L.weilIRep (HahnSeries.ofPowerSeries ℤ k u) 0
  hF := rfl
  R := L.weilRep (HahnSeries.ofPowerSeries ℤ k u) 0
  hR := rfl
  lΦ := 0
  HΦ := 1
  hΦ := by omega
  hl := by omega
  hH := by omega
  l' := 0
  N := 1
  works := by
    let c : LaurentSeries k := HahnSeries.ofPowerSeries ℤ k u
    have hc0 : c.coeff 0 ≠ 0 := by
      change (HahnSeries.ofPowerSeries ℤ k u).coeff (0 : ℕ) ≠ 0
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]
      exact (PowerSeries.isUnit_iff_constantCoeff.mp hu).ne_zero
    have hc : c.order = 0 := by
      apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc0)
      exact le_of_not_gt (fun h => (HahnSeries.coeff_order_eq_zero.not.mpr
        (HahnSeries.ne_zero_of_coeff_ne_zero hc0)) (coeff_neg u h))
    have hW : L.WorksB (L.weilPintRep c 0) residueBox 0 1 :=
      L.weilPintRep_worksB c 0 0 1 (by omega) (by norm_num) (by norm_num)
        (by rw [hc]; norm_num) (by rw [hc]; norm_num) (by rw [hc]; norm_num)
    have hX : L.IsCutoffB (n := 1) (L.weilObject c 0) residueBox 0 1 := by
      have hp := hW ⟨1 + 0, L.weilPintObj c 0⟩ (by
        simp [weilPintRep, Bounded.Rep.pint, Bounded.HomRep.pint, weilRep, weilPintObj])
      change L.IsCutoffB (n := 1) (L.weilPintObj c 0) residueBox 0 1 at hp
      have he : L.weilPintObj c 0 = L.weilObject c 0 :=
        Bounded.permObj_finCongr (Nat.add_assoc 1 1 0) (L.weilObject c 0)
      rwa [he] at hp
    intro Y hY
    have hY' : Y = ⟨0, L.weilObject c 0⟩ := by
      simpa [weilRep, weilObject] using hY
    subst Y
    refine ⟨hX.1, ?_, ?_⟩
    · intro p hp
      have h := hX.2.1 p hp
      constructor
      · intro i
        fin_cases i
        · exact h.1 0
        · exact h.2 0
      · intro i
        exact i.elim0
    · intro x y s hy _
      refine hX.2.2 x y s ?_ (fun i => ?_)
      · intro i
        fin_cases i
        exact hy 0
      · fin_cases i
        exact hy 1

/-- **Example 4.12.** The phase class over the constant coefficient of `x` for the Weil
representative, multiplied by the weight `𝕃^{-1/2}` of one `x`-jet at cutoff `1`. -/
def weilRelativeClass (u : PowerSeries k) (hu : IsUnit u) :
    KExp (coeffSpace (k := k) (Box.const 1 0 1 (by omega))) :=
  KL _ true (-1 / 2) * L.muExpRel (L.weilFn (HahnSeries.ofPowerSeries ℤ k u) 0) residueBox
    ⟨L.weilResidueData u hu⟩

/-- **Example 4.12, the relative Weil class.** Assume (i) `k` has characteristic zero and
(ii) `u ∈ k⟦t⟧ˣ` has residue `ū`. Over the coefficient line `D = 𝔸¹_k` of the constant term
`z` in `x`, the representative `(d, x) ↦ 𝟙_{u x²/2 + 𝔐}(d)` on `𝒪` gives
```text
I_{Φ/D} = 𝕃^{-1/2} [D ⟶ D, ū z²/2].
```
The box `[0,1)` records the constant coefficients of `d` and `x`. The encoding
`weilRelativeClass` uses `muExpRel` to assign phase `d₀` while keeping the base
coordinate `z`, and includes the jet weight from the relative integration formula.
The map to the base on the right is the identity. -/
theorem example_4_12_weil_relative (u : PowerSeries k) (hu : IsUnit u) :
    let B := Box.const 1 0 1 (by omega)
    let D := coeffSpace (k := k) B
    let φ := MvPolynomial.C (PowerSeries.constantCoeff u / 2) *
      MvPolynomial.X (B.idx 0 ⟨0, by decide⟩) ^ 2
    L.weilRelativeClass u hu = KL D true (-1 / 2) * Kι D true
      (K0.push (ConsSet.Hom.id D) (K0.phased D φ (fun h => Bool.noConfusion h))) := by
  intro B D φ
  unfold weilRelativeClass
  rw [L.proposition_4_15_1_indep _ _ _ (L.weilResidueData u hu)]
  change KL D true (-1 / 2) * L.muExpRelOf (L.weilRep (HahnSeries.ofPowerSeries ℤ k u) 0)
    B 0 1 (by omega) (by omega) (by omega) 0 1 = _
  rw [L.phaseClass_eq u]

end SpecializingHK.PaperIII.Section4.LaurentSetting
