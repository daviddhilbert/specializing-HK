import SpecializingHK.PaperIII.Section3.FamilyKCC
import SpecializingHK.PaperIII.Section3.FamilyKRC
import SpecializingHK.PaperIII.Section3.UltraAuxUnit

/-!
# Auxiliary lemmas for `FamilyKCCLaws`

Proves the remaining laws of Paper III, Proposition 3.5 for definable families:
* Section 1: local character-sum identities, `KRCFamily p 1 ↔ KCCFamily p 0` conversions, and
  injectivity of `integralIFn T 0`;
* Section 2: `proposition_3_5_3_family_aux` (Proposition 3.5 (3) for families);
* Section 3: `proposition_3_5_4_family_a_aux` and `proposition_3_5_4_family_b_aux`
  (Proposition 3.5 (4) for families: KRC compatibility and `kccExp`);
* Section 4: `proposition_3_5_5_family_integral_aux` (Proposition 3.5 (5) integrals for families).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section3 DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace SpecializingHK.PaperIII.Section3.FamilyKCCLawsAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi fracIdeal lt_ord_iff_add_one_le_ord)
open SpecializingHK.PaperII.Section5.CertificateCodes
open SpecializingHK.PaperIII.Section3.SchwartzAux
open SpecializingHK.PaperIII.Section3.SchwartzFamiliesAux
open SpecializingHK.PaperIII.Section3.FamilyKCCAux

/-! ### Section 1: Local character sums, `IFn T 0`, and `KRCFamily p 1 ↔ KCCFamily p 0` -/

section Helpers

theorem append_elim0 {α : Type*} (d : Fin 1 → α) :
    Fin.append d (Fin.elim0 : Fin 0 → α) = d := by
  funext i
  fin_cases i
  exact Fin.append_left d Fin.elim0 0

section LocalChar

variable {K : Type} [Field K] [ValuativeRel K]

theorem spPsi_indicator_mm (c : ℝ) {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) :
    spPsi (fun d => if d ∈ maxIdeal K then c else 0) ψ = (c : ℂ) := by
  have hterm : ∀ d : K ⧸ mmSub K,
      ((if Quotient.out d ∈ maxIdeal K then c else 0 : ℝ) : ℂ) * ψ (Quotient.out d) =
        if d = 0 then (c : ℂ) else 0 := by
    intro d
    have hiff : Quotient.out d ∈ maxIdeal K ↔ d = 0 := by
      change Quotient.out d ∈ mmSub K ↔ d = 0
      have hmk : (QuotientAddGroup.mk (Quotient.out d) : K ⧸ mmSub K) = d := Quotient.out_eq d
      rw [← QuotientAddGroup.eq_zero_iff, hmk]
    by_cases hd : d = 0
    · subst hd
      have hm : Quotient.out (0 : K ⧸ mmSub K) ∈ maxIdeal K := hiff.mpr rfl
      simp only [hm, ↓reduceIte, hψ.1 _ hm, mul_one]
    · have hm : Quotient.out d ∉ maxIdeal K := fun h => hd (hiff.mp h)
      simp only [hd, hm, ↓reduceIte, Complex.ofReal_zero, zero_mul]
  unfold spPsi
  simp_rw [hterm]
  rw [finsum_eq_sum_of_support_subset _ (s := {0}) (fun d hd => by
    simp only [Finset.coe_singleton, Set.mem_singleton_iff]
    by_contra hne
    exact hd (by simp [hne]))]
  simp

theorem spPsi_indicator_translate_mm (a : K) {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) :
    spPsi (fun d => if d - a ∈ maxIdeal K then (1 : ℝ) else 0) ψ = ψ a := by
  let d₀ : K ⧸ mmSub K := QuotientAddGroup.mk a
  have hout_sub : Quotient.out d₀ - a ∈ maxIdeal K := by
    have hmk : (QuotientAddGroup.mk (Quotient.out d₀) : K ⧸ mmSub K) = QuotientAddGroup.mk a :=
      Quotient.out_eq d₀
    have hmem : -Quotient.out d₀ + a ∈ mmSub K := QuotientAddGroup.eq.mp hmk
    have hneg := (mmSub K).neg_mem hmem
    change Quotient.out d₀ - a ∈ mmSub K
    simpa [sub_eq_add_neg, add_comm] using hneg
  have hterm : ∀ d : K ⧸ mmSub K,
      ((if Quotient.out d - a ∈ maxIdeal K then (1 : ℝ) else 0 : ℝ) : ℂ) * ψ (Quotient.out d) =
        if d = d₀ then ψ a else 0 := by
    intro d
    have hiff : Quotient.out d - a ∈ maxIdeal K ↔ d = d₀ := by
      change Quotient.out d - a ∈ mmSub K ↔ d = QuotientAddGroup.mk a
      constructor
      · intro h
        have hneg : -Quotient.out d + a ∈ mmSub K := by
          have := (mmSub K).neg_mem h
          simpa [sub_eq_add_neg, add_comm] using this
        have hmk : (QuotientAddGroup.mk (Quotient.out d) : K ⧸ mmSub K) = QuotientAddGroup.mk a :=
          QuotientAddGroup.eq.mpr hneg
        simpa only [Quotient.out_eq] using hmk
      · rintro rfl
        exact hout_sub
    by_cases hd : d = d₀
    · subst hd
      have hm : Quotient.out d₀ - a ∈ maxIdeal K := hiff.mpr rfl
      simp only [hm, ↓reduceIte, Complex.ofReal_one, one_mul]
      rw [show Quotient.out d₀ = a + (Quotient.out d₀ - a) by ring,
        AddChar.map_add_eq_mul, hψ.1 _ hm, mul_one]
    · have hm : Quotient.out d - a ∉ maxIdeal K := fun h => hd (hiff.mp h)
      simp only [hd, hm, ↓reduceIte, Complex.ofReal_zero, zero_mul]
  unfold spPsi
  simp_rw [hterm]
  rw [finsum_eq_sum_of_support_subset _ (s := {d₀}) (fun d hd => by
    simp only [Finset.coe_singleton, Set.mem_singleton_iff]
    by_contra hne
    exact hd (by simp [hne]))]
  simp

end LocalChar

section AmbientHelpers

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

theorem firstInv_of_inv {T : Setting M} {W : Set (VF M)} {F : T.Fun 1} (h : Inv T W F) :
    FirstInv (n := 0) T W F := by
  intro d d' a hd
  have ha : a = Fin.elim0 := funext fun i => i.elim0
  subst ha
  rw [append_elim0, append_elim0]
  exact h d d' hd

theorem ifn0_eq_of_integralIFn_eq {T : Setting M} {u v : IFn T 0}
    (h : integralIFn T 0 u = integralIFn T 0 v) : u = v := by
  obtain ⟨U, rfl⟩ := Submodule.Quotient.mk_surjective (irepO T 0) u
  obtain ⟨V, rfl⟩ := Submodule.Quotient.mk_surjective (irepO T 0) v
  rw [integralIFn_mk, integralIFn_mk] at h
  have hmem : (⟨leb U.1, leb_inv U.2⟩ : FnOmega T) - ⟨leb V.1, leb_inv V.2⟩ ∈ fnVOIdeal T :=
    Ideal.Quotient.eq.mp h
  have hinv : Inv T ooSet (leb U.1 - leb V.1) := hmem
  rw [leb, leb, pint_zero, pint_zero] at hinv
  exact (Submodule.Quotient.eq (irepO T 0)).mpr (firstInv_of_inv hinv)

/-- View a `KRCFamily p 1` as a `KCCFamily p 0`. -/
def krcToKCC0 {p : ℕ} (H : KRCFamily p 1) : KCCFamily p 0 where
  r := H.r
  k := H.k
  ε := H.ε
  hε := H.hε
  code := H.code
  qf := H.qf

/-- View a `KCCFamily p 0` as a `KRCFamily p 1`. -/
def kcc0ToKRC {p : ℕ} (H : KCCFamily p 0) : KRCFamily p 1 where
  r := H.r
  k := H.k
  ε := H.ε
  hε := H.hε
  code := H.code
  qf := H.qf

theorem krcToKCC0_coeff {p : ℕ} (H : KRCFamily p 1) (L : PointedLocalField)
    (c : Fin p → L.carrier) (d : L.carrier) :
    familyCoeff (krcToKCC0 H) L c d Fin.elim0 = H.loc L c ![d] := by
  unfold familyCoeff krcToKCC0 KRCFamily.loc
  simp only [append_elim0]

theorem kcc0ToKRC_loc {p : ℕ} (H : KCCFamily p 0) (L : PointedLocalField)
    (c : Fin p → L.carrier) (d : L.carrier) :
    (kcc0ToKRC H).loc L c ![d] = familyCoeff H L c d Fin.elim0 := by
  unfold familyCoeff kcc0ToKRC KRCFamily.loc
  simp only [append_elim0]

theorem krcToKCC0_representsAt (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    {p : ℕ} {H : KRCFamily p 1} {c : Fin p → VF M} {T : Setting M} {Φ : FnOmega T}
    (hH : H.RepresentsAt hc ϖ c T Φ.1) :
    (krcToKCC0 H).RepresentsAt hc ϖ c T
      (Submodule.Quotient.mk (⟨Φ.1, firstInv_of_inv Φ.2⟩ : IRep T 0)) := by
  obtain ⟨X, hrep, hreal⟩ := hH
  exact ⟨X, ⟨Φ.1, firstInv_of_inv Φ.2⟩, rfl, hrep.symm, hreal⟩

end AmbientHelpers

end Helpers

/-! ### Section 2: Proposition 3.5 (3) for definable families -/

section Prop353

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem cM_zero_eq_id : cM 0 = (id : Fin ((1 + 0) + (1 + 0)) → Fin ((1 + 0) + 1)) := by
  funext x
  fin_cases x <;> rfl

theorem mulFun_eq_starFun (T : Setting M) (f g : T.Fun 1) :
    mulFun (n := 0) T g f = starFun T f g := by
  have hpre : mulPre (n := 0) T g f = prodFun T g f := by
    refine Setting.Fun.ext fun p => Agr.eq ?_
    have h := pullFun_value (cM 0) cM_surjective (prodFun T g f) p
    have hp : p ∘ cM 0 = p := by rw [cM_zero_eq_id, Function.comp_id]
    rwa [hp] at h
  have hint : mulInt (n := 0) T g f = shearFun T (prodFun T g f) := by
    unfold mulInt shearFun
    rw [hpre]
    rfl
  unfold mulFun starFun convFun
  rw [hint]

theorem qMulFamily_krc_representsAt (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (S : PaperBase M) {p : ℕ} (c : Fin p → VF M)
    (Φ Ψ : FnOmega (settingAt hc S c)) (H G : KRCFamily p 1)
    (hH : H.RepresentsAt hc ϖ c (settingAt hc S c) Φ.1)
    (hG : G.RepresentsAt hc ϖ c (settingAt hc S c) Ψ.1) :
    (kcc0ToKRC (qMulFamily (krcToKCC0 G) (krcToKCC0 H))).RepresentsAt hc ϖ c
      (settingAt hc S c) (Φ * Ψ).1 := by
  let Tc := settingAt hc S c
  let H' := krcToKCC0 H
  let G' := krcToKCC0 G
  obtain ⟨XH, hrepH, hrealH⟩ := hH
  obtain ⟨XG, hrepG, hrealG⟩ := hG
  let Z (u : Fin (G'.r * H'.r)) :
      DiamondCategory.VFObject (Tc.C.base : Set M) (1 + (qMulFamily G' H').k u) :=
    Bounded.mulObj hc
      (Bounded.permObj (finCongr (Nat.add_assoc (1 + 0) 1 (G'.k (convIdx u).1 + H'.k (convIdx u).2)))
        ((mulUnaryTransport Tc 0).push (G'.k (convIdx u).1 + H'.k (convIdx u).2)
          (Bounded.pullObj Tc.C.model00 hc Tc.C.uncountable Tc.C.saturated modelValued_compatible
            (liftC (cM 0) (G'.k (convIdx u).1 + H'.k (convIdx u).2))
            (liftC_surjective (cM 0) cM_surjective _)
            (prodObj hc (XG (convIdx u).1) (XH (convIdx u).2)))))
      (closedUnitObjT Tc)
  refine ⟨Z, ?_, ?_⟩
  · have hmul := mulFun_signedRep (n := 0) Tc G'.k G'.ε G'.hε XG H'.k H'.ε H'.hε XH
    dsimp only [G', H', krcToKCC0] at hmul
    rw [hrepG, hrepH, mulFun_eq_starFun] at hmul
    exact hmul.symm
  · intro u C hC
    change (paramMulObjCode (mulPintCode G' H' u) codeO).RealizesIn hc C.base ϖ (vfAssign c) _
    refine paramMulObjCode_realizesIn hc ϖ c _ _ _ _ C hC ?_
      (codeO_realizesIn_any hc ϖ S Tc C hC)
    apply reindexParamCode_realizesIn_pint
    apply mulShearCode_realizesIn hc ϖ Tc c
    apply paramPullCode_realizesIn Tc ϖ (cM 0) cM_surjective c
    exact paramExtProdCode_realizesIn hc ϖ c _ _ _ _ C hC
      (hrealG (convIdx u).1 C hC) (hrealH (convIdx u).2 C hC)

set_option maxHeartbeats 1600000 in
theorem proposition_3_5_3_family_aux
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {p : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (Φ Ψ : (c : Fin p → VF M) → FnOmega (settingAt hc S c)) (H G Hm : KRCFamily p 1)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (Φ c).1)
    (hG : ∀ c, Holds ϖ γ (vfAssign c) → G.RepresentsAt hc ϖ c (settingAt hc S c) (Ψ c).1)
    (hHm : ∀ c, Holds ϖ γ (vfAssign c) → Hm.RepresentsAt hc ϖ c (settingAt hc S c) (Φ c * Ψ c).1) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
      (∀ a : L.carrier, Hm.loc L c ![a] =
        ∑ᶠ x : L.carrier ⧸ mmSub L.carrier, H.loc L c ![Quotient.out x] * G.loc L c ![a - Quotient.out x]) ∧
      ∀ ψ ∈ Psi L.carrier, spPsi (fun d => Hm.loc L c ![d]) ψ =
        spPsi (fun d => H.loc L c ![d]) ψ * spPsi (fun d => G.loc L c ![d]) ψ := by
  let H' : KCCFamily p 0 := krcToKCC0 H
  let G' : KCCFamily p 0 := krcToKCC0 G
  let Hm' : KCCFamily p 0 := krcToKCC0 Hm
  let Q : KCCFamily p 0 := qMulFamily G' H'
  let fΦ (c : Fin p → VF M) : IFn (settingAt hc S c) 0 :=
    Submodule.Quotient.mk ⟨(Φ c).1, firstInv_of_inv (Φ c).2⟩
  let fΨ (c : Fin p → VF M) : IFn (settingAt hc S c) 0 :=
    Submodule.Quotient.mk ⟨(Ψ c).1, firstInv_of_inv (Ψ c).2⟩
  let fΦΨ (c : Fin p → VF M) : IFn (settingAt hc S c) 0 :=
    Submodule.Quotient.mk ⟨(Φ c * Ψ c).1, firstInv_of_inv (Φ c * Ψ c).2⟩
  have hH' : ∀ c, Holds ϖ γ (vfAssign c) → H'.RepresentsAt hc ϖ c (settingAt hc S c) (fΦ c) :=
    fun c hcγ => krcToKCC0_representsAt hc ϖ (hH c hcγ)
  have hG' : ∀ c, Holds ϖ γ (vfAssign c) → G'.RepresentsAt hc ϖ c (settingAt hc S c) (fΨ c) :=
    fun c hcγ => krcToKCC0_representsAt hc ϖ (hG c hcγ)
  have hHm' : ∀ c, Holds ϖ γ (vfAssign c) → Hm'.RepresentsAt hc ϖ c (settingAt hc S c) (fΦΨ c) :=
    fun c hcγ => krcToKCC0_representsAt hc ϖ (hHm c hcγ)
  have hQ_krc : ∀ c, Holds ϖ γ (vfAssign c) →
      (kcc0ToKRC Q).RepresentsAt hc ϖ c (settingAt hc S c) (Φ c * Ψ c).1 :=
    fun c hcγ => qMulFamily_krc_representsAt hc ϖ S c (Φ c) (Ψ c) H G (hH c hcγ) (hG c hcγ)
  choose XH _ hrealH using hH
  choose XG _ hrealG using hG
  -- Bound 1: `Hm.loc = (kcc0ToKRC Q).loc`
  obtain ⟨N_ind, hN_ind⟩ := corollary_3_4_1_family_indep hc ϖ hU S hS γ hγ
    (fun c => (Φ c * Ψ c).1) Hm (kcc0ToKRC Q) hHm hQ_krc
  -- Bound 2 & 3: `𝔪_L`-invariance of `H'` and `G'`
  obtain ⟨N_mmH, hN_mmH⟩ := familyMMInv_eventually hc ϖ hU S hS γ hγ fΦ H' hH'
  obtain ⟨N_mmG, hN_mmG⟩ := familyMMInv_eventually hc ϖ hU S hS γ hγ fΨ G' hG'
  -- Bound 4, 5, 6: support bounds and finite quotient support of `H'`, `G'`, `Hm'`
  obtain ⟨N_suppH, hN_suppH⟩ := family_finite_support_eventually hc ϖ hU S hS γ hγ fΦ H' hH'
  obtain ⟨N_suppG, hN_suppG⟩ := family_finite_support_eventually hc ϖ hU S hS γ hγ fΨ G' hG'
  obtain ⟨N_suppHm, hN_suppHm⟩ := family_finite_support_eventually hc ϖ hU S hS γ hγ fΦΨ Hm' hHm'
  -- Bound 7: finiteness of `mulPairCode G' H' u` fibre volumes
  have hfin_pair (u : Fin (G'.r * H'.r)) := familyVolFinite_eventually hc ϖ hU S hS γ hγ
    (mulPairCode G' H' u) (mulPairCode_isQF G' H' u)
    (fun c => ((settingAt hc S c).C.base : Set M))
    (fun V c hSV hcV => extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hSV c hcV)
    (fun c hcM =>
      let Tc := settingAt hc S c
      (mulUnaryTransport Tc 0).push (G'.k (convIdx u).1 + H'.k (convIdx u).2)
        (Bounded.pullObj Tc.C.model00 hc Tc.C.uncountable Tc.C.saturated modelValued_compatible
          (liftC (cM 0) (G'.k (convIdx u).1 + H'.k (convIdx u).2))
          (liftC_surjective (cM 0) cM_surjective _)
          (prodObj hc (XG c hcM (convIdx u).1) (XH c hcM (convIdx u).2))))
    (fun c hcM C hC => by
      let Tc := settingAt hc S c
      apply mulShearCode_realizesIn hc ϖ Tc c
      apply paramPullCode_realizesIn Tc ϖ (cM 0) cM_surjective c
      exact paramExtProdCode_realizesIn hc ϖ c _ _ _ _ C hC
        (hrealG c hcM (convIdx u).1 C hC) (hrealH c hcM (convIdx u).2 C hC))
  choose N_finPair hN_finPair using hfin_pair
  -- Bound 8: finiteness of `mulPintCode G' H' u` fibre volumes
  have hfin_pint (u : Fin (G'.r * H'.r)) := familyVolFinite_eventually hc ϖ hU S hS γ hγ
    (mulPintCode G' H' u) (mulPintCode_isQF G' H' u)
    (fun c => ((settingAt hc S c).C.base : Set M))
    (fun V c hSV hcV => extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hSV c hcV)
    (fun c hcM =>
      let Tc := settingAt hc S c
      Bounded.permObj (finCongr (Nat.add_assoc (1 + 0) 1 (G'.k (convIdx u).1 + H'.k (convIdx u).2)))
        ((mulUnaryTransport Tc 0).push (G'.k (convIdx u).1 + H'.k (convIdx u).2)
          (Bounded.pullObj Tc.C.model00 hc Tc.C.uncountable Tc.C.saturated modelValued_compatible
            (liftC (cM 0) (G'.k (convIdx u).1 + H'.k (convIdx u).2))
            (liftC_surjective (cM 0) cM_surjective _)
            (prodObj hc (XG c hcM (convIdx u).1) (XH c hcM (convIdx u).2)))))
    (fun c hcM C hC => by
      let Tc := settingAt hc S c
      apply reindexParamCode_realizesIn_pint
      apply mulShearCode_realizesIn hc ϖ Tc c
      apply paramPullCode_realizesIn Tc ϖ (cM 0) cM_surjective c
      exact paramExtProdCode_realizesIn hc ϖ c _ _ _ _ C hC
        (hrealG c hcM (convIdx u).1 C hC) (hrealH c hcM (convIdx u).2 C hC))
  choose N_finPint hN_finPint using hfin_pint
  let N := max (max (max N_ind N_mmH) (max N_mmG N_suppH))
    (max (max N_suppG N_suppHm) (max (Finset.univ.sup N_finPair) (Finset.univ.sup N_finPint)))
  refine ⟨N, fun L hL c hcL => ?_⟩
  have hL_ind : N_ind < L.p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hL
  have hL_mmH : N_mmH < L.p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hL
  have hL_mmG : N_mmG < L.p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hL
  have hL_suppH : N_suppH < L.p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hL
  have hL_suppG : N_suppG < L.p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hL
  have hL_suppHm : N_suppHm < L.p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hL
  have hL_finPair (u : Fin (G'.r * H'.r)) : N_finPair u < L.p :=
    lt_of_le_of_lt ((Finset.le_sup (f := N_finPair) (Finset.mem_univ u)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hL
  have hL_finPint (u : Fin (G'.r * H'.r)) : N_finPint u < L.p :=
    lt_of_le_of_lt ((Finset.le_sup (f := N_finPint) (Finset.mem_univ u)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hL
  have hH_mm := hN_mmH L hL_mmH c hcL
  have hG_mm := hN_mmG L hL_mmG c hcL
  obtain ⟨jH, hjH, hfinH⟩ := hN_suppH L hL_suppH c hcL
  obtain ⟨_, _, hfinG⟩ := hN_suppG L hL_suppG c hcL
  obtain ⟨_, _, hfinHm⟩ := hN_suppHm L hL_suppHm c hcL
  have hconv (a : L.carrier) :
      Hm.loc L c ![a] =
        ∑ᶠ x : L.carrier ⧸ mmSub L.carrier,
          H.loc L c ![Quotient.out x] * G.loc L c ![a - Quotient.out x] := by
    rw [hN_ind L hL_ind c hcL ![a], kcc0ToKRC_loc]
    have hEqInt :
        (qInvSqrt L.carrier)⁻¹ *
          (∫ y : Fin 1 → L.carrier,
            familyCoeff H' L c (y 0) Fin.elim0 * familyCoeff G' L c (a - y 0) Fin.elim0
              ∂(dxMeasure L.carrier 1)) =
        familyCoeff Q L c a Fin.elim0 := by
      have hfun : (fun y : Fin 1 → L.carrier =>
            familyCoeff H' L c (y 0) Fin.elim0 * familyCoeff G' L c (a - y 0) Fin.elim0) =
          fun y => ∑ u : Fin (G'.r * H'.r),
            ((G'.ε (convIdx u).1 * H'.ε (convIdx u).2 : ℤ) : ℝ) *
              qInvSqrt L.carrier ^ (G'.k (convIdx u).1 + H'.k (convIdx u).2) *
              ((paramFibreCode (mulPairCode G' H' u)).volL L
                (Fin.append c (Fin.append (Fin.append ![a] Fin.elim0) y)) Fin.elim0).toReal := by
        funext y
        have hy : y = ![y 0] := funext fun j => by rw [Subsingleton.elim j 0]; rfl
        conv_rhs => rw [hy]
        simp only [mulPairCode]
        rw [sum_finProdFinEquiv (f := fun ij : Fin G'.r × Fin H'.r =>
          ((G'.ε ij.1 * H'.ε ij.2 : ℤ) : ℝ) *
            qInvSqrt L.carrier ^ (G'.k ij.1 + H'.k ij.2) *
            ((paramFibreCode (mulShearCode (paramPullCode (cM 0)
              (paramExtProdCode (G'.code ij.1) (H'.code ij.2))))).volL L
                (Fin.append c (Fin.append (Fin.append ![a] Fin.elim0) ![y 0])) Fin.elim0).toReal)]
        unfold familyCoeff
        rw [mul_comm, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [paramFibreCode_mulShearCode_volL, paramFibreCode_paramPullCode_volL, comp_cM,
          paramFibreCode_paramExtProdCode_volL _ _ (G'.qf i) (H'.qf j),
          ENNReal.toReal_mul, pow_add, Int.cast_mul]
        ring
      rw [hfun]
      rw [integral_paramFibre_signedPint
        (fun u : Fin (G'.r * H'.r) => G'.k (convIdx u).1 + H'.k (convIdx u).2)
        (fun u : Fin (G'.r * H'.r) => G'.ε (convIdx u).1 * H'.ε (convIdx u).2)
        (mulPairCode G' H') (mulPairCode_isQF G' H') L c (Fin.append ![a] Fin.elim0)
        (fun u y => hN_finPair u L (hL_finPair u) c hcL (Fin.append (Fin.append ![a] Fin.elim0) y))
        (fun u => hN_finPint u L (hL_finPint u) c hcL (Fin.append ![a] Fin.elim0))]
      rw [Finset.mul_sum]
      unfold familyCoeff
      refine Finset.sum_congr rfl fun u _ => ?_
      change (qInvSqrt L.carrier)⁻¹ *
          (((G'.ε (convIdx u).1 * H'.ε (convIdx u).2 : ℤ) : ℝ) *
            qInvSqrt L.carrier ^ (1 + (G'.k (convIdx u).1 + H'.k (convIdx u).2)) *
            ((paramFibreCode (mulPintCode G' H' u)).volL L
              (Fin.append c (Fin.append ![a] Fin.elim0)) Fin.elim0).toReal) =
        ((G'.ε (convIdx u).1 * H'.ε (convIdx u).2 : ℤ) : ℝ) *
          qInvSqrt L.carrier ^ ((1 + (G'.k (convIdx u).1 + H'.k (convIdx u).2)) + 1) *
          ((paramFibreCode (Q.code u)).volL L
            (Fin.append c (Fin.append ![a] Fin.elim0)) Fin.elim0).toReal
      simp only [mul_assoc]
      rw [qMulCode_term_eq]
      ring
    rw [← hEqInt]
    have hstep := integral_dx1_mul_inv_qInvSqrt_eq_finsum L.carrier
      (f := fun y => familyCoeff H' L c y Fin.elim0 * familyCoeff G' L c (a - y) Fin.elim0)
      (fun y e he => by
        have h1 : a - (y + e) = (a - y) + (-e) := by ring
        rw [h1, hH_mm y e Fin.elim0 he, hG_mm (a - y) (-e) Fin.elim0 ((mmSub L.carrier).neg_mem he)])
      (jH + 1)
      (fun y hy => by
        have hnot : ¬ ((jH : WithTop ℤ) < ord L.carrier y) := fun hlt =>
          hy ((lt_ord_iff_add_one_le_ord L.carrier jH y).mp hlt)
        rw [hjH Fin.elim0 y hnot, zero_mul])
    simpa only [H', G', krcToKCC0_coeff] using hstep
  refine ⟨hconv, fun ψ hψ => ?_⟩
  have hfinH_loc : (Function.support fun q : L.carrier ⧸ mmSub L.carrier => H.loc L c ![Quotient.out q]).Finite := by
    simpa only [H', krcToKCC0_coeff] using hfinH Fin.elim0
  have hfinG_loc : (Function.support fun q : L.carrier ⧸ mmSub L.carrier => G.loc L c ![Quotient.out q]).Finite := by
    simpa only [G', krcToKCC0_coeff] using hfinG Fin.elim0
  have hfinHm_loc : (Function.support fun q : L.carrier ⧸ mmSub L.carrier => Hm.loc L c ![Quotient.out q]).Finite := by
    simpa only [Hm', krcToKCC0_coeff] using hfinHm Fin.elim0
  have hG_inv : ∀ d e : L.carrier, e ∈ maxIdeal L.carrier → G.loc L c ![d + e] = G.loc L c ![d] :=
    fun d e he => by simpa only [G', krcToKCC0_coeff] using hG_mm d e Fin.elim0 he
  exact spPsi_eq_mul_of_convolution hfinH_loc hfinG_loc hfinHm_loc hG_inv hconv hψ.1

end Prop353

/-! ### Section 3: Proposition 3.5 (4) for definable families -/

section Prop354

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! #### Part (a): compatibility with `KRC ⊆ KCC` -/

theorem codeM_realizesIn_any (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (S : PaperBase M) (T : Setting M) (C : GammaGroundContext M)
    (hC : (T.C.base : Set M) ⊆ (C.real : Set M)) :
    codeM.RealizesIn hc C.base ϖ noParams
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (Bounded.maxObj hc (T.C.base : Set M)))) := by
  have h := codeM_realizes hc S ϖ
  refine ⟨rfl, h.dom, fun _ => ⟨Fin.elim0, fun j => j.elim0, ?_⟩⟩
  exact (show (∏ j : Fin 0, Fin.elim0 j : DiamondIntegral.Section2.Gamma M) = 1 from
    Finset.prod_of_isEmpty _).symm

/-- Parameterized code for the maximal ideal `𝔐` with `p` unused VF parameters. -/
def paramCodeM (p : ℕ) : VFCode p 0 (1 + 0) :=
  relabelParams codeM (Sum.map Fin.elim0 id)

theorem paramCodeM_isQF (p : ℕ) : (paramCodeM p).IsQF :=
  relabelParams_qf codeM_isQF _

theorem paramCodeM_realizesIn (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (S : PaperBase M) (T : Setting M) {p : ℕ} (c : Fin p → VF M)
    (C : GammaGroundContext M) (hC : (T.C.base : Set M) ⊆ (C.real : Set M)) :
    (paramCodeM p).RealizesIn hc C.base ϖ (vfAssign c)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (Bounded.maxObj hc (T.C.base : Set M)))) := by
  apply relabelParams_realizesIn'
  have hno : vfAssign c ∘ Sum.map Fin.elim0 id = noParams := by
    funext u; rcases u with u | u <;> exact u.elim0
  rw [hno]
  exact codeM_realizesIn_any hc ϖ S T C hC

theorem paramFibreCode_paramCodeM_volL {p : ℕ} (L : PointedLocalField)
    (c : Fin p → L.carrier) (d : L.carrier) :
    (paramFibreCode (paramCodeM p)).volL L (Fin.append c ![d]) Fin.elim0 =
      if d ∈ maxIdeal L.carrier then (1 : ℝ≥0∞) else 0 := by
  let sel : Fin (0 + 1) → Fin (p + 1) :=
    Fin.addCases Fin.elim0 (fun j => Fin.natAdd p j)
  have heq : (paramFibreCode (paramCodeM p)).volL L (Fin.append c ![d]) Fin.elim0 =
      (relabelParams (paramFibreCode (p := 0) (m := 1) (k := 0) codeM) (Sum.map sel id)).volL L
        (Fin.append c ![d]) Fin.elim0 := by
    have hvars :
        paramFibreVars p 1 0 codeM.m ∘ Sum.map (Sum.map (Fin.elim0 : Fin 0 → Fin p) id) id =
          Sum.map (Sum.map sel id) id ∘ paramFibreVars 0 1 0 codeM.m := by
      funext u
      rcases u with (j | j) | (j | j)
      · exact j.elim0
      · exact j.elim0
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · fin_cases l; rfl
        · exact l.elim0
      · exact j.elim0
    unfold VFCode.volL
    congr 1; funext t
    have hdom : (paramFibreCode (paramCodeM p)).fibreL L (Fin.append c ![d]) Fin.elim0 t =
        (relabelParams (paramFibreCode (p := 0) (m := 1) (k := 0) codeM) (Sum.map sel id)).fibreL L
          (Fin.append c ![d]) Fin.elim0 t := by
      ext u
      change Holds L.pt ((codeM.dom.relabel _).relabel _) _ ↔ Holds L.pt ((codeM.dom.relabel _).relabel _) _
      simp only [Holds, Formula.realize_relabel, Function.comp_assoc]
      exact (congrArg (Formula.Realize (M := Pointed L.K L.pt) codeM.dom)
        (congrArg ((paramFibreCode (paramCodeM p)).assignL L (Fin.append c ![d]) Fin.elim0 u t ∘ ·) hvars)).to_iff
    rw [hdom]
    rfl
  rw [heq]
  have hvol : (relabelParams (paramFibreCode (p := 0) (m := 1) (k := 0) codeM) (Sum.map sel id)).volL L
        (Fin.append c ![d]) Fin.elim0 =
      (paramFibreCode (p := 0) (m := 1) (k := 0) codeM).volL L (Fin.append Fin.elim0 ![d]) Fin.elim0 := by
    apply relabelParams_vol
    funext u; rcases u with j | j
    · refine Fin.addCases (fun i => i.elim0) (fun i => ?_) j
      have hsel : sel (Fin.natAdd 0 i) = Fin.natAdd p i := Fin.addCases_right i
      change Sum.inl (Fin.append c ![d] (sel (Fin.natAdd 0 i))) =
        Sum.inl (Fin.append (Fin.elim0 : Fin 0 → L.carrier) ![d] (Fin.natAdd 0 i))
      rw [hsel, Fin.append_right, Fin.append_right]
    · exact j.elim0
  rw [hvol, paramFibreCode_codeM_volL]

/-- For `g : T.Fun 0`, its value at `Fin.elim0` base-changes back to `Setting.Fun.integral T g`. -/
theorem baseChangeKRC_value_zero_eq_integral (T : Setting M) (g : T.Fun 0)
    (hsub : Bounded.adjoinPt (T.C.base : Set M) Fin.elim0 ⊆ (T.C.base : Set M)) :
    Bounded.baseChangeKRC T.hc (ModelValueGroup M) hsub (Setting.Fun.value T g Fin.elim0) =
      Setting.Fun.integral T g := by
  induction g using Quotient.inductionOn with | _ R => ?_
  have hobj (X : Bounded.HomRep (M := M) (T.C.base : Set M) 0) :
      Bounded.baseChangeKRC T.hc (ModelValueGroup M) hsub
          (Bounded.valueAt T.hc (ModelValueGroup M) X.2 Fin.elim0) =
        Bounded.integral T.hc (ModelValueGroup M) (n := 0) (k := X.1) X.2 := by
    show Bounded.toKRC T.hc (ModelValueGroup M) (T.C.base : Set M)
        (Bounded.baseChange T.hc (ModelValueGroup M) hsub
          (Bounded.cls T.hc (Bounded.fibreObject X.2 Fin.elim0))) =
      Bounded.toKRC T.hc (ModelValueGroup M) (T.C.base : Set M) (Bounded.cls T.hc X.2)
    rw [Bounded.baseChange_cls, Bounded.ext_fibre_zero, Bounded.permObj_finCongr]
    exact congrArg _ (DiamondRing.ringClass_cast (ModelValueGroup M) T.hc _ (Nat.zero_add X.1) X.2)
  change Bounded.baseChangeKRC T.hc (ModelValueGroup M) hsub
      ((R.pos.map fun X => Bounded.valueAt T.hc (ModelValueGroup M) X.2 Fin.elim0).sum -
       (R.neg.map fun X => Bounded.valueAt T.hc (ModelValueGroup M) X.2 Fin.elim0).sum) =
    (R.pos.map fun X => Bounded.integral T.hc (ModelValueGroup M) (n := 0) (k := X.1) X.2).sum -
    (R.neg.map fun X => Bounded.integral T.hc (ModelValueGroup M) (n := 0) (k := X.1) X.2).sum
  rw [map_sub, map_list_sum, map_list_sum, List.map_map, List.map_map]
  simp only [Function.comp_def, hobj]

theorem prodFun_mmFun_zero (T : Setting M) (g : T.Fun 0) :
    prodFun T (mmFun T) g = Setting.Fun.integral T g • mmFun T := by
  have hsub0 : Bounded.adjoinPt (T.C.base : Set M) Fin.elim0 ⊆ (T.C.base : Set M) := by
    rintro z (hz | ⟨i, _⟩)
    · exact hz
    · exact i.elim0
  refine Setting.Fun.ext fun d => ?_
  suffices h : Setting.Fun.value T (prodFun T (mmFun T) g) (Fin.append d Fin.elim0) =
      Setting.Fun.value T (Setting.Fun.integral T g • mmFun T) (Fin.append d Fin.elim0) by
    rwa [append_elim0] at h
  rw [prodFun_value, smul_value, mul_comm]
  have hL : Bounded.baseChangeKRC T.hc (ModelValueGroup M) (adjoinPt_append_left d Fin.elim0)
      (Setting.Fun.value T (mmFun T) d) =
      Setting.Fun.value T (mmFun T) (Fin.append d Fin.elim0) := by
    by_cases hd : d 0 ∈ mmSet
    · have hd' : (Fin.append d (Fin.elim0 : Fin 0 → VF M)) 0 ∈ mmSet := by
        simpa only [append_elim0] using hd
      rw [mmFun_value_mem d hd, mmFun_value_mem _ hd', map_one]
    · have hd' : (Fin.append d (Fin.elim0 : Fin 0 → VF M)) 0 ∉ mmSet := by
        simpa only [append_elim0] using hd
      rw [mmFun_value_not_mem d hd, mmFun_value_not_mem _ hd', map_zero]
  have hR : Bounded.baseChangeKRC T.hc (ModelValueGroup M) (adjoinPt_append_right d Fin.elim0)
      (Setting.Fun.value T g Fin.elim0) =
      toPt T (Fin.append d Fin.elim0) (Setting.Fun.integral T g) := by
    rw [← baseChangeKRC_value_zero_eq_integral T g hsub0]
    change Bounded.baseChangeKRC T.hc (ModelValueGroup M) _ _ =
      Bounded.baseChangeKRC T.hc (ModelValueGroup M) (Bounded.subset_adjoinPt (T.C.base : Set M) _)
        (Bounded.baseChangeKRC T.hc (ModelValueGroup M) hsub0 (Setting.Fun.value T g Fin.elim0))
    rw [baseChangeKRC_baseChangeKRC]
  rw [hL, hR]

/-- From a `KRCFamily p 0` representing `g_c` with integral `x_c`, build the `KCCFamily p 0`
representing `x_c 𝟙_𝔐`. -/
def mmProdFamily {p : ℕ} (H : KRCFamily p 0) : KCCFamily p 0 where
  r := H.r
  k := fun i => 0 + H.k i
  ε := H.ε
  hε := H.hε
  code := fun i => paramExtProdCode (paramCodeM p) (H.code i)
  qf := fun i => paramExtProdCode_isQF (paramCodeM_isQF p) (H.qf i)

theorem mmProdFamily_loc {p : ℕ} (H : KRCFamily p 0) (L : PointedLocalField)
    {ψ : AddChar L.carrier ℂ} (hψ : ψ ∈ Psi L.carrier) (c : Fin p → L.carrier) :
    (mmProdFamily H).loc L ψ c Fin.elim0 = (H.loc L c Fin.elim0 : ℂ) := by
  rw [loc_eq_spPsi]
  have hcoeff : (fun d : L.carrier => familyCoeff (mmProdFamily H) L c d Fin.elim0) =
      fun d => if d ∈ maxIdeal L.carrier then H.loc L c Fin.elim0 else 0 := by
    funext d
    unfold familyCoeff mmProdFamily KRCFamily.loc
    dsimp only
    have hterm (i : Fin H.r) :
        (H.ε i : ℝ) * qInvSqrt L.carrier ^ (0 + H.k i) *
          ((paramFibreCode (paramExtProdCode (paramCodeM p) (H.code i))).volL L
            (Fin.append c (Fin.append ![d] Fin.elim0)) Fin.elim0).toReal =
        if d ∈ maxIdeal L.carrier then
          (H.ε i : ℝ) * qInvSqrt L.carrier ^ (H.k i) *
            ((paramFibreCode (H.code i)).volL L (Fin.append c Fin.elim0) Fin.elim0).toReal
        else 0 := by
      rw [paramFibreCode_paramExtProdCode_volL _ _ (paramCodeM_isQF p) (H.qf i),
        paramFibreCode_paramCodeM_volL, Nat.zero_add]
      by_cases hd : d ∈ maxIdeal L.carrier <;> simp [hd]
    simp_rw [hterm]
    by_cases hd : d ∈ maxIdeal L.carrier <;> simp [hd]
  rw [hcoeff]
  exact spPsi_indicator_mm (H.loc L c Fin.elim0) hψ

theorem mmProdFamily_representsAt (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (S : PaperBase M) {p : ℕ} {c : Fin p → VF M}
    {x : KR (settingAt hc S c)} {g : (settingAt hc S c).Fun 0} {h : IFn (settingAt hc S c) 0}
    {H : KRCFamily p 0}
    (hg : Setting.Fun.integral (settingAt hc S c) g = x)
    (hh : integralIFn (settingAt hc S c) 0 h = toKCC (settingAt hc S c) x)
    (hH : H.RepresentsAt hc ϖ c (settingAt hc S c) g) :
    (mmProdFamily H).RepresentsAt hc ϖ c (settingAt hc S c) h := by
  let Tc := settingAt hc S c
  obtain ⟨X, hrep, hreal⟩ := hH
  let F₀ : IRep Tc 0 := ⟨x • mmFun Tc, firstInv_of_inv (Inv.smul x mmFun_inv)⟩
  have hF₀ : Submodule.Quotient.mk F₀ = h := by
    apply ifn0_eq_of_integralIFn_eq
    rw [hh, integralIFn_mk]
    change Ideal.Quotient.mk (fnVOIdeal Tc) ⟨leb (n := 0) (x • mmFun Tc), _⟩ =
      Ideal.Quotient.mk (fnVOIdeal Tc) ⟨x • mmFun Tc, _⟩
    congr 1
    exact Subtype.ext (pint_zero (S := Tc) (x • mmFun Tc))
  let Y (i : Fin H.r) : DiamondCategory.VFObject (Tc.C.base : Set M) ((1 + 0) + (0 + H.k i)) :=
    prodObj hc (Bounded.maxObj hc (Tc.C.base : Set M)) (X i)
  refine ⟨Y, F₀, hF₀, ?_, ?_⟩
  · have hprod := prodFun_signedRep Tc (r₁ := 1) (n := 1) (m := 0) (r₂ := H.r)
      (fun _ => 0) (fun _ => 1) (fun _ => Or.inl rfl)
      (fun _ => Bounded.maxObj hc (Tc.C.base : Set M))
      H.k H.ε H.hε X
    have hmm : (Quotient.mk _ (signedRep (r := 1) (n := 1) (fun _ => 0) (fun _ => 1)
        (fun _ => Bounded.maxObj hc (Tc.C.base : Set M))) : Tc.Fun 1) = mmFun Tc := rfl
    rw [hmm, hrep, prodFun_mmFun_zero, hg] at hprod
    refine hprod.trans ?_
    refine Setting.Fun.ext fun d => ?_
    change ((signedRep (fun u : Fin (1 * H.r) => 0 + H.k (convIdx u).2)
        (fun u : Fin (1 * H.r) => 1 * H.ε (convIdx u).2)
        (fun u : Fin (1 * H.r) => Y (convIdx u).2)).pos.map _).sum -
        ((signedRep (fun u : Fin (1 * H.r) => 0 + H.k (convIdx u).2)
        (fun u : Fin (1 * H.r) => 1 * H.ε (convIdx u).2)
        (fun u : Fin (1 * H.r) => Y (convIdx u).2)).neg.map _).sum =
      ((signedRep (fun i => 0 + H.k i) H.ε Y).pos.map _).sum -
        ((signedRep (fun i => 0 + H.k i) H.ε Y).neg.map _).sum
    have hε1 (u : Fin (1 * H.r)) : (1 : ℤ) * H.ε (convIdx u).2 = 1 ∨ (1 : ℤ) * H.ε (convIdx u).2 = -1 := by
      simpa only [one_mul] using H.hε (convIdx u).2
    rw [signedRep_sum _ _ _ hε1, signedRep_sum _ _ _ H.hε]
    rw [sum_finProdFinEquiv (f := fun ij : Fin 1 × Fin H.r =>
      ((1 * H.ε ij.2 : ℤ) : Bounded.KRCD Tc.hc (ModelValueGroup M) (Bounded.adjoinPt (Tc.C.base : Set M) d)) *
        Bounded.valueAt Tc.hc (ModelValueGroup M) (Y ij.2) d)]
    simp only [Fin.sum_univ_one, one_mul]
  · intro i C hC
    exact paramExtProdCode_realizesIn hc ϖ c _ _ _ _ C hC
      (paramCodeM_realizesIn hc ϖ S Tc c C hC) (hreal i C hC)

theorem proposition_3_5_4_family_a_aux
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {p : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (x : (c : Fin p → VF M) → KR (settingAt hc S c))
    (g : (c : Fin p → VF M) → (settingAt hc S c).Fun 0)
    (h : (c : Fin p → VF M) → IFn (settingAt hc S c) 0)
    (H : KRCFamily p 0) (F : KCCFamily p 0)
    (hg : ∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.integral (settingAt hc S c) (g c) = x c)
    (hh : ∀ c, Holds ϖ γ (vfAssign c) → integralIFn (settingAt hc S c) 0 (h c) = toKCC (settingAt hc S c) (x c))
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (g c))
    (hF : ∀ c, Holds ϖ γ (vfAssign c) → F.RepresentsAt hc ϖ c (settingAt hc S c) (h c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin p → L.carrier,
      L.HoldsAt γ c Fin.elim0 → F.loc L ψ c Fin.elim0 = (H.loc L c Fin.elim0 : ℂ) := by
  obtain ⟨N, hN⟩ := proposition_3_5_family_indep_aux hc ϖ hU S hS γ hγ h F (mmProdFamily H) hF
    (fun c hcγ => mmProdFamily_representsAt hc ϖ S (hg c hcγ) (hh c hcγ) (hH c hcγ))
  refine ⟨N, fun L hL ψ hψ c hcL => ?_⟩
  rw [hN L hL ψ hψ c hcL Fin.elim0, mmProdFamily_loc H L hψ c]

/-! #### Part (b): `sp(exp(a(c))) = ψ(a_L(c))` -/

/-- Lift a `KCCFamily p n` to `KCCFamily (p + 1) n` by ignoring the last parameter. -/
def liftParamFamily {p n : ℕ} (F : KCCFamily p n) : KCCFamily (p + 1) n where
  r := F.r
  k := F.k
  ε := F.ε
  hε := F.hε
  code := fun i => relabelParams (F.code i) (Sum.map Fin.castSucc id)
  qf := fun i => relabelParams_qf (F.qf i) _

theorem paramFibreCode_liftParam_volL {p N k : ℕ} (c : VFCode p 0 (N + k))
    (L : PointedLocalField) (b : Fin p → L.carrier) (z : L.carrier) (w : Fin N → L.carrier) :
    (paramFibreCode (relabelParams c (Sum.map Fin.castSucc id))).volL L
        (Fin.append (Fin.snoc b z) w) Fin.elim0 =
      (paramFibreCode c).volL L (Fin.append b w) Fin.elim0 := by
  let sel : Fin (p + N) → Fin ((p + 1) + N) :=
    Fin.addCases (fun j => Fin.castAdd N (Fin.castSucc j)) (fun j => Fin.natAdd (p + 1) j)
  have hvars :
      paramFibreVars (p + 1) N k c.m ∘ Sum.map (Sum.map (Fin.castSucc : Fin p → Fin (p + 1)) id) id =
        Sum.map (Sum.map sel id) id ∘ paramFibreVars p N k c.m := by
    funext u
    rcases u with (j | j) | (j | j)
    · simp [paramFibreVars, sel]
    · exact j.elim0
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [paramFibreVars, sel]
    · rfl
  have heq : (paramFibreCode (relabelParams c (Sum.map Fin.castSucc id))).volL L
        (Fin.append (Fin.snoc b z) w) Fin.elim0 =
      (relabelParams (paramFibreCode c) (Sum.map sel id)).volL L
        (Fin.append (Fin.snoc b z) w) Fin.elim0 := by
    unfold VFCode.volL
    congr 1; funext t
    have hdom : (paramFibreCode (relabelParams c (Sum.map Fin.castSucc id))).fibreL L
          (Fin.append (Fin.snoc b z) w) Fin.elim0 t =
        (relabelParams (paramFibreCode c) (Sum.map sel id)).fibreL L
          (Fin.append (Fin.snoc b z) w) Fin.elim0 t := by
      ext u
      change Holds L.pt ((c.dom.relabel _).relabel _) _ ↔ Holds L.pt ((c.dom.relabel _).relabel _) _
      simp only [Holds, Formula.realize_relabel, Function.comp_assoc]
      exact (congrArg (Formula.Realize (M := Pointed L.K L.pt) c.dom)
        (congrArg ((paramFibreCode (relabelParams c (Sum.map Fin.castSucc id))).assignL L
          (Fin.append (Fin.snoc b z) w) Fin.elim0 u t ∘ ·) hvars)).to_iff
    rw [hdom]
    congr 1; funext u; congr 1
    unfold VFCode.formL
    apply Finset.sum_congr rfl; intro j _
    change (((c.form.pres j).relabel _).relabel _).valueL L _ =
      (((c.form.pres j).relabel _).relabel _).valueL L _
    simp only [valueL_relabel', Function.comp_assoc]
    exact congrArg ((c.form.pres j).valueL L)
      (congrArg ((paramFibreCode (relabelParams c (Sum.map Fin.castSucc id))).assignL L
        (Fin.append (Fin.snoc b z) w) Fin.elim0 u t ∘ ·) hvars)
  rw [heq]
  apply relabelParams_vol
  funext u; rcases u with j | j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [sel, PointedLocalField.assign, mixedAssign, Fin.append_left, Fin.snoc_castSucc]
    · simp [sel, PointedLocalField.assign, mixedAssign, Fin.append_right]
  · exact j.elim0

theorem liftParamFamily_loc {p n : ℕ} (F : KCCFamily p n) (L : PointedLocalField)
    (ψ : AddChar L.carrier ℂ) (c : Fin p → L.carrier) (z : L.carrier) (a : Fin n → L.carrier) :
    (liftParamFamily F).loc L ψ (Fin.snoc c z) a = F.loc L ψ c a := by
  unfold KCCFamily.loc liftParamFamily
  dsimp only
  refine finsum_congr fun d => ?_
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [paramFibreCode_liftParam_volL]

theorem liftParamFamily_representsAt (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    {p n : ℕ} {F : KCCFamily p n} {c : Fin p → VF M} {z : VF M}
    {T₁ T₂ : Setting M} (hsub : (T₁.C.base : Set M) ⊆ T₂.C.base) {f : IFn T₁ n}
    (hF : F.RepresentsAt hc ϖ c T₁ f) :
    (liftParamFamily F).RepresentsAt hc ϖ (Fin.snoc c z) T₂ (ifnBc hsub f) := by
  obtain ⟨X, Φ, hΦ, hrep, hreal⟩ := representsAt_baseChange hc ϖ hsub hF
  refine ⟨X, Φ, hΦ, hrep, fun i C hC => ?_⟩
  apply relabelParams_realizesIn'
  have hcomp : vfAssign (Fin.snoc c z) ∘ Sum.map Fin.castSucc id = vfAssign c := by
    funext u; rcases u with j | j
    · simp [vfAssign, Fin.snoc_castSucc]
    · exact j.elim0
  rw [hcomp]
  exact hreal i C hC

private def ecVFSubst (p : ℕ) :
    Fin 1 → LRVpt.Term ((Fin (p + 1) ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0)) :=
  fun _ => vfAddT' (Term.var (Sum.inr (Sum.inl 0)))
    (vfNegT' (Term.var (Sum.inl (Sum.inl (Fin.last p)))))

/-- Quantifier-free code for the shifted maximal ideal `b_last + 𝔐`, parameterized by `b ∈ VF^{p+1}`. -/
def ecCode (p : ℕ) : VFCode (p + 1) 0 (1 + 0) :=
  substTransportCode codeM Fin.elim0 (ecVFSubst p)

theorem ecCode_isQF (p : ℕ) : (ecCode p).IsQF :=
  substTransportCode_isQF codeM_isQF _ _

theorem ecCode_realizesIn (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (S : PaperBase M) (T : Setting M) {p : ℕ} (b : Fin (p + 1) → VF M)
    (hb : (b (Fin.last p)).val ∈ (T.C.base : Set M))
    (C : GammaGroundContext M) (hC : (T.C.base : Set M) ⊆ (C.real : Set M)) :
    (ecCode p).RealizesIn hc C.base ϖ (vfAssign b)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC
        ((T.translation (cst (b (Fin.last p))) (fun _ => hb)).push 0
          (Bounded.maxObj hc (T.C.base : Set M))))) := by
  let FM := ambientField (K := M)
  refine substTransportCode_realizesIn hc ϖ (N := 1) (k := 0) codeM Fin.elim0 (ecVFSubst p)
    (T.translation (cst (b (Fin.last p))) (fun _ => hb)) b Fin.elim0
    (fun i => i.elim0) ?_ (Bounded.maxObj hc (T.C.base : Set M)) C hC
    (by
      have hno : vfAssign (Fin.elim0 : Fin 0 → VF M) = noParams := by
        funext u; rcases u with u | u <;> exact u.elim0
      rw [hno]
      exact codeM_realizesIn_any hc ϖ S T C hC)
  intro y i
  rw [Subsingleton.elim i 0]
  let s : (Fin (p + 1) ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0) → M :=
    Sum.elim (Sum.elim (FM.pack ∘ b) Fin.elim0) (Sum.elim (FM.pack ∘ y) Fin.elim0)
  have hass : Sum.elim (vfAssign b) (Sum.elim (fun j => (y j).val) Fin.elim0) = s := by
    funext u; rcases u with (j | j) | (j | j)
    · rfl
    · exact j.elim0
    · rfl
    · exact j.elim0
  rw [hass]
  change (vfAddT' (Term.var (Sum.inr (Sum.inl 0)))
    (vfNegT' (Term.var (Sum.inl (Sum.inl (Fin.last p)))))).realize (M := Pointed M ϖ) s =
      (y 0 - b (Fin.last p)).val
  have hy0 : (Term.var (Sum.inr (Sum.inl 0)) : LRVpt.Term _).realize (M := Pointed M ϖ) s =
      FM.pack (y 0) := rfl
  have hz0 : (Term.var (Sum.inl (Sum.inl (Fin.last p))) : LRVpt.Term _).realize (M := Pointed M ϖ) s =
      FM.pack (b (Fin.last p)) := rfl
  have hneg := realize_vfNegT' FM.pack (fun z => (FM.neg z).symm) ϖ s _ _ hz0
  have hadd := realize_vfAddT' FM.pack (fun z₁ z₂ => (FM.add z₁ z₂).symm) ϖ s _ _ _ _ hy0 hneg
  rw [← sub_eq_add_neg] at hadd
  exact hadd

theorem paramFibreCode_ecCode_volL {p : ℕ} (L : PointedLocalField)
    (b : Fin (p + 1) → L.carrier) (d : L.carrier) :
    (paramFibreCode (ecCode p)).volL L (Fin.append b ![d]) Fin.elim0 =
      if d - b (Fin.last p) ∈ maxIdeal L.carrier then (1 : ℝ≥0∞) else 0 := by
  let FL := SpecialTransformations.Section6.ConcreteValued.fieldInterpretation (vL L.carrier)
  have hstep : (paramFibreCode (ecCode p)).volL L (Fin.append b ![d]) Fin.elim0 =
      (paramFibreCode (p := 0) (m := 1) (k := 0) codeM).volL L
        (Fin.append Fin.elim0 ![d - b (Fin.last p)]) Fin.elim0 := by
    refine paramFibreCode_substTransportCode_volL (N := 1) (k := 0) codeM Fin.elim0 (ecVFSubst p) L b Fin.elim0
      ![d] ![d - b (Fin.last p)] (fun i => i.elim0) ?_
    intro i
    rw [Subsingleton.elim i 0]
    let s : (Fin (p + 1) ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0) → L.K :=
      Sum.elim (Sum.elim (FL.pack ∘ b) Fin.elim0) (Sum.elim (FL.pack ∘ ![d]) Fin.elim0)
    have hass : Sum.elim (L.assign b Fin.elim0) (L.assign ![d] Fin.elim0) = s := by
      funext u; rcases u with (j | j) | (j | j)
      · rfl
      · exact j.elim0
      · rfl
      · exact j.elim0
    rw [hass]
    change (vfAddT' (Term.var (Sum.inr (Sum.inl 0)))
      (vfNegT' (Term.var (Sum.inl (Sum.inl (Fin.last p)))))).realize (M := Pointed L.K L.pt) s =
        FL.pack (d - b (Fin.last p))
    have hd0 : (Term.var (Sum.inr (Sum.inl 0)) : LRVpt.Term _).realize (M := Pointed L.K L.pt) s =
        FL.pack d := rfl
    have hz0 : (Term.var (Sum.inl (Sum.inl (Fin.last p))) : LRVpt.Term _).realize (M := Pointed L.K L.pt) s =
        FL.pack (b (Fin.last p)) := rfl
    have hneg := realize_vfNegT' FL.pack (fun z => (FL.neg z).symm) L.pt s _ _ hz0
    have hadd := realize_vfAddT' FL.pack (fun z₁ z₂ => (FL.add z₁ z₂).symm) L.pt s _ _ _ _ hd0 hneg
    rw [← sub_eq_add_neg] at hadd
    exact hadd
  rw [hstep, paramFibreCode_codeM_volL]

/-- The 1-term `KCCFamily (p + 1) 0` representing `ecFun (b_last)` at parameter `b ∈ VF^{p+1}`. -/
def ecFamily (p : ℕ) : KCCFamily (p + 1) 0 where
  r := 1
  k := fun _ => 0
  ε := fun _ => 1
  hε := fun _ => Or.inl rfl
  code := fun _ => ecCode p
  qf := fun _ => ecCode_isQF p

theorem ecFamily_loc {p : ℕ} (L : PointedLocalField) {ψ : AddChar L.carrier ℂ} (hψ : ψ ∈ Psi L.carrier)
    (b : Fin (p + 1) → L.carrier) :
    (ecFamily p).loc L ψ b Fin.elim0 = ψ (b (Fin.last p)) := by
  rw [loc_eq_spPsi]
  have hcoeff : (fun d : L.carrier => familyCoeff (ecFamily p) L b d Fin.elim0) =
      fun d => if d - b (Fin.last p) ∈ maxIdeal L.carrier then (1 : ℝ) else 0 := by
    funext d
    unfold familyCoeff ecFamily
    simp only [Fin.sum_univ_one, Int.cast_one, pow_zero, mul_one, one_mul, append_elim0,
      paramFibreCode_ecCode_volL]
    by_cases h : d - b (Fin.last p) ∈ maxIdeal L.carrier <;> simp [h]
  rw [hcoeff]
  exact spPsi_indicator_translate_mm (b (Fin.last p)) hψ

theorem funBc_ecFun {T₁ T₂ : Setting M} (hsub : (T₁.C.base : Set M) ⊆ T₂.C.base)
    (z : VF M) (hz : z.val ∈ (T₁.C.base : Set M)) :
    funBc T₁ T₂ hsub (ecFun T₁ z hz) = ecFun T₂ z (hsub hz) := by
  refine Setting.Fun.ext fun d => ?_
  rw [funBc_value]
  by_cases hd : d 0 - z ∈ mmSet
  · rw [ecFun_value_mem z hz d hd, ecFun_value_mem z (hsub hz) d hd, map_one]
  · rw [ecFun_value_not_mem z hz d hd, ecFun_value_not_mem z (hsub hz) d hd, map_zero]

theorem ecFamily_representsAt (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (S : PaperBase M) {p : ℕ} (b : Fin (p + 1) → VF M) :
    let Tb := settingAt hc S b
    have hbz : (b (Fin.last p)).val ∈ (Tb.C.base : Set M) :=
      (fourierSetting hc S).extendVF_contains b (Fin.last p)
    (ecFamily p).RepresentsAt hc ϖ b Tb
      (Submodule.Quotient.mk (⟨ecFun Tb (b (Fin.last p)) hbz,
        firstInv_of_inv (ecFun_inv (b (Fin.last p)) hbz)⟩ : IRep Tb 0)) := by
  intro Tb hbz
  let τ := Tb.translation (cst (b (Fin.last p))) (fun _ => hbz)
  let X : (i : Fin 1) → DiamondCategory.VFObject (Tb.C.base : Set M) ((1 + 0) + 0) :=
    fun _ => τ.push 0 (Bounded.maxObj hc (Tb.C.base : Set M))
  refine ⟨X, ⟨ecFun Tb (b (Fin.last p)) hbz, firstInv_of_inv (ecFun_inv (b (Fin.last p)) hbz)⟩,
    rfl, ?_, ?_⟩
  · change ecFun Tb (b (Fin.last p)) hbz = Quotient.mk _ (signedRep (r := 1) (n := 1) (fun _ => 0) (fun _ => 1) X)
    have hmm : (Quotient.mk _ (signedRep (r := 1) (n := 1) (fun _ => 0) (fun _ => 1)
        (fun _ => Bounded.maxObj hc (Tb.C.base : Set M))) : Tb.Fun 1) = mmFun Tb := rfl
    rw [ecFun, ← hmm]
    change (Quotient.mk _ (Bounded.Rep.push τ (signedRep (r := 1) (n := 1) (fun _ => 0) (fun _ => 1)
        (fun _ => Bounded.maxObj hc (Tb.C.base : Set M)))) : Tb.Fun 1) = _
    rw [push_signedRep]
  · intro i C hC
    exact ecCode_realizesIn hc ϖ S Tb b hbz C hC

open private holds_and from SpecializingHK.PaperI.Section4.Transfer

theorem proposition_3_5_4_family_b_aux
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {p : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (a : (c : Fin p → VF M) → VF M) (ha : ∀ c, (a c).val ∈ ((settingAt hc S c).C.base : Set M))
    (ν : LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)) (aL : ∀ L : PointedLocalField, (Fin p → L.carrier) → L.carrier)
    (h : (c : Fin p → VF M) → IFn (settingAt hc S c) 0) (F : KCCFamily p 0)
    (hν : ν.IsQF)
    (hνM : ∀ c, Holds ϖ γ (vfAssign c) → ∀ z : VF M, Holds ϖ ν (vfAssign (Fin.snoc c z)) ↔ z = a c)
    (haL : ∀ᶠ L in largeP, ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 → ∀ z : L.carrier,
      L.HoldsAt ν (Fin.snoc c z) Fin.elim0 ↔ z = aL L c)
    (hh : ∀ c, Holds ϖ γ (vfAssign c) →
      integralIFn (settingAt hc S c) 0 (h c) = kccExp (settingAt hc S c) (a c) (ha c))
    (hF : ∀ c, Holds ϖ γ (vfAssign c) → F.RepresentsAt hc ϖ c (settingAt hc S c) (h c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin p → L.carrier,
      L.HoldsAt γ c Fin.elim0 → F.loc L ψ c Fin.elim0 = ψ (aL L c) := by
  let γ' : LRVpt.Formula (Fin (p + 1) ⊕ Fin 0) :=
    γ.relabel (Sum.map Fin.castSucc id) ⊓ ν
  have hγ' : γ'.IsQF := (isQF_relabel hγ _).inf hν
  let fExp (b : Fin (p + 1) → VF M) : IFn (settingAt hc S b) 0 :=
    let Tb := settingAt hc S b
    let hbz : (b (Fin.last p)).val ∈ (Tb.C.base : Set M) :=
      (fourierSetting hc S).extendVF_contains b (Fin.last p)
    Submodule.Quotient.mk (⟨ecFun Tb (b (Fin.last p)) hbz,
      firstInv_of_inv (ecFun_inv (b (Fin.last p)) hbz)⟩ : IRep Tb 0)
  have hF' : ∀ b : Fin (p + 1) → VF M, Holds ϖ γ' (vfAssign b) →
      (liftParamFamily F).RepresentsAt hc ϖ b (settingAt hc S b) (fExp b) := by
    intro b hb
    obtain ⟨hγb, hνb⟩ := (holds_and _ _ _).mp hb
    let c : Fin p → VF M := Fin.init b
    let z : VF M := b (Fin.last p)
    have hsnoc : Fin.snoc c z = b := Fin.snoc_init_self b
    have hγc : Holds ϖ γ (vfAssign c) := by
      rw [AffineAux.holds_relabel] at hγb
      have hcomp : vfAssign b ∘ Sum.map Fin.castSucc id = vfAssign c := by
        funext u; rcases u with j | j
        · rfl
        · exact j.elim0
      rwa [hcomp] at hγb
    have hz_eq : z = a c := (hνM c hγc z).mp (hsnoc.symm ▸ hνb)
    have hsub : ((settingAt hc S c).C.base : Set M) ⊆ ((settingAt hc S b).C.base : Set M) :=
      extendVF_fourierSetting_le hc S ((fourierSetting hc S).base_le_extendVF b).1 c
        (fun j => (fourierSetting hc S).extendVF_contains b (Fin.castSucc j))
    have hhc : h c = Submodule.Quotient.mk (⟨ecFun (settingAt hc S c) (a c) (ha c),
        firstInv_of_inv (ecFun_inv (a c) (ha c))⟩ : IRep (settingAt hc S c) 0) := by
      apply ifn0_eq_of_integralIFn_eq
      rw [hh c hγc, integralIFn_mk, kccExp]
      refine congrArg (Ideal.Quotient.mk (fnVOIdeal (settingAt hc S c)))
        (Subtype.ext (pint_zero (S := settingAt hc S c) (ecFun (settingAt hc S c) (a c) (ha c))).symm)
    have hbc_eq : ifnBc hsub (h c) = fExp b := by
      rw [hhc, ifnBc_mk]
      congr 1
      apply Subtype.ext
      change funBc (settingAt hc S c) (settingAt hc S b) hsub (ecFun (settingAt hc S c) (a c) (ha c)) =
        ecFun (settingAt hc S b) (b (Fin.last p)) _
      rw [funBc_ecFun]
      have hzb : b (Fin.last p) = a c := hz_eq
      refine Setting.Fun.ext fun d => ?_
      by_cases hd : d 0 - a c ∈ mmSet
      · rw [ecFun_value_mem (a c) _ d hd, ecFun_value_mem (b (Fin.last p)) _ d (by rwa [hzb])]
      · rw [ecFun_value_not_mem (a c) _ d hd, ecFun_value_not_mem (b (Fin.last p)) _ d (by rwa [hzb])]
    rw [← hbc_eq]
    have hrep := liftParamFamily_representsAt hc ϖ (z := z) hsub (hF c hγc)
    rwa [hsnoc] at hrep
  obtain ⟨N₁, hN₁⟩ := proposition_3_5_family_indep_aux hc ϖ hU S hS γ' hγ' fExp
    (liftParamFamily F) (ecFamily p) hF' (fun b _ => ecFamily_representsAt hc ϖ S b)
  obtain ⟨N₂, hN₂⟩ := (eventually_largeP_iff _).mp haL
  refine ⟨max N₁ N₂, fun L hL ψ hψ c hcL => ?_⟩
  have hL₁ : N₁ < L.p := (le_max_left _ _).trans_lt hL
  have hL₂ : N₂ < L.p := (le_max_right _ _).trans_lt hL
  let b : Fin (p + 1) → L.carrier := Fin.snoc c (aL L c)
  have hbL : L.HoldsAt γ' b Fin.elim0 := by
    refine (holds_and _ _ _).mpr ⟨?_, (hN₂ L hL₂ c hcL (aL L c)).mpr rfl⟩
    rw [AffineAux.holds_relabel]
    have hcomp : L.assign b Fin.elim0 ∘ Sum.map Fin.castSucc id = L.assign c Fin.elim0 := by
      funext u; rcases u with j | j
      · simp [b, PointedLocalField.assign, mixedAssign, Fin.snoc_castSucc]
      · exact j.elim0
    rwa [hcomp]
  have heq := hN₁ L hL₁ ψ hψ b hbL Fin.elim0
  rw [liftParamFamily_loc, ecFamily_loc L hψ b] at heq
  simpa only [b, Fin.snoc_last] using heq

end Prop354

/-! ### Section 4: Proposition 3.5 (5) for definable families, integrals -/

section Prop355Integral

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Integrate out the `n` spatial coordinates of a `KCCFamily p n`, producing a `KCCFamily p 0`. -/
def lebFamily {p n : ℕ} (H : KCCFamily p n) : KCCFamily p 0 where
  r := H.r
  k := fun i => n + H.k i
  ε := H.ε
  hε := H.hε
  code := fun i => reindexParamCode (Nat.add_assoc 1 n (H.k i)) (H.code i)
  qf := fun i => reindexParamCode_isQF _ _ (H.qf i)

theorem lebFamily_representsAt (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    {p n : ℕ} {c : Fin p → VF M} {T : Setting M}
    {f : IFn T n} {g : IFn T 0} {H : KCCFamily p n}
    (hg : integralIFn T 0 g = integralIFn T n f)
    (hH : H.RepresentsAt hc ϖ c T f) :
    (lebFamily H).RepresentsAt hc ϖ c T g := by
  obtain ⟨X, F, hF, hrep, hreal⟩ := hH
  let Y (i : Fin H.r) : DiamondCategory.VFObject (T.C.base : Set M) ((1 + 0) + (n + H.k i)) :=
    Bounded.permObj (finCongr (Nat.add_assoc 1 n (H.k i))) (X i)
  let Fleb : IRep T 0 := ⟨leb F.1, firstInv_of_inv (leb_inv F.2)⟩
  have hFleb : Submodule.Quotient.mk Fleb = g := by
    apply ifn0_eq_of_integralIFn_eq
    rw [hg, ← hF, integralIFn_mk, integralIFn_mk]
    congr 1
    exact Subtype.ext (pint_zero (S := T) (leb F.1))
  refine ⟨Y, Fleb, hFleb, ?_, ?_⟩
  · change leb F.1 = Quotient.mk _ (signedRep (fun i => n + H.k i) H.ε Y)
    rw [hrep, leb]
    change (Quotient.mk _ (Bounded.Rep.pint (n := 1) (m := n) (signedRep H.k H.ε X)) : T.Fun 1) = _
    rw [pint_signedRep]
  · intro i C hC
    exact reindexParamCode_realizesIn_pint hc ϖ (X i) (H.code i) c C hC (hreal i C hC)

private def selCA {p n : ℕ} : Fin (p + n) → Fin (p + (n + 2)) :=
  Fin.addCases (Fin.castAdd (n + 2)) (fun i => Fin.natAdd p (Fin.castAdd 2 i))

private theorem selCA_comp {K : Type} {p n : ℕ} (b : Fin (p + (n + 2)) → K) :
    b ∘ selCA = Fin.append (b ∘ Fin.castAdd (n + 2)) (fun i => b (Fin.natAdd p (Fin.castAdd 2 i))) := by
  funext u
  refine Fin.addCases (fun j => ?_) (fun j => ?_) u <;> simp [selCA]

private def ooOffGuard {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (α : LRVpt.Formula (Fin (p + n) ⊕ Fin 0)) : LRVpt.Formula (Fin (p + (n + 2)) ⊕ Fin 0) :=
  ooGuard (n := n) γ ⊓ ∼ (α.relabel (Sum.map selCA id))

private theorem ooOffGuard_isQF {p n : ℕ} {γ : LRVpt.Formula (Fin p ⊕ Fin 0)} (hγ : γ.IsQF)
    {α : LRVpt.Formula (Fin (p + n) ⊕ Fin 0)} (hα : α.IsQF) :
    (ooOffGuard γ α).IsQF :=
  (ooGuard_isQF hγ).inf (isQF_relabel hα _).not

open private holds_and holds_not from SpecializingHK.PaperI.Section4.Transfer

private theorem ooOffGuard_ambient (ϖ : M) {p n : ℕ}
    (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (α : LRVpt.Formula (Fin (p + n) ⊕ Fin 0))
    (b : Fin (p + (n + 2)) → VF M) :
    Holds ϖ (ooOffGuard γ α) (vfAssign b) ↔
      (Holds ϖ γ (vfAssign (b ∘ Fin.castAdd (n + 2))) ∧
        b (Fin.natAdd p (Fin.natAdd n 0)) - b (Fin.natAdd p (Fin.natAdd n 1)) ∈ ooSet) ∧
      ¬ Holds ϖ α (vfAssign (Fin.append (b ∘ Fin.castAdd (n + 2))
        (fun i => b (Fin.natAdd p (Fin.castAdd 2 i))))) := by
  unfold ooOffGuard
  rw [holds_and, ooGuard_ambient, holds_not, AffineAux.holds_relabel]
  have hcomp : vfAssign b ∘ Sum.map selCA id =
      vfAssign (Fin.append (b ∘ Fin.castAdd (n + 2)) (fun i => b (Fin.natAdd p (Fin.castAdd 2 i)))) := by
    rw [← selCA_comp b]
    funext u; rcases u with j | j
    · rfl
    · exact j.elim0
  rw [hcomp]

private theorem ooOffGuard_local (L : PointedLocalField) {p n : ℕ}
    (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (α : LRVpt.Formula (Fin (p + n) ⊕ Fin 0))
    (b : Fin (p + (n + 2)) → L.carrier) :
    L.HoldsAt (ooOffGuard γ α) b Fin.elim0 ↔
      (L.HoldsAt γ (b ∘ Fin.castAdd (n + 2)) Fin.elim0 ∧
        b (Fin.natAdd p (Fin.natAdd n 0)) - b (Fin.natAdd p (Fin.natAdd n 1)) ∈ integers L.carrier) ∧
      ¬ L.HoldsAt α (Fin.append (b ∘ Fin.castAdd (n + 2))
        (fun i => b (Fin.natAdd p (Fin.castAdd 2 i)))) Fin.elim0 := by
  change Holds L.pt (ooOffGuard γ α) (L.assign b Fin.elim0) ↔ _
  unfold ooOffGuard
  rw [holds_and, show Holds L.pt (ooGuard (n := n) γ) (L.assign b Fin.elim0) ↔ _ from
      ooGuard_local γ L b,
    holds_not, AffineAux.holds_relabel]
  have hcomp : L.assign b Fin.elim0 ∘ Sum.map selCA id =
      L.assign (Fin.append (b ∘ Fin.castAdd (n + 2))
        (fun i => b (Fin.natAdd p (Fin.castAdd 2 i)))) Fin.elim0 := by
    rw [← selCA_comp b]
    funext u; rcases u with j | j
    · simp [PointedLocalField.assign, mixedAssign]
    · exact j.elim0
  rw [hcomp]
  rfl

set_option maxHeartbeats 1600000 in
/-- If `f c ∈ ifnAKCC A_c`, then off `A_c(L)` the slices `d ↦ familyCoeff H L c d a` are
uniformly `𝒪_L`-invariant for `p_L` large. -/
theorem family_ooInv_off_eventually
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin (p + n) ⊕ Fin 0)) (hα : α.IsQF)
    (f : (c : Fin p → VF M) → IFn (settingAt hc S c) n)
    (hf : ∀ c, Holds ϖ γ (vfAssign c) →
      f c ∈ ifnAKCC (settingAt hc S c) n {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append c a))})
    (H : KCCFamily p n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
      ∀ (a : Fin n → L.carrier), ¬ L.HoldsAt α (Fin.append c a) Fin.elim0 →
        ∀ (d t : L.carrier), t ∈ integers L.carrier →
          familyCoeff H L c (d + t) a = familyCoeff H L c d a := by
  unfold KCCFamily.RepresentsAt at hH
  choose X F hF hrep hreal using hH
  let U (b : Fin (p + (n + 2)) → VF M) : Setting M := ext0 (fourierSetting hc S) b
  let cOf (b : Fin (p + (n + 2)) → VF M) : Fin p → VF M := b ∘ Fin.castAdd (n + 2)
  let aOf (b : Fin (p + (n + 2)) → VF M) : Fin n → VF M := fun i => b (Fin.natAdd p (Fin.castAdd 2 i))
  let dOf (b : Fin (p + (n + 2)) → VF M) (s : Fin 2) : Fin 1 → VF M := ![b (Fin.natAdd p (Fin.natAdd n s))]
  have hcU (b : Fin (p + (n + 2)) → VF M) (j : Fin p) :
      (cOf b j).val ∈ ((U b).C.base : Set M) := coord_mem_ext0 (S := fourierSetting hc S) b _
  have haU (b : Fin (p + (n + 2)) → VF M) (i : Fin n) :
      (aOf b i).val ∈ ((U b).C.base : Set M) := coord_mem_ext0 (S := fourierSetting hc S) b _
  have hdU (b : Fin (p + (n + 2)) → VF M) (s : Fin 2) (j : Fin 1) :
      (dOf b s j).val ∈ ((U b).C.base : Set M) := by
    rw [Subsingleton.elim j 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b _
  let Tc (b : Fin (p + (n + 2)) → VF M) : Setting M := settingAt hc S (cOf b)
  have hTcU (b : Fin (p + (n + 2)) → VF M) : ((Tc b).C.base : Set M) ⊆ ((U b).C.base : Set M) :=
    extendVF_fourierSetting_le hc S (base_subset_ext0 (fourierSetting hc S) b) (cOf b) (hcU b)
  have hsub (b : Fin (p + (n + 2)) → VF M) (s : Fin 2) :
      Bounded.adjoinPt ((Tc b).C.base : Set M) (Fin.append (dOf b s) (aOf b)) ⊆ ((U b).C.base : Set M) :=
    adjoinPt_sub_base (hTcU b) (Fin.append (dOf b s) (aOf b))
      (Fin.addCases (fun j => by simpa only [Fin.append_left] using hdU b s j)
        (fun j => by simpa only [Fin.append_right] using haU b j))
  let e1 : Fin 2 × Fin H.r ≃ Fin (2 * H.r) := finProdFinEquiv
  let codeP (j : Fin 2 × Fin H.r) : VFCode (p + (n + 2)) 0 (H.k j.2) :=
    relabelParams (paramFibreCode (H.code j.2)) (Sum.map (hatSelect j.1) id)
  let D (b : Fin (p + (n + 2)) → VF M) (hb : Holds ϖ (ooOffGuard γ α) (vfAssign b))
      (j : Fin 2 × Fin H.r) : DiamondCategory.VFObject ((U b).C.base : Set M) (H.k j.2) :=
    Bounded.extObj (hsub b j.1)
      (Bounded.fibreObject (X (cOf b) ((ooOffGuard_ambient ϖ γ α b).mp hb).1.1 j.2)
        (Fin.append (dOf b j.1) (aOf b)))
  have hsign (u : Fin (2 * H.r)) :
      sgn2 (e1.symm u).1 * H.ε (e1.symm u).2 = 1 ∨
        sgn2 (e1.symm u).1 * H.ε (e1.symm u).2 = -1 := by
    rcases sgn2_eq (e1.symm u).1 with h1 | h1 <;>
      rcases H.hε (e1.symm u).2 with h2 | h2 <;> simp [h1, h2]
  obtain ⟨N, hN⟩ := bridge_fixed_base_codes' hc ϖ hU S hS (ooOffGuard γ α) (ooOffGuard_isQF hγ hα)
    (fun u => H.k (e1.symm u).2)
    (fun u => sgn2 (e1.symm u).1 * H.ε (e1.symm u).2)
    hsign (fun u => codeP (e1.symm u))
    (fun u => relabelParams_qf (paramFibreCode_isQF _ (H.qf _)) _)
    (fun b => ((U b).C.base : Set M))
    (fun V b hSV hb => reduce_extendVF_le (fourierSetting hc S) (fourierSetting hc V) b hSV hb)
    (fun b hb u => D b hb (e1.symm u))
    (fun b hb u C hC => by
      dsimp only [codeP, D]
      apply relabelParams_realizesIn'
      have hsel : vfAssign b ∘ Sum.map (hatSelect (e1.symm u).1) id =
          vfAssign (Fin.append (cOf b) (Fin.append (dOf b (e1.symm u).1) (aOf b))) := by
        rw [← hatSelect_comp b (e1.symm u).1]
        funext w; rcases w with w | w; rfl; exact w.elim0
      rw [hsel, Bounded.extObj_comp]
      apply paramFibreCode_realizesIn'
      exact hreal (cOf b) ((ooOffGuard_ambient ϖ γ α b).mp hb).1.1 (e1.symm u).2 C ((hTcU b).trans hC))
    (fun b hb => by
      obtain ⟨⟨hγc, hdd⟩, hnotα⟩ := (ooOffGuard_ambient ϖ γ α b).mp hb
      obtain ⟨F₀, hV₀, hmk₀⟩ := mem_ifnA.mp (hf (cOf b) hγc)
      have hquot : (Submodule.Quotient.mk (F (cOf b) hγc) : IFn (Tc b) n) =
          Submodule.Quotient.mk F₀ :=
        (hF (cOf b) hγc).trans hmk₀.symm
      have hmemO : F (cOf b) hγc - F₀ ∈ irepO (Tc b) n :=
        (Submodule.Quotient.eq (irepO (Tc b) n)).mp hquot
      have hinv : FirstInv (Tc b) ooSet ((F (cOf b) hγc).1 - F₀.1) := hmemO
      have hinv_dd := hinv (dOf b 0) (dOf b 1) (aOf b) hdd
      simp only [FourierSection4.Bdd.value_sub_fun] at hinv_dd
      have hV0_0 : Setting.Fun.value (Tc b) F₀.1 (Fin.append (dOf b 0) (aOf b)) = 0 :=
        hV₀ (dOf b 0) (aOf b) hnotα
      have hV0_1 : Setting.Fun.value (Tc b) F₀.1 (Fin.append (dOf b 1) (aOf b)) = 0 :=
        hV₀ (dOf b 1) (aOf b) hnotα
      rw [hV0_0, hV0_1, sub_zero, sub_zero] at hinv_dd
      have hbc := hinv_dd.bc_eq (hsub b 0) (hsub b 1)
      have hVal (s : Fin 2) :
          Bounded.baseChangeKRC hc (ModelValueGroup M) (hsub b s)
              (Setting.Fun.value (Tc b) (F (cOf b) hγc).1 (Fin.append (dOf b s) (aOf b))) =
            ∑ j : Fin H.r, (H.ε j : KR (U b)) *
              Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D b hb (s, j))) := by
        rw [hrep (cOf b) hγc]
        change Bounded.baseChangeKRC hc (ModelValueGroup M) (hsub b s)
          (((signedRep H.k H.ε (X (cOf b) hγc)).pos.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (Fin.append (dOf b s) (aOf b))).sum -
            ((signedRep H.k H.ε (X (cOf b) hγc)).neg.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (Fin.append (dOf b s) (aOf b))).sum) = _
        rw [signedRep_sum H.k H.ε (X (cOf b) hγc) H.hε]
        simp only [map_sum, map_mul, map_intCast, Bounded.valueAt, Tc, Bounded.baseChangeKRC_toKRC,
          Bounded.baseChange_cls]
        rfl
      rw [hVal 0, hVal 1] at hbc
      rw [sum_finProdFinEquiv (f := fun j : Fin 2 × Fin H.r =>
        ((sgn2 j.1 * H.ε j.2 : ℤ) : KR (U b)) *
          Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D b hb j)))]
      simp only [Fin.sum_univ_two, sgn2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, neg_mul,
        Int.cast_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      exact sub_eq_zero.mpr hbc)
  refine ⟨N, fun L hL c hcL a haL d t ht => ?_⟩
  let b : Fin (p + (n + 2)) → L.carrier := Fin.append c (Fin.append a ![d + t, d])
  have hc_eq : b ∘ Fin.castAdd (n + 2) = c := funext fun j => Fin.append_left c _ j
  have ha_eq : (fun j : Fin n => b (Fin.natAdd p (Fin.castAdd 2 j))) = a := by
    funext j; simp [b, Fin.append_right, Fin.append_left]
  have hd0 : b (Fin.natAdd p (Fin.natAdd n 0)) = d + t := by simp [b, Fin.append_right]
  have hd1 : b (Fin.natAdd p (Fin.natAdd n 1)) = d := by simp [b, Fin.append_right]
  have hb : L.HoldsAt (ooOffGuard γ α) b Fin.elim0 := by
    apply (ooOffGuard_local L γ α b).mpr
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rwa [hc_eq]
    · rw [hd0, hd1, add_sub_cancel_left]; exact ht
    · rwa [hc_eq, ha_eq]
  have hid := (hN L hL b hb).2
  simp only [mul_assoc] at hid
  rw [sum_finProdFinEquiv (f := fun j : Fin 2 × Fin H.r =>
    ((sgn2 j.1 * H.ε j.2 : ℤ) : ℝ) *
      (qInvSqrt L.carrier ^ H.k j.2 * ((codeP j).volL L b Fin.elim0).toReal))] at hid
  simp only [Fin.sum_univ_two, sgn2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, neg_mul,
    Int.cast_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg] at hid
  have hvol (s : Fin 2) (j : Fin H.r) :
      (codeP (s, j)).volL L b Fin.elim0 =
        (paramFibreCode (H.code j)).volL L
          (Fin.append c (Fin.append ![b (Fin.natAdd p (Fin.natAdd n s))] a)) Fin.elim0 := by
    apply relabelParams_vol
    have hcomp := hatSelect_comp b s
    rw [hc_eq, ha_eq] at hcomp
    funext u; rcases u with u | u
    · change Sum.inl ((b ∘ hatSelect s) u) = _; rw [hcomp]; rfl
    · exact u.elim0
  simp only [hvol, hd0, hd1] at hid
  unfold familyCoeff
  simpa only [mul_assoc] using sub_eq_zero.mp hid

set_option maxHeartbeats 1600000 in
theorem proposition_3_5_5_family_integral_aux
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin (p + n) ⊕ Fin 0)) (hα : α.IsQF)
    (f : (c : Fin p → VF M) → IFn (settingAt hc S c) n)
    (hf : ∀ c, Holds ϖ γ (vfAssign c) →
      f c ∈ ifnAKCC (settingAt hc S c) n {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append c a))})
    (g : (c : Fin p → VF M) → IFn (settingAt hc S c) 0)
    (hg : ∀ c, Holds ϖ γ (vfAssign c) →
      integralIFn (settingAt hc S c) 0 (g c) = integralIFn (settingAt hc S c) n (f c))
    (H : KCCFamily p n) (G : KCCFamily p 0)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c))
    (hG : ∀ c, Holds ϖ γ (vfAssign c) → G.RepresentsAt hc ϖ c (settingAt hc S c) (g c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin p → L.carrier,
      L.HoldsAt γ c Fin.elim0 →
        G.loc L ψ c Fin.elim0 =
          ∫ a in {a : Fin n → L.carrier | L.HoldsAt α (Fin.append c a) Fin.elim0},
            H.loc L ψ c a ∂(dxMeasure L.carrier n) := by
  have hH' := hH
  unfold KCCFamily.RepresentsAt at hH'
  choose XH _ _ _ hrealH using hH'
  -- Bound 1: `G.loc = (lebFamily H).loc`
  obtain ⟨N_ind, hN_ind⟩ := proposition_3_5_family_indep_aux hc ϖ hU S hS γ hγ g G (lebFamily H) hG
    (fun c hcγ => lebFamily_representsAt hc ϖ (hg c hcγ) (hH c hcγ))
  -- Bound 2: uniform support bound on `d` and finite quotient support of `H`
  obtain ⟨N_supp, hN_supp⟩ := family_finite_support_eventually hc ϖ hU S hS γ hγ f H hH
  -- Bound 3: `𝒪_L`-invariance off `A_c(L)`
  obtain ⟨N_oo, hN_oo⟩ := family_ooInv_off_eventually hc ϖ hU S hS γ hγ α hα f hf H hH
  -- Bound 4: finiteness of `H.code i` fibre volumes
  have hfin1 (i : Fin H.r) := familyVolFinite_eventually hc ϖ hU S hS γ hγ (H.code i) (H.qf i)
    (fun c => ((settingAt hc S c).C.base : Set M))
    (fun V c hSV hcV => extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hSV c hcV)
    (fun c hcγ => XH c hcγ i)
    (fun c hcγ C hC => hrealH c hcγ i C hC)
  choose N_fin1 hN_fin1 using hfin1
  -- Bound 5: finiteness of `(lebFamily H).code i` fibre volumes
  have hfin2 (i : Fin H.r) := familyVolFinite_eventually hc ϖ hU S hS γ hγ
    ((lebFamily H).code i) ((lebFamily H).qf i)
    (fun c => ((settingAt hc S c).C.base : Set M))
    (fun V c hSV hcV => extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hSV c hcV)
    (fun c hcγ => Bounded.permObj (finCongr (Nat.add_assoc 1 n (H.k i))) (XH c hcγ i))
    (fun c hcγ C hC => reindexParamCode_realizesIn_pint hc ϖ (XH c hcγ i) (H.code i) c C hC
      (hrealH c hcγ i C hC))
  choose N_fin2 hN_fin2 using hfin2
  let N := max (max N_ind N_supp) (max N_oo (max (Finset.univ.sup N_fin1) (Finset.univ.sup N_fin2)))
  refine ⟨N, fun L hL ψ hψ c hcL => ?_⟩
  have hL_ind : N_ind < L.p := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hL
  have hL_supp : N_supp < L.p := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hL
  have hL_oo : N_oo < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  have hL_fin1 (i : Fin H.r) : N_fin1 i < L.p :=
    ((Finset.le_sup (f := N_fin1) (Finset.mem_univ i)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans_lt hL
  have hL_fin2 (i : Fin H.r) : N_fin2 i < L.p :=
    ((Finset.le_sup (f := N_fin2) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans_lt hL
  rw [hN_ind L hL_ind ψ hψ c hcL Fin.elim0]
  obtain ⟨j, hj, hfinH⟩ := hN_supp L hL_supp c hcL
  let S_L : Finset (L.carrier ⧸ mmSub L.carrier) :=
    (finite_quotient_fracIdeal L.carrier (j + 1)).toFinset
  have hvan_d (q : L.carrier ⧸ mmSub L.carrier) (hq : q ∉ S_L) (a : Fin n → L.carrier) :
      familyCoeff H L c (Quotient.out q) a = 0 := by
    apply hj a (Quotient.out q)
    intro hlt
    exact hq ((finite_quotient_fracIdeal L.carrier (j + 1)).mem_toFinset.mpr
      ((lt_ord_iff_add_one_le_ord L.carrier j (Quotient.out q)).mp hlt))
  have hint_slice (d : L.carrier) :
      Integrable (fun a : Fin n → L.carrier => familyCoeff H L c d a) (dxMeasure L.carrier n) ∧
      (∫ a : Fin n → L.carrier, familyCoeff H L c d a ∂(dxMeasure L.carrier n)) =
        familyCoeff (lebFamily H) L c d Fin.elim0 := by
    have hfib (i : Fin H.r) (a : Fin n → L.carrier) :
        (paramFibreCode (H.code i)).volL L (Fin.append c (Fin.append ![d] a)) Fin.elim0 < ⊤ :=
      hN_fin1 i L (hL_fin1 i) c hcL (Fin.append ![d] a)
    have hpint (i : Fin H.r) :
        (paramFibreCode (reindexParamCode (Nat.add_assoc 1 n (H.k i)) (H.code i))).volL L
          (Fin.append c ![d]) Fin.elim0 < ⊤ :=
      hN_fin2 i L (hL_fin2 i) c hcL ![d]
    constructor
    · unfold familyCoeff
      refine integrable_finsetSum _ fun i _ => ?_
      have hi := (integral_paramFibre_pint (H.code i) (H.qf i) L c ![d] (hfib i) (hpint i)).1
      simpa only [mul_assoc] using hi.const_mul (H.ε i : ℝ)
    · have hval := integral_paramFibre_signedPint H.k H.ε H.code H.qf L c ![d] hfib hpint
      unfold familyCoeff lebFamily
      simpa only [append_elim0] using hval
  have hsupp_lhs : Function.support (fun q : L.carrier ⧸ mmSub L.carrier =>
      (familyCoeff (lebFamily H) L c (Quotient.out q) Fin.elim0 : ℂ) * ψ (Quotient.out q)) ⊆
      (S_L : Set (L.carrier ⧸ mmSub L.carrier)) := by
    intro q hq
    by_contra hnot
    apply hq
    dsimp only
    rw [← (hint_slice (Quotient.out q)).2]
    simp [hvan_d q hnot]
  have hH_sum (a : Fin n → L.carrier) :
      H.loc L ψ c a =
        ∑ q ∈ S_L, (familyCoeff H L c (Quotient.out q) a : ℂ) * ψ (Quotient.out q) := by
    rw [loc_eq_spPsi, spPsi]
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra hnot
    exact hq (by simp [hvan_d q hnot a])
  have hlhs : (lebFamily H).loc L ψ c Fin.elim0 =
      ∫ a : Fin n → L.carrier, H.loc L ψ c a ∂(dxMeasure L.carrier n) := by
    rw [loc_eq_spPsi, spPsi, finsum_eq_sum_of_support_subset _ hsupp_lhs]
    have hterm (q : L.carrier ⧸ mmSub L.carrier) :
        (familyCoeff (lebFamily H) L c (Quotient.out q) Fin.elim0 : ℂ) * ψ (Quotient.out q) =
          ∫ a : Fin n → L.carrier,
            (familyCoeff H L c (Quotient.out q) a : ℂ) * ψ (Quotient.out q) ∂(dxMeasure L.carrier n) := by
      have hofReal : ((∫ a : Fin n → L.carrier,
            familyCoeff H L c (Quotient.out q) a ∂(dxMeasure L.carrier n) : ℝ) : ℂ) =
          ∫ a : Fin n → L.carrier,
            (familyCoeff H L c (Quotient.out q) a : ℂ) ∂(dxMeasure L.carrier n) :=
        (Complex.ofRealCLM.integral_comp_comm (hint_slice (Quotient.out q)).1).symm
      rw [← (hint_slice (Quotient.out q)).2, hofReal, ← integral_mul_const]
    simp_rw [hterm]
    rw [← integral_finsetSum]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun a => (hH_sum a).symm)
    · intro q _
      exact (Complex.ofRealCLM.integrable_comp (hint_slice (Quotient.out q)).1).mul_const _
  have hcompl : ∀ a : Fin n → L.carrier,
      a ∉ {a : Fin n → L.carrier | L.HoldsAt α (Fin.append c a) Fin.elim0} →
        H.loc L ψ c a = 0 := by
    intro a ha
    rw [loc_eq_spPsi]
    exact spPsi_eq_zero_of_invariant (hfinH a) (hN_oo L hL_oo c hcL a ha) hψ
  rw [hlhs, ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]

end Prop355Integral

end SpecializingHK.PaperIII.Section3.FamilyKCCLawsAux
