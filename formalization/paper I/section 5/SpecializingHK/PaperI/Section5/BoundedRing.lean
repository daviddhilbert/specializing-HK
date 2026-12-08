import Mathlib.NumberTheory.Padics.LocalField
import SpecializingHK.PaperI.Section5.Grading
import SpecializingHK.PaperI.Section5.Objects
import SpecializingHK.PaperI.Section5.Finiteness

/-!
# Paper I, Corollary 5.4: real-valued specialization on bounded classes

Over `𝕊_ϖ` (as in Corollary 4.17: `S.base = pointedBase hc ϖ`, henselian), the maps `vol_L`
induce a ring homomorphism `vol : K^bdd μVF[*] → ℝ^𝔏 / 𝔉` (`Filter.Germ largeP ℝ`): the class
of a bounded object with a parameter-free quantifier-free code `c` goes to the germ of
`L ↦ vol_L(c)`, which is finite for `p_L` large. It sends the class of `(𝔪, 0)` to `1`, hence
extends (uniquely) to the localization at this class, and the degree-zero component of that
localization (`HomogeneousLocalization.Away`) is not the zero ring.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue)

namespace SpecializingHK.PaperI.Section5

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

/-- For every `N`, there is a pointed local field with residue characteristic `> N`
(namely `ℚ_[p]` with distinguished point `p`, for a prime `p > N`). -/
private theorem exists_pointedLocalField_gt (N : ℕ) :
    ∃ L : PointedLocalField, N < L.p := by
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (N + 1)
  have : Fact p.Prime := ⟨hp⟩
  let v := vL ℚ_[p]
  have hp_lt : v (p : ℚ_[p]) < 1 := Padic.valuation_p_lt_one v
  have hp_ne : (p : ℚ_[p]) ≠ 0 := fun h =>
    Padic.valuation_p_ne_zero v (by rw [h, map_zero])
  let L : PointedLocalField :=
    { carrier := ℚ_[p]
      point := (p : ℚ_[p])
      isPoint := ⟨hp_ne, hp_lt⟩ }
  refine ⟨L, ?_⟩
  let z : v.valuationSubring := p
  have hz : (z : ℚ_[p]) = p := map_natCast v.valuationSubring.subtype p
  have hzero : (p : IsLocalRing.ResidueField v.valuationSubring) = 0 := by
    have hz0 := (IsLocalRing.residue_eq_zero_iff z).mpr
      ((Valuation.mem_maximalIdeal_iff ℚ_[p] v).mpr (hz.symm ▸ hp_lt))
    rwa [show z = (p : v.valuationSubring) from rfl, map_natCast] at hz0
  have hdvd : L.p ∣ p :=
    (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField v.valuationSubring) L.p p).mp hzero
  have hp_eq : p = L.p := (hp.dvd_iff_eq (p_prime ℚ_[p]).ne_one).mp hdvd
  omega

/-- The filter `𝔉` of large residue characteristic is proper (not `⊥`). -/
theorem largeP_neBot : largeP.NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hf : ∀ᶠ _ : PointedLocalField in largeP, False :=
    Filter.eventually_false_iff_eq_bot.mpr hbot
  obtain ⟨N, hN⟩ := (eventually_largeP_iff _).mp hf
  obtain ⟨L, hL⟩ := exists_pointedLocalField_gt N
  exact hN L hL

private def germToReal : Filter.Germ largeP ℝ≥0∞ → Filter.Germ largeP ℝ :=
  Filter.Germ.map ENNReal.toReal

private theorem germToReal_zero : germToReal 0 = 0 := by
  change ((fun _ : PointedLocalField => (0 : ℝ≥0∞).toReal) : Filter.Germ largeP ℝ) = 0
  simp only [ENNReal.toReal_zero]
  rfl

private theorem germToReal_one : germToReal 1 = 1 := by
  change ((fun _ : PointedLocalField => (1 : ℝ≥0∞).toReal) : Filter.Germ largeP ℝ) = 1
  simp only [ENNReal.toReal_one]
  rfl

private theorem germToReal_mul (x y : Filter.Germ largeP ℝ≥0∞) :
    germToReal (x * y) = germToReal x * germToReal y := by
  refine Filter.Germ.inductionOn₂ x y fun f g => ?_
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun _ => ENNReal.toReal_mul

private theorem germToReal_add {x y : Filter.Germ largeP ℝ≥0∞}
    {f g : PointedLocalField → ℝ≥0∞}
    (hx : x = (f : Filter.Germ largeP ℝ≥0∞)) (hf : ∀ᶠ L in largeP, f L < ⊤)
    (hy : y = (g : Filter.Germ largeP ℝ≥0∞)) (hg : ∀ᶠ L in largeP, g L < ⊤) :
    germToReal (x + y) = germToReal x + germToReal y := by
  rw [hx, hy]
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [hf, hg] with L hL₁ hL₂
  exact ENNReal.toReal_add hL₁.ne hL₂.ne

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : Section3.IsHenselian S.base)

/-- `(𝔪, 0)` has degree one. -/
theorem bddClass_M_mem_piece : bddClass hc hv S (bddM hc S) ∈ piece hc hv S 1 :=
  bddClass_mem_piece hc hv S (bddM hc S)

include hU hS hhens in
/-- **Corollary 5.4.** -/
theorem bdd_ring_hom :
    ∃ vol : BddRing hc hv S →+* Filter.Germ largeP ℝ,
      (∀ {k : ℕ} (A : BddObj hc S k) (c : VFCode 0 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A.1 →
        (∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤) ∧
          vol (bddClass hc hv S A) =
            ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
              PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) ∧
      vol (bddClass hc hv S (bddM hc S)) = 1 ∧
      (∃! vol' : Localization.Away (bddClass hc hv S (bddM hc S)) →+* Filter.Germ largeP ℝ,
        vol'.comp (algebraMap (BddRing hc hv S) _) = vol) ∧
      Nontrivial (HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S))) := by
  obtain ⟨_, volPlus, _, hvolPlus, _⟩ := Section4.germ_hom hc hv ϖ hU S hS hhens
  let vBdd : BddPositive hc hv S →+* Filter.Germ largeP ℝ≥0∞ :=
    volPlus.comp (forgetPositive hc hv S)
  have hvBdd_code : ∀ {k : ℕ} (A : BddObj hc S k) (c : VFCode 0 0 k), c.IsQF →
      c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A.1 →
      vBdd (bddPositiveClass hc hv S A) =
        ((fun L : PointedLocalField => c.volL L Fin.elim0 Fin.elim0 :
          PointedLocalField → ℝ≥0∞) : Filter.Germ largeP ℝ≥0∞) := by
    intro k A c hcq hcA
    change volPlus (forgetPositive hc hv S (bddPositiveClass hc hv S A)) = _
    rw [forgetPositive_class]
    exact hvolPlus A.1 c hcq hcA
  have hfin : ∀ x : GradedBddObj hc S,
      ∃ f : PointedLocalField → ℝ≥0∞,
        vBdd (PositiveGrothendieck.of (bddSemiringPresentation hc hv S) x) =
          (f : Filter.Germ largeP ℝ≥0∞) ∧
        ∀ᶠ L in largeP, f L < ⊤ := by
    rintro ⟨k, A⟩
    obtain ⟨c, hcq, hcA⟩ := exists_vfCode_paramFree hc ϖ hU S hS A.1
    exact ⟨fun L => c.volL L Fin.elim0 Fin.elim0,
      hvBdd_code A c hcq hcA,
      bounded_eventually_finite hc hv ϖ hU S hS hhens A.1 A.2 c hcq hcA⟩
  let inv : PositiveGrothendieck.Invariant (bddSemiringPresentation hc hv S)
      (R := Filter.Germ largeP ℝ) :=
    { toFun x := germToReal (vBdd (PositiveGrothendieck.of (bddSemiringPresentation hc hv S) x))
      iso h := by rw [PositiveGrothendieck.of_iso _ h]
      empty := by rw [PositiveGrothendieck.of_empty, vBdd.map_zero, germToReal_zero]
      unit := by rw [PositiveGrothendieck.of_unit, vBdd.map_one, germToReal_one]
      product a b := by rw [PositiveGrothendieck.of_product, vBdd.map_mul, germToReal_mul]
      scissor {a b c d} h := by
        obtain ⟨fa, ha, hfa⟩ := hfin a
        obtain ⟨fb, hb, hfb⟩ := hfin b
        obtain ⟨fc, hc', hfc⟩ := hfin c
        obtain ⟨fd, hd, hfd⟩ := hfin d
        rw [← germToReal_add ha hfa hb hfb, ← germToReal_add hc' hfc hd hfd,
          ← vBdd.map_add, ← vBdd.map_add, PositiveGrothendieck.of_scissor _ h] }
  let volPos : BddPositive hc hv S →+* Filter.Germ largeP ℝ :=
    PositiveGrothendieck.lift (bddSemiringPresentation hc hv S) inv
  let vol : BddRing hc hv S →+* Filter.Germ largeP ℝ :=
    Algebra.GrothendieckAddGroup.liftRingHom volPos
  have hvol_code : ∀ {k : ℕ} (A : BddObj hc S k) (c : VFCode 0 0 k), c.IsQF →
      c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A.1 →
      (∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤) ∧
        vol (bddClass hc hv S A) =
          ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
            PointedLocalField → ℝ) : Filter.Germ largeP ℝ) := by
    intro k A c hcq hcA
    refine ⟨bounded_eventually_finite hc hv ϖ hU S hS hhens A.1 A.2 c hcq hcA, ?_⟩
    rw [bddClass, Algebra.GrothendieckAddGroup.liftRingHom_apply_of]
    change PositiveGrothendieck.lift (bddSemiringPresentation hc hv S) inv
      (PositiveGrothendieck.of (bddSemiringPresentation hc hv S) ⟨k, A⟩) = _
    rw [PositiveGrothendieck.lift_of]
    change germToReal (vBdd (bddPositiveClass hc hv S A)) = _
    rw [hvBdd_code A c hcq hcA]
    rfl
  have hvolM : vol (bddClass hc hv S (bddM hc S)) = 1 := by
    rw [(hvol_code (bddM hc S) codeM codeM_isQF (codeM_realizes hc S ϖ)).2]
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun L => by
      change (codeM.volL L Fin.elim0 Fin.elim0).toReal = 1
      rw [codeM_volL, ENNReal.toReal_one]
  have hunit : IsUnit (vol (bddClass hc hv S (bddM hc S))) := by
    rw [hvolM]
    exact isUnit_one
  let vol' : Localization.Away (bddClass hc hv S (bddM hc S)) →+* Filter.Germ largeP ℝ :=
    IsLocalization.Away.lift (bddClass hc hv S (bddM hc S)) hunit
  have hvol'_comp : vol'.comp (algebraMap (BddRing hc hv S) _) = vol :=
    IsLocalization.Away.lift_comp (bddClass hc hv S (bddM hc S)) hunit
  have hvol'_uniq : ∀ g : Localization.Away (bddClass hc hv S (bddM hc S)) →+*
      Filter.Germ largeP ℝ,
      g.comp (algebraMap (BddRing hc hv S) _) = vol → g = vol' := by
    intro g hg
    exact IsLocalization.ringHom_ext (Submonoid.powers (bddClass hc hv S (bddM hc S)))
      (hg.trans hvol'_comp.symm)
  have hnt : Nontrivial (HomogeneousLocalization.Away (piece hc hv S)
      (bddClass hc hv S (bddM hc S))) := by
    have : largeP.NeBot := largeP_neBot
    refine nontrivial_of_ne 0 1 fun h => ?_
    have h01 : (0 : Filter.Germ largeP ℝ) = 1 := by
      have hv01 := congrArg (fun x => vol' x.val) h
      simpa only [HomogeneousLocalization.val_zero, HomogeneousLocalization.val_one,
        map_zero, map_one] using hv01
    exact zero_ne_one h01
  exact ⟨vol, hvol_code, hvolM, ⟨vol', hvol'_comp, hvol'_uniq⟩, hnt⟩

end SpecializingHK.PaperI.Section5
