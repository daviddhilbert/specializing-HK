import Mathlib.NumberTheory.Padics.LocalField
import Mathlib.Order.Filter.FilterProduct
import SpecializingHK.PaperI.Section5.Grading
import SpecializingHK.PaperI.Section5.Objects
import SpecializingHK.PaperI.Section5.Finiteness

/-!
# Paper I, Corollary 5.4: real-valued specialization on bounded classes

Over `𝕊_ϖ` (as in Corollary 4.17: `S.base = pointedBase hc ϖ`, henselian), the maps `vol_L`
induce a ring homomorphism `vol : K^bdd μVF[*] → ℝ^𝔏 / 𝔉` (`Filter.Germ largeP ℝ`): the class
of a bounded object with a parameter-free quantifier-free code `c` goes to the germ of
`L ↦ vol_L(c)`, which is finite for `p_L` large. It sends the class of `(𝔪, 0)` to `1`, hence
extends (uniquely) to the localization at this class (`bddVolLoc`) and in particular restricts to
a ring homomorphism on the degree-zero component (`bddVolDegZero`, on
`HomogeneousLocalization.Away`), which is therefore not the zero ring.

Over `dcl(ϖ, a)` for a VF tuple `a` (`S.base = generatedBase hc ϖ a`, henselian), the same
construction takes values in `Filter.Germ F ℝ` for local tuples `aL i` in `localField i` matching
`a` along a filter `F` on an index type `I` (`TupleMatching`, as in `Section4.germ_hom_tuple`):
`bdd_ring_hom_tuple` gives the ring homomorphism, its value law for quantifier-free codes at `a`,
`vol [(𝔪, 0)] = 1` (through `codeMParams`) and the unique extension to the localization; the
nontriviality of the degree-zero component (`bdd_ring_hom_tuple_nontrivial`) assumes `F.NeBot`.
`bdd_ring_hom` is the case of the empty tuple, `F = largeP`.

For every ultrafilter `𝔉'` on `𝔏` containing `𝔉` (`(𝔉' : Filter PointedLocalField) ≤ largeP`),
which exists by `Ultrafilter.of` since `largeP.NeBot`, the ultraproduct `ℝ^𝔏 / 𝔉'` is a field
(`Filter.Germ.instField`), and composing with `germToUltrafilter` gives ring homomorphisms into
that field from `K^bdd μVF[*]`, its localization at `[(𝔪, 0)]`, and the degree-zero component.

In `section PrimitivePointed`, `bdd_ring_hom_pointed`, `bdd_ring_hom_pointed_spec`, and
`bdd_ring_hom_to_field_pointed` state Corollary 5.4 and its ultraproduct-field consequence directly
from the primitive pointed setting and the Engler–Prestel henselization input
(`HenselizationInput ϖ`) alone, using Section 4's `pointedPaperBase` (`bddVolPointed`,
`bddVolLocPointed`, `bddVolDegZeroPointed`), as in `Section4.germ_hom_pointed`.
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

open private emptyTuple_assign pointedBase_generated pointed_tupleMatching
  from SpecializingHK.PaperI.Section5.Finiteness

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

/-- An ultrafilter `𝔉'` on `𝔏` containing `𝔉` (`(𝔉' : Filter PointedLocalField) ≤ largeP`),
constructed from `largeP_neBot` via `Ultrafilter.of`. -/
def largePUltrafilter : Ultrafilter PointedLocalField :=
  @Ultrafilter.of _ largeP largeP_neBot

/-- `largePUltrafilter` contains `𝔉` (`(largePUltrafilter : Filter _) ≤ largeP`). -/
theorem largePUltrafilter_le : (largePUltrafilter : Filter PointedLocalField) ≤ largeP :=
  @Ultrafilter.of_le _ largeP largeP_neBot

/-- There exists an ultrafilter `𝔉'` on `𝔏` containing `𝔉` (`(𝔉' : Filter _) ≤ largeP`). -/
theorem exists_ultrafilter_le_largeP :
    ∃ F : Ultrafilter PointedLocalField, (F : Filter PointedLocalField) ≤ largeP :=
  ⟨largePUltrafilter, largePUltrafilter_le⟩

/-- For every ultrafilter `𝔉'` on `𝔏`, the ultraproduct `ℝ^𝔏 / 𝔉'` is a field
(Mathlib's `Filter.Germ.instField`). -/
abbrev ultrafilterGermField (F : Ultrafilter PointedLocalField) :
    Field (Filter.Germ (F : Filter PointedLocalField) ℝ) :=
  inferInstance

/-- For every ultrafilter `𝔉'` on `𝔏`, the ultraproduct `ℝ^𝔏 / 𝔉'` satisfies `IsField`. -/
theorem isField_ultrafilterGerm (F : Ultrafilter PointedLocalField) :
    IsField (Filter.Germ (F : Filter PointedLocalField) ℝ) :=
  Field.toIsField (Filter.Germ (F : Filter PointedLocalField) ℝ)

/-- For an ultrafilter `𝔉'` on `𝔏` containing `𝔉` (`(𝔉' : Filter _) ≤ largeP`), the canonical
ring homomorphism `ℝ^𝔏 / 𝔉 → ℝ^𝔏 / 𝔉'` sending a germ along `𝔉` to its germ along `𝔉'`. -/
def germToUltrafilter (F : Ultrafilter PointedLocalField)
    (hF : (F : Filter PointedLocalField) ≤ largeP) :
    Filter.Germ largeP ℝ →+* Filter.Germ (F : Filter PointedLocalField) ℝ where
  toFun := Filter.Germ.map' id fun _ _ h => h.filter_mono hF
  map_one' := rfl
  map_mul' x y := Filter.Germ.inductionOn₂ x y fun _ _ => rfl
  map_zero' := rfl
  map_add' x y := Filter.Germ.inductionOn₂ x y fun _ _ => rfl

/-- `germToUltrafilter` sends the germ of a function along `𝔉` to its germ along `𝔉'`. -/
theorem germToUltrafilter_coe (F : Ultrafilter PointedLocalField)
    (hF : (F : Filter PointedLocalField) ≤ largeP) (f : PointedLocalField → ℝ) :
    germToUltrafilter F hF (f : Filter.Germ largeP ℝ) =
      (f : Filter.Germ (F : Filter PointedLocalField) ℝ) :=
  rfl

private def germToReal {I : Type*} {F : Filter I} : Filter.Germ F ℝ≥0∞ → Filter.Germ F ℝ :=
  Filter.Germ.map ENNReal.toReal

private theorem germToReal_zero {I : Type*} {F : Filter I} : germToReal (F := F) 0 = 0 := by
  change ((fun _ : I => (0 : ℝ≥0∞).toReal) : Filter.Germ F ℝ) = 0
  simp only [ENNReal.toReal_zero]
  rfl

private theorem germToReal_one {I : Type*} {F : Filter I} : germToReal (F := F) 1 = 1 := by
  change ((fun _ : I => (1 : ℝ≥0∞).toReal) : Filter.Germ F ℝ) = 1
  simp only [ENNReal.toReal_one]
  rfl

private theorem germToReal_mul {I : Type*} {F : Filter I} (x y : Filter.Germ F ℝ≥0∞) :
    germToReal (x * y) = germToReal x * germToReal y := by
  refine Filter.Germ.inductionOn₂ x y fun f g => ?_
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun _ => ENNReal.toReal_mul

private theorem germToReal_add {I : Type*} {F : Filter I} {x y : Filter.Germ F ℝ≥0∞}
    {f g : I → ℝ≥0∞}
    (hx : x = (f : Filter.Germ F ℝ≥0∞)) (hf : ∀ᶠ i in F, f i < ⊤)
    (hy : y = (g : Filter.Germ F ℝ≥0∞)) (hg : ∀ᶠ i in F, g i < ⊤) :
    germToReal (x + y) = germToReal x + germToReal y := by
  rw [hx, hy]
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [hf, hg] with i hi₁ hi₂
  exact ENNReal.toReal_add hi₁.ne hi₂.ne

section TupleBase

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M)
  {r : ℕ} (a : Fin r → VF M)
  (hS : S.base = generatedBase hc ϖ (fun j => (a j).val))
  (hhens : Section3.IsHenselian S.base)
  {I : Type 1} (F : Filter I) (localField : I → PointedLocalField)
  (aL : (i : I) → Fin r → (localField i).carrier)

local notation "s" => (Sum.elim (Subtype.val ∘ a) Fin.elim0)

variable (hMatch : TupleMatching ϖ (Sum.elim (Subtype.val ∘ a) Fin.elim0) F localField aL)

include hU hS hhens hMatch in
/-- **Corollary 5.4 over a VF tuple.** Over `dcl(ϖ, a)` (henselian), for local tuples `aL i`
in `localField i` matching `a` along the filter `F` (`TupleMatching`), the maps `vol_L` at
`aL i` induce a ring homomorphism `vol : K^bdd μVF[*] → ℝ^I / F` (`Filter.Germ F ℝ`). The class
of a bounded object with a quantifier-free code `c` at `a` goes to the germ of
`i ↦ vol_{L_i}(c)(aL i)`, which is finite for `F`-almost every `i`. It sends the class of
`(𝔪, 0)` to `1`, hence extends uniquely to the localization at this class.
No properness of `F` is assumed; see `bdd_ring_hom_tuple_nontrivial`. -/
theorem bdd_ring_hom_tuple :
    ∃ vol : BddRing hc hv S →+* Filter.Germ F ℝ,
      (∀ {k : ℕ} (A : BddObj hc S k) (c : VFCode r 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ s A.1 →
        (∀ᶠ i in F, c.volL (localField i) (aL i) Fin.elim0 < ⊤) ∧
          vol (bddClass hc hv S A) =
            ((fun i : I => (c.volL (localField i) (aL i) Fin.elim0).toReal : I → ℝ) :
              Filter.Germ F ℝ)) ∧
      vol (bddClass hc hv S (bddM hc S)) = 1 ∧
      (∃! vol' : Localization.Away (bddClass hc hv S (bddM hc S)) →+* Filter.Germ F ℝ,
        vol'.comp (algebraMap (BddRing hc hv S) _) = vol) := by
  obtain ⟨_, volPlus, _, hvolPlus, _⟩ :=
    germ_hom_tuple hc hv ϖ hU S a hS hhens F localField aL hMatch
  have hfinite : ∀ {k : ℕ} (A : BddObj hc S k) (c : VFCode r 0 k), c.IsQF →
      c.RealizesIn hc S.toGammaGroundContext.base ϖ s A.1 →
      ∀ᶠ i in F, c.volL (localField i) (aL i) Fin.elim0 < ⊤ :=
    fun A c hcq hcA => bounded_eventually_finite_tuple hc hv ϖ hU S a hS hhens F localField aL
      hMatch A.1 A.2 c hcq hcA
  let vBdd : BddPositive hc hv S →+* Filter.Germ F ℝ≥0∞ :=
    volPlus.comp (forgetPositive hc hv S)
  have hvBdd_code : ∀ {k : ℕ} (A : BddObj hc S k) (c : VFCode r 0 k), c.IsQF →
      c.RealizesIn hc S.toGammaGroundContext.base ϖ s A.1 →
      vBdd (bddPositiveClass hc hv S A) =
        ((fun i : I => c.volL (localField i) (aL i) Fin.elim0 : I → ℝ≥0∞) :
          Filter.Germ F ℝ≥0∞) := by
    intro k A c hcq hcA
    change volPlus (forgetPositive hc hv S (bddPositiveClass hc hv S A)) = _
    rw [forgetPositive_class]
    exact hvolPlus A.1 c hcq hcA
  have hfin : ∀ x : GradedBddObj hc S,
      ∃ f : I → ℝ≥0∞,
        vBdd (PositiveGrothendieck.of (bddSemiringPresentation hc hv S) x) =
          (f : Filter.Germ F ℝ≥0∞) ∧
        ∀ᶠ i in F, f i < ⊤ := by
    rintro ⟨k, A⟩
    obtain ⟨c, hcq, hcA⟩ := exists_vfCode_tuple hc ϖ S a hS A.1
    exact ⟨fun i => c.volL (localField i) (aL i) Fin.elim0,
      hvBdd_code A c hcq hcA, hfinite A c hcq hcA⟩
  let inv : PositiveGrothendieck.Invariant (bddSemiringPresentation hc hv S)
      (R := Filter.Germ F ℝ) :=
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
  let volPos : BddPositive hc hv S →+* Filter.Germ F ℝ :=
    PositiveGrothendieck.lift (bddSemiringPresentation hc hv S) inv
  let vol : BddRing hc hv S →+* Filter.Germ F ℝ :=
    Algebra.GrothendieckAddGroup.liftRingHom volPos
  have hvol_code : ∀ {k : ℕ} (A : BddObj hc S k) (c : VFCode r 0 k), c.IsQF →
      c.RealizesIn hc S.toGammaGroundContext.base ϖ s A.1 →
      (∀ᶠ i in F, c.volL (localField i) (aL i) Fin.elim0 < ⊤) ∧
        vol (bddClass hc hv S A) =
          ((fun i : I => (c.volL (localField i) (aL i) Fin.elim0).toReal : I → ℝ) :
            Filter.Germ F ℝ) := by
    intro k A c hcq hcA
    refine ⟨hfinite A c hcq hcA, ?_⟩
    rw [bddClass, Algebra.GrothendieckAddGroup.liftRingHom_apply_of]
    change PositiveGrothendieck.lift (bddSemiringPresentation hc hv S) inv
      (PositiveGrothendieck.of (bddSemiringPresentation hc hv S) ⟨k, A⟩) = _
    rw [PositiveGrothendieck.lift_of]
    change germToReal (vBdd (bddPositiveClass hc hv S A)) = _
    rw [hvBdd_code A c hcq hcA]
    rfl
  have hvolM : vol (bddClass hc hv S (bddM hc S)) = 1 := by
    rw [(hvol_code (bddM hc S) (codeMParams r 0) (codeMParams_isQF r 0)
      (codeMParams_realizes hc S ϖ s)).2]
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun i => by
      change ((codeMParams r 0).volL (localField i) (aL i) Fin.elim0).toReal = 1
      rw [codeMParams_volL, ENNReal.toReal_one]
  have hunit : IsUnit (vol (bddClass hc hv S (bddM hc S))) := by
    rw [hvolM]
    exact isUnit_one
  let vol' : Localization.Away (bddClass hc hv S (bddM hc S)) →+* Filter.Germ F ℝ :=
    IsLocalization.Away.lift (bddClass hc hv S (bddM hc S)) hunit
  have hvol'_comp : vol'.comp (algebraMap (BddRing hc hv S) _) = vol :=
    IsLocalization.Away.lift_comp (bddClass hc hv S (bddM hc S)) hunit
  have hvol'_uniq : ∀ g : Localization.Away (bddClass hc hv S (bddM hc S)) →+*
      Filter.Germ F ℝ,
      g.comp (algebraMap (BddRing hc hv S) _) = vol → g = vol' := by
    intro g hg
    exact IsLocalization.ringHom_ext (Submonoid.powers (bddClass hc hv S (bddM hc S)))
      (hg.trans hvol'_comp.symm)
  exact ⟨vol, hvol_code, hvolM, ⟨vol', hvol'_comp, hvol'_uniq⟩⟩

include hU hS hhens hMatch in
/-- **Corollary 5.4 over a VF tuple** (nontriviality): if the filter `F` is proper, the
degree-zero component of the localization of `K^bdd μVF[*]` at `[(𝔪, 0)]` is not the zero ring,
since the extension of `vol` from `bdd_ring_hom_tuple` restricts to a unital ring homomorphism
from it into the nonzero ring `ℝ^I / F`. -/
theorem bdd_ring_hom_tuple_nontrivial [F.NeBot] :
    Nontrivial (HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S))) := by
  obtain ⟨_, _, _, vol', _, _⟩ := bdd_ring_hom_tuple hc hv ϖ hU S a hS hhens F localField aL hMatch
  exact (vol'.comp (algebraMap
    (HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S)))
    (Localization.Away (bddClass hc hv S (bddM hc S))))).domain_nontrivial

end TupleBase

section PointedBase

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : Section3.IsHenselian S.base)

/-- `(𝔪, 0)` has degree one. -/
theorem bddClass_M_mem_piece : bddClass hc hv S (bddM hc S) ∈ piece hc hv S 1 :=
  bddClass_mem_piece hc hv S (bddM hc S)

/-- `[(𝔪, 0)]^n` has degree `n`. -/
theorem bddClass_M_pow_mem_piece (n : ℕ) :
    (bddClass hc hv S (bddM hc S)) ^ n ∈ piece hc hv S n := by
  simpa only [smul_eq_mul, mul_one] using
    SetLike.pow_mem_graded n (bddClass_M_mem_piece hc hv S)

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
  have hbase := pointedBase_generated hc ϖ S hS
  have hMatch := pointed_tupleMatching hc hv ϖ hU S hS hhens
  obtain ⟨vol, hvol, hM, hloc⟩ := bdd_ring_hom_tuple hc hv ϖ hU S Fin.elim0 hbase hhens
    largeP id (fun _ => Fin.elim0) hMatch
  have : largeP.NeBot := largeP_neBot
  refine ⟨vol, fun A c hcq hcA => hvol A c hcq ?_, hM, hloc,
    bdd_ring_hom_tuple_nontrivial hc hv ϖ hU S Fin.elim0 hbase hhens largeP id
      (fun _ => Fin.elim0) hMatch⟩
  rw [emptyTuple_assign]
  exact hcA

/-! ## The specialization maps on `K^bdd μVF[*]`, its localization, and its degree-zero part -/

/-- The specialization ring homomorphism `vol : K^bdd μVF[*] → ℝ^𝔏 / 𝔉` of Corollary 5.4. -/
def bddVol : BddRing hc hv S →+* Filter.Germ largeP ℝ :=
  (bdd_ring_hom hc hv ϖ hU S hS hhens).choose

/-- Value of `bddVol` on the class of a bounded object with a parameter-free quantifier-free code,
together with finiteness of `vol_L` for `p_L` large. -/
theorem bddVol_spec {k : ℕ} (A : BddObj hc S k) (c : VFCode 0 0 k) (hcq : c.IsQF)
    (hcA : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A.1) :
    (∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤) ∧
      bddVol hc hv ϖ hU S hS hhens (bddClass hc hv S A) =
        ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
          PointedLocalField → ℝ) : Filter.Germ largeP ℝ) :=
  (bdd_ring_hom hc hv ϖ hU S hS hhens).choose_spec.1 A c hcq hcA

/-- `bddVol` sends the class of `(𝔪, 0)` to `1`. -/
theorem bddVol_M :
    bddVol hc hv ϖ hU S hS hhens (bddClass hc hv S (bddM hc S)) = 1 :=
  (bdd_ring_hom hc hv ϖ hU S hS hhens).choose_spec.2.1

/-- `bddVol` is uniquely determined by its values on classes of bounded objects. -/
theorem bddVol_unique (g : BddRing hc hv S →+* Filter.Germ largeP ℝ)
    (hg : ∀ {k : ℕ} (A : BddObj hc S k) (c : VFCode 0 0 k), c.IsQF →
      c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A.1 →
      g (bddClass hc hv S A) =
        ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
          PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) :
    g = bddVol hc hv ϖ hU S hS hhens := by
  apply Algebra.GrothendieckAddGroup.ringHom_ext
  have hpos : g.comp Algebra.GrothendieckAddGroup.ofRingHom =
      (bddVol hc hv ϖ hU S hS hhens).comp Algebra.GrothendieckAddGroup.ofRingHom := by
    apply PositiveGrothendieck.hom_ext
    rintro ⟨k, A⟩
    obtain ⟨c, hcq, hcA⟩ := exists_vfCode_paramFree hc ϖ hU S hS A.1
    exact (hg A c hcq hcA).trans (bddVol_spec hc hv ϖ hU S hS hhens A c hcq hcA).2.symm
  intro z
  exact DFunLike.congr_fun hpos z

/-- The unique extension of `bddVol` to the localization `K^bdd μVF[*][[(𝔪, 0)]⁻¹]`. -/
def bddVolLoc :
    Localization.Away (bddClass hc hv S (bddM hc S)) →+* Filter.Germ largeP ℝ :=
  IsLocalization.Away.lift (bddClass hc hv S (bddM hc S))
    (by rw [bddVol_M hc hv ϖ hU S hS hhens]; exact isUnit_one)

/-- `bddVolLoc` extends `bddVol` along the localization map. -/
theorem bddVolLoc_comp :
    (bddVolLoc hc hv ϖ hU S hS hhens).comp
        (algebraMap (BddRing hc hv S) (Localization.Away (bddClass hc hv S (bddM hc S)))) =
      bddVol hc hv ϖ hU S hS hhens :=
  IsLocalization.Away.lift_comp (bddClass hc hv S (bddM hc S)) _

/-- `bddVolLoc` is the unique extension of `bddVol` to the localization at `[(𝔪, 0)]`. -/
theorem bddVolLoc_unique
    (g : Localization.Away (bddClass hc hv S (bddM hc S)) →+* Filter.Germ largeP ℝ)
    (hg : g.comp (algebraMap (BddRing hc hv S) _) = bddVol hc hv ϖ hU S hS hhens) :
    g = bddVolLoc hc hv ϖ hU S hS hhens :=
  IsLocalization.ringHom_ext (Submonoid.powers (bddClass hc hv S (bddM hc S)))
    (hg.trans (bddVolLoc_comp hc hv ϖ hU S hS hhens).symm)

/-- On a fraction `x / [(𝔪, 0)]^n` in the localization, `bddVolLoc` takes the value `bddVol x`
(since `bddVol [(𝔪, 0)] = 1`). -/
theorem bddVolLoc_mk (x : BddRing hc hv S) (n : ℕ) :
    bddVolLoc hc hv ϖ hU S hS hhens
        (Localization.mk x ⟨(bddClass hc hv S (bddM hc S)) ^ n, ⟨n, rfl⟩⟩) =
      bddVol hc hv ϖ hU S hS hhens x := by
  let m := bddClass hc hv S (bddM hc S)
  let s : Submonoid.powers m := ⟨m ^ n, ⟨n, rfl⟩⟩
  have hspec :
      algebraMap (BddRing hc hv S) (Localization.Away m) s.1 *
          (Localization.mk x s : Localization.Away m) =
        algebraMap (BddRing hc hv S) (Localization.Away m) x := by
    rw [Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul,
      IsLocalization.mk'_mul_cancel_left]
  have happ := congrArg (bddVolLoc hc hv ϖ hU S hS hhens) hspec
  rw [map_mul] at happ
  have hcomp := fun r => DFunLike.congr_fun (bddVolLoc_comp hc hv ϖ hU S hS hhens) r
  dsimp only [RingHom.coe_comp, Function.comp_apply] at hcomp
  rw [hcomp, hcomp, show s.1 = m ^ n from rfl, map_pow,
    bddVol_M hc hv ϖ hU S hS hhens, one_pow, one_mul] at happ
  exact happ

/-- **Corollary 5.4** (degree-zero map): the ring homomorphism from the degree-zero component
`HomogeneousLocalization.Away` of the localization at `[(𝔪, 0)]` to `ℝ^𝔏 / 𝔉`, obtained as the
restriction of `bddVolLoc` along `HomogeneousLocalization.val`. -/
def bddVolDegZero :
    HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S)) →+*
      Filter.Germ largeP ℝ :=
  (bddVolLoc hc hv ϖ hU S hS hhens).comp
    (algebraMap
      (HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S)))
      (Localization.Away (bddClass hc hv S (bddM hc S))))

/-- `bddVolDegZero` is the composition of `bddVolLoc` with the canonical ring inclusion
`HomogeneousLocalization.Away →+* Localization.Away`. -/
theorem bddVolDegZero_eq_comp_algebraMap :
    bddVolDegZero hc hv ϖ hU S hS hhens =
      (bddVolLoc hc hv ϖ hU S hS hhens).comp
        (algebraMap
          (HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S)))
          (Localization.Away (bddClass hc hv S (bddM hc S)))) :=
  rfl

/-- `bddVolDegZero` is the restriction of `bddVolLoc` along `HomogeneousLocalization.val`. -/
theorem bddVolDegZero_eq_comp :
    (bddVolDegZero hc hv ϖ hU S hS hhens :
        HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S)) →
          Filter.Germ largeP ℝ) =
      (bddVolLoc hc hv ϖ hU S hS hhens) ∘ HomogeneousLocalization.val :=
  rfl

/-- Pointwise form: `bddVolDegZero y = bddVolLoc y.val`. -/
theorem bddVolDegZero_apply
    (y : HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S))) :
    bddVolDegZero hc hv ϖ hU S hS hhens y = bddVolLoc hc hv ϖ hU S hS hhens y.val :=
  rfl

/-- On a degree-zero fraction `x / [(𝔪, 0)]^n` (`x` of degree `n`), `bddVolDegZero` takes the
value `bddVol x`. -/
theorem bddVolDegZero_mk (n : ℕ) (x : BddRing hc hv S) (hx : x ∈ piece hc hv S n) :
    bddVolDegZero hc hv ϖ hU S hS hhens
        (HomogeneousLocalization.mk
          ⟨n, ⟨x, hx⟩,
            ⟨(bddClass hc hv S (bddM hc S)) ^ n, bddClass_M_pow_mem_piece hc hv S n⟩,
            ⟨n, rfl⟩⟩) =
      bddVol hc hv ϖ hU S hS hhens x := by
  rw [bddVolDegZero_apply, HomogeneousLocalization.val_mk, bddVolLoc_mk]

/-- On a degree-zero fraction `Away.mk ... n x hx` (`x / [(𝔪, 0)]^n`), `bddVolDegZero` takes the
value `bddVol x`. -/
theorem bddVolDegZero_awayMk (n : ℕ) (x : BddRing hc hv S) (hx : x ∈ piece hc hv S (n • 1)) :
    bddVolDegZero hc hv ϖ hU S hS hhens
        (HomogeneousLocalization.Away.mk (piece hc hv S) (bddClass_M_mem_piece hc hv S) n x hx) =
      bddVol hc hv ϖ hU S hS hhens x := by
  rw [bddVolDegZero_apply, HomogeneousLocalization.Away.val_mk, bddVolLoc_mk]

/-- On a degree-zero fraction `[A] / [(𝔪, 0)]^n` for a bounded object `A` of degree `n` with a
parameter-free quantifier-free code `c`, `bddVolDegZero` takes the germ of `L ↦ (vol_L c).toReal`. -/
theorem bddVolDegZero_class {n : ℕ} (A : BddObj hc S n) (c : VFCode 0 0 n) (hcq : c.IsQF)
    (hcA : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A.1) :
    bddVolDegZero hc hv ϖ hU S hS hhens
        (HomogeneousLocalization.mk
          ⟨n, ⟨bddClass hc hv S A, bddClass_mem_piece hc hv S A⟩,
            ⟨(bddClass hc hv S (bddM hc S)) ^ n, bddClass_M_pow_mem_piece hc hv S n⟩,
            ⟨n, rfl⟩⟩) =
      ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
        PointedLocalField → ℝ) : Filter.Germ largeP ℝ) := by
  rw [bddVolDegZero_mk, (bddVol_spec hc hv ϖ hU S hS hhens A c hcq hcA).2]

/-- `bddVolDegZero` is uniquely determined by its values on fractions `x / [(𝔪, 0)]^n`. -/
theorem bddVolDegZero_unique
    (g : HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S)) →+*
      Filter.Germ largeP ℝ)
    (hg : ∀ (n : ℕ) (x : BddRing hc hv S) (hx : x ∈ piece hc hv S (n • 1)),
      g (HomogeneousLocalization.Away.mk (piece hc hv S) (bddClass_M_mem_piece hc hv S) n x hx) =
        bddVol hc hv ϖ hU S hS hhens x) :
    g = bddVolDegZero hc hv ϖ hU S hS hhens := by
  ext y
  obtain ⟨n, x, hx, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (piece hc hv S) (bddClass_M_mem_piece hc hv S) y
  exact (hg n x hx).trans (bddVolDegZero_awayMk hc hv ϖ hU S hS hhens n x hx).symm

/-! ## After Corollary 5.4: homomorphisms into ultraproduct fields `ℝ^𝔏 / 𝔉'` -/

/-- For an ultrafilter `𝔉'` on `𝔏` containing `𝔉`, the composite ring homomorphism from
`K^bdd μVF[*]` into the field `ℝ^𝔏 / 𝔉'`. -/
def bddVolToUltrafilter (F : Ultrafilter PointedLocalField)
    (hF : (F : Filter PointedLocalField) ≤ largeP) :
    BddRing hc hv S →+* Filter.Germ (F : Filter PointedLocalField) ℝ :=
  (germToUltrafilter F hF).comp (bddVol hc hv ϖ hU S hS hhens)

/-- Value of `bddVolToUltrafilter` on the class of a bounded object with a parameter-free
quantifier-free code. -/
theorem bddVolToUltrafilter_class (F : Ultrafilter PointedLocalField)
    (hF : (F : Filter PointedLocalField) ≤ largeP) {k : ℕ} (A : BddObj hc S k)
    (c : VFCode 0 0 k) (hcq : c.IsQF)
    (hcA : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A.1) :
    bddVolToUltrafilter hc hv ϖ hU S hS hhens F hF (bddClass hc hv S A) =
      ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
        PointedLocalField → ℝ) : Filter.Germ (F : Filter PointedLocalField) ℝ) := by
  change germToUltrafilter F hF (bddVol hc hv ϖ hU S hS hhens (bddClass hc hv S A)) = _
  rw [(bddVol_spec hc hv ϖ hU S hS hhens A c hcq hcA).2, germToUltrafilter_coe]

/-- `bddVolToUltrafilter` sends `[(𝔪, 0)]` to `1`. -/
theorem bddVolToUltrafilter_M (F : Ultrafilter PointedLocalField)
    (hF : (F : Filter PointedLocalField) ≤ largeP) :
    bddVolToUltrafilter hc hv ϖ hU S hS hhens F hF (bddClass hc hv S (bddM hc S)) = 1 := by
  change germToUltrafilter F hF (bddVol hc hv ϖ hU S hS hhens (bddClass hc hv S (bddM hc S))) = 1
  rw [bddVol_M, map_one]

/-- For an ultrafilter `𝔉'` on `𝔏` containing `𝔉`, the composite ring homomorphism from the
localization `K^bdd μVF[*][[(𝔪, 0)]⁻¹]` into the field `ℝ^𝔏 / 𝔉'`. -/
def bddVolLocToUltrafilter (F : Ultrafilter PointedLocalField)
    (hF : (F : Filter PointedLocalField) ≤ largeP) :
    Localization.Away (bddClass hc hv S (bddM hc S)) →+*
      Filter.Germ (F : Filter PointedLocalField) ℝ :=
  (germToUltrafilter F hF).comp (bddVolLoc hc hv ϖ hU S hS hhens)

/-- `bddVolLocToUltrafilter` extends `bddVolToUltrafilter` along the localization map. -/
theorem bddVolLocToUltrafilter_comp (F : Ultrafilter PointedLocalField)
    (hF : (F : Filter PointedLocalField) ≤ largeP) :
    (bddVolLocToUltrafilter hc hv ϖ hU S hS hhens F hF).comp
        (algebraMap (BddRing hc hv S) (Localization.Away (bddClass hc hv S (bddM hc S)))) =
      bddVolToUltrafilter hc hv ϖ hU S hS hhens F hF := by
  rw [bddVolLocToUltrafilter, RingHom.comp_assoc, bddVolLoc_comp]
  rfl

/-- On a fraction `x / [(𝔪, 0)]^n`, `bddVolLocToUltrafilter` takes the value
`bddVolToUltrafilter x`. -/
theorem bddVolLocToUltrafilter_mk (F : Ultrafilter PointedLocalField)
    (hF : (F : Filter PointedLocalField) ≤ largeP) (x : BddRing hc hv S) (n : ℕ) :
    bddVolLocToUltrafilter hc hv ϖ hU S hS hhens F hF
        (Localization.mk x ⟨(bddClass hc hv S (bddM hc S)) ^ n, ⟨n, rfl⟩⟩) =
      bddVolToUltrafilter hc hv ϖ hU S hS hhens F hF x := by
  change germToUltrafilter F hF (bddVolLoc hc hv ϖ hU S hS hhens _) = _
  rw [bddVolLoc_mk]
  rfl

/-- For an ultrafilter `𝔉'` on `𝔏` containing `𝔉`, the composite ring homomorphism from the
degree-zero component `HomogeneousLocalization.Away` of the localization at `[(𝔪, 0)]` into the
field `ℝ^𝔏 / 𝔉'`. -/
def bddVolDegZeroToUltrafilter (F : Ultrafilter PointedLocalField)
    (hF : (F : Filter PointedLocalField) ≤ largeP) :
    HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S)) →+*
      Filter.Germ (F : Filter PointedLocalField) ℝ :=
  (germToUltrafilter F hF).comp (bddVolDegZero hc hv ϖ hU S hS hhens)

/-- `bddVolDegZeroToUltrafilter` is the restriction of `bddVolLocToUltrafilter` along
`HomogeneousLocalization.val`. -/
theorem bddVolDegZeroToUltrafilter_eq_comp (F : Ultrafilter PointedLocalField)
    (hF : (F : Filter PointedLocalField) ≤ largeP) :
    (bddVolDegZeroToUltrafilter hc hv ϖ hU S hS hhens F hF :
        HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S)) →
          Filter.Germ (F : Filter PointedLocalField) ℝ) =
      (bddVolLocToUltrafilter hc hv ϖ hU S hS hhens F hF) ∘ HomogeneousLocalization.val :=
  rfl

/-- Pointwise form: `bddVolDegZeroToUltrafilter y = bddVolLocToUltrafilter y.val`. -/
theorem bddVolDegZeroToUltrafilter_apply (F : Ultrafilter PointedLocalField)
    (hF : (F : Filter PointedLocalField) ≤ largeP)
    (y : HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S))) :
    bddVolDegZeroToUltrafilter hc hv ϖ hU S hS hhens F hF y =
      bddVolLocToUltrafilter hc hv ϖ hU S hS hhens F hF y.val :=
  rfl

/-- On a degree-zero fraction `x / [(𝔪, 0)]^n`, `bddVolDegZeroToUltrafilter` takes the value
`bddVolToUltrafilter x`. -/
theorem bddVolDegZeroToUltrafilter_mk (F : Ultrafilter PointedLocalField)
    (hF : (F : Filter PointedLocalField) ≤ largeP) (n : ℕ) (x : BddRing hc hv S)
    (hx : x ∈ piece hc hv S n) :
    bddVolDegZeroToUltrafilter hc hv ϖ hU S hS hhens F hF
        (HomogeneousLocalization.mk
          ⟨n, ⟨x, hx⟩,
            ⟨(bddClass hc hv S (bddM hc S)) ^ n, bddClass_M_pow_mem_piece hc hv S n⟩,
            ⟨n, rfl⟩⟩) =
      bddVolToUltrafilter hc hv ϖ hU S hS hhens F hF x := by
  change germToUltrafilter F hF (bddVolDegZero hc hv ϖ hU S hS hhens _) = _
  rw [bddVolDegZero_mk]
  rfl

/-- On a degree-zero fraction `Away.mk ... n x hx`, `bddVolDegZeroToUltrafilter` takes the value
`bddVolToUltrafilter x`. -/
theorem bddVolDegZeroToUltrafilter_awayMk (F : Ultrafilter PointedLocalField)
    (hF : (F : Filter PointedLocalField) ≤ largeP) (n : ℕ) (x : BddRing hc hv S)
    (hx : x ∈ piece hc hv S (n • 1)) :
    bddVolDegZeroToUltrafilter hc hv ϖ hU S hS hhens F hF
        (HomogeneousLocalization.Away.mk (piece hc hv S) (bddClass_M_mem_piece hc hv S) n x hx) =
      bddVolToUltrafilter hc hv ϖ hU S hS hhens F hF x := by
  change germToUltrafilter F hF (bddVolDegZero hc hv ϖ hU S hS hhens _) = _
  rw [bddVolDegZero_awayMk]
  rfl

/-- On a degree-zero fraction `[A] / [(𝔪, 0)]^n` for a bounded object `A` of degree `n` with a
parameter-free quantifier-free code `c`, `bddVolDegZeroToUltrafilter` takes the germ along `𝔉'`
of `L ↦ (vol_L c).toReal`. -/
theorem bddVolDegZeroToUltrafilter_class (F : Ultrafilter PointedLocalField)
    (hF : (F : Filter PointedLocalField) ≤ largeP) {n : ℕ} (A : BddObj hc S n)
    (c : VFCode 0 0 n) (hcq : c.IsQF)
    (hcA : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A.1) :
    bddVolDegZeroToUltrafilter hc hv ϖ hU S hS hhens F hF
        (HomogeneousLocalization.mk
          ⟨n, ⟨bddClass hc hv S A, bddClass_mem_piece hc hv S A⟩,
            ⟨(bddClass hc hv S (bddM hc S)) ^ n, bddClass_M_pow_mem_piece hc hv S n⟩,
            ⟨n, rfl⟩⟩) =
      ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
        PointedLocalField → ℝ) : Filter.Germ (F : Filter PointedLocalField) ℝ) := by
  rw [bddVolDegZeroToUltrafilter_mk,
    bddVolToUltrafilter_class hc hv ϖ hU S hS hhens F hF A c hcq hcA]

/-- **After Corollary 5.4**: there exists an ultrafilter `𝔉'` on `𝔏` containing `𝔉`, and for
every such `𝔉'`, the ultraproduct `ℝ^𝔏 / 𝔉'` is a field (`Filter.Germ.instField`) into which
`K^bdd μVF[*]`, its localization at `[(𝔪, 0)]`, and the degree-zero component of that
localization admit compatible ring homomorphisms factoring through `ℝ^𝔏 / 𝔉`. -/
theorem bdd_ring_hom_to_field :
    (∃ F : Ultrafilter PointedLocalField, (F : Filter PointedLocalField) ≤ largeP) ∧
    ∀ (F : Ultrafilter PointedLocalField) (hF : (F : Filter PointedLocalField) ≤ largeP),
      IsField (Filter.Germ (F : Filter PointedLocalField) ℝ) ∧
      ∃ (φ : BddRing hc hv S →+* Filter.Germ (F : Filter PointedLocalField) ℝ)
        (φ' : Localization.Away (bddClass hc hv S (bddM hc S)) →+*
          Filter.Germ (F : Filter PointedLocalField) ℝ)
        (φ₀ : HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S)) →+*
          Filter.Germ (F : Filter PointedLocalField) ℝ),
        φ = (germToUltrafilter F hF).comp (bddVol hc hv ϖ hU S hS hhens) ∧
        φ' = (germToUltrafilter F hF).comp (bddVolLoc hc hv ϖ hU S hS hhens) ∧
        φ₀ = (germToUltrafilter F hF).comp (bddVolDegZero hc hv ϖ hU S hS hhens) ∧
        φ'.comp (algebraMap (BddRing hc hv S) _) = φ ∧
        (∀ y, φ₀ y = φ' y.val) :=
  ⟨exists_ultrafilter_le_largeP, fun F hF =>
    ⟨isField_ultrafilterGerm F,
      bddVolToUltrafilter hc hv ϖ hU S hS hhens F hF,
      bddVolLocToUltrafilter hc hv ϖ hU S hS hhens F hF,
      bddVolDegZeroToUltrafilter hc hv ϖ hU S hS hhens F hF,
      rfl, rfl, rfl,
      bddVolLocToUltrafilter_comp hc hv ϖ hU S hS hhens F hF,
      bddVolDegZeroToUltrafilter_apply hc hv ϖ hU S hS hhens F hF⟩⟩

end PointedBase

/-! ## Corollary 5.4 from the primitive pointed setting (`pointedPaperBase`) -/

section PrimitivePointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
  (hsat : Saturated M κ) (hhom : StronglyHomogeneous M κ)
  (ϖ : Transfer.VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
  (hin : HenselizationInput ϖ)

/-- The specialization ring homomorphism `vol : K^bdd μVF[*] → ℝ^𝔏 / 𝔉` over `𝕊_ϖ = dcl(ϖ)`
(`pointedPaperBase`), constructed from the primitive pointed setting and
`HenselizationInput ϖ` alone. -/
def bddVolPointed :
    BddRing hc hv (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin) →+*
      Filter.Germ largeP ℝ :=
  bddVol hc hv ϖ.val (modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1)
    (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
    (pointedPaperBase_base hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
    (pointedBase_isHenselian hc ϖ h00 hκ hsat hϖ hϖ1 hin)

/-- The unique extension of `bddVolPointed` to the localization at `[(𝔪, 0)]` over
`𝕊_ϖ = dcl(ϖ)` (`pointedPaperBase`). -/
def bddVolLocPointed :
    Localization.Away
        (bddClass hc hv (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
          (bddM hc (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin))) →+*
      Filter.Germ largeP ℝ :=
  bddVolLoc hc hv ϖ.val (modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1)
    (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
    (pointedPaperBase_base hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
    (pointedBase_isHenselian hc ϖ h00 hκ hsat hϖ hϖ1 hin)

/-- The restriction of `bddVolLocPointed` to the degree-zero component
`HomogeneousLocalization.Away` of the localization at `[(𝔪, 0)]` over `𝕊_ϖ = dcl(ϖ)`
(`pointedPaperBase`). -/
def bddVolDegZeroPointed :
    HomogeneousLocalization.Away
        (piece hc hv (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin))
        (bddClass hc hv (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
          (bddM hc (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin))) →+*
      Filter.Germ largeP ℝ :=
  bddVolDegZero hc hv ϖ.val (modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1)
    (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
    (pointedPaperBase_base hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
    (pointedBase_isHenselian hc ϖ h00 hκ hsat hϖ hϖ1 hin)

/-- **Corollary 5.4** (named pointed maps): over `𝕊_ϖ = dcl(ϖ)` (`pointedPaperBase`), the named
maps `bddVolPointed`, `bddVolLocPointed`, and `bddVolDegZeroPointed` satisfy the clauses of
`bdd_ring_hom_pointed` together with the degree-zero restriction and value formula on
`[A] / [(𝔪, 0)]^n`. -/
theorem bdd_ring_hom_pointed_spec :
    let S := pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
    let vol := bddVolPointed hc hv h00 hκ hsat hhom ϖ hϖ hϖ1 hin
    let volLoc := bddVolLocPointed hc hv h00 hκ hsat hhom ϖ hϖ hϖ1 hin
    let vol₀ := bddVolDegZeroPointed hc hv h00 hκ hsat hhom ϖ hϖ hϖ1 hin
    (∀ {k : ℕ} (A : BddObj hc S k) (c : VFCode 0 0 k), c.IsQF →
      c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams A.1 →
      (∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤) ∧
        vol (bddClass hc hv S A) =
          ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
            PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) ∧
    vol (bddClass hc hv S (bddM hc S)) = 1 ∧
    volLoc.comp (algebraMap (BddRing hc hv S) _) = vol ∧
    (∀ g : Localization.Away (bddClass hc hv S (bddM hc S)) →+* Filter.Germ largeP ℝ,
      g.comp (algebraMap (BddRing hc hv S) _) = vol → g = volLoc) ∧
    (∀ y : HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S)),
      vol₀ y = volLoc y.val) ∧
    (∀ {n : ℕ} (A : BddObj hc S n) (c : VFCode 0 0 n), c.IsQF →
      c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams A.1 →
      vol₀
          (HomogeneousLocalization.mk
            ⟨n, ⟨bddClass hc hv S A, bddClass_mem_piece hc hv S A⟩,
              ⟨(bddClass hc hv S (bddM hc S)) ^ n, bddClass_M_pow_mem_piece hc hv S n⟩,
              ⟨n, rfl⟩⟩) =
        ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
          PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) ∧
    Nontrivial (HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S))) ∧
    (∀ {k : ℕ} (A : BddObj hc S k),
      ∃ c : VFCode 0 0 k,
        c.IsQF ∧ c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams A.1) := by
  let S := pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
  have hU : ModelsTheory ϖ.val ACVFpt := modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1
  have hS : S.base = pointedBase hc ϖ.val :=
    pointedPaperBase_base hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
  have hhens : Section3.IsHenselian S.base :=
    pointedBase_isHenselian hc ϖ h00 hκ hsat hϖ hϖ1 hin
  have hnt :
      Nontrivial (HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S))) := by
    have : largeP.NeBot := largeP_neBot
    exact (bddVolDegZero hc hv ϖ.val hU S hS hhens).domain_nontrivial
  exact ⟨fun A c hcq hcA => bddVol_spec hc hv ϖ.val hU S hS hhens A c hcq hcA,
    bddVol_M hc hv ϖ.val hU S hS hhens,
    bddVolLoc_comp hc hv ϖ.val hU S hS hhens,
    bddVolLoc_unique hc hv ϖ.val hU S hS hhens,
    bddVolDegZero_apply hc hv ϖ.val hU S hS hhens,
    fun A c hcq hcA => bddVolDegZero_class hc hv ϖ.val hU S hS hhens A c hcq hcA,
    hnt,
    fun A => exists_vfCode_paramFree hc ϖ.val hU S hS A.1⟩

/-- **Corollary 5.4** from the primitive pointed setting and the Engler–Prestel henselization
input (`HenselizationInput ϖ`) alone: over `𝕊_ϖ = dcl(ϖ)` (`pointedPaperBase`), the maps
`vol_L` induce a ring homomorphism `vol : K^bdd μVF[*] → ℝ^𝔏 / 𝔉` sending `[(𝔪, 0)]` to `1`
(with every bounded object admitting a parameter-free quantifier-free code), extending uniquely
to the localization at `[(𝔪, 0)]`, and witnessing nontriviality of the degree-zero component. -/
theorem bdd_ring_hom_pointed :
    let S := pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
    ∃ vol : BddRing hc hv S →+* Filter.Germ largeP ℝ,
      (∀ {k : ℕ} (A : BddObj hc S k) (c : VFCode 0 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams A.1 →
        (∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤) ∧
          vol (bddClass hc hv S A) =
            ((fun L : PointedLocalField => (c.volL L Fin.elim0 Fin.elim0).toReal :
              PointedLocalField → ℝ) : Filter.Germ largeP ℝ)) ∧
      vol (bddClass hc hv S (bddM hc S)) = 1 ∧
      (∃! vol' : Localization.Away (bddClass hc hv S (bddM hc S)) →+* Filter.Germ largeP ℝ,
        vol'.comp (algebraMap (BddRing hc hv S) _) = vol) ∧
      Nontrivial (HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S))) ∧
      (∀ {k : ℕ} (A : BddObj hc S k),
        ∃ c : VFCode 0 0 k,
          c.IsQF ∧ c.RealizesIn hc S.toGammaGroundContext.base ϖ.val noParams A.1) := by
  let S := pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
  have hU : ModelsTheory ϖ.val ACVFpt := modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1
  have hS : S.base = pointedBase hc ϖ.val :=
    pointedPaperBase_base hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
  have hhens : Section3.IsHenselian S.base :=
    pointedBase_isHenselian hc ϖ h00 hκ hsat hϖ hϖ1 hin
  obtain ⟨vol, hvol, hM, hloc, hnt⟩ := bdd_ring_hom hc hv ϖ.val hU S hS hhens
  exact ⟨vol, hvol, hM, hloc, hnt,
    fun A => exists_vfCode_paramFree hc ϖ.val hU S hS A.1⟩

/-- **After Corollary 5.4** from the primitive pointed setting and the Engler–Prestel
henselization input (`HenselizationInput ϖ`) alone: over `𝕊_ϖ = dcl(ϖ)` (`pointedPaperBase`),
there exists an ultrafilter `𝔉'` on `𝔏` containing `𝔉`, and for every such `𝔉'`, the
ultraproduct `ℝ^𝔏 / 𝔉'` is a field (`Filter.Germ.instField`) into which `K^bdd μVF[*]`, its
localization at `[(𝔪, 0)]`, and the degree-zero component admit compatible ring homomorphisms
factoring through `ℝ^𝔏 / 𝔉`. -/
theorem bdd_ring_hom_to_field_pointed :
    let S := pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
    (∃ F : Ultrafilter PointedLocalField, (F : Filter PointedLocalField) ≤ largeP) ∧
    ∀ (F : Ultrafilter PointedLocalField) (hF : (F : Filter PointedLocalField) ≤ largeP),
      IsField (Filter.Germ (F : Filter PointedLocalField) ℝ) ∧
      ∃ (φ : BddRing hc hv S →+* Filter.Germ (F : Filter PointedLocalField) ℝ)
        (φ' : Localization.Away (bddClass hc hv S (bddM hc S)) →+*
          Filter.Germ (F : Filter PointedLocalField) ℝ)
        (φ₀ : HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S)) →+*
          Filter.Germ (F : Filter PointedLocalField) ℝ),
        φ = (germToUltrafilter F hF).comp
          (bddVolPointed hc hv h00 hκ hsat hhom ϖ hϖ hϖ1 hin) ∧
        φ' = (germToUltrafilter F hF).comp
          (bddVolLocPointed hc hv h00 hκ hsat hhom ϖ hϖ hϖ1 hin) ∧
        φ₀ = (germToUltrafilter F hF).comp
          (bddVolDegZeroPointed hc hv h00 hκ hsat hhom ϖ hϖ hϖ1 hin) ∧
        φ'.comp (algebraMap (BddRing hc hv S) _) = φ ∧
        (∀ y, φ₀ y = φ' y.val) :=
  bdd_ring_hom_to_field hc hv ϖ.val (modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1)
    (pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
    (pointedPaperBase_base hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin)
    (pointedBase_isHenselian hc ϖ h00 hκ hsat hϖ hϖ1 hin)

end PrimitivePointed

end SpecializingHK.PaperI.Section5
