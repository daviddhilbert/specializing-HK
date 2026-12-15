import SpecializingHK.PaperIII.Section4.ValuesAux1

/-!
# Auxiliary lemmas for `Section4.Values`: Proposition 4.6 (3) (non-integral rational radii)

For `δ ∈ ℚ ∖ ℤ`, let `m = ⌊δ⌋` so `m < δ < m + 1 = ⌈δ⌉`. We construct:
* The proper-invariant open valuation band `bandObj a b = {x | a < v(x) < b}` with form `0`,
  together with the scissor identity `𝐨_a = 𝐜_b + [bandObj a b]` for `a < b`.
* The bounded RV charts `chartBand a b` (`{r ∈ RV | a < vrv(r) < b}`, `id`, `0`) and
  `chartSphere q` (`q^♯`, `id`, `0`), and isomorphisms `bandObj a b ≅ 𝕃(chartBand a b)`,
  `sphereObject q ≅ 𝕃(chartSphere q)`.
* From `𝐨_m = 𝐜_{m+1} + [bandObj m (m+1)]` and Proposition 4.6 (2), we deduce
  `ev^ℤ(chartBand m (m+1)) = 0`. Since every rational `w ∈ (m, m+1)` has a distinct fractional
  part for `(m + 1) - w ∈ (0, 1)`, the uniqueness of the decomposition in `𝐊_k`
  (`KRm.sum_eq_zero_iff`) forces every `w`-component to vanish individually. Hence
  `ev^ℤ(chartBand δ (m+1)) = 0` and `ev^ℤ(chartSphere δ) = 0`.
* This yields `μ_K(𝐨_δ) = μ_K(𝐜_δ) = 𝕃^{1/2 - ⌈δ⌉}`, and `𝐨_δ` is a unit of `KRC_K` by
  Fourier-ACVF's Corollary 6.8 (1) (`FourierSection3.Bdd.oD_mul_cD_named`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open DiamondIntegral.Section4 DiamondIntegral.Section4.RVMeasuredCharts
open DiamondIntegral.Section4.RVBoundedCharts
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperIII.Section3
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

/-! ### `KRm.of` and `Kι * KL` identities -/

section KROf

variable {k : Type} [Field k]

/-- `Kι a * KL q = KRm.of q a` in `𝐊_k`. -/
theorem Kι_mul_KL_eq_of (a : K0Var (ConsSet.pt k)) (q : ℚ) :
    Kι (ConsSet.pt k) false a * KL (ConsSet.pt k) false q = KRm.of q a := by
  change (1 ⊗ₜ[Polynomial ℤ] a) * (Lam.L q ⊗ₜ[Polynomial ℤ] (1 : K0Var (ConsSet.pt k))) =
    Lam.L q ⊗ₜ[Polynomial ℤ] a
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- `KL r * KRm.of q a = KRm.of (r + q) a` in `𝐊_k`. -/
theorem KL_mul_KRm_of (r q : ℚ) (a : K0Var (ConsSet.pt k)) :
    KL (ConsSet.pt k) false r * KRm.of q a = KRm.of (r + q) a := by
  change (Lam.L r ⊗ₜ[Polynomial ℤ] (1 : K0Var (ConsSet.pt k))) * (Lam.L q ⊗ₜ[Polynomial ℤ] a) =
    Lam.L (r + q) ⊗ₜ[Polynomial ℤ] a
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← Lam.L_add, one_mul]

end KROf

namespace LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-! ### The valuation band `{x | a < v(x) < b}` -/

/-- The open valuation band `{x ∈ VF^1 | a < v(x) < b}`. -/
def bandSet (a b : ℚ) : Set (Fin 1 → VF M) :=
  {x | (L.ratValue a).val < vfValue (x 0) ∧ vfValue (x 0) < (L.ratValue b).val}

/-- The open valuation band is the difference of the open disc of radius `a` and the closed disc
of radius `b`. -/
theorem bandSet_eq (a b : ℚ) :
    L.bandSet a b = Bounded.openDiscSet (L.ratValue a) \ Bounded.closedDiscSet (L.ratValue b) := by
  ext x
  simp only [bandSet, Bounded.openDiscSet, Bounded.closedDiscSet, Set.mem_sdiff,
    Set.mem_ofPred_eq, not_le]

/-- The open valuation band `{x | a < v(x) < b}` is definable over `K`. -/
theorem bandSet_definable (a b : ℚ) :
    (L.S.base : Set M).Definable LRV (vfValues '' L.bandSet a b) := by
  rw [L.bandSet_eq a b, Set.image_sdiff vfValues_injective]
  exact (Bounded.openDiscSet_definable (L.gammaNamed_ratValue_aux a)).sdiff
    (Bounded.closedDiscSet_definable (L.gammaNamed_ratValue_aux b))

/-- The open valuation band as a definable set of `rawMixedSpace 1 0`. -/
def bandDefSet (a b : ℚ) : DefSet (rawMixedSpace (M := M) 1 0) (L.S.base : Set M) :=
  ⟨{p | p.1 ∈ L.bandSet a b}, Bounded.mixed_vf_definable (L.bandSet_definable a b)⟩

/-- The open valuation band `{x | a < v(x) < b}` is invariant under congruence at radius `b`. -/
theorem band_invariant (a b : ℚ) :
    AlphaInvariant (fun _ : Fin 1 => L.ratValue b) (L.bandSet a b) := by
  have key : ∀ x y : Fin 1 → VF M, Congruent (fun _ : Fin 1 => L.ratValue b) x y →
      x ∈ L.bandSet a b → y ∈ L.bandSet a b := by
    intro x y hxy ⟨hxa, hxb⟩
    have hdiff : (L.ratValue b).val < vfValue (x 0 - y 0) := hxy 0
    have hlow : (L.ratValue a).val < vfValue (y 0) := by
      have hmin : (L.ratValue a).val < min (vfValue (x 0)) (vfValue (x 0 - y 0)) :=
        lt_min hxa (hxb.trans hdiff |> fun h => hxa.trans h)
      exact hmin.trans_le (Bounded.min_le_value_of_sub (x 0) (y 0))
    have hhigh : vfValue (y 0) < (L.ratValue b).val := by
      by_contra hge
      push Not at hge
      have hdiff' : (L.ratValue b).val < vfValue (y 0 - x 0) := by
        have hneg : vfValue (y 0 - x 0) = vfValue (x 0 - y 0) := by
          rw [show y 0 - x 0 = -(x 0 - y 0) by ring]
          exact SpecialTransformations.Section9.vfValue_neg (x 0 - y 0)
        rw [hneg]
        exact hdiff
      have hle : (L.ratValue b).val ≤ vfValue (x 0) :=
        (le_min hge hdiff'.le).trans (Bounded.min_le_value_of_sub (y 0) (x 0))
      exact not_le_of_gt hxb hle
    exact ⟨hlow, hhigh⟩
  exact fun x y hxy => ⟨key x y hxy, key y x hxy.symm⟩

/-- The open valuation band `bandDefSet a b` is proper invariant over `K`. -/
theorem band_proper (a b : ℚ) :
    ProperInvariant (L.S.base : Set M) (L.bandDefSet a b).carrier :=
  ⟨Bounded.mixed_vf_definable (L.bandSet_definable a b),
    ⟨L.ratValue a, fun p hp i => by rw [Subsingleton.elim i 0]; exact hp.1.le⟩,
    ⟨1, fun _ _ i => i.elim0⟩,
    fun _ => ⟨fun _ => L.ratValue b,
      fun _ => (L.gammaNamed_ratValue_aux b).mono Set.subset_union_left,
      fun x y hxy => L.band_invariant a b x y hxy⟩⟩

/-- **`({x | a < v(x) < b}, 0)`** as an object of `μVF^⋄[1]` over `K`. -/
def bandObj (a b : ℚ) : VFObject (M := M) (L.S.base : Set M) 1 :=
  Bounded.formZeroObject L.hc (L.bandDefSet a b) (L.band_proper a b)

/-- Scissor decomposition `𝐨_a = 𝐜_b + [bandObj a b]` for `a < b`. -/
theorem oD_eq_cD_add_band {a b : ℚ} (hab : a < b) :
    Bounded.oD L.hc (ModelValueGroup M) (L.gammaNamed_ratValue_aux a) =
      Bounded.cD L.hc (ModelValueGroup M) (L.gammaNamed_ratValue_aux b) +
        Bounded.cls L.hc (L.bandObj a b) := by
  have hsub : (Bounded.closedDiscDefSet (L.gammaNamed_ratValue_aux b)).carrier ⊆
      (Bounded.openDiscObject L.hc (L.gammaNamed_ratValue_aux a)).carrier.carrier := by
    intro p hp
    have hlt : (L.ratValue a).val < (L.ratValue b).val := L.ratValue_strictMono hab
    exact lt_of_lt_of_le hlt hp
  have hsc := DiamondRing.ringClass_scissor (ModelValueGroup M) L.hc
    (Bounded.pointObject L.hc (L.S.base : Set M))
    (Bounded.openDiscObject L.hc (L.gammaNamed_ratValue_aux a))
    (Bounded.closedDiscDefSet (L.gammaNamed_ratValue_aux b))
    hsub (Bounded.closedDisc_proper (L.gammaNamed_ratValue_aux b))
  have hres : DiamondGrothendieck.restrictObject (Bounded.openDiscObject L.hc (L.gammaNamed_ratValue_aux a))
      (Bounded.closedDiscDefSet (L.gammaNamed_ratValue_aux b)) hsub
      (Bounded.closedDisc_proper (L.gammaNamed_ratValue_aux b)) =
      Bounded.closedDiscObject L.hc (L.gammaNamed_ratValue_aux b) :=
    Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)
  have hcomp : DiamondGrothendieck.complObject (Bounded.openDiscObject L.hc (L.gammaNamed_ratValue_aux a))
      (Bounded.closedDiscDefSet (L.gammaNamed_ratValue_aux b))
      (Bounded.closedDisc_proper (L.gammaNamed_ratValue_aux b)) = L.bandObj a b := by
    refine Bounded.obj_ext rfl (fun p => ?_) (fun _ _ _ => rfl)
    show p.1 ∈ Bounded.openDiscSet (L.ratValue a) ∧ ¬ p.1 ∈ Bounded.closedDiscSet (L.ratValue b) ↔
      p.1 ∈ L.bandSet a b
    rw [L.bandSet_eq a b]
    rfl
  rw [hres, hcomp] at hsc
  exact hsc.symm

/-! ### Bounded charts for bands and spheres -/

/-- The `Γ`-interval `{z : Fin 1 → Γ | a < z 0 < b}`. -/
def gammaBandSupport (a b : ℚ) : Set (Fin 1 → Gamma M) :=
  {z | L.ratValue a < z 0 ∧ z 0 < L.ratValue b}

/-- The `Γ`-interval `{z | a < z 0 < b}` is `Γ`-definable over `K`. -/
theorem gammaBandSupport_definable (a b : ℚ) :
    GammaOrderLogic.GammaDefinable L.baseRV (L.gammaBandSupport a b) := by
  let A : Bool → Set (Gamma M) := fun c => if c then {L.ratValue b} else {L.ratValue a}
  have hA : ∀ c : Bool, GammaDefinableOverBase L.baseRV (A c) := by
    intro c
    cases c
    · exact L.gammaDefAtBase_ratValue a
    · exact L.gammaDefAtBase_ratValue b
  let φ : GammaOrderLogic.Formula Bool 1 :=
    .and (.ex (.and (.unary false 0) (.lt 0 1))) (.ex (.and (.unary true 0) (.lt 1 0)))
  have hφ := GammaOrderLogic.formula_definable_base L.baseRV A hA φ
  convert hφ using 1
  ext z
  simp only [gammaBandSupport, Set.mem_ofPred_eq, φ, GammaOrderLogic.Formula.Realize, A,
    Bool.false_eq_true, ↓reduceIte, Fin.cons_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨L.ratValue a, rfl, h1⟩, ⟨L.ratValue b, rfl, h2⟩⟩
  · rintro ⟨⟨x, rfl, h1⟩, ⟨y, rfl, h2⟩⟩
    exact ⟨h1, h2⟩

/-- The weighted `Γ`-chart on `{a < z 0 < b}` with trivial weight `1`. -/
def gammaBandChart (a b : ℚ) : GammaWeightedCharts.Chart L.baseRV 1 :=
  GammaChartOperations.ofTotal L.baseRV 1 (L.gammaBandSupport a b)
    (L.gammaBandSupport_definable a b) (fun _ => 1)
    (GammaDefinableMaps.constant_definable L.baseRV 1 (GammaGroupNames.one_definable_base L.baseRV))

/-- The bounded `RV`-chart `(W_{a, b}, id, 0)` where `W_{a, b} = {r ∈ RV | a < vrv(r) < b}`. -/
abbrev chartBand (a b : ℚ) : BoundedChart L.baseRV 1 :=
  ⟨RVSharpCharts.sharpChart (L.gammaBandChart a b),
    RVMeasuredBounds.sharp_domain_bounded (L.gammaBandChart a b) (by
      refine ⟨max (L.ratValue b) (L.ratValue a)⁻¹, fun z hz i => ?_⟩
      rw [Subsingleton.elim i 0]
      have hlow : (max (L.ratValue b) (L.ratValue a)⁻¹)⁻¹ ≤ L.ratValue a := by
        simpa only [inv_inv] using inv_le_inv_iff.mpr (le_max_right (L.ratValue b) (L.ratValue a)⁻¹)
      exact ⟨hlow.trans hz.1.le, hz.2.le.trans (le_max_left _ _)⟩)⟩

/-- The bounded `RV`-chart `(q^♯, id, 0)`. -/
abbrev chartSphere (q : ℚ) : BoundedChart L.baseRV 1 :=
  RVBoundedCharts.ofRES (RESFibreObjects.fibre L.baseRV (L.ratValue q) 1
    (L.gammaDefAtBase_ratValue q) (GammaGroupNames.one_definable_base L.baseRV))

/-- `bandObj a b` is isomorphic in `μVF^⋄[1]` to the lift of `chartBand a b`. -/
theorem bandObj_iso_chartBand (a b : ℚ) :
    Isomorphic (ModelValueGroup M) (L.bandObj a b)
      (Theorem726.liftOf (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
        modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma (L.chartBand a b)) := by
  have hE := DiamondGroupoid.isomorphic_equivalence (G := ModelValueGroup M) (S := (L.S.base : Set M))
    (n := 1) L.S.model00 L.hc L.S.uncountable.le L.S.saturated L.S.small modelValued_compatible
  have hmemLift (x : Fin 1 → VF M) (t : Fin (1 + 1) → DiamondIntegral.Section2.RVInfinity M) :
      (x, t) ∈ (Theorem726.liftOf (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
          modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma
          (L.chartBand a b)).carrier.carrier ↔
        rvValues t = StrictCharts.encode (rvValues (tupleRV x)) ∧ x ∈ L.bandSet a b := by
    refine (Bounded.mem_liftOf (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
      modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma (L.chartBand a b) x t).trans ?_
    constructor
    · rintro ⟨u, hu, he, hcoord⟩
      have hcoord' : u = rvValues (tupleRV x) := hcoord
      subst hcoord'
      refine ⟨he, ?_⟩
      have hnz : NonzeroRV (DiamondIntegral.Section2.rv M (x 0)).val := hu.1 0
      have hcv : (codeValue (DiamondIntegral.Section2.rv M (x 0)).val).val = vfValue (x 0) := by
        simp only [codeValue, hnz, ↓reduceDIte]
        rfl
      have h1 : (L.ratValue a).val < (codeValue (DiamondIntegral.Section2.rv M (x 0)).val).val := hu.2.1
      have h2 : (codeValue (DiamondIntegral.Section2.rv M (x 0)).val).val < (L.ratValue b).val := hu.2.2
      rw [hcv] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨he, hxa, hxb⟩
      have hx0 : x 0 ≠ 0 := by
        intro h0
        have hv0 : vfValue (x 0) = Values.infinity := by
          rw [h0]
          exact Values.vf_value_zero.trans Values.infinity_eq_zero.symm
        rw [hv0] at hxb
        exact not_lt_of_ge (Values.le_infinity (L.ratValue b).val) hxb
      have hnz : NonzeroRV (DiamondIntegral.Section2.rv M (x 0)).val :=
        ⟨(DiamondIntegral.Section2.rv M (x 0)).property,
          fun h0 => hx0 ((CanonicalRV.encodedRv_zero_iff _).mp h0)⟩
      have hcv : (codeValue (DiamondIntegral.Section2.rv M (x 0)).val).val = vfValue (x 0) := by
        simp only [codeValue, hnz, ↓reduceDIte]
        rfl
      refine ⟨rvValues (tupleRV x), ⟨fun i => by rw [Subsingleton.elim i 0]; exact hnz, ?_, ?_⟩, he, rfl⟩
      · change (L.ratValue a).val < (codeValue (DiamondIntegral.Section2.rv M (x 0)).val).val
        rw [hcv]; exact hxa
      · change (codeValue (DiamondIntegral.Section2.rv M (x 0)).val).val < (L.ratValue b).val
        rw [hcv]; exact hxb
  refine hE.symm ?_
  refine Bounded.labelDrop_iso (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
    modelValued_compatible L.S.small L.S.nontrivialDefinableGamma _ (L.bandDefSet a b)
    (L.band_proper a b) ?_ ?_ ?_ ?_
  · intro p hp
    exact ((hmemLift p.1 p.2).mp hp).2
  · intro p hp q hq hpq
    have h1 := ((hmemLift p.1 p.2).mp hp).1
    have h2 := ((hmemLift q.1 q.2).mp hq).1
    rw [hpq] at h1
    exact Prod.ext hpq (rvValues_injective (h1.trans h2.symm))
  · intro x hx
    have hu0 : rvValues (tupleRV x) ∈ sortedUniverse (fun _ : Fin 1 => SortTag.rv) :=
      fun i => (tupleRV x i).property
    obtain ⟨t, ht⟩ := Bounded.exists_labels _ (StrictCharts.encode_nonzero hu0)
    exact ⟨t, (hmemLift x t).mpr ⟨ht, hx⟩⟩
  · intro p
    rfl

/-- The sphere `{x | v(x) = q}` with form `0` is isomorphic in `μVF^⋄[1]` to the lift of
`chartSphere q`. -/
theorem sphereObj_iso_chartSphere (q : ℚ) :
    Isomorphic (ModelValueGroup M)
      (Bounded.sphereObject L.hc (L.gammaNamed_ratValue_aux q))
      (Theorem726.liftOf (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
        modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma (L.chartSphere q)) := by
  have hE := DiamondGroupoid.isomorphic_equivalence (G := ModelValueGroup M) (S := (L.S.base : Set M))
    (n := 1) L.S.model00 L.hc L.S.uncountable.le L.S.saturated L.S.small modelValued_compatible
  have hmemLift (x : Fin 1 → VF M) (t : Fin (1 + 1) → DiamondIntegral.Section2.RVInfinity M) :
      (x, t) ∈ (Theorem726.liftOf (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
          modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma
          (L.chartSphere q)).carrier.carrier ↔
        rvValues t = StrictCharts.encode (rvValues (tupleRV x)) ∧
          vfValue (x 0) = (L.ratValue q).val := by
    refine (Bounded.mem_liftOf (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
      modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma (L.chartSphere q) x t).trans ?_
    constructor
    · rintro ⟨u, hu, he, hcoord⟩
      have hcoord' : u = rvValues (tupleRV x) := hcoord
      subst hcoord'
      refine ⟨he, ?_⟩
      have hnz : NonzeroRV (DiamondIntegral.Section2.rv M (x 0)).val := hu.1 0
      have h := hu.2
      change codeValue (DiamondIntegral.Section2.rv M (x 0)).val = L.ratValue q at h
      simp only [codeValue, hnz, ↓reduceDIte] at h
      exact congrArg Subtype.val h
    · rintro ⟨he, hxv⟩
      have hx0 : x 0 ≠ 0 := by
        intro h0
        have hv0 : vfValue (x 0) = Values.infinity := by
          rw [h0]
          exact Values.vf_value_zero.trans Values.infinity_eq_zero.symm
        rw [hv0] at hxv
        exact (L.ratValue q).property hxv.symm
      have hnz : NonzeroRV (DiamondIntegral.Section2.rv M (x 0)).val :=
        ⟨(DiamondIntegral.Section2.rv M (x 0)).property,
          fun h0 => hx0 ((CanonicalRV.encodedRv_zero_iff _).mp h0)⟩
      refine ⟨rvValues (tupleRV x), ⟨fun i => by rw [Subsingleton.elim i 0]; exact hnz, ?_⟩, he, rfl⟩
      change codeValue (DiamondIntegral.Section2.rv M (x 0)).val = L.ratValue q
      simp only [codeValue, hnz, ↓reduceDIte]
      exact Subtype.ext hxv
  refine hE.symm ?_
  refine Bounded.labelDrop_iso (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
    modelValued_compatible L.S.small L.S.nontrivialDefinableGamma _
    (Bounded.sphereDefSet (L.gammaNamed_ratValue_aux q))
    (Bounded.sphere_proper (L.gammaNamed_ratValue_aux q)) ?_ ?_ ?_ ?_
  · intro p hp
    exact ((hmemLift p.1 p.2).mp hp).2
  · intro p hp q' hq hpq
    have h1 := ((hmemLift p.1 p.2).mp hp).1
    have h2 := ((hmemLift q'.1 q'.2).mp hq).1
    rw [hpq] at h1
    exact Prod.ext hpq (rvValues_injective (h1.trans h2.symm))
  · intro x hx
    have hu0 : rvValues (tupleRV x) ∈ sortedUniverse (fun _ : Fin 1 => SortTag.rv) :=
      fun i => (tupleRV x i).property
    obtain ⟨t, ht⟩ := Bounded.exists_labels _ (StrictCharts.encode_nonzero hu0)
    exact ⟨t, (hmemLift x t).mpr ⟨ht, hx⟩⟩
  · intro p
    rfl

/-! ### Vanishing of `ev^ℤ` on sub-bands and spheres in `(m, m + 1)` -/

section WithCharZero

variable [CharZero (VF M)]

/-- `ev^ℤ(W_{m, m+1}) = 0` for every integer `m : ℤ`. -/
theorem evZ_chartBand_int_zero (m : ℤ) :
    L.evZ (L.chartBand m (m + 1)) = 0 := by
  have hlt : (m : ℚ) < ((m + 1 : ℤ) : ℚ) := by push_cast; linarith
  have hsc := L.oD_eq_cD_add_band hlt
  have hmu := congrArg L.muK hsc
  rw [map_add] at hmu
  have hm := L.proposition_4_6_2_aux m (L.gammaNamed_ratValue_aux m)
  have hm1 := L.proposition_4_6_2_aux (m + 1) (L.gammaNamed_ratValue_aux ((m + 1 : ℤ) : ℚ))
  have hcast : ((m + 1 : ℤ) : ℚ) = (m : ℚ) + 1 := by push_cast; rfl
  have hband : L.muK (Bounded.cls L.hc (L.bandObj m ((m + 1 : ℤ) : ℚ))) =
      KL (ConsSet.pt k) false (-1 / 2) * L.evZ (L.chartBand m ((m + 1 : ℤ) : ℚ)) := by
    have h := L.muK_cls_of_iso_liftOf (L.chartBand m ((m + 1 : ℤ) : ℚ))
      (L.bandObj_iso_chartBand m ((m + 1 : ℤ) : ℚ))
    rwa [Nat.cast_one] at h
  rw [hm.2.1, hm1.2.2, hband] at hmu
  have hexp : (1 / 2 : ℚ) - ((m + 1 : ℤ) : ℚ) = -1 / 2 - m := by push_cast; ring
  rw [hexp] at hmu
  have hprod0 : KL (ConsSet.pt k) false (-1 / 2) * L.evZ (L.chartBand m ((m + 1 : ℤ) : ℚ)) = 0 := by
    have h := congrArg (fun x => x - KL (ConsSet.pt k) false (-1 / 2 - m)) hmu
    rw [sub_self, add_sub_cancel_left] at h
    exact h.symm
  have hcancel : KL (ConsSet.pt k) false (1 / 2) * KL (ConsSet.pt k) false (-1 / 2) = 1 := by
    rw [← KR.L_add]
    norm_num [KL_zero_v]
  have hzero : L.evZ (L.chartBand m ((m + 1 : ℤ) : ℚ)) = 0 := by
    calc L.evZ (L.chartBand m ((m + 1 : ℤ) : ℚ))
        = (KL (ConsSet.pt k) false (1 / 2) * KL (ConsSet.pt k) false (-1 / 2)) *
            L.evZ (L.chartBand m ((m + 1 : ℤ) : ℚ)) := by rw [hcancel, one_mul]
      _ = KL (ConsSet.pt k) false (1 / 2) *
            (KL (ConsSet.pt k) false (-1 / 2) * L.evZ (L.chartBand m ((m + 1 : ℤ) : ℚ))) := by
            rw [mul_assoc]
      _ = 0 := by rw [hprod0, mul_zero]
  exact (congrArg (fun b : ℚ => L.evZ (L.chartBand (m : ℚ) b)) hcast.symm).trans hzero

/-- For any `m : ℤ` and `δ ∈ (m, m + 1)`, both `ev^ℤ(W_{δ, m+1}) = 0` and `ev^ℤ(δ^♯) = 0`. -/
theorem evZ_band_and_sphere_zero {m : ℤ} {δ : ℚ} (h1 : (m : ℚ) < δ) (h2 : δ < (m : ℚ) + 1) :
    L.evZ (L.chartBand δ ((m : ℚ) + 1)) = 0 ∧ L.evZ (L.chartSphere δ) = 0 := by
  have hB0_zero : L.evZ (L.chartBand (m : ℚ) ((m : ℚ) + 1)) = 0 := L.evZ_chartBand_int_zero m
  let F : Finset ((Fin 1 → WithTop ℤ) × ℚ) := (L.evZ_finite (L.chartBand (m : ℚ) ((m : ℚ) + 1))).toFinset
  have hF_mem (p : (Fin 1 → WithTop ℤ) × ℚ) :
      p ∈ F ↔ (L.evSet (L.chartBand (m : ℚ) ((m : ℚ) + 1)) p.1 p.2).Nonempty := Set.Finite.mem_toFinset _
  have hF_bounds (p : (Fin 1 → WithTop ℤ) × ℚ) (hp : p ∈ F) :
      (m : ℚ) < p.2 ∧ p.2 < (m : ℚ) + 1 := by
    obtain ⟨x, _, _, hdom, hwt⟩ := (hF_mem p).mp hp
    have hcw : (L.chartBand (m : ℚ) ((m : ℚ) + 1)).correctedWeight
        (fun i => (L.rvtPow (p.1 i) * residueRV (x i)).val) =
        codeValue (L.rvtPow (p.1 (0 : Fin 1)) * residueRV (x (0 : Fin 1))).val := by
      change (1 : Gamma M) * (∏ i : Fin 1, codeValue (L.rvtPow (p.1 i) * residueRV (x i)).val) = _
      rw [Fin.prod_univ_one, one_mul]
    rw [hcw] at hwt
    have hlt1 : L.ratValue (m : ℚ) < L.ratValue p.2 := hwt ▸ hdom.2.1
    have hlt2 : L.ratValue p.2 < L.ratValue ((m : ℚ) + 1) := hwt ▸ hdom.2.2
    exact ⟨L.ratValue_strictMono.lt_iff_lt.mp hlt1, L.ratValue_strictMono.lt_iff_lt.mp hlt2⟩
  let W : Finset ℚ := F.image Prod.snd
  let G (w : ℚ) : Finset (Fin 1 → WithTop ℤ) := (F.filter (fun p => p.2 = w)).image Prod.fst
  let A (w : ℚ) : K0Var (ConsSet.pt k) :=
    ∑ γ ∈ G w, L.evClass (L.chartBand (m : ℚ) ((m : ℚ) + 1)) γ w
  have hsumB0 : L.evZ (L.chartBand (m : ℚ) ((m : ℚ) + 1)) = ∑ w ∈ W, KRm.of (-w) (A w) := by
    change ∑ᶠ p : (Fin 1 → WithTop ℤ) × ℚ,
        Kι (ConsSet.pt k) false (L.evClass (L.chartBand (m : ℚ) ((m : ℚ) + 1)) p.1 p.2) *
          KL (ConsSet.pt k) false (-p.2) = _
    rw [finsum_eq_sum_of_support_subset _ (s := F) (fun p hp => by
      rw [Finset.mem_coe, hF_mem]
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      exact hp (by
        dsimp only
        rw [L.evClass_eq_zero_of_empty (L.chartBand (m : ℚ) ((m : ℚ) + 1)) p.1 p.2 hne,
          map_zero, zero_mul]))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := W)
      (fun p hp => Finset.mem_image_of_mem Prod.snd hp)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hbij : ∑ p ∈ F.filter (fun p => p.2 = w),
        Kι (ConsSet.pt k) false (L.evClass (L.chartBand (m : ℚ) ((m : ℚ) + 1)) p.1 p.2) *
          KL (ConsSet.pt k) false (-p.2) =
        ∑ γ ∈ G w,
          Kι (ConsSet.pt k) false (L.evClass (L.chartBand (m : ℚ) ((m : ℚ) + 1)) γ w) *
            KL (ConsSet.pt k) false (-w) := by
      refine Finset.sum_bij (fun p _ => p.1) (fun p hp => Finset.mem_image_of_mem Prod.fst hp)
        (fun p₁ hp₁ p₂ hp₂ h12 => Prod.ext h12 ((Finset.mem_filter.mp hp₁).2.trans
          (Finset.mem_filter.mp hp₂).2.symm))
        (fun γ hγ => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hγ
          exact ⟨p, hp, rfl⟩)
        (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
    rw [hbij, ← Finset.sum_mul, ← map_sum, Kι_mul_KL_eq_of]
  -- Shift by `𝕃^{m + 1}` so all exponents lie in `[0, 1)`, then apply `KRm.sum_eq_zero_iff`.
  let s : Finset ℚ := W.image (fun w => (m : ℚ) + 1 - w)
  have hs_range : ∀ ρ ∈ s, 0 ≤ ρ ∧ ρ < 1 := by
    intro ρ hρ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hρ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    have hb := hF_bounds p hp
    constructor <;> linarith
  have hshift_zero : ∑ ρ ∈ s, KRm.of ρ (A ((m : ℚ) + 1 - ρ)) = 0 := by
    have h0 : KL (ConsSet.pt k) false ((m : ℚ) + 1) * ∑ w ∈ W, KRm.of (-w) (A w) = 0 := by
      rw [← hsumB0, hB0_zero, mul_zero]
    rw [Finset.mul_sum] at h0
    simp_rw [KL_mul_KRm_of, ← sub_eq_add_neg] at h0
    rw [← h0]
    refine Finset.sum_bij (fun ρ _ => (m : ℚ) + 1 - ρ)
      (fun ρ hρ => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hρ
        simpa [sub_sub_cancel] using hw)
      (fun ρ₁ _ ρ₂ _ heq => by linarith)
      (fun w hw => ⟨(m : ℚ) + 1 - w, Finset.mem_image_of_mem _ hw, by ring⟩)
      (fun ρ _ => by congr 1; ring)
  have hcomp_zero : ∀ w ∈ W, KRm.of (-w) (A w) = 0 := by
    intro w hw
    have hρ : (m : ℚ) + 1 - w ∈ s := Finset.mem_image_of_mem _ hw
    have hkill := (KRm.sum_eq_zero_iff s hs_range (fun ρ => A ((m : ℚ) + 1 - ρ))).mp hshift_zero
      ((m : ℚ) + 1 - w) hρ
    rw [sub_sub_cancel] at hkill
    exact (KRm.of_eq_zero_iff (-w) (A w)).mpr hkill
  -- Helper: any arity-1 chart whose `evSet` agrees with `chartBand m (m+1)` for `w ∈ P` and is
  -- empty outside `P` has `evZ = 0`.
  have hsub_zero : ∀ (C : BoundedChart L.baseRV 1) (har : C.arity = 1) (P : ℚ → Prop),
      (∀ γ w, P w → L.evSet C (γ ∘ Fin.cast har) w =
        (fun x : Fin 1 → Res M => x ∘ Fin.cast har) '' L.evSet (L.chartBand (m : ℚ) ((m : ℚ) + 1)) γ w) →
      (∀ γ w, ¬ P w → L.evSet C (γ ∘ Fin.cast har) w = ∅) →
      L.evZ C = 0 := by
    rintro ⟨⟨ar, dom, domDef, coord, coordDef, coordProp, finFib, vol, volDef⟩, hbd⟩ har P hP hnotP
    dsimp only at har
    subst har
    let C : BoundedChart L.baseRV 1 :=
      ⟨⟨1, dom, domDef, coord, coordDef, coordProp, finFib, vol, volDef⟩, hbd⟩
    have hP' : ∀ (γ : Fin 1 → WithTop ℤ) (w : ℚ), P w →
        L.evSet C γ w = L.evSet (L.chartBand (m : ℚ) ((m : ℚ) + 1)) γ w := by
      intro γ w hPw
      simpa using hP γ w hPw
    have hnotP' : ∀ (γ : Fin 1 → WithTop ℤ) (w : ℚ), ¬ P w → L.evSet C γ w = ∅ := hnotP
    change ∑ᶠ p : (Fin 1 → WithTop ℤ) × ℚ,
        Kι (ConsSet.pt k) false (L.evClass C p.1 p.2) * KL (ConsSet.pt k) false (-p.2) = 0
    rw [finsum_eq_sum_of_support_subset _ (s := F) (fun p hp => by
      rw [Finset.mem_coe, hF_mem]
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hC0 : L.evSet C p.1 p.2 = ∅ := by
        by_cases hPw : P p.2
        · exact (hP' p.1 p.2 hPw).trans hne
        · exact hnotP' p.1 p.2 hPw
      exact hp (by dsimp only; rw [L.evClass_eq_zero_of_empty C p.1 p.2 hC0, map_zero, zero_mul]))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := W)
      (fun p hp => Finset.mem_image_of_mem Prod.snd hp)]
    refine Finset.sum_eq_zero fun w hw => ?_
    by_cases hPw : P w
    · have hbij : ∑ p ∈ F.filter (fun p => p.2 = w),
          Kι (ConsSet.pt k) false (L.evClass C p.1 p.2) * KL (ConsSet.pt k) false (-p.2) =
          ∑ γ ∈ G w,
            Kι (ConsSet.pt k) false (L.evClass (L.chartBand (m : ℚ) ((m : ℚ) + 1)) γ w) *
              KL (ConsSet.pt k) false (-w) := by
        refine Finset.sum_bij (fun p _ => p.1) (fun p hp => Finset.mem_image_of_mem Prod.fst hp)
          (fun p₁ hp₁ p₂ hp₂ h12 => Prod.ext h12 ((Finset.mem_filter.mp hp₁).2.trans
            (Finset.mem_filter.mp hp₂).2.symm))
          (fun γ hγ => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hγ
            exact ⟨p, hp, rfl⟩)
          (fun p hp => by
            have hpw : p.2 = w := (Finset.mem_filter.mp hp).2
            rw [hpw]
            congr 2
            let _ := L.residueAlgebra
            unfold evClass
            exact resClass_congr_v L.hc L.S.model00 L.S.base L.setup_residueField
              (hP' p.1 w hPw) (L.evSet_resDef C p.1 w)
              (L.evSet_resDef (L.chartBand (m : ℚ) ((m : ℚ) + 1)) p.1 w))
      rw [hbij, ← Finset.sum_mul, ← map_sum, Kι_mul_KL_eq_of]
      exact hcomp_zero w hw
    · refine Finset.sum_eq_zero fun p hp => ?_
      have hpw : p.2 = w := (Finset.mem_filter.mp hp).2
      rw [hpw, L.evClass_eq_zero_of_empty C p.1 w (hnotP' p.1 w hPw), map_zero, zero_mul]
  constructor
  · -- `chartBand δ (m + 1)`
    refine hsub_zero (L.chartBand δ ((m : ℚ) + 1)) rfl (fun w => δ < w ∧ w < (m : ℚ) + 1) ?_ ?_
    · intro γ w ⟨hw1, hw2⟩
      simp only [Fin.cast_refl, Function.comp_id, Set.image_id']
      apply Set.ext
      intro (x : Fin 1 → Res M)
      simp only [evSet, Set.mem_ofPred_eq]
      refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      have hcw1 : (L.chartBand δ ((m : ℚ) + 1)).correctedWeight
          (fun i => (L.rvtPow (γ i) * residueRV (x i)).val) =
          codeValue (L.rvtPow (γ 0) * residueRV (x 0)).val := by
        change (1 : Gamma M) * (∏ i : Fin 1, codeValue (L.rvtPow (γ i) * residueRV (x i)).val) = _
        rw [Fin.prod_univ_one, one_mul]
      have hcw2 : (L.chartBand (m : ℚ) ((m : ℚ) + 1)).correctedWeight
          (fun i => (L.rvtPow (γ i) * residueRV (x i)).val) =
          codeValue (L.rvtPow (γ 0) * residueRV (x 0)).val := by
        change (1 : Gamma M) * (∏ i : Fin 1, codeValue (L.rvtPow (γ i) * residueRV (x i)).val) = _
        rw [Fin.prod_univ_one, one_mul]
      constructor
      · rintro ⟨⟨hprop, _, _⟩, hwt⟩
        rw [hcw1] at hwt
        refine ⟨⟨hprop, ?_, ?_⟩, hcw2.trans hwt⟩
        · change L.ratValue (m : ℚ) < codeValue (L.rvtPow (γ 0) * residueRV (x 0)).val
          rw [hwt]; exact L.ratValue_strictMono (h1.trans hw1)
        · change codeValue (L.rvtPow (γ 0) * residueRV (x 0)).val < L.ratValue ((m : ℚ) + 1)
          rw [hwt]; exact L.ratValue_strictMono hw2
      · rintro ⟨⟨hprop, _, _⟩, hwt⟩
        rw [hcw2] at hwt
        refine ⟨⟨hprop, ?_, ?_⟩, hcw1.trans hwt⟩
        · change L.ratValue δ < codeValue (L.rvtPow (γ 0) * residueRV (x 0)).val
          rw [hwt]; exact L.ratValue_strictMono hw1
        · change codeValue (L.rvtPow (γ 0) * residueRV (x 0)).val < L.ratValue ((m : ℚ) + 1)
          rw [hwt]; exact L.ratValue_strictMono hw2
    · intro γ w hnot
      simp only [Fin.cast_refl, Function.comp_id]
      apply Set.ext
      intro (x : Fin 1 → Res M)
      simp only [evSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, hdom, hwt⟩
      have hcw : (L.chartBand δ ((m : ℚ) + 1)).correctedWeight
          (fun i => (L.rvtPow (γ i) * residueRV (x i)).val) =
          codeValue (L.rvtPow (γ 0) * residueRV (x 0)).val := by
        change (1 : Gamma M) * (∏ i : Fin 1, codeValue (L.rvtPow (γ i) * residueRV (x i)).val) = _
        rw [Fin.prod_univ_one, one_mul]
      rw [hcw] at hwt
      exact hnot ⟨L.ratValue_strictMono.lt_iff_lt.mp (hwt ▸ hdom.2.1),
        L.ratValue_strictMono.lt_iff_lt.mp (hwt ▸ hdom.2.2)⟩
  · -- `chartSphere δ`
    refine hsub_zero (L.chartSphere δ) rfl (fun w => w = δ) ?_ ?_
    · intro γ w rfl
      simp only [Fin.cast_refl, Function.comp_id, Set.image_id']
      apply Set.ext
      intro (x : Fin 1 → Res M)
      simp only [evSet, Set.mem_ofPred_eq]
      refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      have hcw1 : (L.chartSphere w).correctedWeight
          (fun i => (L.rvtPow (γ i) * residueRV (x i)).val) =
          codeValue (L.rvtPow (γ 0) * residueRV (x 0)).val := by
        change (1 : Gamma M) * (∏ i : Fin 1, codeValue (L.rvtPow (γ i) * residueRV (x i)).val) = _
        rw [Fin.prod_univ_one, one_mul]
      have hcw2 : (L.chartBand (m : ℚ) ((m : ℚ) + 1)).correctedWeight
          (fun i => (L.rvtPow (γ i) * residueRV (x i)).val) =
          codeValue (L.rvtPow (γ 0) * residueRV (x 0)).val := by
        change (1 : Gamma M) * (∏ i : Fin 1, codeValue (L.rvtPow (γ i) * residueRV (x i)).val) = _
        rw [Fin.prod_univ_one, one_mul]
      constructor
      · rintro ⟨⟨hprop, _⟩, hwt⟩
        rw [hcw1] at hwt
        refine ⟨⟨hprop, ?_, ?_⟩, hcw2.trans hwt⟩
        · change L.ratValue (m : ℚ) < codeValue (L.rvtPow (γ 0) * residueRV (x 0)).val
          rw [hwt]; exact L.ratValue_strictMono h1
        · change codeValue (L.rvtPow (γ 0) * residueRV (x 0)).val < L.ratValue ((m : ℚ) + 1)
          rw [hwt]; exact L.ratValue_strictMono h2
      · rintro ⟨⟨hprop, _, _⟩, hwt⟩
        rw [hcw2] at hwt
        exact ⟨⟨hprop, hwt⟩, hcw1.trans hwt⟩
    · intro γ w hne
      simp only [Fin.cast_refl, Function.comp_id]
      apply Set.ext
      intro (x : Fin 1 → Res M)
      simp only [evSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, hdom, hwt⟩
      have hcw : (L.chartSphere δ).correctedWeight
          (fun i => (L.rvtPow (γ i) * residueRV (x i)).val) =
          codeValue (L.rvtPow (γ 0) * residueRV (x 0)).val := by
        change (1 : Gamma M) * (∏ i : Fin 1, codeValue (L.rvtPow (γ i) * residueRV (x i)).val) = _
        rw [Fin.prod_univ_one, one_mul]
      rw [hcw] at hwt
      have heq : codeValue (L.rvtPow (γ 0) * residueRV (x 0)).val = L.ratValue δ := hdom.2
      rw [heq] at hwt
      exact hne (L.ratValue_injective hwt.symm)

/-! ### Proposition 4.6 (3) -/

/-- **Proposition 4.6 (3).** For `δ ∈ ℚ ∖ ℤ`. -/
theorem proposition_4_6_3_aux (δ : ℚ) (hδ : δ.den ≠ 1)
    (hδN : Bounded.GammaNamed (L.S.base : Set M) (L.ratValue δ)) :
    L.muK (Bounded.oD L.hc (ModelValueGroup M) hδN) = KL (ConsSet.pt k) false (1 / 2 - ⌈δ⌉) ∧
    L.muK (Bounded.cD L.hc (ModelValueGroup M) hδN) = KL (ConsSet.pt k) false (1 / 2 - ⌈δ⌉) ∧
    ∃ h : IsUnit (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)
        (Bounded.oD L.hc (ModelValueGroup M) hδN)),
      L.muKRC (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)
        (Bounded.cD L.hc (ModelValueGroup M) hδN) * ↑h.unit⁻¹) = 1 := by
  let m : ℤ := ⌊δ⌋
  have hne_int : (m : ℚ) ≠ δ := by
    intro heq
    have hd : (m : ℚ).den = 1 := Rat.den_intCast m
    rw [heq] at hd
    exact hδ hd
  have hm_lt : (m : ℚ) < δ := lt_of_le_of_ne (Int.floor_le δ) hne_int
  have hδ_lt : δ < (m : ℚ) + 1 := Int.lt_floor_add_one δ
  have hceil : ⌈δ⌉ = m + 1 := by
    apply le_antisymm
    · exact Int.ceil_le.mpr (by push_cast; exact hδ_lt.le)
    · have hgt : m < ⌈δ⌉ := Int.cast_lt.mp (lt_of_lt_of_le hm_lt (Int.le_ceil δ))
      omega
  have hzero := L.evZ_band_and_sphere_zero hm_lt hδ_lt
  have hceilQ : (⌈δ⌉ : ℚ) = (m : ℚ) + 1 := by rw [hceil]; push_cast; rfl
  have ho : L.muK (Bounded.oD L.hc (ModelValueGroup M) hδN) =
      KL (ConsSet.pt k) false (1 / 2 - ⌈δ⌉) := by
    have hsc := L.oD_eq_cD_add_band (show δ < (⌈δ⌉ : ℚ) by rw [hceilQ]; exact hδ_lt)
    have hmu := congrArg L.muK hsc
    rw [map_add] at hmu
    have hc_ceil := (L.proposition_4_6_2_aux ⌈δ⌉ (L.gammaNamed_ratValue_aux ⌈δ⌉)).2.2
    have hband : L.muK (Bounded.cls L.hc (L.bandObj δ ⌈δ⌉)) = 0 := by
      have h := L.muK_cls_of_iso_liftOf (L.chartBand δ ⌈δ⌉) (L.bandObj_iso_chartBand δ ⌈δ⌉)
      rw [h, hceilQ, hzero.1, mul_zero]
    rw [hc_ceil, hband, add_zero] at hmu
    exact hmu
  have hc : L.muK (Bounded.cD L.hc (ModelValueGroup M) hδN) =
      KL (ConsSet.pt k) false (1 / 2 - ⌈δ⌉) := by
    rw [Bounded.cD_eq L.hc (ModelValueGroup M) hδN, map_add, ho]
    have ha : L.muK (Bounded.aD L.hc (ModelValueGroup M) hδN) = 0 := by
      have h := L.muK_cls_of_iso_liftOf (L.chartSphere δ) (L.sphereObj_iso_chartSphere δ)
      rw [hzero.2, mul_zero] at h
      exact h
    rw [ha, add_zero]
  -- Unit in `KRC_K` via Fourier-ACVF's Corollary 6.8 (1) (`oD_mul_cD_named`).
  let S := fourierSetting L.hc L.S
  have hδInvN : Bounded.GammaNamed (S.C.base : Set M) (L.ratValue δ)⁻¹ := by
    rw [← L.ratValue_neg δ]
    exact L.gammaNamed_ratValue_aux (-δ)
  have h1 : Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)
        (Bounded.oD L.hc (ModelValueGroup M) hδN) *
      Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)
        (Bounded.cD L.hc (ModelValueGroup M) hδInvN) = 1 :=
    FourierSection3.Bdd.oD_mul_cD_named S hδN hδInvN
  have hu : IsUnit (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)
      (Bounded.oD L.hc (ModelValueGroup M) hδN)) :=
    ⟨⟨Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)
        (Bounded.oD L.hc (ModelValueGroup M) hδN),
      Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)
        (Bounded.cD L.hc (ModelValueGroup M) hδInvN),
      h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  refine ⟨ho, hc, hu, ?_⟩
  rw [map_mul, L.muKRC_toKRC_v, hc, ← ho, ← L.muKRC_toKRC_v, ← map_mul]
  have hmul : Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)
      (Bounded.oD L.hc (ModelValueGroup M) hδN) * ↑hu.unit⁻¹ = 1 :=
    (congrArg (· * (↑hu.unit⁻¹ : L.KRCK)) hu.unit_spec.symm).trans hu.unit.val_inv
  rw [hmul, map_one]

/-- **Proposition 4.6 (3), `δ = -1/2`.** -/
theorem proposition_4_6_3_half_aux
    (hN : Bounded.GammaNamed (L.S.base : Set M) (L.ratValue (-1 / 2))) :
    L.muK (Bounded.oD L.hc (ModelValueGroup M) hN) = KL (ConsSet.pt k) false (1 / 2) ∧
    L.muK (Bounded.cD L.hc (ModelValueGroup M) hN) = KL (ConsSet.pt k) false (1 / 2) := by
  have hden : (-1 / 2 : ℚ).den ≠ 1 := by norm_num
  have h3 := L.proposition_4_6_3_aux (-1 / 2) hden hN
  have hceil : ⌈(-1 / 2 : ℚ)⌉ = 0 := by norm_num
  have hexp : (1 / 2 : ℚ) - (⌈(-1 / 2 : ℚ)⌉ : ℚ) = 1 / 2 := by rw [hceil]; norm_num
  rw [hexp] at h3
  exact ⟨h3.1, h3.2.1⟩

end WithCharZero

end LaurentSetting

end SpecializingHK.PaperIII.Section4
