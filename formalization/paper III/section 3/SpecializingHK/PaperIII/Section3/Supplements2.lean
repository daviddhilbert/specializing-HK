import SpecializingHK.PaperIII.Section3.Supplements

/-!
# Paper III, Section 3: further results of the running text (2)

* `base_change_morphisms`: base change of a morphism of `μVF^⋄[k]` (the same map) and of restrictions and
  complements (disjoint unions);
* `krcSign_cls`, `krcSign_involutive`: the involution `ι` of `KRC` multiplies `[𝐗] √u⁻ᵏ` by `(-1)^k`, and `ι ∘ ι = id`;
* `sp_not_injective_odd`, `sp_not_injective_even`: the sentence after Proposition 3.5, for the points with
  `v_L(ϖ_L)` of a given parity: there is a nonzero `x ∈ KRC_{𝕊_ϖ}` whose specialization vanishes at all points with
  `e = v_L(ϖ_L)` odd (resp. even).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF Gamma)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open FourierSection2

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

section Morphisms

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **Base change of morphisms and of disjoint unions**: a morphism `F : A → B` of `μVF^⋄[k]` over `T` gives the
morphism of the base-changed objects over `T'` with the same map; restrictions and complements (the pieces of a
disjoint union) are base-changed piece by piece. -/
theorem base_change_morphisms (hc : CanonicalStructure.IsCanonical (M := M)) {T T' : Set M} (h : T ⊆ T') :
    (∀ {k : ℕ} {A B : DiamondCategory.VFObject (M := M) T k}
      (F : DiamondCategory.Morphism (ModelValueGroup M) A B),
      (Bounded.extMorphism h (ModelValueGroup M) F).map =
        extendMapBase h F.map) ∧
    (∀ {k : ℕ} (U : DiamondCategory.VFObject (M := M) T k)
      (X : DefSet
        (rawMixedSpace (M := M) k U.labels) T)
      (hX : X.carrier ⊆ U.carrier.carrier) (hP : ProperInvariant T X.carrier),
      Bounded.extObj h (DiamondGrothendieck.restrictObject U X hX hP) =
          DiamondGrothendieck.restrictObject (Bounded.extObj h U)
            (extendDefSetBase h X) hX (hP.base_mono h) ∧
        Bounded.extObj h (DiamondGrothendieck.complObject U X hP) =
          DiamondGrothendieck.complObject (Bounded.extObj h U)
            (extendDefSetBase h X) (hP.base_mono h)) := by
  constructor
  · intro k A B F
    rfl
  · intro k U X hX hP
    exact ⟨Bounded.extend_restrict h U X hX hP, Bounded.extend_compl h U X hP⟩

end Morphisms

section Sign

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) (T : Set M)

/-- `ι([𝐗] √u⁻ᵏ) = (-1)^k [𝐗] √u⁻ᵏ`. -/
theorem krcSign_cls {k : ℕ} (X : DiamondCategory.VFObject (M := M) T k) :
    krcSign hc T (Bounded.toKRC hc (ModelValueGroup M) T (Bounded.cls hc X)) =
      (-1) ^ k * Bounded.toKRC hc (ModelValueGroup M) T (Bounded.cls hc X) := by
  change Bounded.toKRC hc (ModelValueGroup M) T
    (DiamondRing.lift (signInvariant hc T) (Bounded.cls hc X)) = _
  have h : DiamondRing.lift (signInvariant hc T) (Bounded.cls hc X) =
      (-1 : KD hc T) ^ k * Bounded.cls hc X :=
    DiamondRing.lift_ringClass _ X
  rw [h, map_mul, map_pow, map_neg, map_one]

/-- `ι` is an involution. -/
theorem krcSign_involutive : Function.Involutive (krcSign hc T) := by
  let toK := Bounded.toKRC hc (ModelValueGroup M) T
  have hcomp : ((krcSign hc T).comp (krcSign hc T)).comp toK = toK := by
    apply DiamondRing.hom_ext
    intro k X
    change krcSign hc T (krcSign hc T (Bounded.toKRC hc (ModelValueGroup M) T
      (Bounded.cls hc X))) = Bounded.toKRC hc (ModelValueGroup M) T (Bounded.cls hc X)
    rw [krcSign_cls, map_mul, map_pow, map_neg, map_one, krcSign_cls]
    simp only [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hsurj : Function.Surjective toK := Bounded.dehom_surjective _
  intro x
  obtain ⟨y, rfl⟩ := hsurj x
  exact DFunLike.congr_fun hcomp y

end Sign

section Parity

private theorem exists_largeP_order (N : ℕ) (n : ℤ) (hn : 0 < n) :
    ∃ L : PointedLocalField, N < L.p ∧ eL L = n := by
  have : largeP.NeBot := largeP_neBot
  have hp : ∀ᶠ L : PointedLocalField in largeP, N < L.p :=
    (eventually_largeP_iff _).mpr ⟨N, fun _ h => h⟩
  obtain ⟨L, hL⟩ := hp.exists
  obtain ⟨a, ha, horder⟩ := ordZ_surjective (L := L.carrier) n
  let L' : PointedLocalField :=
    { L with point := a, isPoint := ⟨ha, (vL_lt_one_iff ha).2 (horder.symm ▸ hn)⟩ }
  exact ⟨L', hL, horder⟩

private theorem germ_ne_zero_of_order (f : PointedLocalField → ℝ) (n : ℤ) (hn : 0 < n)
    (hf : ∀ L, eL L = n → f L ≠ 0) : (f : Filter.Germ largeP ℝ) ≠ 0 := by
  intro hzero
  change (f : Filter.Germ largeP ℝ) = ↑(0 : PointedLocalField → ℝ) at hzero
  obtain ⟨N, hN⟩ := (eventually_largeP_iff _).mp (Filter.Germ.coe_eq.mp hzero)
  obtain ⟨L, hL, horder⟩ := exists_largeP_order N n hn
  exact hf L horder (hN L hL)

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

private theorem exists_halfDisc_ratio :
    ∃ y : KRC hc (S.base : Set M), sp hc ϖ hU S hS hhens y =
      ↑(fun L : PointedLocalField => if Even (eL L) then ((L.q : ℕ) : ℝ) else 1) := by
  let ϖv := SchwartzAux.ptVF ϖ hU
  have hϖ0 : ϖv ≠ 0 := SchwartzAux.ptVF_ne_zero ϖ hU
  obtain ⟨δ, hδ⟩ := Values.gamma_pow_surjective (M := M) 2 (by decide) (vϖ ϖv hϖ0 ^ (-1 : ℤ))
  obtain ⟨_, hsp⟩ := proposition_3_2_2_half hc ϖ hU S hS hhens ϖv
    (SchwartzAux.ptVF_val ϖ hU) hϖ0 δ (by exact_mod_cast hδ)
  exact ⟨_, hsp⟩

/-- **After Proposition 3.5, odd valuations**: `sp` restricted to the points with `v_L(ϖ_L)` odd is not injective:
some nonzero `x ∈ KRC_{𝕊_ϖ}` (for instance `𝐜_δ 𝐨_δ⁻¹ - 1` with `δ = -v(ϖ)/2`, by Proposition 3.2 (2)) has a
specialization that vanishes at every `L` with `v_L(ϖ_L)` odd. -/
theorem sp_not_injective_odd :
    ∃ x : KRC hc (S.base : Set M), x ≠ 0 ∧
      ∃ f : PointedLocalField → ℝ, sp hc ϖ hU S hS hhens x = ↑f ∧ ∀ L, Odd (eL L) → f L = 0 := by
  obtain ⟨y, hy⟩ := exists_halfDisc_ratio hc ϖ hU S hS hhens
  let f (L : PointedLocalField) : ℝ := (if Even (eL L) then (L.q : ℝ) else 1) - 1
  have hf : sp hc ϖ hU S hS hhens (y - 1) = ↑f := by
    rw [map_sub, hy, map_one]
    rfl
  refine ⟨y - 1, ?_, f, hf, ?_⟩
  · have hnonzero := germ_ne_zero_of_order f 2 (by decide) (by
      intro L hL
      have hEven : Even (eL L) := by rw [hL]; decide
      have hq : (1 : ℝ) < (L.q : ℕ) := by exact_mod_cast (one_lt_q L.carrier)
      simpa only [f, ite_eq_left hEven] using sub_ne_zero.mpr (ne_of_gt hq))
    intro hx
    exact hnonzero (by rw [← hf, hx, map_zero])
  · intro L hL
    simp only [f, ite_eq_right (Int.not_even_iff_odd.mpr hL), sub_self]

/-- **After Proposition 3.5, even valuations**: the same for the points with `v_L(ϖ_L)` even. -/
theorem sp_not_injective_even :
    ∃ x : KRC hc (S.base : Set M), x ≠ 0 ∧
      ∃ f : PointedLocalField → ℝ, sp hc ϖ hU S hS hhens x = ↑f ∧ ∀ L, Even (eL L) → f L = 0 := by
  obtain ⟨y, hy⟩ := exists_halfDisc_ratio hc ϖ hU S hS hhens
  let q := Bounded.qD hc (ModelValueGroup M) (S.base : Set M)
  have hq : sp hc ϖ hU S hS hhens (q * q) = ↑(fun L : PointedLocalField => (L.q : ℝ)) := by
    have h := (proposition_3_2_1_q hc ϖ hU S hS hhens).2
    change sp hc ϖ hU S hS hhens (q * q) = qGerm (fun _ => 1) at h
    simpa only [qGerm, Real.rpow_one] using h
  let f (L : PointedLocalField) : ℝ := (if Even (eL L) then (L.q : ℝ) else 1) - (L.q : ℝ)
  have hf : sp hc ϖ hU S hS hhens (y - q * q) = ↑f := by
    rw [map_sub, hy, hq]
    rfl
  refine ⟨y - q * q, ?_, f, hf, ?_⟩
  · have hnonzero := germ_ne_zero_of_order f 1 (by decide) (by
      intro L hL
      have hOdd : Odd (eL L) := by rw [hL]; decide
      have hqL : (1 : ℝ) < (L.q : ℕ) := by exact_mod_cast (one_lt_q L.carrier)
      simpa only [f, ite_eq_right (Int.not_even_iff_odd.mpr hOdd)] using sub_ne_zero.mpr (ne_of_lt hqL))
    intro hx
    exact hnonzero (by rw [← hf, hx, map_zero])
  · intro L hL
    simp only [f, ite_eq_left hL, sub_self]

end Parity

end SpecializingHK.PaperIII.Section3
