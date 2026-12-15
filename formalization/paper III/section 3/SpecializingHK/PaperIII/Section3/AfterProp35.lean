import SpecializingHK.PaperIII.Section3.Supplements
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Paper III, Proposition 3.5 (5) and the sentence after Proposition 3.5

This file formalizes two results around Proposition 3.5 of paper III:

* `psi_nonempty`: every nonarchimedean local field `K` admits an additive character in `Ψ_K`
  (trivial on `𝔪_K` and nontrivial on `𝒪_K`).
* `spC_unique`: the complex specialization `sp : KCC_{𝕊_ϖ} → ℂ^𝔓/𝔉` of Proposition 3.5 (4) is
  uniquely determined by its values on classes `[Φ] ∈ KCC_{𝕊_ϖ}`.
* `spC_not_injective_odd`, `spC_not_injective_even`: the sentence after Proposition 3.5 for the
  complex specialization `sp : KCC_{𝕊_ϖ} → ℂ^𝔓/𝔉` restricted to the pairs `(L, ψ)` with
  `v_L(ϖ_L)` odd (resp. even).
* `RingExpr`, `RingExpr.evalWith`, `RingExpr.eval` and `proposition_3_5_5_finite`: the last
  sentence of Proposition 3.5 (5), stating that for finitely many functions in `fn(A, KCC)` and
  finitely many identities between them (encoded as integer polynomial expressions without constant
  term in the variables, evaluated for the products of values `mulIFn`), the corresponding
  numerical identities hold for all `L` with `p_L` larger than a single bound `N`, uniformly in
  `a ∈ A(L)` and `ψ ∈ Ψ_L`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF Gamma)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open SpecialTransformations.Section3
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi)

/-! ### Existence of characters in `Ψ_K` -/

section Characters

/-- The canonical additive homomorphism `ℚ ⧸ ℤ → ℝ ⧸ ℤ`. -/
private def ratAddCircleToReal : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ))
    (Rat.castHom ℝ).toAddMonoidHom (by
      intro x hx
      rw [AddSubgroup.mem_comap]
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨n, ?_⟩
      simp)

private theorem ratAddCircleToReal_injective : Function.Injective ratAddCircleToReal := by
  refine (injective_iff_map_eq_zero ratAddCircleToReal).mpr fun x hx => ?_
  induction x using QuotientAddGroup.induction_on with
  | H q =>
    change QuotientAddGroup.mk (q : ℝ) = (0 : AddCircle (1 : ℝ)) at hx
    rw [QuotientAddGroup.eq_zero_iff] at hx ⊢
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨n, ?_⟩
    have hcast : ((n : ℚ) : ℝ) = (q : ℝ) := by simpa using hn
    have hq : (n : ℚ) = q := Rat.cast_injective hcast
    simpa using hq

/-- Every nonarchimedean local field `K` admits an additive character `ψ ∈ Ψ_K`, i.e., a character
`ψ : K → ℂ^×` that is trivial on `𝔪_K` and nontrivial on `𝒪_K`. -/
theorem psi_nonempty (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : (Psi K).Nonempty := by
  let a : K ⧸ mmSub K := QuotientAddGroup.mk (1 : K)
  have ha : a ≠ 0 := by
    intro h0
    have hmem : (1 : K) ∈ maxIdeal K := (QuotientAddGroup.eq_zero_iff (1 : K)).mp h0
    have h1 : vL K 1 < 1 := hmem
    rw [map_one] at h1
    exact lt_irrefl 1 h1
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ha
  let ψ : AddChar K ℂ :=
    { toFun := fun x =>
        (AddCircle.toCircle (ratAddCircleToReal (c (QuotientAddGroup.mk x))) : ℂ)
      map_zero_eq_one' := by
        simp [QuotientAddGroup.mk_zero]
      map_add_eq_mul' := fun x y => by
        simp only [QuotientAddGroup.mk_add, map_add, AddCircle.toCircle_add, Circle.coe_mul] }
  refine ⟨ψ, fun x hx => ?_, 1, ?_, ?_⟩
  · have hx0 : (QuotientAddGroup.mk x : K ⧸ mmSub K) = 0 :=
      (QuotientAddGroup.eq_zero_iff x).mpr hx
    show (AddCircle.toCircle (ratAddCircleToReal (c (QuotientAddGroup.mk x))) : ℂ) = 1
    rw [hx0, map_zero, map_zero, AddCircle.toCircle_zero, Circle.coe_one]
  · change vL K 1 ≤ 1
    rw [map_one]
  · intro h1
    have hcirc : AddCircle.toCircle (ratAddCircleToReal (c a)) = (1 : Circle) :=
      Subtype.ext h1
    rw [← AddCircle.toCircle_zero (T := (1 : ℝ))] at hcirc
    have hreal : ratAddCircleToReal (c a) = 0 := AddCircle.injective_toCircle one_ne_zero hcirc
    exact hc (ratAddCircleToReal_injective (hreal.trans (map_zero ratAddCircleToReal).symm))

end Characters

/-! ### Non-injectivity of complex `sp` on points of a given parity -/

section ParityC

private theorem exists_largePP_order (N : ℕ) (n : ℤ) (hn : 0 < n) :
    ∃ p : CharPair, N < p.1.p ∧ eL p.1 = n := by
  have : largeP.NeBot := largeP_neBot
  have hp : ∀ᶠ L : PointedLocalField in largeP, N < L.p :=
    (eventually_largeP_iff _).mpr ⟨N, fun _ h => h⟩
  obtain ⟨L, hL⟩ := hp.exists
  obtain ⟨a, ha, horder⟩ := ordZ_surjective (L := L.carrier) n
  let L' : PointedLocalField :=
    { L with point := a, isPoint := ⟨ha, (vL_lt_one_iff ha).2 (horder.symm ▸ hn)⟩ }
  obtain ⟨ψ, hψ⟩ := psi_nonempty L'.carrier
  exact ⟨⟨L', ⟨ψ, hψ⟩⟩, hL, horder⟩

private theorem germPP_ne_zero_of_order (f : CharPair → ℂ) (n : ℤ) (hn : 0 < n)
    (hf : ∀ p : CharPair, eL p.1 = n → f p ≠ 0) : (f : Filter.Germ largePP ℂ) ≠ 0 := by
  intro hzero
  change (f : Filter.Germ largePP ℂ) = ↑(0 : CharPair → ℂ) at hzero
  obtain ⟨N, hN⟩ := (eventually_largePP_iff _).mp (Filter.Germ.coe_eq.mp hzero)
  obtain ⟨p, hp, horder⟩ := exists_largePP_order N n hn
  exact hf p horder (hN p hp)

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

/-- **Proposition 3.5 (4), uniqueness**: any two ring homomorphisms
`spC₁, spC₂ : KCC_{𝕊_ϖ} →+* ℂ^𝔓/𝔉` sending `[Φ]` to `(sp_ψ(Φ))_{(L, ψ)}` for every `Φ ∈ fn^b(Ω)`
and every representative `R` of `Φ` are equal. -/
theorem spC_unique
    (spC₁ spC₂ : KCC (fourierSetting hc S) →+* Filter.Germ largePP ℂ)
    (h₁ : ∀ (Φ : FnOmega (fourierSetting hc S)) (R : Bounded.Rep (M := M) (S.base : Set M) 1),
      Quotient.mk _ R = Φ.1 →
        spC₁ (Ideal.Quotient.mk _ Φ) =
          ↑(fun x : CharPair => spPsi (loc1 hc ϖ hU S hS R x.1) (x.2 : AddChar x.1.carrier ℂ)))
    (h₂ : ∀ (Φ : FnOmega (fourierSetting hc S)) (R : Bounded.Rep (M := M) (S.base : Set M) 1),
      Quotient.mk _ R = Φ.1 →
        spC₂ (Ideal.Quotient.mk _ Φ) =
          ↑(fun x : CharPair => spPsi (loc1 hc ϖ hU S hS R x.1) (x.2 : AddChar x.1.carrier ℂ))) :
    spC₁ = spC₂ :=
  RingHom.ext fun y => by
    obtain ⟨Φ, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨R, hR⟩ := Quotient.exists_rep Φ.1
    rw [h₁ Φ R hR, h₂ Φ R hR]

variable (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

private theorem exists_halfDisc_ratio_KRC :
    ∃ y : KRC hc (S.base : Set M), sp hc ϖ hU S hS hhens y =
      ↑(fun L : PointedLocalField => if Even (eL L) then ((L.q : ℕ) : ℝ) else 1) := by
  let ϖv := SchwartzAux.ptVF ϖ hU
  have hϖ0 : ϖv ≠ 0 := SchwartzAux.ptVF_ne_zero ϖ hU
  obtain ⟨δ, hδ⟩ := Values.gamma_pow_surjective (M := M) 2 (by decide) (vϖ ϖv hϖ0 ^ (-1 : ℤ))
  obtain ⟨_, hsp⟩ := proposition_3_2_2_half hc ϖ hU S hS hhens ϖv
    (SchwartzAux.ptVF_val ϖ hU) hϖ0 δ (by exact_mod_cast hδ)
  exact ⟨_, hsp⟩

private theorem spC_toKCC_eq
    (spC : KCC (fourierSetting hc S) →+* Filter.Germ largePP ℂ)
    (hspC : ∀ (Φ : FnOmega (fourierSetting hc S)) (R : Bounded.Rep (M := M) (S.base : Set M) 1),
      Quotient.mk _ R = Φ.1 →
        spC (Ideal.Quotient.mk _ Φ) =
          ↑(fun x : CharPair => spPsi (loc1 hc ϖ hU S hS R x.1) (x.2 : AddChar x.1.carrier ℂ)))
    (x : KRC hc (S.base : Set M)) :
    spC (toKCC (fourierSetting hc S) x) = toPP (sp hc ϖ hU S hS hhens x) := by
  obtain ⟨spC₀, hspC₀, hKRC, _⟩ := proposition_3_5_4 hc ϖ hU S hS hhens
  rw [spC_unique hc ϖ hU S hS spC spC₀ hspC hspC₀]
  exact hKRC x

private theorem toPP_coe (g : PointedLocalField → ℝ) :
    toPP (g : Filter.Germ largeP ℝ) = ↑(fun p : CharPair => (g p.1 : ℂ)) :=
  rfl

include hhens in
/-- **Proposition 3.5, the sentence after it (odd valuations).** The complex specialization
`spC : KCC_{𝕊_ϖ} → ℂ^𝔓/𝔉` of Proposition 3.5 (4), restricted to the pairs `(L, ψ) ∈ 𝔓` with
`v_L(ϖ_L)` odd, is not injective.

Given:
(i) a ring homomorphism `spC : KCC_{𝕊_ϖ} →+* ℂ^𝔓/𝔉` satisfying the defining formula `hspC` of
Proposition 3.5 (4) (which exists by `proposition_3_5_4` and is unique by `spC_unique`),

there exist a nonzero `x ∈ KCC_{𝕊_ϖ}` (the image of `𝐜_δ 𝐨_δ⁻¹ - 1 ∈ KRC_{𝕊_ϖ}` for
`δ = -v(ϖ)/2`) and a function `f : 𝔓 → ℂ` such that
```
  spC x = [f]   and   ∀ (L, ψ) ∈ 𝔓, Odd (v_L(ϖ_L)) → f (L, ψ) = 0.
```
-/
theorem spC_not_injective_odd
    (spC : KCC (fourierSetting hc S) →+* Filter.Germ largePP ℂ)
    (hspC : ∀ (Φ : FnOmega (fourierSetting hc S)) (R : Bounded.Rep (M := M) (S.base : Set M) 1),
      Quotient.mk _ R = Φ.1 →
        spC (Ideal.Quotient.mk _ Φ) =
          ↑(fun x : CharPair => spPsi (loc1 hc ϖ hU S hS R x.1) (x.2 : AddChar x.1.carrier ℂ))) :
    ∃ x : KCC (fourierSetting hc S), x ≠ 0 ∧
      ∃ f : CharPair → ℂ, spC x = ↑f ∧ ∀ p : CharPair, Odd (eL p.1) → f p = 0 := by
  obtain ⟨y, hy⟩ := exists_halfDisc_ratio_KRC hc ϖ hU S hS hhens
  let g (L : PointedLocalField) : ℝ := (if Even (eL L) then (L.q : ℝ) else 1) - 1
  have hg : sp hc ϖ hU S hS hhens (y - 1) = ↑g := by
    rw [map_sub, hy, map_one]
    rfl
  let x₀ : KRC hc (S.base : Set M) := y - 1
  let x : KCC (fourierSetting hc S) := toKCC (fourierSetting hc S) x₀
  let f (p : CharPair) : ℂ := (g p.1 : ℂ)
  have hf : spC x = ↑f := by
    rw [spC_toKCC_eq hc ϖ hU S hS hhens spC hspC x₀, hg, toPP_coe]
  refine ⟨x, ?_, f, hf, ?_⟩
  · have hnonzero := germPP_ne_zero_of_order f 2 (by decide) (by
      intro p hp
      have hEven : Even (eL p.1) := by rw [hp]; decide
      have hq : (1 : ℝ) < (p.1.q : ℕ) := by exact_mod_cast (one_lt_q p.1.carrier)
      have hgne : g p.1 ≠ 0 := by
        simpa only [g, ite_eq_left hEven] using sub_ne_zero.mpr (ne_of_gt hq)
      exact Complex.ofReal_ne_zero.mpr hgne)
    intro hx
    exact hnonzero (by rw [← hf, hx, map_zero])
  · intro p hp
    have h0 : g p.1 = 0 := by
      simp only [g, ite_eq_right (Int.not_even_iff_odd.mpr hp), sub_self]
    simp only [f, h0, Complex.ofReal_zero]

include hhens in
/-- **Proposition 3.5, the sentence after it (even valuations).** The complex specialization
`spC : KCC_{𝕊_ϖ} → ℂ^𝔓/𝔉` of Proposition 3.5 (4), restricted to the pairs `(L, ψ) ∈ 𝔓` with
`v_L(ϖ_L)` even, is not injective.

Given:
(i) a ring homomorphism `spC : KCC_{𝕊_ϖ} →+* ℂ^𝔓/𝔉` satisfying the defining formula `hspC` of
Proposition 3.5 (4) (which exists by `proposition_3_5_4` and is unique by `spC_unique`),

there exist a nonzero `x ∈ KCC_{𝕊_ϖ}` (the image of `𝐜_δ 𝐨_δ⁻¹ - 𝐪² ∈ KRC_{𝕊_ϖ}` for
`δ = -v(ϖ)/2`) and a function `f : 𝔓 → ℂ` such that
```
  spC x = [f]   and   ∀ (L, ψ) ∈ 𝔓, Even (v_L(ϖ_L)) → f (L, ψ) = 0.
```
-/
theorem spC_not_injective_even
    (spC : KCC (fourierSetting hc S) →+* Filter.Germ largePP ℂ)
    (hspC : ∀ (Φ : FnOmega (fourierSetting hc S)) (R : Bounded.Rep (M := M) (S.base : Set M) 1),
      Quotient.mk _ R = Φ.1 →
        spC (Ideal.Quotient.mk _ Φ) =
          ↑(fun x : CharPair => spPsi (loc1 hc ϖ hU S hS R x.1) (x.2 : AddChar x.1.carrier ℂ))) :
    ∃ x : KCC (fourierSetting hc S), x ≠ 0 ∧
      ∃ f : CharPair → ℂ, spC x = ↑f ∧ ∀ p : CharPair, Even (eL p.1) → f p = 0 := by
  obtain ⟨y, hy⟩ := exists_halfDisc_ratio_KRC hc ϖ hU S hS hhens
  let q := Bounded.qD hc (ModelValueGroup M) (S.base : Set M)
  have hq : sp hc ϖ hU S hS hhens (q * q) = ↑(fun L : PointedLocalField => (L.q : ℝ)) := by
    have h := (proposition_3_2_1_q hc ϖ hU S hS hhens).2
    change sp hc ϖ hU S hS hhens (q * q) = qGerm (fun _ => 1) at h
    simpa only [qGerm, Real.rpow_one] using h
  let g (L : PointedLocalField) : ℝ := (if Even (eL L) then (L.q : ℝ) else 1) - (L.q : ℝ)
  have hg : sp hc ϖ hU S hS hhens (y - q * q) = ↑g := by
    rw [map_sub, hy, hq]
    rfl
  let x : KCC (fourierSetting hc S) := toKCC (fourierSetting hc S) (y - q * q)
  let f (p : CharPair) : ℂ := (g p.1 : ℂ)
  have hf : spC x = ↑f := by
    rw [spC_toKCC_eq hc ϖ hU S hS hhens spC hspC (y - q * q), hg, toPP_coe]
  refine ⟨x, ?_, f, hf, ?_⟩
  · have hnonzero := germPP_ne_zero_of_order f 1 (by decide) (by
      intro p hp
      have hOdd : Odd (eL p.1) := by rw [hp]; decide
      have hqL : (1 : ℝ) < (p.1.q : ℕ) := by exact_mod_cast (one_lt_q p.1.carrier)
      have hgne : g p.1 ≠ 0 := by
        simpa only [g, ite_eq_right (Int.not_even_iff_odd.mpr hOdd)] using
          sub_ne_zero.mpr (ne_of_lt hqL)
      exact Complex.ofReal_ne_zero.mpr hgne)
    intro hx
    exact hnonzero (by rw [← hf, hx, map_zero])
  · intro p hp
    have h0 : g p.1 = 0 := by
      simp only [g, ite_eq_left hp, sub_self]
    simp only [f, h0, Complex.ofReal_zero]

end ParityC

/-! ### Proposition 3.5 (5), finitely many functions and identities -/

section FiniteIdentities

/-- An expression built from `k` variables by `0`, `+`, `-` (unary and binary) and `·`.
These represent integer polynomials without constant term in `k` variables, and can be evaluated
in any ring without unit (such as `fn(A, KCC)` with `mulIFn`, or `ℂ`). -/
inductive RingExpr (k : ℕ) : Type
  | zero : RingExpr k
  | var : Fin k → RingExpr k
  | add : RingExpr k → RingExpr k → RingExpr k
  | neg : RingExpr k → RingExpr k
  | sub : RingExpr k → RingExpr k → RingExpr k
  | mul : RingExpr k → RingExpr k → RingExpr k

/-- Evaluate a `RingExpr` in an additive group `R` equipped with a binary multiplication `m`. -/
def RingExpr.evalWith {k : ℕ} {R : Type*} [AddCommGroup R] (m : R → R → R)
    (v : Fin k → R) : RingExpr k → R
  | .zero => 0
  | .var i => v i
  | .add e₁ e₂ => e₁.evalWith m v + e₂.evalWith m v
  | .neg e => -(e.evalWith m v)
  | .sub e₁ e₂ => e₁.evalWith m v - e₂.evalWith m v
  | .mul e₁ e₂ => m (e₁.evalWith m v) (e₂.evalWith m v)

/-- Evaluate a `RingExpr` in any ring without unit (`NonUnitalNonAssocRing`). -/
def RingExpr.eval {k : ℕ} {R : Type*} [NonUnitalNonAssocRing R] (v : Fin k → R) :
    RingExpr k → R :=
  RingExpr.evalWith (· * ·) v

/-- An additive homomorphism respecting the binary multiplications commutes with `RingExpr.evalWith`. -/
theorem RingExpr.map_evalWith {k : ℕ} {R₁ R₂ : Type*} [AddCommGroup R₁] [AddCommGroup R₂]
    {m₁ : R₁ → R₁ → R₁} {m₂ : R₂ → R₂ → R₂}
    (Φ : R₁ →+ R₂) (hmul : ∀ x y, Φ (m₁ x y) = m₂ (Φ x) (Φ y))
    (v : Fin k → R₁) (e : RingExpr k) :
    Φ (e.evalWith m₁ v) = e.evalWith m₂ (fun i => Φ (v i)) := by
  induction e with
  | zero => exact map_zero Φ
  | var i => rfl
  | add e₁ e₂ ih₁ ih₂ => simp only [evalWith, map_add, ih₁, ih₂]
  | neg e ih => simp only [evalWith, map_neg, ih]
  | sub e₁ e₂ ih₁ ih₂ => simp only [evalWith, map_sub, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ => simp only [evalWith, hmul, ih₁, ih₂]

/-- Evaluating a `RingExpr` on germs equals the germ of its pointwise evaluation. -/
theorem RingExpr.eval_germ {k : ℕ} {α : Type*} {l : Filter α} {R : Type*}
    [NonUnitalNonAssocRing R] (g : Fin k → α → R) (e : RingExpr k) :
    e.eval (fun i => (g i : Filter.Germ l R)) =
      ((fun x => e.eval (fun i => g i x) : α → R) : Filter.Germ l R) := by
  induction e with
  | zero => exact Filter.Germ.coe_zero.symm
  | var i => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    change e₁.eval _ + e₂.eval _ = _
    rw [ih₁, ih₂, ← Filter.Germ.coe_add]
    rfl
  | neg e ih =>
    change -(e.eval _) = _
    rw [ih, ← Filter.Germ.coe_neg]
    rfl
  | sub e₁ e₂ ih₁ ih₂ =>
    change e₁.eval _ - e₂.eval _ = _
    rw [ih₁, ih₂, ← Filter.Germ.coe_sub]
    rfl
  | mul e₁ e₂ ih₁ ih₂ =>
    change e₁.eval _ * e₂.eval _ = _
    rw [ih₁, ih₂, ← Filter.Germ.coe_mul]
    rfl

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

include hhens in
/-- **Proposition 3.5 (5), last sentence.** For finitely many given functions in `fn(A, KCC)` and
finitely many identities between them, the corresponding numerical identities hold for all `L` with
`p_L` larger than a single bound depending on them, uniformly in `a ∈ A(L)` and `ψ ∈ Ψ_L`.

Encoding: `fn(A, KCC)` is a ring without unit for the products of values `mulIFn`; identities
between `f₁, …, f_k` are encoded as `RingExpr` expressions `P₁, …, P_m` (integer polynomials
without constant term in `k` variables). Given:
(i) a definable set `A ⊆ VFⁿ` over `𝕊_ϖ` with quantifier-free code `α`;
(ii) functions `f : Fin k → fn(A, KCC)` with representatives `F i ∈ IRep` and `R i ∈ Rep`;
(iii) finitely many expressions `P : Fin m → RingExpr k` satisfying
```
  (P j).evalWith (mulIFn (fourierSetting hc S) n) (fun i => (f i : IFn _ n)) = 0
```
for every `j : Fin m`,

there exists `N : ℕ` such that for every `L` with `N < p_L`, every `ψ ∈ Ψ_L`, every `a ∈ A(L)`
and every `j : Fin m`,
```
  (P j).eval (fun i => f_{i, L, ψ}(a)) = 0.
```
-/
theorem proposition_3_5_5_finite {n k m : ℕ}
    (α : LRVpt.Formula (Fin n ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin n → VF M)) (hA : A = {a | Holds ϖ α (vfAssign a)})
    (f : Fin k → ifnAKCC (fourierSetting hc S) n A)
    (F : Fin k → IRep (fourierSetting hc S) n)
    (R : Fin k → Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hR : ∀ i, Quotient.mk _ (R i) = (F i).1)
    (hF : ∀ i, (Submodule.Quotient.mk (F i) : IFn (fourierSetting hc S) n) = f i)
    (P : Fin m → RingExpr k)
    (hP : ∀ j, (P j).evalWith (FourierSection4.Bdd.mulIFn (fourierSetting hc S) n)
      (fun i => (f i : IFn (fourierSetting hc S) n)) = 0) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
      ∀ a : Fin n → L.carrier, L.HoldsAt α a Fin.elim0 →
        ∀ j : Fin m, (P j).eval (fun i => locC hc ϖ hU S hS (R i) L ψ a) = 0 := by
  let Sf := fourierSetting hc S
  let H := ifnAKCC Sf n A
  let mulA : H → H → H := fun g h =>
    ⟨FourierSection4.Bdd.mulIFn Sf n g h, mulIFn_mem_ifnAKCC hc S A g h g.2⟩
  obtain ⟨Φ, hΦ_rep, hΦ_mul⟩ := proposition_3_5_5_hom hc ϖ hU S hS hhens α hα A hA
  have hval_eval (e : RingExpr k) :
      ((e.evalWith mulA f : H) : IFn Sf n) =
        e.evalWith (FourierSection4.Bdd.mulIFn Sf n) (fun i => (f i : IFn Sf n)) :=
    RingExpr.map_evalWith H.subtype.toAddMonoidHom (fun _ _ => rfl) f e
  have hΦ_f (i : Fin k) :
      Φ (f i) = ↑(fun x : TriplesA α =>
        locC hc ϖ hU S hS (R i) x.1.1.1 (x.1.1.2 : AddChar x.1.1.1.carrier ℂ) x.1.2) :=
    hΦ_rep (f i) (F i) (R i) (hR i) (hF i)
  have hev_each (j : Fin m) :
      ∀ᶠ x : TriplesA α in largeTA α,
        (P j).eval (fun i =>
          locC hc ϖ hU S hS (R i) x.1.1.1 (x.1.1.2 : AddChar x.1.1.1.carrier ℂ) x.1.2) = 0 := by
    have hzeroA : (P j).evalWith mulA f = 0 := Subtype.ext ((hval_eval (P j)).trans (hP j))
    have hzeroG :
        (P j).eval (fun i => Φ (f i)) = (0 : Filter.Germ (largeTA α) ℂ) := by
      have hmap : Φ ((P j).evalWith mulA f) = (P j).eval (fun i => Φ (f i)) :=
        RingExpr.map_evalWith Φ hΦ_mul f (P j)
      rw [← hmap, hzeroA, map_zero]
    have hgerm :
        ((fun x : TriplesA α => (P j).eval (fun i =>
          locC hc ϖ hU S hS (R i) x.1.1.1 (x.1.1.2 : AddChar x.1.1.1.carrier ℂ) x.1.2)) :
            Filter.Germ (largeTA α) ℂ) = 0 := by
      rw [← RingExpr.eval_germ]
      simpa only [hΦ_f] using hzeroG
    exact Filter.Germ.coe_eq.mp hgerm
  have hev_all :
      ∀ᶠ x : TriplesA α in largeTA α, ∀ j : Fin m,
        (P j).eval (fun i =>
          locC hc ϖ hU S hS (R i) x.1.1.1 (x.1.1.2 : AddChar x.1.1.1.carrier ℂ) x.1.2) = 0 :=
    Filter.eventually_all.mpr hev_each
  obtain ⟨N, hN⟩ := (eventually_largeP_iff _).mp (Filter.eventually_comap.mp hev_all)
  refine ⟨N, fun L hL ψ hψ a ha => ?_⟩
  exact hN L hL ⟨⟨⟨L, ⟨ψ, hψ⟩⟩, a⟩, ha⟩ rfl

end FiniteIdentities

end SpecializingHK.PaperIII.Section3
