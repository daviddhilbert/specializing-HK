import SpecializingHK.PaperIII.Section4.TransportsAux1
import SpecializingHK.PaperIII.Section4.Exp
import SpecializingHK.PaperI.Section6.Base
import SpecializingHK.PaperI.Section6.Models
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Auxiliary definitions and lemmas for §4.5 (Part 3): Corollary 4.16 (1) and (3)

This file provides:
* `laurentVal`, `henselianLocalRing_laurentVal`: the `T`-adic valuation on `LaurentSeries K`
  and the proof that its valuation ring (isomorphic to `PowerSeries K`) is a
  `HenselianLocalRing` via `IsAdicComplete.henselianRing`;
* `laurentSubst`: the continuous substitution `LaurentSeries E →+* LaurentSeries k`,
  `∑ a_j T^j ↦ ∑ φ(a_j) α^j t^{mj}`, built from coefficient mapping, scaling by `α^j`, and
  `HahnSeries.embDomainRingHom`;
* `embedRootRatField`: the valued-field embedding `E(ϖ) →+* E((T))` sending `E` identically and
  `ϖ ↦ T`;
* helper lemmas for `corollary_4_16_1` and `corollary_4_16_3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language Polynomial
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3 SpecializingHK.PaperI.Section4
open SpecializingHK.PaperI.Section6

namespace SpecializingHK.PaperIII.Section4.TransportsAux

/-! ### The `T`-adic valuation on `LaurentSeries K` and its Henselian valuation ring -/

section LaurentHenselian

/-- The `T`-adic valuation on `LaurentSeries K` with values in `WithZero (Multiplicative ℤ)`. -/
abbrev laurentVal (K : Type) [Field K] : Valuation (LaurentSeries K) (WithZero (Multiplicative ℤ)) :=
  (PowerSeries.idealX K).valuation (LaurentSeries K)

/-- The `T`-adic valuation of a nonzero Laurent series `f` is `exp (-f.order)`. -/
theorem laurentVal_eq_exp_neg_order {K : Type} [Field K] {f : LaurentSeries K} (hf : f ≠ 0) :
    laurentVal K f = WithZero.exp (-f.order) := by
  have hle : laurentVal K f ≤ WithZero.exp (-f.order) := by
    change Valued.v f ≤ WithZero.exp (-f.order)
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K]
    intro n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order hn
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hv0 : laurentVal K f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
  obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp hv0
  have hr_eq : laurentVal K f = WithZero.exp (Multiplicative.toAdd r) := by
    rw [← hr]; rfl
  rw [hr_eq] at hlt
  have hrl : Multiplicative.toAdd r < -f.order := by
    exact WithZero.exp_lt_exp.mp hlt
  have hle1 : laurentVal K f ≤ WithZero.exp (-(f.order + 1)) := by
    rw [hr_eq]
    exact WithZero.exp_le_exp.mpr (by omega)
  have hzero : f.coeff f.order = 0 :=
    LaurentSeries.coeff_zero_of_lt_valuation K hle1 (by omega)
  exact (HahnSeries.coeff_order_eq_zero.not.mpr hf) hzero

/-- For nonzero Laurent series, comparing `T`-adic valuations reverses the order comparison. -/
theorem laurentVal_le_iff_order {K : Type} [Field K] {f g : LaurentSeries K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    laurentVal K f ≤ laurentVal K g ↔ g.order ≤ f.order := by
  rw [laurentVal_eq_exp_neg_order hf, laurentVal_eq_exp_neg_order hg,
    WithZero.exp_le_exp, neg_le_neg_iff]

/-- The valuation subring of `LaurentSeries K` is isomorphic to `PowerSeries K`. -/
def powerSeriesEquivValuationSubring (K : Type) [Field K] :
    PowerSeries K ≃+* (laurentVal K).valuationSubring := by
  let f : PowerSeries K →+* (laurentVal K).valuationSubring :=
    (HahnSeries.ofPowerSeries ℤ K).codRestrict (laurentVal K).valuationSubring (fun p => by
      change Valued.v (HahnSeries.ofPowerSeries ℤ K p) ≤ 1
      exact (LaurentSeries.val_le_one_iff_eq_coe K _).mpr ⟨p, rfl⟩)
  refine RingEquiv.ofBijective f ⟨?_, ?_⟩
  · intro p q hpq
    exact HahnSeries.ofPowerSeries_injective (congrArg Subtype.val hpq)
  · intro x
    have hx : Valued.v x.val ≤ (1 : WithZero (Multiplicative ℤ)) := x.property
    obtain ⟨p, hp⟩ := (LaurentSeries.val_le_one_iff_eq_coe K x.val).mp hx
    exact ⟨p, Subtype.ext hp⟩

/-- Transport `HenselianLocalRing` along a ring isomorphism. -/
theorem henselianLocalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [HenselianLocalRing R] [IsLocalRing S] (e : R ≃+* S) : HenselianLocalRing S where
  is_henselian f hf a₀ hfa hu := by
    have hmem_iff : ∀ x : S, x ∈ IsLocalRing.maximalIdeal S ↔ e.symm x ∈ IsLocalRing.maximalIdeal R := by
      intro x
      rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
      exact not_congr ⟨fun h => h.map e.symm.toRingHom, fun h => by
        simpa [e.apply_symm_apply] using h.map e.toRingHom⟩
    let f₀ : Polynomial R := f.map e.symm.toRingHom
    have hf₀ : f₀.Monic := hf.map e.symm.toRingHom
    have hfa₀ : f₀.eval (e.symm a₀) ∈ IsLocalRing.maximalIdeal R := by
      have hev : f₀.eval (e.symm a₀) = e.symm (f.eval a₀) := by
        rw [Polynomial.eval_map]
        exact (Polynomial.hom_eval₂ f (RingHom.id S) e.symm.toRingHom a₀).symm
      rw [hev]
      exact (hmem_iff _).mp hfa
    have hu₀ : IsUnit (f₀.derivative.eval (e.symm a₀)) := by
      have hder : f₀.derivative.eval (e.symm a₀) = e.symm (f.derivative.eval a₀) := by
        rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact (Polynomial.hom_eval₂ f.derivative (RingHom.id S) e.symm.toRingHom a₀).symm
      rw [hder]
      exact hu.map e.symm.toRingHom
    obtain ⟨b₀, hb₀root, hb₀sub⟩ := HenselianLocalRing.is_henselian f₀ hf₀ (e.symm a₀) hfa₀ hu₀
    refine ⟨e b₀, ?_, ?_⟩
    · rw [Polynomial.IsRoot.def] at hb₀root ⊢
      have hev : e.symm (f.eval (e b₀)) = f₀.eval b₀ := by
        rw [Polynomial.eval_map]
        simpa [RingHom.comp_id] using Polynomial.hom_eval₂ f (RingHom.id S) e.symm.toRingHom (e b₀)
      exact e.symm.injective (hev.trans (hb₀root.trans (map_zero e.symm).symm))
    · rw [hmem_iff, map_sub, e.symm_apply_apply]
      exact hb₀sub

/-- `PowerSeries K` is a Henselian local ring. -/
theorem henselianLocalRing_powerSeries (K : Type) [Field K] :
    HenselianLocalRing (PowerSeries K) := by
  have hcomp : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries K)) (PowerSeries K) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  have : HenselianRing (PowerSeries K) (IsLocalRing.maximalIdeal (PowerSeries K)) :=
    IsAdicComplete.henselianRing (PowerSeries K) (IsLocalRing.maximalIdeal (PowerSeries K))
  refine ⟨fun f hf a ha hu => ?_⟩
  exact HenselianRing.is_henselian f hf a ha
    (hu.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (PowerSeries K))))

/-- The valuation subring of `LaurentSeries K` is a Henselian local ring. -/
theorem henselianLocalRing_laurentVal (K : Type) [Field K] :
    HenselianLocalRing (laurentVal K).valuationSubring := by
  have : HenselianLocalRing (PowerSeries K) := henselianLocalRing_powerSeries K
  exact henselianLocalRing_of_ringEquiv (powerSeriesEquivValuationSubring K)

end LaurentHenselian

/-! ### Continuous substitution `∑ a_j T^j ↦ ∑ φ(a_j) α^j t^{mj}` on Laurent series -/

section LaurentSubst

/-- Coefficientwise map `LaurentSeries E →+* LaurentSeries k` along `φ : E →+* k`. -/
def laurentMap {E k : Type} [Field E] [Field k] (φ : E →+* k) :
    LaurentSeries E →+* LaurentSeries k where
  toFun f := f.map φ.toNonUnitalRingHom
  map_one' := by
    ext n
    change φ ((1 : LaurentSeries E).coeff n) = (1 : LaurentSeries k).coeff n
    simp only [HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' f g := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

private def laurentScaleFun {k : Type} [Field k] (α : k) (hα : α ≠ 0) (f : LaurentSeries k) :
    LaurentSeries k where
  coeff := fun n => f.coeff n * α ^ n
  isPWO_support' := by
    have hsupp : Function.support (fun n : ℤ => f.coeff n * α ^ n) = f.support := by
      ext n
      simp only [Function.mem_support, HahnSeries.mem_support, mul_ne_zero_iff,
        and_iff_left (zpow_ne_zero n hα)]
    rw [hsupp]
    exact f.isPWO_support

/-- Scaling substitution `∑ c_j t^j ↦ ∑ c_j α^j t^j` on `LaurentSeries k` for `α ≠ 0`. -/
def laurentScale {k : Type} [Field k] (α : k) (hα : α ≠ 0) :
    LaurentSeries k →+* LaurentSeries k where
  toFun := laurentScaleFun α hα
  map_one' := by
    ext n
    change (1 : LaurentSeries k).coeff n * α ^ n = (1 : LaurentSeries k).coeff n
    simp only [HahnSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  map_zero' := by ext n; change (0 : LaurentSeries k).coeff n * α ^ n = 0; simp
  map_add' f g := by
    ext n
    change (f + g).coeff n * α ^ n = f.coeff n * α ^ n + g.coeff n * α ^ n
    simp [add_mul]
  map_mul' f g := by
    ext n
    change (f * g).coeff n * α ^ n = (laurentScaleFun α hα f * laurentScaleFun α hα g).coeff n
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.sum_mul]
    have hsf : (laurentScaleFun α hα f).support = f.support := by
      ext j; simp [laurentScaleFun, HahnSeries.mem_support, zpow_ne_zero j hα]
    have hsg : (laurentScaleFun α hα g).support = g.support := by
      ext j; simp [laurentScaleFun, HahnSeries.mem_support, zpow_ne_zero j hα]
    refine Finset.sum_congr ?_ ?_
    · ext ⟨i, j⟩
      simp only [Finset.mem_antidiagonal, hsf, hsg]
    · rintro ⟨i, j⟩ hij
      have hadd : i + j = n := (Finset.mem_antidiagonal.mp hij).2.2
      change f.coeff i * g.coeff j * α ^ n = (f.coeff i * α ^ i) * (g.coeff j * α ^ j)
      rw [← hadd, zpow_add₀ hα]
      ring

/-- Ramification embedding `∑ c_j t^j ↦ ∑ c_j t^{mj}` on `LaurentSeries k` for `m ≥ 1`. -/
def laurentRamify {k : Type} [Field k] (m : ℕ) (hm : 1 ≤ m) :
    LaurentSeries k →+* LaurentSeries k :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (m : ℤ))
    (fun a b hab => mul_left_cancel₀ (by positivity : (m : ℤ) ≠ 0) hab)
    (fun a b => by
      change (m : ℤ) * a ≤ (m : ℤ) * b ↔ a ≤ b
      exact mul_le_mul_iff_right₀ (by positivity : (0 : ℤ) < m))

/-- Continuous substitution `∑ a_j T^j ↦ ∑ φ(a_j) α^j t^{mj}` from `LaurentSeries E` to
`LaurentSeries k`. -/
def laurentSubst {E k : Type} [Field E] [Field k] (φ : E →+* k)
    (α : k) (hα : α ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    LaurentSeries E →+* LaurentSeries k :=
  (laurentRamify m hm).comp ((laurentScale α hα).comp (laurentMap φ))

/-- The `m r`-th coefficient of `laurentSubst φ α hα m hm f` is `φ (f.coeff r) * α ^ r`. -/
theorem laurentSubst_coeff_mul {E k : Type} [Field E] [Field k] (φ : E →+* k)
    (α : k) (hα : α ≠ 0) (m : ℕ) (hm : 1 ≤ m) (f : LaurentSeries E) (r : ℤ) :
    (laurentSubst φ α hα m hm f).coeff ((m : ℤ) * r) = φ (f.coeff r) * α ^ r := by
  simp only [laurentSubst, RingHom.comp_apply, laurentRamify, HahnSeries.embDomainRingHom_apply]
  exact HahnSeries.embDomain_coeff (f := ⟨⟨AddMonoidHom.mulLeft (m : ℤ),
      fun a b hab => mul_left_cancel₀ (by positivity : (m : ℤ) ≠ 0) hab⟩,
      fun {a b} => mul_le_mul_iff_right₀ (by positivity : (0 : ℤ) < m)⟩)
    (x := laurentScale α hα (laurentMap φ f)) (a := r)

/-- All coefficients of `laurentSubst φ α hα m hm f` at exponents not divisible by `m` vanish. -/
theorem laurentSubst_coeff_not_dvd {E k : Type} [Field E] [Field k] (φ : E →+* k)
    (α : k) (hα : α ≠ 0) (m : ℕ) (hm : 1 ≤ m) (f : LaurentSeries E) {n : ℤ}
    (hn : ¬ (m : ℤ) ∣ n) :
    (laurentSubst φ α hα m hm f).coeff n = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨r, hr⟩
  exact hn ⟨r, hr.symm⟩

/-- The constant term of `laurentSubst φ α hα m hm f` is `φ (f.coeff 0)`. -/
theorem laurentSubst_coeff_zero {E k : Type} [Field E] [Field k] (φ : E →+* k)
    (α : k) (hα : α ≠ 0) (m : ℕ) (hm : 1 ≤ m) (f : LaurentSeries E) :
    (laurentSubst φ α hα m hm f).coeff 0 = φ (f.coeff 0) := by
  have h := laurentSubst_coeff_mul φ α hα m hm f 0
  simpa using h

/-- `laurentSubst` sends a constant series `C c` to `C (φ c)`. -/
theorem laurentSubst_C {E k : Type} [Field E] [Field k] (φ : E →+* k)
    (α : k) (hα : α ≠ 0) (m : ℕ) (hm : 1 ≤ m) (c : E) :
    laurentSubst φ α hα m hm (HahnSeries.C c) = HahnSeries.C (φ c) := by
  ext n
  by_cases hdiv : (m : ℤ) ∣ n
  · obtain ⟨r, rfl⟩ := hdiv
    rw [laurentSubst_coeff_mul, HahnSeries.C_apply, HahnSeries.C_apply]
    by_cases hr : r = 0
    · subst hr; simp
    · have hmr : (m : ℤ) * r ≠ 0 := mul_ne_zero (by positivity) hr
      simp [HahnSeries.coeff_single_of_ne hr, HahnSeries.coeff_single_of_ne hmr]
  · rw [laurentSubst_coeff_not_dvd φ α hα m hm _ hdiv, HahnSeries.C_apply]
    have hn0 : n ≠ 0 := fun h => hdiv (h ▸ dvd_zero _)
    rw [HahnSeries.coeff_single_of_ne hn0]

/-- `laurentSubst` sends the uniformizer `T` to `α t^m`. -/
theorem laurentSubst_single_one {E k : Type} [Field E] [Field k] (φ : E →+* k)
    (α : k) (hα : α ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    laurentSubst φ α hα m hm (HahnSeries.single 1 1) =
      HahnSeries.C α * (laurentT k) ^ m := by
  have hpow : ∀ d : ℕ, (laurentT k) ^ d = HahnSeries.single (d : ℤ) (1 : k) := fun d => by
    induction d with
    | zero => simp [laurentT]
    | succ d ih =>
      rw [pow_succ, ih, laurentT, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]
  rw [hpow m, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  ext n
  by_cases hdiv : (m : ℤ) ∣ n
  · obtain ⟨r, rfl⟩ := hdiv
    rw [laurentSubst_coeff_mul]
    by_cases hr : r = 1
    · subst hr; simp
    · have hmr : (m : ℤ) * r ≠ (m : ℤ) := fun h => hr (mul_left_cancel₀ (by positivity : (m : ℤ) ≠ 0) (h.trans (mul_one _).symm))
      rw [HahnSeries.coeff_single_of_ne hr, map_zero, zero_mul, HahnSeries.coeff_single_of_ne hmr]
  · rw [laurentSubst_coeff_not_dvd φ α hα m hm _ hdiv]
    have hnm : n ≠ (m : ℤ) := fun h => hdiv (h ▸ dvd_refl _)
    rw [HahnSeries.coeff_single_of_ne hnm]

/-- `laurentSubst` multiplies the order of a nonzero Laurent series by `m`. -/
theorem laurentSubst_order {E k : Type} [Field E] [Field k] (φ : E →+* k)
    (α : k) (hα : α ≠ 0) (m : ℕ) (hm : 1 ≤ m) {f : LaurentSeries E} (hf : f ≠ 0) :
    (laurentSubst φ α hα m hm f).order = (m : ℤ) * f.order := by
  have hne : laurentSubst φ α hα m hm f ≠ 0 := (_root_.map_ne_zero _).mpr hf
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [laurentSubst_coeff_mul]
    exact mul_ne_zero ((_root_.map_ne_zero φ).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hf))
      (zpow_ne_zero _ hα)
  · rw [HahnSeries.le_order_iff_forall hne]
    intro n hn
    by_cases hdiv : (m : ℤ) ∣ n
    · obtain ⟨r, rfl⟩ := hdiv
      rw [laurentSubst_coeff_mul]
      have hrf : r < f.order := lt_of_mul_lt_mul_left hn (by positivity : (0 : ℤ) ≤ m)
      rw [HahnSeries.coeff_eq_zero_of_lt_order hrf, map_zero, zero_mul]
    · exact laurentSubst_coeff_not_dvd φ α hα m hm f hdiv

end LaurentSubst

/-! ### Valued-field embedding `E(ϖ) →+* E((T))` -/

section RatFieldEmbed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem poly_eval₂_laurent_coeff {K : Type} [Field K] (P : Polynomial K) (n : ℤ) :
    (P.eval₂ (HahnSeries.C (Γ := ℤ) (R := K)) (HahnSeries.single 1 1)).coeff n =
      if 0 ≤ n then P.coeff n.toNat else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.eval₂_add, HahnSeries.coeff_add, ihp, ihq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial d c =>
    rw [Polynomial.eval₂_monomial]
    have hpow : (HahnSeries.single (1 : ℤ) (1 : K)) ^ d = HahnSeries.single (d : ℤ) 1 := by
      induction d with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]
    rw [hpow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    by_cases hn : n = (d : ℤ)
    · subst hn
      simp
    · rw [HahnSeries.coeff_single_of_ne hn]
      split_ifs with h0
      · have hne : n.toNat ≠ d := fun h => hn (by omega)
        rw [Polynomial.coeff_monomial, ite_eq_right (fun h => absurd h.symm hne)]
      · rfl

/-- The polynomial evaluation `K[X] →+* K((T))` sending `X ↦ T`. -/
def polyToLaurent (K : Type) [Field K] : Polynomial K →+* LaurentSeries K :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single 1 1)

/-- `polyToLaurent K` is injective. -/
theorem polyToLaurent_injective (K : Type) [Field K] : Function.Injective (polyToLaurent K) := by
  intro p q hpq
  ext n
  have h := congrArg (fun f : LaurentSeries K => f.coeff (n : ℤ)) hpq
  change (p.eval₂ HahnSeries.C (HahnSeries.single 1 1)).coeff (n : ℤ) =
    (q.eval₂ HahnSeries.C (HahnSeries.single 1 1)).coeff (n : ℤ) at h
  rw [poly_eval₂_laurent_coeff, poly_eval₂_laurent_coeff] at h
  simpa using h

/-- The order of a nonzero polynomial embedded in `LaurentSeries K` is its trailing degree. -/
theorem polyToLaurent_order {K : Type} [Field K] {P : Polynomial K} (hP : P ≠ 0) :
    (polyToLaurent K P).order = (P.natTrailingDegree : ℤ) := by
  have hne : polyToLaurent K P ≠ 0 := (map_ne_zero_iff _ (polyToLaurent_injective K)).mpr hP
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    change (P.eval₂ HahnSeries.C (HahnSeries.single 1 1)).coeff (P.natTrailingDegree : ℤ) ≠ 0
    rw [poly_eval₂_laurent_coeff]
    simpa using Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP
  · rw [HahnSeries.le_order_iff_forall hne]
    intro n hn
    change (P.eval₂ HahnSeries.C (HahnSeries.single 1 1)).coeff n = 0
    rw [poly_eval₂_laurent_coeff]
    split_ifs with h0
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    · rfl

/-- For `0 < γ < 1` in a linearly ordered commutative group with zero, `γ ^ a ≤ γ ^ b` iff
`b ≤ a`. -/
theorem zpow_le_zpow_iff_of_lt_one {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {γ : Γ₀} (hγ0 : 0 < γ) (hγ1 : γ < 1) (a b : ℤ) :
    γ ^ a ≤ γ ^ b ↔ b ≤ a := by
  have hγ_ne : γ ≠ 0 := hγ0.ne'
  have hmul : ∀ {u v w : Γ₀}, u < v → 0 < w → u * w < v * w := fun {u v w} huv hw =>
    lt_of_le_of_ne (by gcongr) (fun heq => huv.ne (mul_right_cancel₀ hw.ne' heq))
  have hpos : ∀ {n : ℤ}, 0 < n → γ ^ n < 1 := fun {n} hn => by
    cases n with
    | ofNat m =>
      have hm : m ≠ 0 := fun h0 => by subst h0; exact lt_irrefl (0 : ℤ) hn
      simpa only [Int.ofNat_eq_natCast, zpow_natCast] using pow_lt_one₀ hγ0.le hγ1 hm
    | negSucc m => exact absurd hn (not_lt.mpr (Int.negSucc_lt_zero m).le)
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have h1 : γ ^ (b - a) < 1 := hpos (by omega)
    have h2 : γ ^ b < γ ^ a := by
      have hm : γ ^ b = γ ^ (b - a) * γ ^ a := by rw [← zpow_add₀ hγ_ne]; ring_nf
      rw [hm]
      have ha0 : 0 < γ ^ a := zpow_pos hγ0 a
      exact (hmul h1 ha0).trans_eq (one_mul _)
    exact h2.not_ge h
  · intro h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have h1 : γ ^ (a - b) < 1 := hpos (by omega)
      have hm : γ ^ a = γ ^ (a - b) * γ ^ b := by rw [← zpow_add₀ hγ_ne]; ring_nf
      rw [hm]
      have hb0 : 0 < γ ^ b := zpow_pos hγ0 b
      exact ((hmul h1 hb0).trans_eq (one_mul _)).le

private def rootRatFieldEquivRatFunc (D : PrimitivePolynomial) (h00 : M ⊨ Axioms.ACVF00)
    {ϖ θ : VFType (M := M)} (hϖ : ϖ ≠ 0) (hϖ1 : ambientValuation ϖ < 1)
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0) :
    RatFunc (rootField θ) ≃+* rootRatField ϖ θ := by
  let E := rootField θ
  let F := rootRatField ϖ θ
  let polyToF : Polynomial E →+* F :=
    Polynomial.eval₂RingHom (Subfield.inclusion (rootField_le_rootRatField ϖ θ))
      ⟨ϖ, mem_rootRatField_left ϖ θ⟩
  have hpolyToF_val : ∀ P : Polynomial E, (polyToF P : VFType (M := M)) = Polynomial.aeval ϖ P := by
    intro P
    change F.subtype (P.eval₂ (Subfield.inclusion (rootField_le_rootRatField ϖ θ))
        ⟨ϖ, mem_rootRatField_left ϖ θ⟩) = Polynomial.aeval ϖ P
    rw [Polynomial.hom_eval₂, Polynomial.aeval_def]
    rfl
  have hpolyToF_inj : Function.Injective polyToF := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra hP0
    have htr := rootRatField_transcendental D h00 hϖ hϖ1 hθ
    exact htr ⟨P, hP0, by rw [← hpolyToF_val P, hP]; rfl⟩
  let toF : RatFunc E →+* F := IsFractionRing.lift hpolyToF_inj
  have htoF_surj : Function.Surjective toF := by
    intro x
    obtain ⟨P, Q, hPQ⟩ := rootRatField_representation x.property
    by_cases hQ : Q = 0
    · refine ⟨0, Subtype.ext ?_⟩
      rw [map_zero]
      simp only [hQ, map_zero, div_zero] at hPQ
      exact hPQ.symm
    · refine ⟨algebraMap (Polynomial E) (RatFunc E) P / algebraMap (Polynomial E) (RatFunc E) Q, ?_⟩
      rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      apply Subtype.ext
      rw [Subfield.coe_div, hpolyToF_val, hpolyToF_val]
      exact hPQ.symm
  exact RingEquiv.ofBijective toF ⟨toF.injective, htoF_surj⟩

/-- The valued-field embedding `E(ϖ) →+* E((T))` sending `E` identically and `ϖ ↦ T`. -/
def embedRootRatField (D : PrimitivePolynomial) (h00 : M ⊨ Axioms.ACVF00)
    {ϖ θ : VFType (M := M)} (hϖ : ϖ ≠ 0) (hϖ1 : ambientValuation ϖ < 1)
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0) :
    rootRatField ϖ θ →+* LaurentSeries (rootField θ) :=
  (IsFractionRing.lift (polyToLaurent_injective (rootField θ))).comp
    (rootRatFieldEquivRatFunc D h00 hϖ hϖ1 hθ).symm.toRingHom

/-- `embedRootRatField` fixes `E`, sends `ϖ` to `T`, and preserves the valuation preorder. -/
theorem embedRootRatField_spec (D : PrimitivePolynomial) (h00 : M ⊨ Axioms.ACVF00)
    {ϖ θ : VFType (M := M)} (hϖ : ϖ ≠ 0) (hϖ1 : ambientValuation ϖ < 1)
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0) :
    (∀ (c : VFType (M := M)) (hc : c ∈ rootField θ),
      embedRootRatField D h00 hϖ hϖ1 hθ ⟨c, rootField_le_rootRatField ϖ θ hc⟩ =
        HahnSeries.C ⟨c, hc⟩) ∧
    embedRootRatField D h00 hϖ hϖ1 hθ ⟨ϖ, mem_rootRatField_left ϖ θ⟩ = HahnSeries.single 1 1 ∧
    ∀ x y : rootRatField ϖ θ,
      ambientValuation (x : VFType (M := M)) ≤ ambientValuation (y : VFType (M := M)) ↔
        laurentVal (rootField θ) (embedRootRatField D h00 hϖ hϖ1 hθ x) ≤
          laurentVal (rootField θ) (embedRootRatField D h00 hϖ hϖ1 hθ y) := by
  let E := rootField θ
  let F := rootRatField ϖ θ
  let eRF := rootRatFieldEquivRatFunc D h00 hϖ hϖ1 hθ
  let φ := embedRootRatField D h00 hϖ hϖ1 hθ
  have haeval_eq : ∀ P : Polynomial E,
      Polynomial.aeval ϖ P =
        ((Polynomial.eval₂RingHom (Subfield.inclusion (rootField_le_rootRatField ϖ θ))
          ⟨ϖ, mem_rootRatField_left ϖ θ⟩ P : F) : VFType (M := M)) := fun P => by
    change Polynomial.aeval ϖ P = F.subtype (P.eval₂ _ _)
    rw [Polynomial.hom_eval₂, Polynomial.aeval_def]; rfl
  have heRF_alg : ∀ P : Polynomial E,
      eRF (algebraMap (Polynomial E) (RatFunc E) P) =
        ⟨Polynomial.aeval ϖ P, by rw [haeval_eq P]; exact Subtype.property _⟩ := fun P => by
    apply Subtype.ext
    dsimp only [eRF, rootRatFieldEquivRatFunc, RingEquiv.ofBijective_apply]
    rw [IsFractionRing.lift_algebraMap]
    exact (haeval_eq P).symm
  have hpoly : ∀ P : Polynomial E,
      φ ⟨Polynomial.aeval ϖ P, by rw [haeval_eq P]; exact Subtype.property _⟩ = polyToLaurent E P := by
    intro P
    change IsFractionRing.lift (polyToLaurent_injective E) (eRF.symm _) = polyToLaurent E P
    rw [← heRF_alg P, eRF.symm_apply_apply, IsFractionRing.lift_algebraMap]
  have hC : ∀ (c : VFType (M := M)) (hc : c ∈ E),
      φ ⟨c, rootField_le_rootRatField ϖ θ hc⟩ = HahnSeries.C ⟨c, hc⟩ := by
    intro c hc
    have h := hpoly (Polynomial.C (⟨c, hc⟩ : E))
    have hsub : (⟨Polynomial.aeval ϖ (Polynomial.C (⟨c, hc⟩ : E)),
        by rw [haeval_eq]; exact Subtype.property _⟩ : F) =
        ⟨c, rootField_le_rootRatField ϖ θ hc⟩ := Subtype.ext (by simp; rfl)
    rw [hsub] at h
    simpa [polyToLaurent] using h
  have hϖ_eq : φ ⟨ϖ, mem_rootRatField_left ϖ θ⟩ = HahnSeries.single 1 1 := by
    have h := hpoly Polynomial.X
    have hsub : (⟨Polynomial.aeval ϖ (Polynomial.X : Polynomial E),
        by rw [haeval_eq]; exact Subtype.property _⟩ : F) =
        ⟨ϖ, mem_rootRatField_left ϖ θ⟩ := Subtype.ext (by simp)
    rw [hsub] at h
    simpa [polyToLaurent] using h
  refine ⟨hC, hϖ_eq, fun x y => ?_⟩
  have hord : ∀ z : F, z ≠ 0 →
      ambientValuation (z : VFType (M := M)) = ambientValuation ϖ ^ (φ z).order := by
    intro z hz
    obtain ⟨P, Q, hPQ⟩ := rootRatField_representation z.property
    have hP : P ≠ 0 := fun h => hz (Subtype.ext (by simp [hPQ, h]))
    have hQ : Q ≠ 0 := fun h => hz (Subtype.ext (by simp [hPQ, h]))
    have hPm : Polynomial.aeval ϖ P ∈ F := by rw [haeval_eq P]; exact Subtype.property _
    have hQm : Polynomial.aeval ϖ Q ∈ F := by rw [haeval_eq Q]; exact Subtype.property _
    have hz_eq : z = ⟨Polynomial.aeval ϖ P, hPm⟩ / ⟨Polynomial.aeval ϖ Q, hQm⟩ :=
      Subtype.ext hPQ
    have hφz : φ z = polyToLaurent E P / polyToLaurent E Q := by
      rw [hz_eq, map_div₀, hpoly P, hpoly Q]
    have hφP0 : polyToLaurent E P ≠ 0 := (map_ne_zero_iff _ (polyToLaurent_injective E)).mpr hP
    have hφQ0 : polyToLaurent E Q ≠ 0 := (map_ne_zero_iff _ (polyToLaurent_injective E)).mpr hQ
    have hord_inv : ((polyToLaurent E Q)⁻¹).order = -(polyToLaurent E Q).order := by
      have h1 := HahnSeries.order_mul_of_ne_zero (x := polyToLaurent E Q) (y := (polyToLaurent E Q)⁻¹)
        (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hφQ0)
          (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hφQ0)))
      rw [mul_inv_cancel₀ hφQ0, HahnSeries.order_one] at h1
      omega
    have hord_z : (φ z).order = (P.natTrailingDegree : ℤ) - (Q.natTrailingDegree : ℤ) := by
      rw [hφz, div_eq_mul_inv,
        HahnSeries.order_mul_of_ne_zero
          (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hφP0)
            (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hφQ0))),
        hord_inv, polyToLaurent_order hP, polyToLaurent_order hQ, sub_eq_add_neg]
    rw [hord_z, hPQ, map_div₀, rootRatField_valuation D h00 hϖ hϖ1 hθ P hP,
      rootRatField_valuation D h00 hϖ hϖ1 hθ Q hQ,
      zpow_sub₀ (ambientValuation.ne_zero_iff.mpr hϖ), zpow_natCast, zpow_natCast]
  by_cases hx : x = 0
  · subst hx
    simp only [ZeroMemClass.coe_zero, map_zero, zero_le]
  · by_cases hy : y = 0
    · subst hy
      have hx0 : (x : VFType (M := M)) ≠ 0 := fun h => hx (Subtype.ext h)
      have hφx0 : φ x ≠ 0 := (_root_.map_ne_zero φ).mpr hx
      change ambientValuation (x : VFType (M := M)) ≤ ambientValuation (0 : VFType (M := M)) ↔
        laurentVal E (φ x) ≤ laurentVal E (φ 0)
      simp only [map_zero, le_zero_iff, Valuation.zero_iff, hx0, hφx0]
    · have hφx0 : φ x ≠ 0 := (_root_.map_ne_zero φ).mpr hx
      have hφy0 : φ y ≠ 0 := (_root_.map_ne_zero φ).mpr hy
      have hϖ0 : 0 < ambientValuation ϖ :=
        pos_iff_ne_zero.mpr (ambientValuation.ne_zero_iff.mpr hϖ)
      rw [hord x hx, hord y hy, zpow_le_zpow_iff_of_lt_one hϖ0 hϖ1,
        laurentVal_le_iff_order hφx0 hφy0]

end RatFieldEmbed

/-! ### Helpers for Corollary 4.16 (1) and (3) -/

section CorollaryHelpers

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- `autVF'` preserves multiplicative inverses. -/
theorem autVF'_inv (τ : M ≃[LRV] M) (x : VFType (M := M)) :
    autVF' τ x⁻¹ = (autVF' τ x)⁻¹ :=
  map_inv₀ (autVFRingEquiv τ) x

/-- Any nonzero element of the maximal ideal in a canonical model of `ACVF(0,0)` models `ACVFpt`. -/
theorem modelsTheory_ACVFpt_of_lt_one (hc : CanonicalStructure.IsCanonical (M := M))
    (h00 : M ⊨ Axioms.ACVF00) (x : VFType (M := M)) (hx : x ≠ 0) (hx1 : ambientValuation x < 1) :
    ModelsTheory x.val ACVFpt := by
  have : M ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField :=
    valuedField_of_acvf (M := M)
  refine (modelsTheory_ACVFpt_iff x.val).mpr ⟨h00, native_of_canonical hc, ?_⟩
  let e := nativeVFEquiv M
  let v : Valuation (SpecialTransformations.Section6.NativeField.VF M)
      (Values.presentationType (M := M)) :=
    ambientValuation.comap e.toRingHom
  have hv : ∀ a b : SpecialTransformations.Section6.NativeField.VF M,
      SpecialTransformations.Section6.NativeValuation.predV a b ↔ v a ≤ v b := fun a b => by
    have h1 : SpecialTransformations.Section6.NativeValuation.predV a b ↔
        VFValued.predV (e a) (e b) := Iff.rfl
    exact h1.trans (Values.presentation_compatible (e a) (e b))
  rw [models_point_iff_native v hv x.val]
  refine ⟨e.symm x, congrArg Subtype.val (e.apply_symm_apply x),
    fun h => hx (by rw [← e.apply_symm_apply x, h, map_zero]), ?_⟩
  change ambientValuation (e (e.symm x)) < 1
  simpa using hx1

/-- `ctK` at `L.ι a` is `ct a`, proved directly from injectivity of `L.ι`. -/
theorem ctK_ι_eq [CharZero (DiamondIntegral.Section2.VF M)]
    {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)
    (a : LaurentSeries k) (ha : (L.ι a).val ∈ (L.S.base : Set M)) :
    L.ctK (L.ι a) ha = ct a := by
  unfold LaurentSetting.ctK
  have hspec : L.ι ((L.base_vf (L.ι a)).mp ha).choose = L.ι a :=
    ((L.base_vf (L.ι a)).mp ha).choose_spec
  rw [L.ι.injective hspec]

end CorollaryHelpers

end SpecializingHK.PaperIII.Section4.TransportsAux
