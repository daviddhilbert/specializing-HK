import SpecializingHK.PaperIII.Section5.Basic

/-!
# Paper III, Section 5: henselian subfields with a prescribed `RV`

Step 3 of the proof of Proposition 5.1 builds a henselian valued field with the residue field and
the value group of an ultraproduct of local fields. Here the construction is done inside one
algebraically closed valued field `Ω` of residue characteristic `0`: given subfields `M` and `E₀` of
`Ω` with `rv(E₀) ⊆ rv(M)`, there is a henselian subfield `K ⊇ E₀` of `Ω` with `rv(K) = rv(M)`.

The extensions used are those of the paper's fact (c) (Engler–Prestel, *Valued Fields*, §§2.2, 3.3,
5.2), here proved for subfields of `Ω`:
* adjoining an element whose value has no nonzero multiple in the value group;
* adjoining an `n`-th root of an element whose value is `n` times a new value;
* adjoining a lift of a transcendental residue;
* adjoining a root of a monic lift of an irreducible residue polynomial.
Only the last sentence of (c), that the henselization is an immediate extension, is an
explicit hypothesis (`HasHenselianImmediateExtensions`).

`rv` is `RVCalc.rv v : Ω → RVCalc.RV v`, the quotient map onto `Ω^×/(1 + 𝔪) ∪ {∞}`.
-/

set_option autoImplicit false

noncomputable section

namespace SpecializingHK.PaperIII.Section5

variable {Ω : Type*} [Field Ω] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Every subfield `E` of `Ω` has, inside `Ω`, a henselian immediate extension: a subfield
`E' ⊇ E` whose valuation ring (for the restriction of `v`) is henselian, with the value group and
the residue field of `E`.

This is the last sentence of fact (c) of the paper, "the henselization of a valued field is an
immediate extension": Engler–Prestel, *Valued Fields*, Springer 2005, Theorem 5.2.2 (the
henselization, realized in `Ω` as the fixed field of the decomposition group) and Theorem 5.2.5 (it
is an immediate extension). -/
def HasHenselianImmediateExtensions (v : Valuation Ω Γ₀) : Prop :=
  ∀ E : Subfield Ω, ∃ E' : Subfield Ω, E ≤ E' ∧
    HenselianLocalRing (v.comap E'.subtype).valuationSubring ∧
    (∀ x ∈ E', x ≠ 0 → ∃ y ∈ E, v x = v y) ∧
    (∀ x ∈ E', v x ≤ 1 → ∃ y ∈ E, v (x - y) < 1)

section Helpers

open Polynomial

/-- Shorthand for `rv(E) ⊆ rv(M)`. -/
private def RvSubset (v : Valuation Ω Γ₀) (E M : Subfield Ω) : Prop :=
  ∀ x ∈ E, ∃ y ∈ M, RVCalc.rv v x = RVCalc.rv v y

private lemma rv_eq_iff {v : Valuation Ω Γ₀} {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    RVCalc.rv v x = RVCalc.rv v y ↔ v (x - y) < v x := by
  have hxpos : 0 < v x := zero_lt_iff.2 (mt v.zero_iff.1 hx)
  rw [RVCalc.rv_of_ne hx, RVCalc.rv_of_ne hy, Option.some.injEq,
    QuotientGroup.mk'_eq_mk' (N := RVCalc.principalUnits v)]
  constructor
  · rintro ⟨z, hz, hzy⟩
    have hz' : v ((z : Ω) - 1) < 1 := hz
    have h1 : x * (z : Ω) = y := by
      simpa using congrArg Units.val hzy
    have hzx : (z : Ω) = y / x := by
      rw [eq_div_iff hx, mul_comm]
      exact h1
    have h2 : v (y / x - 1) < 1 := by rwa [← hzx]
    calc
      v (x - y) = v (x * (1 - y / x)) := by
        rw [mul_sub, mul_one, mul_div_cancel₀ y hx]
      _ = v x * v (1 - y / x) := map_mul ..
      _ = v x * v (y / x - 1) := by
        rw [show (1 : Ω) - y / x = -(y / x - 1) by ring, Valuation.map_neg]
      _ < v x * 1 := mul_lt_mul_of_pos_left h2 hxpos
      _ = v x := mul_one _
  · intro h
    refine ⟨(Units.mk0 x hx)⁻¹ * Units.mk0 y hy, ?_, by simp⟩
    rw [RVCalc.mem_principalUnits]
    have hzK : (((Units.mk0 x hx)⁻¹ * Units.mk0 y hy : Ωˣ) : Ω) = y / x := by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      ring
    rw [hzK, show y / x - 1 = (y - x) / x by field_simp,
      Valuation.map_div, show y - x = -(x - y) by ring, Valuation.map_neg,
      div_lt_one₀ hxpos]
    exact h

private lemma val_eq_of_rv_eq {v : Valuation Ω Γ₀} {x y : Ω}
    (h : RVCalc.rv v x = RVCalc.rv v y) : v x = v y := by
  by_cases hx : x = 0
  · subst hx
    rw [RVCalc.rv_zero] at h
    have hy : y = 0 := RVCalc.rv_eq_none_iff.1 h.symm
    rw [hy]
  · have hy : y ≠ 0 := by
      intro h0
      rw [h0, RVCalc.rv_zero] at h
      exact RVCalc.rv_ne_none hx h
    have hlt : v (x - y) < v x := (rv_eq_iff hx hy).1 h
    have hlt' : v (y - x) < v x := by
      rwa [show y - x = -(x - y) by ring, Valuation.map_neg]
    exact (Valuation.map_eq_of_sub_lt v hlt').symm

private lemma rv_mul_all (v : Valuation Ω Γ₀) (x y : Ω) :
    RVCalc.rv v (x * y) = RVCalc.rvMul v (RVCalc.rv v x) (RVCalc.rv v y) := by
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hy : y = 0
    · simp [hy]
    · exact RVCalc.rv_mul hx hy

private lemma rv_mul_of_rv_eq {v : Valuation Ω Γ₀} {x y x' y' : Ω}
    (hx : RVCalc.rv v x = RVCalc.rv v x') (hy : RVCalc.rv v y = RVCalc.rv v y') :
    RVCalc.rv v (x * y) = RVCalc.rv v (x' * y') := by
  rw [rv_mul_all, hx, hy, ← rv_mul_all]

private lemma rv_inv_of_rv_eq {v : Valuation Ω Γ₀} {x x' : Ω}
    (hx : RVCalc.rv v x = RVCalc.rv v x') :
    RVCalc.rv v x⁻¹ = RVCalc.rv v x'⁻¹ := by
  by_cases h0 : x = 0
  · subst h0
    rw [RVCalc.rv_zero] at hx
    have h0' : x' = 0 := RVCalc.rv_eq_none_iff.1 hx.symm
    simp [h0']
  · have h0' : x' ≠ 0 := by
      intro hc
      rw [hc, RVCalc.rv_zero] at hx
      exact RVCalc.rv_ne_none h0 hx
    rw [RVCalc.rv_inv h0, RVCalc.rv_inv h0']
    rw [RVCalc.rv_of_ne h0, RVCalc.rv_of_ne h0', Option.some.injEq] at hx
    rw [hx]

private lemma rv_div_of_rv_eq {v : Valuation Ω Γ₀} {x y x' y' : Ω}
    (hx : RVCalc.rv v x = RVCalc.rv v x') (hy : RVCalc.rv v y = RVCalc.rv v y') :
    RVCalc.rv v (x / y) = RVCalc.rv v (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact rv_mul_of_rv_eq hx (rv_inv_of_rv_eq hy)

private lemma rv_pow_of_rv_eq {v : Valuation Ω Γ₀} {x x' : Ω}
    (hx : RVCalc.rv v x = RVCalc.rv v x') (n : ℕ) :
    RVCalc.rv v (x ^ n) = RVCalc.rv v (x' ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact rv_mul_of_rv_eq ih hx

private lemma rv_sum_eq_of_lt {v : Valuation Ω Γ₀} {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {f : ι → Ω} {j : ι}
    (hj : j ∈ s) (h0 : v (f j) ≠ 0) (hf : ∀ i ∈ s \ {j}, v (f i) < v (f j)) :
    RVCalc.rv v (∑ i ∈ s, f i) = RVCalc.rv v (f j) := by
  have hfj : f j ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at h0
    exact h0 rfl
  have hval : v (∑ i ∈ s, f i) = v (f j) := Valuation.map_sum_eq_of_lt v hj hf
  have hne : (∑ i ∈ s, f i) ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hval
    exact h0 hval.symm
  refine (rv_eq_iff hne hfj).2 ?_
  rw [hval, Finset.sum_eq_add_sum_sdiff_singleton_of_mem hj, add_sub_cancel_left]
  exact Valuation.map_sum_lt v h0 hf

/-! ### Residue field helpers -/

private lemma vres_zero (v : Valuation Ω Γ₀) (h : v (0 : Ω) ≤ 1) : M7.vres v 0 h = 0 := by
  have key : (⟨0, (Valuation.mem_valuationSubring_iff v (0 : Ω)).mpr h⟩ : v.valuationSubring) = 0 :=
    Subtype.ext rfl
  simp only [M7.vres]
  rw [key, map_zero]

private lemma vres_add (v : Valuation Ω Γ₀) {x y : Ω} (hx : v x ≤ 1) (hy : v y ≤ 1)
    (hxy : v (x + y) ≤ 1) :
    M7.vres v (x + y) hxy = M7.vres v x hx + M7.vres v y hy := by
  have key : (⟨x + y, (Valuation.mem_valuationSubring_iff v _).mpr hxy⟩ : v.valuationSubring) =
      ⟨x, (Valuation.mem_valuationSubring_iff v _).mpr hx⟩ +
      ⟨y, (Valuation.mem_valuationSubring_iff v _).mpr hy⟩ := Subtype.ext rfl
  simp only [M7.vres]
  rw [key, map_add]

private lemma vres_neg (v : Valuation Ω Γ₀) {x : Ω} (hx : v x ≤ 1) (hnx : v (-x) ≤ 1) :
    M7.vres v (-x) hnx = -M7.vres v x hx := by
  have key : (⟨-x, (Valuation.mem_valuationSubring_iff v _).mpr hnx⟩ : v.valuationSubring) =
      -⟨x, (Valuation.mem_valuationSubring_iff v _).mpr hx⟩ := Subtype.ext rfl
  simp only [M7.vres]
  rw [key, map_neg]

private lemma vres_sub (v : Valuation Ω Γ₀) {x y : Ω} (hx : v x ≤ 1) (hy : v y ≤ 1)
    (hxy : v (x - y) ≤ 1) :
    M7.vres v (x - y) hxy = M7.vres v x hx - M7.vres v y hy := by
  have key : (⟨x - y, (Valuation.mem_valuationSubring_iff v _).mpr hxy⟩ : v.valuationSubring) =
      ⟨x, (Valuation.mem_valuationSubring_iff v _).mpr hx⟩ -
      ⟨y, (Valuation.mem_valuationSubring_iff v _).mpr hy⟩ := Subtype.ext rfl
  simp only [M7.vres]
  rw [key, map_sub]

private lemma vres_finset_sum {ι : Type*} (v : Valuation Ω Γ₀) (s : Finset ι) {f : ι → Ω}
    (hf : ∀ i ∈ s, v (f i) ≤ 1) (h : v (∑ i ∈ s, f i) ≤ 1) :
    M7.vres v (∑ i ∈ s, f i) h = ∑ i ∈ s.attach, M7.vres v (f i.1) (hf i.1 i.2) := by
  have key : (⟨∑ i ∈ s, f i, (Valuation.mem_valuationSubring_iff v _).mpr h⟩ : v.valuationSubring) =
      ∑ i ∈ s.attach, (⟨f i.1, (Valuation.mem_valuationSubring_iff v _).mpr (hf i.1 i.2)⟩ :
        v.valuationSubring) := by
    apply Subtype.ext
    simp [Finset.sum_attach]
  have hh := congrArg (IsLocalRing.residue v.valuationSubring) key
  simpa only [map_sum, M7.vres] using hh

private lemma vres_eq_of_rv_eq {v : Valuation Ω Γ₀} {x y : Ω}
    (hx : v x ≤ 1) (hy : v y ≤ 1) (h : RVCalc.rv v x = RVCalc.rv v y) :
    M7.vres v x hx = M7.vres v y hy := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [RVCalc.rv_zero] at h
    have hy0 : y = 0 := RVCalc.rv_eq_none_iff.1 h.symm
    subst hy0
    rfl
  · have hy0 : y ≠ 0 := by
      intro hc
      rw [hc, RVCalc.rv_zero] at h
      exact RVCalc.rv_ne_none hx0 h
    have hlt : v (x - y) < 1 := lt_of_lt_of_le ((rv_eq_iff hx0 hy0).1 h) hx
    have hz : M7.vres v (x - y) hlt.le = 0 := (M7.vres_eq_zero_iff v _ _).2 hlt
    rw [vres_sub v hx hy hlt.le] at hz
    exact sub_eq_zero.1 hz

private lemma rv_eq_of_vres_eq {v : Valuation Ω Γ₀} {x y : Ω}
    (hx : v x = 1) (hy : v y = 1) (h : M7.vres v x hx.le = M7.vres v y hy.le) :
    RVCalc.rv v x = RVCalc.rv v y := by
  have hx0 : x ≠ 0 := by intro h0; rw [h0, Valuation.map_zero] at hx; exact zero_ne_one hx
  have hy0 : y ≠ 0 := by intro h0; rw [h0, Valuation.map_zero] at hy; exact zero_ne_one hy
  have hsub : v (x - y) ≤ 1 := le_trans (v.map_sub x y) (max_le hx.le hy.le)
  have hz : M7.vres v (x - y) hsub = 0 := by
    rw [vres_sub v hx.le hy.le hsub, h, sub_self]
  have hlt : v (x - y) < 1 := (M7.vres_eq_zero_iff v _ _).1 hz
  exact (rv_eq_iff hx0 hy0).2 (by rwa [hx])

private lemma val_eq_one_of_vres_ne_zero {v : Valuation Ω Γ₀} {x : Ω}
    (hx : v x ≤ 1) (h : M7.vres v x hx ≠ 0) : v x = 1 := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact absurd ((M7.vres_eq_zero_iff v x hx).2 hlt) h
  · exact heq

/-- The image of a subfield `E ≤ Ω` in the residue field of `v`. -/
private def resSubfield (v : Valuation Ω Γ₀) (E : Subfield Ω) :
    Subfield (IsLocalRing.ResidueField v.valuationSubring) where
  carrier := {r | ∃ a ∈ E, ∃ ha : v a ≤ 1, M7.vres v a ha = r}
  zero_mem' := ⟨0, E.zero_mem, by simp, vres_zero v (by simp)⟩
  one_mem' := ⟨1, E.one_mem, by simp, M7.vres_one v (by simp)⟩
  add_mem' := by
    rintro _ _ ⟨a, haE, ha, rfl⟩ ⟨b, hbE, hb, rfl⟩
    have hab : v (a + b) ≤ 1 := le_trans (v.map_add a b) (max_le ha hb)
    exact ⟨a + b, E.add_mem haE hbE, hab, vres_add v ha hb hab⟩
  neg_mem' := by
    rintro _ ⟨a, haE, ha, rfl⟩
    have hna : v (-a) ≤ 1 := by rwa [Valuation.map_neg]
    exact ⟨-a, E.neg_mem haE, hna, vres_neg v ha hna⟩
  mul_mem' := by
    rintro _ _ ⟨a, haE, ha, rfl⟩ ⟨b, hbE, hb, rfl⟩
    have hab : v (a * b) ≤ 1 := by
      rw [map_mul]
      calc
        v a * v b ≤ 1 * 1 := mul_le_mul' ha hb
        _ = 1 := one_mul 1
    exact ⟨a * b, E.mul_mem haE hbE, hab, M7.vres_mul v ha hb hab⟩
  inv_mem' := by
    rintro r ⟨a, haE, ha, rfl⟩
    by_cases hr : M7.vres v a ha = 0
    · rw [hr, inv_zero]
      exact ⟨0, E.zero_mem, by simp, vres_zero v (by simp)⟩
    · have ha1 : v a = 1 := val_eq_one_of_vres_ne_zero ha hr
      have ha0 : a ≠ 0 := by intro h0; rw [h0, Valuation.map_zero] at ha1; exact zero_ne_one ha1
      have hainv : v a⁻¹ ≤ 1 := by rw [map_inv₀, ha1, inv_one]
      refine ⟨a⁻¹, E.inv_mem haE, hainv, ?_⟩
      have hmul : M7.vres v a ha * M7.vres v a⁻¹ hainv = 1 := by
        have h1le : v (a * a⁻¹) ≤ 1 := by rw [mul_inv_cancel₀ ha0]; simp
        rw [← M7.vres_mul v ha hainv h1le]
        have heq : M7.vres v (a * a⁻¹) h1le = M7.vres v 1 (by simp) := by
          congr 1
          exact mul_inv_cancel₀ ha0
        rw [heq, M7.vres_one]
      exact eq_inv_of_mul_eq_one_right hmul

/-! ### Simple subfield adjunction `E(u)` via quotients of polynomial evaluations -/

/-- The subfield `E(u)` generated by `E` and `u`, realized directly as quotients `p(u) / q(u)`
with `p, q ∈ E[X]` and `q(u) ≠ 0`. -/
private def evalQuotSubfield (E : Subfield Ω) (u : Ω) : Subfield Ω where
  carrier := {x | ∃ p q : Polynomial E, q.eval₂ E.subtype u ≠ 0 ∧
    x = p.eval₂ E.subtype u / q.eval₂ E.subtype u}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, ?_, ?_⟩
    · rw [Polynomial.eval₂_mul]
      exact mul_ne_zero hq₁ hq₂
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul]
      field_simp [hq₁, hq₂]
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    refine ⟨-p, q, hq, ?_⟩
    simp [neg_div]
  mul_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * p₂, q₁ * q₂, ?_, ?_⟩
    · rw [Polynomial.eval₂_mul]
      exact mul_ne_zero hq₁ hq₂
    · simp only [Polynomial.eval₂_mul]
      ring
  inv_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    by_cases hp : p.eval₂ E.subtype u = 0
    · refine ⟨0, 1, by simp, ?_⟩
      simp [hp]
    · refine ⟨q, p, hp, ?_⟩
      simp

private lemma le_evalQuotSubfield (E : Subfield Ω) (u : Ω) : E ≤ evalQuotSubfield E u := by
  intro a ha
  refine ⟨Polynomial.C ⟨a, ha⟩, 1, by simp, ?_⟩
  simp

private lemma mem_evalQuotSubfield_self (E : Subfield Ω) (u : Ω) : u ∈ evalQuotSubfield E u :=
  ⟨Polynomial.X, 1, by simp, by simp⟩

private lemma rvSubset_evalQuotSubfield_of_eval₂ {v : Valuation Ω Γ₀} {E M : Subfield Ω} {u : Ω}
    (h : ∀ p : Polynomial E, ∃ m ∈ M, RVCalc.rv v (p.eval₂ E.subtype u) = RVCalc.rv v m) :
    RvSubset v (evalQuotSubfield E u) M := by
  rintro x ⟨p, q, -, rfl⟩
  obtain ⟨m₁, hm₁, h₁⟩ := h p
  obtain ⟨m₂, hm₂, h₂⟩ := h q
  exact ⟨m₁ / m₂, M.div_mem hm₁ hm₂, rv_div_of_rv_eq h₁ h₂⟩

private lemma rvSubset_evalQuotSubfield_of_monic_root {v : Valuation Ω Γ₀} {E M : Subfield Ω}
    {u : Ω} {f : Polynomial E} (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (hfu : f.eval₂ E.subtype u = 0)
    (h : ∀ r : Polynomial E, r ≠ 0 → r.natDegree < f.natDegree →
      ∃ m ∈ M, RVCalc.rv v (r.eval₂ E.subtype u) = RVCalc.rv v m) :
    RvSubset v (evalQuotSubfield E u) M := by
  refine rvSubset_evalQuotSubfield_of_eval₂ fun p => ?_
  have hf1 : f ≠ 1 := by
    intro h1
    rw [h1, Polynomial.natDegree_one] at hdeg
    exact lt_irrefl 0 hdeg
  have hpeq : p.eval₂ E.subtype u = (p %ₘ f).eval₂ E.subtype u := by
    have hdiv := congrArg (Polynomial.eval₂ E.subtype u) (Polynomial.modByMonic_add_div p f)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hfu, zero_mul, add_zero] at hdiv
    exact hdiv.symm
  rw [hpeq]
  by_cases hr : p %ₘ f = 0
  · refine ⟨0, M.zero_mem, ?_⟩
    simp [hr]
  · exact h (p %ₘ f) hr (Polynomial.natDegree_modByMonic_lt p hf hf1)

/-! ### Root lifting over an algebraically closed valued field -/

private lemma one_le_multiset_prod {s : Multiset Γ₀} (h : ∀ a ∈ s, 1 ≤ a) : 1 ≤ s.prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons]
    exact one_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private lemma exists_root_of_eval_lt_one [IsAlgClosed Ω] (v : Valuation Ω Γ₀)
    {f : Polynomial Ω} (hf : f.Monic) {a₀ : Ω} (h : v (f.eval a₀) < 1) :
    ∃ b : Ω, f.IsRoot b ∧ v (a₀ - b) < 1 := by
  obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset.1 (IsAlgClosed.splits f)
  rw [hf.leadingCoeff, map_one, one_mul] at hm
  have hev : ∀ c : Ω, f.eval c = (m.map fun r => c - r).prod := by
    intro c
    rw [hm, Polynomial.eval_multiset_prod]
    simp [Multiset.map_map, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hex : ∃ r ∈ m, v (a₀ - r) < 1 := by
    by_contra hc
    have hc' : ∀ r ∈ m, 1 ≤ v (a₀ - r) := by
      intro r hr
      by_contra h1
      exact hc ⟨r, hr, not_le.1 h1⟩
    have h1 : 1 ≤ (m.map fun r => v (a₀ - r)).prod := by
      refine one_le_multiset_prod ?_
      intro a ha
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ha
      exact hc' r hr
    have h2 : v (f.eval a₀) = (m.map fun r => v (a₀ - r)).prod := by
      rw [hev a₀, map_multiset_prod]
      simp [Multiset.map_map]
    rw [h2] at h
    exact absurd h (not_lt.2 h1)
  obtain ⟨r, hr, hrv⟩ := hex
  refine ⟨r, ?_, hrv⟩
  rw [Polynomial.IsRoot.def, hev r]
  refine Multiset.prod_eq_zero_iff.2 ?_
  have := Multiset.mem_map_of_mem (f := fun r' => r - r') hr
  simpa using this

private lemma exists_root_rv_eq [IsAlgClosed Ω] (v : Valuation Ω Γ₀)
    {f : Polynomial Ω} (hf : f.Monic) {a₀ : Ω} (h : v (f.eval a₀) < 1) (hu : v a₀ = 1) :
    ∃ b : Ω, f.IsRoot b ∧ RVCalc.rv v b = RVCalc.rv v a₀ := by
  obtain ⟨b, hb, hbc⟩ := exists_root_of_eval_lt_one v hf h
  have ha₀ : a₀ ≠ 0 := by rintro rfl; rw [Valuation.map_zero] at hu; exact zero_ne_one hu
  have hbv : v (b - a₀) < 1 := by
    rwa [show b - a₀ = -(a₀ - b) by ring, Valuation.map_neg]
  have hb1 : v b = 1 := by
    have hsplit : b = (b - a₀) + a₀ := by ring
    rw [hsplit, Valuation.map_add_eq_of_lt_right v (by rw [hu]; exact hbv), hu]
  have hb0 : b ≠ 0 := by rintro rfl; rw [Valuation.map_zero] at hb1; exact zero_ne_one hb1
  refine ⟨b, hb, (rv_eq_iff hb0 ha₀).2 ?_⟩
  rwa [hb1]

private lemma nth_root_with_rv [IsAlgClosed Ω] (v : Valuation Ω Γ₀) {n : ℕ} (hn : 0 < n)
    {a c : Ω} (ha : a ≠ 0) (hc : c ≠ 0) (hclass : RVCalc.rv v (c ^ n) = RVCalc.rv v a) :
    ∃ d : Ω, d ^ n = a ∧ RVCalc.rv v d = RVCalc.rv v c := by
  have hcn : c ^ n ≠ 0 := pow_ne_zero _ hc
  have hvc : v (c ^ n) ≠ 0 := mt v.zero_iff.1 hcn
  have hclose : v (c ^ n - a) < v (c ^ n) := (rv_eq_iff hcn ha).1 hclass
  have hsmall : v (1 - a / c ^ n) < 1 := by
    have he : 1 - a / c ^ n = (c ^ n - a) / c ^ n := by
      field_simp [hcn]
    rw [he, map_div₀, div_lt_one₀ (zero_lt_iff.2 hvc)]
    exact hclose
  let p : Polynomial Ω := Polynomial.X ^ n - Polynomial.C (a / c ^ n)
  have hp : p.Monic := Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt hn)
  have heval : v (p.eval 1) < 1 := by simpa [p] using hsmall
  obtain ⟨b, hb, hbrv⟩ := exists_root_rv_eq v hp heval (Valuation.map_one v)
  have hbn : b ^ n = a / c ^ n := by
    apply sub_eq_zero.1
    simpa [Polynomial.IsRoot.def, p] using hb
  refine ⟨c * b, ?_, ?_⟩
  · rw [mul_pow, hbn, mul_div_cancel₀ _ hcn]
  · rw [rv_mul_all, hbrv, ← rv_mul_all, mul_one]

/-! ### Unified polynomial RV calculations for the four extension types -/

/-- Residue-based polynomial evaluation: if after normalizing a nonzero polynomial `r ∈ E[X]` by a
coefficient of maximal value, the reduced residue polynomial does not vanish at `vres u`, then
`rv(r(u)) ∈ rv(M)`. -/
private lemma rv_eval₂_mem_of_vres_ne_zero {v : Valuation Ω Γ₀} {E M : Subfield Ω}
    (hEM : RvSubset v E M) {w u : Ω} (hwM : w ∈ M) (hw : v w = 1) (hu : v u = 1)
    (hres_eq : M7.vres v u hu.le = M7.vres v w hw.le)
    {r : Polynomial E} (hr : r ≠ 0)
    (hne : ∀ (c : ℕ → E) (hc : ∀ i ∈ r.support, v (c i : Ω) ≤ 1),
      (∃ j ∈ r.support, v (c j : Ω) = 1) →
      (∑ i ∈ r.support.attach,
        M7.vres v (c i.1 : Ω) (hc i.1 i.2) * (M7.vres v u hu.le) ^ i.1) ≠ 0) :
    ∃ m ∈ M, RVCalc.rv v (r.eval₂ E.subtype u) = RVCalc.rv v m := by
  classical
  have hsupp : r.support.Nonempty := Polynomial.support_nonempty.2 hr
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image r.support (fun i => v (r.coeff i : Ω)) hsupp
  have haj0 : r.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
  have hajΩ : (r.coeff j : Ω) ≠ 0 := by exact_mod_cast haj0
  have hvaj_pos : 0 < v (r.coeff j : Ω) := zero_lt_iff.2 (mt v.zero_iff.1 hajΩ)
  let c : ℕ → E := fun i => r.coeff i / r.coeff j
  have hc : ∀ i ∈ r.support, v (c i : Ω) ≤ 1 := by
    intro i hi
    change v ((r.coeff i : Ω) / (r.coeff j : Ω)) ≤ 1
    rw [map_div₀, div_le_one₀ hvaj_pos]
    exact hmax i hi
  have hcj : v (c j : Ω) = 1 := by
    change v ((r.coeff j : Ω) / (r.coeff j : Ω)) = 1
    rw [div_self hajΩ, Valuation.map_one]
  let S : Ω := ∑ i ∈ r.support, (c i : Ω) * u ^ i
  have hfact : r.eval₂ E.subtype u = (r.coeff j : Ω) * S := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (r.coeff i : Ω) * u ^ i =
      (r.coeff j : Ω) * (((r.coeff i : Ω) / (r.coeff j : Ω)) * u ^ i)
    field_simp [hajΩ]
  have htermS : ∀ i ∈ r.support, v ((c i : Ω) * u ^ i) ≤ 1 := fun i hi => by
    rw [map_mul, map_pow, hu, one_pow, mul_one]
    exact hc i hi
  have hS_le : v S ≤ 1 := M7.val_sum_le_one v r.support htermS
  have hS_res : M7.vres v S hS_le =
      ∑ i ∈ r.support.attach,
        M7.vres v (c i.1 : Ω) (hc i.1 i.2) * (M7.vres v u hu.le) ^ i.1 := by
    rw [vres_finset_sum v r.support htermS hS_le]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [M7.vres_mul v (hc i.1 i.2) (M7.val_pow_le_one v hu.le i.1) (htermS i.1 i.2),
      M7.vres_pow v hu.le i.1 (M7.val_pow_le_one v hu.le i.1)]
  have hS_res_ne : M7.vres v S hS_le ≠ 0 := by
    rw [hS_res]
    exact hne c hc ⟨j, hj, hcj⟩
  have hS1 : v S = 1 := val_eq_one_of_vres_ne_zero hS_le hS_res_ne
  -- Lift each `c i ∈ E` to `b i ∈ M` with the same `rv`, hence the same residue
  have hlift : ∀ i : ℕ, ∃ m ∈ M, RVCalc.rv v (c i : Ω) = RVCalc.rv v m :=
    fun i => hEM (c i : Ω) (c i).property
  choose b hbM hbrv using hlift
  have hb_le : ∀ i ∈ r.support, v (b i) ≤ 1 := fun i hi => by
    rw [← val_eq_of_rv_eq (hbrv i)]
    exact hc i hi
  let z : Ω := ∑ i ∈ r.support, b i * w ^ i
  have hzM : z ∈ M := M.sum_mem fun i _ => M.mul_mem (hbM i) (M.pow_mem hwM i)
  have htermZ : ∀ i ∈ r.support, v (b i * w ^ i) ≤ 1 := fun i hi => by
    rw [map_mul, map_pow, hw, one_pow, mul_one]
    exact hb_le i hi
  have hz_le : v z ≤ 1 := M7.val_sum_le_one v r.support htermZ
  have hz_res : M7.vres v z hz_le = M7.vres v S hS_le := by
    rw [vres_finset_sum v r.support htermZ hz_le, hS_res]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [M7.vres_mul v (hb_le i.1 i.2) (M7.val_pow_le_one v hw.le i.1) (htermZ i.1 i.2),
      M7.vres_pow v hw.le i.1 (M7.val_pow_le_one v hw.le i.1),
      vres_eq_of_rv_eq (hb_le i.1 i.2) (hc i.1 i.2) (hbrv i.1).symm,
      hres_eq]
  have hz1 : v z = 1 := val_eq_one_of_vres_ne_zero hz_le (by rw [hz_res]; exact hS_res_ne)
  have hSz : RVCalc.rv v S = RVCalc.rv v z :=
    rv_eq_of_vres_eq hS1 hz1 hz_res.symm
  obtain ⟨mj, hmjM, hmjrv⟩ := hEM (r.coeff j : Ω) (r.coeff j).property
  refine ⟨mj * z, M.mul_mem hmjM hzM, ?_⟩
  rw [hfact]
  exact rv_mul_of_rv_eq hmjrv hSz

/-- Value-based polynomial evaluation: if the nonzero terms of `r(u)` have pairwise distinct
valuations and `rv(u) = rv(y)` with `y ∈ M`, then `rv(r(u)) ∈ rv(M)`. -/
private lemma rv_eval₂_mem_of_distinct_vals {v : Valuation Ω Γ₀} {E M : Subfield Ω}
    (hEM : RvSubset v E M) {y u : Ω} (hyM : y ∈ M) (hy0 : y ≠ 0)
    (hru : RVCalc.rv v u = RVCalc.rv v y)
    {r : Polynomial E}
    (hdist : ∀ i ∈ r.support, ∀ j ∈ r.support, i ≠ j →
      v ((r.coeff i : Ω) * u ^ i) ≠ v ((r.coeff j : Ω) * u ^ j)) :
    ∃ m ∈ M, RVCalc.rv v (r.eval₂ E.subtype u) = RVCalc.rv v m := by
  classical
  by_cases hr : r = 0
  · refine ⟨0, M.zero_mem, ?_⟩
    simp [hr]
  · have hsupp : r.support.Nonempty := Polynomial.support_nonempty.2 hr
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, RVCalc.rv_zero] at hru
      exact RVCalc.rv_ne_none hy0 hru.symm
    let t : ℕ → Ω := fun i => (r.coeff i : Ω) * u ^ i
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image r.support (fun i => v (t i)) hsupp
    have htj0 : t j ≠ 0 := by
      have hc0 : (r.coeff j : Ω) ≠ 0 := by exact_mod_cast Polynomial.mem_support_iff.1 hj
      exact mul_ne_zero hc0 (pow_ne_zero j hu0)
    have hvtj0 : v (t j) ≠ 0 := mt v.zero_iff.1 htj0
    have hlt : ∀ i ∈ r.support \ {j}, v (t i) < v (t j) := by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      exact lt_of_le_of_ne (hmax i hi.1) (hdist i hi.1 j hj hi.2)
    have hsum : RVCalc.rv v (r.eval₂ E.subtype u) = RVCalc.rv v (t j) := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      exact rv_sum_eq_of_lt hj hvtj0 hlt
    obtain ⟨m₀, hm₀M, hm₀rv⟩ := hEM (r.coeff j : Ω) (r.coeff j).property
    refine ⟨m₀ * y ^ j, M.mul_mem hm₀M (M.pow_mem hyM j), ?_⟩
    rw [hsum]
    exact rv_mul_of_rv_eq hm₀rv (rv_pow_of_rv_eq hru j)

/-! ### Step 3(a): Elements of `M` whose value lies in `Γ_E` have their `rv` in `rv(E)` -/

private lemma exists_rv_eq_of_val_eq [IsAlgClosed Ω] {v : Valuation Ω Γ₀} {E M : Subfield Ω}
    (hEM : RvSubset v E M)
    (hmax : ∀ E' : Subfield Ω, E ≤ E' → RvSubset v E' M → E' ≤ E)
    {y : Ω} (hyM : y ∈ M) (hy0 : y ≠ 0) (hval : ∃ a ∈ E, v y = v a) :
    ∃ x ∈ E, RVCalc.rv v x = RVCalc.rv v y := by
  classical
  obtain ⟨a, haE, hva⟩ := hval
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hva
    exact hy0 (v.zero_iff.1 hva)
  obtain ⟨m, hmM, ham⟩ := hEM a haE
  have hvm : v m = v y := (val_eq_of_rv_eq ham).symm.trans hva.symm
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hvm
    exact hy0 (v.zero_iff.1 hvm.symm)
  let w : Ω := y / m
  have hwM : w ∈ M := M.div_mem hyM hmM
  have hw1 : v w = 1 := by
    change v (y / m) = 1
    rw [map_div₀, hvm, div_self (mt v.zero_iff.1 hy0)]
  let kE := resSubfield v E
  let ε : IsLocalRing.ResidueField v.valuationSubring := M7.vres v w hw1.le
  -- Helper: if `u ∈ E` has `rv u = rv w`, then `a * u ∈ E` has `rv (a * u) = rv y`
  have finish : ∀ u ∈ E, RVCalc.rv v u = RVCalc.rv v w →
      ∃ x ∈ E, RVCalc.rv v x = RVCalc.rv v y := by
    intro u huE huw
    refine ⟨a * u, E.mul_mem haE huE, ?_⟩
    calc
      RVCalc.rv v (a * u) = RVCalc.rv v (m * w) := rv_mul_of_rv_eq ham huw
      _ = RVCalc.rv v y := by rw [show m * w = y by simp [w, mul_div_cancel₀ _ hm0]]
  by_cases hε_mem : ε ∈ kE
  · obtain ⟨z, hzE, hzle, hzres⟩ := hε_mem
    have hz1 : v z = 1 := val_eq_one_of_vres_ne_zero hzle (by
      rw [hzres]
      intro h0
      exact lt_irrefl 1 (hw1 ▸ (M7.vres_eq_zero_iff v w hw1.le).1 h0))
    exact finish z hzE (rv_eq_of_vres_eq hz1 hw1 hzres)
  · by_cases hε_int : IsIntegral kE ε
    · -- Algebraic residue case: lift `minpoly kE ε` to a monic integral polynomial `f ∈ E[X]`
      let q : Polynomial kE := minpoly kE ε
      have hq_monic : q.Monic := minpoly.monic hε_int
      have hq_pos : 0 < q.natDegree := minpoly.natDegree_pos hε_int
      let d : ℕ := q.natDegree
      have hlift_coeff : ∀ i : ℕ, ∃ b ∈ E, ∃ hb : v b ≤ 1,
          M7.vres v b hb = (q.coeff i : IsLocalRing.ResidueField v.valuationSubring) :=
        fun i => (q.coeff i).property
      choose lc hlcE hlcle hlcres using hlift_coeff
      let f : Polynomial E :=
        Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.monomial i ⟨lc i, hlcE i⟩
      have hf_coeff_lt : ∀ i < d, f.coeff i = ⟨lc i, hlcE i⟩ := by
        intro i hi
        simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, ne_of_lt hi, ↓reduceIte,
          zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hbi; simp [hbi]
        · intro hi'; exact absurd (Finset.mem_range.2 hi) hi'
      have hf_coeff_eq : f.coeff d = 1 := by
        simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte,
          Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        have hzero : ∑ i ∈ Finset.range d, (if i = d then (⟨lc i, hlcE i⟩ : E) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          simp [ne_of_lt (Finset.mem_range.1 hi)]
        rw [hzero, add_zero]
      have hf_coeff_gt : ∀ i, d < i → f.coeff i = 0 := by
        intro i hi
        simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, ne_of_gt hi, ↓reduceIte,
          zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun b hb => ?_
        simp [ne_of_lt (lt_trans (Finset.mem_range.1 hb) hi)]
      have hf_deg : f.natDegree = d := by
        refine le_antisymm ?_ ?_
        · exact Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => hf_coeff_gt i hi
        · exact Polynomial.le_natDegree_of_ne_zero (by rw [hf_coeff_eq]; exact one_ne_zero)
      have hf_monic : f.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg, hf_coeff_eq]
      have hf_le : ∀ i : ℕ, v (f.coeff i : Ω) ≤ 1 := by
        intro i
        rcases lt_trichotomy i d with hlt | rfl | hgt
        · rw [hf_coeff_lt i hlt]; exact hlcle i
        · rw [hf_coeff_eq]; simp
        · rw [hf_coeff_gt i hgt]; simp
      have hf_res : ∀ i : ℕ,
          M7.vres v (f.coeff i : Ω) (hf_le i) =
            (q.coeff i : IsLocalRing.ResidueField v.valuationSubring) := by
        intro i
        rcases lt_trichotomy i d with hlt | rfl | hgt
        · simp_rw [hf_coeff_lt i hlt]
          exact hlcres i
        · have hqlead : q.coeff d = 1 := hq_monic.coeff_natDegree
          simp_rw [hf_coeff_eq, hqlead]
          exact M7.vres_one v _
        · have hq0 : q.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
          simp_rw [hf_coeff_gt i hgt, hq0]
          exact vres_zero v _
      -- Evaluate `f` at `w`: residue is `aeval ε q = 0`, so `v (f(w)) < 1`
      have hfw_le : v ((f.map E.subtype).eval w) ≤ 1 := by
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, hf_deg]
        refine M7.val_sum_le_one v (Finset.range (d + 1)) fun i _ => ?_
        rw [map_mul, map_pow, hw1, one_pow, mul_one]
        exact hf_le i
      have hfw_res : M7.vres v ((f.map E.subtype).eval w) hfw_le = 0 := by
        have hev : (f.map E.subtype).eval w =
            ∑ i ∈ Finset.range (d + 1), (f.coeff i : Ω) * w ^ i := by
          rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, hf_deg]
          rfl
        have hterm : ∀ i ∈ Finset.range (d + 1), v ((f.coeff i : Ω) * w ^ i) ≤ 1 := fun i _ => by
          rw [map_mul, map_pow, hw1, one_pow, mul_one]
          exact hf_le i
        have hle' : v (∑ i ∈ Finset.range (d + 1), (f.coeff i : Ω) * w ^ i) ≤ 1 := by
          rwa [← hev]
        have hstep : M7.vres v ((f.map E.subtype).eval w) hfw_le =
            M7.vres v (∑ i ∈ Finset.range (d + 1), (f.coeff i : Ω) * w ^ i) hle' := by
          congr 1
        rw [hstep, vres_finset_sum v (Finset.range (d + 1)) hterm hle']
        have hsum_eq :
            (∑ i ∈ (Finset.range (d + 1)).attach,
              M7.vres v ((f.coeff i.1 : Ω) * w ^ i.1) (hterm i.1 i.2)) =
            ∑ i ∈ Finset.range (d + 1),
              (q.coeff i : IsLocalRing.ResidueField v.valuationSubring) * ε ^ i := by
          trans (∑ i ∈ (Finset.range (d + 1)).attach,
            (q.coeff i.1 : IsLocalRing.ResidueField v.valuationSubring) * ε ^ i.1)
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [M7.vres_mul v (hf_le i.1) (M7.val_pow_le_one v hw1.le i.1) (hterm i.1 i.2),
              M7.vres_pow v hw1.le i.1 (M7.val_pow_le_one v hw1.le i.1),
              hf_res i.1]
          · exact Finset.sum_attach (Finset.range (d + 1))
              (fun i => (q.coeff i : IsLocalRing.ResidueField v.valuationSubring) * ε ^ i)
        rw [hsum_eq]
        have haev : Polynomial.aeval ε q =
            ∑ i ∈ Finset.range (d + 1),
              (q.coeff i : IsLocalRing.ResidueField v.valuationSubring) * ε ^ i := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          rfl
        rw [← haev]
        exact minpoly.aeval kE ε
      have hfw_lt : v ((f.map E.subtype).eval w) < 1 :=
        (M7.vres_eq_zero_iff v _ hfw_le).1 hfw_res
      -- Lift the root `w` mod `𝔪` to a genuine root `u ∈ Ω` of `f` with `rv u = rv w`
      obtain ⟨u, huroot, hurv⟩ := exists_root_rv_eq v (hf_monic.map E.subtype) hfw_lt hw1
      have hu1 : v u = 1 := (val_eq_of_rv_eq hurv).trans hw1
      have hfu : f.eval₂ E.subtype u = 0 := by
        simpa [Polynomial.IsRoot.def, Polynomial.eval_map] using huroot
      have hures : M7.vres v u hu1.le = M7.vres v w hw1.le :=
        vres_eq_of_rv_eq hu1.le hw1.le hurv
      -- Show `RvSubset v (evalQuotSubfield E u) M`
      have hsub : RvSubset v (evalQuotSubfield E u) M := by
        refine rvSubset_evalQuotSubfield_of_monic_root hf_monic (by rw [hf_deg]; exact hq_pos)
          hfu fun r hr hrl => ?_
        refine rv_eval₂_mem_of_vres_ne_zero hEM hwM hw1 hu1 hures hr fun c hc ⟨j, hj, hcj⟩ hsum0 => ?_
        -- Build `g ∈ kE[X]` of degree `< d` whose evaluation at `ε` is 0
        let g : Polynomial kE := ∑ i ∈ r.support.attach,
          Polynomial.monomial i.1 ⟨M7.vres v (c i.1 : Ω) (hc i.1 i.2),
            ⟨(c i.1 : Ω), (c i.1).property, hc i.1 i.2, rfl⟩⟩
        have hg_coeff : ∀ i : ℕ, (g.coeff i : IsLocalRing.ResidueField v.valuationSubring) =
            if hi : i ∈ r.support then M7.vres v (c i : Ω) (hc i hi) else 0 := by
          intro i
          simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
          by_cases hi : i ∈ r.support
          · rw [dite_eq_left hi]
            have h1 : ∑ x ∈ r.support.attach,
                (if x.1 = i then (⟨M7.vres v (c x.1 : Ω) (hc x.1 x.2),
                  ⟨(c x.1 : Ω), (c x.1).property, hc x.1 x.2, rfl⟩⟩ : kE) else 0) =
                ⟨M7.vres v (c i : Ω) (hc i hi),
                  ⟨(c i : Ω), (c i).property, hc i hi, rfl⟩⟩ := by
              rw [Finset.sum_eq_single ⟨i, hi⟩]
              · simp
              · intro x _ hxi
                have hne : x.1 ≠ i := fun h => hxi (Subtype.ext h)
                simp [hne]
              · intro h; exact absurd (Finset.mem_attach _ _) h
            rw [h1]
          · rw [dite_eq_right hi]
            have h1 : ∑ x ∈ r.support.attach,
                (if x.1 = i then (⟨M7.vres v (c x.1 : Ω) (hc x.1 x.2),
                  ⟨(c x.1 : Ω), (c x.1).property, hc x.1 x.2, rfl⟩⟩ : kE) else 0) = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              have hne : x.1 ≠ i := fun h => hi (h ▸ x.2)
              simp [hne]
            rw [h1]
            rfl
        have hg_ne : g ≠ 0 := by
          intro hg0
          have hgj := hg_coeff j
          rw [hg0, Polynomial.coeff_zero, dite_eq_left hj] at hgj
          have h0 : M7.vres v (c j : Ω) (hc j hj) = 0 := hgj.symm
          have hlt := (M7.vres_eq_zero_iff v _ (hc j hj)).1 h0
          rw [hcj] at hlt
          exact lt_irrefl 1 hlt
        have hg_deg : g.natDegree < d := by
          have hle : g.natDegree ≤ r.natDegree := by
            refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
            apply Subtype.ext
            rw [hg_coeff i]
            have hni : i ∉ r.support := fun h =>
              not_lt.2 (Polynomial.le_natDegree_of_mem_supp i h) hi
            rw [dite_eq_right hni]
            rfl
          exact lt_of_le_of_lt hle (hf_deg ▸ hrl)
        have hg_aeval : Polynomial.aeval ε g = 0 := by
          simp only [g, map_sum, Polynomial.aeval_monomial]
          change ∑ x ∈ r.support.attach,
              M7.vres v (c x.1 : Ω) (hc x.1 x.2) * M7.vres v w hw1.le ^ x.1 = 0
          rw [← hures]
          exact hsum0
        have hdvd : q ∣ g := minpoly.dvd kE ε hg_aeval
        have hle_deg : d ≤ g.natDegree := Polynomial.natDegree_le_of_dvd hdvd hg_ne
        exact not_lt.2 hle_deg hg_deg
      have huE : u ∈ E := hmax (evalQuotSubfield E u) (le_evalQuotSubfield E u) hsub
        (mem_evalQuotSubfield_self E u)
      exact finish u huE hurv
    · -- Transcendental residue case: adjoin `w` directly
      have hsub : RvSubset v (evalQuotSubfield E w) M := by
        refine rvSubset_evalQuotSubfield_of_eval₂ fun p => ?_
        by_cases hp : p = 0
        · refine ⟨0, M.zero_mem, ?_⟩
          simp [hp]
        · refine rv_eval₂_mem_of_vres_ne_zero hEM hwM hw1 hw1 rfl hp fun c hc ⟨j, hj, hcj⟩ hsum0 => ?_
          let g : Polynomial kE := ∑ i ∈ p.support.attach,
            Polynomial.monomial i.1 ⟨M7.vres v (c i.1 : Ω) (hc i.1 i.2),
              ⟨(c i.1 : Ω), (c i.1).property, hc i.1 i.2, rfl⟩⟩
          have hg_ne : g ≠ 0 := by
            intro hg0
            have hgj : (g.coeff j : IsLocalRing.ResidueField v.valuationSubring) =
                M7.vres v (c j : Ω) (hc j hj) := by
              simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
              have h1 : ∑ x ∈ p.support.attach,
                  (if x.1 = j then (⟨M7.vres v (c x.1 : Ω) (hc x.1 x.2),
                    ⟨(c x.1 : Ω), (c x.1).property, hc x.1 x.2, rfl⟩⟩ : kE) else 0) =
                  ⟨M7.vres v (c j : Ω) (hc j hj),
                    ⟨(c j : Ω), (c j).property, hc j hj, rfl⟩⟩ := by
                rw [Finset.sum_eq_single ⟨j, hj⟩]
                · simp
                · intro x _ hxj
                  have hne : x.1 ≠ j := fun h => hxj (Subtype.ext h)
                  simp [hne]
                · intro h; exact absurd (Finset.mem_attach _ _) h
              rw [h1]
            rw [hg0, Polynomial.coeff_zero] at hgj
            have hlt := (M7.vres_eq_zero_iff v _ (hc j hj)).1 hgj.symm
            rw [hcj] at hlt
            exact lt_irrefl 1 hlt
          have hg_aeval : Polynomial.aeval ε g = 0 := by
            simp only [g, map_sum, Polynomial.aeval_monomial]
            exact hsum0
          -- Since `kE` is a field and `g ≠ 0` kills `ε`, `ε` is integral over `kE`
          have hlc0 : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hg_ne
          refine hε_int ⟨g * Polynomial.C g.leadingCoeff⁻¹, ?_, ?_⟩
          · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              mul_inv_cancel₀ hlc0]
          · rw [Polynomial.eval₂_mul]
            change Polynomial.aeval ε g * _ = 0
            rw [hg_aeval, zero_mul]
      have hwE : w ∈ E := hmax (evalQuotSubfield E w) (le_evalQuotSubfield E w) hsub
        (mem_evalQuotSubfield_self E w)
      exact finish w hwE rfl

/-! ### Step 3(b) and 3(c): Every element of `M` has its `rv` in `rv(E)` -/

private lemma exists_rv_eq_of_maximal [IsAlgClosed Ω] {v : Valuation Ω Γ₀} {E M : Subfield Ω}
    (hEM : RvSubset v E M)
    (hmax : ∀ E' : Subfield Ω, E ≤ E' → RvSubset v E' M → E' ≤ E)
    {y : Ω} (hyM : y ∈ M) :
    ∃ x ∈ E, RVCalc.rv v x = RVCalc.rv v y := by
  classical
  by_cases hy0 : y = 0
  · exact ⟨0, E.zero_mem, by simp [hy0]⟩
  have hvy0 : v y ≠ 0 := mt v.zero_iff.1 hy0
  -- Helper: equal values `v (a * u^i) = v (b * u^j)` with `i < j` give `v(y^(j-i)) ∈ Γ_E`
  have val_pow_diff_mem : ∀ {u : Ω}, v u = v y → ∀ {a b : E}, a ≠ 0 → b ≠ 0 →
      ∀ {i j : ℕ}, i < j → v ((a : Ω) * u ^ i) = v ((b : Ω) * u ^ j) →
      ∃ e ∈ E, v (y ^ (j - i)) = v e := by
    intro u huv a b ha hb i j hij heq
    have haΩ : (a : Ω) ≠ 0 := by exact_mod_cast ha
    have hbΩ : (b : Ω) ≠ 0 := by exact_mod_cast hb
    have hvb0 : v (b : Ω) ≠ 0 := mt v.zero_iff.1 hbΩ
    have hvyi0 : v y ^ i ≠ 0 := pow_ne_zero i hvy0
    rw [map_mul, map_mul, map_pow, map_pow, huv] at heq
    have hsplit : v y ^ j = v y ^ i * v y ^ (j - i) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hij)]
    rw [hsplit] at heq
    have hcancel : v (a : Ω) = v (b : Ω) * v y ^ (j - i) := by
      apply mul_right_cancel₀ hvyi0
      calc
        v (a : Ω) * v y ^ i = v (b : Ω) * (v y ^ i * v y ^ (j - i)) := heq
        _ = v (b : Ω) * v y ^ (j - i) * v y ^ i := by ac_rfl
    refine ⟨(a : Ω) / (b : Ω), E.div_mem a.property b.property, ?_⟩
    rw [map_div₀, map_pow, hcancel, mul_div_cancel_left₀ _ hvb0]
  by_cases hpow : ∃ n : ℕ, 0 < n ∧ ∃ a ∈ E, v (y ^ n) = v a
  · -- Step 3(c): take minimal positive `n` with `v(y^n) ∈ Γ_E`
    let n : ℕ := Nat.find hpow
    have hn_spec : 0 < n ∧ ∃ a ∈ E, v (y ^ n) = v a := Nat.find_spec hpow
    have hn_pos : 0 < n := hn_spec.1
    have hn_min : ∀ k < n, ¬ (0 < k ∧ ∃ a ∈ E, v (y ^ k) = v a) :=
      fun k hk => Nat.find_min hpow hk
    -- Apply Step 3(a) to `y ^ n ∈ M`
    obtain ⟨c, hcE, hcrv⟩ := exists_rv_eq_of_val_eq hEM hmax (M.pow_mem hyM n)
      (pow_ne_zero n hy0) hn_spec.2
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, RVCalc.rv_zero] at hcrv
      exact RVCalc.rv_ne_none (pow_ne_zero n hy0) hcrv.symm
    -- Lift to an `n`-th root `u` of `c` with `rv u = rv y`
    obtain ⟨u, hun, hurv⟩ := nth_root_with_rv v hn_pos hc0 hy0 hcrv.symm
    have huv : v u = v y := val_eq_of_rv_eq hurv
    let f : Polynomial E := Polynomial.X ^ n - Polynomial.C ⟨c, hcE⟩
    have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt hn_pos)
    have hf_deg : f.natDegree = n := Polynomial.natDegree_X_pow_sub_C
    have hfu : f.eval₂ E.subtype u = 0 := by
      simp [f, hun]
    have hsub : RvSubset v (evalQuotSubfield E u) M := by
      refine rvSubset_evalQuotSubfield_of_monic_root hf_monic (by rw [hf_deg]; exact hn_pos)
        hfu fun r _ hrl => ?_
      refine rv_eval₂_mem_of_distinct_vals hEM hyM hy0 hurv fun i hi j hj hij heq => ?_
      have hi_lt : i < n := lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i hi) (hf_deg ▸ hrl)
      have hj_lt : j < n := lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp j hj) (hf_deg ▸ hrl)
      have hci : r.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
      have hcj : r.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hn_min (j - i) (Nat.sub_lt_of_lt hj_lt)
          ⟨Nat.sub_pos_of_lt hlt, val_pow_diff_mem huv hci hcj hlt heq⟩
      · exact hn_min (i - j) (Nat.sub_lt_of_lt hi_lt)
          ⟨Nat.sub_pos_of_lt hgt, val_pow_diff_mem huv hcj hci hgt heq.symm⟩
    have huE : u ∈ E := hmax (evalQuotSubfield E u) (le_evalQuotSubfield E u) hsub
      (mem_evalQuotSubfield_self E u)
    exact ⟨u, huE, hurv⟩
  · -- Step 3(b): no positive power of `v y` lies in `Γ_E`; adjoin `y` directly
    have hsub : RvSubset v (evalQuotSubfield E y) M := by
      refine rvSubset_evalQuotSubfield_of_eval₂ fun p => ?_
      refine rv_eval₂_mem_of_distinct_vals hEM hyM hy0 rfl fun i hi j hj hij heq => ?_
      have hci : p.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
      have hcj : p.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hpow ⟨j - i, Nat.sub_pos_of_lt hlt, val_pow_diff_mem rfl hci hcj hlt heq⟩
      · exact hpow ⟨i - j, Nat.sub_pos_of_lt hgt, val_pow_diff_mem rfl hcj hci hgt heq.symm⟩
    have hyE : y ∈ E := hmax (evalQuotSubfield E y) (le_evalQuotSubfield E y) hsub
      (mem_evalQuotSubfield_self E y)
    exact ⟨y, hyE, rfl⟩

/-! ### Step 1 & Step 2: Chain upper bounds and henselianity of maximal subfields -/

/-- The union of a nonempty chain of subfields is a subfield. -/
private def chainSup (c : Set (Subfield Ω)) (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    Subfield Ω where
  carrier := ⋃ E ∈ c, (E : Set Ω)
  zero_mem' := by
    obtain ⟨E, hEc⟩ := hne
    exact Set.mem_biUnion hEc E.zero_mem
  one_mem' := by
    obtain ⟨E, hEc⟩ := hne
    exact Set.mem_biUnion hEc E.one_mem
  add_mem' := by
    intro x y hx hy
    obtain ⟨E₁, hE₁, hx₁⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨E₂, hE₂, hy₂⟩ := Set.mem_iUnion₂.1 hy
    rcases hc.total hE₁ hE₂ with hle | hle
    · exact Set.mem_biUnion hE₂ (E₂.add_mem (hle hx₁) hy₂)
    · exact Set.mem_biUnion hE₁ (E₁.add_mem hx₁ (hle hy₂))
  neg_mem' := by
    intro x hx
    obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_biUnion hE (E.neg_mem hxE)
  mul_mem' := by
    intro x y hx hy
    obtain ⟨E₁, hE₁, hx₁⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨E₂, hE₂, hy₂⟩ := Set.mem_iUnion₂.1 hy
    rcases hc.total hE₁ hE₂ with hle | hle
    · exact Set.mem_biUnion hE₂ (E₂.mul_mem (hle hx₁) hy₂)
    · exact Set.mem_biUnion hE₁ (E₁.mul_mem hx₁ (hle hy₂))
  inv_mem' := by
    intro x hx
    obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_biUnion hE (E.inv_mem hxE)

private lemma henselian_of_maximal {v : Valuation Ω Γ₀} (hH : HasHenselianImmediateExtensions v)
    {E M : Subfield Ω} (hEM : RvSubset v E M)
    (hmax : ∀ E' : Subfield Ω, E ≤ E' → RvSubset v E' M → E' ≤ E) :
    HenselianLocalRing (v.comap E.subtype).valuationSubring := by
  obtain ⟨E', hEE', hhens, hval, hresE⟩ := hH E
  have hE'M : RvSubset v E' M := by
    intro x hxE'
    by_cases hx0 : x = 0
    · exact ⟨0, M.zero_mem, by simp [hx0]⟩
    · obtain ⟨y, hyE, hxy⟩ := hval x hxE' hx0
      have hy0 : y ≠ 0 := by
        intro h0
        rw [h0, Valuation.map_zero] at hxy
        exact hx0 (v.zero_iff.1 hxy)
      have hxyE' : x / y ∈ E' := E'.div_mem hxE' (hEE' hyE)
      have hvxy : v (x / y) ≤ 1 := by
        rw [map_div₀, hxy, div_self (mt v.zero_iff.1 hy0)]
      obtain ⟨w, hwE, hvw⟩ := hresE (x / y) hxyE' hvxy
      have hw1 : v w = 1 := by
        have h1 : v (x / y) = 1 := by
          rw [map_div₀, hxy, div_self (mt v.zero_iff.1 hy0)]
        have hlt : v (w - x / y) < v (x / y) := by
          rw [h1, show w - x / y = -(x / y - w) by ring, Valuation.map_neg]
          exact hvw
        rw [Valuation.map_eq_of_sub_lt v hlt, h1]
      have hw0 : w ≠ 0 := by intro h0; rw [h0, Valuation.map_zero] at hw1; exact zero_ne_one hw1
      have hxz : RVCalc.rv v x = RVCalc.rv v (y * w) := by
        refine (rv_eq_iff hx0 (mul_ne_zero hy0 hw0)).2 ?_
        have heq : x - y * w = y * (x / y - w) := by
          rw [mul_sub, mul_div_cancel₀ x hy0]
        rw [heq, map_mul, hxy]
        have hvypos : 0 < v y := zero_lt_iff.2 (mt v.zero_iff.1 hy0)
        calc
          v y * v (x / y - w) < v y * 1 := mul_lt_mul_of_pos_left hvw hvypos
          _ = v y := mul_one _
      obtain ⟨m, hmM, hmr⟩ := hEM (y * w) (E.mul_mem hyE hwE)
      exact ⟨m, hmM, hxz.trans hmr⟩
  have hEq : E' = E := le_antisymm (hmax E' hEE' hE'M) hEE'
  rwa [hEq] at hhens

end Helpers

/-- **Henselian subfields with a prescribed `RV`.** Let `Ω` be an algebraically closed field with a
valuation `v` of residue characteristic `0` (every positive integer is a unit), in which every
subfield has a henselian immediate extension. If `M` and `E₀` are subfields of `Ω` with
`rv(E₀) ⊆ rv(M)`, then there is a henselian subfield `K ⊇ E₀` with `rv(K) = rv(M)`. -/
theorem exists_henselian_rv_eq [IsAlgClosed Ω] (v : Valuation Ω Γ₀)
    (hres : ∀ n : ℕ, n ≠ 0 → v (n : Ω) = 1)
    (hH : HasHenselianImmediateExtensions v)
    (M E₀ : Subfield Ω) (hE₀ : ∀ x ∈ E₀, ∃ y ∈ M, RVCalc.rv v x = RVCalc.rv v y) :
    ∃ K : Subfield Ω, E₀ ≤ K ∧ HenselianLocalRing (v.comap K.subtype).valuationSubring ∧
      (∀ x ∈ K, ∃ y ∈ M, RVCalc.rv v x = RVCalc.rv v y) ∧
      (∀ y ∈ M, ∃ x ∈ K, RVCalc.rv v x = RVCalc.rv v y) := by
  let _ := hres
  let 𝒮 : Set (Subfield Ω) := {E | E₀ ≤ E ∧ RvSubset v E M}
  have hE₀S : E₀ ∈ 𝒮 := ⟨le_rfl, hE₀⟩
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ≤ ·) c → ∀ E₁ ∈ c, ∃ ub ∈ 𝒮, ∀ E ∈ c, E ≤ ub := by
    intro c hcS hc E₁ hE₁
    let ub : Subfield Ω := chainSup c hc ⟨E₁, hE₁⟩
    refine ⟨ub, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      exact Set.mem_biUnion hE₁ ((hcS hE₁).1 hx)
    · intro x hx
      obtain ⟨E, hEc, hxE⟩ := Set.mem_iUnion₂.1 hx
      exact (hcS hEc).2 x hxE
    · intro E hEc x hxE
      exact Set.mem_biUnion hEc hxE
  obtain ⟨K, hE₀K, hKmax⟩ := zorn_le_nonempty₀ 𝒮 hchain E₀ hE₀S
  have hKM : RvSubset v K M := hKmax.prop.2
  have hmax : ∀ E' : Subfield Ω, K ≤ E' → RvSubset v E' M → E' ≤ K := by
    intro E' hKE' hE'M
    exact hKmax.le_of_ge ⟨hE₀K.trans hKE', hE'M⟩ hKE'
  refine ⟨K, hE₀K, henselian_of_maximal hH hKM hmax, hKM, ?_⟩
  intro y hyM
  exact exists_rv_eq_of_maximal hKM hmax hyM

end SpecializingHK.PaperIII.Section5
