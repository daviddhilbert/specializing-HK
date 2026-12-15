import SpecializingHK.PaperIII.Section4.RamifiedAux1
import SpecializingHK.PaperIII.Section4.ExtensionsAux2
import SpecializingHK.PaperIII.Section4.ExtensionsAux3
import SpecializingHK.PaperIII.Section4.ExtensionsAux4
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Auxiliary lemmas for `Ramified.lean` (Part 2: Eisenstein, valuation uniqueness, and automorphisms)

For a field `F ⊇ k` of characteristic zero and `e ≥ 2`:

* `laurentEmbedPow`, `laurentSplit`: every `b ∈ F((s))` writes uniquely as
  `∑_{j < e} b_j(s^e) s^j` with `b_j ∈ F((t))`.
* `irreducible_X_pow_sub_laurentT`: `Z^e - t` is Eisenstein at `(t)` over `F[[t]]`
  (`Polynomial.IsEisensteinAt.irreducible`), hence irreducible over `F((t))` by Gauss's lemma.
* `laurent_valuation_unique`: direct proof (no citation) that any valuation on `F((s))` extending
  the `t`-adic valuation on `F((t))` agrees with the `s`-adic valuation on all of `F((s))`.
* `exists_aut_swap_roots`: over `E_F = F((t))` embedded in `M`, any two roots `θ₁, θ₂` of
  `Z^e = t` are conjugate by an `LRV`-automorphism of `M` fixing `E_F` pointwise (via quantifier
  elimination in `ACVF` and strong homogeneity of `M`).
* `ram_at_ext_points`: for tuples `x` in `E_F`, `x ∈ R_e(A) ↔ P_x(s) ∈ A` and
  `ω^{R_e}(x) = e · ω(P_x(s))` (i.e., `ω(P_x(s))^e` in multiplicative notation), using that an
  order-preserving bijection of a finite linearly ordered set is the identity.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section6
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3

namespace SpecializingHK.PaperIII.Section4

namespace RamifiedAux

/-! ### Splitting `F((s))` over `F((t))` via `t ↦ s^e` -/

/-- Multiplication by `e : ℕ` as an additive monoid homomorphism `ℤ →+ ℤ`. -/
def mulOrderAddHom (e : ℕ) : ℤ →+ ℤ where
  toFun n := (e : ℤ) * n
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

/-- The ring homomorphism `F((t)) →+* F((s))` sending `t ↦ s^e` and fixing constants. -/
def laurentEmbedPow (F : Type) [Field F] (e : ℕ) (he : 1 ≤ e) :
    LaurentSeries F →+* LaurentSeries F :=
  HahnSeries.embDomainRingHom (mulOrderAddHom e)
    (fun _ _ h => mul_left_cancel₀ (by exact_mod_cast (show e ≠ 0 by omega)) h)
    (fun _ _ => mul_le_mul_iff_right₀ (by exact_mod_cast (show 0 < e by omega)))

/-- Image of a monomial `c t^n` under `t ↦ s^e`. -/
theorem laurentEmbedPow_single (F : Type) [Field F] (e : ℕ) (he : 1 ≤ e) (n : ℤ) (c : F) :
    laurentEmbedPow F e he (HahnSeries.single n c) = HahnSeries.single ((e : ℤ) * n) c :=
  HahnSeries.embDomain_single

/-- `laurentEmbedPow` fixes constants `c ∈ F`. -/
theorem laurentEmbedPow_C (F : Type) [Field F] (e : ℕ) (he : 1 ≤ e) (c : F) :
    laurentEmbedPow F e he (HahnSeries.C c) = HahnSeries.C c :=
  HahnSeries.embDomainRingHom_C

/-- `laurentEmbedPow` sends `t` to `s^e`. -/
theorem laurentEmbedPow_laurentT (F : Type) [Field F] (e : ℕ) (he : 1 ≤ e) :
    laurentEmbedPow F e he (laurentT F) = laurentT F ^ e := by
  rw [laurentT, laurentEmbedPow_single, mul_one]
  have hpow : ∀ m : ℕ, (HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) ^ m =
      HahnSeries.single (m : ℤ) 1 := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero]
      rfl
    | succ m ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one]
      push_cast
      rfl
  exact (hpow e).symm

/-- The `(e * n)`-th coefficient of `a(s^e)` is the `n`-th coefficient of `a`. -/
theorem laurentEmbedPow_coeff_mul (F : Type) [Field F] (e : ℕ) (he : 1 ≤ e)
    (a : LaurentSeries F) (n : ℤ) :
    (laurentEmbedPow F e he a).coeff ((e : ℤ) * n) = a.coeff n :=
  HahnSeries.embDomain_coeff (a := n)

/-- Coefficients of `a(s^e)` at exponents not divisible by `e` vanish. -/
theorem laurentEmbedPow_coeff_of_not_dvd (F : Type) [Field F] (e : ℕ) (he : 1 ≤ e)
    (a : LaurentSeries F) {m : ℤ} (hm : ¬ ((e : ℤ) ∣ m)) :
    (laurentEmbedPow F e he a).coeff m = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  exact hm ⟨n, hn.symm⟩

/-- Every upper ray `Set.Ici a` in `ℤ` is partially well-ordered. -/
theorem isPWO_Ici_int (a : ℤ) : (Set.Ici a).IsPWO := by
  rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]
  intro f hf hmem
  have hlt : ∀ n : ℕ, f n ≤ f 0 - n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hf (show n < n + 1 by omega)
      omega
  have h1 : a ≤ f ((f 0 - a).toNat + 1) := hmem ((f 0 - a).toNat + 1)
  have h2 := hlt ((f 0 - a).toNat + 1)
  have h0 : a ≤ f 0 := hmem 0
  omega

/-- The `j`-th component (`j < e`) of a Laurent series `b ∈ F((s))`, whose `i`-th coefficient is
`b.coeff (e * i + j)`. -/
def laurentSplit (F : Type) [Field F] (e : ℕ) (he : 1 ≤ e) (b : LaurentSeries F) (j : Fin e) :
    LaurentSeries F where
  coeff i := b.coeff ((e : ℤ) * i + (j : ℤ))
  isPWO_support' := by
    refine Set.IsPWO.mono (isPWO_Ici_int ((b.order - (j : ℤ)) / (e : ℤ) - 1)) ?_
    intro i hi
    simp only [Function.mem_support, ne_eq] at hi
    have hord : b.order ≤ (e : ℤ) * i + (j : ℤ) := HahnSeries.order_le_of_coeff_ne_zero hi
    change (b.order - (j : ℤ)) / (e : ℤ) - 1 ≤ i
    have he0 : (0 : ℤ) < (e : ℤ) := by exact_mod_cast (show 0 < e by omega)
    have hdiv : (b.order - (j : ℤ)) / (e : ℤ) ≤ i :=
      Int.ediv_le_of_le_mul he0 (by linarith)
    omega

@[simp] theorem laurentSplit_coeff (F : Type) [Field F] (e : ℕ) (he : 1 ≤ e)
    (b : LaurentSeries F) (j : Fin e) (i : ℤ) :
    (laurentSplit F e he b j).coeff i = b.coeff ((e : ℤ) * i + (j : ℤ)) := rfl

/-- Splitting `0` gives `0` in every component. -/
theorem laurentSplit_zero (F : Type) [Field F] (e : ℕ) (he : 1 ≤ e) (j : Fin e) :
    laurentSplit F e he 0 j = 0 := by
  ext i
  simp

/-- Splitting a sum is the sum of the components. -/
theorem laurentSplit_add (F : Type) [Field F] (e : ℕ) (he : 1 ≤ e)
    (b c : LaurentSeries F) (j : Fin e) :
    laurentSplit F e he (b + c) j = laurentSplit F e he b j + laurentSplit F e he c j := by
  ext i
  simp

/-- Helper: `laurentT F ^ m = HahnSeries.single (m : ℤ) 1`. -/
theorem laurentT_pow (F : Type) [Field F] (m : ℕ) :
    (laurentT F) ^ m = HahnSeries.single (m : ℤ) 1 := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ, ih, laurentT, HahnSeries.single_mul_single, mul_one]
    push_cast
    rfl

/-- Coefficient of `laurentEmbedPow F e he a * laurentT F ^ j`. -/
theorem coeff_laurentEmbedPow_mul_pow (F : Type) [Field F] (e : ℕ) (he : 1 ≤ e)
    (a : LaurentSeries F) (j : Fin e) (m : ℤ) :
    (laurentEmbedPow F e he a * laurentT F ^ (j : ℕ)).coeff m =
      if m % (e : ℤ) = (j : ℤ) then a.coeff (m / (e : ℤ)) else 0 := by
  rw [laurentT_pow, show m = (m - (j : ℤ)) + (j : ℤ) by ring, HahnSeries.coeff_mul_single_add, mul_one]
  have hsimp : m - (j : ℤ) + (j : ℤ) = m := by ring
  rw [hsimp]
  by_cases hmod : m % (e : ℤ) = (j : ℤ)
  · rw [ite_eq_left hmod]
    have hEq : m - (j : ℤ) = (e : ℤ) * (m / (e : ℤ)) := by
      have := Int.emod_add_mul_ediv m (e : ℤ)
      omega
    rw [hEq, laurentEmbedPow_coeff_mul]
  · rw [ite_eq_right hmod]
    apply laurentEmbedPow_coeff_of_not_dvd
    rintro ⟨q, hq⟩
    apply hmod
    have hjlt : (j : ℤ) < (e : ℤ) := by exact_mod_cast j.isLt
    have hj0 : (0 : ℤ) ≤ (j : ℤ) := by exact_mod_cast (Nat.zero_le (j : ℕ))
    have hm : m = (e : ℤ) * q + (j : ℤ) := by omega
    rw [hm, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hj0 hjlt]

/-- Reconstruction of `b ∈ F((s))` from its `e` components in `F((t))`. -/
theorem laurentSplit_reconstruct (F : Type) [Field F] (e : ℕ) (he : 1 ≤ e)
    (b : LaurentSeries F) :
    b = ∑ j : Fin e, laurentEmbedPow F e he (laurentSplit F e he b j) * laurentT F ^ (j : ℕ) := by
  ext m
  rw [HahnSeries.coeff_sum]
  have he0 : (0 : ℤ) < (e : ℤ) := by exact_mod_cast (show 0 < e by omega)
  have hmod0 : 0 ≤ m % (e : ℤ) := Int.emod_nonneg m he0.ne'
  have hmodlt : m % (e : ℤ) < (e : ℤ) := Int.emod_lt_of_pos m he0
  let j₀ : Fin e := ⟨(m % (e : ℤ)).toNat, by omega⟩
  have hj₀ : (j₀ : ℤ) = m % (e : ℤ) := by
    simp only [j₀]
    omega
  rw [Finset.sum_eq_single j₀]
  · rw [coeff_laurentEmbedPow_mul_pow, ite_eq_left hj₀.symm, laurentSplit_coeff, hj₀,
      add_comm, Int.emod_add_mul_ediv m (e : ℤ)]
  · intro j _ hjne
    rw [coeff_laurentEmbedPow_mul_pow, ite_eq_right]
    intro h
    apply hjne
    apply Fin.ext
    omega
  · intro hm
    exact absurd (Finset.mem_univ j₀) hm

/-- Uniqueness of the `e`-component decomposition of `b ∈ F((s))`. -/
theorem laurentSplit_unique (F : Type) [Field F] (e : ℕ) (he : 1 ≤ e)
    (a : Fin e → LaurentSeries F) (j : Fin e) :
    laurentSplit F e he
      (∑ k : Fin e, laurentEmbedPow F e he (a k) * laurentT F ^ (k : ℕ)) j = a j := by
  ext i
  rw [laurentSplit_coeff, HahnSeries.coeff_sum]
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := by exact_mod_cast Nat.zero_le (j : ℕ)
  have hjlt : (j : ℤ) < (e : ℤ) := by exact_mod_cast j.isLt
  have hmod : ((e : ℤ) * i + (j : ℤ)) % (e : ℤ) = (j : ℤ) := by
    rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hj0 hjlt]
  have hdiv : ((e : ℤ) * i + (j : ℤ)) / (e : ℤ) = i := by
    rw [Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hj0 hjlt, add_zero]
  rw [Finset.sum_eq_single j]
  · rw [coeff_laurentEmbedPow_mul_pow, ite_eq_left hmod, hdiv]
  · intro k _ hkne
    rw [coeff_laurentEmbedPow_mul_pow, ite_eq_right]
    intro h
    apply hkne
    apply Fin.ext
    omega
  · intro hm
    exact absurd (Finset.mem_univ j) hm

/-- Splitting a single term `emb(a) * s^k` (`k : Fin e`). -/
theorem laurentSplit_term (F : Type) [Field F] (e : ℕ) (he : 1 ≤ e)
    (a : LaurentSeries F) (k j : Fin e) :
    laurentSplit F e he (laurentEmbedPow F e he a * laurentT F ^ (k : ℕ)) j =
      if j = k then a else 0 := by
  let f : Fin e → LaurentSeries F := fun m => if m = k then a else 0
  have hsum : ∑ m : Fin e, laurentEmbedPow F e he (f m) * laurentT F ^ (m : ℕ) =
      laurentEmbedPow F e he a * laurentT F ^ (k : ℕ) := by
    rw [Finset.sum_eq_single k]
    · simp [f]
    · intro m _ hmk
      simp [f, hmk]
    · intro hm
      exact absurd (Finset.mem_univ k) hm
  rw [← hsum, laurentSplit_unique]

/-! ### Eisenstein irreducibility of `Z^e - t` over `F((t))` -/

/-- Over `F((t))`, the polynomial `Z^e - t` is irreducible for every `e ≥ 1` (by Eisenstein's
criterion at `(t) ⊆ F[[t]]` and Gauss's lemma). -/
theorem irreducible_X_pow_sub_laurentT (F : Type) [Field F] (e : ℕ) (he : 1 ≤ e) :
    Irreducible (Polynomial.X ^ e - Polynomial.C (laurentT F) : Polynomial (LaurentSeries F)) := by
  let P : Ideal (PowerSeries F) := Ideal.span {PowerSeries.X}
  have hPprime : P.IsPrime := by
    have hmax : P = IsLocalRing.maximalIdeal (PowerSeries F) :=
      (PowerSeries.maximalIdeal_eq_span_X (k := F)).symm
    rw [hmax]
    exact (IsLocalRing.maximalIdeal.isMaximal _).isPrime
  let f : Polynomial (PowerSeries F) := Polynomial.X ^ e - Polynomial.C PowerSeries.X
  have hmonic : f.Monic := Polynomial.monic_X_pow_sub_C PowerSeries.X (by omega)
  have hdeg : f.natDegree = e := Polynomial.natDegree_X_pow_sub_C
  have heis : f.IsEisensteinAt P := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hmonic.leadingCoeff]
      intro h1
      exact hPprime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
    · intro n hn
      rw [hdeg] at hn
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
        ite_eq_right (ne_of_lt hn)]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [ite_true, zero_sub]
        exact P.neg_mem (Ideal.subset_span (Set.mem_singleton _))
      · simp only [ite_eq_right hn0, sub_self]
        exact P.zero_mem
    · simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right (show (0 : ℕ) ≠ e by omega),
        Polynomial.coeff_C_zero, zero_sub]
      intro hmem
      have hX : (PowerSeries.X : PowerSeries F) ∈ P ^ 2 := by
        simpa using (P ^ 2).neg_mem hmem
      have hP2 : P ^ 2 = Ideal.span {PowerSeries.X ^ 2} := by
        simp only [P, Ideal.span_singleton_pow]
      rw [hP2, Ideal.mem_span_singleton] at hX
      obtain ⟨g, hg⟩ := hX
      have hcoeff1 := congrArg (PowerSeries.coeff 1) hg
      rw [PowerSeries.coeff_one_X, sq, mul_assoc, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul] at hcoeff1
      exact one_ne_zero hcoeff1
  have hirr : Irreducible f := heis.irreducible hPprime hmonic.isPrimitive (by rw [hdeg]; omega)
  have hmap : f.map (algebraMap (PowerSeries F) (LaurentSeries F)) =
      Polynomial.X ^ e - Polynomial.C (laurentT F) := by
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    exact congrArg (Polynomial.X ^ e - Polynomial.C ·) (HahnSeries.ofPowerSeries_X (Γ := ℤ) (R := F))
  rw [← hmap]
  exact (hmonic.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hirr

/-! ### Extending a `F((t))`-homomorphism to `F((s))` at a root `θ` of `Z^e = t` -/

/-- Extending `φ : F((t)) →+* K` to `F((s)) →+* K` by sending `s ↦ θ`, where `θ^e = φ(t)`. -/
def laurentAdjoinRootHom {F K : Type} [Field F] [Field K]
    (φ : LaurentSeries F →+* K) (e : ℕ) (he : 1 ≤ e) (θ : K) (hθ : θ ^ e = φ (laurentT F)) :
    LaurentSeries F →+* K where
  toFun b := ∑ j : Fin e, φ (laurentSplit F e he b j) * θ ^ (j : ℕ)
  map_one' := by
    have h1 : (1 : LaurentSeries F) = laurentEmbedPow F e he 1 * laurentT F ^ ((⟨0, by omega⟩ : Fin e) : ℕ) := by
      simp
    have hsplit : ∀ j : Fin e, laurentSplit F e he 1 j = if j = ⟨0, by omega⟩ then 1 else 0 := by
      intro j
      conv_lhs => rw [h1]
      exact laurentSplit_term F e he 1 ⟨0, by omega⟩ j
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · rw [hsplit, ite_eq_left rfl, map_one, pow_zero, mul_one]
    · intro j _ hj
      rw [hsplit, ite_eq_right hj, map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  map_zero' := by
    simp [laurentSplit_zero]
  map_add' b c := by
    simp only [laurentSplit_add, map_add, add_mul, Finset.sum_add_distrib]
  map_mul' b c := by
    let hfun : LaurentSeries F → K := fun x => ∑ j : Fin e, φ (laurentSplit F e he x j) * θ ^ (j : ℕ)
    have hadd : ∀ x y, hfun (x + y) = hfun x + hfun y := fun x y => by
      simp only [hfun, laurentSplit_add, map_add, add_mul, Finset.sum_add_distrib]
    have hsum : ∀ {ι : Type} (s : Finset ι) (g : ι → LaurentSeries F),
        hfun (∑ i ∈ s, g i) = ∑ i ∈ s, hfun (g i) := by
      intro ι s g
      induction s using Finset.induction_on with
      | empty => simp [hfun, laurentSplit_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
    have hterm : ∀ (a : LaurentSeries F) (k : Fin e),
        hfun (laurentEmbedPow F e he a * laurentT F ^ (k : ℕ)) = φ a * θ ^ (k : ℕ) := by
      intro a k
      change ∑ j : Fin e, φ (laurentSplit F e he (laurentEmbedPow F e he a * laurentT F ^ (k : ℕ)) j) *
        θ ^ (j : ℕ) = _
      rw [Finset.sum_eq_single k]
      · rw [laurentSplit_term, ite_eq_left rfl]
      · intro j _ hj
        rw [laurentSplit_term, ite_eq_right hj, map_zero, zero_mul]
      · intro hm
        exact absurd (Finset.mem_univ k) hm
    have hterm2 : ∀ (a : LaurentSeries F) (j k : Fin e),
        hfun (laurentEmbedPow F e he a * laurentT F ^ ((j : ℕ) + (k : ℕ))) =
          φ a * θ ^ ((j : ℕ) + (k : ℕ)) := by
      intro a j k
      by_cases hlt : (j : ℕ) + (k : ℕ) < e
      · exact hterm a ⟨(j : ℕ) + (k : ℕ), hlt⟩
      · have hge : e ≤ (j : ℕ) + (k : ℕ) := by omega
        let r : Fin e := ⟨(j : ℕ) + (k : ℕ) - e, by omega⟩
        have hjk : (j : ℕ) + (k : ℕ) = e + (r : ℕ) := by simp only [r]; omega
        rw [hjk, pow_add, ← laurentEmbedPow_laurentT F e he, ← mul_assoc, ← map_mul,
          hterm (a * laurentT F) r, map_mul, ← hθ, pow_add]
        ring
    change hfun (b * c) = hfun b * hfun c
    conv_lhs =>
      rw [laurentSplit_reconstruct F e he b, laurentSplit_reconstruct F e he c,
        Finset.sum_mul]
    rw [hsum]
    have hprod_expand : hfun b * hfun c =
        ∑ j : Fin e, ∑ k : Fin e,
          (φ (laurentSplit F e he b j) * θ ^ (j : ℕ)) *
            (φ (laurentSplit F e he c k) * θ ^ (k : ℕ)) := by
      dsimp only [hfun]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    rw [hprod_expand]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hm : (laurentEmbedPow F e he (laurentSplit F e he b j) * laurentT F ^ (j : ℕ)) *
        (laurentEmbedPow F e he (laurentSplit F e he c k) * laurentT F ^ (k : ℕ)) =
        laurentEmbedPow F e he (laurentSplit F e he b j * laurentSplit F e he c k) *
          laurentT F ^ ((j : ℕ) + (k : ℕ)) := by
      rw [map_mul, pow_add]
      ring
    rw [hm, hterm2, map_mul, pow_add]
    ring

/-- `laurentAdjoinRootHom` extends `φ` along `laurentEmbedPow`. -/
theorem laurentAdjoinRootHom_comp_embedPow {F K : Type} [Field F] [Field K]
    (φ : LaurentSeries F →+* K) (e : ℕ) (he : 1 ≤ e) (θ : K) (hθ : θ ^ e = φ (laurentT F))
    (a : LaurentSeries F) :
    laurentAdjoinRootHom φ e he θ hθ (laurentEmbedPow F e he a) = φ a := by
  have h : laurentEmbedPow F e he a = laurentEmbedPow F e he a * laurentT F ^ ((⟨0, by omega⟩ : Fin e) : ℕ) := by
    simp
  change ∑ j : Fin e, φ (laurentSplit F e he (laurentEmbedPow F e he a) j) * θ ^ (j : ℕ) = φ a
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · rw [h, laurentSplit_term, ite_eq_left rfl, pow_zero, mul_one]
  · intro j _ hj
    rw [h, laurentSplit_term, ite_eq_right hj, map_zero, zero_mul]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

/-- `laurentAdjoinRootHom` sends the uniformizer `s` to `θ`. -/
theorem laurentAdjoinRootHom_laurentT {F K : Type} [Field F] [Field K]
    (φ : LaurentSeries F →+* K) (e : ℕ) (he : 2 ≤ e) (θ : K) (hθ : θ ^ e = φ (laurentT F)) :
    laurentAdjoinRootHom φ e (by omega) θ hθ (laurentT F) = θ := by
  have h : laurentT F = laurentEmbedPow F e (by omega) 1 * laurentT F ^ ((⟨1, by omega⟩ : Fin e) : ℕ) := by
    simp
  change ∑ j : Fin e, φ (laurentSplit F e (by omega) (laurentT F) j) * θ ^ (j : ℕ) = θ
  rw [Finset.sum_eq_single ⟨1, by omega⟩]
  · rw [h, laurentSplit_term, ite_eq_left rfl, map_one, one_mul, pow_one]
  · intro j _ hj
    rw [h, laurentSplit_term, ite_eq_right hj, map_zero, zero_mul]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

/-! ### Direct proof of uniqueness of valuation extension to `F((s))` -/

/-- Direct proof: any valuation `w` on `F((s))` extending the `t`-adic valuation on `F((t))`
agrees with the `s`-adic valuation on all of `F((s))`. -/
theorem laurent_valuation_unique {F Γ₀ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
    (e : ℕ) (he : 1 ≤ e) (w : Valuation (LaurentSeries F) Γ₀)
    (hext : ∀ a b : LaurentSeries F,
      w (laurentEmbedPow F e he a) ≤ w (laurentEmbedPow F e he b) ↔
        laurentValuation F a ≤ laurentValuation F b) :
    ∀ x y : LaurentSeries F, w x ≤ w y ↔ laurentValuation F x ≤ laurentValuation F y := by
  let s : LaurentSeries F := laurentT F
  have hs0 : s ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hws0 : 0 < w s := pos_iff_ne_zero.mpr (w.ne_zero_iff.mpr hs0)
  have hws_pow : w s ^ e = w (laurentEmbedPow F e he s) := by
    rw [← map_pow, laurentEmbedPow_laurentT]
  have hwt_lt : w (laurentEmbedPow F e he s) < 1 := by
    have h := (hext 1 s).not
    rw [map_one, map_one, map_one, not_le, not_le] at h
    exact h.mpr (laurentValuation_lt_one F)
  have hws_lt : w s < 1 := by
    by_contra hge
    push Not at hge
    have h1 : (1 : Γ₀) ≤ w s ^ e := one_le_pow₀ hge
    rw [hws_pow] at h1
    exact hwt_lt.not_ge h1
  -- On `F((t))`, `w (emb a) = w s ^ (e * a.order)` for `a ≠ 0`
  have hw_emb : ∀ a : LaurentSeries F, a ≠ 0 →
      w (laurentEmbedPow F e he a) = w s ^ ((e : ℤ) * a.order) := by
    intro a ha
    have hval_eq : laurentValuation F a = laurentValuation F (s ^ a.order) := by
      rw [laurentValuation_eq_zpow a ha, map_zpow₀]
    have hw_eq : w (laurentEmbedPow F e he a) = w (laurentEmbedPow F e he (s ^ a.order)) :=
      le_antisymm ((hext _ _).mpr hval_eq.le) ((hext _ _).mpr hval_eq.ge)
    rw [hw_eq, map_zpow₀, map_zpow₀, ← hws_pow, ← zpow_natCast, ← zpow_mul]
  -- On all of `F((s))`, `w x = w s ^ x.order` for `x ≠ 0`
  have hw_all : ∀ x : LaurentSeries F, x ≠ 0 → w x = w s ^ x.order := by
    intro x hx
    have he0 : (0 : ℤ) < (e : ℤ) := by exact_mod_cast (show 0 < e by omega)
    let j₀ : Fin e := ⟨(x.order % (e : ℤ)).toNat, by
      have := Int.emod_nonneg x.order he0.ne'
      have := Int.emod_lt_of_pos x.order he0
      omega⟩
    have hj₀ : (j₀ : ℤ) = x.order % (e : ℤ) := by
      have := Int.emod_nonneg x.order he0.ne'
      simp only [j₀]
      omega
    have hsplit_j₀_ne : laurentSplit F e he x j₀ ≠ 0 := by
      apply HahnSeries.ne_zero_of_coeff_ne_zero (g := x.order / (e : ℤ))
      rw [laurentSplit_coeff, hj₀, add_comm, Int.emod_add_mul_ediv x.order (e : ℤ)]
      exact HahnSeries.coeff_order_eq_zero.not.mpr hx
    have hord_j₀ : (e : ℤ) * (laurentSplit F e he x j₀).order + (j₀ : ℤ) = x.order := by
      apply le_antisymm
      · have hle : (laurentSplit F e he x j₀).order ≤ x.order / (e : ℤ) :=
          HahnSeries.order_le_of_coeff_ne_zero (by
            rw [laurentSplit_coeff, hj₀, add_comm, Int.emod_add_mul_ediv x.order (e : ℤ)]
            exact HahnSeries.coeff_order_eq_zero.not.mpr hx)
        have hdiv : (e : ℤ) * (x.order / (e : ℤ)) + x.order % (e : ℤ) = x.order := by
          rw [add_comm]; exact Int.emod_add_mul_ediv x.order (e : ℤ)
        nlinarith
      · have hne : x.coeff ((e : ℤ) * (laurentSplit F e he x j₀).order + (j₀ : ℤ)) ≠ 0 :=
          HahnSeries.coeff_order_eq_zero.not.mpr hsplit_j₀_ne
        exact HahnSeries.order_le_of_coeff_ne_zero hne
    have hterm_val : ∀ j : Fin e, laurentSplit F e he x j ≠ 0 →
        w (laurentEmbedPow F e he (laurentSplit F e he x j) * s ^ (j : ℕ)) =
          w s ^ ((e : ℤ) * (laurentSplit F e he x j).order + (j : ℤ)) := by
      intro j hj
      rw [map_mul, hw_emb _ hj, map_pow, ← zpow_natCast, ← zpow_add₀ hws0.ne']
    conv_lhs => rw [laurentSplit_reconstruct F e he x]
    rw [Valuation.map_sum_eq_of_lt w (Finset.mem_univ j₀)]
    · rw [hterm_val j₀ hsplit_j₀_ne, hord_j₀]
    · intro j hj
      have hjne : j ≠ j₀ := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hj
        exact hj
      rw [hterm_val j₀ hsplit_j₀_ne, hord_j₀]
      by_cases hzj : laurentSplit F e he x j = 0
      · rw [hzj, map_zero, zero_mul, map_zero]
        exact zpow_pos hws0 _
      · rw [hterm_val j hzj]
        have hge : x.order ≤ (e : ℤ) * (laurentSplit F e he x j).order + (j : ℤ) :=
          HahnSeries.order_le_of_coeff_ne_zero (HahnSeries.coeff_order_eq_zero.not.mpr hzj)
        have hne_ord : x.order ≠ (e : ℤ) * (laurentSplit F e he x j).order + (j : ℤ) := by
          intro heq
          apply hjne
          apply Fin.ext
          have hmod := congrArg (· % (e : ℤ)) heq
          have hj0' : (0 : ℤ) ≤ (j : ℤ) := by exact_mod_cast Nat.zero_le (j : ℕ)
          have hjlt : (j : ℤ) < (e : ℤ) := by exact_mod_cast j.isLt
          rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hj0' hjlt, ← hj₀] at hmod
          omega
        exact (zpow_right_strictAnti₀ hws0 hws_lt) (lt_of_le_of_ne hge hne_ord)
  exact (laurentValuation_comparison_iff (RingHom.id _) w hws_lt).mpr hw_all

/-! ### Automorphisms of `M` over `E_F` permuting the roots of `Z^e = t` -/

section Automorphisms

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-- Embedding `F((s)) →+* VF M` extending `E.LF.ι` on `F((t))` and sending `s ↦ θ`. -/
def embedAtRoot {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (e : ℕ) (he : 2 ≤ e) (θ : VF M) (hθ : θ ∈ rootsSet L e) :
    LaurentSeries F →+* VF M :=
  laurentAdjoinRootHom E.LF.ι e (by omega) θ (hθ.trans E.t_eq.symm)

omit [CharZero (VF M)] in
/-- The embedding `embedAtRoot` preserves the valuation comparison of `F((s))`. -/
theorem embedAtRoot_preserves_valuation {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) (e : ℕ) (he : 2 ≤ e) (θ : VF M) (hθ : θ ∈ rootsSet L e) :
    ∀ x y : LaurentSeries F,
      ambientValuation (embedAtRoot L E e he θ hθ x) ≤
          ambientValuation (embedAtRoot L E e he θ hθ y) ↔
        laurentValuation F x ≤ laurentValuation F y := by
  let f := embedAtRoot L E e he θ hθ
  let w : Valuation (LaurentSeries F) _ := ambientValuation.comap f
  have hext : ∀ a b : LaurentSeries F,
      w (laurentEmbedPow F e (by omega) a) ≤ w (laurentEmbedPow F e (by omega) b) ↔
        laurentValuation F a ≤ laurentValuation F b := by
    intro a b
    change ambientValuation (f (laurentEmbedPow F e (by omega) a)) ≤
      ambientValuation (f (laurentEmbedPow F e (by omega) b)) ↔ _
    dsimp only [f, embedAtRoot]
    rw [laurentAdjoinRootHom_comp_embedPow, laurentAdjoinRootHom_comp_embedPow]
    exact (laurentValuation_comparison_iff E.LF.ι ambientValuation
      E.LF.ambientValuation_t_lt_one).mpr E.LF.val_ι a b
  exact laurent_valuation_unique e (by omega) w hext

omit [CharZero (VF M)] in
/-- Converting a `BoundedFormula α n` with `a : Fin n → α` into an equivalent `Formula (α ⊕ Fin n)`. -/
private theorem partialElementary_of_embeddings {U : Type} [LRV.Structure U]
    (hc : CanonicalStructure.IsCanonical (M := M)) (e₁ e₂ : U ↪[LRV] M) :
    PartialElementary (fun x : U => e₁ x) (fun x : U => e₂ x) := by
  have hMcan : M ⊨ CanonicalTheory.CanonicalACVF :=
    CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨inferInstance, hc⟩
  let S : LRV.Substructure M := e₁.toHom.range
  let f : S ↪[LRV] M := e₂.comp e₁.equivRange.symm.toEmbedding
  intro n φ a
  let ψ : LRV.Formula (U ⊕ Fin n) := φ.toFormula
  let c : U ⊕ Fin n → S := Sum.elim (fun u => e₁.equivRange u) (fun i => e₁.equivRange (a i))
  have hpe := QESaturatedExtension.partial_elementary LocalAssembly.fullQE hMcan hMcan S f ψ c
  have h1 : (fun x : U ⊕ Fin n => (c x : M)) = Sum.elim (fun u => e₁ u) (fun i => e₁ (a i)) := by
    funext x; cases x <;> rfl
  have h2 : (fun x : U ⊕ Fin n => f (c x)) = Sum.elim (fun u => e₂ u) (fun i => e₂ (a i)) := by
    funext x
    cases x with
    | inl u =>
      change e₂ (e₁.equivRange.symm (e₁.equivRange u)) = e₂ u
      rw [e₁.equivRange.symm_apply_apply u]
    | inr i =>
      change e₂ (e₁.equivRange.symm (e₁.equivRange (a i))) = e₂ (a i)
      rw [e₁.equivRange.symm_apply_apply (a i)]
  rw [h1, h2, BoundedFormula.realize_toFormula, BoundedFormula.realize_toFormula] at hpe
  exact hpe

omit [CharZero (VF M)] in
/-- **Conjugacy of roots over `E_F`:** for any field `F ⊇ k` with `E : L.Ext F` and any two roots
`θ₁, θ₂ ∈ rootsSet L e`, there is an `LRV`-automorphism `σ` of `M` fixing `E.LF.S.base` pointwise
and sending `θ₁.val` to `θ₂.val`. -/
theorem exists_aut_swap_roots {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (e : ℕ) (he : 2 ≤ e) (θ₁ θ₂ : VF M) (hθ₁ : θ₁ ∈ rootsSet L e) (hθ₂ : θ₂ ∈ rootsSet L e) :
    ∃ σ : M ≃[LRV] M, (∀ a ∈ E.LF.S.base, σ a = a) ∧ σ θ₁.val = θ₂.val := by
  let v := laurentValuation F
  let : LRV.Structure (ConcreteValued.Carrier v) := ConcreteValued.nativeStructure v
  let f₁ := embedAtRoot L E e he θ₁ hθ₁
  let f₂ := embedAtRoot L E e he θ₂ hθ₂
  obtain ⟨e₁, he₁⟩ := exists_concreteEmbedding L.hc v f₁
    (embedAtRoot_preserves_valuation L E e he θ₁ hθ₁)
  obtain ⟨e₂, he₂⟩ := exists_concreteEmbedding L.hc v f₂
    (embedAtRoot_preserves_valuation L E e he θ₂ hθ₂)
  have hcard_F : Cardinal.mk (LaurentSeries F) < E.LF.S.κ :=
    (Cardinal.mk_le_of_injective
      (f := fun a : LaurentSeries F => (⟨(E.LF.ι a).val, (E.LF.base_vf _).mpr ⟨a, rfl⟩⟩ : E.LF.S.base))
      (fun _ _ h => E.LF.ι.injective (Subtype.ext (congrArg (fun x : E.LF.S.base => x.val) h)))).trans_lt
      E.LF.S.small
  let : Infinite (LaurentSeries F) := Infinite.of_injective (fun c : F => HahnSeries.C c)
    (fun _ _ h => HahnSeries.C_injective h)
  have hcard : Cardinal.mk (ConcreteValued.Carrier v) < E.LF.S.κ :=
    (concreteValued_card_le v).trans_lt hcard_F
  have hpe : PartialElementary (fun x : ConcreteValued.Carrier v => e₁ x)
      (fun x : ConcreteValued.Carrier v => e₂ x) := partialElementary_of_embeddings L.hc e₁ e₂
  obtain ⟨σ, hσ⟩ := E.LF.S.homogeneous (ConcreteValued.Carrier v) e₁ e₂ hcard hpe
  have hfix_vf : ∀ x : VF M, x.val ∈ E.LF.S.base → σ x.val = x.val := by
    intro x hx
    obtain ⟨a, rfl⟩ := (E.LF.base_vf x).mp hx
    have h1 : e₁ (Sum.inl (laurentEmbedPow F e (by omega) a)) = (E.LF.ι a).val := by
      rw [he₁]
      exact congrArg Subtype.val (laurentAdjoinRootHom_comp_embedPow E.LF.ι e (by omega) θ₁ _ a)
    have h2 : e₂ (Sum.inl (laurentEmbedPow F e (by omega) a)) = (E.LF.ι a).val := by
      rw [he₂]
      exact congrArg Subtype.val (laurentAdjoinRootHom_comp_embedPow E.LF.ι e (by omega) θ₂ _ a)
    rw [← h1, hσ, h2, h1]
  refine ⟨σ, ?_, ?_⟩
  · intro a ha
    rcases TypedModelMap.sort_cover a with hvf | hrv
    · exact hfix_vf ⟨a, hvf⟩ ha
    · obtain ⟨b, hb, hbvf, rfl⟩ := E.LF.S.isBase.vfGenerated a ha hrv
      have hrv_map : σ (iRv b) = iRv (σ b) := by
        simpa only [iRv, show σ ∘ ![b] = ![σ b] from funext fun i => by fin_cases i; rfl]
          using σ.map_fun Fn.rvMap ![b]
      rw [hrv_map, hfix_vf ⟨b, hbvf⟩ hb]
  · have h1 : e₁ (Sum.inl (laurentT F)) = θ₁.val := by
      rw [he₁]
      exact congrArg Subtype.val (laurentAdjoinRootHom_laurentT E.LF.ι e he θ₁ _)
    have h2 : e₂ (Sum.inl (laurentT F)) = θ₂.val := by
      rw [he₂]
      exact congrArg Subtype.val (laurentAdjoinRootHom_laurentT E.LF.ι e he θ₂ _)
    rw [← h1, hσ, h2]

/-! ### Action of an `LRV`-automorphism on definable sets, `VF M`, and `Gamma M` -/

omit [M ⊨ Axioms.ACVF] [CharZero (VF M)] in
/-- An `LRV`-automorphism fixing `S` pointwise preserves every `S`-definable set. -/
theorem aut_mem_definable {S : Set M} (σ : M ≃[LRV] M) (hfix : ∀ a ∈ S, σ a = a)
    {α : Type} {D : Set (α → M)} (hD : S.Definable LRV D) (v : α → M) :
    (σ ∘ v) ∈ D ↔ v ∈ D := by
  let σS : M ≃[LRV[[S]]] M :=
    { toEquiv := σ.toEquiv
      map_fun' := fun {n} f x => by
        cases f with
        | inl f => exact σ.map_fun f x
        | inr c =>
          cases n with
          | zero => exact hfix c.val c.property
          | succ _ => exact isEmptyElim c
      map_rel' := fun {n} r x => by
        cases r with
        | inl r => exact σ.map_rel r x
        | inr r => exact isEmptyElim r }
  obtain ⟨φ, hφ⟩ := hD
  have hmem : ∀ w : α → M, w ∈ D ↔ φ.Realize w := fun w => by
    rw [hφ]
    rfl
  rw [hmem, hmem]
  exact StrongHomClass.realize_formula σS φ

omit [CharZero (VF M)] in
/-- An `LRV`-automorphism induces a ring automorphism of `VF M`. -/
def autVF (σ : M ≃[LRV] M) : VF M ≃+* VF M where
  toFun x := ⟨σ x.val, by
    have h := (aut_mem_definable σ (S := ∅) (fun _ h => h.elim)
      (iVF_definable (M := M) (∅ : Set M) (Set.DefinableFun.proj (L := LRV) (i := (0 : Fin 1))))
      ![x.val]).mpr x.property
    exact h⟩
  invFun x := ⟨σ.symm x.val, by
    have h := (aut_mem_definable σ.symm (S := ∅) (fun _ h => h.elim)
      (iVF_definable (M := M) (∅ : Set M) (Set.DefinableFun.proj (L := LRV) (i := (0 : Fin 1))))
      ![x.val]).mpr x.property
    exact h⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.val)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (by
    change σ (iVFMul x.val y.val) = iVFMul (σ x.val) (σ y.val)
    simpa only [iVFMul, show σ ∘ ![x.val, y.val] = ![σ x.val, σ y.val] from
      funext fun i => by fin_cases i <;> rfl] using σ.map_fun Fn.vfMul ![x.val, y.val])
  map_add' x y := Subtype.ext (by
    change σ (iVFAdd x.val y.val) = iVFAdd (σ x.val) (σ y.val)
    simpa only [iVFAdd, show σ ∘ ![x.val, y.val] = ![σ x.val, σ y.val] from
      funext fun i => by fin_cases i <;> rfl] using σ.map_fun Fn.vfAdd ![x.val, y.val])

omit [CharZero (VF M)] in
@[simp] theorem autVF_val (σ : M ≃[LRV] M) (x : VF M) : (autVF σ x).val = σ x.val := rfl

omit [M ⊨ Axioms.ACVF] [CharZero (VF M)] in
/-- An `LRV`-automorphism preserves `NonzeroRV`. -/
private theorem aut_nonzeroRV (σ : M ≃[LRV] M) {a : M} (ha : NonzeroRV a) : NonzeroRV (σ a) := by
  have hrv : iRV (σ a) :=
    (aut_mem_definable σ (S := ∅) (fun _ h => h.elim)
      (iRV_definable (M := M) (∅ : Set M) (Set.DefinableFun.proj (L := LRV) (i := (0 : Fin 1))))
      ![a]).mpr ha.1
  have h0 : σ iRVZero = iRVZero := by
    simpa only [iRVZero, show σ ∘ Fin.elim0 = Fin.elim0 from funext fun i => i.elim0]
      using σ.map_fun Fn.rvZero Fin.elim0
  refine ⟨hrv, fun h => ha.2 (σ.injective (h.trans h0.symm))⟩

omit [M ⊨ Axioms.ACVF] [CharZero (VF M)] in
/-- An `LRV`-automorphism preserves `iLe`. -/
private theorem aut_iLe (σ : M ≃[LRV] M) (a b : M) : iLe (σ a) (σ b) ↔ iLe a b := by
  simpa only [iLe, show σ ∘ ![a, b] = ![σ a, σ b] from
    funext fun i => by fin_cases i <;> rfl] using σ.map_rel Rel.rvLe ![a, b]

omit [CharZero (VF M)] in
/-- Induced order-preserving bijection on `Gamma M` from an `LRV`-automorphism. -/
def autGamma (σ : M ≃[LRV] M) (γ : Gamma M) : Gamma M :=
  codeValue (σ (raw (representative γ)))

omit [CharZero (VF M)] in
/-- `autGamma σ` is compatible with decoding nonzero `RV` elements via `codeValue`. -/
theorem autGamma_codeValue (σ : M ≃[LRV] M) {a : M} (ha : NonzeroRV a) :
    autGamma σ (codeValue a) = codeValue (σ a) := by
  let c : Code (M := M) := ⟨⟨a, ha.1⟩, ha.2⟩
  let r : Code (M := M) := representative (codeValue a)
  have hval : GammaParameters.value r = GammaParameters.value c :=
    (representative_value (codeValue a)).trans (codeValue_raw c)
  have hle1 : iLe (raw r) (raw c) := (Values.vrv_le_iff _ _).mp (congrArg Subtype.val hval).le
  have hle2 : iLe (raw c) (raw r) := (Values.vrv_le_iff _ _).mp (congrArg Subtype.val hval).ge
  have hs1 : iLe (σ (raw r)) (σ (raw c)) := (aut_iLe σ _ _).mpr hle1
  have hs2 : iLe (σ (raw c)) (σ (raw r)) := (aut_iLe σ _ _).mpr hle2
  have hnr : NonzeroRV (σ (raw r)) := aut_nonzeroRV σ ⟨raw_rv r, raw_ne_zero r⟩
  have hnc : NonzeroRV (σ (raw c)) := aut_nonzeroRV σ ha
  let cr : Code (M := M) := ⟨⟨σ (raw r), hnr.1⟩, hnr.2⟩
  let cc : Code (M := M) := ⟨⟨σ (raw c), hnc.1⟩, hnc.2⟩
  change codeValue (raw cr) = codeValue (raw cc)
  rw [codeValue_raw cr, codeValue_raw cc]
  apply Subtype.ext
  exact le_antisymm ((Values.vrv_le_iff _ _).mpr hs1) ((Values.vrv_le_iff _ _).mpr hs2)

omit [CharZero (VF M)] in
/-- `autGamma σ` preserves and reflects the linear order on `Gamma M`. -/
theorem autGamma_le_iff (σ : M ≃[LRV] M) (γ₁ γ₂ : Gamma M) :
    autGamma σ γ₁ ≤ autGamma σ γ₂ ↔ γ₁ ≤ γ₂ := by
  let r₁ := representative γ₁
  let r₂ := representative γ₂
  have h1 : GammaParameters.value r₁ = γ₁ := representative_value γ₁
  have h2 : GammaParameters.value r₂ = γ₂ := representative_value γ₂
  have hn1 : NonzeroRV (σ (raw r₁)) := aut_nonzeroRV σ ⟨raw_rv r₁, raw_ne_zero r₁⟩
  have hn2 : NonzeroRV (σ (raw r₂)) := aut_nonzeroRV σ ⟨raw_rv r₂, raw_ne_zero r₂⟩
  let c₁ : Code (M := M) := ⟨⟨σ (raw r₁), hn1.1⟩, hn1.2⟩
  let c₂ : Code (M := M) := ⟨⟨σ (raw r₂), hn2.1⟩, hn2.2⟩
  change codeValue (raw c₁) ≤ codeValue (raw c₂) ↔ γ₁ ≤ γ₂
  rw [codeValue_raw c₁, codeValue_raw c₂, ← h1, ← h2]
  change Values.vrv c₁.val ≤ Values.vrv c₂.val ↔ Values.vrv r₁.val ≤ Values.vrv r₂.val
  rw [Values.vrv_le_iff, Values.vrv_le_iff]
  exact aut_iLe σ (raw r₁) (raw r₂)

omit [CharZero (VF M)] in
/-- `autGamma σ` is strictly monotone on `Gamma M`. -/
theorem autGamma_strictMono (σ : M ≃[LRV] M) : StrictMono (autGamma σ) := by
  intro a b hab
  exact lt_of_le_of_ne ((autGamma_le_iff σ a b).mpr hab.le) fun heq =>
    hab.not_ge ((autGamma_le_iff σ b a).mp heq.ge)

/-- Any strictly monotone map from a finite linearly ordered set into itself is the identity. -/
theorem strictMono_eq_id_of_mapsTo_finset {α : Type*} [LinearOrder α]
    (s : Finset α) (f : α → α) (hf : StrictMono f) (hmap : ∀ a ∈ s, f a ∈ s) :
    ∀ a ∈ s, f a = a := by
  have hinj : Set.InjOn f (s : Set α) := fun _ _ _ _ h => hf.injective h
  have hsurj : Set.SurjOn f (s : Set α) (s : Set α) :=
    Finset.surjOn_of_injOn_of_card_le f (fun a ha => hmap a ha) hinj le_rfl
  intro a ha
  -- Compare cardinalities of `{b ∈ s | b < a}` and `{b ∈ s | b < f a}`
  have hcard : (s.filter (· < f a)).card = (s.filter (· < a)).card := by
    have himg : (s.filter (· < a)).image f = s.filter (· < f a) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxs, hxa⟩, rfl⟩
        exact ⟨hmap x hxs, hf hxa⟩
      · rintro ⟨hys, hyfa⟩
        obtain ⟨x, hxs, rfl⟩ := hsurj hys
        exact ⟨x, ⟨hxs, hf.lt_iff_lt.mp hyfa⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injOn (fun x hx y hy h => hf.injective h)]
  rcases lt_trichotomy (f a) a with hlt | heq | hgt
  · have hsub : s.filter (· < f a) ⊂ s.filter (· < a) := by
      rw [Finset.ssubset_iff_of_subset (fun x hx => by
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans hlt⟩)]
      exact ⟨f a, Finset.mem_filter.mpr ⟨hmap a ha, hlt⟩, by simp⟩
    exact absurd hcard (Finset.card_lt_card hsub).ne
  · exact heq
  · have hsub : s.filter (· < a) ⊂ s.filter (· < f a) := by
      rw [Finset.ssubset_iff_of_subset (fun x hx => by
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans hgt⟩)]
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, hgt⟩, by simp⟩
    exact absurd hcard.symm (Finset.card_lt_card hsub).ne

omit [CharZero (VF M)] in
/-- An `LRV`-automorphism fixing `L.S.base` preserves `A.carrier` and acts on `A.form` via
`autGamma σ`. -/
theorem aut_preserves_object {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    (hA : A.labels = 0) (σ : M ≃[LRV] M) (hfix : ∀ a ∈ L.S.base, σ a = a)
    (y : Fin n → VF M) :
    ((autVF σ ∘ y, zeroRV hA) ∈ A.carrier.carrier ↔ (y, zeroRV hA) ∈ A.carrier.carrier) ∧
    ((y, zeroRV hA) ∈ A.carrier.carrier →
      gammaFormExtension A.form (autVF σ ∘ y, zeroRV hA) =
        autGamma σ (gammaFormExtension A.form (y, zeroRV hA))) := by
  let PA := rawMixedSpace (M := M) n A.labels
  have hcomp_mixed : σ ∘ mixedValues (y, zeroRV hA) = mixedValues (autVF σ ∘ y, zeroRV hA) := by
    funext idx
    cases idx with
    | inl i => rfl
    | inr j => exact (hA ▸ j).elim0
  have hmem_iff : (autVF σ ∘ y, zeroRV hA) ∈ A.carrier.carrier ↔ (y, zeroRV hA) ∈ A.carrier.carrier := by
    have h := aut_mem_definable σ hfix A.carrier.definable (mixedValues (y, zeroRV hA))
    rw [hcomp_mixed] at h
    have hpre : ∀ p : Mixed M n A.labels,
        mixedValues p ∈ PA.preimage A.carrier.carrier ↔ p ∈ A.carrier.carrier := fun p => by
      constructor
      · rintro ⟨hdom, hm⟩
        simpa only [PA, decode_mixedValues] using hm
      · intro hp
        exact ⟨mixedValues_mem_domain p, by simpa only [PA, decode_mixedValues] using hp⟩
    rw [hpre, hpre] at h
    exact h
  refine ⟨hmem_iff, fun hy => ?_⟩
  let γ := gammaFormExtension A.form (y, zeroRV hA)
  let c := representative γ
  have hc : codeValue (raw c) = γ := (codeValue_raw c).trans (representative_value γ)
  let z : Fin (n + A.labels) ⊕ Fin 1 → M := Sum.elim (mixedTuple (y, zeroRV hA)) (fun _ => raw c)
  have hz : z ∈ mixedGammaGraph A.carrier.carrier (gammaFormExtension A.form) :=
    ⟨⟨raw_rv c, raw_ne_zero c⟩, (y, zeroRV hA), hy, rfl, hc⟩
  have hσz : (σ ∘ z) ∈ mixedGammaGraph A.carrier.carrier (gammaFormExtension A.form) :=
    (aut_mem_definable σ hfix (gammaFormExtension_graph_definable A.form) z).mpr hz
  obtain ⟨_, q, _, hqeq, hqval⟩ := hσz
  have hq : q = (autVF σ ∘ y, zeroRV hA) := by
    apply mixedTuple_injective
    rw [hqeq]
    funext idx
    refine Fin.addCases (fun i => ?_) (fun j => (hA ▸ j).elim0) idx
    simp only [z, mixedTuple, Fin.append_left, vfValues, Function.comp_apply, Sum.elim_inl,
      autVF_val]
  rw [hq] at hqval
  rw [← hqval]
  change codeValue (σ (raw c)) = autGamma σ γ
  rw [← hc, autGamma_codeValue σ ⟨raw_rv c, raw_ne_zero c⟩]

/-- **Points over `E_F`:** for `E : L.Ext F`, any tuple `x` with coordinates in `E_F = E.LF.S.base`,
and any root `s ∈ rootsSet L e`, `x ∈ R_e(A)` iff `P_x(s) ∈ A`, and
`ω^{R_e}(x) = (ω(P_x(s)))^e` (i.e. `e · ω(P_x(s))` additively). -/
theorem ram_at_ext_points {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (e : ℕ) (he : 2 ≤ e) {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    (hA : A.labels = 0) (x : Fin (e * n) → VF M) (hx : ∀ idx, (x idx).val ∈ E.LF.S.base)
    (s : VF M) (hs : s ∈ rootsSet L e) :
    ((x, Fin.elim0) ∈ ramCarrierSet L e A ↔ (evalRootsAux e n x s, zeroRV hA) ∈ A.carrier.carrier) ∧
    ((evalRootsAux e n x s, zeroRV hA) ∈ A.carrier.carrier →
      ramFormVal L e A hA (x, Fin.elim0) =
        (gammaFormExtension A.form (evalRootsAux e n x s, zeroRV hA)) ^ e) := by
  have hfix_eval : ∀ (σ : M ≃[LRV] M) (hfix : ∀ a ∈ E.LF.S.base, σ a = a) (θ : VF M),
      autVF σ ∘ evalRootsAux e n x θ = evalRootsAux e n x (autVF σ θ) := by
    intro σ hfix θ
    funext i
    simp only [Function.comp_apply, evalRootsAux, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hxj : autVF σ (x (finProdFinEquiv (j, i))) = x (finProdFinEquiv (j, i)) :=
      Subtype.ext (hfix _ (hx _))
    rw [hxj]
  have hmem_all : ∀ θ ∈ rootsSet L e,
      ((evalRootsAux e n x θ, zeroRV hA) ∈ A.carrier.carrier ↔
        (evalRootsAux e n x s, zeroRV hA) ∈ A.carrier.carrier) := by
    intro θ hθ
    obtain ⟨σ, hfix, hσs⟩ := exists_aut_swap_roots L E e he s θ hs hθ
    have hσs' : autVF σ s = θ := Subtype.ext hσs
    have hpres := (aut_preserves_object L A hA σ (fun a ha => hfix a (E.base_le ha))
      (evalRootsAux e n x s)).1
    rw [hfix_eval σ hfix s, hσs'] at hpres
    exact hpres
  have hram_iff : (x, Fin.elim0) ∈ ramCarrierSet L e A ↔
      (evalRootsAux e n x s, zeroRV hA) ∈ A.carrier.carrier := by
    constructor
    · intro h
      obtain ⟨r, hr⟩ := h s hs
      rwa [zeroRV_eq hA r] at hr
    · intro h θ hθ
      exact ⟨zeroRV hA, (hmem_all θ hθ).mpr h⟩
  refine ⟨hram_iff, fun hs_mem => ?_⟩
  obtain ⟨r, hr_inj, hr_range⟩ := exists_rootEnum L e (by omega)
  have hroots_fin : (rootsSet L e).Finite := rootsSet_finite L e (by omega)
  let vals : Finset (Gamma M) :=
    Finset.univ.image (fun k : Fin e => gammaFormExtension A.form (evalRootsAux e n x (r k), zeroRV hA))
  have hconst : ∀ θ ∈ rootsSet L e,
      gammaFormExtension A.form (evalRootsAux e n x θ, zeroRV hA) =
        gammaFormExtension A.form (evalRootsAux e n x s, zeroRV hA) := by
    intro θ hθ
    obtain ⟨σ, hfix, hσs⟩ := exists_aut_swap_roots L E e he s θ hs hθ
    have hσs' : autVF σ s = θ := Subtype.ext hσs
    have hmaps : ∀ γ ∈ vals, autGamma σ γ ∈ vals := by
      intro γ hγ
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hγ
      have hrj : r j ∈ rootsSet L e := hr_range ▸ Set.mem_range_self j
      have hmem_j : (evalRootsAux e n x (r j), zeroRV hA) ∈ A.carrier.carrier :=
        (hmem_all (r j) hrj).mpr hs_mem
      have hact := (aut_preserves_object L A hA σ (fun a ha => hfix a (E.base_le ha))
        (evalRootsAux e n x (r j))).2 hmem_j
      rw [hfix_eval σ hfix (r j)] at hact
      have hσrj_mem : autVF σ (r j) ∈ rootsSet L e := by
        change (autVF σ (r j)) ^ e = L.t
        rw [← map_pow, hrj]
        exact Subtype.ext (hfix L.t.val (E.base_le ((L.base_vf L.t).mpr ⟨laurentT k, rfl⟩)))
      rw [← hr_range] at hσrj_mem
      obtain ⟨j', hj'⟩ := hσrj_mem
      rw [← hact, ← hj']
      exact Finset.mem_image.mpr ⟨j', Finset.mem_univ j', rfl⟩
    have hId := strictMono_eq_id_of_mapsTo_finset vals (autGamma σ) (autGamma_strictMono σ) hmaps
    have hs_in_vals : gammaFormExtension A.form (evalRootsAux e n x s, zeroRV hA) ∈ vals := by
      have hs_r : s ∈ Set.range r := hr_range.symm ▸ hs
      obtain ⟨ks, hks⟩ := hs_r
      exact Finset.mem_image.mpr ⟨ks, Finset.mem_univ ks, by rw [hks]⟩
    have hact_s := (aut_preserves_object L A hA σ (fun a ha => hfix a (E.base_le ha))
      (evalRootsAux e n x s)).2 hs_mem
    rw [hfix_eval σ hfix s, hσs'] at hact_s
    exact hact_s.trans (hId _ hs_in_vals)
  rw [ramFormVal_eq_prod_enum L e (by omega) A hA (x, Fin.elim0) r hr_inj
    (fun k => hr_range ▸ Set.mem_range_self k)]
  have hprod : ∏ k : Fin e, gammaFormExtension A.form (evalRootsAux e n x (r k), zeroRV hA) =
      ∏ _k : Fin e, gammaFormExtension A.form (evalRootsAux e n x s, zeroRV hA) :=
    Finset.prod_congr rfl fun k _ => hconst (r k) (hr_range ▸ Set.mem_range_self k)
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Automorphisms

end RamifiedAux

end SpecializingHK.PaperIII.Section4
