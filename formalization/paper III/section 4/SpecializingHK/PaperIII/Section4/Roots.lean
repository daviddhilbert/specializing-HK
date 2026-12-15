import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Paper III, Section 4: inverting `𝕃` and adjoining its roots

For a commutative ring `A` with an element `𝕃` (made an algebra over `ℤ[X]` by `X ↦ 𝕃`), the
paper's ring "`A[𝕃⁻¹]` with a compatible system of roots `𝕃^{1/N}`, `N ≥ 1`, adjoined" is

  `KR A = ℤ[ℚ] ⊗_{ℤ[X]} A`,

where `ℤ[ℚ]` is the group ring of `(ℚ, +)` (basis `𝕃^q`, `q ∈ ℚ`) and `X ↦ 𝕃^1`. Since `𝕃^1` is a
unit in `ℤ[ℚ]`, this is `A[𝕃⁻¹][ℚ] / (𝕃^1 − 𝕃)`.

* `KR.lift`: the universal property. Ring homomorphisms `KR A → B` are the ring homomorphisms
  `f : A → B` together with a homomorphism `χ : ℚ → Bˣ` with `χ(1) = f(𝕃)`; and such `χ` are the
  compatible systems of roots `b_N` of `f(𝕃)` (`b_N^N = f(𝕃)`, `b_{NM}^M = b_N`): `rootsHom`.
  So `KR A` is the paper's ring.
* `KR.decomp`, `KR.sum_eq_zero_iff`: every element is `𝕃^{-M} ∑_ρ 𝕃^ρ a_ρ` with distinct
  `ρ ∈ ℚ ∩ [0, 1)` and `a_ρ ∈ A`, and such a sum vanishes iff every `a_ρ` is killed by a power of
  `𝕃` (the unique decomposition `∑_ρ x_ρ 𝕃^ρ`, `x_ρ ∈ A[𝕃⁻¹]`, used in the proof of Lemma 4.14).
* For modules over `ℤ[X]` (abelian groups with an endomorphism `𝕃`) the same construction
  `KRm M = ℤ[ℚ] ⊗_{ℤ[X]} M` is functorial for additive maps commuting with `𝕃` (`KRm.map`): this
  extends the push-forwards and the phase map of the paper.
-/

set_option autoImplicit false

noncomputable section

open Polynomial TensorProduct

namespace SpecializingHK.PaperIII.Section4

/-- `ℤ[ℚ]`, the group ring of `(ℚ, +)`; `Lam.L q` is `𝕃^q`. -/
abbrev Lam : Type := AddMonoidAlgebra ℤ ℚ

/-- `𝕃^q ∈ ℤ[ℚ]`. -/
def Lam.L (q : ℚ) : Lam := AddMonoidAlgebra.single q 1

/-- `ℤ[ℚ]` is a `ℤ[X]`-algebra by `X ↦ 𝕃^1`. -/
instance : Algebra ℤ[X] Lam := (Polynomial.aeval (Lam.L 1)).toRingHom.toAlgebra

theorem Lam.L_add (q r : ℚ) : Lam.L (q + r) = Lam.L q * Lam.L r := by
  simp [Lam.L]

theorem Lam.L_zero : Lam.L 0 = 1 := rfl

theorem Lam.algebraMap_X : algebraMap ℤ[X] Lam X = Lam.L 1 :=
  Polynomial.aeval_X _

private theorem Lam.L_nat_mul (q : ℚ) (n : ℕ) : Lam.L ((n : ℚ) * q) = Lam.L q ^ n := by
  induction n with
  | zero => simp [Lam.L_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, Lam.L_add, ih, pow_succ]

section Modules

variable (M : Type*) [AddCommGroup M] [Module ℤ[X] M]

/-- `KRm M = ℤ[ℚ] ⊗_{ℤ[X]} M`: `M` with `𝕃 = X` inverted and its roots adjoined. -/
abbrev KRm : Type _ := Lam ⊗[ℤ[X]] M

variable {M}

/-- The element `𝕃^q ⊗ m`. -/
def KRm.of (q : ℚ) (m : M) : KRm M := Lam.L q ⊗ₜ m

private theorem KRm.of_zero (q : ℚ) : KRm.of q (0 : M) = 0 :=
  TensorProduct.tmul_zero M (Lam.L q)

private theorem KRm.of_add (q : ℚ) (a b : M) :
    KRm.of q (a + b) = KRm.of q a + KRm.of q b :=
  TensorProduct.tmul_add _ _ _

private theorem KRm.of_pow_smul (q : ℚ) (n : ℕ) (m : M) :
    KRm.of q ((X ^ n : ℤ[X]) • m) = KRm.of (q + n) m := by
  simp only [KRm.of, ← TensorProduct.smul_tmul, Algebra.smul_def, map_pow, Lam.algebraMap_X,
    Lam.L_add, ← Lam.L_nat_mul, mul_one, mul_comm]

private def KRm.shift (q : ℚ) : KRm M →ₗ[ℤ[X]] KRm M :=
  (LinearMap.mul ℤ[X] Lam (Lam.L q)).rTensor M

private theorem KRm.shift_of (q r : ℚ) (m : M) :
    KRm.shift q (KRm.of r m) = KRm.of (q + r) m := by
  simp only [KRm.shift, KRm.of, LinearMap.rTensor_tmul, LinearMap.mul_apply', Lam.L_add]

/-- Every element is `∑_{ρ ∈ s} 𝕃^{ρ - n} ⊗ a_ρ` with `s` a finite set of rationals in `[0, 1)`. -/
theorem KRm.exists_decomp (x : KRm M) :
    ∃ (n : ℕ) (s : Finset ℚ) (a : ℚ → M), (∀ ρ ∈ s, 0 ≤ ρ ∧ ρ < 1) ∧
      x = ∑ ρ ∈ s, KRm.of (ρ - n) (a ρ) := by
  let P (y : KRm M) := ∃ (n : ℕ) (s : Finset ℚ) (a : ℚ → M),
    (∀ ρ ∈ s, 0 ≤ ρ ∧ ρ < 1) ∧ y = ∑ ρ ∈ s, KRm.of (ρ - n) (a ρ)
  have hsingle (q : ℚ) (m : M) : P (KRm.of q m) := by
    have hfract : ∀ ρ ∈ ({Int.fract q} : Finset ℚ), 0 ≤ ρ ∧ ρ < 1 := by
      simpa using And.intro (Int.fract_nonneg q) (Int.fract_lt_one q)
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg ⌊q⌋
    · refine ⟨0, {Int.fract q}, fun _ => (X ^ n : ℤ[X]) • m, hfract, ?_⟩
      simp only [Finset.sum_singleton, Nat.cast_zero, sub_zero, KRm.of_pow_smul]
      rw [add_comm, ← Int.cast_natCast (R := ℚ) n, ← hn, Int.floor_add_fract]
    · refine ⟨n, {Int.fract q}, fun _ => m, hfract, ?_⟩
      rw [Finset.sum_singleton, sub_eq_add_neg, add_comm, ← Int.cast_natCast (R := ℚ) n,
        ← Int.cast_neg, ← hn, Int.floor_add_fract]
  have hadd : ∀ y z : KRm M, P y → P z → P (y + z) := by
    intro y z hy hz
    obtain ⟨n, s, a, hs, rfl⟩ := hy
    obtain ⟨m, t, b, ht, rfl⟩ := hz
    -- Use the common denominator X^(n + m) and extend each coefficient function by zero.
    have adjust (n m : ℕ) (s : Finset ℚ) (a : ℚ → M) :
        (∑ ρ ∈ s, KRm.of (ρ - n) (a ρ)) =
        ∑ ρ ∈ s, KRm.of (ρ - (n + m : ℕ)) ((X ^ m : ℤ[X]) • a ρ) := by
      simp only [KRm.of_pow_smul, Nat.cast_add, sub_add_eq_sub_sub, sub_add_cancel]
    have extend (k : ℕ) (s t : Finset ℚ) (h : s ⊆ t) (a : ℚ → M) :
        (∑ ρ ∈ s, KRm.of (ρ - k) (a ρ)) =
        ∑ ρ ∈ t, KRm.of (ρ - k) (if ρ ∈ s then a ρ else 0) := by
      calc
        _ = ∑ ρ ∈ s, KRm.of (ρ - k) (if ρ ∈ s then a ρ else 0) :=
          Finset.sum_congr rfl fun ρ hρ => by rw [ite_eq_left hρ]
        _ = _ := Finset.sum_subset h fun ρ _ hρ => by rw [ite_eq_right hρ, KRm.of_zero]
    refine ⟨n + m, s ∪ t, fun ρ =>
      (if ρ ∈ s then (X ^ m : ℤ[X]) • a ρ else 0) +
      (if ρ ∈ t then (X ^ n : ℤ[X]) • b ρ else 0), ?_, ?_⟩
    · intro ρ hρ
      exact (Finset.mem_union.mp hρ).elim (hs ρ) (ht ρ)
    · rw [adjust n m s a, adjust m n t b, Nat.add_comm m n,
        extend _ s (s ∪ t) Finset.subset_union_left,
        extend _ t (s ∪ t) Finset.subset_union_right]
      simp only [KRm.of_add, Finset.sum_add_distrib]
  change P x
  refine TensorProduct.inductionOn x ?_ hadd
  intro l m
  induction l using AddMonoidAlgebra.induction_on generalizing m with
  | of q => exact hsingle q m
  | add l l' hl hl' =>
    rw [TensorProduct.add_tmul]
    exact hadd _ _ (hl m) (hl' m)
  | smul c l hl =>
    rw [TensorProduct.smul_tmul]
    exact hl (c • m)

private abbrev XPowers : Submonoid ℤ[X] := Submonoid.powers X

private def localizedX : (Module.End ℤ[X] (LocalizedModule XPowers M))ˣ :=
  (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap XPowers M)
    (⟨X, Submonoid.mem_powers _⟩ : XPowers)).unit

private theorem localizedX_apply (m : LocalizedModule XPowers M) :
    (↑(localizedX (M := M)) : Module.End ℤ[X] (LocalizedModule XPowers M)) m = (X : ℤ[X]) • m := by
  rw [localizedX, IsUnit.unit_spec, Module.algebraMap_end_apply]

-- The fractional part selects a coordinate. The integral part acts by a power of X.
private def lamCoeffBasis (ρ q : ℚ) : M →ₗ[ℤ[X]] LocalizedModule XPowers M :=
  if Int.fract q = ρ then
    (↑((localizedX (M := M)) ^ ⌊q⌋) : Module.End ℤ[X] (LocalizedModule XPowers M)).comp
      (LocalizedModule.mkLinearMap XPowers M)
  else 0

private theorem lamCoeffBasis_add_one (ρ q : ℚ) :
    lamCoeffBasis (M := M) ρ (q + 1) = (X : ℤ[X]) • lamCoeffBasis ρ q := by
  by_cases h : Int.fract q = ρ
  · ext m
    simp only [lamCoeffBasis, Int.fract_add_one, h, ite_true, Int.floor_add_one,
      add_comm ⌊q⌋ 1, zpow_add, zpow_one, Units.val_mul, LinearMap.comp_apply,
      Module.End.mul_apply, LinearMap.smul_apply, localizedX_apply]
  · simp [lamCoeffBasis, Int.fract_add_one, h]

private def lamCoeffZ (ρ : ℚ) : Lam →ₗ[ℤ] M →ₗ[ℤ[X]] LocalizedModule XPowers M :=
  { toFun x := Finsupp.linearCombination ℤ (lamCoeffBasis ρ) x.coeff
    map_add' x y := by simp
    map_smul' n x := by
      change Finsupp.linearCombination ℤ (lamCoeffBasis ρ) ((n • x).coeff) = _
      rw [AddMonoidAlgebra.coeff_smul, map_smul, RingHom.id_apply] }

private theorem lamCoeffZ_L (ρ q : ℚ) :
    lamCoeffZ (M := M) ρ (Lam.L q) = lamCoeffBasis ρ q := by
  simp [lamCoeffZ, Lam.L]

private theorem lamCoeffZ_X_smul (ρ : ℚ) (x : Lam) :
    lamCoeffZ (M := M) ρ ((X : ℤ[X]) • x) = (X : ℤ[X]) • lamCoeffZ ρ x := by
  induction x using AddMonoidAlgebra.induction_on with
  | of q =>
      change lamCoeffZ ρ ((X : ℤ[X]) • Lam.L q) = (X : ℤ[X]) • lamCoeffZ ρ (Lam.L q)
      rw [Algebra.smul_def, Lam.algebraMap_X, ← Lam.L_add, add_comm 1 q,
        lamCoeffZ_L, lamCoeffZ_L, lamCoeffBasis_add_one]
  | add x y hx hy =>
      simp only [smul_add, map_add, hx, hy]
  | smul n x hx =>
      change lamCoeffZ ρ ((X : ℤ[X]) • (n • x)) = (X : ℤ[X]) • lamCoeffZ ρ (n • x)
      rw [smul_comm, map_smul, hx, map_smul, smul_comm]

private def lamCoeff (ρ : ℚ) : Lam →ₗ[ℤ[X]] M →ₗ[ℤ[X]] LocalizedModule XPowers M where
  toFun := lamCoeffZ ρ
  map_add' := map_add (lamCoeffZ ρ)
  map_smul' p x := by
    change lamCoeffZ ρ (p • x) = p • lamCoeffZ ρ x
    induction p using Polynomial.induction_on generalizing x with
    | C n =>
        rw [← Polynomial.algebraMap_eq, eq_intCast, Int.cast_smul_eq_zsmul,
          Int.cast_smul_eq_zsmul, map_zsmul]
    | add p q hp hq =>
        simp only [add_smul, map_add, hp, hq]
    | monomial n a ih =>
        rw [pow_succ, ← mul_assoc, mul_smul, ih, lamCoeffZ_X_smul]
        simp only [mul_smul]

private theorem apply_lamCoeff (ρ q : ℚ) (hq : 0 ≤ q ∧ q < 1) (m : M) :
    TensorProduct.lift (lamCoeff ρ) (KRm.of q m) =
      if q = ρ then LocalizedModule.mkLinearMap XPowers M m else 0 := by
  have hf : ⌊q⌋ = 0 := Int.floor_eq_zero_iff.mpr hq
  have hfract : Int.fract q = q := Int.fract_eq_self.mpr hq
  simp [KRm.of, TensorProduct.lift.tmul, lamCoeff, lamCoeffZ_L, lamCoeffBasis, hf, hfract]
  split <;> simp

/-- **Uniqueness of the decomposition.** For distinct `ρ ∈ [0, 1)`, `∑_ρ 𝕃^ρ ⊗ a_ρ = 0` iff every
`a_ρ` is killed by a power of `𝕃`. -/
theorem KRm.sum_eq_zero_iff (s : Finset ℚ) (hs : ∀ ρ ∈ s, 0 ≤ ρ ∧ ρ < 1) (a : ℚ → M) :
    ∑ ρ ∈ s, KRm.of ρ (a ρ) = 0 ↔ ∀ ρ ∈ s, ∃ n : ℕ, (X ^ n : ℤ[X]) • a ρ = 0 := by
  classical
  constructor
  · intro h ρ hρ
    have hsum := congrArg (TensorProduct.lift (lamCoeff ρ)) h
    simp only [map_sum, map_zero] at hsum
    simp_rw [Finset.sum_congr rfl (fun q hq => apply_lamCoeff ρ q (hs q hq) (a q)),
      Finset.sum_ite_eq' _ _ _, ite_eq_left hρ] at hsum
    obtain ⟨u, hu⟩ := (IsLocalizedModule.eq_zero_iff XPowers
      (LocalizedModule.mkLinearMap XPowers M)).mp hsum
    obtain ⟨n, hn⟩ := u.property
    change (X ^ n : ℤ[X]) = (u : ℤ[X]) at hn
    refine ⟨n, ?_⟩
    rw [hn]
    exact hu
  · intro h
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    obtain ⟨n, hn⟩ := h ρ hρ
    have hq : ρ - n + n = ρ := sub_add_cancel _ _
    calc
      KRm.of ρ (a ρ) = KRm.of (ρ - n + n) (a ρ) := by rw [hq]
      _ = KRm.of (ρ - n) ((X ^ n : ℤ[X]) • a ρ) := (KRm.of_pow_smul _ _ _).symm
      _ = 0 := by rw [hn, KRm.of_zero]

/-- `KRm.of q m = 0` iff `m` is killed by a power of `𝕃`. -/
theorem KRm.of_eq_zero_iff (q : ℚ) (m : M) :
    KRm.of q m = 0 ↔ ∃ n : ℕ, (X ^ n : ℤ[X]) • m = 0 := by
  have h0 : KRm.of (0 : ℚ) m = 0 ↔ ∃ n : ℕ, (X ^ n : ℤ[X]) • m = 0 := by
    simpa using KRm.sum_eq_zero_iff ({0} : Finset ℚ) (by simp) (fun _ => m)
  constructor
  · intro h
    apply h0.mp
    simpa only [KRm.shift_of, neg_add_cancel, map_zero] using
      congrArg (KRm.shift (-q)) h
  · intro h
    simpa only [KRm.shift_of, add_zero, map_zero] using
      congrArg (KRm.shift q) (h0.mpr h)

variable {N : Type*} [AddCommGroup N] [Module ℤ[X] N]

/-- Functoriality for `ℤ[X]`-linear maps (additive maps commuting with `𝕃`). -/
def KRm.map (f : M →ₗ[ℤ[X]] N) : KRm M →ₗ[ℤ[X]] KRm N := LinearMap.lTensor Lam f

@[simp] theorem KRm.map_of (f : M →ₗ[ℤ[X]] N) (q : ℚ) (m : M) :
    KRm.map f (KRm.of q m) = KRm.of q (f m) := rfl

/-- **Detection.** If a family of `ℤ[X]`-linear maps `f_i : M → N_i` detects the vanishing of
elements of `M` up to powers of `𝕃` (if `f_i m` is killed by a power of `𝕃` for every `i`, then so is
`m`), then the extended maps jointly detect zero in `KRm M`. -/
theorem KRm.eq_zero_of_map {ι : Type*} {N : ι → Type*} [∀ i, AddCommGroup (N i)]
    [∀ i, Module ℤ[X] (N i)] (f : ∀ i, M →ₗ[ℤ[X]] N i)
    (hf : ∀ m : M, (∀ i, ∃ n : ℕ, (X ^ n : ℤ[X]) • f i m = 0) → ∃ n : ℕ, (X ^ n : ℤ[X]) • m = 0)
    (x : KRm M) (hx : ∀ i, KRm.map (f i) x = 0) : x = 0 := by
  obtain ⟨n, s, a, hs, rfl⟩ := KRm.exists_decomp x
  have hshift (i : ι) : ∑ ρ ∈ s, KRm.of ρ (f i (a ρ)) = 0 := by
    have h := congrArg (KRm.shift (M := N i) (n : ℚ)) (hx i)
    simpa only [map_sum, KRm.map_of, KRm.shift_of, map_zero, add_comm (n : ℚ),
      sub_add_cancel] using h
  exact Finset.sum_eq_zero fun ρ hρ =>
    (KRm.of_eq_zero_iff _ _).mpr
      (hf _ fun i => (KRm.sum_eq_zero_iff s hs _).mp (hshift i) ρ hρ)

end Modules

/-! ### Rings -/

section Rings

variable (A : Type*) [CommRing A] [Algebra ℤ[X] A]

/-- `KR A = ℤ[ℚ] ⊗_{ℤ[X]} A`, a commutative ring: `A[𝕃⁻¹]` with a compatible system of roots of
`𝕃 = algebraMap X` adjoined. -/
abbrev KR : Type _ := Lam ⊗[ℤ[X]] A

/-- `𝕃^q ∈ KR A`. -/
def KR.L (q : ℚ) : KR A := Lam.L q ⊗ₜ 1

/-- The structure map `A → KR A`. -/
def KR.ι : A →+* KR A := Algebra.TensorProduct.includeRight.toRingHom

variable {A}

theorem KR.L_add (q r : ℚ) : KR.L A (q + r) = KR.L A q * KR.L A r := by
  rw [KR.L, KR.L, KR.L, Algebra.TensorProduct.tmul_mul_tmul, Lam.L_add, mul_one]

theorem KR.L_one : KR.L A 1 = KR.ι A (algebraMap ℤ[X] A X) := by
  rw [KR.L, ← Lam.algebraMap_X]
  exact Algebra.TensorProduct.algebraMap_apply' (R := ℤ[X]) (A := Lam) (B := A) X

private theorem KR.L_nat_mul (q : ℚ) (n : ℕ) : KR.L A ((n : ℚ) * q) = KR.L A q ^ n := by
  simp only [KR.L, Lam.L_nat_mul, Algebra.TensorProduct.tmul_pow, one_pow]

theorem KR.L_natCast (n : ℕ) : KR.L A n = KR.ι A (algebraMap ℤ[X] A X) ^ n := by
  rw [← KR.L_one, ← KR.L_nat_mul, mul_one]

theorem KR.L_mul_L_neg (q : ℚ) : KR.L A q * KR.L A (-q) = 1 := by
  rw [← KR.L_add, add_neg_cancel, KR.L, Lam.L_zero, ← Algebra.TensorProduct.one_def]

/-- `(𝕃^{1/N})^N = 𝕃`. -/
theorem KR.L_inv_pow (N : ℕ) (hN : N ≠ 0) :
    KR.L A (1 / N) ^ N = KR.ι A (algebraMap ℤ[X] A X) := by
  rw [← KR.L_nat_mul, mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN), KR.L_one]

private def rootsUnit {B : Type*} [CommRing B] (u : Bˣ) (b : ℕ+ → B) (hb1 : b 1 = u)
    (hb : ∀ N M : ℕ+, b (N * M) ^ (M : ℕ) = b N) (N : ℕ+) : Bˣ :=
  u.ofPow (b N) N.ne_zero (by simpa [hb1] using hb 1 N)

private theorem rootsUnit_pow {B : Type*} [CommRing B] (u : Bˣ) (b : ℕ+ → B) (hb1 : b 1 = u)
    (hb : ∀ N M : ℕ+, b (N * M) ^ (M : ℕ) = b N) (N M : ℕ+) :
    rootsUnit u b hb1 hb (N * M) ^ (M : ℕ) = rootsUnit u b hb1 hb N := by
  apply Units.ext
  exact hb N M

private def rootsDen (q : ℚ) : ℕ+ := ⟨q.den, q.den_pos⟩

private theorem rootsFraction (q : ℚ) : (q.num : ℚ) / (rootsDen q : ℚ) = q :=
  q.num_div_den

private theorem rootsDen_ne_zero (N : ℕ+) : (N : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr N.ne_zero

private theorem rootsValue_scale {B : Type*} [CommRing B] (β : ℕ+ → Bˣ)
    (hβ : ∀ N M : ℕ+, β (N * M) ^ (M : ℕ) = β N) (N M : ℕ+) (a : ℤ) :
    β (N * M) ^ (a * ((M : ℕ) : ℤ)) = β N ^ a := by
  rw [zpow_mul', zpow_natCast, hβ]

private theorem rootsValue_fraction {B : Type*} [CommRing B] (β : ℕ+ → Bˣ)
    (hβ : ∀ N M : ℕ+, β (N * M) ^ (M : ℕ) = β N)
    (q : ℚ) (a : ℤ) (N : ℕ+) (hq : (a : ℚ) / (N : ℚ) = q) :
    β (rootsDen q) ^ q.num = β N ^ a := by
  have cross : q.num * ((N : ℕ) : ℤ) = a * ((rootsDen q : ℕ) : ℤ) := by
    apply (Int.cast_injective (α := ℚ))
    simpa only [Int.cast_mul, Int.cast_natCast] using
      (div_eq_div_iff (rootsDen_ne_zero (rootsDen q)) (rootsDen_ne_zero N)).mp
        ((rootsFraction q).trans hq.symm)
  rw [← rootsValue_scale β hβ (rootsDen q) N, ← rootsValue_scale β hβ N (rootsDen q),
    mul_comm N (rootsDen q), cross]

/-- A compatible system of roots `b_N` (`N ≥ 1`) of a unit `u` (`b_1 = u`, `b_{NM}^M = b_N`)
determines a unique homomorphism `χ : ℚ → Bˣ` with `χ(1/N) = b_N`. -/
def rootsHom {B : Type*} [CommRing B] (u : Bˣ) (b : ℕ+ → B) (hb1 : b 1 = u)
    (hb : ∀ N M : ℕ+, b (N * M) ^ (M : ℕ) = b N) : Multiplicative ℚ →* Bˣ := by
  let β := rootsUnit u b hb1 hb
  have hβ : ∀ N M : ℕ+, β (N * M) ^ (M : ℕ) = β N := rootsUnit_pow u b hb1 hb
  refine
    { toFun := fun q => β (rootsDen q.toAdd) ^ q.toAdd.num
      map_one' := ?_
      map_mul' := ?_ }
  · change β (rootsDen 0) ^ (0 : ℚ).num = 1
    rw [Rat.num_zero, zpow_zero]
  · intro q r
    change β (rootsDen (q.toAdd + r.toAdd)) ^ (q.toAdd + r.toAdd).num =
      β (rootsDen q.toAdd) ^ q.toAdd.num * β (rootsDen r.toAdd) ^ r.toAdd.num
    let N := rootsDen q.toAdd
    let M := rootsDen r.toAdd
    have hfrac :
        ((q.toAdd.num * ((M : ℕ) : ℤ) + r.toAdd.num * ((N : ℕ) : ℤ) : ℤ) : ℚ) /
          ((N * M : ℕ+) : ℚ) = q.toAdd + r.toAdd := by
      change ((q.toAdd.num * ((M : ℕ) : ℤ) + r.toAdd.num * ((N : ℕ) : ℤ) : ℤ) : ℚ) /
        ((((N : ℕ) * (M : ℕ)) : ℕ) : ℚ) = q.toAdd + r.toAdd
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      rw [mul_comm (r.toAdd.num : ℚ), ← div_add_div _ _ (rootsDen_ne_zero N) (rootsDen_ne_zero M)]
      exact congrArg₂ (· + ·) (rootsFraction q.toAdd) (rootsFraction r.toAdd)
    rw [rootsValue_fraction β hβ _ _ _ hfrac, zpow_add, rootsValue_scale β hβ N M,
      mul_comm N M, rootsValue_scale β hβ M N]

theorem rootsHom_spec {B : Type*} [CommRing B] (u : Bˣ) (b : ℕ+ → B) (hb1 : b 1 = u)
    (hb : ∀ N M : ℕ+, b (N * M) ^ (M : ℕ) = b N) (N : ℕ+) :
    (rootsHom u b hb1 hb (Multiplicative.ofAdd (1 / (N : ℚ))) : B) = b N := by
  change (↑(rootsUnit u b hb1 hb (rootsDen (1 / (N : ℚ))) ^ (1 / (N : ℚ)).num) : B) = b N
  rw [rootsValue_fraction _ (rootsUnit_pow u b hb1 hb) _ 1 N (by rw [Int.cast_one]), zpow_one]
  rfl

theorem rootsHom_unique {B : Type*} [CommRing B] (u : Bˣ) (b : ℕ+ → B) (hb1 : b 1 = u)
    (hb : ∀ N M : ℕ+, b (N * M) ^ (M : ℕ) = b N) (χ : Multiplicative ℚ →* Bˣ)
    (hχ : ∀ N : ℕ+, (χ (Multiplicative.ofAdd (1 / (N : ℚ))) : B) = b N) :
    χ = rootsHom u b hb1 hb := by
  apply MonoidHom.ext
  intro q
  let N := rootsDen q.toAdd
  have hq : Multiplicative.ofAdd (1 / (N : ℚ)) ^ q.toAdd.num = q := by
    change Multiplicative.ofAdd (q.toAdd.num • (1 / (N : ℚ))) = q
    rw [zsmul_eq_mul, mul_one_div, rootsFraction]
    rfl
  have h : χ (Multiplicative.ofAdd (1 / (N : ℚ))) =
      rootsHom u b hb1 hb (Multiplicative.ofAdd (1 / (N : ℚ))) :=
    Units.ext ((hχ N).trans (rootsHom_spec u b hb1 hb N).symm)
  rw [← hq, map_zpow, map_zpow, h]

private def KR.liftLam {B : Type*} [CommRing B] (χ : Multiplicative ℚ →* Bˣ) :
    Lam →ₐ[ℤ] B := AddMonoidAlgebra.lift ℤ B ℚ ((Units.coeHom B).comp χ)

private theorem KR.liftLam_L {B : Type*} [CommRing B] (χ : Multiplicative ℚ →* Bˣ)
    (q : ℚ) : KR.liftLam χ (Lam.L q) = χ (Multiplicative.ofAdd q) := by
  simp [KR.liftLam, Lam.L]

/-- **Universal property.** A ring homomorphism `f : A → B` and a homomorphism `χ : ℚ → Bˣ` with
`χ(1) = f(𝕃)` extend uniquely to a ring homomorphism `KR A → B` with `𝕃^q ↦ χ(q)`. -/
def KR.lift {B : Type*} [CommRing B] (f : A →+* B) (χ : Multiplicative ℚ →* Bˣ)
    (hχ : (χ (Multiplicative.ofAdd 1) : B) = f (algebraMap ℤ[X] A X)) : KR A →+* B := by
  letI : Algebra ℤ[X] B := (f.comp (algebraMap ℤ[X] A)).toAlgebra
  let right : A →ₐ[ℤ[X]] B := { f with commutes' := fun _ => rfl }
  let left : Lam →ₐ[ℤ[X]] B :=
    { (KR.liftLam χ).toRingHom with
      commutes' := fun p => by
        have h :
            ((KR.liftLam χ).toRingHom.comp (algebraMap ℤ[X] Lam)).toIntAlgHom =
              (f.comp (algebraMap ℤ[X] A)).toIntAlgHom := by
          apply Polynomial.algHom_ext
          change KR.liftLam χ (algebraMap ℤ[X] Lam X) = f (algebraMap ℤ[X] A X)
          rw [Lam.algebraMap_X, KR.liftLam_L, hχ]
        exact DFunLike.congr_fun h p }
  exact (Algebra.TensorProduct.productMap left right).toRingHom

theorem KR.lift_ι {B : Type*} [CommRing B] (f : A →+* B) (χ : Multiplicative ℚ →* Bˣ)
    (hχ : (χ (Multiplicative.ofAdd 1) : B) = f (algebraMap ℤ[X] A X)) (a : A) :
    KR.lift f χ hχ (KR.ι A a) = f a := by
  simp [KR.lift, KR.ι]

theorem KR.lift_L {B : Type*} [CommRing B] (f : A →+* B) (χ : Multiplicative ℚ →* Bˣ)
    (hχ : (χ (Multiplicative.ofAdd 1) : B) = f (algebraMap ℤ[X] A X)) (q : ℚ) :
    KR.lift f χ hχ (KR.L A q) = χ (Multiplicative.ofAdd q) := by
  simp [KR.lift, KR.L, KR.liftLam_L]

theorem KR.hom_ext {B : Type*} [CommRing B] {F G : KR A →+* B}
    (hι : ∀ a, F (KR.ι A a) = G (KR.ι A a)) (hL : ∀ q, F (KR.L A q) = G (KR.L A q)) : F = G := by
  apply Algebra.TensorProduct.ringHom_ext
  · let F' := (F.comp (Algebra.TensorProduct.includeLeftRingHom : Lam →+* KR A)).toIntAlgHom
    let G' := (G.comp (Algebra.TensorProduct.includeLeftRingHom : Lam →+* KR A)).toIntAlgHom
    suffices F' = G' from congrArg AlgHom.toRingHom this
    ext q
    exact hL q
  · exact RingHom.ext hι

variable {A' : Type*} [CommRing A'] [Algebra ℤ[X] A']

/-- Functoriality for ring homomorphisms preserving `𝕃` (`ℤ[X]`-algebra homomorphisms). -/
def KR.map (f : A →ₐ[ℤ[X]] A') : KR A →+* KR A' :=
  (Algebra.TensorProduct.map (AlgHom.id ℤ[X] Lam) f).toRingHom

@[simp] theorem KR.map_ι (f : A →ₐ[ℤ[X]] A') (a : A) : KR.map f (KR.ι A a) = KR.ι A' (f a) := by
  rfl

@[simp] theorem KR.map_L (f : A →ₐ[ℤ[X]] A') (q : ℚ) : KR.map f (KR.L A q) = KR.L A' q := by
  simp [KR.map, KR.L]

end Rings

end SpecializingHK.PaperIII.Section4
