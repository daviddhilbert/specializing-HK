import SpecializingHK.PaperIII.Section4.BaseChangeK
import SpecializingHK.PaperIII.Section4.JetFormula
import SpecializingHK.PaperIII.Section4.RelClassAux2
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import «section 6».ScalarCodeAlgebra
import «section 4».GammaWeightProfiles
import VFAlgClosed

/-!
# Auxiliary lemmas for `Ramified.lean` (Part 1: roots, Vandermonde, and construction of `R_e(𝐀)`)

This file builds the restriction-of-scalars object `R_e(𝐀) = (R_e(A), ω^{R_e})` of `μVF^⋄[en]` over
`K = k((t))` for an object `𝐀 = (A, ω)` of `μVF^⋄[n]` with `A.labels = 0` and `e ≥ 2`:

* `rootsSet_finite`, `rootsSet_ncard`, `exists_rootEnum`: `Z^e = t` has exactly `e` distinct roots
  in `VF(M)`.
* `vfValue_of_mem_rootsSet`: every root `θ` of `Z^e = t` has valuation `v(t)^{1/e} > 1`.
* `ramCarrier_definable`, `ramCarrier_vfBounded`: `R_e(A)` is definable over `K`, and bounded via
  the invertibility of the Vandermonde matrix (`Matrix.vandermonde`,
  `Matrix.det_vandermonde_ne_zero_iff`).
* `ramForm_graph_definable`: the graph of `ω^{R_e}(x) = ∑_θ ω(P_x(θ))` (multiplicative product in
  `Γ`) is definable over `K` by existentially quantifying over an `e`-tuple of distinct roots.
* `ramObjectAux`: the resulting `VFObject` of `μVF^⋄[en]` over `K`, with `labels = 0`, using a
  cutoff of `𝐀` (`exists_cutoff`) for `ProperInvariant` and `formCovariant`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open scoped Matrix
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section8 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry SpecialTransformations.ModelTheory
open DiamondIntegral.Section2 DiamondIntegral.Section4 DiamondIntegral.Section6
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace RamifiedAux

/-! ### Zero-label helper -/

/-- The unique `Fin m → RVInfinity M` tuple when `m = 0`. -/
def zeroRV {m : ℕ} (hm : m = 0) : Fin m → RVInfinity M :=
  fun i => (hm ▸ i).elim0

omit [M ⊨ Axioms.ACVF] [CharZero (VF M)] in
/-- Every `Fin m → RVInfinity M` equals `zeroRV hm` when `m = 0`. -/
theorem zeroRV_eq {m : ℕ} (hm : m = 0) (s : Fin m → RVInfinity M) : s = zeroRV hm :=
  funext fun i => (hm ▸ i).elim0

/-! ### Roots of `Z^e = t` in `VF M` -/

/-- The set of `e`-th roots of `L.t` in `VF M`. -/
def rootsSet (e : ℕ) : Set (VF M) := {θ | θ ^ e = L.t}

/-- Evaluation `P_x(θ) = ∑_{j < e} x_j θ^j ∈ VF^n` for `x ∈ VF^{en}`. -/
def evalRootsAux (e n : ℕ) (x : Fin (e * n) → VF M) (θ : VF M) : Fin n → VF M :=
  fun i => ∑ j : Fin e, x (finProdFinEquiv (j, i)) * θ ^ (j : ℕ)

omit [CharZero (VF M)] in
/-- The `e`-th roots of `L.t` coincide with the roots of `X^e - C L.t` in `VF M`. -/
private theorem mem_rootsSet_iff_mem_roots (e : ℕ) (he : 1 ≤ e) (θ : VF M) :
    θ ∈ rootsSet L e ↔ θ ∈ (Polynomial.X ^ e - Polynomial.C L.t).roots := by
  have hp0 : (Polynomial.X ^ e - Polynomial.C L.t : Polynomial (VF M)) ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun p : Polynomial (VF M) => p.coeff e) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_C,
      show e ≠ 0 by omega, ite_false, sub_zero, Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  rw [Polynomial.mem_roots hp0, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  rfl

omit [CharZero (VF M)] in
/-- `VF M` is algebraically closed (using the `Field` instance on `VF M`). -/
private theorem isAlgClosed_vf : IsAlgClosed (VF M) := by
  have h := VFAlgClosed.isAlgClosed_vfType (M := M)
  convert h

omit [CharZero (VF M)] in
/-- The set of `e`-th roots of `L.t` is finite for `e ≥ 1`. -/
theorem rootsSet_finite (e : ℕ) (he : 1 ≤ e) : (rootsSet L e).Finite := by
  let p : Polynomial (VF M) := Polynomial.X ^ e - Polynomial.C L.t
  have heq : rootsSet L e = (p.roots.toFinset : Set (VF M)) := by
    ext θ
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact mem_rootsSet_iff_mem_roots L e he θ
  rw [heq]
  exact p.roots.toFinset.finite_toSet

/-- There are exactly `e` distinct `e`-th roots of `L.t` in `VF M` for `e ≥ 1`. -/
theorem rootsSet_ncard (e : ℕ) (he : 1 ≤ e) : (rootsSet L e).ncard = e := by
  let : IsAlgClosed (VF M) := isAlgClosed_vf
  let p : Polynomial (VF M) := Polynomial.X ^ e - Polynomial.C L.t
  have hsep : p.Separable :=
    Polynomial.separable_X_pow_sub_C L.t (by exact_mod_cast (show e ≠ 0 by omega)) L.t_ne_zero
  have hdeg : p.natDegree = e := Polynomial.natDegree_X_pow_sub_C
  have hnodup : p.roots.Nodup := Polynomial.nodup_roots hsep
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = e := by
    rw [← hdeg]
    exact hsplits.natDegree_eq_card_roots.symm
  have heq : rootsSet L e = (p.roots.toFinset : Set (VF M)) := by
    ext θ
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact mem_rootsSet_iff_mem_roots L e he θ
  rw [heq, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnodup, hcard]

/-- Existence of a bijection `Fin e → VF M` onto `rootsSet L e`. -/
theorem exists_rootEnum (e : ℕ) (he : 1 ≤ e) :
    ∃ r : Fin e → VF M, Function.Injective r ∧ Set.range r = rootsSet L e := by
  have hfin := rootsSet_finite L e he
  have hcard : hfin.toFinset.card = e := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact rootsSet_ncard L e he
  let eqv : Fin e ≃ hfin.toFinset := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  refine ⟨fun k => (eqv k).val, fun i j hij => eqv.injective (Subtype.ext hij), ?_⟩
  ext θ
  constructor
  · rintro ⟨k, rfl⟩
    exact hfin.mem_toFinset.mp (eqv k).property
  · intro hθ
    exact ⟨eqv.symm ⟨θ, hfin.mem_toFinset.mpr hθ⟩, by simp⟩

/-- Any injective `r : Fin e → VF M` taking values in `rootsSet L e` surjects onto `rootsSet L e`. -/
theorem range_eq_rootsSet_of_injective (e : ℕ) (he : 1 ≤ e) (r : Fin e → VF M)
    (hinj : Function.Injective r) (hmem : ∀ k, r k ∈ rootsSet L e) :
    Set.range r = rootsSet L e := by
  have hsub : Set.range r ⊆ rootsSet L e := by
    rintro _ ⟨k, rfl⟩
    exact hmem k
  have hfin := rootsSet_finite L e he
  have hcard_eq : (Set.range r).ncard = (rootsSet L e).ncard := by
    rw [rootsSet_ncard L e he, Set.ncard_range_of_injective hinj, Nat.card_fin]
  exact Set.eq_of_subset_of_ncard_le hsub hcard_eq.ge hfin

/-! ### Valuation helpers for `VF M`, `Gamma M`, and roots -/

omit [CharZero (VF M)] in
/-- `1 < L.vt` in `Gamma M`. -/
theorem one_lt_vt : (1 : Gamma M) < L.vt := by
  apply lt_of_not_ge
  intro h
  have h' : Values.vfValueHom L.t ≤ Values.vfValueHom (1 : VF M) :=
    (show L.vt.val ≤ (1 : Gamma M).val from h).trans_eq
      (Values.gamma_val_one.trans Values.vf_value_one.symm)
  have hp := (Values.vf_pred_iff_gamma_le (1 : VF M) L.t).mpr h'
  have hval := (Values.presentation_compatible (1 : VF M) L.t).mp hp
  change ambientValuation (1 : VF M) ≤ ambientValuation L.t at hval
  rw [map_one] at hval
  exact L.ambientValuation_t_lt_one.not_ge hval

/-- Every nonzero natural cast in `VF M` has valuation `1`. -/
theorem vfValue_natCast_eq_one (L : LaurentSetting k M) {m : ℕ} (hm : m ≠ 0) :
    vfValue ((m : ℕ) : VF M) = (1 : Gamma M).val := by
  have hm0 : ((m : ℕ) : VF M) ≠ 0 := by exact_mod_cast hm
  have hck : ((m : ℕ) : k) ≠ 0 := by exact_mod_cast hm
  have hmap : L.ι (HahnSeries.C ((m : ℕ) : k)) = ((m : ℕ) : VF M) := by
    rw [map_natCast, map_natCast]
  have hval : ambientValuation ((m : ℕ) : VF M) = 1 := by
    rw [← hmap]
    exact L.ambientValuation_const hck
  have hvf : PaperI.Section4.vfFiniteValue ((m : ℕ) : VF M) hm0 = L.vt ^ (0 : ℤ) :=
    (PaperI.Section4.vfFiniteValue_eq_zpow_iff hm0 L.t_ne_zero 0).mpr (by simpa using hval)
  rw [zpow_zero] at hvf
  have hEq := congrArg Subtype.val hvf
  rw [PaperI.Section4.vfFiniteValue, rvFiniteValue_val] at hEq
  exact hEq

omit [CharZero (VF M)] in
/-- `vfValue` is multiplicative. -/
theorem vfValue_mul (x y : VF M) : vfValue (x * y) = vfValue x * vfValue y :=
  Values.vfValueHom.map_mul x y

omit [CharZero (VF M)] in
/-- `vfValue` preserves natural powers. -/
theorem vfValue_pow (x : VF M) (m : ℕ) : vfValue (x ^ m) = vfValue x ^ m :=
  Values.vfValueHom.map_pow x m

omit [CharZero (VF M)] in
/-- `vfValue 1 = (1 : Gamma M).val`. -/
theorem vfValue_one : vfValue (1 : VF M) = (1 : Gamma M).val :=
  Values.vf_value_one.trans Values.gamma_val_one.symm

omit [CharZero (VF M)] in
/-- `vfValue (-x) = vfValue x`. -/
theorem vfValue_neg (x : VF M) : vfValue (-x) = vfValue x := by
  have h := vfValue_sub_comm (M := M) (0 : VF M) x
  simpa using h

omit [CharZero (VF M)] in
/-- Ultrametric inequality for addition: `min (vfValue x) (vfValue y) ≤ vfValue (x + y)`. -/
theorem vfValue_min_le_add (x y : VF M) : min (vfValue x) (vfValue y) ≤ vfValue (x + y) := by
  have h : min (vfValue x) (vfValue (-y)) ≤ vfValue (x - -y) := vfValue_min_le_sub (M := M) x (-y)
  rwa [sub_neg_eq_add, vfValue_neg] at h

omit [CharZero (VF M)] in
/-- Lower bound for a finite sum of `VF M` elements. -/
theorem le_vfValue_sum {ι : Type*} (s : Finset ι) (f : ι → VF M) (γ : Gamma M)
    (hf : ∀ i ∈ s, γ.val ≤ vfValue (f i)) :
    γ.val ≤ vfValue (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (gamma_lt_value_zero γ).le
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : γ.val ≤ vfValue (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : γ.val ≤ vfValue (∑ i ∈ s, f i) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (le_min h1 h2).trans (vfValue_min_le_add _ _)

omit [CharZero (VF M)] in
/-- Strict lower bound for a finite sum of `VF M` elements. -/
theorem lt_vfValue_sum {ι : Type*} (s : Finset ι) (f : ι → VF M) (γ : Gamma M)
    (hf : ∀ i ∈ s, γ.val < vfValue (f i)) :
    γ.val < vfValue (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact gamma_lt_value_zero γ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : γ.val < vfValue (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : γ.val < vfValue (∑ i ∈ s, f i) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (lt_min h1 h2).trans_le (vfValue_min_le_add _ _)

omit [CharZero (VF M)] in
/-- Every root `θ` of `Z^e = L.t` (`e ≥ 1`) is nonzero. -/
theorem root_ne_zero {e : ℕ} (he : 1 ≤ e) {θ : VF M} (hθ : θ ∈ rootsSet L e) : θ ≠ 0 := by
  intro h0
  have hpow : θ ^ e = 0 := by rw [h0, zero_pow (by omega)]
  exact L.t_ne_zero (hθ.symm.trans hpow)

omit [CharZero (VF M)] in
/-- `(γ ^ m).val = γ.val ^ m` for `γ : Gamma M`. -/
theorem gamma_val_pow (γ : Gamma M) (m : ℕ) : (γ ^ m).val = γ.val ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact Values.gamma_val_one (M := M)
  | succ m ih => rw [pow_succ, Values.gamma_val_mul, ih, pow_succ]

omit [CharZero (VF M)] in
/-- For any rational `q = r / s` (`s > 0`), `(L.ratValue q) ^ s = L.vt ^ r`. -/
theorem ratValue_pow_eq_vt_zpow (q : ℚ) (r : ℤ) (s : ℕ) (hs : 0 < s)
    (hq : q = (r : ℚ) / (s : ℚ)) : L.ratValue q ^ s = L.vt ^ r := by
  have hcross : q.num * (s : ℤ) = r * (q.den : ℤ) := by
    have hq' : (q.num : ℚ) / (q.den : ℚ) = (r : ℚ) / (s : ℚ) := q.num_div_den.trans hq
    have hq'' := (div_eq_div_iff (by exact_mod_cast q.den_nz) (by exact_mod_cast hs.ne')).mp hq'
    exact_mod_cast hq''
  apply (pow_left_strictMono q.den_nz).injective
  calc
    (L.ratValue q ^ s) ^ q.den = (L.ratValue q ^ q.den) ^ s := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = (L.vt ^ q.num) ^ s := by rw [L.ratValue_spec q]
    _ = L.vt ^ (q.num * (s : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
    _ = L.vt ^ (r * (q.den : ℤ)) := by rw [hcross]
    _ = (L.vt ^ r) ^ q.den := by rw [← zpow_natCast, ← zpow_mul]

omit [CharZero (VF M)] in
/-- `(L.ratValue (1 / e)) ^ e = L.vt` for `e ≥ 1`. -/
theorem ratValue_inv_nat_pow (e : ℕ) (he : 1 ≤ e) : L.ratValue (1 / (e : ℚ)) ^ e = L.vt := by
  simpa using ratValue_pow_eq_vt_zpow L (1 / (e : ℚ)) 1 e (by omega) (by norm_num)

omit [CharZero (VF M)] in
/-- Every root `θ` of `Z^e = L.t` (`e ≥ 1`) has `vfValue θ = (L.ratValue (1 / e)).val`. -/
theorem vfValue_of_mem_rootsSet {e : ℕ} (he : 1 ≤ e) {θ : VF M} (hθ : θ ∈ rootsSet L e) :
    vfValue θ = (L.ratValue (1 / (e : ℚ))).val := by
  have hθ0 : θ ≠ 0 := root_ne_zero L he hθ
  let γ : Gamma M := finiteValue θ hθ0
  have hγpow : γ ^ e = L.vt := by
    apply Subtype.ext
    rw [gamma_val_pow]
    change vfValue θ ^ e = L.vt.val
    rw [← vfValue_pow, hθ]
    have ht : L.vt.val = vfValue L.t := by
      rw [LaurentSetting.vt, PaperI.Section4.vfFiniteValue, rvFiniteValue_val]
      rfl
    exact ht.symm
  have hEq : γ = L.ratValue (1 / (e : ℚ)) :=
    (pow_left_strictMono (show e ≠ 0 by omega)).injective
      (hγpow.trans (ratValue_inv_nat_pow L e he).symm)
  exact congrArg Subtype.val hEq

omit [CharZero (VF M)] in
/-- `1 < L.ratValue (1 / e)` for `e ≥ 1`. -/
theorem one_lt_ratValue_inv_nat (e : ℕ) (he : 1 ≤ e) : (1 : Gamma M) < L.ratValue (1 / (e : ℚ)) := by
  apply (pow_left_strictMono (show e ≠ 0 by omega)).lt_iff_lt.mp
  rw [one_pow, ratValue_inv_nat_pow L e he]
  exact one_lt_vt L

omit [CharZero (VF M)] in
/-- For any root `θ` of `Z^e = L.t` (`e ≥ 1`) and `j : ℕ`, `(1 : Gamma M).val ≤ vfValue (θ ^ j)`. -/
theorem one_le_vfValue_root_pow {e : ℕ} (he : 1 ≤ e) {θ : VF M} (hθ : θ ∈ rootsSet L e) (j : ℕ) :
    (1 : Gamma M).val ≤ vfValue (θ ^ j) := by
  rw [vfValue_pow, vfValue_of_mem_rootsSet L he hθ, ← gamma_val_pow]
  have hle : (1 : Gamma M) ≤ L.ratValue (1 / (e : ℚ)) ^ j := by
    induction j with
    | zero => rw [pow_zero]
    | succ j ih =>
      rw [pow_succ]
      exact (one_mul (1 : Gamma M)).symm.le.trans (mul_le_mul' ih (one_lt_ratValue_inv_nat L e he).le)
  exact hle

omit [CharZero (VF M)] in
/-- Monotonicity of multiplication on `GammaInfinity M`: if `γ₁ ≤ vfValue x` and `γ₂ ≤ vfValue y`,
then `γ₁ * γ₂ ≤ vfValue (x * y)`. -/
theorem gamma_mul_le_vfValue_mul {γ₁ γ₂ : Gamma M} {x y : VF M}
    (hx : γ₁.val ≤ vfValue x) (hy : γ₂.val ≤ vfValue y) :
    (γ₁ * γ₂).val ≤ vfValue (x * y) := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_mul]
    exact (gamma_lt_value_zero (γ₁ * γ₂)).le
  by_cases hy0 : y = 0
  · subst hy0
    rw [mul_zero]
    exact (gamma_lt_value_zero (γ₁ * γ₂)).le
  have h1 : γ₁ ≤ finiteValue x hx0 := hx
  have h2 : γ₂ ≤ finiteValue y hy0 := hy
  have hmul : γ₁ * γ₂ ≤ finiteValue x hx0 * finiteValue y hy0 := mul_le_mul' h1 h2
  change (γ₁ * γ₂).val ≤ vfValue (x * y)
  rw [vfValue_mul]
  exact hmul

omit [CharZero (VF M)] in
/-- Strict variant: `γ₁ < vfValue x` and `γ₂ ≤ vfValue y` implies `γ₁ * γ₂ < vfValue (x * y)`. -/
theorem gamma_mul_lt_vfValue_mul {γ₁ γ₂ : Gamma M} {x y : VF M}
    (hx : γ₁.val < vfValue x) (hy : γ₂.val ≤ vfValue y) :
    (γ₁ * γ₂).val < vfValue (x * y) := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_mul]
    exact gamma_lt_value_zero (γ₁ * γ₂)
  by_cases hy0 : y = 0
  · subst hy0
    rw [mul_zero]
    exact gamma_lt_value_zero (γ₁ * γ₂)
  have h1 : γ₁ < finiteValue x hx0 := hx
  have h2 : γ₂ ≤ finiteValue y hy0 := hy
  have hmul : γ₁ * γ₂ < finiteValue x hx0 * finiteValue y hy0 :=
    mul_lt_mul_of_lt_of_le h1 h2
  change (γ₁ * γ₂).val < vfValue (x * y)
  rw [vfValue_mul]
  exact hmul

/-! ### Definable VF arithmetic codes for powers and sums -/

/-- Raw LRV code for `a ^ k` in `VF`. -/
def vfPowCode (a : M) : ℕ → M
  | 0 => Structure.funMap (L := LRV) Fn.vfOne Fin.elim0
  | k + 1 => iVFMul (vfPowCode a k) a

omit [CharZero (VF M)] in
/-- `vfPowCode` represents powers in `VF M`. -/
theorem vfPowCode_val (a : VF M) : ∀ k : ℕ, (a ^ k).val = vfPowCode a.val k
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ, vfPowCode, ← vfPowCode_val a k]
    rfl

omit [CharZero (VF M)] in
/-- `vfPowCode` of a definable function is definable. -/
theorem vfPowCode_definable {I : Type} {S : Set M} {F : (I → M) → M} (hF : S.DefinableFun LRV F) :
    ∀ k : ℕ, S.DefinableFun LRV (fun z => vfPowCode (F z) k)
  | 0 => by
    have hf := (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfOne).of_empty (A := S)
    have hcomp := hf.comp (g := fun (_ : I → M) (i : Fin 0) => i.elim0) (fun i => i.elim0)
    convert hcomp using 1
    funext z
    exact congrArg (Structure.funMap (L := LRV) Fn.vfOne) (funext fun i => i.elim0)
  | k + 1 => scalarMulCode_definable (vfPowCode_definable hF k) hF

/-- Raw LRV code for a finite sum over `Fin m`. -/
def vfSumCode : {m : ℕ} → (Fin m → M) → M
  | 0, _ => Structure.funMap (L := LRV) Fn.vfZero Fin.elim0
  | _ + 1, f => iVFAdd (vfSumCode (fun j => f j.castSucc)) (f (Fin.last _))

omit [CharZero (VF M)] in
/-- `vfSumCode` represents `Finset.sum` over `Fin m` in `VF M`. -/
theorem vfSumCode_val : ∀ {m : ℕ} (f : Fin m → VF M),
    (∑ j : Fin m, f j).val = vfSumCode (fun j => (f j).val)
  | 0, _ => rfl
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc, vfSumCode, ← vfSumCode_val (fun j : Fin m => f j.castSucc)]
    rfl

omit [CharZero (VF M)] in
/-- `vfSumCode` of a definable tuple of functions is definable. -/
theorem vfSumCode_definable {I : Type} {S : Set M} :
    ∀ {m : ℕ} {F : Fin m → (I → M) → M}, (∀ j, S.DefinableFun LRV (F j)) →
      S.DefinableFun LRV (fun z => vfSumCode (fun j => F j z))
  | 0, _, _ => by
    have hf := (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfZero).of_empty (A := S)
    have hcomp := hf.comp (g := fun (_ : I → M) (i : Fin 0) => i.elim0) (fun i => i.elim0)
    convert hcomp using 1
    funext z
    exact congrArg (Structure.funMap (L := LRV) Fn.vfZero) (funext fun i => i.elim0)
  | m + 1, F, hF =>
    scalarAddCode_definable (vfSumCode_definable (fun j => hF j.castSucc)) (hF (Fin.last m))

/-- Raw LRV code for `evalRootsAux e n`. -/
def evalRootsCode (e n : ℕ) (x : Fin (e * n) → M) (θ : M) (i : Fin n) : M :=
  vfSumCode (fun j : Fin e => iVFMul (x (finProdFinEquiv (j, i))) (vfPowCode θ (j : ℕ)))

omit [CharZero (VF M)] in
/-- `evalRootsCode` agrees with `evalRootsAux` on `VF M` points. -/
theorem evalRootsCode_val (e n : ℕ) (x : Fin (e * n) → VF M) (θ : VF M) (i : Fin n) :
    (evalRootsAux e n x θ i).val = evalRootsCode e n (fun k => (x k).val) θ.val i := by
  unfold evalRootsAux evalRootsCode
  rw [vfSumCode_val]
  congr 1
  funext j
  rw [← vfPowCode_val θ (j : ℕ)]
  rfl

omit [CharZero (VF M)] in
/-- `evalRootsCode` is definable as a function of `(x, θ)`. -/
theorem evalRootsCode_definable {I : Type} {S : Set M} (e n : ℕ)
    {X : Fin (e * n) → (I → M) → M} (hX : ∀ k, S.DefinableFun LRV (X k))
    {Θ : (I → M) → M} (hΘ : S.DefinableFun LRV Θ) (i : Fin n) :
    S.DefinableFun LRV (fun z => evalRootsCode e n (fun k => X k z) (Θ z) i) :=
  vfSumCode_definable fun j =>
    scalarMulCode_definable (hX (finProdFinEquiv (j, i))) (vfPowCode_definable hΘ (j : ℕ))

omit [M ⊨ Axioms.ACVF] [CharZero (VF M)] in
/-- `iVF` predicate is definable over any parameter set `S`. -/
theorem iVF_definable {I : Type} (S : Set M) {F : (I → M) → M} (hF : S.DefinableFun LRV F) :
    S.Definable LRV {z | iVF (F z)} := by
  have h1 : S.Definable LRV {w : Fin 1 → M | iVF (w 0)} :=
    (definableAt_sort (M := M) S .vf).raw_definable
  exact h1.preimage_map (F := fun z (_ : Fin 1) => F z) (fun _ => hF)

omit [M ⊨ Axioms.ACVF] [CharZero (VF M)] in
/-- `iRV` predicate is definable over any parameter set `S`. -/
theorem iRV_definable {I : Type} (S : Set M) {F : (I → M) → M} (hF : S.DefinableFun LRV F) :
    S.Definable LRV {z | iRV (F z)} := by
  have h1 : S.Definable LRV {w : Fin 1 → M | iRV (w 0)} :=
    (definableAt_sort (M := M) S .rv).raw_definable
  exact h1.preimage_map (F := fun z (_ : Fin 1) => F z) (fun _ => hF)

omit [CharZero (VF M)] in
/-- Constant `L.t.val` is definable over `L.S.base`. -/
theorem t_const_definable {I : Type} :
    (L.S.base : Set M).DefinableFun LRV (fun _ : I → M => L.t.val) :=
  LRV.definableFun_const _ ((L.base_vf L.t).mpr ⟨laurentT k, rfl⟩)

omit [CharZero (VF M)] in
/-- The condition `iVF (Θ z) ∧ vfPowCode (Θ z) e = L.t.val` is definable over `L.S.base`. -/
theorem isRootCode_definable {I : Type} (e : ℕ) {Θ : (I → M) → M}
    (hΘ : (L.S.base : Set M).DefinableFun LRV Θ) :
    (L.S.base : Set M).Definable LRV {z | iVF (Θ z) ∧ vfPowCode (Θ z) e = L.t.val} :=
  (iVF_definable (L.S.base : Set M) hΘ).inter
    ((vfPowCode_definable hΘ e).ofPred_eq (t_const_definable L))

/-! ### Carrier `R_e(A)`: definability, boundedness, and cutoff invariance -/

/-- The carrier set of `R_e(𝐀)` in `Mixed M (e * n) 0`. -/
def ramCarrierSet (e : ℕ) {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) :
    Set (Mixed M (e * n) 0) :=
  {p | ∀ θ ∈ rootsSet L e, ∃ s, (evalRootsAux e n p.1 θ, s) ∈ A.carrier.carrier}

omit [CharZero (VF M)] in
/-- Definability of `ramCarrierSet L e A` over `L.S.base`. -/
theorem ramCarrier_definable (e : ℕ) {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    (hA : A.labels = 0) :
    (rawMixedSpace (M := M) (e * n) 0).Definable (L.S.base : Set M) (ramCarrierSet L e A) := by
  let P := rawMixedSpace (M := M) (e * n) 0
  let PA := rawMixedSpace (M := M) n A.labels
  let I := Fin (e * n) ⊕ Fin 0
  let evalMap (z : I ⊕ Fin 1 → M) : Fin n ⊕ Fin A.labels → M :=
    Sum.elim (fun i => evalRootsCode e n (fun k => z (.inl (.inl k))) (z (.inr 0)) i)
      (fun j => (hA ▸ j).elim0)
  have hevalMap : (L.S.base : Set M).DefinableMap LRV evalMap := by
    intro idx
    cases idx with
    | inl i =>
      exact evalRootsCode_definable (S := (L.S.base : Set M)) e n
        (fun k => Set.DefinableFun.proj (L := LRV) (i := Sum.inl (Sum.inl k)))
        (Set.DefinableFun.proj (L := LRV) (i := Sum.inr (0 : Fin 1))) i
    | inr j => exact (hA ▸ j).elim0
  have hroot : (L.S.base : Set M).Definable LRV
      {z : I ⊕ Fin 1 → M | iVF (z (.inr 0)) ∧ vfPowCode (z (.inr 0)) e = L.t.val} :=
    isRootCode_definable L e (Set.DefinableFun.proj LRV)
  have hApre : (L.S.base : Set M).Definable LRV (evalMap ⁻¹' PA.preimage A.carrier.carrier) :=
    A.carrier.definable.preimage_map hevalMap
  have hbad : (L.S.base : Set M).Definable LRV
      {z : I ⊕ Fin 1 → M |
        (iVF (z (.inr 0)) ∧ vfPowCode (z (.inr 0)) e = L.t.val) ∧
          evalMap z ∉ PA.preimage A.carrier.carrier} :=
    hroot.inter hApre.compl
  have hgood := (P.definable_domain (L.S.base : Set M)).inter hbad.exists_of_finite.compl
  change (L.S.base : Set M).Definable LRV (P.preimage (ramCarrierSet L e A))
  convert hgood using 1
  ext z
  change (∃ hz : z ∈ P.domain, P.decode ⟨z, hz⟩ ∈ ramCarrierSet L e A) ↔
    z ∈ P.domain ∧ ¬ ∃ w : Fin 1 → M,
      (iVF (w 0) ∧ vfPowCode (w 0) e = L.t.val) ∧
        evalMap (Sum.elim z w) ∉ PA.preimage A.carrier.carrier
  have heq_mem : ∀ (hz : z ∈ P.domain) (θ : VF M),
      evalMap (Sum.elim z ![θ.val]) ∈ PA.preimage A.carrier.carrier ↔
        ∃ s, (evalRootsAux e n (P.decode ⟨z, hz⟩).1 θ, s) ∈ A.carrier.carrier := by
    intro hz θ
    let x : Fin (e * n) → VF M := (P.decode ⟨z, hz⟩).1
    have hxz : ∀ k : Fin (e * n), (x k).val = z (.inl k) := fun k =>
      congrFun (mixedValues_decode (M := M) ⟨z, hz⟩) (.inl k)
    have hev : evalMap (Sum.elim z ![θ.val]) = mixedValues (evalRootsAux e n x θ, zeroRV hA) := by
      funext idx
      cases idx with
      | inl i =>
        change evalRootsCode e n (fun k => z (.inl k)) θ.val i = (evalRootsAux e n x θ i).val
        rw [evalRootsCode_val]
        congr 1
        funext k
        exact (hxz k).symm
      | inr j => exact (hA ▸ j).elim0
    rw [hev]
    constructor
    · rintro ⟨hdom, hmem⟩
      refine ⟨zeroRV hA, ?_⟩
      simpa only [PA, decode_mixedValues] using hmem
    · rintro ⟨s, hs⟩
      rw [zeroRV_eq hA s] at hs
      refine ⟨mixedValues_mem_domain _, ?_⟩
      simpa only [PA, decode_mixedValues] using hs
  constructor
  · rintro ⟨hz, hram⟩
    refine ⟨hz, ?_⟩
    rintro ⟨w, ⟨hwvf, hwpow⟩, hnot⟩
    let θ : VF M := ⟨w 0, hwvf⟩
    have hθ : θ ∈ rootsSet L e := by
      apply Subtype.ext
      rw [vfPowCode_val θ e]
      exact hwpow
    have hw_eq : w = ![θ.val] := funext fun j => by fin_cases j; rfl
    rw [hw_eq] at hnot
    exact hnot ((heq_mem hz θ).mpr (hram θ hθ))
  · rintro ⟨hz, hno⟩
    refine ⟨hz, fun θ hθ => ?_⟩
    by_contra hnot
    apply hno
    refine ⟨![θ.val], ⟨θ.property, ?_⟩, ?_⟩
    · change vfPowCode θ.val e = L.t.val
      rw [← vfPowCode_val θ e]
      exact congrArg Subtype.val hθ
    · exact fun hm => hnot ((heq_mem hz θ).mp hm)

/-- `R_e(A)` is VF-bounded (via invertibility of the Vandermonde matrix at the `e` roots of
`Z^e = t`). -/
theorem ramCarrier_vfBounded (e : ℕ) (he : 1 ≤ e) {n : ℕ}
    (A : DiamondCategory.VFObject (L.S.base : Set M) n) :
    VFBounded (ramCarrierSet L e A) := by
  obtain ⟨γA, hγA⟩ := A.proper.vfBounded
  obtain ⟨r, hr_inj, hr_range⟩ := exists_rootEnum L e he
  let V : Matrix (Fin e) (Fin e) (VF M) := Matrix.vandermonde r
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact hr_inj
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  let W : Matrix (Fin e) (Fin e) (VF M) := V⁻¹
  have hWV : W * V = 1 := Matrix.nonsing_inv_mul V hunit
  -- Collect a lower bound `γW : Gamma M` for all entries of `W`
  let entries : Finset (Fin e × Fin e) := Finset.univ
  have hexW : ∃ γW : Gamma M, ∀ j k : Fin e, γW.val ≤ vfValue (W j k) := by
    let vals : Finset (Gamma M) :=
      entries.image (fun jk => if h : W jk.1 jk.2 = 0 then 1 else finiteValue (W jk.1 jk.2) h)
    have hne : vals.Nonempty :=
      ⟨_, Finset.mem_image.mpr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _, rfl⟩⟩
    refine ⟨vals.min' hne, fun j k => ?_⟩
    by_cases h0 : W j k = 0
    · rw [h0]
      exact (gamma_lt_value_zero _).le
    · have hmem : finiteValue (W j k) h0 ∈ vals :=
        Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, by simp [dite_eq_right h0]⟩
      exact Finset.min'_le vals _ hmem
  obtain ⟨γW, hγW⟩ := hexW
  refine ⟨γW * γA, fun p hp idx => ?_⟩
  let ji := finProdFinEquiv.symm idx
  let j : Fin e := ji.1
  let i : Fin n := ji.2
  have hidx : finProdFinEquiv (j, i) = idx := Equiv.apply_symm_apply finProdFinEquiv idx
  let v : Fin e → VF M := fun m => p.1 (finProdFinEquiv (m, i))
  have hVv : ∀ k : Fin e, (V *ᵥ v) k = evalRootsAux e n p.1 (r k) i := by
    intro k
    simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, evalRootsAux, v]
    refine Finset.sum_congr rfl fun m _ => mul_comm _ _
  have hv_eq : v = W *ᵥ (V *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hWV, Matrix.one_mulVec]
  have hp_eq : p.1 idx = ∑ k : Fin e, W j k * evalRootsAux e n p.1 (r k) i := by
    rw [← hidx]
    change v j = _
    rw [hv_eq, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => by rw [hVv k]
  rw [hp_eq]
  apply le_vfValue_sum
  intro k _
  have hrk : r k ∈ rootsSet L e := hr_range ▸ Set.mem_range_self k
  obtain ⟨s, hs⟩ := hp (r k) hrk
  exact gamma_mul_le_vfValue_mul (hγW j k) (hγA _ hs i)

omit [CharZero (VF M)] in
/-- `R_e(A)` has doubly bounded `RV`-support (vacuously, since it has `0` RV labels). -/
theorem ramCarrier_rvBounded (e : ℕ) {n : ℕ}
    (A : DiamondCategory.VFObject (L.S.base : Set M) n) :
    RVSupportDoublyBounded (ramCarrierSet L e A) :=
  ⟨1, fun _ _ i => i.elim0⟩

/-! ### Form `ω^{R_e}`: definition and definability -/

/-- The form `ω^{R_e}(x) = ∏_{θ ∈ rootsSet L e} ω(P_x(θ))` (extended by `1` outside `A`). -/
def ramFormVal (e : ℕ) {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    (hA : A.labels = 0) (p : Mixed M (e * n) 0) : Gamma M :=
  ∏ᶠ (θ : VF M) (_ : θ ∈ rootsSet L e),
    gammaFormExtension A.form (evalRootsAux e n p.1 θ, zeroRV hA)

/-- Computing `ramFormVal` via any enumeration `r : Fin e → VF M` of `rootsSet L e`. -/
theorem ramFormVal_eq_prod_enum (e : ℕ) (he : 1 ≤ e) {n : ℕ}
    (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0)
    (p : Mixed M (e * n) 0) (r : Fin e → VF M) (hinj : Function.Injective r)
    (hmem : ∀ k, r k ∈ rootsSet L e) :
    ramFormVal L e A hA p =
      ∏ k : Fin e, gammaFormExtension A.form (evalRootsAux e n p.1 (r k), zeroRV hA) := by
  have hrange : Set.range r = rootsSet L e := range_eq_rootsSet_of_injective L e he r hinj hmem
  have hfin := rootsSet_finite L e he
  unfold ramFormVal
  let g : VF M → Gamma M := fun θ => gammaFormExtension A.form (evalRootsAux e n p.1 θ, zeroRV hA)
  change (∏ᶠ (θ : VF M) (_ : θ ∈ rootsSet L e), g θ) = ∏ k : Fin e, g (r k)
  rw [← hfin.coe_toFinset, finprod_mem_coe_finset]
  have hfinset : hfin.toFinset = Finset.univ.image r := by
    ext θ
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    rw [← hrange]
    rfl
  rw [hfinset, Finset.prod_image (fun i _ j _ hij => hinj hij)]

omit [M ⊨ Axioms.ACVF] [CharZero (VF M)] in
/-- `NonzeroRV u` is definable over any parameter set `S`. -/
private theorem nonzeroRV_definable {I : Type} (S : Set M) {F : (I → M) → M}
    (hF : S.DefinableFun LRV F) : S.Definable LRV {z | NonzeroRV (F z)} := by
  have hrv : S.Definable LRV {z | iRV (F z)} := iRV_definable S hF
  have hzero : S.DefinableFun LRV (fun _ : I → M => iRVZero) := by
    have hf := (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvZero).of_empty (A := S)
    have hcomp := hf.comp (g := fun (_ : I → M) (i : Fin 0) => i.elim0) (fun i => i.elim0)
    convert hcomp using 1
    funext z
    exact congrArg (Structure.funMap (L := LRV) Fn.rvZero) (funext fun i => i.elim0)
  have hne : S.Definable LRV {z | F z ≠ iRVZero} := (hF.ofPred_eq hzero).compl
  exact hrv.inter hne

omit [CharZero (VF M)] in
/-- Definability of the product relation `Proper w ∧ codeValue (w 0) = ∏ k, codeValue (w k.succ)`
over `L.S.base`. -/
private theorem rvGammaProd_definable (e : ℕ) :
    (L.S.base : Set M).Definable LRV
      {w : Fin (e + 1) → M |
        Proper w ∧ codeValue (w 0) = ∏ k : Fin e, codeValue (w k.succ)} := by
  let B := L.baseRV
  have hμ : GammaDefinableMaps.MapDefinable B (fun x : Fin e → Gamma M => ∏ k : Fin e, x k) :=
    GammaWeightProfiles.finset_prod_definable B Finset.univ (fun k x => x k)
      (fun k _ => GammaDefinableMaps.projection_definable B k)
  have hraw := (definableOver_iff_normalized_raw (L.S.base : Set M)
    (fun _ : Fin (e + 1) => .rv) _).mp ((GammaParameters.base_empty_iff _ _ _).mp hμ)
  have hnorm := hraw.1
  rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical L.hc] at hnorm
  exact hnorm

/-- The mixed Gamma graph of `ramFormVal` on `ramCarrierSet` is definable over `L.S.base`. -/
theorem ramForm_graph_definable (e : ℕ) (he : 1 ≤ e) {n : ℕ}
    (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0) :
    (L.S.base : Set M).Definable LRV
      (mixedGammaGraph (ramCarrierSet L e A) (ramFormVal L e A hA)) := by
  let X := Fin (e * n + 0) ⊕ Fin 1
  let W := Fin e ⊕ Fin e
  have hVF_x : (L.S.base : Set M).Definable LRV
      {z : X ⊕ W → M | ∀ k : Fin (e * n), iVF (z (.inl (.inl (Fin.castAdd 0 k))))} := by
    convert Set.definable_iInter_of_finite (fun k : Fin (e * n) =>
      iVF_definable (L.S.base : Set M)
        (Set.DefinableFun.proj (L := LRV) (i := Sum.inl (Sum.inl (Fin.castAdd 0 k))))) using 1
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  have hRoots : (L.S.base : Set M).Definable LRV
      {z : X ⊕ W → M | ∀ k : Fin e,
        iVF (z (.inr (.inl k))) ∧ vfPowCode (z (.inr (.inl k))) e = L.t.val} := by
    convert Set.definable_iInter_of_finite (fun k : Fin e =>
      isRootCode_definable L e (Set.DefinableFun.proj (L := LRV) (i := Sum.inr (Sum.inl k)))) using 1
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  have hDist : (L.S.base : Set M).Definable LRV
      {z : X ⊕ W → M | ∀ p : Fin e × Fin e, p.1 ≠ p.2 →
        z (.inr (.inl p.1)) ≠ z (.inr (.inl p.2))} := by
    have heach (p : Fin e × Fin e) : (L.S.base : Set M).Definable LRV
        {z : X ⊕ W → M | p.1 ≠ p.2 → z (.inr (.inl p.1)) ≠ z (.inr (.inl p.2))} := by
      by_cases hne : p.1 = p.2
      · have heq_univ :
            {z : X ⊕ W → M | p.1 ≠ p.2 → z (.inr (.inl p.1)) ≠ z (.inr (.inl p.2))} =
              {z : X ⊕ W → M | z (.inl (.inr 0)) = z (.inl (.inr 0))} := by
          ext z; simp [hne]
        rw [heq_univ]
        exact (Set.DefinableFun.proj LRV).ofPred_eq (Set.DefinableFun.proj LRV)
      · simp only [hne, ne_eq, not_false_eq_true, forall_const]
        exact ((Set.DefinableFun.proj LRV).ofPred_eq (Set.DefinableFun.proj LRV)).compl
    convert Set.definable_iInter_of_finite heach using 1
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  have hGraphA := gammaFormExtension_graph_definable A.form
  let stepMap (k : Fin e) (z : X ⊕ W → M) : Fin (n + A.labels) ⊕ Fin 1 → M :=
    Sum.elim
      (fun idx =>
        if h : idx.val < n then
          evalRootsCode e n (fun m => z (.inl (.inl (Fin.castAdd 0 m))))
            (z (.inr (.inl k))) ⟨idx.val, h⟩
        else
          ((show A.labels = 0 from hA) ▸ (⟨idx.val - n, by omega⟩ : Fin A.labels)).elim0)
      (fun _ => z (.inr (.inr k)))
  have hstepMap (k : Fin e) : (L.S.base : Set M).DefinableMap LRV (stepMap k) := by
    intro idx
    cases idx with
    | inl j =>
      by_cases h : j.val < n
      · simp only [stepMap, Sum.elim_inl, dite_eq_left h]
        exact evalRootsCode_definable e n (fun m => Set.DefinableFun.proj LRV)
          (Set.DefinableFun.proj LRV) ⟨j.val, h⟩
      · exfalso
        have := j.isLt
        omega
    | inr j => exact Set.DefinableFun.proj LRV
  have hStep (k : Fin e) : (L.S.base : Set M).Definable LRV
      {z : X ⊕ W → M | stepMap k z ∈ mixedGammaGraph A.carrier.carrier (gammaFormExtension A.form)} :=
    hGraphA.preimage_map (hstepMap k)
  have hAllSteps : (L.S.base : Set M).Definable LRV
      {z : X ⊕ W → M | ∀ k : Fin e,
        stepMap k z ∈ mixedGammaGraph A.carrier.carrier (gammaFormExtension A.form)} := by
    convert Set.definable_iInter_of_finite hStep using 1
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  let prodMap (z : X ⊕ W → M) : Fin (e + 1) → M :=
    Fin.cases (z (.inl (.inr 0))) (fun k => z (.inr (.inr k)))
  have hprodMap : (L.S.base : Set M).DefinableMap LRV prodMap := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact Set.DefinableFun.proj LRV
    · exact Set.DefinableFun.proj LRV
  have hProd : (L.S.base : Set M).Definable LRV
      {z : X ⊕ W → M |
        Proper (prodMap z) ∧ codeValue (prodMap z 0) = ∏ k : Fin e, codeValue (prodMap z k.succ)} :=
    (rvGammaProd_definable L e).preimage_map hprodMap
  have hAll := (((hVF_x.inter hRoots).inter hDist).inter hAllSteps).inter hProd
  convert hAll.exists_of_finite using 1
  ext z
  have hstep_eq : ∀ (x : Fin (e * n) → VF M) (θ : Fin e → VF M) (c : Fin e → M) (k : Fin e)
      (hx : mixedTuple (x, Fin.elim0) = z ∘ Sum.inl),
      stepMap k (Sum.elim z (Sum.elim (fun m => (θ m).val) c)) =
        Sum.elim (mixedTuple (evalRootsAux e n x (θ k), zeroRV hA)) (fun _ => c k) := by
    intro x θ c k hx
    funext idx
    cases idx with
    | inl j =>
      have hj : j.val < n := by have := j.isLt; omega
      simp only [stepMap, Sum.elim_inl, dite_eq_left hj, Sum.elim_inr]
      have hxm : ∀ m : Fin (e * n), (x m).val = z (.inl (Fin.castAdd 0 m)) := fun m => by
        have := congrFun hx (Fin.castAdd 0 m)
        simpa only [mixedTuple, Fin.append_left, vfValues, Function.comp_apply] using this
      have hmixed : mixedTuple (evalRootsAux e n x (θ k), zeroRV hA) j =
          (evalRootsAux e n x (θ k) ⟨j.val, hj⟩).val := by
        have hcast : j = Fin.castAdd A.labels ⟨j.val, hj⟩ := Fin.ext rfl
        conv_lhs => rw [hcast]
        simp only [mixedTuple, Fin.append_left, vfValues]
      rw [hmixed, evalRootsCode_val]
      congr 1
      funext m
      exact (hxm m).symm
    | inr j => rfl
  constructor
  · rintro ⟨hzNZ, p, hp, hpx, hγ⟩
    obtain ⟨r, hr_inj, hr_range⟩ := exists_rootEnum L e he
    choose c hc_val using fun k : Fin e =>
      GammaParameters.value_surjective (gammaFormExtension A.form (evalRootsAux e n p.1 (r k), zeroRV hA))
    let w : W → M := Sum.elim (fun k => (r k).val) (fun k => raw (c k))
    refine ⟨w, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · intro k
      have hk := congrFun hpx (Fin.castAdd 0 k)
      simp only [mixedTuple, Fin.append_left, vfValues, Function.comp_apply] at hk
      change iVF (z (.inl (Fin.castAdd 0 k)))
      rw [← hk]
      exact (p.1 k).property
    · intro k
      refine ⟨(r k).property, ?_⟩
      change vfPowCode (r k).val e = L.t.val
      rw [← vfPowCode_val (r k) e]
      have hrk : r k ∈ rootsSet L e := hr_range ▸ Set.mem_range_self k
      exact congrArg Subtype.val hrk
    · intro pair hne hEq
      exact hne (hr_inj (Subtype.ext hEq))
    · intro k
      have hp_eq : p = (p.1, Fin.elim0) := Prod.ext rfl (funext fun i => i.elim0)
      have hpx' : mixedTuple (p.1, Fin.elim0) = z ∘ Sum.inl := by rwa [← hp_eq]
      have hmk : stepMap k (Sum.elim z w) =
          Sum.elim (mixedTuple (evalRootsAux e n p.1 (r k), zeroRV hA)) (fun _ => raw (c k)) :=
        hstep_eq p.1 r (fun k => raw (c k)) k hpx'
      rw [hmk]
      have hrk : r k ∈ rootsSet L e := hr_range ▸ Set.mem_range_self k
      obtain ⟨s, hs⟩ := hp (r k) hrk
      rw [zeroRV_eq hA s] at hs
      refine ⟨⟨raw_rv (c k), raw_ne_zero (c k)⟩, (evalRootsAux e n p.1 (r k), zeroRV hA),
        hs, rfl, ?_⟩
      change codeValue (raw (c k)) = _
      rw [codeValue_raw (c k)]
      exact hc_val k
    · refine ⟨?_, ?_⟩
      · intro j
        refine Fin.cases hzNZ (fun k => ?_) j
        exact ⟨raw_rv (c k), raw_ne_zero (c k)⟩
      · change codeValue (z (.inr 0)) = ∏ k : Fin e, codeValue (raw (c k))
        rw [hγ, ramFormVal_eq_prod_enum L e he A hA p r hr_inj (fun k => hr_range ▸ Set.mem_range_self k)]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [codeValue_raw (c k), hc_val k]
  · rintro ⟨w, ⟨⟨⟨⟨hvf, hroots⟩, hdist⟩, hsteps⟩, hprod⟩⟩
    have hzNZ : NonzeroRV (z (.inr 0)) := hprod.1 0
    let x : Fin (e * n) → VF M := fun k => ⟨z (.inl (Fin.castAdd 0 k)), hvf k⟩
    let p : Mixed M (e * n) 0 := (x, Fin.elim0)
    have hpx : mixedTuple p = z ∘ Sum.inl := by
      funext idx
      refine Fin.addCases (fun k => ?_) (fun j => j.elim0) idx
      simp only [mixedTuple, Fin.append_left, vfValues, Function.comp_apply, p, x]
    let r : Fin e → VF M := fun k => ⟨w (.inl k), (hroots k).1⟩
    have hr_mem : ∀ k, r k ∈ rootsSet L e := fun k => by
      apply Subtype.ext
      rw [vfPowCode_val (r k) e]
      exact (hroots k).2
    have hr_inj : Function.Injective r := fun i j hij => by
      by_contra hne
      exact hdist (i, j) hne (congrArg Subtype.val hij)
    have hr_range : Set.range r = rootsSet L e :=
      range_eq_rootsSet_of_injective L e he r hr_inj hr_mem
    have hstep_at : ∀ k : Fin e,
        (evalRootsAux e n x (r k), zeroRV hA) ∈ A.carrier.carrier ∧
          codeValue (w (.inr k)) = gammaFormExtension A.form (evalRootsAux e n x (r k), zeroRV hA) := by
      intro k
      have hk := hsteps k
      have hw_eq : w = Sum.elim (fun m => (r m).val) (fun m => w (.inr m)) := by
        funext u; cases u <;> rfl
      rw [hw_eq, hstep_eq x r (fun m => w (.inr m)) k hpx] at hk
      obtain ⟨_, q, hq, hqeq, hqval⟩ := hk
      have hq' : q = (evalRootsAux e n x (r k), zeroRV hA) := mixedTuple_injective hqeq
      rw [hq'] at hq hqval
      exact ⟨hq, hqval⟩
    have hp : p ∈ ramCarrierSet L e A := by
      intro θ hθ
      rw [← hr_range] at hθ
      obtain ⟨k, rfl⟩ := hθ
      exact ⟨zeroRV hA, (hstep_at k).1⟩
    refine ⟨hzNZ, p, hp, hpx, ?_⟩
    rw [ramFormVal_eq_prod_enum L e he A hA p r hr_inj hr_mem]
    change codeValue (prodMap (Sum.elim z w) 0) = _
    rw [hprod.2]
    refine Finset.prod_congr rfl fun k _ => (hstep_at k).2

/-! ### Named radii and cutoff invariance for `R_e(𝐀)` -/

omit [CharZero (VF M)] in
/-- `(codeValue a).val = Values.vrv ⟨a, ha.1⟩` for `NonzeroRV a`. -/
private theorem codeValue_val_eq {a : M} (ha : NonzeroRV a) :
    (codeValue a).val = Values.vrv ⟨a, ha.1⟩ := by
  let c : Code (M := M) := ⟨⟨a, ha.1⟩, ha.2⟩
  have hc : codeValue a = GammaParameters.value c := codeValue_raw c
  rw [hc]
  rfl

omit [CharZero (VF M)] in
/-- `L.vt ^ N` is named over `L.S.base` for every integer `N : ℤ`. -/
theorem namedRadii_vt_zpow (m : ℕ) (N : ℤ) :
    NamedRadii (L.S.base : Set M) Fin.elim0 (fun _ : Fin m => L.vt ^ N) := by
  intro _
  let x : VF M := L.ι (HahnSeries.single N 1)
  have hx0 : x ≠ 0 := (map_ne_zero L.ι).mpr (HahnSeries.single_ne_zero one_ne_zero)
  have hxmem : x.val ∈ L.S.base := (L.base_vf x).mpr ⟨HahnSeries.single N 1, rfl⟩
  let u : RVInfinity M := rv M x
  have humem : u.val ∈ L.S.base :=
    L.S.base.fun_mem Fn.rvMap ![x.val] (fun j => by rw [Fin.eq_zero j]; exact hxmem)
  have hu0 : u ≠ rvZero M := by
    intro h
    exact hx0 ((rv_eq_zero_iff x).mp h)
  have huNZ : NonzeroRV u.val := ⟨u.property, fun h => hu0 (Subtype.ext h)⟩
  have hcode : codeValue u.val = L.vt ^ N := by
    have hvf : vfValue x = (L.vt ^ N).val := by
      rw [L.vfValue_iota_eq _ (HahnSeries.single_ne_zero one_ne_zero),
        HahnSeries.order_single one_ne_zero]
    apply Subtype.ext
    rw [codeValue_val_eq huNZ]
    exact hvf
  let S' := (L.S.base : Set M) ∪ Set.range (rvValues (Fin.elim0 : Fin 0 → RVInfinity M))
  have hconst : S'.DefinableFun LRV (fun _ : Fin 1 → M => u.val) :=
    LRV.definableFun_const _ (Or.inl humem)
  have h1 := nonzeroRV_definable S' (Set.DefinableFun.proj (L := LRV) (i := (0 : Fin 1)))
  have h2 := rvCode_compare_definable (S := S') (Set.DefinableFun.proj (L := LRV) (i := (0 : Fin 1))) hconst
  have h3 := rvCode_compare_definable (S := S') hconst (Set.DefinableFun.proj (L := LRV) (i := (0 : Fin 1)))
  convert (h1.inter (h2.inter h3)) using 1
  ext z
  change z 0 ∈ Values.gammaPullback {L.vt ^ N} ↔ NonzeroRV (z 0) ∧ iLe (z 0) u.val ∧ iLe u.val (z 0)
  constructor
  · intro hz
    have hzNZ : NonzeroRV (z 0) := ⟨hz.1, hz.2.1⟩
    have hzeq : codeValue (z 0) = codeValue u.val := by
      rw [hcode]
      exact (GammaParameters.gammaPullback_mem_codeValue_iff _ _ hzNZ).mp hz
    refine ⟨hzNZ, ?_, ?_⟩
    · have hle : Values.vrv ⟨z 0, hzNZ.1⟩ ≤ Values.vrv u := by
        rw [← codeValue_val_eq hzNZ, ← codeValue_val_eq huNZ, hzeq]
      exact (Values.vrv_le_iff _ _).mp hle
    · have hle : Values.vrv u ≤ Values.vrv ⟨z 0, hzNZ.1⟩ := by
        rw [← codeValue_val_eq hzNZ, ← codeValue_val_eq huNZ, hzeq]
      exact (Values.vrv_le_iff _ _).mp hle
  · rintro ⟨hzNZ, h12, h21⟩
    apply (GammaParameters.gammaPullback_mem_codeValue_iff _ _ hzNZ).mpr
    rw [← hcode]
    apply Subtype.ext
    rw [codeValue_val_eq hzNZ, codeValue_val_eq huNZ]
    exact le_antisymm ((Values.vrv_le_iff _ _).mpr h12) ((Values.vrv_le_iff _ _).mpr h21)

omit [CharZero (VF M)] in
/-- If `x` and `y` are congruent modulo `L.vt ^ N`, then `evalRootsAux e n x θ` and
`evalRootsAux e n y θ` differ by an element of valuation `> L.vt ^ N` for every root `θ`. -/
theorem evalRootsAux_sub_gt {e n : ℕ} (he : 1 ≤ e) {N : ℤ}
    {x y : Fin (e * n) → VF M} (hxy : Congruent (fun _ => L.vt ^ N) x y)
    {θ : VF M} (hθ : θ ∈ rootsSet L e) (i : Fin n) :
    (L.vt ^ N).val < vfValue (evalRootsAux e n y θ i - evalRootsAux e n x θ i) := by
  have hsub : evalRootsAux e n y θ i - evalRootsAux e n x θ i =
      ∑ j : Fin e, (y (finProdFinEquiv (j, i)) - x (finProdFinEquiv (j, i))) * θ ^ (j : ℕ) := by
    unfold evalRootsAux
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsub]
  apply lt_vfValue_sum
  intro j _
  have h1 : (L.vt ^ N).val < vfValue (y (finProdFinEquiv (j, i)) - x (finProdFinEquiv (j, i))) :=
    hxy.symm (finProdFinEquiv (j, i))
  have h2 : (1 : Gamma M).val ≤ vfValue (θ ^ (j : ℕ)) :=
    one_le_vfValue_root_pow L he hθ (j : ℕ)
  simpa only [mul_one] using gamma_mul_lt_vfValue_mul h1 h2

/-- A cutoff `N` of `𝐀` gives `AlphaInvariant (fun _ => L.vt ^ N)` for `R_e(A)` and covariance of
`ω^{R_e}`. -/
theorem ram_cutoff_invariance (e : ℕ) (he : 1 ≤ e) {n : ℕ}
    (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0)
    {l N : ℤ} (hcut : L.IsCutoff A l N) :
    AlphaInvariant (fun _ : Fin (e * n) => L.vt ^ N) (vfFibre (ramCarrierSet L e A) Fin.elim0) ∧
    ∀ (x y : Fin (e * n) → VF M),
      (x, Fin.elim0) ∈ ramCarrierSet L e A → (y, Fin.elim0) ∈ ramCarrierSet L e A →
      Congruent (fun _ => L.vt ^ N) x y →
      ramFormVal L e A hA (x, Fin.elim0) = ramFormVal L e A hA (y, Fin.elim0) := by
  have hstep : ∀ (x y : Fin (e * n) → VF M) (hxy : Congruent (fun _ => L.vt ^ N) x y)
      (θ : VF M) (hθ : θ ∈ rootsSet L e),
      ((evalRootsAux e n x θ, zeroRV hA) ∈ A.carrier.carrier ↔
        (evalRootsAux e n y θ, zeroRV hA) ∈ A.carrier.carrier) ∧
      ∀ (hx : (evalRootsAux e n x θ, zeroRV hA) ∈ A.carrier.carrier)
        (hy : (evalRootsAux e n y θ, zeroRV hA) ∈ A.carrier.carrier),
        gammaMapValue A.form ⟨_, hx⟩ = gammaMapValue A.form ⟨_, hy⟩ := by
    intro x y hxy θ hθ
    let d : Fin n → VF M := fun i => evalRootsAux e n y θ i - evalRootsAux e n x θ i
    have hd : ∀ i, (L.vt ^ N).val ≤ vfValue (d i) := fun i =>
      (evalRootsAux_sub_gt L he hxy hθ i).le
    have hadd : evalRootsAux e n x θ + d = evalRootsAux e n y θ := by
      funext i; simp [d]
    have hc := hcut.2.2 (evalRootsAux e n x θ) d (zeroRV hA) hd
    rw [hadd] at hc
    exact hc
  refine ⟨fun x y hxy => ?_, fun x y hx hy hxy => ?_⟩
  · constructor
    · intro hx θ hθ
      obtain ⟨s, hs⟩ := hx θ hθ
      rw [zeroRV_eq hA s] at hs
      exact ⟨zeroRV hA, ((hstep x y hxy θ hθ).1).mp hs⟩
    · intro hy θ hθ
      obtain ⟨s, hs⟩ := hy θ hθ
      rw [zeroRV_eq hA s] at hs
      exact ⟨zeroRV hA, ((hstep x y hxy θ hθ).1).mpr hs⟩
  · obtain ⟨r, hr_inj, hr_range⟩ := exists_rootEnum L e he
    rw [ramFormVal_eq_prod_enum L e he A hA (x, Fin.elim0) r hr_inj (fun k => hr_range ▸ Set.mem_range_self k),
      ramFormVal_eq_prod_enum L e he A hA (y, Fin.elim0) r hr_inj (fun k => hr_range ▸ Set.mem_range_self k)]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hrk : r k ∈ rootsSet L e := hr_range ▸ Set.mem_range_self k
    obtain ⟨sx, hsx⟩ := hx (r k) hrk
    obtain ⟨sy, hsy⟩ := hy (r k) hrk
    rw [zeroRV_eq hA sx] at hsx
    rw [zeroRV_eq hA sy] at hsy
    rw [gammaFormExtension_at A.form ⟨_, hsx⟩, gammaFormExtension_at A.form ⟨_, hsy⟩]
    exact (hstep x y hxy (r k) hrk).2 hsx hsy

/-! ### Construction of `ramObjectAux` -/

/-- The restriction-of-scalars object `R_e(𝐀)` of `μVF^⋄[en]` over `K`. -/
def ramObjectAux (e : ℕ) (he : 2 ≤ e) {n : ℕ}
    (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0) :
    DiamondCategory.VFObject (L.S.base : Set M) (e * n) :=
  let he1 : 1 ≤ e := by omega
  let carrier : DefSet (rawMixedSpace (M := M) (e * n) 0) (L.S.base : Set M) :=
    ⟨ramCarrierSet L e A, ramCarrier_definable L e A hA⟩
  let form := gammaFormMap carrier (ramFormVal L e A hA) (ramForm_graph_definable L e he1 A hA)
  { labels := 0
    carrier := carrier
    form := form
    proper := by
      obtain ⟨l, N, hcut⟩ := L.exists_cutoff A
      refine ⟨carrier.definable, ramCarrier_vfBounded L e he1 A, ramCarrier_rvBounded L e A, ?_⟩
      intro t
      have ht : t = Fin.elim0 := funext fun i => i.elim0
      subst ht
      exact ⟨fun _ => L.vt ^ N, namedRadii_vt_zpow L (e * n) N,
        (ram_cutoff_invariance L e he1 A hA hcut).1⟩
    formCovariant := by
      obtain ⟨l, N, hcut⟩ := L.exists_cutoff A
      intro t
      have ht : t = Fin.elim0 := funext fun i => i.elim0
      subst ht
      refine ⟨fun _ => L.vt ^ N, namedRadii_vt_zpow L (e * n) N, fun x y hx hy hxy => ?_⟩
      exact (ram_cutoff_invariance L e he1 A hA hcut).2 x y hx hy hxy
    finiteRV := fun _ => Set.toFinite _ }

/-- `ramObjectAux` has `0` RV labels. -/
theorem ramObjectAux_labels (e : ℕ) (he : 2 ≤ e) {n : ℕ}
    (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0) :
    (ramObjectAux L e he A hA).labels = 0 := rfl

/-- Membership characterization for `ramObjectAux`. -/
theorem ramObjectAux_mem (e : ℕ) (he : 2 ≤ e) {n : ℕ}
    (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0)
    (x : Fin (e * n) → VF M) :
    (∃ s, (x, s) ∈ (ramObjectAux L e he A hA).carrier.carrier) ↔
      ∀ θ ∈ rootsSet L e, ∃ s, (evalRootsAux e n x θ, s) ∈ A.carrier.carrier := by
  constructor
  · rintro ⟨s, hs⟩
    exact hs
  · intro h
    exact ⟨Fin.elim0, h⟩

/-- Form formula for `ramObjectAux`. -/
theorem ramObjectAux_form (e : ℕ) (he : 2 ≤ e) {n : ℕ}
    (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0)
    (p : (ramObjectAux L e he A hA).carrier) :
    ∃ hp : ∀ θ ∈ rootsSet L e, ∃ s, (evalRootsAux e n p.1.1 θ, s) ∈ A.carrier.carrier,
      gammaMapValue (ramObjectAux L e he A hA).form p =
        ∏ᶠ (θ : VF M) (hθ : θ ∈ rootsSet L e),
          gammaMapValue A.form ⟨(evalRootsAux e n p.1.1 θ, (hp θ hθ).choose), (hp θ hθ).choose_spec⟩ := by
  refine ⟨p.property, ?_⟩
  change ramFormVal L e A hA p.val = _
  unfold ramFormVal
  apply finprod_congr
  intro θ
  apply finprod_congr
  intro hθ
  have hzero : (p.property θ hθ).choose = zeroRV hA := zeroRV_eq hA _
  have hmem : (evalRootsAux e n p.1.1 θ, zeroRV hA) ∈ A.carrier.carrier := by
    rw [← hzero]
    exact (p.property θ hθ).choose_spec
  rw [gammaFormExtension_at A.form ⟨_, hmem⟩]
  have hsub : (⟨(evalRootsAux e n p.1.1 θ, zeroRV hA), hmem⟩ : A.carrier) =
      ⟨(evalRootsAux e n p.1.1 θ, (p.property θ hθ).choose), (p.property θ hθ).choose_spec⟩ :=
    Subtype.ext (Prod.ext rfl hzero.symm)
  exact congrArg (gammaMapValue A.form) hsub

end RamifiedAux

end SpecializingHK.PaperIII.Section4
