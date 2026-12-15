import SpecializingHK.PaperIII.Section4.FiniteField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Finite-field realizations of the example after Proposition 4.17. -/

set_option autoImplicit false

open scoped Classical

noncomputable section

namespace SpecializingHK.PaperIII.Section4

variable {R : Subring ℚ}

/-- The model of the zero locus of the polynomial `X^2 + 1`, with zero phase. -/
def exampleYModel (R : Subring ℚ) : PresModel R 0 :=
  ⟨1, [⟨[MvPolynomial.X 0 ^ 2 + 1], 1⟩], 0⟩

/-- The carrier of the model is the zero locus of `X^2 + 1` over the rationals. -/
theorem exampleYModel_carrier :
    (exampleYModel R).carrier =
      {x | (MvPolynomial.X 0 ^ 2 + 1 : MvPolynomial (Fin (0 + 1)) ℚ) ∈ x.asIdeal} := by
  ext x
  change Aff ℚ (0 + 1) at x
  change (∃ c ∈ ([⟨[MvPolynomial.X 0 ^ 2 + 1], 1⟩] : List (LCPiece R (0 + 1))),
    (∀ q ∈ c.eqs, MvPolynomial.map R.subtype q ∈ x.asIdeal) ∧
      MvPolynomial.map R.subtype c.neq ∉ x.asIdeal) ↔
    (MvPolynomial.X 0 ^ 2 + 1 : MvPolynomial (Fin (0 + 1)) ℚ) ∈ x.asIdeal
  simp [x.isPrime.one_notMem]

private theorem exampleYModel_T {F : Type} [Field F] [Fintype F]
    (φ : R →+* F) (ψ : AddChar F ℂ) :
    (exampleYModel R).T φ ψ Fin.elim0 =
      ∑ x : F, if x ^ 2 + 1 = 0 then (1 : ℂ) else 0 := by
  classical
  unfold PresModel.T exampleYModel
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) F)
  intro x
  simp [PresModel.points, Equiv.funUnique]

variable {p : ℕ} [Fact p.Prime]

/-- For a prime congruent to three modulo four, the zero locus has no points over the prime field. -/
theorem exampleYModel_T_zmod (hp : p % 4 = 3) (φ : R →+* ZMod p) (ψ : AddChar (ZMod p) ℂ) :
    (exampleYModel R).T φ ψ Fin.elim0 = 0 := by
  classical
  rw [exampleYModel_T]
  apply Finset.sum_eq_zero
  intro x _
  apply ite_eq_right
  intro hx
  have hs : IsSquare (-1 : ZMod p) := ⟨x, by simpa [pow_two] using (eq_neg_of_add_eq_zero_left hx).symm⟩
  exact (FiniteField.isSquare_neg_one_iff.mp hs) (by rwa [ZMod.card])

local notation "E" => GaloisField p 2
local notation "ι" => algebraMap (ZMod p) E
local notation "Fr" => FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E

/-- A finite prime field admits a nontrivial complex additive character. -/
theorem exists_zmod_character (p : ℕ) [Fact p.Prime] : ∃ ψ : AddChar (ZMod p) ℂ, ψ ≠ 1 := by
  have hζ := Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero
  let ψ := AddChar.zmodChar p hζ.pow_eq_one
  exact ⟨ψ, by
    simpa [ψ] using (AddChar.zmodChar_primitive_of_primitive_root p hζ) (one_ne_zero : (1 : ZMod p) ≠ 0)⟩

/-- The additive character obtained by composing the given character with the quadratic trace. -/
def traceCharacter (ψ : AddChar (ZMod p) ℂ) : AddChar E ℂ :=
  ψ.compAddMonoidHom (Algebra.trace (ZMod p) E).toAddMonoidHom

/-- Multiplying the input of a nontrivial character by two preserves nontriviality in odd characteristic. -/
theorem doubleCharacter_ne_one (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 1)
    (h₂ : (2 : ZMod p) ≠ 0) : ψ.mulShift 2 ≠ 1 :=
  (AddChar.IsPrimitive.of_ne_one hψ) h₂

private theorem traceCharacter_base (ψ : AddChar (ZMod p) ℂ) (x : ZMod p) :
    traceCharacter ψ (ι x) = ψ.mulShift 2 x := by
  simp [traceCharacter, GaloisField.finrank p (by decide : (2 : ℕ) ≠ 0),
    AddChar.mulShift_apply, two_mul]

/-- The trace character of a nontrivial character remains nontrivial in odd characteristic. -/
theorem traceCharacter_ne_one (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 1)
    (h₂ : (2 : ZMod p) ≠ 0) : traceCharacter ψ ≠ 1 := by
  intro hh
  apply doubleCharacter_ne_one ψ hψ h₂
  ext x
  rw [← traceCharacter_base ψ x, hh]
  simp

private theorem frobenius_apply (x : E) : Fr x = x ^ p := by
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]

private theorem frobenius_twice (x : E) : Fr (Fr x) = x := by
  let : Fintype E := Fintype.ofFinite _
  have hc : Fintype.card E = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p 2 (by decide : (2 : ℕ) ≠ 0)]
  rw [frobenius_apply, frobenius_apply, ← pow_mul, ← pow_two, ← hc, FiniteField.pow_card]

private theorem frobenius_fixed (x : E) : Fr x = x ↔ ∃ y : ZMod p, ι y = x := by
  constructor
  · intro hx
    rw [frobenius_apply] at hx
    have hp : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) ≠ 0 := by
      exact FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) (Fact.out : p.Prime).one_lt
    apply (GaloisField.splits_zmod_X_pow_sub_X p).mem_range_of_isRoot hp (i := ι)
    simp [Polynomial.IsRoot, hx]
  · rintro ⟨y, rfl⟩
    exact (Fr).commutes y

private theorem traceCharacter_frobenius (ψ : AddChar (ZMod p) ℂ) (x : E) :
    traceCharacter ψ (Fr x) = traceCharacter ψ x := by
  unfold traceCharacter
  simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe]
  congr 1
  apply (ι).injective
  have h (z : E) : ι (Algebra.trace (ZMod p) E z) = z + Fr z := by
    rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank p (by decide : (2 : ℕ) ≠ 0)]
    simp [Finset.sum_range_succ]
  rw [h, h, frobenius_twice, add_comm]

/-- For odd characteristic the quadratic extension has exactly two points on the zero locus. -/
theorem exampleYModel_T_galoisField [Fintype E] (hp : p % 4 = 3)
    (φ : R →+* E) (ψ : AddChar E ℂ) :
    (exampleYModel R).T φ ψ Fin.elim0 = 2 := by
  classical
  have hc : Fintype.card E = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p 2 (by decide : (2 : ℕ) ≠ 0)]
  have hs : IsSquare (-1 : E) := by
    apply FiniteField.isSquare_neg_one_iff.mpr
    rw [hc, pow_two, Nat.mul_mod, hp]
    decide
  obtain ⟨z, hz⟩ := hs
  have hz' : z ^ 2 = -1 := by simpa [pow_two] using hz.symm
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz'
  have h₂ : (2 : E) ≠ 0 := by
    have h : (2 : ZMod p) ≠ 0 := by
      change ((2 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => (Nat.le_of_dvd (by decide) hd).not_gt (by omega)
    simpa only [map_ofNat] using (map_ne_zero ι).mpr h
  have hne : z ≠ -z := by
    intro h
    have hh : (2 : E) * z = 0 := by linear_combination h
    exact (mul_ne_zero h₂ hz0) hh
  rw [exampleYModel_T, ← Finset.sum_filter]
  have hfilter : (Finset.univ.filter fun x : E => x ^ 2 + 1 = 0) = {z, -z} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rw [← sq_eq_sq_iff_eq_or_eq_neg, hz', ← eq_neg_iff_add_eq_zero]
  rw [hfilter, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  norm_num

private theorem traceCharacter_integral (ψ : AddChar (ZMod p) ℂ) (x : E) :
    IsIntegral ℤ (traceCharacter ψ x) := by
  apply IsIntegral.of_pow (Fact.out : p.Prime).pos
  rw [traceCharacter, AddChar.compAddMonoidHom_apply, ← AddChar.map_nsmul_eq_pow]
  simpa [nsmul_eq_mul] using (isIntegral_one : IsIntegral ℤ (1 : ℂ))

private theorem sum_involution_pairs {α : Type} [Fintype α] (σ : α → α)
    (hσ : Function.Involutive σ) (f : α → ℂ) (hf : ∀ x, f (σ x) = f x)
    (hint : ∀ x, IsIntegral ℤ (f x)) (fixed : Finset α)
    (hfixed : ∀ x, x ∈ fixed ↔ σ x = x) (hzero : ∑ x ∈ fixed, f x = 0) :
    ∃ z : ℂ, IsIntegral ℤ z ∧ (∑ x, f x) = 2 * z := by
  classical
  let v := Fintype.equivFin α
  let lo := Finset.univ.filter fun x => v x < v (σ x)
  let hi := Finset.univ.filter fun x => v (σ x) < v x
  have hunion : lo ∪ hi = Finset.univ.filter (fun x => σ x ≠ x) := by
    ext x
    simp only [lo, hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← ne_iff_lt_or_gt, ne_comm, v.injective.ne_iff]
  have hdisj : Disjoint lo hi := Finset.disjoint_left.mpr (by
    intro x hx hy
    exact (Finset.mem_filter.mp hx).2.not_gt (Finset.mem_filter.mp hy).2)
  have hsum : (∑ x ∈ lo, f x) = ∑ x ∈ hi, f x := by
    refine Finset.sum_bij (fun x _ => σ x) (fun x hx => ?_) (fun x _ y _ hxy => hσ.injective hxy)
      (fun y hy => ?_) (fun x _ => (hf x).symm)
    · simp only [lo, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simpa [hi, hσ x] using hx
    · refine ⟨σ y, ?_, hσ y⟩
      simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simpa [lo, hσ y] using hy
  have hfixed_eq : Finset.univ.filter (fun x => σ x = x) = fixed := by
    ext x
    simp [hfixed]
  refine ⟨∑ x ∈ lo, f x, IsIntegral.sum _ fun x _ => hint x, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => σ x = x),
    hfixed_eq, hzero, zero_add, ← hunion, Finset.sum_union hdisj, ← hsum, two_mul]

/-- If the contribution of the prime-field points vanishes, the quadratic-field realization
is twice an algebraic integer, because the remaining points pair under Frobenius. -/
theorem presModel_T_trace_even [Fintype E] (P : PresModel R 0) (φ : R →+* ZMod p)
    (ψ : AddChar (ZMod p) ℂ) (hzero : P.T φ (ψ.mulShift 2) Fin.elim0 = 0) :
    ∃ z : ℂ, IsIntegral ℤ z ∧ P.T ((ι).comp φ) (traceCharacter ψ) Fin.elim0 = 2 * z := by
  classical
  let φE := (ι).comp φ
  let A := Fin P.N → E
  let B := Fin P.N → ZMod p
  let σ (x : A) : A := fun i => Fr (x i)
  let toE (x : B) : A := fun i => ι (x i)
  let f (x : A) : ℂ :=
    if Fin.append Fin.elim0 x ∈ P.points φE then
      traceCharacter ψ (MvPolynomial.eval₂ φE (Fin.append Fin.elim0 x) P.phase) else 0
  let g (x : B) : ℂ :=
    if Fin.append Fin.elim0 x ∈ P.points φ then
      ψ.mulShift 2 (MvPolynomial.eval₂ φ (Fin.append Fin.elim0 x) P.phase) else 0
  have hσσ : Function.Involutive σ := fun x => funext fun i => frobenius_twice (x i)
  have hσ_eval (x : A) (q : MvPolynomial (Fin (0 + P.N)) R) :
      MvPolynomial.eval₂ φE (Fin.append Fin.elim0 (σ x)) q =
        Fr (MvPolynomial.eval₂ φE (Fin.append Fin.elim0 x) q) := by
    change _ = (Fr).toAlgHom.toRingHom (MvPolynomial.eval₂ φE (Fin.append Fin.elim0 x) q)
    rw [q.hom_eval₂ φE (Fr).toAlgHom.toRingHom]
    have hc : (Fr).toAlgHom.toRingHom.comp φE = φE :=
      RingHom.ext fun a => (Fr).commutes (φ a)
    rw [hc]
    simp [Fin.elim0_append, σ, Function.comp_def]
  have hf (x : A) : f (σ x) = f x := by
    have hm : Fin.append Fin.elim0 (σ x) ∈ P.points φE ↔
        Fin.append Fin.elim0 x ∈ P.points φE := by
      simp only [PresModel.points, Set.mem_ofPred_eq, hσ_eval, ne_eq, map_eq_zero_iff _ (Fr).injective]
    simp only [f, hm, hσ_eval, traceCharacter_frobenius]
  have htoE_eval (x : B) (q : MvPolynomial (Fin (0 + P.N)) R) :
      MvPolynomial.eval₂ φE (Fin.append Fin.elim0 (toE x)) q =
        ι (MvPolynomial.eval₂ φ (Fin.append Fin.elim0 x) q) := by
    rw [q.hom_eval₂ φ ι]
    simp [φE, toE, Fin.elim0_append, Function.comp_def]
  have hg (x : B) : g x = f (toE x) := by
    have hm : Fin.append Fin.elim0 (toE x) ∈ P.points φE ↔
        Fin.append Fin.elim0 x ∈ P.points φ := by
      simp only [PresModel.points, Set.mem_ofPred_eq, htoE_eval, ne_eq, map_eq_zero_iff _ (ι).injective]
    simp only [f, g, hm, htoE_eval, traceCharacter_base]
  have hfixed (x : A) : σ x = x ↔ ∃ y : B, toE y = x := by
    constructor
    · intro h
      choose y hy using fun i : Fin P.N => (frobenius_fixed (x i)).mp (congrFun h i)
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩
      exact funext fun i => (Fr).commutes (y i)
  have htoE : Function.Injective toE :=
    fun x y h => funext fun i => (ι).injective (congrFun h i)
  let fixed := (Finset.univ : Finset A).filter (fun x => σ x = x)
  have hsum : (∑ x : B, g x) = ∑ x ∈ fixed, f x := by
    refine Finset.sum_bij (fun x _ => toE x) (fun x _ => ?_)
      (fun x _ y _ h => htoE h) (fun y hy => ?_) (fun x _ => hg x)
    · simp [fixed, hfixed]
    · obtain ⟨x, hx⟩ := (hfixed y).mp (Finset.mem_filter.mp hy).2
      exact ⟨x, Finset.mem_univ _, hx⟩
  refine sum_involution_pairs σ hσσ f hf (fun x => ?_) fixed (fun x => by simp [fixed])
    (hsum.symm.trans hzero)
  unfold f
  split_ifs
  · apply traceCharacter_integral
  · exact isIntegral_zero

end SpecializingHK.PaperIII.Section4
