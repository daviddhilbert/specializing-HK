import SpecializingHK.PaperIII.Section4.FiniteField
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Rat

set_option autoImplicit false

noncomputable section

namespace SpecializingHK.PaperIII.Section4

private theorem exists_prime_specialization_closure (s : Finset ℚ)
    (f : Subring.closure (s : Set ℚ)) (hf : f ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧
      ∃ φ : Subring.closure (s : Set ℚ) →+* ZMod p, φ f ≠ 0 := by
  classical
  let N : ℕ := ∏ x ∈ s, x.den
  have hN : 0 < N := Finset.prod_pos fun x _ => x.den_pos
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  let S : Submonoid ℤ := Submonoid.powers (N : ℤ)
  have hS : S ≤ nonZeroDivisors ℤ := by
    rintro _ ⟨m, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m hN')
  let A : Subalgebra ℤ ℚ := Localization.subalgebra.ofField ℚ S hS
  have hs : Subring.closure (s : Set ℚ) ≤ A.toSubring := by
    apply Subring.closure_le.mpr
    intro x hx
    change x ∈ A
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun a : ℚ => a.den) hx
    change ∃ (a t : ℤ) (_ : t ∈ S), x = algebraMap ℤ ℚ a * (algebraMap ℤ ℚ t)⁻¹
    change N = x.den * m at hm
    have hNS : (N : ℤ) ∈ S := by
      change ∃ m : ℕ, (N : ℤ) ^ m = N
      exact ⟨1, pow_one _⟩
    refine ⟨x.num * (m : ℤ), N, hNS, ?_⟩
    change x = ((x.num * (m : ℤ) : ℤ) : ℚ) * (((N : ℤ) : ℚ)⁻¹)
    simp only [Int.cast_mul, Int.cast_natCast]
    calc
      x = (x.num : ℚ) / (x.den : ℚ) := x.num_div_den.symm
      _ = (x.num : ℚ) * (m : ℚ) * (N : ℚ)⁻¹ := by
        have hd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
        have hm' : (m : ℚ) ≠ 0 := by
          apply Nat.cast_ne_zero.mpr
          intro he
          rw [he, mul_zero] at hm
          exact hN.ne' hm
        rw [hm, Nat.cast_mul]
        field_simp
  have hunit : IsUnit (3 : ZMod 4) := by
    rw [show (3 : ZMod 4) = -1 by decide]
    exact isUnit_one.neg
  obtain ⟨p, hbound, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit
    (max N (f : ℚ).num.natAbs)
  let prime : Fact p.Prime := ⟨hp⟩
  have hmod : p % 4 = 3 := by
    simpa only [ZMod.val_natCast, ZMod.val_ofNat] using congrArg ZMod.val hpmod
  have hcastN : (N : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_le_of_gt ((le_max_left _ _).trans_lt hbound))
      (Nat.le_of_dvd hN ((ZMod.natCast_eq_zero_iff N p).mp h))
  let g : A →+* ZMod p := IsLocalization.Away.lift (S := A) (N : ℤ)
    (g := Int.castRingHom (ZMod p)) (isUnit_iff_ne_zero.mpr (by simpa using hcastN))
  let φ : Subring.closure (s : Set ℚ) →+* ZMod p := g.comp (Subring.inclusion hs)
  refine ⟨p, hp, hmod, φ, ?_⟩
  have hnum : (f : ℚ).num ≠ 0 := Rat.num_ne_zero.mpr (by exact fun h => hf (Subtype.ext h))
  have hc : ((f : ℚ).num : ZMod p) ≠ 0 := by
    intro h
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (f : ℚ).num p).mp h
    exact (Nat.not_le_of_gt ((le_max_right _ _).trans_lt hbound))
      (by simpa only [Int.natAbs_natCast] using Int.natAbs_le_of_dvd_ne_zero hdvd hnum)
  have hmul : f * ((f : ℚ).den : Subring.closure (s : Set ℚ)) =
      ((f : ℚ).num : Subring.closure (s : Set ℚ)) := by
    apply Subtype.ext
    exact (eq_div_iff (Nat.cast_ne_zero.mpr (f : ℚ).den_ne_zero)).mp (f : ℚ).num_div_den.symm
  intro h
  apply hc
  simpa only [map_mul, map_natCast, map_intCast, h, zero_mul, eq_comm] using congrArg φ hmul

/-- A finitely generated subring of the rationals, enlarged by finitely many rationals, has a
reduction to a prime field of cardinality congruent to three modulo four that preserves a specified
nonzero element. -/
theorem exists_prime_specialization (s u : Finset ℚ)
    (f : Subring.extend (Subring.closure (s : Set ℚ)) u) (hf : f ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧
      ∃ φ : Subring.extend (Subring.closure (s : Set ℚ)) u →+* ZMod p, φ f ≠ 0 := by
  classical
  have h : Subring.extend (Subring.closure (s : Set ℚ)) u =
      Subring.closure ((s ∪ u : Finset ℚ) : Set ℚ) := by
    rw [Subring.extend, Finset.coe_union, Subring.closure_union, Subring.closure_union,
      Subring.closure_eq]
  revert f
  rw [h]
  exact exists_prime_specialization_closure (s ∪ u)

open AlgebraicGeometry Topology in
/-- A finite family of varieties with phases over an affine space has presentation models over a
common finitely generated coefficient subring. -/
theorem PresModel.exists_models_for_varieties {k : Type} [Field k] [CharZero k]
    {d : ℕ} {ι : Type} [Fintype ι] (X : ι → Adm (ConsSet.univ k d) true) :
    ∃ (s : Finset k) (Q : ι → PresModel (Subring.closure (s : Set k)) d),
      ∀ i, (Q i).cls = K0.cls (X i) := by
  classical
  choose P hP using fun i => K0.cls_eq_consPres (X i)
  choose data hdata using fun i =>
    (PrimeSpectrum.exists_constructibleSetData_iff (R := MvPolynomial (Fin (d + (P i).N)) k)
      (s := ((P i).Z : Set (PrimeSpectrum (MvPolynomial (Fin (d + (P i).N)) k))))).mpr
      (P i).isConstructible
  let polynomials (i : ι) : Finset (MvPolynomial (Fin (d + (P i).N)) k) :=
    insert (P i).phase ((data i).biUnion fun b => insert b.f (Finset.univ.image b.g))
  let s : Finset k := Finset.univ.biUnion fun i => (polynomials i).biUnion MvPolynomial.coeffs
  let S : Subring k := Subring.closure (s : Set k)
  have lift (i : ι) (p : MvPolynomial (Fin (d + (P i).N)) k) (hp : p ∈ polynomials i) :
      ∃ q, MvPolynomial.map S.subtype q = p := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    refine ⟨⟨a, Subring.subset_closure ?_⟩, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨p, hp, ha⟩⟩
  choose lower hlower using lift
  let piece (i : ι) (b : data i) : LCPiece S (d + (P i).N) :=
    ⟨List.ofFn fun j : Fin b.1.n =>
      lower i (b.1.g j) (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨b.1, b.2, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)),
      lower i b.1.f (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨b.1, b.2, Finset.mem_insert_self _ _⟩))⟩
  let model (i : ι) : PresModel S d :=
    ⟨(P i).N, (data i).attach.toList.map (piece i),
      lower i (P i).phase (Finset.mem_insert_self _ _)⟩
  refine ⟨s, model, fun i => ?_⟩
  rw [hP i, PresModel.cls]
  apply congrArg ConsPres.cls
  have hcarrier : (model i).carrier = (P i).Z := by
    rw [← hdata i]
    ext x
    have hmem (z : PrimeSpectrum (MvPolynomial (Fin (d + (P i).N)) k)) :
        z ∈ (data i).toSet ↔
        ∃ b ∈ data i, (∀ j : Fin b.n, b.g j ∈ z.asIdeal) ∧ b.f ∉ z.asIdeal := by
      simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion, exists_prop,
        PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus,
        Set.range_subset_iff, Set.singleton_subset_iff]
      rfl
    change x ∈ (model i).carrier ↔
      (x : PrimeSpectrum (MvPolynomial (Fin (d + (P i).N)) k)) ∈ (data i).toSet
    refine Iff.trans ?_ (hmem x).symm
    have hpiece (z : PrimeSpectrum (MvPolynomial (Fin (d + (P i).N)) k)) (b : data i) :
        ((∀ f ∈ (piece i b).eqs, MvPolynomial.map S.subtype f ∈ z.asIdeal) ∧
          MvPolynomial.map S.subtype (piece i b).neq ∉ z.asIdeal) ↔
        (∀ j : Fin b.1.n, b.1.g j ∈ z.asIdeal) ∧ b.1.f ∉ z.asIdeal := by
      simp only [piece, List.forall_mem_ofFn_iff, hlower]
    constructor
    · rintro ⟨c, hc, hx⟩
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
      exact ⟨b.1, b.2, (hpiece x b).mp hx⟩
    · rintro ⟨b, hb, hx⟩
      exact ⟨piece i ⟨b, hb⟩, List.mem_map_of_mem (Finset.mem_toList.mpr
        (Finset.mem_attach _ _)), (hpiece x ⟨b, hb⟩).mpr hx⟩
  have hphase : MvPolynomial.map S.subtype (model i).phase = (P i).phase :=
    hlower _ _ _
  calc
    (model i).toConsPres =
        ⟨(P i).N, (P i).Z, (P i).isConstructible, (P i).liesOver,
          (P i).phase, (P i).phase_zero⟩ := by
      unfold PresModel.toConsPres
      congr
    _ = P i := rfl

namespace ExpModel

variable {R : Subring ℚ}

/-- Regard a presentation over the point as an exponential model with coefficient one and no
Lefschetz factor. -/
def ofPresentation (P : PresModel R 0) : ExpModel R 0 := ⟨[(1, 0, P)]⟩

/-- The model of a single presentation has the class of that presentation. -/
theorem cls_ofPresentation (P : PresModel R 0) :
    (ofPresentation P).cls = Kι _ true P.cls := by
  simp [ofPresentation, cls, KR.L_zero_eq_one]

/-- The realization of a single presentation agrees with its character sum. -/
theorem T_ofPresentation {F : Type} [Field F] [Fintype F] (P : PresModel R 0)
    (φ : R →+* F) (ψ : AddChar F ℂ) (y : Fin 0 → F) :
    (ofPresentation P).T φ ψ y = P.T φ ψ y := by
  simp [ofPresentation, T]

/-- Combine a finite family of exponential models by concatenating their terms. -/
def sumFin {n : ℕ} (models : Fin n → ExpModel R 0) : ExpModel R 0 :=
  ⟨(List.ofFn fun i => (models i).terms).flatten⟩

/-- The class of the combined model is the sum of the classes of the original models. -/
theorem cls_sumFin {n : ℕ} (models : Fin n → ExpModel R 0) :
    (sumFin models).cls = ∑ i, (models i).cls := by
  simp only [sumFin, cls, List.map_flatten, List.sum_flatten, ← List.ofFn_comp', List.sum_ofFn]

/-- The realization of the combined model is the sum of the realizations of the original models. -/
theorem T_sumFin {n : ℕ} (models : Fin n → ExpModel R 0)
    {F : Type} [Field F] [Fintype F] (φ : R →+* F) (ψ : AddChar F ℂ) (y : Fin 0 → F) :
    (sumFin models).T φ ψ y = ∑ i, (models i).T φ ψ y := by
  simp only [sumFin, T, List.map_flatten, List.sum_flatten, ← List.ofFn_comp', List.sum_ofFn]

end ExpModel

end SpecializingHK.PaperIII.Section4

end
