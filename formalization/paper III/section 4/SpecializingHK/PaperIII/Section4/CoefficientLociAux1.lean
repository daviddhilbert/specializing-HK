import SpecializingHK.PaperIII.Section4.RationalGraphsAux1
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Section4.ResidueScaledFunctions

/-!
# Laurent series with polynomial coefficients

Substitution of finite jets into a polynomial over Laurent series produces a Laurent series
with polynomial coefficients. Specializing the coefficients commutes with substitution.
The order of the specialized series partitions affine space into finitely many constructible
loci, with its leading coefficient given by a polynomial on each locus of finite order.
-/

set_option autoImplicit false

noncomputable section

open Topology

namespace SpecializingHK.PaperIII.Section4

namespace CoefficientLoci

/-- A ring homomorphism acts on Laurent series by acting on each coefficient. -/
def mapLaurentCoeffs {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    LaurentSeries R →+* LaurentSeries S where
  toFun a := a.map f
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

/-- The coefficient of degree `j` is mapped by the given ring homomorphism. -/
@[simp] theorem mapLaurentCoeffs_coeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : LaurentSeries R) (j : ℤ) : (mapLaurentCoeffs f a).coeff j = f (a.coeff j) := rfl

/-- Acting on the coefficients of a monomial acts on its sole coefficient. -/
@[simp] theorem mapLaurentCoeffs_single {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (j : ℤ) (a : R) : mapLaurentCoeffs f (HahnSeries.single j a) = HahnSeries.single j (f a) :=
  HahnSeries.map_single f.toZeroHom

/-- The Laurent series obtained by substituting finite jets with polynomial coefficients. -/
def laurentSubst {k σ ι : Type*} [Field k] {d : ℕ} (l : ℤ) (c : ι → Fin d → MvPolynomial σ k)
    (P : MvPolynomial ι (LaurentSeries k)) : LaurentSeries (MvPolynomial σ k) :=
  MvPolynomial.eval₂ (mapLaurentCoeffs MvPolynomial.C)
    (fun i => ∑ j : Fin d, HahnSeries.single (l + j) (c i j)) P

/-- Specializing polynomial coefficients after a Laurent jet substitution gives the same series
as extending the field of coefficients and substituting the specialized jets. -/
theorem mapLaurentCoeffs_laurentSubst {k F σ ι : Type*} [Field k] [Field F] [Algebra k F]
    {d : ℕ} (l : ℤ) (c : ι → Fin d → MvPolynomial σ k) (P : MvPolynomial ι (LaurentSeries k))
    (v : σ → F) :
    mapLaurentCoeffs (MvPolynomial.aeval v : MvPolynomial σ k →ₐ[k] F).toRingHom
        (laurentSubst l c P) =
      MvPolynomial.eval₂ (mapLaurentCoeffs (algebraMap k F))
        (fun i => ∑ j : Fin d, HahnSeries.single (l + j) (MvPolynomial.aeval v (c i j))) P := by
  unfold laurentSubst
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a j
    simp
  · funext i
    simp

section OrderLoci

variable {k σ : Type} [Field k]

/-- The locus where all coefficients below the given order vanish, and the coefficient at that
order is nonzero if the order is finite. -/
def laurentOrderLocus (a : LaurentSeries (MvPolynomial σ k)) (e : WithTop ℤ) :
    Set (PrimeSpectrum (MvPolynomial σ k)) :=
  PrimeSpectrum.zeroLocus (a.coeff '' {j : ℤ | (j : WithTop ℤ) < e}) \
    e.recTopCoe ∅ (fun j => PrimeSpectrum.zeroLocus {a.coeff j})

/-- Each order locus is a constructible subset of affine space. -/
theorem isConstructible_laurentOrderLocus [Finite σ] (a : LaurentSeries (MvPolynomial σ k))
    (e : WithTop ℤ) : IsConstructible (laurentOrderLocus a e) := by
  have hz (s : Set (MvPolynomial σ k)) : IsConstructible (PrimeSpectrum.zeroLocus s) := by
    rw [← isConstructible_compl]
    exact (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus s).isOpen_compl
  unfold laurentOrderLocus
  apply (hz _).sdiff
  cases e using WithTop.recTopCoe with
  | top => exact IsConstructible.empty
  | coe j => exact hz _

variable {F : Type} [Field F] [Algebra k F]

private theorem tuplePoint_mem_zeroLocus (v : σ → F) (s : Set (MvPolynomial σ k)) :
    tuplePoint v ∈ PrimeSpectrum.zeroLocus s ↔ ∀ p ∈ s, MvPolynomial.aeval v p = 0 :=
  Iff.rfl

/-- A specialization belongs to the order locus precisely when its series has that order. -/
theorem tuplePoint_mem_laurentOrderLocus (a : LaurentSeries (MvPolynomial σ k)) (e : WithTop ℤ)
    (v : σ → F) :
    tuplePoint v ∈ laurentOrderLocus a e ↔
      (mapLaurentCoeffs (MvPolynomial.aeval v : MvPolynomial σ k →ₐ[k] F).toRingHom a).orderTop = e := by
  let b := mapLaurentCoeffs (MvPolynomial.aeval v : MvPolynomial σ k →ₐ[k] F).toRingHom a
  have hle :
      tuplePoint v ∈ PrimeSpectrum.zeroLocus (a.coeff '' {j : ℤ | (j : WithTop ℤ) < e}) ↔
        e ≤ b.orderTop := by
    rw [tuplePoint_mem_zeroLocus, HahnSeries.le_orderTop_iff_forall]
    change (∀ p ∈ a.coeff '' {j : ℤ | (j : WithTop ℤ) < e}, MvPolynomial.aeval v p = 0) ↔
      ∀ j : ℤ, (j : WithTop ℤ) < e → MvPolynomial.aeval v (a.coeff j) = 0
    constructor
    · exact fun h j hj => h _ ⟨j, hj, rfl⟩
    · rintro h _ ⟨j, hj, rfl⟩
      exact h j hj
  change tuplePoint v ∈ laurentOrderLocus a e ↔ b.orderTop = e
  rw [laurentOrderLocus, Set.mem_sdiff, hle]
  cases e using WithTop.recTopCoe with
  | top => simp
  | coe j =>
    change ((j : WithTop ℤ) ≤ b.orderTop ∧ tuplePoint v ∉ PrimeSpectrum.zeroLocus {a.coeff j}) ↔
      b.orderTop = j
    rw [tuplePoint_mem_zeroLocus, Set.forall_mem_singleton]
    change ((j : WithTop ℤ) ≤ b.orderTop ∧ b.coeff j ≠ 0) ↔ b.orderTop = j
    exact ⟨fun h => le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero h.2) h.1,
      fun h => ⟨h.ge, HahnSeries.coeff_orderTop_ne h⟩⟩

/-- On a finite order locus, the leading coefficient specializes from the polynomial coefficient
at that degree. -/
theorem leadingCoeff_of_mem_laurentOrderLocus (a : LaurentSeries (MvPolynomial σ k)) (j : ℤ)
    (v : σ → F) (hv : tuplePoint v ∈ laurentOrderLocus a j) :
    (mapLaurentCoeffs (MvPolynomial.aeval v : MvPolynomial σ k →ₐ[k] F).toRingHom a).leadingCoeff =
      MvPolynomial.aeval v (a.coeff j) := by
  let b := mapLaurentCoeffs (MvPolynomial.aeval v : MvPolynomial σ k →ₐ[k] F).toRingHom a
  have h : b.orderTop = j := (tuplePoint_mem_laurentOrderLocus a j v).mp hv
  have hb := HahnSeries.ne_zero_of_coeff_ne_zero (HahnSeries.coeff_orderTop_ne h)
  have horder : b.order = j := WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hb).trans h)
  change b.leadingCoeff = b.coeff j
  rw [HahnSeries.leadingCoeff_eq, horder]

end OrderLoci

/-- There is a single finite set containing the orders of all specializations of a Laurent series
with polynomial coefficients over any extension field. -/
theorem exists_finite_laurentOrders {k σ : Type*} [Field k] [Finite σ]
    (a : LaurentSeries (MvPolynomial σ k)) :
    ∃ s : Set (WithTop ℤ), s.Finite ∧
      ∀ (F : Type*) [Field F] [Algebra k F] (v : σ → F),
        (mapLaurentCoeffs (MvPolynomial.aeval v : MvPolynomial σ k →ₐ[k] F).toRingHom a).orderTop ∈ s := by
  classical
  let I : Ideal (MvPolynomial σ k) := Ideal.span (Set.range a.coeff)
  have hI : I.FG := (isNoetherianRing_iff_ideal_fg _).mp inferInstance I
  obtain ⟨g, hg, hgen⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range a.coeff)).mp hI
  have hindex (p : g) : ∃ j : ℤ, a.coeff j = p := hg p.property
  choose idx hidx using hindex
  obtain ⟨U, hU⟩ := (Set.finite_range idx).bddAbove
  refine ⟨insert ⊤ ((fun j : ℤ => (j : WithTop ℤ)) '' Set.Icc a.order U),
    ((Set.finite_Icc _ _).image _).insert _, ?_⟩
  intro F _ _ v
  let f := (MvPolynomial.aeval v : MvPolynomial σ k →ₐ[k] F).toRingHom
  let b := mapLaurentCoeffs f a
  change b.orderTop ∈ insert ⊤ ((fun j : ℤ => (j : WithTop ℤ)) '' Set.Icc a.order U)
  by_cases hb : b = 0
  · simp [hb]
  have hlo : a.order ≤ b.order := by
    apply le_of_not_gt
    intro h
    have hz : b.coeff b.order = 0 := by
      rw [mapLaurentCoeffs_coeff, HahnSeries.coeff_eq_zero_of_lt_order h, map_zero]
    exact hb (HahnSeries.coeff_order_eq_zero.mp hz)
  have hhi : b.order ≤ U := by
    by_contra! h
    have hgker : (g : Set (MvPolynomial σ k)) ⊆ RingHom.ker f := by
      intro p hp
      let q : g := ⟨p, hp⟩
      have hi : idx q < b.order := (hU (Set.mem_range_self q)).trans_lt h
      change f (q : MvPolynomial σ k) = 0
      rw [← hidx q]
      exact HahnSeries.coeff_eq_zero_of_lt_order (x := b) hi
    have hIker : I ≤ RingHom.ker f := by
      change Submodule.span _ (Set.range a.coeff) ≤ RingHom.ker f
      rw [hgen]
      exact Submodule.span_le.mpr hgker
    apply hb
    ext j
    exact hIker (Ideal.subset_span (Set.mem_range_self j))
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hb]
  exact Set.mem_insert_of_mem _ ⟨b.order, ⟨hlo, hhi⟩, rfl⟩

section LeadingMonomial

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4.ResiduePurity

variable {k M : Type} [Field k] [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "v" => Values.presentationValuation (M := M)

/-- A valuation-preserving Laurent series embedding sends each nonzero series and its leading
monomial to the same RV class. -/
theorem encodedRv_laurentLeadingMonomial (ι : LaurentSeries k →+* VFType (M := M))
    (ht : v (ι (HahnSeries.single 1 1)) < 1)
    (hv : ∀ a : LaurentSeries k, a ≠ 0 → v (ι a) = v (ι (HahnSeries.single 1 1)) ^ a.order)
    (a : LaurentSeries k) (ha : a ≠ 0) :
    CanonicalRV.encodedRv (ι a) =
      CanonicalRV.encodedRv (ι (HahnSeries.single a.order a.leadingCoeff)) := by
  let b : LaurentSeries k := HahnSeries.single a.order a.leadingCoeff
  have hc : a.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr ha
  have hb : b ≠ 0 := HahnSeries.single_ne_zero hc
  have hbo : b.order = a.order := HahnSeries.order_single hc
  have hot : a.orderTop = b.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero ha, ← HahnSeries.order_eq_orderTop_of_ne_zero hb, hbo]
  have hlc : a.leadingCoeff = b.leadingCoeff := by
    rw [HahnSeries.leadingCoeff_eq (x := b), hbo, HahnSeries.coeff_single_same]
  have htv : 0 < v (ι (HahnSeries.single 1 1)) :=
    pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr
      ((map_ne_zero ι).mpr (HahnSeries.single_ne_zero one_ne_zero)))
  change CanonicalRV.encodedRv (ι a) = CanonicalRV.encodedRv (ι b)
  apply (CanonicalRV.same_fibers v Values.presentation_compatible _ _).mp
  apply (_root_.RVCalc.rv_eq_iff ((map_ne_zero ι).mpr ha) ((map_ne_zero ι).mpr hb)).mpr
  rw [← map_sub]
  by_cases hab : a - b = 0
  · rw [hab, map_zero, map_zero]
    exact pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr ((map_ne_zero ι).mpr ha))
  · have hao := (HahnSeries.order_eq_orderTop_of_ne_zero ha).symm
    have hlt := HahnSeries.le_orderTop_of_leadingCoeff_eq hao (hot.symm.trans hao) hlc
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hab, WithTop.coe_lt_coe] at hlt
    rw [hv _ hab, hv _ ha]
    exact zpow_lt_zpow_right_of_lt_one₀ htv ht hlt

private theorem single_one_zpow (j : ℤ) :
    (HahnSeries.single 1 1 : LaurentSeries k) ^ j = HahnSeries.single j 1 := by
  have hnat (n : ℕ) : (HahnSeries.single 1 1 : LaurentSeries k) ^ n = HahnSeries.single (n : ℤ) 1 := by
    simp
  cases j with
  | ofNat n => exact (zpow_natCast _ n).trans (hnat n)
  | negSucc n =>
    rw [zpow_negSucc, hnat]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, one_mul]
    have h : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
    rw [h, HahnSeries.single_zero_one]

/-- The RV class of a nonzero Laurent monomial is the RV power of the uniformizer times the
residue of its coefficient. -/
theorem encodedRv_laurentSingle (ι : LaurentSeries k →+* VFType (M := M))
    (j : ℤ) (c : k) (hc : v (ι (HahnSeries.C c)) = 1) :
    CanonicalRV.encodedRv (ι (HahnSeries.single j c)) =
      CanonicalRV.encodedRv (ι (HahnSeries.single 1 1)) ^ j *
        residueRV (IsLocalRing.residue (Valuation.valuationSubring v)
          ⟨ι (HahnSeries.C c), hc.le⟩) := by
  have hsingle : (HahnSeries.single j c : LaurentSeries k) =
      (HahnSeries.single 1 1 : LaurentSeries k) ^ j * HahnSeries.C c := by
    rw [single_one_zpow, HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul]
  rw [hsingle, map_mul, RVOperations.rv_mul, map_zpow₀]
  congr 1
  · exact map_zpow₀ RVOperations.rvHom _ _
  · change _ = CanonicalResidue.toRV v Values.presentation_compatible
      (IsLocalRing.residue (Valuation.valuationSubring v) ⟨ι (HahnSeries.C c), hc.le⟩)
    rw [CanonicalResidue.toRV_residue, CanonicalResidue.reduction, ite_eq_left hc]

end LeadingMonomial

end CoefficientLoci

end SpecializingHK.PaperIII.Section4
