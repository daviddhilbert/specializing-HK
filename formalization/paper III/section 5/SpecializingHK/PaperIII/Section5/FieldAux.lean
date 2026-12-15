import SpecializingHK.PaperIII.Section5.Basic

/-!
# Paper III, Section 5: field theory for statement `(*)` of Step 1

The proof of `(*)` under the assumption of Proposition 5.1 (2) uses three facts about a finitely
generated field `E` of characteristic `0` and the algebraic closure `k₀` of `ℚ` in `E`:
* `k₀` is a number field (finite over `ℚ`);
* `E` is a regular extension of `k₀`: `E ⊗_{k₀} k₀^a` is a domain, so that the `k₀`-algebras
  contained in `E` are coordinate rings of geometrically integral varieties;
* for `u ∈ E` not a square, either `u = c' w²` with `c' ∈ k₀`, `w ∈ E`, or `k₀` is still
  algebraically closed in `E(√u)` (the paper: "the quadratic subextensions of `k₀^a E` over `E` are
  the fields `E(√c')` with `c' ∈ k₀`").
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct nonZeroDivisors IntermediateField.algebraAdjoinAdjoin

open IntermediateField Polynomial

namespace SpecializingHK.PaperIII.Section5

/-- The algebraic closure of `K` in a finitely generated field extension `E` of `K` is a finite
extension of `K`. -/
theorem finiteDimensional_algebraicClosure_of_fg {K E : Type} [Field K] [Field E] [Algebra K E]
    (s : Finset E) (hs : IntermediateField.adjoin K (s : Set E) = ⊤) :
    FiniteDimensional K (algebraicClosure K E) := by
  classical
  have : Algebra.IsAlgebraic (Algebra.adjoin K (s : Set E)) E := by
    rw [← isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective topEquiv.surjective
  obtain ⟨t, _, ht⟩ := exists_isTranscendenceBasis_subset (R := K) (s : Set E)
  let x : t → E := Subtype.val
  let T := adjoin K (Set.range x)
  let R := Algebra.adjoin K (Set.range x)
  let A := algebraicClosure K E
  have : Algebra.EssFiniteType K E := fg_top_iff.mp ⟨s, hs⟩
  have : Algebra.EssFiniteType T E := .of_comp K T E
  have : Algebra.IsAlgebraic T E := ht.isAlgebraic_field
  have : Module.Finite T E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  -- The monomial basis of the polynomial subalgebra stays independent over A.
  let m := (MvPolynomial.basisMonomials t K).map ht.1.aevalEquiv.toLinearEquiv
  have hm : LinearIndependent A (R.val ∘ m) := by
    have h := ht.1.algebraicClosure
    have hi := (MvPolynomial.basisMonomials t A).linearIndependent.map'
      (MvPolynomial.aeval x).toLinearMap
      (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp h))
    simpa [m, R, A, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial,
      Function.comp_def] using hi
  have hd : A.toSubalgebra.LinearDisjoint R :=
    Subalgebra.LinearDisjoint.of_basis_right A.toSubalgebra R m hm
  let b := Module.Free.chooseBasis K A
  have hb : LinearIndependent T (A.val ∘ b) :=
    (hd.symm.linearIndependent_right_of_flat b.linearIndependent).localization T R⁰
  change Module.Finite K A
  rw [← Module.rank_lt_aleph0_iff, Module.Free.rank_eq_card_chooseBasisIndex]
  exact hb.cardinal_le_rank.trans_lt (Module.rank_lt_aleph0 T E)

private theorem minpoly_map_of_relatively_algebraically_closed
    {K E L : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra E L]
    [Algebra K L] [IsScalarTower K E L]
    (h : ∀ x : E, IsAlgebraic K x → x ∈ (algebraMap K E).range)
    {x : L} (hx : IsIntegral K x) :
    minpoly E x = (minpoly K x).map (algebraMap K E) := by
  have hxE : IsIntegral E x := hx.tower_top
  have hd : minpoly E x ∣ (minpoly K x).map (algebraMap K E) := by
    apply minpoly.dvd E x
    rw [aeval_map_algebraMap, minpoly.aeval]
  have hc : ∀ i, (minpoly E x).coeff i ∈ Set.range (algebraMap K E) := fun i ↦
    h _ (isIntegral_coeff_of_dvd _ _ (minpoly.monic hx) (minpoly.monic hxE) hd i).isAlgebraic
  obtain ⟨q, hq⟩ := (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr hc)
  have hroot : aeval x q = 0 := by
    rw [← aeval_map_algebraMap E, hq, minpoly.aeval]
  have hrev : (minpoly K x).map (algebraMap K E) ∣ minpoly E x := by
    rw [← hq]
    exact map_dvd (mapRingHom (algebraMap K E)) (minpoly.dvd K x hroot)
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxE)
    ((minpoly.monic hx).map _) hd (natDegree_le_of_dvd hrev (minpoly.monic hxE).ne_zero)).symm

/-- **Regular extensions.** If `K` has characteristic `0` and is algebraically closed in the field
extension `E`, then `E ⊗_K K^a` is a domain. -/
theorem isDomain_tensorProduct_algebraicClosure {K E : Type} [Field K] [CharZero K] [Field E]
    [Algebra K E] (h : ∀ x : E, IsAlgebraic K x → x ∈ (algebraMap K E).range) :
    IsDomain (E ⊗[K] AlgebraicClosure K) := by
  classical
  let L := AlgebraicClosure E
  let f : E →ₐ[K] L := IsScalarTower.toAlgHom K E L
  let g : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
  apply LinearDisjoint.isDomain' (fa := f) (fb := g)
  rw [linearDisjoint_iff', AlgHom.fieldRange_toSubalgebra, AlgHom.fieldRange_toSubalgebra]
  -- A finite set of elements in the image of the algebraic closure generates a simple extension.
  apply Submodule.LinearDisjoint.of_linearDisjoint_fg_right
  intro N hN hfg
  obtain ⟨s, hs⟩ := hfg
  have hB : g.fieldRange ≤ algebraicClosure K L := by
    have : Algebra.IsAlgebraic K g.fieldRange := (AlgEquiv.ofInjectiveField g).isAlgebraic
    exact le_algebraicClosure K L _
  let C := adjoin K (s : Set L)
  have hC : C ≤ g.fieldRange := adjoin_le_iff.mpr fun x hx ↦
    hN (hs ▸ Submodule.subset_span hx)
  have : Algebra.IsAlgebraic K C := (le_algebraicClosure_iff K L C).mp (hC.trans hB)
  have : FiniteDimensional K C := finiteDimensional_adjoin fun x hx ↦
    (mem_algebraicClosure_iff'.mp (hC.trans hB (subset_adjoin K (s : Set L) hx)))
  obtain ⟨a, ha⟩ := Field.exists_primitive_element K C
  let pb := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := K) a) ha
  have hx : IsIntegral K (a : L) := (mem_algebraicClosure_iff'.mp (hC.trans hB a.property))
  have hdeg : pb.dim = (minpoly E (a : L)).natDegree := by
    rw [PowerBasis.ofAdjoinSimpleEqTop_dim, minpoly_map_of_relatively_algebraically_closed h hx,
      natDegree_map]
    exact congrArg natDegree (minpoly.algHom_eq C.val C.val.injective a).symm
  have hCD : C.LinearDisjoint E := by
    apply LinearDisjoint.of_basis_left pb.basis
    simp only [PowerBasis.coe_basis, Function.comp_def, map_pow, pb,
      PowerBasis.ofAdjoinSimpleEqTop_gen]
    have hpowers := linearIndependent_pow (K := E) (a : L)
    rw [← hdeg] at hpowers
    exact hpowers
  have hdisj : C.toSubalgebra.LinearDisjoint f.range := hCD
  have hspan : N ≤ C.toSubalgebra.toSubmodule := by
    rw [← hs]
    exact Submodule.span_le.mpr (subset_adjoin K (s : Set L))
  exact (Subalgebra.linearDisjoint_iff _ _).mp hdisj.symm |>.of_le_right_of_flat hspan

/-- **Quadratic subextensions.** Let `E` be a field of characteristic `0`, `k₀ ⊆ E` a subfield that is
algebraically closed in `E`, `u ∈ E` not a square, and `E' = E(r)` with `r² = u`. Then either
`u = c' w²` with `c' ∈ k₀` and `w ∈ E` nonzero, or `k₀` is algebraically closed in `E'`. -/
theorem quadratic_dichotomy {E : Type} [Field E] [CharZero E] (k₀ : Subfield E)
    (hk₀ : ∀ x : E, IsAlgebraic k₀ x → x ∈ k₀) (u : E) (hu : ∀ w : E, w ^ 2 ≠ u)
    {E' : Type} [Field E'] [Algebra E E'] (r : E') (hr : r ^ 2 = algebraMap E E' u)
    (hgen : Algebra.adjoin E {r} = ⊤) :
    (∃ c ∈ k₀, ∃ w : E, w ≠ 0 ∧ u = c * w ^ 2) ∨
      ∀ y : E', IsAlgebraic k₀ y → ∃ c ∈ k₀, y = algebraMap E E' c := by
  classical
  by_cases hall : ∀ y : E', IsAlgebraic k₀ y → ∃ c ∈ k₀, y = algebraMap E E' c
  · exact Or.inr hall
  left
  obtain ⟨y, hy⟩ := not_forall.mp hall
  obtain ⟨hyalg, hyout⟩ := not_imp.mp hy
  let p : E[X] := X ^ 2 - C u
  have hp : p.Monic := monic_X_pow_sub_C u (by decide)
  have hdeg : p.natDegree = 2 := natDegree_X_pow_sub_C
  have hirr : Irreducible p := by
    apply (hp.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
    refine Multiset.eq_zero_iff_forall_notMem.mpr fun w hw ↦ hu w ?_
    have hroot := (mem_roots hp.ne_zero).mp hw
    exact sub_eq_zero.mp (by simpa [p, IsRoot] using hroot)
  have hroot : aeval r p = 0 := by simp [p, hr]
  have hmin : minpoly E r = p := (minpoly.eq_of_irreducible_of_monic hirr hroot hp).symm
  have hint : IsIntegral E r := ⟨p, hp, hroot⟩
  let pb := PowerBasis.ofAdjoinEqTop hint hgen
  have hdim : pb.dim = 2 := by
    rw [PowerBasis.ofAdjoinEqTop_dim, hmin, hdeg]
  let basis := pb.basis.reindex (finCongr hdim)
  let a : E := basis.repr y 0
  let b : E := basis.repr y 1
  have hbasis (i : Fin 2) : basis i = r ^ (i : ℕ) := by
    simp only [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
      finCongr_symm, finCongr_apply, Fin.val_cast, pb, PowerBasis.ofAdjoinEqTop_gen]
  have hyab : y = algebraMap E E' a + algebraMap E E' b * r := by
    simpa [Fin.sum_univ_two, Algebra.smul_def, hbasis, a, b] using (basis.sum_repr y).symm
  have hb : b ≠ 0 := by
    intro hb
    have ha : y = algebraMap E E' a := by simpa [hb] using hyab
    exact hyout ⟨a, hk₀ a ((isAlgebraic_algebraMap_iff (algebraMap E E').injective).mp
      (ha ▸ hyalg)), ha⟩
  have hneg : aeval (-r) (minpoly E pb.gen) = 0 := by
    change aeval (-r) (minpoly E r) = 0
    rw [hmin]
    simp [p, hr]
  let σ := pb.lift (-r) hneg
  have hσ : σ r = -r := pb.lift_gen (-r) hneg
  have hconj : IsAlgebraic k₀ (σ y) := hyalg.algHom (σ.restrictScalars k₀)
  have hdiff : y - σ y = 2 * (algebraMap E E' b * r) := by
    rw [hyab, map_add, map_mul, hσ, σ.commutes, σ.commutes]
    ring
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  have hhalf : IsAlgebraic k₀ ((2 : E')⁻¹) := by
    simpa only [map_inv₀, map_ofNat] using (isAlgebraic_algebraMap (A := E') ((2 : k₀)⁻¹))
  have hbr : IsAlgebraic k₀ (algebraMap E E' b * r) := by
    have hprod := hhalf.mul (hyalg.sub hconj)
    rwa [hdiff, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : E') ≠ 0), one_mul] at hprod
  have hc : IsAlgebraic k₀ (b ^ 2 * u) := by
    apply (isAlgebraic_algebraMap_iff (algebraMap E E').injective).mp
    simpa only [mul_pow, hr, map_mul, map_pow] using hbr.pow 2
  refine ⟨b ^ 2 * u, hk₀ _ hc, b⁻¹, inv_ne_zero hb, ?_⟩
  rw [inv_pow, mul_comm (b ^ 2) u, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hb), mul_one]

end SpecializingHK.PaperIII.Section5
