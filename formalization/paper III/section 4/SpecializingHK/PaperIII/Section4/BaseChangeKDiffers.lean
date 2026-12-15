import SpecializingHK.PaperIII.Section4.BaseChangeK
import SpecializingHK.PaperIII.Section4.Exp
import SpecializingHK.PaperIII.Section4.FiniteField
import SpecializingHK.PaperIII.Section4.RamifiedAux1
import SpecializingHK.PaperIII.Section4.RamifiedAux2
import SpecializingHK.PaperIII.Section4.ExtensionsAux1
import SpecializingHK.PaperIII.Section4.ExtensionsAux2
import FubiniTheorems.Decomposition.VFFieldSmallPresentation
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Paper III, Section 4: `μ_{K_e}` differs from `μ_K` (Proposition 4.7 (3))

Let `e ≥ 2` and `K_e = k((s)) ⊇ K = k((t))` with `s^e = t`, with `μ_{K_e}` normalized by
`v(s) = 1`. By Proposition 4.7 (3) (`BaseChangeK.lean`, `proposition_4_7_3`), for `e = 2` and
`δ = -v(t)/2`,

  `μ_K(𝐜_δ) = μ_K(𝐨_δ)`,    `μ_{K_2}(𝐜_δ) = 𝕃 μ_{K_2}(𝐨_δ)`.

This module separates `𝕃` from `1` in `𝐊_k` and `𝐊^exp_k`, deduces the non-equality and
non-determination statements of Proposition 4.7 (3) and the paragraph after Example 4.12, and
shows that the ramified settings `K_e` exist over every `LaurentSetting k M`:

* `KL_one_ne_one_exp`, `KL_one_ne_one`: `𝕃 ≠ 1` in `𝐊^exp_k` and `𝐊_k` for every field `k` of
  characteristic zero, via the finite-field realizations `T_{q,ψ}` (`FiniteField.lean`) at a
  maximal quotient of a localization of a finitely generated `ℤ`-subalgebra of `k`.
* `LaurentSetting.exists_ramified`, `LaurentSetting.exists_ramified_two`: every
  `LaurentSetting k M` admits a ramified extension `Le : LaurentSetting k M` with `Le.t ^ e = L.t`,
  `L.S.base ≤ Le.S.base`, and the same constants `k` in `VF(M)`.
* `LaurentSetting.muK_ramified_differs`, `LaurentSetting.muK_ramified_e_differs`: under the
  hypotheses of Proposition 4.7 (3), `μ_{K_2}` (and more generally `μ_{K_e}` for `e ≥ 2`) composed
  with base change differs from `μ_K` on `K^⋄_K`, already at `𝐜_{-v(t)/e}`.
* `LaurentSetting.muK_ramified_not_determined`, `LaurentSetting.muK_ramified_e_not_determined`:
  `μ_K` agrees on `𝐜_{-v(t)/e}` and `𝐨_{-v(t)/e}` while `μ_{K_e}` separates them, so no map
  `F : 𝐊_k → 𝐊_k` satisfies `μ_{K_e} ∘ baseChange = F ∘ μ_K`. The same holds on `KRC_K` and for
  `μ^exp` on `KCC_K`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3
open DiamondIntegral.Section5 (vfFieldSubstructure vfFieldSubstructureBase vfFieldSubstructure_small)
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

/-! ### `𝕃 ≠ 1` in `𝐊^exp_k` and `𝐊_k` -/

section LNeOne

private theorem isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_sInf_maximal]
  intro I hI
  refine ⟨{J : Ideal ℤ | I ≤ J ∧ J.IsMaximal}, fun _ hJ => Or.inl hJ.2,
    le_antisymm (le_sInf fun _ hJ => hJ.1) ?_⟩
  by_cases hbot : I = ⊥
  · subst hbot
    intro x hx
    change x = 0
    by_contra hx0
    obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hpirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hpirr
    have hxJ : x ∈ Ideal.span {(p : ℤ)} := (Submodule.mem_sInf.mp hx) _ ⟨bot_le, hmax⟩
    have hdvd : (p : ℤ) ∣ x := Ideal.mem_span_singleton.mp hxJ
    have hnat : p ∣ x.natAbs := Int.natCast_dvd.mp hdvd
    have hle : p ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hnat
    omega
  · exact sInf_le ⟨le_rfl, hI.isMaximal hbot⟩

private theorem finite_of_finiteType_int_field (F : Type) [Field F] [Algebra.FiniteType ℤ F] :
    Finite F := by
  have : IsJacobsonRing ℤ := isJacobsonRing_int
  have hmod : Module.Finite ℤ F := finite_of_finite_type_of_isJacobsonRing ℤ F
  have hchar : ringChar F ≠ 0 := by
    intro h0
    have : CharP F 0 := ringChar.of_eq h0
    have : CharZero F := CharP.charP_to_charZero F
    have hintF : IsIntegral ℤ ((2 : F)⁻¹) := (Algebra.IsIntegral.of_finite ℤ F).isIntegral _
    have hmap : algebraMap ℚ F (1 / 2 : ℚ) = (2 : F)⁻¹ := by
      simp
    have hintQ : IsIntegral ℤ (1 / 2 : ℚ) := by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ F) (algebraMap ℚ F).injective]
      change IsIntegral ℤ (algebraMap ℚ F (1 / 2 : ℚ))
      rw [hmap]
      exact hintF
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
    have h2z : (2 * z : ℤ) = 1 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [show (z : ℚ) = 1 / 2 from hz]
      norm_num
    omega
  have hp : (ringChar F).Prime := (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hchar
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP F (ringChar F) := ringChar.charP F
  have : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  have : Module.Finite (ZMod (ringChar F)) F :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar F)) F
  exact Module.finite_of_finite (ZMod (ringChar F))

private theorem exists_finiteField_hom {k : Type} [Field k] (s : Finset k)
    (f : Subring.extend (⊥ : Subring k) s) (hf : f ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F)
      (φ : Subring.extend (⊥ : Subring k) s →+* F), φ f ≠ 0 := by
  classical
  let A := Subring.extend (⊥ : Subring k) s
  let sA : Finset A := s.attach.image fun x => ⟨x.1, Subring.subset_closure (Or.inr x.2)⟩
  have : Algebra.FiniteType ℤ A := by
    refine ⟨⟨sA, ?_⟩⟩
    rw [eq_top_iff]
    intro a _
    have hmem : (a : k) ∈ Subring.map A.subtype (Algebra.adjoin ℤ (sA : Set A)).toSubring := by
      have hle : A ≤ Subring.map A.subtype (Algebra.adjoin ℤ (sA : Set A)).toSubring := by
        refine Subring.closure_le.mpr ?_
        rintro x (hx | hx)
        · exact (bot_le : (⊥ : Subring k) ≤ _) hx
        · refine ⟨⟨x, Subring.subset_closure (Or.inr hx)⟩, ?_, rfl⟩
          exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))
      exact hle a.2
    obtain ⟨b, hb, hba⟩ := hmem
    have hEq : b = a := Subtype.ext hba
    rwa [← hEq]
  let B := Localization.Away f
  have hzero : (0 : A) ∉ Submonoid.powers f := by
    rintro ⟨n, hn⟩
    exact pow_ne_zero n hf hn
  have : Nontrivial B := ⟨⟨1, 0, fun h => by
    have hmap : algebraMap A B 1 = algebraMap A B 0 := by rwa [map_one, map_zero]
    obtain ⟨⟨c, hc⟩, hc0⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) B).mp hmap
    simp only [mul_one, mul_zero] at hc0
    exact hzero (hc0 ▸ hc)⟩⟩
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal B
  let F := B ⧸ 𝔪
  let : Field F := Ideal.Quotient.field 𝔪
  have hft : Algebra.FiniteType ℤ F :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ 𝔪) Ideal.Quotient.mk_surjective
  have : Finite F := @finite_of_finiteType_int_field F _ (by convert hft; exact Subsingleton.elim _ _)
  let : Fintype F := Fintype.ofFinite F
  let φ : A →+* F := (Ideal.Quotient.mk 𝔪).comp (algebraMap A B)
  have hunit : IsUnit (φ f) :=
    (IsLocalization.Away.algebraMap_isUnit f).map (Ideal.Quotient.mk 𝔪)
  exact ⟨F, inferInstance, inferInstance, φ, hunit.ne_zero⟩

private theorem exists_nontrivial_addChar (F : Type) [Field F] [Fintype F] :
    ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
  have hp : (ringChar F).Prime := by
    refine (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right fun h0 => ?_
    have : CharP F 0 := ringChar.of_eq h0
    have : CharZero F := CharP.charP_to_charZero F
    exact not_finite F
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP F (ringChar F) := ringChar.charP F
  have : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  have hζ := Complex.isPrimitiveRoot_exp (ringChar F) hp.ne_zero
  let ψ₀ : AddChar (ZMod (ringChar F)) ℂ := AddChar.zmodChar (ringChar F) hζ.pow_eq_one
  have hψ₀ : ψ₀ ≠ 1 := by
    simpa [ψ₀] using (AddChar.zmodChar_primitive_of_primitive_root (ringChar F) hζ)
      (one_ne_zero : (1 : ZMod (ringChar F)) ≠ 0)
  let b := Module.Basis.ofVectorSpace (ZMod (ringChar F)) F
  have hne : ∃ i, b.repr (1 : F) i ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 : b.repr (1 : F) = 0 := Finsupp.ext hall
    exact one_ne_zero (b.repr.injective (h1.trans (map_zero b.repr).symm))
  obtain ⟨i, _⟩ := hne
  let ℓ : F →ₗ[ZMod (ringChar F)] ZMod (ringChar F) := b.coord i
  refine ⟨ψ₀.compAddMonoidHom ℓ.toAddMonoidHom, fun h => hψ₀ ?_⟩
  ext a
  have h1 : (ψ₀.compAddMonoidHom ℓ.toAddMonoidHom) (a • b i) = 1 := by rw [h]; rfl
  simpa [ℓ, map_smul, b.coord_apply, b.repr_self] using h1

/-- **`𝕃 ≠ 1` in `𝐊^exp_k`** for every field `k` of characteristic zero: if `𝕃 = 1`, the
finite-field realization `T_{q,ψ}` (`FiniteField.lean`) at a finite quotient of a localization of a
finitely generated `ℤ`-subalgebra of `k` would give `q = 1` for a finite field of cardinality
`q ≥ 2`. -/
theorem KL_one_ne_one_exp (k : Type) [Field k] [CharZero k] :
    KL (ConsSet.pt k) true 1 ≠ 1 := by
  intro h
  let R : Subring k := ⊥
  let X : ExpModel R 0 := ExpModel.lPow 1
  let Y : ExpModel R 0 := ExpModel.lPow 0
  have hcls : X.cls = Y.cls := by
    rw [ExpModel.cls_lPow, ExpModel.cls_lPow]
    change KL (ConsSet.pt k) true 1 = KL (ConsSet.pt k) true 0
    exact h.trans (by rw [KL, KR.L, Lam.L_zero, ← Algebra.TensorProduct.one_def])
  obtain ⟨s, f, hf, hT⟩ := ExpModel.T_eq_of_cls_eq X Y hcls
  obtain ⟨F, _, _, φ, hφ⟩ := exists_finiteField_hom s f hf
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_addChar F
  have heq := hT F φ hφ ψ hψ Fin.elim0
  simp only [X, Y, ExpModel.T_lPow, Rat.cast_one, Real.rpow_one, Rat.cast_zero, Real.rpow_zero,
    Complex.ofReal_natCast, Complex.ofReal_one] at heq
  have hcard : Fintype.card F = 1 := Nat.cast_injective (R := ℂ) (by simpa using heq)
  exact absurd hcard (ne_of_gt Fintype.one_lt_card)

/-- **`𝕃 ≠ 1` in `𝐊_k`** for every field `k` of characteristic zero, via the ring homomorphism
`𝐊_k → 𝐊^exp_k`. -/
theorem KL_one_ne_one (k : Type) [Field k] [CharZero k] :
    KL (ConsSet.pt k) false 1 ≠ 1 := by
  intro h
  have hexp : KL (ConsSet.pt k) true 1 = 1 := by
    have h1 := congrArg (KR.toExp (ConsSet.pt k)) h
    simpa only [KR.toExp, KL, KR.map_L, map_one] using h1
  exact KL_one_ne_one_exp k hexp

/-- `(𝕃 - 1) · 𝕃^q ≠ 0` in `𝐊_k` (and `𝐊^exp_k`) for every `q ∈ ℚ`. -/
theorem KL_sub_one_mul_L_ne_zero (k : Type) [Field k] [CharZero k] (e : Bool) (q : ℚ) :
    (KL (ConsSet.pt k) e 1 - 1) * KL (ConsSet.pt k) e q ≠ 0 := by
  intro h
  have h0 : KL (ConsSet.pt k) e 1 - 1 = 0 := by
    have hmul := congrArg (· * KL (ConsSet.pt k) e (-q)) h
    rw [mul_assoc, KL, KL, KR.L_mul_L_neg, mul_one, zero_mul] at hmul
    exact hmul
  have h1 : KL (ConsSet.pt k) e 1 = 1 := sub_eq_zero.mp h0
  cases e
  · exact KL_one_ne_one k h1
  · exact KL_one_ne_one_exp k h1

end LNeOne

/-! ### Existence of ramified settings `K_e = k((s)) ⊇ K` and non-equality / non-determination -/

section RamifiedDiffers

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem isHenselian_laurentImage' {E : Type} [Field E]
    (hc : CanonicalStructure.IsCanonical (M := M)) (f : LaurentSeries E →+* VFType (M := M))
    (hf : ∀ a b, ambientValuation (f a) ≤ ambientValuation (f b) ↔
      laurentValuation E a ≤ laurentValuation E b) :
    IsHenselian (vfFieldSubstructure hc f.fieldRange) := by
  let B := vfFieldSubstructureBase hc f.fieldRange
  let _ := laurentValuation_henselian E
  refine isHenselian_of_valuedFieldImage (laurentValuation E) f _ (fun x => (B.mem_iff x).symm)
    ?_ hf ⟨laurentT E, HahnSeries.single_ne_zero one_ne_zero, (laurentValuation_lt_one E).ne⟩
  intro x hx hrv
  obtain ⟨a, ha⟩ := B.rv_lift x hx hrv
  exact ⟨a.val.val, (B.mem_iff _).mp a.property, a.val.property, ha⟩

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem laurentUniformizer_lt_one' {E : Type} [Field E]
    (f : LaurentSeries E →+* VFType (M := M))
    (hf : ∀ a b, ambientValuation (f a) ≤ ambientValuation (f b) ↔
      laurentValuation E a ≤ laurentValuation E b) :
    ambientValuation (f (laurentT E)) < 1 := by
  have h := (hf 1 (laurentT E)).not
  rw [map_one, map_one, map_one, not_le, not_le] at h
  exact h.mpr (laurentValuation_lt_one E)

/-- **Existence of ramified settings `K_e = k((s)) ⊇ K`** (Proposition 4.7 (3) and Proposition
4.13). For every `e ≥ 2`, there exists a setting `Le : LaurentSetting k M` such that:
(i) `Le.t ^ e = L.t`,
(ii) `L.S.base ≤ Le.S.base`, and
(iii) `Le.ι` agrees with `L.ι` on the constants `k`.

In particular, the hypotheses of `proposition_4_7_3`, `muK_ramified_differs`,
`muK_ramified_not_determined`, `proposition_4_13`, and `ramified_e` are satisfiable over every
`LaurentSetting k M`. -/
theorem exists_ramified (e : ℕ) (he : 2 ≤ e) :
    ∃ Le : LaurentSetting k M,
      Le.t ^ e = L.t ∧ L.S.base ≤ Le.S.base ∧
      ∀ c : k, Le.ι (HahnSeries.C c) = L.ι (HahnSeries.C c) := by
  obtain ⟨r, _, hr⟩ := RamifiedAux.exists_rootEnum L e (by omega)
  let s : VFType (M := M) := r ⟨0, by omega⟩
  have hs : s ^ e = L.t := by
    have hmem : s ∈ RamifiedAux.rootsSet L e := hr ▸ Set.mem_range_self (⟨0, by omega⟩ : Fin e)
    exact hmem
  have hm_t : (laurentT k).map (algebraMap k (AlgebraicClosure k)) =
      laurentT (AlgebraicClosure k) := by
    ext n
    simp [laurentT, HahnSeries.coeff_single]
  have hs' : s ^ e = L.ι' (laurentT (AlgebraicClosure k)) := by
    rw [hs, ← hm_t, L.ext]
    rfl
  let ι : LaurentSeries k →+* VFType (M := M) :=
    RamifiedAux.laurentAdjoinRootHom L.ι e (by omega) s hs
  let ι' : LaurentSeries (AlgebraicClosure k) →+* VFType (M := M) :=
    RamifiedAux.laurentAdjoinRootHom L.ι' e (by omega) s hs'
  have hι : ∀ a b : LaurentSeries k,
      ambientValuation (ι a) ≤ ambientValuation (ι b) ↔
        laurentValuation k a ≤ laurentValuation k b := by
    let w : Valuation (LaurentSeries k) _ := ambientValuation.comap ι
    refine RamifiedAux.laurent_valuation_unique e (by omega) w (fun a b => ?_)
    change ambientValuation (ι (RamifiedAux.laurentEmbedPow k e (by omega) a)) ≤
      ambientValuation (ι (RamifiedAux.laurentEmbedPow k e (by omega) b)) ↔ _
    rw [RamifiedAux.laurentAdjoinRootHom_comp_embedPow,
      RamifiedAux.laurentAdjoinRootHom_comp_embedPow]
    exact (laurentValuation_comparison_iff L.ι ambientValuation L.ambientValuation_t_lt_one).mpr
      L.val_ι a b
  have ht' : ambientValuation (L.ι' (laurentT (AlgebraicClosure k))) < 1 := by
    rw [← hm_t, L.ext]
    exact L.ambientValuation_t_lt_one
  have hι' : ∀ a b : LaurentSeries (AlgebraicClosure k),
      ambientValuation (ι' a) ≤ ambientValuation (ι' b) ↔
        laurentValuation (AlgebraicClosure k) a ≤ laurentValuation (AlgebraicClosure k) b := by
    let w : Valuation (LaurentSeries (AlgebraicClosure k)) _ := ambientValuation.comap ι'
    refine RamifiedAux.laurent_valuation_unique e (by omega) w (fun a b => ?_)
    change ambientValuation (ι' (RamifiedAux.laurentEmbedPow _ e (by omega) a)) ≤
      ambientValuation (ι' (RamifiedAux.laurentEmbedPow _ e (by omega) b)) ↔ _
    rw [RamifiedAux.laurentAdjoinRootHom_comp_embedPow,
      RamifiedAux.laurentAdjoinRootHom_comp_embedPow]
    exact (laurentValuation_comparison_iff L.ι' ambientValuation ht').mpr L.val_ι' a b
  have hext (a : LaurentSeries k) :
      ι' (a.map (algebraMap k (AlgebraicClosure k))) = ι a := by
    change ∑ j : Fin e,
        L.ι' (RamifiedAux.laurentSplit _ e (by omega) (a.map (algebraMap k (AlgebraicClosure k))) j) *
          s ^ (j : ℕ) =
      ∑ j : Fin e, L.ι (RamifiedAux.laurentSplit k e (by omega) a j) * s ^ (j : ℕ)
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit : RamifiedAux.laurentSplit _ e (by omega) (a.map (algebraMap k (AlgebraicClosure k))) j =
        (RamifiedAux.laurentSplit k e (by omega) a j).map (algebraMap k (AlgebraicClosure k)) := by
      ext i
      rfl
    rw [hsplit, L.ext]
  let N := vfFieldSubstructure L.hc ι.fieldRange
  let N' := vfFieldSubstructure L.hc ι'.fieldRange
  have hN := isHenselian_laurentImage' L.hc ι hι
  have hN' := isHenselian_laurentImage' L.hc ι' hι'
  have hNvf (x : VFType (M := M)) : x.val ∈ N ↔ x ∈ Set.range ι :=
    ((vfFieldSubstructureBase L.hc ι.fieldRange).mem_iff x).symm
  have hN'vf (x : VFType (M := M)) : x.val ∈ N' ↔ x ∈ Set.range ι' :=
    ((vfFieldSubstructureBase L.hc ι'.fieldRange).mem_iff x).symm
  have hK : Cardinal.mk (LaurentSeries k) < L.S.κ :=
    (Cardinal.mk_le_of_injective
      (f := fun a : LaurentSeries k => (⟨(L.ι a).val, (L.base_vf _).mpr ⟨a, rfl⟩⟩ : L.S.base))
      (fun _ _ h => L.ι.injective (Subtype.ext (congrArg (fun a : L.S.base => a.val) h)))).trans_lt
      L.S.small
  have hsmall : Cardinal.mk N < L.S.κ := by
    apply vfFieldSubstructure_small L.hc ι.fieldRange L.S.uncountable.le
    rw [← Cardinal.mk_congr ι.rangeRestrictFieldEquiv.toEquiv]
    exact hK
  let S := PaperBase.ofHenselian L.hc L.S.model00 L.S.κ L.S.uncountable L.S.saturated
    L.S.homogeneous N hsmall hN
  have hVFle (x : VFType (M := M)) (hx : x.val ∈ L.S.base) : x.val ∈ N := by
    obtain ⟨a, rfl⟩ := (L.base_vf x).mp hx
    exact (hNvf _).mpr ⟨RamifiedAux.laurentEmbedPow k e (by omega) a,
      RamifiedAux.laurentAdjoinRootHom_comp_embedPow L.ι e (by omega) s hs a⟩
  have hbase : L.S.base ≤ N := by
    intro x hx
    rcases TypedModelMap.sort_cover x with hvf | hrv
    · exact hVFle ⟨x, hvf⟩ hx
    · obtain ⟨a, ha, hvf, rfl⟩ := L.henselian.vfGenerated x hx hrv
      exact N.fun_mem Fn.rvMap ![a] (fun i => by
        rw [Fin.eq_zero i]
        exact hVFle ⟨a, hvf⟩ ha)
  let Le : LaurentSetting k M :=
    { hc := L.hc
      S := S
      henselian := hN
      ι := ι
      base_vf := hNvf
      val_ι := (laurentValuation_comparison_iff ι ambientValuation (laurentUniformizer_lt_one' ι hι)).mp hι
      S' := N'
      henselian' := hN'
      ι' := ι'
      ext := hext
      base'_vf := hN'vf
      val_ι' := (laurentValuation_comparison_iff ι' ambientValuation (laurentUniformizer_lt_one' ι' hι')).mp hι' }
  refine ⟨Le, ?_, hbase, fun c => ?_⟩
  · change (ι (laurentT k)) ^ e = L.t
    rw [RamifiedAux.laurentAdjoinRootHom_laurentT L.ι e he s hs, hs]
  · change ι (HahnSeries.C c) = L.ι (HahnSeries.C c)
    conv_lhs => rw [← RamifiedAux.laurentEmbedPow_C k e (by omega) c]
    exact RamifiedAux.laurentAdjoinRootHom_comp_embedPow L.ι e (by omega) s hs (HahnSeries.C c)

/-- **Existence of a ramified quadratic setting `K_2 = k((s)) ⊇ K`** with `s^2 = t` (showing the
hypotheses of `proposition_4_7_3`, `muK_ramified_differs`, `muK_ramified_not_determined`, and
`proposition_4_13` are satisfiable). -/
theorem exists_ramified_two :
    ∃ L2 : LaurentSetting k M,
      L2.t ^ 2 = L.t ∧ L.S.base ≤ L2.S.base ∧
      ∀ c : k, L2.ι (HahnSeries.C c) = L.ι (HahnSeries.C c) :=
  L.exists_ramified 2 le_rfl

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem ratValue_neg_inv_eq_neg_one (e : ℕ) (he : 1 ≤ e) (Le : LaurentSetting k M)
    (hLe : Le.t ^ e = L.t) :
    L.ratValue (-1 / (e : ℚ)) = Le.ratValue ((-1 : ℤ) : ℚ) := by
  have hvt : L.vt = Le.vt ^ (e : ℤ) := by
    refine (PaperI.Section4.vfFiniteValue_eq_zpow_iff L.t_ne_zero Le.t_ne_zero (e : ℤ)).mpr ?_
    rw [← hLe, map_pow, zpow_natCast]
  change L.ratValueAux (-1 / (e : ℚ)) = Le.ratValueAux ((-1 : ℤ) : ℚ)
  rw [Le.ratValueAux_intCast (-1)]
  have hpow : (Le.vt ^ (-1 : ℤ)) ^ e = L.vt ^ (-1 : ℤ) := by
    rw [hvt, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have h := L.ratValueAux_of_pow_eq (Le.vt ^ (-1 : ℤ)) (-1) e (by omega) hpow
  have hq : ((-1 : ℤ) : ℚ) / (e : ℕ) = (-1 / (e : ℚ)) := by simp
  rw [hq] at h
  exact h.symm

private theorem neg_inv_den_ne_one (e : ℕ) (he : 2 ≤ e) : ((-1 : ℚ) / (e : ℚ)).den ≠ 1 := by
  intro hden
  set q : ℚ := -1 / (e : ℚ)
  have hq : (q.num : ℚ) = q := by
    have h := q.num_div_den
    rw [hden, Nat.cast_one, div_one] at h
    exact h
  have hmul : (q.num : ℚ) * (e : ℚ) = -1 := by
    rw [hq]
    dsimp [q]
    exact div_mul_cancel₀ (-1 : ℚ) (Nat.cast_ne_zero.mpr (by omega))
  have hint : q.num * (e : ℤ) = -1 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    exact hmul
  have habs : q.num.natAbs * e = 1 := by
    have h := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul] using h
  have hle : e ≤ 1 := Nat.le_of_dvd Nat.one_pos ⟨q.num.natAbs, by rw [mul_comm, habs]⟩
  omega

private theorem ceil_neg_inv (e : ℕ) (he : 2 ≤ e) : ⌈(-1 : ℚ) / (e : ℚ)⌉ = 0 := by
  rw [Int.ceil_eq_iff]
  have hepos : (0 : ℚ) < (e : ℚ) := Nat.cast_pos.mpr (by omega)
  have hegt : (1 : ℚ) < (e : ℚ) := by exact_mod_cast (show 1 < e by omega)
  constructor
  · rw [Int.cast_zero, zero_sub, lt_div_iff₀ hepos]
    linarith
  · rw [Int.cast_zero, div_le_iff₀ hepos]
    norm_num

/-- **Proposition 4.7 (3), disc values for `e ≥ 2`.** Let `e ≥ 2`, `K_e = k((s)) ⊇ K` (encoded
as a setting `Le : LaurentSetting k M` with:
(i) `Le.t ^ e = L.t`, and
(ii) `L.S.base ≤ Le.S.base`),

with `μ_{K_e}` normalized by `v(s) = 1`. For `δ = -v(t)/e`,

  `μ_K(𝐨_δ) = μ_K(𝐜_δ) = 𝕃^{1/2}`,    `μ_{K_e}(𝐨_δ) = 𝕃^{1/2}`,    `μ_{K_e}(𝐜_δ) = 𝕃 · 𝕃^{1/2}`. -/
theorem proposition_4_7_3_e_values (e : ℕ) (he : 2 ≤ e) (Le : LaurentSetting k M)
    (hLe : Le.t ^ e = L.t) (hle : L.S.base ≤ Le.S.base) :
    L.muK (L.oK (-1 / (e : ℚ))) = KL _ false (1 / 2) ∧
    L.muK (L.cK (-1 / (e : ℚ))) = KL _ false (1 / 2) ∧
    Le.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (L.oK (-1 / (e : ℚ)))) =
      KL _ false (1 / 2) ∧
    Le.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (L.cK (-1 / (e : ℚ)))) =
      KL _ false 1 * KL _ false (1 / 2) := by
  have hK := L.proposition_4_6_3 (-1 / (e : ℚ)) (neg_inv_den_ne_one e he)
  have hceil : (⌈(-1 : ℚ) / (e : ℚ)⌉ : ℚ) = 0 := by
    rw [ceil_neg_inv e he]
    norm_num
  have hγ : L.ratValue (-1 / (e : ℚ)) = Le.ratValue ((-1 : ℤ) : ℚ) :=
    L.ratValue_neg_inv_eq_neg_one e (by omega) Le hLe
  have hc_congr : ∀ {γ₁ γ₂ : Γ M} (_ : γ₁ = γ₂)
      (h₁ : Bounded.GammaNamed (Le.S.base : Set M) γ₁)
      (h₂ : Bounded.GammaNamed (Le.S.base : Set M) γ₂),
      Bounded.cD Le.hc (ModelValueGroup M) h₁ = Bounded.cD Le.hc (ModelValueGroup M) h₂ := by
    rintro _ _ rfl _ _; rfl
  have ho_congr : ∀ {γ₁ γ₂ : Γ M} (_ : γ₁ = γ₂)
      (h₁ : Bounded.GammaNamed (Le.S.base : Set M) γ₁)
      (h₂ : Bounded.GammaNamed (Le.S.base : Set M) γ₂),
      Bounded.oD Le.hc (ModelValueGroup M) h₁ = Bounded.oD Le.hc (ModelValueGroup M) h₂ := by
    rintro _ _ rfl _ _; rfl
  have hc : Bounded.baseChange L.hc (ModelValueGroup M) hle (L.cK (-1 / (e : ℚ))) =
      Le.cK ((-1 : ℤ) : ℚ) :=
    (Bounded.baseChange_cD L.hc (ModelValueGroup M) hle _).trans
      (hc_congr hγ _ (Le.gammaNamed_ratValue _))
  have ho : Bounded.baseChange L.hc (ModelValueGroup M) hle (L.oK (-1 / (e : ℚ))) =
      Le.oK ((-1 : ℤ) : ℚ) :=
    (Bounded.baseChange_oD L.hc (ModelValueGroup M) hle _).trans
      (ho_congr hγ _ (Le.gammaNamed_ratValue _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hK.1, hceil, sub_zero]
  · rw [hK.2.1, hceil, sub_zero]
  · rw [ho, (Le.proposition_4_6_2 (-1)).2.1]
    congr 1
    norm_num
  · rw [hc, (Le.proposition_4_6_2 (-1)).2.2, KL, KL, KL, ← KR.L_add]
    congr 1
    norm_num

/-- **Proposition 4.7 (3), `μ_{K_e}` differs from `μ_K` for every `e ≥ 2`.** Given
(i) `e ≥ 2` and `Le : LaurentSetting k M` with `Le.t ^ e = L.t`, and
(ii) `L.S.base ≤ Le.S.base`,

the ring homomorphism `μ_{K_e} ∘ baseChange : K^⋄_K → 𝐊_k` differs from `μ_K` (already at
`𝐜_{-v(t)/e}`):

  `μ_{K_e} ∘ baseChange ≠ μ_K`. -/
theorem muK_ramified_e_differs (e : ℕ) (he : 2 ≤ e) (Le : LaurentSetting k M)
    (hLe : Le.t ^ e = L.t) (hle : L.S.base ≤ Le.S.base) :
    Le.muK.comp (Bounded.baseChange L.hc (ModelValueGroup M) hle) ≠ L.muK := by
  intro heq
  have hval := RingHom.congr_fun heq (L.cK (-1 / (e : ℚ)))
  simp only [RingHom.comp_apply] at hval
  obtain ⟨_, hcK, _, hcKe⟩ := L.proposition_4_7_3_e_values e he Le hLe hle
  rw [hcKe, hcK] at hval
  have hsub : (KL (ConsSet.pt k) false 1 - 1) * KL (ConsSet.pt k) false (1 / 2) = 0 := by
    rw [sub_mul, one_mul, hval, sub_self]
  exact KL_sub_one_mul_L_ne_zero k false (1 / 2) hsub

/-- **Proposition 4.7 (3) and the paragraph after Example 4.12, for every `e ≥ 2`.** Given
(i) `e ≥ 2` and `Le : LaurentSetting k M` with `Le.t ^ e = L.t`, and
(ii) `L.S.base ≤ Le.S.base`,

`μ_K` agrees on `𝐜_{-v(t)/e}` and `𝐨_{-v(t)/e}` whereas `μ_{K_e}` (after base change
`K^⋄_K → K^⋄_{K_e}`) separates them; consequently no map `F : 𝐊_k → 𝐊_k` satisfies

  `μ_{K_e} ∘ baseChange = F ∘ μ_K`. -/
theorem muK_ramified_e_not_determined (e : ℕ) (he : 2 ≤ e) (Le : LaurentSetting k M)
    (hLe : Le.t ^ e = L.t) (hle : L.S.base ≤ Le.S.base) :
    (∃ x y : L.KDK, L.muK x = L.muK y ∧
      Le.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle x) ≠
        Le.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle y)) ∧
    ¬ ∃ F : KVarPt k → KVarPt k, ∀ x : L.KDK,
      Le.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle x) = F (L.muK x) := by
  obtain ⟨hoK, hcK, hoKe, hcKe⟩ := L.proposition_4_7_3_e_values e he Le hLe hle
  have hne : Le.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (L.cK (-1 / (e : ℚ)))) ≠
      Le.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (L.oK (-1 / (e : ℚ)))) := by
    rw [hcKe, hoKe]
    intro h
    have hsub : (KL (ConsSet.pt k) false 1 - 1) * KL (ConsSet.pt k) false (1 / 2) = 0 := by
      rw [sub_mul, one_mul, h, sub_self]
    exact KL_sub_one_mul_L_ne_zero k false (1 / 2) hsub
  have heqK : L.muK (L.cK (-1 / (e : ℚ))) = L.muK (L.oK (-1 / (e : ℚ))) :=
    hcK.trans hoK.symm
  refine ⟨⟨L.cK (-1 / (e : ℚ)), L.oK (-1 / (e : ℚ)), heqK, hne⟩, ?_⟩
  rintro ⟨F, hF⟩
  exact hne ((hF _).trans ((congrArg F heqK).trans (hF _).symm))

/-- **Proposition 4.7 (3), witness at `𝐜_{-v(t)/2}`.** Under the hypotheses of `proposition_4_7_3`,
`μ_{K_2}(𝐜_{-v(t)/2}) ≠ μ_K(𝐜_{-v(t)/2})`. -/
theorem muK_ramified_differs_at_c (L2 : LaurentSetting k M) (hL2 : L2.t ^ 2 = L.t)
    (hle : L.S.base ≤ L2.S.base) :
    L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (L.cK (-1 / 2))) ≠
      L.muK (L.cK (-1 / 2)) := by
  have h2 := L.proposition_4_7_3_e_values 2 le_rfl L2 hL2 hle
  have hq : (-1 : ℚ) / ((2 : ℕ) : ℚ) = -1 / 2 := by norm_num
  rw [hq] at h2
  rw [h2.2.2.2, h2.2.1]
  intro h
  have hsub : (KL (ConsSet.pt k) false 1 - 1) * KL (ConsSet.pt k) false (1 / 2) = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  exact KL_sub_one_mul_L_ne_zero k false (1 / 2) hsub

/-- **Proposition 4.7 (3), `μ_{K_2}` differs from `μ_K`.** Under the hypotheses of
`proposition_4_7_3`:
(i) `L2 : LaurentSetting k M` with `L2.t ^ 2 = L.t`, and
(ii) `L.S.base ≤ L2.S.base`,

the ring homomorphism `μ_{K_2} ∘ baseChange : K^⋄_K → 𝐊_k` is not equal to `μ_K` (they differ at
`𝐜_δ`, `δ = -v(t)/2`). -/
theorem muK_ramified_differs (L2 : LaurentSetting k M) (hL2 : L2.t ^ 2 = L.t)
    (hle : L.S.base ≤ L2.S.base) :
    L2.muK.comp (Bounded.baseChange L.hc (ModelValueGroup M) hle) ≠ L.muK :=
  L.muK_ramified_e_differs 2 le_rfl L2 hL2 hle

/-- **Proposition 4.7 (3) and the paragraph after Example 4.12, `μ_{K_2}` is not determined by
`μ_K`.** Under the hypotheses of `proposition_4_7_3`:
(i) `L2 : LaurentSetting k M` with `L2.t ^ 2 = L.t`, and
(ii) `L.S.base ≤ L2.S.base`,

there exist `x, y ∈ K^⋄_K` (namely `x = 𝐜_{-v(t)/2}` and `y = 𝐨_{-v(t)/2}`) with
`μ_K(x) = μ_K(y)` and `μ_{K_2}(x) ≠ μ_{K_2}(y)` after base change; consequently no map
`F : 𝐊_k → 𝐊_k` satisfies

  `μ_{K_2} ∘ baseChange = F ∘ μ_K`. -/
theorem muK_ramified_not_determined (L2 : LaurentSetting k M) (hL2 : L2.t ^ 2 = L.t)
    (hle : L.S.base ≤ L2.S.base) :
    (∃ x y : L.KDK, L.muK x = L.muK y ∧
      L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle x) ≠
        L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle y)) ∧
    ¬ ∃ F : KVarPt k → KVarPt k, ∀ x : L.KDK,
      L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle x) = F (L.muK x) :=
  L.muK_ramified_e_not_determined 2 le_rfl L2 hL2 hle

/-- **Proposition 4.7 (3) and the paragraph after Example 4.12, on `KRC_K`.** Under the hypotheses
of `proposition_4_7_3`:
(i) `L2 : LaurentSetting k M` with `L2.t ^ 2 = L.t`, and
(ii) `L.S.base ≤ L2.S.base`,

`μ_{K_2}` composed with `baseChangeKRC` differs from `μ_K` on `KRC_K` and is not determined by
`μ_K` on `KRC_K`:

  `μ_{K_2} ∘ baseChangeKRC ≠ μ_K`,    `¬ ∃ F : 𝐊_k → 𝐊_k, μ_{K_2} ∘ baseChangeKRC = F ∘ μ_K`. -/
theorem muKRC_ramified_not_determined (L2 : LaurentSetting k M) (hL2 : L2.t ^ 2 = L.t)
    (hle : L.S.base ≤ L2.S.base) :
    L2.muKRC.comp (Bounded.baseChangeKRC L.hc (ModelValueGroup M) hle) ≠ L.muKRC ∧
    (∃ x y : L.KRCK, L.muKRC x = L.muKRC y ∧
      L2.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) hle x) ≠
        L2.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) hle y)) ∧
    ¬ ∃ F : KVarPt k → KVarPt k, ∀ x : L.KRCK,
      L2.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) hle x) = F (L.muKRC x) := by
  have h1 (x : L.KDK) : L.muKRC (L.toKRC x) = L.muK x := rfl
  have h2 (x : L.KDK) :
      L2.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) hle (L.toKRC x)) =
        L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle x) := rfl
  obtain ⟨⟨x, y, hxy, hne⟩, _⟩ := L.muK_ramified_not_determined L2 hL2 hle
  refine ⟨?_, ⟨L.toKRC x, L.toKRC y, by rwa [h1, h1], by rwa [h2, h2]⟩, ?_⟩
  · intro heq
    apply L.muK_ramified_differs_at_c L2 hL2 hle
    have := RingHom.congr_fun heq (L.toKRC (L.cK (-1 / 2)))
    simpa only [RingHom.comp_apply, h1, h2] using this
  · rintro ⟨F, hF⟩
    exact hne (by
      rw [← h2 x, ← h2 y, hF (L.toKRC x), hF (L.toKRC y), h1 x, h1 y, hxy])

/-- **After Example 4.12, on `KCC_K`.** Under the hypotheses of `proposition_4_7_3`:
(i) `L2 : LaurentSetting k M` with `L2.t ^ 2 = L.t`, and
(ii) `L.S.base ≤ L2.S.base`,

`μ^exp_{K_2}` composed with `kccBc` differs from `μ^exp_K` on `KCC_K` and is not determined by
`μ^exp_K`:

  `μ^exp_{K_2} ∘ kccBc ≠ μ^exp_K`,    `¬ ∃ F : 𝐊^exp_k → 𝐊^exp_k, μ^exp_{K_2} ∘ kccBc = F ∘ μ^exp_K`. -/
theorem muExpK_ramified_not_determined (L2 : LaurentSetting k M) (hL2 : L2.t ^ 2 = L.t)
    (hle : L.S.base ≤ L2.S.base) :
    L2.muExpK.comp (FourierSection5.Bdd.kccBc (S := L.SetK) (T := L2.SetK) hle) ≠ L.muExpK ∧
    (∃ x y : L.KCCK, L.muExpK x = L.muExpK y ∧
      L2.muExpK (FourierSection5.Bdd.kccBc (S := L.SetK) (T := L2.SetK) hle x) ≠
        L2.muExpK (FourierSection5.Bdd.kccBc (S := L.SetK) (T := L2.SetK) hle y)) ∧
    ¬ ∃ F : KExpPt k → KExpPt k, ∀ x : L.KCCK,
      L2.muExpK (FourierSection5.Bdd.kccBc (S := L.SetK) (T := L2.SetK) hle x) = F (L.muExpK x) := by
  let x : L.KCCK := FourierSection3.Bdd.toKCC L.SetK (L.toKRC (L.cK (-1 / 2)))
  let y : L.KCCK := FourierSection3.Bdd.toKCC L.SetK (L.toKRC (L.oK (-1 / 2)))
  have hval := L.proposition_4_7_3_e_values 2 le_rfl L2 hL2 hle
  have hq : (-1 : ℚ) / ((2 : ℕ) : ℚ) = -1 / 2 := by norm_num
  rw [hq] at hval
  have hxK : L.muExpK x = KL _ true (1 / 2) := by
    rw [show L.muExpK x = KR.toExp _ (L.muKRC (L.toKRC (L.cK (-1 / 2)))) from L.theorem_4_11.2.1 _]
    change KR.toExp _ (L.muK (L.cK (-1 / 2))) = _
    rw [hval.2.1, KR.toExp, KL, KR.map_L]
  have hyK : L.muExpK y = KL _ true (1 / 2) := by
    rw [show L.muExpK y = KR.toExp _ (L.muKRC (L.toKRC (L.oK (-1 / 2)))) from L.theorem_4_11.2.1 _]
    change KR.toExp _ (L.muK (L.oK (-1 / 2))) = _
    rw [hval.1, KR.toExp, KL, KR.map_L]
  have hxK2 : L2.muExpK (FourierSection5.Bdd.kccBc (S := L.SetK) (T := L2.SetK) hle x) =
      KL _ true 1 * KL _ true (1 / 2) := by
    rw [show FourierSection5.Bdd.kccBc (S := L.SetK) (T := L2.SetK) hle x =
        FourierSection3.Bdd.toKCC L2.SetK
          (Bounded.baseChangeKRC L.hc (ModelValueGroup M) hle (L.toKRC (L.cK (-1 / 2))))
        from FourierSection5.Bdd.kccBc_toKCC hle _,
      L2.theorem_4_11.2.1]
    change KR.toExp _ (L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (L.cK (-1 / 2)))) = _
    rw [hval.2.2.2, map_mul, KR.toExp, KL, KR.map_L, KL, KR.map_L]
  have hyK2 : L2.muExpK (FourierSection5.Bdd.kccBc (S := L.SetK) (T := L2.SetK) hle y) =
      KL _ true (1 / 2) := by
    rw [show FourierSection5.Bdd.kccBc (S := L.SetK) (T := L2.SetK) hle y =
        FourierSection3.Bdd.toKCC L2.SetK
          (Bounded.baseChangeKRC L.hc (ModelValueGroup M) hle (L.toKRC (L.oK (-1 / 2))))
        from FourierSection5.Bdd.kccBc_toKCC hle _,
      L2.theorem_4_11.2.1]
    change KR.toExp _ (L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (L.oK (-1 / 2)))) = _
    rw [hval.2.2.1, KR.toExp, KL, KR.map_L]
  have hne : KL (ConsSet.pt k) true 1 * KL (ConsSet.pt k) true (1 / 2) ≠
      KL (ConsSet.pt k) true (1 / 2) := by
    intro h
    have hsub : (KL (ConsSet.pt k) true 1 - 1) * KL (ConsSet.pt k) true (1 / 2) = 0 := by
      rw [sub_mul, one_mul, h, sub_self]
    exact KL_sub_one_mul_L_ne_zero k true (1 / 2) hsub
  refine ⟨?_, ⟨x, y, hxK.trans hyK.symm, by rw [hxK2, hyK2]; exact hne⟩, ?_⟩
  · intro heq
    have h := RingHom.congr_fun heq x
    simp only [RingHom.comp_apply] at h
    rw [hxK2, hxK] at h
    exact hne h
  · rintro ⟨F, hF⟩
    have h := (hF x).trans ((congrArg F (hxK.trans hyK.symm)).trans (hF y).symm)
    rw [hxK2, hyK2] at h
    exact hne h

end LaurentSetting

end RamifiedDiffers

end SpecializingHK.PaperIII.Section4

end
