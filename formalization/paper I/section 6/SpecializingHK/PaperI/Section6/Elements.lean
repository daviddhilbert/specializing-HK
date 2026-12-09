import SpecializingHK.PaperI.Section6.Syntax
import SpecializingHK.PaperI.Section6.LocalFields
import SpecializingHK.PaperI.Section6.RootedFilter
import SpecializingHK.PaperI.Section6.Models
import SpecializingHK.PaperI.Section6.RootBridge
import SpecializingHK.PaperI.Section6.Base
import SpecializingHK.PaperI.Section6.Families

/-!
# Paper I, §6, Lemma 6.2: specialization of elements and functions over `𝕊_{E,ϖ}`

This file formalizes Lemma 6.2 (`\label{num:elements}`), extending Lemma 4.7 (`base_spec_*` in
`Section4/PointedBase.lean`) from `𝕊_ϖ` to `𝕊_{E,ϖ} = dcl(ϖ, ϑ)` with the root `ϑ` carried as
VF coordinate `0` (so element-defining formulas have type `LRVpt.Formula (Params 2 0)` in
`(root, value)`):

* `LocalGermE P`: the ring `(∏_{T ∈ 𝔏_E} T)/𝔉_E` of families indexed by `RootedLocalField P`
  modulo agreement on a member of `largePE P`.
* `localValueE`: the local value `a_T ∈ T` defined by a formula `φ(ϑ, x)` (the unique `x` with
  `T ⊨ φ(ϑ_T, x)`, or `0` if none or more than one).
* `holds_HEN0_root_of_downward`, `eventually_root_of_downward`: root-guarded downward transfer from
  a single root in a model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` to every model `(K, ϖ, r)` of `HEN_{0,E}` (using
  root-type transfer `holds_iff_of_root` and `exists_henRealization_root`) and hence to every
  `T ∈ 𝔏_E` with `p_T` large (via `eventually_models_of_HEN0`).
* **Lemma 6.2 (1)**: `root_base_spec_1`, `root_base_spec_1'` (deriving `IsCanonical` from
  `ModelsTheory ϖU ACVFpt` via `isCanonical_of_ACVFpt`), `root_base_spec_1_local`,
  `root_base_spec_1_indep`.
* **Lemma 6.2 (2)**: `PrimitivePolynomial.exists_intPoly_div` (every element of `E = D.NumberField`
  is `g(ϑ)/d` for `g ∈ ℤ[y]`, `0 ≠ d ∈ ℤ`), `theta_mem_integers_of_leadingCoeff_lt`,
  `rootBaseResidueMap`, `root_base_spec_2_residue`, `root_base_spec_2_residue'`,
  `root_base_spec_2_residue_of_equiv`, `root_base_spec_2_residue_of_equiv'`, and
  `root_base_spec_2`, `root_base_spec_2'` (injective ring homomorphism
  `VF(𝕊_{E,ϖ}) →+* LocalGermE D.P`, valuation specialization, and residue specialization).
* **Lemma 6.2 (3)**: `root_base_spec_3_allRoots`, `root_base_spec_3`,
  `root_base_spec_3_graph_allRoots`, `root_base_spec_3_graph` (families of functions and graphs
  over `𝕊_{E,ϖ}`, lifting a fixed-root hypothesis via `holds_iff_of_root` and applying
  `base_spec_3` / `base_spec_3_graph` at `familyBaseE`).
* `lemma_6_2`, `lemma_6_2'`: bundled statements of Lemma 6.2 (with and without a separate
  `IsCanonical` hypothesis).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open scoped ValuativeRel
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecialTransformations.Section6
open ACVFQE.Models.HenselianTheory (FieldInterpretation)

namespace SpecializingHK.PaperI.Section6

open SpecializingHK.PaperI.Section2
open SpecializingHK.PaperI.Section4

/-! ## The ring `(∏_{L ∈ 𝔏_E} L)/𝔉_E` -/

/-- `(∏_{L ∈ 𝔏_E} L)/𝔉_E`: families `(a_T)_{T ∈ 𝔏_E}` modulo agreement on a member of `𝔉_E`. -/
def LocalGermE (P : Polynomial ℤ) : Type 1 :=
  Quotient (Filter.productSetoid (largePE P)
    (fun T : RootedLocalField P => T.toPointedLocalField.carrier))

private def localRingConE (P : Polynomial ℤ) :
    RingCon (∀ T : RootedLocalField P, T.toPointedLocalField.carrier) where
  toSetoid := Filter.productSetoid (largePE P) _
  add' h₁ h₂ := (h₁.and h₂).mono fun _ ⟨e₁, e₂⟩ => congrArg₂ (· + ·) e₁ e₂
  mul' h₁ h₂ := (h₁.and h₂).mono fun _ ⟨e₁, e₂⟩ => congrArg₂ (· * ·) e₁ e₂

/-- The ring structure of `(∏_{L ∈ 𝔏_E} L)/𝔉_E` (pointwise operations). -/
instance (P : Polynomial ℤ) : CommRing (LocalGermE P) :=
  inferInstanceAs (CommRing (localRingConE P).Quotient)

/-- The class of a family `(a_T)_{T ∈ 𝔏_E}` in `(∏_{L ∈ 𝔏_E} L)/𝔉_E`. -/
def LocalGermE.mk {P : Polynomial ℤ}
    (a : ∀ T : RootedLocalField P, T.toPointedLocalField.carrier) : LocalGermE P :=
  Quotient.mk _ a

/-- Two families represent the same germ in `LocalGermE P` iff they agree for all `T ∈ 𝔏_E`
above some residue-characteristic cutoff. -/
theorem LocalGermE.mk_eq_mk_iff {P : Polynomial ℤ}
    (a b : ∀ T : RootedLocalField P, T.toPointedLocalField.carrier) :
    LocalGermE.mk a = LocalGermE.mk b ↔
      ∃ N : ℕ, ∀ T : RootedLocalField P, N < T.toPointedLocalField.p → a T = b T :=
  Quotient.eq.trans (eventually_largePE_iff fun T => a T = b T)

/-! ## Presentation of elements of `E = D.NumberField` as `g(ϑ)/d` -/

/-- Every element of `E = D.NumberField = ℚ(ϑ)` can be written as `g(ϑ) / d` for a polynomial
`g ∈ ℤ[y]` and a nonzero integer `d ∈ ℤ`. -/
theorem PrimitivePolynomial.exists_intPoly_div (D : PrimitivePolynomial) (e : D.NumberField) :
    ∃ (g : Polynomial ℤ) (d : ℤ), d ≠ 0 ∧
      e = g.eval₂ (Int.castRingHom D.NumberField) D.gen / (d : D.NumberField) := by
  let pQ := D.P.map (Int.castRingHom ℚ)
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (g := pQ) e
  let dNat : ℕ := ∏ i ∈ q.support, (q.coeff i).den
  have hdNat : dNat ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (q.coeff i).den_nz
  let d : ℤ := (dNat : ℤ)
  have hd : d ≠ 0 := Int.natCast_ne_zero.mpr hdNat
  let g : Polynomial ℤ :=
    ∑ i ∈ q.support, Polynomial.monomial i ((q.coeff i).num * ((dNat / (q.coeff i).den : ℕ) : ℤ))
  have hmap : g.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * q := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    change (g.coeff n : ℚ) = (d : ℚ) * q.coeff n
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Polynomial.mem_support_iff]
    by_cases hqn : q.coeff n = 0
    · simp [hqn]
    · simp only [ite_eq_left hqn, Int.cast_mul, Int.cast_natCast]
      have hdvd : (q.coeff n).den ∣ dNat :=
        Finset.dvd_prod_of_mem (fun i => (q.coeff i).den)
          (Polynomial.mem_support_iff.mpr hqn)
      have hmul : ((dNat / (q.coeff n).den : ℕ) : ℚ) * ((q.coeff n).den : ℚ) = (d : ℚ) := by
        simp only [d, Int.cast_natCast]
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden0 : ((q.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff n).den_nz
      calc
        ((q.coeff n).num : ℚ) * ((dNat / (q.coeff n).den : ℕ) : ℚ)
            = ((q.coeff n).num : ℚ) * (((dNat / (q.coeff n).den : ℕ) : ℚ) *
                ((q.coeff n).den : ℚ)) / ((q.coeff n).den : ℚ) := by
              rw [← mul_assoc, mul_div_cancel_right₀ _ hden0]
        _ = (d : ℚ) * (((q.coeff n).num : ℚ) / ((q.coeff n).den : ℚ)) := by
              rw [hmul, mul_comm ((q.coeff n).num : ℚ), mul_div_assoc]
        _ = (d : ℚ) * q.coeff n := by rw [Rat.num_div_den]
  have heval : g.eval₂ (Int.castRingHom D.NumberField) D.gen = (d : D.NumberField) * e := by
    have hcomp : (algebraMap ℚ D.NumberField).comp (Int.castRingHom ℚ) =
        Int.castRingHom D.NumberField := RingHom.ext_int _ _
    have haeval : Polynomial.aeval D.gen (g.map (Int.castRingHom ℚ)) =
        g.eval₂ (Int.castRingHom D.NumberField) D.gen := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    rw [← haeval, hmap, map_mul, Polynomial.aeval_C]
    have hC : algebraMap ℚ D.NumberField (d : ℚ) = (d : D.NumberField) := map_intCast _ d
    rw [hC, PrimitivePolynomial.gen, AdjoinRoot.aeval_eq, hq]
  have hdE : (d : D.NumberField) ≠ 0 := by
    have : CharZero D.NumberField :=
      charZero_of_injective_algebraMap (algebraMap ℚ D.NumberField).injective
    exact Int.cast_ne_zero.mpr hd
  refine ⟨g, d, hd, ?_⟩
  rw [heval, mul_div_cancel_left₀ _ hdE]

/-! ## Local integrality of `ϑ_T` and residues of integer denominators -/

private theorem int_cast_residue_ne_zero_of_natAbs_lt (L : PointedLocalField)
    {d : ℤ} (hd : d ≠ 0) (hp : d.natAbs < L.p) : (d : 𝓀[L.carrier]) ≠ 0 := by
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hnotdvd : ¬ L.p ∣ d.natAbs := Nat.not_dvd_of_pos_of_lt hpos hp
  have hnat : (d.natAbs : 𝓀[L.carrier]) ≠ 0 := fun hzero =>
    hnotdvd ((CharP.cast_eq_zero_iff 𝓀[L.carrier] L.p d.natAbs).mp hzero)
  rcases Int.natAbs_eq d with h | h
  · rw [h, Int.cast_natCast]; exact hnat
  · have h' : d = -(d.natAbs : ℤ) := by omega
    rw [h', Int.cast_neg, Int.cast_natCast, neg_ne_zero]
    exact hnat

private theorem vL_intCast_le_one (L : PointedLocalField) (c : ℤ) :
    vL L.carrier (c : L.carrier) ≤ 1 := by
  have hm : ((c : 𝒪[L.carrier]) : L.carrier) = (c : L.carrier) :=
    map_intCast (𝒪[L.carrier]).subtype c
  exact hm ▸ (c : 𝒪[L.carrier]).property

private theorem vL_intCast_eq_one_of_residue_ne_zero (L : PointedLocalField)
    {d : ℤ} (hne : (d : 𝓀[L.carrier]) ≠ 0) : vL L.carrier (d : L.carrier) = 1 := by
  apply le_antisymm (vL_intCast_le_one L d)
  by_contra hlt
  have hmemd : (d : 𝒪[L.carrier]) ∈ IsLocalRing.maximalIdeal 𝒪[L.carrier] := by
    apply Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr
    have hm : ((d : 𝒪[L.carrier]) : L.carrier) = (d : L.carrier) :=
      map_intCast (𝒪[L.carrier]).subtype d
    exact hm.symm ▸ not_le.mp hlt
  have hz := (IsLocalRing.residue_eq_zero_iff (d : 𝒪[L.carrier])).mpr hmemd
  rw [map_intCast] at hz
  exact hne hz

private theorem pow_lt_pow_of_one_lt {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {c : Γ} (hc : 1 < c) {k n : ℕ} (hkn : k < n) : c ^ k < c ^ n := by
  have hc0 : c ≠ 0 := ne_of_gt (lt_trans zero_lt_one hc)
  have hone_le : ∀ m : ℕ, 1 ≤ c ^ m := fun m => by
    induction m with
    | zero => rw [pow_zero]
    | succ m ih =>
      rw [pow_succ]
      calc
        (1 : Γ) = 1 * 1 := (mul_one 1).symm
        _ ≤ c ^ m * c := mul_le_mul' ih hc.le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hkn
  have h1lt : 1 < c ^ (m + 1) := by
    rw [pow_succ]
    calc
      (1 : Γ) < c := hc
      _ = 1 * c := (one_mul c).symm
      _ ≤ c ^ m * c := mul_le_mul' (hone_le m) le_rfl
  rw [show k + m + 1 = k + (m + 1) by omega, pow_add]
  refine lt_of_le_of_ne ?_ ?_
  · calc
      c ^ k = c ^ k * 1 := (mul_one _).symm
      _ ≤ c ^ k * c ^ (m + 1) := mul_le_mul' le_rfl h1lt.le
  · intro heq
    have : (1 : Γ) = c ^ (m + 1) :=
      mul_left_cancel₀ (pow_ne_zero k hc0) ((mul_one (c ^ k)).trans heq)
    exact (ne_of_lt h1lt) this

private theorem vL_sum_lt {L : PointedLocalField} {ι : Type*} (s : Finset ι)
    (f : ι → L.carrier) {γ : ValuativeRel.ValueGroupWithZero L.carrier} (hγ : 0 < γ)
    (hf : ∀ i ∈ s, vL L.carrier (f i) < γ) :
    vL L.carrier (∑ i ∈ s, f i) < γ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, map_zero]
    exact hγ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc
      vL L.carrier (f a + ∑ i ∈ s, f i)
          ≤ max (vL L.carrier (f a)) (vL L.carrier (∑ i ∈ s, f i)) := (vL L.carrier).map_add _ _
      _ < γ := max_lt (hf a (Finset.mem_insert_self a s))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- For `p_T > |P.leadingCoeff|` (with `P.leadingCoeff ≠ 0`), the chosen root `ϑ_T` is integral
in `T`. -/
theorem theta_mem_integers_of_leadingCoeff_lt {P : Polynomial ℤ} (hP : P.leadingCoeff ≠ 0)
    (T : RootedLocalField P) (hp : P.leadingCoeff.natAbs < T.toPointedLocalField.p) :
    T.theta ∈ 𝒪[T.toPointedLocalField.carrier] := by
  let L := T.toPointedLocalField
  change vL L.carrier T.theta ≤ 1
  by_contra hnotle
  have hgt : 1 < vL L.carrier T.theta := not_le.mp hnotle
  have hlead_val : vL L.carrier (P.leadingCoeff : L.carrier) = 1 :=
    vL_intCast_eq_one_of_residue_ne_zero L
      (int_cast_residue_ne_zero_of_natAbs_lt L hP hp)
  have hsum_eq : (∑ k ∈ Finset.range P.natDegree,
        (P.coeff k : L.carrier) * T.theta ^ k) +
      (P.leadingCoeff : L.carrier) * T.theta ^ P.natDegree = 0 := by
    have h0 := T.root_eq
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h0
    simpa only [Int.coe_castRingHom, Polynomial.coeff_natDegree] using h0
  have hneg : (P.leadingCoeff : L.carrier) * T.theta ^ P.natDegree =
      -(∑ k ∈ Finset.range P.natDegree, (P.coeff k : L.carrier) * T.theta ^ k) :=
    eq_neg_of_add_eq_zero_right hsum_eq
  have hlhs : vL L.carrier ((P.leadingCoeff : L.carrier) * T.theta ^ P.natDegree) =
      vL L.carrier T.theta ^ P.natDegree := by
    rw [map_mul, hlead_val, one_mul, map_pow]
  have hpow_pos : 0 < vL L.carrier T.theta ^ P.natDegree :=
    lt_of_lt_of_le zero_lt_one (by
      induction P.natDegree with
      | zero => rw [pow_zero]
      | succ m ih =>
        rw [pow_succ]
        calc
          (1 : ValuativeRel.ValueGroupWithZero L.carrier) = 1 * 1 := (mul_one 1).symm
          _ ≤ vL L.carrier T.theta ^ m * vL L.carrier T.theta := mul_le_mul' ih hgt.le)
  have hrhs : vL L.carrier (∑ k ∈ Finset.range P.natDegree,
        (P.coeff k : L.carrier) * T.theta ^ k) <
      vL L.carrier T.theta ^ P.natDegree := by
    refine vL_sum_lt _ _ hpow_pos fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [map_mul, map_pow]
    calc
      vL L.carrier (P.coeff k : L.carrier) * vL L.carrier T.theta ^ k
          ≤ 1 * vL L.carrier T.theta ^ k := mul_le_mul' (vL_intCast_le_one L _) le_rfl
      _ = vL L.carrier T.theta ^ k := one_mul _
      _ < vL L.carrier T.theta ^ P.natDegree := pow_lt_pow_of_one_lt hgt hk
  have hcontra : vL L.carrier T.theta ^ P.natDegree < vL L.carrier T.theta ^ P.natDegree := by
    calc
      vL L.carrier T.theta ^ P.natDegree
          = vL L.carrier ((P.leadingCoeff : L.carrier) * T.theta ^ P.natDegree) := hlhs.symm
      _ = vL L.carrier (-(∑ k ∈ Finset.range P.natDegree,
            (P.coeff k : L.carrier) * T.theta ^ k)) := congrArg (vL L.carrier) hneg
      _ = vL L.carrier (∑ k ∈ Finset.range P.natDegree,
            (P.coeff k : L.carrier) * T.theta ^ k) := (vL L.carrier).map_neg _
      _ < vL L.carrier T.theta ^ P.natDegree := hrhs
  exact lt_irrefl _ hcontra

private theorem intPoly_eval_mem_integers_of_mem {L : PointedLocalField} {x : L.carrier}
    (hx : x ∈ 𝒪[L.carrier]) (g : Polynomial ℤ) :
    g.eval₂ (Int.castRingHom L.carrier) x ∈ 𝒪[L.carrier] := by
  let xO : 𝒪[L.carrier] := ⟨x, hx⟩
  have hcoe : ((g.eval₂ (Int.castRingHom 𝒪[L.carrier]) xO : 𝒪[L.carrier]) : L.carrier) =
      g.eval₂ (Int.castRingHom L.carrier) x := by
    have h := Polynomial.hom_eval₂ g (Int.castRingHom 𝒪[L.carrier]) (𝒪[L.carrier]).subtype xO
    have hcomp : (𝒪[L.carrier]).subtype.comp (Int.castRingHom 𝒪[L.carrier]) =
        Int.castRingHom L.carrier := RingHom.ext_int _ _
    rw [hcomp] at h
    exact h
  exact hcoe ▸ (g.eval₂ (Int.castRingHom 𝒪[L.carrier]) xO).property

/-! ## Rooted formulas, `localValueE`, and root-guarded downward transfer -/

/-- A syntactic root lies in the `VF` sort. -/
theorem IsRootAt.iVF {M : Type} [LRV.Structure M] {ϖ : M} {P : Polynomial ℤ} {y : M}
    (hy : IsRootAt ϖ P y) : iVF y := by
  rw [IsRootAt, Holds, rootFormula, Formula.realize_relabel] at hy
  change (_ ⊓ _ : LRVpt.Formula (Fin 1)).Realize (M := Pointed M ϖ) _ at hy
  have hv := (Formula.realize_inf.mp hy).1
  exact (Formula.realize_rel₁ (L := LRVpt) (M := Pointed M ϖ) (R := Sum.inl Rel.memVF)
    (t := .var 0) (v := ![y] ∘ fun _ => 0)).mp hv

/-- Every model of `HEN₀` satisfies the valued-field core `HenselianTheory.valuedField`. -/
theorem valuedField_of_modelsTheory_HEN0 {K : Type} [LRV.Structure K] {ϖ : K}
    (hK : ModelsTheory ϖ HEN0) : K ⊨ HenselianTheory.valuedField := by
  have hhen : K ⊨ HenselianTheory.canonicalHen00 := ((modelsTheory_HEN0_iff ϖ).mp hK).1
  exact SpecialTransformations.Section6.NativeValuation.valuedField_of_hen00
    (Theory.model_union_iff.mp hhen).1

/-- In a model of `HEN₀`, the syntactic and semantic root conditions agree. -/
theorem isRootAt_iff_isVFRoot_of_HEN0 {K : Type} [LRV.Structure K] {ϖ : K}
    (hK : ModelsTheory ϖ HEN0) (P : Polynomial ℤ) (y : K) :
    IsRootAt ϖ P y ↔ IsVFRoot P y := by
  have := valuedField_of_modelsTheory_HEN0 hK
  exact isRootAt_iff_isVFRoot ϖ P y

/-- In a model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`, the syntactic and semantic root conditions agree. -/
theorem isRootAt_iff_isVFRoot_of_ACVFpt {U : Type} [LRV.Structure U] {ϖ : U}
    (hU : ModelsTheory ϖ ACVFpt) (P : Polynomial ℤ) (y : U) :
    IsRootAt ϖ P y ↔ IsVFRoot P y := by
  have h00 := ((modelsTheory_ACVFpt_iff ϖ).mp hU).1
  have := model_acvf_of_model00 h00
  have := valuedField_of_acvf (M := U)
  exact isRootAt_iff_isVFRoot ϖ P y

/-- Every pointed model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` has canonical `L_RV`-structure. -/
theorem isCanonical_of_ACVFpt {U : Type} [LRV.Structure U] {ϖU : U}
    (hU : ModelsTheory ϖU ACVFpt) : CanonicalStructure.IsCanonical (M := U) :=
  canonical_of_native ((modelsTheory_ACVFpt_iff ϖU).mp hU).2.1

/-- The value in `T ∈ 𝔏_E` of a formula `φ(ϑ, x)` in two VF variables `(root, value)`:
the unique `x ∈ T` with `T ⊨ φ(ϑ_T, x)`, and `0` if there is none or more than one. -/
def localValueE {P : Polynomial ℤ} (φ : LRVpt.Formula (Params 2 0))
    (T : RootedLocalField P) : T.toPointedLocalField.carrier := by
  classical
  exact if h : ∃! x : T.toPointedLocalField.carrier,
      T.toPointedLocalField.HoldsAt φ ![T.theta, x] Fin.elim0
    then h.choose else 0

/-- When `φ(ϑ_T, ·)` has a unique solution in `T`, `localValueE φ T` satisfies `φ(ϑ_T, ·)`. -/
theorem localValueE_holds {P : Polynomial ℤ} {φ : LRVpt.Formula (Params 2 0)}
    {T : RootedLocalField P}
    (h : ∃! x : T.toPointedLocalField.carrier,
      T.toPointedLocalField.HoldsAt φ ![T.theta, x] Fin.elim0) :
    T.toPointedLocalField.HoldsAt φ ![T.theta, localValueE φ T] Fin.elim0 := by
  rw [localValueE, dite_eq_left h]
  exact h.choose_spec.1

/-- When `φ(ϑ_T, ·)` has a unique solution in `T`, any `x` satisfying `φ(ϑ_T, x)` equals
`localValueE φ T`. -/
theorem localValueE_eq {P : Polynomial ℤ} {φ : LRVpt.Formula (Params 2 0)}
    {T : RootedLocalField P}
    (h : ∃! x : T.toPointedLocalField.carrier,
      T.toPointedLocalField.HoldsAt φ ![T.theta, x] Fin.elim0)
    {x : T.toPointedLocalField.carrier}
    (hx : T.toPointedLocalField.HoldsAt φ ![T.theta, x] Fin.elim0) :
    localValueE φ T = x := by
  rw [localValueE, dite_eq_left h]
  exact (h.choose_spec.2 x hx).symm

private def splitTwoVF : Params 2 0 → Params 1 0 ⊕ Params 1 0
  | Sum.inl 0 => Sum.inl (Sum.inl 0)
  | Sum.inl 1 => Sum.inr (Sum.inl 0)
  | Sum.inr j => j.elim0

private theorem elim_comp_splitTwoVF {K : Type} (r x : K) :
    Sum.elim (Sum.elim ![r] Fin.elim0) (Sum.elim ![x] Fin.elim0) ∘ splitTwoVF =
      Sum.elim ![r, x] Fin.elim0 := by
  funext i
  rcases i with i | j
  · fin_cases i <;> rfl
  · exact j.elim0

private theorem holds_relabel_eq {K α β : Type} [LRV.Structure K] (ϖ : K)
    (φ : LRVpt.Formula α) (f : α → β) (s : β → K) :
    Holds ϖ (φ.relabel f) s ↔ Holds ϖ φ (s ∘ f) :=
  Formula.realize_relabel

private def oneVFEquiv {K : Type} [LRV.Structure K] :
    {x : K // iVF x} ≃ {s : Params 1 0 → K // IsSorted s} where
  toFun x := ⟨Sum.elim ![x.val] Fin.elim0,
    fun i => by rw [Fin.eq_zero i]; exact x.property, fun j => j.elim0⟩
  invFun s := ⟨s.val (Sum.inl 0), s.property.1 0⟩
  left_inv _ := rfl
  right_inv s := Subtype.ext (funext fun i => by
    rcases i with i | j
    · rw [Fin.eq_zero i]; rfl
    · exact j.elim0)

private def localOneEquiv (L : PointedLocalField) :
    L.carrier ≃ (Fin 1 → L.carrier) × (Fin 0 → L.RV) where
  toFun x := (![x], Fin.elim0)
  invFun xu := xu.1 0
  left_inv _ := rfl
  right_inv xu := Prod.ext
    (funext fun i => by rw [Fin.eq_zero i]; rfl)
    (funext fun j => j.elim0)

private theorem local_assign_two (L : PointedLocalField) (r x : L.carrier) :
    Sum.elim (L.assign ![r] Fin.elim0) (L.assign ![x] Fin.elim0) ∘ splitTwoVF =
      L.assign ![r, x] Fin.elim0 := by
  funext i
  rcases i with i | j
  · fin_cases i <;> rfl
  · exact j.elim0

private theorem holds_exUniqueT_splitTwoVF {K : Type} [LRV.Structure K] (ϖ r : K)
    (φ : LRVpt.Formula (Params 2 0)) :
    Holds ϖ (exUniqueT (φ.relabel splitTwoVF)) (Sum.elim ![r] Fin.elim0) ↔
      ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0) := by
  rw [holds_exUniqueT]
  refine (oneVFEquiv (K := K)).existsUnique_congr_right.symm.trans ?_
  refine existsUnique_congr fun x => (holds_relabel_eq ϖ φ splitTwoVF _).trans ?_
  change Holds ϖ φ (Sum.elim (Sum.elim ![r] Fin.elim0) (Sum.elim ![x.val] Fin.elim0) ∘ splitTwoVF) ↔ _
  rw [elim_comp_splitTwoVF r x.val]

private theorem holdsAt_exUniqueT_splitTwoVF (L : PointedLocalField) (r : L.carrier)
    (φ : LRVpt.Formula (Params 2 0)) :
    L.HoldsAt (exUniqueT (φ.relabel splitTwoVF)) ![r] Fin.elim0 ↔
      ∃! x : L.carrier, L.HoldsAt φ ![r, x] Fin.elim0 := by
  rw [PointedLocalField.HoldsAt, PointedLocalField.holds_exUniqueT]
  refine (localOneEquiv L).existsUnique_congr_right.symm.trans ?_
  refine existsUnique_congr fun x => (holds_relabel_eq L.pt φ splitTwoVF _).trans ?_
  change Holds L.pt φ (Sum.elim (L.assign ![r] Fin.elim0) (L.assign ![x] Fin.elim0) ∘ splitTwoVF) ↔ _
  rw [local_assign_two L r x]
  rfl

private theorem holds_rootFormula_params1 {K : Type} [LRV.Structure K] (ϖ : K)
    (P : Polynomial ℤ) (r : K) :
    Holds ϖ (rootFormula P (Sum.inl 0 : Params 1 0)) (Sum.elim ![r] Fin.elim0) ↔
      IsRootAt ϖ P r := by
  change (rootFormula P (Sum.inl 0 : Params 1 0)).Realize (M := Pointed K ϖ) _ ↔
    (rootFormula P (0 : Fin 1)).Realize (M := Pointed K ϖ) ![r]
  rw [rootFormula, rootFormula, Formula.realize_relabel, Formula.realize_relabel]
  rfl

private theorem holds_rootGuard_sentence {K : Type} [LRV.Structure K] (ϖ : K)
    (P : Polynomial ℤ) (ψ : LRVpt.Formula (Params 1 0)) :
    Models ϖ (allT (((rootFormula P (Sum.inl 0)).imp ψ).relabel
        (α := Params 1 0) (β := Empty ⊕ Params 1 0) Sum.inr)) ↔
      ∀ r : K, IsRootAt ϖ P r → Holds ϖ ψ (Sum.elim ![r] Fin.elim0) := by
  change Holds ϖ (allT _) default ↔ _
  rw [holds_allT]
  constructor
  · intro h r hr
    have hs : IsSorted (Sum.elim ![r] Fin.elim0 : Params 1 0 → K) :=
      (oneVFEquiv ⟨r, hr.iVF⟩).property
    have h1 := h _ hs
    rw [holds_relabel_eq, Sum.elim_comp_inr] at h1
    exact Formula.realize_imp.mp h1 ((holds_rootFormula_params1 ϖ P r).mpr hr)
  · intro h s hs
    rw [holds_relabel_eq, Sum.elim_comp_inr]
    apply Formula.realize_imp.mpr
    intro hr
    have he : s = Sum.elim ![s (Sum.inl 0)] Fin.elim0 :=
      (congrArg Subtype.val ((oneVFEquiv (K := K)).apply_symm_apply ⟨s, hs⟩)).symm
    rw [he] at hr ⊢
    exact h (s (Sum.inl 0)) ((holds_rootFormula_params1 ϖ P _).mp hr)

/-- **Root-guarded downward transfer to `HEN_{0,E}`.** If `ψ(y)` is a `Downward` formula in one VF
variable that holds at a root `θU` of `D.P` in a model `(U, ϖU)` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`, then
`ψ(r)` holds at every root `r` of `D.P` in every model `(K, ϖ)` of `HEN₀`. -/
theorem holds_HEN0_root_of_downward (D : PrimitivePolynomial)
    {U : Type} [LRV.Structure U] {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU)
    {ψ : LRVpt.Formula (Params 1 0)} (hψ : Downward ψ)
    (h : Holds ϖU ψ (Sum.elim ![θU] Fin.elim0)) :
    ∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
      Holds ϖ ψ (Sum.elim ![r] Fin.elim0) := by
  intro K _ ϖ r hK hr
  have hrVF : IsVFRoot D.P r := (isRootAt_iff_isVFRoot_of_HEN0 hK D.P r).mp hr
  have hθVF : IsVFRoot D.P θU := (isRootAt_iff_isVFRoot_of_ACVFpt hU D.P θU).mp hθU
  obtain ⟨R, e, heϖ, _, hrAmb⟩ := exists_henRealization_root ϖ r D.P hK hrVF
  have hRACVF : ModelsTheory R.ϖ ACVFpt :=
    (modelsTheory_ACVFpt_iff R.ϖ).mpr ⟨R.S.model00, native_of_canonical R.hc, R.point⟩
  let f : Params 1 0 → Fin 1 := Sum.elim id Fin.elim0
  have hf {M : Type} (y : M) : ![y] ∘ f = Sum.elim ![y] Fin.elim0 := by
    funext i
    rcases i with i | j
    · rw [Fin.eq_zero i]; rfl
    · exact j.elim0
  have hU1 : Holds ϖU (ψ.relabel f) ![θU] := by
    rw [holds_relabel_eq, hf]
    exact h
  have hR1 : Holds R.ϖ (ψ.relabel f) ![(e r).val] :=
    (holds_iff_of_root D.P D.irrQ hU hRACVF hθVF hrAmb (ψ.relabel f)).mp hU1
  have hR : Holds R.ϖ ψ (Subtype.val ∘ (Sum.elim ![e r] Fin.elim0 : Params 1 0 → R.base)) := by
    rw [holds_relabel_eq, hf] at hR1
    have hcomp : Subtype.val ∘ (Sum.elim ![e r] Fin.elim0 : Params 1 0 → R.base) =
        Sum.elim ![(e r).val] Fin.elim0 := by
      funext i
      rcases i with i | j
      · rw [Fin.eq_zero i]; rfl
      · exact j.elim0
    rwa [hcomp]
  have hBase : Holds R.basePt ψ (Sum.elim ![e r] Fin.elim0) :=
    R.holds_base_of_downward hψ (Sum.elim ![e r] Fin.elim0) hR
  have heComp : e ∘ (Sum.elim ![r] Fin.elim0 : Params 1 0 → K) = Sum.elim ![e r] Fin.elim0 := by
    funext i
    rcases i with i | j
    · rw [Fin.eq_zero i]; rfl
    · exact j.elim0
  rw [← heϖ, ← heComp] at hBase
  exact (holds_equiv e ψ (Sum.elim ![r] Fin.elim0)).mp hBase

/-- **Root-guarded downward transfer to `𝔏_E`.** A `Downward` formula in one VF variable that holds
at a root `θU` of `D.P` in `(U, ϖU) ⊨ ACVFpt` holds at `ϑ_T` in all `T ∈ 𝔏_E` with `p_T` large. -/
theorem eventually_root_of_downward (D : PrimitivePolynomial)
    {U : Type} [LRV.Structure U] {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU)
    {ψ : LRVpt.Formula (Params 1 0)} (hψ : Downward ψ)
    (h : Holds ϖU ψ (Sum.elim ![θU] Fin.elim0)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      T.toPointedLocalField.HoldsAt ψ ![T.theta] Fin.elim0 := by
  let σ : LRVpt.Sentence :=
    allT (((rootFormula D.P (Sum.inl 0)).imp ψ).relabel
      (α := Params 1 0) (β := Empty ⊕ Params 1 0) Sum.inr)
  obtain ⟨N, hN⟩ := eventually_models_of_HEN0 (σ := σ) fun K _ ϖ hK =>
    (holds_rootGuard_sentence ϖ D.P ψ).mpr (holds_HEN0_root_of_downward D hU hθU hψ h K ϖ · hK)
  refine ⟨N, fun T hT => ?_⟩
  let L := T.toPointedLocalField
  have hL : ∀ r : L.K, IsRootAt L.pt D.P r → Holds L.pt ψ (Sum.elim ![r] Fin.elim0) :=
    (holds_rootGuard_sentence L.pt D.P ψ).mp (hN L hT)
  have hassign : Sum.elim ![(Sum.inl T.theta : L.K)] Fin.elim0 = L.assign ![T.theta] Fin.elim0 := by
    funext i
    rcases i with i | j
    · rw [Fin.eq_zero i]; rfl
    · exact j.elim0
  have hroot : IsRootAt L.pt D.P (Sum.inl T.theta) := by
    rw [← holds_rootFormula_params1, hassign]
    exact (holdsAt_rootFormula_iff L D.P ![T.theta] Fin.elim0).mpr T.root_eq
  have hres := hL (Sum.inl T.theta) hroot
  rwa [hassign] at hres

/-! ## Lemma 6.2 (1) -/

private theorem point_subst_isQF {α β : Type} {n : ℕ} {ψ : LRV.BoundedFormula α n}
    (hψ : ψ.IsQF) (f : α ⊕ Fin n → LRVpt.Term β) :
    ((incl.onFormula ψ.toFormula).subst f).IsQF := by
  induction hψ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ h₁ h₂ => exact h₁.imp h₂

/-- **Lemma 6.2 (1).** Every `a ∈ VF(𝕊_{E,ϖ})` is defined at the root `θU` in `𝕌` by a
quantifier-free formula `φ_a(ϑ, x)` such that every model `(K, ϖ, r)` of `HEN_{0,E}` (i.e.
`(K, ϖ) ⊨ HEN₀` with a root `r` of `D.P`) has a unique `x ∈ VF(K)` with `φ_a(r, x)`. -/
theorem root_base_spec_1 (D : PrimitivePolynomial)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU)
    (a : U) (ha : a ∈ rootBase hc ϖU θU) (haVF : iVF a) :
    ∃ φ : LRVpt.Formula (Params 2 0), φ.IsQF ∧
      (∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a)) ∧
      ∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
        ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0) := by
  classical
  have hdef := (mem_definableClosure_iff_raw hc {ϖU, θU} a).mp ha
  obtain ⟨⟨p, θ, hθ, hsingle⟩, _⟩ :=
    (definableClosureAt_iff_raw hc {ϖU, θU} .vf a).mpr ⟨hdef, haVF⟩
  obtain ⟨ψ, hψ, _, hqe⟩ := SpecializingHK.PaperI.input_acvf_qe
    (Fin p.length) p.sorts 1 (fun _ => .vf) θ hθ
  let f : Fin p.length ⊕ Fin 1 → LRVpt.Term (Params 2 0) :=
    Sum.elim (fun i => if p.values i = ϖU then tPt else Term.var (Sum.inl 0))
      (fun _ => Term.var (Sum.inl 1))
  let φ : LRVpt.Formula (Params 2 0) := (incl.onFormula ψ.toFormula).subst f
  have hφ : φ.IsQF := point_subst_isQF hψ f
  have hs (x : U) (hx : iVF x) : Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a := by
    let s : Params 2 0 → Pointed U ϖU :=
      Sum.elim ![Section2.Pointed.mk ϖU θU, Section2.Pointed.mk ϖU x] Fin.elim0
    change ((incl.onBoundedFormula ψ.toFormula).subst f).Realize s default ↔ _
    rw [BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
    have he : (fun i => (f i).realize s) =
        Section2.Pointed.mk ϖU ∘ Sum.elim p.values ![x] := by
      funext i
      rcases i with i | i
      · simp only [f, Sum.elim_inl, Function.comp_apply]
        by_cases hi : p.values i = ϖU
        · simp only [ite_eq_left hi]
          exact hi.symm
        · simp only [ite_eq_right hi]
          have hmem := p.mem_base i
          rcases Set.mem_insert_iff.mp hmem with h1 | h2
          · exact absurd h1 hi
          · exact (Set.mem_singleton_iff.mp h2).symm
      · rw [Fin.eq_zero i]
        rfl
    rw [he]
    change ψ.toFormula.Realize (Sum.elim p.values ![x]) ↔ _
    rw [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hsort (i : Fin 1) : sortEval .vf (![x] i) := by
      rw [Fin.eq_zero i]
      exact hx
    rw [← hqe U inferInstance p.values ![x] p.sorted hsort]
    have h := Set.ext_iff.mp hsingle (![x] : Fin 1 → U)
    exact (and_iff_right hsort).symm.trans h.symm
  refine ⟨φ, hφ, hs, fun K _ ϖ r hK hr => ?_⟩
  apply (holds_exUniqueT_splitTwoVF ϖ r φ).mp
  refine holds_HEN0_root_of_downward D hU hθU
    (downward_exUniqueT (isQF_relabel hφ splitTwoVF)) ?_ K ϖ r hK hr
  apply (holds_exUniqueT_splitTwoVF ϖU θU φ).mpr
  exact ⟨⟨a, haVF⟩, (hs a haVF).mpr rfl, fun y hy => Subtype.ext ((hs y.val y.property).mp hy)⟩

/-- **Lemma 6.2 (1)**, deriving `CanonicalStructure.IsCanonical` from `hU : ModelsTheory ϖU ACVFpt`.
Every `a ∈ VF(𝕊_{E,ϖ})` is defined at the root `θU` in `𝕌` by a quantifier-free formula
`φ_a(ϑ, x)` with a unique VF solution in every model of `HEN_{0,E}`. -/
theorem root_base_spec_1' (D : PrimitivePolynomial)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU)
    (a : U) (ha : a ∈ rootBase (isCanonical_of_ACVFpt hU) ϖU θU) (haVF : iVF a) :
    ∃ φ : LRVpt.Formula (Params 2 0), φ.IsQF ∧
      (∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a)) ∧
      ∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
        ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0) :=
  root_base_spec_1 D (isCanonical_of_ACVFpt hU) hU hθU a ha haVF

/-- **Lemma 6.2 (1)**, in the rooted local fields: if every model `(K, ϖ, r)` of `HEN_{0,E}`
has a unique `x ∈ VF(K)` with `φ(r, x)`, then there is `N` such that every `T ∈ 𝔏_E` with
`p_T > N` has a unique `a_T ∈ T` with `T ⊨ φ(ϑ_T, a_T)`. -/
theorem root_base_spec_1_local (P : Polynomial ℤ) (φ : LRVpt.Formula (Params 2 0))
    (h : ∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ P r →
      ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0)) :
    ∃ N : ℕ, ∀ T : RootedLocalField P, N < T.toPointedLocalField.p →
      ∃! x : T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt φ ![T.theta, x] Fin.elim0 := by
  let ψ : LRVpt.Formula (Params 1 0) := exUniqueT (φ.relabel splitTwoVF)
  let σ : LRVpt.Sentence :=
    allT (((rootFormula P (Sum.inl 0)).imp ψ).relabel
      (α := Params 1 0) (β := Empty ⊕ Params 1 0) Sum.inr)
  obtain ⟨N, hN⟩ := eventually_models_of_HEN0 (σ := σ) fun K _ ϖ hK =>
    (holds_rootGuard_sentence ϖ P ψ).mpr fun r hr =>
      (holds_exUniqueT_splitTwoVF ϖ r φ).mpr (h K ϖ r hK hr)
  refine ⟨N, fun T hT => ?_⟩
  let L := T.toPointedLocalField
  have hL := (holds_rootGuard_sentence L.pt P ψ).mp (hN L hT)
  have hassign : Sum.elim ![(Sum.inl T.theta : L.K)] Fin.elim0 = L.assign ![T.theta] Fin.elim0 := by
    funext i
    rcases i with i | j
    · rw [Fin.eq_zero i]; rfl
    · exact j.elim0
  have hroot : IsRootAt L.pt P (Sum.inl T.theta) := by
    rw [← holds_rootFormula_params1, hassign]
    exact (holdsAt_rootFormula_iff L P ![T.theta] Fin.elim0).mpr T.root_eq
  have hψL : L.HoldsAt ψ ![T.theta] Fin.elim0 := by
    rw [PointedLocalField.HoldsAt, ← hassign]
    exact hL (Sum.inl T.theta) hroot
  exact (holdsAt_exUniqueT_splitTwoVF L T.theta φ).mp hψL

/-- **Lemma 6.2 (1)**, independence of the defining formula: two quantifier-free formulas `φ`,
`φ'` defining the same `a` at `θU` in `𝕌`, each with a unique solution in every model of
`HEN_{0,E}`, give the same class of local values in `LocalGermE D.P = (∏_{T ∈ 𝔏_E} T)/𝔉_E`. -/
theorem root_base_spec_1_indep (D : PrimitivePolynomial)
    {U : Type} [LRV.Structure U] {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU)
    (a : U) (φ φ' : LRVpt.Formula (Params 2 0)) (hφ : φ.IsQF) (hφ' : φ'.IsQF)
    (hφa : ∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a))
    (hφ'a : ∀ x : U, iVF x → (Holds ϖU φ' (Sum.elim ![θU, x] Fin.elim0) ↔ x = a))
    (hφu : ∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
      ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0))
    (hφ'u : ∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
      ∃! x : {x : K // iVF x}, Holds ϖ φ' (Sum.elim ![r, x.val] Fin.elim0)) :
    LocalGermE.mk (localValueE (P := D.P) φ) = LocalGermE.mk (localValueE (P := D.P) φ') := by
  let body : LRVpt.Formula (Params 1 0 ⊕ Params 1 0) :=
    ((φ.imp φ') ⊓ (φ'.imp φ)).relabel splitTwoVF
  have hbody : body.IsQF := isQF_relabel ((hφ.imp hφ').inf (hφ'.imp hφ)) splitTwoVF
  let ψ : LRVpt.Formula (Params 1 0) := allT body
  have hUψ : Holds ϖU ψ (Sum.elim ![θU] Fin.elim0) := by
    apply (holds_allT ϖU body _).mpr
    intro s hs
    have he : s = Sum.elim ![s (Sum.inl 0)] Fin.elim0 :=
      (congrArg Subtype.val ((oneVFEquiv (K := U)).apply_symm_apply ⟨s, hs⟩)).symm
    rw [he, holds_relabel_eq, elim_comp_splitTwoVF]
    have hiff := (hφa _ (hs.1 0)).trans (hφ'a _ (hs.1 0)).symm
    exact Formula.realize_inf.mpr
      ⟨Formula.realize_imp.mpr hiff.mp, Formula.realize_imp.mpr hiff.mpr⟩
  obtain ⟨N, hN⟩ := eventually_root_of_downward D hU hθU (downward_of_isQF hbody).allT hUψ
  obtain ⟨N₁, hN₁⟩ := root_base_spec_1_local D.P φ hφu
  obtain ⟨N₂, hN₂⟩ := root_base_spec_1_local D.P φ' hφ'u
  apply (LocalGermE.mk_eq_mk_iff _ _).mpr
  refine ⟨max N (max N₁ N₂), fun T hT => ?_⟩
  let L := T.toPointedLocalField
  have h₁ := hN₁ T ((le_max_left N₁ N₂).trans (le_max_right N _) |>.trans_lt hT)
  have h₂ := hN₂ T ((le_max_right N₁ N₂).trans (le_max_right N _) |>.trans_lt hT)
  have hall := (PointedLocalField.holds_allT L body _).mp
    (hN T ((le_max_left N _).trans_lt hT)) ![localValueE (P := D.P) φ T] Fin.elim0
  rw [holds_relabel_eq, local_assign_two] at hall
  have hholds' : L.HoldsAt φ' ![T.theta, localValueE (P := D.P) φ T] Fin.elim0 :=
    Formula.realize_imp.mp (Formula.realize_inf.mp hall).1 (localValueE_holds h₁)
  exact (localValueE_eq h₂ hholds').symm

/-! ## Transfer of quantifier-free formulas at `ϑ` and uniquely defined elements -/

private theorem iInf_isQF {α β : Type} [Finite β] (f : β → LRVpt.Formula α)
    (hf : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  have fold (l : List β) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons a l ih => exact (hf a).inf ih
  unfold Formula.iInf BoundedFormula.iInf
  exact fold _

private def relabelRootVal {n : ℕ} (i : Fin n) : Params 2 0 → Params 1 0 ⊕ Params n 0
  | Sum.inl 0 => Sum.inl (Sum.inl 0)
  | Sum.inl 1 => Sum.inr (Sum.inl i)
  | Sum.inr j => j.elim0

private def relabelRootTuple {n : ℕ} : Params (n + 1) 0 → Params 1 0 ⊕ Params n 0
  | Sum.inl j => Fin.cases (Sum.inl (Sum.inl 0)) (fun i => Sum.inr (Sum.inl i)) j
  | Sum.inr j => j.elim0

private theorem elim_comp_relabelRootVal {K : Type} {n : ℕ} (r : K) (s : Params n 0 → K)
    (i : Fin n) :
    Sum.elim (Sum.elim ![r] Fin.elim0) s ∘ relabelRootVal i =
      Sum.elim ![r, s (Sum.inl i)] Fin.elim0 := by
  funext z
  rcases z with z | z
  · fin_cases z <;> rfl
  · exact z.elim0

private theorem elim_comp_relabelRootTuple {K : Type} {n : ℕ} (r : K) (x : Fin n → K) :
    Sum.elim (Sum.elim ![r] Fin.elim0) (Sum.elim x Fin.elim0) ∘ relabelRootTuple =
      Sum.elim (Fin.cons r x) Fin.elim0 := by
  funext z
  rcases z with z | z
  · refine Fin.cases ?_ (fun i => ?_) z <;> rfl
  · exact z.elim0

private theorem local_assign_relabelRootVal (L : PointedLocalField) {n : ℕ} (r : L.carrier)
    (x : Fin n → L.carrier) (i : Fin n) :
    Sum.elim (L.assign ![r] Fin.elim0) (L.assign x Fin.elim0) ∘ relabelRootVal i =
      L.assign ![r, x i] Fin.elim0 := by
  funext z
  rcases z with z | z
  · fin_cases z <;> rfl
  · exact z.elim0

private theorem local_assign_relabelRootTuple (L : PointedLocalField) {n : ℕ} (r : L.carrier)
    (x : Fin n → L.carrier) :
    Sum.elim (L.assign ![r] Fin.elim0) (L.assign x Fin.elim0) ∘ relabelRootTuple =
      L.assign (Fin.cons r x) Fin.elim0 := by
  funext z
  rcases z with z | z
  · refine Fin.cases ?_ (fun i => ?_) z <;> rfl
  · exact z.elim0

/-- Transfer a quantifier-free formula evaluated at the root `ϑ` and finitely many uniquely
defined VF elements of `𝕊_{E,ϖ}` to all rooted local fields with large residue characteristic. -/
theorem specialize_formulaE (D : PrimitivePolynomial) {n : ℕ}
    {U : Type} [LRV.Structure U] {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU)
    (a : Fin n → {y : U // iVF y}) (φ : Fin n → LRVpt.Formula (Params 2 0))
    (hq : ∀ i, (φ i).IsQF)
    (ha : ∀ i (x : U), iVF x → (Holds ϖU (φ i) (Sum.elim ![θU, x] Fin.elim0) ↔ x = (a i).val))
    (hu : ∀ i (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
      ∃! x : {x : K // iVF x}, Holds ϖ (φ i) (Sum.elim ![r, x.val] Fin.elim0))
    (χ : LRVpt.Formula (Params (n + 1) 0)) (hχ : χ.IsQF)
    (h : Holds ϖU χ (Sum.elim (Fin.cons θU (Subtype.val ∘ a)) Fin.elim0)) :
    ∀ᶠ T in largePE D.P,
      T.toPointedLocalField.HoldsAt χ
        (Fin.cons T.theta (fun i => localValueE (P := D.P) (φ i) T)) Fin.elim0 := by
  let prem : LRVpt.Formula (Params 1 0 ⊕ Params n 0) :=
    Formula.iInf fun i => (φ i).relabel (relabelRootVal i)
  let body : LRVpt.Formula (Params 1 0 ⊕ Params n 0) :=
    prem.imp (χ.relabel relabelRootTuple)
  have hprem : prem.IsQF := iInf_isQF _ fun i => isQF_relabel (hq i) (relabelRootVal i)
  have hbody : body.IsQF := hprem.imp (isQF_relabel hχ relabelRootTuple)
  let ψ : LRVpt.Formula (Params 1 0) := allT body
  have hUψ : Holds ϖU ψ (Sum.elim ![θU] Fin.elim0) := by
    apply (holds_allT ϖU body _).mpr
    intro s hs
    apply Formula.realize_imp.mpr
    intro hp
    have hp' : ∀ i : Fin n, Holds ϖU (φ i) (Sum.elim ![θU, s (Sum.inl i)] Fin.elim0) := by
      intro i
      have hi := (Formula.realize_iInf.mp hp) i
      rwa [← Holds, holds_relabel_eq, elim_comp_relabelRootVal] at hi
    have hs_eq : s = Sum.elim (Subtype.val ∘ a) Fin.elim0 := by
      funext z
      rcases z with i | j
      · exact (ha i _ (hs.1 i)).mp (hp' i)
      · exact j.elim0
    rw [← Holds, hs_eq, holds_relabel_eq, elim_comp_relabelRootTuple]
    exact h
  have hlocal : ∀ᶠ T in largePE D.P, T.toPointedLocalField.HoldsAt ψ ![T.theta] Fin.elim0 :=
    (eventually_largePE_iff _).mpr
      (eventually_root_of_downward D hU hθU (downward_of_isQF hbody).allT hUψ)
  have hvals : ∀ᶠ T in largePE D.P,
      ∀ i : Fin n, T.toPointedLocalField.HoldsAt (φ i)
        ![T.theta, localValueE (P := D.P) (φ i) T] Fin.elim0 :=
    Filter.eventually_all.mpr fun i =>
      ((eventually_largePE_iff _).mpr (root_base_spec_1_local D.P (φ i) (hu i))).mono
        fun _ h => localValueE_holds h
  refine (hlocal.and hvals).mono fun T ⟨hT, hTi⟩ => ?_
  let L := T.toPointedLocalField
  let x : Fin n → L.carrier := fun i => localValueE (P := D.P) (φ i) T
  have hall := (PointedLocalField.holds_allT L body _).mp hT x Fin.elim0
  have hpremL : Holds L.pt prem (Sum.elim (L.assign ![T.theta] Fin.elim0) (L.assign x Fin.elim0)) := by
    apply Formula.realize_iInf.mpr
    intro i
    rw [← Holds, holds_relabel_eq, local_assign_relabelRootVal]
    exact hTi i
  have hres := Formula.realize_imp.mp hall hpremL
  rwa [← Holds, holds_relabel_eq, local_assign_relabelRootTuple] at hres

private theorem cons_vec_one {K : Type} (r x : K) : Fin.cons r (fun _ : Fin 1 => x) = ![r, x] := by
  funext i
  fin_cases i <;> rfl

/-- Single-element specialization of `specialize_formulaE`. -/
theorem specialize_oneE (D : PrimitivePolynomial)
    {U : Type} [LRV.Structure U] {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU)
    (a : {y : U // iVF y}) (φ : LRVpt.Formula (Params 2 0)) (hφ : φ.IsQF)
    (ha : ∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a.val))
    (hu : ∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
      ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0))
    {χ : LRVpt.Formula (Params 2 0)} (hχ : χ.IsQF)
    (h : Holds ϖU χ (Sum.elim ![θU, a.val] Fin.elim0)) :
    ∀ᶠ T in largePE D.P,
      T.toPointedLocalField.HoldsAt χ ![T.theta, localValueE (P := D.P) φ T] Fin.elim0 := by
  have h' : Holds ϖU χ (Sum.elim (Fin.cons θU (Subtype.val ∘ fun _ : Fin 1 => a)) Fin.elim0) := by
    change Holds ϖU χ (Sum.elim (Fin.cons θU (fun _ : Fin 1 => a.val)) Fin.elim0)
    rwa [cons_vec_one]
  simpa only [cons_vec_one] using specialize_formulaE D hU hθU (fun _ : Fin 1 => a) (fun _ => φ)
    (fun _ => hφ) (fun _ => ha) (fun _ => hu) χ hχ h'

/-! ## VF arithmetic and valuation terms in `LRVpt` -/

section PointedTermsE

variable {α : Type}

private def vfZeroT : LRVpt.Term α := Term.func (Sum.inl Fn.vfZero) Fin.elim0
private def vfOneT : LRVpt.Term α := Term.func (Sum.inl Fn.vfOne) Fin.elim0
private def vfAddT (a b : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfAdd) ![a, b]
private def vfMulT (a b : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfMul) ![a, b]
private def vfNegT (a : LRVpt.Term α) : LRVpt.Term α := Term.func (Sum.inl Fn.vfNeg) ![a]

private def vfPowT (a : LRVpt.Term α) : ℕ → LRVpt.Term α
  | 0 => vfOneT
  | n + 1 => vfMulT (vfPowT a n) a

private def vfNatT : ℕ → LRVpt.Term α
  | 0 => vfZeroT
  | n + 1 => vfAddT (vfNatT n) vfOneT

private def vfIntT : ℤ → LRVpt.Term α
  | .ofNat n => vfNatT n
  | .negSucc n => vfNegT (vfNatT (n + 1))

private def valueLeT (a b : LRVpt.Term α) : LRVpt.Formula α :=
  PtTerm.le (PtTerm.rv b) (PtTerm.rv a)

private def valueEqT (a b : LRVpt.Term α) : LRVpt.Formula α := valueLeT a b ⊓ valueLeT b a

private def vfCoord {n : ℕ} (i : Fin n) : LRVpt.Term (Params n 0) := Term.var (Sum.inl i)

variable {K Γ M : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure M]
  {v : Valuation K Γ} (F : FieldInterpretation (M := M) v) (ϖ : M) (s : α → M)

private theorem realize_zeroT : (vfZeroT : LRVpt.Term α).realize
    (M := Pointed M ϖ) s = F.pack 0 := by
  change Structure.funMap (L := LRV) (M := M) Fn.vfZero _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfZero)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))).trans F.zero.symm

private theorem realize_oneT : (vfOneT : LRVpt.Term α).realize
    (M := Pointed M ϖ) s = F.pack 1 := by
  change Structure.funMap (L := LRV) (M := M) Fn.vfOne _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfOne)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))).trans F.one.symm

private theorem realize_addT (a b : LRVpt.Term α) (x y : K)
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x)
    (hb : b.realize (M := Pointed M ϖ) s = F.pack y) :
    (vfAddT a b).realize (M := Pointed M ϖ) s = F.pack (x + y) := by
  refine (Term.realize_functions_apply₂ (M := Pointed M ϖ) (f := Sum.inl Fn.vfAdd)
    (t₁ := a) (t₂ := b) (v := s)).trans ?_
  change iVFAdd (a.realize (M := Pointed M ϖ) s) (b.realize (M := Pointed M ϖ) s) = _
  exact (congrArg₂ iVFAdd ha hb).trans (F.add x y).symm

private theorem realize_mulT (a b : LRVpt.Term α) (x y : K)
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x)
    (hb : b.realize (M := Pointed M ϖ) s = F.pack y) :
    (vfMulT a b).realize (M := Pointed M ϖ) s = F.pack (x * y) := by
  refine (Term.realize_functions_apply₂ (M := Pointed M ϖ) (f := Sum.inl Fn.vfMul)
    (t₁ := a) (t₂ := b) (v := s)).trans ?_
  change iVFMul (a.realize (M := Pointed M ϖ) s) (b.realize (M := Pointed M ϖ) s) = _
  exact (congrArg₂ iVFMul ha hb).trans (F.mul x y).symm

private theorem realize_negT (a : LRVpt.Term α) (x : K)
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x) :
    (vfNegT a).realize (M := Pointed M ϖ) s = F.pack (-x) := by
  refine (Term.realize_functions_apply₁ (M := Pointed M ϖ) (f := Sum.inl Fn.vfNeg)
    (t := a) (v := s)).trans ?_
  change iVFNeg (a.realize (M := Pointed M ϖ) s) = _
  exact (congrArg iVFNeg ha).trans (F.neg x).symm

private theorem realize_powT (a : LRVpt.Term α) (x : K)
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x) (n : ℕ) :
    (vfPowT a n).realize (M := Pointed M ϖ) s = F.pack (x ^ n) := by
  induction n with
  | zero => rw [vfPowT, pow_zero, realize_oneT F]
  | succ n ih => rw [vfPowT, pow_succ, realize_mulT F _ _ _ _ _ _ ih ha]

private theorem realize_natT (n : ℕ) :
    (vfNatT n : LRVpt.Term α).realize (M := Pointed M ϖ) s = F.pack (n : K) := by
  induction n with
  | zero => rw [vfNatT, Nat.cast_zero, realize_zeroT F]
  | succ n ih => rw [vfNatT, Nat.cast_succ, realize_addT F _ _ _ _ _ _ ih (realize_oneT F _ _)]

private theorem realize_intT (n : ℤ) :
    (vfIntT n : LRVpt.Term α).realize (M := Pointed M ϖ) s = F.pack (n : K) := by
  cases n with
  | ofNat n =>
    simpa only [vfIntT, Int.ofNat_eq_natCast, Int.cast_natCast] using realize_natT F ϖ s n
  | negSucc n =>
    rw [vfIntT, Int.cast_negSucc, realize_negT F _ _ _ _ (realize_natT F _ _ (n + 1))]

private theorem holds_valueLeT {a b : LRVpt.Term α} {x y : K}
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x)
    (hb : b.realize (M := Pointed M ϖ) s = F.pack y) : Holds ϖ (valueLeT a b) s ↔ v x ≤ v y := by
  change (valueLeT a b).Realize (M := Pointed M ϖ) s ↔ _
  refine (Formula.realize_rel₂ (M := Pointed M ϖ) (R := Sum.inl Rel.rvLe)
    (t₁ := PtTerm.rv b) (t₂ := PtTerm.rv a) (v := s)).trans ?_
  have ra := Term.realize_functions_apply₁ (M := Pointed M ϖ) (f := Sum.inl Fn.rvMap)
    (t := a) (v := s)
  have rb := Term.realize_functions_apply₁ (M := Pointed M ϖ) (f := Sum.inl Fn.rvMap)
    (t := b) (v := s)
  change iLe ((PtTerm.rv b).realize (M := Pointed M ϖ) s)
    ((PtTerm.rv a).realize (M := Pointed M ϖ) s) ↔ _
  exact (congrArg₂ iLe (rb.trans (congrArg iRv hb)) (ra.trans (congrArg iRv ha))).to_iff.trans
    (F.compare x y)

private theorem holds_valueEqT {a b : LRVpt.Term α} {x y : K}
    (ha : a.realize (M := Pointed M ϖ) s = F.pack x)
    (hb : b.realize (M := Pointed M ϖ) s = F.pack y) : Holds ϖ (valueEqT a b) s ↔ v x = v y := by
  change (valueEqT a b).Realize (M := Pointed M ϖ) s ↔ _
  rw [valueEqT, Formula.realize_inf, ← Holds, ← Holds,
    holds_valueLeT F ϖ s ha hb, holds_valueLeT F ϖ s hb ha, le_antisymm_iff]

end PointedTermsE

/-! ## Point properties and the canonical residue map `E →+* k(𝕊_{E,ϖ})` -/

/-- The distinguished point of a model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` is nonzero in `VF`. -/
theorem point_ne_zero_of_modelsTheory_ACVFpt {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    {ϖU : U} (hU : ModelsTheory ϖU ACVFpt) :
    (⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩ : VFType (M := U)) ≠ (0 : VFType (M := U)) := by
  have hp := ((modelsTheory_ACVFpt_iff ϖU).mp hU).2.2
  have he := Formula.realize_not.mp (Formula.realize_inf.mp (Formula.realize_inf.mp hp).1).2
  intro hz
  apply he
  apply Formula.realize_equal.mpr
  let s : Empty → Pointed U ϖU := default
  have hrv : (PtTerm.rv tPt : LRVpt.Term Empty).realize s = iRv ϖU :=
    Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvMap) (t := tPt) (v := s)
  have hzero : (PtTerm.rvZero : LRVpt.Term Empty).realize s = (iRVZero : U) := by
    change Structure.funMap (L := LRV) (M := U) Fn.rvZero _ = _
    exact congrArg (Structure.funMap (L := LRV) (M := U) Fn.rvZero)
      (Subsingleton.elim _ (Fin.elim0 : Fin 0 → U))
  change (PtTerm.rv tPt : LRVpt.Term Empty).realize s = PtTerm.rvZero.realize s
  rw [hrv, hzero]
  exact (congrArg (fun x : VFType (M := U) => iRv x.val) hz).trans
    (RVCalc.rv_zero_eq inferInstance)

/-- The distinguished point of a model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` lies in the maximal ideal. -/
theorem point_valuation_lt_one_of_modelsTheory_ACVFpt {U : Type} [LRV.Structure U]
    [U ⊨ Axioms.ACVF] {ϖU : U} (hU : ModelsTheory ϖU ACVFpt) :
    Section3.ambientValuation (⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩ : VFType (M := U)) < 1 := by
  have hp := ((modelsTheory_ACVFpt_iff ϖU).mp hU).2.2
  have hnot := Formula.realize_not.mp (Formula.realize_inf.mp (Formula.realize_inf.mp hp).2).2
  let s : Empty → Pointed U ϖU := default
  have hrv : (PtTerm.rv tPt : LRVpt.Term Empty).realize s = iRv ϖU :=
    Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvMap) (t := tPt) (v := s)
  have hone : (PtTerm.rvOne : LRVpt.Term Empty).realize s = (iRVOne : U) := by
    change Structure.funMap (L := LRV) (M := U) Fn.rvOne _ = _
    exact congrArg (Structure.funMap (L := LRV) (M := U) Fn.rvOne)
      (Subsingleton.elim _ (Fin.elim0 : Fin 0 → U))
  have hle : (PtTerm.le (PtTerm.rv tPt) PtTerm.rvOne).Realize (M := Pointed U ϖU) s ↔
      iLe (iRv ϖU) (iRVOne : U) := by
    refine (Formula.realize_rel₂ (M := Pointed U ϖU) (R := Sum.inl Rel.rvLe)
      (t₁ := PtTerm.rv tPt) (t₂ := PtTerm.rvOne) (v := s)).trans ?_
    exact (congrArg₂ iLe hrv hone).to_iff
  have hnotLe : ¬ iLe (iRv ϖU) (iRVOne : U) := fun h => hnot (hle.mpr h)
  rw [← (ambientField (K := U)).rvOne] at hnotLe
  have hcmp := (ambientField (K := U)).compare (1 : VFType (M := U))
    ⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩
  rw [map_one] at hcmp
  exact not_le.mp (fun hge => hnotLe (hcmp.mpr hge))

/-- The ambient embedding of `D.NumberField` sends `g(D.gen) / d` to `g(θ) / d`. -/
theorem rootFieldEmbed_intPoly_div (D : PrimitivePolynomial)
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (h00 : M ⊨ Axioms.ACVF00)
    {θ : VFType (M := M)} (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0)
    (g : Polynomial ℤ) (d : ℤ) :
    rootFieldEmbed D h00 hθ
        (g.eval₂ (Int.castRingHom D.NumberField) D.gen / (d : D.NumberField)) =
      g.eval₂ (Int.castRingHom (VFType (M := M))) θ / (d : VFType (M := M)) := by
  rw [map_div₀, map_intCast, Polynomial.hom_eval₂, rootFieldEmbed_apply_gen]
  have hcomp : (rootFieldEmbed D h00 hθ).comp (Int.castRingHom D.NumberField) =
      Int.castRingHom (VFType (M := M)) := RingHom.ext_int _ _
  rw [hcomp]

/-- The canonical ring homomorphism from `E = D.NumberField` into the residue field of `𝕊_{E,ϖ}`,
sending each `e ∈ E` to the residue of its embedded representative in `ℚ(θ) ⊆ 𝒪(𝕊_{E,ϖ})`. Under
`HenselizationInputFor (rootRatField ϖ θ)`, this is the underlying homomorphism of
`rootBase_residueEquiv`. -/
def rootBaseResidueMap (D : PrimitivePolynomial)
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
    (ϖ : VFType (M := M)) {θ : VFType (M := M)}
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0) :
    D.NumberField →+*
      IsLocalRing.ResidueField
        (Section3.valuationRing (rootBase hc ϖ.val θ.val) (rootBase_isVFField hc ϖ.val θ.val)) :=
  (IsLocalRing.residue _).comp
    ((rootFieldToBaseValuationRing hc ϖ θ h00 D hθ).comp (rootFieldEquiv D h00 hθ).toRingHom)

/-- Evaluation formula for `rootBaseResidueMap`. -/
@[simp] theorem rootBaseResidueMap_apply (D : PrimitivePolynomial)
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
    (ϖ : VFType (M := M)) {θ : VFType (M := M)}
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0) (e : D.NumberField) :
    rootBaseResidueMap D hc h00 ϖ hθ e =
      IsLocalRing.residue
        (Section3.valuationRing (rootBase hc ϖ.val θ.val) (rootBase_isVFField hc ϖ.val θ.val))
        ⟨⟨rootFieldEmbed D h00 hθ e,
            rootField_le_rootBaseVF hc ϖ θ (rootFieldEmbed_mem_rootField D h00 hθ e)⟩,
          rootField_valuation_le_one D h00 hθ (rootFieldEmbed_mem_rootField D h00 hθ e)⟩ :=
  rfl

/-- Under `HenselizationInputFor`, `rootBase_residueEquiv` agrees with `rootBaseResidueMap`. -/
theorem rootBase_residueEquiv_eq_residueMap (D : PrimitivePolynomial)
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (ϖ θ : VFType (M := M)) {κ : Cardinal} (h00 : M ⊨ Axioms.ACVF00)
    (hκ : Cardinal.aleph0 < κ) (hsat : Saturated M κ)
    (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0)
    (hin : HenselizationInputFor (rootRatField ϖ θ)) (e : D.NumberField) :
    rootBase_residueEquiv hc ϖ θ h00 hκ hsat hϖ hϖ1 D hθ hin e =
      rootBaseResidueMap D hc h00 ϖ hθ e :=
  rfl

/-- `rootBaseResidueMap` sends `g(D.gen) / d` to the residue of `g(θ) / d` in `𝒪(𝕊_{E,ϖ})`. -/
theorem rootBaseResidueMap_intPoly_div (D : PrimitivePolynomial)
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
    (ϖ : VFType (M := M)) {θ : VFType (M := M)}
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0)
    (g : Polynomial ℤ) (d : ℤ)
    (hmem : g.eval₂ (Int.castRingHom (VFType (M := M))) θ / (d : VFType (M := M)) ∈
      rootBaseVF hc ϖ.val θ.val)
    (hint : Section3.ambientValuation
      (g.eval₂ (Int.castRingHom (VFType (M := M))) θ / (d : VFType (M := M))) ≤ 1) :
    rootBaseResidueMap D hc h00 ϖ hθ
        (g.eval₂ (Int.castRingHom D.NumberField) D.gen / (d : D.NumberField)) =
      IsLocalRing.residue
        (Section3.valuationRing (rootBase hc ϖ.val θ.val) (rootBase_isVFField hc ϖ.val θ.val))
        ⟨⟨g.eval₂ (Int.castRingHom (VFType (M := M))) θ / (d : VFType (M := M)), hmem⟩, hint⟩ := by
  rw [rootBaseResidueMap_apply]
  congr 1
  exact Subtype.ext (Subtype.ext (rootFieldEmbed_intPoly_div D h00 hθ g d))

/-! ## Lemma 6.2 (2) -/

private theorem transfer_intPoly_residue (D : PrimitivePolynomial)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU)
    (a : rootBaseVF hc ϖU θU) (φ : LRVpt.Formula (Params 2 0)) (g : Polynomial ℤ) (d : ℤ)
    (hφ : φ.IsQF)
    (hφa : ∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a.val.val))
    (hφu : ∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
      ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0))
    (hres : Section3.ambientValuation
      ((d : VFType (M := U)) * a.val -
        g.eval₂ (Int.castRingHom (VFType (M := U))) ⟨θU, hθU.iVF⟩) < 1) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      vL T.toPointedLocalField.carrier
        ((d : T.toPointedLocalField.carrier) * localValueE (P := D.P) φ T -
          g.eval₂ (Int.castRingHom T.toPointedLocalField.carrier) T.theta) < 1 := by
  let F := ambientField (K := U)
  let tm : LRVpt.Term (Params 2 0) :=
    vfAddT (vfMulT (vfIntT d) (vfCoord 1)) (vfNegT (intPolyTerm g (vfCoord 0)))
  let χ : LRVpt.Formula (Params 2 0) := ∼(valueLeT vfOneT tm)
  have hT {K Γ W : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure W]
      {v : Valuation K Γ} (F : FieldInterpretation (M := W) v)
      (p : W) (s : Params 2 0 → W) (r x : K)
      (hr : s (Sum.inl 0) = F.pack r) (hx : s (Sum.inl 1) = F.pack x) :
      tm.realize (M := Pointed W p) s =
        F.pack ((d : K) * x - g.eval₂ (Int.castRingHom K) r) := by
    rw [sub_eq_add_neg]
    exact realize_addT F p s _ _ _ _
      (realize_mulT F p s _ _ _ _ (realize_intT F p s d) hx)
      (realize_negT F p s _ _ (realize_intPolyTerm F p s g hr))
  have ht : Holds ϖU χ (Sum.elim ![θU, a.val.val] Fin.elim0) := by
    apply Formula.realize_not.mpr
    rw [← Holds, holds_valueLeT F ϖU _ (realize_oneT F ϖU _)
      (hT F ϖU _ ⟨θU, hθU.iVF⟩ a.val rfl rfl), map_one, not_le]
    exact hres
  apply (eventually_largePE_iff _).mp
  refine (specialize_oneE D hU hθU a.val φ hφ hφa hφu
    ((BoundedFormula.IsAtomic.rel _ _).isQF.not) ht).mono ?_
  intro K hKL
  let L := K.toPointedLocalField
  let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
  let s := L.assign ![K.theta, localValueE (P := D.P) φ K] Fin.elim0
  have hn : ¬ Holds L.pt (valueLeT vfOneT tm) s := Formula.realize_not.mp hKL
  apply not_le.mp
  intro hge
  exact hn ((holds_valueLeT FL L.pt s (realize_oneT FL L.pt s)
    (hT FL L.pt s K.theta (localValueE (P := D.P) φ K) rfl rfl)).mpr
      (by simpa only [map_one] using hge))

/-- **Lemma 6.2 (2)**, residue-field form: if `a ∈ 𝒪(𝕊_{E,ϖ})` has residue equal to that of
`g(ϑ)/d` (`g ∈ ℤ[y]`, `0 ≠ d ∈ ℤ`), then for all `T ∈ 𝔏_E` with `p_T` large, both `a_T` and
`g(ϑ_T)/d` lie in `𝒪[T]`, `(d : 𝓀[T]) ≠ 0`, and their residues in `𝓀[T]` agree. -/
theorem root_base_spec_2_residue (D : PrimitivePolynomial)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU)
    (a : rootBaseVF hc ϖU θU) (φ : LRVpt.Formula (Params 2 0)) (g : Polynomial ℤ) (d : ℤ)
    (hd : d ≠ 0) (hφ : φ.IsQF)
    (hφa : ∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a.val.val))
    (hφu : ∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
      ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0))
    (ha : a ∈ Section3.valuationRing (rootBase hc ϖU θU) (rootBase_isVFField hc ϖU θU))
    (hres : IsLocalRing.residue _ ⟨a, ha⟩ =
      rootBaseResidueMap D hc ((modelsTheory_ACVFpt_iff ϖU).mp hU).1
        ⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩ ((isRootAt_vf_iff ϖU D.P ⟨θU, hθU.iVF⟩).mp hθU)
        (g.eval₂ (Int.castRingHom D.NumberField) D.gen / (d : D.NumberField))) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      let L := T.toPointedLocalField
      let aL := localValueE (P := D.P) φ T
      let uL := g.eval₂ (Int.castRingHom L.carrier) T.theta / (d : L.carrier)
      ∃ (haL : aL ∈ 𝒪[L.carrier]) (huL : uL ∈ 𝒪[L.carrier]),
        (d : 𝓀[L.carrier]) ≠ 0 ∧
        IsLocalRing.residue 𝒪[L.carrier] ⟨aL, haL⟩ = IsLocalRing.residue 𝒪[L.carrier] ⟨uL, huL⟩ := by
  let h00 : U ⊨ Axioms.ACVF00 := ((modelsTheory_ACVFpt_iff ϖU).mp hU).1
  let θVF : VFType (M := U) := ⟨θU, hθU.iVF⟩
  have hθVF : D.P.eval₂ (Int.castRingHom (VFType (M := U))) θVF = 0 :=
    (isRootAt_vf_iff ϖU D.P θVF).mp hθU
  let R := Section3.valuationRing (rootBase hc ϖU θU) (rootBase_isVFField hc ϖU θU)
  let e : D.NumberField := g.eval₂ (Int.castRingHom D.NumberField) D.gen / (d : D.NumberField)
  let uR : R := ⟨⟨rootFieldEmbed D h00 hθVF e,
      rootField_le_rootBaseVF hc ⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩ θVF
        (rootFieldEmbed_mem_rootField D h00 hθVF e)⟩,
    rootField_valuation_le_one D h00 hθVF (rootFieldEmbed_mem_rootField D h00 hθVF e)⟩
  have hsub0 : IsLocalRing.residue R (⟨a, ha⟩ - uR) = 0 := by
    rw [map_sub, hres, rootBaseResidueMap_apply, sub_self]
  have hmemR : ⟨a, ha⟩ - uR ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.residue_eq_zero_iff _).mp hsub0
  have hv_sub : Section3.ambientValuation
      (a.val - g.eval₂ (Int.castRingHom (VFType (M := U))) θVF / (d : VFType (M := U))) < 1 := by
    have hv := (Valuation.mem_maximalIdeal_iff (rootBaseVF hc ϖU θU)
      ((Section3.ambientValuation (M := U)).comap (rootBaseVF hc ϖU θU).subtype)).mp hmemR
    have hcoe : (rootBaseVF hc ϖU θU).subtype (R.subtype (⟨a, ha⟩ - uR)) =
        a.val - g.eval₂ (Int.castRingHom (VFType (M := U))) θVF / (d : VFType (M := U)) := by
      rw [map_sub, map_sub]
      exact congrArg (a.val - ·) (rootFieldEmbed_intPoly_div D h00 hθVF g d)
    exact hcoe ▸ hv
  have : CharZero (VFType (M := U)) := DiamondIntegral.Section6.vf_charZero_of_model00 h00
  have hdVF : (d : VFType (M := U)) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hd_val : Section3.ambientValuation (d : VFType (M := U)) = 1 :=
    rootField_valuation_eq_one D h00 hθVF ((rootField θVF).intCast_mem d) hdVF
  have hltU : Section3.ambientValuation
      ((d : VFType (M := U)) * a.val - g.eval₂ (Int.castRingHom (VFType (M := U))) θVF) < 1 := by
    have heq : (d : VFType (M := U)) * a.val - g.eval₂ (Int.castRingHom (VFType (M := U))) θVF =
        (d : VFType (M := U)) *
          (a.val - g.eval₂ (Int.castRingHom (VFType (M := U))) θVF / (d : VFType (M := U))) := by
      rw [mul_sub, mul_div_cancel₀ _ hdVF]
    rw [heq, map_mul, hd_val, one_mul]
    exact hv_sub
  obtain ⟨N₀, hN₀⟩ := transfer_intPoly_residue D hc hU hθU a φ g d hφ hφa hφu hltU
  refine ⟨max N₀ (max d.natAbs D.P.leadingCoeff.natAbs), fun T hT => ?_⟩
  let L := T.toPointedLocalField
  let aL := localValueE (P := D.P) φ T
  let gL := g.eval₂ (Int.castRingHom L.carrier) T.theta
  let uL := gL / (d : L.carrier)
  have hltL : vL L.carrier ((d : L.carrier) * aL - gL) < 1 :=
    hN₀ T ((le_max_left _ _).trans_lt hT)
  have hd_lt : d.natAbs < L.p :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hT
  have hlead_lt : D.P.leadingCoeff.natAbs < L.p :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hT
  have hd_res_ne : (d : 𝓀[L.carrier]) ≠ 0 :=
    int_cast_residue_ne_zero_of_natAbs_lt L hd hd_lt
  have hd_valL : vL L.carrier (d : L.carrier) = 1 :=
    vL_intCast_eq_one_of_residue_ne_zero L hd_res_ne
  have hd_neL : (d : L.carrier) ≠ 0 :=
    (vL L.carrier).ne_zero_iff.mp (hd_valL.trans_ne one_ne_zero)
  have hθ_int : T.theta ∈ 𝒪[L.carrier] :=
    theta_mem_integers_of_leadingCoeff_lt (ne_of_gt D.lead_pos) T hlead_lt
  have hg_int : gL ∈ 𝒪[L.carrier] := intPoly_eval_mem_integers_of_mem hθ_int g
  have huL : uL ∈ 𝒪[L.carrier] := by
    change vL L.carrier (gL / (d : L.carrier)) ≤ 1
    rw [map_div₀, hd_valL, div_one]
    exact hg_int
  have haL : aL ∈ 𝒪[L.carrier] := by
    change vL L.carrier aL ≤ 1
    calc
      vL L.carrier aL = vL L.carrier (d : L.carrier) * vL L.carrier aL := by
        rw [hd_valL, one_mul]
      _ = vL L.carrier ((d : L.carrier) * aL) := (map_mul _ _ _).symm
      _ = vL L.carrier (((d : L.carrier) * aL - gL) + gL) := by rw [sub_add_cancel]
      _ ≤ max (vL L.carrier ((d : L.carrier) * aL - gL)) (vL L.carrier gL) :=
        (vL L.carrier).map_add _ _
      _ ≤ 1 := max_le hltL.le hg_int
  refine ⟨haL, huL, hd_res_ne, ?_⟩
  have hdiff : (⟨aL, haL⟩ - ⟨uL, huL⟩ : 𝒪[L.carrier]) ∈ IsLocalRing.maximalIdeal 𝒪[L.carrier] := by
    apply Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr
    change vL L.carrier (aL - uL) < 1
    have heq : (d : L.carrier) * (aL - uL) = (d : L.carrier) * aL - gL := by
      rw [mul_sub, mul_div_cancel₀ _ hd_neL]
    calc
      vL L.carrier (aL - uL)
          = vL L.carrier (d : L.carrier) * vL L.carrier (aL - uL) := by rw [hd_valL, one_mul]
      _ = vL L.carrier ((d : L.carrier) * (aL - uL)) := (map_mul _ _ _).symm
      _ = vL L.carrier ((d : L.carrier) * aL - gL) := congrArg (vL L.carrier) heq
      _ < 1 := hltL
  have hres0 := (IsLocalRing.residue_eq_zero_iff _).mpr hdiff
  rw [map_sub, sub_eq_zero] at hres0
  exact hres0

/-- **Lemma 6.2 (2)**, residue-field form, deriving `CanonicalStructure.IsCanonical` from
`hU : ModelsTheory ϖU ACVFpt`. -/
theorem root_base_spec_2_residue' (D : PrimitivePolynomial)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU)
    (a : rootBaseVF (isCanonical_of_ACVFpt hU) ϖU θU)
    (φ : LRVpt.Formula (Params 2 0)) (g : Polynomial ℤ) (d : ℤ)
    (hd : d ≠ 0) (hφ : φ.IsQF)
    (hφa : ∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a.val.val))
    (hφu : ∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
      ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0))
    (ha : a ∈ Section3.valuationRing (rootBase (isCanonical_of_ACVFpt hU) ϖU θU)
      (rootBase_isVFField (isCanonical_of_ACVFpt hU) ϖU θU))
    (hres : IsLocalRing.residue _ ⟨a, ha⟩ =
      rootBaseResidueMap D (isCanonical_of_ACVFpt hU) ((modelsTheory_ACVFpt_iff ϖU).mp hU).1
        ⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩ ((isRootAt_vf_iff ϖU D.P ⟨θU, hθU.iVF⟩).mp hθU)
        (g.eval₂ (Int.castRingHom D.NumberField) D.gen / (d : D.NumberField))) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      let L := T.toPointedLocalField
      let aL := localValueE (P := D.P) φ T
      let uL := g.eval₂ (Int.castRingHom L.carrier) T.theta / (d : L.carrier)
      ∃ (haL : aL ∈ 𝒪[L.carrier]) (huL : uL ∈ 𝒪[L.carrier]),
        (d : 𝓀[L.carrier]) ≠ 0 ∧
        IsLocalRing.residue 𝒪[L.carrier] ⟨aL, haL⟩ = IsLocalRing.residue 𝒪[L.carrier] ⟨uL, huL⟩ :=
  root_base_spec_2_residue D (isCanonical_of_ACVFpt hU) hU hθU a φ g d hd hφ hφa hφu ha hres

/-- **Lemma 6.2 (2)**, residue-field form via `rootBase_residueEquiv`: under the henselization
input for `E(ϖ)`, for every `a ∈ 𝒪(𝕊_{E,ϖ})` (in particular whenever `vv(a) = 0`), the residue of
`a` lies in `E = D.NumberField` via `rootBase_residueEquiv`, admits a presentation `g(ϑ)/d` with
`g ∈ ℤ[y]` and `0 ≠ d ∈ ℤ`, and for every such presentation the residues of `a_T` and `g(ϑ_T)/d`
agree for `p_T` large. -/
theorem root_base_spec_2_residue_of_equiv (D : PrimitivePolynomial)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU)
    {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hsat : Saturated U κ)
    (hin : HenselizationInputFor
      (rootRatField ⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩ ⟨θU, hθU.iVF⟩))
    (a : rootBaseVF hc ϖU θU) (φ : LRVpt.Formula (Params 2 0)) (hφ : φ.IsQF)
    (hφa : ∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a.val.val))
    (hφu : ∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
      ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0))
    (ha : a ∈ Section3.valuationRing (rootBase hc ϖU θU) (rootBase_isVFField hc ϖU θU)) :
    let eRes := rootBase_residueEquiv hc ⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩ ⟨θU, hθU.iVF⟩
      ((modelsTheory_ACVFpt_iff ϖU).mp hU).1 hκ hsat
      (point_ne_zero_of_modelsTheory_ACVFpt hU)
      (point_valuation_lt_one_of_modelsTheory_ACVFpt hU)
      D ((isRootAt_vf_iff ϖU D.P ⟨θU, hθU.iVF⟩).mp hθU) hin
    ∃ e : D.NumberField, eRes e = IsLocalRing.residue _ ⟨a, ha⟩ ∧
      (∃ (g : Polynomial ℤ) (d : ℤ), d ≠ 0 ∧
        e = g.eval₂ (Int.castRingHom D.NumberField) D.gen / (d : D.NumberField)) ∧
      ∀ (g : Polynomial ℤ) (d : ℤ), d ≠ 0 →
        e = g.eval₂ (Int.castRingHom D.NumberField) D.gen / (d : D.NumberField) →
        ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
          let L := T.toPointedLocalField
          let aL := localValueE (P := D.P) φ T
          let uL := g.eval₂ (Int.castRingHom L.carrier) T.theta / (d : L.carrier)
          ∃ (haL : aL ∈ 𝒪[L.carrier]) (huL : uL ∈ 𝒪[L.carrier]),
            (d : 𝓀[L.carrier]) ≠ 0 ∧
            IsLocalRing.residue 𝒪[L.carrier] ⟨aL, haL⟩ =
              IsLocalRing.residue 𝒪[L.carrier] ⟨uL, huL⟩ := by
  let eRes := rootBase_residueEquiv hc ⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩ ⟨θU, hθU.iVF⟩
    ((modelsTheory_ACVFpt_iff ϖU).mp hU).1 hκ hsat
    (point_ne_zero_of_modelsTheory_ACVFpt hU)
    (point_valuation_lt_one_of_modelsTheory_ACVFpt hU)
    D ((isRootAt_vf_iff ϖU D.P ⟨θU, hθU.iVF⟩).mp hθU) hin
  obtain ⟨e, he⟩ := eRes.surjective (IsLocalRing.residue _ ⟨a, ha⟩)
  refine ⟨e, he, D.exists_intPoly_div e, fun g d hd hgd => ?_⟩
  exact root_base_spec_2_residue D hc hU hθU a φ g d hd hφ hφa hφu ha (hgd ▸ he.symm)

/-- **Lemma 6.2 (2)**, residue-field form via `rootBase_residueEquiv`, deriving
`CanonicalStructure.IsCanonical` from `hU : ModelsTheory ϖU ACVFpt`. -/
theorem root_base_spec_2_residue_of_equiv' (D : PrimitivePolynomial)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU)
    {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hsat : Saturated U κ)
    (hin : HenselizationInputFor
      (rootRatField ⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩ ⟨θU, hθU.iVF⟩))
    (a : rootBaseVF (isCanonical_of_ACVFpt hU) ϖU θU) (φ : LRVpt.Formula (Params 2 0)) (hφ : φ.IsQF)
    (hφa : ∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a.val.val))
    (hφu : ∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
      ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0))
    (ha : a ∈ Section3.valuationRing (rootBase (isCanonical_of_ACVFpt hU) ϖU θU)
      (rootBase_isVFField (isCanonical_of_ACVFpt hU) ϖU θU)) :
    let eRes := rootBase_residueEquiv (isCanonical_of_ACVFpt hU)
      ⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩ ⟨θU, hθU.iVF⟩
      ((modelsTheory_ACVFpt_iff ϖU).mp hU).1 hκ hsat
      (point_ne_zero_of_modelsTheory_ACVFpt hU)
      (point_valuation_lt_one_of_modelsTheory_ACVFpt hU)
      D ((isRootAt_vf_iff ϖU D.P ⟨θU, hθU.iVF⟩).mp hθU) hin
    ∃ e : D.NumberField, eRes e = IsLocalRing.residue _ ⟨a, ha⟩ ∧
      (∃ (g : Polynomial ℤ) (d : ℤ), d ≠ 0 ∧
        e = g.eval₂ (Int.castRingHom D.NumberField) D.gen / (d : D.NumberField)) ∧
      ∀ (g : Polynomial ℤ) (d : ℤ), d ≠ 0 →
        e = g.eval₂ (Int.castRingHom D.NumberField) D.gen / (d : D.NumberField) →
        ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
          let L := T.toPointedLocalField
          let aL := localValueE (P := D.P) φ T
          let uL := g.eval₂ (Int.castRingHom L.carrier) T.theta / (d : L.carrier)
          ∃ (haL : aL ∈ 𝒪[L.carrier]) (huL : uL ∈ 𝒪[L.carrier]),
            (d : 𝓀[L.carrier]) ≠ 0 ∧
            IsLocalRing.residue 𝒪[L.carrier] ⟨aL, haL⟩ =
              IsLocalRing.residue 𝒪[L.carrier] ⟨uL, huL⟩ :=
  root_base_spec_2_residue_of_equiv D (isCanonical_of_ACVFpt hU) hU hθU hκ hsat hin a φ hφ
    hφa hφu ha

/-- **Lemma 6.2 (2).** The map `a ↦ (a_T)_T` is an injective ring homomorphism
`VF(𝕊_{E,ϖ}) →+* LocalGermE D.P = (∏_{T ∈ 𝔏_E} T)/𝔉_E`. If `vv(a) = m vv(ϖ)` then eventually
`a_T ≠ 0` and `ordZ a_T = m · ordZ ϖ_T`. If `a ∈ 𝒪(𝕊_{E,ϖ})` has residue equal to that of
`g(ϑ)/d` (`g ∈ ℤ[y]`, `0 ≠ d ∈ ℤ`), then eventually `a_T` and `g(ϑ_T)/d` lie in `𝒪[T]`,
`(d : 𝓀[T]) ≠ 0`, and their residues agree. -/
theorem root_base_spec_2 (D : PrimitivePolynomial)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU) :
    ∃ ι : (rootBaseVF hc ϖU θU) →+* LocalGermE D.P, Function.Injective ι ∧
      (∀ (a : rootBaseVF hc ϖU θU) (φ : LRVpt.Formula (Params 2 0)),
        φ.IsQF → (∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a.val.val)) →
        (∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
          ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0)) →
        ι a = LocalGermE.mk (localValueE (P := D.P) φ)) ∧
      (∀ (a : rootBaseVF hc ϖU θU) (φ : LRVpt.Formula (Params 2 0)) (m : ℤ),
        φ.IsQF → (∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a.val.val)) →
        (∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
          ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0)) →
        Section3.ambientValuation a.val =
          Section3.ambientValuation (⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩ : VFType (M := U)) ^ m →
        ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
          localValueE (P := D.P) φ T ≠ 0 ∧
            ordZ T.toPointedLocalField.carrier (localValueE (P := D.P) φ T) =
              m * ordZ T.toPointedLocalField.carrier T.toPointedLocalField.point) ∧
      (∀ (a : rootBaseVF hc ϖU θU) (φ : LRVpt.Formula (Params 2 0)) (g : Polynomial ℤ) (d : ℤ),
        φ.IsQF → (∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a.val.val)) →
        (∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
          ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0)) →
        d ≠ 0 →
        Section3.ambientValuation
          ((d : VFType (M := U)) * a.val -
            g.eval₂ (Int.castRingHom (VFType (M := U))) ⟨θU, hθU.iVF⟩) < 1 →
        ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
          vL T.toPointedLocalField.carrier
            ((d : T.toPointedLocalField.carrier) * localValueE (P := D.P) φ T -
              g.eval₂ (Int.castRingHom T.toPointedLocalField.carrier) T.theta) < 1) ∧
      (∀ (a : rootBaseVF hc ϖU θU) (φ : LRVpt.Formula (Params 2 0)) (g : Polynomial ℤ) (d : ℤ),
        d ≠ 0 → φ.IsQF →
        (∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a.val.val)) →
        (∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
          ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0)) →
        ∀ ha : a ∈ Section3.valuationRing (rootBase hc ϖU θU) (rootBase_isVFField hc ϖU θU),
          IsLocalRing.residue _ ⟨a, ha⟩ =
            rootBaseResidueMap D hc ((modelsTheory_ACVFpt_iff ϖU).mp hU).1
              ⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩ ((isRootAt_vf_iff ϖU D.P ⟨θU, hθU.iVF⟩).mp hθU)
              (g.eval₂ (Int.castRingHom D.NumberField) D.gen / (d : D.NumberField)) →
          ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
            let L := T.toPointedLocalField
            let aL := localValueE (P := D.P) φ T
            let uL := g.eval₂ (Int.castRingHom L.carrier) T.theta / (d : L.carrier)
            ∃ (haL : aL ∈ 𝒪[L.carrier]) (huL : uL ∈ 𝒪[L.carrier]),
              (d : 𝓀[L.carrier]) ≠ 0 ∧
              IsLocalRing.residue 𝒪[L.carrier] ⟨aL, haL⟩ =
                IsLocalRing.residue 𝒪[L.carrier] ⟨uL, huL⟩) := by
  classical
  let B := rootBaseVF hc ϖU θU
  let u := Section3.ambientValuation (M := U)
  let F := ambientField (K := U)
  let hϖ : iVF ϖU := iVF_of_modelsTheory_ACVFpt hU
  let pt : VFType (M := U) := ⟨ϖU, hϖ⟩
  have hp0 : pt ≠ 0 := point_ne_zero_of_modelsTheory_ACVFpt hU
  have hchoice (a : B) := root_base_spec_1 D hc hU hθU a.val.val a.property a.val.property
  choose φ hφ hdef hu using hchoice
  let value (a : B) (T : RootedLocalField D.P) := localValueE (P := D.P) (φ a) T
  let transfer {n : ℕ} (a : Fin n → B) (χ : LRVpt.Formula (Params (n + 1) 0)) (hχ : χ.IsQF)
      (h : Holds ϖU χ (Sum.elim (Fin.cons θU (fun i => (a i).val.val)) Fin.elim0)) :=
    specialize_formulaE D hU hθU (fun i => (a i).val) (φ ∘ a)
      (fun i => hφ (a i)) (fun i => hdef (a i)) (fun i => hu (a i)) χ hχ h
  have hconst (a : B) (T : LRVpt.Term (Params 2 0))
      (z : ∀ K : RootedLocalField D.P, K.toPointedLocalField.carrier)
      (hT : T.realize (M := Pointed U ϖU) (Sum.elim ![θU, a.val.val] Fin.elim0) = a.val.val)
      (hL : ∀ K : RootedLocalField D.P,
        T.realize (M := Pointed K.toPointedLocalField.K K.toPointedLocalField.pt)
          (K.toPointedLocalField.assign ![K.theta, value a K] Fin.elim0) = Sum.inl (z K)) :
      LocalGermE.mk (value a) = LocalGermE.mk z := by
    let χ : LRVpt.Formula (Params 2 0) := (vfCoord 1).equal T
    have ht : Holds ϖU χ (Sum.elim ![θU, a.val.val] Fin.elim0) := Formula.realize_equal.mpr hT.symm
    apply (LocalGermE.mk_eq_mk_iff _ _).mpr
    apply (eventually_largePE_iff _).mp
    exact (specialize_oneE D hU hθU a.val (φ a) (hφ a) (hdef a) (hu a)
      (BoundedFormula.IsAtomic.equal _ _ |>.isQF) ht).mono fun K hK =>
      Sum.inl.inj ((Formula.realize_equal.mp hK).trans (hL K))
  have hadd (a b : B) : LocalGermE.mk (value (a + b)) =
      LocalGermE.mk (fun K => value a K + value b K) := by
    let χ : LRVpt.Formula (Params 4 0) :=
      (vfCoord (3 : Fin 4)).equal (vfAddT (vfCoord 1) (vfCoord 2))
    have hr : Holds ϖU χ
        (Sum.elim (Fin.cons θU (fun i => (![a, b, a + b] i).val.val)) Fin.elim0) := by
      apply Formula.realize_equal.mpr
      exact (realize_addT F ϖU _ _ _ a.val b.val rfl rfl).symm
    apply (LocalGermE.mk_eq_mk_iff _ _).mpr
    apply (eventually_largePE_iff _).mp
    refine (transfer ![a, b, a + b] χ (BoundedFormula.IsAtomic.equal _ _ |>.isQF) hr).mono ?_
    intro K hK
    let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL K.toPointedLocalField.carrier)
    exact Sum.inl.inj ((Formula.realize_equal.mp hK).trans
      (realize_addT FL K.toPointedLocalField.pt _ _ _ (value a K) (value b K) rfl rfl))
  have hmul (a b : B) : LocalGermE.mk (value (a * b)) =
      LocalGermE.mk (fun K => value a K * value b K) := by
    let χ : LRVpt.Formula (Params 4 0) :=
      (vfCoord (3 : Fin 4)).equal (vfMulT (vfCoord 1) (vfCoord 2))
    have hr : Holds ϖU χ
        (Sum.elim (Fin.cons θU (fun i => (![a, b, a * b] i).val.val)) Fin.elim0) := by
      apply Formula.realize_equal.mpr
      exact (realize_mulT F ϖU _ _ _ a.val b.val rfl rfl).symm
    apply (LocalGermE.mk_eq_mk_iff _ _).mpr
    apply (eventually_largePE_iff _).mp
    refine (transfer ![a, b, a * b] χ (BoundedFormula.IsAtomic.equal _ _ |>.isQF) hr).mono ?_
    intro K hK
    let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL K.toPointedLocalField.carrier)
    exact Sum.inl.inj ((Formula.realize_equal.mp hK).trans
      (realize_mulT FL K.toPointedLocalField.pt _ _ _ (value a K) (value b K) rfl rfl))
  let ι : B →+* LocalGermE D.P :=
    { toFun := fun a => LocalGermE.mk (value a)
      map_zero' := hconst 0 vfZeroT (fun _ => 0) (realize_zeroT F ϖU _)
        (fun K => realize_zeroT (ACVFQE.Models.ConcreteValued.fieldInterpretation _)
          K.toPointedLocalField.pt _)
      map_one' := hconst 1 vfOneT (fun _ => 1) (realize_oneT F ϖU _)
        (fun K => realize_oneT (ACVFQE.Models.ConcreteValued.fieldInterpretation _)
          K.toPointedLocalField.pt _)
      map_add' := hadd
      map_mul' := hmul }
  have hinj : Function.Injective ι := by
    intro a b hab
    by_contra hne
    let χ : LRVpt.Formula (Params 3 0) := ∼((vfCoord (1 : Fin 3)).equal (vfCoord 2))
    have ht : Holds ϖU χ
        (Sum.elim (Fin.cons θU (fun i => (![a, b] i).val.val)) Fin.elim0) :=
      Formula.realize_not.mpr fun e => hne (Subtype.ext (Subtype.ext e))
    have hneq : ∀ᶠ K in largePE D.P, value a K ≠ value b K :=
      (transfer ![a, b] χ (BoundedFormula.IsAtomic.equal _ _ |>.isQF.not) ht).mono fun K hK he =>
        (Formula.realize_not.mp hK) (Formula.realize_equal.mpr (congrArg Sum.inl he))
    have heq : ∀ᶠ K in largePE D.P, value a K = value b K :=
      (eventually_largePE_iff _).mpr ((LocalGermE.mk_eq_mk_iff _ _).mp hab)
    have : (largePE D.P).NeBot := largePE_neBot D
    exact ((hneq.and heq).mono fun _ ⟨h1, h2⟩ => h1 h2).exists.elim fun _ h => h
  refine ⟨ι, hinj, ?_, ?_, ?_, ?_⟩
  · intro a ψ hψ hψa hψu
    exact root_base_spec_1_indep D hU hθU _ _ ψ (hφ a) hψ (hdef a) hψa (hu a) hψu
  · intro a ψ m hψ hψa hψu hm
    have one {χ : LRVpt.Formula (Params 2 0)} (hq : χ.IsQF)
        (hs : Holds ϖU χ (Sum.elim ![θU, a.val.val] Fin.elim0)) :
        ∀ᶠ T in largePE D.P,
          T.toPointedLocalField.HoldsAt χ ![T.theta, localValueE (P := D.P) ψ T] Fin.elim0 :=
      specialize_oneE D hU hθU a.val ψ hψ hψa hψu hq hs
    apply (eventually_largePE_iff _).mp
    cases m with
    | ofNat n =>
      let T : LRVpt.Term (Params 2 0) := vfPowT tPt n
      let χ : LRVpt.Formula (Params 2 0) := valueEqT (vfCoord 1) T
      have hs : Holds ϖU χ (Sum.elim ![θU, a.val.val] Fin.elim0) := by
        apply (holds_valueEqT F ϖU _ (a := vfCoord 1) (b := T) (x := a.val) rfl
          (realize_powT F ϖU _ tPt pt rfl n)).mpr
        rw [map_pow]
        simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hm
      refine (one ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
        (BoundedFormula.IsAtomic.rel _ _).isQF) hs).mono ?_
      intro K hK
      let L := K.toPointedLocalField
      let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
      have he := (holds_valueEqT FL L.pt
        (L.assign ![K.theta, localValueE (P := D.P) ψ K] Fin.elim0)
        (a := vfCoord 1) (b := T) (x := localValueE (P := D.P) ψ K) rfl
        (realize_powT FL L.pt _ tPt L.point rfl n)).mp hK
      have hpow := pow_ne_zero n L.isPoint.1
      have hne := (vL L.carrier).ne_zero_iff.mp
        (he.trans_ne ((vL L.carrier).ne_zero_iff.mpr hpow))
      exact ⟨hne, by rw [(vL_eq_iff hne hpow).mp he, ordZ_pow, Int.ofNat_eq_natCast]⟩
    | negSucc n =>
      let T : LRVpt.Term (Params 2 0) := vfMulT (vfCoord 1) (vfPowT tPt (n + 1))
      let χ : LRVpt.Formula (Params 2 0) := valueEqT T vfOneT
      have hs : Holds ϖU χ (Sum.elim ![θU, a.val.val] Fin.elim0) := by
        apply (holds_valueEqT F ϖU _ (a := T) (b := vfOneT)
          (realize_mulT F ϖU _ _ _ a.val (pt ^ (n + 1)) rfl
            (realize_powT F ϖU _ tPt pt rfl (n + 1))) (realize_oneT F ϖU _)).mpr
        rw [map_mul, map_pow, map_one]
        change u a.val = u pt ^ (Int.negSucc n) at hm
        rw [hm, zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero _ (u.ne_zero_iff.mpr hp0))]
      refine (one ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
        (BoundedFormula.IsAtomic.rel _ _).isQF) hs).mono ?_
      intro K hK
      let L := K.toPointedLocalField
      let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
      let s := L.assign ![K.theta, localValueE (P := D.P) ψ K] Fin.elim0
      have he := (holds_valueEqT FL L.pt s (a := T) (b := vfOneT)
        (realize_mulT FL L.pt s _ _ (localValueE (P := D.P) ψ K) (L.point ^ (n + 1)) rfl
          (realize_powT FL L.pt s tPt L.point rfl (n + 1))) (realize_oneT FL L.pt s)).mp hK
      rw [map_one] at he
      have hn := (vL L.carrier).ne_zero_iff.mp (he.trans_ne one_ne_zero)
      have hne := left_ne_zero_of_mul hn
      have horder := (vL_eq_one_iff hn).mp he
      rw [ordZ_mul hne (pow_ne_zero _ L.isPoint.1), ordZ_pow] at horder
      refine ⟨hne, ?_⟩
      rw [Int.negSucc_eq, neg_mul]
      exact eq_neg_of_add_eq_zero_left horder
  · intro a ψ g d hψ hψa hψu _ hres
    exact transfer_intPoly_residue D hc hU hθU a ψ g d hψ hψa hψu hres
  · intro a ψ g d hd hψ hψa hψu ha hres
    exact root_base_spec_2_residue D hc hU hθU a ψ g d hd hψ hψa hψu ha hres

/-- **Lemma 6.2 (2)**, deriving `CanonicalStructure.IsCanonical` from
`hU : ModelsTheory ϖU ACVFpt`. -/
theorem root_base_spec_2' (D : PrimitivePolynomial)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU) :
    ∃ ι : (rootBaseVF (isCanonical_of_ACVFpt hU) ϖU θU) →+* LocalGermE D.P,
      Function.Injective ι ∧
      (∀ (a : rootBaseVF (isCanonical_of_ACVFpt hU) ϖU θU) (φ : LRVpt.Formula (Params 2 0)),
        φ.IsQF → (∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a.val.val)) →
        (∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
          ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0)) →
        ι a = LocalGermE.mk (localValueE (P := D.P) φ)) ∧
      (∀ (a : rootBaseVF (isCanonical_of_ACVFpt hU) ϖU θU) (φ : LRVpt.Formula (Params 2 0))
        (m : ℤ),
        φ.IsQF → (∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a.val.val)) →
        (∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
          ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0)) →
        Section3.ambientValuation a.val =
          Section3.ambientValuation (⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩ : VFType (M := U)) ^ m →
        ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
          localValueE (P := D.P) φ T ≠ 0 ∧
            ordZ T.toPointedLocalField.carrier (localValueE (P := D.P) φ T) =
              m * ordZ T.toPointedLocalField.carrier T.toPointedLocalField.point) ∧
      (∀ (a : rootBaseVF (isCanonical_of_ACVFpt hU) ϖU θU) (φ : LRVpt.Formula (Params 2 0))
        (g : Polynomial ℤ) (d : ℤ),
        φ.IsQF → (∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a.val.val)) →
        (∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
          ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0)) →
        d ≠ 0 →
        Section3.ambientValuation
          ((d : VFType (M := U)) * a.val -
            g.eval₂ (Int.castRingHom (VFType (M := U))) ⟨θU, hθU.iVF⟩) < 1 →
        ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
          vL T.toPointedLocalField.carrier
            ((d : T.toPointedLocalField.carrier) * localValueE (P := D.P) φ T -
              g.eval₂ (Int.castRingHom T.toPointedLocalField.carrier) T.theta) < 1) ∧
      (∀ (a : rootBaseVF (isCanonical_of_ACVFpt hU) ϖU θU) (φ : LRVpt.Formula (Params 2 0))
        (g : Polynomial ℤ) (d : ℤ),
        d ≠ 0 → φ.IsQF →
        (∀ x : U, iVF x → (Holds ϖU φ (Sum.elim ![θU, x] Fin.elim0) ↔ x = a.val.val)) →
        (∀ (K : Type) [LRV.Structure K] (ϖ r : K), ModelsTheory ϖ HEN0 → IsRootAt ϖ D.P r →
          ∃! x : {x : K // iVF x}, Holds ϖ φ (Sum.elim ![r, x.val] Fin.elim0)) →
        ∀ ha : a ∈ Section3.valuationRing (rootBase (isCanonical_of_ACVFpt hU) ϖU θU)
          (rootBase_isVFField (isCanonical_of_ACVFpt hU) ϖU θU),
          IsLocalRing.residue _ ⟨a, ha⟩ =
            rootBaseResidueMap D (isCanonical_of_ACVFpt hU) ((modelsTheory_ACVFpt_iff ϖU).mp hU).1
              ⟨ϖU, iVF_of_modelsTheory_ACVFpt hU⟩ ((isRootAt_vf_iff ϖU D.P ⟨θU, hθU.iVF⟩).mp hθU)
              (g.eval₂ (Int.castRingHom D.NumberField) D.gen / (d : D.NumberField)) →
          ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
            let L := T.toPointedLocalField
            let aL := localValueE (P := D.P) φ T
            let uL := g.eval₂ (Int.castRingHom L.carrier) T.theta / (d : L.carrier)
            ∃ (haL : aL ∈ 𝒪[L.carrier]) (huL : uL ∈ 𝒪[L.carrier]),
              (d : 𝓀[L.carrier]) ≠ 0 ∧
              IsLocalRing.residue 𝒪[L.carrier] ⟨aL, haL⟩ =
                IsLocalRing.residue 𝒪[L.carrier] ⟨uL, huL⟩) :=
  root_base_spec_2 D (isCanonical_of_ACVFpt hU) hU hθU

/-! ## Lemma 6.2 (3): families of functions and graphs over `𝕊_{E,ϖ}` -/

private def unpackRootParam {p q : ℕ} : Params (p + 1) q → Fin 1 ⊕ Params p q
  | Sum.inl j => Fin.cases (Sum.inl 0) (fun i => Sum.inr (Sum.inl i)) j
  | Sum.inr j => Sum.inr (Sum.inr j)

private theorem elim_comp_unpackRootParam {K : Type} {p q : ℕ} (r : K) (b : Params p q → K) :
    Sum.elim ![r] b ∘ unpackRootParam = pack r b := by
  funext z
  rcases z with j | j
  · refine Fin.cases ?_ (fun i => ?_) j <;> rfl
  · rfl

/-- **Lemma 6.2 (3), all-roots form.** If a quantifier-free family over `B` defines a function
`X_b → Y_b` at every root of `P` in `𝕌`, then there is `N` such that for all `T ∈ 𝔏_E` with
`p_T > N` and all `b ∈ B(T)`, the formula defines a function `X_b(T) → Y_b(T)`. -/
theorem root_base_spec_3_allRoots {p q n m n' m' : ℕ} (P : Polynomial ℤ)
    {U : Type} [LRV.Structure U] {ϖU : U} (hU : ModelsTheory ϖU ACVFpt)
    (B : LRVpt.Formula (Params (p + 1) q)) (hB : B.IsQF)
    (X : LRVpt.Formula (Params (p + 1) q ⊕ Params n m)) (hX : X.IsQF)
    (Y : LRVpt.Formula (Params (p + 1) q ⊕ Params n' m')) (hY : Y.IsQF)
    (G : LRVpt.Formula (Params (p + 1) q ⊕ (Params n m ⊕ Params n' m'))) (hG : G.IsQF)
    (hfun : ∀ r : U, IsRootAt ϖU P r →
      ∀ b : Params p q → U, IsSorted b → Holds ϖU B (pack r b) →
        ∀ x : Params n m → U, IsSorted x → Holds ϖU X (Sum.elim (pack r b) x) →
          (∃! y : {y : Params n' m' → U // IsSorted y},
            Holds ϖU G (Sum.elim (pack r b) (Sum.elim x y.val))) ∧
          ∀ y : Params n' m' → U, IsSorted y →
            Holds ϖU G (Sum.elim (pack r b) (Sum.elim x y)) →
              Holds ϖU Y (Sum.elim (pack r b) y)) :
    ∃ N : ℕ, ∀ T : RootedLocalField P, N < T.toPointedLocalField.p →
      let L := T.toPointedLocalField
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B (Fin.cons T.theta b) c →
        ∀ (x : Fin n → L.carrier) (t : Fin m → L.RV), L.HoldsAt₂ X (Fin.cons T.theta b) c x t →
          (∃! yu : (Fin n' → L.carrier) × (Fin m' → L.RV),
            Holds L.pt G (Sum.elim (L.assign (Fin.cons T.theta b) c)
              (Sum.elim (L.assign x t) (L.assign yu.1 yu.2)))) ∧
          ∀ yu : (Fin n' → L.carrier) × (Fin m' → L.RV),
            Holds L.pt G (Sum.elim (L.assign (Fin.cons T.theta b) c)
              (Sum.elim (L.assign x t) (L.assign yu.1 yu.2))) →
              L.HoldsAt₂ Y (Fin.cons T.theta b) c yu.1 yu.2 := by
  have hall : ∀ b : Params (p + 1) q → U, IsSorted b → Holds ϖU (familyBaseE P B) b →
      ∀ x : Params n m → U, IsSorted x → Holds ϖU X (Sum.elim b x) →
        (∃! y : {y : Params n' m' → U // IsSorted y},
          Holds ϖU G (Sum.elim b (Sum.elim x y.val))) ∧
        ∀ y : Params n' m' → U, IsSorted y → Holds ϖU G (Sum.elim b (Sum.elim x y)) →
          Holds ϖU Y (Sum.elim b y) :=
    onRootFibres_iff.mp hfun
  have := model_acvf_of_model00 ((modelsTheory_ACVFpt_iff ϖU).mp hU).1
  obtain ⟨N, hN⟩ := base_spec_3 hU (familyBaseE P B) (familyBaseE_isQF P hB) X hX Y hY G hG hall
  refine ⟨N, fun T hT b c hb => ?_⟩
  exact hN T.toPointedLocalField hT (Fin.cons T.theta b) c
    ((holdsAt_familyBaseE_iff T.toPointedLocalField P B T.theta b c).mpr ⟨T.root_eq, hb⟩)

/-- **Lemma 6.2 (3).** Let `B` and a family over `B` of functions `g_b : X_b → Y_b` between sets
in `VF^n × RV_∞^m` and `VF^{n'} × RV_∞^{m'}` be given by quantifier-free formulas over `𝕊_{E,ϖ}`
(with the root as VF coordinate `0`). If at the root `θU` in `𝕌` the formula `G` defines a
function `X_b → Y_b` for every `b ∈ B`, then there is `N` such that for all `T ∈ 𝔏_E` with
`p_T > N` and all `b ∈ B(T)`, `G` defines a function `X_b(T) → Y_b(T)`. -/
theorem root_base_spec_3 {p q n m n' m' : ℕ} (D : PrimitivePolynomial)
    {U : Type} [LRV.Structure U] {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU)
    (B : LRVpt.Formula (Params (p + 1) q)) (hB : B.IsQF)
    (X : LRVpt.Formula (Params (p + 1) q ⊕ Params n m)) (hX : X.IsQF)
    (Y : LRVpt.Formula (Params (p + 1) q ⊕ Params n' m')) (hY : Y.IsQF)
    (G : LRVpt.Formula (Params (p + 1) q ⊕ (Params n m ⊕ Params n' m'))) (hG : G.IsQF)
    (hfun : ∀ b : Params p q → U, IsSorted b → Holds ϖU B (pack θU b) →
      ∀ x : Params n m → U, IsSorted x → Holds ϖU X (Sum.elim (pack θU b) x) →
        (∃! y : {y : Params n' m' → U // IsSorted y},
          Holds ϖU G (Sum.elim (pack θU b) (Sum.elim x y.val))) ∧
        ∀ y : Params n' m' → U, IsSorted y →
          Holds ϖU G (Sum.elim (pack θU b) (Sum.elim x y)) →
            Holds ϖU Y (Sum.elim (pack θU b) y)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      let L := T.toPointedLocalField
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B (Fin.cons T.theta b) c →
        ∀ (x : Fin n → L.carrier) (t : Fin m → L.RV), L.HoldsAt₂ X (Fin.cons T.theta b) c x t →
          (∃! yu : (Fin n' → L.carrier) × (Fin m' → L.RV),
            Holds L.pt G (Sum.elim (L.assign (Fin.cons T.theta b) c)
              (Sum.elim (L.assign x t) (L.assign yu.1 yu.2)))) ∧
          ∀ yu : (Fin n' → L.carrier) × (Fin m' → L.RV),
            Holds L.pt G (Sum.elim (L.assign (Fin.cons T.theta b) c)
              (Sum.elim (L.assign x t) (L.assign yu.1 yu.2))) →
              L.HoldsAt₂ Y (Fin.cons T.theta b) c yu.1 yu.2 := by
  let α := Fin 1
  let β := Params p q
  let γ := Params n m
  let δ := Params n' m'
  let fB : Params (p + 1) q → α ⊕ β := unpackRootParam
  let fX : Params (p + 1) q ⊕ γ → (α ⊕ β) ⊕ γ := Sum.map fB id
  let fY : Params (p + 1) q ⊕ δ → ((α ⊕ β) ⊕ γ) ⊕ δ := Sum.map (Sum.inl ∘ fB) id
  let fG : Params (p + 1) q ⊕ (γ ⊕ δ) → ((α ⊕ β) ⊕ γ) ⊕ δ :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ fB) (Sum.map Sum.inr id)
  let B' := B.relabel fB
  let X' := X.relabel fX
  let Y' := Y.relabel fY
  let G' := G.relabel fG
  let Φ : LRVpt.Formula (Fin 1) :=
    allT (B'.imp (allT (X'.imp (exUniqueT G' ⊓ allT (G'.imp Y')))))
  have hΦ (r : U) : Holds ϖU Φ ![r] ↔
      ∀ b : β → U, IsSorted b → Holds ϖU B (pack r b) →
        ∀ x : γ → U, IsSorted x → Holds ϖU X (Sum.elim (pack r b) x) →
          (∃! y : {y : δ → U // IsSorted y},
            Holds ϖU G (Sum.elim (pack r b) (Sum.elim x y.val))) ∧
          ∀ y : δ → U, IsSorted y →
            Holds ϖU G (Sum.elim (pack r b) (Sum.elim x y)) →
              Holds ϖU Y (Sum.elim (pack r b) y) := by
    have relB (b : β → U) : Holds ϖU B' (Sum.elim ![r] b) ↔ Holds ϖU B (pack r b) := by
      rw [holds_relabel_eq, elim_comp_unpackRootParam]
    have relX (b : β → U) (x : γ → U) :
        Holds ϖU X' (Sum.elim (Sum.elim ![r] b) x) ↔ Holds ϖU X (Sum.elim (pack r b) x) := by
      rw [holds_relabel_eq, show Sum.elim (Sum.elim ![r] b) x ∘ fX = Sum.elim (pack r b) x by
        funext i
        rcases i with i | i
        · exact congrFun (elim_comp_unpackRootParam r b) i
        · rfl]
    have relY (b : β → U) (x : γ → U) (y : δ → U) :
        Holds ϖU Y' (Sum.elim (Sum.elim (Sum.elim ![r] b) x) y) ↔
          Holds ϖU Y (Sum.elim (pack r b) y) := by
      rw [holds_relabel_eq, show Sum.elim (Sum.elim (Sum.elim ![r] b) x) y ∘ fY =
          Sum.elim (pack r b) y by
        funext i
        rcases i with i | i
        · exact congrFun (elim_comp_unpackRootParam r b) i
        · rfl]
    have relG (b : β → U) (x : γ → U) (y : δ → U) :
        Holds ϖU G' (Sum.elim (Sum.elim (Sum.elim ![r] b) x) y) ↔
          Holds ϖU G (Sum.elim (pack r b) (Sum.elim x y)) := by
      rw [holds_relabel_eq, show Sum.elim (Sum.elim (Sum.elim ![r] b) x) y ∘ fG =
          Sum.elim (pack r b) (Sum.elim x y) by
        funext i
        rcases i with i | (i | i)
        · exact congrFun (elim_comp_unpackRootParam r b) i
        · rfl
        · rfl]
    change Holds ϖU (allT _) ![r] ↔ _
    rw [holds_allT]
    refine forall_congr' fun b => imp_congr_right fun _ => ?_
    refine Formula.realize_imp.trans (imp_congr (relB b) ?_)
    rw [← Holds, holds_allT]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    refine Formula.realize_imp.trans (imp_congr (relX b x) ?_)
    refine Formula.realize_inf.trans (and_congr ?_ ?_)
    · rw [← Holds, holds_exUniqueT]
      exact existsUnique_congr fun y => relG b x y.val
    · rw [← Holds, holds_allT]
      refine forall_congr' fun y => imp_congr_right fun _ => ?_
      exact Formula.realize_imp.trans (imp_congr (relG b x y) (relY b x y))
  have hθVF : IsVFRoot D.P θU := (isRootAt_iff_isVFRoot_of_ACVFpt hU D.P θU).mp hθU
  refine root_base_spec_3_allRoots D.P hU B hB X hX Y hY G hG fun r hr => ?_
  have hrVF : IsVFRoot D.P r := (isRootAt_iff_isVFRoot_of_ACVFpt hU D.P r).mp hr
  exact (hΦ r).mp ((holds_iff_of_root D.P D.irrQ hU hU hθVF hrVF Φ).mp ((hΦ θU).mpr hfun))

/-- **Lemma 6.2 (3), graph form (all-roots).** When `G` defines the graph of a function
`X_b → Y_b` at every root of `P` in `𝕌`, there is `N` such that for all `T ∈ 𝔏_E` with `p_T > N`
and all `b ∈ B(T)`, `G` defines the graph of a function `X_b(T) → Y_b(T)`. -/
theorem root_base_spec_3_graph_allRoots {p q n m n' m' : ℕ} (P : Polynomial ℤ)
    {U : Type} [LRV.Structure U] {ϖU : U} (hU : ModelsTheory ϖU ACVFpt)
    (B : LRVpt.Formula (Params (p + 1) q)) (hB : B.IsQF)
    (X : LRVpt.Formula (Params (p + 1) q ⊕ Params n m)) (hX : X.IsQF)
    (Y : LRVpt.Formula (Params (p + 1) q ⊕ Params n' m')) (hY : Y.IsQF)
    (G : LRVpt.Formula (Params (p + 1) q ⊕ (Params n m ⊕ Params n' m'))) (hG : G.IsQF)
    (hfun : ∀ r : U, IsRootAt ϖU P r →
      ∀ b : Params p q → U, IsSorted b → Holds ϖU B (pack r b) →
        (∀ x : Params n m → U, IsSorted x → Holds ϖU X (Sum.elim (pack r b) x) →
          ∃! y : {y : Params n' m' → U // IsSorted y},
            Holds ϖU G (Sum.elim (pack r b) (Sum.elim x y.val))) ∧
        ∀ (x : Params n m → U) (y : Params n' m' → U),
          IsSorted x → IsSorted y → Holds ϖU G (Sum.elim (pack r b) (Sum.elim x y)) →
            Holds ϖU X (Sum.elim (pack r b) x) ∧ Holds ϖU Y (Sum.elim (pack r b) y)) :
    ∃ N : ℕ, ∀ T : RootedLocalField P, N < T.toPointedLocalField.p →
      let L := T.toPointedLocalField
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B (Fin.cons T.theta b) c →
        (∀ (x : Fin n → L.carrier) (t : Fin m → L.RV), L.HoldsAt₂ X (Fin.cons T.theta b) c x t →
          ∃! yu : (Fin n' → L.carrier) × (Fin m' → L.RV),
            Holds L.pt G (Sum.elim (L.assign (Fin.cons T.theta b) c)
              (Sum.elim (L.assign x t) (L.assign yu.1 yu.2)))) ∧
        ∀ (x : Fin n → L.carrier) (t : Fin m → L.RV)
          (yu : (Fin n' → L.carrier) × (Fin m' → L.RV)),
          Holds L.pt G (Sum.elim (L.assign (Fin.cons T.theta b) c)
            (Sum.elim (L.assign x t) (L.assign yu.1 yu.2))) →
            L.HoldsAt₂ X (Fin.cons T.theta b) c x t ∧
              L.HoldsAt₂ Y (Fin.cons T.theta b) c yu.1 yu.2 := by
  have hall : ∀ b : Params (p + 1) q → U, IsSorted b → Holds ϖU (familyBaseE P B) b →
      (∀ x : Params n m → U, IsSorted x → Holds ϖU X (Sum.elim b x) →
        ∃! y : {y : Params n' m' → U // IsSorted y},
          Holds ϖU G (Sum.elim b (Sum.elim x y.val))) ∧
      ∀ (x : Params n m → U) (y : Params n' m' → U),
        IsSorted x → IsSorted y → Holds ϖU G (Sum.elim b (Sum.elim x y)) →
          Holds ϖU X (Sum.elim b x) ∧ Holds ϖU Y (Sum.elim b y) :=
    onRootFibres_iff.mp hfun
  have := model_acvf_of_model00 ((modelsTheory_ACVFpt_iff ϖU).mp hU).1
  obtain ⟨N, hN⟩ := base_spec_3_graph hU (familyBaseE P B) (familyBaseE_isQF P hB)
    X hX Y hY G hG hall
  refine ⟨N, fun T hT b c hb => ?_⟩
  exact hN T.toPointedLocalField hT (Fin.cons T.theta b) c
    ((holdsAt_familyBaseE_iff T.toPointedLocalField P B T.theta b c).mpr ⟨T.root_eq, hb⟩)

/-- **Lemma 6.2 (3), graph form.** When `G` defines the graph of a function `X_b → Y_b` at the
root `θU` in `𝕌` for every `b ∈ B` (each `x ∈ X_b` has a unique `y` with `G(θU, b, x, y)`, and
conversely `G(θU, b, x, y)` implies `x ∈ X_b` and `y ∈ Y_b`), there is `N` such that for all
`T ∈ 𝔏_E` with `p_T > N` and all `b ∈ B(T)`, `G` defines the graph of a function
`X_b(T) → Y_b(T)`. -/
theorem root_base_spec_3_graph {p q n m n' m' : ℕ} (D : PrimitivePolynomial)
    {U : Type} [LRV.Structure U] {ϖU θU : U}
    (hU : ModelsTheory ϖU ACVFpt) (hθU : IsRootAt ϖU D.P θU)
    (B : LRVpt.Formula (Params (p + 1) q)) (hB : B.IsQF)
    (X : LRVpt.Formula (Params (p + 1) q ⊕ Params n m)) (hX : X.IsQF)
    (Y : LRVpt.Formula (Params (p + 1) q ⊕ Params n' m')) (hY : Y.IsQF)
    (G : LRVpt.Formula (Params (p + 1) q ⊕ (Params n m ⊕ Params n' m'))) (hG : G.IsQF)
    (hfun : ∀ b : Params p q → U, IsSorted b → Holds ϖU B (pack θU b) →
      (∀ x : Params n m → U, IsSorted x → Holds ϖU X (Sum.elim (pack θU b) x) →
        ∃! y : {y : Params n' m' → U // IsSorted y},
          Holds ϖU G (Sum.elim (pack θU b) (Sum.elim x y.val))) ∧
      ∀ (x : Params n m → U) (y : Params n' m' → U),
        IsSorted x → IsSorted y → Holds ϖU G (Sum.elim (pack θU b) (Sum.elim x y)) →
          Holds ϖU X (Sum.elim (pack θU b) x) ∧ Holds ϖU Y (Sum.elim (pack θU b) y)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      let L := T.toPointedLocalField
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B (Fin.cons T.theta b) c →
        (∀ (x : Fin n → L.carrier) (t : Fin m → L.RV), L.HoldsAt₂ X (Fin.cons T.theta b) c x t →
          ∃! yu : (Fin n' → L.carrier) × (Fin m' → L.RV),
            Holds L.pt G (Sum.elim (L.assign (Fin.cons T.theta b) c)
              (Sum.elim (L.assign x t) (L.assign yu.1 yu.2)))) ∧
        ∀ (x : Fin n → L.carrier) (t : Fin m → L.RV)
          (yu : (Fin n' → L.carrier) × (Fin m' → L.RV)),
          Holds L.pt G (Sum.elim (L.assign (Fin.cons T.theta b) c)
            (Sum.elim (L.assign x t) (L.assign yu.1 yu.2))) →
            L.HoldsAt₂ X (Fin.cons T.theta b) c x t ∧
              L.HoldsAt₂ Y (Fin.cons T.theta b) c yu.1 yu.2 := by
  let α := Fin 1
  let β := Params p q
  let γ := Params n m
  let δ := Params n' m'
  let fB : Params (p + 1) q → α ⊕ β := unpackRootParam
  let fX₁ : Params (p + 1) q ⊕ γ → (α ⊕ β) ⊕ γ := Sum.map fB id
  let fX₂ : Params (p + 1) q ⊕ γ → ((α ⊕ β) ⊕ γ) ⊕ δ :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ fB) (Sum.inl ∘ Sum.inr)
  let fY : Params (p + 1) q ⊕ δ → ((α ⊕ β) ⊕ γ) ⊕ δ := Sum.map (Sum.inl ∘ fB) id
  let fG : Params (p + 1) q ⊕ (γ ⊕ δ) → ((α ⊕ β) ⊕ γ) ⊕ δ :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ fB) (Sum.map Sum.inr id)
  let B' := B.relabel fB
  let X₁ := X.relabel fX₁
  let X₂ := X.relabel fX₂
  let Y' := Y.relabel fY
  let G' := G.relabel fG
  let Φ : LRVpt.Formula (Fin 1) :=
    allT (B'.imp (allT (X₁.imp (exUniqueT G')) ⊓ allT (allT (G'.imp (X₂ ⊓ Y')))))
  have hΦ (r : U) : Holds ϖU Φ ![r] ↔
      ∀ b : β → U, IsSorted b → Holds ϖU B (pack r b) →
        (∀ x : γ → U, IsSorted x → Holds ϖU X (Sum.elim (pack r b) x) →
          ∃! y : {y : δ → U // IsSorted y},
            Holds ϖU G (Sum.elim (pack r b) (Sum.elim x y.val))) ∧
        ∀ (x : γ → U) (y : δ → U),
          IsSorted x → IsSorted y → Holds ϖU G (Sum.elim (pack r b) (Sum.elim x y)) →
            Holds ϖU X (Sum.elim (pack r b) x) ∧ Holds ϖU Y (Sum.elim (pack r b) y) := by
    have relB (b : β → U) : Holds ϖU B' (Sum.elim ![r] b) ↔ Holds ϖU B (pack r b) := by
      rw [holds_relabel_eq, elim_comp_unpackRootParam]
    have relX₁ (b : β → U) (x : γ → U) :
        Holds ϖU X₁ (Sum.elim (Sum.elim ![r] b) x) ↔ Holds ϖU X (Sum.elim (pack r b) x) := by
      rw [holds_relabel_eq, show Sum.elim (Sum.elim ![r] b) x ∘ fX₁ = Sum.elim (pack r b) x by
        funext i
        rcases i with i | i
        · exact congrFun (elim_comp_unpackRootParam r b) i
        · rfl]
    have relX₂ (b : β → U) (x : γ → U) (y : δ → U) :
        Holds ϖU X₂ (Sum.elim (Sum.elim (Sum.elim ![r] b) x) y) ↔
          Holds ϖU X (Sum.elim (pack r b) x) := by
      rw [holds_relabel_eq, show Sum.elim (Sum.elim (Sum.elim ![r] b) x) y ∘ fX₂ =
          Sum.elim (pack r b) x by
        funext i
        rcases i with i | i
        · exact congrFun (elim_comp_unpackRootParam r b) i
        · rfl]
    have relY (b : β → U) (x : γ → U) (y : δ → U) :
        Holds ϖU Y' (Sum.elim (Sum.elim (Sum.elim ![r] b) x) y) ↔
          Holds ϖU Y (Sum.elim (pack r b) y) := by
      rw [holds_relabel_eq, show Sum.elim (Sum.elim (Sum.elim ![r] b) x) y ∘ fY =
          Sum.elim (pack r b) y by
        funext i
        rcases i with i | i
        · exact congrFun (elim_comp_unpackRootParam r b) i
        · rfl]
    have relG (b : β → U) (x : γ → U) (y : δ → U) :
        Holds ϖU G' (Sum.elim (Sum.elim (Sum.elim ![r] b) x) y) ↔
          Holds ϖU G (Sum.elim (pack r b) (Sum.elim x y)) := by
      rw [holds_relabel_eq, show Sum.elim (Sum.elim (Sum.elim ![r] b) x) y ∘ fG =
          Sum.elim (pack r b) (Sum.elim x y) by
        funext i
        rcases i with i | (i | i)
        · exact congrFun (elim_comp_unpackRootParam r b) i
        · rfl
        · rfl]
    change Holds ϖU (allT _) ![r] ↔ _
    rw [holds_allT]
    refine forall_congr' fun b => imp_congr_right fun _ => ?_
    refine Formula.realize_imp.trans (imp_congr (relB b) ?_)
    refine Formula.realize_inf.trans (and_congr ?_ ?_)
    · rw [← Holds, holds_allT]
      refine forall_congr' fun x => imp_congr_right fun _ => ?_
      refine Formula.realize_imp.trans (imp_congr (relX₁ b x) ?_)
      rw [← Holds, holds_exUniqueT]
      exact existsUnique_congr fun y => relG b x y.val
    · rw [← Holds, holds_allT]
      refine ⟨fun h x y hx hy hg => ?_, fun h x hx => ?_⟩
      · have hxy := Formula.realize_imp.mp
          ((holds_allT ϖU _ _).mp (h x hx) y hy) ((relG b x y).mpr hg)
        obtain ⟨h1, h2⟩ := Formula.realize_inf.mp hxy
        exact ⟨(relX₂ b x y).mp h1, (relY b x y).mp h2⟩
      · apply (holds_allT ϖU _ _).mpr
        intro y hy
        apply Formula.realize_imp.mpr
        intro hg
        obtain ⟨h1, h2⟩ := h x y hx hy ((relG b x y).mp hg)
        exact Formula.realize_inf.mpr ⟨(relX₂ b x y).mpr h1, (relY b x y).mpr h2⟩
  have hθVF : IsVFRoot D.P θU := (isRootAt_iff_isVFRoot_of_ACVFpt hU D.P θU).mp hθU
  refine root_base_spec_3_graph_allRoots D.P hU B hB X hX Y hY G hG fun r hr => ?_
  have hrVF : IsVFRoot D.P r := (isRootAt_iff_isVFRoot_of_ACVFpt hU D.P r).mp hr
  exact (hΦ r).mp ((holds_iff_of_root D.P D.irrQ hU hU hθVF hrVF Φ).mp ((hΦ θU).mpr hfun))

/-! ## Bundled Lemma 6.2 -/

/-- **Lemma 6.2** (`\label{num:elements}`): Lemma 4.7 over `𝕊_{E,ϖ}`, with `L_RV(ϖ, ϑ)`,
`HEN_{0,E}`, `𝔏_E` and `𝔉_E` in place of `L_RV(ϖ)`, `HEN₀`, `𝔏` and `𝔉`, including the residue
identification in `E = D.NumberField` (`rootBase_residueEquiv`), presentations `g(ϑ)/d`, and the
family function and graph specialization statements. -/
theorem lemma_6_2 :
    (type_of% @root_base_spec_1) ∧ (type_of% @root_base_spec_1_local) ∧
      (type_of% @root_base_spec_1_indep) ∧ (type_of% @root_base_spec_2) ∧
      (type_of% @root_base_spec_2_residue) ∧ (type_of% @root_base_spec_2_residue_of_equiv) ∧
      (type_of% @PrimitivePolynomial.exists_intPoly_div) ∧
      (type_of% @root_base_spec_3) ∧ (type_of% @root_base_spec_3_graph) :=
  ⟨@root_base_spec_1, @root_base_spec_1_local, @root_base_spec_1_indep,
    @root_base_spec_2, @root_base_spec_2_residue, @root_base_spec_2_residue_of_equiv,
    @PrimitivePolynomial.exists_intPoly_div, @root_base_spec_3, @root_base_spec_3_graph⟩

/-- **Lemma 6.2** (`\label{num:elements}`), deriving `CanonicalStructure.IsCanonical` from
`ModelsTheory ϖU ACVFpt` in every part. -/
theorem lemma_6_2' :
    (type_of% @root_base_spec_1') ∧ (type_of% @root_base_spec_1_local) ∧
      (type_of% @root_base_spec_1_indep) ∧ (type_of% @root_base_spec_2') ∧
      (type_of% @root_base_spec_2_residue') ∧ (type_of% @root_base_spec_2_residue_of_equiv') ∧
      (type_of% @PrimitivePolynomial.exists_intPoly_div) ∧
      (type_of% @root_base_spec_3) ∧ (type_of% @root_base_spec_3_graph) :=
  ⟨@root_base_spec_1', @root_base_spec_1_local, @root_base_spec_1_indep,
    @root_base_spec_2', @root_base_spec_2_residue', @root_base_spec_2_residue_of_equiv',
    @PrimitivePolynomial.exists_intPoly_div, @root_base_spec_3, @root_base_spec_3_graph⟩

end SpecializingHK.PaperI.Section6
