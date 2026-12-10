import SpecializingHK.PaperII.Section4.Statements

/-!
# Paper II, Remark 4.4 and Remark 4.7 (2)

Proves `Rem44Embedding`, `Rem44Data`, `Rem44Example` and `Rem47Normalization`
from `SpecializingHK.PaperII.Section4.Statements`:

* `rem44Embedding`: a continuous field embedding `ι : F → L` of nonarchimedean local fields
  with `ι(ϖ_F) = ϖ_L` scales the normalized order by a ramification index `e ≥ 1` and induces
  an `L_RV(ϖ)`-embedding `F ↪ L`, hence preserves and reflects quantifier-free `L_RV(ϖ)`-formulas.
* `rem44Data`: consequences for the formulas `β_i` and the functions `c_i`, `expL`, `deltaL`
  in Theorem 4.2.
* `rem44Example`: `(1 + 𝔪, vv(ϖ)/2)` is a quantifier-free definable object of `μVF[1]` over a point
  in every model of `ACVFpt`, and its integral over any `L ∈ 𝔏` with uniformizer `ϖ_L` is
  `q_L^{-1/2}`.
* `rem47Normalization`: `μ_L(𝒪_L^k) = q_L^k` for the Haar measure normalized by `μ_L(𝔪_L) = 1`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory Filter TopologicalSpace ValuativeRel
open scoped ENNReal Topology ValuativeRel
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open ACVFQE.Models

namespace SpecializingHK.PaperII.Section4

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

/-! ## Remark 4.7 (2): normalization of Haar measure on `𝒪_L^k` -/

theorem rem47Normalization : Rem47Normalization := by
  intro L k
  have hint : intPoints L k = Set.univ.pi (fun _ : Fin k => integers L.carrier) := by
    ext x
    simp [intPoints, integers]
  rw [hint, haarPi_pi L.carrier, Finset.prod_congr rfl (fun _ _ => haar_integers L.carrier),
    Finset.prod_const, Finset.card_fin]
  rfl

/-! ## Remark 4.4 (1): valuation scaling and `L_RV(ϖ)`-embedding -/

section Embedding

private theorem ordZ_zpow {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (a : L) (n : ℤ) :
    ordZ L (a ^ n) = n * ordZ L a := by
  cases n with
  | ofNat n =>
    change ordZ L (a ^ (n : ℤ)) = (n : ℤ) * ordZ L a
    rw [zpow_natCast, ordZ_pow]
  | negSucc n =>
    rw [zpow_negSucc, ordZ_inv, ordZ_pow]
    simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one, neg_mul]

/-- In a nonarchimedean local field, powers of elements of the maximal ideal tend to `0`. -/
private theorem tendsto_pow_zero_of_vL_lt_one {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {x : F} (hx : vL F x < 1) :
    Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0) := by
  rw [(IsValuativeTopology.hasBasis_nhds_zero' F).tendsto_right_iff]
  intro γ hγ
  by_cases hx0 : x = 0
  · subst hx0
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    change vL F ((0 : F) ^ n) < γ
    rw [zero_pow (by omega), map_zero]
    exact zero_lt_iff.mpr hγ
  · obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective γ
    have ha0 : a ≠ 0 := (vL F).ne_zero_iff.mp (ha.trans_ne hγ)
    have hxpos : 0 < ordZ F x := (vL_lt_one_iff hx0).mp hx
    refine eventually_atTop.mpr ⟨(ordZ F a).toNat + 1, fun n hn => ?_⟩
    change vL F (x ^ n) < γ
    rw [← ha, vL_lt_iff (pow_ne_zero n hx0) ha0, ordZ_pow]
    have h1 : ordZ F a < (n : ℤ) := by omega
    have h2 : (n : ℤ) ≤ (n : ℤ) * ordZ F x := by nlinarith
    exact lt_of_lt_of_le h1 h2

/-- A continuous field embedding maps `𝔪_F` into `𝔪_L`. -/
private theorem vL_map_lt_one {F L : PointedLocalField} (E : PointedExtension F L)
    {x : F.carrier} (hx : vL F.carrier x < 1) :
    vL L.carrier (E.ι x) < 1 := by
  have htend : Tendsto (fun n : ℕ => (E.ι x) ^ n) atTop (𝓝 0) := by
    have h := (E.continuous.tendsto 0).comp (tendsto_pow_zero_of_vL_lt_one hx)
    simpa only [Function.comp_def, map_pow, map_zero] using h
  have hmem : ∀ᶠ n : ℕ in atTop, (E.ι x) ^ n ∈ maxIdeal L.carrier :=
    htend.eventually ((isOpen_maxIdeal L.carrier).mem_nhds (by simp [maxIdeal]))
  obtain ⟨n, hn⟩ := hmem.exists
  change vL L.carrier ((E.ι x) ^ n) < 1 at hn
  rw [map_pow] at hn
  by_contra hge
  push Not at hge
  have hpow : (1 : ValueGroupWithZero L.carrier) ≤ (vL L.carrier (E.ι x)) ^ n :=
    one_le_pow₀ hge
  exact not_lt_of_ge hpow hn

/-- A continuous field embedding maps `𝒪_F` into `𝒪_L`. -/
private theorem vL_map_le_one {F L : PointedLocalField} (E : PointedExtension F L)
    {x : F.carrier} (hx : vL F.carrier x ≤ 1) :
    vL L.carrier (E.ι x) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hιx0 : E.ι x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hgt
    exact not_lt_of_ge zero_le hgt
  have hx0 : x ≠ 0 := fun h0 => hιx0 (by rw [h0, map_zero])
  have hordx : ordZ L.carrier (E.ι x) < 0 := by
    have := (vL_lt_iff one_ne_zero hιx0).mp (by simpa using hgt)
    simpa using this
  obtain ⟨π, hπ0, hπord⟩ := exists_uniformizer (L := F.carrier)
  have hπlt : vL F.carrier π < 1 := (vL_lt_one_iff hπ0).mpr (by omega)
  have hιπ0 : E.ι π ≠ 0 := fun h0 => hπ0 (E.ι.injective (h0.trans (map_zero E.ι).symm))
  let n : ℕ := (ordZ L.carrier (E.ι π)).toNat + 1
  have hylt : vL F.carrier (π * x ^ n) < 1 := by
    rw [map_mul, map_pow]
    calc vL F.carrier π * (vL F.carrier x) ^ n
        ≤ vL F.carrier π * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le hx) zero_le
      _ = vL F.carrier π := mul_one _
      _ < 1 := hπlt
  have hιylt : vL L.carrier (E.ι (π * x ^ n)) < 1 := vL_map_lt_one E hylt
  have hιy0 : E.ι (π * x ^ n) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero hιπ0 (pow_ne_zero n hιx0)
  have hordpos : 0 < ordZ L.carrier (E.ι (π * x ^ n)) := (vL_lt_one_iff hιy0).mp hιylt
  rw [map_mul, map_pow, ordZ_mul hιπ0 (pow_ne_zero n hιx0), ordZ_pow] at hordpos
  have hn : ordZ L.carrier (E.ι π) < (n : ℤ) := by omega
  nlinarith

private theorem vL_map_le_one_iff {F L : PointedLocalField} (E : PointedExtension F L)
    (x : F.carrier) :
    vL L.carrier (E.ι x) ≤ 1 ↔ vL F.carrier x ≤ 1 := by
  refine ⟨fun h => ?_, vL_map_le_one E⟩
  by_contra hgt
  push Not at hgt
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hgt
    exact not_lt_of_ge zero_le hgt
  have hinv : vL F.carrier x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt
  have hιinv : vL L.carrier (E.ι x⁻¹) < 1 := vL_map_lt_one E hinv
  rw [map_inv₀, map_inv₀] at hιinv
  have hιx0 : E.ι x ≠ 0 := fun h0 => hx0 (E.ι.injective (h0.trans (map_zero E.ι).symm))
  have hpos : (0 : ValueGroupWithZero L.carrier) < vL L.carrier (E.ι x) :=
    (vL L.carrier).pos_iff.mpr hιx0
  have h1 : 1 < vL L.carrier (E.ι x) := by
    rwa [inv_lt_one₀ hpos] at hιinv
  exact not_lt_of_ge h h1

private theorem vL_map_lt_one_iff {F L : PointedLocalField} (E : PointedExtension F L)
    (x : F.carrier) :
    vL L.carrier (E.ι x) < 1 ↔ vL F.carrier x < 1 := by
  refine ⟨fun h => ?_, vL_map_lt_one E⟩
  by_contra hge
  push Not at hge
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hge
    exact not_lt_of_ge hge zero_lt_one
  have hinv : vL F.carrier x⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hge
  have hιinv : vL L.carrier (E.ι x⁻¹) ≤ 1 := vL_map_le_one E hinv
  rw [map_inv₀, map_inv₀] at hιinv
  have hιx0 : E.ι x ≠ 0 := fun h0 => hx0 (E.ι.injective (h0.trans (map_zero E.ι).symm))
  have hpos : (0 : ValueGroupWithZero L.carrier) < vL L.carrier (E.ι x) :=
    (vL L.carrier).pos_iff.mpr hιx0
  have h1 : 1 ≤ vL L.carrier (E.ι x) := by
    rwa [inv_le_one₀ hpos] at hιinv
  exact not_lt_of_ge h1 h

private theorem vL_map_eq_one_iff {F L : PointedLocalField} (E : PointedExtension F L)
    (x : F.carrier) :
    vL L.carrier (E.ι x) = 1 ↔ vL F.carrier x = 1 := by
  simp only [eq_iff_le_not_lt, vL_map_le_one_iff, vL_map_lt_one_iff]

private theorem vL_map_le_iff {F L : PointedLocalField} (E : PointedExtension F L)
    (x y : F.carrier) :
    vL L.carrier (E.ι x) ≤ vL L.carrier (E.ι y) ↔ vL F.carrier x ≤ vL F.carrier y := by
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, le_zero_iff, Valuation.zero_iff, map_eq_zero_iff E.ι E.ι.injective]
  · have hιy : E.ι y ≠ 0 := fun h0 => hy (E.ι.injective (h0.trans (map_zero E.ι).symm))
    have hposF : (0 : ValueGroupWithZero F.carrier) < vL F.carrier y :=
      (vL F.carrier).pos_iff.mpr hy
    have hposL : (0 : ValueGroupWithZero L.carrier) < vL L.carrier (E.ι y) :=
      (vL L.carrier).pos_iff.mpr hιy
    rw [← div_le_one₀ hposL, ← div_le_one₀ hposF, ← Valuation.map_div, ← Valuation.map_div,
      ← map_div₀ E.ι, vL_map_le_one_iff]

/-- Existence of the ramification index `e ≥ 1` with `ordZ_L(ι x) = e * ordZ_F(x)`. -/
private theorem exists_ramificationIndex {F L : PointedLocalField} (E : PointedExtension F L) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ x : F.carrier, x ≠ 0 → ordZ L.carrier (E.ι x) = e * ordZ F.carrier x := by
  obtain ⟨π, hπ0, hπord⟩ := exists_uniformizer (L := F.carrier)
  have hπlt : vL F.carrier π < 1 := (vL_lt_one_iff hπ0).mpr (by omega)
  have hιπ0 : E.ι π ≠ 0 := fun h0 => hπ0 (E.ι.injective (h0.trans (map_zero E.ι).symm))
  have hordπpos : 0 < ordZ L.carrier (E.ι π) := (vL_lt_one_iff hιπ0).mp (vL_map_lt_one E hπlt)
  let e : ℕ := (ordZ L.carrier (E.ι π)).toNat
  have he_cast : (e : ℤ) = ordZ L.carrier (E.ι π) := Int.toNat_of_nonneg (by omega)
  refine ⟨e, by omega, fun x hx => ?_⟩
  let k : ℤ := ordZ F.carrier x
  let u : F.carrier := x * (π ^ k)⁻¹
  have hu0 : u ≠ 0 := mul_ne_zero hx (inv_ne_zero (zpow_ne_zero k hπ0))
  have hordu : ordZ F.carrier u = 0 := by
    dsimp [u]
    rw [ordZ_mul hx (inv_ne_zero (zpow_ne_zero k hπ0)), ordZ_inv, ordZ_zpow, hπord, mul_one,
      add_neg_cancel]
  have hvu : vL F.carrier u = 1 := (vL_eq_one_iff hu0).mpr hordu
  have hιu0 : E.ι u ≠ 0 := fun h0 => hu0 (E.ι.injective (h0.trans (map_zero E.ι).symm))
  have hordιu : ordZ L.carrier (E.ι u) = 0 :=
    (vL_eq_one_iff hιu0).mp ((vL_map_eq_one_iff E u).mpr hvu)
  have hxeq : x = u * π ^ k := by
    dsimp [u]
    rw [mul_assoc, inv_mul_cancel₀ (zpow_ne_zero k hπ0), mul_one]
  conv_lhs => rw [hxeq]
  rw [map_mul, map_zpow₀, ordZ_mul hιu0 (zpow_ne_zero k hιπ0), hordιu, zero_add, ordZ_zpow,
    ← he_cast, mul_comm]

/-! ### Induced map on `RV`, residue fields, and `L_RV(ϖ)`-embedding -/

/-- The induced homomorphism on `RV(F) →* RV(L)`. -/
private def rvUnitHom {F L : PointedLocalField} (E : PointedExtension F L) :
    RVCalc.RVUnit (vL F.carrier) →* RVCalc.RVUnit (vL L.carrier) :=
  QuotientGroup.map (RVCalc.principalUnits (vL F.carrier)) (RVCalc.principalUnits (vL L.carrier))
    (Units.map E.ι.toMonoidHom) (by
      intro u hu
      change vL L.carrier (E.ι (u : F.carrier) - 1) < 1
      change vL F.carrier ((u : F.carrier) - 1) < 1 at hu
      rw [← map_one E.ι, ← map_sub E.ι]
      exact vL_map_lt_one E hu)

private theorem rvUnitHom_injective {F L : PointedLocalField} (E : PointedExtension F L) :
    Function.Injective (rvUnitHom E) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro t ht
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (RVCalc.principalUnits (vL F.carrier)) t
  rw [MonoidHom.mem_ker] at ht
  change QuotientGroup.mk' (RVCalc.principalUnits (vL L.carrier))
      (Units.map E.ι.toMonoidHom u) = 1 at ht
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at ht
  change vL L.carrier (E.ι (u : F.carrier) - 1) < 1 at ht
  rw [← map_one E.ι, ← map_sub E.ι, vL_map_lt_one_iff] at ht
  rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact ht

/-- The induced map `RV_∞(F) → RV_∞(L)`. -/
private def rvMap {F L : PointedLocalField} (E : PointedExtension F L) :
    RVCalc.RV (vL F.carrier) → RVCalc.RV (vL L.carrier) :=
  Option.map (rvUnitHom E)

private theorem rvMap_injective {F L : PointedLocalField} (E : PointedExtension F L) :
    Function.Injective (rvMap E) :=
  Option.map_injective (rvUnitHom_injective E)

private theorem rvMap_rv {F L : PointedLocalField} (E : PointedExtension F L) (x : F.carrier) :
    rvMap E (RVCalc.rv (vL F.carrier) x) = RVCalc.rv (vL L.carrier) (E.ι x) := by
  by_cases hx : x = 0
  · subst hx
    simp [rvMap]
  · have hιx : E.ι x ≠ 0 := fun h0 => hx (E.ι.injective (h0.trans (map_zero E.ι).symm))
    rw [RVCalc.rv_of_ne hx, RVCalc.rv_of_ne hιx]
    change some (QuotientGroup.mk' (RVCalc.principalUnits (vL L.carrier))
      (Units.map E.ι.toMonoidHom (Units.mk0 x hx))) = _
    congr 2
    ext
    rfl

private theorem rvMap_mul {F L : PointedLocalField} (E : PointedExtension F L)
    (q r : RVCalc.RV (vL F.carrier)) :
    rvMap E (RVCalc.rvMul (vL F.carrier) q r) =
      RVCalc.rvMul (vL L.carrier) (rvMap E q) (rvMap E r) := by
  cases q <;> cases r <;> simp [rvMap, RVCalc.rvMul]

private theorem rvMap_inv {F L : PointedLocalField} (E : PointedExtension F L)
    (q : RVCalc.RV (vL F.carrier)) :
    rvMap E (q.map Inv.inv) = (rvMap E q).map Inv.inv := by
  cases q <;> simp [rvMap]

private theorem rv_surjective_all {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (q : RVCalc.RV v) : ∃ x : K, RVCalc.rv v x = q := by
  cases q with
  | none => exact ⟨0, RVCalc.rv_zero⟩
  | some a =>
    obtain ⟨x, -, hx⟩ := RVCalc.rv_surjective v a
    exact ⟨x, hx⟩

private theorem rvMap_vrv_eq_one_iff {F L : PointedLocalField} (E : PointedExtension F L)
    (q : RVCalc.RV (vL F.carrier)) :
    RVCalc.vrv (vL L.carrier) (rvMap E q) = 1 ↔ RVCalc.vrv (vL F.carrier) q = 1 := by
  obtain ⟨x, rfl⟩ := rv_surjective_all (vL F.carrier) q
  rw [rvMap_rv, RVCalc.vrv_rv, RVCalc.vrv_rv, vL_map_eq_one_iff]

private theorem rvMap_vrv_le_iff {F L : PointedLocalField} (E : PointedExtension F L)
    (q r : RVCalc.RV (vL F.carrier)) :
    RVCalc.vrv (vL L.carrier) (rvMap E q) ≤ RVCalc.vrv (vL L.carrier) (rvMap E r) ↔
      RVCalc.vrv (vL F.carrier) q ≤ RVCalc.vrv (vL F.carrier) r := by
  obtain ⟨x, rfl⟩ := rv_surjective_all (vL F.carrier) q
  obtain ⟨y, rfl⟩ := rv_surjective_all (vL F.carrier) r
  rw [rvMap_rv, rvMap_rv, RVCalc.vrv_rv, RVCalc.vrv_rv, RVCalc.vrv_rv, RVCalc.vrv_rv,
    vL_map_le_iff]

/-- The induced local ring homomorphism `𝒪_F →+* 𝒪_L`. -/
private def valSubringHom {F L : PointedLocalField} (E : PointedExtension F L) :
    (vL F.carrier).valuationSubring →+* (vL L.carrier).valuationSubring where
  toFun x := ⟨E.ι x.1, (Valuation.mem_valuationSubring_iff (vL L.carrier) _).mpr
    (vL_map_le_one E ((Valuation.mem_valuationSubring_iff (vL F.carrier) _).mp x.2))⟩
  map_one' := Subtype.ext (map_one E.ι)
  map_mul' x y := Subtype.ext (map_mul E.ι x.1 y.1)
  map_zero' := Subtype.ext (map_zero E.ι)
  map_add' x y := Subtype.ext (map_add E.ι x.1 y.1)

private theorem isLocalHom_valSubringHom {F L : PointedLocalField} (E : PointedExtension F L) :
    IsLocalHom (valSubringHom E) where
  map_nonunit x hx := by
    rw [← IsLocalRing.notMem_maximalIdeal] at hx ⊢
    rw [Valuation.mem_maximalIdeal_iff] at hx ⊢
    exact fun hlt => hx (vL_map_lt_one E hlt)

/-- The induced homomorphism of residue fields `κ_F →+* κ_L`. -/
private def residueHom {F L : PointedLocalField} (E : PointedExtension F L) :
    ConcreteRV.Residue (vL F.carrier) →+* ConcreteRV.Residue (vL L.carrier) :=
  letI : IsLocalHom (valSubringHom E) := isLocalHom_valSubringHom E
  IsLocalRing.ResidueField.map (valSubringHom E)

private theorem rvMap_residueCode {F L : PointedLocalField} (E : PointedExtension F L)
    (r : ConcreteRV.Residue (vL F.carrier)) :
    rvMap E (ConcreteRV.residueCode (vL F.carrier) r) =
      ConcreteRV.residueCode (vL L.carrier) (residueHom E r) := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  let _ : IsLocalHom (valSubringHom E) := isLocalHom_valSubringHom E
  have hres : residueHom E (IsLocalRing.residue _ x) =
      IsLocalRing.residue _ (valSubringHom E x) := rfl
  rw [hres, ConcreteRV.residueCode_reduction, ConcreteRV.residueCode_reduction]
  change rvMap E (if vL F.carrier x.1 = 1 then RVCalc.rv (vL F.carrier) x.1 else none) =
    if vL L.carrier (E.ι x.1) = 1 then RVCalc.rv (vL L.carrier) (E.ι x.1) else none
  by_cases h1 : vL F.carrier x.1 = 1
  · rw [ite_eq_left h1, ite_eq_left ((vL_map_eq_one_iff E x.1).mpr h1)]
    exact rvMap_rv E x.1
  · rw [ite_eq_right h1, ite_eq_right (mt (vL_map_eq_one_iff E x.1).mp h1)]
    rfl

private theorem rvMap_mem_range_residueCode_iff {F L : PointedLocalField}
    (E : PointedExtension F L) (q : RVCalc.RV (vL F.carrier)) :
    rvMap E q ∈ Set.range (ConcreteRV.residueCode (vL L.carrier)) ↔
      q ∈ Set.range (ConcreteRV.residueCode (vL F.carrier)) := by
  rw [ConcreteRV.residueCode_range, ConcreteRV.residueCode_range]
  simp only [Set.mem_ofPred_eq, rvMap_vrv_eq_one_iff]
  cases q <;> simp [rvMap]

private theorem rvMap_addResidue {F L : PointedLocalField} (E : PointedExtension F L)
    (q r : RVCalc.RV (vL F.carrier)) :
    rvMap E (ConcreteValued.addResidue (vL F.carrier) q r) =
      ConcreteValued.addResidue (vL L.carrier) (rvMap E q) (rvMap E r) := by
  by_cases h : q ∈ Set.range (ConcreteRV.residueCode (vL F.carrier)) ∧
      r ∈ Set.range (ConcreteRV.residueCode (vL F.carrier))
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h
    rw [ConcreteValued.addResidue_code, rvMap_residueCode, rvMap_residueCode,
      rvMap_residueCode, map_add, ConcreteValued.addResidue_code]
  · have h' : ¬ (rvMap E q ∈ Set.range (ConcreteRV.residueCode (vL L.carrier)) ∧
        rvMap E r ∈ Set.range (ConcreteRV.residueCode (vL L.carrier))) := by
      simpa only [rvMap_mem_range_residueCode_iff] using h
    rw [ConcreteValued.addResidue, ConcreteValued.addResidue, ite_eq_right h, ite_eq_right h']
    rfl

private theorem rvMap_negResidue {F L : PointedLocalField} (E : PointedExtension F L)
    (q : RVCalc.RV (vL F.carrier)) :
    rvMap E (ConcreteValued.negResidue (vL F.carrier) q) =
      ConcreteValued.negResidue (vL L.carrier) (rvMap E q) := by
  by_cases h : q ∈ Set.range (ConcreteRV.residueCode (vL F.carrier))
  · obtain ⟨a, rfl⟩ := h
    rw [ConcreteValued.negResidue_code, rvMap_residueCode, rvMap_residueCode,
      map_neg, ConcreteValued.negResidue_code]
  · have h' : ¬ rvMap E q ∈ Set.range (ConcreteRV.residueCode (vL L.carrier)) := by
      simpa only [rvMap_mem_range_residueCode_iff] using h
    rw [ConcreteValued.negResidue, ConcreteValued.negResidue, ite_eq_right h, ite_eq_right h']
    rfl

/-- The carrier map `F.K → L.K`. -/
private def embFun {F L : PointedLocalField} (E : PointedExtension F L) : F.K → L.K :=
  Sum.map E.ι (rvMap E)

private theorem hasSort_map_iff {F L : PointedLocalField} (E : PointedExtension F L)
    (s : SortTag) (z : F.K) :
    ConcreteValued.hasSort (vL L.carrier) s (embFun E z) ↔
      ConcreteValued.hasSort (vL F.carrier) s z := by
  cases s <;> cases z <;> rfl

private theorem vfValue_map {F L : PointedLocalField} (E : PointedExtension F L) (z : F.K) :
    ConcreteValued.vfValue (vL L.carrier) (embFun E z) =
      E.ι (ConcreteValued.vfValue (vL F.carrier) z) := by
  cases z with
  | inl x => rfl
  | inr q => exact (map_zero E.ι).symm

private theorem rvValue_map {F L : PointedLocalField} (E : PointedExtension F L) (z : F.K) :
    ConcreteValued.rvValue (vL L.carrier) (embFun E z) =
      rvMap E (ConcreteValued.rvValue (vL F.carrier) z) := by
  cases z with
  | inl x => rfl
  | inr q => rfl

private theorem map_zeroOf {F L : PointedLocalField} (E : PointedExtension F L) (s : SortTag) :
    embFun E (ConcreteValued.zeroOf (vL F.carrier) s) =
      ConcreteValued.zeroOf (vL L.carrier) s := by
  cases s with
  | vf => exact congrArg Sum.inl (map_zero E.ι)
  | rv => rfl

private theorem map_functionValue {F L : PointedLocalField} (E : PointedExtension F L)
    {n : ℕ} (f : Fn n) (z : Fin n → F.K) :
    embFun E (ConcreteValued.functionValue (vL F.carrier) f z) =
      ConcreteValued.functionValue (vL L.carrier) f (embFun E ∘ z) := by
  cases f with
  | vfZero => exact congrArg Sum.inl (map_zero E.ι)
  | vfOne => exact congrArg Sum.inl (map_one E.ι)
  | vfAdd =>
    simp only [ConcreteValued.functionValue, embFun, Sum.map_inl, Function.comp_apply]
    change Sum.inl (E.ι (ConcreteValued.vfValue (vL F.carrier) (z 0) +
        ConcreteValued.vfValue (vL F.carrier) (z 1))) =
      Sum.inl (ConcreteValued.vfValue (vL L.carrier) (embFun E (z 0)) +
        ConcreteValued.vfValue (vL L.carrier) (embFun E (z 1)))
    rw [vfValue_map, vfValue_map, map_add]
  | vfNeg =>
    change Sum.inl (E.ι (-ConcreteValued.vfValue (vL F.carrier) (z 0))) =
      Sum.inl (-ConcreteValued.vfValue (vL L.carrier) (embFun E (z 0)))
    rw [vfValue_map, map_neg]
  | vfMul =>
    change Sum.inl (E.ι (ConcreteValued.vfValue (vL F.carrier) (z 0) *
        ConcreteValued.vfValue (vL F.carrier) (z 1))) =
      Sum.inl (ConcreteValued.vfValue (vL L.carrier) (embFun E (z 0)) *
        ConcreteValued.vfValue (vL L.carrier) (embFun E (z 1)))
    rw [vfValue_map, vfValue_map, map_mul]
  | rvMap =>
    change Sum.inr (rvMap E (RVCalc.rv (vL F.carrier) (ConcreteValued.vfValue (vL F.carrier) (z 0)))) =
      Sum.inr (RVCalc.rv (vL L.carrier) (ConcreteValued.vfValue (vL L.carrier) (embFun E (z 0))))
    rw [vfValue_map, rvMap_rv]
  | rvZero => rfl
  | rvOne =>
    change Sum.inr (some (rvUnitHom E 1)) = Sum.inr (some 1)
    rw [map_one]
  | rvMul =>
    change Sum.inr (rvMap E (RVCalc.rvMul (vL F.carrier)
        (ConcreteValued.rvValue (vL F.carrier) (z 0))
        (ConcreteValued.rvValue (vL F.carrier) (z 1)))) =
      Sum.inr (RVCalc.rvMul (vL L.carrier)
        (ConcreteValued.rvValue (vL L.carrier) (embFun E (z 0)))
        (ConcreteValued.rvValue (vL L.carrier) (embFun E (z 1))))
    rw [rvValue_map, rvValue_map, rvMap_mul]
  | rvInv =>
    change Sum.inr (rvMap E ((ConcreteValued.rvValue (vL F.carrier) (z 0)).map Inv.inv)) =
      Sum.inr ((ConcreteValued.rvValue (vL L.carrier) (embFun E (z 0))).map Inv.inv)
    rw [rvValue_map, rvMap_inv]
  | kAdd =>
    change Sum.inr (rvMap E (ConcreteValued.addResidue (vL F.carrier)
        (ConcreteValued.rvValue (vL F.carrier) (z 0))
        (ConcreteValued.rvValue (vL F.carrier) (z 1)))) =
      Sum.inr (ConcreteValued.addResidue (vL L.carrier)
        (ConcreteValued.rvValue (vL L.carrier) (embFun E (z 0)))
        (ConcreteValued.rvValue (vL L.carrier) (embFun E (z 1))))
    rw [rvValue_map, rvValue_map, rvMap_addResidue]
  | kNeg =>
    change Sum.inr (rvMap E (ConcreteValued.negResidue (vL F.carrier)
        (ConcreteValued.rvValue (vL F.carrier) (z 0)))) =
      Sum.inr (ConcreteValued.negResidue (vL L.carrier)
        (ConcreteValued.rvValue (vL L.carrier) (embFun E (z 0))))
    rw [rvValue_map, rvMap_negResidue]

/-- The `L_RV(ϖ)`-embedding `PaperI.Section2.Pointed F.K F.pt ↪[LRVpt] PaperI.Section2.Pointed L.K L.pt`
induced by a `PointedExtension`. -/
private def pointedEmbedding {F L : PointedLocalField} (E : PointedExtension F L) :
    PaperI.Section2.Pointed F.K F.pt ↪[LRVpt] PaperI.Section2.Pointed L.K L.pt where
  toFun z := PaperI.Section2.Pointed.mk L.pt (embFun E z)
  inj' := Sum.map_injective.mpr ⟨E.ι.injective, rvMap_injective E⟩
  map_fun' {n} f z := by
    classical
    let z' : Fin n → F.K := z
    cases f with
    | inl f =>
      change embFun E
          (if ∀ i, ConcreteValued.hasSort (vL F.carrier) (Fn.argSort f i) (z' i) then
            ConcreteValued.functionValue (vL F.carrier) f z'
          else ConcreteValued.zeroOf (vL F.carrier) (Fn.resSort f)) =
        if ∀ i, ConcreteValued.hasSort (vL L.carrier) (Fn.argSort f i) (embFun E (z' i)) then
          ConcreteValued.functionValue (vL L.carrier) f (embFun E ∘ z')
        else ConcreteValued.zeroOf (vL L.carrier) (Fn.resSort f)
      have hcond : (∀ i, ConcreteValued.hasSort (vL L.carrier) (Fn.argSort f i)
            (embFun E (z' i))) ↔
          (∀ i, ConcreteValued.hasSort (vL F.carrier) (Fn.argSort f i) (z' i)) :=
        forall_congr' fun i => hasSort_map_iff E _ _
      by_cases h : ∀ i, ConcreteValued.hasSort (vL F.carrier) (Fn.argSort f i) (z' i)
      · rw [ite_eq_left h, ite_eq_left (hcond.mpr h)]
        exact map_functionValue E f z'
      · rw [ite_eq_right h, ite_eq_right (mt hcond.mp h)]
        exact map_zeroOf E (Fn.resSort f)
    | inr c =>
      cases n with
      | zero =>
        change embFun E (Sum.inl F.point) = Sum.inl L.point
        exact congrArg Sum.inl E.point
      | succ n => exact isEmptyElim c
  map_rel' {n} r z := by
    let z' : Fin n → F.K := z
    cases r with
    | inl r =>
      cases r with
      | memVF => exact hasSort_map_iff E .vf (z' 0)
      | memRV => exact hasSort_map_iff E .rv (z' 0)
      | memUnits =>
        change (ConcreteValued.hasSort (vL L.carrier) .rv (embFun E (z' 0)) ∧
            RVCalc.vrv (vL L.carrier)
              (ConcreteValued.rvValue (vL L.carrier) (embFun E (z' 0))) = 1) ↔
          (ConcreteValued.hasSort (vL F.carrier) .rv (z' 0) ∧
            RVCalc.vrv (vL F.carrier) (ConcreteValued.rvValue (vL F.carrier) (z' 0)) = 1)
        rw [hasSort_map_iff, rvValue_map, rvMap_vrv_eq_one_iff]
      | rvLe =>
        change ((∀ i, ConcreteValued.hasSort (vL L.carrier) .rv (embFun E (z' i))) ∧
            RVCalc.vrv (vL L.carrier)
              (ConcreteValued.rvValue (vL L.carrier) (embFun E (z' 1))) ≤
            RVCalc.vrv (vL L.carrier)
              (ConcreteValued.rvValue (vL L.carrier) (embFun E (z' 0)))) ↔
          ((∀ i, ConcreteValued.hasSort (vL F.carrier) .rv (z' i)) ∧
            RVCalc.vrv (vL F.carrier) (ConcreteValued.rvValue (vL F.carrier) (z' 1)) ≤
            RVCalc.vrv (vL F.carrier) (ConcreteValued.rvValue (vL F.carrier) (z' 0)))
        simp only [hasSort_map_iff, rvValue_map, rvMap_vrv_le_iff]
    | inr e => exact isEmptyElim e

private theorem holds_pointedEmbedding_iff {F L : PointedLocalField} (E : PointedExtension F L)
    {α : Type} (φ : LRVpt.Formula α) (hφ : φ.IsQF) (s : α → F.K) :
    Holds L.pt φ (embFun E ∘ s) ↔ Holds F.pt φ s := by
  let s' : α → PaperI.Section2.Pointed F.K F.pt := fun a => PaperI.Section2.Pointed.mk F.pt (s a)
  have h := hφ.realize_embedding (pointedEmbedding E) (v := s')
    (xs := (default : Fin 0 → PaperI.Section2.Pointed F.K F.pt))
  have h0 : (pointedEmbedding E) ∘ (default : Fin 0 → PaperI.Section2.Pointed F.K F.pt) =
      (default : Fin 0 → PaperI.Section2.Pointed L.K L.pt) := Subsingleton.elim _ _
  rw [h0] at h
  exact h

private theorem embFun_comp_assign {F L : PointedLocalField} (E : PointedExtension F L)
    {n : ℕ} (x : Fin n → F.carrier) :
    embFun E ∘ F.assign x Fin.elim0 = L.assign (E.ι ∘ x) Fin.elim0 := by
  funext i
  cases i with
  | inl j => rfl
  | inr j => exact j.elim0

end Embedding

theorem rem44Embedding : Rem44Embedding := by
  intro F L E
  refine ⟨exists_ramificationIndex E, fun φ hφ x => ?_⟩
  have h := (holds_pointedEmbedding_iff E φ hφ (F.assign x Fin.elim0)).symm
  rwa [embFun_comp_assign E x] at h

/-! ## Remark 4.4 (1): consequences for the data of Theorem 4.2 -/

private theorem vfTupleL_eq_some_of_unique {α : Type} {n : ℕ}
    (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin 0))) (L : PointedLocalField) (s : α → L.K)
    (z : Fin n → L.carrier)
    (hz : Holds L.pt φ (Sum.elim s (L.assign z Fin.elim0)))
    (huniq : ∀ z' : Fin n → L.carrier,
      Holds L.pt φ (Sum.elim s (L.assign z' Fin.elim0)) → z' = z) :
    vfTupleL φ L s = some z := by
  have hex : ∃! z' : Fin n → L.carrier, Holds L.pt φ (Sum.elim s (L.assign z' Fin.elim0)) :=
    ⟨z, hz, huniq⟩
  rw [vfTupleL, dite_eq_left hex, huniq hex.choose hex.choose_spec.1]

theorem rem44Data : Rem44Data := by
  intro F L E e he p l r β D hβ hc b
  refine ⟨fun i => ((rem44Embedding F L E).2 (β i) (hβ i) b).symm, fun i hF hL => ?_⟩
  obtain ⟨zF, hzF_ne, hzF_holds, hzF_uniq⟩ := hF
  obtain ⟨zL, -, -, hzL_uniq⟩ := hL
  have hcomp :
      embFun E ∘ Sum.elim (F.assign b Fin.elim0) (F.assign zF Fin.elim0) =
        Sum.elim (L.assign (E.ι ∘ b) Fin.elim0) (L.assign (E.ι ∘ zF) Fin.elim0) := by
    funext j
    rcases j with (j | j) <;> cases j with
    | inl k => rfl
    | inr k => exact k.elim0
  have hz_holdsL :
      Holds L.pt (D i).c
        (Sum.elim (L.assign (E.ι ∘ b) Fin.elim0) (L.assign (E.ι ∘ zF) Fin.elim0)) := by
    rw [← hcomp]
    exact (holds_pointedEmbedding_iff E (D i).c (hc i) _).mpr hzF_holds
  have hEq : E.ι ∘ zF = zL := hzL_uniq (E.ι ∘ zF) hz_holdsL
  have htupleF : vfTupleL (D i).c F (F.assign b Fin.elim0) = some zF :=
    vfTupleL_eq_some_of_unique (D i).c F (F.assign b Fin.elim0) zF hzF_holds hzF_uniq
  have htupleL : vfTupleL (D i).c L (L.assign (E.ι ∘ b) Fin.elim0) = some (E.ι ∘ zF) :=
    vfTupleL_eq_some_of_unique (D i).c L (L.assign (E.ι ∘ b) Fin.elim0) (E.ι ∘ zF) hz_holdsL
      (fun z' hz' => (hzL_uniq z' hz').trans hEq.symm)
  have hexp : (D i).expL L (E.ι ∘ b) = (e : ℤ) • (D i).expL F b := by
    unfold UnifTerm.expL
    rw [htupleL, htupleF]
    funext j
    exact he (zF j) (hzF_ne j)
  refine ⟨?_, hexp, ?_⟩
  · rw [htupleL, htupleF]
    rfl
  · unfold UnifTerm.deltaL
    rw [hexp]

/-! ## Remark 4.4 (2): the example `(1 + 𝔪, vv(ϖ)/2)` -/

theorem rem44Example : Rem44Example := by
  refine ⟨?_, ?_, ?_⟩
  · -- Quantifier-freeness of `rem44Code`
    refine ⟨(BoundedFormula.IsAtomic.equal _ _).isQF, fun j => ?_⟩
    exact (BoundedFormula.IsAtomic.equal _ _).isQF
  · -- `rem44Code.IsFamily ⊤ ϖ` in every model of `ACVFpt`
    intro K _ ϖ hMod
    obtain ⟨hACVF00, -, hpt⟩ := (modelsTheory_ACVFpt_iff ϖ).mp hMod
    have hACVF : K ⊨ Axioms.ACVF := hACVF00.mono (fun _ hσ => Or.inl (Or.inl hσ))
    have h1 : pointAxiom.Realize (M := PaperI.Section2.Pointed K ϖ) := hpt
    simp only [Sentence.Realize, pointAxiom, Formula.realize_inf, Formula.realize_not,
      Formula.realize_equal] at h1
    have hisVF : (PtTerm.isVF (tPt : LRVpt.Term Empty)).Realize
        (M := PaperI.Section2.Pointed K ϖ) default ↔ iVF ϖ :=
      Formula.realize_rel₁ (L := LRVpt) (R := Sum.inl Rel.memVF) (t := tPt)
        (v := (default : Empty → PaperI.Section2.Pointed K ϖ))
    have hrv : (PtTerm.rv (tPt : LRVpt.Term Empty)).realize
        (M := PaperI.Section2.Pointed K ϖ) default = PaperI.Section2.Pointed.mk ϖ (iRv ϖ) :=
      Term.realize_functions_apply₁ (L := LRVpt) (M := PaperI.Section2.Pointed K ϖ)
        (f := Sum.inl Fn.rvMap) (t := tPt) (v := (default : Empty → PaperI.Section2.Pointed K ϖ))
    have hrv0 : (PtTerm.rvZero : LRVpt.Term Empty).realize
        (M := PaperI.Section2.Pointed K ϖ) default = PaperI.Section2.Pointed.mk ϖ iRVZero := by
      change Structure.funMap (L := LRV) Fn.rvZero _ = Structure.funMap (L := LRV) Fn.rvZero _
      congr 1
      exact Subsingleton.elim _ _
    have hiVFϖ : iVF ϖ := hisVF.mp h1.1.1
    have hrvϖ_ne : iRv ϖ ≠ iRVZero := by
      have hne := h1.1.2
      rw [hrv, hrv0] at hne
      exact hne
    have hiRVϖ : iRV (iRv ϖ) := rv_mem hACVF hiVFϖ
    intro s _
    refine ⟨fun _ _ _ => Formula.realize_top.mpr trivial, fun _ => ⟨fun a _ => ?_, ?_⟩⟩
    · change {t : Fin 0 → K | (∀ j, iRV (t j)) ∧
        Holds ϖ rem44Code.dom (Sum.elim s (Sum.elim a t))}.Finite
      exact Set.toFinite _
    · intro j x _ _
      have hgraph (t : K) :
          Holds ϖ (rem44Code.form.pres j).graph (Sum.elim (Sum.elim s x) (fun _ => t)) ↔
            t = iRv ϖ := by
        let a' : ((Fin 0 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0)) ⊕ Fin 1 → PaperI.Section2.Pointed K ϖ :=
          Sum.elim (Sum.elim s x) (fun _ => t)
        change (Term.equal (Term.var (Sum.inr 0)) (PtTerm.rv tPt)).Realize
          (M := PaperI.Section2.Pointed K ϖ) a' ↔ t = iRv ϖ
        rw [Formula.realize_equal]
        have hrv' : (PtTerm.rv tPt).realize (M := PaperI.Section2.Pointed K ϖ) a' =
            PaperI.Section2.Pointed.mk ϖ (iRv ϖ) :=
          Term.realize_functions_apply₁ (L := LRVpt) (M := PaperI.Section2.Pointed K ϖ)
            (f := Sum.inl Fn.rvMap) (t := tPt) (v := a')
        rw [hrv']
        rfl
      refine ⟨⟨iRv ϖ, ⟨hiRVϖ, (hgraph (iRv ϖ)).mpr rfl⟩, fun t ht => (hgraph t).mp ht.2⟩, ?_⟩
      intro t _ ht
      rw [(hgraph t).mp ht]
      exact hrvϖ_ne
  · -- Volume computation when `ordZ L.carrier L.point = 1`
    intro L hord
    unfold VFCode.volL
    have : Subsingleton (Fin rem44Code.m → L.RV) := by
      change Subsingleton (Fin 0 → L.RV)
      infer_instance
    let tNil : Fin rem44Code.m → L.RV := Fin.elim0
    rw [tsum_eq_single tNil (fun t ht => (ht (Subsingleton.elim t tNil)).elim)]
    -- Compute the fibre: `rem44Code.fibreL ... = rvFibre L.carrier (fun _ => some 1)`
    have hfibre : rem44Code.fibreL L Fin.elim0 Fin.elim0 tNil =
        rvFibre L.carrier (fun _ : Fin 1 => some (1 : RVLUnit L.carrier)) := by
      ext x
      let a' : (Fin 0 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0) → PaperI.Section2.Pointed L.K L.pt :=
        rem44Code.assignL L Fin.elim0 Fin.elim0 x tNil
      change (Term.equal (PtTerm.rv (Term.var (Sum.inr (Sum.inl 0)))) PtTerm.rvOne).Realize
        (M := PaperI.Section2.Pointed L.K L.pt) a' ↔ _
      rw [Formula.realize_equal]
      have hrv : (PtTerm.rv (Term.var (Sum.inr (Sum.inl 0)))).realize
            (M := PaperI.Section2.Pointed L.K L.pt) a' =
          PaperI.Section2.Pointed.mk L.pt (iRv (M := L.K) (Sum.inl (x 0))) :=
        Term.realize_functions_apply₁ (L := LRVpt) (M := PaperI.Section2.Pointed L.K L.pt)
          (f := Sum.inl Fn.rvMap) (t := Term.var (Sum.inr (Sum.inl 0))) (v := a')
      have hrv1 : (PtTerm.rvOne : LRVpt.Term ((Fin 0 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0))).realize
            (M := PaperI.Section2.Pointed L.K L.pt) a' =
          PaperI.Section2.Pointed.mk L.pt (iRVOne (M := L.K)) := by
        change Structure.funMap (L := LRV) (M := L.K) Fn.rvOne
            (fun i : Fin 0 => Term.realize (L := LRVpt) (M := PaperI.Section2.Pointed L.K L.pt) a'
              (Fin.elim0 i)) =
          Structure.funMap (L := LRV) (M := L.K) Fn.rvOne Fin.elim0
        exact congrArg (Structure.funMap (L := LRV) Fn.rvOne) (funext fun i => i.elim0)
      rw [hrv, hrv1]
      change (iRv (M := L.K) (Sum.inl (x 0))) = iRVOne ↔ ∀ i : Fin 1, rvL L.carrier (x i) = some 1
      rw [ConcreteValued.rvMap_eq, ConcreteValued.rvOne_eq, Sum.inr.injEq]
      exact ⟨fun h i => by rw [Fin.eq_zero i]; exact h, fun h => h 0⟩
    -- Compute the form value: `1 / 2` everywhere
    let t₀ : RVLUnit L.carrier :=
      QuotientGroup.mk' (RVCalc.principalUnits (vL L.carrier)) (Units.mk0 L.point L.isPoint.1)
    have hrvpt : rvL L.carrier L.point = some t₀ := RVCalc.rv_of_ne L.isPoint.1
    have hvrvt₀ : vrvZ L.carrier t₀ = 1 := (vrvZ_rv L.isPoint.1 hrvpt).trans hord
    have hform (x : Fin 1 → L.carrier) :
        rem44Code.formL L Fin.elim0 Fin.elim0 x tNil = (((1 : ℚ) / 2 : ℚ) : WithTop ℚ) := by
      unfold VFCode.formL FormCode.valueL
      change (∑ j : Fin 1,
        (rem44Code.form.pres j).valueL L (rem44Code.assignL L Fin.elim0 Fin.elim0 x tNil)) = _
      rw [Fin.sum_univ_one]
      let a := rem44Code.assignL L Fin.elim0 Fin.elim0 x tNil
      let p0 := rem44Code.form.pres (0 : Fin 1)
      have hholds (t : RVLUnit L.carrier) :
          p0.HoldsL L a t ↔ t = t₀ := by
        let a' : ((Fin 0 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin rem44Code.m)) ⊕ Fin 1 →
            PaperI.Section2.Pointed L.K L.pt :=
          Sum.elim a (fun _ => L.rvPt t)
        change (Term.equal (Term.var (Sum.inr 0)) (PtTerm.rv tPt)).Realize
          (M := PaperI.Section2.Pointed L.K L.pt) a' ↔ t = t₀
        rw [Formula.realize_equal]
        have hrv : (PtTerm.rv tPt).realize (M := PaperI.Section2.Pointed L.K L.pt) a' =
            PaperI.Section2.Pointed.mk L.pt (iRv (M := L.K) L.pt) :=
          Term.realize_functions_apply₁ (L := LRVpt) (M := PaperI.Section2.Pointed L.K L.pt)
            (f := Sum.inl Fn.rvMap) (t := tPt) (v := a')
        rw [hrv]
        change (Sum.inr (some t) : L.K) = iRv (Sum.inl L.point) ↔ t = t₀
        rw [ConcreteValued.rvMap_eq, show RVCalc.rv (vL L.carrier) L.point = some t₀ from hrvpt,
          Sum.inr.injEq, Option.some.injEq]
      have hex : ∃! t : RVLUnit L.carrier, p0.HoldsL L a t :=
        ⟨t₀, (hholds t₀).mpr rfl, fun t ht => (hholds t).mp ht⟩
      change p0.valueL L a = _
      unfold PresCode.valueL
      have hn : p0.n = 2 := rfl
      rw [dite_eq_left hex, (hholds hex.choose).mp hex.choose_spec.1, hvrvt₀, hn]
      norm_num
    simp only [hform, hfibre, setLIntegral_const, haarPi_rvFibre]
    have hvrv1 : vrvZ L.carrier (1 : RVLUnit L.carrier) = 0 := by
      have h1 : rvL L.carrier (1 : L.carrier) = some 1 := ConcreteValued.rv_one (vL L.carrier)
      rw [vrvZ_rv one_ne_zero h1, ordZ_one]
    simp only [Fin.sum_univ_one, hvrv1, neg_zero, zpow_zero, mul_one]
    change (L.q : ℝ≥0∞) ^ (-(((1 : ℚ) / 2 : ℚ) : ℝ)) = (L.q : ℝ≥0∞) ^ (-(1 / 2 : ℝ))
    norm_num

end SpecializingHK.PaperII.Section4
