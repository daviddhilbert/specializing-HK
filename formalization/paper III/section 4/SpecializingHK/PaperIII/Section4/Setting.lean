import SpecializingHK.PaperIII.Section4.ResidueSets
import SpecializingHK.PaperI.Section3.Henselian
import SpecializingHK.PaperI.Section4.PointedBase
import Mathlib.RingTheory.LaurentSeries
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Paper III, Section 4: the setting

Let `k` be a field of characteristic zero, `k^a` an algebraic closure, `K = k((t))` and
`K' = k^a((t))` with the `t`-adic valuations. They are embedded, as valued fields, into the
saturated model `M` (a model of `ACVF(0,0)`, saturated and strongly homogeneous, as in paper I),
and are henselian substructures, hence bases (Fact I.3.2). The value group is normalized by
`v(t) = 1`; in the multiplicative notation of the formalization, `v(t)` is the element
`vt = val(ι t)` of `Γ`, and the rational value `q ∈ ℚ` is the element `γ` of `Γ` with
`γ^s = vt^r` for `q = r/s`.

* `LaurentSetting k M`: the data (the embeddings `ι : k((t)) → VF`, `ι' : k^a((t)) → VF`, the base
  `K` as a paper-I base, the substructure `K'`), with the properties of the paper's setup as fields.
* `LaurentSetting.residueAlgebra`: `k ⊆ 𝕂` through the residues of the constants.
* `setup_valueGroup`: `Γ(K) = ℤ`; `setup_rational`: every element of `Γ` definable over `K` is
  rational; `setup_residueField`: the residue field of `K` is `k`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The variable `t ∈ k((t))`. -/
abbrev laurentT (k : Type) [Field k] : LaurentSeries k := HahnSeries.single 1 1

/-- **The setting of §4.** `K = k((t)) ⊆ K' = k^a((t))` embedded as valued fields into the
saturated model `M`; both are henselian substructures, and `K` is a paper-I base. -/
structure LaurentSetting (k : Type) [Field k] [CharZero k] (M : Type) [LRV.Structure M]
    [M ⊨ Axioms.ACVF] where
  /-- the canonical structure of the ambient model -/
  hc : CanonicalStructure.IsCanonical (M := M)
  /-- the base `K` (saturation, strong homogeneity and `|K| < κ` included) -/
  S : PaperBase M
  /-- `K` is a henselian substructure -/
  henselian : IsHenselian S.base
  /-- the embedding of `K = k((t))` -/
  ι : LaurentSeries k →+* VFType (M := M)
  /-- `VF(K)` is the image of `k((t))` -/
  base_vf : ∀ x : VFType (M := M), x.val ∈ S.base ↔ x ∈ Set.range ι
  /-- the embedding preserves the valuation: `val(ι a) = val(ι t)^{ord a}` -/
  val_ι : ∀ a : LaurentSeries k, a ≠ 0 →
    ambientValuation (ι a) = ambientValuation (ι (laurentT k)) ^ a.order
  /-- the substructure `K'` -/
  S' : LRV.Substructure M
  /-- `K'` is a henselian substructure -/
  henselian' : IsHenselian S'
  /-- the embedding of `K' = k^a((t))` -/
  ι' : LaurentSeries (AlgebraicClosure k) →+* VFType (M := M)
  /-- `ι'` extends `ι` -/
  ext : ∀ a : LaurentSeries k, ι' (a.map (algebraMap k (AlgebraicClosure k))) = ι a
  /-- `VF(K')` is the image of `k^a((t))` -/
  base'_vf : ∀ x : VFType (M := M), x.val ∈ S' ↔ x ∈ Set.range ι'
  /-- `ι'` preserves the valuation -/
  val_ι' : ∀ a : LaurentSeries (AlgebraicClosure k), a ≠ 0 →
    ambientValuation (ι' a) = ambientValuation (ι' (laurentT _)) ^ a.order

namespace LaurentSetting

variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-- `t ∈ VF(K)`. -/
def t : VFType (M := M) := L.ι (laurentT k)

private theorem zpow_lt_one_of_pos {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {γ : Γ₀} (hγ0 : 0 < γ) (hγ1 : γ < 1) {n : ℤ} (hn : 0 < n) : γ ^ n < 1 := by
  cases n with
  | ofNat m =>
    have hm : m ≠ 0 := by
      intro hm0
      subst hm0
      exact lt_irrefl (0 : ℤ) hn
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using pow_lt_one₀ hγ0.le hγ1 hm
  | negSucc m => exact absurd hn (not_lt.mpr (Int.negSucc_lt_zero m).le)

private theorem one_lt_zpow_of_neg {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {γ : Γ₀} (hγ0 : 0 < γ) (hγ1 : γ < 1) {n : ℤ} (hn : n < 0) : 1 < γ ^ n := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast] at hn
    exact absurd hn (not_lt.mpr (Int.natCast_nonneg m))
  | negSucc m =>
    rw [zpow_negSucc]
    exact (one_lt_inv₀ (pow_pos hγ0 _)).mpr (pow_lt_one₀ hγ0.le hγ1 (Nat.succ_ne_zero m))

/-- Every nonzero constant `c ∈ k` has ambient valuation `1` under `L.ι`. -/
theorem ambientValuation_const {c : k} (hc : c ≠ 0) :
    ambientValuation (L.ι (HahnSeries.C c)) = 1 := by
  rw [L.val_ι (HahnSeries.C c) (HahnSeries.C_ne_zero hc), HahnSeries.order_C, zpow_zero]

/-- The image of every constant `c ∈ k` under `L.ι` lies in the valuation ring of `M`. -/
theorem const_mem_valuationSubring (c : k) :
    L.ι (HahnSeries.C c) ∈ (Values.presentationValuation (M := M)).valuationSubring := by
  change ambientValuation (L.ι (HahnSeries.C c)) ≤ 1
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, map_zero, map_zero]
    exact zero_le_one
  · rw [L.ambientValuation_const hc]

/-- The uniformizer `t` has ambient valuation strictly less than `1`. -/
theorem ambientValuation_t_lt_one : ambientValuation L.t < 1 := by
  have ht_ne_one : ambientValuation L.t ≠ 1 := by
    obtain ⟨x, hx, hx0, hvx⟩ := L.henselian.nontrivial
    obtain ⟨a, rfl⟩ := (L.base_vf x).mp hx
    have ha : a ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    intro h1
    apply hvx
    rw [L.val_ι a ha]
    change ambientValuation L.t ^ a.order = 1
    rw [h1, one_zpow]
  have ht_le_one : ambientValuation L.t ≤ 1 := by
    let b : LaurentSeries k := 1 + laurentT k
    have hb0_coeff : b.coeff 0 = 1 := by
      simp only [b, laurentT, HahnSeries.coeff_add, HahnSeries.coeff_one,
        HahnSeries.coeff_single_of_ne (show (0 : ℤ) ≠ 1 by decide), ite_true, add_zero]
    have hb0 : b ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (by rw [hb0_coeff]; exact one_ne_zero)
    have hb_ord : b.order = 0 := by
      apply le_antisymm
      · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [hb0_coeff]; exact one_ne_zero)
      · by_contra hlt
        push Not at hlt
        have hzero : b.coeff b.order = 0 := by
          simp only [b, laurentT, HahnSeries.coeff_add, HahnSeries.coeff_one,
            ite_eq_right (ne_of_lt hlt),
            HahnSeries.coeff_single_of_ne (ne_of_lt (lt_trans hlt (by decide : (0 : ℤ) < 1))),
            add_zero]
        exact (HahnSeries.coeff_order_eq_zero.not.mpr hb0) hzero
    have hvb : ambientValuation (L.ι b) = 1 := by
      rw [L.val_ι b hb0, hb_ord, zpow_zero]
    have ht_eq : L.t = L.ι b - L.ι 1 := by
      change L.ι (laurentT k) = L.ι (1 + laurentT k) - L.ι 1
      rw [map_add, add_sub_cancel_left]
    calc
      ambientValuation L.t = ambientValuation (L.ι b - L.ι 1) := congrArg ambientValuation ht_eq
      _ ≤ max (ambientValuation (L.ι b)) (ambientValuation (L.ι 1)) :=
        ambientValuation.map_sub _ _
      _ = 1 := by rw [hvb, map_one, map_one, max_self]
  exact lt_of_le_of_ne ht_le_one ht_ne_one

/-- The ring homomorphism `k → 𝕂` sending a constant in `k` to the residue of `L.ι (C c)`. -/
def residueHom (L : LaurentSetting k M) : k →+* Res M :=
  (IsLocalRing.residue (Values.presentationValuation (M := M)).valuationSubring).comp
    ((L.ι.comp HahnSeries.C).codRestrict
      (Values.presentationValuation (M := M)).valuationSubring
      L.const_mem_valuationSubring)

/-- The residue field `𝕂` of `M` is a `k`-algebra through the residues of the constants of
`k((t))`. -/
def residueAlgebra (L : LaurentSetting k M) : Algebra k (Res M) :=
  L.residueHom.toAlgebra

/-- The residues named in `K` are the image of `k`: the residue field of `K` is `k`. -/
theorem setup_residueField :
    letI := L.residueAlgebra
    (residueParameterField L.S.base : Set (Res M)) = Set.range (algebraMap k (Res M)) := by
  let := L.residueAlgebra
  ext y
  constructor
  · intro hy
    change (residueRV y).val ∈ L.S.base at hy
    by_cases hy0 : y = 0
    · exact ⟨0, by rw [map_zero, hy0]⟩
    · obtain ⟨a, ha, haVF, hrv⟩ := L.S.isBase.vfGenerated (residueRV y).val hy (residueRV y).property
      let x : VFType (M := M) := ⟨a, haVF⟩
      have hrv_eq : CanonicalRV.encodedRv x = residueRV y := Subtype.ext hrv
      have hxu : iUnits (CanonicalRV.encodedRv x).1 := by
        rw [hrv_eq]
        exact (CanonicalResidue.toRV_units_iff Values.presentationValuation
          Values.presentation_compatible y).mpr hy0
      have hx1 : ambientValuation x = 1 :=
        (CanonicalResidue.units_encodedRv_iff Values.presentationValuation
          Values.presentation_compatible x).mp hxu
      let xO : (Values.presentationValuation (M := M)).valuationSubring :=
        ⟨x, (Valuation.mem_valuationSubring_iff _ _).mpr hx1.le⟩
      have hy_eq : IsLocalRing.residue _ xO = y := by
        apply residueRV_injective
        change CanonicalResidue.toRV Values.presentationValuation Values.presentation_compatible
          (IsLocalRing.residue _ xO) = residueRV y
        rw [CanonicalResidue.toRV_residue, CanonicalResidue.reduction, ite_eq_left hx1]
        exact hrv_eq
      obtain ⟨f, hf⟩ := (L.base_vf x).mp ha
      have hf0 : f ≠ 0 := by
        intro h
        have : ambientValuation x = 0 := by rw [← hf, h, map_zero, map_zero]
        exact one_ne_zero (hx1.symm.trans this)
      have hvt0 : 0 < ambientValuation L.t :=
        pos_iff_ne_zero.mpr (ambientValuation.ne_zero_iff.mpr
          ((map_ne_zero L.ι).mpr (HahnSeries.single_ne_zero one_ne_zero)))
      have hvt1 : ambientValuation L.t < 1 := L.ambientValuation_t_lt_one
      have hpow1 : ambientValuation L.t ^ f.order = 1 := by
        change ambientValuation (L.ι (laurentT k)) ^ f.order = 1
        rw [← L.val_ι f hf0, hf, hx1]
      have hford : f.order = 0 := by
        rcases lt_trichotomy f.order 0 with hlt | heq | hgt
        · exact absurd hpow1 (ne_of_gt (one_lt_zpow_of_neg hvt0 hvt1 hlt))
        · exact heq
        · exact absurd hpow1 (ne_of_lt (zpow_lt_one_of_pos hvt0 hvt1 hgt))
      let c : k := f.coeff 0
      refine ⟨c, ?_⟩
      rw [← hy_eq]
      change IsLocalRing.residue _ ⟨L.ι (HahnSeries.C c), L.const_mem_valuationSubring c⟩ =
        IsLocalRing.residue _ xO
      rw [CanonicalResidue.residue_eq_iff]
      change ambientValuation (L.ι (HahnSeries.C c) - x) < 1
      rw [← hf, ← map_sub]
      by_cases hd : HahnSeries.C c - f = 0
      · rw [hd, map_zero, map_zero]
        exact zero_lt_one
      · have hd_pos : 0 < (HahnSeries.C c - f).order := by
          by_contra hle
          push Not at hle
          let n : ℤ := (HahnSeries.C c - f).order
          have hcoeff : (HahnSeries.C c - f).coeff n = 0 := by
            rw [HahnSeries.coeff_sub, HahnSeries.C_apply]
            rcases lt_or_eq_of_le (show n ≤ 0 from hle) with hlt | heq
            · rw [HahnSeries.coeff_single_of_ne (ne_of_lt hlt),
                HahnSeries.coeff_eq_zero_of_lt_order (hford.symm ▸ hlt), sub_zero]
            · rw [heq, HahnSeries.coeff_single_same, sub_self]
          exact (HahnSeries.coeff_order_eq_zero.not.mpr hd) hcoeff
        rw [L.val_ι (HahnSeries.C c - f) hd]
        exact zpow_lt_one_of_pos hvt0 hvt1 hd_pos
  · rintro ⟨c, rfl⟩
    by_cases hc : c = 0
    · subst hc
      rw [map_zero]
      exact (residueParameterField L.S.base).zero_mem
    · change (residueRV (IsLocalRing.residue _
        ⟨L.ι (HahnSeries.C c), L.const_mem_valuationSubring c⟩)).val ∈ L.S.base
      have hval1 : ambientValuation (L.ι (HahnSeries.C c)) = 1 := L.ambientValuation_const hc
      have hrv : residueRV (IsLocalRing.residue _
          ⟨L.ι (HahnSeries.C c), L.const_mem_valuationSubring c⟩) =
          CanonicalRV.encodedRv (L.ι (HahnSeries.C c)) := by
        change CanonicalResidue.toRV Values.presentationValuation Values.presentation_compatible _ = _
        rw [CanonicalResidue.toRV_residue, CanonicalResidue.reduction, ite_eq_left hval1]
      rw [hrv]
      exact L.S.base.fun_mem Fn.rvMap ![(L.ι (HahnSeries.C c)).val] (fun i => by
        rw [Fin.eq_zero i]
        exact (L.base_vf _).mpr ⟨HahnSeries.C c, rfl⟩)

theorem t_ne_zero : L.t ≠ 0 :=
  (map_ne_zero L.ι).mpr (HahnSeries.single_ne_zero one_ne_zero)

/-- `v(t) ∈ Γ`, the unit of the value group of `K`. -/
def vt : Γ M := PaperI.Section4.vfFiniteValue L.t L.t_ne_zero

/-- **Setup: `Γ(K) = ℤ`.** The value group of the base `K` is generated by `v(t)`. -/
theorem setup_valueGroup :
    SpecializingHK.PaperI.Section2.valueGroup (L.S.base : Set M) = (Subgroup.zpowers L.vt : Set (Γ M)) := by
  ext γ
  simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨a, ha, haVF, hrv⟩ := L.S.isBase.vfGenerated t.val.val ht t.val.property
    let x : VFType (M := M) := ⟨a, haVF⟩
    have hx0 : x ≠ 0 := fun h => t.property (Subtype.ext (by
      rw [← hrv]
      exact (congrArg (fun z : VFType (M := M) => iRv z.val) h).trans
        (RVCalc.rv_zero_eq inferInstance)))
    obtain ⟨f, hf⟩ := (L.base_vf x).mp ha
    have hf0 : f ≠ 0 := fun h => hx0 (by rw [← hf, h, map_zero])
    refine ⟨f.order, ?_⟩
    have htv : DiamondIntegral.Section2.rvFiniteValue t =
        PaperI.Section4.vfFiniteValue x hx0 := by
      apply Subtype.ext
      rw [PaperI.Section4.vfFiniteValue, DiamondIntegral.Section2.rvFiniteValue_val,
        DiamondIntegral.Section2.rvFiniteValue_val]
      congr 1
      exact Subtype.ext hrv.symm
    have hval : ambientValuation x = ambientValuation L.t ^ f.order := by
      rw [← hf]
      exact L.val_ι f hf0
    exact ((PaperI.Section4.vfFiniteValue_eq_zpow_iff hx0 L.t_ne_zero f.order).mpr hval).symm.trans
      htv.symm
  · rintro ⟨n, rfl⟩
    have hsn0 : (HahnSeries.single n (1 : k) : LaurentSeries k) ≠ 0 :=
      HahnSeries.single_ne_zero one_ne_zero
    let x : VFType (M := M) := L.ι (HahnSeries.single n 1)
    have hxmem : x.val ∈ L.S.base := (L.base_vf x).mpr ⟨HahnSeries.single n 1, rfl⟩
    have hx0 : x ≠ 0 := (map_ne_zero L.ι).mpr hsn0
    let t : DiamondIntegral.Section2.RV M := ⟨CanonicalRV.encodedRv x, fun h =>
      hx0 ((CanonicalRV.encodedRv_zero_iff x).mp (congrArg Subtype.val h))⟩
    refine ⟨t, ?_, ?_⟩
    · exact L.S.base.fun_mem Fn.rvMap ![x.val] (fun i => by
        rw [Fin.eq_zero i]
        exact hxmem)
    · refine (PaperI.Section4.vfFiniteValue_eq_zpow_iff hx0 L.t_ne_zero n).mpr ?_
      change ambientValuation (L.ι (HahnSeries.single n 1)) = ambientValuation (L.ι (laurentT k)) ^ n
      rw [L.val_ι _ hsn0, HahnSeries.order_single one_ne_zero]

/-- **Setup: values definable over `K` are rational.** The divisible hull of `Γ(K)`, which contains
every element of `Γ` definable over `K` (Lemma I.2.2 (2), paper I's
`formValue_mem_divisibleHull`), consists of the elements `γ` with `γ^s = v(t)^r`, `s ≥ 1`. -/
theorem setup_divisibleHull :
    SpecializingHK.PaperI.Section2.divisibleHull (L.S.base : Set M) =
      {γ | ∃ (r : ℤ) (s : ℕ), 0 < s ∧ γ ^ s = L.vt ^ r} := by
  ext γ
  simp only [divisibleHull, L.setup_valueGroup, Set.mem_ofPred_eq, SetLike.mem_coe,
    Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨s, hs, r, hr⟩ => ⟨r, s, hs, hr.symm⟩, fun ⟨r, s, hs, hr⟩ => ⟨s, hs, r, hr.symm⟩⟩

/-- `K'` is a base: definably closed (Fact I.3.2). -/
theorem setup_K'_dclClosed :
    definableClosure (L.S' : Set M) ⊆ L.S' :=
  L.henselian'.definableClosure_subset L.hc L.S.model00

end LaurentSetting

end SpecializingHK.PaperIII.Section4
