import SpecializingHK.PaperIII.Section5.Paper

/-!
# Paper III, Section 5: algebraic tuples

The paragraph after Proposition 5.1: if `b` is algebraic over `ℚ(ϖ)`, then `k_F` is a number field and
`Γ_F` is cyclic (`F = VF(𝕊_ϖ⟨b⟩)`). By Step 0 of the proof (`F` is the henselization of
`F₀ = ℚ(ϖ, b)`, paper I's `definableClosure_vf_eq_henselizationFor`, which needs the henselization
input and the saturation of `𝕌`), `k_F = k_{F₀}` and `Γ_F = Γ_{F₀}`; and for the finite extension
`F₀ ⊇ ℚ(ϖ)` the fundamental inequality `[Γ_{F₀} : ℤ v(ϖ)] · [k_{F₀} : ℚ] ≤ [F₀ : ℚ(ϖ)]` (Bourbaki,
*Algèbre commutative*, Chapitre VI, §8), proved here, gives the claim.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

namespace SpecializingHK.PaperIII

open Section5
open SpecialTransformations.Section3
open scoped BigOperators

section ValuedExtension

variable {E K Γ₀ : Type*} [Field E] [Field K] [LinearOrderedCommGroupWithZero Γ₀]

private abbrev residueFieldOf (v : Valuation K Γ₀) :=
  IsLocalRing.ResidueField v.valuationSubring

private abbrev valueGroupOf (v : Valuation K Γ₀) :=
  MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom

private def valuationRingMap (v : Valuation K Γ₀) (f : E →+* K) :
    (v.comap f).valuationSubring →+* v.valuationSubring :=
  (f.comp (v.comap f).valuationSubring.subtype).codRestrict v.valuationSubring.toSubring
    fun x => x.property

private def residueMap (v : Valuation K Γ₀) (f : E →+* K) :
    residueFieldOf (v.comap f) →+* residueFieldOf v :=
  Ideal.Quotient.lift _ ((IsLocalRing.residue _).comp (valuationRingMap v f)) fun x hx => by
    rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    exact (Valuation.mem_maximalIdeal_iff E (v.comap f)).mp hx

private theorem residueMap_residue (v : Valuation K Γ₀) (f : E →+* K)
    (x : (v.comap f).valuationSubring) :
    residueMap v f (IsLocalRing.residue _ x) =
      IsLocalRing.residue _ (valuationRingMap v f x) := rfl

private theorem residueMap_surjective (v : Valuation K Γ₀) (f : E →+* K)
    (h : ∀ x : K, v x ≤ 1 → ∃ y : E, v (x - f y) < 1) :
    Function.Surjective (residueMap v f) := by
  intro a
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective a
  obtain ⟨y, hy⟩ := h x x.property
  have hy' : v (f y) ≤ 1 := by
    rw [show f y = (x : K) - ((x : K) - f y) by ring]
    exact (v.map_sub _ _).trans (max_le x.property hy.le)
  let y' : (v.comap f).valuationSubring := ⟨y, hy'⟩
  refine ⟨IsLocalRing.residue _ y', ?_⟩
  change IsLocalRing.residue _ (valuationRingMap v f y') = IsLocalRing.residue _ x
  symm
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  exact hy

private theorem mem_valueGroupOf_iff (v : Valuation K Γ₀) (u : Γ₀ˣ) :
    u ∈ valueGroupOf v ↔ ∃ x : K, v x = (u : Γ₀) := by
  have h : (u : Γ₀) ∈ (Units.val '' (valueGroupOf v : Set Γ₀ˣ)) ↔ u ∈ valueGroupOf v := by
    constructor
    · rintro ⟨z, hz, e⟩
      exact Units.ext e ▸ hz
    · exact fun hu => ⟨u, hu, rfl⟩
  rw [← h, MonoidWithZeroHom.valueGroup_eq_range]
  simp [Set.mem_sdiff, Set.mem_range, Units.ne_zero]

private theorem valueGroupOf_comap_eq (v : Valuation K Γ₀) (f : E →+* K)
    (h : ∀ x : K, x ≠ 0 → ∃ y : E, v x = v (f y)) :
    valueGroupOf (v.comap f) = valueGroupOf v := by
  ext u
  rw [mem_valueGroupOf_iff, mem_valueGroupOf_iff]
  refine ⟨fun ⟨y, hy⟩ => ⟨f y, hy⟩, fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨y, hy⟩ := h x (v.ne_zero_iff.mp (hx.trans_ne (Units.ne_zero u)))
  exact ⟨y, hy.symm.trans hx⟩

variable [Algebra E K]

/-- Dividing by a coefficient of maximal value reduces the sum to a nonzero residue. -/
private theorem valuation_sum_of_independent_residues (v : Valuation K Γ₀)
    {ι : Type*} (x : ι → v.valuationSubring)
    (hx : letI := (residueMap v (algebraMap E K)).toAlgebra
      LinearIndependent (residueFieldOf (v.comap (algebraMap E K)))
        (fun i => IsLocalRing.residue _ (x i)))
    (s : Finset ι) (a : ι → E) (k : ι) (hks : k ∈ s) (hk : a k ≠ 0)
    (hmax : ∀ i ∈ s, v (algebraMap E K (a i)) ≤ v (algebraMap E K (a k))) :
    v (∑ i ∈ s, algebraMap E K (a i) * (x i : K)) = v (algebraMap E K (a k)) := by
  classical
  let := (residueMap v (algebraMap E K)).toAlgebra
  have hpos : 0 < v (algebraMap E K (a k)) :=
    pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr ((map_ne_zero (algebraMap E K)).mpr hk))
  let c (i : ι) : (v.comap (algebraMap E K)).valuationSubring :=
    if hi : i ∈ s then ⟨a i / a k, by
      change v (algebraMap E K (a i / a k)) ≤ 1
      rw [map_div₀, map_div₀, div_le_one₀ hpos]
      exact hmax i hi⟩ else 0
  let z : v.valuationSubring := ∑ i ∈ s, valuationRingMap v (algebraMap E K) (c i) * x i
  have hz : IsLocalRing.residue _ z ≠ 0 := by
    intro he
    have hrel : ∑ i ∈ s, IsLocalRing.residue _ (c i) • IsLocalRing.residue _ (x i) = 0 := by
      change ∑ i ∈ s, residueMap v (algebraMap E K) (IsLocalRing.residue _ (c i)) *
        IsLocalRing.residue _ (x i) = 0
      simpa only [z, map_sum, map_mul, residueMap_residue] using he
    have hk' := linearIndependent_iff'.mp hx s _ hrel k hks
    have hc : c k = 1 := by
      apply Subtype.ext
      change (c k : E) = 1
      simpa only [c, dite_eq_left hks] using div_self hk
    rw [hc, map_one] at hk'
    exact one_ne_zero hk'
  have hzv : v (z : K) = 1 := by
    apply le_antisymm z.property
    apply le_of_not_gt
    intro hlt
    apply hz
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    exact hlt
  have he : (z : K) * algebraMap E K (a k) = ∑ i ∈ s, algebraMap E K (a i) * (x i : K) := by
    change v.valuationSubring.subtype z * _ = _
    simp only [z, map_sum, map_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [c, dite_eq_left hi]
    change (algebraMap E K (a i / a k) * (x i : K)) * algebraMap E K (a k) = _
    rw [mul_right_comm, ← map_mul, div_mul_cancel₀ _ hk]
  rw [← he, map_mul, hzv, one_mul]

/-- Residue-independent lifts times representatives of distinct value cosets are independent. -/
private theorem linearIndependent_mul_of_residues (v : Valuation K Γ₀)
    {ι η : Type*} (x : ι → v.valuationSubring) (y : η → K) (hy : ∀ j, y j ≠ 0)
    (hx : letI := (residueMap v (algebraMap E K)).toAlgebra
      LinearIndependent (residueFieldOf (v.comap (algebraMap E K)))
        (fun i => IsLocalRing.residue _ (x i)))
    (hcoset : ∀ j l, j ≠ l → ∀ a b : E, a ≠ 0 → b ≠ 0 →
      v (algebraMap E K a * y j) ≠ v (algebraMap E K b * y l)) :
    LinearIndependent E fun p : ι × η => (x p.1 : K) * y p.2 := by
  classical
  apply linearIndependent_iff'.mpr
  intro s a hsum p hp
  by_contra hp0
  let I := s.image Prod.fst
  let J := s.image Prod.snd
  let c (i : ι) (j : η) := if (i, j) ∈ s then a (i, j) else 0
  let t (j : η) := (∑ i ∈ I, algebraMap E K (c i j) * (x i : K)) * y j
  let active := J.filter fun j => ∃ i ∈ I, c i j ≠ 0
  have hactive (j : η) (hj : j ∈ active) : ∃ d : E, d ≠ 0 ∧
      v (t j) = v (algebraMap E K d * y j) := by
    obtain ⟨i, hi, hci⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨k, hk, hmax⟩ := I.exists_max_image
      (fun i => v (algebraMap E K (c i j))) ⟨i, hi⟩
    have hck : c k j ≠ 0 := by
      intro he
      have hle := hmax i hi
      rw [he, map_zero, map_zero, le_zero_iff] at hle
      exact (v.ne_zero_iff.mpr ((map_ne_zero (algebraMap E K)).mpr hci)) hle
    refine ⟨c k j, hck, ?_⟩
    simp only [t, map_mul]
    rw [valuation_sum_of_independent_residues v x hx I (fun i => c i j) k hk hck hmax]
  have hpI : p.1 ∈ I := Finset.mem_image_of_mem _ hp
  have hpJ : p.2 ∈ J := Finset.mem_image_of_mem _ hp
  have hpA : p.2 ∈ active :=
    Finset.mem_filter.mpr ⟨hpJ, p.1, hpI, by simpa only [c, Prod.eta, ite_eq_left hp] using hp0⟩
  obtain ⟨j, hj, hmax⟩ := active.exists_max_image (fun j => v (t j)) ⟨p.2, hpA⟩
  obtain ⟨d, hd, he⟩ := hactive j hj
  have hlt (l : η) (hl : l ∈ active \ {j}) : v (t l) < v (t j) := by
    obtain ⟨hlA, hlj⟩ := Finset.mem_sdiff.mp hl
    obtain ⟨e, he0, he'⟩ := hactive l hlA
    refine lt_of_le_of_ne (hmax l hlA) ?_
    rw [he', he]
    exact hcoset l j (fun h => hlj (Finset.mem_singleton.mpr h)) e d he0 hd
  have ht : ∑ j ∈ active, t j = 0 := by
    calc
      ∑ j ∈ active, t j = ∑ j ∈ J, t j := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro l hl hlA
        have hz (i : ι) (hi : i ∈ I) : c i l = 0 := by
          by_contra hne
          exact hlA (Finset.mem_filter.mpr ⟨hl, i, hi, hne⟩)
        have hzero : ∑ i ∈ I, algebraMap E K (c i l) * (x i : K) = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hz i hi, map_zero, zero_mul]
        change (∑ i ∈ I, algebraMap E K (c i l) * (x i : K)) * y l = 0
        rw [hzero, zero_mul]
      _ = ∑ q ∈ I ×ˢ J, algebraMap E K (c q.1 q.2) * ((x q.1 : K) * y q.2) := by
        rw [Finset.sum_product_right]
        simp only [t, Finset.sum_mul, mul_assoc]
      _ = ∑ q ∈ s, a q • ((x q.1 : K) * y q.2) := by
        rw [← Finset.sum_subset (show s ⊆ I ×ˢ J from fun q hq =>
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩)]
        · apply Finset.sum_congr rfl
          intro q hq
          simp only [c, Prod.eta, ite_eq_left hq, Algebra.smul_def]
        · intro q _ hq
          simp only [c, ite_eq_right hq, map_zero, zero_mul]
      _ = 0 := hsum
  have hv := v.map_sum_eq_of_lt hj hlt
  rw [ht, map_zero, he] at hv
  exact (v.ne_zero_iff.mpr (mul_ne_zero ((map_ne_zero (algebraMap E K)).mpr hd) (hy j))) hv.symm

/-- The fundamental inequality for a finite valued extension, including finiteness of both
invariants. -/
private theorem fundamental_inequality [FiniteDimensional E K] (v : Valuation K Γ₀) :
    let vE := v.comap (algebraMap E K)
    let H := (valueGroupOf vE).subgroupOf (valueGroupOf v)
    letI := (residueMap v (algebraMap E K)).toAlgebra
    Finite (valueGroupOf v ⧸ H) ∧ FiniteDimensional (residueFieldOf vE) (residueFieldOf v) ∧
      H.index * Module.finrank (residueFieldOf vE) (residueFieldOf v) ≤ Module.finrank E K := by
  classical
  let vE := v.comap (algebraMap E K)
  let G := valueGroupOf v
  let H := (valueGroupOf vE).subgroupOf G
  let := (residueMap v (algebraMap E K)).toAlgebra
  change Finite (G ⧸ H) ∧ FiniteDimensional (residueFieldOf vE) (residueFieldOf v) ∧ _
  let B := Module.Basis.ofVectorSpace (residueFieldOf vE) (residueFieldOf v)
  choose x hx using fun i => IsLocalRing.residue_surjective (B i)
  have hy' (j : G ⧸ H) : ∃ y : K, v y = ((j.out : G) : Γ₀ˣ).val :=
    (mem_valueGroupOf_iff v _).mp (j.out : G).property
  choose y hy using hy'
  have hy0 (j : G ⧸ H) : y j ≠ 0 := v.ne_zero_iff.mp ((hy j).trans_ne (Units.ne_zero _))
  have hcoset (j l : G ⧸ H) (hjl : j ≠ l) (a b : E) (ha : a ≠ 0) (hb : b ≠ 0) :
      v (algebraMap E K a * y j) ≠ v (algebraMap E K b * y l) := by
    intro he
    apply hjl
    rw [← Quotient.out_eq j, ← Quotient.out_eq l, QuotientGroup.eq_iff_div_mem]
    change ((j.out : G) : Γ₀ˣ) / ((l.out : G) : Γ₀ˣ) ∈ valueGroupOf vE
    apply (mem_valueGroupOf_iff vE _).mpr
    refine ⟨b / a, ?_⟩
    change v (algebraMap E K (b / a)) = _
    rw [map_div₀, map_div₀, Units.val_div_eq_div_val, ← hy j, ← hy l]
    rw [(div_eq_div_iff (v.ne_zero_iff.mpr ((map_ne_zero (algebraMap E K)).mpr ha))
      (v.ne_zero_iff.mpr (hy0 l)))]
    simpa only [map_mul, mul_comm] using he.symm
  have hx' : LinearIndependent (residueFieldOf vE) (fun i => IsLocalRing.residue _ (x i)) := by
    simpa only [hx] using B.linearIndependent
  have hli := linearIndependent_mul_of_residues v x y hy0 hx' hcoset
  let := hli.finite
  let : Finite (G ⧸ H) := Finite.of_injective (fun j => (Classical.choice B.index_nonempty, j))
    (fun _ _ h => congrArg Prod.snd h)
  let : Finite (Module.Basis.ofVectorSpaceIndex (residueFieldOf vE) (residueFieldOf v)) :=
    Finite.of_injective (fun i => (i, (1 : G ⧸ H))) (fun _ _ h => congrArg Prod.fst h)
  refine ⟨inferInstance, B.finiteDimensional_of_finite, ?_⟩
  let := Fintype.ofFinite (G ⧸ H)
  let := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex (residueFieldOf vE) (residueFieldOf v))
  rw [Module.finrank_eq_card_basis B, Subgroup.index, Nat.card_eq_fintype_card, mul_comm,
    ← Fintype.card_prod]
  exact hli.fintype_card_le_finrank

private theorem isCyclic_of_finiteIndex_valueGroup (v : Valuation K Γ₀)
    (H : Subgroup (valueGroupOf v)) [IsCyclic H] [Finite (valueGroupOf v ⧸ H)] :
    IsCyclic (valueGroupOf v) := by
  have hindex : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  let f := (powMonoidHom H.index).codRestrict H (H.pow_index_mem)
  apply isCyclic_of_injective f
  intro x y he
  apply Subtype.ext
  apply Units.ext
  have hv := congrArg (fun z : H => (((z : valueGroupOf v) : Γ₀ˣ) : Γ₀)) he
  change ((x : Γ₀ˣ) : Γ₀) ^ H.index = ((y : Γ₀ˣ) : Γ₀) ^ H.index at hv
  exact (pow_left_inj₀ zero_le zero_le hindex).mp hv

end ValuedExtension

/-- **After Proposition 5.1: algebraic tuples.** If `b` is algebraic over `ℚ(ϖ)` (in a saturated
`𝕌`), then the residue field `k_F` of `F = VF(𝕊_ϖ⟨b⟩)` is a number field and its value group `Γ_F` is
cyclic (Bourbaki, *Algèbre commutative*, Chapitre VI, §8: `e f ≤ [F₀ : ℚ(ϖ)]`, here proved; and the
henselization `F = ℚ(ϖ, b)^h` does not change `k` and `Γ`, Engler–Prestel). -/
theorem remark_5_1_algebraic (hH : HenselizationInput) {U : Type} [LRV.Structure U]
    [U ⊨ Axioms.ACVF] (hc : CanonicalStructure.IsCanonical (M := U)) (h00 : U ⊨ Axioms.ACVF00)
    {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hsat : SpecialTransformations.Section3.Saturated U κ)
    (ϖ : VFType (M := U)) (hϖ0 : ϖ ≠ 0)
    (hϖ1 : SpecializingHK.PaperI.Section3.ambientValuation ϖ < 1) {n : ℕ}
    (b : Fin n → VFType (M := U)) (halg : ∀ i, IsAlgebraic (ratField ϖ) (b i)) :
    let F := SpecialTransformations.Section3.vfDefinableClosureField
      (insert ϖ.val (Set.range fun i => (b i).val))
    let w := (SpecializingHK.PaperI.Section3.ambientValuation (M := U)).comap F.subtype
    NumberField (IsLocalRing.ResidueField w.valuationSubring) ∧
      IsCyclic (MonoidWithZeroHom.valueGroup w.toMonoidWithZeroHom) := by
  classical
  let K := VFType (M := U)
  let v := SpecializingHK.PaperI.Section3.ambientValuation (M := U)
  let A : Set U := insert ϖ.val (Set.range fun i => (b i).val)
  let F := vfDefinableClosureField A
  let w := v.comap F.subtype
  change NumberField (residueFieldOf w) ∧ IsCyclic (valueGroupOf w)
  let E := ratField ϖ
  let L := IntermediateField.adjoin E (Set.range b)
  let F₀ := L.toSubfield
  let w₀ := v.comap F₀.subtype
  have hclosure : F₀ = Subfield.closure (insert ϖ (Set.range b)) := by
    change (IntermediateField.adjoin E (Set.range b)).toSubfield = _
    rw [IntermediateField.adjoin_toSubfield,
      show Set.range (algebraMap E K) = (E : Set K) from Subtype.range_coe,
      ← Set.singleton_union, Subfield.closure_union, Subfield.closure_union, Subfield.closure_eq]
    rfl
  have hgen (x : K) (hx : x ∈ insert ϖ (Set.range b)) : x.val ∈ A := by
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
  have h₀F : F₀ ≤ F := hclosure ▸ subfieldClosure_le_dclField hgen
  have hϖF₀ : ϖ ∈ F₀ := hclosure ▸ Subfield.subset_closure (Set.mem_insert _ _)
  have hAF (a : U) (ha : a ∈ A) : ∃ x : K, x ∈ F₀ ∧ x.val = a := by
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨i, rfl⟩
    · exact ⟨ϖ, hϖF₀, rfl⟩
    · exact ⟨b i, hclosure ▸ Subfield.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_range_self i)), rfl⟩
  have hA : Cardinal.mk A < κ :=
    (Cardinal.mk_lt_aleph0_iff.mpr ((Set.finite_range _).insert ϖ.val : A.Finite)).trans hκ
  have hin := hH U h00 F₀
  have hmem (x : K) : x ∈ F ↔ x ∈ henselizationFor F₀ := by
    have he : x ∈ F ↔ x.val ∈ definableClosureSubstructure hc A :=
      (definableClosureAt_iff_raw hc A .vf x.val).trans <|
        ⟨fun h => (mem_definableClosure_iff_raw hc A _).mpr h.1,
          fun h => ⟨(mem_definableClosure_iff_raw hc A _).mp h, x.property⟩⟩
    exact he.trans (definableClosure_vf_eq_henselizationFor hc h00 hκ hsat hA hAF
      h₀F hϖF₀ hϖ0 hϖ1 hin x)
  let inclusion := Subfield.inclusion h₀F
  let res : residueFieldOf w₀ →+* residueFieldOf w := residueMap w inclusion
  have hres : Function.Surjective res := by
    apply residueMap_surjective w inclusion
    intro x hx
    obtain ⟨y, hy, huv⟩ := hin.immediate_residue x ((hmem x).mp x.property) hx
    exact ⟨⟨y, hy⟩, huv⟩
  have hvalues : valueGroupOf w₀ = valueGroupOf w := by
    change valueGroupOf (w.comap inclusion) = valueGroupOf w
    apply valueGroupOf_comap_eq
    intro x hx
    have hx' : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨y, hy, huv⟩ := hin.immediate_value x ((hmem x).mp x.property) hx'
    exact ⟨⟨y, hy⟩, huv⟩
  let vE := v.comap E.subtype
  let H := (valueGroupOf vE).subgroupOf (valueGroupOf w₀)
  let : FiniteDimensional E L := by
    apply IntermediateField.finiteDimensional_adjoin (S := Set.range b)
    intro x hx
    obtain ⟨i, hi⟩ := hx
    rw [← hi]
    exact (halg i).isIntegral
  let : Algebra (residueFieldOf vE) (residueFieldOf w₀) :=
    (residueMap w₀ (algebraMap E L)).toAlgebra
  have hineq : Finite (valueGroupOf w₀ ⧸ H) ∧
      FiniteDimensional (residueFieldOf vE) (residueFieldOf w₀) ∧
      H.index * Module.finrank (residueFieldOf vE) (residueFieldOf w₀) ≤ Module.finrank E L :=
    fundamental_inequality (E := E) (K := L) w₀
  obtain ⟨hindex, hresfinite, _⟩ := hineq
  constructor
  · let := NumberField.of_ringEquiv ℚ (residueFieldOf vE) (ratField_residueEquiv ϖ h00 hϖ0 hϖ1)
    let := hresfinite
    let := NumberField.of_module_finite (residueFieldOf vE) (residueFieldOf w₀)
    exact NumberField.of_ringEquiv (residueFieldOf w₀) (residueFieldOf w)
      (RingEquiv.ofBijective res ⟨res.injective, hres⟩)
  · rw [← hvalues]
    let uϖ := Units.mk0 (v ϖ) (v.ne_zero_iff.mpr hϖ0)
    have hEgroup : valueGroupOf vE = Subgroup.zpowers uϖ := by
      ext u
      rw [mem_valueGroupOf_iff, Subgroup.mem_zpowers_iff]
      have he : (∃ x : E, vE x = u.val) ↔ ∃ m : ℤ, v ϖ ^ m = u.val := by
        change _ ↔ u.val ∈ {γ | ∃ m : ℤ, v ϖ ^ m = γ}
        rw [← ratField_ambientValueGroup_eq ϖ h00 hϖ0 hϖ1]
        exact ⟨fun ⟨x, hx⟩ => ⟨x, x.property, v.ne_zero_iff.mp
          (hx.trans_ne (Units.ne_zero u)), hx⟩, fun ⟨x, hx, _, he⟩ => ⟨⟨x, hx⟩, he⟩⟩
      rw [he]
      exact exists_congr fun m => ⟨fun hm => Units.ext (by simpa [uϖ] using hm),
        fun hm => by simpa [uϖ] using congrArg Units.val hm⟩
    have hle : valueGroupOf vE ≤ valueGroupOf w₀ := by
      intro u hu
      obtain ⟨x, hx⟩ := (mem_valueGroupOf_iff vE u).mp hu
      exact (mem_valueGroupOf_iff w₀ u).mpr ⟨algebraMap E L x, hx⟩
    have : IsCyclic (valueGroupOf vE) := by
      rw [hEgroup]
      infer_instance
    let := isCyclic_of_injective (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hle).injective
    let := hindex
    exact isCyclic_of_finiteIndex_valueGroup w₀ H

end SpecializingHK.PaperIII
