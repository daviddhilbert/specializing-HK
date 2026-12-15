import SpecializingHK.PaperIII.Section4.Setting
import SpecializingHK.PaperIII.Section4.FibreDetection
import SpecializingHK.PaperI.Section5.Diamond
import «section 4».RelativeAnnularGenerators

/-!
# Auxiliary lemmas for `Section4.EvZ` (Part 1)

This file establishes two foundational layers for `Section4.EvZ`:

1. **Residue classes (`resClass`) and `ResDef` operations.** Closure properties of `ResDef` and
   computation of `resClass` on the empty set, the point `𝕂^0`, the affine line `𝕂^1`, the
   punctured line `𝕂^×`, disjoint unions, scissors, finite disjoint unions, and Cartesian
   products, together with the telescoping `𝕃`-sum identity in `𝐊_k`.
2. **Laurent setting value group and `K'`-points.** Properties of `rv(t)`, `rv(t)^γ`,
   `1 < v(t)` in `Γ`, the rational-value homomorphism `ratValueAux : ℚ → Γ`, the inclusion
   `K ⊆ K'`, `Γ(K') = ℤ · v(t)`, algebraic closedness of the residue parameter field of `K'`,
   and the existence of `K'`-rational residue points in any nonempty `K`-definable residue set.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open TensorProduct
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section4 DiamondIntegral.Section4.RVMeasuredCharts
open DiamondIntegral.Section4.RVBoundedCharts DiamondIntegral.Section4.FiniteTupleBlocks
open DiamondIntegral.Section5
open SpecializingHK.PaperI.Section2

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
attribute [local instance] reducedLocallyClosedScheme_isReduced
  reducedLocallyClosedInclusion_isImmersion
  schemeReduction_isReduced schemeReductionMap_isClosedImmersion reducedPullback_isReduced

/-! ### Part 1: `ResDef` closure properties and `resClass` algebra -/

section ResDefOps

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Converting a `DefinableOver` subset of `RV_∞^m` to a `DefSet` on `rawRVSpace m`
when the ambient `LRV` structure is canonical. -/
def defSetOfRawRV {S : Set M} (hc : CanonicalStructure.IsCanonical (M := M)) {m : ℕ}
    (U : Set (Fin m → M)) (hU : DefinableOver S (fun _ : Fin m => .rv) U) :
    DefSet (rawRVSpace (M := M) m) S where
  carrier := {t : Fin m → CanonicalRV.RVSort M | rvValues t ∈ U}
  definable := by
    have hraw := ((definableOver_iff_normalized_raw S (fun _ => .rv) U).mp hU).1
    have hprop := ((definableOver_iff_normalized_raw S (fun _ => .rv) U).mp hU).2
    rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical hc] at hraw
    have heq : (rawRVSpace (M := M) m).preimage {t : Fin m → CanonicalRV.RVSort M | rvValues t ∈ U} = U := by
      ext z
      constructor
      · rintro ⟨hz, ht⟩
        change rvValues ((rawRVSpace m).decode ⟨z, hz⟩) ∈ U at ht
        rwa [rvValues_decode ⟨z, hz⟩] at ht
      · intro hz
        have hproper : ∀ i, iRV (z i) := hprop z hz
        let t : Fin m → CanonicalRV.RVSort M := fun i => ⟨z i, hproper i⟩
        refine ⟨⟨t, rfl⟩, ?_⟩
        change rvValues ((rawRVSpace m).decode ⟨rvValues t, ⟨t, rfl⟩⟩) ∈ U
        rw [rvValues_decode]
        exact hz
    change S.Definable LRV ((rawRVSpace (M := M) m).preimage _)
    rw [heq]
    exact hraw

/-- A `DefinableOverBase ⟨S, ∅⟩` RV set is `DefinableOver S`. -/
theorem definableOver_of_baseRV {S : Set M} {m : ℕ} (U : Set (Fin m → M))
    (hU : DefinableOverBase (⟨S, ∅⟩ : Base (M := M)) (fun _ : Fin m => .rv) U) :
    DefinableOver S (fun _ : Fin m => .rv) U := by
  obtain ⟨k, γ, hγ, R, hR⟩ := hU
  have hk0 : IsEmpty (Fin k) := ⟨fun i => False.elim (hγ i)⟩
  apply (definableOver_iff_normalized_raw S (fun _ => .rv) U).mpr
  refine ⟨?_, fun u hu => R.fibre_proper γ u (hR.symm ▸ hu)⟩
  let σ : Fin k ⊕ Fin m → Fin m := Sum.elim (fun i => (hk0.false i).elim) id
  have hRd := R.definable
  have hpre : @Set.Definable M S LRV (CanonicalStructure.normalize (M := M)) (Fin m)
      {z : Fin m → M | z ∘ σ ∈ {w : Fin k ⊕ Fin m → M | (w ∘ Sum.inl, w ∘ Sum.inr) ∈ R.carrier}} := by
    let _ := CanonicalStructure.normalize (M := M)
    exact Set.Definable.preimage_comp σ hRd
  have heq : {z : Fin m → M | z ∘ σ ∈ {w : Fin k ⊕ Fin m → M | (w ∘ Sum.inl, w ∘ Sum.inr) ∈ R.carrier}} = U := by
    ext z
    rw [← hR]
    change (z ∘ σ ∘ Sum.inl, z ∘ σ ∘ Sum.inr) ∈ R.carrier ↔ (rawTuple (representatives γ), z) ∈ R.carrier
    have h1 : z ∘ σ ∘ Sum.inl = rawTuple (representatives γ) := funext fun i => (hk0.false i).elim
    have h2 : z ∘ σ ∘ Sum.inr = z := rfl
    rw [h1, h2]
  rwa [heq] at hpre

/-- Any `DefinableOverBase ⟨S, ∅⟩` RV set yields a `DefSet` on `rawRVSpace m` over `S`. -/
def defSetOfBaseRV {S : Set M} (hc : CanonicalStructure.IsCanonical (M := M)) {m : ℕ}
    (U : Set (Fin m → M)) (hU : DefinableOverBase (⟨S, ∅⟩ : Base (M := M)) (fun _ : Fin m => .rv) U) :
    DefSet (rawRVSpace (M := M) m) S :=
  defSetOfRawRV hc U (definableOver_of_baseRV U hU)

/-- The empty residue set is definable over any parameter set `B`. -/
theorem resDef_empty (B : Set M) (m : ℕ) : ResDef B (∅ : Set (Fin m → Res M)) := by
  refine ⟨⟨∅, ?_⟩, ?_⟩
  · change B.Definable LRV ((rawRVSpace (M := M) m).preimage ∅)
    have h : (rawRVSpace (M := M) m).preimage ∅ = ∅ := by ext z; simp [Space.preimage]
    rw [h]
    exact Set.definable_empty
  · ext x; simp

/-- The full residue space `𝕂^m` is definable over any parameter set `B`. -/
theorem resDef_univ (B : Set M) (m : ℕ) : ResDef B (Set.univ : Set (Fin m → Res M)) := by
  refine ⟨⟨Set.univ, ?_⟩, ?_⟩
  · change B.Definable LRV ((rawRVSpace (M := M) m).preimage Set.univ)
    have h : (rawRVSpace (M := M) m).preimage Set.univ = (rawRVSpace (M := M) m).domain := by
      ext z; simp [Space.preimage]
    rw [h]
    exact (rawRVSpace (M := M) m).domain_definable.mono (Set.empty_subset _)
  · ext x; simp

/-- Intersection of two `B`-definable residue sets is `B`-definable. -/
theorem resDef_inter {B : Set M} {m : ℕ} {Y₁ Y₂ : Set (Fin m → Res M)}
    (h₁ : ResDef B Y₁) (h₂ : ResDef B Y₂) : ResDef B (Y₁ ∩ Y₂) := by
  obtain ⟨A₁, rfl⟩ := h₁
  obtain ⟨A₂, rfl⟩ := h₂
  refine ⟨A₁.inter A₂, ?_⟩
  ext x; rfl

/-- Union of two `B`-definable residue sets is `B`-definable. -/
theorem resDef_union {B : Set M} {m : ℕ} {Y₁ Y₂ : Set (Fin m → Res M)}
    (h₁ : ResDef B Y₁) (h₂ : ResDef B Y₂) : ResDef B (Y₁ ∪ Y₂) := by
  obtain ⟨A₁, rfl⟩ := h₁
  obtain ⟨A₂, rfl⟩ := h₂
  refine ⟨A₁.union A₂, ?_⟩
  ext x; rfl

/-- Set difference of two `B`-definable residue sets is `B`-definable. -/
theorem resDef_sdiff {B : Set M} {m : ℕ} {Y₁ Y₂ : Set (Fin m → Res M)}
    (h₁ : ResDef B Y₁) (h₂ : ResDef B Y₂) : ResDef B (Y₁ \ Y₂) := by
  obtain ⟨A₁, rfl⟩ := h₁
  obtain ⟨A₂, rfl⟩ := h₂
  refine ⟨⟨A₁.carrier \ A₂.carrier, ?_⟩, ?_⟩
  · change B.Definable LRV ((rawRVSpace (M := M) m).preimage (A₁.carrier \ A₂.carrier))
    have h : (rawRVSpace (M := M) m).preimage (A₁.carrier \ A₂.carrier) =
        (rawRVSpace (M := M) m).preimage A₁.carrier \ (rawRVSpace (M := M) m).preimage A₂.carrier := by
      ext z
      simp only [Space.preimage, Set.mem_sdiff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hz, h1, h2⟩; exact ⟨⟨hz, h1⟩, fun ⟨_, hc⟩ => h2 hc⟩
      · rintro ⟨⟨hz, h1⟩, h2⟩; exact ⟨hz, h1, fun hc => h2 ⟨hz, hc⟩⟩
    rw [h]
    exact Set.Definable.sdiff A₁.definable A₂.definable
  · ext x; rfl

/-- Preimage of a `B`-definable residue set under coordinate reindexing is `B`-definable. -/
theorem resDef_preimage_comp {B : Set M} {m m' : ℕ} (σ : Fin m → Fin m')
    {Y : Set (Fin m → Res M)} (hY : ResDef B Y) :
    ResDef B {x : Fin m' → Res M | x ∘ σ ∈ Y} := by
  obtain ⟨A, rfl⟩ := hY
  refine ⟨⟨{t : Fin m' → CanonicalRV.RVSort M | t ∘ σ ∈ A.carrier}, ?_⟩, ?_⟩
  · change B.Definable LRV ((rawRVSpace (M := M) m').preimage _)
    have h : (rawRVSpace (M := M) m').preimage {t : Fin m' → CanonicalRV.RVSort M | t ∘ σ ∈ A.carrier} =
        (rawRVSpace (M := M) m').domain ∩ {z : Fin m' → M | z ∘ σ ∈ (rawRVSpace (M := M) m).preimage A.carrier} := by
      ext z
      simp only [Space.preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hz, ht⟩
        refine ⟨hz, ?_⟩
        have hσ : z ∘ σ ∈ (rawRVSpace (M := M) m).domain := by
          obtain ⟨t, ht'⟩ := hz
          exact ⟨t ∘ σ, by funext i; exact congrFun ht' (σ i)⟩
        refine ⟨hσ, ?_⟩
        have hdec : (rawRVSpace (M := M) m).decode ⟨z ∘ σ, hσ⟩ = ((rawRVSpace (M := M) m').decode ⟨z, hz⟩) ∘ σ := by
          apply rvValues_injective
          rw [rvValues_decode]
          funext i
          exact (congrFun (rvValues_decode ⟨z, hz⟩) (σ i)).symm
        change (rawRVSpace (M := M) m).decode ⟨z ∘ σ, hσ⟩ ∈ A.carrier
        rw [hdec]
        exact ht
      · rintro ⟨hz, hσ, ht⟩
        refine ⟨hz, ?_⟩
        have hdec : (rawRVSpace (M := M) m).decode ⟨z ∘ σ, hσ⟩ = ((rawRVSpace (M := M) m').decode ⟨z, hz⟩) ∘ σ := by
          apply rvValues_injective
          rw [rvValues_decode]
          funext i
          exact (congrFun (rvValues_decode ⟨z, hz⟩) (σ i)).symm
        change ((rawRVSpace (M := M) m').decode ⟨z, hz⟩) ∘ σ ∈ A.carrier
        rw [← hdec]
        exact ht
    rw [h]
    exact Set.Definable.inter ((rawRVSpace (M := M) m').domain_definable.mono (Set.empty_subset _))
      (Set.Definable.preimage_comp σ A.definable)
  · ext x; rfl

/-- The coordinate hyperplane `{x | x i = 0}` is `B`-definable. -/
theorem resDef_coord_eq_zero (B : Set M) (hc : CanonicalStructure.IsCanonical (M := M))
    {m : ℕ} (i : Fin m) : ResDef B {x : Fin m → Res M | x i = 0} := by
  have h0b : DefinableOverBase (⟨B, ∅⟩ : Base (M := M)) (fun _ : Fin 1 => .rv) {z : Fin 1 → M | z 0 = iRVZero} :=
    RVNamedTuples.zero_definable ⟨B, ∅⟩
  have hUb : DefinableOverBase (⟨B, ∅⟩ : Base (M := M)) (fun _ : Fin m => .rv)
      {z : Fin m → M | (∀ j, iRV (z j)) ∧ z i = iRVZero} := by
    convert h0b.preimage_real (fun _ : Fin m => .rv) (fun _ : Fin 1 => i) using 1
    ext z
    simp [sortedUniverse, sortEval, iRV, and_comm]
  refine ⟨defSetOfBaseRV hc _ hUb, ?_⟩
  ext x
  change x i = 0 ↔ (∀ j, iRV (residueRV (x j)).val) ∧ (residueRV (x i)).val = iRVZero
  constructor
  · intro hx
    refine ⟨fun j => (residueRV (x j)).property, ?_⟩
    rw [hx, residueRV_zero, RVOperations.zero_val]
  · rintro ⟨_, hx⟩
    exact (residueRV_eq_zero (x i)).mp (Subtype.ext (hx.trans RVOperations.zero_val.symm))

/-- The punctured coordinate locus `{x | x i ≠ 0}` is `B`-definable. -/
theorem resDef_coord_ne_zero (B : Set M) (hc : CanonicalStructure.IsCanonical (M := M))
    {m : ℕ} (i : Fin m) : ResDef B {x : Fin m → Res M | x i ≠ 0} := by
  have h := resDef_sdiff (resDef_univ B m) (resDef_coord_eq_zero B hc i)
  convert h using 1
  ext x
  simp

/-- A `ResDef` set over `B` whose `RV` image is given by `residueScale s` for `s_i ∈ B`
is `ResDef` over `B`. -/
theorem resDef_of_scale {B : LRV.Substructure M} (hc : CanonicalStructure.IsCanonical (M := M))
    {m : ℕ} (s : Fin m → CanonicalRV.RVSort M) (hs : ∀ i, (s i).val ∈ B)
    (U : Set (Fin m → M)) (hU : DefinableOverBase (⟨(B : Set M), ∅⟩ : Base (M := M)) (fun _ : Fin m => .rv) U) :
    ResDef (B : Set M) {x : Fin m → Res M | (fun i => (s i * residueRV (x i)).val) ∈ U} := by
  let A := defSetOfBaseRV hc U hU
  have hpre : (B : Set M).Definable LRV
      {z : Fin m → M | z ∈ (rawRVSpace (M := M) m).domain ∧
        (fun i => iRVMul (s i).val (z i)) ∈ U} := by
    have hdom := (rawRVSpace (M := M) m).domain_definable.mono (Set.empty_subset (B : Set M))
    have hUdef : (B : Set M).Definable LRV U := by
      have heq : (rawRVSpace (M := M) m).preimage A.carrier = U := by
        ext z
        constructor
        · rintro ⟨hz, ht⟩
          change rvValues ((rawRVSpace m).decode ⟨z, hz⟩) ∈ U at ht
          rwa [rvValues_decode ⟨z, hz⟩] at ht
        · intro hz
          have hproper : ∀ i, iRV (z i) := hU.proper z hz
          let t : Fin m → CanonicalRV.RVSort M := fun i => ⟨z i, hproper i⟩
          refine ⟨⟨t, rfl⟩, ?_⟩
          change rvValues ((rawRVSpace m).decode ⟨rvValues t, ⟨t, rfl⟩⟩) ∈ U
          rw [rvValues_decode]
          exact hz
      rw [← heq]
      exact A.definable
    have hmap : Set.DefinableMap LRV (B : Set M) (fun z : Fin m → M => fun i => iRVMul (s i).val (z i)) := by
      intro i
      have hci : (B : Set M).DefinableFun LRV (fun _ : Fin m → M => (s i).val) :=
        LRV.definableFun_const (Fin m) (hs i)
      have hzi : (B : Set M).DefinableFun LRV (fun z : Fin m → M => z i) :=
        Set.DefinableFun.proj LRV
      have hpair : ∀ j : Fin 2, (B : Set M).DefinableFun LRV
          (fun z : Fin m → M => ![(s i).val, z i] j) := fun j =>
        Fin.cases hci (fun j' => Fin.cases hzi (fun k => k.elim0) j') j
      exact (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (L := LRV) Fn.rvMul)).comp hpair
    exact hdom.inter (hUdef.preimage_map hmap)
  refine ⟨⟨{t : Fin m → CanonicalRV.RVSort M | (fun i => (s i * t i).val) ∈ U}, ?_⟩, ?_⟩
  · change (B : Set M).Definable LRV ((rawRVSpace (M := M) m).preimage _)
    have heq : (rawRVSpace (M := M) m).preimage
        {t : Fin m → CanonicalRV.RVSort M | (fun i => (s i * t i).val) ∈ U} =
        {z : Fin m → M | z ∈ (rawRVSpace (M := M) m).domain ∧
          (fun i => iRVMul (s i).val (z i)) ∈ U} := by
      ext z
      simp only [Space.preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hz, ht⟩
        refine ⟨hz, ?_⟩
        have hdec : rvValues ((rawRVSpace m).decode ⟨z, hz⟩) = z := rvValues_decode ⟨z, hz⟩
        have hm : (fun i => iRVMul (s i).val (z i)) =
            (fun i => (s i * (rawRVSpace m).decode ⟨z, hz⟩ i).val) := by
          funext i
          rw [RVOperations.mul_val]
          exact congrArg (iRVMul (s i).val) (congrFun hdec i).symm
        rwa [hm]
      · rintro ⟨hz, ht⟩
        refine ⟨hz, ?_⟩
        have hdec : rvValues ((rawRVSpace m).decode ⟨z, hz⟩) = z := rvValues_decode ⟨z, hz⟩
        have hm : (fun i => (s i * (rawRVSpace m).decode ⟨z, hz⟩ i).val) =
            (fun i => iRVMul (s i).val (z i)) := by
          funext i
          rw [RVOperations.mul_val]
          exact congrArg (iRVMul (s i).val) (congrFun hdec i)
        change (fun i => (s i * (rawRVSpace m).decode ⟨z, hz⟩ i).val) ∈ U
        rwa [hm]
    rw [heq]
    exact hpre
  · ext x; rfl

end ResDefOps

/-! ### Part 2: `resClass` algebra and `KVarPt` identities -/

section ResClassAlgebra

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
variable {k : Type} [Field k] [CharZero k] [Algebra k (Res M)]
variable (B : LRV.Substructure M)
  (hB : (residueParameterField B : Set (Res M)) = Set.range (algebraMap k (Res M)))

/-- `resClass` equals the `defClass` of `ptDefOver`. -/
theorem resClass_eq_defClass {m : ℕ} (Y : Set (Fin m → Res M)) (hY : ResDef (B : Set M) Y) :
    have : CharZero (Res M) := res_charZero h00
    resClass hc h00 B hB Y hY =
      defClass (ptDefOver (k := k) (𝕂 := Res M) Y (resDef_kdef hc B hB hY)) := by
  have : CharZero (Res M) := res_charZero h00
  have hZ := (Classical.choose_spec (lemma_4_1_1 hc h00 B hB Y hY).2).1.2
  exact (defClass_ptDefOver (k := k) (𝕂 := Res M) (resDef_kdef hc B hB hY) _ _ hZ).symm

/-- `resClass` depends only on the underlying set. -/
theorem resClass_congr {m : ℕ} {Y Y' : Set (Fin m → Res M)} (h : Y = Y')
    (hY : ResDef (B : Set M) Y) (hY' : ResDef (B : Set M) Y') :
    resClass hc h00 B hB Y hY = resClass hc h00 B hB Y' hY' := by
  subst h
  rfl

/-- `resSet` of a residue set cut out by a constructible set `Z` has carrier `Z`. -/
theorem resSet_carrier_eq {m : ℕ} (Y : Set (Fin m → Res M)) (hY : ResDef (B : Set M) Y)
    (Z : Set (Aff k m)) (hZc : IsConstructible Z)
    (hZ : ∀ x : Fin m → Res M, x ∈ Y ↔ tuplePoint (k := k) x ∈ Z) :
    (resSet hc h00 B hB Y hY).carrier = Z :=
  (Classical.choose_spec (lemma_4_1_1 hc h00 B hB Y hY).2).2 Z ⟨hZc, hZ⟩ |>.symm

omit [CharZero k] in
private theorem consSet_eq_of_carrier {m : ℕ} {Z₁ Z₂ : Set (Aff k m)}
    {h₁ : IsConstructible Z₁} {h₂ : IsConstructible Z₂} (heq : Z₁ = Z₂) :
    (⟨m, Z₁, h₁⟩ : ConsSet k) = ⟨m, Z₂, h₂⟩ := by
  subst heq
  rfl

omit [CharZero k] in
private theorem push_id_eq {D : ConsSet k} {e : Bool} (x : K0 D e) :
    K0.push (ConsSet.Hom.id D) x = x := by
  induction x using K0.induction_on with
  | zero => exact map_zero _
  | add a b ha hb => rw [map_add, ha, hb]
  | neg a ha => rw [map_neg, ha]
  | cls Y =>
    rw [K0.push_cls]
    apply K0.cls_iso
    exact ⟨CategoryTheory.Iso.refl _, by change 𝟙 _ ≫ Y.1.map = Y.1.map ≫ 𝟙 _; simp, rfl⟩

omit [CharZero k] in
private theorem isConstructible_univ_aff (m : ℕ) : IsConstructible (Set.univ : Set (Aff k m)) := by
  rw [← isConstructible_compl, Set.compl_univ]
  exact IsConstructible.empty

/-- The class of the empty residue set is `0`. -/
theorem resClass_empty (m : ℕ) (h : ResDef (B : Set M) (∅ : Set (Fin m → Res M))) :
    resClass hc h00 B hB (∅ : Set (Fin m → Res M)) h = 0 := by
  have hempty : (resSet hc h00 B hB (∅ : Set (Fin m → Res M)) h).carrier = ∅ :=
    resSet_carrier_eq hc h00 B hB ∅ h ∅ IsConstructible.empty (fun _ => by simp)
  unfold resClass K0.consClass
  change K0.push (resSet hc h00 B hB ∅ h).toPt (∑ i, K0.cls ((resSet hc h00 B hB ∅ h).pieceAdm false i)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [K0.push_cls]
  apply K0.cls_empty
  refine ⟨fun z => ?_⟩
  have hz := (resSet hc h00 B hB ∅ h).partition_subset i
    ((reducedLocallyClosedInclusion_range _ _).subset (Set.mem_range_self z))
  rw [hempty] at hz
  exact hz

/-- The class of `𝕂^0 = {pt}` is `1` in `K_0(Var_k)`. -/
theorem resClass_univ_zero (h : ResDef (B : Set M) (Set.univ : Set (Fin 0 → Res M))) :
    resClass hc h00 B hB (Set.univ : Set (Fin 0 → Res M)) h = 1 := by
  have huniv : resSet hc h00 B hB (Set.univ : Set (Fin 0 → Res M)) h = ConsSet.pt k := by
    have hc' : (resSet hc h00 B hB (Set.univ : Set (Fin 0 → Res M)) h).carrier = Set.univ :=
      resSet_carrier_eq hc h00 B hB Set.univ h Set.univ (isConstructible_univ_aff (k := k) 0)
        (fun _ => by simp)
    exact consSet_eq_of_carrier hc'
  unfold resClass
  rw [huniv]
  change K0.push (ConsSet.pt k).toPt 1 = 1
  have h1 : (ConsSet.pt k).toPt = ConsSet.Hom.id (ConsSet.pt k) := by
    have hhom : (ConsSet.pt k).toPt.hom = 𝟙 (Aff k 0) := IsIso.hom_inv_id (affStr k 0)
    cases ht : (ConsSet.pt k).toPt with
    | mk hom over' mapsTo =>
      have : hom = 𝟙 (Aff k 0) := by
        have := congrArg ConsSet.Hom.hom ht
        exact this.symm.trans hhom
      subst this
      rfl
  rw [h1, push_id_eq]

/-- The class of the affine line `𝕂^1` is `𝕃 = K0.L (ConsSet.pt k) false`. -/
theorem resClass_univ_one (h : ResDef (B : Set M) (Set.univ : Set (Fin 1 → Res M))) :
    resClass hc h00 B hB (Set.univ : Set (Fin 1 → Res M)) h = K0.L (ConsSet.pt k) false := by
  let U1 : ConsSet k := ConsSet.univ k 1
  have hU1 : resSet hc h00 B hB (Set.univ : Set (Fin 1 → Res M)) h = U1 := by
    have hc' : (resSet hc h00 B hB (Set.univ : Set (Fin 1 → Res M)) h).carrier = Set.univ :=
      resSet_carrier_eq hc h00 B hB Set.univ h Set.univ (isConstructible_univ_aff (k := k) 1)
        (fun _ => by simp)
    exact consSet_eq_of_carrier hc'
  unfold resClass
  rw [hU1]
  have hloc1 : IsLocallyClosed (Set.univ : Set (Aff k 1)) := isOpen_univ.isLocallyClosed
  have hloc0 : IsLocallyClosed (Set.univ : Set (Aff k 0)) := isOpen_univ.isLocallyClosed
  let P1 : U1.Partition :=
    ⟨Unit, fun _ => Set.univ, fun _ => hloc1, fun _ => ⟨fun _ => ⟨(), trivial, fun _ _ => rfl⟩, fun _ => trivial⟩⟩
  let P0 : (ConsSet.pt k).Partition :=
    ⟨Unit, fun _ => Set.univ, fun _ => hloc0, fun _ => ⟨fun _ => ⟨(), trivial, fun _ _ => rfl⟩, fun _ => trivial⟩⟩
  let A0 : Adm (ConsSet.pt k) false :=
    ⟨(ConsSet.pt k).pieceVar Set.univ hloc0 (fun _ _ => trivial), Or.inr rfl⟩
  have h1 : (1 : K0Var (ConsSet.pt k)) = K0.cls A0 := by
    rw [K0.one_eq_partition P0 (fun _ _ _ => trivial), Fintype.sum_unique]
  have hL : K0.L (ConsSet.pt k) false =
      K0.cls (⟨A0.1.timesLine0, RelVar.timesLine0_admissible A0.1 A0.2⟩ : Adm (ConsSet.pt k) false) := by
    calc K0.L (ConsSet.pt k) false
        = K0.L (ConsSet.pt k) false * 1 := (mul_one _).symm
      _ = K0.L (ConsSet.pt k) false * K0.cls A0 := by rw [h1]
      _ = _ := K0.L_mul_cls A0
  rw [hL, K0.consClass, K0.one_eq_partition P1 (fun _ _ _ => trivial), Fintype.sum_unique, K0.push_cls]
  let V0 : Variety k := A0.1.Y
  let V1 : Variety k := (U1.pieceVar Set.univ hloc1 (fun _ _ => trivial)).Y
  let ι0 : V0.X ⟶ Aff k 0 := reducedLocallyClosedInclusion Set.univ hloc0
  let ι1 : V1.X ⟶ Aff k 1 := reducedLocallyClosedInclusion Set.univ hloc1
  let e1 : reducedPullback V0.str (affStr k 1) ⟶ Aff k 1 :=
    timesLineToAff V0 ι0 rfl ≫ (Scheme.Spec.mapIso
      ((MvPolynomial.renameEquiv k (finCongr (Nat.zero_add 1))).symm.toRingEquiv.toCommRingCatIso.op)).hom
  have : IsImmersion (timesLineToAff V0 ι0 rfl) := timesLineToAff_isImmersion V0 ι0 rfl
  have : IsImmersion e1 := inferInstance
  have hι0_range : Set.range ι0 = Set.univ := reducedLocallyClosedInclusion_range Set.univ hloc0
  have hι1_range : Set.range ι1 = Set.univ := reducedLocallyClosedInclusion_range Set.univ hloc1
  have he1_range : Set.range e1 = Set.univ := by
    have h1' := timesLineToAff_range V0 ι0 rfl
    rw [hι0_range, Set.preimage_univ] at h1'
    change Set.range (timesLineToAff V0 ι0 rfl ≫ _) = Set.univ
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, h1', Set.image_univ]
    exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
      (Scheme.Spec.mapIso
        ((MvPolynomial.renameEquiv k (finCongr (Nat.zero_add 1))).symm.toRingEquiv.toCommRingCatIso.op)))).surjective.range_eq
  have he_range : Set.range ι1 = Set.range e1 := by
    rw [hι1_range, he1_range]
  let eiso : V1.X ≅ reducedPullback V0.str (affStr k 1) :=
    reducedImmersionIso ι1 e1 he_range
  apply K0.cls_iso
  refine RelVar.Iso.mk eiso ?_ ?_
  · have : IsIso (affStr k (ConsSet.pt k).dim) := inferInstanceAs (IsIso (affStr k 0))
    apply (cancel_mono (affStr k (ConsSet.pt k).dim)).mp
    have hfac : eiso.hom ≫ e1 = ι1 := reducedImmersionIso_fac ι1 e1 he_range
    have he1_over : e1 ≫ affStr k 1 = reducedPullbackFst V0.str (affStr k 1) ≫ V0.str := by
      dsimp only [e1]
      have hren : (Scheme.Spec.mapIso
          ((MvPolynomial.renameEquiv k (finCongr (Nat.zero_add 1))).symm.toRingEquiv.toCommRingCatIso.op)).hom ≫
          affStr k 1 = affStr k (0 + 1) := by
        change Spec.map (MvPolynomial.renameEquiv k (finCongr (Nat.zero_add 1))).symm.toRingEquiv.toCommRingCatIso.hom ≫
            Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))) =
          Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin (0 + 1)) k)))
        rw [← Spec.map_comp]
        congr 1
        exact CommRingCat.hom_ext (RingHom.ext fun c => by simp)
      rw [Category.assoc, hren]
      exact timesLineToAff_over V0 ι0 rfl
    calc (eiso.hom ≫ (reducedPullbackFst V0.str (affStr k 1) ≫ ι0)) ≫ affStr k 0
        = eiso.hom ≫ (reducedPullbackFst V0.str (affStr k 1) ≫ V0.str) := by
            rw [Category.assoc, Category.assoc]; rfl
      _ = eiso.hom ≫ (e1 ≫ affStr k 1) := by rw [← he1_over]
      _ = (eiso.hom ≫ e1) ≫ affStr k 1 := by rw [← Category.assoc]
      _ = ι1 ≫ affStr k 1 := by rw [hfac]
      _ = ι1 ≫ (U1.toPt.hom ≫ affStr k 0) := by
            have htoPt : U1.toPt.hom ≫ affStr k 0 = affStr k 1 := U1.toPt.over
            rw [htoPt]
      _ = (ι1 ≫ U1.toPt.hom) ≫ affStr k 0 := by rw [← Category.assoc]
  · change (eiso.hom.appTop).hom (((reducedPullbackFst V0.str (affStr k 1)).appTop).hom 0) = 0
    simp

/-- Additivity of `resClass` on disjoint unions. -/
theorem resClass_union_disjoint {m : ℕ} {Y₁ Y₂ : Set (Fin m → Res M)}
    (hdisj : Disjoint Y₁ Y₂) (h₁ : ResDef (B : Set M) Y₁) (h₂ : ResDef (B : Set M) Y₂) :
    resClass hc h00 B hB (Y₁ ∪ Y₂) (resDef_union h₁ h₂) =
      resClass hc h00 B hB Y₁ h₁ + resClass hc h00 B hB Y₂ h₂ := by
  classical
  have : CharZero (Res M) := res_charZero h00
  rw [resClass_eq_defClass hc h00 B hB _ (resDef_union h₁ h₂),
    resClass_eq_defClass hc h00 B hB _ h₁,
    resClass_eq_defClass hc h00 B hB _ h₂, ← defClass_add]
  let A₁ := ptDefOver (k := k) (𝕂 := Res M) Y₁ (resDef_kdef hc B hB h₁)
  let A₂ := ptDefOver (k := k) (𝕂 := Res M) Y₂ (resDef_kdef hc B hB h₂)
  let A₁₂ := ptDefOver (k := k) (𝕂 := Res M) (Y₁ ∪ Y₂) (resDef_kdef hc B hB (resDef_union h₁ h₂))
  let e0 : Fin (0 + m) ≃ Fin m := finCongr (Nat.zero_add m)
  let eA : Fin (0 + (max m m + 1)) ≃ Fin (m + 1) :=
    finCongr (by rw [Nat.zero_add, max_self])
  have hmem_add (v : Fin (0 + (max m m + 1)) → Res M) :
      v ∈ (A₁.add A₂).carrier ↔
        (v (eA.symm (Fin.last m)) = 0 ∧ v ∘ (fun i : Fin m => eA.symm i.castSucc) ∈ Y₁) ∨
        (v (eA.symm (Fin.last m)) = 1 ∧ v ∘ (fun i : Fin m => eA.symm i.castSucc) ∈ Y₂) := by
    have hlast : eA.symm (Fin.last m) = Fin.last (0 + max m m) := by
      apply Fin.ext; simp [eA]
    have hcs (i : Fin m) : eA.symm i.castSucc = ⟨(e0.symm i).1, by
        have := (e0.symm i).isLt; omega⟩ := by
      apply Fin.ext; simp [eA, e0]
    have hvac : ∀ j : Fin (0 + (max m m + 1)), 0 + m ≤ j.1 → j.1 < 0 + max m m → False := by
      intro j h1 h2; omega
    have heq1 : (fun i : Fin (0 + m) => v ⟨i.1, by omega⟩) ∘ e0.symm =
        v ∘ (fun i : Fin m => eA.symm i.castSucc) := by
      funext i; simp only [Function.comp_apply, hcs]
    change (v (Fin.last (0 + max m m)) = 0 ∧
        (fun i : Fin (0 + m) => v ⟨i.1, by omega⟩) ∘ e0.symm ∈ Y₁ ∧
        ∀ j : Fin (0 + (max m m + 1)), 0 + m ≤ j.1 → j.1 < 0 + max m m → v j = 0) ∨
      (v (Fin.last (0 + max m m)) = 1 ∧
        (fun i : Fin (0 + m) => v ⟨i.1, by omega⟩) ∘ e0.symm ∈ Y₂ ∧
        ∀ j : Fin (0 + (max m m + 1)), 0 + m ≤ j.1 → j.1 < 0 + max m m → v j = 0) ↔ _
    rw [hlast, heq1]
    constructor
    · rintro (⟨h0, hY1, _⟩ | ⟨h1, hY2, _⟩)
      · exact Or.inl ⟨h0, hY1⟩
      · exact Or.inr ⟨h1, hY2⟩
    · rintro (⟨h0, hY1⟩ | ⟨h1, hY2⟩)
      · exact Or.inl ⟨h0, hY1, fun j hj1 hj2 => (hvac j hj1 hj2).elim⟩
      · exact Or.inr ⟨h1, hY2, fun j hj1 hj2 => (hvac j hj1 hj2).elim⟩
  let toFun_raw (v : Fin (0 + m) → Res M) : Fin (0 + (max m m + 1)) → Res M :=
    fun j => Fin.lastCases (if v ∘ e0.symm ∈ Y₁ then (0 : Res M) else 1)
      (fun i => v (e0.symm i)) (eA j)
  let toF : A₁₂.carrier → (A₁.add A₂).carrier := fun a =>
    ⟨toFun_raw a.1, by
      rw [hmem_add]
      have hinit : toFun_raw a.1 ∘ (fun i : Fin m => eA.symm i.castSucc) = a.1 ∘ e0.symm := by
        funext i; simp [toFun_raw]
      have hlast : toFun_raw a.1 (eA.symm (Fin.last m)) =
          if a.1 ∘ e0.symm ∈ Y₁ then (0 : Res M) else 1 := by
        simp [toFun_raw]
      have ha : a.1 ∘ e0.symm ∈ Y₁ ∪ Y₂ := a.2
      rcases ha with ha1 | ha2
      · left; exact ⟨by rw [hlast, ite_eq_left ha1], by rw [hinit]; exact ha1⟩
      · right
        have hnot1 : a.1 ∘ e0.symm ∉ Y₁ := Set.disjoint_right.mp hdisj ha2
        exact ⟨by rw [hlast, ite_eq_right hnot1], by rw [hinit]; exact ha2⟩⟩
  let invF : (A₁.add A₂).carrier → A₁₂.carrier := fun b =>
    ⟨(b.1 ∘ (fun i : Fin m => eA.symm i.castSucc)) ∘ e0, by
      have hb := (hmem_add b.1).mp b.2
      change ((b.1 ∘ (fun i : Fin m => eA.symm i.castSucc)) ∘ e0) ∘ e0.symm ∈ Y₁ ∪ Y₂
      rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      exact hb.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)⟩
  have hleft : Function.LeftInverse invF toF := fun a => by
    apply Subtype.ext; funext j
    simp [invF, toF, toFun_raw]
  have hright : Function.RightInverse invF toF := fun b => by
    apply Subtype.ext; funext j
    have hb := (hmem_add b.1).mp b.2
    have hcomp : ((b.1 ∘ (fun i : Fin m => eA.symm i.castSucc)) ∘ e0) ∘ e0.symm =
        b.1 ∘ (fun i : Fin m => eA.symm i.castSucc) := by
      rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    have hj : j = eA.symm (eA j) := (eA.symm_apply_apply j).symm
    change Fin.lastCases _ _ (eA j) = b.1 j
    rw [hj]
    refine Fin.lastCases ?_ (fun i => ?_) (eA j)
    · rw [Fin.lastCases_last]
      change (if ((b.1 ∘ fun i => eA.symm i.castSucc) ∘ e0) ∘ e0.symm ∈ Y₁ then (0 : Res M) else 1) = _
      rw [hcomp]
      rcases hb with ⟨h0, h1⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1, h0]
      · rw [ite_eq_right (Set.disjoint_right.mp hdisj h2), h1]
    · rw [Fin.lastCases_castSucc]
      change b.1 (eA.symm (e0 (e0.symm i)).castSucc) = b.1 (eA.symm i.castSucc)
      simp
  apply defClass_iso
  refine ⟨⟨toF, invF, hleft, hright⟩, ?_, fun _ i => i.elim0, fun a => by
    exact (A₁.add A₂).phase_zero rfl _ (toF a).2⟩
  let N1 := 0 + m
  let N2 := 0 + (max m m + 1)
  let π1 : Fin N1 → Fin (N1 + N2) := Fin.castAdd N2
  let π2 : Fin N2 → Fin (N1 + N2) := Fin.natAdd N1
  have hdef_eq : ∀ i : Fin m, KDef k {w : Fin (N1 + N2) → Res M |
      w (π2 (eA.symm i.castSucc)) = w (π1 (e0.symm i))} := fun i =>
    Set.DefinableFun.ofPred_eq (Set.DefinableFun.proj Language.ring) (Set.DefinableFun.proj Language.ring)
  have hdef_all : KDef k {w : Fin (N1 + N2) → Res M |
      ∀ i : Fin m, w (π2 (eA.symm i.castSucc)) = w (π1 (e0.symm i))} := by
    change (Set.range (algebraMap k (Res M))).Definable Language.ring _
    rw [Set.ofPred_forall]
    exact Set.definable_iInter_of_finite hdef_eq
  have hdef1 : KDef k {w : Fin (N1 + N2) → Res M |
      w ∘ π1 ∈ A₁.carrier ∧ w (π2 (eA.symm (Fin.last m))) = 0} :=
    (A₁.definable.preimage_comp π1).inter
      (Set.DefinableFun.ofPred_eq_const (Set.DefinableFun.proj Language.ring) ⟨0, map_zero _⟩)
  have hdef2 : KDef k {w : Fin (N1 + N2) → Res M |
      w ∘ π1 ∈ A₂.carrier ∧ w (π2 (eA.symm (Fin.last m))) = 1} :=
    (A₂.definable.preimage_comp π1).inter
      (Set.DefinableFun.ofPred_eq_const (Set.DefinableFun.proj Language.ring) ⟨1, map_one _⟩)
  have hcomb : KDef k ({w : Fin (N1 + N2) → Res M |
      ∀ i : Fin m, w (π2 (eA.symm i.castSucc)) = w (π1 (e0.symm i))} ∩
      ({w | w ∘ π1 ∈ A₁.carrier ∧ w (π2 (eA.symm (Fin.last m))) = 0} ∪
       {w | w ∘ π1 ∈ A₂.carrier ∧ w (π2 (eA.symm (Fin.last m))) = 1})) :=
    hdef_all.inter (hdef1.union hdef2)
  change KDef k {w : Fin (N1 + N2) → Res M | ∃ a : A₁₂.carrier, w = Fin.append a.1 (toF a).1}
  convert hcomb using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
  constructor
  · rintro ⟨a, rfl⟩
    let a₁ : Fin N1 → Res M := a.1
    let a₂ : Fin N2 → Res M := (toF a).1
    have hπ1 : Fin.append a₁ a₂ ∘ π1 = a₁ := by funext i; exact Fin.append_left a₁ a₂ i
    refine ⟨fun i => ?_, ?_⟩
    · change Fin.append a₁ a₂ (Fin.natAdd N1 (eA.symm i.castSucc)) =
        Fin.append a₁ a₂ (Fin.castAdd N2 (e0.symm i))
      rw [Fin.append_right, Fin.append_left]
      simp only [a₂, a₁, toF, toFun_raw, Equiv.apply_symm_apply, Fin.lastCases_castSucc]
    · have ha : a₁ ∘ e0.symm ∈ Y₁ ∪ Y₂ := a.2
      rcases ha with ha1 | ha2
      · left
        refine ⟨by change Fin.append a₁ a₂ ∘ π1 ∈ A₁.carrier; rw [hπ1]; exact ha1, ?_⟩
        change Fin.append a₁ a₂ (Fin.natAdd N1 (eA.symm (Fin.last m))) = 0
        rw [Fin.append_right]
        simp only [a₂, toF, toFun_raw, Equiv.apply_symm_apply, Fin.lastCases_last]
        exact ite_eq_left ha1
      · right
        have hnot1 : a₁ ∘ e0.symm ∉ Y₁ := Set.disjoint_right.mp hdisj ha2
        refine ⟨by change Fin.append a₁ a₂ ∘ π1 ∈ A₂.carrier; rw [hπ1]; exact ha2, ?_⟩
        change Fin.append a₁ a₂ (Fin.natAdd N1 (eA.symm (Fin.last m))) = 1
        rw [Fin.append_right]
        simp only [a₂, toF, toFun_raw, Equiv.apply_symm_apply, Fin.lastCases_last]
        exact ite_eq_right hnot1
  · rintro ⟨hall, ⟨h1, h0⟩ | ⟨h2, h1⟩⟩
    · have ha : w ∘ π1 ∈ A₁₂.carrier := Or.inl h1
      refine ⟨⟨w ∘ π1, ha⟩, ?_⟩
      funext r
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · change w (Fin.castAdd N2 i) =
          Fin.append (w ∘ π1) (toFun_raw (w ∘ π1)) (Fin.castAdd N2 i)
        rw [Fin.append_left]
        rfl
      · change w (Fin.natAdd N1 j) =
          Fin.append (w ∘ π1) (toFun_raw (w ∘ π1)) (Fin.natAdd N1 j)
        rw [Fin.append_right]
        have hj : j = eA.symm (eA j) := (eA.symm_apply_apply j).symm
        rw [hj]
        refine Fin.lastCases ?_ (fun i => ?_) (eA j)
        · simp only [toFun_raw, Equiv.apply_symm_apply, Fin.lastCases_last]
          have h1' : (w ∘ π1) ∘ e0.symm ∈ Y₁ := h1
          rw [ite_eq_left h1']
          exact h0
        · simp only [toFun_raw, Equiv.apply_symm_apply, Fin.lastCases_castSucc]
          exact hall i
    · have ha : w ∘ π1 ∈ A₁₂.carrier := Or.inr h2
      have hnot1 : (w ∘ π1) ∘ e0.symm ∉ Y₁ := Set.disjoint_right.mp hdisj h2
      refine ⟨⟨w ∘ π1, ha⟩, ?_⟩
      funext r
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · change w (Fin.castAdd N2 i) =
          Fin.append (w ∘ π1) (toFun_raw (w ∘ π1)) (Fin.castAdd N2 i)
        rw [Fin.append_left]
        rfl
      · change w (Fin.natAdd N1 j) =
          Fin.append (w ∘ π1) (toFun_raw (w ∘ π1)) (Fin.natAdd N1 j)
        rw [Fin.append_right]
        have hj : j = eA.symm (eA j) := (eA.symm_apply_apply j).symm
        rw [hj]
        refine Fin.lastCases ?_ (fun i => ?_) (eA j)
        · simp only [toFun_raw, Equiv.apply_symm_apply, Fin.lastCases_last]
          rw [ite_eq_right hnot1]
          exact h1
        · simp only [toFun_raw, Equiv.apply_symm_apply, Fin.lastCases_castSucc]
          exact hall i

/-- The class of the punctured affine line `𝕂^×` is `𝕃 - 1`. -/
theorem resClass_units (h : ResDef (B : Set M) {x : Fin 1 → Res M | x 0 ≠ 0}) :
    resClass hc h00 B hB {x : Fin 1 → Res M | x 0 ≠ 0} h = K0.L (ConsSet.pt k) false - 1 := by
  have h0def : ResDef (B : Set M) {x : Fin 1 → Res M | x 0 = 0} :=
    resDef_coord_eq_zero (B : Set M) hc (0 : Fin 1)
  have huniv_eq : ({x : Fin 1 → Res M | x 0 ≠ 0} ∪ {x : Fin 1 → Res M | x 0 = 0}) = Set.univ := by
    ext x; simp [em']
  have hdisj : Disjoint {x : Fin 1 → Res M | x 0 ≠ 0} {x : Fin 1 → Res M | x 0 = 0} :=
    Set.disjoint_left.mpr fun _ hne heq => hne heq
  have h0_one : resClass hc h00 B hB {x : Fin 1 → Res M | x 0 = 0} h0def = 1 := by
    rw [← resClass_univ_zero hc h00 B hB (resDef_univ (B : Set M) 0)]
    let e : ({x : Fin 1 → Res M | x 0 = 0} : Set (Fin 1 → Res M)) ≃
        (Set.univ : Set (Fin 0 → Res M)) :=
      { toFun := fun _ => ⟨Fin.elim0, trivial⟩
        invFun := fun _ => ⟨fun _ => 0, rfl⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext (funext fun i => by fin_cases i; exact hx.symm)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (Subsingleton.elim _ _) }
    apply lemma_4_1_2 hc h00 B hB _ h0def _ (resDef_univ (B : Set M) 0) e
    have hgraph : {w : Fin (1 + 0) → Res M | ∃ y : {x : Fin 1 → Res M | x 0 = 0},
        w = Fin.append y.1 (e y).1} = {w : Fin (1 + 0) → Res M | w 0 = 0} := by
      ext w
      constructor
      · rintro ⟨⟨y, hy⟩, rfl⟩; exact hy
      · intro hw
        refine ⟨⟨fun i => w i, hw⟩, ?_⟩
        funext r
        refine Fin.addCases (fun i => ?_) (fun j => j.elim0) r
        rw [Fin.append_left]
        rfl
    rw [hgraph]
    exact resDef_coord_eq_zero (B : Set M) hc (0 : Fin (1 + 0))
  have hsum := resClass_union_disjoint hc h00 B hB hdisj h h0def
  rw [resClass_congr hc h00 B hB huniv_eq (resDef_union h h0def) (resDef_univ (B : Set M) 1),
    resClass_univ_one hc h00 B hB, h0_one] at hsum
  exact eq_sub_of_add_eq hsum.symm

/-- Scissors identity for `resClass`: `[Y₁ ∪ Y₂] + [Y₁ ∩ Y₂] = [Y₁] + [Y₂]`. -/
theorem resClass_scissor {m : ℕ} {Y₁ Y₂ : Set (Fin m → Res M)}
    (h₁ : ResDef (B : Set M) Y₁) (h₂ : ResDef (B : Set M) Y₂) :
    resClass hc h00 B hB (Y₁ ∪ Y₂) (resDef_union h₁ h₂) +
      resClass hc h00 B hB (Y₁ ∩ Y₂) (resDef_inter h₁ h₂) =
      resClass hc h00 B hB Y₁ h₁ + resClass hc h00 B hB Y₂ h₂ := by
  have hdiff : ResDef (B : Set M) (Y₂ \ Y₁) := resDef_sdiff h₂ h₁
  have hu : Y₁ ∪ (Y₂ \ Y₁) = Y₁ ∪ Y₂ := Set.union_sdiff_self
  have h2eq : (Y₁ ∩ Y₂) ∪ (Y₂ \ Y₁) = Y₂ := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hdu := resClass_union_disjoint hc h00 B hB
    (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1) h₁ hdiff
  have hd2 := resClass_union_disjoint hc h00 B hB
    (Set.disjoint_left.mpr fun _ h12 h21 => h21.2 h12.1) (resDef_inter h₁ h₂) hdiff
  rw [resClass_congr hc h00 B hB hu (resDef_union h₁ hdiff) (resDef_union h₁ h₂)] at hdu
  rw [resClass_congr hc h00 B hB h2eq (resDef_union (resDef_inter h₁ h₂) hdiff) h₂] at hd2
  rw [hdu, hd2]
  abel

/-- Additivity of `resClass` over a finite pairwise-disjoint union. -/
theorem resClass_finset_biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι) {m : ℕ}
    (Y : ι → Set (Fin m → Res M)) (hY : ∀ i ∈ s, ResDef (B : Set M) (Y i))
    (hdisj : (s : Set ι).PairwiseDisjoint Y) :
    ∃ hU : ResDef (B : Set M) (⋃ i ∈ s, Y i),
      resClass hc h00 B hB (⋃ i ∈ s, Y i) hU =
        ∑ i ∈ s, if hi : i ∈ s then resClass hc h00 B hB (Y i) (hY i hi) else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    have hempty : (⋃ i ∈ (∅ : Finset ι), Y i) = ∅ := by simp
    refine ⟨hempty.symm ▸ resDef_empty (B : Set M) m, ?_⟩
    rw [resClass_congr hc h00 B hB hempty _ (resDef_empty (B : Set M) m),
      resClass_empty hc h00 B hB]
    simp
  | @insert a t ha ih =>
    have hdisj_t : (t : Set ι).PairwiseDisjoint Y :=
      hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    obtain ⟨hUt, ht⟩ := ih (fun i hi => hY i (Finset.mem_insert_of_mem hi)) hdisj_t
    have ha_mem : a ∈ insert a t := Finset.mem_insert_self a t
    have hdisj_at : Disjoint (Y a) (⋃ i ∈ t, Y i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj ha_mem (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have hunion : (⋃ i ∈ insert a t, Y i) = Y a ∪ ⋃ i ∈ t, Y i := by
      simp [Finset.mem_insert]
    refine ⟨hunion.symm ▸ resDef_union (hY a ha_mem) hUt, ?_⟩
    rw [resClass_congr hc h00 B hB hunion _ (resDef_union (hY a ha_mem) hUt),
      resClass_union_disjoint hc h00 B hB hdisj_at (hY a ha_mem) hUt, ht,
      Finset.sum_insert ha, dite_eq_left ha_mem]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [dite_eq_left hi, dite_eq_left (Finset.mem_insert_of_mem hi)]

omit [CharZero k] in
/-- Canonical `k`-algebra isomorphism `k[X_0,…,X_{m-1}] ⊗_k k[Y_0,…,Y_{n-1}] ≃ k[Z_0,…,Z_{m+n-1}]`. -/
private def mvPolyTensorAddEquiv (m n : ℕ) :
    MvPolynomial (Fin m) k ⊗[k] MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin (m + n)) k :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift
      (MvPolynomial.rename (Fin.castAdd n))
      (MvPolynomial.rename (Fin.natAdd m))
      (fun _ _ => Commute.all _ _))
    (MvPolynomial.aeval (Fin.append
      (fun i : Fin m => MvPolynomial.X i ⊗ₜ[k] (1 : MvPolynomial (Fin n) k))
      (fun j : Fin n => (1 : MvPolynomial (Fin m) k) ⊗ₜ[k] MvPolynomial.X j)))
    (by
      apply MvPolynomial.algHom_ext
      intro r
      refine Fin.addCases (fun i => by simp) (fun j => by simp) r)
    (by
      apply Algebra.TensorProduct.ext
      · apply MvPolynomial.algHom_ext
        intro i; simp
      · apply MvPolynomial.algHom_ext
        intro j; simp)

omit [CharZero k] in
/-- Canonical isomorphism `𝔸^m_k ×_{Spec k} 𝔸^n_k ≅ 𝔸^{m+n}_k`. -/
private def affProdIso (m n : ℕ) :
    pullback (affStr k m) (affStr k n) ≅ Aff k (m + n) :=
  pullbackSpecIso k (MvPolynomial (Fin m) k) (MvPolynomial (Fin n) k) ≪≫
    Scheme.Spec.mapIso (mvPolyTensorAddEquiv (k := k) m n).symm.toRingEquiv.toCommRingCatIso.op

omit [CharZero k] in
private theorem affProdIso_hom_fst (m n : ℕ) :
    (affProdIso (k := k) m n).hom ≫ renameMap (Fin.castAdd n) =
      pullback.fst (affStr k m) (affStr k n) := by
  unfold affProdIso renameMap
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  change (pullbackSpecIso k (MvPolynomial (Fin m) k) (MvPolynomial (Fin n) k)).hom ≫
      (Spec.map (mvPolyTensorAddEquiv (k := k) m n).symm.toRingEquiv.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castAdd n : Fin m → Fin (m + n))).toRingHom)) = _
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castAdd n : Fin m → Fin (m + n))).toRingHom ≫
      (mvPolyTensorAddEquiv (k := k) m n).symm.toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change (mvPolyTensorAddEquiv (k := k) m n).symm (MvPolynomial.rename (Fin.castAdd n) p) = p ⊗ₜ[k] 1
    apply (mvPolyTensorAddEquiv (k := k) m n).injective
    rw [AlgEquiv.apply_symm_apply]
    simp [mvPolyTensorAddEquiv]
  rw [h]
  exact pullbackSpecIso_hom_fst k (MvPolynomial (Fin m) k) (MvPolynomial (Fin n) k)

omit [CharZero k] in
private theorem affProdIso_hom_snd (m n : ℕ) :
    (affProdIso (k := k) m n).hom ≫ renameMap (Fin.natAdd m) =
      pullback.snd (affStr k m) (affStr k n) := by
  unfold affProdIso renameMap
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  change (pullbackSpecIso k (MvPolynomial (Fin m) k) (MvPolynomial (Fin n) k)).hom ≫
      (Spec.map (mvPolyTensorAddEquiv (k := k) m n).symm.toRingEquiv.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.natAdd m : Fin n → Fin (m + n))).toRingHom)) = _
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.natAdd m : Fin n → Fin (m + n))).toRingHom ≫
      (mvPolyTensorAddEquiv (k := k) m n).symm.toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k) (A := MvPolynomial (Fin m) k)
        (B := MvPolynomial (Fin n) k)).toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change (mvPolyTensorAddEquiv (k := k) m n).symm (MvPolynomial.rename (Fin.natAdd m) p) = 1 ⊗ₜ[k] p
    apply (mvPolyTensorAddEquiv (k := k) m n).injective
    rw [AlgEquiv.apply_symm_apply]
    simp [mvPolyTensorAddEquiv]
  rw [h]
  exact pullbackSpecIso_hom_snd k (MvPolynomial (Fin m) k) (MvPolynomial (Fin n) k)

omit [CharZero k] in
private theorem affProdIso_inv_fst (m n : ℕ) :
    (affProdIso (k := k) m n).inv ≫ pullback.fst (affStr k m) (affStr k n) =
      renameMap (Fin.castAdd n) := by
  rw [← affProdIso_hom_fst, Iso.inv_hom_id_assoc]

omit [CharZero k] in
private theorem affProdIso_inv_snd (m n : ℕ) :
    (affProdIso (k := k) m n).inv ≫ pullback.snd (affStr k m) (affStr k n) =
      renameMap (Fin.natAdd m) := by
  rw [← affProdIso_hom_snd, Iso.inv_hom_id_assoc]

omit [CharZero k] in
private theorem affProdIso_hom_over (m n : ℕ) :
    (affProdIso (k := k) m n).hom ≫ affStr k (m + n) =
      pullback.fst (affStr k m) (affStr k n) ≫ affStr k m := by
  rw [← affProdIso_hom_fst, Category.assoc, renameMap_over]

/-- Multiplicativity of `resClass` on Cartesian products (indexed by `Fin (m + m')`). -/
theorem resClass_prod_append {m m' : ℕ} {Y₁ : Set (Fin m → Res M)} {Y₂ : Set (Fin m' → Res M)}
    (h₁ : ResDef (B : Set M) Y₁) (h₂ : ResDef (B : Set M) Y₂) :
    resClass hc h00 B hB
        {w : Fin (m + m') → Res M | w ∘ Fin.castAdd m' ∈ Y₁ ∧ w ∘ Fin.natAdd m ∈ Y₂}
        (resDef_inter (resDef_preimage_comp (Fin.castAdd m') h₁)
          (resDef_preimage_comp (Fin.natAdd m) h₂)) =
      resClass hc h00 B hB Y₁ h₁ * resClass hc h00 B hB Y₂ h₂ := by
  have : CharZero (Res M) := res_charZero h00
  let Z₁ := resSet hc h00 B hB Y₁ h₁
  let Z₂ := resSet hc h00 B hB Y₂ h₂
  let h₁₂ := resDef_inter (resDef_preimage_comp (Fin.castAdd m') h₁)
    (resDef_preimage_comp (Fin.natAdd m) h₂)
  let Z₁₂ := resSet hc h00 B hB _ h₁₂
  have hZ₁_pt := (Classical.choose_spec (lemma_4_1_1 hc h00 B hB Y₁ h₁).2).1.2
  have hZ₂_pt := (Classical.choose_spec (lemma_4_1_1 hc h00 B hB Y₂ h₂).2).1.2
  have hZ₁₂_pt := (Classical.choose_spec (lemma_4_1_1 hc h00 B hB _ h₁₂).2).1.2
  let I₁ := Z₁.partition.index
  let I₂ := Z₂.partition.index
  let A₁ (i : I₁) : Adm (ConsSet.pt k) false := (Z₁.pieceAdm false i).push Z₁.toPt
  let A₂ (j : I₂) : Adm (ConsSet.pt k) false := (Z₂.pieceAdm false j).push Z₂.toPt
  have hR1 : resClass hc h00 B hB Y₁ h₁ = ∑ i : I₁, K0.cls (A₁ i) := by
    unfold resClass K0.consClass
    change K0.push Z₁.toPt (∑ i : I₁, K0.cls (Z₁.pieceAdm false i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => K0.push_cls _ _
  have hR2 : resClass hc h00 B hB Y₂ h₂ = ∑ j : I₂, K0.cls (A₂ j) := by
    unfold resClass K0.consClass
    change K0.push Z₂.toPt (∑ j : I₂, K0.cls (Z₂.pieceAdm false j)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => K0.push_cls _ _
  rw [hR1, hR2, Finset.sum_mul]
  simp_rw [Finset.mul_sum, K0.cls_mul_cls]
  rw [← Finset.sum_product']
  let P (p : I₁ × I₂) : Variety k := ((A₁ p.1).mul (A₂ p.2)).1.Y
  let ι₁ (i : I₁) : (A₁ i).1.Y.X ⟶ Aff k m :=
    reducedLocallyClosedInclusion (Z₁.partition.piece i) (Z₁.partition.locallyClosed i)
  let ι₂ (j : I₂) : (A₂ j).1.Y.X ⟶ Aff k m' :=
    reducedLocallyClosedInclusion (Z₂.partition.piece j) (Z₂.partition.locallyClosed j)
  have hι₁_over (i : I₁) : ι₁ i ≫ affStr k m = (A₁ i).1.Y.str := rfl
  have hι₂_over (j : I₂) : ι₂ j ≫ affStr k m' = (A₂ j).1.Y.str := rfl
  have hmap_cond (p : I₁ × I₂) :
      (reducedPullbackFst (A₁ p.1).1.map (A₂ p.2).1.map ≫ ι₁ p.1) ≫ affStr k m =
        (reducedPullbackSnd (A₁ p.1).1.map (A₂ p.2).1.map ≫ ι₂ p.2) ≫ affStr k m' := by
    rw [Category.assoc, hι₁_over, Category.assoc, hι₂_over,
      ← (A₁ p.1).1.over, ← (A₂ p.2).1.over, ← Category.assoc, ← Category.assoc,
      reducedPullback_condition]
  let f (p : I₁ × I₂) : (P p).X ⟶ Aff k (m + m') :=
    pullback.lift (reducedPullbackFst (A₁ p.1).1.map (A₂ p.2).1.map ≫ ι₁ p.1)
      (reducedPullbackSnd (A₁ p.1).1.map (A₂ p.2).1.map ≫ ι₂ p.2) (hmap_cond p) ≫
      (affProdIso m m').hom
  have hf_fst (p : I₁ × I₂) : f p ≫ renameMap (Fin.castAdd m') =
      reducedPullbackFst (A₁ p.1).1.map (A₂ p.2).1.map ≫ ι₁ p.1 := by
    dsimp only [f]
    rw [Category.assoc, affProdIso_hom_fst, pullback.lift_fst]
  have hf_snd (p : I₁ × I₂) : f p ≫ renameMap (Fin.natAdd m) =
      reducedPullbackSnd (A₁ p.1).1.map (A₂ p.2).1.map ≫ ι₂ p.2 := by
    dsimp only [f]
    rw [Category.assoc, affProdIso_hom_snd, pullback.lift_snd]
  have hf_over (p : I₁ × I₂) : f p ≫ affStr k (m + m') = (P p).str := by
    dsimp only [f]
    rw [Category.assoc, affProdIso_hom_over, ← Category.assoc, pullback.lift_fst, Category.assoc,
      hι₁_over]
    rfl
  let g1 (p : I₁ × I₂) : reducedPullback (A₁ p.1).1.map (A₂ p.2).1.map ≅
      reducedPullback (A₁ p.1).1.Y.str (A₂ p.2).1.Y.str :=
    { hom := reducedPullbackLift _ _ (reducedPullbackFst _ _) (reducedPullbackSnd _ _)
        (by rw [← (A₁ p.1).1.over, ← (A₂ p.2).1.over, ← Category.assoc, ← Category.assoc,
          reducedPullback_condition])
      inv := reducedPullbackLift _ _ (reducedPullbackFst _ _) (reducedPullbackSnd _ _)
        (by
          have : IsIso (affStr k (ConsSet.pt k).dim) := inferInstanceAs (IsIso (affStr k 0))
          apply (cancel_mono (affStr k (ConsSet.pt k).dim)).mp
          rw [Category.assoc, Category.assoc, (A₁ p.1).1.over, (A₂ p.2).1.over,
            reducedPullback_condition])
      hom_inv_id := by
        apply reducedPullback_hom_ext
        · rw [Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_fst, Category.id_comp]
        · rw [Category.assoc, reducedPullbackLift_snd, reducedPullbackLift_snd, Category.id_comp]
      inv_hom_id := by
        apply reducedPullback_hom_ext
        · rw [Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_fst, Category.id_comp]
        · rw [Category.assoc, reducedPullbackLift_snd, reducedPullbackLift_snd, Category.id_comp] }
  have : AlgebraicGeometry.IsReduced (Aff k (m + m')) :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (MvPolynomial (Fin (m + m')) k))))
  let eR : reducedPullback (affStr k m) (affStr k m') ≅ Aff k (m + m') :=
    { hom := schemeReductionMap (pullback (affStr k m) (affStr k m')) ≫ (affProdIso m m').hom
      inv := schemeReductionLift (affProdIso m m').inv
      hom_inv_id := by
        apply (cancel_mono (schemeReductionMap (pullback (affStr k m) (affStr k m')))).mp
        rw [Category.assoc, Category.assoc, schemeReductionLift_fac, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp]
      inv_hom_id := by
        rw [← Category.assoc, schemeReductionLift_fac, Iso.inv_hom_id] }
  have hcomp (p : I₁ × I₂) : f p = (g1 p).hom ≫
      reducedPullbackMap (A₁ p.1).1.Y.str (A₂ p.2).1.Y.str (affStr k m) (affStr k m')
        (ι₁ p.1) (ι₂ p.2) (hι₁_over p.1) (hι₂_over p.2) ≫ eR.hom := by
    apply (cancel_mono (affProdIso m m').inv).mp
    apply pullback.hom_ext
    · simp only [eR, Category.assoc, affProdIso_inv_fst, hf_fst, Iso.hom_inv_id, Category.comp_id]
      change reducedPullbackFst _ _ ≫ ι₁ p.1 =
        (g1 p).hom ≫ (reducedPullbackMap _ _ _ _ _ _ _ _ ≫ reducedPullbackFst _ _)
      rw [reducedPullbackMap_fst, ← Category.assoc]
      dsimp only [g1]
      rw [reducedPullbackLift_fst]
    · simp only [eR, Category.assoc, affProdIso_inv_snd, hf_snd, Iso.hom_inv_id, Category.comp_id]
      change reducedPullbackSnd _ _ ≫ ι₂ p.2 =
        (g1 p).hom ≫ (reducedPullbackMap _ _ _ _ _ _ _ _ ≫ reducedPullbackSnd _ _)
      rw [reducedPullbackMap_snd, ← Category.assoc]
      dsimp only [g1]
      rw [reducedPullbackLift_snd]
  have hf_imm (p : I₁ × I₂) : IsImmersion (f p) := by
    have hmid : IsImmersion (reducedPullbackMap (A₁ p.1).1.Y.str (A₂ p.2).1.Y.str
        (affStr k m) (affStr k m') (ι₁ p.1) (ι₂ p.2) (hι₁_over p.1) (hι₂_over p.2)) :=
      reducedPullbackMap_immersion _ _ _ _ _ _ _ _
    have hg1_iso : IsIso (g1 p).hom := Iso.isIso_hom (g1 p)
    have heR_iso : IsIso eR.hom := Iso.isIso_hom eR
    have hg1_imm : IsImmersion (g1 p).hom := inferInstance
    have heR_imm : IsImmersion eR.hom := inferInstance
    rw [hcomp p]
    change IsImmersion ((g1 p).hom ≫
      reducedPullbackMap (A₁ p.1).1.Y.str (A₂ p.2).1.Y.str (affStr k m) (affStr k m')
        (ι₁ p.1) (ι₂ p.2) (hι₁_over p.1) (hι₂_over p.2) ≫ eR.hom)
    infer_instance
  have hrange (p : I₁ × I₂) : Set.range (f p) =
      renameMap (Fin.castAdd m') ⁻¹' Z₁.partition.piece p.1 ∩
      renameMap (Fin.natAdd m) ⁻¹' Z₂.partition.piece p.2 := by
    ext q
    let mid := reducedPullbackMap (A₁ p.1).1.Y.str (A₂ p.2).1.Y.str (affStr k m) (affStr k m')
      (ι₁ p.1) (ι₂ p.2) (hι₁_over p.1) (hι₂_over p.2)
    have hsurj : Set.range (g1 p).hom = Set.univ :=
      Set.eq_univ_of_forall fun z => ⟨(g1 p).inv z, congrArg (fun φ => φ z) (g1 p).inv_hom_id⟩
    have hcomp_set : Set.range (f p) = eR.hom '' Set.range mid := by
      have h1 : f p = ((g1 p).hom ≫ mid) ≫ eR.hom := by
        rw [hcomp p, Category.assoc]
      have h2 : Set.range ((g1 p).hom ≫ mid) = Set.range mid := by
        rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj, Set.image_univ]
      rw [h1, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      exact congrArg (eR.hom '' ·) h2
    rw [hcomp_set]
    dsimp only [mid]
    rw [reducedPullbackMap_range]
    have hι1r : Set.range (ι₁ p.1) = Z₁.partition.piece p.1 := reducedLocallyClosedInclusion_range _ _
    have hι2r : Set.range (ι₂ p.2) = Z₂.partition.piece p.2 := reducedLocallyClosedInclusion_range _ _
    rw [hι1r, hι2r]
    have hq (T : Set (reducedPullback (affStr k m) (affStr k m'))) :
        q ∈ eR.hom '' T ↔ eR.inv q ∈ T := by
      constructor
      · rintro ⟨z, hz, rfl⟩
        have : eR.inv (eR.hom z) = z := congrArg (fun φ => φ z) eR.hom_inv_id
        rwa [this]
      · intro h
        exact ⟨eR.inv q, h, congrArg (fun φ => φ q) eR.inv_hom_id⟩
    rw [hq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_preimage]
    have h1 : reducedPullbackFst (affStr k m) (affStr k m') (eR.inv q) =
        renameMap (Fin.castAdd m') q := by
      have : eR.inv ≫ reducedPullbackFst (affStr k m) (affStr k m') = renameMap (Fin.castAdd m') := by
        dsimp only [eR, reducedPullbackFst]
        rw [← Category.assoc, schemeReductionLift_fac, affProdIso_inv_fst]
      exact congrArg (fun φ => φ q) this
    have h2 : reducedPullbackSnd (affStr k m) (affStr k m') (eR.inv q) =
        renameMap (Fin.natAdd m) q := by
      have : eR.inv ≫ reducedPullbackSnd (affStr k m) (affStr k m') = renameMap (Fin.natAdd m) := by
        dsimp only [eR, reducedPullbackSnd]
        rw [← Category.assoc, schemeReductionLift_fac, affProdIso_inv_snd]
      exact congrArg (fun φ => φ q) this
    rw [h1, h2]
    exact Iff.rfl
  have hpart : (∀ p : I₁ × I₂, Set.range (f p) ⊆ Z₁₂.carrier) ∧
      ∀ x, x ∈ Z₁₂.carrier ↔ ∃! p : I₁ × I₂, x ∈ Set.range (f p) := by
    apply constructible_partition_of_tuplePoints (k := k) (𝕂 := Res M) Z₁₂.isConstructible
      (fun p => isConstructible_range_immersion (f p))
    · intro p w hw
      rw [hrange p, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage,
        renameMap_tuplePoint, renameMap_tuplePoint] at hw
      exact (hZ₁₂_pt w).mp ⟨(hZ₁_pt _).mpr (Z₁.partition_subset p.1 hw.1),
        (hZ₂_pt _).mpr (Z₂.partition_subset p.2 hw.2)⟩
    · intro w
      change tuplePoint (k := k) w ∈ Classical.choose (lemma_4_1_1 hc h00 B hB _ h₁₂).2 ↔ _
      rw [← hZ₁₂_pt w]
      have hmem (p : I₁ × I₂) : tuplePoint (k := k) w ∈ Set.range (f p) ↔
          tuplePoint (k := k) (w ∘ Fin.castAdd m') ∈ Z₁.partition.piece p.1 ∧
          tuplePoint (k := k) (w ∘ Fin.natAdd m) ∈ Z₂.partition.piece p.2 := by
        rw [hrange p, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage,
          renameMap_tuplePoint, renameMap_tuplePoint]
      constructor
      · rintro ⟨hw1, hw2⟩
        obtain ⟨i, hi, hui⟩ := (Z₁.partition.partition _).mp ((hZ₁_pt _).mp hw1)
        obtain ⟨j, hj, huj⟩ := (Z₂.partition.partition _).mp ((hZ₂_pt _).mp hw2)
        refine ⟨(i, j), (hmem (i, j)).mpr ⟨hi, hj⟩, fun p hp => ?_⟩
        obtain ⟨hp1, hp2⟩ := (hmem p).mp hp
        exact Prod.ext (hui p.1 hp1) (huj p.2 hp2)
      · rintro ⟨p, hp, _⟩
        obtain ⟨hp1, hp2⟩ := (hmem p).mp hp
        exact ⟨(hZ₁_pt _).mpr (Z₁.partition_subset p.1 hp1),
          (hZ₂_pt _).mpr (Z₂.partition_subset p.2 hp2)⟩
  unfold resClass K0.consClass
  have hph := K0.phased_immersed_partition (e := false) Z₁₂ 0 (fun _ => rfl) P f hf_over hpart.1 hpart.2
  rw [K0.phased_zero] at hph
  change K0.push Z₁₂.toPt 1 = _
  rw [hph, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [K0.push_cls]
  apply K0.cls_iso
  refine RelVar.Iso.mk (CategoryTheory.Iso.refl (P p).X) ?_ ?_
  · have : IsIso (affStr k (ConsSet.pt k).dim) := inferInstanceAs (IsIso (affStr k 0))
    apply (cancel_mono (affStr k (ConsSet.pt k).dim)).mp
    change (𝟙 (P p).X ≫ ((A₁ p.1).mul (A₂ p.2)).1.map) ≫ affStr k (ConsSet.pt k).dim =
      (f p ≫ Z₁₂.toPt.hom) ≫ affStr k (ConsSet.pt k).dim
    rw [Category.id_comp, Category.assoc, Z₁₂.toPt.over, ((A₁ p.1).mul (A₂ p.2)).1.over]
    exact (hf_over p).symm
  · have hph12 : ((A₁ p.1).mul (A₂ p.2)).1.phase = 0 :=
      ((A₁ p.1).mul (A₂ p.2)).2.resolve_left (by decide)
    change ((𝟙 (P p).X : (P p).X ⟶ (P p).X).appTop).hom (((A₁ p.1).mul (A₂ p.2)).1.phase) =
      ((f p).appTop).hom (polyPhase (0 : MvPolynomial (Fin Z₁₂.dim) k))
    rw [hph12, map_zero]
    have hpoly0 : polyPhase (0 : MvPolynomial (Fin Z₁₂.dim) k) = 0 := map_zero _
    rw [hpoly0, map_zero]

/-- Multiplicativity of `resClass` on Cartesian products indexed by `FiniteTupleBlocks.join`. -/
theorem resClass_prod_join {m m' : ℕ} {Y₁ : Set (Fin m → Res M)} {Y₂ : Set (Fin m' → Res M)}
    (h₁ : ResDef (B : Set M) Y₁) (h₂ : ResDef (B : Set M) Y₂) :
    resClass hc h00 B hB
        {w : Fin (m' + m) → Res M | w ∘ headIndex m' m ∈ Y₁ ∧ w ∘ tailIndex m' m ∈ Y₂}
        (resDef_inter (resDef_preimage_comp (headIndex m' m) h₁)
          (resDef_preimage_comp (tailIndex m' m) h₂)) =
      resClass hc h00 B hB Y₁ h₁ * resClass hc h00 B hB Y₂ h₂ := by
  rw [← resClass_prod_append hc h00 B hB h₁ h₂]
  let Yj := {w : Fin (m' + m) → Res M | w ∘ headIndex m' m ∈ Y₁ ∧ w ∘ tailIndex m' m ∈ Y₂}
  let Ya := {w : Fin (m + m') → Res M | w ∘ Fin.castAdd m' ∈ Y₁ ∧ w ∘ Fin.natAdd m ∈ Y₂}
  let toIdx : Fin (m + m') → Fin (m' + m) := Fin.addCases (headIndex m' m) (tailIndex m' m)
  let invIdx : Fin (m' + m) → Fin (m + m') := join m' m (Fin.castAdd m') (Fin.natAdd m)
  have hright_idx : ∀ r : Fin (m' + m), toIdx (invIdx r) = r := by
    have hcomp : toIdx ∘ invIdx = id := by
      rw [← join_reconstruct m' m (toIdx ∘ invIdx), ← join_reconstruct m' m id]
      congr 1
      · funext i; simp [toIdx, invIdx, join_head]
      · funext j; simp [toIdx, invIdx, join_tail]
    exact fun r => congrFun hcomp r
  let eIdx : Fin (m + m') ≃ Fin (m' + m) :=
    { toFun := toIdx
      invFun := invIdx
      left_inv := fun r => Fin.addCases (fun i => by simp [toIdx, invIdx, join_head])
        (fun j => by simp [toIdx, invIdx, join_tail]) r
      right_inv := hright_idx }
  let e : Yj ≃ Ya :=
    { toFun := fun ⟨w, hw⟩ => ⟨w ∘ eIdx, ⟨by
        have hcomp : (w ∘ eIdx) ∘ Fin.castAdd m' = w ∘ headIndex m' m := by
          funext i; simp [eIdx, toIdx]
        rw [hcomp]; exact hw.1, by
        have hcomp : (w ∘ eIdx) ∘ Fin.natAdd m = w ∘ tailIndex m' m := by
          funext j; simp [eIdx, toIdx]
        rw [hcomp]; exact hw.2⟩⟩
      invFun := fun ⟨w, hw⟩ => ⟨w ∘ eIdx.symm, ⟨by
        have hcomp : (w ∘ eIdx.symm) ∘ headIndex m' m = w ∘ Fin.castAdd m' := by
          funext i; simp [eIdx, invIdx, join_head]
        rw [hcomp]; exact hw.1, by
        have hcomp : (w ∘ eIdx.symm) ∘ tailIndex m' m = w ∘ Fin.natAdd m := by
          funext j; simp [eIdx, invIdx, join_tail]
        rw [hcomp]; exact hw.2⟩⟩
      left_inv := fun ⟨w, _⟩ => Subtype.ext (by funext r; simp)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (by funext r; simp) }
  apply lemma_4_1_2 hc h00 B hB Yj _ Ya _ e
  have h1 := resDef_preimage_comp (Fin.castAdd (m + m'))
    (resDef_inter (resDef_preimage_comp (headIndex m' m) h₁)
      (resDef_preimage_comp (tailIndex m' m) h₂))
  have hcoord : ∀ r : Fin (m + m'), ResDef (B : Set M)
      {w : Fin ((m' + m) + (m + m')) → Res M |
        w (Fin.natAdd (m' + m) r) = w (Fin.castAdd (m + m') (eIdx r))} := by
    intro r
    have hU : DefinableOver (B : Set M) (fun _ : Fin ((m' + m) + (m + m')) => .rv)
        {z : Fin ((m' + m) + (m + m')) → M | (∀ j, iRV (z j)) ∧
          z (Fin.natAdd (m' + m) r) = z (Fin.castAdd (m + m') (eIdx r))} := by
      apply (definableOver_iff_normalized_raw (B : Set M) (fun _ => .rv) _).mpr
      refine ⟨?_, fun _ hz => hz.1⟩
      have hsort := ((definableOver_iff_normalized_raw (B : Set M) (fun _ : Fin ((m' + m) + (m + m')) => .rv) _).mp
        (sortedUniverse_definable (B : Set M) (fun _ => .rv))).1
      let _ := CanonicalStructure.normalize (M := M)
      exact hsort.inter (Set.DefinableFun.ofPred_eq (Set.DefinableFun.proj LRV) (Set.DefinableFun.proj LRV))
    refine ⟨defSetOfRawRV hc _ hU, ?_⟩
    ext w
    change w (Fin.natAdd (m' + m) r) = w (Fin.castAdd (m + m') (eIdx r)) ↔
      (∀ j, iRV (residueRV (w j)).val) ∧
      (residueRV (w (Fin.natAdd (m' + m) r))).val = (residueRV (w (Fin.castAdd (m + m') (eIdx r)))).val
    constructor
    · intro hw; exact ⟨fun j => (residueRV (w j)).property, congrArg (fun a => (residueRV a).val) hw⟩
    · rintro ⟨_, hw⟩; exact residueRV_injective (Subtype.ext hw)
  have hall : ResDef (B : Set M) {w : Fin ((m' + m) + (m + m')) → Res M |
      ∀ r : Fin (m + m'), w (Fin.natAdd (m' + m) r) = w (Fin.castAdd (m + m') (eIdx r))} := by
    have hfin : ∀ s : Finset (Fin (m + m')), ResDef (B : Set M)
        {w : Fin ((m' + m) + (m + m')) → Res M |
          ∀ r ∈ s, w (Fin.natAdd (m' + m) r) = w (Fin.castAdd (m + m') (eIdx r))} := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        convert resDef_univ (B : Set M) ((m' + m) + (m + m')) using 1
        ext w; simp
      | @insert a t _ ih =>
        convert resDef_inter (hcoord a) ih using 1
        ext w; simp
    convert hfin Finset.univ using 1
    ext w; simp
  convert resDef_inter h1 hall using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨y, rfl⟩
    have hl : Fin.append y.1 (e y).1 ∘ Fin.castAdd (m + m') = y.1 := by funext i; simp
    refine ⟨⟨by rw [hl]; exact y.2.1, by rw [hl]; exact y.2.2⟩, fun r => ?_⟩
    simp [e]
  · rintro ⟨hy, heq⟩
    refine ⟨⟨w ∘ Fin.castAdd (m + m'), hy⟩, ?_⟩
    funext t
    refine Fin.addCases (fun i => by simp) (fun j => ?_) t
    rw [Fin.append_right]
    exact heq j

end ResClassAlgebra

/-! ### Part 3: `KVarPt` / `KL` / `Kι` identities -/

section KVarPtIdentities

variable {k : Type} [Field k]

/-- `Kι (K0.L _ false) = KL _ false 1`. -/
theorem Kι_K0_L :
    Kι (ConsSet.pt k) false (K0.L (ConsSet.pt k) false) = KL (ConsSet.pt k) false 1 := by
  rw [KL, KR.L_one, K0.algebraMap_X]

/-- `KL _ false 0 = 1`. -/
theorem KL_zero : KL (ConsSet.pt k) false 0 = 1 := by
  change Lam.L 0 ⊗ₜ[Polynomial ℤ] (1 : K0Var (ConsSet.pt k)) = 1
  rw [Lam.L_zero]
  rfl

/-- `KL _ false (q + r) = KL _ false q * KL _ false r`. -/
theorem KL_add (q r : ℚ) :
    KL (ConsSet.pt k) false (q + r) = KL (ConsSet.pt k) false q * KL (ConsSet.pt k) false r :=
  KR.L_add q r

/-- The telescoping `𝕃`-sum identity for Lemma 4.4:
`∑_{i=1}^d (𝕃 - 1) 𝕃^{-i} + 𝕃^{-d} = 1`. -/
theorem telescoping_KL (d : ℕ) :
    (∑ i ∈ Finset.Icc 1 d, (KL (ConsSet.pt k) false 1 - 1) * KL (ConsSet.pt k) false (-(i : ℚ))) +
      KL (ConsSet.pt k) false (-(d : ℚ)) = 1 := by
  induction d with
  | zero =>
    simp [KL_zero]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hstep : (KL (ConsSet.pt k) false 1 - 1) * KL (ConsSet.pt k) false (-((n + 1 : ℕ) : ℚ)) +
        KL (ConsSet.pt k) false (-((n + 1 : ℕ) : ℚ)) =
        KL (ConsSet.pt k) false (-(n : ℚ)) := by
      have hmul : KL (ConsSet.pt k) false 1 * KL (ConsSet.pt k) false (-((n + 1 : ℕ) : ℚ)) =
          KL (ConsSet.pt k) false (-(n : ℚ)) := by
        rw [← KL_add]
        congr 1
        push_cast
        ring
      calc (KL (ConsSet.pt k) false 1 - 1) * KL (ConsSet.pt k) false (-((n + 1 : ℕ) : ℚ)) +
            KL (ConsSet.pt k) false (-((n + 1 : ℕ) : ℚ))
          = KL (ConsSet.pt k) false 1 * KL (ConsSet.pt k) false (-((n + 1 : ℕ) : ℚ)) := by ring
        _ = KL (ConsSet.pt k) false (-(n : ℚ)) := hmul
    calc ((KL (ConsSet.pt k) false 1 - 1) * KL (ConsSet.pt k) false (-((n + 1 : ℕ) : ℚ)) +
            ∑ i ∈ Finset.Icc 1 n, (KL (ConsSet.pt k) false 1 - 1) * KL (ConsSet.pt k) false (-(i : ℚ))) +
          KL (ConsSet.pt k) false (-((n + 1 : ℕ) : ℚ))
        = (∑ i ∈ Finset.Icc 1 n, (KL (ConsSet.pt k) false 1 - 1) * KL (ConsSet.pt k) false (-(i : ℚ))) +
          ((KL (ConsSet.pt k) false 1 - 1) * KL (ConsSet.pt k) false (-((n + 1 : ℕ) : ℚ)) +
            KL (ConsSet.pt k) false (-((n + 1 : ℕ) : ℚ))) := by ring
      _ = (∑ i ∈ Finset.Icc 1 n, (KL (ConsSet.pt k) false 1 - 1) * KL (ConsSet.pt k) false (-(i : ℚ))) +
          KL (ConsSet.pt k) false (-(n : ℚ)) := by rw [hstep]
      _ = 1 := ih

end KVarPtIdentities

/-! ### Part 4: `LaurentSetting` value group, `rv(t)^γ`, `ratValue`, and `K'`-points -/

namespace LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-- Auxiliary definition of `rv(t)` (definitionally equal to `LaurentSetting.rvt`). -/
def rvtAux : CanonicalRV.RVSort M := ⟨CanonicalRV.encodedRv L.t, (CanonicalRV.encodedRv L.t).property⟩

/-- `rvtAux` equals the encoded `RV`-image of `L.t`. -/
theorem rvtAux_eq : L.rvtAux = CanonicalRV.encodedRv L.t := rfl

/-- `rv(t)` is nonzero in `RV_∞`. -/
theorem rvtAux_ne_zero : L.rvtAux ≠ 0 :=
  (RVOperations.rv_ne_zero L.t).mpr L.t_ne_zero

/-- The uniformizer `t` belongs to the base substructure `K`. -/
theorem t_mem_base : L.t.val ∈ L.S.base :=
  (L.base_vf L.t).mpr ⟨laurentT k, rfl⟩

/-- `rv(t)` belongs to the base substructure `K`. -/
theorem rvtAux_mem_base : L.rvtAux.val ∈ L.S.base :=
  L.S.base.fun_mem Fn.rvMap ![L.t.val] (by intro i; fin_cases i; exact L.t_mem_base)

/-- The `RV`-valuation of `rv(t)` is `v(t)`. -/
theorem vrv_rvtAux : Values.vrv L.rvtAux = L.vt.val := by
  change Values.vrv (CanonicalRV.encodedRv L.t) =
    (DiamondIntegral.Section2.rvFiniteValue _).val
  rw [DiamondIntegral.Section2.rvFiniteValue_val]

/-- The finite value code of `rv(t)` is `v(t)`. -/
theorem codeValue_rvtAux : codeValue L.rvtAux.val = L.vt := by
  have hc := RVMeasuredBounds.finiteValue_vrv L.rvtAux
  rw [L.vrv_rvtAux, RVMeasuredBounds.finiteValue, dite_eq_left L.vt.property] at hc
  exact hc.symm

/-- Auxiliary definition of `rv(t)^γ` for `γ ∈ ℤ ∪ {∞}` (definitionally equal to `rvtPow`). -/
def rvtPowAux : WithTop ℤ → CanonicalRV.RVSort M
  | ⊤ => 0
  | (n : ℤ) => L.rvtAux ^ n

/-- `rv(t)^∞ = 0` in `RV_∞`. -/
@[simp] theorem rvtPowAux_top : L.rvtPowAux ⊤ = 0 := rfl

/-- For an integer `n`, `rvtPowAux n = rv(t)^n`. -/
@[simp] theorem rvtPowAux_coe (n : ℤ) : L.rvtPowAux (n : WithTop ℤ) = L.rvtAux ^ n := rfl

/-- Integer powers of `rv(t)` are nonzero in `RV_∞`. -/
theorem rvtPowAux_ne_zero (n : ℤ) : L.rvtPowAux (n : WithTop ℤ) ≠ 0 :=
  zpow_ne_zero n L.rvtAux_ne_zero

/-- Every power `rv(t)^γ` (`γ ∈ ℤ ∪ {∞}`) belongs to the base substructure `K`. -/
theorem rvtPowAux_mem_base (γ : WithTop ℤ) : (L.rvtPowAux γ).val ∈ L.S.base := by
  cases γ with
  | top =>
    rw [rvtPowAux_top, RVOperations.zero_val]
    exact SubstructureRVGroup.rvZero_mem L.S.base
  | coe n =>
    rw [rvtPowAux_coe]
    have hnat : ∀ m : ℕ, (L.rvtAux ^ m).val ∈ L.S.base := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero, RVOperations.one_val]
        exact SubstructureRVGroup.rvOne_mem L.S.base
      | succ m ih =>
        rw [pow_succ]
        exact rv_mul_mem_base L.S.base ih L.rvtAux_mem_base
    cases n with
    | ofNat m =>
      simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat m
    | negSucc m =>
      rw [zpow_negSucc]
      exact rv_inv_mem_base L.S.base (hnat (m + 1))

/-- The `RV`-valuation of `rv(t)^n` is `v(t)^n`. -/
theorem vrv_rvtPowAux_coe (n : ℤ) : Values.vrv (L.rvtPowAux (n : WithTop ℤ)) = (L.vt ^ n).val := by
  rw [rvtPowAux_coe]
  have hpow : ∀ m : ℕ, Values.vrv (L.rvtAux ^ m) = (L.vt ^ m).val := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, RVOperations.vrv_one, Values.gamma_val_one]
    | succ m ih =>
      rw [pow_succ, pow_succ, RVOperations.vrv_mul, Values.gamma_val_mul, ih, L.vrv_rvtAux]
  cases n with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow m
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc, Values.gamma_val_inv]
    change RVOperations.vrvHom (L.rvtAux ^ (m + 1))⁻¹ = _
    rw [map_inv₀, ← hpow (m + 1)]
    rfl

/-- The finite value code of `rv(t)^n` is `v(t)^n`. -/
theorem codeValue_rvtPowAux_coe (n : ℤ) : codeValue (L.rvtPowAux (n : WithTop ℤ)).val = L.vt ^ n := by
  have hc := RVMeasuredBounds.finiteValue_vrv (L.rvtPowAux (n : WithTop ℤ))
  rw [L.vrv_rvtPowAux_coe n, RVMeasuredBounds.finiteValue, dite_eq_left (L.vt ^ n).property] at hc
  exact hc.symm

/-- Nonzero residue elements embedded in `RV` have valuation `1`. -/
theorem vrv_residueRV_ne_zero {x : Res M} (hx : x ≠ 0) :
    Values.vrv (residueRV x) = 1 := by
  have hne : residueRV x ≠ 0 := (residueRV_ne_zero x).mpr hx
  have habs : RVOperations.absoluteHom (residueRV x) = 1 :=
    ((RVOperations.inK_iff (residueRV x)).mp (residueRV_inK x)).resolve_left hne
  apply (Values.paperValueEquiv (M := M)).injective
  rw [Values.paperValue_one]
  exact habs

/-- Multiplying `rv(t)^γ` by a residue unit (when `γ ≠ ∞`) preserves its `RV`-valuation. -/
theorem vrv_rvtPowAux_mul_residueRV (γ : WithTop ℤ) (x : Res M) (hx : γ ≠ ⊤ → x ≠ 0) :
    Values.vrv (L.rvtPowAux γ * residueRV x) = Values.vrv (L.rvtPowAux γ) := by
  cases γ with
  | top => simp [RVOperations.vrv_zero]
  | coe n =>
    rw [RVOperations.vrv_mul, vrv_residueRV_ne_zero (hx (WithTop.coe_ne_top)), mul_one]

/-- **`1 < v(t)` in `Γ`** (in the paper's multiplicative `Γ` where `v(t) = 1 > 0` additively). -/
theorem one_lt_vt : (1 : Γ M) < L.vt := by
  have h1 : (1 : Values.GammaTop (M := M)) < L.vt.val := by
    change OrderDual.toDual (Values.valueEquiv SpecializingHK.PaperI.Section3.ambientValuation
        Values.presentation_compatible (1 : Values.GammaTop (M := M))) <
      OrderDual.toDual (Values.valueEquiv SpecializingHK.PaperI.Section3.ambientValuation
        Values.presentation_compatible L.vt.val)
    rw [OrderDual.toDual_lt_toDual]
    have hone : Values.valueEquiv SpecializingHK.PaperI.Section3.ambientValuation
        Values.presentation_compatible (1 : Values.GammaTop (M := M)) = 1 := Values.paperValue_one
    rw [hone]
    change Values.valueEquiv SpecializingHK.PaperI.Section3.ambientValuation Values.presentation_compatible
        (Values.vrv (CanonicalRV.encodedRv L.t)) < 1
    rw [Values.valueEquiv_apply_vf]
    exact (Valuation.restrict_lt_one_iff (v := SpecializingHK.PaperI.Section3.ambientValuation)).mpr
      L.ambientValuation_t_lt_one
  exact h1

/-- The map `n ↦ v(t)^n` from `ℤ` to `Γ` is strictly monotone. -/
theorem vt_zpow_strictMono : StrictMono (fun n : ℤ => L.vt ^ n) :=
  zpow_right_strictMono L.one_lt_vt

/-- The map `n ↦ v(t)^n` from `ℤ` to `Γ` is injective. -/
theorem vt_zpow_injective : Function.Injective (fun n : ℤ => L.vt ^ n) :=
  L.vt_zpow_strictMono.injective

/-- Auxiliary definition of `ratValue`: the unique `γ ∈ Γ` with `γ^{w.den} = v(t)^{w.num}`. -/
def ratValueAux (w : ℚ) : Γ M :=
  Classical.choose (Values.gamma_pow_surjective w.den w.den_nz (L.vt ^ w.num))

/-- Defining power identity for `ratValueAux`. -/
theorem ratValueAux_spec (w : ℚ) : L.ratValueAux w ^ w.den = L.vt ^ w.num :=
  Classical.choose_spec (Values.gamma_pow_surjective w.den w.den_nz (L.vt ^ w.num))

/-- Uniqueness characterization of `ratValueAux w`. -/
theorem ratValueAux_eq_iff (w : ℚ) (γ : Γ M) :
    γ = L.ratValueAux w ↔ γ ^ w.den = L.vt ^ w.num := by
  constructor
  · rintro rfl; exact L.ratValueAux_spec w
  · intro h
    exact (pow_left_strictMono w.den_nz).injective (h.trans (L.ratValueAux_spec w).symm)

/-- If `γ^s = v(t)^r` with `s > 0`, then `γ = ratValueAux (r / s)`. -/
theorem ratValueAux_of_pow_eq (γ : Γ M) (r : ℤ) (s : ℕ) (hs : 0 < s) (h : γ ^ s = L.vt ^ r) :
    γ = L.ratValueAux ((r : ℚ) / s) := by
  set w : ℚ := (r : ℚ) / s
  rw [L.ratValueAux_eq_iff w γ]
  have hcross : r * (w.den : ℤ) = w.num * (s : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    have hd0 : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.den_nz
    have hw : (r : ℚ) / s = (w.num : ℚ) / w.den := w.num_div_den.symm
    simpa only [Int.cast_mul, Int.cast_natCast] using (div_eq_div_iff hs0 hd0).mp hw
  apply (pow_left_strictMono hs.ne').injective
  calc (γ ^ w.den) ^ s = (γ ^ s) ^ w.den := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (L.vt ^ r) ^ w.den := by rw [h]
    _ = L.vt ^ (r * (w.den : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
    _ = L.vt ^ (w.num * (s : ℤ)) := by rw [hcross]
    _ = (L.vt ^ w.num) ^ s := by rw [zpow_mul, zpow_natCast]

/-- `ratValueAux 0 = 1`. -/
@[simp] theorem ratValueAux_zero : L.ratValueAux 0 = 1 :=
  (L.ratValueAux_eq_iff 0 1).mpr (by simp) |>.symm

/-- On integers `n`, `ratValueAux n = v(t)^n`. -/
@[simp] theorem ratValueAux_intCast (n : ℤ) : L.ratValueAux n = L.vt ^ n :=
  (L.ratValueAux_eq_iff n (L.vt ^ n)).mpr (by simp) |>.symm

/-- `ratValueAux` sends addition in `ℚ` to multiplication in `Γ`. -/
theorem ratValueAux_add (w₁ w₂ : ℚ) :
    L.ratValueAux (w₁ + w₂) = L.ratValueAux w₁ * L.ratValueAux w₂ := by
  have hd : 0 < w₁.den * w₂.den := Nat.mul_pos w₁.den_pos w₂.den_pos
  have hpow : (L.ratValueAux w₁ * L.ratValueAux w₂) ^ (w₁.den * w₂.den) =
      L.vt ^ (w₁.num * (w₂.den : ℤ) + w₂.num * (w₁.den : ℤ)) := by
    rw [mul_pow, pow_mul, L.ratValueAux_spec w₁, mul_comm w₁.den w₂.den, pow_mul,
      L.ratValueAux_spec w₂, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add]
  have heq := L.ratValueAux_of_pow_eq _ _ _ hd hpow
  have hfrac : ((w₁.num * (w₂.den : ℤ) + w₂.num * (w₁.den : ℤ) : ℤ) : ℚ) /
      ((w₁.den * w₂.den : ℕ) : ℚ) = w₁ + w₂ := by
    have hd1 : (w₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w₁.den_nz
    have hd2 : (w₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w₂.den_nz
    push_cast
    rw [mul_comm (w₂.num : ℚ) (w₁.den : ℚ), ← div_add_div _ _ hd1 hd2, w₁.num_div_den, w₂.num_div_den]
  rw [hfrac] at heq
  exact heq.symm

/-- `ratValueAux` sends negation in `ℚ` to inversion in `Γ`. -/
theorem ratValueAux_neg (w : ℚ) : L.ratValueAux (-w) = (L.ratValueAux w)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← L.ratValueAux_add, neg_add_cancel, L.ratValueAux_zero]

/-- `ratValueAux : ℚ → Γ` is strictly monotone. -/
theorem ratValueAux_strictMono : StrictMono L.ratValueAux := by
  intro w₁ w₂ hlt
  have hd : 0 < w₁.den * w₂.den := Nat.mul_pos w₁.den_pos w₂.den_pos
  apply (pow_left_strictMono hd.ne').lt_iff_lt.mp
  rw [pow_mul, L.ratValueAux_spec w₁, mul_comm w₁.den w₂.den, pow_mul, L.ratValueAux_spec w₂,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  apply L.vt_zpow_strictMono
  have hq : (w₁.num : ℚ) / w₁.den < (w₂.num : ℚ) / w₂.den := by
    simpa only [Rat.num_div_den] using hlt
  have hd1 : (0 : ℚ) < w₁.den := Nat.cast_pos.mpr w₁.den_pos
  have hd2 : (0 : ℚ) < w₂.den := Nat.cast_pos.mpr w₂.den_pos
  have hmul := (div_lt_div_iff₀ hd1 hd2).mp hq
  exact_mod_cast hmul

/-- `ratValueAux : ℚ → Γ` is injective. -/
theorem ratValueAux_injective : Function.Injective L.ratValueAux :=
  L.ratValueAux_strictMono.injective

/-- The image of `ratValueAux` is precisely the divisible hull `ℚ · v(t)` of the base value group. -/
theorem mem_range_ratValueAux_iff (γ : Γ M) :
    γ ∈ Set.range L.ratValueAux ↔ γ ∈ divisibleHull (L.S.base : Set M) := by
  rw [L.setup_divisibleHull]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.num, w.den, w.den_pos, L.ratValueAux_spec w⟩
  · rintro ⟨r, s, hs, h⟩
    exact ⟨(r : ℚ) / s, (L.ratValueAux_of_pow_eq γ r s hs h).symm⟩

/-- `K ⊆ K'` as substructures of `M`. -/
theorem base_le_S' : L.S.base ≤ L.S' := by
  intro x hx
  rcases TypedModelMap.sort_cover x with hvf | hrv
  · have h1 := (L.base_vf ⟨x, hvf⟩).mp hx
    obtain ⟨a, ha⟩ := h1
    apply (L.base'_vf ⟨x, hvf⟩).mpr
    exact ⟨a.map (algebraMap k (AlgebraicClosure k)), (L.ext a).trans ha⟩
  · obtain ⟨y, hyS, hyVF, he⟩ := L.henselian.vfGenerated x hx hrv
    have hy' : y ∈ L.S' := by
      obtain ⟨a, ha⟩ := (L.base_vf ⟨y, hyVF⟩).mp hyS
      exact (L.base'_vf ⟨y, hyVF⟩).mpr ⟨a.map (algebraMap k (AlgebraicClosure k)), (L.ext a).trans ha⟩
    rw [← he]
    exact L.S'.fun_mem Fn.rvMap ![y] (by intro i; fin_cases i; exact hy')

/-- `L.ι' (laurentT (AlgebraicClosure k)) = L.t`. -/
theorem ι'_laurentT : L.ι' (laurentT (AlgebraicClosure k)) = L.t := by
  have hmap : (laurentT k).map (algebraMap k (AlgebraicClosure k)) = laurentT (AlgebraicClosure k) := by
    ext n
    simp only [HahnSeries.map_coeff, laurentT, HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [← hmap, L.ext]
  rfl

/-- Every nonzero `RV` element in `K'` has value in `Subgroup.zpowers L.vt`. -/
theorem codeValue_mem_zpowers_of_mem_S' {t : CanonicalRV.RVSort M} (ht0 : t ≠ 0) (ht : t.val ∈ L.S') :
    ∃ n : ℤ, codeValue t.val = L.vt ^ n := by
  obtain ⟨y, hyS', hyVF, he⟩ := L.henselian'.vfGenerated t.val ht t.property
  let x : VFType (M := M) := ⟨y, hyVF⟩
  have hrvx : CanonicalRV.encodedRv x = t := Subtype.ext he
  have hx0 : x ≠ 0 := by
    intro hx
    apply ht0
    rw [← hrvx, hx, RVOperations.rv_zero]
  obtain ⟨a, ha⟩ := (L.base'_vf x).mp hyS'
  have ha0 : a ≠ 0 := fun h => hx0 (by rw [← ha, h, map_zero])
  have hval := L.val_ι' a ha0
  rw [ha, L.ι'_laurentT] at hval
  have hv := (PaperI.Section4.vfFiniteValue_eq_zpow_iff hx0 L.t_ne_zero a.order).mpr hval
  refine ⟨a.order, ?_⟩
  have hcode : codeValue t.val = PaperI.Section4.vfFiniteValue x hx0 := by
    have hc := RVMeasuredBounds.finiteValue_vrv t
    rw [← hrvx] at hc
    have hvfv : (PaperI.Section4.vfFiniteValue x hx0).val = Values.vrv (CanonicalRV.encodedRv x) :=
      DiamondIntegral.Section2.rvFiniteValue_val _
    rw [← hvfv, RVMeasuredBounds.finiteValue, dite_eq_left (PaperI.Section4.vfFiniteValue x hx0).property] at hc
    exact (congrArg codeValue (congrArg Subtype.val hrvx.symm)).trans hc.symm
  exact hcode.trans hv

/-- The value group of `K'` is `ℤ · v(t)`. -/
theorem valueGroup_S'_eq :
    valueGroup (L.S' : Set M) = (Subgroup.zpowers L.vt : Set (Γ M)) := by
  ext γ
  constructor
  · rintro ⟨t, htS', rfl⟩
    have ht0 : t.val ≠ 0 := fun h => t.property (h.trans (Subtype.ext RVOperations.zero_val))
    obtain ⟨n, hn⟩ := L.codeValue_mem_zpowers_of_mem_S' ht0 htS'
    have hcode : codeValue t.val.val = DiamondIntegral.Section2.rvFiniteValue t := by
      have hc := RVMeasuredBounds.finiteValue_vrv t.val
      rw [← DiamondIntegral.Section2.rvFiniteValue_val t, RVMeasuredBounds.finiteValue,
        dite_eq_left (DiamondIntegral.Section2.rvFiniteValue t).property] at hc
      exact hc.symm
    exact ⟨n, hn.symm.trans hcode⟩
  · rintro ⟨n, rfl⟩
    have hmem : (L.rvtPowAux (n : WithTop ℤ)).val ∈ L.S' := L.base_le_S' (L.rvtPowAux_mem_base n)
    have hne : L.rvtPowAux (n : WithTop ℤ) ≠ DiamondIntegral.Section2.rvZero M := by
      intro h
      exact L.rvtPowAux_ne_zero n (h.trans (Subtype.ext RVOperations.zero_val.symm))
    refine ⟨⟨L.rvtPowAux (n : WithTop ℤ), hne⟩, hmem, ?_⟩
    apply Subtype.ext
    rw [DiamondIntegral.Section2.rvFiniteValue_val]
    exact L.vrv_rvtPowAux_coe n

/-- Constant Laurent series over `k^a` map into the valuation subring of `VF M`. -/
private theorem mem_valuationSubring_C (c : AlgebraicClosure k) :
    L.ι' (HahnSeries.C c) ∈ (Values.presentationValuation (M := M)).valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff]
  by_cases hc0 : c = 0
  · rw [hc0, map_zero, map_zero, map_zero]; exact zero_le
  · have hC0 : HahnSeries.C c ≠ (0 : LaurentSeries (AlgebraicClosure k)) := by
      intro h
      exact hc0 (by simpa using congrArg (fun p : LaurentSeries (AlgebraicClosure k) => p.coeff 0) h)
    have hv := L.val_ι' (HahnSeries.C c) hC0
    have hord : (HahnSeries.C c : LaurentSeries (AlgebraicClosure k)).order = 0 :=
      HahnSeries.order_C
    rw [hord, zpow_zero] at hv
    exact hv.le

/-- The canonical ring homomorphism `k^a →+* Res M` through the constants of `K' = k^a((t))`. -/
private def algClosureToRes : AlgebraicClosure k →+* Res M :=
  let v := Values.presentationValuation (M := M)
  let f : AlgebraicClosure k →+* v.valuationSubring :=
    { toFun := fun c => ⟨L.ι' (HahnSeries.C c), L.mem_valuationSubring_C c⟩
      map_one' := Subtype.ext (by change L.ι' (HahnSeries.C 1) = 1; rw [map_one, map_one])
      map_mul' := fun a b => Subtype.ext (by
        change L.ι' (HahnSeries.C (a * b)) = L.ι' (HahnSeries.C a) * L.ι' (HahnSeries.C b)
        rw [map_mul, map_mul])
      map_zero' := Subtype.ext (by change L.ι' (HahnSeries.C 0) = 0; rw [map_zero, map_zero])
      map_add' := fun a b => Subtype.ext (by
        change L.ι' (HahnSeries.C (a + b)) = L.ι' (HahnSeries.C a) + L.ι' (HahnSeries.C b)
        rw [map_add, map_add]) }
  (IsLocalRing.residue v.valuationSubring).comp f

/-- The residue parameter field of `K'` is the image of `k^a`, hence algebraically closed. -/
theorem residueParameterField_S'_eq_range :
    (residueParameterField L.S' : Set (Res M)) = Set.range L.algClosureToRes := by
  let v := Values.presentationValuation (M := M)
  ext r
  constructor
  · intro hr
    by_cases hr0 : r = 0
    · exact ⟨0, by rw [map_zero, hr0]⟩
    · have hrv_ne : residueRV r ≠ 0 := (residueRV_ne_zero r).mpr hr0
      obtain ⟨y, hyS', hyVF, he⟩ := L.henselian'.vfGenerated (residueRV r).val hr (residueRV r).property
      let x : VFType (M := M) := ⟨y, hyVF⟩
      have hrvx : CanonicalRV.encodedRv x = residueRV r := Subtype.ext he
      have hx0 : x ≠ 0 := fun h => hrv_ne (by rw [← hrvx, h, RVOperations.rv_zero])
      obtain ⟨a, ha⟩ := (L.base'_vf x).mp hyS'
      have ha0 : a ≠ 0 := fun h => hx0 (by rw [← ha, h, map_zero])
      have hvx1 : v x = 1 := by
        have habs : RVOperations.absoluteHom (CanonicalRV.encodedRv x) = 1 := by
          rw [hrvx]
          exact ((RVOperations.inK_iff (residueRV r)).mp (residueRV_inK r)).resolve_left hrv_ne
        rw [RVOperations.absolute_rv] at habs
        exact (Valuation.restrict_eq_one_iff (v := v)).mp habs
      have hval := L.val_ι' a ha0
      rw [ha, L.ι'_laurentT, hvx1] at hval
      have hord : a.order = 0 := by
        by_contra hne
        have hlt := L.ambientValuation_t_lt_one
        have h0 : v L.t ≠ 0 := fun hz => L.t_ne_zero ((Valuation.zero_iff v).mp hz)
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have : 1 < v L.t ^ a.order := by
            obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hneg.le
            have hm0 : m ≠ 0 := fun h => hne (by rw [hm, h]; rfl)
            rw [hm, zpow_neg, zpow_natCast]
            have hpm : v L.t ^ m < 1 := pow_lt_one₀ zero_le hlt hm0
            have hp0 : 0 < v L.t ^ m := pow_pos (lt_of_le_of_ne zero_le h0.symm) m
            exact one_lt_inv_iff₀.mpr ⟨hp0, hpm⟩
          exact this.ne hval
        · have : v L.t ^ a.order < 1 := by
            obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos.le
            have hm0 : m ≠ 0 := fun h => hne (by rw [hm, h]; rfl)
            rw [hm, zpow_natCast]
            exact pow_lt_one₀ zero_le hlt hm0
          exact this.ne' hval
      let c : AlgebraicClosure k := a.coeff 0
      refine ⟨c, ?_⟩
      let b : LaurentSeries (AlgebraicClosure k) := a - HahnSeries.C c
      have hvb : v (L.ι' b) < 1 := by
        by_cases hb0 : b = 0
        · rw [hb0, map_zero, map_zero]; exact zero_lt_one
        · have hbord : 0 < b.order := by
            by_contra hle
            have hle' : b.order ≤ 0 := not_lt.mp hle
            have hnz : b.coeff b.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.mp hb0
            have hbnz : b.coeff b.order = a.coeff b.order - (HahnSeries.C c).coeff b.order := by
              simp [b]
            rcases lt_or_eq_of_le hle' with hlt | heq
            · have ha_zero : a.coeff b.order = 0 :=
                HahnSeries.coeff_eq_zero_of_lt_order (by rw [hord]; exact hlt)
              have hc_zero : (HahnSeries.C c).coeff b.order = 0 := by
                change (HahnSeries.single 0 c).coeff b.order = 0
                simp [hlt.ne]
              exact hnz (by rw [hbnz, ha_zero, hc_zero, sub_zero])
            · rw [heq] at hbnz hnz
              simp [c] at hbnz
              exact hnz hbnz
          have hvb_eq := L.val_ι' b hb0
          rw [L.ι'_laurentT] at hvb_eq
          rw [hvb_eq]
          obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hbord.le
          have hm0 : m ≠ 0 := fun h => hbord.ne' (by rw [hm, h]; rfl)
          rw [hm, zpow_natCast]
          exact pow_lt_one₀ zero_le L.ambientValuation_t_lt_one hm0
      have hres_eq : L.algClosureToRes c = IsLocalRing.residue v.valuationSubring
          ⟨x, (Valuation.mem_valuationSubring_iff v x).mpr hvx1.le⟩ := by
        apply eq_of_sub_eq_zero
        change IsLocalRing.residue v.valuationSubring ⟨L.ι' (HahnSeries.C c), L.mem_valuationSubring_C c⟩ -
          IsLocalRing.residue v.valuationSubring ⟨x, (Valuation.mem_valuationSubring_iff v x).mpr hvx1.le⟩ = 0
        rw [← map_sub]
        have hdiff : (⟨L.ι' (HahnSeries.C c), L.mem_valuationSubring_C c⟩ : v.valuationSubring) -
            ⟨x, (Valuation.mem_valuationSubring_iff v x).mpr hvx1.le⟩ =
            ⟨-L.ι' b, (Valuation.mem_valuationSubring_iff v _).mpr (by rw [Valuation.map_neg]; exact hvb.le)⟩ := by
          apply Subtype.ext
          change L.ι' (HahnSeries.C c) - x = -L.ι' (a - HahnSeries.C c)
          rw [map_sub, ← ha]; ring
        rw [hdiff]
        exact (IsLocalRing.residue_eq_zero_iff _).mpr
          ((Valuation.mem_maximalIdeal_iff (v := v)).mpr
            (by change v (-L.ι' b) < 1; rwa [Valuation.map_neg]))
      apply residueRV_injective
      rw [hres_eq, ← hrvx]
      exact CanonicalResidue.toRV_vres_of_unit v Values.presentation_compatible x hvx1
  · rintro ⟨c, rfl⟩
    by_cases hc0 : c = 0
    · rw [hc0, map_zero]; exact (residueParameterField L.S').zero_mem
    · have hC0 : HahnSeries.C c ≠ (0 : LaurentSeries (AlgebraicClosure k)) := by
        intro h
        exact hc0 (by simpa using congrArg (fun p : LaurentSeries (AlgebraicClosure k) => p.coeff 0) h)
      have hv1 : v (L.ι' (HahnSeries.C c)) = 1 := by
        have hv := L.val_ι' (HahnSeries.C c) hC0
        have hord : (HahnSeries.C c : LaurentSeries (AlgebraicClosure k)).order = 0 :=
          HahnSeries.order_C
        rw [hord, zpow_zero] at hv
        exact hv
      have hrv : residueRV (L.algClosureToRes c) = CanonicalRV.encodedRv (L.ι' (HahnSeries.C c)) :=
        CanonicalResidue.toRV_vres_of_unit v Values.presentation_compatible (L.ι' (HahnSeries.C c)) hv1
      change (residueRV (L.algClosureToRes c)).val ∈ L.S'
      rw [hrv]
      have hxS' : (L.ι' (HahnSeries.C c)).val ∈ L.S' := (L.base'_vf _).mpr ⟨HahnSeries.C c, rfl⟩
      exact L.S'.fun_mem Fn.rvMap ![(L.ι' (HahnSeries.C c)).val] (by intro i; fin_cases i; exact hxS')

/-- The residue parameter field of `K'` is algebraically closed (being isomorphic to `k^a`). -/
instance residueParameterField_S'_isAlgClosed : IsAlgClosed (residueParameterField L.S') := by
  let e : AlgebraicClosure k ≃+* residueParameterField L.S' :=
    RingEquiv.ofBijective
      ({ toFun := fun c => ⟨L.algClosureToRes c, L.residueParameterField_S'_eq_range.symm.subset ⟨c, rfl⟩⟩
         map_one' := Subtype.ext (map_one _)
         map_mul' := fun a b => Subtype.ext (map_mul _ a b)
         map_zero' := Subtype.ext (map_zero _)
         map_add' := fun a b => Subtype.ext (map_add _ a b) } :
        AlgebraicClosure k →+* residueParameterField L.S')
      ⟨fun a b h => L.algClosureToRes.injective (congrArg Subtype.val h),
       fun ⟨r, hr⟩ => by
         obtain ⟨c, hc⟩ := L.residueParameterField_S'_eq_range.subset hr
         exact ⟨c, Subtype.ext hc⟩⟩
  exact IsAlgClosed.of_ringEquiv (AlgebraicClosure k) (residueParameterField L.S') e

/-- **Existence of `K'`-rational points in nonempty `K`-definable residue sets.**
If `Y ⊆ 𝕂^m` is `K`-definable and nonempty, then `Y` contains a point whose coordinates lie in
the residue field of `K'`, i.e., `residueRV (x i) ∈ K'`. -/
theorem exists_S'_point_of_resDef {m : ℕ} {Y : Set (Fin m → Res M)}
    (hY : ResDef (L.S.base : Set M) Y) (hne : Y.Nonempty) :
    ∃ x ∈ Y, ∀ i, (residueRV (x i)).val ∈ L.S' := by
  let E' : Subfield (Res M) := residueParameterField L.S'
  have hle : residueParameterField L.S.base ≤ E' := fun a ha => L.base_le_S' ha
  have hY_E : ((residueParameterField L.S.base : Subfield (Res M)) : Set (Res M)).Definable Language.ring Y := by
    obtain ⟨A, hYA⟩ := hY
    let s : Fin m → CanonicalRV.RVSort M := fun _ => 1
    have hs : ∀ i, (s i).val ∈ L.S.base := fun _ => by
      change (1 : CanonicalRV.RVSort M).val ∈ L.S.base
      rw [RVOperations.one_val]
      exact SubstructureRVGroup.rvOne_mem L.S.base
    have hnorm : normalizedResidueSet A s = Y := by
      rw [hYA]
      ext x
      have h10 : (1 : CanonicalRV.RVSort M) ≠ 0 := fun h =>
        one_ne_zero (residueRV_injective (M := M) (by rw [residueRV_one, residueRV_zero, h]))
      have hscale : residueScale s x = fun i => residueRV (x i) :=
        funext fun i => one_mul (residueRV (x i))
      simp only [normalizedResidueSet, Set.mem_ofPred_eq, hscale, residueZeroPattern,
        s, h10, false_implies, implies_true, and_true]
    rw [← hnorm]
    exact normalizedResidueSet_definable_base L.hc L.S.base A s hs
  have hY_E' : KDef E' Y := by
    have hrange : Set.range (algebraMap E' (Res M)) = (E' : Set (Res M)) := Subtype.range_val
    rw [KDef, hrange]
    exact hY_E.mono hle
  obtain ⟨C, hCc, hCpt⟩ := kdef_constructible_fin (k := E') (𝕂 := Res M) Y hY_E'
  have hCne : C ≠ ∅ := by
    obtain ⟨y, hy⟩ := hne
    intro hC
    have := (hCpt y).mp hy
    rw [hC] at this
    exact this
  have hnotall : ¬ ∀ v : Fin m → E', tuplePoint (k := E') (𝕂 := E') v ∉ C := by
    intro hall
    apply hCne
    exact constructible_eq_of_tuplePoints (k := E') (𝕂 := E') C ∅ hCc IsConstructible.empty
      (fun v => ⟨fun hv => (hall v hv).elim, False.elim⟩)
  have hex : ∃ v : Fin m → E', tuplePoint (k := E') (𝕂 := E') v ∈ C := by
    by_contra hno
    exact hnotall fun v hv => hno ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hex
  refine ⟨fun i => (v i : Res M), (hCpt _).mpr ?_, fun i => (v i).property⟩
  have hpt : tuplePoint (k := E') (𝕂 := Res M) (fun i => (v i : Res M)) =
      tuplePoint (k := E') (𝕂 := E') v := by
    apply PrimeSpectrum.ext
    ext f
    change MvPolynomial.aeval (fun i => (v i : Res M)) f = 0 ↔ MvPolynomial.aeval v f = 0
    have haeval : MvPolynomial.aeval (fun i => (v i : Res M)) f =
        algebraMap E' (Res M) (MvPolynomial.aeval v f) := by
      change MvPolynomial.eval₂ (algebraMap E' (Res M)) (algebraMap E' (Res M) ∘ v) f =
        algebraMap E' (Res M) (MvPolynomial.eval₂ (RingHom.id E') v f)
      rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
      rfl
    rw [haeval]
    exact map_eq_zero_iff (algebraMap E' (Res M)) (algebraMap E' (Res M)).injective
  rwa [hpt]

end LaurentSetting

end SpecializingHK.PaperIII.Section4
