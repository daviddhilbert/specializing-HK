import SpecializingHK.PaperIII.Section4.Realization
import SpecializingHK.PaperIII.Section3.Discs

/-!
# Auxiliary lemmas for `Section4.Values`: setup, `resClass` arithmetic, and Propositions 4.6 (1)–(2)

This file establishes:
* Basic order, arithmetic and base-definability (`GammaNamed`) properties of `L.vt` and `L.ratValue`.
* Bridge lemmas connecting `L.muK`, `L.muKRC` and `L.evZ` through `L.theorem_4_5`.
* `K_0(Var_k)` class computations for standard residue sets (`∅`, points, `𝔸^1`, `𝔾_m`, disjoint
  unions) and `k`-rationality of `K`-definable singletons in `𝕂`.
* Evaluations of `L.evZ` on `weightedUnit`, constant-`1` charts, `pointRES` and `torusRES`.
* Proofs of Proposition 4.6 (1), Proposition 4.6 (2), and invertibility of `𝐨_0` in `KRC_K`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language AlgebraicGeometry CategoryTheory Topology
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open DiamondIntegral.Section4 DiamondIntegral.Section4.RVMeasuredCharts
open DiamondIntegral.Section4.RVBoundedCharts
open DiamondIntegral.Section5
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperIII.Section3
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ### `LRV` helper terms for `GammaNamed` -/

section LRVPowerTerms

private def lrvRVOne {α : Type} : LRV.Term α := Term.func Fn.rvOne Fin.elim0
private def lrvRVZero {α : Type} : LRV.Term α := Term.func Fn.rvZero Fin.elim0
private def lrvRVMul {α : Type} (a b : LRV.Term α) : LRV.Term α := Term.func Fn.rvMul ![a, b]

private def lrvRVPow {α : Type} (a : LRV.Term α) : ℕ → LRV.Term α
  | 0 => lrvRVOne
  | n + 1 => lrvRVMul (lrvRVPow a n) a

private def lrvRVLe {α : Type} (a b : LRV.Term α) : LRV.Formula α :=
  Relations.formula₂ Rel.rvLe a b

private def lrvMemRV {α : Type} (a : LRV.Term α) : LRV.Formula α :=
  Relations.formula₁ Rel.memRV a

private theorem realize_lrvRVOne {M α : Type} [LRV.Structure M] (z : α → M) :
    (lrvRVOne : LRV.Term α).realize z = iRVOne := by
  change Structure.funMap (L := LRV) Fn.rvOne _ = Structure.funMap (L := LRV) Fn.rvOne _
  congr
  funext i
  exact i.elim0

private theorem realize_lrvRVZero {M α : Type} [LRV.Structure M] (z : α → M) :
    (lrvRVZero : LRV.Term α).realize z = iRVZero := by
  change Structure.funMap (L := LRV) Fn.rvZero _ = Structure.funMap (L := LRV) Fn.rvZero _
  congr
  funext i
  exact i.elim0

private theorem realize_lrvRVMul {M α : Type} [LRV.Structure M] (a b : LRV.Term α) (z : α → M) :
    (lrvRVMul a b).realize z = iRVMul (a.realize z) (b.realize z) :=
  Term.realize_functions_apply₂ (L := LRV) (f := Fn.rvMul) (t₁ := a) (t₂ := b) (v := z)

private theorem realize_lrvRVLe {M α : Type} [LRV.Structure M] (a b : LRV.Term α) (z : α → M) :
    (lrvRVLe a b).Realize z ↔ iLe (a.realize z) (b.realize z) :=
  Formula.realize_rel₂ (L := LRV) (R := Rel.rvLe) (t₁ := a) (t₂ := b) (v := z)

private theorem realize_lrvMemRV {M α : Type} [LRV.Structure M] (a : LRV.Term α) (z : α → M) :
    (lrvMemRV a).Realize z ↔ iRV (a.realize z) :=
  Formula.realize_rel₁ (L := LRV) (R := Rel.memRV) (t := a) (v := z)

private theorem realize_lrvRVPow {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (a : LRV.Term α) (z : α → M) (u : CanonicalRV.RVSort M) (hu : a.realize z = u.val) :
    ∀ n : ℕ, (lrvRVPow a n).realize z = (u ^ n).val
  | 0 => by rw [lrvRVPow, realize_lrvRVOne, pow_zero, RVOperations.one_val]
  | n + 1 => by
      rw [lrvRVPow, realize_lrvRVMul, realize_lrvRVPow a z u hu n, hu, pow_succ, RVOperations.mul_val]

private theorem rv_zpow_mem_sub {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (T : LRV.Substructure M) {u : CanonicalRV.RVSort M} (hu : u.val ∈ (T : Set M)) (r : ℤ) :
    (u ^ r).val ∈ (T : Set M) := by
  have h1 : (1 : CanonicalRV.RVSort M).val ∈ (T : Set M) := by
    rw [RVOperations.one_val]
    exact T.fun_mem Fn.rvOne Fin.elim0 (fun i => i.elim0)
  have hmul : ∀ x y : CanonicalRV.RVSort M, x.val ∈ (T : Set M) → y.val ∈ (T : Set M) →
      (x * y).val ∈ (T : Set M) := fun x y hx hy => by
    rw [RVOperations.mul_val]
    exact T.fun_mem Fn.rvMul ![x.val, y.val] (fun i => by fin_cases i <;> assumption)
  have hinv : ∀ x : CanonicalRV.RVSort M, x.val ∈ (T : Set M) → (x⁻¹).val ∈ (T : Set M) :=
    fun x hx => by
      rw [RVOperations.inv_val]
      exact T.fun_mem Fn.rvInv ![x.val] (fun i => by fin_cases i; exact hx)
  have hpow : ∀ n : ℕ, (u ^ n).val ∈ (T : Set M) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact h1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hu
  cases r with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow n
  | negSucc n => rw [zpow_negSucc]; exact hinv _ (hpow (n + 1))

end LRVPowerTerms

/-! ### `K0` / `KL` / `resClass` arithmetic -/

section ResClassArithmetic

variable {k : Type} [Field k]

/-- `𝕃^0 = 1` in `𝐊_D` (or `𝐊^exp_D`). -/
theorem KL_zero_v (D : ConsSet k) (e : Bool) : KL D e 0 = 1 := by
  rw [KL, KR.L, Lam.L_zero]
  rfl

/-- `𝕃^1 = ι(𝕃)` in `𝐊_D` (or `𝐊^exp_D`). -/
theorem KL_one_eq_Kι_L (D : ConsSet k) (e : Bool) :
    KL D e 1 = Kι D e (K0.L D e) := by
  rw [KL, KR.L_one, K0.algebraMap_X]

/-- `K_0(Var_k)` class of the empty constructible set in `𝔸^m_k` is `0`. -/
theorem consClass_empty (m : ℕ) :
    K0.consClass (e := false) (⟨m, ∅, IsConstructible.empty⟩ : ConsSet k).toPt = 0 := by
  let C : ConsSet k := ⟨m, ∅, IsConstructible.empty⟩
  rw [K0.consClass, K0.one_eq_partition C.partition C.partition_subset, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [K0.push_cls]
  apply K0.cls_empty
  refine ⟨fun x => ?_⟩
  let x' : reducedLocallyClosedScheme (C.partition.piece i) (C.partition.locallyClosed i) := x
  have hx : reducedLocallyClosedInclusion (C.partition.piece i) (C.partition.locallyClosed i) x' ∈
      Set.range (reducedLocallyClosedInclusion (C.partition.piece i) (C.partition.locallyClosed i)) :=
    Set.mem_range_self x'
  rw [reducedLocallyClosedInclusion_range] at hx
  exact C.partition_subset i hx

/-- `K_0(Var_k)` class of the point `𝔸^0_k` is `1`. -/
theorem consClass_pt :
    K0.consClass (e := false) (ConsSet.pt k).toPt = 1 := by
  let P := (ConsSet.pt k).partition
  have hhom : (ConsSet.pt k).toPt.hom = 𝟙 (Aff k 0) := by
    have : IsIso (affStr k 0) := inferInstance
    apply (cancel_mono (affStr k 0)).mp
    exact (ConsSet.pt k).toPt.over.trans (Category.id_comp _).symm
  rw [K0.consClass]
  have h1 : (1 : K0Var (ConsSet.pt k)) = ∑ i : P.index, K0.cls ((ConsSet.pt k).pieceAdm false i) :=
    K0.one_eq_partition P (ConsSet.pt k).partition_subset
  calc K0.push (ConsSet.pt k).toPt (1 : K0Var (ConsSet.pt k))
      = K0.push (ConsSet.pt k).toPt
          (∑ i : P.index, K0.cls ((ConsSet.pt k).pieceAdm false i)) := congrArg _ h1
    _ = ∑ i : P.index, K0.push (ConsSet.pt k).toPt (K0.cls ((ConsSet.pt k).pieceAdm false i)) :=
          map_sum _ _ _
    _ = ∑ i : P.index, K0.cls ((ConsSet.pt k).pieceAdm false i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [K0.push_cls]
          apply K0.cls_iso
          refine RelVar.Iso.mk (Iso.refl _) ?_ ?_
          · change 𝟙 _ ≫ ((ConsSet.pt k).pieceAdm false i).1.map =
              ((ConsSet.pt k).pieceAdm false i).1.map ≫ (ConsSet.pt k).toPt.hom
            rw [Category.id_comp, hhom]
            exact (Category.comp_id _).symm
          · rfl
    _ = 1 := h1.symm

/-- `K_0(Var_k)` class is additive on disjoint constructible sets in `𝔸^m_k`. -/
theorem consClass_union_disjoint {m : ℕ} {Z₁ Z₂ : Set (Aff k m)}
    (hZ₁ : IsConstructible Z₁) (hZ₂ : IsConstructible Z₂) (hdisj : Disjoint Z₁ Z₂) :
    K0.consClass (e := false) (⟨m, Z₁ ∪ Z₂, hZ₁.union hZ₂⟩ : ConsSet k).toPt =
      K0.consClass (e := false) (⟨m, Z₁, hZ₁⟩ : ConsSet k).toPt +
        K0.consClass (e := false) (⟨m, Z₂, hZ₂⟩ : ConsSet k).toPt := by
  let C₁ : ConsSet k := ⟨m, Z₁, hZ₁⟩
  let C₂ : ConsSet k := ⟨m, Z₂, hZ₂⟩
  let C₁₂ : ConsSet k := ⟨m, Z₁ ∪ Z₂, hZ₁.union hZ₂⟩
  let P₁ := C₁.partition
  let P₂ := C₂.partition
  let P₁₂ : C₁₂.Partition :=
    { index := P₁.index ⊕ P₂.index
      piece := Sum.elim P₁.piece P₂.piece
      locallyClosed := fun l => Sum.casesOn l P₁.locallyClosed P₂.locallyClosed
      partition := fun x => by
        change x ∈ Z₁ ∪ Z₂ ↔ _
        constructor
        · rintro (hx | hx)
          · obtain ⟨i, hi, huniq⟩ := (P₁.partition x).mp hx
            refine ⟨Sum.inl i, hi, ?_⟩
            rintro (j | j) hj
            · exact congrArg Sum.inl (huniq j hj)
            · exact False.elim ((Set.disjoint_left.mp hdisj) hx (C₂.partition_subset j hj))
          · obtain ⟨j, hj, huniq⟩ := (P₂.partition x).mp hx
            refine ⟨Sum.inr j, hj, ?_⟩
            rintro (i | i) hi
            · exact False.elim ((Set.disjoint_left.mp hdisj) (C₁.partition_subset i hi) hx)
            · exact congrArg Sum.inr (huniq i hi)
        · rintro ⟨i | j, h, _⟩
          · exact Or.inl (C₁.partition_subset i h)
          · exact Or.inr (C₂.partition_subset j h) }
  have hsub : ∀ l : P₁₂.index, P₁₂.piece l ⊆ C₁₂.carrier := by
    rintro (i | j) x hx
    · exact Or.inl (C₁.partition_subset i hx)
    · exact Or.inr (C₂.partition_subset j hx)
  rw [K0.consClass, K0.consClass, K0.consClass,
    K0.one_eq_partition P₁₂ hsub,
    K0.one_eq_partition P₁ C₁.partition_subset,
    K0.one_eq_partition P₂ C₂.partition_subset,
    map_sum, map_sum, map_sum, Fintype.sum_sum_type]
  rfl

/-- `𝔸^1_k` as an admissible variety over `Spec k` with phase `0`. -/
private def lineAdm (k : Type) [Field k] : Adm (ConsSet.pt k) false :=
  ⟨RelVar.mk (Variety.line (k := k)) (ConsSet.univ k 1).toPt.hom (ConsSet.univ k 1).toPt.over
    (fun _ => Set.mem_univ _) 0, Or.inr rfl⟩

/-- `K_0(Var_k)` class of `𝔸^1_k` equals `K0.L (ConsSet.pt k) false`. -/
theorem consClass_univ_one :
    K0.consClass (e := false) (ConsSet.univ k 1).toPt = K0.L (ConsSet.pt k) false := by
  let U := ConsSet.univ k 1
  have hU : K0.consClass (e := false) U.toPt = K0.cls (lineAdm k) := by
    rw [K0.consClass, K0.one_eq_partition U.partition U.partition_subset, map_sum]
    let f : ∀ i : U.partition.index,
        RelVar.Hom ((U.pieceAdm false i).push U.toPt).1 (lineAdm k).1 := fun i =>
      RelVar.Hom.mk (reducedLocallyClosedInclusion (U.partition.piece i) (U.partition.locallyClosed i))
        rfl (by
          change ((reducedLocallyClosedInclusion _ _).appTop).hom (0 : Γ(Aff k 1, ⊤)) = 0
          exact map_zero _)
    have hf (i : U.partition.index) : IsImmersion (f i).hom :=
      reducedLocallyClosedInclusion_isImmersion (U.partition.piece i) (U.partition.locallyClosed i)
    have hsum : ∑ i : U.partition.index, K0.push U.toPt (K0.cls (U.pieceAdm false i)) =
        ∑ i : U.partition.index, K0.cls ((U.pieceAdm false i).push U.toPt) :=
      Finset.sum_congr rfl fun i _ => K0.push_cls U.toPt _
    refine hsum.trans ?_
    symm
    exact K0.cls_immersed_partition (lineAdm k) (fun i => (U.pieceAdm false i).push U.toPt) f
      (fun x => by
        have hx := (U.partition.partition x).mp (Set.mem_univ x)
        refine (existsUnique_congr fun i => ?_).mp hx
        change x ∈ U.partition.piece i ↔
          x ∈ Set.range (reducedLocallyClosedInclusion (U.partition.piece i)
            (U.partition.locallyClosed i))
        rw [reducedLocallyClosedInclusion_range])
  rw [hU]
  have hL : K0.L (ConsSet.pt k) false =
      K0.cls (⟨(ConsSet.ptAdm k false).1.timesLine0,
        RelVar.timesLine0_admissible _ (ConsSet.ptAdm k false).2⟩ : Adm (ConsSet.pt k) false) := by
    have h1 := K0.L_mul_cls (ConsSet.ptAdm k false)
    rw [← K0.one_pt_eq_cls k false, mul_one] at h1
    exact h1
  rw [hL]
  let Y0 := (ConsSet.ptAdm k false).1
  let pr2 : Y0.timesLine0.Y.X ⟶ Aff k 1 := reducedPullbackSnd Y0.Y.str (affStr k 1)
  have h_iso0 : IsIso (affStr k 0) := inferInstance
  let inv0 : Spec (CommRingCat.of k) ⟶ Aff k 0 := inv (affStr k 0)
  have hinv0 : affStr k 1 ≫ inv0 ≫ affStr k 0 = affStr k 1 := by
    rw [IsIso.inv_hom_id, Category.comp_id]
  let sec : Aff k 1 ⟶ Y0.timesLine0.Y.X :=
    reducedPullbackLift (Y0.Y.str) (affStr k 1) (affStr k 1 ≫ inv0) (𝟙 (Aff k 1))
      (by rw [Category.assoc]; exact hinv0.trans (Category.id_comp _).symm)
  have hsec_pr2 : sec ≫ pr2 = 𝟙 (Aff k 1) :=
    reducedPullbackLift_snd _ _ _ _ _
  have hpr2_sec : pr2 ≫ sec = 𝟙 Y0.timesLine0.Y.X := by
    apply reducedPullback_hom_ext Y0.Y.str (affStr k 1)
    · rw [Category.assoc, reducedPullbackLift_fst, Category.id_comp]
      apply (cancel_mono (affStr k 0)).mp
      rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact (reducedPullback_condition Y0.Y.str (affStr k 1)).symm
    · rw [Category.assoc, reducedPullbackLift_snd, Category.comp_id, Category.id_comp]
  let eiso : Aff k 1 ≅ Y0.timesLine0.Y.X := ⟨sec, pr2, hsec_pr2, hpr2_sec⟩
  apply K0.cls_iso
  refine RelVar.Iso.mk eiso ?_ ?_
  · apply (cancel_mono (affStr k 0)).mp
    change (sec ≫ Y0.timesLine0.map) ≫ affStr k 0 = (lineAdm k).1.map ≫ affStr k 0
    rw [Category.assoc]
    have hov1 : Y0.timesLine0.map ≫ affStr k 0 = Y0.timesLine0.Y.str := Y0.timesLine0.over
    have hov2 : (lineAdm k).1.map ≫ affStr k 0 = affStr k 1 := (lineAdm k).1.over
    rw [hov1, hov2]
    change sec ≫ reducedPullbackFst Y0.Y.str (affStr k 1) ≫ Y0.Y.str = affStr k 1
    rw [← Category.assoc, reducedPullbackLift_fst, Category.assoc]
    exact hinv0
  · change (sec.appTop).hom ((reducedPullbackFst Y0.Y.str (affStr k 1)).appTop.hom
      (0 : Γ(Aff k 0, ⊤))) = 0
    rw [map_zero, map_zero]

end ResClassArithmetic

section ResidueSetClasses

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] [Algebra k (Res M)]
variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
variable (B : LRV.Substructure M)
variable (hB : (residueParameterField B : Set (Res M)) = Set.range (algebraMap k (Res M)))

/-- `Set.univ : Set (Fin m → Res M)` is `ResDef`. -/
theorem resDef_univ_v (S : Set M) (m : ℕ) : ResDef S (Set.univ : Set (Fin m → Res M)) :=
  ⟨DefSet.univ (rawRVSpace (M := M) m) S, rfl⟩

/-- `∅ : Set (Fin m → Res M)` is `ResDef`. -/
theorem resDef_empty_v (S : Set M) (m : ℕ) : ResDef S (∅ : Set (Fin m → Res M)) :=
  ⟨DefSet.empty (rawRVSpace (M := M) m) S, by ext x; simp [DefSet.empty]⟩

/-- `ResDef` is closed under union. -/
theorem resDef_union_v {S : Set M} {m : ℕ} {Y₁ Y₂ : Set (Fin m → Res M)}
    (h₁ : ResDef S Y₁) (h₂ : ResDef S Y₂) : ResDef S (Y₁ ∪ Y₂) := by
  obtain ⟨A₁, rfl⟩ := h₁
  obtain ⟨A₂, rfl⟩ := h₂
  refine ⟨⟨A₁.carrier ∪ A₂.carrier, ?_⟩, ?_⟩
  · change S.Definable LRV ((rawRVSpace (M := M) m).preimage (A₁.carrier ∪ A₂.carrier))
    have hpre : (rawRVSpace (M := M) m).preimage (A₁.carrier ∪ A₂.carrier) =
        (rawRVSpace (M := M) m).preimage A₁.carrier ∪ (rawRVSpace (M := M) m).preimage A₂.carrier := by
      ext z
      change (∃ h, (rawRVSpace (M := M) m).decode ⟨z, h⟩ ∈ A₁.carrier ∪ A₂.carrier) ↔
        (∃ h, (rawRVSpace (M := M) m).decode ⟨z, h⟩ ∈ A₁.carrier) ∨
        (∃ h, (rawRVSpace (M := M) m).decode ⟨z, h⟩ ∈ A₂.carrier)
      constructor
      · rintro ⟨h, h1 | h2⟩
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h, h1⟩ | ⟨h, h2⟩)
        · exact ⟨h, Or.inl h1⟩
        · exact ⟨h, Or.inr h2⟩
    rw [hpre]
    exact Set.Definable.union A₁.definable A₂.definable
  · ext x
    simp

/-- `ResDef` is closed under finite indexed unions. -/
theorem resDef_biUnion {S : Set M} {m : ℕ} {ι : Type*} (s : Finset ι)
    (Y : ι → Set (Fin m → Res M)) (hY : ∀ i ∈ s, ResDef S (Y i)) :
    ResDef S (⋃ i ∈ s, Y i) := by
  induction s using Finset.induction_on with
  | empty =>
      simpa using resDef_empty_v S m
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      exact resDef_union_v (hY a (Finset.mem_insert_self a s))
        (ih fun i hi => hY i (Finset.mem_insert_of_mem hi))

include hc h00 in
/-- `resClass` does not depend on the proof of `ResDef`, and agrees on equal sets. -/
theorem resClass_congr_v {m : ℕ} {Y₁ Y₂ : Set (Fin m → Res M)} (heq : Y₁ = Y₂)
    (h₁ : ResDef (B : Set M) Y₁) (h₂ : ResDef (B : Set M) Y₂) :
    resClass hc h00 B hB Y₁ h₁ = resClass hc h00 B hB Y₂ h₂ := by
  subst heq
  rfl

include hc h00 in
/-- The class of `∅ ⊆ 𝕂^m` is `0`. -/
theorem resClass_empty_v {m : ℕ} (h : ResDef (B : Set M) (∅ : Set (Fin m → Res M))) :
    resClass hc h00 B hB (∅ : Set (Fin m → Res M)) h = 0 := by
  have : CharZero (Res M) := res_charZero h00
  have hk := resDef_kdef hc B hB h
  have hZ := (Classical.choose_spec (lemma_4_1_1 hc h00 B hB ∅ h).2).1.2
  unfold resClass resSet
  rw [← defClass_ptDefOver (k := k) (𝕂 := Res M) hk _ _ hZ,
    defClass_ptDefOver (k := k) (𝕂 := Res M) hk ∅ IsConstructible.empty (fun _ => Iff.rfl)]
  exact consClass_empty m

include hc h00 in
/-- The class of `Set.univ : Set (Fin 0 → Res M)` is `1`. -/
theorem resClass_univ_zero_v (h : ResDef (B : Set M) (Set.univ : Set (Fin 0 → Res M))) :
    resClass hc h00 B hB (Set.univ : Set (Fin 0 → Res M)) h = 1 := by
  have : CharZero (Res M) := res_charZero h00
  have hk := resDef_kdef hc B hB h
  have hZ := (Classical.choose_spec (lemma_4_1_1 hc h00 B hB Set.univ h).2).1.2
  unfold resClass resSet
  rw [← defClass_ptDefOver (k := k) (𝕂 := Res M) hk _ _ hZ,
    defClass_ptDefOver (k := k) (𝕂 := Res M) hk Set.univ IsConstructible.univ (fun _ => Iff.rfl)]
  exact consClass_pt

include hc h00 in
/-- The class of `Set.univ : Set (Fin 1 → Res M)` is `𝕃`. -/
theorem resClass_univ_one_v (h : ResDef (B : Set M) (Set.univ : Set (Fin 1 → Res M))) :
    resClass hc h00 B hB (Set.univ : Set (Fin 1 → Res M)) h = K0.L (ConsSet.pt k) false := by
  have : CharZero (Res M) := res_charZero h00
  have hk := resDef_kdef hc B hB h
  have hZ := (Classical.choose_spec (lemma_4_1_1 hc h00 B hB Set.univ h).2).1.2
  unfold resClass resSet
  rw [← defClass_ptDefOver (k := k) (𝕂 := Res M) hk _ _ hZ,
    defClass_ptDefOver (k := k) (𝕂 := Res M) hk Set.univ IsConstructible.univ (fun _ => Iff.rfl)]
  exact consClass_univ_one

include hc h00 in
/-- Any `ResDef` singleton `{a} ⊆ 𝕂^m` has class `1`. -/
theorem resClass_singleton {m : ℕ} (a : Fin m → Res M)
    (ha : ResDef (B : Set M) ({a} : Set (Fin m → Res M))) :
    resClass hc h00 B hB ({a} : Set (Fin m → Res M)) ha = 1 := by
  let h0 : ResDef (B : Set M) (Set.univ : Set (Fin 0 → Res M)) := resDef_univ_v (B : Set M) 0
  let e : ({a} : Set (Fin m → Res M)) ≃ (Set.univ : Set (Fin 0 → Res M)) :=
    { toFun := fun _ => ⟨Fin.elim0, Set.mem_univ _⟩
      invFun := fun _ => ⟨a, Set.mem_singleton a⟩
      left_inv := fun y => Subtype.ext y.property.symm
      right_inv := fun y => Subtype.ext (Subsingleton.elim _ _) }
  have hgraph : ResDef (B : Set M)
      {w : Fin (m + 0) → Res M | ∃ y : ({a} : Set (Fin m → Res M)), w = Fin.append y.1 (e y).1} := by
    have heq : {w : Fin (m + 0) → Res M | ∃ y : ({a} : Set (Fin m → Res M)),
        w = Fin.append y.1 (e y).1} = ({a} : Set (Fin m → Res M)) := by
      ext w
      constructor
      · rintro ⟨⟨y, hy⟩, rfl⟩
        have hy' : y = a := hy
        subst hy'
        funext i
        exact Fin.append_left y Fin.elim0 i
      · intro hw
        have hw' : w = a := hw
        rw [hw']
        refine ⟨⟨a, Set.mem_singleton a⟩, ?_⟩
        funext i
        exact (Fin.append_left a Fin.elim0 i).symm
    rw [heq]
    exact ha
  exact (lemma_4_1_2 hc h00 B hB {a} ha Set.univ h0 e hgraph).trans
    (resClass_univ_zero_v hc h00 B hB h0)

include hc h00 in
/-- `resClass` is additive on disjoint `ResDef` unions. -/
theorem resClass_union_disjoint_v {m : ℕ} {Y₁ Y₂ : Set (Fin m → Res M)}
    (h₁ : ResDef (B : Set M) Y₁) (h₂ : ResDef (B : Set M) Y₂)
    (hdisj : Disjoint Y₁ Y₂) (h12 : ResDef (B : Set M) (Y₁ ∪ Y₂)) :
    resClass hc h00 B hB (Y₁ ∪ Y₂) h12 =
      resClass hc h00 B hB Y₁ h₁ + resClass hc h00 B hB Y₂ h₂ := by
  have : CharZero (Res M) := res_charZero h00
  let Z₁ := (resSet hc h00 B hB Y₁ h₁).carrier
  let Z₂ := (resSet hc h00 B hB Y₂ h₂).carrier
  have hZc₁ : IsConstructible Z₁ := (resSet hc h00 B hB Y₁ h₁).isConstructible
  have hZc₂ : IsConstructible Z₂ := (resSet hc h00 B hB Y₂ h₂).isConstructible
  have hpt₁ : ∀ x : Fin m → Res M, x ∈ Y₁ ↔ tuplePoint (k := k) x ∈ Z₁ :=
    (Classical.choose_spec (lemma_4_1_1 hc h00 B hB Y₁ h₁).2).1.2
  have hpt₂ : ∀ x : Fin m → Res M, x ∈ Y₂ ↔ tuplePoint (k := k) x ∈ Z₂ :=
    (Classical.choose_spec (lemma_4_1_1 hc h00 B hB Y₂ h₂).2).1.2
  have hdisjZ : Disjoint Z₁ Z₂ := by
    rw [Set.disjoint_iff_inter_eq_empty]
    apply constructible_eq_of_tuplePoints (k := k) (𝕂 := Res M) (Z₁ ∩ Z₂) ∅
      (hZc₁.inter hZc₂) IsConstructible.empty
    intro x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, ← hpt₁ x, ← hpt₂ x]
    exact fun ⟨hx₁, hx₂⟩ => Set.disjoint_left.mp hdisj hx₁ hx₂
  have hpt₁₂ : ∀ x : Fin m → Res M, x ∈ Y₁ ∪ Y₂ ↔ tuplePoint (k := k) x ∈ Z₁ ∪ Z₂ :=
    fun x => or_congr (hpt₁ x) (hpt₂ x)
  have huniq := (Classical.choose_spec (lemma_4_1_1 hc h00 B hB (Y₁ ∪ Y₂) h12).2).2
    (Z₁ ∪ Z₂) ⟨hZc₁.union hZc₂, hpt₁₂⟩
  have hsetEq : resSet hc h00 B hB (Y₁ ∪ Y₂) h12 = ⟨m, Z₁ ∪ Z₂, hZc₁.union hZc₂⟩ := by
    unfold resSet
    congr 1
    exact huniq.symm
  unfold resClass
  rw [hsetEq]
  exact consClass_union_disjoint hZc₁ hZc₂ hdisjZ

include hc h00 in
/-- `resClass` is additive on finite pairwise disjoint `ResDef` unions. -/
theorem resClass_biUnion_pairwiseDisjoint {m : ℕ} {ι : Type*} (s : Finset ι)
    (Y : ι → Set (Fin m → Res M)) (hY : ∀ i, ResDef (B : Set M) (Y i))
    (hdisj : (s : Set ι).PairwiseDisjoint Y)
    (hU : ResDef (B : Set M) (⋃ i ∈ s, Y i)) :
    resClass hc h00 B hB (⋃ i ∈ s, Y i) hU =
      ∑ i ∈ s, resClass hc h00 B hB (Y i) (hY i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have hemp : (⋃ i ∈ (∅ : Finset ι), Y i) = ∅ := by simp
      exact (resClass_congr_v hc h00 B hB hemp hU (resDef_empty_v _ m)).trans
        (resClass_empty_v hc h00 B hB _)
  | insert a s ha ih =>
      have hU_s : ResDef (B : Set M) (⋃ i ∈ s, Y i) := resDef_biUnion s Y (fun i _ => hY i)
      have hdisj_s : (s : Set ι).PairwiseDisjoint Y :=
        hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
      have hdisj_a : Disjoint (Y a) (⋃ i ∈ s, Y i) := by
        rw [Set.disjoint_iUnion₂_right]
        intro i hi
        exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h => ha (h ▸ hi))
      have hEq : (⋃ i ∈ insert a s, Y i) = Y a ∪ ⋃ i ∈ s, Y i := Finset.set_biUnion_insert a s Y
      rw [resClass_congr_v hc h00 B hB hEq hU (resDef_union_v (hY a) hU_s),
        resClass_union_disjoint_v hc h00 B hB (hY a) hU_s hdisj_a _,
        ih hdisj_s hU_s, Finset.sum_insert ha]

/-- `{![0]} ⊆ 𝕂^1` is `ResDef`. -/
theorem resDef_singleton_zero (S : Set M) :
    ResDef S ({![0]} : Set (Fin 1 → Res M)) := by
  let φ : LRV.Formula (Fin 1) := lrvMemRV (Term.var 0) ⊓ (Term.var 0).equal lrvRVZero
  have hφ : S.Definable LRV {z : Fin 1 → M | φ.Realize z} :=
    (Set.empty_definable_iff.mpr ⟨φ, rfl⟩).mono (Set.empty_subset _)
  refine ⟨⟨{u : Fin 1 → CanonicalRV.RVSort M | u 0 = 0}, ?_⟩, ?_⟩
  · change S.Definable LRV ((rawRVSpace (M := M) 1).preimage _)
    have heq : (rawRVSpace (M := M) 1).preimage {u : Fin 1 → CanonicalRV.RVSort M | u 0 = 0} =
        {z : Fin 1 → M | φ.Realize z} := by
      apply Set.ext
      intro (z : Fin 1 → M)
      simp only [φ, Formula.realize_inf, Formula.realize_equal,
        realize_lrvMemRV, realize_lrvRVZero, Term.realize_var]
      constructor
      · rintro ⟨hz, h0⟩
        have hval := congrArg Subtype.val h0
        rw [RVOperations.zero_val] at hval
        have hd : rvValues ((rawRVSpace (M := M) 1).decode ⟨z, hz⟩) 0 = z 0 :=
          congrFun (SpecialTransformations.Section4.rvValues_decode (M := M) ⟨z, hz⟩) 0
        refine ⟨by rw [← hd]; exact (((rawRVSpace (M := M) 1).decode ⟨z, hz⟩) 0).property, ?_⟩
        exact hd.symm.trans hval
      · rintro ⟨hRV, h0⟩
        let u : Fin 1 → CanonicalRV.RVSort M := fun i => ⟨z i, by rw [Subsingleton.elim i 0]; exact hRV⟩
        have huz : rvValues u = z := funext fun i => rfl
        have hz : z ∈ (rawRVSpace (M := M) 1).domain := ⟨u, huz⟩
        refine ⟨hz, ?_⟩
        have hdec : (rawRVSpace (M := M) 1).decode ⟨z, hz⟩ = u := by
          apply rvValues_injective
          exact (SpecialTransformations.Section4.rvValues_decode ⟨z, hz⟩).trans huz.symm
        change ((rawRVSpace (M := M) 1).decode ⟨z, hz⟩) 0 = 0
        rw [hdec]
        apply Subtype.ext
        rw [RVOperations.zero_val]
        exact h0
    rw [heq]
    exact hφ
  · ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, residueRV_eq_zero]
    constructor
    · intro hx; rw [hx]; rfl
    · intro hx; funext i; rw [Subsingleton.elim i 0]; exact hx

/-- `{x : Fin 1 → Res M | x 0 ≠ 0}` is `ResDef`. -/
theorem resDef_torus_one (S : Set M) :
    ResDef S {x : Fin 1 → Res M | x 0 ≠ 0} := by
  let φ : LRV.Formula (Fin 1) := lrvMemRV (Term.var 0) ⊓ ∼((Term.var 0).equal lrvRVZero)
  have hφ : S.Definable LRV {z : Fin 1 → M | φ.Realize z} :=
    (Set.empty_definable_iff.mpr ⟨φ, rfl⟩).mono (Set.empty_subset _)
  refine ⟨⟨{u : Fin 1 → CanonicalRV.RVSort M | u 0 ≠ 0}, ?_⟩, ?_⟩
  · change S.Definable LRV ((rawRVSpace (M := M) 1).preimage _)
    have heq : (rawRVSpace (M := M) 1).preimage {u : Fin 1 → CanonicalRV.RVSort M | u 0 ≠ 0} =
        {z : Fin 1 → M | φ.Realize z} := by
      apply Set.ext
      intro (z : Fin 1 → M)
      simp only [φ, Formula.realize_inf, Formula.realize_not,
        Formula.realize_equal, realize_lrvMemRV, realize_lrvRVZero, Term.realize_var]
      constructor
      · rintro ⟨hz, hne⟩
        have hd : rvValues ((rawRVSpace (M := M) 1).decode ⟨z, hz⟩) 0 = z 0 :=
          congrFun (SpecialTransformations.Section4.rvValues_decode (M := M) ⟨z, hz⟩) 0
        refine ⟨by rw [← hd]; exact (((rawRVSpace (M := M) 1).decode ⟨z, hz⟩) 0).property, fun h0 => hne ?_⟩
        apply Subtype.ext
        rw [RVOperations.zero_val]
        exact hd.trans h0
      · rintro ⟨hRV, hne⟩
        let u : Fin 1 → CanonicalRV.RVSort M := fun i => ⟨z i, by rw [Subsingleton.elim i 0]; exact hRV⟩
        have huz : rvValues u = z := funext fun i => rfl
        have hz : z ∈ (rawRVSpace (M := M) 1).domain := ⟨u, huz⟩
        refine ⟨hz, ?_⟩
        have hdec : (rawRVSpace (M := M) 1).decode ⟨z, hz⟩ = u := by
          apply rvValues_injective
          exact (SpecialTransformations.Section4.rvValues_decode ⟨z, hz⟩).trans huz.symm
        change ((rawRVSpace (M := M) 1).decode ⟨z, hz⟩) 0 ≠ 0
        rw [hdec]
        intro h0
        have hval := congrArg Subtype.val h0
        rw [RVOperations.zero_val] at hval
        exact hne hval
    rw [heq]
    exact hφ
  · ext x
    simp only [Set.mem_ofPred_eq, residueRV_ne_zero]

include hc h00 in
/-- The class of `𝕂^\times = {x : Fin 1 → 𝕂 | x 0 ≠ 0}` is `𝕃 - 1`. -/
theorem resClass_torus_one (h : ResDef (B : Set M) {x : Fin 1 → Res M | x 0 ≠ 0}) :
    resClass hc h00 B hB {x : Fin 1 → Res M | x 0 ≠ 0} h = K0.L (ConsSet.pt k) false - 1 := by
  have h0 := resDef_singleton_zero (B : Set M)
  have huniv := resDef_univ_v (B : Set M) 1
  have hEq : (Set.univ : Set (Fin 1 → Res M)) = {![0]} ∪ {x : Fin 1 → Res M | x 0 ≠ 0} := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, true_iff]
    by_cases hx : x 0 = 0
    · left; funext i; rw [Subsingleton.elim i 0]; exact hx
    · right; exact hx
  have hdisj : Disjoint ({![0]} : Set (Fin 1 → Res M)) {x | x 0 ≠ 0} := by
    rw [Set.disjoint_singleton_left]
    simp
  have hsum := resClass_union_disjoint_v hc h00 B hB h0 h hdisj (resDef_union_v h0 h)
  rw [← resClass_congr_v hc h00 B hB hEq huniv (resDef_union_v h0 h),
    resClass_univ_one_v hc h00 B hB huniv, resClass_singleton hc h00 B hB ![0] h0] at hsum
  exact eq_sub_of_add_eq' hsum.symm

/-- If a singleton `{![a]} ⊆ 𝕂^1` is uniquely cut out by its `tuplePoint` over a char-0 field `k`,
then `a ∈ Set.range (algebraMap k (Res M))`. -/
theorem mem_range_algebraMap_of_tuplePoint_unique {a : Res M}
    (huniq : ∀ b : Res M, tuplePoint (k := k) ![b] = tuplePoint (k := k) ![a] → b = a) :
    a ∈ Set.range (algebraMap k (Res M)) := by
  have htp_eq : ∀ b : Res M, tuplePoint (k := k) ![b] = tuplePoint (k := k) ![a] ↔
      ∀ p : Polynomial k, Polynomial.aeval b p = 0 ↔ Polynomial.aeval a p = 0 := by
    intro b
    let e : MvPolynomial (Fin 1) k ≃ₐ[k] Polynomial k := MvPolynomial.uniqueAlgEquiv k (Fin 1)
    have he_eval (c : Res M) (f : MvPolynomial (Fin 1) k) :
        MvPolynomial.aeval ![c] f = Polynomial.aeval c (e f) := by
      induction f using MvPolynomial.induction_on with
      | C r => simp [e]
      | add f g hf hg => simp [map_add, hf, hg]
      | mul_X f i hf =>
          rw [Subsingleton.elim i 0]
          simp [e, map_mul, hf]
    constructor
    · intro h p
      have hf := PrimeSpectrum.ext_iff.mp h
      have hm := SetLike.ext_iff.mp hf (e.symm p)
      change MvPolynomial.aeval ![b] (e.symm p) = 0 ↔ MvPolynomial.aeval ![a] (e.symm p) = 0 at hm
      simpa only [he_eval, AlgEquiv.apply_symm_apply] using hm
    · intro h
      apply PrimeSpectrum.ext
      ext f
      change MvPolynomial.aeval ![b] f = 0 ↔ MvPolynomial.aeval ![a] f = 0
      rw [he_eval, he_eval]
      exact h (e f)
  by_cases hint : IsIntegral k a
  · let f : Polynomial k := minpoly k a
    have hirr : Irreducible f := minpoly.irreducible hint
    have hsep : f.Separable := hirr.separable
    have hmap_sep : (f.map (algebraMap k (Res M))).Separable := hsep.map
    have hsplits : (f.map (algebraMap k (Res M))).Splits := IsAlgClosed.splits _
    have hroots_sub : ∀ b ∈ (f.map (algebraMap k (Res M))).roots, b = a := by
      intro b hb
      have hne : f.map (algebraMap k (Res M)) ≠ 0 := Polynomial.map_ne_zero hirr.ne_zero
      have hroot : Polynomial.aeval b f = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map]
        exact (Polynomial.mem_roots hne).mp hb
      apply huniq b
      rw [htp_eq]
      intro p
      constructor
      · intro hp
        have heq : minpoly k b = f :=
          (minpoly.eq_of_irreducible_of_monic hirr hroot (minpoly.monic hint)).symm
        have hdvd : f ∣ p := heq ▸ minpoly.dvd k b hp
        obtain ⟨q, rfl⟩ := hdvd
        rw [map_mul, minpoly.aeval, zero_mul]
      · intro hp
        obtain ⟨q, rfl⟩ := minpoly.dvd k a hp
        rw [map_mul, hroot, zero_mul]
    have hnodup : (f.map (algebraMap k (Res M))).roots.Nodup :=
      Polynomial.nodup_roots hmap_sep
    have hcard_le : (f.map (algebraMap k (Res M))).roots.card ≤ 1 := by
      have hsub : (f.map (algebraMap k (Res M))).roots.toFinset ⊆ {a} := by
        intro b hb
        rw [Finset.mem_singleton]
        exact hroots_sub b (Multiset.mem_toFinset.mp hb)
      calc (f.map (algebraMap k (Res M))).roots.card
          = (f.map (algebraMap k (Res M))).roots.toFinset.card :=
            (Multiset.toFinset_card_of_nodup hnodup).symm
        _ ≤ ({a} : Finset (Res M)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton a
    have hdeg_eq : (f.map (algebraMap k (Res M))).natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap k (Res M))) f
    have hdeg_roots : (f.map (algebraMap k (Res M))).roots.card = f.natDegree := by
      rw [← hdeg_eq]
      exact hsplits.natDegree_eq_card_roots.symm
    have hdeg_pos : 0 < f.natDegree := minpoly.natDegree_pos hint
    have hdeg_one : f.natDegree = 1 := by omega
    have hmon : f.Monic := minpoly.monic hint
    have hf_eq : f = Polynomial.X + Polynomial.C (f.coeff 0) := by
      have h := Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hdeg_one.le)
      have hlc : f.coeff 1 = 1 := by rw [← hdeg_one]; exact hmon.leadingCoeff
      rw [hlc, map_one, one_mul] at h
      exact h
    have ha0 : Polynomial.aeval a f = 0 := minpoly.aeval k a
    rw [hf_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at ha0
    refine ⟨-f.coeff 0, ?_⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left ha0).symm
  · exfalso
    have htr : ∀ p : Polynomial k, Polynomial.aeval a p = 0 → p = 0 := by
      intro p hp
      by_contra hp0
      refine hint ⟨p * Polynomial.C p.leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv hp0, ?_⟩
      change Polynomial.aeval a (p * Polynomial.C p.leadingCoeff⁻¹) = 0
      rw [map_mul, hp, zero_mul]
    have htr1 : ∀ p : Polynomial k, Polynomial.aeval (a + 1) p = 0 → p = 0 := by
      intro p hp
      have hq : Polynomial.aeval a (p.comp (Polynomial.X + 1)) = 0 := by
        rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, map_one]
        exact hp
      have hcomp0 : p.comp (Polynomial.X + 1) = 0 := htr _ hq
      have hback : (p.comp (Polynomial.X + 1)).comp (Polynomial.X - 1) = p := by
        rw [Polynomial.comp_assoc]
        simp
      rw [hcomp0, Polynomial.zero_comp] at hback
      exact hback.symm
    have heq : a + 1 = a := huniq (a + 1) ((htp_eq (a + 1)).mpr fun p =>
      ⟨fun h => by rw [htr1 p h, map_zero], fun h => by rw [htr p h, map_zero]⟩)
    exact one_ne_zero (add_left_cancel (heq.trans (add_zero a).symm))

include hc h00 hB in
/-- If `{![a]} ⊆ 𝕂^1` is `ResDef B` (over `B` with residue field `k`), then `a ∈ k`
and `(residueRV a).val ∈ B`. -/
theorem resDef_singleton_mem_base {a : Res M}
    (ha : ResDef (B : Set M) ({![a]} : Set (Fin 1 → Res M))) :
    a ∈ Set.range (algebraMap k (Res M)) ∧ (residueRV a).val ∈ (B : Set M) := by
  have hZ := (Classical.choose_spec (lemma_4_1_1 hc h00 B hB {![a]} ha).2).1.2
  have hmem : a ∈ Set.range (algebraMap k (Res M)) := by
    apply mem_range_algebraMap_of_tuplePoint_unique (k := k)
    intro b hba
    have h1 : ![a] ∈ ({![a]} : Set (Fin 1 → Res M)) := Set.mem_singleton _
    have h2 : ![b] ∈ ({![a]} : Set (Fin 1 → Res M)) := (hZ ![b]).mpr (hba.symm ▸ (hZ ![a]).mp h1)
    exact congrFun h2 0
  refine ⟨hmem, ?_⟩
  have hres : a ∈ (residueParameterField B : Set (Res M)) := hB.symm ▸ hmem
  exact hres

end ResidueSetClasses

/-! ### `LaurentSetting`: `vt`, `ratValue`, `GammaNamed`, and bridge lemmas -/

namespace LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-- `L.vt` equals `DiamondIntegral.Section2.finiteValue L.t L.t_ne_zero`. -/
theorem vt_eq_finiteValue : L.vt = finiteValue L.t L.t_ne_zero := by
  apply Subtype.ext
  rw [LaurentSetting.vt, PaperI.Section4.vfFiniteValue, DiamondIntegral.Section2.rvFiniteValue_val]
  rfl

/-- `L.t` lies in the base `K`. -/
theorem t_mem_base_v : L.t.val ∈ (L.S.base : Set M) :=
  (L.base_vf L.t).mpr ⟨laurentT k, rfl⟩

/-- `vfValue x ≤ vfValue y ↔ ambientValuation y ≤ ambientValuation x`. -/
theorem vfValue_le_iff_ambientValuation (x y : VF M) :
    vfValue x ≤ vfValue y ↔ ambientValuation y ≤ ambientValuation x := by
  change Values.valueEquiv Values.presentationValuation Values.presentation_compatible
      (Values.vrv (CanonicalRV.encodedRv y)) ≤
      Values.valueEquiv Values.presentationValuation Values.presentation_compatible
        (Values.vrv (CanonicalRV.encodedRv x)) ↔ _
  rw [Values.valueEquiv_apply_vf, Values.valueEquiv_apply_vf]
  change ambientValuation.restrict y ≤ ambientValuation.restrict x ↔ _
  rw [← MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.le_iff_le,
    Valuation.embedding_restrict, Valuation.embedding_restrict]

/-- `1 < L.vt` in the multiplicative value group `Γ M` (additively, `v(t) = 1 > 0`). -/
theorem one_lt_vt_v : (1 : Γ M) < L.vt := by
  have hlt : ambientValuation L.t < ambientValuation (1 : VF M) := by
    rw [map_one]
    exact L.ambientValuation_t_lt_one
  have hvle : vfValue (1 : VF M) ≤ vfValue L.t :=
    (vfValue_le_iff_ambientValuation 1 L.t).mpr hlt.le
  have hvne : vfValue (1 : VF M) ≠ vfValue L.t := fun heq =>
    hlt.ne ((Values.vf_value_eq_iff Values.presentationValuation Values.presentation_compatible 1 L.t).mp heq).symm
  have hvlt : vfValue (1 : VF M) < vfValue L.t := lt_of_le_of_ne hvle hvne
  change (1 : Γ M).val < L.vt.val
  rw [L.vt_eq_finiteValue, Values.gamma_val_one, ← Values.vf_value_one]
  exact hvlt

/-- `L.ratValue 0 = 1`. -/
theorem ratValue_zero : L.ratValue 0 = 1 := by
  have h := L.ratValue_spec 0
  simpa using h

/-- `L.ratValue (m : ℤ) = L.vt ^ m`. -/
theorem ratValue_intCast_v (m : ℤ) : L.ratValue m = L.vt ^ m := by
  have h := L.ratValue_spec (m : ℚ)
  simpa using h

/-- `L.ratValue (-q) = (L.ratValue q)⁻¹`. -/
theorem ratValue_neg (q : ℚ) : L.ratValue (-q) = (L.ratValue q)⁻¹ := by
  apply (gamma_pow_eq_iff q.den_pos _ _).mp
  have h1 := L.ratValue_spec (-q)
  have h2 := L.ratValue_spec q
  rw [Rat.den_neg_eq_den, Rat.num_neg_eq_neg_num] at h1
  rw [h1, inv_pow, h2, zpow_neg]

/-- `L.ratValue` is strictly increasing. -/
theorem ratValue_strictMono : StrictMono L.ratValue := by
  intro q₁ q₂ hlt
  have hpos : 1 ≤ q₁.den * q₂.den := Nat.mul_pos q₁.den_pos q₂.den_pos
  apply (gamma_pow_lt_iff hpos _ _).mp
  have h1 : L.ratValue q₁ ^ (q₁.den * q₂.den) = L.vt ^ (q₁.num * (q₂.den : ℤ)) := by
    rw [pow_mul, L.ratValue_spec q₁, ← zpow_natCast, ← zpow_mul]
  have h2 : L.ratValue q₂ ^ (q₁.den * q₂.den) = L.vt ^ (q₂.num * (q₁.den : ℤ)) := by
    rw [mul_comm, pow_mul, L.ratValue_spec q₂, ← zpow_natCast, ← zpow_mul]
  rw [h1, h2]
  have hnum : q₁.num * (q₂.den : ℤ) < q₂.num * (q₁.den : ℤ) := by
    have hd1 : (0 : ℚ) < q₁.den := Nat.cast_pos.mpr q₁.den_pos
    have hd2 : (0 : ℚ) < q₂.den := Nat.cast_pos.mpr q₂.den_pos
    have hq : (q₁.num : ℚ) / q₁.den < (q₂.num : ℚ) / q₂.den := by
      rwa [Rat.num_div_den, Rat.num_div_den]
    have hq' := (div_lt_div_iff₀ hd1 hd2).mp hq
    exact_mod_cast hq'
  have hdiff : 0 < q₂.num * (q₁.den : ℤ) - q₁.num * (q₂.den : ℤ) := sub_pos.mpr hnum
  have hgt : (1 : Γ M) < L.vt ^ (q₂.num * (q₁.den : ℤ) - q₁.num * (q₂.den : ℤ)) := by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hdiff.le
    have hn0 : 1 ≤ n := by omega
    rw [hn, zpow_natCast]
    simpa [one_pow] using gamma_pow_strictMono hn0 L.one_lt_vt_v
  have hmul : L.vt ^ (q₁.num * (q₂.den : ℤ)) * 1 <
      L.vt ^ (q₁.num * (q₂.den : ℤ)) * L.vt ^ (q₂.num * (q₁.den : ℤ) - q₁.num * (q₂.den : ℤ)) :=
    lt_of_le_of_ne (mul_le_mul_right hgt.le _) (fun he => hgt.ne (mul_left_cancel he))
  rw [mul_one, ← zpow_add, add_sub_cancel] at hmul
  exact hmul

/-- `L.ratValue` is injective. -/
theorem ratValue_injective : Function.Injective L.ratValue :=
  L.ratValue_strictMono.injective

/-- `L.ratValue q` is named over the base `K` (`Bounded.GammaNamed`). -/
theorem gammaNamed_ratValue_aux (q : ℚ) : Bounded.GammaNamed (L.S.base : Set M) (L.ratValue q) := by
  unfold Bounded.GammaNamed
  have htS : L.t.val ∈ (L.S.base : Set M) := L.t_mem_base_v
  have hrvS : (DiamondIntegral.Section2.rv M L.t).val ∈ (L.S.base : Set M) :=
    L.S.base.fun_mem Fn.rvMap ![L.t.val] (fun i => by fin_cases i; exact htS)
  let c : CanonicalRV.RVSort M := (DiamondIntegral.Section2.rv M L.t) ^ q.num
  have hcS : c.val ∈ (L.S.base : Set M) := rv_zpow_mem_sub L.S.base hrvS q.num
  have hvc : Values.vrv c = (L.ratValue q ^ q.den).val := by
    dsimp only [c]
    have h1 : Values.vrv ((DiamondIntegral.Section2.rv M L.t) ^ q.num) =
        (finiteValue L.t L.t_ne_zero ^ q.num).val := by
      change RVOperations.vrvHom ((DiamondIntegral.Section2.rv M L.t) ^ q.num) = _
      rw [map_zpow₀, gamma_val_zpow]
      rfl
    rw [h1, ← L.vt_eq_finiteValue, ← L.ratValue_spec q]
  let φ : LRV.Formula (Fin 2) :=
    (lrvMemRV (Term.var 0) ⊓ ∼((Term.var 0).equal lrvRVZero)) ⊓
      (lrvRVLe (lrvRVPow (Term.var 0) q.den) (Term.var 1) ⊓
        lrvRVLe (Term.var 1) (lrvRVPow (Term.var 0) q.den))
  have hφ : (L.S.base : Set M).Definable LRV {w : Fin 2 → M | φ.Realize w} :=
    (Set.empty_definable_iff.mpr ⟨φ, rfl⟩).mono (Set.empty_subset _)
  have hmap : (L.S.base : Set M).DefinableMap LRV (fun z : Fin 1 → M => ![z 0, c.val]) := by
    intro i
    fin_cases i
    · exact Set.DefinableFun.proj LRV
    · exact LRV.definableFun_const _ hcS
  convert hφ.preimage_map hmap using 1
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ, Formula.realize_inf, Formula.realize_not,
    Formula.realize_equal, realize_lrvMemRV, realize_lrvRVZero, realize_lrvRVLe, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨hRV, h0, hmem⟩
    have hγ : Values.gammaOf ⟨z 0, hRV⟩ h0 = L.ratValue q := hmem
    let u : CanonicalRV.RVSort M := ⟨z 0, hRV⟩
    have hpow : (lrvRVPow (Term.var 0) q.den).realize ![z 0, c.val] = (u ^ q.den).val :=
      realize_lrvRVPow (Term.var 0) ![z 0, c.val] u rfl q.den
    rw [hpow, ← Values.vrv_le_iff (u ^ q.den) c, ← Values.vrv_le_iff c (u ^ q.den)]
    have hvu : Values.vrv (u ^ q.den) = (L.ratValue q ^ q.den).val := by
      change RVOperations.vrvHom (u ^ q.den) = _
      rw [map_pow, gamma_val_pow, ← hγ]
      rfl
    rw [hvu, hvc]
    exact ⟨⟨hRV, h0⟩, le_rfl, le_rfl⟩
  · rintro ⟨⟨hRV, h0⟩, hle1, hle2⟩
    let u : CanonicalRV.RVSort M := ⟨z 0, hRV⟩
    have hpow : (lrvRVPow (Term.var 0) q.den).realize ![z 0, c.val] = (u ^ q.den).val :=
      realize_lrvRVPow (Term.var 0) ![z 0, c.val] u rfl q.den
    rw [hpow, ← Values.vrv_le_iff (u ^ q.den) c] at hle1
    rw [hpow, ← Values.vrv_le_iff c (u ^ q.den)] at hle2
    have heq : Values.vrv (u ^ q.den) = Values.vrv c := le_antisymm hle1 hle2
    have hvu : Values.vrv (u ^ q.den) = (Values.gammaOf u h0 ^ q.den).val := by
      change RVOperations.vrvHom (u ^ q.den) = _
      rw [map_pow, gamma_val_pow]
      rfl
    rw [hvu, hvc] at heq
    exact ⟨hRV, h0, (gamma_pow_eq_iff q.den_pos (Values.gammaOf u h0) (L.ratValue q)).mp (Subtype.ext heq)⟩

/-- `L.ratValue q` lies in `GammaDefinableClosureAtBase L.baseRV`. -/
theorem gammaDefAtBase_ratValue (q : ℚ) :
    GammaDefinableClosureAtBase L.baseRV (L.ratValue q) :=
  (DiamondIntegral.Section6.gamma_real_codes_iff L.hc (L.S.base : Set M) {L.ratValue q}).mpr
    (L.gammaNamed_ratValue_aux q)

/-! ### `evZ` evaluations (no `[CharZero (VF M)]` needed) -/

/-- A unit in `RV` (nonzero with valuation `1`) lies in the image of `residueRV`. -/
theorem exists_residueRV_of_vrv_eq_one {u : CanonicalRV.RVSort M} (hu0 : u ≠ 0)
    (huv : Values.vrv u = (1 : Gamma M).val) :
    ∃ c : Res M, c ≠ 0 ∧ residueRV c = u := by
  have hu_units : iUnits u.val := by
    have h1 : Values.vrv u = Values.vrv (1 : CanonicalRV.RVSort M) := by
      rw [huv, RVOperations.vrv_one, Values.gamma_val_one]
    have hle1 : iLe u.val (1 : CanonicalRV.RVSort M).val := (Values.vrv_le_iff u 1).mp h1.le
    have hle2 : iLe (1 : CanonicalRV.RVSort M).val u.val := (Values.vrv_le_iff 1 u).mp h1.symm.le
    exact (GuardedRVNormalForm.units_iff_nonzero_orders u).mpr ⟨hu0, hle1, hle2⟩
  have hinK : ValuedModelMap.inK u := Or.inl hu_units
  obtain ⟨c, hc⟩ := exists_residueRV hinK
  refine ⟨c, ?_, hc⟩
  intro h0
  rw [h0, residueRV_zero] at hc
  exact hu0 hc.symm

/-- `evClass` is `0` whenever `evSet` is empty. -/
theorem evClass_eq_zero_of_empty {n : ℕ} (a : BoundedChart L.baseRV n)
    (γ : Fin a.arity → WithTop ℤ) (w : ℚ) (h : L.evSet a γ w = ∅) :
    L.evClass a γ w = 0 := by
  let _ := L.residueAlgebra
  unfold evClass
  rw [resClass_congr_v L.hc L.S.model00 L.S.base L.setup_residueField h (L.evSet_resDef a γ w)
    (resDef_empty_v _ _)]
  exact resClass_empty_v L.hc L.S.model00 L.S.base L.setup_residueField _

/-- `evZ` of the weighted degree-`0` unit chart with weight `L.ratValue q` is `𝕃^{-q}`. -/
theorem evZ_weightedUnit (q : ℚ) :
    L.evZ (RVBoundedCharts.weightedUnit L.baseRV (L.ratValue q) (L.gammaDefAtBase_ratValue q)) =
      KL (ConsSet.pt k) false (-q) := by
  change ∑ᶠ p : (Fin 0 → WithTop ℤ) × ℚ,
      Kι (ConsSet.pt k) false
        (L.evClass (RVBoundedCharts.weightedUnit L.baseRV (L.ratValue q) (L.gammaDefAtBase_ratValue q)) p.1 p.2) *
        KL (ConsSet.pt k) false (-p.2) = _
  refine (finsum_eq_single (f := fun p : (Fin 0 → WithTop ℤ) × ℚ =>
      Kι (ConsSet.pt k) false
        (L.evClass (RVBoundedCharts.weightedUnit L.baseRV (L.ratValue q) (L.gammaDefAtBase_ratValue q)) p.1 p.2) *
        KL (ConsSet.pt k) false (-p.2))
      ((Fin.elim0 : Fin 0 → WithTop ℤ), q) ?_).trans ?_
  · rintro ⟨γ, w⟩ hne
    dsimp only
    have hw : w ≠ q := fun heq => hne (Prod.ext (Subsingleton.elim _ _) heq)
    have hemp : L.evSet (RVBoundedCharts.weightedUnit L.baseRV (L.ratValue q) (L.gammaDefAtBase_ratValue q)) γ w = ∅ := by
      apply Set.ext
      intro (x : Fin 0 → Res M)
      simp only [evSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, _, hwt⟩
      have h1 : (RVBoundedCharts.weightedUnit L.baseRV (L.ratValue q) (L.gammaDefAtBase_ratValue q)).correctedWeight
          (fun i : Fin 0 => (L.rvtPow (γ i) * residueRV (x i)).val) = L.ratValue q :=
        weightedUnit_correctedWeight L.baseRV (L.ratValue q) (L.gammaDefAtBase_ratValue q) _
      exact hw (L.ratValue_injective (hwt.symm.trans h1))
    rw [L.evClass_eq_zero_of_empty (RVBoundedCharts.weightedUnit L.baseRV (L.ratValue q) (L.gammaDefAtBase_ratValue q)) γ w hemp,
      map_zero, zero_mul]
  · dsimp only
    have hset : L.evSet (RVBoundedCharts.weightedUnit L.baseRV (L.ratValue q) (L.gammaDefAtBase_ratValue q)) Fin.elim0 q = Set.univ := by
      apply Set.ext
      intro (x : Fin 0 → Res M)
      simp only [evSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨fun i => i.elim0, fun i => i.elim0, ⟨Set.mem_univ _, ?_⟩⟩
      exact weightedUnit_correctedWeight L.baseRV (L.ratValue q) (L.gammaDefAtBase_ratValue q) _
    let _ := L.residueAlgebra
    have hcls : L.evClass (RVBoundedCharts.weightedUnit L.baseRV (L.ratValue q) (L.gammaDefAtBase_ratValue q)) Fin.elim0 q = 1 := by
      unfold evClass
      rw [resClass_congr_v L.hc L.S.model00 L.S.base L.setup_residueField hset
        (L.evSet_resDef (RVBoundedCharts.weightedUnit L.baseRV (L.ratValue q) (L.gammaDefAtBase_ratValue q)) Fin.elim0 q) (resDef_univ_v _ 0)]
      exact resClass_univ_zero_v L.hc L.S.model00 L.S.base L.setup_residueField _
    rw [hcls, map_one, one_mul]

/-- The degree-`0`, arity-`m` constant-`1` chart `({(1, …, 1)}, Fin.elim0, 1)`. -/
abbrev constOneChart (m : ℕ) : BoundedChart L.baseRV 0 where
  arity := m
  domain := {fun _ : Fin m => (1 : CanonicalRV.RVSort M).val}
  domain_definable :=
    tuple_singleton_definable_base L.baseRV (fun _ : Fin m => .rv)
      (fun _ => (1 : CanonicalRV.RVSort M).val) (fun _ => (GammaRVLifts.rvNames L.baseRV).one_mem)
  coordinate := fun _ => Fin.elim0
  coordinate_definable := by
    have h := tuple_singleton_definable_base L.baseRV (fun _ : Fin (0 + m) => .rv)
      (fun _ => (1 : CanonicalRV.RVSort M).val) (fun _ => (GammaRVLifts.rvNames L.baseRV).one_mem)
    convert h using 1
    ext w
    simp only [graphOn, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hw, _⟩
      funext j
      have hj : j = FiniteTupleBlocks.headIndex 0 m (finCongr (Nat.zero_add m) j) := by
        apply Fin.ext
        rw [LiftProducts.headIndex_val]
        rfl
      rw [hj]
      exact congrFun hw (finCongr (Nat.zero_add m) j)
    · intro hw
      refine ⟨?_, Subsingleton.elim _ _⟩
      funext i
      exact congrFun hw (FiniteTupleBlocks.headIndex 0 m i)
  coordinate_proper := fun _ _ i => i.elim0
  finite_fibres := fun _ => (Set.finite_singleton _).subset (fun _ h => h.1)
  volume := fun _ => 1
  volume_definable :=
    constant_volume_definable L.baseRV _
      (tuple_singleton_definable_base L.baseRV (fun _ : Fin m => .rv)
        (fun _ => (1 : CanonicalRV.RVSort M).val)
        (fun _ => (GammaRVLifts.rvNames L.baseRV).one_mem))
      1 (GammaGroupNames.one_definable_base L.baseRV)
  domain_bounded := by
    refine ⟨1, fun u hu i _ => ?_⟩
    have hu' : u = fun _ => (1 : CanonicalRV.RVSort M).val := hu
    rw [hu']
    have h1 : codeValue (1 : CanonicalRV.RVSort M).val = 1 :=
      GammaRVLifts.valueHom.map_one
    rw [h1, inv_one]
    exact ⟨le_rfl, le_rfl⟩

/-- `constOneChart m` is isomorphic to `RVBoundedRing.unit L.baseRV`, so `L.evZ (constOneChart m) = 1`. -/
theorem evZ_constOneChart (m : ℕ) : L.evZ (L.constOneChart m) = 1 := by
  let u := RVBoundedRing.unit L.baseRV
  let F : RVMeasuredCharts.Iso (L.constOneChart m).toChart u.toChart :=
    { equiv :=
        { toFun := fun _ => ⟨Fin.elim0, Set.mem_univ _⟩
          invFun := fun _ => ⟨fun _ => (1 : CanonicalRV.RVSort M).val, Set.mem_singleton _⟩
          left_inv := fun z => Subtype.ext z.property.symm
          right_inv := fun z => Subtype.ext (funext fun i => i.elim0) }
      graph_definable := by
        have h := tuple_singleton_definable_base L.baseRV (fun _ : Fin (0 + m) => .rv)
          (fun _ => (1 : CanonicalRV.RVSort M).val)
          (fun _ => (GammaRVLifts.rvNames L.baseRV).one_mem)
        have heq : {w : Fin (0 + m) → M | ∃ z : (L.constOneChart m).domain,
            w = FiniteTupleBlocks.join 0 m z.val Fin.elim0} =
            {fun _ : Fin (0 + m) => (1 : CanonicalRV.RVSort M).val} := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨z, rfl⟩
            funext j
            have hj : j = FiniteTupleBlocks.headIndex 0 m (finCongr (Nat.zero_add m) j) := by
              apply Fin.ext
              rw [LiftProducts.headIndex_val]
              rfl
            rw [hj, FiniteTupleBlocks.join_head]
            exact congrFun z.property _
          · intro hw
            refine ⟨⟨fun _ => (1 : CanonicalRV.RVSort M).val, Set.mem_singleton _⟩, ?_⟩
            funext j
            have hj : j = FiniteTupleBlocks.headIndex 0 m (finCongr (Nat.zero_add m) j) := by
              apply Fin.ext
              rw [LiftProducts.headIndex_val]
              rfl
            rw [hj, FiniteTupleBlocks.join_head]
            exact congrFun hw _
        change DefinableOverBase L.baseRV (fun _ : Fin (0 + m) => .rv)
          {w : Fin (0 + m) → M | ∃ z : (L.constOneChart m).domain,
            w = FiniteTupleBlocks.join 0 m z.val Fin.elim0}
        rw [heq]
        exact h
      weight_eq := fun _ => by
        simp [Chart.correctedWeight, constOneChart, u, RVBoundedRing.unit,
          RVBoundedCharts.weightedUnit, RVMeasuredCharts.weightedUnit] }
  exact (L.evZInvariant.iso 0 (L.constOneChart m) u F).trans L.evZInvariant.unit

/-- `L.evZ` of the degree-`1` point chart `RESFibreObjects.point L.baseRV` is `1`. -/
theorem evZ_pointRES_v :
    L.evZ (RVBoundedCharts.ofRES (RESFibreObjects.point L.baseRV)) = 1 :=
  L.evZ_pointRES

/-- Any `n : ℤ` for which `L.rvtPow (↑n)` is a unit of `RV` corresponds to a nonzero residue
`c ∈ k^\times` with `(residueRV c).val ∈ L.S.base`. -/
theorem rvtPow_unit_mem_base {n : ℤ} (h0 : L.rvtPow (n : WithTop ℤ) ≠ 0)
    (hv : Values.vrv (L.rvtPow (n : WithTop ℤ)) = (1 : Gamma M).val) :
    ∃ c : Res M, c ≠ 0 ∧ residueRV c = L.rvtPow (n : WithTop ℤ) ∧
      (residueRV c).val ∈ (L.S.base : Set M) := by
  obtain ⟨c, hc0, hcrv⟩ := exists_residueRV_of_vrv_eq_one h0 hv
  have hset : L.evSet (L.constOneChart 1) ![↑n] 0 = {![c⁻¹]} := by
    ext x
    simp only [evSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, hdom, _⟩
      have hu0 : (L.rvtPow (n : WithTop ℤ) * residueRV (x 0)).val =
          (1 : CanonicalRV.RVSort M).val := congrFun hdom 0
      have hu : residueRV (c * x 0) = residueRV (1 : Res M) := by
        rw [residueRV_mul, residueRV_one, hcrv]
        exact Subtype.ext hu0
      have hmul : c * x 0 = 1 := residueRV_injective hu
      funext i
      rw [Subsingleton.elim i 0]
      exact eq_inv_of_mul_eq_one_right hmul
    · rintro rfl
      refine ⟨fun i _ => by rw [Subsingleton.elim i 0]; exact inv_ne_zero hc0,
        fun i hi => by rw [Subsingleton.elim i 0] at hi; exact absurd hi WithTop.coe_ne_top,
        ?_, ?_⟩
      · funext i
        rw [Subsingleton.elim i 0]
        change (L.rvtPow (n : WithTop ℤ) * residueRV c⁻¹).val = (1 : CanonicalRV.RVSort M).val
        rw [← hcrv, ← residueRV_mul, mul_inv_cancel₀ hc0, residueRV_one]
      · simp [Chart.correctedWeight, L.ratValue_zero]
  have hdef : ResDef (L.S.base : Set M) ({![c⁻¹]} : Set (Fin 1 → Res M)) :=
    hset ▸ L.evSet_resDef (L.constOneChart 1) ![↑n] 0
  let _ := L.residueAlgebra
  have hbase_inv := (resDef_singleton_mem_base L.hc L.S.model00 L.S.base L.setup_residueField hdef).2
  have hbase : (residueRV c).val ∈ (L.S.base : Set M) := by
    have hinv : ((residueRV c⁻¹)⁻¹).val ∈ (L.S.base : Set M) := by
      rw [RVOperations.inv_val]
      exact L.S.base.fun_mem Fn.rvInv ![(residueRV c⁻¹).val] (fun i => by fin_cases i; exact hbase_inv)
    rwa [← residueRV_inv, inv_inv] at hinv
  exact ⟨c, hc0, hcrv, hbase⟩

/-- `L.evZ` of the degree-`1` torus chart `RESFibreObjects.torus L.baseRV` is `𝕃 - 1`. -/
theorem evZ_torusRES_v :
    L.evZ (RVBoundedCharts.ofRES (RESFibreObjects.torus L.baseRV)) =
      KL (ConsSet.pt k) false 1 - 1 :=
  L.evZ_torusRES

/-- `oD` at `L.ratValue 0` equals `o0`. -/
theorem oD_ratValue_zero_eq_o0 (h0 : Bounded.GammaNamed (L.S.base : Set M) (L.ratValue 0)) :
    Bounded.oD L.hc (ModelValueGroup M) h0 =
      Bounded.o0 L.hc (ModelValueGroup M) (L.S.base : Set M) := by
  unfold Bounded.o0 Bounded.oD
  congr 1
  exact Bounded.obj_ext rfl (fun p => by
    show (L.ratValue 0).val < vfValue (p.1 0) ↔ (1 : Gamma M).val < vfValue (p.1 0)
    have h0eq : (L.ratValue 0).val = (1 : Gamma M).val := congrArg Subtype.val L.ratValue_zero
    rw [h0eq]) (fun _ _ _ => rfl)

/-- `cD` at `L.ratValue 0` equals `c0`. -/
theorem cD_ratValue_zero_eq_c0 (h0 : Bounded.GammaNamed (L.S.base : Set M) (L.ratValue 0)) :
    Bounded.cD L.hc (ModelValueGroup M) h0 =
      Bounded.c0 L.hc (ModelValueGroup M) (L.S.base : Set M) := by
  unfold Bounded.c0 Bounded.cD
  congr 1
  exact Bounded.obj_ext rfl (fun p => by
    show (L.ratValue 0).val ≤ vfValue (p.1 0) ↔ (1 : Gamma M).val ≤ vfValue (p.1 0)
    have h0eq : (L.ratValue 0).val = (1 : Gamma M).val := congrArg Subtype.val L.ratValue_zero
    rw [h0eq]) (fun _ _ _ => rfl)

/-- `aD` at `L.ratValue 0` equals `a0`. -/
theorem aD_ratValue_zero_eq_a0 (h0 : Bounded.GammaNamed (L.S.base : Set M) (L.ratValue 0)) :
    Bounded.aD L.hc (ModelValueGroup M) h0 =
      Bounded.a0 L.hc (ModelValueGroup M) (L.S.base : Set M) := by
  unfold Bounded.a0 Bounded.aD
  congr 1
  exact Bounded.obj_ext rfl (fun p => by
    show vfValue (p.1 0) = (L.ratValue 0).val ↔ vfValue (p.1 0) = (1 : Gamma M).val
    have h0eq : (L.ratValue 0).val = (1 : Gamma M).val := congrArg Subtype.val L.ratValue_zero
    rw [h0eq]) (fun _ _ _ => rfl)

/-- `ptObj` with form `L.ratValue q` is isomorphic to the lift of `weightedUnit` with weight
`L.ratValue q`. -/
theorem ptObj_iso_liftOf_weightedUnit (q : ℚ)
    (hq : Bounded.GammaNamed (L.S.base : Set M) (L.ratValue q)) :
    Isomorphic (ModelValueGroup M) (Bounded.ptObj L.hc hq)
      (Theorem726.liftOf (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
        modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma
        (RVBoundedCharts.weightedUnit L.baseRV (L.ratValue q) (L.gammaDefAtBase_ratValue q))) := by
  refine LiftProducts.relabel_isomorphic (G := ModelValueGroup M) L.S.model00 L.hc
    GammaQE.gamma_piecewise_rational_affine L.S.uncountable L.S.saturated modelValued_compatible
    L.S.small L.S.nontrivialDefinableGamma _ _ (Equiv.refl (Fin 0)) ?_ ?_
  · intro x t
    refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
    refine (LiftProducts.mem_rvLift_strict L.hc L.S.model00 _ x _).mpr
      ⟨Fin.elim0, Set.mem_univ _, funext fun i => (Nat.not_lt_zero _ i.2).elim,
        funext fun i => i.elim0⟩
  · intro x t hA hB
    have hL : gammaMapValue (Bounded.ptObj L.hc hq).form ⟨(x, t), hA⟩ = L.ratValue q := by
      change (1 : Gamma M) * L.ratValue q = L.ratValue q
      exact one_mul _
    have hR : gammaMapValue (Theorem726.liftOf (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable
        L.S.saturated modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma
        (RVBoundedCharts.weightedUnit L.baseRV (L.ratValue q) (L.gammaDefAtBase_ratValue q))).form
        ⟨(x, t ∘ Equiv.refl (Fin 0)), hB⟩ = L.ratValue q := rfl
    exact hL.trans hR.symm

/-! ### Bridges between `muK`, `muKRC`, `Bounded.cls`, and `evZ`, and Propositions 4.6 (1)–(2) -/

section WithCharZero

variable [CharZero (VF M)]

/-- `muKRC ∘ toKRC = muK`. -/
theorem muKRC_toKRC_v (x : L.KDK) :
    L.muKRC (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M) x) = L.muK x :=
  rfl

/-- `L.muK` is invariant under isomorphisms of `VFObject`s. -/
theorem muK_cls_eq_of_iso {n : ℕ} {A B : VFObject (M := M) (L.S.base : Set M) n}
    (h : Isomorphic (ModelValueGroup M) A B) :
    L.muK (Bounded.cls L.hc A) = L.muK (Bounded.cls L.hc B) :=
  congrArg L.muK (DiamondRing.ringClass_iso (ModelValueGroup M) L.hc _ h)

/-- `L.muK` on the lift of a bounded chart equals `𝕃^{-n/2} ev^ℤ(a)`. -/
theorem muK_cls_liftOf {n : ℕ} (a : BoundedChart L.baseRV n) :
    L.muK (Bounded.cls L.hc (Theorem726.liftOf (ModelValueGroup M) L.S.model00 L.hc
        L.S.uncountable L.S.saturated modelValued_compatible L.S.base L.S.small
        L.S.nontrivialDefinableGamma a)) =
      KL (ConsSet.pt k) false (-(n : ℚ) / 2) * L.evZ a := by
  change L.muKVF (Bounded.toKVF (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
      modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma
      (Bounded.cls L.hc _)) = _
  rw [Bounded.toKVF_cls]
  have h56 := (PaperI.Section5.theorem_5_6 L.hc modelValued_compatible L.S).2.2.1 a
  rw [DiamondRing.degreeHom_vfClass] at h56
  rw [← h56]
  exact (L.theorem_4_5).1 n a

/-- `L.muK` on any object isomorphic to the lift of a bounded chart `a`. -/
theorem muK_cls_of_iso_liftOf {n : ℕ} {A : VFObject (M := M) (L.S.base : Set M) n}
    (a : BoundedChart L.baseRV n)
    (h : Isomorphic (ModelValueGroup M) A (Theorem726.liftOf (ModelValueGroup M) L.S.model00 L.hc
        L.S.uncountable L.S.saturated modelValued_compatible L.S.base L.S.small
        L.S.nontrivialDefinableGamma a)) :
    L.muK (Bounded.cls L.hc A) = KL (ConsSet.pt k) false (-(n : ℚ) / 2) * L.evZ a :=
  (L.muK_cls_eq_of_iso h).trans (L.muK_cls_liftOf a)

omit [CharZero (VF M)] in
/-- `toKRC (oD (ratValue 0))` is a unit of `KRC_K`. -/
theorem isUnit_toKRC_oK0_aux (h0 : Bounded.GammaNamed (L.S.base : Set M) (L.ratValue 0)) :
    IsUnit (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)
      (Bounded.oD L.hc (ModelValueGroup M) h0)) := by
  rw [L.oD_ratValue_zero_eq_o0 h0]
  refine ⟨⟨Bounded.qInvD L.hc (ModelValueGroup M) (L.S.base : Set M),
      Bounded.qD L.hc (ModelValueGroup M) (L.S.base : Set M), ?_, ?_⟩, rfl⟩
  · rw [mul_comm]
    exact Bounded.qD_mul_qInvD L.hc (ModelValueGroup M) (L.S.base : Set M)
  · exact Bounded.qD_mul_qInvD L.hc (ModelValueGroup M) (L.S.base : Set M)

/-- **Proposition 4.6 (1).** -/
theorem proposition_4_6_1_aux (h0 : Bounded.GammaNamed (L.S.base : Set M) (L.ratValue 0)) :
    L.muK (Bounded.oD L.hc (ModelValueGroup M) h0) = KL (ConsSet.pt k) false (-1 / 2) ∧
    L.muK (Bounded.aD L.hc (ModelValueGroup M) h0) =
      KL (ConsSet.pt k) false (-1 / 2) * (KL (ConsSet.pt k) false 1 - 1) ∧
    L.muK (Bounded.cD L.hc (ModelValueGroup M) h0) = KL (ConsSet.pt k) false (1 / 2) ∧
    L.muKRC (Bounded.qD L.hc (ModelValueGroup M) (L.S.base : Set M)) =
      KL (ConsSet.pt k) false (1 / 2) ∧
    ∃ h : IsUnit (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)
        (Bounded.oD L.hc (ModelValueGroup M) h0)),
      L.muKRC (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)
        (Bounded.cD L.hc (ModelValueGroup M) h0) * ↑h.unit⁻¹) = KL (ConsSet.pt k) false 1 := by
  have ho : L.muK (Bounded.oD L.hc (ModelValueGroup M) h0) = KL (ConsSet.pt k) false (-1 / 2) := by
    rw [L.oD_ratValue_zero_eq_o0 h0]
    have hiso := Bounded.openDisc_iso_point (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable
      L.S.saturated modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma
    have h := L.muK_cls_of_iso_liftOf (RVBoundedCharts.ofRES (RESFibreObjects.point L.baseRV)) hiso
    rw [L.evZ_pointRES_v, mul_one] at h
    simpa [Bounded.o0, Bounded.oD] using h
  have ha : L.muK (Bounded.aD L.hc (ModelValueGroup M) h0) =
      KL (ConsSet.pt k) false (-1 / 2) * (KL (ConsSet.pt k) false 1 - 1) := by
    rw [L.aD_ratValue_zero_eq_a0 h0]
    have hiso := Bounded.sphere_iso_torus (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable
      L.S.saturated modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma
    have h := L.muK_cls_of_iso_liftOf (RVBoundedCharts.ofRES (RESFibreObjects.torus L.baseRV)) hiso
    rw [L.evZ_torusRES_v] at h
    simpa [Bounded.a0, Bounded.aD] using h
  have hc : L.muK (Bounded.cD L.hc (ModelValueGroup M) h0) = KL (ConsSet.pt k) false (1 / 2) := by
    rw [Bounded.cD_eq L.hc (ModelValueGroup M) h0, map_add, ho, ha]
    have hmul : KL (ConsSet.pt k) false (-1 / 2) * KL (ConsSet.pt k) false 1 =
        KL (ConsSet.pt k) false (1 / 2) := by
      rw [← KR.L_add]
      norm_num
    rw [mul_sub, mul_one, hmul]
    ring
  have hq : L.muKRC (Bounded.qD L.hc (ModelValueGroup M) (L.S.base : Set M)) =
      KL (ConsSet.pt k) false (1 / 2) := by
    rw [Bounded.qD, L.muKRC_toKRC_v, ← L.cD_ratValue_zero_eq_c0 h0, hc]
  refine ⟨ho, ha, hc, hq, L.isUnit_toKRC_oK0_aux h0, ?_⟩
  let hu := L.isUnit_toKRC_oK0_aux h0
  have hinv_mul : L.muK (Bounded.oD L.hc (ModelValueGroup M) h0) * L.muKRC (↑hu.unit⁻¹) = 1 := by
    rw [← L.muKRC_toKRC_v, ← map_mul]
    have h1 : Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)
        (Bounded.oD L.hc (ModelValueGroup M) h0) * ↑hu.unit⁻¹ = 1 :=
      (congrArg (· * (↑hu.unit⁻¹ : L.KRCK)) hu.unit_spec.symm).trans hu.unit.val_inv
    rw [h1, map_one]
  have hinv : L.muKRC (↑hu.unit⁻¹) = KL (ConsSet.pt k) false (1 / 2) := by
    have hcancel : KL (ConsSet.pt k) false (1 / 2) * KL (ConsSet.pt k) false (-1 / 2) = 1 := by
      rw [← KR.L_add]
      norm_num [KL_zero_v]
    calc L.muKRC (↑hu.unit⁻¹)
        = (KL (ConsSet.pt k) false (1 / 2) * KL (ConsSet.pt k) false (-1 / 2)) *
            L.muKRC (↑hu.unit⁻¹) := by rw [hcancel, one_mul]
      _ = KL (ConsSet.pt k) false (1 / 2) *
            (L.muK (Bounded.oD L.hc (ModelValueGroup M) h0) * L.muKRC (↑hu.unit⁻¹)) := by
            rw [ho, mul_assoc]
      _ = KL (ConsSet.pt k) false (1 / 2) := by rw [hinv_mul, mul_one]
  rw [map_mul, L.muKRC_toKRC_v, hc, hinv, ← KR.L_add]
  norm_num

/-- **Proposition 4.6 (2).** For `γ ∈ ℤ`. -/
theorem proposition_4_6_2_aux (γ : ℤ)
    (hγ : Bounded.GammaNamed (L.S.base : Set M) (L.ratValue γ)) :
    L.muK (Bounded.jD L.hc hγ (ModelValueGroup M)) = KL (ConsSet.pt k) false (-γ) ∧
    L.muK (Bounded.oD L.hc (ModelValueGroup M) hγ) = KL (ConsSet.pt k) false (-1 / 2 - γ) ∧
    L.muK (Bounded.cD L.hc (ModelValueGroup M) hγ) = KL (ConsSet.pt k) false (1 / 2 - γ) := by
  have hj : L.muK (Bounded.jD L.hc hγ (ModelValueGroup M)) = KL (ConsSet.pt k) false (-γ) := by
    have h := L.muK_cls_of_iso_liftOf
      (RVBoundedCharts.weightedUnit L.baseRV (L.ratValue γ) (L.gammaDefAtBase_ratValue γ))
      (L.ptObj_iso_liftOf_weightedUnit γ hγ)
    rw [L.evZ_weightedUnit γ] at h
    unfold Bounded.jD
    simpa [KL_zero_v] using h
  let S := fourierSetting L.hc L.S
  have he_ne : (HahnSeries.single γ (1 : k) : LaurentSeries k) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  let e : VF M := L.ι (HahnSeries.single γ 1)
  have he0 : e ≠ 0 := (map_ne_zero L.ι).mpr he_ne
  have heS : e.val ∈ (S.C.base : Set M) := (L.base_vf e).mpr ⟨HahnSeries.single γ 1, rfl⟩
  have hfe : finiteValue e he0 = L.ratValue γ := by
    have hvf : PaperI.Section4.vfFiniteValue e he0 = L.vt ^ γ := by
      refine (PaperI.Section4.vfFiniteValue_eq_zpow_iff he0 L.t_ne_zero γ).mpr ?_
      change ambientValuation (L.ι (HahnSeries.single γ 1)) = ambientValuation (L.ι (laurentT k)) ^ γ
      rw [L.val_ι _ he_ne, HahnSeries.order_single one_ne_zero]
    rw [L.ratValue_intCast_v γ, ← hvf]
    apply Subtype.ext
    rw [PaperI.Section4.vfFiniteValue, DiamondIntegral.Section2.rvFiniteValue_val]
    rfl
  have h1 := L.proposition_4_6_1_aux (L.gammaNamed_ratValue_aux 0)
  have ho0 : L.muK (Bounded.o0 L.hc (ModelValueGroup M) (L.S.base : Set M)) =
      KL (ConsSet.pt k) false (-1 / 2) := by
    rw [← L.oD_ratValue_zero_eq_o0 (L.gammaNamed_ratValue_aux 0)]
    exact h1.1
  have hc0 : L.muK (Bounded.c0 L.hc (ModelValueGroup M) (L.S.base : Set M)) =
      KL (ConsSet.pt k) false (1 / 2) := by
    rw [← L.cD_ratValue_zero_eq_c0 (L.gammaNamed_ratValue_aux 0)]
    exact h1.2.2.1
  have ho : L.muK (Bounded.oD L.hc (ModelValueGroup M) hγ) =
      KL (ConsSet.pt k) false (-1 / 2 - γ) := by
    have hEq := FourierSection3.Bdd.oD_eq S e he0 heS
    have hcongr := FourierSection3.Bdd.oD_congr S hfe (FourierSection3.Bdd.hγe S e he0 heS) hγ
    have hmu : L.muK (Bounded.oD L.hc (ModelValueGroup M) hγ) =
        L.muKRC (S.jac e he0 heS) * L.muKRC (FourierSection3.Bdd.qInvS S) := by
      have h := congrArg L.muKRC (hcongr.symm.trans hEq)
      rw [map_mul] at h
      exact h
    have hjac : L.muKRC (S.jac e he0 heS) = L.muK (Bounded.jD L.hc hγ (ModelValueGroup M)) := by
      change L.muKRC (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M) _) = _
      rw [L.muKRC_toKRC_v]
      congr 1
      unfold Bounded.jD
      congr 1
      exact Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun p _ _ => by
        show (1 : Gamma M) * finiteValue e he0 = (1 : Gamma M) * L.ratValue γ
        rw [hfe])
    have hqinv : L.muKRC (FourierSection3.Bdd.qInvS S) =
        L.muK (Bounded.o0 L.hc (ModelValueGroup M) (L.S.base : Set M)) := rfl
    rw [hjac, hqinv, hj, ho0, ← KR.L_add] at hmu
    refine hmu.trans ?_
    congr 1
    ring
  have hc : L.muK (Bounded.cD L.hc (ModelValueGroup M) hγ) =
      KL (ConsSet.pt k) false (1 / 2 - γ) := by
    let ei : VF M := e⁻¹
    have hei0 : ei ≠ 0 := inv_ne_zero he0
    have heiS : ei.val ∈ (S.C.base : Set M) := S.inv_mem_base heS
    have hfei : finiteValue ei⁻¹ (inv_ne_zero hei0) = L.ratValue γ := by
      simpa only [ei, inv_inv] using hfe
    have hEq := FourierSection3.Bdd.cD_inv_eq S ei hei0 heiS
    have hcongr := FourierSection3.Bdd.cD_congr S hfei (FourierSection3.Bdd.hγi S ei hei0 heiS) hγ
    have hmu : L.muK (Bounded.cD L.hc (ModelValueGroup M) hγ) =
        L.muKRC (S.jac ei⁻¹ (inv_ne_zero hei0) (S.inv_mem_base heiS)) *
          L.muKRC (FourierSection3.Bdd.qS S) := by
      have h := congrArg L.muKRC (hcongr.symm.trans hEq)
      rw [map_mul] at h
      exact h
    have hjac : L.muKRC (S.jac ei⁻¹ (inv_ne_zero hei0) (S.inv_mem_base heiS)) =
        L.muK (Bounded.jD L.hc hγ (ModelValueGroup M)) := by
      change L.muKRC (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M) _) = _
      rw [L.muKRC_toKRC_v]
      congr 1
      unfold Bounded.jD
      congr 1
      exact Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun p _ _ => by
        show (1 : Gamma M) * finiteValue ei⁻¹ (inv_ne_zero hei0) = (1 : Gamma M) * L.ratValue γ
        rw [hfei])
    have hq : L.muKRC (FourierSection3.Bdd.qS S) =
        L.muK (Bounded.c0 L.hc (ModelValueGroup M) (L.S.base : Set M)) := rfl
    rw [hjac, hq, hj, hc0, ← KR.L_add] at hmu
    refine hmu.trans ?_
    congr 1
    ring
  exact ⟨hj, ho, hc⟩

end WithCharZero

end LaurentSetting

end SpecializingHK.PaperIII.Section4
