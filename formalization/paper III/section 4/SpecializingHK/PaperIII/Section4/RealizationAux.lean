import SpecializingHK.PaperIII.Section4.EvZ
import SpecializingHK.PaperIII.Section3.Basic

/-!
# Auxiliary lemmas for `Section4.Realization`

This file provides:
* Basic identities for `KL` (`KL_zero`, `KL_one`) and for `K0.consClass` / `resClass` of the empty
  set, the point, any `K`-definable singleton in `𝕂`, the affine line `𝔸^1_k`, and the torus
  `𝔾_{m,k} = 𝔸^1_k ∖ {0}`.
* The characterization `ratValue_eq_one_iff` (`L.ratValue w = 1 ↔ w = 0`).
* The evaluation of `L.evZ` on the degree-one point chart (`evZ_pointRES = 1`) and the torus chart
  (`evZ_torusRES = 𝕃 - 1`), deduced from `L.evZInvariant` without unfolding `L.rvtPow`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory Topology
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open DiamondIntegral.Section4 DiamondIntegral.Section4.RVMeasuredCharts
open DiamondIntegral.Section4.RVBoundedCharts
open DiamondIntegral.Section5
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] reducedLocallyClosedScheme_isReduced
  reducedLocallyClosedInclusion_isImmersion
  reducedPullback_isReduced

/-! ### Powers of `𝕃` and constructible classes over a point -/

section VarietiesOverPt

variable (k : Type) [Field k]

/-- `𝕃^1` is the image of `K0.L` in `𝐊_k`. -/
theorem KL_one :
    KL (ConsSet.pt k) false 1 = Kι (ConsSet.pt k) false (K0.L (ConsSet.pt k) false) := by
  rw [KL, KR.L_one]
  exact congrArg (Kι (ConsSet.pt k) false) (Polynomial.aeval_X (K0.L (ConsSet.pt k) false))

/-- Two constructible sets in the same affine space with equal carriers are equal. -/
private theorem consSet_mk_eq {m : ℕ} {A B : Set (Aff k m)}
    (hA : IsConstructible A) (hB : IsConstructible B) (h : A = B) :
    (⟨m, A, hA⟩ : ConsSet k) = ⟨m, B, hB⟩ := by
  subst h
  rfl

/-- The constructible class of the empty subset of `𝔸^m_k` is `0`. -/
theorem K0_consClass_empty (m : ℕ) (h : IsConstructible (∅ : Set (Aff k m))) :
    K0.consClass (⟨m, ∅, h⟩ : ConsSet k).toPt = (0 : K0Var (ConsSet.pt k)) := by
  let C : ConsSet k := ⟨m, ∅, h⟩
  let P : C.Partition :=
    { index := PEmpty
      piece := PEmpty.elim
      locallyClosed := fun i => i.elim
      partition := fun x => by
        simp only [C, Set.mem_empty_iff_false, false_iff]
        rintro ⟨i, -⟩
        exact i.elim }
  rw [K0.consClass, K0.one_eq_partition P (fun i => i.elim)]
  simp

/-- The constructible class of the point `𝔸^0_k = Spec k` is `1`. -/
theorem K0_consClass_pt :
    K0.consClass (ConsSet.pt k).toPt = (1 : K0Var (ConsSet.pt k)) := by
  rw [K0.consClass, K0.one_pt_eq_cls, K0.push_cls]
  apply K0.cls_iso
  refine RelVar.Iso.mk (CategoryTheory.Iso.refl _) ?_ ?_
  · change 𝟙 (Aff k 0) ≫ 𝟙 (Aff k 0) = 𝟙 (Aff k 0) ≫ (affStr k 0 ≫ inv (affStr k 0))
    simp
  · change ((𝟙 (Aff k 0) : Aff k 0 ⟶ Aff k 0).appTop).hom (0 : Γ(Aff k 0, ⊤)) = 0
    exact map_zero _

/-- The affine line `𝔸^1_k` as a variety over `k`. -/
private def aff1Var : Variety k where
  X := Aff k 1
  str := affStr k 1
  lft := aff_locallyOfFiniteType k 1
  compact := by
    have := aff_noetherianSpace k 1
    infer_instance
  sep := aff_isSeparated k 1
  red := by
    have : _root_.IsReduced (CommRingCat.of (MvPolynomial (Fin 1) k)) :=
      inferInstanceAs (_root_.IsReduced (MvPolynomial (Fin 1) k))
    infer_instance

/-- The affine line `𝔸^1_k` viewed as an admissible variety over `ConsSet.pt k` with phase `0`. -/
private def aff1Adm : Adm (ConsSet.pt k) false :=
  ⟨RelVar.mk (aff1Var k) (affStr k 1 ≫ inv (affStr k 0))
      (by simp [ConsSet.pt, ConsSet.univ, aff1Var]) (fun _ => Set.mem_univ _) 0,
    Or.inr rfl⟩

/-- The constructible class of `𝔸^1_k` over `Spec k` is `𝕃`. -/
theorem K0_consClass_aff1 :
    K0.consClass (ConsSet.univ k 1).toPt = K0.L (ConsSet.pt k) false := by
  have hL : K0.L (ConsSet.pt k) false = K0.cls (aff1Adm k) := by
    rw [← mul_one (K0.L (ConsSet.pt k) false), K0.one_pt_eq_cls, K0.L_mul_cls_adm]
    apply K0.cls_iso
    let fwd : reducedPullback (affStr k 0) (affStr k 1) ⟶ Aff k 1 :=
      reducedPullbackSnd (affStr k 0) (affStr k 1)
    let bwd : Aff k 1 ⟶ reducedPullback (affStr k 0) (affStr k 1) :=
      reducedPullbackLift (affStr k 0) (affStr k 1) (affStr k 1 ≫ inv (affStr k 0)) (𝟙 (Aff k 1))
        (by simp)
    refine RelVar.Iso.mk
      { hom := fwd
        inv := bwd
        hom_inv_id := by
          apply reducedPullback_hom_ext
          · change (fwd ≫ bwd) ≫ reducedPullbackFst (affStr k 0) (affStr k 1) =
              𝟙 _ ≫ reducedPullbackFst (affStr k 0) (affStr k 1)
            rw [Category.assoc]
            dsimp only [fwd, bwd]
            rw [reducedPullbackLift_fst, ← Category.assoc, ← reducedPullback_condition,
              Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
          · change (fwd ≫ bwd) ≫ reducedPullbackSnd (affStr k 0) (affStr k 1) =
              𝟙 _ ≫ reducedPullbackSnd (affStr k 0) (affStr k 1)
            rw [Category.assoc]
            dsimp only [fwd, bwd]
            rw [reducedPullbackLift_snd, Category.comp_id, Category.id_comp]
        inv_hom_id := reducedPullbackLift_snd _ _ _ _ _ }
      (by
        change reducedPullbackSnd (affStr k 0) (affStr k 1) ≫ (affStr k 1 ≫ inv (affStr k 0)) =
          reducedPullbackFst (affStr k 0) (affStr k 1) ≫ 𝟙 (Aff k 0)
        rw [← Category.assoc, ← reducedPullback_condition, Category.assoc, IsIso.hom_inv_id,
          Category.comp_id])
      (by
        change (fwd.appTop).hom (0 : Γ(Aff k 1, ⊤)) =
          ((reducedPullbackFst (affStr k 0) (affStr k 1)).appTop).hom (0 : Γ(Aff k 0, ⊤))
        rw [map_zero, map_zero])
  rw [hL]
  let P : (ConsSet.univ k 1).Partition :=
    { index := PUnit
      piece := fun _ => Set.univ
      locallyClosed := fun _ => isClosed_univ.isLocallyClosed
      partition := fun _ => by
        simp only [ConsSet.univ, Set.mem_univ, true_iff]
        exact ⟨PUnit.unit, trivial, fun _ _ => Subsingleton.elim _ _⟩ }
  rw [K0.consClass, K0.one_eq_partition P (fun _ => subset_rfl)]
  simp only [Finset.univ_unique, Finset.sum_singleton, K0.push_cls]
  let f1 : reducedLocallyClosedScheme (Set.univ : Set (Aff k 1)) isClosed_univ.isLocallyClosed ⟶
      Aff k 1 :=
    reducedLocallyClosedInclusion Set.univ isClosed_univ.isLocallyClosed
  have hrange : Set.range f1 = Set.range (𝟙 (Aff k 1)) := by
    rw [reducedLocallyClosedInclusion_range]
    ext x
    simp
  have : _root_.IsReduced (CommRingCat.of (MvPolynomial (Fin 1) k)) :=
    inferInstanceAs (_root_.IsReduced (MvPolynomial (Fin 1) k))
  let eiso := reducedImmersionIso f1 (𝟙 (Aff k 1)) hrange
  apply K0.cls_iso
  refine RelVar.Iso.mk eiso ?_ ?_
  · change eiso.hom ≫ (affStr k 1 ≫ inv (affStr k 0)) = f1 ≫ (affStr k 1 ≫ inv (affStr k 0))
    have hfac : eiso.hom ≫ 𝟙 (Aff k 1) = f1 := reducedImmersionIso_fac f1 (𝟙 (Aff k 1)) hrange
    rw [Category.comp_id] at hfac
    rw [hfac]
  · change (eiso.hom.appTop).hom (0 : Γ(Aff k 1, ⊤)) = 0
    exact map_zero _

/-- The origin `Z_0 = V(X_0) ⊆ 𝔸^1_k`. -/
def originLocus : Set (Aff k 1) :=
  PrimeSpectrum.zeroLocus ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 1) k))

/-- The multiplicative group `𝔾_m = 𝔸^1_k ∖ V(X_0)`. -/
def gmLocus : Set (Aff k 1) := (originLocus k)ᶜ

/-- The origin `V(X_0)` is closed in `𝔸^1_k`. -/
theorem originLocus_isClosed : IsClosed (originLocus k) :=
  PrimeSpectrum.isClosed_zeroLocus _

/-- The multiplicative group `𝔾_m = 𝔸^1_k ∖ V(X_0)` is open in `𝔸^1_k`. -/
theorem gmLocus_isOpen : IsOpen (gmLocus k) :=
  (originLocus_isClosed k).isOpen_compl

/-- The multiplicative group `𝔾_m` is constructible in `𝔸^1_k`. -/
theorem gmLocus_isConstructible : IsConstructible (gmLocus k) :=
  (PrimeSpectrum.isRetrocompact_zeroLocus_compl (Set.finite_singleton _)).isConstructible
    (gmLocus_isOpen k)

/-- The origin `V(X_0)` is constructible in `𝔸^1_k`. -/
theorem originLocus_isConstructible : IsConstructible (originLocus k) := by
  rw [← isConstructible_compl]
  exact gmLocus_isConstructible k

/-- The closed immersion `Spec k = 𝔸^0_k ↪ 𝔸^1_k` with image `V(X_0)`. -/
private def originEval : MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin 0) k :=
  MvPolynomial.aeval (fun _ => (0 : MvPolynomial (Fin 0) k))

private def originIncl : MvPolynomial (Fin 0) k →ₐ[k] MvPolynomial (Fin 1) k :=
  MvPolynomial.rename Fin.elim0

private theorem originEval_comp_incl :
    (originEval k).comp (originIncl k) = AlgHom.id k (MvPolynomial (Fin 0) k) := by
  apply MvPolynomial.algHom_ext
  intro j
  exact j.elim0

private theorem originEval_surjective : Function.Surjective (originEval k).toRingHom :=
  fun f => ⟨originIncl k f, AlgHom.congr_fun (originEval_comp_incl k) f⟩

private def originSection : Aff k 0 ⟶ Aff k 1 :=
  Spec.map (CommRingCat.ofHom (originEval k).toRingHom)

private def originRetract : Aff k 1 ⟶ Aff k 0 :=
  Spec.map (CommRingCat.ofHom (originIncl k).toRingHom)

private theorem originSection_isClosedImmersion : IsClosedImmersion (originSection k) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (originEval k).toRingHom)
    (originEval_surjective k)

private theorem originSection_range : Set.range (originSection k) = originLocus k := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    rw [originLocus, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change originEval k (MvPolynomial.X 0) ∈ x.asIdeal
    simp [originEval]
  · intro hq
    rw [originLocus, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hq
    refine ⟨originRetract k q, ?_⟩
    apply PrimeSpectrum.ext
    ext f
    change originIncl k (originEval k f) ∈ q.asIdeal ↔ f ∈ q.asIdeal
    have hdiff : f - originIncl k (originEval k f) ∈ q.asIdeal := by
      induction f using MvPolynomial.induction_on with
      | C c =>
        rw [← MvPolynomial.algebraMap_eq, (originEval k).commutes c, (originIncl k).commutes c,
          sub_self]
        exact q.asIdeal.zero_mem
      | add f g hf hg =>
        rw [map_add, map_add, add_sub_add_comm]
        exact q.asIdeal.add_mem hf hg
      | mul_X f i hf =>
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have hx0 : originEval k (MvPolynomial.X 0) = 0 := by simp [originEval]
        rw [map_mul, hx0, mul_zero, map_zero, sub_zero]
        exact q.asIdeal.mul_mem_left f hq
    constructor
    · intro hf
      have : f = (f - originIncl k (originEval k f)) + originIncl k (originEval k f) := by ring
      rw [this]
      exact q.asIdeal.add_mem hdiff hf
    · intro hf
      have : originIncl k (originEval k f) = f - (f - originIncl k (originEval k f)) := by ring
      rw [this]
      exact q.asIdeal.sub_mem hf hdiff

/-- The constructible class of the origin `V(X_0) ⊆ 𝔸^1_k` is `1`. -/
theorem K0_consClass_originLocus :
    K0.consClass (⟨1, originLocus k, originLocus_isConstructible k⟩ : ConsSet k).toPt =
      (1 : K0Var (ConsSet.pt k)) := by
  let C : ConsSet k := ⟨1, originLocus k, originLocus_isConstructible k⟩
  let P : C.Partition :=
    { index := PUnit
      piece := fun _ => originLocus k
      locallyClosed := fun _ => (originLocus_isClosed k).isLocallyClosed
      partition := fun x => by
        simp only [C]
        exact ⟨fun hx => ⟨PUnit.unit, hx, fun _ _ => Subsingleton.elim _ _⟩,
          fun ⟨_, hx, _⟩ => hx⟩ }
  rw [K0.consClass, K0.one_eq_partition P (fun _ => subset_rfl)]
  simp only [Finset.univ_unique, Finset.sum_singleton, K0.push_cls, K0.one_pt_eq_cls]
  have : IsClosedImmersion (originSection k) := originSection_isClosedImmersion k
  have : _root_.IsReduced (CommRingCat.of (MvPolynomial (Fin 0) k)) :=
    inferInstanceAs (_root_.IsReduced (MvPolynomial (Fin 0) k))
  let f1 := reducedLocallyClosedInclusion (originLocus k) (originLocus_isClosed k).isLocallyClosed
  have hrange : Set.range f1 = Set.range (originSection k) := by
    rw [reducedLocallyClosedInclusion_range, originSection_range]
  let eiso := reducedImmersionIso f1 (originSection k) hrange
  have hsec_over : originSection k ≫ affStr k 1 = affStr k 0 := by
    unfold originSection affStr
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => (originEval k).commutes c)
  apply K0.cls_iso
  refine RelVar.Iso.mk eiso ?_ ?_
  · have hfac : eiso.hom ≫ originSection k = f1 := reducedImmersionIso_fac f1 (originSection k) hrange
    change eiso.hom ≫ 𝟙 (Aff k 0) = f1 ≫ (affStr k 1 ≫ inv (affStr k 0))
    rw [Category.comp_id, ← hfac, Category.assoc, ← Category.assoc (originSection k), hsec_over,
      IsIso.hom_inv_id, Category.comp_id]
  · change (eiso.hom.appTop).hom (0 : Γ(Aff k 0, ⊤)) = 0
    exact map_zero _

/-- The constructible class of `𝔾_m = 𝔸^1_k ∖ {0}` is `𝕃 - 1`. -/
theorem K0_consClass_gmLocus :
    K0.consClass (⟨1, gmLocus k, gmLocus_isConstructible k⟩ : ConsSet k).toPt =
      K0.L (ConsSet.pt k) false - 1 := by
  let C0 : ConsSet k := ⟨1, originLocus k, originLocus_isConstructible k⟩
  let Cgm : ConsSet k := ⟨1, gmLocus k, gmLocus_isConstructible k⟩
  let P : (ConsSet.univ k 1).Partition :=
    { index := Bool
      piece := fun b => if b then originLocus k else gmLocus k
      locallyClosed := fun b => by
        cases b
        · exact (gmLocus_isOpen k).isLocallyClosed
        · exact (originLocus_isClosed k).isLocallyClosed
      partition := fun x => by
        simp only [ConsSet.univ, Set.mem_univ, true_iff]
        by_cases hx : x ∈ originLocus k
        · refine ⟨true, hx, fun b hb => ?_⟩
          cases b
          · exact False.elim (hb hx)
          · rfl
        · refine ⟨false, hx, fun b hb => ?_⟩
          cases b
          · rfl
          · exact False.elim (hx hb) }
  have hsplit :
      (K0.consClass (e := false) (ConsSet.univ k 1).toPt : K0Var (ConsSet.pt k)) =
        K0.consClass C0.toPt + K0.consClass Cgm.toPt := by
    let P0 : C0.Partition :=
      { index := PUnit
        piece := fun _ => originLocus k
        locallyClosed := fun _ => (originLocus_isClosed k).isLocallyClosed
        partition := fun x =>
          ⟨fun hx => ⟨PUnit.unit, hx, fun _ _ => Subsingleton.elim _ _⟩, fun ⟨_, hx, _⟩ => hx⟩ }
    let Pgm : Cgm.Partition :=
      { index := PUnit
        piece := fun _ => gmLocus k
        locallyClosed := fun _ => (gmLocus_isOpen k).isLocallyClosed
        partition := fun x =>
          ⟨fun hx => ⟨PUnit.unit, hx, fun _ _ => Subsingleton.elim _ _⟩, fun ⟨_, hx, _⟩ => hx⟩ }
    rw [K0.consClass, K0.consClass, K0.consClass,
      K0.one_eq_partition P (fun _ => Set.subset_univ _),
      K0.one_eq_partition P0 (fun _ => subset_rfl),
      K0.one_eq_partition Pgm (fun _ => subset_rfl)]
    simp only [map_sum, Finset.univ_unique, Finset.sum_singleton, K0.push_cls]
    rw [Fintype.sum_bool]
    rfl
  rw [K0_consClass_aff1 k, K0_consClass_originLocus k] at hsplit
  exact eq_sub_of_add_eq' hsplit.symm

end VarietiesOverPt

/-! ### Residue classes and evaluation of `ev^ℤ` on point and torus charts -/

section RealizationHelpers

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- The class of the empty residue set in `K_0(Var_k)` is `0`. -/
theorem resClass_empty {m : ℕ} (h : ResDef (L.S.base : Set M) (∅ : Set (Fin m → Res M))) :
    letI := L.residueAlgebra
    resClass L.hc L.S.model00 L.S.base L.setup_residueField (∅ : Set (Fin m → Res M)) h = 0 := by
  let := L.residueAlgebra
  have hZ : (resSet L.hc L.S.model00 L.S.base L.setup_residueField (∅ : Set (Fin m → Res M)) h) =
      ⟨m, ∅, IsConstructible.empty⟩ := by
    unfold resSet
    apply consSet_mk_eq
    have huniq := (lemma_4_1_1 L.hc L.S.model00 L.S.base L.setup_residueField
      (∅ : Set (Fin m → Res M)) h).2
    exact ((Classical.choose_spec huniq).2 ∅ ⟨IsConstructible.empty, fun _ => Iff.rfl⟩).symm
  unfold resClass
  rw [hZ]
  exact K0_consClass_empty k m IsConstructible.empty

/-- The class of `𝕂^0` (a point) in `K_0(Var_k)` is `1`. -/
theorem resClass_univ_zero
    (h : ResDef (L.S.base : Set M) (Set.univ : Set (Fin 0 → Res M))) :
    letI := L.residueAlgebra
    resClass L.hc L.S.model00 L.S.base L.setup_residueField
      (Set.univ : Set (Fin 0 → Res M)) h = 1 := by
  let := L.residueAlgebra
  have hZ : (resSet L.hc L.S.model00 L.S.base L.setup_residueField
      (Set.univ : Set (Fin 0 → Res M)) h) = ConsSet.pt k := by
    unfold resSet ConsSet.pt ConsSet.univ
    apply consSet_mk_eq
    have huniq := (lemma_4_1_1 L.hc L.S.model00 L.S.base L.setup_residueField
      (Set.univ : Set (Fin 0 → Res M)) h).2
    exact ((Classical.choose_spec huniq).2 Set.univ ⟨IsConstructible.univ, fun _ => Iff.rfl⟩).symm
  unfold resClass
  rw [hZ]
  exact K0_consClass_pt k

/-- Any `K`-definable singleton `{y} ⊆ 𝕂^1` has class `1` in `K_0(Var_k)`. -/
theorem resClass_singleton (y : Fin 1 → Res M)
    (h : ResDef (L.S.base : Set M) ({y} : Set (Fin 1 → Res M))) :
    letI := L.residueAlgebra
    resClass L.hc L.S.model00 L.S.base L.setup_residueField ({y} : Set (Fin 1 → Res M)) h = 1 := by
  let := L.residueAlgebra
  have huniv0 : ResDef (L.S.base : Set M) (Set.univ : Set (Fin 0 → Res M)) :=
    ⟨SpecialTransformations.DefinableGeometry.DefSet.univ
      (SpecialTransformations.Section4.rawRVSpace (M := M) 0) (L.S.base : Set M), rfl⟩
  let e : ({y} : Set (Fin 1 → Res M)) ≃ (Set.univ : Set (Fin 0 → Res M)) :=
    { toFun := fun _ => ⟨Fin.elim0, Set.mem_univ _⟩
      invFun := fun _ => ⟨y, rfl⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext hx.symm
      right_inv := fun ⟨x, _⟩ => Subtype.ext (Subsingleton.elim _ _) }
  have hgraph : {w : Fin (1 + 0) → Res M |
      ∃ z : ({y} : Set (Fin 1 → Res M)), w = Fin.append z.1 (e z).1} = {y} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩
      have hz' : z = y := hz
      subst z
      funext i
      fin_cases i
      rfl
    · intro hw
      subst w
      refine ⟨⟨y, rfl⟩, ?_⟩
      funext i
      fin_cases i
      rfl
  have hgraph_def : ResDef (L.S.base : Set M) {w : Fin (1 + 0) → Res M |
      ∃ z : ({y} : Set (Fin 1 → Res M)), w = Fin.append z.1 (e z).1} := by
    rw [hgraph]
    exact h
  exact (lemma_4_1_2 L.hc L.S.model00 L.S.base L.setup_residueField
    {y} h Set.univ huniv0 e hgraph_def).trans (L.resClass_univ_zero huniv0)

/-- The class of `𝕂^× ⊆ 𝕂^1` in `K_0(Var_k)` is `𝕃 - 1`. -/
theorem resClass_gm
    (h : ResDef (L.S.base : Set M) {x : Fin 1 → Res M | x 0 ≠ 0}) :
    letI := L.residueAlgebra
    resClass L.hc L.S.model00 L.S.base L.setup_residueField
      {x : Fin 1 → Res M | x 0 ≠ 0} h = K0.L (ConsSet.pt k) false - 1 := by
  let := L.residueAlgebra
  have hZ : (resSet L.hc L.S.model00 L.S.base L.setup_residueField
      {x : Fin 1 → Res M | x 0 ≠ 0} h) = ⟨1, gmLocus k, gmLocus_isConstructible k⟩ := by
    unfold resSet
    apply consSet_mk_eq
    have huniq := (lemma_4_1_1 L.hc L.S.model00 L.S.base L.setup_residueField
      {x : Fin 1 → Res M | x 0 ≠ 0} h).2
    have hpt : ∀ x : Fin 1 → Res M, x ∈ {x : Fin 1 → Res M | x 0 ≠ 0} ↔
        tuplePoint (k := k) x ∈ gmLocus k := by
      intro x
      change x 0 ≠ 0 ↔ ¬ tuplePoint (k := k) x ∈ originLocus k
      rw [originLocus, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
      change x 0 ≠ 0 ↔ ¬ MvPolynomial.aeval x (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) = 0
      rw [MvPolynomial.aeval_X]
    exact ((Classical.choose_spec huniq).2 (gmLocus k) ⟨gmLocus_isConstructible k, hpt⟩).symm
  unfold resClass
  rw [hZ]
  exact K0_consClass_gmLocus k

/-- Equal definable residue sets have the same class in `K_0(Var_k)`. -/
theorem resClass_eq_of_eq {m : ℕ} {Y₁ Y₂ : Set (Fin m → Res M)} (h : Y₁ = Y₂)
    (h₁ : ResDef (L.S.base : Set M) Y₁) (h₂ : ResDef (L.S.base : Set M) Y₂) :
    letI := L.residueAlgebra
    resClass L.hc L.S.model00 L.S.base L.setup_residueField Y₁ h₁ =
      resClass L.hc L.S.model00 L.S.base L.setup_residueField Y₂ h₂ := by
  cases h
  rfl

/-- `L.ratValue w = 1` if and only if `w = 0`. -/
theorem ratValue_eq_one_iff (w : ℚ) : L.ratValue w = 1 ↔ w = 0 := by
  constructor
  · intro hw
    have hpow : L.vt ^ w.num = 1 := by
      rw [← L.ratValue_spec w, hw, one_pow]
    have hvt_eq : L.vt = L.vt ^ (1 + w.num) := by
      rw [zpow_add, zpow_one, hpow, mul_one]
    have ham_eq : ambientValuation L.t = ambientValuation L.t ^ (1 + w.num) :=
      (SpecializingHK.PaperI.Section4.vfFiniteValue_eq_zpow_iff
        L.t_ne_zero L.t_ne_zero (1 + w.num)).mp hvt_eq
    have hvt0 : 0 < ambientValuation L.t :=
      pos_iff_ne_zero.mpr (ambientValuation.ne_zero_iff.mpr L.t_ne_zero)
    have ham_pow : ambientValuation L.t ^ w.num = 1 := by
      rw [zpow_add₀ hvt0.ne', zpow_one] at ham_eq
      exact mul_left_cancel₀ hvt0.ne' (by rw [mul_one]; exact ham_eq.symm)
    have hnum : w.num = 0 := by
      cases hn : w.num with
      | ofNat m =>
        cases m with
        | zero => rfl
        | succ m =>
          rw [hn, Int.ofNat_eq_natCast, zpow_natCast] at ham_pow
          exact absurd ham_pow (ne_of_lt (pow_lt_one₀ hvt0.le L.ambientValuation_t_lt_one
            (Nat.succ_ne_zero m)))
      | negSucc m =>
        rw [hn, zpow_negSucc] at ham_pow
        have hlt : ambientValuation L.t ^ (m + 1) < 1 :=
          pow_lt_one₀ hvt0.le L.ambientValuation_t_lt_one (Nat.succ_ne_zero m)
        have hgt : 1 < (ambientValuation L.t ^ (m + 1))⁻¹ :=
          (one_lt_inv₀ (pow_pos hvt0 _)).mpr hlt
        exact absurd ham_pow (ne_of_gt hgt)
    exact Rat.num_eq_zero.mp hnum
  · rintro rfl
    have h := L.ratValue_spec 0
    simpa using h

/-- The degree-`0` bounded chart on the singleton `{![1]}` with volume `1`, isomorphic to
`RVBoundedRing.unit L.baseRV` and sharing the domain and corrected weight of `pointRES`. -/
def pointZeroChart : BoundedChart L.baseRV 0 where
  arity := 1
  domain := {![GammaParameters.raw (Bounded.oneCode (M := M))]}
  domain_definable :=
    DiamondIntegral.Section4.RVPointChoices.point_tuple_definable L.baseRV
      (Bounded.oneCode (M := M)) (DiamondIntegral.Section4.GammaRVLifts.rvNames L.baseRV).one_mem
  coordinate := fun _ => Fin.elim0
  coordinate_definable := by
    have hdom := DiamondIntegral.Section4.RVPointChoices.point_tuple_definable L.baseRV
      (Bounded.oneCode (M := M)) (DiamondIntegral.Section4.GammaRVLifts.rvNames L.baseRV).one_mem
    have hpre := hdom.preimage_real (fun _ : Fin (0 + 1) => SortTag.rv)
      (DiamondIntegral.Section4.FiniteTupleBlocks.headIndex 0 1)
    convert hpre using 1
    ext w
    change (w ∘ DiamondIntegral.Section4.FiniteTupleBlocks.headIndex 0 1 ∈
        ({![GammaParameters.raw (Bounded.oneCode (M := M))]} : Set (Fin 1 → M)) ∧
        (Fin.elim0 : Fin 0 → M) = w ∘ DiamondIntegral.Section4.FiniteTupleBlocks.tailIndex 0 1) ↔
      w ∘ DiamondIntegral.Section4.FiniteTupleBlocks.headIndex 0 1 ∈
        ({![GammaParameters.raw (Bounded.oneCode (M := M))]} : Set (Fin 1 → M)) ∧
        w ∈ sortedUniverse (fun _ : Fin (0 + 1) => SortTag.rv)
    constructor
    · rintro ⟨hw, _⟩
      refine ⟨hw, fun i => ?_⟩
      have hi : i = DiamondIntegral.Section4.FiniteTupleBlocks.headIndex 0 1 0 :=
        Fin.ext (Nat.lt_one_iff.mp i.2)
      rw [hi]
      exact hdom.proper _ hw 0
    · rintro ⟨hw, _⟩
      exact ⟨hw, Subsingleton.elim _ _⟩
  coordinate_proper := fun _ _ i => i.elim0
  finite_fibres := fun _ =>
    (Set.finite_singleton ![GammaParameters.raw (Bounded.oneCode (M := M))]).subset
      (fun _ h => h.1)
  volume := fun _ => 1
  volume_definable :=
    constant_volume_definable L.baseRV _
      (DiamondIntegral.Section4.RVPointChoices.point_tuple_definable L.baseRV
        (Bounded.oneCode (M := M)) (DiamondIntegral.Section4.GammaRVLifts.rvNames L.baseRV).one_mem)
      1 (DiamondIntegral.Section4.GammaGroupNames.one_definable_base L.baseRV)
  domain_bounded := by
    refine ⟨1, fun u hu i _ => ?_⟩
    have hu' : u = ![GammaParameters.raw (Bounded.oneCode (M := M))] := hu
    subst hu'
    fin_cases i
    have h1 : codeValue (GammaParameters.raw (Bounded.oneCode (M := M))) = 1 := by
      rw [codeValue_raw]
      apply Subtype.ext
      exact RVOperations.vrv_one
    change (1 : Values.Gamma (M := M))⁻¹ ≤
        codeValue (GammaParameters.raw (Bounded.oneCode (M := M))) ∧
      codeValue (GammaParameters.raw (Bounded.oneCode (M := M))) ≤ 1
    rw [h1, inv_one]
    exact ⟨le_rfl, le_rfl⟩

/-- `pointZeroChart` is isomorphic to the unit bounded chart `RVBoundedRing.unit L.baseRV`. -/
def pointZeroChart_iso_unit :
    Iso L.pointZeroChart.toChart (RVBoundedRing.unit L.baseRV).toChart where
  equiv :=
    { toFun := fun _ => ⟨Fin.elim0, Set.mem_univ _⟩
      invFun := fun _ => ⟨![GammaParameters.raw (Bounded.oneCode (M := M))], rfl⟩
      left_inv := fun u => Subtype.ext u.property.symm
      right_inv := fun u => Subtype.ext (funext fun i => Fin.elim0 i) }
  graph_definable := by
    have hdom := DiamondIntegral.Section4.RVPointChoices.point_tuple_definable L.baseRV
      (Bounded.oneCode (M := M)) (DiamondIntegral.Section4.GammaRVLifts.rvNames L.baseRV).one_mem
    change DefinableOverBase L.baseRV (fun _ : Fin 1 => SortTag.rv) _
    convert hdom using 1
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      have hu : u.val = ![GammaParameters.raw (Bounded.oneCode (M := M))] := u.property
      rw [hu]
      change DiamondIntegral.Section4.FiniteTupleBlocks.join 0 1
        ![GammaParameters.raw (Bounded.oneCode (M := M))] Fin.elim0 =
        ![GammaParameters.raw (Bounded.oneCode (M := M))]
      funext i
      fin_cases i
      rfl
    · intro hw
      have hw' : w = ![GammaParameters.raw (Bounded.oneCode (M := M))] := hw
      refine ⟨⟨![GammaParameters.raw (Bounded.oneCode (M := M))], rfl⟩, ?_⟩
      rw [hw']
      funext i
      fin_cases i
      rfl
  weight_eq := fun _ => by
    simp [Chart.correctedWeight, pointZeroChart, RVBoundedRing.unit, RVBoundedCharts.weightedUnit,
      RVMeasuredCharts.weightedUnit]

/-- `ev^ℤ` of the degree-one point chart equals `1`. -/
theorem evZ_pointRES :
    L.evZ (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) = 1 := by
  have heq_set : ∀ (γ : Fin 1 → WithTop ℤ) (w : ℚ),
      L.evSet (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) γ w =
        L.evSet L.pointZeroChart γ w := by
    intro γ w
    ext x
    unfold evSet
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨hmem, hwt⟩
      refine ⟨hmem, ?_⟩
      have h1 : (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)).correctedWeight
          (fun i => (L.rvtPow (γ i) * residueRV (x i)).val) = 1 := by
        have h := DiamondIntegral.Section4.RVPointChoices.pointChart_weight
          L.baseRV (Bounded.oneCode (M := M))
          (DiamondIntegral.Section4.GammaRVLifts.rvNames L.baseRV).one_mem ⟨_, hmem⟩
        refine h.trans ?_
        apply Subtype.ext
        exact RVOperations.vrv_one
      have h2 : L.pointZeroChart.correctedWeight
          (fun i => (L.rvtPow (γ i) * residueRV (x i)).val) = 1 := by
        simp [Chart.correctedWeight, pointZeroChart]
      rw [h2, ← h1]
      exact hwt
    · rintro ⟨hmem, hwt⟩
      refine ⟨hmem, ?_⟩
      have h1 : (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)).correctedWeight
          (fun i => (L.rvtPow (γ i) * residueRV (x i)).val) = 1 := by
        have h := DiamondIntegral.Section4.RVPointChoices.pointChart_weight
          L.baseRV (Bounded.oneCode (M := M))
          (DiamondIntegral.Section4.GammaRVLifts.rvNames L.baseRV).one_mem ⟨_, hmem⟩
        refine h.trans ?_
        apply Subtype.ext
        exact RVOperations.vrv_one
      have h2 : L.pointZeroChart.correctedWeight
          (fun i => (L.rvtPow (γ i) * residueRV (x i)).val) = 1 := by
        simp [Chart.correctedWeight, pointZeroChart]
      rw [h1, ← h2]
      exact hwt
  have heq_evZ : L.evZ (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) =
      L.evZ L.pointZeroChart := by
    unfold evZ
    refine finsum_congr fun p => ?_
    congr 2
    exact L.resClass_eq_of_eq (m := 1) (heq_set p.1 p.2)
      (L.evSet_resDef (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) p.1 p.2)
      (L.evSet_resDef L.pointZeroChart p.1 p.2)
  exact heq_evZ.trans
    ((L.evZInvariant.iso 0 L.pointZeroChart (RVBoundedRing.unit L.baseRV)
      L.pointZeroChart_iso_unit).trans L.evZInvariant.unit)

/-- `ev^ℤ` of the torus chart equals `𝕃 - 1`. -/
theorem evZ_torusRES :
    L.evZ (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)) = KL _ false 1 - 1 := by
  have hcode_inK : ∀ t : CanonicalRV.RVSort M,
      (NonzeroRV t.val ∧ codeValue t.val = 1) ↔ (t ≠ 0 ∧ ValuedModelMap.inK t) := by
    intro t
    have hnz : NonzeroRV t.val ↔ t ≠ 0 := by
      constructor
      · intro h ht
        exact h.2 (by rw [ht, RVOperations.zero_val])
      · intro ht
        exact ⟨t.property, fun h0 => ht (Subtype.ext (h0.trans RVOperations.zero_val.symm))⟩
    constructor
    · rintro ⟨h1, h2⟩
      have ht0 : t ≠ 0 := hnz.mp h1
      refine ⟨ht0, (RVOperations.inK_iff t).mpr (Or.inr ?_)⟩
      have hv : Values.vrv t = 1 := by
        rw [codeValue, dite_eq_left h1] at h2
        exact congrArg Subtype.val h2
      change Values.valueEquiv Values.presentationValuation Values.presentation_compatible
        (Values.vrv t) = 1
      rw [hv]
      exact Values.paperValue_one
    · rintro ⟨ht0, hinK⟩
      have h1 : NonzeroRV t.val := hnz.mpr ht0
      refine ⟨h1, ?_⟩
      have habs : RVOperations.absoluteHom t = 1 :=
        ((RVOperations.inK_iff t).mp hinK).resolve_left ht0
      have hv : Values.vrv t = 1 := by
        apply (Values.valueEquiv Values.presentationValuation Values.presentation_compatible).injective
        exact habs.trans Values.paperValue_one.symm
      rw [codeValue, dite_eq_left h1]
      exact Subtype.ext hv
  have hterm : ∀ p : (Fin 1 → WithTop ℤ) × ℚ,
      Kι _ false (L.evClass (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)) p.1 p.2) *
          KL _ false (-p.2) =
        (KL _ false 1 - 1) *
          (Kι _ false (L.evClass (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) p.1 p.2) *
            KL _ false (-p.2)) := by
    intro ⟨γ, w⟩
    let r : CanonicalRV.RVSort M := L.rvtPow (γ 0)
    by_cases hcond : w = 0 ∧ γ 0 ≠ ⊤ ∧ r ≠ 0 ∧ ValuedModelMap.inK r
    · rcases hcond with ⟨rfl, hγtop, hr0, hrinK⟩
      obtain ⟨c, hc⟩ := exists_residueRV hrinK
      have hc0 : c ≠ 0 := fun h => hr0 (by rw [← hc, h, residueRV_zero])
      have hPset :
          (L.evSet (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) γ 0 : Set (Fin 1 → Res M)) =
            {![c⁻¹]} := by
        ext (x : Fin 1 → Res M)
        constructor
        · rintro ⟨_, _, hmem, _⟩
          have hmem' : (r * residueRV (x 0)).val = (1 : CanonicalRV.RVSort M).val :=
            congrFun hmem (0 : Fin 1)
          have hmul : residueRV (c * x 0) = residueRV 1 := by
            rw [residueRV_mul, hc, residueRV_one]
            exact Subtype.ext hmem'
          have hcx : c * x 0 = 1 := residueRV_injective hmul
          have hxinv : x 0 = c⁻¹ := by
            rw [← inv_mul_cancel_left₀ hc0 (x 0), hcx, mul_one]
          funext i
          fin_cases i
          exact hxinv
        · intro hx
          have hx' : x = ![c⁻¹] := hx
          subst hx'
          have hinv0 : c⁻¹ ≠ 0 := inv_ne_zero hc0
          have hmem : (fun i : Fin 1 =>
              (L.rvtPow (γ i) * residueRV ((![c⁻¹] : Fin 1 → Res M) i)).val) ∈
              (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)).domain := by
            change (fun i : Fin 1 =>
              (L.rvtPow (γ i) * residueRV ((![c⁻¹] : Fin 1 → Res M) i)).val) =
              ![(1 : CanonicalRV.RVSort M).val]
            funext i
            fin_cases i
            change (r * residueRV c⁻¹).val = (1 : CanonicalRV.RVSort M).val
            rw [← hc, ← residueRV_mul, mul_inv_cancel₀ hc0, residueRV_one]
          refine ⟨fun i _ => by fin_cases i; exact hinv0,
            fun i hi => by fin_cases i; exact absurd hi hγtop, hmem, ?_⟩
          have hwt := DiamondIntegral.Section4.RVPointChoices.pointChart_weight
            L.baseRV (Bounded.oneCode (M := M))
            (DiamondIntegral.Section4.GammaRVLifts.rvNames L.baseRV).one_mem ⟨_, hmem⟩
          refine hwt.trans ?_
          rw [(L.ratValue_eq_one_iff 0).mpr rfl]
          apply Subtype.ext
          exact RVOperations.vrv_one
      have hTset :
          (L.evSet (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)) γ 0 : Set (Fin 1 → Res M)) =
            {x : Fin 1 → Res M | x 0 ≠ 0} := by
        ext (x : Fin 1 → Res M)
        constructor
        · rintro ⟨hxne, _, _⟩
          exact hxne (0 : Fin 1) hγtop
        · intro hx0
          have hmul0 : r * residueRV (x 0) ≠ 0 := mul_ne_zero hr0 ((residueRV_ne_zero _).mpr hx0)
          have hmulK : ValuedModelMap.inK (r * residueRV (x 0)) :=
            (inK_mul_residueRV r (x 0)).mpr (Or.inl hrinK)
          have hcode := (hcode_inK (r * residueRV (x 0))).mpr ⟨hmul0, hmulK⟩
          have hmem : (fun i : Fin 1 => (L.rvtPow (γ i) * residueRV (x i)).val) ∈
              (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)).domain := by
            refine ⟨fun i => ?_, ?_⟩
            · fin_cases i; exact hcode.1
            · exact hcode.2
          refine ⟨fun i _ => by fin_cases i; exact hx0,
            fun i hi => by fin_cases i; exact absurd hi hγtop, hmem, ?_⟩
          change (1 : Values.Gamma (M := M)) *
              (∏ i : Fin 1, codeValue (L.rvtPow (γ i) * residueRV (x i)).val) = L.ratValue 0
          rw [Fin.prod_univ_one, one_mul, hcode.2, (L.ratValue_eq_one_iff 0).mpr rfl]
      have hPdef : ResDef (L.S.base : Set M) ({![c⁻¹]} : Set (Fin 1 → Res M)) := by
        rw [← hPset]
        exact L.evSet_resDef (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) γ 0
      have hTdef : ResDef (L.S.base : Set M) {x : Fin 1 → Res M | x 0 ≠ 0} := by
        rw [← hTset]
        exact L.evSet_resDef (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)) γ 0
      have hPcls : L.evClass (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) γ 0 = 1 :=
        (L.resClass_eq_of_eq (m := 1) hPset
          (L.evSet_resDef (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) γ 0) hPdef).trans
          (L.resClass_singleton ![c⁻¹] hPdef)
      have hTcls : L.evClass (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)) γ 0 =
          K0.L (ConsSet.pt k) false - 1 :=
        (L.resClass_eq_of_eq (m := 1) hTset
          (L.evSet_resDef (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)) γ 0) hTdef).trans
          (L.resClass_gm hTdef)
      rw [hPcls, hTcls, neg_zero, KL_zero (k := k), map_one, map_sub, map_one, ← KL_one k, mul_one,
        mul_one, mul_one]
    · have hPempty :
          (L.evSet (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) γ w : Set (Fin 1 → Res M)) =
            ∅ := by
        ext (x : Fin 1 → Res M)
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hxne, _, hmem, hwt⟩
        have h1 : (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)).correctedWeight
            (fun i : Fin 1 => (L.rvtPow (γ i) * residueRV (x i)).val) = 1 := by
          have h := DiamondIntegral.Section4.RVPointChoices.pointChart_weight
            L.baseRV (Bounded.oneCode (M := M))
            (DiamondIntegral.Section4.GammaRVLifts.rvNames L.baseRV).one_mem ⟨_, hmem⟩
          refine h.trans ?_
          apply Subtype.ext
          exact RVOperations.vrv_one
        have hw0 : w = 0 := (L.ratValue_eq_one_iff w).mp (hwt.symm.trans h1)
        have hmul1 : r * residueRV (x 0) = 1 := Subtype.ext (congrFun hmem (0 : Fin 1))
        have hr0 : r ≠ 0 := fun h => by
          rw [h, zero_mul] at hmul1
          exact zero_ne_one hmul1
        have hγtop : γ 0 ≠ ⊤ := fun h => hr0 (by change L.rvtPow (γ 0) = 0; rw [h]; rfl)
        have hx0 : x 0 ≠ 0 := hxne (0 : Fin 1) hγtop
        have hrinK : ValuedModelMap.inK r := by
          have h1K : ValuedModelMap.inK (r * residueRV (x 0)) := by
            rw [hmul1, ← residueRV_one]
            exact residueRV_inK 1
          exact ((inK_mul_residueRV r (x 0)).mp h1K).resolve_right hx0
        exact hcond ⟨hw0, hγtop, hr0, hrinK⟩
      have hTempty :
          (L.evSet (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)) γ w : Set (Fin 1 → Res M)) =
            ∅ := by
        ext (x : Fin 1 → Res M)
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hxne, _, hmem, hwt⟩
        have hcode0 : NonzeroRV (r * residueRV (x 0)).val ∧
            codeValue (r * residueRV (x 0)).val = 1 := ⟨hmem.1 0, hmem.2⟩
        have h1 : (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)).correctedWeight
            (fun i : Fin 1 => (L.rvtPow (γ i) * residueRV (x i)).val) = 1 := by
          change (1 : Values.Gamma (M := M)) *
              (∏ i : Fin 1, codeValue (L.rvtPow (γ i) * residueRV (x i)).val) = 1
          rw [Fin.prod_univ_one, one_mul]
          exact hcode0.2
        have hw0 : w = 0 := (L.ratValue_eq_one_iff w).mp (hwt.symm.trans h1)
        have ⟨hmul0, hmulK⟩ := (hcode_inK (r * residueRV (x 0))).mp hcode0
        have hr0 : r ≠ 0 := left_ne_zero_of_mul hmul0
        have hγtop : γ 0 ≠ ⊤ := fun h => hr0 (by change L.rvtPow (γ 0) = 0; rw [h]; rfl)
        have hx0 : x 0 ≠ 0 := hxne (0 : Fin 1) hγtop
        have hrinK : ValuedModelMap.inK r :=
          ((inK_mul_residueRV r (x 0)).mp hmulK).resolve_right hx0
        exact hcond ⟨hw0, hγtop, hr0, hrinK⟩
      have hPdef : ResDef (L.S.base : Set M) (∅ : Set (Fin 1 → Res M)) := by
        rw [← hPempty]
        exact L.evSet_resDef (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) γ w
      have hPcls : L.evClass (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) γ w = 0 :=
        (L.resClass_eq_of_eq (m := 1) hPempty
          (L.evSet_resDef (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) γ w) hPdef).trans
          (L.resClass_empty hPdef)
      have hTcls : L.evClass (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)) γ w = 0 :=
        (L.resClass_eq_of_eq (m := 1) hTempty
          (L.evSet_resDef (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)) γ w) hPdef).trans
          (L.resClass_empty hPdef)
      rw [hPcls, hTcls, map_zero, zero_mul, mul_zero]
  let s : Finset ((Fin 1 → WithTop ℤ) × ℚ) :=
    (L.evZ_finite (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base))).toFinset
  have hsuppP : Function.support
      (fun p : (Fin 1 → WithTop ℤ) × ℚ =>
        Kι _ false (L.evClass (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) p.1 p.2) *
          KL _ false (-p.2)) ⊆ (s : Set ((Fin 1 → WithTop ℤ) × ℚ)) := by
    intro p hp
    simp only [s, Finset.mem_coe, Set.Finite.mem_toFinset]
    change (L.evSet (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) p.1 p.2).Nonempty
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    apply hp
    have hempty' :
        (L.evSet (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) p.1 p.2 :
          Set (Fin 1 → Res M)) = ∅ := hempty
    have hdef : ResDef (L.S.base : Set M) (∅ : Set (Fin 1 → Res M)) := by
      rw [← hempty']
      exact L.evSet_resDef (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) p.1 p.2
    have hcls : L.evClass (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) p.1 p.2 = 0 :=
      (L.resClass_eq_of_eq (m := 1) hempty'
        (L.evSet_resDef (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) p.1 p.2) hdef).trans
        (L.resClass_empty hdef)
    change Kι _ false (L.evClass (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) p.1 p.2) *
        KL _ false (-p.2) = 0
    rw [hcls, map_zero, zero_mul]
  have hsuppT : Function.support
      (fun p : (Fin 1 → WithTop ℤ) × ℚ =>
        Kι _ false (L.evClass (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)) p.1 p.2) *
          KL _ false (-p.2)) ⊆ (s : Set ((Fin 1 → WithTop ℤ) × ℚ)) := by
    intro p hp
    apply hsuppP
    intro h0
    dsimp only at h0
    apply hp
    change Kι _ false (L.evClass (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)) p.1 p.2) *
        KL _ false (-p.2) = 0
    rw [hterm p, h0, mul_zero]
  have hevT : L.evZ (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)) =
      (KL _ false 1 - 1) * L.evZ (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) := by
    change (∑ᶠ p : (Fin 1 → WithTop ℤ) × ℚ,
        Kι _ false (L.evClass (RVBoundedCharts.ofRES (Bounded.torusRES L.S.base)) p.1 p.2) *
          KL _ false (-p.2)) =
      (KL _ false 1 - 1) * ∑ᶠ p : (Fin 1 → WithTop ℤ) × ℚ,
        Kι _ false (L.evClass (RVBoundedCharts.ofRES (Bounded.pointRES L.S.base)) p.1 p.2) *
          KL _ false (-p.2)
    rw [finsum_eq_sum_of_support_subset _ hsuppT, finsum_eq_sum_of_support_subset _ hsuppP,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => hterm p
  rw [hevT, L.evZ_pointRES, mul_one]

end LaurentSetting

end RealizationHelpers

end SpecializingHK.PaperIII.Section4
