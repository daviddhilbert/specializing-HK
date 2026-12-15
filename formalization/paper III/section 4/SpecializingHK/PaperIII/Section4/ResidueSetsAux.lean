import SpecializingHK.PaperIII.Section4.Comparison

/-!
# Auxiliary lemmas for `Section4.ResidueSets`

This file packages the comparison between the `DefOver`-class (`defClass`) of a `k`-definable
subset `Y ⊆ 𝕂^m` viewed over the point `ConsSet.pt k` with phase `0`, and the constructible class
`K0.consClass Z.toPt` of the constructible set `Z ⊆ 𝔸^m_k` whose `𝕂`-points are `Y`.

The identification is proved directly from the definition of `defClass`, `K0.phased_zero`, and the
closed immersion `𝔸^m_k ↪ 𝔸^{0+m+1}_k` sending `x ↦ (x, 0)`, which maps `Z` isomorphically onto the
graph of the zero phase on `Z`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology FirstOrder FirstOrder.Language
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
attribute [local instance] reducedLocallyClosedScheme_isReduced
  reducedLocallyClosedInclusion_isImmersion

/-! ### Coordinate zero-section `𝔸^m_k ↪ 𝔸^{0+m+1}_k` -/

section ZeroSection

variable (k : Type) [Field k]

private def evalZero (m : ℕ) :
    MvPolynomial (Fin (0 + m + 1)) k →ₐ[k] MvPolynomial (Fin m) k :=
  MvPolynomial.aeval
    (Fin.snoc (fun i : Fin (0 + m) => MvPolynomial.X (finCongr (Nat.zero_add m) i))
      (0 : MvPolynomial (Fin m) k))

private def inclPoly (m : ℕ) :
    MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin (0 + m + 1)) k :=
  MvPolynomial.rename (fun j : Fin m => ((finCongr (Nat.zero_add m)).symm j).castSucc)

private theorem evalZero_comp_inclPoly (m : ℕ) :
    (evalZero k m).comp (inclPoly k m) = AlgHom.id k (MvPolynomial (Fin m) k) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [evalZero, inclPoly]

private theorem evalZero_surjective (m : ℕ) : Function.Surjective (evalZero k m).toRingHom := by
  intro f
  exact ⟨inclPoly k m f, AlgHom.congr_fun (evalZero_comp_inclPoly k m) f⟩

private theorem sub_inclPoly_evalZero_mem (m : ℕ)
    (I : Ideal (MvPolynomial (Fin (0 + m + 1)) k))
    (hI : MvPolynomial.X (Fin.last (0 + m)) ∈ I)
    (f : MvPolynomial (Fin (0 + m + 1)) k) :
    f - inclPoly k m (evalZero k m f) ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h1 : evalZero k m (MvPolynomial.C c) = MvPolynomial.C c := (evalZero k m).commutes c
    have h2 : inclPoly k m (MvPolynomial.C c) = MvPolynomial.C c := (inclPoly k m).commutes c
    rw [h1, h2, sub_self]
    exact I.zero_mem
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    exact I.add_mem hf hg
  | mul_X f i hf =>
    have hsplit : f * MvPolynomial.X i - inclPoly k m (evalZero k m (f * MvPolynomial.X i)) =
        (f - inclPoly k m (evalZero k m f)) * MvPolynomial.X i +
          inclPoly k m (evalZero k m f) *
            (MvPolynomial.X i - inclPoly k m (evalZero k m (MvPolynomial.X i))) := by
      rw [map_mul, map_mul]
      ring
    rw [hsplit]
    refine I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ ?_)
    induction i using Fin.lastCases with
    | last =>
      have h0 : evalZero k m (MvPolynomial.X (Fin.last (0 + m))) = 0 := by simp [evalZero]
      rw [h0, map_zero, sub_zero]
      exact hI
    | cast j =>
      have hj : inclPoly k m (evalZero k m (MvPolynomial.X j.castSucc)) =
          MvPolynomial.X j.castSucc := by
        simp [evalZero, inclPoly]
      rw [hj, sub_self]
      exact I.zero_mem

private def zeroSection (m : ℕ) : Aff k m ⟶ Aff k (0 + m + 1) :=
  Spec.map (CommRingCat.ofHom (evalZero k m).toRingHom)

private def zeroRetract (m : ℕ) : Aff k (0 + m + 1) ⟶ Aff k m :=
  Spec.map (CommRingCat.ofHom (inclPoly k m).toRingHom)

private theorem zeroSection_isClosedImmersion (m : ℕ) : IsClosedImmersion (zeroSection k m) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (evalZero k m).toRingHom)
    (evalZero_surjective k m)

private theorem zeroSection_comp_zeroRetract (m : ℕ) :
    zeroSection k m ≫ zeroRetract k m = 𝟙 (Aff k m) := by
  unfold zeroSection zeroRetract
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (inclPoly k m).toRingHom ≫
      CommRingCat.ofHom (evalZero k m).toRingHom =
      𝟙 (CommRingCat.of (MvPolynomial (Fin m) k)) :=
    CommRingCat.hom_ext (RingHom.ext fun f => AlgHom.congr_fun (evalZero_comp_inclPoly k m) f)
  rw [h, Spec.map_id]

private theorem zeroSection_over (m : ℕ) :
    zeroSection k m ≫ affStr k (0 + m + 1) = affStr k m := by
  unfold zeroSection affStr
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun c => (evalZero k m).commutes c)

private theorem zeroRetract_zeroSection (m : ℕ) (x : Aff k m) :
    zeroRetract k m (zeroSection k m x) = x := by
  have h := congrArg (fun f : Aff k m ⟶ Aff k m => f x) (zeroSection_comp_zeroRetract k m)
  simpa using h

private theorem zeroSection_injective (m : ℕ) : Function.Injective (zeroSection k m) :=
  Function.LeftInverse.injective (zeroRetract_zeroSection k m)

private theorem zeroSection_mem_zeroLocus (m : ℕ) (x : Aff k m) :
    zeroSection k m x ∈ PrimeSpectrum.zeroLocus ({MvPolynomial.X (Fin.last (0 + m))} :
      Set (MvPolynomial (Fin (0 + m + 1)) k)) := by
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  change evalZero k m (MvPolynomial.X (Fin.last (0 + m))) ∈ x.asIdeal
  simp [evalZero]

private theorem zeroSection_zeroRetract_of_mem (m : ℕ) (q : Aff k (0 + m + 1))
    (hq : q ∈ PrimeSpectrum.zeroLocus ({MvPolynomial.X (Fin.last (0 + m))} :
      Set (MvPolynomial (Fin (0 + m + 1)) k))) :
    zeroSection k m (zeroRetract k m q) = q := by
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hq
  apply PrimeSpectrum.ext
  ext f
  change inclPoly k m (evalZero k m f) ∈ q.asIdeal ↔ f ∈ q.asIdeal
  have hdiff := sub_inclPoly_evalZero_mem k m q.asIdeal hq f
  constructor
  · intro hf
    have heq : f = (f - inclPoly k m (evalZero k m f)) + inclPoly k m (evalZero k m f) := by ring
    rw [heq]
    exact q.asIdeal.add_mem hdiff hf
  · intro hf
    have heq : inclPoly k m (evalZero k m f) = f - (f - inclPoly k m (evalZero k m f)) := by ring
    rw [heq]
    exact q.asIdeal.sub_mem hf hdiff

private theorem zeroSection_image (m : ℕ) (S : Set (Aff k m)) :
    zeroSection k m '' S =
      zeroRetract k m ⁻¹' S ∩
        PrimeSpectrum.zeroLocus ({MvPolynomial.X (Fin.last (0 + m))} :
          Set (MvPolynomial (Fin (0 + m + 1)) k)) := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simpa only [Set.mem_preimage, zeroRetract_zeroSection] using hx,
      zeroSection_mem_zeroLocus k m x⟩
  · rintro ⟨hqS, hq0⟩
    exact ⟨zeroRetract k m q, hqS, zeroSection_zeroRetract_of_mem k m q hq0⟩

private theorem zeroSection_image_isConstructible (m : ℕ) {S : Set (Aff k m)}
    (hS : IsConstructible S) : IsConstructible (zeroSection k m '' S) := by
  rw [zeroSection_image]
  have hpre : IsConstructible (zeroRetract k m ⁻¹' S) :=
    hS.preimage (PrimeSpectrum.continuous_comap (inclPoly k m).toRingHom)
      (fun _ _ _ => fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _)
  have hcl : IsConstructible
      (PrimeSpectrum.zeroLocus ({MvPolynomial.X (Fin.last (0 + m))} :
        Set (MvPolynomial (Fin (0 + m + 1)) k))) := by
    rw [← isConstructible_compl]
    exact (PrimeSpectrum.isRetrocompact_zeroLocus_compl (Set.finite_singleton _)).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  exact hpre.inter hcl

private theorem zeroSection_image_isLocallyClosed (m : ℕ) {S : Set (Aff k m)}
    (hS : IsLocallyClosed S) : IsLocallyClosed (zeroSection k m '' S) := by
  rw [zeroSection_image]
  exact (hS.preimage (zeroRetract k m).continuous).inter
    (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed

private theorem zeroRetract_tuplePoint {𝕂 : Type} [Field 𝕂] [Algebra k 𝕂] (m : ℕ)
    (w : Fin (0 + m + 1) → 𝕂) :
    zeroRetract k m (tuplePoint (k := k) w) =
      tuplePoint (k := k) (Fin.init w ∘ (finCongr (Nat.zero_add m)).symm) := by
  apply PrimeSpectrum.ext
  ext f
  change MvPolynomial.aeval w (inclPoly k m f) = 0 ↔
    MvPolynomial.aeval (Fin.init w ∘ (finCongr (Nat.zero_add m)).symm) f = 0
  simp only [inclPoly, MvPolynomial.aeval_rename]
  rfl

end ZeroSection

/-! ### Definable sets over `ConsSet.pt k` with phase `0` -/

section PtDefOver

variable {k 𝕂 : Type} [Field k] [CharZero k] [Field 𝕂] [IsAlgClosed 𝕂] [CharZero 𝕂] [Algebra k 𝕂]

/-- View a `k`-definable subset `Y ⊆ 𝕂^m` as a `k`-definable set over the point `ConsSet.pt k`
with phase `0`. -/
def ptDefOver {m : ℕ} (Y : Set (Fin m → 𝕂)) (hY : KDef k Y) :
    DefOver 𝕂 (ConsSet.pt k) false where
  n := m
  carrier := {v : Fin ((ConsSet.pt k).dim + m) → 𝕂 | v ∘ (finCongr (Nat.zero_add m)).symm ∈ Y}
  definable := hY.preimage_comp (finCongr (Nat.zero_add m)).symm
  liesOver := fun _ _ => Set.mem_univ _
  phase := fun _ => 0
  phase_definable := by
    have h1 : KDef k {w : Fin ((ConsSet.pt k).dim + m + 1) → 𝕂 |
        Fin.init w ∈ {v : Fin ((ConsSet.pt k).dim + m) → 𝕂 |
          v ∘ (finCongr (Nat.zero_add m)).symm ∈ Y}} :=
      (hY.preimage_comp (finCongr (Nat.zero_add m)).symm).preimage_comp Fin.castSucc
    have h2 : KDef k {w : Fin ((ConsSet.pt k).dim + m + 1) → 𝕂 |
        w (Fin.last ((ConsSet.pt k).dim + m)) = (0 : 𝕂)} :=
      Set.DefinableFun.ofPred_eq_const (Set.DefinableFun.proj Language.ring) ⟨0, map_zero _⟩
    exact h1.inter h2
  phase_zero := fun _ _ _ => rfl

/-- A `k`-definable bijection between `k`-definable sets induces an isomorphism of their
corresponding `DefOver` objects over `ConsSet.pt k` with phase `0`. -/
def ptDefOverIso {m m' : ℕ} {Y : Set (Fin m → 𝕂)} (hY : KDef k Y)
    {Y' : Set (Fin m' → 𝕂)} (hY' : KDef k Y') (h : Y ≃ Y')
    (hh : KDef k {w : Fin (m + m') → 𝕂 | ∃ y : Y, w = Fin.append y.1 (h y).1}) :
    DefOver.Iso (ptDefOver (k := k) (𝕂 := 𝕂) Y hY) (ptDefOver (k := k) (𝕂 := 𝕂) Y' hY') := by
  let e1 : Fin ((ConsSet.pt k).dim + m) ≃ Fin m := finCongr (Nat.zero_add m)
  let e2 : Fin ((ConsSet.pt k).dim + m') ≃ Fin m' := finCongr (Nat.zero_add m')
  let eqY : (ptDefOver (k := k) (𝕂 := 𝕂) Y hY).carrier ≃ Y :=
    { toFun := fun v => ⟨v.1 ∘ e1.symm, v.2⟩
      invFun := fun y => ⟨y.1 ∘ e1, by
        change (y.1 ∘ e1) ∘ e1.symm ∈ Y
        simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using y.2⟩
      left_inv := fun v => by
        apply Subtype.ext
        funext i
        simp [e1]
      right_inv := fun y => by
        apply Subtype.ext
        funext i
        simp [e1] }
  let eqY' : (ptDefOver (k := k) (𝕂 := 𝕂) Y' hY').carrier ≃ Y' :=
    { toFun := fun v => ⟨v.1 ∘ e2.symm, v.2⟩
      invFun := fun y => ⟨y.1 ∘ e2, by
        change (y.1 ∘ e2) ∘ e2.symm ∈ Y'
        simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using y.2⟩
      left_inv := fun v => by
        apply Subtype.ext
        funext i
        simp [e2]
      right_inv := fun y => by
        apply Subtype.ext
        funext i
        simp [e2] }
  let e : Fin (m + m') ≃ Fin (((ConsSet.pt k).dim + m) + ((ConsSet.pt k).dim + m')) :=
    finCongr (by change m + m' = (0 + m) + (0 + m'); omega)
  have he_cast (i : Fin m) :
      e (Fin.castAdd m' i) = Fin.castAdd ((ConsSet.pt k).dim + m') (e1.symm i) := by
    apply Fin.ext
    simp [e, e1]
  have he_nat (j : Fin m') :
      e (Fin.natAdd m j) = Fin.natAdd ((ConsSet.pt k).dim + m) (e2.symm j) := by
    apply Fin.ext
    change m + j.val = (0 + m) + j.val
    omega
  refine
    { toEquiv := eqY.trans (h.trans eqY'.symm)
      graph_definable := ?_
      base := fun _ i => i.elim0
      phase := fun _ => rfl }
  have hpre : KDef k {w : Fin (((ConsSet.pt k).dim + m) + ((ConsSet.pt k).dim + m')) → 𝕂 |
      w ∘ e ∈ {u : Fin (m + m') → 𝕂 | ∃ y : Y, u = Fin.append y.1 (h y).1}} :=
    hh.preimage_comp e
  have hset :
      {w : Fin (((ConsSet.pt k).dim + m) + ((ConsSet.pt k).dim + m')) → 𝕂 |
        ∃ a : (ptDefOver (k := k) (𝕂 := 𝕂) Y hY).carrier,
          w = Fin.append (m := (ConsSet.pt k).dim + m) (n := (ConsSet.pt k).dim + m')
            a.1 ((eqY.trans (h.trans eqY'.symm)) a).1} =
      {w : Fin (((ConsSet.pt k).dim + m) + ((ConsSet.pt k).dim + m')) → 𝕂 |
        w ∘ e ∈ {u : Fin (m + m') → 𝕂 | ∃ y : Y, u = Fin.append y.1 (h y).1}} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨eqY a, ?_⟩
      funext r
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · simp only [Function.comp_apply, he_cast, Fin.append_left]
        rfl
      · simp only [Function.comp_apply, he_nat, Fin.append_right]
        change ((h (eqY a)).1 ∘ e2) (e2.symm j) = (h (eqY a)).1 j
        simp
    · rintro ⟨y, hy⟩
      refine ⟨eqY.symm y, ?_⟩
      funext r
      have hre : w r = (w ∘ e) (e.symm r) := by simp
      rw [hre, hy]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · have hinv : e.symm (Fin.castAdd ((ConsSet.pt k).dim + m') i) = Fin.castAdd m' (e1 i) := by
          apply e.injective
          rw [Equiv.apply_symm_apply, he_cast]
          simp
        rw [hinv, Fin.append_left, Fin.append_left]
        rfl
      · have hinv : e.symm (Fin.natAdd ((ConsSet.pt k).dim + m) j) = Fin.natAdd m (e2 j) := by
          apply e.injective
          rw [Equiv.apply_symm_apply, he_nat]
          simp
        rw [hinv, Fin.append_right, Fin.append_right]
        change (h y).1 (e2 j) = ((h (eqY (eqY.symm y))).1 ∘ e2) j
        simp
  exact hset.symm ▸ hpre

/-- For a `k`-definable set `Y ⊆ 𝕂^m` cut out by a constructible set `Z ⊆ 𝔸^m_k`, the `defClass`
of `ptDefOver Y hY` equals the constructible class `K0.consClass Z.toPt` in `K_0(Var_k)`. -/
theorem defClass_ptDefOver {m : ℕ} {Y : Set (Fin m → 𝕂)} (hY : KDef k Y)
    (Z : Set (Aff k m)) (hZ : IsConstructible Z)
    (hZY : ∀ x : Fin m → 𝕂, x ∈ Y ↔ tuplePoint (k := k) x ∈ Z) :
    defClass (ptDefOver (k := k) (𝕂 := 𝕂) Y hY) =
      K0.consClass (⟨m, Z, hZ⟩ : ConsSet k).toPt := by
  let A : DefOver 𝕂 (ConsSet.pt k) false := ptDefOver (k := k) (𝕂 := 𝕂) Y hY
  let C : ConsSet k := ⟨m, Z, hZ⟩
  have : IsClosedImmersion (zeroSection k m) := zeroSection_isClosedImmersion k m
  have hG : A.graphCarrier = zeroSection k m '' Z := by
    apply constructible_eq_of_tuplePoints (k := k) (𝕂 := 𝕂)
      A.graphCarrier (zeroSection k m '' Z) (A.graphCarrier_spec).1
      (zeroSection_image_isConstructible k m hZ)
    intro w
    change tuplePoint (k := k) w ∈ A.graphCarrier ↔ tuplePoint (k := k) w ∈ zeroSection k m '' Z
    rw [(A.graphCarrier_spec).2 w, zeroSection_image, Set.mem_inter_iff, Set.mem_preimage,
      zeroRetract_tuplePoint]
    have h0 : tuplePoint (k := k) w ∈
        PrimeSpectrum.zeroLocus ({MvPolynomial.X (Fin.last (0 + m))} :
          Set (MvPolynomial (Fin (0 + m + 1)) k)) ↔ w (Fin.last (0 + m)) = 0 := by
      rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
      change MvPolynomial.aeval (w : Fin (0 + m + 1) → 𝕂) (MvPolynomial.X (Fin.last (0 + m))) = 0 ↔
        w (Fin.last (0 + m)) = 0
      rw [MvPolynomial.aeval_X]
    rw [h0]
    exact and_congr (hZY (Fin.init w ∘ (finCongr (Nat.zero_add m)).symm)) Iff.rfl
  let P := C.partition
  let P' : A.graphSet.Partition :=
    { index := P.index
      piece := fun i => zeroSection k m '' P.piece i
      locallyClosed := fun i => zeroSection_image_isLocallyClosed k m (P.locallyClosed i)
      partition := fun q => by
        change q ∈ A.graphCarrier ↔ _
        rw [hG]
        constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨i, hi, huniq⟩ := (P.partition x).mp hx
          refine ⟨i, ⟨x, hi, rfl⟩, fun j hj => ?_⟩
          rcases hj with ⟨y, hy, hyx⟩
          have hxy : y = x := zeroSection_injective k m hyx
          exact huniq j (hxy ▸ hy)
        · rintro ⟨i, ⟨x, hx, rfl⟩, _⟩
          exact ⟨x, C.partition_subset i hx, rfl⟩ }
  have hsub' : ∀ i : P'.index, P'.piece i ⊆ A.graphSet.carrier := fun i q hq => by
    change q ∈ A.graphCarrier
    rw [hG]
    rcases hq with ⟨x, hx, rfl⟩
    exact ⟨x, C.partition_subset i hx, rfl⟩
  have hdef : defClass A = K0.push A.graphProj 1 := by
    unfold defClass
    rw [show K0.phased A.graphSet A.graphPhase A.graphPhase_zero = 1 from K0.phased_zero A.graphSet]
  rw [hdef, K0.consClass, K0.one_eq_partition P' hsub', K0.one_eq_partition C.partition C.partition_subset,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K0.push_cls, K0.push_cls]
  let f1 : reducedLocallyClosedScheme (P'.piece i) (P'.locallyClosed i) ⟶ Aff k (0 + m + 1) :=
    reducedLocallyClosedInclusion (P'.piece i) (P'.locallyClosed i)
  let f2 : reducedLocallyClosedScheme (P.piece i) (P.locallyClosed i) ⟶ Aff k (0 + m + 1) :=
    reducedLocallyClosedInclusion (P.piece i) (P.locallyClosed i) ≫ zeroSection k m
  have hrange : Set.range f1 = Set.range f2 := by
    rw [reducedLocallyClosedInclusion_range]
    change zeroSection k m '' P.piece i =
      Set.range (reducedLocallyClosedInclusion (P.piece i) (P.locallyClosed i) ≫ zeroSection k m)
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, reducedLocallyClosedInclusion_range]
  let eiso := reducedImmersionIso f1 f2 hrange
  apply K0.cls_iso
  refine RelVar.Iso.mk eiso ?_ ?_
  · have : IsIso (affStr k (ConsSet.pt k).dim) := inferInstanceAs (IsIso (affStr k 0))
    apply (cancel_mono (affStr k (ConsSet.pt k).dim)).mp
    change (eiso.hom ≫ (reducedLocallyClosedInclusion (P.piece i) (P.locallyClosed i) ≫ C.toPt.hom)) ≫
        affStr k (ConsSet.pt k).dim =
      (reducedLocallyClosedInclusion (P'.piece i) (P'.locallyClosed i) ≫ A.graphProj.hom) ≫
        affStr k (ConsSet.pt k).dim
    rw [Category.assoc, Category.assoc, Category.assoc, C.toPt.over, A.graphProj.over,
      ← zeroSection_over k m, ← Category.assoc (reducedLocallyClosedInclusion (P.piece i) _),
      ← Category.assoc eiso.hom]
    change (eiso.hom ≫ f2) ≫ affStr k (0 + m + 1) = f1 ≫ affStr k (0 + m + 1)
    rw [reducedImmersionIso_fac]
  · change (eiso.hom.appTop).hom
        (0 : Γ(reducedLocallyClosedScheme (P.piece i) (P.locallyClosed i), ⊤)) = 0
    exact map_zero _

end PtDefOver

end SpecializingHK.PaperIII.Section4
