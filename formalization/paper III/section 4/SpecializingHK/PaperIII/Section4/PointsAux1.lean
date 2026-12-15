import SpecializingHK.PaperIII.Section4.Comparison
import SpecializingHK.PaperIII.Section4.DefRing

/-!
# Paper III, Section 4: auxiliary constructions for `K0.pts` (part 1)

This file provides the model-theoretic and affine-geometric foundations for `Section4.Points`:

* Definability of polynomial phase graphs (`consPoints_phase_definable`), constructible definable
  objects (`consDefObj`), and finite-partition additivity in `DefRing` (`defRing_cls_partition`).
* Constructibility of locally closed subsets and immersion ranges in `𝔸^n_F`.
* `N`-points of schemes over `F` (`SchemePoint`), evaluation of global sections (`evalGlobal`),
  and the identification of `N`-points of `𝔸^n_F` and of immersed reduced subschemes
  (`affPointEquiv`, `immersionPointEquiv`).
* Morphisms into `𝔸^n_F` from coordinate functions (`affHomOfCoords`, `affHom_ext`), pairing of
  immersions (`affPair`), the comparison isomorphism between two affine embeddings of the same
  reduced scheme (`consDefObj_iso_of_immersions`), and the isomorphism
  `(𝔸^n_F ×_F 𝔸^1_F)_red ≅ 𝔸^{n+1}_F` (`affProdLineIsoRed`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology FirstOrder FirstOrder.Language
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
attribute [local instance] reducedPullback_isReduced schemeReductionMap_isClosedImmersion

/-! ### Definable sets, polynomial phases, and finite partitions in `DefRing` -/

section DefHelpers

private theorem append_eq_iff_aux {M : Type} {m n : ℕ} {v : Fin (m + n) → M}
    {a : Fin m → M} {b : Fin n → M} :
    v = Fin.append a b ↔ v ∘ Fin.castAdd n = a ∧ v ∘ Fin.natAdd m = b := by
  constructor
  · rintro rfl
    exact ⟨by funext i; simp, by funext i; simp⟩
  · rintro ⟨ha, hb⟩
    rw [← ha, ← hb]
    exact Fin.append_castAdd_natAdd.symm

variable {F N : Type} [Field F] [Field N] [Algebra F N] {e : Bool}

/-- The graph of a polynomial phase over the `N`-points of a constructible set is `F`-definable. -/
theorem consPoints_phase_definable {n : ℕ} (Z : Set (Aff F n)) (hZ : IsConstructible Z)
    (φ : MvPolynomial (Fin n) F) :
    FDef F N {v : Fin (n + 1) → N |
      Fin.init v ∈ {u | tuplePoint (k := F) u ∈ Z} ∧
        v (Fin.last n) = MvPolynomial.aeval (Fin.init v) φ} := by
  have h1 : FDef F N {v : Fin (n + 1) → N | Fin.init v ∈ {u | tuplePoint (k := F) u ∈ Z}} :=
    Set.Definable.preimage_comp Fin.castSucc (constructible_kdef (k := F) (𝕂 := N) Z hZ)
  have h2 : FDef F N {v : Fin (n + 1) → N |
      MvPolynomial.aeval v (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc φ) = 0} :=
    polynomial_zeroSet_kdef (k := F) (𝕂 := N)
      (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc φ)
  unfold FDef at h1 h2 ⊢
  convert h1.inter h2 using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, map_sub, MvPolynomial.aeval_X,
    MvPolynomial.aeval_rename, sub_eq_zero]
  rfl

/-- Auxiliary version of `consPoints`: the `N`-points of a constructible subset `Z ⊆ 𝔸^n_F`
equipped with a polynomial phase `φ`. -/
def consDefObj {n : ℕ} (Z : Set (Aff F n)) (hZ : IsConstructible Z) (φ : MvPolynomial (Fin n) F)
    (hφ : e = false → φ = 0) : DefObj F N e where
  n := n
  carrier := {v | tuplePoint (k := F) v ∈ Z}
  definable := constructible_kdef (k := F) (𝕂 := N) Z hZ
  phase := fun v => MvPolynomial.aeval v φ
  phase_definable := consPoints_phase_definable Z hZ φ
  phase_zero := fun h v _ => by simp [hφ h]

private theorem fDef_coord_eq_aux {ι : Type} (i j : ι) :
    FDef F N {v : ι → N | v i = v j} :=
  Set.DefinableFun.ofPred_eq (Set.DefinableFun.proj Language.ring)
    (Set.DefinableFun.proj Language.ring)

private theorem fDef_coords_eq_aux {ι κ : Type} [Finite ι] (src dst : ι → κ) :
    FDef F N {v : κ → N | v ∘ src = v ∘ dst} := by
  unfold FDef
  convert Set.definable_iInter_of_finite (fun i => fDef_coord_eq_aux (F := F) (N := N)
    (src i) (dst i)) using 1
  ext v
  simp [funext_iff]

private theorem fDef_coord_const_aux {ι : Type} (i : ι) {c : N}
    (hc : c ∈ Set.range (algebraMap F N)) :
    FDef F N {v : ι → N | v i = c} :=
  Set.DefinableFun.ofPred_eq_const (Set.DefinableFun.proj Language.ring) hc

/-- Two `DefObj`s of equal dimension with the same carrier and agreeing phases on that carrier are
isomorphic. -/
def defObj_isoOfEq {A B : DefObj F N e} (hn : A.n = B.n)
    (hc : ∀ v : Fin A.n → N, v ∈ A.carrier ↔ (v ∘ Fin.cast hn.symm) ∈ B.carrier)
    (hp : ∀ v ∈ A.carrier, B.phase (v ∘ Fin.cast hn.symm) = A.phase v) :
    DefObj.Iso A B := by
  cases A with | mk nA cA dA pA pdA pzA =>
  cases B with | mk nB cB dB pB pdB pzB =>
  dsimp only at hn
  subst hn
  have hcast : (Fin.cast (rfl : nA = nA) : Fin nA → Fin nA) = id := by funext i; rfl
  have hc' : ∀ v, v ∈ cA ↔ v ∈ cB := fun v => by simpa [hcast] using hc v
  let eqv : cA ≃ cB :=
    { toFun := fun a => ⟨a.1, (hc' a.1).mp a.2⟩
      invFun := fun b => ⟨b.1, (hc' b.1).mpr b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine
    { toEquiv := eqv
      graph_definable := ?_
      phase := fun a => by simpa [eqv, hcast] using hp a.1 a.2 }
  have h1 : FDef F N {w : Fin (nA + nA) → N | w ∘ Fin.castAdd nA ∈ cA} :=
    Set.Definable.preimage_comp (Fin.castAdd nA) dA
  have h2 : FDef F N {w : Fin (nA + nA) → N | w ∘ Fin.natAdd nA = w ∘ Fin.castAdd nA} :=
    fDef_coords_eq_aux (Fin.natAdd nA) (Fin.castAdd nA)
  unfold FDef at h1 h2 ⊢
  convert h1.inter h2 using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, append_eq_iff_aux]
  constructor
  · rintro ⟨a, ha, hb⟩
    exact ⟨ha ▸ a.2, hb.trans ha.symm⟩
  · rintro ⟨ha, hb⟩
    exact ⟨⟨w ∘ Fin.castAdd nA, ha⟩, rfl, hb⟩

/-- A `DefObj` with empty carrier represents `0` in `DefRing`. -/
theorem defRing_cls_of_isEmpty (A : DefObj F N e) (hA : A.carrier = ∅) :
    DefRing.cls A = 0 := by
  have hEA : IsEmpty A.carrier := ⟨fun a => by rw [hA] at a; exact a.2⟩
  have hE0 : IsEmpty (DefObj.empty (F := F) (𝕂 := N) (e := e)).carrier := ⟨fun a => a.2⟩
  let eqv : A.carrier ≃ (DefObj.empty (F := F) (𝕂 := N) (e := e)).carrier :=
    Equiv.equivOfIsEmpty _ _
  have hiso : DefObj.Iso A DefObj.empty :=
    { toEquiv := eqv
      graph_definable := by
        unfold FDef
        convert Set.definable_empty using 1
        ext w
        simp [IsEmpty.exists_iff]
      phase := fun a => isEmptyElim a }
  exact (DefRing.cls_iso hiso).trans DefRing.cls_empty

/-- Restrict a `DefObj` to an `F`-definable subset of its carrier. -/
def DefObj.restrict (A : DefObj F N e) (S : Set (Fin A.n → N))
    (hS : FDef F N S) (hsub : S ⊆ A.carrier) : DefObj F N e where
  n := A.n
  carrier := S
  definable := hS
  phase := A.phase
  phase_definable := by
    have h1 : FDef F N {v : Fin (A.n + 1) → N | Fin.init v ∈ S} :=
      Set.Definable.preimage_comp Fin.castSucc hS
    have h2 := A.phase_definable
    unfold FDef at h1 h2 ⊢
    convert h1.inter h2 using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨hs, hp⟩ => ⟨hs, hsub hs, hp⟩, fun ⟨hs, _, hp⟩ => ⟨hs, hp⟩⟩
  phase_zero := fun he v hv => A.phase_zero he v (hsub hv)

private theorem defObj_add_sameDim_carrier {n : ℕ} (A B : DefObj F N e)
    (hA : A.n = n) (hB : B.n = n) :
    ∀ v : Fin (max A.n B.n + 1) → N,
      v ∈ (A.add B).carrier ↔
        (Fin.init v ∘ Fin.cast (by rw [hA, hB, max_self]) ∈ A.carrier ∧
            v (Fin.last (max A.n B.n)) = 0) ∨
        (Fin.init v ∘ Fin.cast (by rw [hA, hB, max_self]) ∈ B.carrier ∧
            v (Fin.last (max A.n B.n)) = 1) := by
  cases A with | mk nA cA dA pA pdA pzA =>
  cases B with | mk nB cB dB pB pdB pzB =>
  dsimp only at hA hB
  subst hA hB
  intro v
  change v ∈ _ ∪ _ ↔ _
  simp only [Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · refine Or.inl ⟨?_, ?_⟩
      · convert ha using 1
        funext i
        simp [Fin.init, i.isLt]
      · simp
    · refine Or.inr ⟨?_, ?_⟩
      · convert hb using 1
        funext i
        simp [Fin.init, i.isLt]
      · simp
  · rintro (⟨ha, h0⟩ | ⟨hb, h1⟩)
    · refine Or.inl ⟨Fin.init v ∘ Fin.cast (max_self nB).symm, ha, ?_⟩
      funext i
      induction i using Fin.lastCases with
      | last => simpa using h0.symm
      | cast j =>
        have hj : (j : ℕ) < nB := by simpa [max_self] using j.isLt
        simp [Fin.init, hj]
    · refine Or.inr ⟨Fin.init v ∘ Fin.cast (max_self nB).symm, hb, ?_⟩
      funext i
      induction i using Fin.lastCases with
      | last => simpa using h1.symm
      | cast j =>
        have hj : (j : ℕ) < nB := by simpa [max_self] using j.isLt
        simp [Fin.init, hj]

private theorem defObj_add_sameDim_phase_zero (A B : DefObj F N e) (hAB : B.n = A.n)
    (a : Fin A.n → N) :
    (A.add B).phase (Fin.snoc (a ∘ Fin.cast (by rw [hAB, max_self])) 0) = A.phase a := by
  classical
  cases A with | mk nA cA dA pA pdA pzA =>
  cases B with | mk nB cB dB pB pdB pzB =>
  dsimp only at hAB
  subst hAB
  change (if _ = 0 then _ else _) = _
  simp only [Fin.snoc_last, ite_true]
  congr 1
  funext i
  change Fin.snoc (α := fun _ => N) (a ∘ Fin.cast (max_self nB)) 0
    ((Fin.castLE (le_max_left nB nB) i).castSucc) = a i
  rw [Fin.snoc_castSucc]
  simp

private theorem defObj_add_sameDim_phase_one (A B : DefObj F N e) (hAB : B.n = A.n)
    (b : Fin B.n → N) :
    (A.add B).phase (Fin.snoc (b ∘ Fin.cast (by rw [hAB, max_self])) 1) = B.phase b := by
  classical
  cases A with | mk nA cA dA pA pdA pzA =>
  cases B with | mk nB cB dB pB pdB pzB =>
  dsimp only at hAB
  subst hAB
  change (if _ = 0 then _ else _) = _
  simp only [Fin.snoc_last, one_ne_zero, ite_false]
  congr 1
  funext i
  change Fin.snoc (α := fun _ => N) (b ∘ Fin.cast (max_self nB)) 1
    ((Fin.castLE (le_max_right nB nB) i).castSucc) = b i
  rw [Fin.snoc_castSucc]
  simp

/-- Binary splitting of a `DefObj` along two disjoint `F`-definable subsets covering its carrier. -/
theorem defRing_cls_binary_split (A : DefObj F N e) (S₁ S₂ : Set (Fin A.n → N))
    (hS₁ : FDef F N S₁) (hS₂ : FDef F N S₂) (hdisj : Disjoint S₁ S₂)
    (hcov : S₁ ∪ S₂ = A.carrier) :
    DefRing.cls A =
      DefRing.cls (A.restrict S₁ hS₁ (hcov ▸ Set.subset_union_left)) +
      DefRing.cls (A.restrict S₂ hS₂ (hcov ▸ Set.subset_union_right)) := by
  classical
  let B₁ := A.restrict S₁ hS₁ (hcov ▸ Set.subset_union_left)
  let B₂ := A.restrict S₂ hS₂ (hcov ▸ Set.subset_union_right)
  have hmem := defObj_add_sameDim_carrier B₁ B₂ rfl rfl
  have hmax : max B₁.n B₂.n = A.n := max_self A.n
  let toF : A.carrier → (B₁.add B₂).carrier := fun a =>
    if ha : a.1 ∈ S₁ then
      ⟨Fin.snoc (α := fun _ => N) (a.1 ∘ Fin.cast hmax) 0,
        (hmem _).mpr (Or.inl ⟨by
          have heq : Fin.init (Fin.snoc (α := fun _ => N) (a.1 ∘ Fin.cast hmax) 0) ∘
              Fin.cast hmax.symm = a.1 := by
            funext i; simp
          change Fin.init (Fin.snoc (α := fun _ => N) (a.1 ∘ Fin.cast hmax) 0) ∘ Fin.cast _ ∈ S₁
          rwa [heq], by simp⟩)⟩
    else
      ⟨Fin.snoc (α := fun _ => N) (a.1 ∘ Fin.cast hmax) 1,
        (hmem _).mpr (Or.inr ⟨by
          have ha2 : a.1 ∈ S₂ := by
            have haU : a.1 ∈ S₁ ∪ S₂ := hcov.symm ▸ a.2
            exact haU.resolve_left ha
          have heq : Fin.init (Fin.snoc (α := fun _ => N) (a.1 ∘ Fin.cast hmax) 1) ∘
              Fin.cast hmax.symm = a.1 := by
            funext i; simp
          change Fin.init (Fin.snoc (α := fun _ => N) (a.1 ∘ Fin.cast hmax) 1) ∘ Fin.cast _ ∈ S₂
          rwa [heq], by simp⟩)⟩
  let invF : (B₁.add B₂).carrier → A.carrier := fun v =>
    ⟨Fin.init v.1 ∘ Fin.cast hmax.symm, by
      rcases (hmem v.1).mp v.2 with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact (hcov ▸ Set.subset_union_left) h1
      · exact (hcov ▸ Set.subset_union_right) h2⟩
  let eqv : A.carrier ≃ (B₁.add B₂).carrier :=
    { toFun := toF
      invFun := invF
      left_inv := fun a => by
        apply Subtype.ext
        by_cases ha : a.1 ∈ S₁ <;> (funext i; simp [toF, invF, ha])
      right_inv := fun v => by
        apply Subtype.ext
        rcases (hmem v.1).mp v.2 with ⟨h1, h0⟩ | ⟨h2, h1⟩
        · have hmem1 : (invF v).1 ∈ S₁ := h1
          funext i
          induction i using Fin.lastCases with
          | last => simp [toF, invF, hmem1, h0]
          | cast j => simp [toF, invF, hmem1, Fin.init]
        · have hnot1 : (invF v).1 ∉ S₁ := Set.disjoint_right.mp hdisj h2
          funext i
          induction i using Fin.lastCases with
          | last => simp [toF, invF, hnot1, h1]
          | cast j => simp [toF, invF, hnot1, Fin.init] }
  have hiso : DefObj.Iso A (B₁.add B₂) := by
    refine
      { toEquiv := eqv
        graph_definable := ?_
        phase := ?_ }
    · let src : Fin A.n → Fin (A.n + (max B₁.n B₂.n + 1)) := Fin.castAdd _
      let dstInit : Fin A.n → Fin (A.n + (max B₁.n B₂.n + 1)) :=
        fun i => Fin.natAdd A.n (Fin.cast hmax.symm i).castSucc
      let dstLast : Fin (A.n + (max B₁.n B₂.n + 1)) := Fin.natAdd A.n (Fin.last (max B₁.n B₂.n))
      have h1 : FDef F N {w : Fin (A.n + (max B₁.n B₂.n + 1)) → N |
          w ∘ src ∈ S₁ ∧ w ∘ dstInit = w ∘ src ∧ w dstLast = 0} :=
        (Set.Definable.preimage_comp src hS₁).inter
          ((fDef_coords_eq_aux dstInit src).inter
            (fDef_coord_const_aux dstLast ⟨0, map_zero _⟩))
      have h2 : FDef F N {w : Fin (A.n + (max B₁.n B₂.n + 1)) → N |
          w ∘ src ∈ S₂ ∧ w ∘ dstInit = w ∘ src ∧ w dstLast = 1} :=
        (Set.Definable.preimage_comp src hS₂).inter
          ((fDef_coords_eq_aux dstInit src).inter
            (fDef_coord_const_aux dstLast ⟨1, map_one _⟩))
      change FDef F N {w : Fin (A.n + (max B₁.n B₂.n + 1)) → N |
        ∃ a : A.carrier, w = Fin.append a.1 (eqv a).1}
      unfold FDef at h1 h2 ⊢
      convert h1.union h2 using 1
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_union, append_eq_iff_aux]
      constructor
      · rintro ⟨a, ha, hb⟩
        by_cases ha1 : a.1 ∈ S₁
        · refine Or.inl ⟨ha ▸ ha1, ?_, ?_⟩
          · funext i
            have hbi := congrFun hb (Fin.cast hmax.symm i).castSucc
            have hai := congrFun ha i
            change w (dstInit i) = w (src i)
            have hbi' : w (dstInit i) = a.1 i := by simpa [dstInit, eqv, toF, ha1] using hbi
            exact hbi'.trans hai.symm
          · have hbl := congrFun hb (Fin.last (max B₁.n B₂.n))
            simpa [dstLast, eqv, toF, ha1] using hbl
        · have ha2 : a.1 ∈ S₂ := (hcov.symm ▸ a.2 : a.1 ∈ S₁ ∪ S₂).resolve_left ha1
          refine Or.inr ⟨ha ▸ ha2, ?_, ?_⟩
          · funext i
            have hbi := congrFun hb (Fin.cast hmax.symm i).castSucc
            have hai := congrFun ha i
            change w (dstInit i) = w (src i)
            have hbi' : w (dstInit i) = a.1 i := by simpa [dstInit, eqv, toF, ha1] using hbi
            exact hbi'.trans hai.symm
          · have hbl := congrFun hb (Fin.last (max B₁.n B₂.n))
            simpa [dstLast, eqv, toF, ha1] using hbl
      · rintro (⟨hs1, hinit, hlast⟩ | ⟨hs2, hinit, hlast⟩)
        · refine ⟨⟨w ∘ src, (hcov ▸ Set.subset_union_left) hs1⟩, rfl, ?_⟩
          funext j
          induction j using Fin.lastCases with
          | last => simpa [dstLast, eqv, toF, hs1] using hlast
          | cast i =>
            have hi := congrFun hinit (Fin.cast hmax i)
            simpa [dstInit, src, eqv, toF, hs1] using hi
        · have hns1 : w ∘ src ∉ S₁ := Set.disjoint_right.mp hdisj hs2
          refine ⟨⟨w ∘ src, (hcov ▸ Set.subset_union_right) hs2⟩, rfl, ?_⟩
          funext j
          induction j using Fin.lastCases with
          | last => simpa [dstLast, eqv, toF, hns1] using hlast
          | cast i =>
            have hi := congrFun hinit (Fin.cast hmax i)
            simpa [dstInit, src, eqv, toF, hns1] using hi
    · intro a
      by_cases ha1 : a.1 ∈ S₁
      · change (B₁.add B₂).phase (toF a).1 = A.phase a.1
        simp only [toF, ha1, dite_true]
        exact defObj_add_sameDim_phase_zero B₁ B₂ rfl a.1
      · change (B₁.add B₂).phase (toF a).1 = A.phase a.1
        simp only [toF, ha1, dite_false]
        exact defObj_add_sameDim_phase_one B₁ B₂ rfl a.1
  exact (DefRing.cls_iso hiso).trans (DefRing.cls_add B₁ B₂)

/-- **Finite-partition additivity in `DefRing`.** If the carrier of a `DefObj` is partitioned into
finitely many `F`-definable subsets, its class is the sum of the classes of the restrictions. -/
theorem defRing_cls_partition (A : DefObj F N e) {I : Type} [Fintype I]
    (S : I → Set (Fin A.n → N)) (hS : ∀ i, FDef F N (S i))
    (hsub : ∀ i, S i ⊆ A.carrier)
    (hpart : ∀ v, v ∈ A.carrier ↔ ∃! i, v ∈ S i) :
    DefRing.cls A = ∑ i : I, DefRing.cls (A.restrict (S i) (hS i) (hsub i)) := by
  classical
  have hdisj : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hne
    refine Set.disjoint_left.mpr fun v hvi hvj => ?_
    obtain ⟨k, _, huniq⟩ := (hpart v).mp (hsub i hvi)
    exact hne ((huniq i hvi).trans (huniq j hvj).symm)
  have hfin : ∀ s : Finset I,
      DefRing.cls (A.restrict (⋃ i ∈ s, S i)
        (by
          unfold FDef
          have h := Set.definable_iUnion_of_finite (fun i : ↥s => hS i.1)
          convert h using 1
          ext v; simp)
        (by intro v hv; simp only [Set.mem_iUnion] at hv; rcases hv with ⟨i, _, hvi⟩; exact hsub i hvi)) =
        ∑ i ∈ s, DefRing.cls (A.restrict (S i) (hS i) (hsub i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      apply defRing_cls_of_isEmpty
      change (⋃ i ∈ (∅ : Finset I), S i) = ∅
      simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hU : FDef F N (⋃ i ∈ s, S i) := by
        unfold FDef
        have h := Set.definable_iUnion_of_finite (fun i : ↥s => hS i.1)
        convert h using 1
        ext v; simp
      have hcov : S a ∪ (⋃ i ∈ s, S i) = ⋃ i ∈ insert a s, S i := by
        ext v; simp
      have hda : Disjoint (S a) (⋃ i ∈ s, S i) := by
        refine Set.disjoint_left.mpr fun v hva hvs => ?_
        simp only [Set.mem_iUnion] at hvs
        rcases hvs with ⟨i, his, hvi⟩
        have hne : a ≠ i := fun h => by subst h; exact ha his
        exact Set.disjoint_left.mp (hdisj hne) hva hvi
      have hsplit := defRing_cls_binary_split
        (A.restrict (⋃ i ∈ insert a s, S i)
          (by
            unfold FDef
            have h := Set.definable_iUnion_of_finite (fun i : ↥(insert a s) => hS i.1)
            convert h using 1
            ext v; simp)
          (by intro v hv; simp only [Set.mem_iUnion] at hv; rcases hv with ⟨i, _, hvi⟩; exact hsub i hvi))
        (S a) (⋃ i ∈ s, S i) (hS a) hU hda hcov
      rw [hsplit, ← ih]
      rfl
  have huniv : (⋃ i ∈ (Finset.univ : Finset I), S i) = A.carrier := by
    ext v
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => hsub i hi, fun hv => let ⟨i, hi, _⟩ := (hpart v).mp hv; ⟨i, hi⟩⟩
  have htop : DefRing.cls A = DefRing.cls (A.restrict (⋃ i ∈ (Finset.univ : Finset I), S i)
      (by
        unfold FDef
        have h := Set.definable_iUnion_of_finite (fun i : ↥(Finset.univ : Finset I) => hS i.1)
        convert h using 1
        ext v; simp)
      (by rw [huniv])) := by
    apply DefRing.cls_iso
    exact defObj_isoOfEq rfl (fun v => by
      change v ∈ A.carrier ↔ v ∘ Fin.cast rfl ∈ ⋃ i ∈ (Finset.univ : Finset I), S i
      rw [huniv]
      rfl) (fun _ _ => rfl)
  rw [htop, hfin Finset.univ]

end DefHelpers

/-! ### Constructibility of locally closed sets and immersion images in affine spaces -/

section Constructibility

variable {F : Type} [Field F]

/-- Every locally closed subset of `𝔸^n_F` is constructible. -/
theorem isConstructible_of_isLocallyClosed_aff {n : ℕ} {S : Set (Aff F n)}
    (hS : IsLocallyClosed S) : IsConstructible S := by
  have : TopologicalSpace.NoetherianSpace (Aff F n) := aff_noetherianSpace F n
  have hUc : IsConstructible (coborder S) :=
    IsRetrocompact.isConstructible hS.isOpen_coborder
      (fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _)
  have hZc : IsConstructible (closure S) :=
    isConstructible_compl.mp
      (IsRetrocompact.isConstructible isClosed_closure.isOpen_compl
        (fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _))
  rw [← coborder_inter_closure (s := S)]
  exact hUc.inter hZc

/-- The image of any immersion into `𝔸^n_F` is constructible. -/
theorem isConstructible_range_aff {X : Scheme.{0}} {n : ℕ} (f : X ⟶ Aff F n) [IsImmersion f] :
    IsConstructible (Set.range f) :=
  isConstructible_of_isLocallyClosed_aff f.isLocallyClosed_range

end Constructibility

/-! ### `N`-points of schemes over `F`, global evaluation, and affine spaces -/

section SchemePoints

variable {F N : Type} [Field F] [Field N] [Algebra F N]

/-- An `N`-point of a scheme `X` over `Spec F`: a morphism `Spec N ⟶ X` over `Spec F`. -/
structure SchemePoint (X : Scheme.{0}) (str : X ⟶ Spec (CommRingCat.of F)) (N : Type) [Field N]
    [Algebra F N] where
  /-- the underlying morphism `Spec N ⟶ X` -/
  hom : Spec (CommRingCat.of N) ⟶ X
  /-- compatibility with the structure morphism -/
  str_eq : hom ≫ str = Spec.map (CommRingCat.ofHom (algebraMap F N))

/-- Two `N`-points of `X` over `Spec F` are equal iff their underlying morphisms agree. -/
@[ext]
theorem SchemePoint.ext {X : Scheme.{0}} {str : X ⟶ Spec (CommRingCat.of F)}
    {s t : SchemePoint X str N} (h : s.hom = t.hom) : s = t := by
  cases s; cases t; congr

/-- Evaluation of a global section on `X` at a morphism `Spec N ⟶ X`. -/
def evalGlobal {X : Scheme.{0}} (s : Spec (CommRingCat.of N) ⟶ X) (g : Γ(X, ⊤)) : N :=
  (Scheme.ΓSpecIso (CommRingCat.of N)).hom.hom ((s.appTop).hom g)

/-- Functoriality of global evaluation under scheme morphisms. -/
theorem evalGlobal_comp {X Y : Scheme.{0}} (s : Spec (CommRingCat.of N) ⟶ X)
    (f : X ⟶ Y) (g : Γ(Y, ⊤)) :
    evalGlobal (s ≫ f) g = evalGlobal s ((f.appTop).hom g) := by
  simp only [evalGlobal, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]

/-- Global evaluation is additive. -/
theorem evalGlobal_add {X : Scheme.{0}} (s : Spec (CommRingCat.of N) ⟶ X) (g₁ g₂ : Γ(X, ⊤)) :
    evalGlobal s (g₁ + g₂) = evalGlobal s g₁ + evalGlobal s g₂ := by
  simp only [evalGlobal, map_add]

/-- Global evaluation sends `0` to `0`. -/
theorem evalGlobal_zero {X : Scheme.{0}} (s : Spec (CommRingCat.of N) ⟶ X) :
    evalGlobal s 0 = 0 := by
  simp only [evalGlobal, map_zero]

/-- `Spec N` is reduced since `N` is a field. -/
theorem specField_isReduced (N : Type) [Field N] :
    AlgebraicGeometry.IsReduced (Spec (CommRingCat.of N)) := by
  have : _root_.IsReduced (CommRingCat.of N) := inferInstanceAs (_root_.IsReduced N)
  infer_instance

/-- The unique point of `Spec N` for a field `N`. -/
def specFieldPt (N : Type) [Field N] : Spec (CommRingCat.of N) :=
  (⊥ : PrimeSpectrum N)

/-- The range of any morphism `Spec N ⟶ X` is the singleton `{s (specFieldPt N)}`. -/
theorem specField_range_eq_singleton {X : Scheme.{0}} (s : Spec (CommRingCat.of N) ⟶ X) :
    Set.range s = {s (specFieldPt N)} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    have hp : p = specFieldPt N := Subsingleton.elim (α := PrimeSpectrum N) p (specFieldPt N)
    rw [hp]
    rfl
  · rintro rfl
    exact ⟨specFieldPt N, rfl⟩

/-- Naturality of `polyPhase` under `Spec.map`. -/
theorem specMap_appTop_polyPhase {n m : ℕ} (f : MvPolynomial (Fin m) F →+* MvPolynomial (Fin n) F)
    (p : MvPolynomial (Fin m) F) :
    ((Spec.map (CommRingCat.ofHom f)).appTop).hom (polyPhase p) = polyPhase (f p) := by
  unfold polyPhase
  have h := congrArg (fun g => g.hom p)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f))
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] using h.symm

/-- The `N`-point of `𝔸^n_F` corresponding to a tuple `v : Fin n → N`. -/
def affPoint {n : ℕ} (v : Fin n → N) : SchemePoint (Aff F n) (affStr F n) N where
  hom := Spec.map (CommRingCat.ofHom (MvPolynomial.aeval v : MvPolynomial (Fin n) F →ₐ[F] N).toRingHom)
  str_eq := by
    rw [affStr, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    ext c
    simp

/-- Evaluation of a polynomial phase at `affPoint v` is `MvPolynomial.aeval v`. -/
theorem evalGlobal_affPoint_polyPhase {n : ℕ} (v : Fin n → N) (φ : MvPolynomial (Fin n) F) :
    evalGlobal (affPoint (F := F) v).hom (polyPhase φ) = MvPolynomial.aeval v φ := by
  unfold evalGlobal affPoint polyPhase
  have h := congrArg (fun g => g.hom φ)
    (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (MvPolynomial.aeval v : MvPolynomial (Fin n) F →ₐ[F] N).toRingHom))
  have h' : ((Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval v : MvPolynomial (Fin n) F →ₐ[F] N).toRingHom)).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv.hom φ) =
      (Scheme.ΓSpecIso (CommRingCat.of N)).inv.hom (MvPolynomial.aeval v φ) := by
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h.symm
  rw [h']
  exact congrArg (fun g : CommRingCat.of N ⟶ CommRingCat.of N => g.hom (MvPolynomial.aeval v φ))
    (Scheme.ΓSpecIso (CommRingCat.of N)).inv_hom_id

/-- Evaluation of `lineCoord` at an `N`-point of `𝔸^1_F`. -/
theorem evalGlobal_affPoint_lineCoord (t : Fin 1 → N) :
    evalGlobal (affPoint (F := F) t).hom lineCoord = t 0 := by
  change evalGlobal (affPoint (F := F) t).hom (polyPhase (MvPolynomial.X 0)) = t 0
  rw [evalGlobal_affPoint_polyPhase, MvPolynomial.aeval_X]

/-- The image of the unique point of `Spec N` under `affPoint v` is `tuplePoint v`. -/
theorem affPoint_apply_pt {n : ℕ} (v : Fin n → N) :
    (affPoint (F := F) v).hom (specFieldPt N) = tuplePoint (k := F) v := by
  apply PrimeSpectrum.ext
  change Ideal.comap (MvPolynomial.aeval v : MvPolynomial (Fin n) F →ₐ[F] N).toRingHom ⊥ =
    RingHom.ker (MvPolynomial.aeval v : MvPolynomial (Fin n) F →ₐ[F] N).toRingHom
  rfl

/-- Extract the coordinate tuple `Fin n → N` from an `N`-point of `𝔸^n_F`. -/
def affCoord {n : ℕ} (s : SchemePoint (Aff F n) (affStr F n) N) : Fin n → N :=
  fun i => evalGlobal s.hom (polyPhase (MvPolynomial.X i))

/-- Bijection between `N^n` and the `N`-points of `𝔸^n_F`. -/
def affPointEquiv {n : ℕ} : (Fin n → N) ≃ SchemePoint (Aff F n) (affStr F n) N where
  toFun := affPoint
  invFun := affCoord
  left_inv v := by
    funext i
    simp only [affCoord, evalGlobal_affPoint_polyPhase, MvPolynomial.aeval_X]
  right_inv s := by
    apply SchemePoint.ext
    have hpre : s.hom = Spec.map (Spec.preimage s.hom) := (Spec.map_preimage s.hom).symm
    have hcomm : (Spec.preimage s.hom).hom.comp (algebraMap F (MvPolynomial (Fin n) F)) =
        algebraMap F N := by
      have hs := s.str_eq
      dsimp only [affStr] at hs
      rw [hpre, ← Spec.map_comp] at hs
      have hring := Spec.map_injective hs
      exact congrArg CommRingCat.Hom.hom hring
    have hval (i : Fin n) : (Spec.preimage s.hom).hom (MvPolynomial.X i) = affCoord s i := by
      unfold affCoord evalGlobal polyPhase
      conv_rhs => rw [hpre]
      have h := congrArg (fun g => g.hom (MvPolynomial.X i))
        (Scheme.ΓSpecIso_inv_naturality (Spec.preimage s.hom))
      have h' : ((Spec.map (Spec.preimage s.hom)).appTop).hom
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv.hom (MvPolynomial.X i)) =
          (Scheme.ΓSpecIso (CommRingCat.of N)).inv.hom ((Spec.preimage s.hom).hom (MvPolynomial.X i)) := by
        simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h.symm
      rw [h']
      exact (congrArg
        (fun g : CommRingCat.of N ⟶ CommRingCat.of N => g.hom ((Spec.preimage s.hom).hom (MvPolynomial.X i)))
        (Scheme.ΓSpecIso (CommRingCat.of N)).inv_hom_id).symm
    have hring : Spec.preimage s.hom =
        CommRingCat.ofHom (MvPolynomial.aeval (affCoord s) : MvPolynomial (Fin n) F →ₐ[F] N).toRingHom := by
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro c
        have hc := RingHom.congr_fun hcomm c
        simpa [MvPolynomial.algebraMap_eq] using hc
      · intro i
        simpa using hval i
    rw [hpre, hring]
    rfl

/-- An immersion `f : R ⟶ 𝔸^n_F` from a reduced scheme over `F` identifies `R(N)` with
`{v : Fin n → N | tuplePoint v ∈ Set.range f}`. -/
def immersionPointEquiv {R : Scheme.{0}} [AlgebraicGeometry.IsReduced R]
    {str : R ⟶ Spec (CommRingCat.of F)} {n : ℕ}
    (f : R ⟶ Aff F n) [IsImmersion f] (hf : f ≫ affStr F n = str) :
    SchemePoint R str N ≃ {v : Fin n → N | tuplePoint (k := F) v ∈ Set.range f} := by
  haveI : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of N)) := specField_isReduced N
  exact
    { toFun := fun r =>
        ⟨affCoord ⟨r.hom ≫ f, by rw [Category.assoc, hf, r.str_eq]⟩, by
          have hrf : (affPoint (F := F) (affCoord ⟨r.hom ≫ f, by rw [Category.assoc, hf, r.str_eq]⟩)).hom =
              r.hom ≫ f :=
            congrArg SchemePoint.hom
              (affPointEquiv.right_inv ⟨r.hom ≫ f, by rw [Category.assoc, hf, r.str_eq]⟩)
          change tuplePoint (k := F) _ ∈ Set.range f
          rw [← affPoint_apply_pt, hrf]
          exact ⟨r.hom (specFieldPt N), rfl⟩⟩
      invFun := fun v =>
        ⟨reducedImmersionLift f (affPoint v.1).hom (by
            rw [specField_range_eq_singleton, affPoint_apply_pt]
            exact Set.singleton_subset_iff.mpr v.2),
          by
            rw [← hf, ← Category.assoc, reducedImmersionLift_fac]
            exact (affPoint v.1).str_eq⟩
      left_inv := fun r => by
        apply SchemePoint.ext
        apply (cancel_mono f).mp
        rw [reducedImmersionLift_fac]
        exact congrArg SchemePoint.hom
          (affPointEquiv.right_inv ⟨r.hom ≫ f, by rw [Category.assoc, hf, r.str_eq]⟩)
      right_inv := fun v => by
        apply Subtype.ext
        have hcomp :
            (⟨reducedImmersionLift f (affPoint v.1).hom (by
                rw [specField_range_eq_singleton, affPoint_apply_pt]
                exact Set.singleton_subset_iff.mpr v.2) ≫ f,
              by rw [reducedImmersionLift_fac]; exact (affPoint v.1).str_eq⟩ :
              SchemePoint (Aff F n) (affStr F n) N) = affPoint v.1 := by
          apply SchemePoint.ext
          exact reducedImmersionLift_fac _ _ _
        change affCoord _ = v.1
        rw [hcomp]
        exact affPointEquiv.left_inv v.1 }

/-- Composing an `N`-point of `R` with an immersion `f : R ⟶ 𝔸^n_F` yields the corresponding
`affPoint`. -/
theorem immersionPointEquiv_comp {R : Scheme.{0}} [AlgebraicGeometry.IsReduced R]
    {str : R ⟶ Spec (CommRingCat.of F)} {n : ℕ}
    (f : R ⟶ Aff F n) [IsImmersion f] (hf : f ≫ affStr F n = str)
    (r : SchemePoint R str N) :
    r.hom ≫ f = (affPoint (F := F) (immersionPointEquiv f hf r).1).hom :=
  (congrArg SchemePoint.hom
    (affPointEquiv.right_inv ⟨r.hom ≫ f, by rw [Category.assoc, hf, r.str_eq]⟩)).symm

end SchemePoints

/-! ### Morphisms into affine spaces, pairing, comparison, and `𝔸^n × 𝔸^1 ≅ 𝔸^{n+1}` -/

section AffMorphisms

variable {F : Type} [Field F]

/-- Two morphisms `X ⟶ 𝔸^n_F` over `Spec F` agreeing on all coordinate functions are equal. -/
theorem affHom_ext {X : Scheme.{0}} {n : ℕ} {f g : X ⟶ Aff F n}
    (hover : f ≫ affStr F n = g ≫ affStr F n)
    (hcoord : ∀ i : Fin n,
      (f.appTop).hom (polyPhase (MvPolynomial.X i)) =
        (g.appTop).hom (polyPhase (MvPolynomial.X i))) :
    f = g := by
  apply (ΓSpec.adjunction.homEquiv X (Opposite.op (CommRingCat.of (MvPolynomial (Fin n) F)))).symm.injective
  apply Quiver.Hom.unop_inj
  apply CommRingCat.hom_ext
  change ((Scheme.ΓSpecIso _).inv ≫ f.appTop).hom = ((Scheme.ΓSpecIso _).inv ≫ g.appTop).hom
  apply MvPolynomial.ringHom_ext
  · intro c
    have h := congrArg (fun m : X ⟶ Spec (CommRingCat.of F) =>
      (m.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c)) hover
    have hnat' : ((affStr F n).appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c) =
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv.hom (MvPolynomial.C c) := by
      have hnat := congrArg (fun m => m.hom c)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap F (MvPolynomial (Fin n) F))))
      simpa only [affStr, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
        MvPolynomial.algebraMap_eq] using hnat.symm
    have hf : ((f ≫ affStr F n).appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c) =
        (f.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv.hom
          (MvPolynomial.C c)) := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, hnat']
    have hg : ((g ≫ affStr F n).appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c) =
        (g.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv.hom
          (MvPolynomial.C c)) := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, hnat']
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using hf.symm.trans (h.trans hg)
  · intro i
    simpa only [polyPhase, CommRingCat.hom_comp, RingHom.comp_apply] using hcoord i

/-- Construct a morphism `X ⟶ 𝔸^n_F` over `Spec F` from `n` global sections on `X`. -/
def affHomOfCoords {X : Scheme.{0}} (str : X ⟶ Spec (CommRingCat.of F)) {n : ℕ}
    (c : Fin n → Γ(X, ⊤)) : X ⟶ Aff F n :=
  letI : Algebra F Γ(X, ⊤) :=
    ((str.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom).toAlgebra
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.aeval c : MvPolynomial (Fin n) F →ₐ[F] Γ(X, ⊤)).toRingHom)

/-- Pullback of a polynomial phase along `affHomOfCoords str c` evaluates the polynomial at `c`. -/
theorem affHomOfCoords_appTop_polyPhase {X : Scheme.{0}} (str : X ⟶ Spec (CommRingCat.of F))
    {n : ℕ} (c : Fin n → Γ(X, ⊤)) (p : MvPolynomial (Fin n) F) :
    ((affHomOfCoords str c).appTop).hom (polyPhase p) =
      MvPolynomial.eval₂ ((str.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom) c p := by
  let : Algebra F Γ(X, ⊤) :=
    ((str.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom).toAlgebra
  let φ : CommRingCat.of (MvPolynomial (Fin n) F) ⟶ Γ(X, ⊤) :=
    CommRingCat.ofHom (MvPolynomial.aeval c : MvPolynomial (Fin n) F →ₐ[F] Γ(X, ⊤)).toRingHom
  have h : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv ≫
      (affHomOfCoords str c).appTop = φ :=
    ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ
  have hp := congrArg (fun m => m.hom p) h
  change ((affHomOfCoords str c).appTop).hom (polyPhase p) = MvPolynomial.eval₂ (algebraMap F Γ(X, ⊤)) c p
  simpa only [polyPhase, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def] using hp

/-- Pullback of the `i`-th coordinate along `affHomOfCoords str c` is `c i`. -/
theorem affHomOfCoords_appTop_coord {X : Scheme.{0}} (str : X ⟶ Spec (CommRingCat.of F))
    {n : ℕ} (c : Fin n → Γ(X, ⊤)) (i : Fin n) :
    ((affHomOfCoords str c).appTop).hom (polyPhase (MvPolynomial.X i)) = c i := by
  rw [affHomOfCoords_appTop_polyPhase, MvPolynomial.eval₂_X]

/-- `affHomOfCoords str c` is a morphism over `Spec F`. -/
theorem affHomOfCoords_over {X : Scheme.{0}} (str : X ⟶ Spec (CommRingCat.of F))
    {n : ℕ} (c : Fin n → Γ(X, ⊤)) :
    affHomOfCoords str c ≫ affStr F n = str := by
  let : Algebra F Γ(X, ⊤) :=
    ((str.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom).toAlgebra
  let φ : CommRingCat.of (MvPolynomial (Fin n) F) ⟶ Γ(X, ⊤) :=
    CommRingCat.ofHom (MvPolynomial.aeval c : MvPolynomial (Fin n) F →ₐ[F] Γ(X, ⊤)).toRingHom
  have hcomp : CommRingCat.ofHom (algebraMap F (MvPolynomial (Fin n) F)) ≫ φ =
      (Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ str.appTop := by
    apply CommRingCat.hom_ext
    ext a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, φ,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    rfl
  change (X.toSpecΓ ≫ Spec.map φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap F (MvPolynomial (Fin n) F))) = str
  rw [Category.assoc, ← Spec.map_comp, hcomp, Spec.map_comp, ← Category.assoc,
    ← Scheme.toSpecΓ_naturality, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- Projection `𝔸^{n+m}_F → 𝔸^n_F` onto the first `n` coordinates. -/
def affProjLeft (n m : ℕ) : Aff F (n + m) ⟶ Aff F n :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.rename (Fin.castAdd m : Fin n → Fin (n + m))).toRingHom)

/-- Projection `𝔸^{n+m}_F → 𝔸^m_F` onto the last `m` coordinates. -/
def affProjRight (n m : ℕ) : Aff F (n + m) ⟶ Aff F m :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.rename (Fin.natAdd n : Fin m → Fin (n + m))).toRingHom)

/-- `affProjLeft` is a morphism over `Spec F`. -/
theorem affProjLeft_over (n m : ℕ) : affProjLeft (F := F) n m ≫ affStr F n = affStr F (n + m) := by
  unfold affProjLeft affStr
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  ext c
  simp [MvPolynomial.algebraMap_eq]

/-- `affProjRight` is a morphism over `Spec F`. -/
theorem affProjRight_over (n m : ℕ) : affProjRight (F := F) n m ≫ affStr F m = affStr F (n + m) := by
  unfold affProjRight affStr
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  ext c
  simp [MvPolynomial.algebraMap_eq]

/-- Action of `affProjLeft` on `N`-points of `𝔸^{n+m}_F`. -/
theorem affPoint_comp_projLeft {N : Type} [Field N] [Algebra F N] {n m : ℕ}
    (u : Fin (n + m) → N) :
    (affPoint (F := F) u).hom ≫ affProjLeft n m = (affPoint (F := F) (u ∘ Fin.castAdd m)).hom := by
  unfold affPoint affProjLeft
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i; simp

/-- Action of `affProjRight` on `N`-points of `𝔸^{n+m}_F`. -/
theorem affPoint_comp_projRight {N : Type} [Field N] [Algebra F N] {n m : ℕ}
    (u : Fin (n + m) → N) :
    (affPoint (F := F) u).hom ≫ affProjRight n m = (affPoint (F := F) (u ∘ Fin.natAdd n)).hom := by
  unfold affPoint affProjRight
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i; simp

/-- Pair two morphisms `f : R ⟶ 𝔸^n_F` and `g : R ⟶ 𝔸^m_F` over `Spec F` into
`(f, g) : R ⟶ 𝔸^{n+m}_F`. -/
def affPair {R : Scheme.{0}} {str : R ⟶ Spec (CommRingCat.of F)} {n m : ℕ}
    (f : R ⟶ Aff F n) (g : R ⟶ Aff F m) : R ⟶ Aff F (n + m) :=
  affHomOfCoords str
    (Fin.append (fun i => (f.appTop).hom (polyPhase (MvPolynomial.X i)))
      (fun j => (g.appTop).hom (polyPhase (MvPolynomial.X j))))

/-- The pairing `affPair f g` is a morphism over `Spec F`. -/
theorem affPair_over {R : Scheme.{0}} {str : R ⟶ Spec (CommRingCat.of F)} {n m : ℕ}
    (f : R ⟶ Aff F n) (g : R ⟶ Aff F m) :
    affPair (str := str) f g ≫ affStr F (n + m) = str :=
  affHomOfCoords_over str _

/-- Composing `affPair f g` with the left projection recovers `f`. -/
theorem affPair_projLeft {R : Scheme.{0}} {str : R ⟶ Spec (CommRingCat.of F)} {n m : ℕ}
    (f : R ⟶ Aff F n) (g : R ⟶ Aff F m) (hf : f ≫ affStr F n = str) :
    affPair (str := str) f g ≫ affProjLeft n m = f := by
  apply affHom_ext
  · rw [Category.assoc, affProjLeft_over, affPair_over, hf]
  · intro i
    rw [appTop_comp_apply, affProjLeft, specMap_appTop_polyPhase,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
      affPair, affHomOfCoords_appTop_coord]
    simp

/-- Composing `affPair f g` with the right projection recovers `g`. -/
theorem affPair_projRight {R : Scheme.{0}} {str : R ⟶ Spec (CommRingCat.of F)} {n m : ℕ}
    (f : R ⟶ Aff F n) (g : R ⟶ Aff F m) (hg : g ≫ affStr F m = str) :
    affPair (str := str) f g ≫ affProjRight n m = g := by
  apply affHom_ext
  · rw [Category.assoc, affProjRight_over, affPair_over, hg]
  · intro j
    rw [appTop_comp_apply, affProjRight, specMap_appTop_polyPhase,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
      affPair, affHomOfCoords_appTop_coord]
    simp

/-- If `f` is an immersion, then the pairing `affPair f g` is an immersion. -/
theorem affPair_isImmersion {R : Scheme.{0}} {str : R ⟶ Spec (CommRingCat.of F)} {n m : ℕ}
    (f : R ⟶ Aff F n) (g : R ⟶ Aff F m) [IsImmersion f] (hf : f ≫ affStr F n = str) :
    IsImmersion (affPair (str := str) f g) := by
  have : IsImmersion (affPair (str := str) f g ≫ affProjLeft n m) := by
    rw [affPair_projLeft f g hf]
    infer_instance
  exact IsImmersion.of_comp _ (affProjLeft n m)

/-- **Comparison of two affine embeddings.** Two immersions `f : R ⟶ 𝔸^n_F` and `g : R ⟶ 𝔸^m_F`
from the same reduced `F`-scheme whose polynomial phases pull back to the same global function
induce an `F`-definable phase-preserving bijection between their `N`-points. -/
def consDefObj_iso_of_immersions {N : Type} [Field N] [Algebra F N] {e : Bool}
    {R : Scheme.{0}} [AlgebraicGeometry.IsReduced R] {str : R ⟶ Spec (CommRingCat.of F)}
    {n m : ℕ} (f : R ⟶ Aff F n) [IsImmersion f] (hf : f ≫ affStr F n = str)
    (g : R ⟶ Aff F m) [IsImmersion g] (hg : g ≫ affStr F m = str)
    (φ : MvPolynomial (Fin n) F) (hφ : e = false → φ = 0)
    (ψ : MvPolynomial (Fin m) F) (hψ : e = false → ψ = 0)
    (hphase : (f.appTop).hom (polyPhase φ) = (g.appTop).hom (polyPhase ψ)) :
    DefObj.Iso
      (consDefObj (N := N) (Set.range f) (isConstructible_range_aff f) φ hφ)
      (consDefObj (N := N) (Set.range g) (isConstructible_range_aff g) ψ hψ) := by
  haveI : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of N)) := specField_isReduced N
  let ef := immersionPointEquiv (N := N) f hf
  let eg := immersionPointEquiv (N := N) g hg
  let h : R ⟶ Aff F (n + m) := affPair (str := str) f g
  haveI : IsImmersion h := affPair_isImmersion f g hf
  have hdef : FDef F N {u : Fin (n + m) → N | tuplePoint (k := F) u ∈ Set.range h} :=
    constructible_kdef (k := F) (𝕂 := N) (Set.range h) (isConstructible_range_aff h)
  refine
    { toEquiv := ef.symm.trans eg
      graph_definable := ?_
      phase := ?_ }
  · change FDef F N {u : Fin (n + m) → N |
      ∃ a : {v : Fin n → N | tuplePoint (k := F) v ∈ Set.range f},
        u = Fin.append a.1 ((ef.symm.trans eg) a).1}
    unfold FDef at hdef ⊢
    convert hdef using 1
    ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, rfl⟩
      let r : SchemePoint R str N := ef.symm a
      have ha : ef r = a := ef.apply_symm_apply a
      have hrf : r.hom ≫ f = (affPoint (F := F) a.1).hom := by
        rw [immersionPointEquiv_comp f hf r, ha]
      have hrg : r.hom ≫ g = (affPoint (F := F) (eg r).1).hom := immersionPointEquiv_comp g hg r
      have hrh : r.hom ≫ h = (affPoint (F := F) (Fin.append a.1 (eg r).1)).hom := by
        apply affHom_ext
        · rw [Category.assoc, affPair_over, r.str_eq, (affPoint _).str_eq]
        · intro k
          refine Fin.addCases ?_ ?_ k
          · intro i
            have hl : (r.hom ≫ h) ≫ affProjLeft n m =
                (affPoint (F := F) (Fin.append a.1 (eg r).1)).hom ≫ affProjLeft n m := by
              rw [Category.assoc, affPair_projLeft f g hf, affPoint_comp_projLeft]
              have happ : Fin.append a.1 (eg r).1 ∘ Fin.castAdd m = a.1 := by funext j; simp
              rw [happ, hrf]
            have hli := congrArg (fun m => (m.appTop).hom (polyPhase (MvPolynomial.X i))) hl
            simpa only [appTop_comp_apply, affProjLeft, specMap_appTop_polyPhase,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X] using hli
          · intro j
            have hr : (r.hom ≫ h) ≫ affProjRight n m =
                (affPoint (F := F) (Fin.append a.1 (eg r).1)).hom ≫ affProjRight n m := by
              rw [Category.assoc, affPair_projRight f g hg, affPoint_comp_projRight]
              have happ : Fin.append a.1 (eg r).1 ∘ Fin.natAdd n = (eg r).1 := by funext l; simp
              rw [happ, hrg]
            have hrj := congrArg (fun m => (m.appTop).hom (polyPhase (MvPolynomial.X j))) hr
            simpa only [appTop_comp_apply, affProjRight, specMap_appTop_polyPhase,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X] using hrj
      change (tuplePoint (k := F) (Fin.append a.1 (eg r).1) : Aff F (n + m)) ∈ Set.range h
      have hpt : (tuplePoint (k := F) (Fin.append a.1 (eg r).1) : Aff F (n + m)) =
          (affPoint (F := F) (Fin.append a.1 (eg r).1)).hom (specFieldPt N) :=
        (affPoint_apply_pt (F := F) (Fin.append a.1 (eg r).1)).symm
      rw [hpt, ← hrh]
      exact ⟨r.hom (specFieldPt N), rfl⟩
    · intro hu
      let r0 : Spec (CommRingCat.of N) ⟶ R :=
        reducedImmersionLift h (affPoint u).hom (by
          rw [specField_range_eq_singleton, affPoint_apply_pt]
          exact Set.singleton_subset_iff.mpr hu)
      have hr0 : r0 ≫ h = (affPoint u).hom := reducedImmersionLift_fac _ _ _
      let r : SchemePoint R str N :=
        ⟨r0, by rw [← affPair_over (str := str) f g, ← Category.assoc, hr0, (affPoint u).str_eq]⟩
      have hleft : (ef r).1 = u ∘ Fin.castAdd m := by
        apply (affPointEquiv (F := F) (N := N)).injective
        apply SchemePoint.ext
        change (affPoint (F := F) (ef r).1).hom = (affPoint (F := F) (u ∘ Fin.castAdd m)).hom
        rw [← immersionPointEquiv_comp f hf r, ← affPair_projLeft (str := str) f g hf,
          ← Category.assoc, hr0, affPoint_comp_projLeft]
      have hright : (eg r).1 = u ∘ Fin.natAdd n := by
        apply (affPointEquiv (F := F) (N := N)).injective
        apply SchemePoint.ext
        change (affPoint (F := F) (eg r).1).hom = (affPoint (F := F) (u ∘ Fin.natAdd n)).hom
        rw [← immersionPointEquiv_comp g hg r, ← affPair_projRight (str := str) f g hg,
          ← Category.assoc, hr0, affPoint_comp_projRight]
      refine ⟨ef r, ?_⟩
      change u = Fin.append (ef r).1 (eg (ef.symm (ef r))).1
      rw [ef.symm_apply_apply, hleft, hright]
      exact Fin.append_castAdd_natAdd.symm
  · intro a
    let r : SchemePoint R str N := ef.symm a
    have ha : ef r = a := ef.apply_symm_apply a
    let aVal : Fin n → N := a.1
    let bVal : Fin m → N := (eg r).1
    change MvPolynomial.aeval bVal ψ = MvPolynomial.aeval aVal φ
    have h1 : MvPolynomial.aeval bVal ψ = evalGlobal r.hom ((g.appTop).hom (polyPhase ψ)) := by
      rw [← evalGlobal_affPoint_polyPhase, ← immersionPointEquiv_comp g hg r, evalGlobal_comp]
    have h2 : MvPolynomial.aeval aVal φ = evalGlobal r.hom ((f.appTop).hom (polyPhase φ)) := by
      have haVal : aVal = (ef r).1 := congrArg Subtype.val ha.symm
      rw [haVal, ← evalGlobal_affPoint_polyPhase, ← immersionPointEquiv_comp f hf r, evalGlobal_comp]
    rw [h1, h2, hphase]

/-- Projection `𝔸^{n+1}_F → 𝔸^n_F` forgetting the last coordinate. -/
def affProjInit (n : ℕ) : Aff F (n + 1) ⟶ Aff F n :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom)

/-- Projection `𝔸^{n+1}_F → 𝔸^1_F` onto the last coordinate. -/
def affProjLast (n : ℕ) : Aff F (n + 1) ⟶ Aff F 1 :=
  Spec.map (CommRingCat.ofHom
    (MvPolynomial.rename (fun _ : Fin 1 => Fin.last n)).toRingHom)

/-- `affProjInit` is a morphism over `Spec F`. -/
theorem affProjInit_over (n : ℕ) : affProjInit (F := F) n ≫ affStr F n = affStr F (n + 1) := by
  unfold affProjInit affStr
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  ext c
  simp [MvPolynomial.algebraMap_eq]

/-- `affProjLast` is a morphism over `Spec F`. -/
theorem affProjLast_over (n : ℕ) : affProjLast (F := F) n ≫ affStr F 1 = affStr F (n + 1) := by
  unfold affProjLast affStr
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  ext c
  simp [MvPolynomial.algebraMap_eq]

/-- `affProjInit` sends `tuplePoint v` to `tuplePoint (Fin.init v)`. -/
theorem affProjInit_tuplePoint {N : Type} [Field N] [Algebra F N] {n : ℕ}
    (v : Fin (n + 1) → N) :
    affProjInit (F := F) n (tuplePoint (k := F) v) = tuplePoint (k := F) (Fin.init v) := by
  apply PrimeSpectrum.ext
  change Ideal.comap (MvPolynomial.rename Fin.castSucc : MvPolynomial (Fin n) F →ₐ[F] _).toRingHom
      (RingHom.ker (MvPolynomial.aeval v : MvPolynomial (Fin (n + 1)) F →ₐ[F] N).toRingHom) =
    RingHom.ker (MvPolynomial.aeval (Fin.init v) : MvPolynomial (Fin n) F →ₐ[F] N).toRingHom
  ext p
  simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_rename]
  rfl

/-- Canonical isomorphism `(𝔸^n_F ×_F 𝔸^1_F)_red ≅ 𝔸^{n+1}_F`. -/
def affProdLineIsoRed (n : ℕ) :
    reducedPullback (affStr F n) (affStr F 1) ≅ Aff F (n + 1) := by
  have : AlgebraicGeometry.IsReduced (Aff F (n + 1)) := by
    have : _root_.IsReduced (CommRingCat.of (MvPolynomial (Fin (n + 1)) F)) :=
      inferInstanceAs (_root_.IsReduced (MvPolynomial (Fin (n + 1)) F))
    infer_instance
  let strP : reducedPullback (affStr F n) (affStr F 1) ⟶ Spec (CommRingCat.of F) :=
    reducedPullbackFst (affStr F n) (affStr F 1) ≫ affStr F n
  let fwd : reducedPullback (affStr F n) (affStr F 1) ⟶ Aff F (n + 1) :=
    affHomOfCoords strP
      (Fin.snoc (fun i => ((reducedPullbackFst (affStr F n) (affStr F 1)).appTop).hom
          (polyPhase (MvPolynomial.X i)))
        (((reducedPullbackSnd (affStr F n) (affStr F 1)).appTop).hom lineCoord))
  let bwd : Aff F (n + 1) ⟶ reducedPullback (affStr F n) (affStr F 1) :=
    reducedPullbackLift (affStr F n) (affStr F 1) (affProjInit n) (affProjLast n)
      ((affProjInit_over n).trans (affProjLast_over n).symm)
  have hfwd_init : fwd ≫ affProjInit n = reducedPullbackFst (affStr F n) (affStr F 1) := by
    apply affHom_ext
    · rw [Category.assoc, affProjInit_over, affHomOfCoords_over]
    · intro i
      rw [appTop_comp_apply, affProjInit, specMap_appTop_polyPhase,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
        affHomOfCoords_appTop_coord]
      simp
  have hfwd_last : fwd ≫ affProjLast n = reducedPullbackSnd (affStr F n) (affStr F 1) := by
    apply affHom_ext
    · rw [Category.assoc, affProjLast_over, affHomOfCoords_over]
      exact reducedPullback_condition (affStr F n) (affStr F 1)
    · intro i
      rw [Fin.eq_zero i, appTop_comp_apply, affProjLast, specMap_appTop_polyPhase,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
        affHomOfCoords_appTop_coord]
      simp [lineCoord, polyPhase]
  exact
    { hom := fwd
      inv := bwd
      hom_inv_id := by
        apply reducedPullback_hom_ext
        · rw [Category.assoc, reducedPullbackLift_fst, hfwd_init, Category.id_comp]
        · rw [Category.assoc, reducedPullbackLift_snd, hfwd_last, Category.id_comp]
      inv_hom_id := by
        apply affHom_ext
        · rw [Category.assoc, affHomOfCoords_over, Category.id_comp, ← Category.assoc,
            reducedPullbackLift_fst, affProjInit_over]
        · intro j
          induction j using Fin.lastCases with
          | last =>
            have h := congrArg (fun m => (m.appTop).hom (polyPhase (MvPolynomial.X 0)))
              (show (bwd ≫ fwd) ≫ affProjLast n = affProjLast n by
                rw [Category.assoc, hfwd_last, reducedPullbackLift_snd])
            simpa only [appTop_comp_apply, affProjLast, specMap_appTop_polyPhase,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
              appTop_id_apply] using h
          | cast i =>
            have h := congrArg (fun m => (m.appTop).hom (polyPhase (MvPolynomial.X i)))
              (show (bwd ≫ fwd) ≫ affProjInit n = affProjInit n by
                rw [Category.assoc, hfwd_init, reducedPullbackLift_fst])
            simpa only [appTop_comp_apply, affProjInit, specMap_appTop_polyPhase,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
              appTop_id_apply] using h }

/-- The forward map of `affProdLineIsoRed` intertwines `affProjInit` with the first projection. -/
theorem affProdLineIsoRed_hom_projInit (n : ℕ) :
    (affProdLineIsoRed (F := F) n).hom ≫ affProjInit n =
      reducedPullbackFst (affStr F n) (affStr F 1) := by
  apply affHom_ext
  · rw [Category.assoc, affProjInit_over]
    exact affHomOfCoords_over _ _
  · intro i
    rw [appTop_comp_apply, affProjInit, specMap_appTop_polyPhase,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
    unfold affProdLineIsoRed
    dsimp only
    rw [affHomOfCoords_appTop_coord]
    simp

/-- The forward map of `affProdLineIsoRed` intertwines `affProjLast` with the second projection. -/
theorem affProdLineIsoRed_hom_projLast (n : ℕ) :
    (affProdLineIsoRed (F := F) n).hom ≫ affProjLast n =
      reducedPullbackSnd (affStr F n) (affStr F 1) := by
  apply affHom_ext
  · rw [Category.assoc, affProjLast_over]
    exact (affHomOfCoords_over _ _).trans (reducedPullback_condition (affStr F n) (affStr F 1))
  · intro i
    rw [Fin.eq_zero i, appTop_comp_apply, affProjLast, specMap_appTop_polyPhase,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
    unfold affProdLineIsoRed
    dsimp only
    rw [affHomOfCoords_appTop_coord]
    simp [lineCoord, polyPhase]

/-- The inverse map of `affProdLineIsoRed` followed by the first projection is `affProjInit`. -/
theorem affProdLineIsoRed_inv_fst (n : ℕ) :
    (affProdLineIsoRed (F := F) n).inv ≫ reducedPullbackFst (affStr F n) (affStr F 1) =
      affProjInit n := by
  unfold affProdLineIsoRed
  dsimp only
  exact reducedPullbackLift_fst _ _ _ _ _

/-- The inverse map of `affProdLineIsoRed` followed by the second projection is `affProjLast`. -/
theorem affProdLineIsoRed_inv_snd (n : ℕ) :
    (affProdLineIsoRed (F := F) n).inv ≫ reducedPullbackSnd (affStr F n) (affStr F 1) =
      affProjLast n := by
  unfold affProdLineIsoRed
  dsimp only
  exact reducedPullbackLift_snd _ _ _ _ _

end AffMorphisms

end SpecializingHK.PaperIII.Section4
