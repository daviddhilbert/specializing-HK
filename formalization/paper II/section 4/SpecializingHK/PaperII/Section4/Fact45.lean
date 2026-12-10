import SpecializingHK.PaperII.Section4.Statements
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.WellQuasiOrder

set_option autoImplicit false

noncomputable section

open Set Pointwise

namespace SpecializingHK.PaperII.Section4

/-! ## Step 1: Semilinearity of integer solution sets -/

private theorem addMonoidFG_fin_int (ℓ : ℕ) : AddMonoid.FG (Fin ℓ → ℤ) := by
  classical
  rw [AddMonoid.fg_iff]
  refine ⟨Set.range (fun j : Fin ℓ => Pi.single j (1 : ℤ)) ∪
      Set.range (fun j : Fin ℓ => Pi.single j (-1 : ℤ)), ?_,
      (Set.finite_range _).union (Set.finite_range _)⟩
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ j : Fin ℓ,
      ((x j).toNat • Pi.single j (1 : ℤ) + (-x j).toNat • Pi.single j (-1 : ℤ)) := by
    ext j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      nsmul_eq_mul, mul_one, mul_neg]
    have hsub := Int.toNat_sub_toNat_neg (x j)
    omega
  rw [hx]
  refine AddSubmonoid.sum_mem _ fun j _ => AddSubmonoid.add_mem _ ?_ ?_
  · exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_union_left _ (Set.mem_range_self j))) _
  · exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_union_right _ (Set.mem_range_self j))) _

private theorem isLinearSet_le_int (c : ℤ) : IsLinearSet {y : ℤ | y ≤ c} := by
  refine ⟨c, {-1}, Set.finite_singleton (-1), ?_⟩
  ext y
  simp only [mem_ofPred_eq, mem_vadd_set, SetLike.mem_coe, AddSubmonoid.mem_closure_singleton,
    vadd_eq_add, nsmul_eq_mul, mul_neg, mul_one, exists_exists_eq_and]
  constructor
  · intro hy
    refine ⟨(c - y).toNat, ?_⟩
    omega
  · rintro ⟨k, rfl⟩
    omega

private theorem isSemilinearSet_linRel_int (r : LinRel) (c : ℤ) :
    IsSemilinearSet {y : ℤ | r.Holds y c} := by
  cases r with
  | eq =>
    simp [LinRel.Holds, Set.ofPred_eq_eq_singleton]
  | le =>
    exact (isLinearSet_le_int c).isSemilinearSet
  | lt =>
    have hset : {y : ℤ | y < c} = {y : ℤ | y ≤ c - 1} := by
      ext y
      simp only [mem_ofPred_eq]
      omega
    simpa [LinRel.Holds, hset] using (isLinearSet_le_int (c - 1)).isSemilinearSet

private def dotHom {ℓ : ℕ} (a : Fin ℓ → ℤ) : (Fin ℓ → ℤ) →+ ℤ where
  toFun x := ∑ j, a j * x j
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem isSemilinearSet_of_isIntSolutionSet {ℓ : ℕ} {P : Set (Fin ℓ → ℤ)}
    (hP : IsIntSolutionSet P) : IsSemilinearSet P := by
  have : AddMonoid.FG (Fin ℓ → ℤ) := addMonoidFG_fin_int ℓ
  rcases hP with ⟨m, a, rel, c, rfl⟩
  have hEq : {x : Fin ℓ → ℤ | ∀ i, (rel i).Holds (∑ j, a i j * x j) (c i)} =
      ⋂ i : Fin m, (dotHom (a i)) ⁻¹' {y : ℤ | (rel i).Holds y (c i)} := by
    ext x
    simp [dotHom]
  rw [hEq]
  exact IsSemilinearSet.iInter fun i =>
    (isSemilinearSet_linRel_int (rel i) (c i)).preimage (dotHom (a i))

/-! ## Steps 2 & 3: Gordan's lemma and common periods -/

private def LinRel.hom : LinRel → LinRel
  | .eq => .eq
  | .le => .le
  | .lt => .le

private theorem LinRel.hom_hom (r : LinRel) : r.hom.hom = r.hom := by
  cases r <;> rfl

private def solSet {ℓ m : ℕ} (a : Fin m → Fin ℓ → ℤ) (rel : Fin m → LinRel)
    (c : Fin m → ℤ) : Set (Fin ℓ → ℤ) :=
  {x | ∀ i, (rel i).Holds (∑ j, a i j * x j) (c i)}

private def recCone {ℓ m : ℕ} (a : Fin m → Fin ℓ → ℤ) (rel : Fin m → LinRel) :
    Set (Fin ℓ → ℤ) :=
  solSet a (fun i => (rel i).hom) (fun _ => 0)

private theorem zero_mem_recCone {ℓ m : ℕ} (a : Fin m → Fin ℓ → ℤ) (rel : Fin m → LinRel) :
    (0 : Fin ℓ → ℤ) ∈ recCone a rel := by
  intro i
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  cases rel i <;> simp [LinRel.hom, LinRel.Holds]

private theorem add_mem_recCone {ℓ m : ℕ} {a : Fin m → Fin ℓ → ℤ} {rel : Fin m → LinRel}
    {x y : Fin ℓ → ℤ} (hx : x ∈ recCone a rel) (hy : y ∈ recCone a rel) :
    x + y ∈ recCone a rel := by
  intro i
  have hxi := hx i
  have hyi := hy i
  have hsum : ∑ j, a i j * (x + y) j = (∑ j, a i j * x j) + (∑ j, a i j * y j) := by
    simp [mul_add, Finset.sum_add_distrib]
  rw [hsum]
  cases hr : rel i <;> simp [hr, LinRel.hom, LinRel.Holds] at hxi hyi ⊢ <;> omega

private theorem add_mem_solSet_of_mem_recCone {ℓ m : ℕ} {a : Fin m → Fin ℓ → ℤ}
    {rel : Fin m → LinRel} {c : Fin m → ℤ} {x y : Fin ℓ → ℤ}
    (hx : x ∈ solSet a rel c) (hy : y ∈ recCone a rel) :
    x + y ∈ solSet a rel c := by
  intro i
  have hxi := hx i
  have hyi := hy i
  have hsum : ∑ j, a i j * (x + y) j = (∑ j, a i j * x j) + (∑ j, a i j * y j) := by
    simp [mul_add, Finset.sum_add_distrib]
  rw [hsum]
  cases hr : rel i <;> simp [hr, LinRel.hom, LinRel.Holds] at hxi hyi ⊢ <;> omega

private theorem mem_recCone_of_forall_add_nsmul_mem {ℓ m : ℕ} {a : Fin m → Fin ℓ → ℤ}
    {rel : Fin m → LinRel} {c : Fin m → ℤ} {u z : Fin ℓ → ℤ}
    (h : ∀ k : ℕ, u + k • z ∈ solSet a rel c) : z ∈ recCone a rel := by
  intro i
  have hdot : ∀ k : ℕ, (rel i).Holds ((∑ j, a i j * u j) + (k : ℤ) * (∑ j, a i j * z j)) (c i) := by
    intro k
    have hk := h k i
    have hsum : ∑ j, a i j * (u + k • z) j =
        (∑ j, a i j * u j) + (k : ℤ) * (∑ j, a i j * z j) := by
      simp only [Pi.add_apply, Pi.smul_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [nsmul_eq_mul]
      ring
    rwa [hsum] at hk
  cases hr : rel i with
  | eq =>
    have h0 := hdot 0
    have h1 := hdot 1
    simp [hr, LinRel.Holds] at h0 h1
    simp [hr, LinRel.hom, LinRel.Holds]
    omega
  | le =>
    simp only [hr, LinRel.hom, LinRel.Holds]
    by_contra hgt
    push Not at hgt
    set A := ∑ j, a i j * u j
    set B := ∑ j, a i j * z j
    set k : ℕ := (c i - A).toNat + 1
    have hk := hdot k
    simp only [hr, LinRel.Holds] at hk
    have hB1 : (1 : ℤ) ≤ B := by omega
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have hmul : (k : ℤ) ≤ (k : ℤ) * B := by nlinarith
    have hkge : c i - A + 1 ≤ (k : ℤ) := by
      simp only [k, Nat.cast_add, Nat.cast_one]
      omega
    omega
  | lt =>
    simp only [hr, LinRel.hom, LinRel.Holds]
    by_contra hgt
    push Not at hgt
    set A := ∑ j, a i j * u j
    set B := ∑ j, a i j * z j
    set k : ℕ := (c i - A).toNat + 1
    have hk := hdot k
    simp only [hr, LinRel.Holds] at hk
    have hB1 : (1 : ℤ) ≤ B := by omega
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have hmul : (k : ℤ) ≤ (k : ℤ) * B := by nlinarith
    have hkge : c i - A + 1 ≤ (k : ℤ) := by
      simp only [k, Nat.cast_add, Nat.cast_one]
      omega
    omega

private theorem closure_subset_recCone {ℓ m : ℕ} {a : Fin m → Fin ℓ → ℤ}
    {rel : Fin m → LinRel} {H : Set (Fin ℓ → ℤ)} (hH : H ⊆ recCone a rel) :
    (AddSubmonoid.closure H : Set (Fin ℓ → ℤ)) ⊆ recCone a rel := by
  intro x hx
  induction hx using AddSubmonoid.closure_induction with
  | mem z hz => exact hH hz
  | zero => exact zero_mem_recCone a rel
  | add x y _ _ ihx ihy => exact add_mem_recCone ihx ihy

private theorem exists_fin_linear_union_of_isSemilinearSet {M : Type*} [AddCommMonoid M]
    {s : Set M} (hs : IsSemilinearSet s) :
    ∃ (r : ℕ) (u : Fin r → M) (Z : Fin r → Finset M),
      s = ⋃ i : Fin r, u i +ᵥ (AddSubmonoid.closure (Z i : Set M) : Set M) := by
  rw [isSemilinearSet_iff] at hs
  rcases hs with ⟨S, hS, rfl⟩
  have hS' : ∀ t : S, ∃ (a : M) (Z : Finset M),
      t.1 = a +ᵥ (AddSubmonoid.closure (Z : Set M) : Set M) := fun t =>
    isLinearSet_iff.mp (hS t.1 t.2)
  choose a Z hZ using hS'
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨S.card, fun i => a (e i), fun i => Z (e i), ?_⟩
  ext x
  simp only [mem_sUnion, Finset.mem_coe, mem_iUnion]
  constructor
  · rintro ⟨t, ht, hx⟩
    refine ⟨e.symm ⟨t, ht⟩, ?_⟩
    simpa [← hZ ⟨t, ht⟩] using hx
  · rintro ⟨i, hx⟩
    refine ⟨(e i).1, (e i).2, ?_⟩
    rwa [hZ (e i)]

private theorem recCone_eq_closure_finset {ℓ m : ℕ} (a : Fin m → Fin ℓ → ℤ)
    (rel : Fin m → LinRel) :
    ∃ H : Finset (Fin ℓ → ℤ),
      recCone a rel = (AddSubmonoid.closure (H : Set (Fin ℓ → ℤ)) : Set (Fin ℓ → ℤ)) := by
  classical
  have hsemi : IsSemilinearSet (recCone a rel) :=
    isSemilinearSet_of_isIntSolutionSet ⟨m, a, fun i => (rel i).hom, fun _ => 0, rfl⟩
  rcases exists_fin_linear_union_of_isSemilinearSet hsemi with ⟨r, u, Z, hEq⟩
  let H : Finset (Fin ℓ → ℤ) := Finset.univ.image u ∪ Finset.univ.biUnion Z
  refine ⟨H, subset_antisymm ?_ ?_⟩
  · intro x hx
    rw [hEq, mem_iUnion] at hx
    rcases hx with ⟨i, hx⟩
    rw [mem_vadd_set] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [vadd_eq_add]
    refine AddSubmonoid.add_mem _ ?_ ?_
    · exact AddSubmonoid.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ i))))
    · refine AddSubmonoid.closure_mono ?_ hy
      intro z hz
      exact Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩))
  · refine closure_subset_recCone fun z hz => ?_
    rw [Finset.mem_coe, Finset.mem_union] at hz
    rcases hz with hz | hz
    · rw [Finset.mem_image] at hz
      rcases hz with ⟨i, _, rfl⟩
      rw [hEq, mem_iUnion]
      refine ⟨i, 0, AddSubmonoid.zero_mem _, by simp⟩
    · rw [Finset.mem_biUnion] at hz
      rcases hz with ⟨i, _, hzZ⟩
      have hmem : ∀ k : ℕ, u i + k • z ∈ solSet a (fun j => (rel j).hom) (fun _ => 0) := by
        intro k
        change u i + k • z ∈ recCone a rel
        rw [hEq, mem_iUnion]
        exact ⟨i, k • z, nsmul_mem (AddSubmonoid.subset_closure hzZ) k, rfl⟩
      have hz' := mem_recCone_of_forall_add_nsmul_mem hmem
      simpa [recCone, LinRel.hom_hom] using hz'

private theorem mem_closure_range_fin_iff {ℓ N : ℕ} (h : Fin N → Fin ℓ → ℤ) (y : Fin ℓ → ℤ) :
    y ∈ AddSubmonoid.closure (Set.range h) ↔
      ∃ k : Fin N → ℕ, y = ∑ j : Fin N, (k j : ℤ) • h j := by
  classical
  constructor
  · intro hy
    induction hy using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨j₀, rfl⟩
      refine ⟨Pi.single j₀ 1, ?_⟩
      simp [Pi.single_apply]
    | zero =>
      exact ⟨0, by simp⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨k₁, rfl⟩
      rcases ih₂ with ⟨k₂, rfl⟩
      refine ⟨k₁ + k₂, ?_⟩
      simp only [Pi.add_apply, Nat.cast_add, add_smul, Finset.sum_add_distrib]
  · rintro ⟨k, rfl⟩
    refine AddSubmonoid.sum_mem _ fun j _ => ?_
    rw [natCast_zsmul]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self j)) (k j)

private def phi {ℓ r N : ℕ} (u : Fin r → Fin ℓ → ℤ) (h : Fin N → Fin ℓ → ℤ)
    (a : Fin r) (k : Fin N → ℕ) : Fin ℓ → ℤ :=
  u a + ∑ j : Fin N, (k j : ℤ) • h j

private theorem solSet_eq_common_periods {ℓ m : ℕ} (a : Fin m → Fin ℓ → ℤ)
    (rel : Fin m → LinRel) (c : Fin m → ℤ) :
    ∃ (r N : ℕ) (u : Fin r → Fin ℓ → ℤ) (h : Fin N → Fin ℓ → ℤ),
      solSet a rel c = {x | ∃ (a₀ : Fin r) (k : Fin N → ℕ), x = phi u h a₀ k} := by
  rcases recCone_eq_closure_finset a rel with ⟨H, hH⟩
  have hsemi : IsSemilinearSet (solSet a rel c) :=
    isSemilinearSet_of_isIntSolutionSet ⟨m, a, rel, c, rfl⟩
  rcases exists_fin_linear_union_of_isSemilinearSet hsemi with ⟨r, u, Z, hEq⟩
  let e : Fin H.card ≃ H := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
  let h : Fin H.card → Fin ℓ → ℤ := fun j => (e j).1
  have hrange : Set.range h = (H : Set (Fin ℓ → ℤ)) := by
    ext z
    simp only [mem_range, Finset.mem_coe, h]
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).2
    · intro hz
      exact ⟨e.symm ⟨z, hz⟩, by simp⟩
  refine ⟨r, H.card, u, h, ?_⟩
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · intro hx
    rw [hEq, mem_iUnion] at hx
    rcases hx with ⟨i, hx⟩
    rw [mem_vadd_set] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hZsub : (Z i : Set (Fin ℓ → ℤ)) ⊆ recCone a rel := by
      intro z hz
      refine mem_recCone_of_forall_add_nsmul_mem (c := c) (u := u i) fun k => ?_
      rw [hEq, mem_iUnion]
      exact ⟨i, k • z, nsmul_mem (AddSubmonoid.subset_closure hz) k, rfl⟩
    have hyC : y ∈ recCone a rel := closure_subset_recCone hZsub hy
    rw [hH, ← hrange, SetLike.mem_coe, mem_closure_range_fin_iff] at hyC
    rcases hyC with ⟨k, rfl⟩
    exact ⟨i, k, rfl⟩
  · rintro ⟨i, k, rfl⟩
    have hui : u i ∈ solSet a rel c := by
      rw [hEq, mem_iUnion]
      exact ⟨i, 0, AddSubmonoid.zero_mem _, by simp⟩
    have hy : ∑ j : Fin H.card, (k j : ℤ) • h j ∈ recCone a rel := by
      rw [hH, ← hrange, SetLike.mem_coe]
      exact (mem_closure_range_fin_iff h _).mpr ⟨k, rfl⟩
    exact add_mem_solSet_of_mem_recCone hui hy

/-! ## Step 4: Minimal representatives via lexicographic well-order -/

private abbrev PairLex (r N : ℕ) := Fin r ×ₗ Lex (Fin N → ℕ)

private def toPairLex {r N : ℕ} (a : Fin r) (k : Fin N → ℕ) : PairLex r N :=
  toLex (a, toLex k)

private theorem toPairLex_inj {r N : ℕ} {a₁ a₂ : Fin r} {k₁ k₂ : Fin N → ℕ}
    (h : toPairLex a₁ k₁ = toPairLex a₂ k₂) : a₁ = a₂ ∧ k₁ = k₂ := by
  have h' : (a₁, toLex k₁) = (a₂, toLex k₂) := congrArg ofLex h
  exact ⟨congrArg Prod.fst h', congrArg ofLex (congrArg Prod.snd h')⟩

private theorem toLex_pi_add_lt {N : ℕ} {k' k e : Fin N → ℕ}
    (hlt : toLex k' < toLex k) : toLex (k' + e) < toLex (k + e) := by
  rcases hlt with ⟨j, hltj, hkj⟩
  refine ⟨j, fun i hi => ?_, ?_⟩
  · change k' i + e i = k i + e i
    have hi' : k' i = k i := hltj i hi
    rw [hi']
  · change k' j + e j < k j + e j
    exact Nat.add_lt_add_right hkj (e j)

private theorem toPairLex_add_lt {r N : ℕ} {a' a : Fin r} {k' k e : Fin N → ℕ}
    (hlt : toPairLex a' k' < toPairLex a k) :
    toPairLex a' (k' + e) < toPairLex a (k + e) := by
  rw [toPairLex, toPairLex, Prod.Lex.lt_iff] at hlt ⊢
  simp only [ofLex_toLex] at hlt ⊢
  rcases hlt with ha | ⟨rfl, hk⟩
  · exact Or.inl ha
  · exact Or.inr ⟨rfl, toLex_pi_add_lt hk⟩

private theorem phi_add {ℓ r N : ℕ} (u : Fin r → Fin ℓ → ℤ) (h : Fin N → Fin ℓ → ℤ)
    (a : Fin r) (k e : Fin N → ℕ) :
    phi u h a (k + e) = phi u h a k + ∑ j : Fin N, (e j : ℤ) • h j := by
  simp only [phi, Pi.add_apply, Nat.cast_add, add_smul, Finset.sum_add_distrib, add_assoc]

private def minFib {ℓ r N : ℕ} (u : Fin r → Fin ℓ → ℤ) (h : Fin N → Fin ℓ → ℤ)
    (a : Fin r) : Set (Fin N → ℕ) :=
  {k | ∀ (a' : Fin r) (k' : Fin N → ℕ), phi u h a' k' = phi u h a k →
    toPairLex a k ≤ toPairLex a' k'}

private theorem iUnion_image_minFib {ℓ r N : ℕ} (u : Fin r → Fin ℓ → ℤ)
    (h : Fin N → Fin ℓ → ℤ) :
    (⋃ a : Fin r, (phi u h a) '' minFib u h a) =
      {x | ∃ (a : Fin r) (k : Fin N → ℕ), x = phi u h a k} := by
  ext x
  simp only [mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨a, k, _, rfl⟩
    exact ⟨a, k, rfl⟩
  · rintro ⟨a₀, k₀, rfl⟩
    let S : Set (PairLex r N) := {p | phi u h (ofLex p).1 (ofLex (ofLex p).2) = phi u h a₀ k₀}
    have hS : S.Nonempty := ⟨toPairLex a₀ k₀, rfl⟩
    let p₀ : PairLex r N := wellFounded_lt.min S hS
    have hp₀_mem : p₀ ∈ S := wellFounded_lt.min_mem S hS
    refine ⟨(ofLex p₀).1, ofLex (ofLex p₀).2, ?_, hp₀_mem⟩
    intro a' k' hEq
    by_contra hnotle
    rw [not_le] at hnotle
    have hp'_mem : toPairLex a' k' ∈ S := by
      change phi u h a' k' = phi u h a₀ k₀
      exact hEq.trans hp₀_mem
    have hp₀_eq : toPairLex (ofLex p₀).1 (ofLex (ofLex p₀).2) = p₀ := rfl
    rw [hp₀_eq] at hnotle
    exact wellFounded_lt.not_lt_min S hp'_mem hnotle

private theorem minFib_inj {ℓ r N : ℕ} {u : Fin r → Fin ℓ → ℤ} {h : Fin N → Fin ℓ → ℤ}
    {a₁ a₂ : Fin r} {k₁ k₂ : Fin N → ℕ}
    (hk₁ : k₁ ∈ minFib u h a₁) (hk₂ : k₂ ∈ minFib u h a₂)
    (heq : phi u h a₁ k₁ = phi u h a₂ k₂) : a₁ = a₂ ∧ k₁ = k₂ := by
  have h1 : toPairLex a₁ k₁ ≤ toPairLex a₂ k₂ := hk₁ a₂ k₂ heq.symm
  have h2 : toPairLex a₂ k₂ ≤ toPairLex a₁ k₁ := hk₂ a₁ k₁ heq
  exact toPairLex_inj (le_antisymm h1 h2)

private theorem minFib_isLowerSet {ℓ r N : ℕ} (u : Fin r → Fin ℓ → ℤ)
    (h : Fin N → Fin ℓ → ℤ) (a : Fin r) : IsLowerSet (minFib u h a) := by
  intro k k₁ hle hk a' k' hEq
  by_contra hnotle
  rw [not_le] at hnotle
  let e : Fin N → ℕ := fun j => k j - k₁ j
  have hke : k₁ + e = k := by
    ext j
    exact Nat.add_sub_of_le (hle j)
  have hphi : phi u h a' (k' + e) = phi u h a k := by
    rw [phi_add, hEq, ← phi_add, hke]
  have hlt : toPairLex a' (k' + e) < toPairLex a k := by
    rw [← hke]
    exact toPairLex_add_lt hnotle
  exact not_lt_of_ge (hk a' (k' + e) hphi) hlt

/-! ## Step 5: Stanley decomposition of downward-closed subsets of `Fin N → ℕ` -/

private def natBox {N : ℕ} (c : Fin N → ℕ) (J : Finset (Fin N)) : Set (Fin N → ℕ) :=
  {k | ∀ j, if j ∈ J then c j ≤ k j else k j = c j}

private theorem antitone_isLowerSet_eventually_const {N : ℕ}
    (K : ℕ → Set (Fin N → ℕ)) (hlower : ∀ t, IsLowerSet (K t)) (hanti : Antitone K) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, K t = K t₀ := by
  by_contra hnot
  push Not at hnot
  have hstep : ∀ m : ℕ, ∃ t : ℕ, m < t ∧ ∃ x : Fin N → ℕ, x ∈ K m ∧ x ∉ K t := by
    intro m
    rcases hnot m with ⟨t, hmt, hne⟩
    have hlt : m < t := lt_of_le_of_ne hmt (fun h => hne (h ▸ rfl))
    have hsub : K t ⊆ K m := hanti hmt
    have hdiff : (K m \ K t).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      exact hne (subset_antisymm hsub hemp)
    rcases hdiff with ⟨x, hxm, hxt⟩
    exact ⟨t, hlt, x, hxm, hxt⟩
  let nextT (m : ℕ) : ℕ := (hstep m).choose
  have hnext_lt (m : ℕ) : m < nextT m := (hstep m).choose_spec.1
  let τ : ℕ → ℕ := Nat.rec 0 (fun _ prev => nextT prev)
  have hτ_succ : ∀ n, τ n < τ (n + 1) := fun n => hnext_lt (τ n)
  have hτ_strictMono : StrictMono τ := strictMono_nat_of_lt_succ hτ_succ
  let x : ℕ → (Fin N → ℕ) := fun n => ((hstep (τ n)).choose_spec.2).choose
  have hx_mem : ∀ n, x n ∈ K (τ n) := fun n => ((hstep (τ n)).choose_spec.2).choose_spec.1
  have hx_notMem : ∀ n, x n ∉ K (τ (n + 1)) := fun n => ((hstep (τ n)).choose_spec.2).choose_spec.2
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le (α := Fin N → ℕ) x
  have hτle : τ (m + 1) ≤ τ n := hτ_strictMono.monotone (Nat.succ_le_of_lt hmn)
  have hxn_in : x n ∈ K (τ (m + 1)) := hanti hτle (hx_mem n)
  have hxm_in : x m ∈ K (τ (m + 1)) := hlower (τ (m + 1)) hle hxn_in
  exact hx_notMem m hxm_in

private theorem mem_natBox_snoc_fixed {N : ℕ} (c : Fin N → ℕ) (J : Finset (Fin N)) (t : ℕ)
    (k : Fin (N + 1) → ℕ) :
    k ∈ natBox (Fin.snoc c t) (J.map Fin.castSuccEmb) ↔
      Fin.init k ∈ natBox c J ∧ k (Fin.last N) = t := by
  simp only [natBox, mem_ofPred_eq]
  constructor
  · intro hk
    refine ⟨fun j => ?_, ?_⟩
    · have h1 := hk j.castSucc
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right,
        Fin.snoc_castSucc] at h1
      simpa [Fin.init] using h1
    · have h2 := hk (Fin.last N)
      have hnot : Fin.last N ∉ J.map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      simpa [hnot, Fin.snoc_last] using h2
  · rintro ⟨hinit, hlast⟩
    refine Fin.lastCases ?_ (fun j => ?_)
    · have hnot : Fin.last N ∉ J.map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      simpa [hnot, Fin.snoc_last] using hlast
    · have h1 := hinit j
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right,
        Fin.snoc_castSucc]
      simpa [Fin.init] using h1

private theorem mem_natBox_snoc_ge {N : ℕ} (c : Fin N → ℕ) (J : Finset (Fin N)) (t₀ : ℕ)
    (k : Fin (N + 1) → ℕ) :
    k ∈ natBox (Fin.snoc c t₀) (insert (Fin.last N) (J.map Fin.castSuccEmb)) ↔
      Fin.init k ∈ natBox c J ∧ t₀ ≤ k (Fin.last N) := by
  simp only [natBox, mem_ofPred_eq]
  constructor
  · intro hk
    refine ⟨fun j => ?_, ?_⟩
    · have h1 := hk j.castSucc
      have hne : j.castSucc ≠ Fin.last N := Fin.castSucc_ne_last j
      simp only [Finset.mem_insert, hne, false_or, Finset.mem_map, Fin.castSuccEmb_apply,
        Fin.castSucc_inj, exists_eq_right, Fin.snoc_castSucc] at h1
      simpa [Fin.init] using h1
    · have h2 := hk (Fin.last N)
      simpa [Fin.snoc_last] using h2
  · rintro ⟨hinit, hlast⟩
    refine Fin.lastCases ?_ (fun j => ?_)
    · simpa [Fin.snoc_last] using hlast
    · have h1 := hinit j
      have hne : j.castSucc ≠ Fin.last N := Fin.castSucc_ne_last j
      simp only [Finset.mem_insert, hne, false_or, Finset.mem_map, Fin.castSuccEmb_apply,
        Fin.castSucc_inj, exists_eq_right, Fin.snoc_castSucc]
      simpa [Fin.init] using h1

private theorem list_pairwise_flatMap {α β : Type*} {R : β → β → Prop}
    (l : List α) (f : α → List β)
    (hf : ∀ a ∈ l, (f a).Pairwise R)
    (hcross : l.Pairwise fun a₁ a₂ => ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, R b₁ b₂) :
    (l.flatMap f).Pairwise R := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.pairwise_append]
    rw [List.pairwise_cons] at hcross
    refine ⟨hf a (by simp), ih (fun x hx => hf x (by simp [hx])) hcross.2, ?_⟩
    intro b₁ hb₁ b₂ hb₂
    rw [List.mem_flatMap] at hb₂
    rcases hb₂ with ⟨a₂, ha₂, hb₂⟩
    exact hcross.1 a₂ ha₂ b₁ hb₁ b₂ hb₂

private theorem isLowerSet_stanley_decomp :
    ∀ (N : ℕ) (K : Set (Fin N → ℕ)), IsLowerSet K →
      ∃ L : List ((Fin N → ℕ) × Finset (Fin N)),
        K = (⋃ p ∈ L, natBox p.1 p.2) ∧
        L.Pairwise fun p q => Disjoint (natBox p.1 p.2) (natBox q.1 q.2)
  | 0, K, _ => by
    by_cases hK : K.Nonempty
    · rcases hK with ⟨x₀, hx₀⟩
      refine ⟨[(0, ∅)], ?_, by simp⟩
      ext k
      have hk : k = x₀ := Subsingleton.elim k x₀
      simp [hk, hx₀, natBox]
    · rw [Set.not_nonempty_iff_eq_empty] at hK
      refine ⟨[], ?_, by simp⟩
      simp [hK]
  | N + 1, K, hK => by
    let slice (t : ℕ) : Set (Fin N → ℕ) := {x | Fin.snoc x t ∈ K}
    have hlower : ∀ t, IsLowerSet (slice t) := by
      intro t x y hyx hx
      change Fin.snoc y t ∈ K
      refine hK ?_ hx
      refine Fin.lastCases ?_ (fun j => ?_)
      · simp
      · simpa using hyx j
    have hanti : Antitone slice := by
      intro t₁ t₂ ht x hx
      change Fin.snoc x t₁ ∈ K
      refine hK ?_ hx
      refine Fin.lastCases ?_ (fun j => ?_)
      · simpa using ht
      · simp
    rcases antitone_isLowerSet_eventually_const slice hlower hanti with ⟨t₀, ht₀⟩
    have hIH : ∀ t : ℕ, ∃ L : List ((Fin N → ℕ) × Finset (Fin N)),
        slice t = (⋃ p ∈ L, natBox p.1 p.2) ∧
        L.Pairwise fun p q => Disjoint (natBox p.1 p.2) (natBox q.1 q.2) :=
      fun t => isLowerSet_stanley_decomp N (slice t) (hlower t)
    choose L hL_eq hL_disj using hIH
    let liftFixed (t : ℕ) (p : (Fin N → ℕ) × Finset (Fin N)) :
        (Fin (N + 1) → ℕ) × Finset (Fin (N + 1)) :=
      (Fin.snoc p.1 t, p.2.map Fin.castSuccEmb)
    let liftGe (p : (Fin N → ℕ) × Finset (Fin N)) :
        (Fin (N + 1) → ℕ) × Finset (Fin (N + 1)) :=
      (Fin.snoc p.1 t₀, insert (Fin.last N) (p.2.map Fin.castSuccEmb))
    let Lfixed : List ((Fin (N + 1) → ℕ) × Finset (Fin (N + 1))) :=
      (List.range t₀).flatMap fun t => (L t).map (liftFixed t)
    let Lge : List ((Fin (N + 1) → ℕ) × Finset (Fin (N + 1))) :=
      (L t₀).map liftGe
    refine ⟨Lfixed ++ Lge, ?_, ?_⟩
    · ext k
      have hk_snoc : Fin.snoc (Fin.init k) (k (Fin.last N)) = k := Fin.snoc_init_self k
      have hk_mem : k ∈ K ↔ Fin.init k ∈ slice (k (Fin.last N)) := by
        simp only [slice, mem_ofPred_eq, hk_snoc]
      rw [hk_mem]
      simp only [mem_iUnion, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
        exists_prop, Lfixed, Lge]
      constructor
      · intro hinit
        by_cases hlt : k (Fin.last N) < t₀
        · rw [hL_eq (k (Fin.last N)), mem_iUnion₂] at hinit
          rcases hinit with ⟨p, hpL, hpbox⟩
          refine ⟨liftFixed (k (Fin.last N)) p, Or.inl ⟨k (Fin.last N), hlt, p, hpL, rfl⟩, ?_⟩
          exact (mem_natBox_snoc_fixed p.1 p.2 (k (Fin.last N)) k).mpr ⟨hpbox, rfl⟩
        · have hge : t₀ ≤ k (Fin.last N) := Nat.le_of_not_lt hlt
          rw [ht₀ (k (Fin.last N)) hge, hL_eq t₀, mem_iUnion₂] at hinit
          rcases hinit with ⟨p, hpL, hpbox⟩
          refine ⟨liftGe p, Or.inr ⟨p, hpL, rfl⟩, ?_⟩
          exact (mem_natBox_snoc_ge p.1 p.2 t₀ k).mpr ⟨hpbox, hge⟩
      · rintro ⟨q, ⟨t, ht, p, hpL, rfl⟩ | ⟨p, hpL, rfl⟩, hq⟩
        · rcases (mem_natBox_snoc_fixed p.1 p.2 t k).mp hq with ⟨hinit, hlast⟩
          rw [hlast, hL_eq t, mem_iUnion₂]
          exact ⟨p, hpL, hinit⟩
        · rcases (mem_natBox_snoc_ge p.1 p.2 t₀ k).mp hq with ⟨hinit, hlast⟩
          rw [ht₀ (k (Fin.last N)) hlast, hL_eq t₀, mem_iUnion₂]
          exact ⟨p, hpL, hinit⟩
    · rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · refine list_pairwise_flatMap (List.range t₀) (fun t => (L t).map (liftFixed t)) ?_ ?_
        · intro t _
          rw [List.pairwise_map]
          refine (hL_disj t).imp fun {p q} hpq => ?_
          rw [Set.disjoint_left]
          intro k hkp hkq
          exact Set.disjoint_left.mp hpq
            ((mem_natBox_snoc_fixed p.1 p.2 t k).mp hkp).1
            ((mem_natBox_snoc_fixed q.1 q.2 t k).mp hkq).1
        · refine List.pairwise_lt_range.imp fun {t₁ t₂} hlt => ?_
          intro b₁ hb₁ b₂ hb₂
          rw [List.mem_map] at hb₁ hb₂
          rcases hb₁ with ⟨p₁, _, rfl⟩
          rcases hb₂ with ⟨p₂, _, rfl⟩
          rw [Set.disjoint_left]
          intro k hk₁ hk₂
          have h1 := ((mem_natBox_snoc_fixed p₁.1 p₁.2 t₁ k).mp hk₁).2
          have h2 := ((mem_natBox_snoc_fixed p₂.1 p₂.2 t₂ k).mp hk₂).2
          omega
      · rw [List.pairwise_map]
        refine (hL_disj t₀).imp fun {p q} hpq => ?_
        rw [Set.disjoint_left]
        intro k hkp hkq
        exact Set.disjoint_left.mp hpq
          ((mem_natBox_snoc_ge p.1 p.2 t₀ k).mp hkp).1
          ((mem_natBox_snoc_ge q.1 q.2 t₀ k).mp hkq).1
      · intro b₁ hb₁ b₂ hb₂
        simp only [Lfixed, Lge, List.mem_flatMap, List.mem_range, List.mem_map] at hb₁ hb₂
        rcases hb₁ with ⟨t, ht, p₁, _, rfl⟩
        rcases hb₂ with ⟨p₂, _, rfl⟩
        rw [Set.disjoint_left]
        intro k hk₁ hk₂
        have h1 := ((mem_natBox_snoc_fixed p₁.1 p₁.2 t k).mp hk₁).2
        have h2 := ((mem_natBox_snoc_ge p₂.1 p₂.2 t₀ k).mp hk₂).2
        omega

/-! ## Step 6: Images, linear independence, disjointness, and Fact 4.5 -/

private structure LinPiece (ℓ : ℕ) where
  d : ℕ
  v : Fin ℓ → ℤ
  w : Fin d → Fin ℓ → ℤ

private def finEquivOfFinset {N : ℕ} (J : Finset (Fin N)) : Fin J.card ≃ J :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm

private def mkPiece {ℓ r N : ℕ} (u : Fin r → Fin ℓ → ℤ) (h : Fin N → Fin ℓ → ℤ)
    (a : Fin r) (c : Fin N → ℕ) (J : Finset (Fin N)) : LinPiece ℓ where
  d := J.card
  v := phi u h a c
  w := fun ν => h (finEquivOfFinset J ν).1

private theorem sum_fin_card_eq_sum_finset {N : ℕ} {M : Type*} [AddCommMonoid M]
    (J : Finset (Fin N)) (f : Fin N → M) :
    (∑ ν : Fin J.card, f (finEquivOfFinset J ν).1) = ∑ j ∈ J, f j := by
  calc
    (∑ ν : Fin J.card, f (finEquivOfFinset J ν).1)
      = ∑ x : J, f x.1 := Fintype.sum_equiv (finEquivOfFinset J) _ (fun x : J => f x.1) (fun _ => rfl)
    _ = ∑ j ∈ J, f j := Finset.sum_coe_sort J f

private theorem sum_dite_finset_eq_sum_fin_card {N : ℕ} {M : Type*} [AddCommMonoid M]
    (J : Finset (Fin N)) (f : J → M) :
    (∑ j : Fin N, if hj : j ∈ J then f ⟨j, hj⟩ else 0) =
      ∑ ν : Fin J.card, f (finEquivOfFinset J ν) := by
  classical
  calc
    (∑ j : Fin N, if hj : j ∈ J then f ⟨j, hj⟩ else 0)
      = ∑ j ∈ J, if hj : j ∈ J then f ⟨j, hj⟩ else 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj => by simp [hj]
    _ = ∑ x ∈ J.attach, f x := by
        rw [← Finset.sum_attach J (fun j => if hj : j ∈ J then f ⟨j, hj⟩ else 0)]
        refine Finset.sum_congr rfl fun x _ => by simp [x.2]
    _ = ∑ x : J, f x := rfl
    _ = ∑ ν : Fin J.card, f (finEquivOfFinset J ν) :=
        (Fintype.sum_equiv (finEquivOfFinset J) _ _ (fun _ => rfl)).symm

private theorem image_natBox_eq_linSet {ℓ r N : ℕ} (u : Fin r → Fin ℓ → ℤ)
    (h : Fin N → Fin ℓ → ℤ) (a : Fin r) (c : Fin N → ℕ) (J : Finset (Fin N)) :
    (phi u h a) '' natBox c J = linSet (mkPiece u h a c J).v (mkPiece u h a c J).w := by
  classical
  change (phi u h a) '' natBox c J =
    linSet (phi u h a c) (fun ν : Fin J.card => h (finEquivOfFinset J ν).1)
  ext x
  simp only [mem_image, linSet, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨fun ν => k (finEquivOfFinset J ν).1 - c (finEquivOfFinset J ν).1, ?_⟩
    have hsum : (∑ ν : Fin J.card,
        ((k (finEquivOfFinset J ν).1 - c (finEquivOfFinset J ν).1 : ℕ) : ℤ) •
          h (finEquivOfFinset J ν).1) =
        ∑ j ∈ J, ((k j - c j : ℕ) : ℤ) • h j :=
      sum_fin_card_eq_sum_finset J (fun j => ((k j - c j : ℕ) : ℤ) • h j)
    rw [hsum, phi, phi, add_assoc]
    congr 1
    have hJ : (∑ j ∈ J, ((k j - c j : ℕ) : ℤ) • h j) =
        ∑ j : Fin N, if j ∈ J then ((k j - c j : ℕ) : ℤ) • h j else 0 := by
      rw [Finset.sum_ite_mem Finset.univ J, Finset.univ_inter]
    rw [hJ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hkj := hk j
    by_cases hj : j ∈ J
    · simp only [hj, ↓reduceIte] at hkj ⊢
      rw [← add_smul]
      congr 1
      omega
    · simp only [hj, ↓reduceIte] at hkj ⊢
      simp [hkj]
  · rintro ⟨t, rfl⟩
    let k : Fin N → ℕ :=
      fun j => if hj : j ∈ J then c j + t ((finEquivOfFinset J).symm ⟨j, hj⟩) else c j
    refine ⟨k, ?_, ?_⟩
    · intro j
      by_cases hj : j ∈ J <;> simp [k, hj]
    · have hsum : (∑ j : Fin N,
          if hj : j ∈ J then (t ((finEquivOfFinset J).symm ⟨j, hj⟩) : ℤ) • h j else 0) =
          ∑ ν : Fin J.card, (t ν : ℤ) • h (finEquivOfFinset J ν).1 := by
        simpa [Equiv.symm_apply_apply] using
          sum_dite_finset_eq_sum_fin_card J (fun x : J => (t ((finEquivOfFinset J).symm x) : ℤ) • h x.1)
      rw [← hsum, phi, phi, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ J
      · simp only [k, hj, ↓reduceDIte, Nat.cast_add, add_smul]
      · simp only [k, hj, ↓reduceDIte, add_zero]

private theorem linearIndependent_mkPiece {ℓ r N : ℕ} (u : Fin r → Fin ℓ → ℤ)
    (h : Fin N → Fin ℓ → ℤ) (a : Fin r) (c : Fin N → ℕ) (J : Finset (Fin N))
    (hinj : Set.InjOn (phi u h a) (natBox c J)) :
    LinearIndependent ℤ (mkPiece u h a c J).w := by
  classical
  change LinearIndependent ℤ (fun ν : Fin J.card => h (finEquivOfFinset J ν).1)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let kPos : Fin N → ℕ := fun j =>
    if hj : j ∈ J then c j + (g ((finEquivOfFinset J).symm ⟨j, hj⟩)).toNat else c j
  let kNeg : Fin N → ℕ := fun j =>
    if hj : j ∈ J then c j + (-g ((finEquivOfFinset J).symm ⟨j, hj⟩)).toNat else c j
  have hkPos : kPos ∈ natBox c J := fun j => by
    by_cases hj : j ∈ J <;> simp [kPos, hj]
  have hkNeg : kNeg ∈ natBox c J := fun j => by
    by_cases hj : j ∈ J <;> simp [kNeg, hj]
  have hphiEq : phi u h a kPos = phi u h a kNeg := by
    rw [← sub_eq_zero]
    simp only [phi, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_smul]
    have h1 : ∀ j : Fin N, ((kPos j : ℤ) - (kNeg j : ℤ)) • h j =
        if hj : j ∈ J then g ((finEquivOfFinset J).symm ⟨j, hj⟩) • h j else 0 := by
      intro j
      by_cases hj : j ∈ J
      · simp only [kPos, kNeg, hj, ↓reduceDIte, Nat.cast_add, add_sub_add_left_eq_sub,
          Int.toNat_sub_toNat_neg]
      · simp only [kPos, kNeg, hj, ↓reduceDIte, sub_self, zero_smul]
    simp_rw [h1]
    have hsum : (∑ j : Fin N,
        if hj : j ∈ J then g ((finEquivOfFinset J).symm ⟨j, hj⟩) • h j else 0) =
        ∑ ν : Fin J.card, g ν • h (finEquivOfFinset J ν).1 := by
      simpa [Equiv.symm_apply_apply] using
        sum_dite_finset_eq_sum_fin_card J (fun x : J => g ((finEquivOfFinset J).symm x) • h x.1)
    rw [hsum]
    exact hg
  have hkEq : kPos = kNeg := hinj hkPos hkNeg hphiEq
  intro ν
  have hval := congrFun hkEq (finEquivOfFinset J ν).1
  have hj : (finEquivOfFinset J ν).1 ∈ J := (finEquivOfFinset J ν).2
  have hsub : (⟨(finEquivOfFinset J ν).1, hj⟩ : J) = finEquivOfFinset J ν := Subtype.ext rfl
  simp only [kPos, kNeg, hj, ↓reduceDIte, hsub] at hval
  rw [Equiv.symm_apply_apply] at hval
  have hnat : (g ν).toNat = (-g ν).toNat := Nat.add_left_cancel hval
  have := Int.toNat_sub_toNat_neg (g ν)
  omega

/-- **Fact 4.5.** The set of the integral solutions of a finite system of linear equations and
inequalities with integer coefficients and constant terms is a finite disjoint union of sets
`v + ℕ w_1 + ⋯ + ℕ w_d` with `w_1, …, w_d` linearly independent (`d = 0` allowed). -/
theorem fact45 : Fact45 := by
  intro ℓ P hP
  rcases hP with ⟨m, a, rel, c, rfl⟩
  change ∃ (n : ℕ) (d : Fin n → ℕ) (v : Fin n → Fin ℓ → ℤ)
      (w : (i : Fin n) → Fin (d i) → Fin ℓ → ℤ),
      (∀ i, LinearIndependent ℤ (w i)) ∧ solSet a rel c = ⋃ i, linSet (v i) (w i) ∧
      Pairwise fun i j => Disjoint (linSet (v i) (w i)) (linSet (v j) (w j))
  rcases solSet_eq_common_periods a rel c with ⟨r, N, u, h, hsol⟩
  have hcover : solSet a rel c = ⋃ a₀ : Fin r, (phi u h a₀) '' minFib u h a₀ := by
    rw [hsol, iUnion_image_minFib]
  have hdecomp : ∀ a₀ : Fin r, ∃ L : List ((Fin N → ℕ) × Finset (Fin N)),
      minFib u h a₀ = (⋃ p ∈ L, natBox p.1 p.2) ∧
      L.Pairwise fun p q => Disjoint (natBox p.1 p.2) (natBox q.1 q.2) :=
    fun a₀ => isLowerSet_stanley_decomp N (minFib u h a₀) (minFib_isLowerSet u h a₀)
  choose L hL_eq hL_disj using hdecomp
  let pieces : List (LinPiece ℓ) :=
    (List.finRange r).flatMap fun a₀ => (L a₀).map fun p => mkPiece u h a₀ p.1 p.2
  have hbox_sub : ∀ (a₀ : Fin r) (p : (Fin N → ℕ) × Finset (Fin N)),
      p ∈ L a₀ → natBox p.1 p.2 ⊆ minFib u h a₀ := by
    intro a₀ p hp k hk
    rw [hL_eq a₀, mem_iUnion₂]
    exact ⟨p, hp, hk⟩
  have hli : ∀ q ∈ pieces, LinearIndependent ℤ q.w := by
    intro q hq
    simp only [pieces, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hq
    rcases hq with ⟨a₀, p, hpL, rfl⟩
    refine linearIndependent_mkPiece u h a₀ p.1 p.2 fun k₁ hk₁ k₂ hk₂ heq => ?_
    exact (minFib_inj (hbox_sub a₀ p hpL hk₁) (hbox_sub a₀ p hpL hk₂) heq).2
  have hunion : solSet a rel c = ⋃ q ∈ pieces, linSet q.v q.w := by
    rw [hcover]
    ext x
    simp only [mem_iUnion, mem_image, pieces, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map, exists_prop]
    constructor
    · rintro ⟨a₀, k, hk, rfl⟩
      rw [hL_eq a₀, mem_iUnion₂] at hk
      rcases hk with ⟨p, hpL, hkp⟩
      refine ⟨mkPiece u h a₀ p.1 p.2, ⟨a₀, p, hpL, rfl⟩, ?_⟩
      rw [← image_natBox_eq_linSet]
      exact ⟨k, hkp, rfl⟩
    · rintro ⟨q, ⟨a₀, p, hpL, rfl⟩, hxq⟩
      rw [← image_natBox_eq_linSet] at hxq
      rcases hxq with ⟨k, hkp, rfl⟩
      exact ⟨a₀, k, hbox_sub a₀ p hpL hkp, rfl⟩
  have hdisj : pieces.Pairwise fun q₁ q₂ => Disjoint (linSet q₁.v q₁.w) (linSet q₂.v q₂.w) := by
    refine list_pairwise_flatMap (List.finRange r)
      (fun a₀ => (L a₀).map fun p => mkPiece u h a₀ p.1 p.2) ?_ ?_
    · intro a₀ _
      rw [List.pairwise_map]
      refine (hL_disj a₀).imp_of_mem fun {p₁ p₂} hp₁ hp₂ hp => ?_
      rw [← image_natBox_eq_linSet, ← image_natBox_eq_linSet, Set.disjoint_left]
      rintro x ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, heq⟩
      have hk12 := (minFib_inj (hbox_sub a₀ p₁ hp₁ hk₁) (hbox_sub a₀ p₂ hp₂ hk₂) heq.symm).2
      exact Set.disjoint_left.mp hp hk₁ (hk12 ▸ hk₂)
    · refine (List.nodup_finRange r).imp fun {a₁ a₂} hne => ?_
      intro q₁ hq₁ q₂ hq₂
      rw [List.mem_map] at hq₁ hq₂
      rcases hq₁ with ⟨p₁, hp₁, rfl⟩
      rcases hq₂ with ⟨p₂, hp₂, rfl⟩
      rw [← image_natBox_eq_linSet, ← image_natBox_eq_linSet, Set.disjoint_left]
      rintro x ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, heq⟩
      have ha12 := (minFib_inj (hbox_sub a₁ p₁ hp₁ hk₁) (hbox_sub a₂ p₂ hp₂ hk₂) heq.symm).1
      exact hne ha12
  refine ⟨pieces.length, fun i => pieces[i].d, fun i => pieces[i].v, fun i => pieces[i].w,
    ?_, ?_, ?_⟩
  · intro i
    exact hli pieces[i] (List.getElem_mem _)
  · rw [hunion]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨q, hq, hx⟩
      rw [List.mem_iff_getElem] at hq
      rcases hq with ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨pieces[i], List.getElem_mem _, hx⟩
  · intro i j hij
    rw [List.pairwise_iff_getElem] at hdisj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hdisj i.1 j.1 i.2 j.2 hlt
    · exact (hdisj j.1 i.1 j.2 i.2 hgt).symm

end SpecializingHK.PaperII.Section4
