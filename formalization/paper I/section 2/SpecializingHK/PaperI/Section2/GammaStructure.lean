import SpecializingHK.PaperI.Section2.Setting
import Section3.GammaProjection
import Section3.MeanInBalls
import FubiniTheorems.Decomposition.GammaQEFiniteLaws
import FubiniTheorems.Decomposition.VFFieldSubstructure
import FubiniTheorems.Prerequisites.Grothendieck.ResidueGammaTupleColumns
import FubiniTheorems.Prerequisites.Grothendieck.RVRawPredicates
import FubiniTheorems.Prerequisites.Grothendieck.TensorPresentationContext
import «section 2».GammaStableEmbedding

/-!
# Fact 2.14: residue/value orthogonality and the structure induced on `Γ`

(1) If `U` is a definable set in `RV` with `vrv(U)` finite, every definable function `U → Γ`
has finite image (Hrushovski–Kazhdan, §2.1 and Lemma 3.10).

(2) `Γ` is stably embedded, with the induced structure of a divisible ordered abelian group: a
subset of `Γ^k` is definable over a substructure `N` if and only if it is a Boolean combination of
half-spaces `{γ | ∏ γ_i^{m_i} ≤ δ}` with `m ∈ ℤ^k` and `δ ∈ Γ(N)` (in the paper's additive
notation `Σ m_i γ_i ≤ δ`), that is, a set definable in `(Γ, +, <)` with parameters from
`Γ(N) ⊆ ℚ ⊗ Γ(N)`.

(3) A function `X ⊆ Γ^m → Γ^l` definable over a substructure `N` is piecewise rational-affine, with
homogeneous pieces and forms in the parameter-free case; a parameter-free definable subset of `Γ^m`
is a finite union of solution sets of finite homogeneous integer linear systems.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open scoped BigOperators

namespace SpecializingHK.PaperI.Section2

private theorem rv_same_value_definable {M : Type} [sM : LRV.Structure M] [M ⊨ Axioms.ACVF]
    (P : Set M) {n : ℕ} (i j : Fin n) :
    DefinableOver P (fun _ => .rv)
      {z | (∀ k, iRV (z k)) ∧ iLe (z i) (z j) ∧ iLe (z j) (z i)} := by
  let V : Set (Fin n → M) :=
    {z | (∀ k, iRV (z k)) ∧ @iLe M sM (z i) (z j) ∧ @iLe M sM (z j) (z i)}
  change DefinableOver P (fun _ => .rv) V
  apply (definableOver_iff_normalized_raw P _ V).mpr
  refine ⟨?_, fun _ hz => hz.1⟩
  have hsort := ((definableOver_iff_normalized_raw P (fun _ : Fin n => .rv) _).mp
    (sortedUniverse_definable P (fun _ : Fin n => .rv))).1
  let K := CanonicalStructure.normalize (M := M)
  let T : Set (Fin n → M) := {z | @iLe M K (z i) (z j) ∧ @iLe M K (z j) (z i)}
  have hle : @Set.Definable M P LRV K (Fin n) T :=
    @DiamondIntegral.Section3.rvRaw_same_value_definable M (Fin n) K _ P
      (fun z => z i) (fun z => z j) (@Set.DefinableFun.proj M LRV K (Fin n) P i)
      (@Set.DefinableFun.proj M LRV K (Fin n) P j)
  suffices V = sortedUniverse (fun _ : Fin n => .rv) ∩ T by
    rw [this]
    exact @Set.Definable.inter M P LRV K (Fin n) _ _ hsort hle
  refine Set.ext fun z => ?_
  change ((∀ k, iRV (z k)) ∧ @iLe M sM (z i) (z j) ∧ @iLe M sM (z j) (z i)) ↔
    ((∀ k, iRV (z k)) ∧ @iLe M K (z i) (z j) ∧ @iLe M K (z j) (z i))
  exact and_congr_right fun hz => (and_congr
    (@rv_le_normalize M sM (z i) (z j) (hz i) (hz j))
    (@rv_le_normalize M sM (z j) (z i) (hz j) (hz i))).symm

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **Fact 2.14 (1)**: a definable function on a definable set `U ⊆ RV^n` with finitely many
values `vrv(u)` has finite image. The function is given by its graph `R`, a definable relation
between `RV^n` and `Γ^m` (over the base `S`, with its Γ-names `Γ(S)`). -/
theorem finite_image_of_finite_values (S : PaperBase M) {n m : ℕ}
    (U : Set (Fin n → M))
    (hU : DefinableOverBase S.toGammaGroundContext.base (fun _ => .rv) U)
    (hfin : ({γ | ∃ u ∈ U, ∃ h : ∀ i, iRV (u i), γ = fun i => Values.vrv ⟨u i, h i⟩} :
      Set (Fin n → Values.GammaTop (M := M))).Finite)
    (h : (Fin n → M) → Fin m → Γ M)
    (hh : DiamondIntegral.Section3.mixedGammaTupleDefinable S.toGammaGroundContext.base
      (fun u γ => u ∈ U ∧ h u = γ)) :
    (h '' U).Finite := by
  have hsort : ∀ u ∈ U, ∀ i, iRV (u i) := by
    obtain ⟨_, _, _, hdef⟩ := hU
    exact hdef.proper
  let B := S.toGammaGroundContext.base
  let F : Set (Fin n → Values.GammaTop (M := M)) :=
    {γ | ∃ u ∈ U, ∃ hu : ∀ i, iRV (u i), γ = fun i => Values.vrv ⟨u i, hu i⟩}
  change F.Finite at hfin
  let D (i : Fin n) : Set M :=
    {x | ∃ hx : iRV x, Values.vrv ⟨x, hx⟩ ∈ (fun γ => γ i) '' F}
  have hD (i : Fin n) : DefinableAtBase B .rv (D i) := by
    -- Append an RV point of the same value as coordinate i, then project onto it.
    let G : Set (Fin (n + 1) → M) := {w | (∀ k, iRV (w k)) ∧
      iLe (w (Fin.last n)) (w i.castSucc) ∧ iLe (w i.castSucc) (w (Fin.last n))}
    have hG : DefinableOver B.real (fun _ => .rv) G :=
      rv_same_value_definable B.real (Fin.last n) i.castSucc
    have hExt := hU.inter_real_preimage (fun _ => .rv) G hG Fin.castSucc
    have hProj := hExt.image_real (fun _ : Fin 1 => Fin.last n)
    change DefinableOverBase B (fun _ : Fin 1 => .rv) {z | z 0 ∈ D i}
    suffices {z : Fin 1 → M | z 0 ∈ D i} =
        (fun w => w ∘ (fun _ : Fin 1 => Fin.last n)) '' {w | w ∘ Fin.castSucc ∈ U ∧ w ∈ G} by
      rw [this]
      exact hProj
    refine Set.ext fun z => ?_
    constructor
    · rintro ⟨hz, ⟨_, ⟨u, hu, huRV, rfl⟩, heq⟩⟩
      have hle := (Values.vrv_eq_iff ⟨z 0, hz⟩ ⟨u i, huRV i⟩).mp heq.symm
      refine ⟨Fin.snoc u (z 0), ⟨?_, ?_⟩, ?_⟩
      · simpa only [Fin.snoc_comp_castSucc] using hu
      · refine ⟨?_, ?_⟩
        · intro k
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simpa only [Fin.snoc_last] using hz
          · simpa only [Fin.snoc_castSucc] using huRV j
        · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using
            (show iLe (z 0) (u i) ∧ iLe (u i) (z 0) from hle)
      · funext j
        simp only [Function.comp_apply, Fin.snoc_last, Subsingleton.elim j 0]
    · rintro ⟨w, ⟨hu, hw, hle⟩, hz⟩
      have hz₀ : w (Fin.last n) = z 0 := congrFun hz 0
      change z 0 ∈ D i
      rw [← hz₀]
      refine ⟨hw (Fin.last n), ⟨_, ⟨w ∘ Fin.castSucc, hu, fun j => hw j.castSucc, rfl⟩, ?_⟩⟩
      exact ((Values.vrv_eq_iff ⟨w (Fin.last n), hw (Fin.last n)⟩
        ⟨w i.castSucc, hw i.castSucc⟩).mpr hle).symm
  have hvalues (i : Fin n) :
      (Values.vrv '' {t : CanonicalRV.RVSort M | t.val ∈ D i}).Finite := by
    refine (hfin.image (fun γ => γ i)).subset ?_
    rintro _ ⟨t, ⟨ht, hmem⟩, rfl⟩
    exact hmem
  have hsub (u : Fin n → M) (hu : u ∈ U) (i : Fin n) : u i ∈ D i :=
    ⟨hsort u hu i, ⟨_, ⟨u, hu, hsort u hu, rfl⟩, rfl⟩⟩
  let R := fun u γ => u ∈ U ∧ h u = γ
  have hcols := DiamondIntegral.Section3.residue_gamma_tuple_finite_columns
    S.uncountable.le S.saturated S.model00 B S.small S.toGammaGroundContext.small_gamma
    S.toGammaGroundContext.nontrivial_definable_gamma R hh (fun u _ hr => hsort u hr.1)
    U hU D hD hvalues hsub
  -- On U the graph column at u is the singleton {h u}.
  refine Set.Finite.of_injOn (f := fun γ => ({γ} : Set (Fin m → Γ M)))
    ?_ Set.singleton_injective.injOn hcols
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨u, hu, ?_⟩
  ext γ
  change (u ∈ U ∧ h u = γ) ↔ γ ∈ ({h u} : Set (Fin m → Γ M))
  rw [Set.mem_singleton_iff, and_iff_right hu, eq_comm]

private theorem substructureValues_eq_valueGroup (N : LRV.Substructure M) :
    DiamondIntegral.Section2.GammaStable.substructureValues N = valueGroup (N : Set M) := by
  open DiamondIntegral.Section2 in
  have hzero : rvZero M = (0 : CanonicalRV.RVSort M) :=
    Subtype.ext RVOperations.zero_val.symm
  ext γ
  constructor
  · rintro ⟨t, ht, ht₀, hγ⟩
    refine ⟨⟨t, by simpa only [hzero] using ht₀⟩, ht, Subtype.ext ?_⟩
    rw [DiamondIntegral.Section2.rvFiniteValue_val]
    exact hγ
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.val, ht, by simpa only [hzero] using t.property,
      (DiamondIntegral.Section2.rvFiniteValue_val t).symm⟩

private theorem halfspaceBoolean_mono {k : ℕ} {Δ₁ Δ₂ : Set (Γ M)} (hsub : Δ₁ ⊆ Δ₂)
    {X : Set (Fin k → Γ M)}
    (hX : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean Δ₁ X) :
    DiamondIntegral.Section2.GammaStable.HalfspaceBoolean Δ₂ X := by
  induction hX with
  | halfspace m δ hδ => exact .halfspace m δ (hsub hδ)
  | compl _ ih => exact ih.compl
  | inter _ _ ihX ihY => exact ihX.inter ihY
  | univ => exact .univ

/-- **Fact 2.14 (2)** (forward direction): stable embeddedness of `Γ` with the half-space
description. A subset of `Γ^k` definable over a substructure `N` is a Boolean combination of
half-spaces with constants from the value group `Γ(N)`. -/
theorem halfspaceBoolean_of_definable (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) (N : LRV.Substructure M) {k : ℕ}
    (X : Set (Fin k → Γ M))
    (hX : (N : Set M).Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet X)) :
    DiamondIntegral.Section2.GammaStable.HalfspaceBoolean (valueGroup (N : Set M)) X := by
  obtain ⟨A₀, hA₀, hX₀⟩ := Set.definable_iff_finitely_definable.mp hX
  have hsmall : Cardinal.mk (A₀ : Set M) < S.κ :=
    (Cardinal.lt_aleph0_of_finite (A₀ : Set M)).trans S.uncountable
  have h := DiamondIntegral.Section2.GammaStable.gamma_stably_embedded hc
    S.uncountable S.saturated S.homogeneous (A₀ : Set M) hsmall X hX₀
  refine halfspaceBoolean_mono ?_ h
  rw [substructureValues_eq_valueGroup]
  have hle : Substructure.closure LRV (A₀ : Set M) ≤ N := Substructure.closure_le.mpr hA₀
  rintro γ ⟨t, ht, rfl⟩
  exact ⟨t, hle ht, rfl⟩

/-- **Fact 2.14 (2)** (converse): every Boolean combination of half-spaces with constants from the
value group `Γ(N)` is `N`-definable (via its RV-code preimage). -/
theorem definable_of_halfspaceBoolean (N : LRV.Substructure M) {k : ℕ}
    {X : Set (Fin k → Γ M)}
    (hX : DiamondIntegral.Section2.GammaStable.HalfspaceBoolean (valueGroup (N : Set M)) X) :
    (N : Set M).Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet X) := by
  rw [← substructureValues_eq_valueGroup N] at hX
  exact hX.codeSet_definable N

/-- **Fact 2.14 (2)**: stable embeddedness of `Γ` and exactness of its induced DOAG structure.
A subset of `Γ^k` is definable over a substructure `N` if and only if it is a Boolean combination
of half-spaces with constants from the value group `Γ(N)`. -/
theorem definable_iff_halfspaceBoolean (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) (N : LRV.Substructure M) {k : ℕ}
    (X : Set (Fin k → Γ M)) :
    (N : Set M).Definable LRV (DiamondIntegral.Section2.GammaStable.codeSet X) ↔
      DiamondIntegral.Section2.GammaStable.HalfspaceBoolean (valueGroup (N : Set M)) X :=
  ⟨halfspaceBoolean_of_definable hc S N X, definable_of_halfspaceBoolean N⟩

open DiamondIntegral.Section2.GammaStable

open DiamondIntegral.Section2 (RV rvZero rvFiniteValue rvFiniteValue_val) in
private def substructureValueSubgroup (N : LRV.Substructure M) : Subgroup (Γ M) := by
  have hzero : rvZero M = (0 : CanonicalRV.RVSort M) :=
    Subtype.ext RVOperations.zero_val.symm
  refine { carrier := valueGroup (N : Set M), mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ }
  · rintro _ _ ⟨t, ht, rfl⟩ ⟨u, hu, rfl⟩
    have ht₀ : t.val ≠ 0 := by simpa only [hzero] using t.property
    have hu₀ : u.val ≠ 0 := by simpa only [hzero] using u.property
    refine ⟨⟨t.val * u.val, fun h => mul_ne_zero ht₀ hu₀ (h.trans hzero)⟩, ?_, ?_⟩
    · change (t.val * u.val).val ∈ N
      rw [RVOperations.mul_val]
      exact N.fun_mem Fn.rvMul ![t.val.val, u.val.val] (by intro i; fin_cases i <;> assumption)
    · apply Subtype.ext
      rw [rvFiniteValue_val, Values.gamma_val_mul, rvFiniteValue_val, rvFiniteValue_val]
      exact RVOperations.vrv_mul t.val u.val
  · let one : RV M := ⟨1, by rw [hzero]; exact one_ne_zero⟩
    refine ⟨one, ?_, Subtype.ext ?_⟩
    · change (1 : CanonicalRV.RVSort M).val ∈ N
      rw [RVOperations.one_val]
      exact N.fun_mem Fn.rvOne Fin.elim0 (fun i => i.elim0)
    · rw [rvFiniteValue_val, Values.gamma_val_one]
      exact RVOperations.vrv_one
  · rintro _ ⟨t, ht, rfl⟩
    have ht₀ : t.val ≠ 0 := by simpa only [hzero] using t.property
    refine ⟨⟨t.val⁻¹, fun h => inv_ne_zero ht₀ (h.trans hzero)⟩, ?_, ?_⟩
    · change (t.val⁻¹).val ∈ N
      rw [RVOperations.inv_val]
      exact N.fun_mem Fn.rvInv ![t.val.val] (by intro i; fin_cases i; exact ht)
    · apply Subtype.ext
      rw [rvFiniteValue_val, Values.gamma_val_inv, rvFiniteValue_val]
      exact map_inv₀ RVOperations.vrvHom t.val

private structure GammaEndpoint (Δ : Subgroup (Γ M)) (m : ℕ) where
  p : Fin m → ℤ
  q : ℕ
  q_pos : 0 < q
  c : Δ

private theorem gamma_comparisons_below (y root : Γ M) (hne : y ≠ root) :
    ∃ a < y, ∀ z, a < z → z ≤ y →
      (z ≤ root ↔ y ≤ root) ∧ (root ≤ z ↔ root ≤ y) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨a, ha⟩ := exists_lt y
    exact ⟨a, ha, fun z _ hzy => by
      have hz := hzy.trans_lt hlt
      simp [hz.le, hlt.le, not_le_of_gt hz, not_le_of_gt hlt]⟩
  · exact ⟨root, hgt, fun z hrz _ => by
      simp [hrz.le, hgt.le, not_le_of_gt hrz, not_le_of_gt hgt]⟩

-- Away from the endpoints of its atoms, a Boolean combination has constant membership
-- on a sufficiently short interval immediately below the given fibre point.
private theorem gamma_fibre_endpoints {Δ : Subgroup (Γ M)} {m : ℕ}
    {G : Set (Fin (m + 1) → Γ M)} (hG : HalfspaceBoolean (Δ : Set (Γ M)) G) :
    ∃ E : List (GammaEndpoint Δ m), ∀ (x : Fin m → Γ M) (y : Γ M),
      (∀ e ∈ E, y ^ e.q ≠ (e.c : Γ M) * ∏ i, x i ^ e.p i) →
      ∃ a < y, ∀ z, a < z → z ≤ y → (Fin.snoc x z ∈ G ↔ Fin.snoc x y ∈ G) := by
  induction hG with
  | halfspace w δ hδ =>
    have hsplit (x : Fin m → Γ M) (z : Γ M) :
        (∏ i, Fin.snoc x z i ^ w i) = (∏ i, x i ^ w i.castSucc) * z ^ w (Fin.last m) := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    cases hb : w (Fin.last m) with
    | ofNat n =>
      by_cases hn : n = 0
      · refine ⟨[], fun x y _ => ?_⟩
        obtain ⟨a, ha⟩ := exists_lt y
        exact ⟨a, ha, fun z _ _ => by simp [hsplit, hb, hn]⟩
      · let e : GammaEndpoint Δ m := ⟨fun i => -w i.castSucc, n, Nat.pos_of_ne_zero hn, ⟨δ, hδ⟩⟩
        refine ⟨[e], fun x y hne => ?_⟩
        obtain ⟨root, hr⟩ := Values.gamma_pow_surjective n hn
          ((e.c : Γ M) * ∏ i, x i ^ e.p i)
        have hle (z : Γ M) :
            (∏ i, Fin.snoc x z i ^ w i) ≤ δ ↔ z ≤ root := by
          rw [hsplit, hb, Int.ofNat_eq_natCast, zpow_natCast, mul_comm,
            ← le_div_iff_mul_le]
          rw [show δ / (∏ i, x i ^ w i.castSucc) = root ^ n by
            simpa only [e, div_eq_mul_inv, zpow_neg, Finset.prod_inv_distrib] using hr.symm]
          exact (pow_left_strictMono hn).le_iff_le
        have hyr : y ≠ root := fun h => hne e (by simp) (h ▸ hr)
        obtain ⟨a, ha, h⟩ := gamma_comparisons_below y root hyr
        exact ⟨a, ha, fun z haz hzy => (hle z).trans ((h z haz hzy).1.trans (hle y).symm)⟩
    | negSucc n =>
      let e : GammaEndpoint Δ m :=
        ⟨fun i => w i.castSucc, n + 1, Nat.succ_pos n, ⟨δ⁻¹, Δ.inv_mem hδ⟩⟩
      refine ⟨[e], fun x y hne => ?_⟩
      obtain ⟨root, hr⟩ := Values.gamma_pow_surjective (n + 1) (Nat.succ_ne_zero n)
        ((e.c : Γ M) * ∏ i, x i ^ e.p i)
      have hle (z : Γ M) :
          (∏ i, Fin.snoc x z i ^ w i) ≤ δ ↔ root ≤ z := by
        rw [hsplit, hb, zpow_negSucc, mul_comm, ← le_div_iff_mul_le,
          ← inv_inv (δ / (∏ i, x i ^ w i.castSucc)), inv_le_inv_iff]
        rw [show (δ / (∏ i, x i ^ w i.castSucc))⁻¹ = root ^ (n + 1) by
          simpa [e, div_eq_mul_inv, mul_comm] using hr.symm]
        exact (pow_left_strictMono (Nat.succ_ne_zero n)).le_iff_le
      have hyr : y ≠ root := fun h => hne e (by simp) (h ▸ hr)
      obtain ⟨a, ha, h⟩ := gamma_comparisons_below y root hyr
      exact ⟨a, ha, fun z haz hzy => (hle z).trans ((h z haz hzy).2.trans (hle y).symm)⟩
  | compl _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨E, fun x y hne => ?_⟩
    obtain ⟨a, ha, h⟩ := hE x y hne
    exact ⟨a, ha, fun z haz hzy => not_congr (h z haz hzy)⟩
  | inter _ _ ihG ihH =>
    obtain ⟨E, hE⟩ := ihG
    obtain ⟨F, hF⟩ := ihH
    refine ⟨E ++ F, fun x y hne => ?_⟩
    obtain ⟨a, ha, hab⟩ := hE x y (fun e he => hne e (List.mem_append_left _ he))
    obtain ⟨b, hb, hbc⟩ := hF x y (fun e he => hne e (List.mem_append_right _ he))
    refine ⟨max a b, max_lt ha hb, fun z hz hzy => ?_⟩
    exact and_congr (hab z ((le_max_left a b).trans_lt hz) hzy)
      (hbc z ((le_max_right a b).trans_lt hz) hzy)
  | univ =>
    refine ⟨[], fun _ y _ => ?_⟩
    obtain ⟨a, ha⟩ := exists_lt y
    exact ⟨a, ha, by simp⟩

-- Raising an atom to the positive power q eliminates the appended root.
private theorem halfspaceBoolean_snoc_root {Δ : Subgroup (Γ M)} {m : ℕ}
    {G : Set (Fin (m + 1) → Γ M)} (hG : HalfspaceBoolean (Δ : Set (Γ M)) G)
    (e : GammaEndpoint Δ m) (g : (Fin m → Γ M) → Γ M)
    (hg : ∀ x, g x ^ e.q = (e.c : Γ M) * ∏ i, x i ^ e.p i) :
    HalfspaceBoolean (Δ : Set (Γ M)) ((fun x => Fin.snoc x (g x)) ⁻¹' G) := by
  induction hG with
  | halfspace w δ hδ =>
    let b := w (Fin.last m)
    let v (i : Fin m) := w i.castSucc * (e.q : ℤ) + e.p i * b
    have hpre : (fun x => Fin.snoc x (g x)) ⁻¹' {z | ∏ i, z i ^ w i ≤ δ} =
        {x | ∏ i, x i ^ v i ≤ δ ^ e.q / (e.c : Γ M) ^ b} := by
      ext x
      change (∏ i, Fin.snoc x (g x) i ^ w i) ≤ δ ↔
        (∏ i, x i ^ v i) ≤ δ ^ e.q / (e.c : Γ M) ^ b
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      let A : Γ M := ∏ i, x i ^ w i.castSucc
      change A * g x ^ b ≤ δ ↔ (∏ i, x i ^ v i) ≤ δ ^ e.q / (e.c : Γ M) ^ b
      have hmono : StrictMono (fun a : Γ M => a ^ e.q) := pow_left_strictMono e.q_pos.ne'
      refine (hmono.le_iff_le (a := A * g x ^ b) (b := δ)).symm.trans ?_
      rw [le_div_iff_mul_le]
      have hp : (∏ i, x i ^ v i) =
          A ^ e.q * (∏ i, x i ^ e.p i) ^ b := by
        simp only [A, v, zpow_add, zpow_mul, Finset.prod_mul_distrib, zpow_natCast,
          Finset.prod_pow, Finset.prod_zpow]
      rw [mul_pow, ← zpow_natCast (g x ^ b), zpow_comm (g x) b (e.q : ℤ), zpow_natCast,
        hg, mul_zpow, hp]
      simp only [mul_left_comm, mul_comm]
    rw [hpre]
    exact .halfspace v _ (Δ.div_mem (Δ.pow_mem hδ _) (Δ.zpow_mem e.c.property _))
  | compl _ ih => exact ih.compl
  | inter _ _ ihG ihH => exact ihG.inter ihH
  | univ => exact .univ

/-- **Fact 2.14, last sentence**, with parameters in a substructure: the graph of
`f` on `X ⊆ Γ^m` is `N`-definable, and on finitely many half-space Boolean pieces covering
`X` it satisfies `f(x)^q = c · ∏ i, x_i^(p_i)`, with `q > 0` and `c ∈ Γ(N)`.
The power equation expresses a rational-affine form in the paper's additive notation. -/
theorem gamma_piecewise_rational_linear (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) (N : LRV.Substructure M) {m : ℕ}
    (X : Set (Fin m → Γ M)) (f : (Fin m → Γ M) → Γ M)
    (hf : (N : Set M).Definable LRV
      (codeSet {z : Fin (m + 1) → Γ M | Fin.init z ∈ X ∧ f (Fin.init z) = z (Fin.last m)})) :
    ∃ (r : ℕ) (p : Fin r → Fin m → ℤ) (q : Fin r → ℕ) (c : Fin r → Γ M)
      (Y : Fin r → Set (Fin m → Γ M)),
      (∀ j, 0 < q j) ∧ (∀ j, c j ∈ valueGroup (N : Set M)) ∧
      (∀ j, HalfspaceBoolean (valueGroup (N : Set M)) (Y j)) ∧
      X ⊆ ⋃ j, Y j ∧ ∀ j, ∀ x ∈ X ∩ Y j, f x ^ q j = c j * ∏ i, x i ^ p j i := by
  classical
  let Δ := substructureValueSubgroup N
  let G : Set (Fin (m + 1) → Γ M) := {z | Fin.init z ∈ X ∧ f (Fin.init z) = z (Fin.last m)}
  have hG : HalfspaceBoolean (Δ : Set (Γ M)) G := halfspaceBoolean_of_definable hc S N G hf
  have hmem (x : Fin m → Γ M) (y : Γ M) : Fin.snoc x y ∈ G ↔ x ∈ X ∧ f x = y := by
    simp [G]
  obtain ⟨E, hE⟩ := gamma_fibre_endpoints hG
  let e (j : Fin E.length) := E.get j
  let Y (j : Fin E.length) : Set (Fin m → Γ M) :=
    {x | ∃ y, Fin.snoc x y ∈ G ∧ y ^ (e j).q = ((e j).c : Γ M) * ∏ i, x i ^ (e j).p i}
  refine ⟨E.length, fun j => (e j).p, fun j => (e j).q, fun j => (e j).c, Y,
    fun j => (e j).q_pos, fun j => (e j).c.property, ?_, ?_, ?_⟩
  · intro j
    have hr (x : Fin m → Γ M) := Values.gamma_pow_surjective (e j).q (e j).q_pos.ne'
      (((e j).c : Γ M) * ∏ i, x i ^ (e j).p i)
    choose g hg using hr
    have hY : Y j = (fun x => Fin.snoc x (g x)) ⁻¹' G := by
      ext x
      constructor
      · rintro ⟨y, hy, hpow⟩
        have heq := (pow_left_strictMono (e j).q_pos.ne').injective (hpow.trans (hg x).symm)
        change Fin.snoc x (g x) ∈ G
        rwa [← heq]
      · intro hx
        exact ⟨g x, hx, hg x⟩
    rw [hY]
    exact halfspaceBoolean_snoc_root hG (e j) g hg
  · intro x hx
    have hfx : Fin.snoc x (f x) ∈ G := (hmem _ _).mpr ⟨hx, rfl⟩
    have hend : ∃ d ∈ E, f x ^ d.q = (d.c : Γ M) * ∏ i, x i ^ d.p i := by
      by_contra! hne
      obtain ⟨a, ha, h⟩ := hE x (f x) hne
      obtain ⟨z, haz, hz⟩ := exists_between ha
      exact hz.ne ((hmem _ _).mp ((h z haz hz.le).mpr hfx)).2.symm
    obtain ⟨d, hd, hpow⟩ := hend
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hd
    exact Set.mem_iUnion.mpr ⟨j, f x, hfx, hpow⟩
  · rintro j x ⟨_, y, hy, hpow⟩
    rw [((hmem _ _).mp hy).2]
    exact hpow

/-- The substructure generated by the empty set has trivial value group in `ACVF(0,0)`. -/
theorem valueGroup_closure_empty (hc : CanonicalStructure.IsCanonical (M := M))
    (h00 : M ⊨ Axioms.ACVF00) :
    valueGroup (Substructure.closure LRV (∅ : Set M) : Set M) = {(1 : Γ M)} := by
  let K := VFType (M := M)
  let : CharZero K := charZero_of_inj_zero fun n hn =>
    not_ne_iff.mp (fun h => Barycentre.natCast_ne_zero h00 n h hn)
  let F := (Rat.castHom K).fieldRange
  let v := Values.presentationValuation (M := M)
  have hnat (n : ℕ) (hn : n ≠ 0) : v (n : K) = 1 :=
    Barycentre.natCast_value_one v Values.presentation_compatible h00 n hn
  have hint (n : ℤ) (hn : n ≠ 0) : v (n : K) = 1 := by
    cases n with
    | ofNat n => exact hnat n (by simpa using hn)
    | negSucc n => rw [Int.cast_negSucc, v.map_neg]; exact hnat (n + 1) (Nat.succ_ne_zero n)
  have hrat (q : ℚ) (hq : q ≠ 0) : v (q : K) = 1 := by
    rw [Rat.cast_def, map_div₀, hint q.num (by simpa using hq), hnat q.den q.den_nz, div_one]
  have hsub : Substructure.closure LRV (∅ : Set M) ≤
      DiamondIntegral.Section5.vfFieldSubstructure hc F :=
    Substructure.closure_le.mpr (Set.empty_subset _)
  apply Set.Subset.antisymm
  · rintro γ ⟨t, ht, rfl⟩
    obtain ⟨a, ha, hat⟩ := (DiamondIntegral.Section5.vfFieldCarrier_rv F t.val).mp (hsub ht)
    obtain ⟨q, rfl⟩ := RingHom.mem_fieldRange.mp ha
    change CanonicalRV.encodedRv (q : K) = t.val at hat
    have hq : q ≠ 0 := by
      intro h
      apply t.property
      rw [← hat, h, Rat.cast_zero]
      exact Subtype.ext ((CanonicalRV.encodedRv_zero_iff _).mpr rfl)
    apply Set.mem_singleton_iff.mpr
    apply Subtype.ext
    rw [DiamondIntegral.Section2.rvFiniteValue_val, ← hat, Values.gamma_val_one,
      ← Values.vf_value_one]
    apply (Values.vf_value_eq_iff v Values.presentation_compatible _ _).mpr
    rw [map_one]
    exact hrat q hq
  · rw [Set.singleton_subset_iff]
    exact (substructureValueSubgroup (Substructure.closure LRV (∅ : Set M))).one_mem

/-- **Fact 2.14, last sentence**, parameter-free case: a function with parameter-free graph
on `X ⊆ Γ^m` is covered by finitely many homogeneous half-space Boolean pieces. On each piece
`f(x)^q = ∏ i, x_i^(p_i)` for a positive integer `q`, expressing a rational linear form. -/
theorem gamma_piecewise_rational_linear_parameterFree (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m : ℕ} (X : Set (Fin m → Γ M)) (f : (Fin m → Γ M) → Γ M)
    (hf : (∅ : Set M).Definable LRV
      (codeSet {z : Fin (m + 1) → Γ M | Fin.init z ∈ X ∧ f (Fin.init z) = z (Fin.last m)})) :
    ∃ (r : ℕ) (p : Fin r → Fin m → ℤ) (q : Fin r → ℕ) (Y : Fin r → Set (Fin m → Γ M)),
      (∀ j, 0 < q j) ∧ (∀ j, HalfspaceBoolean ({1} : Set (Γ M)) (Y j)) ∧
      X ⊆ ⋃ j, Y j ∧ ∀ j, ∀ x ∈ X ∩ Y j, f x ^ q j = ∏ i, x i ^ p j i := by
  obtain ⟨r, p, q, c, Y, hq, hc', hY, hcover, heq⟩ := gamma_piecewise_rational_linear hc S
    (Substructure.closure LRV (∅ : Set M)) X f (hf.mono Substructure.subset_closure)
  rw [valueGroup_closure_empty hc S.model00] at hc' hY
  refine ⟨r, p, q, Y, hq, hY, hcover, fun j x hx => ?_⟩
  simpa only [Set.mem_singleton_iff.mp (hc' j), one_mul] using heq j x hx

open GammaParameters.EndpointLogic in
private theorem gamma_tuple_coordinate_graph_definable {P : Set M} {m l : ℕ}
    (X : Set (Fin m → Γ M)) (f : (Fin m → Γ M) → Fin l → Γ M)
    (hf : P.Definable LRV
      (codeSet {z : Fin (m + l) → Γ M | z ∘ Fin.castAdd l ∈ X ∧
        f (z ∘ Fin.castAdd l) = z ∘ Fin.natAdd m})) (i : Fin l) :
    P.Definable LRV
      (codeSet {z : Fin (m + 1) → Γ M | Fin.init z ∈ X ∧
        f (Fin.init z) i = z (Fin.last m)}) := by
  classical
  let π : Fin (m + 1) → Fin (m + l) := Fin.snoc (Fin.castAdd l) (Fin.natAdd m i)
  convert hf.image_comp π using 1
  ext u
  constructor
  · rintro ⟨hu, hx, hi⟩
    choose t ht hval using fun j => codeValue_surjective (f (Fin.init (GammaSyntax.decode u)) j)
    let v := Function.update t i (u (Fin.last m))
    have hv (j : Fin l) : NonzeroRV (v j) ∧
        codeValue (v j) = f (Fin.init (GammaSyntax.decode u)) j := by
      by_cases hj : j = i
      · subst j
        simpa only [v, Function.update_self, GammaSyntax.decode] using
          And.intro (hu (Fin.last m)) hi.symm
      · simpa only [v, Function.update_of_ne hj] using And.intro (ht j) (hval j)
    refine ⟨Fin.append (Fin.init u) v, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simpa only [Fin.append_left, Fin.init] using hu k.castSucc
      · simpa only [Fin.append_right] using (hv k).1
    · simpa [GammaSyntax.decode, Function.comp_def, Fin.init] using
        (show (fun k => codeValue (u k.castSucc)) ∈ X from hx)
    · funext j
      have hj : f (fun k => codeValue (u k.castSucc)) j = codeValue (v j) := (hv j).2.symm
      simpa [GammaSyntax.decode, Function.comp_def, Fin.init] using hj
    · funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [π, v]
      · simp [π, Fin.init]
  · rintro ⟨w, ⟨hw, hx, hf'⟩, rfl⟩
    refine ⟨fun j => hw (π j), ?_, ?_⟩
    · change (fun k => codeValue (w (π k.castSucc))) ∈ X
      simpa [GammaSyntax.decode, Function.comp_def, π] using hx
    · change f (fun k => codeValue (w (π k.castSucc))) i = codeValue (w (π (Fin.last m)))
      simpa [GammaSyntax.decode, Function.comp_def, π] using congrFun hf' i

/-- **Fact 2.14, last sentence**, for a tuple-valued map. The graph on `X ⊆ Γ^m` is
`N`-definable. On each piece of a finite half-space Boolean cover, every output coordinate
has a rational-affine form, written as a power equation with constant in `Γ(N)`. -/
theorem gamma_piecewise_rational_linear_tuple (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) (N : LRV.Substructure M) {m l : ℕ}
    (X : Set (Fin m → Γ M)) (f : (Fin m → Γ M) → Fin l → Γ M)
    (hf : (N : Set M).Definable LRV
      (codeSet {z : Fin (m + l) → Γ M | z ∘ Fin.castAdd l ∈ X ∧
        f (z ∘ Fin.castAdd l) = z ∘ Fin.natAdd m})) :
    ∃ (r : ℕ) (p : Fin r → Fin l → Fin m → ℤ) (q : Fin r → Fin l → ℕ)
      (c : Fin r → Fin l → Γ M) (Y : Fin r → Set (Fin m → Γ M)),
      (∀ j i, 0 < q j i) ∧ (∀ j i, c j i ∈ valueGroup (N : Set M)) ∧
      (∀ j, HalfspaceBoolean (valueGroup (N : Set M)) (Y j)) ∧
      X ⊆ ⋃ j, Y j ∧ ∀ j, ∀ x ∈ X ∩ Y j, ∀ i, f x i ^ q j i = c j i * ∏ k, x k ^ p j i k := by
  classical
  have hcoord (i : Fin l) := gamma_piecewise_rational_linear hc S N X (fun x => f x i)
    (gamma_tuple_coordinate_graph_definable X f hf i)
  choose r p q c Y hq hc' hY hcover heq using hcoord
  let e := Fintype.equivFin ((i : Fin l) → Fin (r i))
  let Z (j : Fin (Fintype.card ((i : Fin l) → Fin (r i)))) := ⋂ i, Y i (e.symm j i)
  refine ⟨_, fun j i => p i (e.symm j i), fun j i => q i (e.symm j i),
    fun j i => c i (e.symm j i), Z, fun j i => hq i _, fun j i => hc' i _, ?_, ?_, ?_⟩
  · intro j
    simpa only [Set.biInter_univ] using
      HalfspaceBoolean.biInter Set.finite_univ (fun i => Y i (e.symm j i)) (fun i _ => hY i _)
  · intro x hx
    have h (i : Fin l) := Set.mem_iUnion.mp (hcover i hx)
    choose a ha using h
    exact Set.mem_iUnion.mpr ⟨e a, Set.mem_iInter.mpr (by simpa only [e.symm_apply_apply] using ha)⟩
  · intro j x hx i
    exact heq i (e.symm j i) x ⟨hx.1, Set.mem_iInter.mp hx.2 i⟩

/-- **Fact 2.14, last sentence**, for a tuple-valued map with parameter-free graph. The
finite cover uses homogeneous half-spaces, and every output coordinate is given on each
piece by a rational linear form, written as a power equation with constant `1`. -/
theorem gamma_piecewise_rational_linear_tuple_parameterFree
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) {m l : ℕ}
    (X : Set (Fin m → Γ M)) (f : (Fin m → Γ M) → Fin l → Γ M)
    (hf : (∅ : Set M).Definable LRV
      (codeSet {z : Fin (m + l) → Γ M | z ∘ Fin.castAdd l ∈ X ∧
        f (z ∘ Fin.castAdd l) = z ∘ Fin.natAdd m})) :
    ∃ (r : ℕ) (p : Fin r → Fin l → Fin m → ℤ) (q : Fin r → Fin l → ℕ)
      (Y : Fin r → Set (Fin m → Γ M)),
      (∀ j i, 0 < q j i) ∧ (∀ j, HalfspaceBoolean ({1} : Set (Γ M)) (Y j)) ∧
      X ⊆ ⋃ j, Y j ∧ ∀ j, ∀ x ∈ X ∩ Y j, ∀ i, f x i ^ q j i = ∏ k, x k ^ p j i k := by
  obtain ⟨r, p, q, c, Y, hq, hc', hY, hcover, heq⟩ := gamma_piecewise_rational_linear_tuple hc S
    (Substructure.closure LRV (∅ : Set M)) X f (hf.mono Substructure.subset_closure)
  rw [valueGroup_closure_empty hc S.model00] at hc' hY
  refine ⟨r, p, q, Y, hq, hY, hcover, fun j x hx i => ?_⟩
  simpa only [Set.mem_singleton_iff.mp (hc' j i), one_mul] using heq j x hx i

/-- A homogeneous equation or strict inequality with integer coefficients on `Γ^m`. -/
inductive GammaHomogeneousAtom (m : ℕ) where
  | eqOne (a : Fin m → ℤ)
  | oneLt (a : Fin m → ℤ)

/-- A finite conjunction of homogeneous atoms on `Γ^m`. -/
abbrev GammaHomogeneousSystem (m : ℕ) := List (GammaHomogeneousAtom m)

/-- Satisfaction of a homogeneous atom in the multiplicative notation for `Γ`. -/
def GammaHomogeneousAtom.Holds {m : ℕ} (z : Fin m → Γ M) : GammaHomogeneousAtom m → Prop
  | .eqOne a => (∏ i, z i ^ a i) = 1
  | .oneLt a => 1 < ∏ i, z i ^ a i

/-- A tuple satisfies a system when it satisfies every atom in it. -/
def GammaHomogeneousSystem.Holds {m : ℕ} (z : Fin m → Γ M)
    (s : GammaHomogeneousSystem m) : Prop := ∀ a ∈ s, a.Holds z

private theorem gamma_systems_inter {m : ℕ} (z : Fin m → Γ M)
    (A B : List (GammaHomogeneousSystem m)) :
    (∃ s ∈ A.flatMap (fun a => B.map (fun b => a ++ b)), GammaHomogeneousSystem.Holds z s) ↔
      (∃ a ∈ A, GammaHomogeneousSystem.Holds z a) ∧
      (∃ b ∈ B, GammaHomogeneousSystem.Holds z b) := by
  simp only [List.mem_flatMap, List.mem_map, GammaHomogeneousSystem.Holds]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩
    exact ⟨⟨a, ha, fun t ht => h t (List.mem_append_left _ ht)⟩,
      ⟨b, hb, fun t ht => h t (List.mem_append_right _ ht)⟩⟩
  · rintro ⟨⟨a, ha, happ⟩, ⟨b, hb, hbpp⟩⟩
    exact ⟨a ++ b, ⟨a, ha, b, hb, rfl⟩, fun t ht => (List.mem_append.mp ht).elim (happ t) (hbpp t)⟩

private def GammaHomogeneousAtom.negation {m : ℕ} :
    GammaHomogeneousAtom m → List (GammaHomogeneousSystem m)
  | .eqOne a => [ [.oneLt a], [.oneLt (fun i => -a i)] ]
  | .oneLt a => [ [.eqOne a], [.oneLt (fun i => -a i)] ]

private theorem gamma_atom_negation {m : ℕ} (z : Fin m → Γ M) (a : GammaHomogeneousAtom m) :
    (∃ s ∈ a.negation, GammaHomogeneousSystem.Holds z s) ↔ ¬a.Holds z := by
  cases a with
  | eqOne a =>
    simp [GammaHomogeneousAtom.negation, GammaHomogeneousSystem.Holds, GammaHomogeneousAtom.Holds,
      zpow_neg, Finset.prod_inv_distrib, Left.one_lt_inv_iff]
    exact not_congr eq_comm
  | oneLt a =>
    simp [GammaHomogeneousAtom.negation, GammaHomogeneousSystem.Holds, GammaHomogeneousAtom.Holds,
      zpow_neg, Finset.prod_inv_distrib, Left.one_lt_inv_iff, le_iff_lt_or_eq, or_comm]

private theorem gamma_systems_complement {m : ℕ} (A : List (GammaHomogeneousSystem m)) :
    ∃ B : List (GammaHomogeneousSystem m), ∀ z : Fin m → Γ M,
      (∃ s ∈ B, GammaHomogeneousSystem.Holds z s) ↔
        ¬(∃ s ∈ A, GammaHomogeneousSystem.Holds z s) := by
  classical
  induction A with
  | nil => exact ⟨[ [] ], fun z => by simp [GammaHomogeneousSystem.Holds]⟩
  | cons a A ih =>
    obtain ⟨B, hB⟩ := ih
    let C := a.flatMap GammaHomogeneousAtom.negation
    have hC (z : Fin m → Γ M) :
        (∃ s ∈ C, GammaHomogeneousSystem.Holds z s) ↔ ¬GammaHomogeneousSystem.Holds z a := by
      simp only [C, List.mem_flatMap, GammaHomogeneousSystem.Holds, not_forall]
      constructor
      · rintro ⟨s, ⟨t, ht, hs⟩, hz⟩
        exact ⟨t, ht, (gamma_atom_negation z t).mp ⟨s, hs, hz⟩⟩
      · rintro ⟨t, ht, h⟩
        obtain ⟨s, hs, hz⟩ := (gamma_atom_negation z t).mpr h
        exact ⟨s, ⟨t, ht, hs⟩, hz⟩
    refine ⟨C.flatMap (fun c => B.map (fun b => c ++ b)), fun z => ?_⟩
    rw [gamma_systems_inter, hC, hB]
    simp only [List.exists_mem_cons_iff, not_or]

/-- **Fact 2.14, last paragraph**, the parameter-free set description. A Boolean combination
of half-spaces with constant `1` is a finite union of solution sets of systems of homogeneous
integer equations and strict inequalities, using products of powers in multiplicative `Γ`. -/
theorem halfspaceBoolean_one_normalForm {m : ℕ} {X : Set (Fin m → Γ M)}
    (hX : HalfspaceBoolean ({1} : Set (Γ M)) X) :
    ∃ systems : List (GammaHomogeneousSystem m),
      X = {z | ∃ s ∈ systems, GammaHomogeneousSystem.Holds z s} := by
  induction hX with
  | halfspace a δ hδ =>
    obtain rfl : δ = 1 := hδ
    refine ⟨[ [.eqOne a], [.oneLt (fun i => -a i)] ], Set.ext (fun z => ?_)⟩
    simp [GammaHomogeneousSystem.Holds, GammaHomogeneousAtom.Holds, zpow_neg,
      Finset.prod_inv_distrib, Left.one_lt_inv_iff, le_iff_lt_or_eq, or_comm]
  | compl _ ih =>
    obtain ⟨A, rfl⟩ := ih
    obtain ⟨B, hB⟩ := gamma_systems_complement (M := M) A
    exact ⟨B, Set.ext fun z => (hB z).symm⟩
  | inter _ _ ihA ihB =>
    obtain ⟨A, rfl⟩ := ihA
    obtain ⟨B, rfl⟩ := ihB
    exact ⟨A.flatMap (fun a => B.map (fun b => a ++ b)), Set.ext fun z =>
      (gamma_systems_inter z A B).symm⟩
  | univ => exact ⟨[ [] ], Set.ext fun z => by simp [GammaHomogeneousSystem.Holds]⟩

/-- **After Fact 2.14**, parameter-free set description: a subset of `Γ^m` definable without
parameters is a finite union of solution sets of finite systems of homogeneous integer equations
and strict inequalities, written with products of powers in multiplicative `Γ`. -/
theorem gamma_normalForm_parameterFree (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m : ℕ} (X : Set (Fin m → Γ M))
    (hX : (∅ : Set M).Definable LRV (codeSet X)) :
    ∃ systems : List (GammaHomogeneousSystem m),
      X = {z | ∃ s ∈ systems, GammaHomogeneousSystem.Holds z s} := by
  have hhb := halfspaceBoolean_of_definable hc S (Substructure.closure LRV (∅ : Set M)) X
    (hX.mono Substructure.subset_closure)
  rw [valueGroup_closure_empty hc S.model00] at hhb
  exact halfspaceBoolean_one_normalForm hhb

end SpecializingHK.PaperI.Section2
