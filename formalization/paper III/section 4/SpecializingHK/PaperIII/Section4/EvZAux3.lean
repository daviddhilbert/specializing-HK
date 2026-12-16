import SpecializingHK.PaperIII.Section4.EvZAux2

/-!
# Auxiliary lemmas for `Section4.EvZ` (Part 3)

This file proves the two main theorems of Section 4.1–4.2 (Lemmas 4.3 and 4.4) and shows why `evSet`
in `EvZ.lean` reads a coordinate `∞` of a chart as the residue `0` (the condition
`∀ i, γ i = ⊤ → x i = 0`): without it, `ev^ℤ` would not be invariant under isomorphisms of charts.

1. **`K'`-point integrality (`slice_scalar_map_finite_integral`, `slice_tuple_map_integral`)**:
   On a fixed-valuation slice `L.rvSlice U γ`, any `K`-definable RV-valued map takes nonzero values
   in a finite subset of `ℤ · v(t)`, proved by combining Fact I.2.14(1), existence of `K'`-rational
   residue points (`exists_S'_point_of_resDef`), and Fact I.3.2 (`L.henselian'.rvMap_mem_rvTrace`).
2. **Lemma 4.3 (`evZGen_iso_strict`, `evZInvariantStrict`, `evZRingStrict`)**:
   For `strict = true` (which imposes `∀ i, γ i = ⊤ → x i = 0`, the condition in `evSet`), `ev^ℤ`
   is invariant under `RVMeasuredCharts.Iso` and induces a ring homomorphism
   `evZRingStrict : RVBoundedRing.Ring L.baseRVAux →+* KVarPt k`.
3. **The strict reading is forced (`evZGen_false_iso_implies_L_eq_one`)**:
   For `strict = false`, where a coordinate `∞` admits any residue, the chart `tagZeroBounded` with
   singleton domain `{![iRVZero]}` is isomorphic to `RVBoundedRing.unit` via
   `RVNamedTuples.tupleUnitIso`, yet `evZGen false tagZeroBounded = 𝕃`; so invariance under `Iso` for
   that reading would give `𝕃 = 1` in `𝐊_k`.
4. **Lemma 4.4 (`evZGen_blowup`, `evZRingStrict_generator`, `evZRingStrict_jvar`)**:
   For **both** `strict = false` and `strict = true`, every `AnnularDatum` satisfies
   `ev^ℤ(shell) + ev^ℤ(endpoint) = ev^ℤ(source)`, proved by decomposing by the integral valuation
   `d = vrv(τ(u)) ∈ ℕ`, identifying the shell fibres with `U^{(d)}_{γ,w} × 𝕂^×` via Lemma 4.1(2),
   and applying the telescoping identity `telescoping_KL`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section4 DiamondIntegral.Section4.RVMeasuredCharts
open DiamondIntegral.Section4.RVBoundedCharts DiamondIntegral.Section4.FiniteTupleBlocks
open SpecializingHK.PaperI.Section2

namespace SpecializingHK.PaperIII.Section4

namespace LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-! ### Part 1: Residue-definability helpers and strict residue normalization -/

/-- The coordinate diagonal `{x | x i = x j}` is `K`-definable. -/
theorem resDef_coord_eq {m : ℕ} (i j : Fin m) :
    ResDef (L.S.base : Set M) {x : Fin m → Res M | x i = x j} := by
  have hU : DefinableOver (L.S.base : Set M) (fun _ : Fin m => .rv)
      {z : Fin m → M | (∀ l, iRV (z l)) ∧ z i = z j} := by
    apply (definableOver_iff_normalized_raw (L.S.base : Set M) (fun _ => .rv) _).mpr
    refine ⟨?_, fun _ hz => hz.1⟩
    have hsort := ((definableOver_iff_normalized_raw (L.S.base : Set M) (fun _ : Fin m => .rv) _).mp
      (sortedUniverse_definable (L.S.base : Set M) (fun _ => .rv))).1
    let _ := CanonicalStructure.normalize (M := M)
    exact hsort.inter (Set.DefinableFun.ofPred_eq (Set.DefinableFun.proj LRV) (Set.DefinableFun.proj LRV))
  refine ⟨defSetOfRawRV L.hc _ hU, ?_⟩
  ext x
  change x i = x j ↔ (∀ l, iRV (residueRV (x l)).val) ∧
    (residueRV (x i)).val = (residueRV (x j)).val
  constructor
  · intro h; exact ⟨fun l => (residueRV (x l)).property, congrArg (fun a => (residueRV a).val) h⟩
  · rintro ⟨_, h⟩; exact residueRV_injective (Subtype.ext h)

/-- Finite intersection of `K`-definable residue sets indexed by a `Finset`. -/
theorem resDef_forall_finset {ι : Type*} (s : Finset ι) {m : ℕ}
    (P : ι → (Fin m → Res M) → Prop)
    (hP : ∀ i ∈ s, ResDef (L.S.base : Set M) {x : Fin m → Res M | P i x}) :
    ResDef (L.S.base : Set M) {x : Fin m → Res M | ∀ i ∈ s, P i x} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert resDef_univ (L.S.base : Set M) m using 1
    ext x; simp
  | @insert a t _ ih =>
    have ha := hP a (Finset.mem_insert_self a t)
    have ht := ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
    convert resDef_inter ha ht using 1
    ext x; simp

/-- Uniqueness of the `WithTop ℤ` valuation pattern matched by an RV tuple. -/
theorem matchesPattern_unique {m : ℕ} {γ₁ γ₂ : Fin m → WithTop ℤ} {u : Fin m → M}
    (h₁ : L.matchesPattern γ₁ u) (h₂ : L.matchesPattern γ₂ u) : γ₁ = γ₂ := by
  funext i
  have hi₁ := h₁ i
  have hi₂ := h₂ i
  cases hγ₁ : γ₁ i with
  | top =>
    rw [hγ₁] at hi₁
    cases hγ₂ : γ₂ i with
    | top => rfl
    | coe n₂ =>
      rw [hγ₂] at hi₂
      exact (hi₂.1.2 hi₁).elim
  | coe n₁ =>
    rw [hγ₁] at hi₁
    cases hγ₂ : γ₂ i with
    | top =>
      rw [hγ₂] at hi₂
      exact (hi₁.1.2 hi₂).elim
    | coe n₂ =>
      rw [hγ₂] at hi₂
      exact congrArg (fun n : ℤ => (n : WithTop ℤ)) (L.vt_zpow_injective (hi₁.2.symm.trans hi₂.2))

/-- Residue normalization of an RV tuple matching valuation pattern `γ`. -/
def strictNormalize {m : ℕ} (γ : Fin m → WithTop ℤ) {u : Fin m → M}
    (hu : ∀ i, iRV (u i)) : Fin m → Res M :=
  residueNormalize (fun i => L.rvtPowAux (γ i)) (fun i => ⟨u i, hu i⟩)

/-- The strict residue normalization of a tuple matching `γ` satisfies the strict zero pattern
and rescales back to `u`. -/
theorem strictNormalize_spec {m : ℕ} (γ : Fin m → WithTop ℤ) {u : Fin m → M}
    (hu : ∀ i, iRV (u i)) (hpat : L.matchesPattern γ u) :
    let x := L.strictNormalize γ hu
    (∀ i, γ i ≠ ⊤ → x i ≠ 0) ∧
    (∀ i, γ i = ⊤ → x i = 0) ∧
    (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val) = u := by
  have hvrv := (L.matchesPattern_iff_vrv γ hu).mp hpat
  have hscale : residueScale (fun i => L.rvtPowAux (γ i)) (L.strictNormalize γ hu) =
      fun i => ⟨u i, hu i⟩ :=
    residueScale_normalize (fun i => L.rvtPowAux (γ i)) (fun i => ⟨u i, hu i⟩) hvrv
  have hval : (fun i => (L.rvtPowAux (γ i) * residueRV (L.strictNormalize γ hu i)).val) = u := by
    funext i
    exact congrArg Subtype.val (congrFun hscale i)
  refine ⟨?_, ?_, hval⟩
  · intro i hγ hx0
    have hpat_i := hpat i
    cases hγi : γ i with
    | top => exact hγ hγi
    | coe n =>
      rw [hγi] at hpat_i
      have h0 : u i = iRVZero := by
        rw [← congrFun hval i, hx0, residueRV_zero, mul_zero, RVOperations.zero_val]
      exact hpat_i.1.2 h0
  · intro i hγ
    have hz := residueNormalize_zeroPattern (fun i => L.rvtPowAux (γ i)) (fun i => ⟨u i, hu i⟩) i
    exact hz (by dsimp only; rw [hγ, rvtPowAux_top])

/-- Uniqueness of strict residue representatives for a given RV tuple and valuation pattern `γ`. -/
theorem strict_scale_injective {m : ℕ} (γ : Fin m → WithTop ℤ) {x y : Fin m → Res M}
    (hx : ∀ i, γ i = ⊤ → x i = 0) (hy : ∀ i, γ i = ⊤ → y i = 0)
    (heq : (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val) =
      fun i => (L.rvtPowAux (γ i) * residueRV (y i)).val) : x = y := by
  funext i
  cases hγ : γ i with
  | top => rw [hx i hγ, hy i hγ]
  | coe n =>
    have h1 : L.rvtPowAux (n : WithTop ℤ) * residueRV (x i) =
        L.rvtPowAux (n : WithTop ℤ) * residueRV (y i) :=
      Subtype.ext (by simpa only [hγ] using congrFun heq i)
    exact residueRV_injective (mul_left_cancel₀ (L.rvtPowAux_ne_zero n) h1)

/-- Scaling and then strictly normalizing recovers `x` under the strict zero pattern. -/
theorem strictNormalize_scale {m : ℕ} (γ : Fin m → WithTop ℤ) {x : Fin m → Res M}
    (hx : ∀ i, γ i = ⊤ → x i = 0)
    (hu : ∀ i, iRV (L.rvtPowAux (γ i) * residueRV (x i)).val) :
    L.strictNormalize γ hu = x := by
  have hz : residueZeroPattern (fun i => L.rvtPowAux (γ i)) x := by
    intro i hs
    cases hγ : γ i with
    | top => exact hx i hγ
    | coe n =>
      dsimp only at hs
      rw [hγ] at hs
      exact (L.rvtPowAux_ne_zero n hs).elim
  exact residueNormalize_scale (fun i => L.rvtPowAux (γ i)) x hz

/-! ### Part 2: `K'`-point integrality on fixed-valuation slices (Fact I.2.14(1) + Fact I.3.2) -/

/-- A `K`-definable scalar RV map on a fixed-valuation slice `L.rvSlice U γ` takes nonzero values
in a finite subset of `Subgroup.zpowers L.vt` (`ℤ · v(t)`). -/
theorem slice_scalar_map_finite_integral {m : ℕ} {U : Set (Fin m → M)}
    (hU : DefinableOverBase L.baseRVAux (fun _ : Fin m => .rv) U)
    (g : (Fin m → M) → M)
    (hg : DefinableOverBase L.baseRVAux (fun _ : Fin (1 + m) => .rv)
      (graphOn U (fun u => ![g u])))
    (γ : Fin m → WithTop ℤ) :
    ({δ : Γ M | ∃ u ∈ L.rvSlice U γ, NonzeroRV (g u) ∧ codeValue (g u) = δ}).Finite ∧
    ∀ u ∈ L.rvSlice U γ, NonzeroRV (g u) → ∃ n : ℤ, codeValue (g u) = L.vt ^ n := by
  let V := L.rvSlice U γ
  have hV : DefinableOverBase L.baseRVAux (fun _ : Fin m => .rv) V := L.rvSlice_definable hU γ
  let Vnz : Set (Fin m → M) := {u | u ∈ V ∧ NonzeroRV (g u)}
  have hVnz : DefinableOverBase L.baseRVAux (fun _ : Fin m => .rv) Vnz := by
    let G := (hg.inter (hV.preimage_real (fun _ : Fin (1 + m) => .rv) (headIndex 1 m))).inter
      ((DiamondIntegral.Section4.GammaOrderLogic.proper_definable_base L.baseRVAux 1).preimage_real
        (fun _ : Fin (1 + m) => .rv) (tailIndex 1 m))
    have hproj : DefinableOverBase L.baseRVAux (fun _ : Fin m => .rv)
        ((fun w : Fin (1 + m) → M => w ∘ headIndex 1 m) '' _) :=
      G.image_real (headIndex 1 m)
    convert hproj using 1
    ext u
    constructor
    · rintro ⟨huV, hug⟩
      let w : Fin (1 + m) → M := join 1 m u ![g u]
      have hwh : w ∘ headIndex 1 m = u := funext (join_head 1 m u ![g u])
      have hwt : w ∘ tailIndex 1 m = ![g u] := funext (join_tail 1 m u ![g u])
      have hws : w ∈ sortedUniverse (fun _ : Fin (1 + m) => SortTag.rv) :=
        GammaBoundedProducts.all_coordinates 1 m iRV w
          (fun i => by rw [show w (headIndex 1 m i) = u i from congrFun hwh i]; exact hU.proper u huV.1 i)
          (fun j => by fin_cases j; change iRV (w (tailIndex 1 m 0)); rw [show w (tailIndex 1 m 0) = g u from congrFun hwt 0]; exact hug.1)
      refine ⟨w, ⟨⟨⟨by rw [hwh]; exact huV.1, by rw [hwh, hwt]⟩,
        ⟨by rw [hwh]; exact huV, hws⟩⟩,
        ⟨by intro j; fin_cases j; change NonzeroRV ((w ∘ tailIndex 1 m) 0); rw [hwt]; exact hug, hws⟩⟩, hwh⟩
    · rintro ⟨w, ⟨⟨⟨_, hgt⟩, hwV, _⟩, hprop, _⟩, rfl⟩
      have hge : g (w ∘ headIndex 1 m) = w (tailIndex 1 m 0) := congrFun hgt 0
      refine ⟨hwV, ?_⟩
      rw [hge]
      exact hprop 0
  have hgraph_Vnz : DefinableOverBase L.baseRVAux (fun _ : Fin (1 + m) => .rv)
      (graphOn Vnz (fun u => ![g u])) := by
    have hint := hg.inter (hVnz.preimage_real (fun _ : Fin (1 + m) => .rv) (headIndex 1 m))
    convert hint using 1
    ext w
    simp only [graphOn, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hw, hge⟩
      have hws : w ∈ sortedUniverse (fun _ : Fin (1 + m) => SortTag.rv) :=
        GammaBoundedProducts.all_coordinates 1 m iRV w
          (fun i => hVnz.proper _ hw i)
          (fun j => by fin_cases j; change iRV (w (tailIndex 1 m 0)); rw [show w (tailIndex 1 m 0) = g (w ∘ headIndex 1 m) from (congrFun hge 0).symm]; exact hw.2.1)
      exact ⟨⟨hw.1.1, hge⟩, hw, hws⟩
    · rintro ⟨⟨_, hge⟩, hw, _⟩
      exact ⟨hw, hge⟩
  have hvol : RVVolumeMaps.VolumeDefinable L.baseRVAux Vnz (fun u => codeValue (g u)) :=
    BlowupRelation.codeValue_volume_definable Vnz hVnz g hgraph_Vnz (fun _ hu => hu.2)
  have hslice_eq : L.rvSlice Vnz γ = Vnz := by
    ext u; exact ⟨fun h => h.1, fun h => ⟨h, h.1.2⟩⟩
  have hfin_rat := L.slice_volume_finite_and_rational hVnz γ (fun u => codeValue (g u)) hvol
  rw [hslice_eq] at hfin_rat
  have hS_eq : {δ : Γ M | ∃ u ∈ V, NonzeroRV (g u) ∧ codeValue (g u) = δ} =
      (fun u => codeValue (g u)) '' Vnz := by
    ext δ; simp [Vnz, and_assoc]
  rw [hS_eq]
  refine ⟨hfin_rat.1, ?_⟩
  -- For each `δ = codeValue (g u)` in the image, pick a `K'`-point in the `δ`-fibre and apply Fact I.3.2.
  intro u₀ hu₀ hgu₀
  let δ : Γ M := codeValue (g u₀)
  have hδ_rat : δ ∈ Set.range L.ratValueAux := hfin_rat.2 u₀ ⟨hu₀, hgu₀⟩
  obtain ⟨w₀, hw₀⟩ := hδ_rat
  have hδ_def : GammaDefinableClosureAtBase L.baseRVAux δ := by
    rw [← hw₀]; exact L.ratValueAux_definable_base w₀
  -- The `δ`-fibre `W_δ = {u ∈ Vnz | codeValue (g u) = δ}` is `K`-definable.
  let Wδ : Set (Fin m → M) := {u | u ∈ Vnz ∧ codeValue (g u) = δ}
  have hWδ : DefinableOverBase L.baseRVAux (fun _ : Fin m => .rv) Wδ := by
    have hproj : DefinableOverBase L.baseRVAux (fun _ : Fin m => .rv)
        ((fun v : Fin (m + 1) → M => v ∘ Fin.succ) '' _) :=
      (hvol.inter (hδ_def.preimage_real (fun _ : Fin (m + 1) => .rv)
        (fun _ : Fin 1 => (0 : Fin (m + 1))))).image_real Fin.succ
    convert hproj using 1
    ext u
    constructor
    · rintro ⟨hu, hval⟩
      obtain ⟨t, ht, htv⟩ := EndpointLogic.codeValue_surjective δ
      let v : Fin (m + 1) → M := Fin.cons t u
      have hvs : v ∈ sortedUniverse (fun _ : Fin (m + 1) => SortTag.rv) :=
        fun j => Fin.cases ht.1 (fun l => hVnz.proper u hu l) j
      refine ⟨v, ⟨⟨by rw [show Fin.tail v = u from funext fun _ => rfl]; exact hu, ht,
        by dsimp only; rw [show v 0 = t from rfl, show Fin.tail v = u from funext fun _ => rfl, hval]; exact htv⟩,
        (gammaPullback_mem_codeValue_iff {δ} t ht).mpr htv, hvs⟩, funext fun _ => rfl⟩
    · rintro ⟨v, ⟨⟨hv, hv0, hval⟩, hvδ, _⟩, rfl⟩
      exact ⟨hv, hval.symm.trans ((gammaPullback_mem_codeValue_iff {δ} (v 0) hv0).mp hvδ)⟩
  -- Pull `W_δ` back to a nonempty `K`-definable residue set `Y_δ`.
  let Yδ : Set (Fin m → Res M) :=
    {x | (∀ i, γ i ≠ ⊤ → x i ≠ 0) ∧ (∀ i, γ i = ⊤ → x i = 0) ∧
      (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val) ∈ Wδ}
  have hYδ_def : ResDef (L.S.base : Set M) Yδ := by
    have h1 : ResDef (L.S.base : Set M) {x : Fin m → Res M | ∀ i, γ i ≠ ⊤ → x i ≠ 0} := by
      have h := L.resDef_forall_finset Finset.univ (fun i x => γ i ≠ ⊤ → x i ≠ 0) (fun i _ => by
        by_cases hγ : γ i = ⊤
        · convert resDef_univ (L.S.base : Set M) m using 1; ext x; simp [hγ]
        · convert resDef_coord_ne_zero (L.S.base : Set M) L.hc i using 1; ext x; simp [hγ])
      convert h using 1; ext x; simp
    have h2 : ResDef (L.S.base : Set M) {x : Fin m → Res M | ∀ i, γ i = ⊤ → x i = 0} := by
      have h := L.resDef_forall_finset Finset.univ (fun i x => γ i = ⊤ → x i = 0) (fun i _ => by
        by_cases hγ : γ i = ⊤
        · convert resDef_coord_eq_zero (L.S.base : Set M) L.hc i using 1; ext x; simp [hγ]
        · convert resDef_univ (L.S.base : Set M) m using 1; ext x; simp [hγ])
      convert h using 1; ext x; simp
    have h3 : ResDef (L.S.base : Set M)
        {x : Fin m → Res M | (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val) ∈ Wδ} :=
      resDef_of_scale L.hc (fun i => L.rvtPowAux (γ i)) (fun i => L.rvtPowAux_mem_base (γ i)) Wδ hWδ
    convert resDef_inter h1 (resDef_inter h2 h3) using 1
    ext x; rfl
  have hYδ_ne : Yδ.Nonempty := by
    have hu₀_rv : ∀ i, iRV (u₀ i) := hU.proper u₀ hu₀.1
    have hspec := L.strictNormalize_spec γ hu₀_rv hu₀.2
    refine ⟨L.strictNormalize γ hu₀_rv, hspec.1, hspec.2.1, ?_⟩
    rw [hspec.2.2]
    exact ⟨⟨hu₀, hgu₀⟩, rfl⟩
  -- Extract a `K'`-rational residue point `x ∈ Y_δ`.
  obtain ⟨x, hxY, hxS'⟩ := L.exists_S'_point_of_resDef hYδ_def hYδ_ne
  let t : Fin m → CanonicalRV.RVSort M := fun i => L.rvtPowAux (γ i) * residueRV (x i)
  have htS' : ∀ i, (t i).val ∈ L.S' := fun i =>
    rv_mul_mem_base L.S' (L.base_le_S' (L.rvtPowAux_mem_base (γ i))) (hxS' i)
  have htv : rvValues t ∈ Wδ := hxY.2.2
  -- Package `g` as a `K'`-definable `DefinableGeometry.Map` on `rawRVSpace m → rawRVSpace 1`.
  let A : DefSet (rawRVSpace (M := M) m) (L.S' : Set M) :=
    ⟨(defSetOfBaseRV L.hc U hU).carrier, (defSetOfBaseRV L.hc U hU).definable.mono (rawRVSpace m) L.base_le_S'⟩
  let B : DefSet (rawRVSpace (M := M) 1) (L.S' : Set M) :=
    DefSet.univ (rawRVSpace (M := M) 1) (L.S' : Set M)
  have hg_rv : ∀ u ∈ U, iRV (g u) := by
    intro u hu
    have hmem : join 1 m u ![g u] ∈ graphOn U (fun v => ![g v]) := by
      refine ⟨?_, ?_⟩
      · rw [show join 1 m u ![g u] ∘ headIndex 1 m = u from funext (join_head 1 m u ![g u])]; exact hu
      · rw [show join 1 m u ![g u] ∘ headIndex 1 m = u from funext (join_head 1 m u ![g u]),
          show join 1 m u ![g u] ∘ tailIndex 1 m = ![g u] from funext (join_tail 1 m u ![g u])]
    have hprop := hg.proper _ hmem (tailIndex 1 m 0)
    rwa [join_tail] at hprop
  let fMap : Map A B :=
    { toFun := fun a => ⟨fun _ => ⟨g (rvValues a.val), hg_rv (rvValues a.val) a.property⟩, Set.mem_univ _⟩
      graph_definable := by
        have hg_raw : (L.S' : Set M).Definable LRV (graphOn U (fun u => ![g u])) := by
          have h1 := ((definableOver_iff_normalized_raw (L.S.base : Set M)
            (fun _ : Fin (1 + m) => .rv) _).mp (definableOver_of_baseRV _ hg)).1
          rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical L.hc] at h1
          exact h1.mono L.base_le_S'
        let σ : Fin (1 + m) → Fin m ⊕ Fin 1 := join 1 m Sum.inl Sum.inr
        have hpre : (L.S' : Set M).Definable LRV
            ((fun z : Fin m ⊕ Fin 1 → M => z ∘ σ) ⁻¹' graphOn U (fun u => ![g u])) :=
          Set.Definable.preimage_comp σ hg_raw
        change (L.S' : Set M).Definable LRV
          (((rawRVSpace (M := M) m).relation (rawRVSpace (M := M) 1)) _)
        have heq : ((rawRVSpace (M := M) m).relation (rawRVSpace (M := M) 1)
            (fun x y => ∃ a : A, a.val = x ∧
              (fun _ : Fin 1 => (⟨g (rvValues a.val), hg_rv (rvValues a.val) a.property⟩ : CanonicalRV.RVSort M)) = y)) =
            ((fun z : Fin m ⊕ Fin 1 → M => z ∘ σ) ⁻¹' graphOn U (fun u => ![g u])) := by
          ext z
          have hσh : (z ∘ σ) ∘ headIndex 1 m = z ∘ Sum.inl := by
            funext i; simp only [Function.comp_apply, σ, join_head]
          have hσt : (z ∘ σ) ∘ tailIndex 1 m = z ∘ Sum.inr := by
            funext j; simp only [Function.comp_apply, σ, join_tail]
          change (∃ hdom1 : z ∘ Sum.inl ∈ (rawRVSpace m).domain,
            ∃ hdom2 : z ∘ Sum.inr ∈ (rawRVSpace 1).domain,
            ∃ a : A, a.val = (rawRVSpace m).decode ⟨z ∘ Sum.inl, hdom1⟩ ∧
              (fun _ : Fin 1 => (⟨g (rvValues a.val), hg_rv (rvValues a.val) a.property⟩ : CanonicalRV.RVSort M)) =
                (rawRVSpace 1).decode ⟨z ∘ Sum.inr, hdom2⟩) ↔
            ((z ∘ σ) ∘ headIndex 1 m ∈ U ∧ ![g ((z ∘ σ) ∘ headIndex 1 m)] = (z ∘ σ) ∘ tailIndex 1 m)
          rw [hσh, hσt]
          constructor
          · rintro ⟨hdom1, hdom2, a, ha, hb⟩
            have ha_rv : rvValues a.val = z ∘ Sum.inl := by
              rw [ha]; exact rvValues_decode ⟨z ∘ Sum.inl, hdom1⟩
            have hb_rv : ![g (rvValues a.val)] = z ∘ Sum.inr := by
              have h1 := congrArg rvValues hb
              rw [rvValues_decode ⟨z ∘ Sum.inr, hdom2⟩] at h1
              funext j; fin_cases j; exact congrFun h1 0
            refine ⟨ha_rv ▸ a.property, ?_⟩
            rwa [ha_rv] at hb_rv
          · rintro ⟨hzU, hzg⟩
            have hdom1 : z ∘ Sum.inl ∈ (rawRVSpace m).domain :=
              ⟨fun i => ⟨z (Sum.inl i), hU.proper _ hzU i⟩, rfl⟩
            have hdom2 : z ∘ Sum.inr ∈ (rawRVSpace 1).domain :=
              ⟨fun j => ⟨z (Sum.inr j), by
                fin_cases j
                have h0 : z (Sum.inr (0 : Fin 1)) = g (z ∘ Sum.inl) := (congrFun hzg 0).symm
                change iRV (z (Sum.inr (0 : Fin 1)))
                rw [h0]; exact hg_rv _ hzU⟩, rfl⟩
            let a_val := (rawRVSpace m).decode ⟨z ∘ Sum.inl, hdom1⟩
            have ha_mem : a_val ∈ A.carrier := by
              change rvValues a_val ∈ U
              rwa [rvValues_decode ⟨z ∘ Sum.inl, hdom1⟩]
            refine ⟨hdom1, hdom2, ⟨a_val, ha_mem⟩, rfl, ?_⟩
            apply rvValues_injective
            rw [rvValues_decode ⟨z ∘ Sum.inr, hdom2⟩]
            funext j; fin_cases j
            change g (rvValues a_val) = z (Sum.inr (0 : Fin 1))
            rw [rvValues_decode ⟨z ∘ Sum.inl, hdom1⟩]
            exact congrFun hzg 0
        exact heq.symm ▸ hpre }
  -- Apply Fact I.3.2 (`L.henselian'.rvMap_mem_rvTrace`) at the `K'`-point `t`.
  have ht_mem : t ∈ A.carrier := htv.1.1.1
  have ht_trace : t ∈ SpecializingHK.PaperI.Section3.rvTrace A.carrier (L.S' : Set M) := ⟨ht_mem, htS'⟩
  have himg_trace := L.henselian'.rvMap_mem_rvTrace L.hc L.S.model00 fMap ⟨t, ht_mem⟩ ht_trace
  have hg_in_S' : g (rvValues t) ∈ L.S' := himg_trace.2 0
  have hgnz : NonzeroRV (g (rvValues t)) := htv.1.2
  have hg_rv_ne : (⟨g (rvValues t), hgnz.1⟩ : CanonicalRV.RVSort M) ≠ 0 := by
    intro h0
    exact hgnz.2 ((congrArg Subtype.val h0).trans RVOperations.zero_val)
  obtain ⟨n, hn⟩ := L.codeValue_mem_zpowers_of_mem_S' hg_rv_ne hg_in_S'
  exact ⟨n, htv.2.symm.trans hn⟩

/-- Every tuple-valued `K`-definable RV map on a fixed-valuation slice `L.rvSlice U γ` lands in
`WithTop ℤ` valuation patterns. -/
theorem slice_tuple_map_integral {m r : ℕ} {U : Set (Fin m → M)}
    (hU : DefinableOverBase L.baseRVAux (fun _ : Fin m => .rv) U)
    (F : (Fin m → M) → Fin r → M)
    (hF : DefinableOverBase L.baseRVAux (fun _ : Fin (r + m) => .rv) (graphOn U F))
    (γ : Fin m → WithTop ℤ) :
    ∀ u ∈ L.rvSlice U γ, ∃ η : Fin r → WithTop ℤ, L.matchesPattern η (F u) := by
  have hcoord : ∀ j : Fin r, DefinableOverBase L.baseRVAux (fun _ : Fin (1 + m) => .rv)
      (graphOn U (fun u => ![F u j])) := by
    intro j
    have hFrv : ∀ u ∈ U, ∀ l : Fin r, iRV (F u l) := by
      intro u hu l
      have hmem : join r m u (F u) ∈ graphOn U F := (RVRealProducts.graphOn_exists U F _).mpr ⟨u, hu, rfl⟩
      have hp := hF.proper _ hmem (tailIndex r m l)
      rwa [join_tail] at hp
    have hcomp := RVGraphComposition.graph_compose_definable L.baseRVAux U
      (sortedUniverse (fun _ : Fin r => SortTag.rv)) F (fun v => v ∘ (fun _ : Fin 1 => j))
      hF (RVCoordinateMaps.coordinate_graph_definable L.baseRVAux _
        (BlowupChart.rv_universe_definable L.baseRVAux r) (fun _ : Fin 1 => j)) hFrv
    convert hcomp using 1
    ext w
    have hfun : ((fun v : Fin r → M => v ∘ (fun _ : Fin 1 => j)) ∘ F) = fun u => ![F u j] := by
      funext u l; fin_cases l; rfl
    rw [hfun]
  have hFrv : ∀ u ∈ U, ∀ j : Fin r, iRV (F u j) := by
    intro u hu j
    have hmem : join r m u (F u) ∈ graphOn U F := (RVRealProducts.graphOn_exists U F _).mpr ⟨u, hu, rfl⟩
    have hp := hF.proper _ hmem (tailIndex r m j)
    rwa [join_tail] at hp
  intro u hu
  have hex (j : Fin r) : ∃ ηj : WithTop ℤ, match ηj with
      | ⊤ => F u j = iRVZero
      | (n : ℤ) => NonzeroRV (F u j) ∧ codeValue (F u j) = L.vt ^ n := by
    by_cases h0 : F u j = iRVZero
    · exact ⟨⊤, h0⟩
    · have hnz : NonzeroRV (F u j) := ⟨hFrv u hu.1 j, h0⟩
      obtain ⟨n, hn⟩ := (L.slice_scalar_map_finite_integral hU (fun v => F v j) (hcoord j) γ).2 u hu hnz
      exact ⟨(n : WithTop ℤ), hnz, hn⟩
  choose η hη using hex
  exact ⟨η, hη⟩

/-! ### Part 3: Lemma 4.3 (`evZGen_iso_strict`, `evZInvariantStrict`, `evZRingStrict`) -/

/-- **Lemma 4.3 (isomorphism invariance for strict `evSet`)**: isomorphic bounded charts have the
same strict realization `L.evZGen true a = L.evZGen true b`. -/
theorem evZGen_iso_strict {n : ℕ} (a b : BoundedChart L.baseRVAux n)
    (F : Iso a.toChart b.toChart) :
    L.evZGen true a = L.evZGen true b := by
  classical
  let _ := L.residueAlgebra
  -- Total functions extending `F.equiv` and `F.equiv.symm`.
  let f : (Fin a.arity → M) → Fin b.arity → M :=
    fun u => if h : u ∈ a.domain then (F.equiv ⟨u, h⟩).val else fun _ => iRVZero
  let fInv : (Fin b.arity → M) → Fin a.arity → M :=
    fun v => if h : v ∈ b.domain then (F.equiv.symm ⟨v, h⟩).val else fun _ => iRVZero
  have hf_graph : graphOn a.domain f =
      {w | ∃ u : a.domain, w = join b.arity a.arity u.val (F.equiv u).val} := by
    ext w
    rw [RVRealProducts.graphOn_exists]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, by simp only [f, dite_eq_left hu]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u.val, u.property, by simp only [f, dite_eq_left u.property]⟩
  have hf_def : DefinableOverBase L.baseRVAux (fun _ : Fin (b.arity + a.arity) => .rv)
      (graphOn a.domain f) := by
    rw [hf_graph]; exact F.graph_definable
  have hfInv_def : DefinableOverBase L.baseRVAux (fun _ : Fin (a.arity + b.arity) => .rv)
      (graphOn b.domain fInv) := by
    let swap : Fin (b.arity + a.arity) → Fin (a.arity + b.arity) :=
      join b.arity a.arity (tailIndex a.arity b.arity) (headIndex a.arity b.arity)
    have hpre := F.graph_definable.preimage_real (fun _ : Fin (a.arity + b.arity) => .rv) swap
    convert hpre using 1
    ext w
    rw [RVRealProducts.graphOn_exists]
    change (∃ v ∈ b.domain, w = join a.arity b.arity v (fInv v)) ↔
      (∃ u : a.domain, w ∘ swap = join b.arity a.arity u.val (F.equiv u).val) ∧
      w ∈ sortedUniverse (fun _ => .rv)
    constructor
    · rintro ⟨v, hv, rfl⟩
      let u : a.domain := F.equiv.symm ⟨v, hv⟩
      have hfInv_v : fInv v = u.val := dite_eq_left hv
      have hws : join a.arity b.arity v (fInv v) ∈ sortedUniverse (fun _ => .rv) :=
        GammaBoundedProducts.all_coordinates a.arity b.arity iRV _
          (fun i => by rw [join_head]; exact b.domain_definable.proper v hv i)
          (fun j => by rw [join_tail, hfInv_v]; exact a.domain_definable.proper u.val u.property j)
      refine ⟨⟨u, ?_⟩, hws⟩
      rw [← join_reconstruct b.arity a.arity (join a.arity b.arity v (fInv v) ∘ swap)]
      congr 1
      · funext i
        change join a.arity b.arity v (fInv v) (swap (headIndex b.arity a.arity i)) = u.val i
        simp only [swap, join_head, join_tail, hfInv_v]
      · funext j
        change join a.arity b.arity v (fInv v) (swap (tailIndex b.arity a.arity j)) = (F.equiv u).val j
        simp only [swap, join_tail, join_head, u, Equiv.apply_symm_apply]
    · rintro ⟨⟨u, hu⟩, _⟩
      let v : b.domain := F.equiv u
      have hwh : w ∘ headIndex a.arity b.arity = v.val := by
        funext j
        have h1 := congrFun hu (tailIndex b.arity a.arity j)
        simpa only [Function.comp_apply, swap, join_tail] using h1
      have hwt : w ∘ tailIndex a.arity b.arity = u.val := by
        funext i
        have h1 := congrFun hu (headIndex b.arity a.arity i)
        simpa only [Function.comp_apply, swap, join_head] using h1
      refine ⟨v.val, v.property, ?_⟩
      have hfInv_v : fInv v.val = u.val := by
        simp only [fInv, dite_eq_left v.property, Subtype.coe_eta, v, Equiv.symm_apply_apply]
      rw [hfInv_v, ← hwh, ← hwt, join_reconstruct]
  -- Finite index sets of patterns and weights.
  let Fa := (L.evZGen_finite true a).toFinset
  let Fb := (L.evZGen_finite true b).toFinset
  let PGa : Finset (Fin a.arity → WithTop ℤ) := Fa.image Prod.fst
  let PGb : Finset (Fin b.arity → WithTop ℤ) := Fb.image Prod.fst
  let FW : Finset ℚ := Fa.image Prod.snd ∪ Fb.image Prod.snd
  -- Doubly-indexed residue pieces `A_{γ,η,w}` and `B_{γ,η,w}`.
  let Ap (γ : Fin a.arity → WithTop ℤ) (η : Fin b.arity → WithTop ℤ) (w : ℚ) :
      Set (Fin a.arity → Res M) :=
    {x | x ∈ L.evSetGen true a γ w ∧
      L.matchesPattern η (f (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val))}
  let Bp (γ : Fin a.arity → WithTop ℤ) (η : Fin b.arity → WithTop ℤ) (w : ℚ) :
      Set (Fin b.arity → Res M) :=
    {y | y ∈ L.evSetGen true b η w ∧
      L.matchesPattern γ (fInv (fun j => (L.rvtPowAux (η j) * residueRV (y j)).val))}
  -- `ResDef` for `Ap` and `Bp`.
  have hAp_def (γ : Fin a.arity → WithTop ℤ) (η : Fin b.arity → WithTop ℤ) (w : ℚ) :
      ResDef (L.S.base : Set M) (Ap γ η w) := by
    let Uη : Set (Fin a.arity → M) := {u | u ∈ a.domain ∧ L.matchesPattern η (f u)}
    have hUη : DefinableOverBase L.baseRVAux (fun _ : Fin a.arity => .rv) Uη := by
      have hproj : DefinableOverBase L.baseRVAux (fun _ : Fin a.arity => .rv)
          ((fun z : Fin (b.arity + a.arity) → M => z ∘ headIndex b.arity a.arity) '' _) :=
        (hf_def.inter ((L.rvSlice_definable b.domain_definable η).preimage_real
          (fun _ : Fin (b.arity + a.arity) => .rv) (tailIndex b.arity a.arity))).image_real
          (headIndex b.arity a.arity)
      convert hproj using 1
      ext u
      constructor
      · rintro ⟨hu, hpat⟩
        let z := join b.arity a.arity u (f u)
        have hzh : z ∘ headIndex b.arity a.arity = u := funext (join_head b.arity a.arity u (f u))
        have hzt : z ∘ tailIndex b.arity a.arity = f u := funext (join_tail b.arity a.arity u (f u))
        have hf_mem : f u ∈ b.domain := by
          simp only [f, dite_eq_left hu]; exact (F.equiv ⟨u, hu⟩).property
        have hzs : z ∈ sortedUniverse (fun _ => .rv) :=
          GammaBoundedProducts.all_coordinates b.arity a.arity iRV z
            (fun i => by rw [show z (headIndex b.arity a.arity i) = u i from congrFun hzh i]; exact a.domain_definable.proper u hu i)
            (fun j => by rw [show z (tailIndex b.arity a.arity j) = f u j from congrFun hzt j]; exact b.domain_definable.proper _ hf_mem j)
        refine ⟨z, ⟨⟨by rw [hzh]; exact hu, by rw [hzh, hzt]⟩, ⟨by rw [hzt]; exact ⟨hf_mem, hpat⟩, hzs⟩⟩, hzh⟩
      · rintro ⟨z, ⟨⟨hzh, hzt⟩, ⟨⟨_, hpat⟩, _⟩⟩, rfl⟩
        exact ⟨hzh, by rwa [hzt]⟩
    have hsc := resDef_of_scale L.hc (fun i => L.rvtPowAux (γ i))
      (fun i => L.rvtPowAux_mem_base (γ i)) Uη hUη
    convert resDef_inter (L.evSetGen_resDef true a γ w) hsc using 1
    ext x
    simp only [Ap, Uη, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hx, hpat⟩ => ⟨hx, hx.2.2.choose, hpat⟩, fun ⟨hx, _, hpat⟩ => ⟨hx, hpat⟩⟩
  have hBp_def (γ : Fin a.arity → WithTop ℤ) (η : Fin b.arity → WithTop ℤ) (w : ℚ) :
      ResDef (L.S.base : Set M) (Bp γ η w) := by
    let Vγ : Set (Fin b.arity → M) := {v | v ∈ b.domain ∧ L.matchesPattern γ (fInv v)}
    have hVγ : DefinableOverBase L.baseRVAux (fun _ : Fin b.arity => .rv) Vγ := by
      have hproj : DefinableOverBase L.baseRVAux (fun _ : Fin b.arity => .rv)
          ((fun z : Fin (a.arity + b.arity) → M => z ∘ headIndex a.arity b.arity) '' _) :=
        (hfInv_def.inter ((L.rvSlice_definable a.domain_definable γ).preimage_real
          (fun _ : Fin (a.arity + b.arity) => .rv) (tailIndex a.arity b.arity))).image_real
          (headIndex a.arity b.arity)
      convert hproj using 1
      ext v
      constructor
      · rintro ⟨hv, hpat⟩
        let z := join a.arity b.arity v (fInv v)
        have hzh : z ∘ headIndex a.arity b.arity = v := funext (join_head a.arity b.arity v (fInv v))
        have hzt : z ∘ tailIndex a.arity b.arity = fInv v := funext (join_tail a.arity b.arity v (fInv v))
        have hf_mem : fInv v ∈ a.domain := by
          simp only [fInv, dite_eq_left hv]; exact (F.equiv.symm ⟨v, hv⟩).property
        have hzs : z ∈ sortedUniverse (fun _ => .rv) :=
          GammaBoundedProducts.all_coordinates a.arity b.arity iRV z
            (fun i => by rw [show z (headIndex a.arity b.arity i) = v i from congrFun hzh i]; exact b.domain_definable.proper v hv i)
            (fun j => by rw [show z (tailIndex a.arity b.arity j) = fInv v j from congrFun hzt j]; exact a.domain_definable.proper _ hf_mem j)
        refine ⟨z, ⟨⟨by rw [hzh]; exact hv, by rw [hzh, hzt]⟩, ⟨by rw [hzt]; exact ⟨hf_mem, hpat⟩, hzs⟩⟩, hzh⟩
      · rintro ⟨z, ⟨⟨hzh, hzt⟩, ⟨⟨_, hpat⟩, _⟩⟩, rfl⟩
        exact ⟨hzh, by rwa [hzt]⟩
    have hsc := resDef_of_scale L.hc (fun j => L.rvtPowAux (η j))
      (fun j => L.rvtPowAux_mem_base (η j)) Vγ hVγ
    convert resDef_inter (L.evSetGen_resDef true b η w) hsc using 1
    ext y
    simp only [Bp, Vγ, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hy, hpat⟩ => ⟨hy, hy.2.2.choose, hpat⟩, fun ⟨hy, _, hpat⟩ => ⟨hy, hpat⟩⟩
  -- Key Lemma 4.1(2) step: `[Ap γ η w] = [Bp γ η w]` for every `(γ, η, w)`.
  have hpiece_eq (γ : Fin a.arity → WithTop ℤ) (η : Fin b.arity → WithTop ℤ) (w : ℚ) :
      resClass L.hc L.S.model00 L.S.base L.setup_residueField (Ap γ η w) (hAp_def γ η w) =
        resClass L.hc L.S.model00 L.S.base L.setup_residueField (Bp γ η w) (hBp_def γ η w) := by
    let scaleA (x : Fin a.arity → Res M) : Fin a.arity → M :=
      fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val
    let scaleB (y : Fin b.arity → Res M) : Fin b.arity → M :=
      fun j => (L.rvtPowAux (η j) * residueRV (y j)).val
    let toB : Ap γ η w → Bp γ η w := fun ⟨x, hx⟩ =>
      let u := scaleA x
      let hu : u ∈ a.domain := hx.1.2.2.choose
      let hv : f u ∈ b.domain := by simp only [f, dite_eq_left hu]; exact (F.equiv ⟨u, hu⟩).property
      let hfv_rv : ∀ j, iRV (f u j) := b.domain_definable.proper (f u) hv
      let y := L.strictNormalize η hfv_rv
      let hspec := L.strictNormalize_spec η hfv_rv hx.2
      ⟨y, ⟨hspec.1, fun _ => hspec.2.1, by rw [hspec.2.2]; exact hv, by
          rw [hspec.2.2]
          have hwt := F.weight_eq ⟨u, hu⟩
          have hf_eq : f u = (F.equiv ⟨u, hu⟩).val := dite_eq_left hu
          rw [hf_eq, ← hwt]
          exact hx.1.2.2.choose_spec⟩, by
        rw [hspec.2.2]
        have hfInv_f : fInv (f u) = u := by
          simp only [f, fInv, dite_eq_left hu, dite_eq_left (F.equiv ⟨u, hu⟩).property,
            Subtype.coe_eta, Equiv.symm_apply_apply]
        rw [hfInv_f]
        exact L.matchesPattern_scale γ x hx.1.1⟩
    let toA : Bp γ η w → Ap γ η w := fun ⟨y, hy⟩ =>
      let v := scaleB y
      let hv : v ∈ b.domain := hy.1.2.2.choose
      let hu : fInv v ∈ a.domain := by simp only [fInv, dite_eq_left hv]; exact (F.equiv.symm ⟨v, hv⟩).property
      let hfu_rv : ∀ i, iRV (fInv v i) := a.domain_definable.proper (fInv v) hu
      let x := L.strictNormalize γ hfu_rv
      let hspec := L.strictNormalize_spec γ hfu_rv hy.2
      ⟨x, ⟨hspec.1, fun _ => hspec.2.1, by rw [hspec.2.2]; exact hu, by
          rw [hspec.2.2]
          have hwt := F.weight_eq (F.equiv.symm ⟨v, hv⟩)
          have hfInv_eq : fInv v = (F.equiv.symm ⟨v, hv⟩).val := dite_eq_left hv
          rw [hfInv_eq, hwt, Equiv.apply_symm_apply]
          exact hy.1.2.2.choose_spec⟩, by
        rw [hspec.2.2]
        have hf_fInv : f (fInv v) = v := by
          simp only [f, fInv, dite_eq_left hv, dite_eq_left (F.equiv.symm ⟨v, hv⟩).property,
            Subtype.coe_eta, Equiv.apply_symm_apply]
        rw [hf_fInv]
        exact L.matchesPattern_scale η y hy.1.1⟩
    let e : Ap γ η w ≃ Bp γ η w :=
      { toFun := toB
        invFun := toA
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          apply L.strict_scale_injective γ
          · exact (toA (toB ⟨x, hx⟩)).2.1.2.1 rfl
          · exact hx.1.2.1 rfl
          · have hu : scaleA x ∈ a.domain := hx.1.2.2.choose
            have hv : f (scaleA x) ∈ b.domain := by
              simp only [f, dite_eq_left hu]; exact (F.equiv ⟨scaleA x, hu⟩).property
            have h1 : scaleB (toB ⟨x, hx⟩).1 = f (scaleA x) :=
              (L.strictNormalize_spec η (b.domain_definable.proper _ hv) hx.2).2.2
            have hv' : scaleB (toB ⟨x, hx⟩).1 ∈ b.domain := by rw [h1]; exact hv
            have hu' : fInv (scaleB (toB ⟨x, hx⟩).1) ∈ a.domain := by
              simp only [fInv, dite_eq_left hv']; exact (F.equiv.symm ⟨_, hv'⟩).property
            have h2 := (L.strictNormalize_spec γ (a.domain_definable.proper _ hu')
              (toB ⟨x, hx⟩).2.2).2.2
            change (fun i => (L.rvtPowAux (γ i) * residueRV ((toA (toB ⟨x, hx⟩)).1 i)).val) = scaleA x
            rw [h2]
            change fInv (scaleB (toB ⟨x, hx⟩).1) = scaleA x
            rw [h1]
            simp only [f, fInv, dite_eq_left hu, dite_eq_left (F.equiv ⟨scaleA x, hu⟩).property,
              Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun ⟨y, hy⟩ => by
          apply Subtype.ext
          apply L.strict_scale_injective η
          · exact (toB (toA ⟨y, hy⟩)).2.1.2.1 rfl
          · exact hy.1.2.1 rfl
          · have hv : scaleB y ∈ b.domain := hy.1.2.2.choose
            have hu : fInv (scaleB y) ∈ a.domain := by
              simp only [fInv, dite_eq_left hv]; exact (F.equiv.symm ⟨scaleB y, hv⟩).property
            have h1 : scaleA (toA ⟨y, hy⟩).1 = fInv (scaleB y) :=
              (L.strictNormalize_spec γ (a.domain_definable.proper _ hu) hy.2).2.2
            have hu' : scaleA (toA ⟨y, hy⟩).1 ∈ a.domain := by rw [h1]; exact hu
            have hv' : f (scaleA (toA ⟨y, hy⟩).1) ∈ b.domain := by
              simp only [f, dite_eq_left hu']; exact (F.equiv ⟨_, hu'⟩).property
            have h2 := (L.strictNormalize_spec η (b.domain_definable.proper _ hv')
              (toA ⟨y, hy⟩).2.2).2.2
            change (fun j => (L.rvtPowAux (η j) * residueRV ((toB (toA ⟨y, hy⟩)).1 j)).val) = scaleB y
            rw [h2]
            change f (scaleA (toA ⟨y, hy⟩).1) = scaleB y
            rw [h1]
            simp only [f, fInv, dite_eq_left hv, dite_eq_left (F.equiv.symm ⟨scaleB y, hv⟩).property,
              Subtype.coe_eta, Equiv.apply_symm_apply] }
    apply lemma_4_1_2 L.hc L.S.model00 L.S.base L.setup_residueField
      (Ap γ η w) (hAp_def γ η w) (Bp γ η w) (hBp_def γ η w) e
    -- Show the graph of `e` is `ResDef` over `K`.
    let π : Fin (b.arity + a.arity) → Fin (a.arity + b.arity) :=
      join b.arity a.arity (Fin.castAdd b.arity) (Fin.natAdd a.arity)
    have hG_def : DefinableOverBase L.baseRVAux (fun _ : Fin (a.arity + b.arity) => .rv)
        {z : Fin (a.arity + b.arity) → M | z ∘ π ∈ graphOn a.domain f ∧ z ∈ sortedUniverse (fun _ => .rv)} :=
      hf_def.preimage_real (fun _ : Fin (a.arity + b.arity) => .rv) π
    let s : Fin (a.arity + b.arity) → CanonicalRV.RVSort M :=
      Fin.append (fun i => L.rvtPowAux (γ i)) (fun j => L.rvtPowAux (η j))
    have hs : ∀ r, (s r).val ∈ L.S.base := fun r =>
      Fin.addCases (fun i => by simp only [s, Fin.append_left]; exact L.rvtPowAux_mem_base (γ i))
        (fun j => by simp only [s, Fin.append_right]; exact L.rvtPowAux_mem_base (η j)) r
    have hgraph_def := resDef_inter (resDef_preimage_comp (Fin.castAdd b.arity) (hAp_def γ η w))
      (resDef_inter (resDef_preimage_comp (Fin.natAdd a.arity) (hBp_def γ η w))
        (resDef_of_scale L.hc s hs _ hG_def))
    convert hgraph_def using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨x, rfl⟩
      have h1 : Fin.append x.1 (e x).1 ∘ Fin.castAdd b.arity = x.1 := by funext i; simp
      have h2 : Fin.append x.1 (e x).1 ∘ Fin.natAdd a.arity = (e x).1 := by funext j; simp
      have hscale_h : (fun r => (s r * residueRV (Fin.append x.1 (e x).1 r)).val) ∘ π ∘ headIndex b.arity a.arity =
          scaleA x.1 := by
        funext i; simp only [Function.comp_apply, π, join_head, s, Fin.append_left, scaleA]
      have hscale_t : (fun r => (s r * residueRV (Fin.append x.1 (e x).1 r)).val) ∘ π ∘ tailIndex b.arity a.arity =
          scaleB (e x).1 := by
        funext j; simp only [Function.comp_apply, π, join_tail, s, Fin.append_right, scaleB]
      refine ⟨by rw [h1]; exact x.2, by rw [h2]; exact (e x).2, ⟨?_, ?_⟩,
        fun r => (s r * residueRV _).property⟩
      · change ((fun r => (s r * residueRV (Fin.append x.1 (e x).1 r)).val) ∘ π) ∘ headIndex b.arity a.arity ∈ a.domain
        rw [Function.comp_assoc, hscale_h]
        exact x.2.1.2.2.choose
      · change f (((fun r => (s r * residueRV (Fin.append x.1 (e x).1 r)).val) ∘ π) ∘ headIndex b.arity a.arity) =
          ((fun r => (s r * residueRV (Fin.append x.1 (e x).1 r)).val) ∘ π) ∘ tailIndex b.arity a.arity
        rw [Function.comp_assoc, hscale_h, Function.comp_assoc, hscale_t]
        have hu : scaleA x.1 ∈ a.domain := x.2.1.2.2.choose
        have hv : f (scaleA x.1) ∈ b.domain := by
          simp only [f, dite_eq_left hu]; exact (F.equiv ⟨scaleA x.1, hu⟩).property
        exact (L.strictNormalize_spec η (b.domain_definable.proper _ hv) x.2.2).2.2.symm
    · rintro ⟨hx, hy, ⟨_, hgf⟩, _⟩
      have hscale_h : ((fun r => (s r * residueRV (z r)).val) ∘ π) ∘ headIndex b.arity a.arity =
          scaleA (z ∘ Fin.castAdd b.arity) := by
        funext i; simp only [Function.comp_apply, π, join_head, s, Fin.append_left, scaleA]
      have hscale_t : ((fun r => (s r * residueRV (z r)).val) ∘ π) ∘ tailIndex b.arity a.arity =
          scaleB (z ∘ Fin.natAdd a.arity) := by
        funext j; simp only [Function.comp_apply, π, join_tail, s, Fin.append_right, scaleB]
      rw [hscale_h, hscale_t] at hgf
      refine ⟨⟨z ∘ Fin.castAdd b.arity, hx⟩, ?_⟩
      have he_eq : (e ⟨z ∘ Fin.castAdd b.arity, hx⟩).1 = z ∘ Fin.natAdd a.arity := by
        apply L.strict_scale_injective η ((e ⟨z ∘ Fin.castAdd b.arity, hx⟩).2.1.2.1 rfl) (hy.1.2.1 rfl)
        have hu : scaleA (z ∘ Fin.castAdd b.arity) ∈ a.domain := hx.1.2.2.choose
        have hv : f (scaleA (z ∘ Fin.castAdd b.arity)) ∈ b.domain := by
          simp only [f, dite_eq_left hu]; exact (F.equiv ⟨_, hu⟩).property
        exact (L.strictNormalize_spec η (b.domain_definable.proper _ hv) hx.2).2.2.trans hgf
      funext r
      refine Fin.addCases (fun i => by simp) (fun j => by rw [Fin.append_right, he_eq]; rfl) r
  -- Partition `evSetGen true a γ w` over `η ∈ PGb`.
  have hpartA (γ : Fin a.arity → WithTop ℤ) (w : ℚ) :
      L.evClassGen true a γ w =
        ∑ η ∈ PGb, resClass L.hc L.S.model00 L.S.base L.setup_residueField (Ap γ η w) (hAp_def γ η w) := by
    have hunion : L.evSetGen true a γ w = ⋃ η ∈ PGb, Ap γ η w := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · intro hx
        let u : Fin a.arity → M := fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val
        have hu : u ∈ L.rvSlice a.domain γ := ⟨hx.2.2.choose, L.matchesPattern_scale γ x hx.1⟩
        obtain ⟨η, hη⟩ := L.slice_tuple_map_integral a.domain_definable f hf_def γ u hu
        have hf_dom : f u ∈ b.domain := by
          simp only [f, dite_eq_left hu.1]; exact (F.equiv ⟨u, hu.1⟩).property
        have hspec := L.strictNormalize_spec η (b.domain_definable.proper _ hf_dom) hη
        have hy_mem : L.strictNormalize η (b.domain_definable.proper _ hf_dom) ∈ L.evSetGen true b η w := by
          refine ⟨hspec.1, fun _ => hspec.2.1, by rw [hspec.2.2]; exact hf_dom, ?_⟩
          rw [hspec.2.2]
          have hwt := F.weight_eq ⟨u, hu.1⟩
          have hf_eq : f u = (F.equiv ⟨u, hu.1⟩).val := dite_eq_left hu.1
          rw [hf_eq, ← hwt]
          exact hx.2.2.choose_spec
        have hη_mem : η ∈ PGb :=
          Finset.mem_image.mpr ⟨(η, w), (L.evZGen_finite true b).mem_toFinset.mpr ⟨_, hy_mem⟩, rfl⟩
        exact ⟨η, hη_mem, hx, hη⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    have hdisj : (PGb : Set (Fin b.arity → WithTop ℤ)).PairwiseDisjoint (fun η => Ap γ η w) := by
      intro η₁ _ η₂ _ hne
      exact Set.disjoint_left.mpr fun x h₁ h₂ => hne (L.matchesPattern_unique h₁.2 h₂.2)
    obtain ⟨hU, hUeq⟩ := resClass_finset_biUnion L.hc L.S.model00 L.S.base L.setup_residueField
      PGb (fun η => Ap γ η w) (fun η _ => hAp_def γ η w) hdisj
    unfold evClassGen
    rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hunion _ hU, hUeq]
    exact Finset.sum_congr rfl fun η hη => dite_eq_left hη
  -- Symmetrically, partition `evSetGen true b η w` over `γ ∈ PGa`.
  have hpartB (η : Fin b.arity → WithTop ℤ) (w : ℚ) :
      L.evClassGen true b η w =
        ∑ γ ∈ PGa, resClass L.hc L.S.model00 L.S.base L.setup_residueField (Bp γ η w) (hBp_def γ η w) := by
    have hunion : L.evSetGen true b η w = ⋃ γ ∈ PGa, Bp γ η w := by
      ext y
      simp only [Set.mem_iUnion]
      constructor
      · intro hy
        let v : Fin b.arity → M := fun j => (L.rvtPowAux (η j) * residueRV (y j)).val
        have hv : v ∈ L.rvSlice b.domain η := ⟨hy.2.2.choose, L.matchesPattern_scale η y hy.1⟩
        obtain ⟨γ, hγ⟩ := L.slice_tuple_map_integral b.domain_definable fInv hfInv_def η v hv
        have hf_dom : fInv v ∈ a.domain := by
          simp only [fInv, dite_eq_left hv.1]; exact (F.equiv.symm ⟨v, hv.1⟩).property
        have hspec := L.strictNormalize_spec γ (a.domain_definable.proper _ hf_dom) hγ
        have hx_mem : L.strictNormalize γ (a.domain_definable.proper _ hf_dom) ∈ L.evSetGen true a γ w := by
          refine ⟨hspec.1, fun _ => hspec.2.1, by rw [hspec.2.2]; exact hf_dom, ?_⟩
          rw [hspec.2.2]
          have hwt := F.weight_eq (F.equiv.symm ⟨v, hv.1⟩)
          have hf_eq : fInv v = (F.equiv.symm ⟨v, hv.1⟩).val := dite_eq_left hv.1
          rw [hf_eq, hwt, Equiv.apply_symm_apply]
          exact hy.2.2.choose_spec
        have hγ_mem : γ ∈ PGa :=
          Finset.mem_image.mpr ⟨(γ, w), (L.evZGen_finite true a).mem_toFinset.mpr ⟨_, hx_mem⟩, rfl⟩
        exact ⟨γ, hγ_mem, hy, hγ⟩
      · rintro ⟨_, _, hy, _⟩; exact hy
    have hdisj : (PGa : Set (Fin a.arity → WithTop ℤ)).PairwiseDisjoint (fun γ => Bp γ η w) := by
      intro γ₁ _ γ₂ _ hne
      exact Set.disjoint_left.mpr fun y h₁ h₂ => hne (L.matchesPattern_unique h₁.2 h₂.2)
    obtain ⟨hU, hUeq⟩ := resClass_finset_biUnion L.hc L.S.model00 L.S.base L.setup_residueField
      PGa (fun γ => Bp γ η w) (fun γ _ => hBp_def γ η w) hdisj
    unfold evClassGen
    rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hunion _ hU, hUeq]
    exact Finset.sum_congr rfl fun γ hγ => dite_eq_left hγ
  -- Sum over `PGa ×ˢ FW` and `PGb ×ˢ FW` and swap summation order.
  have hA_supp : (Function.support fun p : (Fin a.arity → WithTop ℤ) × ℚ =>
      Kι _ false (L.evClassGen true a p.1 p.2) * KL _ false (-p.2)) ⊆ ((PGa ×ˢ FW : Finset _) : Set _) := by
    intro p hp
    have hne : (L.evSetGen true a p.1 p.2).Nonempty := by
      by_contra h
      have hempty : L.evSetGen true a p.1 p.2 = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      apply hp; dsimp only; unfold evClassGen
      rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hempty _
        (resDef_empty (L.S.base : Set M) a.arity),
        resClass_empty L.hc L.S.model00 L.S.base L.setup_residueField, map_zero, zero_mul]
    have hpFa : p ∈ Fa := (L.evZGen_finite true a).mem_toFinset.mpr hne
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hpFa,
      Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.snd hpFa)⟩)
  have hB_supp : (Function.support fun q : (Fin b.arity → WithTop ℤ) × ℚ =>
      Kι _ false (L.evClassGen true b q.1 q.2) * KL _ false (-q.2)) ⊆ ((PGb ×ˢ FW : Finset _) : Set _) := by
    intro q hq
    have hne : (L.evSetGen true b q.1 q.2).Nonempty := by
      by_contra h
      have hempty : L.evSetGen true b q.1 q.2 = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      apply hq; dsimp only; unfold evClassGen
      rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hempty _
        (resDef_empty (L.S.base : Set M) b.arity),
        resClass_empty L.hc L.S.model00 L.S.base L.setup_residueField, map_zero, zero_mul]
    have hqFb : q ∈ Fb := (L.evZGen_finite true b).mem_toFinset.mpr hne
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hqFb,
      Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hqFb)⟩)
  unfold evZGen
  rw [finsum_eq_sum_of_support_subset _ hA_supp, finsum_eq_sum_of_support_subset _ hB_supp,
    Finset.sum_product_right, Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro w _
  simp_rw [hpartA, hpartB, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro η _
  apply Finset.sum_congr rfl
  intro γ _
  rw [hpiece_eq γ η w]

/-- The corrected (strict) bounded-chart invariant `ev^ℤ`, satisfying all five ring axioms
including `iso` (Lemma 4.3). -/
def evZInvariantStrict : DiamondIntegral.Section4.RVBoundedRing.Invariant L.baseRVAux (KVarPt k) where
  value := fun _ a => L.evZGen true a
  unit := L.evZGen_unit true
  product := fun _ _ a b => L.evZGen_product true a b
  iso := fun _ a b F => L.evZGen_iso_strict a b F
  empty := fun _ a ha => L.evZGen_empty true a ha
  scissor := fun _ a b c d h => L.evZGen_scissor true a b c d h

/-- **Lemma 4.3 (strict version)**: `ev^ℤ` with `∀ i, γ i = ⊤ → x i = 0` induces a ring
homomorphism `K μRV^db[*]_K → 𝐊_k`. -/
def evZRingStrict : DiamondIntegral.Section4.RVBoundedRing.Ring L.baseRVAux →+* KVarPt k :=
  DiamondIntegral.Section4.RVBoundedRing.lift L.baseRVAux L.evZInvariantStrict

/-- `evZRingStrict` evaluates on the class of a bounded chart `a` to `L.evZGen true a`. -/
theorem evZRingStrict_objectClass {n : ℕ} (a : BoundedChart L.baseRVAux n) :
    L.evZRingStrict (DiamondIntegral.Section4.RVBoundedRing.objectClass a) = L.evZGen true a :=
  DiamondIntegral.Section4.RVBoundedRing.lift_objectClass L.baseRVAux L.evZInvariantStrict a

/-! ### Part 4: Formal obstruction to `iso` for the unmodified `evSet` (`strict = false`) -/

/-- The bounded degree-0 chart with singleton domain `{![iRVZero]}` and weight `1`, isomorphic
to `RVBoundedRing.unit` via `RVNamedTuples.tupleUnitIso`. -/
def tagZeroBounded : BoundedChart L.baseRVAux 0 :=
  RVBoundedCharts.ofRES (RVNamedTuples.tupleRESChart L.baseRVAux ![iRVZero]
    (by intro i; fin_cases i; exact RVNamedTuples.zero_definable L.baseRVAux))

/-- Under `strict = false` (matching the unmodified `evSet` in `EvZ.lean`), the singleton
`{![iRVZero]}` evaluates to `𝕃` rather than `1`, because the `∞`-coordinate is unconstrained. -/
theorem evZGen_false_tagZero :
    L.evZGen false L.tagZeroBounded = KL (ConsSet.pt k) false 1 := by
  let _ := L.residueAlgebra
  have honly : ∀ p : (Fin L.tagZeroBounded.arity → WithTop ℤ) × ℚ, p ≠ (![⊤], 0) →
      Kι _ false (L.evClassGen false L.tagZeroBounded p.1 p.2) * KL _ false (-p.2) = 0 := by
    rintro ⟨γ, w⟩ hne
    have hempty : L.evSetGen false L.tagZeroBounded γ w = ∅ := by
      ext x
      simp only [evSetGen, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hne_x, _, hdom, hwt⟩
      have hγ : γ = ![⊤] := by
        let i0 : Fin 1 := 0
        funext i
        have hi : i = i0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (show i.val < 1 from i.isLt)))
        rw [hi]
        cases hγ0 : γ i0 with
        | top => rfl
        | coe n =>
          have h0 : (L.rvtPowAux (n : WithTop ℤ) * residueRV (x i0)).val = iRVZero := by
            have hd : (L.rvtPowAux (γ i0) * residueRV (x i0)).val = iRVZero := congrFun hdom i0
            rwa [hγ0] at hd
          have hmul0 : L.rvtPowAux (n : WithTop ℤ) * residueRV (x i0) = 0 :=
            Subtype.ext (h0.trans RVOperations.zero_val.symm)
          have hx0 : residueRV (x i0) ≠ 0 :=
            (residueRV_ne_zero (x i0)).mpr (hne_x i0 (by rw [hγ0]; exact WithTop.coe_ne_top))
          exact (mul_ne_zero (L.rvtPowAux_ne_zero n) hx0 hmul0).elim
      have hw : w = 0 := by
        have h1 : L.tagZeroBounded.correctedWeight (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val) = 1 := by
          change (1 : Γ M) * ∏ i : Fin 0, codeValue (Fin.elim0 i) = 1
          simp
        rw [h1, ← L.ratValueAux_zero] at hwt
        exact L.ratValueAux_injective hwt.symm
      exact hne (Prod.ext hγ hw)
    have hcls : L.evClassGen false L.tagZeroBounded γ w = 0 := by
      unfold evClassGen
      rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hempty _
        (resDef_empty (L.S.base : Set M) L.tagZeroBounded.arity),
        resClass_empty L.hc L.S.model00 L.S.base L.setup_residueField]
    rw [hcls, map_zero, zero_mul]
  change (∑ᶠ p : (Fin L.tagZeroBounded.arity → WithTop ℤ) × ℚ,
    Kι _ false (L.evClassGen false L.tagZeroBounded p.1 p.2) * KL _ false (-p.2)) = _
  rw [finsum_eq_single (fun p : (Fin L.tagZeroBounded.arity → WithTop ℤ) × ℚ =>
    Kι _ false (L.evClassGen false L.tagZeroBounded p.1 p.2) * KL _ false (-p.2)) (![⊤], (0 : ℚ)) honly]
  have huniv : L.evSetGen false L.tagZeroBounded ![⊤] 0 = Set.univ := by
    ext x
    simp only [evSetGen, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨fun i hi => by fin_cases i; exact (hi rfl).elim, fun h => Bool.noConfusion h, ?_, ?_⟩
    · change (fun i : Fin 1 => (L.rvtPowAux ((![⊤] : Fin 1 → WithTop ℤ) i) * residueRV (x i)).val) = ![iRVZero]
      funext i; fin_cases i
      simp [RVOperations.zero_val]
    · change (1 : Γ M) * ∏ i : Fin 0, codeValue (Fin.elim0 i) = L.ratValueAux 0
      simp [L.ratValueAux_zero]
  have hcls : L.evClassGen false L.tagZeroBounded ![⊤] 0 = K0.L (ConsSet.pt k) false := by
    unfold evClassGen
    change resClass L.hc L.S.model00 L.S.base L.setup_residueField
      (L.evSetGen false L.tagZeroBounded ![⊤] 0) _ = _
    rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField huniv _
      (resDef_univ (L.S.base : Set M) 1)]
    exact resClass_univ_one L.hc L.S.model00 L.S.base L.setup_residueField _
  rw [hcls, Kι_K0_L, neg_zero, KL_zero, mul_one]

/-- **Obstruction theorem**: invariance under `RVMeasuredCharts.Iso` for the unmodified `evSet`
(`strict = false`, omitting `∀ i, γ i = ⊤ → x i = 0`) implies `𝕃 = 1` in `𝐊_k`. -/
theorem evZGen_false_iso_implies_L_eq_one
    (hiso : ∀ a b : BoundedChart L.baseRVAux 0,
      Iso a.toChart b.toChart → L.evZGen false a = L.evZGen false b) :
    KL (ConsSet.pt k) false 1 = 1 := by
  have h := hiso L.tagZeroBounded (RVBoundedRing.unit L.baseRVAux)
    (RVNamedTuples.tupleUnitIso L.baseRVAux ![iRVZero]
      (by intro i; fin_cases i; exact RVNamedTuples.zero_definable L.baseRVAux))
  rw [L.evZGen_false_tagZero, L.evZGen_unit false] at h
  exact h

/-! ### Part 5: Lemma 4.4 (`evZGen_blowup`, for both `strict = false` and `strict = true`) -/

/-- **Lemma 4.4 (chart level)**: for every annular blowup datum `D` and both `strict : Bool`,
`ev^ℤ(shell) + ev^ℤ(endpoint) = ev^ℤ(source)`. -/
theorem evZGen_blowup (strict : Bool) {n : ℕ}
    (D : DiamondIntegral.Section4.RelativeAnnularGenerators.AnnularDatum L.baseRVAux n) :
    L.evZGen strict (BlowupRelation.shellBounded D.chart D.coordinate D.finite D.aperture D.bounded) +
      L.evZGen strict (BlowupRelation.endpointBounded D.chart D.coordinate D.finite D.aperture D.bounded) =
      L.evZGen strict (BlowupRelation.sourceBounded D.chart D.bounded) := by
  classical
  let _ := L.residueAlgebra
  let r := D.chart
  let j := D.coordinate
  let hfin := D.finite
  let τ := D.aperture
  let hb := D.bounded
  let src := BlowupRelation.sourceBounded r hb
  let endpt := BlowupRelation.endpointBounded r j hfin τ hb
  let sh := BlowupRelation.shellBounded r j hfin τ hb
  -- Finite support of `src`, and finite set `Fd : Finset ℕ` of occurring aperture valuations `d`.
  let Fsrc : Finset ((Fin r.arity → WithTop ℤ) × ℚ) := (L.evZGen_finite strict src).toFinset
  have hτ_int (γ : Fin r.arity → WithTop ℤ) (u : Fin r.arity → M) (hu : u ∈ L.rvSlice r.domain γ) :
      ∃ d : ℕ, codeValue (τ.aperture u) = L.vt ^ (d : ℤ) := by
    have hnz : NonzeroRV (τ.aperture u) := τ.nonzero u hu.1
    obtain ⟨z, hz⟩ := (L.slice_scalar_map_finite_integral r.domain_definable τ.aperture
      τ.graph_definable γ).2 u hu hnz
    have hz_nn : (0 : ℤ) ≤ z := by
      have h1le : (1 : Γ M) ≤ L.vt ^ z := hz ▸ τ.nonnegative u hu.1
      rw [← zpow_zero L.vt] at h1le
      exact L.vt_zpow_strictMono.le_iff_le.mp h1le
    obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hz_nn
    exact ⟨d, hz⟩
  -- For each `γ`, the set of occurring aperture valuations `d : ℕ` on `rvSlice r.domain γ` is finite.
  have hFd_γ (γ : Fin r.arity → WithTop ℤ) :
      ({d : ℕ | ∃ u ∈ L.rvSlice r.domain γ, codeValue (τ.aperture u) = L.vt ^ (d : ℤ)}).Finite := by
    have hf := (L.slice_scalar_map_finite_integral r.domain_definable τ.aperture τ.graph_definable γ).1
    apply (hf.preimage (f := fun d : ℕ => L.vt ^ (d : ℤ)) (fun d₁ _ d₂ _ h =>
      Int.ofNat.inj (L.vt_zpow_injective h))).subset
    rintro d ⟨u, hu, hval⟩
    exact ⟨u, hu, τ.nonzero u hu.1, hval⟩
  let Fd : Finset ℕ := (Fsrc.image Prod.fst).biUnion (fun γ => (hFd_γ γ).toFinset)
  -- The aperture-level pieces `Ud γ w d ⊆ evSetGen strict src γ w`.
  let Ud (γ : Fin r.arity → WithTop ℤ) (w : ℚ) (d : ℕ) : Set (Fin r.arity → Res M) :=
    {x | x ∈ L.evSetGen strict src γ w ∧
      codeValue (τ.aperture (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val)) = L.vt ^ (d : ℤ)}
  have hUd_def (γ : Fin r.arity → WithTop ℤ) (w : ℚ) (d : ℕ) : ResDef (L.S.base : Set M) (Ud γ w d) := by
    let Wd : Set (Fin r.arity → M) := {u | u ∈ r.domain ∧ codeValue (τ.aperture u) = L.vt ^ (d : ℤ)}
    have hWd : DefinableOverBase L.baseRVAux (fun _ : Fin r.arity => .rv) Wd := by
      have hvol := BlowupRelation.codeValue_volume_definable r.domain r.domain_definable
        τ.aperture τ.graph_definable τ.nonzero
      have hd_def : GammaDefinableClosureAtBase L.baseRVAux (L.vt ^ (d : ℤ)) := by
        simpa only [L.ratValueAux_intCast (d : ℤ)] using L.ratValueAux_definable_base (d : ℤ)
      have hproj : DefinableOverBase L.baseRVAux (fun _ : Fin r.arity => .rv)
          ((fun v : Fin (r.arity + 1) → M => v ∘ Fin.succ) '' _) :=
        (hvol.inter (hd_def.preimage_real (fun _ : Fin (r.arity + 1) => .rv)
          (fun _ : Fin 1 => (0 : Fin (r.arity + 1))))).image_real Fin.succ
      convert hproj using 1
      ext u
      constructor
      · rintro ⟨hu, hval⟩
        obtain ⟨t, ht, htv⟩ := EndpointLogic.codeValue_surjective (L.vt ^ (d : ℤ))
        let v : Fin (r.arity + 1) → M := Fin.cons t u
        have hvs : v ∈ sortedUniverse (fun _ => .rv) :=
          fun l => Fin.cases ht.1 (fun i => r.domain_definable.proper u hu i) l
        refine ⟨v, ⟨⟨by rw [show Fin.tail v = u from funext fun _ => rfl]; exact hu, ht,
          by dsimp only; rw [show v 0 = t from rfl, show Fin.tail v = u from funext fun _ => rfl, hval]; exact htv⟩,
          (gammaPullback_mem_codeValue_iff _ t ht).mpr htv, hvs⟩, funext fun _ => rfl⟩
      · rintro ⟨v, ⟨⟨hv, hv0, hval⟩, hvd, _⟩, rfl⟩
        exact ⟨hv, hval.symm.trans ((gammaPullback_mem_codeValue_iff _ (v 0) hv0).mp hvd)⟩
    have hsc := resDef_of_scale L.hc (fun i => L.rvtPowAux (γ i))
      (fun i => L.rvtPowAux_mem_base (γ i)) Wd hWd
    let Ssrc : Set (Fin r.arity → Res M) := L.evSetGen strict src γ w
    have hsrc_def : ResDef (L.S.base : Set M) Ssrc := L.evSetGen_resDef strict src γ w
    have hUd_eq : Ud γ w d =
        Ssrc ∩ {x : Fin r.arity → Res M | (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val) ∈ Wd} := by
      ext x
      simp only [Ud, Ssrc, Wd, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hx, hd⟩ => ⟨hx, hx.2.2.choose, hd⟩, fun ⟨hx, _, hd⟩ => ⟨hx, hd⟩⟩
    rw [hUd_eq]
    exact resDef_inter hsrc_def hsc
  -- 1. Partition of `evSetGen strict src γ w` into `⋃ d ∈ Fd, Ud γ w d`.
  have hsrc_part (p : (Fin r.arity → WithTop ℤ) × ℚ) (hp : p ∈ Fsrc) :
      L.evClassGen strict src p.1 p.2 =
        ∑ d ∈ Fd, resClass L.hc L.S.model00 L.S.base L.setup_residueField (Ud p.1 p.2 d) (hUd_def p.1 p.2 d) := by
    have hunion : (L.evSetGen strict src p.1 p.2 : Set (Fin r.arity → Res M)) = ⋃ d ∈ Fd, Ud p.1 p.2 d := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · intro hx
        let u : Fin r.arity → M := fun i => (L.rvtPowAux (p.1 i) * residueRV (x i)).val
        have hu : u ∈ L.rvSlice r.domain p.1 := ⟨hx.2.2.choose, L.matchesPattern_scale p.1 x hx.1⟩
        obtain ⟨d, hd⟩ := hτ_int p.1 u hu
        have hd_mem : d ∈ Fd :=
          Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_image_of_mem Prod.fst hp,
            (hFd_γ p.1).mem_toFinset.mpr ⟨u, hu, hd⟩⟩
        exact ⟨d, hd_mem, hx, hd⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    have hdisj : (Fd : Set ℕ).PairwiseDisjoint (fun d => Ud p.1 p.2 d) := by
      intro d₁ _ d₂ _ hne
      exact Set.disjoint_left.mpr fun x h₁ h₂ =>
        hne (Int.ofNat.inj (L.vt_zpow_injective (h₁.2.symm.trans h₂.2)))
    obtain ⟨hU, hUeq⟩ := resClass_finset_biUnion L.hc L.S.model00 L.S.base L.setup_residueField
      Fd (fun d => Ud p.1 p.2 d) (fun d _ => hUd_def p.1 p.2 d) hdisj
    unfold evClassGen
    rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hunion _ hU, hUeq]
    exact Finset.sum_congr rfl fun d hd => dite_eq_left hd
  -- Helpers: endpoint and shell corrected weights.
  have hendpt_wt (v : Fin (1 + r.arity) → M) (hv : v ∈ endpt.domain) :
      endpt.correctedWeight v = r.correctedWeight (v ∘ headIndex 1 r.arity) * codeValue (τ.aperture (v ∘ headIndex 1 r.arity)) := by
    have h1 := BlowupRelation.endpointBase_weight r j hfin τ (v ∘ headIndex 1 r.arity) hv.1
    rw [BlowupRelation.baseChart_weight] at h1
    change r.volume (v ∘ headIndex 1 r.arity) *
      ∏ l, codeValue (AnnularBlowup.blownCoordinate r j (v ∘ headIndex 1 r.arity) (v (BlowupChart.aIdx r)) l) = _
    rw [BlowupChart.graph_aperture r τ hv]
    exact h1
  have hsh_wt (v : Fin (1 + (1 + r.arity)) → M) (hv : v ∈ BlowupChart.shellDomain r τ) :
      sh.correctedWeight v = r.correctedWeight (v ∘ BlowupChart.xIdx r) * codeValue (v (BlowupChart.sIdx r)) :=
    BlowupRelation.shell_weight r j hfin τ v hv
  -- 2. Bijection `Ud γ w d ≃ evSetGen strict endpt (join 1 r.arity γ ![(d : ℤ)]) (w + d)`.
  have hendpt_cls (γ : Fin r.arity → WithTop ℤ) (w : ℚ) (d : ℕ) :
      L.evClassGen strict endpt (join 1 r.arity γ ![(d : ℤ)]) (w + (d : ℚ)) =
        resClass L.hc L.S.model00 L.S.base L.setup_residueField (Ud γ w d) (hUd_def γ w d) := by
    let γE : Fin (1 + r.arity) → WithTop ℤ := join 1 r.arity γ ![(d : ℤ)]
    let wE : ℚ := w + (d : ℚ)
    let YE : Set (Fin (1 + r.arity) → Res M) := L.evSetGen strict endpt γE wE
    have hYE_def : ResDef (L.S.base : Set M) YE := L.evSetGen_resDef strict endpt γE wE
    let scaleG (x : Fin r.arity → Res M) : Fin r.arity → M := fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val
    let scaleE (y : Fin (1 + r.arity) → Res M) : Fin (1 + r.arity) → M := fun l => (L.rvtPowAux (γE l) * residueRV (y l)).val
    have hscaleE_join (x : Fin r.arity → Res M) (t : Res M) :
        scaleE (join 1 r.arity x ![t]) = join 1 r.arity (scaleG x) ![(L.rvtPowAux (d : ℤ) * residueRV t).val] := by
      rw [← join_reconstruct 1 r.arity (scaleE (join 1 r.arity x ![t]))]
      congr 1
      · funext i; simp only [Function.comp_apply, scaleE, γE, join_head, scaleG]
      · funext l; fin_cases l; simp only [Function.comp_apply, scaleE, γE, join_tail]; rfl
    have hτ_res (x : Fin r.arity → Res M) (hx : x ∈ Ud γ w d) :
        let u := scaleG x
        let hnz : NonzeroRV (τ.aperture u) := τ.nonzero u hx.1.2.2.choose
        let t := residuePart ((⟨τ.aperture u, hnz.1⟩ : CanonicalRV.RVSort M) / L.rvtPowAux (d : ℤ))
        t ≠ 0 ∧ (L.rvtPowAux (d : ℤ) * residueRV t).val = τ.aperture u := by
      intro u hnz t
      have hvrv : Values.vrv (⟨τ.aperture u, hnz.1⟩ : CanonicalRV.RVSort M) =
          Values.vrv (L.rvtPowAux (d : ℤ)) := by
        rw [L.vrv_rvtPowAux_coe (d : ℤ)]
        have hc := RVMeasuredBounds.finiteValue_vrv ⟨τ.aperture u, hnz.1⟩
        have hne : Values.vrv (⟨τ.aperture u, hnz.1⟩ : CanonicalRV.RVSort M) ≠ Values.infinity :=
          fun h => hnz.2 ((Values.vrv_eq_infinity_iff ⟨τ.aperture u, hnz.1⟩).mp h)
        rw [RVMeasuredBounds.finiteValue, dite_eq_left hne] at hc
        exact congrArg Subtype.val (hc.trans hx.2)
      have hmul : L.rvtPowAux (d : ℤ) * residueRV t = ⟨τ.aperture u, hnz.1⟩ := by
        change L.rvtPowAux (d : ℤ) * residueRV (residuePart (_ / L.rvtPowAux (d : ℤ))) = _
        rw [residueRV_part (residue_ratio_inK hvrv), mul_comm, div_mul_cancel₀ _ (L.rvtPowAux_ne_zero d)]
      refine ⟨?_, congrArg Subtype.val hmul⟩
      intro ht0
      rw [ht0, residueRV_zero, mul_zero] at hmul
      exact hnz.2 ((congrArg Subtype.val hmul.symm).trans RVOperations.zero_val)
    let toE : Ud γ w d → YE := fun ⟨x, hx⟩ =>
      let u := scaleG x
      let hnz : NonzeroRV (τ.aperture u) := τ.nonzero u hx.1.2.2.choose
      let t := residuePart ((⟨τ.aperture u, hnz.1⟩ : CanonicalRV.RVSort M) / L.rvtPowAux (d : ℤ))
      let ht := hτ_res x hx
      ⟨join 1 r.arity x ![t], by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro l hl
          exact GammaBoundedProducts.all_coordinates 1 r.arity
            (fun p : WithTop ℤ × Res M => p.1 ≠ ⊤ → p.2 ≠ 0) (fun q => (γE q, join 1 r.arity x ![t] q))
            (fun i hi => by simp only [γE, join_head] at hi ⊢; exact hx.1.1 i hi)
            (fun j _ => by fin_cases j; simp only [join_tail]; exact ht.1) l hl
        · intro hs l hl
          exact GammaBoundedProducts.all_coordinates 1 r.arity
            (fun p : WithTop ℤ × Res M => p.1 = ⊤ → p.2 = 0) (fun q => (γE q, join 1 r.arity x ![t] q))
            (fun i hi => by simp only [γE, join_head] at hi ⊢; exact hx.1.2.1 hs i hi)
            (fun j hj => by fin_cases j; simp only [γE, join_tail] at hj; exact (WithTop.coe_ne_top hj).elim) l hl
        · change scaleE (join 1 r.arity x ![t]) ∈ (BlowupChart.graphChart r τ).domain
          rw [hscaleE_join]
          refine ⟨?_, ?_⟩
          · rw [show join 1 r.arity (scaleG x) _ ∘ headIndex 1 r.arity = scaleG x from funext (join_head 1 r.arity _ _)]
            exact hx.1.2.2.choose
          · change ![τ.aperture (join 1 r.arity (scaleG x) _ ∘ headIndex 1 r.arity)] = join 1 r.arity (scaleG x) _ ∘ tailIndex 1 r.arity
            rw [show join 1 r.arity (scaleG x) _ ∘ headIndex 1 r.arity = scaleG x from funext (join_head 1 r.arity _ _),
              show join 1 r.arity (scaleG x) _ ∘ tailIndex 1 r.arity = ![(L.rvtPowAux (d : ℤ) * residueRV t).val] from funext (join_tail 1 r.arity _ _)]
            funext l; fin_cases l; exact ht.2.symm
        · change endpt.correctedWeight (scaleE (join 1 r.arity x ![t])) = L.ratValueAux wE
          have hdom : scaleE (join 1 r.arity x ![t]) ∈ endpt.domain := by
            change scaleE (join 1 r.arity x ![t]) ∈ (BlowupChart.graphChart r τ).domain
            rw [hscaleE_join]
            refine ⟨by rw [show join 1 r.arity (scaleG x) _ ∘ headIndex 1 r.arity = scaleG x from funext (join_head 1 r.arity _ _)]; exact hx.1.2.2.choose, ?_⟩
            rw [show join 1 r.arity (scaleG x) _ ∘ headIndex 1 r.arity = scaleG x from funext (join_head 1 r.arity _ _),
              show join 1 r.arity (scaleG x) _ ∘ tailIndex 1 r.arity = ![(L.rvtPowAux (d : ℤ) * residueRV t).val] from funext (join_tail 1 r.arity _ _)]
            funext l; fin_cases l; exact ht.2.symm
          have hsrc_wt : r.correctedWeight (scaleG x) = L.ratValueAux w := hx.1.2.2.choose_spec
          rw [hendpt_wt _ hdom, hscaleE_join,
            show join 1 r.arity (scaleG x) _ ∘ headIndex 1 r.arity = scaleG x from funext (join_head 1 r.arity _ _),
            hsrc_wt, hx.2, ← L.ratValueAux_intCast (d : ℤ), ← L.ratValueAux_add]
          rfl⟩
    let ofE : YE → Ud γ w d := fun ⟨y, hy⟩ =>
      let x := y ∘ headIndex 1 r.arity
      let t := y (tailIndex 1 r.arity 0)
      have hscale_h : scaleE y ∘ headIndex 1 r.arity = scaleG x := by
        funext i; simp only [Function.comp_apply, scaleE, γE, join_head, scaleG, x]
      have hdom : scaleE y ∈ (BlowupChart.graphChart r τ).domain := hy.2.2.choose
      have hap : τ.aperture (scaleG x) = (L.rvtPowAux (d : ℤ) * residueRV t).val := by
        have h1 := BlowupChart.graph_aperture r τ hdom
        rw [hscale_h] at h1
        exact h1.symm.trans (by simp only [scaleE, BlowupChart.aIdx, γE, join_tail, Matrix.cons_val_zero, t])
      have ht0 : t ≠ 0 := hy.1 (tailIndex 1 r.arity 0) (by simp only [γE, join_tail, Matrix.cons_val_zero]; exact WithTop.coe_ne_top)
      have hcd : codeValue (τ.aperture (scaleG x)) = L.vt ^ (d : ℤ) := by
        rw [hap]
        have hvrv := L.vrv_rvtPowAux_mul_residueRV (d : ℤ) t (fun _ => ht0)
        rw [L.vrv_rvtPowAux_coe (d : ℤ)] at hvrv
        have hc := RVMeasuredBounds.finiteValue_vrv (L.rvtPowAux (d : ℤ) * residueRV t)
        rw [hvrv, RVMeasuredBounds.finiteValue, dite_eq_left (L.vt ^ (d : ℤ)).property] at hc
        exact hc.symm
      ⟨x, ⟨⟨fun i hi => hy.1 (headIndex 1 r.arity i) (by simpa only [γE, join_head] using hi),
        fun hs i hi => hy.2.1 hs (headIndex 1 r.arity i) (by simpa only [γE, join_head] using hi),
        by change scaleG x ∈ r.domain; rw [← hscale_h]; exact hdom.1, by
          have hwt := hy.2.2.choose_spec
          change endpt.correctedWeight (scaleE y) = L.ratValueAux (w + (d : ℚ)) at hwt
          rw [hendpt_wt _ hdom, hscale_h, hcd, L.ratValueAux_add,
            show L.ratValueAux (d : ℚ) = L.vt ^ (d : ℤ) from by
              simpa only [Int.cast_natCast] using L.ratValueAux_intCast (d : ℤ)] at hwt
          exact mul_right_cancel hwt⟩, hcd⟩⟩
    let e : YE ≃ Ud γ w d :=
      { toFun := ofE
        invFun := toE
        left_inv := fun ⟨y, hy⟩ => by
          apply Subtype.ext
          change join 1 r.arity (y ∘ headIndex 1 r.arity) ![_] = y
          conv_rhs => rw [← join_reconstruct 1 r.arity y]
          congr 1
          funext l; fin_cases l
          have hdom : scaleE y ∈ (BlowupChart.graphChart r τ).domain := hy.2.2.choose
          have hscale_h : scaleE y ∘ headIndex 1 r.arity = scaleG (y ∘ headIndex 1 r.arity) := by
            funext i; simp only [Function.comp_apply, scaleE, γE, join_head, scaleG]
          have hap : τ.aperture (scaleG (y ∘ headIndex 1 r.arity)) =
              (L.rvtPowAux (d : ℤ) * residueRV (y (tailIndex 1 r.arity 0))).val := by
            have h1 := BlowupChart.graph_aperture r τ hdom
            rw [hscale_h] at h1
            exact h1.symm.trans (by simp only [scaleE, BlowupChart.aIdx, γE, join_tail, Matrix.cons_val_zero])
          have ht := (hτ_res (ofE ⟨y, hy⟩).1 (ofE ⟨y, hy⟩).2).2
          exact residueRV_injective (mul_left_cancel₀ (L.rvtPowAux_ne_zero d) (Subtype.ext (ht.trans hap)))
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (funext (join_head 1 r.arity x _)) }
    unfold evClassGen
    change resClass L.hc L.S.model00 L.S.base L.setup_residueField YE hYE_def = _
    apply lemma_4_1_2 L.hc L.S.model00 L.S.base L.setup_residueField YE hYE_def _ _ e
    -- Graph of `e`: `w ∘ castAdd ∈ YE ∧ w ∘ natAdd ∈ Ud ∧ ∀ i, w (natAdd i) = w (castAdd (headIndex i))`.
    have hcoord : ResDef (L.S.base : Set M)
        {z : Fin ((1 + r.arity) + r.arity) → Res M |
          ∀ i : Fin r.arity, z (Fin.natAdd (1 + r.arity) i) = z (Fin.castAdd r.arity (headIndex 1 r.arity i))} := by
      have h := L.resDef_forall_finset Finset.univ
        (fun i z => z (Fin.natAdd (1 + r.arity) i) = z (Fin.castAdd r.arity (headIndex 1 r.arity i)))
        (fun i _ => L.resDef_coord_eq _ _)
      convert h using 1; ext z; simp
    convert resDef_inter (resDef_preimage_comp (Fin.castAdd r.arity) hYE_def)
      (resDef_inter (resDef_preimage_comp (Fin.natAdd (1 + r.arity)) (hUd_def γ w d)) hcoord) using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨y, rfl⟩
      have hl : Fin.append y.1 (e y).1 ∘ Fin.castAdd r.arity = y.1 := by funext i; simp
      have hr : Fin.append y.1 (e y).1 ∘ Fin.natAdd (1 + r.arity) = (e y).1 := by funext i; simp
      refine ⟨by rw [hl]; exact y.2, by rw [hr]; exact (e y).2, fun i => by simp [e, ofE]⟩
    · rintro ⟨hy, _, hall⟩
      refine ⟨⟨z ∘ Fin.castAdd r.arity, hy⟩, ?_⟩
      funext l
      refine Fin.addCases (fun i => by simp) (fun i => by rw [Fin.append_right]; exact hall i) l
  -- 3. Bijection `{p : Fin (1 + r.arity) → Res M | p ∘ headIndex ∈ Ud ∧ p (tailIndex 0) ≠ 0} ≃ evSetGen strict sh ...`.
  have hsh_cls (γ : Fin r.arity → WithTop ℤ) (w : ℚ) (d i : ℕ) (hi1 : 1 ≤ i) (hid : i ≤ d) :
      L.evClassGen strict sh (join 1 (1 + r.arity) (join 1 r.arity γ ![(d : ℤ)]) ![(i : ℤ)]) (w + (i : ℚ)) =
        resClass L.hc L.S.model00 L.S.base L.setup_residueField (Ud γ w d) (hUd_def γ w d) *
          (K0.L (ConsSet.pt k) false - 1) := by
    let γE : Fin (1 + r.arity) → WithTop ℤ := join 1 r.arity γ ![(d : ℤ)]
    let γS : Fin (1 + (1 + r.arity)) → WithTop ℤ := join 1 (1 + r.arity) γE ![(i : ℤ)]
    let wS : ℚ := w + (i : ℚ)
    let YS : Set (Fin (1 + (1 + r.arity)) → Res M) := L.evSetGen strict sh γS wS
    have hYS_def : ResDef (L.S.base : Set M) YS := L.evSetGen_resDef strict sh γS wS
    let scaleG (x : Fin r.arity → Res M) : Fin r.arity → M := fun l => (L.rvtPowAux (γ l) * residueRV (x l)).val
    let scaleS (y : Fin (1 + (1 + r.arity)) → Res M) : Fin (1 + (1 + r.arity)) → M :=
      fun l => (L.rvtPowAux (γS l) * residueRV (y l)).val
    let P : Set (Fin (1 + r.arity) → Res M) :=
      {p | p ∘ headIndex 1 r.arity ∈ Ud γ w d ∧ p ∘ tailIndex 1 r.arity ∈ {s : Fin 1 → Res M | s 0 ≠ 0}}
    have hU1 : ResDef (L.S.base : Set M) {s : Fin 1 → Res M | s 0 ≠ 0} :=
      resDef_coord_ne_zero (L.S.base : Set M) L.hc (0 : Fin 1)
    have hP_def : ResDef (L.S.base : Set M) P :=
      resDef_inter (resDef_preimage_comp (headIndex 1 r.arity) (hUd_def γ w d))
        (resDef_preimage_comp (tailIndex 1 r.arity) hU1)
    have hP_cls : resClass L.hc L.S.model00 L.S.base L.setup_residueField P hP_def =
        resClass L.hc L.S.model00 L.S.base L.setup_residueField (Ud γ w d) (hUd_def γ w d) *
          (K0.L (ConsSet.pt k) false - 1) := by
      rw [resClass_prod_join L.hc L.S.model00 L.S.base L.setup_residueField (hUd_def γ w d) hU1,
        resClass_units L.hc L.S.model00 L.S.base L.setup_residueField hU1]
    rw [← hP_cls]
    have hscaleS_join (x : Fin r.arity → Res M) (t s : Res M) :
        scaleS (join 1 (1 + r.arity) (join 1 r.arity x ![t]) ![s]) =
          join 1 (1 + r.arity) (join 1 r.arity (scaleG x) ![(L.rvtPowAux (d : ℤ) * residueRV t).val])
            ![(L.rvtPowAux (i : ℤ) * residueRV s).val] := by
      rw [← join_reconstruct 1 (1 + r.arity) (scaleS (join 1 (1 + r.arity) (join 1 r.arity x ![t]) ![s]))]
      congr 1
      · rw [← join_reconstruct 1 r.arity (scaleS (join 1 (1 + r.arity) (join 1 r.arity x ![t]) ![s]) ∘ headIndex 1 (1 + r.arity))]
        congr 1
        · funext l; simp only [Function.comp_apply, scaleS, γS, γE, join_head, scaleG]
        · funext l; fin_cases l; simp only [Function.comp_apply, scaleS, γS, γE, join_head, join_tail]; rfl
      · funext l; fin_cases l; simp only [Function.comp_apply, scaleS, γS, join_tail]; rfl
    have hτ_res (x : Fin r.arity → Res M) (hx : x ∈ Ud γ w d) :
        let u := scaleG x
        let hnz : NonzeroRV (τ.aperture u) := τ.nonzero u hx.1.2.2.choose
        let t := residuePart ((⟨τ.aperture u, hnz.1⟩ : CanonicalRV.RVSort M) / L.rvtPowAux (d : ℤ))
        t ≠ 0 ∧ (L.rvtPowAux (d : ℤ) * residueRV t).val = τ.aperture u := by
      intro u hnz t
      have hvrv : Values.vrv (⟨τ.aperture u, hnz.1⟩ : CanonicalRV.RVSort M) =
          Values.vrv (L.rvtPowAux (d : ℤ)) := by
        rw [L.vrv_rvtPowAux_coe (d : ℤ)]
        have hc := RVMeasuredBounds.finiteValue_vrv ⟨τ.aperture u, hnz.1⟩
        have hne : Values.vrv (⟨τ.aperture u, hnz.1⟩ : CanonicalRV.RVSort M) ≠ Values.infinity :=
          fun h => hnz.2 ((Values.vrv_eq_infinity_iff ⟨τ.aperture u, hnz.1⟩).mp h)
        rw [RVMeasuredBounds.finiteValue, dite_eq_left hne] at hc
        exact congrArg Subtype.val (hc.trans hx.2)
      have hmul : L.rvtPowAux (d : ℤ) * residueRV t = ⟨τ.aperture u, hnz.1⟩ := by
        change L.rvtPowAux (d : ℤ) * residueRV (residuePart (_ / L.rvtPowAux (d : ℤ))) = _
        rw [residueRV_part (residue_ratio_inK hvrv), mul_comm, div_mul_cancel₀ _ (L.rvtPowAux_ne_zero d)]
      refine ⟨?_, congrArg Subtype.val hmul⟩
      intro ht0
      rw [ht0, residueRV_zero, mul_zero] at hmul
      exact hnz.2 ((congrArg Subtype.val hmul.symm).trans RVOperations.zero_val)
    have hcode_s (s : Res M) (hs : s ≠ 0) :
        NonzeroRV (L.rvtPowAux (i : ℤ) * residueRV s).val ∧
          codeValue (L.rvtPowAux (i : ℤ) * residueRV s).val = L.vt ^ (i : ℤ) := by
      have hmul_ne : L.rvtPowAux (i : ℤ) * residueRV s ≠ 0 :=
        mul_ne_zero (L.rvtPowAux_ne_zero i) ((residueRV_ne_zero s).mpr hs)
      have hnz : NonzeroRV (L.rvtPowAux (i : ℤ) * residueRV s).val :=
        ⟨(L.rvtPowAux (i : ℤ) * residueRV s).property, fun h => hmul_ne (Subtype.ext (h.trans RVOperations.zero_val.symm))⟩
      refine ⟨hnz, ?_⟩
      have hvrv := L.vrv_rvtPowAux_mul_residueRV (i : ℤ) s (fun _ => hs)
      rw [L.vrv_rvtPowAux_coe (i : ℤ)] at hvrv
      have hc := RVMeasuredBounds.finiteValue_vrv (L.rvtPowAux (i : ℤ) * residueRV s)
      rw [hvrv, RVMeasuredBounds.finiteValue, dite_eq_left (L.vt ^ (i : ℤ)).property] at hc
      exact hc.symm
    let toS : P → YS := fun ⟨p, hp⟩ =>
      let x := p ∘ headIndex 1 r.arity
      let s := p (tailIndex 1 r.arity 0)
      let hx : x ∈ Ud γ w d := hp.1
      let hs : s ≠ 0 := hp.2
      let u := scaleG x
      let hnz : NonzeroRV (τ.aperture u) := τ.nonzero u hx.1.2.2.choose
      let t := residuePart ((⟨τ.aperture u, hnz.1⟩ : CanonicalRV.RVSort M) / L.rvtPowAux (d : ℤ))
      have ht : t ≠ 0 ∧ (L.rvtPowAux (d : ℤ) * residueRV t).val = τ.aperture u := hτ_res x hx
      let hcs := hcode_s s hs
      have hdom : scaleS (join 1 (1 + r.arity) (join 1 r.arity x ![t]) ![s]) ∈ BlowupChart.shellDomain r τ := by
        rw [hscaleS_join]
        apply (VariableApertureRayCancellation.annularChart_join_iff
          (BlowupChart.graphChart r τ) (BlowupChart.aIdx r)
          (BlowupChart.graph_aperture_nonzero r τ) _ _).mpr
        refine ⟨⟨by rw [show join 1 r.arity (scaleG x) _ ∘ headIndex 1 r.arity = scaleG x from funext (join_head 1 r.arity _ _)]; exact hx.1.2.2.choose, ?_⟩,
          fun l => by fin_cases l; exact hcs.1, ?_, ?_⟩
        · rw [show join 1 r.arity (scaleG x) _ ∘ headIndex 1 r.arity = scaleG x from funext (join_head 1 r.arity _ _),
            show join 1 r.arity (scaleG x) _ ∘ tailIndex 1 r.arity = ![(L.rvtPowAux (d : ℤ) * residueRV t).val] from funext (join_tail 1 r.arity _ _)]
          funext l; fin_cases l; exact ht.2.symm
        · simp only [Matrix.cons_val_zero, hcs.2]
          simpa only [zpow_zero] using L.vt_zpow_strictMono (show (0 : ℤ) < (i : ℤ) by omega)
        · simp only [BlowupChart.aIdx, join_tail, Matrix.cons_val_zero, hcs.2, ht.2, u]
          rw [hx.2]
          exact L.vt_zpow_strictMono.monotone (Int.ofNat_le.mpr hid)
      ⟨join 1 (1 + r.arity) (join 1 r.arity x ![t]) ![s], by
        refine ⟨?_, ?_, hdom, ?_⟩
        · intro l hl
          exact GammaBoundedProducts.all_coordinates 1 (1 + r.arity)
            (fun q : WithTop ℤ × Res M => q.1 ≠ ⊤ → q.2 ≠ 0)
            (fun q => (γS q, join 1 (1 + r.arity) (join 1 r.arity x ![t]) ![s] q))
            (fun l' hl' => by
              simp only [γS, join_head] at hl' ⊢
              exact GammaBoundedProducts.all_coordinates 1 r.arity
                (fun q : WithTop ℤ × Res M => q.1 ≠ ⊤ → q.2 ≠ 0) (fun q => (γE q, join 1 r.arity x ![t] q))
                (fun a ha => by simp only [γE, join_head] at ha ⊢; exact hx.1.1 a ha)
                (fun b _ => by fin_cases b; simp only [join_tail]; exact ht.1) l' hl')
            (fun b _ => by fin_cases b; simp only [join_tail]; exact hs) l hl
        · intro hst l hl
          exact GammaBoundedProducts.all_coordinates 1 (1 + r.arity)
            (fun q : WithTop ℤ × Res M => q.1 = ⊤ → q.2 = 0)
            (fun q => (γS q, join 1 (1 + r.arity) (join 1 r.arity x ![t]) ![s] q))
            (fun l' hl' => by
              simp only [γS, join_head] at hl' ⊢
              exact GammaBoundedProducts.all_coordinates 1 r.arity
                (fun q : WithTop ℤ × Res M => q.1 = ⊤ → q.2 = 0) (fun q => (γE q, join 1 r.arity x ![t] q))
                (fun a ha => by simp only [γE, join_head] at ha ⊢; exact hx.1.2.1 hst a ha)
                (fun b hb => by fin_cases b; simp only [γE, join_tail] at hb; exact (WithTop.coe_ne_top hb).elim) l' hl')
            (fun b hb => by fin_cases b; simp only [γS, join_tail] at hb; exact (WithTop.coe_ne_top hb).elim) l hl
        · change sh.correctedWeight (scaleS (join 1 (1 + r.arity) (join 1 r.arity x ![t]) ![s])) = L.ratValueAux wS
          rw [hsh_wt _ hdom, hscaleS_join]
          have hx_eq : join 1 (1 + r.arity) (join 1 r.arity (scaleG x) ![(L.rvtPowAux (d : ℤ) * residueRV t).val])
              ![(L.rvtPowAux (i : ℤ) * residueRV s).val] ∘ BlowupChart.xIdx r = scaleG x := by
            funext a; simp only [Function.comp_apply, BlowupChart.xIdx, join_head]
          have hs_eq : join 1 (1 + r.arity) (join 1 r.arity (scaleG x) ![(L.rvtPowAux (d : ℤ) * residueRV t).val])
              ![(L.rvtPowAux (i : ℤ) * residueRV s).val] (BlowupChart.sIdx r) =
              (L.rvtPowAux (i : ℤ) * residueRV s).val := by
            simp only [BlowupChart.sIdx, join_tail, Matrix.cons_val_zero]
          have hsrc_wt : r.correctedWeight (scaleG x) = L.ratValueAux w := hx.1.2.2.choose_spec
          rw [hx_eq, hs_eq, hsrc_wt, hcs.2, ← L.ratValueAux_intCast (i : ℤ), ← L.ratValueAux_add]
          rfl⟩
    let ofS : YS → P := fun ⟨y, hy⟩ =>
      let x := y ∘ BlowupChart.xIdx r
      let s := y (BlowupChart.sIdx r)
      have hdom : scaleS y ∈ BlowupChart.shellDomain r τ := hy.2.2.choose
      have hsmem := BlowupChart.shell_mem r τ hdom
      have hscale_x : scaleS y ∘ BlowupChart.xIdx r = scaleG x := by
        funext a; simp only [Function.comp_apply, scaleS, BlowupChart.xIdx, γS, γE, join_head, scaleG, x]
      have hs0 : s ≠ 0 := hy.1 (BlowupChart.sIdx r)
        (by simp only [γS, BlowupChart.sIdx, join_tail, Matrix.cons_val_zero]; exact WithTop.coe_ne_top)
      have ht0 : y (headIndex 1 (1 + r.arity) (BlowupChart.aIdx r)) ≠ 0 :=
        hy.1 (headIndex 1 (1 + r.arity) (BlowupChart.aIdx r))
          (by simp only [γS, γE, BlowupChart.aIdx, join_head, join_tail, Matrix.cons_val_zero]; exact WithTop.coe_ne_top)
      have hap : τ.aperture (scaleG x) = (L.rvtPowAux (d : ℤ) * residueRV (y (headIndex 1 (1 + r.arity) (BlowupChart.aIdx r)))).val := by
        have h1 := BlowupChart.graph_aperture r τ hsmem.1
        have h2 : (scaleS y ∘ headIndex 1 (1 + r.arity)) ∘ headIndex 1 r.arity = scaleG x := hscale_x
        rw [h2] at h1
        exact h1.symm.trans (by simp only [Function.comp_apply, scaleS, BlowupChart.aIdx, γS, γE, join_head, join_tail, Matrix.cons_val_zero])
      have hcd : codeValue (τ.aperture (scaleG x)) = L.vt ^ (d : ℤ) := by
        rw [hap]
        have hvrv := L.vrv_rvtPowAux_mul_residueRV (d : ℤ) _ (fun _ => ht0)
        rw [L.vrv_rvtPowAux_coe (d : ℤ)] at hvrv
        have hc := RVMeasuredBounds.finiteValue_vrv (L.rvtPowAux (d : ℤ) * residueRV (y (headIndex 1 (1 + r.arity) (BlowupChart.aIdx r))))
        rw [hvrv, RVMeasuredBounds.finiteValue, dite_eq_left (L.vt ^ (d : ℤ)).property] at hc
        exact hc.symm
      have hcs := hcode_s s hs0
      ⟨join 1 r.arity x ![s], ⟨by
          rw [show join 1 r.arity x ![s] ∘ headIndex 1 r.arity = x from funext (join_head 1 r.arity x ![s])]
          refine ⟨⟨fun a ha => hy.1 (BlowupChart.xIdx r a) (by simpa only [γS, γE, BlowupChart.xIdx, join_head] using ha),
            fun hst a ha => hy.2.1 hst (BlowupChart.xIdx r a) (by simpa only [γS, γE, BlowupChart.xIdx, join_head] using ha),
            by change scaleG x ∈ r.domain; rw [← hscale_x]; exact hsmem.1.1, by
              have hwt := hy.2.2.choose_spec
              change sh.correctedWeight (scaleS y) = L.ratValueAux (w + (i : ℚ)) at hwt
              rw [hsh_wt _ hdom, hscale_x] at hwt
              have hs_val : scaleS y (BlowupChart.sIdx r) = (L.rvtPowAux (i : ℤ) * residueRV s).val := by
                simp only [scaleS, BlowupChart.sIdx, γS, join_tail, Matrix.cons_val_zero, s]
              rw [hs_val, hcs.2, L.ratValueAux_add,
                show L.ratValueAux (i : ℚ) = L.vt ^ (i : ℤ) from by
                  simpa only [Int.cast_natCast] using L.ratValueAux_intCast (i : ℤ)] at hwt
              exact mul_right_cancel hwt⟩, hcd⟩,
        by change join 1 r.arity x ![s] (tailIndex 1 r.arity 0) ≠ 0; rw [join_tail]; exact hs0⟩⟩
    let e : YS ≃ P :=
      { toFun := ofS
        invFun := toS
        left_inv := fun ⟨y, hy⟩ => by
          apply Subtype.ext
          have hdom : scaleS y ∈ BlowupChart.shellDomain r τ := hy.2.2.choose
          have hsmem := BlowupChart.shell_mem r τ hdom
          have hscale_x : scaleS y ∘ BlowupChart.xIdx r = scaleG (y ∘ BlowupChart.xIdx r) := by
            funext a; simp only [Function.comp_apply, scaleS, BlowupChart.xIdx, γS, γE, join_head, scaleG]
          have hap : τ.aperture (scaleG (y ∘ BlowupChart.xIdx r)) =
              (L.rvtPowAux (d : ℤ) * residueRV (y (headIndex 1 (1 + r.arity) (BlowupChart.aIdx r)))).val := by
            have h1 := BlowupChart.graph_aperture r τ hsmem.1
            have h2 : (scaleS y ∘ headIndex 1 (1 + r.arity)) ∘ headIndex 1 r.arity = scaleG (y ∘ BlowupChart.xIdx r) := hscale_x
            rw [h2] at h1
            exact h1.symm.trans (by simp only [Function.comp_apply, scaleS, BlowupChart.aIdx, γS, γE, join_head, join_tail, Matrix.cons_val_zero])
          have hpx : (ofS ⟨y, hy⟩).1 ∘ headIndex 1 r.arity = y ∘ BlowupChart.xIdx r :=
            funext (join_head 1 r.arity _ _)
          have hps : (ofS ⟨y, hy⟩).1 (tailIndex 1 r.arity 0) = y (BlowupChart.sIdx r) := by
            simp only [ofS, join_tail, Matrix.cons_val_zero]
          have ht := (hτ_res _ (ofS ⟨y, hy⟩).2.1).2
          change join 1 (1 + r.arity) (join 1 r.arity ((ofS ⟨y, hy⟩).1 ∘ headIndex 1 r.arity) ![_]) ![((ofS ⟨y, hy⟩).1 (tailIndex 1 r.arity 0))] = y
          conv_rhs => rw [← join_reconstruct 1 (1 + r.arity) y, ← join_reconstruct 1 r.arity (y ∘ headIndex 1 (1 + r.arity))]
          congr 1
          · congr 1
            funext l; fin_cases l
            apply residueRV_injective
            apply mul_left_cancel₀ (L.rvtPowAux_ne_zero d)
            exact Subtype.ext (ht.trans (by rw [hpx]; exact hap))
          · funext l; fin_cases l; exact hps
        right_inv := fun ⟨p, hp⟩ => by
          apply Subtype.ext
          change (ofS (toS ⟨p, hp⟩)).1 = p
          conv_rhs => rw [← join_reconstruct 1 r.arity p]
          dsimp only [ofS, toS]
          congr 1
          · funext a; simp only [Function.comp_apply, BlowupChart.xIdx, join_head]
          · funext l; fin_cases l; simp only [BlowupChart.sIdx, join_tail]; rfl }
    unfold evClassGen
    change resClass L.hc L.S.model00 L.S.base L.setup_residueField YS hYS_def = _
    apply lemma_4_1_2 L.hc L.S.model00 L.S.base L.setup_residueField YS hYS_def P hP_def e
    have hcoord1 : ResDef (L.S.base : Set M)
        {z : Fin ((1 + (1 + r.arity)) + (1 + r.arity)) → Res M |
          ∀ a : Fin r.arity, z (Fin.natAdd (1 + (1 + r.arity)) (headIndex 1 r.arity a)) =
            z (Fin.castAdd (1 + r.arity) (BlowupChart.xIdx r a))} := by
      have h := L.resDef_forall_finset Finset.univ
        (fun a z => z (Fin.natAdd (1 + (1 + r.arity)) (headIndex 1 r.arity a)) =
          z (Fin.castAdd (1 + r.arity) (BlowupChart.xIdx r a)))
        (fun a _ => L.resDef_coord_eq _ _)
      convert h using 1; ext z; simp
    have hcoord2 : ResDef (L.S.base : Set M)
        {z : Fin ((1 + (1 + r.arity)) + (1 + r.arity)) → Res M |
          z (Fin.natAdd (1 + (1 + r.arity)) (tailIndex 1 r.arity 0)) =
            z (Fin.castAdd (1 + r.arity) (BlowupChart.sIdx r))} :=
      L.resDef_coord_eq _ _
    convert resDef_inter (resDef_preimage_comp (Fin.castAdd (1 + r.arity)) hYS_def)
      (resDef_inter (resDef_preimage_comp (Fin.natAdd (1 + (1 + r.arity))) hP_def)
        (resDef_inter hcoord1 hcoord2)) using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨y, rfl⟩
      have hl : Fin.append y.1 (e y).1 ∘ Fin.castAdd (1 + r.arity) = y.1 := by funext a; simp
      have hr : Fin.append y.1 (e y).1 ∘ Fin.natAdd (1 + (1 + r.arity)) = (e y).1 := by funext a; simp
      refine ⟨by rw [hl]; exact y.2, by rw [hr]; exact (e y).2,
        fun a => by simp [e, ofS], by simp [e, ofS]⟩
    · rintro ⟨hy, _, h1, h2⟩
      refine ⟨⟨z ∘ Fin.castAdd (1 + r.arity), hy⟩, ?_⟩
      funext l
      refine Fin.addCases (fun a => by simp) (fun b => ?_) l
      rw [Fin.append_right]
      have hrec := congrFun (join_reconstruct 1 r.arity (z ∘ Fin.natAdd (1 + (1 + r.arity)))) b
      change (z ∘ Fin.natAdd (1 + (1 + r.arity))) b = _
      rw [← hrec]
      exact GammaBoundedProducts.all_coordinates 1 r.arity
        (fun idx : Fin (1 + r.arity) =>
          join 1 r.arity (z ∘ Fin.natAdd (1 + (1 + r.arity)) ∘ headIndex 1 r.arity)
            (z ∘ Fin.natAdd (1 + (1 + r.arity)) ∘ tailIndex 1 r.arity) idx =
            (e ⟨z ∘ Fin.castAdd (1 + r.arity), hy⟩).1 idx) id
        (fun a => by
          change join 1 r.arity _ _ (headIndex 1 r.arity a) = join 1 r.arity _ _ (headIndex 1 r.arity a)
          rw [join_head, join_head]; exact h1 a)
        (fun c => by
          fin_cases c
          change join 1 r.arity _ _ (tailIndex 1 r.arity 0) = join 1 r.arity _ _ (tailIndex 1 r.arity 0)
          rw [join_tail, join_tail]; exact h2) b
  -- 4. Support coverage for `endpt` and `sh`, and final telescoping sum!
  let fSrc : (Fin r.arity → WithTop ℤ) × ℚ → KVarPt k :=
    fun p => Kι _ false (L.evClassGen strict src p.1 p.2) * KL _ false (-p.2)
  let fE : (Fin (1 + r.arity) → WithTop ℤ) × ℚ → KVarPt k :=
    fun q => Kι _ false (L.evClassGen strict endpt q.1 q.2) * KL _ false (-q.2)
  let fS : (Fin (1 + (1 + r.arity)) → WithTop ℤ) × ℚ → KVarPt k :=
    fun q => Kι _ false (L.evClassGen strict sh q.1 q.2) * KL _ false (-q.2)
  let mapE : ((Fin r.arity → WithTop ℤ) × ℚ) × ℕ → (Fin (1 + r.arity) → WithTop ℤ) × ℚ :=
    fun pd => (join 1 r.arity pd.1.1 ![(pd.2 : ℤ)], pd.1.2 + (pd.2 : ℚ))
  have hmapE_inj : Function.Injective mapE := by
    rintro ⟨⟨γ₁, w₁⟩, d₁⟩ ⟨⟨γ₂, w₂⟩, d₂⟩ h
    have hγ : γ₁ = γ₂ := by
      have := congrArg (fun q => q.1 ∘ headIndex 1 r.arity) h
      simpa only [mapE, Function.comp_def, join_head] using this
    have hd : d₁ = d₂ := by
      have := congrArg (fun q => q.1 (tailIndex 1 r.arity 0)) h
      simp only [mapE, join_tail, Matrix.cons_val_zero] at this
      exact Int.ofNat.inj (WithTop.coe_inj.mp this)
    have hw : w₁ = w₂ := by
      have := congrArg Prod.snd h
      simp only [mapE, hd] at this
      linarith
    exact Prod.ext (Prod.ext hγ hw) hd
  let Fendpt : Finset ((Fin (1 + r.arity) → WithTop ℤ) × ℚ) := (Fsrc ×ˢ Fd).image mapE
  have hendpt_supp : Function.support fE ⊆ (Fendpt : Set _) := by
    rintro ⟨γ', w'⟩ hq
    have hne : (L.evSetGen strict endpt γ' w').Nonempty := by
      by_contra h
      have hempty := Set.not_nonempty_iff_eq_empty.mp h
      apply hq; dsimp only [fE]; unfold evClassGen
      rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hempty _
        (resDef_empty (L.S.base : Set M) endpt.arity),
        resClass_empty L.hc L.S.model00 L.S.base L.setup_residueField, map_zero, zero_mul]
    obtain ⟨y, hy⟩ := hne
    let γ := γ' ∘ headIndex 1 r.arity
    let x := y ∘ headIndex 1 r.arity
    let v : Fin (1 + r.arity) → M := fun l => (L.rvtPowAux (γ' l) * residueRV (y l)).val
    have hdom : v ∈ (BlowupChart.graphChart r τ).domain := hy.2.2.choose
    have hvh : v ∘ headIndex 1 r.arity = fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val := by
      funext i; rfl
    have hu : (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val) ∈ L.rvSlice r.domain γ :=
      ⟨hvh ▸ hdom.1, L.matchesPattern_scale γ x (fun i hi => hy.1 (headIndex 1 r.arity i) hi)⟩
    obtain ⟨d, hd⟩ := hτ_int γ _ hu
    have hγ'_tail : γ' (tailIndex 1 r.arity 0) = (d : ℤ) := by
      have hap := BlowupChart.graph_aperture r τ hdom
      rw [hvh] at hap
      have hnz := τ.nonzero _ hu.1
      have hpat := L.matchesPattern_scale γ' y hy.1 (tailIndex 1 r.arity 0)
      cases hγt : γ' (tailIndex 1 r.arity 0) with
      | top =>
        rw [hγt] at hpat
        exact (hnz.2 (hap.symm.trans hpat)).elim
      | coe z =>
        rw [hγt] at hpat
        change NonzeroRV _ ∧ codeValue (v (BlowupChart.aIdx r)) = L.vt ^ z at hpat
        rw [hap, hd] at hpat
        exact congrArg (fun n : ℤ => (n : WithTop ℤ)) (L.vt_zpow_injective hpat.2.symm)
    have hγ'_eq : join 1 r.arity γ ![(d : ℤ)] = γ' := by
      rw [← join_reconstruct 1 r.arity γ']
      congr 1
      funext l; fin_cases l; exact hγ'_tail.symm
    let w : ℚ := w' - (d : ℚ)
    have hx_src : x ∈ L.evSetGen strict src γ w := by
      refine ⟨fun i hi => hy.1 (headIndex 1 r.arity i) hi,
        fun hs i hi => hy.2.1 hs (headIndex 1 r.arity i) hi, hu.1, ?_⟩
      have hwt := hy.2.2.choose_spec
      change endpt.correctedWeight v = L.ratValueAux w' at hwt
      rw [hendpt_wt v hdom, hvh, hd] at hwt
      apply mul_right_cancel (b := L.vt ^ (d : ℤ))
      change r.correctedWeight (fun i => (L.rvtPowAux (γ i) * residueRV (x i)).val) * L.vt ^ (d : ℤ) = _
      rw [hwt, ← show L.ratValueAux (d : ℚ) = L.vt ^ (d : ℤ) from by
        simpa only [Int.cast_natCast] using L.ratValueAux_intCast (d : ℤ),
        ← L.ratValueAux_add, sub_add_cancel]
    have hp_mem : (γ, w) ∈ Fsrc := (L.evZGen_finite strict src).mem_toFinset.mpr ⟨x, hx_src⟩
    have hd_mem : d ∈ Fd :=
      Finset.mem_biUnion.mpr ⟨γ, Finset.mem_image_of_mem Prod.fst hp_mem,
        (hFd_γ γ).mem_toFinset.mpr ⟨_, hu, hd⟩⟩
    exact Finset.mem_image.mpr ⟨((γ, w), d), Finset.mem_product.mpr ⟨hp_mem, hd_mem⟩,
      Prod.ext hγ'_eq (sub_add_cancel w' (d : ℚ))⟩
  -- Support coverage for `sh`.
  let SIdx : Finset (((Fin r.arity → WithTop ℤ) × ℚ) × Σ d : ℕ, ℕ) :=
    Fsrc ×ˢ (Fd.sigma (fun d => Finset.Icc 1 d))
  let mapS : (((Fin r.arity → WithTop ℤ) × ℚ) × Σ _ : ℕ, ℕ) → (Fin (1 + (1 + r.arity)) → WithTop ℤ) × ℚ :=
    fun q => (join 1 (1 + r.arity) (join 1 r.arity q.1.1 ![(q.2.1 : ℤ)]) ![(q.2.2 : ℤ)], q.1.2 + (q.2.2 : ℚ))
  have hmapS_inj : Function.Injective mapS := by
    rintro ⟨⟨γ₁, w₁⟩, ⟨d₁, i₁⟩⟩ ⟨⟨γ₂, w₂⟩, ⟨d₂, i₂⟩⟩ h
    have hγ : γ₁ = γ₂ := by
      have := congrArg (fun q => q.1 ∘ BlowupChart.xIdx r) h
      simpa only [mapS, Function.comp_def, BlowupChart.xIdx, join_head] using this
    have hd : d₁ = d₂ := by
      have := congrArg (fun q => q.1 (headIndex 1 (1 + r.arity) (BlowupChart.aIdx r))) h
      simp only [mapS, BlowupChart.aIdx, join_head, join_tail, Matrix.cons_val_zero] at this
      exact Int.ofNat.inj (WithTop.coe_inj.mp this)
    have hi : i₁ = i₂ := by
      have := congrArg (fun q => q.1 (BlowupChart.sIdx r)) h
      simp only [mapS, BlowupChart.sIdx, join_tail, Matrix.cons_val_zero] at this
      exact Int.ofNat.inj (WithTop.coe_inj.mp this)
    have hw : w₁ = w₂ := by
      have := congrArg Prod.snd h
      simp only [mapS, hi] at this
      linarith
    subst hγ; subst hw; subst hd; subst hi; rfl
  let Fsh : Finset ((Fin (1 + (1 + r.arity)) → WithTop ℤ) × ℚ) := SIdx.image mapS
  have hsh_supp : Function.support fS ⊆ (Fsh : Set _) := by
    rintro ⟨γ'', w''⟩ hq
    have hne : (L.evSetGen strict sh γ'' w'').Nonempty := by
      by_contra h
      have hempty := Set.not_nonempty_iff_eq_empty.mp h
      apply hq; dsimp only [fS]; unfold evClassGen
      rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hempty _
        (resDef_empty (L.S.base : Set M) sh.arity),
        resClass_empty L.hc L.S.model00 L.S.base L.setup_residueField, map_zero, zero_mul]
    obtain ⟨y, hy⟩ := hne
    let γ := γ'' ∘ BlowupChart.xIdx r
    let x := y ∘ BlowupChart.xIdx r
    let v : Fin (1 + (1 + r.arity)) → M := fun l => (L.rvtPowAux (γ'' l) * residueRV (y l)).val
    have hdom : v ∈ BlowupChart.shellDomain r τ := hy.2.2.choose
    have hsmem := BlowupChart.shell_mem r τ hdom
    have hvh : v ∘ BlowupChart.xIdx r = fun a => (L.rvtPowAux (γ a) * residueRV (x a)).val := by
      funext a; rfl
    have hu : (fun a => (L.rvtPowAux (γ a) * residueRV (x a)).val) ∈ L.rvSlice r.domain γ :=
      ⟨hvh ▸ hsmem.1.1, L.matchesPattern_scale γ x (fun a ha => hy.1 (BlowupChart.xIdx r a) ha)⟩
    obtain ⟨d, hd⟩ := hτ_int γ _ hu
    have hγ''_a : γ'' (headIndex 1 (1 + r.arity) (BlowupChart.aIdx r)) = (d : ℤ) := by
      have hap := BlowupChart.graph_aperture r τ hsmem.1
      have h2 : (v ∘ headIndex 1 (1 + r.arity)) ∘ headIndex 1 r.arity = fun a => (L.rvtPowAux (γ a) * residueRV (x a)).val := hvh
      rw [h2] at hap
      have hnz := τ.nonzero _ hu.1
      have hpat := L.matchesPattern_scale γ'' y hy.1 (headIndex 1 (1 + r.arity) (BlowupChart.aIdx r))
      cases hγa : γ'' (headIndex 1 (1 + r.arity) (BlowupChart.aIdx r)) with
      | top =>
        rw [hγa] at hpat
        exact (hnz.2 (hap.symm.trans hpat)).elim
      | coe z =>
        rw [hγa] at hpat
        change NonzeroRV _ ∧ codeValue ((v ∘ headIndex 1 (1 + r.arity)) (BlowupChart.aIdx r)) = L.vt ^ z at hpat
        rw [hap, hd] at hpat
        exact congrArg (fun n : ℤ => (n : WithTop ℤ)) (L.vt_zpow_injective hpat.2.symm)
    have hγ''_s : ∃ i : ℕ, 1 ≤ i ∧ i ≤ d ∧ γ'' (BlowupChart.sIdx r) = (i : ℤ) := by
      have hpat := L.matchesPattern_scale γ'' y hy.1 (BlowupChart.sIdx r)
      cases hγs : γ'' (BlowupChart.sIdx r) with
      | top =>
        rw [hγs] at hpat
        exact ((hsmem.2.1 0).2 hpat).elim
      | coe z =>
        rw [hγs] at hpat
        have h1lt : (1 : Γ M) < L.vt ^ z := hpat.2 ▸ hsmem.2.2.1
        have hzle : L.vt ^ z ≤ L.vt ^ (d : ℤ) := by
          have hap := BlowupChart.graph_aperture r τ hsmem.1
          have h2 : (v ∘ headIndex 1 (1 + r.arity)) ∘ headIndex 1 r.arity = fun a => (L.rvtPowAux (γ a) * residueRV (x a)).val := hvh
          rw [h2] at hap
          rw [← hpat.2, ← hd, ← hap]
          exact hsmem.2.2.2
        have hzpos : (0 : ℤ) < z := by
          rw [← zpow_zero L.vt] at h1lt
          exact L.vt_zpow_strictMono.lt_iff_lt.mp h1lt
        have hzled : z ≤ (d : ℤ) := L.vt_zpow_strictMono.le_iff_le.mp hzle
        obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hzpos.le
        exact ⟨i, by omega, by omega, rfl⟩
    obtain ⟨i, hi1, hid, hγs⟩ := hγ''_s
    have hγ''_eq : join 1 (1 + r.arity) (join 1 r.arity γ ![(d : ℤ)]) ![(i : ℤ)] = γ'' := by
      rw [← join_reconstruct 1 (1 + r.arity) γ'', ← join_reconstruct 1 r.arity (γ'' ∘ headIndex 1 (1 + r.arity))]
      congr 1
      · congr 1
        funext l; fin_cases l; exact hγ''_a.symm
      · funext l; fin_cases l; exact hγs.symm
    let w : ℚ := w'' - (i : ℚ)
    have hx_src : x ∈ L.evSetGen strict src γ w := by
      refine ⟨fun a ha => hy.1 (BlowupChart.xIdx r a) ha,
        fun hs a ha => hy.2.1 hs (BlowupChart.xIdx r a) ha, hu.1, ?_⟩
      have hwt := hy.2.2.choose_spec
      change sh.correctedWeight v = L.ratValueAux w'' at hwt
      rw [hsh_wt v hdom, hvh] at hwt
      have hvs_code : codeValue (v (BlowupChart.sIdx r)) = L.vt ^ (i : ℤ) := by
        have hpat := L.matchesPattern_scale γ'' y hy.1 (BlowupChart.sIdx r)
        rw [hγs] at hpat
        exact hpat.2
      rw [hvs_code] at hwt
      apply mul_right_cancel (b := L.vt ^ (i : ℤ))
      change r.correctedWeight (fun a => (L.rvtPowAux (γ a) * residueRV (x a)).val) * L.vt ^ (i : ℤ) = _
      rw [hwt, ← show L.ratValueAux (i : ℚ) = L.vt ^ (i : ℤ) from by
        simpa only [Int.cast_natCast] using L.ratValueAux_intCast (i : ℤ),
        ← L.ratValueAux_add, sub_add_cancel]
    have hp_mem : (γ, w) ∈ Fsrc := (L.evZGen_finite strict src).mem_toFinset.mpr ⟨x, hx_src⟩
    have hd_mem : d ∈ Fd :=
      Finset.mem_biUnion.mpr ⟨γ, Finset.mem_image_of_mem Prod.fst hp_mem,
        (hFd_γ γ).mem_toFinset.mpr ⟨_, hu, hd⟩⟩
    exact Finset.mem_image.mpr ⟨((γ, w), ⟨d, i⟩),
      Finset.mem_product.mpr ⟨hp_mem, Finset.mem_sigma.mpr ⟨hd_mem, Finset.mem_Icc.mpr ⟨hi1, hid⟩⟩⟩,
      Prod.ext hγ''_eq (sub_add_cancel w'' (i : ℚ))⟩
  -- Rewrite all three `evZGen` values as finite sums and apply `telescoping_KL`.
  have hsrc_sum : L.evZGen strict src =
      ∑ p ∈ Fsrc, ∑ d ∈ Fd,
        Kι _ false (resClass L.hc L.S.model00 L.S.base L.setup_residueField (Ud p.1 p.2 d) (hUd_def p.1 p.2 d)) *
          KL _ false (-p.2) := by
    change (∑ᶠ p, fSrc p) = _
    rw [finsum_eq_sum_of_support_subset fSrc (fun p hp => by
      by_contra hnot
      have hempty := Set.not_nonempty_iff_eq_empty.mp fun h => hnot ((L.evZGen_finite strict src).mem_toFinset.mpr h)
      apply hp; dsimp only [fSrc]; unfold evClassGen
      rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hempty _
        (resDef_empty (L.S.base : Set M) src.arity),
        resClass_empty L.hc L.S.model00 L.S.base L.setup_residueField, map_zero, zero_mul])]
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only [fSrc]
    rw [hsrc_part p hp, map_sum, Finset.sum_mul]
  have hendpt_sum : L.evZGen strict endpt =
      ∑ p ∈ Fsrc, ∑ d ∈ Fd,
        Kι _ false (resClass L.hc L.S.model00 L.S.base L.setup_residueField (Ud p.1 p.2 d) (hUd_def p.1 p.2 d)) *
          KL _ false (-p.2) * KL _ false (-(d : ℚ)) := by
    change (∑ᶠ q, fE q) = _
    rw [finsum_eq_sum_of_support_subset fE hendpt_supp,
      Finset.sum_image (fun _ _ _ _ h => hmapE_inj h), Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [fE, mapE]
    rw [hendpt_cls p.1 p.2 d, neg_add, KL_add, mul_assoc]
  have hsh_sum : L.evZGen strict sh =
      ∑ p ∈ Fsrc, ∑ d ∈ Fd,
        Kι _ false (resClass L.hc L.S.model00 L.S.base L.setup_residueField (Ud p.1 p.2 d) (hUd_def p.1 p.2 d)) *
          KL _ false (-p.2) *
          (∑ i ∈ Finset.Icc 1 d, (KL (ConsSet.pt k) false 1 - 1) * KL _ false (-(i : ℚ))) := by
    change (∑ᶠ q, fS q) = _
    rw [finsum_eq_sum_of_support_subset fS hsh_supp,
      Finset.sum_image (fun _ _ _ _ h => hmapS_inj h)]
    dsimp only [SIdx]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    dsimp only [fS, mapS]
    rw [hsh_cls p.1 p.2 d i hi'.1 hi'.2, map_mul, map_sub, map_one, Kι_K0_L, neg_add, KL_add]
    ring
  rw [hsh_sum, hendpt_sum, hsrc_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [← mul_add, telescoping_KL d, mul_one]

/-- **Lemma 4.4 (strict version)**: `evZRingStrict` vanishes on every annular generator. -/
theorem evZRingStrict_generator {n : ℕ}
    (D : DiamondIntegral.Section4.RelativeAnnularGenerators.AnnularDatum L.baseRVAux n) :
    L.evZRingStrict D.generator = 0 := by
  rw [D.generator_eq, map_sub, map_add, L.evZRingStrict_objectClass, L.evZRingStrict_objectClass,
    L.evZRingStrict_objectClass, L.evZGen_blowup true D, sub_self]

/-- **Lemma 4.4 (strict version)**: `evZRingStrict` vanishes on `J_var`. -/
theorem evZRingStrict_jvar :
    DiamondIntegral.Section4.RelativeAnnularGenerators.manuscriptIdeal L.baseRVAux ≤
      RingHom.ker L.evZRingStrict := by
  apply Ideal.span_le.mpr
  rintro x ⟨n, D, rfl⟩
  exact L.evZRingStrict_generator D

end LaurentSetting

end SpecializingHK.PaperIII.Section4
