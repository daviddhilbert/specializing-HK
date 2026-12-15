import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.Algebra.Field.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Paper III, Section 4: Grothendieck groups of definable sets in a field

For a field extension `F ⊆ 𝕂` (`[Algebra F 𝕂]`), an **`F`-definable set** is a subset of some `𝕂^n`
definable in the language of rings with parameters in (the image of) `F`, and a **phase** on it is
an `F`-definable function to `𝕂`. This is the description of the Grothendieck rings of varieties by
definable sets (Lemma 4.1 of the paper; with `𝕂` algebraically closed of characteristic zero).

* `DefObj F 𝕂 e`: an `F`-definable set with a phase (phase `0` unless `e = true`).
* `DefObj.Iso`: `F`-definable bijections preserving the phases.
* `DefObj.add`: disjoint union (tagged by one extra coordinate); `DefObj.timesLine`: `A × 𝕂` with
  the phase `g ∘ pr₁ + pr₂`.
* `DefMon F 𝕂 e`: isomorphism classes, a commutative monoid under disjoint union.
* `DefRing F 𝕂 e`: its Grothendieck group, modulo (if `e = true`) the classes `[A × 𝕂, g + pr₂]`.
* `DefRing.cls_eq_cls_iff`: `[A] = [B]` iff there are a definable set `C` and sets of the
  exponential kind `E`, `E'` with a phase-preserving definable bijection `A ⊔ E' ⊔ C ≅ B ⊔ E ⊔ C`.
  This is how an equality in `DefRing` is witnessed by finitely many formulas.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable (F 𝕂 : Type) [Field F] [Field 𝕂] [Algebra F 𝕂]

/-- `F`-definable subsets of `𝕂^ι` (language of rings, parameters in the image of `F`). -/
def FDef {ι : Type} (A : Set (ι → 𝕂)) : Prop :=
  (Set.range (algebraMap F 𝕂)).Definable Language.ring A

/-- An `F`-definable set `A ⊆ 𝕂^n` with an `F`-definable phase `g : A → 𝕂` (given by a function on
`𝕂^n` whose graph over `A` is definable); the phase is `0` on `A` unless `e = true`. -/
structure DefObj (e : Bool) where
  /-- the dimension of the ambient `𝕂^n` -/
  n : ℕ
  /-- the set -/
  carrier : Set (Fin n → 𝕂)
  definable : FDef F 𝕂 carrier
  /-- the phase -/
  phase : (Fin n → 𝕂) → 𝕂
  phase_definable : FDef F 𝕂 {v : Fin (n + 1) → 𝕂 | Fin.init v ∈ carrier ∧ v (Fin.last n) = phase (Fin.init v)}
  phase_zero : e = false → ∀ v ∈ carrier, phase v = 0

variable {F 𝕂} {e : Bool}

private theorem fDef_and {ι : Type} {p q : (ι → 𝕂) → Prop}
    (hp : FDef F 𝕂 {v | p v}) (hq : FDef F 𝕂 {v | q v}) :
    FDef F 𝕂 {v | p v ∧ q v} :=
  Set.Definable.inter hp hq

private theorem fDef_coord_eq {ι : Type} (i j : ι) :
    FDef F 𝕂 {v : ι → 𝕂 | v i = v j} :=
  Set.DefinableFun.ofPred_eq (Set.DefinableFun.proj Language.ring)
    (Set.DefinableFun.proj Language.ring)

private theorem fDef_coords_eq {ι κ : Type} [Finite ι] (src dst : ι → κ) :
    FDef F 𝕂 {v : κ → 𝕂 | v ∘ src = v ∘ dst} := by
  unfold FDef
  convert Set.definable_iInter_of_finite (fun i => fDef_coord_eq (F := F) (𝕂 := 𝕂)
    (src i) (dst i)) using 1
  ext v
  simp [funext_iff]

namespace DefObj

/-- An `F`-definable bijection between `F`-definable sets that preserves the phases. -/
structure Iso (A B : DefObj F 𝕂 e) where
  /-- the bijection -/
  toEquiv : A.carrier ≃ B.carrier
  graph_definable : FDef F 𝕂 {w : Fin (A.n + B.n) → 𝕂 |
    ∃ a : A.carrier, w = Fin.append a.1 (toEquiv a).1}
  phase : ∀ a : A.carrier, B.phase (toEquiv a) = A.phase a

section

variable {A B : DefObj F 𝕂 e}

private theorem append_eq_iff {M : Type} {m n : ℕ} {v : Fin (m + n) → M}
    {a : Fin m → M} {b : Fin n → M} :
    v = Fin.append a b ↔ v ∘ Fin.castAdd n = a ∧ v ∘ Fin.natAdd m = b := by
  constructor
  · rintro rfl
    constructor <;> (funext i; simp)
  · rintro ⟨ha, hb⟩
    rw [← ha, ← hb]
    exact Fin.append_castAdd_natAdd.symm

private theorem Iso.definable_graph (f : Iso A B) {α : Type}
    (src : Fin A.n → α) (dst : Fin B.n → α) :
    FDef F 𝕂 {v : α → 𝕂 | ∃ a : A.carrier,
      v ∘ src = a.val ∧ v ∘ dst = (f.toEquiv a).val} := by
  unfold FDef
  convert Set.Definable.preimage_comp (Fin.append src dst) f.graph_definable using 1
  ext v
  simp [append_eq_iff, Function.comp_def]

private def Iso.ofDefinableGraph (f : A.carrier ≃ B.carrier)
    (hgraph : FDef F 𝕂 {v : Fin (A.n + B.n) → 𝕂 | ∃ a : A.carrier,
      v ∘ Fin.castAdd B.n = a.val ∧ v ∘ Fin.natAdd A.n = (f a).val})
    (hphase : ∀ a : A.carrier, B.phase (f a) = A.phase a) : Iso A B where
  toEquiv := f
  graph_definable := by simpa only [append_eq_iff] using hgraph
  phase := hphase

private def Iso.symm (f : Iso A B) : Iso B A := by
  refine Iso.ofDefinableGraph f.toEquiv.symm ?_ (fun b => ?_)
  · convert f.definable_graph (Fin.natAdd B.n) (Fin.castAdd A.n) using 1
    ext v
    constructor
    · rintro ⟨b, hb, ha⟩
      exact ⟨f.toEquiv.symm b, ha, by simpa using hb⟩
    · rintro ⟨a, ha, hb⟩
      exact ⟨f.toEquiv a, hb, by simpa using ha⟩
  · simpa using (f.phase (f.toEquiv.symm b)).symm

end

private theorem fDef_exists_fin {ι : Type} {n : ℕ}
    {p : (ι → 𝕂) → (Fin n → 𝕂) → Prop}
    (h : FDef F 𝕂 {z : ι ⊕ Fin n → 𝕂 | p (z ∘ Sum.inl) (z ∘ Sum.inr)}) :
    FDef F 𝕂 {v : ι → 𝕂 | ∃ x : Fin n → 𝕂, p v x} := by
  unfold FDef
  convert Set.Definable.image_comp_sumInl_fin n h using 1
  ext v
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨Sum.elim v x, by simpa using hx, Sum.elim_comp_inl _ _⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w ∘ Sum.inr, hw⟩

private theorem range_zero : (0 : 𝕂) ∈ Set.range (algebraMap F 𝕂) :=
  ⟨0, map_zero _⟩

private theorem range_one : (1 : 𝕂) ∈ Set.range (algebraMap F 𝕂) :=
  ⟨1, map_one _⟩

private theorem coord_const_definable {α : Type} (i : α) {c : 𝕂}
    (hc : c ∈ Set.range (algebraMap F 𝕂)) :
    FDef F 𝕂 {v : α → 𝕂 | v i = c} :=
  Set.DefinableFun.ofPred_eq_const (Set.DefinableFun.proj Language.ring) hc

/-- The empty object. -/
def empty : DefObj F 𝕂 e where
  n := 0
  carrier := ∅
  definable := Set.definable_empty
  phase := fun _ => 0
  phase_definable := by simp [FDef]
  phase_zero := fun _ _ h => h.elim

private def padTag {n m : ℕ} (_h : n ≤ m) (tag : 𝕂) (a : Fin n → 𝕂) :
    Fin (m + 1) → 𝕂 :=
  Fin.snoc (fun i : Fin m => if hi : (i : ℕ) < n then a ⟨i, hi⟩ else 0) tag

private def tagCoords {n m : ℕ} (h : n ≤ m) (i : Fin n) : Fin (m + 1) :=
  (Fin.castLE h i).castSucc

@[simp] private theorem padTag_last {n m : ℕ} (h : n ≤ m) (tag : 𝕂) (a : Fin n → 𝕂) :
    padTag h tag a (Fin.last m) = tag := by
  simp [padTag]

@[simp] private theorem padTag_castSucc {n m : ℕ} (h : n ≤ m) (tag : 𝕂)
    (a : Fin n → 𝕂) (i : Fin m) :
    padTag h tag a i.castSucc = if hi : (i : ℕ) < n then a ⟨i, hi⟩ else 0 := by
  simp [padTag]

@[simp] private theorem padTag_read {n m : ℕ} (h : n ≤ m) (tag : 𝕂)
    (a : Fin n → 𝕂) : padTag h tag a ∘ tagCoords h = a := by
  ext i
  simp only [Function.comp_apply, tagCoords, padTag_castSucc, Fin.val_castLE, i.isLt,
    dite_true, Fin.eta]

private theorem padTag_rel_definable {α : Type} {n m : ℕ} (h : n ≤ m) {tag : 𝕂}
    (htag : tag ∈ Set.range (algebraMap F 𝕂)) (src : Fin n → α) (dst : Fin (m + 1) → α) :
    FDef F 𝕂 {v : α → 𝕂 | v ∘ dst = padTag h tag (v ∘ src)} := by
  have hc (i : Fin (m + 1)) :
      FDef F 𝕂 {v : α → 𝕂 | v (dst i) = padTag h tag (v ∘ src) i} := by
    induction i using Fin.lastCases with
    | last => simpa only [padTag_last] using coord_const_definable (dst (Fin.last m)) htag
    | cast i =>
      by_cases hi : (i : ℕ) < n
      · simpa only [padTag_castSucc, hi, dite_true, Function.comp_apply] using
          fDef_coord_eq (F := F) (𝕂 := 𝕂) (dst i.castSucc) (src ⟨i, hi⟩)
      · simpa only [padTag_castSucc, hi, dite_false] using
          coord_const_definable (dst i.castSucc) (range_zero (F := F) (𝕂 := 𝕂))
  unfold FDef
  convert Set.definable_iInter_of_finite hc using 1
  ext v
  simp [funext_iff]

private theorem tagged_mem {n m : ℕ} (h : n ≤ m) {tag : 𝕂} {s : Set (Fin n → 𝕂)}
    {v : Fin (m + 1) → 𝕂} :
    v ∈ padTag h tag '' s ↔ v ∘ tagCoords h ∈ s ∧ v = padTag h tag (v ∘ tagCoords h) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · rintro ⟨hv, he⟩
    exact ⟨_, hv, he.symm⟩

private theorem tagged_definable {n m : ℕ} (h : n ≤ m) {tag : 𝕂}
    (htag : tag ∈ Set.range (algebraMap F 𝕂))
    {s : Set (Fin n → 𝕂)} (hs : FDef F 𝕂 s) : FDef F 𝕂 (padTag h tag '' s) := by
  change (Set.range (algebraMap F 𝕂)).Definable Language.ring s at hs
  have hp := padTag_rel_definable h htag (tagCoords h) id
  change (Set.range (algebraMap F 𝕂)).Definable Language.ring _ at hp
  unfold FDef
  convert (hs.preimage_comp (tagCoords h)).inter hp using 1
  exact Set.ext fun _ => tagged_mem h

private theorem tagged_last {n m : ℕ} {h : n ≤ m} {tag : 𝕂} {s : Set (Fin n → 𝕂)}
    {v : Fin (m + 1) → 𝕂} (hv : v ∈ padTag h tag '' s) : v (Fin.last m) = tag := by
  obtain ⟨a, _, rfl⟩ := hv
  simp

private theorem tagged_phaseGraph_definable {n m : ℕ} (h : n ≤ m) {s : Set (Fin n → 𝕂)}
    {tag : 𝕂} (htag : tag ∈ Set.range (algebraMap F 𝕂))
    {g : (Fin n → 𝕂) → 𝕂}
    (hs : FDef F 𝕂 s)
    (hg : FDef F 𝕂 {v : Fin (n + 1) → 𝕂 | Fin.init v ∈ s ∧ v (Fin.last n) = g (Fin.init v)}) :
    FDef F 𝕂 {v : Fin ((m + 1) + 1) → 𝕂 | Fin.init v ∈ padTag h tag '' s ∧
      v (Fin.last (m + 1)) = g (Fin.init v ∘ tagCoords h)} := by
  have hp := tagged_definable h htag hs
  change (Set.range (algebraMap F 𝕂)).Definable Language.ring _ at hp hg
  unfold FDef
  convert (hp.preimage_comp Fin.castSucc).inter
      (hg.preimage_comp (Fin.snoc (Fin.castSucc ∘ tagCoords h) (Fin.last (m + 1)))) using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
    Fin.snoc_last]
  have hi : Fin.init (v ∘ Fin.snoc (Fin.castSucc ∘ tagCoords h) (Fin.last (m + 1))) =
      Fin.init v ∘ tagCoords h := by
    ext i
    simp [Fin.init]
  rw [hi]
  change (_ ∧ _) ↔ _ ∧ (_ ∧ _)
  exact ⟨fun ⟨hv, hg'⟩ => ⟨hv, ((tagged_mem h).mp hv).1, hg'⟩,
    fun ⟨hv, _, hg'⟩ => ⟨hv, hg'⟩⟩

private def addPhase (A B : DefObj F 𝕂 e) (v : Fin (max A.n B.n + 1) → 𝕂) : 𝕂 := by
  classical
  exact if v (Fin.last (max A.n B.n)) = 0 then
    A.phase (v ∘ tagCoords (le_max_left A.n B.n)) else
    B.phase (v ∘ tagCoords (le_max_right A.n B.n))

/-- The disjoint union, in `𝕂^{max(n, m) + 1}`: `A` padded by zeros with last coordinate `0`, and
`B` padded by zeros with last coordinate `1`. -/
def add (A B : DefObj F 𝕂 e) : DefObj F 𝕂 e := by
  classical
  let hA : A.n ≤ max A.n B.n := le_max_left _ _
  let hB : B.n ≤ max A.n B.n := le_max_right _ _
  let sA := padTag hA 0 '' A.carrier
  let sB := padTag hB 1 '' B.carrier
  let h0 := range_zero (F := F) (𝕂 := 𝕂)
  let h1 := range_one (F := F) (𝕂 := 𝕂)
  refine
    { n := max A.n B.n + 1
      carrier := sA ∪ sB
      definable := Set.Definable.union (tagged_definable hA h0 A.definable)
        (tagged_definable hB h1 B.definable)
      phase := addPhase A B
      phase_definable := ?_
      phase_zero := ?_ }
  · unfold FDef
    convert Set.Definable.union
      (tagged_phaseGraph_definable hA h0 A.definable A.phase_definable)
      (tagged_phaseGraph_definable hB h1 B.definable B.phase_definable) using 1
    ext v
    change (Fin.init v ∈ sA ∪ sB ∧ v (Fin.last (max A.n B.n + 1)) = addPhase A B (Fin.init v)) ↔
      (Fin.init v ∈ sA ∧ v (Fin.last (max A.n B.n + 1)) = A.phase (Fin.init v ∘ tagCoords hA)) ∨
      (Fin.init v ∈ sB ∧ v (Fin.last (max A.n B.n + 1)) = B.phase (Fin.init v ∘ tagCoords hB))
    unfold addPhase
    simp only [Set.mem_union]
    by_cases h : Fin.init v (Fin.last (max A.n B.n)) = 0
    · have hn : Fin.init v ∉ sB := fun hv => zero_ne_one (h.symm.trans (tagged_last hv))
      simp [h, hn]
    · have hn : Fin.init v ∉ sA := fun hv => h (tagged_last hv)
      simp [h, hn]
  · intro he v hv
    unfold addPhase
    rcases hv with hv | hv
    · rw [ite_eq_left (tagged_last hv)]
      exact A.phase_zero he _ ((tagged_mem hA).mp hv).1
    · rw [ite_eq_right ((tagged_last hv).trans_ne one_ne_zero)]
      exact B.phase_zero he _ ((tagged_mem hB).mp hv).1

private def addEquiv (A B : DefObj F 𝕂 e) : (A.carrier ⊕ B.carrier) ≃ (A.add B).carrier := by
  let hA : A.n ≤ max A.n B.n := le_max_left _ _
  let hB : B.n ≤ max A.n B.n := le_max_right _ _
  refine Equiv.ofBijective (fun x =>
    match x with
    | .inl a => ⟨padTag hA 0 a, Or.inl ⟨a, a.property, rfl⟩⟩
    | .inr b => ⟨padTag hB 1 b, Or.inr ⟨b, b.property, rfl⟩⟩) ⟨?_, ?_⟩
  · intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl a' =>
        have h := congrArg (fun v : (A.add B).carrier => v.val ∘ tagCoords hA) hxy
        change padTag hA 0 a.val ∘ tagCoords hA = padTag hA 0 a'.val ∘ tagCoords hA at h
        simp only [padTag_read] at h
        exact congrArg Sum.inl (Subtype.ext h)
      | inr b =>
        have h := congrArg (fun v : (A.add B).carrier => v.val (Fin.last (max A.n B.n))) hxy
        simp only [padTag_last] at h
        exact (zero_ne_one h).elim
    | inr b =>
      cases y with
      | inl a =>
        have h := congrArg (fun v : (A.add B).carrier => v.val (Fin.last (max A.n B.n))) hxy
        simp only [padTag_last] at h
        exact (one_ne_zero h).elim
      | inr b' =>
        have h := congrArg (fun v : (A.add B).carrier => v.val ∘ tagCoords hB) hxy
        change padTag hB 1 b.val ∘ tagCoords hB = padTag hB 1 b'.val ∘ tagCoords hB at h
        simp only [padTag_read] at h
        exact congrArg Sum.inr (Subtype.ext h)
  · intro v
    rcases v.property with (⟨a, ha, hea⟩ | ⟨b, hb, heb⟩)
    · exact ⟨Sum.inl ⟨a, ha⟩, Subtype.ext hea⟩
    · exact ⟨Sum.inr ⟨b, hb⟩, Subtype.ext heb⟩

@[simp] private theorem addEquiv_val_inl (A B : DefObj F 𝕂 e) (a : A.carrier) :
    (addEquiv A B (.inl a)).val = padTag (le_max_left A.n B.n) 0 a := rfl

@[simp] private theorem addEquiv_val_inr (A B : DefObj F 𝕂 e) (b : B.carrier) :
    (addEquiv A B (.inr b)).val = padTag (le_max_right A.n B.n) 1 b := rfl

@[simp] private theorem addEquiv_phase_inl (A B : DefObj F 𝕂 e) (a : A.carrier) :
    (A.add B).phase (addEquiv A B (.inl a)) = A.phase a := by
  change addPhase A B (addEquiv A B (.inl a)).val = _
  rw [addEquiv_val_inl]
  simp only [addPhase, padTag_last, ite_true, padTag_read]

@[simp] private theorem addEquiv_phase_inr (A B : DefObj F 𝕂 e) (b : B.carrier) :
    (A.add B).phase (addEquiv A B (.inr b)) = B.phase b := by
  change addPhase A B (addEquiv A B (.inr b)).val = _
  rw [addEquiv_val_inr]
  simp only [addPhase, padTag_last, one_ne_zero, ite_false, padTag_read]

private theorem coord_sub_definable {α : Type} (i j : α) :
    (Set.range (algebraMap F 𝕂)).DefinableFun Language.ring (fun v : α → 𝕂 => v i - v j) := by
  let t : Language.ring.Term α := Term.var i + - Term.var j
  have ht : t.realize = (fun v : α → 𝕂 => v i - v j) := by
    funext v
    simp [t, sub_eq_add_neg]
  rw [← ht]
  exact (t.definableFun_realize (M := 𝕂)).of_empty

/-- `A × 𝕂` with the phase `g ∘ pr₁ + pr₂`. -/
def timesLine (A : DefObj F 𝕂 true) : DefObj F 𝕂 true :=
  { n := A.n + 1
    carrier := {v | Fin.init v ∈ A.carrier}
    definable := Set.Definable.preimage_comp Fin.castSucc A.definable
    phase := fun v => A.phase (Fin.init v) + v (Fin.last A.n)
    phase_definable := by
      let f (v : Fin ((A.n + 1) + 1) → 𝕂) : Fin (A.n + 1) → 𝕂 :=
        Fin.snoc (Fin.init (Fin.init v)) (v (Fin.last (A.n + 1)) - Fin.init v (Fin.last A.n))
      have hf : (Set.range (algebraMap F 𝕂)).DefinableMap Language.ring f := by
        intro i
        induction i using Fin.lastCases with
        | last => simpa only [f, Fin.snoc_last, Fin.init] using
            coord_sub_definable (F := F) (𝕂 := 𝕂) (Fin.last (A.n + 1)) (Fin.last A.n).castSucc
        | cast i => simpa only [f, Fin.snoc_castSucc, Fin.init] using
            (Set.DefinableFun.proj (A := Set.range (algebraMap F 𝕂)) (L := Language.ring)
              (i := i.castSucc.castSucc))
      unfold FDef
      convert Set.Definable.preimage_map hf A.phase_definable using 1
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, f, Fin.init_snoc, Fin.snoc_last,
        sub_eq_iff_eq_add]
    phase_zero := by simp }

private def timesLineEquiv (A : DefObj F 𝕂 true) : A.carrier × 𝕂 ≃ A.timesLine.carrier where
  toFun a := ⟨Fin.snoc a.1.val a.2, by
    change Fin.init (Fin.snoc (α := fun _ => 𝕂) a.1.val a.2) ∈ A.carrier
    simpa only [Fin.init_snoc] using a.1.property⟩
  invFun v := (⟨Fin.init v.val, v.property⟩, v.val (Fin.last A.n))
  left_inv a := by
    apply Prod.ext
    · apply Subtype.ext
      change Fin.init (Fin.snoc (α := fun _ => 𝕂) a.1.val a.2) = a.1.val
      simp
    · change Fin.snoc (α := fun _ => 𝕂) a.1.val a.2 (Fin.last A.n) = a.2
      simp
  right_inv v := Subtype.ext (Fin.snoc_init_self _)

@[simp] private theorem timesLineEquiv_val (A : DefObj F 𝕂 true) (a : A.carrier × 𝕂) :
    (timesLineEquiv A a).val = Fin.snoc a.1.val a.2 := rfl

@[simp] private theorem timesLineEquiv_phase (A : DefObj F 𝕂 true) (a : A.carrier × 𝕂) :
    A.timesLine.phase (timesLineEquiv A a) = A.phase a.1 + a.2 := by
  change A.phase (Fin.init (Fin.snoc (α := fun _ => 𝕂) a.1.val a.2)) +
    Fin.snoc (α := fun _ => 𝕂) a.1.val a.2 (Fin.last A.n) = _
  simp

/-- A graph remains definable after selecting its input and output coordinates. -/
private def DefinableGraph (A B : DefObj F 𝕂 e) (f : A.carrier → B.carrier) : Prop :=
  ∀ {ι : Type} (src : Fin A.n → ι) (dst : Fin B.n → ι),
    FDef F 𝕂 {v : ι → 𝕂 | ∃ a : A.carrier, v ∘ src = a.1 ∧ v ∘ dst = (f a).1}

private theorem DefinableGraph.id (A : DefObj F 𝕂 e) :
    DefinableGraph A A id := by
  intro ι src dst
  convert fDef_and (Set.Definable.preimage_comp src A.definable)
    (fDef_coords_eq (F := F) (𝕂 := 𝕂) dst src) using 1
  ext v
  change (∃ a : A.carrier, v ∘ src = a.1 ∧ v ∘ dst = a.1) ↔
    v ∘ src ∈ A.carrier ∧ v ∘ dst = v ∘ src
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨ha ▸ a.property, h.trans ha.symm⟩
  · rintro ⟨ha, h⟩
    exact ⟨⟨v ∘ src, ha⟩, rfl, h⟩

private theorem DefinableGraph.comp {A B C : DefObj F 𝕂 e}
    {g : B.carrier → C.carrier} {f : A.carrier → B.carrier}
    (hg : DefinableGraph B C g) (hf : DefinableGraph A B f) :
    DefinableGraph A C (g ∘ f) := by
  intro ι src dst
  have h : FDef F 𝕂 {v : ι → 𝕂 | ∃ z : Fin B.n → 𝕂,
      (∃ a : A.carrier, v ∘ src = a.1 ∧ z = (f a).1) ∧
      (∃ b : B.carrier, z = b.1 ∧ v ∘ dst = (g b).1)} :=
    fDef_exists_fin (fDef_and (hf (Sum.inl ∘ src) Sum.inr)
      (hg Sum.inr (Sum.inl ∘ dst)))
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨a, ha, hga⟩
    exact ⟨(f a).1, ⟨a, ha, rfl⟩, ⟨f a, rfl, hga⟩⟩
  · rintro ⟨z, ⟨a, ha, hfa⟩, ⟨b, hb, hgb⟩⟩
    have heq : f a = b := Subtype.ext (hfa.symm.trans hb)
    exact ⟨a, ha, heq ▸ hgb⟩

private def addLeft (A B : DefObj F 𝕂 e) : A.carrier → (A.add B).carrier :=
  addEquiv A B ∘ Sum.inl

private def addRight (A B : DefObj F 𝕂 e) : B.carrier → (A.add B).carrier :=
  addEquiv A B ∘ Sum.inr

private theorem definable_pad_graph (A : DefObj F 𝕂 e) {m : ℕ}
    (h : A.n ≤ m) {tag : 𝕂} (htag : tag ∈ Set.range (algebraMap F 𝕂))
    {ι : Type} (src : Fin A.n → ι) (dst : Fin (m + 1) → ι) :
    FDef F 𝕂 {v : ι → 𝕂 | ∃ a : A.carrier, v ∘ src = a.1 ∧ v ∘ dst = padTag h tag a.1} := by
  convert fDef_and (Set.Definable.preimage_comp src A.definable)
    (padTag_rel_definable h htag src dst) using 1
  ext v
  change (∃ a : A.carrier, v ∘ src = a.1 ∧ v ∘ dst = padTag h tag a.1) ↔
    v ∘ src ∈ A.carrier ∧ v ∘ dst = padTag h tag (v ∘ src)
  constructor
  · rintro ⟨a, ha, hv⟩
    exact ⟨ha ▸ a.property, ha ▸ hv⟩
  · rintro ⟨ha, hv⟩
    exact ⟨⟨v ∘ src, ha⟩, rfl, hv⟩

private theorem definableGraph_addLeft (A B : DefObj F 𝕂 e) :
    DefinableGraph A (A.add B) (addLeft A B) := by
  intro ι src dst
  exact definable_pad_graph A (le_max_left A.n B.n) (range_zero (F := F) (𝕂 := 𝕂)) src dst

private theorem definableGraph_addRight (A B : DefObj F 𝕂 e) :
    DefinableGraph B (A.add B) (addRight A B) := by
  intro ι src dst
  exact definable_pad_graph B (le_max_right A.n B.n) (range_one (F := F) (𝕂 := 𝕂)) src dst

private theorem definableGraph_padCase {A C : DefObj F 𝕂 e} {m : ℕ}
    (h : A.n ≤ m) {tag : 𝕂} (htag : tag ∈ Set.range (algebraMap F 𝕂))
    {f : A.carrier → C.carrier} (hf : DefinableGraph A C f)
    {ι : Type} (src : Fin (m + 1) → ι) (dst : Fin C.n → ι) :
    FDef F 𝕂 {v : ι → 𝕂 |
      ∃ a : A.carrier, v ∘ src = padTag h tag a.1 ∧ v ∘ dst = (f a).1} := by
  have hp : FDef F 𝕂 {v : ι → 𝕂 | ∃ z : Fin A.n → 𝕂,
      v ∘ src = padTag h tag z ∧
      ∃ a : A.carrier, z = a.1 ∧ v ∘ dst = (f a).1} :=
    fDef_exists_fin (fDef_and (padTag_rel_definable h htag Sum.inr (Sum.inl ∘ src))
      (hf Sum.inr (Sum.inl ∘ dst)))
  convert hp using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, hfa⟩
    exact ⟨a.1, ha, a, rfl, hfa⟩
  · rintro ⟨z, hz, a, rfl, ha⟩
    exact ⟨a, hz, ha⟩

private theorem DefinableGraph.addCases {A B C : DefObj F 𝕂 e}
    (f : (A.add B).carrier → C.carrier)
    (hA : DefinableGraph A C (f ∘ addLeft A B))
    (hB : DefinableGraph B C (f ∘ addRight A B)) :
    DefinableGraph (A.add B) C f := by
  intro ι src dst
  have hl := definableGraph_padCase (le_max_left A.n B.n) (range_zero (F := F) (𝕂 := 𝕂)) hA src dst
  have hr := definableGraph_padCase (le_max_right A.n B.n) (range_one (F := F) (𝕂 := 𝕂)) hB src dst
  unfold FDef
  convert Set.Definable.union hl hr using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_union, Function.comp_apply]
  constructor
  · rintro ⟨x, hx, hfx⟩
    obtain ⟨a | b, rfl⟩ := (addEquiv A B).surjective x
    · exact Or.inl ⟨a, hx, hfx⟩
    · exact Or.inr ⟨b, hx, hfx⟩
  · rintro (⟨a, ha, hfa⟩ | ⟨b, hb, hfb⟩)
    · exact ⟨addLeft A B a, ha, hfa⟩
    · exact ⟨addRight A B b, hb, hfb⟩

private theorem definableGraph_empty {B : DefObj F 𝕂 e}
    (f : (empty : DefObj F 𝕂 e).carrier → B.carrier) :
    DefinableGraph empty B f := by
  intro ι src dst
  have h : FDef F 𝕂 (∅ : Set (ι → 𝕂)) := Set.definable_empty
  convert h using 1
  ext v
  constructor
  · rintro ⟨a, _, _⟩
    exact a.property
  · exact False.elim

private def DefinableGraph.toIso {A B : DefObj F 𝕂 e} {f : A.carrier ≃ B.carrier}
    (h : DefinableGraph A B f) (hp : ∀ a : A.carrier, B.phase (f a) = A.phase a) :
    Iso A B :=
  Iso.ofDefinableGraph f (h (Fin.castAdd B.n) (Fin.natAdd A.n)) hp

private def Iso.refl (A : DefObj F 𝕂 e) : Iso A A :=
  DefinableGraph.toIso (f := Equiv.refl _) (DefinableGraph.id A) (fun _ => rfl)

private def Iso.trans {A B C : DefObj F 𝕂 e} (f : Iso A B) (g : Iso B C) : Iso A C :=
  DefinableGraph.toIso (f := f.toEquiv.trans g.toEquiv)
    (DefinableGraph.comp g.definable_graph f.definable_graph)
    (fun a => (g.phase (f.toEquiv a)).trans (f.phase a))

/-- Disjoint union carries isomorphisms of both summands to an isomorphism of the unions. -/
def addCongr {A B A' B' : DefObj F 𝕂 e} (f : Iso A A') (g : Iso B B') :
    Iso (A.add B) (A'.add B') := by
  let E := (addEquiv A B).symm.trans ((Equiv.sumCongr f.toEquiv g.toEquiv).trans (addEquiv A' B'))
  have hleft : (E : (A.add B).carrier → (A'.add B').carrier) ∘ addLeft A B =
      addLeft A' B' ∘ f.toEquiv := by
    funext a
    simp [E, addLeft, Equiv.sumCongr]
  have hright : (E : (A.add B).carrier → (A'.add B').carrier) ∘ addRight A B =
      addRight A' B' ∘ g.toEquiv := by
    funext b
    simp [E, addRight, Equiv.sumCongr]
  refine DefinableGraph.toIso (f := E) (DefinableGraph.addCases E ?_ ?_) ?_
  · rw [hleft]
    exact DefinableGraph.comp (definableGraph_addLeft A' B') f.definable_graph
  · rw [hright]
    exact DefinableGraph.comp (definableGraph_addRight A' B') g.definable_graph
  · intro x
    obtain ⟨a | b, rfl⟩ := (addEquiv A B).surjective x
    · simpa [E, Equiv.sumCongr, -addEquiv_val_inl, -addEquiv_val_inr] using f.phase a
    · simpa [E, Equiv.sumCongr, -addEquiv_val_inl, -addEquiv_val_inr] using g.phase b

/-- Interchanging the summands gives a phase-preserving definable bijection. -/
def addComm (A B : DefObj F 𝕂 e) : Iso (A.add B) (B.add A) := by
  let E := (addEquiv A B).symm.trans ((Equiv.sumComm _ _).trans (addEquiv B A))
  have hleft : (E : (A.add B).carrier → (B.add A).carrier) ∘ addLeft A B = addRight B A := by
    funext a
    simp [E, addLeft, addRight]
  have hright : (E : (A.add B).carrier → (B.add A).carrier) ∘ addRight A B = addLeft B A := by
    funext b
    simp [E, addLeft, addRight]
  refine DefinableGraph.toIso (f := E) (DefinableGraph.addCases E ?_ ?_) ?_
  · rw [hleft]
    exact definableGraph_addRight B A
  · rw [hright]
    exact definableGraph_addLeft B A
  · intro x
    obtain ⟨a | b, rfl⟩ := (addEquiv A B).surjective x
    all_goals simp [E, -addEquiv_val_inl, -addEquiv_val_inr]

/-- Reassociating disjoint unions gives a phase-preserving definable bijection. -/
def addAssoc (A B C : DefObj F 𝕂 e) : Iso ((A.add B).add C) (A.add (B.add C)) := by
  let E := (addEquiv (A.add B) C).symm.trans
    ((Equiv.sumCongr (addEquiv A B).symm (Equiv.refl C.carrier)).trans
    ((Equiv.sumAssoc A.carrier B.carrier C.carrier).trans
    ((Equiv.sumCongr (Equiv.refl A.carrier) (addEquiv B C)).trans (addEquiv A (B.add C)))))
  have ha : ((E : ((A.add B).add C).carrier → (A.add (B.add C)).carrier) ∘
      addLeft (A.add B) C) ∘ addLeft A B = addLeft A (B.add C) := by
    funext a
    simp [E, addLeft, Equiv.sumCongr]
  have hb : ((E : ((A.add B).add C).carrier → (A.add (B.add C)).carrier) ∘
      addLeft (A.add B) C) ∘ addRight A B = addRight A (B.add C) ∘ addLeft B C := by
    funext b
    simp [E, addLeft, addRight, Equiv.sumCongr]
  have hc : (E : ((A.add B).add C).carrier → (A.add (B.add C)).carrier) ∘
      addRight (A.add B) C = addRight A (B.add C) ∘ addRight B C := by
    funext c
    simp [E, addRight, Equiv.sumCongr]
  refine DefinableGraph.toIso (f := E) (DefinableGraph.addCases E ?_ ?_) ?_
  · refine DefinableGraph.addCases (E ∘ addLeft (A.add B) C) ?_ ?_
    · rw [ha]
      exact definableGraph_addLeft A (B.add C)
    · rw [hb]
      exact DefinableGraph.comp (definableGraph_addRight A (B.add C)) (definableGraph_addLeft B C)
  · rw [hc]
    exact DefinableGraph.comp (definableGraph_addRight A (B.add C)) (definableGraph_addRight B C)
  · intro x
    obtain ⟨ab | c, rfl⟩ := (addEquiv (A.add B) C).surjective x
    · obtain ⟨a | b, rfl⟩ := (addEquiv A B).surjective ab
      · simp [E, Equiv.sumCongr, -addEquiv_val_inl, -addEquiv_val_inr]
      · simp [E, Equiv.sumCongr, -addEquiv_val_inl, -addEquiv_val_inr]
    · simp [E, Equiv.sumCongr, -addEquiv_val_inl, -addEquiv_val_inr]

/-- Deleting the empty second summand gives a phase-preserving definable bijection. -/
def addEmpty (A : DefObj F 𝕂 e) : Iso (A.add empty) A := by
  let Z : DefObj F 𝕂 e := empty
  letI : IsEmpty Z.carrier := ⟨fun z => z.property⟩
  let E := (addEquiv A Z).symm.trans (Equiv.sumEmpty A.carrier Z.carrier)
  have hleft : (E : (A.add Z).carrier → A.carrier) ∘ addLeft A Z = id := by
    funext a
    simp [E, addLeft]
  refine DefinableGraph.toIso (f := E) (DefinableGraph.addCases E ?_ ?_) ?_
  · rw [hleft]
    exact DefinableGraph.id A
  · exact definableGraph_empty _
  · intro x
    obtain ⟨a | z, rfl⟩ := (addEquiv A Z).surjective x
    · change A.phase (E (addLeft A Z a)) = (A.add Z).phase (addLeft A Z a)
      rw [show E (addLeft A Z a) = a from congrFun hleft a]
      exact (addEquiv_phase_inl A Z a).symm
    · exact isEmptyElim z

/-- Deleting the empty first summand gives a phase-preserving definable bijection. -/
def emptyAdd (A : DefObj F 𝕂 e) : Iso (empty.add A) A :=
  (addComm empty A).trans (addEmpty A)


private theorem timesLineAddBranch_definable {α : Type} {n m M : ℕ}
    {s : Set (Fin n → 𝕂)} (hs : FDef F 𝕂 s) (h : n ≤ m) (h' : n + 1 ≤ M)
    {tag : 𝕂} (htag : tag ∈ Set.range (algebraMap F 𝕂))
    (left : Fin (m + 1) → α) (right : Fin (M + 1) → α) (line : α) :
    FDef F 𝕂 {v : α → 𝕂 | ∃ a ∈ s, v ∘ left = padTag h tag a ∧
      v ∘ right = padTag h' tag (Fin.snoc a (v line))} := by
  let src := left ∘ tagCoords h
  let srcLine : Fin (n + 1) → α := Fin.snoc src line
  have h₁ := Set.Definable.preimage_comp src hs
  have h₂ := padTag_rel_definable h htag src left
  have h₃ := padTag_rel_definable h' htag srcLine right
  unfold FDef at h₂ h₃ ⊢
  convert (h₁.inter h₂).inter h₃ using 1
  ext v : 1
  change (∃ a ∈ s, v ∘ left = padTag h tag a ∧
    v ∘ right = padTag h' tag (Fin.snoc a (v line))) ↔
    (v ∘ src ∈ s ∧ v ∘ left = padTag h tag (v ∘ src)) ∧
      v ∘ right = padTag h' tag (v ∘ srcLine)
  have hv : v ∘ srcLine = Fin.snoc (v ∘ src) (v line) := by
    funext i
    induction i using Fin.lastCases <;> simp [srcLine]
  rw [hv]
  constructor
  · rintro ⟨a, ha, hl, hr⟩
    have ha' : v ∘ src = a := by
      change (v ∘ left) ∘ tagCoords h = a
      rw [hl, padTag_read]
    rw [ha']
    exact ⟨⟨ha, hl⟩, hr⟩
  · exact fun ⟨⟨ha, hl⟩, hr⟩ => ⟨v ∘ src, ha, hl, hr⟩

private def timesLineAddIso (A B : DefObj F 𝕂 true) :
    Iso (A.add B).timesLine (A.timesLine.add B.timesLine) := by
  let input := (Equiv.prodCongr (addEquiv A B) (Equiv.refl 𝕂)).trans
    (timesLineEquiv (A.add B))
  let output := (Equiv.sumCongr (timesLineEquiv A) (timesLineEquiv B)).trans
    (addEquiv A.timesLine B.timesLine)
  let f := (input.symm.trans (Equiv.sumProdDistrib A.carrier B.carrier 𝕂)).trans output
  have hleft (a : A.carrier) (t : 𝕂) :
      f (timesLineEquiv (A.add B) (addEquiv A B (.inl a), t)) =
        addEquiv A.timesLine B.timesLine (.inl (timesLineEquiv A (a, t))) := by
    change f (input (.inl a, t)) = _
    simp [f, output]
  have hright (b : B.carrier) (t : 𝕂) :
      f (timesLineEquiv (A.add B) (addEquiv A B (.inr b), t)) =
        addEquiv A.timesLine B.timesLine (.inr (timesLineEquiv B (b, t))) := by
    change f (input (.inr b, t)) = _
    simp [f, output]
  refine Iso.ofDefinableGraph f ?_ ?_
  · let m := max A.n B.n
    let m' := max (A.n + 1) (B.n + 1)
    let src : Fin (m + 1 + 1) → Fin ((m + 1 + 1) + (m' + 1)) := Fin.castAdd (m' + 1)
    let dst : Fin (m' + 1) → Fin ((m + 1 + 1) + (m' + 1)) := Fin.natAdd (m + 1 + 1)
    let old : Fin (m + 1) → _ := src ∘ Fin.castSucc
    let line := src (Fin.last (m + 1))
    have hA := timesLineAddBranch_definable A.definable (le_max_left A.n B.n)
      (le_max_left (A.n + 1) (B.n + 1)) (range_zero (F := F)) old dst line
    have hB := timesLineAddBranch_definable B.definable (le_max_right A.n B.n)
      (le_max_right (A.n + 1) (B.n + 1)) (range_one (F := F)) old dst line
    change FDef F 𝕂 {v : Fin ((m + 1 + 1) + (m' + 1)) → 𝕂 |
      ∃ a : (A.add B).timesLine.carrier, v ∘ src = a.val ∧ v ∘ dst = (f a).val}
    unfold FDef
    convert Set.Definable.union hA hB using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    have hsplit : Fin.snoc (v ∘ old) (v line) = v ∘ src := Fin.snoc_init_self (v ∘ src)
    constructor
    · rintro ⟨s, hs, ht⟩
      obtain ⟨⟨a | b, t⟩, rfl⟩ := input.surjective s
      · change v ∘ src = Fin.snoc (padTag (le_max_left A.n B.n) 0 a.val) t at hs
        change v ∘ dst = (f (timesLineEquiv (A.add B) (addEquiv A B (.inl a), t))).val at ht
        rw [hleft] at ht
        have hline : v line = t := calc
          v line = (v ∘ src) (Fin.last (m + 1)) := rfl
          _ = t := by rw [hs, Fin.snoc_last]
        refine Or.inl ⟨a.val, a.property, ?_, ?_⟩
        · change Fin.init (v ∘ src) = _
          rw [hs, Fin.init_snoc]
        · rw [hline]
          exact ht
      · change v ∘ src = Fin.snoc (padTag (le_max_right A.n B.n) 1 b.val) t at hs
        change v ∘ dst = (f (timesLineEquiv (A.add B) (addEquiv A B (.inr b), t))).val at ht
        rw [hright] at ht
        have hline : v line = t := calc
          v line = (v ∘ src) (Fin.last (m + 1)) := rfl
          _ = t := by rw [hs, Fin.snoc_last]
        refine Or.inr ⟨b.val, b.property, ?_, ?_⟩
        · change Fin.init (v ∘ src) = _
          rw [hs, Fin.init_snoc]
        · rw [hline]
          exact ht
    · rintro (⟨a, ha, hs, ht⟩ | ⟨b, hb, hs, ht⟩)
      · refine ⟨timesLineEquiv (A.add B) (addEquiv A B (.inl ⟨a, ha⟩), v line), ?_, ?_⟩
        · change v ∘ src = Fin.snoc (padTag (le_max_left A.n B.n) 0 a) (v line)
          rw [← hsplit, hs]
        · rw [hleft]
          exact ht
      · refine ⟨timesLineEquiv (A.add B) (addEquiv A B (.inr ⟨b, hb⟩), v line), ?_, ?_⟩
        · change v ∘ src = Fin.snoc (padTag (le_max_right A.n B.n) 1 b) (v line)
          rw [← hsplit, hs]
        · rw [hright]
          exact ht
  · intro s
    obtain ⟨⟨a | b, t⟩, rfl⟩ := input.surjective s
    · change (A.timesLine.add B.timesLine).phase
        (f (timesLineEquiv (A.add B) (addEquiv A B (.inl a), t))) =
        (A.add B).timesLine.phase (timesLineEquiv (A.add B) (addEquiv A B (.inl a), t))
      simp only [hleft, addEquiv_phase_inl, timesLineEquiv_phase]
    · change (A.timesLine.add B.timesLine).phase
        (f (timesLineEquiv (A.add B) (addEquiv A B (.inr b), t))) =
        (A.add B).timesLine.phase (timesLineEquiv (A.add B) (addEquiv A B (.inr b), t))
      simp only [hright, addEquiv_phase_inr, timesLineEquiv_phase]

private def timesLineEmptyIso : Iso (empty : DefObj F 𝕂 true).timesLine empty := by
  letI : IsEmpty (empty : DefObj F 𝕂 true).timesLine.carrier :=
    ⟨fun x => x.property.elim⟩
  letI : IsEmpty (empty : DefObj F 𝕂 true).carrier :=
    ⟨fun x => x.property.elim⟩
  refine Iso.ofDefinableGraph (Equiv.equivOfIsEmpty _ _) ?_ (fun x => isEmptyElim x)
  simp [FDef]

/-- Isomorphism of objects is an equivalence relation. -/
def setoid : Setoid (DefObj F 𝕂 e) where
  r A B := Nonempty (Iso A B)
  iseqv :=
    ⟨fun A => ⟨Iso.refl A⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

end DefObj

variable (F 𝕂 e)

/-- Isomorphism classes of `F`-definable sets with phases. -/
def DefMon : Type := Quotient (DefObj.setoid (F := F) (𝕂 := 𝕂) (e := e))

/-- Disjoint union makes the isomorphism classes a commutative monoid. -/
instance : AddCommMonoid (DefMon F 𝕂 e) := by
  letI : Zero (DefMon F 𝕂 e) := ⟨Quotient.mk _ DefObj.empty⟩
  letI : Add (DefMon F 𝕂 e) := ⟨fun a b =>
    Quotient.liftOn₂ a b (fun A B => Quotient.mk _ (A.add B)) (by
      rintro A B A' B' ⟨f⟩ ⟨g⟩
      exact Quotient.sound ⟨DefObj.addCongr f g⟩)⟩
  exact
    { zero := 0
      add := (· + ·)
      add_assoc := fun a b c => Quotient.inductionOn₃ a b c
        (fun A B C => Quotient.sound ⟨DefObj.addAssoc A B C⟩)
      zero_add := fun a => Quotient.inductionOn a
        (fun A => Quotient.sound ⟨DefObj.emptyAdd A⟩)
      add_zero := fun a => Quotient.inductionOn a
        (fun A => Quotient.sound ⟨DefObj.addEmpty A⟩)
      add_comm := fun a b => Quotient.inductionOn₂ a b
        (fun A B => Quotient.sound ⟨DefObj.addComm A B⟩)
      nsmul := nsmulRec }

/-- The class of an object in the monoid. -/
def DefMon.mk {F 𝕂 : Type} [Field F] [Field 𝕂] [Algebra F 𝕂] {e : Bool} (A : DefObj F 𝕂 e) :
    DefMon F 𝕂 e :=
  Quotient.mk _ A

private theorem DefMon.mk_add {A B : DefObj F 𝕂 e} :
    DefMon.mk (A.add B) = DefMon.mk A + DefMon.mk B := rfl

private theorem DefMon.mk_empty :
    DefMon.mk (DefObj.empty : DefObj F 𝕂 e) = 0 := rfl

/-- The subgroup of the Grothendieck group generated by the classes `[A × 𝕂, g ∘ pr₁ + pr₂]`
(trivial for `e = false`). -/
def expSubgroup : AddSubgroup (Algebra.GrothendieckAddGroup (DefMon F 𝕂 e)) :=
  AddSubgroup.closure {x | ∃ (he : e = true) (A : DefObj F 𝕂 true),
    x = Algebra.GrothendieckAddGroup.of (DefMon.mk (he ▸ A.timesLine))}

/-- The **Grothendieck group of `F`-definable sets with phases** in `𝕂` (with the exponential
relation if `e = true`). -/
def DefRing : Type := Algebra.GrothendieckAddGroup (DefMon F 𝕂 e) ⧸ expSubgroup F 𝕂 e

instance : AddCommGroup (DefRing F 𝕂 e) := QuotientAddGroup.Quotient.addCommGroup _

variable {F 𝕂 e}

namespace DefRing

/-- The class of an object. -/
def cls (A : DefObj F 𝕂 e) : DefRing F 𝕂 e :=
  QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of (DefMon.mk A))

private def grothClass (A : DefObj F 𝕂 e) : Algebra.GrothendieckAddGroup (DefMon F 𝕂 e) :=
  Algebra.GrothendieckAddGroup.of (DefMon.mk A)

private theorem mk_eq_mk_iff_iso {A B : DefObj F 𝕂 e} :
    DefMon.mk A = DefMon.mk B ↔ Nonempty (DefObj.Iso A B) :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := DefObj.setoid) h⟩

private theorem grothClass_iso {A B : DefObj F 𝕂 e} (f : DefObj.Iso A B) :
    grothClass A = grothClass B :=
  congrArg Algebra.GrothendieckAddGroup.of (mk_eq_mk_iff_iso.mpr ⟨f⟩)

private theorem grothClass_add (A B : DefObj F 𝕂 e) :
    grothClass (A.add B) = grothClass A + grothClass B := by
  simp only [grothClass, DefMon.mk_add, map_add]

private theorem grothClass_empty : grothClass (DefObj.empty : DefObj F 𝕂 e) = 0 := by
  simp only [grothClass, DefMon.mk_empty, map_zero]

theorem cls_iso {A B : DefObj F 𝕂 e} (f : DefObj.Iso A B) : cls A = cls B :=
  congrArg QuotientAddGroup.mk (grothClass_iso f)

theorem cls_add (A B : DefObj F 𝕂 e) : cls (A.add B) = cls A + cls B := by
  change QuotientAddGroup.mk (grothClass (A.add B)) = QuotientAddGroup.mk (grothClass A + grothClass B)
  rw [grothClass_add]

theorem cls_empty : cls (DefObj.empty : DefObj F 𝕂 e) = 0 := by
  change QuotientAddGroup.mk (grothClass (DefObj.empty : DefObj F 𝕂 e)) = QuotientAddGroup.mk 0
  rw [grothClass_empty]

private theorem timesLine_mem_expSubgroup (A : DefObj F 𝕂 true) :
    grothClass A.timesLine ∈ expSubgroup F 𝕂 true :=
  AddSubgroup.subset_closure ⟨rfl, A, rfl⟩

theorem cls_timesLine (A : DefObj F 𝕂 true) : cls A.timesLine = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (timesLine_mem_expSubgroup A)

/-- Every element is a difference of two classes. -/
theorem exists_eq_sub (x : DefRing F 𝕂 e) : ∃ A B : DefObj F 𝕂 e, x = cls A - cls B := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective (s := expSubgroup F 𝕂 e) x
  refine AddLocalization.ind (fun ⟨a, b⟩ => ?_) x
  obtain ⟨A, hA⟩ := Quotient.exists_rep a
  obtain ⟨B, hB⟩ := Quotient.exists_rep b.1
  change DefMon.mk A = a at hA
  change DefMon.mk B = b.1 at hB
  refine ⟨A, B, ?_⟩
  change QuotientAddGroup.mk (AddLocalization.mk a b) =
    QuotientAddGroup.mk (grothClass A - grothClass B)
  congr 1
  change AddLocalization.mk a b =
    AddLocalization.mk (DefMon.mk A) (0 : (⊤ : AddSubmonoid (DefMon F 𝕂 e))) -
    AddLocalization.mk (DefMon.mk B) 0
  rw [Algebra.GrothendieckAddGroup.mk_sub_mk]
  simp only [AddSubmonoid.coe_zero, add_zero, zero_add, hA, hB]

private theorem grothClass_eq_iff (A B : DefObj F 𝕂 e) :
    grothClass A = grothClass B ↔
      ∃ C : DefObj F 𝕂 e, Nonempty (DefObj.Iso (A.add C) (B.add C)) := by
  change AddLocalization.mk (DefMon.mk A) (0 : (⊤ : AddSubmonoid (DefMon F 𝕂 e))) =
    AddLocalization.mk (DefMon.mk B) 0 ↔ _
  rw [AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
  simp only [AddSubmonoid.coe_zero, zero_add, ← mk_eq_mk_iff_iso, DefMon.mk_add]
  constructor
  · rintro ⟨c, hab⟩
    obtain ⟨C, hC⟩ := Quotient.exists_rep c.1
    change DefMon.mk C = c.1 at hC
    exact ⟨C, by simpa only [hC, add_comm (DefMon.mk A), add_comm (DefMon.mk B)] using hab⟩
  · rintro ⟨C, hab⟩
    exact ⟨⟨DefMon.mk C, AddSubmonoid.mem_top _⟩, by
      simpa only [add_comm (DefMon.mk A), add_comm (DefMon.mk B)] using hab⟩

private theorem expSubgroup_false : expSubgroup F 𝕂 false = ⊥ := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_) bot_le
  rintro _ ⟨he, _, _⟩
  cases he

private theorem grothClass_timesLine_add (A B : DefObj F 𝕂 true) :
    grothClass (A.add B).timesLine = grothClass A.timesLine + grothClass B.timesLine :=
  (grothClass_iso (DefObj.timesLineAddIso A B)).trans (grothClass_add _ _)

private theorem grothClass_timesLine_empty :
    grothClass (DefObj.empty : DefObj F 𝕂 true).timesLine = 0 :=
  (grothClass_iso DefObj.timesLineEmptyIso).trans grothClass_empty

private theorem mem_expSubgroup_iff (x : Algebra.GrothendieckAddGroup (DefMon F 𝕂 true)) :
    x ∈ expSubgroup F 𝕂 true ↔ ∃ S S' : DefObj F 𝕂 true,
      x = grothClass S.timesLine - grothClass S'.timesLine := by
  constructor
  · intro hx
    refine AddSubgroup.closure_induction
      (p := fun x _ => ∃ S S' : DefObj F 𝕂 true,
        x = grothClass S.timesLine - grothClass S'.timesLine) ?_ ?_ ?_ ?_ hx
    · rintro x ⟨he, A, hx⟩
      change x = grothClass A.timesLine at hx
      subst x
      exact ⟨A, DefObj.empty, by rw [grothClass_timesLine_empty, sub_zero]⟩
    · exact ⟨DefObj.empty, DefObj.empty, (sub_self _).symm⟩
    · rintro _ _ _ _ ⟨A, B, rfl⟩ ⟨C, D, rfl⟩
      refine ⟨A.add C, B.add D, ?_⟩
      rw [grothClass_timesLine_add, grothClass_timesLine_add, add_sub_add_comm]
    · rintro _ _ ⟨A, B, rfl⟩
      exact ⟨B, A, neg_sub _ _⟩
  · rintro ⟨S, S', rfl⟩
    exact (expSubgroup F 𝕂 true).sub_mem (timesLine_mem_expSubgroup S)
      (timesLine_mem_expSubgroup S')

private theorem cls_eq_iff_mem (A B : DefObj F 𝕂 e) :
    cls A = cls B ↔ grothClass A - grothClass B ∈ expSubgroup F 𝕂 e :=
  QuotientAddGroup.eq_iff_sub_mem

/-- **Witnesses of equality.** `[A] = [B]` iff there are objects `C` and `S, S'` (the latter with
phases, only for `e = true`; for `e = false` take them empty) and a phase-preserving definable
bijection `A ⊔ (S' × 𝕂) ⊔ C ≅ B ⊔ (S × 𝕂) ⊔ C`. -/
theorem cls_eq_cls_iff (A B : DefObj F 𝕂 e) :
    cls A = cls B ↔ ∃ C : DefObj F 𝕂 e, (e = false ∧ Nonempty (DefObj.Iso (A.add C) (B.add C))) ∨
      ∃ (he : e = true) (S S' : DefObj F 𝕂 true),
        Nonempty (DefObj.Iso ((he ▸ A).add (S'.timesLine.add (he ▸ C)))
          ((he ▸ B).add (S.timesLine.add (he ▸ C)))) := by
  cases e
  · rw [cls_eq_iff_mem, expSubgroup_false, AddSubgroup.mem_bot, sub_eq_zero, grothClass_eq_iff]
    constructor
    · rintro ⟨C, h⟩
      exact ⟨C, Or.inl ⟨rfl, h⟩⟩
    · rintro ⟨C, h | ⟨he, _, _, _⟩⟩
      · exact ⟨C, h.2⟩
      · cases he
  · rw [cls_eq_iff_mem, mem_expSubgroup_iff]
    constructor
    · rintro ⟨S, S', h⟩
      have hsum : grothClass (A.add S'.timesLine) = grothClass (B.add S.timesLine) := by
        rw [grothClass_add, grothClass_add]
        simpa only [add_comm (grothClass S.timesLine) (grothClass B)] using
          (sub_eq_sub_iff_add_eq_add.mp h)
      obtain ⟨C, hC⟩ := (grothClass_eq_iff _ _).mp hsum
      refine ⟨C, Or.inr ⟨rfl, S, S', mk_eq_mk_iff_iso.mp ?_⟩⟩
      simpa only [DefMon.mk_add, add_assoc] using mk_eq_mk_iff_iso.mpr hC
    · rintro ⟨C, ⟨he, _⟩ | ⟨he, S, S', h⟩⟩
      · cases he
      · change Nonempty (DefObj.Iso (A.add (S'.timesLine.add C))
          (B.add (S.timesLine.add C))) at h
        refine ⟨S, S', sub_eq_sub_iff_add_eq_add.mpr ?_⟩
        rw [add_comm (grothClass S.timesLine), ← grothClass_add, ← grothClass_add,
          grothClass_eq_iff]
        refine ⟨C, mk_eq_mk_iff_iso.mp ?_⟩
        simpa only [DefMon.mk_add, add_assoc] using mk_eq_mk_iff_iso.mpr h

end DefRing

end SpecializingHK.PaperIII.Section4
