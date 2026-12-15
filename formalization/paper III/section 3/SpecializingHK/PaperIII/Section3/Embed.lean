import SpecializingHK.PaperIII.Section3.Basic

/-!
# Countable models of `HEN₀` inside one saturated model

Two model-theoretic facts used to read "for every `𝕄 ⊨ HEN₀`" inside one fixed saturated model `M` of
`ACVF(0,0)` with the point `ϖ` (paper I's convention after Lemma I.4.1 places every model of `HEN₀` as a
henselian substructure of the monster model):

* `exists_countable_elementary` (downward Löwenheim–Skolem): every model `K` of `HEN₀` and every finite
  tuple `s` of `K` lie in a countable elementary substructure `K₀ ≼ K`;
* `exists_embedding_ambient`: every countable model `K₀` of `HEN₀` embeds into `M` over `ϖ`, if `M ⊨ ACVF`
  with `ϖ ∈ 𝔪 \ 0` is `κ`-saturated for some `κ > ℵ₀`. The image is a henselian substructure of `M`
  (paper I's `isHenselian_range`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open SpecialTransformations.Milestone0.Transfer

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

/-- **Downward Löwenheim–Skolem for models of `HEN₀`.** Every model `K` of `HEN₀` and every finite tuple
`s` of `K` lie in a countable model `K₀` of `HEN₀`, embedded elementarily (`e` preserves and reflects
every `L_RV(ϖ)`-formula). -/
theorem exists_countable_elementary {K : Type} [LRV.Structure K] (ϖ : K)
    (hK : ModelsTheory ϖ HEN0) {α : Type} [Finite α] (s : α → K) :
    ∃ (K₀ : Type) (_ : LRV.Structure K₀) (ϖ₀ : K₀) (e : K₀ → K) (s₀ : α → K₀),
      Countable K₀ ∧ ModelsTheory ϖ₀ HEN0 ∧ e ϖ₀ = ϖ ∧ e ∘ s₀ = s ∧
      ∀ {β : Type} (φ : LRVpt.Formula β) (v : β → K₀), Holds ϖ₀ φ v ↔ Holds ϖ φ (e ∘ v) := by
  by_cases hcount : Countable K
  · exact ⟨K, inferInstance, ϖ, id, s, hcount, hK, rfl, rfl, fun _ _ => Iff.rfl⟩
  let A : Set (Pointed K ϖ) := Set.range s
  have hA : Cardinal.mk A ≤ Cardinal.aleph0 := (Set.finite_range s).countable.le_aleph0
  have hL : LRVpt.card ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hsize : Cardinal.aleph0 ≤ Cardinal.mk (Pointed K ϖ) :=
    le_of_not_ge (mt Cardinal.mk_le_aleph0_iff.mp hcount)
  obtain ⟨S, hAS, hS⟩ := LRVpt.exists_elementarySubstructure_card_eq A
    (Cardinal.aleph0 : Cardinal.{0}) le_rfl (by simpa only [Cardinal.lift_id] using hA)
    (by simpa only [Cardinal.lift_id] using hL) (by simpa only [Cardinal.lift_id] using hsize)
  let _ : LRV.Structure S := incl.reduct S
  let ϖ₀ : S := ↑(LRV.con ())
  let s₀ : α → S := fun i => ⟨s i, hAS ⟨i, rfl⟩⟩
  have hstructure :
      (inferInstance : LRVpt.Structure (Pointed S ϖ₀)) =
        ElementarySubstructure.inducedStructure S := by
    apply Structure.ext
    · funext n f x
      rcases f with f | f
      · rfl
      · cases n with
        | zero =>
          cases f
          exact congrArg (Structure.funMap (M := S) (LRV.con ()))
            (Subsingleton.elim default x)
        | succ n => exact isEmptyElim f
    · funext n r x
      rcases r with r | r
      · rfl
      · exact isEmptyElim r
  refine ⟨S, inferInstance, ϖ₀, Subtype.val, s₀,
    Cardinal.mk_le_aleph0_iff.mp (le_of_eq (by simpa using hS)), ?_, rfl, rfl, ?_⟩
  · exact Eq.mpr (congrArg (fun str => @Theory.Model LRVpt S str HEN0) hstructure)
      ((S.theory_model_iff HEN0).mpr hK)
  · intro β φ v
    exact (congrArg (fun str => @Formula.Realize LRVpt S str β φ v) hstructure).to_iff.trans
      (S.subtype.map_formula φ v).symm

/-- Realize the next coordinate's type over a tuple that already agrees on all formulas. -/
private theorem exists_tuple_extension {U M : Type} [LRV.Structure U] [LRV.Structure M]
    {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hsat : Saturated M κ)
    {n : ℕ} {a : Fin n → U} {b : Fin n → M}
    (hab : ∀ φ : LRV.Formula (Fin n), φ.Realize a ↔ φ.Realize b) (x : U) :
    ∃ y : M, ∀ φ : LRV.Formula (Fin (n + 1)),
      φ.Realize (Fin.snoc a x) ↔ φ.Realize (Fin.snoc b y) := by
  let p : Set (LRV.BoundedFormula (Fin n) 1) := {φ | φ.Realize a (fun _ => x)}
  have hfin : FinitelySatisfiable b p := by
    intro l hl
    let ψ : LRV.Formula (Fin n) := (l.foldr (· ⊓ ·) ⊤).ex
    have hψ (V : Type) [LRV.Structure V] (v : Fin n → V) :
        ψ.Realize v ↔ ∃ z : V, ∀ φ ∈ l, φ.Realize v (fun _ => z) := by
      have hconst (z : V) : Fin.snoc (default : Fin 0 → V) z = fun _ => z := by
        funext i
        rw [Subsingleton.elim (α := Fin 1) i (Fin.last 0), Fin.snoc_last]
      simp only [ψ, Formula.Realize, BoundedFormula.realize_ex,
        BoundedFormula.realize_foldr_inf, hconst]
    obtain ⟨y, hy⟩ := (hψ M b).mp ((hab ψ).mp ((hψ U a).mpr ⟨x, hl⟩))
    exact ⟨fun _ => y, hy⟩
  obtain ⟨ys, hys⟩ := hsat (Fin n) b
    ((Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt hκ) p hfin
  let y := ys 0
  have hy : (fun _ => y) = ys := funext fun i => congrArg ys (Subsingleton.elim 0 i)
  let move : Fin (n + 1) → Fin n ⊕ Fin 1 := Fin.lastCases (Sum.inr 0) Sum.inl
  have hmove (V : Type) [LRV.Structure V] (v : Fin n → V) (z : V)
      (φ : LRV.Formula (Fin (n + 1))) :
      (BoundedFormula.relabel move φ).Realize v (fun _ => z) ↔
        φ.Realize (Fin.snoc v z) := by
    rw [BoundedFormula.realize_relabel]
    have hv : Sum.elim v (fun _ => z) ∘ move = Fin.snoc v z := by
      funext i
      cases i using Fin.lastCases <;> simp [move]
    change BoundedFormula.Realize φ (Sum.elim v (fun _ => z) ∘ move) (fun _ => z) ↔ _
    rw [hv]
    exact Formula.boundedFormula_realize_eq_realize _ _ _
  have hforward (φ : LRV.Formula (Fin (n + 1))) (hφ : φ.Realize (Fin.snoc a x)) :
      φ.Realize (Fin.snoc b y) := by
    apply (hmove M b y φ).mp
    rw [hy]
    exact hys _ ((hmove U a x φ).mpr hφ)
  refine ⟨y, fun φ => ⟨hforward φ, ?_⟩⟩
  intro hφ
  by_contra h
  exact (Formula.realize_not.mp (hforward (∼φ) (Formula.realize_not.mpr h))) hφ

/-- Extend the realization of a named point to the finite prefixes of an enumeration. -/
private theorem exists_sequence_realization {U M : Type} [LRV.Structure U] [LRV.Structure M]
    {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hsat : Saturated M κ) (a : ℕ → U) (b₀ : M)
    (h₀ : ∀ φ : LRV.Formula (Fin 1), φ.Realize (fun _ => a 0) ↔ φ.Realize (fun _ => b₀)) :
    ∃ b : ℕ → M, b 0 = b₀ ∧ ∀ {n : ℕ} (φ : LRV.Formula (Fin n)) (v : Fin n → ℕ),
      φ.Realize (a ∘ v) ↔ φ.Realize (b ∘ v) := by
  let Prefix (n : ℕ) :=
    {t : Fin (n + 1) → M // ∀ φ : LRV.Formula (Fin (n + 1)),
      φ.Realize (a ∘ Fin.val) ↔ φ.Realize t}
  have ha (n : ℕ) : Fin.snoc (a ∘ (Fin.val : Fin (n + 1) → ℕ)) (a (n + 1)) =
      a ∘ (Fin.val : Fin (n + 2) → ℕ) := by
    funext i
    cases i using Fin.lastCases <;> simp [Function.comp_def]
  let next (n : ℕ) (t : Prefix n) := exists_tuple_extension hκ hsat t.property (a (n + 1))
  let tuples : ∀ n, Prefix n := Nat.rec
    ⟨fun _ => b₀, by
      have h : (a ∘ (Fin.val : Fin 1 → ℕ)) = fun _ => a 0 := by
        funext i
        rw [Subsingleton.elim i 0]
        rfl
      rw [h]
      exact h₀⟩
    (fun n t => ⟨Fin.snoc t.val (next n t).choose, ha n ▸ (next n t).choose_spec⟩)
  let b (n : ℕ) := (tuples n).val (Fin.last n)
  have hprefix (n : ℕ) (i : Fin (n + 1)) : (tuples n).val i = b i.val := by
    induction n with
    | zero =>
      rw [Subsingleton.elim (α := Fin 1) i (Fin.last 0)]
      rfl
    | succ n ih =>
      cases i using Fin.lastCases with
      | last => rfl
      | cast i =>
        change Fin.snoc (α := fun _ => M)
          (tuples n).val (next n (tuples n)).choose i.castSucc = b i.val
        rw [Fin.snoc_castSucc]
        exact ih i
  refine ⟨b, rfl, fun φ v => ?_⟩
  obtain ⟨N, hN⟩ := Finite.exists_le v
  let w (i : _) : Fin (N + 1) := ⟨v i, Nat.lt_succ_of_le (hN i)⟩
  have h := (tuples N).property (φ.relabel w)
  rw [Formula.realize_relabel, Formula.realize_relabel] at h
  have hw : (tuples N).val ∘ w = b ∘ v := funext fun i => hprefix N (w i)
  rw [hw] at h
  exact h

/-- **Countable models of `HEN₀` embed into a saturated model over `ϖ`.** If `M ⊨ ACVF` with the point
`ϖ` satisfies `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` and is `κ`-saturated for some `κ > ℵ₀`, then every countable model
`K₀` of `HEN₀` has an `L_RV`-embedding into `M` sending its point to `ϖ`. -/
theorem exists_embedding_ambient {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (ϖ : M)
    (hU : ModelsTheory ϖ ACVFpt) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hsat : Saturated M κ)
    {K₀ : Type} [LRV.Structure K₀] [Countable K₀] (ϖ₀ : K₀) (hK : ModelsTheory ϖ₀ HEN0) :
    ∃ e : K₀ ↪[LRV] M, e ϖ₀ = ϖ := by
  obtain ⟨U, sU, _, ϖU, hptU, f, hf, _⟩ := exists_henselian_embedding ϖ₀ hK
  let _ := sU
  have : Nonempty K₀ := ⟨ϖ₀⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat K₀
  -- The named point is the first coordinate, so it is a parameter at every extension step.
  let a (i : ℕ) : U := Nat.casesOn (motive := fun _ => U) i ϖU (f ∘ enum)
  have h₀ (φ : LRV.Formula (Fin 1)) :
      φ.Realize (fun _ => a 0) ↔ φ.Realize (fun _ => ϖ) := by
    let ψ : LRV.Formula Unit := φ.relabel (fun _ => ())
    have hψ (V : Type) [LRV.Structure V] (pt : V) :
        Models pt (Formula.equivSentence ψ) ↔ φ.Realize (fun _ => pt) := by
      change (Formula.equivSentence ψ).Realize (Pointed V pt) ↔ _
      rw [Formula.realize_equivSentence]
      exact Formula.realize_relabel
    exact (hψ U ϖU).symm.trans ((models_iff_of_ACVFpt hptU hU _).trans (hψ M ϖ))
  obtain ⟨b, hb, hreal⟩ := exists_sequence_realization hκ hsat a ϖ h₀
  let index (x : K₀) : ℕ := (henum x).choose + 1
  have ha (x : K₀) : a (index x) = f x := congrArg f (henum x).choose_spec
  let g := b ∘ index
  have hmap {n : ℕ} (φ : LRV.Formula (Fin n)) (v : Fin n → K₀) :
      φ.Realize (f ∘ v) ↔ φ.Realize (g ∘ v) := by
    have hv : a ∘ (index ∘ v) = f ∘ v := funext fun i => ha (v i)
    change φ.Realize (f ∘ v) ↔ φ.Realize (b ∘ (index ∘ v))
    rw [← hv]
    exact hreal φ (index ∘ v)
  let e : K₀ ↪[LRV] M :=
    { toFun := g
      inj' := by
        intro x y hxy
        apply f.injective
        simpa [Formula.realize_equal] using
          (hmap ((Term.var 0).equal (Term.var 1)) ![x, y]).mpr (by simpa using hxy)
      map_fun' := by
        intro n F v
        have h := (hmap (Formula.graph F) (Fin.cons (Structure.funMap F v) v)).mp
          (Formula.realize_graph.mpr (f.map_fun F v).symm)
        rw [Fin.comp_cons, Formula.realize_graph] at h
        exact h.symm
      map_rel' := by
        intro n R v
        exact (hmap (R.formula Term.var) v).symm.trans (f.map_rel R v) }
  refine ⟨e, ?_⟩
  have hsource : a (index ϖ₀) = a 0 := (ha ϖ₀).trans hf
  have hpoint := (hreal ((Term.var 0).equal (Term.var 1)) ![index ϖ₀, 0]).mp
    (by simpa using hsource)
  change b (index ϖ₀) = ϖ
  simpa [hb] using hpoint

end SpecializingHK.PaperIII.Section3
