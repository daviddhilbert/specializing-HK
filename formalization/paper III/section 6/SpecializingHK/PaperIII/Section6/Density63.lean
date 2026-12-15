import SpecializingHK.PaperIII.Section5.Paper
import SpecializingHK.PaperI.Section6.LocalFields
import SpecializingHK.PaperI.Section6.RootBridge

/-!
# Paper III, Section 6: Remark 6.1 (3) — Proposition 5.1 over `𝕊_{E,ϖ}`

Formalization of Remark 6.1 (3) of paper III (`paper/motivic-fourier.tex`): Proposition 5.1
applied to quantifier-free `L_RV(ϖ)`-formulas `φ(ϑ, ϖ, y)` whose first `VF` variable is read at
a root `ϑ` of `P ∈ ℤ[X]`.

As the paper states, we apply Section 5's `proposition_5_1_1` and `proposition_5_1_2` to the
quantifier-free formula

```
  φ(y_0, ϖ, y) ∧ P(y_0) = 0
```

in the variables `(y, y_0)` at the tuple `(b, ϑ)` (`Fin.snoc b θ`), so that the first coordinate
`b_1` (`b 0`) remains at index `0` and the hypotheses of (2) are read over the base
`generatedBase hc ϖ.val (fun i => (Fin.snoc b θ i).val)`, which coincides with `dcl(ϑ, ϖ, b)`
(`generatedBase_snoc_vf_eq_dcl`).

## Encodings

* A quantifier-free formula `φ(ϑ, ϖ, y)` in `n` tuple variables `y` is an
  `LRVpt.Formula (Fin (n + 1))` with `φ.IsQF`, whose variable `0` is read at `ϑ` and whose
  remaining variables `i.succ` are read at `y_i` (`Fin.cons`).
* A member `(L, ϖ_L, ϑ_L)` of `𝔏_E` is paper I's `RootedLocalField P` (a `PointedLocalField`
  equipped with a root `ϑ_L` of `P` in `L`).
* The hypotheses of (2) over `F = VF(dcl(ϑ, ϖ, b))` and the conclusions on `v_L(ϖ_L)` and `b'_1`
  are stated in the exact form of Section 5's `proposition_5_1_2`:
  - `v(ϖ) ∉ 2Γ_F` says that `v(ϖ)` is not the square (in Mathlib's multiplicative valuation
    notation) of the value of a nonzero element of `F`;
  - `b_1` is a unit whose residue is not a square in `k_F` says that `v(b_1) = 1` and no `y ∈ F`
    has `v(y² - b_1) < 1`;
  - `v_L(ϖ_L)` is odd says that `v_L(ϖ_L) = v_L(π)^k` for a uniformizer `π` of `L` and odd `k`;
  - `b'_1` is a unit of non-square residue says that `v_L(b'_1) = 1` and no `z ∈ L` has
    `v_L(z² - b'_1) < 1`.
* Both items hold for any integer polynomial `P : Polynomial ℤ` with a root `ϑ` in `VF(𝕌)`; the
  specializations to paper I's `PrimitivePolynomial` are provided as `remark_6_1_3_1_primitive`
  and `remark_6_1_3_2_primitive`.
* The literature inputs are exactly Section 5's explicit hypotheses: `Section5.HenselizationInput`
  (Engler–Prestel) for both items, and for (2) `Section5.LangWeil`,
  `Section5.GeometricIntegralityOfFibres` (EGA IV₃, Théorème 9.7.7) and
  `Section5.ChebotarevQuadratic` (Neukirch, Chapter VII, §13).
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section6

namespace SpecializingHK.PaperIII.Section6

/-! ## The base `dcl(ϑ, ϖ, b)` and the reindexed formula `φ(y_0, ϖ, y) ∧ P(y_0) = 0` -/

/-- Reindexing of `Fin (m + 1)` that sends variable `0` (the root `y_0`) to `Fin.last m` and keeps
the `m` variables `y_i` at `i.castSucc`, preserving index `0` as the first coordinate `y_1`. -/
def moveRootLast (m : ℕ) : Fin (m + 1) → Fin (m + 1) :=
  Fin.cases (Fin.last m) Fin.castSucc

/-- The formula `φ(y_0, ϖ, y) ∧ P(y_0) = 0` in the variables `(y, y_0)`, with `y_0` placed at
`Fin.last m` so that `y_1` stays at index `0`. -/
def withRootFormula {m : ℕ} (P : Polynomial ℤ) (φ : LRVpt.Formula (Fin (m + 1))) :
    LRVpt.Formula (Fin (m + 1)) :=
  φ.relabel (moveRootLast m) ⊓ rootFormula P (Fin.last m)

/-- Conjoining `P(y_0) = 0` and moving the root variable to the last coordinate preserves
quantifier-freeness. -/
theorem withRootFormula_isQF {m : ℕ} (P : Polynomial ℤ) {φ : LRVpt.Formula (Fin (m + 1))}
    (hφ : φ.IsQF) : (withRootFormula P φ).IsQF :=
  (isQF_relabel hφ (moveRootLast m)).inf (rootFormula_isQF P (Fin.last m))

/-- For any tuple `b` and element `θ`, `𝕊_ϖ⟨b, θ⟩ = generatedBase hc ϖ (Fin.snoc b θ)` is the
definable closure `dcl(θ, ϖ, b)`. -/
theorem generatedBase_snoc_eq_dcl {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) (ϖ θ : U) {n : ℕ} (b : Fin n → U) :
    generatedBase hc ϖ (Fin.snoc b θ) =
      SpecialTransformations.Section3.definableClosureSubstructure hc ({θ, ϖ} ∪ Set.range b) := by
  unfold generatedBase
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl (Or.inr rfl)
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · exact Or.inr ⟨j, by simp⟩
  · rintro ((rfl | rfl) | ⟨j, rfl⟩)
    · exact Or.inr ⟨Fin.last n, by simp⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j.castSucc, by simp⟩

/-- For `VF` elements `ϖ`, `θ` and a `VF` tuple `b`, the base
`generatedBase hc ϖ.val (fun i => ((Fin.snoc b θ : Fin (n + 1) → VFType (M := U)) i).val)` used in
`remark_6_1_3_2` coincides with `dcl(θ, ϖ, b)`. -/
theorem generatedBase_snoc_vf_eq_dcl {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) (ϖ θ : VFType (M := U)) {n : ℕ}
    (b : Fin n → VFType (M := U)) :
    generatedBase hc ϖ.val (fun i => ((Fin.snoc b θ : Fin (n + 1) → VFType (M := U)) i).val) =
      SpecialTransformations.Section3.definableClosureSubstructure hc
        ({θ.val, ϖ.val} ∪ Set.range fun i => (b i).val) := by
  have hsnoc : (fun i => ((Fin.snoc b θ : Fin (n + 1) → VFType (M := U)) i).val) =
      Fin.snoc (fun i => (b i).val) θ.val := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [hsnoc]
  exact generatedBase_snoc_eq_dcl hc ϖ.val θ.val (fun i => (b i).val)

/-- Appending or prepending `θ` yields the same generated base: `𝕊_ϖ⟨b, θ⟩ = 𝕊_ϖ⟨θ, b⟩`. -/
theorem generatedBase_snoc_eq_cons {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) (ϖ θ : U) {n : ℕ} (b : Fin n → U) :
    generatedBase hc ϖ (Fin.snoc b θ) = generatedBase hc ϖ (Fin.cons θ b) := by
  rw [generatedBase_snoc_eq_dcl]
  unfold generatedBase
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ((rfl | rfl) | ⟨j, rfl⟩)
    · exact Or.inr ⟨0, by simp⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j.succ, by simp⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl (Or.inr rfl)
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · exact Or.inr ⟨j, by simp⟩

private theorem holds_inf {K α : Type} [LRV.Structure K] (w : K)
    (φ ψ : LRVpt.Formula α) (s : α → K) :
    Holds w (φ ⊓ ψ) s ↔ Holds w φ s ∧ Holds w ψ s :=
  Formula.realize_inf (L := LRVpt) (M := PaperI.Section2.Pointed K w)
    (v := PaperI.Section2.Pointed.mk w ∘ s)

private theorem holds_relabel {K α β : Type} [LRV.Structure K] (w : K) (f : α → β)
    (φ : LRVpt.Formula α) (s : β → K) :
    Holds w (φ.relabel f) s ↔ Holds w φ (s ∘ f) :=
  Formula.realize_relabel (L := LRVpt) (M := PaperI.Section2.Pointed K w)
    (v := PaperI.Section2.Pointed.mk w ∘ s)

private theorem map_snoc_comp_moveRootLast {α β : Type*} (g : α → β) {m : ℕ}
    (b : Fin m → α) (x : α) :
    (fun i => g ((Fin.snoc b x : Fin (m + 1) → α) i)) ∘ moveRootLast m =
      Fin.cons (g x) (fun i => g (b i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [moveRootLast]

private theorem comp_moveRootLast_eq_cons_init {α β : Type*} (g : α → β) {m : ℕ}
    (c : Fin (m + 1) → α) :
    (fun i => g (c i)) ∘ moveRootLast m =
      Fin.cons (g (c (Fin.last m))) (fun i => g (Fin.init c i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [moveRootLast, Fin.init]

private theorem holds_rootFormula_acvf {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (ϖ : VFType (M := U)) (P : Polynomial ℤ) {α : Type} (i : α) (s : α → VFType (M := U)) :
    Holds ϖ.val (rootFormula P i) (fun j => (s j).val) ↔
      P.eval₂ (Int.castRingHom (VFType (M := U))) (s i) = 0 := by
  have := valuedField_of_acvf (M := U)
  rw [holds_rootFormula_iff, ← isVFRoot_iff_native, isVFRoot_vfType_iff]

private theorem holds_rootFormula_local (L : PointedLocalField) (P : Polynomial ℤ) {α : Type}
    (i : α) (s : α → L.carrier) :
    Holds L.pt (rootFormula P i) (fun j => (Sum.inl (s j) : L.K)) ↔
      P.eval₂ (Int.castRingHom L.carrier) (s i) = 0 := by
  have hrel : Holds L.pt (rootFormula P i) (fun j => (Sum.inl (s j) : L.K)) ↔
      L.HoldsAt (rootFormula P (Sum.inl (0 : Fin 1))) ![s i] Fin.elim0 := by
    rw [PointedLocalField.HoldsAt, rootFormula, rootFormula, holds_relabel, holds_relabel]
    rfl
  exact hrel.trans (holdsAt_rootFormula_iff L P ![s i] Fin.elim0)

private theorem holds_withRootFormula_snoc {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (ϖ : VFType (M := U)) (P : Polynomial ℤ) (θ : VFType (M := U))
    (hθ : P.eval₂ (Int.castRingHom (VFType (M := U))) θ = 0)
    {m : ℕ} (φ : LRVpt.Formula (Fin (m + 1))) (b : Fin m → VFType (M := U))
    (hφb : Holds ϖ.val φ (Fin.cons θ.val (fun i => (b i).val))) :
    Holds ϖ.val (withRootFormula P φ)
      (fun i => ((Fin.snoc b θ : Fin (m + 1) → VFType (M := U)) i).val) := by
  rw [withRootFormula, holds_inf, holds_relabel,
    map_snoc_comp_moveRootLast (fun x : VFType (M := U) => x.val) b θ,
    holds_rootFormula_acvf]
  exact ⟨hφb, by simpa using hθ⟩

private theorem holds_withRootFormula_local_elim (L : PointedLocalField) (P : Polynomial ℤ)
    {m : ℕ} (φ : LRVpt.Formula (Fin (m + 1))) (c' : Fin (m + 1) → L.carrier)
    (h : Holds L.pt (withRootFormula P φ) (fun i => (Sum.inl (c' i) : L.K))) :
    P.eval₂ (Int.castRingHom L.carrier) (c' (Fin.last m)) = 0 ∧
      Holds L.pt φ
        (Fin.cons (Sum.inl (c' (Fin.last m)) : L.K)
          (fun i => (Sum.inl (Fin.init c' i) : L.K))) := by
  rw [withRootFormula, holds_inf, holds_relabel,
    comp_moveRootLast_eq_cons_init (fun x : L.carrier => (Sum.inl x : L.K)) c',
    holds_rootFormula_local] at h
  exact ⟨h.2, h.1⟩

/-! ## Remark 6.1 (3): Proposition 5.1 over `𝕊_{E,ϖ}` -/

/-- **Remark 6.1 (3), part (1).** Proposition 5.1 (1) for a quantifier-free `L_RV(ϖ)`-formula
`φ(ϑ, ϖ, y)` whose first `VF` variable is read at a root `ϑ` of `P ∈ ℤ[X]` in `𝕌`:

Hypotheses:
(i) `hH` (`Section5.HenselizationInput`, Engler–Prestel);
(ii) a model `U` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` (`hU`), a polynomial `P ∈ ℤ[X]`, and a root `θ ∈ VF(U)`
  of `P` (`hθ`);
(iii) a quantifier-free formula `φ : LRVpt.Formula (Fin (n + 1))` and a tuple `b : Fin n → VF(U)`
  with `U ⊨ φ(θ, ϖ, b)` (`hφb`, encoded via `Fin.cons`);
(iv) a cutoff `N : ℕ`.

Conclusion: there are a member `T = (L, ϖ_L, ϑ_L)` of `𝔏_E` (`RootedLocalField P`) with
`p_L > N` and a tuple `b'` in `L` with `L ⊨ φ(ϑ_L, ϖ_L, b')`.

Proved by applying `proposition_5_1_1` to `φ(y_0, ϖ, y) ∧ P(y_0) = 0` at `(b, ϑ)`. -/
theorem remark_6_1_3_1 (hH : Section5.HenselizationInput)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] (ϖ : VFType (M := U))
    (hU : ModelsTheory ϖ.val ACVFpt) (P : Polynomial ℤ) (θ : VFType (M := U))
    (hθ : P.eval₂ (Int.castRingHom (VFType (M := U))) θ = 0)
    {n : ℕ} (φ : LRVpt.Formula (Fin (n + 1))) (hφ : φ.IsQF)
    (b : Fin n → VFType (M := U))
    (hφb : Holds ϖ.val φ (Fin.cons θ.val (fun i => (b i).val))) (N : ℕ) :
    ∃ T : RootedLocalField P, N < T.toPointedLocalField.p ∧
      ∃ b' : Fin n → T.toPointedLocalField.carrier,
        Holds T.toPointedLocalField.pt φ
          (Fin.cons (Sum.inl T.theta : T.toPointedLocalField.K)
            (fun i => (Sum.inl (b' i) : T.toPointedLocalField.K))) := by
  obtain ⟨L, hLp, c', hc'⟩ :=
    SpecializingHK.PaperIII.proposition_5_1_1 hH ϖ hU (withRootFormula P φ)
      (withRootFormula_isQF P hφ) (Fin.snoc b θ)
      (holds_withRootFormula_snoc ϖ P θ hθ φ b hφb) N
  obtain ⟨hroot, hφc'⟩ := holds_withRootFormula_local_elim L P φ c' hc'
  exact ⟨⟨L, c' (Fin.last n), hroot⟩, hLp, Fin.init c', hφc'⟩

/-- **Remark 6.1 (3), part (2).** Proposition 5.1 (2) for a quantifier-free `L_RV(ϖ)`-formula
`φ(ϑ, ϖ, y)` whose first `VF` variable is read at a root `ϑ` of `P ∈ ℤ[X]` in `𝕌`, with the
hypotheses read over `F = VF(dcl(ϑ, ϖ, b))` (encoded as `generatedBase hc ϖ.val` at `Fin.snoc b θ`,
which equals `dcl(ϑ, ϖ, b)` by `generatedBase_snoc_vf_eq_dcl`, keeping `b_1 = b 0` at index `0`):

Hypotheses:
(i) Section 5's literature inputs `hH` (`HenselizationInput`), `hLW` (`LangWeil`), `hEGA`
  (`GeometricIntegralityOfFibres`, EGA IV₃ 9.7.7) and `hC` (`ChebotarevQuadratic`);
(ii) a canonical model `U` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` (`hc`, `hU`), a polynomial `P ∈ ℤ[X]`, and a
  root `θ ∈ VF(U)` of `P` (`hθ`);
(iii) a quantifier-free formula `φ : LRVpt.Formula (Fin ((n + 1) + 1))` and a tuple
  `b : Fin (n + 1) → VF(U)` with `U ⊨ φ(θ, ϖ, b)` (`hφb`);
(iv) `v(ϖ) ∉ 2Γ_F` (`hϖ2`), `b_1` is a unit (`hb1`), and the residue of `b_1` is not a square in
  `k_F` (`hb2`);
(v) a cutoff `N : ℕ`.

Conclusion: there are a member `T = (L, ϖ_L, ϑ_L)` of `𝔏_E` (`RootedLocalField P`) with `p_L > N`
and `v_L(ϖ_L)` odd (in terms of a uniformizer `π` of `L`: `v_L(ϖ_L) = v_L(π)^k` with `k` odd), and
a tuple `b'` in `L` with `L ⊨ φ(ϑ_L, ϖ_L, b')` such that `b'_1` is a unit whose residue is not a
square in the residue field of `L`.

Proved by applying `proposition_5_1_2` to `φ(y_0, ϖ, y) ∧ P(y_0) = 0` at `(b, ϑ)`. -/
theorem remark_6_1_3_2 (hH : Section5.HenselizationInput) (hLW : Section5.LangWeil)
    (hEGA : Section5.GeometricIntegralityOfFibres) (hC : Section5.ChebotarevQuadratic)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] (hc : CanonicalStructure.IsCanonical (M := U))
    (ϖ : VFType (M := U)) (hU : ModelsTheory ϖ.val ACVFpt) (P : Polynomial ℤ)
    (θ : VFType (M := U)) (hθ : P.eval₂ (Int.castRingHom (VFType (M := U))) θ = 0)
    {n : ℕ} (φ : LRVpt.Formula (Fin ((n + 1) + 1))) (hφ : φ.IsQF)
    (b : Fin (n + 1) → VFType (M := U))
    (hφb : Holds ϖ.val φ (Fin.cons θ.val (fun i => (b i).val)))
    (hϖ2 : ∀ y : VFType (M := U),
      y.val ∈ generatedBase hc ϖ.val
        (fun i => ((Fin.snoc b θ : Fin ((n + 1) + 1) → VFType (M := U)) i).val) → y ≠ 0 →
        SpecializingHK.PaperI.Section3.ambientValuation ϖ ≠
          SpecializingHK.PaperI.Section3.ambientValuation y ^ 2)
    (hb1 : SpecializingHK.PaperI.Section3.ambientValuation (b 0) = 1)
    (hb2 : ∀ y : VFType (M := U),
      y.val ∈ generatedBase hc ϖ.val
        (fun i => ((Fin.snoc b θ : Fin ((n + 1) + 1) → VFType (M := U)) i).val) →
        ¬ SpecializingHK.PaperI.Section3.ambientValuation (y ^ 2 - b 0) < 1) (N : ℕ) :
    ∃ T : RootedLocalField P, N < T.toPointedLocalField.p ∧
      (∃ (π : T.toPointedLocalField.carrier) (k : ℤ),
        vL T.toPointedLocalField.carrier π < 1 ∧
        (∀ x : T.toPointedLocalField.carrier, x ≠ 0 →
          ∃ m : ℤ, vL T.toPointedLocalField.carrier x = vL T.toPointedLocalField.carrier π ^ m) ∧
        Odd k ∧
        vL T.toPointedLocalField.carrier T.toPointedLocalField.point =
          vL T.toPointedLocalField.carrier π ^ k) ∧
      ∃ b' : Fin (n + 1) → T.toPointedLocalField.carrier,
        Holds T.toPointedLocalField.pt φ
          (Fin.cons (Sum.inl T.theta : T.toPointedLocalField.K)
            (fun i => (Sum.inl (b' i) : T.toPointedLocalField.K))) ∧
        vL T.toPointedLocalField.carrier (b' 0) = 1 ∧
        ∀ z : T.toPointedLocalField.carrier, ¬ vL T.toPointedLocalField.carrier (z ^ 2 - b' 0) < 1 := by
  have hsnoc0 : (Fin.snoc b θ : Fin ((n + 1) + 1) → VFType (M := U)) 0 = b 0 := by
    change (Fin.snoc b θ : Fin ((n + 1) + 1) → VFType (M := U)) (Fin.castSucc (0 : Fin (n + 1))) =
      b 0
    simp
  obtain ⟨L, hLp, hodd, c', hc', hc'1, hc'2⟩ :=
    SpecializingHK.PaperIII.proposition_5_1_2 hH hLW hEGA hC hc ϖ hU
      (withRootFormula P φ) (withRootFormula_isQF P hφ) (Fin.snoc b θ)
      (holds_withRootFormula_snoc ϖ P θ hθ φ b hφb) hϖ2 (hsnoc0.symm ▸ hb1)
      (fun y hy => hsnoc0.symm ▸ hb2 y hy) N
  obtain ⟨hroot, hφc'⟩ := holds_withRootFormula_local_elim L P φ c' hc'
  exact ⟨⟨L, c' (Fin.last (n + 1)), hroot⟩, hLp, hodd, Fin.init c', hφc', hc'1, hc'2⟩

/-- **Remark 6.1 (3), part (1)** specialized to paper I's `PrimitivePolynomial`. -/
theorem remark_6_1_3_1_primitive (hH : Section5.HenselizationInput)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] (ϖ : VFType (M := U))
    (hU : ModelsTheory ϖ.val ACVFpt) (D : PrimitivePolynomial) (θ : VFType (M := U))
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := U))) θ = 0)
    {n : ℕ} (φ : LRVpt.Formula (Fin (n + 1))) (hφ : φ.IsQF)
    (b : Fin n → VFType (M := U))
    (hφb : Holds ϖ.val φ (Fin.cons θ.val (fun i => (b i).val))) (N : ℕ) :
    ∃ T : RootedLocalField D.P, N < T.toPointedLocalField.p ∧
      ∃ b' : Fin n → T.toPointedLocalField.carrier,
        Holds T.toPointedLocalField.pt φ
          (Fin.cons (Sum.inl T.theta : T.toPointedLocalField.K)
            (fun i => (Sum.inl (b' i) : T.toPointedLocalField.K))) :=
  remark_6_1_3_1 hH ϖ hU D.P θ hθ φ hφ b hφb N

/-- **Remark 6.1 (3), part (2)** specialized to paper I's `PrimitivePolynomial`. -/
theorem remark_6_1_3_2_primitive (hH : Section5.HenselizationInput) (hLW : Section5.LangWeil)
    (hEGA : Section5.GeometricIntegralityOfFibres) (hC : Section5.ChebotarevQuadratic)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] (hc : CanonicalStructure.IsCanonical (M := U))
    (ϖ : VFType (M := U)) (hU : ModelsTheory ϖ.val ACVFpt) (D : PrimitivePolynomial)
    (θ : VFType (M := U)) (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := U))) θ = 0)
    {n : ℕ} (φ : LRVpt.Formula (Fin ((n + 1) + 1))) (hφ : φ.IsQF)
    (b : Fin (n + 1) → VFType (M := U))
    (hφb : Holds ϖ.val φ (Fin.cons θ.val (fun i => (b i).val)))
    (hϖ2 : ∀ y : VFType (M := U),
      y.val ∈ generatedBase hc ϖ.val
        (fun i => ((Fin.snoc b θ : Fin ((n + 1) + 1) → VFType (M := U)) i).val) → y ≠ 0 →
        SpecializingHK.PaperI.Section3.ambientValuation ϖ ≠
          SpecializingHK.PaperI.Section3.ambientValuation y ^ 2)
    (hb1 : SpecializingHK.PaperI.Section3.ambientValuation (b 0) = 1)
    (hb2 : ∀ y : VFType (M := U),
      y.val ∈ generatedBase hc ϖ.val
        (fun i => ((Fin.snoc b θ : Fin ((n + 1) + 1) → VFType (M := U)) i).val) →
        ¬ SpecializingHK.PaperI.Section3.ambientValuation (y ^ 2 - b 0) < 1) (N : ℕ) :
    ∃ T : RootedLocalField D.P, N < T.toPointedLocalField.p ∧
      (∃ (π : T.toPointedLocalField.carrier) (k : ℤ),
        vL T.toPointedLocalField.carrier π < 1 ∧
        (∀ x : T.toPointedLocalField.carrier, x ≠ 0 →
          ∃ m : ℤ, vL T.toPointedLocalField.carrier x = vL T.toPointedLocalField.carrier π ^ m) ∧
        Odd k ∧
        vL T.toPointedLocalField.carrier T.toPointedLocalField.point =
          vL T.toPointedLocalField.carrier π ^ k) ∧
      ∃ b' : Fin (n + 1) → T.toPointedLocalField.carrier,
        Holds T.toPointedLocalField.pt φ
          (Fin.cons (Sum.inl T.theta : T.toPointedLocalField.K)
            (fun i => (Sum.inl (b' i) : T.toPointedLocalField.K))) ∧
        vL T.toPointedLocalField.carrier (b' 0) = 1 ∧
        ∀ z : T.toPointedLocalField.carrier, ¬ vL T.toPointedLocalField.carrier (z ^ 2 - b' 0) < 1 :=
  remark_6_1_3_2 hH hLW hEGA hC hc ϖ hU D.P θ hθ φ hφ b hφb hϖ2 hb1 hb2 N

/-- **Remark 6.1 (3)**, parts (1) and (2) bundled. -/
theorem remark_6_1_3 :
    (type_of% @remark_6_1_3_1) ∧ (type_of% @remark_6_1_3_2) :=
  ⟨@remark_6_1_3_1, @remark_6_1_3_2⟩

end SpecializingHK.PaperIII.Section6
