import SpecializingHK.PaperI.Section4.Models
import SpecializingHK.PaperI.Section4.Transfer
import Mathlib.RingTheory.AdjoinRoot

/-!
# Paper I, Lemma 6.1 (1), (2): root types, completeness, conjugacy and ambient replacement

For an integer polynomial `P : Polynomial ℤ` irreducible over `ℚ`, let `E = ℚ[X] / (P)`
(`RootField P = AdjoinRoot (P.map (Int.castRingHom ℚ))`). Roots of `P` in the `VF` sort of a
model of `HenselianTheory.valuedField` (in particular, of `HEN₀` or `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`) are
stated semantically (`IsVFRoot P y`): `y` lies in `VF` and satisfies `P(y) = 0` in the `VF` field
of the model.

* `exists_ratFunc_embedding_root`: the common valued-field source `VFRV (RatFunc.inftyValuation E)`
  embeds into every model `(M, ϖ)` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` carrying a `VF` root `y` of `P`,
  sending `X⁻¹` to `ϖ` and the constant `AdjoinRoot.root _` to `y`.
* `holds_iff_of_root` (**Lemma 6.1 (1)**, semantic form): any two models `(K₁, ϖ₁)`, `(K₂, ϖ₂)` of
  `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` with `VF` roots `y₁`, `y₂` of `P` satisfy the same unary `L_RV(ϖ)`-formulas
  at `y₁` and `y₂`; `holds_lrv_iff_of_root` and `realize_boundedFormula_iff_of_root` give the
  two-variable `L_RV` forms, and `isComplete_of_rootAxiom` gives theory-level completeness in
  `L_RV(ϖ, ϑ)` for any sentence characterizing `IsVFRoot P`.
* `root_conjugate` (**Lemma 6.1 (2)**): in a strongly `κ`-homogeneous (`ℵ₀ < κ`) model `(M, ϖ)` of
  `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`, any two `VF` roots `θ`, `y` of `P` are conjugate by an `L_RV`-automorphism
  of `M` fixing `ϖ`.
* `exists_henRealization_root` (**Lemma 6.1 (1)**, second half, with `HenRealization`): every
  model `(𝕄, ϖ)` of `HEN₀` with a `VF` root `y` of `P` is isomorphic, via an `L_RV`-isomorphism
  sending `ϖ` to `R.basePt` and `y` to a root in both `R.base` and the ambient `R.M`, to the
  henselian base of a henselian realization `R`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open Classical
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI.Section6

open SpecializingHK.PaperI.Section2
open SpecializingHK.PaperI.Section4
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecialTransformations.Section6

/-! ## Semantic roots in the `VF` sort -/

/-- `y` is a root of `P ∈ ℤ[X]` in the `VF` sort of `M`: `M` satisfies the valued-field core
axioms `HenselianTheory.valuedField`, `y` lies in `VF(M)`, and `P(y) = 0` in the native `VF`
field `NativeField.VF M`. -/
def IsVFRoot {M : Type} [LRV.Structure M] (P : Polynomial ℤ) (y : M) : Prop :=
  ∃ (_ : M ⊨ HenselianTheory.valuedField) (hy : iVF y),
    P.eval₂ (Int.castRingHom (NativeField.VF M)) ⟨y, hy⟩ = 0

/-- A `VF` root lies in the `VF` sort. -/
theorem IsVFRoot.iVF {M : Type} [LRV.Structure M] {P : Polynomial ℤ} {y : M}
    (h : IsVFRoot P y) : iVF y :=
  let ⟨_, hy, _⟩ := h
  hy

private theorem eval₂_intCast_map {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (g : R₁ →+* R₂) (P : Polynomial ℤ) (x : R₁) :
    P.eval₂ (Int.castRingHom R₂) (g x) = g (P.eval₂ (Int.castRingHom R₁) x) := by
  rw [Polynomial.hom_eval₂ P (Int.castRingHom R₁) g x]
  congr 1
  exact RingHom.ext_int _ _

/-- Characterization of `IsVFRoot` in a model of `HenselianTheory.valuedField`. -/
theorem isVFRoot_iff_native {M : Type} [LRV.Structure M]
    [hM : M ⊨ HenselianTheory.valuedField] (P : Polynomial ℤ) (y : M) :
    IsVFRoot P y ↔ ∃ hy : iVF y, P.eval₂ (Int.castRingHom (NativeField.VF M)) ⟨y, hy⟩ = 0 :=
  ⟨fun ⟨_, hy, h⟩ => ⟨hy, h⟩, fun ⟨hy, h⟩ => ⟨hM, hy, h⟩⟩

/-- Characterization of `IsVFRoot` in a model of `ACVF` via `VFType (M := M)`. -/
theorem isVFRoot_iff_vfType {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (P : Polynomial ℤ) (y : M) :
    IsVFRoot P y ↔ ∃ hy : iVF y, P.eval₂ (Int.castRingHom (VFType (M := M))) ⟨y, hy⟩ = 0 := by
  have := valuedField_of_acvf (M := M)
  rw [isVFRoot_iff_native]
  refine exists_congr fun hy => ?_
  let e := nativeVFEquiv M
  let x : NativeField.VF M := ⟨y, hy⟩
  have he : e.toRingHom x = ⟨y, hy⟩ := rfl
  rw [← he, eval₂_intCast_map e.toRingHom]
  exact e.map_eq_zero_iff.symm

/-- For `y : VFType (M := M)` in a model of `ACVF`, `IsVFRoot P y.val` is evaluation of `P` at `y`
in `VFType (M := M)`. -/
theorem isVFRoot_vfType_iff {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (P : Polynomial ℤ) (y : VFType (M := M)) :
    IsVFRoot P y.val ↔ P.eval₂ (Int.castRingHom (VFType (M := M))) y = 0 := by
  rw [isVFRoot_iff_vfType]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨y.property, h⟩⟩

/-- `IsVFRoot` is preserved and reflected by any `L_RV`-embedding between models of
`HenselianTheory.valuedField`. -/
theorem isVFRoot_embedding_iff {K U : Type} [LRV.Structure K] [LRV.Structure U]
    [K ⊨ HenselianTheory.valuedField] [U ⊨ HenselianTheory.valuedField]
    (f : K ↪[LRV] U) (P : Polynomial ℤ) (y : K) :
    IsVFRoot P (f y) ↔ IsVFRoot P y := by
  rw [isVFRoot_iff_native, isVFRoot_iff_native]
  let g := nativeVFHom f
  constructor
  · rintro ⟨hyU, h⟩
    have hyK : iVF y := (map_iVF f y).mp hyU
    refine ⟨hyK, ?_⟩
    let x : NativeField.VF K := ⟨y, hyK⟩
    have hgx : g x = ⟨f y, hyU⟩ := rfl
    rw [← hgx, eval₂_intCast_map g] at h
    exact (map_eq_zero_iff g g.injective).mp h
  · rintro ⟨hyK, h⟩
    refine ⟨(map_iVF f y).mpr hyK, ?_⟩
    let x : NativeField.VF K := ⟨y, hyK⟩
    have hgx : g x = ⟨f y, (map_iVF f y).mpr hyK⟩ := rfl
    rw [← hgx, eval₂_intCast_map g, h, map_zero]

/-- `IsVFRoot` is preserved and reflected by any `L_RV`-isomorphism. -/
theorem isVFRoot_equiv_iff {K₁ K₂ : Type} [LRV.Structure K₁] [LRV.Structure K₂]
    (e : K₁ ≃[LRV] K₂) (P : Polynomial ℤ) (y : K₁) :
    IsVFRoot P (e y) ↔ IsVFRoot P y := by
  have hvf : K₁ ⊨ HenselianTheory.valuedField ↔ K₂ ⊨ HenselianTheory.valuedField :=
    e.toElementaryEmbedding.theory_model_iff HenselianTheory.valuedField
  constructor
  · intro h
    have h2 : K₂ ⊨ HenselianTheory.valuedField := h.1
    have h1 : K₁ ⊨ HenselianTheory.valuedField := hvf.mpr h2
    exact (isVFRoot_embedding_iff e.toEmbedding P y).mp h
  · intro h
    have h1 : K₁ ⊨ HenselianTheory.valuedField := h.1
    have h2 : K₂ ⊨ HenselianTheory.valuedField := hvf.mp h1
    exact (isVFRoot_embedding_iff e.toEmbedding P y).mpr h

/-- `IsVFRoot` transfers between a substructure and its ambient structure whenever both satisfy
`HenselianTheory.valuedField`. -/
theorem isVFRoot_substructure_iff {M : Type} [LRV.Structure M] (N : LRV.Substructure M)
    [N ⊨ HenselianTheory.valuedField] [M ⊨ HenselianTheory.valuedField]
    (P : Polynomial ℤ) (y : N) :
    IsVFRoot P (y : M) ↔ IsVFRoot P y :=
  isVFRoot_embedding_iff N.subtype P y

/-- In a concrete nontrivially valued field `VFRV v`, `IsVFRoot P (Sum.inl y)` holds iff
`P(y) = 0` in `F`. -/
theorem isVFRoot_vfrv_iff {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (hnt : ∃ x : F, x ≠ 0 ∧ v x < 1) (P : Polynomial ℤ) (y : F) :
    IsVFRoot P (Sum.inl y : VFRV v) ↔ P.eval₂ (Int.castRingHom F) y = 0 := by
  have : VFRV v ⊨ HenselianTheory.valuedField :=
    ACVFQE.Models.ConcreteValued.model_valuedField v hnt
  rw [isVFRoot_iff_native]
  let g : F →+* NativeField.VF (VFRV v) :=
    { toFun := fun x => ⟨Sum.inl x, ACVFQE.Models.ConcreteValued.vf_inl v x⟩
      map_zero' := Subtype.ext (ACVFQE.Models.ConcreteValued.vfZero_eq v).symm
      map_one' := Subtype.ext (ACVFQE.Models.ConcreteValued.vfOne_eq v).symm
      map_add' := fun a b => Subtype.ext (ACVFQE.Models.ConcreteValued.vfAdd_eq v a b).symm
      map_mul' := fun a b => Subtype.ext (ACVFQE.Models.ConcreteValued.vfMul_eq v a b).symm }
  constructor
  · rintro ⟨hy, h⟩
    have hgy : g y = ⟨Sum.inl y, hy⟩ := rfl
    rw [← hgy, eval₂_intCast_map g] at h
    exact (map_eq_zero_iff g g.injective).mp h
  · intro h
    refine ⟨ACVFQE.Models.ConcreteValued.vf_inl v y, ?_⟩
    have hgy : g y = ⟨Sum.inl y, ACVFQE.Models.ConcreteValued.vf_inl v y⟩ := rfl
    rw [← hgy, eval₂_intCast_map g, h, map_zero]

/-! ## The number-field source and common embedding -/

/-- The polynomial `P ∈ ℤ[X]` viewed over `ℚ`. -/
abbrev polyQ (P : Polynomial ℤ) : Polynomial ℚ :=
  P.map (Int.castRingHom ℚ)

/-- The number field `E = ℚ[X] / (P)` obtained by adjoining a root of `P` to `ℚ`. -/
abbrev RootField (P : Polynomial ℤ) : Type :=
  AdjoinRoot (polyQ P)

/-- `RootField P` is finite over `ℚ` whenever `P` is irreducible over `ℚ`. -/
theorem rootField_finite (P : Polynomial ℤ) (hP : Irreducible (polyQ P)) :
    Module.Finite ℚ (RootField P) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis hP.ne_zero).basis

/-- `RootField P` is algebraic over `ℚ` whenever `P` is irreducible over `ℚ`. -/
theorem rootField_isAlgebraic (P : Polynomial ℤ) (hP : Irreducible (polyQ P)) :
    Algebra.IsAlgebraic ℚ (RootField P) := by
  have := rootField_finite P hP
  infer_instance

private theorem eval₂_polyQ_eq_zero {K : Type*} [Field K] [CharZero K]
    (P : Polynomial ℤ) {y : K} (hy : P.eval₂ (Int.castRingHom K) y = 0) :
    (polyQ P).eval₂ (Algebra.ofId ℚ K) y = 0 := by
  rw [polyQ, Polynomial.eval₂_map]
  have hcomp : (Algebra.ofId ℚ K).toRingHom.comp (Int.castRingHom ℚ) = Int.castRingHom K :=
    RingHom.ext_int _ _
  change P.eval₂ ((Algebra.ofId ℚ K).toRingHom.comp (Int.castRingHom ℚ)) y = 0
  rw [hcomp]
  exact hy

/-- The common valued-field source for Lemma 6.1 (1): `VFRV (RatFunc.inftyValuation E)` with
`E = AdjoinRoot (P.map (Int.castRingHom ℚ))` embeds as an `L_RV`-structure into every model
`(M, ϖ)` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` carrying a `VF` root `y` of `P`, sending `X⁻¹` to `ϖ` and the
constant `AdjoinRoot.root _` to `y`. -/
theorem exists_ratFunc_embedding_root {M : Type} [LRV.Structure M] {ϖ y : M}
    (P : Polynomial ℤ) [hP : Fact (Irreducible (polyQ P))]
    (hM : ModelsTheory ϖ ACVFpt) (hy : IsVFRoot P y) :
    ∃ f : VFRV (RatFunc.inftyValuation (RootField P)) ↪[LRV] M,
      f (Sum.inl (RatFunc.X⁻¹)) = ϖ ∧
      f (Sum.inl (RatFunc.C (AdjoinRoot.root (polyQ P)))) = y := by
  obtain ⟨h00, _, _⟩ := (modelsTheory_ACVFpt_iff ϖ).mp hM
  have := model_acvf_of_model00 h00
  have := DiamondIntegral.Section6.vf_charZero_of_model00 h00
  have := rootField_isAlgebraic P hP.out
  obtain ⟨hyVF, hyeval⟩ := (isVFRoot_iff_vfType P y).mp hy
  let yVF : VFType (M := M) := ⟨y, hyVF⟩
  let ι : RootField P →ₐ[ℚ] VFType (M := M) :=
    AdjoinRoot.liftAlgHom (polyQ P) (Algebra.ofId ℚ (VFType (M := M)))
      yVF (eval₂_polyQ_eq_zero P hyeval)
  obtain ⟨f, hfϖ, hfC⟩ := exists_ratFunc_embedding_over (F := RootField P) hM ι.toRingHom
  refine ⟨f, hfϖ, ?_⟩
  rw [hfC (AdjoinRoot.root (polyQ P))]
  exact congrArg Subtype.val (AdjoinRoot.liftAlgHom_root (p := polyQ P)
    (Algebra.ofId ℚ (VFType (M := M))) yVF (eval₂_polyQ_eq_zero P hyeval))

/-! ## Lemma 6.1 (1): root-type transfer and completeness -/

/-- **Lemma 6.1 (1)**, bounded-formula form: for any two models `(K₁, ϖ₁)`, `(K₂, ϖ₂)` of
`ACVF ∪ {ϖ ∈ 𝔪 \ 0}` with `VF` roots `y₁`, `y₂` of `P`, the pairs `![ϖ₁, y₁]` and `![ϖ₂, y₂]`
satisfy the same `L_RV`-bounded formulas at every reindexing. -/
theorem realize_boundedFormula_iff_of_root {K₁ K₂ : Type}
    [LRV.Structure K₁] [LRV.Structure K₂] {ϖ₁ y₁ : K₁} {ϖ₂ y₂ : K₂}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (h₁ : ModelsTheory ϖ₁ ACVFpt) (h₂ : ModelsTheory ϖ₂ ACVFpt)
    (r₁ : IsVFRoot P y₁) (r₂ : IsVFRoot P y₂)
    {n : ℕ} (φ : LRV.BoundedFormula (Fin 2) n) (a : Fin n → Fin 2) :
    φ.Realize ![ϖ₁, y₁] (![ϖ₁, y₁] ∘ a) ↔ φ.Realize ![ϖ₂, y₂] (![ϖ₂, y₂] ∘ a) := by
  have : Fact (Irreducible (polyQ P)) := ⟨hP⟩
  obtain ⟨f₁, hf₁ϖ, hf₁y⟩ := exists_ratFunc_embedding_root P h₁ r₁
  obtain ⟨f₂, hf₂ϖ, hf₂y⟩ := exists_ratFunc_embedding_root P h₂ r₂
  obtain ⟨ψ, hψ, he⟩ := LocalAssembly.fullQE (Fin 2) n φ
  let s : Fin 2 → VFRV (RatFunc.inftyValuation (RootField P)) :=
    ![Sum.inl (RatFunc.X⁻¹), Sum.inl (RatFunc.C (AdjoinRoot.root (polyQ P)))]
  have hq {M : Type} [LRV.Structure M] {ϖ y : M} (h : ModelsTheory ϖ ACVFpt)
      (f : VFRV (RatFunc.inftyValuation (RootField P)) ↪[LRV] M)
      (hfϖ : f (Sum.inl (RatFunc.X⁻¹)) = ϖ)
      (hfy : f (Sum.inl (RatFunc.C (AdjoinRoot.root (polyQ P)))) = y) :
      φ.Realize ![ϖ, y] (![ϖ, y] ∘ a) ↔ ψ.Realize s (s ∘ a) := by
    have hfs : f ∘ s = ![ϖ, y] := by
      funext i
      fin_cases i <;> simp [s, hfϖ, hfy]
    rw [he M (canonicalACVF_of_ACVFpt h)]
    have hem := hψ.realize_embedding f (v := s) (xs := s ∘ a)
    rw [hfs, ← Function.comp_assoc, hfs] at hem
    exact hem
  exact (hq h₁ f₁ hf₁ϖ hf₁y).trans (hq h₂ f₂ hf₂ϖ hf₂y).symm

/-- **Lemma 6.1 (1)**, two-variable `L_RV`-form: any two models `(K₁, ϖ₁)`, `(K₂, ϖ₂)` of
`ACVF ∪ {ϖ ∈ 𝔪 \ 0}` with `VF` roots `y₁`, `y₂` of `P` satisfy the same `L_RV`-formulas at
`![ϖ, y]`. -/
theorem holds_lrv_iff_of_root {K₁ K₂ : Type} [LRV.Structure K₁] [LRV.Structure K₂]
    {ϖ₁ y₁ : K₁} {ϖ₂ y₂ : K₂}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (h₁ : ModelsTheory ϖ₁ ACVFpt) (h₂ : ModelsTheory ϖ₂ ACVFpt)
    (r₁ : IsVFRoot P y₁) (r₂ : IsVFRoot P y₂)
    (φ : LRV.Formula (Fin 2)) :
    φ.Realize ![ϖ₁, y₁] ↔ φ.Realize ![ϖ₂, y₂] := by
  simpa only [Formula.Realize, Unique.eq_default (![ϖ₁, y₁] ∘ Fin.elim0),
    Unique.eq_default (![ϖ₂, y₂] ∘ Fin.elim0)] using
    realize_boundedFormula_iff_of_root P hP h₁ h₂ r₁ r₂ φ Fin.elim0

private theorem realize_point_unary {M : Type} [LRV.Structure M] (ϖ y : M)
    (φ : LRVpt.Formula (Fin 1)) :
    (Formula.relabel
      (Sum.elim (fun _ : Unit => (0 : Fin 2)) (fun _ : Fin 1 => (1 : Fin 2)))
      (BoundedFormula.constantsVarsEquiv φ)).Realize ![ϖ, y] ↔
      Holds ϖ φ ![y] := by
  rw [Formula.realize_relabel]
  have h := BoundedFormula.realize_constantsVarsEquiv (M := Pointed M ϖ)
    (φ := φ) (v := ![y]) (xs := default)
  have hv : ![ϖ, y] ∘ Sum.elim (fun _ : Unit => (0 : Fin 2)) (fun _ : Fin 1 => (1 : Fin 2)) =
      Sum.elim (fun u : Unit => (LRV.con u : Pointed M ϖ)) ![y] := by
    funext u
    rcases u with u | i
    · rfl
    · fin_cases i
      rfl
  change (BoundedFormula.constantsVarsEquiv φ).Realize
    (![ϖ, y] ∘ Sum.elim (fun _ : Unit => (0 : Fin 2)) (fun _ : Fin 1 => (1 : Fin 2))) default ↔ _
  rw [hv]
  exact h

/-- **Lemma 6.1 (1)**, semantic form: for any two models `(K₁, ϖ₁)`, `(K₂, ϖ₂)` of
`ACVF ∪ {ϖ ∈ 𝔪 \ 0}` with `VF` roots `y₁`, `y₂` of `P`, every unary `L_RV(ϖ)`-formula has the
same truth value at `y₁` and `y₂`. -/
theorem holds_iff_of_root {K₁ K₂ : Type} [LRV.Structure K₁] [LRV.Structure K₂]
    {ϖ₁ y₁ : K₁} {ϖ₂ y₂ : K₂}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (h₁ : ModelsTheory ϖ₁ ACVFpt) (h₂ : ModelsTheory ϖ₂ ACVFpt)
    (r₁ : IsVFRoot P y₁) (r₂ : IsVFRoot P y₂)
    (φ : LRVpt.Formula (Fin 1)) :
    Holds ϖ₁ φ ![y₁] ↔ Holds ϖ₂ φ ![y₂] := by
  rw [← realize_point_unary ϖ₁ y₁ φ, ← realize_point_unary ϖ₂ y₂ φ]
  exact holds_lrv_iff_of_root P hP h₁ h₂ r₁ r₂ _

private theorem exists_model_ACVFpt :
    ∃ (M : Type) (_ : LRV.Structure M) (ϖ : M), ModelsTheory ϖ ACVFpt := by
  obtain ⟨M, sM, h00⟩ := ACVFQE.Models.exists_model_ACVF00
  have := model_acvf_of_model00 h00
  have hnorm := normalized_model00 h00
  let : LRV.Structure M := CanonicalStructure.normalize (M := M)
  have := model_acvf_of_model00 hnorm
  have := valuedField_of_acvf (M := M)
  obtain ⟨Γ, hΓ, v, hv⟩ := NativeValuation.exists_valuation_predV (M := M)
  let := hΓ
  obtain ⟨a, ha, hav⟩ := NativeValuation.nontrivial v hv
  have hcan := native_of_canonical (@CanonicalStructure.normalize_isCanonical M sM)
  have hpt := (models_point_iff_native v hv a.val).mpr ⟨a, rfl, ha, hav⟩
  exact ⟨M, inferInstance, a.val, (modelsTheory_ACVFpt_iff a.val).mpr ⟨hnorm, hcan, hpt⟩⟩

/-- Every polynomial `P ∈ ℤ[X]` irreducible over `ℚ` has a `VF` root in some model of
`ACVF ∪ {ϖ ∈ 𝔪 \ 0}`. -/
theorem exists_model_ACVFpt_root (P : Polynomial ℤ) (hP : Irreducible (polyQ P)) :
    ∃ (M : Type) (_ : LRV.Structure M) (ϖ y : M), ModelsTheory ϖ ACVFpt ∧ IsVFRoot P y := by
  obtain ⟨M, sM, ϖ, hm⟩ := exists_model_ACVFpt
  let : LRV.Structure M := sM
  obtain ⟨h00, _, _⟩ := (modelsTheory_ACVFpt_iff ϖ).mp hm
  have := model_acvf_of_model00 h00
  have : CharZero (VFType (M := M)) := DiamondIntegral.Section6.vf_charZero_of_model00 h00
  have : IsAlgClosed (VFType (M := M)) := VFAlgClosed.isAlgClosed_vfType
  let PM : Polynomial (VFType (M := M)) := (polyQ P).map (algebraMap ℚ (VFType (M := M)))
  have hdeg : PM.degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ (VFType (M := M))).injective]
    exact ne_of_gt (Polynomial.degree_pos_of_irreducible hP)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root PM hdeg
  have hroot : P.eval₂ (Int.castRingHom (VFType (M := M))) r = 0 := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, polyQ, Polynomial.eval₂_map] at hr
    have hcomp : (algebraMap ℚ (VFType (M := M))).comp (Int.castRingHom ℚ) =
        Int.castRingHom (VFType (M := M)) := RingHom.ext_int _ _
    rwa [hcomp] at hr
  exact ⟨M, sM, ϖ, r.val, hm, (isVFRoot_vfType_iff P r).mpr hroot⟩

/-! ### Theory-level completeness in `L_RV(ϖ, ϑ)` -/

/-- The language `L_RV(ϖ, ϑ)`: `L_RV(ϖ)` with one further constant symbol `ϑ`. -/
abbrev LRVptRoot : Language := LRVpt[[Unit]]

/-- The inclusion `L_RV(ϖ) → L_RV(ϖ, ϑ)`. -/
abbrev inclRoot : LRVpt →ᴸ LRVptRoot := LRVpt.lhomWithConstants Unit

/-- The type `M` with two named constants `ϖ` (for `LRVpt`) and `y` (for `LRVptRoot`). -/
def Rooted (M : Type) (_ϖ _y : M) : Type := M

namespace Rooted

variable {M : Type} (ϖ y : M)

instance instLRVptStructure [LRV.Structure M] : LRVpt.Structure (Rooted M ϖ y) :=
  inferInstanceAs (LRVpt.Structure (Pointed M ϖ))

instance instConstantsStructure : (constantsOn Unit).Structure (Rooted M ϖ y) :=
  constantsOn.structure fun _ => y

/-- The identity map from `M` to `Rooted M ϖ y`. -/
def mk (x : M) : Rooted M ϖ y := x

end Rooted

private theorem rooted_reduct_structure (M : Type) [s : LRVptRoot.Structure M] :
    let s₀ := (inclRoot.comp incl).reduct M
    let ϖ : M := @Structure.funMap LRVptRoot M s 0 (Sum.inl (LRV.con ())) Fin.elim0
    let y : M := @Structure.funMap LRVptRoot M s 0 (LRVpt.con ()) Fin.elim0
    @Language.sumStructure LRVpt (constantsOn Unit) (Rooted M ϖ y)
      (@Rooted.instLRVptStructure M ϖ y s₀) (Rooted.instConstantsStructure ϖ y) = s := by
  apply Structure.ext
  · funext n f x
    rcases f with (f | f) | f
    · rfl
    · cases n with
      | zero =>
        cases f
        exact congrArg (@Structure.funMap LRVptRoot M s 0 (Sum.inl (LRV.con ())))
          (Subsingleton.elim Fin.elim0 x)
      | succ n => exact isEmptyElim f
    · cases n with
      | zero =>
        cases f
        exact congrArg (@Structure.funMap LRVptRoot M s 0 (LRVpt.con ()))
          (Subsingleton.elim Fin.elim0 x)
      | succ n => exact isEmptyElim f
  · funext n r x
    rcases r with (r | r) | r
    · rfl
    · exact isEmptyElim r
    · exact isEmptyElim r

private theorem models_rooted_reduct {M : Type} [s : LRVptRoot.Structure M]
    (σ : LRVptRoot.Sentence) :
    let s₀ := (inclRoot.comp incl).reduct M
    let ϖ : M := @Structure.funMap LRVptRoot M s 0 (Sum.inl (LRV.con ())) Fin.elim0
    let y : M := @Structure.funMap LRVptRoot M s 0 (LRVpt.con ()) Fin.elim0
    @Sentence.Realize LRVptRoot (Rooted M ϖ y)
      (@Language.sumStructure LRVpt (constantsOn Unit) (Rooted M ϖ y)
        (@Rooted.instLRVptStructure M ϖ y s₀) (Rooted.instConstantsStructure ϖ y)) σ ↔
      M ⊨ σ :=
  Iff.of_eq (congrArg (fun str => @Sentence.Realize LRVptRoot M str σ) (rooted_reduct_structure M))

private theorem realize_root_sentence {M : Type} [LRV.Structure M] (ϖ y : M)
    (σ : LRVptRoot.Sentence) :
    Holds ϖ (Formula.relabel
      (fun _ : Unit ⊕ Empty => (0 : Fin 1)) (BoundedFormula.constantsVarsEquiv σ)) ![y] ↔
      Rooted M ϖ y ⊨ σ := by
  change (Formula.relabel
    (fun _ : Unit ⊕ Empty => (0 : Fin 1))
    (BoundedFormula.constantsVarsEquiv σ)).Realize (M := Pointed M ϖ) ![y] ↔ _
  rw [Formula.realize_relabel]
  have h := BoundedFormula.realize_constantsVarsEquiv (M := Rooted M ϖ y)
    (φ := σ) (v := default) (xs := default)
  have hv : (![Rooted.mk ϖ y y] ∘ fun _ : Unit ⊕ Empty => (0 : Fin 1)) =
      Sum.elim (fun u : Unit => (LRVpt.con u : Rooted M ϖ y)) (default : Empty → Rooted M ϖ y) := by
    funext u
    rcases u with u | u
    · rfl
    · exact u.elim
  change (BoundedFormula.constantsVarsEquiv σ).Realize (M := Rooted M ϖ y)
    (![Rooted.mk ϖ y y] ∘ fun _ : Unit ⊕ Empty => (0 : Fin 1)) default ↔ _
  rw [hv]
  exact h

private theorem rooted_models_onTheory_iff {M : Type} [LRV.Structure M] (ϖ y : M)
    (T : LRVpt.Theory) :
    Rooted M ϖ y ⊨ inclRoot.onTheory T ↔ ModelsTheory ϖ T :=
  LHom.onTheory_model (M := Rooted M ϖ y) inclRoot T

/-- **Lemma 6.1 (1)**, theory-level completeness: any `L_RV(ϖ, ϑ)`-theory extending `ACVFpt` by
a sentence `ρ` that characterizes `VF` roots of `P` in models of `ACVFpt` is complete. -/
theorem isComplete_of_rootAxiom (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (ρ : LRVptRoot.Sentence)
    (hρ : ∀ {M : Type} [LRV.Structure M] {ϖ y : M}, ModelsTheory ϖ ACVFpt →
      (Rooted M ϖ y ⊨ ρ ↔ IsVFRoot P y)) :
    (inclRoot.onTheory ACVFpt ∪ {ρ}).IsComplete := by
  let T : LRVptRoot.Theory := inclRoot.onTheory ACVFpt ∪ {ρ}
  apply Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
  refine ⟨?_, fun M N => elementarilyEquivalent_iff.mpr fun σ => ?_⟩
  · obtain ⟨M, sM, ϖ, y, hm, hy⟩ := exists_model_ACVFpt_root P hP
    let : LRV.Structure M := sM
    have hT : Rooted M ϖ y ⊨ T :=
      Theory.Model.union ((rooted_models_onTheory_iff ϖ y ACVFpt).mpr hm)
        (Theory.model_singleton_iff.mpr ((hρ hm).mpr hy))
    have : Nonempty (Rooted M ϖ y) := ⟨ϖ⟩
    exact ⟨Theory.ModelType.of T (Rooted M ϖ y)⟩
  · have extract (A : T.ModelType) :
        let s₀ := (inclRoot.comp incl).reduct A
        let ϖ : A := @Structure.funMap LRVptRoot A inferInstance 0 (Sum.inl (LRV.con ())) Fin.elim0
        let y : A := @Structure.funMap LRVptRoot A inferInstance 0 (LRVpt.con ()) Fin.elim0
        @ModelsTheory A s₀ ϖ ACVFpt ∧ @IsVFRoot A s₀ P y := by
      let s₀ := (inclRoot.comp incl).reduct A
      let ϖ : A := @Structure.funMap LRVptRoot A inferInstance 0 (Sum.inl (LRV.con ())) Fin.elim0
      let y : A := @Structure.funMap LRVptRoot A inferInstance 0 (LRVpt.con ()) Fin.elim0
      let : LRV.Structure A := s₀
      have hAT : Rooted A ϖ y ⊨ T :=
        ⟨fun τ hτ => (models_rooted_reduct τ).mpr (Theory.realize_sentence_of_mem T hτ)⟩
      obtain ⟨hA1, hA2⟩ := Theory.model_union_iff.mp hAT
      have hACVF : ModelsTheory ϖ ACVFpt := (rooted_models_onTheory_iff ϖ y ACVFpt).mp hA1
      have hroot : IsVFRoot P y := (hρ hACVF).mp (Theory.model_singleton_iff.mp hA2)
      exact ⟨hACVF, hroot⟩
    let sM₀ := (inclRoot.comp incl).reduct M
    let sN₀ := (inclRoot.comp incl).reduct N
    let ϖM : M := @Structure.funMap LRVptRoot M inferInstance 0 (Sum.inl (LRV.con ())) Fin.elim0
    let yM : M := @Structure.funMap LRVptRoot M inferInstance 0 (LRVpt.con ()) Fin.elim0
    let ϖN : N := @Structure.funMap LRVptRoot N inferInstance 0 (Sum.inl (LRV.con ())) Fin.elim0
    let yN : N := @Structure.funMap LRVptRoot N inferInstance 0 (LRVpt.con ()) Fin.elim0
    obtain ⟨hM, rM⟩ := extract M
    obtain ⟨hN, rN⟩ := extract N
    let φ : LRVpt.Formula (Fin 1) :=
      Formula.relabel (fun _ : Unit ⊕ Empty => (0 : Fin 1)) (BoundedFormula.constantsVarsEquiv σ)
    have hiff := @holds_iff_of_root M N sM₀ sN₀ ϖM yM ϖN yN P hP hM hN rM rN φ
    have hMσ : @Holds M sM₀ ϖM (Fin 1) φ ![yM] ↔ M ⊨ σ :=
      (@realize_root_sentence M sM₀ ϖM yM σ).trans (models_rooted_reduct σ)
    have hNσ : @Holds N sN₀ ϖN (Fin 1) φ ![yN] ↔ N ⊨ σ :=
      (@realize_root_sentence N sN₀ ϖN yN σ).trans (models_rooted_reduct σ)
    exact hMσ.symm.trans (hiff.trans hNσ)

/-! ## Lemma 6.1 (2): conjugacy of roots -/

/-- In a model `(M, ϖ)` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`, any two `VF` roots `θ`, `y` of `P` determine
a partial elementary map `![ϖ, θ] ↦ ![ϖ, y]`. -/
theorem partialElementary_of_root {M : Type} [LRV.Structure M] {ϖ θ y : M}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (hM : ModelsTheory ϖ ACVFpt) (r₁ : IsVFRoot P θ) (r₂ : IsVFRoot P y) :
    PartialElementary ![ϖ, θ] ![ϖ, y] :=
  fun φ a => realize_boundedFormula_iff_of_root P hP hM hM r₁ r₂ φ a

/-- **Lemma 6.1 (2).** In a strongly `κ`-homogeneous (`ℵ₀ < κ`) model `(M, ϖ)` of
`ACVF ∪ {ϖ ∈ 𝔪 \ 0}`, every `VF` root `y` of `P` is the image of any given `VF` root `θ` under
an `L_RV`-automorphism of `M` fixing `ϖ`. -/
theorem root_conjugate {M : Type} [LRV.Structure M] {ϖ θ y : M} {κ : Cardinal}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (hM : ModelsTheory ϖ ACVFpt) (hκ : Cardinal.aleph0 < κ)
    (hom : StronglyHomogeneous M κ)
    (r₁ : IsVFRoot P θ) (r₂ : IsVFRoot P y) :
    ∃ e : M ≃[LRV] M, e ϖ = ϖ ∧ e θ = y := by
  have hcard : Cardinal.mk (Fin 2) < κ :=
    (Cardinal.lt_aleph0_of_finite (Fin 2)).trans hκ
  obtain ⟨e, he⟩ := hom (Fin 2) ![ϖ, θ] ![ϖ, y] hcard
    (partialElementary_of_root P hP hM r₁ r₂)
  exact ⟨e, he 0, he 1⟩

/-! ## Lemma 6.1 (1), second half: henselian embeddings and realizations with a root -/

/-- **Lemma 6.1 (1)**, second assertion: every model `(𝕄, ϖ)` of `HEN₀` with a `VF` root `y` of
`P` is isomorphic, as an `L_RV(ϖ)`-structure, to a henselian substructure of a model of
`ACVF ∪ {ϖ ∈ 𝔪 \ 0}`, with `y` sent to a `VF` root of `P`. -/
theorem exists_henselian_embedding_root {K : Type} [LRV.Structure K] (ϖ y : K)
    (P : Polynomial ℤ) (hK : ModelsTheory ϖ HEN0) (hy : IsVFRoot P y) :
    ∃ (U : Type) (_ : LRV.Structure U) (_ : U ⊨ Axioms.ACVF) (ϖU : U),
      ModelsTheory ϖU ACVFpt ∧ ∃ e : K ↪[LRV] U, e ϖ = ϖU ∧ IsVFRoot P (e y) ∧
        Section3.IsHenselian e.toHom.range := by
  obtain ⟨U, sU, hU, ϖU, hptU, e, heϖ, hhens⟩ := exists_henselian_embedding ϖ hK
  have : K ⊨ HenselianTheory.valuedField := hy.1
  have : U ⊨ HenselianTheory.valuedField := valuedField_of_acvf (M := U)
  exact ⟨U, sU, hU, ϖU, hptU, e, heϖ, (isVFRoot_embedding_iff e P y).mpr hy, hhens⟩

/-- **Ambient replacement with a root** (Lemma 6.1 (1), second half): every model `(𝕄, ϖ)` of
`HEN₀` with a `VF` root `y` of `P` is isomorphic, by an `L_RV`-isomorphism sending `ϖ` to
`R.basePt` and `y` to a root of `P` (both in `R.base` and in the ambient model `R.M`), to the
henselian base `R.base` of a henselian realization `R`. -/
theorem exists_henRealization_root {K : Type} [LRV.Structure K] (ϖ y : K)
    (P : Polynomial ℤ) (hK : ModelsTheory ϖ HEN0) (hy : IsVFRoot P y) :
    ∃ (R : HenRealization) (e : K ≃[LRV] R.base),
      e ϖ = R.basePt ∧ IsVFRoot P (e y) ∧ IsVFRoot P (e y).val := by
  obtain ⟨R, e, heϖ⟩ := exists_henRealization ϖ hK
  have hyBase : IsVFRoot P (e y) := (isVFRoot_equiv_iff e P y).mpr hy
  have : R.base ⊨ HenselianTheory.valuedField := hyBase.1
  have : R.M ⊨ HenselianTheory.valuedField := valuedField_of_acvf (M := R.M)
  have hyAmb : IsVFRoot P (e y).val := (isVFRoot_substructure_iff R.S.base P (e y)).mpr hyBase
  exact ⟨R, e, heϖ, hyBase, hyAmb⟩

/-- **Ambient replacement with a root and `dcl(ϖ, y) ≤ 𝕄`**: as in `exists_henRealization_root`,
additionally recording `dcl({R.ϖ, (e y).val}) ≤ R.S.base` (`𝕊_{E,ϖ} ≤ 𝕄`). -/
theorem exists_henRealization_root_with_dcl {K : Type} [LRV.Structure K] (ϖ y : K)
    (P : Polynomial ℤ) (hK : ModelsTheory ϖ HEN0) (hy : IsVFRoot P y) :
    ∃ (R : HenRealization) (e : K ≃[LRV] R.base),
      e ϖ = R.basePt ∧ IsVFRoot P (e y) ∧ IsVFRoot P (e y).val ∧
        definableClosureSubstructure R.hc {R.ϖ, (e y).val} ≤ R.S.base := by
  obtain ⟨R, e, heϖ, hyBase, hyAmb⟩ := exists_henRealization_root ϖ y P hK hy
  refine ⟨R, e, heϖ, hyBase, hyAmb, ?_⟩
  exact (definableClosure_mono (Set.pair_subset R.mem (e y).property)).trans
    (R.hens.definableClosure_subset R.hc R.S.model00)

end SpecializingHK.PaperI.Section6
