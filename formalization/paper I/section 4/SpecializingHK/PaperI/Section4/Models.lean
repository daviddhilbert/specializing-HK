import SpecializingHK.PaperI.Section4.Theory
import FubiniTheorems.Comparison.PuiseuxModels.PuiseuxMonsterAmbient
import Section6.NativeEnvelopeConstruction
import «section 6».SpecialCovariant
import Mathlib.FieldTheory.RatFunc.Valuation

/-!
# Paper I, Lemma 4.1 and the replacement of the ambient model

* `acvfpt_isComplete` (**Lemma 4.1 (1)**): `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` is complete (`ACVF` is `ACVF(0,0)`,
  with the canonical normalization of the tagged encoding); `models_iff_of_ACVFpt` is its semantic
  form.
* `exists_henselian_embedding` (**Lemma 4.1 (2)**): every model of `HEN₀` is isomorphic, as an
  `L_RV(ϖ)`-structure, to a henselian substructure of a model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`.
* `HenRealization`: a model `𝕄` of `HEN₀` in the position the paper assumes after Lemma 4.1
  ("we may and do assume `𝕊_ϖ ⊆ 𝕄 ⊆ 𝕌`, replacing `𝕌` by another sufficiently saturated model"):
  a henselian substructure `𝕄 = S.base` containing `ϖ` of a saturated, strongly homogeneous
  canonical model `M` of `ACVF(0,0)`, small enough to be the base of a Section 2 `PaperBase`,
  together with the data of the measured categories over `𝕄` (`CharZero`, a compatible Mathlib
  valuation).
* `exists_henRealization` (blueprint node setup-replace-U): every model of `HEN₀` is isomorphic to
  `R.base` for some `R : HenRealization`. It uses the standard existence of saturated, strongly
  homogeneous elementary extensions, proved in fubini-theorems
  (`DiamondIntegral.Section5.MonsterModels.exists_saturated_homogeneous_extension`, from Mathlib
  alone; its `IsSat`/`IsSH` are special-transformations' `Saturated`/`StronglyHomogeneous`).
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open Classical
open scoped nonZeroDivisors
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecialTransformations.Section6

private theorem pointed_map_fun {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (f : K ↪[LRV] U) (ϖ : K) {n : ℕ} (s : LRVpt.Functions n) (x : Fin n → K) :
    f (Structure.funMap (L := LRVpt) (M := Pointed K ϖ) s x) =
      Structure.funMap (L := LRVpt) (M := Pointed U (f ϖ)) s (f ∘ x) := by
  rcases s with s | s
  · exact f.map_fun s x
  · cases n with
    | zero => rfl
    | succ n => exact isEmptyElim s

private theorem pointed_map_rel {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (f : K ↪[LRV] U) (ϖ : K) {n : ℕ} (r : LRVpt.Relations n) (x : Fin n → K) :
    Structure.RelMap (L := LRVpt) (M := Pointed U (f ϖ)) r (f ∘ x) ↔
      Structure.RelMap (L := LRVpt) (M := Pointed K ϖ) r x := by
  rcases r with r | r
  · exact f.map_rel r x
  · exact isEmptyElim r

private def pointedEmbedding {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (f : K ↪[LRV] U) (ϖ : K) : Pointed K ϖ ↪[LRVpt] Pointed U (f ϖ) where
  toFun := f
  inj' := f.injective
  map_fun' := pointed_map_fun f ϖ
  map_rel' := pointed_map_rel f ϖ

private theorem models_qf_embedding {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (f : K ↪[LRV] U) (ϖ : K) {σ : LRVpt.Sentence} (hσ : σ.IsQF) :
    Models (f ϖ) σ ↔ Models ϖ σ := by
  simpa only [Models, Sentence.Realize, Formula.Realize, Unique.eq_default] using
    hσ.realize_embedding (pointedEmbedding f ϖ)
      (v := (default : Empty → Pointed K ϖ)) (xs := (default : Fin 0 → Pointed K ϖ))

/-! ## Lemma 4.1 (2) -/

/-- Every model of `ACVF(0,0)` is a model of `ACVF`. -/
theorem model_acvf_of_model00 {M : Type} [LRV.Structure M]
    (h : M ⊨ Axioms.ACVF00) : M ⊨ Axioms.ACVF :=
  h.mono (fun _ hσ => Or.inl (Or.inl hσ))

/-- The first-order canonical normalization `HenselianTheory.canonicalNative` implies
`CanonicalStructure.IsCanonical`. -/
theorem canonical_of_native {M : Type} [LRV.Structure M]
    (h : M ⊨ HenselianTheory.canonicalNative) : CanonicalStructure.IsCanonical (M := M) := by
  constructor
  · intro n f
    exact (CanonicalTheory.functionAxiom_realize f).mp
      (h.realize_of_mem _ (Or.inl ⟨n, f, rfl⟩))
  · intro x hx hr
    have hsort := h.realize_of_mem _ (Or.inr ⟨2, Rel.rvLe, rfl⟩)
    simp only [HenselianTheory.nativeRelationSort, Sentence.Realize,
      BoundedFormula.realize_alls, BoundedFormula.realize_imp, sortedHyps_realize] at hsort
    exact hx (hsort x hr)

/-- In a model of `ACVF`, `CanonicalStructure.IsCanonical` implies `HenselianTheory.canonicalNative`. -/
theorem native_of_canonical {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) : M ⊨ HenselianTheory.canonicalNative := by
  constructor
  rintro σ (⟨n, f, rfl⟩ | ⟨n, r, rfl⟩)
  · exact (CanonicalTheory.functionAxiom_realize f).mpr (hc.1 f)
  · simp only [HenselianTheory.nativeRelationSort, Sentence.Realize,
      BoundedFormula.realize_alls, BoundedFormula.realize_imp, sortedHyps_realize]
    intro x hx
    change Structure.RelMap (L := LRV) r x at hx
    have tuple_one (z : Fin 1 → M) : z = ![z 0] := by
      funext i
      fin_cases i
      rfl
    cases r with
    | memVF =>
      intro i
      fin_cases i
      change iVF (x 0)
      rw [tuple_one x] at hx
      exact hx
    | memRV =>
      intro i
      fin_cases i
      change iRV (x 0)
      rw [tuple_one x] at hx
      exact hx
    | memUnits =>
      intro i
      fin_cases i
      change iRV (x 0)
      rw [tuple_one x] at hx
      exact iRV_of_inK hM (Or.inl (show iUnits (x 0) from hx))
    | rvLe =>
      by_contra hs
      exact hc.2 x hs hx

/-- An `L_RV`-embedding preserves and reflects membership in the `VF` sort. -/
theorem map_iVF {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (f : K ↪[LRV] U) (x : K) : iVF (f x) ↔ iVF x := by
  have h : f ∘ ![x] = ![f x] := by
    funext i
    fin_cases i
    rfl
  simpa only [iVF, h] using f.map_rel Rel.memVF ![x]

private theorem map_iRV {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (f : K ↪[LRV] U) (x : K) : iRV (f x) ↔ iRV x := by
  have h : f ∘ ![x] = ![f x] := by
    funext i
    fin_cases i
    rfl
  simpa only [iRV, h] using f.map_rel Rel.memRV ![x]

private theorem map_iRv {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (f : K ↪[LRV] U) (x : K) : f (iRv x) = iRv (f x) := by
  have h : f ∘ ![x] = ![f x] := by
    funext i
    fin_cases i
    rfl
  simpa only [iRv, h] using f.map_fun Fn.rvMap ![x]

private theorem map_iLe {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (f : K ↪[LRV] U) (x y : K) : iLe (f x) (f y) ↔ iLe x y := by
  have h : f ∘ ![x, y] = ![f x, f y] := by
    funext i
    fin_cases i <;> rfl
  simpa only [iLe, h] using f.map_rel Rel.rvLe ![x, y]

/-- The ring homomorphism on the native `VF` sorts induced by an `L_RV`-embedding between models
of `HenselianTheory.valuedField`. -/
def nativeVFHom {K U : Type} [LRV.Structure K] [LRV.Structure U]
    [K ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField]
    [U ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField]
    (f : K ↪[LRV] U) : NativeField.VF K →+* NativeField.VF U where
  toFun x := ⟨f x.val, (map_iVF f x.val).mpr x.property⟩
  map_zero' := by
    apply Subtype.ext
    change f iVFZero = iVFZero
    simpa only [iVFZero, show f ∘ (Fin.elim0 : Fin 0 → K) = Fin.elim0 from
      Subsingleton.elim _ _] using f.map_fun Fn.vfZero Fin.elim0
  map_one' := by
    apply Subtype.ext
    change f iVFOne = iVFOne
    simpa only [iVFOne, show f ∘ (Fin.elim0 : Fin 0 → K) = Fin.elim0 from
      Subsingleton.elim _ _] using f.map_fun Fn.vfOne Fin.elim0
  map_add' x y := by
    apply Subtype.ext
    change f (iVFAdd x.val y.val) = iVFAdd (f x.val) (f y.val)
    have h : f ∘ ![x.val, y.val] = ![f x.val, f y.val] := by
      funext i
      fin_cases i <;> rfl
    simpa only [iVFAdd, h] using f.map_fun Fn.vfAdd ![x.val, y.val]
  map_mul' x y := by
    apply Subtype.ext
    change f (iVFMul x.val y.val) = iVFMul (f x.val) (f y.val)
    have h : f ∘ ![x.val, y.val] = ![f x.val, f y.val] := by
      funext i
      fin_cases i <;> rfl
    simpa only [iVFMul, h] using f.map_fun Fn.vfMul ![x.val, y.val]

/-- The ring homomorphism from the native `VF` field of `K` into `VFType (M := U)` induced by
an `L_RV`-embedding `f : K ↪[LRV] U`. -/
def nativeVFMap {K U : Type} [LRV.Structure K] [LRV.Structure U]
    [K ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField] [U ⊨ Axioms.ACVF]
    (f : K ↪[LRV] U) : NativeField.VF K →+* VFType (M := U) where
  toFun x := ⟨f x.val, (map_iVF f x.val).mpr x.property⟩
  map_zero' := by
    apply Subtype.ext
    change f iVFZero = iVFZero
    simpa only [iVFZero, show f ∘ (Fin.elim0 : Fin 0 → K) = Fin.elim0 from
      Subsingleton.elim _ _] using f.map_fun Fn.vfZero Fin.elim0
  map_one' := by
    apply Subtype.ext
    change f iVFOne = iVFOne
    simpa only [iVFOne, show f ∘ (Fin.elim0 : Fin 0 → K) = Fin.elim0 from
      Subsingleton.elim _ _] using f.map_fun Fn.vfOne Fin.elim0
  map_add' x y := by
    apply Subtype.ext
    change f (iVFAdd x.val y.val) = iVFAdd (f x.val) (f y.val)
    have h : f ∘ ![x.val, y.val] = ![f x.val, f y.val] := by
      funext i
      fin_cases i <;> rfl
    simpa only [iVFAdd, h] using f.map_fun Fn.vfAdd ![x.val, y.val]
  map_mul' x y := by
    apply Subtype.ext
    change f (iVFMul x.val y.val) = iVFMul (f x.val) (f y.val)
    have h : f ∘ ![x.val, y.val] = ![f x.val, f y.val] := by
      funext i
      fin_cases i <;> rfl
    simpa only [iVFMul, h] using f.map_fun Fn.vfMul ![x.val, y.val]

/-- The ring isomorphism identifying `NativeField.VF M` and `VFType (M := M)` on underlying
elements in a model of `ACVF`. -/
def nativeVFEquiv (M : Type) [LRV.Structure M]
    [M ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField] [M ⊨ Axioms.ACVF] :
    NativeField.VF M ≃+* VFType (M := M) :=
  RingEquiv.ofBijective (nativeVFMap (Embedding.refl LRV M))
    ⟨(nativeVFMap (Embedding.refl LRV M)).injective,
      fun x => ⟨⟨x.val, x.property⟩, Subtype.ext rfl⟩⟩

theorem nativeVFEquiv_val {M : Type} [LRV.Structure M]
    [M ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField] [M ⊨ Axioms.ACVF]
    (x : NativeField.VF M) : (nativeVFEquiv M x).val = x.val := rfl

theorem nativeVFEquiv_symm_val {M : Type} [LRV.Structure M]
    [M ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField] [M ⊨ Axioms.ACVF]
    (x : VFType (M := M)) : ((nativeVFEquiv M).symm x).val = x.val := by
  have h : (nativeVFEquiv M).symm x = ⟨x.val, x.property⟩ :=
    (nativeVFEquiv M).injective (by
      rw [RingEquiv.apply_symm_apply]
      exact Subtype.ext rfl)
  exact congrArg Subtype.val h

private theorem isHenselian_range {K U : Type} [LRV.Structure K] [LRV.Structure U]
    [U ⊨ Axioms.ACVF] (hK : K ⊨ HenselianTheory.canonicalHen00) (f : K ↪[LRV] U) :
    Section3.IsHenselian f.toHom.range := by
  have h00 : K ⊨ SpecialTransformations.Section6.HenselianTheory.hen00 :=
    hK.mono Set.subset_union_left
  have := NativeValuation.valuedField_of_hen00 h00
  obtain ⟨Γ, hΓ, v, hv⟩ := NativeValuation.exists_valuation_predV (M := K)
  let := hΓ
  let F := nativeVFMap f
  have hF (x : VFType (M := U)) : x ∈ F.fieldRange ↔ x.val ∈ f.toHom.range := by
    rw [RingHom.mem_fieldRange]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.val, rfl⟩
    · rintro ⟨a, ha⟩
      exact ⟨⟨a, (map_iVF f a).mp (ha.symm ▸ x.property)⟩, Subtype.ext ha⟩
  have hf : Section3.IsVFField f.toHom.range := fun x hx =>
    (hF _).mp (F.fieldRange.inv_mem ((hF x).mpr hx))
  let j := F.codRestrict (Section3.vfSubfield f.toHom.range hf)
    (fun x => (Section3.mem_vfSubfield hf _).mpr ((hF _).mp ⟨x, rfl⟩))
  let e := RingEquiv.ofBijective j ⟨j.injective, fun y => by
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp ((hF y.val).mpr y.property)
    exact ⟨x, Subtype.ext hx⟩⟩
  have he (x : NativeField.VF K) : (e x).val = F x := rfl
  let w := Section3.ambientValuation (M := U)
  have hord (x y : NativeField.VF K) : w (F x) ≤ w (F y) ↔ v x ≤ v y := by
    rw [← Values.presentation_compatible, ← hv]
    change iLe (iRv (f y.val)) (iRv (f x.val)) ↔ iLe (iRv y.val) (iRv x.val)
    rw [← map_iRv, ← map_iRv, map_iLe]
  have := NativeValuation.henselian v hv h00
  refine ⟨?_, hf, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩ ht
    obtain ⟨a, ha⟩ := NativeRV.encodedRv_surjective ⟨t, (map_iRV f t).mp ht⟩
    exact ⟨f a.val, ⟨a.val, rfl⟩, (map_iVF f a.val).mpr a.property,
      (map_iRv f a.val).symm.trans (congrArg (fun z => f z.val) ha)⟩
  · apply SpecialTransformations.Section6.HenselianTheory.henselian_of_compatible_equiv v _ e
    intro x y
    change w (e x).val ≤ w (e y).val ↔ _
    rw [he, he, hord]
  · obtain ⟨x, hx, hxv⟩ := NativeValuation.nontrivial v hv
    refine ⟨F x, (hF _).mp ⟨x, rfl⟩, (map_ne_zero F).mpr hx, ne_of_lt ?_⟩
    have h := (hord 1 x).not
    have h1 : w (F (1 : NativeField.VF K)) = 1 := (w.comap F).map_one
    have hx' : ¬ v (1 : NativeField.VF K) ≤ v x :=
      not_le.mpr (v.map_one.symm ▸ hxv)
    simpa only [h1, not_le] using h.mpr hx'

/-- **Lemma 4.1 (2).** Every model `𝕄` of `HEN₀` is isomorphic, as an `L_RV(ϖ)`-structure, to a
henselian substructure of a model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`: there are a model `(U, ϖ_U)` and an
`L_RV`-embedding `e : 𝕄 → U` with `e(ϖ) = ϖ_U` whose image is a henselian substructure
(Definition 3.1). -/
theorem exists_henselian_embedding {K : Type} [LRV.Structure K] (ϖ : K)
    (hK : ModelsTheory ϖ HEN0) :
    ∃ (U : Type) (_ : LRV.Structure U) (_ : U ⊨ Axioms.ACVF) (ϖU : U),
      ModelsTheory ϖU ACVFpt ∧ ∃ e : K ↪[LRV] U, e ϖ = ϖU ∧
        Section3.IsHenselian e.toHom.range := by
  obtain ⟨hhen, hpoint⟩ := (modelsTheory_HEN0_iff ϖ).mp hK
  obtain ⟨h00, hc, f, _⟩ := UniformNormalizedElimination.nativeEnvelope hhen
  exact ⟨_, inferInstance, inferInstance, f ϖ,
    (modelsTheory_ACVFpt_iff _).mpr
      ⟨h00, native_of_canonical hc, (models_qf_embedding f ϖ pointAxiom_isQF).mpr hpoint⟩,
    f, rfl, isHenselian_range hhen f⟩

/-! ## Realizations of models of `HEN₀` -/

/-- A model `𝕄` of `HEN₀` placed as in the paper: `𝕄 = S.base` is a henselian substructure,
containing the point `ϖ ∈ 𝔪 \ 0`, of a canonical model `M` of `ACVF(0,0)` that is `κ`-saturated and
strongly `κ`-homogeneous with `|𝕄| < κ` (a Section 2 `PaperBase`), with the data under which the
measured categories over `𝕄` are formed (`CharZero (VF M)` and a Mathlib valuation on `VF M`
compatible with the language). -/
structure HenRealization where
  /-- the ambient model `𝕌` -/
  M : Type
  [str : LRV.Structure M]
  [acvf : M ⊨ Axioms.ACVF]
  hc : CanonicalStructure.IsCanonical (M := M)
  /-- the base `𝕄` with the saturation data of `𝕌` -/
  S : PaperBase M
  hens : Section3.IsHenselian S.base
  /-- the point `ϖ` -/
  ϖ : M
  mem : ϖ ∈ S.base
  point : Models ϖ pointAxiom
  [charZero : CharZero (DiamondIntegral.Section2.VF M)]
  /-- the value group of the compatible valuation -/
  G : Type
  [lin : LinearOrderedCommGroupWithZero G]
  [valued : Valued (DiamondIntegral.Section2.VF M) G]
  hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y

attribute [instance] HenRealization.str HenRealization.acvf HenRealization.charZero
  HenRealization.lin HenRealization.valued

namespace HenRealization

variable (R : HenRealization)

/-- `𝕄 = S.base` as an `L_RV`-structure (the induced structure of the substructure). -/
abbrev base : Type := R.S.base

/-- The point `ϖ` of `𝕄`. -/
def basePt : R.base := ⟨R.ϖ, R.mem⟩

/-- `dcl(ϖ) ⊆ 𝕄` in the ambient model of a henselian realization (`𝕊_ϖ ⊆ 𝕄`). -/
theorem dcl_point_subset : definableClosure ({R.ϖ} : Set R.M) ⊆ (R.S.base : Set R.M) :=
  (definableClosure_mono (Set.singleton_subset_iff.mpr R.mem)).trans
    (R.hens.definableClosure_subset R.hc R.S.model00)

/-- `𝕊_ϖ = dcl(ϖ) ≤ 𝕄` as `L_RV`-substructures of the ambient model. -/
theorem dcl_point_le : definableClosureSubstructure R.hc {R.ϖ} ≤ R.S.base :=
  R.dcl_point_subset

end HenRealization

/-! ## The replacement of the ambient model -/

/-- **Ambient replacement** (blueprint setup-replace-U): every model of `HEN₀` is isomorphic, as an
`L_RV(ϖ)`-structure, to the base `𝕄 = S.base` of a henselian realization. -/
theorem exists_henRealization {K : Type}
    [LRV.Structure K] (ϖ : K) (hK : ModelsTheory ϖ HEN0) :
    ∃ (R : HenRealization) (e : K ≃[LRV] R.base), e ϖ = R.basePt := by
  obtain ⟨U, sU, hU, ϖU, hptU, f, hf, _⟩ := exists_henselian_embedding ϖ hK
  have : Nonempty U := ⟨ϖU⟩
  let κ : Cardinal := Order.succ (max Cardinal.aleph0 (Cardinal.mk K))
  have hreg : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hκ : Cardinal.aleph0 < κ := (le_max_left _ _).trans_lt (Order.lt_succ _)
  have hsmall : Cardinal.mk K < κ := (le_max_right _ _).trans_lt (Order.lt_succ _)
  obtain ⟨N, sN, g, hsat, hhom⟩ :=
    DiamondIntegral.Section5.MonsterModels.exists_saturated_homogeneous_extension (L := LRV) U κ hreg
  obtain ⟨hU00, hUcan, hUpoint⟩ := (modelsTheory_ACVFpt_iff ϖU).mp hptU
  have hN00 := (g.theory_model_iff Axioms.ACVF00).mp hU00
  have := model_acvf_of_model00 hN00
  have hc := canonical_of_native ((g.theory_model_iff HenselianTheory.canonicalNative).mp hUcan)
  let j := g.toEmbedding.comp f
  have hS := isHenselian_range ((modelsTheory_HEN0_iff ϖ).mp hK).1 j
  have hcard : Cardinal.mk j.toHom.range = Cardinal.mk K :=
    Cardinal.mk_congr j.equivRange.toEquiv.symm
  let S := Section3.PaperBase.ofHenselian hc hN00 κ hκ hsat hhom j.toHom.range
    (hcard.symm ▸ hsmall) hS
  let R : HenRealization :=
    { M := N
      hc := hc
      S := S
      hens := hS
      ϖ := j ϖ
      mem := ⟨ϖ, rfl⟩
      point := by
        change Models (g (f ϖ)) pointAxiom
        rw [hf]
        exact (models_qf_embedding g.toEmbedding ϖU pointAxiom_isQF).mpr hUpoint
      charZero := DiamondIntegral.Section6.vf_charZero_of_model00 hN00
      G := Values.presentationType (M := N)
      valued := Valued.mk' Values.presentationValuation
      hv := Values.presentation_compatible }
  refine ⟨R, j.equivRange, ?_⟩
  exact Subtype.ext (Embedding.equivRange_apply j ϖ)

/-- **Ambient replacement** with `dcl(ϖ) ≤ 𝕄` (blueprint setup-replace-U): every model of `HEN₀` is
isomorphic, as an `L_RV(ϖ)`-structure, to the henselian base `𝕄 = R.S.base` of a henselian
realization, and the definable closure `dcl(ϖ)` of the new ambient model is contained in `𝕄`. -/
theorem exists_henRealization_with_dcl {K : Type}
    [LRV.Structure K] (ϖ : K) (hK : ModelsTheory ϖ HEN0) :
    ∃ (R : HenRealization) (e : K ≃[LRV] R.base),
      e ϖ = R.basePt ∧ definableClosureSubstructure R.hc {R.ϖ} ≤ R.S.base := by
  obtain ⟨R, e, he⟩ := exists_henRealization ϖ hK
  exact ⟨R, e, he, R.dcl_point_le⟩

/-- `L_RV(ϖ)`-formulas are invariant under isomorphisms that preserve the point. -/
theorem holds_equiv {K₁ K₂ : Type} [LRV.Structure K₁] [LRV.Structure K₂] (e : K₁ ≃[LRV] K₂)
    {ϖ : K₁} {α : Type} (φ : LRVpt.Formula α) (s : α → K₁) :
    Holds (e ϖ) φ (e ∘ s) ↔ Holds ϖ φ s := by
  let ep : Pointed K₁ ϖ ≃[LRVpt] Pointed K₂ (e ϖ) :=
    { toEquiv := e.toEquiv
      map_fun' := pointed_map_fun e.toEmbedding ϖ
      map_rel' := pointed_map_rel e.toEmbedding ϖ }
  exact StrongHomClass.realize_formula ep φ

/-! ## Lemma 4.1 (1) -/

/-- Every model of `ACVF` satisfies the valued-field core `HenselianTheory.valuedField`. -/
theorem valuedField_of_acvf {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF] :
    M ⊨ HenselianTheory.valuedField := by
  apply hM.mono
  intro σ hσ
  simp only [HenselianTheory.valuedField, HenselianTheory.rvGroupBase, Set.mem_union] at hσ
  simp only [Axioms.ACVF, Axioms.ACVFpaper, Axioms.rvGroup, Set.mem_union]
  tauto

/-- In a model of `HenselianTheory.valuedField` with compatible valuation `v`, the point axiom
`ϖ ∈ 𝔪 \ 0` holds iff `ϖ` is a nonzero element of `NativeField.VF M` of value `< 1`. -/
theorem models_point_iff_native {M Γ : Type} [LRV.Structure M]
    [M ⊨ HenselianTheory.valuedField] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation (NativeField.VF M) Γ)
    (hv : ∀ a b, NativeValuation.predV a b ↔ v a ≤ v b) (ϖ : M) :
    Models ϖ pointAxiom ↔ ∃ a : NativeField.VF M, a.val = ϖ ∧ a ≠ 0 ∧ v a < 1 := by
  let s : Empty → Pointed M ϖ := default
  have hVF : (PtTerm.isVF tPt).Realize s ↔ iVF ϖ :=
    Formula.realize_rel₁ (L := LRVpt) (R := Sum.inl Rel.memVF) (t := tPt) (v := s)
  have hLe (x y : LRVpt.Term Empty) : (PtTerm.le x y).Realize s ↔
      iLe (M := M) (x.realize (M := Pointed M ϖ) s) (y.realize (M := Pointed M ϖ) s) :=
    Formula.realize_rel₂ (L := LRVpt) (R := Sum.inl Rel.rvLe) (t₁ := x) (t₂ := y) (v := s)
  have hRv : (PtTerm.rv tPt).realize s = Section2.Pointed.mk ϖ (iRv ϖ) :=
    Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvMap) (t := tPt) (v := s)
  have hZero : PtTerm.rvZero.realize s = Section2.Pointed.mk ϖ (iRVZero (M := M)) := by
    change Structure.funMap (L := LRV) Fn.rvZero _ = iRVZero (M := M)
    exact congrArg (Structure.funMap (L := LRV) Fn.rvZero) (Subsingleton.elim _ _)
  have hOne : PtTerm.rvOne.realize s = Section2.Pointed.mk ϖ (iRVOne (M := M)) := by
    change Structure.funMap (L := LRV) Fn.rvOne _ = iRVOne (M := M)
    exact congrArg (Structure.funMap (L := LRV) Fn.rvOne) (Subsingleton.elim _ _)
  change Formula.Realize (M := Pointed M ϖ) pointAxiom s ↔ _
  simp only [pointAxiom, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    hVF, hLe, hRv, hZero, hOne]
  change ((iVF ϖ ∧ iRv ϖ ≠ iRVZero) ∧
    (iLe iRVOne (iRv ϖ) ∧ ¬ iLe (iRv ϖ) iRVOne)) ↔ _
  have h (a : NativeField.VF M) :
      iRv a.val ≠ iRVZero ↔ a ≠ 0 := by
    constructor
    · intro ha h0
      apply ha
      rw [h0]
      exact NativeValuation.rv_zero_eq inferInstance
    · intro ha he
      exact ha (Subtype.ext (NativeValuation.vf_eq_zero_of_rv_eq_zero
        inferInstance a.property he))
  have hle (a : NativeField.VF M) :
      iLe iRVOne (iRv a.val) ∧ ¬ iLe (iRv a.val) iRVOne ↔ v a < 1 := by
    rw [← NativeRV.rv_one (M := M)]
    change (NativeValuation.predV a 1 ∧ ¬ NativeValuation.predV 1 a) ↔ _
    rw [hv, hv, map_one, not_le]
    exact ⟨And.right, fun lt => ⟨lt.le, lt⟩⟩
  constructor
  · rintro ⟨⟨hs, hz⟩, hl⟩
    exact ⟨⟨ϖ, hs⟩, rfl, (h ⟨ϖ, hs⟩).mp hz, (hle ⟨ϖ, hs⟩).mp hl⟩
  · rintro ⟨a, rfl, ha, hl⟩
    exact ⟨⟨a.property, (h a).mpr ha⟩, (hle a).mpr hl⟩

/-- A nonzero algebraic element over `F` has a positive power of its value in the value group
of `F`. -/
theorem valuation_pow_eq_base_of_isAlgebraic {F K Γ : Type*} [Field F] [Field K] [Algebra F K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {x : K}
    (hx : x ≠ 0) (halg : IsAlgebraic F x) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ c : F, v x ^ n = v (algebraMap F K c) := by
  classical
  obtain ⟨P, hP, hroot⟩ := halg
  let t (i : ℕ) := algebraMap F K (P.coeff i) * x ^ i
  have hsum : ∑ i ∈ P.support, t i = 0 := by
    simpa only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum] using hroot
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image P.support (fun i => v (t i))
    (Polynomial.support_nonempty.mpr hP)
  have hne (i : ℕ) (hi : i ∈ P.support) : v (t i) ≠ 0 := v.ne_zero_iff.mpr
    (mul_ne_zero ((map_ne_zero (algebraMap F K)).mpr (Polynomial.mem_support_iff.mp hi))
      (pow_ne_zero _ hx))
  have hpair : ∃ i ∈ P.support \ {j}, v (t i) = v (t j) := by
    by_contra! h
    have he := v.map_sum_eq_of_lt hj (fun i hi =>
      lt_of_le_of_ne (hmax i (Finset.mem_sdiff.mp hi).1) (h i hi))
    rw [hsum, map_zero] at he
    exact hne j hj he.symm
  obtain ⟨i, hi, hij⟩ := hpair
  have and_of_lt (a b : ℕ) (ha : a ∈ P.support) (hab : a < b)
      (he : v (t a) = v (t b)) :
      ∃ n : ℕ, n ≠ 0 ∧ ∃ c : F, v x ^ n = v (algebraMap F K c) := by
    refine ⟨b - a, Nat.sub_ne_zero_of_lt hab, P.coeff a / P.coeff b, ?_⟩
    have hb : b ∈ P.support := by
      apply Polynomial.mem_support_iff.mpr
      intro hz
      exact hne a ha (by simpa only [t, hz, map_zero, zero_mul] using he)
    have hbv : v (algebraMap F K (P.coeff b)) ≠ 0 :=
      v.ne_zero_iff.mpr ((map_ne_zero _).mpr (Polynomial.mem_support_iff.mp hb))
    rw [map_div₀, map_div₀, eq_div_iff hbv]
    apply mul_right_cancel₀ (pow_ne_zero a (v.ne_zero_iff.mpr hx))
    calc
      v x ^ (b - a) * v (algebraMap F K (P.coeff b)) * v x ^ a =
          v (algebraMap F K (P.coeff b)) * (v x ^ (b - a) * v x ^ a) := by ac_rfl
      _ = v (t b) := by
        simp only [t, map_mul, map_pow, ← pow_add, Nat.sub_add_cancel hab.le]
      _ = v (t a) := he.symm
      _ = _ := by simp only [t, map_mul, map_pow]
  rcases lt_or_gt_of_ne (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hi).2) with h | h
  · exact and_of_lt i j (Finset.mem_sdiff.mp hi).1 h hij
  · exact and_of_lt j i hj h hij.symm

/-- If a valuation `v` on `K` is trivial on `F`, then every nonzero element of `K` algebraic
over `F` has value `1`. -/
theorem valuation_eq_one_of_isAlgebraic {F K Γ : Type*} [Field F] [Field K] [Algebra F K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) [hv : v.IsTrivialOn F]
    {x : K} (hx : x ≠ 0) (halg : IsAlgebraic F x) :
    v x = 1 := by
  obtain ⟨n, hn, c, hc⟩ := valuation_pow_eq_base_of_isAlgebraic v hx halg
  have hc0 : c ≠ 0 := by
    intro h0
    have hxn : v x ^ n ≠ 0 := pow_ne_zero n (v.ne_zero_iff.mpr hx)
    rw [hc, h0, map_zero, map_zero] at hxn
    exact hxn rfl
  have h1 : v x ^ n = 1 ^ n := by
    rw [hc, hv.eq_one c hc0, one_pow]
  exact (pow_left_inj₀ zero_le zero_le hn).mp h1

/-- A valuation on `K` trivial on `F` is trivial on every algebraic extension `E` of `F`
embedded in `K`. -/
theorem isTrivialOn_of_isAlgebraic {F E K Γ : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) [v.IsTrivialOn F]
    [Algebra.IsAlgebraic F E] :
    v.IsTrivialOn E :=
  ⟨fun x hx => by
    obtain ⟨p, hp, hroot⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x
    refine valuation_eq_one_of_isAlgebraic (F := F) v ((map_ne_zero _).mpr hx) ⟨p, hp, ?_⟩
    change Polynomial.aeval ((IsScalarTower.toAlgHom F E K) x) p = 0
    rw [Polynomial.aeval_algHom_apply, hroot, map_zero]⟩

/-- A valuation on `K` trivial on `F` is trivial on every finite extension `E` of `F` embedded
in `K` (in particular, a valuation trivial on `ℚ` is trivial on any number field). -/
theorem isTrivialOn_of_finite {F E K Γ : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) [v.IsTrivialOn F]
    [Module.Finite F E] :
    v.IsTrivialOn E :=
  isTrivialOn_of_isAlgebraic (F := F) v

/-- Sending `X` to an element of value greater than one preserves the valuation at infinity
when the target valuation is trivial on the coefficient field `F`, and agrees with
`algebraMap F K` on constants `RatFunc.C c`. -/
theorem ratFunc_valued_extension_over {F K Γ : Type*} [Field F] [Field K] [Algebra F K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) [v.IsTrivialOn F]
    {a : K} (ha : 1 < v a) :
    ∃ (f : RatFunc F →+* K), f RatFunc.X = a ∧
      (∀ c : F, f (RatFunc.C c) = algebraMap F K c) ∧
      (RatFunc.inftyValuation F).IsEquiv (v.comap f) := by
  let pEval := (Polynomial.aeval a : Polynomial F →ₐ[F] K).toRingHom
  have hval {p : Polynomial F} (hp : p ≠ 0) : v (pEval p) = v a ^ p.natDegree :=
    Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X a ha hp
  have hf₀ : (Polynomial F)⁰ ≤ K⁰.comap pEval := by
    intro p hp
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro hp₀
    have he := hval (mem_nonZeroDivisors_iff_ne_zero.mp hp)
    rw [hp₀, map_zero] at he
    exact (pow_ne_zero _ (ne_of_gt (zero_le_one.trans_lt ha))) he.symm
  let f := RatFunc.liftRingHom pEval hf₀
  have hf (p : Polynomial F) : f (algebraMap (Polynomial F) (RatFunc F) p) = pEval p :=
    RatFunc.liftRingHom_algebraMap pEval hf₀ p
  have hfX : f RatFunc.X = a := by
    rw [← RatFunc.algebraMap_X, hf]
    exact Polynomial.aeval_X a
  have hfC (c : F) : f (RatFunc.C c) = algebraMap F K c := by
    rw [RatFunc.liftRingHom_C]
    exact Polynomial.aeval_C a c
  refine ⟨f, hfX, hfC, ?_⟩
  let w := RatFunc.inftyValuation F
  have hwX : 1 < w RatFunc.X := by
    change 1 < RatFunc.inftyValuation F RatFunc.X
    rw [RatFunc.inftyValuation.X]
    simp
  have hpoly {p : Polynomial F} (hp : p ≠ 0) :
      w (algebraMap (Polynomial F) (RatFunc F) p) = w RatFunc.X ^ p.natDegree :=
    Polynomial.valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X F hwX hp
  have hvals (r : RatFunc F) (hr : r ≠ 0) :
      ∃ n : ℤ, w r = w RatFunc.X ^ n ∧ v (f r) = v a ^ n := by
    induction r using RatFunc.induction_on with
    | _ p q hq =>
      have hp : p ≠ 0 := by
        intro hp
        exact hr (by rw [hp, map_zero, zero_div])
      refine ⟨(p.natDegree : ℤ) - q.natDegree, ?_, ?_⟩
      · rw [map_div₀, hpoly hp, hpoly hq, zpow_sub₀ (ne_of_gt (zero_le_one.trans_lt hwX)),
          zpow_natCast, zpow_natCast]
      · rw [map_div₀, hf, hf, map_div₀, hval hp, hval hq,
          zpow_sub₀ (ne_of_gt (zero_le_one.trans_lt ha)), zpow_natCast, zpow_natCast]
  intro r s
  change w r ≤ w s ↔ v (f r) ≤ v (f s)
  by_cases hr : r = 0
  · simp [hr, zero_le]
  by_cases hs : s = 0
  · simp only [hs, map_zero, le_zero_iff, w.zero_iff, v.zero_iff]
    exact f.map_eq_zero_iff.symm
  obtain ⟨m, hm, hm'⟩ := hvals r hr
  obtain ⟨n, hn, hn'⟩ := hvals s hs
  rw [hm, hn, hm', hn', zpow_le_zpow_iff_right₀ hwX, zpow_le_zpow_iff_right₀ ha]

/-- Sending `X` to an element of value greater than one preserves the valuation at infinity
when the target valuation is trivial on `ℚ`. -/
theorem ratFunc_valued_extension {K Γ : Type} [Field K] [Algebra ℚ K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) [v.IsTrivialOn ℚ]
    {a : K} (ha : 1 < v a) :
    ∃ (f : RatFunc ℚ →+* K), f RatFunc.X = a ∧
      (RatFunc.inftyValuation ℚ).IsEquiv (v.comap f) := by
  obtain ⟨f, hfX, _, hf⟩ := ratFunc_valued_extension_over (F := ℚ) v ha
  exact ⟨f, hfX, hf⟩

/-- For any algebraic extension `F` of `ℚ` equipped with a ring homomorphism `ι` into
`VFType (M := M)` of a model `(M, ϖ)` of `ACVFpt`, the valued rational function field `F(X)` with
the valuation at infinity embeds into `M`, sending `X⁻¹` to `ϖ` and each constant `c ∈ F` to
`(ι c).val`. -/
theorem exists_ratFunc_embedding_over {F M : Type} [Field F] [Algebra ℚ F]
    [Algebra.IsAlgebraic ℚ F] [LRV.Structure M] [M ⊨ Axioms.ACVF] {ϖ : M}
    (hM : ModelsTheory ϖ ACVFpt) (ι : F →+* VFType (M := M)) :
    ∃ f : VFRV (RatFunc.inftyValuation F) ↪[LRV] M,
      f (Sum.inl (RatFunc.X⁻¹)) = ϖ ∧ ∀ c : F, f (Sum.inl (RatFunc.C c)) = (ι c).val := by
  obtain ⟨h00, hcan, hpt⟩ := (modelsTheory_ACVFpt_iff ϖ).mp hM
  have := valuedField_of_acvf (M := M)
  let Φ := nativeVFMap (Embedding.refl LRV M)
  let v := (Values.presentationValuation (M := M)).comap Φ
  have hv (x y : NativeField.VF M) : NativeValuation.predV x y ↔ v x ≤ v y :=
    Values.presentation_compatible (Φ x) (Φ y)
  have := DiamondIntegral.Section6.vf_charZero_of_model00 h00
  have : CharZero (NativeField.VF M) := by
    apply charZero_of_inj_zero
    intro n hn
    have hz := (map_natCast Φ n).symm.trans ((congrArg Φ hn).trans Φ.map_zero)
    exact Nat.cast_eq_zero.mp hz
  have : v.IsTrivialOn ℚ := ⟨fun r hr => by
    change Values.presentationValuation (Φ (r : NativeField.VF M)) = 1
    rw [map_ratCast, Rat.cast_def, map_div₀]
    have hnum : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
    have hint (n : ℤ) (hn : n ≠ 0) :
        Values.presentationValuation (n : VFType (M := M)) = 1 := by
      cases n with
      | ofNat k =>
        exact Barycentre.natCast_value_one _ Values.presentation_compatible h00 k
          (fun hk => hn (congrArg Int.ofNat hk))
      | negSucc k =>
        rw [Int.cast_negSucc, Valuation.map_neg]
        exact Barycentre.natCast_value_one _ Values.presentation_compatible h00 (k + 1)
          (Nat.succ_ne_zero k)
    rw [hint r.num hnum,
      Barycentre.natCast_value_one _ Values.presentation_compatible h00 r.den r.den_nz,
      div_one]⟩
  let ι' : F →+* NativeField.VF M := (nativeVFEquiv M).symm.toRingHom.comp ι
  let : Algebra F (NativeField.VF M) := ι'.toAlgebra
  have : IsScalarTower ℚ F (NativeField.VF M) := IsScalarTower.of_algebraMap_eq fun q => by
    change (q : NativeField.VF M) = ι' (algebraMap ℚ F q)
    have hqF : algebraMap ℚ F q = (q : F) := by
      simpa only [Rat.cast_eq_id, id_eq] using map_ratCast (algebraMap ℚ F) q
    rw [hqF, map_ratCast]
  have : v.IsTrivialOn F := isTrivialOn_of_isAlgebraic (F := ℚ) v
  obtain ⟨a, rfl, ha, hsmall⟩ := (models_point_iff_native v hv ϖ).mp hpt
  have hlarge : 1 < v a⁻¹ := by
    have h : v (a⁻¹) = (v a)⁻¹ := map_inv₀ v a
    exact h.symm ▸ (one_lt_inv₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr ha))).mpr hsmall
  obtain ⟨f, hfX, hfC, hf⟩ := ratFunc_valued_extension_over (F := F) v hlarge
  let : Algebra (RatFunc F) (NativeField.VF M) := f.toAlgebra
  have : (RatFunc.inftyValuation F).HasExtension v := ⟨hf⟩
  let e := ACVFQE.Models.ConcreteValued.extension (RatFunc.inftyValuation F) v
  let p := NativePresentation.presentation v hv hcan
  refine ⟨p.toEmbedding.comp e, ?_, ?_⟩
  · change (p (Sum.inl (f (RatFunc.X⁻¹))) : M) = a.val
    rw [map_inv₀, hfX]
    exact congrArg (fun x => p (Sum.inl x)) (inv_inv a)
  · intro c
    change (p (Sum.inl (f (RatFunc.C c))) : M) = (ι c).val
    rw [hfC c]
    exact nativeVFEquiv_symm_val (ι c)

/-- The rational function field with `X⁻¹` named embeds in every pointed model. -/
theorem exists_ratFunc_embedding {M : Type} [LRV.Structure M] {ϖ : M}
    (hM : ModelsTheory ϖ ACVFpt) :
    ∃ f : VFRV (RatFunc.inftyValuation ℚ) ↪[LRV] M, f (Sum.inl (RatFunc.X⁻¹)) = ϖ := by
  obtain ⟨h00, _, _⟩ := (modelsTheory_ACVFpt_iff ϖ).mp hM
  have := model_acvf_of_model00 h00
  have := DiamondIntegral.Section6.vf_charZero_of_model00 h00
  obtain ⟨f, hf, _⟩ := exists_ratFunc_embedding_over (F := ℚ) hM (Rat.castHom (VFType (M := M)))
  exact ⟨f, hf⟩

/-- Every pointed model of `ACVFpt` has canonical `ACVF` reduct. -/
theorem canonicalACVF_of_ACVFpt {M : Type} [LRV.Structure M] {ϖ : M}
    (h : ModelsTheory ϖ ACVFpt) : M ⊨ CanonicalTheory.CanonicalACVF := by
  obtain ⟨h00, hcan, _⟩ := (modelsTheory_ACVFpt_iff ϖ).mp h
  exact CanonicalTheory.model_CanonicalACVF_iff.mpr
    ⟨model_acvf_of_model00 h00, canonical_of_native hcan⟩

private theorem realize_point_constants {M : Type} [LRV.Structure M] (ϖ : M)
    (σ : LRVpt.Sentence) :
    (BoundedFormula.constantsVarsEquiv σ).Realize (fun _ => ϖ) default ↔ Models ϖ σ := by
  have h := BoundedFormula.realize_constantsVarsEquiv (M := Pointed M ϖ)
    (φ := σ) (v := default) (xs := default)
  have hv : Sum.elim (fun u : Unit => (LRV.con u : Pointed M ϖ))
      (default : Empty → Pointed M ϖ) = fun _ => ϖ := by
    funext u
    rcases u with u | u
    · rfl
    · exact u.elim
  rw [hv] at h
  exact h

/-- **Lemma 4.1 (1)**, semantic form: any two models of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` satisfy the same
`L_RV(ϖ)`-sentences. -/
theorem models_iff_of_ACVFpt {K₁ K₂ : Type} [LRV.Structure K₁] [LRV.Structure K₂] {ϖ₁ : K₁}
    {ϖ₂ : K₂} (h₁ : ModelsTheory ϖ₁ ACVFpt) (h₂ : ModelsTheory ϖ₂ ACVFpt) (σ : LRVpt.Sentence) :
    Models ϖ₁ σ ↔ Models ϖ₂ σ := by
  obtain ⟨f₁, hf₁⟩ := exists_ratFunc_embedding h₁
  obtain ⟨f₂, hf₂⟩ := exists_ratFunc_embedding h₂
  let φ : LRV.Formula (Unit ⊕ Empty) := BoundedFormula.constantsVarsEquiv σ
  obtain ⟨ψ, hψ, he⟩ := LocalAssembly.fullQE _ 0 φ
  let s : Unit ⊕ Empty → VFRV (RatFunc.inftyValuation ℚ) := fun _ => Sum.inl (RatFunc.X⁻¹)
  have hq {M : Type} [LRV.Structure M] {ϖ : M} (h : ModelsTheory ϖ ACVFpt)
      (f : VFRV (RatFunc.inftyValuation ℚ) ↪[LRV] M) (hf : f (Sum.inl (RatFunc.X⁻¹)) = ϖ) :
      Models ϖ σ ↔ ψ.Realize s default := by
    rw [← realize_point_constants, he M (canonicalACVF_of_ACVFpt h)]
    have h := hψ.realize_embedding f (v := s) (xs := default)
    simpa only [s, Function.comp_def, hf, Unique.eq_default] using h
  exact (hq h₁ f₁ hf₁).trans (hq h₂ f₂ hf₂).symm

private theorem pointed_reduct_structure (M : Type) [s : LRVpt.Structure M] :
    let s₀ := incl.reduct M
    let ϖ : M := ↑(LRV.con ())
    @Language.sumStructure LRV (constantsOn Unit) (Pointed M ϖ)
      (@Pointed.instLRVStructure M ϖ s₀) (Pointed.instConstantsStructure ϖ) = s := by
  apply Structure.ext
  · funext n f x
    rcases f with f | f
    · rfl
    · cases n with
      | zero =>
        cases f
        exact congrArg (@Structure.funMap LRVpt M s 0 (LRV.con ()))
          (Subsingleton.elim default x)
      | succ n => exact isEmptyElim f
  · funext n r x
    rcases r with r | r
    · rfl
    · exact isEmptyElim r

private theorem models_pointed_reduct {M : Type} [LRVpt.Structure M] (σ : LRVpt.Sentence) :
    @Models M (incl.reduct M) (↑(LRV.con ()) : M) σ ↔ M ⊨ σ :=
  Iff.of_eq (congrArg (fun s => @Sentence.Realize LRVpt M s σ) (pointed_reduct_structure M))

/-- **Lemma 4.1 (1).** The theory `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` is complete. -/
theorem acvfpt_isComplete : ACVFpt.IsComplete := by
  apply Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
  refine ⟨?_, fun M N => elementarilyEquivalent_iff.mpr fun σ => ?_⟩
  · obtain ⟨M, sM, h00⟩ := ACVFQE.Models.exists_model_ACVF00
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
    have hm : ModelsTheory a.val ACVFpt :=
      (modelsTheory_ACVFpt_iff a.val).mpr ⟨hnorm, hcan, hpt⟩
    have : Pointed M a.val ⊨ ACVFpt := hm
    have : Nonempty (Pointed M a.val) := ⟨a.val⟩
    exact ⟨Theory.ModelType.of ACVFpt (Pointed M a.val)⟩
  · have pointedModel (P : ACVFpt.ModelType) :
        @ModelsTheory P (incl.reduct P) (↑(LRV.con ()) : P) ACVFpt := by
      let : LRV.Structure P := incl.reduct P
      change Pointed P (↑(LRV.con ()) : P) ⊨ ACVFpt
      exact ⟨fun τ hτ => (models_pointed_reduct τ).mpr
        (Theory.realize_sentence_of_mem ACVFpt hτ)⟩
    have h := @models_iff_of_ACVFpt M N (incl.reduct M) (incl.reduct N) _ _
      (pointedModel M) (pointedModel N) σ
    exact (models_pointed_reduct σ).symm.trans (h.trans (models_pointed_reduct σ))

/-- A canonical model of `ACVF(0,0)` with a nonzero element `ϖ` of its maximal ideal is a model
of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`. -/
theorem modelsTheory_ACVFpt_of_pointed {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
    {ϖ : VFType (M := M)} (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1) :
    ModelsTheory ϖ.val ACVFpt := by
  have := valuedField_of_acvf (M := M)
  let F := nativeVFMap (Embedding.refl LRV M)
  let v := (Section3.ambientValuation (M := M)).comap F
  have hv (x y : NativeField.VF M) : NativeValuation.predV x y ↔ v x ≤ v y :=
    Values.presentation_compatible (F x) (F y)
  refine (modelsTheory_ACVFpt_iff ϖ.val).mpr ⟨h00, native_of_canonical hc, ?_⟩
  refine (models_point_iff_native v hv ϖ.val).mpr ⟨⟨ϖ.val, ϖ.property⟩, rfl, ?_, hϖ1⟩
  intro hz
  exact hϖ (Subtype.ext (congrArg Subtype.val hz))

end SpecializingHK.PaperI.Section4
