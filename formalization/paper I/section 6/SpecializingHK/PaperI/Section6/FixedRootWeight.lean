import SpecializingHK.PaperI.Section6.FixedRootAmbient
import SpecializingHK.PaperI.Section4.Germs
import SpecializingHK.PaperI.Section2.Bridge

/-!
# Paper I, §6: parameter elimination over `dcl(ϖ, a₀)`, coded bijections, and cleared-denominator weights

Shared syntactic building blocks for transferring measured VF isomorphisms in both degree `k = 0`
and positive degree `k > 0`:

1. `exists_qfFormula_of_gammaGroundDefSet` (and its mixed-set / mixed-map specializations): over any
   `PaperBase` `S` with `(S.base : Set M) = definableClosure (insert ϖ (Set.range a₀))`, every
   `GammaGroundDefSet` is defined at `a₀` by a quantifier-free `L_RV(ϖ)`-formula with parameter
   variables `Params (p + 1) q`.
2. `defSetOfMixedFormula`, `isMixedBijectionFormula`: interpreting a formula over any `PaperBase`
   containing `ϖ` and `a` as a `GammaGroundDefSet`, and expressing bijectivity of a graph formula
   `G` between `E₁(a)` and `E₂(a)` as a first-order `L_RV(ϖ)`-formula.
3. `FormPresentedAt`, `formWeightSpec`, `holds_formWeightSpec_iff`: expressing the multiplicative
   `Γ`-volume identity `ω₁(x) = ω₂(y) · v(J)` (and `ω₁(x) = ω₂(y)` for `k = 0`) by clearing the
   positive presentation denominators in `RV`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3
open SpecialTransformations.Section4
  (rawMixedSpace mixedValues mixedValues_mem_domain decode_mixedValues mixedValues_decode)
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section6

open Section2 Section4

variable {p q k m m₁ m₂ : ℕ}

/-! ## Parameter elimination over `S.base = dcl(ϖ, a₀)` -/

private theorem pointSubst_isQF {α β : Type} {n : ℕ} {ψ : LRV.BoundedFormula α n}
    (hψ : ψ.IsQF) (f : α ⊕ Fin n → LRVpt.Term β) :
    ((incl.onFormula ψ.toFormula).subst f).IsQF := by
  induction hψ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ h₁ h₂ => exact h₁.imp h₂

private theorem pointedQE_local {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (pt : M) (φ : LRVpt.Formula α) :
    ∃ ψ : LRVpt.Formula α, ψ.IsQF ∧ ∀ x, Holds pt ψ x ↔ Holds pt φ x := by
  let θ : LRV.Formula (Unit ⊕ α) := BoundedFormula.constantsVarsEquiv φ
  obtain ⟨χ, hχ, hqe⟩ := LocalAssembly.fullQE (Unit ⊕ α) 0 θ
  let f : (Unit ⊕ α) ⊕ Fin 0 → LRVpt.Term α :=
    Sum.elim (Sum.elim (fun _ => tPt) Term.var) Fin.elim0
  refine ⟨(incl.onFormula χ.toFormula).subst f, pointSubst_isQF hχ f, fun x => ?_⟩
  change ((incl.onBoundedFormula χ.toFormula).subst f).Realize
    (M := Pointed M pt) x default ↔ φ.Realize (M := Pointed M pt) x
  rw [BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
  have he : (fun i => (f i).realize (M := Pointed M pt) x) =
      Sum.elim (Sum.elim (fun _ => pt) x) Fin.elim0 := by
    funext i
    rcases i with (i | i) | i
    · rfl
    · rfl
    · exact i.elim0
  rw [he]
  change χ.toFormula.Realize (M := M) (Sum.elim (Sum.elim (fun _ => pt) x) Fin.elim0) ↔ _
  rw [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hm : M ⊨ CanonicalTheory.CanonicalACVF :=
    CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨inferInstance, hc⟩
  exact (hqe M hm _ Fin.elim0).symm.trans
    (BoundedFormula.realize_constantsVarsEquiv (M := Pointed M pt) (φ := φ)
      (v := x) (xs := default))

/-- Over any `PaperBase` `S` whose real carrier is `definableClosure (insert ϖ (Set.range a₀))`,
every `GammaGroundDefSet` over `S` is defined at `a₀` by a quantifier-free `L_RV(ϖ)`-formula in
`Params (p + 1) q ⊕ Q.Index` (via `gammaGroundDefinable_iff_real` and
`Section4.singletonFormula_tuple`). -/
theorem exists_qfFormula_of_gammaGroundDefSet
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) (S : PaperBase M)
    (a₀ : Params (p + 1) q → M)
    (hS : (S.base : Set M) = definableClosure (insert ϖ (Set.range a₀)))
    {Q : Space LRV M} (D : GammaGroundDefSet hc S.toGammaGroundContext.base Q) :
    ∃ φ : LRVpt.Formula (Params (p + 1) q ⊕ Q.Index), φ.IsQF ∧
      ∀ z : Q.domain, Q.decode z ∈ D.carrier ↔
        Holds ϖ φ (Sum.elim a₀ z.val) := by
  classical
  have hdef := (gammaGroundDefinable_iff_real S).mp D.definable
  obtain ⟨F, hF, hD⟩ := Set.definable_iff_finitely_definable.mp hdef
  obtain ⟨θ, hθ⟩ := Set.definable_iff_exists_formula_sum.mp hD
  let aFin : Fin ((p + 1) + q) → M := a₀ ∘ finSumFinEquiv.symm
  have hrange : Set.range aFin = Set.range a₀ := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨finSumFinEquiv.symm i, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨finSumFinEquiv i, ?_⟩
      change a₀ (finSumFinEquiv.symm (finSumFinEquiv i)) = a₀ i
      rw [Equiv.symm_apply_apply]
  have hmemGen : ∀ i : F, i.val ∈ generatedBase hc ϖ aFin := fun i => by
    have hi : i.val ∈ (S.base : Set M) := hF i.property
    rw [hS, ← hrange] at hi
    exact hi
  choose φ_sing _ hφ_sing using fun i : F => singletonFormula_tuple hc aFin (hmemGen i)
  let tupleForm : LRVpt.Formula (Params (p + 1) q ⊕ F) :=
    Formula.iInf fun i : F => (φ_sing i).relabel (Sum.map finSumFinEquiv.symm (fun _ => i))
  have htuple : ∀ y : F → M, Holds ϖ tupleForm (Sum.elim a₀ y) ↔ y = Subtype.val := by
    intro y
    change tupleForm.Realize (M := Pointed M ϖ) (Sum.elim a₀ y) ↔ _
    simp only [tupleForm, Formula.realize_iInf, Formula.realize_relabel, Sum.elim_comp_map]
    constructor
    · intro h
      funext i
      exact (hφ_sing i (fun _ => y i)).mp (h i)
    · intro hy i
      exact (hφ_sing i (fun _ => y i)).mpr (congrFun hy i)
  let generators : Params (p + 1) q ⊕ F → (Params (p + 1) q ⊕ Q.Index) ⊕ F :=
    Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let original : F ⊕ Q.Index → (Params (p + 1) q ⊕ Q.Index) ⊕ F :=
    Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
  let χ : LRVpt.Formula (Params (p + 1) q ⊕ Q.Index) :=
    Formula.iExs F (tupleForm.relabel generators ⊓ (incl.onFormula θ).relabel original)
  obtain ⟨φ, hφ, hqe⟩ := pointedQE_local hc ϖ χ
  refine ⟨φ, hφ, fun z => ?_⟩
  rw [← Q.preimage_decode, hθ, hqe]
  change θ.Realize (M := M) (Sum.elim Subtype.val z.val) ↔
    χ.Realize (M := Pointed M ϖ) (Sum.elim a₀ z.val)
  have hGen (y : F → M) : Sum.elim (Sum.elim a₀ z.val) y ∘ generators = Sum.elim a₀ y := by
    funext i
    cases i <;> rfl
  have hOrig (y : F → M) : Sum.elim (Sum.elim a₀ z.val) y ∘ original = Sum.elim y z.val := by
    funext i
    cases i <;> rfl
  simp only [χ, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel, hGen, hOrig]
  change _ ↔ ∃ y : F → M, Holds ϖ tupleForm (Sum.elim a₀ y) ∧
    Holds ϖ (incl.onFormula θ) (Sum.elim y z.val)
  simp only [htuple, exists_eq_left]
  exact (LHom.realize_onFormula (M := Pointed M ϖ) incl θ).symm

/-- Specialization of `exists_qfFormula_of_gammaGroundDefSet` to `rawMixedSpace k m`. -/
theorem exists_qfFormula_of_mixedSet
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) (S : PaperBase M)
    (a₀ : Params (p + 1) q → M)
    (hS : (S.base : Set M) = definableClosure (insert ϖ (Set.range a₀)))
    (D : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) k m)) :
    ∃ E : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin m)), E.IsQF ∧
      ∀ x : DiamondIntegral.Section2.Mixed M k m,
        x ∈ D.carrier ↔ Holds ϖ E (Sum.elim a₀ (mixedValues x)) := by
  obtain ⟨E, hE, hsem⟩ := exists_qfFormula_of_gammaGroundDefSet hc ϖ S a₀ hS D
  refine ⟨E, hE, fun x => ?_⟩
  have hx := hsem ⟨mixedValues x, mixedValues_mem_domain x⟩
  rwa [decode_mixedValues] at hx

/-- Specialization of `exists_qfFormula_of_gammaGroundDefSet` to the graph of a `GammaGroundMap`
between mixed sets. -/
theorem exists_qfFormula_of_mixedMap
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) (S : PaperBase M)
    (a₀ : Params (p + 1) q → M)
    (hS : (S.base : Set M) = definableClosure (insert ϖ (Set.range a₀)))
    {D₁ : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) k m₁)}
    {D₂ : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) k m₂)}
    (f : GammaGroundMap D₁ D₂) :
    ∃ G : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂)),
      G.IsQF ∧
      ∀ (x : DiamondIntegral.Section2.Mixed M k m₁) (y : DiamondIntegral.Section2.Mixed M k m₂),
        Holds ϖ G (Sum.elim (Sum.elim a₀ (mixedValues x)) (mixedValues y)) ↔
          ∃ hx : x ∈ D₁.carrier, (f ⟨x, hx⟩).val = y := by
  obtain ⟨φ, hφ, hsem⟩ := exists_qfFormula_of_gammaGroundDefSet hc ϖ S a₀ hS f.graphSet
  let assocInv : (Params (p + 1) q) ⊕ ((Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂)) →
      ((Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂)) :=
    (Equiv.sumAssoc _ _ _).symm
  refine ⟨φ.relabel assocInv, isQF_relabel hφ assocInv, fun x y => ?_⟩
  let z : ((rawMixedSpace (M := M) k m₁).prod (rawMixedSpace (M := M) k m₂)).domain :=
    ⟨Sum.elim (mixedValues x) (mixedValues y), mixedValues_mem_domain x, mixedValues_mem_domain y⟩
  have hz := hsem z
  change ((rawMixedSpace k m₁).decode ⟨mixedValues x, mixedValues_mem_domain x⟩,
      (rawMixedSpace k m₂).decode ⟨mixedValues y, mixedValues_mem_domain y⟩) ∈ f.graphSet.carrier ↔
    Holds ϖ φ (Sum.elim a₀ (Sum.elim (mixedValues x) (mixedValues y))) at hz
  rw [decode_mixedValues, decode_mixedValues] at hz
  have hrel :
      Holds ϖ (φ.relabel assocInv) (Sum.elim (Sum.elim a₀ (mixedValues x)) (mixedValues y)) ↔
        Holds ϖ φ (Sum.elim a₀ (Sum.elim (mixedValues x) (mixedValues y))) := by
    change (φ.relabel assocInv).Realize (M := Pointed M ϖ) _ ↔ _
    rw [Formula.realize_relabel]
    have hargs :
        Sum.elim (Sum.elim a₀ (mixedValues x)) (mixedValues y) ∘ assocInv =
          Sum.elim a₀ (Sum.elim (mixedValues x) (mixedValues y)) := by
      funext i
      rcases i with i | (i | i) <;> rfl
    rw [hargs]
    rfl
  rw [hrel, ← hz]
  change (∃ pt : D₁, pt.val = x ∧ (f pt).val = y) ↔ ∃ hx : x ∈ D₁.carrier, (f ⟨x, hx⟩).val = y
  exact ⟨fun ⟨pt, hpt, hfy⟩ => ⟨hpt ▸ pt.property, by
      have hpeq : (⟨x, hpt ▸ pt.property⟩ : D₁) = pt := Subtype.ext hpt.symm
      rw [hpeq]
      exact hfy⟩,
    fun ⟨hx, hfy⟩ => ⟨⟨x, hx⟩, rfl, hfy⟩⟩

/-! ## Coded mixed sets and bijections over a `PaperBase` -/

/-- Interpret an `L_RV(ϖ)`-formula `E` at parameters `a` inside `S.base` (with `ϖ ∈ S.base`) as a
`GammaGroundDefSet` over `S` in `rawMixedSpace k m`. -/
def defSetOfMixedFormula
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (ϖ : M) (hϖ : ϖ ∈ S.base) (a : Params (p + 1) q → M) (ha : ∀ i, a i ∈ S.base)
    (E : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin m))) :
    GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) k m) where
  carrier := {x | Holds ϖ E (Sum.elim a (mixedValues x))}
  definable := by
    apply (gammaGroundDefinable_iff_real S).mpr
    let Q := rawMixedSpace (M := M) k m
    change (S.base : Set M).Definable LRV (Q.preimage {x | Holds ϖ E (Sum.elim a (mixedValues x))})
    have hpt : (S.base : Set M).Definable LRV
        {v : Fin k ⊕ Fin m → M | Holds ϖ E (Sum.elim a v)} := by
      let f : Unit ⊕ (Params (p + 1) q ⊕ (Fin k ⊕ Fin m)) → S.base ⊕ (Fin k ⊕ Fin m) :=
        Sum.elim (fun _ => Sum.inl ⟨ϖ, hϖ⟩) (Sum.map (fun i => ⟨a i, ha i⟩) id)
      let ψ : LRV.Formula (Unit ⊕ (Params (p + 1) q ⊕ (Fin k ⊕ Fin m))) :=
        BoundedFormula.constantsVarsEquiv E
      refine Set.definable_iff_exists_formula_sum.mpr ⟨ψ.relabel f, ?_⟩
      ext v
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Formula.realize_relabel]
      have hf : Sum.elim (fun b : (S.base : Set M) => (b : M)) v ∘ f =
          Sum.elim (fun _ : Unit => ϖ) (Sum.elim a v) := by
        funext i
        rcases i with i | (i | i) <;> rfl
      rw [hf]
      exact (BoundedFormula.realize_constantsVarsEquiv
        (M := Pointed M ϖ) (φ := E) (xs := Fin.elim0)).symm
    convert (Q.definable_domain (S.base : Set M)).inter hpt using 1
    ext z
    constructor
    · rintro ⟨hz, hd⟩
      refine ⟨hz, ?_⟩
      change Holds ϖ E (Sum.elim a (mixedValues (Q.decode ⟨z, hz⟩))) at hd
      rwa [mixedValues_decode] at hd
    · rintro ⟨hz, hd⟩
      refine ⟨hz, ?_⟩
      change Holds ϖ E (Sum.elim a (mixedValues (Q.decode ⟨z, hz⟩)))
      rwa [mixedValues_decode]

@[simp] theorem mem_defSetOfMixedFormula
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (ϖ : M) (hϖ : ϖ ∈ S.base) (a : Params (p + 1) q → M) (ha : ∀ i, a i ∈ S.base)
    (E : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin m)))
    (x : DiamondIntegral.Section2.Mixed M k m) :
    x ∈ (defSetOfMixedFormula hc S ϖ hϖ a ha E).carrier ↔
      Holds ϖ E (Sum.elim a (mixedValues x)) :=
  Iff.rfl

private def bijTargetIdx :
    Params (p + 1) q ⊕ (Fin k ⊕ Fin m₂) →
      (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂) :=
  Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr

private def bijSwapIdx :
    (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂) →
      (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₂)) ⊕ (Fin k ⊕ Fin m₁) :=
  Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)

/-- First-order `L_RV(ϖ)`-formula at parameter variables `Params (p + 1) q` asserting that `G`
defines the graph of a bijection between the sorted points of `E₁` and the sorted points of `E₂`. -/
def isMixedBijectionFormula
    (E₁ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)))
    (E₂ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₂)))
    (G : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂))) :
    LRVpt.Formula (Params (p + 1) q) :=
  let s₁ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) :=
    (sortedFormula k m₁).relabel Sum.inr
  let s₂ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₂)) :=
    (sortedFormula k m₂).relabel Sum.inr
  let s₂Pair : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂)) :=
    (sortedFormula k m₂).relabel Sum.inr
  let s₁Swap : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin k ⊕ Fin m₂)) ⊕ (Fin k ⊕ Fin m₁)) :=
    (sortedFormula k m₁).relabel Sum.inr
  (((((s₁.relabel Sum.inl ⊓ s₂Pair).imp
      (G.imp ((E₁.relabel Sum.inl) ⊓ (E₂.relabel bijTargetIdx)))).iAlls
        (Fin k ⊕ Fin m₂)).iAlls (Fin k ⊕ Fin m₁)) ⊓
    (((s₁ ⊓ E₁).imp ((s₂Pair ⊓ G).iExsUnique (Fin k ⊕ Fin m₂))).iAlls (Fin k ⊕ Fin m₁))) ⊓
    (((s₂ ⊓ E₂).imp
      ((s₁Swap ⊓ G.relabel bijSwapIdx).iExsUnique
        (Fin k ⊕ Fin m₁))).iAlls (Fin k ⊕ Fin m₂))

private def mixedSortedEquiv (M : Type) [LRV.Structure M] (k m : ℕ) :
    DiamondIntegral.Section2.Mixed M k m ≃ {v : Fin k ⊕ Fin m → M // IsSorted v} where
  toFun x := ⟨mixedValues x, fun i => (x.1 i).property, fun j => (x.2 j).property⟩
  invFun v := (fun i => ⟨v.val (.inl i), v.property.1 i⟩,
    fun j => ⟨v.val (.inr j), v.property.2 j⟩)
  left_inv _ := rfl
  right_inv v := Subtype.ext (funext fun i => by cases i <;> rfl)

private theorem forall_sorted_iff {M : Type} [LRV.Structure M] {k m : ℕ}
    (P : (Fin k ⊕ Fin m → M) → Prop) :
    (∀ v : Fin k ⊕ Fin m → M, IsSorted v → P v) ↔
      ∀ x : DiamondIntegral.Section2.Mixed M k m, P (mixedValues x) := by
  let e := mixedSortedEquiv M k m
  constructor
  · intro h x
    exact h (mixedValues x) (e x).property
  · intro h v hv
    have hval : mixedValues (e.symm ⟨v, hv⟩) = v :=
      congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
    exact hval ▸ h (e.symm ⟨v, hv⟩)

private theorem existsUnique_sorted_iff {M : Type} [LRV.Structure M] {k m : ℕ}
    (P : (Fin k ⊕ Fin m → M) → Prop) :
    (∃! v : Fin k ⊕ Fin m → M, IsSorted v ∧ P v) ↔
      ∃! x : DiamondIntegral.Section2.Mixed M k m, P (mixedValues x) := by
  let e := mixedSortedEquiv M k m
  constructor
  · rintro ⟨v, ⟨hv, hPv⟩, huniq⟩
    refine ⟨e.symm ⟨v, hv⟩, ?_, ?_⟩
    · dsimp only
      have hval : mixedValues (e.symm ⟨v, hv⟩) = v :=
        congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
      rwa [hval]
    · intro x hx
      have hxeq : mixedValues x = v := huniq (mixedValues x) ⟨(e x).property, hx⟩
      apply e.injective
      exact Subtype.ext (hxeq.trans (congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)).symm)
  · rintro ⟨x, hPx, huniq⟩
    refine ⟨mixedValues x, ⟨(e x).property, hPx⟩, ?_⟩
    rintro v ⟨hv, hPv⟩
    have hval : mixedValues (e.symm ⟨v, hv⟩) = v :=
      congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
    have hPe : P (mixedValues (e.symm ⟨v, hv⟩)) := hval.symm ▸ hPv
    have hx : e.symm ⟨v, hv⟩ = x := huniq _ hPe
    calc
      v = mixedValues (e.symm ⟨v, hv⟩) := hval.symm
      _ = mixedValues x := congrArg mixedValues hx

private theorem holds_iAlls_local {K α β : Type} [LRV.Structure K] [Finite β] {ϖ : K}
    (φ : LRVpt.Formula (α ⊕ β)) (a : α → K) :
    Holds ϖ (φ.iAlls β) a ↔ ∀ t : β → K, Holds ϖ φ (Sum.elim a t) :=
  Formula.realize_iAlls

private theorem holds_iExsUnique_local {K α β : Type} [LRV.Structure K] [Finite β] {ϖ : K}
    (φ : LRVpt.Formula (α ⊕ β)) (a : α → K) :
    Holds ϖ (φ.iExsUnique β) a ↔ ∃! t : β → K, Holds ϖ φ (Sum.elim a t) :=
  Formula.realize_iExsUnique

private theorem holds_iExs_local {K α β : Type} [LRV.Structure K] [Finite β] {ϖ : K}
    (φ : LRVpt.Formula (α ⊕ β)) (a : α → K) :
    Holds ϖ (φ.iExs β) a ↔ ∃ t : β → K, Holds ϖ φ (Sum.elim a t) :=
  Formula.realize_iExs

private theorem holds_inf_local {K α : Type} [LRV.Structure K] {ϖ : K}
    (φ ψ : LRVpt.Formula α) (a : α → K) :
    Holds ϖ (φ ⊓ ψ) a ↔ Holds ϖ φ a ∧ Holds ϖ ψ a :=
  Formula.realize_inf

private theorem holds_imp_local {K α : Type} [LRV.Structure K] {ϖ : K}
    (φ ψ : LRVpt.Formula α) (a : α → K) :
    Holds ϖ (φ.imp ψ) a ↔ (Holds ϖ φ a → Holds ϖ ψ a) :=
  Formula.realize_imp

private theorem holds_relabel_local {K α β : Type} [LRV.Structure K] {ϖ : K}
    (φ : LRVpt.Formula α) (g : α → β) (a : β → K) :
    Holds ϖ (φ.relabel g) a ↔ Holds ϖ φ (a ∘ g) :=
  Formula.realize_relabel

private theorem holds_isMixedBijectionFormula_iff
    {M : Type} [LRV.Structure M] {ϖ : M} (a : Params (p + 1) q → M)
    (E₁ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)))
    (E₂ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₂)))
    (G : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂))) :
    Holds ϖ (isMixedBijectionFormula E₁ E₂ G) a ↔
      (∀ (x : DiamondIntegral.Section2.Mixed M k m₁) (y : DiamondIntegral.Section2.Mixed M k m₂),
        Holds ϖ G (Sum.elim (Sum.elim a (mixedValues x)) (mixedValues y)) →
          Holds ϖ E₁ (Sum.elim a (mixedValues x)) ∧ Holds ϖ E₂ (Sum.elim a (mixedValues y))) ∧
      (∀ x : DiamondIntegral.Section2.Mixed M k m₁,
        Holds ϖ E₁ (Sum.elim a (mixedValues x)) →
          ∃! y : DiamondIntegral.Section2.Mixed M k m₂,
            Holds ϖ G (Sum.elim (Sum.elim a (mixedValues x)) (mixedValues y))) ∧
      (∀ y : DiamondIntegral.Section2.Mixed M k m₂,
        Holds ϖ E₂ (Sum.elim a (mixedValues y)) →
          ∃! x : DiamondIntegral.Section2.Mixed M k m₁,
            Holds ϖ G (Sum.elim (Sum.elim a (mixedValues x)) (mixedValues y))) := by
  have htarget (u : Fin k ⊕ Fin m₁ → M) (v : Fin k ⊕ Fin m₂ → M) :
      Sum.elim (Sum.elim a u) v ∘ bijTargetIdx = Sum.elim a v := by
    funext i
    cases i <;> rfl
  have hswap (v : Fin k ⊕ Fin m₂ → M) (u : Fin k ⊕ Fin m₁ → M) :
      Sum.elim (Sum.elim a v) u ∘ bijSwapIdx = Sum.elim (Sum.elim a u) v := by
    funext i
    rcases i with (i | i) | i <;> rfl
  unfold isMixedBijectionFormula
  simp only [holds_inf_local, holds_iAlls_local, holds_imp_local, holds_iExsUnique_local,
    holds_relabel_local, Sum.elim_comp_inl, Sum.elim_comp_inr, htarget, hswap,
    holds_sortedFormula, and_imp, and_assoc]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro h x y hxy
      exact h (mixedValues x) (mixedValues y) (mixedSortedEquiv M k m₁ x).property
        (mixedSortedEquiv M k m₂ y).property hxy
    · intro h t₁ t₂ ht₁ ht₂ hG
      have h1 : mixedValues ((mixedSortedEquiv M k m₁).symm ⟨t₁, ht₁⟩) = t₁ :=
        congrArg Subtype.val ((mixedSortedEquiv M k m₁).apply_symm_apply ⟨t₁, ht₁⟩)
      have h2 : mixedValues ((mixedSortedEquiv M k m₂).symm ⟨t₂, ht₂⟩) = t₂ :=
        congrArg Subtype.val ((mixedSortedEquiv M k m₂).apply_symm_apply ⟨t₂, ht₂⟩)
      rw [← h1, ← h2] at hG ⊢
      exact h _ _ hG
  · rw [forall_sorted_iff]
    exact forall_congr' fun x => imp_congr_right fun _ =>
      existsUnique_sorted_iff (fun v => Holds ϖ G (Sum.elim (Sum.elim a (mixedValues x)) v))
  · rw [forall_sorted_iff]
    exact forall_congr' fun y => imp_congr_right fun _ =>
      existsUnique_sorted_iff (fun u => Holds ϖ G (Sum.elim (Sum.elim a u) (mixedValues y)))

/-- If `E₁`, `E₂`, and `G` define `D₁`, `D₂`, and the graph of a `GammaGroundBijection` `B` at `a₀`,
then `isMixedBijectionFormula E₁ E₂ G` holds at `a₀`. -/
theorem holds_isMixedBijectionFormula_of_bijection
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)}
    {ground : GammaParameters.Base (M := M)} {ϖ : M}
    {a₀ : Params (p + 1) q → M}
    {D₁ : GammaGroundDefSet hc ground (rawMixedSpace (M := M) k m₁)}
    {D₂ : GammaGroundDefSet hc ground (rawMixedSpace (M := M) k m₂)}
    (B : GammaGroundBijection D₁ D₂)
    {E₁ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁))}
    {E₂ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₂))}
    {G : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂))}
    (hE₁ : ∀ x : DiamondIntegral.Section2.Mixed M k m₁,
      x ∈ D₁.carrier ↔ Holds ϖ E₁ (Sum.elim a₀ (mixedValues x)))
    (hE₂ : ∀ y : DiamondIntegral.Section2.Mixed M k m₂,
      y ∈ D₂.carrier ↔ Holds ϖ E₂ (Sum.elim a₀ (mixedValues y)))
    (hG : ∀ (x : DiamondIntegral.Section2.Mixed M k m₁)
        (y : DiamondIntegral.Section2.Mixed M k m₂),
      Holds ϖ G (Sum.elim (Sum.elim a₀ (mixedValues x)) (mixedValues y)) ↔
        ∃ hx : x ∈ D₁.carrier, (B.map ⟨x, hx⟩).val = y) :
    Holds ϖ (isMixedBijectionFormula E₁ E₂ G) a₀ := by
  rw [holds_isMixedBijectionFormula_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨hx, hBy⟩ := (hG x y).mp hxy
    exact ⟨(hE₁ x).mp hx, (hE₂ y).mp (hBy ▸ (B.map ⟨x, hx⟩).property)⟩
  · intro x hxE
    have hx : x ∈ D₁.carrier := (hE₁ x).mpr hxE
    refine ⟨(B.map ⟨x, hx⟩).val, (hG x _).mpr ⟨hx, rfl⟩, ?_⟩
    intro y hxy
    obtain ⟨_, hBy⟩ := (hG x y).mp hxy
    exact hBy.symm
  · intro y hyE
    have hy : y ∈ D₂.carrier := (hE₂ y).mpr hyE
    obtain ⟨pt, hpt⟩ := B.bijective.2 ⟨y, hy⟩
    refine ⟨pt.val, (hG pt.val y).mpr ⟨pt.property, congrArg Subtype.val hpt⟩, ?_⟩
    intro x hxy
    obtain ⟨hx, hBy⟩ := (hG x y).mp hxy
    have heq : B.map ⟨x, hx⟩ = B.map pt := Subtype.ext hBy |>.trans hpt.symm
    exact congrArg Subtype.val (B.bijective.1 heq)

/-- Conversely, over any `PaperBase` `S` containing `ϖ` and `a`, `isMixedBijectionFormula E₁ E₂ G`
at `a` constructs a `GammaGroundBijection` between the coded mixed sets whose graph on sorted points
is given by `G`. -/
theorem exists_bijection_of_isMixedBijectionFormula
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (ϖ : M) (hϖ : ϖ ∈ S.base) (a : Params (p + 1) q → M) (ha : ∀ i, a i ∈ S.base)
    {E₁ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁))}
    {E₂ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₂))}
    {G : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂))}
    (hbij : Holds ϖ (isMixedBijectionFormula E₁ E₂ G) a) :
    ∃ B : GammaGroundBijection
        (defSetOfMixedFormula hc S ϖ hϖ a ha E₁)
        (defSetOfMixedFormula hc S ϖ hϖ a ha E₂),
      ∀ (x : DiamondIntegral.Section2.Mixed M k m₁) (y : DiamondIntegral.Section2.Mixed M k m₂),
        Holds ϖ G (Sum.elim (Sum.elim a (mixedValues x)) (mixedValues y)) ↔
          ∃ hx : x ∈ (defSetOfMixedFormula hc S ϖ hϖ a ha E₁).carrier,
            (B.map ⟨x, hx⟩).val = y := by
  let D₁ := defSetOfMixedFormula hc S ϖ hϖ a ha E₁
  let D₂ := defSetOfMixedFormula hc S ϖ hϖ a ha E₂
  obtain ⟨hdom, hfun, hinv⟩ := (holds_isMixedBijectionFormula_iff a E₁ E₂ G).mp hbij
  let f : D₁ → D₂ := fun x =>
    let hu := hfun x.val x.property
    ⟨hu.choose, (hdom x.val hu.choose hu.choose_spec.1).2⟩
  have hfGraph :
      ∀ (x : DiamondIntegral.Section2.Mixed M k m₁) (y : DiamondIntegral.Section2.Mixed M k m₂),
        Holds ϖ G (Sum.elim (Sum.elim a (mixedValues x)) (mixedValues y)) ↔
          ∃ hx : x ∈ D₁.carrier, (f ⟨x, hx⟩).val = y := by
    intro x y
    constructor
    · intro hxy
      have hx : x ∈ D₁.carrier := (hdom x y hxy).1
      exact ⟨hx, ((hfun x hx).choose_spec.2 y hxy).symm⟩
    · rintro ⟨hx, rfl⟩
      exact (hfun x hx).choose_spec.1
  have hfBij : Function.Bijective f := by
    constructor
    · intro x₁ x₂ heq
      let y : D₂ := f x₁
      have hg₁ : Holds ϖ G (Sum.elim (Sum.elim a (mixedValues x₁.val)) (mixedValues y.val)) :=
        (hfGraph x₁.val y.val).mpr ⟨x₁.property, rfl⟩
      have hg₂ : Holds ϖ G (Sum.elim (Sum.elim a (mixedValues x₂.val)) (mixedValues y.val)) :=
        (hfGraph x₂.val y.val).mpr ⟨x₂.property, congrArg Subtype.val heq.symm⟩
      have hu := hinv y.val y.property
      exact Subtype.ext ((hu.choose_spec.2 x₁.val hg₁).trans (hu.choose_spec.2 x₂.val hg₂).symm)
    · intro y
      have hu := hinv y.val y.property
      have hx : hu.choose ∈ D₁.carrier := (hdom hu.choose y.val hu.choose_spec.1).1
      refine ⟨⟨hu.choose, hx⟩, Subtype.ext ?_⟩
      obtain ⟨_, hfx⟩ := (hfGraph hu.choose y.val).mp hu.choose_spec.1
      exact hfx
  have hfDef :
      GammaGroundDefinable hc S.toGammaGroundContext.base
        ((rawMixedSpace (M := M) k m₁).prod (rawMixedSpace (M := M) k m₂))
        {z | ∃ x : D₁, x.val = z.1 ∧ (f x).val = z.2} := by
    apply (gammaGroundDefinable_iff_real S).mpr
    let Q₁ := rawMixedSpace (M := M) k m₁
    let Q₂ := rawMixedSpace (M := M) k m₂
    let Q := Q₁.prod Q₂
    change (S.base : Set M).Definable LRV
      (Q.preimage {z | ∃ x : D₁, x.val = z.1 ∧ (f x).val = z.2})
    have hpt : (S.base : Set M).Definable LRV
        {v : (Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂) → M |
          Holds ϖ G (Sum.elim (Sum.elim a (v ∘ Sum.inl)) (v ∘ Sum.inr))} := by
      let idx :
          Unit ⊕ ((Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂)) →
            S.base ⊕ ((Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂)) :=
        Sum.elim (fun _ => Sum.inl ⟨ϖ, hϖ⟩)
          (Sum.elim (Sum.elim (fun i => Sum.inl ⟨a i, ha i⟩) (Sum.inr ∘ Sum.inl))
            (Sum.inr ∘ Sum.inr))
      let ψ : LRV.Formula (Unit ⊕ ((Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂))) :=
        BoundedFormula.constantsVarsEquiv G
      refine Set.definable_iff_exists_formula_sum.mpr ⟨ψ.relabel idx, ?_⟩
      ext v
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Formula.realize_relabel]
      have hidx : Sum.elim (fun b : (S.base : Set M) => (b : M)) v ∘ idx =
          Sum.elim (fun _ : Unit => ϖ) (Sum.elim (Sum.elim a (v ∘ Sum.inl)) (v ∘ Sum.inr)) := by
        funext i
        rcases i with i | ((i | i) | i) <;> rfl
      rw [hidx]
      exact (BoundedFormula.realize_constantsVarsEquiv
        (M := Pointed M ϖ) (φ := G) (xs := Fin.elim0)).symm
    convert (Q.definable_domain (S.base : Set M)).inter hpt using 1
    ext v
    constructor
    · rintro ⟨hv, hd⟩
      refine ⟨hv, ?_⟩
      change ∃ x : D₁, x.val = (Q.decode ⟨v, hv⟩).1 ∧ (f x).val = (Q.decode ⟨v, hv⟩).2 at hd
      have hGdec : Holds ϖ G (Sum.elim (Sum.elim a (mixedValues (Q.decode ⟨v, hv⟩).1))
          (mixedValues (Q.decode ⟨v, hv⟩).2)) := by
        rw [hfGraph]
        obtain ⟨x, hx1, hx2⟩ := hd
        exact ⟨hx1 ▸ x.property, by
          have hpeq : (⟨(Q.decode ⟨v, hv⟩).1, hx1 ▸ x.property⟩ : D₁) = x := Subtype.ext hx1.symm
          rw [hpeq]
          exact hx2⟩
      have h1 : mixedValues (Q.decode ⟨v, hv⟩).1 = v ∘ Sum.inl :=
        mixedValues_decode (M := M) (n := k) (r := m₁) ⟨v ∘ Sum.inl, hv.1⟩
      have h2 : mixedValues (Q.decode ⟨v, hv⟩).2 = v ∘ Sum.inr :=
        mixedValues_decode (M := M) (n := k) (r := m₂) ⟨v ∘ Sum.inr, hv.2⟩
      rwa [h1, h2] at hGdec
    · rintro ⟨hv, hg⟩
      refine ⟨hv, ?_⟩
      change Holds ϖ G (Sum.elim (Sum.elim a (v ∘ Sum.inl)) (v ∘ Sum.inr)) at hg
      have h1 : mixedValues (Q.decode ⟨v, hv⟩).1 = v ∘ Sum.inl :=
        mixedValues_decode (M := M) (n := k) (r := m₁) ⟨v ∘ Sum.inl, hv.1⟩
      have h2 : mixedValues (Q.decode ⟨v, hv⟩).2 = v ∘ Sum.inr :=
        mixedValues_decode (M := M) (n := k) (r := m₂) ⟨v ∘ Sum.inr, hv.2⟩
      rw [← h1, ← h2] at hg
      obtain ⟨hx, hfx⟩ := (hfGraph _ _).mp hg
      exact ⟨⟨(Q.decode ⟨v, hv⟩).1, hx⟩, rfl, hfx⟩
  exact ⟨⟨⟨f, hfDef⟩, hfBij⟩, hfGraph⟩

/-! ## Cleared-denominator first-order weight formula `formWeightSpec` -/

/-- The presentations of `ω : FormCode α` at assignment `v : α → M` evaluate to `g_val : Γ M`
(matching the `form` field of `VFCode.RealizesIn`). -/
def FormPresentedAt {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (ω : FormCode α) (v : α → M) (g_val : Section2.Γ M) : Prop :=
  ∃ γ : Fin ω.r → Section2.Γ M,
    (∀ j, ∃ t : DiamondIntegral.Section2.RV M,
      (∀ t' : M, iRV t' →
        (Holds ϖ (ω.pres j).graph (Sum.elim v (fun _ => t')) ↔ t' = t.val.val)) ∧
      γ j ^ (ω.pres j).n = DiamondIntegral.Section2.rvFiniteValue t) ∧
    g_val = ∏ j, γ j

/-- Every point of a `VFCode` realization satisfies `FormPresentedAt`. -/
theorem formPresentedAt_of_vfRealizesIn
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)}
    {ground : GammaParameters.Base (M := M)} {ϖ : M}
    {A : VFCode (p + 1) q k} {a : Params (p + 1) q → M}
    {W : GammaGroundMeasuredVFData hc ground k}
    (hW : A.RealizesIn hc ground ϖ a W) (w : W.domain) :
    FormPresentedAt ϖ A.form
      (Sum.elim a (Sum.elim (fun i => (w.val.1 i).val)
        (fun j => (w.val.2 (Fin.cast hW.arity.symm j)).val)))
      (gammaGroundFormValue W.form w) :=
  hW.form w

private def rvMulT {α : Type} (t u : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.rvMul) ![t, u]

private def rvPowT {α : Type} (t : LRVpt.Term α) : ℕ → LRVpt.Term α
  | 0 => PtTerm.rvOne
  | n + 1 => rvMulT (rvPowT t n) t

private def rvProdT {α : Type} : (r : ℕ) → (Fin r → LRVpt.Term α) → LRVpt.Term α
  | 0, _ => PtTerm.rvOne
  | r + 1, t => rvMulT (t 0) (rvProdT r (t ∘ Fin.succ))

private def formDenom {α₁ α₂ : Type} (ω₁ : FormCode α₁) (ω₂ : FormCode α₂) : ℕ :=
  (∏ i, (ω₁.pres i).n) * ∏ j, (ω₂.pres j).n

private def sameRVValue {α : Type} (t u : LRVpt.Term α) : LRVpt.Formula α :=
  PtTerm.le t u ⊓ PtTerm.le u t

private def formTupleGraph {α δ : Type} (ω : FormCode α) (e : α → δ) :
    LRVpt.Formula (δ ⊕ Fin ω.r) :=
  rvSorts Sum.inr ⊓
    (Formula.iInf fun i : Fin ω.r =>
      ∼ ((Term.var (Sum.inr i)).equal PtTerm.rvZero) ⊓
        (ω.pres i).graph.relabel (Sum.elim (Sum.inl ∘ e) (fun _ => Sum.inr i)))

/-- First-order `L_RV(ϖ)`-formula expressing `ω₁(z ∘ e₁) = ω₂(z ∘ e₂) · vrv(jac(z))` by clearing
the positive presentation denominators `N = (∏ n_i)(∏ m_j)` in `RV`. -/
def formWeightSpec {α₁ α₂ δ : Type} (ω₁ : FormCode α₁) (ω₂ : FormCode α₂)
    (e₁ : α₁ → δ) (e₂ : α₂ → δ) (jac : LRVpt.Term δ) : LRVpt.Formula δ :=
  let N := formDenom ω₁ ω₂
  let g₁ := formTupleGraph ω₁ e₁
  let g₂ := formTupleGraph ω₂ (Sum.inl ∘ e₂)
  let lhs : LRVpt.Term ((δ ⊕ Fin ω₁.r) ⊕ Fin ω₂.r) :=
    rvProdT ω₁.r fun i => rvPowT (Term.var (Sum.inl (Sum.inr i))) (N / (ω₁.pres i).n)
  let rhs : LRVpt.Term ((δ ⊕ Fin ω₁.r) ⊕ Fin ω₂.r) :=
    rvMulT (rvProdT ω₂.r fun j => rvPowT (Term.var (Sum.inr j)) (N / (ω₂.pres j).n))
      (rvPowT (jac.relabel (Sum.inl ∘ Sum.inl)) N)
  ((g₁.relabel Sum.inl ⊓ g₂) ⊓ sameRVValue lhs rhs).iExs (Fin ω₂.r) |>.iExs (Fin ω₁.r)

private theorem realize_rvOneT {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (a : α → M) :
    PtTerm.rvOne.realize (M := Pointed M ϖ) a = (1 : CanonicalRV.RVSort M).val := by
  rw [RVOperations.one_val]
  exact (Term.realize_func (L := LRVpt) (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ a)
    (Sum.inl Fn.rvOne) Fin.elim0).trans
    (congrArg (Structure.funMap (L := LRV) (M := M) Fn.rvOne) (Subsingleton.elim _ _))

private theorem realize_rvZeroT {M α : Type} [LRV.Structure M]
    (ϖ : M) (a : α → M) :
    PtTerm.rvZero.realize (M := Pointed M ϖ) a = (iRVZero : M) :=
  (Term.realize_func (L := LRVpt) (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ a)
    (Sum.inl Fn.rvZero) Fin.elim0).trans
    (congrArg (Structure.funMap (L := LRV) (M := M) Fn.rvZero) (Subsingleton.elim _ _))

private theorem realize_rvMulT {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (a : α → M) (t u : LRVpt.Term α) {x y : CanonicalRV.RVSort M}
    (ht : t.realize (M := Pointed M ϖ) a = x.val)
    (hu : u.realize (M := Pointed M ϖ) a = y.val) :
    (rvMulT t u).realize (M := Pointed M ϖ) a = (x * y).val := by
  have h := Term.realize_functions_apply₂ (L := LRVpt) (M := Pointed M ϖ)
    (f := Sum.inl Fn.rvMul) (t₁ := t) (t₂ := u) (v := a)
  change (rvMulT t u).realize (M := Pointed M ϖ) a =
    iRVMul (t.realize (M := Pointed M ϖ) a) (u.realize (M := Pointed M ϖ) a) at h
  rw [h, ht, hu, RVOperations.mul_val]

private theorem realize_rvPowT {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (a : α → M) (t : LRVpt.Term α) {x : CanonicalRV.RVSort M}
    (ht : t.realize (M := Pointed M ϖ) a = x.val) (n : ℕ) :
    (rvPowT t n).realize (M := Pointed M ϖ) a = (x ^ n).val := by
  induction n with
  | zero =>
    rw [rvPowT, pow_zero]
    exact realize_rvOneT ϖ a
  | succ n ih =>
    rw [rvPowT, pow_succ]
    exact realize_rvMulT ϖ a _ _ ih ht

private theorem realize_rvProdT {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (a : α → M) {r : ℕ} (t : Fin r → LRVpt.Term α) (x : Fin r → CanonicalRV.RVSort M)
    (ht : ∀ i, (t i).realize (M := Pointed M ϖ) a = (x i).val) :
    (rvProdT r t).realize (M := Pointed M ϖ) a = (∏ i, x i).val := by
  induction r with
  | zero =>
    rw [rvProdT, Fin.prod_univ_zero]
    exact realize_rvOneT ϖ a
  | succ r ih =>
    rw [rvProdT, Fin.prod_univ_succ]
    exact realize_rvMulT ϖ a _ _ (ht 0) (ih _ _ fun i => ht i.succ)

private theorem holds_sameRVValue {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (a : α → M) (t u : LRVpt.Term α) {x y : CanonicalRV.RVSort M}
    (ht : t.realize (M := Pointed M ϖ) a = x.val)
    (hu : u.realize (M := Pointed M ϖ) a = y.val) :
    Holds ϖ (sameRVValue t u) a ↔ RVOperations.vrvHom x = RVOperations.vrvHom y := by
  have hle : Holds ϖ (sameRVValue t u) a ↔ iLe x.val y.val ∧ iLe y.val x.val := by
    rw [sameRVValue]
    refine Formula.realize_inf.trans (and_congr ?_ ?_)
    · exact (Formula.realize_rel₂ (L := LRVpt) (M := Pointed M ϖ)
        (R := Sum.inl Rel.rvLe) (t₁ := t) (t₂ := u) (v := a)).trans (by rw [ht, hu]; exact Iff.rfl)
    · exact (Formula.realize_rel₂ (L := LRVpt) (M := Pointed M ϖ)
        (R := Sum.inl Rel.rvLe) (t₁ := u) (t₂ := t) (v := a)).trans (by rw [ht, hu]; exact Iff.rfl)
  rw [hle]
  change (iLe x.val y.val ∧ iLe y.val x.val) ↔ Values.vrv x = Values.vrv y
  rw [← Values.vrv_le_iff, ← Values.vrv_le_iff, le_antisymm_iff]

private theorem holds_formTupleGraph {M α δ : Type} [LRV.Structure M]
    (ϖ : M) (ω : FormCode α) (e : α → δ) (z : δ → M) (u : Fin ω.r → M) :
    Holds ϖ (formTupleGraph ω e) (Sum.elim z u) ↔
      (∀ i, iRV (u i)) ∧
      (∀ i, u i ≠ iRVZero ∧ Holds ϖ (ω.pres i).graph (Sum.elim (z ∘ e) (fun _ => u i))) := by
  unfold formTupleGraph
  rw [holds_inf_local, holds_rvSorts]
  refine and_congr (by simp) ?_
  change Formula.Realize (M := Pointed M ϖ) (Formula.iInf _) (Sum.elim z u) ↔ _
  rw [Formula.realize_iInf]
  refine forall_congr' fun i => ?_
  rw [Formula.realize_inf, Formula.realize_not, Formula.realize_equal, Formula.realize_relabel]
  have hzero : PtTerm.rvZero.realize (M := Pointed M ϖ) (Sum.elim z u) = iRVZero :=
    realize_rvZeroT ϖ (Sum.elim z u)
  have hcomp :
      Sum.elim z u ∘ Sum.elim (Sum.inl ∘ e) (fun _ : Fin 1 => Sum.inr i) =
        Sum.elim (z ∘ e) (fun _ : Fin 1 => u i) := by
    funext x
    cases x <;> rfl
  rw [hzero, hcomp]
  rfl

private theorem formDenom_pos {α₁ α₂ : Type} (ω₁ : FormCode α₁) (ω₂ : FormCode α₂) :
    0 < formDenom ω₁ ω₂ :=
  Nat.mul_pos (Finset.prod_pos fun i _ => (ω₁.pres i).pos)
    (Finset.prod_pos fun j _ => (ω₂.pres j).pos)

private theorem formDenom_dvd_left {α₁ α₂ : Type} (ω₁ : FormCode α₁) (ω₂ : FormCode α₂)
    (i : Fin ω₁.r) : (ω₁.pres i).n ∣ formDenom ω₁ ω₂ :=
  (Finset.dvd_prod_of_mem (fun i => (ω₁.pres i).n) (Finset.mem_univ i)).trans (dvd_mul_right _ _)

private theorem formDenom_dvd_right {α₁ α₂ : Type} (ω₁ : FormCode α₁) (ω₂ : FormCode α₂)
    (j : Fin ω₂.r) : (ω₂.pres j).n ∣ formDenom ω₁ ω₂ :=
  (Finset.dvd_prod_of_mem (fun j => (ω₂.pres j).n) (Finset.mem_univ j)).trans (dvd_mul_left _ _)

private theorem prod_clear_denom {T : Type} [CommMonoid T] {α : Type}
    (ω : FormCode α) (g v : Fin ω.r → T) (N : ℕ)
    (hg : ∀ i, g i ^ (ω.pres i).n = v i) (hd : ∀ i, (ω.pres i).n ∣ N) :
    (∏ i, v i ^ (N / (ω.pres i).n)) = (∏ i, g i) ^ N := by
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← hg i, ← pow_mul, Nat.mul_div_cancel' (hd i)]

private theorem gamma_pow_lt_pow {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (m : ℕ) {a b : Section2.Γ M} (hab : a < b) : a ^ (m + 1) < b ^ (m + 1) := by
  induction m with
  | zero => simpa using hab
  | succ m ih =>
    calc
      a ^ (m + 1 + 1) = a ^ (m + 1) * a := pow_succ a (m + 1)
      _ < b ^ (m + 1) * a :=
        lt_of_le_of_ne (mul_le_mul_left ih.le a) (fun he => ih.ne (mul_right_cancel he))
      _ < b ^ (m + 1) * b :=
        lt_of_le_of_ne (mul_le_mul_right hab.le (b ^ (m + 1)))
          (fun he => hab.ne (mul_left_cancel he))
      _ = b ^ (m + 1 + 1) := (pow_succ b (m + 1)).symm

private theorem gamma_pow_injective {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {N : ℕ} (hN : 0 < N) {x y : Section2.Γ M} (h : x ^ N = y ^ N) : x = y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact ((gamma_pow_lt_pow m hxy).ne h).elim
  · rfl
  · exact ((gamma_pow_lt_pow m hyx).ne h.symm).elim

/-- Semantic equivalence of `formWeightSpec` in any model of `ACVF`: since `Γ` is torsion-free and
`γ₁ ∈ Γ` is finite (`γ₁.val ≠ 0`), `formWeightSpec` holds iff `γ₁.val = γ₂.val * vfValueHom J`. -/
theorem holds_formWeightSpec_iff
    {M α₁ α₂ δ : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {ϖ : M} (ω₁ : FormCode α₁) (ω₂ : FormCode α₂)
    (e₁ : α₁ → δ) (e₂ : α₂ → δ) (jac : LRVpt.Term δ) (z : δ → M)
    {γ₁ γ₂ : Section2.Γ M} {J : DiamondIntegral.Section2.VF M}
    (hγ₁ : FormPresentedAt ϖ ω₁ (z ∘ e₁) γ₁)
    (hγ₂ : FormPresentedAt ϖ ω₂ (z ∘ e₂) γ₂)
    (hjac : jac.realize (M := Pointed M ϖ) z = (CanonicalRV.encodedRv J).val) :
    Holds ϖ (formWeightSpec ω₁ ω₂ e₁ e₂ jac) z ↔
      γ₁.val = γ₂.val * Values.vfValueHom J := by
  classical
  obtain ⟨g₁, hg₁, hprod₁⟩ := hγ₁
  obtain ⟨g₂, hg₂, hprod₂⟩ := hγ₂
  choose t₁ ht₁_graph ht₁_pow using hg₁
  choose t₂ ht₂_graph ht₂_pow using hg₂
  let u₁₀ : Fin ω₁.r → M := fun i => (t₁ i).val.val
  let u₂₀ : Fin ω₂.r → M := fun j => (t₂ j).val.val
  have hg₁_iff (u₁ : Fin ω₁.r → M) :
      Holds ϖ (formTupleGraph ω₁ e₁) (Sum.elim z u₁) ↔ u₁ = u₁₀ := by
    rw [holds_formTupleGraph]
    constructor
    · rintro ⟨hrv, hpres⟩
      funext i
      exact (ht₁_graph i (u₁ i) (hrv i)).mp (hpres i).2
    · rintro rfl
      refine ⟨fun i => (t₁ i).val.property, fun i => ⟨fun h0 => (t₁ i).property (Subtype.ext h0),
        (ht₁_graph i (u₁₀ i) (t₁ i).val.property).mpr rfl⟩⟩
  have hg₂_iff (u₁ : Fin ω₁.r → M) (u₂ : Fin ω₂.r → M) :
      Holds ϖ (formTupleGraph ω₂ (Sum.inl ∘ e₂)) (Sum.elim (Sum.elim z u₁) u₂) ↔ u₂ = u₂₀ := by
    rw [holds_formTupleGraph]
    have hcomp : Sum.elim z u₁ ∘ (Sum.inl ∘ e₂) = z ∘ e₂ := rfl
    rw [hcomp]
    constructor
    · rintro ⟨hrv, hpres⟩
      funext j
      exact (ht₂_graph j (u₂ j) (hrv j)).mp (hpres j).2
    · rintro rfl
      refine ⟨fun j => (t₂ j).val.property, fun j => ⟨fun h0 => (t₂ j).property (Subtype.ext h0),
        (ht₂_graph j (u₂₀ j) (t₂ j).val.property).mpr rfl⟩⟩
  let N := formDenom ω₁ ω₂
  let b : (δ ⊕ Fin ω₁.r) ⊕ Fin ω₂.r → M := Sum.elim (Sum.elim z u₁₀) u₂₀
  have hspec :
      Holds ϖ (formWeightSpec ω₁ ω₂ e₁ e₂ jac) z ↔
        Holds ϖ (sameRVValue
          (rvProdT ω₁.r fun i => rvPowT (Term.var (Sum.inl (Sum.inr i))) (N / (ω₁.pres i).n))
          (rvMulT (rvProdT ω₂.r fun j => rvPowT (Term.var (Sum.inr j)) (N / (ω₂.pres j).n))
            (rvPowT (jac.relabel (Sum.inl ∘ Sum.inl)) N))) b := by
    unfold formWeightSpec
    simp only [holds_iExs_local, holds_inf_local, holds_relabel_local, Sum.elim_comp_inl,
      hg₁_iff, hg₂_iff]
    exact ⟨by rintro ⟨u₁, u₂, ⟨rfl, rfl⟩, h⟩; exact h,
      fun h => ⟨u₁₀, u₂₀, ⟨rfl, rfl⟩, h⟩⟩
  rw [hspec]
  have hlhs :
      (rvProdT ω₁.r fun i => rvPowT (Term.var (Sum.inl (Sum.inr i))) (N / (ω₁.pres i).n)).realize
        (M := Pointed M ϖ) b =
      (∏ i : Fin ω₁.r, (t₁ i).val ^ (N / (ω₁.pres i).n)).val :=
    realize_rvProdT ϖ b _ _ fun i => realize_rvPowT ϖ b _ rfl _
  have hrhs_prod :
      (rvProdT ω₂.r fun j => rvPowT (Term.var (Sum.inr j)) (N / (ω₂.pres j).n)).realize
        (M := Pointed M ϖ) b =
      (∏ j : Fin ω₂.r, (t₂ j).val ^ (N / (ω₂.pres j).n)).val :=
    realize_rvProdT ϖ b _ _ fun j => realize_rvPowT ϖ b _ rfl _
  have hjac_b :
      (jac.relabel (Sum.inl ∘ Sum.inl)).realize (M := Pointed M ϖ) b =
        (CanonicalRV.encodedRv J).val :=
    Term.realize_relabel.trans hjac
  have hrhs :
      (rvMulT (rvProdT ω₂.r fun j => rvPowT (Term.var (Sum.inr j)) (N / (ω₂.pres j).n))
        (rvPowT (jac.relabel (Sum.inl ∘ Sum.inl)) N)).realize (M := Pointed M ϖ) b =
      ((∏ j : Fin ω₂.r, (t₂ j).val ^ (N / (ω₂.pres j).n)) *
        (CanonicalRV.encodedRv J) ^ N).val :=
    realize_rvMulT ϖ b _ _ hrhs_prod (realize_rvPowT ϖ b _ hjac_b N)
  rw [holds_sameRVValue ϖ b _ _ hlhs hrhs]
  have hlhs_val :
      RVOperations.vrvHom (∏ i : Fin ω₁.r, (t₁ i).val ^ (N / (ω₁.pres i).n)) = γ₁.val ^ N := by
    rw [map_prod]
    have hp : ∀ i : Fin ω₁.r,
        RVOperations.vrvHom ((t₁ i).val ^ (N / (ω₁.pres i).n)) =
          RVOperations.vrvHom (t₁ i).val ^ (N / (ω₁.pres i).n) :=
      fun i => map_pow RVOperations.vrvHom (t₁ i).val _
    simp only [hp]
    have hpow₁ : ∀ i : Fin ω₁.r, (g₁ i).val ^ (ω₁.pres i).n = RVOperations.vrvHom (t₁ i).val :=
      fun i => (map_pow Values.gammaValHom (g₁ i) _).symm.trans (congrArg Subtype.val (ht₁_pow i))
    have hγ₁_prod : γ₁.val = ∏ i, (g₁ i).val :=
      (congrArg Subtype.val hprod₁).trans (map_prod Values.gammaValHom g₁ Finset.univ)
    rw [prod_clear_denom ω₁ (fun i => (g₁ i).val) (fun i => RVOperations.vrvHom (t₁ i).val) N
      hpow₁ (formDenom_dvd_left ω₁ ω₂), hγ₁_prod]
  have hrhs_val :
      RVOperations.vrvHom ((∏ j : Fin ω₂.r, (t₂ j).val ^ (N / (ω₂.pres j).n)) *
        (CanonicalRV.encodedRv J) ^ N) = (γ₂.val * Values.vfValueHom J) ^ N := by
    rw [map_mul, map_prod, map_pow]
    have hp : ∀ j : Fin ω₂.r,
        RVOperations.vrvHom ((t₂ j).val ^ (N / (ω₂.pres j).n)) =
          RVOperations.vrvHom (t₂ j).val ^ (N / (ω₂.pres j).n) :=
      fun j => map_pow RVOperations.vrvHom (t₂ j).val _
    simp only [hp]
    have hpow₂ : ∀ j : Fin ω₂.r, (g₂ j).val ^ (ω₂.pres j).n = RVOperations.vrvHom (t₂ j).val :=
      fun j => (map_pow Values.gammaValHom (g₂ j) _).symm.trans (congrArg Subtype.val (ht₂_pow j))
    have hγ₂_prod : γ₂.val = ∏ j, (g₂ j).val :=
      (congrArg Subtype.val hprod₂).trans (map_prod Values.gammaValHom g₂ Finset.univ)
    rw [prod_clear_denom ω₂ (fun j => (g₂ j).val) (fun j => RVOperations.vrvHom (t₂ j).val) N
      hpow₂ (formDenom_dvd_right ω₁ ω₂), hγ₂_prod, ← mul_pow]
    rfl
  rw [hlhs_val, hrhs_val]
  constructor
  · intro hpow
    have hN : 0 < N := formDenom_pos ω₁ ω₂
    have hγ₁_ne : γ₁.val ≠ (0 : Values.GammaTop (M := M)) :=
      fun h0 => γ₁.property (h0.trans Values.infinity_eq_zero.symm)
    have hprod_ne_zero : γ₂.val * Values.vfValueHom J ≠ (0 : Values.GammaTop (M := M)) := by
      intro h0
      rw [h0, zero_pow hN.ne'] at hpow
      exact pow_ne_zero N hγ₁_ne hpow
    have hprod_ne_inf : γ₂.val * Values.vfValueHom J ≠ Values.infinity :=
      fun hinf => hprod_ne_zero (hinf.trans Values.infinity_eq_zero)
    let δ : Section2.Γ M := ⟨γ₂.val * Values.vfValueHom J, hprod_ne_inf⟩
    have hpowΓ : γ₁ ^ N = δ ^ N := by
      apply Subtype.ext
      have h1 : (γ₁ ^ N).val = γ₁.val ^ N := map_pow Values.gammaValHom γ₁ N
      have h2 : (δ ^ N).val = δ.val ^ N := map_pow Values.gammaValHom δ N
      exact h1.trans (hpow.trans h2.symm)
    exact congrArg Subtype.val (gamma_pow_injective hN hpowΓ)
  · intro heq
    rw [heq]

/-- Degree-zero specialization (`jac = PtTerm.rvOne`, `J = 1`): `formWeightSpec` holds iff
`γ₁ = γ₂` in `Γ M`. -/
theorem holds_formWeightSpec_one_iff
    {M α₁ α₂ δ : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
    {ϖ : M} (ω₁ : FormCode α₁) (ω₂ : FormCode α₂)
    (e₁ : α₁ → δ) (e₂ : α₂ → δ) (z : δ → M)
    {γ₁ γ₂ : Section2.Γ M}
    (hγ₁ : FormPresentedAt ϖ ω₁ (z ∘ e₁) γ₁)
    (hγ₂ : FormPresentedAt ϖ ω₂ (z ∘ e₂) γ₂) :
    Holds ϖ (formWeightSpec ω₁ ω₂ e₁ e₂ PtTerm.rvOne) z ↔ γ₁ = γ₂ := by
  have hjac : PtTerm.rvOne.realize (M := Pointed M ϖ) z =
      (CanonicalRV.encodedRv (1 : DiamondIntegral.Section2.VF M)).val := by
    have h1 : PtTerm.rvOne.realize (M := Pointed M ϖ) z = (iRVOne : M) :=
      (Term.realize_func (L := LRVpt) (M := Pointed M ϖ)
        (Section2.Pointed.mk ϖ ∘ z) (Sum.inl Fn.rvOne) Fin.elim0).trans
        (congrArg (Structure.funMap (L := LRV) (M := M) Fn.rvOne) (Subsingleton.elim _ _))
    exact h1.trans (RVCalc.rv_one hM).symm
  rw [holds_formWeightSpec_iff ω₁ ω₂ e₁ e₂ PtTerm.rvOne z hγ₁ hγ₂ hjac,
    show Values.vfValueHom (1 : DiamondIntegral.Section2.VF M) = 1 from map_one Values.vfValueHom,
    mul_one]
  exact Subtype.ext_iff.symm

end SpecializingHK.PaperI.Section6
