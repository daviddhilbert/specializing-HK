import SpecializingHK.PaperIII.Section4.RationalGraphsAux1
import FubiniTheorems.Prerequisites.Grothendieck.ACFDefinableRationalValues
import HilbertMathlib.Foundation.ModelTheory.FiniteFormulaCovers
import HilbertMathlib.Foundation.ModelTheory.NamedPolynomialTerms
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.ModelTheory.Definability
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Paper III, Section 4: model theory of `(𝕂, k)` and finite rational graph covers

This auxiliary file generalizes the model-theoretic compactness and rational-cover machinery of
Fubini-theorems from `ℂ` to an arbitrary algebraically closed field `𝕂` of characteristic zero
with a parameter field `k`:

* `KDef`: `k`-definable subsets of `𝕂^ι` in the language of rings.
* `ParamModels`: models of the complete theory of `𝕂` in `Language.ring[[k]]`, equipped with their
  algebraically closed characteristic-zero field structure and canonical `k`-algebra structure.
* `rationalGraphFormula`: the first-order formula in `Language.ring[[k]]` expressing `q(x) ≠ 0`
  and `y * q(x) = p(x)`.
* `graph_finite_rational_cover`, `scalar_graph_finite_rational_cover`,
  `definable_scalar_graph_finite_rational_cover`, `definable_graph_finite_rational_cover`,
  `definable_graph_finite_common_denominator_cover`, and `definable_bijection_finite_rational_cover`.

Source notice: parts of this file are adapted, and generalized from `ℂ` to arbitrary fields, from the
Fubini-theorems library (pinned in `lake-manifest.json`), modules `FubiniTheorems.Decomposition.ComplexElementaryModels`, `UniqueGraphSentences`,
`CommonRationalDenominators` and `DefinableRationalGraphs`.
That library is distributed under the MIT License, Copyright (c) 2026 Yimu Yin; the permission notice
is in its `LICENSE` file.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SpecializingHK.PaperIII.Section4

open Classical FirstOrder FirstOrder.Language FirstOrder.Ring
open scoped BigOperators

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- `k`-definable subsets of `𝕂^ι` in the language of rings. -/
def KDef (k : Type) {𝕂 : Type} [Field k] [Field 𝕂] [Algebra k 𝕂] {ι : Type}
    (X : Set (ι → 𝕂)) : Prop :=
  (Set.range (algebraMap k 𝕂)).Definable Language.ring X

/-! ### Models of the complete theory of `𝕂` with constants for `k` -/

namespace ParamModels

variable (k 𝕂 : Type) [Field k] [Field 𝕂] [Algebra k 𝕂]

/-- The `constantsOn k`-structure on `𝕂` interpreting each constant `c : k` by `algebraMap k 𝕂 c`. -/
@[instance_reducible]
def baseConstantsStructure : (Language.constantsOn k).Structure 𝕂 :=
  Language.constantsOn.structure (algebraMap k 𝕂)

attribute [local instance] baseConstantsStructure

/-- The complete theory of `𝕂` in the language of rings augmented by constants for `k`. -/
abbrev theory : (Language.ring[[k]]).Theory := (Language.ring[[k]]).completeTheory 𝕂

/-- A model of the complete theory of `𝕂` with constants for `k`. -/
abbrev Model := Theory.ModelType.{0, 0, 0} (theory k 𝕂)

/-- `𝕂` itself viewed as a model of `ParamModels.theory k 𝕂`. -/
def baseModel : Model k 𝕂 := Theory.ModelType.of (theory k 𝕂) 𝕂

/-- The reduct of a model `M` to the pure language of rings. -/
@[instance_reducible]
def ringStructure (M : Model k 𝕂) : Language.ring.Structure M :=
  (Language.ring.lhomWithConstants k).reduct M

attribute [local instance] ringStructure

variable [IsAlgClosed 𝕂] [CharZero 𝕂]

/-- Every model of `ParamModels.theory k 𝕂` is a model of `Theory.ACF 0`. -/
theorem acfModel (M : Model k 𝕂) : M ⊨ Theory.ACF 0 := by
  have hK : 𝕂 ⊨ (Language.ring.lhomWithConstants k).onTheory (Theory.ACF 0) :=
    (LHom.onTheory_model _ _).mpr inferInstance
  have hs : (Language.ring.lhomWithConstants k).onTheory (Theory.ACF 0) ⊆ theory k 𝕂 :=
    Theory.model_iff_subset_completeTheory.mp hK
  have hM : M ⊨ (Language.ring.lhomWithConstants k).onTheory (Theory.ACF 0) :=
    Theory.Model.mono inferInstance hs
  exact (LHom.onTheory_model _ _).mp hM

attribute [local instance] acfModel

/-- Every model of `ParamModels.theory k 𝕂` satisfies the field axioms. -/
theorem fieldModel (M : Model k 𝕂) : M ⊨ Theory.field :=
  FirstOrder.Field.modelField_of_modelACF 0 M

attribute [local instance] fieldModel

/-- The `Field` structure induced on a model `M` from its first-order structure. -/
@[instance_reducible]
def fieldStructure (M : Model k 𝕂) : Field M := FirstOrder.Field.fieldOfModelField M

attribute [local instance] fieldStructure

/-- Compatibility of the first-order ring structure and `Field` structure on `M`. -/
@[instance_reducible]
def compatibleRing (M : Model k 𝕂) : CompatibleRing M :=
  FirstOrder.Field.compatibleRingOfModelField M

attribute [local instance] compatibleRing

/-- Every model of `ParamModels.theory k 𝕂` satisfies `Theory.fieldOfChar 0`. -/
theorem fieldCharModel (M : Model k 𝕂) : M ⊨ Theory.fieldOfChar 0 :=
  Theory.Model.mono (acfModel k 𝕂 M) Set.subset_union_left

attribute [local instance] fieldCharModel

/-- Every model of `ParamModels.theory k 𝕂` has characteristic zero. -/
theorem characteristicZero (M : Model k 𝕂) : CharZero M := by
  have : CharP M 0 := FirstOrder.Field.charP_of_model_fieldOfChar 0 M
  exact CharP.charP_to_charZero M

attribute [local instance] characteristicZero

/-- Every model of `ParamModels.theory k 𝕂` is algebraically closed. -/
theorem algebraicallyClosed (M : Model k 𝕂) : IsAlgClosed M :=
  FirstOrder.Field.isAlgClosed_of_model_ACF 0 M

attribute [local instance] algebraicallyClosed

/-- The canonical ring homomorphism `k →+* M` sending each element of `k` to its constant
interpretation in `M`. -/
def coefficientHom (M : Model k 𝕂) : k →+* M where
  toFun a := ((Language.ring.con a : (Language.ring[[k]]).Constants) : M)
  map_zero' := by
    let φ : (Language.ring[[k]]).Sentence :=
      (Constants.term (Language.ring.con (0 : k))).equal
        ((Language.ring.lhomWithConstants k).onTerm (0 : Language.ring.Term Empty))
    have hK : 𝕂 ⊨ φ := by
      simp [φ, Sentence.Realize, LHom.realize_onTerm]
      change algebraMap k 𝕂 0 = 0
      exact map_zero _
    have hM : M ⊨ φ := (realize_iff_of_model_completeTheory 𝕂 M φ).mpr hK
    simpa [φ, Sentence.Realize, LHom.realize_onTerm] using hM
  map_one' := by
    let φ : (Language.ring[[k]]).Sentence :=
      (Constants.term (Language.ring.con (1 : k))).equal
        ((Language.ring.lhomWithConstants k).onTerm (1 : Language.ring.Term Empty))
    have hK : 𝕂 ⊨ φ := by
      simp [φ, Sentence.Realize, LHom.realize_onTerm]
      change algebraMap k 𝕂 1 = 1
      exact map_one _
    have hM : M ⊨ φ := (realize_iff_of_model_completeTheory 𝕂 M φ).mpr hK
    simpa [φ, Sentence.Realize, LHom.realize_onTerm] using hM
  map_add' a b := by
    let φ : (Language.ring[[k]]).Sentence :=
      (Constants.term (Language.ring.con (a + b))).equal
        (Term.func (Sum.inl FirstOrder.Ring.addFunc)
          ![Constants.term (Language.ring.con a), Constants.term (Language.ring.con b)])
    have hK : 𝕂 ⊨ φ := by
      change algebraMap k 𝕂 (a + b) = algebraMap k 𝕂 a + algebraMap k 𝕂 b
      exact map_add _ a b
    have hM : M ⊨ φ := (realize_iff_of_model_completeTheory 𝕂 M φ).mpr hK
    simpa [φ, Sentence.Realize, Term.realize_func, Language.withConstants_funMap_sumInl] using hM
  map_mul' a b := by
    let φ : (Language.ring[[k]]).Sentence :=
      (Constants.term (Language.ring.con (a * b))).equal
        (Term.func (Sum.inl FirstOrder.Ring.mulFunc)
          ![Constants.term (Language.ring.con a), Constants.term (Language.ring.con b)])
    have hK : 𝕂 ⊨ φ := by
      change algebraMap k 𝕂 (a * b) = algebraMap k 𝕂 a * algebraMap k 𝕂 b
      exact map_mul _ a b
    have hM : M ⊨ φ := (realize_iff_of_model_completeTheory 𝕂 M φ).mpr hK
    simpa [φ, Sentence.Realize, Term.realize_func, Language.withConstants_funMap_sumInl] using hM

/-- The `k`-algebra structure on a model `M` induced by `coefficientHom`. -/
@[instance_reducible]
def algebra (M : Model k 𝕂) : Algebra k M := (coefficientHom k 𝕂 M).toAlgebra

/-- The homomorphism `coefficientHom` interprets each `c : k` by its constant symbol in `M`. -/
theorem coefficientHom_constant (M : Model k 𝕂) (c : k) :
    coefficientHom k 𝕂 M c = ((Language.ring.con c : (Language.ring[[k]]).Constants) : M) := rfl

/-- Converting constants of a `Language.ring[[k]]`-formula into free variables indexed by `k`. -/
def coefficientFormula {α : Type} (φ : (Language.ring[[k]]).Formula α) :
    Language.ring.Formula (k ⊕ α) :=
  BoundedFormula.constantsVarsEquiv φ

/-- Realizing `coefficientFormula φ` at `Sum.elim (coefficientHom M) v` is equivalent to realizing
`φ` at `v`. -/
theorem coefficientFormula_realize (M : Model k 𝕂) {α : Type}
    (φ : (Language.ring[[k]]).Formula α) (v : α → M) :
    (coefficientFormula k φ).Realize (Sum.elim (coefficientHom k 𝕂 M) v) ↔ φ.Realize v := by
  have he : (coefficientHom k 𝕂 M : k → M) =
      fun c => ((Language.ring.con c : (Language.ring[[k]]).Constants) : M) :=
    funext (coefficientHom_constant k 𝕂 M)
  simp only [coefficientFormula, Formula.Realize]
  rw [he]
  exact BoundedFormula.realize_constantsVarsEquiv

end ParamModels

/-! ### Named formulas, polynomial zero sets, and `KDef` -/

section NamedFormulas

variable {k 𝕂 : Type} [Field k] [Field 𝕂] [Algebra k 𝕂]

attribute [local instance] ParamModels.baseConstantsStructure

/-- Every `k`-definable subset of `𝕂^α` is realized by a formula in `Language.ring[[k]]`. -/
theorem kdef_named_formula {α : Type} {X : Set (α → 𝕂)} (hX : KDef k X) :
    ∃ φ : (Language.ring[[k]]).Formula α, ∀ v, v ∈ X ↔ φ.Realize v := by
  obtain ⟨ψ, rfl⟩ := hX
  let g : ↥(Set.range (algebraMap k 𝕂)) → k := fun c => Classical.choose c.property
  have hg : algebraMap k 𝕂 ∘ g = Subtype.val := funext fun c => Classical.choose_spec c.property
  have : (LHom.constantsOnMap g).IsExpansionOn 𝕂 := constantsOnMap_isExpansionOn hg
  have : (Language.ring.lhomWithConstantsMap g).IsExpansionOn 𝕂 :=
    LHom.sumMap_isExpansionOn _ _ _
  refine ⟨(Language.ring.lhomWithConstantsMap g).onFormula ψ, ?_⟩
  intro v
  exact (LHom.realize_onFormula _ _).symm

/-- Every formula in `Language.ring[[k]]` defines a `k`-definable subset of `𝕂^α`. -/
theorem named_formula_kdef {α : Type} (φ : (Language.ring[[k]]).Formula α) :
    KDef k {v : α → 𝕂 | φ.Realize v} := by
  let f : k → ↥(Set.range (algebraMap k 𝕂)) := fun c => ⟨algebraMap k 𝕂 c, ⟨c, rfl⟩⟩
  have : (LHom.constantsOnMap f).IsExpansionOn 𝕂 := constantsOnMap_isExpansionOn rfl
  have : (Language.ring.lhomWithConstantsMap f).IsExpansionOn 𝕂 :=
    LHom.sumMap_isExpansionOn _ _ _
  refine ⟨(Language.ring.lhomWithConstantsMap f).onFormula φ, ?_⟩
  ext v
  exact (LHom.realize_onFormula _ _).symm

/-- The zero locus in `𝕂^α` of a polynomial with coefficients in `k` is `k`-definable. -/
theorem polynomial_zeroSet_kdef {α : Type} (p : MvPolynomial α k) :
    KDef k {v : α → 𝕂 | MvPolynomial.aeval v p = 0} := by
  have h := named_formula_kdef (k := k) (𝕂 := 𝕂)
    ((DiamondIntegral.Section5.namedPolynomialTerm p).equal
      (DiamondIntegral.Section5.namedPolynomialTerm 0))
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq, Formula.realize_equal, MvPolynomial.aeval_def,
    DiamondIntegral.Section5.namedPolynomialTerm_realize p 𝕂 (algebraMap k 𝕂) (fun _ => rfl),
    DiamondIntegral.Section5.namedPolynomialTerm_realize (0 : MvPolynomial α k) 𝕂
      (algebraMap k 𝕂) (fun _ => rfl),
    MvPolynomial.eval₂_zero]

/-- The rational-equation locus `rationalTupleEquationSet p q` is `k`-definable. -/
theorem rationalTupleEquationSet_kdef {n m : ℕ}
    (p : Fin m → MvPolynomial (Fin n) k) (q : MvPolynomial (Fin n) k) :
    KDef k (rationalTupleEquationSet (𝕂 := 𝕂) p q) := by
  have hq := (polynomial_zeroSet_kdef (k := k) (𝕂 := 𝕂)
    (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m) q)).compl
  have hp (j : Fin m) := polynomial_zeroSet_kdef (k := k) (𝕂 := 𝕂)
    (MvPolynomial.X (Sum.inr j) * MvPolynomial.rename Sum.inl q - MvPolynomial.rename Sum.inl (p j))
  have h := hq.inter (Set.definable_iInter_of_finite hp)
  unfold KDef
  convert h using 1
  ext v
  simp only [rationalTupleEquationSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
    Set.mem_iInter, MvPolynomial.aeval_def, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, sub_eq_zero]
  rfl

end NamedFormulas

/-! ### Rational graph formulas and uniqueness sentences -/

section RationalGraphFormulas

/-- The formula in `Language.ring[[k]]` expressing `q(x) ≠ 0 ∧ y * q(x) = p(x)` for a scalar
rational function `p / q` with coefficients in `k`. -/
def rationalGraphFormula {k : Type} [CommRing k] {n : ℕ} (p q : MvPolynomial (Fin n) k) :
    (Language.ring[[k]]).Formula (Fin n ⊕ Fin 1) :=
  ((DiamondIntegral.Section5.namedPolynomialTerm (MvPolynomial.rename Sum.inl q)).equal
    (DiamondIntegral.Section5.namedPolynomialTerm (0 : MvPolynomial (Fin n ⊕ Fin 1) k))).not ⊓
  ((DiamondIntegral.Section5.namedPolynomialTerm
      (MvPolynomial.X (.inr 0) * MvPolynomial.rename Sum.inl q -
        MvPolynomial.rename Sum.inl p)).equal
    (DiamondIntegral.Section5.namedPolynomialTerm 0))

/-- Semantics of `rationalGraphFormula p q` in any compatible target ring `K` with a coefficient
ring homomorphism `c : k →+* K` agreeing with the constant symbols. -/
theorem rationalGraphFormula_realize {k : Type} [CommRing k] {n : ℕ}
    (p q : MvPolynomial (Fin n) k)
    (K : Type) [CommRing K] [CompatibleRing K] [(Language.ring[[k]]).Structure K]
    [(Language.ring.lhomWithConstants k).IsExpansionOn K] (c : k →+* K)
    (hc : ∀ a, c a = ((Language.ring.con a : (Language.ring[[k]]).Constants) : K))
    (x : Fin n → K) (y : K) :
    (rationalGraphFormula p q).Realize (Sum.elim x (fun _ => y)) ↔
      q.eval₂ c x ≠ 0 ∧ y * q.eval₂ c x = p.eval₂ c x := by
  have hterm (P : MvPolynomial (Fin n ⊕ Fin 1) k) :
      (DiamondIntegral.Section5.namedPolynomialTerm P).realize (Sum.elim x (fun _ => y)) =
        P.eval₂ c (Sum.elim x (fun _ => y)) :=
    DiamondIntegral.Section5.namedPolynomialTerm_realize P K c hc _
  simp only [rationalGraphFormula, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    hterm, MvPolynomial.eval₂_zero, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_rename, Sum.elim_comp_inl, Sum.elim_inr, sub_eq_zero]

/-- Formula expressing that two outputs for the same input tuple coincide. -/
def uniqueOutputFormula {L : Language} {n : ℕ} (φ : L.Formula (Fin n ⊕ Fin 1)) :
    L.Formula (Fin n ⊕ Fin 2) :=
  ((φ.relabel (Sum.map id (fun _ => (0 : Fin 2)))) ⊓
    (φ.relabel (Sum.map id (fun _ => (1 : Fin 2))))).imp
      ((Term.var (.inr 0) : L.Term (Fin n ⊕ Fin 2)).equal (.var (.inr 1)))

/-- Sentence expressing that `φ` defines a single-valued graph. -/
def uniqueOutputSentence {L : Language} {n : ℕ} (φ : L.Formula (Fin n ⊕ Fin 1)) : L.Sentence :=
  ((uniqueOutputFormula φ).relabel
    (Sum.inr : Fin n ⊕ Fin 2 → Empty ⊕ (Fin n ⊕ Fin 2))).iAlls (Fin n ⊕ Fin 2)

/-- Realization of `uniqueOutputFormula`. -/
theorem uniqueOutputFormula_realize {L : Language} {n : ℕ} (φ : L.Formula (Fin n ⊕ Fin 1))
    (M : Type*) [L.Structure M] (v : Fin n ⊕ Fin 2 → M) :
    (uniqueOutputFormula φ).Realize v ↔
      (φ.Realize (Sum.elim (fun i => v (.inl i)) (fun _ => v (.inr 0))) ∧
        φ.Realize (Sum.elim (fun i => v (.inl i)) (fun _ => v (.inr 1)))) →
        v (.inr 0) = v (.inr 1) := by
  simp only [uniqueOutputFormula, Formula.realize_imp, Formula.realize_inf, Formula.realize_relabel,
    Formula.realize_equal, Term.realize_var]
  have h0 : v ∘ Sum.map id (fun _ : Fin 1 => (0 : Fin 2)) =
      Sum.elim (fun i => v (.inl i)) (fun _ => v (.inr 0)) := by funext i; cases i <;> rfl
  have h1 : v ∘ Sum.map id (fun _ : Fin 1 => (1 : Fin 2)) =
      Sum.elim (fun i => v (.inl i)) (fun _ => v (.inr 1)) := by funext i; cases i <;> rfl
  rw [h0, h1]

/-- Realization of `uniqueOutputSentence`. -/
theorem uniqueOutputSentence_realize {L : Language} {n : ℕ} (φ : L.Formula (Fin n ⊕ Fin 1))
    (M : Type*) [L.Structure M] :
    M ⊨ uniqueOutputSentence φ ↔ ∀ (x : Fin n → M) (y z : M),
      φ.Realize (Sum.elim x (fun _ => y)) → φ.Realize (Sum.elim x (fun _ => z)) → y = z := by
  have hrow : M ⊨ uniqueOutputSentence φ ↔
      ∀ v : Fin n ⊕ Fin 2 → M, (uniqueOutputFormula φ).Realize v := by
    simp only [uniqueOutputSentence, Sentence.Realize, Formula.realize_iAlls,
      Formula.realize_relabel, Function.comp_def, Sum.elim_inr]
  rw [hrow]
  simp_rw [uniqueOutputFormula_realize]
  constructor
  · intro h x y z hy hz
    let v : Fin n ⊕ Fin 2 → M := Sum.elim x ![y, z]
    have hv := h v
    change (φ.Realize (Sum.elim x (fun _ => y)) ∧ φ.Realize (Sum.elim x (fun _ => z))) → y = z at hv
    exact hv ⟨hy, hz⟩
  · intro h v hv
    exact h (fun i => v (.inl i)) (v (.inr 0)) (v (.inr 1)) hv.1 hv.2

end RationalGraphFormulas

/-! ### Finite rational covers via compactness -/

section RationalCovers

variable {k 𝕂 : Type} [Field k] [Field 𝕂] [IsAlgClosed 𝕂] [CharZero 𝕂] [Algebra k 𝕂]

attribute [local instance] ParamModels.baseConstantsStructure ParamModels.ringStructure
  ParamModels.acfModel ParamModels.fieldModel ParamModels.fieldStructure
  ParamModels.compatibleRing ParamModels.characteristicZero
  ParamModels.algebraicallyClosed ParamModels.algebra

omit [IsAlgClosed 𝕂] [CharZero 𝕂] in
/-- Single-valuedness of a `Language.ring[[k]]`-formula transfers from `𝕂` to every model of
`ParamModels.theory k 𝕂`. -/
theorem graph_unique_in_model {n : ℕ} (φ : (Language.ring[[k]]).Formula (Fin n ⊕ Fin 1))
    (hφ : ∀ (x : Fin n → 𝕂) (y z : 𝕂), φ.Realize (Sum.elim x (fun _ => y)) →
      φ.Realize (Sum.elim x (fun _ => z)) → y = z)
    (M : ParamModels.Model k 𝕂) :
    ∀ (x : Fin n → M) (y z : M), φ.Realize (Sum.elim x (fun _ => y)) →
      φ.Realize (Sum.elim x (fun _ => z)) → y = z := by
  have hK : 𝕂 ⊨ uniqueOutputSentence φ := (uniqueOutputSentence_realize φ 𝕂).mpr hφ
  have hM : M ⊨ uniqueOutputSentence φ := (realize_iff_of_model_completeTheory 𝕂 M _).mpr hK
  exact (uniqueOutputSentence_realize φ M).mp hM

/-- In every model `M` of `ParamModels.theory k 𝕂`, the unique output of a `k`-definable relation
is a rational function of its inputs with coefficients in `k`. -/
theorem model_graph_rational (M : ParamModels.Model k 𝕂) {n : ℕ}
    (φ : (Language.ring[[k]]).Formula (Fin n ⊕ Fin 1)) (x : Fin n → M) (y : M)
    (hxy : φ.Realize (Sum.elim x (fun _ => y)))
    (hu : ∀ z : M, φ.Realize (Sum.elim x (fun _ => z)) → z = y) :
    ∃ p q : MvPolynomial (Fin n) k,
      p.eval₂ (ParamModels.coefficientHom k 𝕂 M) x /
        q.eval₂ (ParamModels.coefficientHom k 𝕂 M) x = y ∧
      q.eval₂ (ParamModels.coefficientHom k 𝕂 M) x ≠ 0 := by
  let F := IntermediateField.adjoin k (Set.range x)
  let c : k → F.toSubfield := fun a => ⟨ParamModels.coefficientHom k 𝕂 M a, F.algebraMap_mem a⟩
  let R : Set (Fin n ⊕ Fin 1 → M) := {v | φ.Realize v}
  let ψ : Language.ring.Formula (F.toSubfield ⊕ (Fin n ⊕ Fin 1)) :=
    (ParamModels.coefficientFormula k φ).relabel (Sum.map c id)
  have hR : (F.toSubfield : Set M).Definable Language.ring R := by
    apply Set.definable_iff_exists_formula_sum.mpr
    refine ⟨ψ, ?_⟩
    ext v
    have he : ψ.Realize (Sum.elim Subtype.val v) ↔ φ.Realize v := by
      simp only [ψ, Formula.realize_relabel]
      have hfun : Sum.elim Subtype.val v ∘ Sum.map c id =
          Sum.elim (ParamModels.coefficientHom k 𝕂 M) v := by
        funext i
        cases i <;> rfl
      rw [hfun]
      exact ParamModels.coefficientFormula_realize k 𝕂 M φ v
    exact he.symm
  have hy := DiamondIntegral.Section3.acf_definable_graph_value_mem_adjoin F.toSubfield R hR x y hxy hu
  have hle : IntermediateField.adjoin F.toSubfield (Set.range x) ≤ ⊥ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨i, rfl⟩
    apply IntermediateField.mem_bot.mpr
    exact ⟨⟨x i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩, rfl⟩
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp (hle hy)
  have hyF : y ∈ F := ha ▸ a.property
  by_cases hz : y = 0
  · exact ⟨0, 1, by simp [hz], by simp⟩
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_range_iff k x y).mp hyF
  refine ⟨p, q, hpq.symm, ?_⟩
  intro hq
  exact hz (by
    rw [hpq]
    change p.eval₂ (ParamModels.coefficientHom k 𝕂 M) x /
      q.eval₂ (ParamModels.coefficientHom k 𝕂 M) x = 0
    rw [hq, div_zero])

/-- Uniform finite rational cover of a single-valued `Language.ring[[k]]`-graph across all models
of `ParamModels.theory k 𝕂`. -/
theorem graph_finite_rational_cover {n : ℕ}
    (φ : (Language.ring[[k]]).Formula (Fin n ⊕ Fin 1))
    (hu : ∀ (x : Fin n → 𝕂) (y z : 𝕂), φ.Realize (Sum.elim x (fun _ => y)) →
      φ.Realize (Sum.elim x (fun _ => z)) → y = z) :
    ∃ s : Finset (MvPolynomial (Fin n) k × MvPolynomial (Fin n) k),
      ∀ (M : ParamModels.Model k 𝕂) (x : Fin n → M) (y : M),
        φ.Realize (Sum.elim x (fun _ => y)) →
          ∃ pq ∈ s, (rationalGraphFormula pq.1 pq.2).Realize (Sum.elim x (fun _ => y)) := by
  have hcover (M : ParamModels.Model k 𝕂) (v : Fin n ⊕ Fin 1 → M) (hφ : φ.Realize v) :
      ∃ pq : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k,
        (rationalGraphFormula pq.1 pq.2).Realize v := by
    let x : Fin n → M := fun i => v (.inl i)
    let y := v (.inr 0)
    have hv : Sum.elim x (fun _ : Fin 1 => y) = v := by
      funext i
      cases i with
      | inl i => rfl
      | inr j => exact congrArg (fun l => v (.inr l)) (Subsingleton.elim 0 j)
    have hxy : φ.Realize (Sum.elim x (fun _ => y)) := by rw [hv]; exact hφ
    have hUnique (z : M) (hz : φ.Realize (Sum.elim x (fun _ => z))) : z = y :=
      graph_unique_in_model φ hu M x z y hz hxy
    obtain ⟨p, q, hpq, hq⟩ := model_graph_rational M φ x y hxy hUnique
    have hψ : (rationalGraphFormula p q).Realize (Sum.elim x (fun _ => y)) :=
      (rationalGraphFormula_realize p q M (ParamModels.coefficientHom k 𝕂 M)
        (ParamModels.coefficientHom_constant k 𝕂 M) x y).mpr ⟨hq, ((div_eq_iff hq).mp hpq).symm⟩
    exact ⟨(p, q), hv ▸ hψ⟩
  obtain ⟨s, hs⟩ := DiamondIntegral.Section5.finite_formula_cover (ParamModels.theory k 𝕂) φ
    (fun pq : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k => rationalGraphFormula pq.1 pq.2)
    hcover
  exact ⟨s, fun M x y hxy => hs M (Sum.elim x (fun _ => y)) hxy⟩

/-- Finite rational cover in `𝕂` of a single-valued scalar graph defined by a formula over `k`. -/
theorem scalar_graph_finite_rational_cover {n : ℕ}
    (φ : (Language.ring[[k]]).Formula (Fin n ⊕ Fin 1))
    (hu : ∀ (x : Fin n → 𝕂) (y z : 𝕂), φ.Realize (Sum.elim x (fun _ => y)) →
      φ.Realize (Sum.elim x (fun _ => z)) → y = z) :
    ∃ s : Finset (MvPolynomial (Fin n) k × MvPolynomial (Fin n) k),
      ∀ (x : Fin n → 𝕂) (y : 𝕂), φ.Realize (Sum.elim x (fun _ => y)) →
        ∃ pq ∈ s, MvPolynomial.aeval x pq.2 ≠ 0 ∧
          y * MvPolynomial.aeval x pq.2 = MvPolynomial.aeval x pq.1 := by
  obtain ⟨s, hs⟩ := graph_finite_rational_cover φ hu
  let M : ParamModels.Model k 𝕂 := ParamModels.baseModel k 𝕂
  refine ⟨s, ?_⟩
  intro x y hxy
  obtain ⟨pq, hpq, hψ⟩ := hs M x y hxy
  refine ⟨pq, hpq, ?_⟩
  simpa only [MvPolynomial.aeval_def] using
    (rationalGraphFormula_realize pq.1 pq.2 𝕂 (algebraMap k 𝕂) (fun _ => rfl) x y).mp hψ

/-- Finite rational cover of a single-valued `k`-definable scalar graph in `𝕂`. -/
theorem definable_scalar_graph_finite_rational_cover {n : ℕ}
    (G : Set (Fin n ⊕ Fin 1 → 𝕂)) (hG : KDef k G)
    (hu : ∀ (x : Fin n → 𝕂) (y z : 𝕂), Sum.elim x (fun _ => y) ∈ G →
      Sum.elim x (fun _ => z) ∈ G → y = z) :
    ∃ s : Finset (MvPolynomial (Fin n) k × MvPolynomial (Fin n) k),
      ∀ (x : Fin n → 𝕂) (y : 𝕂), Sum.elim x (fun _ => y) ∈ G →
        ∃ pq ∈ s, MvPolynomial.aeval x pq.2 ≠ 0 ∧
          y * MvPolynomial.aeval x pq.2 = MvPolynomial.aeval x pq.1 := by
  obtain ⟨φ, hφ⟩ := kdef_named_formula hG
  obtain ⟨s, hs⟩ := scalar_graph_finite_rational_cover φ
    (fun x y z hy hz => hu x y z ((hφ _).mpr hy) ((hφ _).mpr hz))
  exact ⟨s, fun x y hy => hs x y ((hφ _).mp hy)⟩

/-- The `j`-th output coordinate graph extracted from a multi-output graph `G`. -/
def scalarCoordinateGraph {n m : ℕ} (G : Set (Fin n ⊕ Fin m → 𝕂)) (j : Fin m) :
    Set (Fin n ⊕ Fin 1 → 𝕂) :=
  {v | ∃ y : Fin m → 𝕂, Sum.elim (fun i => v (.inl i)) y ∈ G ∧ y j = v (.inr 0)}

omit [IsAlgClosed 𝕂] [CharZero 𝕂] in
/-- Each coordinate projection `scalarCoordinateGraph G j` of a `k`-definable graph is `k`-definable. -/
theorem scalarCoordinateGraph_kdef {n m : ℕ}
    (G : Set (Fin n ⊕ Fin m → 𝕂)) (hG : KDef k G) (j : Fin m) :
    KDef k (scalarCoordinateGraph G j) := by
  have he : scalarCoordinateGraph G j =
      (fun v : Fin n ⊕ Fin m → 𝕂 => v ∘ Sum.map id (fun _ : Fin 1 => j)) '' G := by
    ext v
    constructor
    · rintro ⟨y, hy, hj⟩
      refine ⟨Sum.elim (fun i => v (.inl i)) y, hy, ?_⟩
      funext i
      cases i with
      | inl i => rfl
      | inr l =>
        change y j = v (.inr l)
        exact hj.trans (congrArg (fun l => v (.inr l)) (Subsingleton.elim 0 l))
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun l => w (.inr l), ?_, rfl⟩
      convert hw using 1
      funext i
      cases i <;> rfl
  rw [he]
  exact hG.image_comp _

/-- Finite coordinatewise rational cover of a single-valued `k`-definable graph `G ⊆ 𝕂^(n+m)`. -/
theorem definable_graph_finite_rational_cover {n m : ℕ}
    (G : Set (Fin n ⊕ Fin m → 𝕂)) (hG : KDef k G)
    (hu : ∀ (x : Fin n → 𝕂) (y z : Fin m → 𝕂),
      Sum.elim x y ∈ G → Sum.elim x z ∈ G → y = z) :
    ∃ s : Finset (Fin m → MvPolynomial (Fin n) k × MvPolynomial (Fin n) k),
      ∀ (x : Fin n → 𝕂) (y : Fin m → 𝕂), Sum.elim x y ∈ G →
        ∃ r ∈ s, ∀ j, MvPolynomial.aeval x (r j).2 ≠ 0 ∧
          y j * MvPolynomial.aeval x (r j).2 = MvPolynomial.aeval x (r j).1 := by
  have hc (j : Fin m) := definable_scalar_graph_finite_rational_cover
    (scalarCoordinateGraph G j) (scalarCoordinateGraph_kdef G hG j)
    (by
      intro x a b ha hb
      obtain ⟨y, hy, hya⟩ := ha
      obtain ⟨z, hz, hzb⟩ := hb
      exact hya.symm.trans ((congrFun (hu x y z hy hz) j).trans hzb))
  choose s hs using hc
  let R := ∀ j, ↥(s j)
  let candidates : Finset (Fin m → MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :=
    Finset.univ.image (fun r : R => fun j => (r j).val)
  refine ⟨candidates, ?_⟩
  intro x y hxy
  have hw (j : Fin m) := hs j x (y j) ⟨y, hxy, rfl⟩
  choose r hr hformula using hw
  let witness : R := fun j => ⟨r j, hr j⟩
  refine ⟨r, Finset.mem_image.mpr ⟨witness, Finset.mem_univ _, rfl⟩, hformula⟩

/-- The product common denominator of a tuple of rational functions over `k`. -/
def rationalTupleDenominator {k : Type} [CommRing k] {n m : ℕ}
    (r : Fin m → MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    MvPolynomial (Fin n) k := ∏ j, (r j).2

/-- The `j`-th scaled numerator with respect to `rationalTupleDenominator r`. -/
def rationalTupleNumerator {k : Type} [CommRing k] {n m : ℕ}
    (r : Fin m → MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) (j : Fin m) :
    MvPolynomial (Fin n) k := (r j).1 * ∏ l ∈ Finset.univ.erase j, (r l).2

omit [IsAlgClosed 𝕂] [CharZero 𝕂] in
/-- Clearing denominators converts a tuple of rational relations into a common-denominator
rational relation. -/
theorem rationalTuple_common_denominator {n m : ℕ}
    (r : Fin m → MvPolynomial (Fin n) k × MvPolynomial (Fin n) k)
    (x : Fin n → 𝕂) (y : Fin m → 𝕂)
    (hr : ∀ j, MvPolynomial.aeval x (r j).2 ≠ 0 ∧
      y j * MvPolynomial.aeval x (r j).2 = MvPolynomial.aeval x (r j).1) :
    MvPolynomial.aeval x (rationalTupleDenominator r) ≠ 0 ∧
      ∀ j, y j * MvPolynomial.aeval x (rationalTupleDenominator r) =
        MvPolynomial.aeval x (rationalTupleNumerator r j) := by
  constructor
  · simp only [rationalTupleDenominator, map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => (hr j).1)
  · intro j
    have hq : rationalTupleDenominator r = (r j).2 * ∏ l ∈ Finset.univ.erase j, (r l).2 :=
      (Finset.mul_prod_erase Finset.univ (fun l => (r l).2) (Finset.mem_univ j)).symm
    rw [hq, rationalTupleNumerator, map_mul, map_mul, ← mul_assoc, (hr j).2]

/-- Finite common-denominator rational cover of a single-valued `k`-definable graph. -/
theorem definable_graph_finite_common_denominator_cover {n m : ℕ}
    (G : Set (Fin n ⊕ Fin m → 𝕂)) (hG : KDef k G)
    (hu : ∀ (x : Fin n → 𝕂) (y z : Fin m → 𝕂),
      Sum.elim x y ∈ G → Sum.elim x z ∈ G → y = z) :
    ∃ s : Finset ((Fin m → MvPolynomial (Fin n) k) × MvPolynomial (Fin n) k),
      ∀ (x : Fin n → 𝕂) (y : Fin m → 𝕂), Sum.elim x y ∈ G →
        ∃ r ∈ s, Sum.elim x y ∈ rationalTupleEquationSet r.1 r.2 := by
  obtain ⟨s, hs⟩ := definable_graph_finite_rational_cover G hG hu
  refine ⟨s.image (fun r => (rationalTupleNumerator r, rationalTupleDenominator r)), ?_⟩
  intro x y hxy
  obtain ⟨r, hr, hf⟩ := hs x y hxy
  exact ⟨_, Finset.mem_image.mpr ⟨r, hr, rfl⟩, rationalTuple_common_denominator r x y hf⟩

/-- Simultaneous forward and inverse finite common-denominator rational covers for a `k`-definable
bijection graph. -/
theorem definable_bijection_finite_rational_cover {n m : ℕ}
    (G : Set (Fin n ⊕ Fin m → 𝕂)) (hG : KDef k G)
    (hu : ∀ (x : Fin n → 𝕂) (y z : Fin m → 𝕂),
      Sum.elim x y ∈ G → Sum.elim x z ∈ G → y = z)
    (hv : ∀ (y : Fin m → 𝕂) (x z : Fin n → 𝕂),
      Sum.elim x y ∈ G → Sum.elim z y ∈ G → x = z) :
    ∃ (s : Finset ((Fin m → MvPolynomial (Fin n) k) × MvPolynomial (Fin n) k))
      (t : Finset ((Fin n → MvPolynomial (Fin m) k) × MvPolynomial (Fin m) k)),
      ∀ (x : Fin n → 𝕂) (y : Fin m → 𝕂), Sum.elim x y ∈ G →
        ∃ r ∈ s, ∃ u ∈ t,
          Sum.elim x y ∈ rationalTupleEquationSet r.1 r.2 ∧
          Sum.elim y x ∈ rationalTupleEquationSet u.1 u.2 := by
  obtain ⟨s, hs⟩ := definable_graph_finite_common_denominator_cover G hG hu
  let H : Set (Fin m ⊕ Fin n → 𝕂) := {v | v ∘ Sum.swap ∈ G}
  have hH : KDef k H := hG.preimage_comp Sum.swap
  have he (x : Fin n → 𝕂) (y : Fin m → 𝕂) :
      Sum.elim y x ∈ H ↔ Sum.elim x y ∈ G := by
    have he : Sum.elim y x ∘ Sum.swap = Sum.elim x y := by
      funext i
      cases i <;> rfl
    change (Sum.elim y x ∘ Sum.swap) ∈ G ↔ _
    rw [he]
  obtain ⟨t, ht⟩ := definable_graph_finite_common_denominator_cover H hH
    (fun y x z hx hz => hv y x z ((he x y).mp hx) ((he z y).mp hz))
  refine ⟨s, t, ?_⟩
  intro x y hxy
  obtain ⟨r, hr, hrf⟩ := hs x y hxy
  obtain ⟨u, hu, huf⟩ := ht y x ((he x y).mpr hxy)
  exact ⟨r, hr, u, hu, hrf, huf⟩

end RationalCovers

end SpecializingHK.PaperIII.Section4
