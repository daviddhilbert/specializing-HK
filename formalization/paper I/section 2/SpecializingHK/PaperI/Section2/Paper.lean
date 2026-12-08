import SpecializingHK.PaperI.Section2.Setting
import SpecializingHK.PaperI.Section2.Inputs
import SpecializingHK.PaperI.Section2.Zariski
import SpecializingHK.PaperI.Section2.GammaStructure
import SpecializingHK.PaperI.Section2.NormalFormModels
import SpecializingHK.PaperI.Section2.Tensor
import SpecializingHK.PaperI.Section2.DivisibleHull
import SpecializingHK.PaperI.Section2.Presentations
import SpecializingHK.PaperI.Section2.Decompositions
import SpecializingHK.PaperI.Section2.Resolutions
import SpecializingHK.PaperI.Section2.Isp
import SpecializingHK.PaperI.Section2.BaseExtension
import SpecializingHK.PaperI.Section2.Bridge
import SpecializingHK.PaperI.Section2.ResolutionIntegral
import SpecializingHK.PaperI.Section2.Remark87
import SpecializingHK.PaperI.Section2.LaurentBase
import SpecializingHK.PaperI.Section2.Remark87Laurent
import SpecializingHK.PaperI.Section2.VFIsoClasses
import «section 3».GammaCompletedMeasuredInputs
import «section 3».GammaMeasuredDegreeKernel
import «section 3».GammaGroundGradedMeasuredIntegral
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMeasuredRVIsomorphismClasses
import FubiniTheorems.Prerequisites.Grothendieck.TensorPresentationContext
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMeasuredRVProductLaws
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMeasuredGammaGradedComparison
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMeasuredFiniteGammaGradedComparison
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMeasuredRESPositiveComparison
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMeasuredGammaPartitions
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMeasuredFiniteGammaPositiveComparison
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMeasuredTensorMap
import FubiniTheorems.Decomposition.MonomialMatrixForm
import Section5.Surjectivity
import Section4.VFCategories
import Section4.RVFibreInvariance
import Section4.RVFibreDimension
import Theorem23
import Mathlib.ModelTheory.Satisfiability

/-!
# Paper I, Section 2: the statements in the paper's numbering

Each declaration `SpecializingHK.PaperI.<kind>_2_<n>` states the item of the same number of
paper I, §2, over a base `S : Section2.PaperBase M` in a saturated canonical model `M` of
`ACVF(0,0)`. The categories with Γ-volume forms are those of Forey–Yin, *Bounded integral*, §3,
formalized in diamond-integral and Fubini-theorems over the context
`S.toGammaGroundContext` (real part `S`, Γ-names `Γ(S)`).

The common hypotheses of the measured statements are those of the providers:
`hc : CanonicalStructure.IsCanonical` (the off-sort values of the tagged encoding are
normalized), `[CharZero (VF M)]`, and a Mathlib valuation on `VF M` compatible with the `L_RV`
divisibility predicate (`hv`).
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI

open Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ## Notation 2.1 -/

/-- **Notation 2.1** (the facts in it). `Γ(S) ⊆ ℚ ⊗ Γ(S)`; quantifier-free formulas compute
traces in substructures; RV-polydiscs are RV-pullbacks and `A ⊆ RVH(A)`. The notions themselves
(`valueGroup`, `divisibleHull`, `IsVFGenerated`, `IsBase`, `trace`, `dclWith`, `gammaSharp`,
`gammaSetSharp`, `rvSharp`, `rvPolydisc`, `IsDegenerate`, `rvHull`, `IsRVPullback`,
`openCube`, `closedCube`, `projVF`, `projRV`, `fibreVF`, `fibreRV`) are in
`SpecializingHK.PaperI.Section2.Setting`. -/
theorem notation_2_1 (S : PaperBase M) :
    valueGroup (S.base : Set M) ⊆ divisibleHull (S.base : Set M) ∧
      (∀ (N : LRV.Substructure M) {α : Type} (φ : LRV.Formula α), φ.IsQF →
        ∀ x : α → N, φ.Realize x ↔ φ.Realize (fun a => (x a : M))) ∧
      (∀ {n m : ℕ} (t : Fin n → DiamondIntegral.Section2.RVInfinity M)
        (s : Fin m → DiamondIntegral.Section2.RVInfinity M), IsRVPullback (rvPolydisc t s)) ∧
      (∀ {n m : ℕ} (A : Set (DiamondIntegral.Section2.Mixed M n m)), A ⊆ rvHull A) := by
  refine ⟨valueGroup_subset_divisibleHull (S.base : Set M), ?_,
    fun t s => isRVPullback_rvPolydisc t s, fun A => subset_rvHull A⟩
  intro N α φ hφ x
  have h := hφ.realize_embedding N.subtype (v := x) (xs := (default : Fin 0 → N))
  have hb : N.subtype ∘ (default : Fin 0 → N) = (default : Fin 0 → M) :=
    Subsingleton.elim _ _
  rw [hb] at h
  exact h.symm

/-! ## Definition 2.4 and Notation 2.5 -/

variable (hc : CanonicalStructure.IsCanonical (M := M))

/-- **Definition 2.4(2)**: a morphism of `μRV[k]` is a definable bijection that preserves the
combined weight `ω_f(u) = ω(u) + Σ_i vrv(f_i(u))` (written multiplicatively in `Γ`); this is
literally the provider's `GammaGroundMeasuredRVHom`. Objects of `μVF[k]`, `μRV[k]` over `S` are
`GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k` and
`GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k`. -/
theorem definition_2_4 (S : PaperBase M) {k : ℕ}
    (U V : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k) :
    Nonempty (GammaGroundMeasuredRVHom U V) ↔
      ∃ F : GammaGroundBijection U.underlying.domain V.underlying.domain,
        ∀ u, U.combinedWeight u = V.combinedWeight (F.map u) := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.bijection, F.preserves⟩
  · rintro ⟨F, hF⟩
    exact ⟨⟨F, hF⟩⟩

/-- After Definition 2.4, every class of `K₊ μRV[k]` is represented by an object. -/
theorem def_2_4_rv_class_surjective (S : PaperBase M) (k : ℕ) :
    Function.Surjective (gammaGroundMeasuredRVClass (hc := hc)
      (ground := S.toGammaGroundContext.base) (k := k)) :=
  gammaGroundMeasuredRVClass_surjective

/-- After Definition 2.4, two `μRV[k]` objects have the same class iff they are isomorphic. -/
theorem def_2_4_rv_class_eq_iff_iso (S : PaperBase M) {k : ℕ}
    {U V : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k} :
    gammaGroundMeasuredRVClass U = gammaGroundMeasuredRVClass V ↔ Nonempty (CategoryTheory.Iso U V) :=
  gammaGroundMeasuredRVClass_eq_iff_iso

section VFClasses

variable [CharZero (DiamondIntegral.Section2.VF M)]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
variable (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- After Definition 2.4, every class of `K₊ μVF[k]` is represented by an object. -/
theorem def_2_4_vf_class_surjective (S : PaperBase M) (k : ℕ) :
    Function.Surjective (gammaGroundMeasuredVFClass (hc := hc)
      (ground := S.toGammaGroundContext.base) S.toGammaGroundContext.uncountable.le
      S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv (n := k)) :=
  Section2.gammaGroundMeasuredVFClass_surjective S.toGammaGroundContext.uncountable.le
    S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv

/-- After Definition 2.4, two `μVF[k]` objects have the same class iff they are isomorphic. -/
theorem def_2_4_vf_class_eq_iff_iso (S : PaperBase M) {k : ℕ}
    {A B : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k} :
    gammaGroundMeasuredVFClass S.toGammaGroundContext.uncountable.le
        S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv A =
      gammaGroundMeasuredVFClass S.toGammaGroundContext.uncountable.le
        S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv B ↔
      Nonempty (GammaGroundMeasuredVFHom S.toGammaGroundContext.uncountable.le
        S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv A B) :=
  Section2.gammaGroundMeasuredVFClass_eq_iff_iso S.toGammaGroundContext.uncountable.le
    S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv

end VFClasses

/-- **Notation 2.5**: `μI_sp` is the semiring congruence generated by the single pair
`([𝟏], [𝐑])`, with `𝟏 = ({1}, id, 0)` and `𝐑 = (RV^{∘∘}, id, 0)`. -/
theorem notation_2_5 (S : PaperBase M) :
    gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base =
      ringConGen (fun x y =>
        x = gammaGroundMeasuredRVSemiringClass
              (gammaGroundMeasuredRVOne hc S.toGammaGroundContext.base) ∧
        y = gammaGroundMeasuredRVSemiringClass
              (gammaGroundMeasuredRVPositive hc S.toGammaGroundContext.base)) :=
  rfl

/-! ## Theorem 2.6 -/

section Integral

variable [CharZero (DiamondIntegral.Section2.VF M)]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
variable (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- **Theorem 2.6** (Hrushovski–Kazhdan, Theorem 8.29; Forey–Yin §3), degreewise: for every
`k` the lift `𝕃` induces a surjective homomorphism `K₊ μRV[k] → K₊ μVF[k]` sending `[U]` to
`[𝕃U]`, whose kernel congruence is the degree-`k` part of `μI_sp`. Formalized in
diamond-integral (`completedGammaGroundDegreeMeasuredLiftInput`). -/
theorem theorem_2_6 (S : PaperBase M) (k : ℕ) :
    ∃ L : GammaGroundMeasuredRVKPlus hc S.toGammaGroundContext.base k →+
        GammaGroundMeasuredVFKPlus (hc := hc) (ground := S.toGammaGroundContext.base)
          S.toGammaGroundContext.uncountable.le S.toGammaGroundContext.saturated
          S.toGammaGroundContext.small_real hv k,
      (∀ U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k,
        L (gammaGroundMeasuredRVClass U) =
          gammaGroundMeasuredVFClass S.toGammaGroundContext.uncountable.le
            S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv
            (gammaGroundMeasuredObjectLift U)) ∧
      Function.Surjective L ∧
      gammaGroundMeasuredRVFixedSpecialCongruence S.toGammaGroundContext hc k = AddCon.ker L :=
  let H := completedGammaGroundDegreeMeasuredLiftInput S.toGammaGroundContext hc hv
  ⟨H.lift k, fun U => H.lift_class U, H.surjective k, H.kernel k⟩

/-- **Theorem 2.6**, graded: `∫₊^μ : K₊ μVF[*] ≅ K₊ μRV[*] / μI_sp` is an isomorphism of
semirings, characterized by `∫₊^μ [A] = [U]/μI_sp ↔ [A] = [𝕃U]`. -/
theorem theorem_2_6_semiring (S : PaperBase M) :
    ∃ I : GammaGroundMeasuredVFPositiveSemiring S.toGammaGroundContext hc hv ≃+*
        (gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).Quotient,
      ∀ {k : ℕ} (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k)
        (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k),
        I (gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv A) =
            (gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).mk'
              (gammaGroundMeasuredRVSemiringClass U) ↔
          gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv A =
            gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv
              (gammaGroundMeasuredObjectLift U) :=
  let H := completedGammaGroundMeasuredLiftInput S.toGammaGroundContext hc hv
  ⟨gammaGroundMeasuredPositiveIntegral H,
    fun A U => gammaGroundMeasuredPositiveIntegral_characterization H A U⟩

end Integral

/-! ## Definition 2.7 and Fact 2.8 -/

/-- **Definition 2.7**: a special bijection from `A` to `B` is a finite composition of
regularizations (`Primitive.canonical`) and centripetal transformations
(`Primitive.centripetal`), every centripetal transformation being applied to a regularized set
(`Section2.SpecialBij`). Special-transformations' `SpecialBijection` additionally requires the
two kinds of steps to alternate; paper I does not. -/
abbrev definition_2_7 {S : Set M} {n m l : ℕ} (A : SpecialTransformations.Section5.DefSet S n m)
    (B : SpecialTransformations.Section5.DefSet S n l) : Type :=
  Section2.SpecialBij A B

/-- **Fact 2.8** (Yin, Special transformations, Corollary 5.6): for every definable
`A ⊆ VF^n × RV_∞^m` there is a special bijection on the regularization `𝕔(A)` whose image is an
RV-pullback. -/
theorem fact_2_8 (S : PaperBase M) {n m : ℕ}
    (A : SpecialTransformations.Section5.DefSet (S.base : Set M) n m) :
    ∃ (l : ℕ) (B : SpecialTransformations.Section5.DefSet (S.base : Set M) n l),
      Nonempty (definition_2_7 (SpecialTransformations.Section5.canonicalImage A) B) ∧
        SpecialTransformations.Section5.IsRVPullback (SpecialTransformations.Section5.carrier B) := by
  obtain ⟨l, B, ⟨T⟩, hB⟩ := SpecialTransformations.Section5.Paper.corollary_5_6
    S.saturated S.model00 S.small (SpecialTransformations.Section5.canonicalImage A)
  have hT := specialBijection_chainCentripetalRegularized T (isRegularized_canonicalImage A)
  exact ⟨l, B, ⟨⟨T.chain, hT⟩⟩, hB⟩

/-! ## Proposition 2.11 and Fact 2.13 -/

/-- **Proposition 2.11** (Forey–Yin, Proposition 3.18, measured): the tensor map
`μΨ : K₊ μRES[*] ⊗_{K₊ μΓ^fin[*]} K₊ μΓ[*] → K₊ μRV[*]` is surjective and its kernel congruence
is generated by the coefficient pairs `([X] ⊗ [(I, σ)], [X] ⊗ [(I + δ e_i, σ_δ)])`. -/
theorem proposition_2_11 (S : PaperBase M) :
    Function.Surjective (gammaGroundMeasuredTensorMap (hc := hc)
        (ground := S.toGammaGroundContext.base)) ∧
      gammaGroundMeasuredCoefficientCongruence (hc := hc) (B := S.toGammaGroundContext.base) =
        RingCon.ker (gammaGroundMeasuredTensorMap (hc := hc)
          (ground := S.toGammaGroundContext.base)) :=
  let C := S.toGammaGroundContext
  ⟨gammaGroundMeasuredTensorMap_surjective C.uncountable.le C.saturated C.model00
      C.small_real C.small_gamma C.nontrivial_definable_gamma,
    proposition_3_18_measured_kernel C⟩

/-- **Fact 2.13** (Forey–Yin, Fubini, Lemma 2.1; formalized as Lemma 5.12 of the Fubini
library): monomial decomposition of a definable set of nonzero RV tuples. -/
theorem fact_2_13 (S : PaperBase M) {n : ℕ}
    (X : GammaGroundDefSet hc S.toGammaGroundContext.base (rawRVUnitSpace (M := M) n)) :
    ∃ N : ℕ, ∃ C : Fin N → DiamondIntegral.Section5.GroundMonomialPiece X,
      (∀ i j, i ≠ j → Disjoint (C i).values.carrier (C j).values.carrier) ∧
      (∀ γ, γ ∈ rvUnitTupleValues '' X.carrier ↔
        ∃ j, γ ∈ (C j).values.carrier) ∧
      (∀ j, integerMonomialMap (C j).matrix.val '' (C j).source.carrier =
        (C j).blockSplit ⁻¹'
          ((C j).residue.prod
            (gammaGroundRVUnitGammaPreimage (C j).gamma)).carrier) :=
  let C := S.toGammaGroundContext
  DiamondIntegral.Section5.monomial_decomposition_5_12 C.uncountable.le C.saturated C.model00
    C.small_real C.small_gamma C.nontrivial_definable_gamma X

/-! ## Inputs provided by the pinned packages -/

/-- **Input** (Yin, Special transformations, Theorem 2.3): `ACVF` eliminates quantifiers in
`L_RV` (with RV inversion named). -/
theorem input_acvf_qe : HasQE Axioms.ACVF :=
  SpecialTransformations.Milestone0.theorem_2_3_quantifier_elimination

/-- **Input**: first-order compactness (Mathlib). -/
theorem input_compactness {L : Language} (T : L.Theory) :
    T.IsSatisfiable ↔ T.IsFinitelySatisfiable :=
  FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable

/-! ## Lemma 2.3, Remark 2.12, Fact 2.14 -/

/-- **Lemma 2.3.** If `A ⊆ VF^n` is definable over the base `S` and `dim_VF(A) < n`, a nonzero
polynomial with coefficients in `VF(S)` vanishes on `A`. -/
alias lemma_2_3 := Section2.exists_polynomial_vanishing

/-- **Fact 2.14 (1)** (Hrushovski–Kazhdan §2.1, Lemma 3.10): orthogonality of the residue field and
the value group. -/
alias fact_2_14_1 := Section2.finite_image_of_finite_values

/-- **Fact 2.14 (2)** (Hrushovski–Kazhdan §3.1): `Γ` is stably embedded with the induced structure
of a divisible ordered abelian group; a subset of `Γ^k` is definable over a substructure `N` if
and only if it is a Boolean combination of half-spaces with constants in `Γ(N)`. -/
alias fact_2_14_2 := Section2.definable_iff_halfspaceBoolean

/-- **Fact 2.14**, last sentence: a function `X → Γ` (`X ⊆ Γ^m`) definable over a substructure `N`
is piecewise `f(x)^q = c ∏ x_i^{p_i}` with `c ∈ Γ(N)`, on finitely many pieces that are Boolean
combinations of half-spaces with constants in `Γ(N)` (all arities; see also
`fact_2_14_3_parameterFree`, `fact_2_14_3_tuple` and `fact_2_14_3_tuple_parameterFree`). -/
alias fact_2_14_3 := Section2.gamma_piecewise_rational_linear

/-- **Fact 2.14**: the conjunction of its three parts (orthogonality, stable embeddedness with
exact induced DOAG structure, and piecewise rational-linearity of parameter-free tuple maps). -/
theorem fact_2_14 :
    (type_of% @Section2.finite_image_of_finite_values) ∧
      (type_of% @Section2.definable_iff_halfspaceBoolean) ∧
      (type_of% @Section2.gamma_piecewise_rational_linear_tuple_parameterFree) :=
  ⟨@Section2.finite_image_of_finite_values, @Section2.definable_iff_halfspaceBoolean,
    @Section2.gamma_piecewise_rational_linear_tuple_parameterFree⟩

/-- **Remark 2.12**, first sentence: `μΨ` is injective (an isomorphism, with Proposition 2.11) when
every definable value of `Γ` is the value of a definable RV point. -/
alias remark_2_12_iso := Section2.measuredTensorMap_injective_of_representatives

/-- **Remark 2.12** and the **Input** on tensor-product counterexamples: the unmeasured tensor
presentation is not injective over a base with a definable RV unit whose value has no cube root
among the values of definable RV units (as for `ℂ((t))` and `rv(t)`), with diamond-integral's
explicit Reichstein–Youssin input. -/
theorem input_tensor_counterexamples :
    (type_of% @Section2.unmeasuredTensorMap_not_injective_of_noncube) ∧
      (type_of% @Section2.unmeasuredTensorMap_kernel_nontrivial) :=
  ⟨@Section2.unmeasuredTensorMap_not_injective_of_noncube,
    @Section2.unmeasuredTensorMap_kernel_nontrivial⟩

/-- **Remark 2.12**: the isomorphism criterion and the failure of injectivity. -/
theorem remark_2_12 :
    (type_of% @Section2.measuredTensorMap_injective_of_representatives) ∧
      (type_of% @Section2.unmeasuredTensorMap_not_injective_of_noncube) :=
  ⟨@Section2.measuredTensorMap_injective_of_representatives,
    @Section2.unmeasuredTensorMap_not_injective_of_noncube⟩

/-! ## Inputs adapted from special-transformations -/

/-- **Input**: `VF`-dimension is invariant under definable bijections. -/
alias input_vf_dimension := Section2.vfDim_invariant

/-- **Input**: the `VF`-dimension of a nonempty definable set is the dimension of the Zariski
closure of its `VF` projection. -/
alias input_zariski_dimension := Section2.vfDim_eq_zariski

/-- **Input**: the Zariski dimension formula with value `⊥` for the empty set. -/
alias input_zariski_dimension' := Section2.vfDim_eq_zariski'

/-- **Input** (Definition 2.4(1); Forey–Yin, *Bounded integral*, §2): a definable map between
definable mixed sets `A ⊆ VF^k × RV_∞^r` and `B ⊆ VF^k × RV_∞^s` has a definable Jacobian
function on `A` that agrees with its `VF`-Jacobian (`HasMixedVFJacobianAt`) outside a definable
subset of `A` of `VF`-dimension `< k` (empty when `k = 0`). -/
alias input_vf_jacobian := Section2.mixed_vf_jacobian_ae

/-- **Input** (Definition 2.4(1)): the mixed VF-Jacobian theorem using the canonical
presentation valuation and the base's `ACVF(0,0)` hypothesis. -/
alias input_vf_jacobian' := Section2.mixed_vf_jacobian_ae'

/-- **Input**: definable bijections preserve finiteness of the fibres over `VF^n`. -/
alias input_finite_rv_fibres := Section2.finite_rv_fibres_of_bijective

/-! ## Lemma 2.2 and Lemma 2.15 -/

/-- Before Lemma 2.2, the cube root of the value of `rv(t)` over the Laurent base
is definable but has no representative in `RV(S)`. -/
alias section_2_rational_points_obstruction := Section2.laurent_rational_points_obstruction

/-- **Input** (Forey–Yin, *Bounded integral*, Remark 3.14, for parameters of both sorts): a value
of `Γ` definable over a substructure `N` lies in `ℚ ⊗ Γ(N)`. -/
alias input_divisible_hull := Section2.mem_divisibleHull_of_definable

/-- **Lemma 2.2.** (1) Every definable function `ω : X → Γ` has a presentation `(n, τ)`:
`n ≥ 1`, `τ : X → RV` definable, `n ω = vrv ∘ τ` (`Section2.Presentation`). (2) If `N` is a
substructure containing `S`, then `ω(X(N)) ⊆ ℚ ⊗ Γ(N)`. -/
theorem lemma_2_2 :
    (type_of% @Section2.nonempty_presentation) ∧ (type_of% @Section2.formValue_mem_divisibleHull) :=
  ⟨@Section2.nonempty_presentation, @Section2.formValue_mem_divisibleHull⟩

/-- **Lemma 2.15.** Monomial decomposition adapted to a definable map `h : U → Γ^l`. -/
alias lemma_2_15 := Section2.monomial_decomposition_adapted

/-! ## Notation 2.9 and Fact 2.10 -/

/-- **Notation 2.9**: resolutions of `X = A^τ` (a special bijection on `𝕔(X)` whose last
component is a regularization and whose image `A^♭` is an RV-pullback), with the labels
`U = A^♭_RV`, the map `f`, the coordinate carrying `τ` and the nondegenerate labels `U°`
(`Section2.Resolution`, `Resolution.labels`, `Resolution.f`, `Resolution.tauIndex`,
`Resolution.nondegenerate`, `Resolution.flat_eq`). -/
abbrev notation_2_9 {S : Set M} {k r : ℕ} (X : SpecialTransformations.Section5.DefSet S k r) :
    Type :=
  Section2.Resolution X

/-- **Fact 2.10**, first assertion: every definable `X ⊆ VF^k × RV_∞^r` (in particular the graph
`A^τ` of a presentation of an object of `μVF[k]`) has a resolution. The other assertions of
Fact 2.10 are `fact_2_10`. -/
alias fact_2_10_exists := Section2.exists_resolution

/-! ## Second round: Notation 2.1, 2.5, 2.9, Fact 2.10, Fact 2.14, Remark 2.12 -/

/-- **Notation 2.1**: for a tuple `a` in `VF`, `𝕊⟨a⟩ = dcl(𝕊, a)` is a base
(`Section2.PaperBase.extend` is the base with carrier `dclWith S.base a`). -/
alias notation_2_1_dcl_isBase := Section2.PaperBase.extend_isBase

/-- **Notation 2.5**, degree `k`: the kernel congruence in `theorem_2_6` is `μI_sp` restricted to
degree `k`. -/
alias notation_2_5_degree := Section2.fixedSpecialCongruence_iff

/-- **Notation 2.5**: `μI_sp` is homogeneous; in degree `k` two classes are congruent iff they are
joined by a chain of moves `c + d[𝟏] ↔ c + d[𝐑]` (`c` of degree `k`, `d` of degree `k - 1`). -/
alias notation_2_5_chain := Section2.fixedSpecialCongruence_iff_ispMoves

/-- **Notation 2.5**: `𝕃𝟏 = 1 + 𝔪` (`openCube` of radius `1` around `1`) and `𝕃𝐑 = 𝔪 \ 0`
(VF projections, up to the additional coordinate), both with zero form. -/
theorem notation_2_5_lifts :
    (type_of% @Section2.oneLift_projVF_eq_openCube) ∧ (type_of% @Section2.positiveLift_projVF) ∧
      (type_of% @Section2.generatorLifts_zeroForm) :=
  ⟨@Section2.oneLift_projVF_eq_openCube, @Section2.positiveLift_projVF,
    @Section2.generatorLifts_zeroForm⟩

/-- **Notation 2.9**: the graph `A^τ` of a presentation, as a special-transformations set. -/
alias notation_2_9_graph := Section2.graphTau

/-- **Fact 2.10**: every object of `μVF[k]` has a presentation and a resolution; the fibres of `f`
are finite; a resolution has Jacobian `1` off a definable set of `VF`-dimension `< k` (everywhere
if `k = 0`); the preimage of the degenerate polydiscs has `VF`-dimension `< k` (is empty if
`k = 0`); `T` induces an explicit isomorphism `T.measuredIso hv : 𝐀 → 𝕃𝐔_T` in `μVF[k]` whose
underlying map agrees with `T.resolved` (everywhere if `k = 0`, at generic points and on a cofull
pointwise measure-preserving essential representative if `k > 0`); and `∫₊^μ[𝐀] = [𝐔_T]/μI_sp`. -/
theorem fact_2_10 :
    (type_of% @Section2.exists_measured_resolution) ∧
      (type_of% @Section2.Resolution.fibres_finite) ∧
      (type_of% @Section2.Resolution.jacobian_one_ae) ∧
      (type_of% @Section2.Resolution.jacobian_one_zero) ∧
      (type_of% @Section2.Resolution.degeneratePreimage_vfDim_lt) ∧
      (type_of% @Section2.Resolution.degeneratePreimage_eq_empty_zero) ∧
      (type_of% @Section2.Resolution.measuredIso_zero_apply) ∧
      (type_of% @Section2.Resolution.measuredIso_succ_apply) ∧
      (type_of% @Section2.Resolution.measuredIso_representative) ∧
      (type_of% @Section2.Resolution.integral_eq_contraction) :=
  ⟨@Section2.exists_measured_resolution, @Section2.Resolution.fibres_finite,
    @Section2.Resolution.jacobian_one_ae, @Section2.Resolution.jacobian_one_zero,
    @Section2.Resolution.degeneratePreimage_vfDim_lt,
    @Section2.Resolution.degeneratePreimage_eq_empty_zero,
    @Section2.Resolution.measuredIso_zero_apply, @Section2.Resolution.measuredIso_succ_apply,
    @Section2.Resolution.measuredIso_representative, @Section2.Resolution.integral_eq_contraction⟩

/-- **Fact 2.14**, last sentence, parameter-free: piecewise `f(x)^q = ∏ x_i^{p_i}` on pieces that
are Boolean combinations of homogeneous half-spaces. -/
alias fact_2_14_3_parameterFree := Section2.gamma_piecewise_rational_linear_parameterFree

/-- **Remark 2.12**: if `Γ(𝕊)` is divisible, `μΨ` is injective (an isomorphism, with 2.11). -/
alias remark_2_12_divisible := Section2.measuredTensorMap_injective_of_divisible

/-- **Remark 2.12**: the measured tensor presentation is not injective (non-cube hypothesis, with
diamond-integral's Reichstein–Youssin input `RY`), via the forgetful map to the unmeasured one. -/
alias remark_2_12_measured := Section2.measuredTensorMap_not_injective_of_noncube

export Section2 (remarkTensorLeft remarkTensorRight remarkTensorLeftUnmeasured
  remarkTensorRightUnmeasured remarkTensor_ne remarkTensor_map_eq remarkTensor_unmeasured
  forgetMeasuredTensor forgetMeasuredTensor_classes)

/-- **Remark 2.12**, first paragraph: the named measured tensors are distinct and have the
same image under `μΨ`. -/
theorem remark_2_12_tensors :
    (type_of% @Section2.remarkTensor_ne) ∧ (type_of% @Section2.remarkTensor_map_eq) :=
  ⟨@Section2.remarkTensor_ne, @Section2.remarkTensor_map_eq⟩

/-- **Remark 2.12**: the forgetful homomorphism takes the named measured tensors to the two
unmeasured tensors. Its formula on pure tensors is `forgetMeasuredTensor_classes`. -/
alias remark_2_12_forget := Section2.remarkTensor_forget

/-- **Remark 2.12**, second paragraph (Forey–Yin, Remark 8.7), over the Laurent base
`𝕊 = ℂ((t))` (`Section2.laurentBase P`) of a Puiseux ambient `P`: the object
`({u | 0 < vrv u < vv t}, u ↦ u²)` is not in the image, in the disclosed cover form (see the
README). The form over any `PaperBase` whose base is the tagged Laurent base is
`Section2.remark_2_12_not_surjective`. -/
alias remark_2_12_not_surjective := Section2.remark_2_12_not_surjective_laurent

/-- **Remark 2.12** over the concrete base `𝕊 = ℂ((t))` (`Section2.laurentBase`, inside Fubini's
saturated Puiseux ambient): the unmeasured tensor presentation is not injective, with
diamond-integral's Reichstein–Youssin input `RY` (residue characteristic zero is derived). -/
alias remark_2_12_laurent := Section2.remark_2_12_laurent'

/-! ## Third round -/

/-- **Notation 2.5**: `μI_sp` is homogeneous: it relates two elements of `K₊μRV[*]` iff it relates
their degree-`k` components for every `k` (no identification across degrees). -/
alias notation_2_5_homogeneous := Section2.specialCongruence_iff_components

/-- **Fact 2.14**, last sentence, for maps into `Γ^l`. -/
alias fact_2_14_3_tuple := Section2.gamma_piecewise_rational_linear_tuple

/-- **Fact 2.14**, last sentence, for maps into `Γ^l`, parameter-free. -/
alias fact_2_14_3_tuple_parameterFree := Section2.gamma_piecewise_rational_linear_tuple_parameterFree

/-- **After Fact 2.14**: a subset of `Γ^m` definable without parameters is a finite union of sets
defined by finitely many homogeneous integer equations `∏ z_i^{a_i} = 1` and strict inequalities
`1 < ∏ z_i^{a_i}`. -/
alias fact_2_14_normalForm := Section2.gamma_normalForm_parameterFree

/-- **After Fact 2.14**: interpretation of homogeneous normal-form data in any linearly ordered
additive commutative group `G` as a subset of `G^m`. -/
alias fact_2_14_normalForm_eval := Section2.GammaNormalForm.eval

/-- **After Fact 2.14**: well-definedness of normal-form realizations across all nontrivial
linearly ordered additive commutative groups `G`, `H` (in particular any nontrivial divisible
ordered abelian groups, `Γ`, `ℚ`, and `ℝ`). -/
alias fact_2_14_normalForm_eval_eq_iff := Section2.GammaNormalForm.eval_eq_iff

/-- **After Fact 2.14**: two normal forms define the same subset of `Γ^m` iff they define the same
subset of `G^m`, for any nontrivial linearly ordered additive commutative group `G`. -/
alias fact_2_14_normalForm_evalGamma_eq_iff := Section2.GammaNormalForm.evalGamma_eq_iff_eval

/-- **After Fact 2.14**: the subset `X_G ⊆ G^m` defined by the same normal-form formulas as a
parameter-free definable `X ⊆ Γ^m`. -/
alias fact_2_14_setIn := Section2.parameterFreeSetIn

/-- **After Fact 2.14**: the subset `X_ℚ ⊆ ℚ^m` defined by the same normal-form formulas as a
parameter-free definable `X ⊆ Γ^m`. -/
alias fact_2_14_setRat := Section2.parameterFreeSetRat

/-- **After Fact 2.14**: the subset `X_ℝ ⊆ ℝ^m` defined by the same normal-form formulas as a
parameter-free definable `X ⊆ Γ^m`. -/
alias fact_2_14_setReal := Section2.parameterFreeSetReal

/-- **After Fact 2.14**: independence of normal form for `X_G` in any nontrivial linearly ordered
additive commutative group `G`. -/
alias fact_2_14_setIn_eq_eval := Section2.parameterFreeSetIn_eq_eval

/-- **After Fact 2.14**: `X_ℚ` is the preimage of `X` under `q ↦ q • γ` (`gammaRatPow γ`) for any
`γ ∈ Γ` with `1 < γ`. -/
alias fact_2_14_setRat_eq_preimage := Section2.parameterFreeSetRat_eq_preimage

/-- **After Fact 2.14**: `X` is the `Γ`-set of its normal form, `X_ℚ` and `X_ℝ` do not depend on
the normal form chosen, and `X_ℚ` is the preimage of `X` under `q ↦ q • γ` (`gammaRatPow γ`) for
every `γ ∈ Γ` with `1 < γ`. -/
alias fact_2_14_normalForm_models := Section2.parameterFreeSet_models

/-- **Remark 2.12** over `𝕊 = ℂ((t))`: the measured tensor presentation is not injective (with the
input `RY`; residue characteristic zero is derived). -/
alias remark_2_12_laurent_measured := Section2.remark_2_12_laurent_measured'

/-- **Remark 2.12** over the Laurent base: the named tensors for `r₀ = rv(t)` are distinct,
have equal images under `μΨ`, and forget to the corresponding unmeasured pair. -/
alias remark_2_12_tensors_laurent := Section2.remarkTensor_laurent

/-- **Remark 2.12** over `𝕊 = ℂ((t))`, unmeasured, without the residue-characteristic hypothesis. -/
alias remark_2_12_laurent_unmeasured := Section2.remark_2_12_laurent'

/-! ## Fourth round: Definition 2.4 (1), (3), (4) and running-text results of §§2.2–2.4 -/

section Definition24

variable [CharZero (DiamondIntegral.Section2.VF M)]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
variable (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- **Definition 2.4(1)**: objects of `μVF[k]` are `GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k`
(definable pairs `(A, ω)` with `A ⊆ VF^k × RV_∞^m`, finite fibres over `VF^k`, and `ω : A → Γ`).
In degree `0`, morphisms are definable bijections preserving `ω`; in positive degree `k + 1`,
morphisms are the quotient of pointwise measure-preserving essential bijections
(`GammaGroundMeasuredVFRepresentative`, satisfying equation (2.1)) modulo agreement outside a
definable subset of `VF`-dimension `< k + 1`. -/
theorem definition_2_4_1 (S : PaperBase M) :
    (∀ U V : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base 0,
      Nonempty (GammaGroundMeasuredVFHom S.toGammaGroundContext.uncountable.le
          S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv U V) ↔
        ∃ F : GammaGroundBijection U.domain V.domain,
          ∀ a, gammaGroundFormValue U.form a = gammaGroundFormValue V.form (F.map a)) ∧
    (∀ (k : ℕ) (U V : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base (k + 1)),
      Nonempty (Quotient (gammaGroundMeasuredAESetoid S.toGammaGroundContext.uncountable.le
          S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv
          (Nat.zero_lt_succ k) U V) ≃
        GammaGroundMeasuredVFHom S.toGammaGroundContext.uncountable.le
          S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv U V) ∧
      ∀ f g : GammaGroundMeasuredVFRepresentative U V,
        (gammaGroundMeasuredAESetoid S.toGammaGroundContext.uncountable.le
          S.toGammaGroundContext.saturated S.toGammaGroundContext.small_real hv
          (Nat.zero_lt_succ k) U V).r f g ↔
          ∃ E : GammaGroundDefSet hc S.toGammaGroundContext.base
            (SpecialTransformations.Section4.rawMixedSpace (M := M) (k + 1) U.arity),
            DiamondIntegral.Section2.vfDimension (U.domain.sdiff E).carrier <
              ((k + 1 : ℕ) : WithBot ℕ) ∧
            ∀ x ∈ E.carrier, ∃ (p : f.val.source) (q : g.val.source),
              p.val = x ∧ q.val = x ∧ (f.val.map p).val = (g.val.map q).val) :=
  ⟨fun _ _ => ⟨fun ⟨f⟩ => ⟨f.bijection, f.preserves⟩, fun ⟨F, hF⟩ => ⟨⟨F, hF⟩⟩⟩,
    fun k U V => ⟨⟨gammaGroundMeasuredQuotientEquiv _ _ _ hv (Nat.zero_lt_succ k) U V⟩,
      fun f g => gammaGroundMeasuredAE_iff_agreement _ _ _ hv (Nat.zero_lt_succ k) f g⟩⟩

end Definition24

/-- **Section 2.2** (after Definition 2.4): in `μRV[k]`, combined-weight preservation is equivalent
to the Forey–Yin `Γ`-Jacobian condition. -/
alias definition_2_4_2_jacobian_iff := Section2.gammaGroundMeasuredRV_equation_iff

open CategoryTheory in
/-- **Definition 2.4(3)**: `μRES[k]` (`GammaGroundMeasuredRESObject`) is the full subcategory of
`μRV[k]` of the objects `(U, f, ω)` such that `vrv(U)` is finite. -/
theorem definition_2_4_3 (S : PaperBase M) (k : ℕ) :
    (∀ U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k,
      gammaGroundMeasuredResProperty U ↔
        ((fun t i => Values.vrv (t i)) '' U.underlying.domain.carrier).Finite) ∧
    (∀ U V : GammaGroundMeasuredRESObject hc S.toGammaGroundContext.base k,
      Nonempty ((U ⟶ V) ≃ GammaGroundMeasuredRVHom U.obj V.obj)) :=
  ⟨fun _ => Iff.rfl, fun _ _ => ⟨⟨fun f => f.hom, fun f => ⟨f⟩, fun _ => rfl, fun _ => rfl⟩⟩⟩

open CategoryTheory in
open scoped BigOperators in
/-- **Definition 2.4(4)**: objects of `μΓ[k]` (`GammaGroundMeasuredGammaObject`) are definable
pairs `(I, σ)` with `I` a finite disjoint union of subsets of `Γ^k` and `σ : I → Γ`; morphisms are
bijections `F : I → J` that are `vrv`-contractions of definable bijections `I^♯ → J^♯` and
preserve the combined weight `σ_I(γ) = σ(γ) + ∑_i γ_i` (written multiplicatively in `Γ`);
`μΓ^fin[k]` (`GammaGroundMeasuredFiniteGammaObject`) is the full subcategory with `I` finite. -/
theorem definition_2_4_4 (S : PaperBase M) (k : ℕ) :
    (∀ A B : GammaGroundMeasuredGammaObject hc S.toGammaGroundContext.base k,
      Nonempty (GammaGroundMeasuredGammaHom A B) ↔
        ∃ F : GammaGroundFamilyBijection A.underlying B.underlying,
          (∃ f : GammaGroundFamilyBijection A.underlying.codeLift B.underlying.codeLift,
            ∀ c, B.underlying.decode (f.equiv c) = F.equiv (A.underlying.decode c)) ∧
          ∀ a, A.combinedWeight a = B.combinedWeight (F.equiv a)) ∧
    (∀ (A : GammaGroundMeasuredGammaObject hc S.toGammaGroundContext.base k)
      (a : A.underlying.Carrier),
      A.combinedWeight a = A.weight a * ∏ i, A.underlying.coordinates a i) ∧
    (∀ A : GammaGroundMeasuredGammaObject hc S.toGammaGroundContext.base k,
      gammaGroundMeasuredFiniteGammaProperty A ↔
        ∀ i, (A.underlying.piece i).carrier.Finite) ∧
    (∀ A B : GammaGroundMeasuredFiniteGammaObject hc S.toGammaGroundContext.base k,
      Nonempty ((A ⟶ B) ≃ GammaGroundMeasuredGammaHom A.obj B.obj)) :=
  ⟨fun _ _ => ⟨fun ⟨f⟩ => ⟨f.underlying.bijection, f.underlying.contraction, f.preserves⟩,
      fun ⟨F, hC, hP⟩ => ⟨⟨⟨F, hC⟩, hP⟩⟩⟩,
    fun _ _ => rfl, fun _ => Iff.rfl,
    fun _ _ => ⟨⟨fun f => f.hom, fun f => ⟨f⟩, fun _ => rfl, fun _ => rfl⟩⟩⟩

/-- **Definition 2.4(4)**: Jacobian form of the `μΓ[k]` morphism condition. -/
alias definition_2_4_4_jacobian_iff := DiamondIntegral.Section3.gammaGroundMeasuredGamma_equation_iff

/-! ### Section 2.2: groupoid, disjoint-union, product and grading laws -/

/-- **Section 2.2**: `μVF[k]` is a groupoid. -/
alias category_2_2_vf_groupoid := DiamondIntegral.Section3.gammaGroundMeasuredVFGroupoid

/-- **Section 2.2**: `μRV[k]` is a groupoid. -/
alias category_2_2_rv_groupoid := DiamondIntegral.Section3.gammaGroundMeasuredRVGroupoid

/-- **Section 2.2**: `μRES[k]` is a groupoid. -/
alias category_2_2_res_groupoid := Section2.gammaGroundMeasuredRESGroupoid

/-- **Section 2.2**: `μΓ[k]` is a groupoid. -/
alias category_2_2_gamma_groupoid := DiamondIntegral.Section3.gammaGroundMeasuredGammaGroupoid

/-- **Section 2.2**: `μΓ^fin[k]` is a groupoid. -/
alias category_2_2_finiteGamma_groupoid := Section2.gammaGroundMeasuredFiniteGammaGroupoid

/-- **Section 2.2**: finite disjoint union in `μRV[k]` induces addition in `K₊ μRV[k]`. -/
alias kplus_2_2_rv_coprod := DiamondIntegral.Section3.gammaGroundMeasuredRVClass_coprod

/-- **Section 2.2**: every element of `K₊ μRV[k]` is the class of an object. -/
alias kplus_2_2_rv_surjective := DiamondIntegral.Section3.gammaGroundMeasuredRVClass_surjective

/-- **Section 2.2**: two objects of `μRV[k]` have the same class in `K₊ μRV[k]` iff isomorphic. -/
alias kplus_2_2_rv_eq_iff_iso := DiamondIntegral.Section3.gammaGroundMeasuredRVClass_eq_iff_iso

/-- **Section 2.2**: every element of `K₊ μVF[k]` is the class of an object. -/
alias kplus_2_2_vf_surjective := DiamondIntegral.Section3.gammaGroundMeasuredVFClass_surjective

/-- **Section 2.2**: isomorphic objects of `μVF[k]` have the same class in `K₊ μVF[k]`. -/
alias kplus_2_2_vf_iso := DiamondIntegral.Section3.gammaGroundMeasuredVFClass_iso

/-- **Section 2.2**: two objects of `μRES[k]` have the same class in `K₊ μRES[k]` iff isomorphic. -/
alias kplus_2_2_res_eq_iff_iso := DiamondIntegral.Section3.gammaGroundMeasuredRESClass_eq_iff_iso

/-- **Section 2.2**: two objects of `μΓ[k]` have the same class in `K₊ μΓ[k]` iff isomorphic. -/
alias kplus_2_2_gamma_eq_iff_iso := DiamondIntegral.Section3.gammaGroundMeasuredGammaClass_eq_iff_iso

/-- **Section 2.2**: two objects of `μΓ^fin[k]` have the same class in `K₊ μΓ^fin[k]` iff isomorphic. -/
alias kplus_2_2_finiteGamma_eq_iff_iso :=
  DiamondIntegral.Section3.gammaGroundMeasuredFiniteGammaClass_eq_iff_iso

/-- **Section 2.2**: product of volume forms in `μRV[*]`: `(U, f, ω) × (V, g, σ) = (U × V, f × g, ω + σ)`. -/
alias product_2_2_rv_form := DiamondIntegral.Section3.GammaGroundMeasuredRVObject.product_form

/-- **Section 2.2**: combined weight of a product in `μRV[*]`. -/
alias product_2_2_rv_combined := DiamondIntegral.Section3.GammaGroundMeasuredRVObject.product_combined

/-- **Section 2.2**: commutativity of the product in `μRV[*]`. -/
alias product_2_2_rv_comm := DiamondIntegral.Section3.gammaGroundMeasuredRVProductCommHom

/-- **Section 2.2**: associativity of the product in `μRV[*]`. -/
alias product_2_2_rv_assoc := DiamondIntegral.Section3.gammaGroundMeasuredRVProductAssocHom

/-- **Section 2.2**: right unit of the product in `μRV[*]`. -/
alias product_2_2_rv_rightUnit := DiamondIntegral.Section3.gammaGroundMeasuredRVProductRightUnitHom

/-- **Section 2.2**: product of volume forms in `μVF[*]`. -/
alias product_2_2_vf_form := DiamondIntegral.Section3.GammaGroundMeasuredVFData.product_form

/-- **Section 2.2**: product of morphisms in `μVF[*]`. -/
alias product_2_2_vf_hom := DiamondIntegral.Section3.gammaMeasuredVFProductHom

/-- **Section 2.2**: `K₊ μRV[*]` is isomorphic as a semiring to the graded direct sum `⊕_k K₊ μRV[k]`. -/
alias grading_2_2_rv_directSum := DiamondIntegral.Section3.gammaGroundMeasuredRVSemiringEquivDirectSum

/-- **Section 2.2**: `⊕_k K₊ μRV[k]` is a graded commutative semiring. -/
alias grading_2_2_rv_commSemiring := DiamondIntegral.Section3.gammaGroundMeasuredRVKPlusGCommSemiring

/-- **Section 2.2**: product of homogeneous classes in `⊕_k K₊ μRV[k]`. -/
alias grading_2_2_rv_product := DiamondIntegral.Section3.gammaGroundMeasuredRVDirectSumClass_product

/-- **Section 2.2**: `⊕_k K₊ μVF[k]` is isomorphic as a semiring to `K₊ μVF[*]`. -/
alias grading_2_2_vf_directSum := DiamondIntegral.Section3.gammaGroundMeasuredVFGradedSemiringEquiv

/-- **Section 2.2**: `⊕_k K₊ μVF[k]` is a commutative semiring. -/
alias grading_2_2_vf_commSemiring := DiamondIntegral.Section3.gammaGroundMeasuredVFDirectSumCommSemiring

/-- **Section 2.2**: product of homogeneous classes in `⊕_k K₊ μVF[k]`. -/
alias grading_2_2_vf_product := DiamondIntegral.Section3.gammaGroundMeasuredVFDirectSumClass_product

/-- **Section 2.2**: `⊕_k K₊ μRES[k]` is a graded commutative semiring. -/
alias grading_2_2_res_commSemiring :=
  DiamondIntegral.Section3.gammaGroundMeasuredRESDirectSumCommSemiring

/-- **Section 2.2**: `K₊ μΓ[*]` is isomorphic as a semiring to `⊕_k K₊ μΓ[k]`. -/
alias grading_2_2_gamma_directSum :=
  DiamondIntegral.Section3.gammaGroundMeasuredGammaSemiringEquivDirectSum

/-- **Section 2.2**: `K₊ μΓ^fin[*]` is isomorphic as a semiring to `⊕_k K₊ μΓ^fin[k]`. -/
alias grading_2_2_finiteGamma_directSum :=
  DiamondIntegral.Section3.gammaGroundMeasuredFiniteGammaSemiringEquivDirectSum

/-! ### Theorem 2.6: degreewise integral and grading compatibility -/

/-- **Theorem 2.6**: the canonical degree-`k` semigroup isomorphism
`∫₊^μ : K₊ μVF[k] ≃+ K₊ μRV[k] / μI_sp`. -/
alias theorem_2_6_degree_integral := DiamondIntegral.Section3.gammaGroundDegreeMeasuredIntegral

/-- **Theorem 2.6**: characterization of the degreewise integral:
`∫₊^μ [𝐀] = [𝐔]/μI_sp ↔ [𝐀] = [𝕃𝐔]`. -/
alias theorem_2_6_degree_integral_characterization :=
  DiamondIntegral.Section3.gammaGroundDegreeMeasuredIntegral_characterization

/-- **Theorem 2.6**: uniqueness of the degreewise integral. -/
alias theorem_2_6_degree_integral_unique :=
  DiamondIntegral.Section3.gammaGroundDegreeMeasuredIntegral_unique

/-- **Theorem 2.6**: the positive integral on the graded direct sum
`⊕_k K₊ μVF[k] ≃+* K₊ μRV[*] / μI_sp`. -/
alias theorem_2_6_graded_integral := DiamondIntegral.Section3.gammaGroundMeasuredGradedIntegral

/-- **Theorem 2.6**: compatibility of `gammaGroundDegreeMeasuredIntegral` with the semiring
integral of `theorem_2_6_semiring`. -/
alias theorem_2_6_degree_compat_semiring := Section2.degreeMeasuredIntegral_compat_semiring

/-- **Theorem 2.6**: compatibility of `gammaGroundDegreeMeasuredIntegral` with the graded direct-sum
semiring integral `gammaGroundMeasuredGradedIntegral`. -/
alias theorem_2_6_degree_compat_graded := Section2.degreeMeasuredIntegral_compat_graded

/-- **Theorem 2.6**: injectivity of the degree-`k` quotient inclusion
`(K₊ μRV[k] / μI_sp) →+ (K₊ μRV[*] / μI_sp)`. -/
alias theorem_2_6_degree_quotient_injective := Section2.fixedSpecialQuotientToSemiringQuotient_injective

/-- **Theorem 2.6**: the induced graded ring homomorphism `K μVF[*] → K μRV[*] / (P)`. -/
alias theorem_2_6_graded_ring_integral := DiamondIntegral.Section3.theorem_3_22_measured_graded

/-! ### Section 2.3: injectivity of centripetal and special bijections, and Fact 2.10 morphism -/

/-- **Section 2.3** (Definition 2.7): regularizations and centripetal steps are bijections onto
their images. -/
alias definition_2_7_primitive_bijective := SpecialTransformations.Section5.Primitive.bijective

/-- **Section 2.3** (Definition 2.7): a centripetal transformation is injective. -/
alias definition_2_7_centripetal_injective := SpecialTransformations.Section5.Focus.etaMap_injective

/-- **Section 2.3** (Definition 2.7): every special bijection is a bijection (in particular injective). -/
alias definition_2_7_special_bijective := SpecialTransformations.Section5.Chain.bijective

/-- **Section 2.3** (Notation 2.9): special bijections preserve existing `RV` coordinates. -/
alias notation_2_9_preserves_rv := Section2.chain_toMap_rv

/-- **Fact 2.10**: the explicit isomorphism `𝐀 → 𝕃𝐔_T` in `μVF[k]` induced by a resolution `T`. -/
alias fact_2_10_iso := Section2.Resolution.measuredIso

/-! ### Section 2.4: equation (2.2) and monomial maps `h_M` -/

/-- **Equation (2.2)**: `μΨ([(X, f, ω)] ⊗ [(I, σ)]) = [(X × I^♯, f × id, ω + σ ∘ vrv)]`. -/
alias equation_2_2 := DiamondIntegral.Section3.gammaGroundMeasuredTensorMap_objects

/-- **Section 2.4**: for `M ∈ GL_m(ℤ)`, `h_M : RV^m → RV^m` is a group isomorphism with
`h_M⁻¹ = h_{M⁻¹}`. -/
alias monomial_2_4_equiv := DiamondIntegral.Section3.integerMonomialEquiv

/-- **Section 2.4**: for `M ∈ GL_m(ℤ)` and `u ∈ RV^m`, `h_{M⁻¹}(h_M(u)) = u` and
`h_M(h_{M⁻¹}(u)) = u`. -/
alias monomial_2_4_inv := Section2.monomialMap_inv

/-- **Section 2.4**: for `M ∈ M_m(ℤ)` and `u ∈ RV^m`, `vrv(h_M(u)) = M · vrv(u)`. -/
alias monomial_2_4_vrv := Section2.monomialMap_vrv

end SpecializingHK.PaperI
