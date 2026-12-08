import SpecializingHK.PaperI.Section4.Models
import SpecializingHK.PaperI.Section4.Codes

/-!
# Paper I, Definition 4.3 and codes of objects over a henselian realization

* `RVCode.IsFamily`, `VFCode.IsFamily` (**Definition 4.3**): a code over parameters in a definable set
  `B` is a definable family of objects of `μRV[k]` (resp. `μVF[k]`) in a model `𝕌` (with `ϖ` named):
  for every `b ∈ B`, the graph of `f_b` defines a finite-to-one function from `U_b` into `RV^k` (the
  value is unique among tuples of `RV_∞` and has no coordinate `∞`), the presentations of `ω_b` define
  functions into `RV \ {∞}` (in the same sense), and `U ⊆ B × RV^m` (resp. the fibres `A_{b,a}`,
  `a ∈ VF^k`, are finite). `RVCode.exists_realizes`, `VFCode.exists_realizes` (`Families.lean`):
  over a henselian realization, a quantifier-free family defines objects at every `b ∈ B(𝕄)`.
* `RVCode.Realizes U R s W`: over a henselian realization `R` (`𝕄 = R.S.base ⊆ 𝕌 = R.M`), the code
  `U` at the parameters `s` (a tuple of `𝕌`) defines the object `W` of `μRV[k]_𝕄` (diamond-integral's
  `GammaGroundMeasuredRVObject` over `S.toGammaGroundContext.base`, Section 2): same number of RV
  coordinates, the same set, the graph of `f` is the graph of `W`'s map into `RV^k`, and each
  presentation `(n_j, τ_j)` defines a function into `RV \ {∞}` with
  `ω_W = Σ_j vrv(τ_j)/n_j` (written multiplicatively in `Γ`: `ω_W = ∏ γ_j` with `γ_j^{n_j} = vrv(τ_j)`).
  `VFCode.Realizes` is the same for objects of `μVF[k]_𝕄` (`GammaGroundMeasuredVFData`).
  Objects are determined by these data, so a realizer, when it exists, is unique up to the identity
  isomorphism; for a definable family and `b ∈ B(𝕄)` it exists.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

/-! ## Definition 4.3 -/

namespace RVCode

variable {p q k : ℕ} (U : RVCode p q k)

/-- **Definition 4.3.** `U` is a definable family over `B` of objects of `μRV[k]` in the model
`M` with `ϖ` named. -/
def IsFamily (B : LRVpt.Formula (Fin p ⊕ Fin q)) {M : Type} [LRV.Structure M] (ϖ : M) : Prop :=
  ∀ s : Fin p ⊕ Fin q → M, IsSorted s →
    (∀ u : Fin U.m → M, (∀ j, iRV (u j)) → Holds ϖ U.dom (Sum.elim s u) → Holds ϖ B s) ∧
    (Holds ϖ B s →
      (∀ u : Fin U.m → M, (∀ j, iRV (u j)) → Holds ϖ U.dom (Sum.elim s u) →
        (∃! t : Fin k → M, (∀ i, iRV (t i)) ∧ Holds ϖ U.graph (Sum.elim (Sum.elim s u) t)) ∧
        ∀ t : Fin k → M, (∀ i, iRV (t i)) → Holds ϖ U.graph (Sum.elim (Sum.elim s u) t) →
          ∀ i, t i ≠ iRVZero) ∧
      (∀ t : Fin k → M, {u : Fin U.m → M | (∀ j, iRV (u j)) ∧ Holds ϖ U.dom (Sum.elim s u) ∧
          Holds ϖ U.graph (Sum.elim (Sum.elim s u) t)}.Finite) ∧
      (∀ (j : Fin U.form.r) (u : Fin U.m → M), (∀ i, iRV (u i)) →
        Holds ϖ U.dom (Sum.elim s u) →
          (∃! t : M, iRV t ∧
            Holds ϖ (U.form.pres j).graph (Sum.elim (Sum.elim s u) (fun _ => t))) ∧
          ∀ t : M, iRV t →
            Holds ϖ (U.form.pres j).graph (Sum.elim (Sum.elim s u) (fun _ => t)) → t ≠ iRVZero))

end RVCode

namespace VFCode

variable {p q k : ℕ} (A : VFCode p q k)

/-- **Definition 4.3** for `μVF[k]`: `A` is a definable family over `B` of objects of `μVF[k]` in
the model `M` with `ϖ` named: `A ⊆ B × VF^k × RV^m`, the fibres over the VF coordinates are finite,
and the presentations define functions into `RV \ {∞}`. -/
def IsFamily (B : LRVpt.Formula (Fin p ⊕ Fin q)) {M : Type} [LRV.Structure M] (ϖ : M) : Prop :=
  ∀ s : Fin p ⊕ Fin q → M, IsSorted s →
    (∀ x : Fin k ⊕ Fin A.m → M, IsSorted x → Holds ϖ A.dom (Sum.elim s x) → Holds ϖ B s) ∧
    (Holds ϖ B s →
      (∀ a : Fin k → M, (∀ i, iVF (a i)) → {t : Fin A.m → M | (∀ j, iRV (t j)) ∧
          Holds ϖ A.dom (Sum.elim s (Sum.elim a t))}.Finite) ∧
      (∀ (j : Fin A.form.r) (x : Fin k ⊕ Fin A.m → M), IsSorted x →
        Holds ϖ A.dom (Sum.elim s x) →
          (∃! t : M, iRV t ∧
            Holds ϖ (A.form.pres j).graph (Sum.elim (Sum.elim s x) (fun _ => t))) ∧
          ∀ t : M, iRV t →
            Holds ϖ (A.form.pres j).graph (Sum.elim (Sum.elim s x) (fun _ => t)) → t ≠ iRVZero))

end VFCode

/-! ## Codes realizing objects over a henselian realization -/

namespace RVCode

variable {p q k : ℕ} (U : RVCode p q k)

/-- The objects of `μRV[k]_𝕄` over the henselian realization `R`. -/
abbrev Obj (R : HenRealization) (k : ℕ) : Type :=
  GammaGroundMeasuredRVObject R.hc R.S.toGammaGroundContext.base k

/-- The code `U` at the parameters `s` (in the ambient `M`, with `ϖ` named) defines the object `W`
of `μRV[k]` over the base `ground`. -/
structure RealizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ground : SpecialTransformations.Section3.GammaParameters.Base (M := M))
    (ϖ : M) (s : Fin p ⊕ Fin q → M) (W : GammaGroundMeasuredRVObject hc ground k) : Prop where
  arity : W.underlying.arity = U.m
  dom : ∀ u : Fin U.m → CanonicalRV.RVSort M,
    (fun j => u (Fin.cast arity j)) ∈ W.underlying.domain.carrier ↔
      Holds ϖ U.dom (Sum.elim s (fun j => (u j).val))
  graph : ∀ (w : W.underlying.domain) (t : Fin k → M), (∀ i, iRV (t i)) →
    (Holds ϖ U.graph (Sum.elim (Sum.elim s (fun j => (w.val (Fin.cast arity.symm j)).val)) t) ↔
      t = fun i => ((W.underlying.volume w).val i).val)
  form : ∀ w : W.underlying.domain, ∃ γ : Fin U.form.r → Section2.Γ M,
    (∀ j, ∃ t : DiamondIntegral.Section2.RV M,
      (∀ t' : M, iRV t' →
        (Holds ϖ (U.form.pres j).graph
            (Sum.elim (Sum.elim s (fun j => (w.val (Fin.cast arity.symm j)).val)) (fun _ => t')) ↔
          t' = t.val.val)) ∧
      γ j ^ (U.form.pres j).n = DiamondIntegral.Section2.rvFiniteValue t) ∧
    gammaGroundFormValue W.form w = ∏ j, γ j

/-- The code `U` at the parameters `s` defines the object `W` of `μRV[k]_𝕄`, over the henselian
realization `R`. -/
abbrev Realizes (R : HenRealization) (s : Fin p ⊕ Fin q → R.M) (W : Obj R k) : Prop :=
  U.RealizesIn R.hc R.S.toGammaGroundContext.base R.ϖ s W

end RVCode

namespace VFCode

variable {p q k : ℕ} (A : VFCode p q k)

/-- The objects of `μVF[k]_𝕄` over the henselian realization `R`. -/
abbrev Obj (R : HenRealization) (k : ℕ) : Type :=
  GammaGroundMeasuredVFData R.hc R.S.toGammaGroundContext.base k

/-- The code `A` at the parameters `s` (in the ambient `M`, with `ϖ` named) defines the object `W`
of `μVF[k]` over the base `ground`. -/
structure RealizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ground : SpecialTransformations.Section3.GammaParameters.Base (M := M))
    (ϖ : M) (s : Fin p ⊕ Fin q → M) (W : GammaGroundMeasuredVFData hc ground k) : Prop where
  arity : W.arity = A.m
  dom : ∀ (x : Fin k → DiamondIntegral.Section2.VF M) (t : Fin A.m → CanonicalRV.RVSort M),
    (x, fun j => t (Fin.cast arity j)) ∈ W.domain.carrier ↔
      Holds ϖ A.dom (Sum.elim s (Sum.elim (fun i => (x i).val) (fun j => (t j).val)))
  form : ∀ w : W.domain, ∃ γ : Fin A.form.r → Section2.Γ M,
    (∀ j, ∃ t : DiamondIntegral.Section2.RV M,
      (∀ t' : M, iRV t' →
        (Holds ϖ (A.form.pres j).graph
            (Sum.elim (Sum.elim s (Sum.elim (fun i => (w.val.1 i).val)
              (fun j => (w.val.2 (Fin.cast arity.symm j)).val))) (fun _ => t')) ↔
          t' = t.val.val)) ∧
      γ j ^ (A.form.pres j).n = DiamondIntegral.Section2.rvFiniteValue t) ∧
    gammaGroundFormValue W.form w = ∏ j, γ j

/-- The code `A` at the parameters `s` defines the object `W` of `μVF[k]_𝕄`, over the henselian
realization `R`. -/
abbrev Realizes (R : HenRealization) (s : Fin p ⊕ Fin q → R.M) (W : Obj R k) : Prop :=
  A.RealizesIn R.hc R.S.toGammaGroundContext.base R.ϖ s W

end VFCode

end SpecializingHK.PaperI.Section4
