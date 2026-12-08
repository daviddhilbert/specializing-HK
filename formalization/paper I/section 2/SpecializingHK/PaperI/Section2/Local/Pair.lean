import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LocalField.Basic
import SpecializingHK.PaperI.Section2.Logic.PointedRV

/-!
# Pointed nonarchimedean local fields

Paper I, §4.1 (the local-field part of the integration test of the blueprint).

A nonarchimedean local field is a field `L` with `[ValuativeRel L] [TopologicalSpace L]
[IsNonarchimedeanLocalField L]` in Mathlib's sense (a locally compact, nondiscrete field whose
topology comes from its valuation); these are the finite extensions of `ℚ_p` and of
`𝔽_p((t))`. Its valuation `vL L` is Mathlib's multiplicative one, with values in
`ValueGroupWithZero L`.

As an `L_RV`-structure, `L` is `VFRV (vL L) = L ⊕ RV_∞(L)` with `RV_∞(L) = RV(L) ∪ {∞} = L^×/(1 + 𝔪_L) ∪ {∞}`.
A point `ϖ_L` is a nonzero element of the maximal ideal (`IsPoint`), and `(L, ϖ_L)` is the
`L_RV(ϖ)`-structure `Pointed (VFRV (vL L)) (Sum.inl ϖ_L)`. The class `𝔏` of the paper is the
class of these pairs; `PointedLocalField` bundles one of them.
-/

open ValuativeRel FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0

namespace SpecializingHK.PaperI.Section2

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- The valuation of `L` (Mathlib's multiplicative convention: `vL L x < 1` iff `x ∈ 𝔪_L`). -/
noncomputable abbrev vL : Valuation L (ValueGroupWithZero L) := ValuativeRel.valuation L

/-- `RV_∞(L) = RV(L) ∪ {∞} = L^×/(1 + 𝔪_L) ∪ {∞}`; the element `none` is `∞ = rv 0`. -/
abbrev RVL : Type := RVCalc.RV (vL L)

/-- `RV(L) = L^×/(1 + 𝔪_L)`. -/
abbrev RVLUnit : Type := RVCalc.RVUnit (vL L)

/-- The leading-term map `rv : L → RV_∞(L)`. -/
noncomputable abbrev rvL : L → RVL L := RVCalc.rv (vL L)

/-- `L` as an `L_RV`-structure. -/
abbrev LocalStruct : Type := VFRV (vL L)

/-- The maximal ideal `𝔪_L`, as a set. -/
def maxIdeal : Set L := {x | vL L x < 1}

/-- The valuation ring `𝒪_L`, as a set. -/
def integers : Set L := {x | vL L x ≤ 1}

/-- The cardinality `q_L` of the residue field. -/
noncomputable def q : ℕ := Nat.card 𝓀[L]

/-- The characteristic `p_L` of the residue field. -/
noncomputable def p : ℕ := ringChar 𝓀[L]

theorem one_lt_q : 1 < q L := Finite.one_lt_card

theorem p_prime : (p L).Prime := CharP.prime_ringChar 𝓀[L]

/-- `q_L` is a power of `p_L`. -/
theorem exists_q_eq_p_pow : ∃ n : ℕ, 0 < n ∧ q L = p L ^ n := by
  let := Fintype.ofFinite 𝓀[L]
  obtain ⟨n, _, hn⟩ := FiniteField.card 𝓀[L] (ringChar 𝓀[L])
  exact ⟨n, n.pos, by simpa only [q, p, Nat.card_eq_fintype_card] using hn⟩

/-- A distinguished point of `L`: a nonzero element of the maximal ideal. -/
def IsPoint (ϖ : L) : Prop := ϖ ≠ 0 ∧ vL L ϖ < 1

/-- The pointed field `(L, ϖ)` as an `L_RV(ϖ)`-structure. -/
abbrev PointedLocalStruct (ϖ : L) : Type := Pointed (LocalStruct L) (Sum.inl ϖ)

/-- `(L, ϖ)` satisfies the point axiom of `L_RV(ϖ)` exactly when `ϖ` is a point. -/
theorem pointAxiom_iff (ϖ : L) :
    PointedLocalStruct L ϖ ⊨ pointAxiom ↔ IsPoint L ϖ :=
  realize_pointAxiom (vL L) ϖ

/-- A member of the class `𝔏` of paper I: a nonarchimedean local field `L` with a point
`ϖ_L ∈ 𝔪_L \ {0}`. -/
structure PointedLocalField where
  /-- the field -/
  carrier : Type
  [field : Field carrier]
  [valuativeRel : ValuativeRel carrier]
  [topology : TopologicalSpace carrier]
  [localField : IsNonarchimedeanLocalField carrier]
  /-- the distinguished point `ϖ_L` -/
  point : carrier
  isPoint : IsPoint carrier point

attribute [instance] PointedLocalField.field PointedLocalField.valuativeRel
  PointedLocalField.topology PointedLocalField.localField

end SpecializingHK.PaperI.Section2
