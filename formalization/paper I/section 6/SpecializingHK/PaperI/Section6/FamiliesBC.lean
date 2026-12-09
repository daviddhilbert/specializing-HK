import SpecializingHK.PaperI.Section6.LocalFields
import SpecializingHK.PaperI.Section6.RootBridge
import SpecializingHK.PaperI.Section4.Transfer

/-!
# Paper I, §6 (`B_C` paragraph): definable families over `C` and over `B_C`

After Lemma 6.1, the paper explains how a definable set `C` over `𝕊_{E,ϖ}`, given by a formula
`φ_C(ϑ, z)`, becomes `B_C = {(y, z) | P(y) = 0 ∧ φ_C(y, z)}` (`familyBaseE P C`) over `𝕊_ϖ`, and
how "a definable family over `C` becomes a definable family over `B_C`."

This file formalizes that correspondence for Section 4's definable-family notions (`RVCode.IsFamily`,
`RVCode.PaperFamily`, `VFCode.IsFamily`, `VFCode.PaperFamily`, Definition 4.3 + Convention 4.2):

* `IsRVFamilyAtRoot` / `PaperRVFamilyAtRoot` and `IsVFFamilyAtRoot` / `PaperVFFamilyAtRoot`:
  the Section 4 family conditions for a code of parameter arity `(p + 1, q)` restricted to the
  fibre `y = θ` at a fixed root `θ` of `P`.
* `guardRootRV` / `guardRootVF`: conjoining `rootFormula P` on VF parameter `0` to `dom`, so that
  the domain projects into `B_C` (first conjunct of `IsFamily`). Guarding preserves quantifier-freeness
  (`guardRootRV_isQF`, `guardRootVF_isQF`), preserves realizations at any root
  (`guardRootRV_realizesIn_iff`, `guardRootVF_realizesIn_iff`), and leaves local evaluations on
  rooted local fields unchanged (`guardRootRV_evL`, `guardRootVF_volL`).
* `isFamily_familyBaseE`, `paperFamily_familyBaseE`, `vf_isFamily_familyBaseE`,
  `vf_paperFamily_familyBaseE`: in a `κ`-saturated (`1 < κ`) pointed model `(M, ϖ)` of `ACVFpt`
  with `Irreducible (polyQ P)` and a root `θ` of `P`, a definable family over `C` at `θ` becomes
  (after guarding `dom` by `rootFormula P`, or directly if `dom` already implies `P(y) = 0`,
  `*_of_dom_root`) a definable family over `B_C = familyBaseE P C`.
  Because `v(ϖ) < 1` and `v` is trivial on `ℚ`, the single element `c = θ + ϖ` uniquely identifies
  `θ` among the roots of `P` (via `v(c - y) < 1`) and recovers `ϖ = c - θ`; hence `1 < κ`
  saturation yields uniform fibre bounds at `θ`, and root-type transfer (`holds_iff_of_root`) moves
  all first-order family conditions from `θ` to every root of `P`.
* Conversely, any definable family over `B_C` restricts to a definable family over `C` at every
  root (`isRVFamilyAtRoot_of_isFamily`, `paperRVFamilyAtRoot_of_paperFamily`,
  `isVFFamilyAtRoot_of_isFamily`, `paperVFFamilyAtRoot_of_paperFamily`, and the guarded versions).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section6
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section6

open Section2 Section4

variable {p q k : ℕ}

section HoldsLemmas

variable {K : Type} [LRV.Structure K] {ϖ : K} {α β : Type}

private theorem holds_and' (φ ψ : LRVpt.Formula α) (a : α → K) :
    Holds ϖ (φ ⊓ ψ) a ↔ Holds ϖ φ a ∧ Holds ϖ ψ a :=
  Formula.realize_inf

private theorem holds_imp' (φ ψ : LRVpt.Formula α) (a : α → K) :
    Holds ϖ (φ.imp ψ) a ↔ (Holds ϖ φ a → Holds ϖ ψ a) :=
  Formula.realize_imp

private theorem holds_iInf' {ι : Type} [Finite ι] (φ : ι → LRVpt.Formula α) (a : α → K) :
    Holds ϖ (Formula.iInf φ) a ↔ ∀ i, Holds ϖ (φ i) a :=
  Formula.realize_iInf

private theorem holds_relabel' (φ : LRVpt.Formula α) (g : α → β) (a : β → K) :
    Holds ϖ (φ.relabel g) a ↔ Holds ϖ φ (a ∘ g) :=
  Formula.realize_relabel

private theorem holds_iAlls' [Finite β] (φ : LRVpt.Formula (α ⊕ β)) (a : α → K) :
    Holds ϖ (φ.iAlls β) a ↔ ∀ t : β → K, Holds ϖ φ (Sum.elim a t) :=
  Formula.realize_iAlls

end HoldsLemmas

/-! ## Definable families over `C` at a fixed root -/

/-- **Definable RV family over `C` at a fixed root `θ`.** The Section 4 Definition 4.3 conditions
for a code `U : RVCode (p + 1) q k` (with root variable in VF parameter `0`) restricted to the
fibre `y = θ` over parameters `s ∈ C(θ, ·)`. -/
def IsRVFamilyAtRoot (U : RVCode (p + 1) q k) (C : LRVpt.Formula (Params (p + 1) q))
    {M : Type} [LRV.Structure M] (ϖ θ : M) : Prop :=
  ∀ s : Params p q → M, IsSorted s →
    (∀ u : Fin U.m → M, (∀ j, iRV (u j)) →
      Holds ϖ U.dom (Sum.elim (pack θ s) u) → Holds ϖ C (pack θ s)) ∧
    (Holds ϖ C (pack θ s) →
      (∀ u : Fin U.m → M, (∀ j, iRV (u j)) → Holds ϖ U.dom (Sum.elim (pack θ s) u) →
        (∃! t : Fin k → M, (∀ i, iRV (t i)) ∧
          Holds ϖ U.graph (Sum.elim (Sum.elim (pack θ s) u) t)) ∧
        ∀ t : Fin k → M, (∀ i, iRV (t i)) →
          Holds ϖ U.graph (Sum.elim (Sum.elim (pack θ s) u) t) → ∀ i, t i ≠ iRVZero) ∧
      (∀ t : Fin k → M, (∀ i, iRV (t i)) → {u : Fin U.m → M | (∀ j, iRV (u j)) ∧
          Holds ϖ U.dom (Sum.elim (pack θ s) u) ∧
          Holds ϖ U.graph (Sum.elim (Sum.elim (pack θ s) u) t)}.Finite) ∧
      (∀ (j : Fin U.form.r) (u : Fin U.m → M), (∀ i, iRV (u i)) →
        Holds ϖ U.dom (Sum.elim (pack θ s) u) →
          (∃! t : M, iRV t ∧
            Holds ϖ (U.form.pres j).graph (Sum.elim (Sum.elim (pack θ s) u) (fun _ => t))) ∧
          ∀ t : M, iRV t →
            Holds ϖ (U.form.pres j).graph (Sum.elim (Sum.elim (pack θ s) u) (fun _ => t)) →
              t ≠ iRVZero))

/-- **Definition 4.3 + Convention 4.2 at a fixed root `θ` (RV case).** A quantifier-free code `U`
forming a definable family of objects of `μRV[k]` over a quantifier-free base `C` at the root
`θ`. -/
structure PaperRVFamilyAtRoot (U : RVCode (p + 1) q k) (C : LRVpt.Formula (Params (p + 1) q))
    {M : Type} [LRV.Structure M] (ϖ θ : M) : Prop where
  /-- `C` is given by a quantifier-free `L_RV(ϖ)`-formula (with `ϑ` as VF parameter `0`). -/
  base_isQF : C.IsQF
  /-- All formulas of `U` are quantifier-free (Convention 4.2). -/
  code_isQF : U.IsQF
  /-- The fibrewise family conditions hold at the fixed root `θ`. -/
  isFamily : IsRVFamilyAtRoot U C ϖ θ

/-- **Definable VF family over `C` at a fixed root `θ`.** The Section 4 Definition 4.3 conditions
for a code `A : VFCode (p + 1) q k` (with root variable in VF parameter `0`) restricted to the
fibre `y = θ` over parameters `s ∈ C(θ, ·)`. -/
def IsVFFamilyAtRoot (A : VFCode (p + 1) q k) (C : LRVpt.Formula (Params (p + 1) q))
    {M : Type} [LRV.Structure M] (ϖ θ : M) : Prop :=
  ∀ s : Params p q → M, IsSorted s →
    (∀ x : Fin k ⊕ Fin A.m → M, IsSorted x →
      Holds ϖ A.dom (Sum.elim (pack θ s) x) → Holds ϖ C (pack θ s)) ∧
    (Holds ϖ C (pack θ s) →
      (∀ a : Fin k → M, (∀ i, iVF (a i)) → {t : Fin A.m → M | (∀ j, iRV (t j)) ∧
          Holds ϖ A.dom (Sum.elim (pack θ s) (Sum.elim a t))}.Finite) ∧
      (∀ (j : Fin A.form.r) (x : Fin k ⊕ Fin A.m → M), IsSorted x →
        Holds ϖ A.dom (Sum.elim (pack θ s) x) →
          (∃! t : M, iRV t ∧
            Holds ϖ (A.form.pres j).graph (Sum.elim (Sum.elim (pack θ s) x) (fun _ => t))) ∧
          ∀ t : M, iRV t →
            Holds ϖ (A.form.pres j).graph (Sum.elim (Sum.elim (pack θ s) x) (fun _ => t)) →
              t ≠ iRVZero))

/-- **Definition 4.3 + Convention 4.2 at a fixed root `θ` (VF case).** A quantifier-free code `A`
forming a definable family of objects of `μVF[k]` over a quantifier-free base `C` at the root
`θ`. -/
structure PaperVFFamilyAtRoot (A : VFCode (p + 1) q k) (C : LRVpt.Formula (Params (p + 1) q))
    {M : Type} [LRV.Structure M] (ϖ θ : M) : Prop where
  /-- `C` is given by a quantifier-free `L_RV(ϖ)`-formula (with `ϑ` as VF parameter `0`). -/
  base_isQF : C.IsQF
  /-- All formulas of `A` are quantifier-free (Convention 4.2). -/
  code_isQF : A.IsQF
  /-- The fibrewise family conditions hold at the fixed root `θ`. -/
  isFamily : IsVFFamilyAtRoot A C ϖ θ

/-! ## Root-guarded codes -/

/-- Conjoin `P(y) = 0` on VF parameter `0` to the domain formula of an `RVCode`, ensuring that
the domain projects into `B_C`. -/
def guardRootRV (P : Polynomial ℤ) (U : RVCode (p + 1) q k) : RVCode (p + 1) q k where
  m := U.m
  dom := rootFormula P (Sum.inl (Sum.inl 0)) ⊓ U.dom
  graph := U.graph
  form := U.form

/-- Conjoin `P(y) = 0` on VF parameter `0` to the domain formula of a `VFCode`, ensuring that
the domain projects into `B_C`. -/
def guardRootVF (P : Polynomial ℤ) (A : VFCode (p + 1) q k) : VFCode (p + 1) q k where
  m := A.m
  dom := rootFormula P (Sum.inl (Sum.inl 0)) ⊓ A.dom
  form := A.form

/-- Guarding an `RVCode` by `rootFormula P` preserves quantifier-freeness. -/
theorem guardRootRV_isQF (P : Polynomial ℤ) {U : RVCode (p + 1) q k} (hU : U.IsQF) :
    (guardRootRV P U).IsQF :=
  ⟨(rootFormula_isQF P _).inf hU.1, hU.2.1, hU.2.2⟩

/-- Guarding a `VFCode` by `rootFormula P` preserves quantifier-freeness. -/
theorem guardRootVF_isQF (P : Polynomial ℤ) {A : VFCode (p + 1) q k} (hA : A.IsQF) :
    (guardRootVF P A).IsQF :=
  ⟨(rootFormula_isQF P _).inf hA.1, hA.2⟩

private theorem isQF_of_inf {L : Language} {α : Type} {n : ℕ} {φ ψ : L.BoundedFormula α n}
    (h : (φ ⊓ ψ).IsQF) : φ.IsQF ∧ ψ.IsQF := by
  change (BoundedFormula.not (φ.imp ψ.not)).IsQF at h
  cases h with
  | of_isAtomic ha => cases ha
  | imp h1 _ =>
    cases h1 with
    | of_isAtomic ha => cases ha
    | imp hφ h2 =>
      cases h2 with
      | of_isAtomic ha => cases ha
      | imp hψ _ => exact ⟨hφ, hψ⟩

private theorem holds_rootFormula_param0 {M : Type} [LRV.Structure M] {β : Type} (ϖ : M)
    (P : Polynomial ℤ) (a : Params (p + 1) q → M) (u : β → M) :
    Holds ϖ (rootFormula P (Sum.inl (Sum.inl 0))) (Sum.elim a u) ↔
      IsRootAt ϖ P (a (Sum.inl 0)) := by
  change (rootFormula P (Sum.inl (Sum.inl 0))).Realize (M := Pointed M ϖ) (Sum.elim a u) ↔
    (rootFormula P (0 : Fin 1)).Realize (M := Pointed M ϖ) ![a (Sum.inl 0)]
  rw [rootFormula, rootFormula, Formula.realize_relabel, Formula.realize_relabel]
  rfl

/-- The guarded RV domain holds iff VF parameter `0` is a root of `P` and the original domain
holds. -/
theorem holds_guardRootRV_dom_iff {M : Type} [LRV.Structure M] (ϖ : M) (P : Polynomial ℤ)
    (U : RVCode (p + 1) q k) (a : Params (p + 1) q → M) (u : Fin U.m → M) :
    Holds ϖ (guardRootRV P U).dom (Sum.elim a u) ↔
      IsRootAt ϖ P (a (Sum.inl 0)) ∧ Holds ϖ U.dom (Sum.elim a u) :=
  (holds_and' _ _ _).trans (and_congr_left' (holds_rootFormula_param0 ϖ P a u))

/-- The guarded VF domain holds iff VF parameter `0` is a root of `P` and the original domain
holds. -/
theorem holds_guardRootVF_dom_iff {M : Type} [LRV.Structure M] (ϖ : M) (P : Polynomial ℤ)
    (A : VFCode (p + 1) q k) (a : Params (p + 1) q → M) (x : Fin k ⊕ Fin A.m → M) :
    Holds ϖ (guardRootVF P A).dom (Sum.elim a x) ↔
      IsRootAt ϖ P (a (Sum.inl 0)) ∧ Holds ϖ A.dom (Sum.elim a x) :=
  (holds_and' _ _ _).trans (and_congr_left' (holds_rootFormula_param0 ϖ P a x))

/-! ### Local evaluations and realizations of guarded codes -/

private theorem isRootAt_rootedLocalField (P : Polynomial ℤ) (T : RootedLocalField P) :
    IsRootAt T.toPointedLocalField.pt P (Sum.inl T.theta : T.toPointedLocalField.K) := by
  rw [isRootAt_iff, holds_rootFormula_iff_of_fieldInterpretation
    (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL T.toPointedLocalField.carrier))]
  exact ⟨T.theta, rfl, T.root_eq⟩

/-- On a rooted local field at `Fin.cons T.theta b`, the root-guarded RV code has the same local
points as the original code. -/
theorem guardRootRV_pointsL (P : Polynomial ℤ) (U : RVCode (p + 1) q k)
    (T : RootedLocalField P) (b : Fin p → T.toPointedLocalField.carrier)
    (c : Fin q → T.toPointedLocalField.RV) :
    (guardRootRV P U).pointsL T.toPointedLocalField (Fin.cons T.theta b) c =
      U.pointsL T.toPointedLocalField (Fin.cons T.theta b) c := by
  ext u
  change Holds T.toPointedLocalField.pt (guardRootRV P U).dom
      (Sum.elim (T.toPointedLocalField.assign (Fin.cons T.theta b) c)
        (T.toPointedLocalField.rvAssign u)) ↔ _
  rw [holds_guardRootRV_dom_iff]
  have hr : IsRootAt T.toPointedLocalField.pt P
      (T.toPointedLocalField.assign (Fin.cons T.theta b) c (Sum.inl 0)) :=
    isRootAt_rootedLocalField P T
  simp only [hr, true_and]
  rfl

/-- On a rooted local field at `Fin.cons T.theta b`, the root-guarded RV code has the same local
evaluation `ev_L` as the original code. -/
theorem guardRootRV_evL (P : Polynomial ℤ) (U : RVCode (p + 1) q k)
    (T : RootedLocalField P) (b : Fin p → T.toPointedLocalField.carrier)
    (c : Fin q → T.toPointedLocalField.RV) :
    (guardRootRV P U).evL T.toPointedLocalField (Fin.cons T.theta b) c =
      U.evL T.toPointedLocalField (Fin.cons T.theta b) c := by
  unfold RVCode.evL
  let e : (guardRootRV P U).pointsL T.toPointedLocalField (Fin.cons T.theta b) c ≃
      U.pointsL T.toPointedLocalField (Fin.cons T.theta b) c :=
    Equiv.subtypeEquivRight fun u => Set.ext_iff.mp (guardRootRV_pointsL P U T b c) u
  exact e.tsum_eq (fun u : U.pointsL T.toPointedLocalField (Fin.cons T.theta b) c =>
    qpowQ T.toPointedLocalField.carrier
      (U.weightL T.toPointedLocalField (Fin.cons T.theta b) c u.val))

/-- On a rooted local field at `Fin.cons T.theta b`, the root-guarded VF code has the same local
VF fibres as the original code. -/
theorem guardRootVF_fibreL (P : Polynomial ℤ) (A : VFCode (p + 1) q k)
    (T : RootedLocalField P) (b : Fin p → T.toPointedLocalField.carrier)
    (c : Fin q → T.toPointedLocalField.RV) (t : Fin A.m → T.toPointedLocalField.RV) :
    (guardRootVF P A).fibreL T.toPointedLocalField (Fin.cons T.theta b) c t =
      A.fibreL T.toPointedLocalField (Fin.cons T.theta b) c t := by
  ext x
  change Holds T.toPointedLocalField.pt (guardRootVF P A).dom
      (Sum.elim (T.toPointedLocalField.assign (Fin.cons T.theta b) c)
        (T.toPointedLocalField.assign x t)) ↔ _
  rw [holds_guardRootVF_dom_iff]
  have hr : IsRootAt T.toPointedLocalField.pt P
      (T.toPointedLocalField.assign (Fin.cons T.theta b) c (Sum.inl 0)) :=
    isRootAt_rootedLocalField P T
  simp only [hr, true_and]
  rfl

/-- On a rooted local field at `Fin.cons T.theta b`, the root-guarded VF code has the same local
volume `vol_L` as the original code. -/
theorem guardRootVF_volL (P : Polynomial ℤ) (A : VFCode (p + 1) q k)
    (T : RootedLocalField P) (b : Fin p → T.toPointedLocalField.carrier)
    (c : Fin q → T.toPointedLocalField.RV) :
    (guardRootVF P A).volL T.toPointedLocalField (Fin.cons T.theta b) c =
      A.volL T.toPointedLocalField (Fin.cons T.theta b) c := by
  unfold VFCode.volL
  refine tsum_congr fun t => ?_
  rw [guardRootVF_fibreL P A T b c t]
  rfl

/-- At any root `y` of `P`, the root-guarded RV code realizes the same objects as the original
code. -/
theorem guardRootRV_realizesIn_iff {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (ground : SpecialTransformations.Section3.GammaParameters.Base (M := M))
    (ϖ : M) (P : Polynomial ℤ) (U : RVCode (p + 1) q k)
    {y : M} (hy : IsRootAt ϖ P y) (s : Params p q → M)
    (W : GammaGroundMeasuredRVObject hc ground k) :
    (guardRootRV P U).RealizesIn hc ground ϖ (pack y s) W ↔
      U.RealizesIn hc ground ϖ (pack y s) W := by
  have hdom (u : Fin U.m → M) :
      Holds ϖ (guardRootRV P U).dom (Sum.elim (pack y s) u) ↔
        Holds ϖ U.dom (Sum.elim (pack y s) u) := by
    rw [holds_guardRootRV_dom_iff]
    exact and_iff_right hy
  constructor
  · intro h
    exact ⟨h.arity, fun u => (h.dom u).trans (hdom _), h.graph, h.form⟩
  · intro h
    exact ⟨h.arity, fun u => (h.dom u).trans (hdom _).symm, h.graph, h.form⟩

/-- At any root `y` of `P`, the root-guarded VF code realizes the same objects as the original
code. -/
theorem guardRootVF_realizesIn_iff {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (ground : SpecialTransformations.Section3.GammaParameters.Base (M := M))
    (ϖ : M) (P : Polynomial ℤ) (A : VFCode (p + 1) q k)
    {y : M} (hy : IsRootAt ϖ P y) (s : Params p q → M)
    (W : GammaGroundMeasuredVFData hc ground k) :
    (guardRootVF P A).RealizesIn hc ground ϖ (pack y s) W ↔
      A.RealizesIn hc ground ϖ (pack y s) W := by
  have hdom (x : Fin k ⊕ Fin A.m → M) :
      Holds ϖ (guardRootVF P A).dom (Sum.elim (pack y s) x) ↔
        Holds ϖ A.dom (Sum.elim (pack y s) x) := by
    rw [holds_guardRootVF_dom_iff]
    exact and_iff_right hy
  constructor
  · intro h
    exact ⟨h.arity, fun x t => (h.dom x t).trans (hdom _), h.form⟩
  · intro h
    exact ⟨h.arity, fun x t => (h.dom x t).trans (hdom _).symm, h.form⟩

/-! ## Converse direction: restricting a family over `B_C` to every root -/

private theorem isVF_of_isRootAt' {M : Type} [LRV.Structure M] {ϖ : M} {P : Polynomial ℤ}
    {y : M} (hy : IsRootAt ϖ P y) : iVF y := by
  rw [IsRootAt, Holds, rootFormula, Formula.realize_relabel] at hy
  change (_ ⊓ _ : LRVpt.Formula (Fin 1)).Realize (M := Pointed M ϖ) _ at hy
  have hv := (Formula.realize_inf.mp hy).1
  exact (Formula.realize_rel₁ (L := LRVpt) (M := Pointed M ϖ) (R := Sum.inl Rel.memVF)
    (t := .var 0) (v := ![y] ∘ fun _ => 0)).mp hv

private theorem pack_head_tail' {M : Type} (a : Params (p + 1) q → M) :
    pack (a (Sum.inl 0)) (a ∘ Sum.map Fin.succ id) = a := by
  funext i
  rcases i with i | i
  · exact Fin.cases rfl (fun _ => rfl) i
  · rfl

/-- **Converse (RV case).** A definable RV family over `B_C` restricts to a definable RV family
over `C` at every root `y` of `P`. -/
theorem isRVFamilyAtRoot_of_isFamily {M : Type} [LRV.Structure M] {ϖ : M}
    (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q)) (U : RVCode (p + 1) q k)
    (hU : U.IsFamily (familyBaseE P C) ϖ) {y : M} (hy : IsRootAt ϖ P y) :
    IsRVFamilyAtRoot U C ϖ y := by
  intro s hs
  have hpack := hU (pack y s) ((isSorted_pack_iff y s).mpr ⟨isVF_of_isRootAt' hy, hs⟩)
  refine ⟨fun u hu hd => ((holds_familyBaseE_pack_iff ϖ P C y s).mp (hpack.1 u hu hd)).2,
    fun hC => hpack.2 ((holds_familyBaseE_pack_iff ϖ P C y s).mpr ⟨hy, hC⟩)⟩

/-- **Converse (RV `PaperFamily` case).** A quantifier-free definable RV family over `B_C`
restricts to a quantifier-free definable RV family over `C` at every root `y` of `P`. -/
theorem paperRVFamilyAtRoot_of_paperFamily {M : Type} [LRV.Structure M] {ϖ : M}
    (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q)) (U : RVCode (p + 1) q k)
    (hU : U.PaperFamily (familyBaseE P C) ϖ) {y : M} (hy : IsRootAt ϖ P y) :
    PaperRVFamilyAtRoot U C ϖ y :=
  ⟨(isQF_of_inf hU.base_isQF).2, hU.code_isQF,
    isRVFamilyAtRoot_of_isFamily P C U hU.isFamily hy⟩

/-- **Converse (VF case).** A definable VF family over `B_C` restricts to a definable VF family
over `C` at every root `y` of `P`. -/
theorem isVFFamilyAtRoot_of_isFamily {M : Type} [LRV.Structure M] {ϖ : M}
    (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q)) (A : VFCode (p + 1) q k)
    (hA : A.IsFamily (familyBaseE P C) ϖ) {y : M} (hy : IsRootAt ϖ P y) :
    IsVFFamilyAtRoot A C ϖ y := by
  intro s hs
  have hpack := hA (pack y s) ((isSorted_pack_iff y s).mpr ⟨isVF_of_isRootAt' hy, hs⟩)
  refine ⟨fun x hx hd => ((holds_familyBaseE_pack_iff ϖ P C y s).mp (hpack.1 x hx hd)).2,
    fun hC => hpack.2 ((holds_familyBaseE_pack_iff ϖ P C y s).mpr ⟨hy, hC⟩)⟩

/-- **Converse (VF `PaperFamily` case).** A quantifier-free definable VF family over `B_C`
restricts to a quantifier-free definable VF family over `C` at every root `y` of `P`. -/
theorem paperVFFamilyAtRoot_of_paperFamily {M : Type} [LRV.Structure M] {ϖ : M}
    (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q)) (A : VFCode (p + 1) q k)
    (hA : A.PaperFamily (familyBaseE P C) ϖ) {y : M} (hy : IsRootAt ϖ P y) :
    PaperVFFamilyAtRoot A C ϖ y :=
  ⟨(isQF_of_inf hA.base_isQF).2, hA.code_isQF,
    isVFFamilyAtRoot_of_isFamily P C A hA.isFamily hy⟩

/-- At any root `y` of `P`, `guardRootRV P U` is a family over `C` at `y` iff `U` is. -/
theorem isRVFamilyAtRoot_guardRootRV_iff {M : Type} [LRV.Structure M] {ϖ : M}
    (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q)) (U : RVCode (p + 1) q k)
    {y : M} (hy : IsRootAt ϖ P y) :
    IsRVFamilyAtRoot (guardRootRV P U) C ϖ y ↔ IsRVFamilyAtRoot U C ϖ y := by
  have hdom (s : Params p q → M) (u : Fin U.m → M) :
      Holds ϖ (guardRootRV P U).dom (Sum.elim (pack y s) u) ↔
        Holds ϖ U.dom (Sum.elim (pack y s) u) := by
    rw [holds_guardRootRV_dom_iff]
    exact and_iff_right hy
  simp only [IsRVFamilyAtRoot, hdom]
  rfl

/-- At any root `y` of `P`, `guardRootVF P A` is a family over `C` at `y` iff `A` is. -/
theorem isVFFamilyAtRoot_guardRootVF_iff {M : Type} [LRV.Structure M] {ϖ : M}
    (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q)) (A : VFCode (p + 1) q k)
    {y : M} (hy : IsRootAt ϖ P y) :
    IsVFFamilyAtRoot (guardRootVF P A) C ϖ y ↔ IsVFFamilyAtRoot A C ϖ y := by
  have hdom (s : Params p q → M) (x : Fin k ⊕ Fin A.m → M) :
      Holds ϖ (guardRootVF P A).dom (Sum.elim (pack y s) x) ↔
        Holds ϖ A.dom (Sum.elim (pack y s) x) := by
    rw [holds_guardRootVF_dom_iff]
    exact and_iff_right hy
  simp only [IsVFFamilyAtRoot, hdom]
  rfl

/-- A guarded RV family over `B_C` restricts to a family over `C` for the unguarded code at every
root `y` of `P`. -/
theorem isRVFamilyAtRoot_of_guardRoot {M : Type} [LRV.Structure M] {ϖ : M}
    (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q)) (U : RVCode (p + 1) q k)
    (hU : (guardRootRV P U).IsFamily (familyBaseE P C) ϖ) {y : M} (hy : IsRootAt ϖ P y) :
    IsRVFamilyAtRoot U C ϖ y :=
  (isRVFamilyAtRoot_guardRootRV_iff P C U hy).mp
    (isRVFamilyAtRoot_of_isFamily P C (guardRootRV P U) hU hy)

/-- A guarded RV `PaperFamily` over `B_C` restricts to a `PaperRVFamilyAtRoot` for the unguarded
code at every root `y` of `P`. -/
theorem paperRVFamilyAtRoot_of_guardRoot {M : Type} [LRV.Structure M] {ϖ : M}
    (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q)) (U : RVCode (p + 1) q k)
    (hU : (guardRootRV P U).PaperFamily (familyBaseE P C) ϖ) {y : M} (hy : IsRootAt ϖ P y) :
    PaperRVFamilyAtRoot U C ϖ y :=
  ⟨(isQF_of_inf hU.base_isQF).2,
    ⟨(isQF_of_inf hU.code_isQF.1).2, hU.code_isQF.2.1, hU.code_isQF.2.2⟩,
    isRVFamilyAtRoot_of_guardRoot P C U hU.isFamily hy⟩

/-- A guarded VF family over `B_C` restricts to a family over `C` for the unguarded code at every
root `y` of `P`. -/
theorem isVFFamilyAtRoot_of_guardRoot {M : Type} [LRV.Structure M] {ϖ : M}
    (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q)) (A : VFCode (p + 1) q k)
    (hA : (guardRootVF P A).IsFamily (familyBaseE P C) ϖ) {y : M} (hy : IsRootAt ϖ P y) :
    IsVFFamilyAtRoot A C ϖ y :=
  (isVFFamilyAtRoot_guardRootVF_iff P C A hy).mp
    (isVFFamilyAtRoot_of_isFamily P C (guardRootVF P A) hA hy)

/-- A guarded VF `PaperFamily` over `B_C` restricts to a `PaperVFFamilyAtRoot` for the unguarded
code at every root `y` of `P`. -/
theorem paperVFFamilyAtRoot_of_guardRoot {M : Type} [LRV.Structure M] {ϖ : M}
    (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q)) (A : VFCode (p + 1) q k)
    (hA : (guardRootVF P A).PaperFamily (familyBaseE P C) ϖ) {y : M} (hy : IsRootAt ϖ P y) :
    PaperVFFamilyAtRoot A C ϖ y :=
  ⟨(isQF_of_inf hA.base_isQF).2,
    ⟨(isQF_of_inf hA.code_isQF.1).2, hA.code_isQF.2⟩,
    isVFFamilyAtRoot_of_guardRoot P C A hA.isFamily hy⟩

/-! ## Single-parameter encoding of `(ϖ, θ)` and uniform fibre bounds at a root -/

section SingleParam

/-- Given a formula `φ(y, x)` in `L_RV(ϖ)` (`y` of index `Fin 1`, `x` of index `Fin d`),
compile it to an `L_RV`-bounded formula in `d` bound variables and a single free parameter `c`
intended to be `θ + ϖ`: `∃ y w, P(y) = 0 ∧ w = c - y ∧ v(w) < 1 ∧ φ[ϖ := w](y, x)`. -/
private def formulaAtRoot (P : Polynomial ℤ) {d : ℕ} (φ : LRVpt.Formula (Fin 1 ⊕ Fin d)) :
    LRV.BoundedFormula Unit d :=
  let I := (Unit ⊕ Fin d) ⊕ Fin 2
  let gφ : Unit ⊕ (Fin 1 ⊕ Fin d) → I :=
    Sum.elim (fun _ => Sum.inr 1)
      (Sum.elim (fun _ => Sum.inr 0) (fun i => Sum.inl (Sum.inr i)))
  let groot : Unit ⊕ Fin 1 → I :=
    Sum.elim (fun _ => Sum.inr 1) (fun _ => Sum.inr 0)
  let vc : LRVpt.Term I := Term.var (Sum.inl (Sum.inl ()))
  let vy : LRVpt.Term I := Term.var (Sum.inr 0)
  let vw : LRVpt.Term I := Term.var (Sum.inr 1)
  let diffPt : LRVpt.Formula I :=
    vw.equal (PtTerm.vfSub vc vy) ⊓ ∼(PtTerm.le (PtTerm.rv vw) PtTerm.rvOne)
  let ψφ : LRV.Formula I := Formula.relabel gφ (BoundedFormula.constantsVarsEquiv φ)
  let ψroot : LRV.Formula I :=
    Formula.relabel groot (BoundedFormula.constantsVarsEquiv (rootFormula P (0 : Fin 1)))
  let ψdiff : LRV.Formula I :=
    Formula.relabel (Sum.elim (fun _ => Sum.inr 1) id) (BoundedFormula.constantsVarsEquiv diffPt)
  let χ : LRV.Formula (Unit ⊕ Fin d) := (ψroot ⊓ ψdiff ⊓ ψφ).iExs (Fin 2)
  BoundedFormula.relabel (Sum.elim Sum.inl Sum.inr) χ

private theorem realize_formulaAtRoot_exists {M : Type} [LRV.Structure M]
    (P : Polynomial ℤ) {d : ℕ} (φ : LRVpt.Formula (Fin 1 ⊕ Fin d)) (c : M) (x : Fin d → M) :
    (formulaAtRoot P φ).Realize (fun _ => c) x ↔
      ∃ y w : M, IsRootAt w P y ∧ w = iVFAdd c (iVFNeg y) ∧ ¬ iLe (iRv w) iRVOne ∧
        Holds w φ (Sum.elim ![y] x) := by
  let I := (Unit ⊕ Fin d) ⊕ Fin 2
  let gφ : Unit ⊕ (Fin 1 ⊕ Fin d) → I :=
    Sum.elim (fun _ => Sum.inr 1)
      (Sum.elim (fun _ => Sum.inr 0) (fun i => Sum.inl (Sum.inr i)))
  let groot : Unit ⊕ Fin 1 → I :=
    Sum.elim (fun _ => Sum.inr 1) (fun _ => Sum.inr 0)
  let vc : LRVpt.Term I := Term.var (Sum.inl (Sum.inl ()))
  let vy : LRVpt.Term I := Term.var (Sum.inr 0)
  let vw : LRVpt.Term I := Term.var (Sum.inr 1)
  let diffPt : LRVpt.Formula I :=
    vw.equal (PtTerm.vfSub vc vy) ⊓ ∼(PtTerm.le (PtTerm.rv vw) PtTerm.rvOne)
  let ψφ : LRV.Formula I := Formula.relabel gφ (BoundedFormula.constantsVarsEquiv φ)
  let ψroot : LRV.Formula I :=
    Formula.relabel groot (BoundedFormula.constantsVarsEquiv (rootFormula P (0 : Fin 1)))
  let ψdiff : LRV.Formula I :=
    Formula.relabel (Sum.elim (fun _ => Sum.inr 1) id) (BoundedFormula.constantsVarsEquiv diffPt)
  let χ : LRV.Formula (Unit ⊕ Fin d) := (ψroot ⊓ ψdiff ⊓ ψφ).iExs (Fin 2)
  have hrel : (formulaAtRoot P φ).Realize (fun _ => c) x ↔
      χ.Realize (Sum.elim (fun _ => c) x) := by
    change (BoundedFormula.relabel (Sum.elim Sum.inl Sum.inr) χ).Realize (fun _ => c) x ↔ _
    rw [BoundedFormula.realize_relabel]
    have hx : x ∘ (Fin.natAdd d : Fin 0 → Fin (d + 0)) = default := Subsingleton.elim _ _
    have hargs : Sum.elim (fun _ : Unit => c) (x ∘ Fin.castAdd 0) ∘ Sum.elim Sum.inl Sum.inr =
        Sum.elim (fun _ => c) x := by
      funext z
      cases z <;> rfl
    rw [hargs, hx]
    rfl
  rw [hrel]
  change ((ψroot ⊓ ψdiff ⊓ ψφ).iExs (Fin 2)).Realize (Sum.elim (fun _ => c) x) ↔ _
  rw [Formula.realize_iExs]
  have hpair : ∀ yw : Fin 2 → M,
      (ψroot ⊓ ψdiff ⊓ ψφ).Realize (Sum.elim (Sum.elim (fun _ => c) x) yw) ↔
        IsRootAt (yw 1) P (yw 0) ∧ yw 1 = iVFAdd c (iVFNeg (yw 0)) ∧
          ¬ iLe (iRv (yw 1)) iRVOne ∧ Holds (yw 1) φ (Sum.elim ![yw 0] x) := by
    intro yw
    let a : I → M := Sum.elim (Sum.elim (fun _ => c) x) yw
    have hφ' : ψφ.Realize a ↔ Holds (yw 1) φ (Sum.elim ![yw 0] x) := by
      rw [Formula.realize_relabel]
      have h := BoundedFormula.realize_constantsVarsEquiv (M := Pointed M (yw 1))
        (φ := φ) (v := Sum.elim ![yw 0] x) (xs := default)
      have ha : a ∘ gφ = Sum.elim (fun _ : Unit => yw 1) (Sum.elim ![yw 0] x) := by
        funext z
        rcases z with _ | (i | i)
        · rfl
        · fin_cases i; rfl
        · rfl
      change (BoundedFormula.constantsVarsEquiv φ).Realize (a ∘ gφ) default ↔ _
      rw [ha]
      exact h
    have hroot' : ψroot.Realize a ↔ IsRootAt (yw 1) P (yw 0) := by
      rw [Formula.realize_relabel]
      have h := BoundedFormula.realize_constantsVarsEquiv (M := Pointed M (yw 1))
        (φ := rootFormula P (0 : Fin 1)) (v := ![yw 0]) (xs := default)
      have ha : a ∘ groot = Sum.elim (fun _ : Unit => yw 1) ![yw 0] := by
        funext z
        rcases z with _ | i
        · rfl
        · fin_cases i; rfl
      change (BoundedFormula.constantsVarsEquiv (rootFormula P (0 : Fin 1))).Realize
        (a ∘ groot) default ↔ _
      rw [ha]
      exact h
    have hdiff' : ψdiff.Realize a ↔
        yw 1 = iVFAdd c (iVFNeg (yw 0)) ∧ ¬ iLe (iRv (yw 1)) iRVOne := by
      rw [Formula.realize_relabel]
      have h := BoundedFormula.realize_constantsVarsEquiv (M := Pointed M (yw 1))
        (φ := diffPt) (v := a) (xs := default)
      have ha : a ∘ Sum.elim (fun _ : Unit => Sum.inr 1) id =
          Sum.elim (fun _ : Unit => yw 1) a := by
        funext z
        cases z <;> rfl
      change (BoundedFormula.constantsVarsEquiv diffPt).Realize
        (a ∘ Sum.elim (fun _ : Unit => Sum.inr 1) id) default ↔ _
      rw [ha]
      refine h.trans ?_
      change diffPt.Realize (M := Pointed M (yw 1)) a ↔ _
      rw [Formula.realize_inf, Formula.realize_equal, Formula.realize_not]
      have hneg : (Term.func (Sum.inl Fn.vfNeg) ![vy] : LRVpt.Term I).realize
          (M := Pointed M (yw 1)) a = iVFNeg (yw 0) :=
        Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed M (yw 1))
          (f := Sum.inl Fn.vfNeg) (t := vy) (v := a)
      have hsub : (PtTerm.vfSub vc vy).realize (M := Pointed M (yw 1)) a =
          iVFAdd c (iVFNeg (yw 0)) :=
        (Term.realize_functions_apply₂ (L := LRVpt) (M := Pointed M (yw 1))
          (f := Sum.inl Fn.vfAdd) (t₁ := vc) (t₂ := Term.func (Sum.inl Fn.vfNeg) ![vy])
          (v := a)).trans (congrArg (iVFAdd c) hneg)
      have hrv : (PtTerm.rv vw).realize (M := Pointed M (yw 1)) a = iRv (yw 1) :=
        Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed M (yw 1))
          (f := Sum.inl Fn.rvMap) (t := vw) (v := a)
      have hone : (PtTerm.rvOne : LRVpt.Term I).realize (M := Pointed M (yw 1)) a = iRVOne := by
        change Structure.funMap (L := LRV) (M := M) Fn.rvOne _ = iRVOne
        exact congrArg (Structure.funMap (L := LRV) (M := M) Fn.rvOne) (Subsingleton.elim _ _)
      have hle : (PtTerm.le (PtTerm.rv vw) PtTerm.rvOne).Realize (M := Pointed M (yw 1)) a ↔
          iLe (iRv (yw 1)) iRVOne := by
        refine (Formula.realize_rel₂ (L := LRVpt) (M := Pointed M (yw 1))
          (R := Sum.inl Rel.rvLe) (t₁ := PtTerm.rv vw) (t₂ := PtTerm.rvOne) (v := a)).trans ?_
        rw [hrv, hone]
        rfl
      rw [hsub, hle]
      rfl
    change (ψroot ⊓ ψdiff ⊓ ψφ).Realize a ↔ _
    simp only [Formula.realize_inf, hroot', hdiff', hφ', and_assoc]
  constructor
  · rintro ⟨yw, hyw⟩
    exact ⟨yw 0, yw 1, (hpair yw).mp hyw⟩
  · rintro ⟨y, w, h⟩
    exact ⟨![y, w], (hpair ![y, w]).mpr h⟩

/-- In a pointed model `(M, ϖ) ⊨ ACVFpt` with a root `θ` of an irreducible polynomial `P ∈ ℤ[X]`,
the single VF element `c = θ + ϖ` uniquely identifies `θ` among all roots of `P` via
`v(c - y) < 1`, and recovers `ϖ = c - θ`. -/
private theorem exists_single_param_of_root {M : Type} [LRV.Structure M] {ϖ θ : M}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ) :
    ∃ c : M, ∀ y w : M,
      (IsRootAt w P y ∧ w = iVFAdd c (iVFNeg y) ∧ ¬ iLe (iRv w) iRVOne) ↔
        y = θ ∧ w = ϖ := by
  obtain ⟨h00, _, hpt⟩ := (modelsTheory_ACVFpt_iff ϖ).mp hM
  have : M ⊨ Axioms.ACVF := model_acvf_of_model00 h00
  have : M ⊨ HenselianTheory.valuedField := valuedField_of_acvf (M := M)
  let Φ := nativeVFMap (Embedding.refl LRV M)
  let v := (Values.presentationValuation (M := M)).comap Φ
  have hv (x y : NativeField.VF M) : NativeValuation.predV x y ↔ v x ≤ v y :=
    Values.presentation_compatible (Φ x) (Φ y)
  have : CharZero (VFType (M := M)) := DiamondIntegral.Section6.vf_charZero_of_model00 h00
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
      | ofNat m =>
        exact Barycentre.natCast_value_one _ Values.presentation_compatible h00 m
          (fun hm => hn (congrArg Int.ofNat hm))
      | negSucc m =>
        rw [Int.cast_negSucc, Valuation.map_neg]
        exact Barycentre.natCast_value_one _ Values.presentation_compatible h00 (m + 1)
          (Nat.succ_ne_zero m)
    rw [hint r.num hnum,
      Barycentre.natCast_value_one _ Values.presentation_compatible h00 r.den r.den_nz,
      div_one]⟩
  obtain ⟨ϖVF, hϖVF, _, hϖlt⟩ := (models_point_iff_native v hv ϖ).mp hpt
  obtain ⟨hθVF, hθeval⟩ := (isVFRoot_iff_native P θ).mp ((isRootAt_iff_isVFRoot ϖ P θ).mp hθ)
  let θVF : NativeField.VF M := ⟨θ, hθVF⟩
  let cVF : NativeField.VF M := θVF + ϖVF
  have hisInt (z : NativeField.VF M) (hz : P.eval₂ (Int.castRingHom (NativeField.VF M)) z = 0) :
      IsIntegral ℚ z := by
    apply isAlgebraic_iff_isIntegral.mp
    refine ⟨polyQ P, hP.ne_zero, ?_⟩
    rw [Polynomial.aeval_def, polyQ, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ (NativeField.VF M)).comp (Int.castRingHom ℚ) =
        Int.castRingHom (NativeField.VF M) := RingHom.ext_int _ _
    rwa [hcomp]
  have hlt_iff (z : NativeField.VF M) : ¬ iLe (iRv z.val) iRVOne ↔ v z < 1 := by
    rw [← NativeRV.rv_one (M := M)]
    change ¬ NativeValuation.predV 1 z ↔ v z < 1
    rw [hv, map_one, not_le]
  refine ⟨cVF.val, fun y w => ?_⟩
  constructor
  · rintro ⟨hyroot, hw, hlt⟩
    obtain ⟨hyVF, hyeval⟩ := (isVFRoot_iff_native P y).mp ((isRootAt_iff_isVFRoot w P y).mp hyroot)
    let yVF : NativeField.VF M := ⟨y, hyVF⟩
    have hwval : w = (cVF - yVF).val := by
      rw [hw, sub_eq_add_neg]
      rfl
    have hcvlt : v (cVF - yVF) < 1 := (hlt_iff (cVF - yVF)).mp (hwval ▸ hlt)
    have hyθ : yVF = θVF := by
      by_contra hne
      have hsubne : θVF - yVF ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hsubalg : IsAlgebraic ℚ (θVF - yVF) :=
        isAlgebraic_iff_isIntegral.mpr ((hisInt θVF hθeval).sub (hisInt yVF hyeval))
      have hv1 : v (θVF - yVF) = 1 := valuation_eq_one_of_isAlgebraic (F := ℚ) v hsubne hsubalg
      have hsum : cVF - yVF = (θVF - yVF) + ϖVF := by
        dsimp [cVF]
        ring
      have hval1 : v (cVF - yVF) = 1 := by
        rw [hsum, Valuation.map_add_eq_of_lt_left v (hv1.symm ▸ hϖlt), hv1]
      exact (ne_of_lt hcvlt) hval1
    have hy_eq : y = θ := congrArg Subtype.val hyθ
    refine ⟨hy_eq, ?_⟩
    rw [hwval, hyθ]
    have hdiff : cVF - θVF = ϖVF := by
      dsimp [cVF]
      ring
    rw [hdiff, hϖVF]
  · rintro ⟨hy, hw⟩
    rw [hy, hw]
    have hwval : ϖ = (cVF - θVF).val := by
      have hdiff : cVF - θVF = ϖVF := by
        dsimp [cVF]
        ring
      rw [hdiff, hϖVF]
    refine ⟨hθ, ?_, ?_⟩
    · rw [hwval, sub_eq_add_neg]
      rfl
    · rw [← hϖVF]
      exact (hlt_iff ϖVF).mpr hϖlt

private theorem uniform_fibre_bound_at_root {M : Type} [LRV.Structure M] {ϖ θ : M}
    {κ : Cardinal} (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    {α β : Type} [Finite α] [Finite β]
    (guard : LRVpt.Formula (Fin 1 ⊕ α)) (φ : LRVpt.Formula ((Fin 1 ⊕ α) ⊕ β))
    (hfinite : ∀ a : α → M, Holds ϖ guard (Sum.elim ![θ] a) →
      {u : β → M | Holds ϖ φ (Sum.elim (Sum.elim ![θ] a) u)}.Finite) :
    ∃ n : ℕ, ∀ a : α → M, Holds ϖ guard (Sum.elim ![θ] a) →
      Holds ϖ (∼ (hasMore φ n)) (Sum.elim ![θ] a) := by
  classical
  obtain ⟨c, hc⟩ := exists_single_param_of_root P hP hM hθ
  let _ := Fintype.ofFinite α
  let e := Fintype.equivFin α
  let d := Fintype.card α
  have hreal (ψ : LRVpt.Formula (Fin 1 ⊕ α)) (x : Fin d → M) :
      (formulaAtRoot P (Formula.relabel (Sum.map id e) ψ)).Realize (fun _ => c) x ↔
        Holds ϖ ψ (Sum.elim ![θ] (x ∘ e)) := by
    rw [realize_formulaAtRoot_exists]
    have hcomp : Sum.elim ![θ] x ∘ Sum.map id e = Sum.elim ![θ] (x ∘ e) := by
      funext z
      cases z <;> rfl
    constructor
    · rintro ⟨y, w, hr, hw, hlt, hψ⟩
      obtain ⟨hy, hw'⟩ := (hc y w).mp ⟨hr, hw, hlt⟩
      rw [hy, hw'] at hψ
      exact hcomp ▸ ((holds_relabel' ψ (Sum.map id e) _).mp hψ)
    · intro hψ
      obtain ⟨hr, hw, hlt⟩ := (hc θ ϖ).mpr ⟨rfl, rfl⟩
      exact ⟨θ, ϖ, hr, hw, hlt, (holds_relabel' ψ (Sum.map id e) _).mpr (hcomp.symm ▸ hψ)⟩
  let θf : LRV.BoundedFormula Unit d := formulaAtRoot P (Formula.relabel (Sum.map id e) guard)
  let bound (n : ℕ) : LRV.BoundedFormula Unit d :=
    formulaAtRoot P (Formula.relabel (Sum.map id e) (∼ (hasMore φ n)))
  have hunit : Cardinal.mk Unit < κ := by simpa using hκ
  obtain ⟨F, hF, hcover⟩ := hsat.finite_subcover (fun _ => c) hunit θf (Set.range bound) (by
    intro x hx
    let S := {u : β → M | Holds ϖ φ (Sum.elim (Sum.elim ![θ] (x ∘ e)) u)}
    exact ⟨bound S.ncard, Set.mem_range_self _,
      (hreal _ x).mpr ((holds_fibreBound φ S.ncard _).mpr
        ⟨hfinite _ ((hreal guard x).mp hx), le_rfl⟩)⟩)
  choose index hindex using fun f : F => hF f f.property
  refine ⟨Finset.univ.sup index, fun a ha => ?_⟩
  let x := a ∘ e.symm
  have hxa : x ∘ e = a := funext fun i => congrArg a (e.symm_apply_apply i)
  obtain ⟨f, hf, hfx⟩ := hcover x ((hreal guard x).mpr (hxa.symm ▸ ha))
  let f' : F := ⟨f, hf⟩
  have hfx' : (bound (index f')).Realize (fun _ => c) x := hindex f' ▸ hfx
  have hb := (hreal (∼ (hasMore φ (index f'))) x).mp hfx'
  rw [hxa] at hb
  obtain ⟨hfin, hn⟩ := (holds_fibreBound φ (index f') _).mp hb
  exact (holds_fibreBound φ _ _).mpr ⟨hfin, hn.trans (Finset.le_sup (Finset.mem_univ f'))⟩

private theorem transfer_forall_of_root {M K : Type} [LRV.Structure M] [LRV.Structure K]
    {ϖM θM : M} {ϖK θK : K} (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (hM : ModelsTheory ϖM ACVFpt) (hK : ModelsTheory ϖK ACVFpt)
    (hθM : IsRootAt ϖM P θM) (hθK : IsRootAt ϖK P θK)
    {α : Type} [Finite α] (φ : LRVpt.Formula (Fin 1 ⊕ α))
    (h : ∀ a : α → M, Holds ϖM φ (Sum.elim ![θM] a)) :
    ∀ a : α → K, Holds ϖK φ (Sum.elim ![θK] a) := by
  have : M ⊨ Axioms.ACVF := model_acvf_of_model00 ((modelsTheory_ACVFpt_iff ϖM).mp hM).1
  have : K ⊨ Axioms.ACVF := model_acvf_of_model00 ((modelsTheory_ACVFpt_iff ϖK).mp hK).1
  have : M ⊨ HenselianTheory.valuedField := valuedField_of_acvf (M := M)
  have : K ⊨ HenselianTheory.valuedField := valuedField_of_acvf (M := K)
  have hM' : Holds ϖM (φ.iAlls α) ![θM] := (holds_iAlls' φ ![θM]).mpr h
  have hK' : Holds ϖK (φ.iAlls α) ![θK] :=
    (holds_iff_of_root P hP hM hK ((isRootAt_iff_isVFRoot ϖM P θM).mp hθM)
      ((isRootAt_iff_isVFRoot ϖK P θK).mp hθK) (φ.iAlls α)).mp hM'
  exact (holds_iAlls' φ ![θK]).mp hK'

private theorem transfer_finite_fibres_of_root {M K : Type} [LRV.Structure M] [LRV.Structure K]
    {ϖM θM : M} {ϖK θK : K} {κ : Cardinal}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖM ACVFpt) (hK : ModelsTheory ϖK ACVFpt)
    (hθM : IsRootAt ϖM P θM) (hθK : IsRootAt ϖK P θK)
    {α β : Type} [Finite α] [Finite β]
    (guard : LRVpt.Formula (Fin 1 ⊕ α)) (φ : LRVpt.Formula ((Fin 1 ⊕ α) ⊕ β))
    (h : ∀ a : α → M, Holds ϖM guard (Sum.elim ![θM] a) →
      {u : β → M | Holds ϖM φ (Sum.elim (Sum.elim ![θM] a) u)}.Finite) :
    ∀ a : α → K, Holds ϖK guard (Sum.elim ![θK] a) →
      {u : β → K | Holds ϖK φ (Sum.elim (Sum.elim ![θK] a) u)}.Finite := by
  obtain ⟨n, hn⟩ := uniform_fibre_bound_at_root P hP hM hθM hκ hsat guard φ h
  have hbound := transfer_forall_of_root P hP hM hK hθM hθK (guard.imp (∼ (hasMore φ n)))
    (fun a => (holds_imp' _ _ _).mpr (hn a))
  exact fun a ha => ((holds_fibreBound φ n _).mp ((holds_imp' _ _ _).mp (hbound a) ha)).1

end SingleParam

/-! ## First-order decomposition of families at a fixed root -/

private def splitHead (p q : ℕ) : Params (p + 1) q ≃ Fin 1 ⊕ Params p q where
  toFun := Sum.elim (Fin.cases (Sum.inl 0) (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)
  invFun := Sum.elim (fun _ => Sum.inl 0) (Sum.map Fin.succ id)
  left_inv := by
    rintro (i | j)
    · exact Fin.cases rfl (fun _ => rfl) i
    · rfl
  right_inv := by
    rintro (i | (i | j))
    · fin_cases i; rfl
    · rfl
    · rfl

private theorem elim_splitHead {M : Type} (y : M) (s : Params p q → M) :
    Sum.elim ![y] s ∘ splitHead p q = pack y s := by
  funext i
  rcases i with i | j
  · exact Fin.cases rfl (fun _ => rfl) i
  · rfl

private def splitHeadProd (p q k : ℕ) :
    (Params (p + 1) q ⊕ Fin k) ≃ Fin 1 ⊕ (Params p q ⊕ Fin k) :=
  ((splitHead p q).sumCongr (Equiv.refl (Fin k))).trans (Equiv.sumAssoc _ _ _)

private theorem elim_splitHeadProd {M : Type} (y : M) (s : Params p q → M) (t : Fin k → M) :
    Sum.elim ![y] (Sum.elim s t) ∘ splitHeadProd p q k = Sum.elim (pack y s) t := by
  funext i
  rcases i with (i | j) | l
  · exact Fin.cases rfl (fun _ => rfl) i
  · rfl
  · rfl

private theorem holds_rvFamilyLaws_pack {M : Type} [LRV.Structure M] {ϖ y : M} (hy : iVF y)
    (C : LRVpt.Formula (Params (p + 1) q)) (U : RVCode (p + 1) q k) (s : Params p q → M) :
    Holds ϖ (rvFamilyLaws C U) (pack y s) ↔
      IsSorted s →
        (∀ u : Fin U.m → M, (∀ j, iRV (u j)) →
          Holds ϖ U.dom (Sum.elim (pack y s) u) → Holds ϖ C (pack y s)) ∧
        (Holds ϖ C (pack y s) →
          ∀ u : Fin U.m → M, (∀ j, iRV (u j)) → Holds ϖ U.dom (Sum.elim (pack y s) u) →
            ((∃! t : Fin k → M, (∀ i, iRV (t i)) ∧
                Holds ϖ U.graph (Sum.elim (Sum.elim (pack y s) u) t)) ∧
              ∀ t : Fin k → M, (∀ i, iRV (t i)) →
                Holds ϖ U.graph (Sum.elim (Sum.elim (pack y s) u) t) → ∀ i, t i ≠ iRVZero) ∧
            ∀ j : Fin U.form.r,
              (∃! t : M, iRV t ∧
                Holds ϖ (U.form.pres j).graph (Sum.elim (Sum.elim (pack y s) u) (fun _ => t))) ∧
              ∀ t : M, iRV t →
                Holds ϖ (U.form.pres j).graph (Sum.elim (Sum.elim (pack y s) u) (fun _ => t)) →
                  t ≠ iRVZero) := by
  simp only [rvFamilyLaws, holds_imp', holds_sortedFormula, isSorted_pack_iff, hy, true_and,
    holds_familyLaws, holds_and', holds_rvSorts, Sum.elim_inr, and_imp, holds_iInf',
    holds_presLaw]
  simp only [holds_rvMapLaw]

private theorem holds_rvFibreGuard_pack {M : Type} [LRV.Structure M] {ϖ y : M} (hy : iVF y)
    (C : LRVpt.Formula (Params (p + 1) q)) (s : Params p q → M) (t : Fin k → M) :
    Holds ϖ (rvFibreGuard C) (Sum.elim (pack y s) t) ↔
      (IsSorted s ∧ Holds ϖ C (pack y s)) ∧ ∀ i, iRV (t i) := by
  simp only [rvFibreGuard, holds_and', holds_relabel', Sum.elim_comp_inl, holds_familyBase,
    isSorted_pack_iff, hy, true_and, holds_rvSorts, Sum.elim_inr]

private theorem holds_rvFibre_pack {M : Type} [LRV.Structure M] {ϖ : M}
    (U : RVCode (p + 1) q k) (a : Params (p + 1) q → M) (t : Fin k → M) (u : Fin U.m → M) :
    Holds ϖ (Section4.rvFibre U) (Sum.elim (Sum.elim a t) u) ↔
      (∀ j, iRV (u j)) ∧ Holds ϖ U.dom (Sum.elim a u) ∧
        Holds ϖ U.graph (Sum.elim (Sum.elim a u) t) := by
  have he : Sum.elim (Sum.elim a t) u ∘ Sum.map Sum.inl id = Sum.elim a u := by
    funext i
    cases i <;> rfl
  have he' : Sum.elim (Sum.elim a t) u ∘
      Sum.elim (Sum.map Sum.inl id) (Sum.inl ∘ Sum.inr) = Sum.elim (Sum.elim a u) t := by
    funext i
    rcases i with (i | i) | i <;> rfl
  simp only [Section4.rvFibre, holds_and', holds_relabel', holds_rvSorts, Sum.elim_inr, he, he',
    and_assoc]

private theorem isRVFamilyAtRoot_iff_fo {M : Type} [LRV.Structure M] {ϖ y : M} (hy : iVF y)
    (C : LRVpt.Formula (Params (p + 1) q)) (U : RVCode (p + 1) q k) :
    IsRVFamilyAtRoot U C ϖ y ↔
      (∀ s : Params p q → M, Holds ϖ ((rvFamilyLaws C U).relabel (splitHead p q))
        (Sum.elim ![y] s)) ∧
      (∀ a : Params p q ⊕ Fin k → M,
        Holds ϖ ((rvFibreGuard C).relabel (splitHeadProd p q k)) (Sum.elim ![y] a) →
          {u : Fin U.m → M |
            Holds ϖ ((Section4.rvFibre U).relabel (Sum.map (splitHeadProd p q k) id))
              (Sum.elim (Sum.elim ![y] a) u)}.Finite) := by
  have hlaw (s : Params p q → M) :
      Holds ϖ ((rvFamilyLaws C U).relabel (splitHead p q)) (Sum.elim ![y] s) ↔
        Holds ϖ (rvFamilyLaws C U) (pack y s) := by
    rw [holds_relabel', elim_splitHead]
  have hguard (s : Params p q → M) (t : Fin k → M) :
      Holds ϖ ((rvFibreGuard C).relabel (splitHeadProd p q k)) (Sum.elim ![y] (Sum.elim s t)) ↔
        (IsSorted s ∧ Holds ϖ C (pack y s)) ∧ ∀ i, iRV (t i) := by
    rw [holds_relabel', elim_splitHeadProd]
    exact holds_rvFibreGuard_pack hy C s t
  have hfib (s : Params p q → M) (t : Fin k → M) (u : Fin U.m → M) :
      Holds ϖ ((Section4.rvFibre U).relabel (Sum.map (splitHeadProd p q k) id))
          (Sum.elim (Sum.elim ![y] (Sum.elim s t)) u) ↔
        (∀ j, iRV (u j)) ∧ Holds ϖ U.dom (Sum.elim (pack y s) u) ∧
          Holds ϖ U.graph (Sum.elim (Sum.elim (pack y s) u) t) := by
    rw [holds_relabel']
    have hcomp : Sum.elim (Sum.elim ![y] (Sum.elim s t)) u ∘
        Sum.map (splitHeadProd p q k) id = Sum.elim (Sum.elim (pack y s) t) u := by
      funext z
      rcases z with ((z | z) | z) | z
      · exact Fin.cases rfl (fun _ => rfl) z
      · rfl
      · rfl
      · rfl
    rw [hcomp]
    exact holds_rvFibre_pack U (pack y s) t u
  constructor
  · intro h
    refine ⟨fun s => (hlaw s).mpr ((holds_rvFamilyLaws_pack hy C U s).mpr fun hs =>
      ⟨(h s hs).1, fun hC u hu hd => ⟨((h s hs).2 hC).1 u hu hd,
        fun j => ((h s hs).2 hC).2.2 j u hu hd⟩⟩), fun a ha => ?_⟩
    rw [← Sum.elim_comp_inl_inr a] at ha ⊢
    obtain ⟨⟨hs, hC⟩, ht⟩ := (hguard _ _).mp ha
    simpa only [hfib] using ((h _ hs).2 hC).2.1 _ ht
  · rintro ⟨hlaws, hfin⟩ s hs
    have hl := (holds_rvFamilyLaws_pack hy C U s).mp ((hlaw s).mp (hlaws s)) hs
    refine ⟨hl.1, fun hC => ⟨fun u hu hd => (hl.2 hC u hu hd).1, fun t ht => ?_,
      fun j u hu hd => (hl.2 hC u hu hd).2 j⟩⟩
    simpa only [hfib] using hfin (Sum.elim s t) ((hguard s t).mpr ⟨⟨hs, hC⟩, ht⟩)

private theorem holds_vfFamilyLaws_pack {M : Type} [LRV.Structure M] {ϖ y : M} (hy : iVF y)
    (C : LRVpt.Formula (Params (p + 1) q)) (A : VFCode (p + 1) q k) (s : Params p q → M) :
    Holds ϖ (vfFamilyLaws C A) (pack y s) ↔
      IsSorted s →
        (∀ x : Fin k ⊕ Fin A.m → M, IsSorted x →
          Holds ϖ A.dom (Sum.elim (pack y s) x) → Holds ϖ C (pack y s)) ∧
        (Holds ϖ C (pack y s) →
          ∀ x : Fin k ⊕ Fin A.m → M, IsSorted x → Holds ϖ A.dom (Sum.elim (pack y s) x) →
            ∀ j : Fin A.form.r,
              (∃! t : M, iRV t ∧
                Holds ϖ (A.form.pres j).graph (Sum.elim (Sum.elim (pack y s) x) (fun _ => t))) ∧
              ∀ t : M, iRV t →
                Holds ϖ (A.form.pres j).graph (Sum.elim (Sum.elim (pack y s) x) (fun _ => t)) →
                  t ≠ iRVZero) := by
  simp only [vfFamilyLaws, holds_imp', holds_sortedFormula, isSorted_pack_iff, hy, true_and,
    holds_familyLaws, holds_and', holds_relabel', Sum.elim_comp_inr, and_imp, holds_iInf',
    holds_presLaw]

private theorem holds_vfFibreGuard_pack {M : Type} [LRV.Structure M] {ϖ y : M} (hy : iVF y)
    (C : LRVpt.Formula (Params (p + 1) q)) (s : Params p q → M) (x : Fin k → M) :
    Holds ϖ (vfFibreGuard C) (Sum.elim (pack y s) x) ↔
      (IsSorted s ∧ Holds ϖ C (pack y s)) ∧ ∀ i, iVF (x i) := by
  simp only [vfFibreGuard, holds_and', holds_relabel', Sum.elim_comp_inl, holds_familyBase,
    isSorted_pack_iff, hy, true_and, holds_vfSorts, Sum.elim_inr]

private theorem holds_vfFibre_pack {M : Type} [LRV.Structure M] {ϖ : M}
    (A : VFCode (p + 1) q k) (a : Params (p + 1) q → M) (x : Fin k → M) (t : Fin A.m → M) :
    Holds ϖ (vfFibre A) (Sum.elim (Sum.elim a x) t) ↔
      (∀ j, iRV (t j)) ∧ Holds ϖ A.dom (Sum.elim a (Sum.elim x t)) := by
  have he : Sum.elim (Sum.elim a x) t ∘ (Equiv.sumAssoc _ _ _).symm =
      Sum.elim a (Sum.elim x t) := by
    funext i
    rcases i with i | i | i <;> rfl
  simp only [vfFibre, holds_and', holds_relabel', holds_rvSorts, Sum.elim_inr, he]

private theorem isVFFamilyAtRoot_iff_fo {M : Type} [LRV.Structure M] {ϖ y : M} (hy : iVF y)
    (C : LRVpt.Formula (Params (p + 1) q)) (A : VFCode (p + 1) q k) :
    IsVFFamilyAtRoot A C ϖ y ↔
      (∀ s : Params p q → M, Holds ϖ ((vfFamilyLaws C A).relabel (splitHead p q))
        (Sum.elim ![y] s)) ∧
      (∀ a : Params p q ⊕ Fin k → M,
        Holds ϖ ((vfFibreGuard C).relabel (splitHeadProd p q k)) (Sum.elim ![y] a) →
          {t : Fin A.m → M |
            Holds ϖ ((vfFibre A).relabel (Sum.map (splitHeadProd p q k) id))
              (Sum.elim (Sum.elim ![y] a) t)}.Finite) := by
  have hlaw (s : Params p q → M) :
      Holds ϖ ((vfFamilyLaws C A).relabel (splitHead p q)) (Sum.elim ![y] s) ↔
        Holds ϖ (vfFamilyLaws C A) (pack y s) := by
    rw [holds_relabel', elim_splitHead]
  have hguard (s : Params p q → M) (x : Fin k → M) :
      Holds ϖ ((vfFibreGuard C).relabel (splitHeadProd p q k)) (Sum.elim ![y] (Sum.elim s x)) ↔
        (IsSorted s ∧ Holds ϖ C (pack y s)) ∧ ∀ i, iVF (x i) := by
    rw [holds_relabel', elim_splitHeadProd]
    exact holds_vfFibreGuard_pack hy C s x
  have hfib (s : Params p q → M) (x : Fin k → M) (t : Fin A.m → M) :
      Holds ϖ ((vfFibre A).relabel (Sum.map (splitHeadProd p q k) id))
          (Sum.elim (Sum.elim ![y] (Sum.elim s x)) t) ↔
        (∀ j, iRV (t j)) ∧ Holds ϖ A.dom (Sum.elim (pack y s) (Sum.elim x t)) := by
    rw [holds_relabel']
    have hcomp : Sum.elim (Sum.elim ![y] (Sum.elim s x)) t ∘
        Sum.map (splitHeadProd p q k) id = Sum.elim (Sum.elim (pack y s) x) t := by
      funext z
      rcases z with ((z | z) | z) | z
      · exact Fin.cases rfl (fun _ => rfl) z
      · rfl
      · rfl
      · rfl
    rw [hcomp]
    exact holds_vfFibre_pack A (pack y s) x t
  constructor
  · intro h
    refine ⟨fun s => (hlaw s).mpr ((holds_vfFamilyLaws_pack hy C A s).mpr fun hs =>
      ⟨(h s hs).1, fun hC x hx hd j => ((h s hs).2 hC).2 j x hx hd⟩), fun a ha => ?_⟩
    rw [← Sum.elim_comp_inl_inr a] at ha ⊢
    obtain ⟨⟨hs, hC⟩, hx⟩ := (hguard _ _).mp ha
    simpa only [hfib] using ((h _ hs).2 hC).1 _ hx
  · rintro ⟨hlaws, hfin⟩ s hs
    have hl := (holds_vfFamilyLaws_pack hy C A s).mp ((hlaw s).mp (hlaws s)) hs
    refine ⟨hl.1, fun hC => ⟨fun x hx => ?_, fun j x hx hd => hl.2 hC x hx hd j⟩⟩
    simpa only [hfib] using hfin (Sum.elim s x) ((hguard s x).mpr ⟨⟨hs, hC⟩, hx⟩)

/-! ## Transfer between roots and between models -/

/-- A definable RV family over `C` at a root `θM` of `P` in a `κ`-saturated (`1 < κ`) model of
`ACVFpt` transfers to every root `θK` of `P` in every model of `ACVFpt`. -/
theorem isRVFamilyAtRoot_transfer {M K : Type} [LRV.Structure M] [LRV.Structure K]
    {ϖM θM : M} {ϖK θK : K} {κ : Cardinal}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (U : RVCode (p + 1) q k)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖM ACVFpt) (hK : ModelsTheory ϖK ACVFpt)
    (hθM : IsRootAt ϖM P θM) (hθK : IsRootAt ϖK P θK)
    (hU : IsRVFamilyAtRoot U C ϖM θM) :
    IsRVFamilyAtRoot U C ϖK θK := by
  obtain ⟨hlaws, hfin⟩ := (isRVFamilyAtRoot_iff_fo (isVF_of_isRootAt' hθM) C U).mp hU
  exact (isRVFamilyAtRoot_iff_fo (isVF_of_isRootAt' hθK) C U).mpr
    ⟨transfer_forall_of_root P hP hM hK hθM hθK _ hlaws,
      transfer_finite_fibres_of_root P hP hκ hsat hM hK hθM hθK _ _ hfin⟩

/-- A definable VF family over `C` at a root `θM` of `P` in a `κ`-saturated (`1 < κ`) model of
`ACVFpt` transfers to every root `θK` of `P` in every model of `ACVFpt`. -/
theorem isVFFamilyAtRoot_transfer {M K : Type} [LRV.Structure M] [LRV.Structure K]
    {ϖM θM : M} {ϖK θK : K} {κ : Cardinal}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (A : VFCode (p + 1) q k)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖM ACVFpt) (hK : ModelsTheory ϖK ACVFpt)
    (hθM : IsRootAt ϖM P θM) (hθK : IsRootAt ϖK P θK)
    (hA : IsVFFamilyAtRoot A C ϖM θM) :
    IsVFFamilyAtRoot A C ϖK θK := by
  obtain ⟨hlaws, hfin⟩ := (isVFFamilyAtRoot_iff_fo (isVF_of_isRootAt' hθM) C A).mp hA
  exact (isVFFamilyAtRoot_iff_fo (isVF_of_isRootAt' hθK) C A).mpr
    ⟨transfer_forall_of_root P hP hM hK hθM hθK _ hlaws,
      transfer_finite_fibres_of_root P hP hκ hsat hM hK hθM hθK _ _ hfin⟩

/-! ## Families over `B_C` from families over `C` at a fixed root -/

/-- The guarded RV code is a family over `B_C` iff the original code is a family over `C` at
every root of `P`. -/
theorem isFamily_guardRootRV_familyBaseE_iff_forall_roots {M : Type} [LRV.Structure M] {ϖ : M}
    (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q)) (U : RVCode (p + 1) q k) :
    (guardRootRV P U).IsFamily (familyBaseE P C) ϖ ↔
      ∀ y : M, IsRootAt ϖ P y → IsRVFamilyAtRoot U C ϖ y := by
  constructor
  · exact fun h y hy => isRVFamilyAtRoot_of_guardRoot P C U h hy
  · intro hall
    refine (rvFamily_iff (familyBaseE P C) (guardRootRV P U)).mpr ⟨?_, ?_⟩
    · intro a
      rw [← pack_head_tail' a]
      set y := a (Sum.inl 0)
      set s := a ∘ Sum.map Fin.succ id
      simp only [rvFamilyLaws, holds_imp', holds_sortedFormula, holds_familyLaws, holds_and',
        holds_rvSorts, Sum.elim_inr, and_imp, holds_iInf', holds_presLaw]
      simp only [holds_rvMapLaw]
      intro ha
      have hs : IsSorted s := ((isSorted_pack_iff y s).mp ha).2
      refine ⟨fun u hu hd => ?_, fun hB u hu hd => ?_⟩
      · obtain ⟨hy, hdom⟩ := (holds_guardRootRV_dom_iff ϖ P U (pack y s) u).mp hd
        exact (holds_familyBaseE_pack_iff ϖ P C y s).mpr ⟨hy, (hall y hy s hs).1 u hu hdom⟩
      · obtain ⟨hy, hC⟩ := (holds_familyBaseE_pack_iff ϖ P C y s).mp hB
        obtain ⟨_, hdom⟩ := (holds_guardRootRV_dom_iff ϖ P U (pack y s) u).mp hd
        exact ⟨((hall y hy s hs).2 hC).1 u hu hdom, fun j => ((hall y hy s hs).2 hC).2.2 j u hu hdom⟩
    · intro b hb
      rw [← Sum.elim_comp_inl_inr b] at hb ⊢
      set a := b ∘ Sum.inl
      set t := b ∘ Sum.inr
      rw [← pack_head_tail' a] at hb ⊢
      set y := a (Sum.inl 0)
      set s := a ∘ Sum.map Fin.succ id
      simp only [rvFibreGuard, holds_and', holds_relabel', Sum.elim_comp_inl, holds_familyBase,
        holds_rvSorts, Sum.elim_inr] at hb
      obtain ⟨⟨hsa, hB⟩, ht⟩ := hb
      have hs : IsSorted s := ((isSorted_pack_iff y s).mp hsa).2
      obtain ⟨hy, hC⟩ := (holds_familyBaseE_pack_iff ϖ P C y s).mp hB
      have hset : {u : Fin (guardRootRV P U).m → M | Holds ϖ (Section4.rvFibre (guardRootRV P U))
          (Sum.elim (Sum.elim (pack y s) t) u)} =
        {u : Fin U.m → M | (∀ j, iRV (u j)) ∧ Holds ϖ U.dom (Sum.elim (pack y s) u) ∧
          Holds ϖ U.graph (Sum.elim (Sum.elim (pack y s) u) t)} := by
        ext u
        simp only [Set.mem_ofPred_eq, holds_rvFibre_pack, holds_guardRootRV_dom_iff]
        exact and_congr_right fun _ => and_congr_left' (and_iff_right hy)
      rw [hset]
      exact ((hall y hy s hs).2 hC).2.1 t ht

/-- The guarded VF code is a family over `B_C` iff the original code is a family over `C` at
every root of `P`. -/
theorem isFamily_guardRootVF_familyBaseE_iff_forall_roots {M : Type} [LRV.Structure M] {ϖ : M}
    (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q)) (A : VFCode (p + 1) q k) :
    (guardRootVF P A).IsFamily (familyBaseE P C) ϖ ↔
      ∀ y : M, IsRootAt ϖ P y → IsVFFamilyAtRoot A C ϖ y := by
  constructor
  · exact fun h y hy => isVFFamilyAtRoot_of_guardRoot P C A h hy
  · intro hall
    refine (vfFamily_iff (familyBaseE P C) (guardRootVF P A)).mpr ⟨?_, ?_⟩
    · intro a
      rw [← pack_head_tail' a]
      set y := a (Sum.inl 0)
      set s := a ∘ Sum.map Fin.succ id
      simp only [vfFamilyLaws, holds_imp', holds_sortedFormula, holds_familyLaws, holds_and',
        holds_relabel', Sum.elim_comp_inr, and_imp, holds_iInf', holds_presLaw]
      intro ha
      have hs : IsSorted s := ((isSorted_pack_iff y s).mp ha).2
      refine ⟨fun x hx hd => ?_, fun hB x hx hd j => ?_⟩
      · obtain ⟨hy, hdom⟩ := (holds_guardRootVF_dom_iff ϖ P A (pack y s) x).mp hd
        exact (holds_familyBaseE_pack_iff ϖ P C y s).mpr ⟨hy, (hall y hy s hs).1 x hx hdom⟩
      · obtain ⟨hy, hC⟩ := (holds_familyBaseE_pack_iff ϖ P C y s).mp hB
        obtain ⟨_, hdom⟩ := (holds_guardRootVF_dom_iff ϖ P A (pack y s) x).mp hd
        exact ((hall y hy s hs).2 hC).2 j x hx hdom
    · intro b hb
      rw [← Sum.elim_comp_inl_inr b] at hb ⊢
      set a := b ∘ Sum.inl
      set x := b ∘ Sum.inr
      rw [← pack_head_tail' a] at hb ⊢
      set y := a (Sum.inl 0)
      set s := a ∘ Sum.map Fin.succ id
      simp only [vfFibreGuard, holds_and', holds_relabel', Sum.elim_comp_inl, holds_familyBase,
        holds_vfSorts, Sum.elim_inr] at hb
      obtain ⟨⟨hsa, hB⟩, hx⟩ := hb
      have hs : IsSorted s := ((isSorted_pack_iff y s).mp hsa).2
      obtain ⟨hy, hC⟩ := (holds_familyBaseE_pack_iff ϖ P C y s).mp hB
      have hset : {t : Fin (guardRootVF P A).m → M | Holds ϖ (vfFibre (guardRootVF P A))
          (Sum.elim (Sum.elim (pack y s) x) t)} =
        {t : Fin A.m → M | (∀ j, iRV (t j)) ∧
          Holds ϖ A.dom (Sum.elim (pack y s) (Sum.elim x t))} := by
        ext t
        simp only [Set.mem_ofPred_eq, holds_vfFibre_pack, holds_guardRootVF_dom_iff]
        exact and_congr_right fun _ => and_iff_right hy
      rw [hset]
      exact ((hall y hy s hs).2 hC).1 x hx

/-- **§6, `B_C` paragraph (RV `IsFamily`).** A definable RV family over `C` at a fixed root `θ`
of an irreducible polynomial `P ∈ ℤ[X]`, in a `κ`-saturated (`1 < κ`) pointed model of `ACVFpt`,
becomes (after guarding `dom` by `rootFormula P`) a definable RV family over `B_C = familyBaseE P C`. -/
theorem isFamily_familyBaseE {M : Type} [LRV.Structure M] {ϖ θ : M} {κ : Cardinal}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (U : RVCode (p + 1) q k)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ)
    (hU : IsRVFamilyAtRoot U C ϖ θ) :
    (guardRootRV P U).IsFamily (familyBaseE P C) ϖ :=
  (isFamily_guardRootRV_familyBaseE_iff_forall_roots P C U).mpr fun _ hy =>
    isRVFamilyAtRoot_transfer P hP C U hκ hsat hM hM hθ hy hU

/-- **§6, `B_C` paragraph (RV `PaperFamily`).** A quantifier-free definable RV family over `C`
at a fixed root `θ` becomes (after guarding `dom` by `rootFormula P`) a quantifier-free definable
RV family over `B_C = familyBaseE P C`. -/
theorem paperFamily_familyBaseE {M : Type} [LRV.Structure M] {ϖ θ : M} {κ : Cardinal}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (U : RVCode (p + 1) q k)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ)
    (hU : PaperRVFamilyAtRoot U C ϖ θ) :
    (guardRootRV P U).PaperFamily (familyBaseE P C) ϖ :=
  ⟨familyBaseE_isQF P hU.base_isQF, guardRootRV_isQF P hU.code_isQF,
    isFamily_familyBaseE P hP C U hκ hsat hM hθ hU.isFamily⟩

/-- **§6, `B_C` paragraph (VF `IsFamily`).** A definable VF family over `C` at a fixed root `θ`
of an irreducible polynomial `P ∈ ℤ[X]`, in a `κ`-saturated (`1 < κ`) pointed model of `ACVFpt`,
becomes (after guarding `dom` by `rootFormula P`) a definable VF family over `B_C = familyBaseE P C`. -/
theorem vf_isFamily_familyBaseE {M : Type} [LRV.Structure M] {ϖ θ : M} {κ : Cardinal}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (A : VFCode (p + 1) q k)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ)
    (hA : IsVFFamilyAtRoot A C ϖ θ) :
    (guardRootVF P A).IsFamily (familyBaseE P C) ϖ :=
  (isFamily_guardRootVF_familyBaseE_iff_forall_roots P C A).mpr fun _ hy =>
    isVFFamilyAtRoot_transfer P hP C A hκ hsat hM hM hθ hy hA

/-- **§6, `B_C` paragraph (VF `PaperFamily`).** A quantifier-free definable VF family over `C`
at a fixed root `θ` becomes (after guarding `dom` by `rootFormula P`) a quantifier-free definable
VF family over `B_C = familyBaseE P C`. -/
theorem vf_paperFamily_familyBaseE {M : Type} [LRV.Structure M] {ϖ θ : M} {κ : Cardinal}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (A : VFCode (p + 1) q k)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ)
    (hA : PaperVFFamilyAtRoot A C ϖ θ) :
    (guardRootVF P A).PaperFamily (familyBaseE P C) ϖ :=
  ⟨familyBaseE_isQF P hA.base_isQF, guardRootVF_isQF P hA.code_isQF,
    vf_isFamily_familyBaseE P hP C A hκ hsat hM hθ hA.isFamily⟩

/-! ### Unguarded form when the domain already lies over the roots of `P` -/

/-- If `U.dom` already forces VF parameter `0` to be a root of `P`, then `U` itself (without
re-guarding) is a definable RV family over `B_C = familyBaseE P C`. -/
theorem isFamily_familyBaseE_of_dom_root {M : Type} [LRV.Structure M] {ϖ θ : M} {κ : Cardinal}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (U : RVCode (p + 1) q k)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ)
    (hdom : ∀ a : Params (p + 1) q → M, IsSorted a → ∀ u : Fin U.m → M, (∀ j, iRV (u j)) →
      Holds ϖ U.dom (Sum.elim a u) → IsRootAt ϖ P (a (Sum.inl 0)))
    (hU : IsRVFamilyAtRoot U C ϖ θ) :
    U.IsFamily (familyBaseE P C) ϖ := by
  have hg := isFamily_familyBaseE P hP C U hκ hsat hM hθ hU
  intro a ha
  have heq (u : Fin U.m → M) (hu : ∀ j, iRV (u j)) :
      Holds ϖ (guardRootRV P U).dom (Sum.elim a u) ↔ Holds ϖ U.dom (Sum.elim a u) := by
    rw [holds_guardRootRV_dom_iff]
    exact ⟨And.right, fun hd => ⟨hdom a ha u hu hd, hd⟩⟩
  obtain ⟨h1, h2⟩ := hg a ha
  refine ⟨fun u hu hd => h1 u hu ((heq u hu).mpr hd), fun hB => ?_⟩
  obtain ⟨h2a, h2b, h2c⟩ := h2 hB
  refine ⟨fun u hu hd => h2a u hu ((heq u hu).mpr hd), fun t ht => ?_,
    fun j u hu hd => h2c j u hu ((heq u hu).mpr hd)⟩
  have hset : {u : Fin U.m → M | (∀ j, iRV (u j)) ∧ Holds ϖ U.dom (Sum.elim a u) ∧
      Holds ϖ U.graph (Sum.elim (Sum.elim a u) t)} =
    {u : Fin U.m → M | (∀ j, iRV (u j)) ∧ Holds ϖ (guardRootRV P U).dom (Sum.elim a u) ∧
      Holds ϖ U.graph (Sum.elim (Sum.elim a u) t)} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hu => and_congr_left' (heq u hu).symm
  rw [hset]
  exact h2b t ht

/-- `PaperFamily` version of `isFamily_familyBaseE_of_dom_root`. -/
theorem paperFamily_familyBaseE_of_dom_root {M : Type} [LRV.Structure M] {ϖ θ : M} {κ : Cardinal}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (U : RVCode (p + 1) q k)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ)
    (hdom : ∀ a : Params (p + 1) q → M, IsSorted a → ∀ u : Fin U.m → M, (∀ j, iRV (u j)) →
      Holds ϖ U.dom (Sum.elim a u) → IsRootAt ϖ P (a (Sum.inl 0)))
    (hU : PaperRVFamilyAtRoot U C ϖ θ) :
    U.PaperFamily (familyBaseE P C) ϖ :=
  ⟨familyBaseE_isQF P hU.base_isQF, hU.code_isQF,
    isFamily_familyBaseE_of_dom_root P hP C U hκ hsat hM hθ hdom hU.isFamily⟩

/-- If `A.dom` already forces VF parameter `0` to be a root of `P`, then `A` itself (without
re-guarding) is a definable VF family over `B_C = familyBaseE P C`. -/
theorem vf_isFamily_familyBaseE_of_dom_root {M : Type} [LRV.Structure M] {ϖ θ : M} {κ : Cardinal}
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (A : VFCode (p + 1) q k)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ)
    (hdom : ∀ a : Params (p + 1) q → M, IsSorted a → ∀ x : Fin k ⊕ Fin A.m → M, IsSorted x →
      Holds ϖ A.dom (Sum.elim a x) → IsRootAt ϖ P (a (Sum.inl 0)))
    (hA : IsVFFamilyAtRoot A C ϖ θ) :
    A.IsFamily (familyBaseE P C) ϖ := by
  have hg := vf_isFamily_familyBaseE P hP C A hκ hsat hM hθ hA
  intro a ha
  have heq (x : Fin k ⊕ Fin A.m → M) (hx : IsSorted x) :
      Holds ϖ (guardRootVF P A).dom (Sum.elim a x) ↔ Holds ϖ A.dom (Sum.elim a x) := by
    rw [holds_guardRootVF_dom_iff]
    exact ⟨And.right, fun hd => ⟨hdom a ha x hx hd, hd⟩⟩
  obtain ⟨h1, h2⟩ := hg a ha
  refine ⟨fun x hx hd => h1 x hx ((heq x hx).mpr hd), fun hB => ?_⟩
  obtain ⟨h2a, h2b⟩ := h2 hB
  refine ⟨fun x hx => ?_, fun j x hx hd => h2b j x hx ((heq x hx).mpr hd)⟩
  have hset : {t : Fin A.m → M | (∀ j, iRV (t j)) ∧ Holds ϖ A.dom (Sum.elim a (Sum.elim x t))} =
    {t : Fin A.m → M | (∀ j, iRV (t j)) ∧
      Holds ϖ (guardRootVF P A).dom (Sum.elim a (Sum.elim x t))} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun ht => (heq (Sum.elim x t) ⟨hx, ht⟩).symm
  rw [hset]
  exact h2a x hx

/-- `PaperFamily` version of `vf_isFamily_familyBaseE_of_dom_root`. -/
theorem vf_paperFamily_familyBaseE_of_dom_root {M : Type} [LRV.Structure M] {ϖ θ : M}
    {κ : Cardinal} (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (A : VFCode (p + 1) q k)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ)
    (hdom : ∀ a : Params (p + 1) q → M, IsSorted a → ∀ x : Fin k ⊕ Fin A.m → M, IsSorted x →
      Holds ϖ A.dom (Sum.elim a x) → IsRootAt ϖ P (a (Sum.inl 0)))
    (hA : PaperVFFamilyAtRoot A C ϖ θ) :
    A.PaperFamily (familyBaseE P C) ϖ :=
  ⟨familyBaseE_isQF P hA.base_isQF, hA.code_isQF,
    vf_isFamily_familyBaseE_of_dom_root P hP C A hκ hsat hM hθ hdom hA.isFamily⟩

/-! ### Equivalences between families over `B_C` and families over `C` at a fixed root -/

/-- In a `κ`-saturated (`1 < κ`) pointed model of `ACVFpt` with an irreducible `P ∈ ℤ[X]` and a
root `θ`, the root-guarded RV code is a definable family over `B_C` iff the original code is a
definable family over `C` at `θ`. -/
theorem isFamily_guardRootRV_familyBaseE_iff {M : Type} [LRV.Structure M] {ϖ θ : M}
    {κ : Cardinal} (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (U : RVCode (p + 1) q k)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ) :
    (guardRootRV P U).IsFamily (familyBaseE P C) ϖ ↔ IsRVFamilyAtRoot U C ϖ θ :=
  ⟨fun h => isRVFamilyAtRoot_of_guardRoot P C U h hθ,
    isFamily_familyBaseE P hP C U hκ hsat hM hθ⟩

/-- `PaperFamily` equivalence for RV codes over `B_C` and over `C` at `θ`. -/
theorem paperFamily_guardRootRV_familyBaseE_iff {M : Type} [LRV.Structure M] {ϖ θ : M}
    {κ : Cardinal} (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (U : RVCode (p + 1) q k)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ) :
    (guardRootRV P U).PaperFamily (familyBaseE P C) ϖ ↔ PaperRVFamilyAtRoot U C ϖ θ :=
  ⟨fun h => paperRVFamilyAtRoot_of_guardRoot P C U h hθ,
    paperFamily_familyBaseE P hP C U hκ hsat hM hθ⟩

/-- In a `κ`-saturated (`1 < κ`) pointed model of `ACVFpt` with an irreducible `P ∈ ℤ[X]` and a
root `θ`, the root-guarded VF code is a definable family over `B_C` iff the original code is a
definable family over `C` at `θ`. -/
theorem isFamily_guardRootVF_familyBaseE_iff {M : Type} [LRV.Structure M] {ϖ θ : M}
    {κ : Cardinal} (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (A : VFCode (p + 1) q k)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ) :
    (guardRootVF P A).IsFamily (familyBaseE P C) ϖ ↔ IsVFFamilyAtRoot A C ϖ θ :=
  ⟨fun h => isVFFamilyAtRoot_of_guardRoot P C A h hθ,
    vf_isFamily_familyBaseE P hP C A hκ hsat hM hθ⟩

/-- `PaperFamily` equivalence for VF codes over `B_C` and over `C` at `θ`. -/
theorem paperFamily_guardRootVF_familyBaseE_iff {M : Type} [LRV.Structure M] {ϖ θ : M}
    {κ : Cardinal} (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (A : VFCode (p + 1) q k)
    (hκ : 1 < κ) (hsat : Saturated M κ)
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ) :
    (guardRootVF P A).PaperFamily (familyBaseE P C) ϖ ↔ PaperVFFamilyAtRoot A C ϖ θ :=
  ⟨fun h => paperVFFamilyAtRoot_of_guardRoot P C A h hθ,
    vf_paperFamily_familyBaseE P hP C A hκ hsat hM hθ⟩

end SpecializingHK.PaperI.Section6
