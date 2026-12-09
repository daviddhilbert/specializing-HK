import SpecializingHK.PaperI.Section6.FixedRootDerivative
import SpecializingHK.PaperI.Section6.FixedRootLift
import SpecializingHK.PaperI.Section2.VFIsoClasses

/-!
# Paper I, §6: first-order transfer of measured VF isomorphism classes across `SamePointedType`

Combines `Section2.gammaGroundMeasuredVFClass_eq_iff_iso` with the parameter-elimination, bijection,
weight, and fixed-label derivative formulas of `FixedRootWeight` and `FixedRootDerivative`:

* In degree `k = 0`, `zeroVFIsoFormula` codes a `GammaGroundZeroMeasuredVFHom` (`GammaGroundBijection`
  preserving `gammaGroundFormValue`).
* In positive degree `0 < k`, `posVFIsoFormula` codes an open-fibred `GammaGroundEssentialVFMap`
  representative (`E₁ ⊆ A₁.dom`, `E₂ ⊆ A₂.dom`, cofullness via `∼ hasFibrePolydisc`, bijectivity via
  `isMixedBijectionFormula`, and pointwise derivative + volume law via `mixedDerivativeFormula` and
  `formWeightSpec`).
* `transfer_measuredVFClass_eq`: pushes equality in `GammaGroundMeasuredVFKPlus` from
  `S₀` (`(S₀.base : Set U.M) = dcl(U.ϖ, a₀)`) in `U.M` to `R.S` in `R.M` along `SamePointedType`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section6

open Section2 Section4

variable {p q k : ℕ}

private def isoTargetIdx {m₁ m₂ : ℕ} :
    Params (p + 1) q ⊕ (Fin k ⊕ Fin m₂) →
      (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂) :=
  Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr

private theorem holds_and {M α : Type} [LRV.Structure M] {ϖ : M}
    (φ ψ : LRVpt.Formula α) (a : α → M) :
    Holds ϖ (φ ⊓ ψ) a ↔ Holds ϖ φ a ∧ Holds ϖ ψ a :=
  Formula.realize_inf

private theorem holds_imp {M α : Type} [LRV.Structure M] {ϖ : M}
    (φ ψ : LRVpt.Formula α) (a : α → M) :
    Holds ϖ (φ.imp ψ) a ↔ (Holds ϖ φ a → Holds ϖ ψ a) :=
  Formula.realize_imp

private theorem holds_not {M α : Type} [LRV.Structure M] {ϖ : M}
    (φ : LRVpt.Formula α) (a : α → M) :
    Holds ϖ (∼φ) a ↔ ¬ Holds ϖ φ a :=
  Formula.realize_not

private theorem holds_relabel {M α β : Type} [LRV.Structure M] {ϖ : M}
    (φ : LRVpt.Formula α) (g : α → β) (a : β → M) :
    Holds ϖ (φ.relabel g) a ↔ Holds ϖ φ (a ∘ g) :=
  Formula.realize_relabel

private theorem holds_iAlls {M α β : Type} [LRV.Structure M] [Finite β] {ϖ : M}
    (φ : LRVpt.Formula (α ⊕ β)) (a : α → M) :
    Holds ϖ (φ.iAlls β) a ↔ ∀ t : β → M, Holds ϖ φ (Sum.elim a t) :=
  Formula.realize_iAlls

private theorem holds_iExs {M α β : Type} [LRV.Structure M] [Finite β] {ϖ : M}
    (φ : LRVpt.Formula (α ⊕ β)) (a : α → M) :
    Holds ϖ (φ.iExs β) a ↔ ∃ t : β → M, Holds ϖ φ (Sum.elim a t) :=
  Formula.realize_iExs

private def mixedOfSorted {M : Type} [LRV.Structure M] {k m : ℕ}
    (u : Fin k ⊕ Fin m → M) (hu : IsSorted u) : DiamondIntegral.Section2.Mixed M k m :=
  (fun i => ⟨u (.inl i), hu.1 i⟩, fun j => ⟨u (.inr j), hu.2 j⟩)

private theorem mixedValues_mixedOfSorted {M : Type} [LRV.Structure M] {k m : ℕ}
    (u : Fin k ⊕ Fin m → M) (hu : IsSorted u) :
    SpecialTransformations.Section4.mixedValues (mixedOfSorted u hu) = u := by
  funext z
  cases z <;> rfl

private theorem isSorted_mixedValues {M : Type} [LRV.Structure M] {k m : ℕ}
    (x : DiamondIntegral.Section2.Mixed M k m) :
    IsSorted (SpecialTransformations.Section4.mixedValues x) :=
  ⟨fun i => (x.1 i).property, fun j => (x.2 j).property⟩

private theorem realize_rv_matrixDetTerm
    {M δ : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (ϖ : M)
    (base : δ → M) (D : Matrix (Fin k) (Fin k) (VFType (M := M))) :
    (PtTerm.rv (matrixDetTerm k)).realize (M := Pointed M ϖ)
      (Sum.elim base (fun ij => (D ij.1 ij.2).val)) =
      (CanonicalRV.encodedRv D.det).val := by
  have h1 : (PtTerm.rv (matrixDetTerm k)).realize (M := Pointed M ϖ)
      (Sum.elim base (fun ij => (D ij.1 ij.2).val)) =
      iRv ((matrixDetTerm k).realize (M := Pointed M ϖ)
        (Sum.elim base (fun ij => (D ij.1 ij.2).val))) :=
    Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed M ϖ)
      (f := Sum.inl Fn.rvMap) (t := matrixDetTerm k)
      (v := Section2.Pointed.mk ϖ ∘ Sum.elim base (fun ij => (D ij.1 ij.2).val))
  rw [h1, realize_matrixDetTerm]
  rfl

private theorem matrix_isVF_of_holds_mixedDerivativeFormula
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {m₁ m₂ : ℕ} {ϖ : M}
    {G : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂))}
    {base : (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂) → M}
    {d : Fin k × Fin k → M}
    (h : Holds ϖ (mixedDerivativeFormula G) (Sum.elim base d)) :
    ∀ ij : Fin k × Fin k, iVF (d ij) := by
  unfold mixedDerivativeFormula at h
  have hmat := (Formula.realize_inf.mp h).1
  intro ij
  have hij := (Formula.realize_iInf.mp hmat) ij
  exact (Formula.realize_rel₁ (L := LRVpt) (M := Pointed M ϖ)
    (R := Sum.inl Rel.memVF) (t := Term.var (Sum.inr ij))
    (v := Section2.Pointed.mk ϖ ∘ Sum.elim base d)).mp hij

private theorem dom_iff_of_vfRealizesIn_eq
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)}
    {ground : GammaParameters.Base (M := M)} {ϖ : M}
    {A : VFCode (p + 1) q k} {a : Params (p + 1) q → M}
    {D : GammaGroundDefSet hc ground (SpecialTransformations.Section4.rawMixedSpace (M := M) k A.m)}
    {hfin : ∀ x, {t | (x, t) ∈ D.carrier}.Finite}
    {ω : GammaGroundVolumeForm hc ground D}
    (hW : A.RealizesIn hc ground ϖ a ⟨A.m, D, hfin, ω⟩)
    (x : DiamondIntegral.Section2.Mixed M k A.m) :
    x ∈ D.carrier ↔ Holds ϖ A.dom (Sum.elim a (SpecialTransformations.Section4.mixedValues x)) :=
  hW.dom x.1 x.2

private theorem formPresentedAt_of_vfRealizesIn_eq
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)}
    {ground : GammaParameters.Base (M := M)} {ϖ : M}
    {A : VFCode (p + 1) q k} {a : Params (p + 1) q → M}
    {D : GammaGroundDefSet hc ground (SpecialTransformations.Section4.rawMixedSpace (M := M) k A.m)}
    {hfin : ∀ x, {t | (x, t) ∈ D.carrier}.Finite}
    {ω : GammaGroundVolumeForm hc ground D}
    (hW : A.RealizesIn hc ground ϖ a ⟨A.m, D, hfin, ω⟩) (w : D) :
    FormPresentedAt ϖ A.form
      (Sum.elim a (SpecialTransformations.Section4.mixedValues w.val))
      (gammaGroundFormValue ω w) :=
  formPresentedAt_of_vfRealizesIn hW w

/-! ## Degree `k = 0`: coding and reconstructing `GammaGroundZeroMeasuredVFHom` -/

/-- First-order `L_RV(ϖ)`-formula at parameter variables `Params (p + 1) q` asserting that `G`
defines a form-preserving bijection between the degree-zero objects coded by `A₁` and `A₂`. -/
def zeroVFIsoFormula (A₁ A₂ : VFCode (p + 1) q 0)
    (G : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin 0 ⊕ Fin A₁.m)) ⊕ (Fin 0 ⊕ Fin A₂.m))) :
    LRVpt.Formula (Params (p + 1) q) :=
  let s₁ := (sortedFormula 0 A₁.m).relabel Sum.inr
  let s₂ := (sortedFormula 0 A₂.m).relabel Sum.inr
  isMixedBijectionFormula A₁.dom A₂.dom G ⊓
    ((((s₁.relabel Sum.inl ⊓ s₂).imp
        (G.imp (formWeightSpec A₁.form A₂.form Sum.inl isoTargetIdx PtTerm.rvOne))).iAlls
          (Fin 0 ⊕ Fin A₂.m)).iAlls (Fin 0 ⊕ Fin A₁.m))

/-- Over `S₀` with `(S₀.base : Set M) = definableClosure (insert ϖ (Set.range a₀))`, if there is a
`GammaGroundZeroMeasuredVFHom W₁ W₂` between objects realized by `A₁`, `A₂` at `a₀`, then some
quantifier-free graph formula `G` satisfies `zeroVFIsoFormula A₁ A₂ G` at `a₀`. (The proof takes `G`
to be the graph of `f`; the statement records only existence, which is what the transfer uses.) -/
theorem exists_zeroVFIsoFormula_of_hom
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) (S₀ : PaperBase M)
    (a₀ : Params (p + 1) q → M)
    (hS₀ : (S₀.base : Set M) = definableClosure (insert ϖ (Set.range a₀)))
    (A₁ A₂ : VFCode (p + 1) q 0)
    {W₁ W₂ : GammaGroundMeasuredVFData hc S₀.toGammaGroundContext.base 0}
    (hW₁ : A₁.RealizesIn hc S₀.toGammaGroundContext.base ϖ a₀ W₁)
    (hW₂ : A₂.RealizesIn hc S₀.toGammaGroundContext.base ϖ a₀ W₂)
    (f : GammaGroundZeroMeasuredVFHom W₁ W₂) :
    ∃ G : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin 0 ⊕ Fin A₁.m)) ⊕ (Fin 0 ⊕ Fin A₂.m)),
      G.IsQF ∧ Holds ϖ (zeroVFIsoFormula A₁ A₂ G) a₀ := by
  rcases W₁ with ⟨m₁, D₁, hfin₁, ω₁⟩
  rcases W₂ with ⟨m₂, D₂, hfin₂, ω₂⟩
  have hm₁ : m₁ = A₁.m := hW₁.arity
  have hm₂ : m₂ = A₂.m := hW₂.arity
  subst hm₁; subst hm₂
  have hdom₁ := dom_iff_of_vfRealizesIn_eq hW₁
  have hdom₂ := dom_iff_of_vfRealizesIn_eq hW₂
  obtain ⟨G, hGqf, hG⟩ := exists_qfFormula_of_mixedMap hc ϖ S₀ a₀ hS₀ f.bijection.map
  refine ⟨G, hGqf, (holds_and _ _ _).mpr ⟨?_, ?_⟩⟩
  · exact holds_isMixedBijectionFormula_of_bijection f.bijection hdom₁ hdom₂ hG
  · rw [holds_iAlls]
    intro u
    rw [holds_iAlls]
    intro v
    rw [holds_imp, holds_and, holds_relabel, holds_relabel, holds_relabel, holds_imp]
    rintro ⟨hu, hv_sort⟩ hGuv
    have hu' : IsSorted u := (holds_sortedFormula u).mp hu
    have hv' : IsSorted v := (holds_sortedFormula v).mp hv_sort
    let x := mixedOfSorted u hu'
    let y := mixedOfSorted v hv'
    have hux : SpecialTransformations.Section4.mixedValues x = u := mixedValues_mixedOfSorted u hu'
    have hvy : SpecialTransformations.Section4.mixedValues y = v := mixedValues_mixedOfSorted v hv'
    rw [← hux, ← hvy] at hGuv ⊢
    obtain ⟨hx, hfy⟩ := (hG x y).mp hGuv
    let w₁ : D₁ := ⟨x, hx⟩
    let w₂ : D₂ := f.bijection.map w₁
    let z := Sum.elim (Sum.elim a₀ (SpecialTransformations.Section4.mixedValues x))
      (SpecialTransformations.Section4.mixedValues y)
    have hγ₁ : FormPresentedAt ϖ A₁.form (z ∘ Sum.inl) (gammaGroundFormValue ω₁ w₁) :=
      formPresentedAt_of_vfRealizesIn_eq hW₁ w₁
    have hz₂ : z ∘ isoTargetIdx = Sum.elim a₀ (SpecialTransformations.Section4.mixedValues w₂.val) := by
      funext idx
      cases idx with
      | inl i => rfl
      | inr j => exact congrFun (congrArg SpecialTransformations.Section4.mixedValues hfy.symm) j
    have hγ₂ : FormPresentedAt ϖ A₂.form (z ∘ isoTargetIdx) (gammaGroundFormValue ω₂ w₂) := by
      rw [hz₂]
      exact formPresentedAt_of_vfRealizesIn_eq hW₂ w₂
    exact (holds_formWeightSpec_one_iff A₁.form A₂.form Sum.inl isoTargetIdx z hγ₁ hγ₂).mpr
      (f.preserves w₁)

/-- Conversely, over any `PaperBase` `S` containing `ϖ` and `a`, `Holds ϖ (zeroVFIsoFormula A₁ A₂ G) a`
reconstructs a `GammaGroundZeroMeasuredVFHom` between the realized degree-zero objects over `S`. -/
theorem nonempty_zeroVFHom_of_formula
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (ϖ : M) (hϖ : ϖ ∈ S.base) (a : Params (p + 1) q → M) (ha : ∀ i, a i ∈ S.base)
    (A₁ A₂ : VFCode (p + 1) q 0)
    {W₁ W₂ : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base 0}
    (hW₁ : A₁.RealizesIn hc S.toGammaGroundContext.base ϖ a W₁)
    (hW₂ : A₂.RealizesIn hc S.toGammaGroundContext.base ϖ a W₂)
    {G : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin 0 ⊕ Fin A₁.m)) ⊕ (Fin 0 ⊕ Fin A₂.m))}
    (hvalid : Holds ϖ (zeroVFIsoFormula A₁ A₂ G) a) :
    Nonempty (GammaGroundZeroMeasuredVFHom W₁ W₂) := by
  rcases W₁ with ⟨m₁, D₁, hfin₁, ω₁⟩
  rcases W₂ with ⟨m₂, D₂, hfin₂, ω₂⟩
  have hm₁ : m₁ = A₁.m := hW₁.arity
  have hm₂ : m₂ = A₂.m := hW₂.arity
  subst hm₁; subst hm₂
  have hdom₁ := dom_iff_of_vfRealizesIn_eq hW₁
  have hdom₂ := dom_iff_of_vfRealizesIn_eq hW₂
  obtain ⟨hbij, hwt⟩ := (holds_and _ _ _).mp hvalid
  obtain ⟨B, hBG⟩ := exists_bijection_of_isMixedBijectionFormula hc S ϖ hϖ a ha hbij
  let S₁ := defSetOfMixedFormula hc S ϖ hϖ a ha A₁.dom
  let S₂ := defSetOfMixedFormula hc S ϖ hϖ a ha A₂.dom
  have hcar₁ : S₁.carrier = D₁.carrier := by
    ext x
    exact (mem_defSetOfMixedFormula hc S ϖ hϖ a ha A₁.dom x).trans (hdom₁ x).symm
  have hcar₂ : S₂.carrier = D₂.carrier := by
    ext y
    exact (mem_defSetOfMixedFormula hc S ϖ hϖ a ha A₂.dom y).trans (hdom₂ y).symm
  let bij : GammaGroundBijection D₁ D₂ :=
    ((GammaGroundBijection.ofCarrierEq hcar₂).comp B).comp
      (GammaGroundBijection.ofCarrierEq hcar₁.symm)
  refine ⟨⟨bij, fun w₁ => ?_⟩⟩
  let x := w₁.val
  let w₂ : D₂ := bij.map w₁
  let y := w₂.val
  have hxS₁ : x ∈ S₁.carrier := hcar₁.symm ▸ w₁.property
  have hGxy : Holds ϖ G
      (Sum.elim (Sum.elim a (SpecialTransformations.Section4.mixedValues x))
        (SpecialTransformations.Section4.mixedValues y)) :=
    (hBG x y).mpr ⟨hxS₁, rfl⟩
  have hwt_pt := (holds_iAlls _ _).mp ((holds_iAlls _ _).mp hwt
    (SpecialTransformations.Section4.mixedValues x))
    (SpecialTransformations.Section4.mixedValues y)
  rw [holds_imp, holds_and, holds_relabel, holds_relabel, holds_relabel, holds_imp] at hwt_pt
  have hspec : Holds ϖ (formWeightSpec A₁.form A₂.form Sum.inl isoTargetIdx PtTerm.rvOne)
      (Sum.elim (Sum.elim a (SpecialTransformations.Section4.mixedValues x))
        (SpecialTransformations.Section4.mixedValues y)) :=
    hwt_pt ⟨(holds_sortedFormula _).mpr (isSorted_mixedValues x),
      (holds_sortedFormula _).mpr (isSorted_mixedValues y)⟩ hGxy
  let z := Sum.elim (Sum.elim a (SpecialTransformations.Section4.mixedValues x))
    (SpecialTransformations.Section4.mixedValues y)
  have hγ₁ : FormPresentedAt ϖ A₁.form (z ∘ Sum.inl) (gammaGroundFormValue ω₁ w₁) :=
    formPresentedAt_of_vfRealizesIn_eq hW₁ w₁
  have hz₂ : z ∘ isoTargetIdx = Sum.elim a (SpecialTransformations.Section4.mixedValues w₂.val) := by
    funext idx
    cases idx <;> rfl
  have hγ₂ : FormPresentedAt ϖ A₂.form (z ∘ isoTargetIdx) (gammaGroundFormValue ω₂ w₂) := by
    rw [hz₂]
    exact formPresentedAt_of_vfRealizesIn_eq hW₂ w₂
  exact (holds_formWeightSpec_one_iff A₁.form A₂.form Sum.inl isoTargetIdx z hγ₁ hγ₂).mp hspec

/-! ## Positive degree `0 < k`: coding and reconstructing `GammaGroundMeasuredVFGerm` -/

/-- First-order `L_RV(ϖ)`-formula at parameter variables `Params (p + 1) q` asserting that `(E₁, E₂, G)`
defines a cofull bijection between `A₁.dom` and `A₂.dom` whose graph has a full fixed-label `VF`
derivative at every point satisfying the multiplicative `Γ`-volume equation. -/
def posVFIsoFormula (A₁ A₂ : VFCode (p + 1) q k)
    (E₁ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin A₁.m)))
    (E₂ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin A₂.m)))
    (G : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin k ⊕ Fin A₁.m)) ⊕ (Fin k ⊕ Fin A₂.m))) :
    LRVpt.Formula (Params (p + 1) q) :=
  let s₁ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin A₁.m)) :=
    (sortedFormula k A₁.m).relabel Sum.inr
  let s₂ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin A₂.m)) :=
    (sortedFormula k A₂.m).relabel Sum.inr
  let s₂Pair : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin k ⊕ Fin A₁.m)) ⊕ (Fin k ⊕ Fin A₂.m)) :=
    (sortedFormula k A₂.m).relabel Sum.inr
  let sub₁ := ((s₁ ⊓ E₁).imp A₁.dom).iAlls (Fin k ⊕ Fin A₁.m)
  let sub₂ := ((s₂ ⊓ E₂).imp A₂.dom).iAlls (Fin k ⊕ Fin A₂.m)
  let cofull₁ := ∼ (hasFibrePolydisc (A₁.dom ⊓ ∼ E₁))
  let cofull₂ := ∼ (hasFibrePolydisc (A₂.dom ⊓ ∼ E₂))
  let derivAndWeight :=
    (mixedDerivativeFormula G ⊓
      formWeightSpec A₁.form A₂.form
        (Sum.inl ∘ Sum.inl) (Sum.inl ∘ isoTargetIdx)
        (PtTerm.rv (matrixDetTerm k))).iExs (Fin k × Fin k)
  let pointwise :=
    (((s₁.relabel Sum.inl ⊓ s₂Pair).imp (G.imp derivAndWeight)).iAlls
      (Fin k ⊕ Fin A₂.m)).iAlls (Fin k ⊕ Fin A₁.m)
  sub₁ ⊓ sub₂ ⊓ cofull₁ ⊓ cofull₂ ⊓ isMixedBijectionFormula E₁ E₂ G ⊓ pointwise

/-- Over `S₀` with `(S₀.base : Set M) = definableClosure (insert ϖ (Set.range a₀))`, if there is a
`GammaGroundMeasuredVFGerm` (`0 < k`) between objects realized by `A₁`, `A₂` at `a₀`, then some
quantifier-free formulas `(E₁, E₂, G)` satisfy `posVFIsoFormula A₁ A₂ E₁ E₂ G` at `a₀`. (The
statement records only existence, which is what the transfer uses; it does not assert that `G`
represents the given germ.) -/
theorem exists_posVFIsoFormula_of_germ
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    [CharZero (DiamondIntegral.Section2.VF M)]
    {G₀ : Type} [LinearOrderedCommGroupWithZero G₀] [Valued (DiamondIntegral.Section2.VF M) G₀]
    (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (ϖ : M) (S₀ : PaperBase M) (hk : 0 < k)
    (a₀ : Params (p + 1) q → M)
    (hS₀ : (S₀.base : Set M) = definableClosure (insert ϖ (Set.range a₀)))
    (A₁ A₂ : VFCode (p + 1) q k)
    {W₁ W₂ : GammaGroundMeasuredVFData hc S₀.toGammaGroundContext.base k}
    (hW₁ : A₁.RealizesIn hc S₀.toGammaGroundContext.base ϖ a₀ W₁)
    (hW₂ : A₂.RealizesIn hc S₀.toGammaGroundContext.base ϖ a₀ W₂)
    (f : GammaGroundMeasuredVFGerm S₀.uncountable.le S₀.saturated S₀.small hv hk W₁ W₂) :
    ∃ (E₁ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin A₁.m)))
      (E₂ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin A₂.m)))
      (G : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin k ⊕ Fin A₁.m)) ⊕ (Fin k ⊕ Fin A₂.m))),
      E₁.IsQF ∧ E₂.IsQF ∧ G.IsQF ∧
      Holds ϖ (posVFIsoFormula A₁ A₂ E₁ E₂ G) a₀ := by
  rcases W₁ with ⟨m₁, D₁, hfin₁, ω₁⟩
  rcases W₂ with ⟨m₂, D₂, hfin₂, ω₂⟩
  have hm₁ : m₁ = A₁.m := hW₁.arity
  have hm₂ : m₂ = A₂.m := hW₂.arity
  subst hm₁; subst hm₂
  have hdom₁ := dom_iff_of_vfRealizesIn_eq hW₁
  have hdom₂ := dom_iff_of_vfRealizesIn_eq hW₂
  obtain ⟨g, hsmooth⟩ := exists_smooth_essential_representative hv S₀ hk f
  obtain ⟨E₁, hE₁qf, hE₁⟩ := exists_qfFormula_of_mixedSet hc ϖ S₀ a₀ hS₀ g.source
  obtain ⟨E₂, hE₂qf, hE₂⟩ := exists_qfFormula_of_mixedSet hc ϖ S₀ a₀ hS₀ g.target
  obtain ⟨G, hGqf, hG⟩ := exists_qfFormula_of_mixedMap hc ϖ S₀ a₀ hS₀ g.map
  refine ⟨E₁, E₂, G, hE₁qf, hE₂qf, hGqf, ?_⟩
  unfold posVFIsoFormula
  refine (holds_and _ _ _).mpr ⟨(holds_and _ _ _).mpr ⟨(holds_and _ _ _).mpr
    ⟨(holds_and _ _ _).mpr ⟨(holds_and _ _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- sub₁
    rw [holds_iAlls]
    intro u
    rw [holds_imp, holds_and, holds_relabel]
    rintro ⟨hu, hEu⟩
    have hu' : IsSorted u := (holds_sortedFormula u).mp hu
    let x := mixedOfSorted u hu'
    have hux : SpecialTransformations.Section4.mixedValues x = u := mixedValues_mixedOfSorted u hu'
    rw [← hux] at hEu ⊢
    exact (hdom₁ x).mp (g.source_subset ((hE₁ x).mpr hEu))
  · -- sub₂
    rw [holds_iAlls]
    intro v
    rw [holds_imp, holds_and, holds_relabel]
    rintro ⟨hv_sort, hEv⟩
    have hv' : IsSorted v := (holds_sortedFormula v).mp hv_sort
    let y := mixedOfSorted v hv'
    have hvy : SpecialTransformations.Section4.mixedValues y = v := mixedValues_mixedOfSorted v hv'
    rw [← hvy] at hEv ⊢
    exact (hdom₂ y).mp (g.target_subset ((hE₂ y).mpr hEv))
  · -- cofull₁
    rw [holds_noFibrePolydisc hv (A₁.dom ⊓ ∼ E₁) a₀]
    have hset : {x : DiamondIntegral.Section2.Mixed M k A₁.m |
        Holds ϖ (A₁.dom ⊓ ∼ E₁)
          (Sum.elim a₀ (Sum.elim (fun i => (x.1 i).val) (fun j => (x.2 j).val)))} =
        (D₁.sdiff g.source).carrier := by
      ext x
      change Holds ϖ (A₁.dom ⊓ ∼ E₁) (Sum.elim a₀ (SpecialTransformations.Section4.mixedValues x)) ↔
        x ∈ D₁.carrier ∧ x ∉ g.source.carrier
      rw [holds_and, holds_not, ← hdom₁ x, ← hE₁ x]
    rw [hset]
    exact g.source_small
  · -- cofull₂
    rw [holds_noFibrePolydisc hv (A₂.dom ⊓ ∼ E₂) a₀]
    have hset : {y : DiamondIntegral.Section2.Mixed M k A₂.m |
        Holds ϖ (A₂.dom ⊓ ∼ E₂)
          (Sum.elim a₀ (Sum.elim (fun i => (y.1 i).val) (fun j => (y.2 j).val)))} =
        (D₂.sdiff g.target).carrier := by
      ext y
      change Holds ϖ (A₂.dom ⊓ ∼ E₂) (Sum.elim a₀ (SpecialTransformations.Section4.mixedValues y)) ↔
        y ∈ D₂.carrier ∧ y ∉ g.target.carrier
      rw [holds_and, holds_not, ← hdom₂ y, ← hE₂ y]
    rw [hset]
    exact g.target_small
  · -- isMixedBijectionFormula
    exact holds_isMixedBijectionFormula_of_bijection ⟨g.map, g.bijective⟩ hE₁ hE₂ hG
  · -- pointwise
    rw [holds_iAlls]
    intro u
    rw [holds_iAlls]
    intro v
    rw [holds_imp, holds_and, holds_relabel, holds_relabel, holds_relabel, holds_imp]
    rintro ⟨hu, hv_sort⟩ hGuv
    have hu' : IsSorted u := (holds_sortedFormula u).mp hu
    have hv' : IsSorted v := (holds_sortedFormula v).mp hv_sort
    let x := mixedOfSorted u hu'
    let y := mixedOfSorted v hv'
    have hux : SpecialTransformations.Section4.mixedValues x = u := mixedValues_mixedOfSorted u hu'
    have hvy : SpecialTransformations.Section4.mixedValues y = v := mixedValues_mixedOfSorted v hv'
    rw [← hux, ← hvy] at hGuv ⊢
    obtain ⟨hx, hgy⟩ := (hG x y).mp hGuv
    let pt : g.source := ⟨x, hx⟩
    obtain ⟨D, hder, hwt⟩ := hsmooth pt
    rw [holds_iExs]
    refine ⟨fun ij : Fin k × Fin k => (D ij.1 ij.2).val, (holds_and _ _ _).mpr ⟨?_, ?_⟩⟩
    · have hder' := (holds_mixedDerivativeFormula_iff hk g.map hG pt D).mpr hder
      simpa only [pt, hgy] using hder'
    · let z := Sum.elim
        (Sum.elim (Sum.elim a₀ (SpecialTransformations.Section4.mixedValues x))
          (SpecialTransformations.Section4.mixedValues y))
        (fun ij : Fin k × Fin k => (D ij.1 ij.2).val)
      let w₁ : D₁ := ⟨pt.val, g.source_subset pt.property⟩
      let w₂ : D₂ := ⟨(g.map pt).val, g.target_subset (g.map pt).property⟩
      have hγ₁ : FormPresentedAt ϖ A₁.form (z ∘ (Sum.inl ∘ Sum.inl))
          (gammaGroundFormValue ω₁ w₁) :=
        formPresentedAt_of_vfRealizesIn_eq hW₁ w₁
      have hz₂ : z ∘ (Sum.inl ∘ isoTargetIdx) =
          Sum.elim a₀ (SpecialTransformations.Section4.mixedValues w₂.val) := by
        funext idx
        cases idx with
        | inl i => rfl
        | inr j => exact congrFun (congrArg SpecialTransformations.Section4.mixedValues hgy.symm) j
      have hγ₂ : FormPresentedAt ϖ A₂.form (z ∘ (Sum.inl ∘ isoTargetIdx))
          (gammaGroundFormValue ω₂ w₂) := by
        rw [hz₂]
        exact formPresentedAt_of_vfRealizesIn_eq hW₂ w₂
      have hjac := realize_rv_matrixDetTerm ϖ
        (Sum.elim (Sum.elim a₀ (SpecialTransformations.Section4.mixedValues x))
          (SpecialTransformations.Section4.mixedValues y)) D
      exact (holds_formWeightSpec_iff A₁.form A₂.form
        (Sum.inl ∘ Sum.inl) (Sum.inl ∘ isoTargetIdx) (PtTerm.rv (matrixDetTerm k)) z
        hγ₁ hγ₂ hjac).mpr hwt

/-- Conversely, over any `PaperBase` `S` containing `ϖ` and `a`,
`Holds ϖ (posVFIsoFormula A₁ A₂ E₁ E₂ G) a` reconstructs a `GammaGroundMeasuredVFGerm` (`0 < k`)
between the realized objects over `S`. -/
theorem nonempty_posVFGerm_of_formula
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    [CharZero (DiamondIntegral.Section2.VF M)]
    {G₀ : Type} [LinearOrderedCommGroupWithZero G₀] [Valued (DiamondIntegral.Section2.VF M) G₀]
    (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) (hk : 0 < k)
    (ϖ : M) (hϖ : ϖ ∈ S.base) (a : Params (p + 1) q → M) (ha : ∀ i, a i ∈ S.base)
    (A₁ A₂ : VFCode (p + 1) q k)
    {W₁ W₂ : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k}
    (hW₁ : A₁.RealizesIn hc S.toGammaGroundContext.base ϖ a W₁)
    (hW₂ : A₂.RealizesIn hc S.toGammaGroundContext.base ϖ a W₂)
    {E₁ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin A₁.m))}
    {E₂ : LRVpt.Formula (Params (p + 1) q ⊕ (Fin k ⊕ Fin A₂.m))}
    {G : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin k ⊕ Fin A₁.m)) ⊕ (Fin k ⊕ Fin A₂.m))}
    (hvalid : Holds ϖ (posVFIsoFormula A₁ A₂ E₁ E₂ G) a) :
    Nonempty (GammaGroundMeasuredVFGerm S.uncountable.le S.saturated S.small hv hk W₁ W₂) := by
  rcases W₁ with ⟨m₁, D₁, hfin₁, ω₁⟩
  rcases W₂ with ⟨m₂, D₂, hfin₂, ω₂⟩
  have hm₁ : m₁ = A₁.m := hW₁.arity
  have hm₂ : m₂ = A₂.m := hW₂.arity
  subst hm₁; subst hm₂
  have hdom₁ := dom_iff_of_vfRealizesIn_eq hW₁
  have hdom₂ := dom_iff_of_vfRealizesIn_eq hW₂
  unfold posVFIsoFormula at hvalid
  obtain ⟨h12345, hptwise⟩ := (holds_and _ _ _).mp hvalid
  obtain ⟨h1234, hbij⟩ := (holds_and _ _ _).mp h12345
  obtain ⟨h123, hcofull₂⟩ := (holds_and _ _ _).mp h1234
  obtain ⟨h12, hcofull₁⟩ := (holds_and _ _ _).mp h123
  obtain ⟨hsub₁, hsub₂⟩ := (holds_and _ _ _).mp h12
  let S₁ := defSetOfMixedFormula hc S ϖ hϖ a ha E₁
  let S₂ := defSetOfMixedFormula hc S ϖ hϖ a ha E₂
  obtain ⟨B, hBG⟩ := exists_bijection_of_isMixedBijectionFormula hc S ϖ hϖ a ha hbij
  have hS₁sub : S₁.carrier ⊆ D₁.carrier := by
    intro x hx
    have hx' : Holds ϖ E₁ (Sum.elim a (SpecialTransformations.Section4.mixedValues x)) :=
      (mem_defSetOfMixedFormula hc S ϖ hϖ a ha E₁ x).mp hx
    have hstep := (holds_iAlls _ _).mp hsub₁ (SpecialTransformations.Section4.mixedValues x)
    rw [holds_imp, holds_and, holds_relabel] at hstep
    exact (hdom₁ x).mpr (hstep ⟨(holds_sortedFormula _).mpr (isSorted_mixedValues x), hx'⟩)
  have hS₂sub : S₂.carrier ⊆ D₂.carrier := by
    intro y hy
    have hy' : Holds ϖ E₂ (Sum.elim a (SpecialTransformations.Section4.mixedValues y)) :=
      (mem_defSetOfMixedFormula hc S ϖ hϖ a ha E₂ y).mp hy
    have hstep := (holds_iAlls _ _).mp hsub₂ (SpecialTransformations.Section4.mixedValues y)
    rw [holds_imp, holds_and, holds_relabel] at hstep
    exact (hdom₂ y).mpr (hstep ⟨(holds_sortedFormula _).mpr (isSorted_mixedValues y), hy'⟩)
  have hS₁small : DiamondIntegral.Section2.vfDimension (D₁.sdiff S₁).carrier < (k : WithBot ℕ) := by
    have hdim := (holds_noFibrePolydisc hv (A₁.dom ⊓ ∼ E₁) a).mp hcofull₁
    have hset : {x : DiamondIntegral.Section2.Mixed M k A₁.m |
        Holds ϖ (A₁.dom ⊓ ∼ E₁)
          (Sum.elim a (Sum.elim (fun i => (x.1 i).val) (fun j => (x.2 j).val)))} =
        (D₁.sdiff S₁).carrier := by
      ext x
      change Holds ϖ (A₁.dom ⊓ ∼ E₁) (Sum.elim a (SpecialTransformations.Section4.mixedValues x)) ↔
        x ∈ D₁.carrier ∧ x ∉ S₁.carrier
      rw [holds_and, holds_not, ← hdom₁ x,
        mem_defSetOfMixedFormula hc S ϖ hϖ a ha E₁ x]
    rwa [hset] at hdim
  have hS₂small : DiamondIntegral.Section2.vfDimension (D₂.sdiff S₂).carrier < (k : WithBot ℕ) := by
    have hdim := (holds_noFibrePolydisc hv (A₂.dom ⊓ ∼ E₂) a).mp hcofull₂
    have hset : {y : DiamondIntegral.Section2.Mixed M k A₂.m |
        Holds ϖ (A₂.dom ⊓ ∼ E₂)
          (Sum.elim a (Sum.elim (fun i => (y.1 i).val) (fun j => (y.2 j).val)))} =
        (D₂.sdiff S₂).carrier := by
      ext y
      change Holds ϖ (A₂.dom ⊓ ∼ E₂) (Sum.elim a (SpecialTransformations.Section4.mixedValues y)) ↔
        y ∈ D₂.carrier ∧ y ∉ S₂.carrier
      rw [holds_and, holds_not, ← hdom₂ y,
        mem_defSetOfMixedFormula hc S ϖ hϖ a ha E₂ y]
    rwa [hset] at hdim
  let g : GammaGroundEssentialVFMap D₁ D₂ :=
    ⟨S₁, S₂, hS₁sub, hS₂sub, hS₁small, hS₂small, B.map, B.bijective⟩
  have hpres : g.Preserves Values.vfValueHom
      (gammaGroundMeasuredVFWeight ⟨A₁.m, D₁, hfin₁, ω₁⟩)
      (gammaGroundMeasuredVFWeight ⟨A₂.m, D₂, hfin₂, ω₂⟩) := by
    intro pt
    let x := pt.val
    let y := (B.map pt).val
    have hGxy : Holds ϖ G
        (Sum.elim (Sum.elim a (SpecialTransformations.Section4.mixedValues x))
          (SpecialTransformations.Section4.mixedValues y)) :=
      (hBG x y).mpr ⟨pt.property, rfl⟩
    have hstep := (holds_iAlls _ _).mp ((holds_iAlls _ _).mp hptwise
      (SpecialTransformations.Section4.mixedValues x))
      (SpecialTransformations.Section4.mixedValues y)
    rw [holds_imp, holds_and, holds_relabel, holds_relabel, holds_relabel, holds_imp] at hstep
    obtain ⟨d, hd⟩ := (holds_iExs _ _).mp (hstep
      ⟨(holds_sortedFormula _).mpr (isSorted_mixedValues x),
        (holds_sortedFormula _).mpr (isSorted_mixedValues y)⟩ hGxy)
    obtain ⟨hderF, hwtF⟩ := (holds_and _ _ _).mp hd
    have hdVF := matrix_isVF_of_holds_mixedDerivativeFormula hderF
    let D : Matrix (Fin k) (Fin k) (VFType (M := M)) := fun i j => ⟨d (i, j), hdVF (i, j)⟩
    have hd_eq : d = fun ij : Fin k × Fin k => (D ij.1 ij.2).val := by
      funext ⟨i, j⟩
      rfl
    rw [hd_eq] at hderF hwtF
    have hder := (holds_mixedDerivativeFormula_iff hk B.map hBG pt D).mp hderF
    let z := Sum.elim
      (Sum.elim (Sum.elim a (SpecialTransformations.Section4.mixedValues x))
        (SpecialTransformations.Section4.mixedValues y))
      (fun ij : Fin k × Fin k => (D ij.1 ij.2).val)
    let w₁ : D₁ := ⟨pt.val, g.source_subset pt.property⟩
    let w₂ : D₂ := ⟨(g.map pt).val, g.target_subset (g.map pt).property⟩
    have hγ₁ : FormPresentedAt ϖ A₁.form (z ∘ (Sum.inl ∘ Sum.inl))
        (gammaGroundFormValue ω₁ w₁) :=
      formPresentedAt_of_vfRealizesIn_eq hW₁ w₁
    have hz₂ : z ∘ (Sum.inl ∘ isoTargetIdx) =
        Sum.elim a (SpecialTransformations.Section4.mixedValues w₂.val) := by
      funext idx
      cases idx <;> rfl
    have hγ₂ : FormPresentedAt ϖ A₂.form (z ∘ (Sum.inl ∘ isoTargetIdx))
        (gammaGroundFormValue ω₂ w₂) := by
      rw [hz₂]
      exact formPresentedAt_of_vfRealizesIn_eq hW₂ w₂
    have hjac := realize_rv_matrixDetTerm ϖ
      (Sum.elim (Sum.elim a (SpecialTransformations.Section4.mixedValues x))
        (SpecialTransformations.Section4.mixedValues y)) D
    have hwt := (holds_formWeightSpec_iff A₁.form A₂.form
      (Sum.inl ∘ Sum.inl) (Sum.inl ∘ isoTargetIdx) (PtTerm.rv (matrixDetTerm k)) z
      hγ₁ hγ₂ hjac).mp hwtF
    exact ⟨D.det, hasMixedVFJacobianAt_of_derivativeMatrix hder, hwt⟩
  exact ⟨gammaGroundMeasuredOfRepresentative S.uncountable.le S.saturated S.small hv hk ⟨g, hpres⟩⟩

/-! ## Unified transfer of `GammaGroundMeasuredVFKPlus` equality -/

/-- **Step 3 (measured VF class transfer).** If `A₁`, `A₂` realize `W₁`, `W₂` at `a₀` over a
`PaperBase` `S₀` of `U.M` with `(S₀.base : Set U.M) = definableClosure (insert U.ϖ (Set.range a₀))`,
and also realize `W₁'`, `W₂'` at `a` (lying in `R.S.base`) over `R.S` in `R.M`, with
`SamePointedType U.ϖ a₀ R.ϖ a`, then equality of measured VF classes in `K₊ μVF[k]` over `S₀`
transfers to equality in `K₊ μVF[k]` over `R.S`. -/
theorem transfer_measuredVFClass_eq
    (U : PointedAmbient) (S₀ : PaperBase U.M)
    (a₀ : Params (p + 1) q → U.M)
    (hS₀ : (S₀.base : Set U.M) = definableClosure (insert U.ϖ (Set.range a₀)))
    (R : HenRealization) (a : Params (p + 1) q → R.M) (ha : ∀ i, a i ∈ R.S.base)
    (htype : SamePointedType U.ϖ a₀ R.ϖ a)
    (A₁ A₂ : VFCode (p + 1) q k)
    {W₁ W₂ : GammaGroundMeasuredVFData U.hc S₀.toGammaGroundContext.base k}
    (hW₁ : A₁.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ a₀ W₁)
    (hW₂ : A₂.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ a₀ W₂)
    {W₁' W₂' : VFCode.Obj R k}
    (hW₁' : A₁.Realizes R a W₁') (hW₂' : A₂.Realizes R a W₂')
    (heq : gammaGroundMeasuredVFClass S₀.uncountable.le S₀.saturated S₀.small U.hv W₁ =
      gammaGroundMeasuredVFClass S₀.uncountable.le S₀.saturated S₀.small U.hv W₂) :
    gammaGroundMeasuredVFClass R.S.uncountable.le R.S.saturated R.S.small R.hv W₁' =
      gammaGroundMeasuredVFClass R.S.uncountable.le R.S.saturated R.S.small R.hv W₂' := by
  obtain ⟨f⟩ := (gammaGroundMeasuredVFClass_eq_iff_iso
    S₀.uncountable.le S₀.saturated S₀.small U.hv).mp heq
  apply (gammaGroundMeasuredVFClass_eq_iff_iso
    R.S.uncountable.le R.S.saturated R.S.small R.hv).mpr
  cases k with
  | zero =>
    change GammaGroundZeroMeasuredVFHom W₁ W₂ at f
    obtain ⟨G, _, hG⟩ := exists_zeroVFIsoFormula_of_hom U.hc U.ϖ S₀ a₀ hS₀ A₁ A₂ hW₁ hW₂ f
    exact nonempty_zeroVFHom_of_formula R.hc R.S R.ϖ R.mem a ha A₁ A₂ hW₁' hW₂'
      ((htype _).mp hG)
  | succ n =>
    let hk := Nat.zero_lt_succ n
    change GammaGroundMeasuredVFGerm S₀.uncountable.le S₀.saturated S₀.small U.hv hk W₁ W₂ at f
    obtain ⟨E₁, E₂, G, _, _, _, hpos⟩ :=
      exists_posVFIsoFormula_of_germ U.hc U.hv U.ϖ S₀ hk a₀ hS₀ A₁ A₂ hW₁ hW₂ f
    exact nonempty_posVFGerm_of_formula R.hc R.hv R.S hk R.ϖ R.mem a ha A₁ A₂ hW₁' hW₂'
      ((htype _).mp hpos)

end SpecializingHK.PaperI.Section6
