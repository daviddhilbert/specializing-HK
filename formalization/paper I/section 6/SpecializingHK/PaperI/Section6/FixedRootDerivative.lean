import SpecializingHK.PaperI.Section6.FixedRootWeight
import «section 3».GammaGroundMeasuredVFGerms
import «section 3».GammaGroundPointwiseVFMeasure
import Section3.RingSyntax

/-!
# Paper I, §6: first-order `L_RV(ϖ)` formula for fixed-label VF derivatives and smooth representatives

For positive degree `0 < k`:

1. `exists_smooth_essential_representative`: from a `GammaGroundMeasuredVFGerm` over a `PaperBase`,
   an open-fibred `GammaGroundEssentialVFMap` `g` between the same domains (built from a
   representative of the germ, restricted; the statement records only the existence of `g`, not that
   it represents the given germ; built from
   `gammaGroundRegularMeasureLocus` and `gammaGroundFibreInterior`) such that at *every* point
   `p : g.source`, `g.map` has a full fixed-label Fréchet derivative `Matrix.toLin' D` whose
   determinant `D.det` satisfies the multiplicative `Γ`-volume equation.
2. `matrixDetTerm`, `mixedDerivativeFormula`, `holds_mixedDerivativeFormula_iff`: the `L_RV(ϖ)`
   polynomial determinant term of a `k × k` matrix of VF variables and the first-order `ε`–`δ`
   `L_RV(ϖ)`-formula characterizing `HasMixedVFDerivativeAt F p (Matrix.toLin' D)` in any model of
   `ACVF`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section6

open Section2 Section4

variable {p q k m₁ m₂ : ℕ}

/-! ## Smooth open-fibred representatives of measured VF germs -/

/-- A full fixed-label Fréchet derivative with matrix `D` yields `HasMixedVFJacobianAt` with
Jacobian `D.det`. -/
theorem hasMixedVFJacobianAt_of_derivativeMatrix
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {A : Set ((Fin k → VFType (M := M)) × (Fin m₁ → CanonicalRV.RVSort M))}
    {B : Set ((Fin k → VFType (M := M)) × (Fin m₂ → CanonicalRV.RVSort M))}
    {f : A → B} {pt : A} {D : Matrix (Fin k) (Fin k) (VFType (M := M))}
    (hD : HasMixedVFDerivativeAt f pt (Matrix.toLin' D)) :
    HasMixedVFJacobianAt f pt D.det := by
  obtain ⟨F, hF, hder⟩ := hD
  have hdet : (LinearMap.toMatrix' (Matrix.toLin' D)).det = D.det := by
    rw [LinearMap.toMatrix'_toLin']
  exact hdet ▸ ⟨F, hF, hder.hasJacobianAt⟩

/-- If there is a `GammaGroundMeasuredVFGerm` between `W₁` and `W₂` over a `PaperBase` `S` in positive
degree `0 < k`, then there is an essential map `g : GammaGroundEssentialVFMap W₁.domain W₂.domain`
(the proof restricts a representative of the germ; the statement asserts only that some such `g`
exists) such that at *every* point
`pt : g.source`, `g.map` has a full fixed-label derivative `Matrix.toLin' D` satisfying the
multiplicative `Γ`-volume equation. -/
theorem exists_smooth_essential_representative
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)}
    [CharZero (DiamondIntegral.Section2.VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) (hk : 0 < k)
    {W₁ W₂ : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k}
    (f : GammaGroundMeasuredVFGerm S.uncountable.le S.saturated S.small hv hk W₁ W₂) :
    ∃ g : GammaGroundEssentialVFMap W₁.domain W₂.domain,
      ∀ pt : g.source, ∃ D : Matrix (Fin k) (Fin k) (VFType (M := M)),
        HasMixedVFDerivativeAt g.map pt (Matrix.toLin' D) ∧
        (gammaGroundFormValue W₁.form ⟨pt.val, g.source_subset pt.property⟩).val =
          (gammaGroundFormValue W₂.form ⟨(g.map pt).val, g.target_subset (g.map pt).property⟩).val *
            Values.vfValueHom D.det := by
  obtain ⟨r₀, _⟩ := f.property
  let f₀ := r₀.val
  let D₀ := gammaGroundRegularMeasureLocus hk f₀.map
    (f₀.sourceForm W₁.form) (f₀.targetForm W₂.form)
  let E := gammaGroundFibreInterior hk D₀
  have hE : E.carrier ⊆ f₀.source.carrier :=
    (gammaGroundFibreInterior_subset hk D₀).trans
      (gammaGroundRegularMeasureLocus_subset hk f₀.map
        (f₀.sourceForm W₁.form) (f₀.targetForm W₂.form))
  have hsmall : DiamondIntegral.Section2.vfDimension (W₁.domain.sdiff E).carrier <
      (k : WithBot ℕ) :=
    gammaGroundFibreInterior_preserves_cofull W₁.domain D₀
      S.uncountable.le S.saturated S.small hv hk
      (f₀.regularMeasureLocus_cofull S.uncountable.le S.saturated S.small hv hk
        W₁.form W₂.form r₀.property.toGeneric)
  let g := f₀.restrictSource S.uncountable.le S.saturated S.small hv hk E hE hsmall
  refine ⟨g, fun pt => ?_⟩
  have hptD : pt.val ∈ D₀.carrier := gammaGroundFibreInterior_subset hk D₀ pt.property
  obtain ⟨q₀, hq₀, L, ⟨F, ⟨ρ, hρ⟩, hder⟩, hw⟩ :=
    (mem_gammaGroundRegularMeasureLocus hk f₀.map
      (f₀.sourceForm W₁.form) (f₀.targetForm W₂.form) pt.val).mp hptD
  obtain ⟨δ, hδ⟩ := gammaGroundFibreInterior_open_fibres hk D₀ pt
  let D : Matrix (Fin k) (Fin k) (VFType (M := M)) := LinearMap.toMatrix' L
  have hDL : Matrix.toLin' D = L := Matrix.toLin'_toMatrix' L
  let p₀ : f₀.source := ⟨pt.val, hE pt.property⟩
  have hpq : p₀ = q₀ := Subtype.ext hq₀.symm
  refine ⟨D, ?_, ?_⟩
  · rw [hDL]
    have hder' : HasVFDerivativeAt F pt.val.1 L := by
      simpa only [show q₀.val.1 = pt.val.1 from congrArg Prod.fst hq₀] using hder
    refine ⟨F, ⟨max ρ δ, fun x hx => ?_⟩, hder'⟩
    have hxball : x ∈ vfBall q₀.val.1 ρ := by
      rw [show q₀.val.1 = pt.val.1 from congrArg Prod.fst hq₀]
      exact vfBall_anti (le_max_left _ _) hx
    obtain ⟨hxSrc, hFx⟩ := hρ x hxball
    have hxE : (x, pt.val.2) ∈ E.carrier := by
      exact hδ x (vfBall_anti (le_max_right _ _) hx)
    refine ⟨hxE, ?_⟩
    have hq₂ : (⟨(x, pt.val.2), hE hxE⟩ : f₀.source) =
        ⟨(x, q₀.val.2), hxSrc⟩ := by
      apply Subtype.ext
      exact Prod.ext rfl (congrArg Prod.snd hq₀).symm
    have hmap_pt : (g.map pt).val = (f₀.map q₀).val := by
      change (f₀.map p₀).val = (f₀.map q₀).val
      rw [hpq]
    change (f₀.map ⟨(x, pt.val.2), hE hxE⟩).val = (F x, (g.map pt).val.2)
    rw [hq₂, hmap_pt]
    exact hFx
  · rw [← hpq] at hw
    exact hw

/-! ## Polynomial determinant term and first-order fixed-label derivative formula -/

/-- The `L_RV(ϖ)` polynomial determinant term of a `k × k` matrix of `VF` variables indexed by
`Sum.inr : Fin k × Fin k → δ ⊕ (Fin k × Fin k)`. -/
def matrixDetTerm {δ : Type} (k : ℕ) : LRVpt.Term (δ ⊕ (Fin k × Fin k)) :=
  let P : Matrix (Fin k) (Fin k) (FreeCommRing (Fin k × Fin k)) :=
    fun i j => FreeCommRing.of (i, j)
  (incl.onTerm (RingSyntax.ofRingTerm (FirstOrder.Ring.termOfFreeCommRing P.det))).relabel Sum.inr

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing in
/-- Realizing `matrixDetTerm k` at a `k × k` `VF` matrix `D` evaluates to `(D.det).val`. -/
theorem realize_matrixDetTerm
    {M δ : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (ϖ : M)
    (z : δ → M) (D : Matrix (Fin k) (Fin k) (VFType (M := M))) :
    (matrixDetTerm k).realize (M := Pointed M ϖ)
      (Sum.elim z (fun ij => (D ij.1 ij.2).val)) = D.det.val := by
  dsimp only [matrixDetTerm]
  rw [Term.realize_relabel, LHom.realize_onTerm]
  have hcomp :
      (Section2.Pointed.mk ϖ ∘ Sum.elim z (fun ij : Fin k × Fin k => (D ij.1 ij.2).val)) ∘
        Sum.inr =
      fun ij : Fin k × Fin k => (D ij.1 ij.2).val := rfl
  change (RingSyntax.ofRingTerm _).realize (M := M)
    (fun ij : Fin k × Fin k => (D ij.1 ij.2).val) = D.det.val
  rw [RingSyntax.realizes, FirstOrder.Ring.realize_termOfFreeCommRing, RingHom.map_det]
  congr 1
  congr 1
  ext i j
  exact FreeCommRing.lift_of _ _

private abbrev DerivBaseVars (p q k m₁ m₂ : ℕ) :=
  ((Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂)) ⊕ (Fin k × Fin k)

private abbrev DerivInnerVars (p q k m₁ m₂ : ℕ) :=
  (((DerivBaseVars p q k m₁ m₂ ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin k) ⊕ Fin k

private abbrev DerivArithVars (k : ℕ) :=
  (Fin k ⊕ Fin k) ⊕ ((Fin k ⊕ Fin k) ⊕ ((Fin k × Fin k) ⊕ Fin 1))

private def derivResidualTerm (i : Fin k) : LRVpt.Term (DerivArithVars k) :=
  let xTerm (l : Fin k) : FreeCommRing (DerivArithVars k) := FreeCommRing.of (.inl (.inl l))
  let bTerm (l : Fin k) : FreeCommRing (DerivArithVars k) := FreeCommRing.of (.inl (.inr l))
  incl.onTerm (RingSyntax.ofRingTerm (FirstOrder.Ring.termOfFreeCommRing
    (FreeCommRing.of (.inr (.inl (.inr i))) - FreeCommRing.of (.inr (.inl (.inl i))) -
      ∑ l : Fin k, FreeCommRing.of (.inr (.inr (.inl (i, l)))) * (bTerm l - xTerm l))))

private def derivScaleTerm (j : Fin k) : LRVpt.Term (DerivArithVars k) :=
  let xTerm (l : Fin k) : FreeCommRing (DerivArithVars k) := FreeCommRing.of (.inl (.inl l))
  let bTerm (l : Fin k) : FreeCommRing (DerivArithVars k) := FreeCommRing.of (.inl (.inr l))
  incl.onTerm (RingSyntax.ofRingTerm (FirstOrder.Ring.termOfFreeCommRing
    (FreeCommRing.of (.inr (.inr (.inr 0))) * (bTerm j - xTerm j))))

private def derivAtBase :
    DerivBaseVars p q k m₁ m₂ → DerivInnerVars p q k m₁ m₂ :=
  Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl

private def derivGraphBranch :
    (Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂) →
      DerivInnerVars p q k m₁ m₂ :=
  Sum.elim
    (Sum.elim
      (fun idx => derivAtBase (.inl (.inl (.inl idx))))
      (Sum.elim
        (fun i => .inl (.inr i))
        (fun j => derivAtBase (.inl (.inl (.inr (.inr j)))))))
    (Sum.elim
      (fun i => .inr i)
      (fun j => derivAtBase (.inl (.inr (.inr j)))))

private def derivArithMap :
    DerivArithVars k → DerivInnerVars p q k m₁ m₂ :=
  Sum.elim
    (Sum.elim
      (fun i => derivAtBase (.inl (.inl (.inr (.inl i)))))
      (fun i => .inl (.inr i)))
    (Sum.elim
      (Sum.elim
        (fun i => derivAtBase (.inl (.inr (.inl i))))
        (fun i => .inr i))
      (Sum.elim
        (fun ij => derivAtBase (.inr ij))
        (fun u => .inl (.inl (.inl (.inr u))))))

private def properVFRadiusFormula {α : Type} (idx : α) : LRVpt.Formula α :=
  PtTerm.isVF (.var idx) ⊓ ∼ ((PtTerm.rv (.var idx)).equal PtTerm.rvZero)

/-- First-order `L_RV(ϖ)`-formula expressing that at `(a, x, y, D)` (with `D` a `k × k` matrix of
`VF` entries), the map with graph `G(a, ·, ·)` has full fixed-label `VF` derivative
`Matrix.toLin' D` at `x` with value `y`. -/
def mixedDerivativeFormula
    (G : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂))) :
    LRVpt.Formula (DerivBaseVars p q k m₁ m₂) :=
  let tolIdx : DerivBaseVars p q k m₁ m₂ ⊕ Fin 1 := .inr 0
  let radIdx : (DerivBaseVars p q k m₁ m₂ ⊕ Fin 1) ⊕ Fin 1 := .inr 0
  let inBall : LRVpt.Formula (((DerivBaseVars p q k m₁ m₂ ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin k) :=
    vfSorts Sum.inr ⊓
      Formula.iInf fun i : Fin k =>
        ∼ (PtTerm.le
          (PtTerm.rv (PtTerm.vfSub
            (.var (.inr i))
            (.var (.inl (.inl (.inl (.inl (.inl (.inr (.inl i))))))))))
          (PtTerm.rv (.var (.inl (.inr 0)))))
  let samePt : LRVpt.Formula (DerivInnerVars p q k m₁ m₂) :=
    Formula.iInf fun j : Fin k =>
      (Term.var (.inl (.inr j))).equal (Term.var (derivAtBase (.inl (.inl (.inr (.inl j))))))
  let smallRem : LRVpt.Formula (DerivInnerVars p q k m₁ m₂) :=
    Formula.iInf fun i : Fin k =>
      Formula.iSup fun j : Fin k =>
        ∼ (PtTerm.le
          (PtTerm.rv ((derivResidualTerm i).relabel derivArithMap))
          (PtTerm.rv ((derivScaleTerm j).relabel derivArithMap)))
  let bodyZ : LRVpt.Formula (DerivInnerVars p q k m₁ m₂) :=
    vfSorts Sum.inr ⊓ G.relabel derivGraphBranch ⊓ (samePt ⊔ smallRem)
  let bodyB := (inBall.imp (bodyZ.iExs (Fin k))).iAlls (Fin k)
  let bodyD := (properVFRadiusFormula radIdx ⊓ bodyB).iExs (Fin 1)
  let bodyE := ((properVFRadiusFormula tolIdx).imp bodyD).iAlls (Fin 1)
  let matVF : LRVpt.Formula (DerivBaseVars p q k m₁ m₂) :=
    Formula.iInf fun ij : Fin k × Fin k => PtTerm.isVF (.var (Sum.inr ij))
  matVF ⊓ bodyE

private theorem holds_inf {M α : Type} [LRV.Structure M] {ϖ : M}
    (φ ψ : LRVpt.Formula α) (v : α → M) :
    Holds ϖ (φ ⊓ ψ) v ↔ Holds ϖ φ v ∧ Holds ϖ ψ v :=
  Formula.realize_inf

private theorem holds_sup {M α : Type} [LRV.Structure M] {ϖ : M}
    (φ ψ : LRVpt.Formula α) (v : α → M) :
    Holds ϖ (φ ⊔ ψ) v ↔ Holds ϖ φ v ∨ Holds ϖ ψ v :=
  Formula.realize_sup

private theorem holds_imp {M α : Type} [LRV.Structure M] {ϖ : M}
    (φ ψ : LRVpt.Formula α) (v : α → M) :
    Holds ϖ (φ.imp ψ) v ↔ (Holds ϖ φ v → Holds ϖ ψ v) :=
  Formula.realize_imp

private theorem holds_not {M α : Type} [LRV.Structure M] {ϖ : M}
    (φ : LRVpt.Formula α) (v : α → M) :
    Holds ϖ (∼φ) v ↔ ¬ Holds ϖ φ v :=
  Formula.realize_not

private theorem holds_iInf {M α ι : Type} [LRV.Structure M] [Finite ι] {ϖ : M}
    (φ : ι → LRVpt.Formula α) (v : α → M) :
    Holds ϖ (Formula.iInf φ) v ↔ ∀ i, Holds ϖ (φ i) v :=
  Formula.realize_iInf

private theorem holds_iSup {M α ι : Type} [LRV.Structure M] [Finite ι] {ϖ : M}
    (φ : ι → LRVpt.Formula α) (v : α → M) :
    Holds ϖ (Formula.iSup φ) v ↔ ∃ i, Holds ϖ (φ i) v :=
  Formula.realize_iSup

private theorem holds_relabel {M α β : Type} [LRV.Structure M] {ϖ : M}
    (φ : LRVpt.Formula α) (g : α → β) (v : β → M) :
    Holds ϖ (φ.relabel g) v ↔ Holds ϖ φ (v ∘ g) :=
  Formula.realize_relabel

private theorem holds_iAlls {M α β : Type} [LRV.Structure M] [Finite β] {ϖ : M}
    (φ : LRVpt.Formula (α ⊕ β)) (v : α → M) :
    Holds ϖ (φ.iAlls β) v ↔ ∀ t : β → M, Holds ϖ φ (Sum.elim v t) :=
  Formula.realize_iAlls

private theorem holds_iExs {M α β : Type} [LRV.Structure M] [Finite β] {ϖ : M}
    (φ : LRVpt.Formula (α ⊕ β)) (v : α → M) :
    Holds ϖ (φ.iExs β) v ↔ ∃ t : β → M, Holds ϖ φ (Sum.elim v t) :=
  Formula.realize_iExs

private theorem holds_ptIsVF {M α : Type} [LRV.Structure M] {ϖ : M}
    (t : LRVpt.Term α) (v : α → M) :
    Holds ϖ (PtTerm.isVF t) v ↔
      iVF (t.realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v)) :=
  Formula.realize_rel₁ (L := LRVpt) (M := Pointed M ϖ) (R := Sum.inl Rel.memVF)
    (t := t) (v := Section2.Pointed.mk ϖ ∘ v)

private theorem holds_ptLe {M α : Type} [LRV.Structure M] {ϖ : M}
    (s t : LRVpt.Term α) (v : α → M) :
    Holds ϖ (PtTerm.le s t) v ↔
      iLe (s.realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v))
        (t.realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v)) :=
  Formula.realize_rel₂ (L := LRVpt) (M := Pointed M ϖ) (R := Sum.inl Rel.rvLe)
    (v := Section2.Pointed.mk ϖ ∘ v)

private theorem realize_ptRv {M α : Type} [LRV.Structure M] {ϖ : M}
    (t : LRVpt.Term α) (v : α → M) :
    (PtTerm.rv t).realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v) =
      iRv (t.realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v)) :=
  Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvMap) (t := t)
    (v := Section2.Pointed.mk ϖ ∘ v)

private theorem realize_ptRvZero {M α : Type} [LRV.Structure M] {ϖ : M} (v : α → M) :
    (PtTerm.rvZero : LRVpt.Term α).realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v) =
      iRVZero := by
  change Structure.funMap (L := LRV) (M := M) Fn.rvZero _ = (iRVZero : M)
  exact congrArg (Structure.funMap (L := LRV) Fn.rvZero) (Subsingleton.elim _ _)

private theorem realize_ptVfSub {M α : Type} [LRV.Structure M] {ϖ : M}
    (s t : LRVpt.Term α) (v : α → M) :
    (PtTerm.vfSub s t).realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v) =
      iVFAdd (s.realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v))
        (iVFNeg (t.realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v))) := by
  let negT : LRVpt.Term α := Term.func (Sum.inl Fn.vfNeg) ![t]
  have hneg : negT.realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v) =
      iVFNeg (t.realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v)) :=
    Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.vfNeg) (t := t)
      (v := Section2.Pointed.mk ϖ ∘ v)
  calc
    (PtTerm.vfSub s t).realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v) =
        iVFAdd (s.realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v))
          (negT.realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v)) :=
      Term.realize_functions_apply₂ (L := LRVpt) (f := Sum.inl Fn.vfAdd) (t₁ := s) (t₂ := negT)
        (v := Section2.Pointed.mk ϖ ∘ v)
    _ = _ := congrArg (iVFAdd _) hneg

private theorem holds_not_le_rv_iff {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {ϖ : M} (s t : LRVpt.Term α) (v : α → M) {x y : VFType (M := M)}
    (hs : s.realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v) = x.val)
    (ht : t.realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v) = y.val) :
    Holds ϖ (∼ (PtTerm.le (PtTerm.rv s) (PtTerm.rv t))) v ↔
      Values.vfValueHom y < Values.vfValueHom x := by
  rw [holds_not, holds_ptLe, realize_ptRv, realize_ptRv, hs, ht]
  exact (not_congr (Values.vf_pred_iff_gamma_le y x)).trans not_le

private theorem holds_equal {M α : Type} [LRV.Structure M] {ϖ : M}
    (s t : LRVpt.Term α) (v : α → M) :
    Holds ϖ (s.equal t) v ↔
      s.realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v) =
        t.realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ v) :=
  Formula.realize_equal (M := Pointed M ϖ) (x := Section2.Pointed.mk ϖ ∘ v)

private theorem holds_properVFRadiusFormula {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {ϖ : M} (idx : α) (v : α → M) :
    Holds ϖ (properVFRadiusFormula idx) v ↔
      ∃ r : VFType (M := M), r ≠ 0 ∧ v idx = r.val := by
  rw [properVFRadiusFormula, holds_inf, holds_not, holds_ptIsVF, holds_equal, realize_ptRv,
    realize_ptRvZero]
  change (iVF (v idx) ∧ iRv (v idx) ≠ iRVZero) ↔ _
  constructor
  · rintro ⟨hvf, hne⟩
    let r : VFType (M := M) := ⟨v idx, hvf⟩
    exact ⟨r, fun hr => hne ((CanonicalRV.encodedRv_zero_iff r).mpr hr), rfl⟩
  · rintro ⟨r, hr, hval⟩
    rw [hval]
    exact ⟨r.property, fun h => hr ((CanonicalRV.encodedRv_zero_iff r).mp h)⟩

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing in
private theorem realize_derivResidualTerm {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (x b y z : Fin k → VFType (M := M))
    (D : Matrix (Fin k) (Fin k) (VFType (M := M))) (e : VFType (M := M)) (i : Fin k) :
    let w : DerivArithVars k → VFType (M := M) :=
      Sum.elim (Sum.elim x b)
        (Sum.elim (Sum.elim y z) (Sum.elim (fun ij => D ij.1 ij.2) (fun _ => e)))
    (derivResidualTerm i).realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ fun t => (w t).val) =
      ((z - y - Matrix.toLin' D (b - x)) i).val := by
  intro w
  dsimp only [derivResidualTerm]
  rw [LHom.realize_onTerm]
  change (RingSyntax.ofRingTerm _).realize (M := M) (fun t => (w t).val) = _
  rw [RingSyntax.realizes, FirstOrder.Ring.realize_termOfFreeCommRing]
  simp only [map_sub, map_sum, map_mul, FreeCommRing.lift_of]
  change (z i - y i - ∑ l : Fin k, D i l * (b l - x l)).val = _
  congr 1
  simp only [Pi.sub_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_sub,
    Finset.sum_sub_distrib]

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing in
private theorem realize_derivScaleTerm {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (x b y z : Fin k → VFType (M := M))
    (D : Matrix (Fin k) (Fin k) (VFType (M := M))) (e : VFType (M := M)) (j : Fin k) :
    let w : DerivArithVars k → VFType (M := M) :=
      Sum.elim (Sum.elim x b)
        (Sum.elim (Sum.elim y z) (Sum.elim (fun ij => D ij.1 ij.2) (fun _ => e)))
    (derivScaleTerm j).realize (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ fun t => (w t).val) =
      (e * (b j - x j)).val := by
  intro w
  dsimp only [derivScaleTerm]
  rw [LHom.realize_onTerm]
  change (RingSyntax.ofRingTerm _).realize (M := M) (fun t => (w t).val) = _
  rw [RingSyntax.realizes, FirstOrder.Ring.realize_termOfFreeCommRing]
  simp only [map_sub, map_mul, FreeCommRing.lift_of]
  rfl

private theorem mem_vfBall_iff_vfTupleValue {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hk : 0 < k) (a x : Fin k → VFType (M := M)) (δ : Values.Gamma (M := M)) :
    x ∈ vfBall a δ ↔ δ.val < SpecialTransformations.Section8.vfTupleValue (x - a) := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := SpecialTransformations.Section8.vfTupleValue_eq_component (x - a) hk
    rw [hj]
    exact h j
  · exact fun h j => h.trans_le (SpecialTransformations.Section8.vfTupleValue_le_component (x - a) j)

/-- In any model `M ⊨ Axioms.ACVF` with `0 < k`, if `G(a, ·, ·)` defines the graph of `F : D₁ → D₂`
on sorted mixed points, then `mixedDerivativeFormula G` holds at `(a, pt, F pt, D)` iff
`HasMixedVFDerivativeAt F pt (Matrix.toLin' D)`. -/
theorem holds_mixedDerivativeFormula_iff
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hk : 0 < k) {ϖ : M} {a : Params (p + 1) q → M}
    {D₁ : Set (DiamondIntegral.Section2.Mixed M k m₁)}
    {D₂ : Set (DiamondIntegral.Section2.Mixed M k m₂)}
    (F : D₁ → D₂)
    {G : LRVpt.Formula ((Params (p + 1) q ⊕ (Fin k ⊕ Fin m₁)) ⊕ (Fin k ⊕ Fin m₂))}
    (hG : ∀ (x : DiamondIntegral.Section2.Mixed M k m₁)
        (y : DiamondIntegral.Section2.Mixed M k m₂),
      Holds ϖ G (Sum.elim (Sum.elim a (mixedValues x)) (mixedValues y)) ↔
        ∃ hx : x ∈ D₁, (F ⟨x, hx⟩).val = y)
    (pt : D₁) (D : Matrix (Fin k) (Fin k) (VFType (M := M))) :
    Holds ϖ (mixedDerivativeFormula G)
      (Sum.elim (Sum.elim (Sum.elim a (mixedValues pt.val)) (mixedValues (F pt).val))
        (fun ij => (D ij.1 ij.2).val)) ↔
      HasMixedVFDerivativeAt F pt (Matrix.toLin' D) := by
  classical
  let base : DerivBaseVars p q k m₁ m₂ → M :=
    Sum.elim (Sum.elim (Sum.elim a (mixedValues pt.val)) (mixedValues (F pt).val))
      (fun ij => (D ij.1 ij.2).val)
  let inBall : LRVpt.Formula (((DerivBaseVars p q k m₁ m₂ ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin k) :=
    vfSorts Sum.inr ⊓
      Formula.iInf fun i : Fin k =>
        ∼ (PtTerm.le
          (PtTerm.rv (PtTerm.vfSub
            (.var (.inr i))
            (.var (.inl (.inl (.inl (.inl (.inl (.inr (.inl i))))))))))
          (PtTerm.rv (.var (.inl (.inr 0)))))
  let samePt : LRVpt.Formula (DerivInnerVars p q k m₁ m₂) :=
    Formula.iInf fun j : Fin k =>
      (Term.var (.inl (.inr j))).equal (Term.var (derivAtBase (.inl (.inl (.inr (.inl j))))))
  let smallRem : LRVpt.Formula (DerivInnerVars p q k m₁ m₂) :=
    Formula.iInf fun i : Fin k =>
      Formula.iSup fun j : Fin k =>
        ∼ (PtTerm.le
          (PtTerm.rv ((derivResidualTerm i).relabel derivArithMap))
          (PtTerm.rv ((derivScaleTerm j).relabel derivArithMap)))
  let bodyZ : LRVpt.Formula (DerivInnerVars p q k m₁ m₂) :=
    vfSorts Sum.inr ⊓ G.relabel derivGraphBranch ⊓ (samePt ⊔ smallRem)
  let bodyB : LRVpt.Formula ((DerivBaseVars p q k m₁ m₂ ⊕ Fin 1) ⊕ Fin 1) :=
    (inBall.imp (bodyZ.iExs (Fin k))).iAlls (Fin k)
  let bodyD : LRVpt.Formula (DerivBaseVars p q k m₁ m₂ ⊕ Fin 1) :=
    (properVFRadiusFormula (.inr 0) ⊓ bodyB).iExs (Fin 1)
  let bodyE : LRVpt.Formula (DerivBaseVars p q k m₁ m₂) :=
    ((properVFRadiusFormula (.inr 0)).imp bodyD).iAlls (Fin 1)
  let matVF : LRVpt.Formula (DerivBaseVars p q k m₁ m₂) :=
    Formula.iInf fun ij : Fin k × Fin k => PtTerm.isVF (.var (Sum.inr ij))
  have hmatVF : Holds ϖ matVF base := by
    rw [holds_iInf]
    intro ij
    exact (holds_ptIsVF _ _).mpr (D ij.1 ij.2).property
  have hInBall (eVec dVec : Fin 1 → M) (d : VFType (M := M)) (hd₀ : d ≠ 0) (hd : dVec 0 = d.val)
      (br : Fin k → M) :
      Holds ϖ inBall (Sum.elim (Sum.elim (Sum.elim base eVec) dVec) br) ↔
        ∃ b : Fin k → VFType (M := M), (∀ i, br i = (b i).val) ∧
          b ∈ vfBall pt.val.1 (GammaThresholdGeometry.vfGamma d hd₀) := by
    let vB := Sum.elim (Sum.elim (Sum.elim base eVec) dVec) br
    dsimp only [inBall]
    rw [holds_inf, holds_vfSorts, holds_iInf]
    constructor
    · rintro ⟨hvf, hball⟩
      let b : Fin k → VFType (M := M) := fun i => ⟨br i, hvf i⟩
      refine ⟨b, fun _ => rfl, fun i => ?_⟩
      have hsub : (PtTerm.vfSub (.var (.inr i))
            (.var (.inl (.inl (.inl (.inl (.inl (.inr (.inl i))))))))).realize
            (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ vB) =
          (b i - pt.val.1 i).val := by
        rw [realize_ptVfSub]
        change iVFAdd (b i).val (iVFNeg (pt.val.1 i).val) = (b i - pt.val.1 i).val
        rw [sub_eq_add_neg]
        rfl
      have hrad : (Term.var (.inl (.inr 0)) : LRVpt.Term _).realize (M := Pointed M ϖ)
            (Section2.Pointed.mk ϖ ∘ vB) = d.val := hd
      exact (holds_not_le_rv_iff _ _ vB hsub hrad).mp (hball i)
    · rintro ⟨b, hbr, hball⟩
      refine ⟨fun i => by change iVF (br i); rw [hbr i]; exact (b i).property, fun i => ?_⟩
      have hsub : (PtTerm.vfSub (.var (.inr i))
            (.var (.inl (.inl (.inl (.inl (.inl (.inr (.inl i))))))))).realize
            (M := Pointed M ϖ) (Section2.Pointed.mk ϖ ∘ vB) =
          (b i - pt.val.1 i).val := by
        rw [realize_ptVfSub]
        change iVFAdd (br i) (iVFNeg (pt.val.1 i).val) = (b i - pt.val.1 i).val
        rw [hbr i, sub_eq_add_neg]
        rfl
      have hrad : (Term.var (.inl (.inr 0)) : LRVpt.Term _).realize (M := Pointed M ϖ)
            (Section2.Pointed.mk ϖ ∘ vB) = d.val := hd
      exact (holds_not_le_rv_iff _ _ vB hsub hrad).mpr (hball i)
  have hRem (eVec dVec : Fin 1 → M) (e : VFType (M := M)) (he : eVec 0 = e.val)
      (b z : Fin k → VFType (M := M)) :
      let vZ := Sum.elim (Sum.elim (Sum.elim (Sum.elim base eVec) dVec) (fun i => (b i).val))
        (fun i => (z i).val)
      Holds ϖ (samePt ⊔ smallRem) vZ ↔
        b = pt.val.1 ∨
          Values.vfValueHom e * SpecialTransformations.Section8.vfTupleValue (b - pt.val.1) <
            SpecialTransformations.Section8.vfTupleValue
              (z - (F pt).val.1 - Matrix.toLin' D (b - pt.val.1)) := by
    intro vZ
    let err := z - (F pt).val.1 - Matrix.toLin' D (b - pt.val.1)
    let w : DerivArithVars k → VFType (M := M) :=
      Sum.elim (Sum.elim pt.val.1 b)
        (Sum.elim (Sum.elim (F pt).val.1 z) (Sum.elim (fun ij => D ij.1 ij.2) (fun _ => e)))
    have harith : vZ ∘ derivArithMap = fun t => (w t).val := by
      funext t
      rcases t with ((i | i) | ((i | i) | (ij | u)))
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · fin_cases u; exact he
    have hres (i : Fin k) :
        ((derivResidualTerm i).relabel derivArithMap).realize (M := Pointed M ϖ)
            (Section2.Pointed.mk ϖ ∘ vZ) = (err i).val := by
      rw [Term.realize_relabel]
      change (derivResidualTerm i).realize (M := Pointed M ϖ)
          (Section2.Pointed.mk ϖ ∘ (vZ ∘ derivArithMap)) = (err i).val
      rw [harith]
      exact realize_derivResidualTerm ϖ pt.val.1 b (F pt).val.1 z D e i
    have hscale (j : Fin k) :
        ((derivScaleTerm j).relabel derivArithMap).realize (M := Pointed M ϖ)
            (Section2.Pointed.mk ϖ ∘ vZ) = (e * (b j - pt.val.1 j)).val := by
      rw [Term.realize_relabel]
      change (derivScaleTerm j).realize (M := Pointed M ϖ)
          (Section2.Pointed.mk ϖ ∘ (vZ ∘ derivArithMap)) = _
      rw [harith]
      exact realize_derivScaleTerm ϖ pt.val.1 b (F pt).val.1 z D e j
    rw [holds_sup]
    refine or_congr ?_ ?_
    · rw [holds_iInf]
      change (∀ j : Fin k, (b j).val = (pt.val.1 j).val) ↔ b = pt.val.1
      exact ⟨fun h => funext fun j => Subtype.ext (h j), fun h j => by rw [h]⟩
    · rw [holds_iInf]
      have hsmall : (∀ i : Fin k, Holds ϖ (Formula.iSup fun j : Fin k =>
            ∼ (PtTerm.le
              (PtTerm.rv ((derivResidualTerm i).relabel derivArithMap))
              (PtTerm.rv ((derivScaleTerm j).relabel derivArithMap)))) vZ) ↔
          ∀ i : Fin k, ∃ j : Fin k,
            Values.vfValueHom e * Values.vfValueHom ((b - pt.val.1) j) <
              Values.vfValueHom (err i) := by
        refine forall_congr' fun i => ?_
        rw [holds_iSup]
        refine exists_congr fun j => ?_
        rw [holds_not_le_rv_iff _ _ vZ (hres i) (hscale j), map_mul]
        rfl
      rw [hsmall]
      constructor
      · intro h
        obtain ⟨i, hi⟩ := SpecialTransformations.Section8.vfTupleValue_eq_component err hk
        obtain ⟨j, hj⟩ := h i
        rw [hi]
        exact (mul_le_mul' le_rfl
          (SpecialTransformations.Section8.vfTupleValue_le_component (b - pt.val.1) j)).trans_lt hj
      · intro h i
        obtain ⟨j, hj⟩ := SpecialTransformations.Section8.vfTupleValue_eq_component (b - pt.val.1) hk
        exact ⟨j, hj ▸ h.trans_le
          (SpecialTransformations.Section8.vfTupleValue_le_component err i)⟩
  have hBodyB (eVec dVec : Fin 1 → M) (e d : VFType (M := M)) (he : eVec 0 = e.val)
      (hd₀ : d ≠ 0) (hd : dVec 0 = d.val) :
      Holds ϖ bodyB (Sum.elim (Sum.elim base eVec) dVec) ↔
        ∀ b : Fin k → VFType (M := M),
          b ∈ vfBall pt.val.1 (GammaThresholdGeometry.vfGamma d hd₀) →
            ∃ hb : (b, pt.val.2) ∈ D₁,
              let q : D₁ := ⟨(b, pt.val.2), hb⟩
              (F q).val.2 = (F pt).val.2 ∧
                (b = pt.val.1 ∨
                  Values.vfValueHom e * SpecialTransformations.Section8.vfTupleValue (b - pt.val.1) <
                    SpecialTransformations.Section8.vfTupleValue
                      ((F q).val.1 - (F pt).val.1 - Matrix.toLin' D (b - pt.val.1))) := by
    let vD := Sum.elim (Sum.elim base eVec) dVec
    have hbranch (b z : Fin k → VFType (M := M)) :
        Sum.elim (Sum.elim vD (fun i => (b i).val)) (fun i => (z i).val) ∘ derivGraphBranch =
          Sum.elim (Sum.elim a (mixedValues (b, pt.val.2))) (mixedValues (z, (F pt).val.2)) := by
      funext idx
      rcases idx with (idx | (i | j)) | (i | j) <;> rfl
    dsimp only [bodyB]
    simp only [holds_iAlls, holds_imp, holds_iExs]
    constructor
    · intro h b hb
      obtain ⟨zr, hbodyZ⟩ := h (fun i => (b i).val)
        ((hInBall eVec dVec d hd₀ hd (fun i => (b i).val)).mpr ⟨b, fun _ => rfl, hb⟩)
      dsimp only [bodyZ] at hbodyZ
      rw [holds_inf, holds_inf, holds_vfSorts, holds_relabel] at hbodyZ
      obtain ⟨⟨hvf, hgraph⟩, hrem⟩ := hbodyZ
      let z : Fin k → VFType (M := M) := fun i => ⟨zr i, hvf i⟩
      have hzr : zr = fun i => (z i).val := rfl
      rw [hzr, hbranch b z, hG] at hgraph
      obtain ⟨hb', hFq⟩ := hgraph
      refine ⟨hb', by rw [hFq], ?_⟩
      have hval1 : (F ⟨(b, pt.val.2), hb'⟩).val.1 = z := by rw [hFq]
      rw [hval1]
      exact (hRem eVec dVec e he b z).mp (hzr ▸ hrem)
    · intro h br hbr
      obtain ⟨b, hbrEq, hb⟩ := (hInBall eVec dVec d hd₀ hd br).mp hbr
      have hbrFun : br = fun i => (b i).val := funext hbrEq
      rw [hbrFun]
      obtain ⟨hb', hlabel, hrem⟩ := h b hb
      let q : D₁ := ⟨(b, pt.val.2), hb'⟩
      let z : Fin k → VFType (M := M) := (F q).val.1
      refine ⟨fun i => (z i).val, ?_⟩
      dsimp only [bodyZ]
      rw [holds_inf, holds_inf, holds_vfSorts, holds_relabel]
      refine ⟨⟨fun i => (z i).property, ?_⟩, (hRem eVec dVec e he b z).mpr hrem⟩
      rw [hbranch b z, hG]
      exact ⟨hb', Prod.ext rfl hlabel⟩
  change Holds ϖ (matVF ⊓ bodyE) base ↔ _
  rw [holds_inf, and_iff_right hmatVF]
  dsimp only [bodyE, bodyD]
  simp only [holds_iAlls, holds_imp, holds_iExs, holds_inf]
  constructor
  · intro h
    have htest (ε : Values.Gamma (M := M)) :
        ∃ δ : Values.Gamma (M := M), ∀ b ∈ vfBall pt.val.1 δ,
          ∃ hb : (b, pt.val.2) ∈ D₁,
            let q : D₁ := ⟨(b, pt.val.2), hb⟩
            (F q).val.2 = (F pt).val.2 ∧
              (b = pt.val.1 ∨
                ε.val * SpecialTransformations.Section8.vfTupleValue (b - pt.val.1) <
                  SpecialTransformations.Section8.vfTupleValue
                    ((F q).val.1 - (F pt).val.1 - Matrix.toLin' D (b - pt.val.1))) := by
      obtain ⟨e, he₀, hve⟩ := SpecialTransformations.Section8.gamma_has_vf_representative ε
      obtain ⟨dVec, hdProp, hB⟩ := h (fun _ => e.val)
        ((holds_properVFRadiusFormula _ _).mpr ⟨e, he₀, rfl⟩)
      obtain ⟨d, hd₀, hdEq⟩ := (holds_properVFRadiusFormula _ _).mp hdProp
      refine ⟨GammaThresholdGeometry.vfGamma d hd₀, fun b hb => ?_⟩
      have hres := (hBodyB (fun _ => e.val) dVec e d rfl hd₀ hdEq).mp hB b hb
      simpa only [hve] using hres
    let chart (b : Fin k → VFType (M := M)) : Fin k → VFType (M := M) :=
      if hb : (b, pt.val.2) ∈ D₁ then (F ⟨(b, pt.val.2), hb⟩).val.1 else 0
    obtain ⟨δ₀, hδ₀⟩ := htest 1
    have hChart : IsVFChartAt F pt chart := by
      refine ⟨δ₀, fun b hb => ?_⟩
      obtain ⟨hD₁, hlabel, _⟩ := hδ₀ b hb
      have hchart : chart b = (F ⟨(b, pt.val.2), hD₁⟩).val.1 := by simp [chart, hD₁]
      exact ⟨hD₁, Prod.ext hchart.symm hlabel⟩
    refine ⟨chart, hChart, fun ε => ?_⟩
    obtain ⟨r, hr⟩ := htest ε
    refine ⟨r, fun x hx hclose => ?_⟩
    have hdx : (pt.val.1 + x) - pt.val.1 = x := add_sub_cancel_left pt.val.1 x
    have hb : pt.val.1 + x ∈ vfBall pt.val.1 r :=
      (mem_vfBall_iff_vfTupleValue hk pt.val.1 (pt.val.1 + x) r).mpr (by rwa [hdx])
    obtain ⟨hD₁, _, hrem⟩ := hr (pt.val.1 + x) hb
    have hlt := hrem.resolve_left (fun heq => hx (by rw [← hdx, heq, sub_self]))
    rw [hdx] at hlt
    have hchart : chart (pt.val.1 + x) = (F ⟨(pt.val.1 + x, pt.val.2), hD₁⟩).val.1 := by
      simp [chart, hD₁]
    rw [hchart, hChart.center]
    exact hlt
  · rintro ⟨chart, hChart, hder⟩ eVec heProp
    have hcenter : chart pt.val.1 = (F pt).val.1 := hChart.center
    obtain ⟨ρ, hρ⟩ := hChart
    obtain ⟨e, he₀, heEq⟩ := (holds_properVFRadiusFormula _ _).mp heProp
    obtain ⟨δ, hδ⟩ := hder (GammaThresholdGeometry.vfGamma e he₀)
    obtain ⟨d, hd₀, hvd⟩ := SpecialTransformations.Section8.gamma_has_vf_representative (max ρ δ)
    refine ⟨fun _ => d.val, (holds_properVFRadiusFormula _ _).mpr ⟨d, hd₀, rfl⟩, ?_⟩
    refine (hBodyB eVec (fun _ => d.val) e d heEq hd₀ rfl).mpr fun b hb => ?_
    have hgamma : GammaThresholdGeometry.vfGamma d hd₀ = max ρ δ := Subtype.ext hvd
    have hball : b ∈ vfBall pt.val.1 (max ρ δ) := hgamma ▸ hb
    obtain ⟨hD₁, heq⟩ := hρ b (vfBall_anti (le_max_left _ _) hball)
    have hlabel : (F ⟨(b, pt.val.2), hD₁⟩).val.2 = (F pt).val.2 := by rw [heq]
    refine ⟨hD₁, hlabel, ?_⟩
    by_cases hba : b = pt.val.1
    · exact Or.inl hba
    · right
      have hlt := hδ (b - pt.val.1) (sub_ne_zero.mpr hba)
        ((show δ.val ≤ (max ρ δ).val from le_max_right _ _).trans_lt
          ((mem_vfBall_iff_vfTupleValue hk pt.val.1 b (max ρ δ)).mp hball))
      have hadd : pt.val.1 + (b - pt.val.1) = b := add_sub_cancel pt.val.1 b
      have hVF : (F ⟨(b, pt.val.2), hD₁⟩).val.1 = chart b := by rw [heq]
      rwa [hadd, hcenter, ← hVF] at hlt

end SpecializingHK.PaperI.Section6
