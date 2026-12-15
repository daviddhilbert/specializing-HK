import SpecializingHK.PaperIII.Section3.FamilyKCCLaws
import SpecializingHK.PaperIII.Section3.ClosureAuxConv

/-!
# Paper III, Proposition 3.5 for definable families: the outputs are definable families

The operations of Proposition 3.5 take definable families to definable families, so the family laws of `FamilyKCC` and
`FamilyKCCLaws` apply with no hypothesis on the outputs:

* `KRCFamily.exists_fnOmega_mul`: the products `Φ_c * Ψ_c` in `fn^b(Ω)`;
* `KCCFamily.exists_toKCC`: the images in `KCC` of a definable family of elements of `KRC`;
* `KCCFamily.exists_exp`: `exp(a(c))` for `a(c)` given by a quantifier-free graph;
* `KCCFamily.exists_integral`: `∫ f_c ∈ KCC`.

An element of `KRC` (resp. `KCC`) over `𝕊_ϖ⟨c⟩` is given by a family of representatives of functions on `VF⁰` with that
integral.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section3 DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open private holds_and from SpecializingHK.PaperI.Section4.Transfer

section ExpGraphAux

private def nuRelabel {p : ℕ} {α : Type} (cVar : Fin p → α) :
    Fin (p + 1) ⊕ Fin 0 → α ⊕ (Fin 1 ⊕ Fin 0) :=
  Sum.elim (Fin.lastCases (Sum.inr (Sum.inl 0)) (fun j => Sum.inl (cVar j))) Fin.elim0

private def qeSubstGraph {p : ℕ} {α α' : Type}
    (ν : LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (cVar : Fin p → α) (swap : α' → α ⊕ (Fin 1 ⊕ Fin 0))
    (φ : LRVpt.Formula α') : LRVpt.Formula α :=
  ClosureAux.qeLRVpt (exT (ν.relabel (nuRelabel cVar) ⊓ φ.relabel swap))

private theorem qeSubstGraph_isQF {p : ℕ} {α α' : Type}
    (ν : LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (cVar : Fin p → α) (swap : α' → α ⊕ (Fin 1 ⊕ Fin 0))
    (φ : LRVpt.Formula α') :
    (qeSubstGraph ν cVar swap φ).IsQF :=
  ClosureAux.qeLRVpt_isQF _

private theorem holds_qeSubstGraph {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    {p : ℕ} {α α' : Type}
    (ν : LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (cVar : Fin p → α) (swap : α' → α ⊕ (Fin 1 ⊕ Fin 0))
    (φ : LRVpt.Formula α') (g : α → M) (c : Fin p → VF M) (z₀ : VF M)
    (hg : ∀ j : Fin p, g (cVar j) = (c j).val)
    (hν : ∀ z : VF M, Holds ϖ ν (vfAssign (Fin.snoc c z)) ↔ z = z₀) :
    Holds ϖ (qeSubstGraph ν cVar swap φ) g ↔
      Holds ϖ φ (Sum.elim g (vfAssign ![z₀]) ∘ swap) := by
  unfold qeSubstGraph
  rw [ClosureAux.holds_qeLRVpt hc ϖ, holds_exT]
  have hnu_comp (z : VF M) :
      Sum.elim g (vfAssign ![z]) ∘ nuRelabel cVar = vfAssign (Fin.snoc c z) := by
    funext u
    rcases u with i | j
    · refine Fin.lastCases ?_ ?_ i
      · simp [nuRelabel, vfAssign, Fin.snoc_last]
      · intro j
        simp [nuRelabel, vfAssign, Fin.snoc_castSucc, hg j]
    · exact j.elim0
  constructor
  · rintro ⟨x, hx, hbody⟩
    obtain ⟨hνx, hφx⟩ := (holds_and _ _ _).mp hbody
    let z : VF M := ⟨x (Sum.inl 0), hx.1 0⟩
    have hx_eq : x = vfAssign ![z] := by
      funext u
      rcases u with i | j
      · rw [Subsingleton.elim i 0]; rfl
      · exact j.elim0
    rw [hx_eq] at hνx hφx
    rw [AffineAux.holds_relabel, hnu_comp z] at hνx
    have hz : z = z₀ := (hν z).mp hνx
    rw [hz] at hφx
    rwa [AffineAux.holds_relabel] at hφx
  · intro hφ
    have hsort : IsSorted (vfAssign ![z₀]) :=
      ⟨fun i => (![z₀] i).property, fun j => j.elim0⟩
    refine ⟨vfAssign ![z₀], hsort, (holds_and _ _ _).mpr ⟨?_, ?_⟩⟩
    · rw [AffineAux.holds_relabel, hnu_comp z₀]
      exact (hν z₀).mpr rfl
    · rwa [AffineAux.holds_relabel]

private def domSwapGraph (p K m : ℕ) :
    (Fin (p + 1) ⊕ Fin 0) ⊕ (Fin K ⊕ Fin m) →
      ((Fin p ⊕ Fin 0) ⊕ (Fin K ⊕ Fin m)) ⊕ (Fin 1 ⊕ Fin 0) :=
  Sum.elim (nuRelabel (fun j => Sum.inl (Sum.inl j))) (fun u => Sum.inl (Sum.inr u))

private def formGraphSwap (p K m : ℕ) :
    ((Fin (p + 1) ⊕ Fin 0) ⊕ (Fin K ⊕ Fin m)) ⊕ Fin 1 →
      (((Fin p ⊕ Fin 0) ⊕ (Fin K ⊕ Fin m)) ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 0) :=
  Sum.elim
    (Sum.elim (nuRelabel (fun j => Sum.inl (Sum.inl (Sum.inl j))))
      (fun u => Sum.inl (Sum.inl (Sum.inr u))))
    (fun u => Sum.inl (Sum.inr u))

private def substGraphCode {p K : ℕ} (ν : LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (code : VFCode (p + 1) 0 K) : VFCode p 0 K where
  m := code.m
  dom := qeSubstGraph ν (fun j => Sum.inl (Sum.inl j)) (domSwapGraph p K code.m) code.dom
  form :=
    { r := code.form.r
      pres := fun j =>
        { n := (code.form.pres j).n
          pos := (code.form.pres j).pos
          graph := qeSubstGraph ν (fun j => Sum.inl (Sum.inl (Sum.inl j)))
            (formGraphSwap p K code.m) (code.form.pres j).graph } }

private theorem substGraphCode_isQF {p K : ℕ} (ν : LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (code : VFCode (p + 1) 0 K) :
    (substGraphCode ν code).IsQF :=
  ⟨qeSubstGraph_isQF _ _ _ _, fun _ => qeSubstGraph_isQF _ _ _ _⟩

private theorem substGraphCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (C : GammaGroundContext M) {p K : ℕ}
    (ν : LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)) (code : VFCode (p + 1) 0 K)
    (c : Fin p → VF M) (z₀ : VF M)
    (hν : ∀ z : VF M, Holds ϖ ν (vfAssign (Fin.snoc c z)) ↔ z = z₀)
    {W : GammaGroundMeasuredVFData hc C.base K}
    (hreal : code.RealizesIn hc C.base ϖ (vfAssign (Fin.snoc c z₀)) W) :
    (substGraphCode ν code).RealizesIn hc C.base ϖ (vfAssign c) W := by
  refine ⟨hreal.arity, fun x t => ?_, fun w => ?_⟩
  · refine (hreal.dom x t).trans ?_
    have hcomp : Sum.elim (Sum.elim (vfAssign c)
          (Sum.elim (fun i => (x i).val) (fun j => (t j).val))) (vfAssign ![z₀]) ∘
          domSwapGraph p K code.m =
        Sum.elim (vfAssign (Fin.snoc c z₀))
          (Sum.elim (fun i => (x i).val) (fun j => (t j).val)) := by
      funext u
      rcases u with (i | j) | v
      · refine Fin.lastCases ?_ ?_ i
        · simp [domSwapGraph, nuRelabel, vfAssign, Fin.snoc_last]
        · intro k
          simp [domSwapGraph, nuRelabel, vfAssign, Fin.snoc_castSucc]
      · exact j.elim0
      · rfl
    exact ((holds_qeSubstGraph hc ϖ ν (fun j => Sum.inl (Sum.inl j)) (domSwapGraph p K code.m)
      code.dom _ c z₀ (fun _ => rfl) hν).trans
      (iff_of_eq (congrArg (Holds ϖ code.dom) hcomp))).symm
  · obtain ⟨γ, hγ, hw⟩ := hreal.form w
    refine ⟨γ, fun j => ?_, hw⟩
    obtain ⟨u, hu, hγj⟩ := hγ j
    refine ⟨u, fun t' ht' => ?_, hγj⟩
    have hcomp : Sum.elim (Sum.elim (Sum.elim (vfAssign c)
          (Sum.elim (fun i => (w.val.1 i).val)
            (fun l => (w.val.2 (Fin.cast hreal.arity.symm l)).val))) (fun _ : Fin 1 => t'))
          (vfAssign ![z₀]) ∘ formGraphSwap p K code.m =
        Sum.elim (Sum.elim (vfAssign (Fin.snoc c z₀))
          (Sum.elim (fun i => (w.val.1 i).val)
            (fun l => (w.val.2 (Fin.cast hreal.arity.symm l)).val))) (fun _ : Fin 1 => t') := by
      funext v
      rcases v with ((i | k) | v) | v
      · refine Fin.lastCases ?_ ?_ i
        · simp [formGraphSwap, nuRelabel, vfAssign, Fin.snoc_last]
        · intro l
          simp [formGraphSwap, nuRelabel, vfAssign, Fin.snoc_castSucc]
      · exact k.elim0
      · rfl
      · rfl
    exact (holds_qeSubstGraph hc ϖ ν (fun j => Sum.inl (Sum.inl (Sum.inl j)))
      (formGraphSwap p K code.m) (code.form.pres j).graph _ c z₀ (fun _ => rfl) hν).trans
      ((iff_of_eq (congrArg (Holds ϖ (code.form.pres j).graph) hcomp)).trans (hu t' ht'))

private def expGraphFamily {p : ℕ} (ν : LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)) : KCCFamily p 0 where
  r := 1
  k := fun _ => 0
  ε := fun _ => 1
  hε := fun _ => Or.inl rfl
  code := fun _ => substGraphCode ν (FamilyKCCLawsAux.ecCode p)
  qf := fun _ => substGraphCode_isQF ν (FamilyKCCLawsAux.ecCode p)

end ExpGraphAux

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

include hU hS in
/-- **Products in `fn^b(Ω)` of definable families are definable families.** -/
theorem KRCFamily.exists_fnOmega_mul {p : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (Φ Ψ : (c : Fin p → VF M) → FnOmega (settingAt hc S c)) (H G : KRCFamily p 1)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (Φ c).1)
    (hG : ∀ c, Holds ϖ γ (vfAssign c) → G.RepresentsAt hc ϖ c (settingAt hc S c) (Ψ c).1) :
    ∃ Hm : KRCFamily p 1, ∀ c, Holds ϖ γ (vfAssign c) →
      Hm.RepresentsAt hc ϖ c (settingAt hc S c) (Φ c * Ψ c).1 :=
  (fun _ _ _ => ⟨FamilyKCCLawsAux.kcc0ToKRC
      (FamilyKCCAux.qMulFamily (FamilyKCCLawsAux.krcToKCC0 G) (FamilyKCCLawsAux.krcToKCC0 H)),
    fun c hcγ => FamilyKCCLawsAux.qMulFamily_krc_representsAt hc ϖ S c (Φ c) (Ψ c) H G
      (hH c hcγ) (hG c hcγ)⟩) (inferInstance : CharZero (VF M)) hU hS

include hU hS in
/-- **The images in `KCC` of a definable family of elements of `KRC`** form a definable family. -/
theorem KCCFamily.exists_toKCC {p : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (x : (c : Fin p → VF M) → KR (settingAt hc S c)) (g : (c : Fin p → VF M) → (settingAt hc S c).Fun 0)
    (H : KRCFamily p 0)
    (hg : ∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.integral (settingAt hc S c) (g c) = x c)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (g c)) :
    ∃ (h : (c : Fin p → VF M) → IFn (settingAt hc S c) 0) (F : KCCFamily p 0), ∀ c, Holds ϖ γ (vfAssign c) →
      integralIFn (settingAt hc S c) 0 (h c) = toKCC (settingAt hc S c) (x c) ∧
        F.RepresentsAt hc ϖ c (settingAt hc S c) (h c) := by
  exact (fun _ _ => by
    let h (c : Fin p → VF M) : IFn (settingAt hc S c) 0 :=
      Submodule.Quotient.mk
        (⟨x c • mmFun (settingAt hc S c),
          FamilyKCCLawsAux.firstInv_of_inv (Inv.smul (x c) mmFun_inv)⟩ : IRep (settingAt hc S c) 0)
    refine ⟨h, FamilyKCCLawsAux.mmProdFamily H, fun c hcγ => ?_⟩
    have hh : integralIFn (settingAt hc S c) 0 (h c) = toKCC (settingAt hc S c) (x c) := by
      change integralIFn (settingAt hc S c) 0 (Submodule.Quotient.mk _) = _
      rw [integralIFn_mk]
      change Ideal.Quotient.mk (fnVOIdeal (settingAt hc S c))
          ⟨leb (n := 0) (x c • mmFun (settingAt hc S c)), _⟩ =
        Ideal.Quotient.mk (fnVOIdeal (settingAt hc S c)) ⟨x c • mmFun (settingAt hc S c), _⟩
      congr 1
      exact Subtype.ext (pint_zero (S := settingAt hc S c) (x c • mmFun (settingAt hc S c)))
    exact ⟨hh, FamilyKCCLawsAux.mmProdFamily_representsAt hc ϖ S (hg c hcγ) hh (hH c hcγ)⟩) hU hS

include hU hS in
/-- **`exp(a(c))` is a definable family** of elements of `KCC`, for `a(c) ∈ VF(𝕊_ϖ⟨c⟩)` given by a
quantifier-free graph `ν`. -/
theorem KCCFamily.exists_exp {p : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (a : (c : Fin p → VF M) → VF M) (ha : ∀ c, (a c).val ∈ ((settingAt hc S c).C.base : Set M))
    (ν : LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)) (hνq : ν.IsQF)
    (hν : ∀ c, Holds ϖ γ (vfAssign c) → ∀ z : VF M, Holds ϖ ν (vfAssign (Fin.snoc c z)) ↔ z = a c) :
    ∃ (h : (c : Fin p → VF M) → IFn (settingAt hc S c) 0) (F : KCCFamily p 0), ∀ c, Holds ϖ γ (vfAssign c) →
      integralIFn (settingAt hc S c) 0 (h c) = kccExp (settingAt hc S c) (a c) (ha c) ∧
        F.RepresentsAt hc ϖ c (settingAt hc S c) (h c) := by
  exact (fun _ _ _ _ => by
    let h (c : Fin p → VF M) : IFn (settingAt hc S c) 0 :=
      Submodule.Quotient.mk
        (⟨ecFun (settingAt hc S c) (a c) (ha c),
          FamilyKCCLawsAux.firstInv_of_inv (ecFun_inv (a c) (ha c))⟩ : IRep (settingAt hc S c) 0)
    refine ⟨h, expGraphFamily ν, fun c hcγ => ⟨?_, ?_⟩⟩
    · change integralIFn (settingAt hc S c) 0 (Submodule.Quotient.mk _) = _
      rw [integralIFn_mk, kccExp]
      exact congrArg (Ideal.Quotient.mk (fnVOIdeal (settingAt hc S c)))
        (Subtype.ext (pint_zero (S := settingAt hc S c) (ecFun (settingAt hc S c) (a c) (ha c))))
    · let Tc := settingAt hc S c
      let τ := Tc.translation (cst (a c)) (fun _ => ha c)
      let X : (i : Fin 1) → DiamondCategory.VFObject (Tc.C.base : Set M) ((1 + 0) + 0) :=
        fun _ => τ.push 0 (Bounded.maxObj hc (Tc.C.base : Set M))
      refine ⟨X, ⟨ecFun Tc (a c) (ha c),
        FamilyKCCLawsAux.firstInv_of_inv (ecFun_inv (a c) (ha c))⟩, rfl, ?_, ?_⟩
      · change ecFun Tc (a c) (ha c) =
          Quotient.mk _ (signedRep (r := 1) (n := 1) (fun _ => 0) (fun _ => 1) X)
        have hmm : (Quotient.mk _ (signedRep (r := 1) (n := 1) (fun _ => 0) (fun _ => 1)
            (fun _ => Bounded.maxObj hc (Tc.C.base : Set M))) : Tc.Fun 1) = mmFun Tc := rfl
        rw [ecFun, ← hmm]
        change (Quotient.mk _ (Bounded.Rep.push τ (signedRep (r := 1) (n := 1) (fun _ => 0) (fun _ => 1)
            (fun _ => Bounded.maxObj hc (Tc.C.base : Set M)))) : Tc.Fun 1) = _
        rw [SchwartzFamiliesAux.push_signedRep]
      · intro i C hC
        let b : Fin (p + 1) → VF M := Fin.snoc c (a c)
        have hlast : b (Fin.last p) = a c := by simp [b]
        have hb : (b (Fin.last p)).val ∈ (Tc.C.base : Set M) := hlast ▸ ha c
        have hreal_ec := FamilyKCCLawsAux.ecCode_realizesIn hc ϖ S Tc b hb C hC
        have hpush_eq : ∀ (z : VF M) (hz : z.val ∈ (Tc.C.base : Set M)), z = a c →
            (Tc.translation (cst z) (fun _ => hz)).push 0 (Bounded.maxObj hc (Tc.C.base : Set M)) = X i := by
          rintro _ hz rfl; rfl
        rw [hpush_eq (b (Fin.last p)) hb hlast] at hreal_ec
        exact substGraphCode_realizesIn hc ϖ C ν (FamilyKCCLawsAux.ecCode p) c (a c) (hν c hcγ) hreal_ec)
    hU hS hγ hνq

include hU hS in
/-- **The integrals of a definable family in `fn(VFⁿ, KCC)` form a definable family** of elements of `KCC`. -/
theorem KCCFamily.exists_integral {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (f : (c : Fin p → VF M) → IFn (settingAt hc S c) n) (H : KCCFamily p n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c)) :
    ∃ (g : (c : Fin p → VF M) → IFn (settingAt hc S c) 0) (G : KCCFamily p 0), ∀ c, Holds ϖ γ (vfAssign c) →
      integralIFn (settingAt hc S c) 0 (g c) = integralIFn (settingAt hc S c) n (f c) ∧
        G.RepresentsAt hc ϖ c (settingAt hc S c) (g c) := by
  exact (fun _ _ _ => by
    let rep (c : Fin p → VF M) : IRep (settingAt hc S c) n :=
      Classical.choose (Submodule.Quotient.mk_surjective (irepO (settingAt hc S c) n) (f c))
    have hrep (c : Fin p → VF M) : Submodule.Quotient.mk (rep c) = f c :=
      Classical.choose_spec (Submodule.Quotient.mk_surjective (irepO (settingAt hc S c) n) (f c))
    let g (c : Fin p → VF M) : IFn (settingAt hc S c) 0 :=
      Submodule.Quotient.mk
        (⟨leb (rep c).1, FamilyKCCLawsAux.firstInv_of_inv (leb_inv (rep c).2)⟩ : IRep (settingAt hc S c) 0)
    refine ⟨g, FamilyKCCLawsAux.lebFamily H, fun c hcγ => ?_⟩
    have hg : integralIFn (settingAt hc S c) 0 (g c) = integralIFn (settingAt hc S c) n (f c) := by
      rw [← hrep c]
      change integralIFn (settingAt hc S c) 0 (Submodule.Quotient.mk _) =
        integralIFn (settingAt hc S c) n (Submodule.Quotient.mk (rep c))
      rw [integralIFn_mk, integralIFn_mk]
      congr 1
      exact Subtype.ext (pint_zero (S := settingAt hc S c) (leb (rep c).1))
    exact ⟨hg, FamilyKCCLawsAux.lebFamily_representsAt hc ϖ hg (hH c hcγ)⟩)
      (inferInstance : CharZero (VF M)) hU hS

end Pointed

end SpecializingHK.PaperIII.Section3
