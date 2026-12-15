import SpecializingHK.PaperIII.Section3.Bridge

/-!
# The bridge lemma for definable families given by codes

The form of the bridge lemma (Proposition 3.3) in one saturated model `M` for families of objects that are given
by quantifier-free codes with parameters `b ∈ VF^p`: for each `b ∈ β(M)` the codes at `b` define objects `D_i(b)` of
`μVF^⋄[k_i]` over `𝕊_ϖ⟨b⟩` (over every ground containing `𝕊_ϖ ∪ {b}`), with `∑_i ε_i [D_i(b)] √u^{-k_i} = 0` in
`KRC_{𝕊_ϖ⟨b⟩}`. Such a family need not be one object over `𝕊_ϖ` (it need not be bounded as `b` varies), as for the
uniform families of §3.4. `bridge_fixed` is the case of fibres of objects over `𝕊_ϖ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

open private isHenselian_range_of_hen00 from SpecializingHK.PaperIII.Section3.Bridge
open private holds_qf_embedding from SpecializingHK.PaperIII.Section3.Bridge

section Fixed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

include hU hS in
/-- **The bridge lemma for code families in one saturated model.** -/
theorem bridge_fixed_codes {p r : ℕ} (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (A : (i : Fin r) → VFCode p 0 (k i)) (hA : ∀ i, (A i).IsQF)
    (D : (b : Fin p → VF M) → (i : Fin r) →
      DiamondCategory.VFObject (Bounded.adjoinPt (S.base : Set M) b) (k i))
    (hD : ∀ b : Fin p → VF M, Holds ϖ β (vfAssign b) → ∀ (i : Fin r)
      (C : DiamondIntegral.Section3.GammaGroundContext M)
      (hC : Bounded.adjoinPt (S.base : Set M) b ⊆ (C.real : Set M)),
      (A i).RealizesIn hc C.base ϖ (vfAssign b) (Corollary727.forgetMVF C hc (Bounded.extObj hC (D b i))))
    (hrel : ∀ b : Fin p → VF M, Holds ϖ β (vfAssign b) →
      ∑ i, (ε i : KRC hc (Bounded.adjoinPt (S.base : Set M) b)) *
        Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D b i)) = 0) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ b : Fin p → L.carrier,
      L.HoldsAt β b Fin.elim0 → BridgeIdentity k ε A L b Fin.elim0 := by
  obtain ⟨N, hN⟩ := certified_eventually (BridgeIdentity k ε A) β
    (fun K _ ϖK hK _ s hs hβs => by
      obtain ⟨K₀, _, ϖ₀, eK, s₀, hcnt, hK₀, _, heKs, heKform⟩ :=
        exists_countable_elementary ϖK hK s
      have : Countable K₀ := hcnt
      have hβ₀ : Holds ϖ₀ β s₀ := (heKform β s₀).mpr (heKs.symm ▸ hβs)
      have hs₀ : IsSorted s₀ := by
        refine ⟨fun i => ?_, fun j => j.elim0⟩
        have h1 : Holds ϖ₀ (PtTerm.isVF (Term.var ())) (fun _ : Unit => s₀ (Sum.inl i)) ↔
            iVF (s₀ (Sum.inl i)) :=
          Formula.realize_rel₁ (L := LRVpt) (M := Pointed K₀ ϖ₀)
            (R := Sum.inl Rel.memVF) (t := Term.var ()) (v := fun _ : Unit => s₀ (Sum.inl i))
        have h2 : Holds ϖK (PtTerm.isVF (Term.var ())) (eK ∘ fun _ : Unit => s₀ (Sum.inl i)) ↔
            iVF (eK (s₀ (Sum.inl i))) :=
          Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖK)
            (R := Sum.inl Rel.memVF) (t := Term.var ())
            (v := eK ∘ fun _ : Unit => s₀ (Sum.inl i))
        have hi : iVF (eK (s₀ (Sum.inl i))) := by
          simpa only [← heKs, Function.comp_apply] using hs.1 i
        exact h1.mp ((heKform (PtTerm.isVF (Term.var ())) _).mpr (h2.mpr hi))
      obtain ⟨f, hfϖ⟩ := exists_embedding_ambient ϖ hU S.uncountable S.saturated ϖ₀ hK₀
      let N₀ : LRV.Substructure M := f.toHom.range
      have hhensN₀ : SpecializingHK.PaperI.Section3.IsHenselian N₀ :=
        isHenselian_range_of_hen00 ((modelsTheory_HEN0_iff ϖ₀).mp hK₀).1 f
      have hsmallN₀ : Cardinal.mk N₀ < S.κ := by
        have hcard : Cardinal.mk N₀ = Cardinal.mk K₀ :=
          Cardinal.mk_congr f.equivRange.toEquiv.symm
        rw [hcard]
        exact (Cardinal.mk_le_aleph0_iff.mpr hcnt).trans_lt S.uncountable
      let S₀ : PaperBase M :=
        SpecializingHK.PaperI.Section3.PaperBase.ofHenselian hc S.model00 S.κ S.uncountable
          S.saturated S.homogeneous N₀ hsmallN₀ hhensN₀
      let R₀ : HenRealization :=
        { M := M
          hc := hc
          S := S₀
          hens := hhensN₀
          ϖ := ϖ
          mem := ⟨ϖ₀, hfϖ⟩
          point := ((modelsTheory_ACVFpt_iff ϖ).mp hU).2.2
          charZero := inferInstance
          G := ModelValueGroup M
          hv := modelValued_compatible }
      let e₀ : K₀ ≃[LRV] R₀.base := f.equivRange
      have he₀ϖ : e₀ ϖ₀ = R₀.basePt :=
        Subtype.ext ((Embedding.equivRange_apply f ϖ₀).trans hfϖ)
      let sN₀ : Fin p ⊕ Fin 0 → R₀.base := e₀ ∘ s₀
      have hsN₀ : IsSorted sN₀ :=
        ⟨fun i => (map_iVF e₀.toEmbedding _).mpr (hs₀.1 i), fun j => j.elim0⟩
      let b : Fin p → VF M := fun j => ⟨f (s₀ (Sum.inl j)), (map_iVF f _).mpr (hs₀.1 j)⟩
      have hvf : Subtype.val ∘ sN₀ = vfAssign b := by
        funext u
        rcases u with j | j
        · rfl
        · exact j.elim0
      have hfvf : f ∘ s₀ = vfAssign b := by
        funext u
        rcases u with j | j
        · rfl
        · exact j.elim0
      have hβb : Holds ϖ β (vfAssign b) := by
        rw [← hfvf]
        exact (holds_qf_embedding f hfϖ hβ s₀).mpr hβ₀
      have hsub : Bounded.adjoinPt (S.base : Set M) b ⊆ (R₀.S.base : Set M) := by
        refine Set.union_subset ?_ ?_
        · have hdcl : pointedBase hc ϖ ≤ R₀.S.base := R₀.dcl_point_le
          rw [hS]
          exact hdcl
        · rintro _ ⟨j, rfl⟩
          exact ⟨s₀ (Sum.inl j), rfl⟩
      let D₀ : (i : Fin r) → DiamondCategory.VFObject (R₀.S.base : Set R₀.M) (k i) :=
        fun i => Bounded.extObj hsub (D b i)
      have hreal : ∀ i, (A i).Realizes R₀ (Subtype.val ∘ sN₀)
          (Corollary727.forgetMVF R₀.S.toGammaGroundContext R₀.hc (D₀ i)) := by
        intro i
        rw [hvf]
        exact hD b hβb i R₀.S.toGammaGroundContext hsub
      have hsum : ∑ i, (ε i : Bounded.KRCD R₀.hc R₀.G (R₀.S.base : Set R₀.M)) *
          Bounded.toKRC R₀.hc R₀.G _ (Bounded.cls R₀.hc (D₀ i)) = 0 := by
        have hmap := congrArg (Bounded.baseChangeKRC hc (ModelValueGroup M) hsub) (hrel b hβb)
        simpa only [map_sum, map_mul, map_intCast, map_zero,
          Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls] using hmap
      have hcertN₀ := bridgeCore R₀ sN₀ hsN₀ k ε hε A hA D₀ hreal hsum
      obtain ⟨Θ, hcertΘ, hΘN₀⟩ := hcertN₀
      have hΘ₀ : Holds ϖ₀ Θ s₀ :=
        (holds_equiv e₀ Θ s₀).mp (he₀ϖ.symm ▸ hΘN₀)
      have hΘK : Holds ϖK Θ s := by
        rw [← heKs]
        exact (heKform Θ s₀).mp hΘ₀
      exact ⟨Θ, hcertΘ, hΘK⟩)
  exact ⟨N, fun L hL b hβL => hN L hL b Fin.elim0 hβL⟩

end Fixed

end SpecializingHK.PaperIII.Section3
