import SpecializingHK.PaperI.Section5.BoundedRing
import SpecializingHK.PaperI.Section5.DiamondSpec
import SpecializingHK.PaperI.Section6.Germs
import SpecializingHK.PaperI.Section6.RootedFilter

/-!
# Paper I, §6, Corollary 6.4 (Corollaries 5.4 and 5.7 parts, and bundle): ring specializations over `𝕊_{E,ϖ}`

Over the number-field base `𝕊_{E,ϖ} = dcl(ϖ, ϑ)` (`rootPaperBase`), the local volumes `vol_L` and
evaluations `ev_L` on rooted local fields `L ∈ 𝔏_E` induce real-valued ring homomorphisms modulo
the proper filter `𝔉_E = largePE D.P`:

* **Corollary 5.4 part** (`bdd_ring_hom_root`, `corollary_6_4_bdd`):
  `vol : K^bdd μVF[*] → ℝ^{𝔏_E} / 𝔉_E`, sending `[(𝔪, 0)]` to `1`, extending uniquely to the
  localization at `[(𝔪, 0)]`, and witnessing nontriviality of its degree-zero component (using
  `largePE_neBot D`).
* **Corollary 5.7 part** (`diamond_spec_root`, `corollary_6_4_diamond`, and the original-coordinate
  measured forms `diamond_spec_measured_root`, `corollary_6_4_diamond_measured`):
  `vol^◇ : K μVF^◇[*] → ℝ^{𝔏_E} / 𝔉_E` and `ev^db : K μRV^db[*] / J_var → ℝ^{𝔏_E} / 𝔉_E` with
  `vol^◇ = ev^db ∘ ∫^◇`. As in Section 5, finiteness of the RV evaluations comes from the bounded
  VF lift rather than from `Γ(𝕊_{E,ϖ}) = ℤ vv(ϖ)`.
* **Bundle** (`corollary_6_4`): combines the Corollary 4.17 (`corollary_6_4_germ`), Corollary 5.4
  (`corollary_6_4_bdd`), and Corollary 5.7 (`corollary_6_4_diamond_measured`) parts over the same
  base `𝕊_{E,ϖ}` from the primitive data and `HenselizationInputFor (rootRatField ϖ θ)` alone.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section6 DiamondIntegral.Section7
open DiamondIntegral.Section7.LiftClasses (BT)

namespace SpecializingHK.PaperI.Section6

open SpecializingHK.PaperI.Section2
open SpecializingHK.PaperI.Section4
open SpecializingHK.PaperI.Section5

private theorem val_comp_vec1 {M : Type} [LRV.Structure M] (θ : VFType (M := M)) :
    (Subtype.val ∘ (![θ] : Fin 1 → DiamondIntegral.Section2.VF M)) = ![θ.val] := by
  funext i
  rw [Fin.eq_zero i]
  rfl

/-! ## Corollary 6.4 (Corollary 5.4 part): bounded ring specialization over `𝕊_{E,ϖ}` -/

/-- **Corollary 6.4 (Corollary 5.4 part)** over `𝕊_{E,ϖ} = dcl(ϖ, ϑ)` (`rootPaperBase`) for any
compatible valuation on `VF(𝕌)`: the local volumes `vol_L` on rooted local fields induce a ring
homomorphism `vol : K^bdd μVF[*] → ℝ^{𝔏_E} / 𝔉_E` sending `[(𝔪, 0)]` to `1`, extending uniquely to
the localization at `[(𝔪, 0)]`, and witnessing nontriviality of its degree-zero component (by
`largePE_neBot D`), with every bounded object admitting a quantifier-free code in the root. -/
theorem bdd_ring_hom_root
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (DiamondIntegral.Section2.VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hsat : Saturated M κ) (hhom : StronglyHomogeneous M κ)
    (ϖ : VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
    (D : PrimitivePolynomial) (θ : VFType (M := M))
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0)
    (hin : HenselizationInputFor (rootRatField ϖ θ)) :
    let S := rootPaperBase hc ϖ θ h00 hκ hsat hϖ hϖ1 hhom hin
    ∃ vol : BddRing hc hv S →+* Filter.Germ (largePE D.P) ℝ,
      (∀ {k : ℕ} (A : BddObj hc S k) (c : VFCode 1 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) A.1 →
        (∀ᶠ T in largePE D.P, c.volL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
          vol (bddClass hc hv S A) =
            ((fun T : RootedLocalField D.P =>
                (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
              RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
      vol (bddClass hc hv S (bddM hc S)) = 1 ∧
      (∃! vol' : Localization.Away (bddClass hc hv S (bddM hc S)) →+* Filter.Germ (largePE D.P) ℝ,
        vol'.comp (algebraMap (BddRing hc hv S) _) = vol) ∧
      Nontrivial (HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S))) ∧
      (∀ {k : ℕ} (A : BddObj hc S k),
        ∃ c : VFCode 1 0 k,
          c.IsQF ∧
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) A.1) := by
  let S := rootPaperBase hc ϖ θ h00 hκ hsat hϖ hϖ1 hhom hin
  let a : Fin 1 → DiamondIntegral.Section2.VF M := ![θ]
  have ha : (fun j => (a j).val) = ![θ.val] := val_comp_vec1 θ
  have hU : ModelsTheory ϖ.val ACVFpt := modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1
  have hS : S.base = generatedBase hc ϖ.val (fun j => (a j).val) := by
    rw [rootPaperBase_base, rootBase_eq_generatedBase, ha]
  have hhens : Section3.IsHenselian S.base :=
    rootBase_isHenselian hc ϖ θ h00 hκ hsat hϖ hϖ1 hin
  have hMatch : TupleMatching ϖ.val (Sum.elim (Subtype.val ∘ a) Fin.elim0) (largePE D.P)
      RootedLocalField.toPointedLocalField (fun T => ![T.theta]) := by
    rw [val_comp_vec1 θ]
    exact tupleMatching_root D hU ((isVFRoot_vfType_iff D.P θ).mpr hθ)
  obtain ⟨vol, hvol, hM, hloc⟩ :=
    bdd_ring_hom_tuple hc hv ϖ.val hU S a hS hhens (largePE D.P)
      RootedLocalField.toPointedLocalField (fun T => ![T.theta]) hMatch
  have : (largePE D.P).NeBot := largePE_neBot D
  have hnt :=
    bdd_ring_hom_tuple_nontrivial hc hv ϖ.val hU S a hS hhens (largePE D.P)
      RootedLocalField.toPointedLocalField (fun T => ![T.theta]) hMatch
  rw [val_comp_vec1 θ] at hvol
  exact ⟨vol, hvol, hM, hloc, hnt, fun A => exists_vfCode_root hc ϖ.val θ S rfl A.1⟩

/-- **Corollary 6.4 (Corollary 5.4 part)** from the primitive data and the Engler–Prestel
henselization input (`HenselizationInputFor (rootRatField ϖ θ)`) alone, deriving `[CharZero (VF M)]`,
the `Valued` instance (`Values.presentationValuation`) and its compatibility
(`Values.presentation_compatible`) from `M ⊨ ACVF(0,0)`. Over `𝕊_{E,ϖ} = dcl(ϖ, ϑ)`
(`rootPaperBase`), the maps `vol_L` on rooted local fields induce a ring homomorphism
`vol : K^bdd μVF[*] → ℝ^{𝔏_E} / 𝔉_E` sending `[(𝔪, 0)]` to `1`, extending uniquely to the
localization at `[(𝔪, 0)]`, and witnessing nontriviality of its degree-zero component. -/
theorem corollary_6_4_bdd
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hsat : Saturated M κ) (hhom : StronglyHomogeneous M κ)
    (ϖ : VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
    (D : PrimitivePolynomial) (θ : VFType (M := M))
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0)
    (hin : HenselizationInputFor (rootRatField ϖ θ)) :
    letI : CharZero (DiamondIntegral.Section2.VF M) :=
      DiamondIntegral.Section6.vf_charZero_of_model00 h00
    letI : Valued (DiamondIntegral.Section2.VF M) (Values.presentationType (M := M)) :=
      Valued.mk' Values.presentationValuation
    let hv : ∀ x y : DiamondIntegral.Section2.VF M,
        VFValued.predV x y ↔ Valued.v x ≤ Valued.v y :=
      Values.presentation_compatible
    let S := rootPaperBase hc ϖ θ h00 hκ hsat hϖ hϖ1 hhom hin
    ∃ vol : BddRing hc hv S →+* Filter.Germ (largePE D.P) ℝ,
      (∀ {k : ℕ} (A : BddObj hc S k) (c : VFCode 1 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) A.1 →
        (∀ᶠ T in largePE D.P, c.volL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
          vol (bddClass hc hv S A) =
            ((fun T : RootedLocalField D.P =>
                (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
              RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
      vol (bddClass hc hv S (bddM hc S)) = 1 ∧
      (∃! vol' : Localization.Away (bddClass hc hv S (bddM hc S)) →+* Filter.Germ (largePE D.P) ℝ,
        vol'.comp (algebraMap (BddRing hc hv S) _) = vol) ∧
      Nontrivial (HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S))) ∧
      (∀ {k : ℕ} (A : BddObj hc S k),
        ∃ c : VFCode 1 0 k,
          c.IsQF ∧
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) A.1) := by
  let _ : CharZero (DiamondIntegral.Section2.VF M) :=
    DiamondIntegral.Section6.vf_charZero_of_model00 h00
  let _ : Valued (DiamondIntegral.Section2.VF M) (Values.presentationType (M := M)) :=
    Valued.mk' Values.presentationValuation
  exact bdd_ring_hom_root hc Values.presentation_compatible h00 hκ hsat hhom ϖ hϖ hϖ1 D θ hθ hin

/-! ## Corollary 6.4 (Corollary 5.7 part): diamond and doubly bounded specializations over `𝕊_{E,ϖ}` -/

/-- **Corollary 6.4 (Corollary 5.7 part)** over `𝕊_{E,ϖ} = dcl(ϖ, ϑ)` (`rootPaperBase`) for any
compatible valuation on `VF(𝕌)`: `vol_L` and `ev_L` on rooted local fields induce ring
homomorphisms `vol^◇ : K μVF^◇[*] → ℝ^{𝔏_E} / 𝔉_E` and
`ev^db : K μRV^db[*] / J_var → ℝ^{𝔏_E} / 𝔉_E` with `vol^◇ = ev^db ∘ ∫^◇`, instantiated via
`diamond_spec_tuple`, with every object admitting a quantifier-free code in the root. -/
theorem diamond_spec_root
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (DiamondIntegral.Section2.VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hsat : Saturated M κ) (hhom : StronglyHomogeneous M κ)
    (ϖ : VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
    (D : PrimitivePolynomial) (θ : VFType (M := M))
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0)
    (hin : HenselizationInputFor (rootRatField ϖ θ)) :
    let S := rootPaperBase hc ϖ θ h00 hκ hsat hϖ hϖ1 hhom hin
    ∃ (volD : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
          S.nontrivialDefinableGamma →+* Filter.Germ (largePE D.P) ℝ)
      (evD : Theorem726.QRV S.base →+* Filter.Germ (largePE D.P) ℝ),
      (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 1 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
          (Corollary727.forgetMVF S.toGammaGroundContext hc A) →
        (∀ᶠ T in largePE D.P, c.volL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
          volD (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) =
            ((fun T : RootedLocalField D.P =>
                (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
              RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
      (∀ {k : ℕ} (b : BoundedClasses.Obj (BT S.base) k) (c : RVCode 1 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
          (Corollary727.forgetMRV S.toGammaGroundContext hc
            (LiftClasses.dbObj hc S.model00 S.uncountable S.saturated S.base S.small
              S.nontrivialDefinableGamma b).1) →
        (∀ᶠ T in largePE D.P, c.evL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
          evD (Ideal.Quotient.mk _ (RVBoundedRing.objectClass b)) =
            ((fun T : RootedLocalField D.P =>
                (c.evL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
              RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
      volD = evD.comp (diamondIntegral hc hv S).toRingHom ∧
      (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k),
        ∃ c : VFCode 1 0 k, c.IsQF ∧
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
            (Corollary727.forgetMVF S.toGammaGroundContext hc A)) ∧
      (∀ {k : ℕ} (b : BoundedClasses.Obj (BT S.base) k),
        ∃ c : RVCode 1 0 k, c.IsQF ∧
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
            (Corollary727.forgetMRV S.toGammaGroundContext hc
              (LiftClasses.dbObj hc S.model00 S.uncountable S.saturated S.base S.small
                S.nontrivialDefinableGamma b).1)) := by
  let S := rootPaperBase hc ϖ θ h00 hκ hsat hϖ hϖ1 hhom hin
  let a : Fin 1 → DiamondIntegral.Section2.VF M := ![θ]
  have ha : (fun j => (a j).val) = ![θ.val] := val_comp_vec1 θ
  have hU : ModelsTheory ϖ.val ACVFpt := modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1
  have hS : S.base = generatedBase hc ϖ.val (fun j => (a j).val) := by
    rw [rootPaperBase_base, rootBase_eq_generatedBase, ha]
  have hhens : Section3.IsHenselian S.base :=
    rootBase_isHenselian hc ϖ θ h00 hκ hsat hϖ hϖ1 hin
  have hMatch : TupleMatching ϖ.val (Sum.elim (Subtype.val ∘ a) Fin.elim0) (largePE D.P)
      RootedLocalField.toPointedLocalField (fun T => ![T.theta]) := by
    rw [val_comp_vec1 θ]
    exact tupleMatching_root D hU ((isVFRoot_vfType_iff D.P θ).mpr hθ)
  obtain ⟨volD, evD, hvol, hev, hcomp⟩ :=
    diamond_spec_tuple hc hv ϖ.val hU S a hS hhens (largePE D.P)
      RootedLocalField.toPointedLocalField (fun T => ![T.theta]) hMatch
  rw [val_comp_vec1 θ] at hvol hev
  exact ⟨volD, evD, hvol, hev, hcomp,
    fun A => exists_vfCode_root hc ϖ.val θ S rfl
      (Corollary727.forgetMVF S.toGammaGroundContext hc A),
    fun b => exists_rvCode_root hc ϖ.val θ S rfl
      (Corollary727.forgetMRV S.toGammaGroundContext hc
        (LiftClasses.dbObj hc S.model00 S.uncountable S.saturated S.base S.small
          S.nontrivialDefinableGamma b).1)⟩

/-- **Corollary 6.4 (Corollary 5.7 part)** from the primitive data and the Engler–Prestel
henselization input (`HenselizationInputFor (rootRatField ϖ θ)`) alone, using the canonical
valuation (`Values.presentationValuation`). See `corollary_6_4_diamond_measured` for the
original-coordinate RV clauses taking the paper's domain bound only. -/
theorem corollary_6_4_diamond
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hsat : Saturated M κ) (hhom : StronglyHomogeneous M κ)
    (ϖ : VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
    (D : PrimitivePolynomial) (θ : VFType (M := M))
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0)
    (hin : HenselizationInputFor (rootRatField ϖ θ)) :
    letI : CharZero (DiamondIntegral.Section2.VF M) :=
      DiamondIntegral.Section6.vf_charZero_of_model00 h00
    letI : Valued (DiamondIntegral.Section2.VF M) (Values.presentationType (M := M)) :=
      Valued.mk' Values.presentationValuation
    let hv : ∀ x y : DiamondIntegral.Section2.VF M,
        VFValued.predV x y ↔ Valued.v x ≤ Valued.v y :=
      Values.presentation_compatible
    let S := rootPaperBase hc ϖ θ h00 hκ hsat hϖ hϖ1 hhom hin
    ∃ (volD : Theorem726.KVF (Values.presentationType (M := M)) S.model00 hc S.uncountable
          S.saturated hv S.base S.small S.nontrivialDefinableGamma →+* Filter.Germ (largePE D.P) ℝ)
      (evD : Theorem726.QRV S.base →+* Filter.Germ (largePE D.P) ℝ),
      (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 1 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
          (Corollary727.forgetMVF S.toGammaGroundContext hc A) →
        (∀ᶠ T in largePE D.P, c.volL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
          volD (DiamondRing.ringClass (Values.presentationType (M := M)) hc
              (diamondUnit hc hv S) A) =
            ((fun T : RootedLocalField D.P =>
                (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
              RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
      (∀ {k : ℕ} (b : BoundedClasses.Obj (BT S.base) k) (c : RVCode 1 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
          (Corollary727.forgetMRV S.toGammaGroundContext hc
            (LiftClasses.dbObj hc S.model00 S.uncountable S.saturated S.base S.small
              S.nontrivialDefinableGamma b).1) →
        (∀ᶠ T in largePE D.P, c.evL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
          evD (Ideal.Quotient.mk _ (RVBoundedRing.objectClass b)) =
            ((fun T : RootedLocalField D.P =>
                (c.evL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
              RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
      volD = evD.comp (diamondIntegral hc hv S).toRingHom ∧
      (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k),
        ∃ c : VFCode 1 0 k, c.IsQF ∧
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
            (Corollary727.forgetMVF S.toGammaGroundContext hc A)) ∧
      (∀ {k : ℕ} (b : BoundedClasses.Obj (BT S.base) k),
        ∃ c : RVCode 1 0 k, c.IsQF ∧
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
            (Corollary727.forgetMRV S.toGammaGroundContext hc
              (LiftClasses.dbObj hc S.model00 S.uncountable S.saturated S.base S.small
                S.nontrivialDefinableGamma b).1)) := by
  let _ : CharZero (DiamondIntegral.Section2.VF M) :=
    DiamondIntegral.Section6.vf_charZero_of_model00 h00
  let _ : Valued (DiamondIntegral.Section2.VF M) (Values.presentationType (M := M)) :=
    Valued.mk' Values.presentationValuation
  exact diamond_spec_root hc Values.presentation_compatible h00 hκ hsat hhom ϖ hϖ hϖ1 D θ hθ hin

/-- **Corollary 6.4 (Corollary 5.7 part, measured original-coordinate form)** over
`𝕊_{E,ϖ} = dcl(ϖ, ϑ)` (`rootPaperBase`) for any compatible valuation on `VF(𝕌)`: `vol_L` and `ev_L`
on rooted local fields induce ring homomorphisms `vol^◇ : K μVF^◇[*] → ℝ^{𝔏_E} / 𝔉_E` and
`ev^db : K μRV^db[*] / J_var → ℝ^{𝔏_E} / 𝔉_E` with `vol^◇ = ev^db ∘ ∫^◇`, accepting any
quantifier-free code in `θ` realizing a proper-invariant VF object or a measured RV object with
doubly bounded domain (taking the paper's domain bound only) or a bounded chart in its original
coordinates, and every such object admits such a code. -/
theorem diamond_spec_measured_root
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (DiamondIntegral.Section2.VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hsat : Saturated M κ) (hhom : StronglyHomogeneous M κ)
    (ϖ : VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
    (D : PrimitivePolynomial) (θ : VFType (M := M))
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0)
    (hin : HenselizationInputFor (rootRatField ϖ θ)) :
    let S := rootPaperBase hc ϖ θ h00 hκ hsat hϖ hϖ1 hhom hin
    ∃ (volD : Theorem726.KVF G S.model00 hc S.uncountable S.saturated hv S.base S.small
          S.nontrivialDefinableGamma →+* Filter.Germ (largePE D.P) ℝ)
      (evD : Theorem726.QRV S.base →+* Filter.Germ (largePE D.P) ℝ),
      (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 1 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
          (Corollary727.forgetMVF S.toGammaGroundContext hc A) →
        (∀ᶠ T in largePE D.P, c.volL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
          volD (DiamondRing.ringClass G hc (diamondUnit hc hv S) A) =
            ((fun T : RootedLocalField D.P =>
                (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
              RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
      (∀ {k : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k)
        (hdb : DiamondIntegral.Section2.RVValueDoublyBounded U.object.domain.carrier)
        (c : RVCode 1 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
          (Corollary727.forgetMRV S.toGammaGroundContext hc U) →
        (∀ᶠ T in largePE D.P, c.evL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
          evD (Ideal.Quotient.mk _
              (RVBoundedRing.objectClass
                (ChartOfMeasured.objOf hc S.base U
                  ((measuredRV_doublyBounded_iff hc S U).mpr hdb)))) =
            ((fun T : RootedLocalField D.P =>
                (c.evL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
              RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
      (∀ {k : ℕ} (b : BoundedClasses.Obj (BT S.base) k) (c : RVCode 1 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
          (Corollary727.forgetMRV S.toGammaGroundContext hc
            (MeasuredRVBridge.toMeasured hc b.toChart)) →
        (∀ᶠ T in largePE D.P, c.evL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
          evD (Ideal.Quotient.mk _ (RVBoundedRing.objectClass b)) =
            ((fun T : RootedLocalField D.P =>
                (c.evL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
              RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
      volD = evD.comp (diamondIntegral hc hv S).toRingHom ∧
      (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k),
        ∃ c : VFCode 1 0 k, c.IsQF ∧
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
            (Corollary727.forgetMVF S.toGammaGroundContext hc A)) ∧
      (∀ {k : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k),
        ∃ c : RVCode 1 0 k, c.IsQF ∧
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
            (Corollary727.forgetMRV S.toGammaGroundContext hc U)) := by
  let S := rootPaperBase hc ϖ θ h00 hκ hsat hϖ hϖ1 hhom hin
  let a : Fin 1 → DiamondIntegral.Section2.VF M := ![θ]
  have ha : (fun j => (a j).val) = ![θ.val] := val_comp_vec1 θ
  have hU : ModelsTheory ϖ.val ACVFpt := modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1
  have hS : S.base = generatedBase hc ϖ.val (fun j => (a j).val) := by
    rw [rootPaperBase_base, rootBase_eq_generatedBase, ha]
  have hhens : Section3.IsHenselian S.base :=
    rootBase_isHenselian hc ϖ θ h00 hκ hsat hϖ hϖ1 hin
  have hMatch : TupleMatching ϖ.val (Sum.elim (Subtype.val ∘ a) Fin.elim0) (largePE D.P)
      RootedLocalField.toPointedLocalField (fun T => ![T.theta]) := by
    rw [val_comp_vec1 θ]
    exact tupleMatching_root D hU ((isVFRoot_vfType_iff D.P θ).mpr hθ)
  obtain ⟨volD, evD, hvol, hev, hchart, hcomp⟩ :=
    diamond_spec_measured_tuple hc hv ϖ.val hU S a hS hhens (largePE D.P)
      RootedLocalField.toPointedLocalField (fun T => ![T.theta]) hMatch
  rw [val_comp_vec1 θ] at hvol hev hchart
  exact ⟨volD, evD, hvol, hev, hchart, hcomp,
    fun A => exists_vfCode_root hc ϖ.val θ S rfl
      (Corollary727.forgetMVF S.toGammaGroundContext hc A),
    fun U => exists_rvCode_root hc ϖ.val θ S rfl
      (Corollary727.forgetMRV S.toGammaGroundContext hc U)⟩

/-- **Corollary 6.4 (Corollary 5.7 part, measured original-coordinate form)** from the primitive
data and the Engler–Prestel henselization input (`HenselizationInputFor (rootRatField ϖ θ)`) alone,
deriving `[CharZero (VF M)]`, the `Valued` instance (`Values.presentationValuation`) and its
compatibility (`Values.presentation_compatible`) from `M ⊨ ACVF(0,0)`. -/
theorem corollary_6_4_diamond_measured
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hsat : Saturated M κ) (hhom : StronglyHomogeneous M κ)
    (ϖ : VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
    (D : PrimitivePolynomial) (θ : VFType (M := M))
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0)
    (hin : HenselizationInputFor (rootRatField ϖ θ)) :
    letI : CharZero (DiamondIntegral.Section2.VF M) :=
      DiamondIntegral.Section6.vf_charZero_of_model00 h00
    letI : Valued (DiamondIntegral.Section2.VF M) (Values.presentationType (M := M)) :=
      Valued.mk' Values.presentationValuation
    let hv : ∀ x y : DiamondIntegral.Section2.VF M,
        VFValued.predV x y ↔ Valued.v x ≤ Valued.v y :=
      Values.presentation_compatible
    let S := rootPaperBase hc ϖ θ h00 hκ hsat hϖ hϖ1 hhom hin
    ∃ (volD : Theorem726.KVF (Values.presentationType (M := M)) S.model00 hc S.uncountable
          S.saturated hv S.base S.small S.nontrivialDefinableGamma →+* Filter.Germ (largePE D.P) ℝ)
      (evD : Theorem726.QRV S.base →+* Filter.Germ (largePE D.P) ℝ),
      (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 1 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
          (Corollary727.forgetMVF S.toGammaGroundContext hc A) →
        (∀ᶠ T in largePE D.P, c.volL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
          volD (DiamondRing.ringClass (Values.presentationType (M := M)) hc
              (diamondUnit hc hv S) A) =
            ((fun T : RootedLocalField D.P =>
                (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
              RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
      (∀ {k : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k)
        (hdb : DiamondIntegral.Section2.RVValueDoublyBounded U.object.domain.carrier)
        (c : RVCode 1 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
          (Corollary727.forgetMRV S.toGammaGroundContext hc U) →
        (∀ᶠ T in largePE D.P, c.evL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
          evD (Ideal.Quotient.mk _
              (RVBoundedRing.objectClass
                (ChartOfMeasured.objOf hc S.base U
                  ((measuredRV_doublyBounded_iff hc S U).mpr hdb)))) =
            ((fun T : RootedLocalField D.P =>
                (c.evL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
              RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
      (∀ {k : ℕ} (b : BoundedClasses.Obj (BT S.base) k) (c : RVCode 1 0 k),
        c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
          (Corollary727.forgetMRV S.toGammaGroundContext hc
            (MeasuredRVBridge.toMeasured hc b.toChart)) →
        (∀ᶠ T in largePE D.P, c.evL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
          evD (Ideal.Quotient.mk _ (RVBoundedRing.objectClass b)) =
            ((fun T : RootedLocalField D.P =>
                (c.evL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
              RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
      volD = evD.comp (diamondIntegral hc hv S).toRingHom ∧
      (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k),
        ∃ c : VFCode 1 0 k, c.IsQF ∧
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
            (Corollary727.forgetMVF S.toGammaGroundContext hc A)) ∧
      (∀ {k : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k),
        ∃ c : RVCode 1 0 k, c.IsQF ∧
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
            (Corollary727.forgetMRV S.toGammaGroundContext hc U)) := by
  let _ : CharZero (DiamondIntegral.Section2.VF M) :=
    DiamondIntegral.Section6.vf_charZero_of_model00 h00
  let _ : Valued (DiamondIntegral.Section2.VF M) (Values.presentationType (M := M)) :=
    Valued.mk' Values.presentationValuation
  exact diamond_spec_measured_root hc Values.presentation_compatible h00 hκ hsat hhom ϖ hϖ hϖ1 D θ
    hθ hin

/-! ## Bundled Corollary 6.4 -/

/-- **Corollary 6.4** (`\label{num:rings}`). Over the base `𝕊_{E,ϖ} = dcl(ϖ, ϑ)` (`rootPaperBase`),
Corollaries 4.17, 5.4 and 5.7 hold with `𝔏_E` and `𝔉_E` in place of `𝔏` and `𝔉`:

1. `ev : K₊ μRV[*] / μI_sp → [0, ∞]^{𝔏_E} / 𝔉_E` and `vol : K₊ μVF[*] → [0, ∞]^{𝔏_E} / 𝔉_E`
   are semiring homomorphisms with `vol = ev ∘ ∫₊^μ`;
2. `vol_bdd : K^bdd μVF[*] → ℝ^{𝔏_E} / 𝔉_E` is a ring homomorphism sending `[(𝔪, 0)]` to `1`,
   extending uniquely to the localization at `[(𝔪, 0)]`, and witnessing nontriviality of its
   degree-zero component;
3. `vol^◇ : K μVF^◇[*] → ℝ^{𝔏_E} / 𝔉_E` and `ev^db : K μRV^db[*] / J_var → ℝ^{𝔏_E} / 𝔉_E` are
   ring homomorphisms with `vol^◇ = ev^db ∘ ∫^◇` (with original-coordinate RV clauses taking the
   paper's domain bound only).

Every object over `𝕊_{E,ϖ}` has a quantifier-free code in the single `VF` parameter `ϑ`, and all
five maps satisfy the local code value laws (and eventual finiteness for the real-valued maps). -/
theorem corollary_6_4
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hsat : Saturated M κ) (hhom : StronglyHomogeneous M κ)
    (ϖ : VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
    (D : PrimitivePolynomial) (θ : VFType (M := M))
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0)
    (hin : HenselizationInputFor (rootRatField ϖ θ)) :
    letI : CharZero (DiamondIntegral.Section2.VF M) :=
      DiamondIntegral.Section6.vf_charZero_of_model00 h00
    letI : Valued (DiamondIntegral.Section2.VF M) (Values.presentationType (M := M)) :=
      Valued.mk' Values.presentationValuation
    let hv : ∀ x y : DiamondIntegral.Section2.VF M,
        VFValued.predV x y ↔ Valued.v x ≤ Valued.v y :=
      Values.presentation_compatible
    let S := rootPaperBase hc ϖ θ h00 hκ hsat hϖ hϖ1 hhom hin
    (∃ (ev : (gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).Quotient
          →+* Filter.Germ (largePE D.P) ℝ≥0∞)
        (vol : GammaGroundMeasuredVFPositiveSemiring S.toGammaGroundContext hc hv →+*
          Filter.Germ (largePE D.P) ℝ≥0∞),
        (∀ {k : ℕ} (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k)
          (c : RVCode 1 0 k), c.IsQF →
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) U →
          ev ((gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).mk'
              (gammaGroundMeasuredRVSemiringClass U)) =
            ((fun T : RootedLocalField D.P => c.evL T.toPointedLocalField ![T.theta] Fin.elim0 :
              RootedLocalField D.P → ℝ≥0∞) :
              Filter.Germ (largePE D.P) ℝ≥0∞)) ∧
        (∀ {k : ℕ} (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k)
          (c : VFCode 1 0 k), c.IsQF →
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) A →
          vol (gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv A) =
            ((fun T : RootedLocalField D.P => c.volL T.toPointedLocalField ![T.theta] Fin.elim0 :
              RootedLocalField D.P → ℝ≥0∞) :
              Filter.Germ (largePE D.P) ℝ≥0∞)) ∧
        (∀ x, vol x = ev (gammaGroundMeasuredPositiveIntegral
          (completedGammaGroundMeasuredLiftInput S.toGammaGroundContext hc hv) x)) ∧
        (∀ {k : ℕ} (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k),
          ∃ c : RVCode 1 0 k,
            c.IsQF ∧
            c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) U) ∧
        (∀ {k : ℕ} (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k),
          ∃ c : VFCode 1 0 k,
            c.IsQF ∧
            c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) A)) ∧
    (∃ vol : BddRing hc hv S →+* Filter.Germ (largePE D.P) ℝ,
        (∀ {k : ℕ} (A : BddObj hc S k) (c : VFCode 1 0 k), c.IsQF →
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) A.1 →
          (∀ᶠ T in largePE D.P, c.volL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
            vol (bddClass hc hv S A) =
              ((fun T : RootedLocalField D.P =>
                  (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
                RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
        vol (bddClass hc hv S (bddM hc S)) = 1 ∧
        (∃! vol' : Localization.Away (bddClass hc hv S (bddM hc S)) →+*
            Filter.Germ (largePE D.P) ℝ,
          vol'.comp (algebraMap (BddRing hc hv S) _) = vol) ∧
        Nontrivial (HomogeneousLocalization.Away (piece hc hv S) (bddClass hc hv S (bddM hc S))) ∧
        (∀ {k : ℕ} (A : BddObj hc S k),
          ∃ c : VFCode 1 0 k,
            c.IsQF ∧
            c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) A.1)) ∧
    (∃ (volD : Theorem726.KVF (Values.presentationType (M := M)) S.model00 hc S.uncountable
            S.saturated hv S.base S.small S.nontrivialDefinableGamma →+*
            Filter.Germ (largePE D.P) ℝ)
        (evD : Theorem726.QRV S.base →+* Filter.Germ (largePE D.P) ℝ),
        (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 1 0 k),
          c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
            (Corollary727.forgetMVF S.toGammaGroundContext hc A) →
          (∀ᶠ T in largePE D.P, c.volL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
            volD (DiamondRing.ringClass (Values.presentationType (M := M)) hc
                (diamondUnit hc hv S) A) =
              ((fun T : RootedLocalField D.P =>
                  (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
                RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
        (∀ {k : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k)
          (hdb : DiamondIntegral.Section2.RVValueDoublyBounded U.object.domain.carrier)
          (c : RVCode 1 0 k),
          c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
            (Corollary727.forgetMRV S.toGammaGroundContext hc U) →
          (∀ᶠ T in largePE D.P, c.evL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
            evD (Ideal.Quotient.mk _
                (RVBoundedRing.objectClass
                  (ChartOfMeasured.objOf hc S.base U
                    ((measuredRV_doublyBounded_iff hc S U).mpr hdb)))) =
              ((fun T : RootedLocalField D.P =>
                  (c.evL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
                RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
        (∀ {k : ℕ} (b : BoundedClasses.Obj (BT S.base) k) (c : RVCode 1 0 k),
          c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
            (Corollary727.forgetMRV S.toGammaGroundContext hc
              (MeasuredRVBridge.toMeasured hc b.toChart)) →
          (∀ᶠ T in largePE D.P, c.evL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
            evD (Ideal.Quotient.mk _ (RVBoundedRing.objectClass b)) =
              ((fun T : RootedLocalField D.P =>
                  (c.evL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
                RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
        volD = evD.comp (diamondIntegral hc hv S).toRingHom ∧
        (∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k),
          ∃ c : VFCode 1 0 k, c.IsQF ∧
            c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
              (Corollary727.forgetMVF S.toGammaGroundContext hc A)) ∧
        (∀ {k : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (S.base : Set M) k),
          ∃ c : RVCode 1 0 k, c.IsQF ∧
            c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0)
              (Corollary727.forgetMRV S.toGammaGroundContext hc U))) :=
  ⟨corollary_6_4_germ hc h00 hκ hsat hhom ϖ hϖ hϖ1 D θ hθ hin,
    corollary_6_4_bdd hc h00 hκ hsat hhom ϖ hϖ hϖ1 D θ hθ hin,
    corollary_6_4_diamond_measured hc h00 hκ hsat hhom ϖ hϖ hϖ1 D θ hθ hin⟩

end SpecializingHK.PaperI.Section6
