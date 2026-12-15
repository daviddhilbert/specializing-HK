import SpecializingHK.PaperIII.Section6.BridgeFn61Aux1
import SpecializingHK.PaperIII.Section3.Bridge
import SpecializingHK.PaperIII.Section3.BridgeCodes
import SpecializingHK.PaperIII.Section3.Fn
import SpecializingHK.PaperIII.Section3.FnPrE
import SpecializingHK.PaperI.Section6.RootBridge

/-!
# Paper III, Remark 6.1 (1): Proposition 3.3 and Corollary 3.4 over `𝕊_{E,ϖ}` and `𝔏_E`

Extension of Proposition 3.3 (the bridge lemma) and Corollary 3.4 (functions with values in `KRC`,
their integrals, partial integrals, affine substitutions, Jacobians, and definable families) to the
number-field base `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` and the class `𝔏_E` (`RootedLocalField P`) with the filter
`𝔉_E` (`largePE P`) of paper I, Section 6.

* **Proposition 3.3 over `𝕊_{E,ϖ}` and `𝔏_E`**:
  * `proposition_3_3_E`: the bridge lemma over every henselian realization of `HEN_{0,E}`
    (`OnRootFibres R.basePt P C`), yielding `EventuallyOnRoots P C (BridgeIdentity k ε A)` with a
    single residue-characteristic bound `N` independent of the choice of roots `ϑ_T`;
  * `bridge_fixed_codes_E` and `bridge_fixed_E`: the fixed-ambient-model forms over `𝕊_{E,ϖ}`, for
    code families and for fibres of objects over `𝕊_{E,ϖ}`.
* **Corollary 3.4 over `𝕊_{E,ϖ}` and `𝔏_E`**:
  * `codeOfE`, `homLocalE`, `repLocalE`: one-parameter quantifier-free codes of objects over
    `𝕊_{E,ϖ}` (from Corollary I.6.4, `exists_vfCode_root`) and the local values
    `f_T(a) = ∑_i ε_i q_T^{-k_i/2} vol_T(𝐗_{i, ϑ_T, a})` on `T ∈ 𝔏_E`, together with the
    `KRCFamily 1 n` bridge `repToKRCFamily` and code-choice independence (`fibre_volL_code_indep_E`);
  * definable-family laws over quantifier-free parameter sets `C` definable over `𝕊_{E,ϖ}`
    (`corollary_3_4_1_family_indep_E`, `corollary_3_4_1_family_ring_E`, `corollary_3_4_2_family_E`,
    `corollary_3_4_2_family_prPerm_E`, `corollary_3_4_2_family_integral_E`,
    `corollary_3_4_3_family_E`, `corollary_3_4_3_family_jac_E`) and closure of definable families
    (`KRCFamily.exists_add_mul_E`, `exists_prPerm_E`, `exists_integral_E`, `exists_affine_E`,
    `exists_jac_E`), each with one cutoff `N` independent of the roots and parameters;
  * single-function statements (`corollary_3_4_1_E`, `corollary_3_4_2_E`, `corollary_3_4_2_pint_E`,
    `corollary_3_4_2_prPerm_E`, `corollary_3_4_3_E`) and the bundled `corollary_3_4_E`.

As in Section 3, no literature hypothesis is needed here: the base `S` is taken as a `PaperBase M`
with `S.base = rootBase hc ϖ θ` (and `IsHenselian S.base` where `spE` is invoked).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal Matrix
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section6

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperII.Section5 (absR)
open SpecializingHK.PaperIII.Section3
open SpecializingHK.PaperIII.Section4 (autVF transportKRC)
open SpecializingHK.PaperIII.Section4.TransportsAux

/-! ### Proposition 3.3 over `𝕊_{E,ϖ}` and `𝔏_E` -/

section BridgeE

/-- **Remark 6.1 (1), Proposition 3.3 (bridge lemma over `HEN_{0,E}` and `𝔏_E`)**:
let `P : Polynomial ℤ`, let `C` be an `L_RV(ϖ)`-formula in `Params (p + 1) q` whose first `VF`
variable is the root `ϑ`, let `A_1, …, A_r` be quantifier-free codes of definable families over `C`
of objects of `μVF^⋄[k_1], …, μVF^⋄[k_r]` (`hfam`), and let `ε_i ∈ {1, -1}`.

Suppose that for every henselian realization `R` and every root `y ∈ R.base` of `P` (equivalently,
every realization of `HEN_{0,E}`, `models_HEN0E_rooted_iff_isRootAt`) and every sorted fibre `s` of
`C` at `y` (`OnRootFibres R.basePt P C`),
```
  ∑_i ε_i [𝐗_{i, y, s}] √u^{-k_i} = 0   in KRC_{R.base}.
```
Then `EventuallyOnRoots P C (BridgeIdentity k ε A)`: there is a single `N : ℕ` (independent of the
choice of roots `ϑ_T`) such that for every `T : RootedLocalField P` with `p_T > N` and every
`(b, t)` satisfying `C` at `(ϑ_T, b, t)`, the volumes `vol_T(A_i(ϑ_T, b, t))` are finite and
```
  ∑_i ε_i q_T^{-k_i/2} vol_T(A_i(ϑ_T, b, t)) = 0.
``` -/
theorem proposition_3_3_E {p q r : ℕ} (P : Polynomial ℤ)
    (C : LRVpt.Formula (Params (p + 1) q))
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (A : (i : Fin r) → VFCode (p + 1) q (k i)) (hA : ∀ i, (A i).IsQF)
    (hfam : ∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
      ∀ i, ∃ D : DiamondCategory.VFObject (R.S.base : Set R.M) (k i),
        (A i).Realizes R (Subtype.val ∘ s)
          (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc D))
    (hrel : ∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
      ∀ D : (i : Fin r) → DiamondCategory.VFObject (R.S.base : Set R.M) (k i),
        (∀ i, (A i).Realizes R (Subtype.val ∘ s)
          (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc (D i))) →
        ∑ i, (ε i : Bounded.KRCD R.hc R.G (R.S.base : Set R.M)) *
          Bounded.toKRC R.hc R.G _ (Bounded.cls R.hc (D i)) = 0) :
    EventuallyOnRoots P C (BridgeIdentity k ε A) := by
  refine eventuallyOnRoots_iff.mpr ?_
  exact Section3.proposition_3_3 (familyBaseE P C) k ε hε A hA
    (fun R s hs hB => onRootFibres_iff.mp (hfam R) s hs hB)
    (fun R s hs hB => onRootFibres_iff.mp (hrel R) s hs hB)

end BridgeE

section FixedBridgeE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.3 (fixed-model code form over `𝕊_{E,ϖ}`)**:
let `β` be a quantifier-free formula in `Fin (1 + p) ⊕ Fin 0` (first `VF` variable the root `ϑ`),
`A_i : VFCode (1 + p) 0 (k i)` quantifier-free codes, and `ε_i ∈ {1, -1}`. Suppose that for every
`b ∈ VF(M)^p` satisfying `β(θ, b)`, the codes `A_i` at `(θ, b)` define objects `Obj b i` of
`μVF^⋄[k_i]` over `𝕊_{E,ϖ} ∪ {b}` (over every ground containing it) satisfying
```
  ∑_i ε_i [Obj b i] √u^{-k_i} = 0   in KRC_{𝕊_{E,ϖ} ∪ {b}}.
```
Then there is a single `N : ℕ` (independent of the roots `ϑ_T`) such that for all
`T : RootedLocalField D.P` with `p_T > N` and all `b` satisfying `β(ϑ_T, b)`,
`BridgeIdentity k ε A` holds at `(T, Fin.append ![T.theta] b)`. -/
theorem bridge_fixed_codes_E {p r : ℕ} (β : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hβ : β.IsQF)
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (A : (i : Fin r) → VFCode (1 + p) 0 (k i)) (hA : ∀ i, (A i).IsQF)
    (Obj : (b : Fin p → VF M) → (i : Fin r) →
      DiamondCategory.VFObject (Bounded.adjoinPt (S.base : Set M) b) (k i))
    (hObj : ∀ b : Fin p → VF M, Holds ϖ β (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      ∀ (i : Fin r) (C : DiamondIntegral.Section3.GammaGroundContext M)
        (hC : Bounded.adjoinPt (S.base : Set M) b ⊆ (C.real : Set M)),
        (A i).RealizesIn hc C.base ϖ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b))
          (Corollary727.forgetMVF C hc (Bounded.extObj hC (Obj b i))))
    (hrel : ∀ b : Fin p → VF M, Holds ϖ β (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      ∑ i, (ε i : KRC hc (Bounded.adjoinPt (S.base : Set M) b)) *
        Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (Obj b i)) = 0) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt β (Fin.append ![T.theta] b) Fin.elim0 →
        BridgeIdentity k ε A T.toPointedLocalField (Fin.append ![T.theta] b) Fin.elim0 := by
  let S₀ : PaperBase M := pointedBaseOf hc ϖ hU S
  have hS₀ : S₀.base = pointedBase hc ϖ := pointedBaseOf_base hc ϖ hU S
  let TBase (c : Fin (1 + p) → VF M) : Set M :=
    Bounded.adjoinPt (rootBase hc ϖ (c 0).val : Set M) (fun j => c (Fin.natAdd 1 j))
  have hTBase (V : PaperBase M) (c : Fin (1 + p) → VF M) (hSV : S₀.base ≤ V.base)
      (hcV : ∀ j, (c j).val ∈ V.base) : TBase c ⊆ (V.base : Set M) := by
    refine Set.union_subset ?_ ?_
    · rw [← settingAt_one_base_eq hc ϖ hU S₀ hS₀ (c 0)]
      exact SchwartzFamiliesAux.extendVF_fourierSetting_le hc S₀ (V := fourierSetting hc V) hSV
        ![c 0] (fun j => by rw [Fin.eq_zero j]; exact hcV 0)
    · rintro _ ⟨j, rfl⟩
      exact hcV (Fin.natAdd 1 j)
  have hImg (c : Fin (1 + p) → VF M)
      (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
      (rootConjAut D ϖ θ hU hθ S c hcRoot) ''
        Bounded.adjoinPt (S.base : Set M) (rootConjTail D ϖ θ hU hθ S c hcRoot) = TBase c := by
    let τ := rootConjAut D ϖ θ hU hθ S c hcRoot
    let b' := rootConjTail D ϖ θ hU hθ S c hcRoot
    have hbase : τ '' (S.base : Set M) = (rootBase hc ϖ (c 0).val : Set M) := by
      rw [hS]
      exact image_rootBase hc τ (rootConjAut_ϖ D ϖ θ hU hθ S c hcRoot)
        (rootConjAut_θ D ϖ θ hU hθ S c hcRoot)
    have htail : (fun j : Fin p => autVF' τ (b' j)) = fun j => c (Fin.natAdd 1 j) :=
      funext fun j => autVF'_symm_apply τ (c (Fin.natAdd 1 j))
    rw [image_adjoinPt' τ hbase b', htail]
  let Obj' (c : Fin (1 + p) → VF M) (hcG : Holds ϖ (rootGuard D.P β) (vfAssign c)) (i : Fin r) :
      DiamondCategory.VFObject (TBase c) (k i) :=
    let hcRoot := ((holds_rootGuard_iff ϖ D.P β (vfAssign c)).mp hcG).1
    transportObj (rootConjAut D ϖ θ hU hθ S c hcRoot) (hImg c hcRoot)
      (Obj (rootConjTail D ϖ θ hU hθ S c hcRoot) i)
  obtain ⟨N, hN⟩ := SchwartzFamiliesAux.bridge_fixed_base_codes' hc ϖ hU S₀ hS₀
    (rootGuard D.P β) (rootGuard_isQF D.P hβ) k ε hε A hA TBase hTBase Obj'
    (fun c hcG i C hC => by
      obtain ⟨hcRoot, hcβ⟩ := (holds_rootGuard_iff ϖ D.P β (vfAssign c)).mp hcG
      let τ := rootConjAut D ϖ θ hU hθ S c hcRoot
      let b' := rootConjTail D ϖ θ hU hθ S c hcRoot
      have hβ' : Holds ϖ β (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b')) :=
        (rootConj_holds_iff D ϖ θ hU hθ S β c hcRoot).mpr hcβ
      let C₁ := transportGammaGroundContext τ.symm C
      have hC₁ : Bounded.adjoinPt (S.base : Set M) b' ⊆ (C₁.real : Set M) := by
        rw [transportGammaGroundContext_real, ← image_symm_eq τ (hImg c hcRoot)]
        exact Set.image_mono hC
      have hcomp : τ ∘ vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b') = vfAssign c := by
        funext u
        rcases u with j | j
        · exact congrArg Subtype.val (congrFun (rootConj_append D ϖ θ hU hθ S c hcRoot) j)
        · exact j.elim0
      rw [← hcomp]
      exact (hObj b' hβ' i C₁ hC₁).transport hc ϖ τ
        (rootConjAut_ϖ D ϖ θ hU hθ S c hcRoot) (hImg c hcRoot) hC₁ hC)
    (fun c hcG => by
      obtain ⟨hcRoot, hcβ⟩ := (holds_rootGuard_iff ϖ D.P β (vfAssign c)).mp hcG
      let τ := rootConjAut D ϖ θ hU hθ S c hcRoot
      let b' := rootConjTail D ϖ θ hU hθ S c hcRoot
      have hβ' : Holds ϖ β (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b')) :=
        (rootConj_holds_iff D ϖ θ hU hθ S β c hcRoot).mpr hcβ
      have hmap := congrArg (transportKRCEquiv hc τ (hImg c hcRoot)) (hrel b' hβ')
      have hterm (i : Fin r) :
          transportKRCEquiv hc τ (hImg c hcRoot)
              (Bounded.toKRC hc (ModelValueGroup M) (Bounded.adjoinPt (S.base : Set M) b')
                (Bounded.cls hc (Obj b' i))) =
            Bounded.toKRC hc (ModelValueGroup M) (TBase c) (Bounded.cls hc (Obj' c hcG i)) :=
        transportKRCEquiv_cls_obj hc τ (hImg c hcRoot) (Obj b' i)
      simp only [map_sum, map_mul, map_intCast, map_zero, hterm] at hmap
      exact hmap)
  refine ⟨N, fun T hT b hb => ?_⟩
  exact hN T.toPointedLocalField hT (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T β b).mpr hb)

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.3 (fixed-model form over `𝕊_{E,ϖ}`)**:
let `β` be a quantifier-free formula in `Fin (1 + p) ⊕ Fin 0` (first `VF` variable the root `ϑ`),
`X_i` objects of `μVF^⋄[p + k_i]` over `𝕊_{E,ϖ}` with one-parameter quantifier-free codes
`c_i : VFCode 1 0 (p + k_i)` at `θ`, and `ε_i ∈ {1, -1}`. If
```
  ∑_i ε_i [X_{i, b}] √u^{-k_i} = 0   in KRC_{𝕊_{E,ϖ} ∪ {b}}
```
for every `b` satisfying `β(θ, b)`, then there is a single `N : ℕ` (independent of the roots `ϑ_T`)
such that for all `T : RootedLocalField D.P` with `p_T > N` and all `b` satisfying `β(ϑ_T, b)`,
the fibre volumes of `paramFibreCode (c_i)` at `(ϑ_T, b)` are finite and
`∑_i ε_i q_T^{-k_i/2} vol_T(X_{i, ϑ_T, b}) = 0`. -/
theorem bridge_fixed_E {p r : ℕ} (β : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hβ : β.IsQF)
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (X : (i : Fin r) → DiamondCategory.VFObject (S.base : Set M) (p + k i))
    (c : (i : Fin r) → VFCode 1 0 (p + k i)) (hcq : ∀ i, (c i).IsQF)
    (hcX : ∀ i, (c i).RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
      (Corollary727.forgetMVF S.toGammaGroundContext hc (X i)))
    (hrel : ∀ b : Fin p → VF M, Holds ϖ β (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      ∑ i, (ε i : KRC hc (Bounded.adjoinPt (S.base : Set M) b)) *
        Bounded.valueAt hc (ModelValueGroup M) (X i) b = 0) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt β (Fin.append ![T.theta] b) Fin.elim0 →
        BridgeIdentity k ε (fun i => paramFibreCode (c i)) T.toPointedLocalField
          (Fin.append ![T.theta] b) Fin.elim0 := by
  refine bridge_fixed_codes_E hc D ϖ θ hU hθ S hS β hβ k ε hε
    (fun i => paramFibreCode (c i)) (fun i => paramFibreCode_isQF _ (hcq i))
    (fun b i => Bounded.fibreObject (X i) b) (fun b _ i C hC => ?_) hrel
  apply SchwartzFamiliesAux.paramFibreCode_realizesIn'
  rw [vfAssign_one]
  exact (hcX i).extObj hc ϖ (subset_refl (S.base : Set M))
    ((Bounded.subset_adjoinPt (S.base : Set M) b).trans hC)

end FixedBridgeE

/-! ### Codes, local values of representatives, and the `KRCFamily` bridge over `𝕊_{E,ϖ}` -/

section CodesAndRepLocalE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  (ϖ θ : M) (hθ : iVF θ) (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

/-- A chosen one-parameter quantifier-free code of an object over `𝕊_{E,ϖ}` at `θ`
(paper I, Corollary 6.4, `exists_vfCode_root`). -/
def codeOfE {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k) : VFCode 1 0 k :=
  Classical.choose (exists_vfCode_root hc ϖ ⟨θ, hθ⟩ S hS
    (Corollary727.forgetMVF S.toGammaGroundContext hc X))

theorem codeOfE_spec {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k) :
    (codeOfE hc ϖ θ hθ S hS X).IsQF ∧
      (codeOfE hc ϖ θ hθ S hS X).RealizesIn hc S.toGammaGroundContext.base ϖ
        (Sum.elim ![θ] Fin.elim0) (Corollary727.forgetMVF S.toGammaGroundContext hc X) :=
  Classical.choose_spec (exists_vfCode_root hc ϖ ⟨θ, hθ⟩ S hS
    (Corollary727.forgetMVF S.toGammaGroundContext hc X))

/-- `q_T^{-k/2} vol_T(𝐗_{ϑ_T, a})` for a homogeneous representative `𝐗` of degree `k` on `VFⁿ`
over `𝕊_{E,ϖ}`, evaluated at `T ∈ 𝔏_E` and `a ∈ T^n`. -/
def homLocalE {P : Polynomial ℤ} {n : ℕ} (X : Bounded.HomRep (M := M) (S.base : Set M) n)
    (T : RootedLocalField P) (a : Fin n → T.toPointedLocalField.carrier) : ℝ :=
  qInvSqrt T.toPointedLocalField.carrier ^ X.1 *
    ((paramFibreCode (codeOfE hc ϖ θ hθ S hS X.2)).volL T.toPointedLocalField
      (Fin.append ![T.theta] a) Fin.elim0).toReal

/-- **`f_T(a) = ∑_i ε_i q_T^{-k_i/2} vol_T(𝐗_{i, ϑ_T, a})`** for a representative `R = ∑_i ε_i 𝐗_i`
over `𝕊_{E,ϖ}`, evaluated at `T ∈ 𝔏_E` and `a ∈ T^n`. -/
def repLocalE {P : Polynomial ℤ} {n : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) n)
    (T : RootedLocalField P) (a : Fin n → T.toPointedLocalField.carrier) : ℝ :=
  (R.pos.map fun X => homLocalE hc ϖ θ hθ S hS X T a).sum -
    (R.neg.map fun X => homLocalE hc ϖ θ hθ S hS X T a).sum

theorem repLocalE_zero {P : Polynomial ℤ} {n : ℕ} (T : RootedLocalField P)
    (a : Fin n → T.toPointedLocalField.carrier) :
    repLocalE hc ϖ θ hθ S hS (Bounded.Rep.zero (M := M) (S := (S.base : Set M)) (n := n)) T a = 0 := by
  simp [repLocalE, Bounded.Rep.zero]

theorem repLocalE_add {P : Polynomial ℤ} {n : ℕ}
    (R R' : Bounded.Rep (M := M) (S.base : Set M) n) (T : RootedLocalField P)
    (a : Fin n → T.toPointedLocalField.carrier) :
    repLocalE hc ϖ θ hθ S hS (R.add R') T a =
      repLocalE hc ϖ θ hθ S hS R T a + repLocalE hc ϖ θ hθ S hS R' T a := by
  simp only [repLocalE, Bounded.Rep.add, List.map_append, List.sum_append]
  ring

theorem repLocalE_opp {P : Polynomial ℤ} {n : ℕ}
    (R : Bounded.Rep (M := M) (S.base : Set M) n) (T : RootedLocalField P)
    (a : Fin n → T.toPointedLocalField.carrier) :
    repLocalE hc ϖ θ hθ S hS R.opp T a = -repLocalE hc ϖ θ hθ S hS R T a := by
  simp only [repLocalE, Bounded.Rep.opp]
  ring

private theorem list_sum_get_E {T B : Type*} [AddCommMonoid B] (l : List T) (v : T → B) :
    (∑ i : Fin l.length, v l[↑i]) = (l.map v).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l v)

private def repHomAt {T : Set M} {n : ℕ} (R : Bounded.Rep (M := M) T n) :
    Fin (R.pos.length + R.neg.length) → Bounded.HomRep (M := M) T n :=
  Fin.addCases (motive := fun _ => Bounded.HomRep (M := M) T n)
    (fun j => R.pos[↑j]) (fun j => R.neg[↑j])

private def repSignAt (pLen nLen : ℕ) : Fin (pLen + nLen) → ℤ :=
  Fin.addCases (motive := fun _ => ℤ) (fun _ => 1) (fun _ => -1)

private theorem repSignAt_eq (pLen nLen : ℕ) (i : Fin (pLen + nLen)) :
    repSignAt pLen nLen i = 1 ∨ repSignAt pLen nLen i = -1 := by
  refine Fin.addCases (motive := fun j => repSignAt pLen nLen j = 1 ∨ repSignAt pLen nLen j = -1)
    ?_ ?_ i
  · intro j; exact Or.inl (by simp [repSignAt])
  · intro j; exact Or.inr (by simp [repSignAt])

private theorem repHomAt_left {T : Set M} {n : ℕ} (R : Bounded.Rep (M := M) T n)
    (j : Fin R.pos.length) :
    repHomAt R (Fin.castAdd R.neg.length j) = R.pos[↑j] :=
  Fin.addCases_left j

private theorem repHomAt_right {T : Set M} {n : ℕ} (R : Bounded.Rep (M := M) T n)
    (j : Fin R.neg.length) :
    repHomAt R (Fin.natAdd R.pos.length j) = R.neg[↑j] :=
  Fin.addCases_right j

private theorem repHomAt_sum {T : Set M} {n : ℕ} {B : Type*} [Ring B]
    (R : Bounded.Rep (M := M) T n) (v : Bounded.HomRep (M := M) T n → B) :
    (∑ i : Fin (R.pos.length + R.neg.length),
        (repSignAt R.pos.length R.neg.length i : B) * v (repHomAt R i)) =
      (R.pos.map v).sum - (R.neg.map v).sum := by
  rw [Fin.sum_univ_add]
  have hL : ∀ j : Fin R.pos.length,
      (repSignAt R.pos.length R.neg.length (Fin.castAdd R.neg.length j) : B) *
          v (repHomAt R (Fin.castAdd R.neg.length j)) = v R.pos[↑j] := fun j => by
    rw [repHomAt_left]
    simp [repSignAt]
  have hR : ∀ j : Fin R.neg.length,
      (repSignAt R.pos.length R.neg.length (Fin.natAdd R.pos.length j) : B) *
          v (repHomAt R (Fin.natAdd R.pos.length j)) = -v R.neg[↑j] := fun j => by
    rw [repHomAt_right]
    simp [repSignAt]
  simp_rw [hL, hR, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rw [list_sum_get_E R.pos v, list_sum_get_E R.neg v]

/-- Pack a representative `R` over `𝕊_{E,ϖ}` into a `KRCFamily 1 n` whose single `VF` parameter
is the root `ϑ`, using `codeOfE`. -/
def repToKRCFamily {n : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) n) : KRCFamily 1 n where
  r := R.pos.length + R.neg.length
  k := fun i => (repHomAt R i).1
  ε := repSignAt R.pos.length R.neg.length
  hε := repSignAt_eq R.pos.length R.neg.length
  code := fun i => codeOfE hc ϖ θ hθ S hS (repHomAt R i).2
  qf := fun i => (codeOfE_spec hc ϖ θ hθ S hS (repHomAt R i).2).1

/-- Pointwise identity between `KRCFamily.loc` of `repToKRCFamily R` at `![T.theta]` and
`repLocalE R T`. -/
theorem repToKRCFamily_loc {P : Polynomial ℤ} {n : ℕ}
    (R : Bounded.Rep (M := M) (S.base : Set M) n) (T : RootedLocalField P)
    (a : Fin n → T.toPointedLocalField.carrier) :
    (repToKRCFamily hc ϖ θ hθ S hS R).loc T.toPointedLocalField ![T.theta] a =
      repLocalE hc ϖ θ hθ S hS R T a := by
  unfold KRCFamily.loc repToKRCFamily
  simp only [mul_assoc]
  exact repHomAt_sum R (fun X => homLocalE hc ϖ θ hθ S hS X T a)

/-- `repToKRCFamily R` represents `Quotient.mk _ R` at `![⟨θ, hθ⟩]` over `fourierSetting hc S`. -/
theorem repToKRCFamily_representsAt {n : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) n) :
    (repToKRCFamily hc ϖ θ hθ S hS R).RepresentsAt hc ϖ ![⟨θ, hθ⟩]
      (fourierSetting hc S) (Quotient.mk _ R) := by
  let H := repToKRCFamily hc ϖ θ hθ S hS R
  refine ⟨fun i => (repHomAt R i).2, ?_, ?_⟩
  · refine Setting.Fun.ext fun a => ?_
    have hsum := signedRep_sum H.k H.ε (fun i => (repHomAt R i).2) H.hε
      (fun W => Bounded.valueAt hc (ModelValueGroup M) W.2 a)
    change ((signedRep H.k H.ε (fun i => (repHomAt R i).2)).pos.map
        (fun W => Bounded.valueAt hc (ModelValueGroup M) W.2 a)).sum -
      ((signedRep H.k H.ε (fun i => (repHomAt R i).2)).neg.map
        (fun W => Bounded.valueAt hc (ModelValueGroup M) W.2 a)).sum =
      R.value hc (ModelValueGroup M) a
    rw [hsum]
    exact repHomAt_sum R (fun X => Bounded.valueAt hc (ModelValueGroup M) X.2 a)
  · intro i C hC
    rw [vfAssign_one]
    exact (codeOfE_spec hc ϖ θ hθ S hS (repHomAt R i).2).2.extObj hc ϖ
      (subset_refl (S.base : Set M)) hC

end CodesAndRepLocalE

section CodeIndepE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hU hθ hS in
private theorem fibre_volL_compare_E {n k : ℕ}
    (X : DiamondCategory.VFObject (S.base : Set M) (n + k))
    (c c' : VFCode 1 0 (n + k)) (hc₁ : c.IsQF) (hc₂ : c'.IsQF)
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
      (Corollary727.forgetMVF S.toGammaGroundContext hc X))
    (hc'X : c'.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ a : Fin n → T.toPointedLocalField.carrier,
        (paramFibreCode c).volL T.toPointedLocalField (Fin.append ![T.theta] a) Fin.elim0 < ⊤ ∧
        (paramFibreCode c').volL T.toPointedLocalField (Fin.append ![T.theta] a) Fin.elim0 < ⊤ ∧
        (paramFibreCode c).volL T.toPointedLocalField (Fin.append ![T.theta] a) Fin.elim0 =
          (paramFibreCode c').volL T.toPointedLocalField (Fin.append ![T.theta] a) Fin.elim0 := by
  let signs : Fin 2 → ℤ := ![1, -1]
  let codes : Fin 2 → VFCode 1 0 (n + k) := ![c, c']
  have hsigns : ∀ i, signs i = 1 ∨ signs i = -1 := fun i => by fin_cases i <;> simp [signs]
  have hcodes : ∀ i, (codes i).IsQF := fun i => by fin_cases i <;> assumption
  have hrealizes : ∀ i, (codes i).RealizesIn hc S.toGammaGroundContext.base ϖ
      (Sum.elim ![θ] Fin.elim0) (Corollary727.forgetMVF S.toGammaGroundContext hc X) :=
    fun i => by fin_cases i <;> assumption
  obtain ⟨N, hN⟩ := bridge_fixed_E hc D ϖ θ hU hθ S hS ⊤ BoundedFormula.IsQF.top
    (fun _ => k) signs hsigns (fun _ => X) codes hcodes hrealizes (by
      intro b _
      simp [Fin.sum_univ_two, signs])
  refine ⟨N, fun T hT a => ?_⟩
  obtain ⟨hfinite, hsum⟩ := hN T hT a (by simp [PointedLocalField.HoldsAt, Holds])
  have h₁ : (paramFibreCode c).volL T.toPointedLocalField (Fin.append ![T.theta] a) Fin.elim0 < ⊤ :=
    hfinite 0
  have h₂ : (paramFibreCode c').volL T.toPointedLocalField (Fin.append ![T.theta] a) Fin.elim0 < ⊤ :=
    hfinite 1
  have hq : 0 < qInvSqrt T.toPointedLocalField.carrier ^ k := by
    apply pow_pos
    exact Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (Nat.zero_lt_one.trans (one_lt_q T.toPointedLocalField.carrier))) _
  have he : qInvSqrt T.toPointedLocalField.carrier ^ k *
        ((paramFibreCode c).volL T.toPointedLocalField (Fin.append ![T.theta] a) Fin.elim0).toReal =
      qInvSqrt T.toPointedLocalField.carrier ^ k *
        ((paramFibreCode c').volL T.toPointedLocalField (Fin.append ![T.theta] a) Fin.elim0).toReal := by
    apply sub_eq_zero.mp
    simpa [Fin.sum_univ_two, signs, codes, sub_eq_add_neg] using hsum
  exact ⟨h₁, h₂, (ENNReal.toReal_eq_toReal_iff' h₁.ne h₂.ne).mp (mul_left_cancel₀ hq.ne' he)⟩

include hU hθ hS in
/-- The fibre volumes of a one-parameter quantifier-free code of a bounded object over `𝕊_{E,ϖ}`
are uniformly finite for `p_T > N` (with `N` independent of the roots `ϑ_T` and the point `a`). -/
theorem fibre_volL_finite_E {n k : ℕ}
    (X : DiamondCategory.VFObject (S.base : Set M) (n + k))
    (c : VFCode 1 0 (n + k)) (hcq : c.IsQF)
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ a : Fin n → T.toPointedLocalField.carrier,
        (paramFibreCode c).volL T.toPointedLocalField (Fin.append ![T.theta] a) Fin.elim0 < ⊤ := by
  obtain ⟨N, hN⟩ := fibre_volL_compare_E hc D ϖ θ hU hθ S hS X c c hcq hcq hcX hcX
  exact ⟨N, fun T hT a => (hN T hT a).1⟩

include hU hθ hS in
/-- **Remark 6.1 (1), Corollary 3.4 (code independence over `𝕊_{E,ϖ}`)**:
two one-parameter quantifier-free codes of the same object over `𝕊_{E,ϖ}` have the same fibre
volumes for `p_T > N`, with a single `N` independent of the choice of roots `ϑ_T` and of `a`. -/
theorem fibre_volL_code_indep_E {n k : ℕ}
    (X : DiamondCategory.VFObject (S.base : Set M) (n + k))
    (c c' : VFCode 1 0 (n + k)) (hc₁ : c.IsQF) (hc₂ : c'.IsQF)
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
      (Corollary727.forgetMVF S.toGammaGroundContext hc X))
    (hc'X : c'.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ a : Fin n → T.toPointedLocalField.carrier,
        (paramFibreCode c).volL T.toPointedLocalField (Fin.append ![T.theta] a) Fin.elim0 =
          (paramFibreCode c').volL T.toPointedLocalField (Fin.append ![T.theta] a) Fin.elim0 := by
  obtain ⟨N, hN⟩ := fibre_volL_compare_E hc D ϖ θ hU hθ S hS X c c' hc₁ hc₂ hcX hc'X
  exact ⟨N, fun T hT a => (hN T hT a).2.2⟩

end CodeIndepE

/-! ### Corollary 3.4 for definable families over `𝕊_{E,ϖ}` -/

section FamiliesE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (1) for families over `𝕊_{E,ϖ}`, independence**:
two definable families of representatives of the same family of functions over `𝕊_{E,ϖ}⟨b⟩` have
the same local values for `p_T > N`, with one bound `N` independent of the roots `ϑ_T`, parameters
`b ∈ C(T)`, and arguments `a`. -/
theorem corollary_3_4_1_family_indep_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun n) (H H' : KRCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hH' : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H'.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∀ a : Fin n → T.toPointedLocalField.carrier,
          H.loc T.toPointedLocalField (Fin.append ![T.theta] b) a =
            H'.loc T.toPointedLocalField (Fin.append ![T.theta] b) a := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := Section3.corollary_3_4_1_family_indep hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootGuard_isQF D.P hγ) (rootConjFun hc D ϖ θ hU hθ S hS f) H H'
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ f H' hH' c hcG)
  exact ⟨N, fun T hT b hb a => hN T.toPointedLocalField hT (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb) a⟩

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (1) for families over `𝕊_{E,ϖ}`, ring operations**:
sums and products of definable families over `𝕊_{E,ϖ}⟨b⟩` specialize to sums and products for
`p_T > N`, uniformly in the roots `ϑ_T`, parameters `b ∈ C(T)`, and arguments `a`. -/
theorem corollary_3_4_1_family_ring_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (f g : (b : Fin p → VF M) → (settingAtE hc S b).Fun n) (H G Hs Hm : KRCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hG : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (g b))
    (hHs : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Hs.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b + g b))
    (hHm : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Hm.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b * g b)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∀ a : Fin n → T.toPointedLocalField.carrier,
          Hs.loc T.toPointedLocalField (Fin.append ![T.theta] b) a =
            H.loc T.toPointedLocalField (Fin.append ![T.theta] b) a +
              G.loc T.toPointedLocalField (Fin.append ![T.theta] b) a ∧
          Hm.loc T.toPointedLocalField (Fin.append ![T.theta] b) a =
            H.loc T.toPointedLocalField (Fin.append ![T.theta] b) a *
              G.loc T.toPointedLocalField (Fin.append ![T.theta] b) a := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := Section3.corollary_3_4_1_family_ring hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjFun hc D ϖ θ hU hθ S hS f) (rootConjFun hc D ϖ θ hU hθ S hS g) H G Hs Hm
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ g G hG c hcG)
    (fun c hcG => by
      have hcRoot := ((holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG).1
      rw [← rootConjFun_add hc D ϖ θ hU hθ S hS f g c hcRoot]
      exact rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ (fun b => f b + g b) Hs hHs c hcG)
    (fun c hcG => by
      have hcRoot := ((holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG).1
      rw [← rootConjFun_mul hc D ϖ θ hU hθ S hS f g c hcRoot]
      exact rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ (fun b => f b * g b) Hm hHm c hcG)
  exact ⟨N, fun T hT b hb a => hN T.toPointedLocalField hT (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb) a⟩

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) for families over `𝕊_{E,ϖ}`, partial integration**:
integrating the last `m` coordinates specializes to `∫_{T^m} H_T(ϑ_T, b, (a, y)) dy` for `p_T > N`,
uniformly in the roots `ϑ_T`, parameters `b ∈ C(T)`, and `a`. -/
theorem corollary_3_4_2_family_E {p n m : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (H : KRCFamily (1 + p) (n + m))
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      ∃ f : (settingAtE hc S b).Fun (n + m),
        H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) f) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∀ a : Fin n → T.toPointedLocalField.carrier,
          H.pint.loc T.toPointedLocalField (Fin.append ![T.theta] b) a =
            ∫ y, H.loc T.toPointedLocalField (Fin.append ![T.theta] b) (Fin.append a y)
              ∂(dxMeasure T.toPointedLocalField.carrier m) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := Section3.corollary_3_4_2_family hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootGuard_isQF D.P hγ) H (fun c hcG => by
      obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
      have hγ' := (rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ
      obtain ⟨f, hf⟩ := hH (rootConjTail D ϖ θ hU hθ S c hcRoot) hγ'
      refine ⟨transportSettingFun (rootConjAut D ϖ θ hU hθ S c hcRoot)
        (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot) f, ?_⟩
      have hrep := hf.transport hc ϖ (rootConjAut D ϖ θ hU hθ S c hcRoot)
        (rootConjAut_ϖ D ϖ θ hU hθ S c hcRoot) (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
      rwa [rootConj_append D ϖ θ hU hθ S c hcRoot] at hrep)
  exact ⟨N, fun T hT b hb a => hN T.toPointedLocalField hT (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb) a⟩

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) for families over `𝕊_{E,ϖ}`, `pr_E` (`prPerm`)**:
for any coordinate permutation `σ`, a definable family `G` representing `Fun.prPerm σ (f b)` over
`𝕊_{E,ϖ}⟨b⟩` specializes to `a ↦ ∫_{T^m} H_T(ϑ_T, b, (a, y) ∘ σ⁻¹) dy` for `p_T > N`, uniformly in
the roots `ϑ_T`, parameters `b ∈ C(T)`, and `a`. -/
theorem corollary_3_4_2_family_prPerm_E {p n m : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (σ : Equiv.Perm (Fin (n + m)))
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun (n + m))
    (H : KRCFamily (1 + p) (n + m)) (G : KRCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hG : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (Setting.Fun.prPerm (settingAtE hc S b) σ (f b))) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∀ a : Fin n → T.toPointedLocalField.carrier,
          G.loc T.toPointedLocalField (Fin.append ![T.theta] b) a =
            ∫ y, H.loc T.toPointedLocalField (Fin.append ![T.theta] b) ((Fin.append a y) ∘ σ.symm)
              ∂(dxMeasure T.toPointedLocalField.carrier m) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := Section3.corollary_3_4_2_family_prPerm hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootGuard_isQF D.P hγ) σ (rootConjFun hc D ϖ θ hU hθ S hS f) H G
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => by
      have hcRoot := ((holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG).1
      rw [← rootConjFun_prPerm hc D ϖ θ hU hθ S hS σ f c hcRoot]
      exact rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ
        (fun b => Setting.Fun.prPerm (settingAtE hc S b) σ (f b)) G hG c hcG)
  exact ⟨N, fun T hT b hb a => hN T.toPointedLocalField hT (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb) a⟩

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) for families over `𝕊_{E,ϖ}`, full integral**:
for `A_b = {a | α(ϑ, b, a)}` with `α` quantifier-free and `f b ∈ fn(A_b, KRC)` over `𝕊_{E,ϖ}⟨b⟩`,
a family `J` of representatives of functions `g b` on `VF⁰` with `∫ g b = ∫ f b` specializes to
`∫_{A_b(T)} H_T(ϑ_T, b, a) dx` for `p_T > N`, uniformly in the roots `ϑ_T` and parameters `b ∈ C(T)`. -/
theorem corollary_3_4_2_family_integral_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin ((1 + p) + n) ⊕ Fin 0)) (hα : α.IsQF)
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun n)
    (hf : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Setting.Fun.InsideOn (settingAtE hc S b)
        {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) a))} (f b))
    (g : (b : Fin p → VF M) → (settingAtE hc S b).Fun 0)
    (hg : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Setting.Fun.integral (settingAtE hc S b) (g b) = Setting.Fun.integral (settingAtE hc S b) (f b))
    (H : KRCFamily (1 + p) n) (J : KRCFamily (1 + p) 0)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hJ : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      J.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (g b)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        J.loc T.toPointedLocalField (Fin.append ![T.theta] b) Fin.elim0 =
          ∫ a in {a : Fin n → T.toPointedLocalField.carrier |
              T.toPointedLocalField.HoldsAt α (Fin.append (Fin.append ![T.theta] b) a) Fin.elim0},
            H.loc T.toPointedLocalField (Fin.append ![T.theta] b) a
              ∂(dxMeasure T.toPointedLocalField.carrier n) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := Section3.corollary_3_4_2_family_integral hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootGuard_isQF D.P hγ) α hα
    (rootConjFun hc D ϖ θ hU hθ S hS f)
    (fun c hcG => by
      obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
      exact rootConjFun_insideOn hc D ϖ θ hU hθ S hS α f c hcRoot
        (hf _ ((rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ)))
    (rootConjFun hc D ϖ θ hU hθ S hS g)
    (fun c hcG => by
      obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
      rw [rootConjFun_of_root hc D ϖ θ hU hθ S hS g c hcRoot,
        rootConjFun_of_root hc D ϖ θ hU hθ S hS f c hcRoot,
        transportSettingFun_integral, transportSettingFun_integral,
        hg _ ((rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ)])
    H J
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ g J hJ c hcG)
  exact ⟨N, fun T hT b hb => hN T.toPointedLocalField hT (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb)⟩

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (3) for families over `𝕊_{E,ϖ}`, affine substitutions**:
for affine maps `φ_b(x) = M(b) x + w(b)` with coefficients definable over `𝕊_{E,ϖ}⟨b⟩` given by
quantifier-free graphs `μ_{ij}`, `ν_j` (first variable the root `ϑ`), a family `H'` representing
`f_b ∘ φ_b⁻¹` specializes to `f_{b, T} ∘ φ_{b, T}⁻¹` for `p_T > N`, uniformly in the roots `ϑ_T`,
parameters `b ∈ C(T)`, and `x`. -/
theorem corollary_3_4_3_family_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (Mat : (b : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (w : (b : Fin p → VF M) → Fin n → VF M)
    (hMat : ∀ b i j, ((Mat b) i j).val ∈ ((settingAtE hc S b).C.base : Set M))
    (hw : ∀ b j, (w b j).val ∈ ((settingAtE hc S b).C.base : Set M))
    (hdet : ∀ b, (Mat b).det ≠ 0)
    (μ : Fin n → Fin n → LRVpt.Formula (Fin ((1 + p) + 1) ⊕ Fin 0))
    (ν : Fin n → LRVpt.Formula (Fin ((1 + p) + 1) ⊕ Fin 0))
    (hμq : ∀ i j, (μ i j).IsQF) (hνq : ∀ j, (ν j).IsQF)
    (hμ : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      ∀ i j (z : VF M), Holds ϖ (μ i j) (vfAssign (Fin.snoc (Fin.append ![⟨θ, hθ.iVF⟩] b) z)) ↔
        z = Mat b i j)
    (hν : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      ∀ j (z : VF M), Holds ϖ (ν j) (vfAssign (Fin.snoc (Fin.append ![⟨θ, hθ.iVF⟩] b) z)) ↔
        z = w b j)
    (MT : ∀ T : RootedLocalField D.P,
      (Fin p → T.toPointedLocalField.carrier) → Matrix (Fin n) (Fin n) T.toPointedLocalField.carrier)
    (wT : ∀ T : RootedLocalField D.P,
      (Fin p → T.toPointedLocalField.carrier) → Fin n → T.toPointedLocalField.carrier)
    (hMT : ∀ᶠ T in largePE D.P, ∀ b : Fin p → T.toPointedLocalField.carrier,
      T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
      ∀ i j (z : T.toPointedLocalField.carrier),
        T.toPointedLocalField.HoldsAt (μ i j) (Fin.snoc (Fin.append ![T.theta] b) z) Fin.elim0 ↔
          z = MT T b i j)
    (hwT : ∀ᶠ T in largePE D.P, ∀ b : Fin p → T.toPointedLocalField.carrier,
      T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
      ∀ j (z : T.toPointedLocalField.carrier),
        T.toPointedLocalField.HoldsAt (ν j) (Fin.snoc (Fin.append ![T.theta] b) z) Fin.elim0 ↔
          z = wT T b j)
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun n) (H H' : KRCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hH' : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H'.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (Setting.Fun.affine (settingAtE hc S b) (Mat b) (hMat b) (hdet b) (w b) (hw b) (f b))) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∀ x : Fin n → T.toPointedLocalField.carrier,
          H'.loc T.toPointedLocalField (Fin.append ![T.theta] b) (MT T b *ᵥ x + wT T b) =
            H.loc T.toPointedLocalField (Fin.append ![T.theta] b) x := by
  let S₀ := pointedBaseOf hc ϖ hU S
  let ML (L : PointedLocalField) (c : Fin (1 + p) → L.carrier) : Matrix (Fin n) (Fin n) L.carrier :=
    if h : D.P.eval₂ (Int.castRingHom L.carrier) (c 0) = 0 then
      MT ⟨L, c 0, h⟩ (fun j => c (Fin.natAdd 1 j))
    else 1
  let wL (L : PointedLocalField) (c : Fin (1 + p) → L.carrier) : Fin n → L.carrier :=
    if h : D.P.eval₂ (Int.castRingHom L.carrier) (c 0) = 0 then
      wT ⟨L, c 0, h⟩ (fun j => c (Fin.natAdd 1 j))
    else 0
  have hML : ∀ᶠ L in largeP, ∀ c : Fin (1 + p) → L.carrier,
      L.HoldsAt (rootGuard D.P γ) c Fin.elim0 → ∀ i j (z : L.carrier),
        L.HoldsAt (μ i j) (Fin.snoc c z) Fin.elim0 ↔ z = ML L c i j := by
    obtain ⟨N₁, hN₁⟩ := (eventually_largePE_iff _).mp hMT
    refine (eventually_largeP_iff _).mpr ⟨N₁, fun L hL c hcL i j z => ?_⟩
    obtain ⟨hroot, hcγ⟩ := (holdsAt_rootGuard_iff L D.P γ c).mp hcL
    have hcEq := append_head_tail c
    rw [← hcEq] at hcγ ⊢
    have hT := hN₁ ⟨L, c 0, hroot⟩ hL (fun j => c (Fin.natAdd 1 j)) hcγ i j z
    refine hT.trans ?_
    simp only [ML, hcEq, dite_eq_left hroot]
  have hwL : ∀ᶠ L in largeP, ∀ c : Fin (1 + p) → L.carrier,
      L.HoldsAt (rootGuard D.P γ) c Fin.elim0 → ∀ j (z : L.carrier),
        L.HoldsAt (ν j) (Fin.snoc c z) Fin.elim0 ↔ z = wL L c j := by
    obtain ⟨N₂, hN₂⟩ := (eventually_largePE_iff _).mp hwT
    refine (eventually_largeP_iff _).mpr ⟨N₂, fun L hL c hcL j z => ?_⟩
    obtain ⟨hroot, hcγ⟩ := (holdsAt_rootGuard_iff L D.P γ c).mp hcL
    have hcEq := append_head_tail c
    rw [← hcEq] at hcγ ⊢
    have hT := hN₂ ⟨L, c 0, hroot⟩ hL (fun j => c (Fin.natAdd 1 j)) hcγ j z
    refine hT.trans ?_
    simp only [wL, hcEq, dite_eq_left hroot]
  obtain ⟨N, hN⟩ := Section3.corollary_3_4_3_family hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjMat D ϖ θ hU hθ S Mat) (rootConjVec D ϖ θ hU hθ S w)
    (rootConjMat_mem hc D ϖ θ hU hθ S hS Mat hMat)
    (rootConjVec_mem hc D ϖ θ hU hθ S hS w hw)
    (rootConjMat_det_ne_zero D ϖ θ hU hθ S Mat hdet)
    μ ν hμq hνq
    (rootConjMat_graph D ϖ θ hU hθ S γ Mat μ hμ)
    (rootConjVec_graph D ϖ θ hU hθ S γ w ν hν)
    ML wL hML hwL
    (rootConjFun hc D ϖ θ hU hθ S hS f) H H'
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => by
      have hcRoot := ((holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG).1
      rw [← rootConjFun_affine hc D ϖ θ hU hθ S hS Mat w hMat hw hdet f c hcRoot]
      exact rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ
        (fun b => Setting.Fun.affine (settingAtE hc S b) (Mat b) (hMat b) (hdet b) (w b) (hw b) (f b))
        H' hH' c hcG)
  refine ⟨N, ?_⟩
  rintro ⟨L, θT, hθT⟩ hT b hb x
  have hspec := hN L hT (Fin.append ![θT] b)
    ((holdsAt_rootGuard_rooted_iff ⟨L, θT, hθT⟩ γ b).mpr hb) x
  have h0 : Fin.append ![θT] b (0 : Fin (1 + p)) = θT := by
    have : (0 : Fin (1 + p)) = Fin.castAdd p (0 : Fin 1) := rfl
    rw [this, Fin.append_left]; rfl
  have htail : (fun j : Fin p => Fin.append ![θT] b (Fin.natAdd 1 j)) = b :=
    funext fun j => Fin.append_right ![θT] b j
  have hroot : D.P.eval₂ (Int.castRingHom L.carrier) (Fin.append ![θT] b 0) = 0 := h0.symm ▸ hθT
  have hsub : (⟨Fin.append ![θT] b 0, hroot⟩ :
      {r : L.carrier // D.P.eval₂ (Int.castRingHom L.carrier) r = 0}) = ⟨θT, hθT⟩ :=
    Subtype.ext h0
  have hMTeq : ML L (Fin.append ![θT] b) = MT ⟨L, θT, hθT⟩ b := by
    unfold ML
    rw [dite_eq_left hroot, htail]
    let f : {r : L.carrier // D.P.eval₂ (Int.castRingHom L.carrier) r = 0} →
        Matrix (Fin n) (Fin n) L.carrier := fun y => MT ⟨L, y.1, y.2⟩ b
    exact congrArg f hsub
  have hwTeq : wL L (Fin.append ![θT] b) = wT ⟨L, θT, hθT⟩ b := by
    unfold wL
    rw [dite_eq_left hroot, htail]
    let f : {r : L.carrier // D.P.eval₂ (Int.castRingHom L.carrier) r = 0} →
        (Fin n → L.carrier) := fun y => wT ⟨L, y.1, y.2⟩ b
    exact congrArg f hsub
  rwa [hMTeq, hwTeq] at hspec

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (3) for families over `𝕊_{E,ϖ}`, the Jacobian**:
for matrices `M(b) ∈ GL_n(VF(𝕊_{E,ϖ}⟨b⟩))` given by quantifier-free graphs `μ_{ij}` (first variable
the root `ϑ`), a family `J` of representatives of functions on `VF⁰` with integral `[v(det M(b))]_0`
specializes to `|det M_T(b)|_T` for `p_T > N`, uniformly in the roots `ϑ_T` and parameters `b ∈ C(T)`. -/
theorem corollary_3_4_3_family_jac_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (Mat : (b : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ b i j, ((Mat b) i j).val ∈ ((settingAtE hc S b).C.base : Set M))
    (hdet : ∀ b, (Mat b).det ≠ 0)
    (μ : Fin n → Fin n → LRVpt.Formula (Fin ((1 + p) + 1) ⊕ Fin 0)) (hμq : ∀ i j, (μ i j).IsQF)
    (hμ : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      ∀ i j (z : VF M), Holds ϖ (μ i j) (vfAssign (Fin.snoc (Fin.append ![⟨θ, hθ.iVF⟩] b) z)) ↔
        z = Mat b i j)
    (MT : ∀ T : RootedLocalField D.P,
      (Fin p → T.toPointedLocalField.carrier) → Matrix (Fin n) (Fin n) T.toPointedLocalField.carrier)
    (hMT : ∀ᶠ T in largePE D.P, ∀ b : Fin p → T.toPointedLocalField.carrier,
      T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
      ∀ i j (z : T.toPointedLocalField.carrier),
        T.toPointedLocalField.HoldsAt (μ i j) (Fin.snoc (Fin.append ![T.theta] b) z) Fin.elim0 ↔
          z = MT T b i j)
    (g : (b : Fin p → VF M) → (settingAtE hc S b).Fun 0)
    (hg : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Setting.Fun.integral (settingAtE hc S b) (g b) =
        (settingAtE hc S b).jac (Mat b).det (hdet b) ((settingAtE hc S b).det_mem (Mat b) (hMat b)))
    (J : KRCFamily (1 + p) 0)
    (hJ : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      J.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (g b)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        J.loc T.toPointedLocalField (Fin.append ![T.theta] b) Fin.elim0 =
          absR T.toPointedLocalField.carrier (MT T b).det := by
  let S₀ := pointedBaseOf hc ϖ hU S
  let ML (L : PointedLocalField) (c : Fin (1 + p) → L.carrier) : Matrix (Fin n) (Fin n) L.carrier :=
    if h : D.P.eval₂ (Int.castRingHom L.carrier) (c 0) = 0 then
      MT ⟨L, c 0, h⟩ (fun j => c (Fin.natAdd 1 j))
    else 1
  have hML : ∀ᶠ L in largeP, ∀ c : Fin (1 + p) → L.carrier,
      L.HoldsAt (rootGuard D.P γ) c Fin.elim0 → ∀ i j (z : L.carrier),
        L.HoldsAt (μ i j) (Fin.snoc c z) Fin.elim0 ↔ z = ML L c i j := by
    obtain ⟨N₁, hN₁⟩ := (eventually_largePE_iff _).mp hMT
    refine (eventually_largeP_iff _).mpr ⟨N₁, fun L hL c hcL i j z => ?_⟩
    obtain ⟨hroot, hcγ⟩ := (holdsAt_rootGuard_iff L D.P γ c).mp hcL
    have hcEq := append_head_tail c
    rw [← hcEq] at hcγ ⊢
    have hT := hN₁ ⟨L, c 0, hroot⟩ hL (fun j => c (Fin.natAdd 1 j)) hcγ i j z
    refine hT.trans ?_
    simp only [ML, hcEq, dite_eq_left hroot]
  obtain ⟨N, hN⟩ := Section3.corollary_3_4_3_family_jac hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjMat D ϖ θ hU hθ S Mat)
    (rootConjMat_mem hc D ϖ θ hU hθ S hS Mat hMat)
    (rootConjMat_det_ne_zero D ϖ θ hU hθ S Mat hdet)
    μ hμq
    (rootConjMat_graph D ϖ θ hU hθ S γ Mat μ hμ)
    ML hML
    (rootConjFun hc D ϖ θ hU hθ S hS g)
    (fun c hcG => by
      obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
      rw [rootConjFun_of_root hc D ϖ θ hU hθ S hS g c hcRoot,
        transportSettingFun_integral,
        hg _ ((rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ)]
      exact rootConj_jac hc D ϖ θ hU hθ S hS Mat hMat hdet c hcRoot)
    J
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ g J hJ c hcG)
  refine ⟨N, ?_⟩
  rintro ⟨L, θT, hθT⟩ hT b hb
  have hspec := hN L hT (Fin.append ![θT] b)
    ((holdsAt_rootGuard_rooted_iff ⟨L, θT, hθT⟩ γ b).mpr hb)
  have h0 : Fin.append ![θT] b (0 : Fin (1 + p)) = θT := by
    have : (0 : Fin (1 + p)) = Fin.castAdd p (0 : Fin 1) := rfl
    rw [this, Fin.append_left]; rfl
  have htail : (fun j : Fin p => Fin.append ![θT] b (Fin.natAdd 1 j)) = b :=
    funext fun j => Fin.append_right ![θT] b j
  have hroot : D.P.eval₂ (Int.castRingHom L.carrier) (Fin.append ![θT] b 0) = 0 := h0.symm ▸ hθT
  have hsub : (⟨Fin.append ![θT] b 0, hroot⟩ :
      {r : L.carrier // D.P.eval₂ (Int.castRingHom L.carrier) r = 0}) = ⟨θT, hθT⟩ :=
    Subtype.ext h0
  have hMTeq : ML L (Fin.append ![θT] b) = MT ⟨L, θT, hθT⟩ b := by
    unfold ML
    rw [dite_eq_left hroot, htail]
    let f : {r : L.carrier // D.P.eval₂ (Int.castRingHom L.carrier) r = 0} →
        Matrix (Fin n) (Fin n) L.carrier := fun y => MT ⟨L, y.1, y.2⟩ b
    exact congrArg f hsub
  rwa [hMTeq] at hspec

/-! #### Closure of definable families over `𝕊_{E,ϖ}` under the Corollary 3.4 operations -/

include hU hS in
/-- **Sums and products of definable families over `𝕊_{E,ϖ}⟨b⟩`** are definable families. -/
theorem KRCFamily.exists_add_mul_E {p n : ℕ} (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0))
    (f g : (b : Fin p → VF M) → (settingAtE hc S b).Fun n) (H G : KRCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hG : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (g b)) :
    ∃ Hs Hm : KRCFamily (1 + p) n,
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        Hs.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b + g b)) ∧
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        Hm.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b * g b)) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨Hs, Hm, hHs, hHm⟩ := Section3.KRCFamily.exists_add_mul hc ϖ S₀ (rootGuard D.P γ)
    (rootConjFun hc D ϖ θ hU hθ S hS f) (rootConjFun hc D ϖ θ hU hθ S hS g) H G
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ g G hG c hcG)
  refine ⟨Hs, Hm, fun b hb => ?_, fun b hb => ?_⟩
  · let c := Fin.append ![⟨θ, hθ.iVF⟩] b
    have hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c) :=
      (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mpr ⟨holds_rootFormula_append hθ b, hb⟩
    have hEq : (FirstOrder.Language.Equiv.refl LRV M) ''
        ((settingAt hc S₀ c).C.base : Set M) = ((settingAtE hc S b).C.base : Set M) := by
      rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
    have hrep := (hHs c hcG).transport hc ϖ (FirstOrder.Language.Equiv.refl LRV M) rfl hEq
    have hback : transportSettingFun (FirstOrder.Language.Equiv.refl LRV M) hEq
        (rootConjFun hc D ϖ θ hU hθ S hS f c + rootConjFun hc D ϖ θ hU hθ S hS g c) = f b + g b := by
      rw [transportSettingFun_add, transportBack_rootConjFun_at_θ hc D ϖ θ hU hθ S hS f b,
        transportBack_rootConjFun_at_θ hc D ϖ θ hU hθ S hS g b]
    rwa [hback] at hrep
  · let c := Fin.append ![⟨θ, hθ.iVF⟩] b
    have hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c) :=
      (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mpr ⟨holds_rootFormula_append hθ b, hb⟩
    have hEq : (FirstOrder.Language.Equiv.refl LRV M) ''
        ((settingAt hc S₀ c).C.base : Set M) = ((settingAtE hc S b).C.base : Set M) := by
      rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
    have hrep := (hHm c hcG).transport hc ϖ (FirstOrder.Language.Equiv.refl LRV M) rfl hEq
    have hback : transportSettingFun (FirstOrder.Language.Equiv.refl LRV M) hEq
        (rootConjFun hc D ϖ θ hU hθ S hS f c * rootConjFun hc D ϖ θ hU hθ S hS g c) = f b * g b := by
      rw [transportSettingFun_mul, transportBack_rootConjFun_at_θ hc D ϖ θ hU hθ S hS f b,
        transportBack_rootConjFun_at_θ hc D ϖ θ hU hθ S hS g b]
    rwa [hback] at hrep

include hU hS in
/-- **`pr_E` (`Fun.prPerm`) of a definable family over `𝕊_{E,ϖ}⟨b⟩`** is a definable family. -/
theorem KRCFamily.exists_prPerm_E {p n m : ℕ} (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0))
    (σ : Equiv.Perm (Fin (n + m)))
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun (n + m)) (H : KRCFamily (1 + p) (n + m))
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    ∃ G : KRCFamily (1 + p) n, ∀ b : Fin p → VF M,
      Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (Setting.Fun.prPerm (settingAtE hc S b) σ (f b)) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨G, hG⟩ := Section3.KRCFamily.exists_prPerm hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) σ (rootConjFun hc D ϖ θ hU hθ S hS f) H
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
  refine ⟨G, fun b hb => ?_⟩
  let c := Fin.append ![⟨θ, hθ.iVF⟩] b
  have hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c) :=
    (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mpr ⟨holds_rootFormula_append hθ b, hb⟩
  have hEq : (FirstOrder.Language.Equiv.refl LRV M) ''
      ((settingAt hc S₀ c).C.base : Set M) = ((settingAtE hc S b).C.base : Set M) := by
    rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
  have hrep := (hG c hcG).transport hc ϖ (FirstOrder.Language.Equiv.refl LRV M) rfl hEq
  have hback : transportSettingFun (FirstOrder.Language.Equiv.refl LRV M) hEq
      (Setting.Fun.prPerm (settingAt hc S₀ c) σ (rootConjFun hc D ϖ θ hU hθ S hS f c)) =
      Setting.Fun.prPerm (settingAtE hc S b) σ (f b) := by
    rw [transportSettingFun_prPerm, transportBack_rootConjFun_at_θ hc D ϖ θ hU hθ S hS f b]
  rwa [hback] at hrep

include hU hS in
/-- **The integrals of a definable family over `𝕊_{E,ϖ}⟨b⟩`** form a definable family of elements
of `KRC` (represented on `VF⁰`). -/
theorem KRCFamily.exists_integral_E {p n : ℕ} (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0))
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun n) (H : KRCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    ∃ (g : (b : Fin p → VF M) → (settingAtE hc S b).Fun 0) (J : KRCFamily (1 + p) 0),
      ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        Setting.Fun.integral (settingAtE hc S b) (g b) =
          Setting.Fun.integral (settingAtE hc S b) (f b) ∧
        J.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (g b) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨g', J, hg'⟩ := Section3.KRCFamily.exists_integral hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootConjFun hc D ϖ θ hU hθ S hS f) H
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
  let hEq (b : Fin p → VF M) : (FirstOrder.Language.Equiv.refl LRV M) ''
      ((settingAt hc S₀ (Fin.append ![⟨θ, hθ.iVF⟩] b)).C.base : Set M) =
      ((settingAtE hc S b).C.base : Set M) := by
    rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
  let g (b : Fin p → VF M) : (settingAtE hc S b).Fun 0 :=
    transportSettingFun (FirstOrder.Language.Equiv.refl LRV M) (hEq b) (g' (Fin.append ![⟨θ, hθ.iVF⟩] b))
  refine ⟨g, J, fun b hb => ?_⟩
  let c := Fin.append ![⟨θ, hθ.iVF⟩] b
  have hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c) :=
    (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mpr ⟨holds_rootFormula_append hθ b, hb⟩
  obtain ⟨hint, hJ⟩ := hg' c hcG
  refine ⟨?_, ?_⟩
  · change Setting.Fun.integral (settingAtE hc S b)
        (transportSettingFun (FirstOrder.Language.Equiv.refl LRV M) (hEq b) (g' c)) = _
    rw [transportSettingFun_integral, hint, ← transportSettingFun_integral,
      transportBack_rootConjFun_at_θ hc D ϖ θ hU hθ S hS f b]
  · exact hJ.transport hc ϖ (FirstOrder.Language.Equiv.refl LRV M) rfl (hEq b)

include hU hS in
/-- **Affine substitutions of a definable family over `𝕊_{E,ϖ}⟨b⟩`** form a definable family. -/
theorem KRCFamily.exists_affine_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (Mat : (b : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (w : (b : Fin p → VF M) → Fin n → VF M)
    (hMat : ∀ b i j, ((Mat b) i j).val ∈ ((settingAtE hc S b).C.base : Set M))
    (hw : ∀ b j, (w b j).val ∈ ((settingAtE hc S b).C.base : Set M))
    (hdet : ∀ b, (Mat b).det ≠ 0)
    (μ : Fin n → Fin n → LRVpt.Formula (Fin ((1 + p) + 1) ⊕ Fin 0))
    (ν : Fin n → LRVpt.Formula (Fin ((1 + p) + 1) ⊕ Fin 0))
    (hμq : ∀ i j, (μ i j).IsQF) (hνq : ∀ j, (ν j).IsQF)
    (hμ : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      ∀ i j (z : VF M), Holds ϖ (μ i j) (vfAssign (Fin.snoc (Fin.append ![⟨θ, hθ.iVF⟩] b) z)) ↔
        z = Mat b i j)
    (hν : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      ∀ j (z : VF M), Holds ϖ (ν j) (vfAssign (Fin.snoc (Fin.append ![⟨θ, hθ.iVF⟩] b) z)) ↔
        z = w b j)
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun n) (H : KRCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    ∃ H' : KRCFamily (1 + p) n, ∀ b : Fin p → VF M,
      Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H'.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (Setting.Fun.affine (settingAtE hc S b) (Mat b) (hMat b) (hdet b) (w b) (hw b) (f b)) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨H', hH'⟩ := Section3.KRCFamily.exists_affine hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjMat D ϖ θ hU hθ S Mat) (rootConjVec D ϖ θ hU hθ S w)
    (rootConjMat_mem hc D ϖ θ hU hθ S hS Mat hMat)
    (rootConjVec_mem hc D ϖ θ hU hθ S hS w hw)
    (rootConjMat_det_ne_zero D ϖ θ hU hθ S Mat hdet)
    μ ν hμq hνq
    (rootConjMat_graph D ϖ θ hU hθ S γ Mat μ hμ)
    (rootConjVec_graph D ϖ θ hU hθ S γ w ν hν)
    (rootConjFun hc D ϖ θ hU hθ S hS f) H
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
  refine ⟨H', fun b hb => ?_⟩
  let c := Fin.append ![⟨θ, hθ.iVF⟩] b
  have hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c) :=
    holds_rootFormula_append hθ b
  have hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c) :=
    (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mpr ⟨hcRoot, hb⟩
  have hEq : (FirstOrder.Language.Equiv.refl LRV M) ''
      ((settingAt hc S₀ c).C.base : Set M) = ((settingAtE hc S b).C.base : Set M) := by
    rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
  have hrep := (hH' c hcG).transport hc ϖ (FirstOrder.Language.Equiv.refl LRV M) rfl hEq
  rw [← rootConjFun_affine hc D ϖ θ hU hθ S hS Mat w hMat hw hdet f c hcRoot,
    transportBack_rootConjFun_at_θ hc D ϖ θ hU hθ S hS
      (fun b => Setting.Fun.affine (settingAtE hc S b) (Mat b) (hMat b) (hdet b) (w b) (hw b) (f b)) b]
    at hrep
  exact hrep

include hU hS in
/-- **The Jacobian classes of a definable matrix family over `𝕊_{E,ϖ}⟨b⟩`** form a definable family
of elements of `KRC` (represented on `VF⁰`). -/
theorem KRCFamily.exists_jac_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (Mat : (b : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ b i j, ((Mat b) i j).val ∈ ((settingAtE hc S b).C.base : Set M))
    (hdet : ∀ b, (Mat b).det ≠ 0)
    (μ : Fin n → Fin n → LRVpt.Formula (Fin ((1 + p) + 1) ⊕ Fin 0)) (hμq : ∀ i j, (μ i j).IsQF)
    (hμ : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      ∀ i j (z : VF M), Holds ϖ (μ i j) (vfAssign (Fin.snoc (Fin.append ![⟨θ, hθ.iVF⟩] b) z)) ↔
        z = Mat b i j) :
    ∃ (g : (b : Fin p → VF M) → (settingAtE hc S b).Fun 0) (J : KRCFamily (1 + p) 0),
      ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        Setting.Fun.integral (settingAtE hc S b) (g b) =
          (settingAtE hc S b).jac (Mat b).det (hdet b) ((settingAtE hc S b).det_mem (Mat b) (hMat b)) ∧
        J.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (g b) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨g', J, hg'⟩ := Section3.KRCFamily.exists_jac hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjMat D ϖ θ hU hθ S Mat)
    (rootConjMat_mem hc D ϖ θ hU hθ S hS Mat hMat)
    (rootConjMat_det_ne_zero D ϖ θ hU hθ S Mat hdet)
    μ hμq
    (rootConjMat_graph D ϖ θ hU hθ S γ Mat μ hμ)
  let hEq (b : Fin p → VF M) : (FirstOrder.Language.Equiv.refl LRV M) ''
      ((settingAt hc S₀ (Fin.append ![⟨θ, hθ.iVF⟩] b)).C.base : Set M) =
      ((settingAtE hc S b).C.base : Set M) := by
    rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
  let g (b : Fin p → VF M) : (settingAtE hc S b).Fun 0 :=
    transportSettingFun (FirstOrder.Language.Equiv.refl LRV M) (hEq b) (g' (Fin.append ![⟨θ, hθ.iVF⟩] b))
  refine ⟨g, J, fun b hb => ?_⟩
  let c := Fin.append ![⟨θ, hθ.iVF⟩] b
  have hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c) :=
    (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mpr ⟨holds_rootFormula_append hθ b, hb⟩
  obtain ⟨hint, hJ⟩ := hg' c hcG
  refine ⟨?_, ?_⟩
  · change Setting.Fun.integral (settingAtE hc S b)
        (transportSettingFun (FirstOrder.Language.Equiv.refl LRV M) (hEq b) (g' c)) = _
    rw [transportSettingFun_integral, hint]
    exact transportBack_rootConj_jac_at_θ hc D ϖ θ hU hθ S hS Mat hMat hdet b
  · exact hJ.transport hc ϖ (FirstOrder.Language.Equiv.refl LRV M) rfl (hEq b)

end FamiliesE

/-! ### Corollary 3.4 over `𝕊_{E,ϖ}` (single functions) -/

section FunctionsE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

private theorem localGermE_eq_of_large {n : ℕ} {α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)}
    {f g : PtsAE D.P α → ℝ}
    (h : ∃ N : ℕ, ∀ x : PtsAE D.P α, N < x.1.1.toPointedLocalField.p → f x = g x) :
    (↑f : Filter.Germ (largePAE D.P α) ℝ) = ↑g :=
  Filter.Germ.coe_eq.mpr ((eventually_largePAE_iff _).mpr h)

include hU hS in
/-- Two representatives of the same function over `𝕊_{E,ϖ}` have the same local values for
`p_T > N`, with a single `N` independent of the roots `ϑ_T` and the point `a`. -/
theorem repLocalE_eq_of_mk_eq {n : ℕ}
    (R R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (h : (Quotient.mk _ R : (fourierSetting hc S).Fun n) = Quotient.mk _ R') :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ a : Fin n → T.toPointedLocalField.carrier,
        repLocalE hc ϖ θ hθ.iVF S hS R T a = repLocalE hc ϖ θ hθ.iVF S hS R' T a := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := Section3.corollary_3_4_1_family_indep hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootFormula D.P (Sum.inl (0 : Fin 1))) (rootFormula_isQF D.P _)
    (rootConjFun_one hc D ϖ θ hU hθ S hS (Quotient.mk _ R))
    (repToKRCFamily hc ϖ θ hθ.iVF S hS R) (repToKRCFamily hc ϖ θ hθ.iVF S hS R')
    (fun c hcRoot => rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS (Quotient.mk _ R)
      (repToKRCFamily hc ϖ θ hθ.iVF S hS R) (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS R) c hcRoot)
    (fun c hcRoot => h ▸ rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS (Quotient.mk _ R')
      (repToKRCFamily hc ϖ θ hθ.iVF S hS R') (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS R') c hcRoot)
  refine ⟨N, fun T hT a => ?_⟩
  rw [← repToKRCFamily_loc hc ϖ θ hθ.iVF S hS R T a,
    ← repToKRCFamily_loc hc ϖ θ hθ.iVF S hS R' T a]
  exact hN T.toPointedLocalField hT ![T.theta]
    ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr T.root_eq) a

include hU hS in
/-- Two representatives over `𝕊_{E,ϖ}` whose values agree on `A = {a | α(θ, a)}` have the same
local germ on `PtsAE D.P α`. -/
theorem repLocalE_germ_eq {n : ℕ} (α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)) (hα : α.IsQF)
    (R R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (h : ∀ a : Fin n → VF M, Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a)) →
      R.value hc (ModelValueGroup M) a = R'.value hc (ModelValueGroup M) a) :
    (↑(fun x : PtsAE D.P α => repLocalE hc ϖ θ hθ.iVF S hS R x.1.1 x.1.2) :
        Filter.Germ (largePAE D.P α) ℝ) =
      ↑(fun x : PtsAE D.P α => repLocalE hc ϖ θ hθ.iVF S hS R' x.1.1 x.1.2) := by
  let P := R.pos ++ R'.neg
  let Q := R.neg ++ R'.pos
  let F : Fin (P.length + Q.length) → Bounded.HomRep (M := M) (S.base : Set M) n :=
    Fin.addCases (motive := fun _ => Bounded.HomRep (M := M) (S.base : Set M) n)
      (fun i => P[↑i]) (fun i => Q[↑i])
  have hF₁ (i : Fin P.length) : F (Fin.castAdd Q.length i) = P[↑i] := by simp [F]
  have hF₂ (i : Fin Q.length) : F (Fin.natAdd P.length i) = Q[↑i] := by simp [F]
  let ε := repSignAt P.length Q.length
  obtain ⟨N, hN⟩ := bridge_fixed_E hc D ϖ θ hU hθ S hS α hα (fun i => (F i).1) ε
    (repSignAt_eq P.length Q.length)
    (fun i => (F i).2) (fun i => codeOfE hc ϖ θ hθ.iVF S hS (F i).2)
    (fun i => (codeOfE_spec hc ϖ θ hθ.iVF S hS (F i).2).1)
    (fun i => (codeOfE_spec hc ϖ θ hθ.iVF S hS (F i).2).2) (by
      intro a ha
      let v (X : Bounded.HomRep (M := M) (S.base : Set M) n) :=
        Bounded.valueAt hc (ModelValueGroup M) X.2 a
      change (∑ i, (ε i : KRC hc (Bounded.adjoinPt (S.base : Set M) a)) * v (F i)) = 0
      rw [Fin.sum_univ_add]
      simp only [hF₁, hF₂, ε, repSignAt, Fin.addCases_left, Fin.addCases_right, Int.cast_one,
        Int.cast_neg, one_mul, neg_mul, Finset.sum_neg_distrib]
      rw [list_sum_get_E P v, list_sum_get_E Q v]
      simp only [P, Q, v, List.map_append, List.sum_append]
      have he := h a ha
      unfold Bounded.Rep.value at he
      rw [← sub_eq_zero] at he
      linear_combination he)
  apply localGermE_eq_of_large
  refine ⟨N, ?_⟩
  rintro ⟨⟨T, a⟩, ha⟩ hT
  have he := (hN T hT a ha).2
  simp only [mul_assoc] at he
  change (∑ i, (ε i : ℝ) * homLocalE hc ϖ θ hθ.iVF S hS (F i) T a) = 0 at he
  rw [Fin.sum_univ_add] at he
  simp only [hF₁, hF₂, ε, repSignAt, Fin.addCases_left, Fin.addCases_right, Int.cast_one,
    Int.cast_neg, one_mul, neg_mul, Finset.sum_neg_distrib] at he
  rw [list_sum_get_E P (fun X => homLocalE hc ϖ θ hθ.iVF S hS X T a),
    list_sum_get_E Q (fun X => homLocalE hc ϖ θ hθ.iVF S hS X T a)] at he
  simp only [P, Q, List.map_append, List.sum_append] at he
  change repLocalE hc ϖ θ hθ.iVF S hS R T a = repLocalE hc ϖ θ hθ.iVF S hS R' T a
  rw [← sub_eq_zero]
  unfold repLocalE
  linear_combination he

include hU hS in
private theorem repLocalE_mul_eq {n : ℕ}
    (R R' : Bounded.Rep (M := M) (S.base : Set M) n) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ a : Fin n → T.toPointedLocalField.carrier,
        repLocalE hc ϖ θ hθ.iVF S hS
            (Bounded.Rep.mul hc (ModelValueGroup M) S.toBaseContext.model00
              S.toBaseContext.uncountable S.toBaseContext.saturated modelValued_compatible R R') T a =
          repLocalE hc ϖ θ hθ.iVF S hS R T a * repLocalE hc ϖ θ hθ.iVF S hS R' T a := by
  let S₀ := pointedBaseOf hc ϖ hU S
  let Rmul := Bounded.Rep.mul hc (ModelValueGroup M) S.toBaseContext.model00
    S.toBaseContext.uncountable S.toBaseContext.saturated modelValued_compatible R R'
  obtain ⟨N, hN⟩ := Section3.corollary_3_4_1_family_ring hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootFormula D.P (Sum.inl (0 : Fin 1))) (rootFormula_isQF D.P _)
    (rootConjFun_one hc D ϖ θ hU hθ S hS (Quotient.mk _ R))
    (rootConjFun_one hc D ϖ θ hU hθ S hS (Quotient.mk _ R'))
    (repToKRCFamily hc ϖ θ hθ.iVF S hS R) (repToKRCFamily hc ϖ θ hθ.iVF S hS R')
    (repToKRCFamily hc ϖ θ hθ.iVF S hS (R.add R')) (repToKRCFamily hc ϖ θ hθ.iVF S hS Rmul)
    (fun c hcRoot => rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS R) c hcRoot)
    (fun c hcRoot => rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS R') c hcRoot)
    (fun c hcRoot => by
      have h := rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS _ _
        (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS (R.add R')) c hcRoot
      have heq : rootConjFun_one hc D ϖ θ hU hθ S hS (Quotient.mk _ (R.add R')) c =
          rootConjFun_one hc D ϖ θ hU hθ S hS (Quotient.mk _ R) c +
            rootConjFun_one hc D ϖ θ hU hθ S hS (Quotient.mk _ R') c := by
        rw [rootConjFun_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
          rootConjFun_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
          rootConjFun_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot]
        exact transportSettingFun_add _ _ (Quotient.mk _ R : (fourierSetting hc S).Fun n)
          (Quotient.mk _ R' : (fourierSetting hc S).Fun n)
      rwa [heq] at h)
    (fun c hcRoot => by
      have h := rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS _ _
        (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS Rmul) c hcRoot
      have heq : rootConjFun_one hc D ϖ θ hU hθ S hS (Quotient.mk _ Rmul) c =
          rootConjFun_one hc D ϖ θ hU hθ S hS (Quotient.mk _ R) c *
            rootConjFun_one hc D ϖ θ hU hθ S hS (Quotient.mk _ R') c := by
        rw [rootConjFun_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
          rootConjFun_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
          rootConjFun_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot]
        exact transportSettingFun_mul _ _ (Quotient.mk _ R : (fourierSetting hc S).Fun n)
          (Quotient.mk _ R' : (fourierSetting hc S).Fun n)
      rwa [heq] at h)
  refine ⟨N, fun T hT a => ?_⟩
  rw [← repToKRCFamily_loc hc ϖ θ hθ.iVF S hS Rmul T a,
    ← repToKRCFamily_loc hc ϖ θ hθ.iVF S hS R T a,
    ← repToKRCFamily_loc hc ϖ θ hθ.iVF S hS R' T a]
  exact (hN T.toPointedLocalField hT ![T.theta]
    ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr T.root_eq) a).2

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (1) over `𝕊_{E,ϖ}`**:
let `A ⊆ VFⁿ` be definable over `𝕊_{E,ϖ}`, given by the quantifier-free formula
`α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)` at `θ`. The germ of `(f_T(a))_{(T, a) ∈ 𝔓_{A, E}}` in
`ℝ^{𝔓_{A, E}}/𝔉_E` depends only on `f ∈ fn(A, KRC)`, and `f ↦ (f_T)` is a homomorphism of rings
without unit `fn(A, KRC) →ₙ+* Filter.Germ (largePAE D.P α) ℝ`. -/
theorem corollary_3_4_1_E {n : ℕ} (α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin n → VF M))
    (hA : A = {a | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a))}) :
    ∃ Φ : funOnSubring hc S A →ₙ+* Filter.Germ (largePAE D.P α) ℝ,
      ∀ (f : funOnSubring hc S A) (R : Bounded.Rep (M := M) (S.base : Set M) n),
        R.Inside A → Quotient.mk _ R = (f : (fourierSetting hc S).Fun n) →
          Φ f = ↑(fun x : PtsAE D.P α => repLocalE hc ϖ θ hθ.iVF S hS R x.1.1 x.1.2) := by
  let _ := hA
  let repGerm (R : Bounded.Rep (M := M) (S.base : Set M) n) : Filter.Germ (largePAE D.P α) ℝ :=
    ↑(fun x : PtsAE D.P α => repLocalE hc ϖ θ hθ.iVF S hS R x.1.1 x.1.2)
  let ψ : (fourierSetting hc S).Fun n → Filter.Germ (largePAE D.P α) ℝ :=
    Quotient.lift repGerm (fun R R' h => repLocalE_germ_eq hc D ϖ θ hU hθ S hS α hα R R'
      (fun a _ => h a))
  have hmk (R : Bounded.Rep (M := M) (S.base : Set M) n) : ψ (Quotient.mk _ R) = repGerm R := rfl
  let Φ : funOnSubring hc S A →ₙ+* Filter.Germ (largePAE D.P α) ℝ :=
    { toFun := fun f => ψ f.val
      map_zero' := by
        change ψ (Quotient.mk _ Bounded.Rep.zero) = 0
        rw [hmk]
        exact localGermE_eq_of_large D ⟨0, fun x _ => repLocalE_zero hc ϖ θ hθ.iVF S hS x.1.1 x.1.2⟩
      map_add' := fun f g => by
        obtain ⟨R, hR⟩ := Quotient.exists_rep f.val
        obtain ⟨R', hR'⟩ := Quotient.exists_rep g.val
        change ψ (f.val + g.val) = ψ f.val + ψ g.val
        rw [← hR, ← hR']
        change ψ (Quotient.mk _ (R.add R')) = ψ (Quotient.mk _ R) + ψ (Quotient.mk _ R')
        rw [hmk, hmk, hmk]
        exact localGermE_eq_of_large D ⟨0, fun x _ =>
          repLocalE_add hc ϖ θ hθ.iVF S hS R R' x.1.1 x.1.2⟩
      map_mul' := fun f g => by
        obtain ⟨R, hR⟩ := Quotient.exists_rep f.val
        obtain ⟨R', hR'⟩ := Quotient.exists_rep g.val
        change ψ (f.val * g.val) = ψ f.val * ψ g.val
        rw [← hR, ← hR']
        change ψ (Quotient.mk _ (Bounded.Rep.mul hc (ModelValueGroup M)
          S.toBaseContext.model00 S.toBaseContext.uncountable S.toBaseContext.saturated
          modelValued_compatible R R')) = ψ (Quotient.mk _ R) * ψ (Quotient.mk _ R')
        rw [hmk, hmk, hmk]
        obtain ⟨N, hN⟩ := repLocalE_mul_eq hc D ϖ θ hU hθ S hS R R'
        exact localGermE_eq_of_large D ⟨N, fun x hx => hN x.1.1 hx x.1.2⟩ }
  refine ⟨Φ, fun f R _ hR => ?_⟩
  change ψ f.val = repGerm R
  rw [← hR, hmk]

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) over `𝕊_{E,ϖ}`, partial integrals `pr_E` (`prPerm`)**:
for any permutation `σ` of `n + m` coordinates, the partial integral `Fun.prPerm σ f` specializes
to `a ↦ ∫_{T^m} f_T((a, y) ∘ σ⁻¹) dy` for `p_T > N`, with a single `N` independent of the roots
`ϑ_T` and of `a`. -/
theorem corollary_3_4_2_prPerm_E {n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (R : Bounded.Rep (M := M) (S.base : Set M) (n + m))
    (R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (hR' : (Quotient.mk _ R' : (fourierSetting hc S).Fun n) =
      Setting.Fun.prPerm (fourierSetting hc S) σ (Quotient.mk _ R)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ a : Fin n → T.toPointedLocalField.carrier,
        repLocalE hc ϖ θ hθ.iVF S hS R' T a =
          ∫ y, repLocalE hc ϖ θ hθ.iVF S hS R T ((Fin.append a y) ∘ σ.symm)
            ∂(dxMeasure T.toPointedLocalField.carrier m) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := Section3.corollary_3_4_2_family_prPerm hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootFormula D.P (Sum.inl (0 : Fin 1))) (rootFormula_isQF D.P _) σ
    (rootConjFun_one hc D ϖ θ hU hθ S hS (Quotient.mk _ R))
    (repToKRCFamily hc ϖ θ hθ.iVF S hS R) (repToKRCFamily hc ϖ θ hθ.iVF S hS R')
    (fun c hcRoot => rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS R) c hcRoot)
    (fun c hcRoot => by
      have h := rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS _ _
        (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS R') c hcRoot
      have heq : rootConjFun_one hc D ϖ θ hU hθ S hS (Quotient.mk _ R') c =
          Setting.Fun.prPerm (settingAt hc S₀ c) σ
            (rootConjFun_one hc D ϖ θ hU hθ S hS (Quotient.mk _ R) c) := by
        rw [rootConjFun_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
          rootConjFun_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot, hR', transportSettingFun_prPerm]
      rwa [heq] at h)
  refine ⟨N, fun T hT a => ?_⟩
  rw [← repToKRCFamily_loc hc ϖ θ hθ.iVF S hS R' T a]
  have h := hN T.toPointedLocalField hT ![T.theta]
    ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr T.root_eq) a
  refine h.trans ?_
  congr 1; funext y
  exact repToKRCFamily_loc hc ϖ θ hθ.iVF S hS R T ((Fin.append a y) ∘ σ.symm)

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) over `𝕊_{E,ϖ}`, partial integral over the last `m`
coordinates**: `Bounded.Rep.pint R` specializes to `a ↦ ∫_{T^m} f_T(a, y) dy` for `p_T > N`, with
a single `N` independent of the roots `ϑ_T` and of `a`. -/
theorem corollary_3_4_2_pint_E {n m : ℕ}
    (R : Bounded.Rep (M := M) (S.base : Set M) (n + m)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ a : Fin n → T.toPointedLocalField.carrier,
        repLocalE hc ϖ θ hθ.iVF S hS (Bounded.Rep.pint R) T a =
          ∫ y, repLocalE hc ϖ θ hθ.iVF S hS R T (Fin.append a y)
            ∂(dxMeasure T.toPointedLocalField.carrier m) := by
  have hR' : (Quotient.mk _ (Bounded.Rep.pint R) : (fourierSetting hc S).Fun n) =
      Setting.Fun.prPerm (fourierSetting hc S) (Equiv.refl _) (Quotient.mk _ R) := by
    unfold Setting.Fun.prPerm
    have hperm : Setting.Fun.permute (fourierSetting hc S) (Equiv.refl _) (Quotient.mk _ R) =
        Quotient.mk _ R := by
      refine Setting.Fun.ext fun a => ?_
      exact Agr.eq (Setting.Fun.permute_value (S := fourierSetting hc S) (Equiv.refl _)
        (Quotient.mk _ R) a a rfl)
    rw [hperm]
    rfl
  obtain ⟨N, hN⟩ := corollary_3_4_2_prPerm_E hc D ϖ θ hU hθ S hS (Equiv.refl _) R
    (Bounded.Rep.pint R) hR'
  exact ⟨N, fun T hT a => by
    simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.comp_id] using hN T hT a⟩

private theorem spE_repIntegral {n : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) n) :
    spE hc D ϖ θ hU hθ S hS hhens (R.integral hc (ModelValueGroup M)) =
      ↑(fun T : RootedLocalField D.P =>
        (R.pos.map fun X => qInvSqrt T.toPointedLocalField.carrier ^ (n + X.1) *
          ((codeOfE hc ϖ θ hθ.iVF S hS X.2).volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal).sum -
        (R.neg.map fun X => qInvSqrt T.toPointedLocalField.carrier ^ (n + X.1) *
          ((codeOfE hc ϖ θ hθ.iVF S hS X.2).volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal).sum) := by
  let g (X : Bounded.HomRep (M := M) (S.base : Set M) n) (T : RootedLocalField D.P) :=
    qInvSqrt T.toPointedLocalField.carrier ^ (n + X.1) *
      ((codeOfE hc ϖ θ hθ.iVF S hS X.2).volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal
  have hs (l : List (Bounded.HomRep (M := M) (S.base : Set M) n)) :
      spE hc D ϖ θ hU hθ S hS hhens
          (l.map (fun X => Bounded.integral hc (ModelValueGroup M) X.2)).sum =
        ↑(fun T : RootedLocalField D.P => (l.map fun X => g X T).sum) := by
    induction l with
    | nil =>
      simp only [List.map_nil, List.sum_nil, map_zero]
      rfl
    | cons X l ih =>
      have ⟨hcq, hcX⟩ := codeOfE_spec hc ϖ θ hθ.iVF S hS X.2
      have h := (spE_cls hc D ϖ θ hU hθ S hS hhens X.2 _ hcq hcX).2
      change spE hc D ϖ θ hU hθ S hS hhens (Bounded.integral hc (ModelValueGroup M) X.2) =
        (↑(g X) : Filter.Germ (largePE D.P) ℝ) at h
      simp only [List.map_cons, List.sum_cons, map_add, h, ih]
      rfl
  rw [Bounded.Rep.integral, map_sub, hs, hs]
  rfl

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) over `𝕊_{E,ϖ}`, full integral**:
for `f ∈ fn(A, KRC)` with a representative `R` over `A = {a | α(θ, a)}`,
```
  spE (∫_A f) = (T ↦ ∫_{A(T)} f_T dx)_T
```
in `ℝ^{𝔏_E}/𝔉_E` (with cutoff independent of the roots `ϑ_T`). -/
theorem corollary_3_4_2_E {n : ℕ} (α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin n → VF M))
    (hA : A = {a | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a))})
    (R : Bounded.Rep (M := M) (S.base : Set M) n) (hR : R.Inside A) :
    spE hc D ϖ θ hU hθ S hS hhens
        (Setting.Fun.integral (fourierSetting hc S) (Quotient.mk _ R)) =
      ↑(fun T : RootedLocalField D.P =>
        ∫ a in {a : Fin n → T.toPointedLocalField.carrier |
            T.toPointedLocalField.HoldsAt α (Fin.append ![T.theta] a) Fin.elim0},
          repLocalE hc ϖ θ hθ.iVF S hS R T a ∂(dxMeasure T.toPointedLocalField.carrier n)) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  let H := repToKRCFamily hc ϖ θ hθ.iVF S hS R
  let J : KRCFamily 1 0 :=
    { r := H.r
      k := fun i => n + H.k i
      ε := H.ε
      hε := H.hε
      code := fun i => castVFCode (Nat.zero_add (n + H.k i)).symm (H.code i)
      qf := fun i => castVFCode_isQF _ _ (H.qf i) }
  let X0 (i : Fin H.r) : DiamondCategory.VFObject (S.base : Set M) (0 + (n + H.k i)) :=
    (Nat.zero_add (n + H.k i)).symm ▸ (repHomAt R i).2
  let g0 : (fourierSetting hc S).Fun 0 := Quotient.mk _ (signedRep J.k J.ε X0)
  have hg0_int : Setting.Fun.integral (fourierSetting hc S) g0 =
      Setting.Fun.integral (fourierSetting hc S) (Quotient.mk _ R) := by
    have hsum := signedRep_sum J.k J.ε X0 J.hε (fun W => Bounded.integral hc (ModelValueGroup M) W.2)
    change ((signedRep J.k J.ε X0).pos.map (fun W => Bounded.integral hc (ModelValueGroup M) W.2)).sum -
        ((signedRep J.k J.ε X0).neg.map (fun W => Bounded.integral hc (ModelValueGroup M) W.2)).sum =
      R.integral hc (ModelValueGroup M)
    rw [hsum]
    have hcast_int (i : Fin H.r) :
        Bounded.integral hc (ModelValueGroup M) (X0 i) =
          Bounded.integral hc (ModelValueGroup M) (repHomAt R i).2 := by
      have h : ∀ {a b : ℕ} (e : a = b) (Y : DiamondCategory.VFObject (S.base : Set M) a),
          Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M) (Bounded.cls hc (e ▸ Y)) =
            Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M) (Bounded.cls hc Y) := by
        intro a b e Y; subst e; rfl
      exact h (Nat.zero_add (n + H.k i)).symm (repHomAt R i).2
    simp only [hcast_int]
    exact repHomAt_sum R (fun X => Bounded.integral hc (ModelValueGroup M) X.2)
  have hJ0 : J.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩] (fourierSetting hc S) g0 := by
    refine ⟨X0, rfl, fun i C hC => ?_⟩
    have hcast : ∀ {a b : ℕ} (e : a = b) (Y : DiamondCategory.VFObject (S.base : Set M) a)
        (code : VFCode 1 0 a),
        code.RealizesIn hc C.base ϖ (vfAssign ![⟨θ, hθ.iVF⟩])
          (Corollary727.forgetMVF C hc (Bounded.extObj hC Y)) →
        (castVFCode e code).RealizesIn hc C.base ϖ (vfAssign ![⟨θ, hθ.iVF⟩])
          (Corollary727.forgetMVF C hc (Bounded.extObj hC (e ▸ Y))) := by
      intro a b e Y code h; subst e; exact h
    refine hcast (Nat.zero_add (n + H.k i)).symm (repHomAt R i).2 (H.code i) ?_
    rw [vfAssign_one]
    exact (codeOfE_spec hc ϖ θ hθ.iVF S hS (repHomAt R i).2).2.extObj hc ϖ
      (subset_refl (S.base : Set M)) hC
  obtain ⟨N, hN⟩ := Section3.corollary_3_4_2_family_integral hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootFormula D.P (Sum.inl (0 : Fin 1))) (rootFormula_isQF D.P _) α hα
    (rootConjFun_one hc D ϖ θ hU hθ S hS (Quotient.mk _ R))
    (fun c hcRoot => by
      rw [rootConjFun_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot]
      let τ := rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot
      have hImg : (fun x : Fin n → VF M => fun i => autVF τ (x i)) '' A =
          {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append c a))} := by
        rw [hA]
        ext a'
        let a : Fin n → VF M := fun i => autVF τ.symm (a' i)
        have ha' : (fun i => autVF τ (a i)) = a' := funext fun i => autVF'_symm_apply τ (a' i)
        have hcomp : τ ∘ vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a) = vfAssign (Fin.append c a') := by
          funext u
          rcases u with k | j
          · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
            · rw [Fin.eq_zero i]
              simp only [Function.comp_apply, vfAssign, Sum.elim_inl, Fin.append_left]
              exact rootConjAut_θ (p := 0) D ϖ θ hU hθ S c hcRoot
            · simp only [Function.comp_apply, vfAssign, Sum.elim_inl, Fin.append_right]
              exact congrArg Subtype.val (congrFun ha' i)
          · exact j.elim0
        have hiff : Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a)) ↔
            Holds ϖ α (vfAssign (Fin.append c a')) := by
          have h := holds_equiv τ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a)) (ϖ := ϖ)
          rw [rootConjAut_ϖ (p := 0) D ϖ θ hU hθ S c hcRoot, hcomp] at h
          exact h.symm
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hxa : x = a := funext fun i => (autVF'_apply_symm τ (x i)).symm
          exact hiff.mp (hxa ▸ hx)
        · intro h; exact ⟨a, hiff.mpr h, ha'⟩
      rw [← hImg]
      exact transportSettingFun_insideOn τ (rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot) ⟨R, hR, rfl⟩)
    (rootConjFun_one hc D ϖ θ hU hθ S hS g0)
    (fun c hcRoot => by
      rw [rootConjFun_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
        rootConjFun_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
        transportSettingFun_integral, transportSettingFun_integral, hg0_int])
    H J
    (fun c hcRoot => rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS R) c hcRoot)
    (fun c hcRoot => rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS _ _ hJ0 c hcRoot)
  change spE hc D ϖ θ hU hθ S hS hhens (R.integral hc (ModelValueGroup M)) = _
  rw [spE_repIntegral hc D ϖ θ hU hθ S hS hhens R]
  apply Filter.Germ.coe_eq.mpr
  refine (eventually_largePE_iff _).mpr ⟨N, fun T hT => ?_⟩
  have hJloc : J.loc T.toPointedLocalField ![T.theta] Fin.elim0 =
      (R.pos.map fun X => qInvSqrt T.toPointedLocalField.carrier ^ (n + X.1) *
        ((codeOfE hc ϖ θ hθ.iVF S hS X.2).volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal).sum -
      (R.neg.map fun X => qInvSqrt T.toPointedLocalField.carrier ^ (n + X.1) *
        ((codeOfE hc ϖ θ hθ.iVF S hS X.2).volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal).sum := by
    unfold KRCFamily.loc
    simp only [mul_assoc]
    have hterm (i : Fin H.r) :
        (paramFibreCode (J.code i)).volL T.toPointedLocalField (Fin.append ![T.theta] Fin.elim0) Fin.elim0 =
          (H.code i).volL T.toPointedLocalField ![T.theta] Fin.elim0 := by
      have h1 := paramFibreCode_zero_volL (J.code i) (J.qf i) T.toPointedLocalField ![T.theta]
      rw [h1]
      exact castVFCode_volL (Nat.zero_add (n + H.k i)).symm (H.code i) T.toPointedLocalField
        ![T.theta] Fin.elim0
    simp_rw [hterm]
    exact repHomAt_sum R (fun X => qInvSqrt T.toPointedLocalField.carrier ^ (n + X.1) *
      ((codeOfE hc ϖ θ hθ.iVF S hS X.2).volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal)
  dsimp only
  rw [← hJloc]
  have hspec := hN T.toPointedLocalField hT ![T.theta]
    ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr T.root_eq)
  refine hspec.trans ?_
  congr 1; funext a
  exact repToKRCFamily_loc hc ϖ θ hθ.iVF S hS R T a

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (3) over `𝕊_{E,ϖ}`, affine substitution** (without needing
henselianity of `S.base`): for `M ∈ GL_n(VF(𝕊_{E,ϖ}))` and `w ∈ VF(𝕊_{E,ϖ})^n` specialized along
`𝔏_E` by `IsSpecOfE`, `(f ∘ φ⁻¹)_T(M_T x + w_T) = f_T(x)` for `p_T > N`, uniformly in the roots
`ϑ_T` and in `x`. -/
theorem repLocalE_affine {n : ℕ} (Mat : Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ i j, (Mat i j).val ∈ (S.base : Set M)) (hdet : Mat.det ≠ 0)
    (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.base : Set M))
    (MT : ∀ T : RootedLocalField D.P, Matrix (Fin n) (Fin n) T.toPointedLocalField.carrier)
    (hMT : ∀ i j, IsSpecOfE D.P ϖ θ (Mat i j) (fun T => MT T i j))
    (wT : ∀ T : RootedLocalField D.P, Fin n → T.toPointedLocalField.carrier)
    (hwT : ∀ j, IsSpecOfE D.P ϖ θ (w j) (fun T => wT T j))
    (R : Bounded.Rep (M := M) (S.base : Set M) n) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ x : Fin n → T.toPointedLocalField.carrier,
        repLocalE hc ϖ θ hθ.iVF S hS
            (Bounded.Rep.push ((fourierSetting hc S).affineTransport Mat hMat hdet w hw) R) T
            (MT T *ᵥ x + wT T) =
          repLocalE hc ϖ θ hθ.iVF S hS R T x := by
  let S₀ := pointedBaseOf hc ϖ hU S
  choose μ hμq hμM hμT using hMT
  choose ν hνq hνM hνT using hwT
  let ML (L : PointedLocalField) (c : Fin 1 → L.carrier) : Matrix (Fin n) (Fin n) L.carrier :=
    if h : D.P.eval₂ (Int.castRingHom L.carrier) (c 0) = 0 then MT ⟨L, c 0, h⟩ else 1
  let wL (L : PointedLocalField) (c : Fin 1 → L.carrier) : Fin n → L.carrier :=
    if h : D.P.eval₂ (Int.castRingHom L.carrier) (c 0) = 0 then wT ⟨L, c 0, h⟩ else 0
  have hML : ∀ᶠ L in largeP, ∀ c : Fin 1 → L.carrier,
      L.HoldsAt (rootFormula D.P (Sum.inl (0 : Fin 1))) c Fin.elim0 → ∀ i j (z : L.carrier),
        L.HoldsAt (μ i j) (Fin.snoc c z) Fin.elim0 ↔ z = ML L c i j := by
    have hall : ∀ᶠ T in largePE D.P, ∀ i j (z : T.toPointedLocalField.carrier),
        T.toPointedLocalField.HoldsAt (μ i j) ![T.theta, z] Fin.elim0 ↔ z = MT T i j :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hμT i j
    obtain ⟨N₁, hN₁⟩ := (eventually_largePE_iff _).mp hall
    refine (eventually_largeP_iff _).mpr ⟨N₁, fun L hL c hcL i j z => ?_⟩
    have hroot := (holdsAt_rootFormula_append_iff (p := 0) L D.P c Fin.elim0).mp hcL
    have hsnoc : Fin.snoc c z = ![c 0, z] := by funext k; fin_cases k <;> rfl
    rw [hsnoc]
    refine (hN₁ ⟨L, c 0, hroot⟩ hL i j z).trans ?_
    simp only [ML, dite_eq_left hroot]
  have hwL : ∀ᶠ L in largeP, ∀ c : Fin 1 → L.carrier,
      L.HoldsAt (rootFormula D.P (Sum.inl (0 : Fin 1))) c Fin.elim0 → ∀ j (z : L.carrier),
        L.HoldsAt (ν j) (Fin.snoc c z) Fin.elim0 ↔ z = wL L c j := by
    have hall : ∀ᶠ T in largePE D.P, ∀ j (z : T.toPointedLocalField.carrier),
        T.toPointedLocalField.HoldsAt (ν j) ![T.theta, z] Fin.elim0 ↔ z = wT T j :=
      Filter.eventually_all.mpr fun j => hνT j
    obtain ⟨N₂, hN₂⟩ := (eventually_largePE_iff _).mp hall
    refine (eventually_largeP_iff _).mpr ⟨N₂, fun L hL c hcL j z => ?_⟩
    have hroot := (holdsAt_rootFormula_append_iff (p := 0) L D.P c Fin.elim0).mp hcL
    have hsnoc : Fin.snoc c z = ![c 0, z] := by funext k; fin_cases k <;> rfl
    rw [hsnoc]
    refine (hN₂ ⟨L, c 0, hroot⟩ hL j z).trans ?_
    simp only [wL, dite_eq_left hroot]
  let Rpush := Bounded.Rep.push ((fourierSetting hc S).affineTransport Mat hMat hdet w hw) R
  obtain ⟨N, hN⟩ := Section3.corollary_3_4_3_family hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootFormula D.P (Sum.inl (0 : Fin 1))) (rootFormula_isQF D.P _)
    (rootConjMat_one D ϖ θ hU hθ S Mat) (rootConjVec_one D ϖ θ hU hθ S w)
    (rootConjMat_one_mem hc D ϖ θ hU hθ S hS Mat hMat)
    (rootConjVec_one_mem hc D ϖ θ hU hθ S hS w hw)
    (rootConjMat_one_det_ne_zero D ϖ θ hU hθ S Mat hdet)
    μ ν hμq hνq
    (rootConjMat_one_graph D ϖ θ hU hθ S Mat μ hμM)
    (rootConjVec_one_graph D ϖ θ hU hθ S w ν hνM)
    ML wL hML hwL
    (rootConjFun_one hc D ϖ θ hU hθ S hS (Quotient.mk _ R))
    (repToKRCFamily hc ϖ θ hθ.iVF S hS R) (repToKRCFamily hc ϖ θ hθ.iVF S hS Rpush)
    (fun c hcRoot => rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS R) c hcRoot)
    (fun c hcRoot => by
      have h := rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS _ _
        (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS Rpush) c hcRoot
      rw [show (Quotient.mk _ Rpush : (fourierSetting hc S).Fun n) =
          Setting.Fun.affine (fourierSetting hc S) Mat hMat hdet w hw (Quotient.mk _ R) from rfl,
        rootConjFun_one_affine hc D ϖ θ hU hθ S hS Mat hMat hdet w hw (Quotient.mk _ R) c hcRoot] at h
      exact h)
  refine ⟨N, fun T hT x => ?_⟩
  rw [← repToKRCFamily_loc hc ϖ θ hθ.iVF S hS Rpush T (MT T *ᵥ x + wT T),
    ← repToKRCFamily_loc hc ϖ θ hθ.iVF S hS R T x]
  have hspec := hN T.toPointedLocalField hT ![T.theta]
    ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr T.root_eq) x
  have hMTeq : ML T.toPointedLocalField ![T.theta] = MT T := by
    simp only [ML, Matrix.cons_val_zero, dite_eq_left T.root_eq]
  have hwTeq : wL T.toPointedLocalField ![T.theta] = wT T := by
    simp only [wL, Matrix.cons_val_zero, dite_eq_left T.root_eq]
  rwa [hMTeq, hwTeq] at hspec

/-- **Remark 6.1 (1), Corollary 3.4 (3) over `𝕊_{E,ϖ}`, the Jacobian**:
for `M ∈ GL_n(VF(𝕊_{E,ϖ}))` specialized along `𝔏_E` by `IsSpecOfE`,
`spE ([v(det M)]_0) = (T ↦ |det M_T|_T)_T`. -/
theorem affineJac_local_E {n : ℕ} (Mat : Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ i j, (Mat i j).val ∈ (S.base : Set M)) (hdet : Mat.det ≠ 0)
    (MT : ∀ T : RootedLocalField D.P, Matrix (Fin n) (Fin n) T.toPointedLocalField.carrier)
    (hMT : ∀ i j, IsSpecOfE D.P ϖ θ (Mat i j) (fun T => MT T i j)) :
    spE hc D ϖ θ hU hθ S hS hhens ((fourierSetting hc S).jac Mat.det hdet
        ((fourierSetting hc S).det_mem Mat hMat)) =
      ↑(fun T : RootedLocalField D.P => absR T.toPointedLocalField.carrier (MT T).det) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  choose μ hμq hμM hμT using hMT
  let ML (L : PointedLocalField) (c : Fin 1 → L.carrier) : Matrix (Fin n) (Fin n) L.carrier :=
    if h : D.P.eval₂ (Int.castRingHom L.carrier) (c 0) = 0 then MT ⟨L, c 0, h⟩ else 1
  have hML : ∀ᶠ L in largeP, ∀ c : Fin 1 → L.carrier,
      L.HoldsAt (rootFormula D.P (Sum.inl (0 : Fin 1))) c Fin.elim0 → ∀ i j (z : L.carrier),
        L.HoldsAt (μ i j) (Fin.snoc c z) Fin.elim0 ↔ z = ML L c i j := by
    have hall : ∀ᶠ T in largePE D.P, ∀ i j (z : T.toPointedLocalField.carrier),
        T.toPointedLocalField.HoldsAt (μ i j) ![T.theta, z] Fin.elim0 ↔ z = MT T i j :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hμT i j
    obtain ⟨N₁, hN₁⟩ := (eventually_largePE_iff _).mp hall
    refine (eventually_largeP_iff _).mpr ⟨N₁, fun L hL c hcL i j z => ?_⟩
    have hroot := (holdsAt_rootFormula_append_iff (p := 0) L D.P c Fin.elim0).mp hcL
    have hsnoc : Fin.snoc c z = ![c 0, z] := by funext k; fin_cases k <;> rfl
    rw [hsnoc]
    refine (hN₁ ⟨L, c 0, hroot⟩ hL i j z).trans ?_
    simp only [ML, dite_eq_left hroot]
  let P0 : DiamondCategory.VFObject (S.base : Set M) (0 + 0) :=
    Bounded.ptObj hc ((fourierSetting hc S).value_named Mat.det hdet
      ((fourierSetting hc S).det_mem Mat hMat))
  let Rjac : Bounded.Rep (M := M) (S.base : Set M) 0 := ⟨[⟨0, P0⟩], []⟩
  let J := repToKRCFamily hc ϖ θ hθ.iVF S hS Rjac
  have hRjac_int : Setting.Fun.integral (fourierSetting hc S) (Quotient.mk _ Rjac) =
      (fourierSetting hc S).jac Mat.det hdet ((fourierSetting hc S).det_mem Mat hMat) := by
    change Bounded.Rep.integral hc (ModelValueGroup M) Rjac =
      Bounded.integral (n := 0) (k := 0) hc (ModelValueGroup M) P0
    simp only [Bounded.Rep.integral, Rjac, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, sub_zero]
  obtain ⟨N, hN⟩ := Section3.corollary_3_4_3_family_jac hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootFormula D.P (Sum.inl (0 : Fin 1))) (rootFormula_isQF D.P _)
    (rootConjMat_one D ϖ θ hU hθ S Mat)
    (rootConjMat_one_mem hc D ϖ θ hU hθ S hS Mat hMat)
    (rootConjMat_one_det_ne_zero D ϖ θ hU hθ S Mat hdet)
    μ hμq
    (rootConjMat_one_graph D ϖ θ hU hθ S Mat μ hμM)
    ML hML
    (rootConjFun_one hc D ϖ θ hU hθ S hS (Quotient.mk _ Rjac))
    (fun c hcRoot => by
      rw [rootConjFun_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
        transportSettingFun_integral, hRjac_int]
      exact rootConj_one_jac hc D ϖ θ hU hθ S hS Mat hMat hdet c hcRoot)
    J
    (fun c hcRoot => rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS Rjac) c hcRoot)
  have ⟨hcq, hcP0⟩ := codeOfE_spec hc ϖ θ hθ.iVF S hS P0
  have hsp := (spE_cls hc D ϖ θ hU hθ S hS hhens P0 _ hcq hcP0).2
  change spE hc D ϖ θ hU hθ S hS hhens
    (Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M) (Bounded.cls hc P0)) = _
  rw [hsp]
  apply Filter.Germ.coe_eq.mpr
  refine (eventually_largePE_iff _).mpr ⟨N, fun T hT => ?_⟩
  have hJloc : J.loc T.toPointedLocalField ![T.theta] Fin.elim0 =
      qInvSqrt T.toPointedLocalField.carrier ^ 0 *
        ((codeOfE hc ϖ θ hθ.iVF S hS P0).volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal := by
    rw [repToKRCFamily_loc hc ϖ θ hθ.iVF S hS Rjac T Fin.elim0]
    simp only [repLocalE, Rjac, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, sub_zero, homLocalE]
    have h0vol := paramFibreCode_zero_volL (k := 0) (codeOfE hc ϖ θ hθ.iVF S hS P0) hcq
      T.toPointedLocalField ![T.theta]
    rw [h0vol]
  dsimp only
  rw [← hJloc]
  have hspec := hN T.toPointedLocalField hT ![T.theta]
    ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr T.root_eq)
  have hMTeq : ML T.toPointedLocalField ![T.theta] = MT T := by
    simp only [ML, Matrix.cons_val_zero, dite_eq_left T.root_eq]
  rwa [hMTeq] at hspec

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (3) over `𝕊_{E,ϖ}`**:
let `φ(x) = M x + w` with `M ∈ GL_n(VF(𝕊_{E,ϖ}))`, `w ∈ VF(𝕊_{E,ϖ})^n`, and `M_T`, `w_T` their
specializations along `𝔏_E` (`IsSpecOfE`). Then:

(i) `(f ∘ φ⁻¹)_T(M_T x + w_T) = f_T(x)` for `p_T > N` (with a single `N` independent of the roots
`ϑ_T` and of `x`);
(ii) `spE([v(det M)]_0) = (T ↦ |det M_T|_T)_T`. -/
theorem corollary_3_4_3_E {n : ℕ} (Mat : Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ i j, (Mat i j).val ∈ (S.base : Set M)) (hdet : Mat.det ≠ 0)
    (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.base : Set M))
    (MT : ∀ T : RootedLocalField D.P, Matrix (Fin n) (Fin n) T.toPointedLocalField.carrier)
    (hMT : ∀ i j, IsSpecOfE D.P ϖ θ (Mat i j) (fun T => MT T i j))
    (wT : ∀ T : RootedLocalField D.P, Fin n → T.toPointedLocalField.carrier)
    (hwT : ∀ j, IsSpecOfE D.P ϖ θ (w j) (fun T => wT T j))
    (R : Bounded.Rep (M := M) (S.base : Set M) n) :
    (∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ x : Fin n → T.toPointedLocalField.carrier,
        repLocalE hc ϖ θ hθ.iVF S hS
            (Bounded.Rep.push ((fourierSetting hc S).affineTransport Mat hMat hdet w hw) R) T
            (MT T *ᵥ x + wT T) =
          repLocalE hc ϖ θ hθ.iVF S hS R T x) ∧
      spE hc D ϖ θ hU hθ S hS hhens ((fourierSetting hc S).jac Mat.det hdet
          ((fourierSetting hc S).det_mem Mat hMat)) =
        ↑(fun T : RootedLocalField D.P => absR T.toPointedLocalField.carrier (MT T).det) :=
  ⟨repLocalE_affine hc D ϖ θ hU hθ S hS Mat hMat hdet w hw MT hMT wT hwT R,
   affineJac_local_E hc D ϖ θ hU hθ S hS hhens Mat hMat hdet MT hMT⟩

/-- **Remark 6.1 (1), Corollary 3.4 (bundled)** over `𝕊_{E,ϖ}` and `𝔏_E`:
bundles (1), (2) (full integral, `pint`, `prPerm`), (3) (affine substitution and Jacobian), code
independence (`fibre_volL_code_indep_E`), and all definable-family versions and closure theorems
over quantifier-free parameter sets definable over `𝕊_{E,ϖ}`, with bounds independent of the choice
of roots `ϑ_T` and of parameters. -/
theorem corollary_3_4_E :
    (type_of% @corollary_3_4_1_E) ∧ (type_of% @corollary_3_4_2_E) ∧
      (type_of% @corollary_3_4_2_pint_E) ∧ (type_of% @corollary_3_4_2_prPerm_E) ∧
      (type_of% @corollary_3_4_3_E) ∧ (type_of% @fibre_volL_code_indep_E) ∧
      (type_of% @corollary_3_4_1_family_indep_E) ∧ (type_of% @corollary_3_4_1_family_ring_E) ∧
      (type_of% @corollary_3_4_2_family_E) ∧ (type_of% @corollary_3_4_3_family_E) ∧
      (type_of% @KRCFamily.exists_add_mul_E) ∧ (type_of% @corollary_3_4_2_family_prPerm_E) ∧
      (type_of% @corollary_3_4_2_family_integral_E) ∧ (type_of% @corollary_3_4_3_family_jac_E) ∧
      (type_of% @KRCFamily.exists_prPerm_E) ∧ (type_of% @KRCFamily.exists_integral_E) ∧
      (type_of% @KRCFamily.exists_affine_E) ∧ (type_of% @KRCFamily.exists_jac_E) :=
  ⟨@corollary_3_4_1_E, @corollary_3_4_2_E, @corollary_3_4_2_pint_E, @corollary_3_4_2_prPerm_E,
   @corollary_3_4_3_E, @fibre_volL_code_indep_E, @corollary_3_4_1_family_indep_E,
   @corollary_3_4_1_family_ring_E, @corollary_3_4_2_family_E, @corollary_3_4_3_family_E,
   @KRCFamily.exists_add_mul_E, @corollary_3_4_2_family_prPerm_E,
   @corollary_3_4_2_family_integral_E, @corollary_3_4_3_family_jac_E,
   @KRCFamily.exists_prPerm_E, @KRCFamily.exists_integral_E, @KRCFamily.exists_affine_E,
   @KRCFamily.exists_jac_E⟩

end FunctionsE

end SpecializingHK.PaperIII.Section6
