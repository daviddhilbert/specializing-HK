import SpecializingHK.PaperIII.Section6.LocalE
import SpecializingHK.PaperIII.Section3.Spec31
import SpecializingHK.PaperIII.Section3.KRCForm
import SpecializingHK.PaperIII.Section3.BaseChange
import SpecializingHK.PaperIII.Section3.Supplements
import SpecializingHK.PaperIII.Section3.Supplements2

/-!
# Paper III, Remark 6.1 (1): §3.1 and Proposition 3.1 over `𝕊_{E,ϖ}`

Over the number-field base `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` (a henselian `PaperBase` `S` with
`S.base = rootBase hc ϖ θ`, where `θ` is a root of `D.P` for `D : PrimitivePolynomial`):

* **`section_3_1_E`**: re-export of the §3.1 results that hold over an arbitrary base, instantiated at
  `S`: the grading of `K^⋄_{𝕊_{E,ϖ}}`, the normalization identifying `KRC_{𝕊_{E,ϖ}}` with the zeroth
  graded piece of `K^⋄_{𝕊_{E,ϖ}}[√u][√u⁻¹]` and the parity decomposition, boundedness of diamond
  classes, and base change of rings, functions, integrals, `KCC`, `fn(A, KCC)`, objects, and
  morphisms.
* **Proposition 3.1 over `𝕊_{E,ϖ}`**:
  * `volDE`: the ring homomorphism `vol^◇ : K^⋄_{𝕊_{E,ϖ}} → ℝ^{𝔏_E}/𝔉_E` of Corollary I.6.4
    (`diamond_spec_tuple` with `tupleMatching_root`) on Fourier-ACVF's presentation of `K^⋄`;
  * `twistE`: the twist `[𝐗] ↦ q_T^{-k/2} vol^◇([𝐗])`, sending `u = 𝐜₀ 𝐨₀` to `1` (`twistE_u`);
  * `spE`: the induced ring homomorphism `KRC_{𝕊_{E,ϖ}} → ℝ^{𝔏_E}/𝔉_E`;
  * `spE_cls`: `spE([𝐗] √u⁻ᵏ) = (q_T^{-k/2} vol_T(𝐗))_T` for every object `𝐗` of `μVF^⋄[k]` over
    `𝕊_{E,ϖ}` and every one-parameter quantifier-free code `c : VFCode 1 0 k` realizing `𝐗` at `θ`,
    with finiteness above a residue-characteristic bound independent of the choice of root `ϑ_T`;
  * `spE_cls_dx`: the same value written with `dx = q_T^{-1/2} μ_T`, `(∫_{X(T)} q_T^{-ω} dx)_T`;
  * `spE_unique`: uniqueness of `spE`;
  * `spE_other_root`: the sentence after Proposition 3.1: `√u ↦ -q_T^{1/2}` gives `spE ∘ ι`, where
    `ι = krcSign hc (S.base : Set M)` sends `x √u⁻ᵏ ↦ (-1)^k x √u⁻ᵏ`;
  * `proposition_3_1_E`: bundled statement of Proposition 3.1 and the sentence after it over
    `𝕊_{E,ϖ}`.

No literature hypothesis is required here: as in Section 3, the base `S` is taken as a henselian
`PaperBase` with `S.base = rootBase hc ϖ θ` (constructed from primitive data under paper I's
`HenselizationInputFor (rootRatField ϖ θ)` by `rootPaperBase` and `rootBase_isHenselian`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2

namespace SpecializingHK.PaperIII.Section6

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperIII.Section3

/-! ### The germ `(q_T^{-1/2})_T` in `ℝ^{𝔏_E}/𝔉_E` -/

/-- The germ `(q_T^{-1/2})_T` in `ℝ^{𝔏_E}/𝔉_E`. -/
def qHalfInvE (P : Polynomial ℤ) : Filter.Germ (largePE P) ℝ :=
  ↑(fun T : RootedLocalField P => qInvSqrt T.toPointedLocalField.carrier)

/-! ### §3.1 over `𝕊_{E,ϖ}`: grading, normalization of `KRC`, boundedness, and base change -/

section Section31

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ θ : M) (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hS in
/-- **Remark 6.1 (1), §3.1 over `𝕊_{E,ϖ}`**: the base-generic facts of §3.1 instantiated at a
`PaperBase` `S` with `S.base = rootBase hc ϖ θ`:

(i) grading of `K^⋄_{𝕊_{E,ϖ}}` (`kdGradedRing`, classes of degree `k` in piece `k`, `u` in piece `2`);
(ii) normalization identifying `KRC_{𝕊_{E,ϖ}}` with the zeroth graded piece of
`K^⋄_{𝕊_{E,ϖ}}[√u][√u⁻¹]` (`krcNormalizationKD`, `krcNormalizationKD_cls`), element decomposition
(`mem_degZero_iff`), and the parity decomposition of `K^⋄_{𝕊_{E,ϖ}}[√u]` (`sqrtRing_eq`,
`sqrtRing_unique`, `parity_vanish`);
(iii) equal classes in `K^⋄_{𝕊_{E,ϖ}}` have equal classes in `K^b μVF[k]_{𝕊_{E,ϖ}}`
(`diamond_class_bdd`);
(iv) base change from `𝕊_{E,ϖ}` to any larger base: rings, functions, integrals, `KCC`,
`fn(A, KCC)`, objects, and morphisms (`base_change`, `base_change_kcc`, `base_change_objects`,
`base_change_morphisms`), together with the inclusion `𝕊_ϖ ⊆ 𝕊_{E,ϖ}`. -/
theorem section_3_1_E :
    let T : Set M := (S.base : Set M)
    let u := Bounded.uD hc (ModelValueGroup M) T
    let hu := uD_mem_kdPiece hc T
    -- (i) grading
    (∀ {k : ℕ} (X : DiamondCategory.VFObject T k), Bounded.cls hc X ∈ kdPiece hc T k) ∧
    (u ∈ kdPiece hc T 2) ∧
    -- (ii) normalization and parity of KRC
    (∀ {k : ℕ} (X : DiamondCategory.VFObject T k),
      (krcNormalizationKD hc T (Bounded.toKRC hc (ModelValueGroup M) T (Bounded.cls hc X)) :
        KRCAlgebra.LocRing u) =
      KRCAlgebra.ofK u (Bounded.cls hc X) * KRCAlgebra.sqrtUInv u ^ k) ∧
    (∀ y : KRCAlgebra.LocRing u,
      y ∈ KRCAlgebra.degZero (kdPiece hc T) u ↔
        ∃ (s : Finset ℕ) (x : ℕ → KD hc T), (∀ k, x k ∈ kdPiece hc T k) ∧
          y = ∑ k ∈ s, KRCAlgebra.ofK u (x k) * KRCAlgebra.sqrtUInv u ^ k) ∧
    (type_of% (@KRCAlgebra.sqrtRing_eq (KD hc T) _ u)) ∧
    (type_of% (@KRCAlgebra.sqrtRing_unique (KD hc T) _ u)) ∧
    (type_of% (KRCAlgebra.parity_vanish (kdPiece hc T) u hu)) ∧
    -- (iii) diamond classes and bounded classes
    (∀ {k : ℕ}, type_of% (@diamond_class_bdd M _ _ hc _ S k)) ∧
    -- (iv) base change from S, and inclusion 𝕊_ϖ ⊆ 𝕊_{E,ϖ}
    (type_of% (base_change (fourierSetting hc S))) ∧
    (type_of% (base_change_kcc (fourierSetting hc S))) ∧
    (∀ (T' : Set M) (h : T ⊆ T'),
      (type_of% (base_change_objects hc h)) ∧ (type_of% (base_change_morphisms hc h))) ∧
    ((pointedBase hc ϖ : Set M) ⊆ T) :=
  ⟨fun X => cls_mem_kdPiece hc (S.base : Set M) X,
   uD_mem_kdPiece hc (S.base : Set M),
   fun X => krcNormalizationKD_cls hc (S.base : Set M) X,
   fun y => KRCAlgebra.mem_degZero_iff (kdPiece hc (S.base : Set M)) _ y,
   @KRCAlgebra.sqrtRing_eq (KD hc (S.base : Set M)) _ _,
   @KRCAlgebra.sqrtRing_unique (KD hc (S.base : Set M)) _ _,
   KRCAlgebra.parity_vanish (kdPiece hc (S.base : Set M)) _ (uD_mem_kdPiece hc (S.base : Set M)),
   fun {k} => @diamond_class_bdd M _ _ hc _ S k,
   base_change (fourierSetting hc S),
   base_change_kcc (fourierSetting hc S),
   fun _ h => ⟨base_change_objects hc h, base_change_morphisms hc h⟩,
   by rw [hS]; exact pointedBase_le_rootBase hc ϖ θ⟩

end Section31

/-! ### Proposition 3.1 over `𝕊_{E,ϖ}` -/

section Rooted

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial)
  (ϖ θ : M) (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

omit [CharZero (VF M)] in
include hS in
private theorem rootBase_generated_vec1 :
    let a : Fin 1 → VF M := ![⟨θ, hθ.iVF⟩]
    S.base = generatedBase hc ϖ (fun j => (a j).val) := by
  have ha : (fun j : Fin 1 => ((![⟨θ, hθ.iVF⟩] : Fin 1 → VF M) j).val) = ![θ] := by
    funext j; rw [Fin.eq_zero j]; rfl
  dsimp only
  rw [hS, rootBase_eq_generatedBase, ha]

omit [CharZero (VF M)] in
include hU in
private theorem root_tupleMatching :
    let a : Fin 1 → VF M := ![⟨θ, hθ.iVF⟩]
    TupleMatching ϖ (Sum.elim (Subtype.val ∘ a) Fin.elim0) (largePE D.P)
      RootedLocalField.toPointedLocalField (fun T => ![T.theta]) := by
  have : M ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField :=
    valuedField_of_acvf (M := M)
  have hθvf : IsVFRoot D.P θ := (isRootAt_iff_isVFRoot ϖ D.P θ).mp hθ
  have ha : Subtype.val ∘ (![⟨θ, hθ.iVF⟩] : Fin 1 → VF M) = ![θ] := by
    funext j; rw [Fin.eq_zero j]; rfl
  dsimp only
  rw [ha]
  exact tupleMatching_root D hU hθvf

include D ϖ θ hU hθ S hS hhens

private theorem exists_diamondVolE :
    ∃ (volD : Theorem726.KVF (ModelValueGroup M) S.model00 hc S.uncountable S.saturated
          modelValued_compatible S.base S.small S.nontrivialDefinableGamma →+*
          Filter.Germ (largePE D.P) ℝ),
      ∀ {k : ℕ} (A : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 1 0 k),
        c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
          (Corollary727.forgetMVF S.toGammaGroundContext hc A) →
        (∀ᶠ T in largePE D.P, c.volL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
          volD (DiamondRing.ringClass (ModelValueGroup M) hc
              (diamondUnit hc modelValued_compatible S) A) =
            ((fun T : RootedLocalField D.P =>
                (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
              RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ) := by
  let a : Fin 1 → VF M := ![⟨θ, hθ.iVF⟩]
  have ha : Subtype.val ∘ a = ![θ] := by
    funext j; rw [Fin.eq_zero j]; rfl
  obtain ⟨volD, _, hvol, _, _⟩ :=
    diamond_spec_tuple hc modelValued_compatible ϖ hU S a
      (rootBase_generated_vec1 hc D ϖ θ hθ S hS) hhens
      (largePE D.P) RootedLocalField.toPointedLocalField (fun T => ![T.theta])
      (root_tupleMatching D ϖ θ hU hθ)
  rw [ha] at hvol
  exact ⟨volD, hvol⟩

/-- `vol^◇` of Corollary I.6.4 on diamond-integral's `KVF` over a henselian `PaperBase` `S` with
`S.base = rootBase hc ϖ θ`. -/
def diamondVolE :
    Theorem726.KVF (ModelValueGroup M) S.model00 hc S.uncountable S.saturated
      modelValued_compatible S.base S.small S.nontrivialDefinableGamma →+*
      Filter.Germ (largePE D.P) ℝ :=
  Classical.choose (exists_diamondVolE hc D ϖ θ hU hθ S hS hhens)

theorem diamondVolE_spec {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k)
    (c : VFCode 1 0 k) (hcq : c.IsQF)
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    (∀ᶠ T in largePE D.P, c.volL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
      diamondVolE hc D ϖ θ hU hθ S hS hhens
          (DiamondRing.ringClass (ModelValueGroup M) hc
            (diamondUnit hc modelValued_compatible S) X) =
        ((fun T : RootedLocalField D.P =>
            (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
          RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ) :=
  Classical.choose_spec (exists_diamondVolE hc D ϖ θ hU hθ S hS hhens) X c hcq hcX

/-- `vol^◇` of Corollary I.6.4 on Fourier-ACVF's presentation of `K^⋄_{𝕊_{E,ϖ}}`. -/
def volDE : KD hc (S.base : Set M) →+* Filter.Germ (largePE D.P) ℝ :=
  (diamondVolE hc D ϖ θ hU hθ S hS hhens).comp (toDiamond hc S)

/-- The value law of `vol^◇` on the class of an object over `𝕊_{E,ϖ}`, for any one-parameter
quantifier-free code realizing the object at `θ`. The finiteness bound in `largePE D.P` does not
depend on the choice of roots `ϑ_T`. -/
theorem volDE_cls {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k)
    (c : VFCode 1 0 k) (hcq : c.IsQF)
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    (∀ᶠ T in largePE D.P, c.volL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
      volDE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc X) =
        ((fun T : RootedLocalField D.P =>
            (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
          RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ) := by
  have h := diamondVolE_spec hc D ϖ θ hU hθ S hS hhens X c hcq hcX
  refine ⟨h.1, ?_⟩
  show diamondVolE hc D ϖ θ hU hθ S hS hhens (toDiamond hc S (Bounded.cls hc X)) = _
  rw [toDiamond, Bounded.toKVF_cls]
  exact h.2

/-- The twist of `vol^◇` over `𝕊_{E,ϖ}`, as an invariant of the presentation of `K^⋄`:
`[𝐗] ↦ q_T^{-k/2} vol^◇([𝐗])` for `𝐗` of degree `k`. -/
def twistInvariantE :
    DiamondRing.RingInvariant (ModelValueGroup M) hc (Bounded.pointObject hc (S.base : Set M))
      (Filter.Germ (largePE D.P) ℝ) where
  value k X := qHalfInvE D.P ^ k * volDE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc X)
  unit := by
    show qHalfInvE D.P ^ 0 * volDE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc _) = 1
    have h1 : Bounded.cls hc (Bounded.pointObject hc (S.base : Set M)) =
        (1 : KD hc (S.base : Set M)) := DiamondRing.ringClass_one _ hc _
    rw [pow_zero, one_mul, h1, map_one]
  product k l A B := by
    show qHalfInvE D.P ^ (k + l) * volDE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc _) =
      (qHalfInvE D.P ^ k * volDE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc A)) *
        (qHalfInvE D.P ^ l * volDE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc B))
    have h1 : Bounded.cls hc (DiamondProduct.VFObject.product hc A B) =
        Bounded.cls hc A * Bounded.cls hc B := DiamondRing.ringClass_product _ hc _ A B
    rw [h1, map_mul, pow_add]
    ring
  iso k A B h := by
    show qHalfInvE D.P ^ k * volDE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc A) =
      qHalfInvE D.P ^ k * volDE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc B)
    have h1 : Bounded.cls hc A = Bounded.cls hc B := DiamondRing.ringClass_iso _ hc _ h
    rw [h1]
  empty k := by
    show qHalfInvE D.P ^ k * volDE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc _) = 0
    have h1 : Bounded.cls hc (DiamondGrothendieck.emptyObject (S := (S.base : Set M)) hc k) =
        (0 : KD hc (S.base : Set M)) := DiamondRing.ringClass_empty _ hc _ k
    rw [h1, map_zero, mul_zero]
  scissor k U X hX hP := by
    show qHalfInvE D.P ^ k * volDE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc _) +
        qHalfInvE D.P ^ k * volDE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc _) =
      qHalfInvE D.P ^ k * volDE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc U)
    have h1 := DiamondRing.ringClass_scissor (ModelValueGroup M) hc
      (Bounded.pointObject hc (S.base : Set M)) U X hX hP
    rw [← mul_add, ← map_add]
    exact congrArg (fun z => qHalfInvE D.P ^ k * volDE hc D ϖ θ hU hθ S hS hhens z) h1

/-- **The twist** `K^⋄_{𝕊_{E,ϖ}} → ℝ^{𝔏_E}/𝔉_E`, `[𝐗] ↦ q_T^{-k/2} vol^◇([𝐗])`. -/
def twistE : KD hc (S.base : Set M) →+* Filter.Germ (largePE D.P) ℝ :=
  DiamondRing.lift (twistInvariantE hc D ϖ θ hU hθ S hS hhens)

theorem twistE_cls {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k) :
    twistE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc X) =
      qHalfInvE D.P ^ k * volDE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc X) :=
  DiamondRing.lift_ringClass _ X

/-- **The twist sends `u = 𝐜₀ 𝐨₀` to `1`**: `vol_T(𝒪_T × 𝔪_T) = q_T`. -/
theorem twistE_u :
    twistE hc D ϖ θ hU hθ S hS hhens (Bounded.uD hc (ModelValueGroup M) (S.base : Set M)) = 1 := by
  have hO_real0 : codeO.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc
        (Bounded.closedDiscObject hc (Bounded.gammaNamed_one hc (S.base : Set M)))) := by
    have h := codeO_realizes hc S ϖ
    exact ⟨rfl, h.dom, fun _ => ⟨Fin.elim0, fun j => j.elim0,
      (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩
  have hM_real0 : codeM.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc
        (Bounded.openDiscObject hc (Bounded.gammaNamed_one hc (S.base : Set M)))) := by
    have h := codeM_realizes hc S ϖ
    exact ⟨rfl, h.dom, fun _ => ⟨Fin.elim0, fun j => j.elim0,
      (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩
  have hO_real := codeO.addDummyParam_realizesIn hc S.toGammaGroundContext.base ϖ θ hO_real0
  have hM_real := codeM.addDummyParam_realizesIn hc S.toGammaGroundContext.base ϖ θ hM_real0
  have hO_vol (L : PointedLocalField) : codeO.volL L Fin.elim0 Fin.elim0 = (L.q : ℝ≥0∞) := by
    have h := codeOM_volL L
    rw [volL_prod codeO codeM codeO_isQF codeM_isQF, codeM_volL, mul_one] at h
    exact h
  have hc0 : volDE hc D ϖ θ hU hθ S hS hhens (Bounded.c0 hc (ModelValueGroup M) (S.base : Set M)) =
      ((fun T : RootedLocalField D.P =>
          (codeO.addDummyParam.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
        RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ) :=
    (volDE_cls hc D ϖ θ hU hθ S hS hhens _ codeO.addDummyParam
      (codeO.addDummyParam_isQF codeO_isQF) hO_real).2
  have ho0 : volDE hc D ϖ θ hU hθ S hS hhens (Bounded.o0 hc (ModelValueGroup M) (S.base : Set M)) =
      ((fun T : RootedLocalField D.P =>
          (codeM.addDummyParam.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
        RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ) :=
    (volDE_cls hc D ϖ θ hU hθ S hS hhens _ codeM.addDummyParam
      (codeM.addDummyParam_isQF codeM_isQF) hM_real).2
  rw [Bounded.uD, map_mul]
  change twistE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc _) *
      twistE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc _) = 1
  rw [twistE_cls, twistE_cls]
  change (qHalfInvE D.P ^ 1 * volDE hc D ϖ θ hU hθ S hS hhens (Bounded.c0 hc (ModelValueGroup M) _)) *
      (qHalfInvE D.P ^ 1 * volDE hc D ϖ θ hU hθ S hS hhens (Bounded.o0 hc (ModelValueGroup M) _)) = 1
  rw [hc0, ho0]
  have hfun : (fun T : RootedLocalField D.P =>
      (qInvSqrt T.toPointedLocalField.carrier ^ 1 *
        (codeO.addDummyParam.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal) *
      (qInvSqrt T.toPointedLocalField.carrier ^ 1 *
        (codeM.addDummyParam.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal)) =
      fun _ => (1 : ℝ) := by
    funext T
    let L := T.toPointedLocalField
    rw [codeO.addDummyParam_volL L T.theta, codeM.addDummyParam_volL L T.theta,
      hO_vol L, codeM_volL, pow_one, ENNReal.toReal_natCast, ENNReal.toReal_one, mul_one]
    have hqpos : (0 : ℝ) < (L.q : ℕ) := by
      exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
    calc qInvSqrt L.carrier * (L.q : ℝ) * qInvSqrt L.carrier
        = ((L.q : ℝ) ^ (-(1 / 2 : ℝ)) * (L.q : ℝ) ^ (-(1 / 2 : ℝ))) * (L.q : ℝ) := by
          unfold qInvSqrt PointedLocalField.q; ring
      _ = (L.q : ℝ) ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) * (L.q : ℝ) := by
          rw [← Real.rpow_add hqpos]
      _ = (L.q : ℝ) ^ (-1 : ℝ) * (L.q : ℝ) := by norm_num
      _ = (L.q : ℝ)⁻¹ * (L.q : ℝ) := by rw [Real.rpow_neg_one]
      _ = 1 := inv_mul_cancel₀ hqpos.ne'
  exact congrArg (fun f : RootedLocalField D.P → ℝ => (f : Filter.Germ (largePE D.P) ℝ)) hfun

/-- **Remark 6.1 (1), Proposition 3.1**: the specialization ring homomorphism
`spE : KRC_{𝕊_{E,ϖ}} →+* ℝ^{𝔏_E}/𝔉_E`. -/
def spE : KRC hc (S.base : Set M) →+* Filter.Germ (largePE D.P) ℝ :=
  Bounded.Dehom.lift _ (twistE hc D ϖ θ hU hθ S hS hhens) (twistE_u hc D ϖ θ hU hθ S hS hhens)

/-- **Remark 6.1 (1), Proposition 3.1 (value law)**:
```
  spE ([𝐗] √u⁻ᵏ) = (q_T^{-k/2} vol_T(𝐗))_T
```
for every object `𝐗` of `μVF^⋄[k]` over `𝕊_{E,ϖ}` and every one-parameter quantifier-free code
`c : VFCode 1 0 k` realizing `𝐗` at `θ`. The finiteness bound (and germ cutoff) along `largePE D.P`
does not depend on the choice of the roots `ϑ_T`. -/
theorem spE_cls {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k)
    (c : VFCode 1 0 k) (hcq : c.IsQF)
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    (∀ᶠ T in largePE D.P, c.volL T.toPointedLocalField ![T.theta] Fin.elim0 < ⊤) ∧
      spE hc D ϖ θ hU hθ S hS hhens (Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc X)) =
        ((fun T : RootedLocalField D.P =>
          qInvSqrt T.toPointedLocalField.carrier ^ k *
            (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
          RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ) := by
  obtain ⟨hfin, hval⟩ := volDE_cls hc D ϖ θ hU hθ S hS hhens X c hcq hcX
  refine ⟨hfin, ?_⟩
  change twistE hc D ϖ θ hU hθ S hS hhens (Bounded.cls hc X) = _
  rw [twistE_cls, hval]
  rfl

/-- **Remark 6.1 (1), Proposition 3.1 (value written with `dx`)**:
```
  spE ([𝐗] √u⁻ᵏ) = (∫_{X(T)} q_T^{-ω} dx)_T.
``` -/
theorem spE_cls_dx {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k)
    (c : VFCode 1 0 k) (hcq : c.IsQF)
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    spE hc D ϖ θ hU hθ S hS hhens (Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc X)) =
      ((fun T : RootedLocalField D.P =>
        (VFCodeDx.volDx c T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
        RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ) := by
  refine (spE_cls hc D ϖ θ hU hθ S hS hhens X c hcq hcX).2.trans ?_
  have hfun : (fun T : RootedLocalField D.P =>
      qInvSqrt T.toPointedLocalField.carrier ^ k *
        (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal) =
      fun T : RootedLocalField D.P =>
        (VFCodeDx.volDx c T.toPointedLocalField ![T.theta] Fin.elim0).toReal := by
    funext T
    rw [VFCodeDx.volDx_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal]
    exact pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  exact congrArg (fun f : RootedLocalField D.P → ℝ => (f : Filter.Germ (largePE D.P) ℝ)) hfun

/-- **Remark 6.1 (1), Proposition 3.1 (uniqueness)**: `spE` is the unique ring homomorphism
`KRC_{𝕊_{E,ϖ}} →+* ℝ^{𝔏_E}/𝔉_E` sending `[𝐗] √u⁻ᵏ` to `(q_T^{-k/2} vol_T(𝐗))_T`. -/
theorem spE_unique (g : KRC hc (S.base : Set M) →+* Filter.Germ (largePE D.P) ℝ)
    (hg : ∀ {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 1 0 k),
      c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
        (Corollary727.forgetMVF S.toGammaGroundContext hc X) →
      g (Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc X)) =
        ((fun T : RootedLocalField D.P =>
          qInvSqrt T.toPointedLocalField.carrier ^ k *
            (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
          RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) :
    g = spE hc D ϖ θ hU hθ S hS hhens := by
  have hcomp : g.comp (Bounded.toKRC hc (ModelValueGroup M) _) =
      (spE hc D ϖ θ hU hθ S hS hhens).comp (Bounded.toKRC hc (ModelValueGroup M) _) := by
    refine DiamondRing.hom_ext (fun k X => ?_)
    obtain ⟨c, hcq, hcX⟩ := exists_vfCode_root hc ϖ ⟨θ, hθ.iVF⟩ S hS
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)
    exact (hg X c hcq hcX).trans (spE_cls hc D ϖ θ hU hθ S hS hhens X c hcq hcX).2.symm
  exact Ideal.Quotient.ringHom_ext hcomp

/-- **Remark 6.1 (1), sentence after Proposition 3.1**: the other square root `√u ↦ -q_T^{1/2}`
gives the ring homomorphism `KRC_{𝕊_{E,ϖ}} →+* ℝ^{𝔏_E}/𝔉_E` sending `[𝐗] √u⁻ᵏ` to
`((-q_T^{-1/2})^k vol_T(𝐗))_T`, and it equals `spE ∘ ι`, where `ι = krcSign` is the involution
`x √u⁻ᵏ ↦ (-1)^k x √u⁻ᵏ` of `KRC_{𝕊_{E,ϖ}}`. -/
theorem spE_other_root :
    ∃ sp' : KRC hc (S.base : Set M) →+* Filter.Germ (largePE D.P) ℝ,
      (∀ {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 1 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
          (Corollary727.forgetMVF S.toGammaGroundContext hc X) →
        sp' (Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc X)) =
          ↑(fun T : RootedLocalField D.P =>
            (-qInvSqrt T.toPointedLocalField.carrier) ^ k *
              (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal)) ∧
      sp' = (spE hc D ϖ θ hU hθ S hS hhens).comp (krcSign hc (S.base : Set M)) := by
  let sp0 := spE hc D ϖ θ hU hθ S hS hhens
  let toK := Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M)
  let sign := DiamondRing.lift (signInvariant hc (S.base : Set M))
  have hu : (sp0.comp (toK.comp sign)) (Bounded.uD hc (ModelValueGroup M) (S.base : Set M)) = 1 := by
    rw [RingHom.comp_apply, RingHom.comp_apply, sign_uD, map_one]
  let spNeg := Bounded.Dehom.lift _ (sp0.comp (toK.comp sign)) hu
  refine ⟨spNeg, ?_, ?_⟩
  · intro k X c hcq hcX
    change sp0 (toK (DiamondRing.lift (signInvariant hc (S.base : Set M)) (Bounded.cls hc X))) = _
    have hsign : DiamondRing.lift (signInvariant hc (S.base : Set M)) (Bounded.cls hc X) =
        (-1 : KD hc (S.base : Set M)) ^ k * Bounded.cls hc X :=
      DiamondRing.lift_ringClass _ X
    rw [hsign, map_mul, map_pow, map_neg, map_one, map_mul, map_pow, map_neg, map_one]
    rw [(spE_cls hc D ϖ θ hU hθ S hS hhens X c hcq hcX).2]
    apply congrArg (fun f : RootedLocalField D.P → ℝ => (f : Filter.Germ (largePE D.P) ℝ))
    funext T
    rw [neg_eq_neg_one_mul, mul_pow, mul_assoc]
    rfl
  · apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Bounded.dehom_surjective _ x
    rfl

/-- **Remark 6.1 (1), Proposition 3.1 (bundled)** over `𝕊_{E,ϖ} = dcl(ϑ, ϖ)`:
for a henselian `PaperBase` `S` with `S.base = rootBase hc ϖ θ`,

(i) `spE : KRC_{𝕊_{E,ϖ}} →+* ℝ^{𝔏_E}/𝔉_E` satisfies
```
  spE ([𝐗] √u⁻ᵏ) = (q_T^{-k/2} vol_T(𝐗))_T = (∫_{X(T)} q_T^{-ω} dx)_T
```
for every object `𝐗` of `μVF^⋄[k]` over `𝕊_{E,ϖ}` and every one-parameter quantifier-free code of
`𝐗` at `θ`, with finiteness above a single bound `N` independent of the choice of roots `ϑ_T`;
(ii) every object `𝐗` of `μVF^⋄[k]` over `𝕊_{E,ϖ}` admits such a one-parameter quantifier-free code;
(iii) `spE` is the unique ring homomorphism with these values;
(iv) the other square root `√u ↦ -q_T^{1/2}` gives `spE ∘ ι`, where `ι = krcSign` is the
involution `x √u⁻ᵏ ↦ (-1)^k x √u⁻ᵏ`. -/
theorem proposition_3_1_E :
    (∀ {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 1 0 k),
      c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
        (Corollary727.forgetMVF S.toGammaGroundContext hc X) →
      (∃ N : ℕ, ∀ (L : PointedLocalField), N < L.p →
        ∀ (y : L.carrier), D.P.eval₂ (Int.castRingHom L.carrier) y = 0 →
          c.volL L ![y] Fin.elim0 < ⊤) ∧
      spE hc D ϖ θ hU hθ S hS hhens (Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc X)) =
        ((fun T : RootedLocalField D.P =>
          qInvSqrt T.toPointedLocalField.carrier ^ k *
            (c.volL T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
          RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ) ∧
      spE hc D ϖ θ hU hθ S hS hhens (Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc X)) =
        ((fun T : RootedLocalField D.P =>
          (VFCodeDx.volDx c T.toPointedLocalField ![T.theta] Fin.elim0).toReal :
          RootedLocalField D.P → ℝ) : Filter.Germ (largePE D.P) ℝ)) ∧
    (∀ {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k),
      ∃ c : VFCode 1 0 k, c.IsQF ∧
        c.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
          (Corollary727.forgetMVF S.toGammaGroundContext hc X)) ∧
    (type_of% (spE_unique hc D ϖ θ hU hθ S hS hhens)) ∧
    (type_of% (spE_other_root hc D ϖ θ hU hθ S hS hhens)) ∧
    (∀ {k : ℕ}, type_of% (@krcSign_cls M _ _ hc (S.base : Set M) k)) ∧
    Function.Involutive (krcSign hc (S.base : Set M)) :=
  ⟨fun X c hcq hcX =>
      ⟨(eventually_largePE_uniform_iff _).mp (spE_cls hc D ϖ θ hU hθ S hS hhens X c hcq hcX).1,
       (spE_cls hc D ϖ θ hU hθ S hS hhens X c hcq hcX).2,
       spE_cls_dx hc D ϖ θ hU hθ S hS hhens X c hcq hcX⟩,
   fun X => exists_vfCode_root hc ϖ ⟨θ, hθ.iVF⟩ S hS
     (Corollary727.forgetMVF S.toGammaGroundContext hc X),
   spE_unique hc D ϖ θ hU hθ S hS hhens,
   spE_other_root hc D ϖ θ hU hθ S hS hhens,
   fun {k} => @krcSign_cls M _ _ hc (S.base : Set M) k,
   krcSign_involutive hc (S.base : Set M)⟩

end Rooted

end SpecializingHK.PaperIII.Section6
