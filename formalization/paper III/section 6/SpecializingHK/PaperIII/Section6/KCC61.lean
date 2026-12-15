import SpecializingHK.PaperIII.Section6.KCC61Aux1

/-!
# Paper III, Remark 6.1 (1): Proposition 3.5 over `𝕊_{E,ϖ}` and `𝔓_E`

Extension of Proposition 3.5 (`\label{sp:KCC}`, the complex specialization of `KCC` and of
functions with values in `KCC`, together with definable-family laws and closure) to the
number-field base `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` and the pairs `(T, ψ)` (`CharPairE D.P`, filter
`largePPE D.P`) of Remark 6.1 (1):

> "The complex specialization takes values in the ring of complex-valued functions on the pairs
> `(L, ψ)` with `L ∈ 𝔏_E` and `ψ ∈ Ψ_L`, modulo agreement for `p_L` large."

* **Local values**:
  * `loc1E`: `Φ_T(d) = repLocalE R T ![d]` for `Φ ∈ fn^b(Ω)` over `𝕊_{E,ϖ}`;
  * `locCE`: `f_{T,ψ}(a) = ∑_{d ∈ T/𝔪_T} F_T(d, a) ψ(d)` for `f ∈ fn(A, KCC)` over `𝕊_{E,ϖ}`
    (character coordinate first, following Fourier-ACVF).
* **Definable-family laws and closure over `𝕊_{E,ϖ}`**:
  `proposition_3_5_family_indep_E`, `proposition_3_5_family_ring_E`,
  `proposition_3_5_family_slices_E`, `KCCFamily.exists_add_mul_E`, `proposition_3_5_3_family_E`,
  `proposition_3_5_4_family_E`, `proposition_3_5_5_family_integral_E`,
  `KRCFamily.exists_fnOmega_mul_E`, `KCCFamily.exists_toKCC_E`, `KCCFamily.exists_exp_E`,
  `KCCFamily.exists_integral_E`, each with one residue-characteristic bound `N` independent of the
  choice of root `ϑ_T`, character `ψ ∈ Ψ_T`, and parameters `b ∈ C(T)`.
* **Single-function Proposition 3.5 over `𝕊_{E,ϖ}`**:
  * `proposition_3_5_1_E`–`proposition_3_5_3_E`: `𝔪_T`-invariance and uniform open-ball support
    `𝔬(0, m v(ϖ))(T)` (with `m : ℤ` independent of `T`), vanishing of `spPsi` on `fn^b(VF/𝒪)`, and
    normalized convolution;
  * `spCE : KCC (fourierSetting hc S) →+* Filter.Germ (largePPE D.P) ℂ`, with `spCE_mk`,
    `spCE_unique`, `spCE_toKCC` (compatibility with `spE` via `toPPE`), `spCE_exp` (values on
    `exp(a)` via `IsSpecOfE`), and `proposition_3_5_4_E`;
  * `proposition_3_5_5_E`, `proposition_3_5_5_hom_E` (ring-without-unit homomorphism on
    `fn(A, KCC)` into `Filter.Germ (largeTAE D.P α) ℂ`), `proposition_3_5_5_slices_E`,
    `proposition_3_5_5_prPerm_E` (partial integrals via `innerIFn` and `permIFn`), and
    `proposition_3_5_5_affine_E` (affine substitutions in the `VFⁿ` variables).
* **Bundled statement**: `proposition_3_5_E`.

As in Section 3, no literature hypothesis is required: `S` is taken as a `PaperBase M` with
`S.base = rootBase hc ϖ θ` (and `IsHenselian S.base` only where `spE` enters). The parity
non-injectivity sentence after Proposition 3.5 (`spE_not_injective_odd`, `spE_not_injective_even`)
is established in `Spec62`.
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
open SpecializingHK.PaperII.Section5 (Psi)
open SpecializingHK.PaperIII.Section3
open SpecializingHK.PaperIII.Section4 (autVF transportKRC transportFn transportKCC
  transportKCC_toKCC transportKCC_exp)
open SpecializingHK.PaperIII.Section4.TransportsAux

/-! ### Local values `loc1E` and `locCE` over `𝕊_{E,ϖ}` -/

section LocalDefs

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  (ϖ θ : M) (hθ : iVF θ) (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

/-- **`Φ_T(d) = repLocalE R T ![d]`** for a function on `VF` over `𝕊_{E,ϖ}` with representative
`R`, evaluated at `T ∈ 𝔏_E` and `d ∈ T`. -/
def loc1E {P : Polynomial ℤ} (R : Bounded.Rep (M := M) (S.base : Set M) 1)
    (T : RootedLocalField P) (d : T.toPointedLocalField.carrier) : ℝ :=
  repLocalE hc ϖ θ hθ S hS R T ![d]

/-- **`f_{T,ψ}(a) = ∑_{d ∈ T/𝔪_T} F_T(d, a) ψ(d)`** for a representative `R` on `VF^{1 + n}` over
`𝕊_{E,ϖ}` (character coordinate first, following Fourier-ACVF), evaluated at `(T, ψ) ∈ 𝔓_E` and
`a ∈ T^n`. -/
def locCE {P : Polynomial ℤ} {n : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (T : RootedLocalField P) (ψ : AddChar T.toPointedLocalField.carrier ℂ)
    (a : Fin n → T.toPointedLocalField.carrier) : ℂ :=
  ∑ᶠ d : T.toPointedLocalField.carrier ⧸ mmSub T.toPointedLocalField.carrier,
    (repLocalE hc ϖ θ hθ S hS R T (Fin.append ![Quotient.out d] a) : ℂ) * ψ (Quotient.out d)

theorem locCE_eq_spPsi {P : Polynomial ℤ} {n : ℕ}
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (T : RootedLocalField P) (ψ : AddChar T.toPointedLocalField.carrier ℂ)
    (a : Fin n → T.toPointedLocalField.carrier) :
    locCE hc ϖ θ hθ S hS R T ψ a =
      spPsi (fun d => repLocalE hc ϖ θ hθ S hS R T (Fin.append ![d] a)) ψ := rfl

theorem repToKCCFamily_loc_eq_locCE {P : Polynomial ℤ} {n : ℕ}
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (T : RootedLocalField P) (ψ : AddChar T.toPointedLocalField.carrier ℂ)
    (a : Fin n → T.toPointedLocalField.carrier) :
    (repToKCCFamily hc ϖ θ hθ S hS R).loc T.toPointedLocalField ψ ![T.theta] a =
      locCE hc ϖ θ hθ S hS R T ψ a :=
  repToKCCFamily_loc hc ϖ θ hθ S hS R T ψ a

theorem repToKCCFamily_zero_loc_eq_spPsi {P : Polynomial ℤ}
    (R : Bounded.Rep (M := M) (S.base : Set M) 1)
    (T : RootedLocalField P) (ψ : AddChar T.toPointedLocalField.carrier ℂ) :
    (repToKCCFamily hc ϖ θ hθ S hS (n := 0) R).loc T.toPointedLocalField ψ ![T.theta] Fin.elim0 =
      spPsi (loc1E hc ϖ θ hθ S hS R T) ψ :=
  repToKCCFamily_zero_loc hc ϖ θ hθ S hS R T ψ

end LocalDefs

/-! ### Proposition 3.5 for definable families over `𝕊_{E,ϖ}` and closure -/

section FamiliesKCCE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (5) for families over `𝕊_{E,ϖ}`, independence**:
two definable families of representatives of the same family `f b ∈ fn(VFⁿ, KCC)` over `𝕊_{E,ϖ}⟨b⟩`
have the same local values for `p_T > N`, with one bound `N` independent of the choice of roots
`ϑ_T`, characters `ψ ∈ Ψ_T`, parameters `b ∈ C(T)`, and arguments `a`. -/
theorem proposition_3_5_family_indep_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n) (H H' : KCCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hH' : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H'.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∀ a : Fin n → T.toPointedLocalField.carrier,
          H.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) a =
            H'.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) a := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := FamilyKCCAux.proposition_3_5_family_indep_aux hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjIFn hc D ϖ θ hU hθ S hS f) H H'
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ f H' hH' c hcG)
  exact ⟨N, fun T hT ψ hψ b hb a => hN T.toPointedLocalField hT ψ hψ (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb) a⟩

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (5) for families over `𝕊_{E,ϖ}`, sums and products**:
sums and pointwise products (`mulIFn`) of definable families over `𝕊_{E,ϖ}⟨b⟩` specialize to sums
and products for `p_T > N`, with one bound `N` independent of the roots `ϑ_T`, characters `ψ`,
parameters `b ∈ C(T)`, and arguments `a`. -/
theorem proposition_3_5_family_ring_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (f g : (b : Fin p → VF M) → IFn (settingAtE hc S b) n) (H G Hs Hm : KCCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hG : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (g b))
    (hHs : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Hs.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b + g b))
    (hHm : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Hm.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (FourierSection4.Bdd.mulIFn (settingAtE hc S b) n (f b) (g b))) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∀ a : Fin n → T.toPointedLocalField.carrier,
          Hs.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) a =
            H.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) a +
              G.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) a ∧
          Hm.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) a =
            H.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) a *
              G.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) a := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N₁, hN₁⟩ := FamilyKCCAux.proposition_3_5_family_add_aux hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjIFn hc D ϖ θ hU hθ S hS f) (rootConjIFn hc D ϖ θ hU hθ S hS g) H G Hs
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ g G hG c hcG)
    (fun c hcG => by
      have hcRoot := ((holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG).1
      rw [← rootConjIFn_add hc D ϖ θ hU hθ S hS f g c hcRoot]
      exact rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ (fun b => f b + g b) Hs hHs c hcG)
  obtain ⟨N₂, hN₂⟩ := FamilyKCCAux.proposition_3_5_family_mul_aux hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjIFn hc D ϖ θ hU hθ S hS f) (rootConjIFn hc D ϖ θ hU hθ S hS g) H G Hm
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ g G hG c hcG)
    (fun c hcG => by
      have hcRoot := ((holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG).1
      rw [← rootConjIFn_mul hc D ϖ θ hU hθ S hS f g c hcRoot]
      exact rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ
        (fun b => FourierSection4.Bdd.mulIFn (settingAtE hc S b) n (f b) (g b)) Hm hHm c hcG)
  refine ⟨max N₁ N₂, fun T hT ψ hψ b hb a => ?_⟩
  have hG := (holdsAt_rootGuard_rooted_iff T γ b).mpr hb
  exact ⟨hN₁ T.toPointedLocalField ((le_max_left _ _).trans_lt hT) ψ hψ _ hG a,
         hN₂ T.toPointedLocalField ((le_max_right _ _).trans_lt hT) ψ hψ _ hG a⟩

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (1), (2) for families over `𝕊_{E,ϖ}`**:
for `p_T > N` (with `N` independent of the roots `ϑ_T`, characters `ψ`, parameters `b ∈ C(T)`, and
arguments `a`), the slices of a definable family `H` are invariant under `𝔪_T` and vanish outside a
ball (depending on `(T, b)`), so the character sums are finite; if `f b = 0` in `IFn` for all
`b ∈ C`, the local values `H.loc` vanish. -/
theorem proposition_3_5_family_slices_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n) (H : KCCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        (∀ (a : Fin n → T.toPointedLocalField.carrier) (d e : T.toPointedLocalField.carrier),
          e ∈ maxIdeal T.toPointedLocalField.carrier →
          H.slice T.toPointedLocalField (Fin.append ![T.theta] b) a (d + e) =
            H.slice T.toPointedLocalField (Fin.append ![T.theta] b) a d) ∧
        (∃ j : ℤ, ∀ (a : Fin n → T.toPointedLocalField.carrier)
            (d : T.toPointedLocalField.carrier),
          ¬ ((j : WithTop ℤ) < ord T.toPointedLocalField.carrier d) →
          H.slice T.toPointedLocalField (Fin.append ![T.theta] b) a d = 0) ∧
        ((∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) → f b = 0) →
          ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ a : Fin n → T.toPointedLocalField.carrier,
            H.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) a = 0) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := FamilyKCCAux.proposition_3_5_family_slices_aux hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjIFn hc D ϖ θ hU hθ S hS f) H
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
  refine ⟨N, fun T hT b hb => ?_⟩
  obtain ⟨hinv, hsupp, hvan⟩ := hN T.toPointedLocalField hT (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb)
  refine ⟨hinv, hsupp, fun hf0 ψ hψ a => hvan (fun c hcG => ?_) ψ hψ a⟩
  obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
  rw [rootConjIFn_of_root hc D ϖ θ hU hθ S hS f c hcRoot,
    hf0 _ ((rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ), map_zero]

include hU hS in
/-- **Sums and products of definable families in `fn(VFⁿ, KCC)` over `𝕊_{E,ϖ}⟨b⟩`** are definable
families. -/
theorem KCCFamily.exists_add_mul_E {p n : ℕ} (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0))
    (f g : (b : Fin p → VF M) → IFn (settingAtE hc S b) n) (H G : KCCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hG : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (g b)) :
    ∃ Hs Hm : KCCFamily (1 + p) n,
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        Hs.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b + g b)) ∧
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        Hm.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
          (FourierSection4.Bdd.mulIFn (settingAtE hc S b) n (f b) (g b))) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨Hs, Hm, hHs, hHm⟩ := Section3.KCCFamily.exists_add_mul hc ϖ S₀ (rootGuard D.P γ)
    (rootConjIFn hc D ϖ θ hU hθ S hS f) (rootConjIFn hc D ϖ θ hU hθ S hS g) H G
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ g G hG c hcG)
  refine ⟨Hs, Hm, fun b hb => ?_, fun b hb => ?_⟩
  · let c := Fin.append ![⟨θ, hθ.iVF⟩] b
    have hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c) :=
      (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mpr ⟨holds_rootFormula_append hθ b, hb⟩
    have hEq : (FirstOrder.Language.Equiv.refl LRV M) ''
        ((settingAt hc S₀ c).C.base : Set M) = ((settingAtE hc S b).C.base : Set M) := by
      rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
    have hrep := (hHs c hcG).transport hc ϖ (FirstOrder.Language.Equiv.refl LRV M) rfl hEq
    have hback : transportIFn (FirstOrder.Language.Equiv.refl LRV M) hEq
        (rootConjIFn hc D ϖ θ hU hθ S hS f c + rootConjIFn hc D ϖ θ hU hθ S hS g c) = f b + g b := by
      rw [map_add, transportBack_rootConjIFn_at_θ hc D ϖ θ hU hθ S hS f b,
        transportBack_rootConjIFn_at_θ hc D ϖ θ hU hθ S hS g b]
    rwa [hback] at hrep
  · let c := Fin.append ![⟨θ, hθ.iVF⟩] b
    have hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c) :=
      (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mpr ⟨holds_rootFormula_append hθ b, hb⟩
    have hEq : (FirstOrder.Language.Equiv.refl LRV M) ''
        ((settingAt hc S₀ c).C.base : Set M) = ((settingAtE hc S b).C.base : Set M) := by
      rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
    have hrep := (hHm c hcG).transport hc ϖ (FirstOrder.Language.Equiv.refl LRV M) rfl hEq
    have hback : transportIFn (FirstOrder.Language.Equiv.refl LRV M) hEq
        (FourierSection4.Bdd.mulIFn (settingAt hc S₀ c) n
          (rootConjIFn hc D ϖ θ hU hθ S hS f c) (rootConjIFn hc D ϖ θ hU hθ S hS g c)) =
        FourierSection4.Bdd.mulIFn (settingAtE hc S b) n (f b) (g b) := by
      rw [transportIFn_mulIFn, transportBack_rootConjIFn_at_θ hc D ϖ θ hU hθ S hS f b,
        transportBack_rootConjIFn_at_θ hc D ϖ θ hU hθ S hS g b]
    rwa [hback] at hrep

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (3) for families over `𝕊_{E,ϖ}`**:
for definable families `Φ_b, Ψ_b ∈ fn^b(Ω)` over `𝕊_{E,ϖ}⟨b⟩` with families of representatives
`H`, `G`, and a family `Hm` representing `Φ_b * Ψ_b`, for `p_T > N` (independent of the roots `ϑ_T`,
characters `ψ`, and parameters `b ∈ C(T)`),
```
  (Φ_b * Ψ_b)_T(a) = ∑_{x ∈ T/𝔪_T} Φ_{b, T}(x) Ψ_{b, T}(a - x)
```
and `sp_ψ(Φ_b * Ψ_b) = sp_ψ(Φ_b) sp_ψ(Ψ_b)`. -/
theorem proposition_3_5_3_family_E {p : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (Φ Ψ : (b : Fin p → VF M) → FnOmega (settingAtE hc S b)) (H G Hm : KRCFamily (1 + p) 1)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (Φ b).1)
    (hG : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (Ψ b).1)
    (hHm : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Hm.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (Φ b * Ψ b).1) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        (∀ a : T.toPointedLocalField.carrier,
          Hm.loc T.toPointedLocalField (Fin.append ![T.theta] b) ![a] =
            ∑ᶠ x : T.toPointedLocalField.carrier ⧸ mmSub T.toPointedLocalField.carrier,
              H.loc T.toPointedLocalField (Fin.append ![T.theta] b) ![Quotient.out x] *
                G.loc T.toPointedLocalField (Fin.append ![T.theta] b) ![a - Quotient.out x]) ∧
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
          spPsi (fun d => Hm.loc T.toPointedLocalField (Fin.append ![T.theta] b) ![d]) ψ =
            spPsi (fun d => H.loc T.toPointedLocalField (Fin.append ![T.theta] b) ![d]) ψ *
              spPsi (fun d => G.loc T.toPointedLocalField (Fin.append ![T.theta] b) ![d]) ψ := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := Section3.proposition_3_5_3_family hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjFnOmega hc D ϖ θ hU hθ S hS Φ) (rootConjFnOmega hc D ϖ θ hU hθ S hS Ψ) H G Hm
    (fun c hcG => by
      have hcRoot := ((holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG).1
      rw [rootConjFnOmega_val hc D ϖ θ hU hθ S hS Φ c hcRoot]
      exact rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ (fun b => (Φ b).1) H hH c hcG)
    (fun c hcG => by
      have hcRoot := ((holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG).1
      rw [rootConjFnOmega_val hc D ϖ θ hU hθ S hS Ψ c hcRoot]
      exact rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ (fun b => (Ψ b).1) G hG c hcG)
    (fun c hcG => by
      have hcRoot := ((holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG).1
      rw [← rootConjFnOmega_mul hc D ϖ θ hU hθ S hS Φ Ψ c hcRoot,
        rootConjFnOmega_val hc D ϖ θ hU hθ S hS (fun b => Φ b * Ψ b) c hcRoot]
      exact rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ (fun b => (Φ b * Ψ b).1) Hm hHm c hcG)
  exact ⟨N, fun T hT b hb => hN T.toPointedLocalField hT (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb)⟩

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (4) for families over `𝕊_{E,ϖ}`**:
(a) on `KRC ⊆ KCC`, a definable family `F` representing `toKCC (x b)` agrees with a family `H`
representing `x b` for `p_T > N`;
(b) for `a(b) ∈ VF(𝕊_{E,ϖ}⟨b⟩)` defined by a quantifier-free graph `ν` (first variable `ϑ`) with
local specializations `aT T b`, a definable family `F` representing `exp(a(b))` specializes to
`ψ(aT T b)` for `p_T > N`. In both parts `N` is independent of the roots `ϑ_T`, characters `ψ`,
and parameters `b ∈ C(T)`. -/
theorem proposition_3_5_4_family_E {p : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF) :
    (∀ (x : (b : Fin p → VF M) → KR (settingAtE hc S b))
      (g : (b : Fin p → VF M) → (settingAtE hc S b).Fun 0)
      (h : (b : Fin p → VF M) → IFn (settingAtE hc S b) 0)
      (H : KRCFamily (1 + p) 0) (F : KCCFamily (1 + p) 0),
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        Setting.Fun.integral (settingAtE hc S b) (g b) = x b) →
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        integralIFn (settingAtE hc S b) 0 (h b) = toKCC (settingAtE hc S b) (x b)) →
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (g b)) →
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        F.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (h b)) →
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ b : Fin p → T.toPointedLocalField.carrier,
          T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
          F.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) Fin.elim0 =
            (H.loc T.toPointedLocalField (Fin.append ![T.theta] b) Fin.elim0 : ℂ)) ∧
    (∀ (a : (b : Fin p → VF M) → VF M)
      (ha : ∀ b, (a b).val ∈ ((settingAtE hc S b).C.base : Set M))
      (ν : LRVpt.Formula (Fin ((1 + p) + 1) ⊕ Fin 0))
      (aT : ∀ T : RootedLocalField D.P,
        (Fin p → T.toPointedLocalField.carrier) → T.toPointedLocalField.carrier)
      (h : (b : Fin p → VF M) → IFn (settingAtE hc S b) 0) (F : KCCFamily (1 + p) 0),
      ν.IsQF →
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        ∀ z : VF M, Holds ϖ ν (vfAssign (Fin.snoc (Fin.append ![⟨θ, hθ.iVF⟩] b) z)) ↔ z = a b) →
      (∀ᶠ T in largePE D.P, ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∀ z : T.toPointedLocalField.carrier,
          T.toPointedLocalField.HoldsAt ν (Fin.snoc (Fin.append ![T.theta] b) z) Fin.elim0 ↔
            z = aT T b) →
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        integralIFn (settingAtE hc S b) 0 (h b) = kccExp (settingAtE hc S b) (a b) (ha b)) →
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        F.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (h b)) →
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ b : Fin p → T.toPointedLocalField.carrier,
          T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
          F.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) Fin.elim0 = ψ (aT T b)) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  have hfam := Section3.proposition_3_5_4_family hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
  refine ⟨?_, ?_⟩
  · intro x g h H F hg hh hH hF
    obtain ⟨N, hN⟩ := hfam.1 (rootConjKRC hc D ϖ θ hU hθ S hS x)
      (rootConjFun hc D ϖ θ hU hθ S hS g) (rootConjIFn hc D ϖ θ hU hθ S hS h) H F
      (fun c hcG => by
        obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
        rw [rootConjFun_of_root hc D ϖ θ hU hθ S hS g c hcRoot,
          rootConjKRC_of_root hc D ϖ θ hU hθ S hS x c hcRoot,
          transportSettingFun_integral, hg _ ((rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ)])
      (fun c hcG => by
        obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
        rw [rootConjIFn_of_root hc D ϖ θ hU hθ S hS h c hcRoot,
          rootConjKRC_of_root hc D ϖ θ hU hθ S hS x c hcRoot,
          transportIFn_integralIFn, hh _ ((rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ),
          transportKCC_toKCC])
      (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ g H hH c hcG)
      (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ h F hF c hcG)
    exact ⟨N, fun T hT ψ hψ b hb => hN T.toPointedLocalField hT ψ hψ (Fin.append ![T.theta] b)
      ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb)⟩
  · intro a ha ν aT h F hνq hνM haT hh hF
    let aL (L : PointedLocalField) (c : Fin (1 + p) → L.carrier) : L.carrier :=
      if h : D.P.eval₂ (Int.castRingHom L.carrier) (c 0) = 0 then
        aT ⟨L, c 0, h⟩ (fun j => c (Fin.natAdd 1 j))
      else 0
    have haL : ∀ᶠ L in largeP, ∀ c : Fin (1 + p) → L.carrier,
        L.HoldsAt (rootGuard D.P γ) c Fin.elim0 → ∀ z : L.carrier,
          L.HoldsAt ν (Fin.snoc c z) Fin.elim0 ↔ z = aL L c := by
      obtain ⟨N₁, hN₁⟩ := (eventually_largePE_iff _).mp haT
      refine (eventually_largeP_iff _).mpr ⟨N₁, fun L hL c hcL z => ?_⟩
      obtain ⟨hroot, hcγ⟩ := (holdsAt_rootGuard_iff L D.P γ c).mp hcL
      have hcEq := append_head_tail c
      rw [← hcEq] at hcγ ⊢
      refine (hN₁ ⟨L, c 0, hroot⟩ hL (fun j => c (Fin.natAdd 1 j)) hcγ z).trans ?_
      simp only [aL, hcEq, dite_eq_left hroot]
    obtain ⟨N, hN⟩ := hfam.2 (rootConjElem D ϖ θ hU hθ S a)
      (rootConjElem_mem hc D ϖ θ hU hθ S hS a ha) ν aL
      (rootConjIFn hc D ϖ θ hU hθ S hS h) F hνq
      (rootConjElem_graph D ϖ θ hU hθ S γ a ν hνM) haL
      (fun c hcG => by
        obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
        rw [rootConjIFn_of_root hc D ϖ θ hU hθ S hS h c hcRoot,
          transportIFn_integralIFn, hh _ ((rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ),
          transportKCC_exp]
        have helem : autVF (rootConjAut D ϖ θ hU hθ S c hcRoot)
            (a (rootConjTail D ϖ θ hU hθ S c hcRoot)) = rootConjElem D ϖ θ hU hθ S a c :=
          (rootConjElem_of_root D ϖ θ hU hθ S a c hcRoot).symm
        generalize_proofs h1 h2
        revert h1 h2
        rw [helem]
        intro h1 h2
        rfl)
      (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ h F hF c hcG)
    refine ⟨N, ?_⟩
    rintro ⟨L, θT, hθT⟩ hT ψ hψ b hb
    have hspec := hN L hT ψ hψ (Fin.append ![θT] b)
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
    have haTeq : aL L (Fin.append ![θT] b) = aT ⟨L, θT, hθT⟩ b := by
      unfold aL
      rw [dite_eq_left hroot, htail]
      let f : {r : L.carrier // D.P.eval₂ (Int.castRingHom L.carrier) r = 0} → L.carrier :=
        fun y => aT ⟨L, y.1, y.2⟩ b
      exact congrArg f hsub
    rwa [haTeq] at hspec

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (5) for families over `𝕊_{E,ϖ}`, integrals**:
for `A_b = {a | α(ϑ, b, a)}` with `α` quantifier-free, `f b ∈ fn(A_b, KCC)`, and a definable family
`G` representing functions `g b` on `VF⁰` with `∫ g b = ∫ f b`, for `p_T > N` (independent of the
roots `ϑ_T`, characters `ψ`, and parameters `b ∈ C(T)`),
```
  sp_ψ(∫_{A_b} f_b) = ∫_{A_b(T)} f_{b, T, ψ} dx.
``` -/
theorem proposition_3_5_5_family_integral_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin ((1 + p) + n) ⊕ Fin 0)) (hα : α.IsQF)
    (f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n)
    (hf : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      f b ∈ ifnAKCC (settingAtE hc S b) n
        {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) a))})
    (g : (b : Fin p → VF M) → IFn (settingAtE hc S b) 0)
    (hg : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      integralIFn (settingAtE hc S b) 0 (g b) = integralIFn (settingAtE hc S b) n (f b))
    (H : KCCFamily (1 + p) n) (G : KCCFamily (1 + p) 0)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hG : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (g b)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        G.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) Fin.elim0 =
          ∫ a in {a : Fin n → T.toPointedLocalField.carrier |
              T.toPointedLocalField.HoldsAt α (Fin.append (Fin.append ![T.theta] b) a) Fin.elim0},
            H.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) a
              ∂(dxMeasure T.toPointedLocalField.carrier n) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := Section3.proposition_3_5_5_family_integral hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootGuard D.P γ) (rootGuard_isQF D.P hγ) α hα
    (rootConjIFn hc D ϖ θ hU hθ S hS f)
    (fun c hcG => by
      obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
      exact rootConjIFn_ifnAKCC hc D ϖ θ hU hθ S hS α f c hcRoot
        (hf _ ((rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ)))
    (rootConjIFn hc D ϖ θ hU hθ S hS g)
    (fun c hcG => by
      obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
      rw [rootConjIFn_of_root hc D ϖ θ hU hθ S hS g c hcRoot,
        rootConjIFn_of_root hc D ϖ θ hU hθ S hS f c hcRoot,
        transportIFn_integralIFn, transportIFn_integralIFn,
        hg _ ((rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ)])
    H G
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ g G hG c hcG)
  exact ⟨N, fun T hT ψ hψ b hb => hN T.toPointedLocalField hT ψ hψ (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb)⟩

/-! #### Closure of definable families over `𝕊_{E,ϖ}` under the Proposition 3.5 operations -/

include hU hS in
/-- **Products in `fn^b(Ω)` of definable families over `𝕊_{E,ϖ}⟨b⟩`** are definable families. -/
theorem KRCFamily.exists_fnOmega_mul_E {p : ℕ} (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0))
    (Φ Ψ : (b : Fin p → VF M) → FnOmega (settingAtE hc S b)) (H G : KRCFamily (1 + p) 1)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (Φ b).1)
    (hG : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (Ψ b).1) :
    ∃ Hm : KRCFamily (1 + p) 1, ∀ b : Fin p → VF M,
      Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Hm.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (Φ b * Ψ b).1 := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨Hm, hHm⟩ := Section3.KRCFamily.exists_fnOmega_mul hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootGuard D.P γ)
    (rootConjFnOmega hc D ϖ θ hU hθ S hS Φ) (rootConjFnOmega hc D ϖ θ hU hθ S hS Ψ) H G
    (fun c hcG => by
      have hcRoot := ((holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG).1
      rw [rootConjFnOmega_val hc D ϖ θ hU hθ S hS Φ c hcRoot]
      exact rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ (fun b => (Φ b).1) H hH c hcG)
    (fun c hcG => by
      have hcRoot := ((holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG).1
      rw [rootConjFnOmega_val hc D ϖ θ hU hθ S hS Ψ c hcRoot]
      exact rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ (fun b => (Ψ b).1) G hG c hcG)
  refine ⟨Hm, fun b hb => ?_⟩
  let c := Fin.append ![⟨θ, hθ.iVF⟩] b
  have hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c) := holds_rootFormula_append hθ b
  have hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c) :=
    (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mpr ⟨hcRoot, hb⟩
  have hEq : (FirstOrder.Language.Equiv.refl LRV M) ''
      ((settingAt hc S₀ c).C.base : Set M) = ((settingAtE hc S b).C.base : Set M) := by
    rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
  have hrep := (hHm c hcG).transport hc ϖ (FirstOrder.Language.Equiv.refl LRV M) rfl hEq
  rw [← rootConjFnOmega_mul hc D ϖ θ hU hθ S hS Φ Ψ c hcRoot,
    rootConjFnOmega_val hc D ϖ θ hU hθ S hS (fun b => Φ b * Ψ b) c hcRoot,
    transportBack_rootConjFun_at_θ hc D ϖ θ hU hθ S hS (fun b => (Φ b * Ψ b).1) b] at hrep
  exact hrep

include hU hS in
/-- **The images in `KCC` of a definable family of elements of `KRC` over `𝕊_{E,ϖ}⟨b⟩`** form a
definable family. -/
theorem KCCFamily.exists_toKCC_E {p : ℕ} (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0))
    (x : (b : Fin p → VF M) → KR (settingAtE hc S b))
    (g : (b : Fin p → VF M) → (settingAtE hc S b).Fun 0) (H : KRCFamily (1 + p) 0)
    (hg : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Setting.Fun.integral (settingAtE hc S b) (g b) = x b)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (g b)) :
    ∃ (h : (b : Fin p → VF M) → IFn (settingAtE hc S b) 0) (F : KCCFamily (1 + p) 0),
      ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        integralIFn (settingAtE hc S b) 0 (h b) = toKCC (settingAtE hc S b) (x b) ∧
        F.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (h b) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨h', F, hh'⟩ := Section3.KCCFamily.exists_toKCC hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootConjKRC hc D ϖ θ hU hθ S hS x)
    (rootConjFun hc D ϖ θ hU hθ S hS g) H
    (fun c hcG => by
      obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
      rw [rootConjFun_of_root hc D ϖ θ hU hθ S hS g c hcRoot,
        rootConjKRC_of_root hc D ϖ θ hU hθ S hS x c hcRoot,
        transportSettingFun_integral, hg _ ((rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ)])
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ g H hH c hcG)
  let hEq (b : Fin p → VF M) : (FirstOrder.Language.Equiv.refl LRV M) ''
      ((settingAt hc S₀ (Fin.append ![⟨θ, hθ.iVF⟩] b)).C.base : Set M) =
      ((settingAtE hc S b).C.base : Set M) := by
    rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
  let h (b : Fin p → VF M) : IFn (settingAtE hc S b) 0 :=
    transportIFn (FirstOrder.Language.Equiv.refl LRV M) (hEq b) (h' (Fin.append ![⟨θ, hθ.iVF⟩] b))
  refine ⟨h, F, fun b hb => ?_⟩
  let c := Fin.append ![⟨θ, hθ.iVF⟩] b
  have hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c) :=
    (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mpr ⟨holds_rootFormula_append hθ b, hb⟩
  obtain ⟨hint, hF⟩ := hh' c hcG
  refine ⟨?_, hF.transport hc ϖ (FirstOrder.Language.Equiv.refl LRV M) rfl (hEq b)⟩
  change integralIFn (settingAtE hc S b) 0
      (transportIFn (FirstOrder.Language.Equiv.refl LRV M) (hEq b) (h' c)) = _
  rw [transportIFn_integralIFn, hint, transportKCC_toKCC,
    transportBack_rootConjKRC_at_θ hc D ϖ θ hU hθ S hS x b]

include hU hS in
/-- **`exp(a(b))` is a definable family** of elements of `KCC` over `𝕊_{E,ϖ}⟨b⟩`, for
`a(b) ∈ VF(𝕊_{E,ϖ}⟨b⟩)` given by a quantifier-free graph `ν` (first variable the root `ϑ`). -/
theorem KCCFamily.exists_exp_E {p : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (a : (b : Fin p → VF M) → VF M)
    (ha : ∀ b, (a b).val ∈ ((settingAtE hc S b).C.base : Set M))
    (ν : LRVpt.Formula (Fin ((1 + p) + 1) ⊕ Fin 0)) (hνq : ν.IsQF)
    (hν : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      ∀ z : VF M, Holds ϖ ν (vfAssign (Fin.snoc (Fin.append ![⟨θ, hθ.iVF⟩] b) z)) ↔ z = a b) :
    ∃ (h : (b : Fin p → VF M) → IFn (settingAtE hc S b) 0) (F : KCCFamily (1 + p) 0),
      ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        integralIFn (settingAtE hc S b) 0 (h b) = kccExp (settingAtE hc S b) (a b) (ha b) ∧
        F.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (h b) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨h', F, hh'⟩ := Section3.KCCFamily.exists_exp hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjElem D ϖ θ hU hθ S a) (rootConjElem_mem hc D ϖ θ hU hθ S hS a ha)
    ν hνq (rootConjElem_graph D ϖ θ hU hθ S γ a ν hν)
  let hEq (b : Fin p → VF M) : (FirstOrder.Language.Equiv.refl LRV M) ''
      ((settingAt hc S₀ (Fin.append ![⟨θ, hθ.iVF⟩] b)).C.base : Set M) =
      ((settingAtE hc S b).C.base : Set M) := by
    rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
  let h (b : Fin p → VF M) : IFn (settingAtE hc S b) 0 :=
    transportIFn (FirstOrder.Language.Equiv.refl LRV M) (hEq b) (h' (Fin.append ![⟨θ, hθ.iVF⟩] b))
  refine ⟨h, F, fun b hb => ?_⟩
  let c := Fin.append ![⟨θ, hθ.iVF⟩] b
  have hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c) :=
    (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mpr ⟨holds_rootFormula_append hθ b, hb⟩
  obtain ⟨hint, hF⟩ := hh' c hcG
  refine ⟨?_, hF.transport hc ϖ (FirstOrder.Language.Equiv.refl LRV M) rfl (hEq b)⟩
  change integralIFn (settingAtE hc S b) 0
      (transportIFn (FirstOrder.Language.Equiv.refl LRV M) (hEq b) (h' c)) = _
  rw [transportIFn_integralIFn, hint, transportKCC_exp]
  have heq : autVF (FirstOrder.Language.Equiv.refl LRV M) (rootConjElem D ϖ θ hU hθ S a c) = a b :=
    rootConjElem_at_θ D ϖ θ hU hθ S a b
  generalize_proofs h1
  revert h1
  rw [heq]
  intro h1
  rfl

include hU hS in
/-- **The integrals of a definable family in `fn(VFⁿ, KCC)` over `𝕊_{E,ϖ}⟨b⟩`** form a definable
family of elements of `KCC`. -/
theorem KCCFamily.exists_integral_E {p n : ℕ} (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0))
    (f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n) (H : KCCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    ∃ (g : (b : Fin p → VF M) → IFn (settingAtE hc S b) 0) (G : KCCFamily (1 + p) 0),
      ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        integralIFn (settingAtE hc S b) 0 (g b) = integralIFn (settingAtE hc S b) n (f b) ∧
        G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (g b) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨g', G, hg'⟩ := Section3.KCCFamily.exists_integral hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootConjIFn hc D ϖ θ hU hθ S hS f) H
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
  let hEq (b : Fin p → VF M) : (FirstOrder.Language.Equiv.refl LRV M) ''
      ((settingAt hc S₀ (Fin.append ![⟨θ, hθ.iVF⟩] b)).C.base : Set M) =
      ((settingAtE hc S b).C.base : Set M) := by
    rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
  let g (b : Fin p → VF M) : IFn (settingAtE hc S b) 0 :=
    transportIFn (FirstOrder.Language.Equiv.refl LRV M) (hEq b) (g' (Fin.append ![⟨θ, hθ.iVF⟩] b))
  refine ⟨g, G, fun b hb => ?_⟩
  let c := Fin.append ![⟨θ, hθ.iVF⟩] b
  have hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c) :=
    (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mpr ⟨holds_rootFormula_append hθ b, hb⟩
  obtain ⟨hint, hG⟩ := hg' c hcG
  refine ⟨?_, hG.transport hc ϖ (FirstOrder.Language.Equiv.refl LRV M) rfl (hEq b)⟩
  change integralIFn (settingAtE hc S b) 0
      (transportIFn (FirstOrder.Language.Equiv.refl LRV M) (hEq b) (g' c)) = _
  rw [transportIFn_integralIFn, hint, ← transportIFn_integralIFn,
    transportBack_rootConjIFn_at_θ hc D ϖ θ hU hθ S hS f b]

end FamiliesKCCE

/-! ### Proposition 3.5 (1)–(4) and `spCE` over `𝕊_{E,ϖ}` -/

section SingleKCCE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (1) over `𝕊_{E,ϖ}`**:
for `Φ ∈ fn^b(Ω)` over `𝕊_{E,ϖ}` with representative `R`, there are `m : ℤ` and `N : ℕ`
(independent of the choice of roots `ϑ_T`) such that for every `T : RootedLocalField D.P` with
`p_T > N`:

(i) `Φ_T` is invariant under translation by `𝔪_T`;
(ii) `Φ_T` vanishes outside the ball `𝔬(0, m v(ϖ))(T)` (with radius read through
`v(ϖ) ↦ v_T(ϖ_T) = eL T.toPointedLocalField`);
(iii) the quotient support of `Φ_T` on `T ⧸ 𝔪_T` is finite, so `spPsi (loc1E R T) ψ` is a finite
sum for every `ψ ∈ Ψ_T`. -/
theorem proposition_3_5_1_E (Φ : FnOmega (fourierSetting hc S))
    (R : Bounded.Rep (M := M) (S.base : Set M) 1) (hR : Quotient.mk _ R = Φ.1) :
    ∃ m : ℤ, ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      (∀ d e : T.toPointedLocalField.carrier, e ∈ maxIdeal T.toPointedLocalField.carrier →
        loc1E hc ϖ θ hθ.iVF S hS R T (d + e) = loc1E hc ϖ θ hθ.iVF S hS R T d) ∧
      (∀ d : T.toPointedLocalField.carrier,
        ¬ (((m * eL T.toPointedLocalField : ℤ) : WithTop ℤ) <
            ord T.toPointedLocalField.carrier d) →
        loc1E hc ϖ θ hθ.iVF S hS R T d = 0) ∧
      (Function.support fun d : T.toPointedLocalField.carrier ⧸ mmSub T.toPointedLocalField.carrier =>
        loc1E hc ϖ θ hθ.iVF S hS R T (Quotient.out d)).Finite := by
  let S₀ := pointedBaseOf hc ϖ hU S
  let F : IRep (fourierSetting hc S) 0 := ⟨Φ.1, FamilyKCCLawsAux.firstInv_of_inv Φ.2⟩
  obtain ⟨N₁, hN₁⟩ := FamilyKCCAux.proposition_3_5_family_slices_aux hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootFormula D.P (Sum.inl (0 : Fin 1))) (rootFormula_isQF D.P _)
    (rootConjIFn_one hc D ϖ θ hU hθ S hS (Submodule.Quotient.mk F))
    (repToKCCFamily hc ϖ θ hθ.iVF S hS (n := 0) R)
    (fun c hcRoot => rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F R hR) c hcRoot)
  obtain ⟨m, N₂, hN₂⟩ := support_radius_spec_E hc D ϖ θ hU hθ S hS R
  refine ⟨m, max N₁ N₂, fun T hT => ?_⟩
  have hinv : ∀ d e : T.toPointedLocalField.carrier, e ∈ maxIdeal T.toPointedLocalField.carrier →
      loc1E hc ϖ θ hθ.iVF S hS R T (d + e) = loc1E hc ϖ θ hθ.iVF S hS R T d := by
    intro d e he
    have h1 := (hN₁ T.toPointedLocalField ((le_max_left _ _).trans_lt hT) ![T.theta]
      ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr
        T.root_eq)).1 Fin.elim0 d e he
    change (repToKCCFamily hc ϖ θ hθ.iVF S hS (n := 0) R).slice T.toPointedLocalField ![T.theta]
        Fin.elim0 (d + e) =
      (repToKCCFamily hc ϖ θ hθ.iVF S hS (n := 0) R).slice T.toPointedLocalField ![T.theta]
        Fin.elim0 d at h1
    rw [repToKCCFamily_zero_slice, repToKCCFamily_zero_slice] at h1
    exact h1
  have hvan : ∀ d : T.toPointedLocalField.carrier,
      ¬ (((m * eL T.toPointedLocalField : ℤ) : WithTop ℤ) <
          ord T.toPointedLocalField.carrier d) →
      loc1E hc ϖ θ hθ.iVF S hS R T d = 0 :=
    fun d hd => hN₂ T ((le_max_right _ _).trans_lt hT) ![d] ⟨0, hd⟩
  refine ⟨hinv, hvan, ?_⟩
  refine (finite_ball_cosets_E T.toPointedLocalField (m * eL T.toPointedLocalField)).subset fun d hd => ?_
  by_contra hnot
  exact hd (hvan (Quotient.out d) hnot)

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (2) over `𝕊_{E,ϖ}`**:
if `Φ ∈ fn^b(VF/𝒪)` (`fnVOIdeal`) over `𝕊_{E,ϖ}`, then `sp_ψ(Φ) = 0` for `p_T > N` and all
`ψ ∈ Ψ_T` (with `N` independent of the choice of roots `ϑ_T` and of `ψ`). -/
theorem proposition_3_5_2_E (Φ : FnOmega (fourierSetting hc S))
    (hΦ : Φ ∈ fnVOIdeal (fourierSetting hc S))
    (R : Bounded.Rep (M := M) (S.base : Set M) 1) (hR : Quotient.mk _ R = Φ.1) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
        spPsi (loc1E hc ϖ θ hθ.iVF S hS R T) ψ = 0 := by
  let S₀ := pointedBaseOf hc ϖ hU S
  let F : IRep (fourierSetting hc S) 0 := ⟨Φ.1, FamilyKCCLawsAux.firstInv_of_inv Φ.2⟩
  have hF0 : (Submodule.Quotient.mk F : IFn (fourierSetting hc S) 0) = 0 :=
    (Submodule.Quotient.mk_eq_zero (irepO (fourierSetting hc S) 0)).mpr
      (FamilyKCCLawsAux.firstInv_of_inv hΦ)
  obtain ⟨N, hN⟩ := FamilyKCCAux.proposition_3_5_family_slices_aux hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootFormula D.P (Sum.inl (0 : Fin 1))) (rootFormula_isQF D.P _)
    (rootConjIFn_one hc D ϖ θ hU hθ S hS (0 : IFn (fourierSetting hc S) 0))
    (repToKCCFamily hc ϖ θ hθ.iVF S hS (n := 0) R)
    (fun c hcRoot => by
      have hrep := repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F R hR
      rw [hF0] at hrep
      exact rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS 0 _ hrep c hcRoot)
  refine ⟨N, fun T hT ψ hψ => ?_⟩
  have h0 := (hN T.toPointedLocalField hT ![T.theta]
    ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr
      T.root_eq)).2.2 (fun c hcRoot => by
    rw [rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS 0 c hcRoot, map_zero]) ψ hψ Fin.elim0
  rwa [repToKCCFamily_zero_loc_eq_spPsi] at h0

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (3) over `𝕊_{E,ϖ}`**:
for `Φ, Ψ ∈ fn^b(Ω)` over `𝕊_{E,ϖ}` and `p_T > N` (with `N` independent of the roots `ϑ_T` and of
`ψ ∈ Ψ_T`),
```
  (Φ * Ψ)_T(a) = ∑_{x ∈ T/𝔪_T} Φ_T(x) Ψ_T(a - x)
```
and `sp_ψ(Φ * Ψ) = sp_ψ(Φ) sp_ψ(Ψ)`. -/
theorem proposition_3_5_3_E (Φ Ψ : FnOmega (fourierSetting hc S))
    (R R' R'' : Bounded.Rep (M := M) (S.base : Set M) 1)
    (hR : Quotient.mk _ R = Φ.1) (hR' : Quotient.mk _ R' = Ψ.1)
    (hR'' : Quotient.mk _ R'' = (Φ * Ψ).1) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      (∀ a : T.toPointedLocalField.carrier,
        loc1E hc ϖ θ hθ.iVF S hS R'' T a =
          ∑ᶠ x : T.toPointedLocalField.carrier ⧸ mmSub T.toPointedLocalField.carrier,
            loc1E hc ϖ θ hθ.iVF S hS R T (Quotient.out x) *
              loc1E hc ϖ θ hθ.iVF S hS R' T (a - Quotient.out x)) ∧
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
        spPsi (loc1E hc ϖ θ hθ.iVF S hS R'' T) ψ =
          spPsi (loc1E hc ϖ θ hθ.iVF S hS R T) ψ * spPsi (loc1E hc ϖ θ hθ.iVF S hS R' T) ψ := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := Section3.proposition_3_5_3_family hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootFormula D.P (Sum.inl (0 : Fin 1))) (rootFormula_isQF D.P _)
    (rootConjFnOmega_one hc D ϖ θ hU hθ S hS Φ) (rootConjFnOmega_one hc D ϖ θ hU hθ S hS Ψ)
    (repToKRCFamily hc ϖ θ hθ.iVF S hS R) (repToKRCFamily hc ϖ θ hθ.iVF S hS R')
    (repToKRCFamily hc ϖ θ hθ.iVF S hS R'')
    (fun c hcRoot => by
      rw [rootConjFnOmega_one_val hc D ϖ θ hU hθ S hS Φ c hcRoot, ← hR]
      exact rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS _ _
        (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS R) c hcRoot)
    (fun c hcRoot => by
      rw [rootConjFnOmega_one_val hc D ϖ θ hU hθ S hS Ψ c hcRoot, ← hR']
      exact rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS _ _
        (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS R') c hcRoot)
    (fun c hcRoot => by
      rw [← rootConjFnOmega_one_mul hc D ϖ θ hU hθ S hS Φ Ψ c hcRoot,
        rootConjFnOmega_one_val hc D ϖ θ hU hθ S hS (Φ * Ψ) c hcRoot, ← hR'']
      exact rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS _ _
        (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS R'') c hcRoot)
  refine ⟨N, fun T hT => ?_⟩
  obtain ⟨hconv, hmul⟩ := hN T.toPointedLocalField hT ![T.theta]
    ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr
      T.root_eq)
  have heqR (d : T.toPointedLocalField.carrier) :
      (repToKRCFamily hc ϖ θ hθ.iVF S hS R).loc T.toPointedLocalField ![T.theta] ![d] =
        loc1E hc ϖ θ hθ.iVF S hS R T d :=
    repToKRCFamily_loc hc ϖ θ hθ.iVF S hS R T ![d]
  have heqR' (d : T.toPointedLocalField.carrier) :
      (repToKRCFamily hc ϖ θ hθ.iVF S hS R').loc T.toPointedLocalField ![T.theta] ![d] =
        loc1E hc ϖ θ hθ.iVF S hS R' T d :=
    repToKRCFamily_loc hc ϖ θ hθ.iVF S hS R' T ![d]
  have heqR'' (d : T.toPointedLocalField.carrier) :
      (repToKRCFamily hc ϖ θ hθ.iVF S hS R'').loc T.toPointedLocalField ![T.theta] ![d] =
        loc1E hc ϖ θ hθ.iVF S hS R'' T d :=
    repToKRCFamily_loc hc ϖ θ hθ.iVF S hS R'' T ![d]
  simp_rw [heqR, heqR', heqR''] at hconv hmul
  exact ⟨hconv, hmul⟩

include hU in
private theorem spPsi_exp_one_E (a : VF M) (ha : a.val ∈ (S.base : Set M))
    (aT : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier)
    (haT : IsSpecOfE D.P ϖ θ a aT)
    (R : Bounded.Rep (M := M) (S.base : Set M) 1)
    (hR : Quotient.mk _ R = ecFun (fourierSetting hc S) a ha) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
        spPsi (loc1E hc ϖ θ hθ.iVF S hS R T) ψ = ψ (aT T) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  let Sf := fourierSetting hc S
  obtain ⟨ν, hνq, hνM, hνT⟩ := haT
  let aL (L : PointedLocalField) (c : Fin 1 → L.carrier) : L.carrier :=
    if h : D.P.eval₂ (Int.castRingHom L.carrier) (c 0) = 0 then aT ⟨L, c 0, h⟩ else 0
  have haL : ∀ᶠ L in largeP, ∀ c : Fin 1 → L.carrier,
      L.HoldsAt (rootFormula D.P (Sum.inl (0 : Fin 1))) c Fin.elim0 → ∀ z : L.carrier,
        L.HoldsAt ν (Fin.snoc c z) Fin.elim0 ↔ z = aL L c := by
    obtain ⟨N₁, hN₁⟩ := (eventually_largePE_iff _).mp hνT
    refine (eventually_largeP_iff _).mpr ⟨N₁, fun L hL c hcL z => ?_⟩
    have hroot := (holdsAt_rootFormula_append_iff (p := 0) L D.P c Fin.elim0).mp hcL
    have hsnoc : Fin.snoc c z = ![c 0, z] := by funext k; fin_cases k <;> rfl
    rw [hsnoc]
    refine (hN₁ ⟨L, c 0, hroot⟩ hL z).trans ?_
    simp only [aL, dite_eq_left hroot]
  let F : IRep Sf 0 := ⟨ecFun Sf a ha, FamilyKCCLawsAux.firstInv_of_inv (ecFun_inv a ha)⟩
  have hFint : integralIFn Sf 0 (Submodule.Quotient.mk F) = kccExp Sf a ha := by
    rw [integralIFn_mk, kccExp]
    exact congrArg (Ideal.Quotient.mk (fnVOIdeal Sf))
      (Subtype.ext (pint_zero (S := Sf) (ecFun Sf a ha)))
  obtain ⟨N, hN⟩ := (Section3.proposition_3_5_4_family hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootFormula D.P (Sum.inl (0 : Fin 1))) (rootFormula_isQF D.P _)).2
    (rootConjElem_one D ϖ θ hU hθ S a) (rootConjElem_one_mem hc D ϖ θ hU hθ S hS a ha)
    ν aL (rootConjIFn_one hc D ϖ θ hU hθ S hS (Submodule.Quotient.mk F))
    (repToKCCFamily hc ϖ θ hθ.iVF S hS (n := 0) R) hνq
    (rootConjElem_one_graph D ϖ θ hU hθ S a ν hνM) haL
    (fun c hcRoot => by
      rw [rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
        transportIFn_integralIFn, hFint, transportKCC_exp]
      have helem : autVF (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot) a =
          rootConjElem_one D ϖ θ hU hθ S a c :=
        (rootConjElem_one_of_root D ϖ θ hU hθ S a c hcRoot).symm
      generalize_proofs h1 h2
      revert h1 h2
      rw [helem]
      intro h1 h2
      rfl)
    (fun c hcRoot => rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F R hR) c hcRoot)
  refine ⟨N, fun T hT ψ hψ => ?_⟩
  have hspec := hN T.toPointedLocalField hT ψ hψ ![T.theta]
    ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr
      T.root_eq)
  rw [repToKCCFamily_zero_loc_eq_spPsi] at hspec
  have haTeq : aL T.toPointedLocalField ![T.theta] = aT T := by
    simp only [aL, Matrix.cons_val_zero, dite_eq_left T.root_eq]
  rwa [haTeq] at hspec

private def spOmegaE :
    FnOmega (fourierSetting hc S) →+* Filter.Germ (largePPE D.P) ℂ where
  toFun Φ :=
    ↑(fun x : CharPairE D.P =>
      spPsi (loc1E hc ϖ θ hθ.iVF S hS (Quotient.out Φ.1) x.1)
        (x.2 : AddChar x.1.toPointedLocalField.carrier ℂ))
  map_one' := by
    let Sf := fourierSetting hc S
    let R1 := Quotient.out (1 : FnOmega Sf).1
    have hR1 : (Quotient.mk _ R1 : Sf.Fun 1) = ecFun Sf 0 Sf.zero_mem_base := by
      rw [Quotient.out_eq, ecFun_zero]
      rfl
    obtain ⟨N, hN⟩ := spPsi_exp_one_E hc D ϖ θ hU hθ S hS 0 Sf.zero_mem_base (fun _ => 0)
      (isSpecOfE_zero D.P ϖ θ) R1 hR1
    refine Filter.Germ.coe_eq.mpr ((eventually_largePPE_iff _).mpr ⟨N, fun x hx => ?_⟩)
    dsimp only
    rw [hN x.1 hx x.2.1 x.2.2, AddChar.map_zero_eq_one]
  map_zero' := by
    let R0 := Quotient.out (0 : FnOmega (fourierSetting hc S)).1
    obtain ⟨N, hN⟩ := repLocalE_eq_of_mk_eq hc D ϖ θ hU hθ S hS R0 Bounded.Rep.zero
      (Quotient.out_eq _)
    refine Filter.Germ.coe_eq.mpr ((eventually_largePPE_iff _).mpr ⟨N, fun x hx => ?_⟩)
    have hfun : loc1E hc ϖ θ hθ.iVF S hS R0 x.1 = fun _ => 0 :=
      funext fun d => (hN x.1 hx ![d]).trans (repLocalE_zero hc ϖ θ hθ.iVF S hS x.1 ![d])
    dsimp only
    rw [hfun]
    simp [spPsi]
  map_add' Φ Ψ := by
    let Sf := fourierSetting hc S
    let R₁ := Quotient.out Φ.1
    let R₂ := Quotient.out Ψ.1
    let R₃ := Quotient.out (Φ + Ψ).1
    have hmk₁ : (Quotient.mk _ R₁ : Sf.Fun 1) = Φ.1 := Quotient.out_eq Φ.1
    have hmk₂ : (Quotient.mk _ R₂ : Sf.Fun 1) = Ψ.1 := Quotient.out_eq Ψ.1
    have hmk₃ : (Quotient.mk _ R₃ : Sf.Fun 1) = Quotient.mk _ (R₁.add R₂) := by
      rw [Quotient.out_eq]
      let f₁ : Sf.Fun 1 := Quotient.mk _ R₁
      let f₂ : Sf.Fun 1 := Quotient.mk _ R₂
      change Φ.1 + Ψ.1 = f₁ + f₂
      exact (congrArg₂ (fun (x y : Sf.Fun 1) => x + y) hmk₁ hmk₂).symm
    obtain ⟨N₀, hN₀⟩ := repLocalE_eq_of_mk_eq hc D ϖ θ hU hθ S hS R₃ (R₁.add R₂) hmk₃
    obtain ⟨_, N₁, hN₁⟩ := proposition_3_5_1_E hc D ϖ θ hU hθ S hS Φ R₁ hmk₁
    obtain ⟨_, N₂, hN₂⟩ := proposition_3_5_1_E hc D ϖ θ hU hθ S hS Ψ R₂ hmk₂
    refine Filter.Germ.coe_eq.mpr ((eventually_largePPE_iff _).mpr
      ⟨max N₀ (max N₁ N₂), fun x hx => ?_⟩)
    have hfun : loc1E hc ϖ θ hθ.iVF S hS R₃ x.1 =
        fun d => loc1E hc ϖ θ hθ.iVF S hS R₁ x.1 d + loc1E hc ϖ θ hθ.iVF S hS R₂ x.1 d :=
      funext fun d => (hN₀ x.1 ((le_max_left _ _).trans_lt hx) ![d]).trans
        (repLocalE_add hc ϖ θ hθ.iVF S hS R₁ R₂ x.1 ![d])
    dsimp only
    rw [hfun]
    exact spPsi_add_E (hN₁ x.1 (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx)).2.2
      (hN₂ x.1 (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx)).2.2 x.2.1
  map_mul' Φ Ψ := by
    let R₁ := Quotient.out Φ.1
    let R₂ := Quotient.out Ψ.1
    let R₃ := Quotient.out (Φ * Ψ).1
    obtain ⟨N, hN⟩ := proposition_3_5_3_E hc D ϖ θ hU hθ S hS Φ Ψ R₁ R₂ R₃
      (Quotient.out_eq Φ.1) (Quotient.out_eq Ψ.1) (Quotient.out_eq (Φ * Ψ).1)
    refine Filter.Germ.coe_eq.mpr ((eventually_largePPE_iff _).mpr ⟨N, fun x hx => ?_⟩)
    exact (hN x.1 hx).2 x.2.1 x.2.2

/-- **Remark 6.1 (1), Proposition 3.5 (4)**: the complex specialization ring homomorphism
```
  spCE : KCC_{𝕊_{E,ϖ}} →+* ℂ^{𝔓_E} / 𝔉_E,
```
sending `[Φ]` to `(∑_{d ∈ T/𝔪_T} Φ_T(d) ψ(d))_{(T, ψ)}`. -/
def spCE : KCC (fourierSetting hc S) →+* Filter.Germ (largePPE D.P) ℂ :=
  Ideal.Quotient.lift (fnVOIdeal (fourierSetting hc S)) (spOmegaE hc D ϖ θ hU hθ S hS)
    fun Φ hΦ => by
      obtain ⟨N, hN⟩ := proposition_3_5_2_E hc D ϖ θ hU hθ S hS Φ hΦ (Quotient.out Φ.1)
        (Quotient.out_eq Φ.1)
      refine Filter.Germ.coe_eq.mpr ((eventually_largePPE_iff _).mpr ⟨N, fun x hx => ?_⟩)
      exact hN x.1 hx x.2.1 x.2.2

/-- **Remark 6.1 (1), Proposition 3.5 (4) (value on `FnOmega`)**:
for any `Φ ∈ fn^b(Ω)` over `𝕊_{E,ϖ}` and any representative `R` of `Φ.1`,
```
  spCE ([Φ]) = ((T, ψ) ↦ spPsi (loc1E R T) ψ)_{(T, ψ)}.
``` -/
theorem spCE_mk (Φ : FnOmega (fourierSetting hc S))
    (R : Bounded.Rep (M := M) (S.base : Set M) 1) (hR : Quotient.mk _ R = Φ.1) :
    spCE hc D ϖ θ hU hθ S hS (Ideal.Quotient.mk _ Φ) =
      ↑(fun x : CharPairE D.P =>
        spPsi (loc1E hc ϖ θ hθ.iVF S hS R x.1)
          (x.2 : AddChar x.1.toPointedLocalField.carrier ℂ)) := by
  change spOmegaE hc D ϖ θ hU hθ S hS Φ = _
  obtain ⟨N, hN⟩ := repLocalE_eq_of_mk_eq hc D ϖ θ hU hθ S hS (Quotient.out Φ.1) R
    ((Quotient.out_eq Φ.1).trans hR.symm)
  refine Filter.Germ.coe_eq.mpr ((eventually_largePPE_iff _).mpr ⟨N, fun x hx => ?_⟩)
  have hfun : loc1E hc ϖ θ hθ.iVF S hS (Quotient.out Φ.1) x.1 =
      loc1E hc ϖ θ hθ.iVF S hS R x.1 :=
    funext fun d => hN x.1 hx ![d]
  dsimp only
  rw [hfun]

/-- **Remark 6.1 (1), Proposition 3.5 (4) (uniqueness)**:
`spCE` is the unique ring homomorphism `KCC_{𝕊_{E,ϖ}} →+* ℂ^{𝔓_E}/𝔉_E` sending `[Φ]` to
`(spPsi (loc1E R T) ψ)_{(T, ψ)}`. -/
theorem spCE_unique (g : KCC (fourierSetting hc S) →+* Filter.Germ (largePPE D.P) ℂ)
    (hg : ∀ (Φ : FnOmega (fourierSetting hc S)) (R : Bounded.Rep (M := M) (S.base : Set M) 1),
      Quotient.mk _ R = Φ.1 →
      g (Ideal.Quotient.mk _ Φ) =
        ↑(fun x : CharPairE D.P =>
          spPsi (loc1E hc ϖ θ hθ.iVF S hS R x.1)
            (x.2 : AddChar x.1.toPointedLocalField.carrier ℂ))) :
    g = spCE hc D ϖ θ hU hθ S hS := by
  apply RingHom.ext
  intro z
  obtain ⟨Φ, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (hg Φ (Quotient.out Φ.1) (Quotient.out_eq Φ.1)).trans
    (spCE_mk hc D ϖ θ hU hθ S hS Φ (Quotient.out Φ.1) (Quotient.out_eq Φ.1)).symm

/-- **Remark 6.1 (1), Proposition 3.5 (4) (values on `exp(a)`)**:
for every `a ∈ VF(𝕊_{E,ϖ})` with specialization `aT` along `𝔏_E` (`IsSpecOfE`),
```
  spCE (exp(a)) = ((T, ψ) ↦ ψ(a_T))_{(T, ψ)}.
``` -/
theorem spCE_exp (a : VF M) (ha : a.val ∈ (S.base : Set M))
    (aT : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier)
    (haT : IsSpecOfE D.P ϖ θ a aT) :
    spCE hc D ϖ θ hU hθ S hS (kccExp (fourierSetting hc S) a ha) =
      ↑(fun x : CharPairE D.P => (x.2 : AddChar x.1.toPointedLocalField.carrier ℂ) (aT x.1)) := by
  let Sf := fourierSetting hc S
  let Φ : FnOmega Sf := ⟨ecFun Sf a ha, ecFun_inv a ha⟩
  let R := Quotient.out Φ.1
  rw [kccExp, spCE_mk hc D ϖ θ hU hθ S hS Φ R (Quotient.out_eq Φ.1)]
  obtain ⟨N, hN⟩ := spPsi_exp_one_E hc D ϖ θ hU hθ S hS a ha aT haT R (Quotient.out_eq Φ.1)
  refine Filter.Germ.coe_eq.mpr ((eventually_largePPE_iff _).mpr ⟨N, fun x hx => ?_⟩)
  exact hN x.1 hx x.2.1 x.2.2

/-- **Remark 6.1 (1), Proposition 3.5 (4) (compatibility with `spE`)**:
on `KRC_{𝕊_{E,ϖ}} ⊆ KCC_{𝕊_{E,ϖ}}`, `spCE` agrees with `spE` pulled back to `CharPairE D.P`. -/
theorem spCE_toKCC (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)
    (x : KRC hc (S.base : Set M)) :
    spCE hc D ϖ θ hU hθ S hS (toKCC (fourierSetting hc S) x) =
      toPPE (spE hc D ϖ θ hU hθ S hS hhens x) := by
  let Sf := fourierSetting hc S
  let fL : KRC hc (S.base : Set M) →+* Filter.Germ (largePPE D.P) ℂ :=
    (spCE hc D ϖ θ hU hθ S hS).comp (toKCC Sf)
  let fR : KRC hc (S.base : Set M) →+* Filter.Germ (largePPE D.P) ℂ :=
    (toPPEHom D.P).comp (spE hc D ϖ θ hU hθ S hS hhens)
  change fL x = fR x
  suffices h : fL = fR by rw [h]
  apply Ideal.Quotient.ringHom_ext
  refine DiamondRing.hom_ext fun k X => ?_
  let xX : KRC hc (S.base : Set M) := Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc X)
  let X0 : DiamondCategory.VFObject (S.base : Set M) (0 + k) := (Nat.zero_add k).symm ▸ X
  let R0 : Bounded.Rep (M := M) (S.base : Set M) 0 := ⟨[⟨k, X0⟩], []⟩
  let g0 : Sf.Fun 0 := Quotient.mk _ R0
  have hcast_cls : Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M) (Bounded.cls hc X0) = xX := by
    have h : ∀ {a b : ℕ} (e : a = b) (Y : DiamondCategory.VFObject (S.base : Set M) a),
        Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M) (Bounded.cls hc (e ▸ Y)) =
          Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M) (Bounded.cls hc Y) := by
      intro a b e Y; subst e; rfl
    exact h (Nat.zero_add k).symm X
  have hg0_int : Setting.Fun.integral Sf g0 = xX := by
    change Bounded.Rep.integral hc (ModelValueGroup M) R0 = xX
    simp only [Bounded.Rep.integral, R0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, sub_zero, Bounded.integral]
    exact hcast_cls
  let Φ : FnOmega Sf := algebraMap (KR Sf) (FnOmega Sf) xX
  let RΦ : Bounded.Rep (M := M) (S.base : Set M) 1 := Quotient.out Φ.1
  let FΦ : IRep Sf 0 := ⟨Φ.1, FamilyKCCLawsAux.firstInv_of_inv Φ.2⟩
  have hFΦ_int : integralIFn Sf 0 (Submodule.Quotient.mk FΦ) = toKCC Sf xX := by
    rw [integralIFn_mk, toKCC, RingHom.comp_apply]
    exact congrArg (Ideal.Quotient.mk (fnVOIdeal Sf)) (Subtype.ext (pint_zero (S := Sf) Φ.1))
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := (Section3.proposition_3_5_4_family hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootFormula D.P (Sum.inl (0 : Fin 1))) (rootFormula_isQF D.P _)).1
    (rootConjKRC_one hc D ϖ θ hU hθ S hS xX)
    (rootConjFun_one hc D ϖ θ hU hθ S hS g0)
    (rootConjIFn_one hc D ϖ θ hU hθ S hS (Submodule.Quotient.mk FΦ))
    (repToKRCFamily hc ϖ θ hθ.iVF S hS R0)
    (repToKCCFamily hc ϖ θ hθ.iVF S hS (n := 0) RΦ)
    (fun c hcRoot => by
      rw [rootConjFun_one_of_root hc D ϖ θ hU hθ S hS g0 c hcRoot,
        rootConjKRC_one_of_root hc D ϖ θ hU hθ S hS xX c hcRoot,
        transportSettingFun_integral, hg0_int])
    (fun c hcRoot => by
      rw [rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
        rootConjKRC_one_of_root hc D ϖ θ hU hθ S hS xX c hcRoot,
        transportIFn_integralIFn, hFΦ_int, transportKCC_toKCC])
    (fun c hcRoot => rootConjFun_one_representsAt hc D ϖ θ hU hθ S hS g0 _
      (repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS R0) c hcRoot)
    (fun c hcRoot => rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS FΦ RΦ (Quotient.out_eq Φ.1)) c hcRoot)
  have hcode := codeOfE_spec hc ϖ θ hθ.iVF S hS X0
  have hspE := (spE_cls hc D ϖ θ hU hθ S hS hhens X0 (codeOfE hc ϖ θ hθ.iVF S hS X0)
    hcode.1 hcode.2).2
  change spCE hc D ϖ θ hU hθ S hS (toKCC Sf xX) = toPPE (spE hc D ϖ θ hU hθ S hS hhens xX)
  have hL : spCE hc D ϖ θ hU hθ S hS (toKCC Sf xX) =
      ↑(fun p : CharPairE D.P =>
        spPsi (loc1E hc ϖ θ hθ.iVF S hS RΦ p.1)
          (p.2 : AddChar p.1.toPointedLocalField.carrier ℂ)) := by
    change spCE hc D ϖ θ hU hθ S hS (Ideal.Quotient.mk _ Φ) = _
    exact spCE_mk hc D ϖ θ hU hθ S hS Φ RΦ (Quotient.out_eq Φ.1)
  rw [hL, ← hcast_cls, hspE, toPPE_coe]
  refine Filter.Germ.coe_eq.mpr ((eventually_largePPE_iff _).mpr ⟨N, fun p hp => ?_⟩)
  have hspec := hN p.1.toPointedLocalField hp p.2.1 p.2.2 ![p.1.theta]
    ((holdsAt_rootFormula_append_iff (p := 0) p.1.toPointedLocalField D.P ![p.1.theta] Fin.elim0).mpr
      p.1.root_eq)
  rw [repToKCCFamily_zero_loc_eq_spPsi, repToKRCFamily_loc] at hspec
  dsimp only
  rw [hspec]
  apply congrArg (fun r : ℝ => (r : ℂ))
  simp only [repLocalE, R0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, sub_zero, homLocalE]
  rw [paramFibreCode_zero_volL (codeOfE hc ϖ θ hθ.iVF S hS X0) hcode.1 p.1.toPointedLocalField
    (![p.1.theta])]
  exact congrArg (· * _) (congrArg (qInvSqrt p.1.toPointedLocalField.carrier ^ ·)
    (Nat.zero_add k).symm)

/-- **Remark 6.1 (1), Proposition 3.5 (4) over `𝕊_{E,ϖ}`**:
there is a unique ring homomorphism `spC : KCC_{𝕊_{E,ϖ}} →+* ℂ^{𝔓_E}/𝔉_E` sending `[Φ]` to
`(sp_ψ(Φ))_{(T, ψ)}`; it extends `spE` on `KRC ⊆ KCC` (pulled back via `toPPE`) and sends `exp(a)`
to `(ψ(a_T))_{(T, ψ)}` for every `a ∈ VF(𝕊_{E,ϖ})` with specialization `a_T` (`IsSpecOfE`). -/
theorem proposition_3_5_4_E (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base) :
    ∃ spC : KCC (fourierSetting hc S) →+* Filter.Germ (largePPE D.P) ℂ,
      (∀ (Φ : FnOmega (fourierSetting hc S)) (R : Bounded.Rep (M := M) (S.base : Set M) 1),
        Quotient.mk _ R = Φ.1 →
          spC (Ideal.Quotient.mk _ Φ) =
            ↑(fun x : CharPairE D.P =>
              spPsi (loc1E hc ϖ θ hθ.iVF S hS R x.1)
                (x.2 : AddChar x.1.toPointedLocalField.carrier ℂ))) ∧
      (∀ x : KRC hc (S.base : Set M),
        spC (toKCC (fourierSetting hc S) x) = toPPE (spE hc D ϖ θ hU hθ S hS hhens x)) ∧
      (∀ (a : VF M) (ha : a.val ∈ (S.base : Set M))
          (aT : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier),
        IsSpecOfE D.P ϖ θ a aT →
          spC (kccExp (fourierSetting hc S) a ha) =
            ↑(fun x : CharPairE D.P =>
              (x.2 : AddChar x.1.toPointedLocalField.carrier ℂ) (aT x.1))) ∧
      (∀ g : KCC (fourierSetting hc S) →+* Filter.Germ (largePPE D.P) ℂ,
        (∀ (Φ : FnOmega (fourierSetting hc S)) (R : Bounded.Rep (M := M) (S.base : Set M) 1),
          Quotient.mk _ R = Φ.1 →
            g (Ideal.Quotient.mk _ Φ) =
              ↑(fun x : CharPairE D.P =>
                spPsi (loc1E hc ϖ θ hθ.iVF S hS R x.1)
                  (x.2 : AddChar x.1.toPointedLocalField.carrier ℂ))) →
        g = spC) :=
  ⟨spCE hc D ϖ θ hU hθ S hS,
   spCE_mk hc D ϖ θ hU hθ S hS,
   spCE_toKCC hc D ϖ θ hU hθ S hS hhens,
   spCE_exp hc D ϖ θ hU hθ S hS,
   spCE_unique hc D ϖ θ hU hθ S hS⟩

end SingleKCCE

/-! ### Proposition 3.5 (5): `fn(A, KCC)`, homomorphism, slices, partial integrals, affine maps -/

section Item5E

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hU hS in
/-- Two representatives of the same function in `IFn (fourierSetting hc S) n` have the same local
values `locCE` for `p_T > N` (with one bound `N` independent of the roots `ϑ_T`, characters `ψ`,
and points `a`). -/
theorem locCE_eq_of_mk_eq {n : ℕ}
    (F F' : IRep (fourierSetting hc S) n)
    (R R' : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hR : Quotient.mk _ R = F.1) (hR' : Quotient.mk _ R' = F'.1)
    (hmk : (Submodule.Quotient.mk F : IFn (fourierSetting hc S) n) = Submodule.Quotient.mk F') :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ a : Fin n → T.toPointedLocalField.carrier,
        locCE hc ϖ θ hθ.iVF S hS R T ψ a = locCE hc ϖ θ hθ.iVF S hS R' T ψ a := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := FamilyKCCAux.proposition_3_5_family_indep_aux hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootFormula D.P (Sum.inl (0 : Fin 1))) (rootFormula_isQF D.P _)
    (rootConjIFn_one hc D ϖ θ hU hθ S hS (Submodule.Quotient.mk F))
    (repToKCCFamily hc ϖ θ hθ.iVF S hS R) (repToKCCFamily hc ϖ θ hθ.iVF S hS R')
    (fun c hcRoot => rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F R hR) c hcRoot)
    (fun c hcRoot => hmk ▸ rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F' R' hR') c hcRoot)
  refine ⟨N, fun T hT ψ hψ a => ?_⟩
  rw [← repToKCCFamily_loc_eq_locCE hc ϖ θ hθ.iVF S hS R T ψ a,
    ← repToKCCFamily_loc_eq_locCE hc ϖ θ hθ.iVF S hS R' T ψ a]
  exact hN T.toPointedLocalField hT ψ hψ ![T.theta]
    ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr
      T.root_eq) a

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (5) over `𝕊_{E,ϖ}`**:
for a quantifier-free definable `A ⊆ VFⁿ` over `𝕊_{E,ϖ}` given by `α(ϑ, a)` and a ring homomorphism
`spC` satisfying the value formula of Proposition 3.5 (4):

(a) `locCE` depends only on the function in `fn(A, KCC)` for `p_T > N` (uniformly in the roots
`ϑ_T`, characters `ψ ∈ Ψ_T`, and `a ∈ A(T)`);
(b) pointwise multiplication (`mulIFn`) specializes to the product of `locCE` values for `p_T > N`,
uniformly in `ϑ_T`, `ψ`, and `a`;
(c) `spC (∫_A f) = ((T, ψ) ↦ ∫_{A(T)} f_{T,ψ} dx)_{(T, ψ)}` in `ℂ^{𝔓_E}/𝔉_E`. -/
theorem proposition_3_5_5_E {n : ℕ} (α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin n → VF M))
    (hA : A = {a | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a))})
    (spC : KCC (fourierSetting hc S) →+* Filter.Germ (largePPE D.P) ℂ)
    (hspC : ∀ (Φ : FnOmega (fourierSetting hc S)) (R : Bounded.Rep (M := M) (S.base : Set M) 1),
      Quotient.mk _ R = Φ.1 →
        spC (Ideal.Quotient.mk _ Φ) =
          ↑(fun x : CharPairE D.P =>
            spPsi (loc1E hc ϖ θ hθ.iVF S hS R x.1)
              (x.2 : AddChar x.1.toPointedLocalField.carrier ℂ))) :
    -- (a) independence of the representative
    (∀ (F F' : IRep (fourierSetting hc S) n)
      (R R' : Bounded.Rep (M := M) (S.base : Set M) (1 + n)),
      Quotient.mk _ R = F.1 → Quotient.mk _ R' = F'.1 →
      (Submodule.Quotient.mk F : IFn (fourierSetting hc S) n) = Submodule.Quotient.mk F' →
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ a : Fin n → T.toPointedLocalField.carrier,
          T.toPointedLocalField.HoldsAt α (Fin.append ![T.theta] a) Fin.elim0 →
          locCE hc ϖ θ hθ.iVF S hS R T ψ a = locCE hc ϖ θ hθ.iVF S hS R' T ψ a) ∧
    -- (b) products of values
    (∀ (F G F'' : IRep (fourierSetting hc S) n)
      (R R' R'' : Bounded.Rep (M := M) (S.base : Set M) (1 + n)),
      Quotient.mk _ R = F.1 → Quotient.mk _ R' = G.1 → Quotient.mk _ R'' = F''.1 →
      (Submodule.Quotient.mk F'' : IFn (fourierSetting hc S) n) =
        FourierSection4.Bdd.mulIFn (fourierSetting hc S) n
          (Submodule.Quotient.mk F) (Submodule.Quotient.mk G) →
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ a : Fin n → T.toPointedLocalField.carrier,
          locCE hc ϖ θ hθ.iVF S hS R'' T ψ a =
            locCE hc ϖ θ hθ.iVF S hS R T ψ a * locCE hc ϖ θ hθ.iVF S hS R' T ψ a) ∧
    -- (c) integrals
    (∀ (F : IRep (fourierSetting hc S) n) (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)),
      Quotient.mk _ R = F.1 →
      (Submodule.Quotient.mk F : IFn (fourierSetting hc S) n) ∈ ifnAKCC (fourierSetting hc S) n A →
      spC (integralIFn (fourierSetting hc S) n (Submodule.Quotient.mk F)) =
        ↑(fun y : CharPairE D.P =>
          ∫ a in {a : Fin n → y.1.toPointedLocalField.carrier |
              y.1.toPointedLocalField.HoldsAt α (Fin.append ![y.1.theta] a) Fin.elim0},
            locCE hc ϖ θ hθ.iVF S hS R y.1
              (y.2 : AddChar y.1.toPointedLocalField.carrier ℂ) a
              ∂(dxMeasure y.1.toPointedLocalField.carrier n))) := by
  let Sf := fourierSetting hc S
  let S₀ := pointedBaseOf hc ϖ hU S
  refine ⟨?_, ?_, ?_⟩
  · intro F F' R R' hR hR' hmk
    obtain ⟨N, hN⟩ := locCE_eq_of_mk_eq hc D ϖ θ hU hθ S hS F F' R R' hR hR' hmk
    exact ⟨N, fun T hT ψ hψ a _ => hN T hT ψ hψ a⟩
  · intro F G F'' R R' R'' hR hR' hR'' hmk
    obtain ⟨N, hN⟩ := FamilyKCCAux.proposition_3_5_family_mul_aux hc ϖ hU S₀
      (pointedBaseOf_base hc ϖ hU S) (rootFormula D.P (Sum.inl (0 : Fin 1)))
      (rootFormula_isQF D.P _)
      (rootConjIFn_one hc D ϖ θ hU hθ S hS (Submodule.Quotient.mk F))
      (rootConjIFn_one hc D ϖ θ hU hθ S hS (Submodule.Quotient.mk G))
      (repToKCCFamily hc ϖ θ hθ.iVF S hS R) (repToKCCFamily hc ϖ θ hθ.iVF S hS R')
      (repToKCCFamily hc ϖ θ hθ.iVF S hS R'')
      (fun c hcRoot => rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
        (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F R hR) c hcRoot)
      (fun c hcRoot => rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
        (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS G R' hR') c hcRoot)
      (fun c hcRoot => by
        rw [← rootConjIFn_one_mul hc D ϖ θ hU hθ S hS _ _ c hcRoot, ← hmk]
        exact rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
          (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F'' R'' hR'') c hcRoot)
    refine ⟨N, fun T hT ψ hψ a => ?_⟩
    rw [← repToKCCFamily_loc_eq_locCE hc ϖ θ hθ.iVF S hS R'' T ψ a,
      ← repToKCCFamily_loc_eq_locCE hc ϖ θ hθ.iVF S hS R T ψ a,
      ← repToKCCFamily_loc_eq_locCE hc ϖ θ hθ.iVF S hS R' T ψ a]
    exact hN T.toPointedLocalField hT ψ hψ ![T.theta]
      ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr
        T.root_eq) a
  · intro F R hR hfA
    let R_leb : Bounded.Rep (M := M) (S.base : Set M) 1 := Bounded.Rep.pint R
    have hR_leb : (Quotient.mk _ R_leb : Sf.Fun 1) = leb F.1 := by
      change Setting.Fun.pint Sf (Quotient.mk _ R) = Setting.Fun.pint Sf F.1
      rw [hR]
    let F_leb : IRep Sf 0 := ⟨leb F.1, FamilyKCCLawsAux.firstInv_of_inv (leb_inv F.2)⟩
    have hg_int : integralIFn Sf 0 (Submodule.Quotient.mk F_leb) =
        integralIFn Sf n (Submodule.Quotient.mk F) := by
      rw [integralIFn_mk, integralIFn_mk]
      exact congrArg (Ideal.Quotient.mk (fnVOIdeal Sf))
        (Subtype.ext (pint_zero (S := Sf) (leb F.1)))
    obtain ⟨N, hN⟩ := Section3.proposition_3_5_5_family_integral hc ϖ hU S₀
      (pointedBaseOf_base hc ϖ hU S) (rootFormula D.P (Sum.inl (0 : Fin 1)))
      (rootFormula_isQF D.P _) α hα
      (rootConjIFn_one hc D ϖ θ hU hθ S hS (Submodule.Quotient.mk F))
      (fun c hcRoot => rootConjIFn_one_ifnAKCC hc D ϖ θ hU hθ S hS α A hA _ hfA c hcRoot)
      (rootConjIFn_one hc D ϖ θ hU hθ S hS (Submodule.Quotient.mk F_leb))
      (fun c hcRoot => by
        rw [rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
          rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
          transportIFn_integralIFn, transportIFn_integralIFn, hg_int])
      (repToKCCFamily hc ϖ θ hθ.iVF S hS R)
      (repToKCCFamily hc ϖ θ hθ.iVF S hS (n := 0) R_leb)
      (fun c hcRoot => rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
        (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F R hR) c hcRoot)
      (fun c hcRoot => rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
        (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F_leb R_leb hR_leb) c hcRoot)
    rw [integralIFn_mk, hspC ⟨leb F.1, leb_inv F.2⟩ R_leb hR_leb]
    refine Filter.Germ.coe_eq.mpr ((eventually_largePPE_iff _).mpr ⟨N, fun y hy => ?_⟩)
    have hspec := hN y.1.toPointedLocalField hy y.2.1 y.2.2 ![y.1.theta]
      ((holdsAt_rootFormula_append_iff (p := 0) y.1.toPointedLocalField D.P ![y.1.theta] Fin.elim0).mpr
        y.1.root_eq)
    rw [repToKCCFamily_zero_loc_eq_spPsi] at hspec
    dsimp only
    rw [hspec]
    congr 1; funext a
    exact repToKCCFamily_loc_eq_locCE hc ϖ θ hθ.iVF S hS R y.1 y.2.1 a

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (5) (integral formula for `spCE`)**:
convenient direct form of `proposition_3_5_5_E` (c) instantiated at `spCE`. -/
theorem spCE_integralIFn_E {n : ℕ} (α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin n → VF M))
    (hA : A = {a | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a))})
    (F : IRep (fourierSetting hc S) n) (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hR : Quotient.mk _ R = F.1)
    (hfA : (Submodule.Quotient.mk F : IFn (fourierSetting hc S) n) ∈
      ifnAKCC (fourierSetting hc S) n A) :
    spCE hc D ϖ θ hU hθ S hS (integralIFn (fourierSetting hc S) n (Submodule.Quotient.mk F)) =
      ↑(fun y : CharPairE D.P =>
        ∫ a in {a : Fin n → y.1.toPointedLocalField.carrier |
            y.1.toPointedLocalField.HoldsAt α (Fin.append ![y.1.theta] a) Fin.elim0},
          locCE hc ϖ θ hθ.iVF S hS R y.1
            (y.2 : AddChar y.1.toPointedLocalField.carrier ℂ) a
            ∂(dxMeasure y.1.toPointedLocalField.carrier n)) :=
  (proposition_3_5_5_E hc D ϖ θ hU hθ S hS α hα A hA
    (spCE hc D ϖ θ hU hθ S hS) (spCE_mk hc D ϖ θ hU hθ S hS)).2.2 F R hR hfA

include hU hS in
private theorem eventually_locCE_add {n : ℕ}
    (R R' : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ (ψ : AddChar T.toPointedLocalField.carrier ℂ)
        (a : Fin n → T.toPointedLocalField.carrier),
        locCE hc ϖ θ hθ.iVF S hS (R.add R') T ψ a =
          locCE hc ϖ θ hθ.iVF S hS R T ψ a + locCE hc ϖ θ hθ.iVF S hS R' T ψ a := by
  obtain ⟨m, N, hN⟩ := support_radius_spec_E hc D ϖ θ hU hθ S hS R
  obtain ⟨m', N', hN'⟩ := support_radius_spec_E hc D ϖ θ hU hθ S hS R'
  refine ⟨max N N', fun T hT ψ a => ?_⟩
  have finite_support (Q : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (k : ℤ)
      (hQ : ∀ b : Fin (1 + n) → T.toPointedLocalField.carrier,
        (∃ i, ¬ (((k * eL T.toPointedLocalField : ℤ) : WithTop ℤ) <
            ord T.toPointedLocalField.carrier (b i))) →
          repLocalE hc ϖ θ hθ.iVF S hS Q T b = 0) :
      (Function.support fun d : T.toPointedLocalField.carrier ⧸ mmSub T.toPointedLocalField.carrier =>
        (repLocalE hc ϖ θ hθ.iVF S hS Q T (Fin.append ![Quotient.out d] a) : ℂ) *
          ψ (Quotient.out d)).Finite := by
    refine (finite_ball_cosets_E T.toPointedLocalField (k * eL T.toPointedLocalField)).subset
      fun d hd => ?_
    by_contra h
    rw [Set.mem_ofPred_eq] at h
    have hzero := hQ (Fin.append ![Quotient.out d] a)
      ⟨Fin.castAdd n 0, by simpa only [Fin.append_left, Matrix.cons_val_zero] using h⟩
    exact hd (by simp [hzero])
  simp only [locCE, repLocalE_add, Complex.ofReal_add, add_mul]
  exact finsum_add_distrib (finite_support R m (hN T ((le_max_left _ _).trans_lt hT)))
    (finite_support R' m' (hN' T ((le_max_right _ _).trans_lt hT)))

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (5) over `𝕊_{E,ϖ}`, the homomorphism**:
`f ↦ (f_{T, ψ}(a))_{(T, ψ, a) ∈ TriplesAE D.P α}` is an additive map
`fn(A, KCC) →+ Filter.Germ (largeTAE D.P α) ℂ`, given on representatives by `locCE`, which is
multiplicative for the pointwise product of values (`mulIFn`). -/
theorem proposition_3_5_5_hom_E {n : ℕ} (α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin n → VF M))
    (hA : A = {a | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a))}) :
    ∃ Φ : ifnAKCC (fourierSetting hc S) n A →+ Filter.Germ (largeTAE D.P α) ℂ,
      (∀ (f : ifnAKCC (fourierSetting hc S) n A) (F : IRep (fourierSetting hc S) n)
        (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)),
        Quotient.mk _ R = F.1 → (Submodule.Quotient.mk F : IFn (fourierSetting hc S) n) = f →
        Φ f = ↑(fun x : TriplesAE D.P α =>
          locCE hc ϖ θ hθ.iVF S hS R x.1.1.1
            (x.1.1.2 : AddChar x.1.1.1.toPointedLocalField.carrier ℂ) x.1.2)) ∧
      ∀ f g : ifnAKCC (fourierSetting hc S) n A,
        Φ ⟨FourierSection4.Bdd.mulIFn (fourierSetting hc S) n f g,
          Section3.mulIFn_mem_ifnAKCC hc S A f g f.2⟩ = Φ f * Φ g := by
  let Sf := fourierSetting hc S
  let H := ifnAKCC Sf n A
  obtain ⟨hcongr, hmul, _⟩ := proposition_3_5_5_E hc D ϖ θ hU hθ S hS α hα A hA
    (spCE hc D ϖ θ hU hθ S hS) (spCE_mk hc D ϖ θ hU hθ S hS)
  let Fout (f : H) : IRep Sf n := Quotient.out (f : IFn Sf n)
  let Rout (f : H) : Bounded.Rep (M := M) (S.base : Set M) (1 + n) := Quotient.out (Fout f).1
  have hFout (f : H) : (Submodule.Quotient.mk (Fout f) : IFn Sf n) = f :=
    Quotient.out_eq (f : IFn Sf n)
  have hRout (f : H) : Quotient.mk _ (Rout f) = (Fout f).1 := Quotient.out_eq _
  let germ (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) :
      Filter.Germ (largeTAE D.P α) ℂ :=
    ↑(fun x : TriplesAE D.P α => locCE hc ϖ θ hθ.iVF S hS R x.1.1.1 x.1.1.2.1 x.1.2)
  have hgerm (f : H) (F : IRep Sf n) (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
      (hR : Quotient.mk _ R = F.1) (hF : (Submodule.Quotient.mk F : IFn Sf n) = f) :
      germ (Rout f) = germ R := by
    obtain ⟨N, hN⟩ := hcongr (Fout f) F (Rout f) R (hRout f) hR ((hFout f).trans hF.symm)
    exact Filter.Germ.coe_eq.mpr ((eventually_largeTAE_iff _).mpr ⟨N, fun x hx =>
      hN x.1.1.1 hx x.1.1.2.1 x.1.1.2.2 x.1.2 x.2⟩)
  have hadd (f g : H) : germ (Rout (f + g)) = germ (Rout f) + germ (Rout g) := by
    have hR : (Quotient.mk _ ((Rout f).add (Rout g)) : Sf.Fun (1 + n)) = (Fout f + Fout g).1 :=
      congrArg₂ (fun (x y : Sf.Fun (1 + n)) => x + y) (hRout f) (hRout g)
    have hF : (Submodule.Quotient.mk (Fout f + Fout g) : IFn Sf n) = (f + g : H) := by
      rw [Submodule.Quotient.mk_add, hFout, hFout]
      rfl
    rw [hgerm (f + g) (Fout f + Fout g) ((Rout f).add (Rout g)) hR hF]
    obtain ⟨N, hN⟩ := eventually_locCE_add hc D ϖ θ hU hθ S hS (Rout f) (Rout g)
    exact Filter.Germ.coe_eq.mpr ((eventually_largeTAE_iff _).mpr ⟨N, fun x hx =>
      hN x.1.1.1 hx x.1.1.2.1 x.1.2⟩)
  let Φ : H →+ Filter.Germ (largeTAE D.P α) ℂ := AddMonoidHom.mk' (fun f => germ (Rout f)) hadd
  refine ⟨Φ, hgerm, fun f g => ?_⟩
  let fg : H := ⟨FourierSection4.Bdd.mulIFn Sf n f g, Section3.mulIFn_mem_ifnAKCC hc S A f g f.2⟩
  have hF : (Submodule.Quotient.mk (Fout fg) : IFn Sf n) =
      FourierSection4.Bdd.mulIFn Sf n (Submodule.Quotient.mk (Fout f))
        (Submodule.Quotient.mk (Fout g)) := by
    rw [hFout, hFout, hFout]
  obtain ⟨N, hN⟩ := hmul (Fout f) (Fout g) (Fout fg) (Rout f) (Rout g) (Rout fg)
    (hRout f) (hRout g) (hRout fg) hF
  exact Filter.Germ.coe_eq.mpr ((eventually_largeTAE_iff _).mpr ⟨N, fun x hx =>
    hN x.1.1.1 hx x.1.1.2.1 x.1.1.2.2 x.1.2⟩)

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (5) over `𝕊_{E,ϖ}`, slice finiteness**:
for a representative `R` of `F : IRep (fourierSetting hc S) n`, there are `m : ℤ` and `N : ℕ`
(independent of the roots `ϑ_T` and of `a`) such that for all `T : RootedLocalField D.P` with
`p_T > N` and all `a ∈ T^n`, the slice `d ↦ F_T(d, a)` is invariant under `𝔪_T` and vanishes
outside `𝔬(0, m v(ϖ))(T)`. -/
theorem proposition_3_5_5_slices_E {n : ℕ} (F : IRep (fourierSetting hc S) n)
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (hR : Quotient.mk _ R = F.1) :
    ∃ m : ℤ, ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ a : Fin n → T.toPointedLocalField.carrier,
        (∀ d e : T.toPointedLocalField.carrier, e ∈ maxIdeal T.toPointedLocalField.carrier →
          repLocalE hc ϖ θ hθ.iVF S hS R T (Fin.append ![d + e] a) =
            repLocalE hc ϖ θ hθ.iVF S hS R T (Fin.append ![d] a)) ∧
        (∀ d : T.toPointedLocalField.carrier,
          ¬ (((m * eL T.toPointedLocalField : ℤ) : WithTop ℤ) <
              ord T.toPointedLocalField.carrier d) →
          repLocalE hc ϖ θ hθ.iVF S hS R T (Fin.append ![d] a) = 0) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N₁, hN₁⟩ := FamilyKCCAux.proposition_3_5_family_slices_aux hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootFormula D.P (Sum.inl (0 : Fin 1))) (rootFormula_isQF D.P _)
    (rootConjIFn_one hc D ϖ θ hU hθ S hS (Submodule.Quotient.mk F))
    (repToKCCFamily hc ϖ θ hθ.iVF S hS R)
    (fun c hcRoot => rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F R hR) c hcRoot)
  obtain ⟨m, N₂, hN₂⟩ := support_radius_spec_E hc D ϖ θ hU hθ S hS R
  refine ⟨m, max N₁ N₂, fun T hT a => ⟨fun d e he => ?_, fun d hd => ?_⟩⟩
  · have h1 := (hN₁ T.toPointedLocalField ((le_max_left _ _).trans_lt hT) ![T.theta]
      ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr
        T.root_eq)).1 a d e he
    change (repToKCCFamily hc ϖ θ hθ.iVF S hS R).slice T.toPointedLocalField ![T.theta] a (d + e) =
      (repToKCCFamily hc ϖ θ hθ.iVF S hS R).slice T.toPointedLocalField ![T.theta] a d at h1
    rwa [repToKCCFamily_slice, repToKCCFamily_slice] at h1
  · exact hN₂ T ((le_max_right _ _).trans_lt hT) (Fin.append ![d] a)
      ⟨Fin.castAdd n 0, by simpa only [Fin.append_left, Matrix.cons_val_zero] using hd⟩

/-! #### Partial integrals and affine change of variables on `fn(VFⁿ, KCC)` over `𝕊_{E,ϖ}` -/

omit [CharZero (VF M)] in
private theorem repLocalE_cast {P : Polynomial ℤ} {a b : ℕ} (h : a = b)
    (hθv : iVF θ) (R : Bounded.Rep (M := M) (S.base : Set M) a)
    (T : RootedLocalField P) (z : Fin b → T.toPointedLocalField.carrier) :
    repLocalE hc ϖ θ hθv S hS (h ▸ R) T z =
      repLocalE hc ϖ θ hθv S hS R T (z ∘ finCongr h) := by
  subst h
  rfl

omit [CharZero (VF M)] in
private theorem mk_cast_eq_reindexFun {a b : ℕ} (h : a = b)
    (R : Bounded.Rep (M := M) (S.base : Set M) a) :
    (Quotient.mk _ (h ▸ R) : (fourierSetting hc S).Fun b) =
      reindexFun (fourierSetting hc S) (finCongr h) (Quotient.mk _ R) := by
  subst h
  refine Setting.Fun.ext fun q => ?_
  exact Agr.eq (Agr.symm (reindexFun_value (S := fourierSetting hc S) (finCongr rfl)
    (Quotient.mk _ R) q))

private def permMatrix {K : Type*} [Zero K] [One K] {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j => if i = τ j then 1 else 0

private theorem permMatrix_mulVec {K : Type*} [Semiring K] {k : ℕ} (τ : Equiv.Perm (Fin k))
    (z : Fin k → K) : permMatrix τ *ᵥ z = z ∘ τ.symm := by
  funext i
  simp only [Matrix.mulVec, dotProduct, permMatrix, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (τ.symm i)]
  · simp
  · intro j _ hne
    have : i ≠ τ j := fun h => hne ((Equiv.symm_apply_eq τ).mpr h).symm
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem permMatrix_det_ne_zero {K : Type*} [CommRing K] [Nontrivial K] {k : ℕ}
    (τ : Equiv.Perm (Fin k)) : (permMatrix (K := K) τ).det ≠ 0 := by
  have h1 : permMatrix (K := K) τ * permMatrix (K := K) τ.symm = 1 := by
    ext i j
    simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (τ.symm i)]
    · simp
    · intro l _ hne
      have : i ≠ τ l := fun h => hne ((Equiv.symm_apply_eq τ).mpr h).symm
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  intro h0
  have hdet := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hdet
  exact zero_ne_one hdet

include hU hS in
private theorem repLocalE_perm_exists {k : ℕ} (τ : Equiv.Perm (Fin k))
    (R : Bounded.Rep (M := M) (S.base : Set M) k) :
    ∃ R' : Bounded.Rep (M := M) (S.base : Set M) k,
      (Quotient.mk _ R' : (fourierSetting hc S).Fun k) =
        Setting.Fun.permute (fourierSetting hc S) τ (Quotient.mk _ R) ∧
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ z : Fin k → T.toPointedLocalField.carrier,
          repLocalE hc ϖ θ hθ.iVF S hS R' T z =
            repLocalE hc ϖ θ hθ.iVF S hS R T (z ∘ τ.symm) := by
  let Sf := fourierSetting hc S
  let Mat : Matrix (Fin k) (Fin k) (VF M) := permMatrix τ.symm
  have hMat : ∀ i j, (Mat i j).val ∈ (S.base : Set M) := fun i j => by
    simp only [Mat, permMatrix, Matrix.of_apply]
    split_ifs
    · exact Sf.one_mem_base
    · exact Sf.zero_mem_base
  have hdet : Mat.det ≠ 0 := permMatrix_det_ne_zero τ.symm
  let w : Fin k → VF M := 0
  have hw : ∀ j, (w j).val ∈ (S.base : Set M) := fun _ => Sf.zero_mem_base
  let MT : ∀ T : RootedLocalField D.P, Matrix (Fin k) (Fin k) T.toPointedLocalField.carrier :=
    fun _ => permMatrix τ.symm
  have hMT : ∀ i j, IsSpecOfE D.P ϖ θ (Mat i j) (fun T => MT T i j) := fun i j => by
    simp only [Mat, MT, permMatrix, Matrix.of_apply]
    split_ifs
    · exact isSpecOfE_one D.P ϖ θ
    · exact isSpecOfE_zero D.P ϖ θ
  let wT : ∀ T : RootedLocalField D.P, Fin k → T.toPointedLocalField.carrier := fun _ => 0
  have hwT : ∀ j, IsSpecOfE D.P ϖ θ (w j) (fun T => wT T j) := fun _ => isSpecOfE_zero D.P ϖ θ
  let R' := Bounded.Rep.push (Sf.affineTransport Mat hMat hdet w hw) R
  refine ⟨R', ?_, ?_⟩
  · refine Setting.Fun.ext fun y => ?_
    have hxy : Mat *ᵥ (y ∘ τ.symm) + w = y := by
      dsimp only [Mat, w]
      rw [permMatrix_mulVec, add_zero]
      funext i
      simp
    have h1 := Setting.Fun.affine_value (S := Sf) Mat hMat hdet w hw (Quotient.mk _ R)
      (y ∘ τ.symm) y hxy
    have h2 := Setting.Fun.permute_value (S := Sf) τ (Quotient.mk _ R) (y ∘ τ.symm) y
      (by funext i; simp)
    exact Agr.eq (Agr.trans h1 (Agr.symm h2) (fun c hc => Bounded.definable₁_of_mem (Or.inl (by
      rcases hc with hc | ⟨i, rfl⟩
      · exact Or.inl hc
      · exact Or.inr ⟨τ.symm i, rfl⟩))))
  · obtain ⟨N, hN⟩ := repLocalE_affine hc D ϖ θ hU hθ S hS Mat hMat hdet w hw MT hMT wT hwT R
    refine ⟨N, fun T hT z => ?_⟩
    have h := hN T hT (z ∘ τ.symm)
    have hmul : MT T *ᵥ (z ∘ τ.symm) + wT T = z := by
      dsimp only [MT, wT]
      rw [permMatrix_mulVec, add_zero]
      funext i; simp
    rwa [hmul] at h

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (5) over `𝕊_{E,ϖ}`, partial integrals on `IFn`**:
for any coordinate permutation `σ` of `Fin (n₁ + n₂)`, the partial integral
`innerIFn Sf n₁ n₂ (permIFn Sf (n₁ + n₂) σ f)` specializes for `p_T > N` (with `N` independent of
the choice of roots `ϑ_T`, characters `ψ ∈ Ψ_T`, and `x₁`) to
```
  x₁ ↦ ∫_{T^{n₂}} f_{T, ψ}((x₁, y) ∘ σ) dx(y).
``` -/
theorem proposition_3_5_5_prPerm_E {n₁ n₂ : ℕ} (σ : Equiv.Perm (Fin (n₁ + n₂)))
    (F : IRep (fourierSetting hc S) (n₁ + n₂)) (F' : IRep (fourierSetting hc S) n₁)
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + (n₁ + n₂)))
    (R' : Bounded.Rep (M := M) (S.base : Set M) (1 + n₁))
    (hR : Quotient.mk _ R = F.1) (hR' : Quotient.mk _ R' = F'.1)
    (hmk : (Submodule.Quotient.mk F' : IFn (fourierSetting hc S) n₁) =
      innerIFn (fourierSetting hc S) n₁ n₂
        (permIFn (fourierSetting hc S) (n₁ + n₂) σ (Submodule.Quotient.mk F))) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ x₁ : Fin n₁ → T.toPointedLocalField.carrier,
        locCE hc ϖ θ hθ.iVF S hS R' T ψ x₁ =
          ∫ y : Fin n₂ → T.toPointedLocalField.carrier,
            locCE hc ϖ θ hθ.iVF S hS R T ψ ((Fin.append x₁ y) ∘ σ)
              ∂(dxMeasure T.toPointedLocalField.carrier n₂) := by
  let Sf := fourierSetting hc S
  let hdim : 1 + (n₁ + n₂) = (1 + n₁) + n₂ := (Nat.add_assoc 1 n₁ n₂).symm
  let R0 : Bounded.Rep (M := M) (S.base : Set M) ((1 + n₁) + n₂) := hdim ▸ R
  let τ : Equiv.Perm (Fin ((1 + n₁) + n₂)) :=
    (finCongr hdim).symm.trans ((liftX σ).symm.trans (finCongr hdim))
  have hcomp_τ {K : Type} (d : K) (x₁ : Fin n₁ → K) (y : Fin n₂ → K) :
      ((Fin.append (Fin.append ![d] x₁) y) ∘ τ.symm) ∘ finCongr hdim =
        Fin.append ![d] ((Fin.append x₁ y) ∘ σ) := by
    have hτs : τ.symm.toFun ∘ finCongr hdim = (finCongr hdim) ∘ (liftX σ) := by
      funext i
      simp [τ]
    change (Fin.append (Fin.append ![d] x₁) y) ∘ (τ.symm.toFun ∘ finCongr hdim) = _
    rw [hτs, ← Function.comp_assoc, append_assoc_cast' ![d] x₁ y, append_liftX]
  obtain ⟨Rperm, hRperm_mk, N₁, hN₁⟩ := repLocalE_perm_exists hc D ϖ θ hU hθ S hS τ R0
  let Rinner : Bounded.Rep (M := M) (S.base : Set M) (1 + n₁) := Bounded.Rep.pint Rperm
  let Finner : IRep Sf n₁ := innerIRep Sf n₁ n₂ (permIRep Sf (n₁ + n₂) σ F)
  have hRinner_eq : (Quotient.mk _ Rinner : Sf.Fun (1 + n₁)) = Finner.1 := by
    have hperm_eq : (Quotient.mk _ Rperm : Sf.Fun ((1 + n₁) + n₂)) =
        reindexFun Sf (finCongr hdim) (reindexFun Sf (liftX σ) F.1) := by
      have h2 : (Quotient.mk _ R0 : Sf.Fun ((1 + n₁) + n₂)) =
          reindexFun Sf (finCongr hdim) F.1 := by
        rw [← hR]
        exact mk_cast_eq_reindexFun hc S hdim R
      rw [hRperm_mk, h2]
      refine Setting.Fun.ext fun q => ?_
      have h1 := Setting.Fun.permute_value (S := Sf) τ (reindexFun Sf (finCongr hdim) F.1)
        (q ∘ τ.symm) q (by funext i; simp)
      have h3 := reindexFun_value (S := Sf) (finCongr hdim) F.1 (q ∘ τ.symm)
      have h4 := reindexFun_value (S := Sf) (finCongr hdim) (reindexFun Sf (liftX σ) F.1) q
      have h5 := reindexFun_value (S := Sf) (liftX σ) F.1 (q ∘ finCongr hdim)
      have hq : (q ∘ τ.symm) ∘ finCongr hdim = (q ∘ finCongr hdim) ∘ liftX σ := by
        funext i; simp [τ]
      rw [hq] at h3
      have hL : Agr Sf.hc (Setting.Fun.value Sf (Setting.Fun.permute Sf τ (reindexFun Sf (finCongr hdim) F.1)) q)
          (Setting.Fun.value Sf F.1 ((q ∘ finCongr hdim) ∘ liftX σ)) :=
        Agr.trans h1 h3 (fun b hb => Bounded.definable₁_of_mem (Or.inl (by
          rcases hb with hb | ⟨i, rfl⟩
          · exact Or.inl hb
          · exact Or.inr ⟨τ.symm i, rfl⟩)))
      have hR' : Agr Sf.hc (Setting.Fun.value Sf (reindexFun Sf (finCongr hdim) (reindexFun Sf (liftX σ) F.1)) q)
          (Setting.Fun.value Sf F.1 ((q ∘ finCongr hdim) ∘ liftX σ)) :=
        Agr.trans h4 h5 (fun b hb => Bounded.definable₁_of_mem (Or.inl (by
          rcases hb with hb | ⟨i, rfl⟩
          · exact Or.inl hb
          · exact Or.inr ⟨finCongr hdim i, rfl⟩)))
      exact Agr.eq (Agr.trans hL (Agr.symm hR') (fun b hb => Bounded.definable₁_of_mem (Or.inl (by
        rcases hb with hb | ⟨i, rfl⟩
        · exact Or.inl hb
        · exact Or.inr ⟨finCongr hdim (liftX σ i), rfl⟩))))
    change Setting.Fun.pint Sf (Quotient.mk _ Rperm) =
      Setting.Fun.pint Sf (reindexFun Sf (finCongr hdim) (reindexFun Sf (liftX σ) F.1))
    rw [hperm_eq]
  obtain ⟨N₂, hN₂⟩ := locCE_eq_of_mk_eq hc D ϖ θ hU hθ S hS F' Finner R' Rinner hR' hRinner_eq hmk
  obtain ⟨N₃, hN₃⟩ := corollary_3_4_2_pint_E hc D ϖ θ hU hθ S hS Rperm
  obtain ⟨m, N₄, hN₄⟩ := support_radius_spec_E hc D ϖ θ hU hθ S hS R
  obtain ⟨N₅, hN₅⟩ := integrable_repLocal_slice_E hc D ϖ θ hU hθ S hS Rperm
  refine ⟨max (max N₁ N₂) (max N₃ (max N₄ N₅)), fun T hT ψ hψ x₁ => ?_⟩
  have hT1 : N₁ < T.toPointedLocalField.p := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hT
  have hT2 : N₂ < T.toPointedLocalField.p := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hT
  have hT3 : N₃ < T.toPointedLocalField.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hT
  have hT4 : N₄ < T.toPointedLocalField.p :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt hT
  have hT5 : N₅ < T.toPointedLocalField.p :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt hT
  rw [hN₂ T hT2 ψ hψ x₁]
  let S_T : Finset (T.toPointedLocalField.carrier ⧸ mmSub T.toPointedLocalField.carrier) :=
    (finite_ball_cosets_E T.toPointedLocalField (m * eL T.toPointedLocalField)).toFinset
  have hperm_pt (d : T.toPointedLocalField.carrier) (y : Fin n₂ → T.toPointedLocalField.carrier) :
      repLocalE hc ϖ θ hθ.iVF S hS Rperm T (Fin.append (Fin.append ![d] x₁) y) =
        repLocalE hc ϖ θ hθ.iVF S hS R T (Fin.append ![d] ((Fin.append x₁ y) ∘ σ)) := by
    rw [hN₁ T hT1 (Fin.append (Fin.append ![d] x₁) y),
      repLocalE_cast hc ϖ θ S hS hdim hθ.iVF R T _, hcomp_τ d x₁ y]
  have hvan_d (d : T.toPointedLocalField.carrier ⧸ mmSub T.toPointedLocalField.carrier)
      (hd : d ∉ S_T) (z : Fin (n₁ + n₂) → T.toPointedLocalField.carrier) :
      repLocalE hc ϖ θ hθ.iVF S hS R T (Fin.append ![Quotient.out d] z) = 0 := by
    have hnot : ¬ (((m * eL T.toPointedLocalField : ℤ) : WithTop ℤ) <
        ord T.toPointedLocalField.carrier (Quotient.out d)) :=
      fun h => hd ((finite_ball_cosets_E T.toPointedLocalField _).mem_toFinset.mpr h)
    exact hN₄ T hT4 (Fin.append ![Quotient.out d] z)
      ⟨Fin.castAdd (n₁ + n₂) 0, by simpa only [Fin.append_left, Matrix.cons_val_zero] using hnot⟩
  have hinner_eq (d : T.toPointedLocalField.carrier ⧸ mmSub T.toPointedLocalField.carrier) :
      repLocalE hc ϖ θ hθ.iVF S hS Rinner T (Fin.append ![Quotient.out d] x₁) =
        ∫ y : Fin n₂ → T.toPointedLocalField.carrier,
          repLocalE hc ϖ θ hθ.iVF S hS Rperm T (Fin.append (Fin.append ![Quotient.out d] x₁) y)
            ∂(dxMeasure T.toPointedLocalField.carrier n₂) :=
    hN₃ T hT3 (Fin.append ![Quotient.out d] x₁)
  have hsupp_lhs : Function.support (fun d : T.toPointedLocalField.carrier ⧸ mmSub T.toPointedLocalField.carrier =>
      (repLocalE hc ϖ θ hθ.iVF S hS Rinner T (Fin.append ![Quotient.out d] x₁) : ℂ) *
        ψ (Quotient.out d)) ⊆ (S_T : Set _) := by
    intro d hd
    by_contra hnot
    apply hd
    dsimp only
    rw [hinner_eq d]
    have hzero : (fun y : Fin n₂ → T.toPointedLocalField.carrier =>
        repLocalE hc ϖ θ hθ.iVF S hS Rperm T (Fin.append (Fin.append ![Quotient.out d] x₁) y)) =
        fun _ => 0 :=
      funext fun y => (hperm_pt (Quotient.out d) y).trans (hvan_d d hnot _)
    rw [hzero]
    simp
  have hlocCE_sum (y : Fin n₂ → T.toPointedLocalField.carrier) :
      locCE hc ϖ θ hθ.iVF S hS R T ψ ((Fin.append x₁ y) ∘ σ) =
        ∑ d ∈ S_T, (repLocalE hc ϖ θ hθ.iVF S hS Rperm T
          (Fin.append (Fin.append ![Quotient.out d] x₁) y) : ℂ) * ψ (Quotient.out d) := by
    unfold locCE
    rw [finsum_eq_sum_of_support_subset _ fun d hd => by
      by_contra hnot
      exact hd (by simp [hvan_d d hnot])]
    exact Finset.sum_congr rfl fun d _ => by rw [hperm_pt (Quotient.out d) y]
  unfold locCE
  rw [finsum_eq_sum_of_support_subset _ hsupp_lhs]
  have hofReal (d : T.toPointedLocalField.carrier ⧸ mmSub T.toPointedLocalField.carrier) :
      ((∫ y : Fin n₂ → T.toPointedLocalField.carrier,
          repLocalE hc ϖ θ hθ.iVF S hS Rperm T (Fin.append (Fin.append ![Quotient.out d] x₁) y)
            ∂(dxMeasure T.toPointedLocalField.carrier n₂) : ℝ) : ℂ) =
        ∫ y : Fin n₂ → T.toPointedLocalField.carrier,
          (repLocalE hc ϖ θ hθ.iVF S hS Rperm T (Fin.append (Fin.append ![Quotient.out d] x₁) y) : ℂ)
            ∂(dxMeasure T.toPointedLocalField.carrier n₂) :=
    (Complex.ofRealCLM.integral_comp_comm (hN₅ T hT5 (Fin.append ![Quotient.out d] x₁))).symm
  simp_rw [hinner_eq, hofReal, ← integral_mul_const]
  rw [← integral_finsetSum]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hlocCE_sum y).symm)
  · intro d _
    exact (Complex.ofRealCLM.integrable_comp (hN₅ T hT5 (Fin.append ![Quotient.out d] x₁))).mul_const _

/-- Block-diagonal `(1 + n) × (1 + n)` matrix acting as the identity on the character coordinate
and as `Mat` on the `VFⁿ` coordinates. -/
def blockMat1 {K : Type*} [Zero K] [One K] {n : ℕ} (Mat : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (1 + n)) (Fin (1 + n)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 Mat)

private theorem blockMat1_det {K : Type*} [CommRing K] {n : ℕ} (Mat : Matrix (Fin n) (Fin n) K) :
    (blockMat1 Mat).det = Mat.det := by
  unfold blockMat1
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

private theorem blockMat1_mulVec_append {K : Type*} [CommSemiring K] {n : ℕ}
    (Mat : Matrix (Fin n) (Fin n) K) (d : K) (x : Fin n → K) :
    blockMat1 Mat *ᵥ Fin.append ![d] x = Fin.append ![d] (Mat *ᵥ x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.eq_zero j, Fin.append_left]
    simp only [Matrix.mulVec, dotProduct, blockMat1, Matrix.reindex_apply, Matrix.submatrix_apply,
      Fin.sum_univ_add]
    have hL : (∑ a : Fin 1, Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 Mat
        (finSumFinEquiv.symm (Fin.castAdd n 0)) (finSumFinEquiv.symm (Fin.castAdd n a)) *
        Fin.append ![d] x (Fin.castAdd n a)) = d := by
      simp
    have hR : (∑ b : Fin n, Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 Mat
        (finSumFinEquiv.symm (Fin.castAdd n 0)) (finSumFinEquiv.symm (Fin.natAdd 1 b)) *
        Fin.append ![d] x (Fin.natAdd 1 b)) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      simp
    rw [hL, hR, add_zero]; rfl
  · rw [Fin.append_right]
    simp only [Matrix.mulVec, dotProduct, blockMat1, Matrix.reindex_apply, Matrix.submatrix_apply,
      Fin.sum_univ_add]
    have hL : (∑ a : Fin 1, Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 Mat
        (finSumFinEquiv.symm (Fin.natAdd 1 j)) (finSumFinEquiv.symm (Fin.castAdd n a)) *
        Fin.append ![d] x (Fin.castAdd n a)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      simp
    have hR : (∑ b : Fin n, Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 Mat
        (finSumFinEquiv.symm (Fin.natAdd 1 j)) (finSumFinEquiv.symm (Fin.natAdd 1 b)) *
        Fin.append ![d] x (Fin.natAdd 1 b)) = ∑ b : Fin n, Mat j b * x b := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Fin.append_right]
    rw [hL, hR, zero_add]

include hc in
omit [CharZero (VF M)] in
/-- Every entry of `blockMat1 Mat` lies in `S.base` whenever every entry of `Mat` does. -/
theorem blockMat1_mem {n : ℕ} (Mat : Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ i j, (Mat i j).val ∈ (S.base : Set M)) :
    ∀ i j, (blockMat1 Mat i j).val ∈ (S.base : Set M) := by
  intro i j
  simp only [blockMat1, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    split_ifs
    · exact (fourierSetting hc S).one_mem_base
    · exact (fourierSetting hc S).zero_mem_base
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact (fourierSetting hc S).zero_mem_base
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact (fourierSetting hc S).zero_mem_base
  · simp only [Matrix.fromBlocks_apply₂₂]
    exact hMat i j

/-- `blockMat1 Mat` is invertible whenever `Mat` is invertible. -/
theorem blockMat1_det_ne_zero {K : Type*} [CommRing K] {n : ℕ}
    {Mat : Matrix (Fin n) (Fin n) K} (hdet : Mat.det ≠ 0) :
    (blockMat1 Mat).det ≠ 0 := by
  rw [blockMat1_det]
  exact hdet

include hc in
omit [CharZero (VF M)] in
/-- Prepending `0` preserves coordinatewise membership in `S.base`. -/
theorem append_zero_mem {n : ℕ} (w : Fin n → VF M)
    (hw : ∀ j, (w j).val ∈ (S.base : Set M)) :
    ∀ j, (Fin.append (![0] : Fin 1 → VF M) w j).val ∈ (S.base : Set M) := by
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [Fin.append_left, Fin.eq_zero k]
    exact (fourierSetting hc S).zero_mem_base
  · rw [Fin.append_right]
    exact hw k

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.5 (5) over `𝕊_{E,ϖ}`, affine change of variables on `IFn`**:
for `M ∈ GL_n(VF(𝕊_{E,ϖ}))`, `w ∈ VF(𝕊_{E,ϖ})^n` specialized along `𝔏_E` by `M_T`, `w_T`
(`IsSpecOfE`), and `R` representing `F ∈ IRep (fourierSetting hc S) n`, the affine transport along
`(d, x) ↦ (d, M x + w)` specializes to
```
  (f ∘ φ⁻¹)_{T, ψ}(M_T x + w_T) = f_{T, ψ}(x)
```
for `p_T > N`, uniformly in the roots `ϑ_T`, characters `ψ ∈ Ψ_T`, and `x ∈ T^n`. -/
theorem proposition_3_5_5_affine_E {n : ℕ} (Mat : Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ i j, (Mat i j).val ∈ (S.base : Set M)) (hdet : Mat.det ≠ 0)
    (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.base : Set M))
    (MT : ∀ T : RootedLocalField D.P, Matrix (Fin n) (Fin n) T.toPointedLocalField.carrier)
    (hMT : ∀ i j, IsSpecOfE D.P ϖ θ (Mat i j) (fun T => MT T i j))
    (wT : ∀ T : RootedLocalField D.P, Fin n → T.toPointedLocalField.carrier)
    (hwT : ∀ j, IsSpecOfE D.P ϖ θ (w j) (fun T => wT T j))
    (F F' : IRep (fourierSetting hc S) n)
    (R R' : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hR : Quotient.mk _ R = F.1) (hR' : Quotient.mk _ R' = F'.1)
    (haff : F'.1 = Setting.Fun.affine (fourierSetting hc S) (blockMat1 Mat)
      (blockMat1_mem hc S Mat hMat) (blockMat1_det_ne_zero hdet)
      (Fin.append ![0] w) (append_zero_mem hc S w hw) F.1) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ x : Fin n → T.toPointedLocalField.carrier,
        locCE hc ϖ θ hθ.iVF S hS R' T ψ (MT T *ᵥ x + wT T) =
          locCE hc ϖ θ hθ.iVF S hS R T ψ x := by
  let Sf := fourierSetting hc S
  let hMat1 := blockMat1_mem hc S Mat hMat
  let hdet1 := blockMat1_det_ne_zero hdet
  let hw1 := append_zero_mem hc S w hw
  let Rpush := Bounded.Rep.push (Sf.affineTransport (blockMat1 Mat) hMat1 hdet1
    (Fin.append ![0] w) hw1) R
  have hRpush_mk : (Quotient.mk _ Rpush : Sf.Fun (1 + n)) = F'.1 := by
    rw [haff, ← hR]
    rfl
  obtain ⟨N₁, hN₁⟩ := locCE_eq_of_mk_eq hc D ϖ θ hU hθ S hS F' F' R' Rpush hR' hRpush_mk rfl
  let M1T (T : RootedLocalField D.P) := blockMat1 (MT T)
  let w1T (T : RootedLocalField D.P) : Fin (1 + n) → T.toPointedLocalField.carrier :=
    Fin.append ![0] (wT T)
  have hM1T : ∀ i j, IsSpecOfE D.P ϖ θ (blockMat1 Mat i j) (fun T => M1T T i j) := fun i j => by
    simp only [blockMat1, M1T, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      split_ifs
      · exact isSpecOfE_one D.P ϖ θ
      · exact isSpecOfE_zero D.P ϖ θ
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact isSpecOfE_zero D.P ϖ θ
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact isSpecOfE_zero D.P ϖ θ
    · simp only [Matrix.fromBlocks_apply₂₂]
      exact hMT i j
  have hw1T : ∀ j, IsSpecOfE D.P ϖ θ (Fin.append (![0] : Fin 1 → VF M) w j)
      (fun T => w1T T j) := fun j => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [w1T, Fin.append_left, Fin.eq_zero k, Matrix.cons_val_zero]
      exact isSpecOfE_zero D.P ϖ θ
    · simp only [w1T, Fin.append_right]
      exact hwT k
  obtain ⟨N₂, hN₂⟩ := repLocalE_affine hc D ϖ θ hU hθ S hS (blockMat1 Mat) hMat1 hdet1
    (Fin.append ![0] w) hw1 M1T hM1T w1T hw1T R
  refine ⟨max N₁ N₂, fun T hT ψ hψ x => ?_⟩
  rw [hN₁ T ((le_max_left _ _).trans_lt hT) ψ hψ (MT T *ᵥ x + wT T)]
  unfold locCE
  refine finsum_congr fun d => ?_
  have hvec : M1T T *ᵥ Fin.append ![Quotient.out d] x + w1T T =
      Fin.append ![Quotient.out d] (MT T *ᵥ x + wT T) := by
    dsimp only [M1T, w1T]
    rw [blockMat1_mulVec_append]
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.eq_zero k]
      simp [Fin.append_left]
    · simp [Fin.append_right]
  rw [← hvec, hN₂ T ((le_max_right _ _).trans_lt hT) (Fin.append ![Quotient.out d] x)]

end Item5E

/-! ### Bundled Proposition 3.5 over `𝕊_{E,ϖ}` and `𝔓_E` -/

/-- **Remark 6.1 (1), Proposition 3.5 (bundled)** over `𝕊_{E,ϖ}` and `𝔓_E`:
bundles items (1)–(5), the homomorphism on `fn(A, KCC)` (`proposition_3_5_5_hom_E`), slice
finiteness (`proposition_3_5_5_slices_E`), partial integrals (`proposition_3_5_5_prPerm_E`), affine
change of variables (`proposition_3_5_5_affine_E`), all definable-family laws over quantifier-free
parameter sets definable over `𝕊_{E,ϖ}`, and closure of definable families under addition,
multiplication, convolution in `fn^b(Ω)`, `toKCC`, `exp`, and integration — with one cutoff `N`
independent of the choice of roots `ϑ_T`, characters `ψ ∈ Ψ_T`, and parameters `b ∈ C(T)`. -/
theorem proposition_3_5_E :
    (type_of% @proposition_3_5_1_E) ∧ (type_of% @proposition_3_5_2_E) ∧
      (type_of% @proposition_3_5_3_E) ∧ (type_of% @proposition_3_5_4_E) ∧
      (type_of% @proposition_3_5_5_E) ∧ (type_of% @proposition_3_5_5_hom_E) ∧
      (type_of% @proposition_3_5_5_slices_E) ∧ (type_of% @proposition_3_5_family_indep_E) ∧
      (type_of% @proposition_3_5_family_ring_E) ∧ (type_of% @proposition_3_5_family_slices_E) ∧
      (type_of% @KCCFamily.exists_add_mul_E) ∧ (type_of% @proposition_3_5_3_family_E) ∧
      (type_of% @proposition_3_5_4_family_E) ∧ (type_of% @proposition_3_5_5_family_integral_E) ∧
      (type_of% @KRCFamily.exists_fnOmega_mul_E) ∧ (type_of% @KCCFamily.exists_toKCC_E) ∧
      (type_of% @KCCFamily.exists_exp_E) ∧ (type_of% @KCCFamily.exists_integral_E) ∧
      (type_of% @proposition_3_5_5_prPerm_E) ∧ (type_of% @proposition_3_5_5_affine_E) :=
  ⟨@proposition_3_5_1_E, @proposition_3_5_2_E, @proposition_3_5_3_E, @proposition_3_5_4_E,
   @proposition_3_5_5_E, @proposition_3_5_5_hom_E, @proposition_3_5_5_slices_E,
   @proposition_3_5_family_indep_E, @proposition_3_5_family_ring_E,
   @proposition_3_5_family_slices_E, @KCCFamily.exists_add_mul_E, @proposition_3_5_3_family_E,
   @proposition_3_5_4_family_E, @proposition_3_5_5_family_integral_E,
   @KRCFamily.exists_fnOmega_mul_E, @KCCFamily.exists_toKCC_E, @KCCFamily.exists_exp_E,
   @KCCFamily.exists_integral_E, @proposition_3_5_5_prPerm_E, @proposition_3_5_5_affine_E⟩

end SpecializingHK.PaperIII.Section6
