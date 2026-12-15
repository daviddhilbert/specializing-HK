import SpecializingHK.PaperIII.Section6.Schwartz61Aux1

/-!
# Paper III, Remark 6.1 (1): Proposition 3.6 over `𝕊_{E,ϖ}` and `𝔓_E`

Extension of Proposition 3.6 (`\label{sp:SB}`, Schwartz–Bruhat functions, Fourier transforms,
convolutions, the example `𝟙_𝔪 ↦ q^{-1/2} 𝟙_𝒪`, partial transforms and convolutions, and definable
families with closure) to the number-field base `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` and the pairs `(T, ψ)`
(`CharPairE D.P`, filter `largePPE D.P`) of Remark 6.1 (1).

* **Definable-family laws and closure over `𝕊_{E,ϖ}`** (covering partial Fourier transforms and
  partial convolutions, with the remaining coordinates as parameters over `𝕊_{E,ϖ}⟨b⟩`):
  * `proposition_3_6_1_family_radii_E`, `proposition_3_6_1_family_E`: for `p_T > N` and
    `b ∈ C(T)`, `(f_b)_{T, ψ}` vanishes outside a ball and is constant on cosets of a ball (radii
    depending on `(T, b)`, independent of `ψ`), hence is Schwartz–Bruhat;
  * `proposition_3_6_2_families_E`, `proposition_3_6_3_families_E`: `(f̂_b)_{T, ψ} = 𝓕_ψ((f_b)_{T, ψ})`
    and `(f_b * g_b)_{T, ψ} = (f_b)_{T, ψ} * (g_b)_{T, ψ}`;
  * `family_fourier_closed_E`, `family_conv_closed_E`: Fourier transforms and convolutions of
    definable families of Schwartz functions over `𝕊_{E,ϖ}⟨b⟩` form definable families;
  * `proposition_3_6_2_families_closed_E`, `proposition_3_6_3_families_closed_E`: the family forms
    of (2) and (3) with no hypothesis on the output families.
* **Single-function Proposition 3.6 over `𝕊_{E,ϖ}`**:
  * `proposition_3_6_1_radii_E`: if a representative `F` of `f ∈ 𝒮_n` vanishes outside `𝔬(0, α)`
    and is constant on polydiscs of radius `β` with `α = (r_α / s_α) v(ϖ)` and
    `β = (r_β / s_β) v(ϖ)`, then for `p_T > N` and every `ψ ∈ Ψ_T`, `f_{T, ψ}` vanishes outside
    `𝔬(0, α)(T)` and is constant on cosets of `𝔬(0, β)(T)` (radii read through
    `v(ϖ) ↦ v_T(ϖ_T) = eL T.toPointedLocalField`);
  * `proposition_3_6_1_E`: existence of integer-multiple radii `m_α v(ϖ), m_β v(ϖ)` and
    Schwartz–Bruhatness of `f_{T, ψ}` on `T^n` for `p_T > N`;
  * `proposition_3_6_2_E`: `(f̂)_{T, ψ} = 𝓕_ψ(f_{T, ψ})`;
  * `proposition_3_6_3_E`: `(f * g)_{T, ψ} = f_{T, ψ} * g_{T, ψ}`;
  * `proposition_3_6_example_E`: `𝟙_𝔪` specializes to `𝟙_{𝔪_T}` and its Fourier transform
    `𝟙̂_𝔪 = 𝐪⁻¹ 𝟙_𝒪` to `𝓕_ψ(𝟙_{𝔪_T}) = q_T^{-1/2} 𝟙_{𝒪_T}`.
* **Bundled statement**: `proposition_3_6_E`.

In every statement a single residue-characteristic bound `N` suffices for all choices of root
`ϑ_T`, all additive characters `ψ ∈ Ψ_T`, and all parameters `b ∈ C(T)`. As in Section 3, no
literature hypothesis is required: `S` is taken as a `PaperBase M` with `S.base = rootBase hc ϖ θ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section6

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat)
open SpecializingHK.PaperIII.Section3
open SpecializingHK.PaperIII.Section4.TransportsAux

/-! ### Proposition 3.6 for definable families over `𝕊_{E,ϖ}` and closure -/

section FamiliesSchwartzE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.6 (1) for families over `𝕊_{E,ϖ}`, with radii**:
for a definable family `f b ∈ 𝒮_n` over `𝕊_{E,ϖ}⟨b⟩` (`b ∈ C`), there is one bound `N` (independent
of the roots `ϑ_T`, characters `ψ ∈ Ψ_T`, and parameters `b ∈ C(T)`) such that for every
`T : RootedLocalField D.P` with `p_T > N` and every `b ∈ C(T)`, there exist radii `jα, jβ : ℤ`
(independent of `ψ`) such that for every `ψ ∈ Ψ_T`, `(f_b)_{T, ψ}` vanishes outside the open ball
of radius `jα`, is constant on cosets of the open ball of radius `jβ`, and is a Schwartz–Bruhat
function on `T^n`. -/
theorem proposition_3_6_1_family_radii_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n) (H : KCCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∃ jα jβ : ℤ, ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
          (∀ a : Fin n → T.toPointedLocalField.carrier,
            (∃ i, ¬ ((jα : WithTop ℤ) < ord T.toPointedLocalField.carrier (a i))) →
            H.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) a = 0) ∧
          (∀ a v : Fin n → T.toPointedLocalField.carrier,
            (∀ i, (jβ : WithTop ℤ) < ord T.toPointedLocalField.carrier (v i)) →
            H.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) (a + v) =
              H.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) a) ∧
          IsSchwartzBruhat T.toPointedLocalField.carrier
            (H.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b)) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := Section3.proposition_3_6_1_family_radii hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjIFn hc D ϖ θ hU hθ S hS f) H
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
  exact ⟨N, fun T hT b hb => hN T.toPointedLocalField hT (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb)⟩

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.6 (1) for families over `𝕊_{E,ϖ}`**:
for a definable family `f b ∈ 𝒮_n` over `𝕊_{E,ϖ}⟨b⟩`, `(f_b)_{T, ψ}` is Schwartz–Bruhat on `T^n`
for `p_T > N`, with one bound `N` independent of the roots `ϑ_T`, characters `ψ ∈ Ψ_T`, and
parameters `b ∈ C(T)`. -/
theorem proposition_3_6_1_family_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n) (H : KCCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        IsSchwartzBruhat T.toPointedLocalField.carrier
          (H.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b)) := by
  obtain ⟨N, hN⟩ := proposition_3_6_1_family_radii_E hc D ϖ θ hU hθ S hS γ hγ f H hH
  refine ⟨N, fun T hT ψ hψ b hb => ?_⟩
  obtain ⟨_, _, h⟩ := hN T hT b hb
  exact (h ψ hψ).2.2

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.6 (2) for definable families over `𝕊_{E,ϖ}`** (including
partial Fourier transforms in a subset of the variables, with the other variables as parameters):
```
  (f̂_b)_{T, ψ} = 𝓕_ψ((f_b)_{T, ψ})
```
for `p_T > N`, with one bound `N` independent of the roots `ϑ_T`, characters `ψ ∈ Ψ_T`, and
parameters `b ∈ C(T)`. -/
theorem proposition_3_6_2_families_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n) (H Hhat : KCCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hHhat : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Hhat.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (FourierSection4.Bdd.fourierIFn (settingAtE hc S b) n (f b))) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∀ y : Fin n → T.toPointedLocalField.carrier,
          Hhat.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) y =
            fourierDx T.toPointedLocalField.carrier ψ
              (H.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b)) y := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := SchwartzFamiliesAux.proposition_3_6_2_families_aux hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjIFn hc D ϖ θ hU hθ S hS f) H Hhat
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => by
      have hcRoot := ((holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG).1
      rw [← rootConjIFn_fourierIFn hc D ϖ θ hU hθ S hS f c hcRoot]
      exact rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ
        (fun b => FourierSection4.Bdd.fourierIFn (settingAtE hc S b) n (f b)) Hhat hHhat c hcG)
  exact ⟨N, fun T hT ψ hψ b hb y => hN T.toPointedLocalField hT ψ hψ (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb) y⟩

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.6 (3) for definable families over `𝕊_{E,ϖ}`** (including
partial convolutions in a subset of the variables, with the other variables as parameters):
```
  (f_b * g_b)_{T, ψ} = (f_b)_{T, ψ} * (g_b)_{T, ψ}
```
for `p_T > N`, with one bound `N` independent of the roots `ϑ_T`, characters `ψ ∈ Ψ_T`, and
parameters `b ∈ C(T)`. -/
theorem proposition_3_6_3_families_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (f g : (b : Fin p → VF M) → IFn (settingAtE hc S b) n) (H G Hfg : KCCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hG : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (g b))
    (hHfg : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Hfg.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (convIFn (settingAtE hc S b) n (f b) (g b))) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∀ a : Fin n → T.toPointedLocalField.carrier,
          Hfg.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) a =
            convDx T.toPointedLocalField.carrier
              (H.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b))
              (G.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b)) a := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := SchwartzFamiliesAux.proposition_3_6_3_families_aux hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjIFn hc D ϖ θ hU hθ S hS f) (rootConjIFn hc D ϖ θ hU hθ S hS g) H G Hfg
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ g G hG c hcG)
    (fun c hcG => by
      have hcRoot := ((holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG).1
      rw [← rootConjIFn_convIFn hc D ϖ θ hU hθ S hS f g c hcRoot]
      exact rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ
        (fun b => convIFn (settingAtE hc S b) n (f b) (g b)) Hfg hHfg c hcG)
  exact ⟨N, fun T hT ψ hψ b hb a => hN T.toPointedLocalField hT ψ hψ (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb) a⟩

include hU hS in
/-- **Fourier transforms of a definable family of Schwartz functions over `𝕊_{E,ϖ}⟨b⟩` form a
definable family.** -/
theorem family_fourier_closed_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n) (H : KCCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    ∃ Hhat : KCCFamily (1 + p) n, ∀ b : Fin p → VF M,
      Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Hhat.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (FourierSection4.Bdd.fourierIFn (settingAtE hc S b) n (f b)) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨Hhat, hHhat⟩ := Section3.family_fourier_closed hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootGuard_isQF D.P hγ) (rootConjIFn hc D ϖ θ hU hθ S hS f) H
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
  refine ⟨Hhat, fun b hb => ?_⟩
  let c := Fin.append ![⟨θ, hθ.iVF⟩] b
  have hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c) :=
    (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mpr ⟨holds_rootFormula_append hθ b, hb⟩
  have hEq : (FirstOrder.Language.Equiv.refl LRV M) ''
      ((settingAt hc S₀ c).C.base : Set M) = ((settingAtE hc S b).C.base : Set M) := by
    rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
  have hrep := (hHhat c hcG).transport hc ϖ (FirstOrder.Language.Equiv.refl LRV M) rfl hEq
  have hback : transportIFn (FirstOrder.Language.Equiv.refl LRV M) hEq
      (FourierSection4.Bdd.fourierIFn (settingAt hc S₀ c) n
        (rootConjIFn hc D ϖ θ hU hθ S hS f c)) =
      FourierSection4.Bdd.fourierIFn (settingAtE hc S b) n (f b) := by
    rw [transportIFn_fourierIFn, transportBack_rootConjIFn_at_θ hc D ϖ θ hU hθ S hS f b]
  rwa [hback] at hrep

include hU hS in
/-- **Convolutions of definable families of Schwartz functions over `𝕊_{E,ϖ}⟨b⟩` form a
definable family.** -/
theorem family_conv_closed_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (f g : (b : Fin p → VF M) → IFn (settingAtE hc S b) n) (H G : KCCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hG : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (g b)) :
    ∃ Hfg : KCCFamily (1 + p) n, ∀ b : Fin p → VF M,
      Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Hfg.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (convIFn (settingAtE hc S b) n (f b) (g b)) := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨Hfg, hHfg⟩ := Section3.family_conv_closed hc ϖ hU S₀ (pointedBaseOf_base hc ϖ hU S)
    (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjIFn hc D ϖ θ hU hθ S hS f) (rootConjIFn hc D ϖ θ hU hθ S hS g) H G
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ g G hG c hcG)
  refine ⟨Hfg, fun b hb => ?_⟩
  let c := Fin.append ![⟨θ, hθ.iVF⟩] b
  have hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c) :=
    (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mpr ⟨holds_rootFormula_append hθ b, hb⟩
  have hEq : (FirstOrder.Language.Equiv.refl LRV M) ''
      ((settingAt hc S₀ c).C.base : Set M) = ((settingAtE hc S b).C.base : Set M) := by
    rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
  have hrep := (hHfg c hcG).transport hc ϖ (FirstOrder.Language.Equiv.refl LRV M) rfl hEq
  have hback : transportIFn (FirstOrder.Language.Equiv.refl LRV M) hEq
      (convIFn (settingAt hc S₀ c) n
        (rootConjIFn hc D ϖ θ hU hθ S hS f c) (rootConjIFn hc D ϖ θ hU hθ S hS g c)) =
      convIFn (settingAtE hc S b) n (f b) (g b) := by
    rw [transportIFn_convIFn, transportBack_rootConjIFn_at_θ hc D ϖ θ hU hθ S hS f b,
      transportBack_rootConjIFn_at_θ hc D ϖ θ hU hθ S hS g b]
  rwa [hback] at hrep

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.6 (2) for definable families over `𝕊_{E,ϖ}` (closed form)**:
the Fourier transforms of a definable family of Schwartz functions over `𝕊_{E,ϖ}⟨b⟩` form a
definable family, which specializes to the Fourier transforms of the specializations for `p_T > N`
(with one bound `N` independent of the roots `ϑ_T`, characters `ψ ∈ Ψ_T`, and parameters
`b ∈ C(T)`). -/
theorem proposition_3_6_2_families_closed_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n) (H : KCCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    ∃ Hhat : KCCFamily (1 + p) n,
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        Hhat.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
          (FourierSection4.Bdd.fourierIFn (settingAtE hc S b) n (f b))) ∧
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ b : Fin p → T.toPointedLocalField.carrier,
          T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
          ∀ y : Fin n → T.toPointedLocalField.carrier,
            Hhat.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) y =
              fourierDx T.toPointedLocalField.carrier ψ
                (H.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b)) y := by
  obtain ⟨Hhat, hHhat⟩ := family_fourier_closed_E hc D ϖ θ hU hθ S hS γ hγ f H hH
  exact ⟨Hhat, hHhat,
    proposition_3_6_2_families_E hc D ϖ θ hU hθ S hS γ hγ f H Hhat hH hHhat⟩

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.6 (3) for definable families over `𝕊_{E,ϖ}` (closed form)**:
the convolutions of two definable families of Schwartz functions over `𝕊_{E,ϖ}⟨b⟩` form a
definable family, which specializes to the convolutions of the specializations for `p_T > N`
(with one bound `N` independent of the roots `ϑ_T`, characters `ψ ∈ Ψ_T`, and parameters
`b ∈ C(T)`). -/
theorem proposition_3_6_3_families_closed_E {p n : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (f g : (b : Fin p → VF M) → IFn (settingAtE hc S b) n) (H G : KCCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hG : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (g b)) :
    ∃ Hfg : KCCFamily (1 + p) n,
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        Hfg.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
          (convIFn (settingAtE hc S b) n (f b) (g b))) ∧
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ b : Fin p → T.toPointedLocalField.carrier,
          T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
          ∀ a : Fin n → T.toPointedLocalField.carrier,
            Hfg.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) a =
              convDx T.toPointedLocalField.carrier
                (H.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b))
                (G.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b)) a := by
  obtain ⟨Hfg, hHfg⟩ := family_conv_closed_E hc D ϖ θ hU hθ S hS γ hγ f g H G hH hG
  exact ⟨Hfg, hHfg,
    proposition_3_6_3_families_E hc D ϖ θ hU hθ S hS γ hγ f g H G Hfg hH hG hHfg⟩

end FamiliesSchwartzE

/-! ### Single-function Proposition 3.6 over `𝕊_{E,ϖ}` and `𝔓_E` -/

section SingleSchwartzE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.6 (1) over `𝕊_{E,ϖ}`, with given rational radii**:
if a representative `F` of `f ∈ 𝒮_n` over `𝕊_{E,ϖ}` vanishes outside `𝔬(0, α)` and is constant on
polydiscs of radius `β`, where `α = (r_α / s_α) v(ϖ)` (`α ^ s_α = v(ϖ) ^ r_α`) and
`β = (r_β / s_β) v(ϖ)` (`β ^ s_β = v(ϖ) ^ r_β`), then there is a single bound `N` (independent of
the choice of roots `ϑ_T` and of `ψ ∈ Ψ_T`) such that for every `T : RootedLocalField D.P` with
`p_T > N` and every `ψ ∈ Ψ_T`:

(i) `f_{T, ψ}` vanishes outside `𝔬(0, α)(T) = {a | v_T(a_i) > r_α e_T / s_α}`;
(ii) `f_{T, ψ}` is constant on cosets of `𝔬(0, β)(T) = {b | v_T(b_i) > r_β e_T / s_β}`,

where `e_T = v_T(ϖ_T) = eL T.toPointedLocalField` (radii read through `v(ϖ) ↦ v_T(ϖ_T)`). -/
theorem proposition_3_6_1_radii_E {n : ℕ}
    (ϖv : VF M) (hϖv : ϖv.val = ϖ) (hϖ0 : ϖv ≠ 0)
    (F : IRep (fourierSetting hc S) n)
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (hR : Quotient.mk _ R = F.1)
    (rα rβ : ℤ) (sα sβ : ℕ) (hsα : 1 ≤ sα) (hsβ : 1 ≤ sβ) (α β : Gamma M)
    (hα : α ^ (sα : ℤ) = vϖ ϖv hϖ0 ^ rα) (hβ : β ^ (sβ : ℤ) = vϖ ϖv hϖ0 ^ rβ)
    (hvan : FourierSection4.Bdd.VanishOutside α F.1)
    (hconst : FourierSection4.Bdd.ConstOnBalls β F.1) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
        (∀ a : Fin n → T.toPointedLocalField.carrier,
          (∃ i, ¬ (a i = 0 ∨
            ((rα * eL T.toPointedLocalField : ℚ) / sα : ℚ) <
              ((ordZ T.toPointedLocalField.carrier (a i) : ℤ) : ℚ))) →
          locCE hc ϖ θ hθ.iVF S hS R T ψ a = 0) ∧
        (∀ a b : Fin n → T.toPointedLocalField.carrier,
          (∀ i, b i = 0 ∨
            ((rβ * eL T.toPointedLocalField : ℚ) / sβ : ℚ) <
              ((ordZ T.toPointedLocalField.carrier (b i) : ℤ) : ℚ)) →
          locCE hc ϖ θ hθ.iVF S hS R T ψ (a + b) =
            locCE hc ϖ θ hθ.iVF S hS R T ψ a) := by
  let Iα : Fin n → Fin (1 + (1 + n)) := fun i => Fin.natAdd 1 (Fin.natAdd 1 i)
  let φsupp : LRVpt.Formula (Fin (1 + (1 + n)) ⊕ Fin 0) := (ratPolyFormulaE Iα rα sα).not
  have hφsupp : φsupp.IsQF := (ratPolyFormulaE_isQF Iα rα sα).not
  obtain ⟨N₁, hN₁⟩ := bridge_rep_E hc D ϖ θ hU hθ S hS φsupp hφsupp R (by
    intro p hp
    obtain ⟨d, a, rfl⟩ := exists_append p
    have hp' := (Formula.realize_not (M := Pointed M ϖ)).mp hp
    change ¬ Holds ϖ (ratPolyFormulaE Iα rα sα)
      (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] (Fin.append d a))) at hp'
    rw [holds_ratPolyFormulaE_model ϖ hU ϖv hϖv hϖ0 Iα rα sα hsα α hα] at hp'
    have hcoord (i : Fin n) : Fin.append ![⟨θ, hθ.iVF⟩] (Fin.append d a) (Iα i) = a i := by
      simp only [Iα, Fin.append_right]
    simp_rw [hcoord] at hp'
    have hz := hvan d a (by
      change ¬ ∀ i, α.val < vfValue (a i - 0)
      simpa only [sub_zero] using hp')
    rwa [← hR] at hz)
  obtain ⟨N₂, hN₂⟩ := repLocalE_translate_inv_on_rat hc D ϖ θ hU hθ S hS ϖv hϖv hϖ0
    F R hR rβ sβ hsβ β hβ hconst
  refine ⟨max N₁ N₂, fun T hT ψ _ => ⟨?_, ?_⟩⟩
  · intro a ha
    unfold locCE
    have hz (d : T.toPointedLocalField.carrier ⧸ mmSub T.toPointedLocalField.carrier) :
        (repLocalE hc ϖ θ hθ.iVF S hS R T (Fin.append ![Quotient.out d] a) : ℂ) *
          ψ (Quotient.out d) = 0 := by
      rw [hN₁ T ((le_max_left _ _).trans_lt hT) (Fin.append ![Quotient.out d] a)]
      · simp
      · change ¬ T.toPointedLocalField.HoldsAt (ratPolyFormulaE Iα rα sα)
          (Fin.append ![T.theta] (Fin.append ![Quotient.out d] a)) Fin.elim0
        rw [holdsAt_ratPolyFormulaE_local T.toPointedLocalField Iα rα sα hsα]
        have hcoord (i : Fin n) :
            Fin.append ![T.theta] (Fin.append ![Quotient.out d] a) (Iα i) = a i := by
          simp only [Iα, Fin.append_right]
        simp_rw [hcoord]
        exact not_forall.mpr ha
    simp_rw [hz]
    exact finsum_zero
  · intro a b hb
    unfold locCE
    exact finsum_congr fun d => by
      rw [hN₂ T ((le_max_right _ _).trans_lt hT) (Quotient.out d) a b hb]

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.6 (1) over `𝕊_{E,ϖ}`**:
for `f ∈ 𝒮_n` over `𝕊_{E,ϖ}` with representative `F` (and representative `R` of `F.1`), there are
`m_α, m_β : ℤ` and a single `N : ℕ` (independent of the choice of roots `ϑ_T` and of `ψ ∈ Ψ_T`)
such that for every `T : RootedLocalField D.P` with `p_T > N` and every `ψ ∈ Ψ_T`, `f_{T, ψ}`
vanishes outside `𝔬(0, m_α v(ϖ))(T)`, is constant on cosets of `𝔬(0, m_β v(ϖ))(T)` (with radii
read through `v(ϖ) ↦ v_T(ϖ_T) = eL T.toPointedLocalField`), and is a Schwartz–Bruhat function on
`T^n`. -/
theorem proposition_3_6_1_E {n : ℕ} (F : IRep (fourierSetting hc S) n)
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (hR : Quotient.mk _ R = F.1) :
    ∃ mα mβ : ℤ, ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
        (∀ a : Fin n → T.toPointedLocalField.carrier,
          (∃ i, ¬ (((mα * eL T.toPointedLocalField : ℤ) : WithTop ℤ) <
              ord T.toPointedLocalField.carrier (a i))) →
          locCE hc ϖ θ hθ.iVF S hS R T ψ a = 0) ∧
        (∀ a b : Fin n → T.toPointedLocalField.carrier,
          (∀ i, ((mβ * eL T.toPointedLocalField : ℤ) : WithTop ℤ) <
              ord T.toPointedLocalField.carrier (b i)) →
          locCE hc ϖ θ hθ.iVF S hS R T ψ (a + b) =
            locCE hc ϖ θ hθ.iVF S hS R T ψ a) ∧
        IsSchwartzBruhat T.toPointedLocalField.carrier
          (locCE hc ϖ θ hθ.iVF S hS R T ψ) := by
  let Sf := fourierSetting hc S
  obtain ⟨e₁, he₁0, he₁S, hsupp⟩ := FourierSection4.Bdd.exists_xsupp (S := Sf) F.1
  obtain ⟨r, hr0, hrS, hconst⟩ := FourierSection4.Bdd.exists_xconst (S := Sf) F.1
  obtain ⟨k₁, hk₁⟩ := exists_zpow_bound_of_mem_rootBase hc D ϖ θ hU hθ S hS e₁ he₁0 he₁S
  obtain ⟨k₂, hk₂⟩ := exists_zpow_bound_of_mem_rootBase hc D ϖ θ hU hθ S hS r⁻¹
    (inv_ne_zero hr0) (Sf.inv_mem_base hrS)
  let ϖv : VF M := SchwartzAux.ptVF ϖ hU
  have hϖ0 : ϖv ≠ 0 := SchwartzAux.ptVF_ne_zero ϖ hU
  let mα : ℤ := -(k₁ : ℤ)
  let mβ : ℤ := (k₂ : ℤ)
  have hk₂' : Valued.v (ϖv ^ mβ) ≤ Valued.v r := by
    have h1 : (Valued.v r)⁻¹ ≤ (Valued.v (ϖv ^ mβ))⁻¹ := by
      simpa only [mβ, map_inv₀, zpow_neg, map_zpow₀, ϖv] using hk₂
    have hrpos : (0 : ModelValueGroup M) < Valued.v r :=
      zero_lt_iff.mpr ((Valued.v.ne_zero_iff).mpr hr0)
    have hϖpos : (0 : ModelValueGroup M) < Valued.v (ϖv ^ mβ) :=
      zero_lt_iff.mpr ((Valued.v.ne_zero_iff).mpr (zpow_ne_zero mβ hϖ0))
    exact (inv_le_inv₀ hrpos hϖpos).mp h1
  let α : Gamma M := vϖ ϖv hϖ0 ^ mα
  let β : Gamma M := vϖ ϖv hϖ0 ^ mβ
  have hα_val : finiteValue (ϖv ^ mα) (zpow_ne_zero mα hϖ0) = α :=
    SchwartzAux.ptVF_zpow_finiteValue ϖ hU mα
  have hβ_val : finiteValue (ϖv ^ mβ) (zpow_ne_zero mβ hϖ0) = β :=
    SchwartzAux.ptVF_zpow_finiteValue ϖ hU mβ
  have hvan : FourierSection4.Bdd.VanishOutside α F.1 := fun d x hx => by
    apply hsupp d x
    intro hall
    apply hx
    rw [← hα_val, FourierSection4.Bdd.mem_vfBall_zero_iff (zpow_ne_zero mα hϖ0) x]
    exact fun i => lt_of_lt_of_le (hall i) hk₁
  have hcb : FourierSection4.Bdd.ConstOnBalls β F.1 := fun d x x' hxx' => by
    rw [← hβ_val, FourierSection4.Bdd.mem_vfBall_iff (zpow_ne_zero mβ hϖ0) x x'] at hxx'
    exact hconst d x x' (fun i => by
      rw [Valuation.map_sub_swap]
      exact lt_of_lt_of_le (hxx' i) hk₂')
  obtain ⟨N, hN⟩ := proposition_3_6_1_radii_E hc D ϖ θ hU hθ S hS ϖv rfl hϖ0 F R hR
    mα mβ 1 1 le_rfl le_rfl α β (zpow_one α) (zpow_one β) hvan hcb
  refine ⟨mα, mβ, N, fun T hT ψ hψ => ?_⟩
  obtain ⟨h1', h2'⟩ := hN T hT ψ hψ
  have hiff (m : ℤ) (z : T.toPointedLocalField.carrier) :
      (z = 0 ∨ ((m * eL T.toPointedLocalField : ℚ) / (1 : ℕ) : ℚ) <
          ((ordZ T.toPointedLocalField.carrier z : ℤ) : ℚ)) ↔
        ((m * eL T.toPointedLocalField : ℤ) : WithTop ℤ) < ord T.toPointedLocalField.carrier z := by
    by_cases hz : z = 0
    · rw [hz, ord_zero]
      exact iff_of_true (Or.inl rfl) (WithTop.coe_lt_top _)
    · rw [or_iff_right hz, ord_of_ne_zero hz, WithTop.coe_lt_coe, Nat.cast_one, div_one]
      exact_mod_cast Iff.rfl
  have h1 : ∀ a : Fin n → T.toPointedLocalField.carrier,
      (∃ i, ¬ (((mα * eL T.toPointedLocalField : ℤ) : WithTop ℤ) <
          ord T.toPointedLocalField.carrier (a i))) →
      locCE hc ϖ θ hθ.iVF S hS R T ψ a = 0 := fun a ⟨i, hi⟩ =>
    h1' a ⟨i, fun h => hi ((hiff mα (a i)).mp h)⟩
  have h2 : ∀ a b : Fin n → T.toPointedLocalField.carrier,
      (∀ i, ((mβ * eL T.toPointedLocalField : ℤ) : WithTop ℤ) <
          ord T.toPointedLocalField.carrier (b i)) →
      locCE hc ϖ θ hθ.iVF S hS R T ψ (a + b) = locCE hc ϖ θ hθ.iVF S hS R T ψ a :=
    fun a b hb => h2' a b (fun i => (hiff mβ (b i)).mpr (hb i))
  exact ⟨h1, h2, SchwartzAux.isSchwartzBruhat_of_vanish_const T.toPointedLocalField.carrier
    (mα * eL T.toPointedLocalField) (mβ * eL T.toPointedLocalField) h1 h2⟩

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.6 (2) over `𝕊_{E,ϖ}`**:
```
  (f̂)_{T, ψ} = 𝓕_ψ(f_{T, ψ})
```
for `p_T > N`, all `ψ ∈ Ψ_T`, and all `y ∈ T^n`, with a single bound `N` independent of the
choice of roots `ϑ_T` and of `ψ`. -/
theorem proposition_3_6_2_E {n : ℕ} (F Fhat : IRep (fourierSetting hc S) n)
    (hF : (Submodule.Quotient.mk Fhat : IFn (fourierSetting hc S) n) =
      FourierSection4.Bdd.fourierIFn (fourierSetting hc S) n (Submodule.Quotient.mk F))
    (R Rhat : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hR : Quotient.mk _ R = F.1) (hRhat : Quotient.mk _ Rhat = Fhat.1) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ y : Fin n → T.toPointedLocalField.carrier,
        locCE hc ϖ θ hθ.iVF S hS Rhat T ψ y =
          fourierDx T.toPointedLocalField.carrier ψ
            (locCE hc ϖ θ hθ.iVF S hS R T ψ) y := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := SchwartzFamiliesAux.proposition_3_6_2_families_aux hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootFormula D.P (Sum.inl (0 : Fin 1))) (rootFormula_isQF D.P _)
    (rootConjIFn_one hc D ϖ θ hU hθ S hS (Submodule.Quotient.mk F))
    (repToKCCFamily hc ϖ θ hθ.iVF S hS R) (repToKCCFamily hc ϖ θ hθ.iVF S hS Rhat)
    (fun c hcRoot => rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F R hR) c hcRoot)
    (fun c hcRoot => by
      rw [← rootConjIFn_one_fourierIFn hc D ϖ θ hU hθ S hS _ c hcRoot, ← hF]
      exact rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
        (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS Fhat Rhat hRhat) c hcRoot)
  refine ⟨N, fun T hT ψ hψ y => ?_⟩
  have hspec := hN T.toPointedLocalField hT ψ hψ ![T.theta]
    ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr
      T.root_eq) y
  rw [repToKCCFamily_loc_eq_locCE hc ϖ θ hθ.iVF S hS Rhat T ψ y] at hspec
  have hfun : (repToKCCFamily hc ϖ θ hθ.iVF S hS R).loc T.toPointedLocalField ψ ![T.theta] =
      locCE hc ϖ θ hθ.iVF S hS R T ψ :=
    funext fun a => repToKCCFamily_loc_eq_locCE hc ϖ θ hθ.iVF S hS R T ψ a
  rwa [hfun] at hspec

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.6 (3) over `𝕊_{E,ϖ}`**:
```
  (f * g)_{T, ψ} = f_{T, ψ} * g_{T, ψ}
```
(convolution with respect to `dx`) for `p_T > N`, all `ψ ∈ Ψ_T`, and all `a ∈ T^n`, with a single
bound `N` independent of the choice of roots `ϑ_T` and of `ψ`. -/
theorem proposition_3_6_3_E {n : ℕ} (F G H : IRep (fourierSetting hc S) n)
    (hH : (Submodule.Quotient.mk H : IFn (fourierSetting hc S) n) =
      convIFn (fourierSetting hc S) n (Submodule.Quotient.mk F) (Submodule.Quotient.mk G))
    (R R' R'' : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hR : Quotient.mk _ R = F.1) (hR' : Quotient.mk _ R' = G.1)
    (hR'' : Quotient.mk _ R'' = H.1) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ a : Fin n → T.toPointedLocalField.carrier,
        locCE hc ϖ θ hθ.iVF S hS R'' T ψ a =
          convDx T.toPointedLocalField.carrier
            (locCE hc ϖ θ hθ.iVF S hS R T ψ) (locCE hc ϖ θ hθ.iVF S hS R' T ψ) a := by
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := SchwartzFamiliesAux.proposition_3_6_3_families_aux hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootFormula D.P (Sum.inl (0 : Fin 1))) (rootFormula_isQF D.P _)
    (rootConjIFn_one hc D ϖ θ hU hθ S hS (Submodule.Quotient.mk F))
    (rootConjIFn_one hc D ϖ θ hU hθ S hS (Submodule.Quotient.mk G))
    (repToKCCFamily hc ϖ θ hθ.iVF S hS R) (repToKCCFamily hc ϖ θ hθ.iVF S hS R')
    (repToKCCFamily hc ϖ θ hθ.iVF S hS R'')
    (fun c hcRoot => rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F R hR) c hcRoot)
    (fun c hcRoot => rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS G R' hR') c hcRoot)
    (fun c hcRoot => by
      rw [← rootConjIFn_one_convIFn hc D ϖ θ hU hθ S hS _ _ c hcRoot, ← hH]
      exact rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
        (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS H R'' hR'') c hcRoot)
  refine ⟨N, fun T hT ψ hψ a => ?_⟩
  have hspec := hN T.toPointedLocalField hT ψ hψ ![T.theta]
    ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr
      T.root_eq) a
  rw [repToKCCFamily_loc_eq_locCE hc ϖ θ hθ.iVF S hS R'' T ψ a] at hspec
  have hfunR : (repToKCCFamily hc ϖ θ hθ.iVF S hS R).loc T.toPointedLocalField ψ ![T.theta] =
      locCE hc ϖ θ hθ.iVF S hS R T ψ :=
    funext fun x => repToKCCFamily_loc_eq_locCE hc ϖ θ hθ.iVF S hS R T ψ x
  have hfunR' : (repToKCCFamily hc ϖ θ hθ.iVF S hS R').loc T.toPointedLocalField ψ ![T.theta] =
      locCE hc ϖ θ hθ.iVF S hS R' T ψ :=
    funext fun x => repToKCCFamily_loc_eq_locCE hc ϖ θ hθ.iVF S hS R' T ψ x
  rwa [hfunR, hfunR'] at hspec

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.6, the example over `𝕊_{E,ϖ}`**:
the indicator `𝟙_𝔪` on `VF` (`charIFn` with `a = b = 0`, open disc `oc = false` of radius `0`,
and `c = 0`) specializes to `𝟙_{𝔪_T}`, and its Fourier transform `𝟙̂_𝔪 = 𝐪⁻¹ 𝟙_𝒪` specializes to
`𝓕_ψ(𝟙_{𝔪_T}) = q_T^{-1/2} 𝟙_{𝒪_T}` for `p_T > N` (with `N` independent of the choice of roots
`ϑ_T` and of `ψ ∈ Ψ_T`). -/
theorem proposition_3_6_example_E (F Fhat : IRep (fourierSetting hc S) 1)
    (hF : (Submodule.Quotient.mk F : IFn (fourierSetting hc S) 1) =
      FourierSection3.Bdd.Paper.charIFn (fourierSetting hc S) 0 0
        (fun _ => (fourierSetting hc S).zero_mem_base)
        (fun _ => (fourierSetting hc S).zero_mem_base) (fun _ => 1) (fun _ => false) 0
        (fourierSetting hc S).zero_mem_base)
    (hFhat : (Submodule.Quotient.mk Fhat : IFn (fourierSetting hc S) 1) =
      FourierSection4.Bdd.fourierIFn (fourierSetting hc S) 1 (Submodule.Quotient.mk F))
    (R Rhat : Bounded.Rep (M := M) (S.base : Set M) (1 + 1))
    (hR : Quotient.mk _ R = F.1) (hRhat : Quotient.mk _ Rhat = Fhat.1) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ y : Fin 1 → T.toPointedLocalField.carrier,
        locCE hc ϖ θ hθ.iVF S hS R T ψ y =
          {x : Fin 1 → T.toPointedLocalField.carrier |
            x 0 ∈ maxIdeal T.toPointedLocalField.carrier}.indicator 1 y ∧
        locCE hc ϖ θ hθ.iVF S hS Rhat T ψ y =
          {x : Fin 1 → T.toPointedLocalField.carrier |
            x 0 ∈ integers T.toPointedLocalField.carrier}.indicator
            (fun _ => (qInvSqrt T.toPointedLocalField.carrier : ℂ)) y := by
  obtain ⟨N₁, hN₁⟩ := proposition_3_6_example_first_E hc D ϖ θ hU hθ S hS F hF R hR
  obtain ⟨N₂, hN₂⟩ := proposition_3_6_2_E hc D ϖ θ hU hθ S hS F Fhat hFhat R Rhat hR hRhat
  refine ⟨max N₁ N₂, fun T hT ψ hψ y => ?_⟩
  have h1 : ∀ z : Fin 1 → T.toPointedLocalField.carrier,
      locCE hc ϖ θ hθ.iVF S hS R T ψ z =
        {x : Fin 1 → T.toPointedLocalField.carrier |
          x 0 ∈ maxIdeal T.toPointedLocalField.carrier}.indicator 1 z :=
    hN₁ T ((le_max_left _ _).trans_lt hT) ψ hψ
  refine ⟨h1 y, ?_⟩
  rw [hN₂ T ((le_max_right _ _).trans_lt hT) ψ hψ y,
    show locCE hc ϖ θ hθ.iVF S hS R T ψ =
      {x : Fin 1 → T.toPointedLocalField.carrier |
        x 0 ∈ maxIdeal T.toPointedLocalField.carrier}.indicator 1 from funext h1]
  exact fourierDx_indicator_maxIdeal T.toPointedLocalField.carrier ψ hψ y

end SingleSchwartzE

/-! ### Bundled Proposition 3.6 over `𝕊_{E,ϖ}` and `𝔓_E` -/

/-- **Remark 6.1 (1), Proposition 3.6 (bundled)** over `𝕊_{E,ϖ}` and `𝔓_E`:
bundles items (1)–(3) with rational radii (`proposition_3_6_1_E`, `proposition_3_6_1_radii_E`,
`proposition_3_6_2_E`, `proposition_3_6_3_E`), the example `𝟙_𝔪 ↦ q^{-1/2} 𝟙_𝒪`
(`proposition_3_6_example_E`), the definable-family versions covering partial Fourier transforms
and convolutions (`proposition_3_6_2_families_E`, `proposition_3_6_3_families_E`,
`proposition_3_6_1_family_E`, `proposition_3_6_1_family_radii_E`,
`proposition_3_6_2_families_closed_E`, `proposition_3_6_3_families_closed_E`), and closure of
definable families under Fourier transforms and convolutions (`family_fourier_closed_E`,
`family_conv_closed_E`) — with one bound `N` independent of the choice of roots `ϑ_T`, characters
`ψ ∈ Ψ_T`, and parameters `b ∈ C(T)`. -/
theorem proposition_3_6_E :
    (type_of% @proposition_3_6_1_E) ∧ (type_of% @proposition_3_6_1_radii_E) ∧
      (type_of% @proposition_3_6_2_E) ∧ (type_of% @proposition_3_6_3_E) ∧
      (type_of% @proposition_3_6_example_E) ∧
      (type_of% @proposition_3_6_2_families_E) ∧ (type_of% @proposition_3_6_3_families_E) ∧
      (type_of% @proposition_3_6_1_family_E) ∧ (type_of% @proposition_3_6_1_family_radii_E) ∧
      (type_of% @proposition_3_6_2_families_closed_E) ∧
      (type_of% @proposition_3_6_3_families_closed_E) ∧
      (type_of% @family_fourier_closed_E) ∧ (type_of% @family_conv_closed_E) :=
  ⟨@proposition_3_6_1_E, @proposition_3_6_1_radii_E, @proposition_3_6_2_E, @proposition_3_6_3_E,
   @proposition_3_6_example_E, @proposition_3_6_2_families_E, @proposition_3_6_3_families_E,
   @proposition_3_6_1_family_E, @proposition_3_6_1_family_radii_E,
   @proposition_3_6_2_families_closed_E, @proposition_3_6_3_families_closed_E,
   @family_fourier_closed_E, @family_conv_closed_E⟩

end SpecializingHK.PaperIII.Section6
