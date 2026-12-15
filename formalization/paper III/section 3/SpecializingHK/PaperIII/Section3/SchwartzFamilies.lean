import SpecializingHK.PaperIII.Section3.Uniform
import SpecializingHK.PaperIII.Section3.SchwartzFamiliesAuxFourier
import SpecializingHK.PaperIII.Section3.SchwartzFamiliesAuxConv

/-!
# Paper III, Proposition 3.6 for definable families: partial transforms

The last sentences of Proposition 3.6: "similarly for Fourier transforms and convolutions in a subset of the
variables" and "the same holds for definable families over a base `𝕊_ϖ⟨c⟩`, uniformly in `c` and `ψ`". A transform or
a convolution in a subset of the variables is the transform or convolution of the function of the remaining
variables `y` with the other variables `c` as parameters, that is, of a definable family `f_c ∈ 𝒮_n` over
`𝕊_ϖ⟨c⟩`, `c ∈ C`. The families are given by uniform families of representatives (`KCCFamily`, `RepresentsAt`,
§3.4), and the conclusions hold for `p_L` large, uniformly in `c ∈ C(L)` and `ψ ∈ Ψ_L`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi)

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

include hU hS hhens in
/-- **Proposition 3.6 (2) for definable families** (Fourier transforms in a subset of the variables): for a definable
family `f_c ∈ 𝒮_n` over `𝕊_ϖ⟨c⟩`, `c ∈ C`, with uniform families of representatives of `f_c` and of `f̂_c`,
`(f̂_c)_{L,ψ} = 𝓕_ψ((f_c)_{L,ψ})` for `p_L` large, uniformly in `c ∈ C(L)` and `ψ ∈ Ψ_L`. -/
theorem proposition_3_6_2_families {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H Hhat : KCCFamily m n)
    (hH : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c))
    (hHhat : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      Hhat.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c)
        (FourierSection4.Bdd.fourierIFn _ n (f c))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 → ∀ y : Fin n → L.carrier,
        Hhat.loc L ψ c y = fourierDx L.carrier ψ (H.loc L ψ c) y := by
  exact (fun _ => SchwartzFamiliesAux.proposition_3_6_2_families_aux hc ϖ hU S hS γ hγ f H Hhat hH hHhat) hhens

include hU hS hhens in
/-- **Proposition 3.6 (3) for definable families** (convolutions in a subset of the variables):
`(f_c * g_c)_{L,ψ} = (f_c)_{L,ψ} * (g_c)_{L,ψ}` for `p_L` large, uniformly in `c ∈ C(L)` and `ψ ∈ Ψ_L`. -/
theorem proposition_3_6_3_families {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f g : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H G Hfg : KCCFamily m n)
    (hH : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c))
    (hG : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      G.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (g c))
    (hHfg : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      Hfg.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (convIFn _ n (f c) (g c))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 → ∀ a : Fin n → L.carrier,
        Hfg.loc L ψ c a = convDx L.carrier (H.loc L ψ c) (G.loc L ψ c) a := by
  exact (fun _ => SchwartzFamiliesAux.proposition_3_6_3_families_aux hc ϖ hU S hS γ hγ f g H G Hfg hH hG hHfg) hhens

end Pointed

end SpecializingHK.PaperIII.Section3
