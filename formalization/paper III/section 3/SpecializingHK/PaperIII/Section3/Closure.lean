import SpecializingHK.PaperIII.Section3.SchwartzFamilies
import SpecializingHK.PaperIII.Section3.ClosureAuxFourier

/-!
# Paper III, §3.3–3.4: uniform families are closed under the operations

The proof of Proposition 3.7 uses that the regular distribution of a uniform almost integrable function and the Fourier
transform of a uniform distribution are again uniform ("built from `H` and `D` by products, affine substitutions and
integrals"); in the same way the Fourier transforms and convolutions of a definable family of Schwartz functions are
definable families (Proposition 3.6 for families). Here:

* `uniformDist_dist`: `h` uniform ⇒ its regular distribution `h.dist` is uniform;
* `uniformDist_fourierDist`: `𝔇` uniform ⇒ `fourierDist 𝔇` is uniform;
* `family_fourier_closed`, `family_conv_closed`: definable families of representatives of `f̂_c`, `f_c * g_c`;
and `ClosureCorollaries` states Proposition 3.7 (3) and Proposition 3.6 (2), (3) for families with no hypothesis on the
outputs.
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
open SpecializingHK.PaperII.Section5 (Psi schwartzBruhat cube)

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

include hU hS in
/-- **The regular distribution of a uniform almost integrable function is uniform.** -/
theorem uniformDist_dist {n : ℕ} (h : FourierSection5.Bdd.AlmostInt (fourierSetting hc S) n)
    (H : KCCFamily 1 n) (hH : UniformAlmostInt hc ϖ S h H) :
    ∃ Hd : KCCFamily 2 n, UniformDist hc ϖ S h.dist Hd := by
  have _ := hU; have _ := hS; have _ := (inferInstance : CharZero (VF M))
  exact ClosureAux.uniformDist_dist_aux hc ϖ S h H hH

include hU hS in
/-- **The Fourier transform of a uniform distribution is uniform.** -/
theorem uniformDist_fourierDist {n : ℕ} (D : FourierSection5.Bdd.Dist (fourierSetting hc S) n)
    (H : KCCFamily 2 n) (hH : UniformDist hc ϖ S D H) :
    ∃ Hhat : KCCFamily 2 n, UniformDist hc ϖ S (FourierSection5.Bdd.fourierDist D) Hhat := by
  have _ := hU; have _ := hS
  exact ClosureAux.uniformDist_fourierDist_aux hc ϖ S D H hH

include hU hS in
/-- **Fourier transforms of a definable family of Schwartz functions form a definable family.** -/
theorem family_fourier_closed {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H : KCCFamily m n)
    (hH : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c)) :
    ∃ Hhat : KCCFamily m n, ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      Hhat.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c)
        (FourierSection4.Bdd.fourierIFn _ n (f c)) := by
  have _ := hγ
  exact ClosureAux.family_fourier_closed_aux hc ϖ hU S hS γ f H hH

include hU hS in
/-- **Convolutions of definable families of Schwartz functions form a definable family.** -/
theorem family_conv_closed {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f g : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H G : KCCFamily m n)
    (hH : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c))
    (hG : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      G.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (g c)) :
    ∃ Hfg : KCCFamily m n, ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      Hfg.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (convIFn _ n (f c) (g c)) := by
  have _ := hU; have _ := hS; have _ := hγ; have _ := (inferInstance : CharZero (VF M))
  exact ⟨ClosureAux.convKCCFamily H G, fun c hcγ =>
    ClosureAux.convKCCFamily_representsAt hc ϖ S H G c
      ((fourierSetting hc S).extendVF c) rfl (f c) (g c) (hH c hcγ) (hG c hcγ)⟩

end Pointed

end SpecializingHK.PaperIII.Section3
