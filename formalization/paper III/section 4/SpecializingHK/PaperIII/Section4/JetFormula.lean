import SpecializingHK.PaperIII.Section4.CoefficientLoci
import SpecializingHK.PaperIII.Section4.JetFormulaAux1
import SpecializingHK.PaperIII.Section4.JetFormulaAux2
import SpecializingHK.PaperIII.Section4.JetFormulaAux3
import SpecializingHK.PaperIII.Section4.JetFormulaAux4
import SpecializingHK.PaperIII.Section4.JetFormulaAux5
import SpecializingHK.PaperIII.Section4.JetFormulaAux6
import SpecializingHK.PaperIII.Section4.JetFormulaAux7
import SpecializingHK.PaperIII.Section4.JetFormulaAux8
import SpecializingHK.PaperIII.Section4.JetFormulaAux9
import SpecializingHK.PaperIII.Section4.JetFormulaAux10

/-!
# Paper III, Section 4: the jet formula (Proposition 4.9)

For an object `𝐀 = (A, ω)` of `μVF^⋄[n]` over `K` and a cutoff `N` for it (with lower bound `l`),

  `μ_K([𝐀]) = 𝕃^{n/2} ∑_r [D_{N,r}(𝐀)] 𝕃^{-nN-r}`,

where `D_{N,r}(𝐀)` is the coefficient locus of the points of `A` whose `VF`-coordinates are
`∑_{l ≤ j < N} z_{ij} t^j`, whose `RV`-coordinates have integral valuations, and at which `ω = r`
(`LaurentSetting.coeffClass`). So `μ_K` is the motivic integral, normalized by `μ(𝒪) = 1` and
multiplied by `𝕃^{n/2}`, over the points of the jet schemes of `A`.

The proof follows the paper: the right-hand side `J(𝐀)` does not depend on the cutoff nor on `l`
(`jetSum_cutoff_indep`); it equals `μ_K` on lifts `𝕃𝐔` (a computation with `ev^ℤ`,
`jetSum_lift`); and it is invariant under each step of the isomorphism `𝐀 → 𝕃𝐔` given by the proof of
Forey–Yin's Corollary 6.37 (diamond-integral: the special covariant chain of `lemma_6_21_vfGenerated`,
with regularizations, translations of single coordinates by points named over the base, and maps
`(a, x, s) ↦ (a + c(x, s), x, s)` on pieces); for the last kind the invariance is checked fibrewise
over the space of the other coefficients and the retained `RV`-coordinates and concluded with
Lemma 4.8 (1).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section4
open SpecializingHK.PaperI.Section2
open DiamondIntegral.Section2 DiamondIntegral.Section6
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- **The jet sum** `J(𝐀) = 𝕃^{n/2} ∑_r [D_{N,r}(𝐀)] 𝕃^{-nN-r} ∈ 𝐊_k`. -/
def jetSum {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (l N : ℤ) : KVarPt k :=
  KL _ false ((n : ℚ) / 2) *
    ∑ᶠ r : ℚ, Kι _ false (L.coeffClass A l N r) * KL _ false (-((n : ℚ) * N) - r)

/-- The jet sum does not depend on the cutoff nor on the lower bound. -/
theorem jetSum_cutoff_indep {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    {l N l' N' : ℤ} (h : L.IsCutoff A l N) (h' : L.IsCutoff A l' N') :
    L.jetSum A l N = L.jetSum A l' N' := by
  exact L.jetSum_cutoff_indep_aux A h h'

/-- **Proposition 4.9 (jet formula).** For every object `𝐀` of `μVF^⋄[n]` over `K` and every cutoff
`N` for it, `μ_K([𝐀]) = 𝕃^{n/2} ∑_r [D_{N,r}(𝐀)] 𝕃^{-nN-r}`. -/
theorem proposition_4_9 {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (l N : ℤ)
    (h : L.IsCutoff A l N) :
    L.muK (Bounded.cls L.hc A) = L.jetSum A l N := by
  have hReg {a : ℕ} (C : DefSet (rawMixedSpace (M := M) n a) (L.S.base : Set M))
      (_ : ProperInvariant (L.S.base : Set M) C.carrier) (_ : VFDoublyBounded C.carrier) :
      L.PreservesJetSum (regularization C) := L.preservesJetSum_regularization C
  exact L.jetFormula_of_lifts A l N h (L.jetSum_lift hReg)
    (fun H => L.preservesJetSum_special H hReg (fun D => L.preservesJetSum_centripetal D)
      (fun D => L.preservesJetSum_zeroCentered D))

end LaurentSetting

end SpecializingHK.PaperIII.Section4
