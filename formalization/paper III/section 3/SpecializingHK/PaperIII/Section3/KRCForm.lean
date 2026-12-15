import SpecializingHK.PaperIII.Section3.Algebra
import SpecializingHK.PaperIII.Section3.Basic
import HilbertMathlib.Foundation.Algebra.PolynomialCoactionGrading

/-!
# Paper III, §3.1: `KRC` in the paper's form

The paper defines `KRC_𝕊` as the zeroth graded piece of `K^⋄_𝕊[√u][√u⁻¹]`, where `K^⋄_𝕊` is graded by the number of
`VF`-coordinates and `u = 𝐜₀ 𝐨₀` has degree `2`; Fourier-ACVF defines it as `K^⋄_𝕊 ⧸ (u - 1)`. Here:

* `kdCoaction hc T`: the grading of `K^⋄_T` (Fourier-ACVF's polynomial coaction `degCoaction`), as a coaction, and the
  graded ring structure `kdGradedRing` with pieces `kdPiece hc T k`; the class of an object of degree `k` lies in
  degree `k` (`cls_mem_kdPiece`) and `u` in degree `2` (`uD_mem_kdPiece`);
* `krcNormalizationKD hc T : KRC_T ≃+* (zeroth graded piece of K^⋄_T[√u][√u⁻¹])`, sending the class of
  `x ∈ K^⋄_T` homogeneous of degree `k` to `x √u⁻ᵏ` (`krcNormalizationKD_cls`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Polynomial
open DiamondIntegral.Section4.PolynomialCoactionGrading
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open FourierSection2

namespace SpecializingHK.PaperIII.Section3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) (T : Set M)

/-- The grading of `K^⋄_T` by the number of `VF`-coordinates, as a polynomial coaction. -/
def kdCoaction : Coaction (KD hc T) where
  map := Bounded.degCoaction hc (ModelValueGroup M) T
  counit := by
    ext x
    exact Bounded.eval_one_degCoaction hc (ModelValueGroup M) x
  coassoc := by
    ext x : 1
    have h := Bounded.coassoc_degCoaction hc (ModelValueGroup M) x
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom]
    rw [h, DiamondIntegral.Section4.PolynomialDiagonal.diagonal, Polynomial.coe_eval₂RingHom,
      ← Polynomial.C_mul_X_eq_monomial]

/-- The graded pieces of `K^⋄_T`. -/
abbrev kdPiece (k : ℕ) : AddSubgroup (KD hc T) := (kdCoaction hc T).piece k

/-- **`K^⋄_T` is a graded ring.** -/
instance kdGradedRing : GradedRing (kdPiece hc T) := (kdCoaction hc T).grading

theorem cls_mem_kdPiece {k : ℕ} (X : DiamondIntegral.Section6.DiamondCategory.VFObject (M := M) T k) :
    Bounded.cls hc X ∈ kdPiece hc T k := by
  show Bounded.degCoaction hc (ModelValueGroup M) T (Bounded.cls hc X) = monomial k (Bounded.cls hc X)
  rw [Bounded.degCoaction_cls, ← C_mul_X_pow_eq_monomial]

theorem uD_mem_kdPiece : Bounded.uD hc (ModelValueGroup M) T ∈ kdPiece hc T 2 := by
  show Bounded.degCoaction hc (ModelValueGroup M) T (Bounded.uD hc (ModelValueGroup M) T) =
    monomial 2 (Bounded.uD hc (ModelValueGroup M) T)
  rw [Bounded.isHomogeneous_uD hc (ModelValueGroup M), ← C_mul_X_pow_eq_monomial]

/-- **`KRC_T` is the zeroth graded piece of `K^⋄_T[√u][√u⁻¹]`** (the comparison of the paper's definition with
Fourier-ACVF's `K^⋄_T ⧸ (u - 1)`). -/
def krcNormalizationKD :
    KRC hc T ≃+* KRCAlgebra.degZeroSubring (kdPiece hc T) (Bounded.uD hc (ModelValueGroup M) T)
      (uD_mem_kdPiece hc T) :=
  KRCAlgebra.krcNormalization (kdPiece hc T) _ (uD_mem_kdPiece hc T)

/-- The class of an object `𝐗` of degree `k` goes to `[𝐗] √u⁻ᵏ`. -/
theorem krcNormalizationKD_cls {k : ℕ}
    (X : DiamondIntegral.Section6.DiamondCategory.VFObject (M := M) T k) :
    (krcNormalizationKD hc T (Bounded.toKRC hc (ModelValueGroup M) T (Bounded.cls hc X)) :
        KRCAlgebra.LocRing (Bounded.uD hc (ModelValueGroup M) T)) =
      KRCAlgebra.ofK _ (Bounded.cls hc X) * KRCAlgebra.sqrtUInv _ ^ k :=
  KRCAlgebra.krcNormalization_dehom (kdPiece hc T) _ (uD_mem_kdPiece hc T) (cls_mem_kdPiece hc T X)

end SpecializingHK.PaperIII.Section3
