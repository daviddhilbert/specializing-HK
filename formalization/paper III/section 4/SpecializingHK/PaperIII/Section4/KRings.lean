import SpecializingHK.PaperIII.Section4.Functorial
import SpecializingHK.PaperIII.Section4.Roots

/-!
# Paper III, Section 4: the rings `𝐊_D` and `𝐊^exp_D`

`𝐊_D` is obtained from `K_0(Var_D)` by inverting `𝕃` and adjoining a compatible system of roots
`𝕃^{1/N}`, `N ≥ 1` (paper, before Lemma 4.1, and before Lemma 4.8); `𝐊^exp_D` likewise from
`K_0^exp(Var_D)` (before Lemma 4.14). Here `𝐊_D = KR (K0Var D)` and `𝐊^exp_D = KR (K0ExpVar D)`
(`Section4.Roots`: `KR A = ℤ[ℚ] ⊗_{ℤ[X]} A` with `X ↦ 𝕃`, which has the universal property of
`A[𝕃⁻¹]` with compatible roots of `𝕃`, `KR.lift`). `𝐊_k = 𝐊_{pt}`.

The operations extend: fibres at scheme points and pull-backs (ring homomorphisms preserving `𝕃`),
push-forwards and the phase map (additive maps commuting with `𝕃`), the involution `*`, and
`𝐊_D → 𝐊^exp_D`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] {e : Bool}

/-- `K0 D e` is a `ℤ[X]`-algebra by `X ↦ 𝕃_D`. -/
instance K0.algebraPoly (D : ConsSet k) (e : Bool) : Algebra ℤ[X] (K0 D e) :=
  (Polynomial.aeval (K0.L D e)).toRingHom.toAlgebra

theorem K0.algebraMap_X (D : ConsSet k) (e : Bool) : algebraMap ℤ[X] (K0 D e) X = K0.L D e := by
  exact Polynomial.aeval_X _

private theorem polynomial_commutes_of_X {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℤ[X] A] [Algebra ℤ[X] B] (f : A →+* B)
    (hX : f (algebraMap ℤ[X] A X) = algebraMap ℤ[X] B X) (p : ℤ[X]) :
    f (algebraMap ℤ[X] A p) = algebraMap ℤ[X] B p := by
  have h : (f.comp (algebraMap ℤ[X] A)).toIntAlgHom =
      (algebraMap ℤ[X] B).toIntAlgHom := Polynomial.algHom_ext hX
  exact DFunLike.congr_fun h p

/-- `𝐊_D`: `K_0(Var_D)` with `𝕃` inverted and a compatible system of roots of `𝕃` adjoined. -/
abbrev KVar (D : ConsSet k) : Type 1 := KR (K0Var D)

/-- `𝐊^exp_D`: `K_0^exp(Var_D)` with `𝕃` inverted and a compatible system of roots of `𝕃` adjoined. -/
abbrev KExp (D : ConsSet k) : Type 1 := KR (K0ExpVar D)

/-- `𝐊_k`, over the point `Spec k`. -/
abbrev KVarPt (k : Type) [Field k] : Type 1 := KVar (ConsSet.pt k)

/-- `𝐊^exp_k`, over the point `Spec k`. -/
abbrev KExpPt (k : Type) [Field k] : Type 1 := KExp (ConsSet.pt k)

/-- `𝕃^q` in `𝐊_D` or `𝐊^exp_D`. -/
abbrev KL (D : ConsSet k) (e : Bool) (q : ℚ) : KR (K0 D e) := KR.L (K0 D e) q

/-- The structure map `K0 D e → KR (K0 D e)`. -/
abbrev Kι (D : ConsSet k) (e : Bool) : K0 D e →+* KR (K0 D e) := KR.ι (K0 D e)

namespace K0

variable {D D' : ConsSet k}

/-- The fibre map preserves `𝕃`, as a `ℤ[X]`-algebra homomorphism. -/
def fibreAlg (p : D.carrier) : K0 D e →ₐ[ℤ[X]] K0 (ConsSet.pt (ResField D.dim p.1)) e :=
  { fibre p with
    commutes' := polynomial_commutes_of_X (fibre p) (by simpa only [algebraMap_X] using fibre_L p) }

/-- The pull-back as a `ℤ[X]`-algebra homomorphism. -/
def pullAlg (ρ : ConsSet.Hom D' D) : K0 D e →ₐ[ℤ[X]] K0 D' e :=
  { pull ρ with
    commutes' := polynomial_commutes_of_X (pull ρ) (by simpa only [algebraMap_X] using pull_L ρ) }

/-- The push-forward as a `ℤ[X]`-linear map. -/
def pushLin (ρ : ConsSet.Hom D' D) : K0 D' e →ₗ[ℤ[X]] K0 D e :=
  { push ρ with
    map_smul' := by
      intro p x
      change push ρ (p • x) = p • push ρ x
      have hX (y : K0 D' e) : push ρ ((X : ℤ[X]) • y) = (X : ℤ[X]) • push ρ y := by
        simpa only [Algebra.smul_def, algebraMap_X] using push_L_mul ρ y
      induction p using Polynomial.induction_on generalizing x with
      | C n =>
          rw [← Polynomial.algebraMap_eq, eq_intCast, Int.cast_smul_eq_zsmul,
            Int.cast_smul_eq_zsmul, map_zsmul]
      | add p q hp hq => simp only [add_smul, map_add, hp, hq]
      | monomial n a ih =>
          rw [pow_succ, ← mul_assoc, mul_smul, ih, hX]
          simp only [mul_smul] }

/-- The involution `*` as a `ℤ[X]`-algebra homomorphism. -/
def starAlg (D : ConsSet k) : K0ExpVar D →ₐ[ℤ[X]] K0ExpVar D :=
  { star D with
    commutes' := polynomial_commutes_of_X (star D) (by simpa only [algebraMap_X] using star_L D) }

/-- `K_0(Var_D) → K_0^exp(Var_D)` as a `ℤ[X]`-algebra homomorphism. -/
def toExpAlg (D : ConsSet k) : K0Var D →ₐ[ℤ[X]] K0ExpVar D :=
  { toExp D with
    commutes' := polynomial_commutes_of_X (toExp D) (by simpa only [algebraMap_X] using toExp_L D) }

end K0

namespace KR

variable {D D' : ConsSet k}

/-- The **fibre** `𝐊_D → 𝐊_{κ(p)}` (or `𝐊^exp_D → 𝐊^exp_{κ(p)}`) at a scheme point `p` of `D`, a
ring homomorphism. -/
def fibre (p : D.carrier) : KR (K0 D e) →+* KR (K0 (ConsSet.pt (ResField D.dim p.1)) e) :=
  KR.map (K0.fibreAlg p)

/-- The **pull-back** `ρ^* : 𝐊_D → 𝐊_{D'}`, a ring homomorphism. -/
def pull (ρ : ConsSet.Hom D' D) : KR (K0 D e) →+* KR (K0 D' e) := KR.map (K0.pullAlg ρ)

/-- The **push-forward** `ρ_! : 𝐊_{D'} → 𝐊_D`, additive and `𝕃`-linear. -/
def push (ρ : ConsSet.Hom D' D) : KR (K0 D' e) →ₗ[ℤ[X]] KR (K0 D e) :=
  KRm.map (K0.pushLin ρ)

/-- `π_!`, the push-forward to the point. -/
def pi (D : ConsSet k) : KR (K0 D e) →ₗ[ℤ[X]] KR (K0 (ConsSet.pt k) e) := push D.toPt

/-- The involution `*` of `𝐊^exp_D`. -/
def star (D : ConsSet k) : KExp D →+* KExp D := KR.map (K0.starAlg D)

/-- `𝐊_D → 𝐊^exp_D`, `[Y] ↦ [Y, 0]`. -/
def toExp (D : ConsSet k) : KVar D →+* KExp D := KR.map (K0.toExpAlg D)

end KR

/-! ### Fibre detection -/

/-- **Fibre detection in `K0`, up to `𝕃`-torsion.** If at every scheme point `p` of `D` the fibre of
`x` is killed by a power of `𝕃`, then `x` is killed by a power of `𝕃`. (Proved in
`Section4.FibreDetection` by the description of the classes by definable sets and compactness.) -/
def FibreDetection0 (D : ConsSet k) (e : Bool) : Prop :=
  ∀ x : K0 D e, (∀ p : D.carrier, ∃ n : ℕ, K0.L _ e ^ n * K0.fibre p x = 0) →
    ∃ n : ℕ, K0.L D e ^ n * x = 0

/-- Fibre detection in `KR (K0 D e)` follows from fibre detection in `K0` up to `𝕃`-torsion. -/
theorem KR.eq_of_fibre (D : ConsSet k) (h : FibreDetection0 D e) (x y : KR (K0 D e))
    (hxy : ∀ p : D.carrier, KR.fibre p x = KR.fibre p y) : x = y := by
  apply sub_eq_zero.mp
  refine KRm.eq_zero_of_map (fun p : D.carrier => (K0.fibreAlg (e := e) p).toLinearMap) ?_
    (x - y) ?_
  · intro m hm
    change (∀ p : D.carrier, ∃ n : ℕ, (X ^ n : ℤ[X]) • K0.fibre p m = 0) at hm
    simpa only [Algebra.smul_def, map_pow, K0.algebraMap_X] using
      h m (by simpa only [Algebra.smul_def, map_pow, K0.algebraMap_X] using hm)
  · intro p
    change KR.fibre p (x - y) = 0
    rw [map_sub, hxy p, sub_self]

end SpecializingHK.PaperIII.Section4
