import SpecializingHK.PaperIII.Section4.KRings

/-!
# Paper III, Section 4, before Proposition 4.17

The involution on `𝐊^exp_D` is `KR.star`, named `SpecializingHK.PaperIII.involution_KExp` in the
paper-facing statements. The exponential relation is preserved by `K0.starAdd` using
`RelVar.timesLineNegPhaseIso`, the change of variable `z ↦ -z` on the affine-line factor.
-/

set_option autoImplicit false

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k]

/-- **Section 4, before Proposition 4.17.** On classes the involution acts by

  `[Y → D, g]^* = [Y → D, -g]`.

`Kι D true` sends the class in `K0ExpVar D` to `KExp D`. `RelVar.negPhase` keeps the map to `D`
and negates the phase. The identity on `K0ExpVar D` is `K0.star_cls`. -/
theorem involution_KExp_cls (D : ConsSet k) (Y : RelVar D) :
    KR.star D (Kι D true (K0.cls Y.admExp)) = Kι D true (K0.cls Y.negPhase.admExp) := by
  rw [KR.star, KR.map_ι]
  exact congrArg (Kι D true) (K0.star_cls D Y)

/-- **Section 4, before Proposition 4.17.** The involution fixes `𝕃^q` for every rational exponent
`q`, including the integer and half-integer exponents. `KL D true q` is the group-ring basis element
`Lam.L q` tensored with `1`. This is `KR.map_L` for the phase-negation map. -/
theorem involution_KExp_L (D : ConsSet k) (q : ℚ) :
    KR.star D (KL D true q) = KL D true q :=
  KR.map_L (K0.starAlg D) q

/-- **Section 4, before Proposition 4.17.** The phase-negation endomorphism of `𝐊^exp_D` squares to
the identity ring homomorphism. `KR.hom_ext` tests this on the image of `K0ExpVar D` and the powers
of `𝕃`. On `K0ExpVar D` the square identity is `K0.star_star`. -/
theorem involution_KExp_involutive (D : ConsSet k) :
    (KR.star D).comp (KR.star D) = RingHom.id (KExp D) := by
  apply KR.hom_ext
  · intro a
    simp only [RingHom.comp_apply, KR.star, KR.map_ι, RingHom.id_apply]
    exact congrArg (Kι D true) (K0.star_star D a)
  · intro q
    simp only [RingHom.comp_apply, involution_KExp_L, RingHom.id_apply]

/-- **Section 4, before Proposition 4.17.** Applying the involution of `𝐊^exp_D` twice fixes each
element, by evaluation of `involution_KExp_involutive`. -/
theorem involution_KExp_involutive_apply (D : ConsSet k) (x : KExp D) :
    KR.star D (KR.star D x) = x :=
  DFunLike.congr_fun (involution_KExp_involutive D) x

end SpecializingHK.PaperIII.Section4
