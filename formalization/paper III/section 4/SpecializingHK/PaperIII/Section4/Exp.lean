import SpecializingHK.PaperIII.Section4.RelClass
import SpecializingHK.PaperIII.Section4.BaseChangeK
import SpecializingHK.PaperIII.Section4.ExpAux1
import SpecializingHK.PaperIII.Section4.ExpAux2
import SpecializingHK.PaperIII.Section4.ExpAux3
import FourierSection5.BoundedBC
import FourierSection3.BoundedKCCRing
import FourierSection3.BoundedExp

/-!
# Paper III, Section 4: the exponential realization (Theorem 4.11, Example 4.12)

* `K0.phasePush π φ`: `[Y → D, g] ↦ [Y → D', g + φ ∘ ρ]` for a morphism `π : D → D'` and a polynomial
  `φ` on the ambient space of `D` (the phase map `P` of the paper takes `φ = d_0`).
* `ct a`: the coefficient of `t^0` of `a ∈ k((t))`; additive, `0` on `𝔪_K`, the residue map on `𝒪_K`.
* `muExpOf`: `μ^exp_K(Φ) = ∑ [Y, a_0 ∘ ρ]` for `I_Φ = ∑ [Y → D_Φ]` (`D_Φ = 𝔸^{h+1}`, coordinates
  `a_{-h}, …, a_0`), for a representative of `Φ ∈ fn^b(Ω)` whose fibres depend only on the coset
  modulo `𝔪` (Fourier-ACVF, Lemma 3.3), with support in `t^{-h} 𝒪`.
* **Theorem 4.11** (`muExpK`, `theorem_4_11`): `μ^exp_K` is well defined and induces a ring
  homomorphism `KCC_K → 𝐊^exp_k` extending `μ_K` on `KRC_K ⊆ KCC_K`, with
  `exp(a) ↦ [Spec k, ct(a)]`; and its base-change form for a base `𝕊 ⊆ K`.
* **Example 4.12**: the realization of the one-variable Weil-index integral, and `[𝔸^1, a z^2]` is a
  unit of `𝐊^exp_k`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language Polynomial
open AlgebraicGeometry CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecializingHK.PaperI.Section2
open FourierSection2 FourierSection3 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section4

/-! ### The phase map -/

section PhasePush

variable {k : Type} [Field k] {e : Bool} {D D' : ConsSet k}

/-- `[Y → D, g] ↦ [Y → D', g + φ ∘ ρ]`, additive. -/
def K0.phasePush (π : ConsSet.Hom D D') (φ : MvPolynomial (Fin D.dim) k) : K0 D e →+ K0ExpVar D' :=
  K0.lift (fun Y => K0.cls ({ Y.1.push π with
      phase := Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ) } : RelVar D').admExp)
    (K0.phasePushRel π φ)

theorem K0.phasePush_cls (π : ConsSet.Hom D D') (φ : MvPolynomial (Fin D.dim) k) (Y : Adm D e) :
    K0.phasePush π φ (K0.cls Y) = K0.cls ({ Y.1.push π with
      phase := Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ) } : RelVar D').admExp :=
  K0.lift_cls _ _ Y

/-- `P` as a `ℤ[X]`-linear map (it commutes with multiplication by `𝕃`). -/
def K0.phasePushLin (π : ConsSet.Hom D D') (φ : MvPolynomial (Fin D.dim) k) :
    K0 D e →ₗ[ℤ[X]] K0ExpVar D' :=
  { K0.phasePush π φ with map_smul' := K0.phasePushLin_map_smul π φ }

/-- **The phase map** `P` on `𝐊_D` (or `𝐊^exp_D`), additive and compatible with the powers of `𝕃`. -/
def KR.phasePush (π : ConsSet.Hom D D') (φ : MvPolynomial (Fin D.dim) k) :
    KR (K0 D e) →ₗ[ℤ[X]] KExp D' :=
  KRm.map (K0.phasePushLin π φ)

end PhasePush

/-! ### The constant term -/

section Ct

variable {k : Type} [Field k]

/-- `ct(a)`, the coefficient of `t^0` of `a ∈ k((t))`. -/
def ct (a : LaurentSeries k) : k := a.coeff 0

theorem ct_add (a b : LaurentSeries k) : ct (a + b) = ct a + ct b := by
  simp [ct]

/-- `ct` vanishes on the maximal ideal `𝔪_K` (positive order). -/
theorem ct_eq_zero_of_pos (a : LaurentSeries k) (ha : ∀ n : ℤ, n ≤ 0 → a.coeff n = 0) : ct a = 0 :=
  ha 0 le_rfl

/-- On `𝒪_K`, `ct` is the residue map (the constant coefficient of the power series). -/
theorem ct_eq_constantCoeff (a : PowerSeries k) :
    ct (HahnSeries.ofPowerSeries ℤ k a) = PowerSeries.constantCoeff a := by
  change (HahnSeries.ofPowerSeries ℤ k a).coeff ((0 : ℕ) : ℤ) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]

/-- The class `[Spec k, c]` of the point with the phase `c ∈ k`, in `𝐊^exp_k`. -/
def expPoint [CharZero k] (c : k) : KExpPt k :=
  Kι _ true (K0.phased (ConsSet.pt k) (MvPolynomial.C c) (fun h => absurd h (by simp)))

end Ct

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- The Fourier-ACVF setting over the base `K`. -/
abbrev SetK : FourierSection2.Setting M := SpecializingHK.PaperIII.Section3.fourierSetting L.hc L.S

/-- `KCC_K`. -/
abbrev KCCK (L : LaurentSetting k M) : Type := KCC L.SetK

/-- `ct` on `VF(K)`: `ct(a)` for `a = ι(a')`, `a' ∈ k((t))`. -/
def ctK (a : DiamondIntegral.Section2.VF M) (ha : a.val ∈ (L.S.base : Set M)) : k :=
  ct ((L.base_vf a).mp ha).choose

theorem ctK_ι (a : LaurentSeries k) (ha : (L.ι a).val ∈ (L.S.base : Set M)) :
    L.ctK (L.ι a) ha = ct a := by
  unfold ctK
  exact congrArg ct (L.ι.injective ((L.base_vf (L.ι a)).mp ha).choose_spec)

/-- The coordinate `a_0` (degree `0`) of `D_Φ = 𝔸^{h+1}`, the coefficients of degrees `-h, …, 0`. -/
def degreeZeroCoord (h : ℕ) :
    MvPolynomial (Fin (Box.const 1 (-(h : ℤ)) 1 (by omega)).dim) k :=
  MvPolynomial.X ((Box.const 1 (-(h : ℤ)) 1 (by omega)).idx 0 ⟨h, by simp [Box.const]⟩)

/-- The representative `R` of `Φ ∈ fn^b(Ω)` has fibres depending only on the coset modulo `𝔪`
(Fourier-ACVF, Lemma 3.3), so that `H = 1` is a cutoff in its variable. -/
def CosetFibres (R : Bounded.Rep (M := M) (L.S.base : Set M) 1) : Prop :=
  ∀ X ∈ R.pos ++ R.neg, ∀ x x' : Fin 1 → DiamondIntegral.Section2.VF M,
    x 0 - x' 0 ∈ mmSet →
      Bounded.extObj (Bounded.subset_pairBase_left _ x x') (Bounded.fibreObject X.2 x) =
        Bounded.extObj (Bounded.subset_pairBase_right _ x x') (Bounded.fibreObject X.2 x')

/-- **`μ^exp_K(Φ) = ∑ [Y, a_0 ∘ ρ]` for `I_Φ = ∑ [Y → D_Φ]`** (the definition before Theorem 4.11),
for a representative `R` of `Φ` with coset fibres and support in `t^{-h} 𝒪` (with box `l'` and cutoff
`N` in the other variables). -/
def muExpOf (R : Bounded.Rep (M := M) (L.S.base : Set M) 1) (h : ℕ) (l' N : ℤ) : KExpPt k :=
  KR.phasePush (coeffSpace (k := k) (Box.const 1 (-(h : ℤ)) 1 (by omega))).toPt (degreeZeroCoord h)
    (L.relClass R (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N)

/-- **`μ^exp_K : KCC_K → 𝐊^exp_k`** (Theorem 4.11). -/
def muExpK (L : LaurentSetting k M) : L.KCCK →+* KExpPt k :=
  Ideal.Quotient.lift (fnVOIdeal L.SetK)
    { toFun := L.muExpOmega
      map_one' := L.muExpOmega_one
      map_mul' := L.muExpOmega_mul
      map_zero' := L.muExpOmega_zero
      map_add' := L.muExpOmega_add }
    L.muExpOmega_eq_zero_of_mem_fnVOIdeal

/-- **Theorem 4.11.** `μ^exp_K` is well defined (it does not depend on the representative, on `h`,
or on the other boxes and cutoffs, and vanishes on the functions invariant under `𝒪`), it is a ring
homomorphism `KCC_K → 𝐊^exp_k`, it extends `μ_K` on `KRC_K ⊆ KCC_K` (followed by
`𝐊_k → 𝐊^exp_k`), and it sends `exp(a)` to `[Spec k, ct(a)]` for `a ∈ K`. -/
theorem theorem_4_11 :
    (∀ (Φ : FnOmega L.SetK) (R : Bounded.Rep (M := M) (L.S.base : Set M) 1) (h : ℕ) (l' N : ℤ),
      (Quotient.mk _ R : L.SetK.Fun 1) = Φ.1 → L.CosetFibres R →
      L.WorksB R (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N →
      L.muExpK (Ideal.Quotient.mk _ Φ) = L.muExpOf R h l' N) ∧
    (∀ x : L.KRCK, L.muExpK (toKCC L.SetK x) = KR.toExp _ (L.muKRC x)) ∧
    ∀ (a : DiamondIntegral.Section2.VF M) (ha : a.val ∈ (L.S.base : Set M)),
      L.muExpK (kccExp L.SetK a ha) = expPoint (L.ctK a ha) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Φ R h l' N hR _ hW
    exact L.muExpOmega_eq Φ R h l' N hR hW
  · intro x
    exact L.muExpOmega_toKCC x
  · intro a ha
    let f : LaurentSeries k := ((L.base_vf a).mp ha).choose
    have hf : L.ι f = a := ((L.base_vf a).mp ha).choose_spec
    have hct : L.ctK a ha = ct f := rfl
    rw [hct]
    have harg : (⟨ecFun L.SetK a ha, ecFun_inv a ha⟩ : FnOmega L.SetK) =
        ⟨ecFun L.SetK (L.ι f) (hf.symm ▸ ha), ecFun_inv (L.ι f) (hf.symm ▸ ha)⟩ := by
      have h : ∀ (b : DiamondIntegral.Section2.VF M) (hb : b.val ∈ (L.S.base : Set M)),
          b = a → (⟨ecFun L.SetK a ha, ecFun_inv a ha⟩ : FnOmega L.SetK) =
            ⟨ecFun L.SetK b hb, ecFun_inv b hb⟩ := by
        rintro _ _ rfl; rfl
      exact h (L.ι f) (hf.symm ▸ ha) hf
    change L.muExpOmega ⟨ecFun L.SetK a ha, ecFun_inv a ha⟩ = expPoint (ct f)
    rw [harg]
    exact L.muExpOmega_ecFun f (hf.symm ▸ ha)

/-- **Theorem 4.11, base change.** For a base `𝕊 ⊆ K` (a paper-I base contained in `K`), the
composition of `μ^exp_K` with the base change `KCC_𝕊 → KCC_K` is a ring homomorphism, which on
`KRC_𝕊` is Proposition 4.7 (1) followed by `𝐊_k → 𝐊^exp_k`, and which sends `exp(a)` to
`[Spec k, ct(a)]` for `a ∈ VF(𝕊)`. -/
theorem theorem_4_11_baseChange (S' : PaperBase M) (hS' : S'.base ≤ L.S.base) :
    ∃ μ : KCC (SpecializingHK.PaperIII.Section3.fourierSetting L.hc S') →+* KExpPt k,
      (∀ x, μ x = L.muExpK (FourierSection5.Bdd.kccBc hS' x)) ∧
      (∀ x : SpecializingHK.PaperIII.Section3.KRC L.hc (S'.base : Set M),
        μ (toKCC _ x) = KR.toExp _ (L.muKRCBase _ hS' x)) ∧
      ∀ (a : DiamondIntegral.Section2.VF M) (ha : a.val ∈ (S'.base : Set M)),
        μ (kccExp _ a ha) = expPoint (L.ctK a (hS' ha)) := by
  refine ⟨L.muExpK.comp (FourierSection5.Bdd.kccBc hS'), fun _ => rfl, ?_, ?_⟩
  · intro x
    rw [RingHom.comp_apply,
      FourierSection5.Bdd.kccBc_toKCC (S := SpecializingHK.PaperIII.Section3.fourierSetting L.hc S')
        (T := L.SetK) hS' x]
    exact L.theorem_4_11.2.1 _
  · intro a ha
    rw [RingHom.comp_apply,
      kccBc_kccExp (S := SpecializingHK.PaperIII.Section3.fourierSetting L.hc S')
        (T := L.SetK) hS' a ha]
    exact L.theorem_4_11.2.2 a (hS' ha)

end LaurentSetting

end SpecializingHK.PaperIII.Section4
