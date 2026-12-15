import SpecializingHK.PaperIII.Section6.BridgeFn61
import SpecializingHK.PaperIII.Section3.KCC
import SpecializingHK.PaperIII.Section3.FamilyKCC
import SpecializingHK.PaperIII.Section3.FamilyKCCLaws
import SpecializingHK.PaperIII.Section3.FamilyKCCClosure
import SpecializingHK.PaperIII.Section3.Supplements

/-!
# Paper III, Remark 6.1 (1): auxiliary lemmas for Proposition 3.5 over `𝕊_{E,ϖ}`

Technical helpers supporting `KCC61.lean`:

* **Local character-sum and germ helpers**: finiteness of open balls in `L ⧸ 𝔪_L`
  (`finite_ball_cosets_E`), additivity of `spPsi` (`spPsi_add_E`), and the ring homomorphism
  `toPPEHom : Filter.Germ (largePE P) ℝ →+* Filter.Germ (largePPE P) ℂ`.
* **Uniform support radius and slice integrability over `𝕊_{E,ϖ}`**:
  * `exists_zpow_bound_of_mem_rootBase`: every nonzero element of `VF(𝕊_{E,ϖ})` is bounded in
    valuation by a negative power of `ϖ`, proved unconditionally via completeness of
    `ACVF ∪ {ϖ ∈ 𝔪 \ 0} ∪ {P(ϑ) = 0}` (`holds_iff_of_root`) and the Puiseux model;
  * `bridge_rep_E`, `support_radius_spec_E`, and `integrable_repLocal_slice_E`: vanishing outside a
    uniform open polydisc `𝔬(0, m v(ϖ))(T)` (`m : ℤ`) and slice integrability for representatives
    over `𝕊_{E,ϖ}`.
* **Packing representatives into `KCCFamily 1 n`**: `krcToKCC` and `repToKCCFamily`, connecting
  `repLocalE` and character sums to `KCCFamily.slice`, `KCCFamily.loc`, and `KCCFamily.RepresentsAt`.
* **Canonical root conjugation for `IFn`, `FnOmega`, `KRC`, and elements**: `rootConjIFn`,
  `rootConjFnOmega`, `rootConjKRC`, `rootConjElem`, and their single-root (`p = 0`) counterparts,
  together with compatibility with `KCCFamily.RepresentsAt`, `KRCFamily.RepresentsAt`, ring
  operations, `ifnAKCC`, `integralIFn`, `toKCC`, `kccExp`, graphs, and inverse transport at `θ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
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

/-! ### Local character-sum helpers and `toPPEHom` -/

section LocalHelpers

/-- The pullback `toPPE` from real germs on `𝔏_E` to complex germs on `𝔓_E` as a ring
homomorphism. -/
def toPPEHom (P : Polynomial ℤ) : Filter.Germ (largePE P) ℝ →+* Filter.Germ (largePPE P) ℂ where
  toFun := toPPE
  map_one' := by
    change toPPE ((fun _ : RootedLocalField P => (1 : ℝ)) : Filter.Germ (largePE P) ℝ) = 1
    rw [toPPE_coe]
    rfl
  map_mul' x y := by
    refine Filter.Germ.inductionOn₂ x y fun f g => ?_
    change toPPE ((fun T => f T * g T : RootedLocalField P → ℝ) : Filter.Germ (largePE P) ℝ) =
      toPPE (f : Filter.Germ (largePE P) ℝ) * toPPE (g : Filter.Germ (largePE P) ℝ)
    rw [toPPE_coe, toPPE_coe, toPPE_coe]
    exact congrArg (fun h : CharPairE P → ℂ => (h : Filter.Germ (largePPE P) ℂ))
      (funext fun z => Complex.ofReal_mul (f z.1) (g z.1))
  map_zero' := by
    change toPPE ((fun _ : RootedLocalField P => (0 : ℝ)) : Filter.Germ (largePE P) ℝ) = 0
    rw [toPPE_coe]
    rfl
  map_add' x y := by
    refine Filter.Germ.inductionOn₂ x y fun f g => ?_
    change toPPE ((fun T => f T + g T : RootedLocalField P → ℝ) : Filter.Germ (largePE P) ℝ) =
      toPPE (f : Filter.Germ (largePE P) ℝ) + toPPE (g : Filter.Germ (largePE P) ℝ)
    rw [toPPE_coe, toPPE_coe, toPPE_coe]
    exact congrArg (fun h : CharPairE P → ℂ => (h : Filter.Germ (largePPE P) ℂ))
      (funext fun z => Complex.ofReal_add (f z.1) (g z.1))

theorem toPPEHom_apply {P : Polynomial ℤ} (g : Filter.Germ (largePE P) ℝ) :
    toPPEHom P g = toPPE g := rfl

/-- In any pointed local field `L`, the cosets in `L ⧸ 𝔪_L` whose chosen representatives lie in an
open ball `ord x > γ` form a finite set. -/
theorem finite_ball_cosets_E (L : PointedLocalField) (γ : ℤ) :
    {d : L.carrier ⧸ mmSub L.carrier | (γ : WithTop ℤ) < ord L.carrier (Quotient.out d)}.Finite := by
  obtain ⟨u, hu, huord⟩ := ordZ_surjective (L := L.carrier) γ
  let C : Set L.carrier := {x | vL L.carrier x ≤ vL L.carrier u}
  have hC : IsCompact C := IsNonarchimedeanLocalField.isCompact_closedBall L.carrier (vL L.carrier u)
  let _ : DiscreteTopology (L.carrier ⧸ mmSub L.carrier) :=
    QuotientAddGroup.discreteTopology (isOpen_maxIdeal L.carrier)
  refine (hC.image QuotientAddGroup.continuous_mk).finite_of_discrete.subset fun d hd => ?_
  refine ⟨Quotient.out d, ?_, Quotient.out_eq d⟩
  change vL L.carrier (Quotient.out d) ≤ vL L.carrier u
  by_cases hzero : Quotient.out d = 0
  · rw [hzero, map_zero]
    exact zero_le
  · rw [vL_le_iff hzero hu, huord]
    rw [Set.mem_ofPred_eq, ord_of_ne_zero hzero, WithTop.coe_lt_coe] at hd
    exact hd.le

/-- Additivity of `spPsi` for finitely supported functions modulo `𝔪_K`. -/
theorem spPsi_add_E {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {Φ Ψ : K → ℝ}
    (hΦ : (Function.support fun d : K ⧸ mmSub K => Φ (Quotient.out d)).Finite)
    (hΨ : (Function.support fun d : K ⧸ mmSub K => Ψ (Quotient.out d)).Finite)
    (ψ : AddChar K ℂ) :
    spPsi (fun x => Φ x + Ψ x) ψ = spPsi Φ ψ + spPsi Ψ ψ := by
  have h1 : (Function.support fun d : K ⧸ mmSub K => (Φ (Quotient.out d) : ℂ) * ψ (Quotient.out d)).Finite :=
    hΦ.subset fun d hd h0 => hd (by simp [h0])
  have h2 : (Function.support fun d : K ⧸ mmSub K => (Ψ (Quotient.out d) : ℂ) * ψ (Quotient.out d)).Finite :=
    hΨ.subset fun d hd h0 => hd (by simp [h0])
  simp only [spPsi, Complex.ofReal_add, add_mul]
  exact finsum_add_distrib h1 h2

end LocalHelpers

/-! ### Valuation bound on `VF(𝕊_{E,ϖ})`, support radius, and slice integrability -/

section SupportRadiusE

private def vfZeroT' {α : Type} : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfZero) Fin.elim0

private def vfOneT' {α : Type} : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfOne) Fin.elim0

private def vfMulT' {α : Type} (a b : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfMul) ![a, b]

private def vfPowT' {α : Type} (a : LRVpt.Term α) : ℕ → LRVpt.Term α
  | 0 => vfOneT'
  | n + 1 => vfMulT' (vfPowT' a n) a

private theorem realize_vfZeroT' {K α : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF]
    (p : K) (s : α → K) :
    (vfZeroT'.realize (M := Pointed K p) s : K) = (0 : VFType (M := K)).val := by
  change Structure.funMap (L := LRV) (M := K) Fn.vfZero _ = _
  exact congrArg (Structure.funMap (L := LRV) (M := K) Fn.vfZero)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → K))

private theorem realize_vfOneT' {K α : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF]
    (p : K) (s : α → K) :
    (vfOneT'.realize (M := Pointed K p) s : K) = (1 : VFType (M := K)).val := by
  change Structure.funMap (L := LRV) (M := K) Fn.vfOne _ = _
  exact congrArg (Structure.funMap (L := LRV) (M := K) Fn.vfOne)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → K))

private theorem realize_vfMulT' {K α : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF]
    (p : K) (s : α → K) (a b : LRVpt.Term α) (x y : VFType (M := K))
    (ha : (a.realize (M := Pointed K p) s : K) = x.val)
    (hb : (b.realize (M := Pointed K p) s : K) = y.val) :
    ((vfMulT' a b).realize (M := Pointed K p) s : K) = (x * y).val := by
  refine (Term.realize_functions_apply₂ (L := LRVpt) (M := Pointed K p)
    (f := Sum.inl Fn.vfMul) (t₁ := a) (t₂ := b) (v := s)).trans ?_
  change iVFMul (a.realize (M := Pointed K p) s : K) (b.realize (M := Pointed K p) s : K) = _
  rw [ha, hb]
  rfl

private theorem realize_vfPowT' {K α : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF]
    (p : K) (s : α → K) (a : LRVpt.Term α) (x : VFType (M := K))
    (ha : (a.realize (M := Pointed K p) s : K) = x.val) :
    ∀ k : ℕ, ((vfPowT' a k).realize (M := Pointed K p) s : K) = (x ^ k).val
  | 0 => by rw [vfPowT', pow_zero]; exact realize_vfOneT' p s
  | k + 1 => by
      rw [vfPowT', pow_succ]
      exact realize_vfMulT' p s _ _ _ _ (realize_vfPowT' p s a x ha k) ha

private def splitRootVar : Fin 2 ⊕ Fin 0 → Fin 1 ⊕ (Fin 1 ⊕ Fin 0)
  | Sum.inl 0 => Sum.inl 0
  | Sum.inl 1 => Sum.inr (Sum.inl 0)
  | Sum.inr j => j.elim0

private theorem elim_splitRootVar {K : Type} (r : K) (s : Fin 1 ⊕ Fin 0 → K) :
    Sum.elim ![r] s ∘ splitRootVar = Sum.elim ![r, s (Sum.inl 0)] Fin.elim0 := by
  funext u
  rcases u with i | j
  · fin_cases i <;> rfl
  · exact j.elim0

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

omit [CharZero (VF M)] in
include hU hθ hS in
/-- Every nonzero element `e ∈ VF(𝕊_{E,ϖ})` is bounded in valuation by a negative power `ϖ ^ (-k)`
of `ϖ`: `Valued.v e ≤ Valued.v (ptVF ϖ hU ^ (-(k : ℤ)))`. Proved unconditionally via completeness
of `ACVF ∪ {ϖ ∈ 𝔪 \ 0} ∪ {P(ϑ) = 0}` (`holds_iff_of_root`) and the Puiseux model
`PuiseuxOriginal.Carrier`. -/
theorem exists_zpow_bound_of_mem_rootBase (e : VF M) (he0 : e ≠ 0) (heS : e.val ∈ (S.base : Set M)) :
    ∃ k : ℕ, Valued.v e ≤ Valued.v (SchwartzAux.ptVF ϖ hU ^ (-(k : ℤ))) := by
  obtain ⟨φ, -, hφe, -⟩ := root_base_spec_1 D hc hU hθ e.val (hS ▸ heS) e.property
  have : M ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField :=
    valuedField_of_acvf (M := M)
  have hθvf : IsVFRoot D.P θ := (isRootAt_iff_isVFRoot ϖ D.P θ).mp hθ
  let P := DiamondIntegral.Section5.PuiseuxOriginal.Carrier
  let : LRV.Structure P := DiamondIntegral.Section5.PuiseuxOriginal.canonicalInterpret
  have : P ⊨ Axioms.ACVF := DiamondIntegral.Section5.PuiseuxOriginal.canonical_model_ACVF
  have hP00 : P ⊨ Axioms.ACVF00 := DiamondIntegral.Section5.PuiseuxOriginal.canonical_model_ACVF00
  have hcP : CanonicalStructure.IsCanonical (M := P) :=
    DiamondIntegral.Section5.PuiseuxOriginal.canonicalInterpret_isCanonical
  let t1 : DiamondIntegral.Section5.PuiseuxSeries ℂ :=
    DiamondIntegral.Section5.puiseuxMonomial 1 1
  let ϖ₀v : VFType (M := P) := DiamondIntegral.Section5.PuiseuxOriginal.taggedFieldEquiv.symm t1
  let ϖ₀ : P := ϖ₀v.val
  have ht1_ne : t1 ≠ 0 := by
    intro h
    have he : (t1 : HahnSeries ℚ ℂ) = 0 := congrArg Subtype.val h
    exact HahnSeries.single_ne_zero (one_ne_zero : (1 : ℂ) ≠ 0) he
  have hϖ₀_ne : ϖ₀v ≠ 0 := fun h => ht1_ne (by
    have := congrArg DiamondIntegral.Section5.PuiseuxOriginal.taggedFieldEquiv h
    simpa [ϖ₀v] using this)
  have hϖ₀_lt : SpecializingHK.PaperI.Section3.ambientValuation ϖ₀v < 1 := by
    rw [← not_le]
    intro hle
    have hpred : VFValued.predV (1 : VFType (M := P)) ϖ₀v :=
      (Values.presentation_compatible (1 : VFType (M := P)) ϖ₀v).mpr (by simpa using hle)
    have hpv := (DiamondIntegral.Section5.PuiseuxOriginal.taggedFieldEquiv_valuation 1 ϖ₀v).mp hpred
    simp only [map_one, ϖ₀v, RingEquiv.apply_symm_apply] at hpv
    have hlt : DiamondIntegral.Section5.puiseuxValuation ℂ t1 < 1 := by
      change (0 : WithTop ℚ) < (HahnSeries.single (1 : ℚ) (1 : ℂ)).orderTop
      simp [HahnSeries.orderTop_single]
    exact (not_le_of_gt hlt) hpv
  have hUP : ModelsTheory ϖ₀ ACVFpt := modelsTheory_ACVFpt_of_pointed hcP hP00 hϖ₀_ne hϖ₀_lt
  have : CharZero (VFType (M := P)) := DiamondIntegral.Section6.vf_charZero_of_model00 hP00
  have : IsAlgClosed (VFType (M := P)) := VFAlgClosed.isAlgClosed_vfType
  let PM : Polynomial (VFType (M := P)) := (polyQ D.P).map (algebraMap ℚ (VFType (M := P)))
  have hdeg : PM.degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ (VFType (M := P))).injective]
    exact ne_of_gt (Polynomial.degree_pos_of_irreducible D.irrQ)
  obtain ⟨θ₀v, hθ₀v⟩ := IsAlgClosed.exists_root PM hdeg
  have hθ₀_root : D.P.eval₂ (Int.castRingHom (VFType (M := P))) θ₀v = 0 := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, polyQ, Polynomial.eval₂_map] at hθ₀v
    have hcomp : (algebraMap ℚ (VFType (M := P))).comp (Int.castRingHom ℚ) =
        Int.castRingHom (VFType (M := P)) := RingHom.ext_int _ _
    rwa [hcomp] at hθ₀v
  have hvfP : P ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField :=
    valuedField_of_acvf (M := P)
  have hθ₀vf : IsVFRoot D.P θ₀v.val := ⟨hvfP, θ₀v.property, hθ₀_root⟩
  -- Step 1: transfer `∃ y ∈ VF, φ(ϑ, y) ∧ y ≠ 0` from `(M, ϖ, θ)` to `(P, ϖ₀, θ₀v)`.
  let varY : LRVpt.Term (Fin 1 ⊕ (Fin 1 ⊕ Fin 0)) := Term.var (Sum.inr (Sum.inl 0))
  let ψ_ex : LRVpt.Formula (Fin 1) := exT (φ.relabel splitRootVar ⊓ ∼(varY.equal vfZeroT'))
  have hψM : Holds ϖ ψ_ex ![θ] := by
    rw [holds_exT]
    refine ⟨vfAssign ![e], ⟨fun i => by fin_cases i; exact e.property, fun j => j.elim0⟩, ?_⟩
    rw [Holds, Formula.realize_inf, Formula.realize_not, Formula.realize_equal]
    constructor
    · change (φ.relabel splitRootVar).Realize (M := Pointed M ϖ) (Sum.elim ![θ] (vfAssign ![e]))
      rw [Formula.realize_relabel, elim_splitRootVar]
      exact (hφe e.val e.property).mpr rfl
    · rw [realize_vfZeroT']
      intro h0
      exact he0 (Subtype.ext h0)
  have hψP : Holds ϖ₀ ψ_ex ![θ₀v.val] :=
    (holds_iff_of_root D.P D.irrQ hU hUP hθvf hθ₀vf ψ_ex).mp hψM
  rw [holds_exT] at hψP
  obtain ⟨s₀, hs₀, hbodyP⟩ := hψP
  rw [Holds, Formula.realize_inf, Formula.realize_not, Formula.realize_equal] at hbodyP
  let e₀v : VFType (M := P) := ⟨s₀ (Sum.inl 0), hs₀.1 0⟩
  have he₀_ne : e₀v ≠ 0 := by
    intro h0
    apply hbodyP.2
    rw [realize_vfZeroT']
    exact congrArg Subtype.val h0
  have hφP : Holds ϖ₀ φ (Sum.elim ![θ₀v.val, e₀v.val] Fin.elim0) := by
    have h1 : (φ.relabel splitRootVar).Realize (M := Pointed P ϖ₀) (Sum.elim ![θ₀v.val] s₀) :=
      hbodyP.1
    rwa [Formula.realize_relabel, elim_splitRootVar] at h1
  -- Step 2: find `k : ℕ` in `P` with `v(e₀v * ϖ₀v ^ k) ≤ 1`.
  let f₀ : DiamondIntegral.Section5.PuiseuxSeries ℂ :=
    DiamondIntegral.Section5.PuiseuxOriginal.taggedFieldEquiv e₀v
  have hf₀_ne : f₀ ≠ 0 := fun h => he₀_ne
    (DiamondIntegral.Section5.PuiseuxOriginal.taggedFieldEquiv.injective (h.trans (map_zero _).symm))
  have hf₀_hahn_ne : (f₀ : HahnSeries ℚ ℂ) ≠ 0 := fun h => hf₀_ne (Subtype.ext h)
  let r : ℚ := (f₀ : HahnSeries ℚ ℂ).order
  let k : ℕ := (-⌊r⌋).toNat
  have hk_ge : (0 : ℚ) ≤ r + (k : ℚ) := by
    have h1 : -⌊r⌋ ≤ (k : ℤ) := Int.self_le_toNat (-⌊r⌋)
    have h2 : -(⌊r⌋ : ℚ) ≤ (k : ℚ) := by exact_mod_cast h1
    have h3 : (⌊r⌋ : ℚ) ≤ r := Int.floor_le r
    linarith
  have hord_pow : ∀ n : ℕ,
      ((t1 ^ n : DiamondIntegral.Section5.PuiseuxSeries ℂ) : HahnSeries ℚ ℂ).orderTop =
        ((n : ℚ) : WithTop ℚ) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      change (1 : HahnSeries ℚ ℂ).orderTop = ((0 : ℚ) : WithTop ℚ)
      simp
    | succ n ih =>
      rw [pow_succ]
      change (((t1 ^ n : DiamondIntegral.Section5.PuiseuxSeries ℂ) : HahnSeries ℚ ℂ) *
          (t1 : HahnSeries ℚ ℂ)).orderTop = _
      rw [HahnSeries.orderTop_mul, ih]
      have ht1_ord : (t1 : HahnSeries ℚ ℂ).orderTop = ((1 : ℚ) : WithTop ℚ) := by
        change (HahnSeries.single (1 : ℚ) (1 : ℂ)).orderTop = _
        simp [HahnSeries.orderTop_single]
      rw [ht1_ord, ← WithTop.coe_add, Nat.cast_succ]
  have hpv_le : DiamondIntegral.Section5.puiseuxValuation ℂ (f₀ * t1 ^ k) ≤
      DiamondIntegral.Section5.puiseuxValuation ℂ 1 := by
    change (1 : HahnSeries ℚ ℂ).orderTop ≤
      ((f₀ * t1 ^ k : DiamondIntegral.Section5.PuiseuxSeries ℂ) : HahnSeries ℚ ℂ).orderTop
    have hmul : ((f₀ * t1 ^ k : DiamondIntegral.Section5.PuiseuxSeries ℂ) : HahnSeries ℚ ℂ) =
        (f₀ : HahnSeries ℚ ℂ) * ((t1 ^ k : DiamondIntegral.Section5.PuiseuxSeries ℂ) : HahnSeries ℚ ℂ) := rfl
    rw [hmul, HahnSeries.orderTop_mul, hord_pow k,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hf₀_hahn_ne, ← WithTop.coe_add,
      HahnSeries.orderTop_one]
    exact WithTop.coe_le_coe.mpr hk_ge
  have hpredP : VFValued.predV (e₀v * ϖ₀v ^ k) (1 : VFType (M := P)) := by
    refine (DiamondIntegral.Section5.PuiseuxOriginal.taggedFieldEquiv_valuation _ _).mpr ?_
    rw [map_mul, map_pow, map_one]
    simpa only [f₀, ϖ₀v, RingEquiv.apply_symm_apply] using hpv_le
  -- Step 3: transfer `∃ y ∈ VF, φ(ϑ, y) ∧ iLe (iRv 1) (iRv (y * ϖ^k))` back to `(M, ϖ, θ)`.
  let cond : LRVpt.Formula (Fin 1 ⊕ (Fin 1 ⊕ Fin 0)) :=
    PtTerm.le (PtTerm.rv vfOneT') (PtTerm.rv (vfMulT' varY (vfPowT' tPt k)))
  let ψ_bd : LRVpt.Formula (Fin 1) := exT (φ.relabel splitRootVar ⊓ cond)
  have hcond_real {K : Type} [LRV.Structure K] [K ⊨ Axioms.ACVF] (p r : K)
      (pv : VFType (M := K)) (hpv : pv.val = p) (s : Fin 1 ⊕ Fin 0 → K)
      (yv : VFType (M := K)) (hyv : yv.val = s (Sum.inl 0)) :
      Holds p cond (Sum.elim ![r] s) ↔ VFValued.predV (yv * pv ^ k) (1 : VFType (M := K)) := by
    change Formula.Realize (M := Pointed K p) cond (Sum.elim ![r] s) ↔ _
    unfold cond
    rw [SchwartzAux.realize_ptLe']
    have hL : ((PtTerm.rv vfOneT' : LRVpt.Term _).realize (M := Pointed K p) (Sum.elim ![r] s) : K) =
        iRv (1 : VFType (M := K)).val := by
      rw [SchwartzAux.realize_ptRV']
      exact congrArg (iRv (M := K)) (realize_vfOneT' p (Sum.elim ![r] s))
    have hR : ((PtTerm.rv (vfMulT' varY (vfPowT' tPt k)) : LRVpt.Term _).realize
        (M := Pointed K p) (Sum.elim ![r] s) : K) = iRv (yv * pv ^ k).val := by
      rw [SchwartzAux.realize_ptRV']
      exact congrArg (iRv (M := K))
        (realize_vfMulT' p _ _ _ yv (pv ^ k) hyv.symm
          (realize_vfPowT' p _ tPt pv hpv.symm k))
    rw [hL, hR]
    rfl
  have hbdP : Holds ϖ₀ ψ_bd ![θ₀v.val] := by
    rw [holds_exT]
    refine ⟨Sum.elim ![e₀v.val] Fin.elim0,
      ⟨fun i => by rw [Fin.eq_zero i]; exact e₀v.property, fun j => j.elim0⟩, ?_⟩
    rw [Holds, Formula.realize_inf]
    refine ⟨?_, (hcond_real ϖ₀ θ₀v.val ϖ₀v rfl (Sum.elim ![e₀v.val] Fin.elim0) e₀v rfl).mpr hpredP⟩
    rw [Formula.realize_relabel, elim_splitRootVar]
    exact hφP
  have hbdM : Holds ϖ ψ_bd ![θ] :=
    (holds_iff_of_root D.P D.irrQ hU hUP hθvf hθ₀vf ψ_bd).mpr hbdP
  rw [holds_exT] at hbdM
  obtain ⟨sM, hsM, hbodyM⟩ := hbdM
  rw [Holds, Formula.realize_inf] at hbodyM
  have hφM : Holds ϖ φ (Sum.elim ![θ, sM (Sum.inl 0)] Fin.elim0) := by
    have h1 : (φ.relabel splitRootVar).Realize (M := Pointed M ϖ) (Sum.elim ![θ] sM) := hbodyM.1
    rwa [Formula.realize_relabel, elim_splitRootVar] at h1
  have hy_eq : sM (Sum.inl 0) = e.val := (hφe _ (hsM.1 0)).mp hφM
  have hpredM : VFValued.predV (e * SchwartzAux.ptVF ϖ hU ^ k) (1 : VF M) :=
    (hcond_real ϖ θ (SchwartzAux.ptVF ϖ hU) rfl sM e hy_eq.symm).mp hbodyM.2
  have hv_le : Valued.v (e * SchwartzAux.ptVF ϖ hU ^ k) ≤ (1 : ModelValueGroup M) := by
    have h := (modelValued_compatible (M := M) (e * SchwartzAux.ptVF ϖ hU ^ k) 1).mp hpredM
    rwa [map_one] at h
  refine ⟨k, ?_⟩
  rw [map_mul, map_pow] at hv_le
  rw [map_zpow₀, zpow_neg, zpow_natCast]
  have hϖne : (Valued.v (SchwartzAux.ptVF ϖ hU) ^ k : ModelValueGroup M) ≠ 0 :=
    pow_ne_zero k ((Valued.v.ne_zero_iff).mpr (SchwartzAux.ptVF_ne_zero ϖ hU))
  calc Valued.v e
      = Valued.v e * (Valued.v (SchwartzAux.ptVF ϖ hU) ^ k *
          (Valued.v (SchwartzAux.ptVF ϖ hU) ^ k)⁻¹) := by
          rw [mul_inv_cancel₀ hϖne, mul_one]
    _ = (Valued.v e * Valued.v (SchwartzAux.ptVF ϖ hU) ^ k) *
          (Valued.v (SchwartzAux.ptVF ϖ hU) ^ k)⁻¹ := by
          rw [mul_assoc]
    _ ≤ 1 * (Valued.v (SchwartzAux.ptVF ϖ hU) ^ k)⁻¹ := mul_le_mul_left hv_le _
    _ = (Valued.v (SchwartzAux.ptVF ϖ hU) ^ k)⁻¹ := one_mul _

include hU hS in
/-- If a representative `R` over `𝕊_{E,ϖ}` has value `0` on the quantifier-free set
`{a | β(θ, a)}`, then `repLocalE R T a = 0` on `{a | β(ϑ_T, a)}` for `p_T > N` (with one bound `N`
independent of the roots `ϑ_T` and of `a`). -/
theorem bridge_rep_E {p : ℕ} (β : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hβ : β.IsQF)
    (R : Bounded.Rep (M := M) (S.base : Set M) p)
    (hrel : ∀ a : Fin p → VF M, Holds ϖ β (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a)) →
      R.value hc (ModelValueGroup M) a = 0) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ a : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt β (Fin.append ![T.theta] a) Fin.elim0 →
        repLocalE hc ϖ θ hθ.iVF S hS R T a = 0 := by
  let F : Fin (R.pos.length + R.neg.length) → Bounded.HomRep (M := M) (S.base : Set M) p :=
    Fin.addCases (motive := fun _ => Bounded.HomRep (M := M) (S.base : Set M) p)
      (fun j => R.pos[↑j]) (fun j => R.neg[↑j])
  let ε : Fin (R.pos.length + R.neg.length) → ℤ :=
    Fin.addCases (motive := fun _ => ℤ) (fun _ => 1) (fun _ => -1)
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i =>
    Fin.addCases (motive := fun j => ε j = 1 ∨ ε j = -1)
      (fun _ => Or.inl (by simp [ε])) (fun _ => Or.inr (by simp [ε])) i
  have hlist_get {B : Type} [AddCommMonoid B] (l : List (Bounded.HomRep (M := M) (S.base : Set M) p))
      (v : Bounded.HomRep (M := M) (S.base : Set M) p → B) :
      (∑ i : Fin l.length, v l[↑i]) = (l.map v).sum := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map l v)
  have hsum {B : Type} [Ring B] (v : Bounded.HomRep (M := M) (S.base : Set M) p → B) :
      (∑ i : Fin (R.pos.length + R.neg.length), (ε i : B) * v (F i)) =
        (R.pos.map v).sum - (R.neg.map v).sum := by
    rw [Fin.sum_univ_add]
    have hL (j : Fin R.pos.length) :
        (ε (Fin.castAdd R.neg.length j) : B) * v (F (Fin.castAdd R.neg.length j)) = v R.pos[↑j] := by
      simp [ε, F]
    have hR (j : Fin R.neg.length) :
        (ε (Fin.natAdd R.pos.length j) : B) * v (F (Fin.natAdd R.pos.length j)) = -v R.neg[↑j] := by
      simp [ε, F]
    simp_rw [hL, hR, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    rw [hlist_get R.pos v, hlist_get R.neg v]
  obtain ⟨N, hN⟩ := bridge_fixed_E hc D ϖ θ hU hθ S hS β hβ (fun i => (F i).1) ε hε
    (fun i => (F i).2) (fun i => codeOfE hc ϖ θ hθ.iVF S hS (F i).2)
    (fun i => (codeOfE_spec hc ϖ θ hθ.iVF S hS (F i).2).1)
    (fun i => (codeOfE_spec hc ϖ θ hθ.iVF S hS (F i).2).2) (fun a ha => by
      exact (hsum (fun X => Bounded.valueAt hc (ModelValueGroup M) X.2 a)).trans (hrel a ha))
  refine ⟨N, fun T hT a ha => ?_⟩
  have h0 := (hN T hT a ha).2
  simp only [mul_assoc] at h0
  change (∑ i, (ε i : ℝ) * homLocalE hc ϖ θ hθ.iVF S hS (F i) T a) = 0 at h0
  exact (hsum (fun X => homLocalE hc ϖ θ hθ.iVF S hS X T a)).symm.trans h0

include hU hS in
/-- Every representative `R` on `VF^{N_dim}` over `𝕊_{E,ϖ}` vanishes outside a uniform open
polydisc of radius `m * eL T.toPointedLocalField` (with one `m : ℤ` and one `N : ℕ` independent of
the choice of root `ϑ_T`). -/
theorem support_radius_spec_E {N_dim : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) N_dim) :
    ∃ m : ℤ, ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ a : Fin N_dim → T.toPointedLocalField.carrier,
        (∃ j : Fin N_dim, ¬ (((m * eL T.toPointedLocalField : ℤ) : WithTop ℤ) <
            ord T.toPointedLocalField.carrier (a j))) →
        repLocalE hc ϖ θ hθ.iVF S hS R T a = 0 := by
  let Sf := fourierSetting hc S
  obtain ⟨e, he0, heS, he⟩ := FourierSection4.Bdd.exists_support_radius (S := Sf) (Quotient.mk _ R)
  obtain ⟨k, hk⟩ := exists_zpow_bound_of_mem_rootBase hc D ϖ θ hU hθ S hS e he0 heS
  let m : ℤ := -(k : ℤ)
  let shift : Fin N_dim ⊕ Fin 0 → Fin (1 + N_dim) ⊕ Fin 0 := Sum.map (Fin.natAdd 1) id
  let β : LRVpt.Formula (Fin (1 + N_dim) ⊕ Fin 0) :=
    ∼((SchwartzAux.openPolyFormula N_dim m).relabel shift)
  have hβ : β.IsQF := ((SchwartzAux.openPolyFormula_isQF N_dim m).relabel (Sum.inl ∘ shift)).not
  have hcomp_M (a : Fin N_dim → VF M) :
      vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a) ∘ shift = vfAssign a := by
    funext u
    rcases u with i | j
    · simp [shift, vfAssign, Fin.append_right]
    · exact j.elim0
  have hcomp_L (T : RootedLocalField D.P) (a : Fin N_dim → T.toPointedLocalField.carrier) :
      T.toPointedLocalField.assign (Fin.append ![T.theta] a) Fin.elim0 ∘ shift =
        T.toPointedLocalField.assign a Fin.elim0 := by
    funext u
    rcases u with i | j
    · change (Sum.inl (Fin.append ![T.theta] a (Fin.natAdd 1 i)) : T.toPointedLocalField.K) =
        Sum.inl (a i)
      rw [Fin.append_right]
    · exact j.elim0
  obtain ⟨N, hN⟩ := bridge_rep_E hc D ϖ θ hU hθ S hS β hβ R (fun a ha => by
    have hnot : ¬ Holds ϖ (SchwartzAux.openPolyFormula N_dim m) (vfAssign a) := by
      intro hpoly
      apply Formula.realize_not.mp ha
      rw [Formula.realize_relabel, hcomp_M a]
      exact hpoly
    rw [SchwartzAux.holds_openPolyFormula_model_v ϖ hU m a] at hnot
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    exact he a ⟨j, hk.trans hj⟩)
  refine ⟨m, N, fun T hT a ha => hN T hT a ?_⟩
  change ¬ (Formula.relabel shift (SchwartzAux.openPolyFormula N_dim m)).Realize
    (M := Pointed T.toPointedLocalField.K T.toPointedLocalField.pt) _
  rw [Formula.realize_relabel, hcomp_L T a]
  change ¬ T.toPointedLocalField.HoldsAt (SchwartzAux.openPolyFormula N_dim m) a Fin.elim0
  rw [SchwartzAux.holdsAt_openPolyFormula_local]
  intro hall
  obtain ⟨j, hj⟩ := ha
  exact hj (hall j)

include hU hS in
/-- For `p_T > N` (uniformly in the choice of root `ϑ_T` and in `a`), the slice
`y ↦ repLocalE R T (Fin.append a y)` of a representative on `VF^{n₁ + n₂}` over `𝕊_{E,ϖ}` is
integrable with respect to `dxMeasure T.carrier n₂`. -/
theorem integrable_repLocal_slice_E {n₁ n₂ : ℕ}
    (R : Bounded.Rep (M := M) (S.base : Set M) (n₁ + n₂)) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ a : Fin n₁ → T.toPointedLocalField.carrier,
        Integrable (fun y : Fin n₂ → T.toPointedLocalField.carrier =>
          repLocalE hc ϖ θ hθ.iVF S hS R T (Fin.append a y))
          (dxMeasure T.toPointedLocalField.carrier n₂) := by
  have hhom (X : Bounded.HomRep (M := M) (S.base : Set M) (n₁ + n₂)) :
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ a : Fin n₁ → T.toPointedLocalField.carrier,
          Integrable (fun y : Fin n₂ → T.toPointedLocalField.carrier =>
            homLocalE hc ϖ θ hθ.iVF S hS X T (Fin.append a y))
            (dxMeasure T.toPointedLocalField.carrier n₂) := by
    let cX := codeOfE hc ϖ θ hθ.iVF S hS X.2
    have hcX := codeOfE_spec hc ϖ θ hθ.iVF S hS X.2
    let Xp : DiamondCategory.VFObject (S.base : Set M) (n₁ + (n₂ + X.1)) :=
      Bounded.permObj (finCongr (Nat.add_assoc n₁ n₂ X.1)) X.2
    let cXp := reindexParamCode (Nat.add_assoc n₁ n₂ X.1) cX
    have hcXp_qf : cXp.IsQF := reindexParamCode_isQF _ cX hcX.1
    have hcXp_real : cXp.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ] Fin.elim0)
        (Corollary727.forgetMVF S.toGammaGroundContext hc Xp) := by
      rw [← vfAssign_one ⟨θ, hθ.iVF⟩]
      exact reindexParamCode_realizes_pint X.2 cX ![⟨θ, hθ.iVF⟩]
        (by rw [vfAssign_one]; exact hcX.2)
    obtain ⟨N₁, hN₁⟩ := fibre_volL_finite_E hc D ϖ θ hU hθ S hS X.2 cX hcX.1 hcX.2
    obtain ⟨N₂, hN₂⟩ := fibre_volL_finite_E hc D ϖ θ hU hθ S hS Xp cXp hcXp_qf hcXp_real
    refine ⟨max N₁ N₂, fun T hT a => ?_⟩
    exact (integral_paramFibre_pint cX hcX.1 T.toPointedLocalField ![T.theta] a
      (fun y => hN₁ T ((le_max_left _ _).trans_lt hT) (Fin.append a y))
      (hN₂ T ((le_max_right _ _).trans_lt hT) a)).1
  have hlist (l : List (Bounded.HomRep (M := M) (S.base : Set M) (n₁ + n₂))) :
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ a : Fin n₁ → T.toPointedLocalField.carrier,
          Integrable (fun y : Fin n₂ → T.toPointedLocalField.carrier =>
            (l.map fun X => homLocalE hc ϖ θ hθ.iVF S hS X T (Fin.append a y)).sum)
            (dxMeasure T.toPointedLocalField.carrier n₂) := by
    induction l with
    | nil => exact ⟨0, fun _ _ _ => by simp⟩
    | cons X l ih =>
      obtain ⟨N₁, hN₁⟩ := hhom X
      obtain ⟨N₂, hN₂⟩ := ih
      refine ⟨max N₁ N₂, fun T hT a => ?_⟩
      simp only [List.map_cons, List.sum_cons]
      exact (hN₁ T ((le_max_left _ _).trans_lt hT) a).add
        (hN₂ T ((le_max_right _ _).trans_lt hT) a)
  obtain ⟨N₁, hN₁⟩ := hlist R.pos
  obtain ⟨N₂, hN₂⟩ := hlist R.neg
  refine ⟨max N₁ N₂, fun T hT a => ?_⟩
  exact (hN₁ T ((le_max_left _ _).trans_lt hT) a).sub (hN₂ T ((le_max_right _ _).trans_lt hT) a)

end SupportRadiusE

/-! ### Packing representatives over `𝕊_{E,ϖ}` into `KCCFamily 1 n` -/

section RepToKCC

/-- Reinterpret a `KRCFamily p (1 + n)` as a `KCCFamily p n`. -/
def krcToKCC {p n : ℕ} (H : KRCFamily p (1 + n)) : KCCFamily p n where
  r := H.r
  k := H.k
  ε := H.ε
  hε := H.hε
  code := H.code
  qf := H.qf

theorem krcToKCC_slice {p n : ℕ} (H : KRCFamily p (1 + n)) (L : PointedLocalField)
    (c : Fin p → L.carrier) (a : Fin n → L.carrier) (d : L.carrier) :
    (krcToKCC H).slice L c a d = H.loc L c (Fin.append ![d] a) := rfl

theorem krcToKCC_loc {p n : ℕ} (H : KRCFamily p (1 + n)) (L : PointedLocalField)
    (ψ : AddChar L.carrier ℂ) (c : Fin p → L.carrier) (a : Fin n → L.carrier) :
    (krcToKCC H).loc L ψ c a = spPsi (fun d => H.loc L c (Fin.append ![d] a)) ψ := rfl

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  (ϖ θ : M) (hθ : iVF θ) (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

/-- Pack a representative `R` on `VF^{1 + n}` over `𝕊_{E,ϖ}` into a `KCCFamily 1 n` whose single
`VF` parameter is the root `ϑ`, using `codeOfE`. -/
def repToKCCFamily {n : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) : KCCFamily 1 n :=
  krcToKCC (repToKRCFamily hc ϖ θ hθ S hS R)

theorem repToKCCFamily_slice {P : Polynomial ℤ} {n : ℕ}
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (T : RootedLocalField P)
    (a : Fin n → T.toPointedLocalField.carrier) (d : T.toPointedLocalField.carrier) :
    (repToKCCFamily hc ϖ θ hθ S hS R).slice T.toPointedLocalField ![T.theta] a d =
      repLocalE hc ϖ θ hθ S hS R T (Fin.append ![d] a) :=
  repToKRCFamily_loc hc ϖ θ hθ S hS R T (Fin.append ![d] a)

theorem repToKCCFamily_loc {P : Polynomial ℤ} {n : ℕ}
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (T : RootedLocalField P)
    (ψ : AddChar T.toPointedLocalField.carrier ℂ) (a : Fin n → T.toPointedLocalField.carrier) :
    (repToKCCFamily hc ϖ θ hθ S hS R).loc T.toPointedLocalField ψ ![T.theta] a =
      spPsi (fun d => repLocalE hc ϖ θ hθ S hS R T (Fin.append ![d] a)) ψ := by
  rw [repToKCCFamily, krcToKCC_loc]
  exact congrArg (fun g => spPsi g ψ) (funext fun d =>
    repToKRCFamily_loc hc ϖ θ hθ S hS R T (Fin.append ![d] a))

theorem repToKCCFamily_zero_slice {P : Polynomial ℤ}
    (R : Bounded.Rep (M := M) (S.base : Set M) 1) (T : RootedLocalField P)
    (d : T.toPointedLocalField.carrier) :
    (repToKCCFamily hc ϖ θ hθ S hS (n := 0) R).slice T.toPointedLocalField ![T.theta] Fin.elim0 d =
      repLocalE hc ϖ θ hθ S hS R T ![d] := by
  rw [repToKCCFamily_slice hc ϖ θ hθ S hS (n := 0) R T Fin.elim0 d, append_one_zero]

theorem repToKCCFamily_zero_loc {P : Polynomial ℤ}
    (R : Bounded.Rep (M := M) (S.base : Set M) 1) (T : RootedLocalField P)
    (ψ : AddChar T.toPointedLocalField.carrier ℂ) :
    (repToKCCFamily hc ϖ θ hθ S hS (n := 0) R).loc T.toPointedLocalField ψ ![T.theta] Fin.elim0 =
      spPsi (fun d => repLocalE hc ϖ θ hθ S hS R T ![d]) ψ := by
  rw [repToKCCFamily_loc hc ϖ θ hθ S hS (n := 0) R T ψ Fin.elim0]
  exact congrArg (fun g => spPsi g ψ) (funext fun d => by rw [append_one_zero])

theorem repToKCCFamily_representsAt {n : ℕ}
    (F : IRep (fourierSetting hc S) n) (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hR : Quotient.mk _ R = F.1) :
    (repToKCCFamily hc ϖ θ hθ S hS R).RepresentsAt hc ϖ ![⟨θ, hθ⟩]
      (fourierSetting hc S) (Submodule.Quotient.mk F) := by
  obtain ⟨X, hXrep, hXreal⟩ := repToKRCFamily_representsAt hc ϖ θ hθ S hS R
  exact ⟨X, F, rfl, hR.symm.trans hXrep.symm, hXreal⟩

end RepToKCC

/-! ### Extra transport lemmas and root conjugation for `IFn`, `FnOmega`, `KRC`, elements -/

section ExtraTransportKCC

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

theorem transportIFn_congr {S₁ S₂ : Setting M} (τ τ' : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M))
    (hS' : τ' '' (S₁.C.base : Set M) = (S₂.C.base : Set M))
    (h : ∀ s ∈ (S₁.C.base : Set M), τ s = τ' s) {n : ℕ} (f : IFn S₁ n) :
    transportIFn τ hS f = transportIFn τ' hS' f := by
  induction f using Submodule.Quotient.induction_on with | _ F =>
    rw [transportIFn_mk, transportIFn_mk]
    apply congrArg (Submodule.Quotient.mk (p := irepO S₂ n))
    exact Subtype.ext (transportFnRaw_congr S₁.hc τ τ' hS hS' h F.1)

theorem transportIFn_symm {S₁ S₂ : Setting M} (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ} (f : IFn S₁ n) :
    transportIFn τ.symm (image_symm_eq τ hS) (transportIFn τ hS f) = f := by
  induction f using Submodule.Quotient.induction_on with | _ F =>
    rw [transportIFn_mk, transportIFn_mk]
    apply congrArg (Submodule.Quotient.mk (p := irepO S₁ n))
    exact Subtype.ext (transportFnRaw_symm S₁.hc τ hS F.1)

theorem transportKRC_symm (hc : CanonicalStructure.IsCanonical (M := M)) (τ : M ≃[LRV] M)
    {T₁ T₂ : Set M} (hT : τ '' T₁ = T₂) (x : KRC hc T₁) :
    transportKRC hc τ.symm (image_symm_eq τ hT) (transportKRC hc τ hT x) = x :=
  (transportKRCEquiv hc τ hT).symm_apply_apply x

end ExtraTransportKCC

section RootConjKCC

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

/-! #### Conjugated `IFn` families over `𝕊_ϖ⟨c⟩` -/

/-- Conjugated `IFn` family over `𝕊_ϖ⟨c⟩` associated to a family over `𝕊_{E,ϖ}⟨b⟩`. -/
def rootConjIFn {p n : ℕ}
    (f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n)
    (c : Fin (1 + p) → VF M) : IFn (settingAt hc (pointedBaseOf hc ϖ hU S) c) n :=
  if hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c) then
    transportIFn (rootConjAut D ϖ θ hU hθ S c hcRoot)
      (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
      (f (rootConjTail D ϖ θ hU hθ S c hcRoot))
  else 0

theorem rootConjIFn_of_root {p n : ℕ}
    (f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n)
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjIFn hc D ϖ θ hU hθ S hS f c =
      transportIFn (rootConjAut D ϖ θ hU hθ S c hcRoot)
        (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
        (f (rootConjTail D ϖ θ hU hθ S c hcRoot)) :=
  dite_eq_left hcRoot

include hS in
theorem rootConjIFn_representsAt {p n : ℕ} (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0))
    (f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n) (H : KCCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M,
      Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (c : Fin (1 + p) → VF M) (hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c)) :
    H.RepresentsAt hc ϖ c (settingAt hc (pointedBaseOf hc ϖ hU S) c)
      (rootConjIFn hc D ϖ θ hU hθ S hS f c) := by
  obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
  rw [rootConjIFn_of_root hc D ϖ θ hU hθ S hS f c hcRoot]
  have hγ' : Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩]
      (rootConjTail D ϖ θ hU hθ S c hcRoot))) :=
    (rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ
  have hrep := (hH _ hγ').transport hc ϖ (rootConjAut D ϖ θ hU hθ S c hcRoot)
    (rootConjAut_ϖ D ϖ θ hU hθ S c hcRoot) (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
  rwa [rootConj_append D ϖ θ hU hθ S c hcRoot] at hrep

include hS in
theorem rootConjIFn_add {p n : ℕ}
    (f g : (b : Fin p → VF M) → IFn (settingAtE hc S b) n)
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjIFn hc D ϖ θ hU hθ S hS (fun b => f b + g b) c =
      rootConjIFn hc D ϖ θ hU hθ S hS f c + rootConjIFn hc D ϖ θ hU hθ S hS g c := by
  rw [rootConjIFn_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjIFn_of_root hc D ϖ θ hU hθ S hS f c hcRoot,
    rootConjIFn_of_root hc D ϖ θ hU hθ S hS g c hcRoot, map_add]

include hS in
theorem rootConjIFn_mul {p n : ℕ}
    (f g : (b : Fin p → VF M) → IFn (settingAtE hc S b) n)
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjIFn hc D ϖ θ hU hθ S hS
        (fun b => FourierSection4.Bdd.mulIFn (settingAtE hc S b) n (f b) (g b)) c =
      FourierSection4.Bdd.mulIFn (settingAt hc (pointedBaseOf hc ϖ hU S) c) n
        (rootConjIFn hc D ϖ θ hU hθ S hS f c) (rootConjIFn hc D ϖ θ hU hθ S hS g c) := by
  rw [rootConjIFn_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjIFn_of_root hc D ϖ θ hU hθ S hS f c hcRoot,
    rootConjIFn_of_root hc D ϖ θ hU hθ S hS g c hcRoot]
  exact transportIFn_mulIFn _ _ _ _

include hS in
theorem rootConjIFn_ifnAKCC {p n : ℕ} (α : LRVpt.Formula (Fin ((1 + p) + n) ⊕ Fin 0))
    (f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n)
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c))
    (hf : f (rootConjTail D ϖ θ hU hθ S c hcRoot) ∈
      ifnAKCC (settingAtE hc S (rootConjTail D ϖ θ hU hθ S c hcRoot)) n
        {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append
          (Fin.append ![⟨θ, hθ.iVF⟩] (rootConjTail D ϖ θ hU hθ S c hcRoot)) a))}) :
    rootConjIFn hc D ϖ θ hU hθ S hS f c ∈
      ifnAKCC (settingAt hc (pointedBaseOf hc ϖ hU S) c) n
        {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append c a))} := by
  rw [rootConjIFn_of_root hc D ϖ θ hU hθ S hS f c hcRoot]
  let τ := rootConjAut D ϖ θ hU hθ S c hcRoot
  let b' := rootConjTail D ϖ θ hU hθ S c hcRoot
  have hImg : (fun x : Fin n → VF M => fun i => autVF τ (x i)) ''
      {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b') a))} =
      {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append c a))} := by
    ext a'
    let a : Fin n → VF M := fun i => autVF τ.symm (a' i)
    have ha' : (fun i => autVF τ (a i)) = a' := funext fun i => autVF'_symm_apply τ (a' i)
    have hcomp : τ ∘ vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b') a) =
        vfAssign (Fin.append c a') := by
      funext u
      rcases u with k | j
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
        · simp only [Function.comp_apply, vfAssign, Sum.elim_inl, Fin.append_left]
          exact congrArg Subtype.val (congrFun (rootConj_append D ϖ θ hU hθ S c hcRoot) i)
        · simp only [Function.comp_apply, vfAssign, Sum.elim_inl, Fin.append_right]
          exact congrArg Subtype.val (congrFun ha' i)
      · exact j.elim0
    have hiff : Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b') a)) ↔
        Holds ϖ α (vfAssign (Fin.append c a')) := by
      have h := holds_equiv τ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b') a)) (ϖ := ϖ)
      rw [rootConjAut_ϖ D ϖ θ hU hθ S c hcRoot, hcomp] at h
      exact h.symm
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxa : x = a := funext fun i => (autVF'_apply_symm τ (x i)).symm
      exact hiff.mp (hxa ▸ hx)
    · intro h
      exact ⟨a, hiff.mpr h, ha'⟩
  rw [← hImg]
  exact transportIFn_ifnAKCC τ (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot) hf

include hS in
theorem transportBack_rootConjIFn_at_θ {p n : ℕ}
    (f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n) (b : Fin p → VF M) :
    let c := Fin.append ![⟨θ, hθ.iVF⟩] b
    let hEq : (FirstOrder.Language.Equiv.refl LRV M) ''
        ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) =
        ((settingAtE hc S b).C.base : Set M) := by
      rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
    transportIFn (FirstOrder.Language.Equiv.refl LRV M) hEq
      (rootConjIFn hc D ϖ θ hU hθ S hS f c) = f b := by
  intro c hEq
  have hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c) :=
    holds_rootFormula_append hθ b
  rw [rootConjIFn_of_root hc D ϖ θ hU hθ S hS f c hcRoot]
  have h0 : (c (0 : Fin (1 + p))).val = θ := by
    have : (0 : Fin (1 + p)) = Fin.castAdd p (0 : Fin 1) := rfl
    rw [this]; simp [c]
  have hrefl : rootConjAut D ϖ θ hU hθ S c hcRoot = FirstOrder.Language.Equiv.refl LRV M :=
    rootConjAut_eq_refl D ϖ θ hU hθ S c hcRoot h0
  have htail : rootConjTail D ϖ θ hU hθ S c hcRoot = b :=
    rootConjTail_at_θ D ϖ θ hU hθ S b hcRoot
  have hcongr : transportIFn (rootConjAut D ϖ θ hU hθ S c hcRoot)
      (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
      (f (rootConjTail D ϖ θ hU hθ S c hcRoot)) =
      transportIFn (FirstOrder.Language.Equiv.refl LRV M)
        (by rw [image_equiv_refl]; exact settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b)
        (f b) := by
    have h1 := transportIFn_congr (rootConjAut D ϖ θ hU hθ S c hcRoot)
      (FirstOrder.Language.Equiv.refl LRV M)
      (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
      (by rw [← hrefl]; exact rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
      (fun s _ => by rw [hrefl]) (f (rootConjTail D ϖ θ hU hθ S c hcRoot))
    rw [h1]
    generalize_proofs hbase
    revert hbase
    rw [htail]
    intro hbase
    rfl
  rw [hcongr]
  exact transportIFn_symm (FirstOrder.Language.Equiv.refl LRV M)
    (by rw [image_equiv_refl]; exact settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b) (f b)

/-! #### Conjugated `FnOmega`, `KRC`, and element families over `𝕊_ϖ⟨c⟩` -/

/-- Conjugated `FnOmega` family over `𝕊_ϖ⟨c⟩` associated to a family over `𝕊_{E,ϖ}⟨b⟩`. -/
def rootConjFnOmega {p : ℕ}
    (Φ : (b : Fin p → VF M) → FnOmega (settingAtE hc S b))
    (c : Fin (1 + p) → VF M) : FnOmega (settingAt hc (pointedBaseOf hc ϖ hU S) c) :=
  if hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c) then
    transportFn (rootConjAut D ϖ θ hU hθ S c hcRoot)
      (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
      (Φ (rootConjTail D ϖ θ hU hθ S c hcRoot))
  else 0

theorem rootConjFnOmega_of_root {p : ℕ}
    (Φ : (b : Fin p → VF M) → FnOmega (settingAtE hc S b))
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjFnOmega hc D ϖ θ hU hθ S hS Φ c =
      transportFn (rootConjAut D ϖ θ hU hθ S c hcRoot)
        (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
        (Φ (rootConjTail D ϖ θ hU hθ S c hcRoot)) :=
  dite_eq_left hcRoot

theorem rootConjFnOmega_val {p : ℕ}
    (Φ : (b : Fin p → VF M) → FnOmega (settingAtE hc S b))
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    (rootConjFnOmega hc D ϖ θ hU hθ S hS Φ c).1 =
      rootConjFun hc D ϖ θ hU hθ S hS (fun b => (Φ b).1) c := by
  rw [rootConjFnOmega_of_root hc D ϖ θ hU hθ S hS Φ c hcRoot,
    rootConjFun_of_root hc D ϖ θ hU hθ S hS (fun b => (Φ b).1) c hcRoot]
  rfl

include hS in
theorem rootConjFnOmega_mul {p : ℕ}
    (Φ Ψ : (b : Fin p → VF M) → FnOmega (settingAtE hc S b))
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjFnOmega hc D ϖ θ hU hθ S hS (fun b => Φ b * Ψ b) c =
      rootConjFnOmega hc D ϖ θ hU hθ S hS Φ c * rootConjFnOmega hc D ϖ θ hU hθ S hS Ψ c := by
  rw [rootConjFnOmega_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjFnOmega_of_root hc D ϖ θ hU hθ S hS Φ c hcRoot,
    rootConjFnOmega_of_root hc D ϖ θ hU hθ S hS Ψ c hcRoot, map_mul]

/-- Conjugated `KRC` family over `𝕊_ϖ⟨c⟩` associated to a family over `𝕊_{E,ϖ}⟨b⟩`. -/
def rootConjKRC {p : ℕ}
    (x : (b : Fin p → VF M) → KR (settingAtE hc S b))
    (c : Fin (1 + p) → VF M) : KR (settingAt hc (pointedBaseOf hc ϖ hU S) c) :=
  if hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c) then
    transportKRC hc (rootConjAut D ϖ θ hU hθ S c hcRoot)
      (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
      (x (rootConjTail D ϖ θ hU hθ S c hcRoot))
  else 0

theorem rootConjKRC_of_root {p : ℕ}
    (x : (b : Fin p → VF M) → KR (settingAtE hc S b))
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjKRC hc D ϖ θ hU hθ S hS x c =
      transportKRC hc (rootConjAut D ϖ θ hU hθ S c hcRoot)
        (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
        (x (rootConjTail D ϖ θ hU hθ S c hcRoot)) :=
  dite_eq_left hcRoot

include hS in
theorem transportBack_rootConjKRC_at_θ {p : ℕ}
    (x : (b : Fin p → VF M) → KR (settingAtE hc S b)) (b : Fin p → VF M) :
    let c := Fin.append ![⟨θ, hθ.iVF⟩] b
    let hEq : (FirstOrder.Language.Equiv.refl LRV M) ''
        ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) =
        ((settingAtE hc S b).C.base : Set M) := by
      rw [image_equiv_refl, ← settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b]
    transportKRC hc (FirstOrder.Language.Equiv.refl LRV M) hEq
      (rootConjKRC hc D ϖ θ hU hθ S hS x c) = x b := by
  intro c hEq
  have hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c) :=
    holds_rootFormula_append hθ b
  rw [rootConjKRC_of_root hc D ϖ θ hU hθ S hS x c hcRoot]
  have h0 : (c (0 : Fin (1 + p))).val = θ := by
    have : (0 : Fin (1 + p)) = Fin.castAdd p (0 : Fin 1) := rfl
    rw [this]; simp [c]
  have hrefl : rootConjAut D ϖ θ hU hθ S c hcRoot = FirstOrder.Language.Equiv.refl LRV M :=
    rootConjAut_eq_refl D ϖ θ hU hθ S c hcRoot h0
  have htail : rootConjTail D ϖ θ hU hθ S c hcRoot = b :=
    rootConjTail_at_θ D ϖ θ hU hθ S b hcRoot
  have hcongr : transportKRC hc (rootConjAut D ϖ θ hU hθ S c hcRoot)
      (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
      (x (rootConjTail D ϖ θ hU hθ S c hcRoot)) =
      transportKRC hc (FirstOrder.Language.Equiv.refl LRV M)
        (by rw [image_equiv_refl]; exact settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b)
        (x b) := by
    have h1 := congrArg (fun e => e (x (rootConjTail D ϖ θ hU hθ S c hcRoot)))
      (Section4.transportKRC_congr hc (rootConjAut D ϖ θ hU hθ S c hcRoot)
        (FirstOrder.Language.Equiv.refl LRV M)
        (rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
        (by rw [← hrefl]; exact rootConjBase hc D ϖ θ hU hθ S hS c hcRoot)
        (fun s _ => by rw [hrefl]))
    rw [h1]
    generalize_proofs hbase
    revert hbase
    rw [htail]
    intro hbase
    rfl
  rw [hcongr]
  exact transportKRC_symm hc (FirstOrder.Language.Equiv.refl LRV M)
    (by rw [image_equiv_refl]; exact settingAtE_base_eq_settingAt hc D ϖ θ hU hθ S hS b) (x b)

/-- Conjugated element family over `𝕊_ϖ⟨c⟩` associated to a family of elements of `VF(𝕊_{E,ϖ}⟨b⟩)`. -/
def rootConjElem {p : ℕ} (a : (b : Fin p → VF M) → VF M) (c : Fin (1 + p) → VF M) : VF M :=
  if hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c) then
    autVF (rootConjAut D ϖ θ hU hθ S c hcRoot) (a (rootConjTail D ϖ θ hU hθ S c hcRoot))
  else 0

theorem rootConjElem_of_root {p : ℕ} (a : (b : Fin p → VF M) → VF M)
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjElem D ϖ θ hU hθ S a c =
      autVF (rootConjAut D ϖ θ hU hθ S c hcRoot) (a (rootConjTail D ϖ θ hU hθ S c hcRoot)) :=
  dite_eq_left hcRoot

include hS in
theorem rootConjElem_mem {p : ℕ} (a : (b : Fin p → VF M) → VF M)
    (ha : ∀ b, (a b).val ∈ ((settingAtE hc S b).C.base : Set M))
    (c : Fin (1 + p) → VF M) :
    (rootConjElem D ϖ θ hU hθ S a c).val ∈
      ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) := by
  unfold rootConjElem
  split_ifs with hcRoot
  · exact rootConjBase hc D ϖ θ hU hθ S hS c hcRoot ▸ Set.mem_image_of_mem _ (ha _)
  · exact (settingAt hc (pointedBaseOf hc ϖ hU S) c).zero_mem_base

theorem rootConjElem_graph {p : ℕ} (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0))
    (a : (b : Fin p → VF M) → VF M)
    (ν : LRVpt.Formula (Fin ((1 + p) + 1) ⊕ Fin 0))
    (hν : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      ∀ z : VF M, Holds ϖ ν (vfAssign (Fin.snoc (Fin.append ![⟨θ, hθ.iVF⟩] b) z)) ↔ z = a b)
    (c : Fin (1 + p) → VF M) (hcG : Holds ϖ (rootGuard D.P γ) (vfAssign c)) (z : VF M) :
    Holds ϖ ν (vfAssign (Fin.snoc c z)) ↔ z = rootConjElem D ϖ θ hU hθ S a c := by
  obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
  have hγ' := (rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ
  rw [rootConj_snoc_holds_iff D ϖ θ hU hθ S ν c hcRoot z,
    hν _ hγ' _, rootConjElem_of_root D ϖ θ hU hθ S a c hcRoot]
  let τ := rootConjAut D ϖ θ hU hθ S c hcRoot
  change autVF' τ.symm z = a _ ↔ z = autVF' τ (a _)
  constructor
  · intro h; rw [← h, autVF'_symm_apply]
  · intro h; rw [h, autVF'_apply_symm]

theorem rootConjElem_at_θ {p : ℕ} (a : (b : Fin p → VF M) → VF M) (b : Fin p → VF M) :
    rootConjElem D ϖ θ hU hθ S a (Fin.append ![⟨θ, hθ.iVF⟩] b) = a b := by
  let c := Fin.append ![⟨θ, hθ.iVF⟩] b
  have hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c) :=
    holds_rootFormula_append hθ b
  have h0 : (c (0 : Fin (1 + p))).val = θ := by
    have : (0 : Fin (1 + p)) = Fin.castAdd p (0 : Fin 1) := rfl
    rw [this]; simp [c]
  rw [rootConjElem_of_root D ϖ θ hU hθ S a c hcRoot,
    rootConjAut_eq_refl D ϖ θ hU hθ S c hcRoot h0,
    rootConjTail_at_θ D ϖ θ hU hθ S b hcRoot]
  rfl

/-! #### Single-root (`p = 0`, `Fin 1`) conjugation helpers -/

/-- Conjugated single `IFn` over `𝕊_ϖ⟨c⟩` (`c : Fin 1 → VF M`) from one over `𝕊_{E,ϖ}`. -/
def rootConjIFn_one {n : ℕ} (f : IFn (fourierSetting hc S) n)
    (c : Fin 1 → VF M) : IFn (settingAt hc (pointedBaseOf hc ϖ hU S) c) n :=
  if hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c) then
    transportIFn (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
      (rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot) f
  else 0

theorem rootConjIFn_one_of_root {n : ℕ} (f : IFn (fourierSetting hc S) n) (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    rootConjIFn_one hc D ϖ θ hU hθ S hS f c =
      transportIFn (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
        (rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot) f :=
  dite_eq_left hcRoot

include hS in
theorem rootConjIFn_one_representsAt {n : ℕ} (f : IFn (fourierSetting hc S) n)
    (H : KCCFamily 1 n)
    (hH : H.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩] (fourierSetting hc S) f)
    (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    H.RepresentsAt hc ϖ c (settingAt hc (pointedBaseOf hc ϖ hU S) c)
      (rootConjIFn_one hc D ϖ θ hU hθ S hS f c) := by
  rw [rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS f c hcRoot]
  have hR := hH.transport hc ϖ (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
    (rootConjAut_ϖ (p := 0) D ϖ θ hU hθ S c hcRoot)
    (rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot)
  have hτc : (fun i : Fin 1 => autVF (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
      ((![⟨θ, hθ.iVF⟩] : Fin 1 → VF M) i)) = c := by
    funext i; rw [Fin.eq_zero i]
    exact Subtype.ext (rootConjAut_θ (p := 0) D ϖ θ hU hθ S c hcRoot)
  rwa [hτc] at hR

include hS in
theorem rootConjIFn_one_add {n : ℕ} (f g : IFn (fourierSetting hc S) n) (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    rootConjIFn_one hc D ϖ θ hU hθ S hS (f + g) c =
      rootConjIFn_one hc D ϖ θ hU hθ S hS f c + rootConjIFn_one hc D ϖ θ hU hθ S hS g c := by
  rw [rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS f c hcRoot,
    rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS g c hcRoot, map_add]

include hS in
theorem rootConjIFn_one_mul {n : ℕ} (f g : IFn (fourierSetting hc S) n) (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    rootConjIFn_one hc D ϖ θ hU hθ S hS
        (FourierSection4.Bdd.mulIFn (fourierSetting hc S) n f g) c =
      FourierSection4.Bdd.mulIFn (settingAt hc (pointedBaseOf hc ϖ hU S) c) n
        (rootConjIFn_one hc D ϖ θ hU hθ S hS f c) (rootConjIFn_one hc D ϖ θ hU hθ S hS g c) := by
  rw [rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS f c hcRoot,
    rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS g c hcRoot]
  exact transportIFn_mulIFn _ _ _ _

include hS in
theorem rootConjIFn_one_ifnAKCC {n : ℕ} (α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0))
    (A : Set (Fin n → VF M))
    (hA : A = {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a))})
    (f : IFn (fourierSetting hc S) n) (hf : f ∈ ifnAKCC (fourierSetting hc S) n A)
    (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    rootConjIFn_one hc D ϖ θ hU hθ S hS f c ∈
      ifnAKCC (settingAt hc (pointedBaseOf hc ϖ hU S) c) n
        {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append c a))} := by
  rw [rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS f c hcRoot]
  let τ := rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot
  have hImg : (fun x : Fin n → VF M => fun i => autVF τ (x i)) '' A =
      {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append c a))} := by
    rw [hA]
    ext a'
    let a : Fin n → VF M := fun i => autVF τ.symm (a' i)
    have ha' : (fun i => autVF τ (a i)) = a' := funext fun i => autVF'_symm_apply τ (a' i)
    have hcomp : τ ∘ vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a) = vfAssign (Fin.append c a') := by
      funext u
      rcases u with k | j
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
        · rw [Fin.eq_zero i]
          simp only [Function.comp_apply, vfAssign, Sum.elim_inl, Fin.append_left]
          exact rootConjAut_θ (p := 0) D ϖ θ hU hθ S c hcRoot
        · simp only [Function.comp_apply, vfAssign, Sum.elim_inl, Fin.append_right]
          exact congrArg Subtype.val (congrFun ha' i)
      · exact j.elim0
    have hiff : Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a)) ↔
        Holds ϖ α (vfAssign (Fin.append c a')) := by
      have h := holds_equiv τ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a)) (ϖ := ϖ)
      rw [rootConjAut_ϖ (p := 0) D ϖ θ hU hθ S c hcRoot, hcomp] at h
      exact h.symm
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxa : x = a := funext fun i => (autVF'_apply_symm τ (x i)).symm
      exact hiff.mp (hxa ▸ hx)
    · intro h
      exact ⟨a, hiff.mpr h, ha'⟩
  rw [← hImg]
  exact transportIFn_ifnAKCC τ (rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot) hf

/-- Conjugated single `FnOmega` over `𝕊_ϖ⟨c⟩` (`c : Fin 1 → VF M`) from one over `𝕊_{E,ϖ}`. -/
def rootConjFnOmega_one (Φ : FnOmega (fourierSetting hc S))
    (c : Fin 1 → VF M) : FnOmega (settingAt hc (pointedBaseOf hc ϖ hU S) c) :=
  if hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c) then
    transportFn (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
      (rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot) Φ
  else 0

theorem rootConjFnOmega_one_of_root (Φ : FnOmega (fourierSetting hc S)) (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    rootConjFnOmega_one hc D ϖ θ hU hθ S hS Φ c =
      transportFn (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
        (rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot) Φ :=
  dite_eq_left hcRoot

theorem rootConjFnOmega_one_val (Φ : FnOmega (fourierSetting hc S)) (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    (rootConjFnOmega_one hc D ϖ θ hU hθ S hS Φ c).1 =
      rootConjFun_one hc D ϖ θ hU hθ S hS Φ.1 c := by
  rw [rootConjFnOmega_one_of_root hc D ϖ θ hU hθ S hS Φ c hcRoot,
    rootConjFun_one_of_root hc D ϖ θ hU hθ S hS Φ.1 c hcRoot]
  rfl

include hS in
theorem rootConjFnOmega_one_mul (Φ Ψ : FnOmega (fourierSetting hc S)) (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    rootConjFnOmega_one hc D ϖ θ hU hθ S hS (Φ * Ψ) c =
      rootConjFnOmega_one hc D ϖ θ hU hθ S hS Φ c *
        rootConjFnOmega_one hc D ϖ θ hU hθ S hS Ψ c := by
  rw [rootConjFnOmega_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjFnOmega_one_of_root hc D ϖ θ hU hθ S hS Φ c hcRoot,
    rootConjFnOmega_one_of_root hc D ϖ θ hU hθ S hS Ψ c hcRoot, map_mul]

/-- Conjugated single `KRC` element over `𝕊_ϖ⟨c⟩` (`c : Fin 1 → VF M`) from one over `𝕊_{E,ϖ}`. -/
def rootConjKRC_one (x : KR (fourierSetting hc S))
    (c : Fin 1 → VF M) : KR (settingAt hc (pointedBaseOf hc ϖ hU S) c) :=
  if hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c) then
    transportKRC hc (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
      (rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot) x
  else 0

theorem rootConjKRC_one_of_root (x : KR (fourierSetting hc S)) (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    rootConjKRC_one hc D ϖ θ hU hθ S hS x c =
      transportKRC hc (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
        (rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot) x :=
  dite_eq_left hcRoot

/-- Conjugated single element of `VF(𝕊_{E,ϖ})` over `𝕊_ϖ⟨c⟩` (`c : Fin 1 → VF M`). -/
def rootConjElem_one (a : VF M) (c : Fin 1 → VF M) : VF M :=
  if hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c) then
    autVF (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot) a
  else 0

theorem rootConjElem_one_of_root (a : VF M) (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    rootConjElem_one D ϖ θ hU hθ S a c =
      autVF (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot) a :=
  dite_eq_left hcRoot

include hS in
theorem rootConjElem_one_mem (a : VF M) (ha : a.val ∈ (S.base : Set M)) (c : Fin 1 → VF M) :
    (rootConjElem_one D ϖ θ hU hθ S a c).val ∈
      ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) := by
  unfold rootConjElem_one
  split_ifs with hcRoot
  · exact rootConjBase_one hc D ϖ θ hU hθ S hS c hcRoot ▸ Set.mem_image_of_mem _ ha
  · exact (settingAt hc (pointedBaseOf hc ϖ hU S) c).zero_mem_base

theorem rootConjElem_one_graph (a : VF M) (ν : LRVpt.Formula (Fin 2 ⊕ Fin 0))
    (hνM : ∀ y : VF M, Holds ϖ ν (Sum.elim ![θ, y.val] Fin.elim0) ↔ y = a)
    (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) (z : VF M) :
    Holds ϖ ν (vfAssign (Fin.snoc c z)) ↔ z = rootConjElem_one D ϖ θ hU hθ S a c := by
  have hsnoc : vfAssign (Fin.snoc c z) =
      Sum.elim ![rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot θ, z.val] Fin.elim0 := by
    rw [rootConjAut_θ (p := 0) D ϖ θ hU hθ S c hcRoot]
    funext u; rcases u with k | k
    · fin_cases k <;> rfl
    · exact k.elim0
  rw [hsnoc, IsSpecOfE.holds_of_aut hνM (rootConjAut (p := 0) D ϖ θ hU hθ S c hcRoot)
    (rootConjAut_ϖ (p := 0) D ϖ θ hU hθ S c hcRoot) z,
    rootConjElem_one_of_root D ϖ θ hU hθ S a c hcRoot]

end RootConjKCC

end SpecializingHK.PaperIII.Section6
