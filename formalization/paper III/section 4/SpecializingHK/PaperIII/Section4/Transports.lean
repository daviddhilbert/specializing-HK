import SpecializingHK.PaperIII.Section4.Exp
import SpecializingHK.PaperI.Section6.Base
import SpecializingHK.PaperI.Section6.Models
import SpecializingHK.PaperIII.Section4.TransportsAux1
import SpecializingHK.PaperIII.Section4.TransportsAux2
import SpecializingHK.PaperIII.Section4.TransportsAux3

/-!
# §4.5: transports (Corollary 4.16)

Let `E = ℚ(ϑ) ⊆ k` be a number field and `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` the base of paper I, §6, for
`ϖ ∈ 𝔪 \ 0` in the ambient model `𝕌 = M`.

* `autVF`, `autRV`, `autGammaTop`, `autGamma`, `autMixed`: the action of an automorphism `τ` of `𝕌`
  on the sorts.
* `IsTransport τ A B`: the object `B` is the image of the object `A` under `τ` (carrier and form).
* `transportKRC`, `transportKCC`: transport of `KRC` and `KCC` along `τ`, ring isomorphisms
  (Corollary 4.16 (2)), which depend only on the restriction of `τ` to the base.
* **Corollary 4.16** (`corollary_4_16_1`, `corollary_4_16_2`, `corollary_4_16_3`): the automorphism
  `τ` with `τ(ϑ) = ϑ`, `τ(ϖ) = α t^m`, its restriction `σ_{α,m}`, the homomorphisms `μ_{α,m}`,
  `μ^exp_{α,m}`, and the constant term of `σ_{α,m}(a)` through the embedding of `VF(𝕊_{E,ϖ})` into
  `E((T))`.

The uniqueness of embeddings of a henselization (Engler–Prestel, Theorem 5.2.2) is an explicit
hypothesis (`HenselizationUniversal`), used in (3), as in the paper; Lemma 6.1 (3) of paper I needs
its own Engler–Prestel input `HenselizationInputFor`.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3
open FourierSection2 FourierSection3 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section4

/-! ### The action of an automorphism on the sorts -/

section Action

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- `τ` on `VF`. -/
def autVF (τ : M ≃[LRV] M) (x : VFType (M := M)) : VFType (M := M) :=
  ⟨τ x.val, TransportsAux.autVF_mem τ x⟩

/-- `τ` on `RV_∞`. -/
def autRV (τ : M ≃[LRV] M) (t : DiamondIntegral.Section2.RVInfinity M) :
    DiamondIntegral.Section2.RVInfinity M :=
  ⟨τ t.val, TransportsAux.autRV_mem τ t⟩

/-- `τ` on `Γ_∞ = RV_∞ / ≡_v`. -/
def autGammaTop (τ : M ≃[LRV] M) :
    Values.GammaTop (M := M) → Values.GammaTop (M := M) :=
  Quotient.map (autRV τ) (TransportsAux.autRV_respects_sameValue τ)

/-- `τ` on `Γ`. -/
def autGamma (τ : M ≃[LRV] M) (γ : DiamondIntegral.Section2.Gamma M) :
    DiamondIntegral.Section2.Gamma M :=
  ⟨autGammaTop τ γ.val, TransportsAux.autGamma_ne_infinity τ γ⟩

/-- `τ` on `VFⁿ × RV_∞^m`, with the `RV`-coordinates reindexed along `h : m = m'`. -/
def autMixed (τ : M ≃[LRV] M) {n m m' : ℕ} (h : m = m')
    (p : DiamondIntegral.Section2.Mixed M n m) : DiamondIntegral.Section2.Mixed M n m' :=
  (fun i => autVF τ (p.1 i), fun j => autRV τ (p.2 (Fin.cast h.symm j)))

/-- **`B` is the transport of `A` along `τ`**: the carrier of `B` is the image of that of `A`, and
the form of `B` at `τ(p)` is `τ` applied to the form of `A` at `p`. -/
def IsTransport (τ : M ≃[LRV] M) {S T : Set M} {n : ℕ}
    (A : DiamondIntegral.Section6.DiamondCategory.VFObject (M := M) S n)
    (B : DiamondIntegral.Section6.DiamondCategory.VFObject (M := M) T n) : Prop :=
  ∃ h : A.labels = B.labels,
    B.carrier.carrier = autMixed τ h '' A.carrier.carrier ∧
    ∀ (p : DiamondIntegral.Section2.Mixed M n A.labels) (hp : p ∈ A.carrier.carrier)
      (hq : autMixed τ h p ∈ B.carrier.carrier),
      DiamondIntegral.Section6.gammaMapValue B.form ⟨autMixed τ h p, hq⟩ =
        autGamma τ (DiamondIntegral.Section6.gammaMapValue A.form ⟨p, hp⟩)

/-- The image of the base with finitely many points adjoined. -/
theorem image_adjoinPt (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (a : Fin n → VFType (M := M)) :
    τ '' Bounded.adjoinPt S a = Bounded.adjoinPt T (fun i => autVF τ (a i)) := by
  exact TransportsAux.image_adjoinPt' τ hST a

end Action

/-! ### Transport of `KRC` and `KCC` (Corollary 4.16 (2), first part) -/

section Transport

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))

/-- Every object has a transport along `τ`. -/
theorem exists_isTransport (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (A : DiamondIntegral.Section6.DiamondCategory.VFObject (M := M) S n) :
    ∃ B : DiamondIntegral.Section6.DiamondCategory.VFObject (M := M) T n, IsTransport τ A B := by
  exact ⟨TransportsAux.transportObj τ hST A, rfl, rfl, fun p hp hq =>
    TransportsAux.transportObj_form_value τ hST A p hp hq⟩

noncomputable section

/-- **Transport of `KRC` along `τ`**, a ring isomorphism `KRC_S → KRC_{τ(S)}`. -/
def transportKRC (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) :
    SpecializingHK.PaperIII.Section3.KRC hc S ≃+* SpecializingHK.PaperIII.Section3.KRC hc T :=
  TransportsAux.transportKRCEquiv hc τ hST

/-- The transport sends the class of an object to the class of its transport. -/
theorem transportKRC_cls (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (A : DiamondIntegral.Section6.DiamondCategory.VFObject (M := M) S n)
    (B : DiamondIntegral.Section6.DiamondCategory.VFObject (M := M) T n) (hAB : IsTransport τ A B) :
    transportKRC hc τ hST (Bounded.toKRC hc (ModelValueGroup M) S (Bounded.cls hc A)) =
      Bounded.toKRC hc (ModelValueGroup M) T (Bounded.cls hc B) := by
  obtain ⟨h, hcar, hform⟩ := hAB
  rw [TransportsAux.eq_transportObj_of_isTransport τ hST A B h hcar hform]
  exact TransportsAux.transportKRCEquiv_cls_obj hc τ hST A

/-- The transport of `KRC` depends only on the restriction of `τ` to the base. -/
theorem transportKRC_congr (τ τ' : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T)
    (hST' : τ' '' S = T) (h : ∀ s ∈ S, τ s = τ' s) :
    transportKRC hc τ hST = transportKRC hc τ' hST' := by
  exact TransportsAux.transportKRCEquiv_congr hc τ τ' hST hST' h

variable {S S' : FourierSection2.Setting M}

/-- **Transport of functions** `fn^b(Ω)` along `τ`, computed pointwise: the value at `τ(a)` is the
transport of the value at `a`. -/
def transportFn (τ : M ≃[LRV] M) (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) :
    FnOmega S ≃+* FnOmega S' :=
  TransportsAux.transportFnEquiv τ hS

theorem transportFn_value (τ : M ≃[LRV] M) (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M))
    (f : FnOmega S) (a : Fin 1 → VFType (M := M)) :
    Setting.Fun.value S' (transportFn τ hS f).1 (fun i => autVF τ (a i)) =
      transportKRC S.hc τ (image_adjoinPt τ hS a) (Setting.Fun.value S f.1 a) := by
  exact TransportsAux.transportFnEquiv_value τ hS f a

/-- The transport of functions preserves the ideal of the `𝒪`-invariant functions. -/
theorem transportFn_mem_fnVOIdeal (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) (f : FnOmega S) :
    transportFn τ hS f ∈ fnVOIdeal S' ↔ f ∈ fnVOIdeal S := by
  exact TransportsAux.transportFnEquiv_mem_fnVOIdeal τ hS f

end

variable {S S' : FourierSection2.Setting M}

/-- **Transport of `KCC` along `τ`**, induced by `transportFn`. -/
noncomputable def transportKCC (τ : M ≃[LRV] M) (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) :
    KCC S ≃+* KCC S' :=
  Ideal.quotientEquiv (fnVOIdeal S) (fnVOIdeal S') (transportFn τ hS)
    (TransportsAux.transportFnEquiv_map_fnVOIdeal τ hS).symm

theorem transportKCC_mk (τ : M ≃[LRV] M) (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M))
    (f : FnOmega S) :
    transportKCC τ hS (Ideal.Quotient.mk (fnVOIdeal S) f) =
      Ideal.Quotient.mk (fnVOIdeal S') (transportFn τ hS f) := by
  rfl

/-- The transport of `KCC` restricts to the transport of `KRC`. -/
theorem transportKCC_toKCC (τ : M ≃[LRV] M) (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M))
    (x : FourierSection3.Bdd.KR S) :
    transportKCC τ hS (toKCC S x) = toKCC S' (transportKRC S.hc τ hS x) := by
  rw [toKCC, toKCC, RingHom.comp_apply, RingHom.comp_apply, transportKCC_mk]
  exact congrArg (Ideal.Quotient.mk (fnVOIdeal S')) (TransportsAux.transportFnEquiv_algebraMap τ hS x)

/-- The transport of `KCC` sends `exp(a)` to `exp(τ(a))`. -/
theorem transportKCC_exp (τ : M ≃[LRV] M) (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M))
    (a : VFType (M := M)) (ha : a.val ∈ (S.C.base : Set M)) :
    transportKCC τ hS (kccExp S a ha) =
      kccExp S' (autVF τ a) (hS ▸ Set.mem_image_of_mem τ ha) := by
  rw [kccExp, kccExp, transportKCC_mk]
  exact congrArg (Ideal.Quotient.mk (fnVOIdeal S')) (TransportsAux.transportFnEquiv_ecFun τ hS a ha)

/-- The transport of `KCC` depends only on the restriction of `τ` to the base. -/
theorem transportKCC_congr (τ τ' : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M))
    (hS' : τ' '' (S.C.base : Set M) = (S'.C.base : Set M))
    (h : ∀ s ∈ (S.C.base : Set M), τ s = τ' s) :
    transportKCC τ hS = transportKCC τ' hS' := by
  apply RingEquiv.ext
  intro z
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [transportKCC_mk, transportKCC_mk, transportFn, transportFn,
    TransportsAux.transportFnEquiv_congr τ τ' hS hS' h]

end Transport

/-! ### Corollary 4.16 -/

section Corollary

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- `α t^m ∈ K`. -/
noncomputable def atm (α : k) (m : ℕ) : VFType (M := M) := L.ι (HahnSeries.C α) * L.t ^ m

/-- The element `ϑ ∈ k ⊆ K` generating `E`. -/
noncomputable def constK (θ : k) : VFType (M := M) := L.ι (HahnSeries.C θ)

/-- **Input** (Engler–Prestel, *Valued Fields*, Theorem 5.2.2): the henselization `F^h` of a
subfield `F ⊆ VF(𝕌)` (`henselizationFor F`) has the universal property: every embedding of
valued fields of `F` into a henselian valued field extends uniquely to an embedding of valued
fields of `F^h`. An explicit hypothesis, not an `axiom`. -/
def HenselizationUniversal (F : Subfield (VFType (M := M))) : Prop :=
  ∀ (Ω : Type) [Field Ω] (Γ' : Type) [LinearOrderedCommGroupWithZero Γ'] (w : Valuation Ω Γ'),
    HenselianLocalRing w.valuationSubring →
    ∀ φ : F →+* Ω,
      (∀ x y : F, PaperI.Section3.ambientValuation (x : VFType (M := M)) ≤
          PaperI.Section3.ambientValuation (y : VFType (M := M)) ↔ w (φ x) ≤ w (φ y)) →
      ∃! ψ : PaperI.Section4.henselizationFor F →+* Ω,
        (∀ x : F, ψ ⟨x, PaperI.Section4.le_henselizationFor F x.2⟩ = φ x) ∧
        ∀ x y : PaperI.Section4.henselizationFor F,
          PaperI.Section3.ambientValuation (x : VFType (M := M)) ≤
              PaperI.Section3.ambientValuation (y : VFType (M := M)) ↔ w (ψ x) ≤ w (ψ y)

variable (D : PaperI.Section6.PrimitivePolynomial) (θ : k)
  (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) (L.constK θ) = 0)
  (ϖ : VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : PaperI.Section3.ambientValuation ϖ < 1)

include hθ hϖ hϖ1 in
/-- **Corollary 4.16 (1).** For `α ∈ k^×` and `m ≥ 1` there is an automorphism `τ` of `𝕌` with
`τ(ϑ) = ϑ` and `τ(ϖ) = α t^m`. Its restriction `σ_{α,m}` to `𝕊_{E,ϖ}` does not depend on the
choice of `τ`, fixes `E`, and maps `𝕊_{E,ϖ}` onto the base `dcl(ϑ, α t^m) ⊆ K`, whose value group
is `m ℤ` (that is, generated by `v(t)^m`) and whose residue field is `E`. The value group and residue
field use Lemma 6.1 (3) of paper I, with its Engler–Prestel input `HenselizationInputFor`. -/
theorem corollary_4_16_1 (hin : PaperI.Section4.HenselizationInputFor
      (PaperI.Section6.rootRatField ϖ (L.constK θ)))
    (α : k) (hα : α ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    (∃ τ : M ≃[LRV] M, τ (L.constK θ).val = (L.constK θ).val ∧ τ ϖ.val = (L.atm α m).val) ∧
    (∀ τ τ' : M ≃[LRV] M, τ (L.constK θ).val = (L.constK θ).val → τ ϖ.val = (L.atm α m).val →
      τ' (L.constK θ).val = (L.constK θ).val → τ' ϖ.val = (L.atm α m).val →
      ∀ s ∈ (PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val : Set M), τ s = τ' s) ∧
    ∀ τ : M ≃[LRV] M, τ (L.constK θ).val = (L.constK θ).val → τ ϖ.val = (L.atm α m).val →
      (∀ x ∈ PaperI.Section6.rootField (L.constK θ), autVF τ x = x) ∧
      τ '' (PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val : Set M) =
        (PaperI.Section6.rootBase L.hc (L.atm α m).val (L.constK θ).val : Set M) ∧
      PaperI.Section6.rootBase L.hc (L.atm α m).val (L.constK θ).val ≤ L.S.base ∧
      {γ | ∃ (x : VFType (M := M)) (hx : x ≠ 0),
          x ∈ PaperI.Section6.rootBaseVF L.hc (L.atm α m).val (L.constK θ).val ∧
          PaperI.Section4.vfFiniteValue x hx = γ} = (Subgroup.zpowers (L.vt ^ m) : Set _) ∧
      ∀ x ∈ PaperI.Section6.rootBaseVF L.hc (L.atm α m).val (L.constK θ).val,
        PaperI.Section3.ambientValuation x ≤ 1 →
          ∃ y ∈ PaperI.Section6.rootField (L.constK θ), PaperI.Section3.ambientValuation (x - y) < 1 := by
  have hatm_eq : L.atm α m = L.ι (HahnSeries.C α * (laurentT k) ^ m) := by
    unfold LaurentSetting.atm LaurentSetting.t
    rw [map_mul, map_pow]
  have hatm0 : L.atm α m ≠ 0 := by
    rw [hatm_eq]
    exact (map_ne_zero L.ι).mpr (mul_ne_zero (HahnSeries.C_ne_zero hα)
      (pow_ne_zero m (HahnSeries.single_ne_zero one_ne_zero)))
  have hatm_val : PaperI.Section3.ambientValuation (L.atm α m) =
      PaperI.Section3.ambientValuation L.t ^ m := by
    unfold LaurentSetting.atm
    rw [map_mul, map_pow, L.ambientValuation_const hα, one_mul]
  have hatm1 : PaperI.Section3.ambientValuation (L.atm α m) < 1 := by
    rw [hatm_val]
    exact pow_lt_one₀ zero_le L.ambientValuation_t_lt_one (by omega)
  have hM_ϖ := TransportsAux.modelsTheory_ACVFpt_of_lt_one L.hc L.S.model00 ϖ hϖ hϖ1
  have hM_atm := TransportsAux.modelsTheory_ACVFpt_of_lt_one L.hc L.S.model00 (L.atm α m) hatm0 hatm1
  have hroot : PaperI.Section6.IsVFRoot D.P (L.constK θ).val :=
    (PaperI.Section6.isVFRoot_vfType_iff D.P (L.constK θ)).mpr hθ
  refine ⟨?_, ?_, ?_⟩
  · have hpe : PartialElementary ![ϖ.val, (L.constK θ).val] ![(L.atm α m).val, (L.constK θ).val] :=
      fun φ a => PaperI.Section6.realize_boundedFormula_iff_of_root D.P D.irrQ hM_ϖ hM_atm hroot hroot φ a
    have hcard : Cardinal.mk (Fin 2) < L.S.κ :=
      (Cardinal.lt_aleph0_of_finite (Fin 2)).trans L.S.uncountable
    obtain ⟨τ, hτ⟩ := L.S.homogeneous (Fin 2) ![ϖ.val, (L.constK θ).val] ![(L.atm α m).val, (L.constK θ).val]
      hcard hpe
    exact ⟨τ, hτ 1, hτ 0⟩
  · intro τ τ' hτθ hτϖ hτ'θ hτ'ϖ s hs
    refine TransportsAux.eqOn_definableClosure L.hc τ τ' (S := {ϖ.val, (L.constK θ).val}) ?_ s hs
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hτϖ.trans hτ'ϖ.symm
    · rw [Set.mem_singleton_iff.mp hx]
      exact hτθ.trans hτ'θ.symm
  · intro τ hτθ hτϖ
    have hfixE : ∀ x ∈ PaperI.Section6.rootField (L.constK θ), autVF τ x = x := by
      let Efix : Subfield (VFType (M := M)) :=
        { carrier := {x | autVF τ x = x}
          mul_mem' := fun {a b} ha hb => by
            change TransportsAux.autVF' τ (a * b) = a * b
            rw [TransportsAux.autVF'_mul]; exact congrArg₂ (· * ·) ha hb
          one_mem' := TransportsAux.autVF'_one τ
          add_mem' := fun {a b} ha hb => by
            change TransportsAux.autVF' τ (a + b) = a + b
            rw [TransportsAux.autVF'_add]; exact congrArg₂ (· + ·) ha hb
          zero_mem' := TransportsAux.autVF'_zero τ
          neg_mem' := fun {a} ha => by
            change TransportsAux.autVF' τ (-a) = -a
            rw [TransportsAux.autVF'_neg]; exact congrArg (-·) ha
          inv_mem' := fun a ha => by
            change TransportsAux.autVF' τ a⁻¹ = a⁻¹
            rw [TransportsAux.autVF'_inv]
            exact congrArg (·⁻¹) ha }
      have hle : PaperI.Section6.rootField (L.constK θ) ≤ Efix := by
        apply Subfield.closure_le.mpr
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact Subtype.ext hτθ
      exact fun x hx => hle hx
    have hpair : τ '' ({ϖ.val, (L.constK θ).val} : Set M) = {(L.atm α m).val, (L.constK θ).val} := by
      simp [hτϖ, hτθ]
    have himg : τ '' (PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val : Set M) =
        (PaperI.Section6.rootBase L.hc (L.atm α m).val (L.constK θ).val : Set M) :=
      TransportsAux.image_definableClosure L.hc τ hpair
    have hleK : PaperI.Section6.rootBase L.hc (L.atm α m).val (L.constK θ).val ≤ L.S.base := by
      have hatm_mem : (L.atm α m).val ∈ L.S.base :=
        (L.base_vf (L.atm α m)).mpr ⟨HahnSeries.C α * (laurentT k) ^ m, hatm_eq.symm⟩
      have hθ_mem : (L.constK θ).val ∈ L.S.base :=
        (L.base_vf (L.constK θ)).mpr ⟨HahnSeries.C θ, rfl⟩
      exact PaperI.Section6.rootBase_le_of_isHenselian L.hc L.S.model00 L.henselian hatm_mem hθ_mem
    have hval_atm : PaperI.Section4.vfFiniteValue (L.atm α m) hatm0 = L.vt ^ m := by
      have h := (PaperI.Section4.vfFiniteValue_eq_zpow_iff hatm0 L.t_ne_zero (m : ℤ)).mpr
        (by simpa only [zpow_natCast] using hatm_val)
      simpa only [zpow_natCast, LaurentSetting.vt] using h
    refine ⟨hfixE, himg, hleK, ?_, ?_⟩
    · ext γ
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨x, hx0, hxB, rfl⟩
        let y : VFType (M := M) := autVF τ.symm x
        have hy0 : y ≠ 0 := fun h => hx0 (by
          have h1 : TransportsAux.autVF' τ y = TransportsAux.autVF' τ 0 := congrArg (autVF τ) h
          rw [TransportsAux.autVF'_zero] at h1
          exact (TransportsAux.autVF'_symm_apply τ x).symm.trans h1)
        have hyB : y.val ∈ PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val := by
          have hmem : x.val ∈ τ '' (PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val : Set M) :=
            himg.symm ▸ hxB
          obtain ⟨s, hs, hsx⟩ := hmem
          have hys : y.val = s := by
            change τ.symm x.val = s
            rw [← hsx, τ.symm_apply_apply]
          rwa [hys]
        obtain ⟨n, hn⟩ := PaperI.Section6.rootBase_valueGroup L.hc ϖ (L.constK θ)
          L.S.model00 L.S.uncountable L.S.saturated hϖ hϖ1 D hθ hin y hyB hy0
        have hy_fin : PaperI.Section4.vfFiniteValue y hy0 = PaperI.Section4.vfFiniteValue ϖ hϖ ^ n :=
          (PaperI.Section4.vfFiniteValue_eq_zpow_iff hy0 hϖ n).mpr hn
        have hx_eq : TransportsAux.autVF' τ y = x := TransportsAux.autVF'_symm_apply τ x
        have hτϖ_eq : TransportsAux.autVF' τ ϖ = L.atm α m := Subtype.ext hτϖ
        refine ⟨n, ?_⟩
        have htr := TransportsAux.autGamma'_vfFiniteValue τ y hy0
        have htrϖ := TransportsAux.autGamma'_vfFiniteValue τ ϖ hϖ
        have hfin_x : PaperI.Section4.vfFiniteValue x hx0 =
            TransportsAux.autGamma' τ (PaperI.Section4.vfFiniteValue y hy0) := by
          rw [htr]; congr 1; exact hx_eq.symm
        have hfin_atm : PaperI.Section4.vfFiniteValue (L.atm α m) hatm0 =
            TransportsAux.autGamma' τ (PaperI.Section4.vfFiniteValue ϖ hϖ) := by
          rw [htrϖ]; congr 1; exact hτϖ_eq.symm
        rw [hfin_x, hy_fin, TransportsAux.autGamma'_zpow, ← hfin_atm, hval_atm]
      · rintro ⟨n, rfl⟩
        let x : VFType (M := M) := L.atm α m ^ n
        have hx0 : x ≠ 0 := zpow_ne_zero n hatm0
        refine ⟨x, hx0, (PaperI.Section6.rootBaseVF L.hc (L.atm α m).val (L.constK θ).val).zpow_mem
          (PaperI.Section6.mem_rootBaseVF_left L.hc (L.atm α m) (L.constK θ)) n, ?_⟩
        have h := (PaperI.Section4.vfFiniteValue_eq_zpow_iff hx0 hatm0 n).mpr
          (map_zpow₀ PaperI.Section3.ambientValuation (L.atm α m) n)
        rw [h, hval_atm]
    · intro x hxB hx1
      let x₀ : VFType (M := M) := autVF τ.symm x
      have hx₀B : x₀.val ∈ PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val := by
        have hmem : x.val ∈ τ '' (PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val : Set M) :=
          himg.symm ▸ hxB
        obtain ⟨s, hs, hsx⟩ := hmem
        have : x₀.val = s := by change τ.symm x.val = s; rw [← hsx, τ.symm_apply_apply]
        rwa [this]
      have hx₀1 : PaperI.Section3.ambientValuation x₀ ≤ 1 :=
        (TransportsAux.autVF'_ambientValuation_le_one_iff τ.symm x).mpr hx1
      obtain ⟨y, hy⟩ := PaperI.Section6.rootBase_residue L.hc ϖ (L.constK θ)
        L.S.model00 L.S.uncountable L.S.saturated hϖ hϖ1 D hθ hin x₀ hx₀B hx₀1
      refine ⟨y.val, y.property, ?_⟩
      have hx₀_eq : TransportsAux.autVF' τ x₀ = x := TransportsAux.autVF'_symm_apply τ x
      have hsub : TransportsAux.autVF' τ (x₀ - y.val) = x - y.val := by
        rw [TransportsAux.autVF'_sub, hx₀_eq]
        exact congrArg (x - ·) (hfixE y.val y.property)
      rw [← hsub]
      exact (TransportsAux.autVF'_ambientValuation_lt_one_iff τ _).mpr hy

/-- **`μ_{α,m} : KRC_{𝕊_{E,ϖ}} → 𝐊_k`** (Corollary 4.16 (2)), for an automorphism `τ` as in (1):
the transport along `τ` followed by Proposition 4.7 (1) for the base `σ_{α,m}(𝕊_{E,ϖ}) ⊆ K`. -/
noncomputable def muAM (α : k) (m : ℕ) (τ : M ≃[LRV] M)
    (hτS : τ '' (PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val : Set M) =
      (PaperI.Section6.rootBase L.hc (L.atm α m).val (L.constK θ).val : Set M))
    (hK : (PaperI.Section6.rootBase L.hc (L.atm α m).val (L.constK θ).val : Set M) ⊆
      (L.S.base : Set M)) :
    SpecializingHK.PaperIII.Section3.KRC L.hc
        (PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val : Set M) →+* KVarPt k :=
  (L.muKRCBase _ hK).comp (transportKRC L.hc τ hτS).toRingHom

/-- **Corollary 4.16 (2).** Let `S₀`, `S₁` be paper-I bases with underlying substructures
`𝕊_{E,ϖ}` and `σ_{α,m}(𝕊_{E,ϖ}) = dcl(ϑ, α t^m) ⊆ K`, and `τ` as in (1).
* Transport along `τ` gives ring isomorphisms `KRC_{𝕊_{E,ϖ}} → KRC_{σ(𝕊_{E,ϖ})}` (`transportKRC`,
  determined by `transportKRC_cls`) and `KCC_{𝕊_{E,ϖ}} → KCC_{σ(𝕊_{E,ϖ})}` (`transportKCC`), which
  depend only on `σ_{α,m}`: any `τ'` as in (1) gives the same isomorphisms.
* Composed with Proposition 4.7 (1) and Theorem 4.11 for the base `σ(𝕊_{E,ϖ}) ⊆ K`, they give ring
  homomorphisms `μ_{α,m} : KRC_{𝕊_{E,ϖ}} → 𝐊_k` and `μ^exp_{α,m} : KCC_{𝕊_{E,ϖ}} → 𝐊^exp_k`.
* The second restricts on `KRC_{𝕊_{E,ϖ}}` to the first followed by `𝐊_k → 𝐊^exp_k`, and sends
  `exp(a)` to `[Spec k, ct(σ_{α,m}(a))]` for `a ∈ VF(𝕊_{E,ϖ})`. -/
theorem corollary_4_16_2 (α : k) (m : ℕ) (S₀ S₁ : PaperBase M)
    (hS₀ : S₀.base = PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val)
    (hS₁ : S₁.base = PaperI.Section6.rootBase L.hc (L.atm α m).val (L.constK θ).val)
    (hK : S₁.base ≤ L.S.base) (τ : M ≃[LRV] M)
    (hτθ : τ (L.constK θ).val = (L.constK θ).val) (hτϖ : τ ϖ.val = (L.atm α m).val)
    (hτS : τ '' (S₀.base : Set M) = (S₁.base : Set M)) :
    (∀ τ' : M ≃[LRV] M, τ' (L.constK θ).val = (L.constK θ).val → τ' ϖ.val = (L.atm α m).val →
      ∀ hτS' : τ' '' (S₀.base : Set M) = (S₁.base : Set M),
        transportKRC L.hc τ' hτS' = transportKRC L.hc τ hτS ∧
        transportKCC (S := SpecializingHK.PaperIII.Section3.fourierSetting L.hc S₀)
            (S' := SpecializingHK.PaperIII.Section3.fourierSetting L.hc S₁) τ' hτS' =
          transportKCC τ hτS) ∧
    ∃ (μ : SpecializingHK.PaperIII.Section3.KRC L.hc (S₀.base : Set M) →+* KVarPt k)
      (μexp : KCC (SpecializingHK.PaperIII.Section3.fourierSetting L.hc S₀) →+* KExpPt k),
      (∀ x, μ x = L.muKRCBase (S₁.base : Set M) hK (transportKRC L.hc τ hτS x)) ∧
      (∀ x, μexp x = (Classical.choose (L.theorem_4_11_baseChange S₁ hK))
        (transportKCC τ hτS x)) ∧
      (∀ x : SpecializingHK.PaperIII.Section3.KRC L.hc (S₀.base : Set M),
        μexp (toKCC _ x) = KR.toExp _ (μ x)) ∧
      ∀ (a : VFType (M := M)) (ha : a.val ∈ (S₀.base : Set M)),
        μexp (kccExp _ a ha) =
          expPoint (L.ctK (autVF τ a) (hK (by have h := Set.mem_image_of_mem τ ha; rw [hτS] at h; exact h))) := by
  refine ⟨?_, ?_⟩
  · intro τ' hτ'θ hτ'ϖ hτS'
    have heq : ∀ s ∈ (S₀.base : Set M), τ' s = τ s := by
      intro s hs
      rw [hS₀] at hs
      refine TransportsAux.eqOn_definableClosure L.hc τ' τ (S := {ϖ.val, (L.constK θ).val}) ?_ s hs
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hτ'ϖ.trans hτϖ.symm
      · rw [Set.mem_singleton_iff.mp hx]
        exact hτ'θ.trans hτθ.symm
    exact ⟨transportKRC_congr L.hc τ' τ hτS' hτS heq,
      transportKCC_congr τ' τ hτS' hτS heq⟩
  · let FS₀ := SpecializingHK.PaperIII.Section3.fourierSetting L.hc S₀
    let FS₁ := SpecializingHK.PaperIII.Section3.fourierSetting L.hc S₁
    let μ₁ := Classical.choose (L.theorem_4_11_baseChange S₁ hK)
    have hμ₁ := Classical.choose_spec (L.theorem_4_11_baseChange S₁ hK)
    refine ⟨(L.muKRCBase (S₁.base : Set M) hK).comp (transportKRC L.hc τ hτS).toRingHom,
      μ₁.comp (transportKCC (S := FS₀) (S' := FS₁) τ hτS).toRingHom,
      fun _ => rfl, fun _ => rfl, ?_, ?_⟩
    · intro x
      show μ₁ (transportKCC (S := FS₀) (S' := FS₁) τ hτS (toKCC FS₀ x)) = _
      rw [transportKCC_toKCC (S := FS₀) (S' := FS₁) τ hτS x]
      exact hμ₁.2.1 (transportKRC L.hc τ hτS x)
    · intro a ha
      show μ₁ (transportKCC (S := FS₀) (S' := FS₁) τ hτS (kccExp FS₀ a ha)) = _
      rw [transportKCC_exp (S := FS₀) (S' := FS₁) τ hτS a ha]
      exact hμ₁.2.2 (autVF τ a) (hτS ▸ Set.mem_image_of_mem τ ha)

include hθ hϖ hϖ1 in
/-- **Corollary 4.16 (3).** Embed `VF(𝕊_{E,ϖ})`, the henselization of `E(ϖ)` (Lemma 6.1 (3) of
paper I), into `E((T))` over `E` by `ϖ ↦ T`: such an embedding of valued fields exists, and for
every such embedding `j`, if `j(a) = ∑_i a_i T^i` then `ct(σ_{α,m}(a)) = a_0`. So the phase of
`exp(a)` does not depend on `α` and `m`. Here `E = ℚ(ϑ) ⊆ VF(𝕌)`; the Engler–Prestel inputs are
`HenselizationInputFor` (Lemma 6.1 (3) of paper I) and `HenselizationUniversal` (Theorem 5.2.2). -/
theorem corollary_4_16_3
    (hin : PaperI.Section4.HenselizationInputFor (PaperI.Section6.rootRatField ϖ (L.constK θ)))
    (hEP : HenselizationUniversal (PaperI.Section6.rootRatField ϖ (L.constK θ))) :
    (∃ j : PaperI.Section6.rootBaseVF L.hc ϖ.val (L.constK θ).val →+*
        LaurentSeries (PaperI.Section6.rootField (L.constK θ)),
      (∀ (c : VFType (M := M)) (hc : c ∈ PaperI.Section6.rootField (L.constK θ)),
        j ⟨c, PaperI.Section6.rootField_le_rootBaseVF L.hc ϖ (L.constK θ) hc⟩ =
          HahnSeries.C ⟨c, hc⟩) ∧
      j ⟨ϖ, PaperI.Section6.mem_rootBaseVF_left L.hc ϖ (L.constK θ)⟩ = HahnSeries.single 1 1 ∧
      ∀ x : PaperI.Section6.rootBaseVF L.hc ϖ.val (L.constK θ).val, x ≠ 0 →
        PaperI.Section3.ambientValuation (x : VFType (M := M)) =
          PaperI.Section3.ambientValuation ϖ ^ (j x).order) ∧
    ∀ (j : PaperI.Section6.rootBaseVF L.hc ϖ.val (L.constK θ).val →+*
        LaurentSeries (PaperI.Section6.rootField (L.constK θ))),
      (∀ (c : VFType (M := M)) (hc : c ∈ PaperI.Section6.rootField (L.constK θ)),
        j ⟨c, PaperI.Section6.rootField_le_rootBaseVF L.hc ϖ (L.constK θ) hc⟩ =
          HahnSeries.C ⟨c, hc⟩) →
      j ⟨ϖ, PaperI.Section6.mem_rootBaseVF_left L.hc ϖ (L.constK θ)⟩ = HahnSeries.single 1 1 →
      (∀ x : PaperI.Section6.rootBaseVF L.hc ϖ.val (L.constK θ).val, x ≠ 0 →
        PaperI.Section3.ambientValuation (x : VFType (M := M)) =
          PaperI.Section3.ambientValuation ϖ ^ (j x).order) →
      ∀ (α : k) (hα : α ≠ 0) (m : ℕ) (hm : 1 ≤ m) (τ : M ≃[LRV] M),
        τ (L.constK θ).val = (L.constK θ).val → τ ϖ.val = (L.atm α m).val →
        ∀ (a : PaperI.Section6.rootBaseVF L.hc ϖ.val (L.constK θ).val)
          (ha : (autVF τ a).val ∈ (L.S.base : Set M)),
          L.constK (L.ctK (autVF τ a) ha) = (((j a).coeff 0 : PaperI.Section6.rootField _) :
            VFType (M := M)) := by
  let E := PaperI.Section6.rootField (L.constK θ)
  let F := PaperI.Section6.rootRatField ϖ (L.constK θ)
  let B := PaperI.Section6.rootBaseVF L.hc ϖ.val (L.constK θ).val
  let Fh := PaperI.Section4.henselizationFor F
  have hBF_eq : B = Fh := Subfield.ext fun x =>
    PaperI.Section6.rootBase_vf L.hc ϖ (L.constK θ) L.S.model00 L.S.uncountable L.S.saturated hϖ hϖ1 hin x
  let eBF : B ≃+* Fh := RingEquiv.subfieldCongr hBF_eq
  have hϖ0 : 0 < PaperI.Section3.ambientValuation ϖ :=
    pos_iff_ne_zero.mpr (PaperI.Section3.ambientValuation.ne_zero_iff.mpr hϖ)
  have ht0 : 0 < PaperI.Section3.ambientValuation L.t :=
    pos_iff_ne_zero.mpr (PaperI.Section3.ambientValuation.ne_zero_iff.mpr L.t_ne_zero)
  refine ⟨?_, ?_⟩
  · let φ₀ : F →+* LaurentSeries E :=
      TransportsAux.embedRootRatField D L.S.model00 hϖ hϖ1 hθ
    have hφ₀ := TransportsAux.embedRootRatField_spec D L.S.model00 hϖ hϖ1 hθ
    obtain ⟨ψ, ⟨hψext, hψval⟩, _⟩ := hEP (LaurentSeries E) (WithZero (Multiplicative ℤ))
      (TransportsAux.laurentVal E)
      (TransportsAux.henselianLocalRing_laurentVal E) φ₀ hφ₀.2.2
    let j : B →+* LaurentSeries E := ψ.comp eBF.toRingHom
    refine ⟨j, ?_, ?_, ?_⟩
    · intro c hc
      have hmem : c ∈ F := PaperI.Section6.rootField_le_rootRatField ϖ (L.constK θ) hc
      have he : eBF ⟨c, PaperI.Section6.rootField_le_rootBaseVF L.hc ϖ (L.constK θ) hc⟩ =
          ⟨c, PaperI.Section4.le_henselizationFor F hmem⟩ := Subtype.ext rfl
      change ψ (eBF _) = _
      rw [he, hψext ⟨c, hmem⟩]
      exact hφ₀.1 c hc
    · have hmem : ϖ ∈ F := PaperI.Section6.mem_rootRatField_left ϖ (L.constK θ)
      have he : eBF ⟨ϖ, PaperI.Section6.mem_rootBaseVF_left L.hc ϖ (L.constK θ)⟩ =
          ⟨ϖ, PaperI.Section4.le_henselizationFor F hmem⟩ := Subtype.ext rfl
      change ψ (eBF _) = _
      rw [he, hψext ⟨ϖ, hmem⟩]
      exact hφ₀.2.1
    · intro x hx
      let n : ℤ := (j x).order
      let y : B := ⟨ϖ, PaperI.Section6.mem_rootBaseVF_left L.hc ϖ (L.constK θ)⟩ ^ n
      have hϖ_j : j ⟨ϖ, PaperI.Section6.mem_rootBaseVF_left L.hc ϖ (L.constK θ)⟩ =
          HahnSeries.single 1 1 := by
        have hmem : ϖ ∈ F := PaperI.Section6.mem_rootRatField_left ϖ (L.constK θ)
        have he : eBF ⟨ϖ, PaperI.Section6.mem_rootBaseVF_left L.hc ϖ (L.constK θ)⟩ =
            ⟨ϖ, PaperI.Section4.le_henselizationFor F hmem⟩ := Subtype.ext rfl
        change ψ (eBF _) = _
        rw [he, hψext ⟨ϖ, hmem⟩]
        exact hφ₀.2.1
      have hjy : j y = HahnSeries.single n (1 : E) := by
        rw [show y = _ ^ n from rfl, map_zpow₀, hϖ_j]
        cases n with
        | ofNat d =>
          induction d with
          | zero => simp
          | succ d ih =>
            rw [Int.ofNat_eq_natCast, zpow_natCast, pow_succ, ← zpow_natCast, ← Int.ofNat_eq_natCast,
              ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]
            rfl
        | negSucc d =>
          rw [zpow_negSucc, ← inv_pow]
          have hinv : (HahnSeries.single (1 : ℤ) (1 : E))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : E) := by
            rw [HahnSeries.inv_single, inv_one]
          rw [hinv]
          have hpow : ∀ r : ℕ, (HahnSeries.single (-1 : ℤ) (1 : E)) ^ r =
              HahnSeries.single (-(r : ℤ)) (1 : E) := fun r => by
            induction r with
            | zero => simp
            | succ r ih =>
              rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ, neg_add]
          rw [hpow (d + 1)]
          rfl
      have hjx0 : j x ≠ 0 := (map_ne_zero j).mpr hx
      have hjy0 : j y ≠ 0 := by rw [hjy]; exact HahnSeries.single_ne_zero one_ne_zero
      have hord_eq : (j x).order = (j y).order := by
        rw [hjy, HahnSeries.order_single one_ne_zero]
      have hval_le : TransportsAux.laurentVal E (j x) ≤ TransportsAux.laurentVal E (j y) :=
        (TransportsAux.laurentVal_le_iff_order hjx0 hjy0).mpr hord_eq.ge
      have hval_ge : TransportsAux.laurentVal E (j y) ≤ TransportsAux.laurentVal E (j x) :=
        (TransportsAux.laurentVal_le_iff_order hjy0 hjx0).mpr hord_eq.le
      have h1 : PaperI.Section3.ambientValuation (x : VFType (M := M)) ≤
          PaperI.Section3.ambientValuation (y : VFType (M := M)) :=
        (hψval (eBF x) (eBF y)).mpr hval_le
      have h2 : PaperI.Section3.ambientValuation (y : VFType (M := M)) ≤
          PaperI.Section3.ambientValuation (x : VFType (M := M)) :=
        (hψval (eBF y) (eBF x)).mpr hval_ge
      have hy_val : (y : VFType (M := M)) = ϖ ^ n := by
        change ((⟨ϖ, _⟩ : B) ^ n : B).val = ϖ ^ n
        exact map_zpow₀ B.subtype ⟨ϖ, _⟩ n
      rw [le_antisymm h1 h2, hy_val, map_zpow₀]
  · intro j hjC hjϖ hjval α hα m hm τ hτθ hτϖ a ha
    let cHom : k →+* VFType (M := M) := L.ι.comp HahnSeries.C
    have hcHom_apply : ∀ c : k, cHom c = L.constK c := fun _ => rfl
    have hE_le : E ≤ cHom.fieldRange := by
      apply Subfield.closure_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨θ, rfl⟩
    let toK : E →+* k :=
      { toFun := fun c => (hE_le c.property).choose
        map_one' := cHom.injective ((hE_le (1 : E).property).choose_spec.trans (map_one cHom).symm)
        map_mul' := fun x y => cHom.injective (by
          rw [map_mul, (hE_le (x * y).property).choose_spec, (hE_le x.property).choose_spec,
            (hE_le y.property).choose_spec]; rfl)
        map_zero' := cHom.injective ((hE_le (0 : E).property).choose_spec.trans (map_zero cHom).symm)
        map_add' := fun x y => cHom.injective (by
          rw [map_add, (hE_le (x + y).property).choose_spec, (hE_le x.property).choose_spec,
            (hE_le y.property).choose_spec]; rfl) }
    have htoK_spec : ∀ c : E, L.constK (toK c) = (c : VFType (M := M)) := fun c =>
      (hE_le c.property).choose_spec
    let Φ : LaurentSeries E →+* LaurentSeries k :=
      TransportsAux.laurentSubst toK α hα m hm
    let ψ₁ : Fh →+* LaurentSeries k := Φ.comp (j.comp eBF.symm.toRingHom)
    have h1 := L.corollary_4_16_1 D θ hθ ϖ hϖ hϖ1 hin α hα m hm
    have hτ_props := h1.2.2 τ hτθ hτϖ
    have hmem_K : ∀ x : Fh, (autVF τ x.val).val ∈ (L.S.base : Set M) := fun x => by
      have hxB : x.val.val ∈ (PaperI.Section6.rootBase L.hc ϖ.val (L.constK θ).val : Set M) :=
        (PaperI.Section6.rootBase_vf L.hc ϖ (L.constK θ) L.S.model00 L.S.uncountable L.S.saturated
          hϖ hϖ1 hin x.val).mpr x.property
      have himg : (autVF τ x.val).val ∈
          (PaperI.Section6.rootBase L.hc (L.atm α m).val (L.constK θ).val : Set M) := by
        rw [← hτ_props.2.1]
        exact Set.mem_image_of_mem τ hxB
      exact hτ_props.2.2.1 himg
    let ψ₂ : Fh →+* LaurentSeries k :=
      { toFun := fun x => ((L.base_vf (autVF τ x.val)).mp (hmem_K x)).choose
        map_one' := L.ι.injective (by
          rw [((L.base_vf _).mp (hmem_K 1)).choose_spec, map_one]
          exact TransportsAux.autVF'_one τ)
        map_mul' := fun x y => L.ι.injective (by
          rw [map_mul, ((L.base_vf _).mp (hmem_K (x * y))).choose_spec,
            ((L.base_vf _).mp (hmem_K x)).choose_spec, ((L.base_vf _).mp (hmem_K y)).choose_spec]
          exact TransportsAux.autVF'_mul τ x.val y.val)
        map_zero' := L.ι.injective (by
          rw [((L.base_vf _).mp (hmem_K 0)).choose_spec, map_zero]
          exact TransportsAux.autVF'_zero τ)
        map_add' := fun x y => L.ι.injective (by
          rw [map_add, ((L.base_vf _).mp (hmem_K (x + y))).choose_spec,
            ((L.base_vf _).mp (hmem_K x)).choose_spec, ((L.base_vf _).mp (hmem_K y)).choose_spec]
          exact TransportsAux.autVF'_add τ x.val y.val) }
    have hψ₂_ι : ∀ x : Fh, L.ι (ψ₂ x) = autVF τ x.val := fun x =>
      ((L.base_vf (autVF τ x.val)).mp (hmem_K x)).choose_spec
    have hψ₂_val : ∀ x y : Fh,
        PaperI.Section3.ambientValuation (x : VFType (M := M)) ≤
          PaperI.Section3.ambientValuation (y : VFType (M := M)) ↔
          TransportsAux.laurentVal k (ψ₂ x) ≤ TransportsAux.laurentVal k (ψ₂ y) := by
      intro x y
      rw [← TransportsAux.autVF'_ambientValuation_le_iff τ x.val y.val]
      change PaperI.Section3.ambientValuation (autVF τ x.val) ≤
          PaperI.Section3.ambientValuation (autVF τ y.val) ↔ _
      rw [← hψ₂_ι x, ← hψ₂_ι y]
      by_cases hx : ψ₂ x = 0
      · rw [hx, map_zero, map_zero, map_zero]
        exact iff_of_true zero_le zero_le
      · by_cases hy : ψ₂ y = 0
        · rw [hy, map_zero, map_zero, map_zero, le_zero_iff, le_zero_iff,
            Valuation.zero_iff, Valuation.zero_iff]
          exact iff_of_false ((map_ne_zero L.ι).mpr hx) hx
        · rw [L.val_ι (ψ₂ x) hx, L.val_ι (ψ₂ y) hy]
          change PaperI.Section3.ambientValuation L.t ^ (ψ₂ x).order ≤
              PaperI.Section3.ambientValuation L.t ^ (ψ₂ y).order ↔ _
          rw [TransportsAux.zpow_le_zpow_iff_of_lt_one ht0 L.ambientValuation_t_lt_one,
            TransportsAux.laurentVal_le_iff_order hx hy]
    have hψ₁_val : ∀ x y : Fh,
        PaperI.Section3.ambientValuation (x : VFType (M := M)) ≤
          PaperI.Section3.ambientValuation (y : VFType (M := M)) ↔
          TransportsAux.laurentVal k (ψ₁ x) ≤ TransportsAux.laurentVal k (ψ₁ y) := by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp
      · by_cases hy : y = 0
        · subst hy
          have hψ₁x : ψ₁ x ≠ 0 := (map_ne_zero ψ₁).mpr hx
          simp [hx, hψ₁x]
        · have hxB : eBF.symm x ≠ 0 := fun h => hx (by rw [← eBF.apply_symm_apply x, h, map_zero])
          have hyB : eBF.symm y ≠ 0 := fun h => hy (by rw [← eBF.apply_symm_apply y, h, map_zero])
          have hjx0 : j (eBF.symm x) ≠ 0 := (map_ne_zero j).mpr hxB
          have hjy0 : j (eBF.symm y) ≠ 0 := (map_ne_zero j).mpr hyB
          have hψ₁x : ψ₁ x ≠ 0 := (map_ne_zero ψ₁).mpr hx
          have hψ₁y : ψ₁ y ≠ 0 := (map_ne_zero ψ₁).mpr hy
          have hordx : (ψ₁ x).order = (m : ℤ) * (j (eBF.symm x)).order :=
            TransportsAux.laurentSubst_order toK α hα m hm hjx0
          have hordy : (ψ₁ y).order = (m : ℤ) * (j (eBF.symm y)).order :=
            TransportsAux.laurentSubst_order toK α hα m hm hjy0
          have hvx := hjval (eBF.symm x) hxB
          have hvy := hjval (eBF.symm y) hyB
          change PaperI.Section3.ambientValuation ((eBF.symm x : B) : VFType (M := M)) ≤
            PaperI.Section3.ambientValuation ((eBF.symm y : B) : VFType (M := M)) ↔ _
          rw [hvx, hvy, TransportsAux.zpow_le_zpow_iff_of_lt_one hϖ0 hϖ1,
            TransportsAux.laurentVal_le_iff_order hψ₁x hψ₁y, hordx, hordy,
            mul_le_mul_iff_right₀ (by positivity : (0 : ℤ) < m)]
    let φF : F →+* LaurentSeries k :=
      ψ₂.comp (Subfield.inclusion (PaperI.Section4.le_henselizationFor F))
    have hψ₁_ext : ∀ x : F, ψ₁ ⟨x, PaperI.Section4.le_henselizationFor F x.2⟩ = φF x := by
      let eqF : Subfield (VFType (M := M)) :=
        { carrier := {z | ∃ hz : z ∈ Fh, ψ₁ ⟨z, hz⟩ = ψ₂ ⟨z, hz⟩}
          mul_mem' := fun ⟨hx, hex⟩ ⟨hy, hey⟩ => ⟨Fh.mul_mem hx hy, by
            change ψ₁ (⟨_, hx⟩ * ⟨_, hy⟩) = ψ₂ (⟨_, hx⟩ * ⟨_, hy⟩)
            rw [map_mul, map_mul, hex, hey]⟩
          one_mem' := ⟨Fh.one_mem, by change ψ₁ 1 = ψ₂ 1; rw [map_one, map_one]⟩
          add_mem' := fun ⟨hx, hex⟩ ⟨hy, hey⟩ => ⟨Fh.add_mem hx hy, by
            change ψ₁ (⟨_, hx⟩ + ⟨_, hy⟩) = ψ₂ (⟨_, hx⟩ + ⟨_, hy⟩)
            rw [map_add, map_add, hex, hey]⟩
          zero_mem' := ⟨Fh.zero_mem, by change ψ₁ 0 = ψ₂ 0; rw [map_zero, map_zero]⟩
          neg_mem' := fun ⟨hx, hex⟩ => ⟨Fh.neg_mem hx, by
            change ψ₁ (-⟨_, hx⟩) = ψ₂ (-⟨_, hx⟩)
            rw [map_neg, map_neg, hex]⟩
          inv_mem' := fun _ ⟨hx, hex⟩ => ⟨Fh.inv_mem hx, by
            change ψ₁ (⟨_, hx⟩⁻¹) = ψ₂ (⟨_, hx⟩⁻¹)
            rw [map_inv₀, map_inv₀, hex]⟩ }
      have hFle : F ≤ eqF := by
        apply Subfield.closure_le.mpr
        intro z hz
        rcases Set.mem_insert_iff.mp hz with hz | hz
        · rw [hz]
          refine ⟨PaperI.Section4.le_henselizationFor F (PaperI.Section6.mem_rootRatField_left ϖ (L.constK θ)),
            L.ι.injective ?_⟩
          rw [hψ₂_ι]
          change L.ι (Φ (j ⟨ϖ, PaperI.Section6.mem_rootBaseVF_left L.hc ϖ (L.constK θ)⟩)) = autVF τ ϖ
          rw [hjϖ, TransportsAux.laurentSubst_single_one, map_mul, map_pow]
          exact Subtype.ext hτϖ.symm
        · rw [Set.mem_singleton_iff.mp hz]
          refine ⟨PaperI.Section4.le_henselizationFor F (PaperI.Section6.mem_rootRatField_right ϖ (L.constK θ)),
            L.ι.injective ?_⟩
          rw [hψ₂_ι]
          have hθE : L.constK θ ∈ E := PaperI.Section6.mem_rootField_self (L.constK θ)
          change L.ι (Φ (j ⟨L.constK θ, PaperI.Section6.rootField_le_rootBaseVF L.hc ϖ (L.constK θ) hθE⟩)) =
            autVF τ (L.constK θ)
          rw [hjC (L.constK θ) hθE, TransportsAux.laurentSubst_C]
          change L.constK (toK ⟨L.constK θ, hθE⟩) = autVF τ (L.constK θ)
          rw [htoK_spec]
          exact Subtype.ext hτθ.symm
      intro x
      exact (hFle x.property).choose_spec
    have hφF_val : ∀ x y : F,
        PaperI.Section3.ambientValuation (x : VFType (M := M)) ≤
          PaperI.Section3.ambientValuation (y : VFType (M := M)) ↔
          TransportsAux.laurentVal k (φF x) ≤ TransportsAux.laurentVal k (φF y) :=
      fun x y => hψ₂_val ⟨x, PaperI.Section4.le_henselizationFor F x.2⟩
        ⟨y, PaperI.Section4.le_henselizationFor F y.2⟩
    obtain ⟨ψ₀, _, huniq⟩ := hEP (LaurentSeries k) (WithZero (Multiplicative ℤ))
      (TransportsAux.laurentVal k)
      (TransportsAux.henselianLocalRing_laurentVal k) φF hφF_val
    have hψ₁_eq : ψ₁ = ψ₀ := huniq ψ₁ ⟨hψ₁_ext, hψ₁_val⟩
    have hψ₂_eq : ψ₂ = ψ₀ := huniq ψ₂ ⟨fun _ => rfl, hψ₂_val⟩
    have hψ_eq : ψ₂ (eBF a) = ψ₁ (eBF a) := by rw [hψ₂_eq, hψ₁_eq]
    have ha_ι : autVF τ a = L.ι (ψ₂ (eBF a)) := (hψ₂_ι (eBF a)).symm
    have hct : L.ctK (autVF τ a) ha = ct (ψ₂ (eBF a)) := by
      have ha' : (L.ι (ψ₂ (eBF a))).val ∈ (L.S.base : Set M) := by rwa [← ha_ι]
      have hcongr : L.ctK (autVF τ a) ha = L.ctK (L.ι (ψ₂ (eBF a))) ha' := by
        congr 1
      rw [hcongr]
      exact TransportsAux.ctK_ι_eq L (ψ₂ (eBF a)) ha'
    rw [hct, hψ_eq]
    change L.constK ((Φ (j (eBF.symm (eBF a)))).coeff 0) = _
    rw [eBF.symm_apply_apply, TransportsAux.laurentSubst_coeff_zero, htoK_spec]

end LaurentSetting

end Corollary

end SpecializingHK.PaperIII.Section4
