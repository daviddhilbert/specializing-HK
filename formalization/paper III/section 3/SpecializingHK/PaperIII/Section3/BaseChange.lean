import SpecializingHK.PaperIII.Section3.Ultra

/-!
# Paper III, §3.1: base change

For bases `𝕊 ⊆ 𝕊'` (Fourier-ACVF settings `S₁`, `S₂` over the same model and canonical structure, with
`S₁.C.base ⊆ S₂.C.base`; no finiteness condition), the same objects and representatives give (Fourier-ACVF's
`baseChange`, `baseChangeKRC`, `Fun.bc`, `funBc`, `omegaBc`, `kccBc`, `ifnBc`):

1. a homomorphism of graded rings `K^⋄_𝕊 → K^⋄_{𝕊'}` sending `u` to `u`, hence `KRC_𝕊 → KRC_{𝕊'}`;
2. a homomorphism of rings `fn(VFⁿ, KRC)_𝕊 → fn(VFⁿ, KRC)_{𝕊'}`, whose value at `a` is the image of the value under
   `KRC_{𝕊⟨a⟩} → KRC_{𝕊'⟨a⟩}`; it commutes with integrals and fibre integrals, keeps functions on `A` (bounded
   support) and invariance under `𝔐` or `𝒪`;
3. a ring homomorphism `KCC_𝕊 → KCC_{𝕊'}` extending the one on `KRC` and sending `exp(a)` to `exp(a)`;
4. a homomorphism `fn(VFⁿ, KCC)_𝕊 → fn(VFⁿ, KCC)_{𝕊'}` commuting with integrals and products.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3

section BaseChange

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem baseChange_degCoaction {hc : CanonicalStructure.IsCanonical (M := M)}
    {S T : Set M} (hST : S ⊆ T) (x : Bounded.KD hc (ModelValueGroup M) S) :
    Bounded.degCoaction hc (ModelValueGroup M) T (Bounded.baseChange hc (ModelValueGroup M) hST x) =
      (Bounded.degCoaction hc (ModelValueGroup M) S x).map
        (Bounded.baseChange hc (ModelValueGroup M) hST) := by
  have h : (Bounded.degCoaction hc (ModelValueGroup M) T).comp
        (Bounded.baseChange hc (ModelValueGroup M) hST) =
      (Polynomial.mapRingHom (Bounded.baseChange hc (ModelValueGroup M) hST)).comp
        (Bounded.degCoaction hc (ModelValueGroup M) S) := by
    apply DiamondIntegral.Section7.DiamondRing.hom_ext
    intro k A
    show Bounded.degCoaction hc (ModelValueGroup M) T
        (Bounded.baseChange hc (ModelValueGroup M) hST (Bounded.cls hc A)) =
      (Bounded.degCoaction hc (ModelValueGroup M) S (Bounded.cls hc A)).map
        (Bounded.baseChange hc (ModelValueGroup M) hST)
    rw [Bounded.baseChange_cls, Bounded.degCoaction_cls, Bounded.degCoaction_cls,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Bounded.baseChange_cls]
  exact congrArg (fun F : _ →+* _ => F x) h

private theorem baseChange_isHomogeneous {hc : CanonicalStructure.IsCanonical (M := M)}
    {S T : Set M} (hST : S ⊆ T) {k : ℕ} {x : Bounded.KD hc (ModelValueGroup M) S}
    (hx : Bounded.IsHomogeneous hc (ModelValueGroup M) k x) :
    Bounded.IsHomogeneous hc (ModelValueGroup M) k
      (Bounded.baseChange hc (ModelValueGroup M) hST x) := by
  rw [Bounded.IsHomogeneous, baseChange_degCoaction, hx,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]

private theorem funBc_eq_settingBc {S₁ S₂ : Setting M}
    (h : (S₁.C.base : Set M) ⊆ (S₂.C.base : Set M)) {n : ℕ} (f : S₁.Fun n) :
    funBc S₁ S₂ h f = Setting.Fun.bc h f := by
  refine Setting.Fun.ext fun y => ?_
  rw [funBc_value, Setting.Fun.bc_value]

private theorem settingBc_add {S₁ S₂ : Setting M}
    (h : (S₁.C.base : Set M) ⊆ (S₂.C.base : Set M)) {n : ℕ} (f g : S₁.Fun n) :
    Setting.Fun.bc h (f + g) = Setting.Fun.bc h f + Setting.Fun.bc h g := by
  refine Setting.Fun.ext fun y => ?_
  rw [Setting.Fun.bc_value, Setting.Fun.value_add, Setting.Fun.value_add,
    Setting.Fun.bc_value, Setting.Fun.bc_value, map_add]

private theorem settingBc_mul {S₁ S₂ : Setting M}
    (h : (S₁.C.base : Set M) ⊆ (S₂.C.base : Set M)) {n : ℕ} (f g : S₁.Fun n) :
    Setting.Fun.bc h (f * g) = Setting.Fun.bc h f * Setting.Fun.bc h g := by
  refine Setting.Fun.ext fun y => ?_
  rw [Setting.Fun.bc_value, Setting.Fun.value_mul, Setting.Fun.value_mul,
    Setting.Fun.bc_value, Setting.Fun.bc_value, map_mul]

private theorem settingBc_pint {S₁ S₂ : Setting M}
    (h : (S₁.C.base : Set M) ⊆ (S₂.C.base : Set M)) {n m : ℕ} (f : S₁.Fun (n + m)) :
    Setting.Fun.pint S₂ (Setting.Fun.bc h f) = Setting.Fun.bc h (Setting.Fun.pint S₁ f) := by
  rw [← funBc_eq_settingBc h f, ← funBc_eq_settingBc h (Setting.Fun.pint S₁ f)]
  exact (FourierSection4.Bdd.funBc_pint h f).symm

private theorem settingBc_insideOn {S₁ S₂ : Setting M}
    (h : (S₁.C.base : Set M) ⊆ (S₂.C.base : Set M)) {n : ℕ}
    {A : Set (Fin n → VF M)} {f : S₁.Fun n} (hf : Setting.Fun.InsideOn S₁ A f) :
    Setting.Fun.InsideOn S₂ A (Setting.Fun.bc h f) := by
  obtain ⟨R, hR, rfl⟩ := hf
  refine ⟨Setting.bcRep h R, ⟨fun Y hY => ?_, fun Y hY => ?_⟩, rfl⟩
  · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
    intro a ha
    rw [Setting.bcHom, Setting.fibre_extObj, Bounded.extObj_carrier]
    exact hR.1 X hX a ha
  · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
    intro a ha
    rw [Setting.bcHom, Setting.fibre_extObj, Bounded.extObj_carrier]
    exact hR.2 X hX a ha

private theorem funBc_ecFun {S₁ S₂ : Setting M}
    (h : (S₁.C.base : Set M) ⊆ (S₂.C.base : Set M))
    (a : VF M) (ha : a.val ∈ (S₁.C.base : Set M)) :
    funBc S₁ S₂ h (ecFun S₁ a ha) = ecFun S₂ a (h ha) := by
  refine Setting.Fun.ext fun x => ?_
  rw [funBc_value]
  by_cases hx : x 0 - a ∈ mmSet
  · rw [ecFun_value_mem a ha x hx, ecFun_value_mem a (h ha) x hx, map_one]
  · rw [ecFun_value_not_mem a ha x hx, ecFun_value_not_mem a (h ha) x hx, map_zero]

private theorem kccBc_kccExp {S₁ S₂ : Setting M}
    (h : (S₁.C.base : Set M) ⊆ (S₂.C.base : Set M))
    (a : VF M) (ha : a.val ∈ (S₁.C.base : Set M)) :
    FourierSection5.Bdd.kccBc h (kccExp S₁ a ha) = kccExp S₂ a (h ha) := by
  rw [kccExp, kccExp, FourierSection5.Bdd.kccBc_mk]
  exact congrArg (Ideal.Quotient.mk (fnVOIdeal S₂)) (Subtype.ext (funBc_ecFun h a ha))

/-- **Base change**, items (1)–(4) of the paragraph "Base change" of §3.1. -/
theorem base_change (S₁ S₂ : Setting M) (hhc : S₁.hc = S₂.hc)
    (h : (S₁.C.base : Set M) ⊆ (S₂.C.base : Set M)) :
    -- (1) graded, `u ↦ u`, `KRC`
    (∀ {k : ℕ} (X : DiamondCategory.VFObject (M := M) (S₁.C.base : Set M) k),
      Bounded.baseChange S₁.hc (ModelValueGroup M) h (Bounded.cls S₁.hc X) =
        Bounded.cls S₁.hc (Bounded.extObj h X)) ∧
    (∀ (k : ℕ) (x : Bounded.KD S₁.hc (ModelValueGroup M) (S₁.C.base : Set M)),
      Bounded.IsHomogeneous S₁.hc (ModelValueGroup M) k x →
        Bounded.IsHomogeneous S₁.hc (ModelValueGroup M) k
          (Bounded.baseChange S₁.hc (ModelValueGroup M) h x)) ∧
    Bounded.baseChange S₁.hc (ModelValueGroup M) h (Bounded.uD S₁.hc (ModelValueGroup M) _) =
      Bounded.uD S₁.hc (ModelValueGroup M) _ ∧
    (∀ x, Bounded.baseChangeKRC S₁.hc (ModelValueGroup M) h (Bounded.toKRC S₁.hc (ModelValueGroup M) _ x) =
      Bounded.toKRC S₁.hc (ModelValueGroup M) _ (Bounded.baseChange S₁.hc (ModelValueGroup M) h x)) ∧
    -- (2) functions with values in `KRC`
    (∀ {n : ℕ} (f : S₁.Fun n) (y : Fin n → VF M),
      Setting.Fun.value S₂ (Setting.Fun.bc h f) y =
        Bounded.baseChangeKRC S₁.hc (ModelValueGroup M) (Setting.adjoinPt_mono_base h y)
          (Setting.Fun.value S₁ f y)) ∧
    (∀ {n : ℕ} (f g : S₁.Fun n), Setting.Fun.bc h (f + g) = Setting.Fun.bc h f + Setting.Fun.bc h g ∧
      Setting.Fun.bc h (f * g) = Setting.Fun.bc h f * Setting.Fun.bc h g) ∧
    (∀ {n : ℕ} (f : S₁.Fun n), Setting.Fun.integral S₂ (Setting.Fun.bc h f) =
      Bounded.baseChangeKRC S₁.hc (ModelValueGroup M) h (Setting.Fun.integral S₁ f)) ∧
    (∀ {n m : ℕ} (f : S₁.Fun (n + m)),
      Setting.Fun.pint S₂ (Setting.Fun.bc h f) = Setting.Fun.bc h (Setting.Fun.pint S₁ f)) ∧
    (∀ {n : ℕ} (A : Set (Fin n → VF M)) (f : S₁.Fun n), Setting.Fun.InsideOn S₁ A f →
      Setting.Fun.InsideOn S₂ A (Setting.Fun.bc h f)) ∧
    (∀ (W : Set (VF M)) (f : S₁.Fun 1), Inv S₁ W f → Inv S₂ W (funBc S₁ S₂ h f)) ∧
    -- (3) `KCC`
    (∀ c : KR S₁, FourierSection5.Bdd.kccBc h (toKCC S₁ c) =
      toKCC S₂ (Bounded.baseChangeKRC S₁.hc (ModelValueGroup M) h c)) ∧
    (∀ (a : VF M) (ha : a.val ∈ (S₁.C.base : Set M)),
      FourierSection5.Bdd.kccBc h (kccExp S₁ a ha) = kccExp S₂ a (h ha)) ∧
    -- (4) functions with values in `KCC`
    (∀ {n : ℕ} (f : IFn S₁ n), integralIFn S₂ n (FourierSection4.Bdd.ifnBc h f) =
      FourierSection5.Bdd.kccBc h (integralIFn S₁ n f)) ∧
    (∀ {n : ℕ} (f g : IFn S₁ n),
      FourierSection4.Bdd.ifnBc h (FourierSection4.Bdd.mulIFn S₁ n f g) =
        FourierSection4.Bdd.mulIFn S₂ n (FourierSection4.Bdd.ifnBc h f) (FourierSection4.Bdd.ifnBc h g)) := by
  have _ := hhc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ X
    exact Bounded.baseChange_cls S₁.hc (ModelValueGroup M) h X
  · intro k x hx
    exact baseChange_isHomogeneous h hx
  · exact Bounded.baseChange_uD S₁.hc (ModelValueGroup M) h
  · exact Bounded.baseChangeKRC_toKRC S₁.hc (ModelValueGroup M) h
  · intro _ f y
    exact Setting.Fun.bc_value h f y
  · intro _ f g
    exact ⟨settingBc_add h f g, settingBc_mul h f g⟩
  · intro _ f
    exact Setting.Fun.integral_bc h f
  · intro _ _ f
    exact settingBc_pint h f
  · intro _ A f hf
    exact settingBc_insideOn h hf
  · intro W f hf
    exact funBc_inv h hf
  · intro c
    exact FourierSection5.Bdd.kccBc_toKCC h c
  · intro a ha
    exact kccBc_kccExp h a ha
  · intro _ f
    exact FourierSection5.Bdd.integralIFn_ifnBc h f
  · intro _ f g
    exact FourierSection5.Bdd.ifnBc_mulIFn h f g

end BaseChange

end SpecializingHK.PaperIII.Section3
