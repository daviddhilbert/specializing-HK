import SpecializingHK.PaperIII.Section3.Uniform
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Character evaluation on the convolution algebra of a local additive quotient. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Pointwise ENNReal

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2
open SpecializingHK.PaperII.Section5 (Psi)

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private abbrev LocalQuotient (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] := K ⧸ mmSub K

private theorem cast_out (x : LocalQuotient K) : (↑(Quotient.out x) : LocalQuotient K) = x :=
  Quotient.out_eq x

private theorem out_sub_mem (x : K) :
    Quotient.out (x : LocalQuotient K) - x ∈ maxIdeal K :=
  QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (x : LocalQuotient K))

private theorem out_value {A : Type} (f : K → A)
    (hf : ∀ x t, t ∈ maxIdeal K → f (x + t) = f x) (x : K) :
    f (Quotient.out (x : LocalQuotient K)) = f x := by
  calc
    _ = f (x + (Quotient.out (x : LocalQuotient K) - x)) := by rw [add_sub_cancel]
    _ = _ := hf x _ (out_sub_mem x)

private def quotientCharacter (ψ : AddChar K ℂ)
    (hψ : ∀ x ∈ maxIdeal K, ψ x = 1) : Multiplicative (LocalQuotient K) →* ℂ :=
  let hinv := fun x t ht => (ψ.map_add_eq_mul x t).trans (by rw [hψ t ht, mul_one])
  { toFun := fun a => ψ (Quotient.out a.toAdd)
    map_one' := (out_value ψ hinv 0).trans ψ.map_zero_eq_one
    map_mul' := by
      intro a b
      change ψ (Quotient.out (a.toAdd + b.toAdd)) =
        ψ (Quotient.out a.toAdd) * ψ (Quotient.out b.toAdd)
      rw [← ψ.map_add_eq_mul]
      have he : ((Quotient.out a.toAdd + Quotient.out b.toAdd : K) : LocalQuotient K) =
          a.toAdd + b.toAdd := by
        rw [QuotientAddGroup.mk_add, cast_out, cast_out]
      exact he ▸ out_value ψ hinv _ }

private def charEval (ψ : AddChar K ℂ) (hψ : ∀ x ∈ maxIdeal K, ψ x = 1) :
    AddMonoidAlgebra ℝ (LocalQuotient K) →ₐ[ℝ] ℂ :=
  AddMonoidAlgebra.lift ℝ ℂ (LocalQuotient K) (quotientCharacter ψ hψ)

private def localCoeffs (f : K → ℝ)
    (hs : (Function.support fun x : LocalQuotient K => f (Quotient.out x)).Finite) :
    AddMonoidAlgebra ℝ (LocalQuotient K) :=
  .ofCoeff (Finsupp.ofSupportFinite _ hs)

private theorem localCoeffs_apply {f : K → ℝ}
    {hs : (Function.support fun x : LocalQuotient K => f (Quotient.out x)).Finite}
    (x : LocalQuotient K) : (localCoeffs f hs).coeff x = f (Quotient.out x) := rfl

private theorem spPsi_eq_eval (f : K → ℝ)
    (hs : (Function.support fun x : LocalQuotient K => f (Quotient.out x)).Finite)
    {ψ : AddChar K ℂ} (hψ : ∀ x ∈ maxIdeal K, ψ x = 1) :
    spPsi f ψ = charEval ψ hψ (localCoeffs f hs) := by
  rw [charEval, AddMonoidAlgebra.lift_apply']
  change (∑ᶠ x : LocalQuotient K, _) =
    ∑ x ∈ (localCoeffs f hs).coeff.support, _
  rw [finsum_eq_sum_of_support_subset]
  · rfl
  · intro x hx
    apply Finsupp.mem_support_iff.mpr
    intro h
    exact hx (by simp [← localCoeffs_apply (hs := hs) x, h])

/-- The character sum vanishes on functions invariant under translation by the valuation ring. -/
theorem spPsi_eq_zero_of_invariant {f : K → ℝ}
    (hs : (Function.support fun x : K ⧸ mmSub K => f (Quotient.out x)).Finite)
    (hf : ∀ x t, t ∈ integers K → f (x + t) = f x)
    {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) :
    spPsi f ψ = 0 := by
  rw [spPsi_eq_eval f hs hψ.1]
  obtain ⟨t, ht, hne⟩ := hψ.2
  let a := localCoeffs f hs
  have hadd : AddMonoidAlgebra.single (t : LocalQuotient K) (1 : ℝ) * a = a := by
    apply AddMonoidAlgebra.ext
    ext x
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
    change f (Quotient.out (-(t : LocalQuotient K) + x)) = f (Quotient.out x)
    have he : ((Quotient.out x - t : K) : LocalQuotient K) = -(t : LocalQuotient K) + x := by
      rw [QuotientAddGroup.mk_sub, cast_out, sub_eq_neg_add]
    rw [← he]
    have hfinv : ∀ y z : K, z ∈ maxIdeal K → f (y + z) = f y :=
      fun y z hz => hf y z (show vL K z ≤ 1 from le_of_lt (show vL K z < 1 from hz))
    rw [out_value f hfinv, ← hf (Quotient.out x - t) t ht, sub_add_cancel]
  have heval := congrArg (charEval ψ hψ.1) hadd
  rw [map_mul, charEval, AddMonoidAlgebra.lift_single, one_smul] at heval
  have hq : quotientCharacter ψ hψ.1 (Multiplicative.ofAdd (t : LocalQuotient K)) = ψ t :=
    out_value ψ (fun x y hy => (ψ.map_add_eq_mul x y).trans (by rw [hψ.1 y hy, mul_one])) t
  rw [hq] at heval
  have hz : (ψ t - 1) * charEval ψ hψ.1 a = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]
    exact heval
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

/-- The normalized local convolution is the product in the group algebra. -/
theorem spPsi_eq_mul_of_convolution {f g h : K → ℝ}
    (hfs : (Function.support fun x : K ⧸ mmSub K => f (Quotient.out x)).Finite)
    (hgs : (Function.support fun x : K ⧸ mmSub K => g (Quotient.out x)).Finite)
    (hhs : (Function.support fun x : K ⧸ mmSub K => h (Quotient.out x)).Finite)
    (hgi : ∀ x t, t ∈ maxIdeal K → g (x + t) = g x)
    (hconv : ∀ x : K, h x = ∑ᶠ y : K ⧸ mmSub K, f (Quotient.out y) * g (x - Quotient.out y))
    {ψ : AddChar K ℂ} (hψ : ∀ x ∈ maxIdeal K, ψ x = 1) :
    spPsi h ψ = spPsi f ψ * spPsi g ψ := by
  simp only [spPsi_eq_eval _ hfs hψ, spPsi_eq_eval _ hgs hψ, spPsi_eq_eval _ hhs hψ, ← map_mul]
  congr 1
  apply AddMonoidAlgebra.ext
  ext x
  rw [AddMonoidAlgebra.coeff_mul_apply_left, localCoeffs_apply, hconv]
  change (∑ᶠ y : LocalQuotient K, _) = ∑ y ∈ (localCoeffs f hfs).coeff.support, _
  rw [finsum_eq_sum_of_support_subset]
  · apply Finset.sum_congr rfl
    intro y _
    have he : ((Quotient.out x - Quotient.out y : K) : LocalQuotient K) = -y + x := by
      rw [QuotientAddGroup.mk_sub, cast_out, cast_out, sub_eq_neg_add]
    change f (Quotient.out y) * g (Quotient.out x - Quotient.out y) =
      f (Quotient.out y) * g (Quotient.out (-y + x))
    rw [← he, out_value g hgi]
  · intro y hy
    apply Finsupp.mem_support_iff.mpr
    intro hy'
    exact hy (by simp [← localCoeffs_apply (hs := hfs) y, hy'])

/-- The local character sum is additive on functions of finite support modulo the maximal ideal. -/
theorem spPsi_add_of_finite {f g : K → ℝ}
    (hfs : (Function.support fun x : K ⧸ mmSub K => f (Quotient.out x)).Finite)
    (hgs : (Function.support fun x : K ⧸ mmSub K => g (Quotient.out x)).Finite)
    {ψ : AddChar K ℂ} (hψ : ∀ x ∈ maxIdeal K, ψ x = 1) :
    spPsi (fun x => f x + g x) ψ = spPsi f ψ + spPsi g ψ := by
  have hs : (Function.support fun x : K ⧸ mmSub K => f (Quotient.out x) + g (Quotient.out x)).Finite :=
    (hfs.union hgs).subset (by
      intro x
      contrapose!
      intro hx
      have hf : f (Quotient.out x) = 0 := by simpa using fun h => hx (Or.inl h)
      have hg : g (Quotient.out x) = 0 := by simpa using fun h => hx (Or.inr h)
      simp [hf, hg])
  simp only [spPsi_eq_eval _ hfs hψ, spPsi_eq_eval _ hgs hψ, spPsi_eq_eval (fun x => f x + g x) hs hψ, ← map_add]
  congr 1
  apply AddMonoidAlgebra.ext
  exact Finsupp.ext fun _ => rfl

/-- The characteristic function of the maximal ideal evaluates to one. -/
theorem spPsi_indicator_maxIdeal {ψ : AddChar K ℂ} (hψ : ∀ x ∈ maxIdeal K, ψ x = 1) :
    spPsi ((maxIdeal K).indicator (1 : K → ℝ)) ψ = 1 := by
  classical
  have he : (fun x : LocalQuotient K => (maxIdeal K).indicator (1 : K → ℝ) (Quotient.out x)) =
      fun x => if x = 0 then 1 else 0 := by
    funext x
    have hzero : Quotient.out x ∈ maxIdeal K ↔ x = 0 := by
      have h := (QuotientAddGroup.eq_zero_iff (N := mmSub K) (Quotient.out x)).symm
      rwa [cast_out] at h
    by_cases hx : x = 0
    · rw [Set.indicator_of_mem (hzero.mpr hx), ite_eq_left hx]
      rfl
    · rw [Set.indicator_of_notMem (mt hzero.mp hx), ite_eq_right hx]
  have hs : (Function.support fun x : LocalQuotient K =>
      (maxIdeal K).indicator (1 : K → ℝ) (Quotient.out x)).Finite := by
    rw [he]
    exact (Set.finite_singleton 0).subset (by intro x hx; by_contra h; exact hx (ite_eq_right h))
  rw [spPsi_eq_eval _ hs hψ, ← map_one (charEval ψ hψ)]
  congr 1
  apply AddMonoidAlgebra.ext
  ext x
  rw [localCoeffs_apply, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simpa only [eq_comm] using congrFun he x

private def localCoset (x : LocalQuotient K) : Set K := Quotient.out x +ᵥ maxIdeal K

private theorem mem_localCoset (x : LocalQuotient K) (y : K) :
    y ∈ localCoset x ↔ (y : LocalQuotient K) = x := by
  change y ∈ Quotient.out x +ᵥ maxIdeal K ↔ (y : LocalQuotient K) = x
  have he : (y : LocalQuotient K) = x ↔ y - Quotient.out x ∈ maxIdeal K :=
    (congrArg ((y : LocalQuotient K) = ·) (cast_out x).symm).to_iff.trans
      QuotientAddGroup.eq_iff_sub_mem
  rw [he]
  constructor
  · rintro ⟨t, ht, rfl⟩
    change (Quotient.out x + t) - Quotient.out x ∈ maxIdeal K
    rwa [add_sub_cancel_left]
  · intro hy
    exact ⟨y - Quotient.out x, hy, add_sub_cancel _ _⟩

/-- A function vanishing outside a compact set has finite support on the local quotient. -/
theorem localQuotient_support_finite {f : K → ℝ} {A : Set K}
    (hA : IsCompact A) (hf : Function.support f ⊆ A) :
    (Function.support fun x : K ⧸ mmSub K => f (Quotient.out x)).Finite := by
  have hcover : A ⊆ ⋃ x, localCoset x := fun y _ =>
    Set.mem_iUnion.mpr ⟨(y : LocalQuotient K), (mem_localCoset _ _).mpr rfl⟩
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover localCoset
    (fun x => (isOpen_maxIdeal K).vadd (Quotient.out x)) hcover
  apply s.finite_toSet.subset
  intro x hx
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (hs (hf hx))
  obtain ⟨hus, hu⟩ := Set.mem_iUnion.mp hu
  have hxu : x = u := (cast_out x).symm.trans ((mem_localCoset _ _).mp hu)
  exact hxu.symm ▸ (show u ∈ (s : Set _) from hus)

section Integration

open MeasureTheory

variable [MeasurableSpace K] [BorelSpace K]

/-- The local measure used in volume codes assigns measure one to each coset of the maximal ideal. -/
theorem integral_eq_finsum_quotient {f : K → ℝ}
    (hs : (Function.support fun x : K ⧸ mmSub K => f (Quotient.out x)).Finite)
    (hf : ∀ x t, t ∈ maxIdeal K → f (x + t) = f x) :
    (∫ x, f x ∂haar K) = ∑ᶠ x : K ⧸ mmSub K, f (Quotient.out x) := by
  classical
  let s := hs.toFinset
  let term (x : LocalQuotient K) := (localCoset x).indicator (fun _ => f (Quotient.out x))
  have hf' (x : K) : f x = ∑ y ∈ s, term y x := by
    have hterm (y : LocalQuotient K) : term y x =
        if y = (x : LocalQuotient K) then f (Quotient.out y) else 0 := by
      change (localCoset y).indicator (fun _ => f (Quotient.out y)) x = _
      by_cases h : y = (x : LocalQuotient K)
      · rw [ite_eq_left h, Set.indicator_of_mem ((mem_localCoset _ _).mpr h.symm)]
      · rw [ite_eq_right h, Set.indicator_of_notMem (mt (mem_localCoset _ _).mp (Ne.symm h))]
    simp only [hterm, Finset.sum_ite_eq', out_value f hf x]
    by_cases h : (x : LocalQuotient K) ∈ s
    · rw [ite_eq_left h]
    · have hzero : f x = 0 := by
        by_contra hx
        exact h (hs.mem_toFinset.mpr (by simpa only [Function.mem_support, out_value f hf x] using hx))
      rw [ite_eq_right h, hzero]
  have hmeas (x : LocalQuotient K) : MeasurableSet (localCoset x) :=
    ((isOpen_maxIdeal K).vadd (Quotient.out x)).measurableSet
  have hmass (x : LocalQuotient K) : haar K (localCoset x) = 1 :=
    (haar_vadd K (Quotient.out x) (maxIdeal K)).trans (haar_maxIdeal K)
  calc
    (∫ x, f x ∂haar K) = ∫ x, ∑ y ∈ s, term y x ∂haar K :=
      congrArg (fun g : K → ℝ => ∫ x, g x ∂haar K) (funext hf')
    _ = _ := by
      rw [integral_finsetSum s]
      · rw [finsum_eq_sum_of_support_subset _ (s := s)]
        · apply Finset.sum_congr rfl
          intro y _
          change (∫ x, (localCoset y).indicator (fun _ => f (Quotient.out y)) x ∂haar K) = _
          rw [integral_indicator_const _ (hmeas y), measureReal_def, hmass, ENNReal.toReal_one, one_smul]
        · exact fun y hy => hs.mem_toFinset.mpr hy
      · intro y _
        apply IntegrableOn.integrable_indicator _ (hmeas y)
        exact integrableOn_const (by rw [hmass]; exact ENNReal.one_ne_top)

end Integration

section Fibres

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2
open SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5.CertificateCodes

theorem paramFibreCode_isQF {p n k : ℕ} (c : VFCode p 0 (n + k)) (hc : c.IsQF) :
    (paramFibreCode c).IsQF :=
  ⟨hc.1.relabel (Sum.inl ∘ paramFibreVars p n k c.m),
    fun j => (hc.2 j).relabel (Sum.inl ∘ Sum.map (paramFibreVars p n k c.m) id)⟩

private theorem paramFibreVars_assign {M : Type} [LRV.Structure M] {p n k l : ℕ}
    (a : Fin p → VF M) (b : Fin n → VF M) (x : Fin k → VF M) (y : Fin l → M) :
    Sum.elim (vfAssign (Fin.append a b)) (Sum.elim (fun i => (x i).val) y) ∘
        paramFibreVars p n k l =
      Sum.elim (vfAssign a) (Sum.elim (fun i => (Fin.append b x i).val) y) := by
  funext u
  rcases u with (i | i) | (i | j)
  · simp [paramFibreVars, vfAssign]
  · exact i.elim0
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [paramFibreVars, vfAssign]
  · rfl

/-- Taking a fibre of a code agrees with taking the fibre of the object it realizes. -/
theorem paramFibreCode_realizes {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) (S : PaperBase M)
    {p n k : ℕ} (a : Fin p → VF M) (b : Fin n → VF M)
    (X : DiamondCategory.VFObject (S.base : Set M) (n + k))
    (c : VFCode p 0 (n + k))
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ (vfAssign a)
      (Corollary727.forgetMVF S.toGammaGroundContext hc X))
    (C : DiamondIntegral.Section3.GammaGroundContext M)
    (hC : Bounded.adjoinPt (S.base : Set M) b ⊆ (C.real : Set M)) :
    (paramFibreCode c).RealizesIn hc C.base ϖ (vfAssign (Fin.append a b))
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (Bounded.fibreObject X b))) := by
  refine ⟨hcX.arity, ?_, ?_⟩
  · intro x t
    refine (hcX.dom (Fin.append b x) t).trans ?_
    refine (congrArg (Holds ϖ c.dom)
      (paramFibreVars_assign a b x (fun j => (t j).val)).symm).to_iff.trans ?_
    exact (Formula.realize_relabel (M := Pointed M ϖ) (g := paramFibreVars p n k c.m) (φ := c.dom)).symm
  · intro w
    let wX : (Corollary727.forgetMVF S.toGammaGroundContext hc X).domain :=
      ⟨(Fin.append b w.val.1, w.val.2), w.property⟩
    obtain ⟨γ, hγ, hform⟩ := hcX.form wX
    refine ⟨γ, fun j => ?_, hform⟩
    obtain ⟨t, ht, hγj⟩ := hγ j
    refine ⟨t, fun t' ht' => ?_, hγj⟩
    have hass :
        Sum.elim
            (Sum.elim (vfAssign (Fin.append a b))
              (Sum.elim (fun i => (w.val.1 i).val)
                (fun j => (w.val.2 (Fin.cast hcX.arity.symm j)).val)))
            (fun _ : Fin 1 => t') ∘
          Sum.map (paramFibreVars p n k c.m) id =
        Sum.elim
          (Sum.elim (vfAssign a)
            (Sum.elim (fun i => (wX.val.1 i).val)
              (fun j => (wX.val.2 (Fin.cast hcX.arity.symm j)).val)))
          (fun _ : Fin 1 => t') := by
      funext u
      rcases u with u | u
      · exact congrFun (paramFibreVars_assign a b w.val.1
          (fun j => (w.val.2 (Fin.cast hcX.arity.symm j)).val)) u
      · rfl
    exact (Formula.realize_relabel (M := Pointed M ϖ)
      (g := Sum.map (paramFibreVars p n k c.m) id) (φ := (c.form.pres j).graph)).trans
      ((congrArg (Holds ϖ (c.form.pres j).graph) hass).to_iff.trans (ht t' ht'))

/-- Transport countable saturation across an isomorphism preserving the named point. -/
theorem aleph1Saturated_equiv {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (e : K ≃[LRV] U) {ϖ : K} (hsat : Aleph1Saturated ϖ) :
    Aleph1Saturated (e ϖ) := by
  intro A g hA p hp
  have transport (φ : LRVpt.Formula (A ⊕ Unit)) (x : K) :
      Holds (e ϖ) φ (Sum.elim g (fun _ => e x)) ↔
        Holds ϖ φ (Sum.elim (e.symm ∘ g) (fun _ => x)) := by
    have hv : e ∘ Sum.elim (e.symm ∘ g) (fun _ : Unit => x) =
        Sum.elim g (fun _ : Unit => e x) := by
      funext a
      cases a with
      | inl a => exact e.apply_symm_apply (g a)
      | inr a => rfl
    simpa only [hv] using holds_equiv e φ (Sum.elim (e.symm ∘ g) (fun _ => x))
  obtain ⟨x, hx⟩ := hsat A (e.symm ∘ g) hA p (by
    intro p₀ hfin hsub
    obtain ⟨y, hy⟩ := hp p₀ hfin hsub
    refine ⟨e.symm y, fun φ hφ => (transport φ _).mp ?_⟩
    rw [e.apply_symm_apply]
    exact hy φ hφ)
  exact ⟨e x, fun φ hφ => (transport φ x).mpr (hx φ hφ)⟩

/-- The assignment associated to a tuple of valued-field coordinates in a substructure. -/
def vfBaseAssign {M : Type} [LRV.Structure M] (B : LRV.Substructure M) {p : ℕ}
    (a : Fin p → VF M) (ha : ∀ j, (a j).val ∈ B) : Fin p ⊕ Fin 0 → B :=
  Sum.elim (fun j => ⟨(a j).val, ha j⟩) Fin.elim0

/-- Saturation gives a single certificate for a relation of all the fibres in a definable set. -/
theorem certifiedAt_fibreRelation (R : HenRealization) (hK : ModelsTheory R.basePt HEN0)
    (hsat : Aleph1Saturated R.basePt) {p n r : ℕ}
    (a : Fin p → VF R.M) (ha : ∀ j, (a j).val ∈ R.S.base)
    (δ : LRVpt.Formula (Fin (p + n) ⊕ Fin 0))
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (X : (j : Fin r) → DiamondCategory.VFObject (R.S.base : Set R.M) (n + k j))
    (c : (j : Fin r) → VFCode p 0 (n + k j)) (hcq : ∀ j, (c j).IsQF)
    (hcX : ∀ j, (c j).Realizes R (vfAssign a)
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc (X j)))
    (hrel : ∀ (b : Fin n → VF R.M) (hb : ∀ j, (b j).val ∈ R.S.base),
      Holds R.basePt δ (vfBaseAssign R.S.base (Fin.append a b)
        (Fin.addCases (fun j => by simpa only [Fin.append_left] using ha j)
          (fun j => by simpa only [Fin.append_right] using hb j))) →
      ∑ j, (ε j : Bounded.KRCD R.hc R.G (Bounded.adjoinPt (R.S.base : Set R.M) b)) *
        Bounded.valueAt R.hc R.G (X j) b = 0) :
    CertifiedAt (fun L u (_ : Fin 0 → L.RV) => ∀ b : Fin n → L.carrier,
      L.HoldsAt δ (Fin.append u b) Fin.elim0 →
      BridgeIdentity k ε (fun j => paramFibreCode (c j)) L (Fin.append u b) Fin.elim0)
      R.basePt (vfBaseAssign R.S.base a ha) := by
  let s := vfBaseAssign R.S.base a ha
  have hs : IsSorted s := ⟨fun j => (map_iVF R.S.base.subtype _).mp (a j).property, fun j => j.elim0⟩
  let δ' : LRVpt.Formula (Fin (p + n) ⊕ Fin (0 + 0)) := δ
  have hc := certifiedAt_forall (p' := n) (q' := 0)
    (BridgeIdentity k ε (fun j => paramFibreCode (c j))) δ' R.basePt hK hsat s hs (by
      intro t ht hδ
      let b : Fin n → VF R.M := fun j =>
        ⟨(t (Sum.inl j)).val, (map_iVF R.S.base.subtype _).mpr (ht.1 j)⟩
      have hb (j : Fin n) : (b j).val ∈ R.S.base := (t (Sum.inl j)).property
      have hab (j : Fin (p + n)) : ((Fin.append a b) j).val ∈ R.S.base := by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa only [Fin.append_left] using ha j
        · simpa only [Fin.append_right] using hb j
      have ht' : appendAssign s t = vfBaseAssign R.S.base (Fin.append a b) hab := by
        funext j
        rcases j with j | j
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
            apply Subtype.ext <;>
            simp [appendAssign, vfBaseAssign, s, b, Function.comp_def]
        · exact j.elim0
      have hsub : Bounded.adjoinPt (R.S.base : Set R.M) b ⊆ (R.S.base : Set R.M) := by
        refine Set.union_subset (fun _ hx => hx) ?_
        rintro _ ⟨j, rfl⟩
        exact hb j
      let D (j : Fin r) := Bounded.extObj hsub (Bounded.fibreObject (X j) b)
      have hsorted : IsSorted (appendAssign s t) := by
        refine ⟨fun j => ?_, fun j => j.elim0⟩
        rw [ht']
        exact (map_iVF R.S.base.subtype _).mp ((Fin.append a b) j).property
      refine bridgeCore R (appendAssign s t) hsorted k ε hε
        (fun j => paramFibreCode (c j)) (fun j => paramFibreCode_isQF (c j) (hcq j)) D ?_ ?_
      · intro j
        have he : Subtype.val ∘ appendAssign s t = vfAssign (Fin.append a b) := by
          rw [ht']
          funext u
          rcases u with i | i
          · rfl
          · exact i.elim0
        rw [he]
        exact paramFibreCode_realizes R.hc R.ϖ R.S a b (X j) (c j) (hcX j)
          R.S.toGammaGroundContext hsub
      · have h := hrel b hb (ht' ▸ hδ)
        have hm := congrArg (Bounded.baseChangeKRC R.hc R.G hsub) h
        simpa only [map_sum, map_mul, map_intCast, map_zero, Bounded.valueAt,
          Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls] using hm)
  obtain ⟨Θ, hΘ, hreal⟩ := hc
  refine ⟨Θ, fun L u v hΘL b hδ => ?_, hreal⟩
  have hv : Fin.append v Fin.elim0 = (Fin.elim0 : Fin 0 → L.RV) := funext fun i => i.elim0
  simpa only [hv] using hΘ L u v hΘL b Fin.elim0 (hv.symm ▸ hδ)

section Bounds

open scoped Matrix
open DiamondIntegral.Section2 (Gamma vfValue finiteValue)
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open private holds_qf_embedding from SpecializingHK.PaperIII.Section3.Bridge
open private holds_le ptValue_rv ptValue_var from SpecializingHK.PaperI.Section4.Transfer
open ACVFQE.Models.ConcreteValued (rvMap_eq le_inr)

private theorem exists_vf_lowerBound (R : HenRealization) {n : ℕ}
    (X : DiamondCategory.VFObject (R.S.base : Set R.M) n) :
    ∃ u : VF R.M, u.val ∈ R.S.base ∧
      ∀ w ∈ X.carrier.carrier, ∀ j, vfValue u ≤ vfValue (w.1 j) := by
  let S := fourierSetting R.hc R.S
  obtain ⟨γ, hγ, hX⟩ :=
    Bounded.exists_named_lower_bound R.hc R.S.model00 X (Bounded.gammaNamed_one R.hc _)
  have hγd : γ ∈ GammaDcl (S.C.base : Set R.M) :=
    ⟨raw_definableOver_sorted R.hc _ _ _ hγ (fun z hz i => by
      fin_cases i
      exact hz.choose), fun _ hz => hz.choose⟩
  have hγinv : Bounded.GammaNamed (S.C.base : Set R.M) γ⁻¹ :=
    (gammaDcl_inv hγd).1.raw_definable
  obtain ⟨u, hu, huS, _, huγ⟩ := S.exists_point_above γ⁻¹ hγinv
  refine ⟨u⁻¹, S.base_inv_mem u huS, fun w hw j => le_trans ?_ (hX w hw j)⟩
  change (γ⁻¹).val < (finiteValue u hu).val at huγ
  have h := inv_le_inv' (show γ⁻¹ ≤ finiteValue u hu from huγ.le)
  rw [inv_inv] at h
  rw [DiamondIntegral.Section2.vfValue_inv_finite _ hu]
  exact h

open private map_iRV map_iRv map_iLe from SpecializingHK.PaperIII.Section3.Bridge
open private isSorted_assign from SpecializingHK.PaperI.Section4.Compactness

private def supportVars (p k m : ℕ) :
    (Fin p ⊕ Fin 0) ⊕ (Fin (1 + k) ⊕ Fin m) →
      ((Fin p ⊕ Fin 0) ⊕ Unit) ⊕ (Fin (1 + k) ⊕ Fin m) :=
  fun v => match v with
    | Sum.inl x => Sum.inl (Sum.inl x)
    | Sum.inr x => Sum.inr x

private def supportBody {p k : ℕ} (c : VFCode p 0 (1 + k)) :
    LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ Unit) ⊕ (Fin (1 + k) ⊕ Fin c.m)) :=
  ((sortedFormula (1 + k) c.m).relabel Sum.inr ⊓
    c.dom.relabel (supportVars p k c.m)).imp
    (PtTerm.le (PtTerm.rv (Term.var (Sum.inl (Sum.inr ()))))
      (PtTerm.rv (Term.var (Sum.inr (Sum.inl 0)))))

private def supportFormula {p k : ℕ} (c : VFCode p 0 (1 + k)) :
    LRVpt.Formula (Fin p ⊕ Fin 0) :=
  ((PtTerm.isVF (Term.var (Sum.inr ()))) ⊓ (supportBody c).iAlls (Fin (1 + k) ⊕ Fin c.m)).iExs Unit

private theorem supportFormula_holds {K : Type} [LRV.Structure K] {pt : K} {p k : ℕ}
    (c : VFCode p 0 (1 + k)) (s : Fin p ⊕ Fin 0 → K) :
    Holds pt (supportFormula c) s ↔ ∃ u : K, iVF u ∧ ∀ v : Fin (1 + k) ⊕ Fin c.m → K,
      IsSorted v → Holds pt c.dom (Sum.elim s v) → iLe (iRv u) (iRv (v (Sum.inl 0))) := by
  have hbody (u : Unit → K) (v : Fin (1 + k) ⊕ Fin c.m → K) :
      Holds pt (supportBody c) (Sum.elim (Sum.elim s u) v) ↔
        (IsSorted v → Holds pt c.dom (Sum.elim s v) → iLe (iRv (u ())) (iRv (v (Sum.inl 0)))) := by
    have he : Sum.elim (Sum.elim s u) v ∘ supportVars p k c.m = Sum.elim s v :=
      funext fun z => by cases z <;> rfl
    change ((supportBody c).Realize (M := Pointed K pt) _) ↔ _
    rw [supportBody, Formula.realize_imp, Formula.realize_inf, Formula.realize_relabel,
      Formula.realize_relabel, he, Sum.elim_comp_inr]
    change (Holds pt (sortedFormula (1 + k) c.m) v ∧ Holds pt c.dom (Sum.elim s v) →
      Holds pt _ (Sum.elim (Sum.elim s u) v)) ↔ _
    rw [holds_sortedFormula, holds_le, ptValue_rv, ptValue_rv, ptValue_var, ptValue_var]
    exact and_imp
  change ((supportFormula c).Realize (M := Pointed K pt) s) ↔ _
  have hVF (u : Unit → K) :
      Holds pt (PtTerm.isVF (Term.var (Sum.inr ()))) (Sum.elim s u) ↔ iVF (u ()) :=
    Formula.realize_rel₁ (L := LRVpt) (M := Pointed K pt)
      (R := Sum.inl Rel.memVF) (t := Term.var (Sum.inr ()))
  rw [supportFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨hvf, hall⟩ := Formula.realize_inf.mp hu
    exact ⟨u (), (hVF u).mp hvf, fun v => (hbody u v).mp (Formula.realize_iAlls.mp hall v)⟩
  · rintro ⟨u, hvf, hall⟩
    exact ⟨fun _ => u, Formula.realize_inf.mpr
      ⟨(hVF _).mpr hvf, Formula.realize_iAlls.mpr fun v => (hbody _ v).mpr (hall v)⟩⟩

/-- A code realized by a bounded object has fibre volumes of finite support modulo the maximal
ideal, as certified by the first-order existence of a bound on its first coordinate. -/
theorem certifiedAt_fibreSupport (R : HenRealization) {p k : ℕ}
    (a : Fin p → VF R.M) (ha : ∀ j, (a j).val ∈ R.S.base)
    (X : DiamondCategory.VFObject (R.S.base : Set R.M) (1 + k)) (c : VFCode p 0 (1 + k))
    (hcq : c.IsQF) (hcX : c.Realizes R (vfAssign a)
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc X)) :
    CertifiedAt (fun L m (_ : Fin 0 → L.RV) =>
      (Function.support fun x : L.carrier ⧸ mmSub L.carrier =>
        ((paramFibreCode c).volL L (Fin.append m ![Quotient.out x]) Fin.elim0).toReal).Finite)
      R.basePt (vfBaseAssign R.S.base a ha) := by
  refine ⟨supportFormula c, ?_, ?_⟩
  · intro L m z hz
    obtain ⟨u, hsort, hu⟩ := (supportFormula_holds c (L.assign m z)).mp hz
    obtain ⟨b, rfl⟩ := ACVFQE.Models.ConcreteValued.of_vf (vL L.carrier) _ hsort
    refine localQuotient_support_finite
      (f := fun d => ((paramFibreCode c).volL L (Fin.append m ![d]) Fin.elim0).toReal)
      (IsNonarchimedeanLocalField.isCompact_closedBall L.carrier (vL L.carrier b)) ?_
    intro d hd
    change vL L.carrier d ≤ vL L.carrier b
    by_contra hdb
    apply hd
    have hvol : (paramFibreCode c).volL L (Fin.append m ![d]) Fin.elim0 = 0 := by
      rw [VFCode.volL]
      trans ∑' _ : Fin c.m → L.RV, (0 : ℝ≥0∞)
      · apply tsum_congr
        intro t
        have hset : (paramFibreCode c).fibreL L (Fin.append m ![d]) Fin.elim0 t = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          let v := L.assign (Fin.append ![d] x) t
          have hv : IsSorted v := isSorted_assign L _ _
          have hx' : Holds L.pt c.dom (Sum.elim (L.assign m z) v) := by
            change Holds L.pt (c.dom.relabel (paramFibreVars p 1 k c.m)) _ at hx
            rw [AffineAux.holds_relabel] at hx
            have he :
                (paramFibreCode c).assignL L (Fin.append m ![d]) Fin.elim0 x t ∘
                  paramFibreVars p 1 k c.m = Sum.elim (L.assign m z) v := by
              funext i
              rcases i with (i | i) | (i | i)
              · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign]
              · exact i.elim0
              · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
                  simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, v]
              · rfl
            rwa [he] at hx
          have hb := hu v hv hx'
          change iLe (iRv (Sum.inl b)) (iRv (Sum.inl d)) at hb
          rw [rvMap_eq, rvMap_eq, le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv] at hb
          exact hdb hb
        rw [hset, MeasureTheory.setLIntegral_empty]
      · simp
    change ((paramFibreCode c).volL L (Fin.append m ![d]) Fin.elim0).toReal = 0
    rw [hvol, ENNReal.toReal_zero]
  · obtain ⟨u, hu, huX⟩ := exists_vf_lowerBound R X
    refine (supportFormula_holds c _).mpr ⟨⟨u.val, hu⟩,
      (map_iVF R.S.base.subtype _).mp u.property, fun v hv hd => ?_⟩
    let x : Fin (1 + k) → VF R.M := fun i =>
      ⟨(v (Sum.inl i)).val, (map_iVF R.S.base.subtype _).mpr (hv.1 i)⟩
    let t : Fin c.m → DiamondIntegral.Section2.RVInfinity R.M := fun j =>
      ⟨(v (Sum.inr j)).val, (map_iRV R.S.base.subtype _).mpr (hv.2 j)⟩
    have hd' := (holds_qf_embedding R.S.base.subtype
      (show R.S.base.subtype R.basePt = R.ϖ from rfl) hcq.1 _).mpr hd
    have he : R.S.base.subtype ∘ Sum.elim (vfBaseAssign R.S.base a ha) v =
        Sum.elim (vfAssign a) (Sum.elim (fun i => (x i).val) (fun i => (t i).val)) := by
      funext j
      rcases j with (j | j) | (j | j)
      · rfl
      · exact j.elim0
      · rfl
      · rfl
    rw [he] at hd'
    have hx := (hcX.dom x t).mpr hd'
    have hval := (Bounded.VExpr.le_iff_iLe _ _).mp (huX _ hx 0)
    apply (map_iLe R.S.base.subtype _ _).mp
    rw [map_iRv, map_iRv]
    exact hval

end Bounds

section ValuationNeighborhood

open FourierSection3.Bdd
open private maxFormula intFormula holds_plain pointed_max_qf pointed_le_qf
  local_maxFormula local_intFormula realize_maxFormula realize_intFormula
  from SpecializingHK.PaperI.Section5.Objects
open private holds_qf_embedding from SpecializingHK.PaperIII.Section3.Bridge

/-- Formulas for the maximal ideal and the valuation ring, indexed by the closed-ball flag. -/
def neighborhoodFormula (closed : Bool) : LRVpt.Formula Unit :=
  if closed then incl.onFormula (intFormula ()) else incl.onFormula (maxFormula ())

def localNeighborhood (closed : Bool) (L : PointedLocalField) : Set L.carrier :=
  if closed then integers L.carrier else maxIdeal L.carrier

def ambientNeighborhood (closed : Bool) (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] :
    Set (VF M) :=
  if closed then ooSet else mmSet

theorem neighborhoodFormula_local (closed : Bool) (L : PointedLocalField) (x : L.carrier) :
    Holds L.pt (neighborhoodFormula closed) (fun _ => Sum.inl x) ↔ x ∈ localNeighborhood closed L := by
  cases closed
  · exact (holds_plain L.pt _ _).trans (local_maxFormula L () _ x rfl)
  · exact (holds_plain L.pt _ _).trans (local_intFormula L () _ x rfl)

theorem neighborhoodFormula_base (closed : Bool) (R : HenRealization)
    (x : VF R.M) (hx : x.val ∈ R.S.base) :
    Holds R.basePt (neighborhoodFormula closed) (fun _ => ⟨x.val, hx⟩) ↔
      x ∈ ambientNeighborhood closed R.M := by
  have hq : (neighborhoodFormula closed).IsQF := by
    cases closed
    · exact pointed_max_qf ()
    · exact pointed_le_qf _ _
  refine ((holds_qf_embedding R.S.base.subtype (show R.S.base.subtype R.basePt = R.ϖ from rfl) hq _).symm).trans ?_
  cases closed
  · exact (holds_plain R.ϖ _ _).trans (realize_maxFormula () _ x rfl)
  · exact (holds_plain R.ϖ _ _).trans (realize_intFormula () _ x rfl)

end ValuationNeighborhood

end Fibres

end SpecializingHK.PaperIII.Section3
