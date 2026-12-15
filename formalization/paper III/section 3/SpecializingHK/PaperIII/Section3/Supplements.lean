import SpecializingHK.PaperIII.Section3.Schwartz
import SpecializingHK.PaperIII.Section3.BaseChange

/-!
# Paper III, Section 3: further results of the running text

* `diamond_class_bdd`: two objects of `μVF^⋄[k]` with the same class in `K^⋄_𝕊` have the same class in
  `K^b μVF[k]_𝕊` (§3.1, after Forey–Yin's Corollary 6.23);
* `base_change_objects`, `base_change_kcc`: the remaining parts of the paragraph "Base change": objects, isomorphisms,
  products and the empty object, the normalized convolution and `fn(A, KCC)`;
* `krcSign`, `sp_other_root`: the sentence after Proposition 3.1 (the other square root `√u ↦ -q_L^{1/2}` gives
  `sp ∘ ι`, `ι(x √u⁻ᵏ) = (-1)^k x √u⁻ᵏ`);
* `proposition_3_2_2_half`: the case `δ = -v(ϖ)/2` of Proposition 3.2 (2);
* `proposition_3_5_5_hom`, `proposition_3_5_5_slices`: Proposition 3.5 (5) as a homomorphism of rings without unit
  on `fn(A, KCC)`, and the finiteness of the character sums uniformly in `a`;
* `proposition_3_6_1_radii`: Proposition 3.6 (1) for given radii `α, β ∈ Γ(𝕊_ϖ) ⊗ ℚ` of a representative.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF vfValue Gamma)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi)

/-! ### Diamond classes and bounded classes -/

section Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)] (S : PaperBase M)

/-- **§3.1**: objects of `μVF^⋄[k]` with the same class in `K^⋄_𝕊` have the same class in `K^b μVF[k]_𝕊`. -/
theorem diamond_class_bdd {k : ℕ} (X Y : DiamondCategory.VFObject (S.base : Set M) k)
    (h : (Bounded.cls hc X : KD hc (S.base : Set M)) = Bounded.cls hc Y) :
    bddKClass hc modelValued_compatible S (diamondBddObj hc modelValued_compatible S X) =
      bddKClass hc modelValued_compatible S (diamondBddObj hc modelValued_compatible S Y) := by
  apply degreeHom_injective hc modelValued_compatible S k
  rw [degreeHom_class, degreeHom_class, ← diamondToBdd_ringClass, ← diamondToBdd_ringClass]
  have h' := congrArg (toDiamond hc S) h
  simpa only [toDiamond, Bounded.toKVF_cls] using congrArg (diamondToBdd hc modelValued_compatible S) h'

end Bdd

/-! ### Base change: objects and `KCC` -/

section BaseChange

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **Base change of objects**: an object or a morphism over `𝕊` is one over `𝕊'`; disjoint unions (the empty
object, restrictions and complements) and products are the same over both bases. -/
theorem base_change_objects (hc : CanonicalStructure.IsCanonical (M := M)) {T T' : Set M} (h : T ⊆ T') :
    (∀ {k l : ℕ} (A : DiamondCategory.VFObject (M := M) T k) (B : DiamondCategory.VFObject (M := M) T l),
      Bounded.extObj h (DiamondProduct.VFObject.product hc A B) =
        DiamondProduct.VFObject.product hc (Bounded.extObj h A) (Bounded.extObj h B)) ∧
    (∀ k : ℕ, Bounded.extObj h (DiamondGrothendieck.emptyObject (S := T) hc k) =
      DiamondGrothendieck.emptyObject (S := T') hc k) ∧
    Bounded.extObj h (Bounded.pointObject hc T) = Bounded.pointObject hc T' ∧
    (∀ {k : ℕ} (A B : DiamondCategory.VFObject (M := M) T k),
      DiamondCategory.Isomorphic (ModelValueGroup M) A B →
        DiamondCategory.Isomorphic (ModelValueGroup M) (Bounded.extObj h A) (Bounded.extObj h B)) := by
  refine ⟨fun A B => Bounded.extend_product hc h A B, Bounded.extend_empty hc h,
    Bounded.extend_point hc h, fun _ _ hAB => Bounded.isomorphic_ext h (ModelValueGroup M) hAB⟩

/-- **Base change of `KCC` and of `fn(A, KCC)`**: the map on `fn^b(Ω)` is a ring homomorphism for the normalized
convolution, given by the base change of the functions; it maps `fn(A, KCC)` into `fn(A, KCC)` and is additive. -/
theorem base_change_kcc (S₁ S₂ : Setting M) (h : (S₁.C.base : Set M) ⊆ (S₂.C.base : Set M)) :
    (∀ Φ Ψ : FnOmega S₁, FourierSection5.Bdd.omegaBc h (Φ * Ψ) =
      FourierSection5.Bdd.omegaBc h Φ * FourierSection5.Bdd.omegaBc h Ψ) ∧
    (∀ Φ : FnOmega S₁, (FourierSection5.Bdd.omegaBc h Φ).1 = funBc S₁ S₂ h Φ.1) ∧
    (∀ {n : ℕ} (A : Set (Fin n → VF M)) (f : IFn S₁ n), f ∈ ifnAKCC S₁ n A →
      FourierSection4.Bdd.ifnBc h f ∈ ifnAKCC S₂ n A) ∧
    (∀ {n : ℕ} (f g : IFn S₁ n),
      FourierSection4.Bdd.ifnBc h (f + g) = FourierSection4.Bdd.ifnBc h f + FourierSection4.Bdd.ifnBc h g) := by
  refine ⟨map_mul (FourierSection5.Bdd.omegaBc h), fun _ => rfl, ?_, ?_⟩
  · intro n A f hf
    obtain ⟨F, hF, rfl⟩ := mem_ifnA.mp hf
    change FourierSection4.Bdd.ifnBc h (Submodule.Quotient.mk F) ∈ ifnA S₂ n A
    rw [FourierSection4.Bdd.ifnBc_mk]
    refine mem_ifnA.mpr ⟨FourierSection4.Bdd.irepBc h F, ?_, rfl⟩
    intro d a ha
    change Setting.Fun.value S₂ (funBc S₁ S₂ h F.1) (Fin.append d a) = 0
    rw [funBc_value, hF d a ha, map_zero]
  · intro n f g
    exact FourierSection4.Bdd.ifnBc_add h f g

end BaseChange

/-! ### The other square root -/

section Sign

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) (T : Set M)

/-- The sign invariant `[𝐗] ↦ (-1)^k [𝐗]` for `𝐗` of degree `k`. -/
def signInvariant :
    DiamondRing.RingInvariant (ModelValueGroup M) hc (Bounded.pointObject hc T) (KD hc T) where
  value k X := (-1) ^ k * Bounded.cls hc X
  unit := by
    show (-1 : KD hc T) ^ 0 * Bounded.cls hc _ = 1
    rw [pow_zero, one_mul]
    exact DiamondRing.ringClass_one _ hc _
  product k l A B := by
    show (-1 : KD hc T) ^ (k + l) * Bounded.cls hc _ = ((-1) ^ k * Bounded.cls hc A) * ((-1) ^ l * Bounded.cls hc B)
    have h1 : Bounded.cls hc (DiamondProduct.VFObject.product hc A B) =
        (Bounded.cls hc A * Bounded.cls hc B : KD hc T) := DiamondRing.ringClass_product _ hc _ A B
    rw [h1, pow_add]
    ring
  iso k A B h := by
    show (-1 : KD hc T) ^ k * Bounded.cls hc A = (-1) ^ k * Bounded.cls hc B
    rw [show (Bounded.cls hc A : KD hc T) = Bounded.cls hc B from DiamondRing.ringClass_iso _ hc _ h]
  empty k := by
    show (-1 : KD hc T) ^ k * Bounded.cls hc _ = 0
    rw [show (Bounded.cls hc (DiamondGrothendieck.emptyObject (S := T) hc k) : KD hc T) = 0 from
      DiamondRing.ringClass_empty _ hc _ k, mul_zero]
  scissor k U X hX hP := by
    show (-1 : KD hc T) ^ k * Bounded.cls hc _ + (-1) ^ k * Bounded.cls hc _ = (-1) ^ k * Bounded.cls hc U
    rw [← mul_add]
    exact congrArg _ (DiamondRing.ringClass_scissor (ModelValueGroup M) hc (Bounded.pointObject hc T) U X hX hP)

private theorem sign_lift_cls {k : ℕ} (X : DiamondCategory.VFObject T k) :
    DiamondRing.lift (signInvariant hc T) (Bounded.cls hc X) =
      (-1 : KD hc T) ^ k * Bounded.cls hc X :=
  DiamondRing.lift_ringClass _ X

theorem sign_uD :
    Bounded.toKRC hc (ModelValueGroup M) T
      (DiamondRing.lift (signInvariant hc T) (Bounded.uD hc (ModelValueGroup M) T)) = 1 := by
  have hsign : DiamondRing.lift (signInvariant hc T) (Bounded.uD hc (ModelValueGroup M) T) =
      Bounded.uD hc (ModelValueGroup M) T := by
    rw [Bounded.uD, Bounded.c0, Bounded.o0, Bounded.cD, Bounded.oD, map_mul, sign_lift_cls, sign_lift_cls]
    simp only [pow_one, neg_one_mul, neg_mul_neg]
  rw [hsign]
  exact Bounded.dehom_u _

/-- **The involution `ι` of `KRC`**, `x √u⁻ᵏ ↦ (-1)^k x √u⁻ᵏ`. -/
def krcSign : KRC hc T →+* KRC hc T :=
  Bounded.Dehom.lift _ ((Bounded.toKRC hc (ModelValueGroup M) T).comp (DiamondRing.lift (signInvariant hc T)))
    (sign_uD hc T)

section Pointed

variable [CharZero (VF M)] (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M)
  (hS : S.base = pointedBase hc ϖ) (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

/-- **The sentence after Proposition 3.1**: the other square root, `√u ↦ -q_L^{1/2}`, gives the ring homomorphism
`KRC_{𝕊_ϖ} → ℝ^𝔏/𝔉` with `[𝐗] √u⁻ᵏ ↦ (-q_L^{-1/2})^k vol_L(𝐗)`, and it is `sp ∘ ι`. -/
theorem sp_other_root :
    ∃ sp' : KRC hc (S.base : Set M) →+* Filter.Germ largeP ℝ,
      (∀ {k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) k) (c : VFCode 0 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
          (Corollary727.forgetMVF S.toGammaGroundContext hc X) →
        sp' (Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc X)) =
          ↑(fun L : PointedLocalField =>
            (-qInvSqrt L.carrier) ^ k * (c.volL L Fin.elim0 Fin.elim0).toReal)) ∧
      sp' = (sp hc ϖ hU S hS hhens).comp (krcSign hc (S.base : Set M)) := by
  let sp' := sp hc ϖ hU S hS hhens
  let toK := Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M)
  let sign := DiamondRing.lift (signInvariant hc (S.base : Set M))
  have hu : (sp'.comp (toK.comp sign)) (Bounded.uD hc (ModelValueGroup M) (S.base : Set M)) = 1 := by
    rw [RingHom.comp_apply, RingHom.comp_apply, sign_uD, map_one]
  let spNeg := Bounded.Dehom.lift _ (sp'.comp (toK.comp sign)) hu
  refine ⟨spNeg, ?_, ?_⟩
  · intro k X c hcq hcX
    change sp' (toK (DiamondRing.lift (signInvariant hc (S.base : Set M)) (Bounded.cls hc X))) = _
    rw [sign_lift_cls, map_mul, map_pow, map_neg, map_one, map_mul, map_pow, map_neg, map_one]
    rw [(sp_cls hc ϖ hU S hS hhens X c hcq hcX).2]
    apply congrArg (fun f : PointedLocalField → ℝ => (f : Filter.Germ largeP ℝ))
    funext L
    rw [neg_eq_neg_one_mul, mul_pow, mul_assoc]
    rfl
  · apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Bounded.dehom_surjective _ x
    rfl

end Pointed

end Sign

/-! ### Proposition 3.2 (2), `δ = -v(ϖ)/2` -/

section Half

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)
  (ϖv : VF M) (hϖv : ϖv.val = ϖ) (hϖ0 : ϖv ≠ 0)

/-- **Proposition 3.2 (2), `δ = -v(ϖ)/2`**: `sp(𝐜_δ 𝐨_δ⁻¹)` is `1` if `e` is odd and `q_L` if `e` is even. -/
theorem proposition_3_2_2_half (δ : Gamma M) (hδ : δ ^ (2 : ℤ) = vϖ ϖv hϖ0 ^ (-1 : ℤ)) :
    let hδN := gammaNamed_ratRadius hc ϖ hU S hS ϖv hϖv hϖ0 (-1) 2 (by norm_num) δ (by exact_mod_cast hδ)
    let toK := Bounded.toKRC hc (ModelValueGroup M) (S.base : Set M)
    ∃ ho : IsUnit (toK (Bounded.oD hc (ModelValueGroup M) hδN)),
      sp hc ϖ hU S hS hhens (toK (Bounded.cD hc (ModelValueGroup M) hδN) * ↑ho.unit⁻¹) =
        ↑(fun L : PointedLocalField => if Even (eL L) then ((L.q : ℕ) : ℝ) else 1) := by
  obtain ⟨_, _, ho, _, h⟩ :=
    proposition_3_2_2 hc ϖ hU S hS hhens ϖv hϖv hϖ0 (-1) 2 (by norm_num) δ (by exact_mod_cast hδ)
  refine ⟨ho, h.trans ?_⟩
  apply congrArg (fun f : PointedLocalField → ℝ => (f : Filter.Germ largeP ℝ))
  funext L
  have hEven : ((2 : ℕ) : ℤ) ∣ (-1 : ℤ) * eL L ↔ Even (eL L) := by
    change (2 : ℤ) ∣ (-1 : ℤ) * eL L ↔ Even (eL L)
    rw [neg_one_mul, dvd_neg, even_iff_two_dvd]
  simp only [hEven]

end Half

/-! ### Proposition 3.5 (5) as a homomorphism; uniform finiteness -/

section KCC5

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

/-- The triples `(L, ψ, a)` with `ψ ∈ Ψ_L` and `a ∈ A(L)`, for `A` given by the code `α`. -/
def TriplesA {n : ℕ} (α : LRVpt.Formula (Fin n ⊕ Fin 0)) : Type 1 :=
  {x : Σ y : CharPair, Fin n → y.1.carrier // x.1.1.HoldsAt α x.2 Fin.elim0}

/-- The filter on the triples generated by `{(L, ψ, a) | p_L > N}`. -/
def largeTA {n : ℕ} (α : LRVpt.Formula (Fin n ⊕ Fin 0)) : Filter (TriplesA α) :=
  Filter.comap (fun x : TriplesA α => x.1.1.1) largeP

theorem mulIFn_mem_ifnAKCC {n : ℕ} (A : Set (Fin n → VF M)) (f g : IFn (fourierSetting hc S) n)
    (hf : f ∈ ifnAKCC (fourierSetting hc S) n A) :
    FourierSection4.Bdd.mulIFn (fourierSetting hc S) n f g ∈ ifnAKCC (fourierSetting hc S) n A := by
  obtain ⟨F, hF, rfl⟩ := mem_ifnA.mp hf
  obtain ⟨G, rfl⟩ := Submodule.Quotient.mk_surjective (irepO (fourierSetting hc S) n) g
  rw [FourierSection4.Bdd.mulIFn_mk]
  refine mem_ifnA.mpr ⟨FourierSection4.Bdd.mulIRep F G, ?_, rfl⟩
  intro d x hx
  apply value_zero_of_lastSlice (F := FourierSection4.Bdd.mulFun (fourierSetting hc S) F.1 G.1)
  rw [FourierSection4.Bdd.lastSlice_mulFun, lastSlice_zero_of_value (fun d => hF d x hx),
    starFun_zero_right]

private theorem eventually_largeTA_of_bound {n : ℕ} {α : LRVpt.Formula (Fin n ⊕ Fin 0)}
    {P : TriplesA α → Prop} (N : ℕ) (hN : ∀ x, N < x.1.1.1.p → P x) :
    ∀ᶠ x in largeTA α, P x :=
  (((eventually_largeP_iff _).mpr ⟨N, fun _ h => h⟩).comap
    (fun x : TriplesA α => x.1.1.1)).mono hN

private theorem finite_ball_cosets (L : PointedLocalField) (γ : ℤ) :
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

private theorem eventually_locC_add {n : ℕ}
    (R R' : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (ψ : AddChar L.carrier ℂ)
      (a : Fin n → L.carrier),
      locC hc ϖ hU S hS (R.add R') L ψ a =
        locC hc ϖ hU S hS R L ψ a + locC hc ϖ hU S hS R' L ψ a := by
  obtain ⟨m, N, hN⟩ := KCCAux.support_radius_spec hc ϖ hU S hS R
  obtain ⟨m', N', hN'⟩ := KCCAux.support_radius_spec hc ϖ hU S hS R'
  refine ⟨max N N', fun L hL ψ a => ?_⟩
  have finite_support (T : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (k : ℤ)
      (hT : ∀ b : Fin (1 + n) → L.carrier,
        (∃ i, ¬ (((k * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i))) →
          repLocal hc ϖ hU S hS T L b = 0) :
      (Function.support fun d : L.carrier ⧸ mmSub L.carrier =>
        (repLocal hc ϖ hU S hS T L (Fin.append ![Quotient.out d] a) : ℂ) * ψ (Quotient.out d)).Finite := by
    refine (finite_ball_cosets L (k * eL L)).subset fun d hd => ?_
    by_contra h
    rw [Set.mem_ofPred_eq] at h
    have hzero := hT (Fin.append ![Quotient.out d] a)
      ⟨Fin.castAdd n 0, by simpa only [Fin.append_left, Matrix.cons_val_zero] using h⟩
    exact hd (by simp [hzero])
  simp only [locC, KCCAux.repLocal_add, Complex.ofReal_add, add_mul]
  exact finsum_add_distrib (finite_support R m (hN L ((le_max_left _ _).trans_lt hL)))
    (finite_support R' m' (hN' L ((le_max_right _ _).trans_lt hL)))

include hhens in
/-- **Proposition 3.5 (5), the homomorphism**: `f ↦ (f_{L,ψ})` is an additive map
`fn(A, KCC) → ℂ^{triples}/𝔉`, given on representatives by `locC`, which is multiplicative for the products of values
(`mulIFn`); so it is a homomorphism of rings without unit. -/
theorem proposition_3_5_5_hom {n : ℕ} (α : LRVpt.Formula (Fin n ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin n → VF M)) (hA : A = {a | Holds ϖ α (vfAssign a)}) :
    ∃ Φ : ifnAKCC (fourierSetting hc S) n A →+ Filter.Germ (largeTA α) ℂ,
      (∀ (f : ifnAKCC (fourierSetting hc S) n A) (F : IRep (fourierSetting hc S) n)
        (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)),
        Quotient.mk _ R = F.1 → (Submodule.Quotient.mk F : IFn (fourierSetting hc S) n) = f →
        Φ f = ↑(fun x : TriplesA α =>
          locC hc ϖ hU S hS R x.1.1.1 (x.1.1.2 : AddChar x.1.1.1.carrier ℂ) x.1.2)) ∧
      ∀ f g : ifnAKCC (fourierSetting hc S) n A,
        Φ ⟨FourierSection4.Bdd.mulIFn (fourierSetting hc S) n f g,
          mulIFn_mem_ifnAKCC hc S A f g f.2⟩ = Φ f * Φ g := by
  let Sf := fourierSetting hc S
  let H := ifnAKCC Sf n A
  obtain ⟨spC, hspC, _, _⟩ := proposition_3_5_4 hc ϖ hU S hS hhens
  obtain ⟨hcongr, hmul, _⟩ := proposition_3_5_5 hc ϖ hU S hS α hα A hA spC hspC
  let Fout (f : H) : IRep Sf n := Quotient.out (f : IFn Sf n)
  let Rout (f : H) : Bounded.Rep (M := M) (S.base : Set M) (1 + n) := Quotient.out (Fout f).1
  have hFout (f : H) : (Submodule.Quotient.mk (Fout f) : IFn Sf n) = f :=
    Quotient.out_eq (f : IFn Sf n)
  have hRout (f : H) : Quotient.mk _ (Rout f) = (Fout f).1 := Quotient.out_eq _
  let germ (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) : Filter.Germ (largeTA α) ℂ :=
    ↑(fun x : TriplesA α => locC hc ϖ hU S hS R x.1.1.1 x.1.1.2.1 x.1.2)
  have hgerm (f : H) (F : IRep Sf n) (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
      (hR : Quotient.mk _ R = F.1) (hF : (Submodule.Quotient.mk F : IFn Sf n) = f) :
      germ (Rout f) = germ R := by
    obtain ⟨N, hN⟩ := hcongr (Fout f) F (Rout f) R (hRout f) hR ((hFout f).trans hF.symm)
    exact Filter.Germ.coe_eq.mpr (eventually_largeTA_of_bound N
      (fun x hx => hN x.1.1.1 hx x.1.1.2.1 x.1.1.2.2 x.1.2 x.2))
  have hadd (f g : H) :
      germ (Rout (f + g)) = germ (Rout f) + germ (Rout g) := by
    have hR : (Quotient.mk _ ((Rout f).add (Rout g)) : Sf.Fun (1 + n)) =
        (Fout f + Fout g).1 :=
      congrArg₂ (fun (x y : Sf.Fun (1 + n)) => x + y) (hRout f) (hRout g)
    have hF : (Submodule.Quotient.mk (Fout f + Fout g) : IFn Sf n) = (f + g : H) := by
      rw [Submodule.Quotient.mk_add, hFout, hFout]
      rfl
    rw [hgerm (f + g) (Fout f + Fout g) ((Rout f).add (Rout g)) hR hF]
    obtain ⟨N, hN⟩ := eventually_locC_add hc ϖ hU S hS (Rout f) (Rout g)
    exact Filter.Germ.coe_eq.mpr (eventually_largeTA_of_bound N
      (fun x hx => hN x.1.1.1 hx x.1.1.2.1 x.1.2))
  let Φ : H →+ Filter.Germ (largeTA α) ℂ := AddMonoidHom.mk' (fun f => germ (Rout f)) hadd
  refine ⟨Φ, hgerm, fun f g => ?_⟩
  let fg : H := ⟨FourierSection4.Bdd.mulIFn Sf n f g, mulIFn_mem_ifnAKCC hc S A f g f.2⟩
  have hF : (Submodule.Quotient.mk (Fout fg) : IFn Sf n) =
      FourierSection4.Bdd.mulIFn Sf n (Submodule.Quotient.mk (Fout f)) (Submodule.Quotient.mk (Fout g)) := by
    rw [hFout, hFout, hFout]
  obtain ⟨N, hN⟩ := hmul (Fout f) (Fout g) (Fout fg) (Rout f) (Rout g) (Rout fg)
    (hRout f) (hRout g) (hRout fg) hF
  exact Filter.Germ.coe_eq.mpr (eventually_largeTA_of_bound N
    (fun x hx => hN x.1.1.1 hx x.1.1.2.1 x.1.1.2.2 x.1.2))

/-- **Proposition 3.5 (5), finiteness**: for a representative `F` of a function with values in `KCC`, the slices
`d ↦ F_L(d, a)` are invariant under `𝔪_L` and vanish outside one ball `𝔬(0, m v(ϖ))(L)`, for `p_L` large, uniformly in
`a`; so the sums defining `f_{L,ψ}(a)` are finite. -/
theorem proposition_3_5_5_slices {n : ℕ} (F : IRep (fourierSetting hc S) n)
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (hR : Quotient.mk _ R = F.1) :
    ∃ m : ℤ, ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
      (∀ d e : L.carrier, e ∈ maxIdeal L.carrier →
        repLocal hc ϖ hU S hS R L (Fin.append ![d + e] a) = repLocal hc ϖ hU S hS R L (Fin.append ![d] a)) ∧
      (∀ d : L.carrier, ¬ (((m * eL L : ℤ) : WithTop ℤ) < ord L.carrier d) →
        repLocal hc ϖ hU S hS R L (Fin.append ![d] a) = 0) := by
  obtain ⟨N₁, hN₁⟩ := KCCAux.firstInv_mm_spec hc ϖ hU S hS R (hR.symm ▸ F.2)
  obtain ⟨m, N₂, hN₂⟩ := KCCAux.support_radius_spec hc ϖ hU S hS R
  refine ⟨m, max N₁ N₂, fun L hL a => ⟨fun d e he => ?_, fun d hd => ?_⟩⟩
  · exact hN₁ L ((le_max_left _ _).trans_lt hL) d e a he
  · exact hN₂ L ((le_max_right _ _).trans_lt hL) _
      ⟨Fin.castAdd n 0, by simpa only [Fin.append_left, Matrix.cons_val_zero] using hd⟩

end KCC5

/-! ### Proposition 3.6 (1) with given radii -/

section Radii

open SpecialTransformations.Section3 SpecialTransformations.Section4 SchwartzAux
open scoped Matrix

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)
  (ϖv : VF M) (hϖv : ϖv.val = ϖ) (hϖ0 : ϖv ≠ 0)

private def vfPowTerm {A : Type} (t : LRVpt.Term A) : ℕ → LRVpt.Term A
  | 0 => Term.func (Sum.inl Fn.vfOne) Fin.elim0
  | j + 1 => Term.func (Sum.inl Fn.vfMul) ![vfPowTerm t j, t]

private theorem realize_vfPowTerm {K U A : Type} [Monoid K] [LRV.Structure U]
    (point : U) (z : A → U) (pack : K → U)
    (hone : SpecialTransformations.Milestone0.Transfer.iVFOne = pack 1)
    (hmul : ∀ x y, iVFMul (pack x) (pack y) = pack (x * y))
    (t : LRVpt.Term A) (x : K) (ht : t.realize (M := Pointed U point) z = pack x) :
    ∀ s, (vfPowTerm t s).realize (M := Pointed U point) z = pack (x ^ s)
  | 0 => by
      rw [pow_zero]
      change Structure.funMap (L := LRV) (M := U) Fn.vfOne _ = pack 1
      exact (congrArg (Structure.funMap (L := LRV) (M := U) Fn.vfOne)
        (Subsingleton.elim _ (Fin.elim0 : Fin 0 → U))).trans hone
  | j + 1 => by
      refine (Term.realize_functions_apply₂ (M := Pointed U point) (f := Sum.inl Fn.vfMul)
        (t₁ := vfPowTerm t j) (t₂ := t) (v := z)).trans ?_
      change iVFMul ((vfPowTerm t j).realize (M := Pointed U point) z)
        (t.realize (M := Pointed U point) z) = _
      rw [realize_vfPowTerm point z pack hone hmul t x ht j, ht, hmul, pow_succ]

private def ratPolyFormula {k n : ℕ} (I : Fin n → Fin k) (r : ℤ) (s : ℕ) :
    LRVpt.Formula (Fin k ⊕ Fin 0) :=
  Formula.iInf fun i : Fin n => ∼(PtTerm.le
    (PtTerm.rv (vfPowTerm (Term.var (Sum.inl (I i))) s)) (ptRVZPow (PtTerm.rv tPt) r))

private theorem ratPolyFormula_isQF {k n : ℕ} (I : Fin n → Fin k) (r : ℤ) (s : ℕ) :
    (ratPolyFormula I r s).IsQF := by
  let φ : Fin n → LRVpt.Formula (Fin k ⊕ Fin 0) := fun i => ∼(PtTerm.le
    (PtTerm.rv (vfPowTerm (Term.var (Sum.inl (I i))) s)) (ptRVZPow (PtTerm.rv tPt) r))
  have h (xs : List (Fin n)) : ((xs.map φ).foldr (· ⊓ ·) ⊤).IsQF := by
    induction xs with
    | nil => exact BoundedFormula.IsQF.top
    | cons i xs ih => exact (BoundedFormula.IsAtomic.rel _ _).isQF.not.inf ih
  unfold ratPolyFormula Formula.iInf BoundedFormula.iInf
  exact h _

private theorem holds_ratPolyFormula {K U : Type} [Monoid K] [LRV.Structure U]
    (point : U) (pack : K → U)
    (hone : SpecialTransformations.Milestone0.Transfer.iVFOne = pack 1)
    (hmul : ∀ x y, iVFMul (pack x) (pack y) = pack (x * y))
    {k n : ℕ} (I : Fin n → Fin k) (r : ℤ) (s : ℕ) (x : Fin k → K) :
    Holds point (ratPolyFormula I r s) (Sum.elim (pack ∘ x) Fin.elim0) ↔
      ∀ i, Holds point (SchwartzAux.openDiscFormula1 r)
        (Sum.elim (fun _ : Fin 1 => pack (x (I i) ^ s)) Fin.elim0) := by
  unfold ratPolyFormula Holds
  rw [Formula.realize_iInf]
  refine forall_congr' fun i => ?_
  unfold SchwartzAux.openDiscFormula1
  rw [Formula.realize_not, Formula.realize_not,
    SchwartzAux.realize_ptLe', SchwartzAux.realize_ptLe',
    SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV']
  rw [realize_vfPowTerm point _ pack hone hmul _ (x (I i)) rfl s]
  have hsize {A B : Type} (z : A → Pointed U point) (w : B → Pointed U point) :
      ∀ j : ℕ, ((ptRVPow (PtTerm.rv tPt) j).realize (M := Pointed U point) z : U) =
        ((ptRVPow (PtTerm.rv tPt) j).realize (M := Pointed U point) w : U) := by
    intro j
    induction j with
    | zero =>
      exact (SchwartzAux.realize_ptRVOne' z).trans (SchwartzAux.realize_ptRVOne' w).symm
    | succ j ih =>
      simp only [ptRVPow, SchwartzAux.realize_ptRVMul', SchwartzAux.realize_ptRV',
        SchwartzAux.realize_ptTPt']
      exact congrArg (fun q : U => iRVMul q (iRv point)) ih
  have hr {A B : Type} (z : A → Pointed U point) (w : B → Pointed U point) :
      ((ptRVZPow (PtTerm.rv tPt) r).realize (M := Pointed U point) z : U) =
        ((ptRVZPow (PtTerm.rv tPt) r).realize (M := Pointed U point) w : U) := by
    cases r with
    | ofNat j => exact hsize z w j
    | negSucc j =>
      simp only [ptRVZPow, SchwartzAux.realize_ptRVInv']
      exact congrArg iRVInvFn (hsize z w (j + 1))
  rw [hr]
  rfl

omit [CharZero (VF M)] in
include hU hϖv in
private theorem holds_ratPolyFormula_model {k n : ℕ}
    (I : Fin n → Fin k) (r : ℤ) (s : ℕ) (hs : 1 ≤ s) (δ : Gamma M)
    (hδ : δ ^ (s : ℤ) = vϖ ϖv hϖ0 ^ r) (x : Fin k → VF M) :
    Holds ϖ (ratPolyFormula I r s) (vfAssign x) ↔ ∀ i, δ.val < vfValue (x (I i)) := by
  have hone : SpecialTransformations.Milestone0.Transfer.iVFOne = ((1 : VF M)).val := rfl
  have hmul (a b : VF M) : iVFMul a.val b.val = (a * b).val := rfl
  have hpt : SchwartzAux.ptVF ϖ hU = ϖv := Subtype.ext hϖv.symm
  have hptval : SchwartzAux.ptVal ϖ hU = vϖ ϖv hϖ0 := by
    unfold SchwartzAux.ptVal vϖ
    simp only [hpt]
  rw [show vfAssign x = Sum.elim (Subtype.val ∘ x) Fin.elim0 from rfl,
    holds_ratPolyFormula (K := VF M) ϖ Subtype.val hone hmul]
  refine forall_congr' fun i => ?_
  have hz : Sum.elim (fun _ : Fin 1 => (x (I i) ^ s).val) Fin.elim0 =
      vfAssign ![x (I i) ^ s] := by
    funext j
    rcases j with j | j
    · rw [Fin.eq_zero j]
      rfl
    · exact j.elim0
  rw [hz, SchwartzAux.holds_openDiscFormula1_model ϖ hU, hptval, ← hδ, zpow_natCast]
  by_cases hx : x (I i) = 0
  · rw [hx, zero_pow (by omega : s ≠ 0)]
    rw [(DiamondIntegral.Section2.vfValue_eq_infinity_iff (0 : VF M)).mpr rfl]
    exact ⟨fun _ => lt_of_le_of_ne (Values.le_infinity _) δ.property,
      fun _ => lt_of_le_of_ne (Values.le_infinity _) (δ ^ s).property⟩
  · let γ := DiamondIntegral.Section2.finiteValue (x (I i)) hx
    have hval : vfValue (x (I i) ^ s) = (γ ^ s).val := by
      change Values.vfValueHom (x (I i) ^ s) = _
      rw [map_pow, gamma_val_pow]
      rfl
    rw [hval]
    exact gamma_pow_lt_iff hs δ γ

private theorem holds_ratPolyFormula_local (L : PointedLocalField) {k n : ℕ}
    (I : Fin n → Fin k) (r : ℤ) (s : ℕ) (hs : 1 ≤ s) (x : Fin k → L.carrier) :
    L.HoldsAt (ratPolyFormula I r s) x Fin.elim0 ↔
      ∀ i, x (I i) = 0 ∨ ((r * eL L : ℚ) / s : ℚ) < (ordZ L.carrier (x (I i)) : ℚ) := by
  have hz (x : Fin k → L.carrier) : L.assign x Fin.elim0 =
      Sum.elim (Sum.inl ∘ x) Fin.elim0 := by
    funext j
    rcases j with j | j
    · rfl
    · exact j.elim0
  change Holds L.pt (ratPolyFormula I r s) (L.assign x Fin.elim0) ↔ _
  rw [hz, holds_ratPolyFormula L.pt Sum.inl
    (ACVFQE.Models.ConcreteValued.vfOne_eq (vL L.carrier))
    (ACVFQE.Models.ConcreteValued.vfMul_eq (vL L.carrier))]
  refine forall_congr' fun i => ?_
  have hz' : Sum.elim (fun _ : Fin 1 => Sum.inl (x (I i) ^ s)) Fin.elim0 =
      L.assign ![x (I i) ^ s] Fin.elim0 := by
    funext j
    rcases j with j | j
    · rw [Fin.eq_zero j]
      rfl
    · exact j.elim0
  rw [hz']
  change L.HoldsAt (SchwartzAux.openDiscFormula1 r) ![x (I i) ^ s] Fin.elim0 ↔ _
  rw [SchwartzAux.holdsAt_openDiscFormula1_local]
  by_cases hx : x (I i) = 0
  · rw [hx, zero_pow (by omega : s ≠ 0), ord_zero]
    exact iff_of_true (WithTop.coe_lt_top _) (Or.inl rfl)
  · rw [or_iff_right hx, ord_of_ne_zero (pow_ne_zero s hx), WithTop.coe_lt_coe, ordZ_pow]
    have hspos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
    rw [div_lt_iff₀ hspos, mul_comm (ordZ L.carrier (x (I i)) : ℚ) (s : ℚ)]
    exact_mod_cast Iff.rfl

include hU hS in
private theorem repLocal_translate_inv_on {k r : ℕ} (I : Fin r → Fin k)
    (R : Bounded.Rep (M := M) (S.base : Set M) k) (m : ℤ)
    (φ : LRVpt.Formula (Fin (k + r) ⊕ Fin 0)) (hφ : φ.IsQF)
    (hinv : ∀ (a : Fin k → VF M) (b : Fin r → VF M),
      Holds ϖ φ (vfAssign (Fin.append a b)) →
        Agr hc (R.value hc (ModelValueGroup M) a)
          (R.value hc (ModelValueGroup M) (a + embedVec I b))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (a : Fin k → L.carrier) (b : Fin r → L.carrier),
        (∀ l, ((m * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b l)) →
          L.HoldsAt φ (Fin.append a b) Fin.elim0 →
          repLocal hc ϖ hU S hS R L (a + embedVec I b) = repLocal hc ϖ hU S hS R L a := by
  let Sf := fourierSetting hc S
  let Rdisc := polyDiscRep hc ϖ hU S hS r m
  let R1 := prodRep Sf R Rdisc
  let Mat : Matrix (Fin (k + r)) (Fin (k + r)) (VF M) := shearEmbedMatrix I
  let ML : ∀ L : PointedLocalField, Matrix (Fin (k + r)) (Fin (k + r)) L.carrier :=
    fun _ => shearEmbedMatrix I
  have hMat : ∀ i j, (Mat i j).val ∈ (S.base : Set M) := by
    intro i j
    simp only [Mat, shearEmbedMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      split_ifs
      · exact Sf.one_mem_base
      · exact Sf.zero_mem_base
    · simp only [Matrix.fromBlocks_apply₁₂]
      split_ifs
      · exact Sf.neg_one_mem_base
      · exact Sf.zero_mem_base
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact Sf.zero_mem_base
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs
      · exact Sf.one_mem_base
      · exact Sf.zero_mem_base
  have hdet : Mat.det ≠ 0 := by
    rw [show Mat.det = 1 from shearEmbedMatrix_det I]
    exact one_ne_zero
  have hML : ∀ i j, IsSpecOf ϖ (Mat i j) (fun L => ML L i j) := by
    intro i j
    simp only [Mat, ML, shearEmbedMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      split_ifs
      · exact isSpecOf_one ϖ
      · exact isSpecOf_zero ϖ
    · simp only [Matrix.fromBlocks_apply₁₂]
      split_ifs
      · exact isSpecOf_neg_one ϖ
      · exact isSpecOf_zero ϖ
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact isSpecOf_zero ϖ
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs
      · exact isSpecOf_one ϖ
      · exact isSpecOf_zero ϖ
  let w : Fin (k + r) → VF M := 0
  have hw : ∀ j, (w j).val ∈ (S.base : Set M) := fun _ => Sf.zero_mem_base
  have hwL : ∀ j, IsSpecOf ϖ (w j) (fun _ => (0 : _)) := fun _ => isSpecOf_zero ϖ
  let τ := Sf.affineTransport Mat hMat hdet w hw
  have hτ_pt (a : Fin k → VF M) (b : Fin r → VF M) :
      τ.pt (Fin.append a b) = Fin.append (a + embedVec I b) b := by
    have hmul := Sf.affineTransport_pt Mat hMat hdet w hw (Fin.append a b)
    simp only [w, add_zero] at hmul
    have hmul' : Mat *ᵥ Fin.append (a + embedVec I b) b = Fin.append a b := by
      dsimp only [Mat]
      rw [shearEmbedMatrix_mulVec, add_sub_cancel_right]
    have hinj : Function.Injective (Mat.mulVec) := by
      have hu : IsUnit Mat.det := isUnit_iff_ne_zero.mpr hdet
      intro x y hxy
      have h := congrArg (Mat⁻¹.mulVec) hxy
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using h
    exact hinj (hmul.trans hmul'.symm)
  let R2 := Bounded.Rep.push τ R1
  have hR12 (p : Fin (k + r) → VF M) (hp : Holds ϖ φ (vfAssign p)) :
      R2.value hc (ModelValueGroup M) p = R1.value hc (ModelValueGroup M) p := by
    obtain ⟨a, b, rfl⟩ := exists_append p
    have hpush : Agr hc (R2.value hc (ModelValueGroup M) (Fin.append a b))
        (R1.value hc (ModelValueGroup M) (Fin.append (a + embedVec I b) b)) := by
      rw [← hτ_pt a b]
      exact Bounded.Rep.value_push hc (ModelValueGroup M) τ R1 (Fin.append a b)
    have hv1 : R1.value hc (ModelValueGroup M) (Fin.append a b) =
        Bounded.baseChangeKRC hc (ModelValueGroup M) (adjoinPt_append_left (S := (Sf.C.base : Set M)) a b)
          (Bounded.Rep.value (S := (Sf.C.base : Set M)) hc (ModelValueGroup M) R a) *
        Bounded.baseChangeKRC hc (ModelValueGroup M) (adjoinPt_append_right (S := (Sf.C.base : Set M)) a b)
          (Bounded.Rep.value (S := (Sf.C.base : Set M)) hc (ModelValueGroup M) Rdisc b) :=
      prodRep_value Sf R Rdisc a b
    have hv2 : R1.value hc (ModelValueGroup M) (Fin.append (a + embedVec I b) b) =
        Bounded.baseChangeKRC hc (ModelValueGroup M) (adjoinPt_append_left (S := (Sf.C.base : Set M)) (a + embedVec I b) b)
          (Bounded.Rep.value (S := (Sf.C.base : Set M)) hc (ModelValueGroup M) R (a + embedVec I b)) *
        Bounded.baseChangeKRC hc (ModelValueGroup M) (adjoinPt_append_right (S := (Sf.C.base : Set M)) (a + embedVec I b) b)
          (Bounded.Rep.value (S := (Sf.C.base : Set M)) hc (ModelValueGroup M) Rdisc b) :=
      prodRep_value Sf R Rdisc (a + embedVec I b) b
    by_cases hb : ∀ l, (SchwartzAux.ptVal ϖ hU ^ m).val < vfValue (b l)
    · have hdisc : Bounded.Rep.value (S := (Sf.C.base : Set M)) hc (ModelValueGroup M) Rdisc b = 1 := by
        rw [polyDiscRep_value, ite_eq_left_iff.mpr fun h => (h hb).elim]
      rw [hdisc, map_one, mul_one] at hv1 hv2
      have hagr_ab : Agr hc
          (Bounded.Rep.value (S := (Sf.C.base : Set M)) hc (ModelValueGroup M) R a)
          (Bounded.Rep.value (S := (Sf.C.base : Set M)) hc (ModelValueGroup M) R (a + embedVec I b)) :=
        hinv a b hp
      set Y := Bounded.adjoinPt (Sf.C.base : Set M) (Fin.append a b)
      have hB : (Sf.C.base : Set M) ⊆ cl Y := fun c hc' => subset_cl Y (Or.inl hc')
      have hab_cl : ∀ j, (Fin.append a b j).val ∈ cl Y := fun j =>
        subset_cl Y (coord_mem_adjoinPt _ j)
      have ha_cl : ∀ j, (a j).val ∈ cl Y := fun j => by
        simpa only [Fin.append_left] using hab_cl (Fin.castAdd r j)
      have hb_cl : ∀ l, (b l).val ∈ cl Y := fun l => by
        simpa only [Fin.append_right] using hab_cl (Fin.natAdd k l)
      have hemb_cl : ∀ j, (embedVec I b j).val ∈ cl Y := fun j =>
        vf_sum_mem_closure Finset.univ (fun l => if I l = j then b l else 0)
          (hB Sf.zero_mem_base) (fun l _ => by
            split_ifs
            · exact hb_cl l
            · exact hB Sf.zero_mem_base)
      have hap_cl : ∀ j, ((a + embedVec I b) j).val ∈ cl Y := fun j =>
        vf_add_mem_closure (ha_cl j) (hemb_cl j)
      have hS1 : Bounded.adjoinPt (Sf.C.base : Set M) (Fin.append a b) ⊆ cl Y := subset_cl Y
      have hS2 : Bounded.adjoinPt (Sf.C.base : Set M) (Fin.append (a + embedVec I b) b) ⊆ cl Y :=
        adjoinPt_sub_cl hB _ (append_closure hap_cl hb_cl)
      have hSa : Bounded.adjoinPt (Sf.C.base : Set M) a ⊆ cl Y := adjoinPt_sub_cl hB _ ha_cl
      have hSap : Bounded.adjoinPt (Sf.C.base : Set M) (a + embedVec I b) ⊆ cl Y :=
        adjoinPt_sub_cl hB _ hap_cl
      refine Agr.eq (agr_via Y hS1 hS1 (fun c hc' => Or.inl hc') ?_)
      rw [hpush.bc_eq hS1 hS2, hv1, hv2, baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC]
      exact (hagr_ab.bc_eq hSa hSap).symm
    · have hdisc : Rdisc.value hc (ModelValueGroup M) b = 0 := by
        rw [polyDiscRep_value, ite_eq_right_iff.mpr fun h => (hb h).elim]
      rw [hdisc, map_zero, mul_zero] at hv1 hv2
      rw [hv2] at hpush
      rw [hv1]
      exact Agr.eq_of_def hpush Agr.zero (by
        rw [← hτ_pt a b]
        exact τ.definable (Fin.append a b))
  obtain ⟨N₁, hN₁⟩ := repLocal_eq_of_value_eq hc ϖ hU S hS φ hφ R2 R1 hR12
  obtain ⟨N₂, hN₂⟩ := repLocal_affine' hc ϖ hU S hS Mat hMat hdet w hw ML hML (fun _ => 0) hwL R1
  obtain ⟨N₃, hN₃⟩ := repLocal_prodRep hc ϖ hU S hS R Rdisc
  obtain ⟨N₄, hN₄⟩ := repLocal_polyDiscRep hc ϖ hU S hS r m
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun L hL a b hb hp => ?_⟩
  have hL₁ : N₁ < L.p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hL
  have hL₂ : N₂ < L.p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hL
  have hL₃ : N₃ < L.p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hL
  have hL₄ : N₄ < L.p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hL
  have haff := hN₂ L hL₂ (Fin.append (a + embedVec I b) b)
  simp only [add_zero, ML, shearEmbedMatrix_mulVec, add_sub_cancel_right] at haff
  have heq := haff.symm.trans (hN₁ L hL₁ (Fin.append a b) hp)
  rw [hN₃ L hL₃ (a + embedVec I b) b, hN₃ L hL₃ a b, hN₄ L hL₄ b,
    ite_eq_left_iff.mpr fun h => (h hb).elim, mul_one, mul_one] at heq
  exact heq


include hhens hϖv in
/-- **Proposition 3.6 (1), with the given radii.** If the representative `F` of `f ∈ 𝒮_n` vanishes outside
`𝔬(0, α)` and is constant on the polydiscs of radius `β`, with `α = (r_α/s_α) v(ϖ)` and `β = (r_β/s_β) v(ϖ)`, then for
`p_L` large and every `ψ ∈ Ψ_L`, `f_{L,ψ}` vanishes outside `𝔬(0, α)(L) = {x | v_L(x_i) > r_α e / s_α}` and is constant
on the cosets of `𝔬(0, β)(L)` (radii read by `v(ϖ) ↦ e`, as in Proposition 3.2). -/
theorem proposition_3_6_1_radii {n : ℕ} (F : IRep (fourierSetting hc S) n)
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (hR : Quotient.mk _ R = F.1)
    (rα rβ : ℤ) (sα sβ : ℕ) (hsα : 1 ≤ sα) (hsβ : 1 ≤ sβ) (α β : Gamma M)
    (hα : α ^ (sα : ℤ) = vϖ ϖv hϖ0 ^ rα) (hβ : β ^ (sβ : ℤ) = vϖ ϖv hϖ0 ^ rβ)
    (hvan : FourierSection4.Bdd.VanishOutside α F.1) (hconst : FourierSection4.Bdd.ConstOnBalls β F.1) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
      (∀ a : Fin n → L.carrier, (∃ i, ¬ (a i = 0 ∨
          ((rα * eL L : ℚ) / sα : ℚ) < ((ordZ L.carrier (a i) : ℤ) : ℚ))) → locC hc ϖ hU S hS R L ψ a = 0) ∧
      (∀ a b : Fin n → L.carrier,
        (∀ i, b i = 0 ∨ ((rβ * eL L : ℚ) / sβ : ℚ) < ((ordZ L.carrier (b i) : ℤ) : ℚ)) →
        locC hc ϖ hU S hS R L ψ (a + b) = locC hc ϖ hU S hS R L ψ a) := by
  let φsupp := (ratPolyFormula (Fin.natAdd 1 : Fin n → Fin (1 + n)) rα sα).not
  have hφsupp : φsupp.IsQF := (ratPolyFormula_isQF _ _ _).not
  obtain ⟨N₁, hN₁⟩ := repLocal_eq_zero_of_value_eq_zero hc ϖ hU S hS φsupp hφsupp R (by
    intro p hp
    obtain ⟨d, a, rfl⟩ := exists_append p
    have hp' := (Formula.realize_not (M := Pointed M ϖ)).mp hp
    change ¬ Holds ϖ (ratPolyFormula (Fin.natAdd 1) rα sα) (vfAssign (Fin.append d a)) at hp'
    rw [holds_ratPolyFormula_model ϖ hU ϖv hϖv hϖ0 _ rα sα hsα α hα] at hp'
    simp only [Fin.append_right] at hp'
    have hz := hvan d a (by
      change ¬ ∀ i, α.val < vfValue (a i - 0)
      simpa only [sub_zero] using hp')
    rwa [← hR] at hz)
  let I : Fin n → Fin (1 + n) := Fin.natAdd 1
  have hadd {K : Type} [AddCommMonoid K] (d : Fin 1 → K) (a b : Fin n → K) :
      Fin.append d a + embedVec I b = Fin.append d (a + b) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Pi.add_apply, Fin.append_left, Fin.append_left, embedVec_apply_not_mem b (fun l h => by
        have hh := congrArg Fin.val h
        simp only [I, Fin.val_natAdd, Fin.val_castAdd] at hh
        have hi := i.isLt
        omega), add_zero]
    · rw [Pi.add_apply, Fin.append_right, Fin.append_right, Pi.add_apply,
        embedVec_apply_eq (Fin.natAdd_injective n 1) b i]
  let φconst := ratPolyFormula (Fin.natAdd (1 + n) : Fin n → Fin ((1 + n) + n)) rβ sβ
  have hφconst : φconst.IsQF := ratPolyFormula_isQF _ _ _
  let m : ℤ := ⌊(rβ : ℚ) / sβ⌋
  obtain ⟨N₂, hN₂⟩ := repLocal_translate_inv_on hc ϖ hU S hS I R m φconst hφconst (by
    intro p b hp
    obtain ⟨d, a, rfl⟩ := exists_append p
    change Holds ϖ (ratPolyFormula (Fin.natAdd (1 + n)) rβ sβ)
      (vfAssign (Fin.append (Fin.append d a) b)) at hp
    rw [holds_ratPolyFormula_model ϖ hU ϖv hϖv hϖ0 _ rβ sβ hsβ β hβ] at hp
    simp only [Fin.append_right] at hp
    rw [hadd]
    have hval := hconst d a (a + b) (by
      change ∀ i, β.val < vfValue ((a + b) i - a i)
      simpa only [Pi.add_apply, add_sub_cancel_left] using hp)
    rwa [← hR] at hval)
  refine ⟨max N₁ N₂, fun L hL ψ _ => ⟨?_, ?_⟩⟩
  · intro a ha
    unfold locC
    have hz (d : L.carrier ⧸ mmSub L.carrier) :
        (repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out d] a) : ℂ) *
          ψ (Quotient.out d) = 0 := by
      rw [hN₁ L (lt_of_le_of_lt (le_max_left _ _) hL) _]
      · simp
      · change ¬ L.HoldsAt (ratPolyFormula (Fin.natAdd 1) rα sα)
          (Fin.append ![Quotient.out d] a) Fin.elim0
        rw [holds_ratPolyFormula_local L _ rα sα hsα]
        simpa only [Fin.append_right, not_forall] using ha
    simp_rw [hz]
    exact finsum_zero
  · intro a b hb
    have hm : (m * eL L : ℚ) ≤ ((rβ * eL L : ℚ) / sβ : ℚ) := calc
      (m * eL L : ℚ) ≤ ((rβ : ℚ) / sβ) * eL L :=
        mul_le_mul_of_nonneg_right (Int.floor_le _) (by exact_mod_cast (eL_pos L).le)
      _ = _ := by ring
    have hb' (i : Fin n) : ((m * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i) := by
      rcases hb i with h | h
      · rw [h, ord_zero]
        exact WithTop.coe_lt_top _
      · by_cases hi : b i = 0
        · rw [hi, ord_zero]
          exact WithTop.coe_lt_top _
        · rw [ord_of_ne_zero hi, WithTop.coe_lt_coe]
          exact_mod_cast hm.trans_lt h
    unfold locC
    refine finsum_congr fun d => ?_
    have hφL : L.HoldsAt φconst (Fin.append (Fin.append ![Quotient.out d] a) b) Fin.elim0 := by
      change L.HoldsAt (ratPolyFormula (Fin.natAdd (1 + n)) rβ sβ)
        (Fin.append (Fin.append ![Quotient.out d] a) b) Fin.elim0
      rw [holds_ratPolyFormula_local L _ rβ sβ hsβ]
      simpa only [Fin.append_right] using hb
    have heq := hN₂ L (lt_of_le_of_lt (le_max_right _ _) hL)
      (Fin.append ![Quotient.out d] a) b hb' hφL
    rw [hadd] at heq
    rw [heq]

end Radii

end SpecializingHK.PaperIII.Section3
