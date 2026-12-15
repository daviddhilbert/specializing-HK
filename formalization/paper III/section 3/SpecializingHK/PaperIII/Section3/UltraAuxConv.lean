import SpecializingHK.PaperIII.Section3.UltraAuxB
import SpecializingHK.PaperIII.Section3.UltraAuxIntegral

/-! Local normalization of convolution for Proposition 3.8. -/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal Matrix
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

open private qInvSqrt_nonneg qInvSqrt_mul_qInvSqrt_mul_q
  from SpecializingHK.PaperIII.Section3.Local

/-- The normalized local integral of the convolution integrand sums its values over maximal-ideal cosets. -/
theorem normalized_convolution_eq_finsum (L : PointedLocalField) {f g : L.carrier → ℝ}
    (hf : ∀ x t, t ∈ maxIdeal L.carrier → f (x + t) = f x)
    (hg : ∀ x t, t ∈ maxIdeal L.carrier → g (x + t) = g x)
    (hs : (Function.support fun x : L.carrier ⧸ mmSub L.carrier => f (Quotient.out x)).Finite)
    (a : L.carrier) :
    (qInvSqrt L.carrier * (L.q : ℝ)) *
      (∫ x : Fin 1 → L.carrier, f (x 0) * g (a - x 0) ∂dxMeasure L.carrier 1) =
        ∑ᶠ x : L.carrier ⧸ mmSub L.carrier, f (Quotient.out x) * g (a - Quotient.out x) := by
  let F (x : L.carrier) := f x * g (a - x)
  have hF (x t : L.carrier) (ht : t ∈ maxIdeal L.carrier) : F (x + t) = F x := by
    have hneg : -t ∈ maxIdeal L.carrier := (mmSub L.carrier).neg_mem ht
    change f (x + t) * g (a - (x + t)) = f x * g (a - x)
    rw [hf x t ht, show a - (x + t) = a - x + -t by abel, hg (a - x) (-t) hneg]
  have hS : (Function.support fun x : L.carrier ⧸ mmSub L.carrier => F (Quotient.out x)).Finite :=
    hs.subset (fun x hx hzero => hx (mul_eq_zero.mpr (Or.inl hzero)))
  have hpi : (∫ x : Fin 1 → L.carrier, F (x 0) ∂haarPi L.carrier 1) =
      ∫ x, F x ∂haar L.carrier :=
    (measurePreserving_piUnique (fun _ : Fin 1 => haar L.carrier)).integral_comp' F
  change (_ * _) * (∫ x : Fin 1 → L.carrier, F (x 0) ∂dxMeasure L.carrier 1) =
    ∑ᶠ x : L.carrier ⧸ mmSub L.carrier, F (Quotient.out x)
  have hq : qInvSqrt L.carrier * qInvSqrt L.carrier * (L.q : ℝ) = 1 :=
    qInvSqrt_mul_qInvSqrt_mul_q L.carrier
  rw [dxMeasure, pow_one, integral_smul_measure, ENNReal.toReal_ofReal (qInvSqrt_nonneg _),
    smul_eq_mul, hpi, ← mul_assoc, mul_right_comm (qInvSqrt L.carrier) (L.q : ℝ), hq, one_mul]
  exact integral_eq_finsum_quotient hS hF

/-- Character evaluation sends the normalized integral convolution to a product. -/
theorem spPsi_eq_mul_of_normalized_integral (L : PointedLocalField) {f g h : L.carrier → ℝ}
    (hfs : (Function.support fun x : L.carrier ⧸ mmSub L.carrier => f (Quotient.out x)).Finite)
    (hgs : (Function.support fun x : L.carrier ⧸ mmSub L.carrier => g (Quotient.out x)).Finite)
    (hhs : (Function.support fun x : L.carrier ⧸ mmSub L.carrier => h (Quotient.out x)).Finite)
    (hfi : ∀ x t, t ∈ maxIdeal L.carrier → f (x + t) = f x)
    (hgi : ∀ x t, t ∈ maxIdeal L.carrier → g (x + t) = g x)
    (hconv : ∀ a, h a = (qInvSqrt L.carrier * (L.q : ℝ)) *
      (∫ x : Fin 1 → L.carrier, f (x 0) * g (a - x 0) ∂dxMeasure L.carrier 1))
    {ψ : AddChar L.carrier ℂ} (hψ : ∀ x ∈ maxIdeal L.carrier, ψ x = 1) :
    spPsi h ψ = spPsi f ψ * spPsi g ψ :=
  spPsi_eq_mul_of_convolution hfs hgs hhs hgi
    (fun a => (hconv a).trans (normalized_convolution_eq_finsum L hfi hgi hfs a)) hψ

/-- Specializing a signed representative of the convolution integrand gives the product of character sums. -/
theorem spPsi_eq_mul_of_signedPint {p r : ℕ} (L : PointedLocalField) {f g h : L.carrier → ℝ}
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (c : (j : Fin r) → VFCode p 0 ((1 + 1) + k j))
    (hc : ∀ j, (c j).IsQF) (b : Fin p → L.carrier)
    (hfs : (Function.support fun x : L.carrier ⧸ mmSub L.carrier => f (Quotient.out x)).Finite)
    (hgs : (Function.support fun x : L.carrier ⧸ mmSub L.carrier => g (Quotient.out x)).Finite)
    (hhs : (Function.support fun x : L.carrier ⧸ mmSub L.carrier => h (Quotient.out x)).Finite)
    (hfi : ∀ x t, t ∈ maxIdeal L.carrier → f (x + t) = f x)
    (hgi : ∀ x t, t ∈ maxIdeal L.carrier → g (x + t) = g x)
    (hfib : ∀ (j : Fin r) (a : L.carrier) (x : Fin 1 → L.carrier),
      (paramFibreCode (c j)).volL L (Fin.append b (Fin.append ![a] x)) Fin.elim0 < ⊤)
    (hpint : ∀ (j : Fin r) (a : L.carrier),
      (paramFibreCode (reindexParamCode (Nat.add_assoc 1 1 (k j)) (c j))).volL L
        (Fin.append b ![a]) Fin.elim0 < ⊤)
    (hprod : ∀ (a : L.carrier) (x : Fin 1 → L.carrier),
      (∑ j, (ε j : ℝ) * qInvSqrt L.carrier ^ (k j) *
        ((paramFibreCode (c j)).volL L (Fin.append b (Fin.append ![a] x)) Fin.elim0).toReal) =
        f (x 0) * g (a - x 0))
    (hvalue : ∀ a, h a = (qInvSqrt L.carrier * (L.q : ℝ)) *
      ∑ j, (ε j : ℝ) * qInvSqrt L.carrier ^ (1 + k j) *
        ((paramFibreCode (reindexParamCode (Nat.add_assoc 1 1 (k j)) (c j))).volL L
          (Fin.append b ![a]) Fin.elim0).toReal)
    {ψ : AddChar L.carrier ℂ} (hψ : ∀ x ∈ maxIdeal L.carrier, ψ x = 1) :
    spPsi h ψ = spPsi f ψ * spPsi g ψ := by
  apply spPsi_eq_mul_of_normalized_integral L hfs hgs hhs hfi hgi _ hψ
  intro a
  rw [hvalue a, ← integral_paramFibre_signedPint k ε c hc L b ![a]
    (fun j x => hfib j a x) (fun j => hpint j a)]
  simp only [hprod a]

/-- A bounded object's fibre volumes have one finiteness certificate for all values of the point variables. -/
theorem certifiedAt_paramFibre_volL_finite (R : HenRealization)
    (hK : ModelsTheory R.basePt HEN0) (hsat : Aleph1Saturated R.basePt) {p n k : ℕ}
    (a : Fin p → VF R.M) (ha : ∀ j, (a j).val ∈ R.S.base)
    (X : DiamondCategory.VFObject (R.S.base : Set R.M) (n + k)) (c : VFCode p 0 (n + k))
    (hc : c.IsQF) (hcX : c.Realizes R (vfAssign a)
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc X)) :
    CertifiedAt (fun L u (_ : Fin 0 → L.RV) => ∀ b : Fin n → L.carrier,
      (paramFibreCode c).volL L (Fin.append u b) Fin.elim0 < ⊤)
      R.basePt (vfBaseAssign R.S.base a ha) := by
  let k' : Fin 2 → ℕ := fun _ => k
  let ε : Fin 2 → ℤ := ![1, -1]
  have hε (j : Fin 2) : ε j = 1 ∨ ε j = -1 := by
    fin_cases j <;> simp [ε]
  obtain ⟨Θ, hΘ, hreal⟩ := certifiedAt_fibreRelation R hK hsat a ha ⊤ k' ε hε
    (fun _ => X) (fun _ => c) (fun _ => hc) (fun _ => hcX) (by
      intro b _ _
      simp [Fin.sum_univ_two, ε])
  exact ⟨Θ, fun L u _ h b => (hΘ L u _ h b (Formula.realize_top.mpr trivial)).1 0, hreal⟩

/-- The normalized convolution value is the scalar times the specialized partially integrated representative. -/
theorem starFun_value_germ {I M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {l : Filter I} (S : Setting M) (f g : S.Fun 1) (a : Fin 1 → VF M)
    (spA : KRa S a →+* Filter.Germ l ℝ)
    {r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (j : Fin r) → DiamondCategory.VFObject (S.C.base : Set M) ((1 + 1) + k j))
    (hrep : Quotient.mk _ (signedRep k ε X) = shearFun S (prodFun S g f))
    (qL hL pL : I → ℝ)
    (hq : spA (toPt S a (qS S)) = ↑qL)
    (hh : spA (Setting.Fun.value S (starFun S f g) a) = ↑hL)
    (hp : spA (Setting.Fun.value S
      (Quotient.mk _ (signedRep (fun j => 1 + k j) ε
        (fun j => Bounded.permObj (finCongr (Nat.add_assoc 1 1 (k j))) (X j)))) a) = ↑pL) :
    ∀ᶠ i in l, hL i = qL i * pL i := by
  have hpint := congrArg (Setting.Fun.pint S (n := 1) (m := 1)) hrep
  have he : Quotient.mk _ (Bounded.Rep.pint (n := 1) (m := 1) (signedRep k ε X)) =
      convFun S f g := hpint
  have hconv := congrArg (fun H => spA (Setting.Fun.value S H a)) he
  rw [pint_signedRep k ε X, hp] at hconv
  apply Filter.Germ.coe_eq.mp
  calc
    (↑hL : Filter.Germ l ℝ) = spA (Setting.Fun.value S (starFun S f g) a) := hh.symm
    _ = spA (toPt S a (qS S)) * spA (Setting.Fun.value S (convFun S f g) a) := by
      exact (congrArg spA (Setting.Fun.smul_value (S := S) (qS S) (convFun S f g) a)).trans
        (map_mul spA _ _)
    _ = ↑(fun i => qL i * pL i) := by rw [hq, ← hconv]; rfl

end SpecializingHK.PaperIII.Section3
