import SpecializingHK.PaperIII.Section6.Uniform61Aux3

/-!
# Auxiliary lemmas (part 4) for Paper III, Remark 6.1 (1), §3.4 and Proposition 3.7

Local invariance and coherence lemmas for the bounded-range specialization of a non-uniform
distribution over `𝕊_{E,ϖ}`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language Filter MeasureTheory
open scoped ENNReal BigOperators
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section6

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat schwartzBruhat cube)
open SpecializingHK.PaperIII.Section3

section BoundedRangeDistE

theorem valAt_congr_E {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {T : Setting M} {n : ℕ} (f : IFn T n) {x y : Fin n → VF M} (hxy : x = y)
    (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hy : ∀ i, (y i).val ∈ (T.C.base : Set M)) :
    valAt f x hx = valAt f y hy := by
  subst hxy; rfl

theorem fin1_const_eq {α : Type*} (a : α) : (fun _ : Fin 1 => a) = ![a] := by
  funext j; rw [Fin.eq_zero j]; rfl

theorem valAt_append_singleton_eq {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {T : Setting M} {n : ℕ} (f : IFn T (1 + n)) (c : VF M) (x : Fin n → VF M)
    (hc : c.val ∈ (T.C.base : Set M)) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M))
    (h1 : ∀ i, ((Fin.append ![c] x) i).val ∈ (T.C.base : Set M)) :
    valAt f (Fin.append ![c] x) h1 =
      valAt f (Fin.append (fun _ : Fin 1 => c) x) (append_mem_base (fun _ => hc) hx) :=
  valAt_congr_E f (congrArg (fun u => Fin.append u x) (fin1_const_eq c).symm) h1 _

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hU hS in
theorem dist_bounded_range_inv_E {n : ℕ} (𝔇 : Dist (fourierSetting hc S) n)
    (E c₁ c₂ : VF M) (hE0 : E ≠ 0) (hES : E.val ∈ (S.base : Set M))
    (ET c₁T c₂T : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier)
    (hESpec : IsSpecOfE D.P ϖ θ E ET) (h₁Spec : IsSpecOfE D.P ϖ θ c₁ c₁T)
    (h₂Spec : IsSpecOfE D.P ϖ θ c₂ c₂T)
    (F : IRep (fourierSetting hc S) (1 + n))
    (hF : ∀ (U : Setting M) (hSU : ((fourierSetting hc S).C.base : Set M) ⊆ U.C.base)
      (c : VF M) (hc0 : c ≠ 0) (hcU : c.val ∈ (U.C.base : Set M))
      (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)),
      Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox E x →
        valAt (ifnBc hSU (Submodule.Quotient.mk F)) (Fin.append (fun _ : Fin 1 => c) x)
          (append_mem_base (fun _ => hcU) hx) =
        valAt (ifnBc (sce_le hSU hcU (hSU hES)) (𝔇.fam c E hc0 hE0)) x hx)
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + (1 + n)))
    (hR : Quotient.mk _ R = F.1) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
        ∀ (c d : T.toPointedLocalField.carrier) (a b : Fin n → T.toPointedLocalField.carrier),
          ET T ≠ 0 → c ≠ 0 → d ≠ 0 →
          vL T.toPointedLocalField.carrier (c₂T T) ≤ vL T.toPointedLocalField.carrier c →
          vL T.toPointedLocalField.carrier c ≤ vL T.toPointedLocalField.carrier (c₁T T) →
          vL T.toPointedLocalField.carrier c = vL T.toPointedLocalField.carrier d →
          InBoxL (ET T) a → InBoxL (ET T) b →
          b ∈ cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c) →
          locCE hc ϖ θ hθ.iVF S hS R T ψ (Fin.append ![c] a) =
            locCE hc ϖ θ hθ.iVF S hS R T ψ (Fin.append ![d] b) := by
  obtain ⟨φE, hφE, hφEM, hφEL⟩ := hESpec
  obtain ⟨φ₁, hφ₁, hφ₁M, hφ₁L⟩ := h₁Spec
  obtain ⟨φ₂, hφ₂, hφ₂M, hφ₂L⟩ := h₂Spec
  let p := 5 + (n + n)
  let iθ : Fin (1 + p) := Fin.castAdd p (0 : Fin 1)
  let ic : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd (n + n) (0 : Fin 5))
  let id' : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd (n + n) (1 : Fin 5))
  let iE : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd (n + n) (2 : Fin 5))
  let ic₁ : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd (n + n) (3 : Fin 5))
  let ic₂ : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd (n + n) (4 : Fin 5))
  let ia : Fin n → Fin (1 + p) := fun j => Fin.natAdd 1 (Fin.natAdd 5 (Fin.castAdd n j))
  let ib : Fin n → Fin (1 + p) := fun j => Fin.natAdd 1 (Fin.natAdd 5 (Fin.natAdd n j))
  let γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0) :=
    placeSpecE φE iE ⊓ placeSpecE φ₁ ic₁ ⊓ placeSpecE φ₂ ic₂ ⊓
      nonzeroParamE ic ⊓ nonzeroParamE id' ⊓
      leValParamE ic₂ ic ⊓ leValParamE ic ic₁ ⊓ eqValParamE ic id' ⊓
      inBoxParamsE iE ia ⊓ inBoxParamsE iE ib ⊓ inBallParamsE ia ib ic
  have hγ : γ.IsQF :=
    ((((((((((placeSpecE_isQF hφE iE).inf (placeSpecE_isQF hφ₁ ic₁)).inf
      (placeSpecE_isQF hφ₂ ic₂)).inf (nonzeroParamE_isQF ic)).inf (nonzeroParamE_isQF id')).inf
      (leValParamE_isQF ic₂ ic)).inf (leValParamE_isQF ic ic₁)).inf (eqValParamE_isQF ic id')).inf
      (inBoxParamsE_isQF iE ia)).inf (inBoxParamsE_isQF iE ib)).inf (inBallParamsE_isQF ia ib ic)
  let HR : KCCFamily 1 (1 + n) := repToKCCFamily hc ϖ θ hθ.iVF S hS (n := 1 + n) R
  have hHR_rep : HR.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩] (fourierSetting hc S) (Submodule.Quotient.mk F) :=
    repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F R hR
  let H₁ : KCCFamily (1 + p) 0 :=
    (HR.sliceParam (n := 0)).relabel (Fin.append ![iθ] (Fin.append ![ic] ia))
  let H₂ : KCCFamily (1 + p) 0 :=
    (HR.sliceParam (n := 0)).relabel (Fin.append ![iθ] (Fin.append ![id'] ib))
  let f : (z : Fin p → VF M) → IFn (settingAtE hc S z) 0 := fun z =>
    kccToIFn0 (settingAtE hc S z)
      (valAt (ifnBc (base_subset_settingAtE hc S z) (Submodule.Quotient.mk F))
        (Fin.append ![z (Fin.castAdd (n + n) 0)] (fun j => z (Fin.natAdd 5 (Fin.castAdd n j))))
        (append_mem_base (fun j => by rw [Fin.eq_zero j]; exact coord_mem_settingAtE hc S z _)
          (fun j => coord_mem_settingAtE hc S z _)))
  have hrep_at (q : Fin 5) (idx : Fin n → Fin p) (z : Fin p → VF M) :
      ((HR.sliceParam (n := 0)).relabel
        (Fin.append ![iθ] (Fin.append ![Fin.natAdd 1 (Fin.castAdd (n + n) q)]
          (fun j => Fin.natAdd 1 (idx j))))).RepresentsAt
        hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] z) (settingAtE hc S z)
        (kccToIFn0 (settingAtE hc S z)
          (valAt (ifnBc (base_subset_settingAtE hc S z) (Submodule.Quotient.mk F))
            (Fin.append ![z (Fin.castAdd (n + n) q)] (fun j => z (idx j)))
            (append_mem_base (fun j => by rw [Fin.eq_zero j]; exact coord_mem_settingAtE hc S z _)
              (fun j => coord_mem_settingAtE hc S z _)))) := by
    apply KCCFamily.relabel_representsAt
    have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] z ∘
        Fin.append ![iθ] (Fin.append ![Fin.natAdd 1 (Fin.castAdd (n + n) q)]
          (fun j => Fin.natAdd 1 (idx j))) =
        Fin.append ![⟨θ, hθ.iVF⟩] (Fin.append ![z (Fin.castAdd (n + n) q)] (fun j => z (idx j))) := by
      funext u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · rw [Fin.eq_zero j]; simp [iθ, Fin.append_left]
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · rw [Fin.eq_zero l]; simp [Fin.append_left, Fin.append_right]
        · simp [Fin.append_right]
    rw [hcomp]
    exact HR.evalAt_representsAt hc ϖ ![⟨θ, hθ.iVF⟩] (base_subset_settingAtE hc S z)
      (Submodule.Quotient.mk F) hHR_rep
      (Fin.append ![z (Fin.castAdd (n + n) q)] (fun j => z (idx j)))
      (append_mem_base (fun j => by rw [Fin.eq_zero j]; exact coord_mem_settingAtE hc S z _)
        (fun j => coord_mem_settingAtE hc S z _))
  obtain ⟨N₀, hN₀⟩ := proposition_3_5_family_indep_E hc D ϖ θ hU hθ S hS γ hγ f H₁ H₂
    (fun z _ => hrep_at 0 (fun j => Fin.natAdd 5 (Fin.castAdd n j)) z)
    (fun z hz => by
      have ⟨h10, hball⟩ := (holds_inf_iff _ _ _ _).mp hz
      have ⟨h9, hbb⟩ := (holds_inf_iff _ _ _ _).mp h10
      have ⟨h8, hba⟩ := (holds_inf_iff _ _ _ _).mp h9
      have ⟨h7, hcd⟩ := (holds_inf_iff _ _ _ _).mp h8
      have ⟨h6, hhi⟩ := (holds_inf_iff _ _ _ _).mp h7
      have ⟨h5, hlo⟩ := (holds_inf_iff _ _ _ _).mp h6
      have ⟨h4, hd0⟩ := (holds_inf_iff _ _ _ _).mp h5
      have ⟨h3, hc0⟩ := (holds_inf_iff _ _ _ _).mp h4
      have ⟨h2, hp2⟩ := (holds_inf_iff _ _ _ _).mp h3
      have ⟨hpE, hp1⟩ := (holds_inf_iff _ _ _ _).mp h2
      have h0 : Fin.append ![⟨θ, hθ.iVF⟩] z 0 = ⟨θ, hθ.iVF⟩ :=
        Fin.append_left ![⟨θ, hθ.iVF⟩] z (0 : Fin 1)
      have hEeq : z (Fin.castAdd (n + n) 2) = E :=
        (hφEM _).mp (by
          have h := (holds_placeSpecE_model ϖ φE iE (Fin.append ![⟨θ, hθ.iVF⟩] z)).mp hpE
          rw [h0] at h
          simpa [iE, Fin.append_right] using h)
      have hc₁eq : z (Fin.castAdd (n + n) 3) = c₁ :=
        (hφ₁M _).mp (by
          have h := (holds_placeSpecE_model ϖ φ₁ ic₁ (Fin.append ![⟨θ, hθ.iVF⟩] z)).mp hp1
          rw [h0] at h
          simpa [ic₁, Fin.append_right] using h)
      have hc₂eq : z (Fin.castAdd (n + n) 4) = c₂ :=
        (hφ₂M _).mp (by
          have h := (holds_placeSpecE_model ϖ φ₂ ic₂ (Fin.append ![⟨θ, hθ.iVF⟩] z)).mp hp2
          rw [h0] at h
          simpa [ic₂, Fin.append_right] using h)
      have hc0' : z (Fin.castAdd (n + n) 0) ≠ 0 := by
        simpa [ic, holds_nonzeroParamE_model, Fin.append_right] using hc0
      have hd0' : z (Fin.castAdd (n + n) 1) ≠ 0 := by
        simpa [id', holds_nonzeroParamE_model, Fin.append_right] using hd0
      have hlo' : Valued.v c₂ ≤ Valued.v (z (Fin.castAdd (n + n) 0)) := by
        simpa [ic₂, ic, hc₂eq, holds_leValParamE_model, Fin.append_right] using hlo
      have hhi' : Valued.v (z (Fin.castAdd (n + n) 0)) ≤ Valued.v c₁ := by
        simpa [ic, ic₁, hc₁eq, holds_leValParamE_model, Fin.append_right] using hhi
      have hcd' : Valued.v (z (Fin.castAdd (n + n) 0)) = Valued.v (z (Fin.castAdd (n + n) 1)) := by
        simpa [ic, id', holds_eqValParamE_model, Fin.append_right] using hcd
      have hba' : InBox E (fun j => z (Fin.natAdd 5 (Fin.castAdd n j))) := by
        simpa [iE, ia, hEeq, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right] using hba
      have hbb' : InBox E (fun j => z (Fin.natAdd 5 (Fin.natAdd n j))) := by
        simpa [iE, ib, hEeq, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right] using hbb
      have hball' : ∀ j, Valued.v (z (Fin.natAdd 5 (Fin.castAdd n j)) -
          z (Fin.natAdd 5 (Fin.natAdd n j))) < Valued.v (z (Fin.castAdd (n + n) 0)) := by
        intro j
        have hj := (holds_inBallParamsE_model ϖ _ ia ib ic).mp hball j
        have hj' : Valued.v (z (Fin.natAdd 5 (Fin.natAdd n j)) -
            z (Fin.natAdd 5 (Fin.castAdd n j))) < Valued.v (z (Fin.castAdd (n + n) 0)) := by
          simpa [ia, ib, ic, Fin.append_right] using hj
        rw [← neg_sub, Valuation.map_neg] at hj'
        exact hj'
      have hF1 := hF (settingAtE hc S z) (base_subset_settingAtE hc S z)
        (z (Fin.castAdd (n + n) 0)) hc0' (coord_mem_settingAtE hc S z _)
        (fun j => z (Fin.natAdd 5 (Fin.castAdd n j))) (fun j => coord_mem_settingAtE hc S z _) hlo' hhi' hba'
      have hF2 := hF (settingAtE hc S z) (base_subset_settingAtE hc S z)
        (z (Fin.castAdd (n + n) 1)) hd0' (coord_mem_settingAtE hc S z _)
        (fun j => z (Fin.natAdd 5 (Fin.natAdd n j))) (fun j => coord_mem_settingAtE hc S z _)
        (hcd' ▸ hlo') (hcd' ▸ hhi') hbb'
      have hinv := 𝔇.inv (settingAtE hc S z) (base_subset_settingAtE hc S z)
        (z (Fin.castAdd (n + n) 0)) E hc0' hE0 (coord_mem_settingAtE hc S z _) (base_subset_settingAtE hc S z hES)
        (fun j => z (Fin.natAdd 5 (Fin.castAdd n j)))
        (fun j => z (Fin.natAdd 5 (Fin.natAdd n j)))
        (fun j => coord_mem_settingAtE hc S z _) (fun j => coord_mem_settingAtE hc S z _) hba' hbb' hball'
      have hcomp := 𝔇.compat (settingAtE hc S z) (base_subset_settingAtE hc S z)
        (z (Fin.castAdd (n + n) 0)) (z (Fin.castAdd (n + n) 1)) E E hc0' hd0' hE0 hE0
        (coord_mem_settingAtE hc S z _) (coord_mem_settingAtE hc S z _) (base_subset_settingAtE hc S z hES)
        (base_subset_settingAtE hc S z hES) hcd'
        (fun j => z (Fin.natAdd 5 (Fin.natAdd n j))) (fun j => coord_mem_settingAtE hc S z _) hbb' hbb'
      have heq_f : f z = kccToIFn0 (settingAtE hc S z)
          (valAt (ifnBc (base_subset_settingAtE hc S z) (Submodule.Quotient.mk F))
            (Fin.append ![z (Fin.castAdd (n + n) 1)] (fun j => z (Fin.natAdd 5 (Fin.natAdd n j))))
            (append_mem_base (fun j => by rw [Fin.eq_zero j]; exact coord_mem_settingAtE hc S z _)
              (fun j => coord_mem_settingAtE hc S z _))) := by
        dsimp only [f]
        congr 1
        refine (valAt_append_singleton_eq _ _ _ (coord_mem_settingAtE hc S z _)
          (fun j => coord_mem_settingAtE hc S z _) _).trans ?_
        refine hF1.trans (hinv.trans (hcomp.trans (hF2.symm.trans ?_)))
        exact (valAt_append_singleton_eq _ _ _ (coord_mem_settingAtE hc S z _)
          (fun j => coord_mem_settingAtE hc S z _) _).symm
      rw [heq_f]
      exact hrep_at 1 (fun j => Fin.natAdd 5 (Fin.natAdd n j)) z)
  obtain ⟨N₁, hN₁⟩ := (eventually_largePE_iff _).mp (hφEL.and (hφ₁L.and hφ₂L))
  refine ⟨max N₀ N₁, fun T hT ψ hψ c d a b hET0 hc0 hd0 hlo hhi hcd haE hbE hba => ?_⟩
  obtain ⟨hEL, h₁L, h₂L⟩ := hN₁ T ((le_max_right _ _).trans_lt hT)
  let z : Fin p → T.toPointedLocalField.carrier :=
    Fin.append ![c, d, ET T, c₁T T, c₂T T] (Fin.append a b)
  have h0T : Fin.append ![T.theta] z 0 = T.theta :=
    Fin.append_left ![T.theta] z (0 : Fin 1)
  have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] z) Fin.elim0 := by
    refine (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨
      (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨
        (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨
          (holdsAt_inf_iff _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [holdsAt_placeSpecE_local, h0T]
      simpa [z, iE, Fin.append_right, Fin.append_left] using (hEL (ET T)).mpr rfl
    · rw [holdsAt_placeSpecE_local, h0T]
      simpa [z, ic₁, Fin.append_right, Fin.append_left] using (h₁L (c₁T T)).mpr rfl
    · rw [holdsAt_placeSpecE_local, h0T]
      simpa [z, ic₂, Fin.append_right, Fin.append_left] using (h₂L (c₂T T)).mpr rfl
    · rw [holdsAt_nonzeroParamE_local]; simpa [z, ic, Fin.append_right, Fin.append_left] using hc0
    · rw [holdsAt_nonzeroParamE_local]; simpa [z, id', Fin.append_right, Fin.append_left] using hd0
    · rw [holdsAt_leValParamE_local]; simpa [z, ic₂, ic, Fin.append_right, Fin.append_left] using hlo
    · rw [holdsAt_leValParamE_local]; simpa [z, ic, ic₁, Fin.append_right, Fin.append_left] using hhi
    · rw [holdsAt_eqValParamE_local]; simpa [z, ic, id', Fin.append_right, Fin.append_left] using hcd
    · rw [holdsAt_inBoxParamsE_local _ _ _ _ (by simpa [z, iE, Fin.append_right, Fin.append_left] using hET0)]
      simpa [z, iE, ia, Function.comp_def, Fin.append_right, Fin.append_left] using haE
    · rw [holdsAt_inBoxParamsE_local _ _ _ _ (by simpa [z, iE, Fin.append_right, Fin.append_left] using hET0)]
      have hzb : Fin.append ![T.theta] z ∘ ib = b :=
        funext fun j => by simp only [z, ib, Function.comp_def, Fin.append_right]
      have hzE : Fin.append ![T.theta] z iE = ET T := by simp [z, iE, Fin.append_right, Fin.append_left]
      rw [hzb, hzE]; exact hbE
    · rw [holdsAt_inBallParamsE_local _ _ _ _ _ (by simpa [z, ic, Fin.append_right, Fin.append_left] using hc0)]
      have hza : Fin.append ![T.theta] z ∘ ia = a :=
        funext fun j => by simp only [z, ia, Function.comp_def, Fin.append_right, Fin.append_left]
      have hzb : Fin.append ![T.theta] z ∘ ib = b :=
        funext fun j => by simp only [z, ib, Function.comp_def, Fin.append_right]
      have hzc : Fin.append ![T.theta] z ic = c := by simp [z, ic, Fin.append_right, Fin.append_left]
      rw [hza, hzb, hzc]; exact hba
  have heq := hN₀ T ((le_max_left _ _).trans_lt hT) ψ hψ z hγT Fin.elim0
  have hL (qc : Fin (1 + p)) (idx : Fin n → Fin (1 + p))
      (vc : T.toPointedLocalField.carrier) (u : Fin n → T.toPointedLocalField.carrier)
      (hvc : Fin.append ![T.theta] z qc = vc)
      (hu : ∀ j, Fin.append ![T.theta] z (idx j) = u j) :
      ((HR.sliceParam (n := 0)).relabel (Fin.append ![iθ] (Fin.append ![qc] idx))).loc
        T.toPointedLocalField ψ (Fin.append ![T.theta] z) Fin.elim0 =
      locCE hc ϖ θ hθ.iVF S hS R T ψ (Fin.append ![vc] u) := by
    rw [KCCFamily.relabel_loc]
    have hc1 : Fin.append ![T.theta] z ∘ Fin.append ![iθ] (Fin.append ![qc] idx) =
        Fin.append ![T.theta] (Fin.append ![vc] u) := by
      funext v
      refine Fin.addCases (fun j => ?_) (fun j => ?_) v
      · rw [Fin.eq_zero j]; simp [iθ, Fin.append_left]
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · rw [Fin.eq_zero l]; simp [Fin.append_left, Fin.append_right, hvc]
        · simp [Fin.append_right, hu]
    rw [hc1, KCCFamily.sliceParam_loc, append_elim0 (Fin.append ![vc] u) Fin.elim0,
      repToKCCFamily_loc_eq_locCE]
  rw [hL ic ia c a (by simp [z, ic, Fin.append_right, Fin.append_left])
        (fun j => by simp only [z, ia, Fin.append_right, Fin.append_left]),
      hL id' ib d b (by simp [z, id', Fin.append_right, Fin.append_left])
        (fun j => by simp only [z, ib, Fin.append_right])] at heq
  exact heq

include hU hS in
theorem dist_bounded_range_coh_E {n : ℕ} (𝔇 : Dist (fourierSetting hc S) n)
    (E c₁ c₂ : VF M) (hE0 : E ≠ 0) (hES : E.val ∈ (S.base : Set M))
    (ET c₁T c₂T : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier)
    (hESpec : IsSpecOfE D.P ϖ θ E ET) (h₁Spec : IsSpecOfE D.P ϖ θ c₁ c₁T)
    (h₂Spec : IsSpecOfE D.P ϖ θ c₂ c₂T)
    (F : IRep (fourierSetting hc S) (1 + n))
    (hF : ∀ (U : Setting M) (hSU : ((fourierSetting hc S).C.base : Set M) ⊆ U.C.base)
      (c : VF M) (hc0 : c ≠ 0) (hcU : c.val ∈ (U.C.base : Set M))
      (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)),
      Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox E x →
        valAt (ifnBc hSU (Submodule.Quotient.mk F)) (Fin.append (fun _ : Fin 1 => c) x)
          (append_mem_base (fun _ => hcU) hx) =
        valAt (ifnBc (sce_le hSU hcU (hSU hES)) (𝔇.fam c E hc0 hE0)) x hx)
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + (1 + n)))
    (hR : Quotient.mk _ R = F.1) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
        ∀ (c c' : T.toPointedLocalField.carrier) (a : Fin n → T.toPointedLocalField.carrier),
          c ≠ 0 → c' ≠ 0 → ET T ≠ 0 →
          vL T.toPointedLocalField.carrier (c₂T T) ≤ vL T.toPointedLocalField.carrier c' →
          vL T.toPointedLocalField.carrier c' ≤ vL T.toPointedLocalField.carrier c →
          vL T.toPointedLocalField.carrier c ≤ vL T.toPointedLocalField.carrier (c₁T T) →
          vL T.toPointedLocalField.carrier c ≤ vL T.toPointedLocalField.carrier (ET T) →
          InBoxL (ET T) a →
          ((dxMeasure T.toPointedLocalField.carrier n
              (cube T.toPointedLocalField.carrier 0 (ordZ T.toPointedLocalField.carrier c'))).toReal : ℂ) *
            locCE hc ϖ θ hθ.iVF S hS R T ψ (Fin.append ![c] a) =
          ∫ x in cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c),
            locCE hc ϖ θ hθ.iVF S hS R T ψ (Fin.append ![c'] x)
              ∂(dxMeasure T.toPointedLocalField.carrier n) := by
  obtain ⟨φE, hφE, hφEM, hφEL⟩ := hESpec
  obtain ⟨φ₁, hφ₁, hφ₁M, hφ₁L⟩ := h₁Spec
  obtain ⟨φ₂, hφ₂, hφ₂M, hφ₂L⟩ := h₂Spec
  let p := 5 + n
  let iθ : Fin (1 + p) := Fin.castAdd p (0 : Fin 1)
  let ic : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (0 : Fin 5))
  let ic' : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (1 : Fin 5))
  let iE : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (2 : Fin 5))
  let ic₁ : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (3 : Fin 5))
  let ic₂ : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (4 : Fin 5))
  let ia : Fin n → Fin (1 + p) := fun j => Fin.natAdd 1 (Fin.natAdd 5 j)
  let γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0) :=
    placeSpecE φE iE ⊓ placeSpecE φ₁ ic₁ ⊓ placeSpecE φ₂ ic₂ ⊓
      nonzeroParamE ic ⊓ nonzeroParamE ic' ⊓
      leValParamE ic₂ ic' ⊓ leValParamE ic' ic ⊓ leValParamE ic ic₁ ⊓
      leValParamE ic iE ⊓ inBoxParamsE iE ia
  have hγ : γ.IsQF :=
    (((((((((placeSpecE_isQF hφE iE).inf (placeSpecE_isQF hφ₁ ic₁)).inf
      (placeSpecE_isQF hφ₂ ic₂)).inf (nonzeroParamE_isQF ic)).inf (nonzeroParamE_isQF ic')).inf
      (leValParamE_isQF ic₂ ic')).inf (leValParamE_isQF ic' ic)).inf (leValParamE_isQF ic ic₁)).inf
      (leValParamE_isQF ic iE)).inf (inBoxParamsE_isQF iE ia)
  let α : LRVpt.Formula (Fin ((1 + p) + n) ⊕ Fin 0) :=
    inBallParamsE (fun j => Fin.castAdd n (ia j)) (Fin.natAdd (1 + p)) (Fin.castAdd n ic)
  have hα : α.IsQF := inBallParamsE_isQF _ _ _
  let HR : KCCFamily 1 (1 + n) := repToKCCFamily hc ϖ θ hθ.iVF S hS (n := 1 + n) R
  have hHR_rep : HR.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩] (fourierSetting hc S) (Submodule.Quotient.mk F) :=
    repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F R hR
  let KR : KCCFamily 2 n := HR.sliceParam (m := 1) (n := n)
  let F_int : KCCFamily (1 + p) n := (KR.relabel ![iθ, ic']).restrictBall ia ic
  let G_val : KCCFamily (1 + p) 0 :=
    ((HR.sliceParam (n := 0)).relabel (Fin.append ![iθ] (Fin.append ![ic] ia))).mulOPow n ic'
  let f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n := fun b =>
    if hb : b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 then
      mulIFn (settingAtE hc S b) n
        (indBall (settingAtE hc S b) (fun j => b (Fin.natAdd 5 j)) (b (Fin.castAdd n 0))
          hb.1 (fun j => coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
        (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (base_subset_settingAtE hc S b hES))
          (𝔇.fam (b (Fin.castAdd n 1)) E hb.2 hE0))
    else 0
  let g : (b : Fin p → VF M) → IFn (settingAtE hc S b) 0 := fun b =>
    if hb : b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 then
      toKCC (settingAtE hc S b) (oPow' (settingAtE hc S b) n (b (Fin.castAdd n 1)) hb.2
          (coord_mem_settingAtE hc S b _)) •
        kccToIFn0 (settingAtE hc S b)
          (valAt (ifnBc (base_subset_settingAtE hc S b) (Submodule.Quotient.mk F))
            (Fin.append ![b (Fin.castAdd n 0)] (fun j => b (Fin.natAdd 5 j)))
            (append_mem_base (fun j => by rw [Fin.eq_zero j]; exact coord_mem_settingAtE hc S b _)
              (fun j => coord_mem_settingAtE hc S b _)))
    else 0
  have hγ_model (b : Fin p → VF M) (hb : Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b))) :
      b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 ∧
      Valued.v c₂ ≤ Valued.v (b (Fin.castAdd n 1)) ∧
      Valued.v (b (Fin.castAdd n 1)) ≤ Valued.v (b (Fin.castAdd n 0)) ∧
      Valued.v (b (Fin.castAdd n 0)) ≤ Valued.v c₁ ∧
      Valued.v (b (Fin.castAdd n 0)) ≤ Valued.v E ∧
      InBox E (fun j => b (Fin.natAdd 5 j)) := by
    have ⟨h9, hbox⟩ := (holds_inf_iff _ _ _ _).mp hb
    have ⟨h8, hce⟩ := (holds_inf_iff _ _ _ _).mp h9
    have ⟨h7, hhi⟩ := (holds_inf_iff _ _ _ _).mp h8
    have ⟨h6, hcc'⟩ := (holds_inf_iff _ _ _ _).mp h7
    have ⟨h5, hlo⟩ := (holds_inf_iff _ _ _ _).mp h6
    have ⟨h4, hc'0⟩ := (holds_inf_iff _ _ _ _).mp h5
    have ⟨h3, hc0⟩ := (holds_inf_iff _ _ _ _).mp h4
    have ⟨h2, hp2⟩ := (holds_inf_iff _ _ _ _).mp h3
    have ⟨hpE, hp1⟩ := (holds_inf_iff _ _ _ _).mp h2
    have h0 : Fin.append ![⟨θ, hθ.iVF⟩] b 0 = ⟨θ, hθ.iVF⟩ :=
      Fin.append_left ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
    have hEeq : b (Fin.castAdd n 2) = E :=
      (hφEM _).mp (by
        have h := (holds_placeSpecE_model ϖ φE iE (Fin.append ![⟨θ, hθ.iVF⟩] b)).mp hpE
        rw [h0] at h
        simpa [iE, Fin.append_right] using h)
    have hc₁eq : b (Fin.castAdd n 3) = c₁ :=
      (hφ₁M _).mp (by
        have h := (holds_placeSpecE_model ϖ φ₁ ic₁ (Fin.append ![⟨θ, hθ.iVF⟩] b)).mp hp1
        rw [h0] at h
        simpa [ic₁, Fin.append_right] using h)
    have hc₂eq : b (Fin.castAdd n 4) = c₂ :=
      (hφ₂M _).mp (by
        have h := (holds_placeSpecE_model ϖ φ₂ ic₂ (Fin.append ![⟨θ, hθ.iVF⟩] b)).mp hp2
        rw [h0] at h
        simpa [ic₂, Fin.append_right] using h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ic, holds_nonzeroParamE_model, Fin.append_right] using hc0
    · simpa [ic', holds_nonzeroParamE_model, Fin.append_right] using hc'0
    · simpa [ic₂, ic', hc₂eq, holds_leValParamE_model, Fin.append_right] using hlo
    · simpa [ic', ic, holds_leValParamE_model, Fin.append_right] using hcc'
    · simpa [ic, ic₁, hc₁eq, holds_leValParamE_model, Fin.append_right] using hhi
    · simpa [ic, iE, hEeq, holds_leValParamE_model, Fin.append_right] using hce
    · simpa [iE, ia, hEeq, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right] using hbox
  obtain ⟨N₀, hN₀⟩ := proposition_3_5_5_family_integral_E hc D ϖ θ hU hθ S hS γ hγ α hα f
    (fun b hb => by
      obtain ⟨hc0, hc'0, _, _, _, _, _⟩ := hγ_model b hb
      dsimp only [f]
      rw [dite_eq_left ⟨hc0, hc'0⟩]
      have hset : {x : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))} =
          {x : Fin n → VF M | ∀ j, Valued.v (x j - b (Fin.natAdd 5 j)) < Valued.v (b (Fin.castAdd n 0))} := by
        ext x
        simp only [Set.mem_ofPred_eq, α, holds_inBallParamsE_model, Fin.append_left,
          Fin.append_right, ia, ic]
      rw [hset]
      exact mulIFn_indBall_mem_ifnAKCC _ _ hc0 _ _ _)
    g
    (fun b hb => by
      obtain ⟨hc0, hc'0, hlo, hcc', hhi, hce, hba⟩ := hγ_model b hb
      dsimp only [f, g]
      rw [dite_eq_left ⟨hc0, hc'0⟩, dite_eq_left ⟨hc0, hc'0⟩,
        integralIFn_smul, integralIFn_kccToIFn0]
      rw [valAt_append_singleton_eq _ _ _ (coord_mem_settingAtE hc S b _)
          (fun j => coord_mem_settingAtE hc S b _),
        hF (settingAtE hc S b) (base_subset_settingAtE hc S b)
          (b (Fin.castAdd n 0)) hc0 (coord_mem_settingAtE hc S b _)
          (fun j => b (Fin.natAdd 5 j)) (fun j => coord_mem_settingAtE hc S b _) (hlo.trans hcc') hhi hba]
      exact 𝔇.coh (settingAtE hc S b) (base_subset_settingAtE hc S b)
        (b (Fin.castAdd n 0)) (b (Fin.castAdd n 1)) E hc0 hc'0 hE0
        (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _) (base_subset_settingAtE hc S b hES)
        (fun j => b (Fin.natAdd 5 j)) (fun j => coord_mem_settingAtE hc S b _) hcc' hba hce)
    F_int G_val
    (fun b hb => by
      obtain ⟨hc0, hc'0, hlo, hcc', hhi, hce, hba⟩ := hγ_model b hb
      dsimp only [f, F_int]
      rw [dite_eq_left ⟨hc0, hc'0⟩]
      obtain ⟨gSlice, hgRep, hgVal⟩ := HR.sliceParam_representsAt (m := 1) (n := n) hc ϖ
        ![⟨θ, hθ.iVF⟩] (base_subset_settingAtE hc S b) (Submodule.Quotient.mk F) hHR_rep
        ![b (Fin.castAdd n 1)] (fun j => by rw [Fin.eq_zero j]; exact coord_mem_settingAtE hc S b _)
      have hKR_rel : (KR.relabel ![iθ, ic']).RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b)
          (settingAtE hc S b) gSlice := by
        apply KCCFamily.relabel_representsAt
        have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ ![iθ, ic'] =
            Fin.append ![⟨θ, hθ.iVF⟩] ![b (Fin.castAdd n 1)] := by
          rw [append_one_one]
          funext u; fin_cases u
          · simp [iθ, Fin.append_left]
          · simp [ic', Fin.append_right]
        rw [hcomp]
        exact hgRep
      have hr := KCCFamily.restrictBall_representsAt hc ϖ _ ia ic
        (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) _
        (by simpa [ic, Fin.append_right] using hc0)
        (fun j => by simpa [ia, Fin.append_right] using coord_mem_settingAtE hc S b (Fin.natAdd 5 j))
        (by simpa [ic, Fin.append_right] using coord_mem_settingAtE hc S b (Fin.castAdd n 0)) hKR_rel
      have ha_eq : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ ia = fun j => b (Fin.natAdd 5 j) := by
        funext j; simp [ia, Fin.append_right]
      have hc_eq : Fin.append ![⟨θ, hθ.iVF⟩] b ic = b (Fin.castAdd n 0) := by
        simp [ic, Fin.append_right]
      have hmul_eq : mulIFn (settingAtE hc S b) n
          (indBall (settingAtE hc S b) (fun j => b (Fin.natAdd 5 j)) (b (Fin.castAdd n 0))
            hc0 (fun j => coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _)) gSlice =
          mulIFn (settingAtE hc S b) n
          (indBall (settingAtE hc S b) (fun j => b (Fin.natAdd 5 j)) (b (Fin.castAdd n 0))
            hc0 (fun j => coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
          (ifnBc (sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b _) (base_subset_settingAtE hc S b hES))
            (𝔇.fam (b (Fin.castAdd n 1)) E hc'0 hE0)) := by
        refine ifn_ext fun x => ?_
        rw [valueKCC_mulIFn, valueKCC_mulIFn]
        by_cases hx : ∀ j, Valued.v (x j - b (Fin.natAdd 5 j)) < Valued.v (b (Fin.castAdd n 0))
        · congr 1
          rw [valueKCC_eq_valAt, valueKCC_eq_valAt]
          have hxE : InBox E x := fun j => by
            have h1 : x j = (x j - b (Fin.natAdd 5 j)) + b (Fin.natAdd 5 j) := by ring
            rw [h1]
            exact (Valuation.map_add _ _ _).trans (max_le ((hx j).le.trans hce) (hba j))
          have h1 := hgVal (ext0 (settingAtE hc S b) x) (base_subset_ext0 _ x) x (coord_mem_ext0 x)
          rw [h1, valAt_append_singleton_eq _ _ _ (base_subset_ext0 _ x (coord_mem_settingAtE hc S b _))
              (coord_mem_ext0 x),
            hF (ext0 (settingAtE hc S b) x)
              ((base_subset_settingAtE hc S b).trans (base_subset_ext0 _ x))
              (b (Fin.castAdd n 1)) hc'0 (base_subset_ext0 _ x (coord_mem_settingAtE hc S b _))
              x (coord_mem_ext0 x) hlo (hcc'.trans hhi) hxE,
            FourierSection5.Bdd.ifnBc_ifnBc]
        · rw [valueKCC_indBall_not_mem _ _ hc0 _ _ x hx, zero_mul, zero_mul]
      rw [← hmul_eq]
      simpa only [ha_eq, hc_eq] using hr)
    (fun b hb => by
      obtain ⟨hc0, hc'0, _, _, _, _, _⟩ := hγ_model b hb
      dsimp only [g, G_val]
      rw [dite_eq_left ⟨hc0, hc'0⟩]
      have h1 : ((HR.sliceParam (n := 0)).relabel (Fin.append ![iθ] (Fin.append ![ic] ia))).RepresentsAt
          hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
          (kccToIFn0 (settingAtE hc S b)
            (valAt (ifnBc (base_subset_settingAtE hc S b) (Submodule.Quotient.mk F))
              (Fin.append ![b (Fin.castAdd n 0)] (fun j => b (Fin.natAdd 5 j)))
              (append_mem_base (fun j => by rw [Fin.eq_zero j]; exact coord_mem_settingAtE hc S b _)
                (fun j => coord_mem_settingAtE hc S b _)))) := by
        apply KCCFamily.relabel_representsAt
        have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ Fin.append ![iθ] (Fin.append ![ic] ia) =
            Fin.append ![⟨θ, hθ.iVF⟩] (Fin.append ![b (Fin.castAdd n 0)] (fun j => b (Fin.natAdd 5 j))) := by
          funext u
          refine Fin.addCases (fun j => ?_) (fun j => ?_) u
          · rw [Fin.eq_zero j]; simp [iθ, Fin.append_left]
          · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
            · rw [Fin.eq_zero l]; simp [ic, Fin.append_left, Fin.append_right]
            · simp [ia, Fin.append_right]
        rw [hcomp]
        exact HR.evalAt_representsAt hc ϖ ![⟨θ, hθ.iVF⟩] (base_subset_settingAtE hc S b)
          (Submodule.Quotient.mk F) hHR_rep
          (Fin.append ![b (Fin.castAdd n 0)] (fun j => b (Fin.natAdd 5 j)))
          (append_mem_base (fun j => by rw [Fin.eq_zero j]; exact coord_mem_settingAtE hc S b _)
            (fun j => coord_mem_settingAtE hc S b _))
      have hm := KCCFamily.mulOPow_representsAt hc ϖ _ n ic'
        (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) rfl
        (by simpa [ic', Fin.append_right] using hc'0)
        (by simpa [ic', Fin.append_right] using coord_mem_settingAtE hc S b (Fin.castAdd n 1)) _ h1
      have hc'_eq : Fin.append ![⟨θ, hθ.iVF⟩] b ic' = b (Fin.castAdd n 1) := by
        simp [ic', Fin.append_right]
      simpa only [hc'_eq] using hm)
  obtain ⟨N₁, hN₁⟩ := (eventually_largePE_iff _).mp (hφEL.and (hφ₁L.and hφ₂L))
  refine ⟨max N₀ N₁, fun T hT ψ hψ c c' a hc0 hc'0 hET0 hlo hcc' hhi hce haE => ?_⟩
  obtain ⟨hEL, h₁L, h₂L⟩ := hN₁ T ((le_max_right _ _).trans_lt hT)
  let b : Fin p → T.toPointedLocalField.carrier := Fin.append ![c, c', ET T, c₁T T, c₂T T] a
  have h0T : Fin.append ![T.theta] b 0 = T.theta :=
    Fin.append_left ![T.theta] b (0 : Fin 1)
  have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 := by
    refine (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨
      (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨
        (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩,
        ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [holdsAt_placeSpecE_local, h0T]
      simpa [b, iE, Fin.append_right, Fin.append_left] using (hEL (ET T)).mpr rfl
    · rw [holdsAt_placeSpecE_local, h0T]
      simpa [b, ic₁, Fin.append_right, Fin.append_left] using (h₁L (c₁T T)).mpr rfl
    · rw [holdsAt_placeSpecE_local, h0T]
      simpa [b, ic₂, Fin.append_right, Fin.append_left] using (h₂L (c₂T T)).mpr rfl
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ic, Fin.append_right, Fin.append_left] using hc0
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ic', Fin.append_right, Fin.append_left] using hc'0
    · rw [holdsAt_leValParamE_local]; simpa [b, ic₂, ic', Fin.append_right, Fin.append_left] using hlo
    · rw [holdsAt_leValParamE_local]; simpa [b, ic', ic, Fin.append_right, Fin.append_left] using hcc'
    · rw [holdsAt_leValParamE_local]; simpa [b, ic, ic₁, Fin.append_right, Fin.append_left] using hhi
    · rw [holdsAt_leValParamE_local]; simpa [b, ic, iE, Fin.append_right, Fin.append_left] using hce
    · rw [holdsAt_inBoxParamsE_local _ _ _ _ (by simpa [b, iE, Fin.append_right, Fin.append_left] using hET0)]
      simpa [b, iE, ia, Function.comp_def, Fin.append_right, Fin.append_left] using haE
  have hint := hN₀ T ((le_max_left _ _).trans_lt hT) ψ hψ b hγT
  have hLHS : G_val.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) Fin.elim0 =
      ((dxMeasure T.toPointedLocalField.carrier n
        (cube T.toPointedLocalField.carrier 0 (ordZ T.toPointedLocalField.carrier c'))).toReal : ℂ) *
      locCE hc ϖ θ hθ.iVF S hS R T ψ (Fin.append ![c] a) := by
    dsimp only [G_val]
    rw [KCCFamily.mulOPow_loc _ _ _ _ _ _ _ (by simpa [b, ic', Fin.append_right, Fin.append_left] using hc'0),
      KCCFamily.relabel_loc]
    have hc'1 : Fin.append ![T.theta] b ic' = c' := by simp [b, ic', Fin.append_right, Fin.append_left]
    have hcomp : Fin.append ![T.theta] b ∘ Fin.append ![iθ] (Fin.append ![ic] ia) =
        Fin.append ![T.theta] (Fin.append ![c] a) := by
      funext u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · rw [Fin.eq_zero j]; simp [iθ, Fin.append_left]
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · rw [Fin.eq_zero l]; simp [b, ic, Fin.append_left, Fin.append_right]
        · simp [b, ia, Fin.append_right]
    rw [hc'1, hcomp, KCCFamily.sliceParam_loc, append_elim0 (Fin.append ![c] a) Fin.elim0,
      repToKCCFamily_loc_eq_locCE]
  have hset : {x : Fin n → T.toPointedLocalField.carrier |
      T.toPointedLocalField.HoldsAt α (Fin.append (Fin.append ![T.theta] b) x) Fin.elim0} =
      cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c) := by
    ext x
    simp only [Set.mem_ofPred_eq, α]
    rw [holdsAt_inBallParamsE_local _ _ _ _ _
      (by simpa [b, ic, Fin.append_left, Fin.append_right] using hc0)]
    have hc1 : Fin.append (Fin.append ![T.theta] b) x (Fin.castAdd n ic) = c := by
      simp [b, ic, Fin.append_left, Fin.append_right]
    have ha1 : Fin.append (Fin.append ![T.theta] b) x ∘ (fun j => Fin.castAdd n (ia j)) = a := by
      funext j; simp [b, ia, Fin.append_left, Fin.append_right]
    have hx1 : Fin.append (Fin.append ![T.theta] b) x ∘ Fin.natAdd (1 + p) = x := by
      funext j; simp [Fin.append_right]
    rw [hc1, ha1, hx1]
  rw [hLHS, hset] at hint
  rw [hint]
  refine setIntegral_congr_fun (UniformAux.measurableSet_cube _ _ _) fun x hx => ?_
  dsimp only [F_int, KR]
  have ha1 : Fin.append ![T.theta] b ∘ ia = a := by funext j; simp [b, ia, Fin.append_right]
  have hc1 : Fin.append ![T.theta] b ic = c := by simp [b, ic, Fin.append_right, Fin.append_left]
  rw [KCCFamily.restrictBall_loc _ _ _ _ _ _ _ (by rw [hc1]; exact hc0) (by rw [ha1, hc1]; exact hx),
    KCCFamily.relabel_loc]
  have hcomp : Fin.append ![T.theta] b ∘ ![iθ, ic'] = Fin.append ![T.theta] ![c'] := by
    rw [append_one_one]
    funext u; fin_cases u
    · simp [iθ, Fin.append_left]
    · simp [b, ic', Fin.append_right, Fin.append_left]
  rw [hcomp, KCCFamily.sliceParam_loc, repToKCCFamily_loc_eq_locCE]

end BoundedRangeDistE

end SpecializingHK.PaperIII.Section6
