import SpecializingHK.PaperIII.Section3.ClosureAuxPhase

/-!
# Auxiliary constructions for `Closure.lean`: Fourier transform of Schwartz families

Proves `family_fourier_closed_aux` (hence `family_fourier_closed`):
1. `VFRingTerm m` and `paramRatSubfield`: terms in `ℤ[ϖ, c₁, …, c_m]` and their subfield of
   quotients `ℚ(ϖ, c) ⊆ VF M`;
2. `exists_rat_bound_of_mem_extendVF`: every nonzero `r₀` in the base of `(fourierSetting hc S).extendVF c`
   satisfies `|ϖ · P(c)| < |Q(c) · r₀|` for some `P, Q : VFRingTerm m` with `P(c) ≠ 0`, `Q(c) ≠ 0`;
3. `atRadiusM` and `worksFormula`: first-order `LRVpt`-formulas certifying that `r` is a uniform
   radius of constancy of every summand `X_i(c)` with `|ϖ · P(c)| < |Q(c) · r|`;
4. Compactness via `S.saturated.finite_subcover` yielding a finite list `L_PQ` of pairs `(P, Q)`
   covering `{c : γ(c)}`, from which `e₂(c)` and the QF frequency-box code `freqBoxCode L_PQ n`
   are built and plugged into `phaseObject` + `phasePintCode`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open scoped BigOperators
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section2 (VF RV RVInfinity Gamma vfValue finiteValue Mixed)
open DiamondIntegral.Section3 (GammaGroundContext gammaGroundFormValue)
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondProduct DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section3.ClosureAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5.CertificateCodes
open SpecializingHK.PaperIII.Section3.SchwartzAux
open SpecializingHK.PaperIII.Section3.UniformAux
open SpecializingHK.PaperIII.Section3.SchwartzFamiliesAux

open private holds_and holds_imp holds_not holds_iInf holds_le holds_eq
  ptValue ptValue_rv ptValue_var ptValue_vfSub ptValue_rvZero ptValue_rvOne
  from SpecializingHK.PaperI.Section4.Transfer
open private isQF_iInf from SpecializingHK.PaperI.Section4.Guards

/-! ### Part 1: Polynomial ring terms `VFRingTerm m` and subfield `ℚ(ϖ, c)` -/

section VFRingTerms

inductive VFRingTerm (m : ℕ) : Type
  | pt : VFRingTerm m
  | var (j : Fin m) : VFRingTerm m
  | zero : VFRingTerm m
  | one : VFRingTerm m
  | add (P Q : VFRingTerm m) : VFRingTerm m
  | neg (P : VFRingTerm m) : VFRingTerm m
  | mul (P Q : VFRingTerm m) : VFRingTerm m

namespace VFRingTerm

def eval {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {m : ℕ}
    (ϖv : VF M) (c : Fin m → VF M) : VFRingTerm m → VF M
  | .pt => ϖv
  | .var j => c j
  | .zero => 0
  | .one => 1
  | .add P Q => P.eval ϖv c + Q.eval ϖv c
  | .neg P => - P.eval ϖv c
  | .mul P Q => P.eval ϖv c * Q.eval ϖv c

def toTerm {m : ℕ} {α : Type} (varMap : Fin m → α) : VFRingTerm m → LRVpt.Term α
  | .pt => tPt
  | .var j => Term.var (varMap j)
  | .zero => vfZeroT
  | .one => vfOneT
  | .add P Q => vfAddT (P.toTerm varMap) (Q.toTerm varMap)
  | .neg P => Term.func (Sum.inl Fn.vfNeg) ![P.toTerm varMap]
  | .mul P Q => vfMulT (P.toTerm varMap) (Q.toTerm varMap)

theorem realize_toTerm {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) {m : ℕ}
    (varMap : Fin m → α) (s : α → M) (c : Fin m → VF M)
    (hs : ∀ j, s (varMap j) = (c j).val) (P : VFRingTerm m) :
    (P.toTerm varMap).realize (M := Pointed M ϖ) s = (P.eval (ptVF ϖ hU) c).val := by
  let FM := ambientField (K := M)
  induction P with
  | pt => rfl
  | var j => exact hs j
  | zero => exact realize_vfZeroT FM.pack ϖ s FM.zero.symm
  | one => exact realize_vfOneT FM.pack ϖ s FM.one.symm
  | add P Q ihP ihQ =>
    exact realize_vfAddT FM.pack ϖ s (fun a b => (FM.add a b).symm) ihP ihQ
  | neg P ihP =>
    refine (Term.realize_functions_apply₁ (M := Pointed M ϖ) (f := Sum.inl Fn.vfNeg)
      (t := P.toTerm varMap) (v := s)).trans ?_
    change iVFNeg _ = _
    rw [ihP]
    exact (FM.neg (P.eval (ptVF ϖ hU) c)).symm
  | mul P Q ihP ihQ =>
    exact realize_vfMulT FM.pack ϖ s (fun a b => (FM.mul a b).symm) ihP ihQ

theorem eval_mem_extendVF {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {m : ℕ} (c : Fin m → VF M) (P : VFRingTerm m) :
    (P.eval (ptVF ϖ hU) c).val ∈ (((fourierSetting hc S).extendVF c).C.base : Set M) := by
  let Tc := (fourierSetting hc S).extendVF c
  induction P with
  | pt =>
    have hmemS : (ptVF ϖ hU).val ∈ (S.base : Set M) := ptVF_mem_base hc ϖ hU S hS
    change (ptVF ϖ hU).val ∈ (Tc.C.base : Set M)
    rw [extendVF_base_eq]
    exact (subset_closureBase _).1 (Or.inl hmemS)
  | var j =>
    change (c j).val ∈ (Tc.C.base : Set M)
    rw [extendVF_base_eq]
    exact (subset_closureBase _).1 (Or.inr ⟨j, rfl⟩)
  | zero => exact Tc.zero_mem_base
  | one => exact Tc.one_mem_base
  | add P Q ihP ihQ => exact ec_add_mem Tc _ _ ihP ihQ
  | neg P ihP => exact neg_mem_base ihP
  | mul P Q ihP ihQ =>
    exact base_closed (Bounded.vf_mul_mem_closure (mem_closure_of_mem ihP) (mem_closure_of_mem ihQ))

end VFRingTerm

/-- The subfield `ℚ(ϖ, c) ⊆ VF M` of quotients `P(ϖ, c) / Q(ϖ, c)` (`Q(ϖ, c) ≠ 0`). -/
def paramRatSubfield {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {m : ℕ}
    (ϖv : VF M) (c : Fin m → VF M) : Subfield (VFType (M := M)) where
  carrier := {x : VF M | ∃ (P Q : VFRingTerm m), Q.eval ϖv c ≠ 0 ∧
    x = P.eval ϖv c * (Q.eval ϖv c)⁻¹}
  mul_mem' := by
    rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
    refine ⟨.mul P₁ P₂, .mul Q₁ Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
    dsimp only [VFRingTerm.eval]
    rw [mul_inv]
    ring
  one_mem' := ⟨.one, .one, one_ne_zero, by simp [VFRingTerm.eval]⟩
  add_mem' := by
    rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
    refine ⟨.add (.mul P₁ Q₂) (.mul P₂ Q₁), .mul Q₁ Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
    dsimp only [VFRingTerm.eval]
    field_simp
  zero_mem' := ⟨.zero, .one, one_ne_zero, by simp [VFRingTerm.eval]⟩
  neg_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    refine ⟨.neg P, Q, hQ, ?_⟩
    dsimp only [VFRingTerm.eval]
    ring
  inv_mem' := by
    rintro x ⟨P, Q, hQ, rfl⟩
    by_cases hP : P.eval ϖv c = 0
    · exact ⟨.zero, .one, one_ne_zero, by simp [VFRingTerm.eval, hP]⟩
    · refine ⟨Q, P, hP, ?_⟩
      rw [mul_inv, inv_inv, mul_comm]

private theorem paramRat_substructure {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) {m : ℕ} (c : Fin m → VF M) :
    ∃ N : LRV.Substructure M, ϖ ∈ (N : Set M) ∧ (∀ j, (c j).val ∈ (N : Set M)) ∧
      valueGroup (N : Set M) ⊆
        {δ : Gamma M | ∃ (y : VF M) (hy0 : y ≠ 0),
          y ∈ paramRatSubfield (ptVF ϖ hU) c ∧ vfFiniteValue y hy0 = δ} := by
  let ϖv : VFType (M := M) := ptVF ϖ hU
  let F := paramRatSubfield ϖv c
  let v := SpecializingHK.PaperI.Section3.ambientValuation (M := M)
  let u := v.comap F.subtype
  have hϖ0 : ϖv ≠ 0 := ptVF_ne_zero ϖ hU
  have hϖ1 : v ϖv < 1 := ptVF_v_lt_one ϖ hU
  have hϖF : ϖv ∈ F := ⟨.pt, .one, one_ne_zero, by simp [VFRingTerm.eval]⟩
  have hcF (j : Fin m) : c j ∈ F := ⟨.var j, .one, one_ne_zero, by simp [VFRingTerm.eval]⟩
  let : IsAlgClosed (VFType (M := M)) := VFAlgClosed.isAlgClosed_vfType
  let : VFRV v ⊨ Axioms.ACVF := vfrv_model_ACVF v ⟨ϖv, hϖ0, hϖ1⟩
  let θ := ACVFQE.Models.ConcreteValued.fieldEquiv v
  let K := θ.symm.toRingHom
  have hK (x y : VFType (M := VFRV v)) :
      VFValued.predV (K x) (K y) ↔ VFValued.predV x y :=
    (Values.presentation_compatible _ _).trans
      (ACVFQE.Models.ConcreteValued.fieldEquiv_valuation v x y).symm
  have hvc : CanonicalStructure.IsCanonical (M := VFRV v) :=
    ACVFQE.Models.ConcreteValued.canonical v
  let e := (ValuedModelMap.toSortedEmbedding K hK).toLRVEmbedding
    inferInstance inferInstance hvc hc
  let : u.HasExtension v := ⟨fun _ _ => Iff.rfl⟩
  let g := e.comp (ACVFQE.Models.ConcreteValued.extension u v)
  let N := g.toHom.range
  have hVF (x : F) : g (Sum.inl x) = x.val.val := by
    change (ValuedModelMap.components K hK).carrierMap (θ x.val).val = x.val.val
    rw [(ValuedModelMap.components K hK).carrierMap_vf (θ x.val).property]
    exact congrArg Subtype.val (θ.symm_apply_apply x.val)
  have hRV (x : F) : g (Sum.inr (RVCalc.rv u x)) = iRv x.val.val := by
    have hm := g.map_fun Fn.rvMap (![Sum.inl x] : Fin 1 → VFRV u)
    have he : g ∘ (![Sum.inl x] : Fin 1 → VFRV u) = ![x.val.val] := by
      funext i
      rw [Fin.eq_zero i]
      exact hVF x
    rw [he] at hm
    exact (congrArg g (ACVFQE.Models.ConcreteValued.rvMap_eq u x)).symm.trans hm
  refine ⟨N, ⟨Sum.inl ⟨ϖv, hϖF⟩, hVF ⟨ϖv, hϖF⟩⟩,
    fun j => ⟨Sum.inl ⟨c j, hcF j⟩, hVF ⟨c j, hcF j⟩⟩, ?_⟩
  rintro γ ⟨t, htN, rfl⟩
  obtain ⟨z, hz⟩ := htN
  rcases z with y | y
  · exfalso
    have hvf : iVF (g (Sum.inl y)) := by rw [hVF]; exact y.val.property
    exact TypedModelMap.not_rv_of_vf hvf (hz ▸ t.val.property)
  · obtain ⟨y, rfl⟩ := ACVFQE.Models.ConcreteValued.rv_surjective u y
    have hrv_eq : iRv y.val.val = t.val.val := (hRV y).symm.trans hz
    have hy0 : y.val ≠ 0 := by
      intro h0
      apply t.property
      apply Subtype.ext
      rw [← hrv_eq, h0]
      exact RVCalc.rv_zero_eq inferInstance
    have hval : DiamondIntegral.Section2.rvFiniteValue t = vfFiniteValue y.val hy0 := by
      apply Subtype.ext
      rw [DiamondIntegral.Section2.rvFiniteValue_val, vfFiniteValue,
        DiamondIntegral.Section2.rvFiniteValue_val]
      exact congrArg Values.vrv (Subtype.ext hrv_eq.symm)
    rw [hval]
    exact ⟨y.val, hy0, y.property, rfl⟩

private theorem finiteValue_pow_eq {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x : VF M) (hx : x ≠ 0) :
    ∀ k : ℕ, finiteValue (x ^ k) (pow_ne_zero k hx) = (finiteValue x hx) ^ k
  | 0 => by
    apply Subtype.ext
    simp only [pow_zero]
    change vfValue (1 : VF M) = (1 : Gamma M).val
    exact vfValue_one'
  | k + 1 => by
    have ih := finiteValue_pow_eq x hx k
    apply Subtype.ext
    change vfValue (x ^ (k + 1)) = ((finiteValue x hx) ^ (k + 1)).val
    rw [pow_succ, pow_succ, Values.gamma_val_mul, ← ih]
    exact Values.vf_value_mul (x ^ k) x

theorem exists_rat_bound_of_mem_extendVF {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {m : ℕ} (c : Fin m → VF M) (r₀ : VF M) (hr₀ : r₀ ≠ 0)
    (hr₀T : r₀.val ∈ (((fourierSetting hc S).extendVF c).C.base : Set M)) :
    ∃ P Q : VFRingTerm m,
      P.eval (ptVF ϖ hU) c ≠ 0 ∧ Q.eval (ptVF ϖ hU) c ≠ 0 ∧
      Valued.v (ptVF ϖ hU * P.eval (ptVF ϖ hU) c) <
        Valued.v (Q.eval (ptVF ϖ hU) c * r₀) := by
  let ϖv := ptVF ϖ hU
  have hϖ1 : Valued.v ϖv < 1 := ptVF_v_lt_one ϖ hU
  by_cases hr1 : (1 : ModelValueGroup M) ≤ Valued.v r₀
  · refine ⟨.one, .one, one_ne_zero, one_ne_zero, ?_⟩
    dsimp only [VFRingTerm.eval]
    rw [mul_one, one_mul]
    exact lt_of_lt_of_le hϖ1 hr1
  · have hr_lt1 : Valued.v r₀ < 1 := lt_of_not_ge hr1
    let Tc := (fourierSetting hc S).extendVF c
    let γ : Gamma M := finiteValue r₀ hr₀
    have hγ : Bounded.GammaNamed (Tc.C.base : Set M) γ := Tc.value_named r₀ hr₀ hr₀T
    obtain ⟨N, hϖN, hcN, hvalN⟩ := paramRat_substructure hc ϖ hU c
    have hS_le : (S.base : Set M) ⊆ (closureBase (⟨(N : Set M), ∅⟩ : Base (M := M))).real := by
      intro x hx
      rw [hS] at hx
      have h1 : x ∈ (closureBase (⟨{ϖ}, ∅⟩ : Base (M := M))).real := by
        obtain ⟨σ, hσ⟩ := hx
        exact ⟨σ, (dcl_base_empty_iff {ϖ} σ x).mpr hσ⟩
      exact (closureBase_mono (B := (⟨{ϖ}, ∅⟩ : Base (M := M)))
        (C := (⟨(N : Set M), ∅⟩ : Base (M := M)))
        (Set.singleton_subset_iff.mpr hϖN) (Set.empty_subset _)).1 h1
    have hTc_le : (Tc.C.base : Set M) ⊆ (closureBase (⟨(N : Set M), ∅⟩ : Base (M := M))).real := by
      rw [extendVF_base_eq]
      have hle := closureBase_mono
        (B := ⟨(fourierSetting hc S).base.real ∪ Set.range (fun j => (c j).val),
          (fourierSetting hc S).base.gamma ∪ ∅⟩)
        (C := closureBase (⟨(N : Set M), ∅⟩ : Base (M := M)))
        (by
          rintro x (hx | ⟨j, rfl⟩)
          · exact hS_le hx
          · exact (subset_closureBase _).1 (hcN j))
        (by
          rintro δ (hδ | hδ)
          · have hδ' := (closureBase_mono (B := ⟨vfPointsOf S, ∅⟩)
              (C := closureBase (⟨(N : Set M), ∅⟩ : Base (M := M)))
              (fun x hx => hS_le hx.1) (Set.empty_subset _)).2 hδ
            rwa [closureBase_idempotent] at hδ'
          · exact hδ.elim)
      rw [closureBase_idempotent] at hle
      exact hle.1
    have hγ_Tc : γ ∈ (closureBase (⟨(Tc.C.base : Set M), ∅⟩ : Base (M := M))).gamma :=
      (gamma_real_codes_iff hc (Tc.C.base : Set M) {γ}).mpr hγ
    have hγ_N_base : γ ∈ (closureBase (⟨(N : Set M), ∅⟩ : Base (M := M))).gamma := by
      have hle := closureBase_mono (B := (⟨(Tc.C.base : Set M), ∅⟩ : Base (M := M)))
        (C := closureBase (⟨(N : Set M), ∅⟩ : Base (M := M))) hTc_le (Set.empty_subset _)
      rw [closureBase_idempotent] at hle
      exact hle.2 hγ_Tc
    have hγ_N : (N : Set M).Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {γ}} :=
      (gamma_real_codes_iff hc (N : Set M) {γ}).mp hγ_N_base
    have hcode : DiamondIntegral.Section2.GammaStable.codeSet ({fun _ => γ} : Set (Fin 1 → Gamma M)) =
        {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {γ}} := by
      ext z
      constructor
      · rintro ⟨hp, hmem⟩
        have hp0 := hp 0
        refine ⟨hp0.1, hp0.2, ?_⟩
        have h0 := congrFun (Set.mem_singleton_iff.mp hmem) 0
        exact Set.mem_singleton_iff.mpr (by
          have hd := DiamondIntegral.Section2.GammaStable.decode_val hp 0
          exact Subtype.ext (hd.symm.trans (congrArg Subtype.val h0)))
      · rintro ⟨hRV, hne, hmem⟩
        have hp : ∀ i : Fin 1, iRV (z i) ∧ z i ≠ iRVZero := fun i => by
          rw [Subsingleton.elim i 0]; exact ⟨hRV, hne⟩
        refine ⟨hp, Set.mem_singleton_iff.mpr (funext fun i => ?_)⟩
        rw [Subsingleton.elim i 0]
        apply Subtype.ext
        rw [DiamondIntegral.Section2.GammaStable.decode_val hp 0]
        exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)
    obtain ⟨k, hk, hmem⟩ := mem_divisibleHull_of_definable hc S N γ (hcode.symm ▸ hγ_N)
    obtain ⟨y, hy0, ⟨P, Q, hQ, rfl⟩, hyval⟩ := hvalN hmem
    have hP : P.eval ϖv c ≠ 0 := by
      intro h0
      apply hy0
      change P.eval ϖv c * (Q.eval ϖv c)⁻¹ = 0
      rw [h0, zero_mul]
    refine ⟨P, Q, hP, hQ, ?_⟩
    have hvf_eq : vfValue (r₀ ^ k) = vfValue (P.eval ϖv c * (Q.eval ϖv c)⁻¹) := by
      have h1 : (finiteValue (r₀ ^ k) (pow_ne_zero k hr₀)).val = (γ ^ k).val :=
        congrArg Subtype.val (finiteValue_pow_eq r₀ hr₀ k)
      have h2 : (vfFiniteValue (P.eval ϖv c * (Q.eval ϖv c)⁻¹) hy0).val =
          vfValue (P.eval ϖv c * (Q.eval ϖv c)⁻¹) :=
        DiamondIntegral.Section2.rvFiniteValue_val _
      exact h1.trans ((congrArg Subtype.val hyval.symm).trans h2)
    have hv_eq : Valued.v (P.eval ϖv c * (Q.eval ϖv c)⁻¹) = Valued.v (r₀ ^ k) :=
      le_antisymm ((vle_iff _ _).mp (le_of_eq hvf_eq)) ((vle_iff _ _).mp (le_of_eq hvf_eq.symm))
    have hpow_le : (Valued.v r₀) ^ k ≤ Valued.v r₀ := by
      have haux : ∀ n : ℕ, (Valued.v r₀) ^ (n + 1) ≤ Valued.v r₀ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ]
          calc (Valued.v r₀) ^ (n + 1) * Valued.v r₀
              ≤ Valued.v r₀ * 1 := mul_le_mul' ih hr_lt1.le
            _ = Valued.v r₀ := mul_one _
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact haux m'
    rw [map_mul, map_inv₀, map_pow] at hv_eq
    have hQpos : 0 < Valued.v (Q.eval ϖv c) := v_pos hQ
    have hPpos : 0 < Valued.v (P.eval ϖv c) := v_pos hP
    have hPQr : Valued.v (P.eval ϖv c) ≤ Valued.v (Q.eval ϖv c) * Valued.v r₀ := by
      calc Valued.v (P.eval ϖv c)
          = (Valued.v (P.eval ϖv c) * (Valued.v (Q.eval ϖv c))⁻¹) * Valued.v (Q.eval ϖv c) := by
            rw [mul_assoc, inv_mul_cancel₀ hQpos.ne', mul_one]
        _ = (Valued.v r₀) ^ k * Valued.v (Q.eval ϖv c) := by rw [hv_eq]
        _ ≤ Valued.v r₀ * Valued.v (Q.eval ϖv c) := mul_le_mul_of_nonneg_right hpow_le zero_le
        _ = Valued.v (Q.eval ϖv c) * Valued.v r₀ := mul_comm _ _
    rw [map_mul, map_mul]
    calc Valued.v ϖv * Valued.v (P.eval ϖv c)
        < 1 * Valued.v (P.eval ϖv c) := mul_lt_mul_of_pos_right hϖ1 hPpos
      _ = Valued.v (P.eval ϖv c) := one_mul _
      _ ≤ Valued.v (Q.eval ϖv c) * Valued.v r₀ := hPQr

end VFRingTerms

/-! ### Part 2: `atRadiusM` and `worksFormula` -/

section AtRadiusM

private abbrev RadiusParamsM (m : ℕ) := (Fin m ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0)
private abbrev ConstVarsM (m K l : ℕ) := (RadiusParamsM m ⊕ (Fin K ⊕ Fin l)) ⊕ (Fin K ⊕ Fin 0)

private def leftConstVarsM {m K l : ℕ} : (Fin m ⊕ Fin 0) ⊕ (Fin K ⊕ Fin l) → ConstVarsM m K l :=
  Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)

private def rightConstVarsM {m K l : ℕ} : (Fin m ⊕ Fin 0) ⊕ (Fin K ⊕ Fin l) → ConstVarsM m K l :=
  Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl)
    (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr ∘ Sum.inr))

private def closeFormulaM (m K l : ℕ) : LRVpt.Formula (ConstVarsM m K l) :=
  Formula.iInf fun i : Fin K =>
    ∼ (PtTerm.le
      (PtTerm.rv (PtTerm.vfSub (Term.var (.inl (.inr (.inl i)))) (Term.var (.inr (.inl i)))))
      (PtTerm.rv (Term.var (.inl (.inl (.inr (.inl 0)))))))

private def rvMulT {β : Type} (s t : LRVpt.Term β) : LRVpt.Term β :=
  Term.func (Sum.inl Fn.rvMul) ![s, t]

private def rvPowT {β : Type} (t : LRVpt.Term β) : ℕ → LRVpt.Term β
  | 0 => PtTerm.rvOne
  | n + 1 => rvMulT (rvPowT t n) t

private def rvProdT {β : Type} : (r : ℕ) → (Fin r → LRVpt.Term β) → LRVpt.Term β
  | 0, _ => PtTerm.rvOne
  | r + 1, f => rvMulT (f 0) (rvProdT r (f ∘ Fin.succ))

private theorem ptValue_of_realize {M α : Type} [LRV.Structure M]
    (ϖ : M) (a : α → M) (t : LRVpt.Term α) {y : M}
    (h : t.realize (M := Pointed M ϖ) a = y) :
    ptValue ϖ a t = y :=
  h

private theorem ptValue_rvOneT {M β : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (a : β → M) :
    ptValue ϖ a (PtTerm.rvOne : LRVpt.Term β) = (1 : CanonicalRV.RVSort M).val := by
  rw [ptValue_rvOne]
  exact RVOperations.one_val.symm

private theorem ptValue_rvMulT {M β : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (a : β → M) {s t : LRVpt.Term β} {x y : CanonicalRV.RVSort M}
    (hs : ptValue ϖ a s = x.val)
    (ht : ptValue ϖ a t = y.val) :
    ptValue ϖ a (rvMulT s t) = (x * y).val := by
  have h : ptValue ϖ a (rvMulT s t) = iRVMul (ptValue ϖ a s) (ptValue ϖ a t) :=
    Term.realize_functions_apply₂ (L := LRVpt) (f := Sum.inl Fn.rvMul) (t₁ := s) (t₂ := t)
      (v := SpecializingHK.PaperI.Section2.Pointed.mk ϖ ∘ a)
  rw [h, hs, ht, ← RVOperations.mul_val]

private theorem ptValue_rvPowT {M β : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (a : β → M) {t : LRVpt.Term β} {x : CanonicalRV.RVSort M}
    (ht : ptValue ϖ a t = x.val) (k : ℕ) :
    ptValue ϖ a (rvPowT t k) = (x ^ k).val := by
  induction k with
  | zero => simp [rvPowT, ptValue_rvOneT]
  | succ k ih =>
    rw [rvPowT, pow_succ]
    exact ptValue_rvMulT ϖ a ih ht

private theorem ptValue_rvProdT {M β : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (a : β → M) :
    ∀ {r : ℕ} (f : Fin r → LRVpt.Term β) (x : Fin r → CanonicalRV.RVSort M),
      (∀ i, ptValue ϖ a (f i) = (x i).val) →
      ptValue ϖ a (rvProdT r f) = (∏ i, x i).val
  | 0, _, _, _ => by simp [rvProdT, ptValue_rvOneT]
  | r + 1, f, x, hf => by
    rw [rvProdT, Fin.prod_univ_succ]
    exact ptValue_rvMulT ϖ a (hf 0) (ptValue_rvProdT ϖ a (f ∘ Fin.succ) (x ∘ Fin.succ)
      (fun i => hf i.succ))

private theorem gamma_val_pow {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (g : Gamma M) : ∀ k : ℕ, (g ^ k).val = (g.val) ^ k
  | 0 => rfl
  | k + 1 => by rw [pow_succ, pow_succ, Values.gamma_val_mul, gamma_val_pow g k]

private theorem gamma_val_prod {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {ι : Type} (s : Finset ι) (f : ι → Gamma M) :
    (∏ i ∈ s, f i).val = ∏ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Values.gamma_val_mul, ih]

private def formDenom {α : Type} (ω : FormCode α) : ℕ :=
  ∏ i : Fin ω.r, (ω.pres i).n

private theorem formDenom_pos {α : Type} (ω : FormCode α) : 0 < formDenom ω :=
  Finset.prod_pos fun i _ => (ω.pres i).pos

private theorem formDenom_dvd {α : Type} (ω : FormCode α) (i : Fin ω.r) :
    (ω.pres i).n ∣ formDenom ω :=
  Finset.dvd_prod_of_mem (fun j => (ω.pres j).n) (Finset.mem_univ i)

private def sameWeightFormula {α δ : Type} (ω : FormCode α) (eL eR : α → δ) : LRVpt.Formula δ :=
  let N := formDenom ω
  let WVars := (δ ⊕ (Fin 0 ⊕ Fin ω.r)) ⊕ (Fin 0 ⊕ Fin ω.r)
  let graphL : LRVpt.Formula WVars := Formula.iInf fun i : Fin ω.r =>
    ((ω.pres i).graph).relabel
      (Sum.elim (fun a => .inl (.inl (eL a))) (fun _ => .inl (.inr (.inr i))))
  let graphR : LRVpt.Formula WVars := Formula.iInf fun i : Fin ω.r =>
    ((ω.pres i).graph).relabel
      (Sum.elim (fun a => .inl (.inl (eR a))) (fun _ => .inr (.inr i)))
  let prodU : LRVpt.Term WVars := rvProdT ω.r fun i =>
    rvPowT (Term.var (.inl (.inr (.inr i)))) (N / (ω.pres i).n)
  let prodV : LRVpt.Term WVars := rvProdT ω.r fun i =>
    rvPowT (Term.var (.inr (.inr i))) (N / (ω.pres i).n)
  exT (exT (graphL ⊓ (graphR ⊓ (PtTerm.le prodU prodV ⊓ PtTerm.le prodV prodU))))

private theorem holds_sameWeightFormula_iff {M α δ : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (ω : FormCode α) (eL eR : α → δ) (a : δ → M)
    (u₁ u₂ : Fin ω.r → RV M) (γ₁ γ₂ : Fin ω.r → Gamma M)
    (hu₁ : ∀ i (t' : M), iRV t' →
      (Holds ϖ (ω.pres i).graph (Sum.elim (a ∘ eL) (fun _ => t')) ↔ t' = (u₁ i).val.val))
    (hu₂ : ∀ i (t' : M), iRV t' →
      (Holds ϖ (ω.pres i).graph (Sum.elim (a ∘ eR) (fun _ => t')) ↔ t' = (u₂ i).val.val))
    (hγ₁ : ∀ i, (γ₁ i) ^ (ω.pres i).n = DiamondIntegral.Section2.rvFiniteValue (u₁ i))
    (hγ₂ : ∀ i, (γ₂ i) ^ (ω.pres i).n = DiamondIntegral.Section2.rvFiniteValue (u₂ i)) :
    Holds ϖ (sameWeightFormula ω eL eR) a ↔ (∏ i, γ₁ i) = (∏ i, γ₂ i) := by
  let N := formDenom ω
  have hNpos : 1 ≤ N := formDenom_pos ω
  have hclear (u : Fin ω.r → RV M) (γ : Fin ω.r → Gamma M)
      (hγ : ∀ i, (γ i) ^ (ω.pres i).n = DiamondIntegral.Section2.rvFiniteValue (u i)) :
      RVOperations.vrvHom (∏ i, (u i).val ^ (N / (ω.pres i).n)) =
        (((∏ i, γ i : Gamma M) ^ N).val) := by
    rw [map_prod]
    have hprod : (∏ i, RVOperations.vrvHom ((u i).val ^ (N / (ω.pres i).n))) =
        ∏ i, ((γ i).val) ^ N := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow]
      have hval : RVOperations.vrvHom (u i).val = ((γ i) ^ (ω.pres i).n).val :=
        (DiamondIntegral.Section2.rvFiniteValue_val (u i)).symm.trans
          (congrArg Subtype.val (hγ i).symm)
      rw [hval, gamma_val_pow, ← pow_mul, Nat.mul_div_cancel' (formDenom_dvd ω i)]
    rw [hprod, gamma_val_pow, gamma_val_prod]
    exact Finset.prod_pow Finset.univ N (fun i => (γ i).val)
  unfold sameWeightFormula
  rw [holds_exT]
  constructor
  · rintro ⟨su, hsu, hinner⟩
    rw [holds_exT] at hinner
    obtain ⟨sv, hsv, hbody⟩ := hinner
    rw [holds_and, holds_and, holds_and] at hbody
    obtain ⟨hGL, hGR, hle1, hle2⟩ := hbody
    have hsu_eq (i : Fin ω.r) : su (Sum.inr i) = (u₁ i).val.val := by
      have hi := (holds_iInf _ _).mp hGL i
      rw [AffineAux.holds_relabel] at hi
      have hcomp : Sum.elim (Sum.elim a su) sv ∘
          Sum.elim (fun x => Sum.inl (Sum.inl (eL x)))
            (fun _ : Fin 1 => Sum.inl (Sum.inr (Sum.inr i))) =
          Sum.elim (a ∘ eL) (fun _ : Fin 1 => su (Sum.inr i)) := by
        funext z; rcases z with z | z <;> rfl
      rw [hcomp] at hi
      exact (hu₁ i (su (Sum.inr i)) (hsu.2 i)).mp hi
    have hsv_eq (i : Fin ω.r) : sv (Sum.inr i) = (u₂ i).val.val := by
      have hi := (holds_iInf _ _).mp hGR i
      rw [AffineAux.holds_relabel] at hi
      have hcomp : Sum.elim (Sum.elim a su) sv ∘
          Sum.elim (fun x => Sum.inl (Sum.inl (eR x)))
            (fun _ : Fin 1 => Sum.inr (Sum.inr i)) =
          Sum.elim (a ∘ eR) (fun _ : Fin 1 => sv (Sum.inr i)) := by
        funext z; rcases z with z | z <;> rfl
      rw [hcomp] at hi
      exact (hu₂ i (sv (Sum.inr i)) (hsv.2 i)).mp hi
    have hpU : ptValue ϖ (Sum.elim (Sum.elim a su) sv) (rvProdT ω.r (fun i =>
        rvPowT (Term.var (.inl (.inr (.inr i)))) (formDenom ω / (ω.pres i).n))) =
        (∏ i, (u₁ i).val ^ (N / (ω.pres i).n)).val :=
      ptValue_rvProdT ϖ _ _ _ (fun i => ptValue_rvPowT ϖ _
        (show ptValue ϖ (Sum.elim (Sum.elim a su) sv) (Term.var (.inl (.inr (.inr i)))) =
          ((u₁ i).val).val from hsu_eq i) _)
    have hpV : ptValue ϖ (Sum.elim (Sum.elim a su) sv) (rvProdT ω.r (fun i =>
        rvPowT (Term.var (.inr (.inr i))) (formDenom ω / (ω.pres i).n))) =
        (∏ i, (u₂ i).val ^ (N / (ω.pres i).n)).val :=
      ptValue_rvProdT ϖ _ _ _ (fun i => ptValue_rvPowT ϖ _
        (show ptValue ϖ (Sum.elim (Sum.elim a su) sv) (Term.var (.inr (.inr i))) =
          ((u₂ i).val).val from hsv_eq i) _)
    rw [holds_le] at hle1 hle2
    rw [hpU, hpV, ← Values.vrv_le_iff] at hle1 hle2
    have hvrv : RVOperations.vrvHom (∏ i, (u₁ i).val ^ (N / (ω.pres i).n)) =
        RVOperations.vrvHom (∏ i, (u₂ i).val ^ (N / (ω.pres i).n)) :=
      le_antisymm hle1 hle2
    rw [hclear u₁ γ₁ hγ₁, hclear u₂ γ₂ hγ₂] at hvrv
    have hpow_eq : (∏ i, γ₁ i : Gamma M) ^ N = (∏ i, γ₂ i : Gamma M) ^ N := Subtype.ext hvrv
    exact le_antisymm
      ((gamma_pow_le_iff hNpos _ _).mp (le_of_eq hpow_eq))
      ((gamma_pow_le_iff hNpos _ _).mp (le_of_eq hpow_eq.symm))
  · intro hprod_eq
    let su : Fin 0 ⊕ Fin ω.r → M := Sum.elim Fin.elim0 (fun i => (u₁ i).val.val)
    let sv : Fin 0 ⊕ Fin ω.r → M := Sum.elim Fin.elim0 (fun i => (u₂ i).val.val)
    have hsu : IsSorted su := ⟨fun i => i.elim0, fun i => (u₁ i).val.property⟩
    have hsv : IsSorted sv := ⟨fun i => i.elim0, fun i => (u₂ i).val.property⟩
    refine ⟨su, hsu, (holds_exT ϖ _ _).mpr ⟨sv, hsv, ?_⟩⟩
    rw [holds_and, holds_and, holds_and]
    refine ⟨(holds_iInf _ _).mpr fun i => ?_, (holds_iInf _ _).mpr fun i => ?_, ?_⟩
    · rw [AffineAux.holds_relabel]
      have hcomp : Sum.elim (Sum.elim a su) sv ∘
          Sum.elim (fun x => Sum.inl (Sum.inl (eL x)))
            (fun _ : Fin 1 => Sum.inl (Sum.inr (Sum.inr i))) =
          Sum.elim (a ∘ eL) (fun _ : Fin 1 => (u₁ i).val.val) := by
        funext z; rcases z with z | z <;> rfl
      rw [hcomp]
      exact (hu₁ i _ (u₁ i).val.property).mpr rfl
    · rw [AffineAux.holds_relabel]
      have hcomp : Sum.elim (Sum.elim a su) sv ∘
          Sum.elim (fun x => Sum.inl (Sum.inl (eR x)))
            (fun _ : Fin 1 => Sum.inr (Sum.inr i)) =
          Sum.elim (a ∘ eR) (fun _ : Fin 1 => (u₂ i).val.val) := by
        funext z; rcases z with z | z <;> rfl
      rw [hcomp]
      exact (hu₂ i _ (u₂ i).val.property).mpr rfl
    · have hpU : ptValue ϖ (Sum.elim (Sum.elim a su) sv) (rvProdT ω.r (fun i =>
          rvPowT (Term.var (.inl (.inr (.inr i)))) (formDenom ω / (ω.pres i).n))) =
          (∏ i, (u₁ i).val ^ (N / (ω.pres i).n)).val :=
        ptValue_rvProdT ϖ _ _ _ (fun i => ptValue_rvPowT ϖ _ rfl _)
      have hpV : ptValue ϖ (Sum.elim (Sum.elim a su) sv) (rvProdT ω.r (fun i =>
          rvPowT (Term.var (.inr (.inr i))) (formDenom ω / (ω.pres i).n))) =
          (∏ i, (u₂ i).val ^ (N / (ω.pres i).n)).val :=
        ptValue_rvProdT ϖ _ _ _ (fun i => ptValue_rvPowT ϖ _ rfl _)
      have hvrv : Values.vrv (∏ i, (u₁ i).val ^ (N / (ω.pres i).n)) =
          Values.vrv (∏ i, (u₂ i).val ^ (N / (ω.pres i).n)) := by
        change RVOperations.vrvHom _ = RVOperations.vrvHom _
        rw [hclear u₁ γ₁ hγ₁, hclear u₂ γ₂ hγ₂, hprod_eq]
      rw [holds_le, holds_le, hpU, hpV, ← Values.vrv_le_iff, ← Values.vrv_le_iff, hvrv]
      exact ⟨le_rfl, le_rfl⟩

private def constBodyM {m K : ℕ} (code : VFCode m 0 K) :
    LRVpt.Formula (ConstVarsM m K code.m) :=
  let l := code.dom.relabel leftConstVarsM
  let r := code.dom.relabel rightConstVarsM
  (closeFormulaM m K code.m).imp
    ((l.imp r) ⊓ ((r.imp l) ⊓
      l.imp (sameWeightFormula code.form leftConstVarsM rightConstVarsM)))

def atRadiusM {m K : ℕ} (code : VFCode m 0 K) : LRVpt.Formula (RadiusParamsM m) :=
  allT (allT (constBodyM code))

private theorem holds_closeFormulaM {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) {m K l : ℕ} (c : Fin m → VF M) (r : VF M) (hr0 : r ≠ 0)
    (z z' : Fin K → VF M) (t : Fin l → CanonicalRV.RVSort M) :
    Holds ϖ (closeFormulaM m K l)
        (Sum.elim (Sum.elim (Sum.elim (vfAssign c) (vfAssign ![r]))
          (Sum.elim (fun i => (z i).val) (fun j => (t j).val)))
          (Sum.elim (fun i => (z' i).val) Fin.elim0)) ↔
      DiamondIntegral.Section6.Congruent (fun _ => finiteValue r hr0) z z' := by
  unfold closeFormulaM
  rw [holds_iInf]
  refine forall_congr' fun i => ?_
  rw [holds_not, holds_le, ptValue_rv, ptValue_rv, ptValue_vfSub,
    ptValue_var, ptValue_var, ptValue_var]
  have hsub : iVFAdd (z i).val (iVFNeg (z' i).val) = (z i - z' i).val := by
    rw [sub_eq_add_neg]; rfl
  change ¬ iLe (iRv (iVFAdd (z i).val (iVFNeg (z' i).val))) (iRv r.val) ↔
    (finiteValue r hr0).val < vfValue (z i - z' i)
  rw [hsub]
  exact (v_lt_iff_not_iLe (z i - z' i) r).symm.trans (vlt_iff r (z i - z' i)).symm

theorem holds_atRadiusM_iff {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    {m K : ℕ} (code : VFCode m 0 K) (c : Fin m → VF M) (r : VF M) (hr0 : r ≠ 0)
    (C : GammaGroundContext M) {A_set : Set M} (hC : A_set ⊆ (C.real : Set M))
    (X : VFObject (M := M) A_set K)
    (hcX : code.RealizesIn hc C.base ϖ (vfAssign c)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC X))) :
    Holds ϖ (atRadiusM code) (Sum.elim (vfAssign c) (vfAssign ![r])) ↔
      ∀ (z z' : Fin K → VF M),
        DiamondIntegral.Section6.Congruent (fun _ => finiteValue r hr0) z z' →
        ∀ u : Fin X.labels → RVInfinity M,
          ((z, u) ∈ X.carrier.carrier ↔ (z', u) ∈ X.carrier.carrier) ∧
          ∀ (h : (z, u) ∈ X.carrier.carrier) (h' : (z', u) ∈ X.carrier.carrier),
            gammaMapValue X.form ⟨(z, u), h⟩ = gammaMapValue X.form ⟨(z', u), h'⟩ := by
  let s := Sum.elim (vfAssign c) (vfAssign ![r])
  unfold atRadiusM
  rw [holds_allT]
  constructor
  · intro hall z z' hcong u
    let t : Fin code.m → CanonicalRV.RVSort M := fun j => u (Fin.cast hcX.arity.symm j)
    have htu : (fun j => t (Fin.cast hcX.arity j)) = u := rfl
    let szt : Fin K ⊕ Fin code.m → M := Sum.elim (fun i => (z i).val) (fun j => (t j).val)
    let sz' : Fin K ⊕ Fin 0 → M := Sum.elim (fun i => (z' i).val) Fin.elim0
    have hszt : IsSorted szt := ⟨fun i => (z i).property, fun j => (t j).property⟩
    have hsz' : IsSorted sz' := ⟨fun i => (z' i).property, fun j => j.elim0⟩
    have hbody := (holds_allT ϖ _ _).mp (hall szt hszt) sz' hsz'
    unfold constBodyM at hbody
    rw [holds_imp, holds_and, holds_and, holds_imp, holds_imp, holds_imp,
      AffineAux.holds_relabel, AffineAux.holds_relabel] at hbody
    have hclose : Holds ϖ (closeFormulaM m K code.m) (Sum.elim (Sum.elim s szt) sz') :=
      (holds_closeFormulaM ϖ c r hr0 z z' t).mpr hcong
    obtain ⟨hlr, hrl, hwt⟩ := hbody hclose
    let v := Sum.elim (Sum.elim s szt) sz'
    have hl : v ∘ leftConstVarsM = Sum.elim (vfAssign c) szt := by
      funext w; rcases w with w | w <;> rfl
    have hr : v ∘ rightConstVarsM =
        Sum.elim (vfAssign c) (Sum.elim (fun i => (z' i).val) (fun j => (t j).val)) := by
      funext w; rcases w with w | (w | w) <;> rfl
    rw [hl] at hlr hrl hwt
    rw [hr] at hlr hrl
    have hdomL : (z, u) ∈ X.carrier.carrier ↔ Holds ϖ code.dom (Sum.elim (vfAssign c) szt) := by
      have h1 : (z, fun j => t (Fin.cast hcX.arity j)) ∈ X.carrier.carrier ↔
          Holds ϖ code.dom (Sum.elim (vfAssign c) szt) := hcX.dom z t
      rwa [htu] at h1
    have hdomR : (z', u) ∈ X.carrier.carrier ↔
        Holds ϖ code.dom (Sum.elim (vfAssign c)
          (Sum.elim (fun i => (z' i).val) (fun j => (t j).val))) := by
      have h2 : (z', fun j => t (Fin.cast hcX.arity j)) ∈ X.carrier.carrier ↔
          Holds ϖ code.dom (Sum.elim (vfAssign c)
            (Sum.elim (fun i => (z' i).val) (fun j => (t j).val))) := hcX.dom z' t
      rwa [htu] at h2
    refine ⟨hdomL.trans ((Iff.intro hlr hrl).trans hdomR.symm), fun hz hz' => ?_⟩
    have hsw := hwt (hdomL.mp hz)
    obtain ⟨γ₁, hγ₁_all, hform₁⟩ := hcX.form ⟨(z, u), hz⟩
    obtain ⟨γ₂, hγ₂_all, hform₂⟩ := hcX.form ⟨(z', u), hz'⟩
    choose u₁ hu₁ hγ₁ using hγ₁_all
    choose u₂ hu₂ hγ₂ using hγ₂_all
    have hu₁' (i : Fin code.form.r) (t' : M) (ht' : iRV t') :
        Holds ϖ (code.form.pres i).graph (Sum.elim (v ∘ leftConstVarsM) (fun _ => t')) ↔
          t' = (u₁ i).val.val := by
      rw [hl]
      exact hu₁ i t' ht'
    have hu₂' (i : Fin code.form.r) (t' : M) (ht' : iRV t') :
        Holds ϖ (code.form.pres i).graph (Sum.elim (v ∘ rightConstVarsM) (fun _ => t')) ↔
          t' = (u₂ i).val.val := by
      rw [hr]
      exact hu₂ i t' ht'
    have hprod_eq := (holds_sameWeightFormula_iff ϖ code.form leftConstVarsM rightConstVarsM
      v u₁ u₂ γ₁ γ₂ hu₁' hu₂' hγ₁ hγ₂).mp hsw
    exact hform₁.trans (hprod_eq.trans hform₂.symm)
  · intro hinv szt hszt
    rw [holds_allT]
    intro sz' hsz'
    let z : Fin K → VF M := fun i => ⟨szt (Sum.inl i), hszt.1 i⟩
    let t : Fin code.m → CanonicalRV.RVSort M := fun j => ⟨szt (Sum.inr j), hszt.2 j⟩
    let z' : Fin K → VF M := fun i => ⟨sz' (Sum.inl i), hsz'.1 i⟩
    have hszt_eq : szt = Sum.elim (fun i => (z i).val) (fun j => (t j).val) := by
      funext w; rcases w with i | j <;> rfl
    have hsz'_eq : sz' = Sum.elim (fun i => (z' i).val) Fin.elim0 := by
      funext w; rcases w with i | j
      · rfl
      · exact j.elim0
    rw [hszt_eq, hsz'_eq]
    let v := Sum.elim (Sum.elim s (Sum.elim (fun i => (z i).val) (fun j => (t j).val)))
      (Sum.elim (fun i => (z' i).val) Fin.elim0)
    have hl : v ∘ leftConstVarsM =
        Sum.elim (vfAssign c) (Sum.elim (fun i => (z i).val) (fun j => (t j).val)) := by
      funext w; rcases w with w | w <;> rfl
    have hr : v ∘ rightConstVarsM =
        Sum.elim (vfAssign c) (Sum.elim (fun i => (z' i).val) (fun j => (t j).val)) := by
      funext w; rcases w with w | (w | w) <;> rfl
    unfold constBodyM
    rw [holds_imp]
    intro hclose
    have hcong := (holds_closeFormulaM ϖ c r hr0 z z' t).mp hclose
    let u : Fin X.labels → RVInfinity M := fun j => t (Fin.cast hcX.arity j)
    have hinv_u := hinv z z' hcong u
    have hdomL : (z, u) ∈ X.carrier.carrier ↔ Holds ϖ code.dom (v ∘ leftConstVarsM) := by
      rw [hl]; exact hcX.dom z t
    have hdomR : (z', u) ∈ X.carrier.carrier ↔ Holds ϖ code.dom (v ∘ rightConstVarsM) := by
      rw [hr]; exact hcX.dom z' t
    rw [holds_and, holds_and, holds_imp, holds_imp, holds_imp,
      AffineAux.holds_relabel, AffineAux.holds_relabel]
    refine ⟨fun hL => hdomR.mp (hinv_u.1.mp (hdomL.mpr hL)),
      fun hR => hdomL.mp (hinv_u.1.mpr (hdomR.mpr hR)), fun hL => ?_⟩
    have hz : (z, u) ∈ X.carrier.carrier := hdomL.mpr hL
    have hz' : (z', u) ∈ X.carrier.carrier := hinv_u.1.mp hz
    obtain ⟨γ₁, hγ₁_all, hform₁⟩ := hcX.form ⟨(z, u), hz⟩
    obtain ⟨γ₂, hγ₂_all, hform₂⟩ := hcX.form ⟨(z', u), hz'⟩
    choose u₁ hu₁ hγ₁ using hγ₁_all
    choose u₂ hu₂ hγ₂ using hγ₂_all
    have hcast : (fun j : Fin code.m =>
        (t (Fin.cast hcX.arity (Fin.cast hcX.arity.symm j))).val) =
        (fun j => (t j).val) := rfl
    have hu₁' (i : Fin code.form.r) (t' : M) (ht' : iRV t') :
        Holds ϖ (code.form.pres i).graph (Sum.elim (v ∘ leftConstVarsM) (fun _ => t')) ↔
          t' = (u₁ i).val.val := by
      rw [hl, ← hcast]
      exact hu₁ i t' ht'
    have hu₂' (i : Fin code.form.r) (t' : M) (ht' : iRV t') :
        Holds ϖ (code.form.pres i).graph (Sum.elim (v ∘ rightConstVarsM) (fun _ => t')) ↔
          t' = (u₂ i).val.val := by
      rw [hr, ← hcast]
      exact hu₂ i t' ht'
    refine (holds_sameWeightFormula_iff ϖ code.form leftConstVarsM rightConstVarsM
      v u₁ u₂ γ₁ γ₂ hu₁' hu₂' hγ₁ hγ₂).mpr ?_
    exact hform₁.symm.trans ((hinv_u.2 hz hz').trans hform₂)

private def vfTermNeZero {α : Type} (t : LRVpt.Term α) : LRVpt.Formula α :=
  ∼ ((PtTerm.rv t).equal PtTerm.rvZero)

private theorem vfTermNeZero_isQF {α : Type} (t : LRVpt.Term α) : (vfTermNeZero t).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF.not

private theorem holds_vfTermNeZero {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (s : α → M) (t : LRVpt.Term α) (x : VF M)
    (ht : t.realize (M := Pointed M ϖ) s = x.val) :
    Holds ϖ (vfTermNeZero t) s ↔ x ≠ 0 := by
  unfold vfTermNeZero
  rw [holds_not, holds_eq, ptValue_rv, ptValue_rvZero, ptValue_of_realize ϖ s t ht]
  exact not_congr (CanonicalRV.encodedRv_zero_iff x)

def worksFormula {m n : ℕ} (H : KCCFamily m n) (P Q : VFRingTerm m) :
    LRVpt.Formula (Fin m ⊕ Fin 0) :=
  vfTermNeZero (P.toTerm Sum.inl) ⊓
    (vfTermNeZero (Q.toTerm Sum.inl) ⊓
      exT (vfTermNeZero (Term.var (.inr (.inl 0))) ⊓
        (∼ (PtTerm.le
          (PtTerm.rv (vfMulT tPt (P.toTerm (.inl ∘ .inl))))
          (PtTerm.rv (vfMulT (Q.toTerm (.inl ∘ .inl)) (Term.var (.inr (.inl 0))))))) ⊓
        Formula.iInf fun i : Fin H.r => atRadiusM (H.code i)))

theorem holds_worksFormula {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) {m n : ℕ} (H : KCCFamily m n)
    (P Q : VFRingTerm m) (c : Fin m → VF M) :
    Holds ϖ (worksFormula H P Q) (vfAssign c) ↔
      P.eval (ptVF ϖ hU) c ≠ 0 ∧ Q.eval (ptVF ϖ hU) c ≠ 0 ∧
      ∃ r : VF M, r ≠ 0 ∧
        Valued.v (ptVF ϖ hU * P.eval (ptVF ϖ hU) c) < Valued.v (Q.eval (ptVF ϖ hU) c * r) ∧
        ∀ i : Fin H.r, Holds ϖ (atRadiusM (H.code i)) (Sum.elim (vfAssign c) (vfAssign ![r])) := by
  let FM := ambientField (K := M)
  unfold worksFormula
  rw [holds_and, holds_and,
    holds_vfTermNeZero ϖ (vfAssign c) _ (P.eval (ptVF ϖ hU) c)
      (P.realize_toTerm ϖ hU Sum.inl (vfAssign c) c (fun _ => rfl)),
    holds_vfTermNeZero ϖ (vfAssign c) _ (Q.eval (ptVF ϖ hU) c)
      (Q.realize_toTerm ϖ hU Sum.inl (vfAssign c) c (fun _ => rfl)),
    holds_exT]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨sr, hsr, hbody⟩
    let r : VF M := ⟨sr (Sum.inl 0), hsr.1 0⟩
    have hsr_eq : sr = vfAssign ![r] := by
      funext u; rcases u with i | j
      · rw [Subsingleton.elim i 0]; rfl
      · exact j.elim0
    rw [hsr_eq] at hbody
    let s := Sum.elim (vfAssign c) (vfAssign ![r])
    rw [holds_and, holds_and, holds_iInf] at hbody
    obtain ⟨⟨hr0_f, hlt_f⟩, hall⟩ := hbody
    have hr0 : r ≠ 0 := (holds_vfTermNeZero ϖ s _ r rfl).mp hr0_f
    rw [holds_not, holds_le, ptValue_rv, ptValue_rv] at hlt_f
    have hmulL : ptValue ϖ s (vfMulT tPt (P.toTerm (.inl ∘ .inl))) =
        (ptVF ϖ hU * P.eval (ptVF ϖ hU) c).val :=
      ptValue_of_realize ϖ s _ (realize_vfMulT FM.pack ϖ s (fun a b => (FM.mul a b).symm) rfl
        (P.realize_toTerm ϖ hU (.inl ∘ .inl) s c (fun _ => rfl)))
    have hmulR : ptValue ϖ s (vfMulT (Q.toTerm (.inl ∘ .inl)) (Term.var (.inr (.inl 0)))) =
        (Q.eval (ptVF ϖ hU) c * r).val :=
      ptValue_of_realize ϖ s _ (realize_vfMulT FM.pack ϖ s (fun a b => (FM.mul a b).symm)
        (Q.realize_toTerm ϖ hU (.inl ∘ .inl) s c (fun _ => rfl)) rfl)
    rw [hmulL, hmulR] at hlt_f
    exact ⟨r, hr0, (v_lt_iff_not_iLe _ _).mpr hlt_f, hall⟩
  · rintro ⟨r, hr0, hlt, hall⟩
    let sr := vfAssign ![r]
    have hsr : IsSorted sr := ⟨fun i => (![r] i).property, fun j => j.elim0⟩
    refine ⟨sr, hsr, ?_⟩
    let s := Sum.elim (vfAssign c) (vfAssign ![r])
    rw [holds_and, holds_and, holds_iInf]
    refine ⟨⟨(holds_vfTermNeZero ϖ s _ r rfl).mpr hr0, ?_⟩, hall⟩
    rw [holds_not, holds_le, ptValue_rv, ptValue_rv]
    have hmulL : ptValue ϖ s (vfMulT tPt (P.toTerm (.inl ∘ .inl))) =
        (ptVF ϖ hU * P.eval (ptVF ϖ hU) c).val :=
      ptValue_of_realize ϖ s _ (realize_vfMulT FM.pack ϖ s (fun a b => (FM.mul a b).symm) rfl
        (P.realize_toTerm ϖ hU (.inl ∘ .inl) s c (fun _ => rfl)))
    have hmulR : ptValue ϖ s (vfMulT (Q.toTerm (.inl ∘ .inl)) (Term.var (.inr (.inl 0)))) =
        (Q.eval (ptVF ϖ hU) c * r).val :=
      ptValue_of_realize ϖ s _ (realize_vfMulT FM.pack ϖ s (fun a b => (FM.mul a b).symm)
        (Q.realize_toTerm ϖ hU (.inl ∘ .inl) s c (fun _ => rfl)) rfl)
    rw [hmulL, hmulR]
    exact (v_lt_iff_not_iLe _ _).mp hlt

private def settingValueSubgroup {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (B : LRV.Substructure M) : Subgroup (Gamma M) where
  carrier := valueGroup (B : Set M)
  mul_mem' := by
    have hrvz : DiamondIntegral.Section2.rvZero M = (0 : CanonicalRV.RVSort M) :=
      Subtype.ext RVOperations.zero_val.symm
    rintro _ _ ⟨t, ht, rfl⟩ ⟨u, hu, rfl⟩
    have ht₀ : t.val ≠ 0 := by simpa only [hrvz] using t.property
    have hu₀ : u.val ≠ 0 := by simpa only [hrvz] using u.property
    let tu : DiamondIntegral.Section2.RV M :=
      ⟨t.val * u.val, fun h => mul_ne_zero ht₀ hu₀ (h.trans hrvz)⟩
    refine ⟨tu, ?_, Subtype.ext ?_⟩
    · change (t.val * u.val).val ∈ B
      rw [RVOperations.mul_val]
      exact B.fun_mem Fn.rvMul ![t.val.val, u.val.val]
        (fun i => by fin_cases i; exact ht; exact hu)
    · rw [DiamondIntegral.Section2.rvFiniteValue_val, Values.gamma_val_mul,
        DiamondIntegral.Section2.rvFiniteValue_val, DiamondIntegral.Section2.rvFiniteValue_val]
      exact RVOperations.vrv_mul t.val u.val
  one_mem' := by
    have hrvz : DiamondIntegral.Section2.rvZero M = (0 : CanonicalRV.RVSort M) :=
      Subtype.ext RVOperations.zero_val.symm
    let one : DiamondIntegral.Section2.RV M := ⟨1, by rw [hrvz]; exact one_ne_zero⟩
    have hone : (1 : CanonicalRV.RVSort M).val ∈ B := by
      rw [RVOperations.one_val]
      exact B.fun_mem Fn.rvOne Fin.elim0 (fun i => i.elim0)
    refine ⟨one, hone, Subtype.ext ?_⟩
    rw [DiamondIntegral.Section2.rvFiniteValue_val, Values.gamma_val_one]
    exact RVOperations.vrv_one
  inv_mem' := by
    have hrvz : DiamondIntegral.Section2.rvZero M = (0 : CanonicalRV.RVSort M) :=
      Subtype.ext RVOperations.zero_val.symm
    rintro _ ⟨t, ht, rfl⟩
    have ht₀ : t.val ≠ 0 := by simpa only [hrvz] using t.property
    let u : DiamondIntegral.Section2.RV M :=
      ⟨t.val⁻¹, fun h => inv_ne_zero ht₀ (h.trans hrvz)⟩
    refine ⟨u, ?_, Subtype.ext ?_⟩
    · change (t.val⁻¹).val ∈ B
      rw [RVOperations.inv_val]
      exact B.fun_mem Fn.rvInv ![t.val.val] (fun i => by fin_cases i; exact ht)
    · rw [DiamondIntegral.Section2.rvFiniteValue_val, Values.gamma_val_inv,
        DiamondIntegral.Section2.rvFiniteValue_val]
      exact map_inv₀ RVOperations.vrvHom t.val

private def settingGroundContext {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (T : Setting M) : GammaGroundContext M where
  model00 := T.C.model00
  κ := T.C.κ
  uncountable := T.C.uncountable
  saturated := T.C.saturated
  homogeneous := T.C.homogeneous
  real := T.C.base
  fieldBase := T.fieldBase
  gamma := settingValueSubgroup T.C.base
  values_mem := fun t ht => ⟨t, ht, rfl⟩
  small_real := T.C.small
  small_gamma := by
    let points := {t : DiamondIntegral.Section2.RV M // t.val.val ∈ T.C.base}
    let valFn (t : points) : settingValueSubgroup T.C.base :=
      ⟨DiamondIntegral.Section2.rvFiniteValue t.val, t.val, t.property, rfl⟩
    have hsurj : Function.Surjective valFn := fun γ => by
      obtain ⟨t, ht, hγ⟩ := γ.property
      exact ⟨⟨t, ht⟩, Subtype.ext hγ⟩
    let toBase (t : points) : T.C.base := ⟨t.val.val.val, t.property⟩
    have hinj : Function.Injective toBase := fun t u h =>
      Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun x : T.C.base => (x : M)) h)))
    exact (Cardinal.mk_le_of_surjective hsurj).trans_lt
      ((Cardinal.mk_le_of_injective hinj).trans_lt T.C.small)
  nontrivial_gamma := by
    obtain ⟨a, b, ha, hb, ha0, hb0, hab⟩ := T.C.nontrivial_values
    let u : DiamondIntegral.Section2.RV M :=
      ⟨⟨a.val, ha⟩, fun h => ha0 (congrArg Subtype.val h)⟩
    let v : DiamondIntegral.Section2.RV M :=
      ⟨⟨b.val, hb⟩, fun h => hb0 (congrArg Subtype.val h)⟩
    have hu : DiamondIntegral.Section2.rvFiniteValue u ∈ settingValueSubgroup T.C.base :=
      ⟨u, a.property, rfl⟩
    have hv : DiamondIntegral.Section2.rvFiniteValue v ∈ settingValueSubgroup T.C.base :=
      ⟨v, b.property, rfl⟩
    have hne : DiamondIntegral.Section2.rvFiniteValue u ≠
        DiamondIntegral.Section2.rvFiniteValue v := fun h =>
      hab ((Values.vrv_eq_iff u.val v.val).mp (congrArg Subtype.val h))
    by_cases h1 : DiamondIntegral.Section2.rvFiniteValue u = 1
    · exact ⟨⟨DiamondIntegral.Section2.rvFiniteValue v, hv⟩, fun h => hne (h1.trans h.symm)⟩
    · exact ⟨⟨DiamondIntegral.Section2.rvFiniteValue u, hu⟩, h1⟩

theorem xconst_of_atRadiusM {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    {m n : ℕ} (H : KCCFamily m n) (c : Fin m → VF M) (T : Setting M) (hThc : T.hc = hc)
    (X : (i : Fin H.r) → VFObject (M := M) (T.C.base : Set M) ((1 + n) + H.k i))
    (hreal : ∀ (i : Fin H.r) (C : GammaGroundContext M) (hC : (T.C.base : Set M) ⊆ (C.real : Set M)),
      (H.code i).RealizesIn hc C.base ϖ (vfAssign c)
        (Corollary727.forgetMVF C hc (Bounded.extObj hC (X i))))
    (r : VF M) (hr0 : r ≠ 0)
    (hall : ∀ i : Fin H.r, Holds ϖ (atRadiusM (H.code i))
      (Sum.elim (vfAssign c) (vfAssign ![r]))) :
    XConst r (Quotient.mk _ (signedRep H.k H.ε X) : T.Fun (1 + n)) := by
  subst hThc
  let C₀ : GammaGroundContext M := settingGroundContext T
  have hC₀ : (T.C.base : Set M) ⊆ (C₀.real : Set M) := fun _ h => h
  have hinv_obj (i : Fin H.r) :=
    (holds_atRadiusM_iff T.hc ϖ (H.code i) c r hr0 C₀ hC₀ (X i) (hreal i C₀ hC₀)).mp (hall i)
  have hmem_rep (Y : Bounded.HomRep (M := M) (T.C.base : Set M) (1 + n))
      (hY : Y ∈ (signedRep H.k H.ε X).pos ++ (signedRep H.k H.ε X).neg) :
      ∃ i : Fin H.r, Y = ⟨H.k i, X i⟩ := by
    rcases List.mem_append.mp hY with hpos | hneg
    · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hpos
      split at hi
      · exact ⟨i, Option.some.inj hi.symm⟩
      · cases hi
    · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hneg
      split at hi
      · cases hi
      · exact ⟨i, Option.some.inj hi.symm⟩
  intro d x x' hxx
  have hcong_x : DiamondIntegral.Section6.Congruent (fun _ => finiteValue r hr0) x x' :=
    fun l => (vlt_iff r (x l - x' l)).mpr (hxx l)
  have haa := congruent_append_right' d hcong_x
  let R := signedRep H.k H.ε X
  show Agr T.hc
    ((R.pos.map fun Y => Bounded.valueAt T.hc (ModelValueGroup M) Y.2 (Fin.append d x)).sum -
      (R.neg.map fun Y => Bounded.valueAt T.hc (ModelValueGroup M) Y.2 (Fin.append d x)).sum)
    ((R.pos.map fun Y => Bounded.valueAt T.hc (ModelValueGroup M) Y.2 (Fin.append d x')).sum -
      (R.neg.map fun Y => Bounded.valueAt T.hc (ModelValueGroup M) Y.2 (Fin.append d x')).sum)
  refine (agr_sum_of_list _ _ _ (fun Y hY => ?_)).sub (agr_sum_of_list _ _ _ (fun Y hY => ?_))
  · obtain ⟨i, rfl⟩ := hmem_rep Y (List.mem_append_left _ hY)
    exact valueAt_agr_of_congruent (X i) (hinv_obj i) _ _ haa
  · obtain ⟨i, rfl⟩ := hmem_rep Y (List.mem_append_right _ hY)
    exact valueAt_agr_of_congruent (X i) (hinv_obj i) _ _ haa

end AtRadiusM

/-! ### Part 3: Compactness subcover, QF frequency box `freqBoxCode`, and `family_fourier_closed` -/

section FamilyFourierClosed

private def formulaOverEmpty {m : ℕ} (φ : LRVpt.Formula (Empty ⊕ Fin m)) :
    LRV.BoundedFormula (Unit ⊕ Empty) m :=
  (BoundedFormula.constantsVarsEquiv φ).relabel (Equiv.sumAssoc _ _ _).symm

private theorem realize_formulaOverEmpty {M : Type} [LRV.Structure M] (ϖ : M) {m : ℕ}
    (x : Fin m → M) (φ : LRVpt.Formula (Empty ⊕ Fin m)) :
    (formulaOverEmpty φ).Realize (Sum.elim (fun _ => ϖ) Empty.elim) x ↔
      Holds ϖ φ (Sum.elim Empty.elim x) := by
  have hargs : Sum.elim (Sum.elim (fun _ : Unit => ϖ) (Empty.elim : Empty → M))
      (x ∘ Fin.castAdd 0) ∘ (Equiv.sumAssoc _ _ _).symm =
      Sum.elim (fun _ : Unit => ϖ) (Sum.elim Empty.elim x) := by
    funext i
    rcases i with i | i | i <;> rfl
  have htail : x ∘ (Fin.natAdd m : Fin 0 → Fin (m + 0)) = Fin.elim0 := Subsingleton.elim _ _
  rw [formulaOverEmpty, BoundedFormula.realize_relabel, hargs, htail]
  exact BoundedFormula.realize_constantsVarsEquiv (M := Pointed M ϖ)
    (φ := φ) (xs := Fin.elim0)

private def maxGammaList {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] :
    List (Gamma M) → Gamma M
  | [] => 1
  | δ :: δs => max δ (maxGammaList δs)

private theorem maxGammaList_named {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (T : Setting M) :
    ∀ (L : List (Gamma M)), (∀ δ ∈ L, Bounded.GammaNamed (T.C.base : Set M) δ) →
      Bounded.GammaNamed (T.C.base : Set M) (maxGammaList L)
  | [], _ => Bounded.gammaNamed_one T.hc _
  | δ :: δs, h =>
      gamma_max_named δ (maxGammaList δs) (h δ List.mem_cons_self)
        (maxGammaList_named T δs (fun δ' hδ' => h δ' (List.mem_cons_of_mem _ hδ')))

private theorem le_maxGammaList {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] :
    ∀ (L : List (Gamma M)) {δ : Gamma M}, δ ∈ L → δ ≤ maxGammaList L
  | [], _, h => (List.not_mem_nil h).elim
  | δ₀ :: δs, δ, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact (le_maxGammaList δs h').trans (le_max_right _ _)

theorem exists_finite_works_cover {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0))
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H : KCCFamily m n)
    (hH : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c)) :
    ∃ L_PQ : List (VFRingTerm m × VFRingTerm m),
      ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
        ∃ pq ∈ L_PQ, Holds ϖ (worksFormula H pq.1 pq.2) (vfAssign c) := by
  let toEmpty : Fin m ⊕ Fin 0 → Empty ⊕ Fin m := Sum.elim Sum.inr Fin.elim0
  let guard : LRVpt.Formula (Empty ⊕ Fin m) := vfSorts Sum.inr ⊓ γ.relabel toEmpty
  let v : Unit ⊕ Empty → M := Sum.elim (fun _ => ϖ) Empty.elim
  let cand (pq : VFRingTerm m × VFRingTerm m) : LRV.BoundedFormula (Unit ⊕ Empty) m :=
    formulaOverEmpty ((worksFormula H pq.1 pq.2).relabel toEmpty)
  have hsmall : Cardinal.mk (Unit ⊕ Empty) < S.κ :=
    (Cardinal.lt_aleph0_of_finite _).trans S.uncountable
  obtain ⟨F, hF, hcover⟩ := S.saturated.finite_subcover v hsmall (formulaOverEmpty guard)
    (Set.range cand) (by
      intro x hx
      have hguard := (realize_formulaOverEmpty ϖ x guard).mp hx
      rw [holds_and, holds_vfSorts, AffineAux.holds_relabel] at hguard
      obtain ⟨hxVF, hγx⟩ := hguard
      let c : Fin m → VF M := fun j => ⟨x j, hxVF j⟩
      have hassign : Sum.elim (Empty.elim : Empty → M) x ∘ toEmpty = vfAssign c := by
        funext u; rcases u with j | j
        · rfl
        · exact j.elim0
      rw [hassign] at hγx
      let Tc := (fourierSetting hc S).extendVF c
      obtain ⟨X, _, _, _, hreal⟩ := hH c hγx
      let radFn (i : Fin H.r) := Classical.choose (obj_uniform_radius (S := Tc) (X i))
      have hradSpec (i : Fin H.r) := Classical.choose_spec (obj_uniform_radius (S := Tc) (X i))
      let L_δ : List (Gamma M) := (List.finRange H.r).map radFn
      let δ : Gamma M := maxGammaList L_δ
      have hδ_named : Bounded.GammaNamed (Tc.C.base : Set M) δ :=
        maxGammaList_named Tc L_δ (fun δ' hδ' => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hδ'
          exact (hradSpec i).1)
      obtain ⟨r₀, hr₀, hr₀T, -, hr₀v⟩ := Tc.exists_point_above δ hδ_named
      obtain ⟨P, Q, hP, hQ, hlt⟩ := exists_rat_bound_of_mem_extendVF hc ϖ hU S hS c r₀ hr₀ hr₀T
      refine ⟨cand (P, Q), Set.mem_range_self (P, Q), ?_⟩
      rw [realize_formulaOverEmpty ϖ x _, AffineAux.holds_relabel, hassign,
        holds_worksFormula ϖ hU H P Q c]
      refine ⟨hP, hQ, r₀, hr₀, hlt, fun i => ?_⟩
      let C₀ : GammaGroundContext M := settingGroundContext Tc
      have hC₀ : (Tc.C.base : Set M) ⊆ (C₀.real : Set M) := fun _ h => h
      refine (holds_atRadiusM_iff hc ϖ (H.code i) c r₀ hr₀ C₀ hC₀ (X i) (hreal i C₀ hC₀)).mpr ?_
      intro z z' hcong u
      have hi_le : radFn i ≤ δ :=
        le_maxGammaList L_δ (List.mem_map_of_mem (List.mem_finRange i))
      have hcong_i : DiamondIntegral.Section6.Congruent (fun _ => radFn i) z z' :=
        fun l => lt_of_le_of_lt (show (radFn i).val ≤ δ.val from hi_le)
          (lt_trans hr₀v (hcong l))
      exact (hradSpec i).2.2 z z' hcong_i u)
  choose pqOf hpqOf using fun φ : F => hF φ φ.property
  refine ⟨F.attach.toList.map pqOf, fun c hγc => ?_⟩
  let x : Fin m → M := fun j => (c j).val
  have hassign : Sum.elim (Empty.elim : Empty → M) x ∘ toEmpty = vfAssign c := by
    funext u; rcases u with j | j
    · rfl
    · exact j.elim0
  have hgx : (formulaOverEmpty guard).Realize v x := by
    rw [realize_formulaOverEmpty ϖ x guard, holds_and, holds_vfSorts,
      AffineAux.holds_relabel, hassign]
    exact ⟨fun j => (c j).property, hγc⟩
  obtain ⟨φ, hφF, hφx⟩ := hcover x hgx
  let φ' : F := ⟨φ, hφF⟩
  refine ⟨pqOf φ', List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach F φ')), ?_⟩
  have hcand : (cand (pqOf φ')).Realize v x := hpqOf φ' ▸ hφx
  rwa [realize_formulaOverEmpty ϖ x _, AffineAux.holds_relabel, hassign] at hcand

private def candVal {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {m : ℕ}
    (ϖv : VF M) (c : Fin m → VF M) (pq : VFRingTerm m × VFRingTerm m) : VF M :=
  if pq.1.eval ϖv c ≠ 0 ∧ pq.2.eval ϖv c ≠ 0 then
    (ϖv * pq.1.eval ϖv c)⁻¹ * pq.2.eval ϖv c
  else ϖv⁻¹

private def maxPtList {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (u₀ : VF M) : List (VF M) → VF M
  | [] => u₀
  | u :: us => maxPt u (maxPtList u₀ us)

private theorem maxPtList_ne_zero {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {u₀ : VF M} (hu₀ : u₀ ≠ 0) :
    ∀ {us : List (VF M)}, (∀ u ∈ us, u ≠ 0) → maxPtList u₀ us ≠ 0
  | [], _ => hu₀
  | u :: _, h => maxPt_ne_zero (h u List.mem_cons_self)
      (maxPtList_ne_zero hu₀ (fun u' hu' => h u' (List.mem_cons_of_mem _ hu')))

private theorem maxPtList_mem {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {A_set : Set M} {u₀ : VF M} (hu₀ : u₀.val ∈ A_set) :
    ∀ {us : List (VF M)}, (∀ u ∈ us, u.val ∈ A_set) → (maxPtList u₀ us).val ∈ A_set
  | [], _ => hu₀
  | u :: _, h => by
    unfold maxPtList maxPt
    split_ifs
    · exact maxPtList_mem hu₀ (fun u' hu' => h u' (List.mem_cons_of_mem _ hu'))
    · exact h u List.mem_cons_self

private theorem v_maxPt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (a b : VF M) :
    Valued.v (maxPt a b) = max (Valued.v a) (Valued.v b) := by
  unfold maxPt
  by_cases h : Valued.v a ≤ Valued.v b
  · rw [ite_eq_left h, max_eq_right h]
  · rw [ite_eq_right h, max_eq_left (le_of_not_ge h)]

private theorem v_lt_maxPtList_iff {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x u₀ : VF M) :
    ∀ (us : List (VF M)),
      Valued.v x < Valued.v (maxPtList u₀ us) ↔
        Valued.v x < Valued.v u₀ ∨ ∃ u ∈ us, Valued.v x < Valued.v u
  | [] => ⟨Or.inl, fun h => h.elim id (fun ⟨_, hu, _⟩ => (List.not_mem_nil hu).elim)⟩
  | u :: us => by
    rw [maxPtList, v_maxPt, lt_max_iff, v_lt_maxPtList_iff x u₀ us]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

private theorem le_v_maxPtList_of_mem {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (u₀ : VF M) :
    ∀ {us : List (VF M)} {u : VF M}, u ∈ us → Valued.v u ≤ Valued.v (maxPtList u₀ us)
  | [], _, h => (List.not_mem_nil h).elim
  | u₁ :: us, u, h => by
    rw [maxPtList, v_maxPt]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact (le_v_maxPtList_of_mem u₀ h').trans (le_max_right _ _)

private def freqBaseFormula {m n : ℕ} (i : Fin n) :
    LRVpt.Formula ((Fin m ⊕ Fin 0) ⊕ (Fin n ⊕ Fin 0)) :=
  ∼ (PtTerm.le (PtTerm.rv (vfMulT tPt (Term.var (Sum.inr (Sum.inl i))))) (PtTerm.rv vfOneT))

private def freqStepFormula {m n : ℕ} (i : Fin n) (pq : VFRingTerm m × VFRingTerm m) :
    LRVpt.Formula ((Fin m ⊕ Fin 0) ⊕ (Fin n ⊕ Fin 0)) :=
  let PT := pq.1.toTerm (Sum.inl ∘ Sum.inl)
  let QT := pq.2.toTerm (Sum.inl ∘ Sum.inl)
  vfTermNeZero PT ⊓
    (vfTermNeZero QT ⊓
      ∼ (PtTerm.le (PtTerm.rv (vfMulT (vfMulT tPt PT) (Term.var (Sum.inr (Sum.inl i)))))
        (PtTerm.rv QT)))

private def freqCoordFormula {m n : ℕ} (L_PQ : List (VFRingTerm m × VFRingTerm m))
    (i : Fin n) : LRVpt.Formula ((Fin m ⊕ Fin 0) ⊕ (Fin n ⊕ Fin 0)) :=
  (L_PQ.map (freqStepFormula i)).foldr (· ⊔ ·) (freqBaseFormula i)

private theorem freqCoordFormula_isQF {m n : ℕ} (L_PQ : List (VFRingTerm m × VFRingTerm m))
    (i : Fin n) : (freqCoordFormula L_PQ i).IsQF := by
  unfold freqCoordFormula
  induction L_PQ with
  | nil => exact (BoundedFormula.IsAtomic.rel _ _).isQF.not
  | cons pq pqs ih =>
    refine ((vfTermNeZero_isQF _).inf ((vfTermNeZero_isQF _).inf
      (BoundedFormula.IsAtomic.rel _ _).isQF.not)).sup ih

def freqBoxCode {m : ℕ} (L_PQ : List (VFRingTerm m × VFRingTerm m)) (n : ℕ) :
    VFCode m 0 n where
  m := 0
  dom := Formula.iInf (freqCoordFormula L_PQ)
  form := FormCode.zero

theorem freqBoxCode_isQF {m : ℕ} (L_PQ : List (VFRingTerm m × VFRingTerm m)) (n : ℕ) :
    (freqBoxCode L_PQ n).IsQF :=
  ⟨isQF_iInf _ (freqCoordFormula_isQF L_PQ), fun j => j.elim0⟩

private def freqRadius {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {m : ℕ}
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt)
    (L_PQ : List (VFRingTerm m × VFRingTerm m)) (c : Fin m → VF M) : VF M :=
  maxPtList ((ptVF ϖ hU)⁻¹) (L_PQ.map (candVal (ptVF ϖ hU) c))

private theorem freqRadius_ne_zero {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {m : ℕ}
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt)
    (L_PQ : List (VFRingTerm m × VFRingTerm m)) (c : Fin m → VF M) :
    freqRadius ϖ hU L_PQ c ≠ 0 := by
  have hϖ0 : ptVF ϖ hU ≠ 0 := ptVF_ne_zero ϖ hU
  refine maxPtList_ne_zero (inv_ne_zero hϖ0) fun u hu => ?_
  obtain ⟨pq, _, rfl⟩ := List.mem_map.mp hu
  unfold candVal
  split_ifs with hpq
  · exact mul_ne_zero (inv_ne_zero (mul_ne_zero hϖ0 hpq.1)) hpq.2
  · exact inv_ne_zero hϖ0

private theorem freqRadius_mem_extendVF {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {m : ℕ} (L_PQ : List (VFRingTerm m × VFRingTerm m)) (c : Fin m → VF M) :
    (freqRadius ϖ hU L_PQ c).val ∈ (((fourierSetting hc S).extendVF c).C.base : Set M) := by
  let Tc := (fourierSetting hc S).extendVF c
  have hϖT : (ptVF ϖ hU).val ∈ (Tc.C.base : Set M) :=
    VFRingTerm.pt.eval_mem_extendVF hc ϖ hU S hS c
  refine maxPtList_mem (Tc.inv_mem_base hϖT) fun u hu => ?_
  obtain ⟨pq, _, rfl⟩ := List.mem_map.mp hu
  unfold candVal
  split_ifs
  · have hP := pq.1.eval_mem_extendVF hc ϖ hU S hS c
    have hQ := pq.2.eval_mem_extendVF hc ϖ hU S hS c
    have hϖP : (ptVF ϖ hU * pq.1.eval (ptVF ϖ hU) c).val ∈ (Tc.C.base : Set M) :=
      base_closed (Bounded.vf_mul_mem_closure (mem_closure_of_mem hϖT) (mem_closure_of_mem hP))
    exact base_closed (Bounded.vf_mul_mem_closure
      (mem_closure_of_mem (Tc.inv_mem_base hϖP)) (mem_closure_of_mem hQ))
  · exact Tc.inv_mem_base hϖT

private theorem holds_freqCoordFormula_iff {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) {m n : ℕ}
    (L_PQ : List (VFRingTerm m × VFRingTerm m)) (c : Fin m → VF M)
    (x : Fin n → VF M) (t : Fin 0 → M) (i : Fin n) :
    Holds ϖ (freqCoordFormula L_PQ i)
        (Sum.elim (vfAssign c) (Sum.elim (fun l => (x l).val) t)) ↔
      Valued.v (x i) < Valued.v (freqRadius ϖ hU L_PQ c) := by
  let ϖv := ptVF ϖ hU
  have hϖ0 : ϖv ≠ 0 := ptVF_ne_zero ϖ hU
  have hϖpos : 0 < Valued.v ϖv := v_pos hϖ0
  let FM := ambientField (K := M)
  let s := Sum.elim (vfAssign c) (Sum.elim (fun l => (x l).val) t)
  have hbase : Holds ϖ (freqBaseFormula i) s ↔ Valued.v (x i) < Valued.v (ϖv⁻¹) := by
    unfold freqBaseFormula
    rw [holds_not, holds_le, ptValue_rv, ptValue_rv]
    have hL : ptValue ϖ s (vfMulT tPt (Term.var (Sum.inr (Sum.inl i)))) = (ϖv * x i).val :=
      ptValue_of_realize ϖ s _ (realize_vfMulT FM.pack ϖ s (fun a b => (FM.mul a b).symm) rfl rfl)
    have hR : ptValue ϖ s vfOneT = (1 : VF M).val :=
      ptValue_of_realize ϖ s _ (realize_vfOneT FM.pack ϖ s FM.one.symm)
    rw [hL, hR, ← v_lt_iff_not_iLe, map_mul, map_one, map_inv₀]
    exact ⟨fun h => by
        calc Valued.v (x i) = (Valued.v ϖv)⁻¹ * (Valued.v ϖv * Valued.v (x i)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hϖpos.ne', one_mul]
          _ < (Valued.v ϖv)⁻¹ * 1 := mul_lt_mul_of_pos_left h (inv_pos.mpr hϖpos)
          _ = (Valued.v ϖv)⁻¹ := mul_one _,
      fun h => by
        calc Valued.v ϖv * Valued.v (x i) < Valued.v ϖv * (Valued.v ϖv)⁻¹ :=
              mul_lt_mul_of_pos_left h hϖpos
          _ = 1 := mul_inv_cancel₀ hϖpos.ne'⟩
  have hstep (pq : VFRingTerm m × VFRingTerm m) :
      Holds ϖ (freqStepFormula i pq) s ↔
        pq.1.eval ϖv c ≠ 0 ∧ pq.2.eval ϖv c ≠ 0 ∧
          Valued.v (x i) < Valued.v (candVal ϖv c pq) := by
    unfold freqStepFormula
    dsimp only
    have hPT := pq.1.realize_toTerm ϖ hU (Sum.inl ∘ Sum.inl) s c (fun _ => rfl)
    have hQT := pq.2.realize_toTerm ϖ hU (Sum.inl ∘ Sum.inl) s c (fun _ => rfl)
    rw [holds_and, holds_and,
      holds_vfTermNeZero ϖ s _ (pq.1.eval ϖv c) hPT,
      holds_vfTermNeZero ϖ s _ (pq.2.eval ϖv c) hQT,
      holds_not, holds_le, ptValue_rv, ptValue_rv]
    have hL : ptValue ϖ s (vfMulT (vfMulT tPt (pq.1.toTerm (Sum.inl ∘ Sum.inl)))
        (Term.var (Sum.inr (Sum.inl i)))) = ((ϖv * pq.1.eval ϖv c) * x i).val :=
      ptValue_of_realize ϖ s _ (realize_vfMulT FM.pack ϖ s (fun a b => (FM.mul a b).symm)
        (realize_vfMulT FM.pack ϖ s (fun a b => (FM.mul a b).symm) rfl hPT) rfl)
    have hR : ptValue ϖ s (pq.2.toTerm (Sum.inl ∘ Sum.inl)) = (pq.2.eval ϖv c).val :=
      ptValue_of_realize ϖ s _ hQT
    rw [hL, hR, ← v_lt_iff_not_iLe]
    constructor
    · rintro ⟨hP, hQ, hlt⟩
      refine ⟨hP, hQ, ?_⟩
      unfold candVal
      rw [ite_eq_left ⟨hP, hQ⟩, map_mul, map_inv₀]
      have hu_pos : 0 < Valued.v (ϖv * pq.1.eval ϖv c) := v_pos (mul_ne_zero hϖ0 hP)
      rw [map_mul] at hlt
      calc Valued.v (x i)
          = (Valued.v (ϖv * pq.1.eval ϖv c))⁻¹ *
              (Valued.v (ϖv * pq.1.eval ϖv c) * Valued.v (x i)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hu_pos.ne', one_mul]
        _ < (Valued.v (ϖv * pq.1.eval ϖv c))⁻¹ * Valued.v (pq.2.eval ϖv c) :=
            mul_lt_mul_of_pos_left hlt (inv_pos.mpr hu_pos)
    · rintro ⟨hP, hQ, hlt⟩
      refine ⟨hP, hQ, ?_⟩
      unfold candVal at hlt
      rw [ite_eq_left ⟨hP, hQ⟩, map_mul, map_inv₀] at hlt
      have hu_pos : 0 < Valued.v (ϖv * pq.1.eval ϖv c) := v_pos (mul_ne_zero hϖ0 hP)
      rw [map_mul]
      calc Valued.v (ϖv * pq.1.eval ϖv c) * Valued.v (x i)
          < Valued.v (ϖv * pq.1.eval ϖv c) *
              ((Valued.v (ϖv * pq.1.eval ϖv c))⁻¹ * Valued.v (pq.2.eval ϖv c)) :=
            mul_lt_mul_of_pos_left hlt hu_pos
        _ = Valued.v (pq.2.eval ϖv c) := by
            rw [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]
  have hfold : ∀ (L : List (VFRingTerm m × VFRingTerm m)),
      Holds ϖ ((L.map (freqStepFormula i)).foldr (· ⊔ ·) (freqBaseFormula i)) s ↔
        Valued.v (x i) < Valued.v (ϖv⁻¹) ∨
          ∃ pq ∈ L, pq.1.eval ϖv c ≠ 0 ∧ pq.2.eval ϖv c ≠ 0 ∧
            Valued.v (x i) < Valued.v (candVal ϖv c pq) := by
    intro L
    induction L with
    | nil =>
      rw [List.map_nil, List.foldr_nil, hbase]
      exact ⟨Or.inl, fun h => h.elim id (fun ⟨_, hmem, _⟩ => (List.not_mem_nil hmem).elim)⟩
    | cons pq pqs ih =>
      have holds_sup {φ₁ φ₂} : Holds ϖ (φ₁ ⊔ φ₂) s ↔ Holds ϖ φ₁ s ∨ Holds ϖ φ₂ s :=
        Formula.realize_sup
      rw [List.map_cons, List.foldr_cons, holds_sup, hstep pq, ih]
      constructor
      · rintro (hpq | (hb | ⟨pq', hpq', h'⟩))
        · exact Or.inr ⟨pq, List.mem_cons_self, hpq⟩
        · exact Or.inl hb
        · exact Or.inr ⟨pq', List.mem_cons_of_mem _ hpq', h'⟩
      · rintro (hb | ⟨pq', hpq', h'⟩)
        · exact Or.inr (Or.inl hb)
        · rcases List.mem_cons.mp hpq' with rfl | hpq'
          · exact Or.inl h'
          · exact Or.inr (Or.inr ⟨pq', hpq', h'⟩)
  unfold freqCoordFormula freqRadius
  rw [hfold L_PQ, v_lt_maxPtList_iff]
  simp only [List.mem_map]
  constructor
  · rintro (hb | ⟨pq, hpqL, _, _, hlt⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨candVal ϖv c pq, ⟨pq, hpqL, rfl⟩, hlt⟩
  · rintro (hb | ⟨_, ⟨pq, hpqL, rfl⟩, hlt⟩)
    · exact Or.inl hb
    · by_cases hpq : pq.1.eval ϖv c ≠ 0 ∧ pq.2.eval ϖv c ≠ 0
      · exact Or.inr ⟨pq, hpqL, hpq.1, hpq.2, hlt⟩
      · unfold candVal at hlt
        rw [ite_eq_right hpq] at hlt
        exact Or.inl hlt

theorem freqBoxCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {m : ℕ} (L_PQ : List (VFRingTerm m × VFRingTerm m)) (c : Fin m → VF M) (n : ℕ)
    (C : GammaGroundContext M)
    (hC : (((fourierSetting hc S).extendVF c).C.base : Set M) ⊆ (C.real : Set M)) :
    (freqBoxCode L_PQ n).RealizesIn hc C.base ϖ (vfAssign c)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC
        (oPowObj ((fourierSetting hc S).extendVF c) n (freqRadius ϖ hU L_PQ c)
          (freqRadius_ne_zero ϖ hU L_PQ c)
          (freqRadius_mem_extendVF hc ϖ hU S hS L_PQ c)))) := by
  let Tc := (fourierSetting hc S).extendVF c
  let e₂ := freqRadius ϖ hU L_PQ c
  have he₂0 := freqRadius_ne_zero ϖ hU L_PQ c
  have he₂T := freqRadius_mem_extendVF hc ϖ hU S hS L_PQ c
  refine ⟨oPowObj_labels Tc n e₂ he₂0 he₂T, fun x t => ?_, fun w => ?_⟩
  · change (x, fun j => t (Fin.cast (oPowObj_labels Tc n e₂ he₂0 he₂T) j)) ∈
      (oPowObj Tc n e₂ he₂0 he₂T).carrier.carrier ↔ _
    rw [oPowObj_mem]
    change _ ↔ Holds ϖ (Formula.iInf (freqCoordFormula L_PQ)) _
    rw [holds_iInf]
    exact forall_congr' fun i => (holds_freqCoordFormula_iff ϖ hU L_PQ c x _ i).symm
  · refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    change gammaMapValue (oPowObj Tc n e₂ he₂0 he₂T).form w = ∏ j : Fin 0, Fin.elim0 j
    rw [Fin.prod_univ_zero]
    exact oPowObj_form Tc n e₂ he₂0 he₂T w

theorem family_fourier_closed_aux {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0))
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H : KCCFamily m n)
    (hH : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c)) :
    ∃ Hhat : KCCFamily m n, ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      Hhat.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c)
        (fourierIFn _ n (f c)) := by
  obtain ⟨L_PQ, hcover⟩ := exists_finite_works_cover hc ϖ hU S hS γ f H hH
  let Hhat : KCCFamily m n :=
    { r := H.r
      k := fun i => n + H.k i
      ε := H.ε
      hε := H.hε
      code := fun i => phasePintCode (H.code i) (freqBoxCode L_PQ n)
      qf := fun i => phasePintCode_isQF (H.qf i) (freqBoxCode_isQF L_PQ n) }
  refine ⟨Hhat, fun c hγc => ?_⟩
  let Tc := (fourierSetting hc S).extendVF c
  have hThc : Tc.hc = hc := rfl
  obtain ⟨X, F, hF, hrep, hreal⟩ := hH c hγc
  obtain ⟨pq, hpqL, hworks⟩ := hcover c hγc
  obtain ⟨hP, hQ, r, hr0, hlt, hall⟩ := (holds_worksFormula ϖ hU H pq.1 pq.2 c).mp hworks
  have hconst : XConst r F.1 := by
    rw [hrep]
    exact xconst_of_atRadiusM hc ϖ H c Tc hThc X hreal r hr0 hall
  let e₂ := freqRadius ϖ hU L_PQ c
  have he₂0 := freqRadius_ne_zero ϖ hU L_PQ c
  have he₂T := freqRadius_mem_extendVF hc ϖ hU S hS L_PQ c
  let B := oPowObj Tc n e₂ he₂0 he₂T
  let Y : (i : Fin H.r) → VFObject (M := M) (Tc.C.base : Set M) ((1 + n) + (n + H.k i)) :=
    fun i => Bounded.permObj (finCongr (Nat.add_assoc (1 + n) n (H.k i)))
      (phaseObject Tc (VFObject.product Tc.hc (X i) B))
  let Hfun : Tc.Fun (1 + n) := Quotient.mk _ (signedRep (fun i => n + H.k i) H.ε Y)
  have hslice (b : Fin n → VF M) :
      lastSlice Tc Hfun b =
        if ∀ i, Valued.v (b i) < Valued.v e₂ then
          leb (FourierSection4.Bdd.twist (ext0 Tc b) b (coord_mem_ext0 (S := Tc) b)
            (funBc Tc (ext0 Tc b) (base_subset_ext0 Tc b) F.1))
        else 0 := by
    rw [phasePint_signedRep_lastSlice Tc B (oPowObj_isPlain Tc n e₂ he₂0 he₂T) H.k H.ε X b, ← hrep]
    by_cases hb : ∀ i, Valued.v (b i) < Valued.v e₂
    · rw [ite_eq_left ((memObj_oPowObj Tc n e₂ he₂0 he₂T b).mpr hb), ite_eq_left hb]
    · rw [ite_eq_right (mt (memObj_oPowObj Tc n e₂ he₂0 he₂T b).mp hb), ite_eq_right hb]
  have hHinv : FirstInv Tc mmSet Hfun := by
    refine (firstInv_iff_lastSlice _ _).mpr fun b => ?_
    rw [hslice b]
    split_ifs
    · exact leb_inv (firstInv_twist _ _ (firstInv_funBc _ F.2))
    · exact inv_zero _
  have hout_large {t : VF M} (ht : Valued.v e₂ ≤ Valued.v t) :
      1 < Valued.v t * Valued.v r := by
    let ϖv := ptVF ϖ hU
    have hϖ0 : ϖv ≠ 0 := ptVF_ne_zero ϖ hU
    have hu_pos : 0 < Valued.v (ϖv * pq.1.eval ϖv c) := v_pos (mul_ne_zero hϖ0 hP)
    have hcand_le : Valued.v (candVal ϖv c pq) ≤ Valued.v e₂ :=
      le_v_maxPtList_of_mem (ϖv⁻¹) (List.mem_map_of_mem hpqL)
    have hcand_eq : candVal ϖv c pq = (ϖv * pq.1.eval ϖv c)⁻¹ * pq.2.eval ϖv c := by
      unfold candVal
      exact ite_eq_left ⟨hP, hQ⟩
    have h1_lt : 1 < Valued.v (candVal ϖv c pq) * Valued.v r := by
      rw [hcand_eq, map_mul, map_inv₀, mul_assoc, ← map_mul]
      calc (1 : ModelValueGroup M)
          = (Valued.v (ϖv * pq.1.eval ϖv c))⁻¹ * Valued.v (ϖv * pq.1.eval ϖv c) :=
            (inv_mul_cancel₀ hu_pos.ne').symm
        _ < (Valued.v (ϖv * pq.1.eval ϖv c))⁻¹ * Valued.v (pq.2.eval ϖv c * r) :=
            mul_lt_mul_of_pos_left hlt (inv_pos.mpr hu_pos)
    exact lt_of_lt_of_le h1_lt (mul_le_mul_of_nonneg_right (hcand_le.trans ht) zero_le)
  refine ⟨Y, ⟨Hfun, hHinv⟩, ?_, rfl, ?_⟩
  · refine ifn_ext fun b => ?_
    rw [valueKCC_mk, valueKCC_fourierIFn, ← hF, ifnBc_mk]
    by_cases hb : ∀ i, Valued.v (b i) < Valued.v e₂
    · rw [fourierAt_mk, kccAt]
      have hsl : lastSlice Tc Hfun b =
          leb (FourierSection4.Bdd.twist (ext0 Tc b) b (coord_mem_ext0 (S := Tc) b)
            (irepBc (base_subset_ext0 Tc b) F).1) := by
        rw [hslice b, ite_eq_left hb]
        rfl
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext hsl)
    · push Not at hb
      obtain ⟨i₀, hi₀⟩ := hb
      have hz := fourierAt_eq_zero (ext0 Tc b) (coord_mem_ext0 (S := Tc) b)
        (irepBc (base_subset_ext0 Tc b) F) (hconst.funBc (base_subset_ext0 Tc b))
        i₀ (hout_large hi₀)
      rw [hz, kccAt]
      refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
      show Inv _ ooSet (lastSlice Tc Hfun b)
      have hnb : ¬ ∀ i, Valued.v (b i) < Valued.v e₂ := fun h => not_lt.mpr hi₀ (h i₀)
      have hsl0 : lastSlice Tc Hfun b = 0 := by
        rw [hslice b, ite_eq_right hnb]
      rw [hsl0]
      exact inv_zero ooSet
  · intro i C hC
    exact phasePintCode_realizesIn hc ϖ Tc hThc c (X i) B _ _ C hC (hreal i C hC)
      (freqBoxCode_realizesIn hc ϖ hU S hS L_PQ c n C hC)

end FamilyFourierClosed

end SpecializingHK.PaperIII.Section3.ClosureAux
