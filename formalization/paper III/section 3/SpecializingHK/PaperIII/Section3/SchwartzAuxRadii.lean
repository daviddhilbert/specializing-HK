import SpecializingHK.PaperIII.Section3.KCC

/-!
# Auxiliary lemmas for Proposition 3.6: field generation and radii in `Γ(𝕊_ϖ) = ℤ v(ϖ)`

1. `fourierSetting_fieldGenerated_named`: `fourierSetting hc S` is field-generated.
2. `ptVF`, `ptVF_ne_zero`, `ptVF_v_lt_one`, `one_lt_ptVal`: extracting `ϖ ∈ VF(M)` with `ϖ ≠ 0`
   and `v(ϖ) > 0` (`Valued.v ϖ < 1`) from `hU : ModelsTheory ϖ ACVFpt`.
3. `exists_zpow_eq_of_gammaNamed`, `exists_zpow_le_of_gammaNamed`, `exists_le_zpow_of_gammaNamed`:
   every `γ ∈ Γ` definable over `𝕊_ϖ = dcl(ϖ)` lies in the divisible hull of `v(ϖ)` (without
   `HenselizationInput` or `IsHenselian`), hence is bracketed between integer powers of `v(ϖ)`.
4. `openDiscFormula1`, `openPolyFormula`: quantifier-free `L_RV(ϖ)`-formulas for open polydiscs
   `𝔬(0, m v(ϖ))` with their exact semantics in `M` and in local fields `L`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory ValuativeRel
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3.SchwartzAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

/-! ### Field generation of `fourierSetting` -/

theorem fourierSetting_fieldGenerated_named {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) :
    ∀ γ ∈ (fourierSetting hc S).base.gamma,
      Bounded.GammaNamed ((fourierSetting hc S).C.base : Set M) γ := by
  intro γ hγ
  have h : (vfPointsOf S).Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {γ}} :=
    (gamma_real_codes_iff hc (vfPointsOf S) {γ}).mp hγ
  exact h.mono (fun _ hx => hx.1)

/-! ### Local field order of the distinguished point -/

theorem eL_pos (L : PointedLocalField) : 0 < eL L := by
  unfold eL
  exact (vL_lt_one_iff L.isPoint.1).mp L.isPoint.2

/-! ### `LRVpt` term realization helpers -/

section PtSemantics

variable {K α : Type} [LRV.Structure K] {ϖ : K} (z : α → PaperI.Section2.Pointed K ϖ)

theorem realize_ptTPt' :
    (tPt : LRVpt.Term α).realize (M := PaperI.Section2.Pointed K ϖ) z =
      PaperI.Section2.Pointed.mk ϖ ϖ := rfl

theorem realize_ptRVOne' :
    (PtTerm.rvOne : LRVpt.Term α).realize (M := PaperI.Section2.Pointed K ϖ) z =
      PaperI.Section2.Pointed.mk ϖ (iRVOne (M := K)) := by
  change Structure.funMap (L := LRV) Fn.rvOne _ = Structure.funMap (L := LRV) Fn.rvOne _
  congr
  funext i
  exact i.elim0

theorem realize_ptRV' (x : LRVpt.Term α) :
    (PtTerm.rv x).realize (M := PaperI.Section2.Pointed K ϖ) z =
      PaperI.Section2.Pointed.mk ϖ (iRv (x.realize (M := PaperI.Section2.Pointed K ϖ) z : K)) :=
  Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvMap) (t := x) (v := z)

theorem realize_ptRVMul' (a b : LRVpt.Term α) :
    (ptRVMul a b).realize (M := PaperI.Section2.Pointed K ϖ) z =
      PaperI.Section2.Pointed.mk ϖ
        (iRVMul (a.realize (M := PaperI.Section2.Pointed K ϖ) z : K)
          (b.realize (M := PaperI.Section2.Pointed K ϖ) z : K)) :=
  Term.realize_functions_apply₂ (L := LRVpt) (f := Sum.inl Fn.rvMul) (t₁ := a) (t₂ := b) (v := z)

theorem realize_ptRVInv' (a : LRVpt.Term α) :
    (ptRVInv a).realize (M := PaperI.Section2.Pointed K ϖ) z =
      PaperI.Section2.Pointed.mk ϖ
        (iRVInvFn (a.realize (M := PaperI.Section2.Pointed K ϖ) z : K)) :=
  Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvInv) (t := a) (v := z)

theorem realize_ptLe' (a b : LRVpt.Term α) :
    (PtTerm.le a b).Realize (M := PaperI.Section2.Pointed K ϖ) z ↔
      iLe (a.realize (M := PaperI.Section2.Pointed K ϖ) z : K)
        (b.realize (M := PaperI.Section2.Pointed K ϖ) z : K) :=
  Formula.realize_rel₂ (L := LRVpt) (R := Sum.inl Rel.rvLe) (t₁ := a) (t₂ := b) (v := z)

end PtSemantics

/-! ### Extracting `ϖ ∈ VF` and powers of `v(ϖ)` from `ACVFpt` -/

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt)

/-- `ϖ` as a point of `VF M`. -/
def ptVF : VF M :=
  ⟨ϖ, iVF_of_modelsTheory_ACVFpt hU⟩

omit [M ⊨ Axioms.ACVF] in
@[simp] theorem ptVF_val : (ptVF ϖ hU).val = ϖ := rfl

theorem ptVF_ne_zero : ptVF ϖ hU ≠ 0 := by
  have hp := ((modelsTheory_ACVFpt_iff ϖ).mp hU).2.2
  have he := Formula.realize_not.mp (Formula.realize_inf.mp (Formula.realize_inf.mp hp).1).2
  intro hz
  apply he
  apply Formula.realize_equal.mpr
  let s : Empty → PaperI.Section2.Pointed M ϖ := default
  have hrv : (PtTerm.rv tPt : LRVpt.Term Empty).realize s = iRv ϖ :=
    realize_ptRV' s tPt
  have hzero : (PtTerm.rvZero : LRVpt.Term Empty).realize s = (iRVZero : M) := by
    change Structure.funMap (L := LRV) (M := M) Fn.rvZero _ = _
    exact congrArg (Structure.funMap (L := LRV) (M := M) Fn.rvZero)
      (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))
  change (PtTerm.rv tPt : LRVpt.Term Empty).realize s = PtTerm.rvZero.realize s
  rw [hrv, hzero]
  exact (congrArg (fun x : VF M => iRv x.val) hz).trans (RVCalc.rv_zero_eq inferInstance)

/-- `v(ϖ) ∈ Γ(M)`. -/
def ptVal : Gamma M := finiteValue (ptVF ϖ hU) (ptVF_ne_zero ϖ hU)

theorem ptVF_v_lt_one : Valued.v (ptVF ϖ hU) < 1 := by
  have hp := ((modelsTheory_ACVFpt_iff ϖ).mp hU).2.2
  have hnotle : ¬ (PtTerm.le (PtTerm.rv tPt) PtTerm.rvOne).Realize
      (M := PaperI.Section2.Pointed M ϖ) (default : Empty → PaperI.Section2.Pointed M ϖ) :=
    Formula.realize_not.mp (Formula.realize_inf.mp (Formula.realize_inf.mp hp).2).2
  let s : Empty → PaperI.Section2.Pointed M ϖ := default
  have hrv : ((PtTerm.rv tPt : LRVpt.Term Empty).realize (M := PaperI.Section2.Pointed M ϖ) s : M) =
      iRv (ptVF ϖ hU).val :=
    realize_ptRV' s tPt
  have hone : ((PtTerm.rvOne : LRVpt.Term Empty).realize (M := PaperI.Section2.Pointed M ϖ) s : M) =
      iRv (1 : VF M).val := by
    rw [realize_ptRVOne']
    change (iRVOne : M) = iRv (1 : VF M).val
    have h1 : DiamondIntegral.Section2.rv M (1 : VF M) = (1 : CanonicalRV.RVSort M) :=
      map_one RVOperations.rvHom
    exact RVOperations.one_val.symm.trans (congrArg Subtype.val h1.symm)
  have hni : ¬ iLe (iRv (ptVF ϖ hU).val) (iRv (1 : VF M).val) := by
    intro hle
    apply hnotle
    rw [realize_ptLe', hrv, hone]
    exact hle
  have hlt := (FourierSection4.Bdd.v_lt_iff_not_iLe (ptVF ϖ hU) 1).mpr hni
  rwa [map_one] at hlt

theorem one_lt_ptVal : (1 : Gamma M) < ptVal ϖ hU := by
  have hlt : Valued.v (ptVF ϖ hU) < Valued.v (1 : VF M) := by
    rw [map_one]; exact ptVF_v_lt_one ϖ hU
  have hval : (1 : Gamma M).val < (ptVal ϖ hU).val := by
    unfold ptVal
    rw [← vfValue_one', finiteValue_val]
    exact (vlt_iff (1 : VF M) (ptVF ϖ hU)).mpr hlt
  exact hval

theorem ptVal_zpow_strictMono : StrictMono (fun m : ℤ => ptVal ϖ hU ^ m) :=
  zpow_right_strictMono (one_lt_ptVal ϖ hU)

theorem ptVF_zpow_finiteValue (m : ℤ) :
    finiteValue (ptVF ϖ hU ^ m) (zpow_ne_zero m (ptVF_ne_zero ϖ hU)) = ptVal ϖ hU ^ m := by
  apply Subtype.ext
  unfold ptVal
  rw [gamma_val_zpow, finiteValue_val, finiteValue_val]
  change RVOperations.vrvHom (DiamondIntegral.Section2.rv M (ptVF ϖ hU ^ m)) = _
  have hrv : DiamondIntegral.Section2.rv M (ptVF ϖ hU ^ m) =
      (DiamondIntegral.Section2.rv M (ptVF ϖ hU)) ^ m :=
    map_zpow₀ RVOperations.rvHom (ptVF ϖ hU) m
  rw [hrv, map_zpow₀]
  rfl

theorem ptVF_mem_base (S : PaperBase M) (hS : S.base = pointedBase hc ϖ) :
    (ptVF ϖ hU).val ∈ (S.base : Set M) := by
  rw [hS, ptVF_val]
  exact subset_definableClosure {ϖ} rfl

theorem ptVF_zpow_mem_base (S : PaperBase M) (hS : S.base = pointedBase hc ϖ) (m : ℤ) :
    (ptVF ϖ hU ^ m).val ∈ (S.base : Set M) := by
  have h1 : (1 : VF M).val ∈ (S.base : Set M) := (fourierSetting hc S).one_mem_base
  have hϖ : (ptVF ϖ hU).val ∈ (S.base : Set M) := ptVF_mem_base hc ϖ hU S hS
  have hmul : ∀ x y : VF M, x.val ∈ (S.base : Set M) → y.val ∈ (S.base : Set M) →
      (x * y).val ∈ (S.base : Set M) := fun x y hx hy =>
    S.base.fun_mem Fn.vfMul ![x.val, y.val] (fun i => by fin_cases i <;> assumption)
  have hpow : ∀ n : ℕ, (ptVF ϖ hU ^ n).val ∈ (S.base : Set M) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact h1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hϖ
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow n
  | negSucc n =>
      rw [zpow_negSucc]
      exact (fourierSetting hc S).inv_mem_base (hpow (n + 1))

/-! ### Divisible hull bound for `𝕊_ϖ` (without `HenselizationInput`) -/

include hc in
private theorem ratField_substructure :
    ∃ N : LRV.Substructure M, ϖ ∈ (N : Set M) ∧
      valueGroup (N : Set M) ⊆ (Subgroup.zpowers (ptVal ϖ hU) : Set (Gamma M)) := by
  have h00 : M ⊨ Axioms.ACVF00 := ((modelsTheory_ACVFpt_iff ϖ).mp hU).1
  let ϖv : VFType (M := M) := ptVF ϖ hU
  let F := ratField ϖv
  let v := SpecializingHK.PaperI.Section3.ambientValuation (M := M)
  let u := v.comap F.subtype
  have hϖ0 : ϖv ≠ 0 := ptVF_ne_zero ϖ hU
  have hϖ1 : v ϖv < 1 := ptVF_v_lt_one ϖ hU
  have hϖF : ϖv ∈ F := Subfield.subset_closure (Set.mem_singleton ϖv)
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
  refine ⟨N, ⟨Sum.inl ⟨ϖv, hϖF⟩, hVF ⟨ϖv, hϖF⟩⟩, ?_⟩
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
    have hmem : vfFiniteValue y.val hy0 ∈
        {δ : Γ M | ∃ (x : VFType (M := M)) (hx0 : x ≠ 0),
          x ∈ ratField ϖv ∧ vfFiniteValue x hx0 = δ} :=
      ⟨y.val, hy0, y.property, rfl⟩
    rw [ratField_valueGroup_eq ϖv h00 hϖ0 hϖ1] at hmem
    exact hmem

theorem exists_zpow_eq_of_gammaNamed (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {γ : Gamma M} (hγ : Bounded.GammaNamed (S.base : Set M) γ) :
    ∃ (k : ℕ) (r : ℤ), 0 < k ∧ γ ^ k = ptVal ϖ hU ^ r := by
  obtain ⟨N, hϖN, hvalN⟩ := ratField_substructure hc ϖ hU
  have hγ_S : γ ∈ (closureBase (⟨(S.base : Set M), ∅⟩ : Base (M := M))).gamma :=
    (gamma_real_codes_iff hc (S.base : Set M) {γ}).mpr hγ
  have hS_le : (S.base : Set M) ⊆ (closureBase (⟨(N : Set M), ∅⟩ : Base (M := M))).real := by
    intro x hx
    rw [hS] at hx
    have h1 : x ∈ (closureBase (⟨{ϖ}, ∅⟩ : Base (M := M))).real := by
      obtain ⟨σ, hσ⟩ := hx
      exact ⟨σ, (dcl_base_empty_iff {ϖ} σ x).mpr hσ⟩
    exact (closureBase_mono (B := (⟨{ϖ}, ∅⟩ : Base (M := M))) (C := (⟨(N : Set M), ∅⟩ : Base (M := M)))
      (Set.singleton_subset_iff.mpr hϖN) (Set.empty_subset _)).1 h1
  have hγ_N_base : γ ∈ (closureBase (⟨(N : Set M), ∅⟩ : Base (M := M))).gamma := by
    have hle := closureBase_mono (B := (⟨(S.base : Set M), ∅⟩ : Base (M := M)))
      (C := closureBase (⟨(N : Set M), ∅⟩ : Base (M := M))) hS_le (Set.empty_subset _)
    rw [closureBase_idempotent] at hle
    exact hle.2 hγ_S
  have hγ_N : (N : Set M).Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {γ}} :=
    (gamma_real_codes_iff hc (N : Set M) {γ}).mp hγ_N_base
  have hcode : DiamondIntegral.Section2.GammaStable.codeSet ({fun _ => γ} : Set (Fin 1 → Γ M)) =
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
  have hdiv : γ ∈ divisibleHull (N : Set M) :=
    mem_divisibleHull_of_definable hc S N γ (hcode.symm ▸ hγ_N)
  obtain ⟨k, hk, hmem⟩ := hdiv
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hvalN hmem)
  exact ⟨k, r, hk, hr.symm⟩

theorem exists_zpow_le_of_gammaNamed (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {γ : Gamma M} (hγ : Bounded.GammaNamed (S.base : Set M) γ) :
    ∃ m : ℤ, ptVal ϖ hU ^ m ≤ γ := by
  obtain ⟨k, r, hk, hkr⟩ := exists_zpow_eq_of_gammaNamed hc ϖ hU S hS hγ
  refine ⟨r / (k : ℤ), ?_⟩
  rw [← gamma_pow_le_iff hk]
  rw [hkr, ← zpow_natCast, ← zpow_mul]
  apply (ptVal_zpow_strictMono ϖ hU).monotone
  have hmod : 0 ≤ r % (k : ℤ) := Int.emod_nonneg r (by omega)
  have hdiv : (k : ℤ) * (r / (k : ℤ)) + r % (k : ℤ) = r := Int.mul_ediv_add_emod r (k : ℤ)
  linarith

theorem exists_le_zpow_of_gammaNamed (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {γ : Gamma M} (hγ : Bounded.GammaNamed (S.base : Set M) γ) :
    ∃ m : ℤ, γ ≤ ptVal ϖ hU ^ m := by
  obtain ⟨k, r, hk, hkr⟩ := exists_zpow_eq_of_gammaNamed hc ϖ hU S hS hγ
  refine ⟨r / (k : ℤ) + 1, ?_⟩
  rw [← gamma_pow_le_iff hk]
  rw [hkr, ← zpow_natCast, ← zpow_mul]
  apply (ptVal_zpow_strictMono ϖ hU).monotone
  have hmod : r % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos r (by omega)
  have hdiv : (k : ℤ) * (r / (k : ℤ)) + r % (k : ℤ) = r := Int.mul_ediv_add_emod r (k : ℤ)
  linarith

/-! ### Quantifier-free formulas for open polydiscs of radius `m v(ϖ)` -/

section PolyFormulas

private theorem realize_ptRVPow_model_aux {α : Type} (z : α → PaperI.Section2.Pointed M ϖ)
    (a : LRVpt.Term α) (u : CanonicalRV.RVSort M)
    (hu : (a.realize (M := PaperI.Section2.Pointed M ϖ) z : M) = u.val) :
    ∀ n : ℕ, ((ptRVPow a n).realize (M := PaperI.Section2.Pointed M ϖ) z : M) = (u ^ n).val
  | 0 => by rw [ptRVPow, realize_ptRVOne', pow_zero, RVOperations.one_val]; rfl
  | n + 1 => by
      rw [ptRVPow, realize_ptRVMul']
      change iRVMul ((ptRVPow a n).realize (M := PaperI.Section2.Pointed M ϖ) z : M)
        (a.realize (M := PaperI.Section2.Pointed M ϖ) z : M) = (u ^ (n + 1)).val
      rw [realize_ptRVPow_model_aux z a u hu n, hu, pow_succ, RVOperations.mul_val]

private theorem realize_ptRVZPow_model_aux {α : Type} (z : α → PaperI.Section2.Pointed M ϖ)
    (a : LRVpt.Term α) (u : CanonicalRV.RVSort M)
    (hu : (a.realize (M := PaperI.Section2.Pointed M ϖ) z : M) = u.val) (r : ℤ) :
    ((ptRVZPow a r).realize (M := PaperI.Section2.Pointed M ϖ) z : M) = (u ^ r).val := by
  cases r with
  | ofNat n =>
      rw [ptRVZPow, Int.ofNat_eq_natCast, zpow_natCast]
      exact realize_ptRVPow_model_aux ϖ z a u hu n
  | negSucc n =>
      rw [ptRVZPow, realize_ptRVInv']
      change iRVInvFn ((ptRVPow a (n + 1)).realize (M := PaperI.Section2.Pointed M ϖ) z : M) = _
      rw [realize_ptRVPow_model_aux ϖ z a u hu (n + 1), zpow_negSucc, RVOperations.inv_val]

/-- Quantifier-free formula in one `VF` variable for `x ∈ 𝔬(0, m v(ϖ))`. -/
def openDiscFormula1 (m : ℤ) : LRVpt.Formula (Fin 1 ⊕ Fin 0) :=
  ∼(PtTerm.le (PtTerm.rv (Term.var (Sum.inl 0))) (ptRVZPow (PtTerm.rv tPt) m))

theorem openDiscFormula1_isQF (m : ℤ) : (openDiscFormula1 m).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF.not

theorem holds_openDiscFormula1_model (m : ℤ) (x : VF M) :
    Holds ϖ (openDiscFormula1 m) (vfAssign ![x]) ↔ (ptVal ϖ hU ^ m).val < vfValue x := by
  unfold openDiscFormula1 Holds
  rw [Formula.realize_not, realize_ptLe']
  have hrvx : ((PtTerm.rv (Term.var (Sum.inl 0))).realize (M := PaperI.Section2.Pointed M ϖ)
      (vfAssign ![x]) : M) = (DiamondIntegral.Section2.rv M x).val := by
    rw [realize_ptRV']; rfl
  have hrvϖ : ((ptRVZPow (PtTerm.rv tPt) m).realize (M := PaperI.Section2.Pointed M ϖ)
      (vfAssign ![x]) : M) = ((DiamondIntegral.Section2.rv M (ptVF ϖ hU)) ^ m).val :=
    realize_ptRVZPow_model_aux ϖ _ (PtTerm.rv tPt) (DiamondIntegral.Section2.rv M (ptVF ϖ hU)) (by
      rw [realize_ptRV', realize_ptTPt']; rfl) m
  rw [hrvx, hrvϖ, ← Values.vrv_le_iff (DiamondIntegral.Section2.rv M x)
    ((DiamondIntegral.Section2.rv M (ptVF ϖ hU)) ^ m), not_le]
  have hv : Values.vrv ((DiamondIntegral.Section2.rv M (ptVF ϖ hU)) ^ m) = (ptVal ϖ hU ^ m).val := by
    change RVOperations.vrvHom ((DiamondIntegral.Section2.rv M (ptVF ϖ hU)) ^ m) = _
    rw [map_zpow₀, gamma_val_zpow]
    rfl
  rw [hv]
  rfl

theorem holds_openDiscFormula1_model_v (m : ℤ) (x : VF M) :
    Holds ϖ (openDiscFormula1 m) (vfAssign ![x]) ↔ Valued.v x < Valued.v (ptVF ϖ hU ^ m) := by
  rw [holds_openDiscFormula1_model ϖ hU m x, ← ptVF_zpow_finiteValue ϖ hU m, finiteValue_val, vlt_iff]

/-- Quantifier-free formula in `n` `VF` variables for `x ∈ 𝔬(0, m v(ϖ))^n`. -/
def openPolyFormula (n : ℕ) (m : ℤ) : LRVpt.Formula (Fin n ⊕ Fin 0) :=
  Formula.iInf fun i : Fin n =>
    (openDiscFormula1 m).relabel (Sum.elim (fun _ => Sum.inl i) Fin.elim0)

theorem openPolyFormula_isQF (n : ℕ) (m : ℤ) : (openPolyFormula n m).IsQF := by
  let g : Fin n → LRVpt.Formula (Fin n ⊕ Fin 0) :=
    fun i => (openDiscFormula1 m).relabel (Sum.elim (fun _ => (Sum.inl i : Fin n ⊕ Fin 0)) Fin.elim0)
  have fold (l : List (Fin n)) : ((l.map g).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons a l ih =>
        exact (BoundedFormula.IsQF.relabel (openDiscFormula1_isQF m) _).inf ih
  unfold openPolyFormula Formula.iInf BoundedFormula.iInf
  exact fold _

theorem holds_openPolyFormula_model {n : ℕ} (m : ℤ) (x : Fin n → VF M) :
    Holds ϖ (openPolyFormula n m) (vfAssign x) ↔ ∀ i, (ptVal ϖ hU ^ m).val < vfValue (x i) := by
  change (Formula.iInf _).Realize (M := PaperI.Section2.Pointed M ϖ) (vfAssign x) ↔ _
  rw [Formula.realize_iInf]
  refine forall_congr' fun i => ?_
  rw [Formula.realize_relabel]
  have hcomp : (vfAssign x : Fin n ⊕ Fin 0 → M) ∘ Sum.elim (fun _ : Fin 1 => Sum.inl i) Fin.elim0 =
      vfAssign ![x i] := by
    funext j
    rcases j with j | j
    · rw [Fin.eq_zero j]; rfl
    · exact j.elim0
  exact (congrArg (Holds ϖ (openDiscFormula1 m)) hcomp).to_iff.trans
    (holds_openDiscFormula1_model ϖ hU m (x i))

theorem holds_openPolyFormula_model_v {n : ℕ} (m : ℤ) (x : Fin n → VF M) :
    Holds ϖ (openPolyFormula n m) (vfAssign x) ↔ ∀ i, Valued.v (x i) < Valued.v (ptVF ϖ hU ^ m) := by
  rw [holds_openPolyFormula_model ϖ hU m x]
  refine forall_congr' fun i => ?_
  rw [← ptVF_zpow_finiteValue ϖ hU m, finiteValue_val, vlt_iff]

end PolyFormulas

end Pointed

section LocalPoly

private def rvPowL' (L : PointedLocalField) (q : L.RV) : ℕ → L.RV
  | 0 => some 1
  | n + 1 => _root_.RVCalc.rvMul (vL L.carrier) (rvPowL' L q n) q

private theorem realize_ptRVPow_local_aux {α : Type} (L : PointedLocalField)
    (z : α → PaperI.Section2.Pointed L.K L.pt)
    (a : LRVpt.Term α) (q : L.RV)
    (hq : (a.realize (M := PaperI.Section2.Pointed L.K L.pt) z : L.K) = Sum.inr q) :
    ∀ n : ℕ, ((ptRVPow a n).realize (M := PaperI.Section2.Pointed L.K L.pt) z : L.K) =
      Sum.inr (rvPowL' L q n)
  | 0 => by
      rw [ptRVPow, realize_ptRVOne', rvPowL']
      exact ACVFQE.Models.ConcreteValued.rvOne_eq (vL L.carrier)
  | n + 1 => by
      rw [ptRVPow, realize_ptRVMul', rvPowL']
      change iRVMul ((ptRVPow a n).realize (M := PaperI.Section2.Pointed L.K L.pt) z : L.K)
        (a.realize (M := PaperI.Section2.Pointed L.K L.pt) z : L.K) = _
      rw [realize_ptRVPow_local_aux L z a q hq n, hq]
      exact ACVFQE.Models.ConcreteValued.rvMul_eq (vL L.carrier) _ _

private theorem rvPowL'_some (L : PointedLocalField) (u : RVLUnit L.carrier) :
    ∀ n : ℕ, rvPowL' L (some u) n = some (u ^ n)
  | 0 => by rw [rvPowL', pow_zero]
  | n + 1 => by rw [rvPowL', rvPowL'_some L u n, pow_succ]; exact _root_.RVCalc.rvMul_some (u ^ n) u

private theorem realize_ptRVZPow_local_aux {α : Type} (L : PointedLocalField)
    (z : α → PaperI.Section2.Pointed L.K L.pt) (a : LRVpt.Term α) (u : RVLUnit L.carrier)
    (hu : (a.realize (M := PaperI.Section2.Pointed L.K L.pt) z : L.K) = Sum.inr (some u)) (r : ℤ) :
    ((ptRVZPow a r).realize (M := PaperI.Section2.Pointed L.K L.pt) z : L.K) =
      Sum.inr (some (u ^ r)) := by
  cases r with
  | ofNat n =>
      rw [ptRVZPow, Int.ofNat_eq_natCast, zpow_natCast, ← rvPowL'_some]
      exact realize_ptRVPow_local_aux L z a (some u) hu n
  | negSucc n =>
      rw [ptRVZPow, realize_ptRVInv']
      change iRVInvFn ((ptRVPow a (n + 1)).realize (M := PaperI.Section2.Pointed L.K L.pt) z : L.K) = _
      rw [realize_ptRVPow_local_aux L z a (some u) hu (n + 1), rvPowL'_some,
        ACVFQE.Models.ConcreteValued.rvInv_eq (vL L.carrier), Option.map_some, zpow_negSucc]

private theorem vrv_some_zpow_aux (L : PointedLocalField) (u : RVLUnit L.carrier) (r : ℤ) :
    _root_.RVCalc.vrv (vL L.carrier) (some (u ^ r)) =
      (_root_.RVCalc.vrv (vL L.carrier) (some u)) ^ r := by
  have hinv : ∀ a : RVLUnit L.carrier,
      _root_.RVCalc.vrvUnit (vL L.carrier) a⁻¹ = (_root_.RVCalc.vrvUnit (vL L.carrier) a)⁻¹ := by
    intro a
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [_root_.RVCalc.vrv_some, _root_.RVCalc.vrv_some]
  cases r with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, map_pow]
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, hinv, map_pow]

private theorem ordZ_zpow_aux (L : PointedLocalField) (a : L.carrier) (n : ℤ) :
    ordZ L.carrier (a ^ n) = n * ordZ L.carrier a := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, ordZ_pow]
  | negSucc n =>
      rw [zpow_negSucc, ordZ_inv, ordZ_pow]
      simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one, neg_mul]

theorem holdsAt_openDiscFormula1_local (L : PointedLocalField) (m : ℤ) (x : L.carrier) :
    L.HoldsAt (openDiscFormula1 m) ![x] Fin.elim0 ↔
      ((m * eL L : ℤ) : WithTop ℤ) < ord L.carrier x := by
  let u₀ : RVLUnit L.carrier :=
    QuotientGroup.mk' (_root_.RVCalc.principalUnits (vL L.carrier))
      (Units.mk0 L.point L.isPoint.1)
  have hu₀ : rvL L.carrier L.point = some u₀ := _root_.RVCalc.rv_of_ne L.isPoint.1
  change Holds L.pt (openDiscFormula1 m) (L.assign ![x] Fin.elim0) ↔ _
  unfold openDiscFormula1 Holds
  rw [Formula.realize_not, realize_ptLe']
  have hrvx : ((PtTerm.rv (Term.var (Sum.inl 0))).realize (M := PaperI.Section2.Pointed L.K L.pt)
      (L.assign ![x] Fin.elim0) : L.K) = Sum.inr (rvL L.carrier x) := by
    rw [realize_ptRV']
    exact ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) x
  have hrvϖ : ((ptRVZPow (PtTerm.rv tPt) m).realize (M := PaperI.Section2.Pointed L.K L.pt)
      (L.assign ![x] Fin.elim0) : L.K) = Sum.inr (some (u₀ ^ m)) :=
    realize_ptRVZPow_local_aux L _ (PtTerm.rv tPt) u₀ (by
      rw [realize_ptRV', realize_ptTPt']
      change iRv (Sum.inl L.point : L.K) = Sum.inr (some u₀)
      rw [ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) L.point]
      exact congrArg Sum.inr hu₀) m
  rw [hrvx, hrvϖ, ACVFQE.Models.ConcreteValued.le_inr, not_le, vrv_some_zpow_aux, ← hu₀,
    _root_.RVCalc.vrv_rv, _root_.RVCalc.vrv_rv]
  by_cases hx : x = 0
  · rw [hx, map_zero, ord_zero]
    have hpos : (0 : ValueGroupWithZero L.carrier) < vL L.carrier L.point ^ m :=
      zero_lt_iff.mpr (zpow_ne_zero m ((vL L.carrier).ne_zero_iff.mpr L.isPoint.1))
    exact ⟨fun _ => WithTop.coe_lt_top _, fun _ => hpos⟩
  · rw [← map_zpow₀, vL_lt_iff hx (zpow_ne_zero m L.isPoint.1), ordZ_zpow_aux,
      ord_of_ne_zero hx, WithTop.coe_lt_coe]
    rfl

theorem holdsAt_openPolyFormula_local (L : PointedLocalField) {n : ℕ} (m : ℤ)
    (x : Fin n → L.carrier) :
    L.HoldsAt (openPolyFormula n m) x Fin.elim0 ↔
      ∀ i, ((m * eL L : ℤ) : WithTop ℤ) < ord L.carrier (x i) := by
  change (Formula.iInf _).Realize (M := PaperI.Section2.Pointed L.K L.pt) (L.assign x Fin.elim0) ↔ _
  rw [Formula.realize_iInf]
  refine forall_congr' fun i => ?_
  rw [Formula.realize_relabel]
  have hcomp : L.assign x Fin.elim0 ∘ Sum.elim (fun _ : Fin 1 => Sum.inl i) Fin.elim0 =
      L.assign ![x i] Fin.elim0 := by
    funext j
    rcases j with j | j
    · rw [Fin.eq_zero j]; rfl
    · exact j.elim0
  exact (congrArg (Holds L.pt (openDiscFormula1 m)) hcomp).to_iff.trans
    (holdsAt_openDiscFormula1_local L m (x i))

end LocalPoly

end SpecializingHK.PaperIII.Section3.SchwartzAux
