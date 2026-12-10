import SpecializingHK.PaperII.Section5.Statements
import FourierSection5.QuestionCLemma810Proof

/-!
# Paper II, Lemma 5.10

Proof of Lemma 5.10 (`SpecializingHK.PaperII.Section5.Lemma510`) by constructing a Fourier-ACVF
`Setting M` with the same real base from a paper-I base `S : PaperBase M` and invoking
`FourierSection5.SpecHK.specHK_lemma810`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section9
open DiamondIntegral.Section2 DiamondIntegral.Section6
open FourierSection2

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI.Section2

section ToFourierSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The `VF`-points of a paper-I base `S`. -/
private def vfPointsOf (S : PaperBase M) : Set M :=
  {x | x ∈ (S.base : Set M) ∧ iVF x}

private theorem closure_vfPointsOf_real (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) :
    (closureBase (⟨vfPointsOf S, ∅⟩ : Base (M := M))).real = (S.base : Set M) := by
  apply Set.Subset.antisymm
  · rintro x ⟨σ, hx⟩
    apply S.isBase.dclClosed
    exact ⟨σ, ((dcl_base_empty_iff (vfPointsOf S) σ x).mp hx).mono (fun _ h => h.1)⟩
  · intro c hcS
    rcases TypedModelMap.sort_cover (M := M) c with hv | hr
    · exact (subset_closureBase _).1 ⟨hcS, hv⟩
    · obtain ⟨a, haS, haVF, hac⟩ := S.isBase.vfGenerated c hcS hr
      have ha' : a ∈ (closureBase (⟨vfPointsOf S, ∅⟩ : Base (M := M))).real :=
        (subset_closureBase _).1 ⟨haS, haVF⟩
      have h := Setting.closureBase_real_fun_mem hc (⟨vfPointsOf S, ∅⟩ : Base (M := M))
        Fn.rvMap ![a] (fun i => by fin_cases i; exact ha')
      rw [← hac]
      exact h

private theorem exists_vf_value_gt_one (S : PaperBase M) :
    ∃ (x : VF M) (hx0 : x ≠ 0), x.val ∈ (S.base : Set M) ∧ (1 : Gamma M) < finiteValue x hx0 := by
  obtain ⟨γ, hγ, hne⟩ := S.isBase.nontrivial
  have hgt : ∃ δ ∈ valueGroup (S.base : Set M), (1 : Gamma M) < δ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨γ⁻¹, S.valueSubgroup.inv_mem hγ, one_lt_inv'.mpr hlt⟩
    · exact ⟨γ, hγ, hgt⟩
  obtain ⟨δ, ⟨t, htS, htv⟩, hδ1⟩ := hgt
  obtain ⟨a, haS, haVF, harv⟩ := S.isBase.vfGenerated t.val.val htS t.val.property
  let x : VF M := ⟨a, haVF⟩
  have hrv : DiamondIntegral.Section2.rv M x = t.val := Subtype.ext harv
  have hx0 : x ≠ 0 := fun h => t.property (hrv.symm.trans (h ▸ rv_zero))
  have hval : finiteValue x hx0 = δ := by
    rw [← htv]
    apply Subtype.ext
    show vfValue x = (rvFiniteValue t).val
    rw [rvFiniteValue_val]
    exact congrArg Values.vrv hrv
  exact ⟨x, hx0, haS, hval ▸ hδ1⟩

/-- A paper-I base `S : PaperBase M` gives a Fourier-ACVF `Setting M` with the same real base. -/
private def toFourierSetting (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) : Setting M :=
  let A := vfPointsOf S
  have hA : Cardinal.mk A < S.κ :=
    (Cardinal.mk_le_mk_of_subset (fun _ hx => hx.1 : A ⊆ (S.base : Set M))).trans_lt S.small
  let x : VF M := Classical.choose (exists_vf_value_gt_one S)
  have hxSpec := Classical.choose_spec (exists_vf_value_gt_one S)
  let hx0 : x ≠ 0 := Classical.choose hxSpec
  have hxMem : x.val ∈ (S.base : Set M) := (Classical.choose_spec hxSpec).1
  have hxGt : (1 : Gamma M) < finiteValue x hx0 := (Classical.choose_spec hxSpec).2
  { hc := hc
    C := S.toBaseContext
    Ξ := (closureBase (⟨A, ∅⟩ : Base (M := M))).gamma
    hΞ := IntegrationInACVF.Section6.closureBase_gamma_small S.uncountable _ hA
      (by simpa using Cardinal.aleph0_pos.trans S.uncountable)
    generated := ⟨A, ∅, fun _ hx => hx.1, Set.empty_subset _, fun _ hx => hx.2,
      IntegrationInACVF.Section6.gammaBase_eq_of_components (closure_vfPointsOf_real hc S) rfl⟩
    γ := finiteValue x hx0
    hγ := (gamma_real_codes_iff hc A _).mpr
      (finiteValue_named x hx0
        (show A.Definable LRV {z : Fin 1 → M | z 0 = x.val} from
          (Set.DefinableFun.proj LRV).ofPred_eq
            (LRV.definableFun_const _ (⟨hxMem, x.property⟩ : x.val ∈ A))))
    hγ1 := hxGt }

end ToFourierSetting

/-- **Lemma 5.10.** -/
theorem lemma510 {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) : Lemma510 (M := M) := by
  intro S n m π hπS hπ0 hπMax Q hQ0 hQCoeffs
  let Sf : Setting M := toFourierSetting hc S
  have hπLt : Valued.v π < 1 := (FourierSection3.Bdd.mem_mmSet_iff_v π).mp hπMax
  obtain ⟨e₀, heDef, heProp⟩ :=
    FourierSection5.SpecHK.specHK_lemma810 Sf n m π hπS hπ0 hπLt Q hQ0 hQCoeffs
  let V : Set (Fin n → VF M) :=
    {a | ∏ j, MvPolynomial.eval a (inZ (Q j)).leadingCoeff ≠ 0}
  let e : (Fin n → VF M) → VF M := fun a =>
    if ha : a ∈ V then (e₀ ⟨a, ha⟩).val else 1
  refine ⟨e, ?_, ?_⟩
  · suffices hEq :
        (Set.range fun a : V => Fin.snoc (α := fun _ => M) (vfTup a.1) (e a.1).val) =
          (Set.range fun a : V => Fin.snoc (α := fun _ => M) (vfTup a.1) (e₀ a).val.val) by
      change (S.base : Set M).Definable LRV
        (Set.range fun a : V => Fin.snoc (α := fun _ => M) (vfTup a.1) (e a.1).val)
      rw [hEq]
      exact heDef
    refine congrArg Set.range (funext fun a => ?_)
    have ha : e a.1 = (e₀ a).val := dite_eq_left a.2
    rw [ha]
  · intro a ha
    have hea : e a = (e₀ ⟨a, ha⟩).val := dite_eq_left ha
    obtain ⟨hBsub, hShift⟩ := heProp ⟨a, ha⟩
    have hBall : ball a (e a) = vfBall a (finiteValue (e₀ ⟨a, ha⟩).val (e₀ ⟨a, ha⟩).property) := by
      rw [hea]
      rfl
    refine ⟨hea ▸ (e₀ ⟨a, ha⟩).property, ?_, ?_⟩
    · intro u hu
      exact hBsub (hBall ▸ hu)
    · intro z₀
      obtain ⟨i, hi0, hiD, hiProp⟩ := hShift z₀
      have hiD' : i ≤ ((∑ j, (inZ (Q j)).natDegree : ℕ) : ℤ) := hiD
      refine ⟨i.toNat, by omega, ?_⟩
      intro u hu j
      have hcast : ((i.toNat : VF M)) = (i : VF M) := by
        rw [← Int.cast_natCast (R := VF M), Int.toNat_of_nonneg hi0]
      simpa only [hcast] using hiProp u (hBall ▸ hu) j

end SpecializingHK.PaperII.Section5
