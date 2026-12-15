import SpecializingHK.PaperII.Section5.Analysis
import SpecializingHK.PaperI.Section5.DiamondSpec
import SpecializingHK.PaperI.Section5.Objects
import FourierSection2.BoundedSetting
import FourierSection2.BoundedLibrary
import FourierSection2.BoundedGlobalLibrary
import FourierSection2.BoundedSupplementLibrary
import FourierSection2.BoundedLooseEndsLibrary
import FourierSection3.BoundedLooseEndsLibrary
import FourierSection4.BoundedClauseLibrary
import FourierSection3.BoundedLibrary
import FourierSection3.BoundedPaper
import FourierSection4.BoundedLibrary
import FourierSection4.BoundedPaper
import FourierSection5.BoundedLibrary
import FourierSection5.BoundedPaper

/-!
# Paper III, Section 3: the setting

Section 3 of paper III (`paper/motivic-fourier.tex`, "The coefficient rings of the Fourier
transform") works over the base `𝕊_ϖ = dcl(ϖ)` of paper I, inside a saturated, strongly
homogeneous model `M` of `ACVF(0,0)`, with the rings `K^⋄`, `KRC`, `KCC` and the functions of
Fourier-ACVF (release v1.1.1).

* A base is paper I's `PaperBase M`. The rings of Fourier-ACVF are formed over a set of real
  parameters `T ⊆ M` with the valuation `ModelValueGroup M` of the model: `KD T = K^⋄_T` and
  `KRC T = KRC_T` (Fourier-ACVF's `Bounded.KD`, `Bounded.KRCD`).
* `fourierSetting hc S` is the setting of Fourier-ACVF (`FourierSection2.Setting`) with the same real
  base as the paper-I base `S`: the functions, `KCC`, the Schwartz space and the distributions of
  Fourier-ACVF are formed over it.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section9
open DiamondIntegral.Section2 DiamondIntegral.Section6
open FourierSection2

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### The rings over a set of parameters -/

/-- `K^⋄_T = K μVF^⋄[*]_T`, the graded ring of the bounded integral over the real parameters `T`
(Fourier-ACVF's presentation, with the point of form `0` as unit). -/
abbrev KD (hc : CanonicalStructure.IsCanonical (M := M)) (T : Set M) : Type :=
  Bounded.KD hc (ModelValueGroup M) T

/-- `KRC_T`, the zeroth graded piece of `K^⋄_T[√u][√u⁻¹]`, in Fourier-ACVF's form `K^⋄_T ⧸ (u - 1)`
(the comparison with the literal degree-zero piece is `Section3.krcNormalization`). -/
abbrev KRC (hc : CanonicalStructure.IsCanonical (M := M)) (T : Set M) : Type :=
  Bounded.KRCD hc (ModelValueGroup M) T

/-! ### The setting of Fourier-ACVF over a paper-I base -/

section ToFourierSetting

/-- The `VF`-points of a paper-I base `S`. -/
def vfPointsOf (S : PaperBase M) : Set M :=
  {x | x ∈ (S.base : Set M) ∧ iVF x}

theorem closure_vfPointsOf_real (hc : CanonicalStructure.IsCanonical (M := M))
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

theorem exists_vf_value_gt_one (S : PaperBase M) :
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

/-- **The setting of Fourier-ACVF over a paper-I base**: a `Setting M` whose real base is `S.base`
(`fourierSetting_base`). -/
def fourierSetting (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) : Setting M :=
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

theorem fourierSetting_base (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) :
    ((fourierSetting hc S).C.base : Set M) = (S.base : Set M) := rfl

theorem fourierSetting_hc (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) :
    (fourierSetting hc S).hc = hc := rfl

end ToFourierSetting

end SpecializingHK.PaperIII.Section3
