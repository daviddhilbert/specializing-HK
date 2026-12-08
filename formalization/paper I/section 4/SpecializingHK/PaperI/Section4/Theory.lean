import SpecializingHK.PaperI.Section4.Syntax
import ACVFModelExistence
import Section6.ConcreteHenselian
import Section6.NativeHenselian

/-!
# Paper I, §4.1: the theories `HEN`, `HEN₀` and the pointed `ACVF`

* `HEN` is the `L_RV(ϖ)`-theory of henselian valued fields with `ϖ ∈ 𝔪 \ 0`: ACVF-QE's
  `HenselianTheory.hen` (valued-field axioms and the simple-root form of Hensel's lemma on the
  valuation ring), with the canonical normalization `HenselianTheory.canonicalNative` of the
  off-sort values of the tagged encoding, and Section 2's `pointAxiom`.
* `chi p` (`χ_p`) says that the residue characteristic is not `p` (`Axioms.residueCharZero p`).
* `HEN₀ = HEN ∪ {χ_p | p prime}`: the henselian valued fields of residue characteristic zero with
  `ϖ ∈ 𝔪 \ 0`.
* `ACVFpt` is `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` of Lemma 4.1, where (as everywhere in the paper) `ACVF` is the
  theory of algebraically closed valued fields of equicharacteristic zero (`Axioms.ACVF00`), with
  the canonical normalization.

Every `L ∈ 𝔏` satisfies `HEN` and `χ_p` for every prime `p ≠ p_L` (`PointedLocalField.models_HEN`,
`PointedLocalField.models_chi`); hence every sentence of `HEN₀` holds in all `L` with `p_L` large.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2
open ACVFQE.Models
open SpecialTransformations.Milestone0.Transfer (realize_tVFZero)

/-- The inclusion `L_RV → L_RV(ϖ)`. -/
abbrev incl : LRV →ᴸ LRVpt := LRV.lhomWithConstants Unit

/-- `HEN`: henselian valued fields (with the canonical tagged normalization) and `ϖ ∈ 𝔪 \ 0`. -/
def HEN : LRVpt.Theory :=
  incl.onTheory (HenselianTheory.hen ∪ HenselianTheory.canonicalNative) ∪ {pointAxiom}

/-- `χ_p`: the residue characteristic is not `p`. -/
def chi (p : ℕ) : LRVpt.Sentence :=
  incl.onSentence (Axioms.residueCharZero p)

/-- `HEN₀ = HEN ∪ {χ_p | p prime}`. -/
def HEN0 : LRVpt.Theory :=
  HEN ∪ {σ | ∃ p : ℕ, p.Prime ∧ σ = chi p}

/-- `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` (Lemma 4.1), with `ACVF = ACVF(0,0)` and the canonical normalization. -/
def ACVFpt : LRVpt.Theory :=
  incl.onTheory (Axioms.ACVF00 ∪ HenselianTheory.canonicalNative) ∪ {pointAxiom}

/-! ## Models -/

section Abstract

variable {K : Type} [LRV.Structure K]

private theorem modelsTheory_HEN_iff (ϖ : K) :
    ModelsTheory ϖ HEN ↔ K ⊨ HenselianTheory.hen ∧
      K ⊨ HenselianTheory.canonicalNative ∧ Models ϖ pointAxiom := by
  simp only [ModelsTheory, Models, HEN, Theory.model_union_iff, LHom.onTheory_model,
    Theory.model_singleton_iff, and_assoc]
  rfl

private theorem models_chi_iff (ϖ : K) (p : ℕ) :
    Models ϖ (chi p) ↔ K ⊨ Axioms.residueCharZero p :=
  LHom.realize_onSentence (M := Pointed K ϖ) incl _

private theorem realize_charZeroVF_of_residueCharZero
    (hVF : K ⊨ HenselianTheory.valuedField)
    (hres : ∀ p : ℕ, p.Prime → K ⊨ Axioms.residueCharZero p) (k : ℕ) :
    K ⊨ Axioms.charZeroVF k := by
  have : K ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField := hVF
  obtain ⟨Γ, hΓ, v, hv⟩ :=
    SpecialTransformations.Section6.NativeValuation.exists_valuation_predV (M := K)
  let := hΓ
  let F := SpecialTransformations.Section6.NativeValuation.fieldInterpretation v hv
  have : CharZero (SpecialTransformations.Section6.NativeField.VF K) :=
    (CharZero.charZero_iff_forall_prime_ne_zero _).mpr (fun p hp hzero => by
      have h := hres p hp
      change ¬ (SpecialTransformations.Section6.HenselianTheory.inMaximalIdeal
        (tVFNumeral p : Tm 0)).Realize default default at h
      rw [SpecialTransformations.Section6.HenselianTheory.realize_inMaximalIdeal F _ _ _
        (SpecialTransformations.Section6.HenselianTheory.realize_numeral F _ p)] at h
      exact h (by rw [hzero, map_zero]; exact zero_lt_one))
  change ¬ (pEq (tVFNumeral (k + 1)) tVFZero : Bf 0).Realize default default
  rw [pEq, BoundedFormula.realize_bdEqual,
    SpecialTransformations.Section6.HenselianTheory.realize_numeral F, realize_tVFZero,
    ← F.zero, F.injective.eq_iff]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)

/-- `K` with `ϖ` named is a model of `HEN₀` iff its `L_RV`-reduct is a model of ACVF-QE's
`canonicalHen00` (which also lists the sentences `k ≠ 0` in `VF`; they follow from the `χ_p`) and
`ϖ ∈ 𝔪 \ 0`. -/
theorem modelsTheory_HEN0_iff (ϖ : K) :
    ModelsTheory ϖ HEN0 ↔ K ⊨ HenselianTheory.canonicalHen00 ∧ Models ϖ pointAxiom := by
  have hchi :
      ModelsTheory ϖ {σ | ∃ p : ℕ, p.Prime ∧ σ = chi p} ↔
        ∀ p : ℕ, p.Prime → K ⊨ Axioms.residueCharZero p := by
    constructor
    · intro h p hp
      exact (models_chi_iff ϖ p).mp (h.realize_of_mem _ ⟨p, hp, rfl⟩)
    · refine fun h => ⟨?_⟩
      rintro σ ⟨p, hp, rfl⟩
      exact (models_chi_iff ϖ p).mpr (h p hp)
  change (Pointed K ϖ ⊨ HEN ∪ _) ↔ _
  rw [Theory.model_union_iff]
  change (ModelsTheory ϖ HEN ∧ ModelsTheory ϖ _) ↔ _
  rw [modelsTheory_HEN_iff, hchi]
  constructor
  · rintro ⟨⟨hhen, hnative, hpoint⟩, hres⟩
    have hVF : K ⊨ HenselianTheory.valuedField := hhen.mono Set.subset_union_left
    refine ⟨?_, hpoint⟩
    refine Theory.Model.union (T := HenselianTheory.hen00) ?_ hnative
    refine (hhen.union ⟨?_⟩).union ⟨?_⟩
    · rintro σ ⟨k, rfl⟩
      exact realize_charZeroVF_of_residueCharZero hVF hres k
    · rintro σ ⟨p, hp, rfl⟩
      exact hres p hp
  · rintro ⟨h, hpoint⟩
    obtain ⟨h00, hnative⟩ := Theory.model_union_iff.mp h
    refine ⟨⟨h00.mono (fun _ hσ => Or.inl (Or.inl hσ)), hnative, hpoint⟩, ?_⟩
    exact fun p hp => h00.realize_of_mem _ (Or.inr ⟨p, hp, rfl⟩)

/-- `K` with `ϖ` named is a model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` iff its `L_RV`-reduct is a model of
`ACVF(0,0)` with the canonical normalization and `ϖ ∈ 𝔪 \ 0`. -/
theorem modelsTheory_ACVFpt_iff (ϖ : K) :
    ModelsTheory ϖ ACVFpt ↔
      K ⊨ Axioms.ACVF00 ∧ K ⊨ HenselianTheory.canonicalNative ∧ Models ϖ pointAxiom := by
  simp only [ModelsTheory, Models, ACVFpt, Theory.model_union_iff, LHom.onTheory_model,
    Theory.model_singleton_iff, and_assoc]
  rfl

end Abstract

namespace PointedLocalField

open scoped ValuativeRel

variable (L : PointedLocalField)

private theorem valuationRing_henselian :
    HenselianLocalRing (vL L.carrier).valuationSubring := by
  let := IsTopologicalAddGroup.rightUniformSpace L.carrier
  have := isUniformAddGroup_of_addCommGroup (G := L.carrier)
  let R := (vL L.carrier).valuationSubring
  have : IsAdicComplete (IsLocalRing.maximalIdeal R) R :=
    inferInstanceAs (IsAdicComplete 𝓂[L.carrier] 𝒪[L.carrier])
  refine ⟨fun f hf a ha hu => ?_⟩
  exact HenselianRing.is_henselian f hf a ha
    (hu.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)))

/-- Every `L ∈ 𝔏` is a model of `HEN`. -/
theorem models_HEN : ModelsTheory L.pt HEN := by
  refine (modelsTheory_HEN_iff L.pt).mpr ⟨?_,
    ConcreteValued.model_canonicalNative (vL L.carrier),
    (pointAxiom_iff L.carrier L.point).mpr L.isPoint⟩
  refine Theory.Model.union (ConcreteValued.model_valuedField (vL L.carrier)
    ⟨L.point, L.isPoint⟩) ⟨?_⟩
  rintro σ ⟨n, rfl⟩
  have := valuationRing_henselian L
  exact (SpecialTransformations.Section6.HenselianTheory.henselScheme_realize
    (SpecialTransformations.Section6.ConcreteValued.fieldInterpretation (vL L.carrier)) n).mpr
    (SpecialTransformations.Section6.HenselianTheory.simpleRootLiftAt (vL L.carrier) n)

/-- `L ⊨ χ_p` for every prime `p ≠ p_L`. -/
theorem models_chi {p : ℕ} (hp : p.Prime) (hpL : p ≠ L.p) : L.Models (chi p) := by
  apply (models_chi_iff L.pt p).mpr
  apply ConcreteValued.residueCharZero_realize_of
  intro h
  let v := vL L.carrier
  let z : v.valuationSubring := p
  have hz : (z : L.carrier) = p := map_natCast v.valuationSubring.subtype p
  have hzero : (p : 𝓀[L.carrier]) = 0 := by
    have hz0 := (IsLocalRing.residue_eq_zero_iff z).mpr
      ((Valuation.mem_maximalIdeal_iff L.carrier v).mpr (hz.symm ▸ h))
    rwa [show z = (p : v.valuationSubring) from rfl, map_natCast] at hz0
  have hdvd : L.p ∣ p := (CharP.cast_eq_zero_iff 𝓀[L.carrier] L.p p).mp hzero
  exact hpL ((hp.dvd_iff_eq (p_prime L.carrier).ne_one).mp hdvd)

end PointedLocalField

/-- Every sentence of `HEN₀` holds in all `L ∈ 𝔏` with `p_L` large. -/
theorem eventually_models_of_mem_HEN0 {σ : LRVpt.Sentence} (hσ : σ ∈ HEN0) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → L.Models σ := by
  rcases hσ with hσ | ⟨p, hp, rfl⟩
  · exact ⟨0, fun L _ => (PointedLocalField.models_HEN L).realize_of_mem σ hσ⟩
  · exact ⟨p, fun L hL => PointedLocalField.models_chi L hp (ne_of_lt hL)⟩

/-- Every finite part of `HEN₀` holds in all `L ∈ 𝔏` with `p_L` large. -/
theorem eventually_models_of_finite {Δ : Set LRVpt.Sentence}
    (hΔ : Δ.Finite) (hΔ0 : Δ ⊆ HEN0) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ σ ∈ Δ, L.Models σ := by
  apply (eventually_largeP_iff _).mp
  exact hΔ.eventually_all.mpr fun σ hσ =>
    (eventually_largeP_iff _).mpr (eventually_models_of_mem_HEN0 (hΔ0 hσ))

end SpecializingHK.PaperI.Section4
