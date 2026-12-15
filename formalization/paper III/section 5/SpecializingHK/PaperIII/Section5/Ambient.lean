import SpecializingHK.PaperIII.Section5.Basic
import Batteries.Tactic.OpenPrivate

/-!
# Paper III, Section 5: a saturated ambient model for a model of `HEN₀`

Every model `𝕄` of `HEN₀` embeds, as a henselian substructure, into a canonical model `V` of
`ACVF(0,0)` that is `κ`-saturated for a prescribed `κ` (paper I, Lemma I.4.1 (2) and the replacement
of `𝕌` after it: `exists_henselian_embedding`, then a saturated elementary extension,
`input_saturated_homogeneous_extension`). Saturation is stated in the form used by ACVF-QE's
embedding-extension theorem (`MarkerBridge.SatAt`: one-variable types over fewer than `κ`
parameters).
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4
open ACVFQE.Models

namespace SpecializingHK.PaperIII.Section5

/-- `κ`-saturation in the sense of the monster models (`IsSat`: types in finitely many variables)
implies `κ`-saturation in the sense of `MarkerBridge.SatAt` (types in one variable). -/
theorem satAt_of_isSat {L : _root_.FirstOrder.Language.{0, 0}} {N : Type} [L.Structure N] {κ : Cardinal.{0}}
    (h : DiamondIntegral.Section5.MonsterModels.IsSat (L := L) N κ) : MarkerBridge.SatAt L N κ := by
  intro A g hA p hp
  let label : A ⊕ Unit → A ⊕ Fin 1 := Sum.elim Sum.inl (fun _ => Sum.inr 0)
  let toBounded (φ : L.Formula (A ⊕ Unit)) : L.BoundedFormula A 1 :=
    BoundedFormula.relabel label φ
  have realize_toBounded (φ : L.Formula (A ⊕ Unit)) (x : Fin 1 → N) :
      (toBounded φ).Realize g x ↔ φ.Realize (Sum.elim g (fun _ => x 0)) := by
    change (BoundedFormula.relabel label φ).Realize g x ↔ _
    rw [BoundedFormula.realize_relabel, Formula.Realize]
    have hfree :
        Sum.elim g (x ∘ Fin.castAdd 0) ∘ label = Sum.elim g (fun _ => x 0) := by
      funext a
      cases a <;> rfl
    rw [hfree, Subsingleton.elim (x ∘ (Fin.natAdd 1 : Fin 0 → Fin 1)) default]
  have hfin : DiamondIntegral.Section5.MonsterModels.FinSat g (toBounded '' p) := by
    intro l hl
    have hl' : {φ | φ ∈ l} ⊆ toBounded '' p := hl
    obtain ⟨q, hqp, hqfin, hlq⟩ :=
      (Set.exists_subset_image_finite_and (p := fun s => {φ | φ ∈ l} ⊆ s)).mp
        ⟨_, hl', l.finite_toSet, Set.Subset.rfl⟩
    obtain ⟨b, hb⟩ := hp q hqfin hqp
    refine ⟨fun _ => b, ?_⟩
    intro ψ hψ
    obtain ⟨φ, hφ, rfl⟩ := hlq hψ
    exact (realize_toBounded φ (fun _ => b)).mpr (hb φ hφ)
  obtain ⟨x, hx⟩ := h A g hA (toBounded '' p) hfin
  exact ⟨x 0, fun φ hφ => (realize_toBounded φ x).mp (hx _ ⟨φ, hφ, rfl⟩)⟩

section

open private isHenselian_range from SpecializingHK.PaperI.Section4.Models

/-- **Saturated ambient model.** Every model `(K, ϖ)` of `HEN₀` has an `L_RV`-embedding `j` into a
canonical model `V` of `ACVF(0,0)` (with the canonical normalization) that is `κ`-saturated, with
henselian image. -/
theorem exists_saturated_henselian_embedding {K : Type} [LRV.Structure K] (ϖ : K)
    (hK : ModelsTheory ϖ HEN0) (κ : Cardinal.{0}) :
    ∃ (V : Type) (_ : LRV.Structure V) (_ : V ⊨ Axioms.ACVF) (j : K ↪[LRV] V),
      CanonicalStructure.IsCanonical (M := V) ∧ V ⊨ Axioms.ACVF00 ∧
      V ⊨ HenselianTheory.canonicalNative ∧ MarkerBridge.SatAt LRV V κ ∧
      SpecializingHK.PaperI.Section3.IsHenselian j.toHom.range := by
  obtain ⟨U, sU, hU, ϖU, hptU, f, _, _⟩ := exists_henselian_embedding ϖ hK
  have : Nonempty U := ⟨ϖU⟩
  let κ' : Cardinal := Order.succ (max Cardinal.aleph0 κ)
  have hreg : κ'.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hκ : κ ≤ κ' := (le_max_right _ _).trans (Order.le_succ _)
  obtain ⟨N, sN, g, hsat, _⟩ :=
    DiamondIntegral.Section5.MonsterModels.exists_saturated_homogeneous_extension (L := LRV)
      U κ' hreg
  obtain ⟨hU00, hUcan, _⟩ := (modelsTheory_ACVFpt_iff ϖU).mp hptU
  have hN00 := (g.theory_model_iff Axioms.ACVF00).mp hU00
  have hN := model_acvf_of_model00 hN00
  have hNcan := (g.theory_model_iff HenselianTheory.canonicalNative).mp hUcan
  let j := g.toEmbedding.comp f
  exact ⟨N, sN, hN, j, canonical_of_native hNcan, hN00, hNcan,
    ValuedFieldExtension.satAt_mono hκ (satAt_of_isSat hsat),
    isHenselian_range ((modelsTheory_HEN0_iff ϖ).mp hK).1 j⟩

end

end SpecializingHK.PaperIII.Section5
