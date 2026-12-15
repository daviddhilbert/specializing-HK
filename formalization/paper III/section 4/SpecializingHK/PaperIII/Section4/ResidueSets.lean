import SpecializingHK.PaperIII.Section4.Comparison
import SpecializingHK.PaperIII.Section4.ResidueSetsAux
import Section4.ResidueComparison
import Section4.ResidueAlgebraicityForward
import Section7.ResidueCharacteristic

/-!
# Paper III, Section 4: residue sets (Lemma 4.1)

The residue field `𝕂` of the saturated model `M` (`ModelResidue M`) is identified with
`{r ∈ RV_∞ | vrv r ≥ 0 ...}` through `residueRV` (`0 ↦ ∞`, nonzero residues ↦ points of `RV` of
valuation `0`). A subset `Y ⊆ 𝕂^m` is **definable over a base `B`** if its image under
`residueRV` is a `B`-definable subset of `RV_∞^m`, that is, `Y = {x | residueRV ∘ x ∈ A}` for a
`B`-definable `A ⊆ RV_∞^m` (`ResDef`).

Let `k` be a field with an embedding `σ : k → 𝕂` onto the residue field of `B`
(`residueParameterField B`, the residues named in `B`; for `B = K = k((t))` this is `k`).

* **Lemma 4.1 (1)** (`lemma_4_1_1`): a set `Y ⊆ 𝕂^m` definable over `B` is defined in the field `𝕂` by
  a quantifier-free formula of the language of rings with parameters in `k`, and `Y = Z(𝕂)` for a
  unique constructible `Z ⊆ 𝔸^m_k` (`resClass Y` is its class in `K_0(Var_k)`).
* **Lemma 4.1 (2)** (`lemma_4_1_2`): a bijection between such sets that is definable over `B` does
  not change the class.

The stable embeddedness of the residue field and the induced structure (the literature input of the
paper, Hrushovski–Kazhdan Lemma 3.30, proof of 3.33, Corollary 2.9) are proved in
special-transformations (`ResiduePurity.normalizedResidueSet_definable_base`); quantifier
elimination for algebraically closed fields is `ProvedACFExtension.fullQE`. Lemma 4.1 (2) is proved
by rational graph pieces (`defClass_iso`), without the birationality of bijective morphisms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open Topology

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- `𝕂`, the residue field of `M`. -/
abbrev Res (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] : Type := ModelResidue M

instance : IsAlgClosed (Res M) := by
  letI : IsAlgClosed (SpecialTransformations.Milestone0.Transfer.VFType (M := M)) :=
    VFAlgClosed.isAlgClosed_vfType
  exact ValOneEC.Johnson.isAlgClosed_residueField Values.presentationValuation

/-- The residue field of a model of `ACVF(0,0)` has characteristic zero. -/
theorem res_charZero (h00 : M ⊨ Axioms.ACVF00) : CharZero (Res M) :=
  SpecialTransformations.Section7.residueField_charZero_of_model00 Values.presentationValuation Values.presentation_compatible h00

/-- `Y ⊆ 𝕂^m` is **definable over the base `B`**: its image under `residueRV` is a `B`-definable
subset of `RV_∞^m`. -/
def ResDef (B : Set M) {m : ℕ} (Y : Set (Fin m → Res M)) : Prop :=
  ∃ A : DefSet (rawRVSpace (M := M) m) B, Y = {x | (fun i => residueRV (x i)) ∈ A.carrier}

variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)

variable {k : Type} [Field k] [CharZero k] [Algebra k (Res M)]

private theorem bounded_formula_of_definable {L : Language} {T : Type} [L.Structure T]
    {S : Set T} {n : ℕ} {A : Set (Fin n → T)} (hA : S.Definable L A) :
    ∃ φ : L.BoundedFormula S n, ∀ x, φ.Realize Subtype.val x ↔ x ∈ A := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hA
  refine ⟨BoundedFormula.relabel id φ, ?_⟩
  intro x
  rw [BoundedFormula.realize_relabel]
  have hv : Sum.elim (Subtype.val : S → T) (x ∘ Fin.castAdd 0) ∘ id =
      Sum.elim (Subtype.val : S → T) x := by
    funext u
    cases u <;> rfl
  have hx : (x ∘ Fin.natAdd n : Fin 0 → T) = default := Subsingleton.elim _ _
  rw [hv, hx]
  change φ.Realize (Sum.elim Subtype.val x) ↔ x ∈ A
  exact (Iff.of_eq (congrArg (fun U => x ∈ U) hφ)).symm

include hc in
omit [CharZero k] in
/-- A residue set definable over `B` (whose residue parameter field is the image of `k`) is
`k`-definable in the pure field `𝕂 = Res M`. -/
theorem resDef_kdef (B : LRV.Substructure M)
    (hB : (residueParameterField B : Set (Res M)) = Set.range (algebraMap k (Res M)))
    {m : ℕ} {Y : Set (Fin m → Res M)} (hY : ResDef (B : Set M) Y) :
    KDef k Y := by
  obtain ⟨A, hYA⟩ := hY
  let s : Fin m → CanonicalRV.RVSort M := fun _ => 1
  have hs : ∀ i, (s i).val ∈ B := fun _ => by
    change (1 : CanonicalRV.RVSort M).val ∈ B
    rw [RVOperations.one_val]
    exact SubstructureRVGroup.rvOne_mem B
  have h10 : (1 : CanonicalRV.RVSort M) ≠ 0 := by
    intro h
    have h' : residueRV (1 : Res M) = residueRV (0 : Res M) := by
      rw [residueRV_one, residueRV_zero, h]
    exact one_ne_zero (residueRV_injective h')
  have hscale (x : Fin m → Res M) : residueScale s x = fun i => residueRV (x i) := by
    funext i
    change (1 : CanonicalRV.RVSort M) * residueRV (x i) = residueRV (x i)
    exact one_mul _
  have hnorm : normalizedResidueSet A s = Y := by
    rw [hYA]
    ext x
    simp only [normalizedResidueSet, Set.mem_ofPred_eq, hscale, residueZeroPattern, s, h10,
      false_implies, implies_true, and_true]
  have hdef := normalizedResidueSet_definable_base hc B A s hs
  rw [hnorm] at hdef
  change ((residueParameterField B : Subfield (Res M)) : Set (Res M)).Definable Language.ring Y at hdef
  simpa only [KDef, ← hB] using hdef

include hc h00 in
/-- **Lemma 4.1 (1).** Let `B` be a substructure whose residue parameter field is the image of `k`.
A set `Y ⊆ 𝕂^m` definable over `B` is defined in `𝕂` by a quantifier-free formula of the language of
rings with parameters in `k`, and `Y = Z(𝕂)` for a unique constructible `Z ⊆ 𝔸^m_k`. -/
theorem lemma_4_1_1 (B : LRV.Substructure M)
    (hB : (residueParameterField B : Set (Res M)) = Set.range (algebraMap k (Res M)))
    {m : ℕ} (Y : Set (Fin m → Res M)) (hY : ResDef (B : Set M) Y) :
    (∃ φ : Language.ring.BoundedFormula (Set.range (algebraMap k (Res M))) m, φ.IsQF ∧
      ∀ x : Fin m → Res M, φ.Realize Subtype.val x ↔ x ∈ Y) ∧
    ∃! Z : Set (Aff k m), IsConstructible Z ∧ ∀ x : Fin m → Res M, x ∈ Y ↔ tuplePoint (k := k) x ∈ Z := by
  have hdef : KDef k Y := resDef_kdef hc B hB hY
  constructor
  · obtain ⟨φ, hφ⟩ := bounded_formula_of_definable hdef
    obtain ⟨ψ, hqf, heq⟩ := ProvedACFExtension.fullQE (Set.range (algebraMap k (Res M))) m φ
    refine ⟨ψ, hqf, fun x => ?_⟩
    exact (heq (Res M) inferInstance Subtype.val x).symm.trans (hφ x)
  · obtain ⟨Z, hZc, hZpt⟩ := kdef_constructible (k := k) Y hdef
    refine ⟨Z, ⟨hZc, hZpt⟩, fun Z' ⟨hZ'c, hZ'pt⟩ => ?_⟩
    exact constructible_eq_of_tuplePoints (k := k) (𝕂 := Res M) Z' Z hZ'c hZc
      (fun x => (hZ'pt x).symm.trans (hZpt x))

/-- The constructible set `Z ⊆ 𝔸^m_k` of a residue set `Y` definable over `B` (Lemma 4.1 (1)). -/
def resSet (B : LRV.Substructure M)
    (hB : (residueParameterField B : Set (Res M)) = Set.range (algebraMap k (Res M)))
    {m : ℕ} (Y : Set (Fin m → Res M)) (hY : ResDef (B : Set M) Y) : ConsSet k :=
  ⟨m, Classical.choose (lemma_4_1_1 hc h00 B hB Y hY).2,
    (Classical.choose_spec (lemma_4_1_1 hc h00 B hB Y hY).2).1.1⟩

/-- **The class `[Y] ∈ K_0(Var_k)`** of a residue set definable over `B`: the class of `Z`. -/
def resClass (B : LRV.Substructure M)
    (hB : (residueParameterField B : Set (Res M)) = Set.range (algebraMap k (Res M)))
    {m : ℕ} (Y : Set (Fin m → Res M)) (hY : ResDef (B : Set M) Y) : K0Var (ConsSet.pt k) :=
  K0.consClass (resSet hc h00 B hB Y hY).toPt

include hc h00 in
/-- **Lemma 4.1 (2).** If `h : Y → Y'` is a bijection between residue sets definable over `B` whose
graph is definable over `B`, then `[Y] = [Y']`. -/
theorem lemma_4_1_2 (B : LRV.Substructure M)
    (hB : (residueParameterField B : Set (Res M)) = Set.range (algebraMap k (Res M)))
    {m m' : ℕ} (Y : Set (Fin m → Res M)) (hY : ResDef (B : Set M) Y)
    (Y' : Set (Fin m' → Res M)) (hY' : ResDef (B : Set M) Y')
    (h : Y ≃ Y') (hh : ResDef (B : Set M)
      {w : Fin (m + m') → Res M | ∃ y : Y, w = Fin.append y.1 (h y).1}) :
    resClass hc h00 B hB Y hY = resClass hc h00 B hB Y' hY' := by
  have : CharZero (Res M) := res_charZero h00
  have hYk : KDef k Y := resDef_kdef hc B hB hY
  have hY'k : KDef k Y' := resDef_kdef hc B hB hY'
  have hhk : KDef k {w : Fin (m + m') → Res M | ∃ y : Y, w = Fin.append y.1 (h y).1} :=
    resDef_kdef hc B hB hh
  have hZ := (Classical.choose_spec (lemma_4_1_1 hc h00 B hB Y hY).2).1.2
  have hZ' := (Classical.choose_spec (lemma_4_1_1 hc h00 B hB Y' hY').2).1.2
  calc
    resClass hc h00 B hB Y hY
      = defClass (ptDefOver (k := k) (𝕂 := Res M) Y hYk) :=
        (defClass_ptDefOver (k := k) (𝕂 := Res M) hYk _ _ hZ).symm
    _ = defClass (ptDefOver (k := k) (𝕂 := Res M) Y' hY'k) :=
        defClass_iso (ptDefOverIso (k := k) (𝕂 := Res M) hYk hY'k h hhk)
    _ = resClass hc h00 B hB Y' hY' :=
        defClass_ptDefOver (k := k) (𝕂 := Res M) hY'k _ _ hZ'

end SpecializingHK.PaperIII.Section4
