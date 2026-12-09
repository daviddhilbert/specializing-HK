import SpecializingHK.PaperI.Section6.Syntax
import SpecializingHK.PaperI.Section6.Models

/-!
# Paper I, §6: the syntactic/semantic root bridge and the theories `ACVFptRoot`, `HEN_{0,E}`

`IsRootAt ϖ P y` (the quantifier-free formula `P(y) = 0`, `Section6/Syntax.lean`) and
`IsVFRoot P y` (`y ∈ VF` and `P(y) = 0` in the `VF` field, `Section6/Models.lean`) agree in every
model of the valued-field core, in particular in every model of `ACVF` and in every henselian base.

Substituting the new constant `ϑ` of `LRVptRoot = LRVpt[[Unit]]` into `rootFormula P (0 : Fin 1)`
yields the sentence `rootAxiom P : LRVptRoot.Sentence`, the theories
`ACVFptRoot P = ACVF ∪ {ϖ ∈ 𝔪 \ 0, P(ϑ) = 0}` and `HEN0E P = HEN₀ ∪ {P(ϑ) = 0}` (`HEN_{0,E}`),
theory-level completeness `(ACVFptRoot D.P).IsComplete` (Lemma 6.1 (1)), and the model
characterizations of `HEN0E P` and `ACVFptRoot P`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI.Section6

open SpecializingHK.PaperI.Section2
open SpecializingHK.PaperI.Section4
open SpecialTransformations.Section6

/-- In a model of the valued-field core, the root formula holds at `y` exactly when `y` is a root
of `P` in the `VF` sort. -/
theorem isRootAt_iff_isVFRoot {M : Type} [LRV.Structure M] [M ⊨ HenselianTheory.valuedField]
    (ϖ : M) (P : Polynomial ℤ) (y : M) : IsRootAt ϖ P y ↔ IsVFRoot P y := by
  rw [isRootAt_iff, holds_rootFormula_iff, isVFRoot_iff_native]
  rfl

/-! ## The root axiom and the theories `ACVFptRoot` and `HEN_{0,E}` -/

/-- The sentence `ϑ ∈ VF ∧ P(ϑ) = 0` in `L_RV(ϖ, ϑ) = LRVpt[[Unit]]`, obtained from
`rootFormula P (0 : Fin 1)` by substituting the new constant `ϑ` for the free variable. -/
def rootAxiom (P : Polynomial ℤ) : LRVptRoot.Sentence :=
  (inclRoot.onFormula (rootFormula P (0 : Fin 1))).subst (fun _ => (LRVpt.con ()).term)

private theorem onFormula_subst_isQF {α β : Type} {n : ℕ} {φ : LRVpt.BoundedFormula α n}
    (hφ : φ.IsQF) (f : α → LRVptRoot.Term β) :
    ((inclRoot.onBoundedFormula φ).subst f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ h₁ h₂ => exact h₁.imp h₂

/-- The root axiom `P(ϑ) = 0` is quantifier-free. -/
theorem rootAxiom_isQF (P : Polynomial ℤ) : (rootAxiom P).IsQF :=
  onFormula_subst_isQF (rootFormula_isQF P (0 : Fin 1)) _

/-- In any rooted structure `Rooted M ϖ y`, `rootAxiom P` holds iff the unary root formula
`IsRootAt ϖ P y` holds. -/
theorem realize_rootAxiom_iff {M : Type} [LRV.Structure M] (ϖ y : M) (P : Polynomial ℤ) :
    Rooted M ϖ y ⊨ rootAxiom P ↔ IsRootAt ϖ P y := by
  change ((inclRoot.onBoundedFormula (rootFormula P (0 : Fin 1))).subst
    (fun _ : Fin 1 => (LRVpt.con ()).term)).Realize (M := Rooted M ϖ y) default default ↔ _
  rw [BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
  have hv : (fun _ : Fin 1 => ((LRVpt.con ()).term : LRVptRoot.Term Empty).realize
      (M := Rooted M ϖ y) default) = ![Rooted.mk ϖ y y] := by
    funext i
    fin_cases i
    rfl
  rw [hv]
  rfl

/-- In a model of the valued-field core, `Rooted M ϖ y ⊨ rootAxiom P` iff `y` is a `VF` root of
`P`. -/
theorem realize_rootAxiom_iff_isVFRoot {M : Type} [LRV.Structure M]
    [M ⊨ HenselianTheory.valuedField] (ϖ y : M) (P : Polynomial ℤ) :
    Rooted M ϖ y ⊨ rootAxiom P ↔ IsVFRoot P y :=
  (realize_rootAxiom_iff ϖ y P).trans (isRootAt_iff_isVFRoot ϖ P y)

/-- In a pointed model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`, `Rooted M ϖ y ⊨ rootAxiom P` iff `y` is a `VF`
root of `P`. -/
theorem realize_rootAxiom_iff_isVFRoot_of_ACVFpt {M : Type} [LRV.Structure M] {ϖ y : M}
    (P : Polynomial ℤ) (hM : ModelsTheory ϖ ACVFpt) :
    Rooted M ϖ y ⊨ rootAxiom P ↔ IsVFRoot P y := by
  have := model_acvf_of_model00 ((modelsTheory_ACVFpt_iff ϖ).mp hM).1
  have := valuedField_of_acvf (M := M)
  exact realize_rootAxiom_iff_isVFRoot ϖ y P

/-- The `L_RV(ϖ, ϑ)`-theory `ACVF ∪ {ϖ ∈ 𝔪 \ 0, P(ϑ) = 0}` of Lemma 6.1 (1). -/
def ACVFptRoot (P : Polynomial ℤ) : LRVptRoot.Theory :=
  inclRoot.onTheory ACVFpt ∪ {rootAxiom P}

/-- The `L_RV(ϖ, ϑ)`-theory `HEN_{0,E} = HEN₀ ∪ {P(ϑ) = 0}` of §6. -/
def HEN0E (P : Polynomial ℤ) : LRVptRoot.Theory :=
  inclRoot.onTheory HEN0 ∪ {rootAxiom P}

/-- **Lemma 6.1 (1)**, theory-level completeness for any integer polynomial irreducible over `ℚ`:
`ACVF ∪ {ϖ ∈ 𝔪 \ 0, P(ϑ) = 0}` is a complete `L_RV(ϖ, ϑ)`-theory. -/
theorem acvfptRoot_isComplete_of_irreducible (P : Polynomial ℤ) (hP : Irreducible (polyQ P)) :
    (ACVFptRoot P).IsComplete :=
  isComplete_of_rootAxiom P hP (rootAxiom P) (realize_rootAxiom_iff_isVFRoot_of_ACVFpt P)

/-- **Lemma 6.1 (1)**, theory-level completeness: for a primitive polynomial `D`,
`ACVF ∪ {ϖ ∈ 𝔪 \ 0, D.P(ϑ) = 0}` (`ACVFptRoot D.P`) is complete. -/
theorem acvfptRoot_isComplete (D : PrimitivePolynomial) : (ACVFptRoot D.P).IsComplete :=
  acvfptRoot_isComplete_of_irreducible D.P D.irrQ

private theorem rooted_reduct_eq (M : Type) [s : LRVptRoot.Structure M] :
    letI : LRVpt.Structure M := inclRoot.reduct M
    let s₀ : LRV.Structure M := (inclRoot.comp incl).reduct M
    let ϖ : M := (LRV.con () : M)
    let y : M := (LRVpt.con () : M)
    @Language.sumStructure LRVpt (constantsOn Unit) (Rooted M ϖ y)
      (@Rooted.instLRVptStructure M ϖ y s₀) (Rooted.instConstantsStructure ϖ y) = s := by
  let : LRVpt.Structure M := inclRoot.reduct M
  apply Structure.ext
  · funext n f x
    rcases f with (f | f) | f
    · rfl
    · cases n with
      | zero =>
        cases f
        exact congrArg (@Structure.funMap LRVptRoot M s 0 (Sum.inl (LRV.con ())))
          (Subsingleton.elim default x)
      | succ n => exact isEmptyElim f
    · cases n with
      | zero =>
        cases f
        exact congrArg (@Structure.funMap LRVptRoot M s 0 (LRVpt.con ()))
          (Subsingleton.elim default x)
      | succ n => exact isEmptyElim f
  · funext n r x
    rcases r with (r | r) | r
    · rfl
    · exact isEmptyElim r
    · exact isEmptyElim r

private theorem modelsTheory_rooted_reduct_iff {M : Type} [s : LRVptRoot.Structure M]
    (T : LRVptRoot.Theory) :
    letI : LRVpt.Structure M := inclRoot.reduct M
    let s₀ : LRV.Structure M := (inclRoot.comp incl).reduct M
    let ϖ : M := (LRV.con () : M)
    let y : M := (LRVpt.con () : M)
    @Theory.Model LRVptRoot (Rooted M ϖ y)
      (@Language.sumStructure LRVpt (constantsOn Unit) (Rooted M ϖ y)
        (@Rooted.instLRVptStructure M ϖ y s₀) (Rooted.instConstantsStructure ϖ y)) T ↔
      M ⊨ T :=
  Iff.of_eq (congrArg (fun str => @Theory.Model LRVptRoot M str T) (rooted_reduct_eq M))

/-- A rooted structure `Rooted M ϖ y` models `HEN_{0,E}` iff `(M, ϖ) ⊨ HEN₀` and `y` satisfies the
root formula `P(y) = 0`. -/
theorem models_HEN0E_rooted_iff_isRootAt {M : Type} [LRV.Structure M] (ϖ y : M)
    (P : Polynomial ℤ) :
    Rooted M ϖ y ⊨ HEN0E P ↔ ModelsTheory ϖ HEN0 ∧ IsRootAt ϖ P y := by
  rw [HEN0E, Theory.model_union_iff, LHom.onTheory_model, Theory.model_singleton_iff]
  exact and_congr_right fun _ => realize_rootAxiom_iff ϖ y P

/-- A rooted structure `Rooted M ϖ y` models `HEN_{0,E}` iff `(M, ϖ) ⊨ HEN₀` and `y` is a `VF`
root of `P`. -/
theorem models_HEN0E_rooted_iff {M : Type} [LRV.Structure M] (ϖ y : M) (P : Polynomial ℤ) :
    Rooted M ϖ y ⊨ HEN0E P ↔ ModelsTheory ϖ HEN0 ∧ IsVFRoot P y := by
  rw [models_HEN0E_rooted_iff_isRootAt]
  refine and_congr_right fun hM => ?_
  have := SpecialTransformations.Section6.NativeValuation.valuedField_of_hen00
    (Theory.model_union_iff.mp ((modelsTheory_HEN0_iff ϖ).mp hM).1).1
  exact isRootAt_iff_isVFRoot ϖ P y

/-- An `L_RV(ϖ, ϑ)`-structure `M` models `HEN_{0,E}` iff its `L_RV(ϖ)`-reduct models `HEN₀` and
the interpretation of the constant `ϑ` is a `VF` root of `P`. -/
theorem models_HEN0E_iff {M : Type} [LRVptRoot.Structure M] (P : Polynomial ℤ) :
    letI : LRVpt.Structure M := inclRoot.reduct M
    letI : LRV.Structure M := (inclRoot.comp incl).reduct M
    M ⊨ HEN0E P ↔ ModelsTheory (LRV.con () : M) HEN0 ∧ IsVFRoot P (LRVpt.con () : M) := by
  let : LRVpt.Structure M := inclRoot.reduct M
  let : LRV.Structure M := (inclRoot.comp incl).reduct M
  exact (modelsTheory_rooted_reduct_iff (M := M) (HEN0E P)).symm.trans
    (models_HEN0E_rooted_iff (LRV.con () : M) (LRVpt.con () : M) P)

/-- A rooted structure `Rooted M ϖ y` models `ACVFptRoot P` iff `(M, ϖ) ⊨ ACVFpt` and `y` is a
`VF` root of `P`. -/
theorem models_ACVFptRoot_rooted_iff {M : Type} [LRV.Structure M] (ϖ y : M) (P : Polynomial ℤ) :
    Rooted M ϖ y ⊨ ACVFptRoot P ↔ ModelsTheory ϖ ACVFpt ∧ IsVFRoot P y := by
  rw [ACVFptRoot, Theory.model_union_iff, LHom.onTheory_model, Theory.model_singleton_iff]
  exact and_congr_right fun hM => realize_rootAxiom_iff_isVFRoot_of_ACVFpt P hM

/-- An `L_RV(ϖ, ϑ)`-structure `M` models `ACVFptRoot P` iff its `L_RV(ϖ)`-reduct models `ACVFpt`
and the interpretation of the constant `ϑ` is a `VF` root of `P`. -/
theorem models_ACVFptRoot_iff {M : Type} [LRVptRoot.Structure M] (P : Polynomial ℤ) :
    letI : LRVpt.Structure M := inclRoot.reduct M
    letI : LRV.Structure M := (inclRoot.comp incl).reduct M
    M ⊨ ACVFptRoot P ↔ ModelsTheory (LRV.con () : M) ACVFpt ∧ IsVFRoot P (LRVpt.con () : M) := by
  let : LRVpt.Structure M := inclRoot.reduct M
  let : LRV.Structure M := (inclRoot.comp incl).reduct M
  exact (modelsTheory_rooted_reduct_iff (M := M) (ACVFptRoot P)).symm.trans
    (models_ACVFptRoot_rooted_iff (LRV.con () : M) (LRVpt.con () : M) P)

/-- **Lemma 6.1 (1)**, second assertion at the `L_RV(ϖ, ϑ)`-theory level: every model `K ⊨ HEN0E P`
embeds as an `L_RV(ϖ, ϑ)`-structure into a model `Rooted U ϖU yU ⊨ ACVFptRoot P` whose underlying
`L_RV`-image is a henselian substructure. -/
theorem exists_henselian_embedding_HEN0E {K : Type} [s : LRVptRoot.Structure K] (P : Polynomial ℤ)
    (hK : K ⊨ HEN0E P) :
    ∃ (U : Type) (_ : LRV.Structure U) (_ : U ⊨ Axioms.ACVF) (ϖU yU : U),
      Rooted U ϖU yU ⊨ ACVFptRoot P ∧
      ∃ e : K ↪[LRVptRoot] Rooted U ϖU yU,
        letI : LRV.Structure K := (inclRoot.comp incl).reduct K
        ∃ e₀ : K ↪[LRV] U, (∀ x : K, (e x : U) = e₀ x) ∧ Section3.IsHenselian e₀.toHom.range := by
  let : LRVpt.Structure K := inclRoot.reduct K
  let : LRV.Structure K := (inclRoot.comp incl).reduct K
  obtain ⟨hHEN, hroot⟩ := (models_HEN0E_iff (M := K) P).mp hK
  obtain ⟨U, sU, hU, ϖU, hptU, e₀, heϖ, hey, hhens⟩ :=
    exists_henselian_embedding_root (LRV.con () : K) (LRVpt.con () : K) P hHEN hroot
  let : LRV.Structure U := sU
  let e : K ↪[LRVptRoot] Rooted U ϖU (e₀ (LRVpt.con () : K)) :=
    { toFun := fun x => Rooted.mk ϖU (e₀ (LRVpt.con () : K)) (e₀ x)
      inj' := e₀.inj'
      map_fun' := by
        intro n f x
        rcases f with (f | f) | f
        · exact e₀.map_fun f x
        · cases n with
          | zero =>
            cases f
            have hϖx : @Structure.funMap LRVptRoot K s 0 (Sum.inl (LRV.con ())) x =
                (LRV.con () : K) :=
              congrArg (@Structure.funMap LRVptRoot K s 0 (Sum.inl (LRV.con ())))
                (Subsingleton.elim x default)
            change e₀ (@Structure.funMap LRVptRoot K s 0 (Sum.inl (LRV.con ())) x) = ϖU
            rw [hϖx]
            exact heϖ
          | succ n => exact isEmptyElim f
        · cases n with
          | zero =>
            cases f
            have hyx : @Structure.funMap LRVptRoot K s 0 (LRVpt.con ()) x =
                (LRVpt.con () : K) :=
              congrArg (@Structure.funMap LRVptRoot K s 0 (LRVpt.con ()))
                (Subsingleton.elim x default)
            change e₀ (@Structure.funMap LRVptRoot K s 0 (LRVpt.con ()) x) =
              e₀ (LRVpt.con () : K)
            rw [hyx]
          | succ n => exact isEmptyElim f
      map_rel' := by
        intro n r x
        rcases r with (r | r) | r
        · exact e₀.map_rel r x
        · exact isEmptyElim r
        · exact isEmptyElim r }
  exact ⟨U, sU, hU, ϖU, e₀ (LRVpt.con () : K),
    (models_ACVFptRoot_rooted_iff ϖU (e₀ (LRVpt.con () : K)) P).mpr ⟨hptU, hey⟩,
    e, e₀, fun _ => rfl, hhens⟩

end SpecializingHK.PaperI.Section6
