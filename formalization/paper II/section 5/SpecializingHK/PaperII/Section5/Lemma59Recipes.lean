import SpecializingHK.PaperII.Section5.Statements
import SpecializingHK.PaperI.Section2.Resolutions
import «section 6».DefinableParameterDescent
import «section 6».MixedSetParameterTemplates
import «section 6».ParameterRelationComposition
import «section 6».RVGeometryParameterLoci

/-!
# Paper II, Lemma 5.9: Uniform Resolution Recipes over `𝕊`

Parameter-free recipes (`StepRecipe`, `ChainRecipe`) over a base parameter set `S_base : Set M`
describing finite sequences of regularizations and centripetal transformations depending on a
parameter tuple `a : Fin l → M`, together with:
* definability over `S_base` of the recipe's validity locus, transition graph, final stage, and
  resolved label set;
* **instantiation** of a valid recipe at `a` into a `PaperI.Section2.Resolution`;
* **promotion** of any `PaperI.Section2.Resolution` over `dclWith S_base a` to a recipe valid at `a`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.DefinableGeometry.Space.ofEmbedding
  SpecialTransformations.Section4.realSpace
  SpecialTransformations.Section4.rawMixedSpace
  SpecialTransformations.Section4.rawVFSpace
  SpecialTransformations.Section4.rawRVSpace
  SpecialTransformations.Milestone0.sortEval

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section8 (vfRawUniverse vfRawUniverse_definable
  normalize_eq_of_isCanonical)
open SpecialTransformations.Section9 (rawSpecialSet)
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 (MixedSetParameterTemplate exists_promoted_mixed_set_template
  extendDefSetBase definable_finite_index_parameter_descent parameterRelationComp
  parameterRelationComp_definable rv_scalarCode_definable)

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI.Section2

namespace Lemma59Recipes

/-- Raw parameter-indexed family of subsets of `VF^k × RV_∞^r`. -/
abbrev RawStage (M : Type) (l k r : ℕ) := Set (Fin l ⊕ (Fin k ⊕ Fin r) → M)

/-- Raw parameter-indexed family of transition graphs `(VF^k × RV_∞^{r₁}) → (VF^k × RV_∞^{r₂})`. -/
abbrev RawTrans (M : Type) (l k r₁ r₂ : ℕ) :=
  Set (Fin l ⊕ ((Fin k ⊕ Fin r₁) ⊕ (Fin k ⊕ Fin r₂)) → M)

section DefinabilityHelpers

variable {M : Type} [sM : LRV.Structure M] [M ⊨ Axioms.ACVF]

omit [M ⊨ Axioms.ACVF] in
private theorem definable_forall {α β : Type} [Finite β] {S_base : Set M}
    {P : (α → M) → (β → M) → Prop}
    (hP : S_base.Definable LRV {w : α ⊕ β → M | P (w ∘ Sum.inl) (w ∘ Sum.inr)}) :
    S_base.Definable LRV {z : α → M | ∀ x : β → M, P z x} := by
  convert hP.forall_of_finite using 1
  ext z
  simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr]

omit [M ⊨ Axioms.ACVF] in
private theorem definable_exists {α β : Type} [Finite β] {S_base : Set M}
    {P : (α → M) → (β → M) → Prop}
    (hP : S_base.Definable LRV {w : α ⊕ β → M | P (w ∘ Sum.inl) (w ∘ Sum.inr)}) :
    S_base.Definable LRV {z : α → M | ∃ x : β → M, P z x} := by
  convert hP.exists_of_finite using 1
  ext z
  simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr]

omit [M ⊨ Axioms.ACVF] in
private theorem definable_imp {α : Type} {S_base : Set M} {P Q : (α → M) → Prop}
    (hP : S_base.Definable LRV {z : α → M | P z})
    (hQ : S_base.Definable LRV {z : α → M | Q z}) :
    S_base.Definable LRV {z : α → M | P z → Q z} := by
  convert hP.compl.union hQ using 1
  ext z
  exact imp_iff_not_or

omit [M ⊨ Axioms.ACVF] in
private theorem definable_and {α : Type} {S_base : Set M} {P Q : (α → M) → Prop}
    (hP : S_base.Definable LRV {z : α → M | P z})
    (hQ : S_base.Definable LRV {z : α → M | Q z}) :
    S_base.Definable LRV {z : α → M | P z ∧ Q z} :=
  hP.inter hQ

omit [M ⊨ Axioms.ACVF] in
private theorem definable_or {α : Type} {S_base : Set M} {P Q : (α → M) → Prop}
    (hP : S_base.Definable LRV {z : α → M | P z})
    (hQ : S_base.Definable LRV {z : α → M | Q z}) :
    S_base.Definable LRV {z : α → M | P z ∨ Q z} :=
  hP.union hQ

omit [M ⊨ Axioms.ACVF] in
private theorem definable_not {α : Type} {S_base : Set M} {P : (α → M) → Prop}
    (hP : S_base.Definable LRV {z : α → M | P z}) :
    S_base.Definable LRV {z : α → M | ¬ P z} :=
  hP.compl

omit [M ⊨ Axioms.ACVF] in
private theorem definable_forall_index {α ι : Type} [Finite ι] {S_base : Set M}
    {P : ι → (α → M) → Prop}
    (hP : ∀ i : ι, S_base.Definable LRV {z : α → M | P i z}) :
    S_base.Definable LRV {z : α → M | ∀ i : ι, P i z} := by
  have h := Set.definable_iInter_of_finite hP
  have heq : (⋂ i : ι, {z : α → M | P i z}) = {z : α → M | ∀ i : ι, P i z} := by
    ext z
    exact Set.mem_iInter
  rwa [heq] at h

/-- Raw VF subtraction `x - y = iVFAdd x (iVFNeg y)` in the ambient `LRV.Structure M`. -/
def vfSubRaw (x y : M) : M := iVFAdd x (iVFNeg y)

private theorem vfSubRaw_eq (x y : VF M) : vfSubRaw x.val y.val = (x - y).val := rfl

omit [M ⊨ Axioms.ACVF] in
private theorem vfSubRaw_definableFun (S_base : Set M) {α : Type} (i₁ i₂ : α) :
    S_base.DefinableFun LRV (fun z : α → M => vfSubRaw (z i₁) (z i₂)) := by
  let t : LRV.Term α := Term.func Fn.vfAdd ![Term.var i₁, Term.func Fn.vfNeg (fun _ => Term.var i₂)]
  have ht : S_base.DefinableFun LRV (fun z : α → M => t.realize z) :=
    (t.definableFun_realize (M := M)).mono (Set.empty_subset S_base)
  have he : (fun z : α → M => t.realize z) = (fun z : α → M => vfSubRaw (z i₁) (z i₂)) := by
    funext z
    apply congrArg (Structure.funMap (L := LRV) Fn.vfAdd)
    funext idx
    fin_cases idx
    · rfl
    · apply congrArg (Structure.funMap (L := LRV) Fn.vfNeg)
      funext idx2
      fin_cases idx2
      rfl
  rwa [he] at ht

private def rawPointVF1Graph {k r : ℕ}
    (Rel : Section5.Point (M := M) k r → (Fin 1 → VF M) → Prop) :
    Set (((Fin k ⊕ Fin r) ⊕ Fin 1) → M) :=
  @DefinableGeometry.Space.relation LRV M (CanonicalStructure.normalize (M := M))
    (Section5.pointSpace (M := M) k r) (Section4.vfSpace (M := M) 1) Rel

private theorem pointVF1Relation_iff_raw (hc : CanonicalStructure.IsCanonical (M := M))
    {R : Set M} {k r : ℕ}
    {Rel : Section5.Point (M := M) k r → (Fin 1 → VF M) → Prop} :
    Section5.RelationDefinable (Section5.pointSpace (M := M) k r) (Section4.vfSpace (M := M) 1)
      R Rel ↔ R.Definable LRV (rawPointVF1Graph Rel) := by
  let H := rawPointVF1Graph Rel
  exact ⟨Eq.mp (congrArg (fun T : LRV.Structure M =>
      @Set.Definable M R LRV T ((Fin k ⊕ Fin r) ⊕ Fin 1) H)
      (normalize_eq_of_isCanonical hc)),
    Eq.mpr (congrArg (fun T : LRV.Structure M =>
      @Set.Definable M R LRV T ((Fin k ⊕ Fin r) ⊕ Fin 1) H)
      (normalize_eq_of_isCanonical hc))⟩

private theorem mem_rawPointVF1Graph_iff {k r : ℕ}
    (Rel : Section5.Point (M := M) k r → (Fin 1 → VF M) → Prop)
    (z : ((Fin k ⊕ Fin r) ⊕ Fin 1) → M) :
    z ∈ rawPointVF1Graph Rel ↔
      ∃ (p : Section5.Point (M := M) k r) (c : VF M),
        z ∘ Sum.inl = mixedValues p ∧ z ∘ Sum.inr = ![c.val] ∧ Rel p ![c] := by
  change (∃ hx : (∀ i : Fin k, iVF (z (.inl (.inl i)))) ∧ (∀ m : Fin r, iRV (z (.inl (.inr m)))),
    ∃ hy : ∀ o : Fin 1, iVF (z (.inr o)),
      Rel (fun i => ⟨z (.inl (.inl i)), hx.1 i⟩, fun m => ⟨z (.inl (.inr m)), hx.2 m⟩)
        (fun o => ⟨z (.inr o), hy o⟩)) ↔ _
  constructor
  · rintro ⟨hx, hy, hRel⟩
    let p : Section5.Point (M := M) k r :=
      (fun i => ⟨z (.inl (.inl i)), hx.1 i⟩, fun m => ⟨z (.inl (.inr m)), hx.2 m⟩)
    let w : Fin 1 → VF M := fun o => ⟨z (.inr o), hy o⟩
    have hzl : z ∘ Sum.inl = mixedValues p := by
      funext u
      cases u <;> rfl
    have hzr : z ∘ Sum.inr = ![(w 0).val] := by
      funext i
      fin_cases i
      rfl
    have hw : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    exact ⟨p, w 0, hzl, hzr, hw ▸ hRel⟩
  · rintro ⟨p, c, hzl, hzr, hRel⟩
    have hx : (∀ i : Fin k, iVF (z (.inl (.inl i)))) ∧ (∀ m : Fin r, iRV (z (.inl (.inr m)))) :=
      ⟨fun i => by
        rw [show z (.inl (.inl i)) = (p.1 i).val from congrFun hzl (.inl i)]
        exact (p.1 i).property,
       fun m => by
        rw [show z (.inl (.inr m)) = (p.2 m).val from congrFun hzl (.inr m)]
        exact (p.2 m).property⟩
    have hy : ∀ o : Fin 1, iVF (z (.inr o)) := by
      intro o
      change iVF ((z ∘ Sum.inr) o)
      rw [hzr]
      fin_cases o
      exact c.property
    have hdec_l :
        ((fun i => ⟨z (.inl (.inl i)), hx.1 i⟩, fun m => ⟨z (.inl (.inr m)), hx.2 m⟩) :
          Section5.Point (M := M) k r) = p := by
      refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun m => Subtype.ext ?_)
      · exact congrFun hzl (.inl i)
      · exact congrFun hzl (.inr m)
    have hdec_r : (fun o : Fin 1 => (⟨z (.inr o), hy o⟩ : VF M)) = ![c] := by
      funext i
      fin_cases i
      exact Subtype.ext (congrFun hzr 0)
    refine ⟨hx, hy, ?_⟩
    rwa [hdec_l, hdec_r]

private theorem mem_rawPointVF1Graph_at {k r : ℕ}
    (Rel : Section5.Point (M := M) k r → (Fin 1 → VF M) → Prop)
    (p : Section5.Point (M := M) k r) (c : VF M) :
    Sum.elim (mixedValues p) ![c.val] ∈ rawPointVF1Graph Rel ↔ Rel p ![c] := by
  rw [mem_rawPointVF1Graph_iff]
  constructor
  · rintro ⟨p', c', hzl, hzr, hRel⟩
    have hp : p' = p := mixedValues_injective hzl.symm
    have hc : c' = c := Subtype.ext (congrFun hzr 0).symm
    rwa [← hp, ← hc]
  · intro hRel
    exact ⟨p, c, rfl, rfl, hRel⟩

private theorem isRVPullback_iff_section5 {k r : ℕ}
    (D : Set (Section5.Point (M := M) k r)) :
    IsRVPullback D ↔ Section5.IsRVPullback D := by
  have hhull : rvHull D = Section5.hull D := by
    ext p
    simp only [rvHull, Set.mem_iUnion, Section5.hull, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, s, ⟨q, hq, hqD⟩, hp⟩
      refine ⟨q, hqD, (Section5.sameRV_iff q p).mpr ⟨?_, hq.2.trans hp.2.symm⟩⟩
      intro i
      exact congrFun (hq.1.trans hp.1.symm) i
    · rintro ⟨q, hq, hqp⟩
      obtain ⟨hv, hr⟩ := (Section5.sameRV_iff q p).mp hqp
      exact ⟨DiamondIntegral.Section2.tupleRV M q.1, q.2, ⟨q, ⟨rfl, rfl⟩, hq⟩,
        ⟨(funext hv).symm, hr.symm⟩⟩
  change (rvHull D = D) ↔ Section5.hull D = D
  rw [hhull]

end DefinabilityHelpers

section StageAndSteps

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Typed fibre of a raw stage `A` at parameter tuple `a : Fin l → M`. -/
def stageCarrier {l k r : ℕ} (A : RawStage M l k r) (a : Fin l → M) :
    Set (Section5.Point (M := M) k r) :=
  {p | Sum.elim a (mixedValues p) ∈ A}

/-- Turn an `S_base`-definable raw stage into a `Section5.DefSet R k r` at parameter `a` whenever
`S_base ∪ Set.range a ⊆ R`. -/
def stageDefSet (hc : CanonicalStructure.IsCanonical (M := M))
    {S_base R : Set M} {l k r : ℕ} {A : RawStage M l k r}
    (hA : S_base.Definable LRV A) (a : Fin l → M) (hR : S_base ∪ Set.range a ⊆ R) :
    Section5.DefSet R k r :=
  let T : MixedSetParameterTemplate (M := M) S_base l k r := ⟨A, hA⟩
  specialDomain hc (extendDefSetBase hR (T.fibre a))

@[simp] theorem stageDefSet_carrier (hc : CanonicalStructure.IsCanonical (M := M))
    {S_base R : Set M} {l k r : ℕ} {A : RawStage M l k r}
    (hA : S_base.Definable LRV A) (a : Fin l → M) (hR : S_base ∪ Set.range a ⊆ R) :
    Section5.carrier (stageDefSet hc hA a hR) = stageCarrier A a := rfl

/-- Promote any `Section5.DefSet (dclWith S_base a) k r` to an `S_base`-definable raw stage whose
fibre at `a` equals `Section5.carrier D`. -/
theorem promoteDefSet (hc : CanonicalStructure.IsCanonical (M := M))
    {S_base : Set M} {l k r : ℕ} (a : Fin l → M)
    (D : Section5.DefSet (dclWith S_base a) k r) :
    ∃ A : RawStage M l k r, S_base.Definable LRV A ∧ stageCarrier A a = Section5.carrier D := by
  let Draw := rawSpecialSet hc D
  have hdesc : (S_base ∪ Set.range a).Definable LRV
      ((rawMixedSpace (M := M) k r).preimage Draw.carrier) :=
    definable_finite_index_parameter_descent _ Draw.definable (fun _ ⟨_, hb⟩ => hb.raw_definable)
  obtain ⟨T, hTf, _⟩ := exists_promoted_mixed_set_template a ⟨Draw.carrier, hdesc⟩
  refine ⟨T.graph, T.definable, ?_⟩
  exact congrArg DefSet.carrier hTf

private abbrev Dom (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] (k r : ℕ) :
    Set (Fin k ⊕ Fin r → M) :=
  (rawMixedSpace (M := M) k r).domain

private theorem forall_dom_iff {k r : ℕ} {Φ : (Fin k ⊕ Fin r → M) → Prop} :
    (∀ x ∈ Dom M k r, Φ x) ↔ ∀ p : Section5.Point (M := M) k r, Φ (mixedValues p) := by
  constructor
  · intro h p
    exact h (mixedValues p) (mixedValues_mem_domain p)
  · intro h x hx
    let p := (rawMixedSpace (M := M) k r).decode ⟨x, hx⟩
    have hp : mixedValues p = x := mixedValues_decode ⟨x, hx⟩
    exact hp ▸ h p

private theorem exists_dom_iff {k r : ℕ} {Φ : (Fin k ⊕ Fin r → M) → Prop} :
    (∃ x, x ∈ Dom M k r ∧ Φ x) ↔ ∃ p : Section5.Point (M := M) k r, Φ (mixedValues p) := by
  constructor
  · rintro ⟨x, hx, hΦ⟩
    let p := (rawMixedSpace (M := M) k r).decode ⟨x, hx⟩
    have hp : mixedValues p = x := mixedValues_decode ⟨x, hx⟩
    exact ⟨p, hp ▸ hΦ⟩
  · rintro ⟨p, hΦ⟩
    exact ⟨mixedValues p, mixedValues_mem_domain p, hΦ⟩

omit [M ⊨ Axioms.ACVF] in
private theorem forall_vf1_iff {Ψ : (Fin 1 → M) → Prop} :
    (∀ w ∈ vfRawUniverse (M := M) 1, Ψ w) ↔ ∀ c : VF M, Ψ ![c.val] := by
  constructor
  · intro h c
    refine h ![c.val] ?_
    intro i
    fin_cases i
    exact c.property
  · intro h w hw
    let c : VF M := ⟨w 0, hw 0⟩
    have hc : ![c.val] = w := by funext i; fin_cases i; rfl
    exact hc ▸ h c

omit [M ⊨ Axioms.ACVF] in
private theorem exists_vf1_iff {Ψ : (Fin 1 → M) → Prop} :
    (∃ w, w ∈ vfRawUniverse (M := M) 1 ∧ Ψ w) ↔ ∃ c : VF M, Ψ ![c.val] := by
  constructor
  · rintro ⟨w, hw, hΨ⟩
    let c : VF M := ⟨w 0, hw 0⟩
    have hc : ![c.val] = w := by funext i; fin_cases i; rfl
    exact ⟨c, hc ▸ hΨ⟩
  · rintro ⟨c, hΨ⟩
    refine ⟨![c.val], ?_, hΨ⟩
    intro i
    fin_cases i
    exact c.property

/-- Identity transition graph on a raw stage `A`. -/
def idStepGraph {l k r : ℕ} (A : RawStage M l k r) : RawTrans M l k r r :=
  {z | (fun u => z (.inr (.inl u))) ∈ Dom M k r ∧
    Sum.elim (z ∘ Sum.inl) (fun u => z (.inr (.inl u))) ∈ A ∧
    ∀ u : Fin k ⊕ Fin r, z (.inr (.inr u)) = z (.inr (.inl u))}

theorem idStepGraph_definable {S_base : Set M} {l k r : ℕ} {A : RawStage M l k r}
    (hA : S_base.Definable LRV A) : S_base.Definable LRV (idStepGraph A) := by
  let Z := Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ (Fin k ⊕ Fin r))
  have hDom : S_base.Definable LRV {z : Z → M | (fun u => z (.inr (.inl u))) ∈ Dom M k r} :=
    ((rawMixedSpace (M := M) k r).definable_domain S_base).preimage_comp
      (fun u => (.inr (.inl u) : Z))
  have hMapA : S_base.DefinableMap LRV
      (fun z : Z → M => Sum.elim (z ∘ Sum.inl) (fun u => z (.inr (.inl u)))) := by
    rintro (i | u) <;> exact Set.DefinableFun.proj LRV
  have hEq : S_base.Definable LRV
      {z : Z → M | ∀ u : Fin k ⊕ Fin r, z (.inr (.inr u)) = z (.inr (.inl u))} :=
    definable_forall_index fun u =>
      (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inr u) : Z))).ofPred_eq
        (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inl u) : Z)))
  exact definable_and hDom (definable_and (hA.preimage_map hMapA) hEq)

theorem mem_idStepGraph_iff {l k r : ℕ} (A : RawStage M l k r) (a : Fin l → M)
    (p₀ q₀ : Section5.Point (M := M) k r) :
    Sum.elim a (Sum.elim (mixedValues p₀) (mixedValues q₀)) ∈ idStepGraph A ↔
      p₀ ∈ stageCarrier A a ∧ q₀ = p₀ := by
  constructor
  · rintro ⟨_, hpA, heq⟩
    have hm : mixedValues q₀ = mixedValues p₀ := funext heq
    exact ⟨hpA, mixedValues_injective hm⟩
  · rintro ⟨hpA, hqp⟩
    rw [hqp]
    exact ⟨mixedValues_mem_domain p₀, hpA, fun _ => rfl⟩

/-- Regularization transition graph `p ↦ canonical p` on a raw stage `A`. -/
def regStepGraph {l k r : ℕ} (A : RawStage M l k r) : RawTrans M l k r (k + r) :=
  {z | (fun u => z (.inr (.inl u))) ∈ Dom M k r ∧
    (fun v => z (.inr (.inr v))) ∈ Dom M k (k + r) ∧
    Sum.elim (z ∘ Sum.inl) (fun u => z (.inr (.inl u))) ∈ A ∧
    (∀ i : Fin k, z (.inr (.inr (.inl i))) = z (.inr (.inl (.inl i)))) ∧
    (∀ i : Fin k, z (.inr (.inr (.inr (Fin.castAdd r i)))) = iRv (z (.inr (.inl (.inl i))))) ∧
    (∀ m : Fin r, z (.inr (.inr (.inr (Fin.natAdd k m)))) = z (.inr (.inl (.inr m))))}

theorem regStepGraph_definable {S_base : Set M} {l k r : ℕ} {A : RawStage M l k r}
    (hA : S_base.Definable LRV A) : S_base.Definable LRV (regStepGraph A) := by
  let Z := Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ (Fin k ⊕ Fin (k + r)))
  have hDom1 : S_base.Definable LRV {z : Z → M | (fun u => z (.inr (.inl u))) ∈ Dom M k r} :=
    ((rawMixedSpace (M := M) k r).definable_domain S_base).preimage_comp
      (fun u => (.inr (.inl u) : Z))
  have hDom2 : S_base.Definable LRV
      {z : Z → M | (fun v => z (.inr (.inr v))) ∈ Dom M k (k + r)} :=
    ((rawMixedSpace (M := M) k (k + r)).definable_domain S_base).preimage_comp
      (fun v => (.inr (.inr v) : Z))
  have hMapA : S_base.DefinableMap LRV
      (fun z : Z → M => Sum.elim (z ∘ Sum.inl) (fun u => z (.inr (.inl u)))) := by
    rintro (i | u) <;> exact Set.DefinableFun.proj LRV
  have hVF : S_base.Definable LRV
      {z : Z → M | ∀ i : Fin k, z (.inr (.inr (.inl i))) = z (.inr (.inl (.inl i)))} :=
    definable_forall_index fun i =>
      (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inr (.inl i)) : Z))).ofPred_eq
        (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inl (.inl i)) : Z)))
  have hNew : S_base.Definable LRV {z : Z → M | ∀ i : Fin k,
      z (.inr (.inr (.inr (Fin.castAdd r i)))) = iRv (z (.inr (.inl (.inl i))))} :=
    definable_forall_index fun i =>
      (Set.DefinableFun.proj (L := LRV)
        (i := (.inr (.inr (.inr (Fin.castAdd r i))) : Z))).ofPred_eq
        (rv_scalarCode_definable
          (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inl (.inl i)) : Z))))
  have hOld : S_base.Definable LRV {z : Z → M | ∀ m : Fin r,
      z (.inr (.inr (.inr (Fin.natAdd k m)))) = z (.inr (.inl (.inr m)))} :=
    definable_forall_index fun m =>
      (Set.DefinableFun.proj (L := LRV)
        (i := (.inr (.inr (.inr (Fin.natAdd k m))) : Z))).ofPred_eq
        (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inl (.inr m)) : Z)))
  exact definable_and hDom1 (definable_and hDom2
    (definable_and (hA.preimage_map hMapA) (definable_and hVF (definable_and hNew hOld))))

theorem mem_regStepGraph_iff {l k r : ℕ} (A : RawStage M l k r) (a : Fin l → M)
    (p₀ : Section5.Point (M := M) k r) (q₀ : Section5.Point (M := M) k (k + r)) :
    Sum.elim a (Sum.elim (mixedValues p₀) (mixedValues q₀)) ∈ regStepGraph A ↔
      p₀ ∈ stageCarrier A a ∧ q₀ = Section5.canonical p₀ := by
  constructor
  · rintro ⟨_, _, hpA, hvf, hnew, hold⟩
    refine ⟨hpA, Prod.ext ?_ ?_⟩
    · exact funext fun i => Subtype.ext (hvf i)
    · funext idx
      refine Fin.addCases (fun i => ?_) (fun m => ?_) idx
      · rw [Section5.canonical_new]
        exact Subtype.ext (hnew i)
      · rw [Section5.canonical_old]
        exact Subtype.ext (hold m)
  · rintro ⟨hpA, hq⟩
    rw [hq]
    refine ⟨mixedValues_mem_domain p₀, mixedValues_mem_domain (Section5.canonical p₀), hpA,
      fun _ => rfl, fun i => ?_, fun m => ?_⟩
    · change ((Section5.canonical p₀).2 (Fin.castAdd r i)).val = iRv (p₀.1 i).val
      rw [Section5.canonical_new]
      rfl
    · change ((Section5.canonical p₀).2 (Fin.natAdd k m)).val = (p₀.2 m).val
      rw [Section5.canonical_old]

/-- Image raw stage of a raw transition graph `G`. -/
def imageStage {l k r₁ r₂ : ℕ} (G : RawTrans M l k r₁ r₂) : RawStage M l k r₂ :=
  {w | ∃ x : Fin k ⊕ Fin r₁ → M, Sum.elim (w ∘ Sum.inl) (Sum.elim x (w ∘ Sum.inr)) ∈ G}

omit [M ⊨ Axioms.ACVF] in
theorem imageStage_definable {S_base : Set M} {l k r₁ r₂ : ℕ} {G : RawTrans M l k r₁ r₂}
    (hG : S_base.Definable LRV G) : S_base.Definable LRV (imageStage G) := by
  apply definable_exists
  let W := (Fin l ⊕ (Fin k ⊕ Fin r₂)) ⊕ (Fin k ⊕ Fin r₁)
  have hMap : S_base.DefinableMap LRV (fun w : W → M =>
      Sum.elim (fun i => w (.inl (.inl i)))
        (Sum.elim (w ∘ Sum.inr) (fun v => w (.inl (.inr v))))) := by
    rintro (i | (u | v)) <;> exact Set.DefinableFun.proj LRV
  exact hG.preimage_map hMap

/-- Regularized image stage `canonical '' A`. -/
def regNextStage {l k r : ℕ} (A : RawStage M l k r) : RawStage M l k (k + r) :=
  imageStage (regStepGraph A)

theorem regNextStage_definable {S_base : Set M} {l k r : ℕ} {A : RawStage M l k r}
    (hA : S_base.Definable LRV A) : S_base.Definable LRV (regNextStage A) :=
  imageStage_definable (regStepGraph_definable hA)

theorem stageCarrier_regNextStage {l k r : ℕ} (A : RawStage M l k r) (a : Fin l → M) :
    stageCarrier (regNextStage A) a = Section5.canonical '' stageCarrier A a := by
  ext q₀
  change (∃ x, Sum.elim a (Sum.elim x (mixedValues q₀)) ∈ regStepGraph A) ↔ _
  constructor
  · rintro ⟨x, hx⟩
    have hxDom : x ∈ Dom M k r := hx.1
    let p₀ := (rawMixedSpace (M := M) k r).decode ⟨x, hxDom⟩
    have hp₀ : mixedValues p₀ = x := mixedValues_decode ⟨x, hxDom⟩
    rw [← hp₀] at hx
    obtain ⟨hpA, hq⟩ := (mem_regStepGraph_iff A a p₀ q₀).mp hx
    exact ⟨p₀, hpA, hq.symm⟩
  · rintro ⟨p₀, hpA, rfl⟩
    exact ⟨mixedValues p₀, (mem_regStepGraph_iff A a p₀ (Section5.canonical p₀)).mpr ⟨hpA, rfl⟩⟩

/-- Centripetal transition graph for `(j, L, C)` on a raw stage `A`. -/
def centStepGraph {l k r : ℕ} (j : Fin k) (L : RawStage M l k r)
    (C : Set (Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ Fin 1) → M)) (A : RawStage M l k r) :
    RawTrans M l k r r :=
  {z | (fun u => z (.inr (.inl u))) ∈ Dom M k r ∧
    (fun v => z (.inr (.inr v))) ∈ Dom M k r ∧
    Sum.elim (z ∘ Sum.inl) (fun u => z (.inr (.inl u))) ∈ A ∧
    ((Sum.elim (z ∘ Sum.inl) (fun u => z (.inr (.inl u))) ∈ L ∧
      ∃ w : Fin 1 → M, w ∈ vfRawUniverse (M := M) 1 ∧
        Sum.elim (z ∘ Sum.inl) (Sum.elim (fun u => z (.inr (.inl u))) w) ∈ C ∧
        (∀ i : Fin k, z (.inr (.inr (.inl i))) =
          if i = j then vfSubRaw (z (.inr (.inl (.inl j)))) (w 0)
          else z (.inr (.inl (.inl i)))) ∧
        (∀ m : Fin r, z (.inr (.inr (.inr m))) = z (.inr (.inl (.inr m))))) ∨
     (Sum.elim (z ∘ Sum.inl) (fun u => z (.inr (.inl u))) ∉ L ∧
      ∀ u : Fin k ⊕ Fin r, z (.inr (.inr u)) = z (.inr (.inl u))))}

theorem centStepGraph_definable
    {S_base : Set M} {l k r : ℕ} (j : Fin k)
    {L : RawStage M l k r} (hL : S_base.Definable LRV L)
    {C : Set (Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ Fin 1) → M)} (hC : S_base.Definable LRV C)
    {A : RawStage M l k r} (hA : S_base.Definable LRV A) :
    S_base.Definable LRV (centStepGraph j L C A) := by
  let Z := Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ (Fin k ⊕ Fin r))
  have hDom1 : S_base.Definable LRV {z : Z → M | (fun u => z (.inr (.inl u))) ∈ Dom M k r} :=
    ((rawMixedSpace (M := M) k r).definable_domain S_base).preimage_comp
      (fun u => (.inr (.inl u) : Z))
  have hDom2 : S_base.Definable LRV {z : Z → M | (fun v => z (.inr (.inr v))) ∈ Dom M k r} :=
    ((rawMixedSpace (M := M) k r).definable_domain S_base).preimage_comp
      (fun v => (.inr (.inr v) : Z))
  have hMapIn : S_base.DefinableMap LRV
      (fun z : Z → M => Sum.elim (z ∘ Sum.inl) (fun u => z (.inr (.inl u)))) := by
    rintro (i | u) <;> exact Set.DefinableFun.proj LRV
  have hInA : S_base.Definable LRV
      {z : Z → M | Sum.elim (z ∘ Sum.inl) (fun u => z (.inr (.inl u))) ∈ A} :=
    hA.preimage_map hMapIn
  have hInL : S_base.Definable LRV
      {z : Z → M | Sum.elim (z ∘ Sum.inl) (fun u => z (.inr (.inl u))) ∈ L} :=
    hL.preimage_map hMapIn
  have hEx : S_base.Definable LRV {z : Z → M | ∃ w : Fin 1 → M, w ∈ vfRawUniverse (M := M) 1 ∧
      Sum.elim (z ∘ Sum.inl) (Sum.elim (fun u => z (.inr (.inl u))) w) ∈ C ∧
      (∀ i : Fin k, z (.inr (.inr (.inl i))) =
        if i = j then vfSubRaw (z (.inr (.inl (.inl j)))) (w 0)
        else z (.inr (.inl (.inl i)))) ∧
      (∀ m : Fin r, z (.inr (.inr (.inr m))) = z (.inr (.inl (.inr m))))} := by
    apply definable_exists
    let W := Z ⊕ Fin 1
    have hWdom : S_base.Definable LRV {w : W → M | w ∘ Sum.inr ∈ vfRawUniverse (M := M) 1} :=
      (vfRawUniverse_definable S_base 1).preimage_comp Sum.inr
    have hMapC : S_base.DefinableMap LRV (fun w : W → M =>
        Sum.elim (fun i => w (.inl (.inl i)))
          (Sum.elim (fun u => w (.inl (.inr (.inl u)))) (w ∘ Sum.inr))) := by
      rintro (i | (u | o)) <;> exact Set.DefinableFun.proj LRV
    have hVFeq : S_base.Definable LRV {w : W → M | ∀ i : Fin k,
        w (.inl (.inr (.inr (.inl i)))) =
          if i = j then vfSubRaw (w (.inl (.inr (.inl (.inl j))))) (w (.inr 0))
          else w (.inl (.inr (.inl (.inl i))))} :=
      definable_forall_index fun i => by
        by_cases hij : i = j
        · simp only [hij, ite_true]
          exact (Set.DefinableFun.proj (L := LRV)
            (i := (.inl (.inr (.inr (.inl j))) : W))).ofPred_eq
            (vfSubRaw_definableFun S_base (.inl (.inr (.inl (.inl j))) : W) (.inr 0 : W))
        · simp only [hij, ite_false]
          exact (Set.DefinableFun.proj (L := LRV)
            (i := (.inl (.inr (.inr (.inl i))) : W))).ofPred_eq
            (Set.DefinableFun.proj (L := LRV) (i := (.inl (.inr (.inl (.inl i))) : W)))
    have hRVeq : S_base.Definable LRV {w : W → M | ∀ m : Fin r,
        w (.inl (.inr (.inr (.inr m)))) = w (.inl (.inr (.inl (.inr m))))} :=
      definable_forall_index fun m =>
        (Set.DefinableFun.proj (L := LRV) (i := (.inl (.inr (.inr (.inr m))) : W))).ofPred_eq
          (Set.DefinableFun.proj (L := LRV) (i := (.inl (.inr (.inl (.inr m))) : W)))
    exact definable_and hWdom (definable_and (hC.preimage_map hMapC) (definable_and hVFeq hRVeq))
  have hIdEq : S_base.Definable LRV
      {z : Z → M | ∀ u : Fin k ⊕ Fin r, z (.inr (.inr u)) = z (.inr (.inl u))} :=
    definable_forall_index fun u =>
      (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inr u) : Z))).ofPred_eq
        (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inl u) : Z)))
  exact definable_and hDom1 (definable_and hDom2 (definable_and hInA
    (definable_or (definable_and hInL hEx) (definable_and (definable_not hInL) hIdEq))))

/-- Parameter locus on which `stageCarrier L a` is an RV-pullback. -/
def rvPullbackLocus {l k r : ℕ} (L : RawStage M l k r) : Set (Fin l → M) :=
  {a | ∀ x : Fin k ⊕ Fin r → M, x ∈ Dom M k r → Sum.elim a x ∈ L →
    ∀ y : Fin k ⊕ Fin r → M, y ∈ Dom M k r →
      (∀ i : Fin k, iRv (x (.inl i)) = iRv (y (.inl i))) →
      (∀ m : Fin r, x (.inr m) = y (.inr m)) →
      Sum.elim a y ∈ L}

theorem rvPullbackLocus_definable {S_base : Set M} {l k r : ℕ} {L : RawStage M l k r}
    (hL : S_base.Definable LRV L) : S_base.Definable LRV (rvPullbackLocus L) := by
  apply definable_forall
  apply definable_imp (((rawMixedSpace (M := M) k r).definable_domain S_base).preimage_comp Sum.inr)
  have hMapX : S_base.DefinableMap LRV
      (fun w : Fin l ⊕ (Fin k ⊕ Fin r) → M => Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr)) := by
    rintro (i | u) <;> exact Set.DefinableFun.proj LRV
  apply definable_imp (hL.preimage_map hMapX)
  apply definable_forall
  let W2 := (Fin l ⊕ (Fin k ⊕ Fin r)) ⊕ (Fin k ⊕ Fin r)
  apply definable_imp
    (((rawMixedSpace (M := M) k r).definable_domain S_base).preimage_comp (Sum.inr : _ → W2))
  have hVF : S_base.Definable LRV {w : W2 → M | ∀ i : Fin k,
      iRv (w (.inl (.inr (.inl i)))) = iRv (w (.inr (.inl i)))} :=
    definable_forall_index fun i =>
      (rv_scalarCode_definable
        (Set.DefinableFun.proj (L := LRV) (i := (.inl (.inr (.inl i)) : W2)))).ofPred_eq
        (rv_scalarCode_definable
          (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inl i) : W2))))
  have hRV : S_base.Definable LRV {w : W2 → M | ∀ m : Fin r,
      w (.inl (.inr (.inr m))) = w (.inr (.inr m))} :=
    definable_forall_index fun m =>
      (Set.DefinableFun.proj (L := LRV) (i := (.inl (.inr (.inr m)) : W2))).ofPred_eq
        (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inr m) : W2)))
  have hMapY : S_base.DefinableMap LRV
      (fun w : W2 → M => Sum.elim (fun i => w (.inl (.inl i))) (w ∘ Sum.inr)) := by
    rintro (i | u) <;> exact Set.DefinableFun.proj LRV
  exact definable_imp hVF (definable_imp hRV (hL.preimage_map hMapY))

theorem mem_rvPullbackLocus_iff {l k r : ℕ} (L : RawStage M l k r) (a : Fin l → M) :
    a ∈ rvPullbackLocus L ↔ Section5.IsRVPullback (stageCarrier L a) := by
  rw [Section5.isRVPullback_iff]
  change (∀ x ∈ Dom M k r, Sum.elim a x ∈ L → ∀ y ∈ Dom M k r,
    (∀ i : Fin k, iRv (x (.inl i)) = iRv (y (.inl i))) →
    (∀ m : Fin r, x (.inr m) = y (.inr m)) → Sum.elim a y ∈ L) ↔ _
  rw [forall_dom_iff]
  refine forall_congr' fun p₀ => imp_congr_right fun _ => ?_
  rw [forall_dom_iff]
  refine forall_congr' fun q₀ => ?_
  rw [Section5.sameRV_iff]
  constructor
  · intro h ⟨hvf, hrv⟩
    exact h (fun i => congrArg Subtype.val (hvf i)) (fun m => congrArg (fun t => (t m).val) hrv)
  · intro h hvf hrv
    exact h ⟨fun i => Subtype.ext (hvf i), funext fun m => Subtype.ext (hrv m)⟩

/-- Validity parameter locus for a centripetal step `(hkr, j, i_rv, L, C)` on raw stage `A`. -/
def centValid {l k r : ℕ} (hkr : k ≤ r) (j : Fin k) (i_rv : Fin r)
    (L : RawStage M l k r) (C : Set (Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ Fin 1) → M))
    (A : RawStage M l k r) : Set (Fin l → M) :=
  {a | -- 1. Source is regularized (`k ≤ r`)
    (∀ x : Fin k ⊕ Fin r → M, x ∈ Dom M k r → Sum.elim a x ∈ A →
      ∀ i : Fin k, x (.inr (Fin.castLE hkr i)) = iRv (x (.inl i))) ∧
    -- 2. Source is tagged (`p.2 i_rv = rv (p.1 j)`)
    (∀ x : Fin k ⊕ Fin r → M, x ∈ Dom M k r → Sum.elim a x ∈ A →
      x (.inr i_rv) = iRv (x (.inl j))) ∧
    -- 3. Locus is an RV-pullback
    a ∈ rvPullbackLocus L ∧
    -- 4. Locus is contained in `hull A`
    (∀ y : Fin k ⊕ Fin r → M, y ∈ Dom M k r → Sum.elim a y ∈ L →
      ∃ x : Fin k ⊕ Fin r → M, x ∈ Dom M k r ∧ Sum.elim a x ∈ A ∧
        (∀ i : Fin k, iRv (x (.inl i)) = iRv (y (.inl i))) ∧
        (∀ m : Fin r, x (.inr m) = y (.inr m))) ∧
    -- 5. Totality of center on `A ∩ L`
    (∀ x : Fin k ⊕ Fin r → M, x ∈ Dom M k r → Sum.elim a x ∈ A → Sum.elim a x ∈ L →
      ∃ w : Fin 1 → M, w ∈ vfRawUniverse (M := M) 1 ∧ Sum.elim a (Sum.elim x w) ∈ C) ∧
    -- 6. Single-valuedness and `erase j`-independence of center on `A ∩ L`
    (∀ x : Fin k ⊕ Fin r → M, x ∈ Dom M k r → Sum.elim a x ∈ A → Sum.elim a x ∈ L →
      ∀ y : Fin k ⊕ Fin r → M, y ∈ Dom M k r → Sum.elim a y ∈ A → Sum.elim a y ∈ L →
        (∀ i : Fin k, i ≠ j → x (.inl i) = y (.inl i)) →
        (∀ m : Fin r, x (.inr m) = y (.inr m)) →
        ∀ w₁ : Fin 1 → M, w₁ ∈ vfRawUniverse (M := M) 1 →
        ∀ w₂ : Fin 1 → M, w₂ ∈ vfRawUniverse (M := M) 1 →
          Sum.elim a (Sum.elim x w₁) ∈ C → Sum.elim a (Sum.elim y w₂) ∈ C → w₁ 0 = w₂ 0) ∧
    -- 7. Center lies in locus (`replace j p (center p) ∈ L`)
    (∀ x : Fin k ⊕ Fin r → M, x ∈ Dom M k r → Sum.elim a x ∈ A → Sum.elim a x ∈ L →
      ∀ w : Fin 1 → M, w ∈ vfRawUniverse (M := M) 1 → Sum.elim a (Sum.elim x w) ∈ C →
        Sum.elim a (Sum.elim (fun i => if i = j then w 0 else x (.inl i)) (x ∘ Sum.inr)) ∈ L)}

theorem centValid_definable {S_base : Set M} {l k r : ℕ} (hkr : k ≤ r) (j : Fin k) (i_rv : Fin r)
    {L : RawStage M l k r} (hL : S_base.Definable LRV L)
    {C : Set (Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ Fin 1) → M)} (hC : S_base.Definable LRV C)
    {A : RawStage M l k r} (hA : S_base.Definable LRV A) :
    S_base.Definable LRV (centValid hkr j i_rv L C A) := by
  let W1 := Fin l ⊕ (Fin k ⊕ Fin r)
  have hDom1 : S_base.Definable LRV {w : W1 → M | w ∘ Sum.inr ∈ Dom M k r} :=
    ((rawMixedSpace (M := M) k r).definable_domain S_base).preimage_comp Sum.inr
  have hId1 : S_base.DefinableMap LRV
      (fun w : W1 → M => Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr)) := by
    rintro (i | u) <;> exact Set.DefinableFun.proj LRV
  have hA1 : S_base.Definable LRV {w : W1 → M | Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) ∈ A} :=
    hA.preimage_map hId1
  have hL1 : S_base.Definable LRV {w : W1 → M | Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) ∈ L} :=
    hL.preimage_map hId1
  -- 1. Regularized
  have h1 : S_base.Definable LRV {a : Fin l → M |
      ∀ x : Fin k ⊕ Fin r → M, x ∈ Dom M k r → Sum.elim a x ∈ A →
        ∀ i : Fin k, x (.inr (Fin.castLE hkr i)) = iRv (x (.inl i))} := by
    apply definable_forall
    apply definable_imp hDom1
    apply definable_imp hA1
    exact definable_forall_index fun i =>
      (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inr (Fin.castLE hkr i)) : W1))).ofPred_eq
        (rv_scalarCode_definable
          (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inl i) : W1))))
  -- 2. Tagged
  have h2 : S_base.Definable LRV {a : Fin l → M |
      ∀ x : Fin k ⊕ Fin r → M, x ∈ Dom M k r → Sum.elim a x ∈ A →
        x (.inr i_rv) = iRv (x (.inl j))} := by
    apply definable_forall
    apply definable_imp hDom1
    apply definable_imp hA1
    exact (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inr i_rv) : W1))).ofPred_eq
      (rv_scalarCode_definable (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inl j) : W1))))
  -- 3. Pullback
  have h3 := rvPullbackLocus_definable hL
  -- 4. Hull
  have h4 : S_base.Definable LRV {a : Fin l → M |
      ∀ y : Fin k ⊕ Fin r → M, y ∈ Dom M k r → Sum.elim a y ∈ L →
        ∃ x : Fin k ⊕ Fin r → M, x ∈ Dom M k r ∧ Sum.elim a x ∈ A ∧
          (∀ i : Fin k, iRv (x (.inl i)) = iRv (y (.inl i))) ∧
          (∀ m : Fin r, x (.inr m) = y (.inr m))} := by
    apply definable_forall
    apply definable_imp hDom1
    apply definable_imp hL1
    apply definable_exists
    let W2 := W1 ⊕ (Fin k ⊕ Fin r)
    have hDom2 : S_base.Definable LRV {w : W2 → M | w ∘ Sum.inr ∈ Dom M k r} :=
      ((rawMixedSpace (M := M) k r).definable_domain S_base).preimage_comp (Sum.inr : _ → W2)
    have hMapA2 : S_base.DefinableMap LRV
        (fun w : W2 → M => Sum.elim (fun i => w (.inl (.inl i))) (w ∘ Sum.inr)) := by
      rintro (i | u) <;> exact Set.DefinableFun.proj LRV
    have hVF2 : S_base.Definable LRV {w : W2 → M | ∀ i : Fin k,
        iRv (w (.inr (.inl i))) = iRv (w (.inl (.inr (.inl i))))} :=
      definable_forall_index fun i =>
        (rv_scalarCode_definable
          (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inl i) : W2)))).ofPred_eq
          (rv_scalarCode_definable
            (Set.DefinableFun.proj (L := LRV) (i := (.inl (.inr (.inl i)) : W2))))
    have hRV2 : S_base.Definable LRV {w : W2 → M | ∀ m : Fin r,
        w (.inr (.inr m)) = w (.inl (.inr (.inr m)))} :=
      definable_forall_index fun m =>
        (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inr m) : W2))).ofPred_eq
          (Set.DefinableFun.proj (L := LRV) (i := (.inl (.inr (.inr m)) : W2)))
    exact definable_and hDom2
      (definable_and (hA.preimage_map hMapA2) (definable_and hVF2 hRV2))
  -- 5. Totality
  have h5 : S_base.Definable LRV {a : Fin l → M |
      ∀ x : Fin k ⊕ Fin r → M, x ∈ Dom M k r → Sum.elim a x ∈ A → Sum.elim a x ∈ L →
        ∃ w : Fin 1 → M, w ∈ vfRawUniverse (M := M) 1 ∧ Sum.elim a (Sum.elim x w) ∈ C} := by
    apply definable_forall
    apply definable_imp hDom1
    apply definable_imp hA1
    apply definable_imp hL1
    apply definable_exists
    let Wv := W1 ⊕ Fin 1
    have hWdom : S_base.Definable LRV {w : Wv → M | w ∘ Sum.inr ∈ vfRawUniverse (M := M) 1} :=
      (vfRawUniverse_definable S_base 1).preimage_comp (Sum.inr : _ → Wv)
    have hMapC : S_base.DefinableMap LRV (fun w : Wv → M =>
        Sum.elim (fun i => w (.inl (.inl i)))
          (Sum.elim (fun u => w (.inl (.inr u))) (w ∘ Sum.inr))) := by
      rintro (i | (u | o)) <;> exact Set.DefinableFun.proj LRV
    exact definable_and hWdom (hC.preimage_map hMapC)
  -- 6. Independence & uniqueness
  have h6 : S_base.Definable LRV {a : Fin l → M |
      ∀ x : Fin k ⊕ Fin r → M, x ∈ Dom M k r → Sum.elim a x ∈ A → Sum.elim a x ∈ L →
        ∀ y : Fin k ⊕ Fin r → M, y ∈ Dom M k r → Sum.elim a y ∈ A → Sum.elim a y ∈ L →
          (∀ i : Fin k, i ≠ j → x (.inl i) = y (.inl i)) →
          (∀ m : Fin r, x (.inr m) = y (.inr m)) →
          ∀ w₁ : Fin 1 → M, w₁ ∈ vfRawUniverse (M := M) 1 →
          ∀ w₂ : Fin 1 → M, w₂ ∈ vfRawUniverse (M := M) 1 →
            Sum.elim a (Sum.elim x w₁) ∈ C → Sum.elim a (Sum.elim y w₂) ∈ C → w₁ 0 = w₂ 0} := by
    apply definable_forall
    apply definable_imp hDom1
    apply definable_imp hA1
    apply definable_imp hL1
    apply definable_forall
    let W2 := W1 ⊕ (Fin k ⊕ Fin r)
    have hDom2 : S_base.Definable LRV {w : W2 → M | w ∘ Sum.inr ∈ Dom M k r} :=
      ((rawMixedSpace (M := M) k r).definable_domain S_base).preimage_comp (Sum.inr : _ → W2)
    have hMapY : S_base.DefinableMap LRV
        (fun w : W2 → M => Sum.elim (fun i => w (.inl (.inl i))) (w ∘ Sum.inr)) := by
      rintro (i | u) <;> exact Set.DefinableFun.proj LRV
    have hOther : S_base.Definable LRV {w : W2 → M |
        ∀ i : Fin k, i ≠ j → w (.inl (.inr (.inl i))) = w (.inr (.inl i))} :=
      definable_forall_index fun i => by
        by_cases hij : i = j
        · have heq : {w : W2 → M | i ≠ j → w (.inl (.inr (.inl i))) = w (.inr (.inl i))} =
              Set.univ := by ext w; simp [hij]
          rw [heq]
          exact Set.definable_univ
        · have heq : {w : W2 → M | i ≠ j → w (.inl (.inr (.inl i))) = w (.inr (.inl i))} =
              {w : W2 → M | w (.inl (.inr (.inl i))) = w (.inr (.inl i))} := by
            ext w; simp [hij]
          rw [heq]
          exact (Set.DefinableFun.proj (L := LRV) (i := (.inl (.inr (.inl i)) : W2))).ofPred_eq
            (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inl i) : W2)))
    have hRVeq : S_base.Definable LRV {w : W2 → M |
        ∀ m : Fin r, w (.inl (.inr (.inr m))) = w (.inr (.inr m))} :=
      definable_forall_index fun m =>
        (Set.DefinableFun.proj (L := LRV) (i := (.inl (.inr (.inr m)) : W2))).ofPred_eq
          (Set.DefinableFun.proj (L := LRV) (i := (.inr (.inr m) : W2)))
    apply definable_imp hDom2
    apply definable_imp (hA.preimage_map hMapY)
    apply definable_imp (hL.preimage_map hMapY)
    apply definable_imp hOther
    apply definable_imp hRVeq
    apply definable_forall
    let W3 := W2 ⊕ Fin 1
    apply definable_imp ((vfRawUniverse_definable S_base 1).preimage_comp (Sum.inr : _ → W3))
    apply definable_forall
    let W4 := W3 ⊕ Fin 1
    apply definable_imp ((vfRawUniverse_definable S_base 1).preimage_comp (Sum.inr : _ → W4))
    have hMapC1 : S_base.DefinableMap LRV (fun w : W4 → M =>
        Sum.elim (fun i => w (.inl (.inl (.inl (.inl i)))))
          (Sum.elim (fun u => w (.inl (.inl (.inl (.inr u)))))
            (fun o => w (.inl (.inr o))))) := by
      rintro (i | (u | o)) <;> exact Set.DefinableFun.proj LRV
    have hMapC2 : S_base.DefinableMap LRV (fun w : W4 → M =>
        Sum.elim (fun i => w (.inl (.inl (.inl (.inl i)))))
          (Sum.elim (fun u => w (.inl (.inl (.inr u)))) (w ∘ Sum.inr))) := by
      rintro (i | (u | o)) <;> exact Set.DefinableFun.proj LRV
    apply definable_imp (hC.preimage_map hMapC1)
    apply definable_imp (hC.preimage_map hMapC2)
    exact (Set.DefinableFun.proj (L := LRV) (i := (.inl (.inr 0) : W4))).ofPred_eq
      (Set.DefinableFun.proj (L := LRV) (i := (.inr 0 : W4)))
  -- 7. Center mem locus
  have h7 : S_base.Definable LRV {a : Fin l → M |
      ∀ x : Fin k ⊕ Fin r → M, x ∈ Dom M k r → Sum.elim a x ∈ A → Sum.elim a x ∈ L →
        ∀ w : Fin 1 → M, w ∈ vfRawUniverse (M := M) 1 → Sum.elim a (Sum.elim x w) ∈ C →
          Sum.elim a (Sum.elim (fun i => if i = j then w 0 else x (.inl i)) (x ∘ Sum.inr)) ∈ L} := by
    apply definable_forall
    apply definable_imp hDom1
    apply definable_imp hA1
    apply definable_imp hL1
    apply definable_forall
    let Wv := W1 ⊕ Fin 1
    apply definable_imp ((vfRawUniverse_definable S_base 1).preimage_comp (Sum.inr : _ → Wv))
    have hMapC : S_base.DefinableMap LRV (fun w : Wv → M =>
        Sum.elim (fun i => w (.inl (.inl i)))
          (Sum.elim (fun u => w (.inl (.inr u))) (w ∘ Sum.inr))) := by
      rintro (i | (u | o)) <;> exact Set.DefinableFun.proj LRV
    apply definable_imp (hC.preimage_map hMapC)
    have hMapRep : S_base.DefinableMap LRV (fun w : Wv → M =>
        Sum.elim (fun i => w (.inl (.inl i)))
          (Sum.elim (fun i => if i = j then w (.inr 0) else w (.inl (.inr (.inl i))))
            (fun m => w (.inl (.inr (.inr m)))))) := by
      rintro (i | (i | m))
      · exact Set.DefinableFun.proj LRV
      · by_cases hij : i = j
        · simp only [Sum.elim_inr, Sum.elim_inl, hij, ite_true]
          exact Set.DefinableFun.proj LRV
        · simp only [Sum.elim_inr, Sum.elim_inl, hij, ite_false]
          exact Set.DefinableFun.proj LRV
      · exact Set.DefinableFun.proj LRV
    exact hL.preimage_map hMapRep
  exact definable_and h1 (definable_and h2 (definable_and h3
    (definable_and h4 (definable_and h5 (definable_and h6 h7)))))

/-- Instantiate a valid centripetal recipe `(hkr, j, i_rv, L, C)` at parameter `a` on any
`D₁ : Section5.DefSet R k r` whose carrier equals `stageCarrier A a`. -/
theorem instantiateCent (hc : CanonicalStructure.IsCanonical (M := M))
    {S_base R : Set M} {l k r : ℕ} (hkr : k ≤ r) (j : Fin k) (i_rv : Fin r)
    {L : RawStage M l k r} (hL : S_base.Definable LRV L)
    {C : Set (Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ Fin 1) → M)} (hC : S_base.Definable LRV C)
    {A : RawStage M l k r} (hA : S_base.Definable LRV A)
    (a : Fin l → M) (hR : S_base ∪ Set.range a ⊆ R)
    (D₁ : Section5.DefSet R k r) (hD₁ : Section5.carrier D₁ = stageCarrier A a)
    (hval : a ∈ centValid hkr j i_rv L C A) :
    IsRegularized D₁ ∧
    ∃ F : Section5.Focus D₁ j i_rv,
      Section5.carrier F.etaImage = stageCarrier (imageStage (centStepGraph j L C A)) a ∧
      ∀ (p₀ : D₁) (q₀ : Section5.Point (M := M) k r),
        ((Section5.Primitive.centripetal F).toMap p₀).val = q₀ ↔
          Sum.elim a (Sum.elim (mixedValues p₀.val) (mixedValues q₀)) ∈ centStepGraph j L C A := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hval
  have memA_of_D (p₀ : Section5.Point (M := M) k r) (hp : p₀ ∈ Section5.carrier D₁) :
      Sum.elim a (mixedValues p₀) ∈ A := by
    rw [hD₁] at hp
    exact hp
  have memD_of_A (p₀ : Section5.Point (M := M) k r) (hp : Sum.elim a (mixedValues p₀) ∈ A) :
      p₀ ∈ Section5.carrier D₁ := by
    rw [hD₁]
    exact hp
  have hReg : IsRegularized D₁ :=
    ⟨hkr, fun p₀ hp i => Subtype.ext (h1 (mixedValues p₀) (mixedValues_mem_domain p₀) (memA_of_D p₀ hp) i)⟩
  have hTag : Section5.Tagged (Section5.carrier D₁) j i_rv :=
    fun p₀ hp => Subtype.ext (h2 (mixedValues p₀) (mixedValues_mem_domain p₀) (memA_of_D p₀ hp))
  let L_set := stageCarrier L a
  have hL_pb : Section5.IsRVPullback L_set := (mem_rvPullbackLocus_iff L a).mp h3
  have hL_sub : L_set ⊆ Section5.hull (Section5.carrier D₁) := by
    intro q₀ hq
    obtain ⟨x, hxDom, hxA, hvf, hrv⟩ := h4 (mixedValues q₀) (mixedValues_mem_domain q₀) hq
    let p₀ := (rawMixedSpace (M := M) k r).decode ⟨x, hxDom⟩
    have hp₀ : mixedValues p₀ = x := mixedValues_decode ⟨x, hxDom⟩
    rw [← hp₀] at hxA hvf hrv
    refine ⟨p₀, memD_of_A p₀ hxA, (Section5.sameRV_iff p₀ q₀).mpr ⟨?_, ?_⟩⟩
    · exact fun i => Subtype.ext (hvf i)
    · exact funext fun m => Subtype.ext (hrv m)
  have hTot (p₀ : Section5.Point (M := M) k r) (hp : p₀ ∈ Section5.carrier D₁ ∩ L_set) :
      ∃ c : VF M, Sum.elim a (Sum.elim (mixedValues p₀) ![c.val]) ∈ C :=
    exists_vf1_iff.mp (h5 (mixedValues p₀) (mixedValues_mem_domain p₀) (memA_of_D p₀ hp.1) hp.2)
  have hIndepRaw (p₀ q₀ : Section5.Point (M := M) k r)
      (hp : p₀ ∈ Section5.carrier D₁ ∩ L_set) (hq : q₀ ∈ Section5.carrier D₁ ∩ L_set)
      (hvf : ∀ i : Fin k, i ≠ j → p₀.1 i = q₀.1 i) (hrv : p₀.2 = q₀.2)
      (c₁ c₂ : VF M)
      (hc₁ : Sum.elim a (Sum.elim (mixedValues p₀) ![c₁.val]) ∈ C)
      (hc₂ : Sum.elim a (Sum.elim (mixedValues q₀) ![c₂.val]) ∈ C) : c₁ = c₂ := by
    have hw₁ : ![c₁.val] ∈ vfRawUniverse (M := M) 1 := fun i => by fin_cases i; exact c₁.property
    have hw₂ : ![c₂.val] ∈ vfRawUniverse (M := M) 1 := fun i => by fin_cases i; exact c₂.property
    exact Subtype.ext (h6 (mixedValues p₀) (mixedValues_mem_domain p₀) (memA_of_D p₀ hp.1) hp.2
      (mixedValues q₀) (mixedValues_mem_domain q₀) (memA_of_D q₀ hq.1) hq.2
      (fun i hi => congrArg Subtype.val (hvf i hi))
      (fun m => congrArg (fun t => (t m).val) hrv)
      ![c₁.val] hw₁ ![c₂.val] hw₂ hc₁ hc₂)
  let centerFun (p₀ : Section5.Point (M := M) k r) : VF M :=
    if hp : p₀ ∈ Section5.carrier D₁ ∩ L_set then Classical.choose (hTot p₀ hp) else 0
  have hCenterSpec (p₀ : Section5.Point (M := M) k r) (hp : p₀ ∈ Section5.carrier D₁ ∩ L_set) :
      Sum.elim a (Sum.elim (mixedValues p₀) ![(centerFun p₀).val]) ∈ C := by
    have heq : centerFun p₀ = Classical.choose (hTot p₀ hp) := dite_eq_left hp
    rw [heq]
    exact Classical.choose_spec (hTot p₀ hp)
  have hCenterIff (p₀ : Section5.Point (M := M) k r) (hp : p₀ ∈ Section5.carrier D₁ ∩ L_set)
      (c : VF M) :
      Sum.elim a (Sum.elim (mixedValues p₀) ![c.val]) ∈ C ↔ c = centerFun p₀ :=
    ⟨fun hcC => hIndepRaw p₀ p₀ hp hp (fun _ _ => rfl) rfl c (centerFun p₀) hcC (hCenterSpec p₀ hp),
     fun hce => hce ▸ hCenterSpec p₀ hp⟩
  have hIndep (p₀ : Section5.Point (M := M) k r) (hp : p₀ ∈ Section5.carrier D₁ ∩ L_set)
      (q₀ : Section5.Point (M := M) k r) (hq : q₀ ∈ Section5.carrier D₁ ∩ L_set)
      (her : Section5.erase j p₀ = Section5.erase j q₀) : centerFun p₀ = centerFun q₀ := by
    have hvf (i : Fin k) (hi : i ≠ j) : p₀.1 i = q₀.1 i := by
      have h1i := congrArg (fun u : Section5.Point (M := M) k r => u.1 i) her
      simpa [Section5.erase, Section5.replace, hi] using h1i
    have hrv : p₀.2 = q₀.2 := by
      change (Section5.erase j p₀).2 = (Section5.erase j q₀).2
      exact congrArg Prod.snd her
    exact hIndepRaw p₀ q₀ hp hq hvf hrv (centerFun p₀) (centerFun q₀)
      (hCenterSpec p₀ hp) (hCenterSpec q₀ hq)
  have hMem (p₀ : Section5.Point (M := M) k r) (hp : p₀ ∈ Section5.carrier D₁ ∩ L_set) :
      Section5.replace j p₀ (centerFun p₀) ∈ L_set := by
    let c := centerFun p₀
    have hw : ![c.val] ∈ vfRawUniverse (M := M) 1 := fun i => by fin_cases i; exact c.property
    have hraw := h7 (mixedValues p₀) (mixedValues_mem_domain p₀) (memA_of_D p₀ hp.1) hp.2
      ![c.val] hw (hCenterSpec p₀ hp)
    have hmv : mixedValues (Section5.replace j p₀ c) =
        Sum.elim (fun i => if i = j then (![c.val] : Fin 1 → M) 0 else mixedValues p₀ (.inl i))
          (mixedValues p₀ ∘ Sum.inr) := by
      funext u
      rcases u with i | m
      · by_cases hij : i = j
        · subst hij; simp [mixedValues, vfValues, Section5.replace]
        · simp [mixedValues, vfValues, Section5.replace, hij]
      · rfl
    change Sum.elim a (mixedValues (Section5.replace j p₀ c)) ∈ L
    rw [hmv]
    exact hraw
  have hL_def : Section5.SetDefinable (Section5.pointSpace (M := M) k r) R L_set :=
    Section5.setDefinable (stageDefSet hc hL a hR)
  have hC_def : Section5.RelationDefinable (Section5.pointSpace (M := M) k r)
      (Section4.vfSpace (M := M) 1) R
      (fun p₀ w => p₀ ∈ Section5.carrier D₁ ∩ L_set ∧ w 0 = centerFun p₀) := by
    apply (pointVF1Relation_iff_raw hc).mpr
    let Z := (Fin k ⊕ Fin r) ⊕ Fin 1
    have hDomL : R.Definable LRV {z : Z → M | z ∘ Sum.inl ∈ Dom M k r} :=
      (((rawMixedSpace (M := M) k r).definable_domain R).preimage_comp Sum.inl)
    have hDomR : R.Definable LRV {z : Z → M | z ∘ Sum.inr ∈ vfRawUniverse (M := M) 1} :=
      ((vfRawUniverse_definable R 1).preimage_comp Sum.inr)
    have hMapAL : R.DefinableMap LRV (fun z : Z → M => Sum.elim a (z ∘ Sum.inl)) := by
      rintro (i | u)
      · exact LRV.definableFun_const _ (hR (Or.inr (Set.mem_range_self i)))
      · exact Set.DefinableFun.proj LRV
    have hMapC : R.DefinableMap LRV (fun z : Z → M => Sum.elim a z) := by
      rintro (i | u)
      · exact LRV.definableFun_const _ (hR (Or.inr (Set.mem_range_self i)))
      · exact Set.DefinableFun.proj LRV
    have hRaw : R.Definable LRV {z : Z → M | z ∘ Sum.inl ∈ Dom M k r ∧
        z ∘ Sum.inr ∈ vfRawUniverse (M := M) 1 ∧
        Sum.elim a (z ∘ Sum.inl) ∈ A ∧ Sum.elim a (z ∘ Sum.inl) ∈ L ∧ Sum.elim a z ∈ C} :=
      hDomL.inter (hDomR.inter (((hA.mono (Set.subset_union_left.trans hR)).preimage_map hMapAL).inter
        (((hL.mono (Set.subset_union_left.trans hR)).preimage_map hMapAL).inter
          ((hC.mono (Set.subset_union_left.trans hR)).preimage_map hMapC))))
    convert hRaw using 1
    ext z
    rw [mem_rawPointVF1Graph_iff]
    constructor
    · rintro ⟨p₀, c₀, hzl, hzr, hpDL, hc₀⟩
      have hz_eq : z = Sum.elim (mixedValues p₀) ![c₀.val] := by
        funext u
        cases u with
        | inl u => exact congrFun hzl u
        | inr o => exact congrFun hzr o
      refine ⟨hzl.symm ▸ mixedValues_mem_domain p₀, ?_, ?_, ?_, ?_⟩
      · rw [hzr]; intro i; fin_cases i; exact c₀.property
      · rw [hzl]; exact memA_of_D p₀ hpDL.1
      · rw [hzl]; exact hpDL.2
      · rw [hz_eq]; exact (hCenterIff p₀ hpDL c₀).mpr hc₀
    · rintro ⟨hdom_l, hdom_r, hzA, hzL, hzC⟩
      let p₀ := (rawMixedSpace (M := M) k r).decode ⟨z ∘ Sum.inl, hdom_l⟩
      have hp₀ : mixedValues p₀ = z ∘ Sum.inl := mixedValues_decode ⟨z ∘ Sum.inl, hdom_l⟩
      let c₀ : VF M := ⟨z (.inr 0), hdom_r 0⟩
      have hc₀ : ![c₀.val] = z ∘ Sum.inr := by funext i; fin_cases i; rfl
      have hz_eq : Sum.elim (mixedValues p₀) ![c₀.val] = z := by
        rw [hp₀, hc₀]; funext u; cases u <;> rfl
      have hp₀A : Sum.elim a (mixedValues p₀) ∈ A := by rwa [hp₀]
      have hp₀L : p₀ ∈ L_set := by change Sum.elim a (mixedValues p₀) ∈ L; rwa [hp₀]
      have hp₀_mem : p₀ ∈ Section5.carrier D₁ ∩ L_set := ⟨memD_of_A p₀ hp₀A, hp₀L⟩
      have hc₀_eq : c₀ = centerFun p₀ := (hCenterIff p₀ hp₀_mem c₀).mp (hz_eq.symm ▸ hzC)
      exact ⟨p₀, c₀, hp₀.symm, hc₀.symm, hp₀_mem, hc₀_eq⟩
  let F : Section5.Focus D₁ j i_rv :=
    { tagged := hTag
      locus := L_set
      locus_pullback := hL_pb
      locus_subset := hL_sub
      center := centerFun
      independent := hIndep
      center_mem := hMem
      locus_definable := hL_def
      center_graph := hC_def }
  have hGraph (p₀ : Section5.Point (M := M) k r) (q₀ : Section5.Point (M := M) k r) :
      Sum.elim a (Sum.elim (mixedValues p₀) (mixedValues q₀)) ∈ centStepGraph j L C A ↔
        p₀ ∈ Section5.carrier D₁ ∧ q₀ = F.toFocusGeometry.eta p₀ := by
    constructor
    · rintro ⟨_, _, hpA, hcase⟩
      have hpD : p₀ ∈ Section5.carrier D₁ := memD_of_A p₀ hpA
      refine ⟨hpD, ?_⟩
      rcases hcase with ⟨hpL, w, hw, hwC, hvf, hrv⟩ | ⟨hpL, hid⟩
      · let c : VF M := ⟨w 0, hw 0⟩
        have hwc : ![c.val] = w := by funext i; fin_cases i; rfl
        rw [← hwc] at hwC
        have hce : c = centerFun p₀ := (hCenterIff p₀ ⟨hpD, hpL⟩ c).mp hwC
        have heta : F.toFocusGeometry.eta p₀ = Section5.replace j p₀ (p₀.1 j - centerFun p₀) :=
          ite_eq_left hpL
        rw [heta, ← hce]
        refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun m => Subtype.ext (hrv m))
        have hvfi : (q₀.1 i).val =
            if i = j then vfSubRaw (p₀.1 j).val c.val else (p₀.1 i).val := hvf i
        by_cases hij : i = j
        · subst hij
          simp only [ite_true] at hvfi
          simpa only [Section5.replace, Function.update_self] using
            hvfi.trans (vfSubRaw_eq (p₀.1 i) c)
        · simp only [hij, ite_false] at hvfi
          simpa only [Section5.replace, Function.update_of_ne hij] using hvfi
      · have heta : F.toFocusGeometry.eta p₀ = p₀ := ite_eq_right hpL
        rw [heta]
        exact mixedValues_injective (funext hid)
    · rintro ⟨hpD, hq⟩
      subst hq
      have hpA : Sum.elim a (mixedValues p₀) ∈ A := memA_of_D p₀ hpD
      refine ⟨mixedValues_mem_domain p₀, mixedValues_mem_domain (F.toFocusGeometry.eta p₀), hpA, ?_⟩
      by_cases hpL : p₀ ∈ L_set
      · left
        have heta : F.toFocusGeometry.eta p₀ = Section5.replace j p₀ (p₀.1 j - centerFun p₀) :=
          ite_eq_left hpL
        let c := centerFun p₀
        refine ⟨hpL, ![c.val], fun i => by fin_cases i; exact c.property,
          hCenterSpec p₀ ⟨hpD, hpL⟩, fun i => ?_, fun m => ?_⟩
        · change ((F.toFocusGeometry.eta p₀).1 i).val =
            if i = j then vfSubRaw (p₀.1 j).val c.val else (p₀.1 i).val
          rw [heta]
          by_cases hij : i = j
          · subst hij
            simp only [Section5.replace, Function.update_self, ite_true]
            rfl
          · simp only [Section5.replace, Function.update_of_ne hij, hij, ite_false]
        · rw [heta]; rfl
      · right
        have heta : F.toFocusGeometry.eta p₀ = p₀ := ite_eq_right hpL
        rw [heta]
        exact ⟨hpL, fun _ => rfl⟩
  refine ⟨hReg, F, ?_, ?_⟩
  · ext q₀
    constructor
    · rintro ⟨p₀, rfl⟩
      exact ⟨mixedValues p₀.val,
        (hGraph p₀.val (F.toFocusGeometry.eta p₀.val)).mpr ⟨p₀.property, rfl⟩⟩
    · rintro ⟨x, hx⟩
      have hxDom : x ∈ Dom M k r := hx.1
      let p₀ := (rawMixedSpace (M := M) k r).decode ⟨x, hxDom⟩
      have hp₀ : mixedValues p₀ = x := mixedValues_decode ⟨x, hxDom⟩
      rw [← hp₀] at hx
      obtain ⟨hpD, hq⟩ := (hGraph p₀ q₀).mp hx
      exact ⟨⟨p₀, hpD⟩, hq.symm⟩
  · intro p₀ q₀
    constructor
    · intro h
      rw [← h]
      exact (hGraph p₀.val (F.toFocusGeometry.eta p₀.val)).mpr ⟨p₀.property, rfl⟩
    · intro h
      exact ((hGraph p₀.val q₀).mp h).2.symm

/-- Promote any actual centripetal `Section5.Focus` over `dclWith S_base a` (on a regularized source
`D₁` matching `stageCarrier A a`) to `(hkr, j, i_rv, L, hL, C, hC)` valid at `a`. -/
theorem promoteCent (hc : CanonicalStructure.IsCanonical (M := M))
    {S_base : Set M} {l k r : ℕ} (a : Fin l → M)
    {A : RawStage M l k r} (hA : S_base.Definable LRV A)
    {D₁ : Section5.DefSet (dclWith S_base a) k r}
    (hD₁ : Section5.carrier D₁ = stageCarrier A a)
    (hReg : IsRegularized D₁) {j : Fin k} {i_rv : Fin r}
    (F : Section5.Focus D₁ j i_rv) :
    ∃ (hkr : k ≤ r) (L : RawStage M l k r) (_ : S_base.Definable LRV L)
      (C : Set (Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ Fin 1) → M)) (_ : S_base.Definable LRV C),
      a ∈ centValid hkr j i_rv L C A ∧
      stageCarrier (imageStage (centStepGraph j L C A)) a = Section5.carrier F.etaImage := by
  obtain ⟨hkr, hRegSpec⟩ := hReg
  have memA_of_D (p₀ : Section5.Point (M := M) k r) (hp : p₀ ∈ Section5.carrier D₁) :
      Sum.elim a (mixedValues p₀) ∈ A := by
    rw [hD₁] at hp; exact hp
  have memD_of_A (p₀ : Section5.Point (M := M) k r) (hp : Sum.elim a (mixedValues p₀) ∈ A) :
      p₀ ∈ Section5.carrier D₁ := by
    rw [hD₁]; exact hp
  let D_loc : Section5.DefSet (dclWith S_base a) k r :=
    Section5.PresentedSet.mk F.locus F.locus_definable
  obtain ⟨L, hL, hLa⟩ := promoteDefSet hc a D_loc
  have memL_of_F (p₀ : Section5.Point (M := M) k r) (hp : p₀ ∈ F.locus) :
      Sum.elim a (mixedValues p₀) ∈ L := by
    change p₀ ∈ stageCarrier L a
    rw [hLa]; exact hp
  have memF_of_L (p₀ : Section5.Point (M := M) k r) (hp : Sum.elim a (mixedValues p₀) ∈ L) :
      p₀ ∈ F.locus := by
    change p₀ ∈ Section5.carrier D_loc
    rw [← hLa]; exact hp
  let Rel (p₀ : Section5.Point (M := M) k r) (w : Fin 1 → VF M) : Prop :=
    p₀ ∈ Section5.carrier D₁ ∩ F.locus ∧ w 0 = F.center p₀
  have hRelRaw : (dclWith S_base a).Definable LRV (rawPointVF1Graph Rel) :=
    (pointVF1Relation_iff_raw hc).mp F.center_graph
  have hRelDesc : (S_base ∪ Set.range a).Definable LRV (rawPointVF1Graph Rel) :=
    definable_finite_index_parameter_descent _ hRelRaw (fun _ ⟨_, hb⟩ => hb.raw_definable)
  obtain ⟨R_c, hC, hC_sec⟩ :=
    SpecialTransformations.ModelTheory.promote_definable_tuple_fibre LRV S_base a
      (rawPointVF1Graph Rel) hRelDesc
  let C : Set (Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ Fin 1) → M) :=
    {z | (z ∘ Sum.inl, z ∘ Sum.inr) ∈ R_c}
  have hC_at (p₀ : Section5.Point (M := M) k r) (c : VF M) :
      Sum.elim a (Sum.elim (mixedValues p₀) ![c.val]) ∈ C ↔
        p₀ ∈ Section5.carrier D₁ ∩ F.locus ∧ c = F.center p₀ := by
    have h1 : Sum.elim a (Sum.elim (mixedValues p₀) ![c.val]) ∈ C ↔
        Sum.elim (mixedValues p₀) ![c.val] ∈ rawPointVF1Graph Rel :=
      Set.ext_iff.mp hC_sec (Sum.elim (mixedValues p₀) ![c.val])
    exact h1.trans (mem_rawPointVF1Graph_at Rel p₀ c)
  have hval : a ∈ centValid hkr j i_rv L C A := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1. Regularized
      rw [forall_dom_iff]
      intro p₀ hpA i
      exact congrArg Subtype.val (hRegSpec p₀ (memD_of_A p₀ hpA) i)
    · -- 2. Tagged
      rw [forall_dom_iff]
      intro p₀ hpA
      exact congrArg Subtype.val (F.tagged p₀ (memD_of_A p₀ hpA))
    · -- 3. Pullback
      rw [mem_rvPullbackLocus_iff, hLa]
      exact F.locus_pullback
    · -- 4. Hull
      rw [forall_dom_iff]
      intro q₀ hqL
      rw [exists_dom_iff]
      obtain ⟨p₀, hpD, hpq⟩ := F.locus_subset (memF_of_L q₀ hqL)
      obtain ⟨hvf, hrv⟩ := (Section5.sameRV_iff p₀ q₀).mp hpq
      exact ⟨p₀, memA_of_D p₀ hpD, fun i => congrArg Subtype.val (hvf i),
        fun m => congrArg (fun t => (t m).val) hrv⟩
    · -- 5. Totality
      rw [forall_dom_iff]
      intro p₀ hpA hpL
      rw [exists_vf1_iff]
      exact ⟨F.center p₀, (hC_at p₀ (F.center p₀)).mpr ⟨⟨memD_of_A p₀ hpA, memF_of_L p₀ hpL⟩, rfl⟩⟩
    · -- 6. Independence & uniqueness
      rw [forall_dom_iff]
      intro p₀ hpA hpL
      rw [forall_dom_iff]
      intro q₀ hqA hqL hvf hrv
      rw [forall_vf1_iff]
      intro c₁
      rw [forall_vf1_iff]
      intro c₂ hc₁ hc₂
      have hc₁' := ((hC_at p₀ c₁).mp hc₁).2
      have hc₂' := ((hC_at q₀ c₂).mp hc₂).2
      have her : Section5.erase j p₀ = Section5.erase j q₀ := by
        refine Prod.ext (funext fun i => ?_) (funext fun m => Subtype.ext (hrv m))
        by_cases hij : i = j
        · subst hij; simp [Section5.erase, Section5.replace]
        · simpa [Section5.erase, Section5.replace, hij] using Subtype.ext (hvf i hij)
      have hfeq := F.independent p₀ ⟨memD_of_A p₀ hpA, memF_of_L p₀ hpL⟩
        q₀ ⟨memD_of_A q₀ hqA, memF_of_L q₀ hqL⟩ her
      exact congrArg Subtype.val (hc₁'.trans (hfeq.trans hc₂'.symm))
    · -- 7. Center mem
      rw [forall_dom_iff]
      intro p₀ hpA hpL
      rw [forall_vf1_iff]
      intro c hcC
      obtain ⟨hpDL, rfl⟩ := (hC_at p₀ c).mp hcC
      have hmem : Sum.elim a (mixedValues (Section5.replace j p₀ (F.center p₀))) ∈ L :=
        memL_of_F _ (F.center_mem p₀ hpDL)
      have hmv : mixedValues (Section5.replace j p₀ (F.center p₀)) =
          Sum.elim (fun i => if i = j then (![(F.center p₀).val] : Fin 1 → M) 0
              else mixedValues p₀ (.inl i))
            (mixedValues p₀ ∘ Sum.inr) := by
        funext u
        rcases u with i | m
        · by_cases hij : i = j
          · subst hij; simp [mixedValues, vfValues, Section5.replace]
          · simp [mixedValues, vfValues, Section5.replace, hij]
        · rfl
      rwa [hmv] at hmem
  refine ⟨hkr, L, hL, C, hC, hval, ?_⟩
  obtain ⟨_, F', hF'_car, hF'_graph⟩ := instantiateCent hc hkr j i_rv hL hC hA a
    (subset_dclWith S_base a) D₁ hD₁ hval
  rw [← hF'_car]
  have heta_eq (p₀ : D₁) :
      F.toFocusGeometry.eta (p₀.val : Section5.Point (M := M) k r) =
        F'.toFocusGeometry.eta (p₀.val : Section5.Point (M := M) k r) := by
    let pt : Section5.Point (M := M) k r := p₀.val
    have hg : Sum.elim a (Sum.elim (mixedValues pt)
        (mixedValues (F'.toFocusGeometry.eta pt))) ∈ centStepGraph j L C A :=
      (hF'_graph p₀ (F'.toFocusGeometry.eta pt)).mp rfl
    rcases hg.2.2.2 with ⟨hpL, w, hw, hwC, hvf, hrv⟩ | ⟨hpL, hid⟩
    · have hpFL : pt ∈ F.locus := memF_of_L pt hpL
      let c : VF M := ⟨w 0, hw 0⟩
      have hwc : ![c.val] = w := by funext i; fin_cases i; rfl
      rw [← hwc] at hwC
      have hce : c = F.center pt := ((hC_at pt c).mp hwC).2
      have heF : F.toFocusGeometry.eta pt =
          Section5.replace j pt (pt.1 j - F.center pt) := ite_eq_left hpFL
      rw [heF, ← hce]
      refine Prod.ext (funext fun i => Subtype.ext ?_)
        (funext fun m => Subtype.ext (hrv m).symm)
      have hvfi : ((F'.toFocusGeometry.eta pt).1 i).val =
          if i = j then vfSubRaw (pt.1 j).val c.val else (pt.1 i).val := hvf i
      by_cases hij : i = j
      · subst hij
        simp only [ite_true] at hvfi
        simpa only [Section5.replace, Function.update_self] using
          (vfSubRaw_eq (pt.1 i) c).symm.trans hvfi.symm
      · simp only [hij, ite_false] at hvfi
        simpa only [Section5.replace, Function.update_of_ne hij] using hvfi.symm
    · have hpFL : pt ∉ F.locus := fun h => hpL (memL_of_F pt h)
      have heF : F.toFocusGeometry.eta pt = pt := ite_eq_right hpFL
      rw [heF]
      exact (mixedValues_injective (funext hid)).symm
  ext q₀
  constructor
  · rintro ⟨p₀, hpq⟩
    refine ⟨p₀, ?_⟩
    change F.toFocusGeometry.eta p₀.val = q₀
    change F'.toFocusGeometry.eta p₀.val = q₀ at hpq
    exact (heta_eq p₀).trans hpq
  · rintro ⟨p₀, hpq⟩
    refine ⟨p₀, ?_⟩
    change F'.toFocusGeometry.eta p₀.val = q₀
    change F.toFocusGeometry.eta p₀.val = q₀ at hpq
    exact (heta_eq p₀).symm.trans hpq

end StageAndSteps

section Recipes

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Recipe over `S_base` for a single primitive step (regularization or centripetal). -/
inductive StepRecipe (S_base : Set M) (l k : ℕ) : ℕ → ℕ → Type where
  | reg (r : ℕ) : StepRecipe S_base l k r (k + r)
  | cent {r : ℕ} (hkr : k ≤ r) (j : Fin k) (i_rv : Fin r)
      (L : RawStage M l k r) (hL : S_base.Definable LRV L)
      (C : Set (Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ Fin 1) → M)) (hC : S_base.Definable LRV C) :
      StepRecipe S_base l k r r

namespace StepRecipe

def graph {S_base : Set M} {l k r₁ r₂ : ℕ} :
    StepRecipe S_base l k r₁ r₂ → RawStage M l k r₁ → RawTrans M l k r₁ r₂
  | .reg _, A => regStepGraph A
  | .cent _ j _ L _ C _, A => centStepGraph j L C A

def nextStage {S_base : Set M} {l k r₁ r₂ : ℕ} (s : StepRecipe S_base l k r₁ r₂)
    (A : RawStage M l k r₁) : RawStage M l k r₂ :=
  imageStage (s.graph A)

def valid {S_base : Set M} {l k r₁ r₂ : ℕ} :
    StepRecipe S_base l k r₁ r₂ → RawStage M l k r₁ → Set (Fin l → M)
  | .reg _, _ => Set.univ
  | .cent hkr j i_rv L _ C _, A => centValid hkr j i_rv L C A

theorem graph_definable
    {S_base : Set M} {l k r₁ r₂ : ℕ} (s : StepRecipe S_base l k r₁ r₂)
    {A : RawStage M l k r₁} (hA : S_base.Definable LRV A) :
    S_base.Definable LRV (s.graph A) := by
  cases s with
  | reg => exact regStepGraph_definable hA
  | cent _ j _ _ hL _ hC => exact centStepGraph_definable j hL hC hA

theorem nextStage_definable
    {S_base : Set M} {l k r₁ r₂ : ℕ} (s : StepRecipe S_base l k r₁ r₂)
    {A : RawStage M l k r₁} (hA : S_base.Definable LRV A) :
    S_base.Definable LRV (s.nextStage A) :=
  imageStage_definable (s.graph_definable hA)

theorem valid_definable {S_base : Set M} {l k r₁ r₂ : ℕ} (s : StepRecipe S_base l k r₁ r₂)
    {A : RawStage M l k r₁} (hA : S_base.Definable LRV A) :
    S_base.Definable LRV (s.valid A) := by
  cases s with
  | reg => exact Set.definable_univ
  | cent hkr j i_rv _ hL _ hC => exact centValid_definable hkr j i_rv hL hC hA

end StepRecipe

/-- Recipe over `S_base` for a finite chain of special transformations. -/
inductive ChainRecipe (S_base : Set M) (l k : ℕ) : ℕ → ℕ → Type where
  | nil (r : ℕ) : ChainRecipe S_base l k r r
  | cons {r₁ r₂ r₃ : ℕ} (step : StepRecipe S_base l k r₁ r₂)
      (tail : ChainRecipe S_base l k r₂ r₃) : ChainRecipe S_base l k r₁ r₃

namespace ChainRecipe

/-- Tracked RV coordinate index through a `ChainRecipe`, matching `PaperI.Section2.chainRvIndex`. -/
def rvIndex {S_base : Set M} {l k : ℕ} :
    {r₁ r₂ : ℕ} → ChainRecipe S_base l k r₁ r₂ → Fin r₁ → Fin r₂
  | _, _, .nil _ => id
  | _, _, .cons (.reg _) tail => fun i => tail.rvIndex (Fin.natAdd k i)
  | _, _, .cons (.cent _ _ _ _ _ _ _) tail => fun i => tail.rvIndex i

def finalStage {S_base : Set M} {l k : ℕ} :
    {r₁ r₂ : ℕ} → ChainRecipe S_base l k r₁ r₂ → RawStage M l k r₁ → RawStage M l k r₂
  | _, _, .nil _, A => A
  | _, _, .cons step tail, A => tail.finalStage (step.nextStage A)

def chainValid {S_base : Set M} {l k : ℕ} :
    {r₁ r₂ : ℕ} → ChainRecipe S_base l k r₁ r₂ → RawStage M l k r₁ → Set (Fin l → M)
  | _, _, .nil _, _ => Set.univ
  | _, _, .cons step tail, A => step.valid A ∩ tail.chainValid (step.nextStage A)

def chainGraph {S_base : Set M} {l k : ℕ} :
    {r₁ r₂ : ℕ} → ChainRecipe S_base l k r₁ r₂ → RawStage M l k r₁ → RawTrans M l k r₁ r₂
  | _, _, .nil _, A => idStepGraph A
  | _, _, .cons step tail, A =>
      parameterRelationComp (step.graph A) (tail.chainGraph (step.nextStage A))

theorem finalStage_definable
    {S_base : Set M} {l k r₁ r₂ : ℕ} (θ : ChainRecipe S_base l k r₁ r₂)
    {A : RawStage M l k r₁} (hA : S_base.Definable LRV A) :
    S_base.Definable LRV (θ.finalStage A) := by
  induction θ with
  | nil => exact hA
  | cons step tail ih => exact ih (step.nextStage_definable hA)

theorem chainValid_definable
    {S_base : Set M} {l k r₁ r₂ : ℕ} (θ : ChainRecipe S_base l k r₁ r₂)
    {A : RawStage M l k r₁} (hA : S_base.Definable LRV A) :
    S_base.Definable LRV (θ.chainValid A) := by
  induction θ with
  | nil => exact Set.definable_univ
  | cons step tail ih =>
      exact (step.valid_definable hA).inter (ih (step.nextStage_definable hA))

theorem chainGraph_definable
    {S_base : Set M} {l k r₁ r₂ : ℕ} (θ : ChainRecipe S_base l k r₁ r₂)
    {A : RawStage M l k r₁} (hA : S_base.Definable LRV A) :
    S_base.Definable LRV (θ.chainGraph A) := by
  induction θ with
  | nil => exact idStepGraph_definable hA
  | cons step tail ih =>
      exact parameterRelationComp_definable _ _ (step.graph_definable hA)
        (ih (step.nextStage_definable hA))

/-- Raw flat stage `A^♭ = canonical '' B` produced after the final regularization of a resolution
recipe starting from `A₀` (representing `canonicalImage X_p`). -/
def flatStage {S_base : Set M} {l k r₀ r_end : ℕ}
    (θ : ChainRecipe S_base l k (k + r₀) r_end) (A₀ : RawStage M l k (k + r₀)) :
    RawStage M l k (k + r_end) :=
  regNextStage (θ.finalStage A₀)

theorem flatStage_definable
    {S_base : Set M} {l k r₀ r_end : ℕ} (θ : ChainRecipe S_base l k (k + r₀) r_end)
    {A₀ : RawStage M l k (k + r₀)} (hA₀ : S_base.Definable LRV A₀) :
    S_base.Definable LRV (θ.flatStage A₀) :=
  regNextStage_definable (θ.finalStage_definable hA₀)

/-- Parameter locus on which `θ` defines a valid `Resolution` (including RV-pullback of `A^♭`). -/
def validResolutionLocus {S_base : Set M} {l k r₀ r_end : ℕ}
    (θ : ChainRecipe S_base l k (k + r₀) r_end) (A₀ : RawStage M l k (k + r₀)) :
    Set (Fin l → M) :=
  θ.chainValid A₀ ∩ rvPullbackLocus (θ.flatStage A₀)

theorem validResolutionLocus_definable
    {S_base : Set M} {l k r₀ r_end : ℕ} (θ : ChainRecipe S_base l k (k + r₀) r_end)
    {A₀ : RawStage M l k (k + r₀)} (hA₀ : S_base.Definable LRV A₀) :
    S_base.Definable LRV (θ.validResolutionLocus A₀) :=
  (θ.chainValid_definable hA₀).inter
    (rvPullbackLocus_definable (θ.flatStage_definable hA₀))

/-- Raw transition graph of `Res.toMap : canonicalImage X_p → canonicalImage Res.B`. -/
def resMapGraph {S_base : Set M} {l k r₀ r_end : ℕ}
    (θ : ChainRecipe S_base l k (k + r₀) r_end) (A₀ : RawStage M l k (k + r₀)) :
    RawTrans M l k (k + r₀) (k + r_end) :=
  parameterRelationComp (θ.chainGraph A₀) (regStepGraph (θ.finalStage A₀))

theorem resMapGraph_definable
    {S_base : Set M} {l k r₀ r_end : ℕ} (θ : ChainRecipe S_base l k (k + r₀) r_end)
    {A₀ : RawStage M l k (k + r₀)} (hA₀ : S_base.Definable LRV A₀) :
    S_base.Definable LRV (θ.resMapGraph A₀) :=
  parameterRelationComp_definable _ _ (θ.chainGraph_definable hA₀)
    (regStepGraph_definable (θ.finalStage_definable hA₀))

/-- Raw mixed set `(Fin l ⊕ Fin (k + r_end) → M)` whose `Section8.rvFibre` at `p` is `Res.labels`. -/
def labelsRaw {S_base : Set M} {l k r₀ r_end : ℕ}
    (θ : ChainRecipe S_base l k (k + r₀) r_end) (A₀ : RawStage M l k (k + r₀)) :
    Set (Fin l ⊕ Fin (k + r_end) → M) :=
  {z | ∃ y : Fin k → M, y ∈ vfRawUniverse (M := M) k ∧
    Sum.elim (z ∘ Sum.inl) (Sum.elim y (z ∘ Sum.inr)) ∈ θ.flatStage A₀}

theorem labelsRaw_definable
    {S_base : Set M} {l k r₀ r_end : ℕ} (θ : ChainRecipe S_base l k (k + r₀) r_end)
    {A₀ : RawStage M l k (k + r₀)} (hA₀ : S_base.Definable LRV A₀) :
    S_base.Definable LRV (θ.labelsRaw A₀) := by
  apply definable_exists
  let W := (Fin l ⊕ Fin (k + r_end)) ⊕ Fin k
  have hY : S_base.Definable LRV {w : W → M | w ∘ Sum.inr ∈ vfRawUniverse (M := M) k} :=
    (vfRawUniverse_definable S_base k).preimage_comp (Sum.inr : _ → W)
  have hMap : S_base.DefinableMap LRV (fun w : W → M =>
      Sum.elim (fun i => w (.inl (.inl i)))
        (Sum.elim (w ∘ Sum.inr) (fun m => w (.inl (.inr m))))) := by
    rintro (i | (j | m)) <;> exact Set.DefinableFun.proj LRV
  exact definable_and hY ((θ.flatStage_definable hA₀).preimage_map hMap)

/-- Instantiate a valid `ChainRecipe` at parameter `a` starting from any `D₁ : Section5.DefSet R k r₁`
with `Section5.carrier D₁ = stageCarrier A₁ a`. -/
theorem instantiateChain (hc : CanonicalStructure.IsCanonical (M := M))
    {S_base R : Set M} {l k r₁ r₂ : ℕ} (θ : ChainRecipe S_base l k r₁ r₂)
    {A₁ : RawStage M l k r₁} (hA₁ : S_base.Definable LRV A₁)
    (a : Fin l → M) (hR : S_base ∪ Set.range a ⊆ R)
    (D₁ : Section5.DefSet R k r₁) (hD₁ : Section5.carrier D₁ = stageCarrier A₁ a)
    (hval : a ∈ θ.chainValid A₁) :
    ∃ (B : Section5.DefSet R k r₂) (bij : SpecialBij D₁ B),
      Section5.carrier B = stageCarrier (θ.finalStage A₁) a ∧
      chainRvIndex bij.chain = θ.rvIndex ∧
      ∀ (p₀ : D₁) (q₀ : Section5.Point (M := M) k r₂),
        (bij.chain.toMap p₀).val = q₀ ↔
          Sum.elim a (Sum.elim (mixedValues p₀.val) (mixedValues q₀)) ∈ θ.chainGraph A₁ := by
  induction θ with
  | nil =>
    refine ⟨D₁, ⟨.nil D₁, trivial⟩, hD₁, rfl, ?_⟩
    intro p₀ q₀
    change p₀.val = q₀ ↔
      Sum.elim a (Sum.elim (mixedValues p₀.val) (mixedValues q₀)) ∈ idStepGraph A₁
    rw [mem_idStepGraph_iff]
    exact ⟨fun h => ⟨hD₁ ▸ p₀.property, h.symm⟩, fun h => h.2.symm⟩
  | @cons r₁ r_mid r₃ step tail ih =>
    obtain ⟨hval_step, hval_tail⟩ := hval
    cases step with
    | reg =>
      let D_mid := Section5.canonicalImage D₁
      have hD_mid : Section5.carrier D_mid = stageCarrier (regNextStage A₁) a := by
        rw [Section5.canonicalImage_carrier, stageCarrier_regNextStage, hD₁]
      obtain ⟨B, bij_tail, hB, hrv_tail, hgr_tail⟩ :=
        ih (regNextStage_definable hA₁) D_mid hD_mid hval_tail
      refine ⟨B, ⟨.cons (.canonical D₁) bij_tail.chain, bij_tail.regularized⟩, hB, ?_, ?_⟩
      · funext i
        change chainRvIndex bij_tail.chain (Fin.natAdd k i) = tail.rvIndex (Fin.natAdd k i)
        rw [hrv_tail]
      · intro p₀ q₀
        let p_mid : D_mid := (Section5.Primitive.canonical D₁).toMap p₀
        change (bij_tail.chain.toMap p_mid).val = q₀ ↔
          ∃ y : Fin k ⊕ Fin (k + r₁) → M,
            Sum.elim a (Sum.elim (mixedValues p₀.val) y) ∈ regStepGraph A₁ ∧
            Sum.elim a (Sum.elim y (mixedValues q₀)) ∈ tail.chainGraph (regNextStage A₁)
        rw [hgr_tail p_mid q₀]
        constructor
        · intro htail
          refine ⟨mixedValues p_mid.val, ?_, htail⟩
          exact (mem_regStepGraph_iff A₁ a p₀.val p_mid.val).mpr ⟨hD₁ ▸ p₀.property, rfl⟩
        · rintro ⟨y, hpy, hyq⟩
          have hyDom : y ∈ Dom M k (k + r₁) := hpy.2.1
          let q_mid := (rawMixedSpace (M := M) k (k + r₁)).decode ⟨y, hyDom⟩
          have hq_mid : mixedValues q_mid = y := mixedValues_decode ⟨y, hyDom⟩
          rw [← hq_mid] at hpy hyq
          have heq : q_mid = p_mid.val := ((mem_regStepGraph_iff A₁ a p₀.val q_mid).mp hpy).2
          rwa [heq] at hyq
    | cent hkr j i_rv L hL C hC =>
      obtain ⟨hReg₁, F, hF_car, hF_gr⟩ :=
        instantiateCent hc hkr j i_rv hL hC hA₁ a hR D₁ hD₁ hval_step
      let D_mid := F.etaImage
      obtain ⟨B, bij_tail, hB, hrv_tail, hgr_tail⟩ :=
        ih (imageStage_definable (centStepGraph_definable j hL hC hA₁)) D_mid hF_car hval_tail
      refine ⟨B, ⟨.cons (.centripetal F) bij_tail.chain, ⟨hReg₁, bij_tail.regularized⟩⟩,
        hB, ?_, ?_⟩
      · funext i
        change chainRvIndex bij_tail.chain i = tail.rvIndex i
        rw [hrv_tail]
      · intro p₀ q₀
        let p_mid : D_mid := (Section5.Primitive.centripetal F).toMap p₀
        change (bij_tail.chain.toMap p_mid).val = q₀ ↔
          ∃ y : Fin k ⊕ Fin r₁ → M,
            Sum.elim a (Sum.elim (mixedValues p₀.val) y) ∈ centStepGraph j L C A₁ ∧
            Sum.elim a (Sum.elim y (mixedValues q₀)) ∈
              tail.chainGraph (imageStage (centStepGraph j L C A₁))
        rw [hgr_tail p_mid q₀]
        constructor
        · intro htail
          refine ⟨mixedValues p_mid.val, ?_, htail⟩
          exact (hF_gr p₀ p_mid.val).mp rfl
        · rintro ⟨y, hpy, hyq⟩
          have hyDom : y ∈ Dom M k r₁ := hpy.2.1
          let q_mid := (rawMixedSpace (M := M) k r₁).decode ⟨y, hyDom⟩
          have hq_mid : mixedValues q_mid = y := mixedValues_decode ⟨y, hyDom⟩
          rw [← hq_mid] at hpy hyq
          have heq : p_mid.val = q_mid := (hF_gr p₀ q_mid).mpr hpy
          rwa [← heq] at hyq

/-- **Instantiation of a resolution recipe** at parameter `p_param : Fin l → VF M` over any
parameter set `R ⊇ S_base ∪ Set.range (vfTup p_param)`. -/
theorem instantiateResolution (hc : CanonicalStructure.IsCanonical (M := M))
    {S_base R : Set M} {l k r₀ r_end : ℕ}
    (θ : ChainRecipe S_base l k (k + r₀) r_end)
    {A₀ : RawStage M l k (k + r₀)} (hA₀ : S_base.Definable LRV A₀)
    (p_param : Fin l → VF M) (hR : S_base ∪ Set.range (vfTup p_param) ⊆ R)
    (X_p : Section5.DefSet R k r₀)
    (hX_p : Section5.carrier (Section5.canonicalImage X_p) = stageCarrier A₀ (vfTup p_param))
    (hval : vfTup p_param ∈ θ.validResolutionLocus A₀) :
    ∃ (B : Section5.DefSet R k r_end) (bij : SpecialBij (Section5.canonicalImage X_p) B)
      (pb : IsRVPullback (Section5.carrier (Section5.canonicalImage B))),
      let Res : Resolution X_p := ⟨r_end, B, bij, pb⟩
      chainRvIndex bij.chain = θ.rvIndex ∧
      Res.labels = SpecialTransformations.Section8.rvFibre (θ.labelsRaw A₀) p_param ∧
      ∀ (q₀ : Section5.canonicalImage X_p) (q : Section5.Point (M := M) k (k + r_end)),
        (Res.toMap q₀).val = q ↔
          Sum.elim (vfTup p_param) (Sum.elim (mixedValues q₀.val) (mixedValues q)) ∈
            θ.resMapGraph A₀ := by
  obtain ⟨hchain_val, hpb_val⟩ := hval
  obtain ⟨B, bij, hB_car, hrv_idx, hchain_gr⟩ :=
    θ.instantiateChain hc hA₀ (vfTup p_param) hR (Section5.canonicalImage X_p) hX_p hchain_val
  have hflat_car : Section5.carrier (Section5.canonicalImage B) =
      stageCarrier (θ.flatStage A₀) (vfTup p_param) := by
    rw [Section5.canonicalImage_carrier, hB_car]
    exact (stageCarrier_regNextStage (θ.finalStage A₀) (vfTup p_param)).symm
  have hpb : IsRVPullback (Section5.carrier (Section5.canonicalImage B)) := by
    rw [isRVPullback_iff_section5, hflat_car]
    exact (mem_rvPullbackLocus_iff (θ.flatStage A₀) (vfTup p_param)).mp hpb_val
  refine ⟨B, bij, hpb, hrv_idx, ?_, ?_⟩
  · -- Labels equality
    ext u
    change u ∈ Prod.snd '' Section5.carrier (Section5.canonicalImage B) ↔
      ∃ y : Fin k → M, y ∈ vfRawUniverse (M := M) k ∧
        Sum.elim (vfValues p_param) (Sum.elim y (rvValues u)) ∈ θ.flatStage A₀
    rw [hflat_car]
    constructor
    · rintro ⟨⟨v, u'⟩, hvu, rfl⟩
      exact ⟨vfValues v, fun i => (v i).property, hvu⟩
    · rintro ⟨y, hy, hyu⟩
      let v : Fin k → VF M := fun i => ⟨y i, hy i⟩
      have hvu : (v, u) ∈ stageCarrier (θ.flatStage A₀) (vfTup p_param) := hyu
      exact ⟨(v, u), hvu, rfl⟩
  · -- `Res.toMap` graph characterization
    intro q₀ q
    change (Section5.canonical (bij.chain.toMap q₀).val) = q ↔
      ∃ y : Fin k ⊕ Fin r_end → M,
        Sum.elim (vfTup p_param) (Sum.elim (mixedValues q₀.val) y) ∈ θ.chainGraph A₀ ∧
        Sum.elim (vfTup p_param) (Sum.elim y (mixedValues q)) ∈ regStepGraph (θ.finalStage A₀)
    constructor
    · intro hq
      rw [← hq]
      let q_mid := bij.chain.toMap q₀
      refine ⟨mixedValues q_mid.val, (hchain_gr q₀ q_mid.val).mp rfl, ?_⟩
      exact (mem_regStepGraph_iff (θ.finalStage A₀) (vfTup p_param) q_mid.val
        (Section5.canonical q_mid.val)).mpr ⟨hB_car ▸ q_mid.property, rfl⟩
    · rintro ⟨y, hq₀y, hyq⟩
      have hyDom : y ∈ Dom M k r_end := hyq.1
      let q_mid := (rawMixedSpace (M := M) k r_end).decode ⟨y, hyDom⟩
      have hq_mid : mixedValues q_mid = y := mixedValues_decode ⟨y, hyDom⟩
      rw [← hq_mid] at hq₀y hyq
      have hmid_eq : (bij.chain.toMap q₀).val = q_mid := (hchain_gr q₀ q_mid).mpr hq₀y
      have hcan_eq : q = Section5.canonical q_mid :=
        ((mem_regStepGraph_iff (θ.finalStage A₀) (vfTup p_param) q_mid q).mp hyq).2
      rw [hmid_eq, hcan_eq]

private def focusJ {R : Set M} {k r : ℕ} {D : Section5.DefSet R k r} {j : Fin k} {i_rv : Fin r}
    (_ : Section5.Focus D j i_rv) : Fin k := j

private def focusI {R : Set M} {k r : ℕ} {D : Section5.DefSet R k r} {j : Fin k} {i_rv : Fin r}
    (_ : Section5.Focus D j i_rv) : Fin r := i_rv

/-- Promote any `SpecialBij` chain over `dclWith S_base a` to a `ChainRecipe` valid at `a`. -/
theorem promoteChain (hc : CanonicalStructure.IsCanonical (M := M))
    {S_base : Set M} {l k r₁ r₂ : ℕ} (a : Fin l → M)
    {A₁ : RawStage M l k r₁} (hA₁ : S_base.Definable LRV A₁)
    {D₁ : Section5.DefSet (dclWith S_base a) k r₁}
    {D₂ : Section5.DefSet (dclWith S_base a) k r₂}
    (hD₁ : Section5.carrier D₁ = stageCarrier A₁ a)
    (c : Section5.Chain (dclWith S_base a) k D₁ D₂)
    (hreg : chainCentripetalRegularized c) :
    ∃ θ : ChainRecipe S_base l k r₁ r₂,
      a ∈ θ.chainValid A₁ ∧ stageCarrier (θ.finalStage A₁) a = Section5.carrier D₂ := by
  induction c with
  | nil =>
    exact ⟨.nil _, Set.mem_univ _, hD₁.symm⟩
  | @cons r_a r_b r_c X' Y' Z' step tail ih =>
    cases step with
    | canonical =>
      have hNext_car : Section5.carrier (Section5.canonicalImage X') =
          stageCarrier (regNextStage A₁) a := by
        rw [Section5.canonicalImage_carrier, stageCarrier_regNextStage, hD₁]
      obtain ⟨tailRecipe, hval_tail, hfin_tail⟩ :=
        ih (regNextStage_definable hA₁) hNext_car hreg
      exact ⟨.cons (.reg _) tailRecipe, Set.mem_inter (Set.mem_univ _) hval_tail, hfin_tail⟩
    | centripetal F =>
      obtain ⟨hReg₁, hreg_tail⟩ := hreg
      obtain ⟨hkr, L, hL, C, hC, hval_step, hNext_car⟩ :=
        promoteCent hc a hA₁ hD₁ hReg₁ F
      obtain ⟨tailRecipe, hval_tail, hfin_tail⟩ :=
        ih (imageStage_definable (centStepGraph_definable (focusJ F) hL hC hA₁))
          hNext_car.symm hreg_tail
      exact ⟨.cons (.cent hkr (focusJ F) (focusI F) L hL C hC) tailRecipe,
        Set.mem_inter hval_step hval_tail, hfin_tail⟩

/-- **Promotion of a resolution**: any `Res₀ : Resolution X_p` over `dclWith S_base (vfTup p_param)`
promotes to a `ChainRecipe` over `S_base` valid at `vfTup p_param`. -/
theorem promoteResolution (hc : CanonicalStructure.IsCanonical (M := M))
    {S_base : Set M} {l k r₀ : ℕ} (p_param : Fin l → VF M)
    {A₀ : RawStage M l k (k + r₀)} (hA₀ : S_base.Definable LRV A₀)
    {X_p : Section5.DefSet (dclWith S_base (vfTup p_param)) k r₀}
    (hX_p : Section5.carrier (Section5.canonicalImage X_p) = stageCarrier A₀ (vfTup p_param))
    (Res₀ : Resolution X_p) :
    ∃ θ : ChainRecipe S_base l k (k + r₀) Res₀.l,
      vfTup p_param ∈ θ.validResolutionLocus A₀ := by
  obtain ⟨θ, hval, hfin⟩ :=
    promoteChain hc (vfTup p_param) hA₀ hX_p Res₀.chain.chain Res₀.chain.regularized
  refine ⟨θ, hval, ?_⟩
  apply (mem_rvPullbackLocus_iff (θ.flatStage A₀) (vfTup p_param)).mpr
  change Section5.IsRVPullback (stageCarrier (regNextStage (θ.finalStage A₀)) (vfTup p_param))
  rw [stageCarrier_regNextStage, hfin, ← Section5.canonicalImage_carrier]
  exact (isRVPullback_iff_section5 _).mp Res₀.pullback

end ChainRecipe

end Recipes

end Lemma59Recipes

end SpecializingHK.PaperII.Section5
