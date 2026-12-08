import SpecializingHK.PaperI.Section4.ResolutionCert
import SpecializingHK.PaperI.Section4.Extraction

/-!
# Paper I, Lemma 4.12 at a henselian realization: coded resolutions

Over a henselian realization `R` with base `𝕄 = R.S.base`, every object `𝐀` of `μVF[k]_𝕄`
given by a quantifier-free code at parameters in `𝕄` has a coded resolution. The code records
a presentation and a resolution `T` from Section 2, Fact 2.10. Its certificate holds in
`𝕌` by construction and transfers to `𝕄` by Fact 3.2 and Lemma 3.3. The contraction code
defines the contraction `𝐔_T` of Section 2, with `∫₊^μ [𝐀] = [𝐔_T] / μI_sp`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

-- Use the certificate's actual formulas and the common-parameter extraction helper.
open Lean Elab Command in
local elab "open_resolution_internals" : command => do
  let cert := mkPrivateNameCore `SpecializingHK.PaperI.Section4.ResolutionCert
    `SpecializingHK.PaperI.Section4.ResolutionCode
  let extraction := mkPrivateNameCore `SpecializingHK.PaperI.Section4.Extraction
    `SpecializingHK.PaperI.Section4
  let pointed := mkPrivateNameCore `SpecializingHK.PaperI.Section2.Logic.PointedRV
    `SpecializingHK.PaperI.Section2
  let decls : List OpenDecl := [.simple cert [], .simple extraction [], .simple pointed [] ]
  modifyScope fun scope => { scope with openDecls := decls ++ scope.openDecls }

open_resolution_internals

open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3
open SpecialTransformations.Section4
open SpecialTransformations.Section9 (rawSpecialSet)
open SpecialTransformations.Milestone0.Transfer

private abbrev StageVars (P : Type) (k m : ℕ) := P ⊕ (Fin k ⊕ Fin m)

private abbrev Point (R : HenRealization) (k m : ℕ) :=
  SpecialTransformations.Section5.Point (M := R.M) k m

private abbrev SpecialSet (R : HenRealization) (k m : ℕ) :=
  SpecialTransformations.Section5.DefSet (R.S.base : Set R.M) k m

open SpecialTransformations.Section5 (carrier canonical canonicalImage canonicalImage_carrier
  canonical_new canonical_old rv Focus FocusGeometry Chain Primitive erase replace)

/-! ## Sorted formulas in the ambient model -/

private theorem holds_and {M α : Type} [LRV.Structure M] {ϖ : M}
    (f g : LRVpt.Formula α) (a : α → M) :
    Holds ϖ (f ⊓ g) a ↔ Holds ϖ f a ∧ Holds ϖ g a :=
  Formula.realize_inf

private theorem holds_or {M α : Type} [LRV.Structure M] {ϖ : M}
    (f g : LRVpt.Formula α) (a : α → M) :
    Holds ϖ (f ⊔ g) a ↔ Holds ϖ f a ∨ Holds ϖ g a :=
  Formula.realize_sup

private theorem holds_not {M α : Type} [LRV.Structure M] {ϖ : M}
    (f : LRVpt.Formula α) (a : α → M) : Holds ϖ (∼f) a ↔ ¬ Holds ϖ f a :=
  Formula.realize_not

private theorem holds_imp {M α : Type} [LRV.Structure M] {ϖ : M}
    (f g : LRVpt.Formula α) (a : α → M) :
    Holds ϖ (f.imp g) a ↔ (Holds ϖ f a → Holds ϖ g a) :=
  Formula.realize_imp

private theorem holds_iff {M α : Type} [LRV.Structure M] {ϖ : M}
    (f g : LRVpt.Formula α) (a : α → M) :
    Holds ϖ (f.iff g) a ↔ (Holds ϖ f a ↔ Holds ϖ g a) :=
  Formula.realize_iff

private theorem holds_iInf {M α ι : Type} [LRV.Structure M] [Finite ι] {ϖ : M}
    (f : ι → LRVpt.Formula α) (a : α → M) :
    Holds ϖ (Formula.iInf f) a ↔ ∀ i, Holds ϖ (f i) a :=
  Formula.realize_iInf

private theorem holds_relabel {M α β : Type} [LRV.Structure M] {ϖ : M}
    (f : LRVpt.Formula α) (g : α → β) (a : β → M) :
    Holds ϖ (f.relabel g) a ↔ Holds ϖ f (a ∘ g) :=
  Formula.realize_relabel

private def termValue (R : HenRealization) {α : Type} (a : α → R.M)
    (t : LRVpt.Term α) : R.M :=
  t.realize (M := Section2.Pointed R.M R.ϖ) (Section2.Pointed.mk R.ϖ ∘ a)

private theorem holds_eq {R : HenRealization} {α : Type}
    (u v : LRVpt.Term α) (a : α → R.M) :
    Holds R.ϖ (u.equal v) a ↔ termValue R a u = termValue R a v :=
  Formula.realize_equal

private theorem term_var (R : HenRealization) {α : Type} (a : α → R.M) (i : α) :
    termValue R a (Term.var i) = a i :=
  rfl

private theorem term_nullary (R : HenRealization) {α : Type} (a : α → R.M)
    (f : LRV.Functions 0) :
    termValue R a (Term.func (Sum.inl f) Fin.elim0) = Structure.funMap f Fin.elim0 := by
  unfold termValue
  rw [Term.realize_func]
  change Structure.funMap f (fun j : Fin 0 =>
    (Fin.elim0 j : LRVpt.Term α).realize (M := Section2.Pointed R.M R.ϖ)
      (Section2.Pointed.mk R.ϖ ∘ a)) = _
  exact congrArg (Structure.funMap f) (funext fun j => j.elim0)

private theorem term_rv (R : HenRealization) {α : Type} (a : α → R.M) (t : LRVpt.Term α) :
    termValue R a (PtTerm.rv t) = iRv (termValue R a t) :=
  realize_ptRv (Section2.Pointed.mk R.ϖ ∘ a) t

private theorem term_sub (R : HenRealization) {α : Type} (a : α → R.M) (s t : LRVpt.Term α) :
    termValue R a (PtTerm.vfSub s t) = iVFAdd (termValue R a s) (iVFNeg (termValue R a t)) :=
  realize_ptVFSub (Section2.Pointed.mk R.ϖ ∘ a) s t

private theorem term_mul (R : HenRealization) {α : Type} (a : α → R.M) (s t : LRVpt.Term α) :
    termValue R a (rvMulTerm s t) = iRVMul (termValue R a s) (termValue R a t) :=
  Term.realize_functions_apply₂ (L := LRVpt) (f := Sum.inl Fn.rvMul)
    (v := Section2.Pointed.mk R.ϖ ∘ a)

private def sortedEquiv (R : HenRealization) (n m : ℕ) :
    Point R n m ≃ {a : Fin n ⊕ Fin m → R.M // IsSorted a} where
  toFun x := ⟨mixedValues x, ⟨fun i => (x.1 i).property, fun i => (x.2 i).property⟩⟩
  invFun a := (fun i => ⟨a.val (.inl i), a.property.1 i⟩,
    fun i => ⟨a.val (.inr i), a.property.2 i⟩)
  left_inv _ := rfl
  right_inv a := Subtype.ext (Sum.elim_comp_inl_inr a.val)

private theorem holds_all_point {R : HenRealization} {P : Type} {n m : ℕ}
    (f : LRVpt.Formula (StageVars P n m)) (a : P → R.M) :
    Holds R.ϖ (allT f) a ↔ ∀ x : Point R n m, Holds R.ϖ f (Sum.elim a (mixedValues x)) := by
  rw [holds_allT]
  refine ⟨fun h x => h _ ((sortedEquiv R n m) x).property, ?_⟩
  intro h x hx
  have he := congrArg Subtype.val ((sortedEquiv R n m).apply_symm_apply ⟨x, hx⟩)
  have hh := h ((sortedEquiv R n m).symm ⟨x, hx⟩)
  change mixedValues ((sortedEquiv R n m).symm ⟨x, hx⟩) = x at he
  rwa [he] at hh

private theorem holds_unique_point {R : HenRealization} {P : Type} {n m : ℕ}
    (f : LRVpt.Formula (StageVars P n m)) (a : P → R.M) :
    Holds R.ϖ (exUniqueT f) a ↔
      ∃! x : Point R n m, Holds R.ϖ f (Sum.elim a (mixedValues x)) := by
  rw [holds_exUniqueT]
  exact (sortedEquiv R n m).existsUnique_congr (fun _ => Iff.rfl) |>.symm

/-! ## Extending the original parameter tuple -/

private def leftParams {p q p' q' : ℕ} : Fin p ⊕ Fin q → Fin (p + p') ⊕ Fin (q + q') :=
  Sum.map (Fin.castAdd p') (Fin.castAdd q')

private def rightParams {p q p' q' : ℕ} :
    Fin p' ⊕ Fin q' → Fin (p + p') ⊕ Fin (q + q') :=
  Sum.map (Fin.natAdd p) (Fin.natAdd q)

private theorem append_left {M β : Type} {p q p' q' : ℕ} (f : M → β)
    (s : Fin p ⊕ Fin q → M) (s' : Fin p' ⊕ Fin q' → M) :
    (f ∘ appendAssign s s') ∘ leftParams = f ∘ s := by
  funext i
  cases i <;> simp only [leftParams, appendAssign, Sum.map_inl, Sum.map_inr,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Fin.append_left]

private theorem append_right {M β : Type} {p q p' q' : ℕ} (f : M → β)
    (s : Fin p ⊕ Fin q → M) (s' : Fin p' ⊕ Fin q' → M) :
    (f ∘ appendAssign s s') ∘ rightParams = f ∘ s' := by
  funext i
  cases i <;> simp only [rightParams, appendAssign, Sum.map_inl, Sum.map_inr,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Fin.append_right]

private theorem sorted_append {M : Type} [LRV.Structure M] {p q p' q' : ℕ}
    {s : Fin p ⊕ Fin q → M} {s' : Fin p' ⊕ Fin q' → M}
    (hs : IsSorted s) (hs' : IsSorted s') : IsSorted (appendAssign s s') := by
  constructor
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [appendAssign, Sum.elim_inl, Fin.append_left, Function.comp_apply] using hs.1 j
    · simpa only [appendAssign, Sum.elim_inl, Fin.append_right, Function.comp_apply] using hs'.1 j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [appendAssign, Sum.elim_inr, Fin.append_left, Function.comp_apply] using hs.2 j
    · simpa only [appendAssign, Sum.elim_inr, Fin.append_right, Function.comp_apply] using hs'.2 j

private theorem sorted_right {M : Type} [LRV.Structure M] {p q p' q' : ℕ}
    {s : Fin p ⊕ Fin q → M} {s' : Fin p' ⊕ Fin q' → M}
    (h : IsSorted (appendAssign s s')) : IsSorted s' := by
  constructor
  · intro i
    simpa only [appendAssign, Sum.elim_inl, Fin.append_right, Function.comp_apply] using
      h.1 (Fin.natAdd p i)
  · intro i
    simpa only [appendAssign, Sum.elim_inr, Fin.append_right, Function.comp_apply] using
      h.2 (Fin.natAdd q i)

private def liftParams {P Q X : Type} (g : P → Q) : P ⊕ X → Q ⊕ X := Sum.map g id

private theorem lift_assignment {P Q X M : Type} (g : P → Q) (a : Q → M) (x : X → M) :
    Sum.elim a x ∘ liftParams g = Sum.elim (a ∘ g) x :=
  funext fun i => Sum.casesOn i (fun _ => rfl) (fun _ => rfl)

private theorem form_value_relabel {P Q : Type} (L : PointedLocalField)
    (F : FormCode P) (g : P → Q) (v : Q → L.K) :
    (F.relabel g).valueL L v = F.valueL L (v ∘ g) := by
  classical
  change (∑ j : Fin F.r, ((F.pres j).relabel g).valueL L v) =
    ∑ j : Fin F.r, (F.pres j).valueL L (v ∘ g)
  apply Finset.sum_congr rfl
  intro j _
  have h (t : RVLUnit L.carrier) :
      ((F.pres j).relabel g).HoldsL L v t ↔ (F.pres j).HoldsL L (v ∘ g) t := by
    rw [PresCode.HoldsL, PresCode.HoldsL, PresCode.relabel, holds_relabel]
    exact Iff.of_eq (congrArg (Holds L.pt (F.pres j).graph)
      (lift_assignment g v (fun _ => L.rvPt t)))
  rw [PresCode.valueL, PresCode.valueL]
  by_cases h' : ∃! t, (F.pres j).HoldsL L (v ∘ g) t
  · have h'' : ∃! t, ((F.pres j).relabel g).HoldsL L v t :=
      (existsUnique_congr h).mpr h'
    rw [dite_eq_left h', dite_eq_left h'']
    have he := h'.unique ((h _).mp h''.choose_spec.1) h'.choose_spec.1
    rw [he]
    rfl
  · rw [dite_eq_right h', dite_eq_right (fun h'' => h' ((existsUnique_congr h).mp h''))]

private def widenVF {p q p' q' k : ℕ} (A : VFCode p q k) :
    VFCode (p + p') (q + q') k :=
  ⟨A.m, A.dom.relabel (liftParams leftParams), A.form.relabel (liftParams leftParams)⟩

private theorem widenVF_vol {p q p' q' k : ℕ} (A : VFCode p q k) (L : PointedLocalField)
    (b : Fin (p + p') → L.carrier) (c : Fin (q + q') → L.RV) :
    (widenVF A).volL L b c = A.volL L (leftBlock b) (leftBlock c) := by
  have ha : L.assign b c ∘ leftParams = L.assign (leftBlock b) (leftBlock c) :=
    funext fun i => Sum.casesOn i (fun _ => rfl) (fun _ => rfl)
  simp only [VFCode.volL, VFCode.fibreL, VFCode.formL, VFCode.assignL, widenVF,
    holds_relabel, form_value_relabel, lift_assignment, ha]

private theorem widenVF_realizes (R : HenRealization) {p q p' q' k : ℕ}
    (A : VFCode p q k) (s : Fin p ⊕ Fin q → R.base) (s' : Fin p' ⊕ Fin q' → R.base)
    (W : VFCode.Obj R k) (hW : A.Realizes R (Subtype.val ∘ s) W) :
    (widenVF A).Realizes R (Subtype.val ∘ appendAssign s s') W := by
  rcases hW with ⟨hArity, hDom, hForm⟩
  refine ⟨hArity, ?_, ?_⟩
  · simpa only [widenVF, holds_relabel, lift_assignment, append_left] using hDom
  · intro w
    have he (v : Fin k ⊕ Fin A.m → R.M) (u : Fin 1 → R.M) :
        Sum.elim (Sum.elim (Subtype.val ∘ appendAssign s s') v) u ∘
          Sum.map (liftParams leftParams) id = Sum.elim (Sum.elim (Subtype.val ∘ s) v) u := by
      rw [show Sum.map (liftParams leftParams) id = liftParams (liftParams leftParams) from rfl,
        lift_assignment, lift_assignment, append_left]
    obtain ⟨γ, hγ, hprod⟩ := hForm w
    refine ⟨γ, fun j => ?_, hprod⟩
    obtain ⟨t, ht, hpow⟩ := hγ j
    refine ⟨t, fun t' hs' => ?_, hpow⟩
    simp only [widenVF, FormCode.relabel, PresCode.relabel, holds_relabel, he]
    exact ht t' hs'

private theorem widenVF_qf {p q p' q' k : ℕ} (A : VFCode p q k) (hA : A.IsQF) :
    (widenVF (p' := p') (q' := q') A).IsQF :=
  ⟨isQF_relabel hA.1 _, fun j => isQF_relabel (hA.2 j) _⟩

/-! ## Extracting a shared family of formulas -/

private structure Request (R : HenRealization) where
  space : Space LRV R.M
  set : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base space

private structure Extracted (R : HenRealization) {P : Type} (a : P → R.M) (D : Request R) where
  formula : LRVpt.Formula (P ⊕ D.space.Index)
  qf : formula.IsQF
  spec : ∀ z : D.space.domain,
    D.space.decode z ∈ D.set.carrier ↔ Holds R.ϖ formula (Sum.elim a z.val)

private theorem extract_requests (R : HenRealization) {p q : ℕ}
    (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s) (Ds : List (Request R)) :
    ∃ (p' q' : ℕ) (s' : Fin p' ⊕ Fin q' → R.base), IsSorted (appendAssign s s') ∧
      ∀ D ∈ Ds, Nonempty (Extracted R (Subtype.val ∘ appendAssign s s') D) := by
  obtain ⟨p', q', s', φ, hs', hφ⟩ := (exists_codes_of_ground) R
    (fun i : Fin Ds.length => (Ds.get i).space) (fun i => (Ds.get i).set)
  refine ⟨p', q', s', sorted_append hs hs', ?_⟩
  intro D hD
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hD
  refine ⟨⟨(φ i).relabel (liftParams rightParams), isQF_relabel (hφ i).1 _, ?_⟩⟩
  intro z
  rw [holds_relabel, lift_assignment, append_right]
  exact (hφ i).2 z

private def stageRequest (R : HenRealization) {k m : ℕ} (B : SpecialSet R k m) : Request R :=
  ⟨rawMixedSpace k m, GammaGroundDefSet.ofReal (rawSpecialSet R.hc B)⟩

private theorem stage_spec {R : HenRealization} {P : Type} {a : P → R.M} {k m : ℕ}
    {B : SpecialSet R k m} (b : Extracted R a (stageRequest R B)) (x : Point R k m) :
    Holds R.ϖ b.formula (Sum.elim a (mixedValues x)) ↔ x ∈ carrier B := by
  have h := b.spec ⟨mixedValues x, mixedValues_mem_domain x⟩
  have he : (rawMixedSpace (M := R.M) k m).decode
      ⟨mixedValues x, mixedValues_mem_domain x⟩ = (show (rawMixedSpace k m).Carrier from x) :=
    decode_mixedValues _
  exact h.symm.trans (Iff.of_eq (congrArg (· ∈ (stageRequest R B).set.carrier) he))

private def locusSet {R : HenRealization} {k m : ℕ} {B : SpecialSet R k m}
    {j : Fin k} {i : Fin m} (D : Focus B j i) : SpecialSet R k m :=
  @SpecialTransformations.DefinableGeometry.DefSet.mk _ _ (@CanonicalStructure.normalize R.M R.str)
    (@SpecialTransformations.Section5.pointSpace R.M R.str R.acvf k m)
    (R.S.base : Set R.M) D.locus D.locus_definable

private def focusRequest (R : HenRealization) {k m : ℕ} {B : SpecialSet R k m}
    {j : Fin k} {i : Fin m} (D : Focus B j i) : Request R := by
  let X := (rawMixedSpace (M := R.M) k m).prod (rawVFSpace 1)
  let C : Set X.Carrier := {w | w.1 ∈ carrier B ∩ D.locus ∧ w.2 0 = D.center w.1}
  let encode (w : X.Carrier) : X.Index → R.M :=
    Sum.elim (mixedValues w.1) (vfValues w.2)
  have rawCodes : X.preimage C = encode '' C := by
    ext z
    constructor
    · rintro ⟨hz, hC⟩
      refine ⟨X.decode ⟨z, hz⟩, hC, ?_⟩
      exact (congrArg₂ Sum.elim (mixedValues_decode ⟨_, hz.1⟩)
        (vfValues_decode ⟨_, hz.2⟩)).trans (Sum.elim_comp_inl_inr z)
    · rintro ⟨w, hw, rfl⟩
      let hz : encode w ∈ X.domain := ⟨mixedValues_mem_domain w.1, ⟨w.2, rfl⟩⟩
      refine ⟨hz, ?_⟩
      have he : X.decode ⟨encode w, hz⟩ = w :=
        Prod.ext (decode_mixedValues w.1) (decode_vfValues w.2)
      rwa [he]
  let N := @CanonicalStructure.normalize R.M R.str
  letI : LRV.Structure R.M := R.str
  let Y := @SpecialTransformations.Section5.pointSpace R.M R.str R.acvf k m
  let Z := @SpecialTransformations.Section4.vfSpace R.M R.str R.acvf 1
  let ground : Set R.M := R.S.base
  have normDef : @Set.Definable R.M ground LRV N ((Fin k ⊕ Fin m) ⊕ Fin 1) (encode '' C) := by
    have h := D.center_graph
    have e : @Space.relation LRV R.M N Y Z
        (fun w z => w ∈ carrier B ∩ D.locus ∧ z 0 = D.center w) = encode '' C := by
      ext a
      constructor
      · rintro ⟨hw, hz, hC⟩
        refine ⟨(@Space.decode LRV R.M N Y ⟨_, hw⟩,
          @Space.decode LRV R.M N Z ⟨_, hz⟩), hC, ?_⟩
        exact (congrArg₂ Sum.elim (Sum.elim_comp_inl_inr (a ∘ Sum.inl)) rfl).trans
          (Sum.elim_comp_inl_inr a)
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨fun i => (w.1.1 i).property, fun i => (w.1.2 i).property⟩,
          (fun i => (w.2 i).property), hw⟩
    exact e ▸ h
  refine ⟨X, GammaGroundDefSet.ofReal ⟨C, ?_⟩⟩
  change ground.Definable LRV (X.preimage C)
  rw [rawCodes]
  exact Eq.mp (congrArg (fun I : LRV.Structure R.M =>
    @Set.Definable R.M ground LRV I ((Fin k ⊕ Fin m) ⊕ Fin 1) (encode '' C))
      (SpecialTransformations.Section8.normalize_eq_of_isCanonical R.hc)) normDef

private theorem focus_spec {R : HenRealization} {P : Type} {a : P → R.M} {k m : ℕ}
    {B : SpecialSet R k m} {j : Fin k} {i : Fin m} {D : Focus B j i}
    (F : Extracted R a (focusRequest R D)) (x : Point R k m) (z : VFType (M := R.M)) :
    Holds R.ϖ F.formula (Sum.elim a (Sum.elim (mixedValues x) (fun _ => z.val))) ↔
      x ∈ carrier B ∩ D.locus ∧ z = D.center x := by
  let Q := (rawMixedSpace (M := R.M) k m).prod (rawVFSpace 1)
  let v : Fin 1 → VFType (M := R.M) := fun _ => z
  let c : Q.domain := ⟨Sum.elim (mixedValues x) (vfValues v),
    ⟨mixedValues_mem_domain x, ⟨v, rfl⟩⟩⟩
  have he : Q.decode c = (x, v) :=
    Prod.ext (decode_mixedValues _) (decode_vfValues _)
  have hh := (F.spec c).symm
  exact hh.trans (Iff.of_eq (congrArg (· ∈ (focusRequest R D).set.carrier) he))

/-! ## Realizing the step certificates -/

private theorem holds_vars {M α : Type} [LRV.Structure M] {ϖ : M} (a : α → M) (i j : α) :
    Holds ϖ (eqVars i j) a ↔ a i = a j :=
  Formula.realize_equal

private theorem holds_nonzero {R : HenRealization} {P : Type}
    (a : P → R.M) (i : P) (w : CanonicalRV.RVSort R.M) (h : a i = w.val) :
    Holds R.ϖ (nonzero i) a ↔ w ≠ 0 := by
  simp only [nonzero, holds_not, holds_eq, term_var, PtTerm.rvZero, term_nullary]
  change a i ≠ iRVZero ↔ _
  rw [h, ← RVOperations.zero_val (M := R.M)]
  exact not_congr Subtype.val_inj

private theorem holds_regularization_equations {R : HenRealization} {P : Type}
    {k m : ℕ} (a : P → R.M) (x : Point R k (k + m)) :
    Holds R.ϖ (rvEquations m) (Sum.elim a (mixedValues x)) ↔
      ∀ i : Fin k, x.2 (Fin.castAdd m i) = rv (x.1 i) := by
  simp only [rvEquations, holds_iInf, holds_eq, term_rv, term_var]
  refine forall_congr' fun i => ?_
  change (x.2 (Fin.castAdd m i)).val = (rv (x.1 i)).val ↔ _
  exact ⟨Subtype.ext, congrArg Subtype.val⟩

private theorem canonical_mem_iff {R : HenRealization} {k m : ℕ} (B : SpecialSet R k m)
    (x : Point R k (k + m)) :
    x ∈ carrier (canonicalImage B) ↔
      (∀ i : Fin k, x.2 (Fin.castAdd m i) = rv (x.1 i)) ∧
        (x.1, x.2 ∘ Fin.natAdd k) ∈ carrier B := by
  rw [canonicalImage_carrier]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨canonical_new y, (show (canonical y).1 = y.1 from rfl) ▸
      (funext (canonical_old y) : (canonical y).2 ∘ Fin.natAdd k = y.2).symm ▸ hy⟩
  · rintro ⟨hnew, hold⟩
    refine ⟨(x.1, x.2 ∘ Fin.natAdd k), hold, Prod.ext rfl (funext fun i => ?_)⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (canonical_new (x.1, x.2 ∘ Fin.natAdd k) j).trans (hnew j).symm
    · exact canonical_old (x.1, x.2 ∘ Fin.natAdd k) j

private def StageDefines {R : HenRealization} {P : Type} {k m : ℕ}
    (a : P → R.M) (F : LRVpt.Formula (StageVars P k m)) (B : SpecialSet R k m) : Prop :=
  ∀ x : Point R k m, Holds R.ϖ F (Sum.elim a (mixedValues x)) ↔ x ∈ carrier B

private theorem regularization_cert {R : HenRealization} {P : Type} {k m : ℕ}
    {a : P → R.M} {B : SpecialSet R k m}
    {F : LRVpt.Formula (StageVars P k m)} {G : LRVpt.Formula (StageVars P k (k + m))}
    (hF : StageDefines a F B) (hG : StageDefines a G (canonicalImage B)) :
    Holds R.ϖ (regClause F G) a := by
  simp only [regClause, holds_all_point, holds_iff, holds_and]
  intro x
  rw [hG, canonical_mem_iff B, holds_regularization_equations, stageAt, holds_relabel]
  have he : Sum.elim a (mixedValues x) ∘
      Sum.elim Sum.inl (Sum.elim (vfVar) ((rvVar) ∘ Fin.natAdd k)) =
      Sum.elim a (mixedValues (x.1, x.2 ∘ Fin.natAdd k)) := by
    funext j
    rcases j with j | (j | j) <;> rfl
  rw [he, hF]

private theorem comp_elim {α β γ δ : Type} (w : γ → δ) (x : α → γ) (y : β → γ) :
    w ∘ Sum.elim x y = Sum.elim (w ∘ x) (w ∘ y) :=
  funext fun i => Sum.casesOn i (fun _ => rfl) (fun _ => rfl)

private theorem holds_sub_eq {R : HenRealization} {α : Type} (a : α → R.M)
    (i j l : α) (x y z : VFType (M := R.M))
    (hi : a i = x.val) (hj : a j = y.val) (hl : a l = z.val) :
    Holds R.ϖ ((Term.var i).equal (PtTerm.vfSub (Term.var j) (Term.var l))) a ↔
      x = y - z := by
  simp only [holds_eq, term_sub, term_var]
  rw [hi, hj, hl]
  have he : iVFAdd y.val (iVFNeg z.val) = (y - z).val := by
    have he := SpecialTransformations.Section5.subCode_eq y z
    unfold SpecialTransformations.Section5.subCode at he
    rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical R.hc] at he
    exact he
  rw [he, Subtype.val_inj]

private theorem holds_vf_zero {R : HenRealization} {α : Type} (a : α → R.M)
    (i : α) (z : VFType (M := R.M)) (hi : a i = z.val) :
    Holds R.ϖ ((Term.var i).equal (Term.func (Sum.inl Fn.vfZero) Fin.elim0)) a ↔ z = 0 := by
  simp only [holds_eq, term_var, term_nullary]
  change a i = (0 : VFType (M := R.M)).val ↔ _
  rw [hi]
  exact Subtype.val_inj

private abbrev FocusFormula (P : Type) (k m : ℕ) :=
  LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1))

private abbrev FocusDefines {R : HenRealization} {P : Type} {k m : ℕ}
    {B : SpecialSet R k m} {j : Fin k} {i : Fin m} (D : Focus B j i)
    (a : P → R.M) (F : FocusFormula P k m) : Prop :=
  ∀ (x : Point R k m) (z : VFType (M := R.M)),
    Holds R.ϖ F (Sum.elim a (Sum.elim (mixedValues x) (fun _ => z.val))) ↔
      x ∈ carrier B ∩ D.locus ∧ z = D.center x

open Classical in
private theorem eta_realize {R : HenRealization} {P α : Type} {k m : ℕ}
    {B : SpecialSet R k m} {j : Fin k} {i : Fin m} (D : Focus B j i)
    {a : P → R.M} {S C : LRVpt.Formula (StageVars P k m)} {F : FocusFormula P k m}
    (hS : StageDefines a S B) (hC : StageDefines a C (locusSet D))
    (hF : FocusDefines D a F)
    (a' : P → α) (x' : Fin k → α) (t' : Fin m → α) (z' : α) (y' : Fin k → α)
    (u : α → R.M)
    (x : Point R k m) (y : Fin k → VFType (M := R.M)) (z : VFType (M := R.M))
    (ha : u ∘ a' = a) (hx : u ∘ x' = vfValues x.1) (ht : u ∘ t' = rvValues x.2)
    (hz : u z' = z.val) (hy : u ∘ y' = vfValues y) :
    Holds R.ϖ (etaFormula S C F j a' x' t' z' y') u ↔
      x ∈ carrier B ∧ y = (D.toFocusGeometry.eta x).1 ∧
        z = if x ∈ D.locus then D.center x else 0 := by
  classical
  have hSub := holds_sub_eq u (y' j) (x' j) z' (y j) (x.1 j) z
    (congrFun hy j) (congrFun hx j) hz
  have hZero := holds_vf_zero u z' z hz
  have hOff (l : Fin k) : u (x' l) = u (y' l) ↔ x.1 l = y l := by
    have hxl : u (x' l) = (x.1 l).val := congrFun hx l
    have hyl : u (y' l) = (y l).val := congrFun hy l
    rw [hxl, hyl]
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  have hEq (l : Fin k) : u (y' l) = u (x' l) ↔ y l = x.1 l := by
    have hxl : u (x' l) = (x.1 l).val := congrFun hx l
    have hyl : u (y' l) = (y l).val := congrFun hy l
    rw [hxl, hyl]
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  simp only [etaFormula, holds_and, holds_or, holds_not, stageAt, focusAt, holds_relabel,
    comp_elim, ha, hx, ht, hSub, hZero, agreeOff, holds_iInf, holds_vars, hOff,
    hEq, Subtype.forall]
  have hc : u ∘ (fun _ : Fin 1 => z') = fun _ => z.val := funext fun _ => hz
  rw [hc]
  have hS' : Holds R.ϖ S (Sum.elim a (Sum.elim (vfValues x.1) (rvValues x.2))) ↔
      x ∈ carrier B := hS x
  have hC' : Holds R.ϖ C (Sum.elim a (Sum.elim (vfValues x.1) (rvValues x.2))) ↔
      x ∈ D.locus := hC x
  have hF' : Holds R.ϖ F
      (Sum.elim a (Sum.elim (Sum.elim (vfValues x.1) (rvValues x.2)) (fun _ => z.val))) ↔
      x ∈ carrier B ∩ D.locus ∧ z = D.center x := hF x z
  rw [hS', hC', hF']
  by_cases h : x ∈ D.locus
  · simp only [FocusGeometry.eta, h, ite_eq_left, not_true_eq_false, false_and, or_false,
      true_and]
    refine and_congr_right fun hxB => ?_
    constructor
    · rintro ⟨⟨⟨_, rfl⟩, hj⟩, hoff⟩
      refine ⟨funext fun l => ?_, rfl⟩
      by_cases hl : l = j
      · subst l
        simpa [replace] using hj
      · simpa [replace, hl] using (hoff l hl).symm
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨⟨⟨hxB, h⟩, rfl⟩, ?_⟩, fun l hl => ?_⟩
      · simp [replace]
      · simp [replace, hl]
  · simp only [FocusGeometry.eta, h, ite_eq_right, not_false_eq_true, false_and, false_or,
      true_and]
    exact and_congr_right fun _ => and_congr ⟨funext, congrFun⟩ Iff.rfl

open Classical in
private theorem eta_block_realize {R : HenRealization} {P : Type} {k m : ℕ}
    {B : SpecialSet R k m} {j : Fin k} {i : Fin m} (D : Focus B j i)
    {a : P → R.M} {S C : LRVpt.Formula (StageVars P k m)} {F : FocusFormula P k m}
    (hS : StageDefines a S B) (hC : StageDefines a C (locusSet D))
    (hF : FocusDefines D a F) (y : Point R k m) (v : Point R (k + 1) 0) :
    let x : Point R k m := (v.1 ∘ Fin.castSucc, y.2)
    Holds R.ϖ (etaBlock S C F j) (Sum.elim (Sum.elim a (mixedValues y)) (mixedValues v)) ↔
      x ∈ carrier B ∧ y.1 = (D.toFocusGeometry.eta x).1 ∧
        v.1 (Fin.last k) = if x ∈ D.locus then D.center x else 0 :=
  eta_realize D hS hC hF _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl

private theorem eta_image_mem {R : HenRealization} {k m : ℕ}
    {B : SpecialSet R k m} {j : Fin k} {i : Fin m} (D : Focus B j i) (y : Point R k m) :
    y ∈ carrier D.etaImage ↔ ∃ x ∈ carrier B, D.toFocusGeometry.eta x = y := by
  change (∃ x : B, (D.etaMap x).val = y) ↔ _
  exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩,
    fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩⟩

private theorem snoc_unique {Z : Type} {n : ℕ} {v w : Fin (n + 1) → Z}
    (h : v ∘ Fin.castSucc = w ∘ Fin.castSucc) (hl : v (Fin.last n) = w (Fin.last n)) : v = w :=
  funext fun j => Fin.lastCases hl (congrFun h) j

private theorem cent_cert {R : HenRealization} {P : Type} {k m : ℕ}
    {B : SpecialSet R k m} {j : Fin k} {i : Fin m} (D : Focus B j i)
    {a : P → R.M} {S G C : LRVpt.Formula (StageVars P k m)} {F : FocusFormula P k m}
    (hS : StageDefines a S B) (hG : StageDefines a G D.etaImage)
    (hC : StageDefines a C (locusSet D)) (hF : FocusDefines D a F) :
    Holds R.ϖ (centClause S G C F j) a := by
  classical
  simp only [centClause, holds_and]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [focusExists, holds_all_point, holds_imp, holds_and,
      holds_unique_point, holds_relabel]
    intro x h
    have hx : x ∈ carrier B ∩ D.locus := ⟨(hS x).mp h.1, (hC x).mp h.2⟩
    have hFocus (v : Point R 1 0) :
        Holds R.ϖ F (Sum.elim (Sum.elim a (mixedValues x)) (mixedValues v) ∘
          Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) vfVar)) ↔
          x ∈ carrier B ∩ D.locus ∧ v.1 0 = D.center x := by
      have he : Sum.elim (Sum.elim a (mixedValues x)) (mixedValues v) ∘
          Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) vfVar) =
          Sum.elim a (Sum.elim (mixedValues x) (fun _ => (v.1 0).val)) := by
        funext l
        rcases l with l | (l | l) <;> try rfl
        rw [Fin.eq_zero l]
        rfl
      rw [he, hF]
    refine ⟨(fun _ => D.center x, Fin.elim0), (hFocus _).mpr ⟨hx, rfl⟩, ?_⟩
    intro v hv
    exact Prod.ext (funext fun l => Fin.eq_zero l ▸ (hFocus _).mp hv |>.2)
      (funext fun l => l.elim0)
  · simp only [focusAgrees, holds_all_point, holds_imp, holds_and]
    intro x v w
    let x' : Point R k m := (w.1 ∘ Fin.castSucc, x.2)
    let z := v.1 0
    let z' := w.1 (Fin.last k)
    let u := Sum.elim (Sum.elim (Sum.elim a (mixedValues x)) (mixedValues v)) (mixedValues w)
    have fx : Holds R.ϖ (focusAt F (Sum.inl ∘ Sum.inl ∘ Sum.inl)
        (Sum.inl ∘ Sum.inl ∘ vfVar) (Sum.inl ∘ Sum.inl ∘ rvVar)
        (Sum.inl (vfVar 0))) u ↔ x ∈ carrier B ∩ D.locus ∧ z = D.center x := by
      rw [focusAt, holds_relabel]
      have he : u ∘ Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl)
          (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ vfVar) (Sum.inl ∘ Sum.inl ∘ rvVar))
            (fun _ : Fin 1 => Sum.inl (vfVar 0))) =
          Sum.elim a (Sum.elim (mixedValues x) (fun _ => z.val)) := by
        funext l
        rcases l with l | ((l | l) | l) <;> rfl
      rw [he, hF]
    have fx' : Holds R.ϖ (focusAt F (Sum.inl ∘ Sum.inl ∘ Sum.inl)
        (vfVar ∘ Fin.castSucc) (Sum.inl ∘ Sum.inl ∘ rvVar) (vfVar (Fin.last k))) u ↔
        x' ∈ carrier B ∩ D.locus ∧ z' = D.center x' := by
      rw [focusAt, holds_relabel]
      have he : u ∘ Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl)
          (Sum.elim (Sum.elim (vfVar ∘ Fin.castSucc) (Sum.inl ∘ Sum.inl ∘ rvVar))
            (fun _ : Fin 1 => vfVar (Fin.last k))) =
          Sum.elim a (Sum.elim (mixedValues x') (fun _ => z'.val)) := by
        funext l
        rcases l with l | ((l | l) | l) <;> rfl
      rw [he, hF]
    rintro ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ho⟩, hf⟩, hf'⟩
    have hErase : erase j x = erase j x' := by
      refine Prod.ext (funext fun l => ?_) rfl
      by_cases hl : l = j
      · subst l
        simp [erase, replace]
      · have hh := (holds_iInf _ u).mp ho ⟨l, hl⟩
        have he : x.1 l = x'.1 l := Subtype.ext ((holds_vars u _ _).mp hh)
        simpa [erase, replace, hl] using he
    obtain ⟨hx, hz⟩ := fx.mp hf
    obtain ⟨hx', hz'⟩ := fx'.mp hf'
    exact (holds_vars u _ _).mpr (congrArg Subtype.val
      (hz.trans ((D.independent x hx x' hx' hErase).trans hz'.symm)))
  · simp only [holds_all_point, holds_imp, holds_relabel]
    intro y v h
    obtain ⟨hx, hy, _⟩ := (eta_block_realize D hS hC hF y v).mp h
    exact (hG y).mpr ((eta_image_mem D y).mpr
      ⟨_, hx, Prod.ext hy.symm (D.toFocusGeometry.eta_labels _)⟩)
  · simp only [holds_all_point, holds_imp, holds_unique_point]
    intro y hy
    obtain ⟨x, hx, he⟩ := (eta_image_mem D y).mp ((hG y).mp hy)
    let z := if x ∈ D.locus then D.center x else 0
    let v : Point R (k + 1) 0 := (Fin.snoc x.1 z, Fin.elim0)
    have hxv : v.1 ∘ Fin.castSucc = x.1 :=
      funext fun l => Fin.snoc_castSucc (α := fun _ => VFType (M := R.M)) z x.1 l
    have hyx : y.2 = x.2 := (congrArg Prod.snd he).symm.trans
      (D.toFocusGeometry.eta_labels x)
    refine ⟨v, (eta_block_realize D hS hC hF y v).mpr ?_, ?_⟩
    · change (v.1 ∘ Fin.castSucc, y.2) ∈ carrier B ∧
        y.1 = (D.toFocusGeometry.eta (v.1 ∘ Fin.castSucc, y.2)).1 ∧
        v.1 (Fin.last k) = if (v.1 ∘ Fin.castSucc, y.2) ∈ D.locus then
          D.center (v.1 ∘ Fin.castSucc, y.2) else 0
      rw [hxv, hyx]
      exact ⟨hx, (congrArg Prod.fst he).symm,
        Fin.snoc_last (α := fun _ => VFType (M := R.M)) z x.1⟩
    · intro w hw
      obtain ⟨hwB, hwY, hwZ⟩ := (eta_block_realize D hS hC hF y w).mp hw
      have hwEta : D.toFocusGeometry.eta (w.1 ∘ Fin.castSucc, y.2) = y :=
        Prod.ext hwY.symm (D.toFocusGeometry.eta_labels _)
      have hwx := D.toFocusGeometry.eta_injOn hwB hx (hwEta.trans he.symm)
      refine Prod.ext (snoc_unique ((congrArg Prod.fst hwx).trans hxv.symm) ?_)
        (funext fun l => l.elim0)
      rw [hwZ, hwx]
      exact (Fin.snoc_last (α := fun _ => VFType (M := R.M)) z x.1).symm
  · simp only [etaUnique, holds_all_point, holds_imp, holds_and, holds_relabel, holds_iInf]
    intro y v w h
    obtain ⟨hvB, hvY, _⟩ := (eta_block_realize D hS hC hF y v).mp h.1
    let x : Point R k m := (w.1 ∘ Fin.castSucc, y.2)
    let u := Sum.elim (Sum.elim (Sum.elim a (mixedValues y)) (mixedValues v)) (mixedValues w)
    have hh := eta_realize D hS hC hF (Sum.inl ∘ Sum.inl ∘ Sum.inl)
      (vfVar ∘ Fin.castSucc) (Sum.inl ∘ Sum.inl ∘ rvVar) (vfVar (Fin.last k))
      (Sum.inl ∘ Sum.inl ∘ vfVar) u x y.1 (w.1 (Fin.last k)) rfl rfl rfl rfl rfl
    obtain ⟨hwB, hwY, _⟩ := hh.mp h.2
    have he := D.toFocusGeometry.eta_injOn hvB hwB
      (Prod.ext (hvY.symm.trans hwY) ((D.toFocusGeometry.eta_labels _).trans
        (D.toFocusGeometry.eta_labels x).symm))
    intro l
    exact (holds_vars u _ _).mpr (congrArg Subtype.val (congrFun (congrArg Prod.fst he) l))

/-! ## Coding the chain and tracking retained coordinates -/

private def chainRequests (R : HenRealization) {k : ℕ} :
    {m l : ℕ} → {B : SpecialSet R k m} → {C : SpecialSet R k l} →
      Chain (R.S.base : Set R.M) k B C → List (Request R)
  | _, _, _, _, .nil _ => []
  | _, _, _, _, .cons (.canonical B) tail =>
      stageRequest R (canonicalImage B) :: chainRequests R tail
  | _, _, _, _, .cons (.centripetal D) tail =>
      stageRequest R D.etaImage :: stageRequest R (locusSet D) :: focusRequest R D ::
        chainRequests R tail

private theorem extract_chain (R : HenRealization) {P : Type} {a : P → R.M} {k m l : ℕ}
    {B : SpecialSet R k m} {C : SpecialSet R k l} (chain : Chain (R.S.base : Set R.M) k B C)
    (h : ∀ D ∈ chainRequests R chain, Nonempty (Extracted R a D)) :
    ∃ code : ChainCode P k m l, chainQF code ∧ chainIndex code = chainRvIndex chain ∧
      ∀ (S : LRVpt.Formula (StageVars P k m)), StageDefines a S B →
        Holds R.ϖ (chainCert S code) a ∧ StageDefines a (lastStage S code) C := by
  induction chain with
  | nil B =>
    exact ⟨.nil _, trivial, rfl, fun _ hS => ⟨Formula.realize_top.mpr trivial, hS⟩⟩
  | cons step tail ih =>
    cases step with
    | canonical B =>
      obtain ⟨b⟩ := h _ List.mem_cons_self
      obtain ⟨r, hr, hi, hrest⟩ := ih (fun E he => h E (List.mem_cons_of_mem _ he))
      refine ⟨.cons (.reg _) b.formula r, ⟨trivial, b.qf, hr⟩, ?_, ?_⟩
      · change chainIndex r ∘ Fin.natAdd k = chainRvIndex tail ∘ Fin.natAdd k
        rw [hi]
      · intro S hS
        have hb := stage_spec b
        obtain ⟨hCert, hLast⟩ := hrest b.formula hb
        exact ⟨(holds_and _ _ _).mpr ⟨regularization_cert hS hb, hCert⟩, hLast⟩
    | @centripetal _ j _ D =>
      obtain ⟨b⟩ := h _ List.mem_cons_self
      obtain ⟨c⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨f⟩ := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨r, hr, hi, hrest⟩ := ih (fun E he =>
        h E (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))))
      refine ⟨.cons (.cent j c.formula f.formula) b.formula r, ?_, ?_, ?_⟩
      · exact ⟨⟨c.qf, f.qf⟩, b.qf, hr⟩
      · exact hi
      intro S hS
      have hb := stage_spec b
      obtain ⟨hCert, hLast⟩ := hrest b.formula hb
      exact ⟨(holds_and _ _ _).mpr
        ⟨cent_cert D hS hb (stage_spec c) (focus_spec f), hCert⟩, hLast⟩

/-! ## Certifying the form and its presentation -/

private abbrev PresAt {R : HenRealization} {α : Type}
    (τ : PresCode α) (a : α → R.M) (w : CanonicalRV.RVSort R.M) : Prop :=
  Holds R.ϖ τ.graph (Sum.elim a (fun _ => w.val))

private theorem pres_cert {R : HenRealization} {P : Type} {k m : ℕ} (a : P → R.M)
    (S : LRVpt.Formula (StageVars P k m)) (τ : PresCode (StageVars P k m))
    (h : ∀ x : Point R k m, Holds R.ϖ S (Sum.elim a (mixedValues x)) →
      ∃ w : DiamondIntegral.Section2.RV R.M, ∀ v : CanonicalRV.RVSort R.M,
        PresAt τ (Sum.elim a (mixedValues x)) v ↔ v = w.val) :
    Holds R.ϖ (presCert S τ) a := by
  simp only [presCert, holds_all_point, holds_imp, holds_unique_point, holds_and, holds_relabel]
  intro x hx
  obtain ⟨w, hw⟩ := h x hx
  have H (u : Point R 0 1) :
      (Holds R.ϖ (nonzero (rvVar 0))
        (Sum.elim (Sum.elim a (mixedValues x)) (mixedValues u)) ∧
        Holds R.ϖ τ.graph (Sum.elim (Sum.elim a (mixedValues x)) (mixedValues u) ∘
          Sum.elim Sum.inl (fun _ => rvVar 0))) ↔ u.2 0 ≠ 0 ∧ u.2 0 = w.val := by
    have he : Sum.elim (Sum.elim a (mixedValues x)) (mixedValues u) ∘
        Sum.elim Sum.inl (fun _ : Fin 1 => rvVar 0) =
        Sum.elim (Sum.elim a (mixedValues x)) (fun _ => (u.2 0).val) :=
      funext fun j => Sum.casesOn j (fun _ => rfl) (fun _ => rfl)
    rw [he]
    exact and_congr (holds_nonzero _ _ (u.2 0) rfl) (hw (u.2 0))
  have hw0 : w.val ≠ 0 := fun he => w.property
    (he.trans (Subtype.ext (RVOperations.zero_val (M := R.M))))
  refine ⟨(Fin.elim0, fun _ => w.val), (H _).mpr ⟨hw0, rfl⟩, ?_⟩
  intro u hu
  refine Prod.ext (funext fun l => l.elim0) (funext fun j => ?_)
  rw [Fin.eq_zero j]
  exact ((H u).mp hu).2

private theorem term_rv_pow {R : HenRealization} {α : Type} (a : α → R.M)
    (t : LRVpt.Term α) (w : CanonicalRV.RVSort R.M)
    (ht : termValue R a t = w.val) (n : ℕ) :
    termValue R a (rvPowTerm t n) = (w ^ n).val := by
  induction n with
  | zero =>
    rw [pow_zero, rvPowTerm, PtTerm.rvOne, term_nullary]
    exact (RVOperations.one_val (M := R.M)).symm
  | succ n ih =>
    rw [rvPowTerm, term_mul, ih, ht, pow_succ, RVOperations.mul_val]

private theorem term_rv_prod {R : HenRealization} {α : Type} (a : α → R.M) {n : ℕ}
    (t : Fin n → LRVpt.Term α) (w : Fin n → CanonicalRV.RVSort R.M)
    (ht : ∀ j, termValue R a (t j) = (w j).val) :
    termValue R a (rvProdTerm t) = (∏ j, w j).val := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero, rvProdTerm, PtTerm.rvOne, term_nullary]
    exact (RVOperations.one_val (M := R.M)).symm
  | succ n ih =>
    rw [rvProdTerm, term_mul, ht 0, ih _ (w ∘ Fin.succ) (fun j => ht j.succ),
      Fin.prod_univ_succ, RVOperations.mul_val]
    rfl

private theorem holds_le {R : HenRealization} {α : Type} (a : α → R.M)
    (s t : LRVpt.Term α) (u v : CanonicalRV.RVSort R.M)
    (hs : termValue R a s = u.val) (ht : termValue R a t = v.val) :
    Holds R.ϖ (PtTerm.le s t) a ↔ Values.vrv u ≤ Values.vrv v := by
  have he : Holds R.ϖ (PtTerm.le s t) a ↔ iLe (termValue R a s) (termValue R a t) :=
    realize_ptLe (Section2.Pointed.mk R.ϖ ∘ a) s t
  rw [he, hs, ht]
  exact (Values.vrv_le_iff _ _).symm

private def gammaValues (R : HenRealization) : Γ R.M →* Values.GammaTop (M := R.M) where
  toFun := Subtype.val
  map_one' := Values.gamma_val_one
  map_mul' := Values.gamma_val_mul

private theorem common_value {R : HenRealization} {p q k : ℕ} (T : ResolutionCode p q k)
    (γ : Fin T.form.r → Γ R.M) (u : Fin (T.form.r + 1) → CanonicalRV.RVSort R.M)
    (hγ : ∀ j, Values.vrv (u j.castSucc) = gammaValues R (γ j ^ (T.form.pres j).n))
    (hw : Values.vrv (u (Fin.last T.form.r)) = gammaValues R ((∏ j, γ j) ^ T.pres.n)) :
    Values.vrv (∏ j, u j.castSucc ^ (commonDen T / (T.form.pres j).n)) =
      Values.vrv (u (Fin.last T.form.r) ^ (commonDen T / T.pres.n)) := by
  change RVOperations.vrvHom (∏ j, u j.castSucc ^ (commonDen T / (T.form.pres j).n)) =
    RVOperations.vrvHom (u (Fin.last T.form.r) ^ (commonDen T / T.pres.n))
  rw [map_prod, map_pow, show RVOperations.vrvHom (u (Fin.last T.form.r)) =
    gammaValues R ((∏ j, γ j) ^ T.pres.n) from hw]
  have hdiv (n : ℕ) (h : n ∣ commonDen T) : n * (commonDen T / n) = commonDen T := by
    rw [Nat.mul_comm, Nat.div_mul_cancel h]
  rw [← map_pow, ← pow_mul, hdiv _ (dvd_mul_right _ _), ← Finset.prod_pow, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, show RVOperations.vrvHom (u j.castSucc) =
    gammaValues R (γ j ^ (T.form.pres j).n) from hγ j, ← map_pow, ← pow_mul,
    hdiv _ (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)]

private theorem form_agreement_cert {R : HenRealization} {p q k : ℕ}
    (T : ResolutionCode p q k) (a : Fin p ⊕ Fin q → R.M)
    (h : ∀ (x : Point R k T.m) (u : Fin (T.form.r + 1) → CanonicalRV.RVSort R.M),
      Holds R.ϖ T.dom (Sum.elim a (mixedValues x)) →
      (∀ j, PresAt (T.form.pres j) (Sum.elim a (mixedValues x)) (u j.castSucc)) →
      PresAt T.pres (Sum.elim a (mixedValues x)) (u (Fin.last T.form.r)) →
      ∃ γ : Fin T.form.r → Γ R.M,
        (∀ j, Values.vrv (u j.castSucc) = gammaValues R (γ j ^ (T.form.pres j).n)) ∧
        Values.vrv (u (Fin.last T.form.r)) = gammaValues R ((∏ j, γ j) ^ T.pres.n)) :
    Holds R.ϖ (formAgreement T) a := by
  simp only [formAgreement, holds_all_point, holds_imp, holds_and, holds_iInf, holds_relabel]
  intro x hx u hu
  let A := Sum.elim a (mixedValues x)
  let v := Sum.elim A (mixedValues u)
  have hv (j : Fin (T.form.r + 1)) :
      v ∘ Sum.elim Sum.inl (fun _ : Fin 1 => rvVar j) =
        Sum.elim A (fun _ => (u.2 j).val) :=
    funext fun i => Sum.casesOn i (fun _ => rfl) (fun _ => rfl)
  have hf (j : Fin T.form.r) : PresAt (T.form.pres j) A (u.2 j.castSucc) :=
    (congrArg (Holds R.ϖ (T.form.pres j).graph) (hv j.castSucc)).mp (hu.1 j)
  have hp : PresAt T.pres A (u.2 (Fin.last T.form.r)) :=
    (congrArg (Holds R.ϖ T.pres.graph) (hv (Fin.last T.form.r))).mp hu.2
  obtain ⟨γ, hγ, hw⟩ := h x u.2 hx hf hp
  let Vars := StageVars (StageVars (Fin p ⊕ Fin q) k T.m) 0 (T.form.r + 1)
  let t (j : Fin T.form.r) : LRVpt.Term Vars :=
    rvPowTerm (Term.var (rvVar j.castSucc)) (commonDen T / (T.form.pres j).n)
  let d : LRVpt.Term Vars :=
    rvPowTerm (Term.var (rvVar (Fin.last T.form.r))) (commonDen T / T.pres.n)
  let w (j : Fin T.form.r) := u.2 j.castSucc ^ (commonDen T / (T.form.pres j).n)
  let e := u.2 (Fin.last T.form.r) ^ (commonDen T / T.pres.n)
  have ht : termValue R v (rvProdTerm t) = (∏ j, w j).val :=
    term_rv_prod v t w (fun j => term_rv_pow v _ _ rfl _)
  have hd : termValue R v d = e.val := term_rv_pow v _ _ rfl _
  have he : Values.vrv (∏ j, w j) = Values.vrv e := common_value T γ u.2 hγ hw
  exact ⟨(holds_le v _ d _ e ht hd).mpr he.le, (holds_le v d _ e _ hd ht).mpr he.ge⟩

private def presentationRequest (R : HenRealization) {k : ℕ} (W : VFCode.Obj R k)
    (P : Presentation R.hc R.S W.domain W.form) : Request R :=
  ⟨(rawMixedSpace k W.arity).prod (rawRVSpace 1), P.map.graphSet⟩

private theorem presentation_spec {R : HenRealization} {k : ℕ} {W : VFCode.Obj R k}
    {P : Presentation R.hc R.S W.domain W.form} {α : Type} {a : α → R.M}
    (b : Extracted R a (presentationRequest R W P)) (w : W.domain)
    (v : CanonicalRV.RVSort R.M) :
    Holds R.ϖ (graphFormula b.formula) (Sum.elim (Sum.elim a (mixedValues w.val))
      (fun _ => v.val)) ↔ v = (P.map w).val 0 := by
  have h := graph_at R P.map a b.spec w ⟨mixedValues w.val, mixedValues_mem_domain w.val⟩
    (decode_mixedValues w.val) (fun _ => v.val) (fun _ => v.property)
  exact h.trans ⟨fun he => Subtype.ext (congrFun he 0), fun he => funext fun i => by
    rw [Fin.eq_zero i]
    exact congrArg Subtype.val he⟩

private theorem graph_tau_mem {R : HenRealization} {k : ℕ} (W : VFCode.Obj R k)
    (P : Presentation R.hc R.S W.domain W.form) (x : Point R k (W.arity + 1)) :
    x ∈ carrier (graphTau W P) ↔
      ∃ hx : (x.1, x.2 ∘ Fin.castSucc) ∈ W.domain.carrier,
        x.2 (Fin.last W.arity) = (P.map ⟨_, hx⟩).val 0 := by
  rw [graphTau_carrier]
  constructor
  · rintro ⟨w, rfl⟩
    have ht : Fin.append w.val.2 (P.map w).val ∘ Fin.castSucc = w.val.2 :=
      funext fun j => Fin.append_left _ _ j
    have hp : (w.val.1, Fin.append w.val.2 (P.map w).val ∘ Fin.castSucc) = w.val :=
      Prod.ext rfl ht
    refine ⟨hp.symm ▸ w.property, ?_⟩
    have he : (⟨_, hp.symm ▸ w.property⟩ : W.domain) = w := Subtype.ext hp
    exact (Fin.append_right w.val.2 (P.map w).val 0).trans
      (congrArg (fun w => (P.map w).val 0) he).symm
  · rintro ⟨hx, ht⟩
    refine ⟨⟨_, hx⟩, Prod.ext rfl (snoc_unique ?_ ?_)⟩
    · exact funext fun j => Fin.append_left _ _ j
    · exact (Fin.append_right _ _ (0 : Fin 1)).trans ht.symm

private theorem holds_initial {R : HenRealization} {p q k : ℕ} (T : ResolutionCode p q k)
    (a : Fin p ⊕ Fin q → R.M) (x : Point R k (k + (T.m + 1))) :
    let y : Point R k T.m := (x.1, x.2 ∘ Fin.natAdd k ∘ Fin.castSucc)
    Holds R.ϖ (A0 T) (Sum.elim a (mixedValues x)) ↔
      (Holds R.ϖ T.dom (Sum.elim a (mixedValues y)) ∧
        (∀ i, x.2 (Fin.castAdd (T.m + 1) i) = rv (x.1 i))) ∧
      PresAt T.pres (Sum.elim a (mixedValues y)) (x.2 (Fin.natAdd k (Fin.last T.m))) := by
  simp only [A0, holds_and, holds_regularization_equations, stageAt, graphAt, holds_relabel]
  refine and_congr (and_congr (Iff.of_eq ?_) Iff.rfl) (Iff.of_eq ?_)
  · apply congrArg (Holds R.ϖ T.dom)
    funext i
    rcases i with i | (i | i) <;> rfl
  · apply congrArg (Holds R.ϖ T.pres.graph)
    funext i
    rcases i with (i | (i | i)) | i <;> rfl

/-! ## Final labels and the measured contraction -/

private def labelsRequest (R : HenRealization) {k r : ℕ} {X : SpecialSet R k r}
    (D : Resolution X) : Request R :=
  ⟨rawRVSpace (k + D.l), D.labelsDomain (hc := R.hc)⟩

private theorem labels_spec {R : HenRealization} {k r : ℕ} {X : SpecialSet R k r}
    {D : Resolution X} {P : Type} {a : P → R.M}
    (b : Extracted R a (labelsRequest R D)) (u : Fin (k + D.l) → CanonicalRV.RVSort R.M) :
    Holds R.ϖ b.formula (Sum.elim a (rvValues u)) ↔ u ∈ D.labels := by
  have h := b.spec ⟨rvValues u, ⟨u, rfl⟩⟩
  change (rawRVSpace (M := R.M) (k + D.l)).decode ⟨rvValues u, ⟨u, rfl⟩⟩ ∈
    (D.labelsDomain (hc := R.hc)).carrier ↔ _ at h
  rw [decode_rvValues, D.labelsDomain_carrier] at h
  exact h.symm

private theorem subst_labels {R : HenRealization} {P : Type} {k l : ℕ} (a : P → R.M)
    (F : LRVpt.Formula (P ⊕ Fin (k + l))) (x : Point R k l) :
    Holds R.ϖ (substRV F) (Sum.elim a (mixedValues x)) ↔
      Holds R.ϖ F (Sum.elim a (rvValues (canonical x).2)) := by
  change (substRV F).Realize (M := Section2.Pointed R.M R.ϖ) (Sum.elim a (mixedValues x)) ↔ _
  rw [substRV, Formula.Realize, BoundedFormula.realize_subst]
  apply Iff.of_eq
  apply congrArg (fun v : P ⊕ Fin (k + l) → Section2.Pointed R.M R.ϖ =>
    F.Realize v)
  funext i
  rcases i with i | i
  · rfl
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Sum.elim_inr, Fin.addCases_left, realize_ptRv, Term.realize_var]
      change iRv (x.1 j).val = ((canonical x).2 (Fin.castAdd l j)).val
      rw [canonical_new]
      rfl
    · simp only [Sum.elim_inr, Fin.addCases_right]
      exact congrArg Subtype.val (canonical_old x j).symm

private theorem last_stage_labels {R : HenRealization} {k r : ℕ} {X : SpecialSet R k r}
    (D : Resolution X) (x : Point R k D.l) :
    x ∈ carrier D.B ↔ (canonical x).2 ∈ D.labels := by
  have h : canonical x ∈ D.flat ↔ x ∈ carrier D.B :=
    (canonical_mem_iff D.B (canonical x)).trans
      (and_iff_right_of_imp fun _ => canonical_new x) |>.trans
      (Iff.of_eq (congrArg (fun t => (x.1, t) ∈ carrier D.B) (funext (canonical_old x))))
  rw [← h, D.flat_eq]
  exact and_iff_left_of_imp fun _ i => (canonical_new x i).symm

private theorem realizes_contraction {R : HenRealization} {p q k : ℕ} {W : VFCode.Obj R k}
    {P : Presentation R.hc R.S W.domain W.form} (D : Resolution (graphTau W P))
    (T : ResolutionCode p q k) (a : Fin p ⊕ Fin q → R.M)
    (hl : T.l = D.l) (hn : T.pres.n = P.exponent)
    (hi : Fin.cast (congrArg (k + ·) hl) T.tauIndex = D.tauIndex (Fin.last W.arity))
    (hlabel : ∀ u : Fin (k + T.l) → CanonicalRV.RVSort R.M,
      Holds R.ϖ T.labels (Sum.elim a (rvValues u)) ↔
        (u ∘ Fin.cast (congrArg (k + ·) hl.symm)) ∈ D.labels) :
    T.contraction.Realizes R a D.contraction := by
  let hArity : D.contraction.underlying.arity = T.contraction.m := congrArg (k + ·) hl.symm
  refine ⟨hArity, ?_, ?_, ?_⟩
  · intro u
    change Fin (k + T.l) → CanonicalRV.RVSort R.M at u
    change (u ∘ Fin.cast (congrArg (k + ·) hl.symm)) ∈ D.nondegenerate ↔ _
    simp only [Resolution.nondegenerate, ResolutionCode.contraction, holds_and, holds_iInf,
      Set.mem_ofPred_eq]
    refine and_congr (hlabel u).symm (forall_congr' fun j => ?_)
    have hj : Fin.cast (congrArg (k + ·) hl.symm) (Fin.castAdd D.l j) =
        Fin.castAdd T.l j := Fin.ext rfl
    change u (Fin.cast (congrArg (k + ·) hl.symm) (Fin.castAdd D.l j)) ≠ 0 ↔ _
    rw [hj]
    exact (holds_nonzero (Sum.elim a (rvValues u)) (Sum.inr (Fin.castAdd T.l j))
      (u (Fin.castAdd T.l j)) rfl).symm
  · intro w t _
    simp only [ResolutionCode.contraction, holds_iInf, holds_vars, Sum.elim_inl, Sum.elim_inr,
      D.contraction_volume_value, Resolution.f]
    exact ⟨funext, congrFun⟩
  · intro w
    let u : D.labelsDomain (hc := R.hc) := ⟨w.val, by
      rw [D.labelsDomain_carrier]
      exact w.property.1⟩
    let r : DiamondIntegral.Section2.RV R.M :=
      ⟨u.val (D.tauIndex (Fin.last W.arity)), D.tauIndex_ne_infinity u⟩
    let γ := gammaGroundFormValue D.omegaBar u
    refine ⟨fun _ => γ, fun j => ⟨r, ?_, ?_⟩, ?_⟩
    · intro t _
      simp only [ResolutionCode.contraction, holds_vars, Sum.elim_inl, Sum.elim_inr]
      change t = (w.val (Fin.cast hArity.symm T.tauIndex)).val ↔ t = r.val.val
      rw [show Fin.cast hArity.symm T.tauIndex = D.tauIndex (Fin.last W.arity) from hi]
    · change γ ^ T.pres.n = _
      rw [hn]
      exact D.omegaBar_pow u
    · change γ = ∏ j : Fin 1, (fun _ : Fin 1 => γ) j
      exact (Fin.prod_univ_one (fun _ : Fin 1 => γ)).symm

/-! ## Lemma 4.12 at a henselian realization -/

/-- A measured VF object over a henselian realization admits a resolution coded by
quantifier-free formulas at the extended parameters `(s, s')`. These formulas describe the
original object, a presentation of its form, and a resolution from Section 2, Fact 2.10.
The certificate holds in the base, and the contraction code realizes the measured RV object
whose class modulo `μI_sp` equals the positive measured integral. -/
theorem exists_resolutionCode (R : HenRealization) {p q k : ℕ} (A : VFCode p q k) (hA : A.IsQF)
    (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s) (W : VFCode.Obj R k)
    (hW : A.Realizes R (Subtype.val ∘ s) W) :
    ∃ (p' q' : ℕ) (T : ResolutionCode (p + p') (q + q') k) (s' : Fin p' ⊕ Fin q' → R.base),
      IsSorted s' ∧ T.IsQF ∧ T.m = A.m ∧
      (∀ L : PointedLocalField, ∀ (b : Fin (p + p') → L.carrier) (c : Fin (q + q') → L.RV),
        T.vfCode.volL L b c = A.volL L (leftBlock b) (leftBlock c)) ∧
      Holds R.basePt T.cert (appendAssign s s') ∧
      ∃ U : RVCode.Obj R k, T.contraction.Realizes R (Subtype.val ∘ appendAssign s s') U ∧
        gammaGroundMeasuredPositiveIntegral
            (completedGammaGroundMeasuredLiftInput R.S.toGammaGroundContext R.hc R.hv)
            (gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W) =
          (gammaGroundMeasuredRVSpecialCongruence R.hc R.S.toGammaGroundContext.base).mk'
            (gammaGroundMeasuredRVSemiringClass U) := by
  classical
  rcases A with ⟨m, dom, form⟩
  have hm : W.arity = m := hW.arity
  subst m
  let A : VFCode p q k := ⟨W.arity, dom, form⟩
  obtain ⟨P, ⟨D⟩⟩ := exists_measured_resolution W
  let requests := presentationRequest R W P :: labelsRequest R D ::
    chainRequests R D.chain.chain
  obtain ⟨p', q', s', hSorted, hReq⟩ := extract_requests R s hs requests
  let a := Subtype.val ∘ appendAssign s s'
  obtain ⟨b⟩ := hReq _ List.mem_cons_self
  obtain ⟨U⟩ := hReq _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨chain, hChainQF, hIndex, hChain⟩ := extract_chain R D.chain.chain
    (fun E he => hReq E (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
  let A' : VFCode (p + p') (q + q') k := widenVF A
  let T : ResolutionCode (p + p') (q + q') k :=
    ⟨A'.m, A'.dom, A'.form, ⟨P.exponent, P.exponent_pos, graphFormula b.formula⟩,
      D.l, chain, U.formula⟩
  have hA' := widenVF_realizes R A s s' W hW
  have hDom (x : Point R k W.arity) :
      Holds R.ϖ T.dom (Sum.elim a (mixedValues x)) ↔ x ∈ W.domain.carrier :=
    (hA'.dom x.1 x.2).symm
  have hPres (w : W.domain) (v : CanonicalRV.RVSort R.M) :
      PresAt T.pres (Sum.elim a (mixedValues w.val)) v ↔ v = (P.map w).val 0 :=
    presentation_spec b w v
  have hInitial : StageDefines a (A0 T) (canonicalImage (graphTau W P)) := by
    intro x
    rw [show _ ↔ _ from holds_initial T a x]
    rw [canonical_mem_iff, graph_tau_mem]
    let y : Point R k W.arity := (x.1, x.2 ∘ Fin.natAdd k ∘ Fin.castSucc)
    constructor
    · rintro ⟨⟨hx, hrv⟩, hp⟩
      let w : W.domain := ⟨y, (hDom y).mp hx⟩
      exact ⟨hrv, w.property, (hPres w _).mp hp⟩
    · rintro ⟨hrv, hx, hp⟩
      let w : W.domain := ⟨y, hx⟩
      exact ⟨⟨(hDom y).mpr hx, hrv⟩, (hPres w _).mpr hp⟩
  obtain ⟨hChainCert, hLast⟩ := hChain (A0 T) hInitial
  have hT : T.IsQF := by
    have hq := widenVF_qf (p' := p') (q' := q') A hA
    exact ⟨hq.1, hq.2, graphFormula_isQF b.qf, hChainQF, U.qf⟩
  have hCert : Holds R.ϖ T.cert a := by
    simp only [ResolutionCode.cert, holds_and, holds_iInf]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, hChainCert⟩, ?_⟩
    · intro j
      apply pres_cert
      intro x hx
      let w : W.domain := ⟨x, (hDom x).mp hx⟩
      obtain ⟨_, h, _⟩ := hA'.form w
      obtain ⟨v, hv, _⟩ := h j
      exact ⟨v, fun u => (hv u.val u.property).trans Subtype.val_inj⟩
    · apply form_agreement_cert
      intro x u hx hu hτ
      let w : W.domain := ⟨x, (hDom x).mp hx⟩
      obtain ⟨γ, h, hprod⟩ := hA'.form w
      refine ⟨γ, fun j => ?_, ?_⟩
      · obtain ⟨v, hv, hpow⟩ := h j
        have he : u j.castSucc = v.val :=
          Subtype.ext ((hv _ (u j.castSucc).property).mp (hu j))
        rw [he, hpow]
        rfl
      · have he := (hPres w _).mp hτ
        rw [he, ← hprod, P.spec w]
        rfl
    · apply pres_cert
      intro x hx
      let w : W.domain := ⟨x, (hDom x).mp hx⟩
      exact ⟨⟨(P.map w).val 0, P.ne_infinity w⟩, hPres w⟩
    · simp only [labelsCert, holds_all_point, holds_iff]
      intro x
      exact (hLast x).trans ((last_stage_labels D x).trans
        (((subst_labels a U.formula x).trans (labels_spec U (canonical x).2)).symm))
  refine ⟨p', q', T, s', sorted_right hSorted, hT, rfl, widenVF_vol A,
    R.holds_base_of_downward (T.downward_cert hT) _ hCert, D.contraction, ?_, ?_⟩
  · apply realizes_contraction D T a rfl rfl
    · change Fin.natAdd k (chainIndex chain (Fin.natAdd k (Fin.last W.arity))) =
        Fin.natAdd k (chainRvIndex D.chain.chain (Fin.natAdd k (Fin.last W.arity)))
      rw [hIndex]
    · exact labels_spec U
  · exact D.integral_eq_contraction R.hv

end SpecializingHK.PaperI.Section4
