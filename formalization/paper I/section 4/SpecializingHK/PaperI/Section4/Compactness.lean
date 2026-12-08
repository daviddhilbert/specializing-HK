import SpecializingHK.PaperI.Section4.Theory
import CanonicalCountable

/-!
# Paper I, §4.2: Lemma 4.4, Definition 4.5, Lemma 4.6

* `eventually_models_of_HEN0`: a sentence true in every model of `HEN₀` holds in every `L ∈ 𝔏` with
  `p_L` large (compactness).
* Lemma 4.4 (`compact_cover`): if every `b ∈ β(𝕄)` in every `ℵ₁`-saturated `𝕄 ⊨ HEN₀` satisfies
  some `Θ ∈ 𝒲`, then a finite `𝒲₀ ⊆ 𝒲` covers `β(L)` for all `L ∈ 𝔏` with `p_L > N`.
* Definition 4.5: `LocalProperty p q` (properties of pairs `(L, b)`, `b ∈ L^p × RV_∞(L)^q`),
  `IsCertificate`, `CertifiedAt`.
* Lemma 4.6 (1)–(4): `certified_eventually`, `CertifiedAt.and`, `CertifiedAt.of_append`,
  `certifiedAt_forall`.

A model `𝕄` of `HEN₀` is an `L_RV`-structure `K` with a point `ϖ : K` such that
`Section2.Pointed K ϖ ⊨ HEN₀` (every `L_RV(ϖ)`-structure is of this form). A tuple `b` in `𝕄` "of
the sort of the variables `Fin p ⊕ Fin q`" is a sorted assignment (`IsSorted`).
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

private theorem pointed_reduct_structure (M : Type) [S : LRVpt.Structure M] :
    letI := incl.reduct M
    let ϖ : M := LRV.con ()
    (inferInstance : LRVpt.Structure (Pointed M ϖ)) = S := by
  cases S with
  | mk f r =>
    change Structure.mk _ _ = Structure.mk f r
    apply Structure.ext
    · funext n F x
      cases F with
      | inl F => rfl
      | inr F =>
        cases n with
        | zero =>
          cases F
          exact congrArg (f (n := 0) (Sum.inr ())) (Subsingleton.elim _ x)
        | succ n => exact isEmptyElim F
    · funext n R x
      cases R with
      | inl R => rfl
      | inr R => exact isEmptyElim R

/-! ## Transfer by compactness -/

/-- A sentence that holds in every model of `HEN₀` holds in all `L ∈ 𝔏` with `p_L` large. -/
theorem eventually_models_of_HEN0 {σ : LRVpt.Sentence}
    (h : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 → Models ϖ σ) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → L.Models σ := by
  classical
  by_contra hlarge
  let T : LRVpt.Theory := HEN0 ∪ {∼σ}
  obtain ⟨M⟩ : T.IsSatisfiable := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr (by
    intro Δ hΔ
    obtain ⟨N, hN⟩ := eventually_models_of_finite
      (Δ.finite_toSet.inter_of_left HEN0) (fun _ hτ => hτ.2)
    push Not at hlarge
    obtain ⟨L, hp, hσ⟩ := hlarge N
    let _ : Pointed L.K L.pt ⊨ (Δ : LRVpt.Theory) := ⟨fun τ hτ => by
      rcases hΔ hτ with hτ0 | hτneg
      · exact hN L hp τ ⟨hτ, hτ0⟩
      · rw [Set.mem_singleton_iff] at hτneg
        rw [hτneg, Sentence.realize_not]
        exact hσ⟩
    let _ : Nonempty (Pointed L.K L.pt) := ⟨L.pt⟩
    exact Theory.Model.isSatisfiable (Pointed L.K L.pt))
  let _ := incl.reduct M.Carrier
  let ϖ : M.Carrier := LRV.con ()
  have hS : (inferInstance : LRVpt.Structure (Pointed M.Carrier ϖ)) = M.struc :=
    pointed_reduct_structure M.Carrier
  have hM : ModelsTheory ϖ HEN0 :=
    Eq.mpr (congrArg (fun S => @Theory.Model _ M.Carrier S HEN0) hS)
      (M.is_model.mono Set.subset_union_left)
  have hσ : M.Carrier ⊨ σ :=
    Eq.mp (congrArg (fun S => @Sentence.Realize _ M.Carrier S σ) hS) (h M.Carrier ϖ hM)
  have hn : M.Carrier ⊨ (∼σ) := M.is_model.realize_of_mem _ (Or.inr rfl)
  exact (Sentence.realize_not (M := M.Carrier)).mp hn hσ

/-! ## Lemma 4.4 -/

private def sortsFormula (p q : ℕ) : LRVpt.Formula (Fin p ⊕ Fin q) :=
  (Formula.iInf fun i : Fin p => PtTerm.isVF (Term.var (Sum.inl i))) ⊓
    (Formula.iInf fun j : Fin q =>
      Relations.formula₁ (Sum.inl Rel.memRV) (Term.var (Sum.inr j)))

private theorem holds_sortsFormula {p q : ℕ} {K : Type} [LRV.Structure K]
    (ϖ : K) (s : Fin p ⊕ Fin q → K) : Holds ϖ (sortsFormula p q) s ↔ IsSorted s := by
  change (sortsFormula p q).Realize (Section2.Pointed.mk ϖ ∘ s) ↔ IsSorted s
  simp only [sortsFormula, Formula.realize_inf, Formula.realize_iInf, PtTerm.isVF]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · exact Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖ)
      (R := Sum.inl Rel.memVF) (t := Term.var (Sum.inl i))
  · exact Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖ)
      (R := Sum.inl Rel.memRV) (t := Term.var (Sum.inr j))

private theorem isSorted_assign (L : PointedLocalField) {p q : ℕ}
    (b : Fin p → L.carrier) (c : Fin q → L.RV) : IsSorted (L.assign b c) :=
  ⟨fun i => ACVFQE.Models.ConcreteValued.vf_inl (vL L.carrier) (b i),
    fun j => ACVFQE.Models.ConcreteValued.rv_inr (vL L.carrier) (c j)⟩

/-- **Lemma 4.4.** Let `β(y)` be an `L_RV(ϖ)`-formula and `𝒲` a set of `L_RV(ϖ)`-formulas in the
variables `y`. If for every `ℵ₁`-saturated `𝕄 ⊨ HEN₀` and every `b ∈ β(𝕄)` some `Θ ∈ 𝒲` holds at
`b`, then there are `N` and a finite `𝒲₀ ⊆ 𝒲` such that for every `L ∈ 𝔏` with `p_L > N` and every
`b ∈ β(L)` some `Θ ∈ 𝒲₀` holds at `b` in `L`. -/
theorem compact_cover {p q : ℕ} (β : LRVpt.Formula (Fin p ⊕ Fin q))
    (W : Set (LRVpt.Formula (Fin p ⊕ Fin q)))
    (h : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 → Aleph1Saturated ϖ →
      ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ β s → ∃ Θ ∈ W, Holds ϖ Θ s) :
    ∃ N : ℕ, ∃ W₀ : Set (LRVpt.Formula (Fin p ⊕ Fin q)), W₀.Finite ∧ W₀ ⊆ W ∧
      ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
        L.HoldsAt β b c → ∃ Θ ∈ W₀, L.HoldsAt Θ b c := by
  classical
  by_contra hcover
  let A := Fin p ⊕ Fin q
  let inc : LRVpt →ᴸ LRVpt[[A]] := LRVpt.lhomWithConstants A
  let body : LRVpt.Formula A := sortsFormula p q ⊓ β
  let neg (Θ : LRVpt.Formula A) : LRVpt[[A]].Sentence := Formula.equivSentence (∼Θ)
  let T : LRVpt[[A]].Theory := inc.onTheory HEN0 ∪ {Formula.equivSentence body} ∪ neg '' W
  obtain ⟨M⟩ : T.IsSatisfiable := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr (by
    intro Δ hΔ
    obtain ⟨Γ, hΓ, _, hΓimage⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn HEN0
      ((Δ.finite_toSet.inter_of_left (inc.onTheory HEN0)).toFinset)
      (fun _ hτ => (((Set.Finite.mem_toFinset _).mp hτ).2 : _ ∈ inc.onTheory HEN0))
    obtain ⟨W₀, hW₀, _, hWimage⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn W
      ((Δ.finite_toSet.inter_of_left (neg '' W)).toFinset)
      (fun _ hτ => (((Set.Finite.mem_toFinset _).mp hτ).2 : _ ∈ neg '' W))
    obtain ⟨N, hN⟩ := eventually_models_of_finite Γ.finite_toSet hΓ
    have hfail : ¬ ∀ L : PointedLocalField, N < L.p →
        ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
          L.HoldsAt β b c → ∃ Θ ∈ W₀, L.HoldsAt Θ b c :=
      fun hc => hcover ⟨N, (W₀ : Set _), W₀.finite_toSet, hW₀, hc⟩
    push Not at hfail
    obtain ⟨L, hp, b, c, hβ, hneg⟩ := hfail
    let B := Pointed L.K L.pt
    let _ : LRVpt.Structure B := inferInstanceAs (LRVpt.Structure (Pointed L.K L.pt))
    let aL : A → B := L.assign b c
    let _ := constantsOn.structure aL
    let _ : LRVpt[[A]].Structure B := LRVpt.withConstantsStructure A
    let _ : inc.IsExpansionOn B := LRVpt.withConstants_expansion A
    have hname (θ : LRVpt.Formula A) : B ⊨ Formula.equivSentence θ ↔ θ.Realize aL :=
      Formula.realize_equivSentence B θ
    let _ : B ⊨ (Δ : LRVpt[[A]].Theory) := ⟨fun τ hτ => by
      rcases hΔ hτ with (hτ0 | hτβ) | hτW
      · have hm : τ ∈ Γ.image inc.onSentence := by
          rw [hΓimage, Set.Finite.mem_toFinset]
          exact ⟨hτ, hτ0⟩
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hm
        exact (inc.realize_onSentence (M := B) σ).mpr (hN L hp σ hσ)
      · rw [Set.mem_singleton_iff] at hτβ
        rw [hτβ]
        exact (hname body).mpr (Formula.realize_inf.mpr
          ⟨(holds_sortsFormula L.pt _).mpr (isSorted_assign L b c), hβ⟩)
      · have hm : τ ∈ W₀.image neg := by
          rw [hWimage, Set.Finite.mem_toFinset]
          exact ⟨hτ, hτW⟩
        obtain ⟨Θ, hΘ, rfl⟩ := Finset.mem_image.mp hm
        exact (hname (∼Θ)).mpr (Formula.realize_not.mpr (hneg Θ hΘ))⟩
    let _ : Nonempty B := ⟨L.pt⟩
    exact Theory.Model.isSatisfiable B)
  let _ := inc.reduct M.Carrier
  let a : A → M.Carrier := fun i => LRVpt.con i
  have hbase : M.Carrier ⊨ HEN0 :=
    (inc.onTheory_model HEN0).mp (M.is_model.mono fun _ hσ => Or.inl (Or.inl hσ))
  have hbody : body.Realize a :=
    (Formula.realize_equivSentence (M := M.Carrier) body).mp
      (M.is_model.realize_of_mem _ (Or.inl (Or.inr rfl)))
  have hneg : ∀ Θ ∈ W, ¬ Θ.Realize a := by
    intro Θ hΘ
    exact Formula.realize_not.mp ((Formula.realize_equivSentence (M := M.Carrier) (∼Θ)).mp
      (M.is_model.realize_of_mem _ (Or.inr ⟨Θ, hΘ, rfl⟩)))
  obtain ⟨K, S, hsat, ⟨f⟩⟩ :=
    CountableSaturatedExtension.exists_saturated_elementary_extension LRVpt M.Carrier
  let _ : LRVpt.Structure K := S
  let _ := incl.reduct K
  let ϖ : K := LRV.con ()
  have hS : (inferInstance : LRVpt.Structure (Pointed K ϖ)) = S := pointed_reduct_structure K
  have hK : ModelsTheory ϖ HEN0 :=
    Eq.mpr (congrArg (fun S => @Theory.Model _ K S HEN0) hS) ((f.theory_model_iff HEN0).mp hbase)
  have hsat' : Aleph1Saturated ϖ := Eq.mpr
    (congrArg (fun S => @MarkerBridge.SatAt _ K S (Order.succ Cardinal.aleph0)) hS) hsat
  have hreal (φ : LRVpt.Formula A) : Holds ϖ φ (f ∘ a) ↔ φ.Realize a :=
    (congrArg (fun S => @Formula.Realize _ K S _ φ (f ∘ a)) hS).to_iff.trans (f.map_formula φ a)
  have hbody' := (hreal body).mpr hbody
  have hsortedβ : Holds ϖ (sortsFormula p q) (f ∘ a) ∧ Holds ϖ β (f ∘ a) :=
    Formula.realize_inf.mp hbody'
  obtain ⟨Θ, hΘ, hholds⟩ := h K ϖ hK hsat' (f ∘ a)
    ((holds_sortsFormula ϖ _).mp hsortedβ.1) hsortedβ.2
  exact hneg Θ hΘ ((hreal Θ).mp hholds)

/-! ## Definition 4.5 -/

/-- A property `𝒫` of pairs `(L, b)`, `L ∈ 𝔏`, `b ∈ L^p × RV_∞(L)^q` (a tuple of a fixed sort). -/
abbrev LocalProperty (p q : ℕ) : Type 1 :=
  ∀ L : PointedLocalField, (Fin p → L.carrier) → (Fin q → L.RV) → Prop

/-- **Definition 4.5.** A certificate for `𝒫` is an `L_RV(ϖ)`-formula `Θ(y)` such that for all
`L ∈ 𝔏` and all `b` in `L`, `L ⊨ Θ(b)` implies `𝒫(L, b)` (no restriction on `p_L`). -/
def IsCertificate {p q : ℕ} (P : LocalProperty p q) (Θ : LRVpt.Formula (Fin p ⊕ Fin q)) : Prop :=
  ∀ (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt Θ b c → P L b c

/-- **Definition 4.5.** `𝒫` is certified at `(𝕄, b)` if `𝕄 ⊨ Θ(b)` for some certificate `Θ` for
`𝒫`. -/
def CertifiedAt {p q : ℕ} (P : LocalProperty p q) {K : Type} [LRV.Structure K] (ϖ : K)
    (s : Fin p ⊕ Fin q → K) : Prop :=
  ∃ Θ : LRVpt.Formula (Fin p ⊕ Fin q), IsCertificate P Θ ∧ Holds ϖ Θ s

/-- **Definition 4.5**, at a tuple of the paper's form: `𝒫` is certified at `(𝕄, b)` for a sorted
tuple `b` (`p` points of sort `VF` followed by `q` points of sort `RV`). `CertifiedAt` itself allows
any assignment of the variables; the paper's statements use it at sorted tuples. -/
def CertifiedAtSorted {p q : ℕ} (P : LocalProperty p q) {K : Type} [LRV.Structure K] (ϖ : K)
    (s : Fin p ⊕ Fin q → K) : Prop :=
  IsSorted s ∧ CertifiedAt P ϖ s

/-! ## Lemma 4.6 -/

/-- The concatenation `(b, a)` of two sorted tuples, as an assignment of
`Fin (p + p') ⊕ Fin (q + q')`. -/
def appendAssign {K : Type} {p q p' q' : ℕ} (s : Fin p ⊕ Fin q → K) (s' : Fin p' ⊕ Fin q' → K) :
    Fin (p + p') ⊕ Fin (q + q') → K :=
  Sum.elim (Fin.append (s ∘ Sum.inl) (s' ∘ Sum.inl)) (Fin.append (s ∘ Sum.inr) (s' ∘ Sum.inr))

private def splitAppend {p q p' q' : ℕ} :
    Fin (p + p') ⊕ Fin (q + q') → (Fin p ⊕ Fin q) ⊕ (Fin p' ⊕ Fin q') :=
  Sum.elim (Fin.addCases (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
    (Fin.addCases (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr))

private theorem appendAssign_eq {K : Type} {p q p' q' : ℕ}
    (s : Fin p ⊕ Fin q → K) (s' : Fin p' ⊕ Fin q' → K) :
    Sum.elim s s' ∘ splitAppend = appendAssign s s' := by
  funext i
  rcases i with i | i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [splitAppend, appendAssign, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
      Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]

private theorem holds_relabel_append {K : Type} [LRV.Structure K] {p q p' q' : ℕ}
    (ϖ : K) (φ : LRVpt.Formula (Fin (p + p') ⊕ Fin (q + q')))
    (s : Fin p ⊕ Fin q → K) (s' : Fin p' ⊕ Fin q' → K) :
    Holds ϖ (φ.relabel splitAppend) (Sum.elim s s') ↔ Holds ϖ φ (appendAssign s s') := by
  exact (Formula.realize_relabel (M := Pointed K ϖ) (v := Sum.elim s s')).trans
    (congrArg (Holds ϖ φ) (appendAssign_eq s s')).to_iff

private theorem assign_append (L : PointedLocalField) {p q p' q' : ℕ}
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (b' : Fin p' → L.carrier) (c' : Fin q' → L.RV) :
    appendAssign (L.assign b c) (L.assign b' c') =
      L.assign (Fin.append b b') (Fin.append c c') := by
  funext i
  rcases i with i | i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [appendAssign, PointedLocalField.assign, mixedAssign, Sum.elim_inl, Sum.elim_inr,
      Fin.append_left, Fin.append_right, Function.comp_apply]

private theorem exists_assign_eq (L : PointedLocalField) {p q : ℕ}
    (s : Fin p ⊕ Fin q → L.K) (hs : IsSorted s) :
    ∃ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.assign b c = s := by
  have hvf (i : Fin p) : ∃ b : L.carrier, Sum.inl b = s (Sum.inl i) := by
    cases he : s (Sum.inl i) with
    | inl b => exact ⟨b, rfl⟩
    | inr c => exact (ACVFQE.Models.ConcreteValued.not_vf_inr (vL L.carrier) c (he ▸ hs.1 i)).elim
  have hrv (j : Fin q) : ∃ c : L.RV, Sum.inr c = s (Sum.inr j) := by
    cases he : s (Sum.inr j) with
    | inl b => exact (ACVFQE.Models.ConcreteValued.not_rv_inl (vL L.carrier) b (he ▸ hs.2 j)).elim
    | inr c => exact ⟨c, rfl⟩
  choose b hb using hvf
  choose c hc using hrv
  exact ⟨b, c, funext fun i => Sum.recOn i hb hc⟩

private def sortedAppend {p q p' q' : ℕ} (φ : LRVpt.Formula (Fin (p + p') ⊕ Fin (q + q'))) :
    LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin p' ⊕ Fin q')) :=
  (sortsFormula p' q').relabel Sum.inr ⊓ φ.relabel splitAppend

private theorem holds_sortedAppend {K : Type} [LRV.Structure K] {p q p' q' : ℕ}
    (ϖ : K) (φ : LRVpt.Formula (Fin (p + p') ⊕ Fin (q + q')))
    (s : Fin p ⊕ Fin q → K) (s' : Fin p' ⊕ Fin q' → K) :
    Holds ϖ (sortedAppend φ) (Sum.elim s s') ↔ IsSorted s' ∧ Holds ϖ φ (appendAssign s s') := by
  refine (Formula.realize_inf (M := Pointed K ϖ)).trans (and_congr ?_ ?_)
  · exact (Formula.realize_relabel (M := Pointed K ϖ)).trans (holds_sortsFormula ϖ s')
  · exact holds_relabel_append ϖ φ s s'

/-- **Lemma 4.6 (1).** If `𝒫` is certified at `(𝕄, b)` for every `ℵ₁`-saturated `𝕄 ⊨ HEN₀` and
every `b ∈ β(𝕄)`, then there is an `N` such that `𝒫(L, b)` holds for all `L ∈ 𝔏` with `p_L > N`
and all `b ∈ β(L)`. -/
theorem certified_eventually {p q : ℕ} (P : LocalProperty p q) (β : LRVpt.Formula (Fin p ⊕ Fin q))
    (h : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 → Aleph1Saturated ϖ →
      ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ β s → CertifiedAt P ϖ s) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt β b c → P L b c := by
  obtain ⟨N, W₀, _, hcert, hN⟩ := compact_cover β {Θ | IsCertificate P Θ}
    (fun K _ ϖ hK hsat s hs hβ => by
      obtain ⟨Θ, hΘ, hholds⟩ := h K ϖ hK hsat s hs hβ
      exact ⟨Θ, hΘ, hholds⟩)
  refine ⟨N, fun L hp b c hβ => ?_⟩
  obtain ⟨Θ, hΘ, hholds⟩ := hN L hp b c hβ
  exact hcert hΘ L b c hholds

/-- **Lemma 4.6 (2).** If `𝒫₁` and `𝒫₂` are certified at `(𝕄, b)`, so is their conjunction. -/
theorem CertifiedAt.and {p q : ℕ} {P₁ P₂ : LocalProperty p q} {K : Type} [LRV.Structure K]
    {ϖ : K} {s : Fin p ⊕ Fin q → K} (h₁ : CertifiedAt P₁ ϖ s) (h₂ : CertifiedAt P₂ ϖ s) :
    CertifiedAt (fun L b c => P₁ L b c ∧ P₂ L b c) ϖ s := by
  obtain ⟨Θ₁, hcert₁, hreal₁⟩ := h₁
  obtain ⟨Θ₂, hcert₂, hreal₂⟩ := h₂
  refine ⟨Θ₁ ⊓ Θ₂, ?_, Formula.realize_inf.mpr ⟨hreal₁, hreal₂⟩⟩
  intro L b c hholds
  obtain ⟨hreal₁, hreal₂⟩ := Formula.realize_inf.mp hholds
  exact ⟨hcert₁ L b c hreal₁, hcert₂ L b c hreal₂⟩

/-- **Lemma 4.6 (3).** If `𝒫` is a property of triples `(L, b, m)` (`m` a tuple of a fixed sort)
certified at `(𝕄, (b, m))` and
`𝒫(L, b, m)` implies `𝒬(L, b)` for all `m`, then `𝒬` is certified at `(𝕄, b)`. -/
theorem CertifiedAt.of_append {p q p' q' : ℕ} {P : LocalProperty (p + p') (q + q')}
    {Q : LocalProperty p q}
    (hPQ : ∀ (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
      (b' : Fin p' → L.carrier) (c' : Fin q' → L.RV),
      P L (Fin.append b b') (Fin.append c c') → Q L b c)
    {K : Type} [LRV.Structure K] {ϖ : K} {s : Fin p ⊕ Fin q → K} {s' : Fin p' ⊕ Fin q' → K}
    (hs' : IsSorted s') (h : CertifiedAt P ϖ (appendAssign s s')) :
    CertifiedAt Q ϖ s := by
  obtain ⟨Θ, hcert, hΘ⟩ := h
  let φ := (sortedAppend (p := p) (q := q) (p' := p') (q' := q') Θ).iExs (Fin p' ⊕ Fin q')
  refine ⟨φ, ?_, (Formula.realize_iExs (M := Pointed K ϖ)).mpr
    ⟨s', (holds_sortedAppend ϖ Θ s s').mpr ⟨hs', hΘ⟩⟩⟩
  intro L b c hp
  obtain ⟨t, ht⟩ := (Formula.realize_iExs (M := Pointed L.K L.pt)).mp hp
  obtain ⟨hts, hhold⟩ := (holds_sortedAppend L.pt Θ (L.assign b c) t).mp ht
  obtain ⟨b', c', rfl⟩ := exists_assign_eq L t hts
  rw [assign_append] at hhold
  exact hPQ L b c b' c' (hcert L _ _ hhold)

/-- Realize a finitely satisfiable family in a finite tuple over countably many parameters.
In the induction step, project each finite conjunction onto the last coordinate. Once that
coordinate is realized, every finite conjunction still has a witness in the remaining variables. -/
private theorem satAt_fin {L : Language} {M : Type} [L.Structure M]
    (hsat : MarkerBridge.SatAt L M (Order.succ Cardinal.aleph0)) (n : ℕ)
    {A I : Type} [Countable A] (g : A → M) (φ : I → L.Formula (A ⊕ Fin n))
    (hfin : ∀ J : Finset I, ∃ u : Fin n → M, ∀ i ∈ J, (φ i).Realize (Sum.elim g u)) :
    ∃ u : Fin n → M, ∀ i, (φ i).Realize (Sum.elim g u) := by
  classical
  induction n generalizing A with
  | zero =>
    refine ⟨Fin.elim0, fun i => ?_⟩
    obtain ⟨u, hu⟩ := hfin {i}
    rw [Subsingleton.elim (Fin.elim0 : Fin 0 → M) u]
    exact hu i (Finset.mem_singleton_self i)
  | succ n ih =>
    let move : A ⊕ Fin (n + 1) → (A ⊕ Unit) ⊕ Fin n :=
      Sum.elim (Sum.inl ∘ Sum.inl) (Fin.lastCases (Sum.inl (Sum.inr ())) Sum.inr)
    let ψ (i : I) := (φ i).relabel move
    let params (x : M) : A ⊕ Unit → M := Sum.elim g (fun _ => x)
    have hψ (i : I) (x : M) (u : Fin n → M) :
        (ψ i).Realize (Sum.elim (params x) u) ↔ (φ i).Realize (Sum.elim g (Fin.snoc u x)) := by
      dsimp only [ψ]
      rw [Formula.realize_relabel]
      suffices Sum.elim (params x) u ∘ move = Sum.elim g (Fin.snoc u x) by rw [this]
      funext a
      rcases a with a | a
      · rfl
      · refine Fin.lastCases ?_ (fun j => ?_) a
        · simp only [move, params, Function.comp_apply, Sum.elim_inr, Fin.lastCases_last,
            Sum.elim_inl, Fin.snoc_last]
        · simp only [move, Function.comp_apply, Sum.elim_inr, Fin.lastCases_castSucc,
            Fin.snoc_castSucc]
    let project (J : Finset I) : L.Formula (A ⊕ Unit) :=
      (Formula.iInf (fun i : J => ψ i)).iExs (Fin n)
    have hproject (J : Finset I) (x : M) :
        (project J).Realize (params x) ↔
          ∃ u : Fin n → M, ∀ i ∈ J, (ψ i).Realize (Sum.elim (params x) u) := by
      simp only [project, Formula.realize_iExs, Formula.realize_iInf, Subtype.forall]
    have hA : Cardinal.mk A < Order.succ Cardinal.aleph0 :=
      Order.lt_succ_iff.mpr (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
    obtain ⟨x, hx⟩ := hsat A g hA (Set.range project) (by
      intro p₀ hp₀ hsub
      have hlift : (Set.univ : Set (Finset I)).SurjOn project hp₀.toFinset :=
        fun _ hχ => Set.image_univ.symm ▸ hsub (hp₀.mem_toFinset.mp hχ)
      obtain ⟨D, _, _, hD⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hlift
      obtain ⟨u, hu⟩ := hfin (D.biUnion id)
      refine ⟨u (Fin.last n), fun χ hχ => ?_⟩
      have hm : χ ∈ D.image project := hD ▸ hp₀.mem_toFinset.mpr hχ
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hm
      refine (hproject J _).mpr ⟨Fin.init u, fun i hi => (hψ i _ _).mpr ?_⟩
      rw [Fin.snoc_init_self]
      exact hu i (Finset.mem_biUnion.mpr ⟨J, hJ, hi⟩))
    obtain ⟨u, hu⟩ := ih (params x) ψ fun J => (hproject J x).mp (hx _ ⟨J, rfl⟩)
    exact ⟨Fin.snoc u x, fun i => (hψ i x u).mp (hu i)⟩

/-- **Lemma 4.6 (4).** Let `𝕄 ⊨ HEN₀` be `ℵ₁`-saturated, `b` a tuple in `𝕄` and `δ(y, z)` a
formula. If a property `𝒫` of triples `(L, b, a)` is certified at `(𝕄, (b, a))` for every
`a ∈ δ(b, 𝕄)`, then the property "`𝒫(L, b, a)` for all `a ∈ δ(b, L)`" of pairs `(L, b)` is
certified at `(𝕄, b)`. -/
theorem certifiedAt_forall {p q p' q' : ℕ} (P : LocalProperty (p + p') (q + q'))
    (δ : LRVpt.Formula (Fin (p + p') ⊕ Fin (q + q')))
    {K : Type} [LRV.Structure K] (ϖ : K) (_hK : ModelsTheory ϖ HEN0) (hsat : Aleph1Saturated ϖ)
    (s : Fin p ⊕ Fin q → K) (hs : IsSorted s)
    (h : ∀ s' : Fin p' ⊕ Fin q' → K, IsSorted s' → Holds ϖ δ (appendAssign s s') →
      CertifiedAt P ϖ (appendAssign s s')) :
    CertifiedAt (fun L b c => ∀ (b' : Fin p' → L.carrier) (c' : Fin q' → L.RV),
      L.HoldsAt δ (Fin.append b b') (Fin.append c c') →
        P L (Fin.append b b') (Fin.append c c')) ϖ s := by
  -- The argument uses saturation and the certificates for sorted extensions of `s`.
  clear _hK hs
  classical
  let A := Fin p ⊕ Fin q
  let B := Fin p' ⊕ Fin q'
  let Cert := {Θ : LRVpt.Formula (Fin (p + p') ⊕ Fin (q + q')) // IsCertificate P Θ}
  let onTuple (Θ : Cert) : LRVpt.Formula (A ⊕ B) := Θ.val.relabel splitAppend
  let guard : LRVpt.Formula (A ⊕ B) := sortedAppend δ
  have hcover : ∃ U : Finset Cert, ∀ t : B → K, IsSorted t → Holds ϖ δ (appendAssign s t) →
      ∃ Θ : U, Holds ϖ (onTuple Θ.val) (Sum.elim s t) := by
    by_contra hnone
    have hwitness (U : Finset Cert) : ∃ t : B → K, IsSorted t ∧ Holds ϖ δ (appendAssign s t) ∧
        ∀ Θ : U, ¬ Holds ϖ (onTuple Θ.val) (Sum.elim s t) := by
      have hU : ¬ ∀ t : B → K, IsSorted t → Holds ϖ δ (appendAssign s t) →
          ∃ Θ : U, Holds ϖ (onTuple Θ.val) (Sum.elim s t) := fun hU => hnone ⟨U, hU⟩
      push Not at hU
      exact hU
    let φ : Option Cert → LRVpt.Formula (A ⊕ B) := fun i => i.elim guard (fun Θ => ∼ (onTuple Θ))
    let e : B ≃ Fin (p' + q') := finSumFinEquiv
    have hrename (i : Option Cert) (u : Fin (p' + q') → Pointed K ϖ) :
        ((φ i).relabel (Sum.map id e)).Realize (M := Pointed K ϖ) (Sum.elim s u) ↔
          Holds ϖ (φ i) (Sum.elim s (u ∘ e)) := by
      rw [Formula.realize_relabel]
      have heq : (Sum.elim s u ∘ Sum.map id e : A ⊕ B → Pointed K ϖ) =
          Sum.elim s (u ∘ e) := by
        funext a
        cases a <;> rfl
      exact (congrArg (Holds ϖ (φ i)) heq).to_iff
    obtain ⟨u, hu⟩ := satAt_fin (M := Pointed K ϖ) hsat (p' + q') s
      (fun i => (φ i).relabel (Sum.map id e)) (by
        intro J
        let U := J.filterMap id (fun _ _ _ h₁ h₂ => h₁.trans h₂.symm)
        obtain ⟨t, hsort, hδ, havoid⟩ := hwitness U
        refine ⟨t ∘ e.symm, fun i hi => (hrename i _).mpr ?_⟩
        change Holds ϖ (φ i) (Sum.elim s (fun a => t (e.symm (e a))))
        simp only [Equiv.symm_apply_apply]
        cases i with
        | none => exact (holds_sortedAppend ϖ δ s t).mpr ⟨hsort, hδ⟩
        | some Θ =>
          have hm : Θ ∈ U := (Finset.mem_filterMap id).mpr ⟨some Θ, hi, rfl⟩
          exact Formula.realize_not.mpr (havoid ⟨Θ, hm⟩))
    let t : B → K := u ∘ e
    obtain ⟨hsort, hδ⟩ := (holds_sortedAppend ϖ δ s t).mp ((hrename none u).mp (hu none))
    obtain ⟨Θ, hcert, hΘ⟩ := h t hsort hδ
    have hneg : ¬ Holds ϖ (onTuple ⟨Θ, hcert⟩) (Sum.elim s t) :=
      Formula.realize_not.mp ((hrename (some ⟨Θ, hcert⟩) u).mp (hu (some ⟨Θ, hcert⟩)))
    exact hneg ((holds_relabel_append ϖ Θ s t).mpr hΘ)
  obtain ⟨U, hU⟩ := hcover
  let disj : LRVpt.Formula (A ⊕ B) := Formula.iSup fun Θ : U => onTuple Θ.val
  refine ⟨(guard.imp disj).iAlls B, ?_, ?_⟩
  · intro L b c hcert b' c' hδ
    let t := L.assign b' c'
    have hδ' : Holds L.pt δ (appendAssign (L.assign b c) t) := by
      rw [assign_append]
      exact hδ
    have hguard := (holds_sortedAppend L.pt δ (L.assign b c) t).mpr
      ⟨isSorted_assign L b' c', hδ'⟩
    have himp := (Formula.realize_iAlls (M := Pointed L.K L.pt)).mp hcert t
    obtain ⟨Θ, hΘ⟩ := (Formula.realize_iSup (M := Pointed L.K L.pt)).mp
      ((Formula.realize_imp (M := Pointed L.K L.pt)).mp himp hguard)
    have hΘ' := (holds_relabel_append L.pt Θ.val.val (L.assign b c) t).mp hΘ
    rw [assign_append] at hΘ'
    exact Θ.val.property L _ _ hΘ'
  · apply (Formula.realize_iAlls (M := Pointed K ϖ)).mpr
    intro t
    apply (Formula.realize_imp (M := Pointed K ϖ)).mpr
    intro hguard
    obtain ⟨ht, hδ⟩ := (holds_sortedAppend ϖ δ s t).mp hguard
    exact (Formula.realize_iSup (M := Pointed K ϖ)).mpr (hU t ht hδ)

end SpecializingHK.PaperI.Section4
