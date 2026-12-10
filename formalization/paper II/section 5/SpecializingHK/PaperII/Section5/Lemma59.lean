import SpecializingHK.PaperII.Section5.Statements
import SpecializingHK.PaperII.Section5.Lemma59Iso
import SpecializingHK.PaperII.Section5.Lemma59Recipes
import FourierSection5.QuestionCU1Control
import Section4.FiniteCover
import «section 6».ClopenCriterion

/-!
# Paper II, Lemma 5.9 (`rv:dep`)

Proof of `SpecializingHK.PaperII.Section5.Lemma59`:
1. Take a global presentation `(n₀, τ)` of `ω` over `𝕊` (Paper I, Lemma 2.2:
   `nonempty_presentation`), yielding an `𝕊`-definable raw family `St_tau` of fibre presentation
   graphs and its regularization `A₀`.
2. For each `p ∈ W`, resolve `X(p)^τ` over `𝕊⟨p⟩` (Paper I, Fact 2.10: `exists_resolution`) and
   promote the resolution to a parameter-free `ChainRecipe` over `𝕊` (`promoteResolution`).
3. By saturation compactness of `M` over the small base `𝕊`
   (`SpecialTransformations.Section4.definable_finite_subcover_index`), finitely many recipes
   `recipes 0, …, recipes (r - 1)` cover `W`; partition `W` into disjoint `𝕊`-definable pieces
   `PieceRaw ν`.
4. Using `FourierSection5.Bdd.rvControlled_rvFibre` (normal form of quantifier-free formulas in
   ACVF), find finitely many polynomials `R_1, …, R_N ∈ VF(𝕊)[z_1, …, z_l]` whose `rv`-values at
   `p, p' ∈ W` determine both the piece index `ν` and the resolved `RV` label set `(A^♭_p)_RV`.
5. Glue the piece-wise relations `∃ q, ResolvedAt ν p x q ∧ ResolvedAt ν p' y q` on
   `PieceRaw ν × PieceRaw ν` into a single `𝕊`-definable set `Φ`, and construct the measure-
   preserving essential bijection `F : U.domain → U'.domain` over `𝕊⟨p, p'⟩` via
   `Lemma59Iso.exists_iso_of_same_labels`.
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
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.Section9
open DiamondIntegral.Section2 (VF Gamma finiteValue rvFiniteValue rvFiniteValue_val rv_zero)
open DiamondIntegral.Section3
open DiamondIntegral.Section6 (gamma_real_codes_iff finiteValue_named rv_scalarCode_definable)
open FourierSection2

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI.Section2
open SpecializingHK.PaperI.Section5
open Lemma59Recipes

section Helpers

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The `VF`-points of a paper-I base `S`. -/
private def vfPointsOf59 (S : PaperBase M) : Set M :=
  {x | x ∈ (S.base : Set M) ∧ iVF x}

private theorem closure_vfPointsOf59_real (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) :
    (closureBase (⟨vfPointsOf59 S, ∅⟩ : Base (M := M))).real = (S.base : Set M) := by
  apply Set.Subset.antisymm
  · rintro x ⟨σ, hx⟩
    apply S.isBase.dclClosed
    exact ⟨σ, ((dcl_base_empty_iff (vfPointsOf59 S) σ x).mp hx).mono (fun _ h => h.1)⟩
  · intro c hcS
    rcases TypedModelMap.sort_cover (M := M) c with hv | hr
    · exact (subset_closureBase _).1 ⟨hcS, hv⟩
    · obtain ⟨a, haS, haVF, hac⟩ := S.isBase.vfGenerated c hcS hr
      have ha' : a ∈ (closureBase (⟨vfPointsOf59 S, ∅⟩ : Base (M := M))).real :=
        (subset_closureBase _).1 ⟨haS, haVF⟩
      have h := Setting.closureBase_real_fun_mem hc (⟨vfPointsOf59 S, ∅⟩ : Base (M := M))
        Fn.rvMap ![a] (fun i => by fin_cases i; exact ha')
      rw [← hac]
      exact h

private theorem exists_vf_value_gt_one59 (S : PaperBase M) :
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
    show DiamondIntegral.Section2.vfValue x = (rvFiniteValue t).val
    rw [rvFiniteValue_val]
    exact congrArg Values.vrv hrv
  exact ⟨x, hx0, haS, hval ▸ hδ1⟩

/-- A paper-I base `S : PaperBase M` gives a Fourier-ACVF `Setting M` with the same real base. -/
private def toFourierSetting59 (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) : Setting M :=
  let A := vfPointsOf59 S
  have hA : Cardinal.mk A < S.κ :=
    (Cardinal.mk_le_mk_of_subset (fun _ hx => hx.1 : A ⊆ (S.base : Set M))).trans_lt S.small
  let x : VF M := Classical.choose (exists_vf_value_gt_one59 S)
  have hxSpec := Classical.choose_spec (exists_vf_value_gt_one59 S)
  let hx0 : x ≠ 0 := Classical.choose hxSpec
  have hxMem : x.val ∈ (S.base : Set M) := (Classical.choose_spec hxSpec).1
  have hxGt : (1 : Gamma M) < finiteValue x hx0 := (Classical.choose_spec hxSpec).2
  { hc := hc
    C := S.toBaseContext
    Ξ := (closureBase (⟨A, ∅⟩ : Base (M := M))).gamma
    hΞ := IntegrationInACVF.Section6.closureBase_gamma_small S.uncountable _ hA
      (by simpa using Cardinal.aleph0_pos.trans S.uncountable)
    generated := ⟨A, ∅, fun _ hx => hx.1, Set.empty_subset _, fun _ hx => hx.2,
      IntegrationInACVF.Section6.gammaBase_eq_of_components (closure_vfPointsOf59_real hc S) rfl⟩
    γ := finiteValue x hx0
    hγ := (gamma_real_codes_iff hc A _).mpr
      (finiteValue_named x hx0
        (show A.Definable LRV {z : Fin 1 → M | z 0 = x.val} from
          (Set.DefinableFun.proj LRV).ofPred_eq
            (LRV.definableFun_const _ (⟨hxMem, x.property⟩ : x.val ∈ A))))
    hγ1 := hxGt }

omit [M ⊨ Axioms.ACVF] in
private theorem definable_exists59 {α β : Type} [Finite β] {S_base : Set M}
    {P : (α → M) → (β → M) → Prop}
    (hP : S_base.Definable LRV {w : α ⊕ β → M | P (w ∘ Sum.inl) (w ∘ Sum.inr)}) :
    S_base.Definable LRV {z : α → M | ∃ x : β → M, P z x} := by
  convert hP.exists_of_finite using 1
  ext z
  simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr]

omit [M ⊨ Axioms.ACVF] in
private theorem definable_exists_index59 {α ι : Type} [Finite ι] {S_base : Set M}
    {P : ι → (α → M) → Prop}
    (hP : ∀ i : ι, S_base.Definable LRV {z : α → M | P i z}) :
    S_base.Definable LRV {z : α → M | ∃ i : ι, P i z} := by
  have h := Set.definable_iUnion_of_finite hP
  have heq : (⋃ i : ι, {z : α → M | P i z}) = {z : α → M | ∃ i : ι, P i z} := by
    ext z
    exact Set.mem_iUnion
  rwa [heq] at h

/-- Raw coordinate map repacking `(a, (y, (t, u)))` into `((Fin.append a y, t), u)`. -/
private def tauPack {l k m : ℕ} (w : Fin l ⊕ (Fin k ⊕ Fin (m + 1)) → M) :
    (Fin (l + k) ⊕ Fin m) ⊕ Fin 1 → M
  | .inl (.inl idx) => Fin.addCases (fun i => w (.inl i)) (fun i => w (.inr (.inl i))) idx
  | .inl (.inr j) => w (.inr (.inr (Fin.castAdd 1 j)))
  | .inr o => w (.inr (.inr (Fin.natAdd m o)))

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
private theorem tauPack_definableMap [LRV.Structure M] (S_base : Set M) (l k m : ℕ) :
    S_base.DefinableMap LRV (tauPack (M := M) (l := l) (k := k) (m := m)) := by
  rintro ((idx | j) | o)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
    · simp only [tauPack, Fin.addCases_left]
      exact Set.DefinableFun.proj LRV
    · simp only [tauPack, Fin.addCases_right]
      exact Set.DefinableFun.proj LRV
  · exact Set.DefinableFun.proj LRV
  · exact Set.DefinableFun.proj LRV

private def prependCodes {l k m : ℕ} (p_param : Fin l → VF M) (z : Fin k ⊕ Fin m → M) :
    Fin (l + k) ⊕ Fin m → M :=
  Sum.elim (Fin.addCases (vfTup p_param) (z ∘ Sum.inl)) (z ∘ Sum.inr)

omit [M ⊨ Axioms.ACVF] in
private theorem prependCodes_mixedValues {l k m : ℕ} (p_param : Fin l → VF M)
    (q : (rawMixedSpace (M := M) k m).Carrier) :
    prependCodes p_param (mixedValues q) = mixedValues (Fin.append p_param q.1, q.2) := by
  funext u
  cases u with
  | inl idx =>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
    · simp [prependCodes, mixedValues, vfValues, vfTup]
    · simp [prependCodes, mixedValues, vfValues]
  | inr j => rfl

private def prependRealMap (T : PaperBase M) {l k m : ℕ} (p_param : Fin l → VF M)
    (hpT : ∀ i : Fin l, (p_param i).val ∈ (T.base : Set M)) :
    Map (DefSet.univ (rawMixedSpace (M := M) k m) (T.base : Set M))
      (DefSet.univ (rawMixedSpace (M := M) (l + k) m) (T.base : Set M)) :=
  Map.ofCodes _ (fun q => (Fin.append p_param q.1, q.2)) (prependCodes p_param)
    (by
      rintro (idx | j)
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
        · simp only [prependCodes, Sum.elim_inl, Fin.addCases_left]
          exact LRV.definableFun_const _ (hpT i)
        · simp only [prependCodes, Sum.elim_inl, Fin.addCases_right]
          exact Set.DefinableFun.proj LRV
      · exact Set.DefinableFun.proj LRV)
    (by
      intro c
      let q := (rawMixedSpace (M := M) k m).decode c
      have hq : mixedValues q = c.val := mixedValues_decode c
      rw [← hq, prependCodes_mixedValues]
      exact mixedValues_mem_domain _)
    (by
      intro c
      let q := (rawMixedSpace (M := M) k m).decode c
      have hq : mixedValues q = c.val := mixedValues_decode c
      apply mixedValues_injective
      refine (mixedValues_decode _).trans ?_
      change prependCodes p_param c.val = mixedValues (Fin.append p_param q.1, q.2)
      rw [← hq, prependCodes_mixedValues])

/-- Pull back a global presentation `P` of `ω` on `X` to a fibre `(A_U, ω_U)` over `T ⊇ S`. -/
private def fibrePresentation (hc : CanonicalStructure.IsCanonical (M := M))
    {S T : PaperBase M} (hST : S.base ≤ T.base) {l k m : ℕ}
    {X : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) (l + k) m)}
    {ω : GammaGroundVolumeForm hc S.toGammaGroundContext.base X}
    (P : Presentation hc S X ω)
    (p_param : Fin l → VF M) (hpT : ∀ i : Fin l, (p_param i).val ∈ (T.base : Set M))
    (A_U : GammaGroundDefSet hc T.toGammaGroundContext.base (rawMixedSpace (M := M) k m))
    (ω_U : GammaGroundVolumeForm hc T.toGammaGroundContext.base A_U)
    (hdom : ∀ (y : Fin k → VF M) (t : Fin m → CanonicalRV.RVSort M),
      (y, t) ∈ A_U.carrier ↔ (Fin.append p_param y, t) ∈ X.carrier)
    (hform : ∀ (y : Fin k → VF M) (t : Fin m → CanonicalRV.RVSort M)
      (hy : (y, t) ∈ A_U.carrier) (hx : (Fin.append p_param y, t) ∈ X.carrier),
      gammaGroundFormValue ω_U ⟨(y, t), hy⟩ = gammaGroundFormValue ω ⟨(Fin.append p_param y, t), hx⟩) :
    Presentation hc T A_U ω_U :=
  let hreal : S.toGammaGroundContext.base.real ⊆ T.toGammaGroundContext.base.real :=
    fun _ hx => hST hx
  let hγ : S.toGammaGroundContext.base.gamma ⊆ T.toGammaGroundContext.base.gamma :=
    fun _ ⟨t, ht, htv⟩ => ⟨t, hST ht, htv⟩
  let X_T : GammaGroundDefSet hc T.toGammaGroundContext.base
      (rawMixedSpace (M := M) (l + k) m) :=
    X.monoBase hreal hγ
  let emb : GammaGroundMap A_U X_T :=
    GammaGroundMap.ofGlobal A_U X_T (prependRealMap T p_param hpT)
      (fun q => (hdom q.val.1 q.val.2).mp q.property)
  let P_map_T : GammaGroundMap X_T
      (GammaGroundDefSet.univ hc T.toGammaGroundContext.base (rawRVSpace (M := M) 1)) :=
    P.map.monoBase hreal hγ
  { exponent := P.exponent
    exponent_pos := P.exponent_pos
    map := P_map_T.comp emb
    ne_infinity := fun q =>
      P.ne_infinity ⟨(Fin.append p_param q.val.1, q.val.2), (hdom q.val.1 q.val.2).mp q.property⟩
    spec := fun q => by
      rw [hform q.val.1 q.val.2 q.property ((hdom q.val.1 q.val.2).mp q.property)]
      exact P.spec ⟨(Fin.append p_param q.val.1, q.val.2), (hdom q.val.1 q.val.2).mp q.property⟩ }

private theorem mem_stageCarrier_tauPack_iff
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) {l k m : ℕ}
    {X : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) (l + k) m)}
    {ω : GammaGroundVolumeForm hc S.toGammaGroundContext.base X}
    (P : Presentation hc S X ω)
    (p_param : Fin l → VF M) (v : Fin k → VF M) (t_ext : Fin (m + 1) → CanonicalRV.RVSort M) :
    (v, t_ext) ∈ stageCarrier
      (tauPack ⁻¹' ((rawMixedSpace (M := M) (l + k) m).relation (rawRVSpace (M := M) 1) P.map.graph))
      (vfTup p_param) ↔
      ∃ hx : (Fin.append p_param v, fun j => t_ext (Fin.castAdd 1 j)) ∈ X.carrier,
        (P.map ⟨(Fin.append p_param v, fun j => t_ext (Fin.castAdd 1 j)), hx⟩).val =
          (fun o => t_ext (Fin.natAdd m o)) := by
  let G_tau := (rawMixedSpace (M := M) (l + k) m).relation (rawRVSpace (M := M) 1) P.map.graph
  let t : Fin m → CanonicalRV.RVSort M := fun j => t_ext (Fin.castAdd 1 j)
  let u : Fin 1 → CanonicalRV.RVSort M := fun o => t_ext (Fin.natAdd m o)
  have hpack : tauPack (Sum.elim (vfTup p_param) (mixedValues (v, t_ext))) =
      Sum.elim (mixedValues (Fin.append p_param v, t)) (rvValues u) := by
    funext idx
    rcases idx with (idx | j) | o
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
      · simp [tauPack, mixedValues, vfValues, vfTup]
      · simp [tauPack, mixedValues, vfValues]
    · rfl
    · rfl
  let c₁ : (rawMixedSpace (M := M) (l + k) m).domain :=
    ⟨mixedValues (Fin.append p_param v, t), mixedValues_mem_domain _⟩
  let c₂ : (rawRVSpace (M := M) 1).domain := ⟨rvValues u, ⟨u, rfl⟩⟩
  have hdec₁ : (rawMixedSpace (M := M) (l + k) m).decode c₁ = (Fin.append p_param v, t) :=
    decode_mixedValues _
  have hdec₂ : (rawRVSpace (M := M) 1).decode c₂ = u := by
    apply rvValues_injective
    exact Space.ofEmbedding_decode _ _ _ c₂
  have hrel := (rawMixedSpace (M := M) (l + k) m).relation_decode (rawRVSpace (M := M) 1)
    P.map.graph c₁ c₂
  change tauPack (Sum.elim (vfTup p_param) (mixedValues (v, t_ext))) ∈ G_tau ↔ _
  rw [hpack]
  refine hrel.trans ?_
  rw [hdec₁, hdec₂]
  constructor
  · rintro ⟨q, hq, hPq⟩
    have hx : (Fin.append p_param v, t) ∈ X.carrier := hq ▸ q.property
    have hqe : q = ⟨(Fin.append p_param v, t), hx⟩ := Subtype.ext hq
    exact ⟨hx, hqe ▸ hPq⟩
  · rintro ⟨hx, hPq⟩
    exact ⟨⟨(Fin.append p_param v, t), hx⟩, rfl, hPq⟩

private theorem graphTau_carrier_eq_stageCarrier
    (hc : CanonicalStructure.IsCanonical (M := M))
    {S T : PaperBase M} (hST : S.base ≤ T.base) {l k m : ℕ}
    {X : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) (l + k) m)}
    {ω : GammaGroundVolumeForm hc S.toGammaGroundContext.base X}
    (P : Presentation hc S X ω)
    (p_param : Fin l → VF M) (hpT : ∀ i : Fin l, (p_param i).val ∈ (T.base : Set M))
    (A_U : GammaGroundDefSet hc T.toGammaGroundContext.base (rawMixedSpace (M := M) k m))
    (hfin_U : ∀ y : Fin k → VF M, {t | (y, t) ∈ A_U.carrier}.Finite)
    (ω_U : GammaGroundVolumeForm hc T.toGammaGroundContext.base A_U)
    (hdom : ∀ (y : Fin k → VF M) (t : Fin m → CanonicalRV.RVSort M),
      (y, t) ∈ A_U.carrier ↔ (Fin.append p_param y, t) ∈ X.carrier)
    (hform : ∀ (y : Fin k → VF M) (t : Fin m → CanonicalRV.RVSort M)
      (hy : (y, t) ∈ A_U.carrier) (hx : (Fin.append p_param y, t) ∈ X.carrier),
      gammaGroundFormValue ω_U ⟨(y, t), hy⟩ = gammaGroundFormValue ω ⟨(Fin.append p_param y, t), hx⟩) :
    let U : Obj hc T k := ⟨m, A_U, hfin_U, ω_U⟩
    let P_U := fibrePresentation hc hST P p_param hpT A_U ω_U hdom hform
    let G_tau := (rawMixedSpace (M := M) (l + k) m).relation (rawRVSpace (M := M) 1) P.map.graph
    let St_tau : RawStage M l k (m + 1) := tauPack ⁻¹' G_tau
    Section5.carrier (graphTau U P_U) = stageCarrier St_tau (vfTup p_param) := by
  intro U P_U G_tau St_tau
  rw [graphTau_carrier]
  ext ⟨v, t_ext⟩
  rw [mem_stageCarrier_tauPack_iff hc S P p_param v t_ext]
  let t : Fin m → CanonicalRV.RVSort M := fun j => t_ext (Fin.castAdd 1 j)
  let u : Fin 1 → CanonicalRV.RVSort M := fun o => t_ext (Fin.natAdd m o)
  have ht_ext : Fin.append t u = t_ext := by
    funext idx
    refine Fin.addCases (fun j => ?_) (fun o => ?_) idx
    · simp [t]
    · simp [u]
  constructor
  · rintro ⟨q, hq⟩
    have hv : q.val.1 = v := congrArg Prod.fst hq
    have hrv : Fin.append q.val.2 (P_U.map q).val = t_ext := congrArg Prod.snd hq
    have ht : q.val.2 = t := by
      funext j
      simpa only [t, Fin.append_left] using
        congrFun hrv (Fin.castAdd 1 j)
    have hu : (P_U.map q).val = u := by
      funext o
      exact (Fin.append_right q.val.2 (P_U.map q).val o).symm.trans
        (congrFun hrv (Fin.natAdd m o))
    have hq_val : q.val = (v, t) := Prod.ext hv ht
    have hy : (v, t) ∈ A_U.carrier := hq_val ▸ q.property
    have hx : (Fin.append p_param v, t) ∈ X.carrier := (hdom v t).mp hy
    have hqe : q = ⟨(v, t), hy⟩ := Subtype.ext hq_val
    refine ⟨hx, ?_⟩
    rw [hqe] at hu
    exact hu
  · rintro ⟨hx, hPu⟩
    have hy : (v, t) ∈ A_U.carrier := (hdom v t).mpr hx
    refine ⟨⟨(v, t), hy⟩, Prod.ext rfl ?_⟩
    change Fin.append t (P.map ⟨(Fin.append p_param v, t), hx⟩).val = t_ext
    rw [hPu, ht_ext]

end Helpers

/-- **Lemma 5.9.** -/
theorem lemma59 {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) :
    Lemma59 (G := G) hc := by
  intro S l k m W hW X ω _hXW hXfin
  -- Step 1: Global presentation `P` of `ω` over `S`
  obtain ⟨P⟩ := nonempty_presentation hc S X ω
  let G_tau : Set ((Fin (l + k) ⊕ Fin m) ⊕ Fin 1 → M) :=
    (rawMixedSpace (M := M) (l + k) m).relation (rawRVSpace (M := M) 1) P.map.graph
  have hG_tau : (S.base : Set M).Definable LRV G_tau := (realMap S P.map).graph_definable
  let St_tau : RawStage M l k (m + 1) := tauPack ⁻¹' G_tau
  have hSt_tau : (S.base : Set M).Definable LRV St_tau :=
    hG_tau.preimage_map (tauPack_definableMap (S.base : Set M) l k m)
  let A₀ : RawStage M l k (k + (m + 1)) := regNextStage St_tau
  have hA₀ : (S.base : Set M).Definable LRV A₀ := regNextStage_definable hSt_tau

  -- Step 2: Pointwise resolution & recipe promotion, followed by saturation compactness
  let RecipePkg := Σ r_end : ℕ, ChainRecipe (S.base : Set M) l k (k + (m + 1)) r_end
  let Locus (ρ : RecipePkg) : Set (Fin l → M) := ρ.2.validResolutionLocus A₀
  have hLocus (ρ : RecipePkg) : (S.base : Set M).Definable LRV (Locus ρ) :=
    ρ.2.validResolutionLocus_definable hA₀
  have hCover : ∀ a ∈ vfTup '' W, ∃ c ∈ Set.range Locus, a ∈ c := by
    rintro _ ⟨p, _hpW, rfl⟩
    let G_p : Section5.DefSet ((ext hc S p).base : Set M) k (m + 1) :=
      stageDefSet hc hSt_tau (vfTup p) (subset_dclWith (S.base : Set M) (vfTup p))
    have hG_p_car : Section5.carrier (Section5.canonicalImage G_p) =
        stageCarrier A₀ (vfTup p) := by
      rw [Section5.canonicalImage_carrier, stageDefSet_carrier, stageCarrier_regNextStage]
    obtain ⟨Res₀⟩ := exists_resolution (ext hc S p) G_p
    obtain ⟨θ, hθ⟩ := ChainRecipe.promoteResolution hc p hA₀ hG_p_car Res₀
    exact ⟨Locus ⟨Res₀.l, θ⟩, ⟨⟨Res₀.l, θ⟩, rfl⟩, hθ⟩
  obtain ⟨D_cov, hD_fin, hD_sub, hD_cov⟩ :=
    definable_finite_subcover_index S.saturated (S.base : Set M) S.small
      (vfTup '' W) hW (Set.range Locus)
      (by rintro _ ⟨ρ, rfl⟩; exact hLocus ρ) hCover
  let _ : Fintype D_cov := hD_fin.fintype
  let r := Fintype.card D_cov
  let eD : Fin r ≃ D_cov := (Fintype.equivFin D_cov).symm
  have hChoose (ν : Fin r) : ∃ ρ : RecipePkg, Locus ρ = (eD ν).val := by
    obtain ⟨ρ, hρ⟩ := hD_sub (eD ν).property
    exact ⟨ρ, hρ⟩
  let recipes (ν : Fin r) : RecipePkg := Classical.choose (hChoose ν)
  have hrecipes_eq (ν : Fin r) : Locus (recipes ν) = (eD ν).val :=
    Classical.choose_spec (hChoose ν)
  have hW_cov (p : Fin l → VF M) (hp : p ∈ W) : ∃ ν : Fin r, vfTup p ∈ Locus (recipes ν) := by
    obtain ⟨c, hcD, hpc⟩ := hD_cov (vfTup p) ⟨p, hp, rfl⟩
    let ν := eD.symm ⟨c, hcD⟩
    refine ⟨ν, ?_⟩
    rw [hrecipes_eq ν, Equiv.apply_symm_apply]
    exact hpc

  -- Step 3: Disjoint `𝕊`-definable partition `PieceRaw ν` of `vfTup '' W`
  let PieceRaw (ν : Fin r) : Set (Fin l → M) :=
    {a | a ∈ vfTup '' W ∧ a ∈ Locus (recipes ν) ∧
      ∀ μ : {μ : Fin r // μ < ν}, a ∉ Locus (recipes μ.val)}
  have hPieceRaw (ν : Fin r) : (S.base : Set M).Definable LRV (PieceRaw ν) := by
    have hEarlier : (S.base : Set M).Definable LRV
        {a : Fin l → M | ∀ μ : {μ : Fin r // μ < ν}, a ∉ Locus (recipes μ.val)} := by
      have h := Set.definable_iInter_of_finite
        (fun μ : {μ : Fin r // μ < ν} => (hLocus (recipes μ.val)).compl)
      convert h using 1
      ext a
      simp only [Set.mem_iInter, Set.mem_compl_iff]
      rfl
    exact hW.inter ((hLocus (recipes ν)).inter hEarlier)
  have hPiece_cover (p : Fin l → VF M) (hp : p ∈ W) :
      ∃ ν : Fin r, vfTup p ∈ PieceRaw ν := by
    obtain ⟨ν₁, hν₁⟩ := hW_cov p hp
    have hex : ∃ n : ℕ, ∃ hnr : n < r, vfTup p ∈ Locus (recipes ⟨n, hnr⟩) :=
      ⟨ν₁.val, ν₁.isLt, hν₁⟩
    let n₀ := Nat.find hex
    obtain ⟨hn₀, hmem₀⟩ := Nat.find_spec hex
    refine ⟨⟨n₀, hn₀⟩, ⟨p, hp, rfl⟩, hmem₀, ?_⟩
    rintro ⟨μ, hμ⟩ hμ_mem
    exact Nat.find_min hex hμ ⟨μ.isLt, hμ_mem⟩
  have hPiece_disj {a : Fin l → M} {ν₁ ν₂ : Fin r}
      (h₁ : a ∈ PieceRaw ν₁) (h₂ : a ∈ PieceRaw ν₂) : ν₁ = ν₂ := by
    rcases lt_trichotomy ν₁ ν₂ with hlt | heq | hgt
    · exact False.elim (h₂.2.2 ⟨ν₁, hlt⟩ h₁.2.1)
    · exact heq
    · exact False.elim (h₁.2.2 ⟨ν₂, hgt⟩ h₂.2.1)

  -- Step 4: Polynomial RV control of piece membership and resolved RV labels
  let Sf : Setting M := toFourierSetting59 hc S
  have hCtrl_piece (ν : Fin r) :
      FourierSection5.Bdd.RVControlled Sf W
        (fun a b => vfTup a.val ∈ PieceRaw ν ↔ vfTup b.val ∈ PieceRaw ν) := by
    let PieceRV0 : Set (Fin l ⊕ Fin 0 → M) := (fun z => z ∘ Sum.inl) ⁻¹' PieceRaw ν
    have hDef0 : (Sf.C.base : Set M).Definable LRV PieceRV0 :=
      (hPieceRaw ν).preimage_comp Sum.inl
    obtain ⟨N₀, P₀, hP₀, hEq₀⟩ :=
      FourierSection5.Bdd.rvControlled_rvFibre Sf W PieceRV0 hDef0
    refine ⟨N₀, P₀, hP₀, fun a b hab => ?_⟩
    have hfib := Set.ext_iff.mp (hEq₀ a b hab) Fin.elim0
    exact hfib
  have hCtrl_lbl (ν : Fin r) :
      FourierSection5.Bdd.RVControlled Sf W
        (fun a b => SpecialTransformations.Section8.rvFibre ((recipes ν).2.labelsRaw A₀) a.val =
          SpecialTransformations.Section8.rvFibre ((recipes ν).2.labelsRaw A₀) b.val) :=
    FourierSection5.Bdd.rvControlled_rvFibre Sf W ((recipes ν).2.labelsRaw A₀)
      ((recipes ν).2.labelsRaw_definable hA₀)
  let N_piece (ν : Fin r) : ℕ := Classical.choose (hCtrl_piece ν)
  let P_piece (ν : Fin r) : Fin (N_piece ν) → MvPolynomial (Fin l) (VF M) :=
    Classical.choose (Classical.choose_spec (hCtrl_piece ν))
  have hP_piece_spec (ν : Fin r) :=
    Classical.choose_spec (Classical.choose_spec (hCtrl_piece ν))
  let N_lbl (ν : Fin r) : ℕ := Classical.choose (hCtrl_lbl ν)
  let P_lbl (ν : Fin r) : Fin (N_lbl ν) → MvPolynomial (Fin l) (VF M) :=
    Classical.choose (Classical.choose_spec (hCtrl_lbl ν))
  have hP_lbl_spec (ν : Fin r) :=
    Classical.choose_spec (Classical.choose_spec (hCtrl_lbl ν))
  let Idx := (Σ ν : Fin r, Fin (N_piece ν)) ⊕ (Σ ν : Fin r, Fin (N_lbl ν))
  let N := Fintype.card Idx
  let eIdx : Fin N ≃ Idx := (Fintype.equivFin Idx).symm
  let R (i : Fin N) : MvPolynomial (Fin l) (VF M) :=
    match eIdx i with
    | .inl ⟨ν, j⟩ => P_piece ν j
    | .inr ⟨ν, j⟩ => P_lbl ν j
  have hRCoeffs (i : Fin N) : CoeffsIn S (R i) := by
    dsimp only [R]
    cases h : eIdx i with
    | inl νj => exact (hP_piece_spec νj.1).1 νj.2
    | inr νj => exact (hP_lbl_spec νj.1).1 νj.2

  -- Step 5: Global `𝕊`-definable family graph `Φ`
  let ResolvedAt (ν : Fin r) (p_param : Fin l → VF M)
      (x : Section5.Point (M := M) k m)
      (q : Section5.Point (M := M) k (k + (recipes ν).1)) : Prop :=
    ∃ u : Fin 1 → CanonicalRV.RVSort M,
      (x.1, Fin.append x.2 u) ∈ stageCarrier St_tau (vfTup p_param) ∧
      Sum.elim (vfTup p_param)
        (Sum.elim (mixedValues (Section5.canonical (x.1, Fin.append x.2 u))) (mixedValues q)) ∈
          (recipes ν).2.resMapGraph A₀
  let Q_Φ := rawMixedSpace (M := M) (l + l + (k + k)) (m + m)
  let p_w (w : Q_Φ.Carrier) : Fin l → VF M :=
    fun i => w.1 (Fin.castAdd (k + k) (Fin.castAdd l i))
  let p'_w (w : Q_Φ.Carrier) : Fin l → VF M :=
    fun i => w.1 (Fin.castAdd (k + k) (Fin.natAdd l i))
  let x_w (w : Q_Φ.Carrier) : Section5.Point (M := M) k m :=
    (fun i => w.1 (Fin.natAdd (l + l) (Fin.castAdd k i)),
     fun j => w.2 (Fin.castAdd m j))
  let y_w (w : Q_Φ.Carrier) : Section5.Point (M := M) k m :=
    (fun i => w.1 (Fin.natAdd (l + l) (Fin.natAdd k i)),
     fun j => w.2 (Fin.natAdd m j))
  let Φ_carrier : Set Q_Φ.Carrier :=
    {w | ∃ ν : Fin r,
      vfTup (p_w w) ∈ PieceRaw ν ∧
      vfTup (p'_w w) ∈ PieceRaw ν ∧
      ∃ q : Section5.Point (M := M) k (k + (recipes ν).1),
        ResolvedAt ν (p_w w) (x_w w) q ∧
        ResolvedAt ν (p'_w w) (y_w w) q}
  have hRawRes_def (ν : Fin r) : (S.base : Set M).Definable LRV
      {v : (Fin l ⊕ (Fin k ⊕ Fin m)) ⊕ (Fin k ⊕ Fin (k + (recipes ν).1)) → M |
        ∃ uz : Fin 1 → M, uz ∈ (rawRVSpace (M := M) 1).domain ∧
          Sum.elim (fun i => v (.inl (.inl i)))
            (Sum.elim (fun i => v (.inl (.inr (.inl i))))
              (Fin.addCases (fun j => v (.inl (.inr (.inr j)))) uz)) ∈ St_tau ∧
          Sum.elim (fun i => v (.inl (.inl i)))
            (Sum.elim
              (Sum.elim (fun i => v (.inl (.inr (.inl i))))
                (Fin.addCases (fun i => iRv (v (.inl (.inr (.inl i)))))
                  (Fin.addCases (fun j => v (.inl (.inr (.inr j)))) uz)))
              (v ∘ Sum.inr)) ∈ (recipes ν).2.resMapGraph A₀} := by
    apply definable_exists59
    let V1 := ((Fin l ⊕ (Fin k ⊕ Fin m)) ⊕ (Fin k ⊕ Fin (k + (recipes ν).1))) ⊕ Fin 1
    have hUdom : (S.base : Set M).Definable LRV
        {w : V1 → M | w ∘ Sum.inr ∈ (rawRVSpace (M := M) 1).domain} :=
      ((rawRVSpace (M := M) 1).definable_domain (S.base : Set M)).preimage_comp Sum.inr
    have hMapSt : (S.base : Set M).DefinableMap LRV (fun w : V1 → M =>
        Sum.elim (fun i => w (.inl (.inl (.inl i))))
          (Sum.elim (fun i => w (.inl (.inl (.inr (.inl i)))))
            (Fin.addCases (fun j => w (.inl (.inl (.inr (.inr j))))) (w ∘ Sum.inr)))) := by
      rintro (i | (i | idx))
      · exact Set.DefinableFun.proj LRV
      · exact Set.DefinableFun.proj LRV
      · refine Fin.addCases (fun j => ?_) (fun o => ?_) idx
        · simp only [Sum.elim_inr, Fin.addCases_left]
          exact Set.DefinableFun.proj LRV
        · simp only [Sum.elim_inr, Fin.addCases_right]
          exact Set.DefinableFun.proj LRV
    have hMapRes : (S.base : Set M).DefinableMap LRV (fun w : V1 → M =>
        Sum.elim (fun i => w (.inl (.inl (.inl i))))
          (Sum.elim
            (Sum.elim (fun i => w (.inl (.inl (.inr (.inl i)))))
              (Fin.addCases (fun i => iRv (w (.inl (.inl (.inr (.inl i))))))
                (Fin.addCases (fun j => w (.inl (.inl (.inr (.inr j))))) (w ∘ Sum.inr))))
            (fun u => w (.inl (.inr u))))) := by
      rintro (i | ((i | idx) | u))
      · exact Set.DefinableFun.proj LRV
      · exact Set.DefinableFun.proj LRV
      · refine Fin.addCases (fun i => ?_) (fun idx2 => ?_) idx
        · simp only [Sum.elim_inr, Sum.elim_inl, Fin.addCases_left]
          exact rv_scalarCode_definable (Set.DefinableFun.proj LRV)
        · refine Fin.addCases (fun j => ?_) (fun o => ?_) idx2
          · simp only [Sum.elim_inr, Sum.elim_inl, Fin.addCases_right, Fin.addCases_left]
            exact Set.DefinableFun.proj LRV
          · simp only [Sum.elim_inr, Sum.elim_inl, Fin.addCases_right]
            exact Set.DefinableFun.proj LRV
      · exact Set.DefinableFun.proj LRV
    exact hUdom.inter ((hSt_tau.preimage_map hMapSt).inter
      (((recipes ν).2.resMapGraph_definable hA₀).preimage_map hMapRes))
  have hΦ_raw : (S.base : Set M).Definable LRV (Q_Φ.preimage Φ_carrier) := by
    let Z := Fin (l + l + (k + k)) ⊕ Fin (m + m)
    let rawRes (ν : Fin r) :=
      {v : (Fin l ⊕ (Fin k ⊕ Fin m)) ⊕ (Fin k ⊕ Fin (k + (recipes ν).1)) → M |
        ∃ uz : Fin 1 → M, uz ∈ (rawRVSpace (M := M) 1).domain ∧
          Sum.elim (fun i => v (.inl (.inl i)))
            (Sum.elim (fun i => v (.inl (.inr (.inl i))))
              (Fin.addCases (fun j => v (.inl (.inr (.inr j)))) uz)) ∈ St_tau ∧
          Sum.elim (fun i => v (.inl (.inl i)))
            (Sum.elim
              (Sum.elim (fun i => v (.inl (.inr (.inl i))))
                (Fin.addCases (fun i => iRv (v (.inl (.inr (.inl i)))))
                  (Fin.addCases (fun j => v (.inl (.inr (.inr j)))) uz)))
              (v ∘ Sum.inr)) ∈ (recipes ν).2.resMapGraph A₀}
    let exP (z : Z → M) : Fin l → M :=
      fun i => z (.inl (Fin.castAdd (k + k) (Fin.castAdd l i)))
    let exP' (z : Z → M) : Fin l → M :=
      fun i => z (.inl (Fin.castAdd (k + k) (Fin.natAdd l i)))
    let exX (z : Z → M) : Fin k ⊕ Fin m → M :=
      Sum.elim (fun i => z (.inl (Fin.natAdd (l + l) (Fin.castAdd k i))))
        (fun j => z (.inr (Fin.castAdd m j)))
    let exY (z : Z → M) : Fin k ⊕ Fin m → M :=
      Sum.elim (fun i => z (.inl (Fin.natAdd (l + l) (Fin.natAdd k i))))
        (fun j => z (.inr (Fin.natAdd m j)))
    have hUnion : (S.base : Set M).Definable LRV {z : Z → M | ∃ ν : Fin r,
        exP z ∈ PieceRaw ν ∧ exP' z ∈ PieceRaw ν ∧
        ∃ qz : Fin k ⊕ Fin (k + (recipes ν).1) → M,
          qz ∈ (rawMixedSpace (M := M) k (k + (recipes ν).1)).domain ∧
          Sum.elim (Sum.elim (exP z) (exX z)) qz ∈ rawRes ν ∧
          Sum.elim (Sum.elim (exP' z) (exY z)) qz ∈ rawRes ν} := by
      apply definable_exists_index59
      intro ν
      have hP1 : (S.base : Set M).Definable LRV {z : Z → M | exP z ∈ PieceRaw ν} :=
        (hPieceRaw ν).preimage_map (fun _ => Set.DefinableFun.proj LRV)
      have hP2 : (S.base : Set M).Definable LRV {z : Z → M | exP' z ∈ PieceRaw ν} :=
        (hPieceRaw ν).preimage_map (fun _ => Set.DefinableFun.proj LRV)
      have hQex : (S.base : Set M).Definable LRV {z : Z → M |
          ∃ qz : Fin k ⊕ Fin (k + (recipes ν).1) → M,
            qz ∈ (rawMixedSpace (M := M) k (k + (recipes ν).1)).domain ∧
            Sum.elim (Sum.elim (exP z) (exX z)) qz ∈ rawRes ν ∧
            Sum.elim (Sum.elim (exP' z) (exY z)) qz ∈ rawRes ν} := by
        apply definable_exists59
        let ZQ := Z ⊕ (Fin k ⊕ Fin (k + (recipes ν).1))
        have hQdom :=
          ((rawMixedSpace (M := M) k (k + (recipes ν).1)).definable_domain
            (S.base : Set M)).preimage_comp (Sum.inr : _ → ZQ)
        have hMap1 : (S.base : Set M).DefinableMap LRV (fun w : ZQ → M =>
            Sum.elim (Sum.elim (exP (w ∘ Sum.inl)) (exX (w ∘ Sum.inl))) (w ∘ Sum.inr)) := by
          rintro ((i | (i | j)) | u) <;> exact Set.DefinableFun.proj LRV
        have hMap2 : (S.base : Set M).DefinableMap LRV (fun w : ZQ → M =>
            Sum.elim (Sum.elim (exP' (w ∘ Sum.inl)) (exY (w ∘ Sum.inl))) (w ∘ Sum.inr)) := by
          rintro ((i | (i | j)) | u) <;> exact Set.DefinableFun.proj LRV
        exact hQdom.inter (((hRawRes_def ν).preimage_map hMap1).inter
          ((hRawRes_def ν).preimage_map hMap2))
      exact hP1.inter (hP2.inter hQex)
    have hFull := (Q_Φ.definable_domain (S.base : Set M)).inter hUnion
    convert hFull using 1
    ext z
    have hRawRes_at (ν : Fin r) (p_param : Fin l → VF M)
        (pt : Section5.Point (M := M) k m)
        (q : Section5.Point (M := M) k (k + (recipes ν).1)) :
        Sum.elim (Sum.elim (vfTup p_param) (mixedValues pt)) (mixedValues q) ∈ rawRes ν ↔
          ResolvedAt ν p_param pt q := by
      let v := Sum.elim (Sum.elim (vfTup p_param) (mixedValues pt)) (mixedValues q)
      have htau_eq (u : Fin 1 → CanonicalRV.RVSort M) :
          Sum.elim (fun i => v (.inl (.inl i)))
            (Sum.elim (fun i => v (.inl (.inr (.inl i))))
              (Fin.addCases (fun j => v (.inl (.inr (.inr j)))) (rvValues u))) =
            Sum.elim (vfTup p_param) (mixedValues (pt.1, Fin.append pt.2 u)) := by
        funext idx
        rcases idx with i | (i | idx)
        · rfl
        · rfl
        · refine Fin.addCases (fun j => ?_) (fun o => ?_) idx
          · simp [v, mixedValues, rvValues]
          · simp [v, mixedValues, rvValues]
      have hcan_eq (u : Fin 1 → CanonicalRV.RVSort M) :
          Sum.elim (fun i => v (.inl (.inl i)))
            (Sum.elim
              (Sum.elim (fun i => v (.inl (.inr (.inl i))))
                (Fin.addCases (fun i => iRv (v (.inl (.inr (.inl i)))))
                  (Fin.addCases (fun j => v (.inl (.inr (.inr j)))) (rvValues u))))
              (v ∘ Sum.inr)) =
            Sum.elim (vfTup p_param)
              (Sum.elim (mixedValues (Section5.canonical (pt.1, Fin.append pt.2 u)))
                (mixedValues q)) := by
        funext idx
        rcases idx with i | ((i | idx) | idx)
        · rfl
        · rfl
        · refine Fin.addCases (fun i => ?_) (fun idx2 => ?_) idx
          · simp [v, Section5.canonical, mixedValues, vfValues, rvValues, Section5.rv]
          · refine Fin.addCases (fun j => ?_) (fun o => ?_) idx2
            · simp [v, Section5.canonical, mixedValues, vfValues, rvValues]
            · simp [v, Section5.canonical, mixedValues, vfValues, rvValues]
        · rfl
      change (∃ uz ∈ (rawRVSpace (M := M) 1).domain,
          Sum.elim (fun i => v (.inl (.inl i)))
            (Sum.elim (fun i => v (.inl (.inr (.inl i))))
              (Fin.addCases (fun j => v (.inl (.inr (.inr j)))) uz)) ∈ St_tau ∧
          Sum.elim (fun i => v (.inl (.inl i)))
            (Sum.elim
              (Sum.elim (fun i => v (.inl (.inr (.inl i))))
                (Fin.addCases (fun i => iRv (v (.inl (.inr (.inl i)))))
                  (Fin.addCases (fun j => v (.inl (.inr (.inr j)))) uz)))
              (v ∘ Sum.inr)) ∈ (recipes ν).2.resMapGraph A₀) ↔ _
      constructor
      · rintro ⟨uz, ⟨u, rfl⟩, hst, hres⟩
        rw [htau_eq u] at hst
        rw [hcan_eq u] at hres
        exact ⟨u, hst, hres⟩
      · rintro ⟨u, hst, hres⟩
        refine ⟨rvValues u, ⟨u, rfl⟩, ?_, ?_⟩
        · rw [htau_eq u]; exact hst
        · rw [hcan_eq u]; exact hres
    constructor
    · rintro ⟨hz, hΦ⟩
      let w := Q_Φ.decode ⟨z, hz⟩
      have hw : mixedValues w = z := mixedValues_decode ⟨z, hz⟩
      have hp_eq : exP z = vfTup (p_w w) := by
        funext i; exact (congrFun hw (.inl (Fin.castAdd (k + k) (Fin.castAdd l i)))).symm
      have hp'_eq : exP' z = vfTup (p'_w w) := by
        funext i; exact (congrFun hw (.inl (Fin.castAdd (k + k) (Fin.natAdd l i)))).symm
      have hx_eq : exX z = mixedValues (x_w w) := by
        funext u
        cases u with
        | inl i => exact (congrFun hw (.inl (Fin.natAdd (l + l) (Fin.castAdd k i)))).symm
        | inr j => exact (congrFun hw (.inr (Fin.castAdd m j))).symm
      have hy_eq : exY z = mixedValues (y_w w) := by
        funext u
        cases u with
        | inl i => exact (congrFun hw (.inl (Fin.natAdd (l + l) (Fin.natAdd k i)))).symm
        | inr j => exact (congrFun hw (.inr (Fin.natAdd m j))).symm
      obtain ⟨ν, hp1, hp2, q, hrx, hry⟩ := hΦ
      refine ⟨hz, ν, hp_eq.symm ▸ hp1, hp'_eq.symm ▸ hp2,
        mixedValues q, mixedValues_mem_domain q, ?_, ?_⟩
      · rw [hp_eq, hx_eq]; exact (hRawRes_at ν (p_w w) (x_w w) q).mpr hrx
      · rw [hp'_eq, hy_eq]; exact (hRawRes_at ν (p'_w w) (y_w w) q).mpr hry
    · rintro ⟨hz, ν, hp1, hp2, qz, hqdom, hrx, hry⟩
      let w := Q_Φ.decode ⟨z, hz⟩
      have hw : mixedValues w = z := mixedValues_decode ⟨z, hz⟩
      have hp_eq : exP z = vfTup (p_w w) := by
        funext i; exact (congrFun hw (.inl (Fin.castAdd (k + k) (Fin.castAdd l i)))).symm
      have hp'_eq : exP' z = vfTup (p'_w w) := by
        funext i; exact (congrFun hw (.inl (Fin.castAdd (k + k) (Fin.natAdd l i)))).symm
      have hx_eq : exX z = mixedValues (x_w w) := by
        funext u
        cases u with
        | inl i => exact (congrFun hw (.inl (Fin.natAdd (l + l) (Fin.castAdd k i)))).symm
        | inr j => exact (congrFun hw (.inr (Fin.castAdd m j))).symm
      have hy_eq : exY z = mixedValues (y_w w) := by
        funext u
        cases u with
        | inl i => exact (congrFun hw (.inl (Fin.natAdd (l + l) (Fin.natAdd k i)))).symm
        | inr j => exact (congrFun hw (.inr (Fin.natAdd m j))).symm
      let q := (rawMixedSpace (M := M) k (k + (recipes ν).1)).decode ⟨qz, hqdom⟩
      have hq : mixedValues q = qz := mixedValues_decode ⟨qz, hqdom⟩
      rw [hp_eq, hx_eq, ← hq] at hrx
      rw [hp'_eq, hy_eq, ← hq] at hry
      exact ⟨hz, ν, hp_eq ▸ hp1, hp'_eq ▸ hp2, q,
        (hRawRes_at ν (p_w w) (x_w w) q).mp hrx,
        (hRawRes_at ν (p'_w w) (y_w w) q).mp hry⟩
  let Φ : GammaGroundDefSet hc S.toGammaGroundContext.base Q_Φ :=
    GammaGroundDefSet.ofReal ⟨Φ_carrier, hΦ_raw⟩

  -- Step 6: Verify the isomorphism family property for any `p, p' ∈ W` with matching `rv ∘ R`
  refine ⟨N, R, Φ, hRCoeffs, ?_⟩
  intro p hpW p' hp'W hRVeq U U' hU hU'
  rcases U with ⟨u_ar, A_U, hfin_U, ω_U⟩
  rcases U' with ⟨u'_ar, A_U', hfin_U', ω_U'⟩
  obtain ⟨hm_u, hdom_U, hform_U⟩ := hU
  obtain ⟨hm_u', hdom_U', hform_U'⟩ := hU'
  dsimp only at hm_u hm_u'
  subst u_ar
  subst u'_ar

  -- Both `p` and `p'` lie in the same piece `PieceRaw ν₀` and have the same resolved RV labels
  obtain ⟨ν₀, hp_piece⟩ := hPiece_cover p hpW
  have hpiece_iff : vfTup p ∈ PieceRaw ν₀ ↔ vfTup p' ∈ PieceRaw ν₀ := by
    apply (hP_piece_spec ν₀).2 ⟨p, hpW⟩ ⟨p', hp'W⟩
    intro j
    let idx := eIdx.symm (.inl ⟨ν₀, j⟩)
    have hRidx : R idx = P_piece ν₀ j := by
      dsimp only [R]
      rw [Equiv.apply_symm_apply]
    simpa only [hRidx] using hRVeq idx
  have hp'_piece : vfTup p' ∈ PieceRaw ν₀ := hpiece_iff.mp hp_piece
  have hlbl_eq : SpecialTransformations.Section8.rvFibre ((recipes ν₀).2.labelsRaw A₀) p =
      SpecialTransformations.Section8.rvFibre ((recipes ν₀).2.labelsRaw A₀) p' := by
    apply (hP_lbl_spec ν₀).2 ⟨p, hpW⟩ ⟨p', hp'W⟩
    intro j
    let idx := eIdx.symm (.inr ⟨ν₀, j⟩)
    have hRidx : R idx = P_lbl ν₀ j := by
      dsimp only [R]
      rw [Equiv.apply_symm_apply]
    simpa only [hRidx] using hRVeq idx

  -- Set up the joint base `T = 𝕊⟨p, p'⟩` and fibre presentations `P_U, P_U'`
  let T := ext hc S (Fin.append p p')
  have hST : S.base ≤ T.base := le_ext hc S (Fin.append p p')
  have hpT (i : Fin l) : (p i).val ∈ (T.base : Set M) := by
    have hmem := S.mem_extend hc (vfTup (Fin.append p p')) (vfTup_iVF (Fin.append p p'))
      (Fin.castAdd l i)
    change (p i).val ∈ T.base
    simpa only [T, ext, vfTup, Fin.append_left] using hmem
  have hp'T (i : Fin l) : (p' i).val ∈ (T.base : Set M) := by
    have hmem := S.mem_extend hc (vfTup (Fin.append p p')) (vfTup_iVF (Fin.append p p'))
      (Fin.natAdd l i)
    change (p' i).val ∈ T.base
    simpa only [T, ext, vfTup, Fin.append_right] using hmem
  have hSub_p : (S.base : Set M) ∪ Set.range (vfTup p) ⊆ (T.base : Set M) := by
    rintro z (hz | ⟨i, rfl⟩)
    · exact hST hz
    · exact hpT i
  have hSub_p' : (S.base : Set M) ∪ Set.range (vfTup p') ⊆ (T.base : Set M) := by
    rintro z (hz | ⟨i, rfl⟩)
    · exact hST hz
    · exact hp'T i
  let P_U := fibrePresentation hc hST P p hpT A_U ω_U
    (fun y t => hdom_U y t) (fun y t hy hx => hform_U y t hy hx)
  let P_U' := fibrePresentation hc hST P p' hp'T A_U' ω_U'
    (fun y t => hdom_U' y t) (fun y t hy hx => hform_U' y t hy hx)
  let U_obj : Obj hc T k := ⟨m, A_U, hfin_U, ω_U⟩
  let U'_obj : Obj hc T k := ⟨m, A_U', hfin_U', ω_U'⟩

  -- Instantiate `(recipes ν₀).2` on `graphTau U_obj P_U` and `graphTau U'_obj P_U'` over `T`
  have hGraph_U : Section5.carrier (graphTau U_obj P_U) = stageCarrier St_tau (vfTup p) :=
    graphTau_carrier_eq_stageCarrier hc hST P p hpT A_U hfin_U ω_U
      (fun y t => hdom_U y t) (fun y t hy hx => hform_U y t hy hx)
  have hCan_U : Section5.carrier (Section5.canonicalImage (graphTau U_obj P_U)) =
      stageCarrier A₀ (vfTup p) := by
    rw [Section5.canonicalImage_carrier, hGraph_U, stageCarrier_regNextStage]
  have hGraph_U' : Section5.carrier (graphTau U'_obj P_U') = stageCarrier St_tau (vfTup p') :=
    graphTau_carrier_eq_stageCarrier hc hST P p' hp'T A_U' hfin_U' ω_U'
      (fun y t => hdom_U' y t) (fun y t hy hx => hform_U' y t hy hx)
  have hCan_U' : Section5.carrier (Section5.canonicalImage (graphTau U'_obj P_U')) =
      stageCarrier A₀ (vfTup p') := by
    rw [Section5.canonicalImage_carrier, hGraph_U', stageCarrier_regNextStage]

  let r_end := (recipes ν₀).1
  let θ := (recipes ν₀).2
  obtain ⟨B, bij, pb, hrv_idx, hRes_lbl, hRes_gr⟩ :=
    θ.instantiateResolution hc hA₀ p hSub_p (graphTau U_obj P_U) hCan_U hp_piece.2.1
  obtain ⟨B', bij', pb', hrv_idx', hRes'_lbl, hRes'_gr⟩ :=
    θ.instantiateResolution hc hA₀ p' hSub_p' (graphTau U'_obj P_U') hCan_U' hp'_piece.2.1
  let Res : Resolution (graphTau U_obj P_U) := ⟨r_end, B, bij, pb⟩
  let Res' : Resolution (graphTau U'_obj P_U') := ⟨r_end, B', bij', pb'⟩

  have htau_eq : Res.tauIndex (Fin.last m) = Res'.tauIndex (Fin.last m) := by
    unfold Resolution.tauIndex
    dsimp only [Res, Res']
    rw [hrv_idx, hrv_idx']
  have hlabels_eq : Res.labels = Res'.labels :=
    hRes_lbl.trans (hlbl_eq.trans hRes'_lbl.symm)

  -- Obtain the measure-preserving essential bijection `F : A_U → A_U'`
  obtain ⟨F, hFPres, hFGraph⟩ :=
    Lemma59Iso.exists_iso_of_same_labels hc hv T A_U A_U' hfin_U hfin_U' ω_U ω_U'
      P_U P_U' rfl B bij pb B' bij' pb' htau_eq hlabels_eq

  -- Characterize `ResolvedAt ν₀` via `Res.resolved` and `Res'.resolved`
  have hResolved_U (pt : Section5.Point (M := M) k m)
      (q : Section5.Point (M := M) k (k + r_end)) :
      ResolvedAt ν₀ p pt q ↔
        ∃ hx : pt ∈ A_U.carrier, (Res.resolved.map ⟨pt, hx⟩).val = q := by
    constructor
    · rintro ⟨u, hst, hres⟩
      have hgt : (pt.1, Fin.append pt.2 u) ∈ Section5.carrier (graphTau U_obj P_U) :=
        hGraph_U.symm ▸ hst
      rw [graphTau_carrier] at hgt
      obtain ⟨a, ha⟩ := hgt
      dsimp only at ha
      have ha1 : a.val.1 = pt.1 := (Prod.mk.inj ha).1
      have ha2 : a.val.2 = pt.2 := by
        funext j
        exact (Fin.append_left a.val.2 (P_U.map a).val j).symm.trans
          ((congrFun (Prod.mk.inj ha).2 (Fin.castAdd 1 j)).trans (Fin.append_left pt.2 u j))
      have haval : a.val = pt := Prod.ext ha1 ha2
      have hx : pt ∈ A_U.carrier := haval ▸ a.property
      have ha_eq : a = (⟨pt, hx⟩ : U_obj.domain) := Subtype.ext haval
      let q₀ : Section5.canonicalImage (graphTau U_obj P_U) :=
        (Section5.Primitive.canonical (graphTau U_obj P_U)).toMap
          ((graphTauBijection U_obj P_U).map ⟨pt, hx⟩)
      have hq₀_val : q₀.val = Section5.canonical (pt.1, Fin.append pt.2 u) := by
        change Section5.canonical ((graphTauBijection U_obj P_U).map ⟨pt, hx⟩).val = _
        rw [← ha_eq, graphTauBijection_value, ha]
      rw [← hq₀_val] at hres
      exact ⟨hx, (Res.resolved_value ⟨pt, hx⟩).trans ((hRes_gr q₀ q).mpr hres)⟩
    · rintro ⟨hx, hres⟩
      let u := (P_U.map ⟨pt, hx⟩).val
      let q₀ : Section5.canonicalImage (graphTau U_obj P_U) :=
        (Section5.Primitive.canonical (graphTau U_obj P_U)).toMap
          ((graphTauBijection U_obj P_U).map ⟨pt, hx⟩)
      have hst : (pt.1, Fin.append pt.2 u) ∈ stageCarrier St_tau (vfTup p) := by
        rw [← hGraph_U]
        exact ⟨⟨pt, hx⟩, rfl⟩
      have hq₀_eq : (Res.toMap q₀).val = q := (Res.resolved_value ⟨pt, hx⟩).symm.trans hres
      exact ⟨u, hst, (hRes_gr q₀ q).mp hq₀_eq⟩
  have hResolved_U' (pt : Section5.Point (M := M) k m)
      (q : Section5.Point (M := M) k (k + r_end)) :
      ResolvedAt ν₀ p' pt q ↔
        ∃ hy : pt ∈ A_U'.carrier, (Res'.resolved.map ⟨pt, hy⟩).val = q := by
    constructor
    · rintro ⟨u, hst, hres⟩
      have hgt : (pt.1, Fin.append pt.2 u) ∈ Section5.carrier (graphTau U'_obj P_U') :=
        hGraph_U'.symm ▸ hst
      rw [graphTau_carrier] at hgt
      obtain ⟨a, ha⟩ := hgt
      dsimp only at ha
      have ha1 : a.val.1 = pt.1 := (Prod.mk.inj ha).1
      have ha2 : a.val.2 = pt.2 := by
        funext j
        exact (Fin.append_left a.val.2 (P_U'.map a).val j).symm.trans
          ((congrFun (Prod.mk.inj ha).2 (Fin.castAdd 1 j)).trans (Fin.append_left pt.2 u j))
      have haval : a.val = pt := Prod.ext ha1 ha2
      have hy : pt ∈ A_U'.carrier := haval ▸ a.property
      have ha_eq : a = (⟨pt, hy⟩ : U'_obj.domain) := Subtype.ext haval
      let q₀ : Section5.canonicalImage (graphTau U'_obj P_U') :=
        (Section5.Primitive.canonical (graphTau U'_obj P_U')).toMap
          ((graphTauBijection U'_obj P_U').map ⟨pt, hy⟩)
      have hq₀_val : q₀.val = Section5.canonical (pt.1, Fin.append pt.2 u) := by
        change Section5.canonical ((graphTauBijection U'_obj P_U').map ⟨pt, hy⟩).val = _
        rw [← ha_eq, graphTauBijection_value, ha]
      rw [← hq₀_val] at hres
      exact ⟨hy, (Res'.resolved_value ⟨pt, hy⟩).trans ((hRes'_gr q₀ q).mpr hres)⟩
    · rintro ⟨hy, hres⟩
      let u := (P_U'.map ⟨pt, hy⟩).val
      let q₀ : Section5.canonicalImage (graphTau U'_obj P_U') :=
        (Section5.Primitive.canonical (graphTau U'_obj P_U')).toMap
          ((graphTauBijection U'_obj P_U').map ⟨pt, hy⟩)
      have hst : (pt.1, Fin.append pt.2 u) ∈ stageCarrier St_tau (vfTup p') := by
        rw [← hGraph_U']
        exact ⟨⟨pt, hy⟩, rfl⟩
      have hq₀_eq : (Res'.toMap q₀).val = q := (Res'.resolved_value ⟨pt, hy⟩).symm.trans hres
      exact ⟨u, hst, (hRes'_gr q₀ q).mp hq₀_eq⟩

  refine ⟨F, hFPres, ?_⟩
  intro x y
  rw [← hFGraph x y]
  let w_xy : Q_Φ.Carrier :=
    (Fin.append (Fin.append p p') (Fin.append x.val.1 y.1), Fin.append x.val.2 y.2)
  have hpw : p_w w_xy = p := by
    funext i
    simp only [p_w, w_xy, Fin.append_left]
  have hp'w : p'_w w_xy = p' := by
    funext i
    simp only [p'_w, w_xy, Fin.append_left, Fin.append_right]
  have hxw : x_w w_xy = x.val := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp only [x_w, w_xy, Fin.append_left, Fin.append_right]
    · simp only [x_w, w_xy, Fin.append_left]
  have hyw : y_w w_xy = y := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp only [y_w, w_xy, Fin.append_right]
    · simp only [y_w, w_xy, Fin.append_right]
  constructor
  · rintro ⟨hm1, hm2, hw_mem⟩
    have hweq : (Fin.append (Fin.append p p') (Fin.append x.val.1 y.1),
        Fin.append (fun j => x.val.2 (Fin.cast hm1.symm j))
          (fun j => y.2 (Fin.cast hm2.symm j))) = w_xy := rfl
    rw [hweq] at hw_mem
    obtain ⟨ν, hp_ν, _, q, hrx, hry⟩ := hw_mem
    rw [hpw] at hp_ν hrx
    rw [hp'w] at hry
    rw [hxw] at hrx
    rw [hyw] at hry
    have hν : ν = ν₀ := hPiece_disj hp_ν hp_piece
    subst hν
    obtain ⟨hx_mem, hqx⟩ := (hResolved_U x.val q).mp hrx
    obtain ⟨hy_mem, hqy⟩ := (hResolved_U' y q).mp hry
    have hx_sub : (⟨x.val, hx_mem⟩ : A_U) = ⟨x.val, F.source_subset x.property⟩ := rfl
    rw [hx_sub] at hqx
    exact ⟨hy_mem, hqx.trans hqy.symm⟩
  · rintro ⟨hy_mem, heq_res⟩
    refine ⟨rfl, rfl, ?_⟩
    change w_xy ∈ Φ_carrier
    have hx_mem : x.val ∈ A_U.carrier := F.source_subset x.property
    refine ⟨ν₀, ?_, ?_, (Res.resolved.map ⟨x.val, hx_mem⟩).val, ?_, ?_⟩
    · rw [hpw]; exact hp_piece
    · rw [hp'w]; exact hp'_piece
    · rw [hpw, hxw]
      exact (hResolved_U x.val _).mpr ⟨hx_mem, rfl⟩
    · rw [hp'w, hyw]
      exact (hResolved_U' y _).mpr ⟨hy_mem, heq_res.symm⟩

end SpecializingHK.PaperII.Section5
