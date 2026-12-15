import SpecializingHK.PaperIII.Section3.Spec31
import SpecializingHK.PaperIII.Section3.BridgeCore
import SpecializingHK.PaperIII.Section3.Embed

/-!
# Paper III, Proposition 3.3: the bridge lemma

Let `B` be a definable set and `𝐗_1, …, 𝐗_r` definable families over `B` of objects of
`μVF^⋄[k_1], …, μVF^⋄[k_r]`, with signs `ε_i = ±1`. If `∑_i ε_i [𝐗_{i,b}] √u^{-k_i} = 0` in `KRC_𝕄` for
every `𝕄 ⊨ HEN₀` and every `b ∈ B(𝕄)`, then for `p_L` large the volumes `vol_L(𝐗_{i,b})` are finite and
`∑_i ε_i q_L^{-k_i/2} vol_L(𝐗_{i,b}) = 0` for all `b ∈ B(L)`.

Encodings (as in paper I): `B` is given by an `L_RV(ϖ)`-formula and the families by quantifier-free `L_RV(ϖ)`-codes with
parameter variables `Fin p ⊕ Fin q` (Convention I.4.2, Definition I.4.3); "`𝕄 ⊨ HEN₀`" is read over
the henselian realizations `R` of the models of `HEN₀` (`HenRealization`), and the fibre `𝐗_{i,b}` over
`𝕄` is a Fourier-ACVF object of `μVF^⋄[k_i]` over `𝕄` defined by the code at `b`.

* `bridgeCore`: the certificate at one realization (the proof of the paper);
* `proposition_3_3`: the bridge lemma;
* `fibreCode`: the code of the fibres `X_b` of a parameter-free code of `X ⊆ VF^{p+k}`;
* `bridge_fixed`: the form used for the functions of Fourier-ACVF in one fixed saturated model `M`:
  objects `X_i` of `μVF^⋄[p + k_i]` over `𝕊_ϖ` whose fibres satisfy `∑_i ε_i [X_{i,b}] √u^{-k_i} = 0` over
  `𝕊_ϖ⟨b⟩` for every `b ∈ B(M)`. Its proof goes through countable elementary submodels of the models
  of `HEN₀` and their embeddings into `M` (`exists_countable_elementary`, `exists_embedding_ambient`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF vfValue)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

/-! ### The local identity -/

/-- The local identity of the bridge lemma at `(L, b)`: the volumes are finite and
`∑_i ε_i q_L^{-k_i/2} vol_L(𝐗_{i,b}) = 0`. -/
def BridgeIdentity {p q r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ) (A : (i : Fin r) → VFCode p q (k i)) :
    LocalProperty p q :=
  fun L b c => (∀ i, (A i).volL L b c < ⊤) ∧
    ∑ i, (ε i : ℝ) * qInvSqrt L.carrier ^ (k i) * ((A i).volL L b c).toReal = 0

/-! ### The certificate at a realization -/

/-- **The bridge lemma at one model** (the proof of Proposition 3.3): at a henselian realization `R`
and a sorted tuple `s` of `𝕄 = R.base`, if the codes `A_i` at `s` define objects `D_i` of `μVF^⋄[k_i]`
over `𝕄` with `∑_i ε_i [D_i] √u^{-k_i} = 0` in `KRC_𝕄`, then the local identity is certified at
`(𝕄, s)` (Definition I.4.5). -/
theorem bridgeCore (R : HenRealization) {p q r : ℕ} (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s)
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (A : (i : Fin r) → VFCode p q (k i)) (hA : ∀ i, (A i).IsQF)
    (D : (i : Fin r) → DiamondCategory.VFObject (R.S.base : Set R.M) (k i))
    (hAD : ∀ i, (A i).Realizes R (Subtype.val ∘ s)
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc (D i)))
    (h : ∑ i, (ε i : Bounded.KRCD R.hc R.G (R.S.base : Set R.M)) *
      Bounded.toKRC R.hc R.G _ (Bounded.cls R.hc (D i)) = 0) :
    CertifiedAt (BridgeIdentity k ε A) R.basePt s :=
  BridgeCoreAux.bridgeCore_proof R s hs k ε hε A hA D hAD h

/-! ### Proposition 3.3 -/

/-- **Proposition 3.3 (bridge lemma).** Let `B` be a set given by an `L_RV(ϖ)`-formula (not necessarily quantifier-free) and `A_1, …, A_r`
quantifier-free codes of definable families over `B` of objects of `μVF^⋄[k_1], …, μVF^⋄[k_r]`
(`hfam`), and `ε_i = ±1`. If `∑_i ε_i [𝐗_{i,b}] √u^{-k_i} = 0` in `KRC_𝕄` for every `𝕄 ⊨ HEN₀` and every
`b ∈ B(𝕄)` (`hrel`), then there is an `N` such that for all `L ∈ 𝔏` with `p_L > N` and all
`b ∈ B(L)` the volumes `vol_L(𝐗_{i,b})` are finite and `∑_i ε_i q_L^{-k_i/2} vol_L(𝐗_{i,b}) = 0`. -/
theorem proposition_3_3 {p q r : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin q))
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (A : (i : Fin r) → VFCode p q (k i)) (hA : ∀ i, (A i).IsQF)
    (hfam : ∀ (R : HenRealization) (s : Fin p ⊕ Fin q → R.base), IsSorted s →
      Holds R.basePt B s → ∀ i, ∃ D : DiamondCategory.VFObject (R.S.base : Set R.M) (k i),
        (A i).Realizes R (Subtype.val ∘ s) (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc D))
    (hrel : ∀ (R : HenRealization) (s : Fin p ⊕ Fin q → R.base), IsSorted s →
      Holds R.basePt B s →
      ∀ D : (i : Fin r) → DiamondCategory.VFObject (R.S.base : Set R.M) (k i),
        (∀ i, (A i).Realizes R (Subtype.val ∘ s)
          (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc (D i))) →
        ∑ i, (ε i : Bounded.KRCD R.hc R.G (R.S.base : Set R.M)) *
          Bounded.toKRC R.hc R.G _ (Bounded.cls R.hc (D i)) = 0) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c → BridgeIdentity k ε A L b c := by
  apply certified_eventually_of_realizations
  intro R s hs hB
  choose D hD using hfam R s hs hB
  exact bridgeCore R s hs k ε hε A hA D hD (hrel R s hs hB D hD)

/-! ### Codes of fibres -/

/-- The variables of a code of `X ⊆ VF^{p+k} × RV^m` with no parameters, with the first `p`
coordinates turned into parameters. -/
def fibreVars (p k m : ℕ) :
    (Fin 0 ⊕ Fin 0) ⊕ (Fin (p + k) ⊕ Fin m) → (Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin m) :=
  Sum.elim (Sum.elim Fin.elim0 Fin.elim0)
    (Sum.elim (Fin.addCases (fun j => Sum.inl (Sum.inl j)) (fun j => Sum.inr (Sum.inl j)))
      (fun j => Sum.inr (Sum.inr j)))

/-- **The code of the fibres** `X_b`, `b ∈ VF^p`, of a parameter-free code of `X ⊆ VF^{p+k} × RV^m`. -/
def fibreCode {p k : ℕ} (c : VFCode 0 0 (p + k)) : VFCode p 0 k where
  m := c.m
  dom := c.dom.relabel (fibreVars p k c.m)
  form := c.form.relabel (fibreVars p k c.m)

theorem fibreCode_isQF {p k : ℕ} (c : VFCode 0 0 (p + k)) (hc : c.IsQF) : (fibreCode c).IsQF :=
  ⟨hc.1.relabel (Sum.inl ∘ fibreVars p k c.m),
    fun j => (hc.2 j).relabel (Sum.inl ∘ Sum.map (fibreVars p k c.m) id)⟩

/-! ### The fixed-model form -/

section Fixed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

/-- The sorted tuple of a `VF`-tuple of `M`. -/
def vfAssign {p : ℕ} (b : Fin p → VF M) : Fin p ⊕ Fin 0 → M :=
  Sum.elim (fun j => (b j).val) Fin.elim0

omit [M ⊨ Axioms.ACVF] [CharZero (VF M)] in
private theorem fibreVars_assign {p k m : ℕ} (b : Fin p → VF M) (x : Fin k → VF M)
    (y : Fin m → M) :
    Sum.elim (vfAssign b) (Sum.elim (fun i => (x i).val) y) ∘ fibreVars p k m =
      Sum.elim noParams (Sum.elim (fun i => (Fin.append b x i).val) y) := by
  funext u
  rcases u with (i | i) | (i | j)
  · exact i.elim0
  · exact i.elim0
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [fibreVars, vfAssign, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
        Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]
  · rfl

/-- **The fibre code defines the fibre object** over every base containing `𝕊_ϖ` and `b`: if `c`
defines `X` over `𝕊_ϖ`, then `fibreCode c` at `b` defines the fibre `X_b` (Fourier-ACVF's `fibreObject`, over
`𝕊_ϖ ∪ {b}`), base-changed to any ground `C` whose real part contains `𝕊_ϖ` and `b`. -/
theorem fibreCode_realizes {p k : ℕ} (X : DiamondCategory.VFObject (S.base : Set M) (p + k))
    (c : VFCode 0 0 (p + k))
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc X))
    (b : Fin p → VF M) (C : DiamondIntegral.Section3.GammaGroundContext M)
    (hC : Bounded.adjoinPt (S.base : Set M) b ⊆ (C.real : Set M)) :
    (fibreCode c).RealizesIn hc C.base ϖ (vfAssign b)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (Bounded.fibreObject X b))) := by
  refine ⟨hcX.arity, ?_, ?_⟩
  · intro x t
    refine (hcX.dom (Fin.append b x) t).trans ?_
    refine (congrArg (Holds ϖ c.dom)
      (fibreVars_assign b x (fun j => (t j).val)).symm).to_iff.trans ?_
    exact (Formula.realize_relabel (M := Pointed M ϖ) (g := fibreVars p k c.m) (φ := c.dom)).symm
  · intro w
    let wX : (Corollary727.forgetMVF S.toGammaGroundContext hc X).domain :=
      ⟨(Fin.append b w.val.1, w.val.2), w.property⟩
    obtain ⟨γ, hγ, hform⟩ := hcX.form wX
    refine ⟨γ, fun j => ?_, hform⟩
    obtain ⟨t, ht, hγj⟩ := hγ j
    refine ⟨t, fun t' ht' => ?_, hγj⟩
    have hass :
        Sum.elim
            (Sum.elim (vfAssign b)
              (Sum.elim (fun i => (w.val.1 i).val)
                (fun j => (w.val.2 (Fin.cast hcX.arity.symm j)).val)))
            (fun _ : Fin 1 => t') ∘
          Sum.map (fibreVars p k c.m) id =
        Sum.elim
          (Sum.elim noParams
            (Sum.elim (fun i => (wX.val.1 i).val)
              (fun j => (wX.val.2 (Fin.cast hcX.arity.symm j)).val)))
          (fun _ : Fin 1 => t') := by
      funext u
      rcases u with u | u
      · exact congrFun (fibreVars_assign b w.val.1
          (fun j => (w.val.2 (Fin.cast hcX.arity.symm j)).val)) u
      · rfl
    exact (Formula.realize_relabel (M := Pointed M ϖ)
      (g := Sum.map (fibreVars p k c.m) id) (φ := (c.form.pres j).graph)).trans
      ((congrArg (Holds ϖ (c.form.pres j).graph) hass).to_iff.trans (ht t' ht'))

private theorem map_iRV {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (f : K ↪[LRV] U) (x : K) : iRV (f x) ↔ iRV x := by
  have h : f ∘ ![x] = ![f x] := by
    funext i; fin_cases i; rfl
  simpa only [iRV, h] using f.map_rel Rel.memRV ![x]

private theorem map_iRv {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (f : K ↪[LRV] U) (x : K) : f (iRv x) = iRv (f x) := by
  have h : f ∘ ![x] = ![f x] := by
    funext i; fin_cases i; rfl
  simpa only [iRv, h] using f.map_fun Fn.rvMap ![x]

private theorem map_iLe {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (f : K ↪[LRV] U) (x y : K) : iLe (f x) (f y) ↔ iLe x y := by
  have h : f ∘ ![x, y] = ![f x, f y] := by
    funext i; fin_cases i <;> rfl
  simpa only [iLe, h] using f.map_rel Rel.rvLe ![x, y]

private theorem isHenselian_range_of_hen00 {K U : Type} [LRV.Structure K] [LRV.Structure U]
    [U ⊨ Axioms.ACVF] (hK : K ⊨ SpecialTransformations.Section6.HenselianTheory.canonicalHen00)
    (f : K ↪[LRV] U) :
    SpecializingHK.PaperI.Section3.IsHenselian f.toHom.range := by
  have h00 : K ⊨ SpecialTransformations.Section6.HenselianTheory.hen00 :=
    hK.mono Set.subset_union_left
  have := SpecialTransformations.Section6.NativeValuation.valuedField_of_hen00 h00
  obtain ⟨Γ, hΓ, v, hv⟩ := SpecialTransformations.Section6.NativeValuation.exists_valuation_predV (M := K)
  let := hΓ
  let F := nativeVFMap f
  have hF (x : SpecialTransformations.Milestone0.Transfer.VFType (M := U)) :
      x ∈ F.fieldRange ↔ x.val ∈ f.toHom.range := by
    rw [RingHom.mem_fieldRange]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.val, rfl⟩
    · rintro ⟨a, ha⟩
      exact ⟨⟨a, (map_iVF f a).mp (ha.symm ▸ x.property)⟩, Subtype.ext ha⟩
  have hf : SpecializingHK.PaperI.Section3.IsVFField f.toHom.range := fun x hx =>
    (hF _).mp (F.fieldRange.inv_mem ((hF x).mpr hx))
  let j := F.codRestrict (SpecializingHK.PaperI.Section3.vfSubfield f.toHom.range hf)
    (fun x => (SpecializingHK.PaperI.Section3.mem_vfSubfield hf _).mpr ((hF _).mp ⟨x, rfl⟩))
  let e := RingEquiv.ofBijective j ⟨j.injective, fun y => by
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp ((hF y.val).mpr y.property)
    exact ⟨x, Subtype.ext hx⟩⟩
  have he (x : SpecialTransformations.Section6.NativeField.VF K) : (e x).val = F x := rfl
  let w := SpecializingHK.PaperI.Section3.ambientValuation (M := U)
  have hord (x y : SpecialTransformations.Section6.NativeField.VF K) : w (F x) ≤ w (F y) ↔ v x ≤ v y := by
    rw [← SpecialTransformations.Section3.Values.presentation_compatible, ← hv]
    change iLe (iRv (f y.val)) (iRv (f x.val)) ↔ iLe (iRv y.val) (iRv x.val)
    rw [← map_iRv, ← map_iRv, map_iLe]
  have := SpecialTransformations.Section6.NativeValuation.henselian v hv h00
  refine ⟨?_, hf, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩ ht
    obtain ⟨a, ha⟩ := SpecialTransformations.Section6.NativeRV.encodedRv_surjective
      ⟨t, (map_iRV f t).mp ht⟩
    exact ⟨f a.val, ⟨a.val, rfl⟩, (map_iVF f a.val).mpr a.property,
      (map_iRv f a.val).symm.trans (congrArg (fun z => f z.val) ha)⟩
  · apply SpecialTransformations.Section6.HenselianTheory.henselian_of_compatible_equiv v _ e
    intro x y
    change w (e x).val ≤ w (e y).val ↔ _
    rw [he, he, hord]
  · obtain ⟨x, hx, hxv⟩ := SpecialTransformations.Section6.NativeValuation.nontrivial v hv
    refine ⟨F x, (hF _).mp ⟨x, rfl⟩, (map_ne_zero F).mpr hx, ne_of_lt ?_⟩
    have h := (hord 1 x).not
    have h1 : w (F (1 : SpecialTransformations.Section6.NativeField.VF K)) = 1 :=
      (w.comap F).map_one
    have hx' : ¬ v (1 : SpecialTransformations.Section6.NativeField.VF K) ≤ v x :=
      not_le.mpr (v.map_one.symm ▸ hxv)
    simpa only [h1, not_le] using h.mpr hx'

private def pointedEmbeddingEq {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (f : K ↪[LRV] U) {ϖK : K} {ϖU : U} (hf : f ϖK = ϖU) :
    Pointed K ϖK ↪[LRVpt] Pointed U ϖU where
  toFun := f
  inj' := f.injective
  map_fun' {n} s x := by
    rcases s with s | s
    · exact f.map_fun s x
    · cases n with
      | zero => exact hf
      | succ n => exact isEmptyElim s
  map_rel' {n} r x := by
    rcases r with r | r
    · exact f.map_rel r x
    · exact isEmptyElim r

private theorem holds_qf_embedding {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (f : K ↪[LRV] U) {ϖK : K} {ϖU : U} (hf : f ϖK = ϖU)
    {α : Type} {φ : LRVpt.Formula α} (hφ : φ.IsQF) (v : α → K) :
    Holds ϖU φ (f ∘ v) ↔ Holds ϖK φ v := by
  let v' : α → Pointed K ϖK := SpecializingHK.PaperI.Section2.Pointed.mk ϖK ∘ v
  have h := BoundedFormula.IsQF.realize_embedding (M := Pointed K ϖK) (N := Pointed U ϖU)
    hφ (pointedEmbeddingEq f hf) (v := v') (xs := (default : Fin 0 → Pointed K ϖK))
  have hxs : (pointedEmbeddingEq f hf) ∘ (default : Fin 0 → Pointed K ϖK) =
      (default : Fin 0 → Pointed U ϖU) := Subsingleton.elim _ _
  rw [hxs] at h
  exact h

include hU hS in
/-- The proof of `bridge_fixed`. -/
theorem bridge_fixed_of_pointed {p r : ℕ} (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (X : (i : Fin r) → DiamondCategory.VFObject (S.base : Set M) (p + k i))
    (c : (i : Fin r) → VFCode 0 0 (p + k i)) (hcq : ∀ i, (c i).IsQF)
    (hcX : ∀ i, (c i).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc (X i)))
    (hrel : ∀ b : Fin p → VF M, Holds ϖ β (vfAssign b) →
      ∑ i, (ε i : KRC hc (Bounded.adjoinPt (S.base : Set M) b)) *
        Bounded.valueAt hc (ModelValueGroup M) (X i) b = 0) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ b : Fin p → L.carrier,
      L.HoldsAt β b Fin.elim0 → BridgeIdentity k ε (fun i => fibreCode (c i)) L b Fin.elim0 := by
  obtain ⟨N, hN⟩ := certified_eventually (BridgeIdentity k ε (fun i => fibreCode (c i))) β
    (fun K _ ϖK hK _ s hs hβs => by
      obtain ⟨K₀, _, ϖ₀, eK, s₀, hcnt, hK₀, _, heKs, heKform⟩ :=
        exists_countable_elementary ϖK hK s
      have : Countable K₀ := hcnt
      have hβ₀ : Holds ϖ₀ β s₀ := (heKform β s₀).mpr (heKs.symm ▸ hβs)
      have hs₀ : IsSorted s₀ := by
        refine ⟨fun i => ?_, fun j => j.elim0⟩
        have h1 : Holds ϖ₀ (PtTerm.isVF (Term.var ())) (fun _ : Unit => s₀ (Sum.inl i)) ↔
            iVF (s₀ (Sum.inl i)) :=
          Formula.realize_rel₁ (L := LRVpt) (M := Pointed K₀ ϖ₀)
            (R := Sum.inl Rel.memVF) (t := Term.var ()) (v := fun _ : Unit => s₀ (Sum.inl i))
        have h2 : Holds ϖK (PtTerm.isVF (Term.var ())) (eK ∘ fun _ : Unit => s₀ (Sum.inl i)) ↔
            iVF (eK (s₀ (Sum.inl i))) :=
          Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖK)
            (R := Sum.inl Rel.memVF) (t := Term.var ())
            (v := eK ∘ fun _ : Unit => s₀ (Sum.inl i))
        have hi : iVF (eK (s₀ (Sum.inl i))) := by
          simpa only [← heKs, Function.comp_apply] using hs.1 i
        exact h1.mp ((heKform (PtTerm.isVF (Term.var ())) _).mpr (h2.mpr hi))
      obtain ⟨f, hfϖ⟩ := exists_embedding_ambient ϖ hU S.uncountable S.saturated ϖ₀ hK₀
      let N₀ : LRV.Substructure M := f.toHom.range
      have hhensN₀ : SpecializingHK.PaperI.Section3.IsHenselian N₀ :=
        isHenselian_range_of_hen00 ((modelsTheory_HEN0_iff ϖ₀).mp hK₀).1 f
      have hsmallN₀ : Cardinal.mk N₀ < S.κ := by
        have hcard : Cardinal.mk N₀ = Cardinal.mk K₀ :=
          Cardinal.mk_congr f.equivRange.toEquiv.symm
        rw [hcard]
        exact (Cardinal.mk_le_aleph0_iff.mpr hcnt).trans_lt S.uncountable
      let S₀ : PaperBase M :=
        SpecializingHK.PaperI.Section3.PaperBase.ofHenselian hc S.model00 S.κ S.uncountable
          S.saturated S.homogeneous N₀ hsmallN₀ hhensN₀
      let R₀ : HenRealization :=
        { M := M
          hc := hc
          S := S₀
          hens := hhensN₀
          ϖ := ϖ
          mem := ⟨ϖ₀, hfϖ⟩
          point := ((modelsTheory_ACVFpt_iff ϖ).mp hU).2.2
          charZero := inferInstance
          G := ModelValueGroup M
          hv := modelValued_compatible }
      let e₀ : K₀ ≃[LRV] R₀.base := f.equivRange
      have he₀ϖ : e₀ ϖ₀ = R₀.basePt :=
        Subtype.ext ((Embedding.equivRange_apply f ϖ₀).trans hfϖ)
      let sN₀ : Fin p ⊕ Fin 0 → R₀.base := e₀ ∘ s₀
      have hsN₀ : IsSorted sN₀ :=
        ⟨fun i => (map_iVF e₀.toEmbedding _).mpr (hs₀.1 i), fun j => j.elim0⟩
      let b : Fin p → VF M := fun j => ⟨f (s₀ (Sum.inl j)), (map_iVF f _).mpr (hs₀.1 j)⟩
      have hvf : Subtype.val ∘ sN₀ = vfAssign b := by
        funext u
        rcases u with j | j
        · rfl
        · exact j.elim0
      have hfvf : f ∘ s₀ = vfAssign b := by
        funext u
        rcases u with j | j
        · rfl
        · exact j.elim0
      have hβb : Holds ϖ β (vfAssign b) := by
        rw [← hfvf]
        exact (holds_qf_embedding f hfϖ hβ s₀).mpr hβ₀
      have hsub : Bounded.adjoinPt (S.base : Set M) b ⊆ (R₀.S.base : Set M) := by
        refine Set.union_subset ?_ ?_
        · have hdcl : pointedBase hc ϖ ≤ R₀.S.base := R₀.dcl_point_le
          rw [hS]
          exact hdcl
        · rintro _ ⟨j, rfl⟩
          exact ⟨s₀ (Sum.inl j), rfl⟩
      let D : (i : Fin r) → DiamondCategory.VFObject (R₀.S.base : Set R₀.M) (k i) :=
        fun i => Bounded.extObj hsub (Bounded.fibreObject (X i) b)
      have hD : ∀ i, (fibreCode (c i)).Realizes R₀ (Subtype.val ∘ sN₀)
          (Corollary727.forgetMVF R₀.S.toGammaGroundContext R₀.hc (D i)) := by
        intro i
        rw [hvf]
        exact fibreCode_realizes hc ϖ S (X i) (c i) (hcX i) b R₀.S.toGammaGroundContext hsub
      have hsum : ∑ i, (ε i : Bounded.KRCD R₀.hc R₀.G (R₀.S.base : Set R₀.M)) *
          Bounded.toKRC R₀.hc R₀.G _ (Bounded.cls R₀.hc (D i)) = 0 := by
        have hmap := congrArg (Bounded.baseChangeKRC hc (ModelValueGroup M) hsub) (hrel b hβb)
        simpa only [map_sum, map_mul, map_intCast, map_zero, Bounded.valueAt,
          Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls] using hmap
      have hcertN₀ := bridgeCore R₀ sN₀ hsN₀ k ε hε (fun i => fibreCode (c i))
        (fun i => fibreCode_isQF (c i) (hcq i)) D hD hsum
      obtain ⟨Θ, hcertΘ, hΘN₀⟩ := hcertN₀
      have hΘ₀ : Holds ϖ₀ Θ s₀ :=
        (holds_equiv e₀ Θ s₀).mp (he₀ϖ.symm ▸ hΘN₀)
      have hΘK : Holds ϖK Θ s := by
        rw [← heKs]
        exact (heKform Θ s₀).mp hΘ₀
      exact ⟨Θ, hcertΘ, hΘK⟩)
  exact ⟨N, fun L hL b hβL => hN L hL b Fin.elim0 hβL⟩

include hU hS in
/-- **The bridge lemma in one saturated model.** Let `β` be a quantifier-free set of `VF^p`,
`X_1, …, X_r` objects of `μVF^⋄[p + k_1], …, μVF^⋄[p + k_r]` over `𝕊_ϖ` (families over `VF^p`, with
fibres `X_{i,b}` over `𝕊_ϖ⟨b⟩`), with parameter-free quantifier-free codes `c_i`, and `ε_i = ±1`. If
`∑_i ε_i [X_{i,b}] √u^{-k_i} = 0` in `KRC_{𝕊_ϖ⟨b⟩}` for every `b ∈ β(M)`, then for `p_L` large the volumes
of the fibres are finite and `∑_i ε_i q_L^{-k_i/2} vol_L(X_{i,b}) = 0` for all `b ∈ β(L)`. -/
theorem bridge_fixed {p r : ℕ} (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (X : (i : Fin r) → DiamondCategory.VFObject (S.base : Set M) (p + k i))
    (c : (i : Fin r) → VFCode 0 0 (p + k i)) (hcq : ∀ i, (c i).IsQF)
    (hcX : ∀ i, (c i).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc (X i)))
    (hrel : ∀ b : Fin p → VF M, Holds ϖ β (vfAssign b) →
      ∑ i, (ε i : KRC hc (Bounded.adjoinPt (S.base : Set M) b)) *
        Bounded.valueAt hc (ModelValueGroup M) (X i) b = 0) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ b : Fin p → L.carrier,
      L.HoldsAt β b Fin.elim0 → BridgeIdentity k ε (fun i => fibreCode (c i)) L b Fin.elim0 :=
  bridge_fixed_of_pointed hc ϖ hU S hS β hβ k ε hε X c hcq hcX hrel

end Fixed

end SpecializingHK.PaperIII.Section3
