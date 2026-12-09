import SpecializingHK.PaperI.Section5.Bounded

/-!
# Paper I, Remark 5.2: the objects `𝐌`, `𝐎`, `𝐎^×`, `𝐓` and their codes

Over any base `𝕊` (`S : PaperBase M`), the objects of `μVF[1]` (no RV coordinates)

`𝐌 = (𝔪, 0)`, `𝐎 = (𝒪, 0)`, `𝐎^× = (𝒪 \ 𝔪, 0)`, `𝐓 = (𝔪 \ 0, -vv)`.

`Γ` is multiplicative with the paper's order, so the form `0` is the constant `1`
(`gammaGroundOneForm`), `vv(a) > 0` is `(1 : Γ).val < vfValue a`, and the form `-vv` of `𝐓` is
the `ω` with `ω(a)⁻¹ = vv(a)`. The characterizing lemmas `objM_mem` … `objT_form` pin the
definitions down.

The parameter-free quantifier-free codes `codeM`, `codeO`, `codeOunits`, `codeT` define these
objects in every ambient model with a point (Convention 4.2), and their local volumes are
`vol_L(𝐌) = μ_L(𝔪_L) = 1`, `vol_L(𝐎 × 𝐌) = q_L` and `vol_L(𝐓) = ∞`
for every `L ∈ 𝔏`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open SpecialTransformations.DefinableGeometry
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue)

namespace SpecializingHK.PaperI.Section5

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)

private def rvTerm {α : Type} (i : α) : LRV.Term α :=
  Term.func Fn.rvMap ![Term.var i]

private def oneTerm {α : Type} : LRV.Term α := Term.func Fn.rvOne Fin.elim0
private def zeroTerm {α : Type} : LRV.Term α := Term.func Fn.rvZero Fin.elim0

private def invRVTerm {α : Type} (i : α) : LRV.Term α :=
  Term.func Fn.rvInv ![rvTerm i]

private def rvLe {α : Type} (a b : LRV.Term α) : LRV.Formula α :=
  Relations.formula₂ Rel.rvLe a b

private def maxFormula {α : Type} (i : α) : LRV.Formula α :=
  ∼(rvLe (rvTerm i) oneTerm)

private def intFormula {α : Type} (i : α) : LRV.Formula α :=
  rvLe oneTerm (rvTerm i)

private def unitsFormula {α : Type} (i : α) : LRV.Formula α :=
  intFormula i ⊓ rvLe (rvTerm i) oneTerm

private def puncturedFormula {α : Type} (i : α) : LRV.Formula α :=
  ∼(Term.equal (rvTerm i) zeroTerm) ⊓ maxFormula i

private theorem realize_rvLe {K α : Type} [LRV.Structure K] (a b : LRV.Term α)
    (z : α → K) : (rvLe a b).Realize z ↔ iLe (a.realize z) (b.realize z) :=
  by
    change _ ↔ Structure.RelMap (L := LRV) Rel.rvLe ![a.realize z, b.realize z]
    exact Formula.realize_rel₂ (R := Rel.rvLe) (t₁ := a) (t₂ := b) (v := z)

private theorem realize_rvTerm {K α : Type} [LRV.Structure K] (i : α) (z : α → K) :
    (rvTerm i).realize z = iRv (z i) :=
  Term.realize_functions_apply₁ (L := LRV) (f := Fn.rvMap) (t := Term.var i) (v := z)

private theorem realize_invRVTerm {K α : Type} [LRV.Structure K] (i : α) (z : α → K) :
    (invRVTerm i).realize z = iRVInvFn (iRv (z i)) := by
  change (Term.func Fn.rvInv ![rvTerm i]).realize z = _
  exact (Term.realize_functions_apply₁ (L := LRV) (f := Fn.rvInv) (v := z)
    (t := rvTerm i)).trans (congrArg iRVInvFn (realize_rvTerm i z))

private theorem realize_oneTerm {K α : Type} [LRV.Structure K] (z : α → K) :
    (oneTerm : LRV.Term α).realize z = iRVOne := by
  change Structure.funMap (L := LRV) Fn.rvOne _ = Structure.funMap (L := LRV) Fn.rvOne _
  congr
  funext i
  exact i.elim0

private theorem realize_zeroTerm {K α : Type} [LRV.Structure K] (z : α → K) :
    (zeroTerm : LRV.Term α).realize z = iRVZero := by
  change Structure.funMap (L := LRV) Fn.rvZero _ = Structure.funMap (L := LRV) Fn.rvZero _
  congr
  funext i
  exact i.elim0

private theorem value_le_one (a : VF M) :
    iLe (iRv a.val) iRVOne ↔ vfValue a ≤ (1 : Γ M).val := by
  let t := DiamondIntegral.Section2.rv M a
  change iLe t.val iRVOne ↔ Values.vrv t ≤ (1 : Γ M).val
  simpa only [RVOperations.one_val, RVOperations.vrv_one, Values.gamma_val_one] using
    (Values.vrv_le_iff t 1).symm

private theorem one_le_value (a : VF M) :
    iLe iRVOne (iRv a.val) ↔ (1 : Γ M).val ≤ vfValue a := by
  let t := DiamondIntegral.Section2.rv M a
  change iLe iRVOne t.val ↔ (1 : Γ M).val ≤ Values.vrv t
  simpa only [RVOperations.one_val, RVOperations.vrv_one, Values.gamma_val_one] using
    (Values.vrv_le_iff 1 t).symm

private theorem realize_maxFormula {α : Type} (i : α) (z : α → M) (a : VF M)
    (ha : z i = a.val) : (maxFormula i).Realize z ↔ (1 : Γ M).val < vfValue a := by
  rw [maxFormula, Formula.realize_not, realize_rvLe, realize_rvTerm, realize_oneTerm]
  rw [ha, value_le_one, not_le]

private theorem realize_intFormula {α : Type} (i : α) (z : α → M) (a : VF M)
    (ha : z i = a.val) : (intFormula i).Realize z ↔ (1 : Γ M).val ≤ vfValue a := by
  rw [intFormula, realize_rvLe, realize_rvTerm, realize_oneTerm]
  rw [ha, one_le_value]

private theorem realize_unitsFormula {α : Type} (i : α) (z : α → M) (a : VF M)
    (ha : z i = a.val) : (unitsFormula i).Realize z ↔ (1 : Γ M).val = vfValue a := by
  rw [unitsFormula, Formula.realize_inf, realize_intFormula i z a ha, realize_rvLe,
    realize_rvTerm, realize_oneTerm]
  rw [ha, value_le_one, le_antisymm_iff]

private theorem realize_puncturedFormula {α : Type} (i : α) (z : α → M) (a : VF M)
    (ha : z i = a.val) :
    (puncturedFormula i).Realize z ↔ a ≠ 0 ∧ (1 : Γ M).val < vfValue a := by
  rw [puncturedFormula, Formula.realize_inf, realize_maxFormula i z a ha,
    Formula.realize_not, Formula.realize_equal, realize_rvTerm, realize_zeroTerm, ha]
  exact and_congr (not_congr (CanonicalRV.encodedRv_zero_iff a)) Iff.rfl

omit [M ⊨ Axioms.ACVF] in
private theorem definableOfFormula {Q : Space LRV M} {A : Set Q.Carrier}
    (φ : LRV.Formula Q.Index)
    (h : ∀ z : Q.domain, φ.Realize z.val ↔ Q.decode z ∈ A) :
    Q.Definable (∅ : Set M) A := by
  have hφ : (∅ : Set M).Definable LRV {z | φ.Realize z} :=
    Set.empty_definable_iff.mpr ⟨φ, rfl⟩
  have he : Q.preimage A = Q.domain ∩ {z | φ.Realize z} := by
    ext z
    exact ⟨fun ⟨hz, hm⟩ => ⟨hz, (h ⟨z, hz⟩).mpr hm⟩,
      fun ⟨hz, hm⟩ => ⟨hz, (h ⟨z, hz⟩).mp hm⟩⟩
  change (∅ : Set M).Definable LRV (Q.preimage A)
  rw [he]
  exact Q.domain_definable.inter hφ

private def unaryDomain (P : VF M → Prop) (φ : LRV.Formula (Fin 1 ⊕ Fin 0))
    (h : ∀ z a, z (Sum.inl 0) = (a : VF M).val → (φ.Realize z ↔ P a)) :
    GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) 1 0) where
  carrier := {z | P (z.1 0)}
  definable := GammaGroundDefinable.of_real (Space.Definable.mono (rawMixedSpace 1 0)
    (definableOfFormula φ fun z =>
      h z.val (((rawMixedSpace (M := M) 1 0).decode z).1 0)
        ((congrFun (mixedValues_decode z) (Sum.inl 0)).symm)) (Set.empty_subset _))

private def unaryObject
    (D : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) 1 0))
    (ω : GammaGroundVolumeForm hc S.toGammaGroundContext.base D) : Obj hc S 1 where
  arity := 0
  domain := D
  finite _ := Set.toFinite _
  form := ω

private def puncturedDomain :
    GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) 1 0) :=
  unaryDomain hc S (fun a => a ≠ 0 ∧ (1 : Γ M).val < vfValue a)
    (puncturedFormula (Sum.inl 0)) (realize_puncturedFormula (Sum.inl 0))

private def inverseValueForm
    (D : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) 1 0))
    (hn : ∀ z : D, z.val.1 0 ≠ 0) :
    GammaGroundVolumeForm hc S.toGammaGroundContext.base D where
  toFun z := ⟨(show Γ M from (DiamondIntegral.Section2.finiteValue _ (hn z))⁻¹),
    Set.mem_univ _⟩
  graph_definable := by
    let P := rawMixedSpace (M := M) 1 0
    let Q := volumeGammaSpace hc
    let i : P.Index := (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 0)
    let j : Q.Index := (0 : Fin 1)
    let t : LRV.Term (P.Index ⊕ Q.Index) := invRVTerm (Sum.inl i)
    let u : LRV.Term (P.Index ⊕ Q.Index) := Term.var (Sum.inr j)
    have hrel : (P.prod Q).Definable (∅ : Set M)
        {z | z.2.val = (vfValue (z.1.1 0))⁻¹} := by
      apply definableOfFormula (rvLe t u ⊓ rvLe u t)
      intro z
      let w := (P.prod Q).decode z
      have hx : (w.1.1 0).val = z.val (Sum.inl i) :=
        congrFun (mixedValues_decode ⟨z.val ∘ Sum.inl, z.property.1⟩) (Sum.inl 0)
      let r : CanonicalRV.RVSort M := ⟨z.val (Sum.inr j), z.property.2.1⟩
      have hr : w.2.val = Values.vrv r := rfl
      let a := DiamondIntegral.Section2.rv M (w.1.1 0)
      simp only [t, u, Formula.realize_inf, realize_rvLe, realize_invRVTerm, Term.realize_var]
      rw [← hx]
      change (iLe (iRVInvFn a.val) r.val ∧ iLe r.val (iRVInvFn a.val)) ↔
        w.2.val = (Values.vrv a)⁻¹
      rw [← RVOperations.inv_val]
      change Values.sameValue a⁻¹ r ↔ _
      rw [← Values.vrv_eq_iff a⁻¹ r, hr, eq_comm (a := Values.vrv r)]
      exact Iff.of_eq (congrArg (· = Values.vrv r) (map_inv₀ RVOperations.vrvHom a))
    have hD := D.definable.preimage
      (universalProductFst P Q S.toGammaGroundContext.base.real)
    apply (hD.inter (GammaGroundDefinable.of_real
      (hrel.mono (P.prod Q) (Set.empty_subset _)))).congr
    intro z
    constructor
    · rintro ⟨hz, he⟩
      exact ⟨⟨z.1, hz⟩, rfl, Subtype.ext he.symm⟩
    · rintro ⟨a, ha, hb⟩
      change z.1 ∈ D.carrier ∧ z.2.val = (vfValue (z.1.1 0))⁻¹
      rw [← ha, ← hb]
      exact ⟨a.property, rfl⟩

/-- `𝐌 = (𝔪, 0)`. -/
def objM : Obj hc S 1 :=
  let D := unaryDomain hc S (fun a => (1 : Γ M).val < vfValue a)
    (maxFormula (Sum.inl 0)) (realize_maxFormula (Sum.inl 0))
  unaryObject hc S D (gammaGroundOneForm D)

/-- `𝐎 = (𝒪, 0)`. -/
def objO : Obj hc S 1 :=
  let D := unaryDomain hc S (fun a => (1 : Γ M).val ≤ vfValue a)
    (intFormula (Sum.inl 0)) (realize_intFormula (Sum.inl 0))
  unaryObject hc S D (gammaGroundOneForm D)

/-- `𝐎^× = (𝒪 \ 𝔪, 0)`. -/
def objOunits : Obj hc S 1 :=
  let D := unaryDomain hc S (fun a => (1 : Γ M).val = vfValue a)
    (unitsFormula (Sum.inl 0)) (realize_unitsFormula (Sum.inl 0))
  unaryObject hc S D (gammaGroundOneForm D)

/-- `𝐓 = (𝔪 \ 0, -vv)`. -/
def objT : Obj hc S 1 :=
  unaryObject hc S (puncturedDomain hc S)
    (inverseValueForm hc S (puncturedDomain hc S) (fun z => z.property.1))

theorem objM_arity : (objM hc S).arity = 0 := rfl
theorem objO_arity : (objO hc S).arity = 0 := rfl
theorem objOunits_arity : (objOunits hc S).arity = 0 := rfl
theorem objT_arity : (objT hc S).arity = 0 := rfl

/-- The underlying set of `𝐌` is `𝔪`. -/
theorem objM_mem (z : (rawMixedSpace (M := M) 1 (objM hc S).arity).Carrier) :
    z ∈ (objM hc S).domain.carrier ↔ (1 : Γ M).val < vfValue (z.1 0) := Iff.rfl

/-- The underlying set of `𝐎` is `𝒪`. -/
theorem objO_mem (z : (rawMixedSpace (M := M) 1 (objO hc S).arity).Carrier) :
    z ∈ (objO hc S).domain.carrier ↔ (1 : Γ M).val ≤ vfValue (z.1 0) := Iff.rfl

/-- The underlying set of `𝐎^×` is `𝒪 \ 𝔪`. -/
theorem objOunits_mem (z : (rawMixedSpace (M := M) 1 (objOunits hc S).arity).Carrier) :
    z ∈ (objOunits hc S).domain.carrier ↔ (1 : Γ M).val = vfValue (z.1 0) := Iff.rfl

/-- The underlying set of `𝐓` is `𝔪 \ 0`. -/
theorem objT_mem (z : (rawMixedSpace (M := M) 1 (objT hc S).arity).Carrier) :
    z ∈ (objT hc S).domain.carrier ↔
      z.1 0 ≠ 0 ∧ (1 : Γ M).val < vfValue (z.1 0) := Iff.rfl

/-- The forms of `𝐌`, `𝐎`, `𝐎^×` are `0`. -/
theorem objM_form (z : (objM hc S).domain) : gammaGroundFormValue (objM hc S).form z = 1 := rfl
theorem objO_form (z : (objO hc S).domain) : gammaGroundFormValue (objO hc S).form z = 1 := rfl
theorem objOunits_form (z : (objOunits hc S).domain) :
    gammaGroundFormValue (objOunits hc S).form z = 1 := rfl

/-- The form of `𝐓` is `-vv`. -/
theorem objT_form (z : (objT hc S).domain) :
    ((gammaGroundFormValue (objT hc S).form z)⁻¹).val = vfValue (z.val.1 0) := by
  let a := DiamondIntegral.Section2.finiteValue (z.val.1 0) ((objT_mem hc S z.val).mp z.property).1
  change (a⁻¹⁻¹).val = _
  exact congrArg Subtype.val (inv_inv a)

/-- `𝐌` is bounded. -/
theorem objM_bounded : IsBounded hc S (objM hc S) := by
  refine ⟨1, S.valueSubgroup.one_mem, fun z =>
    ⟨fun i => ?_, le_of_eq (objM_form hc S z).symm⟩⟩
  rw [Subsingleton.elim i 0]
  exact ((objM_mem hc S z.val).mp z.property).le

/-- `𝐎` is bounded. -/
theorem objO_bounded : IsBounded hc S (objO hc S) := by
  refine ⟨1, S.valueSubgroup.one_mem, fun z =>
    ⟨fun i => ?_, le_of_eq (objO_form hc S z).symm⟩⟩
  rw [Subsingleton.elim i 0]
  exact (objO_mem hc S z.val).mp z.property

/-- `𝐎^×` is bounded. -/
theorem objOunits_bounded : IsBounded hc S (objOunits hc S) := by
  refine ⟨1, S.valueSubgroup.one_mem, fun z => ⟨fun i => ?_, ?_⟩⟩
  · rw [Subsingleton.elim i 0]
    exact ((objOunits_mem hc S z.val).mp z.property).le
  · rw [objOunits_form]

/-- `𝐓` is not bounded. -/
theorem objT_not_bounded : ¬ IsBounded hc S (objT hc S) := by
  rintro ⟨γ, _, hγ⟩
  obtain ⟨δ, hδ⟩ := exists_gt (max (1 : Γ M) γ⁻¹)
  obtain ⟨a, ha⟩ := DiamondIntegral.Section2.vfValue_surjective (M := M) δ.val
  have ha₀ : a ≠ 0 := fun h =>
    δ.property (ha.symm.trans ((DiamondIntegral.Section2.vfValue_eq_infinity_iff a).mpr h))
  let z : (objT hc S).domain :=
    ⟨(fun _ => a, Fin.elim0), (objT_mem hc S _).mpr
      ⟨ha₀, ha ▸ (lt_of_le_of_lt (le_max_left _ _) hδ)⟩⟩
  have hz : (gammaGroundFormValue (objT hc S).form z)⁻¹ = δ :=
    Subtype.ext ((objT_form hc S z).trans ha)
  exact (not_lt_of_ge (inv_le_inv_iff.mpr (hγ z).2))
    (hz ▸ (lt_of_le_of_lt (le_max_right _ _) hδ))

/-- `𝐌` as an object of `μVF^bdd[1]`. -/
def bddM : BddObj hc S 1 := ⟨objM hc S, objM_bounded hc S⟩

/-! ### Codes (Convention 4.2) and local volumes -/

private abbrev UnaryVars := (Fin 0 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0)
private def unaryVar : UnaryVars := Sum.inr (Sum.inl 0)

private def inverseGraph {α : Type} (i : α) : LRV.Formula (α ⊕ Fin 1) :=
  (Term.var (Sum.inr 0)).equal (invRVTerm (Sum.inl i))

private theorem realize_inverseGraph {K α : Type} [LRV.Structure K]
    (i : α) (z : α ⊕ Fin 1 → K) :
    (inverseGraph i).Realize z ↔ z (Sum.inr 0) = iRVInvFn (iRv (z (Sum.inl i))) := by
  rw [inverseGraph, Formula.realize_equal, Term.realize_var, realize_invRVTerm]

private theorem holds_plain {K α : Type} [LRV.Structure K] (ϖ : K)
    (φ : LRV.Formula α) (z : α → K) :
    Holds ϖ (incl.onFormula φ) z ↔ φ.Realize z :=
  LHom.realize_onFormula (M := Pointed K ϖ) incl φ

/-- A parameter-free quantifier-free code of `𝐌`. -/
def codeM : VFCode 0 0 1 := ⟨0, incl.onFormula (maxFormula unaryVar), FormCode.zero⟩
/-- A parameter-free quantifier-free code of `𝐎`. -/
def codeO : VFCode 0 0 1 := ⟨0, incl.onFormula (intFormula unaryVar), FormCode.zero⟩
/-- A parameter-free quantifier-free code of `𝐎^×`. -/
def codeOunits : VFCode 0 0 1 := ⟨0, incl.onFormula (unitsFormula unaryVar), FormCode.zero⟩
/-- A parameter-free quantifier-free code of `𝐓`. -/
def codeT : VFCode 0 0 1 :=
  ⟨0, incl.onFormula (puncturedFormula unaryVar),
    ⟨1, fun _ => ⟨1, Nat.one_pos, incl.onFormula (inverseGraph unaryVar)⟩⟩⟩

private theorem pointed_le_qf {α : Type} (a b : LRV.Term α) :
    (incl.onFormula (rvLe a b)).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem pointed_max_qf {α : Type} (i : α) : (incl.onFormula (maxFormula i)).IsQF :=
  (pointed_le_qf (rvTerm i) oneTerm).not

private theorem pointed_nonzero_qf {α : Type} (i : α) :
    (incl.onFormula (∼ (Term.equal (rvTerm i) zeroTerm))).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF.not

theorem codeM_isQF : codeM.IsQF :=
  ⟨pointed_max_qf _, fun i => i.elim0⟩

theorem codeO_isQF : codeO.IsQF :=
  ⟨pointed_le_qf _ _, fun i => i.elim0⟩

theorem codeOunits_isQF : codeOunits.IsQF :=
  ⟨(pointed_le_qf oneTerm (rvTerm unaryVar)).inf (pointed_le_qf (rvTerm unaryVar) oneTerm),
    fun i => i.elim0⟩

theorem codeT_isQF : codeT.IsQF :=
  ⟨(pointed_nonzero_qf unaryVar).inf (pointed_max_qf unaryVar),
    fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF⟩

/-- The codes define the objects, in the ambient model with any point `ϖ`. -/
theorem codeM_realizes (ϖ : M) :
    codeM.RealizesIn hc S.toGammaGroundContext.base ϖ noParams (objM hc S) := by
  refine ⟨rfl, fun x t => ?_, fun w => ⟨Fin.elim0, fun j => j.elim0, ?_⟩⟩
  · exact (objM_mem hc S _).trans
      ((holds_plain ϖ _ _).trans (realize_maxFormula unaryVar _ (x 0) rfl)).symm
  · rw [objM_form]
    exact (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm

theorem codeO_realizes (ϖ : M) :
    codeO.RealizesIn hc S.toGammaGroundContext.base ϖ noParams (objO hc S) := by
  refine ⟨rfl, fun x t => ?_, fun w => ⟨Fin.elim0, fun j => j.elim0, ?_⟩⟩
  · exact (objO_mem hc S _).trans
      ((holds_plain ϖ _ _).trans (realize_intFormula unaryVar _ (x 0) rfl)).symm
  · rw [objO_form]
    exact (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm

theorem codeOunits_realizes (ϖ : M) :
    codeOunits.RealizesIn hc S.toGammaGroundContext.base ϖ noParams (objOunits hc S) := by
  refine ⟨rfl, fun x t => ?_, fun w => ⟨Fin.elim0, fun j => j.elim0, ?_⟩⟩
  · exact (objOunits_mem hc S _).trans
      ((holds_plain ϖ _ _).trans (realize_unitsFormula unaryVar _ (x 0) rfl)).symm
  · rw [objOunits_form]
    exact (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm

theorem codeT_realizes (ϖ : M) :
    codeT.RealizesIn hc S.toGammaGroundContext.base ϖ noParams (objT hc S) := by
  refine ⟨rfl, fun x t => ?_, fun w => ?_⟩
  · exact (objT_mem hc S _).trans
      ((holds_plain ϖ _ _).trans (realize_puncturedFormula unaryVar _ (x 0) rfl)).symm
  · let a := w.val.1 0
    let r := DiamondIntegral.Section2.rv M a
    have hr : r ≠ 0 :=
      (RVOperations.rv_ne_zero a).mpr ((objT_mem hc S w.val).mp w.property).1
    let t : DiamondIntegral.Section2.RV M :=
      ⟨r⁻¹, fun ht => inv_ne_zero hr (ht.trans
        (Subtype.ext RVOperations.zero_val.symm))⟩
    let γ := gammaGroundFormValue (objT hc S).form w
    refine ⟨fun _ => γ, fun j => ⟨t, fun y _ => ?_, ?_⟩, ?_⟩
    · refine ((holds_plain ϖ _ _).trans (realize_inverseGraph unaryVar _)).trans ?_
      change y = iRVInvFn (iRv a.val) ↔ y = t.val.val
      rw [show t.val.val = iRVInvFn (iRv a.val) from RVOperations.inv_val r]
    · change γ ^ (1 : ℕ) = DiamondIntegral.Section2.rvFiniteValue t
      rw [pow_one]
      apply Subtype.ext
      change γ.val = Values.vrv r⁻¹
      have hγ : (γ⁻¹).val = Values.vrv r := objT_form hc S w
      rw [show Values.vrv r⁻¹ = (Values.vrv r)⁻¹ from map_inv₀ RVOperations.vrvHom r]
      change γ.val = (Values.vrv r)⁻¹
      rw [← hγ, ← Values.gamma_val_inv, inv_inv]
    · change γ = ∏ _ : Fin 1, γ
      exact (Fin.prod_univ_one (fun _ : Fin 1 => γ)).symm

/-- The code of `𝐎 × 𝐌` defines `𝐎 × 𝐌`. -/
theorem codeOM_realizes (ϖ : M) :
    (codeO.prod codeM).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      ((objO hc S).product (objM hc S)) := by
  refine ⟨rfl, fun x t => ?_, fun w => ⟨Fin.elim0, fun j => j.elim0, ?_⟩⟩
  · change (_, _) ∈ (gammaGroundMixedProductDomain (objO hc S).domain
      (objM hc S).domain).carrier ↔ _
    rw [mem_gammaGroundMixedProductDomain]
    change _ ↔ Holds ϖ (_ ⊓ _) _
    unfold Holds
    rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel]
    exact and_congr
      ((objO_mem hc S _).trans
        ((holds_plain ϖ _ _).trans (realize_intFormula unaryVar _ (x 0) rfl)).symm)
      ((objM_mem hc S _).trans
        ((holds_plain ϖ _ _).trans (realize_maxFormula unaryVar _ (x 1) rfl)).symm)
  · rw [GammaGroundMeasuredVFData.product_form, objO_form, objM_form, one_mul]
    exact (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm

private theorem local_maxFormula {α : Type} (L : PointedLocalField)
    (i : α) (z : α → L.K) (a : L.carrier) (ha : z i = Sum.inl a) :
    (maxFormula i).Realize z ↔ a ∈ maxIdeal L.carrier := by
  open ACVFQE.Models.ConcreteValued in
  rw [maxFormula, Formula.realize_not, realize_rvLe, realize_rvTerm, realize_oneTerm, ha,
    rvMap_eq, rvOne_eq, le_inr, value_one, RVCalc.vrv_rv, not_le]
  rfl

private theorem local_intFormula {α : Type} (L : PointedLocalField)
    (i : α) (z : α → L.K) (a : L.carrier) (ha : z i = Sum.inl a) :
    (intFormula i).Realize z ↔ a ∈ integers L.carrier := by
  open ACVFQE.Models.ConcreteValued in
  rw [intFormula, realize_rvLe, realize_rvTerm, realize_oneTerm, ha,
    rvMap_eq, rvOne_eq, le_inr, value_one, RVCalc.vrv_rv]
  rfl

private theorem local_puncturedFormula {α : Type} (L : PointedLocalField)
    (i : α) (z : α → L.K) (a : L.carrier) (ha : z i = Sum.inl a) :
    (puncturedFormula i).Realize z ↔ a ≠ 0 ∧ a ∈ maxIdeal L.carrier := by
  open ACVFQE.Models.ConcreteValued in
  rw [puncturedFormula, Formula.realize_inf, local_maxFormula L i z a ha,
    Formula.realize_not, Formula.realize_equal, realize_rvTerm, realize_zeroTerm, ha,
    rvMap_eq, rvZero_eq, Sum.inr.injEq, RVCalc.rv_eq_none_iff]

private theorem haarPi_eval_zero (L : PointedLocalField) (E : Set L.carrier)
    (hE : MeasurableSet E) :
    haarPi L.carrier 1 ((fun x : Fin 1 → L.carrier => x 0) ⁻¹' E) = haar L.carrier E := by
  have h := (measurePreserving_piUnique (fun _ : Fin 1 => haar L.carrier)).map_eq
  exact (Measure.map_apply (MeasurableEquiv.piUnique (fun _ : Fin 1 => L.carrier)).measurable
    hE).symm.trans (congrArg (fun m : Measure L.carrier => m E) h)

private theorem zero_form_volL (L : PointedLocalField) (A : VFCode 0 0 1)
    (hm : A.m = 0) (hf : A.form.r = 0) (E : Set L.carrier) (hE : MeasurableSet E)
    (hdom : ∀ t x, x ∈ A.fibreL L Fin.elim0 Fin.elim0 t ↔ x 0 ∈ E) :
    A.volL L Fin.elim0 Fin.elim0 = haar L.carrier E := by
  let : Unique (Fin A.m → L.RV) := by
    rw [hm]
    infer_instance
  rw [VFCode.volL, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  have he (t : Fin A.m → L.RV) :
      A.fibreL L Fin.elim0 Fin.elim0 t = (fun x => x 0) ⁻¹' E :=
    Set.ext (hdom t)
  have hw (x : Fin 1 → L.carrier) (t : Fin A.m → L.RV) :
      A.formL L Fin.elim0 Fin.elim0 x t = 0 := by
    let : IsEmpty (Fin A.form.r) := by rw [hf]; infer_instance
    change (∑ j, (A.form.pres j).valueL L _) = 0
    exact Finset.sum_of_isEmpty _
  have hq : qpowQ L.carrier 0 = 1 :=
    (qpowQ_coe_int (L := L.carrier) 0).trans qpow_zero
  simp only [he, hw, hq, setLIntegral_one]
  exact haarPi_eval_zero L E hE

/-- `vol_L(𝐌) = μ_L(𝔪_L) = 1`. -/
theorem codeM_volL (L : PointedLocalField) : codeM.volL L Fin.elim0 Fin.elim0 = 1 := by
  rw [zero_form_volL L codeM rfl rfl _ (measurableSet_maxIdeal L.carrier),
    haar_maxIdeal]
  intro t x
  exact (holds_plain L.pt _ _).trans (local_maxFormula L unaryVar _ (x 0) rfl)

/-! ### The code of `𝐌` with ignored parameters -/

private def paramVar (p q : ℕ) : (Fin p ⊕ Fin q) ⊕ (Fin 1 ⊕ Fin 0) := Sum.inr (Sum.inl 0)

/-- The code `codeM` with `p` VF and `q` RV parameters that it does not use. It defines `𝐌` at
every parameter tuple (`codeMParams_realizes`), with `vol_L = 1` (`codeMParams_volL`). -/
def codeMParams (p q : ℕ) : VFCode p q 1 :=
  ⟨0, incl.onFormula (maxFormula (paramVar p q)), FormCode.zero⟩

theorem codeMParams_isQF (p q : ℕ) : (codeMParams p q).IsQF :=
  ⟨pointed_max_qf _, fun i => i.elim0⟩

/-- `codeMParams p q` defines `𝐌` at every parameter tuple, in the ambient model with any
point `ϖ`. -/
theorem codeMParams_realizes {p q : ℕ} (ϖ : M) (s : Fin p ⊕ Fin q → M) :
    (codeMParams p q).RealizesIn hc S.toGammaGroundContext.base ϖ s (objM hc S) := by
  refine ⟨rfl, fun x t => ?_, fun w => ⟨Fin.elim0, fun j => j.elim0, ?_⟩⟩
  · exact (objM_mem hc S _).trans
      ((holds_plain ϖ _ _).trans (realize_maxFormula (paramVar p q) _ (x 0) rfl)).symm
  · rw [objM_form]
    exact (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm

private theorem zero_form_volL_params {p q : ℕ} (L : PointedLocalField) (A : VFCode p q 1)
    (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (hm : A.m = 0) (hf : A.form.r = 0) (E : Set L.carrier) (hE : MeasurableSet E)
    (hdom : ∀ t x, x ∈ A.fibreL L b c t ↔ x 0 ∈ E) :
    A.volL L b c = haar L.carrier E := by
  let : Unique (Fin A.m → L.RV) := by
    rw [hm]
    infer_instance
  rw [VFCode.volL, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  have he (t : Fin A.m → L.RV) :
      A.fibreL L b c t = (fun x => x 0) ⁻¹' E :=
    Set.ext (hdom t)
  have hw (x : Fin 1 → L.carrier) (t : Fin A.m → L.RV) :
      A.formL L b c x t = 0 := by
    let : IsEmpty (Fin A.form.r) := by rw [hf]; infer_instance
    change (∑ j, (A.form.pres j).valueL L _) = 0
    exact Finset.sum_of_isEmpty _
  have hq : qpowQ L.carrier 0 = 1 :=
    (qpowQ_coe_int (L := L.carrier) 0).trans qpow_zero
  simp only [he, hw, hq, setLIntegral_one]
  exact haarPi_eval_zero L E hE

/-- `vol_L(𝐌) = μ_L(𝔪_L) = 1` at every parameter tuple. -/
theorem codeMParams_volL {p q : ℕ} (L : PointedLocalField) (b : Fin p → L.carrier)
    (c : Fin q → L.RV) : (codeMParams p q).volL L b c = 1 := by
  rw [zero_form_volL_params L (codeMParams p q) b c rfl rfl _ (measurableSet_maxIdeal L.carrier),
    haar_maxIdeal]
  intro t x
  exact (holds_plain L.pt _ _).trans (local_maxFormula L (paramVar p q) _ (x 0) rfl)

/-- `vol_L(𝐎 × 𝐌) = q_L`. -/
theorem codeOM_volL (L : PointedLocalField) :
    (codeO.prod codeM).volL L Fin.elim0 Fin.elim0 = (L.q : ℝ≥0∞) := by
  rw [volL_prod codeO codeM codeO_isQF codeM_isQF, codeM_volL, mul_one]
  refine (zero_form_volL L codeO rfl rfl _ (measurableSet_integers L.carrier) ?_).trans
    (haar_integers L.carrier)
  intro t x
  exact (holds_plain L.pt _ _).trans (local_intFormula L unaryVar _ (x 0) rfl)

private theorem codeT_formL (L : PointedLocalField) (x : Fin 1 → L.carrier)
    (s : RVLUnit L.carrier) (hs : rvL L.carrier (x 0) = some s) :
    codeT.formL L Fin.elim0 Fin.elim0 x Fin.elim0 =
      (((-vrvZ L.carrier s : ℤ) : ℚ) : WithTop ℚ) := by
  have hx : x 0 ≠ 0 := by
    intro hz
    have h := ((RVCalc.rv_eq_none_iff (v := vL L.carrier)).mpr hz).symm.trans hs
    cases h
  let a := codeT.assignL L Fin.elim0 Fin.elim0 x Fin.elim0
  let P := codeT.form.pres (show Fin codeT.form.r from (0 : Fin 1))
  have hg (u : RVLUnit L.carrier) : P.HoldsL L a u ↔ u = s⁻¹ := by
    change Holds L.pt (incl.onFormula (inverseGraph unaryVar))
      (Sum.elim a (fun _ => L.rvPt u)) ↔ _
    rw [holds_plain, realize_inverseGraph]
    change (Sum.inr (some u) : L.K) = iRVInvFn (iRv (Sum.inl (x 0))) ↔ _
    open ACVFQE.Models.ConcreteValued in
    rw [rvMap_eq, rvInv_eq]
    change (Sum.inr (some u) : L.K) =
      Sum.inr ((rvL L.carrier (x 0)).map Inv.inv) ↔ _
    rw [hs, Option.map_some, Sum.inr.injEq, Option.some.injEq]
  have he : ∃! u, P.HoldsL L a u := ⟨s⁻¹, (hg _).2 rfl, fun u h => (hg u).1 h⟩
  have hi : vrvZ L.carrier s⁻¹ = -vrvZ L.carrier s := by
    have hr := RVCalc.rv_of_ne (v := vL L.carrier) hx
    have hsi : rvL L.carrier (x 0)⁻¹ = some s⁻¹ := by
      rw [← Option.some.inj (hr.symm.trans hs)]
      exact RVCalc.rv_inv hx
    rw [vrvZ_rv (inv_ne_zero hx) hsi, ordZ_inv, ← vrvZ_rv hx hs]
  change (∑ i : Fin 1, (codeT.form.pres (show Fin codeT.form.r from i)).valueL L a) = _
  rw [Fin.sum_univ_one]
  change P.valueL L a = _
  rw [PresCode.valueL, dite_eq_left he, (hg _).1 he.choose_spec.1, hi]
  change ((↑(((-vrvZ L.carrier s : ℤ) : ℚ) / 1) : WithTop ℚ)) = _
  rw [div_one]

/-- `vol_L(𝐓) = Σ_{j ≥ 1} (q_L - 1) q_L^{-j} q_L^{j} = ∞`. -/
theorem codeT_volL (L : PointedLocalField) : codeT.volL L Fin.elim0 Fin.elim0 = ⊤ := by
  classical
  obtain ⟨π, hπ, hπord⟩ := exists_uniformizer (L := L.carrier)
  -- The fibre of `rv(π^(n+1))` contributes one unit of weighted mass for each `n`.
  let a (n : ℕ) := π ^ (n + 1)
  have ha (n : ℕ) : a n ≠ 0 := pow_ne_zero _ hπ
  have hord (n : ℕ) : ordZ L.carrier (a n) = (n : ℤ) + 1 := by
    simp only [a, ordZ_pow, hπord, mul_one, Nat.cast_add, Nat.cast_one]
  let s (n : ℕ) : RVLUnit L.carrier :=
    QuotientGroup.mk' (RVCalc.principalUnits (vL L.carrier)) (Units.mk0 (a n) (ha n))
  have hs (n : ℕ) : rvL L.carrier (a n) = some (s n) := RVCalc.rv_of_ne (ha n)
  have hv (n : ℕ) : vrvZ L.carrier (s n) = (n : ℤ) + 1 :=
    (vrvZ_rv (ha n) (hs n)).trans (hord n)
  let E (n : ℕ) : Set (Fin 1 → L.carrier) :=
    (fun x => x 0) ⁻¹' (rvL L.carrier ⁻¹' {some (s n)})
  have hE (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_rvL_fibre L.carrier _).preimage (measurable_pi_apply 0)
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have he : s i = s j := Option.some.inj (hi.symm.trans hj)
    have hn := congrArg (vrvZ L.carrier) he
    rw [hv, hv] at hn
    exact hij (Int.ofNat_inj.mp (add_right_cancel hn))
  let D := codeT.fibreL L Fin.elim0 Fin.elim0 Fin.elim0
  have hsub : (⋃ n, E n) ⊆ D := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    have hne : x 0 ≠ 0 := by
      intro hz
      change rvL L.carrier (x 0) = some (s n) at hn
      have h := ((RVCalc.rv_eq_none_iff (v := vL L.carrier)).mpr hz).symm.trans hn
      cases h
    change Holds L.pt (incl.onFormula (puncturedFormula unaryVar)) _
    refine (holds_plain L.pt _ _).mpr ((local_puncturedFormula L unaryVar _ (x 0) rfl).mpr
      ⟨hne, (vL_lt_one_iff hne).mpr ?_⟩)
    rw [← vrvZ_rv hne hn, hv]
    positivity
  let f (x : Fin 1 → L.carrier) :=
    qpowQ L.carrier (codeT.formL L Fin.elim0 Fin.elim0 x Fin.elim0)
  have hmass (n : ℕ) : (∫⁻ x in E n, f x ∂haarPi L.carrier 1) = 1 := by
    let Q : ℝ≥0∞ := L.q
    let j := vrvZ L.carrier (s n)
    have hw (x) (hx : x ∈ E n) : f x = Q ^ j := by
      dsimp only [f]
      rw [codeT_formL L x (s n) hx, qpowQ_coe_int, qpow_coe, neg_neg]
      rfl
    have hmeas : haarPi L.carrier 1 (E n) = Q ^ (-j) := by
      rw [haarPi_eval_zero L _ (measurableSet_rvL_fibre L.carrier _)]
      exact haar_rvL_fibre L.carrier (s n)
    rw [setLIntegral_congr_fun (hE n) hw, setLIntegral_const, hmeas, ENNReal.zpow_neg]
    have hQ : 1 < Q := by
      change 1 < (q L.carrier : ℝ≥0∞)
      exact_mod_cast one_lt_q L.carrier
    exact ENNReal.mul_inv_cancel
      (ENNReal.zpow_pos (zero_lt_one.trans hQ).ne' (ENNReal.natCast_ne_top _) _).ne'
      (ENNReal.zpow_ne_top (zero_lt_one.trans hQ).ne' (ENNReal.natCast_ne_top _) _)
  change (∑' t : Fin 0 → L.RV, ∫⁻ x in codeT.fibreL L Fin.elim0 Fin.elim0 t,
    qpowQ L.carrier (codeT.formL L Fin.elim0 Fin.elim0 x t) ∂haarPi L.carrier 1) = ⊤
  have hle := ENNReal.le_tsum (f := fun t : Fin 0 → L.RV =>
    ∫⁻ x in codeT.fibreL L Fin.elim0 Fin.elim0 t,
      qpowQ L.carrier (codeT.formL L Fin.elim0 Fin.elim0 x t) ∂haarPi L.carrier 1) Fin.elim0
  apply top_unique
  calc
    ⊤ = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ = ∑' n, ∫⁻ x in E n, f x ∂haarPi L.carrier 1 := tsum_congr (fun n => (hmass n).symm)
    _ = ∫⁻ x in ⋃ n, E n, f x ∂haarPi L.carrier 1 := (lintegral_iUnion hE hd f).symm
    _ ≤ ∫⁻ x in D, f x ∂haarPi L.carrier 1 := lintegral_mono_set hsub
    _ ≤ _ := hle

end SpecializingHK.PaperI.Section5
