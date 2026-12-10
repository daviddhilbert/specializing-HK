import SpecializingHK.PaperII.Section5.Statements
import SpecializingHK.PaperII.Section5.Schwartz
import SpecializingHK.PaperII.Section4.Cor43
import SpecializingHK.PaperI.Section4.FormulaKit

/-!
# Paper II, Section 5: codes of `𝐃_{a,γ}` and `𝐄[c]`

This module proves:
* `bernCode` (`BernCode`): for every integer polynomial `G ∈ ℤ[w_1, …, w_p, y_1, …, y_n]`, the
  quantifier-free code of the exponential datum `𝐃_{a, vv(r)} = (Y_{vv(r)}, vv ∘ G_b, a · y)` with
  parameters `(b, a, r)` realizes every exponential datum satisfying `IsBernD` over a base
  containing `ϖ, b, a, r`, and in every local field `L ∈ 𝔏` (for `r ≠ 0`) it is well defined
  (`WellDefinedL`) and its exponential integral `expIntL` equals `bernDL`.
* `def51ShiftCode` (`Def51ShiftCode`): for every definable family `𝐄 = (A, ω, ξ)` of exponential
  data, the evident code with extra parameter `c` (domain
  `A(b, x, t) ∧ ∃ z (ξ(b, x, t, z) ∧ vv(z - c) > 0)`, same RV coordinates and form as `A`)
  realizes `𝐄[c]` over every base containing `ϖ, b, c`, and in every local field `L ∈ 𝔏` its
  fibres and form agree with `shiftFibreL` and `A.formL` whenever `ξ` is functional on the fibre.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal Pointwise Topology
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF RV vfValue finiteValue rvFiniteValue)
open ACVFQE.Models.HenselianTheory (FieldInterpretation)

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3 SpecializingHK.PaperI.Section4
open SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section4 (mvPolyTerm realize_mvPolyTerm vfTupleL)

/-! ## Shared term and formula helpers -/

section Helpers

private def vfZeroT {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfZero) Fin.elim0

private def vfOneT {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfOne) Fin.elim0

private def vfMulT {α : Type} (x y : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfMul) ![x, y]

/-- `val(x) ≤ val(y)`, i.e. `v(y) ≤ v(x)` for a multiplicative valuation `v`. -/
private def valLE {α : Type} (x y : LRVpt.Term α) : LRVpt.Formula α :=
  PtTerm.le (PtTerm.rv x) (PtTerm.rv y)

/-- `val(x) < val(y)`, i.e. `v(y) < v(x)` for a multiplicative valuation `v`. -/
private def valLT {α : Type} (x y : LRVpt.Term α) : LRVpt.Formula α :=
  ∼(valLE y x)

private theorem qf_iInf {α β : Type} [Finite β] (f : β → LRVpt.Formula α)
    (hf : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  classical
  have h (l : List β) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons a l ih => exact (hf a).inf ih
  exact h _

private theorem eval_specPoly_as_aeval {p n : ℕ} {K : Type} [CommRing K]
    (G : MvPolynomial (Fin p ⊕ Fin n) ℤ) (b : Fin p → K) (y : Fin n → K) :
    MvPolynomial.eval y (specPoly G b) = MvPolynomial.aeval (Sum.elim b y) G := by
  let F : MvPolynomial (Fin p ⊕ Fin n) ℤ →+* K :=
    (MvPolynomial.eval y).comp
      (MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.C (b i)) MvPolynomial.X)).toRingHom
  have he : F = (MvPolynomial.aeval (Sum.elim b y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [F, map_intCast]
    · intro i
      cases i <;> simp [F]
  exact DFunLike.congr_fun he G

section FieldSemantics

variable {K Γ M α : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure M]
  {v : Valuation K Γ} (F : FieldInterpretation (M := M) v) (pt : M) (s : α → M)

private theorem realize_vfZeroT :
    (vfZeroT : LRVpt.Term α).realize (M := Pointed M pt) s = F.pack 0 := by
  change Structure.funMap (L := LRV) (M := M) Fn.vfZero _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfZero)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))).trans F.zero.symm

private theorem realize_vfOneT :
    (vfOneT : LRVpt.Term α).realize (M := Pointed M pt) s = F.pack 1 := by
  change Structure.funMap (L := LRV) (M := M) Fn.vfOne _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfOne)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))).trans F.one.symm

private theorem realize_vfMulT {x y : LRVpt.Term α} {a b : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a)
    (hy : y.realize (M := Pointed M pt) s = F.pack b) :
    (vfMulT x y).realize (M := Pointed M pt) s = F.pack (a * b) := by
  change (Functions.apply₂ (L := LRVpt) (Sum.inl Fn.vfMul) x y).realize (M := Pointed M pt) s = _
  exact (Term.realize_functions_apply₂ (M := Pointed M pt) (f := Sum.inl Fn.vfMul)
    (t₁ := x) (t₂ := y) (v := s)).trans ((congrArg₂ iVFMul hx hy).trans (F.mul a b).symm)

private theorem realize_vfSubT {x y : LRVpt.Term α} {a b : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a)
    (hy : y.realize (M := Pointed M pt) s = F.pack b) :
    (PtTerm.vfSub x y).realize (M := Pointed M pt) s = F.pack (a - b) := by
  have hn := Term.realize_functions_apply₁ (M := Pointed M pt) (f := Sum.inl Fn.vfNeg)
    (t := y) (v := s)
  have ha := Term.realize_functions_apply₂ (M := Pointed M pt) (f := Sum.inl Fn.vfAdd)
    (t₁ := x) (t₂ := Term.func (Sum.inl Fn.vfNeg) ![y]) (v := s)
  exact ha.trans ((congrArg₂ iVFAdd hx (hn.trans ((congrArg iVFNeg hy).trans
    (F.neg b).symm))).trans (by rw [sub_eq_add_neg, F.add]))

private theorem realize_rvT {x : LRVpt.Term α} {a : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a) :
    (PtTerm.rv x).realize (M := Pointed M pt) s = iRv (F.pack a) := by
  change (Functions.apply₁ (L := LRVpt) (Sum.inl Fn.rvMap) x).realize (M := Pointed M pt) s = _
  exact (Term.realize_functions_apply₁ (M := Pointed M pt) (f := Sum.inl Fn.rvMap)
    (t := x) (v := s)).trans (congrArg iRv hx)

private theorem holds_valLE {x y : LRVpt.Term α} {a b : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a)
    (hy : y.realize (M := Pointed M pt) s = F.pack b) :
    Holds pt (valLE x y) s ↔ v b ≤ v a := by
  change (PtTerm.le (PtTerm.rv x) (PtTerm.rv y)).Realize (M := Pointed M pt) s ↔ _
  rw [show (PtTerm.le (PtTerm.rv x) (PtTerm.rv y)).Realize (M := Pointed M pt) s ↔
    iLe ((PtTerm.rv x).realize (M := Pointed M pt) s)
      ((PtTerm.rv y).realize (M := Pointed M pt) s) from
    Formula.realize_rel₂ (L := LRVpt) (R := Sum.inl Rel.rvLe)]
  rw [realize_rvT F pt s hx, realize_rvT F pt s hy]
  exact F.compare b a

private theorem holds_valLT {x y : LRVpt.Term α} {a b : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a)
    (hy : y.realize (M := Pointed M pt) s = F.pack b) :
    Holds pt (valLT x y) s ↔ v b < v a := by
  change (show LRVpt.Formula α from ∼(valLE y x)).Realize (M := Pointed M pt) s ↔ _
  rw [Formula.realize_not]
  change (¬ Holds pt (valLE y x) s) ↔ _
  rw [holds_valLE F pt s hy hx, not_le]

private theorem holds_neZero {x : LRVpt.Term α} {a : K}
    (hx : x.realize (M := Pointed M pt) s = F.pack a) :
    Holds pt (∼(x.equal vfZeroT)) s ↔ a ≠ 0 := by
  change (show LRVpt.Formula α from ∼(x.equal vfZeroT)).Realize (M := Pointed M pt) s ↔ _
  rw [Formula.realize_not, Formula.realize_equal, hx, realize_vfZeroT F pt s]
  exact not_congr F.injective.eq_iff

private theorem realize_polyT {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ)
    (u : Fin p → LRVpt.Term α) (w : Fin n → LRVpt.Term α) (b : Fin p → K) (y : Fin n → K)
    (hb : ∀ i, (u i).realize (M := Pointed M pt) s = F.pack (b i))
    (hy : ∀ i, (w i).realize (M := Pointed M pt) s = F.pack (y i)) :
    (mvPolyTerm (MvPolynomial.rename finSumFinEquiv G) (Fin.addCases u w)).realize
        (M := Pointed M pt) s =
      F.pack (MvPolynomial.eval y (specPoly G b)) := by
  rw [realize_mvPolyTerm F pt s _ _ (Fin.append b y), MvPolynomial.aeval_rename,
    eval_specPoly_as_aeval]
  · congr 3
    funext i
    cases i with
    | inl i => exact Fin.append_left b y i
    | inr i => exact Fin.append_right b y i
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.addCases_left, Fin.append_left] using hb j
    · simpa only [Fin.addCases_right, Fin.append_right] using hy j

end FieldSemantics

private theorem ambient_valLE {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x y : VF M) : ambientValuation y ≤ ambientValuation x ↔ vfValue x ≤ vfValue y :=
  (Values.presentation_compatible y x).symm.trans (Values.vf_pred_iff_gamma_le y x)

private theorem ambient_lt_one_iff_inMax {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x : VF M) : ambientValuation x < 1 ↔ InMax x := by
  rw [← map_one (ambientValuation (M := M)), ← not_le, ambient_valLE, not_le]
  change Values.vfValueHom (1 : VF M) < vfValue x ↔ (1 : Section2.Γ M).val < vfValue x
  rw [map_one, Values.gamma_val_one]

private theorem ambient_bern_bound {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (r y : VF M) (hr : r ≠ 0) :
    ambientValuation (r * y) ≤ 1 ↔ ((finiteValue r hr)⁻¹).val ≤ vfValue y := by
  have h := ambient_valLE r⁻¹ y
  rw [map_inv₀] at h
  have he : vfValue r⁻¹ = ((finiteValue r hr)⁻¹).val := by
    change Values.vfValueHom r⁻¹ = _
    rw [map_inv₀, Values.gamma_val_inv]
    rfl
  rw [he] at h
  rw [← h, map_mul]
  exact (by simpa only [mul_one] using
    (le_inv_mul_iff₀ (a := ambientValuation y) (b := 1)
      (pos_iff_ne_zero.mpr ((ambientValuation (M := M)).ne_zero_iff.mpr hr))).symm :
        ambientValuation r * ambientValuation y ≤ 1 ↔ _)

private theorem local_bern_bound (L : PointedLocalField) (r y : L.carrier) (hr : r ≠ 0) :
    vL L.carrier (r * y) ≤ 1 ↔ ((-ordZ L.carrier r : ℤ) : WithTop ℤ) ≤ ord L.carrier y := by
  by_cases hy : y = 0
  · simp [hy]
  rw [vL_le_one_iff (mul_ne_zero hr hy), ordZ_mul hr hy, ord_of_ne_zero hy, WithTop.coe_le_coe]
  omega

private theorem formCode_valueL_relabel {α β : Type} (ω : FormCode α) (g : α → β)
    (L : PointedLocalField) (a : β → L.K) :
    (ω.relabel g).valueL L a = ω.valueL L (a ∘ g) := by
  unfold FormCode.valueL
  apply Finset.sum_congr rfl
  intro i _
  let τ := ω.pres i
  change (τ.relabel g).valueL L a = τ.valueL L (a ∘ g)
  have h : (τ.relabel g).HoldsL L a = τ.HoldsL L (a ∘ g) := by
    funext t
    apply propext
    change (τ.graph.relabel (Sum.map g id)).Realize
      (M := Pointed L.K L.pt) (Sum.elim a (fun _ => L.rvPt t)) ↔
      τ.graph.Realize (M := Pointed L.K L.pt) (Sum.elim (a ∘ g) (fun _ => L.rvPt t))
    rw [Formula.realize_relabel]
    apply Iff.of_eq
    apply congrArg (fun s : α ⊕ Fin 1 → Pointed L.K L.pt => τ.graph.Realize s)
    funext j
    cases j <;> rfl
  rw [PresCode.valueL, PresCode.valueL, h]
  rfl

end Helpers

/-! ## `bernCode`: quantifier-free code of `𝐃_{a, vv(r)}` -/

section BernCode

private abbrev BernVars (p n : ℕ) := (Fin (p + n + 1) ⊕ Fin 0) ⊕ (Fin n ⊕ Fin 0)

private def bTerm {p n : ℕ} (i : Fin p) : LRVpt.Term (BernVars p n) :=
  Term.var (Sum.inl (Sum.inl (Fin.castAdd 1 (Fin.castAdd n i))))

private def aTerm {p n : ℕ} (i : Fin n) : LRVpt.Term (BernVars p n) :=
  Term.var (Sum.inl (Sum.inl (Fin.castAdd 1 (Fin.natAdd p i))))

private def rTerm {p n : ℕ} : LRVpt.Term (BernVars p n) :=
  Term.var (Sum.inl (Sum.inl (Fin.natAdd (p + n) 0)))

private def yTerm {p n : ℕ} (i : Fin n) : LRVpt.Term (BernVars p n) :=
  Term.var (Sum.inr (Sum.inl i))

private def dotPoly (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℤ :=
  ∑ i, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)

private def bernPolyT {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ) :
    LRVpt.Term (BernVars p n) :=
  mvPolyTerm (MvPolynomial.rename finSumFinEquiv G) (Fin.addCases bTerm yTerm)

private def bernDotT {p n : ℕ} : LRVpt.Term (BernVars p n) :=
  mvPolyTerm (MvPolynomial.rename finSumFinEquiv (dotPoly n)) (Fin.addCases aTerm yTerm)

private def bernVFCode {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ) :
    VFCode (p + n + 1) 0 n where
  m := 0
  dom :=
    ∼((bernPolyT G).equal vfZeroT) ⊓
      Formula.iInf (fun i : Fin n => valLE vfOneT (vfMulT rTerm (yTerm i)))
  form :=
    ⟨1, fun _ => ⟨1, Nat.one_pos,
      (Term.var (Sum.inr 0)).equal (PtTerm.rv ((bernPolyT G).relabel Sum.inl))⟩⟩

private def bernExpCode {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ) :
    ExpCode (p + n + 1) 0 n where
  A := bernVFCode G
  ξ := (Term.var (Sum.inr (Sum.inl 0))).equal (bernDotT.relabel Sum.inl)

private theorem bernExpCode_A_isQF {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ) :
    (bernExpCode G).A.IsQF :=
  ⟨((BoundedFormula.IsAtomic.equal _ _).isQF.not).inf
      (qf_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF),
    fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF⟩

private theorem bernExpCode_ξ_isQF {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ) :
    (bernExpCode G).ξ.IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

section BernSemantics

variable {K Γ M : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure M]
  {v : Valuation K Γ} {p n : ℕ} (F : FieldInterpretation (M := M) v) (pt : M)
  (s : BernVars p n → M) (b : Fin p → K) (a : Fin n → K) (r : K) (y : Fin n → K)
  (hb : ∀ i, s (Sum.inl (Sum.inl (Fin.castAdd 1 (Fin.castAdd n i)))) = F.pack (b i))
  (ha : ∀ i, s (Sum.inl (Sum.inl (Fin.castAdd 1 (Fin.natAdd p i)))) = F.pack (a i))
  (hr : s (Sum.inl (Sum.inl (Fin.natAdd (p + n) 0))) = F.pack r)
  (hy : ∀ i, s (Sum.inr (Sum.inl i)) = F.pack (y i))

include F hb hy in
private theorem bernPolyT_realize (G : MvPolynomial (Fin p ⊕ Fin n) ℤ) :
    (bernPolyT G).realize (M := Pointed M pt) s = F.pack (MvPolynomial.eval y (specPoly G b)) :=
  realize_polyT F pt s G bTerm yTerm b y hb hy

include F ha hy in
private theorem bernDotT_realize :
    (bernDotT (p := p) (n := n)).realize (M := Pointed M pt) s = F.pack (∑ i, a i * y i) := by
  rw [bernDotT, realize_polyT F pt s (dotPoly n) aTerm yTerm a y ha hy, eval_specPoly_as_aeval]
  simp [dotPoly]

include F hb hr hy in
private theorem holds_bernDom (G : MvPolynomial (Fin p ⊕ Fin n) ℤ) :
    Holds pt (bernExpCode G).A.dom s ↔
      MvPolynomial.eval y (specPoly G b) ≠ 0 ∧ ∀ i, v (r * y i) ≤ 1 := by
  change (bernExpCode G).A.dom.Realize (M := Pointed M pt) s ↔ _
  simp only [bernExpCode, bernVFCode, Formula.realize_inf, Formula.realize_iInf]
  exact and_congr
    (holds_neZero F pt s (bernPolyT_realize F pt s b y hb hy G))
    (forall_congr' fun i =>
      (holds_valLE F pt s (realize_vfOneT F pt s)
        (realize_vfMulT F pt s (x := rTerm) (y := yTerm i) hr (hy i))).trans (by rw [map_one]))

include F hb hy in
private theorem holds_bernForm (G : MvPolynomial (Fin p ⊕ Fin n) ℤ)
    (u : M) (j : Fin (bernExpCode G).A.form.r) :
    Holds pt ((bernExpCode G).A.form.pres j).graph (Sum.elim s (fun _ => u)) ↔
      u = iRv (F.pack (MvPolynomial.eval y (specPoly G b))) := by
  change ((Term.var (Sum.inr 0)).equal (PtTerm.rv ((bernPolyT G).relabel Sum.inl))).Realize
    (M := Pointed M pt) (Sum.elim s (fun _ => u)) ↔ _
  rw [Formula.realize_equal, Term.realize_var]
  change u = (PtTerm.rv ((bernPolyT G).relabel Sum.inl)).realize
    (M := Pointed M pt) (Sum.elim s (fun _ : Fin 1 => u)) ↔ _
  exact (congrArg (fun z : M => u = z)
    (realize_rvT F pt _ (by
      rw [Term.realize_relabel]
      exact bernPolyT_realize F pt s b y hb hy G))).to_iff

include F ha hy in
private theorem holds_bernPhase (G : MvPolynomial (Fin p ⊕ Fin n) ℤ)
    (w : Fin 1 ⊕ Fin 0 → M) (c : K) (hc : w (Sum.inl 0) = F.pack c) :
    Holds pt (bernExpCode G).ξ (Sum.elim s w) ↔ c = ∑ i, a i * y i := by
  change ((Term.var (Sum.inr (Sum.inl 0))).equal (bernDotT.relabel Sum.inl)).Realize
    (M := Pointed M pt) (Sum.elim s w) ↔ _
  rw [Formula.realize_equal, Term.realize_var, Sum.elim_inr, Term.realize_relabel]
  change w (Sum.inl 0) = (bernDotT (p := p) (n := n)).realize (M := Pointed M pt) s ↔ _
  rw [hc, bernDotT_realize F pt s a y ha hy, F.injective.eq_iff]

end BernSemantics

section BernLocal

private theorem secondCountableTopology_localField (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : SecondCountableTopology K := by
  let _ : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  have _ : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup (G := K)
  let _ : (Valued.v (R := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K).comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let _ : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField K (ValuativeRel.ValueGroupWithZero K)
  have _ : ProperSpace K :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  exact secondCountable_of_proper (α := K)

private theorem isCompact_fracIdeal_local (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℤ) : IsCompact (fracIdeal K m) := by
  obtain ⟨c, hc, hord⟩ := ordZ_surjective (L := K) (m - 1)
  have hEq : c • maxIdeal K = fracIdeal K m := by
    rw [← fracIdeal_one K, smul_fracIdeal K hc 1, hord]
    congr 1
    omega
  rw [← hEq]
  exact (isCompact_maxIdeal K).image (continuous_const_smul c)

private theorem qpow_ord_ne_top (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : K) :
    qpow K (ord K x) ≠ ⊤ := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [ord_of_ne_zero hx, qpow_coe, ← ENNReal.rpow_intCast]
    have hq0 : (q K : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q K)).ne'
    exact ENNReal.rpow_ne_top_of_ne_zero hq0 (ENNReal.natCast_ne_top _)

private theorem continuousAt_absR_of_ne_zero (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {x : K} (hx : x ≠ 0) :
    ContinuousAt (absR K) x := by
  have hnhds : x +ᵥ fracIdeal K (ordZ K x + 1) ∈ 𝓝 x :=
    ((isOpen_fracIdeal K (ordZ K x + 1)).vadd x).mem_nhds
      ⟨0, zero_mem_fracIdeal K _, by simp⟩
  have hev : absR K =ᶠ[𝓝 x] fun _ => absR K x := by
    refine Filter.mem_of_superset hnhds ?_
    rintro _ ⟨t, ht, rfl⟩
    change absR K (x + t) = absR K x
    have hlt : vL K t < vL K x := by
      by_cases ht0 : t = 0
      · rw [ht0, map_zero]
        exact zero_lt_iff.mpr ((vL K).ne_zero_iff.mpr hx)
      · rw [vL_lt_iff ht0 hx]
        have hle : ((ordZ K x + 1 : ℤ) : WithTop ℤ) ≤ (ordZ K t : WithTop ℤ) := by
          simpa [fracIdeal, ord_of_ne_zero ht0] using ht
        rw [WithTop.coe_le_coe] at hle
        omega
    have hvEq : vL K (x + t) = vL K x := by
      rw [add_comm]
      exact (vL K).map_add_eq_of_lt_right hlt
    have hxt0 : x + t ≠ 0 := by
      intro h0
      have : vL K x = 0 := by simpa [h0] using hvEq.symm
      exact hx ((vL K).zero_iff.mp this)
    have hordEq : ordZ K (x + t) = ordZ K x := (vL_eq_iff hxt0 hx).mp hvEq
    unfold absR
    rw [ord_of_ne_zero hxt0, ord_of_ne_zero hx, hordEq]
  exact continuousAt_const.congr hev.symm

private theorem continuous_of_psi (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) :
    Continuous ψ := by
  have hlc : IsLocallyConstant ψ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    refine Filter.mem_of_superset
      (((isOpen_maxIdeal K).vadd x).mem_nhds ⟨0, by simp [maxIdeal], by simp⟩) ?_
    rintro y ⟨t, ht, rfl⟩
    simp [vadd_eq_add, AddChar.map_add_eq_mul, hψ.1 t ht]
  exact hlc.continuous

private theorem bernExpCode_assignL_b {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ)
    (L : PointedLocalField) (b : Fin p → L.carrier) (a : Fin n → L.carrier) (r : L.carrier)
    (y : Fin n → L.carrier) (t : Fin 0 → L.RV) (i : Fin p) :
    (bernExpCode G).A.assignL L (Fin.append (Fin.append b a) ![r]) Fin.elim0 y t
      (Sum.inl (Sum.inl (Fin.castAdd 1 (Fin.castAdd n i)))) =
      (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)).pack (b i) := by
  simp [VFCode.assignL, PointedLocalField.assign, mixedAssign]
  rfl

private theorem bernExpCode_assignL_a {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ)
    (L : PointedLocalField) (b : Fin p → L.carrier) (a : Fin n → L.carrier) (r : L.carrier)
    (y : Fin n → L.carrier) (t : Fin 0 → L.RV) (i : Fin n) :
    (bernExpCode G).A.assignL L (Fin.append (Fin.append b a) ![r]) Fin.elim0 y t
      (Sum.inl (Sum.inl (Fin.castAdd 1 (Fin.natAdd p i)))) =
      (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)).pack (a i) := by
  simp [VFCode.assignL, PointedLocalField.assign, mixedAssign]
  rfl

private theorem bernExpCode_assignL_r {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ)
    (L : PointedLocalField) (b : Fin p → L.carrier) (a : Fin n → L.carrier) (r : L.carrier)
    (y : Fin n → L.carrier) (t : Fin 0 → L.RV) :
    (bernExpCode G).A.assignL L (Fin.append (Fin.append b a) ![r]) Fin.elim0 y t
      (Sum.inl (Sum.inl (Fin.natAdd (p + n) 0))) =
      (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)).pack r := by
  simp [VFCode.assignL, PointedLocalField.assign, mixedAssign]
  rfl

private theorem bernExpCode_fibreL {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ)
    (L : PointedLocalField) (b : Fin p → L.carrier) (a : Fin n → L.carrier) (r : L.carrier)
    (hr : r ≠ 0) (t : Fin 0 → L.RV) :
    (bernExpCode G).A.fibreL L (Fin.append (Fin.append b a) ![r]) Fin.elim0 t =
      bernY L.carrier (specPoly G b) (ordZ L.carrier r) := by
  let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
  ext y
  change Holds L.pt (bernExpCode G).A.dom
    ((bernExpCode G).A.assignL L (Fin.append (Fin.append b a) ![r]) Fin.elim0 y t) ↔ _
  rw [holds_bernDom FL L.pt _ b r y
    (bernExpCode_assignL_b G L b a r y t)
    (bernExpCode_assignL_r G L b a r y t)
    (fun _ => rfl)]
  exact and_congr_right fun _ => forall_congr' fun i => local_bern_bound L r (y i) hr

private theorem bernExpCode_formL {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ)
    (L : PointedLocalField) (b : Fin p → L.carrier) (a : Fin n → L.carrier) (r : L.carrier)
    (y : Fin n → L.carrier) (t : Fin 0 → L.RV) (hne : MvPolynomial.eval y (specPoly G b) ≠ 0) :
    (bernExpCode G).A.formL L (Fin.append (Fin.append b a) ![r]) Fin.elim0 y t =
      ((ordZ L.carrier (MvPolynomial.eval y (specPoly G b)) : ℚ) : WithTop ℚ) := by
  let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
  let s := (bernExpCode G).A.assignL L (Fin.append (Fin.append b a) ![r]) Fin.elim0 y t
  let x := MvPolynomial.eval y (specPoly G b)
  obtain ⟨u₀, hu₀⟩ : ∃ u : RVLUnit L.carrier, rvL L.carrier x = some u :=
    ⟨_, RVCalc.rv_of_ne hne⟩
  let P := (bernExpCode G).A.form.pres (0 : Fin 1)
  have hg (u : RVLUnit L.carrier) : P.HoldsL L s u ↔ u = u₀ := by
    rw [PresCode.HoldsL, holds_bernForm FL L.pt s b y
      (bernExpCode_assignL_b G L b a r y t) (fun _ => rfl) G (L.rvPt u) (0 : Fin 1)]
    change (Sum.inr (some u) : L.K) = iRv (Sum.inl x) ↔ _
    rw [ACVFQE.Models.ConcreteValued.rvMap_eq]
    change (Sum.inr (some u) : L.K) = Sum.inr (rvL L.carrier x) ↔ _
    rw [hu₀, Sum.inr.injEq, Option.some.injEq]
  have hu : ∃! u, P.HoldsL L s u := ⟨u₀, (hg u₀).mpr rfl, fun u h => (hg u).mp h⟩
  change (∑ j : Fin 1, ((bernExpCode G).A.form.pres j).valueL L s) = _
  rw [Fin.sum_univ_one]
  change P.valueL L s = _
  rw [PresCode.valueL, dite_eq_left hu, (hg _).mp hu.choose_spec.1, vrvZ_rv hne hu₀]
  simp [P, bernExpCode, bernVFCode]

private theorem bernExpCode_qpow_formL {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ)
    (L : PointedLocalField) (b : Fin p → L.carrier) (a : Fin n → L.carrier) (r : L.carrier)
    (y : Fin n → L.carrier) (t : Fin 0 → L.RV) (hne : MvPolynomial.eval y (specPoly G b) ≠ 0) :
    qpowQ L.carrier ((bernExpCode G).A.formL L (Fin.append (Fin.append b a) ![r]) Fin.elim0 y t) =
      qpow L.carrier (ord L.carrier (MvPolynomial.eval y (specPoly G b))) := by
  rw [bernExpCode_formL G L b a r y t hne, ord_of_ne_zero hne, qpowQ_coe_int]

private theorem bernExpCode_holds_phaseL {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ)
    (L : PointedLocalField) (b : Fin p → L.carrier) (a : Fin n → L.carrier) (r : L.carrier)
    (y : Fin n → L.carrier) (t : Fin 0 → L.RV) (z : Fin 1 → L.carrier) :
    Holds L.pt (bernExpCode G).ξ
      (Sum.elim ((bernExpCode G).A.assignL L (Fin.append (Fin.append b a) ![r]) Fin.elim0 y t)
        (L.assign z Fin.elim0)) ↔ z 0 = dot L.carrier a y := by
  let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
  exact holds_bernPhase FL L.pt _ a y
    (bernExpCode_assignL_a G L b a r y t) (fun _ => rfl) G (L.assign z Fin.elim0) (z 0) rfl

private theorem bernExpCode_phaseL {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ)
    (L : PointedLocalField) (b : Fin p → L.carrier) (a : Fin n → L.carrier) (r : L.carrier)
    (y : Fin n → L.carrier) (t : Fin 0 → L.RV) :
    (bernExpCode G).phaseL L (Fin.append (Fin.append b a) ![r]) Fin.elim0 y t =
      dot L.carrier a y := by
  have huniq : ∃! z : Fin 1 → L.carrier,
      Holds L.pt (bernExpCode G).ξ
        (Sum.elim ((bernExpCode G).A.assignL L (Fin.append (Fin.append b a) ![r]) Fin.elim0 y t)
          (L.assign z Fin.elim0)) := by
    refine ⟨![dot L.carrier a y], (bernExpCode_holds_phaseL G L b a r y t _).mpr rfl, ?_⟩
    intro z hz
    funext i
    rw [Fin.eq_zero i]
    exact (bernExpCode_holds_phaseL G L b a r y t z).mp hz
  rw [ExpCode.phaseL, vfTupleL, dite_eq_left huniq]
  exact (bernExpCode_holds_phaseL G L b a r y t huniq.choose).mp huniq.choose_spec.1

private theorem bernExpCode_integrandL_eq {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ)
    (L : PointedLocalField) (ψ : AddChar L.carrier ℂ)
    (b : Fin p → L.carrier) (a : Fin n → L.carrier) (r : L.carrier)
    (y : Fin n → L.carrier) (t : Fin 0 → L.RV) (hne : MvPolynomial.eval y (specPoly G b) ≠ 0) :
    (bernExpCode G).integrandL L ψ (Fin.append (Fin.append b a) ![r]) Fin.elim0 t y =
      (polyAbs L.carrier (specPoly G b) y : ℂ) * ψ (dot L.carrier a y) := by
  unfold ExpCode.integrandL
  rw [bernExpCode_qpow_formL G L b a r y t hne, bernExpCode_phaseL G L b a r y t]
  rfl

private theorem bernExpCode_volL_lt_top {p n : ℕ} (G : MvPolynomial (Fin p ⊕ Fin n) ℤ)
    (L : PointedLocalField) (b : Fin p → L.carrier) (a : Fin n → L.carrier) (r : L.carrier)
    (hr : r ≠ 0) :
    (bernExpCode G).A.volL L (Fin.append (Fin.append b a) ![r]) Fin.elim0 < ⊤ := by
  let params := Fin.append (Fin.append b a) ![r]
  let γ := ordZ L.carrier r
  let Gb := specPoly G b
  unfold VFCode.volL
  change (∑' t : Fin 0 → L.RV,
    ∫⁻ x in (bernExpCode G).A.fibreL L params Fin.elim0 t,
      qpowQ L.carrier ((bernExpCode G).A.formL L params Fin.elim0 x t) ∂(haarPi L.carrier n)) < ⊤
  rw [tsum_eq_single (Fin.elim0 : Fin 0 → L.RV) (fun t ht => (ht (Subsingleton.elim _ _)).elim)]
  rw [bernExpCode_fibreL G L b a r hr Fin.elim0]
  rw [setLIntegral_congr_fun (measurableSet_bernY L.carrier Gb γ)
    fun y hy => bernExpCode_qpow_formL G L b a r y Fin.elim0 hy.1]
  let D : Set (Fin n → L.carrier) := Set.univ.pi (fun _ : Fin n => fracIdeal L.carrier (-γ))
  have hD_compact : IsCompact D :=
    isCompact_univ_pi fun _ => isCompact_fracIdeal_local L.carrier (-γ)
  obtain ⟨M, hM⟩ := (absLocallyBounded L.carrier Gb).1 D hD_compact
  have hsub : bernY L.carrier Gb γ ⊆ D := fun y hy i _ => hy.2 i
  have hle :
      (∫⁻ y in bernY L.carrier Gb γ,
          qpow L.carrier (ord L.carrier (MvPolynomial.eval y Gb)) ∂(haarPi L.carrier n)) ≤
        ∫⁻ _ in D, ENNReal.ofReal M ∂(haarPi L.carrier n) := by
    refine le_trans (setLIntegral_mono_ae' (measurableSet_bernY L.carrier Gb γ)
      (Filter.Eventually.of_forall fun y hy => ?_)) (lintegral_mono_set hsub)
    have hpoly : polyAbs L.carrier Gb y ≤ M := hM ⟨y, hsub hy, rfl⟩
    have hqeq : qpow L.carrier (ord L.carrier (MvPolynomial.eval y Gb)) =
        ENNReal.ofReal (polyAbs L.carrier Gb y) :=
      (ENNReal.ofReal_toReal (qpow_ord_ne_top L.carrier (MvPolynomial.eval y Gb))).symm
    rw [hqeq]
    exact ENNReal.ofReal_le_ofReal hpoly
  have hD_lt_top : haarPi L.carrier n D < ⊤ := by
    rw [haarPi_pi L.carrier]
    refine ENNReal.prod_lt_top fun _ _ => ?_
    rw [haar_fracIdeal L.carrier (-γ), ← ENNReal.rpow_intCast]
    have hq0 : (q L.carrier : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
    exact (ENNReal.rpow_ne_top_of_ne_zero hq0 (ENNReal.natCast_ne_top _)).lt_top
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD_lt_top

end BernLocal

/-- **The code of `𝐃_{a, vv(r)}`**: quantifier-free code realizing every datum satisfying
`IsBernD`, well defined in every local field `L ∈ 𝔏` (for `r ≠ 0`) with exponential integral equal
to `bernDL`. -/
theorem bernCode : BernCode := by
  intro p n G
  refine ⟨bernExpCode G, bernExpCode_A_isQF G, bernExpCode_ξ_isQF G, ?_, ?_⟩
  · -- Realization in any model `M ⊨ ACVF` over a base `T`
    intro M _ _ hc T ϖ _ _ b a r hr _ _ _ D hD
    let s : Fin (p + n + 1) ⊕ Fin 0 → M :=
      Sum.elim (Fin.append (Fin.append (vfTup b) (vfTup a)) ![r.val]) Fin.elim0
    have hsb (y : Fin n → VF M) (t : Fin (bernExpCode G).A.m → CanonicalRV.RVSort M) (i : Fin p) :
        Sum.elim s (Sum.elim (fun k => (y k).val) (fun j => (t j).val))
          (Sum.inl (Sum.inl (Fin.castAdd 1 (Fin.castAdd n i)))) =
          (ambientField (K := M)).pack (b i) := by
      simp [s, vfTup]
      rfl
    have hsa (y : Fin n → VF M) (t : Fin (bernExpCode G).A.m → CanonicalRV.RVSort M) (i : Fin n) :
        Sum.elim s (Sum.elim (fun k => (y k).val) (fun j => (t j).val))
          (Sum.inl (Sum.inl (Fin.castAdd 1 (Fin.natAdd p i)))) =
          (ambientField (K := M)).pack (a i) := by
      simp [s, vfTup]
      rfl
    have hsr (y : Fin n → VF M) (t : Fin (bernExpCode G).A.m → CanonicalRV.RVSort M) :
        Sum.elim s (Sum.elim (fun k => (y k).val) (fun j => (t j).val))
          (Sum.inl (Sum.inl (Fin.natAdd (p + n) 0))) =
          (ambientField (K := M)).pack r := by
      simp [s]
      rfl
    have hA : (bernExpCode G).A.RealizesIn hc T.toGammaGroundContext.base ϖ s D.obj.1 := by
      refine ⟨hD.1, ?_, ?_⟩
      · intro y t
        refine (hD.2.1 (y, fun j => t (Fin.cast hD.1 j))).trans ?_
        refine (and_congr_right fun _ =>
          forall_congr' fun i => (ambient_bern_bound r (y i) hr).symm).trans ?_
        exact (holds_bernDom (ambientField (K := M)) ϖ
          (Sum.elim s (Sum.elim (fun i => (y i).val) (fun j => (t j).val))) b r y
          (hsb y t) (hsr y t) (fun _ => rfl) G).symm
      · intro w
        have hGne : MvPolynomial.eval w.val.1 (specPoly G b) ≠ 0 := ((hD.2.1 w.val).mp w.property).1
        let rvG : CanonicalRV.RVSort M :=
          DiamondIntegral.Section2.rv M (MvPolynomial.eval w.val.1 (specPoly G b))
        let rvUnit : RV M :=
          ⟨rvG, fun h0 => hGne ((CanonicalRV.encodedRv_zero_iff _).mp (congrArg Subtype.val h0))⟩
        refine ⟨fun _ => gammaGroundFormValue D.obj.1.form w, fun j => ⟨rvUnit, ?_, ?_⟩, ?_⟩
        · intro t' _
          exact holds_bernForm (ambientField (K := M)) ϖ _ b w.val.1
            (hsb w.val.1 (fun k => w.val.2 (Fin.cast hD.1.symm k))) (fun _ => rfl) G t' j
        · change (gammaGroundFormValue D.obj.1.form w) ^ 1 = rvFiniteValue rvUnit
          rw [pow_one]
          apply Subtype.ext
          rw [hD.2.2.1 w, DiamondIntegral.Section2.rvFiniteValue_val]
          rfl
        · change _ = ∏ _ : Fin 1, gammaGroundFormValue D.obj.1.form w
          rw [Fin.prod_univ_one]
    refine ⟨hA, fun y t hy z => ?_⟩
    refine (Iff.of_eq (congrArg (· = z) (hD.2.2.2 ⟨_, hy⟩))).trans ?_
    exact eq_comm.trans (holds_bernPhase (ambientField (K := M)) ϖ
      (Sum.elim s (Sum.elim (fun i => (y i).val) (fun j => (t j).val))) a y
      (hsa y t) (fun _ => rfl) G (Sum.elim ![z.val] Fin.elim0) z rfl).symm
  · -- Local semantics in `L ∈ 𝔏`
    intro L b a r hr
    let params := Fin.append (Fin.append b a) ![r]
    let γ := ordZ L.carrier r
    let Gb := specPoly G b
    refine ⟨⟨bernExpCode_volL_lt_top G L b a r hr, ?_, ?_⟩, ?_⟩
    · intro t y _
      refine ⟨dot L.carrier a y, (bernExpCode_holds_phaseL G L b a r y t ![dot L.carrier a y]).mpr rfl,
        fun z hz => (bernExpCode_holds_phaseL G L b a r y t ![z]).mp hz⟩
    · intro t
      have hfib := bernExpCode_fibreL G L b a r hr t
      refine ⟨hfib ▸ measurableSet_bernY L.carrier Gb γ, fun ψ hψ => ?_⟩
      have _ : SecondCountableTopology L.carrier := secondCountableTopology_localField L.carrier
      have hfn :
          (fun x : (bernExpCode G).A.fibreL L params Fin.elim0 t =>
              (bernExpCode G).integrandL L ψ params Fin.elim0 t x.1) =
            (fun x : (bernExpCode G).A.fibreL L params Fin.elim0 t =>
              (polyAbs L.carrier Gb x.1 : ℂ) * ψ (dot L.carrier a x.1)) := by
        funext x
        have hx : x.1 ∈ bernY L.carrier Gb γ := hfib ▸ x.property
        exact bernExpCode_integrandL_eq G L ψ b a r x.1 t hx.1
      rw [hfn]
      have hcont_poly : Continuous (fun x : (bernExpCode G).A.fibreL L params Fin.elim0 t =>
          (polyAbs L.carrier Gb x.1 : ℂ)) := by
        rw [continuous_iff_continuousAt]
        intro x
        have hx : x.1 ∈ bernY L.carrier Gb γ := hfib ▸ x.property
        have h1 : ContinuousAt (absR L.carrier) (MvPolynomial.eval x.1 Gb) :=
          continuousAt_absR_of_ne_zero L.carrier hx.1
        have h2 : ContinuousAt (fun u : (bernExpCode G).A.fibreL L params Fin.elim0 t =>
            MvPolynomial.eval u.1 Gb) x :=
          (MvPolynomial.continuous_eval Gb).continuousAt.comp continuous_subtype_val.continuousAt
        have h12 : ContinuousAt (fun u : (bernExpCode G).A.fibreL L params Fin.elim0 t =>
            polyAbs L.carrier Gb u.1) x :=
          ContinuousAt.comp (g := absR L.carrier)
            (f := fun u : (bernExpCode G).A.fibreL L params Fin.elim0 t => MvPolynomial.eval u.1 Gb)
            h1 h2
        exact Complex.continuous_ofReal.continuousAt.comp h12
      have hcont_psi : Continuous (fun x : (bernExpCode G).A.fibreL L params Fin.elim0 t =>
          ψ (dot L.carrier a x.1)) := by
        have hdot : Continuous (fun u : Fin n → L.carrier => dot L.carrier a u) :=
          continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
        exact (continuous_of_psi L.carrier hψ).comp (hdot.comp continuous_subtype_val)
      exact (hcont_poly.mul hcont_psi).measurable
    · intro ψ _
      unfold ExpCode.expIntL bernDL
      change (∑' t : Fin 0 → L.RV,
        ∫ x in (bernExpCode G).A.fibreL L params Fin.elim0 t,
          (bernExpCode G).integrandL L ψ params Fin.elim0 t x ∂(haarPi L.carrier n)) = _
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → L.RV) (fun t ht => (ht (Subsingleton.elim _ _)).elim)]
      rw [bernExpCode_fibreL G L b a r hr Fin.elim0]
      exact setIntegral_congr_fun (measurableSet_bernY L.carrier Gb γ)
        fun y hy => bernExpCode_integrandL_eq G L ψ b a r y Fin.elim0 hy.1

end BernCode

/-! ## `def51ShiftCode`: the evident code of `𝐄[c]` -/

section Def51ShiftCode

private abbrev ShiftVars (p q k m : ℕ) := (Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin m)

private def shiftOld {p q k m : ℕ} :
    ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m)) → ShiftVars p q k m :=
  Sum.map (Sum.map Fin.castSucc id) id

private def shiftGraph {p q k : ℕ} (E : ExpCode p q k) :
    LRVpt.Formula (ShiftVars p q k E.A.m ⊕ (Fin 1 ⊕ Fin 0)) :=
  E.ξ.relabel (Sum.map shiftOld id)

private def shiftMax {p q k m : ℕ} :
    LRVpt.Formula (ShiftVars p q k m ⊕ (Fin 1 ⊕ Fin 0)) :=
  valLT vfOneT
    (PtTerm.vfSub
      (Term.var (Sum.inr (Sum.inl 0)))
      (Term.var (Sum.inl (Sum.inl (Sum.inl (Fin.last p))))))

/-- The evident code for `𝐄[c]` with extra VF parameter `c`: domain
`A(b, x, t) ∧ ∃ z (ξ(b, x, t, z) ∧ val(z - c) > 0)`, same RV coordinates and form as `A`. -/
private def shiftVFCode {p q k : ℕ} (E : ExpCode p q k) : VFCode (p + 1) q k where
  m := E.A.m
  dom := E.A.dom.relabel shiftOld ⊓ exT (shiftGraph E ⊓ shiftMax)
  form := E.A.form.relabel shiftOld

private theorem shiftOld_assign {K : Type} {p q k m : ℕ}
    (s : Fin p ⊕ Fin q → K) (c : K) (x : Fin k ⊕ Fin m → K) :
    Sum.elim (ExpCode.snocParam s c) x ∘ shiftOld = Sum.elim s x := by
  funext i
  rcases i with (i | i) | i
  · simp [shiftOld, ExpCode.snocParam, Function.comp_def]
  · rfl
  · rfl

private theorem local_snocParam {p q : ℕ} (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (c' : L.carrier) :
    L.assign (Fin.snoc b c') c = ExpCode.snocParam (L.assign b c) (Sum.inl c') := by
  funext i
  rcases i with i | i
  · refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [PointedLocalField.assign, mixedAssign, ExpCode.snocParam]
  · rfl

private theorem holds_shiftGraph {K : Type} [LRV.Structure K] (pt : K) {p q k : ℕ}
    (E : ExpCode p q k) (s : Fin p ⊕ Fin q → K) (c : K)
    (x : Fin k ⊕ Fin E.A.m → K) (w : Fin 1 ⊕ Fin 0 → K) :
    Holds pt (shiftGraph E) (Sum.elim (Sum.elim (ExpCode.snocParam s c) x) w) ↔
      Holds pt E.ξ (Sum.elim (Sum.elim s x) w) := by
  change (E.ξ.relabel (Sum.map shiftOld id)).Realize (M := Pointed K pt) _ ↔ _
  rw [Formula.realize_relabel]
  change Holds pt E.ξ (Sum.elim (Sum.elim (ExpCode.snocParam s c) x) w ∘ Sum.map shiftOld id) ↔ _
  rw [Sum.elim_comp_map, shiftOld_assign, Function.comp_id]

private theorem holds_shiftMax {K Γ M : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LRV.Structure M] {v : Valuation K Γ} (F : FieldInterpretation (M := M) v) (pt : M)
    {p q k m : ℕ} (s : Fin p ⊕ Fin q → M) (c z : K) (x : Fin k ⊕ Fin m → M)
    (w : Fin 1 ⊕ Fin 0 → M) (hw : w (Sum.inl 0) = F.pack z) :
    Holds pt (shiftMax (p := p) (q := q) (k := k) (m := m))
      (Sum.elim (Sum.elim (ExpCode.snocParam s (F.pack c)) x) w) ↔ v (z - c) < 1 := by
  have hz : (Term.var (Sum.inr (Sum.inl 0)) : LRVpt.Term _).realize (M := Pointed M pt)
      (Sum.elim (Sum.elim (ExpCode.snocParam s (F.pack c)) x) w) = F.pack z := hw
  have hc : (Term.var (Sum.inl (Sum.inl (Sum.inl (Fin.last p)))) : LRVpt.Term _).realize
      (M := Pointed M pt) (Sum.elim (Sum.elim (ExpCode.snocParam s (F.pack c)) x) w) =
      F.pack c := by
    simp [ExpCode.snocParam]
  exact (holds_valLT F pt _ (realize_vfOneT F pt _)
    (realize_vfSubT F pt _ hz hc)).trans (by rw [map_one])

private theorem phaseL_of_unique {p q k : ℕ} (E : ExpCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (x : Fin k → L.carrier) (t : Fin E.A.m → L.RV) (z : L.carrier)
    (hz : Holds L.pt E.ξ (Sum.elim (E.A.assignL L b c x t) (L.assign ![z] Fin.elim0)))
    (hu : ∀ w : L.carrier,
      Holds L.pt E.ξ (Sum.elim (E.A.assignL L b c x t) (L.assign ![w] Fin.elim0)) → w = z) :
    E.phaseL L b c x t = z := by
  have he (w : Fin 1 → L.carrier) : ![w 0] = w :=
    funext fun i => by rw [Fin.eq_zero i]; rfl
  have h : ∃! w : Fin 1 → L.carrier,
      Holds L.pt E.ξ (Sum.elim (E.A.assignL L b c x t) (L.assign w Fin.elim0)) :=
    ⟨![z], hz, fun w hw => by
      have hw' := hu (w 0) (by rwa [he])
      rw [← he w, hw']⟩
  rw [ExpCode.phaseL, vfTupleL, dite_eq_left h]
  exact hu _ (by rw [he]; exact h.choose_spec.1)

/-- **Definition 5.1, for data given by formulas**: the evident code with extra parameter `c`
realizes `𝐄[c]` over every base containing `ϖ, b, c`, and matches `shiftFibreL` and `A.formL` in
every local field `L ∈ 𝔏` wherever `ξ` is functional. -/
theorem def51ShiftCode : Def51ShiftCode := by
  intro p q k B E _
  refine ⟨shiftVFCode E, rfl, ?_, ?_⟩
  · -- Realization in any model `M ⊨ ACVF` over a base `T`
    intro M _ _ hc T ϖ _ _ s _ _ _ c _ D hD W hW
    obtain ⟨hA, hphase⟩ := hD
    obtain ⟨X, hX, hXeq, rfl⟩ := hW
    refine ⟨hA.arity, ?_, ?_⟩
    · intro x t
      change (x, fun j => t (Fin.cast hA.arity j)) ∈ X.carrier ↔
        (E.A.dom.relabel shiftOld ⊓ exT (shiftGraph E ⊓ shiftMax)).Realize
          (M := Pointed M ϖ)
          (Sum.elim (ExpCode.snocParam s c.val) (Sum.elim (fun i => (x i).val) (fun j => (t j).val)))
      rw [hXeq, Formula.realize_inf]
      change (∃ hx : (x, fun j => t (Fin.cast hA.arity j)) ∈ D.obj.1.domain.carrier,
          InMax (D.ξ ⟨_, hx⟩ - c)) ↔
        Holds ϖ (E.A.dom.relabel shiftOld) _ ∧ Holds ϖ (exT (shiftGraph E ⊓ shiftMax)) _
      have hdom : Holds ϖ (E.A.dom.relabel shiftOld)
          (Sum.elim (ExpCode.snocParam s c.val)
            (Sum.elim (fun i => (x i).val) (fun j => (t j).val))) ↔
          (x, fun j => t (Fin.cast hA.arity j)) ∈ D.obj.1.domain.carrier := by
        change (E.A.dom.relabel shiftOld).Realize (M := Pointed M ϖ) _ ↔ _
        rw [Formula.realize_relabel]
        change Holds ϖ E.A.dom (Sum.elim (ExpCode.snocParam s c.val)
          (Sum.elim (fun i => (x i).val) (fun j => (t j).val)) ∘ shiftOld) ↔ _
        rw [shiftOld_assign]
        exact (hA.dom x t).symm
      rw [hdom, holds_exT]
      constructor
      · rintro ⟨hx, hmax⟩
        refine ⟨hx, Sum.elim ![(D.ξ ⟨_, hx⟩).val] Fin.elim0,
          ⟨fun i => by rw [Fin.eq_zero i]; exact (D.ξ ⟨_, hx⟩).property, fun j => j.elim0⟩, ?_⟩
        refine Formula.realize_inf.mpr ⟨?_, ?_⟩
        · exact (holds_shiftGraph ϖ E s c.val _ _).mpr ((hphase x t hx (D.ξ ⟨_, hx⟩)).mp rfl)
        · exact (holds_shiftMax (ambientField (K := M)) ϖ s c (D.ξ ⟨_, hx⟩) _ _ rfl).mpr
            ((ambient_lt_one_iff_inMax _).mpr hmax)
      · rintro ⟨hx, w, hw, hbody⟩
        obtain ⟨hξ, hmax⟩ := Formula.realize_inf.mp hbody
        let z : VF M := ⟨w (Sum.inl 0), hw.1 0⟩
        have hw_eq : Sum.elim ![z.val] Fin.elim0 = w := by
          funext i
          rcases i with i | i
          · rw [Fin.eq_zero i]; rfl
          · exact i.elim0
        have hξ' : Holds ϖ E.ξ (Sum.elim (Sum.elim s
            (Sum.elim (fun i => (x i).val) (fun j => (t j).val))) (Sum.elim ![z.val] Fin.elim0)) := by
          rw [hw_eq]
          exact (holds_shiftGraph ϖ E s c.val _ w).mp hξ
        have hDz : D.ξ ⟨_, hx⟩ = z := (hphase x t hx z).mpr hξ'
        refine ⟨hx, ?_⟩
        rw [hDz]
        exact (ambient_lt_one_iff_inMax (z - c)).mp
          ((holds_shiftMax (ambientField (K := M)) ϖ s c z _ w rfl).mp hmax)
    · intro w
      obtain ⟨γ, hγ, hω⟩ := hA.form ⟨w.val, hX w.property⟩
      refine ⟨γ, fun j => ?_, hω⟩
      obtain ⟨u, hu, he⟩ := hγ j
      refine ⟨u, fun t' ht' => ?_, he⟩
      change ((E.A.form.pres j).graph.relabel (Sum.map shiftOld id)).Realize
        (M := Pointed M ϖ) _ ↔ _
      rw [Formula.realize_relabel]
      change Holds ϖ (E.A.form.pres j).graph
        (Sum.elim (Sum.elim (ExpCode.snocParam s c.val)
          (Sum.elim (fun i => (w.val.1 i).val)
            (fun j => (w.val.2 (Fin.cast hA.arity.symm j)).val)))
          (fun _ => t') ∘ Sum.map shiftOld id) ↔ _
      rw [Sum.elim_comp_map, shiftOld_assign, Function.comp_id]
      exact hu t' ht'
  · -- Local semantics in `L ∈ 𝔏`
    intro L b c c' t huniq
    have ha := local_snocParam L b c c'
    have hassign (x : Fin k → L.carrier) :
        Sum.elim (L.assign (Fin.snoc b c') c) (L.assign x t) ∘ shiftOld = E.A.assignL L b c x t := by
      rw [ha, shiftOld_assign]
      rfl
    constructor
    · ext x
      let a := Sum.elim (L.assign (Fin.snoc b c') c) (L.assign x t)
      change (E.A.dom.relabel shiftOld ⊓ exT (shiftGraph E ⊓ shiftMax)).Realize
          (M := Pointed L.K L.pt) a ↔
        x ∈ E.A.fibreL L b c t ∧ E.phaseL L b c x t - c' ∈ maxIdeal L.carrier
      rw [Formula.realize_inf]
      have hdom : Holds L.pt (E.A.dom.relabel shiftOld) a ↔ x ∈ E.A.fibreL L b c t := by
        change (E.A.dom.relabel shiftOld).Realize (M := Pointed L.K L.pt) a ↔ _
        rw [Formula.realize_relabel]
        change Holds L.pt E.A.dom (a ∘ shiftOld) ↔ _
        rw [hassign x]
        rfl
      change (Holds L.pt (E.A.dom.relabel shiftOld) a ∧
          Holds L.pt (exT (shiftGraph E ⊓ shiftMax)) a) ↔ _
      rw [hdom]
      refine and_congr_right fun hx => ?_
      obtain ⟨z₀, hz₀, hz₀_uniq⟩ := huniq x hx
      rw [phaseL_of_unique E L b c x t z₀ hz₀ hz₀_uniq]
      rw [PointedLocalField.holds_exT L]
      let FL := ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)
      have ha_eq : a = Sum.elim (ExpCode.snocParam (L.assign b c) (FL.pack c')) (L.assign x t) := by
        change Sum.elim (L.assign (Fin.snoc b c') c) (L.assign x t) =
          Sum.elim (ExpCode.snocParam (L.assign b c) (Sum.inl c')) (L.assign x t)
        rw [ha]
      constructor
      · rintro ⟨z, u, hbody⟩
        obtain ⟨hξ, hmax⟩ := Formula.realize_inf.mp hbody
        have hu : u = Fin.elim0 := Subsingleton.elim _ _
        have hz_eq : ![z 0] = z := funext fun i => by rw [Fin.eq_zero i]; rfl
        have hξ' : Holds L.pt E.ξ (Sum.elim (E.A.assignL L b c x t) (L.assign ![z 0] Fin.elim0)) := by
          rw [hz_eq, ← hu]
          exact (holds_shiftGraph L.pt E (L.assign b c) (FL.pack c') (L.assign x t)
            (L.assign z u)).mp (ha_eq ▸ hξ)
        have hzz₀ : z 0 = z₀ := hz₀_uniq (z 0) hξ'
        have hmax' : vL L.carrier (z 0 - c') < 1 :=
          (holds_shiftMax FL L.pt (L.assign b c) c' (z 0) (L.assign x t) (L.assign z u) rfl).mp
            (ha_eq ▸ hmax)
        rw [hzz₀] at hmax'
        exact hmax'
      · intro hmax
        refine ⟨![z₀], Fin.elim0, Formula.realize_inf.mpr ⟨?_, ?_⟩⟩
        · change Holds L.pt (shiftGraph E) (Sum.elim a (L.assign ![z₀] Fin.elim0))
          rw [ha_eq, holds_shiftGraph]
          exact hz₀
        · change Holds L.pt shiftMax (Sum.elim a (L.assign ![z₀] Fin.elim0))
          rw [ha_eq]
          exact (holds_shiftMax FL L.pt (L.assign b c) c' z₀ (L.assign x t)
            (L.assign ![z₀] Fin.elim0) rfl).mpr hmax
    · intro x
      change (E.A.form.relabel shiftOld).valueL L
          (Sum.elim (L.assign (Fin.snoc b c') c) (L.assign x t)) =
        E.A.form.valueL L (E.A.assignL L b c x t)
      rw [formCode_valueL_relabel, hassign x]

end Def51ShiftCode

end SpecializingHK.PaperII.Section5
