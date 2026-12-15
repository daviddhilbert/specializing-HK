import SpecializingHK.PaperIII.Section3.FamilyKRC

/-!
# Paper III, Corollary 3.4 for definable families: closure, integrals and the Jacobian

Complements to `FamilyKRC`, for definable families of representatives over a quantifier-free set `C` of parameters
(`KRCFamily`, `RepresentsAt`):

* `KRCFamily.exists_add_mul`: sums and products of definable families of functions are definable families, so the laws
  of `corollary_3_4_1_family_ring` apply to any two families;
* `corollary_3_4_2_family_prPerm`: `pr_E(f_c)` (Fourier-ACVF's `Fun.prPerm`, for any set `E` of coordinates through a
  permutation) specializes to `a ↦ ∫ f_{c,L}`, uniformly in `c`;
* `corollary_3_4_2_family_integral`: for `f_c ∈ fn(A_c, KRC)`, `sp(∫_{A_c} f_c) = ∫_{A_c(L)} f_{c,L} dx`, uniformly in `c`;
  an element of `KRC` over `𝕊_ϖ⟨c⟩` is given by a family of representatives of a function on `VF⁰` with that integral;
* `corollary_3_4_3_family_jac`: `sp([v(det M(c))]_0) = |det M_L(c)|_L`, uniformly in `c`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped Matrix
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (absR)

open private sum_finSumEquiv_dep KRCFamily.add KRCFamily.mul adjoinPt_settingAt_le
  signedRep_value KRCFamily.RepresentsAt.add KRCFamily.RepresentsAt.mul castVFCode_realizesIn
  from SpecializingHK.PaperIII.Section3.FamilyKRC

/-! ### Auxiliary constructions for permutations, casts, and the Jacobian -/

section Aux

private def permSubstP (p : ℕ) : Fin p → LRVpt.Term (Fin p ⊕ Fin 0) :=
  fun i => Term.var (Sum.inl i)

private def permSubstV {p N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Fin N → LRVpt.Term ((Fin p ⊕ Fin 0) ⊕ (Fin N ⊕ Fin 0)) :=
  fun i => Term.var (Sum.inr (Sum.inl (σ.symm i)))

private def KRCFamily.permute {p N : ℕ} (σ : Equiv.Perm (Fin N)) (H : KRCFamily p N) :
    KRCFamily p N where
  r := H.r
  k := H.k
  ε := H.ε
  hε := H.hε
  code := fun i =>
    SchwartzFamiliesAux.substTransportCode (H.code i) (permSubstP p) (permSubstV σ)
  qf := fun i => SchwartzFamiliesAux.substTransportCode_isQF (H.qf i) _ _

private theorem KRCFamily.permute_loc {p N : ℕ} (σ : Equiv.Perm (Fin N)) (H : KRCFamily p N)
    (L : PointedLocalField) (c : Fin p → L.carrier) (u : Fin N → L.carrier) :
    (H.permute σ).loc L c u = H.loc L c (u ∘ σ.symm) := by
  unfold KRCFamily.loc KRCFamily.permute
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  congr 1
  exact SchwartzFamiliesAux.paramFibreCode_substTransportCode_volL (H.code i)
    (permSubstP p) (permSubstV σ) L c c u (u ∘ σ.symm)
    (fun _ => rfl) (fun _ => rfl)

private def KRCFamily.castDim {p n n' : ℕ} (h : n = n') (H : KRCFamily p n) : KRCFamily p n' :=
  h ▸ H

private theorem KRCFamily.castDim_loc {p n n' : ℕ} (h : n = n') (H : KRCFamily p n)
    (L : PointedLocalField) (c : Fin p → L.carrier) (a : Fin n' → L.carrier) :
    (H.castDim h).loc L c a = H.loc L c (a ∘ finCongr h) := by
  subst h
  rfl

private theorem iInf_isQF' {α β : Type} [Finite β] (f : β → LRVpt.Formula α)
    (hf : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  have fold (l : List β) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons a l ih => exact (hf a).inf ih
  unfold Formula.iInf BoundedFormula.iInf
  exact fold _

private def vfZeroTerm {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfZero) Fin.elim0
private def vfOneTerm {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfOne) Fin.elim0
private def vfAddTerm {α : Type} (s t : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfAdd) ![s, t]
private def vfNegTerm {α : Type} (s : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfNeg) ![s]
private def vfMulTerm {α : Type} (s t : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfMul) ![s, t]

private def vfSumTerm {α : Type} : {m : ℕ} → (Fin m → LRVpt.Term α) → LRVpt.Term α
  | 0, _ => vfZeroTerm
  | m + 1, t => vfAddTerm (t 0) (vfSumTerm (fun j : Fin m => t j.succ))

private def vfProdTerm {α : Type} : {m : ℕ} → (Fin m → LRVpt.Term α) → LRVpt.Term α
  | 0, _ => vfOneTerm
  | m + 1, t => vfMulTerm (t 0) (vfProdTerm (fun j : Fin m => t j.succ))

private def vfSignedTerm {α : Type} (u : ℤˣ) (s : LRVpt.Term α) : LRVpt.Term α :=
  if u = 1 then s else vfNegTerm s

private def vfDetTerm {α : Type} {n : ℕ} (t : Fin n → Fin n → LRVpt.Term α) : LRVpt.Term α :=
  let e := (Fintype.equivFin (Equiv.Perm (Fin n))).symm
  vfSumTerm fun k => vfSignedTerm (Equiv.Perm.sign (e k)) (vfProdTerm fun i => t (e k i) i)

section FieldDet

open ACVFQE.Models.HenselianTheory (FieldInterpretation)

variable {K Γ U α : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure U]
  {v : Valuation K Γ} (F : FieldInterpretation (M := U) v) (pt : U) (a : α → U)

private lemma realize_vfZeroTerm :
    (vfZeroTerm : LRVpt.Term α).realize (M := Pointed U pt) a = F.pack 0 := by
  change Structure.funMap (L := LRV) (M := U) Fn.vfZero _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := U) Fn.vfZero)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → U))).trans F.zero.symm

private lemma realize_vfOneTerm :
    (vfOneTerm : LRVpt.Term α).realize (M := Pointed U pt) a = F.pack 1 := by
  change Structure.funMap (L := LRV) (M := U) Fn.vfOne _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := U) Fn.vfOne)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → U))).trans F.one.symm

private lemma realize_vfAddTerm {s t : LRVpt.Term α} {x y : K}
    (hs : s.realize (M := Pointed U pt) a = F.pack x)
    (ht : t.realize (M := Pointed U pt) a = F.pack y) :
    (vfAddTerm s t).realize (M := Pointed U pt) a = F.pack (x + y) := by
  refine (Term.realize_functions_apply₂ (M := Pointed U pt) (f := Sum.inl Fn.vfAdd)
    (t₁ := s) (t₂ := t) (v := a)).trans ?_
  change iVFAdd _ _ = _
  rw [hs, ht, F.add]

private lemma realize_vfNegTerm {s : LRVpt.Term α} {x : K}
    (hs : s.realize (M := Pointed U pt) a = F.pack x) :
    (vfNegTerm s).realize (M := Pointed U pt) a = F.pack (-x) := by
  refine (Term.realize_functions_apply₁ (M := Pointed U pt) (f := Sum.inl Fn.vfNeg)
    (t := s) (v := a)).trans ?_
  change iVFNeg _ = _
  rw [hs, F.neg]

private lemma realize_vfMulTerm {s t : LRVpt.Term α} {x y : K}
    (hs : s.realize (M := Pointed U pt) a = F.pack x)
    (ht : t.realize (M := Pointed U pt) a = F.pack y) :
    (vfMulTerm s t).realize (M := Pointed U pt) a = F.pack (x * y) := by
  refine (Term.realize_functions_apply₂ (M := Pointed U pt) (f := Sum.inl Fn.vfMul)
    (t₁ := s) (t₂ := t) (v := a)).trans ?_
  change iVFMul _ _ = _
  rw [hs, ht, F.mul]

private lemma realize_vfSumTerm {m : ℕ} (t : Fin m → LRVpt.Term α) (x : Fin m → K)
    (h : ∀ j, (t j).realize (M := Pointed U pt) a = F.pack (x j)) :
    (vfSumTerm t).realize (M := Pointed U pt) a = F.pack (∑ j, x j) := by
  induction m with
  | zero => rw [vfSumTerm, Fin.sum_univ_zero, realize_vfZeroTerm F]
  | succ m ih =>
    rw [vfSumTerm, Fin.sum_univ_succ]
    exact realize_vfAddTerm F pt a (h 0) (ih (fun j => t j.succ) (fun j => x j.succ)
      (fun j => h j.succ))

private lemma realize_vfProdTerm {m : ℕ} (t : Fin m → LRVpt.Term α) (x : Fin m → K)
    (h : ∀ j, (t j).realize (M := Pointed U pt) a = F.pack (x j)) :
    (vfProdTerm t).realize (M := Pointed U pt) a = F.pack (∏ j, x j) := by
  induction m with
  | zero => rw [vfProdTerm, Fin.prod_univ_zero, realize_vfOneTerm F]
  | succ m ih =>
    rw [vfProdTerm, Fin.prod_univ_succ]
    exact realize_vfMulTerm F pt a (h 0) (ih (fun j => t j.succ) (fun j => x j.succ)
      (fun j => h j.succ))

private lemma realize_vfSignedTerm (u : ℤˣ) {s : LRVpt.Term α} {x : K}
    (hs : s.realize (M := Pointed U pt) a = F.pack x) :
    (vfSignedTerm u s).realize (M := Pointed U pt) a = F.pack (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [vfSignedTerm, hs]
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [vfSignedTerm, hne, ite_false, Units.neg_smul, one_smul]
    exact realize_vfNegTerm F pt a hs

private lemma realize_vfDetTerm {n : ℕ} (t : Fin n → Fin n → LRVpt.Term α)
    (A : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, (t i j).realize (M := Pointed U pt) a = F.pack (A i j)) :
    (vfDetTerm t).realize (M := Pointed U pt) a = F.pack A.det := by
  let e := (Fintype.equivFin (Equiv.Perm (Fin n))).symm
  unfold vfDetTerm
  have h1 := realize_vfSumTerm F pt a
    (fun k => vfSignedTerm (Equiv.Perm.sign (e k)) (vfProdTerm fun i => t (e k i) i))
    (fun k => Equiv.Perm.sign (e k) • ∏ i : Fin n, A (e k i) i)
    (fun k => realize_vfSignedTerm F pt a (Equiv.Perm.sign (e k))
      (realize_vfProdTerm F pt a (fun i => t (e k i) i) (fun i => A (e k i) i) (fun i => h _ _)))
  refine h1.trans (congrArg F.pack ?_)
  rw [Matrix.det_apply]
  exact e.sum_comp (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i)

end FieldDet

private abbrev jacParamDim (p n : ℕ) : ℕ := p + (n * n + 1)

private def jIdxC {p n : ℕ} : Fin p → Fin (jacParamDim p n) :=
  Fin.castAdd (n * n + 1)

private def jIdxA {p n : ℕ} (i j : Fin n) : Fin (jacParamDim p n) :=
  Fin.natAdd p (Fin.castAdd 1 (finProdFinEquiv (i, j)))

private def jIdxD {p n : ℕ} : Fin (jacParamDim p n) :=
  Fin.natAdd p (Fin.natAdd (n * n) 0)

private def packJac {K : Type} {p n : ℕ}
    (c : Fin p → K) (A : Matrix (Fin n) (Fin n) K) (d : K) : Fin (jacParamDim p n) → K :=
  Fin.append c (Fin.append (fun k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) ![d])

private theorem packJac_idxC {K : Type} {p n : ℕ}
    (c : Fin p → K) (A : Matrix (Fin n) (Fin n) K) (d : K) :
    packJac c A d ∘ jIdxC = c := by
  funext i; simp [packJac, jIdxC]

private theorem packJac_idxA {K : Type} {p n : ℕ}
    (c : Fin p → K) (A : Matrix (Fin n) (Fin n) K) (d : K) (i j : Fin n) :
    packJac c A d (jIdxA i j) = A i j := by
  simp only [packJac, jIdxA, Fin.append_right, Fin.append_left, Equiv.symm_apply_apply]

private theorem packJac_idxD {K : Type} {p n : ℕ}
    (c : Fin p → K) (A : Matrix (Fin n) (Fin n) K) (d : K) :
    packJac c A d jIdxD = d := by
  simp only [packJac, jIdxD, Fin.append_right, Matrix.cons_val_zero]

private def jacGuard {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)) :
    LRVpt.Formula (Fin (jacParamDim p n) ⊕ Fin 0) :=
  γ.relabel (Sum.map jIdxC id) ⊓
    (Formula.iInf fun ij : Fin n × Fin n =>
      (μ ij.1 ij.2).relabel (Sum.map (Fin.snoc jIdxC (jIdxA ij.1 ij.2)) id)) ⊓
    (Term.var (Sum.inl jIdxD)).equal
      (vfDetTerm fun i j => Term.var (Sum.inl (jIdxA i j)))

private theorem jacGuard_isQF {p n : ℕ} {γ : LRVpt.Formula (Fin p ⊕ Fin 0)} (hγ : γ.IsQF)
    {μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)} (hμ : ∀ i j, (μ i j).IsQF) :
    (jacGuard γ μ).IsQF := by
  unfold jacGuard
  exact ((isQF_relabel hγ _).inf
    (iInf_isQF' _ fun ij : Fin n × Fin n => isQF_relabel (hμ ij.1 ij.2) _)).inf
    (BoundedFormula.IsAtomic.equal _ _).isQF

private theorem comp_snoc' {α β : Type} {p : ℕ} (f : α → β) (g : Fin p → α) (a : α) :
    f ∘ Fin.snoc g a = Fin.snoc (f ∘ g) (f a) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j; simp

private theorem holds_jacGuard_field {K Γ U : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LRV.Structure U] {v : Valuation K Γ}
    (F : ACVFQE.Models.HenselianTheory.FieldInterpretation (M := U) v) (pt : U)
    {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (b : Fin (jacParamDim p n) → K) :
    Holds pt (jacGuard γ μ) (Sum.elim (F.pack ∘ b) Fin.elim0) ↔
      Holds pt γ (Sum.elim (F.pack ∘ (b ∘ jIdxC)) Fin.elim0) ∧
      (∀ i j, Holds pt (μ i j) (Sum.elim (F.pack ∘ Fin.snoc (b ∘ jIdxC) (b (jIdxA i j))) Fin.elim0)) ∧
      b jIdxD = (Matrix.of fun i j => b (jIdxA i j)).det := by
  let s : Fin (jacParamDim p n) ⊕ Fin 0 → U := Sum.elim (F.pack ∘ b) Fin.elim0
  have hcomp {m : ℕ} (g : Fin m → Fin (jacParamDim p n)) :
      s ∘ Sum.map g id = Sum.elim (F.pack ∘ (b ∘ g)) Fin.elim0 := by
    funext u; rcases u with u | u
    · rfl
    · exact u.elim0
  change (jacGuard γ μ).Realize (M := Pointed U pt) s ↔ _
  unfold jacGuard
  simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel, hcomp,
    comp_snoc', Prod.forall]
  have hdetEq :
      ((Term.var (Sum.inl jIdxD)).equal
        (vfDetTerm fun i j => Term.var (Sum.inl (jIdxA i j)))).Realize (M := Pointed U pt) s ↔
      b jIdxD = (Matrix.of fun i j => b (jIdxA i j)).det := by
    rw [Formula.realize_equal, Term.realize_var]
    have hr := realize_vfDetTerm F pt s
      (fun i j => Term.var (Sum.inl (jIdxA i j)))
      (Matrix.of fun i j => b (jIdxA i j))
      (fun _ _ => rfl)
    rw [hr]
    exact F.injective.eq_iff
  rw [hdetEq]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

private theorem holds_jacGuard_ambient {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (ϖ : M)
    {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (b : Fin (jacParamDim p n) → VF M) :
    Holds ϖ (jacGuard γ μ) (vfAssign b) ↔
      Holds ϖ γ (vfAssign (b ∘ jIdxC)) ∧
      (∀ i j, Holds ϖ (μ i j) (vfAssign (Fin.snoc (b ∘ jIdxC) (b (jIdxA i j))))) ∧
      b jIdxD = (Matrix.of fun i j => b (jIdxA i j)).det :=
  holds_jacGuard_field (ambientField (K := M)) ϖ γ μ b

private theorem holds_jacGuard_local (L : PointedLocalField)
    {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (b : Fin (jacParamDim p n) → L.carrier) :
    L.HoldsAt (jacGuard γ μ) b Fin.elim0 ↔
      L.HoldsAt γ (b ∘ jIdxC) Fin.elim0 ∧
      (∀ i j, L.HoldsAt (μ i j) (Fin.snoc (b ∘ jIdxC) (b (jIdxA i j))) Fin.elim0) ∧
      b jIdxD = (Matrix.of fun i j => b (jIdxA i j)).det := by
  have hass {m : ℕ} (v : Fin m → L.carrier) :
      L.assign v Fin.elim0 =
        Sum.elim ((ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)).pack ∘ v) Fin.elim0 := by
    funext u; rcases u with u | u
    · rfl
    · exact u.elim0
  simpa only [PointedLocalField.HoldsAt, hass] using
    holds_jacGuard_field (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)) L.pt γ μ b

private def paramCodeJac (p n : ℕ) : VFCode (jacParamDim p n) 0 0 where
  m := 0
  dom := ⊤
  form := ⟨1, fun _ => ⟨1, Nat.one_pos,
    (Term.var (Sum.inr 0)).equal
      (PtTerm.rv (Term.var (Sum.inl (Sum.inl (Sum.inl jIdxD)))))⟩⟩

private theorem paramCodeJac_isQF (p n : ℕ) : (paramCodeJac p n).IsQF :=
  ⟨BoundedFormula.IsQF.top, fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF⟩

private theorem paramCodeJac_volL {p n : ℕ} (L : PointedLocalField)
    (b : Fin (jacParamDim p n) → L.carrier) (hd : b jIdxD ≠ 0) :
    (paramCodeJac p n).volL L b Fin.elim0 = qpow L.carrier (ord L.carrier (b jIdxD)) := by
  let u : RVLUnit L.carrier := QuotientGroup.mk' (_root_.RVCalc.principalUnits (vL L.carrier))
    (Units.mk0 (b jIdxD) hd)
  have hu : rvL L.carrier (b jIdxD) = some u := _root_.RVCalc.rv_of_ne hd
  have hv : vrvZ L.carrier u = ordZ L.carrier (b jIdxD) := vrvZ_rv hd hu
  let : Unique (Fin (paramCodeJac p n).m → L.RV) := inferInstanceAs (Unique (Fin 0 → L.RV))
  rw [VFCode.volL, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  have hfib : (paramCodeJac p n).fibreL L b Fin.elim0 Fin.elim0 = Set.univ := by
    ext x
    simp only [VFCode.fibreL, paramCodeJac, Holds, Formula.realize_top, Set.mem_univ, Set.mem_ofPred_eq]
  have hform (x : Fin 0 → L.carrier) :
      (paramCodeJac p n).formL L b Fin.elim0 x Fin.elim0 =
        ((ordZ L.carrier (b jIdxD) : ℚ) : WithTop ℚ) := by
    let z := (paramCodeJac p n).assignL L b Fin.elim0 x Fin.elim0
    let P := (paramCodeJac p n).form.pres (show Fin (paramCodeJac p n).form.r from (0 : Fin 1))
    have hg (r : RVLUnit L.carrier) : P.HoldsL L z r ↔ r = u := by
      change Holds L.pt ((Term.var (Sum.inr (0 : Fin 1))).equal
        (PtTerm.rv (Term.var (Sum.inl (Sum.inl (Sum.inl jIdxD)))))) _ ↔ r = u
      rw [Holds, Formula.realize_equal, Term.realize_var]
      have hrv : ((PtTerm.rv (Term.var (Sum.inl (Sum.inl (Sum.inl jIdxD))))).realize
          (M := Pointed L.K L.pt) (Sum.elim z (fun _ : Fin 1 => L.rvPt r)) : L.K) =
          iRv (Sum.inl (b jIdxD)) :=
        Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed L.K L.pt) (f := Sum.inl Fn.rvMap)
          (t := Term.var (Sum.inl (Sum.inl (Sum.inl jIdxD))))
          (v := Sum.elim z (fun _ : Fin 1 => L.rvPt r))
      rw [hrv, ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) (b jIdxD)]
      change (Sum.inr (some r) : L.K) = Sum.inr (rvL L.carrier (b jIdxD)) ↔ r = u
      rw [hu, Sum.inr.injEq, Option.some.injEq]
    have hx : ∃! r, P.HoldsL L z r := ⟨u, (hg _).mpr rfl, fun r hr => (hg r).mp hr⟩
    change (∑ i : Fin 1, ((paramCodeJac p n).form.pres
      (show Fin (paramCodeJac p n).form.r from i)).valueL L z) = _
    rw [Fin.sum_univ_one]
    change P.valueL L z = _
    rw [PresCode.valueL, dite_eq_left hx, (hg _).mp hx.choose_spec.1, hv]
    change (((ordZ L.carrier (b jIdxD) : ℚ) / 1 : ℚ) : WithTop ℚ) = _
    rw [div_one]
  change (∫⁻ x in (paramCodeJac p n).fibreL L b Fin.elim0 Fin.elim0,
    qpowQ L.carrier ((paramCodeJac p n).formL L b Fin.elim0 x Fin.elim0) ∂haarPi L.carrier 0) = _
  rw [hfib, Measure.restrict_univ]
  simp only [hform, qpowQ_coe_int, lintegral_const, haarPi_univ_zero, mul_one,
    ord_of_ne_zero hd]

end Aux

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

omit [CharZero (VF M)] in
private theorem KRCFamily.RepresentsAt.pint {p n m : ℕ} {H : KRCFamily p (n + m)}
    {c : Fin p → VF M} {T : Setting M} {f : T.Fun (n + m)}
    (hH : H.RepresentsAt hc ϖ c T f) :
    H.pint.RepresentsAt hc ϖ c T (Setting.Fun.pint T f) := by
  obtain ⟨X, hXrep, hXreal⟩ := hH
  refine ⟨fun i => Nat.add_assoc n m (H.k i) ▸ X i, ?_, ?_⟩
  · change Quotient.mk _ (signedRep (fun i => m + H.k i) H.ε (fun i => Nat.add_assoc n m (H.k i) ▸ X i)) =
      Setting.Fun.pint T f
    have hperm : (fun i : Fin H.r => Nat.add_assoc n m (H.k i) ▸ X i) =
        fun i => Bounded.permObj (finCongr (Nat.add_assoc n m (H.k i))) (X i) := by
      funext i
      exact (Bounded.permObj_finCongr (Nat.add_assoc n m (H.k i)) (X i)).symm
    rw [hperm, ← pint_signedRep, ← hXrep]; rfl
  · intro i C hC
    exact castVFCode_realizesIn hc ϖ (Nat.add_assoc n m (H.k i))
      (X i) (H.code i) c C hC (hXreal i C hC)

omit [CharZero (VF M)] in
private theorem KRCFamily.RepresentsAt.permute {p N : ℕ} {H : KRCFamily p N}
    {c : Fin p → VF M} {T : Setting M} {f : T.Fun N} (σ : Equiv.Perm (Fin N))
    (hH : H.RepresentsAt hc ϖ c T f) :
    (H.permute σ).RepresentsAt hc ϖ c T (Setting.Fun.permute T σ f) := by
  obtain ⟨X, hXrep, hXreal⟩ := hH
  let τ := T.affineTransport (σ.permMatrix (VF M)) (T.permMatrix_mem σ)
    (Setting.permMatrix_det_ne σ) 0 (fun _ => T.zero_mem_base)
  have hτpt (y : Fin N → VF M) : τ.pt y = y ∘ σ.symm := by
    have h1 := T.affineTransport_pt (σ.permMatrix (VF M)) (T.permMatrix_mem σ)
      (Setting.permMatrix_det_ne σ) 0 (fun _ => T.zero_mem_base) y
    simp only [add_zero, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mulVec] at h1
    funext i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h1 (σ.symm i)
  refine ⟨fun i => τ.push (H.k i) (X i), ?_, ?_⟩
  · change Quotient.mk _ (signedRep H.k H.ε (fun i => τ.push (H.k i) (X i))) =
      Setting.Fun.permute T σ f
    rw [← SchwartzFamiliesAux.push_signedRep, ← hXrep]; rfl
  · intro i C hC
    exact SchwartzFamiliesAux.substTransportCode_realizesIn hc ϖ (H.code i)
      (permSubstP p) (permSubstV σ) τ c c (fun _ => rfl)
      (fun y j => by change (y (σ.symm j)).val = (τ.pt y j).val; rw [hτpt y]; rfl)
      (X i) C hC (hXreal i C hC)

omit [CharZero (VF M)] in
private theorem KRCFamily.RepresentsAt.castDim {p n n' : ℕ} (h : n = n') {H : KRCFamily p n}
    {c : Fin p → VF M} {T : Setting M} {f : T.Fun n}
    (hH : H.RepresentsAt hc ϖ c T f) :
    (H.castDim h).RepresentsAt hc ϖ c T (Setting.Fun.castDim T h f) := by
  subst h
  exact hH

omit [CharZero (VF M)] in
private theorem valueAt_elim0_eq_baseChange_integral {T : Set M} {k : ℕ}
    (X : DiamondCategory.VFObject (M := M) T (0 + k)) :
    Bounded.valueAt hc (ModelValueGroup M) X Fin.elim0 =
      Bounded.baseChangeKRC hc (ModelValueGroup M) (Bounded.subset_adjoinPt T Fin.elim0)
        (Bounded.integral hc (ModelValueGroup M) X) := by
  have heq : Bounded.fibreObject X Fin.elim0 =
      Bounded.permObj (finCongr (Nat.zero_add k))
        (Bounded.extObj (Bounded.subset_adjoinPt T Fin.elim0) X) := by
    have hfin (y : Fin k → VF M) : Fin.append (Fin.elim0 : Fin 0 → VF M) y =
        y ∘ finCongr (Nat.zero_add k) := by
      funext i
      refine Fin.addCases (fun j => j.elim0) (fun j => ?_) i
      simp
    have key : ∀ (q q' : (Fin (0 + k) → VF M) × (Fin X.labels → DiamondIntegral.Section2.RVInfinity M))
        (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier),
        q = q' → gammaMapValue X.form ⟨q, hq⟩ =
          gammaMapValue X.form ⟨q', hq'⟩ := by
      rintro q _ hq hq' rfl; rfl
    refine Bounded.obj_ext rfl ?_ ?_
    · rintro ⟨y, t⟩
      change (Fin.append Fin.elim0 y, t) ∈ X.carrier.carrier ↔
        (y ∘ finCongr (Nat.zero_add k), t) ∈ X.carrier.carrier
      rw [hfin y]
    · rintro ⟨y, t⟩ hA hB
      exact key _ _ hA hB (Prod.ext (hfin y) rfl)
  change Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (Bounded.fibreObject X Fin.elim0)) = _
  rw [Bounded.integral, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls, heq,
    Bounded.permObj_finCongr, Bounded.cls, Bounded.cls,
    DiamondIntegral.Section7.DiamondRing.ringClass_cast]

omit [CharZero (VF M)] in
private theorem fun0_value_elim0 (T : Setting M) (f : T.Fun 0) :
    Setting.Fun.value T f Fin.elim0 =
      Bounded.baseChangeKRC T.hc (ModelValueGroup M)
        (Bounded.subset_adjoinPt (T.C.base : Set M) Fin.elim0)
        (Setting.Fun.integral T f) := by
  induction f using Quotient.inductionOn with | _ R => ?_
  have hlist (l : List (Bounded.HomRep (M := M) (T.C.base : Set M) 0)) :
      (l.map fun X => Bounded.valueAt T.hc (ModelValueGroup M) X.2 Fin.elim0).sum =
        Bounded.baseChangeKRC T.hc (ModelValueGroup M)
          (Bounded.subset_adjoinPt (T.C.base : Set M) Fin.elim0)
          (l.map fun X => Bounded.integral T.hc (ModelValueGroup M) X.2).sum := by
    rw [map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun X _ =>
      valueAt_elim0_eq_baseChange_integral T.hc X.2)
  change (R.pos.map fun X => Bounded.valueAt T.hc (ModelValueGroup M) X.2 Fin.elim0).sum -
      (R.neg.map fun X => Bounded.valueAt T.hc (ModelValueGroup M) X.2 Fin.elim0).sum =
    Bounded.baseChangeKRC T.hc (ModelValueGroup M)
      (Bounded.subset_adjoinPt (T.C.base : Set M) Fin.elim0)
      ((R.pos.map fun X => Bounded.integral T.hc (ModelValueGroup M) X.2).sum -
        (R.neg.map fun X => Bounded.integral T.hc (ModelValueGroup M) X.2).sum)
  rw [map_sub, hlist R.pos, hlist R.neg]

omit [CharZero (VF M)] in
private theorem fun0_eq_of_integral_eq {T : Setting M} {f g : T.Fun 0}
    (h : Setting.Fun.integral T f = Setting.Fun.integral T g) : f = g := by
  refine Setting.Fun.ext fun a => ?_
  rw [Subsingleton.elim a Fin.elim0, fun0_value_elim0, fun0_value_elim0, h]

include hU hS in
private theorem KRCFamily.loc_eq_zero_off_domain {p n : ℕ}
    (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin (p + n) ⊕ Fin 0)) (hα : α.IsQF)
    (f : (c : Fin p → VF M) → (settingAt hc S c).Fun n)
    (hf : ∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.InsideOn (settingAt hc S c)
      {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append c a))} (f c))
    (H : KRCFamily p n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier,
      L.HoldsAt γ c Fin.elim0 → ∀ a : Fin n → L.carrier,
        ¬ L.HoldsAt α (Fin.append c a) Fin.elim0 → H.loc L c a = 0 := by
  choose X hXrep hXreal using hH
  let β : LRVpt.Formula (Fin (p + n) ⊕ Fin 0) :=
    γ.relabel (Sum.map (Fin.castAdd n) id) ⊓ α.not
  have hβ : β.IsQF := (isQF_relabel hγ _).inf hα.not
  have hβM (b : Fin (p + n) → VF M) (hb : Holds ϖ β (vfAssign b)) :
      Holds ϖ γ (vfAssign (b ∘ Fin.castAdd n)) ∧ ¬ Holds ϖ α (vfAssign b) := by
    obtain ⟨h1, h2⟩ := Formula.realize_inf.mp hb
    rw [Formula.realize_relabel] at h1
    have he : vfAssign b ∘ Sum.map (Fin.castAdd n) id = vfAssign (b ∘ Fin.castAdd n) := by
      funext u; rcases u with j | j
      · rfl
      · exact j.elim0
    rw [he] at h1
    exact ⟨h1, Formula.realize_not.mp h2⟩
  let T (b : Fin (p + n) → VF M) : Set M :=
    Bounded.adjoinPt ((settingAt hc S (b ∘ Fin.castAdd n)).C.base : Set M) (b ∘ Fin.natAdd p)
  obtain ⟨N, hN⟩ := SchwartzFamiliesAux.bridge_fixed_base_codes' hc ϖ hU S hS β hβ
    H.k H.ε H.hε (fun i => paramFibreCode (H.code i))
    (fun i => paramFibreCode_isQF _ (H.qf i))
    T (fun V b hSV hb => adjoinPt_settingAt_le hc S V _ _ hSV (fun j => hb _) (fun j => hb _))
    (fun b hb i => Bounded.fibreObject (X (b ∘ Fin.castAdd n) (hβM b hb).1 i) (b ∘ Fin.natAdd p))
    (fun b hb i C hC => by
      have hreal := SchwartzFamiliesAux.paramFibreCode_realizesIn' hc ϖ
        (b ∘ Fin.castAdd n) (b ∘ Fin.natAdd p) (X (b ∘ Fin.castAdd n) (hβM b hb).1 i)
        (H.code i) C hC (hXreal (b ∘ Fin.castAdd n) (hβM b hb).1 i C ((Bounded.subset_adjoinPt _ _).trans hC))
      have hvf : vfAssign (Fin.append (b ∘ Fin.castAdd n) (b ∘ Fin.natAdd p)) = vfAssign b :=
        congrArg vfAssign (Fin.append_castAdd_natAdd (f := b))
      exact (congrArg (fun s => (paramFibreCode (H.code i)).RealizesIn hc C.base ϖ s
        (Corollary727.forgetMVF C hc (Bounded.extObj hC
          (Bounded.fibreObject (X (b ∘ Fin.castAdd n) (hβM b hb).1 i) (b ∘ Fin.natAdd p))))) hvf).mp hreal)
    (fun b hb => by
      obtain ⟨hcγ, hnotα⟩ := hβM b hb
      have hbq : Fin.append (b ∘ Fin.castAdd n) (b ∘ Fin.natAdd p) = b :=
        Fin.append_castAdd_natAdd (f := b)
      have hnotmem : b ∘ Fin.natAdd p ∉
          {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append (b ∘ Fin.castAdd n) a))} := by
        simpa only [Set.mem_ofPred_eq, hbq] using hnotα
      have h0 := Setting.Fun.InsideOn.value_eq_zero (hf (b ∘ Fin.castAdd n) hcγ) _ hnotmem
      rw [← hXrep (b ∘ Fin.castAdd n) hcγ, signedRep_value _ _ H.hε] at h0
      exact h0)
  refine ⟨N, fun L hL c hcL a hnotα => ?_⟩
  have hβL : L.HoldsAt β (Fin.append c a) Fin.elim0 := by
    change Holds L.pt (γ.relabel (Sum.map (Fin.castAdd n) id) ⊓ α.not)
      (L.assign (Fin.append c a) Fin.elim0)
    refine Formula.realize_inf.mpr ⟨?_, Formula.realize_not.mpr hnotα⟩
    rw [Formula.realize_relabel]
    have he : L.assign (Fin.append c a) Fin.elim0 ∘ Sum.map (Fin.castAdd n) id = L.assign c Fin.elim0 := by
      funext u; rcases u with j | j
      · simp [PointedLocalField.assign, mixedAssign, Fin.append_left]
      · exact j.elim0
    rwa [he]
  simpa only [KRCFamily.loc, mul_assoc] using (hN L hL (Fin.append c a) hβL).2

private theorem realize_rv_var' {K I : Type} [LRV.Structure K] {u : K} (z : I → K) (i : I) :
    ((PtTerm.rv (Term.var i)).realize (M := Pointed K u) z : K) = iRv (z i) :=
  Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed K u)
    (f := Sum.inl Fn.rvMap) (t := Term.var i) (v := z)

omit [CharZero (VF M)] in
private theorem paramCodeJac_realizesIn {p n : ℕ} {T : Set M}
    (b : Fin (jacParamDim p n) → VF M) (hd : b jIdxD ≠ 0)
    (hγ : Bounded.GammaNamed T (DiamondIntegral.Section2.finiteValue (b jIdxD) hd))
    (C : DiamondIntegral.Section3.GammaGroundContext M) (hC : T ⊆ (C.real : Set M)) :
    (paramCodeJac p n).RealizesIn hc C.base ϖ (vfAssign b)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (Bounded.ptObj hc hγ))) := by
  refine ⟨rfl, fun _ _ => ⟨fun _ => Formula.realize_top.mpr trivial, fun _ => Set.mem_univ _⟩,
    fun w => ?_⟩
  let r := DiamondIntegral.Section2.rv M (b jIdxD)
  have hr : r ≠ 0 := (SpecialTransformations.Section3.RVOperations.rv_ne_zero (b jIdxD)).mpr hd
  let t : DiamondIntegral.Section2.RV M :=
    ⟨r, fun h => hr (h.trans (Subtype.ext SpecialTransformations.Section3.RVOperations.zero_val.symm))⟩
  let g : DiamondIntegral.Section2.Gamma M := DiamondIntegral.Section2.finiteValue (b jIdxD) hd
  refine ⟨fun _ => g, fun _ => ⟨t, fun y _ => ?_, ?_⟩, ?_⟩
  · change Holds ϖ ((Term.var (Sum.inr (0 : Fin 1))).equal
      (PtTerm.rv (Term.var (Sum.inl (Sum.inl (Sum.inl jIdxD)))))) _ ↔ y = t.val.val
    rw [Holds, Formula.realize_equal, Term.realize_var]
    exact Iff.of_eq (congrArg (y = ·) (realize_rv_var' _ (Sum.inl (Sum.inl (Sum.inl jIdxD)))))
  · change g ^ (1 : ℕ) = DiamondIntegral.Section2.rvFiniteValue t
    rw [pow_one]
    rfl
  · change gammaMapValue (Bounded.ptObj hc hγ).form w = ∏ _ : Fin 1, g
    rw [Fin.prod_univ_one]
    exact one_mul g

include hU in
omit [CharZero (VF M)] in
private theorem det_ne_zero_eventually {p n : ℕ}
    (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (Mat : (c : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M)) (hdet : ∀ c, (Mat c).det ≠ 0)
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)) (hμq : ∀ i j, (μ i j).IsQF)
    (hμ : ∀ c, Holds ϖ γ (vfAssign c) → ∀ i j (z : VF M),
      Holds ϖ (μ i j) (vfAssign (Fin.snoc c z)) ↔ z = Mat c i j)
    (ML : ∀ L : PointedLocalField, (Fin p → L.carrier) → Matrix (Fin n) (Fin n) L.carrier)
    (hML : ∀ᶠ L in largeP, ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 → ∀ i j (z : L.carrier),
      L.HoldsAt (μ i j) (Fin.snoc c z) Fin.elim0 ↔ z = ML L c i j) :
    ∀ᶠ L in largeP, ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 → (ML L c).det ≠ 0 := by
  let P := jacParamDim p n
  let sorts : LRVpt.Formula (Fin P ⊕ Fin 0) :=
    Formula.iInf fun i : Fin P => PtTerm.isVF (Term.var (Sum.inl i))
  let nonzeroD : LRVpt.Formula (Fin P ⊕ Fin 0) :=
    ∼ ((Term.var (Sum.inl jIdxD)).equal vfZeroTerm)
  let φ : LRVpt.Formula (Fin P ⊕ Fin 0) := (sorts ⊓ jacGuard γ μ).imp nonzeroD
  have hφ : φ.IsQF :=
    ((iInf_isQF' _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF).inf
      (jacGuard_isQF hγ hμq)).imp (BoundedFormula.IsAtomic.equal _ _).isQF.not
  have hM (s : Fin P ⊕ Fin 0 → M) : Holds ϖ φ s := by
    change ((sorts ⊓ jacGuard γ μ).imp nonzeroD).Realize (M := Pointed M ϖ) s
    rw [Formula.realize_imp, Formula.realize_inf]
    rintro ⟨hsorts, hguard⟩
    have hvf (i : Fin P) : iVF (s (Sum.inl i)) :=
      Formula.realize_rel₁.mp (Formula.realize_iInf.mp hsorts i)
    let b : Fin P → VF M := fun i => ⟨s (Sum.inl i), hvf i⟩
    have hsb : s = vfAssign b := by
      funext u; rcases u with i | i
      · rfl
      · exact i.elim0
    rw [hsb] at hguard ⊢
    obtain ⟨hcγ, hμb, hdb⟩ := (holds_jacGuard_ambient ϖ γ μ b).mp hguard
    have hMatEq : (Matrix.of fun i j => b (jIdxA i j)) = Mat (b ∘ jIdxC) := by
      ext i j; exact (hμ (b ∘ jIdxC) hcγ i j _).mp (hμb i j)
    have hne : b jIdxD ≠ 0 := by rw [hdb, hMatEq]; exact hdet (b ∘ jIdxC)
    change ¬ ((Term.var (Sum.inl jIdxD)).equal vfZeroTerm).Realize (M := Pointed M ϖ) (vfAssign b)
    rw [Formula.realize_equal, Term.realize_var,
      realize_vfZeroTerm (ambientField (K := M)) ϖ (vfAssign b)]
    intro heq
    exact hne (Subtype.ext heq)
  have hL := AffineAux.eventually_holds hU hφ hM
  filter_upwards [hL, hML] with L hLL hMLL c hcL
  let b : Fin P → L.carrier := packJac c (ML L c) (ML L c).det
  let s : Fin P ⊕ Fin 0 → L.K := L.assign b Fin.elim0
  have hsorts : Holds L.pt sorts s :=
    Formula.realize_iInf.mpr fun i =>
      Formula.realize_rel₁.mpr (ACVFQE.Models.ConcreteValued.vf_inl (vL L.carrier) (b i))
  have hguard : Holds L.pt (jacGuard γ μ) s := by
    refine (holds_jacGuard_local L γ μ b).mpr ⟨?_, ?_, ?_⟩
    · rwa [packJac_idxC]
    · intro i j
      rw [packJac_idxC]
      have hAij : b (jIdxA i j) = ML L c i j := packJac_idxA c (ML L c) (ML L c).det i j
      rw [hAij]
      exact (hMLL c hcL i j (ML L c i j)).mpr rfl
    · have hD : b jIdxD = (ML L c).det := packJac_idxD c (ML L c) (ML L c).det
      have hM' : (Matrix.of fun i j => b (jIdxA i j)) = ML L c := by
        ext i j; exact packJac_idxA c (ML L c) (ML L c).det i j
      rw [hD, hM']
  have hnz := Formula.realize_imp.mp (hLL s) (Formula.realize_inf.mpr ⟨hsorts, hguard⟩)
  change ¬ ((Term.var (Sum.inl jIdxD)).equal vfZeroTerm).Realize (M := Pointed L.K L.pt) s at hnz
  rw [Formula.realize_equal, Term.realize_var,
    realize_vfZeroTerm (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier)) L.pt s] at hnz
  intro hzero
  apply hnz
  change (Sum.inl (b jIdxD) : L.K) = Sum.inl 0
  have hD : b jIdxD = (ML L c).det := packJac_idxD c (ML L c) (ML L c).det
  rw [hD, hzero]

/-- **Sums and products of definable families of functions** are definable families: from families of
representatives of `f_c` and `g_c` on `C`, families of representatives of `f_c + g_c` and `f_c g_c` on `C`. -/
theorem KRCFamily.exists_add_mul {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (f g : (c : Fin p → VF M) → (settingAt hc S c).Fun n) (H G : KRCFamily p n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c))
    (hG : ∀ c, Holds ϖ γ (vfAssign c) → G.RepresentsAt hc ϖ c (settingAt hc S c) (g c)) :
    ∃ Hs Hm : KRCFamily p n,
      (∀ c, Holds ϖ γ (vfAssign c) → Hs.RepresentsAt hc ϖ c (settingAt hc S c) (f c + g c)) ∧
      (∀ c, Holds ϖ γ (vfAssign c) → Hm.RepresentsAt hc ϖ c (settingAt hc S c) (f c * g c)) := by
  let _ := ‹CharZero (VF M)›
  exact ⟨KRCFamily.add H G, KRCFamily.mul H G,
    fun c hcγ => KRCFamily.RepresentsAt.add hc ϖ (hH c hcγ) (hG c hcγ),
    fun c hcγ => KRCFamily.RepresentsAt.mul hc ϖ (hH c hcγ) (hG c hcγ)⟩

include hU hS in
/-- **Corollary 3.4 (2) for families, `pr_E`**: for a permutation `σ` of the coordinates, a family of representatives of
`Fun.prPerm σ f_c` (the integral over the coordinates outside `E = σ({0, …, n-1})`) specializes to
`a ↦ ∫_{L^m} f_{c,L}((a, y) ∘ σ⁻¹) dy`, for `p_L` large, uniformly in `c ∈ C(L)` and `a`. -/
theorem corollary_3_4_2_family_prPerm {p n m : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (σ : Equiv.Perm (Fin (n + m))) (f : (c : Fin p → VF M) → (settingAt hc S c).Fun (n + m))
    (H : KRCFamily p (n + m)) (G : KRCFamily p n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c))
    (hG : ∀ c, Holds ϖ γ (vfAssign c) →
      G.RepresentsAt hc ϖ c (settingAt hc S c) (Setting.Fun.prPerm (settingAt hc S c) σ (f c))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
      ∀ a : Fin n → L.carrier,
        G.loc L c a = ∫ y, H.loc L c ((Fin.append a y) ∘ σ.symm) ∂(dxMeasure L.carrier m) := by
  let Hp : KRCFamily p (n + m) := H.permute σ
  have hHp : ∀ c, Holds ϖ γ (vfAssign c) →
      Hp.RepresentsAt hc ϖ c (settingAt hc S c) (Setting.Fun.permute (settingAt hc S c) σ (f c)) :=
    fun c hcγ => KRCFamily.RepresentsAt.permute hc ϖ σ (hH c hcγ)
  have hHpint : ∀ c, Holds ϖ γ (vfAssign c) →
      Hp.pint.RepresentsAt hc ϖ c (settingAt hc S c) (Setting.Fun.prPerm (settingAt hc S c) σ (f c)) :=
    fun c hcγ => KRCFamily.RepresentsAt.pint hc ϖ (hHp c hcγ)
  obtain ⟨N₁, hN₁⟩ := corollary_3_4_1_family_indep hc ϖ hU S hS γ hγ
    (fun c => Setting.Fun.prPerm (settingAt hc S c) σ (f c)) G Hp.pint hG hHpint
  obtain ⟨N₂, hN₂⟩ := corollary_3_4_2_family hc ϖ hU S hS γ hγ Hp
    (fun c hcγ => ⟨_, hHp c hcγ⟩)
  refine ⟨max N₁ N₂, fun L hL c hcL a => ?_⟩
  obtain ⟨hL₁, hL₂⟩ := max_lt_iff.mp hL
  rw [hN₁ L hL₁ c hcL a, hN₂ L hL₂ c hcL a]
  congr 1; funext y
  exact KRCFamily.permute_loc σ H L c (Fin.append a y)

include hU hS in
/-- **Corollary 3.4 (2) for families, `sp(∫_{A_c} f_c) = ∫_{A_c(L)} f_{c,L} dx`**: `A_c = {a : α(c, a)}` with `α`
quantifier-free, `f_c ∈ fn(A_c, KRC)`, and the element `∫_{A_c} f_c ∈ KRC` over `𝕊_ϖ⟨c⟩` is given by a family `J` of
representatives of a function `g_c` on `VF⁰` with `∫ g_c = ∫ f_c`; then `J` specializes to the integral, for `p_L`
large, uniformly in `c ∈ C(L)`. -/
theorem corollary_3_4_2_family_integral {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin (p + n) ⊕ Fin 0)) (hα : α.IsQF)
    (f : (c : Fin p → VF M) → (settingAt hc S c).Fun n)
    (hf : ∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.InsideOn (settingAt hc S c)
      {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append c a))} (f c))
    (g : (c : Fin p → VF M) → (settingAt hc S c).Fun 0)
    (hg : ∀ c, Holds ϖ γ (vfAssign c) →
      Setting.Fun.integral (settingAt hc S c) (g c) = Setting.Fun.integral (settingAt hc S c) (f c))
    (H : KRCFamily p n) (J : KRCFamily p 0)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c))
    (hJ : ∀ c, Holds ϖ γ (vfAssign c) → J.RepresentsAt hc ϖ c (settingAt hc S c) (g c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
      J.loc L c Fin.elim0 =
        ∫ a in {a : Fin n → L.carrier | L.HoldsAt α (Fin.append c a) Fin.elim0},
          H.loc L c a ∂(dxMeasure L.carrier n) := by
  let H0 : KRCFamily p (0 + n) := H.castDim (Nat.zero_add n).symm
  have hH0 : ∀ c, Holds ϖ γ (vfAssign c) →
      H0.RepresentsAt hc ϖ c (settingAt hc S c)
        (Setting.Fun.castDim (settingAt hc S c) (Nat.zero_add n).symm (f c)) :=
    fun c hcγ => KRCFamily.RepresentsAt.castDim hc ϖ (Nat.zero_add n).symm (hH c hcγ)
  have hH0pint : ∀ c, Holds ϖ γ (vfAssign c) →
      H0.pint.RepresentsAt hc ϖ c (settingAt hc S c) (g c) := fun c hcγ => by
    have h1 := KRCFamily.RepresentsAt.pint hc ϖ (hH0 c hcγ)
    have heq : Setting.Fun.pint (settingAt hc S c)
        (Setting.Fun.castDim (settingAt hc S c) (Nat.zero_add n).symm (f c)) = g c := by
      apply fun0_eq_of_integral_eq
      rw [Setting.Fun.integral_pint, Setting.Fun.integral_castDim, hg c hcγ]
    rwa [heq] at h1
  obtain ⟨N₁, hN₁⟩ := corollary_3_4_1_family_indep hc ϖ hU S hS γ hγ g J H0.pint hJ hH0pint
  obtain ⟨N₂, hN₂⟩ := corollary_3_4_2_family hc ϖ hU S hS γ hγ H0
    (fun c hcγ => ⟨_, hH0 c hcγ⟩)
  obtain ⟨N₃, hN₃⟩ := KRCFamily.loc_eq_zero_off_domain hc ϖ hU S hS γ hγ α hα f hf H hH
  refine ⟨max N₁ (max N₂ N₃), fun L hL c hcL => ?_⟩
  obtain ⟨hL₁, hL'⟩ := max_lt_iff.mp hL
  obtain ⟨hL₂, hL₃⟩ := max_lt_iff.mp hL'
  have hfull := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (t := Set.univ) (f := H.loc L c)
    (μ := dxMeasure L.carrier n) MeasurableSet.univ.nullMeasurableSet
    (Set.subset_univ {a : Fin n → L.carrier | L.HoldsAt α (Fin.append c a) Fin.elim0})
    (Filter.Eventually.of_forall fun a ha => hN₃ L hL₃ c hcL a ha.2)
  rw [Measure.restrict_univ] at hfull
  rw [← hfull, hN₁ L hL₁ c hcL Fin.elim0, hN₂ L hL₂ c hcL Fin.elim0]
  congr 1; funext a
  rw [KRCFamily.castDim_loc]
  congr 1; funext i
  change Fin.append (Fin.elim0 : Fin 0 → L.carrier) a (Fin.cast (Nat.zero_add n).symm i) = a i
  have hcast : Fin.cast (Nat.zero_add n).symm i = Fin.natAdd 0 i := by ext; simp
  rw [hcast, Fin.append_right]

include hU hS in
/-- **Corollary 3.4 (3) for families, the Jacobian**: for matrices `M(c) ∈ GL_n(VF(𝕊_ϖ⟨c⟩))` given by
quantifier-free graphs `μ_{ij}` (with local matrices `M_L(c)` defined by the same graphs for `p_L` large), a family `J`
of representatives of a function on `VF⁰` with integral `[v(det M(c))]_0` (`Setting.jac`) specializes to
`|det M_L(c)|_L`, for `p_L` large, uniformly in `c ∈ C(L)`. -/
theorem corollary_3_4_3_family_jac {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (Mat : (c : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ c i j, ((Mat c) i j).val ∈ ((settingAt hc S c).C.base : Set M)) (hdet : ∀ c, (Mat c).det ≠ 0)
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)) (hμq : ∀ i j, (μ i j).IsQF)
    (hμ : ∀ c, Holds ϖ γ (vfAssign c) → ∀ i j (z : VF M),
      Holds ϖ (μ i j) (vfAssign (Fin.snoc c z)) ↔ z = Mat c i j)
    (ML : ∀ L : PointedLocalField, (Fin p → L.carrier) → Matrix (Fin n) (Fin n) L.carrier)
    (hML : ∀ᶠ L in largeP, ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 → ∀ i j (z : L.carrier),
      L.HoldsAt (μ i j) (Fin.snoc c z) Fin.elim0 ↔ z = ML L c i j)
    (g : (c : Fin p → VF M) → (settingAt hc S c).Fun 0)
    (hg : ∀ c, Holds ϖ γ (vfAssign c) →
      Setting.Fun.integral (settingAt hc S c) (g c) =
        (settingAt hc S c).jac (Mat c).det (hdet c) ((settingAt hc S c).det_mem (Mat c) (hMat c)))
    (J : KRCFamily p 0)
    (hJ : ∀ c, Holds ϖ γ (vfAssign c) → J.RepresentsAt hc ϖ c (settingAt hc S c) (g c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
      J.loc L c Fin.elim0 = absR L.carrier (ML L c).det := by
  choose X hXrep hXreal using hJ
  let P := jacParamDim p n
  let β := jacGuard γ μ
  have hβ : β.IsQF := jacGuard_isQF hγ hμq
  let cOf (b : Fin P → VF M) : Fin p → VF M := b ∘ jIdxC
  let T (b : Fin P → VF M) : Set M :=
    Bounded.adjoinPt ((settingAt hc S (cOf b)).C.base : Set M) Fin.elim0
  let e : Fin J.r ⊕ Fin 1 ≃ Fin (J.r + 1) := finSumFinEquiv
  let k : Fin (J.r + 1) → ℕ := fun idx => Sum.elim J.k (fun _ => 0) (e.symm idx)
  let ε : Fin (J.r + 1) → ℤ := fun idx => Sum.elim J.ε (fun _ => -1) (e.symm idx)
  have hε (idx : Fin (J.r + 1)) : ε idx = 1 ∨ ε idx = -1 := by
    dsimp only [ε]
    cases e.symm idx with
    | inl i => exact J.hε i
    | inr _ => exact Or.inr rfl
  let selC0 : Fin (p + 0) → Fin P := Fin.append jIdxC Fin.elim0
  let A0 : (s : Fin J.r ⊕ Fin 1) → VFCode P 0 (Sum.elim J.k (fun _ => 0) s) :=
    Sum.rec (motive := fun s => VFCode P 0 (Sum.elim J.k (fun _ => 0) s))
      (fun i => SpecializingHK.PaperII.Section5.CertificateCodes.relabelParams
        (paramFibreCode (J.code i)) (Sum.map selC0 id))
      (fun _ => paramCodeJac p n)
  let A : (idx : Fin (J.r + 1)) → VFCode P 0 (k idx) := fun idx => A0 (e.symm idx)
  have hA0 (s : Fin J.r ⊕ Fin 1) : (A0 s).IsQF := by
    cases s with
    | inl i =>
      exact SpecializingHK.PaperII.Section5.CertificateCodes.relabelParams_qf
        (paramFibreCode_isQF _ (J.qf i)) _
    | inr _ => exact paramCodeJac_isQF p n
  have hA (idx : Fin (J.r + 1)) : (A idx).IsQF := hA0 (e.symm idx)
  let D0 (b : Fin P → VF M) (hb : Holds ϖ β (vfAssign b)) :
      (s : Fin J.r ⊕ Fin 1) → DiamondCategory.VFObject (T b) (Sum.elim J.k (fun _ => 0) s) :=
    Sum.rec (motive := fun s => DiamondCategory.VFObject (T b) (Sum.elim J.k (fun _ => 0) s))
      (fun i => Bounded.fibreObject (X (cOf b) ((holds_jacGuard_ambient ϖ γ μ b).mp hb).1 i) Fin.elim0)
      (fun _ => Bounded.extObj (Bounded.subset_adjoinPt _ Fin.elim0)
        (Bounded.ptObj hc ((settingAt hc S (cOf b)).value_named
          (Mat (cOf b)).det (hdet (cOf b)) ((settingAt hc S (cOf b)).det_mem (Mat (cOf b)) (hMat (cOf b))))))
  let D (b : Fin P → VF M) (hb : Holds ϖ β (vfAssign b)) (idx : Fin (J.r + 1)) :
      DiamondCategory.VFObject (T b) (k idx) := D0 b hb (e.symm idx)
  have hD0 (b : Fin P → VF M) (hb : Holds ϖ β (vfAssign b)) (s : Fin J.r ⊕ Fin 1)
      (C : DiamondIntegral.Section3.GammaGroundContext M) (hC : T b ⊆ (C.real : Set M)) :
      (A0 s).RealizesIn hc C.base ϖ (vfAssign b)
        (Corollary727.forgetMVF C hc (Bounded.extObj hC (D0 b hb s))) := by
    cases s with
    | inl i =>
      apply SchwartzFamiliesAux.relabelParams_realizesIn'
      have hsel : vfAssign b ∘ Sum.map selC0 id = vfAssign (Fin.append (cOf b) Fin.elim0) := by
        funext u; rcases u with u | u
        · refine Fin.addCases (fun j => ?_) (fun j => j.elim0) u
          simp [selC0, cOf, vfAssign]
        · exact u.elim0
      rw [hsel]
      apply SchwartzFamiliesAux.paramFibreCode_realizesIn'
      exact hXreal (cOf b) ((holds_jacGuard_ambient ϖ γ μ b).mp hb).1 i C
        ((Bounded.subset_adjoinPt _ _).trans hC)
    | inr _ =>
      obtain ⟨hcγ, hμb, hdb⟩ := (holds_jacGuard_ambient ϖ γ μ b).mp hb
      have hMatEq : (Matrix.of fun i j => b (jIdxA i j)) = Mat (cOf b) := by
        ext i j; exact (hμ (cOf b) hcγ i j _).mp (hμb i j)
      have hdeq : b jIdxD = (Mat (cOf b)).det := hdb.trans (congrArg Matrix.det hMatEq)
      have hdne : b jIdxD ≠ 0 := hdeq.symm ▸ hdet (cOf b)
      have hdmem : (b jIdxD).val ∈ ((settingAt hc S (cOf b)).C.base : Set M) :=
        hdeq.symm ▸ (settingAt hc S (cOf b)).det_mem (Mat (cOf b)) (hMat (cOf b))
      dsimp only [A0, D0]
      rw [Bounded.extObj_comp]
      have hreal := paramCodeJac_realizesIn hc ϖ b hdne
        ((settingAt hc S (cOf b)).value_named (b jIdxD) hdne hdmem) C
        ((Bounded.subset_adjoinPt _ _).trans hC)
      have hpteq :
          Bounded.ptObj hc ((settingAt hc S (cOf b)).value_named
            (Mat (cOf b)).det (hdet (cOf b)) ((settingAt hc S (cOf b)).det_mem (Mat (cOf b)) (hMat (cOf b)))) =
          Bounded.ptObj hc ((settingAt hc S (cOf b)).value_named (b jIdxD) hdne hdmem) := by
        refine Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => ?_)
        change (1 : DiamondIntegral.Section2.Gamma M) * DiamondIntegral.Section2.finiteValue (Mat (cOf b)).det (hdet (cOf b)) =
          (1 : DiamondIntegral.Section2.Gamma M) * DiamondIntegral.Section2.finiteValue (b jIdxD) hdne
        congr 1
        exact Subtype.ext (congrArg DiamondIntegral.Section2.vfValue hdeq.symm)
      rw [hpteq]
      exact hreal
  obtain ⟨N₁, hN₁⟩ := SchwartzFamiliesAux.bridge_fixed_base_codes' hc ϖ hU S hS β hβ k ε hε A hA T
    (fun V b hSV hb => adjoinPt_settingAt_le hc S V (cOf b) Fin.elim0 hSV (fun j => hb _) (fun j => j.elim0))
    D
    (fun b hb idx C hC => hD0 b hb (e.symm idx) C hC)
    (fun b hb => by
      have hcγ := ((holds_jacGuard_ambient ϖ γ μ b).mp hb).1
      have hval := fun0_value_elim0 (settingAt hc S (cOf b)) (g (cOf b))
      rw [hg (cOf b) hcγ, ← hXrep (cOf b) hcγ, signedRep_value _ _ J.hε] at hval
      dsimp only [ε, D, k, e]
      rw [sum_finSumEquiv_dep (f := fun s =>
        ((Sum.elim J.ε (fun _ => -1) s : ℤ) : KRC hc (T b)) *
          Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D0 b hb s)))]
      simp only [D0, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul, ← sub_eq_add_neg]
      apply sub_eq_zero.mpr
      change (∑ i : Fin J.r, (J.ε i : KRC hc (T b)) *
        Bounded.valueAt hc (ModelValueGroup M) (X (cOf b) hcγ i) Fin.elim0) = _
      rw [hval]
      change Bounded.baseChangeKRC hc (ModelValueGroup M) (Bounded.subset_adjoinPt _ Fin.elim0)
        (Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc _)) = _
      rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls])
  obtain ⟨N_ML, hN_ML⟩ := (eventually_largeP_iff _).mp hML
  obtain ⟨N_ne, hN_ne⟩ := (eventually_largeP_iff _).mp
    (det_ne_zero_eventually ϖ hU γ hγ Mat hdet μ hμq hμ ML hML)
  refine ⟨max N₁ (max N_ML N_ne), fun L hL c hcL => ?_⟩
  obtain ⟨hL₁, hL'⟩ := max_lt_iff.mp hL
  obtain ⟨hL_ML, hL_ne⟩ := max_lt_iff.mp hL'
  let b : Fin P → L.carrier := packJac c (ML L c) (ML L c).det
  have hbL : L.HoldsAt β b Fin.elim0 := by
    refine (holds_jacGuard_local L γ μ b).mpr ⟨?_, ?_, ?_⟩
    · rwa [packJac_idxC]
    · intro i j
      rw [packJac_idxC]
      have hAij : b (jIdxA i j) = ML L c i j := packJac_idxA c (ML L c) (ML L c).det i j
      rw [hAij]
      exact (hN_ML L hL_ML c hcL i j (ML L c i j)).mpr rfl
    · have hD : b jIdxD = (ML L c).det := packJac_idxD c (ML L c) (ML L c).det
      have hM : (Matrix.of fun i j => b (jIdxA i j)) = ML L c := by
        ext i j; exact packJac_idxA c (ML L c) (ML L c).det i j
      rw [hD, hM]
  have hid := (hN₁ L hL₁ b hbL).2
  simp only [mul_assoc] at hid
  dsimp only [ε, k, A, e] at hid
  rw [sum_finSumEquiv_dep (f := fun s =>
    ((Sum.elim J.ε (fun _ => -1) s : ℤ) : ℝ) *
      (qInvSqrt L.carrier ^ (Sum.elim J.k (fun _ => 0) s) * ((A0 s).volL L b Fin.elim0).toReal))] at hid
  simp only [Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one, Int.cast_neg, Int.cast_one,
    pow_zero, one_mul, neg_mul, ← sub_eq_add_neg] at hid
  have hvolJ (i : Fin J.r) :
      (A0 (Sum.inl i)).volL L b Fin.elim0 =
        (paramFibreCode (J.code i)).volL L (Fin.append c Fin.elim0) Fin.elim0 := by
    apply SpecializingHK.PaperII.Section5.CertificateCodes.relabelParams_vol
    funext u; rcases u with u | u
    · refine Fin.addCases (fun j => ?_) (fun j => j.elim0) u
      simp [selC0, b, PointedLocalField.assign, mixedAssign, packJac, jIdxC]
    · exact u.elim0
  have hdne : b jIdxD ≠ 0 := by
    have hD : b jIdxD = (ML L c).det := packJac_idxD c (ML L c) (ML L c).det
    rw [hD]
    exact hN_ne L hL_ne c hcL
  have hvolJac : (A0 (Sum.inr 0)).volL L b Fin.elim0 =
      qpow L.carrier (ord L.carrier (ML L c).det) := by
    have hD : b jIdxD = (ML L c).det := packJac_idxD c (ML L c) (ML L c).det
    simpa only [hD] using paramCodeJac_volL L b hdne
  simp only [hvolJ, hvolJac] at hid
  change J.loc L c Fin.elim0 = absR L.carrier (ML L c).det
  unfold KRCFamily.loc
  simp only [mul_assoc, absR]
  exact sub_eq_zero.mp hid

end Pointed

end SpecializingHK.PaperIII.Section3
