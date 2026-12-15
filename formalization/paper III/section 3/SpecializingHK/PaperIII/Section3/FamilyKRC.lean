import SpecializingHK.PaperIII.Section3.Supplements2
import SpecializingHK.PaperIII.Section3.FamilyKRCAux

/-!
# Paper III, Corollary 3.4 for definable families

"The same holds over a base `𝕊_ϖ⟨c⟩`, for definable families over a set `C` of parameters, uniformly in `c ∈ C(L)`."
A definable family of functions `f_c ∈ fn(VFⁿ, KRC)` over `𝕊_ϖ⟨c⟩` is given by a definable family of representatives:
quantifier-free codes with the parameters `c` (`KRCFamily`), whose fibre at `c` is a representative of `f_c`
(`KRCFamily.RepresentsAt`). The family need not be bounded as `c` varies. `KRCFamily.loc` is
`f_{c,L}(a) = ∑_i ε_i q_L^{-k_i/2} vol_L(𝐗_{i,c,a})`. Every law holds for `p_L` large, uniformly in `c ∈ C(L)` and `a`.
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

/-- A definable family over `VF^p` of representatives of functions on `VFⁿ` with values in `KRC`: quantifier-free
codes with the parameters `c ∈ VF^p`, of objects `X_{i,c}` of `μVF^⋄[n + k_i]`, with signs `ε_i`. -/
structure KRCFamily (p n : ℕ) where
  r : ℕ
  k : Fin r → ℕ
  ε : Fin r → ℤ
  hε : ∀ i, ε i = 1 ∨ ε i = -1
  code : (i : Fin r) → VFCode p 0 (n + k i)
  qf : ∀ i, (code i).IsQF

/-- `f_{c,L}(a) = ∑_i ε_i q_L^{-k_i/2} vol_L(𝐗_{i,c,a})`. -/
def KRCFamily.loc {p n : ℕ} (H : KRCFamily p n) (L : PointedLocalField) (c : Fin p → L.carrier)
    (a : Fin n → L.carrier) : ℝ :=
  ∑ i, (H.ε i : ℝ) * qInvSqrt L.carrier ^ (H.k i) *
    ((paramFibreCode (H.code i)).volL L (Fin.append c a) Fin.elim0).toReal

/-- A code of an object of degree `a`, read in degree `b = a`. -/
def castVFCode {p q a b : ℕ} (h : a = b) (c : VFCode p q a) : VFCode p q b := h ▸ c

theorem castVFCode_isQF {p q a b : ℕ} (h : a = b) (c : VFCode p q a) (hc : c.IsQF) :
    (castVFCode h c).IsQF := by
  subst h
  exact hc

/-- The same family read as a family of functions on `VF^n` after integrating the last `m` coordinates: the codes of
`X_{i,c} ⊆ VF^{n+m+k_i}` in degree `m + k_i`. -/
def KRCFamily.pint {p n m : ℕ} (H : KRCFamily p (n + m)) : KRCFamily p n where
  r := H.r
  k := fun i => m + H.k i
  ε := H.ε
  hε := H.hε
  code := fun i => castVFCode (Nat.add_assoc n m (H.k i)) (H.code i)
  qf := fun i => castVFCode_isQF _ _ (H.qf i)

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

/-- The family `H` represents, at the parameter `c`, the function `f` over the setting `T`: the codes at `c` define
objects `X_i` over `T` (over every ground containing the base of `T`), and `∑_i ε_i X_i` represents `f`. -/
def KRCFamily.RepresentsAt {p n : ℕ} (H : KRCFamily p n) (c : Fin p → VF M) (T : Setting M) (f : T.Fun n) :
    Prop :=
  ∃ X : (i : Fin H.r) → DiamondCategory.VFObject (T.C.base : Set M) (n + H.k i),
    Quotient.mk _ (signedRep H.k H.ε X) = f ∧
    ∀ (i : Fin H.r) (C : DiamondIntegral.Section3.GammaGroundContext M)
      (hC : (T.C.base : Set M) ⊆ (C.real : Set M)),
      (H.code i).RealizesIn hc C.base ϖ (vfAssign c) (Corollary727.forgetMVF C hc (Bounded.extObj hC (X i)))

/-- The setting `𝕊_ϖ⟨c⟩`. -/
abbrev settingAt {p : ℕ} (c : Fin p → VF M) : Setting M := (fourierSetting hc S).extendVF c

private theorem sum_finSumEquiv_dep {a b : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Fin a ⊕ Fin b → A) :
    (∑ j : Fin (a + b), f (finSumFinEquiv.symm j)) =
      (∑ i : Fin a, f (Sum.inl i)) + (∑ j : Fin b, f (Sum.inr j)) := by
  rw [← finSumFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]

private def KRCFamily.neg {p n : ℕ} (H : KRCFamily p n) : KRCFamily p n where
  r := H.r
  k := H.k
  ε := fun i => -H.ε i
  hε := fun i => by rcases H.hε i with h | h <;> simp [h]
  code := H.code
  qf := H.qf

private theorem KRCFamily.neg_loc {p n : ℕ} (H : KRCFamily p n) (L : PointedLocalField)
    (c : Fin p → L.carrier) (a : Fin n → L.carrier) :
    H.neg.loc L c a = -H.loc L c a := by
  simp only [KRCFamily.loc, KRCFamily.neg, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

private def KRCFamily.addCode {p n : ℕ} (H G : KRCFamily p n) :
    (s : Fin H.r ⊕ Fin G.r) → VFCode p 0 (n + Sum.elim H.k G.k s) :=
  Sum.rec (motive := fun s => VFCode p 0 (n + Sum.elim H.k G.k s)) H.code G.code

private theorem KRCFamily.addCode_qf {p n : ℕ} (H G : KRCFamily p n) (s : Fin H.r ⊕ Fin G.r) :
    (KRCFamily.addCode H G s).IsQF := by
  cases s with
  | inl i => exact H.qf i
  | inr i => exact G.qf i

private def KRCFamily.add {p n : ℕ} (H G : KRCFamily p n) : KRCFamily p n where
  r := H.r + G.r
  k := fun j => Sum.elim H.k G.k (finSumFinEquiv.symm j)
  ε := fun j => Sum.elim H.ε G.ε (finSumFinEquiv.symm j)
  hε := fun j => by
    cases finSumFinEquiv.symm j with
    | inl i => exact H.hε i
    | inr i => exact G.hε i
  code := fun j => KRCFamily.addCode H G (finSumFinEquiv.symm j)
  qf := fun j => KRCFamily.addCode_qf H G (finSumFinEquiv.symm j)

private theorem KRCFamily.add_loc {p n : ℕ} (H G : KRCFamily p n) (L : PointedLocalField)
    (c : Fin p → L.carrier) (a : Fin n → L.carrier) :
    (H.add G).loc L c a = H.loc L c a + G.loc L c a := by
  unfold KRCFamily.loc KRCFamily.add
  exact sum_finSumEquiv_dep (f := fun s =>
    ((Sum.elim H.ε G.ε s : ℤ) : ℝ) * qInvSqrt L.carrier ^ (Sum.elim H.k G.k s) *
      ((paramFibreCode (KRCFamily.addCode H G s)).volL L (Fin.append c a) Fin.elim0).toReal)

private def KRCFamily.mul {p n : ℕ} (H G : KRCFamily p n) : KRCFamily p n where
  r := H.r * G.r
  k := fun idx => H.k (finProdFinEquiv.symm idx).1 + G.k (finProdFinEquiv.symm idx).2
  ε := fun idx => H.ε (finProdFinEquiv.symm idx).1 * G.ε (finProdFinEquiv.symm idx).2
  hε := fun idx => by
    rcases H.hε (finProdFinEquiv.symm idx).1 with h1 | h1 <;>
      rcases G.hε (finProdFinEquiv.symm idx).2 with h2 | h2 <;>
      rw [h1, h2] <;> decide
  code := fun idx =>
    FamilyKRCAux.paramFprodCode
      (H.code (finProdFinEquiv.symm idx).1) (G.code (finProdFinEquiv.symm idx).2)
  qf := fun idx => FamilyKRCAux.paramFprodCode_isQF (H.qf _) (G.qf _)

private theorem KRCFamily.mul_loc {p n : ℕ} (H G : KRCFamily p n) (L : PointedLocalField)
    (c : Fin p → L.carrier) (a : Fin n → L.carrier) :
    (H.mul G).loc L c a = H.loc L c a * G.loc L c a := by
  unfold KRCFamily.loc KRCFamily.mul
  rw [SchwartzFamiliesAux.sum_finProdFinEquiv (f := fun ij : Fin H.r × Fin G.r =>
    ((H.ε ij.1 * G.ε ij.2 : ℤ) : ℝ) * qInvSqrt L.carrier ^ (H.k ij.1 + G.k ij.2) *
      ((paramFibreCode (FamilyKRCAux.paramFprodCode (H.code ij.1) (G.code ij.2))).volL L
        (Fin.append c a) Fin.elim0).toReal)]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [FamilyKRCAux.paramFibreCode_paramFprodCode_volL _ _ (H.qf i) (G.qf j),
    ENNReal.toReal_mul, Int.cast_mul, pow_add]
  ring

omit [CharZero (VF M)] in
private theorem settingAt_base_le {p : ℕ} (V : PaperBase M) (c : Fin p → VF M)
    (hSV : S.base ≤ V.base) (hcV : ∀ j, (c j).val ∈ V.base) :
    ((settingAt hc S c).C.base : Set M) ⊆ (V.base : Set M) :=
  SchwartzFamiliesAux.extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hSV c hcV

omit [CharZero (VF M)] in
private theorem adjoinPt_settingAt_le {p n : ℕ} (V : PaperBase M)
    (c : Fin p → VF M) (a : Fin n → VF M)
    (hSV : S.base ≤ V.base) (hcV : ∀ j, (c j).val ∈ V.base) (haV : ∀ i, (a i).val ∈ V.base) :
    Bounded.adjoinPt ((settingAt hc S c).C.base : Set M) a ⊆ (V.base : Set M) := by
  refine Set.union_subset (settingAt_base_le hc S V c hSV hcV) ?_
  rintro _ ⟨i, rfl⟩
  exact haV i

omit [CharZero (VF M)] in
private theorem pairBase_settingAt_le {p n : ℕ} (V : PaperBase M)
    (c : Fin p → VF M) (y x : Fin n → VF M)
    (hSV : S.base ≤ V.base) (hcV : ∀ j, (c j).val ∈ V.base)
    (hyV : ∀ i, (y i).val ∈ V.base) (hxV : ∀ i, (x i).val ∈ V.base) :
    Bounded.pairBase ((settingAt hc S c).C.base : Set M) y x ⊆ (V.base : Set M) :=
  Set.union_subset (adjoinPt_settingAt_le hc S V c y hSV hcV hyV)
    (adjoinPt_settingAt_le hc S V c x hSV hcV hxV)

omit [CharZero (VF M)] in
private theorem signedRep_value {T : Setting M} {n r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (X : (i : Fin r) → DiamondCategory.VFObject (T.C.base : Set M) (n + k i))
    (a : Fin n → VF M) :
    Setting.Fun.value T (Quotient.mk _ (signedRep k ε X)) a =
      ∑ i, (ε i : KRC T.hc (Bounded.adjoinPt (T.C.base : Set M) a)) *
        Bounded.valueAt T.hc (ModelValueGroup M) (X i) a :=
  signedRep_sum k ε X hε (fun W => Bounded.valueAt T.hc (ModelValueGroup M) W.2 a)

omit [CharZero (VF M)] in
private theorem KRCFamily.RepresentsAt.neg {p n : ℕ} {H : KRCFamily p n}
    {c : Fin p → VF M} {T : Setting M} {f : T.Fun n}
    (hH : H.RepresentsAt hc ϖ c T f) : H.neg.RepresentsAt hc ϖ c T (-f) := by
  obtain ⟨X, hXrep, hXreal⟩ := hH
  refine ⟨X, ?_, hXreal⟩
  refine Setting.Fun.ext fun a => ?_
  rw [Setting.Fun.value_neg, ← hXrep, signedRep_value _ _ H.neg.hε, signedRep_value _ _ H.hε]
  simp only [KRCFamily.neg, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

omit [CharZero (VF M)] in
private theorem KRCFamily.RepresentsAt.add {p n : ℕ} {H G : KRCFamily p n}
    {c : Fin p → VF M} {T : Setting M} {f g : T.Fun n}
    (hH : H.RepresentsAt hc ϖ c T f) (hG : G.RepresentsAt hc ϖ c T g) :
    (H.add G).RepresentsAt hc ϖ c T (f + g) := by
  obtain ⟨X, hXrep, hXreal⟩ := hH
  obtain ⟨Y, hYrep, hYreal⟩ := hG
  let Z0 : (s : Fin H.r ⊕ Fin G.r) → DiamondCategory.VFObject (T.C.base : Set M) (n + Sum.elim H.k G.k s) :=
    Sum.rec (motive := fun s => DiamondCategory.VFObject (T.C.base : Set M) (n + Sum.elim H.k G.k s)) X Y
  let Z : (j : Fin (H.add G).r) → DiamondCategory.VFObject (T.C.base : Set M) (n + (H.add G).k j) :=
    fun j => Z0 (finSumFinEquiv.symm j)
  refine ⟨Z, ?_, ?_⟩
  · refine Setting.Fun.ext fun a => ?_
    rw [Setting.Fun.value_add, ← hXrep, ← hYrep,
      signedRep_value _ _ (H.add G).hε, signedRep_value _ _ H.hε, signedRep_value _ _ G.hε]
    exact sum_finSumEquiv_dep (f := fun s =>
      ((Sum.elim H.ε G.ε s : ℤ) : KRC T.hc (Bounded.adjoinPt (T.C.base : Set M) a)) *
        Bounded.valueAt T.hc (ModelValueGroup M) (Z0 s) a)
  · intro j C hC
    have hZ0 (s : Fin H.r ⊕ Fin G.r) :
        (KRCFamily.addCode H G s).RealizesIn hc C.base ϖ (vfAssign c)
          (Corollary727.forgetMVF C hc (Bounded.extObj hC (Z0 s))) := by
      cases s with
      | inl i => exact hXreal i C hC
      | inr i => exact hYreal i C hC
    exact hZ0 (finSumFinEquiv.symm j)

omit [CharZero (VF M)] in
private theorem KRCFamily.RepresentsAt.mul {p n : ℕ} {H G : KRCFamily p n}
    {c : Fin p → VF M} {T : Setting M} {f g : T.Fun n}
    (hH : H.RepresentsAt hc ϖ c T f) (hG : G.RepresentsAt hc ϖ c T g) :
    (H.mul G).RepresentsAt hc ϖ c T (f * g) := by
  obtain ⟨X, hXrep, hXreal⟩ := hH
  obtain ⟨Y, hYrep, hYreal⟩ := hG
  let Z : (idx : Fin (H.mul G).r) → DiamondCategory.VFObject (T.C.base : Set M) (n + (H.mul G).k idx) :=
    fun idx => Bounded.fprod T.C.model00 T.hc T.C.uncountable T.C.saturated modelValued_compatible
      (X (finProdFinEquiv.symm idx).1) (Y (finProdFinEquiv.symm idx).2)
  refine ⟨Z, ?_, ?_⟩
  · refine Setting.Fun.ext fun a => ?_
    rw [Setting.Fun.value_mul, ← hXrep, ← hYrep,
      signedRep_value _ _ (H.mul G).hε, signedRep_value _ _ H.hε, signedRep_value _ _ G.hε]
    dsimp only [KRCFamily.mul, Z]
    rw [SchwartzFamiliesAux.sum_finProdFinEquiv (f := fun ij : Fin H.r × Fin G.r =>
      ((H.ε ij.1 * G.ε ij.2 : ℤ) : KRC T.hc (Bounded.adjoinPt (T.C.base : Set M) a)) *
        Bounded.valueAt T.hc (ModelValueGroup M)
          (Bounded.fprod T.C.model00 T.hc T.C.uncountable T.C.saturated modelValued_compatible
            (X ij.1) (Y ij.2)) a)]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Bounded.valueAt_fprod, Int.cast_mul]
    ring
  · intro idx C hC
    exact FamilyKRCAux.paramFprodCode_realizesIn hc ϖ T.C.model00 T.C.uncountable T.C.saturated
      c _ _ _ _ C hC (hXreal _ C hC) (hYreal _ C hC)

include hU hS in
private theorem KRCFamily.loc_eq_zero_of_representsAt_zero {p n : ℕ}
    (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (H : KRCFamily p n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) 0) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier,
      L.HoldsAt γ c Fin.elim0 → ∀ a : Fin n → L.carrier, H.loc L c a = 0 := by
  choose X hXrep hXreal using hH
  let β : LRVpt.Formula (Fin (p + n) ⊕ Fin 0) := γ.relabel (Sum.map (Fin.castAdd n) id)
  have hβ : β.IsQF := isQF_relabel hγ _
  have hβM (b : Fin (p + n) → VF M) (hb : Holds ϖ β (vfAssign b)) :
      Holds ϖ γ (vfAssign (b ∘ Fin.castAdd n)) := by
    rw [AffineAux.holds_relabel] at hb
    have he : vfAssign b ∘ Sum.map (Fin.castAdd n) id = vfAssign (b ∘ Fin.castAdd n) := by
      funext u; rcases u with j | j
      · rfl
      · exact j.elim0
    rwa [he] at hb
  let T (b : Fin (p + n) → VF M) : Set M :=
    Bounded.adjoinPt ((settingAt hc S (b ∘ Fin.castAdd n)).C.base : Set M) (b ∘ Fin.natAdd p)
  obtain ⟨N, hN⟩ := SchwartzFamiliesAux.bridge_fixed_base_codes' hc ϖ hU S hS β hβ
    H.k H.ε H.hε (fun i => paramFibreCode (H.code i))
    (fun i => paramFibreCode_isQF _ (H.qf i))
    T (fun V b hSV hb => adjoinPt_settingAt_le hc S V _ _ hSV (fun j => hb _) (fun j => hb _))
    (fun b hb i => Bounded.fibreObject (X (b ∘ Fin.castAdd n) (hβM b hb) i) (b ∘ Fin.natAdd p))
    (fun b hb i C hC => by
      have hbq : Fin.append (b ∘ Fin.castAdd n) (b ∘ Fin.natAdd p) = b :=
        Fin.append_castAdd_natAdd (f := b)
      have hvf : vfAssign b = vfAssign (Fin.append (b ∘ Fin.castAdd n) (b ∘ Fin.natAdd p)) :=
        congrArg vfAssign hbq.symm
      rw [hvf]
      exact SchwartzFamiliesAux.paramFibreCode_realizesIn' hc ϖ
        (b ∘ Fin.castAdd n) (b ∘ Fin.natAdd p) (X (b ∘ Fin.castAdd n) (hβM b hb) i)
        (H.code i) C hC (hXreal (b ∘ Fin.castAdd n) (hβM b hb) i C ((Bounded.subset_adjoinPt _ _).trans hC)))
    (fun b hb => by
      have h0 := congrArg (fun fn => Setting.Fun.value (settingAt hc S (b ∘ Fin.castAdd n)) fn (b ∘ Fin.natAdd p))
        (hXrep (b ∘ Fin.castAdd n) (hβM b hb))
      rw [Setting.Fun.value_zero, signedRep_value _ _ H.hε] at h0
      exact h0)
  refine ⟨N, fun L hL c hcL a => ?_⟩
  have hβL : L.HoldsAt β (Fin.append c a) Fin.elim0 := by
    change Holds L.pt (γ.relabel (Sum.map (Fin.castAdd n) id)) (L.assign (Fin.append c a) Fin.elim0)
    rw [AffineAux.holds_relabel]
    have he : L.assign (Fin.append c a) Fin.elim0 ∘ Sum.map (Fin.castAdd n) id = L.assign c Fin.elim0 := by
      funext u; rcases u with j | j
      · simp [PointedLocalField.assign, mixedAssign, Fin.append_left]
      · exact j.elim0
    rwa [he]
  simpa only [KRCFamily.loc, mul_assoc] using (hN L hL (Fin.append c a) hβL).2

private theorem castVFCode_eq_reindexParamCode {p a b : ℕ} (h : a = b) (c : VFCode p 0 a) :
    castVFCode h c = reindexParamCode h c := by
  subst h
  rfl

omit [CharZero (VF M)] in
private theorem castVFCode_realizesIn {T : Set M} {p a b : ℕ} (h : a = b)
    (X : DiamondCategory.VFObject T a) (code : VFCode p 0 a) (c : Fin p → VF M)
    (C : DiamondIntegral.Section3.GammaGroundContext M) (hC : T ⊆ (C.real : Set M))
    (hX : code.RealizesIn hc C.base ϖ (vfAssign c)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC X))) :
    (castVFCode h code).RealizesIn hc C.base ϖ (vfAssign c)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (h ▸ X))) := by
  subst h
  exact hX

include hU hS in
/-- **Corollary 3.4 (1) for families, independence**: two definable families of representatives of the same family
of functions have the same local values for `p_L` large, uniformly in `c ∈ C(L)` and `a`. -/
theorem corollary_3_4_1_family_indep {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin p → VF M) → (settingAt hc S c).Fun n) (H H' : KRCFamily p n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c))
    (hH' : ∀ c, Holds ϖ γ (vfAssign c) → H'.RepresentsAt hc ϖ c (settingAt hc S c) (f c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
      ∀ a : Fin n → L.carrier, H.loc L c a = H'.loc L c a := by
  obtain ⟨N, hN⟩ := KRCFamily.loc_eq_zero_of_representsAt_zero hc ϖ hU S hS γ hγ (H.add H'.neg)
    (fun c hcγ => by
      have h := KRCFamily.RepresentsAt.add hc ϖ (hH c hcγ) (KRCFamily.RepresentsAt.neg hc ϖ (hH' c hcγ))
      simpa only [add_neg_cancel] using h)
  refine ⟨N, fun L hL c hcL a => ?_⟩
  have h := hN L hL c hcL a
  rw [KRCFamily.add_loc, KRCFamily.neg_loc, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

include hU hS in
/-- **Corollary 3.4 (1) for families, the ring operations**: sums and products of families specialize to sums and
products, for `p_L` large, uniformly in `c` and `a`. -/
theorem corollary_3_4_1_family_ring {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (f g : (c : Fin p → VF M) → (settingAt hc S c).Fun n) (H G Hs Hm : KRCFamily p n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c))
    (hG : ∀ c, Holds ϖ γ (vfAssign c) → G.RepresentsAt hc ϖ c (settingAt hc S c) (g c))
    (hHs : ∀ c, Holds ϖ γ (vfAssign c) → Hs.RepresentsAt hc ϖ c (settingAt hc S c) (f c + g c))
    (hHm : ∀ c, Holds ϖ γ (vfAssign c) → Hm.RepresentsAt hc ϖ c (settingAt hc S c) (f c * g c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
      ∀ a : Fin n → L.carrier,
        Hs.loc L c a = H.loc L c a + G.loc L c a ∧ Hm.loc L c a = H.loc L c a * G.loc L c a := by
  obtain ⟨N₁, hN₁⟩ := corollary_3_4_1_family_indep hc ϖ hU S hS γ hγ (fun c => f c + g c)
    Hs (H.add G) hHs (fun c hcγ => KRCFamily.RepresentsAt.add hc ϖ (hH c hcγ) (hG c hcγ))
  obtain ⟨N₂, hN₂⟩ := corollary_3_4_1_family_indep hc ϖ hU S hS γ hγ (fun c => f c * g c)
    Hm (H.mul G) hHm (fun c hcγ => KRCFamily.RepresentsAt.mul hc ϖ (hH c hcγ) (hG c hcγ))
  refine ⟨max N₁ N₂, fun L hL c hcL a => ?_⟩
  obtain ⟨hL₁, hL₂⟩ := max_lt_iff.mp hL
  exact ⟨(hN₁ L hL₁ c hcL a).trans (H.add_loc G L c a),
    (hN₂ L hL₂ c hcL a).trans (H.mul_loc G L c a)⟩

include hU hS in
/-- **Corollary 3.4 (2) for families**: integrating the last `m` coordinates (and, for `n = 0`, the integral
`∫ f_c`) specializes to `∫_{L^m} f_{c,L}(a, y) dy`, for `p_L` large, uniformly in `c` and `a`. -/
theorem corollary_3_4_2_family {p n m : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (H : KRCFamily p (n + m))
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → ∃ f : (settingAt hc S c).Fun (n + m),
      H.RepresentsAt hc ϖ c (settingAt hc S c) f) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
      ∀ a : Fin n → L.carrier,
        H.pint.loc L c a = ∫ y, H.loc L c (Fin.append a y) ∂(dxMeasure L.carrier m) := by
  have hX' : ∀ c, Holds ϖ γ (vfAssign c) →
      ∃ X : (i : Fin H.r) → DiamondCategory.VFObject ((settingAt hc S c).C.base : Set M) ((n + m) + H.k i),
        ∀ (i : Fin H.r) (C : DiamondIntegral.Section3.GammaGroundContext M)
          (hC : ((settingAt hc S c).C.base : Set M) ⊆ (C.real : Set M)),
          (H.code i).RealizesIn hc C.base ϖ (vfAssign c)
            (Corollary727.forgetMVF C hc (Bounded.extObj hC (X i))) := fun c hcγ => by
    obtain ⟨_, X, _, hreal⟩ := hH c hcγ
    exact ⟨X, hreal⟩
  choose X hXreal using hX'
  have hfin1 (i : Fin H.r) :=
    SchwartzFamiliesAux.familyVolFinite_eventually hc ϖ hU S hS γ hγ (H.code i) (H.qf i)
      (fun c => ((settingAt hc S c).C.base : Set M))
      (fun V c hSV hcV => settingAt_base_le hc S V c hSV hcV)
      (fun c hcγ => X c hcγ i)
      (fun c hcγ C hC => hXreal c hcγ i C hC)
  choose N₁ hN₁ using hfin1
  have hfin2 (i : Fin H.r) :=
    SchwartzFamiliesAux.familyVolFinite_eventually hc ϖ hU S hS γ hγ
      (castVFCode (Nat.add_assoc n m (H.k i)) (H.code i))
      (castVFCode_isQF _ _ (H.qf i))
      (fun c => ((settingAt hc S c).C.base : Set M))
      (fun V c hSV hcV => settingAt_base_le hc S V c hSV hcV)
      (fun c hcγ => Nat.add_assoc n m (H.k i) ▸ X c hcγ i)
      (fun c hcγ C hC => castVFCode_realizesIn hc ϖ (Nat.add_assoc n m (H.k i))
        (X c hcγ i) (H.code i) c C hC (hXreal c hcγ i C hC))
  choose N₂ hN₂ using hfin2
  refine ⟨max (Finset.univ.sup N₁) (Finset.univ.sup N₂), fun L hL c hcL a => ?_⟩
  obtain ⟨hL₁, hL₂⟩ := max_lt_iff.mp hL
  have hfib (i : Fin H.r) (y : Fin m → L.carrier) :
      (paramFibreCode (H.code i)).volL L (Fin.append c (Fin.append a y)) Fin.elim0 < ⊤ :=
    hN₁ i L ((Finset.le_sup (f := N₁) (Finset.mem_univ i)).trans_lt hL₁) c hcL (Fin.append a y)
  have hpint (i : Fin H.r) :
      (paramFibreCode (reindexParamCode (Nat.add_assoc n m (H.k i)) (H.code i))).volL L
        (Fin.append c a) Fin.elim0 < ⊤ := by
    rw [← castVFCode_eq_reindexParamCode]
    exact hN₂ i L ((Finset.le_sup (f := N₂) (Finset.mem_univ i)).trans_lt hL₂) c hcL a
  have hint := integral_paramFibre_signedPint H.k H.ε H.code H.qf L c a hfib hpint
  change (∑ i, (H.ε i : ℝ) * qInvSqrt L.carrier ^ (m + H.k i) *
      ((paramFibreCode (castVFCode (Nat.add_assoc n m (H.k i)) (H.code i))).volL L
        (Fin.append c a) Fin.elim0).toReal) = _
  simp_rw [castVFCode_eq_reindexParamCode]
  exact hint.symm

include hU hS in
/-- **Corollary 3.4 (3) for families**: for affine maps `φ_c(x) = M(c) x + w(c)` with coefficients definable over
`𝕊_ϖ⟨c⟩` (given by quantifier-free graphs `μ_{ij}`, `ν_j`, with local functions `M_L(c)`, `w_L(c)` defined by the same
graphs for `p_L` large), a family `H'` of representatives of `f_c ∘ φ_c⁻¹` specializes to `f_{c,L} ∘ φ_{c,L}⁻¹`. -/
theorem corollary_3_4_3_family {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (Mat : (c : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M)) (w : (c : Fin p → VF M) → Fin n → VF M)
    (hMat : ∀ c i j, ((Mat c) i j).val ∈ ((settingAt hc S c).C.base : Set M))
    (hw : ∀ c j, (w c j).val ∈ ((settingAt hc S c).C.base : Set M)) (hdet : ∀ c, (Mat c).det ≠ 0)
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)) (ν : Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (hμq : ∀ i j, (μ i j).IsQF) (hνq : ∀ j, (ν j).IsQF)
    (hμ : ∀ c, Holds ϖ γ (vfAssign c) → ∀ i j (z : VF M),
      Holds ϖ (μ i j) (vfAssign (Fin.snoc c z)) ↔ z = Mat c i j)
    (hν : ∀ c, Holds ϖ γ (vfAssign c) → ∀ j (z : VF M), Holds ϖ (ν j) (vfAssign (Fin.snoc c z)) ↔ z = w c j)
    (ML : ∀ L : PointedLocalField, (Fin p → L.carrier) → Matrix (Fin n) (Fin n) L.carrier)
    (wL : ∀ L : PointedLocalField, (Fin p → L.carrier) → Fin n → L.carrier)
    (hML : ∀ᶠ L in largeP, ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 → ∀ i j (z : L.carrier),
      L.HoldsAt (μ i j) (Fin.snoc c z) Fin.elim0 ↔ z = ML L c i j)
    (hwL : ∀ᶠ L in largeP, ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 → ∀ j (z : L.carrier),
      L.HoldsAt (ν j) (Fin.snoc c z) Fin.elim0 ↔ z = wL L c j)
    (f : (c : Fin p → VF M) → (settingAt hc S c).Fun n) (H H' : KRCFamily p n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c))
    (hH' : ∀ c, Holds ϖ γ (vfAssign c) → H'.RepresentsAt hc ϖ c (settingAt hc S c)
      (Setting.Fun.affine (settingAt hc S c) (Mat c) (hMat c) (hdet c) (w c) (hw c) (f c))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
      ∀ x : Fin n → L.carrier, H'.loc L c (ML L c *ᵥ x + wL L c) = H.loc L c x := by
  choose X hXrep hXreal using hH
  choose X' hX'rep hX'real using hH'
  let P := FamilyKRCAux.affineParamDim p n
  let β := FamilyKRCAux.affineGuard γ μ ν
  have hβ : β.IsQF := FamilyKRCAux.affineGuard_isQF hγ hμq hνq
  let cOf (b : Fin P → VF M) : Fin p → VF M := b ∘ FamilyKRCAux.idxC
  let xOf (b : Fin P → VF M) : Fin n → VF M := b ∘ FamilyKRCAux.idxX
  let yOf (b : Fin P → VF M) : Fin n → VF M := b ∘ FamilyKRCAux.idxY
  let T (b : Fin P → VF M) : Set M :=
    Bounded.pairBase ((settingAt hc S (cOf b)).C.base : Set M) (yOf b) (xOf b)
  let e : Fin H'.r ⊕ Fin H.r ≃ Fin (H'.r + H.r) := finSumFinEquiv
  let k : Fin (H'.r + H.r) → ℕ := fun idx => Sum.elim H'.k H.k (e.symm idx)
  let ε : Fin (H'.r + H.r) → ℤ := fun idx => Sum.elim H'.ε (fun j => -H.ε j) (e.symm idx)
  have hε (idx : Fin (H'.r + H.r)) : ε idx = 1 ∨ ε idx = -1 := by
    dsimp only [ε]
    cases e.symm idx with
    | inl i => exact H'.hε i
    | inr j => rcases H.hε j with h | h <;> simp [h]
  let selCY : Fin (p + n) → Fin P := Fin.append FamilyKRCAux.idxC FamilyKRCAux.idxY
  let selCX : Fin (p + n) → Fin P := Fin.append FamilyKRCAux.idxC FamilyKRCAux.idxX
  let A0 : (s : Fin H'.r ⊕ Fin H.r) → VFCode P 0 (Sum.elim H'.k H.k s) :=
    Sum.rec (motive := fun s => VFCode P 0 (Sum.elim H'.k H.k s))
      (fun i => SpecializingHK.PaperII.Section5.CertificateCodes.relabelParams
        (paramFibreCode (H'.code i)) (Sum.map selCY id))
      (fun j => SpecializingHK.PaperII.Section5.CertificateCodes.relabelParams
        (paramFibreCode (H.code j)) (Sum.map selCX id))
  let A : (idx : Fin (H'.r + H.r)) → VFCode P 0 (k idx) := fun idx => A0 (e.symm idx)
  have hA0 (s : Fin H'.r ⊕ Fin H.r) : (A0 s).IsQF := by
    cases s with
    | inl i =>
      exact SpecializingHK.PaperII.Section5.CertificateCodes.relabelParams_qf
        (paramFibreCode_isQF _ (H'.qf i)) _
    | inr j =>
      exact SpecializingHK.PaperII.Section5.CertificateCodes.relabelParams_qf
        (paramFibreCode_isQF _ (H.qf j)) _
  have hA (idx : Fin (H'.r + H.r)) : (A idx).IsQF := hA0 (e.symm idx)
  let D0 (b : Fin P → VF M) (hb : Holds ϖ β (vfAssign b)) :
      (s : Fin H'.r ⊕ Fin H.r) → DiamondCategory.VFObject (T b) (Sum.elim H'.k H.k s) :=
    Sum.rec (motive := fun s => DiamondCategory.VFObject (T b) (Sum.elim H'.k H.k s))
      (fun i => Bounded.extObj (Bounded.subset_pairBase_left _ (yOf b) (xOf b))
        (Bounded.fibreObject (X' (cOf b) ((FamilyKRCAux.holds_affineGuard_ambient ϖ γ μ ν b).mp hb).1 i) (yOf b)))
      (fun j => Bounded.extObj (Bounded.subset_pairBase_right _ (yOf b) (xOf b))
        (Bounded.fibreObject (X (cOf b) ((FamilyKRCAux.holds_affineGuard_ambient ϖ γ μ ν b).mp hb).1 j) (xOf b)))
  let D (b : Fin P → VF M) (hb : Holds ϖ β (vfAssign b)) (idx : Fin (H'.r + H.r)) :
      DiamondCategory.VFObject (T b) (k idx) := D0 b hb (e.symm idx)
  have hD0 (b : Fin P → VF M) (hb : Holds ϖ β (vfAssign b)) (s : Fin H'.r ⊕ Fin H.r)
      (C : DiamondIntegral.Section3.GammaGroundContext M) (hC : T b ⊆ (C.real : Set M)) :
      (A0 s).RealizesIn hc C.base ϖ (vfAssign b)
        (Corollary727.forgetMVF C hc (Bounded.extObj hC (D0 b hb s))) := by
    cases s with
    | inl i =>
      apply SchwartzFamiliesAux.relabelParams_realizesIn'
      have hsel : vfAssign b ∘ Sum.map selCY id = vfAssign (Fin.append (cOf b) (yOf b)) := by
        funext u; rcases u with u | u
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) u <;>
            simp [selCY, cOf, yOf, vfAssign]
        · exact u.elim0
      rw [hsel, Bounded.extObj_comp]
      apply SchwartzFamiliesAux.paramFibreCode_realizesIn'
      exact hX'real (cOf b) ((FamilyKRCAux.holds_affineGuard_ambient ϖ γ μ ν b).mp hb).1 i C
        (((Bounded.subset_adjoinPt _ _).trans (Bounded.subset_pairBase_left _ _ _)).trans hC)
    | inr j =>
      apply SchwartzFamiliesAux.relabelParams_realizesIn'
      have hsel : vfAssign b ∘ Sum.map selCX id = vfAssign (Fin.append (cOf b) (xOf b)) := by
        funext u; rcases u with u | u
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) u <;>
            simp [selCX, cOf, xOf, vfAssign]
        · exact u.elim0
      rw [hsel, Bounded.extObj_comp]
      apply SchwartzFamiliesAux.paramFibreCode_realizesIn'
      exact hXreal (cOf b) ((FamilyKRCAux.holds_affineGuard_ambient ϖ γ μ ν b).mp hb).1 j C
        (((Bounded.subset_adjoinPt _ _).trans (Bounded.subset_pairBase_right _ _ _)).trans hC)
  obtain ⟨N₁, hN₁⟩ := SchwartzFamiliesAux.bridge_fixed_base_codes' hc ϖ hU S hS β hβ k ε hε A hA T
    (fun V b hSV hb => pairBase_settingAt_le hc S V (cOf b) (yOf b) (xOf b) hSV
      (fun j => hb _) (fun j => hb _) (fun j => hb _))
    D
    (fun b hb idx C hC => hD0 b hb (e.symm idx) C hC)
    (fun b hb => by
      obtain ⟨hcγ, hμb, hνb, hyb⟩ := (FamilyKRCAux.holds_affineGuard_ambient ϖ γ μ ν b).mp hb
      have hMatEq : (Matrix.of fun i j => b (FamilyKRCAux.idxA i j)) = Mat (cOf b) := by
        ext i j
        exact (hμ (cOf b) hcγ i j _).mp (hμb i j)
      have hwEq : (b ∘ FamilyKRCAux.idxW) = w (cOf b) := by
        funext j
        exact (hν (cOf b) hcγ j _).mp (hνb j)
      have hxy : Mat (cOf b) *ᵥ xOf b + w (cOf b) = yOf b := by
        rw [← hMatEq, ← hwEq, ← hyb]
      have haff := Setting.Fun.affine_value (S := settingAt hc S (cOf b))
        (Mat (cOf b)) (hMat (cOf b)) (hdet (cOf b)) (w (cOf b)) (hw (cOf b))
        (f (cOf b)) (xOf b) (yOf b) hxy
      rw [← hX'rep (cOf b) hcγ, ← hXrep (cOf b) hcγ,
        signedRep_value _ _ H'.hε, signedRep_value _ _ H.hε] at haff
      simp only [map_sum, map_mul, map_intCast, Bounded.valueAt,
        Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls] at haff
      dsimp only [ε, D, k, e]
      rw [sum_finSumEquiv_dep (f := fun s =>
        ((Sum.elim H'.ε (fun j => -H.ε j) s : ℤ) : KRC hc (T b)) *
          Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D0 b hb s)))]
      simp only [D0, Sum.elim_inl, Sum.elim_inr, Int.cast_neg, neg_mul,
        Finset.sum_neg_distrib, ← sub_eq_add_neg]
      exact sub_eq_zero.mpr haff)
  obtain ⟨N_ML, hN_ML⟩ := (eventually_largeP_iff _).mp hML
  obtain ⟨N_wL, hN_wL⟩ := (eventually_largeP_iff _).mp hwL
  refine ⟨max N₁ (max N_ML N_wL), fun L hL c hcL x => ?_⟩
  obtain ⟨hL₁, hL'⟩ := max_lt_iff.mp hL
  obtain ⟨hL_ML, hL_wL⟩ := max_lt_iff.mp hL'
  let y : Fin n → L.carrier := ML L c *ᵥ x + wL L c
  let b : Fin P → L.carrier := FamilyKRCAux.packAffine c x y (ML L c) (wL L c)
  have hbL : L.HoldsAt β b Fin.elim0 := by
    refine (FamilyKRCAux.holds_affineGuard_local L γ μ ν b).mpr ⟨?_, ?_, ?_, ?_⟩
    · rwa [FamilyKRCAux.packAffine_idxC]
    · intro i j
      rw [FamilyKRCAux.packAffine_idxC]
      have hAij : b (FamilyKRCAux.idxA i j) = ML L c i j :=
        FamilyKRCAux.packAffine_idxA c x y (ML L c) (wL L c) i j
      rw [hAij]
      exact (hN_ML L hL_ML c hcL i j (ML L c i j)).mpr rfl
    · intro j
      rw [FamilyKRCAux.packAffine_idxC]
      have hWj : b (FamilyKRCAux.idxW j) = wL L c j :=
        congrFun (FamilyKRCAux.packAffine_idxW c x y (ML L c) (wL L c)) j
      rw [hWj]
      exact (hN_wL L hL_wL c hcL j (wL L c j)).mpr rfl
    · rw [FamilyKRCAux.packAffine_idxY, FamilyKRCAux.packAffine_idxX, FamilyKRCAux.packAffine_idxW]
      have hM : (Matrix.of fun i j => b (FamilyKRCAux.idxA i j)) = ML L c := by
        ext i j; exact FamilyKRCAux.packAffine_idxA c x y (ML L c) (wL L c) i j
      rw [hM]
  have hid := (hN₁ L hL₁ b hbL).2
  simp only [mul_assoc] at hid
  dsimp only [ε, k, A, e] at hid
  rw [sum_finSumEquiv_dep (f := fun s =>
    ((Sum.elim H'.ε (fun j => -H.ε j) s : ℤ) : ℝ) *
      (qInvSqrt L.carrier ^ (Sum.elim H'.k H.k s) * ((A0 s).volL L b Fin.elim0).toReal))] at hid
  simp only [Sum.elim_inl, Sum.elim_inr, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg] at hid
  have hvolY (i : Fin H'.r) :
      (A0 (Sum.inl i)).volL L b Fin.elim0 =
        (paramFibreCode (H'.code i)).volL L (Fin.append c y) Fin.elim0 := by
    apply SpecializingHK.PaperII.Section5.CertificateCodes.relabelParams_vol
    funext u; rcases u with u | u
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · simp [selCY, b, PointedLocalField.assign, mixedAssign, FamilyKRCAux.packAffine, FamilyKRCAux.idxC]
      · simp [selCY, b, PointedLocalField.assign, mixedAssign, FamilyKRCAux.packAffine, FamilyKRCAux.idxY]
    · exact u.elim0
  have hvolX (j : Fin H.r) :
      (A0 (Sum.inr j)).volL L b Fin.elim0 =
        (paramFibreCode (H.code j)).volL L (Fin.append c x) Fin.elim0 := by
    apply SpecializingHK.PaperII.Section5.CertificateCodes.relabelParams_vol
    funext u; rcases u with u | u
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) u
      · simp [selCX, b, PointedLocalField.assign, mixedAssign, FamilyKRCAux.packAffine, FamilyKRCAux.idxC]
      · simp [selCX, b, PointedLocalField.assign, mixedAssign, FamilyKRCAux.packAffine, FamilyKRCAux.idxX]
    · exact u.elim0
  simp only [hvolY, hvolX] at hid
  change H'.loc L c y = H.loc L c x
  unfold KRCFamily.loc
  simp only [mul_assoc]
  exact sub_eq_zero.mp hid

end Pointed

end SpecializingHK.PaperIII.Section3
