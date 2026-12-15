import SpecializingHK.PaperIII.Section3.Spec31

/-!
# Parameter-free codes for discs of rational radius and weighted points

Helpers for `Spec32.lean` (Paper III, Proposition 3.2):
* `RV` power terms in `LRV` and `LRVpt`, and their semantics in models of `ACVF` and in local fields;
* `gammaNamed_ratRadius_aux`: any `δ ∈ Γ` with `δ ^ s = v(ϖ) ^ r` (`s ≥ 1`) is `Bounded.GammaNamed`
  over `𝕊_ϖ`;
* `codeOpenDisc r s`, `codeClosedDisc r s`, `codePtZPow m`: parameter-free quantifier-free `VFCode`s
  realizing `openDiscObject`, `closedDiscObject` (for `δ ^ s = v(ϖ) ^ r`) and `ptObj` (for
  `γ = v(ϖ) ^ m`), together with their local volumes `volL`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory ValuativeRel
open scoped ENNReal Pointwise
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

/-! ### `LRV` power terms and `Gamma` order lemmas -/

section LRVTerms

private def lrvOne {α : Type} : LRV.Term α := Term.func Fn.rvOne Fin.elim0
private def lrvZero {α : Type} : LRV.Term α := Term.func Fn.rvZero Fin.elim0
private def lrvMul {α : Type} (a b : LRV.Term α) : LRV.Term α := Term.func Fn.rvMul ![a, b]

private def lrvPow {α : Type} (a : LRV.Term α) : ℕ → LRV.Term α
  | 0 => lrvOne
  | n + 1 => lrvMul (lrvPow a n) a

private def lrvLe {α : Type} (a b : LRV.Term α) : LRV.Formula α :=
  Relations.formula₂ Rel.rvLe a b

private def lrvMemRV {α : Type} (a : LRV.Term α) : LRV.Formula α :=
  Relations.formula₁ Rel.memRV a

private theorem realize_lrvOne {K α : Type} [LRV.Structure K] (z : α → K) :
    (lrvOne : LRV.Term α).realize z = iRVOne := by
  change Structure.funMap (L := LRV) Fn.rvOne _ = Structure.funMap (L := LRV) Fn.rvOne _
  congr
  funext i
  exact i.elim0

private theorem realize_lrvZero {K α : Type} [LRV.Structure K] (z : α → K) :
    (lrvZero : LRV.Term α).realize z = iRVZero := by
  change Structure.funMap (L := LRV) Fn.rvZero _ = Structure.funMap (L := LRV) Fn.rvZero _
  congr
  funext i
  exact i.elim0

private theorem realize_lrvMul {K α : Type} [LRV.Structure K] (a b : LRV.Term α) (z : α → K) :
    (lrvMul a b).realize z = iRVMul (a.realize z) (b.realize z) :=
  Term.realize_functions_apply₂ (L := LRV) (f := Fn.rvMul) (t₁ := a) (t₂ := b) (v := z)

private theorem realize_lrvLe {K α : Type} [LRV.Structure K] (a b : LRV.Term α) (z : α → K) :
    (lrvLe a b).Realize z ↔ iLe (a.realize z) (b.realize z) :=
  Formula.realize_rel₂ (L := LRV) (R := Rel.rvLe) (t₁ := a) (t₂ := b) (v := z)

private theorem realize_lrvMemRV {K α : Type} [LRV.Structure K] (a : LRV.Term α) (z : α → K) :
    (lrvMemRV a).Realize z ↔ iRV (a.realize z) :=
  Formula.realize_rel₁ (L := LRV) (R := Rel.memRV) (t := a) (v := z)

private theorem realize_lrvPow {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (a : LRV.Term α) (z : α → M) (u : CanonicalRV.RVSort M) (hu : a.realize z = u.val) :
    ∀ n : ℕ, (lrvPow a n).realize z = (u ^ n).val
  | 0 => by rw [lrvPow, realize_lrvOne, pow_zero, RVOperations.one_val]
  | n + 1 => by
      rw [lrvPow, realize_lrvMul, realize_lrvPow a z u hu n, hu, pow_succ, RVOperations.mul_val]

end LRVTerms

section GammaPower

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

theorem gamma_val_pow (g : Gamma M) : ∀ n : ℕ, (g ^ n).val = g.val ^ n
  | 0 => by rw [pow_zero, pow_zero]; rfl
  | n + 1 => by rw [pow_succ, pow_succ, Values.gamma_val_mul, gamma_val_pow g n]

theorem gamma_val_zpow (g : Gamma M) (r : ℤ) : (g ^ r).val = g.val ^ r := by
  cases r with
  | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]
      exact gamma_val_pow g n
  | negSucc n =>
      rw [zpow_negSucc, zpow_negSucc, Values.gamma_val_inv, gamma_val_pow g (n + 1)]

theorem gamma_pow_strictMono {s : ℕ} (hs : 1 ≤ s) {a b : Gamma M} (h : a < b) :
    a ^ s < b ^ s := by
  have mul_lt_right : ∀ x y c : Gamma M, x < y → x * c < y * c := fun x y c hxy =>
    lt_of_le_of_ne (mul_le_mul_left hxy.le c) (fun he => hxy.ne (mul_right_cancel he))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
  clear hs
  induction n with
  | zero => simpa using h
  | succ n ih =>
      rw [pow_succ a (n + 1), pow_succ b (n + 1)]
      exact lt_of_lt_of_le (mul_lt_right _ _ _ ih) (mul_le_mul_right h.le (b ^ (n + 1)))

theorem gamma_pow_le_iff {s : ℕ} (hs : 1 ≤ s) (a b : Gamma M) :
    a ^ s ≤ b ^ s ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    exact (not_le_of_gt (gamma_pow_strictMono hs (lt_of_not_ge hlt))) h
  · intro h
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact (gamma_pow_strictMono hs hlt).le
    · exact le_rfl

theorem gamma_pow_lt_iff {s : ℕ} (hs : 1 ≤ s) (a b : Gamma M) :
    a ^ s < b ^ s ↔ a < b := by
  rw [← not_le, ← not_le, gamma_pow_le_iff hs]

theorem gamma_pow_eq_iff {s : ℕ} (hs : 1 ≤ s) (a b : Gamma M) :
    a ^ s = b ^ s ↔ a = b := by
  rw [le_antisymm_iff, le_antisymm_iff, gamma_pow_le_iff hs, gamma_pow_le_iff hs]

private theorem rv_zpow_mem_substructure (T : LRV.Substructure M) {u : CanonicalRV.RVSort M}
    (hu : u.val ∈ (T : Set M)) (r : ℤ) : (u ^ r).val ∈ (T : Set M) := by
  have h1 : (1 : CanonicalRV.RVSort M).val ∈ (T : Set M) := by
    rw [RVOperations.one_val]
    exact T.fun_mem Fn.rvOne Fin.elim0 (fun i => i.elim0)
  have hmul : ∀ x y : CanonicalRV.RVSort M, x.val ∈ (T : Set M) → y.val ∈ (T : Set M) →
      (x * y).val ∈ (T : Set M) := fun x y hx hy => by
    rw [RVOperations.mul_val]
    exact T.fun_mem Fn.rvMul ![x.val, y.val] (fun i => by fin_cases i <;> assumption)
  have hinv : ∀ x : CanonicalRV.RVSort M, x.val ∈ (T : Set M) → (x⁻¹).val ∈ (T : Set M) :=
    fun x hx => by
      rw [RVOperations.inv_val]
      exact T.fun_mem Fn.rvInv ![x.val] (fun i => by fin_cases i; exact hx)
  have hpow : ∀ n : ℕ, (u ^ n).val ∈ (T : Set M) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact h1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hu
  cases r with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow n
  | negSucc n => rw [zpow_negSucc]; exact hinv _ (hpow (n + 1))

private theorem vrv_rv_zpow (ϖv : VF M) (hϖ0 : ϖv ≠ 0) (r : ℤ) :
    Values.vrv ((DiamondIntegral.Section2.rv M ϖv) ^ r) = (finiteValue ϖv hϖ0 ^ r).val := by
  change RVOperations.vrvHom ((DiamondIntegral.Section2.rv M ϖv) ^ r) = _
  rw [map_zpow₀, gamma_val_zpow]
  rfl

/-- Any `δ ∈ Γ` with `δ ^ s = v(ϖ) ^ r` (`s ≥ 1`) is named over `𝕊_ϖ`. -/
theorem gammaNamed_ratRadius_aux (hc : CanonicalStructure.IsCanonical (M := M))
    (ϖ : M) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    (ϖv : VF M) (hϖv : ϖv.val = ϖ) (hϖ0 : ϖv ≠ 0)
    (r : ℤ) (s : ℕ) (hs : 1 ≤ s) (δ : Gamma M)
    (hδ : δ ^ (s : ℤ) = finiteValue ϖv hϖ0 ^ r) :
    Bounded.GammaNamed (S.base : Set M) δ := by
  unfold Bounded.GammaNamed
  have hϖS : ϖv.val ∈ (S.base : Set M) := by
    rw [hϖv, hS]
    exact subset_definableClosure {ϖ} rfl
  have hrvS : (DiamondIntegral.Section2.rv M ϖv).val ∈ (S.base : Set M) :=
    S.base.fun_mem Fn.rvMap ![ϖv.val] (fun i => by fin_cases i; exact hϖS)
  let c : CanonicalRV.RVSort M := (DiamondIntegral.Section2.rv M ϖv) ^ r
  have hcS : c.val ∈ (S.base : Set M) := rv_zpow_mem_substructure S.base hrvS r
  have hvc : Values.vrv c = (δ ^ s).val := by
    dsimp only [c]
    rw [vrv_rv_zpow ϖv hϖ0 r, ← hδ, zpow_natCast]
  let φ : LRV.Formula (Fin 2) :=
    (lrvMemRV (Term.var 0) ⊓ ∼((Term.var 0).equal lrvZero)) ⊓
      (lrvLe (lrvPow (Term.var 0) s) (Term.var 1) ⊓ lrvLe (Term.var 1) (lrvPow (Term.var 0) s))
  have hφ : (S.base : Set M).Definable LRV {w : Fin 2 → M | φ.Realize w} :=
    (Set.empty_definable_iff.mpr ⟨φ, rfl⟩).mono (Set.empty_subset _)
  have hmap : (S.base : Set M).DefinableMap LRV (fun z : Fin 1 → M => ![z 0, c.val]) := by
    intro i
    fin_cases i
    · exact Set.DefinableFun.proj LRV
    · exact LRV.definableFun_const _ hcS
  convert hφ.preimage_map hmap using 1
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ, Formula.realize_inf, Formula.realize_not,
    Formula.realize_equal, realize_lrvMemRV, realize_lrvZero, realize_lrvLe, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨hRV, h0, hmem⟩
    have hγ : Values.gammaOf ⟨z 0, hRV⟩ h0 = δ := hmem
    let u : CanonicalRV.RVSort M := ⟨z 0, hRV⟩
    have hpow : (lrvPow (Term.var 0) s).realize ![z 0, c.val] = (u ^ s).val :=
      realize_lrvPow (Term.var 0) ![z 0, c.val] u rfl s
    rw [hpow, ← Values.vrv_le_iff (u ^ s) c, ← Values.vrv_le_iff c (u ^ s)]
    have hvu : Values.vrv (u ^ s) = (δ ^ s).val := by
      change RVOperations.vrvHom (u ^ s) = _
      rw [map_pow, gamma_val_pow, ← hγ]
      rfl
    rw [hvu, hvc]
    exact ⟨⟨hRV, h0⟩, le_rfl, le_rfl⟩
  · rintro ⟨⟨hRV, h0⟩, hle1, hle2⟩
    let u : CanonicalRV.RVSort M := ⟨z 0, hRV⟩
    have hpow : (lrvPow (Term.var 0) s).realize ![z 0, c.val] = (u ^ s).val :=
      realize_lrvPow (Term.var 0) ![z 0, c.val] u rfl s
    rw [hpow, ← Values.vrv_le_iff (u ^ s) c] at hle1
    rw [hpow, ← Values.vrv_le_iff c (u ^ s)] at hle2
    have heq : Values.vrv (u ^ s) = Values.vrv c := le_antisymm hle1 hle2
    have hvu : Values.vrv (u ^ s) = (Values.gammaOf u h0 ^ s).val := by
      change RVOperations.vrvHom (u ^ s) = _
      rw [map_pow, gamma_val_pow]
      rfl
    rw [hvu, hvc] at heq
    exact ⟨hRV, h0, (gamma_pow_eq_iff hs (Values.gammaOf u h0) δ).mp (Subtype.ext heq)⟩

end GammaPower

/-! ### `LRVpt` power terms and parameter-free codes -/

section PtTerms

def ptRVMul {α : Type} (a b : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.rvMul) ![a, b]

def ptRVInv {α : Type} (a : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.rvInv) ![a]

def ptRVPow {α : Type} (a : LRVpt.Term α) : ℕ → LRVpt.Term α
  | 0 => PtTerm.rvOne
  | n + 1 => ptRVMul (ptRVPow a n) a

def ptRVZPow {α : Type} (a : LRVpt.Term α) : ℤ → LRVpt.Term α
  | Int.ofNat n => ptRVPow a n
  | Int.negSucc n => ptRVInv (ptRVPow a (n + 1))

private abbrev DiscVars := (Fin 0 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0)
private def discX : LRVpt.Term DiscVars := Term.var (Sum.inr (Sum.inl 0))

/-- Parameter-free quantifier-free code of `𝔬(0, δ)` where `δ ^ s = v(ϖ) ^ r`. -/
def codeOpenDisc (r : ℤ) (s : ℕ) : VFCode 0 0 1 where
  m := 0
  dom := ∼(PtTerm.le (ptRVPow (PtTerm.rv discX) s) (ptRVZPow (PtTerm.rv tPt) r))
  form := FormCode.zero

/-- Parameter-free quantifier-free code of `𝔠(0, δ)` where `δ ^ s = v(ϖ) ^ r`. -/
def codeClosedDisc (r : ℤ) (s : ℕ) : VFCode 0 0 1 where
  m := 0
  dom := PtTerm.le (ptRVZPow (PtTerm.rv tPt) r) (ptRVPow (PtTerm.rv discX) s)
  form := FormCode.zero

/-- Parameter-free quantifier-free code of the point with form `v(ϖ) ^ m`. -/
def codePtZPow (m : ℤ) : VFCode 0 0 0 where
  m := 0
  dom := ⊤
  form := ⟨1, fun _ => ⟨1, Nat.one_pos,
    Term.equal (Term.var (Sum.inr 0)) (ptRVZPow (PtTerm.rv tPt) m)⟩⟩

theorem codeOpenDisc_isQF (r : ℤ) (s : ℕ) : (codeOpenDisc r s).IsQF :=
  ⟨(BoundedFormula.IsAtomic.rel _ _).isQF.not, fun j => j.elim0⟩

theorem codeClosedDisc_isQF (r : ℤ) (s : ℕ) : (codeClosedDisc r s).IsQF :=
  ⟨(BoundedFormula.IsAtomic.rel _ _).isQF, fun j => j.elim0⟩

theorem codePtZPow_isQF (m : ℤ) : (codePtZPow m).IsQF :=
  ⟨BoundedFormula.IsQF.top, fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF⟩

section PtSemantics

variable {K α : Type} [LRV.Structure K] {ϖ : K} (z : α → PaperI.Section2.Pointed K ϖ)

private theorem realize_ptTPt :
    (tPt : LRVpt.Term α).realize (M := PaperI.Section2.Pointed K ϖ) z =
      PaperI.Section2.Pointed.mk ϖ ϖ := rfl

private theorem realize_ptRVOne :
    (PtTerm.rvOne : LRVpt.Term α).realize (M := PaperI.Section2.Pointed K ϖ) z =
      PaperI.Section2.Pointed.mk ϖ (iRVOne (M := K)) := by
  change Structure.funMap (L := LRV) Fn.rvOne _ = Structure.funMap (L := LRV) Fn.rvOne _
  congr
  funext i
  exact i.elim0

private theorem realize_ptRV (x : LRVpt.Term α) :
    (PtTerm.rv x).realize (M := PaperI.Section2.Pointed K ϖ) z =
      PaperI.Section2.Pointed.mk ϖ (iRv (x.realize (M := PaperI.Section2.Pointed K ϖ) z : K)) :=
  Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvMap) (t := x) (v := z)

private theorem realize_ptRVMul (a b : LRVpt.Term α) :
    (ptRVMul a b).realize (M := PaperI.Section2.Pointed K ϖ) z =
      PaperI.Section2.Pointed.mk ϖ
        (iRVMul (a.realize (M := PaperI.Section2.Pointed K ϖ) z : K)
          (b.realize (M := PaperI.Section2.Pointed K ϖ) z : K)) :=
  Term.realize_functions_apply₂ (L := LRVpt) (f := Sum.inl Fn.rvMul) (t₁ := a) (t₂ := b) (v := z)

private theorem realize_ptRVInv (a : LRVpt.Term α) :
    (ptRVInv a).realize (M := PaperI.Section2.Pointed K ϖ) z =
      PaperI.Section2.Pointed.mk ϖ
        (iRVInvFn (a.realize (M := PaperI.Section2.Pointed K ϖ) z : K)) :=
  Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvInv) (t := a) (v := z)

private theorem realize_ptLe (a b : LRVpt.Term α) :
    (PtTerm.le a b).Realize (M := PaperI.Section2.Pointed K ϖ) z ↔
      iLe (a.realize (M := PaperI.Section2.Pointed K ϖ) z : K)
        (b.realize (M := PaperI.Section2.Pointed K ϖ) z : K) :=
  Formula.realize_rel₂ (L := LRVpt) (R := Sum.inl Rel.rvLe) (t₁ := a) (t₂ := b) (v := z)

end PtSemantics

section ModelRealizes

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem realize_ptRVPow_model {α : Type} {ϖ : M} (z : α → PaperI.Section2.Pointed M ϖ)
    (a : LRVpt.Term α) (u : CanonicalRV.RVSort M)
    (hu : (a.realize (M := PaperI.Section2.Pointed M ϖ) z : M) = u.val) :
    ∀ n : ℕ, ((ptRVPow a n).realize (M := PaperI.Section2.Pointed M ϖ) z : M) = (u ^ n).val
  | 0 => by rw [ptRVPow, realize_ptRVOne, pow_zero, RVOperations.one_val]; rfl
  | n + 1 => by
      rw [ptRVPow, realize_ptRVMul]
      change iRVMul ((ptRVPow a n).realize (M := PaperI.Section2.Pointed M ϖ) z : M)
        (a.realize (M := PaperI.Section2.Pointed M ϖ) z : M) = (u ^ (n + 1)).val
      rw [realize_ptRVPow_model z a u hu n, hu, pow_succ, RVOperations.mul_val]

private theorem realize_ptRVZPow_model {α : Type} {ϖ : M} (z : α → PaperI.Section2.Pointed M ϖ)
    (a : LRVpt.Term α) (u : CanonicalRV.RVSort M)
    (hu : (a.realize (M := PaperI.Section2.Pointed M ϖ) z : M) = u.val) (r : ℤ) :
    ((ptRVZPow a r).realize (M := PaperI.Section2.Pointed M ϖ) z : M) = (u ^ r).val := by
  cases r with
  | ofNat n =>
      rw [ptRVZPow, Int.ofNat_eq_natCast, zpow_natCast]
      exact realize_ptRVPow_model z a u hu n
  | negSucc n =>
      rw [ptRVZPow, realize_ptRVInv]
      change iRVInvFn ((ptRVPow a (n + 1)).realize (M := PaperI.Section2.Pointed M ϖ) z : M) = _
      rw [realize_ptRVPow_model z a u hu (n + 1), zpow_negSucc, RVOperations.inv_val]

theorem codeOpenDisc_realizes (hc : CanonicalStructure.IsCanonical (M := M))
    (ϖ : M) (S : PaperBase M) (ϖv : VF M) (hϖv : ϖv.val = ϖ) (hϖ0 : ϖv ≠ 0)
    (r : ℤ) (s : ℕ) (hs : 1 ≤ s) (δ : Gamma M)
    (hδ : δ ^ (s : ℤ) = finiteValue ϖv hϖ0 ^ r)
    (hδN : Bounded.GammaNamed (S.base : Set M) δ) :
    (codeOpenDisc r s).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc (Bounded.openDiscObject hc hδN)) := by
  refine ⟨rfl, fun x t => ?_, fun _ => ⟨Fin.elim0, fun j => j.elim0,
    (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩
  change δ.val < vfValue (x 0) ↔
    Holds ϖ (∼(PtTerm.le (ptRVPow (PtTerm.rv discX) s) (ptRVZPow (PtTerm.rv tPt) r))) _
  unfold Holds
  rw [Formula.realize_not, realize_ptLe]
  have hxpow : ((ptRVPow (PtTerm.rv discX) s).realize
      (M := PaperI.Section2.Pointed M ϖ)
      (Sum.elim noParams (Sum.elim (fun i => (x i).val) (fun j => (t j).val))) : M) =
      ((DiamondIntegral.Section2.rv M (x 0)) ^ s).val :=
    realize_ptRVPow_model _ _ (DiamondIntegral.Section2.rv M (x 0)) (by
      rw [realize_ptRV]; rfl) s
  have hϖpow : ((ptRVZPow (PtTerm.rv tPt) r).realize
      (M := PaperI.Section2.Pointed M ϖ)
      (Sum.elim noParams (Sum.elim (fun i => (x i).val) (fun j => (t j).val))) : M) =
      ((DiamondIntegral.Section2.rv M ϖv) ^ r).val :=
    realize_ptRVZPow_model _ _ (DiamondIntegral.Section2.rv M ϖv) (by
      rw [realize_ptRV, realize_ptTPt]; exact congrArg iRv hϖv.symm) r
  rw [hxpow, hϖpow, ← Values.vrv_le_iff ((DiamondIntegral.Section2.rv M (x 0)) ^ s)
    ((DiamondIntegral.Section2.rv M ϖv) ^ r), not_le, vrv_rv_zpow ϖv hϖ0 r, ← hδ, zpow_natCast]
  change δ.val < vfValue (x 0) ↔
    (δ ^ s).val < RVOperations.vrvHom ((DiamondIntegral.Section2.rv M (x 0)) ^ s)
  rw [map_pow]
  change δ.val < vfValue (x 0) ↔ (δ ^ s).val < vfValue (x 0) ^ s
  by_cases hx : x 0 = 0
  · have hinf : vfValue (x 0) = Values.infinity :=
      (DiamondIntegral.Section2.vfValue_eq_infinity_iff (x 0)).mpr hx
    have hinf0 : vfValue (x 0) ^ s = Values.infinity := by
      rw [hinf, Values.infinity_eq_zero, zero_pow (by omega : s ≠ 0)]
    rw [hinf0, hinf]
    exact ⟨fun _ => lt_of_le_of_ne (Values.le_infinity _) (δ ^ s).property,
      fun _ => lt_of_le_of_ne (Values.le_infinity _) δ.property⟩
  · let γ : Gamma M := finiteValue (x 0) hx
    have hγ : vfValue (x 0) = γ.val := rfl
    rw [hγ, ← gamma_val_pow γ s]
    exact (gamma_pow_lt_iff hs δ γ).symm

theorem codeClosedDisc_realizes (hc : CanonicalStructure.IsCanonical (M := M))
    (ϖ : M) (S : PaperBase M) (ϖv : VF M) (hϖv : ϖv.val = ϖ) (hϖ0 : ϖv ≠ 0)
    (r : ℤ) (s : ℕ) (hs : 1 ≤ s) (δ : Gamma M)
    (hδ : δ ^ (s : ℤ) = finiteValue ϖv hϖ0 ^ r)
    (hδN : Bounded.GammaNamed (S.base : Set M) δ) :
    (codeClosedDisc r s).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc (Bounded.closedDiscObject hc hδN)) := by
  refine ⟨rfl, fun x t => ?_, fun _ => ⟨Fin.elim0, fun j => j.elim0,
    (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩
  change δ.val ≤ vfValue (x 0) ↔
    Holds ϖ (PtTerm.le (ptRVZPow (PtTerm.rv tPt) r) (ptRVPow (PtTerm.rv discX) s)) _
  unfold Holds
  rw [realize_ptLe]
  have hxpow : ((ptRVPow (PtTerm.rv discX) s).realize
      (M := PaperI.Section2.Pointed M ϖ)
      (Sum.elim noParams (Sum.elim (fun i => (x i).val) (fun j => (t j).val))) : M) =
      ((DiamondIntegral.Section2.rv M (x 0)) ^ s).val :=
    realize_ptRVPow_model _ _ (DiamondIntegral.Section2.rv M (x 0)) (by
      rw [realize_ptRV]; rfl) s
  have hϖpow : ((ptRVZPow (PtTerm.rv tPt) r).realize
      (M := PaperI.Section2.Pointed M ϖ)
      (Sum.elim noParams (Sum.elim (fun i => (x i).val) (fun j => (t j).val))) : M) =
      ((DiamondIntegral.Section2.rv M ϖv) ^ r).val :=
    realize_ptRVZPow_model _ _ (DiamondIntegral.Section2.rv M ϖv) (by
      rw [realize_ptRV, realize_ptTPt]; exact congrArg iRv hϖv.symm) r
  rw [hxpow, hϖpow, ← Values.vrv_le_iff ((DiamondIntegral.Section2.rv M ϖv) ^ r)
    ((DiamondIntegral.Section2.rv M (x 0)) ^ s), vrv_rv_zpow ϖv hϖ0 r, ← hδ, zpow_natCast]
  change δ.val ≤ vfValue (x 0) ↔
    (δ ^ s).val ≤ RVOperations.vrvHom ((DiamondIntegral.Section2.rv M (x 0)) ^ s)
  rw [map_pow]
  change δ.val ≤ vfValue (x 0) ↔ (δ ^ s).val ≤ vfValue (x 0) ^ s
  by_cases hx : x 0 = 0
  · have hinf : vfValue (x 0) = Values.infinity :=
      (DiamondIntegral.Section2.vfValue_eq_infinity_iff (x 0)).mpr hx
    have hinf0 : vfValue (x 0) ^ s = Values.infinity := by
      rw [hinf, Values.infinity_eq_zero, zero_pow (by omega : s ≠ 0)]
    rw [hinf0, hinf]
    exact ⟨fun _ => Values.le_infinity _, fun _ => Values.le_infinity _⟩
  · let γ : Gamma M := finiteValue (x 0) hx
    have hγ : vfValue (x 0) = γ.val := rfl
    rw [hγ, ← gamma_val_pow γ s]
    exact (gamma_pow_le_iff hs δ γ).symm

theorem codePtZPow_realizes (hc : CanonicalStructure.IsCanonical (M := M))
    (ϖ : M) (S : PaperBase M) (ϖv : VF M) (hϖv : ϖv.val = ϖ) (hϖ0 : ϖv ≠ 0)
    (m : ℤ) (hγ : Bounded.GammaNamed (S.base : Set M) (finiteValue ϖv hϖ0 ^ m)) :
    (codePtZPow m).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc (Bounded.ptObj hc hγ)) := by
  refine ⟨rfl, fun _ _ => ⟨fun _ => Formula.realize_top.mpr trivial, fun _ => Set.mem_univ _⟩,
    fun w => ?_⟩
  let r₀ := DiamondIntegral.Section2.rv M ϖv
  have hr₀ : r₀ ≠ 0 := (RVOperations.rv_ne_zero ϖv).mpr hϖ0
  have hr₀m : r₀ ^ m ≠ 0 := zpow_ne_zero m hr₀
  let t : DiamondIntegral.Section2.RV M :=
    ⟨r₀ ^ m, fun ht => hr₀m (ht.trans (Subtype.ext RVOperations.zero_val.symm))⟩
  let γ : Gamma M := finiteValue ϖv hϖ0 ^ m
  refine ⟨fun _ => γ, fun _ => ⟨t, fun t' _ => ?_, ?_⟩, ?_⟩
  · let assign : ((Fin 0 ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin 0)) ⊕ Fin 1 → PaperI.Section2.Pointed M ϖ :=
      Sum.elim (Sum.elim noParams (Sum.elim (fun i => (w.val.1 i).val)
        (fun j => (w.val.2 (Fin.cast rfl j)).val))) (fun _ => t')
    change (Term.equal (Term.var (Sum.inr (0 : Fin 1)))
      (ptRVZPow (PtTerm.rv tPt) m)).Realize (M := PaperI.Section2.Pointed M ϖ) assign ↔ t' = t.val.val
    rw [Formula.realize_equal]
    have hϖpow : ((ptRVZPow (PtTerm.rv tPt) m).realize
        (M := PaperI.Section2.Pointed M ϖ) assign : M) = (r₀ ^ m).val :=
      realize_ptRVZPow_model assign _ r₀ (by
        rw [realize_ptRV, realize_ptTPt]; exact congrArg iRv hϖv.symm) m
    change t' = ((ptRVZPow (PtTerm.rv tPt) m).realize
        (M := PaperI.Section2.Pointed M ϖ) assign : M) ↔ _
    rw [hϖpow]
  · change γ ^ (1 : ℕ) = DiamondIntegral.Section2.rvFiniteValue t
    rw [pow_one]
    apply Subtype.ext
    change γ.val = Values.vrv (r₀ ^ m)
    exact (vrv_rv_zpow ϖv hϖ0 m).symm
  · change gammaMapValue (Bounded.ptObj hc hγ).form w = ∏ _ : Fin 1, γ
    rw [Fin.prod_univ_one]
    exact one_mul γ

end ModelRealizes

/-! ### Local field volumes of the codes -/

section LocalVolumes

private def rvPowL (L : PointedLocalField) (q : L.RV) : ℕ → L.RV
  | 0 => some 1
  | n + 1 => _root_.RVCalc.rvMul (vL L.carrier) (rvPowL L q n) q

private theorem realize_ptRVPow_local {α : Type} (L : PointedLocalField)
    (z : α → PaperI.Section2.Pointed L.K L.pt)
    (a : LRVpt.Term α) (q : L.RV)
    (hq : (a.realize (M := PaperI.Section2.Pointed L.K L.pt) z : L.K) = Sum.inr q) :
    ∀ n : ℕ, ((ptRVPow a n).realize (M := PaperI.Section2.Pointed L.K L.pt) z : L.K) =
      Sum.inr (rvPowL L q n)
  | 0 => by
      rw [ptRVPow, realize_ptRVOne, rvPowL]
      exact ACVFQE.Models.ConcreteValued.rvOne_eq (vL L.carrier)
  | n + 1 => by
      rw [ptRVPow, realize_ptRVMul, rvPowL]
      change iRVMul ((ptRVPow a n).realize (M := PaperI.Section2.Pointed L.K L.pt) z : L.K)
        (a.realize (M := PaperI.Section2.Pointed L.K L.pt) z : L.K) = _
      rw [realize_ptRVPow_local L z a q hq n, hq]
      exact ACVFQE.Models.ConcreteValued.rvMul_eq (vL L.carrier) _ _

private theorem rvPowL_some (L : PointedLocalField) (u : RVLUnit L.carrier) :
    ∀ n : ℕ, rvPowL L (some u) n = some (u ^ n)
  | 0 => by rw [rvPowL, pow_zero]
  | n + 1 => by
      rw [rvPowL, rvPowL_some L u n, pow_succ]
      exact _root_.RVCalc.rvMul_some (u ^ n) u

private theorem realize_ptRVZPow_local {α : Type} (L : PointedLocalField)
    (z : α → PaperI.Section2.Pointed L.K L.pt) (a : LRVpt.Term α) (u : RVLUnit L.carrier)
    (hu : (a.realize (M := PaperI.Section2.Pointed L.K L.pt) z : L.K) = Sum.inr (some u)) (r : ℤ) :
    ((ptRVZPow a r).realize (M := PaperI.Section2.Pointed L.K L.pt) z : L.K) =
      Sum.inr (some (u ^ r)) := by
  cases r with
  | ofNat n =>
      rw [ptRVZPow, Int.ofNat_eq_natCast, zpow_natCast, ← rvPowL_some]
      exact realize_ptRVPow_local L z a (some u) hu n
  | negSucc n =>
      rw [ptRVZPow, realize_ptRVInv]
      change iRVInvFn ((ptRVPow a (n + 1)).realize (M := PaperI.Section2.Pointed L.K L.pt) z : L.K) = _
      rw [realize_ptRVPow_local L z a (some u) hu (n + 1), rvPowL_some,
        ACVFQE.Models.ConcreteValued.rvInv_eq (vL L.carrier), Option.map_some, zpow_negSucc]

private theorem vrv_rvPowL (L : PointedLocalField) (q : L.RV) :
    ∀ n : ℕ, _root_.RVCalc.vrv (vL L.carrier) (rvPowL L q n) =
      (_root_.RVCalc.vrv (vL L.carrier) q) ^ n
  | 0 => by rw [rvPowL, pow_zero, _root_.RVCalc.vrv_some, map_one]
  | n + 1 => by
      rw [rvPowL, _root_.RVCalc.vrv_mul, vrv_rvPowL L q n, pow_succ]

private theorem vrv_some_zpow (L : PointedLocalField) (u : RVLUnit L.carrier) (r : ℤ) :
    _root_.RVCalc.vrv (vL L.carrier) (some (u ^ r)) =
      (_root_.RVCalc.vrv (vL L.carrier) (some u)) ^ r := by
  have hinv : ∀ a : RVLUnit L.carrier,
      _root_.RVCalc.vrvUnit (vL L.carrier) a⁻¹ = (_root_.RVCalc.vrvUnit (vL L.carrier) a)⁻¹ := by
    intro a
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [_root_.RVCalc.vrv_some, _root_.RVCalc.vrv_some]
  cases r with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, map_pow]
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, hinv, map_pow]

private theorem ordZ_zpow_local (L : PointedLocalField) (a : L.carrier) (n : ℤ) :
    ordZ L.carrier (a ^ n) = n * ordZ L.carrier a := by
  cases n with
  | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, ordZ_pow]
  | negSucc n =>
      rw [zpow_negSucc, ordZ_inv, ordZ_pow]
      simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one, neg_mul]

private theorem vrvZ_one_local (L : PointedLocalField) : vrvZ L.carrier 1 = 0 := by
  rw [vrvZ_rv one_ne_zero (ACVFQE.Models.ConcreteValued.rv_one (vL L.carrier)), ordZ_one]

private theorem vrvZ_inv_local (L : PointedLocalField) (u : RVLUnit L.carrier) :
    vrvZ L.carrier u⁻¹ = -vrvZ L.carrier u := by
  have h : vrvZ L.carrier (u * u⁻¹) = vrvZ L.carrier u + vrvZ L.carrier u⁻¹ := vrvZ_mul u u⁻¹
  rw [mul_inv_cancel, vrvZ_one_local] at h
  omega

private theorem vrvZ_pow_local (L : PointedLocalField) (u : RVLUnit L.carrier) :
    ∀ n : ℕ, vrvZ L.carrier (u ^ n) = (n : ℤ) * vrvZ L.carrier u
  | 0 => by rw [pow_zero, vrvZ_one_local, Nat.cast_zero, zero_mul]
  | n + 1 => by
      rw [pow_succ, vrvZ_mul, vrvZ_pow_local L u n, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private theorem vrvZ_zpow_local (L : PointedLocalField) (u : RVLUnit L.carrier) (r : ℤ) :
    vrvZ L.carrier (u ^ r) = r * vrvZ L.carrier u := by
  cases r with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact vrvZ_pow_local L u n
  | negSucc n =>
      rw [zpow_negSucc, vrvZ_inv_local, vrvZ_pow_local]
      simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one, neg_mul]

private theorem haarPi_eval_zero_local (L : PointedLocalField) (E : Set L.carrier)
    (hE : MeasurableSet E) :
    haarPi L.carrier 1 ((fun x : Fin 1 → L.carrier => x 0) ⁻¹' E) = haar L.carrier E := by
  have h := (measurePreserving_piUnique (fun _ : Fin 1 => haar L.carrier)).map_eq
  exact (Measure.map_apply (MeasurableEquiv.piUnique (fun _ : Fin 1 => L.carrier)).measurable
    hE).symm.trans (congrArg (fun m : Measure L.carrier => m E) h)

private theorem zero_form_volL_local (L : PointedLocalField) (A : VFCode 0 0 1)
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
  exact haarPi_eval_zero_local L E hE

private theorem smul_set_eq_preimage {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (E : Set K) :
    a • E = (fun x => a⁻¹ * x) ⁻¹' E := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change a⁻¹ * (a * y) ∈ E
    rwa [inv_mul_cancel_left₀ ha]
  · intro hx
    exact ⟨a⁻¹ * x, hx, mul_inv_cancel_left₀ ha x⟩

theorem codeOpenDisc_volL (L : PointedLocalField) (r : ℤ) (s : ℕ) (hs : 1 ≤ s) :
    (codeOpenDisc r s).volL L Fin.elim0 Fin.elim0 =
      (L.q : ℝ≥0∞) ^ (-⌊(r * ordZ L.carrier L.point : ℚ) / s⌋) := by
  obtain ⟨π, hπ, hπord⟩ := exists_uniformizer (L := L.carrier)
  let k : ℤ := ⌊(r * ordZ L.carrier L.point : ℚ) / s⌋
  let a : L.carrier := π ^ k
  have ha : a ≠ 0 := zpow_ne_zero k hπ
  have ha_ord : ordZ L.carrier a = k := by rw [ordZ_zpow_local, hπord, mul_one]
  have hEmeas : MeasurableSet (a • maxIdeal L.carrier) := by
    rw [smul_set_eq_preimage ha]
    exact ((isOpen_maxIdeal L.carrier).preimage (continuous_const_mul a⁻¹)).measurableSet
  have hdom : ∀ t x, x ∈ (codeOpenDisc r s).fibreL L Fin.elim0 Fin.elim0 t ↔
      x 0 ∈ a • maxIdeal L.carrier := by
    intro t x
    let u₀ : RVLUnit L.carrier :=
      QuotientGroup.mk' (_root_.RVCalc.principalUnits (vL L.carrier))
        (Units.mk0 L.point L.isPoint.1)
    have hu₀ : rvL L.carrier L.point = some u₀ := _root_.RVCalc.rv_of_ne L.isPoint.1
    change Holds L.pt (∼(PtTerm.le (ptRVPow (PtTerm.rv discX) s) (ptRVZPow (PtTerm.rv tPt) r))) _ ↔ _
    unfold Holds
    rw [Formula.realize_not, realize_ptLe]
    have hxpow : ((ptRVPow (PtTerm.rv discX) s).realize
        (M := PaperI.Section2.Pointed L.K L.pt)
        ((codeOpenDisc r s).assignL L Fin.elim0 Fin.elim0 x t) : L.K) =
        Sum.inr (rvPowL L (rvL L.carrier (x 0)) s) :=
      realize_ptRVPow_local L _ (PtTerm.rv discX) (rvL L.carrier (x 0)) (by
        rw [realize_ptRV]
        exact ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) (x 0)) s
    have hϖpow : ((ptRVZPow (PtTerm.rv tPt) r).realize
        (M := PaperI.Section2.Pointed L.K L.pt)
        ((codeOpenDisc r s).assignL L Fin.elim0 Fin.elim0 x t) : L.K) =
        Sum.inr (some (u₀ ^ r)) :=
      realize_ptRVZPow_local L _ (PtTerm.rv tPt) u₀ (by
        rw [realize_ptRV, realize_ptTPt]
        change iRv (Sum.inl L.point : L.K) = Sum.inr (some u₀)
        rw [ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) L.point]
        exact congrArg Sum.inr hu₀) r
    rw [hxpow, hϖpow, ACVFQE.Models.ConcreteValued.le_inr, not_le,
      vrv_rvPowL, vrv_some_zpow, ← hu₀, _root_.RVCalc.vrv_rv, _root_.RVCalc.vrv_rv]
    rw [smul_set_eq_preimage ha]
    change vL L.carrier (x 0) ^ s < vL L.carrier L.point ^ r ↔ vL L.carrier (a⁻¹ * x 0) < 1
    by_cases hx : x 0 = 0
    · rw [hx, map_zero, zero_pow (by omega : s ≠ 0), mul_zero, map_zero]
      have hpos : (0 : ValueGroupWithZero L.carrier) < vL L.carrier L.point ^ r :=
        zero_lt_iff.mpr (zpow_ne_zero r ((vL L.carrier).ne_zero_iff.mpr L.isPoint.1))
      exact ⟨fun _ => zero_lt_one, fun _ => hpos⟩
    · rw [← map_pow, ← map_zpow₀,
        vL_lt_iff (pow_ne_zero s hx) (zpow_ne_zero r L.isPoint.1),
        vL_lt_one_iff (mul_ne_zero (inv_ne_zero ha) hx),
        ordZ_pow, ordZ_zpow_local, ordZ_mul (inv_ne_zero ha) hx, ordZ_inv, ha_ord]
      have hspos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
      have hiff : r * ordZ L.carrier L.point < (s : ℤ) * ordZ L.carrier (x 0) ↔
          k < ordZ L.carrier (x 0) := by
        rw [show k < ordZ L.carrier (x 0) ↔
            ((r * ordZ L.carrier L.point : ℚ) / s) < (ordZ L.carrier (x 0) : ℚ) from Int.floor_lt]
        rw [div_lt_iff₀ hspos, mul_comm (ordZ L.carrier (x 0) : ℚ) (s : ℚ)]
        exact_mod_cast Iff.rfl
      rw [hiff]
      omega
  rw [zero_form_volL_local L (codeOpenDisc r s) rfl rfl (a • maxIdeal L.carrier) hEmeas hdom,
    haar_smul L.carrier a ha (maxIdeal L.carrier), haar_maxIdeal, mul_one, ha_ord]
  rfl

theorem codeClosedDisc_volL (L : PointedLocalField) (r : ℤ) (s : ℕ) (hs : 1 ≤ s) :
    (codeClosedDisc r s).volL L Fin.elim0 Fin.elim0 =
      (L.q : ℝ≥0∞) ^ (1 - ⌈(r * ordZ L.carrier L.point : ℚ) / s⌉) := by
  obtain ⟨π, hπ, hπord⟩ := exists_uniformizer (L := L.carrier)
  let k : ℤ := ⌈(r * ordZ L.carrier L.point : ℚ) / s⌉
  let a : L.carrier := π ^ k
  have ha : a ≠ 0 := zpow_ne_zero k hπ
  have ha_ord : ordZ L.carrier a = k := by rw [ordZ_zpow_local, hπord, mul_one]
  have hEmeas : MeasurableSet (a • integers L.carrier) := by
    rw [smul_set_eq_preimage ha]
    exact ((isOpen_integers L.carrier).preimage (continuous_const_mul a⁻¹)).measurableSet
  have hdom : ∀ t x, x ∈ (codeClosedDisc r s).fibreL L Fin.elim0 Fin.elim0 t ↔
      x 0 ∈ a • integers L.carrier := by
    intro t x
    let u₀ : RVLUnit L.carrier :=
      QuotientGroup.mk' (_root_.RVCalc.principalUnits (vL L.carrier))
        (Units.mk0 L.point L.isPoint.1)
    have hu₀ : rvL L.carrier L.point = some u₀ := _root_.RVCalc.rv_of_ne L.isPoint.1
    change Holds L.pt (PtTerm.le (ptRVZPow (PtTerm.rv tPt) r) (ptRVPow (PtTerm.rv discX) s)) _ ↔ _
    unfold Holds
    rw [realize_ptLe]
    have hxpow : ((ptRVPow (PtTerm.rv discX) s).realize
        (M := PaperI.Section2.Pointed L.K L.pt)
        ((codeClosedDisc r s).assignL L Fin.elim0 Fin.elim0 x t) : L.K) =
        Sum.inr (rvPowL L (rvL L.carrier (x 0)) s) :=
      realize_ptRVPow_local L _ (PtTerm.rv discX) (rvL L.carrier (x 0)) (by
        rw [realize_ptRV]
        exact ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) (x 0)) s
    have hϖpow : ((ptRVZPow (PtTerm.rv tPt) r).realize
        (M := PaperI.Section2.Pointed L.K L.pt)
        ((codeClosedDisc r s).assignL L Fin.elim0 Fin.elim0 x t) : L.K) =
        Sum.inr (some (u₀ ^ r)) :=
      realize_ptRVZPow_local L _ (PtTerm.rv tPt) u₀ (by
        rw [realize_ptRV, realize_ptTPt]
        change iRv (Sum.inl L.point : L.K) = Sum.inr (some u₀)
        rw [ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) L.point]
        exact congrArg Sum.inr hu₀) r
    rw [hxpow, hϖpow, ACVFQE.Models.ConcreteValued.le_inr,
      vrv_rvPowL, vrv_some_zpow, ← hu₀, _root_.RVCalc.vrv_rv, _root_.RVCalc.vrv_rv]
    rw [smul_set_eq_preimage ha]
    change vL L.carrier (x 0) ^ s ≤ vL L.carrier L.point ^ r ↔ vL L.carrier (a⁻¹ * x 0) ≤ 1
    by_cases hx : x 0 = 0
    · rw [hx, map_zero, zero_pow (by omega : s ≠ 0), mul_zero, map_zero]
      exact ⟨fun _ => zero_le_one, fun _ => zero_le⟩
    · rw [← map_pow, ← map_zpow₀,
        vL_le_iff (pow_ne_zero s hx) (zpow_ne_zero r L.isPoint.1),
        vL_le_one_iff (mul_ne_zero (inv_ne_zero ha) hx),
        ordZ_pow, ordZ_zpow_local, ordZ_mul (inv_ne_zero ha) hx, ordZ_inv, ha_ord]
      have hspos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
      have hiff : r * ordZ L.carrier L.point ≤ (s : ℤ) * ordZ L.carrier (x 0) ↔
          k ≤ ordZ L.carrier (x 0) := by
        rw [show k ≤ ordZ L.carrier (x 0) ↔
            ((r * ordZ L.carrier L.point : ℚ) / s) ≤ (ordZ L.carrier (x 0) : ℚ) from Int.ceil_le]
        rw [div_le_iff₀ hspos, mul_comm (ordZ L.carrier (x 0) : ℚ) (s : ℚ)]
        exact_mod_cast Iff.rfl
      rw [hiff]
      omega
  rw [zero_form_volL_local L (codeClosedDisc r s) rfl rfl (a • integers L.carrier) hEmeas hdom,
    haar_smul L.carrier a ha (integers L.carrier), haar_integers, ha_ord]
  have hq0 : (L.q : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
  change (L.q : ℝ≥0∞) ^ (-k) * (L.q : ℝ≥0∞) = (L.q : ℝ≥0∞) ^ (1 - k)
  calc (L.q : ℝ≥0∞) ^ (-k) * (L.q : ℝ≥0∞)
      = (L.q : ℝ≥0∞) ^ (-k) * (L.q : ℝ≥0∞) ^ (1 : ℤ) := by rw [zpow_one]
    _ = (L.q : ℝ≥0∞) ^ (-k + 1) := (ENNReal.zpow_add hq0 (ENNReal.natCast_ne_top _) (-k) 1).symm
    _ = (L.q : ℝ≥0∞) ^ (1 - k) := by rw [add_comm, sub_eq_add_neg]

theorem codePtZPow_volL (L : PointedLocalField) (m : ℤ) :
    (codePtZPow m).volL L Fin.elim0 Fin.elim0 =
      (L.q : ℝ≥0∞) ^ (-(m * ordZ L.carrier L.point)) := by
  let u₀ : RVLUnit L.carrier :=
    QuotientGroup.mk' (_root_.RVCalc.principalUnits (vL L.carrier))
      (Units.mk0 L.point L.isPoint.1)
  have hu₀ : rvL L.carrier L.point = some u₀ := _root_.RVCalc.rv_of_ne L.isPoint.1
  have hv₀ : vrvZ L.carrier u₀ = ordZ L.carrier L.point := vrvZ_rv L.isPoint.1 hu₀
  let : Unique (Fin (codePtZPow m).m → L.RV) := by
    change Unique (Fin 0 → L.RV)
    infer_instance
  rw [VFCode.volL, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  have hfib : (codePtZPow m).fibreL L Fin.elim0 Fin.elim0 Fin.elim0 = Set.univ := by
    ext x
    simp only [VFCode.fibreL, codePtZPow, Holds, Formula.realize_top, Set.mem_univ, Set.mem_ofPred_eq]
  have hform (x : Fin 0 → L.carrier) :
      (codePtZPow m).formL L Fin.elim0 Fin.elim0 x Fin.elim0 =
        (((m * ordZ L.carrier L.point : ℤ) : ℚ) : WithTop ℚ) := by
    let a := (codePtZPow m).assignL L Fin.elim0 Fin.elim0 x Fin.elim0
    let P := (codePtZPow m).form.pres (show Fin (codePtZPow m).form.r from (0 : Fin 1))
    have hg (u : RVLUnit L.carrier) : P.HoldsL L a u ↔ u = u₀ ^ m := by
      let assign : ((Fin 0 ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin 0)) ⊕ Fin 1 →
          PaperI.Section2.Pointed L.K L.pt :=
        Sum.elim a (fun _ => L.rvPt u)
      change (Term.equal (Term.var (Sum.inr (0 : Fin 1)))
        (ptRVZPow (PtTerm.rv tPt) m)).Realize (M := PaperI.Section2.Pointed L.K L.pt) assign ↔ _
      rw [Formula.realize_equal]
      have hϖpow : ((ptRVZPow (PtTerm.rv tPt) m).realize
          (M := PaperI.Section2.Pointed L.K L.pt) assign : L.K) = Sum.inr (some (u₀ ^ m)) :=
        realize_ptRVZPow_local L assign (PtTerm.rv tPt) u₀ (by
          rw [realize_ptRV, realize_ptTPt]
          change iRv (Sum.inl L.point : L.K) = Sum.inr (some u₀)
          rw [ACVFQE.Models.ConcreteValued.rvMap_eq (vL L.carrier) L.point]
          exact congrArg Sum.inr hu₀) m
      change (Sum.inr (some u) : L.K) =
        ((ptRVZPow (PtTerm.rv tPt) m).realize (M := PaperI.Section2.Pointed L.K L.pt) assign : L.K) ↔ _
      rw [hϖpow, Sum.inr.injEq, Option.some.injEq]
    have he : ∃! u, P.HoldsL L a u := ⟨u₀ ^ m, (hg _).mpr rfl, fun u h => (hg u).mp h⟩
    change (∑ i : Fin 1, ((codePtZPow m).form.pres (show Fin (codePtZPow m).form.r from i)).valueL L a) = _
    rw [Fin.sum_univ_one]
    change P.valueL L a = _
    rw [PresCode.valueL, dite_eq_left he, (hg _).mp he.choose_spec.1,
      vrvZ_zpow_local, hv₀]
    change ((((m * ordZ L.carrier L.point : ℤ) : ℚ) / 1 : ℚ) : WithTop ℚ) = _
    rw [div_one]
  change (∫⁻ x in (codePtZPow m).fibreL L Fin.elim0 Fin.elim0 Fin.elim0,
    qpowQ L.carrier ((codePtZPow m).formL L Fin.elim0 Fin.elim0 x Fin.elim0) ∂haarPi L.carrier 0) = _
  rw [hfib, Measure.restrict_univ]
  simp only [hform, qpowQ_coe_int, qpow_coe, lintegral_const, haarPi_univ_zero, mul_one]
  rfl

end LocalVolumes

end PtTerms

end SpecializingHK.PaperIII.Section3
