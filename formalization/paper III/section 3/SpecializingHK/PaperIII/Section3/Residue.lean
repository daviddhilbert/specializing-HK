import SpecializingHK.PaperIII.Section3.Spec32

/-!
# Paper III, Proposition 3.2 (3): residue sets

Let `Ȳ ⊆ 𝕂^n` be a definable set of the residue field, given by a quantifier-free formula
(`RingQF`: Boolean combinations of polynomial equations with integer coefficients; the residue
field of `𝕊_ϖ` is `ℚ`, so every quantifier-free set of `𝕂^n` over `𝕊_ϖ` is of this form after
clearing denominators). Let `⟦Ȳ⟧ = 𝐨₀⁻ⁿ [red⁻¹(Ȳ)]`, where `red⁻¹(Ȳ) ⊆ 𝒪^n` is its preimage under the
residue map (`redObject`, with the form `0`). Then `sp(⟦Ȳ⟧) = |Ȳ(𝕜_L)|`, where `𝕜_L` is the residue field
of `L` and `Ȳ(𝕜_L)` is the set defined in it by the same formula (`proposition_3_2_3`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory ValuativeRel
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

/-! ### Quantifier-free sets of the residue field -/

/-- A quantifier-free formula of the ring language with integer coefficients in `n` variables:
Boolean combinations of polynomial equations `P = 0`, `P ∈ ℤ[y₁, …, yₙ]`. -/
inductive RingQF (n : ℕ) : Type where
  | eq : MvPolynomial (Fin n) ℤ → RingQF n
  | not : RingQF n → RingQF n
  | and : RingQF n → RingQF n → RingQF n
  | or : RingQF n → RingQF n → RingQF n

namespace RingQF

variable {n : ℕ}

/-- The set defined by the formula in a commutative ring `F`. -/
def Holds {F : Type*} [CommRing F] : RingQF n → (Fin n → F) → Prop
  | eq P, y => MvPolynomial.eval₂ (Int.castRingHom F) y P = 0
  | not φ, y => ¬ φ.Holds y
  | and φ ψ, y => φ.Holds y ∧ ψ.Holds y
  | or φ ψ, y => φ.Holds y ∨ ψ.Holds y

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **The preimage under the residue map** in `𝒪^n`: the formula with each atom `P = 0` read as
`v(P(x)) > 0`, which for `x ∈ 𝒪^n` says that `P(res x) = 0`. -/
def HoldsRes : RingQF n → (Fin n → VF M) → Prop
  | eq P, x => (1 : Gamma M).val < vfValue (MvPolynomial.eval₂ (Int.castRingHom (VF M)) x P)
  | not φ, x => ¬ φ.HoldsRes x
  | and φ ψ, x => φ.HoldsRes x ∧ ψ.HoldsRes x
  | or φ ψ, x => φ.HoldsRes x ∨ ψ.HoldsRes x

end RingQF

/-! ### `LRV` polynomial terms and residue formulas -/

section LRVResidue

private def lrvVFZero {α : Type} : LRV.Term α := Term.func Fn.vfZero Fin.elim0
private def lrvVFOne {α : Type} : LRV.Term α := Term.func Fn.vfOne Fin.elim0
private def lrvVFAdd {α : Type} (a b : LRV.Term α) : LRV.Term α := Term.func Fn.vfAdd ![a, b]
private def lrvVFNeg {α : Type} (a : LRV.Term α) : LRV.Term α := Term.func Fn.vfNeg ![a]
private def lrvVFMul {α : Type} (a b : LRV.Term α) : LRV.Term α := Term.func Fn.vfMul ![a, b]
private def lrvRv {α : Type} (a : LRV.Term α) : LRV.Term α := Term.func Fn.rvMap ![a]
private def lrvRVOne {α : Type} : LRV.Term α := Term.func Fn.rvOne Fin.elim0
private def lrvRVZero {α : Type} : LRV.Term α := Term.func Fn.rvZero Fin.elim0

private def lrvLe {α : Type} (a b : LRV.Term α) : LRV.Formula α :=
  Relations.formula₂ Rel.rvLe a b

private def lrvMemVF {α : Type} (a : LRV.Term α) : LRV.Formula α :=
  Relations.formula₁ Rel.memVF a

private def lrvMemRV {α : Type} (a : LRV.Term α) : LRV.Formula α :=
  Relations.formula₁ Rel.memRV a

private def lrvNat {α : Type} : ℕ → LRV.Term α
  | 0 => lrvVFZero
  | n + 1 => lrvVFAdd (lrvNat n) lrvVFOne

private def lrvInt {α : Type} : ℤ → LRV.Term α
  | Int.ofNat n => lrvNat n
  | Int.negSucc n => lrvVFNeg (lrvNat (n + 1))

private def lrvPow {α : Type} (t : LRV.Term α) : ℕ → LRV.Term α
  | 0 => lrvVFOne
  | n + 1 => lrvVFMul (lrvPow t n) t

private def lrvProdList {α : Type} : List (LRV.Term α) → LRV.Term α
  | [] => lrvVFOne
  | t :: ts => lrvVFMul t (lrvProdList ts)

private def lrvSumList {α : Type} : List (LRV.Term α) → LRV.Term α
  | [] => lrvVFZero
  | t :: ts => lrvVFAdd t (lrvSumList ts)

private def lrvMonom {α : Type} {n : ℕ} (v : Fin n → LRV.Term α) (d : Fin n →₀ ℕ) : LRV.Term α :=
  lrvProdList ((List.finRange n).map fun i => lrvPow (v i) (d i))

private def lrvPoly {α : Type} {n : ℕ} (v : Fin n → LRV.Term α) (P : MvPolynomial (Fin n) ℤ) :
    LRV.Term α :=
  lrvSumList (P.support.toList.map fun d => lrvVFMul (lrvInt (P.coeff d)) (lrvMonom v d))

private def lrvFinAnd {α : Type} : ∀ {n : ℕ}, (Fin n → LRV.Formula α) → LRV.Formula α
  | 0, _ => ⊤
  | _ + 1, f => f 0 ⊓ lrvFinAnd (fun i => f i.succ)

private def lrvAllVF (n : ℕ) : LRV.Formula (Fin n) :=
  lrvFinAnd fun i => lrvMemVF (Term.var i)

private def lrvAllIntegers (n : ℕ) : LRV.Formula (Fin n) :=
  lrvFinAnd fun i => lrvLe lrvRVOne (lrvRv (Term.var i))

private def lrvHoldsRes {n : ℕ} : RingQF n → LRV.Formula (Fin n)
  | .eq P => ∼(lrvLe (lrvRv (lrvPoly Term.var P)) lrvRVOne)
  | .not φ => ∼(lrvHoldsRes φ)
  | .and φ ψ => lrvHoldsRes φ ⊓ lrvHoldsRes ψ
  | .or φ ψ => lrvHoldsRes φ ⊔ lrvHoldsRes ψ

private def lrvRedInner {n : ℕ} (φ : RingQF n) : LRV.Formula (Fin n) :=
  lrvAllIntegers n ⊓ lrvHoldsRes φ

private def lrvRedFormula {n : ℕ} (φ : RingQF n) : LRV.Formula (Fin n) :=
  lrvAllVF n ⊓ lrvRedInner φ

private theorem isQF_lrvFinAnd {α : Type} :
    ∀ {n : ℕ} {f : Fin n → LRV.Formula α}, (∀ i, (f i).IsQF) → (lrvFinAnd f).IsQF
  | 0, _, _ => BoundedFormula.IsQF.top
  | _ + 1, _, hf => (hf 0).inf (isQF_lrvFinAnd fun i => hf i.succ)

private theorem isQF_lrvHoldsRes {n : ℕ} (φ : RingQF n) : (lrvHoldsRes φ).IsQF := by
  induction φ with
  | eq P => exact (BoundedFormula.IsAtomic.rel _ _).isQF.not
  | not _ ih => exact ih.not
  | and _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | or _ _ ih₁ ih₂ => exact ih₁.sup ih₂

private theorem isQF_lrvRedInner {n : ℕ} (φ : RingQF n) : (lrvRedInner φ).IsQF :=
  (isQF_lrvFinAnd fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF).inf (isQF_lrvHoldsRes φ)

private theorem isQF_onBoundedFormula {L₁ L₂ : Language} (f : L₁ →ᴸ L₂) {α : Type*} {k : ℕ}
    {φ : L₁.BoundedFormula α k} (h : φ.IsQF) : (f.onBoundedFormula φ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h =>
      cases h with
      | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
      | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private theorem isQF_relabel_bd {L : Language} {α β : Type*} {k l : ℕ} (g : α → β ⊕ Fin l)
    {φ : L.BoundedFormula α k} (h : φ.IsQF) : (φ.relabel g).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h =>
      cases h with
      | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
      | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private theorem isQF_relabel {L : Language} {α β : Type*} (g : α → β)
    {φ : L.Formula α} (h : φ.IsQF) : (φ.relabel g).IsQF :=
  isQF_relabel_bd (Sum.inl ∘ g) h

/-! ### Generic semantics of `LRV` terms and formulas -/

section GenericSemantics

variable {K α : Type} [LRV.Structure K] (z : α → K)

private theorem realize_lrvVFZero :
    (lrvVFZero : LRV.Term α).realize z = Transfer.iVFZero (M := K) := by
  change Structure.funMap (L := LRV) Fn.vfZero _ = Structure.funMap (L := LRV) Fn.vfZero _
  congr
  funext i
  exact i.elim0

private theorem realize_lrvVFOne :
    (lrvVFOne : LRV.Term α).realize z = Transfer.iVFOne (M := K) := by
  change Structure.funMap (L := LRV) Fn.vfOne _ = Structure.funMap (L := LRV) Fn.vfOne _
  congr
  funext i
  exact i.elim0

private theorem realize_lrvVFAdd (a b : LRV.Term α) :
    (lrvVFAdd a b).realize z = iVFAdd (a.realize z) (b.realize z) :=
  Term.realize_functions_apply₂ (L := LRV) (f := Fn.vfAdd) (t₁ := a) (t₂ := b) (v := z)

private theorem realize_lrvVFNeg (a : LRV.Term α) :
    (lrvVFNeg a).realize z = iVFNeg (a.realize z) :=
  Term.realize_functions_apply₁ (L := LRV) (f := Fn.vfNeg) (t := a) (v := z)

private theorem realize_lrvVFMul (a b : LRV.Term α) :
    (lrvVFMul a b).realize z = iVFMul (a.realize z) (b.realize z) :=
  Term.realize_functions_apply₂ (L := LRV) (f := Fn.vfMul) (t₁ := a) (t₂ := b) (v := z)

private theorem realize_lrvRv (a : LRV.Term α) :
    (lrvRv a).realize z = iRv (a.realize z) :=
  Term.realize_functions_apply₁ (L := LRV) (f := Fn.rvMap) (t := a) (v := z)

private theorem realize_lrvRVOne :
    (lrvRVOne : LRV.Term α).realize z = iRVOne := by
  change Structure.funMap (L := LRV) Fn.rvOne _ = Structure.funMap (L := LRV) Fn.rvOne _
  congr
  funext i
  exact i.elim0

private theorem realize_lrvRVZero :
    (lrvRVZero : LRV.Term α).realize z = iRVZero := by
  change Structure.funMap (L := LRV) Fn.rvZero _ = Structure.funMap (L := LRV) Fn.rvZero _
  congr
  funext i
  exact i.elim0

private theorem realize_lrvLe (a b : LRV.Term α) :
    (lrvLe a b).Realize z ↔ iLe (a.realize z) (b.realize z) :=
  Formula.realize_rel₂ (L := LRV) (R := Rel.rvLe) (t₁ := a) (t₂ := b) (v := z)

private theorem realize_lrvMemVF (a : LRV.Term α) :
    (lrvMemVF a).Realize z ↔ iVF (a.realize z) :=
  Formula.realize_rel₁ (L := LRV) (R := Rel.memVF) (t := a) (v := z)

private theorem realize_lrvMemRV (a : LRV.Term α) :
    (lrvMemRV a).Realize z ↔ iRV (a.realize z) :=
  Formula.realize_rel₁ (L := LRV) (R := Rel.memRV) (t := a) (v := z)

private theorem realize_lrvFinAnd :
    ∀ {n : ℕ} (f : Fin n → LRV.Formula α), (lrvFinAnd f).Realize z ↔ ∀ i, (f i).Realize z
  | 0, _ => ⟨fun _ i => i.elim0, fun _ => Formula.realize_top.mpr trivial⟩
  | _ + 1, f => by
      rw [lrvFinAnd, Formula.realize_inf, realize_lrvFinAnd (fun i => f i.succ), Fin.forall_fin_succ]

variable {R : Type} [CommRing R] (emb : R → K)
  (h0 : emb 0 = Transfer.iVFZero (M := K))
  (h1 : emb 1 = Transfer.iVFOne (M := K))
  (hadd : ∀ a b : R, emb (a + b) = iVFAdd (emb a) (emb b))
  (hneg : ∀ a : R, emb (-a) = iVFNeg (emb a))
  (hmul : ∀ a b : R, emb (a * b) = iVFMul (emb a) (emb b))

include h0 h1 hadd in
private theorem realize_lrvNat_emb :
    ∀ k : ℕ, (lrvNat k : LRV.Term α).realize z = emb (k : R)
  | 0 => by rw [lrvNat, realize_lrvVFZero, Nat.cast_zero, h0]
  | k + 1 => by
      rw [lrvNat, realize_lrvVFAdd, realize_lrvNat_emb k, realize_lrvVFOne,
        Nat.cast_succ, hadd, h1]

include h0 h1 hadd hneg in
private theorem realize_lrvInt_emb (c : ℤ) :
    (lrvInt c : LRV.Term α).realize z = emb (c : R) := by
  cases c with
  | ofNat k =>
      rw [lrvInt, Int.ofNat_eq_natCast, Int.cast_natCast]
      exact realize_lrvNat_emb z emb h0 h1 hadd k
  | negSucc k =>
      rw [lrvInt, realize_lrvVFNeg, realize_lrvNat_emb z emb h0 h1 hadd (k + 1),
        Int.cast_negSucc, ← hneg, Nat.cast_succ]

include h1 hmul in
private theorem realize_lrvPow_emb (t : LRV.Term α) (a : R) (ht : t.realize z = emb a) :
    ∀ e : ℕ, (lrvPow t e).realize z = emb (a ^ e)
  | 0 => by rw [lrvPow, realize_lrvVFOne, pow_zero, h1]
  | e + 1 => by
      rw [lrvPow, realize_lrvVFMul, realize_lrvPow_emb t a ht e, ht, pow_succ, hmul]

include h1 hmul in
private theorem realize_lrvProdList_emb {β : Type*} (f : β → LRV.Term α) (g : β → R)
    (l : List β) (hl : ∀ b ∈ l, (f b).realize z = emb (g b)) :
    (lrvProdList (l.map f)).realize z = emb (l.map g).prod := by
  induction l with
  | nil => rw [List.map_nil, List.map_nil, lrvProdList, realize_lrvVFOne, List.prod_nil, h1]
  | cons b bs ih =>
      rw [List.map_cons, List.map_cons, lrvProdList, realize_lrvVFMul, List.prod_cons,
        hl b List.mem_cons_self, ih (fun x hx => hl x (List.mem_cons_of_mem b hx)), hmul]

include h0 hadd in
private theorem realize_lrvSumList_emb {β : Type*} (f : β → LRV.Term α) (g : β → R)
    (l : List β) (hl : ∀ b ∈ l, (f b).realize z = emb (g b)) :
    (lrvSumList (l.map f)).realize z = emb (l.map g).sum := by
  induction l with
  | nil => rw [List.map_nil, List.map_nil, lrvSumList, realize_lrvVFZero, List.sum_nil, h0]
  | cons b bs ih =>
      rw [List.map_cons, List.map_cons, lrvSumList, realize_lrvVFAdd, List.sum_cons,
        hl b List.mem_cons_self, ih (fun x hx => hl x (List.mem_cons_of_mem b hx)), hadd]

include h1 hmul in
private theorem realize_lrvMonom_emb {n : ℕ} (v : Fin n → LRV.Term α) (x : Fin n → R)
    (hv : ∀ i, (v i).realize z = emb (x i)) (d : Fin n →₀ ℕ) :
    (lrvMonom v d).realize z = emb (d.prod fun i e => x i ^ e) := by
  rw [lrvMonom, realize_lrvProdList_emb z emb h1 hmul
    (fun i => lrvPow (v i) (d i)) (fun i => x i ^ d i) (List.finRange n)
    (fun i _ => realize_lrvPow_emb z emb h1 hmul (v i) (x i) (hv i) (d i))]
  congr 1
  rw [Finsupp.prod_fintype d (fun i e => x i ^ e) (fun _ => pow_zero _), Fin.prod_univ_def]

include h0 h1 hadd hneg hmul in
private theorem realize_lrvPoly_emb {n : ℕ} (v : Fin n → LRV.Term α) (x : Fin n → R)
    (hv : ∀ i, (v i).realize z = emb (x i)) (P : MvPolynomial (Fin n) ℤ) :
    (lrvPoly v P).realize z = emb (MvPolynomial.eval₂ (Int.castRingHom R) x P) := by
  rw [lrvPoly, realize_lrvSumList_emb z emb h0 hadd
    (fun d => lrvVFMul (lrvInt (P.coeff d)) (lrvMonom v d))
    (fun d => (P.coeff d : R) * (d.prod fun i e => x i ^ e))
    P.support.toList
    (fun d _ => by
      rw [realize_lrvVFMul, realize_lrvInt_emb z emb h0 h1 hadd hneg (P.coeff d),
        realize_lrvMonom_emb z emb h1 hmul v x hv d, hmul])]
  congr 1
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  change ∑ d ∈ P.support, (P.coeff d : R) * (d.prod fun i e => x i ^ e) = _
  rw [MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Int.coe_castRingHom, Finsupp.prod_fintype d (fun i e => x i ^ e) (fun _ => pow_zero _)]

end GenericSemantics

/-! ### Model semantics, valuation invariance, and definability of `red⁻¹(Ȳ)` -/

section ModelSemantics

open SpecialTransformations.Section4 (vfValues)

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem gamma_one_named_direct (S : Set M) :
    S.Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {(1 : Gamma M)}} := by
  let ψ : LRV.Formula (Fin 1) :=
    (lrvMemRV (Term.var 0) ⊓ ∼((Term.var 0).equal lrvRVZero)) ⊓
      (lrvLe (Term.var 0) lrvRVOne ⊓ lrvLe lrvRVOne (Term.var 0))
  have hψ : S.Definable LRV {z : Fin 1 → M | ψ.Realize z} :=
    (Set.empty_definable_iff.mpr ⟨ψ, rfl⟩).mono (Set.empty_subset _)
  convert hψ using 1
  ext z
  simp only [Set.mem_ofPred_eq, ψ, Formula.realize_inf, Formula.realize_not,
    Formula.realize_equal, realize_lrvMemRV, realize_lrvRVZero, realize_lrvLe, realize_lrvRVOne,
    Term.realize_var]
  constructor
  · rintro ⟨hRV, h0, hmem⟩
    have hγ : Values.gammaOf ⟨z 0, hRV⟩ h0 = 1 := hmem
    let u : CanonicalRV.RVSort M := ⟨z 0, hRV⟩
    have hv : Values.vrv u = Values.vrv (1 : CanonicalRV.RVSort M) := by
      have hu : Values.vrv u = (Values.gammaOf u h0).val := rfl
      rw [hu, hγ, Values.gamma_val_one, RVOperations.vrv_one]
    rw [← RVOperations.one_val, ← Values.vrv_le_iff u 1, ← Values.vrv_le_iff 1 u, hv]
    exact ⟨⟨hRV, h0⟩, le_rfl, le_rfl⟩
  · rintro ⟨⟨hRV, h0⟩, hle1, hle2⟩
    let u : CanonicalRV.RVSort M := ⟨z 0, hRV⟩
    rw [← RVOperations.one_val, ← Values.vrv_le_iff u 1] at hle1
    rw [← RVOperations.one_val, ← Values.vrv_le_iff 1 u] at hle2
    have hv : Values.vrv u = (1 : Gamma M).val := by
      rw [le_antisymm hle1 hle2, RVOperations.vrv_one, Values.gamma_val_one]
    exact ⟨hRV, h0, Subtype.ext hv⟩

private theorem realize_lrvPoly_model {n : ℕ} (x : Fin n → VF M) (P : MvPolynomial (Fin n) ℤ) :
    (lrvPoly Term.var P).realize (vfValues x) =
      (MvPolynomial.eval₂ (Int.castRingHom (VF M)) x P).val :=
  realize_lrvPoly_emb (R := VF M) (vfValues x) Subtype.val rfl rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    Term.var x (fun _ => rfl) P

private theorem realize_lrvAllIntegers_model {n : ℕ} (x : Fin n → VF M) :
    (lrvAllIntegers n).Realize (vfValues x) ↔ ∀ i, (1 : Gamma M).val ≤ vfValue (x i) := by
  rw [lrvAllIntegers, realize_lrvFinAnd]
  refine forall_congr' fun i => ?_
  rw [realize_lrvLe, realize_lrvRVOne, realize_lrvRv, Term.realize_var, ← RVOperations.one_val]
  change iLe (1 : CanonicalRV.RVSort M).val (DiamondIntegral.Section2.rv M (x i)).val ↔ _
  rw [← Values.vrv_le_iff 1 (DiamondIntegral.Section2.rv M (x i)), RVOperations.vrv_one,
    ← Values.gamma_val_one]
  rfl

private theorem realize_lrvHoldsRes_model {n : ℕ} (φ : RingQF n) (x : Fin n → VF M) :
    (lrvHoldsRes φ).Realize (vfValues x) ↔ φ.HoldsRes x := by
  induction φ with
  | eq P =>
      rw [lrvHoldsRes, Formula.realize_not, realize_lrvLe, realize_lrvRv, realize_lrvRVOne,
        realize_lrvPoly_model, ← RVOperations.one_val]
      change ¬ iLe (DiamondIntegral.Section2.rv M
          (MvPolynomial.eval₂ (Int.castRingHom (VF M)) x P)).val
          (1 : CanonicalRV.RVSort M).val ↔ _
      rw [← Values.vrv_le_iff _ 1, RVOperations.vrv_one, ← Values.gamma_val_one, not_le]
      rfl
  | not φ ih =>
      rw [lrvHoldsRes, Formula.realize_not, ih, RingQF.HoldsRes]
  | and φ ψ ih₁ ih₂ =>
      rw [lrvHoldsRes, Formula.realize_inf, ih₁, ih₂, RingQF.HoldsRes]
  | or φ ψ ih₁ ih₂ =>
      rw [lrvHoldsRes, Formula.realize_sup, ih₁, ih₂, RingQF.HoldsRes]

private theorem realize_lrvRedInner_model {n : ℕ} (φ : RingQF n) (x : Fin n → VF M) :
    (lrvRedInner φ).Realize (vfValues x) ↔
      (∀ i, (1 : Gamma M).val ≤ vfValue (x i)) ∧ φ.HoldsRes x := by
  rw [lrvRedInner, Formula.realize_inf, realize_lrvAllIntegers_model, realize_lrvHoldsRes_model]

private def redSet {n : ℕ} (φ : RingQF n) : Set (Fin n → VF M) :=
  {x | (∀ i, (1 : Gamma M).val ≤ vfValue (x i)) ∧ φ.HoldsRes x}

private theorem redSet_definable (S : Set M) {n : ℕ} (φ : RingQF n) :
    S.Definable LRV (vfValues '' redSet (M := M) φ) := by
  have hdef : S.Definable LRV {z : Fin n → M | (lrvRedFormula φ).Realize z} :=
    (Set.empty_definable_iff.mpr ⟨lrvRedFormula φ, rfl⟩).mono (Set.empty_subset _)
  convert hdef using 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, lrvRedFormula, Formula.realize_inf,
    lrvAllVF, realize_lrvFinAnd, realize_lrvMemVF, Term.realize_var]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => (x i).property, (realize_lrvRedInner_model φ x).mpr hx⟩
  · rintro ⟨hVF, hinner⟩
    let x : Fin n → VF M := fun i => ⟨z i, hVF i⟩
    have hxz : vfValues x = z := rfl
    rw [← hxz] at hinner
    exact ⟨x, (realize_lrvRedInner_model φ x).mp hinner, hxz⟩

private theorem vfValue_min_le_add (x y : VF M) :
    min (vfValue x) (vfValue y) ≤ vfValue (x + y) := by
  have h := SpecialTransformations.Section9.vfValue_min_le_sub x (-y)
  rwa [sub_neg_eq_add, SpecialTransformations.Section9.vfValue_neg] at h

private theorem vfValue_one_eq : vfValue (1 : VF M) = (1 : Gamma M).val := by
  change Values.vfValueHom (1 : VF M) = _
  rw [map_one, Values.gamma_val_one]

private theorem one_lt_vfValue_zero : (1 : Gamma M).val < vfValue (0 : VF M) :=
  SpecialTransformations.Section9.gamma_lt_value_zero 1

private theorem one_le_vfValue_natCast :
    ∀ k : ℕ, (1 : Gamma M).val ≤ vfValue (k : VF M)
  | 0 => by rw [Nat.cast_zero]; exact one_lt_vfValue_zero.le
  | k + 1 => by
      rw [Nat.cast_succ]
      exact (le_min (one_le_vfValue_natCast k) vfValue_one_eq.symm.le).trans
        (vfValue_min_le_add _ _)

private theorem one_le_vfValue_intCast (c : ℤ) : (1 : Gamma M).val ≤ vfValue (c : VF M) := by
  cases c with
  | ofNat k =>
      rw [Int.ofNat_eq_natCast, Int.cast_natCast]
      exact one_le_vfValue_natCast k
  | negSucc k =>
      rw [Int.cast_negSucc]
      change (1 : Gamma M).val ≤ Values.vfValueHom (-((k + 1 : ℕ) : VF M))
      rw [SpecialTransformations.Section9.vfValue_neg]
      exact one_le_vfValue_natCast (k + 1)

private theorem one_le_vfValue_mul {x y : VF M}
    (hx : (1 : Gamma M).val ≤ vfValue x) (hy : (1 : Gamma M).val ≤ vfValue y) :
    (1 : Gamma M).val ≤ vfValue (x * y) := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]; exact one_lt_vfValue_zero.le
  · by_cases hy0 : y = 0
    · rw [hy0, mul_zero]; exact one_lt_vfValue_zero.le
    · let gx : Gamma M := finiteValue x hx0
      let gy : Gamma M := finiteValue y hy0
      have hgx : (1 : Gamma M) ≤ gx := hx
      have hgy : (1 : Gamma M) ≤ gy := hy
      have hmul : (1 : Gamma M) ≤ gx * gy := by
        simpa only [one_mul] using mul_le_mul' hgx hgy
      have hval : vfValue (x * y) = (gx * gy).val := by
        rw [Values.gamma_val_mul]
        exact Values.vf_value_mul x y
      rw [hval]
      exact hmul

private theorem one_lt_vfValue_mul_of_lt_of_le {x y : VF M}
    (hx : (1 : Gamma M).val < vfValue x) (hy : (1 : Gamma M).val ≤ vfValue y) :
    (1 : Gamma M).val < vfValue (x * y) := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]; exact one_lt_vfValue_zero
  · by_cases hy0 : y = 0
    · rw [hy0, mul_zero]; exact one_lt_vfValue_zero
    · let gx : Gamma M := finiteValue x hx0
      let gy : Gamma M := finiteValue y hy0
      have hgx : (1 : Gamma M) < gx := hx
      have hgy : (1 : Gamma M) ≤ gy := hy
      have hmul : (1 : Gamma M) < gx * gy := by
        have h1 : (1 : Gamma M) < gx * 1 := by rwa [mul_one]
        exact lt_of_lt_of_le h1 (mul_le_mul_right hgy gx)
      have hval : vfValue (x * y) = (gx * gy).val := by
        rw [Values.gamma_val_mul]
        exact Values.vf_value_mul x y
      rw [hval]
      exact hmul

private theorem eval₂_int_bounds_and_sub {n : ℕ} {a b : Fin n → VF M}
    (ha : ∀ i, (1 : Gamma M).val ≤ vfValue (a i))
    (hb : ∀ i, (1 : Gamma M).val ≤ vfValue (b i))
    (hab : ∀ i, (1 : Gamma M).val < vfValue (a i - b i)) (P : MvPolynomial (Fin n) ℤ) :
    (1 : Gamma M).val ≤ vfValue (MvPolynomial.eval₂ (Int.castRingHom (VF M)) a P) ∧
      (1 : Gamma M).val ≤ vfValue (MvPolynomial.eval₂ (Int.castRingHom (VF M)) b P) ∧
      (1 : Gamma M).val < vfValue (MvPolynomial.eval₂ (Int.castRingHom (VF M)) a P -
        MvPolynomial.eval₂ (Int.castRingHom (VF M)) b P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      simp only [MvPolynomial.eval₂_C, Int.coe_castRingHom, sub_self]
      exact ⟨one_le_vfValue_intCast c, one_le_vfValue_intCast c, one_lt_vfValue_zero⟩
  | add P Q ihP ihQ =>
      simp only [MvPolynomial.eval₂_add]
      refine ⟨(le_min ihP.1 ihQ.1).trans (vfValue_min_le_add _ _),
        (le_min ihP.2.1 ihQ.2.1).trans (vfValue_min_le_add _ _), ?_⟩
      rw [show MvPolynomial.eval₂ (Int.castRingHom (VF M)) a P +
          MvPolynomial.eval₂ (Int.castRingHom (VF M)) a Q -
          (MvPolynomial.eval₂ (Int.castRingHom (VF M)) b P +
            MvPolynomial.eval₂ (Int.castRingHom (VF M)) b Q) =
          (MvPolynomial.eval₂ (Int.castRingHom (VF M)) a P -
            MvPolynomial.eval₂ (Int.castRingHom (VF M)) b P) +
          (MvPolynomial.eval₂ (Int.castRingHom (VF M)) a Q -
            MvPolynomial.eval₂ (Int.castRingHom (VF M)) b Q) by ring]
      exact (lt_min ihP.2.2 ihQ.2.2).trans_le (vfValue_min_le_add _ _)
  | mul_X P i ihP =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      refine ⟨one_le_vfValue_mul ihP.1 (ha i), one_le_vfValue_mul ihP.2.1 (hb i), ?_⟩
      rw [show MvPolynomial.eval₂ (Int.castRingHom (VF M)) a P * a i -
          MvPolynomial.eval₂ (Int.castRingHom (VF M)) b P * b i =
          (MvPolynomial.eval₂ (Int.castRingHom (VF M)) a P -
            MvPolynomial.eval₂ (Int.castRingHom (VF M)) b P) * a i +
          (a i - b i) * MvPolynomial.eval₂ (Int.castRingHom (VF M)) b P by ring]
      exact (lt_min (one_lt_vfValue_mul_of_lt_of_le ihP.2.2 (ha i))
        (one_lt_vfValue_mul_of_lt_of_le (hab i) ihP.2.1)).trans_le (vfValue_min_le_add _ _)

private theorem holdsRes_congr {n : ℕ} {a b : Fin n → VF M}
    (ha : ∀ i, (1 : Gamma M).val ≤ vfValue (a i))
    (hb : ∀ i, (1 : Gamma M).val ≤ vfValue (b i))
    (hab : Congruent (fun _ => (1 : Gamma M)) a b) (φ : RingQF n) :
    φ.HoldsRes a ↔ φ.HoldsRes b := by
  induction φ with
  | eq P =>
      have hsub := (eval₂_int_bounds_and_sub ha hb hab P).2.2
      have hsub' := (eval₂_int_bounds_and_sub hb ha hab.symm P).2.2
      constructor
      · intro h
        exact (lt_min h hsub).trans_le (Bounded.min_le_value_of_sub _ _)
      · intro h
        exact (lt_min h hsub').trans_le (Bounded.min_le_value_of_sub _ _)
  | not φ ih => exact not_congr ih
  | and φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂

private theorem redSet_invariant {n : ℕ} (φ : RingQF n) :
    AlphaInvariant (fun _ : Fin n => (1 : Gamma M)) (redSet (M := M) φ) := by
  have key : ∀ a b : Fin n → VF M, Congruent (fun _ => (1 : Gamma M)) a b →
      a ∈ redSet φ → b ∈ redSet φ := by
    intro a b hab ⟨ha, hφa⟩
    have hb : ∀ i, (1 : Gamma M).val ≤ vfValue (b i) := fun i =>
      (le_min (ha i) (hab i).le).trans (Bounded.min_le_value_of_sub (a i) (b i))
    exact ⟨hb, (holdsRes_congr ha hb hab φ).mp hφa⟩
  exact fun a b hab => ⟨key a b hab, key b a hab.symm⟩

private theorem redSet_proper (S : Set M) {n : ℕ} (φ : RingQF n) :
    ProperInvariant S {p : DiamondIntegral.Section2.Mixed M n 0 | p.1 ∈ redSet φ} :=
  ⟨Bounded.mixed_vf_definable (redSet_definable S φ),
    ⟨1, fun _ hp i => hp.1 i⟩,
    ⟨1, fun _ _ i => i.elim0⟩,
    fun _ => ⟨fun _ => 1, fun _ => (gamma_one_named_direct S).mono Set.subset_union_left,
      fun a b hab => redSet_invariant φ a b hab⟩⟩

private def redDefSet (S : Set M) {n : ℕ} (φ : RingQF n) :
    SpecialTransformations.DefinableGeometry.DefSet
      (SpecialTransformations.Section4.rawMixedSpace (M := M) n 0) S :=
  ⟨{p | p.1 ∈ redSet φ}, Bounded.mixed_vf_definable (redSet_definable S φ)⟩

end ModelSemantics

/-! ### Parameter-free quantifier-free code and local volume of `red⁻¹(Ȳ)` -/

section CodeAndVolume

private def inclLRV : LRV →ᴸ LRVpt := LHom.sumInl

/-- Parameter-free quantifier-free code of `red⁻¹(Ȳ) ⊆ 𝒪^n` with form `0`. -/
private def codeRed {n : ℕ} (φ : RingQF n) : VFCode 0 0 n where
  m := 0
  dom := inclLRV.onFormula ((lrvRedInner φ).relabel (fun i : Fin n => Sum.inr (Sum.inl i)))
  form := FormCode.zero

private theorem codeRed_isQF {n : ℕ} (φ : RingQF n) : (codeRed φ).IsQF :=
  ⟨isQF_onBoundedFormula inclLRV (isQF_relabel _ (isQF_lrvRedInner φ)), fun j => j.elim0⟩

private theorem codeRed_realizes {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) (S : PaperBase M)
    {n : ℕ} (φ : RingQF n)
    (X : DiamondCategory.VFObject (S.base : Set M) n)
    (hl : X.labels = 0)
    (hmem : ∀ (x : Fin n → VF M) (t : Fin X.labels → CanonicalRV.RVSort M),
      (x, t) ∈ X.carrier.carrier ↔ (∀ i, (1 : Gamma M).val ≤ vfValue (x i)) ∧ φ.HoldsRes x)
    (hform : ∀ z : X.carrier, gammaMapValue X.form z = 1) :
    (codeRed φ).RealizesIn hc S.toGammaGroundContext.base ϖ noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc X) := by
  refine ⟨hl, fun x t => ?_, fun w => ⟨Fin.elim0, fun j => j.elim0, ?_⟩⟩
  · change (x, fun j => t (Fin.cast hl j)) ∈ X.carrier.carrier ↔ _
    rw [hmem x (fun j => t (Fin.cast hl j))]
    change _ ↔ (inclLRV.onFormula ((lrvRedInner φ).relabel (fun i => Sum.inr (Sum.inl i)))).Realize
      (M := PaperI.Section2.Pointed M ϖ) _
    rw [LHom.realize_onFormula, Formula.realize_relabel]
    exact (realize_lrvRedInner_model φ x).symm
  · have h1 : DiamondIntegral.Section3.gammaGroundFormValue
        (Corollary727.forgetMVF S.toGammaGroundContext hc X).form w =
        gammaMapValue X.form w := rfl
    rw [h1, hform w]
    exact (show (∏ j : Fin 0, Fin.elim0 j : Γ M) = 1 from Finset.prod_of_isEmpty _).symm

private theorem realize_lrvPoly_local (L : PointedLocalField) {n : ℕ}
    (x : Fin n → L.carrier) (P : MvPolynomial (Fin n) ℤ) :
    (lrvPoly Term.var P).realize (M := L.K) (fun i => Sum.inl (x i)) =
      Sum.inl (MvPolynomial.eval₂ (Int.castRingHom L.carrier) x P) :=
  realize_lrvPoly_emb (fun i => (Sum.inl (x i) : L.K)) (Sum.inl : L.carrier → L.K)
    (ACVFQE.Models.ConcreteValued.vfZero_eq (vL L.carrier)).symm
    (ACVFQE.Models.ConcreteValued.vfOne_eq (vL L.carrier)).symm
    (fun a b => (ACVFQE.Models.ConcreteValued.vfAdd_eq (vL L.carrier) a b).symm)
    (fun a => (ACVFQE.Models.ConcreteValued.vfNeg_eq (vL L.carrier) a).symm)
    (fun a b => (ACVFQE.Models.ConcreteValued.vfMul_eq (vL L.carrier) a b).symm)
    Term.var x (fun _ => rfl) P

private theorem realize_lrvAllIntegers_local (L : PointedLocalField) {n : ℕ}
    (x : Fin n → L.carrier) :
    (lrvAllIntegers n).Realize (M := L.K) (fun i => Sum.inl (x i)) ↔
      ∀ i, x i ∈ integers L.carrier := by
  rw [lrvAllIntegers, realize_lrvFinAnd]
  refine forall_congr' fun i => ?_
  rw [realize_lrvLe, realize_lrvRVOne, realize_lrvRv, Term.realize_var,
    ACVFQE.Models.ConcreteValued.rvOne_eq, ACVFQE.Models.ConcreteValued.rvMap_eq,
    ACVFQE.Models.ConcreteValued.le_inr, _root_.RVCalc.vrv_rv,
    ACVFQE.Models.ConcreteValued.value_one]
  rfl

private theorem eval₂_integers_coe (L : PointedLocalField) {n : ℕ}
    (x : Fin n → 𝒪[L.carrier]) (P : MvPolynomial (Fin n) ℤ) :
    ((MvPolynomial.eval₂ (Int.castRingHom 𝒪[L.carrier]) x P : 𝒪[L.carrier]) : L.carrier) =
      MvPolynomial.eval₂ (Int.castRingHom L.carrier) (fun i => (x i : L.carrier)) P := by
  let emb : 𝒪[L.carrier] →+* L.carrier := algebraMap 𝒪[L.carrier] L.carrier
  change emb (MvPolynomial.eval₂ (Int.castRingHom 𝒪[L.carrier]) x P) = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp : emb.comp (Int.castRingHom 𝒪[L.carrier]) = Int.castRingHom L.carrier :=
    Subsingleton.elim _ _
  rw [hcomp]
  rfl

private theorem residue_eval₂_integers (L : PointedLocalField) {n : ℕ}
    (x : Fin n → 𝒪[L.carrier]) (P : MvPolynomial (Fin n) ℤ) :
    IsLocalRing.residue 𝒪[L.carrier] (MvPolynomial.eval₂ (Int.castRingHom 𝒪[L.carrier]) x P) =
      MvPolynomial.eval₂ (Int.castRingHom 𝓀[L.carrier])
        (fun i => IsLocalRing.residue 𝒪[L.carrier] (x i)) P := by
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (IsLocalRing.residue 𝒪[L.carrier]).comp (Int.castRingHom 𝒪[L.carrier]) =
      Int.castRingHom 𝓀[L.carrier] := Subsingleton.elim _ _
  rw [hcomp]

private theorem realize_lrvHoldsRes_local (L : PointedLocalField) {n : ℕ}
    (φ : RingQF n) (x : Fin n → 𝒪[L.carrier]) :
    (lrvHoldsRes φ).Realize (M := L.K) (fun i => Sum.inl (x i : L.carrier)) ↔
      φ.Holds (fun i => IsLocalRing.residue 𝒪[L.carrier] (x i)) := by
  induction φ with
  | eq P =>
      rw [lrvHoldsRes, Formula.realize_not, realize_lrvLe, realize_lrvRv, realize_lrvRVOne,
        realize_lrvPoly_local, ACVFQE.Models.ConcreteValued.rvMap_eq,
        ACVFQE.Models.ConcreteValued.rvOne_eq, ACVFQE.Models.ConcreteValued.le_inr,
        _root_.RVCalc.vrv_rv, ACVFQE.Models.ConcreteValued.value_one, not_le,
        ← eval₂_integers_coe L x P, ← Valuation.mem_maximalIdeal_iff,
        ← IsLocalRing.residue_eq_zero_iff]
      change IsLocalRing.residue 𝒪[L.carrier]
        (MvPolynomial.eval₂ (Int.castRingHom 𝒪[L.carrier]) x P) = 0 ↔ _
      rw [residue_eval₂_integers L x P, RingQF.Holds]
  | not φ ih =>
      rw [lrvHoldsRes, Formula.realize_not, ih, RingQF.Holds]
  | and φ ψ ih₁ ih₂ =>
      rw [lrvHoldsRes, Formula.realize_inf, ih₁, ih₂, RingQF.Holds]
  | or φ ψ ih₁ ih₂ =>
      rw [lrvHoldsRes, Formula.realize_sup, ih₁, ih₂, RingQF.Holds]

open scoped Pointwise in
private theorem codeRed_volL (L : PointedLocalField) {n : ℕ} (φ : RingQF n) :
    (codeRed φ).volL L Fin.elim0 Fin.elim0 =
      (Nat.card {y : Fin n → 𝓀[L.carrier] // φ.Holds y} : ℝ≥0∞) := by
  let : Unique (Fin (codeRed φ).m → L.RV) := by
    change Unique (Fin 0 → L.RV)
    infer_instance
  rw [VFCode.volL, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  have hw (x : Fin n → L.carrier) (t : Fin (codeRed φ).m → L.RV) :
      (codeRed φ).formL L Fin.elim0 Fin.elim0 x t = 0 := by
    change (∑ j : Fin 0,
      ((codeRed φ).form.pres j).valueL L ((codeRed φ).assignL L Fin.elim0 Fin.elim0 x t)) = 0
    exact Finset.sum_of_isEmpty _
  have hq : qpowQ L.carrier 0 = 1 :=
    (qpowQ_coe_int (L := L.carrier) 0).trans qpow_zero
  simp only [hw, hq, setLIntegral_one]
  -- Decompose the fibre into cosets of `𝔪_L^n` indexed by `Ȳ(𝕜_L)`.
  choose rep hrep using (IsLocalRing.residue_surjective (R := 𝒪[L.carrier]))
  let coset1 (c : 𝓀[L.carrier]) : Set L.carrier := (rep c : L.carrier) +ᵥ maxIdeal L.carrier
  have hcoset1 (c : 𝓀[L.carrier]) (a : 𝒪[L.carrier]) :
      (a : L.carrier) ∈ coset1 c ↔ IsLocalRing.residue 𝒪[L.carrier] a = c := by
    change _ ∈ (rep c : L.carrier) +ᵥ _ ↔ _
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    change vL L.carrier (↑(a - rep c) : L.carrier) < 1 ↔ _
    rw [← Valuation.mem_maximalIdeal_iff, ← IsLocalRing.residue_eq_zero_iff,
      map_sub, sub_eq_zero]
    change IsLocalRing.residue 𝒪[L.carrier] a = IsLocalRing.residue 𝒪[L.carrier] (rep c) ↔ _
    rw [hrep]
  have hsub1 (c : 𝓀[L.carrier]) : coset1 c ⊆ integers L.carrier := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Set.mem_vadd_set.mp ha
    change vL L.carrier u < 1 at hu
    exact (rep c + (⟨u, hu.le⟩ : 𝒪[L.carrier])).property
  let coset (y : Fin n → 𝓀[L.carrier]) : Set (Fin n → L.carrier) :=
    Set.univ.pi fun i => coset1 (y i)
  have hfib_mem (t : Fin (codeRed φ).m → L.RV) (x : Fin n → L.carrier) :
      x ∈ (codeRed φ).fibreL L Fin.elim0 Fin.elim0 t ↔
        ∃ hx : ∀ i, x i ∈ integers L.carrier,
          φ.Holds (fun i => IsLocalRing.residue 𝒪[L.carrier] ⟨x i, hx i⟩) := by
    change (inclLRV.onFormula ((lrvRedInner φ).relabel (fun i => Sum.inr (Sum.inl i)))).Realize
      (M := PaperI.Section2.Pointed L.K L.pt) _ ↔ _
    rw [LHom.realize_onFormula, Formula.realize_relabel]
    change (lrvRedInner φ).Realize (M := L.K) (fun i => Sum.inl (x i)) ↔ _
    rw [lrvRedInner, Formula.realize_inf, realize_lrvAllIntegers_local]
    constructor
    · rintro ⟨hx, hφ⟩
      refine ⟨hx, ?_⟩
      exact (realize_lrvHoldsRes_local L φ (fun i => ⟨x i, hx i⟩)).mp hφ
    · rintro ⟨hx, hφ⟩
      exact ⟨hx, (realize_lrvHoldsRes_local L φ (fun i => ⟨x i, hx i⟩)).mpr hφ⟩
  have hcover (t : Fin (codeRed φ).m → L.RV) : (codeRed φ).fibreL L Fin.elim0 Fin.elim0 t =
      ⋃ y : {y : Fin n → 𝓀[L.carrier] // φ.Holds y}, coset y.val := by
    ext x
    rw [hfib_mem t, Set.mem_iUnion]
    constructor
    · rintro ⟨hx, hφ⟩
      refine ⟨⟨fun i => IsLocalRing.residue 𝒪[L.carrier] ⟨x i, hx i⟩, hφ⟩, ?_⟩
      intro i _
      exact (hcoset1 _ ⟨x i, hx i⟩).mpr rfl
    · rintro ⟨⟨y, hy⟩, hx⟩
      have hxint : ∀ i, x i ∈ integers L.carrier := fun i => hsub1 (y i) (hx i trivial)
      refine ⟨hxint, ?_⟩
      have hres : (fun i => IsLocalRing.residue 𝒪[L.carrier] ⟨x i, hxint i⟩) = y :=
        funext fun i => (hcoset1 (y i) ⟨x i, hxint i⟩).mp (hx i trivial)
      rwa [hres]
  have hdisj : Pairwise fun y₁ y₂ : {y : Fin n → 𝓀[L.carrier] // φ.Holds y} =>
      Disjoint (coset y₁.val) (coset y₂.val) := by
    intro y₁ y₂ hne
    refine Set.disjoint_left.2 fun {x} hx₁ hx₂ => hne ?_
    apply Subtype.ext
    funext i
    have hi : x i ∈ integers L.carrier := hsub1 (y₁.val i) (hx₁ i trivial)
    exact ((hcoset1 (y₁.val i) ⟨x i, hi⟩).mp (hx₁ i trivial)).symm.trans
      ((hcoset1 (y₂.val i) ⟨x i, hi⟩).mp (hx₂ i trivial))
  have hmeas (y : {y : Fin n → 𝓀[L.carrier] // φ.Holds y}) : MeasurableSet (coset y.val) :=
    MeasurableSet.univ_pi fun i => ((isOpen_maxIdeal L.carrier).vadd (rep (y.val i) : L.carrier)).measurableSet
  rw [hcover, measure_iUnion hdisj hmeas]
  have hvol (y : {y : Fin n → 𝓀[L.carrier] // φ.Holds y}) :
      haarPi L.carrier n (coset y.val) = 1 := by
    rw [haarPi_pi]
    simp only [coset1, haar_vadd, haar_maxIdeal, Finset.prod_const_one]
  simp only [hvol]
  let _ := Fintype.ofFinite {y : Fin n → 𝓀[L.carrier] // φ.Holds y}
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card]

end CodeAndVolume

end LRVResidue

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)
  (ϖv : VF M) (hϖv : ϖv.val = ϖ) (hϖ0 : ϖv ≠ 0)

/-- **`red⁻¹(Ȳ) ⊆ 𝒪^n`** with the form `0`, an object of `μVF^⋄[n]` over `𝕊_ϖ`. -/
def redObject {n : ℕ} (φ : RingQF n) : DiamondCategory.VFObject (S.base : Set M) n where
  labels := 0
  carrier := redDefSet (S.base : Set M) φ
  form := constantPresentedMap (redDefSet (S.base : Set M) φ) (1 : Gamma M)
    (gamma_named_singleton 1 (gamma_one_named_direct (S.base : Set M)))
  proper := redSet_proper (S.base : Set M) φ
  formCovariant _ := ⟨fun _ => 1,
    fun _ => (gamma_one_named_direct (S.base : Set M)).mono Set.subset_union_left,
    fun _ _ _ _ _ => rfl⟩
  finiteRV _ := Set.toFinite _

theorem redObject_mem {n : ℕ} (φ : RingQF n) (x : Fin n → VF M)
    (t : Fin (redObject S φ).labels → CanonicalRV.RVSort M) :
    (x, t) ∈ (redObject S φ).carrier.carrier ↔
      (∀ i, (1 : Gamma M).val ≤ vfValue (x i)) ∧ φ.HoldsRes x := by
  have _ := (inferInstance : CharZero (VF M))
  exact Iff.rfl

theorem redObject_labels {n : ℕ} (φ : RingQF n) : (redObject S φ).labels = 0 := by
  have _ := (inferInstance : CharZero (VF M))
  rfl

theorem redObject_form {n : ℕ} (φ : RingQF n) (z : (redObject S φ).carrier) :
    gammaMapValue (redObject S φ).form z = 1 := by
  have _ := (inferInstance : CharZero (VF M))
  rfl

/-- `⟦Ȳ⟧ = 𝐨₀⁻ⁿ [red⁻¹(Ȳ)] = (𝐨₀ √u⁻¹)⁻ⁿ · [red⁻¹(Ȳ)] √u⁻ⁿ` in `KRC_{𝕊_ϖ}`. -/
def resClass {n : ℕ} (φ : RingQF n) : KRC hc (S.base : Set M) :=
  ((qInvUnit hc S)⁻¹ : (KRC hc (S.base : Set M))ˣ) ^ n *
    Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (redObject S φ))

/-- **Proposition 3.2 (3).** `sp(⟦Ȳ⟧) = |Ȳ(𝕜_L)|`, where `Ȳ(𝕜_L)` is the set defined in the residue
field of `L` by the formula of `Ȳ`. -/
theorem proposition_3_2_3 {n : ℕ} (φ : RingQF n) :
    sp hc ϖ hU S hS hhens (resClass hc S φ) =
      ↑(fun L : PointedLocalField => (Nat.card {y : Fin n → 𝓀[L.carrier] // φ.Holds y} : ℝ)) := by
  have hreal := codeRed_realizes hc ϖ S φ (redObject S φ) (redObject_labels S φ)
    (redObject_mem S φ) (redObject_form S φ)
  have hred := (sp_cls hc ϖ hU S hS hhens (redObject S φ) (codeRed φ) (codeRed_isQF φ) hreal).2
  have hqD : sp hc ϖ hU S hS hhens (Bounded.qD hc (ModelValueGroup M) (S.base : Set M)) =
      qGerm (fun _ => 1 / 2) :=
    (proposition_3_2_1_q hc ϖ hU S hS hhens).1
  unfold resClass
  rw [map_mul, map_pow]
  change (sp hc ϖ hU S hS hhens (Bounded.qD hc (ModelValueGroup M) (S.base : Set M))) ^ n *
      sp hc ϖ hU S hS hhens
        (Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (redObject S φ))) = _
  rw [hqD, hred]
  apply congrArg (fun f : PointedLocalField → ℝ => (f : Filter.Germ largeP ℝ))
  funext L
  have hqpos : (0 : ℝ) < (L.q : ℕ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  change (((L.q : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ n *
      (qInvSqrt L.carrier ^ n * ((codeRed φ).volL L Fin.elim0 Fin.elim0).toReal) = _
  rw [codeRed_volL L φ, ENNReal.toReal_natCast, ← mul_assoc, ← mul_pow, qInvSqrt]
  change ((((L.q : ℕ) : ℝ) ^ (1 / 2 : ℝ)) * (((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) ^ n *
      (Nat.card {y : Fin n → 𝓀[L.carrier] // φ.Holds y} : ℝ) = _
  rw [← Real.rpow_add hqpos]
  norm_num

end Pointed

end SpecializingHK.PaperIII.Section3
