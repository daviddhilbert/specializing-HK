import SpecializingHK.PaperI.Section5.RVForms

/-!
# Paper I, Remark 5.5 (parenthetical): change of `RV` presentation and form-lifting obstruction

Remark 5.5 notes that an object with an `RV`-valued volume form that is bounded in the sense of
[Hrushovski–Kazhdan, Definition 8.12] (`IsHKBounded`: valuations of all `VF` coordinates, all `RV`
coordinates, and the volume form are bounded from below) maps via `toGamma` to an object bounded in
the sense of Definition 5.1 (`IsBounded`: valuations of all `VF` coordinates and the `Γ`-form are
bounded from below), and adds parenthetically:

> *(The definition above does not bound the coordinates in `RV`, so the converse holds only up to a
> change of presentation; it is not needed.)*

This module proves the converse for objects with `RV`-valued forms and gives a counterexample
to a lifting assertion for arbitrary `Γ`-forms.

1. **Parameter-free `RV`-coordinate re-presentation** (`rvRePresentInv`, `rvFormRePresent`,
   `objRePresent`): with `RV`-coordinates allowed to take the value `∞`, the definable injection sending
   `t ↦ (t, 1)` when `vrv(t) ≥ 1` and `t ↦ (t⁻¹, 0)` when `vrv(t) < 1` lands in `{vrv ≥ 1}²`
   (since `vrv(0) = ∞ ≥ 1` and `vrv(t⁻¹) > 1` when `vrv(t) < 1`). Applied coordinatewise to the
   `RV` labels while fixing `VF^k` identically, it produces an isomorphism with Jacobian `1`
   whose target has every `RV` coordinate bounded below by `1 ∈ Γ(𝕊)`.
2. **Exact converse for objects with `RV`-valued forms**
   (`rvForm_exists_hkBounded_iso_of_isBounded_toGamma`): for every `k` and every
   `A : RVFormData hc S k`, if `IsBounded hc S A.toGamma` then `A` is isomorphic in `RVFormIso`
   (hence `A.toGamma` is isomorphic in `μVF^bdd[k]`) to an HK-bounded object `B : HKBddObj hc S k`.
3. **Bounding `RV` coordinates of every bounded `μVF[k]` object**
   (`bddObj_exists_rvBounded_iso`, `bddObj_exists_hkBounded_lift_of_formLift`): every bounded
   object `A : BddObj hc S k` is isomorphic in `μVF[k]` to a *fully bounded* object `A'`
   (`IsFullBounded`: `VF` coordinates, `RV` coordinates, and `Γ`-form all bounded below by some
   `γ ∈ Γ(𝕊)`); whenever `A`'s `Γ`-form lifts definably to `RV^×`, `A` is isomorphic in `μVF[k]`
   to `B.toGamma` for an HK-bounded `B : HKBddObj hc S k`.
4. **Concrete example** (`exampleUnboundedRV`): `{(x, rv(1/x)) : 0 ≠ x ∈ 𝔪}` with `RV`-form `1`
   satisfies `IsBounded A.toGamma`, fails `IsHKBounded A`, and is isomorphic in `RVFormIso` to an
   HK-bounded object after changing its `RV` presentation.
5. **Obstruction to lifting arbitrary bounded `μVF[k]` objects to `RVFormData`**
   (`exists_bddObj_not_iso_toGamma`, `exists_bddObj_not_iso_toGamma_pointed`): over any base `𝕊`
   whose value group `Γ(𝕊)` is not divisible (in particular over `𝕊_ϖ`, where `Γ(𝕊_ϖ) = ℤ vv(ϖ)`),
   the degree-`0` point with constant `Γ`-form `γ ∈ (ℚ ⊗ Γ(𝕊)) \ Γ(𝕊)` (`1 ≤ γ`) is bounded
   (even with `arity = 0`), yet is not isomorphic in `μVF[0]` to `B.toGamma` for any
   `B : RVFormData hc S 0` (HK-bounded or not), because a definable `RV^×`-form on an `𝕊`-definable
   singleton takes its value in `RV(dcl(𝕊)) = RV(𝕊)`, whose valuations lie in `Γ(𝕊)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue)

namespace SpecializingHK.PaperI.Section5

open SpecializingHK.PaperI.Section2

/-! ### Elementary `LRV` formulas -/

section FormulaHelpers

variable {M : Type} [LRV.Structure M]

private def rvOneTerm {α : Type} : LRV.Term α := Term.func Fn.rvOne Fin.elim0
private def rvZeroTerm {α : Type} : LRV.Term α := Term.func Fn.rvZero Fin.elim0
private def rvMapTerm {α : Type} (i : α) : LRV.Term α := Term.func Fn.rvMap ![Term.var i]
private def rvInvVarTerm {α : Type} (i : α) : LRV.Term α := Term.func Fn.rvInv ![Term.var i]
private def rvInvMapTerm {α : Type} (i : α) : LRV.Term α := Term.func Fn.rvInv ![rvMapTerm i]
private def rvLeForm {α : Type} (a b : LRV.Term α) : LRV.Formula α :=
  Relations.formula₂ Rel.rvLe a b

private def rvPowTerm {α : Type} : ℕ → LRV.Term α → LRV.Term α
  | 0, _ => rvOneTerm
  | n + 1, t => Term.func Fn.rvMul ![t, rvPowTerm n t]

private theorem realize_rvOneTerm {α : Type} (z : α → M) :
    (rvOneTerm : LRV.Term α).realize z = iRVOne := by
  change Structure.funMap (L := LRV) Fn.rvOne _ = Structure.funMap (L := LRV) Fn.rvOne _
  congr
  funext i
  exact i.elim0

private theorem realize_rvZeroTerm {α : Type} (z : α → M) :
    (rvZeroTerm : LRV.Term α).realize z = iRVZero := by
  change Structure.funMap (L := LRV) Fn.rvZero _ = Structure.funMap (L := LRV) Fn.rvZero _
  congr
  funext i
  exact i.elim0

private theorem realize_rvMapTerm {α : Type} (i : α) (z : α → M) :
    (rvMapTerm i).realize z = iRv (z i) :=
  Term.realize_functions_apply₁ (L := LRV) (f := Fn.rvMap) (t := Term.var i) (v := z)

private theorem realize_rvInvVarTerm {α : Type} (i : α) (z : α → M) :
    (rvInvVarTerm i).realize z = iRVInvFn (z i) :=
  Term.realize_functions_apply₁ (L := LRV) (f := Fn.rvInv) (t := Term.var i) (v := z)

private theorem realize_rvInvMapTerm {α : Type} (i : α) (z : α → M) :
    (rvInvMapTerm i).realize z = iRVInvFn (iRv (z i)) :=
  (Term.realize_functions_apply₁ (L := LRV) (f := Fn.rvInv) (t := rvMapTerm i) (v := z)).trans
    (congrArg iRVInvFn (realize_rvMapTerm i z))

private theorem realize_rvLeForm {α : Type} (a b : LRV.Term α) (z : α → M) :
    (rvLeForm a b).Realize z ↔ iLe (a.realize z) (b.realize z) := by
  change _ ↔ Structure.RelMap (L := LRV) Rel.rvLe ![a.realize z, b.realize z]
  exact Formula.realize_rel₂ (R := Rel.rvLe) (t₁ := a) (t₂ := b) (v := z)

private def conjList {α : Type} (l : List (LRV.Formula α)) : LRV.Formula α :=
  l.foldr (· ⊓ ·) ⊤

private theorem realize_conjList {α : Type} (l : List (LRV.Formula α)) (z : α → M) :
    (conjList l).Realize z ↔ ∀ φ ∈ l, φ.Realize z := by
  induction l with
  | nil =>
    simp only [conjList, List.foldr_nil, Formula.realize_top, List.not_mem_nil, false_implies,
      implies_true]
  | cons a t ih =>
    simp only [conjList, List.foldr_cons, Formula.realize_inf, List.forall_mem_cons]
    exact and_congr Iff.rfl ih

private theorem definableOfEmptyFormula {Q : Space LRV M} {A : Set Q.Carrier}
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

end FormulaHelpers

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-! ### `Γ` and `RV` order arithmetic -/

section OrderHelpers

private theorem realize_rvPowTerm {α : Type} (n : ℕ) (t : LRV.Term α) (z : α → M)
    (r : CanonicalRV.RVSort M) (hr : t.realize z = r.val) :
    (rvPowTerm n t).realize z = (r ^ n).val := by
  induction n with
  | zero =>
    rw [rvPowTerm, realize_rvOneTerm, pow_zero, RVOperations.one_val]
  | succ n ih =>
    rw [rvPowTerm, Term.realize_func]
    have harg : (fun i : Fin 2 => (![t, rvPowTerm n t] i).realize z) = ![r.val, (r ^ n).val] := by
      funext i
      fin_cases i
      · exact hr
      · exact ih
    rw [harg]
    change iRVMul r.val (r ^ n).val = (r ^ (n + 1)).val
    rw [pow_succ', RVOperations.mul_val]

private theorem gamma_mul_lt_mul {a b c d : Γ M} (hab : a < b) (hcd : c < d) :
    a * c < b * d := by
  have hle : a * c ≤ b * d := mul_le_mul' hab.le hcd.le
  refine lt_of_le_of_ne hle fun heq => ?_
  have h1 : a * c ≤ b * c := mul_le_mul' hab.le le_rfl
  have h2 : b * c ≤ b * d := mul_le_mul' le_rfl hcd.le
  have hbc : a * c = b * c := le_antisymm h1 (heq ▸ h2)
  exact ne_of_lt hab (mul_right_cancel hbc)

private theorem gamma_one_lt_inv {g : Γ M} (hg : g < 1) : 1 < g⁻¹ := by
  by_contra hle
  have hle' : g⁻¹ ≤ 1 := not_lt.mp hle
  have hmul : g * g⁻¹ ≤ g * 1 := mul_le_mul' le_rfl hle'
  rw [mul_inv_cancel, mul_one] at hmul
  exact not_lt_of_ge hmul hg

private theorem gamma_inv_lt_one {g : Γ M} (hg : 1 < g) : g⁻¹ < 1 := by
  by_contra hle
  have hle' : 1 ≤ g⁻¹ := not_lt.mp hle
  have hmul : g * 1 ≤ g * g⁻¹ := mul_le_mul' le_rfl hle'
  rw [mul_one, mul_inv_cancel] at hmul
  exact not_lt_of_ge hmul hg

private theorem gamma_pow_lt_pow {a b : Γ M} (hab : a < b) {n : ℕ} (hn : 0 < n) :
    a ^ n < b ^ n :=
  pow_lt_pow_left' (M := Γ M) hn.ne' hab

private theorem pow_injective_gamma {n : ℕ} (hn : 0 < n) {x y : Γ M} (h : x ^ n = y ^ n) :
    x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd h (ne_of_lt (gamma_pow_lt_pow hlt hn))
  · exact heq
  · exact absurd h (ne_of_gt (gamma_pow_lt_pow hgt hn))

private theorem rv_ne_zero_of_vrv_lt_one {t : CanonicalRV.RVSort M}
    (h : Values.vrv t < (1 : Γ M).val) : t ≠ 0 := by
  intro ht
  rw [ht] at h
  exact not_lt_of_ge (le_vrv_zero (1 : Γ M)) h

private theorem one_lt_vrv_inv_of_vrv_lt_one {t : CanonicalRV.RVSort M}
    (h : Values.vrv t < (1 : Γ M).val) : (1 : Γ M).val < Values.vrv t⁻¹ := by
  have ht0 : t ≠ 0 := rv_ne_zero_of_vrv_lt_one h
  let u : (CanonicalRV.RVSort M)ˣ := Units.mk0 t ht0
  let g : Γ M := rvUnitValueHom u
  have hlt : g < 1 := h
  have hinv : (1 : Γ M) < g⁻¹ := gamma_one_lt_inv hlt
  change (1 : Γ M).val < Values.vrv (u.val)⁻¹
  have hv : Values.vrv (u.val)⁻¹ = (g⁻¹).val := by
    rw [Values.gamma_val_inv]
    exact map_inv₀ RVOperations.vrvHom u.val
  rw [hv]
  exact hinv

private theorem vrv_inv_lt_one_of_one_lt_vrv {u : CanonicalRV.RVSort M}
    (hu0 : u ≠ 0) (h : (1 : Γ M).val < Values.vrv u) : Values.vrv u⁻¹ < (1 : Γ M).val := by
  let u' : (CanonicalRV.RVSort M)ˣ := Units.mk0 u hu0
  let g : Γ M := rvUnitValueHom u'
  have hgt : 1 < g := h
  have hinv : g⁻¹ < 1 := gamma_inv_lt_one hgt
  change Values.vrv (u'.val)⁻¹ < (1 : Γ M).val
  have hv : Values.vrv (u'.val)⁻¹ = (g⁻¹).val := by
    rw [Values.gamma_val_inv]
    exact map_inv₀ RVOperations.vrvHom u'.val
  rw [hv]
  exact hinv

private theorem one_le_vrv_iff_iLe (t : CanonicalRV.RVSort M) :
    iLe iRVOne t.val ↔ (1 : Γ M).val ≤ Values.vrv t := by
  simpa only [RVOperations.one_val, RVOperations.vrv_one, Values.gamma_val_one] using
    (Values.vrv_le_iff (1 : CanonicalRV.RVSort M) t).symm

private theorem one_lt_vrv_iff_not_iLe (t : CanonicalRV.RVSort M) :
    ¬ iLe t.val iRVOne ↔ (1 : Γ M).val < Values.vrv t := by
  rw [← not_le]
  exact not_congr (by
    simpa only [RVOperations.one_val, RVOperations.vrv_one, Values.gamma_val_one] using
      (Values.vrv_le_iff t (1 : CanonicalRV.RVSort M)).symm)

private theorem rv_eq_one_iff (t : CanonicalRV.RVSort M) : t.val = iRVOne ↔ t = 1 := by
  rw [Subtype.ext_iff, RVOperations.one_val]

private theorem rv_eq_zero_iff (t : CanonicalRV.RVSort M) : t.val = iRVZero ↔ t = 0 := by
  rw [Subtype.ext_iff, RVOperations.zero_val]

end OrderHelpers

/-! ### Parameter-free `RV`-coordinate bounding re-presentation -/

section RePresentation

variable (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)

/-- The target predicate on `RV^(r + r)` for the parameter-free `RV`-coordinate bounding map
`t ↦ (t, 1)` (when `1 ≤ vrv(t)`) and `t ↦ (t⁻¹, 0)` (when `vrv(t) < 1`). -/
private def RVBoundedCoord (r : ℕ) (w : Fin (r + r) → CanonicalRV.RVSort M) : Prop :=
  ∀ j : Fin r,
    (w (Fin.natAdd r j) = 1 ∧ (1 : Γ M).val ≤ Values.vrv (w (Fin.castAdd r j))) ∨
    (w (Fin.natAdd r j) = 0 ∧ (1 : Γ M).val < Values.vrv (w (Fin.castAdd r j)) ∧
      w (Fin.castAdd r j) ≠ 0)

private theorem rvBoundedCoord_le_vrv {r : ℕ} {w : Fin (r + r) → CanonicalRV.RVSort M}
    (hw : RVBoundedCoord r w) (i : Fin (r + r)) :
    (1 : Γ M).val ≤ Values.vrv (w i) := by
  refine Fin.addCases (motive := fun i => (1 : Γ M).val ≤ Values.vrv (w i))
    (fun j => ?_) (fun j => ?_) i
  · rcases hw j with ⟨_, hle⟩ | ⟨_, hlt, _⟩
    · exact hle
    · exact hlt.le
  · rcases hw j with ⟨h1, _⟩ | ⟨h0, _, _⟩
    · rw [h1, RVOperations.vrv_one, Values.gamma_val_one]
    · rw [h0]
      exact le_vrv_zero (1 : Γ M)

private def rvBoundedCoordFormula (k r : ℕ) (j : Fin r) :
    LRV.Formula (Fin k ⊕ Fin (r + r)) :=
  let u : LRV.Term (Fin k ⊕ Fin (r + r)) := Term.var (Sum.inr (Fin.castAdd r j))
  let v : LRV.Term (Fin k ⊕ Fin (r + r)) := Term.var (Sum.inr (Fin.natAdd r j))
  (Term.equal v rvOneTerm ⊓ rvLeForm rvOneTerm u) ⊔
    (Term.equal v rvZeroTerm ⊓ ∼(rvLeForm u rvOneTerm) ⊓ ∼(Term.equal u rvZeroTerm))

/-- The definable subset of `VF^k × RV^(r + r)` forming the image of the parameter-free
`RV`-bounding injection. -/
private def rvBoundedImage (k r : ℕ) :
    GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) k (r + r)) where
  carrier := {p | RVBoundedCoord r p.2}
  definable := by
    apply GammaGroundDefinable.of_real
    refine Space.Definable.mono (rawMixedSpace k (r + r)) ?_ (Set.empty_subset _)
    let φ : LRV.Formula (Fin k ⊕ Fin (r + r)) :=
      conjList ((List.finRange r).map (rvBoundedCoordFormula k r))
    apply definableOfEmptyFormula φ
    intro z
    rw [realize_conjList]
    have hdec (i : Fin (r + r)) :
        (((rawMixedSpace (M := M) k (r + r)).decode z).2 i).val = z.val (Sum.inr i) :=
      congrFun (mixedValues_decode z) (Sum.inr i)
    constructor
    · intro h j
      have hj := h _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
      simp only [rvBoundedCoordFormula, Formula.realize_sup, Formula.realize_inf,
        Formula.realize_not, Formula.realize_equal, realize_rvLeForm, Term.realize_var,
        realize_rvOneTerm, realize_rvZeroTerm, ← hdec] at hj
      rcases hj with ⟨h1, hle⟩ | ⟨⟨h0, hlt⟩, hnz⟩
      · exact Or.inl ⟨(rv_eq_one_iff _).mp h1, (one_le_vrv_iff_iLe _).mp hle⟩
      · exact Or.inr ⟨(rv_eq_zero_iff _).mp h0, (one_lt_vrv_iff_not_iLe _).mp hlt,
          fun he => hnz ((rv_eq_zero_iff _).mpr he)⟩
    · intro h ψ hψ
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
      simp only [rvBoundedCoordFormula, Formula.realize_sup, Formula.realize_inf,
        Formula.realize_not, Formula.realize_equal, realize_rvLeForm, Term.realize_var,
        realize_rvOneTerm, realize_rvZeroTerm, ← hdec]
      rcases h j with ⟨h1, hle⟩ | ⟨h0, hlt, hnz⟩
      · exact Or.inl ⟨(rv_eq_one_iff _).mpr h1, (one_le_vrv_iff_iLe _).mpr hle⟩
      · exact Or.inr ⟨⟨(rv_eq_zero_iff _).mpr h0, (one_lt_vrv_iff_not_iLe _).mpr hlt⟩,
          fun he => hnz ((rv_eq_zero_iff _).mp he)⟩

/-- The inverse map `rvBoundedImage k r → VF^k × RV^r`, fixing `VF^k` identically and decoding each
pair `(u_j, v_j)` as `u_j` (when `v_j = 1`) or `u_j⁻¹` (when `v_j = 0`). -/
private def rvRePresentDecodeFun (k r : ℕ) (p : (rawMixedSpace (M := M) k (r + r)).Carrier) :
    (rawMixedSpace (M := M) k r).Carrier :=
  (p.1, fun j => if p.2 (Fin.natAdd r j) = 1 then p.2 (Fin.castAdd r j)
    else (p.2 (Fin.castAdd r j))⁻¹)

/-- The forward map `VF^k × RV^r → VF^k × RV^(r + r)`, fixing `VF^k` identically and sending each
`t_j` to `(t_j, 1)` when `vrv(t_j) ≥ 1` and `(t_j⁻¹, 0)` when `vrv(t_j) < 1`. -/
private def rvRePresentEncodeFun (k r : ℕ) (q : (rawMixedSpace (M := M) k r).Carrier) :
    (rawMixedSpace (M := M) k (r + r)).Carrier :=
  (q.1, Fin.addCases
    (fun j => if (1 : Γ M).val ≤ Values.vrv (q.2 j) then q.2 j else (q.2 j)⁻¹)
    (fun j => if (1 : Γ M).val ≤ Values.vrv (q.2 j) then (1 : CanonicalRV.RVSort M) else 0))

private theorem rvRePresentEncode_mem (k r : ℕ) (q : (rawMixedSpace (M := M) k r).Carrier) :
    RVBoundedCoord r (rvRePresentEncodeFun k r q).2 := by
  intro j
  simp only [rvRePresentEncodeFun, Fin.addCases_left, Fin.addCases_right]
  by_cases h : (1 : Γ M).val ≤ Values.vrv (q.2 j)
  · simp only [ite_eq_left h]
    exact Or.inl ⟨trivial, h⟩
  · have hlt : Values.vrv (q.2 j) < (1 : Γ M).val := not_le.mp h
    simp only [ite_eq_right h]
    exact Or.inr ⟨trivial, one_lt_vrv_inv_of_vrv_lt_one hlt,
      inv_ne_zero (rv_ne_zero_of_vrv_lt_one hlt)⟩

private theorem rvRePresentDecode_encode (k r : ℕ) (q : (rawMixedSpace (M := M) k r).Carrier) :
    rvRePresentDecodeFun k r (rvRePresentEncodeFun k r q) = q := by
  apply Prod.ext
  · rfl
  · funext j
    simp only [rvRePresentDecodeFun, rvRePresentEncodeFun, Fin.addCases_left, Fin.addCases_right]
    by_cases h : (1 : Γ M).val ≤ Values.vrv (q.2 j)
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, zero_ne_one, inv_inv]

private theorem rvRePresentEncode_decode (k r : ℕ)
    {p : (rawMixedSpace (M := M) k (r + r)).Carrier} (hp : RVBoundedCoord r p.2) :
    rvRePresentEncodeFun k r (rvRePresentDecodeFun k r p) = p := by
  apply Prod.ext
  · rfl
  · funext i
    refine Fin.addCases
      (motive := fun i => (rvRePresentEncodeFun k r (rvRePresentDecodeFun k r p)).2 i = p.2 i)
      (fun j => ?_) (fun j => ?_) i
    · simp only [rvRePresentEncodeFun, rvRePresentDecodeFun, Fin.addCases_left]
      rcases hp j with ⟨h1, hle⟩ | ⟨h0, hlt, hnz⟩
      · simp only [h1, hle, ↓reduceIte]
      · have hne : p.2 (Fin.natAdd r j) ≠ 1 := by rw [h0]; exact zero_ne_one
        have hnle : ¬ (1 : Γ M).val ≤ Values.vrv (p.2 (Fin.castAdd r j))⁻¹ :=
          not_le.mpr (vrv_inv_lt_one_of_one_lt_vrv hnz hlt)
        simp only [hne, hnle, ↓reduceIte, inv_inv]
    · simp only [rvRePresentEncodeFun, rvRePresentDecodeFun, Fin.addCases_right]
      rcases hp j with ⟨h1, hle⟩ | ⟨h0, hlt, hnz⟩
      · simp only [h1, hle, ↓reduceIte]
      · have hnle : ¬ (1 : Γ M).val ≤ Values.vrv (p.2 (Fin.castAdd r j))⁻¹ :=
          not_le.mpr (vrv_inv_lt_one_of_one_lt_vrv hnz hlt)
        simp only [h0, zero_ne_one, hnle, ↓reduceIte]

/-- The parameter-free definable bijection `rvBoundedImage k r ≃ VF^k × RV^r` fixing `VF^k`
identically. -/
private def rvRePresentInv (k r : ℕ) :
    GammaGroundBijection (rvBoundedImage hc S k r)
      (GammaGroundDefSet.univ hc S.toGammaGroundContext.base (rawMixedSpace (M := M) k r)) where
  map :=
    { toFun := fun p => ⟨rvRePresentDecodeFun k r p.val, Set.mem_univ _⟩
      graph_definable := by
        apply GammaGroundDefinable.of_real
        let P := rawMixedSpace (M := M) k (r + r)
        let Q := rawMixedSpace (M := M) k r
        refine Space.Definable.mono (P.prod Q) ?_ (Set.empty_subset _)
        let domForms : List (LRV.Formula (P.Index ⊕ Q.Index)) :=
          (List.finRange r).map fun j =>
            (rvBoundedCoordFormula k r j).relabel Sum.inl
        let vfForms : List (LRV.Formula (P.Index ⊕ Q.Index)) :=
          (List.finRange k).map fun i =>
            (Term.var (Sum.inl (Sum.inl i))).equal (Term.var (Sum.inr (Sum.inl i)))
        let rvForms : List (LRV.Formula (P.Index ⊕ Q.Index)) :=
          (List.finRange r).map fun j =>
            let u : LRV.Term (P.Index ⊕ Q.Index) := Term.var (Sum.inl (Sum.inr (Fin.castAdd r j)))
            let v : LRV.Term (P.Index ⊕ Q.Index) := Term.var (Sum.inl (Sum.inr (Fin.natAdd r j)))
            let t : LRV.Term (P.Index ⊕ Q.Index) := Term.var (Sum.inr (Sum.inr j))
            ((v.equal rvOneTerm) ⊓ (t.equal u)) ⊔
              ((v.equal rvZeroTerm) ⊓ (t.equal (rvInvVarTerm (Sum.inl (Sum.inr (Fin.castAdd r j))))))
        let φ : LRV.Formula (P.Index ⊕ Q.Index) := conjList (domForms ++ vfForms ++ rvForms)
        apply definableOfEmptyFormula φ
        intro z
        let p : (rawMixedSpace (M := M) k (r + r)).Carrier :=
          (rawMixedSpace (M := M) k (r + r)).decode ⟨z.val ∘ Sum.inl, z.property.1⟩
        let q : (rawMixedSpace (M := M) k r).Carrier :=
          (rawMixedSpace (M := M) k r).decode ⟨z.val ∘ Sum.inr, z.property.2⟩
        have hvfL (i : Fin k) : (p.1 i).val = z.val (Sum.inl (Sum.inl i)) :=
          congrFun (mixedValues_decode ⟨z.val ∘ Sum.inl, z.property.1⟩) (Sum.inl i)
        have hvfR (i : Fin k) : (q.1 i).val = z.val (Sum.inr (Sum.inl i)) :=
          congrFun (mixedValues_decode ⟨z.val ∘ Sum.inr, z.property.2⟩) (Sum.inl i)
        have hrvL (i : Fin (r + r)) : (p.2 i).val = z.val (Sum.inl (Sum.inr i)) :=
          congrFun (mixedValues_decode ⟨z.val ∘ Sum.inl, z.property.1⟩) (Sum.inr i)
        have hrvR (j : Fin r) : (q.2 j).val = z.val (Sum.inr (Sum.inr j)) :=
          congrFun (mixedValues_decode ⟨z.val ∘ Sum.inr, z.property.2⟩) (Sum.inr j)
        rw [realize_conjList]
        have hdom_iff : (∀ ψ ∈ domForms, ψ.Realize z.val) ↔ RVBoundedCoord r p.2 := by
          constructor
          · intro h j
            have hj := h _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
            rw [Formula.realize_relabel] at hj
            simp only [rvBoundedCoordFormula, Formula.realize_sup, Formula.realize_inf,
              Formula.realize_not, Formula.realize_equal, realize_rvLeForm, Term.realize_var,
              realize_rvOneTerm, realize_rvZeroTerm, Function.comp_apply, ← hrvL] at hj
            rcases hj with ⟨h1, hle⟩ | ⟨⟨h0, hlt⟩, hnz⟩
            · exact Or.inl ⟨(rv_eq_one_iff _).mp h1, (one_le_vrv_iff_iLe _).mp hle⟩
            · exact Or.inr ⟨(rv_eq_zero_iff _).mp h0, (one_lt_vrv_iff_not_iLe _).mp hlt,
                fun he => hnz ((rv_eq_zero_iff _).mpr he)⟩
          · intro h ψ hψ
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
            rw [Formula.realize_relabel]
            simp only [rvBoundedCoordFormula, Formula.realize_sup, Formula.realize_inf,
              Formula.realize_not, Formula.realize_equal, realize_rvLeForm, Term.realize_var,
              realize_rvOneTerm, realize_rvZeroTerm, Function.comp_apply, ← hrvL]
            rcases h j with ⟨h1, hle⟩ | ⟨h0, hlt, hnz⟩
            · exact Or.inl ⟨(rv_eq_one_iff _).mpr h1, (one_le_vrv_iff_iLe _).mpr hle⟩
            · exact Or.inr ⟨⟨(rv_eq_zero_iff _).mpr h0, (one_lt_vrv_iff_not_iLe _).mpr hlt⟩,
                fun he => hnz ((rv_eq_zero_iff _).mp he)⟩
        have hvf_iff : (∀ ψ ∈ vfForms, ψ.Realize z.val) ↔ p.1 = q.1 := by
          constructor
          · intro h
            funext i
            have hi := h _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
            simp only [Formula.realize_equal, Term.realize_var, ← hvfL, ← hvfR] at hi
            exact Subtype.ext hi
          · intro h ψ hψ
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hψ
            simp only [Formula.realize_equal, Term.realize_var, ← hvfL, ← hvfR, h]
        have hrv_iff (hp : RVBoundedCoord r p.2) :
            (∀ ψ ∈ rvForms, ψ.Realize z.val) ↔ (rvRePresentDecodeFun k r p).2 = q.2 := by
          constructor
          · intro h
            funext j
            have hj := h _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
            simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
              Term.realize_var, realize_rvOneTerm, realize_rvZeroTerm, realize_rvInvVarTerm,
              ← hrvL, ← hrvR] at hj
            change (if p.2 (Fin.natAdd r j) = 1 then p.2 (Fin.castAdd r j)
              else (p.2 (Fin.castAdd r j))⁻¹) = q.2 j
            rcases hj with ⟨h1, htu⟩ | ⟨h0, hti⟩
            · have hv1 : p.2 (Fin.natAdd r j) = 1 := (rv_eq_one_iff _).mp h1
              simp only [hv1, ↓reduceIte]
              exact (Subtype.ext htu).symm
            · have hv0 : p.2 (Fin.natAdd r j) = 0 := (rv_eq_zero_iff _).mp h0
              have hne : p.2 (Fin.natAdd r j) ≠ 1 := by rw [hv0]; exact zero_ne_one
              simp only [hne, ↓reduceIte]
              rw [← RVOperations.inv_val] at hti
              exact (Subtype.ext hti).symm
          · intro h ψ hψ
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
            simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
              Term.realize_var, realize_rvOneTerm, realize_rvZeroTerm, realize_rvInvVarTerm,
              ← hrvL, ← hrvR]
            have hq := congrFun h j
            change (if p.2 (Fin.natAdd r j) = 1 then p.2 (Fin.castAdd r j)
              else (p.2 (Fin.castAdd r j))⁻¹) = q.2 j at hq
            rcases hp j with ⟨h1, _⟩ | ⟨h0, _, _⟩
            · rw [h1] at hq
              simp only [↓reduceIte] at hq
              exact Or.inl ⟨(rv_eq_one_iff _).mpr h1, congrArg Subtype.val hq.symm⟩
            · have hne : p.2 (Fin.natAdd r j) ≠ 1 := by rw [h0]; exact zero_ne_one
              simp only [hne, ↓reduceIte] at hq
              refine Or.inr ⟨(rv_eq_zero_iff _).mpr h0, ?_⟩
              rw [← RVOperations.inv_val]
              exact congrArg Subtype.val hq.symm
        change (∀ ψ ∈ domForms ++ vfForms ++ rvForms, ψ.Realize z.val) ↔
          ∃ a : rvBoundedImage hc S k r, a.val = p ∧ rvRePresentDecodeFun k r a.val = q
        constructor
        · intro h
          have h1 : ∀ ψ ∈ domForms, ψ.Realize z.val := fun ψ hψ =>
            h ψ (List.mem_append_left _ (List.mem_append_left _ hψ))
          have h2 : ∀ ψ ∈ vfForms, ψ.Realize z.val := fun ψ hψ =>
            h ψ (List.mem_append_left _ (List.mem_append_right _ hψ))
          have h3 : ∀ ψ ∈ rvForms, ψ.Realize z.val := fun ψ hψ =>
            h ψ (List.mem_append_right _ hψ)
          have hp : RVBoundedCoord r p.2 := hdom_iff.mp h1
          refine ⟨⟨p, hp⟩, rfl, Prod.ext (hvf_iff.mp h2) ((hrv_iff hp).mp h3)⟩
        · rintro ⟨a, ha, hq⟩
          have hp : RVBoundedCoord r p.2 := ha ▸ a.property
          have hdec : rvRePresentDecodeFun k r p = q := ha ▸ hq
          intro ψ hψ
          rcases List.mem_append.mp hψ with hψ12 | hψ3
          · rcases List.mem_append.mp hψ12 with hψ1 | hψ2
            · exact hdom_iff.mpr hp ψ hψ1
            · exact hvf_iff.mpr (congrArg Prod.fst hdec) ψ hψ2
          · exact (hrv_iff hp).mpr (congrArg Prod.snd hdec) ψ hψ3 }
  bijective := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun q => ⟨rvRePresentEncodeFun k r q.val, rvRePresentEncode_mem k r q.val⟩, ?_, ?_⟩
    · intro p
      exact Subtype.ext (rvRePresentEncode_decode k r p.property)
    · intro q
      exact Subtype.ext (rvRePresentDecode_encode k r q.val)

private theorem rvRePresent_finite {k r : ℕ}
    {D : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) k r)}
    (hfin : ∀ a, {t | (a, t) ∈ D.carrier}.Finite) :
    ∀ a, {w | (a, w) ∈ ((rvRePresentInv hc S k r).inverseImage D).carrier}.Finite := by
  intro a
  have hinj : Set.InjOn (fun w => (rvRePresentDecodeFun k r (a, w)).2)
      {w | (a, w) ∈ ((rvRePresentInv hc S k r).inverseImage D).carrier} := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hb₁ : (a, w₁) ∈ (rvBoundedImage hc S k r).carrier :=
      (rvRePresentInv hc S k r).inverseImage_subset D hw₁
    have hb₂ : (a, w₂) ∈ (rvBoundedImage hc S k r).carrier :=
      (rvRePresentInv hc S k r).inverseImage_subset D hw₂
    have h1 : (rvRePresentInv hc S k r).map ⟨(a, w₁), hb₁⟩ =
        (rvRePresentInv hc S k r).map ⟨(a, w₂), hb₂⟩ := by
      apply Subtype.ext
      exact Prod.ext rfl heq
    have h2 := (rvRePresentInv hc S k r).bijective.1 h1
    exact congrArg (fun z : rvBoundedImage hc S k r => z.val.2) h2
  refine Set.Finite.of_finite_image (f := fun w => (rvRePresentDecodeFun k r (a, w)).2) ?_ hinj
  refine (hfin a).subset ?_
  rintro t ⟨w, ⟨p, hp, hmem⟩, rfl⟩
  have hdec : (a, (rvRePresentDecodeFun k r (a, w)).2) =
      ((rvRePresentInv hc S k r).map p).val := by
    change rvRePresentDecodeFun k r (a, w) = rvRePresentDecodeFun k r p.val
    rw [hp]
  change (a, (rvRePresentDecodeFun k r (a, w)).2) ∈ D.carrier
  rw [hdec]
  exact hmem

/-- Given any `RV`-form object `A`, re-present its `RV` coordinates so that every `RV` coordinate
has valuation `≥ 1` (`1 ≤ vrv`), fixing `VF^k` identically and pulling back the `RV`-form. -/
def rvFormRePresent {k : ℕ} (A : RVFormData hc S k) : RVFormData hc S k :=
  let e := (rvRePresentInv hc S k A.arity).restrictTarget A.domain (fun _ _ => Set.mem_univ _)
  { arity := A.arity + A.arity
    domain := (rvRePresentInv hc S k A.arity).inverseImage A.domain
    finite := rvRePresent_finite hc S A.finite
    form := A.form.comp e.map }

/-- Every `RV` coordinate of `rvFormRePresent A` has valuation bounded below by `1 ∈ Γ(𝕊)`. -/
theorem rvFormRePresent_rv_bounded {k : ℕ} (A : RVFormData hc S k)
    (z : (rvFormRePresent hc S A).domain) (j : Fin (rvFormRePresent hc S A).arity) :
    (1 : Γ M).val ≤ Values.vrv (z.val.2 j) := by
  have hz : z.val ∈ (rvBoundedImage hc S k A.arity).carrier :=
    (rvRePresentInv hc S k A.arity).inverseImage_subset A.domain z.property
  exact rvBoundedCoord_le_vrv hz j

/-- If `A.toGamma` is bounded in the sense of Definition 5.1, then `rvFormRePresent A` is
HK-bounded (`IsHKBounded`). -/
theorem rvFormRePresent_isHKBounded {k : ℕ} {A : RVFormData hc S k}
    (hA : IsBounded hc S A.toGamma) :
    IsHKBounded hc S (rvFormRePresent hc S A) := by
  obtain ⟨γ, hγ, hbdd⟩ := hA
  have hmin_mem : min γ 1 ∈ valueGroup (S.base : Set M) := by
    rcases le_total γ 1 with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]; exact S.valueSubgroup.one_mem
  refine ⟨min γ 1, hmin_mem, fun z => ⟨?_, ?_, ?_⟩⟩
  · let e := (rvRePresentInv hc S k A.arity).restrictTarget A.domain (fun _ _ => Set.mem_univ _)
    intro i
    have hvf : (e.map z).val.1 = z.val.1 := rfl
    exact le_trans (show (min γ 1).val ≤ γ.val from min_le_left γ 1)
      (hvf ▸ (hbdd (e.map z)).1 i)
  · intro j
    exact le_trans (show (min γ 1).val ≤ (1 : Γ M).val from min_le_right γ 1)
      (rvFormRePresent_rv_bounded hc S A z j)
  · let e := (rvRePresentInv hc S k A.arity).restrictTarget A.domain (fun _ _ => Set.mem_univ _)
    exact le_trans (show (min γ 1).val ≤ γ.val from min_le_left γ 1) (hbdd (e.map z)).2

/-- `A` is isomorphic as an `RV`-form object (`RVFormIso`) to its `RV`-bounded re-presentation
`rvFormRePresent A` (via a bijection fixing `VF^k` identically with Jacobian `1`). -/
theorem rvFormRePresent_iso [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    {k : ℕ} (A : RVFormData hc S k) :
    RVFormIso hc hv S A (rvFormRePresent hc S A) := by
  let e : GammaGroundBijection (rvFormRePresent hc S A).domain A.domain :=
    (rvRePresentInv hc S k A.arity).restrictTarget A.domain (fun _ _ => Set.mem_univ _)
  let idL : (Fin k → VF M) →ₗ[VF M] (Fin k → VF M) := LinearMap.id
  have hvf : ∀ p : A.domain, (e.symm.map p).val.1 = idL p.val.1 := fun p =>
    congrArg (fun z : A.domain => z.val.1) (e.map.apply_inverse e.bijective p)
  have hform : ∀ p : A.domain,
      rvFormValue A.form p =
        rvFormValue (rvFormRePresent hc S A).form (e.symm.map p) *
          RVOperations.rvHom (LinearMap.toMatrix' idL).det := by
    intro p
    rw [show idL = LinearMap.id from rfl, LinearMap.toMatrix'_id, Matrix.det_one, map_one, mul_one]
    change rvFormValue A.form p = rvFormValue A.form (e.map (e.symm.map p))
    rw [GammaGroundBijection.symm, GammaGroundMap.apply_inverse]
  exact rvFormIso_of_vfLinear hc hv S e.symm idL hvf hform

/-- **Remark 5.5 (parenthetical converse for `RV`-form objects).** If an object `A` with an
`RV`-valued volume form has Definition-5.1-bounded image `A.toGamma`, then after a change of `RV`
presentation `A` is isomorphic (both in `RVFormIso` and, after `toGamma`, in `μVF^bdd[k]`) to an
HK-bounded object `B : HKBddObj hc S k`. -/
theorem rvForm_exists_hkBounded_iso_of_isBounded_toGamma [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    {k : ℕ} (A : RVFormData hc S k) (hA : IsBounded hc S A.toGamma) :
    ∃ B : HKBddObj hc S k,
      RVFormIso hc hv S A B.1 ∧
      BddIso hc hv S ⟨A.toGamma, hA⟩ (hkBddToBdd hc S B) := by
  let B : HKBddObj hc S k := ⟨rvFormRePresent hc S A, rvFormRePresent_isHKBounded hc S hA⟩
  have hiso : RVFormIso hc hv S A B.1 := rvFormRePresent_iso hc S hv A
  exact ⟨B, hiso, rvFormIso_toGamma hc hv S hiso⟩

/-- Full boundedness for a `Γ`-measured object of `μVF[k]`: some `γ ∈ Γ(𝕊)` bounds below all `VF`
coordinates, all `RV` coordinates, and the `Γ`-volume form (the `Γ`-form analogue of HK
Definition 8.12). -/
def IsFullBounded {k : ℕ} (A : Obj hc S k) : Prop :=
  ∃ γ ∈ valueGroup (S.base : Set M), ∀ (z : A.domain),
    (∀ i, γ.val ≤ vfValue (z.val.1 i)) ∧
    (∀ j, γ.val ≤ Values.vrv (z.val.2 j)) ∧
    γ ≤ gammaGroundFormValue A.form z

theorem isBounded_of_isFullBounded {k : ℕ} {A : Obj hc S k} (h : IsFullBounded hc S A) :
    IsBounded hc S A := by
  obtain ⟨γ, hγ, hA⟩ := h
  exact ⟨γ, hγ, fun z => ⟨(hA z).1, (hA z).2.2⟩⟩

/-- Re-presenting any object of `μVF[k]` so that all its `RV` coordinates have valuation `≥ 1`. -/
def objRePresent {k : ℕ} (A : Obj hc S k) : Obj hc S k :=
  let e := (rvRePresentInv hc S k A.arity).restrictTarget A.domain (fun _ _ => Set.mem_univ _)
  { arity := A.arity + A.arity
    domain := (rvRePresentInv hc S k A.arity).inverseImage A.domain
    finite := rvRePresent_finite hc S A.finite
    form := A.form.comp e.map }

theorem objRePresent_isFullBounded {k : ℕ} {A : Obj hc S k} (hA : IsBounded hc S A) :
    IsFullBounded hc S (objRePresent hc S A) := by
  obtain ⟨γ, hγ, hbdd⟩ := hA
  have hmin_mem : min γ 1 ∈ valueGroup (S.base : Set M) := by
    rcases le_total γ 1 with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]; exact S.valueSubgroup.one_mem
  refine ⟨min γ 1, hmin_mem, fun z => ⟨?_, ?_, ?_⟩⟩
  · let e := (rvRePresentInv hc S k A.arity).restrictTarget A.domain (fun _ _ => Set.mem_univ _)
    intro i
    have hvf : (e.map z).val.1 = z.val.1 := rfl
    exact le_trans (show (min γ 1).val ≤ γ.val from min_le_left γ 1)
      (hvf ▸ (hbdd (e.map z)).1 i)
  · intro j
    have hz : z.val ∈ (rvBoundedImage hc S k A.arity).carrier :=
      (rvRePresentInv hc S k A.arity).inverseImage_subset A.domain z.property
    exact le_trans (show (min γ 1).val ≤ (1 : Γ M).val from min_le_right γ 1)
      (rvBoundedCoord_le_vrv hz j)
  · let e := (rvRePresentInv hc S k A.arity).restrictTarget A.domain (fun _ _ => Set.mem_univ _)
    exact le_trans (min_le_left γ 1) (hbdd (e.map z)).2

/-- Every bounded object of `μVF[k]` is isomorphic in `μVF^bdd[k]` (after changing its `RV`
presentation, fixing `VF^k` identically) to a bounded object whose `VF` coordinates, `RV`
coordinates, and `Γ`-form are all bounded below by some `γ ∈ Γ(𝕊)`. -/
theorem bddObj_exists_rvBounded_iso [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    {k : ℕ} (A : BddObj hc S k) :
    ∃ A' : BddObj hc S k, IsFullBounded hc S A'.1 ∧ BddIso hc hv S A A' := by
  let A'obj := objRePresent hc S A.1
  have hfull : IsFullBounded hc S A'obj := objRePresent_isFullBounded hc S A.2
  let A' : BddObj hc S k := ⟨A'obj, isBounded_of_isFullBounded hc S hfull⟩
  let e : GammaGroundBijection A'obj.domain A.1.domain :=
    (rvRePresentInv hc S k A.1.arity).restrictTarget A.1.domain (fun _ _ => Set.mem_univ _)
  have hid : ∀ p : A.1.domain, (e.symm.map p).val.1 = p.val.1 := fun p =>
    congrArg (fun z : A.1.domain => z.val.1) (e.map.apply_inverse e.bijective p)
  have hform : ∀ p : A.1.domain,
      gammaGroundFormValue A.1.form p = gammaGroundFormValue A'obj.form (e.symm.map p) := by
    intro p
    change gammaGroundFormValue A.1.form p = gammaGroundFormValue A.1.form (e.map (e.symm.map p))
    rw [GammaGroundBijection.symm, GammaGroundMap.apply_inverse]
  exact ⟨A', hfull, ⟨gammaMeasuredVFHom_of_vfId hc hv S e.symm hid hform⟩⟩

/-- If a bounded object `A : BddObj hc S k` has a `Γ`-form that admits a definable lift to `RV^×`,
then after changing its `RV` presentation it is isomorphic in `μVF^bdd[k]` to `B.toGamma` for an
HK-bounded `RV`-form object `B : HKBddObj hc S k`. -/
theorem bddObj_exists_hkBounded_lift_of_formLift [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    {k : ℕ} (A : BddObj hc S k)
    (hlift : ∃ ω : GammaGroundRVForm hc S.toGammaGroundContext.base A.1.domain,
      GammaGroundRVForm.toGamma ω = A.1.form) :
    ∃ B : HKBddObj hc S k, BddIso hc hv S A (hkBddToBdd hc S B) := by
  obtain ⟨ω, hω⟩ := hlift
  let A_rv : RVFormData hc S k :=
    { arity := A.1.arity
      domain := A.1.domain
      finite := A.1.finite
      form := ω }
  have htoG : A_rv.toGamma = A.1 := by
    cases A with
    | mk obj hobj =>
      cases obj
      simp only [RVFormData.toGamma, A_rv]
      congr 1
  have hbdd : IsBounded hc S A_rv.toGamma := htoG.symm ▸ A.2
  obtain ⟨B, _, hiso⟩ := rvForm_exists_hkBounded_iso_of_isBounded_toGamma hc S hv A_rv hbdd
  refine ⟨B, ?_⟩
  have heq : (⟨A_rv.toGamma, hbdd⟩ : BddObj hc S k) = A := Subtype.ext htoG
  exact heq ▸ hiso

end RePresentation

/-! ### Concrete example: `{(x, rv(1/x)) : 0 ≠ x ∈ 𝔪}` with `RV`-form `1` -/

section ConcreteExample

variable (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)

/-- The concrete `RV`-form object `{(x, rv(1/x)) : 0 ≠ x ∈ 𝔪}` with `RV`-form `1`: its image
under `toGamma` is bounded in the sense of Definition 5.1, but its `RV` coordinate `rv(1/x)` is
unbounded from below, so it is not HK-bounded without changing presentation. -/
def exampleUnboundedRV : RVFormData hc S 1 where
  arity := 1
  domain :=
    { carrier := {z | z.1 0 ≠ 0 ∧ (1 : Γ M).val < vfValue (z.1 0) ∧
        z.2 0 = (RVOperations.rvHom (z.1 0))⁻¹}
      definable := by
        apply GammaGroundDefinable.of_real
        refine Space.Definable.mono (rawMixedSpace 1 1) ?_ (Set.empty_subset _)
        let φ : LRV.Formula (Fin 1 ⊕ Fin 1) :=
          ∼(Term.equal (rvMapTerm (Sum.inl 0)) rvZeroTerm) ⊓
            ∼(rvLeForm (rvMapTerm (Sum.inl 0)) rvOneTerm) ⊓
            Term.equal (Term.var (Sum.inr 0)) (rvInvMapTerm (Sum.inl 0))
        apply definableOfEmptyFormula φ
        intro z
        let w := (rawMixedSpace (M := M) 1 1).decode z
        have hx : (w.1 0).val = z.val (Sum.inl (0 : Fin 1)) :=
          congrFun (mixedValues_decode z) (Sum.inl (0 : Fin 1))
        have ht : (w.2 0).val = z.val (Sum.inr (0 : Fin 1)) :=
          congrFun (mixedValues_decode z) (Sum.inr (0 : Fin 1))
        simp only [φ, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
          realize_rvLeForm, realize_rvMapTerm, realize_rvInvMapTerm, realize_rvZeroTerm,
          realize_rvOneTerm, Term.realize_var, ← hx, ← ht]
        have hnz : iRv (w.1 0).val ≠ iRVZero ↔ w.1 0 ≠ 0 :=
          not_congr (CanonicalRV.encodedRv_zero_iff (w.1 0))
        have hlt : ¬ iLe (iRv (w.1 0).val) iRVOne ↔ (1 : Γ M).val < vfValue (w.1 0) := by
          change ¬ iLe (RVOperations.rvHom (w.1 0)).val iRVOne ↔
            (1 : Γ M).val < Values.vrv (RVOperations.rvHom (w.1 0))
          exact one_lt_vrv_iff_not_iLe (RVOperations.rvHom (w.1 0))
        have heq : (w.2 0).val = iRVInvFn (iRv (w.1 0).val) ↔
            w.2 0 = (RVOperations.rvHom (w.1 0))⁻¹ := by
          change (w.2 0).val = iRVInvFn (RVOperations.rvHom (w.1 0)).val ↔ _
          rw [← RVOperations.inv_val, Subtype.ext_iff]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨hnz.mp h1, hlt.mp h2, heq.mp h3⟩,
          fun ⟨h1, h2, h3⟩ => ⟨⟨hnz.mpr h1, hlt.mpr h2⟩, heq.mpr h3⟩⟩ }
  finite a := Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => by
    funext j
    rw [Subsingleton.elim j 0]
    exact ht₁.2.2.trans ht₂.2.2.symm
  form := gammaGroundRVOneForm _

theorem exampleUnboundedRV_isBounded_toGamma :
    IsBounded hc S (exampleUnboundedRV hc S).toGamma := by
  refine ⟨1, S.valueSubgroup.one_mem, fun z => ⟨fun i => ?_, ?_⟩⟩
  · rw [Subsingleton.elim i 0]
    exact z.property.2.1.le
  · change (1 : Γ M) ≤ rvUnitValueHom 1
    rw [map_one]

theorem exampleUnboundedRV_not_isHKBounded :
    ¬ IsHKBounded hc S (exampleUnboundedRV hc S) := by
  rintro ⟨γ, _, hγ⟩
  obtain ⟨δ, hδ⟩ := exists_gt (max (1 : Γ M) γ⁻¹)
  obtain ⟨a, ha⟩ := DiamondIntegral.Section2.vfValue_surjective (M := M) δ.val
  have ha0 : a ≠ 0 := fun h =>
    δ.property (ha.symm.trans ((DiamondIntegral.Section2.vfValue_eq_infinity_iff a).mpr h))
  let z : (exampleUnboundedRV hc S).domain :=
    ⟨(fun _ => a, fun _ => (RVOperations.rvHom a)⁻¹),
      ⟨ha0, ha ▸ (lt_of_le_of_lt (le_max_left _ _) hδ), rfl⟩⟩
  have hrv : γ.val ≤ Values.vrv (RVOperations.rvHom a)⁻¹ := (hγ z).2.1 (0 : Fin 1)
  have hinv : Values.vrv (RVOperations.rvHom a)⁻¹ = (δ⁻¹).val := by
    rw [Values.gamma_val_inv]
    exact (map_inv₀ RVOperations.vrvHom (RVOperations.rvHom a)).trans (congrArg Inv.inv ha)
  rw [hinv] at hrv
  have hle : γ ≤ δ⁻¹ := hrv
  have hle' : δ ≤ γ⁻¹ := by
    simpa only [inv_inv] using inv_le_inv_iff.mpr hle
  exact not_lt_of_ge hle' (lt_of_le_of_lt (le_max_right _ _) hδ)

theorem exampleUnboundedRV_exists_hkBounded_iso [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) :
    ∃ B : HKBddObj hc S 1, RVFormIso hc hv S (exampleUnboundedRV hc S) B.1 := by
  obtain ⟨B, hiso, _⟩ := rvForm_exists_hkBounded_iso_of_isBounded_toGamma hc S hv
    (exampleUnboundedRV hc S) (exampleUnboundedRV_isBounded_toGamma hc S)
  exact ⟨B, hiso⟩

end ConcreteExample

/-! ### Obstruction to lifting arbitrary bounded `μVF[k]` objects to `RVFormData` -/

section Obstruction

variable (hc : CanonicalStructure.IsCanonical (M := M))

/-- For any `γ ∈ ℚ ⊗ Γ(𝕊)` (`divisibleHull S.base`), the degree-`0` point `VF^0 × RV^0` equipped
with the constant `Γ`-volume form `γ`. -/
def constGammaPointObj (S : PaperBase M) (γ : Γ M) (hγ : γ ∈ divisibleHull (S.base : Set M)) :
    Obj hc S 0 where
  arity := 0
  domain := GammaGroundDefSet.univ hc S.toGammaGroundContext.base (rawMixedSpace 0 0)
  finite _ := Set.Subsingleton.finite (fun _ _ _ _ => funext fun i => i.elim0)
  form :=
    { toFun := fun _ => ⟨γ, Set.mem_univ _⟩
      graph_definable := by
        obtain ⟨n, hn, t, ht_mem, ht_val⟩ := hγ
        apply GammaGroundDefinable.of_real
        let P := rawMixedSpace (M := M) 0 0
        let Q := volumeGammaSpace hc
        let j : Q.Index := (0 : Fin 1)
        let φ : LRV.Formula ((S.base : Set M) ⊕ (P.Index ⊕ Q.Index)) :=
          let s : LRV.Term ((S.base : Set M) ⊕ (P.Index ⊕ Q.Index)) :=
            Term.var (Sum.inr (Sum.inr j))
          let c : LRV.Term ((S.base : Set M)⊕ (P.Index ⊕ Q.Index)) :=
            Term.var (Sum.inl ⟨t.val.val, ht_mem⟩)
          rvLeForm (rvPowTerm n s) c ⊓ rvLeForm c (rvPowTerm n s)
        have hφ : (S.base : Set M).Definable LRV
            {z : P.Index ⊕ Q.Index → M | φ.Realize (Sum.elim Subtype.val z)} :=
          Set.definable_iff_exists_formula_sum.mpr ⟨φ, rfl⟩
        have hdef : (S.base : Set M).Definable LRV
            ((P.prod Q).domain ∩ {z | φ.Realize (Sum.elim Subtype.val z)}) :=
          ((P.prod Q).domain_definable.mono (Set.empty_subset _)).inter hφ
        have hset : (P.prod Q).preimage
            {z : (P.prod Q).Carrier |
              ∃ a : GammaGroundDefSet.univ hc S.toGammaGroundContext.base P,
                a.val = z.1 ∧ γ = z.2} =
            (P.prod Q).domain ∩ {z | φ.Realize (Sum.elim Subtype.val z)} := by
          ext z
          constructor
          · rintro ⟨hz, ⟨a, _, hq⟩⟩
            refine ⟨hz, ?_⟩
            let r : CanonicalRV.RVSort M := ⟨z (Sum.inr j), hz.2.1⟩
            have hrv_r : Values.vrv r = γ.val := congrArg Subtype.val hq.symm
            simp only [Set.mem_ofPred_eq, φ, Formula.realize_inf, realize_rvLeForm]
            let sTerm : LRV.Term ((S.base : Set M) ⊕ (P.Index ⊕ Q.Index)) :=
              Term.var (Sum.inr (Sum.inr j))
            have hpow : (rvPowTerm n sTerm).realize (Sum.elim Subtype.val z) = (r ^ n).val :=
              realize_rvPowTerm n sTerm (Sum.elim Subtype.val z) r rfl
            have hc_val : (Term.var (Sum.inl ⟨t.val.val, ht_mem⟩) :
                LRV.Term ((S.base : Set M) ⊕ (P.Index ⊕ Q.Index))).realize
                (Sum.elim Subtype.val z) = t.val.val := rfl
            rw [hpow, hc_val]
            have heq : Values.vrv (r ^ n) = Values.vrv t.val := by
              have h1 : Values.vrv (r ^ n) = (Values.vrv r) ^ n :=
                map_pow RVOperations.vrvHom r n
              have h2 : (γ ^ n).val = γ.val ^ n := map_pow Values.gammaValHom γ n
              rw [h1, hrv_r, ← h2, ← ht_val, DiamondIntegral.Section2.rvFiniteValue_val]
            exact ⟨(Values.vrv_le_iff (r ^ n) t.val).mp heq.le,
              (Values.vrv_le_iff t.val (r ^ n)).mp heq.ge⟩
          · rintro ⟨hz, hreal⟩
            refine ⟨hz, ?_⟩
            let r : CanonicalRV.RVSort M := ⟨z (Sum.inr j), hz.2.1⟩
            let δ : Γ M := Q.decode ⟨z ∘ Sum.inr, hz.2⟩
            have hδ_val : δ.val = Values.vrv r := rfl
            simp only [Set.mem_ofPred_eq, φ, Formula.realize_inf, realize_rvLeForm] at hreal
            let sTerm : LRV.Term ((S.base : Set M) ⊕ (P.Index ⊕ Q.Index)) :=
              Term.var (Sum.inr (Sum.inr j))
            have hpow : (rvPowTerm n sTerm).realize (Sum.elim Subtype.val z) = (r ^ n).val :=
              realize_rvPowTerm n sTerm (Sum.elim Subtype.val z) r rfl
            have hc_val : (Term.var (Sum.inl ⟨t.val.val, ht_mem⟩) :
                LRV.Term ((S.base : Set M) ⊕ (P.Index ⊕ Q.Index))).realize
                (Sum.elim Subtype.val z) = t.val.val := rfl
            rw [hpow, hc_val] at hreal
            have heq : Values.vrv (r ^ n) = Values.vrv t.val :=
              le_antisymm ((Values.vrv_le_iff (r ^ n) t.val).mpr hreal.1)
                ((Values.vrv_le_iff t.val (r ^ n)).mpr hreal.2)
            have hδn : δ ^ n = γ ^ n := by
              apply Subtype.ext
              have h1 : (δ ^ n).val = δ.val ^ n := map_pow Values.gammaValHom δ n
              have h2 : Values.vrv (r ^ n) = (Values.vrv r) ^ n :=
                map_pow RVOperations.vrvHom r n
              rw [h1, hδ_val, ← h2, heq, ← DiamondIntegral.Section2.rvFiniteValue_val, ht_val]
            have hδγ : δ = γ := pow_injective_gamma hn hδn
            exact ⟨⟨P.decode ⟨z ∘ Sum.inl, hz.1⟩, Set.mem_univ _⟩, rfl, hδγ.symm⟩
        change (S.base : Set M).Definable LRV ((P.prod Q).preimage _)
        rw [hset]
        exact hdef }

theorem constGammaPointObj_isFullBounded (S : PaperBase M) (γ : Γ M)
    (hγ : γ ∈ divisibleHull (S.base : Set M)) (h1 : 1 ≤ γ) :
    IsFullBounded hc S (constGammaPointObj hc S γ hγ) :=
  ⟨1, S.valueSubgroup.one_mem, fun _ =>
    ⟨fun i => i.elim0, fun (j : Fin 0) => j.elim0, h1⟩⟩

theorem constGammaPointObj_isBounded (S : PaperBase M) (γ : Γ M)
    (hγ : γ ∈ divisibleHull (S.base : Set M)) (h1 : 1 ≤ γ) :
    IsBounded hc S (constGammaPointObj hc S γ hγ) :=
  isBounded_of_isFullBounded hc S (constGammaPointObj_isFullBounded hc S γ hγ h1)

/-- If `γ ∈ (ℚ ⊗ Γ(𝕊)) \ Γ(𝕊)`, then `constGammaPointObj hc S γ hγ` is NOT isomorphic in
`μVF[0]_𝕊` to `B.toGamma` for any `B : RVFormData hc S 0` (HK-bounded or not). -/
theorem constGammaPointObj_not_iso_toGamma (S : PaperBase M) (γ : Γ M)
    (hγ : γ ∈ divisibleHull (S.base : Set M)) (hnot : γ ∉ valueGroup (S.base : Set M))
    (B : RVFormData hc S 0) :
    ¬ Nonempty (GammaGroundZeroMeasuredVFHom B.toGamma (constGammaPointObj hc S γ hγ)) := by
  rintro ⟨f⟩
  let pt : (constGammaPointObj hc S γ hγ).domain :=
    ⟨((Fin.elim0 : Fin 0 → VF M), (Fin.elim0 : Fin 0 → CanonicalRV.RVSort M)), Set.mem_univ _⟩
  let b : B.domain := f.bijection.symm.map pt
  have huniq : ∀ x : B.domain, x = b := by
    intro x
    apply f.bijection.bijective.1
    apply Subtype.ext
    have hfb : f.bijection.map b = pt := f.bijection.map.apply_inverse f.bijection.bijective pt
    rw [hfb]
    exact Prod.ext (funext fun i => i.elim0) (funext fun j => j.elim0)
  let U : DefSet (rawRVUnitSpace (M := M) 1) (S.base : Set M) := (realMap S B.form).image
  have hU_pre : (rawRVUnitSpace (M := M) 1).preimage U.carrier =
      {z : Fin 1 → M | z 0 = (rvFormValue B.form b).val} := by
    ext z
    constructor
    · rintro ⟨hz, ⟨x, hx⟩⟩
      have hxb : x = b := huniq x
      have hdec := congrFun (rvUnitValues_decode ⟨z, hz⟩) (0 : Fin 1)
      have hval : (rawRVUnitSpace (M := M) 1).decode ⟨z, hz⟩ = B.form.toFun b := by
        rw [← hxb]
        exact hx.symm
      rw [hval] at hdec
      exact hdec.symm
    · intro hz0
      have hcode : rvUnitValues (M := M) (B.form.toFun b).val = z := by
        funext i
        rw [Subsingleton.elim i 0, hz0]
        rfl
      have hdom : z ∈ (rawRVUnitSpace (M := M) 1).domain := ⟨(B.form.toFun b).val, hcode⟩
      refine ⟨hdom, ⟨b, ?_⟩⟩
      exact rvUnitValues_injective ((rvUnitValues_decode ⟨z, hdom⟩).trans hcode.symm).symm
  have hdef1 : (S.base : Set M).Definable₁ LRV {(rvFormValue B.form b).val} := by
    change (S.base : Set M).Definable LRV {z : Fin 1 → M | z 0 = (rvFormValue B.form b).val}
    rw [← hU_pre]
    exact U.definable
  have hdcl : (rvFormValue B.form b).val ∈ definableClosure (S.base : Set M) :=
    (mem_definableClosure_iff_raw hc (S.base : Set M) _).mpr hdef1
  have hmem : (rvFormValue B.form b).val ∈ S.base := S.isBase.dclClosed hdcl
  have hpres : rvUnitValueHom (rvFormUnitValue B.form b) = γ := f.preserves b
  apply hnot
  let t : DiamondIntegral.Section2.RV M :=
    ⟨rvFormValue B.form b, fun h => rvFormValue_ne_zero B.form b
      (h.trans (Subtype.ext RVOperations.zero_val.symm))⟩
  refine ⟨t, hmem, ?_⟩
  exact hpres

/-- **Obstruction to lifting arbitrary bounded `μVF[k]` objects to `RVFormData`.** Over any base
`𝕊` whose value group `Γ(𝕊)` is not divisible (having some `γ ∈ (ℚ ⊗ Γ(𝕊)) \ Γ(𝕊)` with `1 ≤ γ`),
there exists a bounded object of `μVF[0]_𝕊` (even fully bounded, with `arity = 0`) that is not
isomorphic in `μVF[0]_𝕊` to `B.toGamma` for any `B : RVFormData hc S 0`. -/
theorem exists_bddObj_not_iso_toGamma (S : PaperBase M)
    (hnondiv : ∃ γ ∈ divisibleHull (S.base : Set M), 1 ≤ γ ∧ γ ∉ valueGroup (S.base : Set M)) :
    ∃ A : BddObj hc S 0,
      IsFullBounded hc S A.1 ∧
      ∀ B : RVFormData hc S 0, ¬ Nonempty (GammaGroundZeroMeasuredVFHom B.toGamma A.1) := by
  obtain ⟨γ, hγ, h1, hnot⟩ := hnondiv
  exact ⟨⟨constGammaPointObj hc S γ hγ, constGammaPointObj_isBounded hc S γ hγ h1⟩,
    constGammaPointObj_isFullBounded hc S γ hγ h1,
    constGammaPointObj_not_iso_toGamma hc S γ hγ hnot⟩

/-- Specialization of `exists_bddObj_not_iso_toGamma` to the pointed base `𝕊_ϖ` (`pointedPaperBase`,
where `Γ(𝕊_ϖ) = ℤ vv(ϖ)`): taking a square root `γ` of `vv(ϖ)` yields a fully bounded object of
`μVF^bdd[0]_{𝕊_ϖ}` that is not isomorphic in `μVF[0]` to `B.toGamma` for any `RV`-form object `B`. -/
theorem exists_bddObj_not_iso_toGamma_pointed (ϖ : VF M)
    {κ : Cardinal} (h00 : M ⊨ Axioms.ACVF00) (hκ : Cardinal.aleph0 < κ)
    (hsat : Saturated M κ) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
    (hhom : StronglyHomogeneous M κ) (hin : Section4.HenselizationInput ϖ) :
    let S := Section4.pointedPaperBase hc ϖ h00 hκ hsat hϖ hϖ1 hhom hin
    ∃ A : BddObj hc S 0,
      IsFullBounded hc S A.1 ∧
      ∀ B : RVFormData hc S 0, ¬ Nonempty (GammaGroundZeroMeasuredVFHom B.toGamma A.1) := by
  intro S
  let v : Γ M := Section4.vfFiniteValue ϖ hϖ
  have hv1 : 1 < v := by
    by_contra hle
    have hle' : v ≤ 1 := not_lt.mp hle
    have hpred : VFValued.predV (1 : VF M) ϖ :=
      (Values.vf_pred_iff_gamma_le (1 : VF M) ϖ).mpr (by
        change v.val ≤ Values.vfValueHom (1 : VF M)
        rw [map_one]
        exact hle')
    have hval : Section3.ambientValuation (1 : VF M) ≤ Section3.ambientValuation ϖ :=
      Values.presentation_compatible 1 ϖ |>.mp hpred
    rw [map_one] at hval
    exact not_lt_of_ge hval hϖ1
  obtain ⟨γ, hγ2⟩ := Values.gamma_pow_surjective (M := M) 2 (by decide) v
  dsimp only at hγ2
  have h1γ : 1 ≤ γ := by
    by_contra hlt
    have hlt' : γ < 1 := not_le.mp hlt
    have hsq : γ ^ 2 < 1 := by
      rw [sq]
      simpa only [mul_one] using gamma_mul_lt_mul hlt' hlt'
    rw [hγ2] at hsq
    exact lt_asymm hv1 hsq
  have hv_mem : v ∈ valueGroup (S.base : Set M) := by
    rw [Section4.pointedPaperBase_base,
      Section4.pointedBase_valueGroup_eq hc ϖ h00 hκ hsat hϖ hϖ1 hin]
    exact Subgroup.mem_zpowers v
  have hγ_div : γ ∈ divisibleHull (S.base : Set M) :=
    ⟨2, by decide, hγ2.symm ▸ hv_mem⟩
  have hγ_not : γ ∉ valueGroup (S.base : Set M) := by
    rw [Section4.pointedPaperBase_base,
      Section4.pointedBase_valueGroup_eq hc ϖ h00 hκ hsat hϖ hϖ1 hin]
    rintro ⟨k, hk⟩
    dsimp only at hk
    have hpow : v ^ (2 * k) = v ^ (1 : ℤ) := by
      rw [zpow_one, mul_comm, zpow_mul, hk, zpow_two, ← sq, hγ2]
    have hdiff : v ^ (2 * k - 1) = 1 := by
      rw [zpow_sub, hpow, zpow_one, mul_inv_cancel]
    have hne0 : (2 * k - 1 : ℤ) ≠ 0 := by omega
    have hv_pow_ne : v ^ (2 * k - 1) ≠ 1 := by
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · have hp : 0 < -(2 * k - 1) := neg_pos.mpr hneg
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hp.le
        have hm0 : 0 < m := by omega
        have hgt : 1 < v ^ m := by
          simpa only [one_pow] using gamma_pow_lt_pow hv1 hm0
        have hlt : v ^ (2 * k - 1) < 1 := by
          have : v ^ (2 * k - 1) = (v ^ m)⁻¹ := by
            rw [← zpow_natCast, ← zpow_neg, ← hm, neg_neg]
          rw [this]
          exact gamma_inv_lt_one hgt
        exact ne_of_lt hlt
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos.le
        have hm0 : 0 < m := by omega
        have hgt : 1 < v ^ m := by
          simpa only [one_pow] using gamma_pow_lt_pow hv1 hm0
        rw [hm, zpow_natCast]
        exact ne_of_gt hgt
    exact hv_pow_ne hdiff
  exact exists_bddObj_not_iso_toGamma hc S ⟨γ, hγ_div, h1γ, hγ_not⟩

end Obstruction

end SpecializingHK.PaperI.Section5
