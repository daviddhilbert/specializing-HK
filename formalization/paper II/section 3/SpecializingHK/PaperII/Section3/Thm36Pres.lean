import SpecializingHK.PaperII.Section3.Thm36Three

/-! # Theorem 3.6 (3) for arbitrary presentations

`thm36_3 : Thm36_3` (the paper's statement: any valid presentations of the fibre Jacobians,
`N_σ ≥ N`, finiteness (a) and the change of variables formula (b)) and
`thm36_3Indep : Thm36_3Indep` (the last sentence of (3): two valid presentations give the same
`J_L` for `p_L` large), from the canonical form `thm36_3Graph`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section6
open SpecialTransformations.Section8 SpecialTransformations.Section9
open ACVFQE.Models.ConcreteValued

namespace SpecializingHK.PaperII.Section3

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

namespace Thm36Pres

/-! ## RV powers and valuation equality -/

private def rvMul {α : Type} (t u : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.rvMul) ![t, u]

private def rvPow {α : Type} (t : LRVpt.Term α) : ℕ → LRVpt.Term α
  | 0 => PtTerm.rvOne
  | n + 1 => rvMul (rvPow t n) t

private def sameValue {α : Type} (t u : LRVpt.Term α) : LRVpt.Formula α :=
  PtTerm.le t u ⊓ PtTerm.le u t

private theorem sameValue_isQF {α : Type} (t u : LRVpt.Term α) : (sameValue t u).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem holds_sameValue {K α : Type} [LRV.Structure K] (pt : K) (a : α → K)
    (t u : LRVpt.Term α) :
    Holds pt (sameValue t u) a ↔
      iLe (M := K) (t.realize (M := Section2.Pointed K pt) a)
          (u.realize (M := Section2.Pointed K pt) a) ∧
      iLe (M := K) (u.realize (M := Section2.Pointed K pt) a)
          (t.realize (M := Section2.Pointed K pt) a) :=
  Formula.realize_inf.trans (and_congr
    (Formula.realize_rel₂ (L := LRVpt) (R := Sum.inl Rel.rvLe))
    (Formula.realize_rel₂ (L := LRVpt) (R := Sum.inl Rel.rvLe)))

private structure RVEncoding (K T : Type) [LRV.Structure K] [CommMonoid T] where
  enc : T → K
  one : enc 1 = iRVOne
  mul (x y : T) : enc (x * y) = iRVMul (enc x) (enc y)

private theorem realize_rvOne {K T α : Type} [LRV.Structure K] [CommMonoid T]
    (E : RVEncoding K T) (pt : K) (a : α → K) :
    PtTerm.rvOne.realize (M := Section2.Pointed K pt) a = E.enc 1 := by
  rw [E.one]
  exact (Term.realize_func (L := LRVpt) (M := Section2.Pointed K pt) (Section2.Pointed.mk pt ∘ a)
    (Sum.inl Fn.rvOne) Fin.elim0).trans
    (congrArg (Structure.funMap (L := LRV) (M := K) Fn.rvOne) (Subsingleton.elim _ _))

private theorem realize_rvMul {K T α : Type} [LRV.Structure K] [CommMonoid T]
    (E : RVEncoding K T) (pt : K) (a : α → K) (t u : LRVpt.Term α) {x y : T}
    (ht : t.realize (M := Section2.Pointed K pt) a = E.enc x)
    (hu : u.realize (M := Section2.Pointed K pt) a = E.enc y) :
    (rvMul t u).realize (M := Section2.Pointed K pt) a = E.enc (x * y) := by
  have h := Term.realize_functions_apply₂ (L := LRVpt) (M := Section2.Pointed K pt)
    (f := Sum.inl Fn.rvMul) (t₁ := t) (t₂ := u) (v := a)
  change (rvMul t u).realize (M := Section2.Pointed K pt) a =
    iRVMul (t.realize (M := Section2.Pointed K pt) a) (u.realize (M := Section2.Pointed K pt) a) at h
  exact h.trans (by rw [ht, hu]; exact (E.mul _ _).symm)

private theorem realize_rvPow {K T α : Type} [LRV.Structure K] [CommMonoid T]
    (E : RVEncoding K T) (pt : K) (a : α → K) (t : LRVpt.Term α) {x : T}
    (ht : t.realize (M := Section2.Pointed K pt) a = E.enc x) (n : ℕ) :
    (rvPow t n).realize (M := Section2.Pointed K pt) a = E.enc (x ^ n) := by
  induction n with
  | zero => exact (realize_rvOne E pt a).trans (congrArg E.enc (pow_zero x).symm)
  | succ n ih =>
    rw [rvPow, pow_succ]
    exact realize_rvMul E pt a _ _ ih ht

private abbrev modelRV (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] :
    RVEncoding M (CanonicalRV.RVSort M) :=
  ⟨Subtype.val, RVOperations.one_val, RVOperations.mul_val⟩

private theorem model_sameValue {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x y : CanonicalRV.RVSort M) :
    (iLe x.val y.val ∧ iLe y.val x.val) ↔ Values.vrv x = Values.vrv y := by
  rw [← Values.vrv_le_iff, ← Values.vrv_le_iff, le_antisymm_iff]

private abbrev localRV (L : PointedLocalField) : RVEncoding L.K (RVLUnit L.carrier) :=
  ⟨L.rvPt, (rvOne_eq (vL L.carrier)).symm,
    fun u v => (rvMul_eq (vL L.carrier) (some u) (some v)).symm⟩

private theorem local_sameValue (L : PointedLocalField) (x y : RVLUnit L.carrier) :
    (iLe (L.rvPt x) (L.rvPt y) ∧ iLe (L.rvPt y) (L.rvPt x)) ↔
      vrvZ L.carrier x = vrvZ L.carrier y := by
  obtain ⟨a, ha, hx⟩ := RVCalc.rv_surjective (vL L.carrier) x
  obtain ⟨b, hb, hy⟩ := RVCalc.rv_surjective (vL L.carrier) y
  rw [PointedLocalField.rvPt, PointedLocalField.rvPt,
    le_inr (vL L.carrier), le_inr (vL L.carrier), and_comm, ← le_antisymm_iff,
    ← hx, ← hy, RVCalc.vrv_rv, RVCalc.vrv_rv, vL_eq_iff ha hb,
    vrvZ_rv ha hx, vrvZ_rv hb hy]

private theorem vrvZ_pow (L : PointedLocalField) (u : RVLUnit L.carrier) (n : ℕ) :
    vrvZ L.carrier (u ^ n) = n * vrvZ L.carrier u := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    simp only [vrvZ, map_one, toAdd_one]
  | succ n ih =>
    rw [pow_succ, vrvZ_mul, ih, Nat.cast_succ, add_mul, one_mul]

/-! ## Step 1: Canonical presentation from the canonical graph -/

private theorem exists_canonical_presCode {α : Type} {k l : ℕ}
    (θ : LRVpt.Formula (α ⊕ (Fin (k + k) ⊕ Fin (l + l))))
    (g : LRVpt.Formula ((α ⊕ (Fin k ⊕ Fin l)) ⊕ (Fin 1 ⊕ Fin 0))) :
    ∃ τ : PresCode (α ⊕ (Fin k ⊕ Fin l)),
      τ.IsQF ∧
      ∀ (K : Type) [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K), ModelsTheory ϖ ACVFpt →
        ∀ s : α → K, IsCommutingBij ϖ s θ → PresentsFibreJacobian ϖ s θ g →
          PresentsFibreJacobianVal ϖ s θ τ := by
  let Dom := α ⊕ (Fin k ⊕ Fin l)
  let g_at_d : LRVpt.Formula ((Dom ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 0)) :=
    g.relabel (Sum.map Sum.inl id)
  let raw : LRVpt.Formula (Dom ⊕ Fin 1) :=
    exT (n := 1) (m := 0)
      (g_at_d ⊓ (Term.var (.inl (.inr 0))).equal (PtTerm.rv (Term.var (.inr (.inl 0)))))
  obtain ⟨graph, hgraph_qf, hgraph_qe⟩ := Thm36Three.pointedQE raw
  refine ⟨⟨1, Nat.one_pos, graph⟩, hgraph_qf, fun K _ _ ϖ hK s hbij hpres x z hdom => ?_⟩
  have hd_exists :
      ∃ d : VFType (M := K), d ≠ 0 ∧
        ((∃ j, j ≠ 0 ∧ HasFibreJacobian ϖ s θ z x j) → HasFibreJacobian ϖ s θ z x d) ∧
        ((¬ ∃ j, j ≠ 0 ∧ HasFibreJacobian ϖ s θ z x j) → d = 1) ∧
        ∀ d' : VFType (M := K),
          Holds ϖ g (Sum.elim (Sum.elim s (Sum.elim (fun m => (x m).val) z))
            (Sum.elim (fun _ => d'.val) Fin.elim0)) ↔ d' = d := by
    by_cases hex : ∃ j : VFType (M := K), j ≠ 0 ∧ HasFibreJacobian ϖ s θ z x j
    · obtain ⟨j, hj_ne, hj_jac⟩ := hex
      refine ⟨j, hj_ne, fun _ => hj_jac, fun hno => (hno ⟨j, hj_ne, hj_jac⟩).elim,
        fun d' => (hpres x z hdom d').trans ?_⟩
      constructor
      · intro h
        exact Thm36Three.hasFibreJacobian_unique hbij (h.1 ⟨j, hj_ne, hj_jac⟩).2 hj_jac
      · intro hd_eq
        rw [hd_eq]
        exact ⟨fun _ => ⟨hj_ne, hj_jac⟩, fun hno => (hno ⟨j, hj_ne, hj_jac⟩).elim⟩
    · refine ⟨1, one_ne_zero, fun h => (hex h).elim, fun _ => rfl,
        fun d' => (hpres x z hdom d').trans ?_⟩
      exact ⟨fun h => h.2 hex, fun h => ⟨fun h' => (hex h').elim, fun _ => h⟩⟩
  obtain ⟨d, hd_ne, hd_pos, hd_neg, hd_iff⟩ := hd_exists
  let t : DiamondIntegral.Section2.RV K :=
    ⟨CanonicalRV.encodedRv d, fun h =>
      hd_ne ((CanonicalRV.encodedRv_zero_iff d).mp (congrArg Subtype.val h))⟩
  let γ : Section2.Γ K := DiamondIntegral.Section2.rvFiniteValue t
  refine ⟨t, d, γ, ?_, hd_ne, hd_pos, hd_neg, DiamondIntegral.Section2.rvFiniteValue_val t,
    pow_one γ⟩
  intro t' _
  rw [hgraph_qe K ϖ hK]
  dsimp only [raw]
  rw [Thm36Three.holds_exVF]
  have hbody (dVec : Fin 1 → VFType (M := K)) :
      Holds ϖ (g_at_d ⊓ (Term.var (.inl (.inr 0))).equal (PtTerm.rv (Term.var (.inr (.inl 0)))))
        (Sum.elim (Sum.elim (Sum.elim s (Sum.elim (fun m => (x m).val) z)) (fun _ => t'))
          (Sum.elim (fun m => (dVec m).val) Fin.elim0)) ↔
        dVec 0 = d ∧ t' = iRv (dVec 0).val := by
    rw [Thm36Three.holds_inf, Thm36Three.holds_relabel, Thm36Three.holds_equal]
    refine and_congr ?_ ?_
    · refine (Iff.of_eq (congrArg (Holds ϖ g) ?_)).trans (hd_iff (dVec 0))
      funext idx
      rcases idx with (u | (m | j)) | (c | c)
      · rfl
      · rfl
      · rfl
      · exact congrArg (fun c' => (dVec c').val) (Subsingleton.elim c 0)
      · exact c.elim0
    · let a_d : ((Dom ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 0)) → K :=
        Sum.elim (Sum.elim (Sum.elim s (Sum.elim (fun m => (x m).val) z)) (fun _ => t'))
          (Sum.elim (fun m => (dVec m).val) Fin.elim0)
      let dTerm : LRVpt.Term ((Dom ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 0)) := Term.var (.inr (.inl 0))
      have hrv : (PtTerm.rv dTerm).realize (M := Section2.Pointed K ϖ) a_d =
          iRv (dVec 0).val :=
        Term.realize_functions_apply₁ (L := LRVpt) (M := Section2.Pointed K ϖ)
          (f := Sum.inl Fn.rvMap) (t := dTerm) (v := a_d)
      change t' = (PtTerm.rv dTerm).realize (M := Section2.Pointed K ϖ) a_d ↔
        t' = iRv (dVec 0).val
      rw [hrv]
  constructor
  · rintro ⟨dVec, hdVec⟩
    obtain ⟨h0, ht'⟩ := (hbody dVec).mp hdVec
    rw [h0] at ht'
    exact ht'
  · intro ht'
    refine ⟨fun _ => d, (hbody (fun _ => d)).mpr ⟨rfl, ht'⟩⟩

/-! ## Step 2: Arbitrary valid presentations agree with `ordZ d` in `L` for `p_L` large -/

private theorem eventually_presCode_eq_ordZ {p q k l_i : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF)
    (θ_i : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l_i + l_i)))) (hθ : θ_i.IsQF)
    (g_i : LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin l_i)) ⊕ (Fin 1 ⊕ Fin 0)))
    (hg : g_i.IsQF)
    (τ_i : PresCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin l_i))) (hτ : τ_i.IsQF)
    (hBij : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → IsCommutingBij ϖ s θ_i)
    (hPresG : ∀ (K : Type) [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → PresentsFibreJacobian ϖ s θ_i g_i)
    (hPresT : ∀ (K : Type) [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ s : Fin p ⊕ Fin q → K, IsSorted s → Holds ϖ B s → PresentsFibreJacobianVal ϖ s θ_i τ_i) :
    ∃ N₀ : ℕ, ∀ L : PointedLocalField, N₀ < L.p →
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
      ∀ (x y : Fin k → L.carrier) (e : Fin l_i → L.RV) (d : L.carrier),
        d ≠ 0 →
        L.HoldsAt₂ θ_i b c (Fin.append x y) (Fin.append e e) →
        Holds L.pt g_i
          (Sum.elim (Sum.elim (L.assign b c) (L.assign x e))
            (L.assign (fun _ => d) Fin.elim0)) →
        τ_i.valueL L (Sum.elim (L.assign b c) (L.assign x e)) =
          ((Section2.ordZ L.carrier d : ℚ) : WithTop ℚ) := by
  -- Part 1: unique finite witness in RV for `τ_i` on the domain of `θ_i`.
  let V₁ := (Fin p ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin l_i)
  let θ₁ : LRVpt.Formula V₁ :=
    θ_i.relabel (Thm36Three.θRel Sum.inl (fun m => .inr (.inl m)) (fun j => .inr (.inr j)))
  let τ₁ : LRVpt.Formula (V₁ ⊕ (Fin 0 ⊕ Fin 1)) :=
    τ_i.graph.relabel (Sum.map (Sum.map id (Sum.map (Fin.castAdd k) id)) Sum.inr)
  let nz_t : LRVpt.Formula (V₁ ⊕ (Fin 0 ⊕ Fin 1)) :=
    ∼((Term.var (.inr (.inr 0))).equal PtTerm.rvZero)
  let Θ₁ : LRVpt.Formula (Fin p ⊕ Fin q) :=
    allT (θ₁.imp (exUniqueT (τ₁ ⊓ nz_t)))
  -- Part 2: `vrv(t) = vrv(rv(d)^n)` whenever `θ_i`, `g_i`, and `τ_i` hold.
  let V₂ := (Fin p ⊕ Fin q) ⊕ (Fin ((k + k) + 1) ⊕ Fin (l_i + 1))
  let θ₂ : LRVpt.Formula V₂ :=
    θ_i.relabel (Thm36Three.θRel Sum.inl
      (fun m => .inr (.inl (Fin.castAdd 1 m)))
      (fun j => .inr (.inr (Fin.castAdd 1 j))))
  let g₂ : LRVpt.Formula V₂ :=
    g_i.relabel (Sum.elim
      (Sum.map id (Sum.map (fun m => Fin.castAdd 1 (Fin.castAdd k m)) (Fin.castAdd 1)))
      (Sum.elim (fun c => .inr (.inl (Fin.natAdd (k + k) c))) Fin.elim0))
  let τ₂ : LRVpt.Formula V₂ :=
    τ_i.graph.relabel (Sum.elim
      (Sum.map id (Sum.map (fun m => Fin.castAdd 1 (Fin.castAdd k m)) (Fin.castAdd 1)))
      (fun c => .inr (.inr (Fin.natAdd l_i c))))
  let dVar : LRVpt.Term V₂ := Term.var (.inr (.inl (Fin.natAdd (k + k) 0)))
  let tVar : LRVpt.Term V₂ := Term.var (.inr (.inr (Fin.natAdd l_i 0)))
  let eqVal : LRVpt.Formula V₂ := sameValue tVar (rvPow (PtTerm.rv dVar) τ_i.n)
  let Θ₂ : LRVpt.Formula (Fin p ⊕ Fin q) :=
    allT ((θ₂ ⊓ (g₂ ⊓ τ₂)).imp eqVal)
  have hnz_qf : nz_t.IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF.not
  have hΘ₁ : Downward Θ₁ :=
    (Downward.imp_of_isQF (isQF_relabel hθ _)
      (downward_exUniqueT ((isQF_relabel hτ _).inf hnz_qf))).allT
  have hΘ₂ : Downward Θ₂ :=
    (Downward.imp_of_isQF
      ((isQF_relabel hθ _).inf ((isQF_relabel hg _).inf (isQF_relabel hτ _)))
      (downward_of_isQF (sameValue_isQF _ _))).allT
  obtain ⟨N₀, hN₀⟩ := Thm36Three.eventually_of_downward_on B hB (Θ₁ ⊓ Θ₂) (hΘ₁.inf hΘ₂) (by
    intro R s hs hBs
    have hbij := hBij R.M R.ϖ R.models_ACVFpt s hs hBs
    have hpresG := hPresG R.M R.ϖ R.models_ACVFpt s hs hBs
    have hpresT := hPresT R.M R.ϖ R.models_ACVFpt s hs hBs
    rw [Thm36Three.holds_inf]
    refine ⟨?_, ?_⟩
    · -- `Θ₁` in `R.M`
      rw [holds_allT]
      intro xye hxye
      rw [Thm36Three.holds_imp, Thm36Three.holds_θRel]
      intro hθ_xye
      let xVF : Fin k → VFType (M := R.M) :=
        fun m => ⟨xye (.inl (Fin.castAdd k m)), hxye.1 (Fin.castAdd k m)⟩
      let yVal : Fin k → R.M := fun m => xye (.inl (Fin.natAdd k m))
      let eVal : Fin l_i → R.M := fun j => xye (.inr j)
      have hxy_eq : (fun m : Fin (k + k) => xye (.inl m)) =
          Fin.append (fun m => (xVF m).val) yVal := by
        funext m
        refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m <;>
          simp only [Fin.append_left, Fin.append_right, xVF, yVal]
      have hθ_dom : Holds R.ϖ θ_i
          (Sum.elim s (Sum.elim (Fin.append (fun m => (xVF m).val) yVal)
            (Fin.append eVal eVal))) := by
        refine Eq.mp (congrArg (Holds R.ϖ θ_i) ?_) hθ_xye
        funext idx
        rcases idx with u | (m | j)
        · rfl
        · exact congrFun hxy_eq m
        · rfl
      obtain ⟨t₀, _, _, ht₀_iff, _, _, _, _, _⟩ := hpresT xVF eVal ⟨yVal, hθ_dom⟩
      have ht₀_nz : t₀.val.val ≠ iRVZero := fun h0 => t₀.property (Subtype.ext h0)
      have hbody (w : Fin 0 ⊕ Fin 1 → R.M) (hw : IsSorted w) :
          Holds R.ϖ (τ₁ ⊓ nz_t) (Sum.elim (Sum.elim s xye) w) ↔
            w (.inr 0) = t₀.val.val ∧ w (.inr 0) ≠ iRVZero := by
        rw [Thm36Three.holds_inf, Thm36Three.holds_relabel, Thm36Three.holds_not,
          Thm36Three.holds_equal, Thm36Three.realize_ptRVZero]
        refine and_congr ?_ Iff.rfl
        refine (Iff.of_eq (congrArg (Holds R.ϖ τ_i.graph) ?_)).trans
          (ht₀_iff (w (.inr 0)) (hw.2 0))
        funext idx
        rcases idx with (u | (m | j)) | c
        · rfl
        · rfl
        · rfl
        · exact congrArg (fun z => w (.inr z)) (Subsingleton.elim c 0)
      rw [holds_exUniqueT]
      let w₀ : {w : Fin 0 ⊕ Fin 1 → R.M // IsSorted w} :=
        ⟨Sum.elim Fin.elim0 (fun _ => t₀.val.val), ⟨fun c => c.elim0, fun _ => t₀.val.property⟩⟩
      refine ⟨w₀, (hbody w₀.val w₀.property).mpr ⟨rfl, ht₀_nz⟩, fun w hw => ?_⟩
      obtain ⟨hw_eq, _⟩ := (hbody w.val w.property).mp hw
      apply Subtype.ext
      funext idx
      rcases idx with c | c
      · exact c.elim0
      · exact (congrArg (fun z => w.val (.inr z)) (Subsingleton.elim c 0)).trans hw_eq
    · -- `Θ₂` in `R.M`
      rw [holds_allT]
      intro w hw
      rw [Thm36Three.holds_imp, Thm36Three.holds_inf, Thm36Three.holds_inf,
        Thm36Three.holds_θRel, Thm36Three.holds_relabel, Thm36Three.holds_relabel]
      rintro ⟨hθ_w, hg_w, hτ_w⟩
      let xVF : Fin k → VFType (M := R.M) :=
        fun m => ⟨w (.inl (Fin.castAdd 1 (Fin.castAdd k m))),
          hw.1 (Fin.castAdd 1 (Fin.castAdd k m))⟩
      let yVal : Fin k → R.M := fun m => w (.inl (Fin.castAdd 1 (Fin.natAdd k m)))
      let dVF : VFType (M := R.M) :=
        ⟨w (.inl (Fin.natAdd (k + k) 0)), hw.1 (Fin.natAdd (k + k) 0)⟩
      let eVal : Fin l_i → R.M := fun j => w (.inr (Fin.castAdd 1 j))
      let tRV : CanonicalRV.RVSort R.M :=
        ⟨w (.inr (Fin.natAdd l_i 0)), hw.2 (Fin.natAdd l_i 0)⟩
      have hxy_eq : (fun m : Fin (k + k) => w (.inl (Fin.castAdd 1 m))) =
          Fin.append (fun m => (xVF m).val) yVal := by
        funext m
        refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m <;>
          simp only [Fin.append_left, Fin.append_right, xVF, yVal]
      have hθ_dom : Holds R.ϖ θ_i
          (Sum.elim s (Sum.elim (Fin.append (fun m => (xVF m).val) yVal)
            (Fin.append eVal eVal))) := by
        refine Eq.mp (congrArg (Holds R.ϖ θ_i) ?_) hθ_w
        funext idx
        rcases idx with u | (m | j)
        · rfl
        · exact congrFun hxy_eq m
        · rfl
      have hg_dom : Holds R.ϖ g_i
          (Sum.elim (Sum.elim s (Sum.elim (fun m => (xVF m).val) eVal))
            (Sum.elim (fun _ => dVF.val) Fin.elim0)) := by
        refine Eq.mp (congrArg (Holds R.ϖ g_i) ?_) hg_w
        funext idx
        rcases idx with (u | (m | j)) | (c | c)
        · rfl
        · rfl
        · rfl
        · exact congrArg (fun z => w (.inl (Fin.natAdd (k + k) z))) (Subsingleton.elim c 0)
        · exact c.elim0
      have hτ_dom : Holds R.ϖ τ_i.graph
          (Sum.elim (Sum.elim s (Sum.elim (fun m => (xVF m).val) eVal))
            (fun _ => tRV.val)) := by
        refine Eq.mp (congrArg (Holds R.ϖ τ_i.graph) ?_) hτ_w
        funext idx
        rcases idx with (u | (m | j)) | c
        · rfl
        · rfl
        · rfl
        · exact congrArg (fun z => w (.inr (Fin.natAdd l_i z))) (Subsingleton.elim c 0)
      obtain ⟨t₀, d₀, γ, ht₀_iff, _, hd₀_pos, hd₀_neg, hγ_val, hγ_pow⟩ :=
        hpresT xVF eVal ⟨yVal, hθ_dom⟩
      have hd_eq : dVF = d₀ := by
        have hg_spec := (hpresG xVF eVal ⟨yVal, hθ_dom⟩ dVF).mp hg_dom
        by_cases hex : ∃ j : VFType (M := R.M), j ≠ 0 ∧ HasFibreJacobian R.ϖ s θ_i eVal xVF j
        · exact Thm36Three.hasFibreJacobian_unique hbij (hg_spec.1 hex).2 (hd₀_pos hex)
        · exact (hg_spec.2 hex).trans (hd₀_neg hex).symm
      have ht_eq : tRV = t₀.val := Subtype.ext ((ht₀_iff tRV.val tRV.property).mp hτ_dom)
      rw [holds_sameValue]
      have hd_rv : (PtTerm.rv dVar).realize (M := Section2.Pointed R.M R.ϖ) (Sum.elim s w) =
          (modelRV R.M).enc (CanonicalRV.encodedRv dVF) :=
        Term.realize_functions_apply₁ (L := LRVpt) (M := Section2.Pointed R.M R.ϖ)
          (f := Sum.inl Fn.rvMap) (t := dVar) (v := Sum.elim s w)
      have hpow_real := realize_rvPow (modelRV R.M) R.ϖ (Sum.elim s w) (PtTerm.rv dVar) hd_rv τ_i.n
      have ht_real : tVar.realize (M := Section2.Pointed R.M R.ϖ) (Sum.elim s w) = tRV.val := rfl
      rw [ht_real, hpow_real]
      refine (model_sameValue (M := R.M) tRV (CanonicalRV.encodedRv dVF ^ τ_i.n)).mpr ?_
      rw [ht_eq, hd_eq]
      calc
        Values.vrv t₀.val
            = (DiamondIntegral.Section2.rvFiniteValue t₀).val :=
              (DiamondIntegral.Section2.rvFiniteValue_val t₀).symm
        _ = (γ ^ τ_i.n).val := by rw [← hγ_pow]
        _ = γ.val ^ τ_i.n := map_pow Values.gammaValHom γ τ_i.n
        _ = Values.vfValueHom d₀ ^ τ_i.n := by rw [hγ_val]
        _ = RVOperations.vrvHom (CanonicalRV.encodedRv d₀) ^ τ_i.n := rfl
        _ = RVOperations.vrvHom (CanonicalRV.encodedRv d₀ ^ τ_i.n) :=
              (map_pow RVOperations.vrvHom (CanonicalRV.encodedRv d₀) τ_i.n).symm
        _ = Values.vrv (CanonicalRV.encodedRv d₀ ^ τ_i.n) := rfl)
  -- Interpret `Θ₁ ⊓ Θ₂` in `L`.
  refine ⟨N₀, fun L hL b c hBc x y e d hd_ne hθ_L hg_L => ?_⟩
  obtain ⟨hΘ₁L, hΘ₂L⟩ := (Thm36Three.holds_inf L.pt _ _ _).mp (hN₀ L hL b c hBc)
  -- From `Θ₁`, obtain the unique `u ∈ RV(L)` satisfying `τ_i`.
  have hexU : ∃! u : RVLUnit L.carrier,
      τ_i.HoldsL L (Sum.elim (L.assign b c) (L.assign x e)) u := by
    have hAll := (PointedLocalField.holds_allT L _ (L.assign b c)).mp hΘ₁L (Fin.append x y) e
    rw [Thm36Three.holds_imp, Thm36Three.holds_θRel] at hAll
    have hθ_L' : Holds L.pt θ_i
        (Sum.elim (Sum.elim (L.assign b c) (L.assign (Fin.append x y) e) ∘ Sum.inl)
          (Sum.elim (Sum.elim (L.assign b c) (L.assign (Fin.append x y) e) ∘ fun m => .inr (.inl m))
            (Fin.append
              (Sum.elim (L.assign b c) (L.assign (Fin.append x y) e) ∘ fun j => .inr (.inr j))
              (Sum.elim (L.assign b c) (L.assign (Fin.append x y) e) ∘ fun j => .inr (.inr j))))) := by
      refine Eq.mp (congrArg (Holds L.pt θ_i) ?_) hθ_L
      funext idx
      rcases idx with u | (m | j)
      · rfl
      · rfl
      · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
          simp only [PointedLocalField.assign, mixedAssign, Function.comp_apply,
            Sum.elim_inr, Fin.append_left, Fin.append_right]
    obtain ⟨xt, hxt, huniq⟩ := (PointedLocalField.holds_exUniqueT L _ _).mp (hAll hθ_L')
    have hbodyL (t : L.RV) :
        Holds L.pt (τ₁ ⊓ nz_t)
          (Sum.elim (Sum.elim (L.assign b c) (L.assign (Fin.append x y) e))
            (L.assign Fin.elim0 (fun _ => t))) ↔
          Holds L.pt τ_i.graph
            (Sum.elim (Sum.elim (L.assign b c) (L.assign x e)) (fun _ => Sum.inr t)) ∧
          t ≠ none := by
      rw [Thm36Three.holds_inf, Thm36Three.holds_relabel, Thm36Three.holds_not,
        Thm36Three.holds_equal, Thm36Three.realize_ptRVZero]
      refine and_congr ?_ ?_
      · apply iff_of_eq
        apply congrArg (Holds L.pt τ_i.graph)
        funext idx
        rcases idx with (u | (m | j)) | c0
        · rfl
        · simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
            PointedLocalField.assign, mixedAssign, Fin.append_left]
        · rfl
        · rfl
      · change (Sum.inr t : L.K) ≠ iRVZero ↔ t ≠ none
        rw [rvZero_eq (vL L.carrier)]
        exact not_congr (Sum.inr.injEq t none).to_iff
    have hxt_eq : xt = (Fin.elim0, fun _ => xt.2 0) :=
      Prod.ext (Subsingleton.elim _ _)
        (funext fun c0 => congrArg xt.2 (Subsingleton.elim c0 0))
    rw [hxt_eq] at hxt
    obtain ⟨hxt_holds, hxt_ne⟩ := (hbodyL (xt.2 0)).mp hxt
    cases hopt : xt.2 0 with
    | none => exact (hxt_ne hopt).elim
    | some u₀ =>
      rw [hopt] at hxt_holds
      refine ⟨u₀, hxt_holds, fun u hu => ?_⟩
      have hu_pair : (Fin.elim0, fun _ : Fin 1 => (some u : L.RV)) = xt :=
        huniq (Fin.elim0, fun _ => some u) ((hbodyL (some u)).mpr ⟨hu, Option.some_ne_none u⟩)
      have hu_val : (some u : L.RV) = xt.2 0 := congrFun (congrArg Prod.snd hu_pair) 0
      exact Option.some.inj (hu_val.trans hopt)
  -- Evaluate `τ_i.valueL` at `u := hexU.choose`, and deduce `vrvZ u = n * ordZ d` from `Θ₂`.
  let u : RVLUnit L.carrier := hexU.choose
  have hu_holds : τ_i.HoldsL L (Sum.elim (L.assign b c) (L.assign x e)) u := hexU.choose_spec.1
  let vfArg : Fin ((k + k) + 1) → L.carrier := Fin.append (Fin.append x y) (fun _ : Fin 1 => d)
  let rvArg : Fin (l_i + 1) → L.RV := Fin.append e (fun _ : Fin 1 => (some u : L.RV))
  have hAll₂ := (PointedLocalField.holds_allT L _ (L.assign b c)).mp hΘ₂L vfArg rvArg
  rw [Thm36Three.holds_imp, Thm36Three.holds_inf, Thm36Three.holds_inf,
    Thm36Three.holds_θRel, Thm36Three.holds_relabel, Thm36Three.holds_relabel] at hAll₂
  let aL : V₂ → L.K := Sum.elim (L.assign b c) (L.assign vfArg rvArg)
  have hθ_L₂ : Holds L.pt θ_i
      (Sum.elim (aL ∘ Sum.inl)
        (Sum.elim (aL ∘ fun m => .inr (.inl (Fin.castAdd 1 m)))
          (Fin.append
            (aL ∘ fun j => .inr (.inr (Fin.castAdd 1 j)))
            (aL ∘ fun j => .inr (.inr (Fin.castAdd 1 j)))))) := by
    refine Eq.mp (congrArg (Holds L.pt θ_i) ?_) hθ_L
    funext idx
    rcases idx with u_bc | (m | j)
    · rfl
    · simp only [aL, vfArg, Function.comp_apply, Sum.elim_inr, PointedLocalField.assign,
        mixedAssign, Sum.elim_inl, Fin.append_left]
    · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
        simp only [aL, rvArg, Function.comp_apply, Sum.elim_inr, PointedLocalField.assign,
          mixedAssign, Fin.append_left, Fin.append_right]
  have hg_L₂ : Holds L.pt g_i
      (aL ∘ Sum.elim
        (Sum.map id (Sum.map (fun m => Fin.castAdd 1 (Fin.castAdd k m)) (Fin.castAdd 1)))
        (Sum.elim (fun c0 => .inr (.inl (Fin.natAdd (k + k) c0))) Fin.elim0)) := by
    refine Eq.mp (congrArg (Holds L.pt g_i) ?_) hg_L
    funext idx
    rcases idx with (u_bc | (m | j)) | (c0 | c0)
    · rfl
    · simp only [aL, vfArg, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Sum.map_inl,
        Sum.map_inr, PointedLocalField.assign, mixedAssign, Fin.append_left]
    · simp only [aL, rvArg, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
        Sum.map_inr, PointedLocalField.assign, mixedAssign, Fin.append_left]
    · simp only [aL, vfArg, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
        PointedLocalField.assign, mixedAssign, Fin.append_right]
    · exact c0.elim0
  have hτ_L₂ : Holds L.pt τ_i.graph
      (aL ∘ Sum.elim
        (Sum.map id (Sum.map (fun m => Fin.castAdd 1 (Fin.castAdd k m)) (Fin.castAdd 1)))
        (fun c0 => .inr (.inr (Fin.natAdd l_i c0)))) := by
    refine Eq.mp (congrArg (Holds L.pt τ_i.graph) ?_) hu_holds
    funext idx
    rcases idx with (u_bc | (m | j)) | c0
    · rfl
    · simp only [aL, vfArg, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Sum.map_inl,
        Sum.map_inr, PointedLocalField.assign, mixedAssign, Fin.append_left]
    · simp only [aL, rvArg, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
        Sum.map_inr, PointedLocalField.assign, mixedAssign, Fin.append_left]
    · simp only [aL, rvArg, Function.comp_apply, Sum.elim_inr, PointedLocalField.assign,
        mixedAssign, PointedLocalField.rvPt, Fin.append_right]
  have hSame := hAll₂ ⟨hθ_L₂, hg_L₂, hτ_L₂⟩
  rw [holds_sameValue] at hSame
  let u_d : RVLUnit L.carrier :=
    QuotientGroup.mk (s := RVCalc.principalUnits (vL L.carrier)) (Units.mk0 d hd_ne)
  have hrv_d : rvL L.carrier d = some u_d := RVCalc.rv_of_ne hd_ne
  have hd_real : (PtTerm.rv dVar).realize (M := Section2.Pointed L.K L.pt) aL =
      (localRV L).enc u_d := by
    have hd_var : dVar.realize (M := Section2.Pointed L.K L.pt) aL = Sum.inl d := by
      simp only [dVar, Term.realize_var, aL, vfArg, Sum.elim_inr, PointedLocalField.assign,
        mixedAssign, Sum.elim_inl, Fin.append_right]
    have hrv : (PtTerm.rv dVar).realize (M := Section2.Pointed L.K L.pt) aL =
        iRv (M := L.K) (Sum.inl d) :=
      (Term.realize_functions_apply₁ (L := LRVpt) (M := Section2.Pointed L.K L.pt)
        (f := Sum.inl Fn.rvMap) (t := dVar) (v := aL)).trans (congrArg iRv hd_var)
    refine hrv.trans ?_
    change iRv (M := L.K) (Sum.inl d) = Sum.inr (some u_d)
    rw [rvMap_eq (vL L.carrier) d, RVCalc.rv_of_ne hd_ne]
    rfl
  have ht_real : tVar.realize (M := Section2.Pointed L.K L.pt) aL = L.rvPt u := by
    simp only [tVar, Term.realize_var, aL, rvArg, Sum.elim_inr, PointedLocalField.assign,
      mixedAssign, PointedLocalField.rvPt, Fin.append_right]
  have hpow_real := realize_rvPow (localRV L) L.pt aL (PtTerm.rv dVar) hd_real τ_i.n
  rw [ht_real, hpow_real] at hSame
  have hvrv_eq : vrvZ L.carrier u = τ_i.n * Section2.ordZ L.carrier d := by
    have h1 := (local_sameValue L u (u_d ^ τ_i.n)).mp hSame
    rw [vrvZ_pow, vrvZ_rv hd_ne hrv_d] at h1
    exact h1
  rw [PresCode.valueL, dite_eq_left hexU]
  change (((vrvZ L.carrier u : ℚ) / (τ_i.n : ℚ) : ℚ) : WithTop ℚ) =
    ((Section2.ordZ L.carrier d : ℚ) : WithTop ℚ)
  rw [hvrv_eq, Int.cast_mul, Int.cast_natCast,
    mul_div_cancel_left₀ _ (by exact_mod_cast τ_i.pos.ne')]

end Thm36Pres

open Thm36Pres Thm36Three in
theorem thm36_3Indep : Thm36_3Indep := by
  intro p q k B hB χX χY χF N r l ξ ε θ hData τ₁ τ₂ hτ₁ hτ₂
  obtain ⟨hθ_qf, hθ_bij, hDataL⟩ := hData
  obtain ⟨g, hg_qf, hg_pres⟩ := (thm36_3Graph B hB χX χY χF N r l ξ ε θ
    ⟨hθ_qf, hθ_bij, hDataL⟩).1
  choose N_g hN_g using fun i =>
    eventually_g_functional B hB (θ i) (hθ_qf i) (g i) (hg_qf i)
      (fun K _ ϖ hK s hs hBs => hθ_bij K ϖ hK s hs hBs i)
      (fun K _ _ ϖ hK s hs hBs => hg_pres K ϖ hK s hs hBs i)
  choose N₁ hN₁ using fun i =>
    eventually_presCode_eq_ordZ B hB (θ i) (hθ_qf i) (g i) (hg_qf i) (τ₁ i) (hτ₁.1 i)
      (fun K _ ϖ hK s hs hBs => hθ_bij K ϖ hK s hs hBs i)
      (fun K _ _ ϖ hK s hs hBs => hg_pres K ϖ hK s hs hBs i)
      (fun K _ _ ϖ hK s hs hBs => hτ₁.2 K ϖ hK s hs hBs i)
  choose N₂ hN₂ using fun i =>
    eventually_presCode_eq_ordZ B hB (θ i) (hθ_qf i) (g i) (hg_qf i) (τ₂ i) (hτ₂.1 i)
      (fun K _ ϖ hK s hs hBs => hθ_bij K ϖ hK s hs hBs i)
      (fun K _ _ ϖ hK s hs hBs => hg_pres K ϖ hK s hs hBs i)
      (fun K _ _ ϖ hK s hs hBs => hτ₂.2 K ϖ hK s hs hBs i)
  let N_per (i : Fin r) : ℕ := max (N_g i) (max (N₁ i) (N₂ i))
  let N' : ℕ := max N (Finset.univ.sup N_per)
  refine ⟨N', fun L hL b c hBc => ?_⟩
  have hLN : N < L.p := (le_max_left _ _).trans_lt hL
  have hL_per (i : Fin r) : N_per i < L.p :=
    (Finset.le_sup (f := N_per) (Finset.mem_univ i)).trans_lt ((le_max_right _ _).trans_lt hL)
  have hL_g (i : Fin r) : N_g i < L.p := (le_max_left _ _).trans_lt (hL_per i)
  have hL₁ (i : Fin r) : N₁ i < L.p :=
    (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt (hL_per i))
  have hL₂ (i : Fin r) : N₂ i < L.p :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hL_per i))
  have hpres_eq : ∀ i (x y : Fin k → L.carrier) (z : Fin (l i) → L.RV),
      L.HoldsAt₂ (θ i) b c (Fin.append x y) (Fin.append z z) →
      (τ₁ i).valueL L (Sum.elim (L.assign b c) (L.assign x z)) =
        (τ₂ i).valueL L (Sum.elim (L.assign b c) (L.assign x z)) := by
    intro i x y z hθ_L
    obtain ⟨d, hd_ne, hd_iff⟩ := hN_g i L (hL_g i) b c hBc x y z hθ_L
    have hg_d := (hd_iff d).mpr rfl
    exact (hN₁ i L (hL₁ i) b c hBc x y z d hd_ne hθ_L hg_d).trans
      (hN₂ i L (hL₂ i) b c hBc x y z d hd_ne hθ_L hg_d).symm
  refine ⟨hpres_eq, fun F hFBij x hxX => ?_⟩
  obtain ⟨_, hDataF⟩ := hDataL L hLN b c hBc
  obtain ⟨_, hξ_uniq, hε_uniq, hθ_graph⟩ := hDataF F hFBij
  have hi : ∃! i, L.HoldsAt₂ (ξ i) b c x Fin.elim0 := hξ_uniq x hxX
  have hz : ∃! z : Fin (l hi.choose) → L.RV, L.HoldsAt₂ (ε hi.choose) b c x z :=
    hε_uniq hi.choose x hi.choose_spec.1
  rw [jacobianPresL, dite_eq_left hi, dite_eq_left hz,
    jacobianPresL, dite_eq_left hi, dite_eq_left hz]
  exact hpres_eq hi.choose x (F x) hz.choose
    (hθ_graph hi.choose x hz.choose hi.choose_spec.1 hz.choose_spec.1).2

open Thm36Pres Thm36Three in
theorem thm36_3 : Thm36_3 := by
  intro p q k B hB χX χY χF N r l ξ ε θ hData
  obtain ⟨⟨g, hg_qf, hg_pres⟩, hGraph⟩ := thm36_3Graph B hB χX χY χF N r l ξ ε θ hData
  obtain ⟨hθ_qf, hθ_bij, hDataL⟩ := hData
  constructor
  · choose τ hτ_qf hτ_pres using fun i => exists_canonical_presCode (θ i) (g i)
    exact ⟨τ, hτ_qf, fun K _ _ ϖ hK s hs hBs i =>
      hτ_pres i K ϖ hK s (hθ_bij K ϖ hK s hs hBs i) (hg_pres K ϖ hK s hs hBs i)⟩
  · intro τ hτ σ hσ_qf hσ_tot
    obtain ⟨Nσ', hNσ'⟩ := hGraph g hg_qf hg_pres σ hσ_qf hσ_tot
    choose N_g hN_g using fun i =>
      eventually_g_functional B hB (θ i) (hθ_qf i) (g i) (hg_qf i)
        (fun K _ ϖ hK s hs hBs => hθ_bij K ϖ hK s hs hBs i)
        (fun K _ _ ϖ hK s hs hBs => hg_pres K ϖ hK s hs hBs i)
    choose N_τ hN_τ using fun i =>
      eventually_presCode_eq_ordZ B hB (θ i) (hθ_qf i) (g i) (hg_qf i) (τ i) (hτ.1 i)
        (fun K _ ϖ hK s hs hBs => hθ_bij K ϖ hK s hs hBs i)
        (fun K _ _ ϖ hK s hs hBs => hg_pres K ϖ hK s hs hBs i)
        (fun K _ _ ϖ hK s hs hBs => hτ.2 K ϖ hK s hs hBs i)
    let N_per (i : Fin r) : ℕ := max (N_g i) (N_τ i)
    let Nσ : ℕ := max (max N Nσ') (Finset.univ.sup N_per)
    refine ⟨Nσ, (le_max_left N Nσ').trans (le_max_left _ _), fun L hL b c hBc F hFBij => ?_⟩
    have hLN : N < L.p := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hL)
    have hLNσ' : Nσ' < L.p := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hL)
    have hL_per (i : Fin r) : N_per i < L.p :=
      (Finset.le_sup (f := N_per) (Finset.mem_univ i)).trans_lt ((le_max_right _ _).trans_lt hL)
    have hL_g (i : Fin r) : N_g i < L.p := (le_max_left _ _).trans_lt (hL_per i)
    have hL_τ (i : Fin r) : N_τ i < L.p := (le_max_right _ _).trans_lt (hL_per i)
    obtain ⟨hσ_fin, hjacG_fin, hInt⟩ := hNσ' L hLNσ' b c hBc F hFBij
    obtain ⟨_, hDataF⟩ := hDataL L hLN b c hBc
    obtain ⟨hξ_sub, hξ_uniq, hε_uniq, hθ_graph⟩ := hDataF F hFBij
    have hJ_eq (x : Fin k → L.carrier) :
        jacobianPresL L ξ ε τ b c x = jacobianL L ξ ε g b c x := by
      by_cases hxX : L.HoldsAt₂ χX b c x Fin.elim0
      · have hi : ∃! i, L.HoldsAt₂ (ξ i) b c x Fin.elim0 := hξ_uniq x hxX
        have hz : ∃! z : Fin (l hi.choose) → L.RV, L.HoldsAt₂ (ε hi.choose) b c x z :=
          hε_uniq hi.choose x hi.choose_spec.1
        have hθ_x := (hθ_graph hi.choose x hz.choose hi.choose_spec.1 hz.choose_spec.1).2
        obtain ⟨d, hd_ne, hd_iff⟩ := hN_g hi.choose L (hL_g hi.choose) b c hBc x (F x) hz.choose hθ_x
        have hd : ∃! d' : L.carrier, Holds L.pt (g hi.choose)
            (Sum.elim (Sum.elim (L.assign b c) (L.assign x hz.choose))
              (L.assign (fun _ => d') Fin.elim0)) :=
          ⟨d, (hd_iff d).mpr rfl, fun d' hd' => (hd_iff d').mp hd'⟩
        have hd_eq : hd.choose = d := (hd_iff hd.choose).mp hd.choose_spec.1
        rw [jacobianPresL, dite_eq_left hi, dite_eq_left hz,
          jacobianL, dite_eq_left hi, dite_eq_left hz, dite_eq_left hd,
          hd_eq, ite_eq_right hd_ne]
        exact hN_τ hi.choose L (hL_τ hi.choose) b c hBc x (F x) hz.choose d hd_ne hθ_x
          ((hd_iff d).mpr rfl)
      · have hno : ¬ ∃! i, L.HoldsAt₂ (ξ i) b c x Fin.elim0 := fun hi =>
          hxX (hξ_sub hi.choose x hi.choose_spec.1)
        rw [jacobianPresL, jacobianL, dite_eq_right hno, dite_eq_right hno]
    refine ⟨⟨hσ_fin, fun x hxX => (hJ_eq x).symm ▸ hjacG_fin x hxX⟩, ?_⟩
    simpa only [hJ_eq] using hInt

end SpecializingHK.PaperII.Section3
