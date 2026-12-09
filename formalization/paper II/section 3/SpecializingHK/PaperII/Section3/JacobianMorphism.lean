import SpecializingHK.PaperII.Section3.Statements
import «section 3».GammaGroundMeasuredVFSemiring
import «section 3».GammaMeasuredVFProductArrows
import «section 3».GammaGroundFibreInterior
import «section 3».GammaGroundJacobianDensityForms
import «section 3».GammaGroundEssentialVFRestriction
import Section9.PartialDerivativeFormula

/-!
# The Jacobian morphism claim before Theorem 3.6

For a definable bijection `H : A → B` between definable subsets of `VF^k` (no `RV` coordinates)
over a `GammaGroundContext`:
* **(a)** outside a definable subset `E ⊆ A` of `VF`-dimension `< k`, the map `H` has a nonzero
  `VF`-Jacobian (`HasMixedVFJacobianAt`);
* **(b)** for every object `V` of `μVF[k]` with domain `B` (`RV` arity `0`) and volume form `σ`,
  putting `J_H(p) = vv(Jac_VF H(p))` where `H` has a nonzero Jacobian and `1` (the neutral element
  of `Γ`, written `0` additively in the paper) otherwise gives a volume form `ω = (σ ∘ H) · J_H`
  on `A`, an object `W = (A, ω)` of `μVF[k]`, an essential bijection agreeing with `H` on its
  source and satisfying equation (2.1) with nonzero Jacobian everywhere on its source, and a
  morphism `GammaGroundMeasuredVFHom … W V` (so `[W] = [V]` in `K₊ μVF[*]`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section8 SpecialTransformations.Section9
open DiamondIntegral.Section3
open IntegrationInACVF.Section7

namespace SpecializingHK.PaperII.Section3

/-! ## Raw formula for the partial `VF`-Jacobian over a `GammaGround` base -/

section PartialJacobianFormula

open Classical

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {hc : CanonicalStructure.IsCanonical (M := M)} {ground : GammaParameters.Base (M := M)}

local notation "VF" => VFType (M := M)
local notation "v" => Values.vfValueHom (M := M)

private abbrev Pair0 (k : ℕ) := (Fin k ⊕ Fin 0) ⊕ (Fin k ⊕ Fin 0)
private abbrev Entry (k : ℕ) := Fin k × Fin k
private abbrev MatCode (k : ℕ) := Pair0 k ⊕ Entry k
private abbrev TolCode (k : ℕ) := MatCode k ⊕ Fin 1
private abbrev RadCode (k : ℕ) := TolCode k ⊕ Fin 1
private abbrev IncCode (k : ℕ) := RadCode k ⊕ Fin 1
private abbrev OutCode (k : ℕ) := IncCode k ⊕ Fin k

private def inAt {k : ℕ} (l : Fin k) : OutCode k :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl l))))))

private def valAt {k : ℕ} (l : Fin k) : OutCode k :=
  .inl (.inl (.inl (.inl (.inl (.inr (.inl l))))))

private def matAt {k : ℕ} (i j : Fin k) : OutCode k :=
  .inl (.inl (.inl (.inl (.inr (i, j)))))

private def tolAt {k : ℕ} : OutCode k := .inl (.inl (.inl (.inr 0)))
private def radAt {k : ℕ} : OutCode k := .inl (.inl (.inr 0))
private def incAt {k : ℕ} : OutCode k := .inl (.inr 0)
private def outAt {k : ℕ} (l : Fin k) : OutCode k := .inr l

private def shiftedPairTerm {k : ℕ} (j : Fin k) : Pair0 k → LRV.Term (OutCode k)
  | .inl (.inl l) =>
    if l = j then .func Fn.vfAdd ![.var (inAt l), .var incAt] else .var (inAt l)
  | .inl (.inr o) => o.elim0
  | .inr (.inl l) => .var (outAt l)
  | .inr (.inr o) => o.elim0

private noncomputable def shiftedPair {k : ℕ} (j : Fin k) (z : OutCode k → M) : Pair0 k → M :=
  fun idx => (shiftedPairTerm j idx).realize z

private def shiftedPairMap {k : ℕ} (S : Set M) (j : Fin k) :
    Map (DefSet.univ (rawTupleSpace LRV M (OutCode k)) S)
      (DefSet.univ (rawTupleSpace LRV M (Pair0 k)) S) :=
  Map.ofCodes _ (shiftedPair j) (shiftedPair j)
    (fun idx => (shiftedPairTerm j idx).definableFun_realize.mono (Set.empty_subset S))
    (fun _ => Set.mem_univ _) (fun _ => rfl)

private noncomputable def scaledTerm {k : ℕ} : LRV.Term (OutCode k) :=
  RingSyntax.ofRingTerm (FirstOrder.Ring.termOfFreeCommRing
    (FreeCommRing.of tolAt * FreeCommRing.of incAt))

private noncomputable def errorTerm {k : ℕ} (i j : Fin k) : LRV.Term (OutCode k) :=
  RingSyntax.ofRingTerm (FirstOrder.Ring.termOfFreeCommRing
    (FreeCommRing.of (outAt i) - FreeCommRing.of (valAt i) -
      FreeCommRing.of (matAt i j) * FreeCommRing.of incAt))

private def goodOut {k : ℕ} (G : Set (Pair0 k → M)) (i j : Fin k) : Set (OutCode k → M) :=
  {z | shiftedPair j z ∈ G ∧ ¬ termValueLe scaledTerm (errorTerm i j) z}

private theorem goodOut_definable {k : ℕ} {G : Set (Pair0 k → M)}
    (hG : GammaGroundRawDefinable hc ground G) (i j : Fin k) :
    GammaGroundRawDefinable hc ground (goodOut G i j) :=
  (GammaGroundDefinable.preimage hG (shiftedPairMap ground.real j)).inter
    (GammaGroundRawDefinable.of_real
      (termValueLe_definable ground.real scaledTerm (errorTerm i j)).compl)

private def goodInc {k : ℕ} (G : Set (Pair0 k → M)) (i j : Fin k) : Set (IncCode k → M) :=
  {z | ((iVF (z (.inr 0)) ∧ z (.inr 0) ≠ iVFZero) ∧
      ¬ termValueLe (.var (.inl (.inr 0))) (.var (.inr 0)) z) →
    ∃ y : Fin k → M, Sum.elim z y ∈ goodOut G i j}

private theorem goodInc_definable {k : ℕ} {G : Set (Pair0 k → M)}
    (hG : GammaGroundRawDefinable hc ground G) (i j : Fin k) :
    GammaGroundRawDefinable hc ground (goodInc G i j) := by
  have hcond : ground.real.Definable LRV
      {z : IncCode k → M | (iVF (z (.inr 0)) ∧ z (.inr 0) ≠ iVFZero) ∧
        ¬ termValueLe (.var (.inl (.inr 0))) (.var (.inr 0)) z} :=
    (properRadiusAt_definable ground.real (.inr 0 : IncCode k)).inter
      (termValueLe_definable ground.real
        (.var (.inl (.inr 0)) : LRV.Term (IncCode k)) (.var (.inr 0))).compl
  exact ((GammaGroundRawDefinable.of_real hcond).himp
    (goodOut_definable hG i j).exists_of_finite).congr (fun _ => Iff.rfl)

private def goodRad {k : ℕ} (G : Set (Pair0 k → M)) (i j : Fin k) : Set (RadCode k → M) :=
  {z | (iVF (z (.inr 0)) ∧ z (.inr 0) ≠ iVFZero) ∧
    ∀ t : Fin 1 → M, Sum.elim z t ∈ goodInc G i j}

private theorem goodRad_definable {k : ℕ} {G : Set (Pair0 k → M)}
    (hG : GammaGroundRawDefinable hc ground G) (i j : Fin k) :
    GammaGroundRawDefinable hc ground (goodRad G i j) :=
  (GammaGroundRawDefinable.of_real (properRadiusAt_definable ground.real (.inr 0 : RadCode k))).inter
    (goodInc_definable hG i j).forall_of_finite

private def goodTol {k : ℕ} (G : Set (Pair0 k → M)) (i j : Fin k) : Set (TolCode k → M) :=
  {z | (iVF (z (.inr 0)) ∧ z (.inr 0) ≠ iVFZero) →
    ∃ r : Fin 1 → M, Sum.elim z r ∈ goodRad G i j}

private theorem goodTol_definable {k : ℕ} {G : Set (Pair0 k → M)}
    (hG : GammaGroundRawDefinable hc ground G) (i j : Fin k) :
    GammaGroundRawDefinable hc ground (goodTol G i j) :=
  (GammaGroundRawDefinable.of_real (properRadiusAt_definable ground.real (.inr 0 : TolCode k))).himp
    (goodRad_definable hG i j).exists_of_finite

private def partialEntryTest {k : ℕ} (G : Set (Pair0 k → M)) (i j : Fin k) : Set (MatCode k → M) :=
  {z | ∀ e : Fin 1 → M, Sum.elim z e ∈ goodTol G i j}

private theorem partialEntryTest_definable {k : ℕ} {G : Set (Pair0 k → M)}
    (hG : GammaGroundRawDefinable hc ground G) (i j : Fin k) :
    GammaGroundRawDefinable hc ground (partialEntryTest G i j) :=
  (goodTol_definable hG i j).forall_of_finite

private def matCode {k : ℕ} (x y : (rawMixedSpace (M := M) k 0).Carrier)
    (D : Matrix (Fin k) (Fin k) VF) : MatCode k → M :=
  Sum.elim (Sum.elim (mixedValues x) (mixedValues y)) (fun ij => (D ij.1 ij.2).val)

private theorem mem_rawGraph0_iff {k : ℕ}
    {A B : GammaGroundDefSet hc ground (rawMixedSpace (M := M) k 0)}
    (H : GammaGroundMap A B) (x y : (rawMixedSpace (M := M) k 0).Carrier) :
    Sum.elim (mixedValues x) (mixedValues y) ∈
        (rawMixedSpace k 0).relation (rawMixedSpace k 0) H.graph ↔
      H.graph x y := by
  let xc : (rawMixedSpace (M := M) k 0).domain := ⟨mixedValues x, mixedValues_mem_domain x⟩
  let yc : (rawMixedSpace (M := M) k 0).domain := ⟨mixedValues y, mixedValues_mem_domain y⟩
  have hx : (rawMixedSpace k 0).decode xc = x := decode_mixedValues x
  have hy : (rawMixedSpace k 0).decode yc = y := decode_mixedValues y
  have h := (rawMixedSpace k 0).relation_decode (rawMixedSpace k 0) H.graph xc yc
  rw [hx, hy] at h
  exact h

private theorem partialEntryTest_iff {k : ℕ}
    {A B : GammaGroundDefSet hc ground (rawMixedSpace (M := M) k 0)}
    (H : GammaGroundMap A B) (p : A) (D : Matrix (Fin k) (Fin k) VF) (i j : Fin k) :
    let a : Fin k → VF := p.val.1
    matCode p.val (H p).val D ∈
        partialEntryTest ((rawMixedSpace k 0).relation (rawMixedSpace k 0) H.graph) i j ↔
      ∀ ε : Values.Gamma (M := M), ∃ δ : Values.Gamma (M := M),
        ∀ t : VF, t ≠ 0 → δ.val < v t →
          ∃ hx : (a + Pi.single j t, Fin.elim0) ∈ A.carrier,
            ε.val * v t <
              v ((H ⟨(a + Pi.single j t, Fin.elim0), hx⟩).val.1 i -
                (H p).val.1 i - D i j * t) := by
  intro a
  let G := (rawMixedSpace k 0).relation (rawMixedSpace k 0) H.graph
  let z₀ := matCode p.val (H p).val D
  have hshift (e r t : VF) (yr : Fin k → M) :
      shiftedPair j (Sum.elim (Sum.elim (Sum.elim (Sum.elim z₀ ![e.val]) ![r.val]) ![t.val]) yr) =
        Sum.elim (mixedValues (a + Pi.single j t, Fin.elim0)) (Sum.elim yr Fin.elim0) := by
    let w0 := Sum.elim (Sum.elim (Sum.elim (Sum.elim z₀ ![e.val]) ![r.val]) ![t.val]) yr
    funext idx
    rcases idx with ((l | o) | (l | o))
    · change (shiftedPairTerm j (.inl (.inl l))).realize w0 =
        ((a + (Pi.single j t : Fin k → VF)) l).val
      by_cases hl : l = j
      · subst hl
        rw [shiftedPairTerm, ite_eq_left rfl, Pi.add_apply, Pi.single_eq_same]
        change Structure.funMap (L := LRV) Fn.vfAdd
            (fun u => (![Term.var (inAt l), Term.var incAt] u).realize w0) =
          iVFAdd (a l).val t.val
        exact congrArg (Structure.funMap (L := LRV) Fn.vfAdd)
          (funext fun u => by fin_cases u <;> rfl)
      · rw [shiftedPairTerm, ite_eq_right hl, Pi.add_apply, Pi.single_eq_of_ne hl, add_zero]
        rfl
    · exact o.elim0
    · rfl
    · exact o.elim0
  have hout (e r t : VF) :
      (∃ yr : Fin k → M,
          Sum.elim (Sum.elim (Sum.elim (Sum.elim z₀ ![e.val]) ![r.val]) ![t.val]) yr ∈
            goodOut G i j) ↔
        ∃ hx : (a + Pi.single j t, Fin.elim0) ∈ A.carrier,
          v e * v t <
            v ((H ⟨(a + Pi.single j t, Fin.elim0), hx⟩).val.1 i -
              (H p).val.1 i - D i j * t) := by
    constructor
    · rintro ⟨yr, hG, herr⟩
      let w := Sum.elim (Sum.elim (Sum.elim (Sum.elim z₀ ![e.val]) ![r.val]) ![t.val]) yr
      rw [hshift] at hG
      obtain ⟨_, hyr_dom, hrel⟩ := hG
      let yc := (rawMixedSpace (M := M) k 0).decode ⟨Sum.elim yr Fin.elim0, hyr_dom⟩
      have hyc_val : mixedValues yc = Sum.elim yr Fin.elim0 :=
        mixedValues_decode ⟨Sum.elim yr Fin.elim0, hyr_dom⟩
      have hyr_eq : yr = vfValues yc.1 :=
        funext fun l => (congrFun hyc_val (Sum.inl l)).symm
      have hyc2 : yc = (yc.1, Fin.elim0) := Prod.ext rfl (Subsingleton.elim _ _)
      have hG' : H.graph (a + Pi.single j t, Fin.elim0) (yc.1, Fin.elim0) := by
        rw [← hyc2]
        refine (mem_rawGraph0_iff H _ _).mp ?_
        rw [hyc_val]
        exact ⟨mixedValues_mem_domain _, hyr_dom, hrel⟩
      obtain ⟨q, hq, hHq⟩ := hG'
      have hx : (a + Pi.single j t, Fin.elim0) ∈ A.carrier := hq ▸ q.property
      have hqe : q = ⟨(a + Pi.single j t, Fin.elim0), hx⟩ := Subtype.ext hq
      have hy1 : yc.1 = (H ⟨(a + Pi.single j t, Fin.elim0), hx⟩).val.1 := by
        rw [← hqe]
        exact (congrArg Prod.fst hHq).symm
      let yv : Fin k → VF := (H ⟨(a + Pi.single j t, Fin.elim0), hx⟩).val.1
      have hyr_yv : yr = vfValues yv := hyr_eq.trans (congrArg vfValues hy1)
      let cpair : Pair0 k → VF :=
        Sum.elim (Sum.elim a Fin.elim0) (Sum.elim (H p).val.1 Fin.elim0)
      let c0 : MatCode k → VF := Sum.elim cpair (fun ij => D ij.1 ij.2)
      let c1 : TolCode k → VF := Sum.elim c0 ![e]
      let c2 : RadCode k → VF := Sum.elim c1 ![r]
      let c3 : IncCode k → VF := Sum.elim c2 ![t]
      let typed : OutCode k → VF := Sum.elim c3 yv
      have hw : w = fun idx => (typed idx).val := by
        change Sum.elim (Sum.elim (Sum.elim (Sum.elim z₀ ![e.val]) ![r.val]) ![t.val]) yr = _
        rw [hyr_yv]
        funext idx
        rcases idx with ((((((idx | idx) | (idx | idx)) | idx) | idx) | idx) | idx) | idx <;>
          first | rfl | exact idx.elim0 | (fin_cases idx; rfl)
      have hsc : (scaledTerm (k := k)).realize w = (e * t).val := by
        dsimp only [scaledTerm]
        rw [hw, RingSyntax.realizes, FirstOrder.Ring.realize_termOfFreeCommRing]
        simp only [map_mul, FreeCommRing.lift_of]
        rfl
      have her : (errorTerm i j).realize w = (yv i - (H p).val.1 i - D i j * t).val := by
        dsimp only [errorTerm]
        rw [hw, RingSyntax.realizes, FirstOrder.Ring.realize_termOfFreeCommRing]
        simp only [map_sub, map_mul, FreeCommRing.lift_of]
        rfl
      rw [termValueLe_iff_vfValue _ _ hsc her, not_le, map_mul] at herr
      exact ⟨hx, herr⟩
    · rintro ⟨hx, hlt⟩
      let yv : Fin k → VF := (H ⟨(a + Pi.single j t, Fin.elim0), hx⟩).val.1
      let w := Sum.elim (Sum.elim (Sum.elim (Sum.elim z₀ ![e.val]) ![r.val]) ![t.val]) (vfValues yv)
      refine ⟨vfValues yv, ?_, ?_⟩
      · change shiftedPair j w ∈ G
        rw [hshift]
        have hmy : Sum.elim (vfValues yv) Fin.elim0 =
            mixedValues (H ⟨(a + Pi.single j t, Fin.elim0), hx⟩).val := by
          funext idx
          rcases idx with idx | idx
          · rfl
          · exact idx.elim0
        rw [hmy]
        exact (mem_rawGraph0_iff H _ _).mpr ⟨⟨(a + Pi.single j t, Fin.elim0), hx⟩, rfl, rfl⟩
      · let cpair : Pair0 k → VF :=
          Sum.elim (Sum.elim a Fin.elim0) (Sum.elim (H p).val.1 Fin.elim0)
        let c0 : MatCode k → VF := Sum.elim cpair (fun ij => D ij.1 ij.2)
        let c1 : TolCode k → VF := Sum.elim c0 ![e]
        let c2 : RadCode k → VF := Sum.elim c1 ![r]
        let c3 : IncCode k → VF := Sum.elim c2 ![t]
        let typed : OutCode k → VF := Sum.elim c3 yv
        have hw : w = fun idx => (typed idx).val := by
          funext idx
          rcases idx with ((((((idx | idx) | (idx | idx)) | idx) | idx) | idx) | idx) | idx <;>
            first | rfl | exact idx.elim0 | (fin_cases idx; rfl)
        have hsc : (scaledTerm (k := k)).realize w = (e * t).val := by
          dsimp only [scaledTerm]
          rw [hw, RingSyntax.realizes, FirstOrder.Ring.realize_termOfFreeCommRing]
          simp only [map_mul, FreeCommRing.lift_of]
          rfl
        have her : (errorTerm i j).realize w = (yv i - (H p).val.1 i - D i j * t).val := by
          dsimp only [errorTerm]
          rw [hw, RingSyntax.realizes, FirstOrder.Ring.realize_termOfFreeCommRing]
          simp only [map_sub, map_mul, FreeCommRing.lift_of]
          rfl
        rw [termValueLe_iff_vfValue _ _ hsc her, not_le, map_mul]
        exact hlt
  constructor
  · intro h ε
    obtain ⟨e, he, hve⟩ := gamma_has_vf_representative ε
    obtain ⟨rv, hrv_rad, hrv_all⟩ := h ![e.val] ⟨e.property, fun h0 => he (Subtype.ext h0)⟩
    let r : VF := ⟨rv 0, hrv_rad.1⟩
    have hr0 : r ≠ 0 := fun h0 => hrv_rad.2 (congrArg Subtype.val h0)
    have hrv_eq : rv = ![r.val] := funext fun u => by fin_cases u; rfl
    rw [hrv_eq] at hrv_all
    let δ : Values.Gamma (M := M) := Values.gammaOf (CanonicalRV.encodedRv r)
      (fun h0 => hr0 ((CanonicalRV.encodedRv_zero_iff r).mp h0))
    refine ⟨δ, fun t ht hclose => ?_⟩
    have hnear : ¬ termValueLe (.var (.inl (.inr 0))) (.var (.inr 0))
        (Sum.elim (Sum.elim (Sum.elim z₀ ![e.val]) ![r.val]) ![t.val]) := by
      rw [termValueLe_iff_vfValue _ _ (show _ = r.val from rfl) (show _ = t.val from rfl), not_le]
      exact hclose
    obtain ⟨hx, hlt⟩ := (hout e r t).mp
      (hrv_all ![t.val] ⟨⟨t.property, fun h0 => ht (Subtype.ext h0)⟩, hnear⟩)
    exact ⟨hx, hve ▸ hlt⟩
  · intro h ev hev
    let e : VF := ⟨ev 0, hev.1⟩
    have he0 : e ≠ 0 := fun h0 => hev.2 (congrArg Subtype.val h0)
    have hev_eq : ev = ![e.val] := funext fun u => by fin_cases u; rfl
    rw [hev_eq]
    let ε : Values.Gamma (M := M) := Values.gammaOf (CanonicalRV.encodedRv e)
      (fun h0 => he0 ((CanonicalRV.encodedRv_zero_iff e).mp h0))
    obtain ⟨δ, hδ⟩ := h ε
    obtain ⟨r, hr, hvr⟩ := gamma_has_vf_representative δ
    refine ⟨![r.val], ⟨r.property, fun h0 => hr (Subtype.ext h0)⟩, fun tv htv => ?_⟩
    let t : VF := ⟨tv 0, htv.1.1⟩
    have ht0 : t ≠ 0 := fun h0 => htv.1.2 (congrArg Subtype.val h0)
    have htv_eq : tv = ![t.val] := funext fun u => by fin_cases u; rfl
    rw [htv_eq] at htv ⊢
    have hclose : δ.val < v t := by
      have hn := htv.2
      rw [termValueLe_iff_vfValue _ _ (show _ = r.val from rfl) (show _ = t.val from rfl),
        not_le] at hn
      rwa [hvr] at hn
    exact (hout e r t).mpr (hδ t ht0 hclose)

omit [M ⊨ Axioms.ACVF] in
private theorem matrixCode_vf_definable {k : ℕ} (S : Set M) :
    S.Definable LRV {z : Entry k → M | ∀ ij, iVF (z ij)} := by
  simp only [Set.ofPred_forall]
  exact Set.definable_iInter_of_finite (fun ij =>
    ((definableAt_sort S .vf).raw_definable).preimage_comp (fun _ : Fin 1 => ij))

private noncomputable def detTerm (k : ℕ) : LRV.Term (Entry k) :=
  let P : Matrix (Fin k) (Fin k) (FreeCommRing (Entry k)) := fun i j => FreeCommRing.of (i, j)
  RingSyntax.ofRingTerm (FirstOrder.Ring.termOfFreeCommRing P.det)

private theorem detTerm_realize {k : ℕ} (D : Matrix (Fin k) (Fin k) VF) :
    (detTerm k).realize (fun ij => (D ij.1 ij.2).val) = D.det.val := by
  dsimp only [detTerm]
  rw [RingSyntax.realizes, FirstOrder.Ring.realize_termOfFreeCommRing, RingHom.map_det]
  congr 1
  congr 1
  ext i j
  exact FreeCommRing.lift_of _ _

private noncomputable def totalVFFun {k : ℕ}
    {A B : GammaGroundDefSet hc ground (rawMixedSpace (M := M) k 0)}
    (H : GammaGroundMap A B) (x : Fin k → VF) : Fin k → VF :=
  if hx : (x, Fin.elim0) ∈ A.carrier then (H ⟨(x, Fin.elim0), hx⟩).val.1 else (0 : Fin k → VF)

private theorem hasMixedVFJacobianAt_iff_interior_and_tests {k : ℕ} (hk : 0 < k)
    {A B : GammaGroundDefSet hc ground (rawMixedSpace (M := M) k 0)}
    (H : GammaGroundMap A B) (p : A) (J : VF) :
    HasMixedVFJacobianAt H p J ↔
      p.val ∈ (gammaGroundFibreInterior hk A).carrier ∧
      ∃ D : Matrix (Fin k) (Fin k) VF,
        D.det = J ∧
        ∀ i j : Fin k,
          matCode p.val (H p).val D ∈
            partialEntryTest ((rawMixedSpace k 0).relation (rawMixedSpace k 0) H.graph) i j := by
  let a : Fin k → VF := p.val.1
  have hp2 : p.val.2 = Fin.elim0 := Subsingleton.elim _ _
  constructor
  · rintro ⟨F, hChart, D, hD, rfl⟩
    have hc : F a = (H p).val.1 := hChart.center
    obtain ⟨ρ, hρ⟩ := hChart
    refine ⟨(mem_gammaGroundFibreInterior hk A p.val).mpr
      ⟨p.property, ρ, fun x hx => (hρ x hx).choose⟩, D, rfl, fun i j => ?_⟩
    apply (partialEntryTest_iff H p D i j).mpr
    intro ε
    obtain ⟨δ, hδ⟩ := hD i j ε
    refine ⟨max δ ρ, fun t ht hnear => ?_⟩
    have hρt : ρ.val < v t :=
      (show ρ.val ≤ (max δ ρ).val from le_max_right _ _).trans_lt hnear
    have hδt : δ.val < v t :=
      (show δ.val ≤ (max δ ρ).val from le_max_left _ _).trans_lt hnear
    let x' : Fin k → VF := a + (Pi.single j t : Fin k → VF)
    have hball : x' ∈ vfBall a ρ := by
      intro l
      change ρ.val < v (a l + (Pi.single j t : Fin k → VF) l - a l)
      rw [add_sub_cancel_left]
      by_cases hlj : l = j
      · subst hlj
        simpa only [Pi.single_eq_same] using hρt
      · rw [Pi.single_eq_of_ne hlj]
        exact gamma_lt_value_zero _
    obtain ⟨hxA, hHx⟩ := hρ x' hball
    have hx0 : (x', Fin.elim0) ∈ A.carrier :=
      Eq.mp (congrArg (fun u => ((x', u) : (rawMixedSpace (M := M) k 0).Carrier) ∈ A.carrier) hp2) hxA
    refine ⟨hx0, ?_⟩
    have hq : (⟨(x', Fin.elim0), hx0⟩ : A) = ⟨(x', p.val.2), hxA⟩ := by
      apply Subtype.ext
      exact Prod.ext rfl hp2.symm
    have hFx : (H ⟨(x', Fin.elim0), hx0⟩).val.1 = F x' := by
      rw [hq]
      exact congrArg Prod.fst hHx
    rw [hFx, ← hc]
    exact hδ t ht hδt
  · rintro ⟨hint, D, rfl, htests⟩
    obtain ⟨_, ρ, hρ⟩ := (mem_gammaGroundFibreInterior hk A p.val).mp hint
    let F := totalVFFun H
    have hChart : IsVFChartAt H p F := by
      refine ⟨ρ, fun x hx => ?_⟩
      have hxA : (x, p.val.2) ∈ A.carrier := hρ x hx
      have hx0 : (x, Fin.elim0) ∈ A.carrier :=
        Eq.mp (congrArg (fun u => ((x, u) : (rawMixedSpace (M := M) k 0).Carrier) ∈ A.carrier) hp2) hxA
      refine ⟨hxA, Prod.ext ?_ (Subsingleton.elim _ _)⟩
      change (H ⟨(x, p.val.2), hxA⟩).val.1 =
        if h : (x, Fin.elim0) ∈ A.carrier then (H ⟨(x, Fin.elim0), h⟩).val.1 else (0 : Fin k → VF)
      rw [dite_eq_left hx0]
      exact congrArg (fun q : A => (H q).val.1) (Subtype.ext (Prod.ext rfl hp2))
    have hc : F a = (H p).val.1 := hChart.center
    refine ⟨F, hChart, D, fun i j ε => ?_, rfl⟩
    obtain ⟨δ, hδ⟩ := (partialEntryTest_iff H p D i j).mp (htests i j) ε
    refine ⟨δ, fun t ht hnear => ?_⟩
    obtain ⟨hx0, hlt⟩ := hδ t ht hnear
    let x' : Fin k → VF := a + (Pi.single j t : Fin k → VF)
    have hFx : F x' = (H ⟨(x', Fin.elim0), hx0⟩).val.1 := dite_eq_left hx0
    rw [hFx, hc]
    exact hlt

private def partialJacobianRelation {k : ℕ}
    {A B : GammaGroundDefSet hc ground (rawMixedSpace (M := M) k 0)}
    (H : GammaGroundMap A B) :
    Set ((rawMixedSpace (M := M) k 0).prod (rawVFSpace (M := M) 1)).Carrier :=
  {z | ∃ p : A, p.val = z.1 ∧ HasMixedVFJacobianAt H p (z.2 0)}

private theorem partialJacobianRelation_definable {k : ℕ} (hk : 0 < k)
    {A B : GammaGroundDefSet hc ground (rawMixedSpace (M := M) k 0)}
    (H : GammaGroundMap A B) :
    GammaGroundDefinable hc ground
      ((rawMixedSpace (M := M) k 0).prod (rawVFSpace (M := M) 1))
      (partialJacobianRelation H) := by
  let G := (rawMixedSpace k 0).relation (rawMixedSpace k 0) H.graph
  have hG : GammaGroundRawDefinable hc ground G := H.raw_graph_definable
  let intCodes := (rawMixedSpace k 0).preimage (gammaGroundFibreInterior hk A).carrier
  have hint : GammaGroundRawDefinable hc ground intCodes :=
    (gammaGroundFibreInterior hk A).definable.on_real_codes
  let E₀ : Set (MatCode k → M) :=
    {z | z ∘ Sum.inl ∈ G ∧ z ∘ (Sum.inl ∘ Sum.inl) ∈ intCodes ∧
      (∀ ij, iVF (z (.inr ij))) ∧ z ∈ ⋂ ij : Entry k, partialEntryTest G ij.1 ij.2}
  have hE₀ : GammaGroundRawDefinable hc ground E₀ :=
    (hG.preimage_comp Sum.inl).inter
      ((hint.preimage_comp (Sum.inl ∘ Sum.inl)).inter
        ((GammaGroundRawDefinable.of_real
            ((matrixCode_vf_definable (k := k) ground.real).preimage_comp Sum.inr)).inter
          (GammaGroundRawDefinable.iInter fun ij : Entry k =>
            partialEntryTest_definable hG ij.1 ij.2)))
  let η : Entry k → MatCode k ⊕ Fin 1 := Sum.inl ∘ Sum.inr
  let E : Set ((MatCode k ⊕ Fin 1) → M) :=
    {z | z ∘ Sum.inl ∈ E₀ ∧ iVF (z (.inr 0)) ∧ (detTerm k).realize (z ∘ η) = z (.inr 0)}
  have hdetFun : ground.real.DefinableFun LRV
      (fun z : (MatCode k ⊕ Fin 1) → M => (detTerm k).realize (z ∘ η)) := by
    let g (z : (MatCode k ⊕ Fin 1) → M) := z ∘ η
    have hg : ground.real.DefinableMap LRV g := fun _ => Set.DefinableFun.proj LRV
    exact @Set.DefinableFun.comp M LRV _ (Entry k) (MatCode k ⊕ Fin 1) ground.real _
      inferInstance g hg ((detTerm k).definableFun_realize.mono (Set.empty_subset ground.real))
  have hvfOut : ground.real.Definable LRV {z : (MatCode k ⊕ Fin 1) → M | iVF (z (.inr 0))} :=
    ((definableAt_sort ground.real .vf).raw_definable).preimage_comp
      (fun _ : Fin 1 => (.inr 0 : MatCode k ⊕ Fin 1))
  have hE : GammaGroundRawDefinable hc ground E :=
    (hE₀.preimage_comp Sum.inl).inter
      ((GammaGroundRawDefinable.of_real hvfOut).inter
        (GammaGroundRawDefinable.of_real (hdetFun.ofPred_eq (Set.DefinableFun.proj LRV))))
  let π : (Fin k ⊕ Fin 0) ⊕ Fin 1 → MatCode k ⊕ Fin 1 :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr
  apply GammaGroundDefinable.of_real_codes
  apply (hE.image_comp π).congr
  intro z
  constructor
  · rintro ⟨w, ⟨⟨hg, hintw, hVF, hall⟩, hJvf, hdet⟩, rfl⟩
    obtain ⟨hx, hy, p, hp, hpy⟩ := hg
    let D : Matrix (Fin k) (Fin k) VF := fun i j => ⟨w (η (i, j)), hVF (i, j)⟩
    have hp_code : mixedValues p.val = w ∘ (Sum.inl ∘ Sum.inl ∘ Sum.inl) :=
      (congrArg mixedValues hp).trans (mixedValues_decode ⟨_, hx⟩)
    have hy_code : mixedValues (H p).val = w ∘ (Sum.inl ∘ Sum.inl ∘ Sum.inr) :=
      (congrArg mixedValues hpy).trans (mixedValues_decode ⟨_, hy⟩)
    have hmat : matCode p.val (H p).val D = w ∘ Sum.inl := by
      funext idx
      rcases idx with ((idx | idx) | idx)
      · exact congrFun hp_code idx
      · exact congrFun hy_code idx
      · rfl
    have hj_dom : w ∘ Sum.inr ∈ (rawVFSpace (M := M) 1).domain := by
      refine ⟨fun _ => ⟨w (.inr 0), hJvf⟩, ?_⟩
      funext idx
      fin_cases idx
      rfl
    have hp_int : p.val ∈ (gammaGroundFibreInterior hk A).carrier := by
      obtain ⟨_, hint_dec⟩ := hintw
      exact hp.symm ▸ hint_dec
    have hJ : HasMixedVFJacobianAt H p (D.det) :=
      (hasMixedVFJacobianAt_iff_interior_and_tests hk H p D.det).mpr
        ⟨hp_int, D, rfl, fun i j => hmat.symm ▸ (Set.mem_iInter.mp hall (i, j))⟩
    refine ⟨⟨hx, hj_dom⟩, p, hp, ?_⟩
    change HasMixedVFJacobianAt H p ((rawVFSpace (M := M) 1).decode ⟨w ∘ Sum.inr, hj_dom⟩ 0)
    have hdet_eq : (rawVFSpace (M := M) 1).decode ⟨w ∘ Sum.inr, hj_dom⟩ 0 = D.det := by
      apply Subtype.ext
      exact (congrFun (vfValues_decode ⟨w ∘ Sum.inr, hj_dom⟩) 0).trans
        (hdet.symm.trans (detTerm_realize D))
    rwa [hdet_eq]
  · rintro ⟨⟨hx, hj_dom⟩, p, hp, hJ⟩
    let J : VF := (rawVFSpace (M := M) 1).decode ⟨z ∘ Sum.inr, hj_dom⟩ 0
    obtain ⟨hp_int, D, hDdet, htests⟩ :=
      (hasMixedVFJacobianAt_iff_interior_and_tests hk H p J).mp hJ
    let w : MatCode k ⊕ Fin 1 → M := Sum.elim (matCode p.val (H p).val D) (z ∘ Sum.inr)
    have hdet_val : (detTerm k).realize (w ∘ η) = w (.inr 0) := by
      change (detTerm k).realize (fun ij => (D ij.1 ij.2).val) = z (.inr 0)
      rw [detTerm_realize, hDdet]
      exact congrFun (vfValues_decode ⟨z ∘ Sum.inr, hj_dom⟩) 0
    have hJvf : iVF (w (.inr 0)) := by
      change iVF (z (.inr 0))
      have hval : J.val = z (.inr 0) := congrFun (vfValues_decode ⟨z ∘ Sum.inr, hj_dom⟩) 0
      exact hval ▸ J.property
    have hp_code : mixedValues p.val = z ∘ Sum.inl :=
      (congrArg mixedValues hp).trans (mixedValues_decode ⟨z ∘ Sum.inl, hx⟩)
    refine ⟨w, ⟨⟨?_, ?_, fun ij => (D ij.1 ij.2).property, Set.mem_iInter.mpr fun ij => htests ij.1 ij.2⟩,
      hJvf, hdet_val⟩, ?_⟩
    · exact (mem_rawGraph0_iff H _ _).mpr ⟨p, rfl, rfl⟩
    · refine ⟨mixedValues_mem_domain p.val, ?_⟩
      change (rawMixedSpace (M := M) k 0).decode
          ⟨mixedValues p.val, mixedValues_mem_domain p.val⟩ ∈
        (gammaGroundFibreInterior hk A).carrier
      rw [decode_mixedValues]
      exact hp_int
    · funext idx
      rcases idx with idx | idx
      · exact congrFun hp_code idx
      · rfl

end PartialJacobianFormula

/-! ## Total partial-Jacobian map and density volume form -/

section PartialJacobianForm

open Classical

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {hc : CanonicalStructure.IsCanonical (M := M)} {ground : GammaParameters.Base (M := M)}
variable {k : ℕ}
variable {A B : GammaGroundDefSet hc ground (rawMixedSpace (M := M) k 0)}

private noncomputable def partialJacobianScalar (H : GammaGroundMap A B) (p : A) :
    DiamondIntegral.Section2.VF M :=
  if h : ∃ j : DiamondIntegral.Section2.VF M, HasMixedVFJacobianAt H p j then h.choose else 0

private theorem partialJacobianScalar_of_has (H : GammaGroundMap A B) (p : A)
    {j : DiamondIntegral.Section2.VF M} (hj : HasMixedVFJacobianAt H p j) :
    partialJacobianScalar H p = j := by
  have hex : ∃ j', HasMixedVFJacobianAt H p j' := ⟨j, hj⟩
  rw [partialJacobianScalar, dite_eq_left hex]
  exact hex.choose_spec.unique hj

private theorem partialJacobianScalar_of_not (H : GammaGroundMap A B) (p : A)
    (hn : ¬ ∃ j : DiamondIntegral.Section2.VF M, HasMixedVFJacobianAt H p j) :
    partialJacobianScalar H p = 0 := by
  rw [partialJacobianScalar, dite_eq_right hn]

private noncomputable def partialJacobianGraph (hk : 0 < k) (H : GammaGroundMap A B) :
    GammaGroundDefSet hc ground ((rawMixedSpace (M := M) k 0).prod (rawVFSpace (M := M) 1)) :=
  ⟨partialJacobianRelation H, partialJacobianRelation_definable hk H⟩

private noncomputable def partialJacobianDomain (hk : 0 < k) (H : GammaGroundMap A B) :
    GammaGroundDefSet hc ground (rawMixedSpace (M := M) k 0) :=
  (GammaGroundMap.ofGlobal (partialJacobianGraph hk H) A
    (universalProductFst _ _ ground.real) (fun z => by
      obtain ⟨p, hp, _⟩ := z.property
      change z.val.1 ∈ A.carrier
      exact hp ▸ p.property)).image

private theorem mem_partialJacobianDomain (hk : 0 < k) (H : GammaGroundMap A B)
    (x : (rawMixedSpace (M := M) k 0).Carrier) :
    x ∈ (partialJacobianDomain hk H).carrier ↔
      ∃ p : A, p.val = x ∧ ∃ j : DiamondIntegral.Section2.VF M, HasMixedVFJacobianAt H p j := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨p, hp, hJ⟩ := z.property
    exact ⟨p, hp.trans hz, z.val.2 0, hJ⟩
  · rintro ⟨p, hp, j, hJ⟩
    exact ⟨⟨(p.val, fun _ => j), p, rfl, hJ⟩, hp⟩

private noncomputable def partialJacobianScalarMap :
    {k : ℕ} → {A B : GammaGroundDefSet hc ground (rawMixedSpace (M := M) k 0)} →
      (H : GammaGroundMap A B) →
      GammaGroundMap A (GammaGroundDefSet.univ hc ground (rawVFSpace (M := M) 1))
  | 0, A, _, H =>
    { toFun := fun p => ⟨fun _ => partialJacobianScalar H p, Set.mem_univ _⟩
      graph_definable := by
        let P := rawMixedSpace (M := M) 0 0
        let Q := rawVFSpace (M := M) 1
        let oneMap : GammaGroundMap A (GammaGroundDefSet.univ hc ground Q) :=
          GammaGroundMap.ofGlobal A _
            (Map.ofCodes (DefSet.univ P ground.real)
              (fun _ _ => (1 : DiamondIntegral.Section2.VF M))
              (fun _ _ => iVFOne)
              (fun _ => (SpecialTransformations.DefinableConstants.constant
                (SpecialTransformations.DefinableConstants.function_symbol
                  (L := LRV) Fn.vfOne Fin.elim0 (fun i => i.elim0))).mono (Set.empty_subset _))
              (fun _ => ⟨fun _ => 1, rfl⟩)
              (fun _ => vfValues_injective (vfValues_decode _)))
            (fun _ => Set.mem_univ _)
        apply oneMap.graph_definable.congr
        intro z
        refine exists_congr fun p => and_congr_right fun _ => ?_
        have h1 : partialJacobianScalar H p = 1 :=
          partialJacobianScalar_of_has H p (hasMixedVFJacobianAt_zero_arity H p)
        rw [h1]
        rfl }
  | k + 1, A, _, H =>
    { toFun := fun p => ⟨fun _ => partialJacobianScalar H p, Set.mem_univ _⟩
      graph_definable := by
        let hk : 0 < k + 1 := Nat.succ_pos k
        let P := rawMixedSpace (M := M) (k + 1) 0
        let Q := rawVFSpace (M := M) 1
        let zeroMap : GammaGroundMap A (GammaGroundDefSet.univ hc ground Q) :=
          GammaGroundMap.ofGlobal A _
            (Map.ofCodes (DefSet.univ P ground.real)
              (fun _ _ => (0 : DiamondIntegral.Section2.VF M))
              (fun _ _ => iVFZero)
              (fun _ => (SpecialTransformations.DefinableConstants.constant
                (SpecialTransformations.DefinableConstants.function_symbol
                  (L := LRV) Fn.vfZero Fin.elim0 (fun i => i.elim0))).mono (Set.empty_subset _))
              (fun _ => ⟨fun _ => 0, rfl⟩)
              (fun _ => vfValues_injective (vfValues_decode _)))
            (fun _ => Set.mem_univ _)
        have hDom := (partialJacobianDomain hk H).definable.preimage
          (universalProductFst P Q ground.real)
        apply ((partialJacobianRelation_definable hk H).union
          (zeroMap.graph_definable.inter hDom.compl)).congr
        intro z
        constructor
        · rintro (⟨p, hp, hJ⟩ | ⟨⟨p, hp, hz⟩, hnot⟩)
          · refine ⟨p, hp, ?_⟩
            funext idx
            fin_cases idx
            exact partialJacobianScalar_of_has H p hJ
          · refine ⟨p, hp, ?_⟩
            have hn : ¬ ∃ j, HasMixedVFJacobianAt H p j := by
              rintro ⟨j, hJ⟩
              exact hnot ((mem_partialJacobianDomain hk H z.1).mpr ⟨p, hp, j, hJ⟩)
            change (fun _ => partialJacobianScalar H p) = z.2
            rw [partialJacobianScalar_of_not H p hn]
            exact hz
        · rintro ⟨p, hp, hz⟩
          by_cases hex : ∃ j, HasMixedVFJacobianAt H p j
          · obtain ⟨j, hJ⟩ := hex
            left
            refine ⟨p, hp, ?_⟩
            have hval : z.2 0 = j :=
              (congrFun hz 0).symm.trans (partialJacobianScalar_of_has H p hJ)
            rwa [hval]
          · right
            refine ⟨⟨p, hp, ?_⟩, ?_⟩
            · change (fun _ => (0 : DiamondIntegral.Section2.VF M)) = z.2
              rwa [← partialJacobianScalar_of_not H p hex]
            · intro hm
              obtain ⟨q, hq, j, hJ⟩ := (mem_partialJacobianDomain hk H z.1).mp hm
              have hqp : q = p := Subtype.ext (hq.trans hp.symm)
              exact hex ⟨j, hqp ▸ hJ⟩ }

private theorem partialJacobianScalarMap_apply (H : GammaGroundMap A B) (p : A) :
    (partialJacobianScalarMap H p).val 0 = partialJacobianScalar H p := by
  cases k <;> rfl

private noncomputable def partialJacobianRVMap (H : GammaGroundMap A B) :
    GammaGroundMap A (GammaGroundDefSet.univ hc ground (rawRVSpace (M := M) 1)) :=
  (GammaGroundMap.ofGlobal _ _
    ((nonzeroRVScalarMap ground.real).comp (scalarEncodedRVMap ground.real))
    (fun _ => Set.mem_univ _)).comp (partialJacobianScalarMap H)

private noncomputable def partialJacobianTopForm (H : GammaGroundMap A B) :
    GammaGroundTopForm hc ground A :=
  (GammaGroundMap.ofGlobal _ _ (rvGammaTopMap ground.real) (fun _ => Set.mem_univ _)).comp
    (partialJacobianRVMap H)

private theorem partialJacobianTopForm_finite (H : GammaGroundMap A B) (p : A) :
    (partialJacobianTopForm H p).val ≠ Values.infinity (M := M) := by
  intro hz
  apply nonzero_rv_scalar_map_nonzero ground.real
    ((scalarEncodedRVMap ground.real) ⟨(partialJacobianScalarMap H p).val, Set.mem_univ _⟩)
  exact Subtype.ext (((Values.vrv_eq_infinity_iff _).mp hz).trans RVOperations.zero_val.symm)

private noncomputable def partialJacobianDensityForm (H : GammaGroundMap A B) :
    GammaGroundVolumeForm hc ground A :=
  (partialJacobianTopForm H).finite (partialJacobianTopForm_finite H)

private theorem partialJacobianDensityForm_value (H : GammaGroundMap A B) (p : A) :
    gammaGroundFormValue (partialJacobianDensityForm H) p =
      if h : ∃ j : DiamondIntegral.Section2.VF M, j ≠ 0 ∧ HasMixedVFJacobianAt H p j
      then DiamondIntegral.Section2.finiteValue h.choose h.choose_spec.1
      else 1 := by
  apply Subtype.ext
  change Values.vrv ((partialJacobianRVMap H p).val 0) = _
  by_cases h : ∃ j : DiamondIntegral.Section2.VF M, j ≠ 0 ∧ HasMixedVFJacobianAt H p j
  · rw [dite_eq_left h]
    have hj : partialJacobianScalar H p = h.choose :=
      partialJacobianScalar_of_has H p h.choose_spec.2
    have hNZ : ((scalarEncodedRVMap ground.real)
        ⟨(partialJacobianScalarMap H p).val, Set.mem_univ _⟩).val 0 ≠ 0 := by
      rw [scalar_encoded_rv_map_value, partialJacobianScalarMap_apply, hj]
      exact (RVOperations.rv_ne_zero _).mpr h.choose_spec.1
    change Values.vrv ((nonzeroRVScalarMap ground.real
      ((scalarEncodedRVMap ground.real)
        ⟨(partialJacobianScalarMap H p).val, Set.mem_univ _⟩)).val 0) = _
    rw [nonzero_rv_scalar_map_of_nonzero ground.real _ hNZ,
      scalar_encoded_rv_map_value, partialJacobianScalarMap_apply, hj]
    rfl
  · rw [dite_eq_right h]
    have hz : partialJacobianScalar H p = 0 := by
      by_cases hex : ∃ j : DiamondIntegral.Section2.VF M, HasMixedVFJacobianAt H p j
      · obtain ⟨j, hJ⟩ := hex
        have hj0 : j = 0 := by
          by_contra hne
          exact h ⟨j, hne, hJ⟩
        exact (partialJacobianScalar_of_has H p hJ).trans hj0
      · exact partialJacobianScalar_of_not H p hex
    have hZero : (((scalarEncodedRVMap ground.real)
        ⟨(partialJacobianScalarMap H p).val, Set.mem_univ _⟩).val 0).val = iRVZero := by
      rw [scalar_encoded_rv_map_value, partialJacobianScalarMap_apply, hz]
      exact (CanonicalRV.encodedRv_zero_iff (0 : DiamondIntegral.Section2.VF M)).mpr rfl
    change Values.vrv (if (((scalarEncodedRVMap ground.real)
      ⟨(partialJacobianScalarMap H p).val, Set.mem_univ _⟩).val 0).val = iRVZero
      then (1 : CanonicalRV.RVSort M) else _) = (1 : Values.Gamma (M := M)).val
    rw [ite_eq_left hZero, RVOperations.vrv_one, Values.gamma_val_one]

end PartialJacobianForm

/-! ## Nonzero Jacobian off a lower-dimensional set and the morphism in `μVF[k]` -/

section Assembly

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]

private theorem exists_good_open_locus
    (C : GammaGroundContext M) (hc : CanonicalStructure.IsCanonical (M := M))
    (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    {k : ℕ} (hk : 0 < k) (A B : GammaGroundDefSet hc C.base (rawMixedSpace (M := M) k 0))
    (H : GammaGroundMap A B) (hH : Function.Bijective H) :
    ∃ U : GammaGroundDefSet hc C.base (rawMixedSpace (M := M) k 0),
      U.carrier ⊆ A.carrier ∧
      DiamondIntegral.Section2.vfDimension (A.sdiff U).carrier < (k : WithBot ℕ) ∧
      (∀ p : U, ∃ δ : Values.Gamma (M := M),
        ∀ x ∈ vfBall p.val.1 δ, (x, p.val.2) ∈ U.carrier) ∧
      ∀ p : A, p.val ∈ U.carrier →
        ∃ j : DiamondIntegral.Section2.VF M, j ≠ 0 ∧ HasMixedVFJacobianAt H p j := by
  let bij : GammaGroundBijection A B := ⟨H, hH⟩
  let D₁ := gammaGroundDifferentiabilityLocus hk H
  let D₂ := gammaGroundDifferentiabilityLocus hk bij.symm.map
  let U₀ := D₁.inter (H.preimage D₂)
  let U := gammaGroundFibreInterior hk U₀
  have hU₀ : U₀.carrier ⊆ A.carrier := fun x hx => H.preimage_subset D₂ hx.2
  have hU : U.carrier ⊆ A.carrier := (gammaGroundFibreInterior_subset hk U₀).trans hU₀
  have hsmall₀ : DiamondIntegral.Section2.vfDimension (A.sdiff U₀).carrier < (k : WithBot ℕ) := by
    apply gammaGround_small_complement_of_generic A U₀
      C.uncountable.le C.saturated C.small_real hv hk
    intro a
    obtain ⟨L, hL⟩ := gammaGround_differentiable_of_independent
      C.uncountable.le C.saturated C.small_real hv H a.val a.property
    have ha₂ : AlgebraicIndependent (vfParameterField C.base.real) (H a.val).val.1 :=
      gammaGround_independent_map H (GammaGroundMap.finiteFibres_of_injective hH.injective)
        C.uncountable.le C.small_real a.val a.property
    obtain ⟨D, hD⟩ := gammaGround_differentiable_of_independent
      C.uncountable.le C.saturated C.small_real hv bij.symm.map (H a.val) ha₂
    exact ⟨(mem_gammaGroundDifferentiabilityLocus hk H a.val.val).mpr ⟨a.val, rfl, L, hL⟩,
      ⟨a.val, rfl, (mem_gammaGroundDifferentiabilityLocus hk bij.symm.map (H a.val).val).mpr
        ⟨H a.val, rfl, D, hD⟩⟩⟩
  have hsmall : DiamondIntegral.Section2.vfDimension (A.sdiff U).carrier < (k : WithBot ℕ) :=
    gammaGroundFibreInterior_preserves_cofull A U₀
      C.uncountable.le C.saturated C.small_real hv hk hsmall₀
  refine ⟨U, hU, hsmall, gammaGroundFibreInterior_open_fibres hk U₀, fun p hp => ?_⟩
  have hp₀ : p.val ∈ U₀.carrier := gammaGroundFibreInterior_subset hk U₀ hp
  obtain ⟨q₁, hq₁, L, hL⟩ := (mem_gammaGroundDifferentiabilityLocus hk H p.val).mp hp₀.1
  have hqp₁ : q₁ = p := Subtype.ext hq₁
  rw [hqp₁] at hL
  obtain ⟨q₂, hq₂, hD₂⟩ := hp₀.2
  have hqp₂ : q₂ = p := Subtype.ext hq₂
  rw [hqp₂] at hD₂
  obtain ⟨q₃, hq₃, D, hD⟩ := (mem_gammaGroundDifferentiabilityLocus hk bij.symm.map (H p).val).mp hD₂
  have hq₃e : q₃ = H p := Subtype.ext hq₃
  rw [hq₃e] at hD
  have hprod : (LinearMap.toMatrix' D).det * (LinearMap.toMatrix' L).det = 1 :=
    mixedVFJacobian_inverse_product H bij.symm.map (fun q => H.inverse_apply hH q) p L D hL hD
  have hne : (LinearMap.toMatrix' L).det ≠ 0 := by
    intro hz
    exact zero_ne_one (by simpa only [hz, mul_zero] using hprod)
  obtain ⟨F, hF, hder⟩ := hL
  exact ⟨(LinearMap.toMatrix' L).det, hne, F, hF, hder.hasJacobianAt⟩

open Classical in
/-- The Jacobian claim in the paragraph before **Theorem 3.6** (§3.3, "Local fields").
Let `H : A → B` be a definable bijection between definable subsets `A, B ⊆ VF^k` (with no `RV`
coordinates) over the base context `C`:
* **(a)** (first conclusion): there is a definable subset `E ⊆ A` with `vfDimension E < k` such
  that at every point `p ∈ A \ E` the map `H` has a `VF`-Jacobian (`HasMixedVFJacobianAt`) and it
  is nonzero;
* **(b)** (second conclusion): for every object `V : GammaGroundMeasuredVFData hc C.base k` whose
  domain is `B` (`RV` arity `0`) with volume form `σ`, there is an object
  `W : GammaGroundMeasuredVFData hc C.base k` whose domain is `A` (`RV` arity `0`) with volume form
  `ω` whose value at every `p ∈ A` equals the form value of `V` at `H p` multiplied by `J_H(p)`
  (where `J_H(p)` is the value-group element of the nonzero Jacobian of `H` at `p` when one exists,
  and `1` — the neutral element of `Γ`, written `0` additively in the paper — otherwise), together
  with an essential bijection `f : GammaGroundEssentialVFMap A B` agreeing with `H` on its source
  and satisfying equation (2.1) with nonzero Jacobian everywhere on its source, and a morphism
  `GammaGroundMeasuredVFHom … W V` in `μVF[k]` (so the classes of `W` and `V` in `K₊ μVF[*]` are
  equal). -/
theorem jacobian_morphism
    (C : GammaGroundContext M) (hc : CanonicalStructure.IsCanonical (M := M))
    (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    {k : ℕ} (A B : GammaGroundDefSet hc C.base (rawMixedSpace (M := M) k 0))
    (H : GammaGroundMap A B) (hH : Function.Bijective H) :
    (∃ E : GammaGroundDefSet hc C.base (rawMixedSpace (M := M) k 0),
      E.carrier ⊆ A.carrier ∧
      DiamondIntegral.Section2.vfDimension E.carrier < (k : WithBot ℕ) ∧
      ∀ p : A, p.val ∉ E.carrier →
        ∃ j : DiamondIntegral.Section2.VF M, j ≠ 0 ∧ HasMixedVFJacobianAt H p j) ∧
    (∀ (V : GammaGroundMeasuredVFData hc C.base k) (σ : GammaGroundVolumeForm hc C.base B),
      V = ⟨0, B, fun _ => Set.toFinite _, σ⟩ →
      ∃ (W : GammaGroundMeasuredVFData hc C.base k) (ω : GammaGroundVolumeForm hc C.base A),
        W = ⟨0, A, fun _ => Set.toFinite _, ω⟩ ∧
        (∀ p : A,
          gammaGroundFormValue ω p =
            gammaGroundFormValue σ (H p) *
              if h : ∃ j : DiamondIntegral.Section2.VF M, j ≠ 0 ∧ HasMixedVFJacobianAt H p j
              then DiamondIntegral.Section2.finiteValue h.choose h.choose_spec.1
              else 1) ∧
        (∃ f : GammaGroundEssentialVFMap A B,
          (∀ a : f.source, (f.map a).val = (H ⟨a.val, f.source_subset a.property⟩).val) ∧
          ∀ a : f.source,
            ∃ j : DiamondIntegral.Section2.VF M, j ≠ 0 ∧ HasMixedVFJacobianAt f.map a j ∧
              (gammaGroundFormValue ω ⟨a.val, f.source_subset a.property⟩).val =
                (gammaGroundFormValue σ ⟨(f.map a).val, f.target_subset (f.map a).property⟩).val *
                  Values.vfValueHom j) ∧
        Nonempty (GammaGroundMeasuredVFHom C.uncountable.le C.saturated C.small_real hv W V) ∧
        gammaGroundMeasuredVFSemiringClass C hc hv W =
          gammaGroundMeasuredVFSemiringClass C hc hv V) := by
  classical
  constructor
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨GammaGroundDefSet.empty hc C.base (rawMixedSpace (M := M) 0 0),
        Set.empty_subset _, ?_, fun p _ => ⟨1, one_ne_zero, hasMixedVFJacobianAt_zero_arity H p⟩⟩
      rw [show (GammaGroundDefSet.empty hc C.base (rawMixedSpace (M := M) 0 0)).carrier = ∅ from rfl,
        DiamondIntegral.Section2.vfDimension_empty]
      exact WithBot.bot_lt_coe 0
    · obtain ⟨U, _, hsmall, _, hjac⟩ := exists_good_open_locus C hc hv hk A B H hH
      refine ⟨A.sdiff U, fun _ hx => hx.1, hsmall, fun p hp => ?_⟩
      have hpU : p.val ∈ U.carrier := by
        by_contra hnot
        exact hp ⟨p.property, hnot⟩
      exact hjac p hpU
  · intro V σ hV
    subst hV
    let ω : GammaGroundVolumeForm hc C.base A :=
      GammaGroundVolumeForm.mul (σ.comp H) (partialJacobianDensityForm H)
    let W : GammaGroundMeasuredVFData hc C.base k := ⟨0, A, fun _ => Set.toFinite _, ω⟩
    let V₀ : GammaGroundMeasuredVFData hc C.base k := ⟨0, B, fun _ => Set.toFinite _, σ⟩
    have hω (p : A) :
        gammaGroundFormValue ω p =
          gammaGroundFormValue σ (H p) *
            if h : ∃ j : DiamondIntegral.Section2.VF M, j ≠ 0 ∧ HasMixedVFJacobianAt H p j
            then DiamondIntegral.Section2.finiteValue h.choose h.choose_spec.1
            else 1 := by
      change gammaGroundFormValue
        (GammaGroundVolumeForm.mul (σ.comp H) (partialJacobianDensityForm H)) p = _
      rw [GammaGroundVolumeForm.mul_value, partialJacobianDensityForm_value]
      rfl
    have hweight_of_jac (p : A) {j : DiamondIntegral.Section2.VF M}
        (hj0 : j ≠ 0) (hj : HasMixedVFJacobianAt H p j) :
        (gammaGroundFormValue ω p).val =
          (gammaGroundFormValue σ (H p)).val * Values.vfValueHom j := by
      have hex : ∃ j' : DiamondIntegral.Section2.VF M, j' ≠ 0 ∧ HasMixedVFJacobianAt H p j' :=
        ⟨j, hj0, hj⟩
      have heq : hex.choose = j := hex.choose_spec.2.unique hj
      have hform := congrArg Subtype.val (hω p)
      rw [dite_eq_left hex, Values.gamma_val_mul] at hform
      have hfv : (DiamondIntegral.Section2.finiteValue hex.choose hex.choose_spec.1).val =
          Values.vfValueHom j := by
        change DiamondIntegral.Section2.vfValue hex.choose = Values.vfValueHom j
        rw [heq]
        rfl
      rwa [hfv] at hform
    let bij : GammaGroundBijection A B := ⟨H, hH⟩
    let e₀ : GammaGroundEssentialVFMap W.domain V₀.domain := gammaEssentialOfBijection bij
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hpres : e₀.PreservesGeneric Values.vfValueHom
          (gammaGroundMeasuredVFWeight W) (gammaGroundMeasuredVFWeight V₀) := by
        intro p _
        exact ⟨1, hasMixedVFJacobianAt_zero_arity H p,
          hweight_of_jac p one_ne_zero (hasMixedVFJacobianAt_zero_arity H p)⟩
      let hom := gammaMeasuredHomOfGenericEssential
        C.uncountable.le C.saturated C.small_real hv e₀ hpres
      refine ⟨W, ω, rfl, hω, ⟨e₀, fun _ => rfl, fun a =>
        ⟨1, one_ne_zero, hasMixedVFJacobianAt_zero_arity H a,
          hweight_of_jac a one_ne_zero (hasMixedVFJacobianAt_zero_arity H a)⟩⟩,
        ⟨hom⟩, gammaGroundMeasuredVFSemiringClass_iso C hc hv hom⟩
    · obtain ⟨U, hU, hsmall, hopen, hjac⟩ := exists_good_open_locus C hc hv hk A B H hH
      let f : GammaGroundEssentialVFMap A B :=
        (gammaEssentialOfBijection bij).restrictSource
          C.uncountable.le C.saturated C.small_real hv hk U hU hsmall
      have hf_agree (a : f.source) :
          (f.map a).val = (H ⟨a.val, f.source_subset a.property⟩).val := rfl
      have hf_jac (a : f.source) :
          ∃ j : DiamondIntegral.Section2.VF M, j ≠ 0 ∧ HasMixedVFJacobianAt f.map a j ∧
            (gammaGroundFormValue ω ⟨a.val, f.source_subset a.property⟩).val =
              (gammaGroundFormValue σ ⟨(f.map a).val, f.target_subset (f.map a).property⟩).val *
                Values.vfValueHom j := by
        let p : A := ⟨a.val, hU a.property⟩
        obtain ⟨j, hj0, hj⟩ := hjac p a.property
        have hj_res : HasMixedVFJacobianAt f.map a j :=
          (gammaEssentialOfBijection bij).restrictSource_jacobian
            C.uncountable.le C.saturated C.small_real hv hk U hU hsmall hopen a j hj
        have hHp : (⟨(f.map a).val, f.target_subset (f.map a).property⟩ : B) = H p :=
          Subtype.ext rfl
        refine ⟨j, hj0, hj_res, ?_⟩
        rw [show (⟨a.val, f.source_subset a.property⟩ : A) = p from Subtype.ext rfl, hHp]
        exact hweight_of_jac p hj0 hj
      have hpres : e₀.PreservesGeneric Values.vfValueHom
          (gammaGroundMeasuredVFWeight W) (gammaGroundMeasuredVFWeight V₀) := by
        intro p hp
        obtain ⟨j, K, hj, _, hKj⟩ := gammaGround_jacobian_inverse_of_independent
          C.uncountable.le C.saturated C.small_real hv bij p hp
        have hj0 : j ≠ 0 := fun hz => zero_ne_one (by simpa only [hz, mul_zero] using hKj)
        exact ⟨j, hj, hweight_of_jac p hj0 hj⟩
      let hom := gammaMeasuredHomOfGenericEssential
        C.uncountable.le C.saturated C.small_real hv e₀ hpres
      exact ⟨W, ω, rfl, hω, ⟨f, hf_agree, hf_jac⟩, ⟨hom⟩,
        gammaGroundMeasuredVFSemiringClass_iso C hc hv hom⟩

end Assembly

end SpecializingHK.PaperII.Section3
