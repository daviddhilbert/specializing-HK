import SpecializingHK.PaperIII.Section3.ClosureAuxConv
import FourierSection2.BoundedPullback

/-!
# Auxiliary constructions for `Closure.lean`: phase pullback and Fourier transform of distributions

* `phaseObject`, `phaseLastSlice`, `phasePullCode`, `phasePintCode`:
  the phase pullback `(d, b, y, z) ↦ X(d - b · y, y, z) × B(b)` and its `y`-partial integral,
  with QF code realization (shared by `uniformDist_fourierDist` and `family_fourier_closed`);
* `radiusBoxObj`: plain closed/open polydiscs `|x_i| ≤ |e|` and `|x_i| < |e|`;
* `invSelectKCCFamily`: QE pullback of a `KCCFamily 2 n` along `(c, e) ↦ (fr c e, c⁻¹)`;
* `fourierDistKCCFamily`, `uniformDist_fourierDist_aux`: complete proof of `uniformDist_fourierDist`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open scoped BigOperators
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 (VF RV RVInfinity Gamma vfValue finiteValue Mixed)
open DiamondIntegral.Section3 (GammaGroundContext)
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondProduct DiamondIntegral.Section6.DiamondGrothendieck
open DiamondIntegral.Section7 DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section3.ClosureAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5.CertificateCodes
open SpecializingHK.PaperIII.Section3.UniformAux
open SpecializingHK.PaperIII.Section3.SchwartzFamiliesAux

open private holds_and holds_not holds_iInf holds_le holds_eq ptValue ptValue_rv ptValue_var
  from SpecializingHK.PaperI.Section4.Transfer
open private isQF_iInf from SpecializingHK.PaperI.Section4.Guards

/-! ### Part 1: Phase pullback object, slice formula, and QF code -/

section PhasePullback

open Bounded (VExpr)

abbrev phaseInput (n j : ℕ) := ((1 + n) + n) + j
abbrev phaseSource (n j : ℕ) := ((1 + n) + j) + n

abbrev idxD (n j : ℕ) : Fin (phaseInput n j) :=
  Fin.castAdd j (Fin.castAdd n (Fin.castAdd n 0))

abbrev idxB {n j : ℕ} (i : Fin n) : Fin (phaseInput n j) :=
  Fin.castAdd j (Fin.castAdd n (Fin.natAdd 1 i))

abbrev idxY {n j : ℕ} (i : Fin n) : Fin (phaseInput n j) :=
  Fin.castAdd j (Fin.natAdd (1 + n) i)

abbrev idxZ {n j : ℕ} (i : Fin j) : Fin (phaseInput n j) :=
  Fin.natAdd ((1 + n) + n) i

section AmbientPhase

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

def phasePt {n j : ℕ} (p : Fin (phaseInput n j) → VF M) : Fin (phaseSource n j) → VF M :=
  Fin.append (Fin.append
    (Bounded.radPt (p (idxD n j) - ∑ i, p (idxB i) * p (idxY i))
      (p ∘ idxY)) (p ∘ idxZ)) (p ∘ idxB)

theorem phasePt_append {n j : ℕ} (d : Fin 1 → VF M) (b y : Fin n → VF M) (z : Fin j → VF M) :
    phasePt (Fin.append (Fin.append (Fin.append d b) y) z) =
      Fin.append (Fin.append (Bounded.radPt (d 0 - ∑ i, b i * y i) y) z) b := by
  simp [phasePt, Function.comp_def, Fin.append_left, Fin.append_right]

private def dotExpr {n j : ℕ} : List (Fin n) → VExpr (phaseInput n j)
  | [] => .zero
  | i :: is => .add (.mul (.var (idxB i)) (.var (idxY i))) (dotExpr is)

private theorem eval_dotExpr {n j : ℕ} (p : Fin (phaseInput n j) → VF M) (is : List (Fin n)) :
    (dotExpr is).eval p = (is.map fun i => p (idxB i) * p (idxY i)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [dotExpr, VExpr.eval, List.map_cons, List.sum_cons, ih]

private def phaseExpr (n j : ℕ) : Fin (phaseSource n j) → VExpr (phaseInput n j) :=
  Fin.append (Fin.append
    (Fin.append (fun _ : Fin 1 => .sub (.var (idxD n j)) (dotExpr (List.finRange n)))
      (fun i => .var (idxY i))) (fun i => .var (idxZ i))) (fun i => .var (idxB i))

def phaseMap (A : Set M) (n j : ℕ) : Bounded.PullMap A (phaseInput n j) (phaseSource n j) where
  θ := phasePt
  codes := fun p i => (phaseExpr n j i).code p
  codes_def := fun i => (phaseExpr n j i).code_definable A
  codes_eq p := by
    funext i
    rw [VExpr.code_vfValues]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp [phaseExpr, phasePt, Bounded.radPt, vfValues, VExpr.eval_sub,
            eval_dotExpr, VExpr.eval]
          rw [Fin.sum_univ_def]
        · simp [phaseExpr, phasePt, Bounded.radPt, vfValues, VExpr.eval]
      · simp [phaseExpr, phasePt, vfValues, VExpr.eval]
    · simp [phaseExpr, phasePt, vfValues, VExpr.eval]

private theorem phasePt_continuous {n j : ℕ} :
    Continuous (phasePt (M := M) (n := n) (j := j)) := by
  simp only [continuous_pi_iff]
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [phasePt, Bounded.radPt, Fin.append_left]
        apply continuous_iff_continuousAt.mpr
        intro p
        have hGood : ∀ is : List (Fin n), Bounded.SL2Psi.Good (dotExpr (j := j) is) p := by
          intro is
          induction is with
          | nil => trivial
          | cons i is ih => exact ⟨⟨trivial, trivial⟩, ih⟩
        have h := Bounded.SL2Psi.continuousAt_eval modelValued_compatible
          (.sub (.var (idxD n j)) (dotExpr (List.finRange n))) p ⟨trivial, hGood _⟩
        convert h using 1
        funext q
        rw [VExpr.eval_sub, eval_dotExpr, Fin.sum_univ_def]
        rfl
      · simp only [phasePt, Bounded.radPt, Fin.append_left, Fin.append_right, Function.comp_apply]
        exact continuous_apply _
    · simp only [phasePt, Fin.append_left, Fin.append_right, Function.comp_apply]
      exact continuous_apply _
  · simp only [phasePt, Fin.append_right, Function.comp_apply]
    exact continuous_apply _

private theorem phaseMap_good {A : Set M} {n j : ℕ}
    (X : VFObject (M := M) A (phaseSource n j)) : Bounded.PullMap.Good (phaseMap A n j) X := by
  refine ⟨⟨Set.univ, isClopen_univ, phasePt_continuous.continuousOn, fun _ _ _ => Set.mem_univ _⟩, ?_⟩
  obtain ⟨γ, hγ⟩ := X.proper.vfBounded
  obtain ⟨s, hs, rfl⟩ := exists_rep γ
  have hss : s * s ≠ 0 := by
    intro h
    have hv := congrArg (Valued.v (R := VF M)) h
    rw [map_mul, map_zero] at hv
    exact (mul_pos (v_pos hs) (v_pos hs)).ne' hv
  let ρ := min (finiteValue s hs) (finiteValue (s * s) hss)
  have hρ₁ : ρ.val ≤ (finiteValue s hs).val := show ρ ≤ finiteValue s hs from min_le_left _ _
  have hρ₂ : ρ.val ≤ (finiteValue (s * s) hss).val :=
    show ρ ≤ finiteValue (s * s) hss from min_le_right _ _
  refine ⟨ρ, fun p hp k => ?_⟩
  let w := p.1
  have hcoord (i : Fin (phaseSource n j)) : Valued.v (phasePt w i) ≤ Valued.v s :=
    (vle_iff s _).mp (hγ (phasePt w, p.2) hp i)
  have hb (i : Fin n) : Valued.v (w (idxB i)) ≤ Valued.v s := by
    simpa [phasePt] using hcoord (Fin.natAdd ((1 + n) + j) i)
  have hy (i : Fin n) : Valued.v (w (idxY i)) ≤ Valued.v s := by
    simpa [phasePt, Bounded.radPt] using
      hcoord (Fin.castAdd n (Fin.castAdd j (Fin.natAdd 1 i)))
  have hz (i : Fin j) : Valued.v (w (idxZ i)) ≤ Valued.v s := by
    simpa [phasePt] using hcoord (Fin.castAdd n (Fin.natAdd (1 + n) i))
  have hd : Valued.v (w (idxD n j) - ∑ i, w (idxB i) * w (idxY i)) ≤ Valued.v s := by
    simpa [phasePt, Bounded.radPt] using hcoord (Fin.castAdd n (Fin.castAdd j (Fin.castAdd n 0)))
  have hsum : Valued.v (∑ i, w (idxB i) * w (idxY i)) ≤ Valued.v (s * s) := by
    refine v_sum_le _ _ (fun i _ => ?_)
    rw [map_mul, map_mul]
    exact mul_le_mul' (hb i) (hy i)
  have hd' : Valued.v (w (idxD n j)) ≤ max (Valued.v s) (Valued.v (s * s)) := by
    have eq : w (idxD n j) = (w (idxD n j) - ∑ i, w (idxB i) * w (idxY i)) +
        ∑ i, w (idxB i) * w (idxY i) := (sub_add_cancel _ _).symm
    rw [eq]
    exact (Valuation.map_add _ _ _).trans (max_le_max hd hsum)
  have hlo (i : Fin (phaseInput n j)) (hi : Valued.v (w i) ≤ Valued.v s) :
      ρ.val ≤ vfValue (w i) :=
    hρ₁.trans (gamma_le_vfValue_of_v_le hs hi)
  refine Fin.addCases (fun i => ?_) (fun i => hlo _ (hz i)) k
  refine Fin.addCases (fun i => ?_) (fun i => hlo _ (hy i)) i
  refine Fin.addCases (fun i => ?_) (fun i => hlo _ (hb i)) i
  rw [Subsingleton.elim i 0]
  rcases le_max_iff.mp hd' with h | h
  · exact hlo _ h
  · exact hρ₂.trans (gamma_le_vfValue_of_v_le hss h)

def phaseObject (S : Setting M) {A : Set M} {n j : ℕ}
    (X : VFObject (M := M) A (phaseSource n j)) : VFObject (M := M) A (phaseInput n j) :=
  (phaseMap A n j).pullObj S.C.model00 S.hc S.C.uncountable S.C.saturated
    modelValued_compatible X (phaseMap_good X)

private theorem phaseHom_value (S T : Setting M) {n j : ℕ}
    (X : VFObject (M := M) (T.C.base : Set M) ((1 + n) + j))
    (B : VFObject (M := M) (T.C.base : Set M) n)
    (d : Fin 1 → VF M) (b y : Fin n → VF M) :
    Agr T.hc
      (Bounded.valueAt T.hc G (n := (1 + n) + n) (k := j)
        (phaseObject S (VFObject.product T.hc X B)) (Fin.append (Fin.append d b) y))
      (Bounded.valueAt T.hc G (n := (1 + n) + n) (k := j)
        (prodObj T.hc (l := 0) X B) (Fin.append (Bounded.radPt (d 0 - ∑ i, b i * y i) y) b)) := by
  let p := Fin.append (Fin.append d b) y
  let t := Bounded.radPt (d 0 - ∑ i, b i * y i) y
  let q := Fin.append t b
  let Y := Bounded.adjoinPt (T.C.base : Set M) p
  have hB : (T.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
  have hd : ∀ i, (d i).val ∈ cl Y := fun i => subset_cl Y (Or.inr
    ⟨Fin.castAdd n (Fin.castAdd n i), by simp [p, vfValues, Fin.append_left]⟩)
  have hb : ∀ i, (b i).val ∈ cl Y := fun i => subset_cl Y (Or.inr
    ⟨Fin.castAdd n (Fin.natAdd 1 i), by simp [p, vfValues, Fin.append_left, Fin.append_right]⟩)
  have hy : ∀ i, (y i).val ∈ cl Y := fun i => subset_cl Y (Or.inr
    ⟨Fin.natAdd (1 + n) i, by simp [p, vfValues, Fin.append_right]⟩)
  have hw : (d 0 - ∑ i, b i * y i).val ∈ cl Y := vf_sub_mem_closure' (hd 0)
    (vf_sum_mem_closure Finset.univ (fun i => b i * y i) (hB T.zero_mem_base)
      (fun i _ => Bounded.vf_mul_mem_closure (hb i) (hy i)))
  have hq : Bounded.adjoinPt (T.C.base : Set M) q ⊆ cl Y :=
    adjoinPt_sub_cl hB _ (append_closure (append_closure (fin1_closure hw) hy) hb)
  have e (z : Fin j → VF M) : phasePt (Fin.append p z) =
      Fin.append q z ∘ shuffle (1 + n) j n 0 := by
    rw [show p = Fin.append (Fin.append d b) y from rfl, phasePt_append]
    simpa only [append_elim0] using (append_shuffle t b z (Fin.elim0 : Fin 0 → VF M)).symm
  let P := VFObject.product T.hc X B
  let L := Bounded.extObj (subset_cl Y) (Bounded.fibreObject (phaseObject S P) p)
  let R := Bounded.extObj hq (Bounded.fibreObject (prodObj T.hc (l := 0) X B) q)
  have eObj : L = R := by
    refine Bounded.obj_ext rfl (fun w => ?_) (fun w hw hw' => ?_)
    · change (phasePt (Fin.append p w.1), w.2) ∈ P.carrier.carrier ↔
        (Fin.append q w.1 ∘ shuffle (1 + n) j n 0, w.2) ∈ P.carrier.carrier
      exact Iff.of_eq (congrArg (fun v : Fin (phaseSource n j) → VF M =>
        ((v, w.2) : Mixed M (phaseSource n j) P.labels) ∈ P.carrier.carrier) (e w.1))
    · have eq : (⟨(phasePt (Fin.append p w.1), w.2), hw⟩ : P.carrier.carrier) =
          ⟨(Fin.append q w.1 ∘ shuffle (1 + n) j n 0, w.2), hw'⟩ :=
        Subtype.ext (Prod.ext (e w.1) rfl)
      exact congrArg (gammaMapValue P.form) eq
  refine agr_via Y (subset_cl Y) hq (fun c hc => Or.inl hc) ?_
  simp only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls]
  exact congrArg (fun Z : VFObject (M := M) (cl Y) j =>
    Bounded.toKRC T.hc G _ (Bounded.cls T.hc Z)) eObj

def phaseRep (S T : Setting M) {n : ℕ} (B : VFObject (M := M) (T.C.base : Set M) n)
    (R : Bounded.Rep (M := M) (T.C.base : Set M) (1 + n)) :
    Bounded.Rep (M := M) (T.C.base : Set M) ((1 + n) + n) :=
  let f (X : Bounded.HomRep (M := M) (T.C.base : Set M) (1 + n)) :
      Bounded.HomRep (M := M) (T.C.base : Set M) ((1 + n) + n) :=
    ⟨X.1, phaseObject S (VFObject.product T.hc X.2 B)⟩
  ⟨R.pos.map f, R.neg.map f⟩

theorem phaseRep_signedRep (S T : Setting M) {n r : ℕ}
    (B : VFObject (M := M) (T.C.base : Set M) n)
    (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (i : Fin r) → VFObject (M := M) (T.C.base : Set M) ((1 + n) + k i)) :
    phaseRep S T B (signedRep k ε X) =
      signedRep k ε (fun i => phaseObject S (VFObject.product T.hc (X i) B)) := by
  unfold phaseRep signedRep
  simp only [List.map_filterMap]
  congr 1
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j; split <;> rfl
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j; split <;> rfl

theorem phaseRep_value (S T : Setting M) {n : ℕ}
    (B : VFObject (M := M) (T.C.base : Set M) n)
    (R : Bounded.Rep (M := M) (T.C.base : Set M) (1 + n))
    (d : Fin 1 → VF M) (b y : Fin n → VF M) :
    Agr T.hc ((phaseRep S T B R).value T.hc G (Fin.append (Fin.append d b) y))
      ((prodRep T R ⟨[⟨0, B⟩], []⟩).value T.hc G
        (Fin.append (Bounded.radPt (d 0 - ∑ i, b i * y i) y) b)) := by
  let p := Fin.append (Fin.append d b) y
  let q := Fin.append (Bounded.radPt (d 0 - ∑ i, b i * y i) y) b
  have hList (L : List (Bounded.HomRep (M := M) (T.C.base : Set M) (1 + n))) :
      Agr T.hc (L.map (fun X => Bounded.valueAt T.hc G (n := (1 + n) + n) (k := X.1)
           (phaseObject S (VFObject.product T.hc X.2 B)) p)).sum
        (((prodList T L [⟨0, B⟩]).map (fun X => Bounded.valueAt T.hc G X.2 q)).sum) := by
    induction L with
    | nil => exact Agr.zero
    | cons X L ih => exact (phaseHom_value S T X.2 B d b y).add ih
  have hEmpty (L : List (Bounded.HomRep (M := M) (T.C.base : Set M) (1 + n))) :
      prodList T L ([] : List (Bounded.HomRep (M := M) (T.C.base : Set M) n)) = [] := by
    induction L with
    | nil => rfl
    | cons X L _ => simp [prodList]
  simp only [phaseRep, Bounded.Rep.value, List.map_map, prodRep, hEmpty,
    List.append_nil, List.nil_append]
  exact (hList R.pos).sub (hList R.neg)

theorem phaseLastSlice {T : Setting M} {n : ℕ} (K : T.Fun ((1 + n) + n)) (f : T.Fun (1 + n))
    (B : VFObject (M := M) (T.C.base : Set M) n) (hB : IsPlain B) (b : Fin n → VF M)
    (hK : ∀ (d : Fin 1 → VF M) (y : Fin n → VF M),
      Agr T.hc (Setting.Fun.value T K (Fin.append (Fin.append d b) y))
        (Setting.Fun.value T (prodFun T f (indFun T B))
          (Fin.append (Bounded.radPt (d 0 - ∑ i, b i * y i) y) b))) :
    lastSlice T (Setting.Fun.pint T K) b =
      if MemObj B b then
        leb (FourierSection4.Bdd.twist (ext0 T b) b (coord_mem_ext0 (S := T) b)
          (funBc T (ext0 T b) (base_subset_ext0 T b) f))
      else 0 := by
  let U := ext0 T b
  let hTU := base_subset_ext0 T b
  let g := FourierSection4.Bdd.twist U b (coord_mem_ext0 (S := T) b) (funBc T U hTU f)
  have hv (d : Fin 1 → VF M) (y : Fin n → VF M) :
      Agr T.hc (Setting.Fun.value T K (Fin.append (Fin.append d b) y))
        (Setting.Fun.value U (if MemObj B b then g else 0) (Fin.append d y)) := by
    let Y := Bounded.adjoinPt (U.C.base : Set M) (Fin.append d y)
    let w := Bounded.radPt (d 0 - ∑ i, b i * y i) y
    have hU : (U.C.base : Set M) ⊆ cl Y := fun x hx => subset_cl Y (Or.inl hx)
    have hd (i : Fin 1) : (d i).val ∈ cl Y :=
      subset_cl Y (adjoinPt_append_left d y (coord_mem_adjoinPt d i))
    have hy (i : Fin n) : (y i).val ∈ cl Y :=
      subset_cl Y (adjoinPt_append_right d y (coord_mem_adjoinPt y i))
    have hb (i : Fin n) : (b i).val ∈ cl Y := hU (coord_mem_ext0 (S := T) b i)
    have hshift : (d 0 - ∑ i, b i * y i).val ∈ cl Y := vf_sub_mem_closure' (hd 0)
      (vf_sum_mem_closure Finset.univ (fun i => b i * y i) (hU (hTU T.zero_mem_base))
        (fun i _ => Bounded.vf_mul_mem_closure (hb i) (hy i)))
    have hw (i : Fin (1 + n)) : (w i).val ∈ cl Y :=
      append_closure (fin1_closure hshift) hy i
    have hL := adjoinPt_sub_cl (hTU.trans hU) _ (append_closure (append_closure hd hb) hy)
    have hP := adjoinPt_sub_cl (hTU.trans hU) _ (append_closure hw hb)
    have hW := adjoinPt_sub_cl hU w hw
    refine agr_via Y hL (subset_cl Y) (fun _ hx => Or.inr hx) ?_
    rw [(hK d y).bc_eq hL hP, prodFun_value, map_mul]
    by_cases hmem : MemObj B b
    · rw [ite_eq_left hmem, indFun_value_mem _ hB b hmem, map_one, map_one, mul_one]
      have ht := twist_value b (coord_mem_ext0 (S := T) b) (funBc T U hTU f) d y
      change Agr T.hc (Setting.Fun.value U g (Fin.append d y))
        (Setting.Fun.value U (funBc T U hTU f) w) at ht
      rw [ht.bc_eq (subset_cl Y) hW, funBc_value, baseChangeKRC_baseChangeKRC,
        baseChangeKRC_baseChangeKRC]
    · rw [ite_eq_right hmem, indFun_value_not_mem _ b hmem, map_zero, map_zero, mul_zero,
        Setting.Fun.value_zero, map_zero]
  have h := lastSlice_pint_of_agr K b (if MemObj B b then g else 0) hv
  by_cases hmem : MemObj B b
  · simpa only [ite_eq_left hmem] using h
  · have hzero : leb (0 : U.Fun (1 + n)) = 0 := rfl
    rw [ite_eq_right hmem, hzero] at h
    simpa only [ite_eq_right hmem] using h

theorem phasePint_signedRep_lastSlice (T : Setting M) {n r : ℕ}
    (B : VFObject (M := M) (T.C.base : Set M) n) (hB : IsPlain B)
    (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (i : Fin r) → VFObject (M := M) (T.C.base : Set M) ((1 + n) + k i))
    (b : Fin n → VF M) :
    lastSlice T (Quotient.mk _ (signedRep (fun i => n + k i) ε (fun i =>
      Bounded.permObj (finCongr (Nat.add_assoc (1 + n) n (k i)))
        (phaseObject T (VFObject.product T.hc (X i) B))))) b =
      if MemObj B b then
        leb (FourierSection4.Bdd.twist (ext0 T b) b (coord_mem_ext0 (S := T) b)
          (funBc T (ext0 T b) (base_subset_ext0 T b) (Quotient.mk _ (signedRep k ε X))))
      else 0 := by
  let Q := signedRep k ε X
  let f : T.Fun (1 + n) := Quotient.mk _ Q
  let K : T.Fun ((1 + n) + n) := Quotient.mk _ (phaseRep T T B Q)
  have hPint : Setting.Fun.pint T (n := 1 + n) (m := n) K =
      Quotient.mk _ (signedRep (fun i => n + k i) ε (fun i =>
        Bounded.permObj (finCongr (Nat.add_assoc (1 + n) n (k i)))
          (phaseObject T (VFObject.product T.hc (X i) B)))) := by
    change Quotient.mk _ (Bounded.Rep.pint (n := 1 + n) (m := n) (phaseRep T T B Q)) = _
    rw [phaseRep_signedRep, pint_signedRep]
  rw [← hPint]
  exact phaseLastSlice K f B hB b (fun d y => phaseRep_value T T B Q d b y)

end AmbientPhase

/-! #### QF code for `phaseObject` and its `y`-partial integral -/

private abbrev PhaseInCtx (p n j l : ℕ) := (Fin p ⊕ Fin 0) ⊕ (Fin (phaseInput n j) ⊕ Fin l)
private abbrev PhaseSrcCtx (p n j l : ℕ) := (Fin p ⊕ Fin 0) ⊕ (Fin (phaseSource n j) ⊕ Fin l)

def phaseVFSubst (p n j l : ℕ) : Fin (phaseSource n j) → LRVpt.Term (PhaseInCtx p n j l) :=
  Fin.addCases
    (Fin.addCases
      (Fin.addCases
        (fun _ => vfSubDotT
          (Term.var (Sum.inr (Sum.inl (idxD n j))))
          (fun i => Term.var (Sum.inr (Sum.inl (idxB i))))
          (fun i => Term.var (Sum.inr (Sum.inl (idxY i)))))
        (fun i => Term.var (Sum.inr (Sum.inl (idxY i)))))
      (fun i => Term.var (Sum.inr (Sum.inl (idxZ i)))))
    (fun i => Term.var (Sum.inr (Sum.inl (idxB i))))

def phaseSubst (p n j l : ℕ) : PhaseSrcCtx p n j l → LRVpt.Term (PhaseInCtx p n j l) :=
  Sum.elim (fun u => Term.var (Sum.inl u))
    (Sum.elim (phaseVFSubst p n j l) (fun r => Term.var (Sum.inr (Sum.inr r))))

def phasePullCode {p n j : ℕ} (codeW : VFCode p 0 (phaseSource n j)) :
    VFCode p 0 (phaseInput n j) where
  m := codeW.m
  dom := codeW.dom.subst (phaseSubst p n j codeW.m)
  form := formCodeSubst (phaseSubst p n j codeW.m) codeW.form

theorem phasePullCode_isQF {p n j : ℕ} {codeW : VFCode p 0 (phaseSource n j)}
    (hW : codeW.IsQF) : (phasePullCode codeW).IsQF :=
  ⟨subst_isQF hW.1 _, formCodeSubst_isQF hW.2 _⟩

private theorem realize_phaseSubst {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) {p n j l : ℕ} (z : Fin p → VF M)
    (w : Fin (phaseInput n j) → VF M) (t : Fin l → M) :
    (fun u => (phaseSubst p n j l u).realize (M := Pointed M ϖ)
        (Sum.elim (vfAssign z) (Sum.elim (fun k => (w k).val) t))) =
      Sum.elim (vfAssign z) (Sum.elim (fun k => (phasePt w k).val) t) := by
  let FM := ambientField (K := M)
  let s : PhaseInCtx p n j l → M := Sum.elim (vfAssign z) (Sum.elim (fun k => (w k).val) t)
  funext u
  rcases u with q | (k | r)
  · rfl
  · refine Fin.addCases (fun k => ?_) (fun i => ?_) k
    · refine Fin.addCases (fun k => ?_) (fun i => ?_) k
      · refine Fin.addCases (fun k => ?_) (fun i => ?_) k
        · rw [Subsingleton.elim k 0]
          simp only [phaseSubst, phaseVFSubst, Sum.elim_inr, Sum.elim_inl, Fin.addCases_left,
            phasePt, Fin.append_left, Bounded.radPt]
          exact realize_vfSubDotT FM.pack ϖ s FM.zero.symm
            (fun a b => (FM.add a b).symm) (fun a b => (FM.mul a b).symm)
            (fun a => (FM.neg a).symm) _ _ _
            (w (idxD n j)) (fun i => w (idxB i)) (fun i => w (idxY i))
            rfl (fun _ => rfl) (fun _ => rfl)
        · simp [phaseSubst, phaseVFSubst, phasePt, Bounded.radPt]
      · simp [phaseSubst, phaseVFSubst, phasePt]
    · simp [phaseSubst, phaseVFSubst, phasePt]
  · rfl

theorem phasePullCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (S : Setting M) {A : Set M} {p n j : ℕ} (z : Fin p → VF M)
    (W : VFObject (M := M) A (phaseSource n j))
    (codeW : VFCode p 0 (phaseSource n j))
    (C : GammaGroundContext M) (hC : A ⊆ (C.real : Set M))
    (hcW : codeW.RealizesIn hc C.base ϖ (vfAssign z)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC W))) :
    (phasePullCode codeW).RealizesIn hc C.base ϖ (vfAssign z)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (phaseObject S W))) := by
  refine ⟨hcW.arity, fun w t => ?_, fun q => ?_⟩
  · change (phasePt w, fun r => t (Fin.cast hcW.arity r)) ∈ W.carrier.carrier ↔ _
    refine (hcW.dom (phasePt w) t).trans ?_
    change Holds ϖ codeW.dom _ ↔ Holds ϖ (codeW.dom.subst (phaseSubst p n j codeW.m)) _
    rw [holds_subst, realize_phaseSubst]
    exact Iff.rfl
  · let qW : (Corollary727.forgetMVF C hc (Bounded.extObj hC W)).domain :=
      ⟨(phasePt q.val.1, q.val.2), q.property⟩
    obtain ⟨γ, hγ, hform⟩ := hcW.form qW
    refine ⟨γ, fun l => ?_, hform⟩
    obtain ⟨u, hu, hγl⟩ := hγ l
    refine ⟨u, fun t' ht' => ?_, hγl⟩
    change Holds ϖ (presCodeSubst (phaseSubst p n j codeW.m) (codeW.form.pres l)).graph _ ↔ _
    rw [holds_presCodeSubst, realize_phaseSubst]
    exact hu t' ht'

def phasePintCode {p n j : ℕ} (codeX : VFCode p 0 ((1 + n) + j)) (codeB : VFCode p 0 n) :
    VFCode p 0 ((1 + n) + (n + j)) :=
  reindexParamCode (Nat.add_assoc (1 + n) n j) (phasePullCode (codeX.prod codeB))

theorem phasePintCode_isQF {p n j : ℕ}
    {codeX : VFCode p 0 ((1 + n) + j)} {codeB : VFCode p 0 n}
    (hX : codeX.IsQF) (hB : codeB.IsQF) :
    (phasePintCode codeX codeB).IsQF :=
  reindexParamCode_isQF _ _ (phasePullCode_isQF (VFCode.prod_isQF hX hB))

theorem phasePintCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (T : Setting M) (hThc : T.hc = hc) {p n j : ℕ} (z : Fin p → VF M)
    (X : VFObject (M := M) (T.C.base : Set M) ((1 + n) + j))
    (B : VFObject (M := M) (T.C.base : Set M) n)
    (codeX : VFCode p 0 ((1 + n) + j)) (codeB : VFCode p 0 n)
    (C : GammaGroundContext M) (hC : (T.C.base : Set M) ⊆ (C.real : Set M))
    (hcX : codeX.RealizesIn hc C.base ϖ (vfAssign z)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC X)))
    (hcB : codeB.RealizesIn hc C.base ϖ (vfAssign z)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC B))) :
    (phasePintCode codeX codeB).RealizesIn hc C.base ϖ (vfAssign z)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC
        (Bounded.permObj (finCongr (Nat.add_assoc (1 + n) n j))
          (phaseObject T (VFObject.product T.hc X B))))) := by
  subst hThc
  refine reindexParamCode_realizesIn_pint T.hc ϖ _ _ z C hC ?_
  exact phasePullCode_realizesIn T.hc ϖ T z _ _ C hC (prod_realizesIn T.hc ϖ C hC hcX hcB)

end PhasePullback

/-! ### Part 2: Closed polydiscs, scalar multiplication by parameterized objects, and `invSelect` -/

section PolydiscsAndSmul

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

def cBoxPowObj (T : Setting M) : (n : ℕ) → (r : VF M) → r ≠ 0 → r.val ∈ (T.C.base : Set M) →
    VFObject (M := M) (T.C.base : Set M) n
  | 0, _, _, _ => Bounded.pointObject T.hc (T.C.base : Set M)
  | n + 1, r, hr, hrT =>
      VFObject.product T.hc (cBoxPowObj T n r hr hrT)
        (Bounded.closedDiscObject T.hc (T.value_named r hr hrT))

theorem cBoxPowObj_labels (T : Setting M) (n : ℕ) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) :
    (cBoxPowObj T n r hr hrT).labels = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (cBoxPowObj T n r hr hrT).labels + 0 = 0
    rw [ih]

theorem cBoxPowObj_form (T : Setting M) (n : ℕ) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) (w : (cBoxPowObj T n r hr hrT).carrier) :
    gammaMapValue (cBoxPowObj T n r hr hrT).form w = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases w with ⟨⟨x, t⟩, hw⟩
    change gammaMapValue (productForm T.hc (cBoxPowObj T n r hr hrT)
      (Bounded.closedDiscObject T.hc (T.value_named r hr hrT))) ⟨(x, t), hw⟩ = 1
    rw [productForm_value T.hc]
    rw [ih ⟨_, ((mem_mixedProductDomain _ _ (x, t)).mp hw).1⟩]
    change (1 : Gamma M) * 1 = 1
    exact mul_one 1

theorem cBoxPowObj_isPlain (T : Setting M) (n : ℕ) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) :
    IsPlain (cBoxPowObj T n r hr hrT) :=
  ⟨cBoxPowObj_labels T n r hr hrT, fun p hp => cBoxPowObj_form T n r hr hrT ⟨p, hp⟩⟩

theorem cBoxPowObj_mem (T : Setting M) (n : ℕ) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) (x : Fin n → VF M)
    (t : Fin (cBoxPowObj T n r hr hrT).labels → RVInfinity M) :
    (x, t) ∈ (cBoxPowObj T n r hr hrT).carrier.carrier ↔ ∀ i, Valued.v (x i) ≤ Valued.v r := by
  induction n with
  | zero =>
    exact ⟨fun _ i => i.elim0, fun _ => Set.mem_univ _⟩
  | succ n ih =>
    change (x, t) ∈ (mixedProductDomain (cBoxPowObj T n r hr hrT).carrier
      (Bounded.closedDiscObject T.hc (T.value_named r hr hrT)).carrier).carrier ↔ _
    rw [mem_mixedProductDomain, ih]
    have hdisc : (x ∘ Fin.natAdd n, t ∘ Fin.natAdd (cBoxPowObj T n r hr hrT).labels) ∈
        (Bounded.closedDiscObject T.hc (T.value_named r hr hrT)).carrier.carrier ↔
        Valued.v (x (Fin.natAdd n 0)) ≤ Valued.v r := by
      change (finiteValue r hr).val ≤ vfValue (x (Fin.natAdd n 0)) ↔ _
      exact vle_iff r (x (Fin.natAdd n 0))
    rw [hdisc]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun j => h1 j) (fun j => ?_) i
      rw [Subsingleton.elim j 0]
      exact h2
    · intro h
      exact ⟨fun j => h (Fin.castAdd 1 j), h (Fin.natAdd n 0)⟩

theorem memObj_cBoxPowObj (T : Setting M) (n : ℕ) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) (x : Fin n → VF M) :
    MemObj (cBoxPowObj T n r hr hrT) x ↔ InBox r x := by
  constructor
  · rintro ⟨t, ht⟩
    exact (cBoxPowObj_mem T n r hr hrT x t).mp ht
  · intro hx
    let t₀ : Fin (cBoxPowObj T n r hr hrT).labels → RVInfinity M :=
      fun j => Fin.elim0 (Fin.cast (cBoxPowObj_labels T n r hr hrT) j)
    exact ⟨t₀, (cBoxPowObj_mem T n r hr hrT x t₀).mpr hx⟩

theorem memObj_oPowObj (T : Setting M) (n : ℕ) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) (x : Fin n → VF M) :
    MemObj (oPowObj T n r hr hrT) x ↔ ∀ i, Valued.v (x i) < Valued.v r := by
  constructor
  · rintro ⟨t, ht⟩
    exact (oPowObj_mem T n r hr hrT x t).mp ht
  · intro hx
    let t₀ : Fin (oPowObj T n r hr hrT).labels → RVInfinity M :=
      fun j => Fin.elim0 (Fin.cast (oPowObj_labels T n r hr hrT) j)
    exact ⟨t₀, (oPowObj_mem T n r hr hrT x t₀).mpr hx⟩

theorem oPowObj_isPlain (T : Setting M) (n : ℕ) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) :
    IsPlain (oPowObj T n r hr hrT) :=
  ⟨oPowObj_labels T n r hr hrT, fun p hp => oPowObj_form T n r hr hrT ⟨p, hp⟩⟩

theorem toKRC_cls_cBoxPowObj_inv (T : Setting M) (n : ℕ) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) :
    Bounded.toKRC T.hc G _ (Bounded.cls T.hc
      (cBoxPowObj T n r⁻¹ (inv_ne_zero hr) (base_inv hrT))) =
      cPow T n r hr hrT := by
  induction n with
  | zero =>
    dsimp only [cBoxPowObj]
    have h1 : (Bounded.cls T.hc (Bounded.pointObject T.hc (T.C.base : Set M)) :
        Bounded.KD T.hc G (T.C.base : Set M)) = 1 :=
      ringClass_one _ _ _
    rw [h1, map_one]
    change 1 = ∏ _ : Fin 0, _
    rw [Fin.prod_univ_zero]
  | succ n ih =>
    have hprod : (Bounded.cls T.hc (cBoxPowObj T (n + 1) r⁻¹ (inv_ne_zero hr) (base_inv hrT)) :
        Bounded.KD T.hc G (T.C.base : Set M)) =
        Bounded.cls T.hc (cBoxPowObj T n r⁻¹ (inv_ne_zero hr) (base_inv hrT)) *
          Bounded.cD T.hc G (T.value_named r⁻¹ (inv_ne_zero hr) (base_inv hrT)) :=
      ringClass_product G T.hc (Bounded.pointObject T.hc (T.C.base : Set M)) _ _
    rw [hprod, map_mul, ih]
    unfold cPow cProd
    rw [Fin.prod_univ_castSucc]

/-- Parameterized QF code for `cBoxPowObj T n (z eIdx)` (`∀ i, |x_i| ≤ |z eIdx|`). -/
def closedBoxCode {p : ℕ} (eIdx : Fin p) (n : ℕ) : VFCode p 0 n where
  m := 0
  dom := Formula.iInf fun i : Fin n =>
    PtTerm.le (PtTerm.rv (Term.var (Sum.inl (Sum.inl eIdx))))
      (PtTerm.rv (Term.var (Sum.inr (Sum.inl i))))
  form := FormCode.zero

theorem closedBoxCode_isQF {p : ℕ} (eIdx : Fin p) (n : ℕ) :
    (closedBoxCode eIdx n).IsQF :=
  ⟨isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF, fun j => j.elim0⟩

theorem closedBoxCode_realizesIn (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (T : Setting M) (hThc : T.hc = hc) {p : ℕ} (eIdx : Fin p) (z : Fin p → VF M) (n : ℕ)
    (he : z eIdx ≠ 0) (heT : (z eIdx).val ∈ (T.C.base : Set M))
    (C : GammaGroundContext M) (hC : (T.C.base : Set M) ⊆ (C.real : Set M)) :
    (closedBoxCode eIdx n).RealizesIn hc C.base ϖ (vfAssign z)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (cBoxPowObj T n (z eIdx) he heT))) := by
  subst hThc
  refine ⟨cBoxPowObj_labels T n (z eIdx) he heT, fun x t => ?_, fun w => ?_⟩
  · change (x, fun j => t (Fin.cast (cBoxPowObj_labels T n (z eIdx) he heT) j)) ∈
      (cBoxPowObj T n (z eIdx) he heT).carrier.carrier ↔ _
    rw [cBoxPowObj_mem]
    simp only [closedBoxCode, holds_iInf, holds_le, ptValue_rv, ptValue_var,
      Sum.elim_inl, Sum.elim_inr, vfAssign]
    exact forall_congr' fun i => (modelValued_compatible (x i) (z eIdx)).symm
  · refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    change gammaMapValue (cBoxPowObj T n (z eIdx) he heT).form w = ∏ j : Fin 0, Fin.elim0 j
    rw [Fin.prod_univ_zero]
    exact cBoxPowObj_form T n (z eIdx) he heT w

/-- QF code for `cBoxPowObj T n (fr c e)⁻¹` (`∀ i, |x_i| ≤ |c| ∨ |x_i| ≤ |e|`). -/
def cPowFrCode (n : ℕ) : VFCode 2 0 n where
  m := 0
  dom := Formula.iInf fun i : Fin n =>
    PtTerm.le (PtTerm.rv (Term.var (Sum.inl (Sum.inl 0))))
      (PtTerm.rv (Term.var (Sum.inr (Sum.inl i)))) ⊔
    PtTerm.le (PtTerm.rv (Term.var (Sum.inl (Sum.inl 1))))
      (PtTerm.rv (Term.var (Sum.inr (Sum.inl i))))
  form := FormCode.zero

theorem cPowFrCode_isQF (n : ℕ) : (cPowFrCode n).IsQF :=
  ⟨isQF_iInf _ fun _ =>
    ((BoundedFormula.IsAtomic.rel _ _).isQF).sup ((BoundedFormula.IsAtomic.rel _ _).isQF),
    fun j => j.elim0⟩

private theorem v_fr_inv_eq_max {c e : VF M} (hc0 : c ≠ 0) (he : e ≠ 0) :
    Valued.v ((fr c e)⁻¹) = max (Valued.v c) (Valued.v e) := by
  unfold fr minPt
  by_cases hle : Valued.v c⁻¹ ≤ Valued.v e⁻¹
  · rw [ite_eq_left hle, inv_inv]
    have hec : Valued.v e ≤ Valued.v c := by
      have h := v_inv_le_inv (inv_ne_zero hc0) hle
      simpa only [inv_inv] using h
    exact (max_eq_left hec).symm
  · rw [ite_eq_right hle, inv_inv]
    have hce : Valued.v c ≤ Valued.v e := by
      by_contra hnot
      exact hle (v_inv_le_inv he (le_of_not_ge hnot))
    exact (max_eq_right hce).symm

theorem cPowFrCode_realizesIn (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (T : Setting M) (hThc : T.hc = hc) (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (n : ℕ)
    (C : GammaGroundContext M) (hC : (T.C.base : Set M) ⊆ (C.real : Set M)) :
    (cPowFrCode n).RealizesIn hc C.base ϖ (vfAssign ![c, e])
      (Corollary727.forgetMVF C hc (Bounded.extObj hC
        (cBoxPowObj T n (fr c e)⁻¹ (inv_ne_zero (fr_ne_zero hc0 he))
          (base_inv (fr_mem hcT heT))))) := by
  subst hThc
  let r' := (fr c e)⁻¹
  have hr' : r' ≠ 0 := inv_ne_zero (fr_ne_zero hc0 he)
  have hr'T : r'.val ∈ (T.C.base : Set M) := base_inv (fr_mem hcT heT)
  refine ⟨cBoxPowObj_labels T n r' hr' hr'T, fun x t => ?_, fun w => ?_⟩
  · change (x, fun j => t (Fin.cast (cBoxPowObj_labels T n r' hr' hr'T) j)) ∈
      (cBoxPowObj T n r' hr' hr'T).carrier.carrier ↔ _
    rw [cBoxPowObj_mem]
    simp only [cPowFrCode, holds_iInf]
    refine forall_congr' fun i => ?_
    change Valued.v (x i) ≤ Valued.v r' ↔ Formula.Realize (_ ⊔ _) _
    rw [Formula.realize_sup]
    change Valued.v (x i) ≤ Valued.v r' ↔ Holds ϖ _ _ ∨ Holds ϖ _ _
    simp only [holds_le, ptValue_rv, ptValue_var, Sum.elim_inl, Sum.elim_inr,
      vfAssign, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [v_fr_inv_eq_max hc0 he, le_max_iff]
    exact or_congr (modelValued_compatible (x i) c).symm (modelValued_compatible (x i) e).symm
  · refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    change gammaMapValue (cBoxPowObj T n r' hr' hr'T).form w = ∏ j : Fin 0, Fin.elim0 j
    rw [Fin.prod_univ_zero]
    exact cBoxPowObj_form T n r' hr' hr'T w

/-- Multiply a parameterized code `VFCode p 0 (N + k)` by `VFCode p 0 d` sharing parameters `p`. -/
def paramMulObjCodeP {p N k d : ℕ} (A : VFCode p 0 (N + k)) (B : VFCode p 0 d) :
    VFCode p 0 (N + (k + d)) :=
  reindexParamCode (Nat.add_assoc N k d) (A.prod B)

theorem paramMulObjCodeP_isQF {p N k d : ℕ}
    {A : VFCode p 0 (N + k)} {B : VFCode p 0 d} (hA : A.IsQF) (hB : B.IsQF) :
    (paramMulObjCodeP A B).IsQF :=
  reindexParamCode_isQF _ _ (VFCode.prod_isQF hA hB)

theorem paramMulObjCodeP_realizesIn (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    {A_set : Set M} {p N k d : ℕ} (z : Fin p → VF M)
    (X : VFObject (M := M) A_set (N + k)) (U : VFObject (M := M) A_set d)
    (A : VFCode p 0 (N + k)) (B : VFCode p 0 d)
    (C : GammaGroundContext M) (hC : A_set ⊆ (C.real : Set M))
    (hA : A.RealizesIn hc C.base ϖ (vfAssign z)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC X)))
    (hB : B.RealizesIn hc C.base ϖ (vfAssign z)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC U))) :
    (paramMulObjCodeP A B).RealizesIn hc C.base ϖ (vfAssign z)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC
        (Bounded.permObj (finCongr (Nat.add_assoc N k d)) (VFObject.product hc X U)))) :=
  reindexParamCode_realizesIn_eq hc ϖ (Nat.add_assoc N k d) _ _ z C hC
    (prod_realizesIn hc ϖ C hC hA hB)

theorem smulRep_signedRep (T : Setting M) {N d r : ℕ}
    (U : VFObject (M := M) (T.C.base : Set M) d)
    (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (i : Fin r) → VFObject (M := M) (T.C.base : Set M) (N + k i)) :
    smulRep T U (signedRep k ε X) =
      signedRep (fun i => k i + d) ε (fun i =>
        Bounded.permObj (finCongr (Nat.add_assoc N (k i) d)) (VFObject.product T.hc (X i) U)) := by
  unfold smulRep signedRep
  simp only [List.map_filterMap]
  congr 1
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j; split <;> rfl
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j; split <;> rfl

theorem mk_smulRep_eq (T : Setting M) {N d : ℕ}
    (U : VFObject (M := M) (T.C.base : Set M) d)
    (R : Bounded.Rep (M := M) (T.C.base : Set M) N) :
    (Quotient.mk _ (smulRep T U R) : T.Fun N) =
      HSMul.hSMul (α := KR T) (β := T.Fun N)
        (Bounded.toKRC T.hc G _ (Bounded.cls T.hc U)) (Quotient.mk _ R) := by
  refine Setting.Fun.ext fun a => ?_
  refine Eq.trans ?_ (smul_value (Bounded.toKRC T.hc G _ (Bounded.cls T.hc U)) (Quotient.mk _ R) a).symm
  exact smulRep_value T U R a

end PolydiscsAndSmul

/-! ### Part 3: QE pullback along `(c, e) ↦ (fr c e, c⁻¹)` and `uniformDist_fourierDist` -/

section FourierDistClosure

private def frInvCond {α : Type} (cVar eVar : α) : LRVpt.Formula (α ⊕ (Fin 2 ⊕ Fin 0)) :=
  let cT : LRVpt.Term (α ⊕ (Fin 2 ⊕ Fin 0)) := Term.var (Sum.inl cVar)
  let eT : LRVpt.Term (α ⊕ (Fin 2 ⊕ Fin 0)) := Term.var (Sum.inl eVar)
  let rT : LRVpt.Term (α ⊕ (Fin 2 ⊕ Fin 0)) := Term.var (Sum.inr (Sum.inl 0))
  let ET : LRVpt.Term (α ⊕ (Fin 2 ⊕ Fin 0)) := Term.var (Sum.inr (Sum.inl 1))
  let leEC : LRVpt.Formula (α ⊕ (Fin 2 ⊕ Fin 0)) := PtTerm.le (PtTerm.rv cT) (PtTerm.rv eT)
  (vfMulT cT ET).equal vfOneT ⊓
    ((leEC ⊓ (vfMulT cT rT).equal vfOneT) ⊔ (∼leEC ⊓ (vfMulT eT rT).equal vfOneT))

private def qeFrInv {α : Type} (cVar eVar : α)
    (swapParams : α → α ⊕ (Fin 2 ⊕ Fin 0)) (φ : LRVpt.Formula α) : LRVpt.Formula α :=
  qeLRVpt (exT (frInvCond cVar eVar ⊓ φ.relabel swapParams))

private theorem qeFrInv_isQF {α : Type} (cVar eVar : α)
    (swapParams : α → α ⊕ (Fin 2 ⊕ Fin 0)) (φ : LRVpt.Formula α) :
    (qeFrInv cVar eVar swapParams φ).IsQF :=
  qeLRVpt_isQF _

private theorem holds_frInvCond_iff {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (g : α → M) (cVar eVar : α) (c e : VF M)
    (hc0 : c ≠ 0) (he : e ≠ 0) (hgc : g cVar = c.val) (hge : g eVar = e.val)
    (x : Fin 2 ⊕ Fin 0 → M) (hx : IsSorted x) :
    Holds ϖ (frInvCond cVar eVar) (Sum.elim g x) ↔ x = vfAssign ![fr c e, c⁻¹] := by
  let FM := ambientField (K := M)
  let r' : VF M := ⟨x (Sum.inl 0), hx.1 0⟩
  let E' : VF M := ⟨x (Sum.inl 1), hx.1 1⟩
  have hxeq : x = vfAssign ![r', E'] := by
    funext u
    rcases u with i | i
    · fin_cases i <;> rfl
    · exact i.elim0
  let s : α ⊕ (Fin 2 ⊕ Fin 0) → M := Sum.elim g x
  have hmulE : Holds ϖ ((vfMulT (Term.var (Sum.inl cVar))
      (Term.var (Sum.inr (Sum.inl 1)))).equal vfOneT) s ↔ E' = c⁻¹ := by
    rw [holds_eq]
    change (vfMulT (Term.var (Sum.inl cVar)) (Term.var (Sum.inr (Sum.inl 1)))).realize
        (M := Pointed M ϖ) s = (vfOneT : LRVpt.Term _).realize (M := Pointed M ϖ) s ↔ _
    rw [realize_vfMulT FM.pack ϖ s (fun a b => (FM.mul a b).symm)
          (show (Term.var (Sum.inl cVar) : LRVpt.Term _).realize (M := Pointed M ϖ) s = FM.pack c
            from hgc)
          (show (Term.var (Sum.inr (Sum.inl 1)) : LRVpt.Term _).realize (M := Pointed M ϖ) s =
            FM.pack E' from rfl),
        realize_vfOneT FM.pack ϖ s FM.one.symm]
    change (c * E').val = (1 : VF M).val ↔ E' = c⁻¹
    rw [Subtype.ext_iff.symm]
    exact ⟨fun h => by rw [← mul_one c⁻¹, ← h, inv_mul_cancel_left₀ hc0],
      fun h => by rw [h, mul_inv_cancel₀ hc0]⟩
  have hmulCr : Holds ϖ ((vfMulT (Term.var (Sum.inl cVar))
      (Term.var (Sum.inr (Sum.inl 0)))).equal vfOneT) s ↔ r' = c⁻¹ := by
    rw [holds_eq]
    change (vfMulT (Term.var (Sum.inl cVar)) (Term.var (Sum.inr (Sum.inl 0)))).realize
        (M := Pointed M ϖ) s = (vfOneT : LRVpt.Term _).realize (M := Pointed M ϖ) s ↔ _
    rw [realize_vfMulT FM.pack ϖ s (fun a b => (FM.mul a b).symm)
          (show (Term.var (Sum.inl cVar) : LRVpt.Term _).realize (M := Pointed M ϖ) s = FM.pack c
            from hgc)
          (show (Term.var (Sum.inr (Sum.inl 0)) : LRVpt.Term _).realize (M := Pointed M ϖ) s =
            FM.pack r' from rfl),
        realize_vfOneT FM.pack ϖ s FM.one.symm]
    change (c * r').val = (1 : VF M).val ↔ r' = c⁻¹
    rw [Subtype.ext_iff.symm]
    exact ⟨fun h => by rw [← mul_one c⁻¹, ← h, inv_mul_cancel_left₀ hc0],
      fun h => by rw [h, mul_inv_cancel₀ hc0]⟩
  have hmulEr : Holds ϖ ((vfMulT (Term.var (Sum.inl eVar))
      (Term.var (Sum.inr (Sum.inl 0)))).equal vfOneT) s ↔ r' = e⁻¹ := by
    rw [holds_eq]
    change (vfMulT (Term.var (Sum.inl eVar)) (Term.var (Sum.inr (Sum.inl 0)))).realize
        (M := Pointed M ϖ) s = (vfOneT : LRVpt.Term _).realize (M := Pointed M ϖ) s ↔ _
    rw [realize_vfMulT FM.pack ϖ s (fun a b => (FM.mul a b).symm)
          (show (Term.var (Sum.inl eVar) : LRVpt.Term _).realize (M := Pointed M ϖ) s = FM.pack e
            from hge)
          (show (Term.var (Sum.inr (Sum.inl 0)) : LRVpt.Term _).realize (M := Pointed M ϖ) s =
            FM.pack r' from rfl),
        realize_vfOneT FM.pack ϖ s FM.one.symm]
    change (e * r').val = (1 : VF M).val ↔ r' = e⁻¹
    rw [Subtype.ext_iff.symm]
    exact ⟨fun h => by rw [← mul_one e⁻¹, ← h, inv_mul_cancel_left₀ he],
      fun h => by rw [h, mul_inv_cancel₀ he]⟩
  have hleEC : Holds ϖ (PtTerm.le (PtTerm.rv (Term.var (Sum.inl cVar)))
      (PtTerm.rv (Term.var (Sum.inl eVar)))) s ↔ Valued.v c⁻¹ ≤ Valued.v e⁻¹ := by
    rw [holds_le, ptValue_rv, ptValue_rv, ptValue_var, ptValue_var]
    change iLe (iRv (g cVar)) (iRv (g eVar)) ↔ _
    rw [hgc, hge]
    refine (modelValued_compatible e c).trans ⟨fun h => v_inv_le_inv he h, fun h => ?_⟩
    have h' := v_inv_le_inv (inv_ne_zero hc0) h
    simpa only [inv_inv] using h'
  have holds_sup {φ₁ φ₂ : LRVpt.Formula (α ⊕ (Fin 2 ⊕ Fin 0))} :
      Holds ϖ (φ₁ ⊔ φ₂) s ↔ Holds ϖ φ₁ s ∨ Holds ϖ φ₂ s := Formula.realize_sup
  unfold frInvCond
  rw [holds_and, holds_sup, holds_and, holds_and, holds_not]
  rw [hmulE, hmulCr, hmulEr, hleEC]
  have hr_iff : ((Valued.v c⁻¹ ≤ Valued.v e⁻¹ ∧ r' = c⁻¹) ∨
      (¬ Valued.v c⁻¹ ≤ Valued.v e⁻¹ ∧ r' = e⁻¹)) ↔ r' = fr c e := by
    unfold fr minPt
    by_cases hle : Valued.v c⁻¹ ≤ Valued.v e⁻¹
    · rw [ite_eq_left hle]
      exact ⟨fun h => h.elim And.right (fun h2 => (h2.1 hle).elim), fun h => Or.inl ⟨hle, h⟩⟩
    · rw [ite_eq_right hle]
      exact ⟨fun h => h.elim (fun h1 => (hle h1.1).elim) And.right, fun h => Or.inr ⟨hle, h⟩⟩
  rw [hr_iff]
  constructor
  · rintro ⟨hE, hr⟩
    rw [hxeq, hr, hE]
  · intro hx'
    have hr : r' = fr c e := Subtype.ext (congrFun (hxeq.symm.trans hx') (Sum.inl 0))
    have hE : E' = c⁻¹ := Subtype.ext (congrFun (hxeq.symm.trans hx') (Sum.inl 1))
    exact ⟨hE, hr⟩

private theorem holds_qeFrInv {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (cVar eVar : α) (swapParams : α → α ⊕ (Fin 2 ⊕ Fin 0))
    (φ : LRVpt.Formula α) (g : α → M) (c e : VF M)
    (hc0 : c ≠ 0) (he : e ≠ 0) (hgc : g cVar = c.val) (hge : g eVar = e.val) :
    Holds ϖ (qeFrInv cVar eVar swapParams φ) g ↔
      Holds ϖ φ (Sum.elim g (vfAssign ![fr c e, c⁻¹]) ∘ swapParams) := by
  unfold qeFrInv
  rw [holds_qeLRVpt hc ϖ, holds_exT]
  constructor
  · rintro ⟨x, hx, hbody⟩
    rw [holds_and, AffineAux.holds_relabel] at hbody
    have hxeq := (holds_frInvCond_iff ϖ g cVar eVar c e hc0 he hgc hge x hx).mp hbody.1
    subst hxeq
    exact hbody.2
  · intro hφ
    have hsort : IsSorted (vfAssign ![fr c e, c⁻¹]) :=
      ⟨fun i => (![fr c e, c⁻¹] i).property, fun j => j.elim0⟩
    refine ⟨vfAssign ![fr c e, c⁻¹], hsort, ?_⟩
    rw [holds_and, AffineAux.holds_relabel]
    exact ⟨(holds_frInvCond_iff ϖ g cVar eVar c e hc0 he hgc hge _ hsort).mpr rfl, hφ⟩

private def swapDomParams (K m : ℕ) :
    (Fin 2 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin m) →
      ((Fin 2 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin m)) ⊕ (Fin 2 ⊕ Fin 0) :=
  Sum.elim Sum.inr (fun u => Sum.inl (Sum.inr u))

private def swapGraphParams (K m : ℕ) :
    ((Fin 2 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin m)) ⊕ Fin 1 →
      (((Fin 2 ⊕ Fin 0) ⊕ (Fin K ⊕ Fin m)) ⊕ Fin 1) ⊕ (Fin 2 ⊕ Fin 0) :=
  Sum.elim (Sum.elim Sum.inr (fun u => Sum.inl (Sum.inl (Sum.inr u))))
    (fun j => Sum.inl (Sum.inr j))

def invSelectCode {K : ℕ} (code : VFCode 2 0 K) : VFCode 2 0 K where
  m := code.m
  dom := qeFrInv (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1)) (swapDomParams K code.m) code.dom
  form :=
    { r := code.form.r
      pres := fun j =>
        { n := (code.form.pres j).n
          pos := (code.form.pres j).pos
          graph := qeFrInv (Sum.inl (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inl (Sum.inl 1)))
            (swapGraphParams K code.m) (code.form.pres j).graph } }

theorem invSelectCode_isQF {K : ℕ} (code : VFCode 2 0 K) : (invSelectCode code).IsQF :=
  ⟨qeFrInv_isQF _ _ _ _, fun _ => qeFrInv_isQF _ _ _ _⟩

def invSelectKCCFamily {n : ℕ} (H : KCCFamily 2 n) : KCCFamily 2 n where
  r := H.r
  k := H.k
  ε := H.ε
  hε := H.hε
  code i := invSelectCode (H.code i)
  qf i := invSelectCode_isQF (H.code i)

theorem invSelectKCCFamily_representsAt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (S : PaperBase M) {n : ℕ}
    (D : Dist (fourierSetting hc S) n) (H : KCCFamily 2 n)
    (hH : UniformDist hc ϖ S D H)
    (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0) :
    let S₀ := fourierSetting hc S
    (invSelectKCCFamily H).RepresentsAt hc ϖ ![c, e] (sce S₀ c e)
      (ifnBc (sce_le (base_subset_ext0 S₀ (pt2 c e))
        (fr_mem (c_mem_sce S₀ c e) (e_mem_sce S₀ c e))
        (base_inv (c_mem_sce S₀ c e)))
        (D.fam (fr c e) c⁻¹ (fr_ne_zero hc0 he) (inv_ne_zero hc0))) := by
  let S₀ := fourierSetting hc S
  let Tce := sce S₀ c e
  let r₀ := fr c e
  let E₀ := c⁻¹
  have hr₀ : r₀ ≠ 0 := fr_ne_zero hc0 he
  have hE₀ : E₀ ≠ 0 := inv_ne_zero hc0
  have hsub : ((sce S₀ r₀ E₀).C.base : Set M) ⊆ (Tce.C.base : Set M) :=
    sce_le (base_subset_ext0 S₀ (pt2 c e))
      (fr_mem (c_mem_sce S₀ c e) (e_mem_sce S₀ c e))
      (base_inv (c_mem_sce S₀ c e))
  obtain ⟨X, F, hF, hrep, hreal⟩ := hH r₀ E₀ hr₀ hE₀
  refine ⟨fun i => Bounded.extObj hsub (X i), irepBc hsub F, ?_, ?_, ?_⟩
  · rw [← ifnBc_mk hsub F, hF]
  · change funBc (sce S₀ r₀ E₀) Tce hsub F.1 = _
    rw [hrep, funBc_signedRep]
    rfl
  · intro i C hC
    rw [Bounded.extObj_comp]
    have hi := hreal i C (hsub.trans hC)
    refine ⟨hi.arity, fun x t => ?_, fun w => ?_⟩
    · refine (hi.dom x t).trans ?_
      have hswap : Sum.elim (Sum.elim (vfAssign ![c, e])
          (Sum.elim (fun l => (x l).val) (fun l => (t l).val))) (vfAssign ![r₀, E₀]) ∘
            swapDomParams ((1 + n) + H.k i) (H.code i).m =
          Sum.elim (vfAssign ![r₀, E₀])
            (Sum.elim (fun l => (x l).val) (fun l => (t l).val)) := by
        funext u; rcases u with u | u <;> rfl
      exact ((holds_qeFrInv hc ϖ _ _ _ (H.code i).dom _ c e hc0 he rfl rfl).trans
        (iff_of_eq (congrArg (Holds ϖ (H.code i).dom) hswap))).symm
    · obtain ⟨γ, hγ, hw⟩ := hi.form w
      refine ⟨γ, fun j => ?_, hw⟩
      obtain ⟨u, hu, hγj⟩ := hγ j
      refine ⟨u, fun t' ht' => ?_, hγj⟩
      have hswap : Sum.elim (Sum.elim (Sum.elim (vfAssign ![c, e])
          (Sum.elim (fun l => (w.val.1 l).val)
            (fun l => (w.val.2 (Fin.cast hi.arity.symm l)).val))) (fun _ : Fin 1 => t'))
          (vfAssign ![r₀, E₀]) ∘ swapGraphParams ((1 + n) + H.k i) (H.code i).m =
          Sum.elim (Sum.elim (vfAssign ![r₀, E₀])
            (Sum.elim (fun l => (w.val.1 l).val)
              (fun l => (w.val.2 (Fin.cast hi.arity.symm l)).val))) (fun _ : Fin 1 => t') := by
        funext v; rcases v with (v | v) | v <;> rfl
      exact (holds_qeFrInv hc ϖ _ _ _ ((H.code i).form.pres j).graph _ c e hc0 he rfl rfl).trans
        ((iff_of_eq (congrArg (Holds ϖ ((H.code i).form.pres j).graph) hswap)).trans (hu t' ht'))

/-- QF code for the `2n`-dimensional volume factor `cPow T n (fr c e) * oPow' T n c`. -/
def fourierVolCode (n : ℕ) : VFCode 2 0 (n + n) :=
  (cPowFrCode n).prod
    (relabelParams (oPowCode n) (Sum.elim (fun _ => Sum.inl (0 : Fin 2)) Fin.elim0))

theorem fourierVolCode_isQF (n : ℕ) : (fourierVolCode n).IsQF :=
  VFCode.prod_isQF (cPowFrCode_isQF n) (relabelParams_qf (oPowCode_isQF n) _)

/-- Explicit `KCCFamily 2 n` representing `fourierDist D` whenever `H` represents `D`. -/
def fourierDistKCCFamily {n : ℕ} (H : KCCFamily 2 n) : KCCFamily 2 n where
  r := H.r
  k i := (n + H.k i) + (n + n)
  ε := H.ε
  hε := H.hε
  code i := paramMulObjCodeP
    (phasePintCode ((invSelectKCCFamily H).code i) (closedBoxCode (1 : Fin 2) n))
    (fourierVolCode n)
  qf i := paramMulObjCodeP_isQF
    (phasePintCode_isQF ((invSelectKCCFamily H).qf i) (closedBoxCode_isQF (1 : Fin 2) n))
    (fourierVolCode_isQF n)

private theorem fourierDist_fam_of_lastSlice_aux {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {S : Setting M} {n : ℕ} (D : Dist S n) (c e : VF M)
    (hc : c ≠ 0) (he : e ≠ 0) (F : IRep (sce S c e) n)
    (hF : (Submodule.Quotient.mk F : IFn (sce S c e) n) =
      ifnBc (sce_le (base_subset_ext0 S (pt2 c e)) (fr_mem (c_mem_sce S c e) (e_mem_sce S c e))
        (base_inv (c_mem_sce S c e))) (D.fam (fr c e) c⁻¹ (fr_ne_zero hc he) (inv_ne_zero hc)))
    (Hfun : (sce S c e).Fun (1 + n))
    (hslice : ∀ b : Fin n → VF M,
      let T := sce S c e
      let U := ext0 T b
      let hTU := base_subset_ext0 T b
      lastSlice T Hfun b = if InBox e b then
        (cPow U n (fr c e) (fr_ne_zero hc he) (fr_mem (hTU (c_mem_sce S c e)) (hTU (e_mem_sce S c e))) *
          oPow' U n c hc (hTU (c_mem_sce S c e))) •
        leb (FourierSection4.Bdd.twist U b (coord_mem_ext0 (S := T) b) (funBc T U hTU F.1))
      else 0) :
    ∃ hH : FirstInv (sce S c e) mmSet Hfun,
      (Submodule.Quotient.mk (⟨Hfun, hH⟩ : IRep (sce S c e) n) : IFn (sce S c e) n) =
        (fourierDist D).fam c e hc he := by
  let T := sce S c e
  have hvalAt {V : Setting M} (hSV : (S.C.base : Set M) ⊆ V.C.base)
      (hcV : c.val ∈ (V.C.base : Set M)) (heV : e.val ∈ (V.C.base : Set M))
      (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (V.C.base : Set M)) :
      valAt (ifnBc (sce_le hSV hcV heV) ((fourierDist D).fam c e hc he)) a ha =
        if InBox e a then
          toKCC V (cPow V n (fr c e) (fr_ne_zero hc he) (fr_mem hcV heV) * oPow' V n c hc hcV) *
            fourierAt V a ha (ifnBc (sce_le hSV (fr_mem hcV heV) (base_inv hcV))
              (D.fam (fr c e) c⁻¹ (fr_ne_zero hc he) (inv_ne_zero hc)))
        else 0 := by
    by_cases hbox : InBox e a
    · rw [ite_eq_left hbox]
      change valAt (ifnBc (sce_le hSV hcV heV) (pieceFam hc he (fourierPiece D c e hc he))) a ha = _
      let f₀ := ifnBc (sce_le hSV (fr_mem hcV heV) (base_inv hcV))
        (D.fam (fr c e) c⁻¹ (fr_ne_zero hc he) (inv_ne_zero hc))
      have htw := twistIFn_of_vanish a ha f₀ c⁻¹ (inv_ne_zero hc) (base_inv hcV)
        (fun y hy => by
          dsimp only [f₀]
          rw [valueKCC_ifnBc]
          erw [D.vanish _ _ _ _ _ hy, map_zero])
      have hball_ft : fourierIFn V n (indBall V a c hc ha hcV) =
          toKCC V (oPow' V n c hc hcV) •
            twistIFn V a ha (cBox V c⁻¹ (inv_ne_zero hc) (base_inv hcV)) := by
        refine ifn_ext fun y => ?_
        rw [valueKCC_fourierIFn, ifnBc_indBall, valueKCC_kccSmul, kccBc_oPow', valueKCC_twistIFn]
        by_cases hy : InBox c⁻¹ y
        · rw [fourierAt_indBall_in _ _ _ _ _ _ _ ((inBox_inv_iff c hc y).mp hy)]
          erw [valueKCC_cBox_mem (T := V) _ (inv_ne_zero hc) (base_inv hcV) y hy, mul_one]
          exact congrArg (fun z => toKCC _ (oPow' _ n c hc ((base_subset_ext0 V y) hcV)) * z)
            (kccExp_congr _ (zero_add _))
        · rw [fourierAt_indBall_out _ _ _ _ _ _ _ (fun h => hy ((inBox_inv_iff c hc y).mpr h))]
          erw [valueKCC_cBox_not_mem (T := V) _ (inv_ne_zero hc) (base_inv hcV) y hy,
            mul_zero, mul_zero]
      rw [valAt_pieceFam hSV hc he hcV heV _ a ha hbox,
        integral_fourierPiece D V hSV c e hc he hcV heV]
      change _ * integralIFn V n (mulIFn V n (fourierIFn V n f₀) (indBall V a c hc ha hcV)) = _
      rw [← integral_mul_fourier, hball_ft, mulIFn_kccSmul_right', integralIFn_smul]
      erw [← htw]
      rw [map_mul, mul_assoc]
      rfl
    · rw [ite_eq_right hbox, valAt_ifnBc_of_zero _ ((fourierDist D).vanish c e hc he a hbox)]
  have hH : FirstInv T mmSet Hfun := by
    refine (firstInv_iff_lastSlice _ _).mpr fun b => ?_
    rw [hslice b]
    split_ifs
    · exact Inv.smul _ (leb_inv (firstInv_twist _ _ (firstInv_funBc _ F.2)))
    · exact inv_zero _
  refine ⟨hH, ifn_ext fun b => ?_⟩
  let U := ext0 T b
  let hTU := base_subset_ext0 T b
  let hST := base_subset_ext0 S (pt2 c e)
  let h₀ := sce_le hST (fr_mem (c_mem_sce S c e) (e_mem_sce S c e)) (base_inv (c_mem_sce S c e))
  let q := cPow U n (fr c e) (fr_ne_zero hc he) (fr_mem (hTU (c_mem_sce S c e))
      (hTU (e_mem_sce S c e))) * oPow' U n c hc (hTU (c_mem_sce S c e))
  let z : FnOmega U := ⟨leb (FourierSection4.Bdd.twist U b (coord_mem_ext0 (S := T) b)
      (funBc T U hTU F.1)),
    leb_inv (firstInv_twist _ _ (firstInv_funBc hTU F.2))⟩
  rw [valueKCC_mk, kccAt, valueKCC_eq_valAt ((fourierDist D).fam c e hc he),
    hvalAt (hST.trans hTU) (hTU (c_mem_sce S c e)) (hTU (e_mem_sce S c e))
      b (coord_mem_ext0 (S := T) b)]
  by_cases hb : InBox e b
  · rw [ite_eq_left hb, ← FourierSection4.Bdd.ifnBc_ifnBc h₀ hTU, ← hF, ifnBc_mk, fourierAt_mk]
    have hsub : (⟨lastSlice T Hfun b, (firstInv_iff_lastSlice mmSet Hfun).mp hH b⟩ : FnOmega U) =
        q • z :=
      Subtype.ext (show lastSlice T Hfun b = q • z.1 from by
        simpa only [ite_eq_left hb] using hslice b)
    rw [hsub, Algebra.smul_def, map_mul]
    rfl
  · rw [ite_eq_right hb]
    have hsub : (⟨lastSlice T Hfun b, (firstInv_iff_lastSlice mmSet Hfun).mp hH b⟩ : FnOmega U) = 0 :=
      Subtype.ext (show lastSlice T Hfun b = (0 : U.Fun 1) from by
        simpa only [ite_eq_right hb] using hslice b)
    rw [hsub, map_zero]

theorem uniformDist_fourierDist_aux {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (S : PaperBase M) {n : ℕ}
    (D : Dist (fourierSetting hc S) n) (H : KCCFamily 2 n)
    (hH : UniformDist hc ϖ S D H) :
    ∃ Hhat : KCCFamily 2 n, UniformDist hc ϖ S (fourierDist D) Hhat := by
  refine ⟨fourierDistKCCFamily H, fun c e hc0 he => ?_⟩
  let S₀ := fourierSetting hc S
  let T := sce S₀ c e
  have hcT : c.val ∈ (T.C.base : Set M) := c_mem_sce S₀ c e
  have heT : e.val ∈ (T.C.base : Set M) := e_mem_sce S₀ c e
  obtain ⟨X, F, hF, hrep, hreal⟩ := invSelectKCCFamily_representsAt hc ϖ S D H hH c e hc0 he
  let B := cBoxPowObj T n e he heT
  let V := VFObject.product T.hc
    (cBoxPowObj T n (fr c e)⁻¹ (inv_ne_zero (fr_ne_zero hc0 he)) (base_inv (fr_mem hcT heT)))
    (oPowObj T n c hc0 hcT)
  let Y : (i : Fin H.r) → VFObject (M := M) (T.C.base : Set M) ((1 + n) + (n + H.k i)) :=
    fun i => Bounded.permObj (finCongr (Nat.add_assoc (1 + n) n (H.k i)))
      (phaseObject T (VFObject.product T.hc (X i) B))
  let Z : (i : Fin H.r) → VFObject (M := M) (T.C.base : Set M)
      ((1 + n) + ((n + H.k i) + (n + n))) :=
    fun i => Bounded.permObj (finCongr (Nat.add_assoc (1 + n) (n + H.k i) (n + n)))
      (VFObject.product T.hc (Y i) V)
  let Hfun : T.Fun (1 + n) := Quotient.mk _ (signedRep (fun i => (n + H.k i) + (n + n)) H.ε Z)
  have hVcls (U : Setting M) (hTU : (T.C.base : Set M) ⊆ U.C.base) :
      Bounded.baseChangeKRC T.hc (ModelValueGroup M) hTU
        (Bounded.toKRC T.hc (ModelValueGroup M) _ (Bounded.cls T.hc V)) =
      cPow U n (fr c e) (fr_ne_zero hc0 he) (fr_mem (hTU hcT) (hTU heT)) *
        oPow' U n c hc0 (hTU hcT) := by
    have hprod : (Bounded.cls T.hc V : Bounded.KD T.hc (ModelValueGroup M) (T.C.base : Set M)) =
        Bounded.cls T.hc (cBoxPowObj T n (fr c e)⁻¹ (inv_ne_zero (fr_ne_zero hc0 he))
          (base_inv (fr_mem hcT heT))) * Bounded.cls T.hc (oPowObj T n c hc0 hcT) :=
      ringClass_product (ModelValueGroup M) T.hc (Bounded.pointObject T.hc _) _ _
    rw [hprod, map_mul,
      toKRC_cls_cBoxPowObj_inv T n (fr c e) (fr_ne_zero hc0 he) (fr_mem hcT heT),
      toKRC_cls_oPowObj, map_mul]
    congr 1
    · unfold cPow cProd
      rw [map_prod]
      refine Finset.prod_congr rfl fun _ _ => ?_
      rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cD]
    · unfold oPow' volG
      dsimp only
      rw [map_prod]
      refine Finset.prod_congr rfl fun _ _ => ?_
      rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_oD]
  have hslice (b : Fin n → VF M) :
      let U := ext0 T b
      let hTU := base_subset_ext0 T b
      lastSlice T Hfun b = if InBox e b then
        (cPow U n (fr c e) (fr_ne_zero hc0 he) (fr_mem (hTU hcT) (hTU heT)) *
          oPow' U n c hc0 (hTU hcT)) •
        leb (FourierSection4.Bdd.twist U b (coord_mem_ext0 (S := T) b) (funBc T U hTU F.1))
      else 0 := by
    dsimp only
    let Yfun : T.Fun (1 + n) := Quotient.mk _ (signedRep (fun i => n + H.k i) H.ε Y)
    have hHfun : Hfun = (Bounded.toKRC T.hc (ModelValueGroup M) _ (Bounded.cls T.hc V) : KR T) •
        Yfun := by
      rw [← mk_smulRep_eq T V (signedRep (fun i => n + H.k i) H.ε Y), smulRep_signedRep]
    have hrep' : F.1 = Quotient.mk _ (signedRep H.k H.ε X) := hrep
    rw [hHfun, lastSlice_smul, hVcls (ext0 T b) (base_subset_ext0 T b),
      phasePint_signedRep_lastSlice T B (cBoxPowObj_isPlain T n e he heT) H.k H.ε X b, ← hrep']
    by_cases hb : InBox e b
    · rw [ite_eq_left ((memObj_cBoxPowObj T n e he heT b).mpr hb), ite_eq_left hb]
    · rw [ite_eq_right (mt (memObj_cBoxPowObj T n e he heT b).mp hb), ite_eq_right hb, smul_zero]
  obtain ⟨hHinv, hFhat⟩ := fourierDist_fam_of_lastSlice_aux D c e hc0 he F hF Hfun hslice
  refine ⟨Z, ⟨Hfun, hHinv⟩, hFhat, rfl, ?_⟩
  intro i C hC
  refine paramMulObjCodeP_realizesIn hc ϖ ![c, e] (Y i) V _ _ C hC ?_ ?_
  · refine phasePintCode_realizesIn hc ϖ T rfl ![c, e] (X i) B _ _ C hC (hreal i C hC) ?_
    exact closedBoxCode_realizesIn hc ϖ T rfl (1 : Fin 2) ![c, e] n he heT C hC
  · refine prod_realizesIn hc ϖ C hC
      (cPowFrCode_realizesIn hc ϖ T rfl c e hc0 he hcT heT n C hC) ?_
    have hcomp : vfAssign ![c, e] ∘
        Sum.elim (fun _ : Fin 1 => (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 0)) Fin.elim0 =
        vfAssign ![c] := by
      funext u
      rcases u with j | j
      · rw [Subsingleton.elim j 0]; rfl
      · exact j.elim0
    have ho := oPowCode_realizesIn hc ϖ T n c hc0 hcT C hC
    refine ⟨ho.arity, fun x t => ?_, fun w => ?_⟩
    · simpa only [relabelParams, AffineAux.holds_relabel, Sum.elim_comp_map, Function.comp_id,
        hcomp] using ho.dom x t
    · obtain ⟨γ, _, hw⟩ := ho.form w
      exact ⟨γ, fun j => j.elim0, hw⟩

end FourierDistClosure

end SpecializingHK.PaperIII.Section3.ClosureAux
