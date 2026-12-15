import SpecializingHK.PaperIII.Section4.JetFormula
import SpecializingHK.PaperIII.Section4.Extensions
import SpecializingHK.PaperIII.Section4.RelClassAux1
import SpecializingHK.PaperIII.Section4.RelClassAux2

/-!
# Paper III, Section 4: relative classes of functions (`I_{f/D_A}`, Proposition 4.10)

A function `f ∈ fn(A, KRC)` over `K`, `A ⊆ VF^m`, is given by a representative `∑_i ε_i 𝐗_i`
(Fourier-ACVF's `Bounded.Rep`: lists of objects `𝐗_i` of `μVF^⋄[m + k_i]` with signs). Choose
cutoffs `H` in the variables of `A` and `N` in the others that work for all `𝐗_i`, with boxes
`𝔠(0, l)^m` and `𝔠(0, l')^{k_i}` (`IsCutoffB`). `D_A = 𝔸^{m(H-l)}_k` is the space of the coefficients
of degrees `l, …, H - 1` of the points of `𝔠(0, l)^m`, and

  `I_{f/D_A} = ∑_i ε_i ∑_r [D_{H,N,r}(𝐗_i) → D_A] 𝕃^{k_i/2 - k_i N - r} ∈ 𝐊_{D_A}`

(`relClass`), where `D_{H,N,r}(𝐗_i)` is the coefficient locus with the cutoffs `H` and `N` in the
two groups of variables, mapped to `D_A`.

* **Proposition 4.10 (1)** (`proposition_4_10_1`): the fibre of `I_{f/D_A}` at a point `p` of `D_A` is
  `μ_{E_κ(p)}(f(a_p))`, where `a_p` is the `m`-tuple of Laurent polynomials with the coefficients
  given by `p` (in `E_κ(p)`, for any embedding of `E_κ(p)` over `K`). Consequently `I_{f/D_A}` depends
  only on `f` (`relClass_eq_of_equivalent`), up to pull-back along the truncation for a change of `H`
  and push-forward along the embedding of coefficient spaces for a change of `l`.
* **Proposition 4.10 (2)** (Fubini, `proposition_4_10_2`):
  `μ_K(∫_A f) = 𝕃^{m/2 - mH} π_!(I_{f/D_A})`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section4.ResiduePurity
open SpecializingHK.PaperI.Section2
open DiamondIntegral.Section6
open FourierSection2
open AlgebraicGeometry CategoryTheory Topology

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- A **box with cutoffs** for `m` variables: for each variable `i`, the box `𝔠(0, lo i)` and the
cutoff `hi i > lo i`; the coefficients of degrees `lo i, …, hi i - 1` of the `i`-th variable are
recorded. (The paper's boxes and cutoffs for blocks of variables are the boxes that are constant on
the blocks.) -/
structure Box (m : ℕ) where
  /-- the lower bounds -/
  lo : Fin m → ℤ
  /-- the cutoffs -/
  hi : Fin m → ℤ
  lt : ∀ i, lo i < hi i

namespace Box

variable {m : ℕ}

/-- The number of recorded coefficients `∑_i (hi i - lo i)`. -/
def dim (B : Box m) : ℕ := ∑ i, (B.hi i - B.lo i).toNat

/-- The coefficient index `(i, j)`, `j < hi i - lo i`, as a coordinate of `𝔸^{dim}`. -/
def idx (B : Box m) (i : Fin m) (j : Fin (B.hi i - B.lo i).toNat) : Fin B.dim :=
  finSigmaFinEquiv ⟨i, j⟩

/-- The box `𝔠(0, l)^m` with the cutoff `H` in every variable. -/
def const (m : ℕ) (l H : ℤ) (h : l < H) : Box m := ⟨fun _ => l, fun _ => H, fun _ => h⟩

/-- Two boxes side by side (blocks of variables). -/
def append {m m' : ℕ} (B : Box m) (B' : Box m') : Box (m + m') :=
  ⟨Fin.append B.lo B'.lo, Fin.append B.hi B'.hi, by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using B.lt j
    · simpa only [Fin.append_right] using B'.lt j⟩

end Box

/-- The coefficient space `D_B = 𝔸^{dim B}_k` of a box. -/
abbrev coeffSpace {m : ℕ} (B : Box m) : ConsSet k := ConsSet.univ k B.dim

variable {L}

/-- The `m`-tuple of Laurent polynomials `∑_{lo i ≤ j < hi i} z_{ij} t^j` in `E_F`. -/
def jetTuple {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F) {m : ℕ} (B : Box m)
    (z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F) : Fin m → DiamondIntegral.Section2.VF M :=
  fun i => E.LF.ι (∑ j : Fin (B.hi i - B.lo i).toNat, HahnSeries.single (B.lo i + j) (z i j))

/-- The point of `VF^{m+n} × RV_∞^r` in `E_F` with the base variables `jetTuple B z`, the other
variables `∑_{l' ≤ j < N} z'_{ij} t^j`, and the `RV`-coordinates `ξ_i rv(t)^{γ_i}`. -/
def jetPointB {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F) {m n r : ℕ}
    (B : Box m) (l' N : ℤ) (γ : Fin r → WithTop ℤ)
    (z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F)
    (z' : Fin n → Fin (N - l').toNat → F) (ξ : Fin r → F) :
    DiamondIntegral.Section2.Mixed M (m + n) r :=
  (Fin.append (jetTuple E B z)
    (fun i => E.LF.ι (∑ j : Fin (N - l').toNat, HahnSeries.single (l' + j) (z' i j))),
   (jetPoint E 0 1 γ (fun i : Fin 0 => i.elim0) ξ).2)

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem jetPoint_fst {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    {n m : ℕ} (l N : ℤ) (γ : Fin m → WithTop ℤ) (z : Fin n → Fin (N - l).toNat → F)
    (ξ : Fin m → F) :
    (jetPoint E l N γ z ξ).1 =
      fun i => E.LF.ι (∑ j : Fin (N - l).toNat, HahnSeries.single (l + j) (z i j)) :=
  rfl

/-- The coordinates `(z, z', ξ)` as one tuple. -/
def jetCoordsB {F : Type} {m n r : ℕ} (B : Box m) (l' N : ℤ)
    (z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F)
    (z' : Fin n → Fin (N - l').toNat → F) (ξ : Fin r → F) :
    Fin (B.dim + n * (N - l').toNat + r) → F :=
  Fin.append (Fin.append (fun i => z (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2)
    (fun i => z' (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)) ξ

private theorem jetCoordsB_surj {F : Type} {m n r : ℕ} (B : Box m) (l' N : ℤ)
    (v : Fin (B.dim + n * (N - l').toNat + r) → F) :
    jetCoordsB B l' N
      (fun i j => v (Fin.castAdd r (Fin.castAdd (n * (N - l').toNat) (B.idx i j))))
      (fun i j => v (Fin.castAdd r (Fin.natAdd B.dim (finProdFinEquiv (i, j)))))
      (fun i => v (Fin.natAdd (B.dim + n * (N - l').toNat) i)) = v := by
  funext u
  refine Fin.addCases (fun u₁ => ?_) (fun u₂ => ?_) u
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) u₁
    · simp only [jetCoordsB, Fin.append_left, Box.idx, Sigma.eta]
      rw [Equiv.apply_symm_apply finSigmaFinEquiv a]
    · simp only [jetCoordsB, Fin.append_left, Fin.append_right, Prod.mk.eta, Equiv.apply_symm_apply]
  · simp only [jetCoordsB, Fin.append_right]

private theorem jetCoords_surj {F : Type} {n r : ℕ} (l N : ℤ)
    (v : Fin (n * (N - l).toNat + r) → F) :
    jetCoords l N
      (fun i j => v (Fin.castAdd r (finProdFinEquiv (i, j))))
      (fun i => v (Fin.natAdd (n * (N - l).toNat) i)) = v := by
  funext u
  refine Fin.addCases (fun u₁ => ?_) (fun u₂ => ?_) u
  · simp only [jetCoords, Fin.append_left, Prod.mk.eta, Equiv.apply_symm_apply]
  · simp only [jetCoords, Fin.append_right]

private theorem fold_min_spec {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) (b : ℤ) :
    s.fold min b f ≤ b ∧ ∀ i ∈ s, s.fold min b f ≤ f i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    refine ⟨(min_le_right _ _).trans ih.1, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih.2 i his)

private theorem fold_max_spec {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) (b : ℤ) :
    b ≤ s.fold max b f ∧ ∀ i ∈ s, f i ≤ s.fold max b f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    refine ⟨ih.1.trans (le_max_right _ _), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact le_max_left _ _
    · exact (ih.2 i his).trans (le_max_right _ _)

private def commonLo {m : ℕ} (B : Box m) (l' : ℤ) : ℤ :=
  Finset.univ.fold min l' B.lo

private def commonHi {m : ℕ} (B : Box m) (N : ℤ) : ℤ :=
  Finset.univ.fold max N B.hi

private theorem commonLo_le_right {m : ℕ} (B : Box m) (l' : ℤ) : commonLo B l' ≤ l' :=
  (fold_min_spec Finset.univ B.lo l').1

private theorem commonLo_le_box {m : ℕ} (B : Box m) (l' : ℤ) (i : Fin m) :
    commonLo B l' ≤ B.lo i :=
  (fold_min_spec Finset.univ B.lo l').2 i (Finset.mem_univ i)

private theorem right_le_commonHi {m : ℕ} (B : Box m) (N : ℤ) : N ≤ commonHi B N :=
  (fold_max_spec Finset.univ B.hi N).1

private theorem box_le_commonHi {m : ℕ} (B : Box m) (N : ℤ) (i : Fin m) :
    B.hi i ≤ commonHi B N :=
  (fold_max_spec Finset.univ B.hi N).2 i (Finset.mem_univ i)

private def padToCommon {F : Type} [Zero F] {m n : ℕ} (B : Box m) (l' N l₀ N₀ : ℤ)
    (z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F)
    (z' : Fin n → Fin (N - l').toNat → F) :
    Fin (m + n) → Fin (N₀ - l₀).toNat → F :=
  Fin.addCases
    (fun i₁ j =>
      if h : B.lo i₁ ≤ l₀ + (j : ℤ) ∧ l₀ + (j : ℤ) < B.hi i₁ then
        z i₁ ⟨(l₀ + (j : ℤ) - B.lo i₁).toNat, by omega⟩
      else 0)
    (fun i₂ j =>
      if h : l' ≤ l₀ + (j : ℤ) ∧ l₀ + (j : ℤ) < N then
        z' i₂ ⟨(l₀ + (j : ℤ) - l').toNat, by omega⟩
      else 0)

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem jetPoint_padToCommon {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) {m n r : ℕ} (B : Box m) (l' N l₀ N₀ : ℤ)
    (hl : ∀ i, l₀ ≤ B.lo i) (hh : ∀ i, B.hi i ≤ N₀) (hl' : l₀ ≤ l') (hN : N ≤ N₀)
    (γ : Fin r → WithTop ℤ)
    (z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F)
    (z' : Fin n → Fin (N - l').toNat → F) (ξ : Fin r → F) :
    jetPoint E l₀ N₀ γ (padToCommon B l' N l₀ N₀ z z') ξ = jetPointB E B l' N γ z z' ξ := by
  refine Prod.ext ?_ rfl
  rw [jetPoint_fst]
  funext i
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
  · simp only [jetPointB, Fin.append_left, padToCommon, Fin.addCases_left, jetTuple]
    congr 1
    exact sum_single_pad (hl i₁) (hh i₁) (z i₁)
  · simp only [jetPointB, Fin.append_right, padToCommon, Fin.addCases_right]
    congr 1
    exact sum_single_pad hl' hN (z' i₂)

private def padToCommonAlg {m n r : ℕ} (B : Box m) (l' N l₀ N₀ : ℤ) :
    MvPolynomial (Fin ((m + n) * (N₀ - l₀).toNat + r)) k →ₐ[k]
      MvPolynomial (Fin (B.dim + n * (N - l').toNat + r)) k :=
  MvPolynomial.aeval <|
    Fin.addCases
      (fun u =>
        let p := finProdFinEquiv.symm u
        Fin.addCases
          (fun i₁ =>
            if h : B.lo i₁ ≤ l₀ + (p.2 : ℤ) ∧ l₀ + (p.2 : ℤ) < B.hi i₁ then
              MvPolynomial.X (Fin.castAdd r (Fin.castAdd (n * (N - l').toNat)
                (B.idx i₁ ⟨(l₀ + (p.2 : ℤ) - B.lo i₁).toNat, by omega⟩)))
            else 0)
          (fun i₂ =>
            if h : l' ≤ l₀ + (p.2 : ℤ) ∧ l₀ + (p.2 : ℤ) < N then
              MvPolynomial.X (Fin.castAdd r (Fin.natAdd B.dim
                (finProdFinEquiv (i₂, ⟨(l₀ + (p.2 : ℤ) - l').toNat, by omega⟩))))
            else 0)
          p.1)
      (fun u => MvPolynomial.X (Fin.natAdd (B.dim + n * (N - l').toNat) u))

omit [CharZero k] in
private theorem specMap_padToCommonAlg_tuplePoint {F : Type} [Field F] [Algebra k F]
    {m n r : ℕ} (B : Box m) (l' N l₀ N₀ : ℤ)
    (z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F)
    (z' : Fin n → Fin (N - l').toNat → F) (ξ : Fin r → F) :
    Spec.map (CommRingCat.ofHom (padToCommonAlg (k := k) (r := r) B l' N l₀ N₀).toRingHom)
        (tuplePoint (k := k) (jetCoordsB B l' N z z' ξ)) =
      tuplePoint (k := k) (jetCoords l₀ N₀ (padToCommon B l' N l₀ N₀ z z') ξ) := by
  rw [specMap_algHom_tuplePoint]
  congr 1
  funext u
  refine Fin.addCases (fun u₁ => ?_) (fun u₂ => ?_) u
  · simp only [padToCommonAlg, MvPolynomial.aeval_X, Fin.addCases_left, jetCoords, Fin.append_left]
    let p := finProdFinEquiv.symm u₁
    change MvPolynomial.aeval (jetCoordsB B l' N z z' ξ)
      (Fin.addCases _ _ p.1) = padToCommon B l' N l₀ N₀ z z' p.1 p.2
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) p.1
    · simp only [Fin.addCases_left, padToCommon]
      split_ifs with h
      · simp only [MvPolynomial.aeval_X, jetCoordsB, Fin.append_left, Box.idx]
        rw [Equiv.symm_apply_apply finSigmaFinEquiv]
      · simp only [map_zero]
    · simp only [Fin.addCases_right, padToCommon]
      split_ifs with h
      · simp only [MvPolynomial.aeval_X, jetCoordsB, Fin.append_left, Fin.append_right,
          Equiv.symm_apply_apply]
        rfl
      · simp only [map_zero]
  · simp only [padToCommonAlg, MvPolynomial.aeval_X, Fin.addCases_right, jetCoords, jetCoordsB,
      Fin.append_right]

variable (L)

/-- The box `B` (with its cutoffs) and the box `𝔠(0, l')` with the cutoff `N` in the other variables
work for an object `𝐗` of `μVF^⋄[m + n]`: the base coordinates of its points lie in the boxes
`𝔠(0, lo i)`, the others in `𝔠(0, l')`, and for fixed `RV`-coordinates membership and the form are
unchanged by adding elements of `∏_i t^{hi i} 𝒪 × t^N 𝒪^n`. -/
def IsCutoffB {m n : ℕ} (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n)) (B : Box m)
    (l' N : ℤ) : Prop :=
  l' < N ∧
  (∀ p ∈ X.carrier.carrier, (∀ i : Fin m, (L.vt ^ B.lo i).val ≤
      DiamondIntegral.Section2.vfValue (p.1 (Fin.castAdd n i))) ∧
    ∀ i : Fin n, (L.vt ^ l').val ≤ DiamondIntegral.Section2.vfValue (p.1 (Fin.natAdd m i))) ∧
  ∀ (x y : Fin (m + n) → DiamondIntegral.Section2.VF M)
    (s : Fin X.labels → DiamondIntegral.Section2.RVInfinity M),
    (∀ i : Fin m, (L.vt ^ B.hi i).val ≤ DiamondIntegral.Section2.vfValue (y (Fin.castAdd n i))) →
    (∀ i : Fin n, (L.vt ^ N).val ≤ DiamondIntegral.Section2.vfValue (y (Fin.natAdd m i))) →
    (((x, s) ∈ X.carrier.carrier ↔ (x + y, s) ∈ X.carrier.carrier) ∧
      ∀ (hx : (x, s) ∈ X.carrier.carrier) (hxy : (x + y, s) ∈ X.carrier.carrier),
        gammaMapValue X.form ⟨(x, s), hx⟩ = gammaMapValue X.form ⟨(x + y, s), hxy⟩)

/-- The coefficient locus `D_{B,N,r}(𝐗)` at the valuation tuple `γ` exists (Lemma 4.8 (2)). -/
theorem exists_coeffSetB {m n : ℕ} (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n))
    (B : Box m) (l' N : ℤ) (γ : Fin X.labels → WithTop ℤ) (r : ℚ) :
    ∃ Z : Set (Aff k (B.dim + n * (N - l').toNat + X.labels)), IsConstructible Z ∧
      ∀ (F : Type) [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
        (z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F)
        (z' : Fin n → Fin (N - l').toNat → F) (ξ : Fin X.labels → F),
        (tuplePoint (k := k) (jetCoordsB B l' N z z' ξ) ∈ Z ↔
          (∀ i, γ i ≠ ⊤ → ξ i ≠ 0) ∧ (∀ i, γ i = ⊤ → ξ i = 0) ∧
            ∃ h : jetPointB E B l' N γ z z' ξ ∈ X.carrier.carrier,
              gammaMapValue X.form ⟨_, h⟩ = E.LF.ratValue r) := by
  let l₀ := commonLo B l'
  let N₀ := commonHi B N
  let φ := padToCommonAlg (k := k) (n := n) (r := X.labels) B l' N l₀ N₀
  refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ⁻¹' L.coeffSet X l₀ N₀ γ r,
    isConstructible_preimage_specMap _ (L.coeffSet_spec X l₀ N₀ γ r).1, ?_⟩
  intro F _ _ _ E z z' ξ
  rw [Set.mem_preimage, specMap_padToCommonAlg_tuplePoint,
    (L.coeffSet_spec X l₀ N₀ γ r).2 F E (padToCommon B l' N l₀ N₀ z z') ξ,
    jetPoint_padToCommon E B l' N l₀ N₀ (commonLo_le_box B l') (box_le_commonHi B N)
      (commonLo_le_right B l') (right_le_commonHi B N)]

/-- The coefficient locus `D_{B,N,r}(𝐗)` at `γ`. -/
def coeffSetB {m n : ℕ} (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n))
    (B : Box m) (l' N : ℤ) (γ : Fin X.labels → WithTop ℤ) (r : ℚ) :
    Set (Aff k (B.dim + n * (N - l').toNat + X.labels)) :=
  Classical.choose (L.exists_coeffSetB X B l' N γ r)

/-- The defining specification of `L.coeffSetB`. -/
theorem coeffSetB_spec {m n : ℕ} (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n))
    (B : Box m) (l' N : ℤ) (γ : Fin X.labels → WithTop ℤ) (r : ℚ) :
    IsConstructible (L.coeffSetB X B l' N γ r) ∧
      ∀ (F : Type) [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
        (z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F)
        (z' : Fin n → Fin (N - l').toNat → F) (ξ : Fin X.labels → F),
        (tuplePoint (k := k) (jetCoordsB B l' N z z' ξ) ∈ L.coeffSetB X B l' N γ r ↔
          (∀ i, γ i ≠ ⊤ → ξ i ≠ 0) ∧ (∀ i, γ i = ⊤ → ξ i = 0) ∧
            ∃ h : jetPointB E B l' N γ z z' ξ ∈ X.carrier.carrier,
              gammaMapValue X.form ⟨_, h⟩ = E.LF.ratValue r) :=
  Classical.choose_spec (L.exists_coeffSetB X B l' N γ r)

/-- Only finitely many pairs `(γ, r)` have a nonempty coefficient locus `D_{B,N,r}(𝐗)`. -/
theorem coeffSetB_finite {m n : ℕ} (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n))
    (B : Box m) (l' N : ℤ) :
    {q : (Fin X.labels → WithTop ℤ) × ℚ | (L.coeffSetB X B l' N q.1 q.2).Nonempty}.Finite := by
  let l₀ := commonLo B l'
  let N₀ := commonHi B N
  refine (L.coeffLocus_finite X l₀ N₀).subset ?_
  rintro ⟨γ, r⟩ ⟨x, hx⟩
  let F := ResField (B.dim + n * (N - l').toNat + X.labels) x
  obtain ⟨E⟩ := L.exists_ext_resField (B.dim + n * (N - l').toNat + X.labels) x
  let v : Fin (B.dim + n * (N - l').toNat + X.labels) → F :=
    fun i => residueCoordinate x (MvPolynomial.X i)
  have hv : tuplePoint (k := k) v = x := by
    dsimp only [v, F]
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      tuplePoint_residueCoords x (N := ResField (B.dim + n * (N - l').toNat + X.labels) x)
  let z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F :=
    fun i j => v (Fin.castAdd X.labels (Fin.castAdd (n * (N - l').toNat) (B.idx i j)))
  let z' : Fin n → Fin (N - l').toNat → F :=
    fun i j => v (Fin.castAdd X.labels (Fin.natAdd B.dim (finProdFinEquiv (i, j))))
  let ξ : Fin X.labels → F :=
    fun i => v (Fin.natAdd (B.dim + n * (N - l').toNat) i)
  have hmem : tuplePoint (k := k) (jetCoordsB B l' N z z' ξ) ∈ L.coeffSetB X B l' N γ r := by
    rw [jetCoordsB_surj, hv]
    exact hx
  have hspec := ((L.coeffSetB_spec X B l' N γ r).2 F E z z' ξ).mp hmem
  rw [← jetPoint_padToCommon E B l' N l₀ N₀ (commonLo_le_box B l') (box_le_commonHi B N)
    (commonLo_le_right B l') (right_le_commonHi B N)] at hspec
  exact ⟨tuplePoint (k := k) (jetCoords l₀ N₀ (padToCommon B l' N l₀ N₀ z z') ξ),
    ((L.coeffSet_spec X l₀ N₀ γ r).2 F E (padToCommon B l' N l₀ N₀ z z') ξ).mpr hspec⟩

/-- Its projection to the coefficient space `D_B` of the base variables. -/
def coeffProjB {m n : ℕ} (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n))
    (B : Box m) (l' N : ℤ) (γ : Fin X.labels → WithTop ℤ) (r : ℚ) :
    ConsSet.Hom ⟨_, L.coeffSetB X B l' N γ r,
      (Classical.choose_spec (L.exists_coeffSetB X B l' N γ r)).1⟩ (coeffSpace (k := k) B) :=
  ⟨Spec.map (CommRingCat.ofHom (MvPolynomial.rename (fun i : Fin B.dim =>
      Fin.castAdd X.labels (Fin.castAdd (n * (N - l').toNat) i))).toRingHom),
    renameMap_over _, fun _ _ => Set.mem_univ _⟩

private theorem relClassObj_support_finite {m n : ℕ}
    (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n)) (B : Box m) (l' N : ℤ) :
    (Function.support fun p : (Fin X.labels → WithTop ℤ) × ℚ =>
      Kι _ false (K0.consClass (L.coeffProjB X B l' N p.1 p.2)) *
        KL _ false ((n : ℚ) / 2 - (n : ℚ) * N - p.2)).Finite := by
  refine (L.coeffSetB_finite X B l' N).subset ?_
  intro q hq
  by_contra hne
  apply hq
  dsimp only
  have hempty : L.coeffSetB X B l' N q.1 q.2 = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
  rw [K0.consClass_empty (L.coeffProjB X B l' N q.1 q.2) hempty, map_zero, zero_mul]

/-- `∑_r [D_{B,N,r}(𝐗) → D_B] 𝕃^{n/2 - nN - r} ∈ 𝐊_{D_B}` for one object `𝐗` of `μVF^⋄[m + n]`. -/
def relClassObj {m n : ℕ} (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n))
    (B : Box m) (l' N : ℤ) : KVar (coeffSpace (k := k) B) :=
  ∑ᶠ p : (Fin X.labels → WithTop ℤ) × ℚ,
    Kι _ false (K0.consClass (L.coeffProjB X B l' N p.1 p.2)) *
      KL _ false ((n : ℚ) / 2 - (n : ℚ) * N - p.2)

/-- The box `B` and `(l', N)` work for a representative: they work for all its objects. -/
def WorksB {m : ℕ} (R : Bounded.Rep (M := M) (L.S.base : Set M) m) (B : Box m) (l' N : ℤ) : Prop :=
  ∀ X ∈ R.pos ++ R.neg, L.IsCutoffB X.2 B l' N

/-- **`I_{f/D_B}`** for a representative `R = ∑_i ε_i 𝐗_i` of `f ∈ fn(A, KRC)`: the paper's `I_{f/D_A}`
for `B = Box.const m l H`, and its form with blocks of variables. -/
def relClass {m : ℕ} (R : Bounded.Rep (M := M) (L.S.base : Set M) m) (B : Box m) (l' N : ℤ) :
    KVar (coeffSpace (k := k) B) :=
  (R.pos.map fun X => L.relClassObj X.2 B l' N).sum -
    (R.neg.map fun X => L.relClassObj X.2 B l' N).sum

variable {L}

/-- The `m`-tuple `a_p` of Laurent polynomials with the coefficients given by a point `p` of `D_B`
(the residues at `p` of the coordinate functions), in `E_κ(p)`. -/
def pointTuple {m : ℕ} {B : Box m} (p : Aff k B.dim) (E : L.Ext (ResField B.dim p)) :
    Fin m → DiamondIntegral.Section2.VF M :=
  jetTuple E B (fun i j => ((Aff k B.dim).Γevaluation p).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin B.dim) k))).inv.hom
      (MvPolynomial.X (B.idx i j))))

theorem adjoinPt_pointTuple_subset {m : ℕ} {B : Box m} (p : Aff k B.dim)
    (E : L.Ext (ResField B.dim p)) :
    Bounded.adjoinPt (L.S.base : Set M) (pointTuple p E) ⊆ (E.LF.S.base : Set M) := by
  let _ := ‹CharZero (DiamondIntegral.Section2.VF M)›
  refine Set.union_subset E.base_le ?_
  rintro _ ⟨i, rfl⟩
  exact (E.LF.base_vf (pointTuple p E i)).mpr ⟨_, rfl⟩

variable (L)

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem IsCutoffB.fibre {m n : ℕ}
    {X : DiamondCategory.VFObject (L.S.base : Set M) (m + n)} {B : Box m} {l' N : ℤ}
    (hX : L.IsCutoffB X B l' N) {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (a : Fin m → DiamondIntegral.Section2.VF M)
    (hsub : Bounded.adjoinPt (L.S.base : Set M) a ⊆ (E.LF.S.base : Set M)) :
    E.LF.IsCutoff (Bounded.extObj hsub (Bounded.fibreObject X a)) l' N := by
  refine ⟨hX.1, ?_, ?_⟩
  · intro q hq i
    rw [E.vt_eq]
    simpa only [Fin.append_right] using (hX.2.1 _ hq).2 i
  · intro x y s hy
    have hy' : (∀ i : Fin m, (L.vt ^ B.hi i).val ≤
          DiamondIntegral.Section2.vfValue ((Fin.append (0 : Fin m → _) y) (Fin.castAdd n i))) ∧
        (∀ i : Fin n, (L.vt ^ N).val ≤
          DiamondIntegral.Section2.vfValue ((Fin.append (0 : Fin m → _) y) (Fin.natAdd m i))) := by
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simpa only [Fin.append_left, Pi.zero_apply] using L.vt_zpow_le_vfValue_zero (B.hi i)
      · simpa only [Fin.append_right, E.vt_eq] using hy i
    have hadd : Fin.append a x + Fin.append (0 : Fin m → _) y = Fin.append a (x + y) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp
      · simp
    have hstep := hX.2.2 (Fin.append a x) (Fin.append (0 : Fin m → _) y) s hy'.1 hy'.2
    rw [hadd] at hstep
    exact hstep

private theorem fibre_coeffProjB {m n : ℕ}
    (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n)) (B : Box m) (l' N : ℤ)
    (γ : Fin X.labels → WithTop ℤ) (r : ℚ) (p : (coeffSpace (k := k) B).carrier)
    (E : L.Ext (ResField B.dim p.1)) :
    K0.fibre p (K0.consClass (e := false) (L.coeffProjB X B l' N γ r)) =
      K0.consClass (e := false) (E.LF.coeffLocus
        (Bounded.extObj (adjoinPt_pointTuple_subset p.1 E)
          (Bounded.fibreObject X (pointTuple p.1 E))) l' N γ r).toPt := by
  let p0 : Aff k B.dim := p.1
  let F := ResField B.dim p0
  let d := n * (N - l').toNat + X.labels
  let eA : Fin (B.dim + n * (N - l').toNat + X.labels) ≃ Fin (B.dim + d) :=
    finCongr (Nat.add_assoc B.dim (n * (N - l').toNat) X.labels)
  let g : Aff k (B.dim + n * (N - l').toNat + X.labels) ⟶ Aff k (B.dim + d) :=
    renameMap (k := k) eA.symm
  have hg_closed : IsClosedImmersion g :=
    IsClosedImmersion.spec_of_surjective _ (MvPolynomial.rename_surjective _ eA.symm.surjective)
  let Z : Set (Aff k (B.dim + d)) := g '' L.coeffSetB X B l' N γ r
  have hZ : IsConstructible Z := by
    have hNoeth : TopologicalSpace.NoetherianSpace (Aff k (B.dim + d)) :=
      aff_noetherianSpace k (B.dim + d)
    exact IsConstructible.image_of_isClosedEmbedding hg_closed.isClosedEmbedding
      (fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _)
      (L.coeffSetB_spec X B l' N γ r).1
  let ρZ : ConsSet.Hom ⟨B.dim + d, Z, hZ⟩ (coeffSpace (k := k) B) :=
    ⟨affProj B.dim d, affProj_over B.dim d, fun _ _ => Set.mem_univ _⟩
  have hproj : K0.consClass (e := false) (L.coeffProjB X B l' N γ r) = K0.consClass ρZ := by
    apply K0.consClass_closedImmersion_image _ _ g _ rfl
    change renameMap (k := k) eA.symm ≫ affProj B.dim d = (L.coeffProjB X B l' N γ r).hom
    rw [renameMap, affProj, coeffProjB, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
      congr 1
  rw [hproj]
  let F' := AlgebraicClosure F
  have : CharZero F' := Algebra.charZero_of_charZero F F'
  obtain ⟨E'⟩ := E.LF.exists_ext_algebraicClosure
  let Ec : L.Ext F' := E.trans E'
  let Xa := Bounded.extObj (adjoinPt_pointTuple_subset p0 E)
    (Bounded.fibreObject X (pointTuple p0 E))
  have hpt : ∀ y : Fin d → F',
      tuplePoint (k := F) y ∈ E.LF.coeffSet Xa l' N γ r ↔
        tuplePoint (k := k)
          (Fin.append (fun i => algebraMap F F' (residueCoordinate p0 (MvPolynomial.X i))) y) ∈ Z := by
    intro y
    let z' : Fin n → Fin (N - l').toNat → F' :=
      fun i j => y (Fin.castAdd X.labels (finProdFinEquiv (i, j)))
    let ξ : Fin X.labels → F' :=
      fun i => y (Fin.natAdd (n * (N - l').toNat) i)
    have hy : jetCoords l' N z' ξ = y := jetCoords_surj l' N y
    let zp : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F :=
      fun i j => residueCoordinate p0 (MvPolynomial.X (B.idx i j))
    let zp' : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F' :=
      fun i j => algebraMap F F' (zp i j)
    have hcomp_g : g ≫ renameMap (k := k) eA = 𝟙 (Aff k (B.dim + n * (N - l').toNat + X.labels)) := by
      dsimp only [g]
      rw [renameMap, renameMap, ← Spec.map_comp, ← Spec.map_id]
      congr 1
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp
    have hZ_iff :
        tuplePoint (k := k)
            (Fin.append (fun i => algebraMap F F' (residueCoordinate p0 (MvPolynomial.X i))) y) ∈ Z ↔
          tuplePoint (k := k) (jetCoordsB B l' N zp' z' ξ) ∈ L.coeffSetB X B l' N γ r := by
      have hvec :
          (Fin.append (fun i => algebraMap F F' (residueCoordinate p0 (MvPolynomial.X i))) y) ∘ eA =
            jetCoordsB B l' N zp' z' ξ := by
        funext u
        refine Fin.addCases (fun u₁ => ?_) (fun u₂ => ?_) u
        · refine Fin.addCases (fun a => ?_) (fun b => ?_) u₁
          · simp only [Function.comp_apply, jetCoordsB, Fin.append_left, zp', zp, Box.idx]
            have hidx : eA (Fin.castAdd X.labels (Fin.castAdd (n * (N - l').toNat) a)) =
                Fin.castAdd d a := by apply Fin.ext; simp [eA]
            rw [hidx, Fin.append_left, Sigma.eta, Equiv.apply_symm_apply]
          · simp only [Function.comp_apply, jetCoordsB, Fin.append_left, Fin.append_right, z']
            have hidx : eA (Fin.castAdd X.labels (Fin.natAdd B.dim b)) =
                Fin.natAdd B.dim (Fin.castAdd X.labels b) := by
              apply Fin.ext; simp [eA]
            rw [hidx, Fin.append_right, Prod.mk.eta, Equiv.apply_symm_apply]
        · simp only [Function.comp_apply, jetCoordsB, Fin.append_right, ξ]
          have hidx : eA (Fin.natAdd (B.dim + n * (N - l').toNat) u₂) =
              Fin.natAdd B.dim (Fin.natAdd (n * (N - l').toNat) u₂) := by
            apply Fin.ext; simp [eA]; omega
          rw [hidx, Fin.append_right]
      constructor
      · rintro ⟨x, hx, hgx⟩
        have hx' : x = renameMap (k := k) eA (tuplePoint (k := k)
            (Fin.append (fun i => algebraMap F F' (residueCoordinate p0 (MvPolynomial.X i))) y)) := by
          rw [← hgx, ← Scheme.Hom.comp_apply, hcomp_g]
          rfl
        rw [renameMap_tuplePoint, hvec] at hx'
        exact hx' ▸ hx
      · intro hmem
        refine ⟨tuplePoint (k := k) (jetCoordsB B l' N zp' z' ξ), hmem, ?_⟩
        dsimp only [g]
        rw [renameMap_tuplePoint]
        congr 1
        rw [← hvec]
        funext u
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [hZ_iff, ← hy, (E.LF.coeffSet_spec Xa l' N γ r).2 F' E' z' ξ,
      (L.coeffSetB_spec X B l' N γ r).2 F' Ec zp' z' ξ]
    have hjetTuple : jetTuple Ec B zp' = pointTuple p0 E := by
      funext i
      change E'.LF.ι (∑ j : Fin (B.hi i - B.lo i).toNat,
          HahnSeries.single (B.lo i + (j : ℤ)) (algebraMap F F' (zp i j))) =
        E.LF.ι (∑ j : Fin (B.hi i - B.lo i).toNat, HahnSeries.single (B.lo i + (j : ℤ))
          (((Aff k B.dim).Γevaluation p0).hom
            ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin B.dim) k))).inv.hom
              (MvPolynomial.X (B.idx i j)))))
      rw [← sum_single_map (algebraMap F F'), E'.comp]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact residueCoordinate_eq_Γevaluation p0 (MvPolynomial.X (B.idx i j))
    have hjp : jetPointB Ec B l' N γ zp' z' ξ =
        (Fin.append (pointTuple p0 E) (jetPoint E' l' N γ z' ξ).1,
          (jetPoint E' l' N γ z' ξ).2) := by
      refine Prod.ext ?_ rfl
      rw [jetPoint_fst]
      simp only [jetPointB, hjetTuple]
      rfl
    have hmem_iff : jetPoint E' l' N γ z' ξ ∈ Xa.carrier.carrier ↔
        jetPointB Ec B l' N γ zp' z' ξ ∈ X.carrier.carrier := by
      rw [hjp]
      rfl
    constructor
    · rintro ⟨h1, h2, hmem, hform⟩
      refine ⟨h1, h2, hmem_iff.mp hmem, ?_⟩
      have hfeq : gammaMapValue X.form ⟨jetPointB Ec B l' N γ zp' z' ξ, hmem_iff.mp hmem⟩ =
          gammaMapValue Xa.form ⟨jetPoint E' l' N γ z' ξ, hmem⟩ := by
        have hsub : (⟨jetPointB Ec B l' N γ zp' z' ξ, hmem_iff.mp hmem⟩ : X.carrier) =
            ⟨(Fin.append (pointTuple p0 E) (jetPoint E' l' N γ z' ξ).1,
              (jetPoint E' l' N γ z' ξ).2), hmem⟩ := Subtype.ext hjp
        rw [hsub]
        rfl
      exact hfeq.trans hform
    · rintro ⟨h1, h2, hmem, hform⟩
      refine ⟨h1, h2, hmem_iff.mpr hmem, ?_⟩
      have hfeq : gammaMapValue Xa.form ⟨jetPoint E' l' N γ z' ξ, hmem_iff.mpr hmem⟩ =
          gammaMapValue X.form ⟨jetPointB Ec B l' N γ zp' z' ξ, hmem⟩ := by
        have hsub : (⟨jetPointB Ec B l' N γ zp' z' ξ, hmem⟩ : X.carrier) =
            ⟨(Fin.append (pointTuple p0 E) (jetPoint E' l' N γ z' ξ).1,
              (jetPoint E' l' N γ z' ξ).2), hmem_iff.mpr hmem⟩ := Subtype.ext hjp
        rw [hsub]
        rfl
      exact hfeq.trans hform
  exact K0.fibre_consClass_proj Z hZ p (E.LF.coeffSet Xa l' N γ r)
    (E.LF.coeffSet_spec Xa l' N γ r).1 hpt

private theorem fibre_relClassObj {m n : ℕ}
    (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n)) (B : Box m) (l' N : ℤ)
    (hX : L.IsCutoffB X B l' N) (p : (coeffSpace (k := k) B).carrier)
    (E : L.Ext (ResField B.dim p.1)) :
    KR.fibre p (L.relClassObj X B l' N) =
      E.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) (adjoinPt_pointTuple_subset p.1 E)
        (Bounded.valueAt L.hc (ModelValueGroup M) X (pointTuple p.1 E))) := by
  let Xa := Bounded.extObj (adjoinPt_pointTuple_subset p.1 E)
    (Bounded.fibreObject X (pointTuple p.1 E))
  have hRHS :
      E.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) (adjoinPt_pointTuple_subset p.1 E)
        (Bounded.valueAt L.hc (ModelValueGroup M) X (pointTuple p.1 E))) =
      E.LF.jetSum Xa l' N := by
    rw [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls, E.LF.muKRC_toKRC]
    exact E.LF.proposition_4_9 Xa l' N
      (IsCutoffB.fibre L hX E (pointTuple p.1 E) (adjoinPt_pointTuple_subset p.1 E))
  rw [hRHS, E.LF.jetSum_eq_finsum_prod, relClassObj,
    map_finsum (KR.fibre p) (L.relClassObj_support_finite X B l' N)]
  refine finsum_congr fun q => ?_
  rw [map_mul, KR.fibre, KR.map_ι, KR.map_L]
  change Kι _ false (K0.fibre p (K0.consClass (L.coeffProjB X B l' N q.1 q.2))) * _ = _
  rw [L.fibre_coeffProjB X B l' N q.1 q.2 p E]
  rfl

/-- **Proposition 4.10 (1).** The fibre of `I_{f/D_A}` at a point `p` of `D_A` is `μ_{E_κ(p)}(f(a_p))`
(for any embedding of `E_κ(p)` over `K`), where `f(a_p)` is the value of the representative at `a_p`,
read over the base `E_κ(p)`; also with blocks of variables. -/
theorem proposition_4_10_1 {m : ℕ} (R : Bounded.Rep (M := M) (L.S.base : Set M) m) (B : Box m)
    (l' N : ℤ) (hR : L.WorksB R B l' N) (p : (coeffSpace (k := k) B).carrier)
    (E : L.Ext (ResField B.dim p.1)) :
    KR.fibre p (L.relClass R B l' N) =
      E.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) (adjoinPt_pointTuple_subset p.1 E)
        (R.value L.hc (ModelValueGroup M) (pointTuple p.1 E))) := by
  simp only [relClass, Bounded.Rep.value, map_sub, map_list_sum, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left fun X hX => ?_
    exact L.fibre_relClassObj X.2 B l' N (hR X (List.mem_append_left _ hX)) p E
  · congr 1
    refine List.map_congr_left fun X hX => ?_
    exact L.fibre_relClassObj X.2 B l' N (hR X (List.mem_append_right _ hX)) p E

/-- **Proposition 4.10 (1), consequence.** Two representatives of the same function (with the same
value at every point) for which the same box works have the same relative class. -/
theorem relClass_eq_of_equivalent {m : ℕ} (R R' : Bounded.Rep (M := M) (L.S.base : Set M) m)
    (hRR' : R.Equivalent L.hc (ModelValueGroup M) R') (B : Box m) (l' N l'' N' : ℤ)
    (hR : L.WorksB R B l' N) (hR' : L.WorksB R' B l'' N') :
    L.relClass R B l' N = L.relClass R' B l'' N' := by
  apply KVar.eq_of_fibre (coeffSpace (k := k) B)
  intro p
  obtain ⟨E⟩ := L.exists_ext_resField B.dim p.1
  rw [L.proposition_4_10_1 R B l' N hR p E, L.proposition_4_10_1 R' B l'' N' hR' p E,
    hRR' (pointTuple p.1 E)]

private def truncIdx {m : ℕ} (B B' : Box m) (hlo : B'.lo = B.lo) (hhi : ∀ i, B.hi i ≤ B'.hi i) :
    Fin B.dim → Fin B'.dim :=
  fun u =>
    let p := finSigmaFinEquiv.symm u
    B'.idx p.1 ⟨p.2.1, by
      have h1 := p.2.2
      have h2 := hhi p.1
      rw [hlo]
      omega⟩

/-- The truncation `D_{B'} → D_B` for boxes with the same lower bounds and larger cutoffs
(it forgets the coefficients of degrees `hi i, …, hi' i - 1`). -/
def truncation {m : ℕ} (B B' : Box m) (hlo : B'.lo = B.lo) (hhi : ∀ i, B.hi i ≤ B'.hi i) :
    ConsSet.Hom (coeffSpace (k := k) B') (coeffSpace B) :=
  ⟨renameMap (k := k) (truncIdx B B' hlo hhi), renameMap_over _, fun _ _ => Set.mem_univ _⟩

private def zeroPadAlg {m : ℕ} (B B' : Box m) (hhi : B'.hi = B.hi) (hlo : ∀ i, B'.lo i ≤ B.lo i) :
    MvPolynomial (Fin B'.dim) k →ₐ[k] MvPolynomial (Fin B.dim) k :=
  MvPolynomial.aeval fun u =>
    let p := finSigmaFinEquiv.symm u
    if h : B.lo p.1 ≤ B'.lo p.1 + (p.2 : ℤ) then
      MvPolynomial.X (B.idx p.1 ⟨(B'.lo p.1 + (p.2 : ℤ) - B.lo p.1).toNat, by
        have h1 := p.2.2
        have h2 := hlo p.1
        have h3 : B'.hi p.1 = B.hi p.1 := congrFun hhi p.1
        omega⟩)
    else 0

/-- The embedding `D_B → D_{B'}` for boxes with the same cutoffs and smaller lower bounds, which sets
the coefficients of degrees `lo' i, …, lo i - 1` to `0`. -/
def zeroPadding {m : ℕ} (B B' : Box m) (hhi : B'.hi = B.hi) (hlo : ∀ i, B'.lo i ≤ B.lo i) :
    ConsSet.Hom (coeffSpace (k := k) B) (coeffSpace B') :=
  ⟨Spec.map (CommRingCat.ofHom (zeroPadAlg (k := k) B B' hhi hlo).toRingHom),
    by
      rw [affStr, affStr, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact (zeroPadAlg (k := k) B B' hhi hlo).commutes c,
    fun _ _ => Set.mem_univ _⟩

private theorem pull_coeffProjB_truncation {m n : ℕ}
    (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n)) (B B' : Box m)
    (hlo : B'.lo = B.lo) (hhi : ∀ i, B.hi i ≤ B'.hi i) (l' N : ℤ)
    (hX : L.IsCutoffB X B l' N) (γ : Fin X.labels → WithTop ℤ) (r : ℚ) :
    K0.consClass (e := false) (L.coeffProjB X B' l' N γ r) =
      K0.pull (truncation B B' hlo hhi) (K0.consClass (L.coeffProjB X B l' N γ r)) := by
  let d := n * (N - l').toNat + X.labels
  let eB : Fin (B.dim + n * (N - l').toNat + X.labels) ≃ Fin (B.dim + d) :=
    finCongr (Nat.add_assoc B.dim (n * (N - l').toNat) X.labels)
  let eB' : Fin (B'.dim + n * (N - l').toNat + X.labels) ≃ Fin (B'.dim + d) :=
    finCongr (Nat.add_assoc B'.dim (n * (N - l').toNat) X.labels)
  let gB : Aff k (B.dim + n * (N - l').toNat + X.labels) ⟶ Aff k (B.dim + d) :=
    renameMap (k := k) eB.symm
  let gB' : Aff k (B'.dim + n * (N - l').toNat + X.labels) ⟶ Aff k (B'.dim + d) :=
    renameMap (k := k) eB'.symm
  have hgB : IsClosedImmersion gB :=
    IsClosedImmersion.spec_of_surjective _ (MvPolynomial.rename_surjective _ eB.symm.surjective)
  have hgB' : IsClosedImmersion gB' :=
    IsClosedImmersion.spec_of_surjective _ (MvPolynomial.rename_surjective _ eB'.symm.surjective)
  let ZB : Set (Aff k (B.dim + d)) := gB '' L.coeffSetB X B l' N γ r
  let ZB' : Set (Aff k (B'.dim + d)) := gB' '' L.coeffSetB X B' l' N γ r
  have hZB : IsConstructible ZB := by
    have := aff_noetherianSpace k (B.dim + d)
    exact IsConstructible.image_of_isClosedEmbedding hgB.isClosedEmbedding
      (fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _)
      (L.coeffSetB_spec X B l' N γ r).1
  have hZB' : IsConstructible ZB' := by
    have := aff_noetherianSpace k (B'.dim + d)
    exact IsConstructible.image_of_isClosedEmbedding hgB'.isClosedEmbedding
      (fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _)
      (L.coeffSetB_spec X B' l' N γ r).1
  let πB : ConsSet.Hom ⟨B.dim + d, ZB, hZB⟩ (coeffSpace (k := k) B) :=
    ⟨affProj B.dim d, affProj_over B.dim d, fun _ _ => Set.mem_univ _⟩
  let πB' : ConsSet.Hom ⟨B'.dim + d, ZB', hZB'⟩ (coeffSpace (k := k) B') :=
    ⟨affProj B'.dim d, affProj_over B'.dim d, fun _ _ => Set.mem_univ _⟩
  have hreidx (B₀ : Box m) (e₀ : Fin (B₀.dim + n * (N - l').toNat + X.labels) ≃ Fin (B₀.dim + d))
      (he₀ : ∀ i, e₀ i = finCongr (Nat.add_assoc B₀.dim (n * (N - l').toNat) X.labels) i)
      (hZ₀ : IsConstructible (renameMap (k := k) e₀.symm '' L.coeffSetB X B₀ l' N γ r)) :
      K0.consClass (e := false) (L.coeffProjB X B₀ l' N γ r) =
        K0.consClass (⟨affProj B₀.dim d, affProj_over B₀.dim d, fun _ _ => Set.mem_univ _⟩ :
          ConsSet.Hom ⟨B₀.dim + d, renameMap (k := k) e₀.symm '' L.coeffSetB X B₀ l' N γ r, hZ₀⟩
            (coeffSpace (k := k) B₀)) := by
    have hcl : IsClosedImmersion (renameMap (k := k) e₀.symm) :=
      IsClosedImmersion.spec_of_surjective _ (MvPolynomial.rename_surjective _ e₀.symm.surjective)
    apply K0.consClass_closedImmersion_image _ _ (renameMap (k := k) e₀.symm) _ rfl
    change renameMap (k := k) e₀.symm ≫ affProj B₀.dim d = (L.coeffProjB X B₀ l' N γ r).hom
    rw [renameMap, affProj, coeffProjB, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
      congr 1
      apply e₀.injective
      rw [Equiv.apply_symm_apply, he₀]
      apply Fin.ext
      simp
  rw [hreidx B eB (fun _ => rfl) hZB, hreidx B' eB' (fun _ => rfl) hZB']
  have hpull := K0.pull_consClass_renameMap (k := k) (truncIdx B B' hlo hhi) ZB hZB
  rw [show truncation (k := k) B B' hlo hhi =
      ⟨renameMap (k := k) (truncIdx B B' hlo hhi), renameMap_over _, fun _ _ => Set.mem_univ _⟩ from rfl]
  rw [hpull]
  have hset_eq : ZB' = renameMap (k := k) (liftRenameIdx (truncIdx B B' hlo hhi) d) ⁻¹' ZB := by
    obtain ⟨E⟩ := L.exists_ext_algebraicClosure
    apply constructible_eq_of_tuplePoints (k := k) (𝕂 := AlgebraicClosure k) ZB'
      (renameMap (k := k) (liftRenameIdx (truncIdx B B' hlo hhi) d) ⁻¹' ZB) hZB'
      (isConstructible_preimage_specMap _ hZB)
    intro w
    have hmem_img {B₀ : Box m}
        (e₀ : Fin (B₀.dim + n * (N - l').toNat + X.labels) ≃ Fin (B₀.dim + d))
        (u : Fin (B₀.dim + d) → AlgebraicClosure k) :
        tuplePoint (k := k) u ∈ renameMap (k := k) e₀.symm '' L.coeffSetB X B₀ l' N γ r ↔
          tuplePoint (k := k) (u ∘ e₀) ∈ L.coeffSetB X B₀ l' N γ r := by
      constructor
      · rintro ⟨x, hx, hgx⟩
        have hcomp : renameMap (k := k) e₀.symm ≫ renameMap (k := k) e₀ =
            𝟙 (Aff k (B₀.dim + n * (N - l').toNat + X.labels)) := by
          rw [renameMap, renameMap, ← Spec.map_comp, ← Spec.map_id]
          congr 1
          apply CommRingCat.hom_ext
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro i; simp
        have hx' : x = renameMap (k := k) e₀ (tuplePoint (k := k) u) := by
          rw [← hgx, ← Scheme.Hom.comp_apply, hcomp]
          rfl
        rw [renameMap_tuplePoint] at hx'
        exact hx' ▸ hx
      · intro hu
        refine ⟨tuplePoint (k := k) (u ∘ e₀), hu, ?_⟩
        rw [renameMap_tuplePoint]
        congr 1
        funext i
        simp
    rw [Set.mem_preimage, renameMap_tuplePoint, hmem_img eB' w, hmem_img eB _]
    let v' := w ∘ eB'
    let zB' : (i : Fin m) → Fin (B'.hi i - B'.lo i).toNat → AlgebraicClosure k :=
      fun i j => v' (Fin.castAdd X.labels (Fin.castAdd (n * (N - l').toNat) (B'.idx i j)))
    let z' : Fin n → Fin (N - l').toNat → AlgebraicClosure k :=
      fun i j => v' (Fin.castAdd X.labels (Fin.natAdd B'.dim (finProdFinEquiv (i, j))))
    let ξ : Fin X.labels → AlgebraicClosure k :=
      fun i => v' (Fin.natAdd (B'.dim + n * (N - l').toNat) i)
    let zB : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → AlgebraicClosure k :=
      fun i j => zB' i ⟨j.1, by have := j.2; have := hhi i; rw [hlo]; omega⟩
    have hv' : jetCoordsB B' l' N zB' z' ξ = v' := jetCoordsB_surj B' l' N v'
    have hv : jetCoordsB B l' N zB z' ξ = (w ∘ liftRenameIdx (truncIdx B B' hlo hhi) d) ∘ eB := by
      funext u
      refine Fin.addCases (fun u₁ => ?_) (fun u₂ => ?_) u
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) u₁
        · simp only [jetCoordsB, Fin.append_left, Function.comp_apply, zB, zB', v']
          congr 1
          have ha : eB (Fin.castAdd X.labels (Fin.castAdd (n * (N - l').toNat) a)) =
              Fin.castAdd d a := by apply Fin.ext; simp [eB]
          rw [ha, liftRenameIdx, Fin.addCases_left]
          apply Fin.ext
          simp [eB', truncIdx]
        · simp only [jetCoordsB, Fin.append_left, Fin.append_right, Function.comp_apply, z', v']
          congr 1
          have hb : eB (Fin.castAdd X.labels (Fin.natAdd B.dim b)) =
              Fin.natAdd B.dim (Fin.castAdd X.labels b) := by
            apply Fin.ext; simp [eB]
          rw [hb, liftRenameIdx, Fin.addCases_right]
          apply Fin.ext
          simp only [eB', finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd,
            Prod.mk.eta, Equiv.apply_symm_apply]
      · simp only [jetCoordsB, Fin.append_right, Function.comp_apply, ξ, v']
        congr 1
        have hu₂ : eB (Fin.natAdd (B.dim + n * (N - l').toNat) u₂) =
            Fin.natAdd B.dim (Fin.natAdd (n * (N - l').toNat) u₂) := by
          apply Fin.ext; simp only [eB, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
        rw [hu₂, liftRenameIdx, Fin.addCases_right]
        apply Fin.ext
        simp only [eB', finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        omega
    change tuplePoint (k := k) v' ∈ L.coeffSetB X B' l' N γ r ↔ _
    rw [← hv', ← hv,
      (L.coeffSetB_spec X B' l' N γ r).2 _ E zB' z' ξ,
      (L.coeffSetB_spec X B l' N γ r).2 _ E zB z' ξ]
    let x := (jetPointB E B l' N γ zB z' ξ).1
    let y := (jetPointB E B' l' N γ zB' z' ξ).1 - x
    have hxy_eq : x + y = (jetPointB E B' l' N γ zB' z' ξ).1 := add_sub_cancel _ _
    have hy1 : ∀ i : Fin m, (L.vt ^ B.hi i).val ≤
        DiamondIntegral.Section2.vfValue (y (Fin.castAdd n i)) := by
      intro i
      rw [← E.vt_eq]
      simp only [y, x, jetPointB, Pi.sub_apply, Fin.append_left, jetTuple]
      have hsub := E.LF.vt_zpow_le_vfValue_sub_trunc (l := B.lo i) (H := B.hi i) (H' := B'.hi i)
        (B.lt i).le (hhi i) (fun j => zB' i ⟨j.1, by rw [hlo]; exact j.2⟩)
      have h1 : (∑ j : Fin (B'.hi i - B'.lo i).toNat,
            HahnSeries.single (B'.lo i + (j : ℤ)) (zB' i j)) =
          ∑ j : Fin (B'.hi i - B.lo i).toNat,
            HahnSeries.single (B.lo i + (j : ℤ)) (zB' i ⟨j.1, by rw [hlo]; exact j.2⟩) := by
        ext deg
        rw [coeff_sum_single, coeff_sum_single]
        have hloi : B'.lo i = B.lo i := congrFun hlo i
        by_cases h : B.lo i ≤ deg ∧ deg < B.lo i + ((B'.hi i - B.lo i).toNat : ℤ)
        · have h' : B'.lo i ≤ deg ∧ deg < B'.lo i + ((B'.hi i - B'.lo i).toNat : ℤ) := by
            rw [hloi]; exact h
          rw [dite_eq_left h', dite_eq_left h]
          congr 1; apply Fin.ext; simp [hloi]
        · have h' : ¬ (B'.lo i ≤ deg ∧ deg < B'.lo i + ((B'.hi i - B'.lo i).toNat : ℤ)) := by
            rw [hloi]; exact h
          rw [dite_eq_right h', dite_eq_right h]
      rw [h1]
      exact hsub
    have hy2 : ∀ i : Fin n, (L.vt ^ N).val ≤
        DiamondIntegral.Section2.vfValue (y (Fin.natAdd m i)) := by
      intro i
      have hy0 : y (Fin.natAdd m i) = 0 := by
        simp [y, x, jetPointB]
      rw [hy0]
      exact L.vt_zpow_le_vfValue_zero N
    have hcut := hX.2.2 x y (jetPointB E B l' N γ zB z' ξ).2 hy1 hy2
    have hp_eq : (x + y, (jetPointB E B l' N γ zB z' ξ).2) = jetPointB E B' l' N γ zB' z' ξ := by
      refine Prod.ext hxy_eq rfl
    rw [hp_eq] at hcut
    constructor
    · rintro ⟨h1, h2, hmem', hform'⟩
      have hmem : jetPointB E B l' N γ zB z' ξ ∈ X.carrier.carrier := hcut.1.mpr hmem'
      exact ⟨h1, h2, hmem, (hcut.2 hmem hmem').trans hform'⟩
    · rintro ⟨h1, h2, hmem, hform⟩
      have hmem' : jetPointB E B' l' N γ zB' z' ξ ∈ X.carrier.carrier := hcut.1.mp hmem
      exact ⟨h1, h2, hmem', (hcut.2 hmem hmem').symm.trans hform⟩
  exact K0.consClass_closedImmersion_image _ _ (𝟙 (Aff k (B'.dim + d)))
    (Category.id_comp _) (by simpa only [Scheme.Hom.id_base, TopCat.coe_id, Set.image_id] using hset_eq.symm)

/-- **Proposition 4.10 (1), change of the cutoff**: enlarging the cutoffs replaces `I_{f/D_A}` by its
pull-back along the truncation. -/
theorem relClass_change_H {m : ℕ} (R : Bounded.Rep (M := M) (L.S.base : Set M) m) (B B' : Box m)
    (hlo : B'.lo = B.lo) (hhi : ∀ i, B.hi i ≤ B'.hi i) (l' N : ℤ) (hR : L.WorksB R B l' N) :
    L.relClass R B' l' N = KR.pull (truncation B B' hlo hhi) (L.relClass R B l' N) := by
  have hobj : ∀ {n : ℕ} (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n)),
      L.IsCutoffB X B l' N →
      L.relClassObj X B' l' N = KR.pull (truncation B B' hlo hhi) (L.relClassObj X B l' N) := by
    intro n X hX
    rw [relClassObj, relClassObj,
      map_finsum (KR.pull (truncation B B' hlo hhi)) (L.relClassObj_support_finite X B l' N)]
    refine finsum_congr fun q => ?_
    rw [map_mul, KR.pull, KR.map_ι, KR.map_L]
    change _ = Kι _ false (K0.pull (truncation B B' hlo hhi)
      (K0.consClass (L.coeffProjB X B l' N q.1 q.2))) * _
    rw [L.pull_coeffProjB_truncation X B B' hlo hhi l' N hX q.1 q.2]
  simp only [relClass, map_sub, map_list_sum, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left fun X hX => hobj X.2 (hR X (List.mem_append_left _ hX))
  · congr 1
    refine List.map_congr_left fun X hX => hobj X.2 (hR X (List.mem_append_right _ hX))

private def zeroPadLiftAlg {m n r : ℕ} (B B' : Box m) (hhi : B'.hi = B.hi)
    (hlo : ∀ i, B'.lo i ≤ B.lo i) (l' N : ℤ) :
    MvPolynomial (Fin (B'.dim + n * (N - l').toNat + r)) k →ₐ[k]
      MvPolynomial (Fin (B.dim + n * (N - l').toNat + r)) k :=
  MvPolynomial.aeval <|
    Fin.addCases
      (Fin.addCases
        (fun u =>
          let p := finSigmaFinEquiv.symm u
          if h : B.lo p.1 ≤ B'.lo p.1 + (p.2 : ℤ) then
            MvPolynomial.X (Fin.castAdd r (Fin.castAdd (n * (N - l').toNat)
              (B.idx p.1 ⟨(B'.lo p.1 + (p.2 : ℤ) - B.lo p.1).toNat, by
                have h1 := p.2.2
                have h2 := hlo p.1
                have h3 : B'.hi p.1 = B.hi p.1 := congrFun hhi p.1
                omega⟩)))
          else 0)
        (fun b => MvPolynomial.X (Fin.castAdd r (Fin.natAdd B.dim b))))
      (fun u => MvPolynomial.X (Fin.natAdd (B.dim + n * (N - l').toNat) u))

private def zeroPadSecIdx {m n r : ℕ} (B B' : Box m) (hhi : B'.hi = B.hi)
    (hlo : ∀ i, B'.lo i ≤ B.lo i) (l' N : ℤ) :
    Fin (B.dim + n * (N - l').toNat + r) → Fin (B'.dim + n * (N - l').toNat + r) :=
  Fin.addCases
    (Fin.addCases
      (fun u =>
        let p := finSigmaFinEquiv.symm u
        Fin.castAdd r (Fin.castAdd (n * (N - l').toNat)
          (B'.idx p.1 ⟨(B.lo p.1 - B'.lo p.1).toNat + p.2.1, by
            have h1 := p.2.2
            have h2 := hlo p.1
            rw [hhi]
            omega⟩)))
      (fun b => Fin.castAdd r (Fin.natAdd B'.dim b)))
    (fun u => Fin.natAdd (B'.dim + n * (N - l').toNat) u)

omit [CharZero k] in
private theorem zeroPadLiftAlg_rename_sec {m n r : ℕ} (B B' : Box m) (hhi : B'.hi = B.hi)
    (hlo : ∀ i, B'.lo i ≤ B.lo i) (l' N : ℤ)
    (p : MvPolynomial (Fin (B.dim + n * (N - l').toNat + r)) k) :
    zeroPadLiftAlg (k := k) (n := n) (r := r) B B' hhi hlo l' N
      (MvPolynomial.rename (zeroPadSecIdx B B' hhi hlo l' N) p) = p := by
  have hcomp :
      (zeroPadLiftAlg (k := k) (n := n) (r := r) B B' hhi hlo l' N).comp
        (MvPolynomial.rename (zeroPadSecIdx B B' hhi hlo l' N)) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro u
    refine Fin.addCases (fun u₁ => ?_) (fun u₂ => ?_) u
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) u₁
      · simp only [AlgHom.comp_apply, MvPolynomial.rename_X, AlgHom.id_apply,
          zeroPadSecIdx, Fin.addCases_left, zeroPadLiftAlg, MvPolynomial.aeval_X,
          Box.idx]
        split_ifs with h
        · congr 3
          conv_rhs => rw [← Equiv.apply_symm_apply finSigmaFinEquiv a]
          congr 1
          refine Sigma.ext ?_ ?_
          · dsimp only
            rw [Equiv.symm_apply_apply finSigmaFinEquiv]
          · refine (Fin.heq_ext_iff ?_).mpr ?_
            · dsimp only
              rw [Equiv.symm_apply_apply finSigmaFinEquiv]
            · dsimp only
              rw [Equiv.symm_apply_apply finSigmaFinEquiv]
              dsimp only
              have := hlo (finSigmaFinEquiv.symm a).1
              omega
        · exfalso
          apply h
          rw [Equiv.symm_apply_apply finSigmaFinEquiv]
          dsimp only
          have := hlo (finSigmaFinEquiv.symm a).1
          omega
      · simp [zeroPadSecIdx, zeroPadLiftAlg]
    · simp [zeroPadSecIdx, zeroPadLiftAlg]
  exact DFunLike.congr_fun hcomp p

private theorem push_coeffProjB_zeroPadding {m n : ℕ}
    (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n)) (B B' : Box m)
    (hhi : B'.hi = B.hi) (hlo : ∀ i, B'.lo i ≤ B.lo i) (l' N : ℤ)
    (hX : L.IsCutoffB X B l' N) (γ : Fin X.labels → WithTop ℤ) (r : ℚ) :
    K0.consClass (e := false) (L.coeffProjB X B' l' N γ r) =
      K0.push (zeroPadding B B' hhi hlo) (K0.consClass (L.coeffProjB X B l' N γ r)) := by
  have hcomp : K0.push (zeroPadding B B' hhi hlo)
      (K0.consClass (e := false) (L.coeffProjB X B l' N γ r)) =
      K0.consClass ((L.coeffProjB X B l' N γ r).comp (zeroPadding B B' hhi hlo)) := by
    unfold K0.consClass
    rw [← K0.push_comp]
  rw [hcomp]
  symm
  let f : Aff k (B.dim + n * (N - l').toNat + X.labels) ⟶
      Aff k (B'.dim + n * (N - l').toNat + X.labels) :=
    Spec.map (CommRingCat.ofHom (zeroPadLiftAlg (k := k) (n := n) (r := X.labels) B B' hhi hlo l' N).toRingHom)
  have hf_closed : IsClosedImmersion f :=
    IsClosedImmersion.spec_of_surjective _ fun p =>
      ⟨MvPolynomial.rename (zeroPadSecIdx B B' hhi hlo l' N) p,
        zeroPadLiftAlg_rename_sec B B' hhi hlo l' N p⟩
  have hf_over : f ≫ (L.coeffProjB X B' l' N γ r).hom =
      ((L.coeffProjB X B l' N γ r).comp (zeroPadding B B' hhi hlo)).hom := by
    change f ≫ (L.coeffProjB X B' l' N γ r).hom =
      (L.coeffProjB X B l' N γ r).hom ≫ (zeroPadding B B' hhi hlo).hom
    dsimp only [f, coeffProjB, zeroPadding]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    change ((zeroPadLiftAlg (k := k) (n := n) (r := X.labels) B B' hhi hlo l' N).comp
        (MvPolynomial.rename fun i : Fin B'.dim =>
          Fin.castAdd X.labels (Fin.castAdd (n * (N - l').toNat) i))).toRingHom =
      ((MvPolynomial.rename fun i : Fin B.dim =>
          Fin.castAdd X.labels (Fin.castAdd (n * (N - l').toNat) i)).comp
        (zeroPadAlg (k := k) B B' hhi hlo)).toRingHom
    congr 1
    apply MvPolynomial.algHom_ext
    intro u
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, zeroPadLiftAlg, zeroPadAlg,
      MvPolynomial.aeval_X, Fin.addCases_left]
    split_ifs with h
    · simp only [MvPolynomial.rename_X]
    · simp only [map_zero]
  have hf_img : L.coeffSetB X B' l' N γ r = f '' L.coeffSetB X B l' N γ r := by
    have hcons : IsConstructible (f '' L.coeffSetB X B l' N γ r) := by
      have := aff_noetherianSpace k (B'.dim + n * (N - l').toNat + X.labels)
      exact IsConstructible.image_of_isClosedEmbedding hf_closed.isClosedEmbedding
        (fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _)
        (L.coeffSetB_spec X B l' N γ r).1
    obtain ⟨E⟩ := L.exists_ext_algebraicClosure
    apply constructible_eq_of_tuplePoints (k := k) (𝕂 := AlgebraicClosure k)
      (L.coeffSetB X B' l' N γ r) (f '' L.coeffSetB X B l' N γ r)
      (L.coeffSetB_spec X B' l' N γ r).1 hcons
    intro w
    let zB' : (i : Fin m) → Fin (B'.hi i - B'.lo i).toNat → AlgebraicClosure k :=
      fun i j => w (Fin.castAdd X.labels (Fin.castAdd (n * (N - l').toNat) (B'.idx i j)))
    let z' : Fin n → Fin (N - l').toNat → AlgebraicClosure k :=
      fun i j => w (Fin.castAdd X.labels (Fin.natAdd B'.dim (finProdFinEquiv (i, j))))
    let ξ : Fin X.labels → AlgebraicClosure k :=
      fun i => w (Fin.natAdd (B'.dim + n * (N - l').toNat) i)
    have hw : jetCoordsB B' l' N zB' z' ξ = w := jetCoordsB_surj B' l' N w
    rw [← hw]
    have hf_eval (zB : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → AlgebraicClosure k)
        (z'₀ : Fin n → Fin (N - l').toNat → AlgebraicClosure k)
        (ξ₀ : Fin X.labels → AlgebraicClosure k) :
        f (tuplePoint (k := k) (jetCoordsB B l' N zB z'₀ ξ₀)) =
          tuplePoint (k := k) (jetCoordsB B' l' N
            (fun i j =>
              if h : B.lo i ≤ B'.lo i + (j : ℤ) then
                zB i ⟨(B'.lo i + (j : ℤ) - B.lo i).toNat, by
                  have h1 := j.2; have h2 := hlo i; have h3 : B'.hi i = B.hi i := congrFun hhi i
                  omega⟩
              else 0)
            z'₀ ξ₀) := by
      dsimp only [f]
      rw [specMap_algHom_tuplePoint]
      congr 1
      funext u
      refine Fin.addCases (fun u₁ => ?_) (fun u₂ => ?_) u
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) u₁
        · simp only [zeroPadLiftAlg, MvPolynomial.aeval_X, Fin.addCases_left,
            jetCoordsB, Fin.append_left]
          split_ifs with h
          · simp only [MvPolynomial.aeval_X, Fin.append_left, Box.idx]
            rw [Equiv.symm_apply_apply finSigmaFinEquiv]
          · simp only [map_zero]
        · simp [zeroPadLiftAlg, jetCoordsB]
      · simp [zeroPadLiftAlg, jetCoordsB]
    have hcomp_sec : f ≫ renameMap (k := k) (zeroPadSecIdx B B' hhi hlo l' N) =
        𝟙 (Aff k (B.dim + n * (N - l').toNat + X.labels)) := by
      dsimp only [f]
      rw [renameMap, ← Spec.map_comp, ← Spec.map_id]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro p
      exact zeroPadLiftAlg_rename_sec B B' hhi hlo l' N p
    constructor
    · intro hmem'
      have hspec' := ((L.coeffSetB_spec X B' l' N γ r).2 _ E zB' z' ξ).mp hmem'
      have hzero : ∀ (i : Fin m) (j : Fin (B'.hi i - B'.lo i).toNat),
          B'.lo i + (j : ℤ) < B.lo i → zB' i j = 0 := by
        intro i j hj
        obtain ⟨_, _, hcar, _⟩ := hspec'
        have hval := (hX.2.1 _ hcar).1 i
        rw [← E.vt_eq] at hval
        simp only [jetPointB, Fin.append_left, jetTuple] at hval
        exact (E.LF.vt_zpow_le_vfValue_sum_iff (B'.lo i) (B.lo i) _ (zB' i)).mp hval j hj
      let zB : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → AlgebraicClosure k :=
        fun i j => zB' i ⟨(B.lo i - B'.lo i).toNat + j.1, by
          have := j.2; have := hlo i; have h3 : B'.hi i = B.hi i := congrFun hhi i; omega⟩
      have hpad_eq : (fun (i : Fin m) (j : Fin (B'.hi i - B'.lo i).toNat) =>
          if h : B.lo i ≤ B'.lo i + (j : ℤ) then
            zB i ⟨(B'.lo i + (j : ℤ) - B.lo i).toNat, by
              have h1 := j.2; have h2 := hlo i; have h3 : B'.hi i = B.hi i := congrFun hhi i; omega⟩
          else 0) = zB' := by
        funext i j
        split_ifs with h
        · dsimp only [zB]
          congr 1
          apply Fin.ext
          dsimp only
          have := hlo i
          omega
        · exact (hzero i j (not_le.mp h)).symm
      have hjet_eq : jetTuple E B zB = jetTuple E B' zB' := by
        funext i
        change E.LF.ι _ = E.LF.ι _
        congr 1
        have hp := sum_single_pad (l₀ := B'.lo i) (N₀ := B'.hi i) (l := B.lo i) (N := B.hi i)
          (hlo i) (by rw [hhi]) (zB i)
        rw [← hp]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hlt : B'.lo i + (j : ℤ) < B.hi i := by
          have := j.2; have h3 : B'.hi i = B.hi i := congrFun hhi i; omega
        by_cases h : B.lo i ≤ B'.lo i + (j : ℤ)
        · rw [dite_eq_left ⟨h, hlt⟩]
          dsimp only [zB]
          congr 1
          apply Fin.ext
          dsimp only
          have := hlo i
          omega
        · rw [dite_eq_right (fun hc => h hc.1)]
          exact (hzero i j (not_le.mp h)).symm
      have hjp_eq : jetPointB E B l' N γ zB z' ξ = jetPointB E B' l' N γ zB' z' ξ := by
        refine Prod.ext ?_ rfl
        simp [jetPointB, hjet_eq]
      refine ⟨tuplePoint (k := k) (jetCoordsB B l' N zB z' ξ), ?_, ?_⟩
      · rw [(L.coeffSetB_spec X B l' N γ r).2 _ E zB z' ξ, hjp_eq]
        exact hspec'
      · rw [hf_eval, hpad_eq]
    · rintro ⟨x, hx, hfx⟩
      have hzero : ∀ (i : Fin m) (j : Fin (B'.hi i - B'.lo i).toNat),
          B'.lo i + (j : ℤ) < B.lo i → zB' i j = 0 := by
        intro i j hj
        let u : Fin (B'.dim + n * (N - l').toNat + X.labels) :=
          Fin.castAdd X.labels (Fin.castAdd (n * (N - l').toNat) (B'.idx i j))
        have hval0 : zeroPadLiftAlg (k := k) (n := n) (r := X.labels) B B' hhi hlo l' N
            (MvPolynomial.X u) = 0 := by
          simp only [u, zeroPadLiftAlg, MvPolynomial.aeval_X, Fin.addCases_left, Box.idx]
          split_ifs with h
          · exfalso
            rw [Equiv.symm_apply_apply finSigmaFinEquiv] at h
            exact not_le.mpr hj h
          · rfl
        have hmem_ideal : MvPolynomial.X u ∈ (f x).asIdeal := by
          change zeroPadLiftAlg (k := k) (n := n) (r := X.labels) B B' hhi hlo l' N
            (MvPolynomial.X u) ∈ x.asIdeal
          rw [hval0]
          exact Ideal.zero_mem _
        rw [hfx] at hmem_ideal
        change MvPolynomial.aeval (jetCoordsB B' l' N zB' z' ξ) (MvPolynomial.X u) = 0 at hmem_ideal
        simp only [u, jetCoordsB, MvPolynomial.aeval_X, Fin.append_left, Box.idx] at hmem_ideal
        rw [Equiv.symm_apply_apply finSigmaFinEquiv] at hmem_ideal
        exact hmem_ideal
      let zB : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → AlgebraicClosure k :=
        fun i j => zB' i ⟨(B.lo i - B'.lo i).toNat + j.1, by
          have := j.2; have := hlo i; have h3 : B'.hi i = B.hi i := congrFun hhi i; omega⟩
      have hpad_eq : (fun (i : Fin m) (j : Fin (B'.hi i - B'.lo i).toNat) =>
          if h : B.lo i ≤ B'.lo i + (j : ℤ) then
            zB i ⟨(B'.lo i + (j : ℤ) - B.lo i).toNat, by
              have h1 := j.2; have h2 := hlo i; have h3 : B'.hi i = B.hi i := congrFun hhi i; omega⟩
          else 0) = zB' := by
        funext i j
        split_ifs with h
        · dsimp only [zB]
          congr 1
          apply Fin.ext
          dsimp only
          have := hlo i
          omega
        · exact (hzero i j (not_le.mp h)).symm
      have hfx' : f (tuplePoint (k := k) (jetCoordsB B l' N zB z' ξ)) = f x := by
        rw [hf_eval, hpad_eq, ← hfx]
      have hx_eq : x = tuplePoint (k := k) (jetCoordsB B l' N zB z' ξ) :=
        (hf_closed.isClosedEmbedding.injective hfx').symm
      rw [hx_eq] at hx
      have hspec := ((L.coeffSetB_spec X B l' N γ r).2 _ E zB z' ξ).mp hx
      have hjet_eq : jetTuple E B zB = jetTuple E B' zB' := by
        funext i
        change E.LF.ι _ = E.LF.ι _
        congr 1
        have hp := sum_single_pad (l₀ := B'.lo i) (N₀ := B'.hi i) (l := B.lo i) (N := B.hi i)
          (hlo i) (by rw [hhi]) (zB i)
        rw [← hp]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hlt : B'.lo i + (j : ℤ) < B.hi i := by
          have := j.2; have h3 : B'.hi i = B.hi i := congrFun hhi i; omega
        by_cases h : B.lo i ≤ B'.lo i + (j : ℤ)
        · rw [dite_eq_left ⟨h, hlt⟩]
          dsimp only [zB]
          congr 1
          apply Fin.ext
          dsimp only
          have := hlo i
          omega
        · rw [dite_eq_right (fun hc => h hc.1)]
          exact (hzero i j (not_le.mp h)).symm
      have hjp_eq : jetPointB E B l' N γ zB z' ξ = jetPointB E B' l' N γ zB' z' ξ := by
        refine Prod.ext ?_ rfl
        simp [jetPointB, hjet_eq]
      rw [(L.coeffSetB_spec X B' l' N γ r).2 _ E zB' z' ξ, ← hjp_eq]
      exact hspec
  exact K0.consClass_closedImmersion_image _ _ f hf_over hf_img

/-- **Proposition 4.10 (1), change of the box**: lowering the lower bounds replaces `I_{f/D_A}` by its
push-forward along the embedding of coefficient spaces. -/
theorem relClass_change_l {m : ℕ} (R : Bounded.Rep (M := M) (L.S.base : Set M) m) (B B' : Box m)
    (hhi : B'.hi = B.hi) (hlo : ∀ i, B'.lo i ≤ B.lo i) (l' N : ℤ) (hR : L.WorksB R B l' N) :
    L.relClass R B' l' N = KR.push (zeroPadding B B' hhi hlo) (L.relClass R B l' N) := by
  have hobj : ∀ {n : ℕ} (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n)),
      L.IsCutoffB X B l' N →
      L.relClassObj X B' l' N = KR.push (zeroPadding B B' hhi hlo) (L.relClassObj X B l' N) := by
    intro n X hX
    rw [relClassObj, relClassObj,
      map_finsum (KR.push (zeroPadding B B' hhi hlo)) (L.relClassObj_support_finite X B l' N)]
    refine finsum_congr fun q => ?_
    rw [KR.push_mul_L, L.push_coeffProjB_zeroPadding X B B' hhi hlo l' N hX q.1 q.2]
  simp only [relClass, map_sub, map_list_sum, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left fun X hX => hobj X.2 (hR X (List.mem_append_left _ hX))
  · congr 1
    refine List.map_congr_left fun X hX => hobj X.2 (hR X (List.mem_append_right _ hX))

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem IsCutoffB.to_isCutoff {m n : ℕ}
    {X : DiamondCategory.VFObject (L.S.base : Set M) (m + n)} {l H : ℤ} {hlH : l < H} {l' N : ℤ}
    (hX : L.IsCutoffB X (Box.const m l H hlH) l' N) :
    L.IsCutoff X (min l l') (max H N) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro q hq i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · exact ((L.vt_zpow_le_iff _ _).mpr (min_le_left l l')).trans ((hX.2.1 q hq).1 i₁)
    · exact ((L.vt_zpow_le_iff _ _).mpr (min_le_right l l')).trans ((hX.2.1 q hq).2 i₂)
  · intro x y s hy
    refine hX.2.2 x y s (fun i₁ => ?_) (fun i₂ => ?_)
    · exact ((L.vt_zpow_le_iff _ _).mpr (le_max_left H N)).trans (hy (Fin.castAdd n i₁))
    · exact ((L.vt_zpow_le_iff _ _).mpr (le_max_right H N)).trans (hy (Fin.natAdd m i₂))

private def freeEmbedAlg {m n r : ℕ} (l H : ℤ) (hlH : l < H) (l' N : ℤ) :
    let B := Box.const m l H hlH
    let l₀ := min l l'
    let N₀ := max H N
    let dB := B.dim + n * (N - l').toNat + r
    let dFree := m * (N₀ - H).toNat + n * (N₀ - N).toNat
    MvPolynomial (Fin ((m + n) * (N₀ - l₀).toNat + r)) k →ₐ[k]
      MvPolynomial (Fin (dB + dFree)) k :=
  let B := Box.const m l H hlH
  let l₀ := min l l'
  let N₀ := max H N
  let dB := B.dim + n * (N - l').toNat + r
  let dFree := m * (N₀ - H).toNat + n * (N₀ - N).toNat
  MvPolynomial.aeval <|
    Fin.addCases
      (fun u =>
        let p := finProdFinEquiv.symm u
        let deg : ℤ := l₀ + (p.2 : ℤ)
        Fin.addCases
          (fun i₁ =>
            if h1 : l ≤ deg ∧ deg < H then
              MvPolynomial.X (Fin.castAdd dFree (Fin.castAdd r (Fin.castAdd (n * (N - l').toNat)
                (B.idx i₁ ⟨(deg - l).toNat, by simp [B, Box.const]; omega⟩))))
            else if h2 : H ≤ deg ∧ deg < N₀ then
              MvPolynomial.X (Fin.natAdd dB (Fin.castAdd (n * (N₀ - N).toNat)
                (finProdFinEquiv (i₁, ⟨(deg - H).toNat, by omega⟩))))
            else 0)
          (fun i₂ =>
            if h1 : l' ≤ deg ∧ deg < N then
              MvPolynomial.X (Fin.castAdd dFree (Fin.castAdd r (Fin.natAdd B.dim
                (finProdFinEquiv (i₂, ⟨(deg - l').toNat, by omega⟩)))))
            else if h2 : N ≤ deg ∧ deg < N₀ then
              MvPolynomial.X (Fin.natAdd dB (Fin.natAdd (m * (N₀ - H).toNat)
                (finProdFinEquiv (i₂, ⟨(deg - N).toNat, by omega⟩))))
            else 0)
          p.1)
      (fun u => MvPolynomial.X (Fin.castAdd dFree (Fin.natAdd (B.dim + n * (N - l').toNat) u)))

private def freeSecIdx {m n r : ℕ} (l H : ℤ) (hlH : l < H) (l' N : ℤ) (hl'N : l' < N) :
    let B := Box.const m l H hlH
    let l₀ := min l l'
    let N₀ := max H N
    let dB := B.dim + n * (N - l').toNat + r
    let dFree := m * (N₀ - H).toNat + n * (N₀ - N).toNat
    Fin (dB + dFree) → Fin ((m + n) * (N₀ - l₀).toNat + r) :=
  let B := Box.const m l H hlH
  let l₀ := min l l'
  let N₀ := max H N
  Fin.addCases
    (Fin.addCases
      (Fin.addCases
        (fun a =>
          let p := finSigmaFinEquiv.symm a
          Fin.castAdd r (finProdFinEquiv (Fin.castAdd n p.1,
            ⟨(l - l₀).toNat + p.2.1, by
              have h := p.2.2
              simp [Box.const] at h
              omega⟩)))
        (fun b =>
          let p := finProdFinEquiv.symm b
          Fin.castAdd r (finProdFinEquiv (Fin.natAdd m p.1,
            ⟨(l' - l₀).toNat + p.2.1, by
              have h := p.2.2
              omega⟩))))
      (fun u => Fin.natAdd ((m + n) * (N₀ - l₀).toNat) u))
    (Fin.addCases
      (fun a =>
        let p := finProdFinEquiv.symm a
        Fin.castAdd r (finProdFinEquiv (Fin.castAdd n p.1,
          ⟨(H - l₀).toNat + p.2.1, by
            have h := p.2.2
            omega⟩)))
      (fun b =>
        let p := finProdFinEquiv.symm b
        Fin.castAdd r (finProdFinEquiv (Fin.natAdd m p.1,
          ⟨(N - l₀).toNat + p.2.1, by
            have h := p.2.2
            omega⟩))))

omit [CharZero k] in
private theorem freeEmbedAlg_rename_sec {m n r : ℕ} (l H : ℤ) (hlH : l < H) (l' N : ℤ)
    (hl'N : l' < N)
    (p : MvPolynomial (Fin ((Box.const m l H hlH).dim + n * (N - l').toNat + r +
      (m * (max H N - H).toNat + n * (max H N - N).toNat))) k) :
    freeEmbedAlg (k := k) (m := m) (n := n) (r := r) l H hlH l' N
      (MvPolynomial.rename (freeSecIdx l H hlH l' N hl'N) p) = p := by
  let B := Box.const m l H hlH
  let l₀ := min l l'
  let N₀ := max H N
  let dB := B.dim + n * (N - l').toNat + r
  let dFree := m * (N₀ - H).toNat + n * (N₀ - N).toNat
  have hcomp :
      (freeEmbedAlg (k := k) (m := m) (n := n) (r := r) l H hlH l' N).comp
        (MvPolynomial.rename (freeSecIdx l H hlH l' N hl'N)) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro u
    refine Fin.addCases (fun uB => ?_) (fun uF => ?_) u
    · refine Fin.addCases (fun uVF => ?_) (fun uRV => ?_) uB
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) uVF
        · simp only [AlgHom.comp_apply, MvPolynomial.rename_X, AlgHom.id_apply,
            freeSecIdx, Fin.addCases_left, freeEmbedAlg, MvPolynomial.aeval_X,
            Equiv.symm_apply_apply]
          have h1 : l ≤ l₀ + (((l - l₀).toNat + (finSigmaFinEquiv.symm a).2.1 : ℕ) : ℤ) ∧
              l₀ + (((l - l₀).toNat + (finSigmaFinEquiv.symm a).2.1 : ℕ) : ℤ) < H := by
            have ha := (finSigmaFinEquiv.symm a).2.2
            simp [Box.const] at ha
            omega
          rw [dite_eq_left h1]
          congr 4
          have hidx : (⟨(l₀ + (((l - l₀).toNat + (finSigmaFinEquiv.symm a).2.1 : ℕ) : ℤ) - l).toNat,
              by have ha := (finSigmaFinEquiv.symm a).2.2; simp [B, Box.const] at ha ⊢; omega⟩ :
              Fin (B.hi (finSigmaFinEquiv.symm a).1 - B.lo (finSigmaFinEquiv.symm a).1).toNat) =
              (finSigmaFinEquiv.symm a).2 := by
            apply Fin.ext; dsimp only [l₀]; omega
          rw [Box.idx, hidx]
          exact Equiv.apply_symm_apply finSigmaFinEquiv a
        · simp only [AlgHom.comp_apply, MvPolynomial.rename_X, AlgHom.id_apply,
            freeSecIdx, Fin.addCases_left, Fin.addCases_right, freeEmbedAlg, MvPolynomial.aeval_X,
            Equiv.symm_apply_apply]
          have h1 : l' ≤ l₀ + (((l' - l₀).toNat + (finProdFinEquiv.symm b).2.1 : ℕ) : ℤ) ∧
              l₀ + (((l' - l₀).toNat + (finProdFinEquiv.symm b).2.1 : ℕ) : ℤ) < N := by
            have hb := (finProdFinEquiv.symm b).2.2
            omega
          rw [dite_eq_left h1]
          congr 4
          have hidx : (⟨(l₀ + (((l' - l₀).toNat + (finProdFinEquiv.symm b).2.1 : ℕ) : ℤ) - l').toNat,
              by have hb := (finProdFinEquiv.symm b).2.2; omega⟩ : Fin (N - l').toNat) =
              (finProdFinEquiv.symm b).2 := by
            apply Fin.ext; dsimp only [l₀]; omega
          rw [hidx]
          exact Equiv.apply_symm_apply finProdFinEquiv b
      · simp [freeSecIdx, freeEmbedAlg]
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) uF
      · simp only [AlgHom.comp_apply, MvPolynomial.rename_X, AlgHom.id_apply,
          freeSecIdx, Fin.addCases_right, Fin.addCases_left, freeEmbedAlg, MvPolynomial.aeval_X,
          Equiv.symm_apply_apply]
        have hn1 : ¬ (l ≤ l₀ + (((H - l₀).toNat + (finProdFinEquiv.symm a).2.1 : ℕ) : ℤ) ∧
            l₀ + (((H - l₀).toNat + (finProdFinEquiv.symm a).2.1 : ℕ) : ℤ) < H) := by
          omega
        have h2 : H ≤ l₀ + (((H - l₀).toNat + (finProdFinEquiv.symm a).2.1 : ℕ) : ℤ) ∧
            l₀ + (((H - l₀).toNat + (finProdFinEquiv.symm a).2.1 : ℕ) : ℤ) < N₀ := by
          have ha := (finProdFinEquiv.symm a).2.2
          omega
        rw [dite_eq_right hn1, dite_eq_left h2]
        congr 3
        have hidx : (⟨(l₀ + (((H - l₀).toNat + (finProdFinEquiv.symm a).2.1 : ℕ) : ℤ) - H).toNat,
            by have ha := (finProdFinEquiv.symm a).2.2; omega⟩ : Fin (N₀ - H).toNat) =
            (finProdFinEquiv.symm a).2 := by
          apply Fin.ext; dsimp only [l₀]; omega
        rw [hidx]
        exact Equiv.apply_symm_apply finProdFinEquiv a
      · simp only [AlgHom.comp_apply, MvPolynomial.rename_X, AlgHom.id_apply,
          freeSecIdx, Fin.addCases_right, Fin.addCases_left, freeEmbedAlg, MvPolynomial.aeval_X,
          Equiv.symm_apply_apply]
        have hn1 : ¬ (l' ≤ l₀ + (((N - l₀).toNat + (finProdFinEquiv.symm b).2.1 : ℕ) : ℤ) ∧
            l₀ + (((N - l₀).toNat + (finProdFinEquiv.symm b).2.1 : ℕ) : ℤ) < N) := by
          omega
        have h2 : N ≤ l₀ + (((N - l₀).toNat + (finProdFinEquiv.symm b).2.1 : ℕ) : ℤ) ∧
            l₀ + (((N - l₀).toNat + (finProdFinEquiv.symm b).2.1 : ℕ) : ℤ) < N₀ := by
          have hb := (finProdFinEquiv.symm b).2.2
          omega
        rw [dite_eq_right hn1, dite_eq_left h2]
        congr 3
        have hidx : (⟨(l₀ + (((N - l₀).toNat + (finProdFinEquiv.symm b).2.1 : ℕ) : ℤ) - N).toNat,
            by have hb := (finProdFinEquiv.symm b).2.2; omega⟩ : Fin (N₀ - N).toNat) =
            (finProdFinEquiv.symm b).2 := by
          apply Fin.ext; dsimp only [l₀]; omega
        rw [hidx]
        exact Equiv.apply_symm_apply finProdFinEquiv b
  exact DFunLike.congr_fun hcomp p

private theorem coeffLocus_eq_L_pow_pi_coeffProjB {m n : ℕ}
    (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n))
    (l H : ℤ) (hlH : l < H) (l' N : ℤ) (hX : L.IsCutoffB X (Box.const m l H hlH) l' N)
    (γ : Fin X.labels → WithTop ℤ) (r : ℚ) :
    let B := Box.const m l H hlH
    let l₀ := min l l'
    let N₀ := max H N
    let dFree := m * (N₀ - H).toNat + n * (N₀ - N).toNat
    K0.consClass (e := false) (L.coeffLocus X l₀ N₀ γ r).toPt =
      K0.L (ConsSet.pt k) false ^ dFree * K0.pi _ (K0.consClass (L.coeffProjB X B l' N γ r)) := by
  intro B l₀ N₀ dFree
  let dB := B.dim + n * (N - l').toNat + X.labels
  let CB : ConsSet k := ⟨dB, L.coeffSetB X B l' N γ r, (L.coeffSetB_spec X B l' N γ r).1⟩
  let Cyl : ConsSet k :=
    ⟨dB + dFree, affProj (k := k) dB dFree ⁻¹' CB.carrier,
      isConstructible_preimage_specMap _ CB.isConstructible⟩
  rw [K0.pi_consClass (L.coeffProjB X B l' N γ r)]
  change K0.consClass (L.coeffLocus X l₀ N₀ γ r).toPt =
    K0.L (ConsSet.pt k) false ^ dFree * K0.consClass CB.toPt
  rw [← K0.consClass_cylinder CB dFree]
  let f : Aff k (dB + dFree) ⟶ Aff k ((m + n) * (N₀ - l₀).toNat + X.labels) :=
    Spec.map (CommRingCat.ofHom
      (freeEmbedAlg (k := k) (m := m) (n := n) (r := X.labels) l H hlH l' N).toRingHom)
  have hf_closed : IsClosedImmersion f :=
    IsClosedImmersion.spec_of_surjective _ fun p =>
      ⟨MvPolynomial.rename (freeSecIdx l H hlH l' N hX.1) p,
        freeEmbedAlg_rename_sec l H hlH l' N hX.1 p⟩
  have hf_over : f ≫ (L.coeffLocus X l₀ N₀ γ r).toPt.hom = Cyl.toPt.hom := by
    apply (cancel_mono (affStr k 0)).mp
    have h1 := (L.coeffLocus X l₀ N₀ γ r).toPt.over
    have h2 := Cyl.toPt.over
    rw [Category.assoc]
    have h3 : f ≫ affStr k ((m + n) * (N₀ - l₀).toNat + X.labels) = affStr k (dB + dFree) := by
      dsimp only [f]
      rw [affStr, affStr, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact (freeEmbedAlg (k := k) (m := m) (n := n) (r := X.labels) l H hlH l' N).commutes c
    exact ((congrArg (f ≫ ·) h1).trans h3).trans h2.symm
  have hf_img : (L.coeffLocus X l₀ N₀ γ r).carrier = f '' Cyl.carrier := by
    have hcons : IsConstructible (f '' Cyl.carrier) := by
      have := aff_noetherianSpace k ((m + n) * (N₀ - l₀).toNat + X.labels)
      exact IsConstructible.image_of_isClosedEmbedding hf_closed.isClosedEmbedding
        (fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _) Cyl.isConstructible
    obtain ⟨E⟩ := L.exists_ext_algebraicClosure
    apply constructible_eq_of_tuplePoints (k := k) (𝕂 := AlgebraicClosure k)
      (L.coeffLocus X l₀ N₀ γ r).carrier (f '' Cyl.carrier)
      (L.coeffLocus X l₀ N₀ γ r).isConstructible hcons
    intro w
    let Z : Fin (m + n) → Fin (N₀ - l₀).toNat → AlgebraicClosure k :=
      fun i j => w (Fin.castAdd X.labels (finProdFinEquiv (i, j)))
    let ξ : Fin X.labels → AlgebraicClosure k :=
      fun i => w (Fin.natAdd ((m + n) * (N₀ - l₀).toNat) i)
    have hw : jetCoords l₀ N₀ Z ξ = w := jetCoords_surj l₀ N₀ w
    rw [← hw]
    let zB : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → AlgebraicClosure k :=
      fun i j => Z (Fin.castAdd n i) ⟨(l - l₀).toNat + j.1, by
        have := j.2; simp [B, Box.const] at this; omega⟩
    let z' : Fin n → Fin (N - l').toNat → AlgebraicClosure k :=
      fun i j => Z (Fin.natAdd m i) ⟨(l' - l₀).toNat + j.1, by have := j.2; omega⟩
    let vFree : Fin dFree → AlgebraicClosure k :=
      Fin.addCases
        (fun a =>
          let p := finProdFinEquiv.symm a
          Z (Fin.castAdd n p.1) ⟨(H - l₀).toNat + p.2.1, by have := p.2.2; omega⟩)
        (fun b =>
          let p := finProdFinEquiv.symm b
          Z (Fin.natAdd m p.1) ⟨(N - l₀).toNat + p.2.1, by have := hX.1; have := p.2.2; omega⟩)
    let v : Fin (dB + dFree) → AlgebraicClosure k :=
      Fin.append (jetCoordsB B l' N zB z' ξ) vFree
    have hf_v (hZ1 : ∀ (i₁ : Fin m) (j : Fin (N₀ - l₀).toNat),
          l₀ + (j : ℤ) < l → Z (Fin.castAdd n i₁) j = 0)
        (hZ2 : ∀ (i₂ : Fin n) (j : Fin (N₀ - l₀).toNat),
          l₀ + (j : ℤ) < l' → Z (Fin.natAdd m i₂) j = 0) :
        f (tuplePoint (k := k) v) = tuplePoint (k := k) (jetCoords l₀ N₀ Z ξ) := by
      dsimp only [f]
      rw [specMap_algHom_tuplePoint]
      congr 1
      funext u
      refine Fin.addCases (fun u₁ => ?_) (fun u₂ => ?_) u
      · simp only [freeEmbedAlg, MvPolynomial.aeval_X, Fin.addCases_left, jetCoords, Fin.append_left]
        let p := finProdFinEquiv.symm u₁
        change MvPolynomial.aeval v (Fin.addCases _ _ p.1) = Z p.1 p.2
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) p.1
        · simp only [Fin.addCases_left]
          split_ifs with h1 h2
          · simp only [MvPolynomial.aeval_X, v, dB, dFree, B, l₀, N₀, Fin.append_left,
              jetCoordsB, Box.idx, zB]
            rw [Equiv.symm_apply_apply finSigmaFinEquiv]
            congr 1; apply Fin.ext; dsimp only [p, l₀, N₀] at *; omega
          · simp only [MvPolynomial.aeval_X, v, dB, dFree, B, l₀, N₀, Fin.append_right,
              vFree, Fin.addCases_left, Equiv.symm_apply_apply]
            congr 1; apply Fin.ext; dsimp only [p, l₀, N₀] at *; omega
          · simp only [map_zero]
            have hlt : l₀ + (p.2 : ℤ) < l := by
              have := p.2.2; dsimp only [p, l₀, N₀] at *; omega
            exact (hZ1 i₁ p.2 hlt).symm
        · simp only [Fin.addCases_right]
          split_ifs with h1 h2
          · simp only [MvPolynomial.aeval_X, v, dB, dFree, B, l₀, N₀, Fin.append_left,
              Fin.append_right, jetCoordsB, Equiv.symm_apply_apply, z']
            congr 1; apply Fin.ext; dsimp only [p, l₀, N₀] at *; omega
          · simp only [MvPolynomial.aeval_X, v, dB, dFree, B, l₀, N₀, Fin.append_right,
              vFree, Fin.addCases_right, Equiv.symm_apply_apply]
            congr 1; apply Fin.ext; have := hX.1; dsimp only [p, l₀, N₀] at *; omega
          · simp only [map_zero]
            have hlt : l₀ + (p.2 : ℤ) < l' := by
              have := hX.1; have := p.2.2; dsimp only [p, l₀, N₀] at *; omega
            exact (hZ2 i₂ p.2 hlt).symm
      · simp only [freeEmbedAlg, MvPolynomial.aeval_X, Fin.addCases_right, v, dB, dFree, B, l₀, N₀,
          Fin.append_left, Fin.append_right, jetCoords, jetCoordsB]
    have hcut_iff (hZ1 : ∀ (i₁ : Fin m) (j : Fin (N₀ - l₀).toNat),
          l₀ + (j : ℤ) < l → Z (Fin.castAdd n i₁) j = 0)
        (hZ2 : ∀ (i₂ : Fin n) (j : Fin (N₀ - l₀).toNat),
          l₀ + (j : ℤ) < l' → Z (Fin.natAdd m i₂) j = 0) :
        (∃ h : jetPoint E l₀ N₀ γ Z ξ ∈ X.carrier.carrier,
            gammaMapValue X.form ⟨_, h⟩ = E.LF.ratValue r) ↔
          (∃ h : jetPointB E B l' N γ zB z' ξ ∈ X.carrier.carrier,
            gammaMapValue X.form ⟨_, h⟩ = E.LF.ratValue r) := by
      let x := (jetPointB E B l' N γ zB z' ξ).1
      let y := (jetPoint E l₀ N₀ γ Z ξ).1 - x
      have hxy : x + y = (jetPoint E l₀ N₀ γ Z ξ).1 := add_sub_cancel _ _
      have hy1 : ∀ i₁ : Fin m, (L.vt ^ B.hi i₁).val ≤
          DiamondIntegral.Section2.vfValue (y (Fin.castAdd n i₁)) := by
        intro i₁
        rw [← E.vt_eq]
        simp only [y, x, Pi.sub_apply, jetPoint_fst, jetPointB, Fin.append_left, jetTuple]
        rw [← map_sub]
        have hdiff :
            (∑ j : Fin (N₀ - l₀).toNat,
              (HahnSeries.single (l₀ + (j : ℤ)) (Z (Fin.castAdd n i₁) j) : LaurentSeries (AlgebraicClosure k))) -
            (∑ j : Fin (B.hi i₁ - B.lo i₁).toNat,
              HahnSeries.single (B.lo i₁ + (j : ℤ)) (zB i₁ j)) =
            ∑ j : Fin (N₀ - l₀).toNat,
              HahnSeries.single (l₀ + (j : ℤ))
                (if l₀ + (j : ℤ) < H then 0 else Z (Fin.castAdd n i₁) j) := by
          ext deg
          rw [HahnSeries.coeff_sub, coeff_sum_single, coeff_sum_single, coeff_sum_single]
          by_cases h0 : l₀ ≤ deg ∧ deg < l₀ + ((N₀ - l₀).toNat : ℤ)
          · rw [dite_eq_left h0, dite_eq_left h0]
            by_cases h1 : B.lo i₁ ≤ deg ∧ deg < B.lo i₁ + ((B.hi i₁ - B.lo i₁).toNat : ℤ)
            · rw [dite_eq_left h1]
              have hltH : l₀ + (((deg - l₀).toNat : ℕ) : ℤ) < H := by
                simp [B, Box.const] at h1; omega
              rw [ite_eq_left hltH]
              have hzB_eq : zB i₁ ⟨(deg - B.lo i₁).toNat, by omega⟩ =
                  Z (Fin.castAdd n i₁) ⟨(deg - l₀).toNat, by omega⟩ := by
                dsimp only [zB]; congr 1; apply Fin.ext; simp [B, Box.const, l₀] at h1 ⊢; omega
              rw [hzB_eq, sub_self]
            · rw [dite_eq_right h1, sub_zero]
              by_cases hltH : l₀ + (((deg - l₀).toNat : ℕ) : ℤ) < H
              · rw [ite_eq_left hltH]
                exact hZ1 i₁ ⟨(deg - l₀).toNat, by omega⟩
                  (by dsimp only [B, Box.const, l₀] at h1 hltH ⊢; omega)
              · rw [ite_eq_right hltH]
          · have h1 : ¬ (B.lo i₁ ≤ deg ∧ deg < B.lo i₁ + ((B.hi i₁ - B.lo i₁).toNat : ℤ)) := by
              intro hc; apply h0; simp [B, Box.const] at hc; omega
            rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h0, sub_zero]
        rw [hdiff, E.LF.vt_zpow_le_vfValue_sum_iff]
        intro j hj
        change l₀ + (j : ℤ) < H at hj
        rw [ite_eq_left hj]
      have hy2 : ∀ i₂ : Fin n, (L.vt ^ N).val ≤
          DiamondIntegral.Section2.vfValue (y (Fin.natAdd m i₂)) := by
        intro i₂
        rw [← E.vt_eq]
        simp only [y, x, Pi.sub_apply, jetPoint_fst, jetPointB, Fin.append_right]
        rw [← map_sub]
        have hdiff :
            (∑ j : Fin (N₀ - l₀).toNat,
              (HahnSeries.single (l₀ + (j : ℤ)) (Z (Fin.natAdd m i₂) j) : LaurentSeries (AlgebraicClosure k))) -
            (∑ j : Fin (N - l').toNat,
              HahnSeries.single (l' + (j : ℤ)) (z' i₂ j)) =
            ∑ j : Fin (N₀ - l₀).toNat,
              HahnSeries.single (l₀ + (j : ℤ))
                (if l₀ + (j : ℤ) < N then 0 else Z (Fin.natAdd m i₂) j) := by
          ext deg
          rw [HahnSeries.coeff_sub, coeff_sum_single, coeff_sum_single, coeff_sum_single]
          by_cases h0 : l₀ ≤ deg ∧ deg < l₀ + ((N₀ - l₀).toNat : ℤ)
          · rw [dite_eq_left h0, dite_eq_left h0]
            by_cases h1 : l' ≤ deg ∧ deg < l' + ((N - l').toNat : ℤ)
            · rw [dite_eq_left h1]
              have hltN : l₀ + (((deg - l₀).toNat : ℕ) : ℤ) < N := by omega
              rw [ite_eq_left hltN]
              have hz'_eq : z' i₂ ⟨(deg - l').toNat, by omega⟩ =
                  Z (Fin.natAdd m i₂) ⟨(deg - l₀).toNat, by omega⟩ := by
                dsimp only [z']; congr 1; apply Fin.ext; dsimp only [l₀]; omega
              rw [hz'_eq, sub_self]
            · rw [dite_eq_right h1, sub_zero]
              by_cases hltN : l₀ + (((deg - l₀).toNat : ℕ) : ℤ) < N
              · rw [ite_eq_left hltN]
                exact hZ2 i₂ ⟨(deg - l₀).toNat, by omega⟩
                  (by dsimp only [l₀] at h1 hltN ⊢; omega)
              · rw [ite_eq_right hltN]
          · have h1 : ¬ (l' ≤ deg ∧ deg < l' + ((N - l').toNat : ℤ)) := by
              intro hc; apply h0; omega
            rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h0, sub_zero]
        rw [hdiff, E.LF.vt_zpow_le_vfValue_sum_iff]
        intro j hj
        rw [ite_eq_left hj]
      have hcut := hX.2.2 x y (jetPointB E B l' N γ zB z' ξ).2 hy1 hy2
      have hp_eq : (x + y, (jetPointB E B l' N γ zB z' ξ).2) = jetPoint E l₀ N₀ γ Z ξ :=
        Prod.ext hxy rfl
      rw [hp_eq] at hcut
      constructor
      · rintro ⟨hmem, hform⟩
        exact ⟨hcut.1.mpr hmem, (hcut.2 (hcut.1.mpr hmem) hmem).trans hform⟩
      · rintro ⟨hmem, hform⟩
        exact ⟨hcut.1.mp hmem, (hcut.2 hmem (hcut.1.mp hmem)).symm.trans hform⟩
    have hv_mem : tuplePoint (k := k) v ∈ Cyl.carrier ↔
        tuplePoint (k := k) (jetCoordsB B l' N zB z' ξ) ∈ L.coeffSetB X B l' N γ r := by
      change affProj (k := k) dB dFree (tuplePoint (k := k) v) ∈ L.coeffSetB X B l' N γ r ↔ _
      rw [affProj_tuplePoint]
      have hv_proj : (fun i : Fin dB => v (Fin.castAdd dFree i)) = jetCoordsB B l' N zB z' ξ := by
        funext i; simp [v]
      rw [hv_proj]
    constructor
    · intro hmem
      have hspec := ((L.coeffSet_spec X l₀ N₀ γ r).2 _ E Z ξ).mp hmem
      obtain ⟨h1, h2, hcar, hform⟩ := hspec
      have hZ1 : ∀ (i₁ : Fin m) (j : Fin (N₀ - l₀).toNat),
          l₀ + (j : ℤ) < l → Z (Fin.castAdd n i₁) j = 0 := by
        intro i₁ j hj
        have hval := (hX.2.1 _ hcar).1 i₁
        rw [← E.vt_eq] at hval
        exact (E.LF.vt_zpow_le_vfValue_sum_iff l₀ l _ (Z (Fin.castAdd n i₁))).mp hval j hj
      have hZ2 : ∀ (i₂ : Fin n) (j : Fin (N₀ - l₀).toNat),
          l₀ + (j : ℤ) < l' → Z (Fin.natAdd m i₂) j = 0 := by
        intro i₂ j hj
        have hval := (hX.2.1 _ hcar).2 i₂
        rw [← E.vt_eq] at hval
        exact (E.LF.vt_zpow_le_vfValue_sum_iff l₀ l' _ (Z (Fin.natAdd m i₂))).mp hval j hj
      refine ⟨tuplePoint (k := k) v, ?_, hf_v hZ1 hZ2⟩
      rw [hv_mem, (L.coeffSetB_spec X B l' N γ r).2 _ E zB z' ξ]
      exact ⟨h1, h2, (hcut_iff hZ1 hZ2).mp ⟨hcar, hform⟩⟩
    · rintro ⟨x, hx, hfx⟩
      have hZ1 : ∀ (i₁ : Fin m) (j : Fin (N₀ - l₀).toNat),
          l₀ + (j : ℤ) < l → Z (Fin.castAdd n i₁) j = 0 := by
        intro i₁ j hj
        let u : Fin ((m + n) * (N₀ - l₀).toNat + X.labels) :=
          Fin.castAdd X.labels (finProdFinEquiv (Fin.castAdd n i₁, j))
        have hval0 : freeEmbedAlg (k := k) (m := m) (n := n) (r := X.labels) l H hlH l' N
            (MvPolynomial.X u) = 0 := by
          dsimp only [u, l₀, N₀] at hj ⊢
          simp only [freeEmbedAlg, MvPolynomial.aeval_X, Fin.addCases_left]
          have hp1 : (finProdFinEquiv.symm (finProdFinEquiv (Fin.castAdd n i₁, j))).1 =
              Fin.castAdd n i₁ := congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _)
          have hp2 : (finProdFinEquiv.symm (finProdFinEquiv (Fin.castAdd n i₁, j))).2 = j :=
            congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _)
          rw [hp1, Fin.addCases_left]
          split_ifs with h1 h2
          · exfalso; rw [hp2] at h1; omega
          · exfalso; rw [hp2] at h2; omega
          · rfl
        have hmem_ideal : MvPolynomial.X u ∈ (f x).asIdeal := by
          change freeEmbedAlg (k := k) (m := m) (n := n) (r := X.labels) l H hlH l' N
            (MvPolynomial.X u) ∈ x.asIdeal
          rw [hval0]
          exact Ideal.zero_mem _
        rw [hfx] at hmem_ideal
        change MvPolynomial.aeval (jetCoords l₀ N₀ Z ξ) (MvPolynomial.X u) = 0 at hmem_ideal
        simp only [u, jetCoords, MvPolynomial.aeval_X, Fin.append_left,
          Equiv.symm_apply_apply] at hmem_ideal
        exact hmem_ideal
      have hZ2 : ∀ (i₂ : Fin n) (j : Fin (N₀ - l₀).toNat),
          l₀ + (j : ℤ) < l' → Z (Fin.natAdd m i₂) j = 0 := by
        intro i₂ j hj
        let u : Fin ((m + n) * (N₀ - l₀).toNat + X.labels) :=
          Fin.castAdd X.labels (finProdFinEquiv (Fin.natAdd m i₂, j))
        have hval0 : freeEmbedAlg (k := k) (m := m) (n := n) (r := X.labels) l H hlH l' N
            (MvPolynomial.X u) = 0 := by
          have := hX.1
          dsimp only [u, l₀, N₀] at hj ⊢
          simp only [freeEmbedAlg, MvPolynomial.aeval_X, Fin.addCases_left]
          have hp1 : (finProdFinEquiv.symm (finProdFinEquiv (Fin.natAdd m i₂, j))).1 =
              Fin.natAdd m i₂ := congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _)
          have hp2 : (finProdFinEquiv.symm (finProdFinEquiv (Fin.natAdd m i₂, j))).2 = j :=
            congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _)
          rw [hp1, Fin.addCases_right]
          split_ifs with h1 h2
          · exfalso; rw [hp2] at h1; omega
          · exfalso; rw [hp2] at h2; omega
          · rfl
        have hmem_ideal : MvPolynomial.X u ∈ (f x).asIdeal := by
          change freeEmbedAlg (k := k) (m := m) (n := n) (r := X.labels) l H hlH l' N
            (MvPolynomial.X u) ∈ x.asIdeal
          rw [hval0]
          exact Ideal.zero_mem _
        rw [hfx] at hmem_ideal
        change MvPolynomial.aeval (jetCoords l₀ N₀ Z ξ) (MvPolynomial.X u) = 0 at hmem_ideal
        simp only [u, jetCoords, MvPolynomial.aeval_X, Fin.append_left,
          Equiv.symm_apply_apply] at hmem_ideal
        exact hmem_ideal
      have hx_eq : x = tuplePoint (k := k) v :=
        (hf_closed.isClosedEmbedding.injective ((hf_v hZ1 hZ2).trans hfx.symm)).symm
      rw [hx_eq, hv_mem] at hx
      have hspec := ((L.coeffSetB_spec X B l' N γ r).2 _ E zB z' ξ).mp hx
      obtain ⟨h1, h2, hcar, hform⟩ := hspec
      change tuplePoint (k := k) (jetCoords l₀ N₀ Z ξ) ∈ L.coeffSet X l₀ N₀ γ r
      rw [(L.coeffSet_spec X l₀ N₀ γ r).2 _ E Z ξ]
      exact ⟨h1, h2, (hcut_iff hZ1 hZ2).mpr ⟨hcar, hform⟩⟩
  exact (K0.consClass_closedImmersion_image Cyl.toPt (L.coeffLocus X l₀ N₀ γ r).toPt f hf_over hf_img).symm

/-- **Proposition 4.10 (2) (Fubini).** `μ_K(∫_A f) = 𝕃^{m/2 - mH} π_!(I_{f/D_A})` for the box
`𝔠(0, l)^m` with the cutoff `H`. -/
theorem proposition_4_10_2 {m : ℕ} (R : Bounded.Rep (M := M) (L.S.base : Set M) m)
    (l H : ℤ) (hlH : l < H) (l' N : ℤ) (hR : L.WorksB R (Box.const m l H hlH) l' N) :
    L.muKRC (R.integral L.hc (ModelValueGroup M)) =
      KL _ false ((m : ℚ) / 2 - (m : ℚ) * H) *
        KR.pi _ (L.relClass R (Box.const m l H hlH) l' N) := by
  let B := Box.const m l H hlH
  have hobj : ∀ {n : ℕ} (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n)),
      L.IsCutoffB X B l' N →
      L.muKRC (Bounded.integral L.hc (ModelValueGroup M) X) =
        KL _ false ((m : ℚ) / 2 - (m : ℚ) * H) * KR.pi _ (L.relClassObj X B l' N) := by
    intro n X hX
    let l₀ := min l l'
    let N₀ := max H N
    let dFree := m * (N₀ - H).toNat + n * (N₀ - N).toNat
    rw [Bounded.integral, L.muKRC_toKRC, L.proposition_4_9 X l₀ N₀ hX.to_isCutoff,
      L.jetSum_eq_finsum_prod, relClassObj,
      map_finsum (KR.pi (coeffSpace (k := k) B)) (L.relClassObj_support_finite X B l' N)]
    have hsup : (Function.support fun p : (Fin X.labels → WithTop ℤ) × ℚ =>
        KR.pi (coeffSpace (k := k) B)
          (Kι _ false (K0.consClass (L.coeffProjB X B l' N p.1 p.2)) *
            KL _ false ((n : ℚ) / 2 - (n : ℚ) * N - p.2))).Finite := by
      refine (L.relClassObj_support_finite X B l' N).subset fun q hq => ?_
      intro h0
      apply hq
      dsimp only at h0 ⊢
      rw [h0, map_zero]
    change _ = AddMonoidHom.mulLeft (KL _ false ((m : ℚ) / 2 - (m : ℚ) * H)) _
    rw [map_finsum (AddMonoidHom.mulLeft (KL _ false ((m : ℚ) / 2 - (m : ℚ) * H))) hsup]
    refine finsum_congr fun q => ?_
    change _ = KL _ false ((m : ℚ) / 2 - (m : ℚ) * H) * _
    rw [L.coeffLocus_eq_L_pow_pi_coeffProjB X l H hlH l' N hX q.1 q.2,
      map_mul, KR.ι_L_pow, KR.pi_mul_L]
    have hdFree : (dFree : ℚ) = (m : ℚ) * ((N₀ : ℚ) - (H : ℚ)) + (n : ℚ) * ((N₀ : ℚ) - (N : ℚ)) := by
      have h1 : ((N₀ - H).toNat : ℤ) = N₀ - H := Int.toNat_of_nonneg (sub_nonneg.mpr (le_max_left H N))
      have h2 : ((N₀ - N).toNat : ℤ) = N₀ - N := Int.toNat_of_nonneg (sub_nonneg.mpr (le_max_right H N))
      have h1q : ((N₀ - H).toNat : ℚ) = (N₀ : ℚ) - (H : ℚ) := by exact_mod_cast h1
      have h2q : ((N₀ - N).toNat : ℚ) = (N₀ : ℚ) - (N : ℚ) := by exact_mod_cast h2
      dsimp only [dFree]
      push_cast
      rw [h1q, h2q]
    calc
      KL _ false (dFree : ℚ) *
          Kι _ false (K0.pi (coeffSpace (k := k) B) (K0.consClass (L.coeffProjB X B l' N q.1 q.2))) *
          KL _ false (((m + n : ℕ) : ℚ) / 2 - ((m + n : ℕ) : ℚ) * N₀ - q.2)
        = Kι _ false (K0.pi (coeffSpace (k := k) B) (K0.consClass (L.coeffProjB X B l' N q.1 q.2))) *
            (KL _ false (dFree : ℚ) *
              KL _ false (((m + n : ℕ) : ℚ) / 2 - ((m + n : ℕ) : ℚ) * N₀ - q.2)) := by ring
      _ = Kι _ false (K0.pi (coeffSpace (k := k) B) (K0.consClass (L.coeffProjB X B l' N q.1 q.2))) *
            KL _ false ((dFree : ℚ) + (((m + n : ℕ) : ℚ) / 2 - ((m + n : ℕ) : ℚ) * N₀ - q.2)) := by
          rw [KL, ← KR.L_add]
      _ = Kι _ false (K0.pi (coeffSpace (k := k) B) (K0.consClass (L.coeffProjB X B l' N q.1 q.2))) *
            KL _ false (((m : ℚ) / 2 - (m : ℚ) * H) + ((n : ℚ) / 2 - (n : ℚ) * N - q.2)) := by
          congr 2
          rw [hdFree]
          push_cast
          ring
      _ = KL _ false ((m : ℚ) / 2 - (m : ℚ) * H) *
            (Kι _ false (K0.pi (coeffSpace (k := k) B) (K0.consClass (L.coeffProjB X B l' N q.1 q.2))) *
              KL _ false ((n : ℚ) / 2 - (n : ℚ) * N - q.2)) := by
          rw [KL, KR.L_add]
          ring
  simp only [Bounded.Rep.integral, relClass, map_sub, map_list_sum, List.map_map, mul_sub]
  congr 1
  · change _ = AddMonoidHom.mulLeft (KL _ false ((m : ℚ) / 2 - (m : ℚ) * H)) _
    rw [map_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun X hX => hobj X.2 (hR X (List.mem_append_left _ hX))
  · change _ = AddMonoidHom.mulLeft (KL _ false ((m : ℚ) / 2 - (m : ℚ) * H)) _
    rw [map_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun X hX => hobj X.2 (hR X (List.mem_append_right _ hX))

end LaurentSetting

end SpecializingHK.PaperIII.Section4
