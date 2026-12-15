import SpecializingHK.PaperIII.Section5.Ultraproduct

/-!
# Paper III, Section 5: embedding a substructure of a valued field into an ultraproduct

Let `(K, v)` be a valued field, regarded as the `L_RV`-structure `VFRV v = K ⊕ RV_∞(K)` (the
concrete structure of special-transformations). A subring `A ⊆ K` and a set `Q ⊆ RV_∞(K)` with the
closure properties of an `L_RV`-substructure determine a substructure of `VFRV v`. Ring homomorphisms
`φ_i : A → L_i` and maps `ρ_i : RV_∞(K) → RV_∞(L_i)` that are compatible with the symbols of `L_RV`
for `𝒰`-almost all `i` define an `L_RV`-embedding of this substructure into `L* = ∏_𝒰 L_i`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4
open ACVFQE.Models

namespace SpecializingHK.PaperIII.Section5

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
variable (L : ℕ → PointedLocalField) (𝒰 : Ultrafilter ℕ)

/-- Data for an embedding of a substructure of `VFRV v` into `L*`: the VF part `A`, the RV part `Q`,
the coordinate maps `φ_i`, `ρ_i`, the closure properties of `(A, Q)`, and the compatibilities with the
symbols of `L_RV`, each holding for `𝒰`-almost all `i`. -/
structure PartialEmbeddingData where
  A : Subring K
  Q : Set (RVCalc.RV v)
  φ : ∀ i, A →+* (L i).carrier
  ρ : ∀ i, RVCalc.RV v → RVCalc.RV (vL (L i).carrier)
  none_mem : (none : RVCalc.RV v) ∈ Q
  one_mem : (some 1 : RVCalc.RV v) ∈ Q
  rv_mem : ∀ x ∈ A, RVCalc.rv v x ∈ Q
  mul_mem : ∀ q ∈ Q, ∀ q' ∈ Q, RVCalc.rvMul v q q' ∈ Q
  inv_mem : ∀ q ∈ Q, q.map Inv.inv ∈ Q
  add_mem : ∀ q ∈ Q, ∀ q' ∈ Q, ConcreteValued.addResidue v q q' ∈ Q
  neg_mem : ∀ q ∈ Q, ConcreteValued.negResidue v q ∈ Q
  vf_inj : ∀ x y : A, x ≠ y → ∀ᶠ i in (𝒰 : Filter ℕ), φ i x ≠ φ i y
  rv_inj : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ∀ᶠ i in (𝒰 : Filter ℕ), ρ i q ≠ ρ i q'
  rv_map : ∀ x : A, ∀ᶠ i in (𝒰 : Filter ℕ),
    ρ i (RVCalc.rv v (x : K)) = RVCalc.rv (vL (L i).carrier) (φ i x)
  ρ_none : ∀ i, ρ i none = none
  ρ_one : ∀ᶠ i in (𝒰 : Filter ℕ), ρ i (some 1) = some 1
  ρ_mul : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ᶠ i in (𝒰 : Filter ℕ),
    ρ i (RVCalc.rvMul v q q') = RVCalc.rvMul (vL (L i).carrier) (ρ i q) (ρ i q')
  ρ_inv : ∀ q ∈ Q, ∀ᶠ i in (𝒰 : Filter ℕ), ρ i (q.map Inv.inv) = (ρ i q).map Inv.inv
  ρ_add : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ᶠ i in (𝒰 : Filter ℕ),
    ρ i (ConcreteValued.addResidue v q q') =
      ConcreteValued.addResidue (vL (L i).carrier) (ρ i q) (ρ i q')
  ρ_neg : ∀ q ∈ Q, ∀ᶠ i in (𝒰 : Filter ℕ),
    ρ i (ConcreteValued.negResidue v q) = ConcreteValued.negResidue (vL (L i).carrier) (ρ i q)
  ρ_units : ∀ q ∈ Q, ∀ᶠ i in (𝒰 : Filter ℕ),
    (RVCalc.vrv (vL (L i).carrier) (ρ i q) = 1 ↔ RVCalc.vrv v q = 1)
  ρ_le : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ᶠ i in (𝒰 : Filter ℕ),
    (RVCalc.vrv (vL (L i).carrier) (ρ i q') ≤ RVCalc.vrv (vL (L i).carrier) (ρ i q) ↔
      RVCalc.vrv v q' ≤ RVCalc.vrv v q)

namespace PartialEmbeddingData

variable {v L 𝒰}

open ConcreteValued (hasSort vfValue rvValue zeroOf functionValue)

private def carrierSet (D : PartialEmbeddingData v L 𝒰) : Set (VFRV v) :=
  {z | (∃ x ∈ D.A, z = Sum.inl x) ∨ (∃ q ∈ D.Q, z = Sum.inr q)}

private theorem inl_mem_carrierSet (D : PartialEmbeddingData v L 𝒰) (x : K) :
    Sum.inl x ∈ D.carrierSet ↔ x ∈ D.A := by
  simp [carrierSet]

private theorem inr_mem_carrierSet (D : PartialEmbeddingData v L 𝒰) (q : RVCalc.RV v) :
    Sum.inr q ∈ D.carrierSet ↔ q ∈ D.Q := by
  simp [carrierSet]

private theorem vfValue_mem (D : PartialEmbeddingData v L 𝒰) {z : VFRV v}
    (hz : z ∈ D.carrierSet) : vfValue v z ∈ D.A := by
  cases z with
  | inl x => exact (D.inl_mem_carrierSet x).mp hz
  | inr _ => exact D.A.zero_mem

private theorem rvValue_mem (D : PartialEmbeddingData v L 𝒰) {z : VFRV v}
    (hz : z ∈ D.carrierSet) : rvValue v z ∈ D.Q := by
  cases z with
  | inl _ => exact D.none_mem
  | inr q => exact (D.inr_mem_carrierSet q).mp hz

/-- The substructure of `VFRV v` with VF part `A` and RV part `Q`. -/
def substructure (D : PartialEmbeddingData v L 𝒰) : LRV.Substructure (VFRV v) where
  carrier := D.carrierSet
  fun_mem := by
    classical
    intro n f z hz
    change (if ∀ j, hasSort v (Fn.argSort f j) (z j) then functionValue v f z
      else zeroOf v (Fn.resSort f)) ∈ D.carrierSet
    split
    · have hvf j := D.vfValue_mem (hz j)
      have hrv j := D.rvValue_mem (hz j)
      cases f <;> simp only [functionValue, inl_mem_carrierSet, inr_mem_carrierSet]
      · exact D.A.zero_mem
      · exact D.A.one_mem
      · exact D.A.add_mem (hvf 0) (hvf 1)
      · exact D.A.neg_mem (hvf 0)
      · exact D.A.mul_mem (hvf 0) (hvf 1)
      · exact D.one_mem
      · exact D.none_mem
      · exact D.mul_mem _ (hrv 0) _ (hrv 1)
      · exact D.inv_mem _ (hrv 0)
      · exact D.add_mem _ (hrv 0) _ (hrv 1)
      · exact D.neg_mem _ (hrv 0)
      · exact D.rv_mem _ (hvf 0)
    · cases Fn.resSort f with
      | vf => exact (D.inl_mem_carrierSet 0).mpr D.A.zero_mem
      | rv => exact (D.inr_mem_carrierSet none).mpr D.none_mem

theorem mem_substructure (D : PartialEmbeddingData v L 𝒰) (z : VFRV v) :
    z ∈ D.substructure ↔ (∃ x ∈ D.A, z = Sum.inl x) ∨ (∃ q ∈ D.Q, z = Sum.inr q) := by
  rfl

private def vfPart (D : PartialEmbeddingData v L 𝒰) (z : D.substructure) : D.A :=
  ⟨vfValue v z, D.vfValue_mem z.property⟩

private def coordinate (D : PartialEmbeddingData v L 𝒰) (z : D.substructure) (i : ℕ) :
    (L i).K :=
  match z with
  | ⟨.inl x, hx⟩ => .inl (D.φ i ⟨x, (D.inl_mem_carrierSet x).mp hx⟩)
  | ⟨.inr q, _⟩ => .inr (D.ρ i q)

private theorem coordinate_inl (D : PartialEmbeddingData v L 𝒰) (z : D.substructure)
    (x : D.A) (h : (z : VFRV v) = Sum.inl (x : K)) (i : ℕ) :
    D.coordinate z i = Sum.inl (D.φ i x) := by
  rcases z with ⟨z, hz⟩
  change z = Sum.inl (x : K) at h
  subst z
  rfl

private theorem coordinate_inr (D : PartialEmbeddingData v L 𝒰) (z : D.substructure)
    (q : RVCalc.RV v) (h : (z : VFRV v) = Sum.inr q) (i : ℕ) :
    D.coordinate z i = Sum.inr (D.ρ i q) := by
  rcases z with ⟨z, hz⟩
  change z = Sum.inr q at h
  subst z
  rfl

private theorem hasSort_coordinate (D : PartialEmbeddingData v L 𝒰) (s : SortTag)
    (z : D.substructure) (i : ℕ) :
    hasSort (vL (L i).carrier) s (D.coordinate z i) ↔ hasSort v s z := by
  rcases z with ⟨x | q, hz⟩ <;> cases s <;> rfl

private theorem vfValue_coordinate (D : PartialEmbeddingData v L 𝒰) (z : D.substructure)
    (i : ℕ) : vfValue (vL (L i).carrier) (D.coordinate z i) = D.φ i (D.vfPart z) := by
  rcases z with ⟨x | q, hz⟩
  · rfl
  · exact (map_zero (D.φ i)).symm

private theorem rvValue_coordinate (D : PartialEmbeddingData v L 𝒰) (z : D.substructure)
    (i : ℕ) : rvValue (vL (L i).carrier) (D.coordinate z i) = D.ρ i (rvValue v z) := by
  rcases z with ⟨x | q, hz⟩
  · exact (D.ρ_none i).symm
  · rfl

private theorem eventually_coordinate_ne (D : PartialEmbeddingData v L 𝒰)
    {x y : D.substructure} (h : (x : VFRV v) ≠ (y : VFRV v)) :
    ∀ᶠ i in (𝒰 : Filter ℕ), D.coordinate x i ≠ D.coordinate y i := by
  rcases x with ⟨x | q, hx⟩ <;> rcases y with ⟨y | r, hy⟩
  · let a : D.A := ⟨x, (D.inl_mem_carrierSet x).mp hx⟩
    let b : D.A := ⟨y, (D.inl_mem_carrierSet y).mp hy⟩
    have hab : a ≠ b := fun e => h (congrArg (fun t : D.A => Sum.inl (t : K)) e)
    exact (D.vf_inj a b hab).mono fun _ hi e => hi (Sum.inl.inj e)
  · exact Filter.Eventually.of_forall fun _ e => Sum.inl_ne_inr e
  · exact Filter.Eventually.of_forall fun _ e => Sum.inr_ne_inl e
  · exact (D.rv_inj q ((D.inr_mem_carrierSet q).mp hx) r
      ((D.inr_mem_carrierSet r).mp hy) (fun e => h (congrArg Sum.inr e))).mono
        fun _ hi e => hi (Sum.inr.inj e)

private theorem coordinate_functionValue (D : PartialEmbeddingData v L 𝒰) {n : ℕ}
    (f : Fn n) (z : Fin n → D.substructure) (w : D.substructure)
    (hw : (w : VFRV v) = functionValue v f (fun j => z j)) :
    ∀ᶠ i in (𝒰 : Filter ℕ), D.coordinate w i =
      functionValue (vL (L i).carrier) f (fun j => D.coordinate (z j) i) := by
  have hrv j := D.rvValue_mem (z j).property
  cases f <;> simp only [functionValue, vfValue_coordinate, rvValue_coordinate]
  · exact Filter.Eventually.of_forall fun i =>
      (D.coordinate_inl w 0 hw i).trans (congrArg Sum.inl (map_zero (D.φ i)))
  · exact Filter.Eventually.of_forall fun i =>
      (D.coordinate_inl w 1 hw i).trans (congrArg Sum.inl (map_one (D.φ i)))
  · exact Filter.Eventually.of_forall fun i =>
      (D.coordinate_inl w (D.vfPart (z 0) + D.vfPart (z 1)) hw i).trans
        (congrArg Sum.inl (map_add (D.φ i) _ _))
  · exact Filter.Eventually.of_forall fun i =>
      (D.coordinate_inl w (-D.vfPart (z 0)) hw i).trans (congrArg Sum.inl (map_neg (D.φ i) _))
  · exact Filter.Eventually.of_forall fun i =>
      (D.coordinate_inl w (D.vfPart (z 0) * D.vfPart (z 1)) hw i).trans
        (congrArg Sum.inl (map_mul (D.φ i) _ _))
  · exact D.ρ_one.mono fun i hi => (D.coordinate_inr w _ hw i).trans (congrArg Sum.inr hi)
  · exact Filter.Eventually.of_forall fun i =>
      (D.coordinate_inr w none hw i).trans (congrArg Sum.inr (D.ρ_none i))
  · exact (D.ρ_mul _ (hrv 0) _ (hrv 1)).mono fun i hi =>
      (D.coordinate_inr w _ hw i).trans (congrArg Sum.inr hi)
  · exact (D.ρ_inv _ (hrv 0)).mono fun i hi =>
      (D.coordinate_inr w _ hw i).trans (congrArg Sum.inr hi)
  · exact (D.ρ_add _ (hrv 0) _ (hrv 1)).mono fun i hi =>
      (D.coordinate_inr w _ hw i).trans (congrArg Sum.inr hi)
  · exact (D.ρ_neg _ (hrv 0)).mono fun i hi =>
      (D.coordinate_inr w _ hw i).trans (congrArg Sum.inr hi)
  · exact (D.rv_map (D.vfPart (z 0))).mono fun i hi =>
      (D.coordinate_inr w _ hw i).trans (congrArg Sum.inr hi)

private theorem coordinate_funMap (D : PartialEmbeddingData v L 𝒰) {n : ℕ}
    (f : Fn n) (z : Fin n → D.substructure) :
    ∀ᶠ i in (𝒰 : Filter ℕ), D.coordinate (Structure.funMap (L := LRV) f z) i =
      Structure.funMap (L := LRV) f (fun j => D.coordinate (z j) i) := by
  classical
  let w := Structure.funMap (L := LRV) f z
  change ∀ᶠ i in (𝒰 : Filter ℕ), D.coordinate w i =
    if ∀ j, hasSort (vL (L i).carrier) (Fn.argSort f j) (D.coordinate (z j) i) then
      functionValue (vL (L i).carrier) f (fun j => D.coordinate (z j) i)
    else zeroOf (vL (L i).carrier) (Fn.resSort f)
  have hw : (w : VFRV v) = (if ∀ j, hasSort v (Fn.argSort f j) (z j) then
      functionValue v f (fun j => z j) else zeroOf v (Fn.resSort f)) := rfl
  simp only [hasSort_coordinate]
  by_cases hs : ∀ j, hasSort v (Fn.argSort f j) (z j)
  · rw [ite_eq_left hs] at hw
    exact (D.coordinate_functionValue f z w hw).mono fun i hi => by
      rwa [ite_eq_left hs]
  · rw [ite_eq_right hs] at hw
    apply Filter.Eventually.of_forall
    intro i
    rw [ite_eq_right hs]
    generalize Fn.resSort f = s at hw ⊢
    cases s with
    | vf => exact (D.coordinate_inl w 0 hw i).trans (congrArg Sum.inl (map_zero (D.φ i)))
    | rv => exact (D.coordinate_inr w none hw i).trans (congrArg Sum.inr (D.ρ_none i))

private theorem coordinate_relMap (D : PartialEmbeddingData v L 𝒰) {n : ℕ}
    (r : Rel n) (z : Fin n → D.substructure) :
    ∀ᶠ i in (𝒰 : Filter ℕ),
      Structure.RelMap (L := LRV) r (fun j => D.coordinate (z j) i) ↔
        Structure.RelMap (L := LRV) r z := by
  have hrv j := D.rvValue_mem (z j).property
  cases r with
  | memVF => exact Filter.Eventually.of_forall fun i => D.hasSort_coordinate .vf (z 0) i
  | memRV => exact Filter.Eventually.of_forall fun i => D.hasSort_coordinate .rv (z 0) i
  | memUnits =>
    refine (D.ρ_units _ (hrv 0)).mono fun i hi => ?_
    exact and_congr (D.hasSort_coordinate .rv (z 0) i) (by rwa [rvValue_coordinate])
  | rvLe =>
    refine (D.ρ_le _ (hrv 0) _ (hrv 1)).mono fun i hi => ?_
    exact and_congr (forall_congr' fun j => D.hasSort_coordinate .rv (z j) i)
      (by simpa only [rvValue_coordinate] using hi)

/-- The embedding of the substructure into `L*`: `x ↦ (φ_i x)_i` on `A`, `q ↦ (ρ_i q)_i` on `Q`. -/
def embedding (D : PartialEmbeddingData v L 𝒰) : D.substructure ↪[LRV] Lstar L 𝒰 where
  toFun z := (D.coordinate z : Lstar L 𝒰)
  inj' := by
    intro x y h
    apply Subtype.ext
    by_contra hne
    have heq : ∀ᶠ i in (𝒰 : Filter ℕ), D.coordinate x i = D.coordinate y i := Quotient.exact h
    obtain ⟨_, heq', hne'⟩ := (heq.and (D.eventually_coordinate_ne hne)).exists
    exact hne' heq'
  map_fun' := by
    intro n f z
    change (D.coordinate (Structure.funMap (L := LRV) f z) : Lstar L 𝒰) =
      Structure.funMap (L := LRV) f (fun j => (D.coordinate (z j) : Lstar L 𝒰))
    rw [Ultraproduct.funMap_cast]
    exact Quotient.sound (D.coordinate_funMap f z)
  map_rel' := by
    intro n r z
    refine (relMap_quotient_mk' ((𝒰 : Filter ℕ).productSetoid (fun i => (L i).K)) r
      (fun j => D.coordinate (z j))).trans ?_
    exact (Filter.eventually_congr (D.coordinate_relMap r z)).trans Filter.eventually_const

theorem embedding_inl (D : PartialEmbeddingData v L 𝒰) (x : D.A) (hx : (Sum.inl (x : K) : VFRV v) ∈ D.substructure) :
    D.embedding ⟨Sum.inl (x : K), hx⟩ =
      ((fun i => (Sum.inl (D.φ i x) : (L i).K) : ∀ i, (L i).K) :
        (𝒰 : Filter ℕ).Product (fun i => (L i).K)) := by
  rfl

theorem embedding_inr (D : PartialEmbeddingData v L 𝒰) (q : RVCalc.RV v) (hq : (Sum.inr q : VFRV v) ∈ D.substructure) :
    D.embedding ⟨Sum.inr q, hq⟩ =
      ((fun i => (Sum.inr (D.ρ i q) : (L i).K) : ∀ i, (L i).K) :
        (𝒰 : Filter ℕ).Product (fun i => (L i).K)) := by
  rfl

end PartialEmbeddingData

end SpecializingHK.PaperIII.Section5
