import SpecializingHK.PaperIII.Section4.FibreDetectionAux2
import SpecializingHK.PaperIII.Section4.Comparison

/-!
# Definable families from fibre formulas

A formula for a phase graph gives a definable family on any constructible locus on
which it is well formed. A formula giving a bijection on each fibre gives an
isomorphism of the corresponding families.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry Topology FirstOrder FirstOrder.Language

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] ParamModels.baseConstantsStructure
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

namespace FibreFormula

variable {N : Type}

private def base {m n : ℕ} (v : Fin (m + n) → N) : Fin m → N :=
  v ∘ Fin.castAdd n

private def coords {m n : ℕ} (v : Fin (m + n) → N) : Fin n → N :=
  v ∘ Fin.natAdd m

@[simp] private theorem base_append {m n : ℕ} (a : Fin m → N) (x : Fin n → N) :
    base (Fin.append a x) = a :=
  funext (Fin.append_left a x)

@[simp] private theorem coords_append {m n : ℕ} (a : Fin m → N) (x : Fin n → N) :
    coords (Fin.append a x) = x :=
  funext (Fin.append_right a x)

@[simp] private theorem append_base_coords {m n : ℕ} (v : Fin (m + n) → N) :
    Fin.append (base v) (coords v) = v := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

variable {k : Type} [Field k] [Field N] [Algebra k N] {D : ConsSet k} {e : Bool} {n d : ℕ}

private theorem fibre_kdef {m : ℕ} {ι σ : Type} (φ : FibreFormula k m ι)
    (a : Fin m → σ) (b : ι → σ) :
    KDef k {v : σ → N | φ.fibre (v ∘ a) (v ∘ b)} := by
  convert named_formula_kdef (k := k) (𝕂 := N) (φ.relabel (Sum.elim a b)) using 1
  ext v
  have h : v ∘ Sum.elim a b = Sum.elim (v ∘ a) (v ∘ b) := by
    funext i
    cases i <;> rfl
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel, h, fibre]

private def graphValue (φ : FibreFormula k D.dim (Fin (n + 1)))
    (a : Fin D.dim → N) (x : Fin n → N) : N :=
  if hx : ∃ z, φ.fibre a (Fin.snoc x z) then Classical.choose hx else 0

private theorem graphValue_spec (φ : FibreFormula k D.dim (Fin (n + 1)))
    (a : Fin D.dim → N) (x : Fin n → N) (hx : ∃ z, φ.fibre a (Fin.snoc x z)) :
    φ.fibre a (Fin.snoc x (graphValue φ a x)) := by
  rw [graphValue, dite_eq_left hx]
  exact Classical.choose_spec hx

private theorem graphValue_iff (φ : FibreFormula k D.dim (Fin (n + 1)))
    (a : Fin D.dim → N) (x : Fin n → N) (z : N) (hφ : φ.WellFormedAt e a) :
    φ.fibre a (Fin.snoc x z) ↔ (∃ t, φ.fibre a (Fin.snoc x t)) ∧ z = graphValue φ a x := by
  constructor
  · intro hz
    have hex : ∃ t, φ.fibre a (Fin.snoc x t) := ⟨z, hz⟩
    exact ⟨hex, hφ.unique x z _ hz (graphValue_spec φ a x hex)⟩
  · rintro ⟨hex, rfl⟩
    exact graphValue_spec φ a x hex

/-- A well-formed phase graph defines a family of phased sets over a constructible base piece. -/
def toDefOver (φ : FibreFormula k D.dim (Fin (n + 1))) (S : Set (Aff k D.dim))
    (hS : IsConstructible S) (hSD : S ⊆ D.carrier)
    (hφ : ∀ a : Fin D.dim → N, tuplePoint a ∈ S → φ.WellFormedAt e a) :
    DefOver N D e where
  n := n
  carrier := {v | tuplePoint (base v) ∈ S ∧ φ.carrier.fibre (base v) (coords v)}
  definable := by
    have hs := constructible_kdef (k := k) (𝕂 := N) S hS
    exact (hs.preimage_comp (Fin.castAdd n)).inter (fibre_kdef φ.carrier (Fin.castAdd n) (Fin.natAdd D.dim))
  liesOver := fun _ hv => hSD hv.1
  phase := fun v => graphValue φ (base v) (coords v)
  phase_definable := by
    let a := Fin.castSucc ∘ (Fin.castAdd n : Fin D.dim → Fin (D.dim + n))
    let x : Fin (n + 1) → Fin (D.dim + n + 1) :=
      Fin.lastCases (Fin.last (D.dim + n)) (Fin.castSucc ∘ Fin.natAdd D.dim)
    have ha (v : Fin (D.dim + n + 1) → N) : v ∘ a = base (Fin.init v) := rfl
    have hx (v : Fin (D.dim + n + 1) → N) :
        v ∘ x = Fin.snoc (coords (Fin.init v)) (v (Fin.last _)) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [x]
      · simp [x, coords, Fin.init]
    have hs := constructible_kdef (k := k) (𝕂 := N) S hS
    have h := (hs.preimage_comp a).inter (fibre_kdef φ a x)
    change KDef k {v : Fin (D.dim + n + 1) → N |
      tuplePoint (v ∘ a) ∈ S ∧ φ.fibre (v ∘ a) (v ∘ x)} at h
    convert h using 1
    ext v
    change ((tuplePoint (base (Fin.init v)) ∈ S ∧
        φ.carrier.fibre (base (Fin.init v)) (coords (Fin.init v))) ∧
        v (Fin.last _) = graphValue φ (base (Fin.init v)) (coords (Fin.init v))) ↔
      tuplePoint (v ∘ a) ∈ S ∧ φ.fibre (v ∘ a) (v ∘ x)
    rw [ha, hx, and_assoc]
    refine and_congr_right fun hv => ?_
    rw [fibre_carrier]
    exact (graphValue_iff φ _ _ _ (hφ _ hv)).symm
  phase_zero := by
    intro he v hv
    exact (hφ _ hv.1).zero he _ _ (graphValue_spec φ _ _ ((fibre_carrier _ _ _).mp hv.2))

/-- A tuple belongs to the family precisely when its base belongs to the piece and its fibre has
a phase value. -/
theorem mem_toDefOver_append (φ : FibreFormula k D.dim (Fin (n + 1))) (S : Set (Aff k D.dim))
    (hS : IsConstructible S) (hSD : S ⊆ D.carrier)
    (hφ : ∀ a : Fin D.dim → N, tuplePoint a ∈ S → φ.WellFormedAt e a)
    (a : Fin D.dim → N) (x : Fin n → N) :
    Fin.append a x ∈ (φ.toDefOver S hS hSD hφ).carrier ↔
      tuplePoint a ∈ S ∧ ∃ z, φ.fibre a (Fin.snoc x z) := by
  simp only [toDefOver, Set.mem_ofPred_eq, base_append, coords_append, fibre_carrier]

/-- At a point of the family the phase is the value specified by the phase graph. -/
theorem toDefOver_phase_eq (φ : FibreFormula k D.dim (Fin (n + 1))) (S : Set (Aff k D.dim))
    (hS : IsConstructible S) (hSD : S ⊆ D.carrier)
    (hφ : ∀ a : Fin D.dim → N, tuplePoint a ∈ S → φ.WellFormedAt e a)
    (a : Fin D.dim → N) (x : Fin n → N) (z : N) (ha : tuplePoint a ∈ S)
    (hz : φ.fibre a (Fin.snoc x z)) :
    (φ.toDefOver S hS hSD hφ).phase (Fin.append a x) = z := by
  have h := ((graphValue_iff φ a x z (hφ a ha)).mp hz).2.symm
  simpa only [toDefOver, base_append, coords_append] using h

variable [CharZero k] [CharZero N] [IsAlgClosed N]

/-- On tuples, the constructible graph of the family consists of the phase graph on the base piece. -/
theorem toDefOver_graphCarrier (φ : FibreFormula k D.dim (Fin (n + 1)))
    (S : Set (Aff k D.dim)) (hS : IsConstructible S) (hSD : S ⊆ D.carrier)
    (hφ : ∀ a : Fin D.dim → N, tuplePoint a ∈ S → φ.WellFormedAt e a)
    (a : Fin D.dim → N) (x : Fin n → N) (z : N) :
    tuplePoint (Fin.append a (Fin.snoc x z)) ∈ (φ.toDefOver S hS hSD hφ).graphCarrier ↔
      tuplePoint a ∈ S ∧ φ.fibre a (Fin.snoc x z) := by
  rw [Fin.append_snoc, (φ.toDefOver S hS hSD hφ).graphCarrier_spec.2]
  simp only [toDefOver, Fin.init_snoc, Set.mem_ofPred_eq, base_append,
    coords_append, fibre_carrier, and_assoc]
  refine and_congr_right fun ha => ?_
  change ((∃ t, φ.fibre a (Fin.snoc x t)) ∧
    Fin.snoc (α := fun _ => N) (Fin.append a x) z (Fin.last (D.dim + n)) = graphValue φ a x) ↔ _
  rw [Fin.snoc_last]
  exact (graphValue_iff φ a x z (hφ a ha)).symm

private def fibreEquiv (φ : FibreFormula k D.dim (Fin (n + 1)))
    (ψ : FibreFormula k D.dim (Fin (d + 1))) (R : FibreFormula k D.dim (Fin (n + d)))
    (a : Fin D.dim → N) (h : φ.IsIsoAt ψ R a) :
    {x : Fin n → N // ∃ z, φ.fibre a (Fin.snoc x z)} ≃
      {y : Fin d → N // ∃ z, ψ.fibre a (Fin.snoc y z)} := by
  let f (x : {x : Fin n → N // ∃ z, φ.fibre a (Fin.snoc x z)}) :
      {y : Fin d → N // ∃ z, ψ.fibre a (Fin.snoc y z)} :=
    ⟨(h.left x.1 x.2).choose, by
      obtain ⟨z, _, hz⟩ := h.phase _ _ (h.left x.1 x.2).choose_spec.1
      exact ⟨z, hz⟩⟩
  let g (y : {y : Fin d → N // ∃ z, ψ.fibre a (Fin.snoc y z)}) :
      {x : Fin n → N // ∃ z, φ.fibre a (Fin.snoc x z)} :=
    ⟨(h.right y.1 y.2).choose, by
      obtain ⟨z, hz, _⟩ := h.phase _ _ (h.right y.1 y.2).choose_spec.1
      exact ⟨z, hz⟩⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    exact ((h.right (f x).1 (f x).2).choose_spec.2 _ (h.left x.1 x.2).choose_spec.1).symm
  · intro y
    apply Subtype.ext
    exact ((h.left (g y).1 (g y).2).choose_spec.2 _ (h.right y.1 y.2).choose_spec.1).symm

omit [CharZero k] [CharZero N] [IsAlgClosed N] in
private theorem fibreEquiv_spec (φ : FibreFormula k D.dim (Fin (n + 1)))
    (ψ : FibreFormula k D.dim (Fin (d + 1))) (R : FibreFormula k D.dim (Fin (n + d)))
    (a : Fin D.dim → N) (h : φ.IsIsoAt ψ R a)
    (x : {x : Fin n → N // ∃ z, φ.fibre a (Fin.snoc x z)}) :
    R.fibre a (Fin.append x.1 (fibreEquiv φ ψ R a h x).1) :=
  (h.left x.1 x.2).choose_spec.1

private def familyEquiv (φ : FibreFormula k D.dim (Fin (n + 1))) (S : Set (Aff k D.dim))
    (hS : IsConstructible S) (hSD : S ⊆ D.carrier)
    (hφ : ∀ a : Fin D.dim → N, tuplePoint a ∈ S → φ.WellFormedAt e a) :
    (φ.toDefOver S hS hSD hφ).carrier ≃
      Σ a : {a : Fin D.dim → N // tuplePoint a ∈ S},
        {x : Fin n → N // ∃ z, φ.fibre a.1 (Fin.snoc x z)} where
  toFun v := ⟨⟨base v.1, v.2.1⟩, ⟨coords v.1, (fibre_carrier _ _ _).mp v.2.2⟩⟩
  invFun p := ⟨Fin.append p.1.1 p.2.1, (mem_toDefOver_append φ S hS hSD hφ _ _).mpr
    ⟨p.1.2, p.2.2⟩⟩
  left_inv v := Subtype.ext (append_base_coords v.1)
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨x, hx⟩⟩
    refine Sigma.ext (Subtype.ext (base_append a x)) ?_
    have hp : (fun u => ∃ z, φ.fibre (base (Fin.append a x)) (Fin.snoc u z)) =
        (fun u => ∃ z, φ.fibre a (Fin.snoc u z)) :=
      congrArg (fun b u => ∃ z, φ.fibre b (Fin.snoc u z)) (base_append a x)
    exact (Subtype.heq_iff_coe_eq fun u => Iff.of_eq (congrFun hp u)).mpr (coords_append a x)

omit [CharZero k] [CharZero N] [IsAlgClosed N] in
private theorem coordinateEq_kdef {ι σ : Type} [Finite ι] (l r : ι → σ) :
    KDef k {v : σ → N | v ∘ l = v ∘ r} := by
  let φ : (Language.ring[[k]]).Formula σ := Formula.iInf fun i : ι =>
    (Term.var (l i)).equal (Term.var (r i))
  convert named_formula_kdef (k := k) (𝕂 := N) φ using 1
  ext v
  simp [φ, Formula.realize_iInf, funext_iff]

/-- A phase-preserving fibrewise bijection given by a formula identifies the two families on the
base piece. -/
def toDefOver_iso (φ : FibreFormula k D.dim (Fin (n + 1)))
    (ψ : FibreFormula k D.dim (Fin (d + 1))) (R : FibreFormula k D.dim (Fin (n + d)))
    (S : Set (Aff k D.dim)) (hS : IsConstructible S) (hSD : S ⊆ D.carrier)
    (hφ : ∀ a : Fin D.dim → N, tuplePoint a ∈ S → φ.WellFormedAt e a)
    (hψ : ∀ a : Fin D.dim → N, tuplePoint a ∈ S → ψ.WellFormedAt e a)
    (hR : ∀ a : Fin D.dim → N, tuplePoint a ∈ S → φ.IsIsoAt ψ R a) :
    DefOver.Iso (φ.toDefOver S hS hSD hφ) (ψ.toDefOver S hS hSD hψ) := by
  let A := φ.toDefOver S hS hSD hφ
  let B := ψ.toDefOver S hS hSD hψ
  let F : A.carrier ≃ B.carrier := (familyEquiv φ S hS hSD hφ).trans
    ((Equiv.sigmaCongrRight fun a : {a : Fin D.dim → N // tuplePoint a ∈ S} =>
      fibreEquiv φ ψ R a.1 (hR a.1 a.2)).trans
      (familyEquiv ψ S hS hSD hψ).symm)
  have hF (v : A.carrier) : base (F v).1 = base v.1 ∧
      R.fibre (base v.1) (Fin.append (coords v.1) (coords (F v).1)) := by
    change base (Fin.append (base v.1) _) = base v.1 ∧
      R.fibre (base v.1) (Fin.append (coords v.1) (coords (Fin.append (base v.1) _)))
    rw [base_append, coords_append]
    exact ⟨rfl, fibreEquiv_spec φ ψ R _ _ _⟩
  refine ⟨F, ?_, fun v i => congrFun (hF v).1 i, ?_⟩
  · let m := D.dim
    let iL : Fin (m + n) → Fin (m + n + (m + d)) := Fin.castAdd (m + d)
    let iR : Fin (m + d) → Fin (m + n + (m + d)) := Fin.natAdd (m + n)
    let aL := iL ∘ (Fin.castAdd n : Fin m → Fin (m + n))
    let aR := iR ∘ (Fin.castAdd d : Fin m → Fin (m + d))
    let b : Fin (n + d) → Fin (m + n + (m + d)) :=
      Fin.append (iL ∘ Fin.natAdd m) (iR ∘ Fin.natAdd m)
    have hb (v : Fin (m + n + (m + d)) → N) :
        v ∘ b = Fin.append (coords (v ∘ iL)) (coords (v ∘ iR)) := by
      funext i
      refine Fin.addCases (fun l => ?_) (fun r => ?_) i
      · simp [b, coords, Function.comp_def, Fin.append_left]
      · simp [b, coords, Function.comp_def, Fin.append_right]
    have hs := (constructible_kdef (k := k) (𝕂 := N) S hS).preimage_comp aL
    have hrel := hs.inter ((coordinateEq_kdef (k := k) (N := N) aL aR).inter
      (fibre_kdef R aL b))
    change KDef k {w : Fin (m + n + (m + d)) → N |
      tuplePoint (w ∘ aL) ∈ S ∧ w ∘ aL = w ∘ aR ∧ R.fibre (w ∘ aL) (w ∘ b)} at hrel
    change KDef k {w : Fin (m + n + (m + d)) → N |
      ∃ v : A.carrier, w = Fin.append v.1 (F v).1}
    convert hrel using 1
    ext w
    let l := w ∘ iL
    let r := w ∘ iR
    change (∃ v : A.carrier, w = Fin.append v.1 (F v).1) ↔
      tuplePoint (base l) ∈ S ∧ base l = base r ∧ R.fibre (base l) (w ∘ b)
    rw [hb]
    constructor
    · rintro ⟨v, rfl⟩
      change tuplePoint (base (base (Fin.append v.1 (F v).1))) ∈ S ∧
        base (base (Fin.append v.1 (F v).1)) = base (coords (Fin.append v.1 (F v).1)) ∧
        R.fibre (base (base (Fin.append v.1 (F v).1)))
          (Fin.append (coords (base (Fin.append v.1 (F v).1)))
            (coords (coords (Fin.append v.1 (F v).1))))
      simp only [base_append, coords_append]
      exact ⟨v.2.1, (hF v).1.symm, (hF v).2⟩
    · rintro ⟨ha, hab, hxy⟩
      obtain ⟨z, hz, _⟩ := (hR _ ha).phase _ _ hxy
      let v : A.carrier := ⟨l, ha, (fibre_carrier _ _ _).mpr ⟨z, hz⟩⟩
      have hr : coords (F v).1 = coords r := by
        obtain ⟨u, _, hu⟩ := (hR _ ha).left (coords l) ⟨z, hz⟩
        exact (hu _ (hF v).2).trans (hu _ hxy).symm
      have heq : (F v).1 = r := by
        rw [← append_base_coords (F v).1, ← append_base_coords r, (hF v).1, hr]
        exact congrArg (fun a => Fin.append a (coords r)) hab
      exact ⟨v, by
        rw [heq]
        exact (append_base_coords w).symm⟩
  · intro v
    obtain ⟨z, hx, hy⟩ := (hR _ v.2.1).phase _ _ (hF v).2
    change graphValue ψ (base (F v).1) (coords (F v).1) =
      graphValue φ (base v.1) (coords v.1)
    rw [(hF v).1]
    exact ((graphValue_iff ψ _ _ _ (hψ _ v.2.1)).mp hy).2.symm.trans
      ((graphValue_iff φ _ _ _ (hφ _ v.2.1)).mp hx).2

end FibreFormula

end SpecializingHK.PaperIII.Section4
