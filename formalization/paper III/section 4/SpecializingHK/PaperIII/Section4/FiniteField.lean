import SpecializingHK.PaperIII.Section4.Presentation
import SpecializingHK.PaperIII.Section4.KRings
import SpecializingHK.PaperIII.Section4.FibreDetectionAux3
import SpecializingHK.PaperIII.Section4.FiniteFieldAux1
import SpecializingHK.PaperIII.Section4.FiniteFieldAux2
import SpecializingHK.PaperIII.Section4.FiniteFieldAux3
import SpecializingHK.PaperIII.Section4.FiniteFieldAux5
import SpecializingHK.PaperIII.Section4.FiniteFieldAux6
import Mathlib.Algebra.Group.AddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic

/-!
# §4.5: finite-field realizations `T_{q,ψ}`

A class in `𝐊^exp_D`, for `D = 𝔸^d_k` an affine space over `k`, is realized over finite fields
through a **model** over a subring `R ⊆ k` (the paper takes `R` finitely generated over `ℤ`):

* `LCPiece R n`: a locally closed piece `{f_1 = ⋯ = f_r = 0, g ≠ 0} ⊆ 𝔸^n` with coefficients in `R`;
* `PresModel R d`: a constructible subset `Z ⊆ 𝔸^{d+N}`, a finite union of such pieces, mapping to
  `𝔸^d` by the first `d` coordinates, with a phase polynomial `g` with coefficients in `R`; its class
  `[Z_k → 𝔸^d_k, g]` (`PresModel.cls`);
* `ExpModel R d`: a finite formal combination `∑_i c_i 𝕃^{r_i} [Z_i, g_i]`, `c_i ∈ ℤ`, `r_i ∈ ℚ`,
  with its class in `𝐊^exp_{𝔸^d}` (`ExpModel.cls`).

For a ring homomorphism `φ : R → 𝔽` to a finite field with `q` elements, a nontrivial additive
character `ψ` of `𝔽` and `y ∈ 𝔽^d`,

  `T_{q,ψ}([Z, g])(y) = ∑_{x ∈ Z_y(𝔽)} ψ(g(y, x))`, `T_{q,ψ}(𝕃^r) = q^r` (positive real roots).

* `ExpModel.T_eq_of_cls_eq`: an equality in `𝐊^exp_{𝔸^d}` is witnessed over `R` after enlarging
  `R` by finitely many elements and inverting one nonzero element, so the two realizations agree for
  every `φ` that does not kill that element and every nontrivial `ψ`.
* `ExpModel.exists_model`: every class has a model over a finitely generated subring.
* On models, `T_{q,ψ}` is additive and multiplicative (`T_add`, `T_mul`), kills the relation
  `[Y × 𝔸^1, g ∘ pr_1 + pr_2] = 0` (`T_timesLine`), takes `*` to complex conjugation (`T_star`),
  and takes the push-forward `π_!` to a point to the sum over `𝔸^d(𝔽)` (`T_pi`).
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry Topology

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] [CharZero k]

/-- A **locally closed piece** `{f_1 = ⋯ = f_r = 0, g ≠ 0} ⊆ 𝔸^n` with coefficients in `R`. -/
structure LCPiece (R : Subring k) (n : ℕ) where
  /-- the equations `f_i` -/
  eqs : List (MvPolynomial (Fin n) R)
  /-- the inequation `g` -/
  neq : MvPolynomial (Fin n) R

/-- A **model over `R`** of a variety with exponential over `𝔸^d`: a finite union of locally closed
pieces in `𝔸^{d+N}`, over `𝔸^d` by the first `d` coordinates, with a phase polynomial. -/
structure PresModel (R : Subring k) (d : ℕ) where
  /-- the number of fibre coordinates -/
  N : ℕ
  /-- the pieces -/
  pieces : List (LCPiece R (d + N))
  /-- the phase -/
  phase : MvPolynomial (Fin (d + N)) R

/-- A **model over `R`** of an element of `𝐊^exp_{𝔸^d}`: `∑_i c_i 𝕃^{r_i} [Z_i, g_i]`. -/
structure ExpModel (R : Subring k) (d : ℕ) where
  /-- the terms `(c_i, r_i, (Z_i, g_i))` -/
  terms : List (ℤ × ℚ × PresModel R d)

/-- `R` enlarged by finitely many elements of `k`. -/
def Subring.extend (R : Subring k) (s : Finset k) : Subring k := Subring.closure ((R : Set k) ∪ s)

theorem Subring.le_extend (R : Subring k) (s : Finset k) : R ≤ Subring.extend R s :=
  fun _ hx => Subring.subset_closure (Or.inl hx)

private theorem exists_list_map {A B : Type*} (f : A → B) (as : List A) (P : B → Prop) :
    (∃ b ∈ as.map f, P b) ↔ ∃ a ∈ as, P (f a) := by
  simp_rw [List.mem_map]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨f a, ⟨a, ha, rfl⟩, h⟩⟩

private theorem exists_list_flatMap {A B : Type*} (f : A → List B) (as : List A) (P : B → Prop) :
    (∃ b ∈ as.flatMap f, P b) ↔ ∃ a ∈ as, ∃ b ∈ f a, P b := by
  simp_rw [List.mem_flatMap]
  exact ⟨fun ⟨b, ⟨a, ha, hab⟩, h⟩ => ⟨a, ha, b, hab, h⟩,
    fun ⟨a, ha, b, hab, h⟩ => ⟨b, ⟨a, ha, hab⟩, h⟩⟩

namespace PresModel

variable {R : Subring k} {d : ℕ}

/-- The scheme points of `𝔸^{d+N}_k` in `Z_k`. -/
def carrier (P : PresModel R d) : Set (Aff k (d + P.N)) :=
  {x | ∃ c ∈ P.pieces, (∀ f ∈ c.eqs, MvPolynomial.map R.subtype f ∈ x.asIdeal) ∧
    MvPolynomial.map R.subtype c.neq ∉ x.asIdeal}

theorem isConstructible_carrier (P : PresModel R d) : IsConstructible P.carrier := by
  classical
  let piece (c : LCPiece R (d + P.N)) :
      PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin (d + P.N)) k) :=
    ⟨MvPolynomial.map R.subtype c.neq, c.eqs.length,
      fun i => MvPolynomial.map R.subtype (c.eqs.get i)⟩
  let data : PrimeSpectrum.ConstructibleSetData (MvPolynomial (Fin (d + P.N)) k) :=
    P.pieces.toFinset.image piece
  apply PrimeSpectrum.exists_constructibleSetData_iff.mp
  refine ⟨data, ?_⟩
  ext x
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus,
    Set.range_subset_iff, Set.singleton_subset_iff, carrier, List.forall_mem_iff_get]
  constructor
  · rintro ⟨b, hb, hx⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨c, List.mem_toFinset.mp hc, hx⟩
  · rintro ⟨c, hc, hx⟩
    exact ⟨piece c, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hc), hx⟩

/-- The constructible presentation `[Z_k → 𝔸^d_k, g]`. -/
def toConsPres (P : PresModel R d) : ConsPres (ConsSet.univ k d) true where
  N := P.N
  Z := P.carrier
  isConstructible := P.isConstructible_carrier
  liesOver := fun _ _ => Set.mem_univ _
  phase := MvPolynomial.map R.subtype P.phase
  phase_zero := fun h => absurd h (by simp)

/-- The class `[Z_k → 𝔸^d_k, g] ∈ K_0^exp(Var_{𝔸^d})`. -/
def cls (P : PresModel R d) : K0ExpVar (ConsSet.univ k d) := P.toConsPres.cls

private theorem exists_models_for_presentations {ι : Type} [Fintype ι]
    (P : ι → ConsPres (ConsSet.univ k d) true) :
    ∃ (s : Finset k) (Q : ι → PresModel (Subring.closure (s : Set k)) d),
      ∀ i, (Q i).toConsPres = P i := by
  classical
  choose data hdata using fun i =>
    (PrimeSpectrum.exists_constructibleSetData_iff (R := MvPolynomial (Fin (d + (P i).N)) k)
      (s := ((P i).Z : Set (PrimeSpectrum (MvPolynomial (Fin (d + (P i).N)) k))))).mpr
      (P i).isConstructible
  let polynomials (i : ι) : Finset (MvPolynomial (Fin (d + (P i).N)) k) :=
    insert (P i).phase ((data i).biUnion fun b => insert b.f (Finset.univ.image b.g))
  let s : Finset k := Finset.univ.biUnion fun i => (polynomials i).biUnion MvPolynomial.coeffs
  let S : Subring k := Subring.closure (s : Set k)
  have lift (i : ι) (p : MvPolynomial (Fin (d + (P i).N)) k) (hp : p ∈ polynomials i) :
      ∃ q, MvPolynomial.map S.subtype q = p := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    refine ⟨⟨a, Subring.subset_closure ?_⟩, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨p, hp, ha⟩⟩
  choose lower hlower using lift
  let piece (i : ι) (b : data i) : LCPiece S (d + (P i).N) :=
    ⟨List.ofFn fun j : Fin b.1.n =>
      lower i (b.1.g j) (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨b.1, b.2, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)),
      lower i b.1.f (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨b.1, b.2, Finset.mem_insert_self _ _⟩))⟩
  let model (i : ι) : PresModel S d :=
    ⟨(P i).N, (data i).attach.toList.map (piece i),
      lower i (P i).phase (Finset.mem_insert_self _ _)⟩
  refine ⟨s, model, fun i => ?_⟩
  have hcarrier : (model i).carrier = (P i).Z := by
    rw [← hdata i]
    ext x
    have hmem (z : PrimeSpectrum (MvPolynomial (Fin (d + (P i).N)) k)) :
        z ∈ (data i).toSet ↔
        ∃ b ∈ data i, (∀ j : Fin b.n, b.g j ∈ z.asIdeal) ∧ b.f ∉ z.asIdeal := by
      simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion, exists_prop,
        PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus,
        Set.range_subset_iff, Set.singleton_subset_iff]
      rfl
    change x ∈ (model i).carrier ↔
      (x : PrimeSpectrum (MvPolynomial (Fin (d + (P i).N)) k)) ∈ (data i).toSet
    refine Iff.trans ?_ (hmem x).symm
    have hpiece (z : PrimeSpectrum (MvPolynomial (Fin (d + (P i).N)) k)) (b : data i) :
        ((∀ f ∈ (piece i b).eqs, MvPolynomial.map S.subtype f ∈ z.asIdeal) ∧
          MvPolynomial.map S.subtype (piece i b).neq ∉ z.asIdeal) ↔
        (∀ j : Fin b.1.n, b.1.g j ∈ z.asIdeal) ∧ b.1.f ∉ z.asIdeal := by
      simp only [piece, List.forall_mem_ofFn_iff, hlower]
    constructor
    · rintro ⟨c, hc, hx⟩
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
      exact ⟨b.1, b.2, (hpiece x b).mp hx⟩
    · rintro ⟨b, hb, hx⟩
      exact ⟨piece i ⟨b, hb⟩, List.mem_map_of_mem (Finset.mem_toList.mpr
        (Finset.mem_attach _ _)), (hpiece x ⟨b, hb⟩).mpr hx⟩
  have hphase : MvPolynomial.map S.subtype (model i).phase = (P i).phase :=
    hlower _ _ _
  calc
    (model i).toConsPres =
        ⟨(P i).N, (P i).Z, (P i).isConstructible, (P i).liesOver,
          (P i).phase, (P i).phase_zero⟩ := by
      unfold toConsPres
      congr
    _ = P i := rfl

variable {F : Type} [Field F] [Fintype F]

/-- The points `Z(𝔽) ⊆ 𝔽^{d+N}` for `φ : R → 𝔽`. -/
def points (φ : R →+* F) (P : PresModel R d) : Set (Fin (d + P.N) → F) :=
  {z | ∃ c ∈ P.pieces, (∀ f ∈ c.eqs, MvPolynomial.eval₂ φ z f = 0) ∧
    MvPolynomial.eval₂ φ z c.neq ≠ 0}

/-- **`T_{q,ψ}([Z, g])(y) = ∑_{x ∈ Z_y(𝔽)} ψ(g(y, x))`.** -/
noncomputable def T (φ : R →+* F) (ψ : AddChar F ℂ) (P : PresModel R d) (y : Fin d → F) : ℂ := by
  classical
  exact ∑ x : Fin P.N → F,
    if Fin.append y x ∈ P.points φ then ψ (MvPolynomial.eval₂ φ (Fin.append y x) P.phase) else 0

/-- The coordinates of `𝔸^{d+N}` inside `𝔸^{d+(N+N')}` (the first factor of the fibre product). -/
def leftCoord (d N N' : ℕ) (i : Fin (d + N)) : Fin (d + (N + N')) :=
  Fin.castLE (by omega) i

/-- The coordinates of `𝔸^{d+N'}` inside `𝔸^{d+(N+N')}` (the second factor of the fibre product):
the base coordinates are shared, the fibre coordinates are shifted by `N`. -/
def rightCoord (d N N' : ℕ) (i : Fin (d + N')) : Fin (d + (N + N')) :=
  if h : (i : ℕ) < d then ⟨i, by omega⟩ else ⟨i + N, by omega⟩

/-- The fibre product `Z ×_{𝔸^d} Z'` with the phase `g ∘ pr_1 + g' ∘ pr_2`. -/
def fibreProd (P Q : PresModel R d) : PresModel R d where
  N := P.N + Q.N
  pieces := P.pieces.flatMap fun c => Q.pieces.map fun c' =>
    ⟨c.eqs.map (MvPolynomial.rename (leftCoord d P.N Q.N)) ++
        c'.eqs.map (MvPolynomial.rename (rightCoord d P.N Q.N)),
      MvPolynomial.rename (leftCoord d P.N Q.N) c.neq *
        MvPolynomial.rename (rightCoord d P.N Q.N) c'.neq⟩
  phase := MvPolynomial.rename (leftCoord d P.N Q.N) P.phase +
    MvPolynomial.rename (rightCoord d P.N Q.N) Q.phase

omit [Field F] [Fintype F] in
private theorem append_leftCoord (y : Fin d → F) {n m : ℕ} (x : Fin n → F)
    (x' : Fin m → F) :
    Fin.append y (Fin.append x x') ∘ PresModel.leftCoord d n m = Fin.append y x := by
  funext i
  have hi : Fin.cast (Nat.add_assoc d n m) (Fin.castAdd m i) = PresModel.leftCoord d n m i :=
    Fin.ext rfl
  have h := congrArg (fun z => z (Fin.castAdd m i)) (Fin.append_assoc y x x')
  simpa only [Function.comp_apply, hi, Fin.append_left] using h.symm

omit [Field F] [Fintype F] in
private theorem append_rightCoord (y : Fin d → F) {n m : ℕ} (x : Fin n → F)
    (x' : Fin m → F) :
    Fin.append y (Fin.append x x') ∘ PresModel.rightCoord d n m = Fin.append y x' := by
  funext i
  cases i using Fin.addCases with
  | left j =>
    have h : PresModel.rightCoord d n m (Fin.castAdd m j) = Fin.castAdd (n + m) j := by
      simp only [PresModel.rightCoord, Fin.val_castAdd, j.isLt, ↓reduceDIte]
      rfl
    simp only [Function.comp_apply, h, Fin.append_left]
  | right j =>
    have h : PresModel.rightCoord d n m (Fin.natAdd d j) = Fin.natAdd d (Fin.natAdd n j) := by
      simp only [PresModel.rightCoord, Fin.val_natAdd, show ¬ d + (j : ℕ) < d by omega,
        ↓reduceDIte]
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    simp only [Function.comp_apply, h, Fin.append_right]

omit [CharZero k] [Fintype F] in
private theorem points_fibreProd (φ : R →+* F) (P Q : PresModel R d)
    (y : Fin d → F) (x : Fin P.N → F) (x' : Fin Q.N → F) :
    Fin.append y (Fin.append x x') ∈ (P.fibreProd Q).points φ ↔
      Fin.append y x ∈ P.points φ ∧ Fin.append y x' ∈ Q.points φ := by
  change (∃ c ∈ (P.pieces.flatMap fun c => Q.pieces.map fun c' =>
    (⟨c.eqs.map (MvPolynomial.rename (PresModel.leftCoord d P.N Q.N)) ++
        c'.eqs.map (MvPolynomial.rename (PresModel.rightCoord d P.N Q.N)),
      MvPolynomial.rename (PresModel.leftCoord d P.N Q.N) c.neq *
        MvPolynomial.rename (PresModel.rightCoord d P.N Q.N) c'.neq⟩ :
        LCPiece R (d + (P.N + Q.N)))),
    (∀ f ∈ c.eqs, MvPolynomial.eval₂ φ (Fin.append y (Fin.append x x')) f = 0) ∧
      MvPolynomial.eval₂ φ (Fin.append y (Fin.append x x')) c.neq ≠ 0) ↔
    (∃ c ∈ P.pieces, (∀ f ∈ c.eqs, MvPolynomial.eval₂ φ (Fin.append y x) f = 0) ∧
      MvPolynomial.eval₂ φ (Fin.append y x) c.neq ≠ 0) ∧
    (∃ c ∈ Q.pieces, (∀ f ∈ c.eqs, MvPolynomial.eval₂ φ (Fin.append y x') f = 0) ∧
      MvPolynomial.eval₂ φ (Fin.append y x') c.neq ≠ 0)
  simp only [exists_list_flatMap, exists_list_map, List.forall_mem_append, List.forall_mem_map,
    MvPolynomial.eval₂_rename, append_leftCoord, append_rightCoord, MvPolynomial.eval₂_mul,
    mul_ne_zero_iff]
  constructor
  · rintro ⟨c, hc, c', hc', ⟨hEq, hEq'⟩, hNe, hNe'⟩
    exact ⟨⟨c, hc, hEq, hNe⟩, ⟨c', hc', hEq', hNe'⟩⟩
  · rintro ⟨⟨c, hc, hEq, hNe⟩, ⟨c', hc', hEq', hNe'⟩⟩
    exact ⟨c, hc, c', hc', ⟨hEq, hEq'⟩, hNe, hNe'⟩

omit [CharZero k] in
/-- The realization of the fibre product is the product of the two exponential sums. -/
theorem T_fibreProd (φ : R →+* F) (ψ : AddChar F ℂ) (P Q : PresModel R d)
    (y : Fin d → F) : (P.fibreProd Q).T φ ψ y = P.T φ ψ y * Q.T φ ψ y := by
  classical
  let a (x : Fin P.N → F) : ℂ :=
    if Fin.append y x ∈ P.points φ then ψ (MvPolynomial.eval₂ φ (Fin.append y x) P.phase) else 0
  let b (x : Fin Q.N → F) : ℂ :=
    if Fin.append y x ∈ Q.points φ then ψ (MvPolynomial.eval₂ φ (Fin.append y x) Q.phase) else 0
  calc
    _ = ∑ p : (Fin P.N → F) × (Fin Q.N → F), a p.1 * b p.2 := by
      symm
      apply Fintype.sum_equiv (Fin.appendEquiv P.N Q.N)
      rintro ⟨x, x'⟩
      change a x * b x' = (if Fin.append y (Fin.append x x') ∈ (P.fibreProd Q).points φ then
        ψ (MvPolynomial.eval₂ φ (Fin.append y (Fin.append x x')) (P.fibreProd Q).phase) else 0)
      have h := points_fibreProd φ P Q y x x'
      refine Eq.trans ?_ (if_congr h.symm rfl rfl)
      simp only [a, b, PresModel.fibreProd, MvPolynomial.eval₂_add, MvPolynomial.eval₂_rename,
        append_leftCoord, append_rightCoord, AddChar.map_add_eq_mul]
      split <;> split <;> simp_all
    _ = _ := by
      change _ = (∑ x, a x) * ∑ x, b x
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

section Formula

open FirstOrder FirstOrder.Language FirstOrder.Ring

/-- The phase graph of a model, expressed using its equations and its polynomial over the
coefficient subring. -/
def modelPhaseFormula (P : PresModel R d) : FibreFormula k d (Fin (P.N + 1)) :=
  SpecializingHK.PaperIII.Section4.modelPhaseFormula (d := d) (n := P.N)
    (P.pieces.map fun c => (c.eqs, c.neq)) P.phase

/-- The phase formula together with the constructible presentation that it describes. -/
def formulaPresentation (P : PresModel R d) : FormulaPresentation (ConsSet.univ k d) :=
  ⟨P.toConsPres, P.modelPhaseFormula⟩

omit [CharZero k] in
/-- The model formula evaluates its equations and phase using the given ring homomorphism. -/
theorem fibre_modelPhaseFormula {M : Type} [Field M] [CompatibleRing M]
    [(Language.ring[[k]]).Structure M] [(Language.ring.lhomWithConstants k).IsExpansionOn M]
    (P : PresModel R d) (φ : R →+* M)
    (hc : ∀ a : R, (Language.ring.con (a : k) : M) = φ a)
    (a : Fin d → M) (v : Fin P.N → M) (z : M) :
    P.modelPhaseFormula.fibre a (Fin.snoc v z) ↔
      Fin.append a v ∈ P.points φ ∧ z = P.phase.eval₂ φ (Fin.append a v) := by
  change P.modelPhaseFormula.Realize _ ↔ _
  rw [modelPhaseFormula, realize_modelPhaseFormula _ _ φ hc]
  simp only [points, Set.mem_ofPred_eq]
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨b, hb, hp⟩
    obtain ⟨piece, hp', rfl⟩ := List.mem_map.mp hb
    exact ⟨piece, hp', hp⟩
  · rintro ⟨piece, hp', hp⟩
    exact ⟨_, List.mem_map_of_mem hp', hp⟩

/-- The model formula agrees with the phase graph of the associated constructible presentation. -/
theorem modelPhaseFormula_agrees {M : Type} [Field M] [Algebra k M] [CompatibleRing M]
    [(Language.ring[[k]]).Structure M] [(Language.ring.lhomWithConstants k).IsExpansionOn M]
    (P : PresModel R d) (hc : ∀ a : k, algebraMap k M a = (Language.ring.con a : M))
    (a : Fin d → M) (v : Fin P.N → M) (z : M) :
    P.modelPhaseFormula.fibre a (Fin.snoc v z) ↔ P.toConsPres.phaseFormula.fibre a (Fin.snoc v z) := by
  have hg := FibreFormula.fibre_ofCons (m := d) (n := P.N) P.carrier
    P.isConstructible_carrier (MvPolynomial.map R.subtype P.phase) hc a v z
  refine (P.fibre_modelPhaseFormula ((algebraMap k M).comp R.subtype)
    (fun b => (hc b).symm) a v z).trans (?_ : _ ↔
      (FibreFormula.ofCons (m := d) (n := P.N) P.carrier P.isConstructible_carrier
        (MvPolynomial.map R.subtype P.phase)).fibre a (Fin.snoc v z))
  refine Iff.trans ?_ hg.symm
  have hcarrier :
      tuplePoint (Fin.append a v) ∈ P.carrier ↔
        Fin.append a v ∈ P.points ((algebraMap k M).comp R.subtype) := by
    change (∃ c ∈ P.pieces,
      (∀ f ∈ c.eqs, MvPolynomial.map R.subtype f ∈
        RingHom.ker (MvPolynomial.aeval (Fin.append a v)).toRingHom) ∧
      MvPolynomial.map R.subtype c.neq ∉
        RingHom.ker (MvPolynomial.aeval (Fin.append a v)).toRingHom) ↔ _
    simp only [points, Set.mem_ofPred_eq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  refine and_congr hcarrier.symm ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]

/-- The model formula describes the points and phase of each scheme fibre. -/
theorem modelPhaseFormula_matchesAt {M : Type} [Field M] [IsAlgClosed M] [CharZero M]
    [Algebra k M] [CompatibleRing M] [(Language.ring[[k]]).Structure M]
    [(Language.ring.lhomWithConstants k).IsExpansionOn M]
    (P : PresModel R d) (a : Fin d → M)
    (hc : ∀ c : k, algebraMap k M c = (Language.ring.con c : M)) :
    let := (Aff k (ConsSet.univ k d).dim).instFieldCarrierResidueField (tuplePoint (k := k) a)
    letI := ConsPres.tupleResidueAlgebra (D := ConsSet.univ k d) a
    FibreFormula.MatchesAt (P.toConsPres.fibrePoints a) P.modelPhaseFormula a := by
  dsimp only
  intro v z
  exact (P.modelPhaseFormula_agrees hc a v z).trans (P.toConsPres.phaseFormula_matchesAt a hc v z)

omit [CharZero k] in
/-- Computing the finite-field sum of the model formula gives the realization of the model. -/
theorem modelPhaseFormula_finiteSum {M : Type} [Field M] [Algebra F M] [CompatibleRing M]
    [(Language.ring[[k]]).Structure M] [(Language.ring.lhomWithConstants k).IsExpansionOn M]
    (P : PresModel R d) (φ : R →+* F)
    (hc : ∀ a : R, (Language.ring.con (a : k) : M) = algebraMap F M (φ a))
    (a : Fin d → F) (ψ : AddChar F ℂ) :
    P.modelPhaseFormula.finiteSum (M := M) a ψ = P.T φ ψ a := by
  classical
  let j := algebraMap F M
  have hgraph (v : Fin P.N → F) (z : F) :
      (v, z) ∈ P.modelPhaseFormula.finiteGraph (M := M) a ↔
        Fin.append a v ∈ P.points φ ∧ z = P.phase.eval₂ φ (Fin.append a v) := by
    have happ : Fin.append (j ∘ a) (j ∘ v) = j ∘ Fin.append a v := by
      funext i
      induction i using Fin.addCases <;> simp [Function.comp_def]
    change P.modelPhaseFormula.fibre (j ∘ a) (Fin.snoc (j ∘ v) (j z)) ↔ _
    rw [fibre_modelPhaseFormula P (j.comp φ) hc, happ]
    have he (w : MvPolynomial (Fin (d + P.N)) R) :
        w.eval₂ (j.comp φ) (j ∘ Fin.append a v) = j (w.eval₂ φ (Fin.append a v)) :=
      (w.hom_eval₂ φ j _).symm
    simp only [points, Set.mem_ofPred_eq, he, ne_eq, map_eq_zero_iff _ j.injective,
      j.injective.eq_iff]
  rw [FibreFormula.finiteSum, Fintype.sum_prod_type, PresModel.T]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : Fin.append a v ∈ P.points φ
  · simp [hgraph, hv]
  · simp [hgraph, hv]

end Formula

section

open CategoryTheory

omit [CharZero k] in
private theorem renameMap_comp_coordinates {m n p : ℕ} (σ : Fin m → Fin n) (τ : Fin n → Fin p) :
    renameMap (k := k) τ ≫ renameMap σ = renameMap (τ ∘ σ) := by
  rw [renameMap, renameMap, renameMap, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact MvPolynomial.rename_rename σ τ

private theorem leftProjection (n m : ℕ) :
    renameMap (k := k) (leftCoord d n m) ≫ affProj d n = affProj d (n + m) := by
  change renameMap (k := k) (leftCoord d n m) ≫ renameMap (Fin.castAdd n) =
    renameMap (Fin.castAdd (n + m))
  rw [renameMap_comp_coordinates]
  rfl

private theorem fibreProd_pullback (n m : ℕ) :
    IsPullback (renameMap (k := k) (leftCoord d n m)) (renameMap (rightCoord d n m))
      (affProj d n) (affProj d m) := by
  let e : Fin ((d + n) + m) ≃ Fin (d + (n + m)) := finCongr (Nat.add_assoc d n m)
  let E : Aff k (d + (n + m)) ≅ Aff k ((d + n) + m) :=
    Scheme.Spec.mapIso (MvPolynomial.renameEquiv k e).toRingEquiv.toCommRingCatIso.op
  have hE : E.hom = renameMap (k := k) e := rfl
  have hl : E.hom ≫ affProj (d + n) m = renameMap (k := k) (leftCoord d n m) := by
    rw [hE, show affProj (k := k) (d + n) m = renameMap (Fin.castAdd m) from rfl,
      renameMap_comp_coordinates]
    rfl
  have hr : E.hom ≫ renameMap (liftRenameIdx (Fin.castAdd n : Fin d → Fin (d + n)) m) =
      renameMap (k := k) (rightCoord d n m) := by
    rw [hE, renameMap_comp_coordinates]
    congr 1
    funext i
    cases i using Fin.addCases with
    | left j =>
      apply Fin.ext
      simp [e, liftRenameIdx, rightCoord, j.isLt]
    | right j =>
      apply Fin.ext
      simp [e, liftRenameIdx, rightCoord, show ¬ d + (j : ℕ) < d by omega]
      omega
  have h := (liftRename_isPullback (k := k) (Fin.castAdd n : Fin d → Fin (d + n)) m).flip
  exact h.of_iso' E (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (hl.trans (Category.comp_id _).symm) (hr.trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

omit [CharZero k] in
private theorem carrier_fibreProd (P Q : PresModel R d) :
    (P.fibreProd Q).carrier =
      renameMap (k := k) (leftCoord d P.N Q.N) ⁻¹' P.carrier ∩
        renameMap (rightCoord d P.N Q.N) ⁻¹' Q.carrier := by
  ext x
  change Aff k (d + (P.N + Q.N)) at x
  change (∃ c ∈ (P.pieces.flatMap fun c => Q.pieces.map fun c' =>
    (⟨c.eqs.map (MvPolynomial.rename (leftCoord d P.N Q.N)) ++
        c'.eqs.map (MvPolynomial.rename (rightCoord d P.N Q.N)),
      MvPolynomial.rename (leftCoord d P.N Q.N) c.neq *
        MvPolynomial.rename (rightCoord d P.N Q.N) c'.neq⟩ :
        LCPiece R (d + (P.N + Q.N)))),
    (∀ f ∈ c.eqs, MvPolynomial.map R.subtype f ∈ x.asIdeal) ∧
      MvPolynomial.map R.subtype c.neq ∉ x.asIdeal) ↔
    (∃ c ∈ P.pieces, (∀ f ∈ c.eqs, MvPolynomial.map R.subtype f ∈
      (renameMap (leftCoord d P.N Q.N) x).asIdeal) ∧
      MvPolynomial.map R.subtype c.neq ∉ (renameMap (leftCoord d P.N Q.N) x).asIdeal) ∧
    (∃ c ∈ Q.pieces, (∀ f ∈ c.eqs, MvPolynomial.map R.subtype f ∈
      (renameMap (rightCoord d P.N Q.N) x).asIdeal) ∧
      MvPolynomial.map R.subtype c.neq ∉ (renameMap (rightCoord d P.N Q.N) x).asIdeal)
  simp only [exists_list_flatMap, exists_list_map, List.forall_mem_append, List.forall_mem_map,
    map_mul, MvPolynomial.map_rename,
    x.isPrime.mul_mem_iff_mem_or_mem, not_or]
  constructor
  · rintro ⟨c, hc, c', hc', ⟨hEq, hEq'⟩, hNe, hNe'⟩
    exact ⟨⟨c, hc, hEq, hNe⟩, ⟨c', hc', hEq', hNe'⟩⟩
  · rintro ⟨⟨c, hc, hEq, hNe⟩, ⟨c', hc', hEq', hNe'⟩⟩
    exact ⟨c, hc, c', hc', ⟨hEq, hEq'⟩, hNe, hNe'⟩

/-- The model formed by a fibre product represents the product of the two presentation classes. -/
theorem cls_fibreProd (P Q : PresModel R d) : (P.fibreProd Q).cls = P.cls * Q.cls := by
  apply ConsPres.cls_eq_mul_of_coordinates P.toConsPres Q.toConsPres (P.fibreProd Q).toConsPres
    (renameMap (leftCoord d P.N Q.N)) (renameMap (rightCoord d P.N Q.N))
  · exact fibreProd_pullback P.N Q.N
  · exact leftProjection P.N Q.N
  · exact carrier_fibreProd P Q
  · change polyPhase (MvPolynomial.map R.subtype
      (MvPolynomial.rename (leftCoord d P.N Q.N) P.phase +
        MvPolynomial.rename (rightCoord d P.N Q.N) Q.phase)) = _
    rw [map_add, MvPolynomial.map_rename, MvPolynomial.map_rename]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·)
      (renameMap_appTop_polyGlobal _ _).symm (renameMap_appTop_polyGlobal _ _).symm)

/-- The affine line over the base, with zero phase. -/
def affineLine : PresModel R d := ⟨1, [⟨[], 1⟩], 0⟩

/-- The zero-phase affine line represents the Lefschetz class over the base. -/
theorem cls_affineLine : (affineLine : PresModel R d).cls = K0.L (ConsSet.univ k d) true := by
  apply ConsPres.cls_line_of_cylinder
  · rfl
  · change (affineLine : PresModel R d).carrier = Set.univ
    ext x
    change Aff k (d + 1) at x
    change (∃ c ∈ ([⟨[], 1⟩] : List (LCPiece R (d + 1))),
      (∀ f ∈ c.eqs, MvPolynomial.map R.subtype f ∈ x.asIdeal) ∧
        MvPolynomial.map R.subtype c.neq ∉ x.asIdeal) ↔ x ∈ Set.univ
    simp
    exact fun h => x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  · exact (MvPolynomial.map R.subtype).map_zero

omit [CharZero k] in
/-- Each base point of the zero-phase affine line contributes one summand for every field element. -/
theorem T_affineLine (φ : R →+* F) (ψ : AddChar F ℂ) (y : Fin d → F) :
    (affineLine : PresModel R d).T φ ψ y = (Fintype.card F : ℂ) := by
  classical
  have hm (x : Fin 1 → F) : Fin.append y x ∈ (affineLine : PresModel R d).points φ := by
    change ∃ c ∈ ([⟨[], 1⟩] : List (LCPiece R (d + 1))),
      (∀ f ∈ c.eqs, MvPolynomial.eval₂ φ (Fin.append y x) f = 0) ∧
        MvPolynomial.eval₂ φ (Fin.append y x) c.neq ≠ 0
    simp
  change (∑ x : Fin 1 → F, if Fin.append y x ∈ (affineLine : PresModel R d).points φ then
    ψ (MvPolynomial.eval₂ φ (Fin.append y x) 0) else 0) = _
  simp [hm]

end

end PresModel

namespace ExpModel

variable {R : Subring k} {d : ℕ}

/-- The class `∑_i c_i 𝕃^{r_i} [Z_i, g_i] ∈ 𝐊^exp_{𝔸^d}`. -/
noncomputable def cls (X : ExpModel R d) : KExp (ConsSet.univ k d) :=
  (X.terms.map fun t => (t.1 : KExp (ConsSet.univ k d)) * KL _ true t.2.1 * Kι _ true t.2.2.cls).sum

variable {F : Type} [Field F] [Fintype F]

/-- **`T_{q,ψ}(∑_i c_i 𝕃^{r_i} [Z_i, g_i])(y) = ∑_i c_i q^{r_i} T_{q,ψ}([Z_i, g_i])(y)`**, with the
positive real roots of `q = |𝔽|`. -/
noncomputable def T (φ : R →+* F) (ψ : AddChar F ℂ) (X : ExpModel R d) (y : Fin d → F) : ℂ :=
  (X.terms.map fun t =>
    (t.1 : ℂ) * (((Fintype.card F : ℝ) ^ (t.2.1 : ℝ) : ℝ) : ℂ) * t.2.2.T φ ψ y).sum

private def affinePower (P : PresModel R d) : ℕ → PresModel R d
  | 0 => P
  | n + 1 => (affinePower P n).fibreProd PresModel.affineLine

private theorem cls_affinePower (P : PresModel R d) (n : ℕ) :
    (affinePower P n).cls = K0.L _ true ^ n * P.cls := by
  induction n with
  | zero => simp [affinePower]
  | succ n ih =>
    rw [affinePower, PresModel.cls_fibreProd, ih, PresModel.cls_affineLine, pow_succ]
    ac_rfl

private theorem T_affinePower (P : PresModel R d) (n : ℕ) (φ : R →+* F)
    (ψ : AddChar F ℂ) (y : Fin d → F) :
    (affinePower P n).T φ ψ y = (Fintype.card F : ℂ) ^ n * P.T φ ψ y := by
  induction n with
  | zero => simp [affinePower]
  | succ n ih =>
    rw [affinePower, PresModel.T_fibreProd, ih, PresModel.T_affineLine, pow_succ]
    ac_rfl

private def positiveTerms (terms : List (ℤ × ℕ × PresModel R d)) : List (PresModel R d) :=
  terms.flatMap fun t => List.replicate t.1.toNat (affinePower t.2.2 t.2.1)

private def negativeTerms (terms : List (ℤ × ℕ × PresModel R d)) : List (PresModel R d) :=
  terms.flatMap fun t => List.replicate (-t.1).toNat (affinePower t.2.2 t.2.1)

private theorem signed_sum_eq_sub {A : Type*} [Ring A]
    (f : PresModel R d → A) (terms : List (ℤ × ℕ × PresModel R d)) :
    (terms.map fun t => (t.1 : A) * f (affinePower t.2.2 t.2.1)).sum =
      ((positiveTerms terms).map f).sum - ((negativeTerms terms).map f).sum := by
  induction terms with
  | nil => simp [positiveTerms, negativeTerms]
  | cons t terms ih =>
    simp only [positiveTerms, negativeTerms, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, nsmul_eq_mul] at ih ⊢
    have hc := congrArg (Int.cast : ℤ → A) t.1.toNat_sub_toNat_neg
    simp only [Int.cast_sub, Int.cast_natCast] at hc
    rw [← hc, sub_mul, ih]
    abel

private theorem sum_neg_coefficients {A B : Type*} [Ring A] (f g : B → A) (l : List (ℤ × B)) :
    (l.map fun x => ((-x.1 : ℤ) : A) * f x.2 * g x.2).sum =
      -(l.map fun x => (x.1 : A) * f x.2 * g x.2).sum := by
  simp only [Int.cast_neg, neg_mul]
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih, neg_add]

open FirstOrder FirstOrder.Language FirstOrder.Ring in
/-- **Well-definedness of `T_{q,ψ}`.** If two models over `R` have the same class, there are finitely
many elements `s` of `k` and a nonzero `f ∈ R[s]` such that the two realizations agree for every
`φ : R[s] → 𝔽` with `φ(f) ≠ 0` and every nontrivial `ψ`. -/
theorem T_eq_of_cls_eq (X Y : ExpModel R d) (h : X.cls = Y.cls) :
    ∃ (s : Finset k) (f : Subring.extend R s), f ≠ 0 ∧
      ∀ (F : Type) [Field F] [Fintype F] (φ : Subring.extend R s →+* F), φ f ≠ 0 →
        ∀ ψ : AddChar F ℂ, ψ ≠ 1 → ∀ y : Fin d → F,
          X.T (φ.comp (Subring.inclusion (Subring.le_extend R s))) ψ y =
            Y.T (φ.comp (Subring.inclusion (Subring.le_extend R s))) ψ y := by
  classical
  let D := ConsSet.univ k d
  let terms := X.terms ++ Y.terms.map (fun t => (-t.1, t.2))
  have hterms :
      (terms.map fun t => (t.1 : KExp D) * KL D true t.2.1 * Kι D true t.2.2.cls).sum = 0 := by
    simp only [terms, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    rw [sum_neg_coefficients (fun t : ℚ × PresModel R d => KL D true t.1)
      (fun t => Kι D true t.2.cls), ← sub_eq_add_neg]
    exact sub_eq_zero.mpr h
  obtain ⟨s, l, hl, hreal⟩ := ratPowerSum_specialize PresModel.cls terms hterms
  let left (r : s) := (positiveTerms (l r)).map PresModel.formulaPresentation
  let right (r : s) := (negativeTerms (l r)).map PresModel.formulaPresentation
  have hcls (r : s) : ((left r).map fun P => P.pres.cls).sum =
      ((right r).map fun P => P.pres.cls).sum := by
    have hz := hl r r.property
    simp only [K0.algebraMap_X] at hz
    have hs := signed_sum_eq_sub PresModel.cls (l r)
    simp only [cls_affinePower, mul_assoc] at hs hz
    simp only [left, right, List.map_map, Function.comp_def, PresModel.formulaPresentation]
    change ((positiveTerms (l r)).map PresModel.cls).sum = ((negativeTerms (l r)).map PresModel.cls).sum
    exact sub_eq_zero.mp (hs.symm.trans hz)
  obtain ⟨u, f, hf, hsum⟩ := FormulaPresentation.specialize_presentation_sums R left right hcls (by
    intro M _ _ _ _ _ _ _ hc a P hP
    obtain ⟨i, hi | hi⟩ := hP
    · obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hi
      exact Q.modelPhaseFormula_matchesAt a hc
    · obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hi
      exact Q.modelPhaseFormula_matchesAt a hc)
  refine ⟨u, f, hf, fun F _ _ φ hfφ ψ hψ y => ?_⟩
  let φR := φ.comp (Subring.inclusion (Subring.le_extend R u))
  let φA : Subring.closure ((R : Set k) ∪ (u : Set k)) →+* F := φ
  let M := AlgebraicClosure F
  let j := algebraMap F M
  let c := j ∘ FormulaPresentation.specializedConstants φA
  let : CompatibleRing M := compatibleRingOfRing M
  let : (Language.ring[[k]]).Structure M := namedRingStructure c
  let : (Language.ring.lhomWithConstants k).IsExpansionOn M := inferInstance
  have hc (a : R) : (Language.ring.con (a : k) : M) = j (φR a) :=
    congrArg j (FormulaPresentation.specializedConstants_apply φA (Subring.inclusion (Subring.le_extend R u) a))
  have heq (r : s) :
      ((positiveTerms (l r)).map fun P => P.T φR ψ y).sum =
        ((negativeTerms (l r)).map fun P => P.T φR ψ y).sum := by
    have hz := hsum F φA hfφ ψ hψ y r
    simp only [left, right, List.map_map, Function.comp_def, PresModel.formulaPresentation] at hz
    have hfinite (P : PresModel R d) :
        P.modelPhaseFormula.finiteSum (M := M) y ψ = P.T φR ψ y :=
      P.modelPhaseFormula_finiteSum φR hc y ψ
    have he : (fun P : PresModel R d => P.modelPhaseFormula.finiteSum (M := M) y ψ) =
        fun P => P.T φR ψ y := funext hfinite
    change ((positiveTerms (l r)).map fun P => P.modelPhaseFormula.finiteSum (M := M) y ψ).sum =
      ((negativeTerms (l r)).map fun P => P.modelPhaseFormula.finiteSum (M := M) y ψ).sum at hz
    rwa [he] at hz
  have hfinal := hreal (Fintype.card F) (Nat.cast_pos.mpr Fintype.card_pos)
    (fun P => P.T φR ψ y) (fun r hr => by
      have hs := signed_sum_eq_sub (fun P => P.T φR ψ y) (l r)
      rw [heq ⟨r, hr⟩, sub_self] at hs
      simpa only [T_affinePower, mul_assoc, Complex.ofReal_natCast] using hs)
  simp only [terms, List.map_append, List.sum_append, List.map_map, Function.comp_def] at hfinal
  rw [sum_neg_coefficients (fun t : ℚ × PresModel R d =>
    (((Fintype.card F : ℝ) ^ (t.1 : ℝ) : ℝ) : ℂ))
    (fun t => t.2.T φR ψ y), ← sub_eq_add_neg] at hfinal
  exact sub_eq_zero.mp hfinal

/-- **Existence of models**: every class in `𝐊^exp_{𝔸^d}` has a model over a finitely generated
subring of `k`. -/
theorem exists_model (x : KExp (ConsSet.univ k d)) :
    ∃ (s : Finset k) (X : ExpModel (Subring.closure (s : Set k)) d), X.cls = x := by
  classical
  obtain ⟨n, exponents, a, _, hx⟩ := KRm.exists_decomp x
  choose P Q ha using fun r => K0.exists_cons_sub (a r)
  let presentations (i : exponents × Bool) : ConsPres (ConsSet.univ k d) true :=
    if i.2 then P i.1 else Q i.1
  obtain ⟨s, models, hm⟩ := PresModel.exists_models_for_presentations presentations
  let positive (r : exponents) : ℤ × ℚ × PresModel (Subring.closure (s : Set k)) d :=
    (1, r - n, models (r, true))
  let negative (r : exponents) : ℤ × ℚ × PresModel (Subring.closure (s : Set k)) d :=
    (-1, r - n, models (r, false))
  refine ⟨s, ⟨exponents.attach.toList.map positive ++ exponents.attach.toList.map negative⟩, ?_⟩
  have hterm (r : ℚ) (z : K0ExpVar (ConsSet.univ k d)) :
      KL _ true r * Kι _ true z = KRm.of r z := by
    rw [mul_comm, KR.ι_mul_L]
  simp only [cls, List.map_append, List.sum_append, List.map_map, Finset.sum_map_toList]
  rw [← Finset.sum_add_distrib, hx,
    ← exponents.sum_attach (fun r => KRm.of (r - n) (a r))]
  apply Finset.sum_congr rfl
  intro r _
  simp [positive, negative, PresModel.cls, hm, presentations, ha, mul_sub, ← hterm]
  ring

/-- The sum of two models. -/
def add (X Y : ExpModel R d) : ExpModel R d := ⟨X.terms ++ Y.terms⟩

theorem cls_add (X Y : ExpModel R d) : (X.add Y).cls = X.cls + Y.cls := by
  simp only [add, cls, List.map_append, List.sum_append]

theorem T_add (φ : R →+* F) (ψ : AddChar F ℂ) (X Y : ExpModel R d) (y : Fin d → F) :
    (X.add Y).T φ ψ y = X.T φ ψ y + Y.T φ ψ y := by
  simp only [add, T, List.map_append, List.sum_append]

/-- The product of two models: fibre products over `𝔸^d`, phases added, coefficients multiplied,
exponents added. -/
def mul (X Y : ExpModel R d) : ExpModel R d :=
  ⟨X.terms.flatMap fun t => Y.terms.map fun t' => (t.1 * t'.1, t.2.1 + t'.2.1, t.2.2.fibreProd t'.2.2)⟩

private theorem sum_flatMap_mul {α β A : Type*} [Semiring A] (xs : List α) (ys : List β)
    (f : α → A) (g : β → A) :
    (xs.flatMap fun x => ys.map fun y => f x * g y).sum =
      (xs.map f).sum * (ys.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, add_mul, ih]
    rw [List.sum_map_mul_left]

theorem cls_mul (X Y : ExpModel R d) : (X.mul Y).cls = X.cls * Y.cls := by
  unfold cls mul
  rw [List.map_flatMap]
  simp only [List.map_map]
  rw [← sum_flatMap_mul]
  congr 1
  apply List.flatMap_congr
  intro t _
  apply List.map_congr_left
  intro t' _
  simp only [Function.comp_apply, Int.cast_mul, PresModel.cls_fibreProd, map_mul, KL, KR.L_add]
  ac_rfl

theorem T_mul (φ : R →+* F) (ψ : AddChar F ℂ) (X Y : ExpModel R d) (y : Fin d → F) :
    (X.mul Y).T φ ψ y = X.T φ ψ y * Y.T φ ψ y := by
  unfold T mul
  rw [List.map_flatMap]
  simp only [List.map_map]
  rw [← sum_flatMap_mul]
  congr 1
  apply List.flatMap_congr
  intro t _
  apply List.map_congr_left
  intro t' _
  simp only [Function.comp_apply, Int.cast_mul, Rat.cast_add, PresModel.T_fibreProd,
    Real.rpow_add (Nat.cast_pos.mpr Fintype.card_pos), Complex.ofReal_mul]
  ac_rfl

/-- The model `[Z, -g]` of `[Z, g]^*`. -/
def star (X : ExpModel R d) : ExpModel R d :=
  ⟨X.terms.map fun t => (t.1, t.2.1, { t.2.2 with phase := -t.2.2.phase })⟩

theorem cls_star (X : ExpModel R d) : X.star.cls = KR.star _ X.cls := by
  have star_push_phased {D : ConsSet k} (ρ : ConsSet.Hom D (ConsSet.univ k d))
      (f : MvPolynomial (Fin D.dim) k) :
      K0.star _ (K0.push ρ (K0.phased D f (by simp))) =
        K0.push ρ (K0.phased D (-f) (by simp)) := by
    simp only [K0.phased, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    let part (p : MvPolynomial (Fin D.dim) k) : Adm D true :=
      ({ (D.pieceAdm true i).1 with
        phase := (D.pieceAdm true i).1.map.appTop.hom (polyPhase p) } : RelVar D).admExp
    change K0.star _ (K0.push ρ (K0.cls (part f))) = K0.push ρ (K0.cls (part (-f)))
    rw [K0.push_cls, K0.push_cls]
    let A : Adm (ConsSet.univ k d) true := Adm.push ρ (part f)
    change K0.star _ (K0.cls A.1.admExp) = _
    rw [K0.star_cls]
    apply congrArg K0.cls
    apply Subtype.ext
    simp only [A, Adm.push, part, RelVar.admExp, RelVar.push, polyPhase, map_neg]
    rfl
  have hphase (P : PresModel R d) :
      ({ P with phase := -P.phase } : PresModel R d).cls = K0.star _ P.cls := by
    have he : ({ P with phase := -P.phase } : PresModel R d).toConsPres =
        { P.toConsPres with phase := -P.toConsPres.phase, phase_zero := by simp } := by
      unfold PresModel.toConsPres
      congr 1
      exact map_neg _ _
    rw [PresModel.cls, he]
    exact (star_push_phased P.toConsPres.proj P.toConsPres.phase).symm
  simp only [star, cls, map_list_sum, List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, hphase, map_mul, map_intCast, KR.star, KR.map_L, KR.map_ι]
  rfl

omit [CharZero k] in
private theorem T_star_term (φ : R →+* F) (ψ : AddChar F ℂ) (P : PresModel R d)
    (y : Fin d → F) :
    ({ P with phase := -P.phase } : PresModel R d).T φ ψ y = starRingEnd ℂ (P.T φ ψ y) := by
  classical
  simp only [PresModel.T, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  change (if Fin.append y x ∈ P.points φ then
    ψ (MvPolynomial.eval₂ φ (Fin.append y x) (-P.phase)) else 0) = _
  split <;> simp_all [AddChar.map_neg_eq_conj]

/-- `T_{q,ψ}` takes `*` to complex conjugation. -/
theorem T_star (φ : R →+* F) (ψ : AddChar F ℂ) (X : ExpModel R d) (y : Fin d → F) :
    X.star.T φ ψ y = starRingEnd ℂ (X.T φ ψ y) := by
  unfold T star
  rw [← List.sum_map_hom _ _ (starRingEnd ℂ), List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, map_mul, map_intCast, Complex.conj_ofReal, T_star_term]


/-- The push-forward to the point: `Z ⊆ 𝔸^{d+N}` regarded over `𝔸^0`. -/
def pi (X : ExpModel R d) : ExpModel R 0 :=
  ⟨X.terms.map fun t => (t.1, t.2.1,
    { N := d + t.2.2.N
      pieces := t.2.2.pieces.map fun c =>
        ⟨c.eqs.map (MvPolynomial.rename (Fin.cast (Nat.zero_add _).symm)),
          MvPolynomial.rename (Fin.cast (Nat.zero_add _).symm) c.neq⟩
      phase := MvPolynomial.rename (Fin.cast (Nat.zero_add _).symm) t.2.2.phase })⟩

omit [CharZero k] in
open CategoryTheory in
private theorem phased_pi_cast {m n : ℕ} (h : m = n) (S : Set (Aff k m)) (U : Set (Aff k n))
    (hS : IsConstructible S) (hU : IsConstructible U)
    (hcarrier : U = renameMap (k := k) (Fin.cast h) ⁻¹' S)
    (f : MvPolynomial (Fin m) k) :
    K0.pi ⟨n, U, hU⟩
      (K0.phased (e := true) ⟨n, U, hU⟩ (MvPolynomial.rename (Fin.cast h) f) (by simp)) =
      K0.pi ⟨m, S, hS⟩ (K0.phased ⟨m, S, hS⟩ f (by simp)) := by
  cases h
  have hcast : (Fin.cast (rfl : m = m) : Fin m → Fin m) = id := rfl
  have hid : renameMap (k := k) (id : Fin m → Fin m) = 𝟙 (Aff k m) := by
    rw [renameMap, MvPolynomial.rename_id]
    exact Spec.map_id _
  rw [hcast, hid] at hcarrier
  have hUS : U = S := hcarrier.trans (by simp)
  clear hcarrier
  subst U
  rw [hcast]
  simp only [MvPolynomial.rename_id_apply]

theorem cls_pi (X : ExpModel R d) : X.pi.cls = KR.pi _ X.cls := by
  let castModel (P : PresModel R d) : PresModel R 0 :=
    { N := d + P.N
      pieces := P.pieces.map fun c =>
        ⟨c.eqs.map (MvPolynomial.rename (Fin.cast (Nat.zero_add _).symm)),
          MvPolynomial.rename (Fin.cast (Nat.zero_add _).symm) c.neq⟩
      phase := MvPolynomial.rename (Fin.cast (Nat.zero_add _).symm) P.phase }
  have cast_cls (P : PresModel R d) : (castModel P).cls = K0.pi _ P.cls := by
    let Q := castModel P
    let σ : Fin (d + P.N) → Fin (0 + (d + P.N)) := Fin.cast (Nat.zero_add _).symm
    have hcarrier : Q.carrier = renameMap (k := k) σ ⁻¹' P.carrier := by
      ext x
      have hmem (p : MvPolynomial (Fin (d + P.N)) R) :
          MvPolynomial.map R.subtype (MvPolynomial.rename σ p) ∈ x.asIdeal ↔
            MvPolynomial.map R.subtype p ∈ (renameMap (k := k) σ x).asIdeal := by
        rw [MvPolynomial.map_rename]
        rfl
      change x ∈ Q.carrier ↔ renameMap (k := k) σ x ∈ P.carrier
      constructor
      · rintro ⟨c, hc, he, hn⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
        refine ⟨b, hb, fun p hp => (hmem p).mp ?_, fun hf => hn ((hmem b.neq).mpr hf)⟩
        exact he _ (List.mem_map_of_mem hp)
      · rintro ⟨b, hb, he, hn⟩
        refine ⟨_, List.mem_map_of_mem hb, ?_, fun hf => hn ((hmem b.neq).mp hf)⟩
        exact List.forall_mem_map.mpr (fun p hp => (hmem p).mpr (he p hp))
    have hphase : Q.toConsPres.phase = MvPolynomial.rename σ P.toConsPres.phase :=
      MvPolynomial.map_rename R.subtype σ P.phase
    calc
      Q.cls = K0.pi Q.toConsPres.set
          (K0.phased Q.toConsPres.set (MvPolynomial.rename σ P.toConsPres.phase) (by simp)) := by
        rw [PresModel.cls, ConsPres.cls, K0.pi, ConsSet.Hom.eq_toPt Q.toConsPres.proj]
        congr 1
        exact congrArg (fun p => K0.phased (e := true) Q.toConsPres.set p (by simp)) hphase
      _ = K0.pi P.toConsPres.set (K0.phased P.toConsPres.set P.toConsPres.phase (by simp)) :=
        phased_pi_cast (Nat.zero_add _).symm _ _ P.isConstructible_carrier
          Q.isConstructible_carrier hcarrier P.toConsPres.phase
      _ = _ := by
        rw [K0.pi, K0.pi, PresModel.cls, ConsPres.cls, ← K0.push_comp,
          ConsSet.Hom.eq_toPt (P.toConsPres.proj.comp (ConsSet.univ k d).toPt)]
  have push_term (r : ℚ) (z : K0ExpVar (ConsSet.univ k d)) :
      KR.pi _ (KL _ true r * Kι _ true z) = KL _ true r * Kι _ true (K0.pi _ z) := by
    simpa only [mul_comm] using KR.pi_mul_L (ConsSet.univ k d) z r
  simp only [pi, cls, map_list_sum, List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun t _ => ?_
  change (t.1 : KExp (ConsSet.univ k 0)) * KL _ true t.2.1 * Kι _ true (castModel t.2.2).cls =
    KR.pi _ ((t.1 : KExp (ConsSet.univ k d)) * KL _ true t.2.1 * Kι _ true t.2.2.cls)
  rw [cast_cls t.2.2]
  have he := map_zsmul (KR.pi (ConsSet.univ k d)) t.1
    (KL _ true t.2.1 * Kι _ true t.2.2.cls)
  rw [push_term] at he
  simpa only [mul_assoc, zsmul_eq_mul] using he.symm

omit [Field F] [Fintype F] in
private theorem append_empty_cast {n : ℕ} (z : Fin n → F) :
    Fin.append Fin.elim0 z ∘ Fin.cast (Nat.zero_add n).symm = z := by
  rw [Fin.elim0_append]
  funext i
  rfl

omit [CharZero k] [Fintype F] in
private theorem forgetBasePoints (φ : R →+* F) (P : PresModel R d)
    (z : Fin (d + P.N) → F) :
    Fin.append Fin.elim0 z ∈
      ({ N := d + P.N
         pieces := P.pieces.map fun c =>
           ⟨c.eqs.map (MvPolynomial.rename (Fin.cast (Nat.zero_add _).symm)),
             MvPolynomial.rename (Fin.cast (Nat.zero_add _).symm) c.neq⟩
         phase := MvPolynomial.rename (Fin.cast (Nat.zero_add _).symm) P.phase } :
         PresModel R 0).points φ ↔ z ∈ P.points φ := by
  simp only [PresModel.points, Set.mem_ofPred_eq]
  simp only [exists_list_map, List.forall_mem_map, MvPolynomial.eval₂_rename, append_empty_cast]

/-- `T_{q,ψ}` takes `π_!` to the sum over `𝔸^d(𝔽)`. -/
theorem T_pi (φ : R →+* F) (ψ : AddChar F ℂ) (X : ExpModel R d) :
    X.pi.T φ ψ Fin.elim0 = ∑ y : Fin d → F, X.T φ ψ y := by
  classical
  cases X with
  | mk ts =>
    induction ts with
    | nil => simp [pi, T]
    | cons t ts ih =>
      simp only [pi, T, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih ⊢
      rw [ih]
      congr 1
      simp only [PresModel.T, Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      apply Fintype.sum_equiv (Fin.appendEquiv d t.2.2.N).symm
      intro z
      simp only [Fin.appendEquiv_symm_apply, Fin.append_castAdd_natAdd,
        MvPolynomial.eval₂_rename, append_empty_cast]
      exact congrArg (fun a => (t.1 : ℂ) * _ * a) (if_congr (forgetBasePoints φ t.2.2 z) rfl rfl)


/-- The model of `[Y × 𝔸^1, g ∘ pr_1 + pr_2]`. -/
def timesLine (P : PresModel R d) : PresModel R d where
  N := P.N + 1
  pieces := P.pieces.map fun c =>
    ⟨c.eqs.map (MvPolynomial.rename (Fin.castSucc : Fin (d + P.N) → Fin (d + P.N + 1))),
      MvPolynomial.rename (Fin.castSucc : Fin (d + P.N) → Fin (d + P.N + 1)) c.neq⟩
  phase := MvPolynomial.rename (Fin.castSucc : Fin (d + P.N) → Fin (d + P.N + 1)) P.phase +
    MvPolynomial.X (Fin.last (d + P.N))

omit [Field F] [Fintype F] in
private theorem append_snoc_castSucc {n : ℕ} (y : Fin d → F)
    (x : Fin n → F) (b : F) :
    Fin.append y (Fin.snoc x b) ∘ Fin.castSucc = Fin.append y x := by
  funext i
  cases i using Fin.addCases with
  | left j =>
    have h : (Fin.castAdd n j).castSucc = Fin.castAdd (n + 1) j := Fin.ext rfl
    simp only [Function.comp_apply, h, Fin.append_left]
  | right j =>
    have h : (Fin.natAdd d j).castSucc = Fin.natAdd d j.castSucc := Fin.ext rfl
    simp only [Function.comp_apply, h, Fin.append_right, Fin.snoc_castSucc]

omit [Field F] [Fintype F] in
private theorem append_snoc_last {n : ℕ} (y : Fin d → F) (x : Fin n → F) (b : F) :
    Fin.append y (Fin.snoc x b) (Fin.last (d + n)) = b := by
  have h : Fin.last (d + n) = Fin.natAdd d (Fin.last n) := Fin.ext rfl
  simp only [h, Fin.append_right, Fin.snoc_last]

theorem cls_timesLine (P : PresModel R d) : (timesLine P).cls = 0 := by
  change (timesLine P).toConsPres.cls = 0
  have hZ : (timesLine P).carrier = affProj (k := k) (d + P.N) 1 ⁻¹' P.carrier := by
    ext x
    change Aff k (d + (P.N + 1)) at x
    change (∃ c ∈ (P.pieces.map fun c =>
      (⟨c.eqs.map (MvPolynomial.rename Fin.castSucc), MvPolynomial.rename Fin.castSucc c.neq⟩ :
        LCPiece R (d + (P.N + 1)))),
      (∀ f ∈ c.eqs, MvPolynomial.map R.subtype f ∈ x.asIdeal) ∧
        MvPolynomial.map R.subtype c.neq ∉ x.asIdeal) ↔
      (∃ c ∈ P.pieces, (∀ f ∈ c.eqs, MvPolynomial.map R.subtype f ∈
        (renameMap (k := k) Fin.castSucc x).asIdeal) ∧
        MvPolynomial.map R.subtype c.neq ∉ (renameMap (k := k) Fin.castSucc x).asIdeal)
    simp only [exists_list_map, List.forall_mem_map, MvPolynomial.map_rename]
    rfl
  have hphase : (timesLine P).toConsPres.phase = P.toConsPres.expCylinder.phase := by
    change MvPolynomial.map (σ := Fin (d + P.N + 1)) R.subtype
      (MvPolynomial.rename Fin.castSucc P.phase + MvPolynomial.X (Fin.last (d + P.N))) =
        MvPolynomial.rename Fin.castSucc (MvPolynomial.map R.subtype P.phase) +
          MvPolynomial.X (Fin.last (d + P.N))
    simp only [map_add, MvPolynomial.map_rename, MvPolynomial.map_X]
    rfl
  have h : (timesLine P).toConsPres = P.toConsPres.expCylinder := by
    unfold PresModel.toConsPres ConsPres.expCylinder
    congr 1
  rw [h, ConsPres.cls_expCylinder]

/-- `T_{q,ψ}` kills the relation `[Y × 𝔸^1, g ∘ pr_1 + pr_2] = 0`: `∑_{z ∈ 𝔽} ψ(z) = 0`. -/
theorem T_timesLine (φ : R →+* F) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (P : PresModel R d)
    (y : Fin d → F) : (timesLine P).T φ ψ y = 0 := by
  classical
  unfold PresModel.T
  have he (xb : (Fin P.N → F) × F) :
      (Fin.succFunEquiv F P.N).symm xb = Fin.snoc xb.1 xb.2 := by
    funext i
    rw [Fin.succFunEquiv_symm_apply, Fin.append_right_eq_snoc]
    rfl
  calc
    _ = ∑ xb : (Fin P.N → F) × F,
        (if Fin.append y xb.1 ∈ P.points φ then
          ψ (MvPolynomial.eval₂ φ (Fin.append y xb.1) P.phase) else 0) * ψ xb.2 := by
      apply Fintype.sum_equiv (Fin.succFunEquiv F P.N)
      intro x
      set xb := Fin.succFunEquiv F P.N x
      have hx : x = Fin.snoc xb.1 xb.2 := by rw [← he, Equiv.symm_apply_apply]
      rw [hx]
      have hmem : Fin.append y (Fin.snoc xb.1 xb.2) ∈ (timesLine P).points φ ↔
          Fin.append y xb.1 ∈ P.points φ := by
        change (∃ c ∈ (P.pieces.map fun c =>
          (⟨c.eqs.map (MvPolynomial.rename Fin.castSucc), MvPolynomial.rename Fin.castSucc c.neq⟩ :
            LCPiece R (d + (P.N + 1)))),
          (∀ f ∈ c.eqs, MvPolynomial.eval₂ φ (Fin.append y (Fin.snoc xb.1 xb.2)) f = 0) ∧
            MvPolynomial.eval₂ φ (Fin.append y (Fin.snoc xb.1 xb.2)) c.neq ≠ 0) ↔
          (∃ c ∈ P.pieces, (∀ f ∈ c.eqs, MvPolynomial.eval₂ φ (Fin.append y xb.1) f = 0) ∧
            MvPolynomial.eval₂ φ (Fin.append y xb.1) c.neq ≠ 0)
        simp only [exists_list_map, List.forall_mem_map, MvPolynomial.eval₂_rename,
          append_snoc_castSucc y xb.1 xb.2]
        rfl
      change (if Fin.append y (Fin.snoc xb.1 xb.2) ∈ (timesLine P).points φ then
        ψ (MvPolynomial.eval₂ φ (Fin.append y (Fin.snoc xb.1 xb.2)) (timesLine P).phase)
        else 0) = _
      refine (if_congr hmem rfl rfl).trans ?_
      simp only [timesLine, MvPolynomial.eval₂_add, MvPolynomial.eval₂_rename,
        append_snoc_castSucc y xb.1 xb.2, MvPolynomial.eval₂_X, append_snoc_last,
        AddChar.map_add_eq_mul]
      split <;> simp_all
    _ = 0 := by
      simp [Fintype.sum_prod_type, ← Finset.mul_sum, AddChar.sum_eq_zero_of_ne_one hψ]

/-- `T_{q,ψ}(𝕃^r) = q^r`: the model `𝕃^r [𝔸^d, 0]`. -/
def lPow (r : ℚ) : ExpModel R d := ⟨[(1, r, ⟨0, [⟨[], 1⟩], 0⟩)]⟩

theorem cls_lPow (r : ℚ) : (lPow r : ExpModel R d).cls = KL _ true r := by
  let P : PresModel R d := ⟨0, [⟨[], 1⟩], 0⟩
  have hP : P.cls = 1 := by
    apply ConsPres.cls_univ_zero_of_id
    · rfl
    · change P.carrier = Set.univ
      ext x
      change Aff k (d + 0) at x
      change (∃ c ∈ ([⟨[], 1⟩] : List (LCPiece R (d + 0))),
        (∀ f ∈ c.eqs, MvPolynomial.map R.subtype f ∈ x.asIdeal) ∧
          MvPolynomial.map R.subtype c.neq ∉ x.asIdeal) ↔ x ∈ Set.univ
      simp
      exact fun h => x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    · exact (MvPolynomial.map R.subtype).map_zero
  change (1 : KExp (ConsSet.univ k d)) * KL _ true r * Kι _ true P.cls + 0 = _
  rw [hP, map_one, one_mul, mul_one, add_zero]

theorem T_lPow (φ : R →+* F) (ψ : AddChar F ℂ) (r : ℚ) (y : Fin d → F) :
    (lPow r : ExpModel R d).T φ ψ y = (((Fintype.card F : ℝ) ^ (r : ℝ) : ℝ) : ℂ) := by
  classical
  simp [lPow, T, PresModel.T, PresModel.points]

end ExpModel

end SpecializingHK.PaperIII.Section4

end
