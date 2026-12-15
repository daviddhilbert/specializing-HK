import SpecializingHK.PaperIII.Section4.Points

/-! Fibres of constructible presentations and their points over algebraically closed extensions. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open DiamondIntegral.Section5
open scoped nonZeroDivisors

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] {m n : ℕ}

/-- The homomorphism from the coordinate ring of affine space to the residue field at a point. -/
def residueCoordinate (p : Aff k m) : MvPolynomial (Fin m) k →+* ResField m p :=
  (Scheme.Spec.residueFieldIso _ p).inv.hom.comp
    (algebraMap (MvPolynomial (Fin m) k) p.asIdeal.ResidueField)

private theorem residueCoordinate_cat (p : Aff k m) :
    CommRingCat.ofHom (residueCoordinate p) =
      CommRingCat.ofHom (algebraMap (MvPolynomial (Fin m) k) p.asIdeal.ResidueField) ≫
        (Scheme.Spec.residueFieldIso (CommRingCat.of (MvPolynomial (Fin m) k)) p).inv := rfl

private theorem residueCoordinate_const (p : Aff k m) (x : k) :
    residueCoordinate p (MvPolynomial.C x) = algebraMap k (ResField m p) x := by
  let R : CommRingCat := .of (MvPolynomial (Fin m) k)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    ((residueCoordinate_cat p).trans (Scheme.Spec.algebraMap_residueFieldIso_inv R p)))
      (MvPolynomial.C x)

private theorem residueCoordinate_spec (p : Aff k m) :
    Spec.map (CommRingCat.ofHom (residueCoordinate p)) =
      (Aff k m).fromSpecResidueField p := by
  rw [residueCoordinate_cat, Spec.map_comp,
    Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]

instance (p : Aff k m) [CharZero k] : CharZero (ResField m p) :=
  Algebra.charZero_of_charZero k _

section ResidueEmbedding

variable {N : Type} [Field N] [Algebra k N]

private def tupleQuotientHom (a : Fin m → N) :
    MvPolynomial (Fin m) k ⧸ (tuplePoint (k := k) a).asIdeal →+* N :=
  Ideal.Quotient.lift _ (MvPolynomial.aeval a).toRingHom fun _ hx => hx

private theorem tupleQuotientHom_injective (a : Fin m → N) :
    Function.Injective (tupleQuotientHom (k := k) a) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  change RingHom.ker (Ideal.Quotient.lift ((tuplePoint (k := k) a).asIdeal)
    (MvPolynomial.aeval a).toRingHom _) = ⊥
  rw [Ideal.ker_quotient_lift]
  exact Ideal.map_quotient_self _

private def tupleResidueRingHom (a : Fin m → N) :
    ResField m (tuplePoint (k := k) a) →+* N :=
  (IsFractionRing.lift (tupleQuotientHom_injective (k := k) a)).comp
    (Scheme.Spec.residueFieldIso (CommRingCat.of (MvPolynomial (Fin m) k)) (tuplePoint (k := k) a)).hom.hom

private theorem tupleResidueRingHom_coordinate (a : Fin m → N) (f : MvPolynomial (Fin m) k) :
    tupleResidueRingHom a (residueCoordinate (tuplePoint a) f) = MvPolynomial.aeval a f := by
  let i := (Scheme.Spec.residueFieldIso (CommRingCat.of (MvPolynomial (Fin m) k))
    (tuplePoint (k := k) a)).commRingCatIsoToRingEquiv
  change IsFractionRing.lift (tupleQuotientHom_injective (k := k) a)
    (i (i.symm (algebraMap (MvPolynomial (Fin m) k) _ f))) = _
  rw [RingEquiv.apply_symm_apply, ← Ideal.algebraMap_quotient_residueField_mk,
    IsFractionRing.lift_algebraMap]
  rfl

/-- A tuple in a field extension induces an embedding of the residue field of its scheme point. -/
def tupleResidueHom (a : Fin m → N) :
    ResField m (tuplePoint (k := k) a) →ₐ[k] N where
  __ := tupleResidueRingHom a
  commutes' x := by
    rw [← residueCoordinate_const]
    exact (tupleResidueRingHom_coordinate a (MvPolynomial.C x)).trans (by simp)

/-- The residue field embedding evaluates polynomials at the tuple that induces it. -/
theorem tupleResidueHom_coordinate (a : Fin m → N) (f : MvPolynomial (Fin m) k) :
    tupleResidueHom a (residueCoordinate (tuplePoint a) f) = MvPolynomial.aeval a f :=
  tupleResidueRingHom_coordinate a f

/-- Every residue field element evaluates to a quotient of polynomials with nonzero denominator. -/
theorem tupleResidueHom_exists_div (a : Fin m → N)
    (c : ResField m (tuplePoint (k := k) a)) :
    ∃ f g : MvPolynomial (Fin m) k,
      MvPolynomial.aeval a g ≠ 0 ∧
        tupleResidueHom a c = MvPolynomial.aeval a f / MvPolynomial.aeval a g := by
  let i := Scheme.Spec.residueFieldIso (CommRingCat.of (MvPolynomial (Fin m) k)) (tuplePoint (k := k) a)
  obtain ⟨f, g, hg, he⟩ :=
    IsFractionRing.div_surjective (MvPolynomial (Fin m) k ⧸
      (tuplePoint (k := k) a).asIdeal) (i.hom c)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
  refine ⟨f, g, ?_, ?_⟩
  · exact fun h => (mem_nonZeroDivisors_iff_ne_zero.mp hg)
      ((tupleQuotientHom_injective a) (h.trans (map_zero _).symm))
  · have h : c = residueCoordinate (tuplePoint a) f / residueCoordinate (tuplePoint a) g := by
      let E := i.commRingCatIsoToRingEquiv
      apply E.injective
      change E c = E (E.symm (algebraMap (MvPolynomial (Fin m) k) _ f) /
        E.symm (algebraMap (MvPolynomial (Fin m) k) _ g))
      rw [map_div₀, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      change i.hom c = _
      simpa only [Ideal.algebraMap_quotient_residueField_mk] using he.symm
    rw [h, map_div₀, tupleResidueHom_coordinate, tupleResidueHom_coordinate]

end ResidueEmbedding

section PolynomialSpecialization

variable {F : Type} [Field F]

private def specializeBase (q : MvPolynomial (Fin m) k →+* F) (n : ℕ) :
    MvPolynomial (Fin (m + n)) k →+* MvPolynomial (Fin n) F :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (q.comp MvPolynomial.C))
    (Fin.append (fun i => MvPolynomial.C (q (MvPolynomial.X i))) MvPolynomial.X)

private theorem specializeBase_comp (q : MvPolynomial (Fin m) k →+* F) (n : ℕ) :
    (specializeBase q n).comp
        (MvPolynomial.rename (Fin.castAdd n : Fin m → Fin (m + n))).toRingHom =
      MvPolynomial.C.comp q := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [specializeBase]
  · intro i
    simp [specializeBase]

private theorem specializeBase_pushout (q : MvPolynomial (Fin m) k →+* F) (n : ℕ) :
    IsPushout
      (CommRingCat.ofHom
        (MvPolynomial.rename (Fin.castAdd n : Fin m → Fin (m + n))).toRingHom)
      (CommRingCat.ofHom q)
      (CommRingCat.ofHom (specializeBase q n))
      (CommRingCat.ofHom (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)) := by
  let t : PushoutCocone
      (CommRingCat.ofHom
        (MvPolynomial.rename (Fin.castAdd n : Fin m → Fin (m + n))).toRingHom)
      (CommRingCat.ofHom q) :=
    PushoutCocone.mk (CommRingCat.ofHom (specializeBase q n))
      (CommRingCat.ofHom (MvPolynomial.C : F →+* MvPolynomial (Fin n) F))
      (CommRingCat.hom_ext (specializeBase_comp q n))
  apply IsPushout.of_isColimit (c := t)
  apply PushoutCocone.isColimitAux'
  intro s
  let l := MvPolynomial.eval₂Hom s.inr.hom (fun j => s.inl (MvPolynomial.X (Fin.natAdd m j)))
  have h (f : MvPolynomial (Fin m) k) :
      s.inl (MvPolynomial.rename (Fin.castAdd n) f) = s.inr (q f) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) f
  refine ⟨CommRingCat.ofHom l, ?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro x
      simpa [t, l, specializeBase] using (h (MvPolynomial.C x)).symm
    · intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [t, l, specializeBase] using (h (MvPolynomial.X i)).symm
      · simp [t, l, specializeBase]
  · apply CommRingCat.hom_ext
    ext x
    simp [t, l]
  · intro f hl hr
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro x
      simpa [t, l] using DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) x
    · intro j
      simpa [t, l, specializeBase] using
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hl) (MvPolynomial.X (Fin.natAdd m j))

end PolynomialSpecialization

private def specializeAt (p : Aff k m) {d : ℕ} (h : n = d) :
    MvPolynomial (Fin (m + n)) k →+* MvPolynomial (Fin d) (ResField m p) :=
  (MvPolynomial.rename (Fin.cast h)).toRingHom.comp (specializeBase (residueCoordinate p) n)

private def fibreAmbient (p : Aff k m) {d : ℕ} (h : n = d) :
    Aff (ResField m p) d ⟶ Aff k (m + n) :=
  Spec.map (CommRingCat.ofHom (specializeAt p h))

private theorem fibreAmbient_isPullback (p : Aff k m) {d : ℕ} (h : n = d) :
    IsPullback (fibreAmbient p h) (affStr (ResField m p) d) (affProj m n)
      ((Aff k m).fromSpecResidueField p) := by
  subst d
  rw [← residueCoordinate_spec p]
  have hs : specializeAt p (rfl : n = n) = specializeBase (residueCoordinate p) n := by
    simp [specializeAt]
  rw [fibreAmbient, hs]
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (specializeBase_pushout (residueCoordinate p) n)

section ImmersionFibre

variable {A B C V W : Scheme.{0}} {a : A ⟶ B} {b : A ⟶ C}
  {f : B ⟶ W} {g : C ⟶ W} (s : IsPullback a b f g)
  (j : V ⟶ B)

private def fibreImmersion : reducedPullback (j ≫ f) g ⟶ A :=
  reducedPullbackMap (j ≫ f) g f g j (𝟙 _) rfl (Category.id_comp _).symm ≫
    schemeReductionMap _ ≫ s.isoPullback.inv

private theorem fibreImmersion_immersion [IsImmersion j] : IsImmersion (fibreImmersion s j) := by
  let := reducedPullbackMap_immersion (j ≫ f) g f g j (𝟙 _) rfl (Category.id_comp _).symm
  let := schemeReductionMap_isClosedImmersion (pullback f g)
  unfold fibreImmersion
  infer_instance

private theorem fibreImmersion_fst :
    fibreImmersion s j ≫ a = reducedPullbackFst (j ≫ f) g ≫ j := by
  simp only [fibreImmersion, Category.assoc, s.isoPullback_inv_fst]
  exact reducedPullbackMap_fst _ _ _ _ _ _ _ _

private theorem fibreImmersion_snd :
    fibreImmersion s j ≫ b = reducedPullbackSnd (j ≫ f) g := by
  simp only [fibreImmersion, Category.assoc, s.isoPullback_inv_snd]
  change _ ≫ reducedPullbackSnd f g = _
  rw [reducedPullbackMap_snd, Category.comp_id]

private theorem fibreImmersion_range :
    Set.range (fibreImmersion s j) = a ⁻¹' Set.range j := by
  let μ := pullback.map (j ≫ f) g f g j (𝟙 _) (𝟙 _)
    (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have e : fibreImmersion s j =
      schemeReductionMap (pullback (j ≫ f) g) ≫ μ ≫ s.isoPullback.inv := by
    rw [fibreImmersion, ← Category.assoc, reducedPullbackMap_reduction, Category.assoc]
  rw [e]
  change Set.range ((s.isoPullback.inv ∘ μ) ∘ schemeReductionMap _) = _
  rw [Set.range_comp, Set.range_eq_univ.mpr (schemeReductionMap_surjective _), Set.image_univ,
    Set.range_comp, Scheme.Pullback.range_map]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [Set.mem_preimage, ← Scheme.Hom.comp_apply, s.isoPullback_inv_fst] using hw.1
  · intro hz
    refine ⟨s.isoPullback.hom z, ⟨?_, ?_⟩, ?_⟩
    · simpa only [Set.mem_preimage, ← Scheme.Hom.comp_apply, s.isoPullback_hom_fst] using hz
    · exact ⟨pullback.snd f g (s.isoPullback.hom z), by simp⟩
    · rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl

end ImmersionFibre

namespace ConsPres

private theorem zeroAddDim (F : Type) [Field F] (n : ℕ) :
    n = (ConsSet.pt F).dim + n :=
  (Nat.zero_add n).symm

variable [CharZero k] {D : ConsSet k} {e : Bool}

/-- The constructible presentation over the residue field obtained by taking the fibre at a point. -/
def fibreAt (P : ConsPres D e) (p : Aff k D.dim) : ConsPres (ConsSet.pt (ResField D.dim p)) e where
  N := P.N
  Z := (fibreAmbient p (zeroAddDim _ P.N)) ⁻¹' P.Z
  isConstructible := IsConstructible.preimage (fibreAmbient p (zeroAddDim _ P.N)).continuous
    (fun _ _ _ => by
      intro _ _ _
      exact (TopologicalSpace.noetherianSpace_iff_isCompact.mp (aff_noetherianSpace _ _) _)) P.isConstructible
  liesOver := fun _ _ => Set.mem_univ _
  phase := specializeAt p (zeroAddDim _ P.N) P.phase
  phase_zero := fun h => by rw [P.phase_zero h, map_zero]

omit [CharZero k] in
private theorem polyPhase_spec {F : Type} [Field F]
    (r : MvPolynomial (Fin m) k →+* MvPolynomial (Fin n) F)
    (φ : MvPolynomial (Fin m) k) :
    (Spec.map (CommRingCat.ofHom r)).appTop.hom (polyPhase φ) = polyPhase (r φ) := by
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom r))) φ).symm

set_option maxHeartbeats 1000000 in
/-- Taking the fibre of the class of a presentation gives the class of its fibre presentation. -/
theorem fibreAt_cls (P : ConsPres D e) (p : D.carrier) :
    K0.fibre p P.cls = (P.fibreAt p.1).cls := by
  let S := P.set
  let F := ResField D.dim p.1
  let B (i : S.partition.index) := S.pieceAdm e i
  let j (i : S.partition.index) : (B i).1.Y.X ⟶ Aff k (D.dim + P.N) := (B i).1.map
  let A (i : S.partition.index) : Adm D e :=
    ⟨{ (B i).1.push P.proj with phase := (j i).appTop.hom (polyPhase P.phase) }, by
      by_cases h : e = true
      · exact Or.inl h
      · exact Or.inr (by
          change (j i).appTop.hom (polyPhase P.phase) = 0
          rw [P.phase_zero (Bool.eq_false_of_not_eq_true h), polyPhase, map_zero, map_zero])⟩
  let hj (i : S.partition.index) : IsImmersion (j i) := by
    change IsImmersion (reducedLocallyClosedInclusion _ (S.partition.locallyClosed i))
    exact reducedLocallyClosedInclusion_isImmersion _ _
  have hrange (i : S.partition.index) : Set.range (j i) = S.partition.piece i :=
    reducedLocallyClosedInclusion_range _ _
  have hpart (z : Aff k (D.dim + P.N)) : z ∈ P.Z ↔ ∃! i, z ∈ Set.range (j i) := by
    change z ∈ S.carrier ↔ _
    simpa only [hrange] using S.partition.partition z
  rw [P.cls_eq_sum A j (fun _ => rfl) (fun _ => rfl) (fun i y => (B i).1.mem y) hpart,
    map_sum]
  simp only [K0.fibre_cls]
  let h := zeroAddDim F P.N
  let s := fibreAmbient_isPullback p.1 h
  let j' (i : S.partition.index) :
      ((A i).fibre p.1).1.Y.X ⟶ Aff F ((ConsSet.pt F).dim + P.N) := fibreImmersion s (j i)
  let (i : S.partition.index) : IsImmersion (j' i) := fibreImmersion_immersion s (j i)
  have hrange' (i : S.partition.index) :
      Set.range (j' i) = fibreAmbient p.1 h ⁻¹' Set.range (j i) := fibreImmersion_range s (j i)
  symm
  apply (P.fibreAt p.1).cls_eq_sum (fun i => (A i).fibre p.1) j'
  · intro i
    rw [show (P.fibreAt p.1).proj.hom = affStr F ((ConsSet.pt F).dim + P.N) ≫ inv (affStr F 0) by
      apply (cancel_mono (affStr F 0)).mp
      change (P.fibreAt p.1).proj.hom ≫ affStr F (ConsSet.pt F).dim = _
      rw [(P.fibreAt p.1).proj.over, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      rfl]
    rw [← Category.assoc]
    change (fibreImmersion s (j i) ≫ affStr F ((ConsSet.pt F).dim + P.N)) ≫ _ = _
    rw [fibreImmersion_snd]
    rfl
  · intro i
    change (j' i).appTop.hom (polyPhase (specializeAt p.1 h P.phase)) = _
    rw [← polyPhase_spec (specializeAt p.1 h) P.phase, ← appTop_comp_apply]
    change ((fibreImmersion s (j i) ≫ fibreAmbient p.1 h).appTop).hom _ = _
    rw [fibreImmersion_fst, appTop_comp_apply]
    rfl
  · intro i y
    have hy : j' i y ∈ Set.range (j' i) := ⟨y, rfl⟩
    rw [hrange'] at hy
    exact Set.range_subset_iff.mpr ((B i).1.mem) hy
  · intro z
    change fibreAmbient p.1 h z ∈ P.Z ↔ ∃! i : S.partition.index, z ∈ Set.range (j' i)
    simp_rw [hrange', Set.mem_preimage]
    exact hpart (fibreAmbient p.1 h z)

section Points

variable {N : Type} [Field N] [IsAlgClosed N] [CharZero N] [Algebra k N]

/-- An extension field is an algebra over the residue field of any tuple that it contains. -/
@[instance_reducible]
def tupleResidueAlgebra (a : Fin D.dim → N) : Algebra (ResField D.dim (tuplePoint (k := k) a)) N :=
  (tupleResidueHom (k := k) a).toRingHom.toAlgebra

omit [CharZero k] [IsAlgClosed N] [CharZero N] in
private theorem fibreAt_eval (P : ConsPres D e) (a : Fin D.dim → N) (y : Fin P.N → N)
    {d : ℕ} (h : P.N = d) (f : MvPolynomial (Fin (D.dim + P.N)) k) :
    letI := tupleResidueAlgebra (k := k) a
    MvPolynomial.aeval (fun i => y (Fin.cast h.symm i)) (specializeAt (tuplePoint a) h f) =
      MvPolynomial.aeval (Fin.append a y) f := by
  subst d
  let := tupleResidueAlgebra (k := k) a
  have he : (MvPolynomial.aeval y).toRingHom.comp
      (specializeBase (residueCoordinate (tuplePoint (k := k) a)) P.N) =
        (MvPolynomial.aeval (Fin.append a y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, specializeBase, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      change tupleResidueHom a (residueCoordinate (tuplePoint a) (MvPolynomial.C x)) = _
      rw [tupleResidueHom_coordinate, MvPolynomial.aeval_C]
    · intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [RingHom.comp_apply, specializeBase, Fin.append_left,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
        rw [MvPolynomial.eval₂Hom_X', Fin.append_left, MvPolynomial.aeval_C]
        change tupleResidueHom (k := k) a
          (residueCoordinate (tuplePoint (k := k) a) (MvPolynomial.X i)) = _
        rw [tupleResidueHom_coordinate, MvPolynomial.aeval_X]
      · simp [specializeBase]
  simpa [specializeAt] using DFunLike.congr_fun he f

omit [IsAlgClosed N] [CharZero N] in
private theorem fibreAmbient_tuple (P : ConsPres D e) (a : Fin D.dim → N) (y : Fin P.N → N)
    {d : ℕ} (h : P.N = d) :
    letI := tupleResidueAlgebra (k := k) a
    fibreAmbient (tuplePoint a) h (tuplePoint (fun i => y (Fin.cast h.symm i))) =
      tuplePoint (k := k) (Fin.append a y) := by
  let := tupleResidueAlgebra (k := k) a
  apply PrimeSpectrum.ext
  ext f
  change MvPolynomial.aeval (fun i => y (Fin.cast h.symm i))
    (specializeAt (tuplePoint a) h f) = 0 ↔ MvPolynomial.aeval (Fin.append a y) f = 0
  rw [fibreAt_eval P a y h]

private def reindexDefObj {F : Type} [Field F] [Algebra F N] (A : DefObj F N e)
    {r : ℕ} (h : A.n = r) : DefObj F N e where
  n := r
  carrier := h ▸ A.carrier
  definable := by cases h; exact A.definable
  phase := h ▸ A.phase
  phase_definable := by cases h; exact A.phase_definable
  phase_zero := by cases h; exact A.phase_zero

omit [IsAlgClosed N] [CharZero N] in
private theorem reindexDefObj_eq {F : Type} [Field F] [Algebra F N] (A : DefObj F N e)
    {r : ℕ} (h : A.n = r) : reindexDefObj A h = A := by
  cases h
  rfl

omit [IsAlgClosed N] [CharZero N] in
private theorem reindexDefObj_mem {F : Type} [Field F] [Algebra F N] (A : DefObj F N e)
    {r : ℕ} (h : A.n = r) (v : Fin r → N) :
    v ∈ (reindexDefObj A h).carrier ↔ (fun i => v (Fin.cast h i)) ∈ A.carrier := by
  cases h
  rfl

omit [IsAlgClosed N] [CharZero N] in
private theorem reindexDefObj_phase {F : Type} [Field F] [Algebra F N] (A : DefObj F N e)
    {r : ℕ} (h : A.n = r) (v : Fin r → N) :
    (reindexDefObj A h).phase v = A.phase (fun i => v (Fin.cast h i)) := by
  cases h
  rfl

/-- The definable set with phase obtained by taking points of the fibre of a presentation. -/
def fibrePoints (P : ConsPres D e) (a : Fin D.dim → N) :
    letI := tupleResidueAlgebra (k := k) a
    DefObj (ResField D.dim (tuplePoint (k := k) a)) N e :=
  letI := tupleResidueAlgebra (k := k) a
  let Q := P.fibreAt (tuplePoint a)
  reindexDefObj (consPoints Q.Z Q.isConstructible Q.phase Q.phase_zero) (zeroAddDim _ P.N).symm

omit [IsAlgClosed N] [CharZero N] in
/-- Membership in the points of the fibre means that the full tuple belongs to the presentation. -/
theorem fibrePoints_mem (P : ConsPres D e) (a : Fin D.dim → N) (y : Fin P.N → N) :
    letI := tupleResidueAlgebra (k := k) a
    y ∈ (P.fibrePoints a).carrier ↔ tuplePoint (k := k) (Fin.append a y) ∈ P.Z := by
  let := tupleResidueAlgebra (k := k) a
  unfold fibrePoints
  rw [reindexDefObj_mem]
  change fibreAmbient (tuplePoint a) (zeroAddDim _ P.N)
    (tuplePoint (fun i => y (Fin.cast (zeroAddDim _ P.N).symm i))) ∈ P.Z ↔ _
  rw [fibreAmbient_tuple P a y]

omit [IsAlgClosed N] [CharZero N] in
/-- The phase on the points of the fibre is the phase of the presentation evaluated on the tuple. -/
theorem fibrePoints_phase (P : ConsPres D e) (a : Fin D.dim → N) (y : Fin P.N → N) :
    letI := tupleResidueAlgebra (k := k) a
    (P.fibrePoints a).phase y = MvPolynomial.aeval (Fin.append a y) P.phase := by
  let := tupleResidueAlgebra (k := k) a
  unfold fibrePoints
  rw [reindexDefObj_phase]
  exact fibreAt_eval P a y _ P.phase

/-- Equality of fibre classes gives equality of the definable classes of their points. -/
theorem fibrePoints_cls_eq (P Q : ConsPres D e) (a : Fin D.dim → N)
    (ha : tuplePoint (k := k) a ∈ D.carrier)
    (h : K0.fibre ⟨tuplePoint a, ha⟩ P.cls = K0.fibre ⟨tuplePoint a, ha⟩ Q.cls) :
    letI := tupleResidueAlgebra (k := k) a
    DefRing.cls (P.fibrePoints a) = DefRing.cls (Q.fibrePoints a) := by
  let := tupleResidueAlgebra (k := k) a
  rw [fibreAt_cls, fibreAt_cls] at h
  have hp := congrArg (K0.pts (ResField D.dim (tuplePoint (k := k) a)) N e) h
  simpa only [K0.pts_consPres, fibrePoints, reindexDefObj_eq] using hp

end Points

end ConsPres

end SpecializingHK.PaperIII.Section4
