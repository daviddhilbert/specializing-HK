import SpecializingHK.PaperIII.Section4.Exp
import SpecializingHK.PaperIII.Section4.RelAux3
import SpecializingHK.PaperIII.Section4.RelAux4
import SpecializingHK.PaperIII.Section4.RelAux7
import FourierSection4.BoundedFourierIFn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecializingHK.PaperI.Section2
open DiamondIntegral.Section2 DiamondIntegral.Section6
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S T : Setting M} {m : ℕ}

/-- Insert a tuple of base variables between the phase and the remaining coordinates. -/
def insertBaseTuple {n : ℕ} (a : Fin m → VF M) (x : Fin (1 + n) → VF M) :
    Fin ((1 + m) + n) → VF M :=
  Fin.append (Fin.append (x ∘ Fin.castAdd n) a) (x ∘ Fin.natAdd 1)

omit [M ⊨ Axioms.ACVF] in
private theorem insertBaseTuple_reindex {n : ℕ} (a : Fin m → VF M) (x : Fin (1 + n) → VF M) :
    Fin.append a x ∘ finCongr (Nat.add_assoc m 1 n) ∘ liftEquiv finAddFlip n = insertBaseTuple a x := by
  let d : Fin 1 → VF M := x ∘ Fin.castAdd n
  let y : Fin n → VF M := x ∘ Fin.natAdd 1
  have hx : x = Fin.append d y := by
    funext i
    exact Fin.addCases (fun _ => by simp [d]) (fun _ => by simp [y]) i
  have ha : Fin.append a (Fin.append d y) ∘ finCongr (Nat.add_assoc m 1 n) =
      Fin.append (Fin.append a d) y := (Fin.append_assoc a d y).symm
  change (Fin.append a x ∘ finCongr (Nat.add_assoc m 1 n)) ∘ liftEquiv finAddFlip n = _
  rw [hx, ha, append_liftEquiv, append_finAddFlip]
  simp only [insertBaseTuple, Function.comp_def, Fin.append_left, Fin.append_right]

/-- An object representing the slice of a term at its base variables, read over an extended base. -/
def phaseSliceHom (a : Fin m → VF M) (h : ((ext0 S a).C.base : Set M) ⊆ T.C.base)
    (X : Bounded.HomRep (M := M) (S.C.base : Set M) (1 + m)) :
    Bounded.HomRep (M := M) (T.C.base : Set M) 1 :=
  bcHom h (S.reduce.sliceHom a (reindexHom finAddFlip X))

/-- The representative obtained by slicing each term in the base variables. -/
def phaseSliceRep (a : Fin m → VF M) (h : ((ext0 S a).C.base : Set M) ⊆ T.C.base)
    (R : Bounded.Rep (M := M) (S.C.base : Set M) (1 + m)) :
    Bounded.Rep (M := M) (T.C.base : Set M) 1 :=
  ⟨R.pos.map (phaseSliceHom a h), R.neg.map (phaseSliceHom a h)⟩

/-- A sliced object contains precisely the points that lift to the original object over the fixed
base tuple. -/
theorem phaseSliceHom_mem (a : Fin m → VF M) (h : ((ext0 S a).C.base : Set M) ⊆ T.C.base)
    (X : Bounded.HomRep (M := M) (S.C.base : Set M) (1 + m))
    (x : Fin (1 + X.1) → VF M) (s : Fin X.2.labels → RVInfinity M) :
    (x, s) ∈ (phaseSliceHom a h X).2.carrier.carrier ↔ (insertBaseTuple a x, s) ∈ X.2.carrier.carrier := by
  change ((Fin.append a x ∘ finCongr (Nat.add_assoc m 1 X.1) ∘ liftEquiv finAddFlip X.1, s) :
    Mixed M ((1 + m) + X.1) X.2.labels) ∈ X.2.carrier.carrier ↔ _
  rw [insertBaseTuple_reindex]

/-- The form of a sliced object is the original form evaluated over the fixed base tuple. -/
theorem phaseSliceHom_form (a : Fin m → VF M) (h : ((ext0 S a).C.base : Set M) ⊆ T.C.base)
    (X : Bounded.HomRep (M := M) (S.C.base : Set M) (1 + m))
    (x : Fin (1 + X.1) → VF M) (s : Fin X.2.labels → RVInfinity M)
    (hx : (x, s) ∈ (phaseSliceHom a h X).2.carrier.carrier)
    (hX : (insertBaseTuple a x, s) ∈ X.2.carrier.carrier) :
    gammaMapValue (phaseSliceHom a h X).2.form ⟨(x, s), hx⟩ =
      gammaMapValue X.2.form ⟨(insertBaseTuple a x, s), hX⟩ := by
  exact gmv_congr X.2 hx hX (Prod.ext (insertBaseTuple_reindex a x) rfl)

/-- The sliced representative realizes the last slice extended to the chosen base. -/
theorem phaseSliceRep_eq_lastSlice (a : Fin m → VF M) (h : ((ext0 S a).C.base : Set M) ⊆ T.C.base)
    (R : Bounded.Rep (M := M) (S.C.base : Set M) (1 + m)) :
    (Quotient.mk _ (phaseSliceRep a h R) : T.Fun 1) =
      funBc (ext0 S a) T h (lastSlice S (Quotient.mk _ R) a) := by
  change (Quotient.mk _ (phaseSliceRep a h R) : T.Fun 1) =
    Quotient.mk _ (bcRep h (S.reduce.sliceRep a (reindexRep finAddFlip R)))
  congr 1
  simp only [phaseSliceRep, bcRep, Setting.sliceRep, reindexRep, List.map_map]
  rfl

variable {k F : Type} [Field k] [Field F] [CharZero k] [CharZero F] [Algebra k F]
variable [CharZero (VF M)] {L : LaurentSetting k M}

omit [CharZero (VF M)] in
/-- Fixing the base variables preserves the support bound and cutoff on the phase and the remaining
variables. -/
theorem IsCutoffB.phaseSlice {a : Fin m → VF M} (E : L.Ext F)
    (h : ((ext0 L.SetK a).C.base : Set M) ⊆ E.LF.SetK.C.base)
    {X : Bounded.HomRep (M := M) (L.S.base : Set M) (1 + m)}
    {C : Box 1} {B : Box m} {l' N : ℤ}
    (hX : L.IsCutoffB X.2 (C.append B) l' N) :
    E.LF.IsCutoffB (phaseSliceHom a h X).2 C l' N := by
  let n := X.1
  refine ⟨hX.1, ?_, ?_⟩
  · rintro ⟨x, s⟩ hp
    have hm := (phaseSliceHom_mem a h X x s).mp hp
    have hb := hX.2.1 _ hm
    refine ⟨fun i => ?_, fun i => ?_⟩
    · change (E.LF.vt ^ C.lo i).val ≤ vfValue (x (Fin.castAdd n i))
      simpa only [n, E.vt_eq, Box.append, Fin.append_left, insertBaseTuple, Function.comp_apply]
        using hb.1 (Fin.castAdd m i)
    · simpa only [E.vt_eq, insertBaseTuple, Fin.append_right, Function.comp_apply] using hb.2 i
  · intro x y s hy hy'
    change ∀ j : Fin 1, (E.LF.vt ^ C.hi j).val ≤ vfValue (y (Fin.castAdd n j)) at hy
    change ∀ j : Fin n, (E.LF.vt ^ N).val ≤ vfValue (y (Fin.natAdd 1 j)) at hy'
    have hadd : insertBaseTuple (n := n) a x + insertBaseTuple (n := n) 0 y =
        insertBaseTuple (n := n) a (x + y) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
        · simp [insertBaseTuple]
        · simp [insertBaseTuple]
      · simp [insertBaseTuple]
    have hV : ∀ i : Fin (1 + m), (L.vt ^ (C.append B).hi i).val ≤
        vfValue (insertBaseTuple (n := n) (0 : Fin m → VF M) y (Fin.castAdd n i)) := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [E.vt_eq, Box.append, Fin.append_left, insertBaseTuple, Function.comp_apply] using hy j
      · simpa only [Box.append, Fin.append_right, Fin.append_left, insertBaseTuple, Pi.zero_apply]
          using L.vt_zpow_le_vfValue_zero (B.hi j)
    have hN : ∀ i : Fin n, (L.vt ^ N).val ≤
        vfValue (insertBaseTuple (n := n) (0 : Fin m → VF M) y (Fin.natAdd (1 + m) i)) := by
      intro i
      simpa only [E.vt_eq, insertBaseTuple, Fin.append_right, Function.comp_apply] using hy' i
    have hstep := hX.2.2 (insertBaseTuple a x) (insertBaseTuple 0 y) s hV hN
    rw [hadd] at hstep
    have hmx := phaseSliceHom_mem a h X x s
    have hmy := phaseSliceHom_mem a h X (x + y) s
    refine ⟨hmx.trans (hstep.1.trans hmy.symm), ?_⟩
    intro hx hxy
    have hx' := hmx.mp hx
    have hxy' := hmy.mp hxy
    exact (phaseSliceHom_form a h X x s hx hx').trans
      ((hstep.2 hx' hxy').trans (phaseSliceHom_form a h X (x + y) s hxy hxy').symm)

omit [CharZero (VF M)] in
/-- Slicing a representative in its base variables preserves the cutoffs in the other variables. -/
theorem WorksB.phaseSlice {a : Fin m → VF M} (E : L.Ext F)
    (h : ((ext0 L.SetK a).C.base : Set M) ⊆ E.LF.SetK.C.base)
    {R : Bounded.Rep (M := M) (L.S.base : Set M) (1 + m)}
    {C : Box 1} {B : Box m} {l' N : ℤ} (hR : L.WorksB R (C.append B) l' N) :
    E.LF.WorksB (phaseSliceRep a h R) C l' N := by
  intro Y hY
  have hm : Y ∈ (R.pos ++ R.neg).map (phaseSliceHom a h) := by
    simpa only [List.map_append, phaseSliceRep] using hY
  obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hm
  exact (hR X hX).phaseSlice E h

section JetCoordinates

variable {C : Box 1} {B : Box m}

/-- Combining tuples of coefficients for two boxes gives the tuple for their appended box. -/
def appendJetCoeffs {F' : Type} (zC : ∀ i : Fin 1, Fin (C.hi i - C.lo i).toNat → F')
    (zB : ∀ i : Fin m, Fin (B.hi i - B.lo i).toNat → F') :
    ∀ i : Fin (1 + m), Fin ((C.append B).hi i - (C.append B).lo i).toNat → F' :=
  Fin.addCases
    (fun i j => zC i (Fin.cast (by simp only [Box.append, Fin.append_left]) j))
    (fun i j => zB i (Fin.cast (by simp only [Box.append, Fin.append_right]) j))

omit [CharZero (VF M)] in
/-- After appending boxes, the series point is the appended tuple of the two series points. -/
theorem jetTuple_appendJetCoeffs (E : L.Ext F)
    (zC : ∀ i : Fin 1, Fin (C.hi i - C.lo i).toNat → F)
    (zB : ∀ i : Fin m, Fin (B.hi i - B.lo i).toNat → F) :
    jetTuple E (C.append B) (appendJetCoeffs zC zB) =
      Fin.append (jetTuple E C zC) (jetTuple E B zB) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, jetTuple, appendJetCoeffs, Fin.addCases_left, Box.append]
    congr 1
    refine Finset.sum_equiv (finCongr ?_) (fun _ => by simp) ?_
    · simp only [Fin.append_left]
    · intro u _
      simp only [finCongr_apply, Fin.val_cast]
  · simp only [Fin.append_right, jetTuple, appendJetCoeffs, Fin.addCases_right, Box.append]
    congr 1
    refine Finset.sum_equiv (finCongr ?_) (fun _ => by simp) ?_
    · simp only [Fin.append_right]
    · intro u _
      simp only [finCongr_apply, Fin.val_cast]

/-- The canonical list of coordinates after moving the coefficients of the base variables to the
front. -/
def phaseFibreIdx (C : Box 1) (B : Box m) (d r : ℕ) :
    Fin (B.dim + (C.dim + d + r)) ≃ Fin ((C.append B).dim + d + r) :=
  (finCongr (by omega : B.dim + (C.dim + d + r) = ((B.dim + C.dim) + d) + r)).trans
    (liftEquiv (liftEquiv (C.appendIdxEquiv B) d) r)

private theorem phaseFibreIdx_base (C : Box 1) (B : Box m) (d r : ℕ) (i : Fin B.dim) :
    phaseFibreIdx C B d r (Fin.castAdd (C.dim + d + r) i) =
      Fin.castAdd r (Fin.castAdd d (C.appendIdxEquiv B (Fin.castAdd C.dim i))) := by
  unfold phaseFibreIdx
  rw [Equiv.trans_apply]
  have he : finCongr (by omega : B.dim + (C.dim + d + r) = (B.dim + C.dim + d) + r)
      (Fin.castAdd (C.dim + d + r) i) =
        Fin.castAdd r (Fin.castAdd d (Fin.castAdd C.dim i)) := Fin.ext rfl
  rw [he]
  simp [liftEquiv]

private theorem phaseFibreIdx_phase (C : Box 1) (B : Box m) (d r : ℕ) (i : Fin C.dim) :
    phaseFibreIdx C B d r (Fin.natAdd B.dim (Fin.castAdd r (Fin.castAdd d i))) =
      Fin.castAdd r (Fin.castAdd d (C.appendIdxEquiv B (Fin.natAdd B.dim i))) := by
  unfold phaseFibreIdx
  rw [Equiv.trans_apply]
  have he : finCongr (by omega : B.dim + (C.dim + d + r) = (B.dim + C.dim + d) + r)
      (Fin.natAdd B.dim (Fin.castAdd r (Fin.castAdd d i))) =
        Fin.castAdd r (Fin.castAdd d (Fin.natAdd B.dim i)) := Fin.ext rfl
  rw [he]
  simp [liftEquiv]

private theorem phaseFibreIdx_remaining (C : Box 1) (B : Box m) {d : ℕ} (r : ℕ) (i : Fin d) :
    phaseFibreIdx C B d r (Fin.natAdd B.dim (Fin.castAdd r (Fin.natAdd C.dim i))) =
      Fin.castAdd r (Fin.natAdd (C.append B).dim i) := by
  unfold phaseFibreIdx
  rw [Equiv.trans_apply]
  have he : finCongr (by omega : B.dim + (C.dim + d + r) = (B.dim + C.dim + d) + r)
      (Fin.natAdd B.dim (Fin.castAdd r (Fin.natAdd C.dim i))) =
        Fin.castAdd r (Fin.natAdd (B.dim + C.dim) i) := Fin.ext (by simp; omega)
  rw [he]
  simp [liftEquiv]

private theorem jetCoordsB_idx {F' : Type} {a n r : ℕ} (V : Box a) (l' N : ℤ)
    (z : ∀ i : Fin a, Fin (V.hi i - V.lo i).toNat → F')
    (z' : Fin n → Fin (N - l').toNat → F') (ξ : Fin r → F')
    (i : Fin a) (j : Fin (V.hi i - V.lo i).toNat) :
    jetCoordsB V l' N z z' ξ (Fin.castAdd r (Fin.castAdd (n * (N - l').toNat) (V.idx i j))) =
      z i j := by
  simp only [jetCoordsB, Fin.append_left]
  let f : (Σ i, Fin (V.hi i - V.lo i).toNat) ≃ Fin V.dim := finSigmaFinEquiv
  exact congrArg (fun p => z p.1 p.2) (f.symm_apply_apply ⟨i, j⟩)

private theorem phaseFibreIdx_labels (C : Box 1) (B : Box m) (d : ℕ) {r : ℕ} (i : Fin r) :
    phaseFibreIdx C B d r (Fin.natAdd B.dim (Fin.natAdd (C.dim + d) i)) =
      Fin.natAdd ((C.append B).dim + d) i := by
  unfold phaseFibreIdx
  rw [Equiv.trans_apply]
  have he : finCongr (by omega : B.dim + (C.dim + d + r) = (B.dim + C.dim + d) + r)
      (Fin.natAdd B.dim (Fin.natAdd (C.dim + d) i)) =
        Fin.natAdd (B.dim + C.dim + d) i := Fin.ext (by simp; omega)
  rw [he]
  simp [liftEquiv]

/-- Reading the reordered jet coordinates gives the base coefficients followed by the sliced jet
coordinates. -/
theorem jetCoordsB_phaseFibre {F' : Type} {n r : ℕ} (l' N : ℤ)
    (zC : ∀ i : Fin 1, Fin (C.hi i - C.lo i).toNat → F')
    (zB : ∀ i : Fin m, Fin (B.hi i - B.lo i).toNat → F')
    (z' : Fin n → Fin (N - l').toNat → F') (ξ : Fin r → F') :
    jetCoordsB (C.append B) l' N (appendJetCoeffs zC zB) z' ξ ∘
      phaseFibreIdx C B (n * (N - l').toNat) r =
        Fin.append (fun u : Fin B.dim => zB (finSigmaFinEquiv.symm u).1 (finSigmaFinEquiv.symm u).2)
          (jetCoordsB C l' N zC z' ξ) := by
  funext i
  refine Fin.addCases (fun u => ?_) (fun v => ?_) i
  · simp only [Function.comp_apply, phaseFibreIdx_base, Box.appendIdxEquiv_castAdd,
      Fin.append_left, jetCoordsB_idx, appendJetCoeffs, Fin.addCases_right]
    rfl
  · rw [Fin.append_right]
    refine Fin.addCases (fun v' => ?_) (fun t => ?_) v
    · refine Fin.addCases (fun c => ?_) (fun e => ?_) v'
      · rw [Function.comp_apply, phaseFibreIdx_phase, Box.appendIdxEquiv_natAdd, jetCoordsB_idx]
        simp only [appendJetCoeffs, Fin.addCases_left, jetCoordsB, Fin.append_left]
        rfl
      · simp only [Function.comp_apply, phaseFibreIdx_remaining, jetCoordsB, Fin.append_left, Fin.append_right]
    · simp only [Function.comp_apply, phaseFibreIdx_labels, jetCoordsB, Fin.append_right]

omit [CharZero (VF M)] in
/-- The series and residue coordinates of a sliced point give the original point after inserting
the fixed base tuple. -/
theorem jetPointB_phaseFibre {n r : ℕ} {F' : Type} [Field F'] [CharZero F']
    [Algebra F F'] [Algebra k F'] [IsScalarTower k F F']
    (E : L.Ext F) (E' : E.LF.Ext F') (a : Fin m → VF M) (l' N : ℤ)
    (γ : Fin r → WithTop ℤ)
    (zC : ∀ i : Fin 1, Fin (C.hi i - C.lo i).toNat → F')
    (zB : ∀ i : Fin m, Fin (B.hi i - B.lo i).toNat → F')
    (z' : Fin n → Fin (N - l').toNat → F') (ξ : Fin r → F')
    (ha : jetTuple (E.trans E') B zB = a) :
    jetPointB (E.trans E') (C.append B) l' N γ (appendJetCoeffs zC zB) z' ξ =
      (insertBaseTuple a (jetPointB E' C l' N γ zC z' ξ).1,
        (jetPointB E' C l' N γ zC z' ξ).2) := by
  apply Prod.ext
  · simp only [jetPointB, jetTuple_appendJetCoeffs, ha, insertBaseTuple]
    have hphase : jetTuple (E.trans E') C zC = jetTuple E' C zC := rfl
    rw [hphase]
    congr 1
    · congr 1
      funext i
      simp only [Function.comp_apply, Fin.append_left]
    · funext i
      simp only [Function.comp_apply, Fin.append_right]
      rfl
  · change (jetPoint (E.trans E') 0 1 γ (fun i : Fin 0 => i.elim0) ξ).2 =
      (jetPoint E' 0 1 γ (fun i : Fin 0 => i.elim0) ξ).2
    rfl

/-- The jet coefficients of the sliced object describe the fibre of the original jet locus at the
fixed base point. -/
theorem phaseSlice_coeffMembership (p : Aff k B.dim) (E : L.Ext (ResField B.dim p))
    (h : ((ext0 L.SetK (pointTuple p E)).C.base : Set M) ⊆ E.LF.SetK.C.base)
    {F' : Type} [Field F'] [CharZero F'] [Algebra (ResField B.dim p) F']
    [Algebra k F'] [IsScalarTower k (ResField B.dim p) F'] (E' : E.LF.Ext F')
    (X : Bounded.HomRep (M := M) (L.S.base : Set M) (1 + m)) (l' N : ℤ)
    (γ : Fin X.2.labels → WithTop ℤ) (v : ℚ)
    (zC : ∀ i : Fin 1, Fin (C.hi i - C.lo i).toNat → F')
    (z' : Fin X.1 → Fin (N - l').toNat → F') (ξ : Fin X.2.labels → F') :
    tuplePoint (k := ResField B.dim p) (jetCoordsB C l' N zC z' ξ) ∈
      E.LF.coeffSetB (phaseSliceHom (pointTuple p E) h X).2 C l' N γ v ↔
    tuplePoint (k := k)
      (Fin.append (fun i => algebraMap (ResField B.dim p) F' (residueCoordinate p (MvPolynomial.X i)))
        (jetCoordsB C l' N zC z' ξ) ∘ (phaseFibreIdx C B (X.1 * (N - l').toNat) X.2.labels).symm) ∈
      L.coeffSetB X.2 (C.append B) l' N γ v := by
  let F₀ := ResField B.dim p
  let a := pointTuple p E
  let Xₐ := phaseSliceHom a h X
  let e := phaseFibreIdx C B (X.1 * (N - l').toNat) X.2.labels
  let zB : ∀ i : Fin m, Fin (B.hi i - B.lo i).toNat → F' :=
    fun i j => algebraMap F₀ F' (residueCoordinate p (MvPolynomial.X (B.idx i j)))
  have hB : jetTuple (E.trans E') B zB = a := by
    funext i
    change E'.LF.ι (∑ j : Fin (B.hi i - B.lo i).toNat,
        HahnSeries.single (B.lo i + (j : ℤ))
          (algebraMap F₀ F' (residueCoordinate p (MvPolynomial.X (B.idx i j))))) =
      E.LF.ι (∑ j : Fin (B.hi i - B.lo i).toNat,
        HahnSeries.single (B.lo i + (j : ℤ))
          (((Aff k B.dim).Γevaluation p).hom
            ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin B.dim) k))).inv.hom
              (MvPolynomial.X (B.idx i j)))))
    rw [← sum_single_map (algebraMap F₀ F'), E'.comp]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact residueCoordinate_eq_Γevaluation p (MvPolynomial.X (B.idx i j))
  have hvec : jetCoordsB (C.append B) l' N (appendJetCoeffs zC zB) z' ξ ∘ e =
      Fin.append (fun i => algebraMap F₀ F' (residueCoordinate p (MvPolynomial.X i)))
        (jetCoordsB C l' N zC z' ξ) := by
    rw [jetCoordsB_phaseFibre]
    congr 1
    funext i
    unfold zB Box.idx
    rw [finSigmaFinEquiv.apply_symm_apply]
  have heq : Fin.append (fun i => algebraMap F₀ F' (residueCoordinate p (MvPolynomial.X i)))
      (jetCoordsB C l' N zC z' ξ) ∘ e.symm =
        jetCoordsB (C.append B) l' N (appendJetCoeffs zC zB) z' ξ := by
    rw [← hvec]
    funext u
    change jetCoordsB (C.append B) l' N (appendJetCoeffs zC zB) z' ξ (e (e.symm u)) = _
    rw [e.apply_symm_apply]
  change tuplePoint (k := F₀) (jetCoordsB C l' N zC z' ξ) ∈ E.LF.coeffSetB Xₐ.2 C l' N γ v ↔
    tuplePoint (k := k) (Fin.append (fun i => algebraMap F₀ F' (residueCoordinate p (MvPolynomial.X i)))
      (jetCoordsB C l' N zC z' ξ) ∘ e.symm) ∈ L.coeffSetB X.2 (C.append B) l' N γ v
  rw [heq, (E.LF.coeffSetB_spec Xₐ.2 C l' N γ v).2 F' E' zC z' ξ,
    (L.coeffSetB_spec X.2 (C.append B) l' N γ v).2 F' (E.trans E') (appendJetCoeffs zC zB) z' ξ]
  let u := jetPointB E' C l' N γ zC z' ξ
  let w := jetPointB (E.trans E') (C.append B) l' N γ (appendJetCoeffs zC zB) z' ξ
  have hw : w = (insertBaseTuple a u.1, u.2) := jetPointB_phaseFibre E E' a l' N γ zC zB z' ξ hB
  have hm : u ∈ Xₐ.2.carrier.carrier ↔ w ∈ X.2.carrier.carrier :=
    (phaseSliceHom_mem a h X u.1 u.2).trans (Iff.of_eq (congrArg (· ∈ X.2.carrier.carrier) hw.symm))
  have hf (hu : u ∈ Xₐ.2.carrier.carrier) (hw' : w ∈ X.2.carrier.carrier) :
      gammaMapValue Xₐ.2.form ⟨u, hu⟩ = gammaMapValue X.2.form ⟨w, hw'⟩ :=
    (phaseSliceHom_form a h X u.1 u.2 hu ((phaseSliceHom_mem a h X u.1 u.2).mp hu)).trans
      (gmv_congr X.2 _ hw' hw.symm)
  constructor
  · rintro ⟨h₁, h₂, hu, h₃⟩
    exact ⟨h₁, h₂, hm.mp hu, (hf hu (hm.mp hu)).symm.trans h₃⟩
  · rintro ⟨h₁, h₂, hw', h₃⟩
    exact ⟨h₁, h₂, hm.mpr hw', (hf (hm.mpr hw') hw').trans h₃⟩

private theorem jetCoordsB_unpack {F' : Type} {n r : ℕ} (V : Box 1) (l' N : ℤ)
    (y : Fin (V.dim + n * (N - l').toNat + r) → F') :
    jetCoordsB V l' N
      (fun i j => y (Fin.castAdd r (Fin.castAdd (n * (N - l').toNat) (V.idx i j))))
      (fun i j => y (Fin.castAdd r (Fin.natAdd V.dim (finProdFinEquiv (i, j)))))
      (fun i => y (Fin.natAdd (V.dim + n * (N - l').toNat) i)) = y := by
  funext u
  refine Fin.addCases (fun v => ?_) (fun c => ?_) u
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) v
    · simp only [jetCoordsB, Fin.append_left, Box.idx, Sigma.eta, Equiv.apply_symm_apply]
    · simp only [jetCoordsB, Fin.append_left, Fin.append_right, Prod.mk.eta, Equiv.apply_symm_apply]
  · simp only [jetCoordsB, Fin.append_right]

private theorem fibre_phasePush_coeff {s : ℕ} {D C₀ : ConsSet k}
    (p : (ConsSet.univ k s).carrier) {C₁ D₁ : ConsSet (ResField s p.1)}
    (ρ : ConsSet.Hom C₀ D) (π : ConsSet.Hom D (ConsSet.univ k s))
    (ρₐ : ConsSet.Hom C₁ D₁)
    (φ : MvPolynomial (Fin D.dim) k) (φₐ : MvPolynomial (Fin D₁.dim) (ResField s p.1))
    (ψ : MvPolynomial (Fin C₀.dim) k) (ψₐ : MvPolynomial (Fin C₁.dim) (ResField s p.1))
    (hφ : ρ.hom.appTop.hom (polyPhase φ) = polyPhase ψ)
    (hφₐ : ρₐ.hom.appTop.hom (polyPhase φₐ) = polyPhase ψₐ)
    (e : Fin (s + C₁.dim) ≃ Fin C₀.dim)
    (hproj : (ρ.comp π).hom = renameMap (e ∘ Fin.castAdd C₁.dim))
    {F' : Type} [Field F'] [IsAlgClosed F'] [CharZero F'] [Algebra k F']
    [Algebra (ResField s p.1) F'] [IsScalarTower k (ResField s p.1) F']
    (hpts : ∀ y : Fin C₁.dim → F',
      let a : Fin s → F' := fun i => algebraMap (ResField s p.1) F' (residueCoordinate p.1 (MvPolynomial.X i))
      (tuplePoint (k := ResField s p.1) y ∈ C₁.carrier ↔
        tuplePoint (k := k) (Fin.append a y ∘ e.symm) ∈ C₀.carrier) ∧
      (MvPolynomial.aeval y ψₐ = MvPolynomial.aeval (Fin.append a y ∘ e.symm) ψ)) :
    K0.fibre p (K0.phasePush π φ (K0.consClass (e := false) ρ)) =
      K0.phasePush D₁.toPt φₐ (K0.consClass (e := false) ρₐ) := by
  rw [K0.phasePush_consClass π ρ φ ψ hφ, K0.phasePush_consClass D₁.toPt ρₐ φₐ ψₐ hφₐ,
    ConsSet.Hom.eq_toPt (ρₐ.comp D₁.toPt)]
  exact K0.fibre_phased_renamed p C₁ (ρ.comp π) e hproj ψ ψₐ hpts

set_option maxHeartbeats 4000000 in
/-- Taking a fibre after projecting away the phase box gives the phase-weighted class of the
sliced coefficient locus. -/
theorem phaseSlice_coeff_fibre (p : (coeffSpace (k := k) B).carrier) (E : L.Ext (ResField B.dim p.1))
    (h : ((ext0 L.SetK (pointTuple p.1 E)).C.base : Set M) ⊆ E.LF.SetK.C.base)
    (π : ConsSet.Hom (coeffSpace (k := k) (C.append B)) (coeffSpace B))
    (hπ : π.hom = renameMap (C.appendIdxEquiv B ∘ Fin.castAdd C.dim))
    (u : Fin C.dim)
    (X : Bounded.HomRep (M := M) (L.S.base : Set M) (1 + m)) (l' N : ℤ)
    (γ : Fin X.2.labels → WithTop ℤ) (v : ℚ) :
    K0.fibre p (K0.phasePush π (MvPolynomial.X (C.appendIdxEquiv B (Fin.natAdd B.dim u)))
      (K0.consClass (e := false) (L.coeffProjB X.2 (C.append B) l' N γ v))) =
    K0.phasePush (coeffSpace (k := ResField B.dim p.1) C).toPt (MvPolynomial.X u)
      (K0.consClass (e := false)
        (E.LF.coeffProjB (phaseSliceHom (pointTuple p.1 E) h X).2 C l' N γ v)) := by
  let F₀ := ResField B.dim p.1
  let F' := AlgebraicClosure F₀
  have : CharZero F' := Algebra.charZero_of_charZero F₀ F'
  obtain ⟨E'⟩ := E.LF.exists_ext_algebraicClosure
  let Xₐ := phaseSliceHom (pointTuple p.1 E) h X
  let d := X.1 * (N - l').toNat
  let r := X.2.labels
  let ρ := L.coeffProjB X.2 (C.append B) l' N γ v
  let ρₐ := E.LF.coeffProjB Xₐ.2 C l' N γ v
  let πₐ := (coeffSpace (k := F₀) C).toPt
  let u₀ := C.appendIdxEquiv B (Fin.natAdd B.dim u)
  let e := phaseFibreIdx C B d r
  let w := Fin.castAdd r (Fin.castAdd d u₀)
  let wₐ := Fin.castAdd r (Fin.castAdd d u)
  have hφ : ρ.hom.appTop.hom (polyPhase (MvPolynomial.X u₀)) = polyPhase (MvPolynomial.X w) := by
    change (renameMap (k := k) (fun i : Fin (C.append B).dim => Fin.castAdd r (Fin.castAdd d i))).appTop.hom
      (polyGlobal (MvPolynomial.X u₀)) = polyGlobal (MvPolynomial.X w)
    rw [renameMap_appTop_polyGlobal, MvPolynomial.rename_X]
  have hφₐ : ρₐ.hom.appTop.hom (polyPhase (MvPolynomial.X u)) = polyPhase (MvPolynomial.X wₐ) := by
    change (renameMap (k := F₀) (fun i : Fin C.dim => Fin.castAdd r (Fin.castAdd d i))).appTop.hom
      (polyGlobal (MvPolynomial.X u)) = polyGlobal (MvPolynomial.X wₐ)
    rw [renameMap_appTop_polyGlobal, MvPolynomial.rename_X]
  have hproj : (ρ.comp π).hom = renameMap (k := k) (e ∘ Fin.castAdd (C.dim + d + r)) := by
    change renameMap (k := k) (fun i : Fin (C.append B).dim => Fin.castAdd r (Fin.castAdd d i)) ≫
      π.hom = _
    rw [hπ, renameMap_comp]
    exact congrArg (renameMap (k := k)) (funext fun i => (phaseFibreIdx_base C B d r i).symm)
  change K0.fibre p (K0.phasePush π (MvPolynomial.X u₀) (K0.consClass (e := false) ρ)) =
    K0.phasePush πₐ (MvPolynomial.X u) (K0.consClass (e := false) ρₐ)
  refine fibre_phasePush_coeff p ρ π ρₐ _ _ _ _ hφ hφₐ e hproj (F' := F') (fun y => ?_)
  refine ⟨?_, ?_⟩
  · let zC : ∀ i : Fin 1, Fin (C.hi i - C.lo i).toNat → F' :=
      fun i j => y (Fin.castAdd r (Fin.castAdd d (C.idx i j)))
    let z' : Fin X.1 → Fin (N - l').toNat → F' :=
      fun i j => y (Fin.castAdd r (Fin.natAdd C.dim (finProdFinEquiv (i, j))))
    let ξ : Fin r → F' := fun i => y (Fin.natAdd (C.dim + d) i)
    have hy : jetCoordsB C l' N zC z' ξ = y := jetCoordsB_unpack C l' N y
    have hm := phaseSlice_coeffMembership p.1 E h E' X l' N γ v zC z' ξ
    rw [hy] at hm
    exact hm
  · simp only [MvPolynomial.aeval_X, Function.comp_apply]
    have he : e.symm w = Fin.natAdd B.dim wₐ := by
      apply e.symm_apply_eq.mpr
      exact (phaseFibreIdx_phase C B d r u).symm
    let y₀ : Fin (C.dim + d + r) → F' := y
    let a : Fin B.dim → F' := fun i => algebraMap F₀ F' (residueCoordinate p.1 (MvPolynomial.X i))
    change y₀ wₐ = Fin.append a y₀ (e.symm w)
    exact (Fin.append_right a y₀ wₐ).symm.trans (congrArg (Fin.append a y₀) he.symm)

end JetCoordinates

private theorem relObj_support {m n : ℕ} (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n))
    (B : Box m) (l' N : ℤ) :
    (Function.support fun p : (Fin X.labels → WithTop ℤ) × ℚ =>
      Kι _ false (K0.consClass (L.coeffProjB X B l' N p.1 p.2)) *
        KL _ false ((n : ℚ) / 2 - (n : ℚ) * N - p.2)).Finite := by
  refine (L.coeffSetB_finite X B l' N).subset ?_
  intro p hp
  by_contra he
  apply hp
  change ¬ (L.coeffSetB X B l' N p.1 p.2).Nonempty at he
  rw [Set.not_nonempty_iff_eq_empty] at he
  dsimp only
  rw [K0.consClass_empty (L.coeffProjB X B l' N p.1 p.2) he, map_zero, zero_mul]

private theorem phaseSlice_obj_fibre {C : Box 1} {B : Box m}
    (p : (coeffSpace (k := k) B).carrier) (E : L.Ext (ResField B.dim p.1))
    (h : ((ext0 L.SetK (pointTuple p.1 E)).C.base : Set M) ⊆ E.LF.SetK.C.base)
    (π : ConsSet.Hom (coeffSpace (k := k) (C.append B)) (coeffSpace B))
    (hπ : π.hom = renameMap (C.appendIdxEquiv B ∘ Fin.castAdd C.dim))
    (u : Fin C.dim)
    (X : Bounded.HomRep (M := M) (L.S.base : Set M) (1 + m)) (l' N : ℤ) :
    KR.fibre p (KR.phasePush π (MvPolynomial.X (C.appendIdxEquiv B (Fin.natAdd B.dim u)))
      (L.relClassObj X.2 (C.append B) l' N)) =
    KR.phasePush (coeffSpace (k := ResField B.dim p.1) C).toPt (MvPolynomial.X u)
      (E.LF.relClassObj (phaseSliceHom (pointTuple p.1 E) h X).2 C l' N) := by
  let Xₐ := phaseSliceHom (pointTuple p.1 E) h X
  let φ := MvPolynomial.X (R := k) (C.appendIdxEquiv B (Fin.natAdd B.dim u))
  let φₐ := MvPolynomial.X (R := ResField B.dim p.1) u
  let πₐ := (coeffSpace (k := ResField B.dim p.1) C).toPt
  let g := (KR.fibre p).toAddMonoidHom.comp (KR.phasePush (e := false) π φ).toAddMonoidHom
  change g (L.relClassObj X.2 (C.append B) l' N) = KR.phasePush πₐ φₐ (E.LF.relClassObj Xₐ.2 C l' N)
  rw [relClassObj, relClassObj, map_finsum g (relObj_support X.2 (C.append B) l' N),
    map_finsum (KR.phasePush πₐ φₐ) (relObj_support Xₐ.2 C l' N)]
  refine finsum_congr fun q => ?_
  let a := K0.consClass (e := false) (L.coeffProjB X.2 (C.append B) l' N q.1 q.2)
  let aₐ := K0.consClass (e := false) (E.LF.coeffProjB Xₐ.2 C l' N q.1 q.2)
  let t : ℚ := (X.1 : ℚ) / 2 - (X.1 : ℚ) * N - q.2
  change KR.fibre p (KR.phasePush π φ (Kι _ false a * KL _ false t)) =
    KR.phasePush πₐ φₐ (Kι _ false aₐ * KL _ false t)
  rw [mul_comm (Kι _ false a), mul_comm (Kι _ false aₐ),
    KR.phasePush_KL_mul, KR.phasePush_KL_mul, map_mul, KR.fibre, KR.map_L]
  have hf :
      KR.map (K0.fibreAlg p) (KR.phasePush π φ (Kι _ false a)) =
        KR.phasePush πₐ φₐ (Kι _ false aₐ) := by
    change KR.map (K0.fibreAlg p) (KRm.map (K0.phasePushLin π φ) (KRm.of 0 a)) =
      KRm.map (K0.phasePushLin πₐ φₐ) (KRm.of 0 aₐ)
    rw [KRm.map_of, KRm.map_of]
    change KR.map (K0.fibreAlg p) (Kι _ true (K0.phasePush π φ a)) =
      Kι _ true (K0.phasePush πₐ φₐ aₐ)
    rw [KR.map_ι]
    exact congrArg (Kι _ true) (phaseSlice_coeff_fibre p E h π hπ u X l' N q.1 q.2)
  rw [hf]
  rfl

/-- The fibre of the phase-weighted relative realization is the absolute phase-weighted
realization of the sliced representative. -/
theorem phaseSlice_relClass_fibre {C : Box 1} {B : Box m}
    (p : (coeffSpace (k := k) B).carrier) (E : L.Ext (ResField B.dim p.1))
    (h : ((ext0 L.SetK (pointTuple p.1 E)).C.base : Set M) ⊆ E.LF.SetK.C.base)
    (π : ConsSet.Hom (coeffSpace (k := k) (C.append B)) (coeffSpace B))
    (hπ : π.hom = renameMap (C.appendIdxEquiv B ∘ Fin.castAdd C.dim))
    (u : Fin C.dim)
    (R : Bounded.Rep (M := M) (L.S.base : Set M) (1 + m)) (l' N : ℤ) :
    KR.fibre p (KR.phasePush π (MvPolynomial.X (C.appendIdxEquiv B (Fin.natAdd B.dim u)))
      (L.relClass R (C.append B) l' N)) =
    KR.phasePush (coeffSpace (k := ResField B.dim p.1) C).toPt (MvPolynomial.X u)
      (E.LF.relClass (phaseSliceRep (pointTuple p.1 E) h R) C l' N) := by
  simp only [relClass, map_sub, map_list_sum, phaseSliceRep, List.map_map]
  apply congrArg₂ (fun x y : KExpPt (ResField B.dim p.1) => x - y)
  · exact congrArg List.sum (List.map_congr_left fun X _ => phaseSlice_obj_fibre p E h π hπ u X l' N)
  · exact congrArg List.sum (List.map_congr_left fun X _ => phaseSlice_obj_fibre p E h π hπ u X l' N)

end SpecializingHK.PaperIII.Section4.LaurentSetting
