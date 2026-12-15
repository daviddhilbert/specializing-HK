import SpecializingHK.PaperIII.Section4.PositivityAux2

/-!
# Phase negation of relative representatives
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section4.ResiduePurity
open SpecializingHK.PaperI.Section2
open DiamondIntegral.Section2 (VF RVInfinity vfValue)
open DiamondIntegral.Section6
open FourierSection2
open AlgebraicGeometry CategoryTheory Topology

namespace SpecializingHK.PaperIII.Section4

private def flip {A : Type*} [Neg A] {n : ℕ} (x : Fin n → A) : Fin n → A :=
  fun i => if i.val = 0 then -x i else x i

private theorem flip_add {A : Type*} [AddCommGroup A] {n : ℕ} (x y : Fin n → A) :
    flip (x + y) = flip x + flip y := by
  funext i
  simp only [flip, Pi.add_apply]
  split
  · exact neg_add _ _
  · rfl

-- The first block of an appended tuple contains the phase coordinate.
private theorem flip_append {A : Type*} [Neg A] {m n : ℕ} (x : Fin (1 + m) → A)
    (y : Fin n → A) : flip (Fin.append x y) = Fin.append (flip x) y := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [flip]
  · simp [flip]

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem value_flip {n : ℕ} (x : Fin n → VF M) (i : Fin n) :
    vfValue (flip x i) = vfValue (x i) := by
  unfold flip
  split
  · exact SpecialTransformations.Section9.vfValue_neg _
  · rfl

/-- The representative transport induced by negating the phase coordinate. -/
def phaseNegTransport (S : Setting M) (m : ℕ) :
    Bounded.Transport (M := M) (S.C.base : Set M) (1 + m) :=
  S.unaryTransportG 0 0 (-1) 0 (Or.inr rfl) (neg_ne_zero.mpr one_ne_zero)
    S.neg_one_mem_base S.zero_mem_base

private theorem phaseNegTransport_pt (S : Setting M) {m : ℕ} (x : Fin (1 + m) → VF M) :
    (phaseNegTransport S m).pt x = flip x := by
  change Function.update x 0 ((-1 : VF M)⁻¹ * (x 0 - 0 * x 0)) = flip x
  funext i
  by_cases h : i = 0
  · subst i
    simp [flip]
  · have hv : i.val ≠ 0 := fun hi => h (Fin.ext hi)
    simp [Function.update_of_ne h, flip, hv]

/-- The inverse point map of phase negation negates the phase and fixes the other coordinates. -/
theorem phaseNegTransport_pt_append (S : Setting M) {m : ℕ} (d : Fin 1 → VF M)
    (x : Fin m → VF M) : (phaseNegTransport S m).pt (Fin.append d x) = Fin.append (-d) x := by
  rw [phaseNegTransport_pt]
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · rw [Fin.eq_zero a]
    simp [flip]
  · simp [flip]

private theorem phaseNeg_mem (S : Setting M) {m n : ℕ}
    (X : DiamondCategory.VFObject (S.C.base : Set M) (1 + m + n))
    (x : Fin (1 + m + n) → VF M) (s : Fin X.labels → RVInfinity M) :
    (x, s) ∈ ((phaseNegTransport S m).push n X).carrier.carrier ↔
      (flip x, s) ∈ X.carrier.carrier := by
  let y : Fin (1 + m) → VF M := fun i => x (Fin.castAdd n i)
  let z : Fin n → VF M := fun i => x (Fin.natAdd (1 + m) i)
  have hx : Fin.append y z = x := Fin.append_castAdd_natAdd
  have e := (phaseNegTransport S m).mem_push_iff X y z s
  have he : (s ∘ Fin.cast
      (congrArg DiamondCategory.VFObject.labels ((phaseNegTransport S m).fibre n X y)).symm) = s := by
    funext i
    congr 1
  rw [he, phaseNegTransport_pt, ← flip_append, hx] at e
  exact e

private theorem phaseNeg_form (S : Setting M) {m n : ℕ}
    (X : DiamondCategory.VFObject (S.C.base : Set M) (1 + m + n))
    (x : Fin (1 + m + n) → VF M) (s : Fin X.labels → RVInfinity M)
    (hx : (x, s) ∈ ((phaseNegTransport S m).push n X).carrier.carrier)
    (hx' : (flip x, s) ∈ X.carrier.carrier) :
    gammaMapValue ((phaseNegTransport S m).push n X).form ⟨(x, s), hx⟩ =
      gammaMapValue X.form ⟨(flip x, s), hx'⟩ := by
  let y : Fin (1 + m) → VF M := fun i => x (Fin.castAdd n i)
  let z : Fin n → VF M := fun i => x (Fin.natAdd (1 + m) i)
  have h : Fin.append y z = x := Fin.append_castAdd_natAdd
  have hpt : Fin.append ((phaseNegTransport S m).pt y) z = flip x := by
    rw [phaseNegTransport_pt, ← flip_append, h]
  have he : (s ∘ Fin.cast
      (congrArg DiamondCategory.VFObject.labels ((phaseNegTransport S m).fibre n X y)).symm) = s := by
    funext i
    congr 1
  have ha : (Fin.append y z, s) ∈ ((phaseNegTransport S m).push n X).carrier.carrier := by
    rwa [h]
  have hb : (Fin.append ((phaseNegTransport S m).pt y) z, s ∘ Fin.cast
      (congrArg DiamondCategory.VFObject.labels ((phaseNegTransport S m).fibre n X y)).symm) ∈
      X.carrier.carrier := by rwa [hpt, he]
  have eq := (phaseNegTransport S m).form_push X y z s ha hb
  have hl : (⟨(Fin.append y z, s), ha⟩ : ((phaseNegTransport S m).push n X).carrier.carrier) =
      ⟨(x, s), hx⟩ := Subtype.ext (Prod.ext h rfl)
  have hr : (⟨_, hb⟩ : X.carrier.carrier) = ⟨(flip x, s), hx'⟩ :=
    Subtype.ext (Prod.ext hpt he)
  rw [hl, hr] at eq
  exact eq

namespace LaurentSetting

variable {k : Type} [Field k] [CharZero k] [CharZero (VF M)] (L : LaurentSetting k M)

omit [CharZero (VF M)] in
private theorem isCutoffB_phaseNeg {m n : ℕ}
    (X : DiamondCategory.VFObject (L.S.base : Set M) (1 + m + n))
    (B : Box (1 + m)) (l N : ℤ) (h : L.IsCutoffB X B l N) :
    L.IsCutoffB ((phaseNegTransport L.SetK m).push n X) B l N := by
  refine ⟨h.1, ?_, ?_⟩
  · rintro ⟨x, s⟩ hp
    simpa only [value_flip] using h.2.1 (flip x, s) ((phaseNeg_mem L.SetK X x s).mp hp)
  · intro x y s hy hz
    have e := h.2.2 (flip x) (flip y) s (by simpa only [value_flip]) (by simpa only [value_flip])
    rw [← flip_add] at e
    refine ⟨(phaseNeg_mem L.SetK X x s).trans
      (e.1.trans (phaseNeg_mem L.SetK X (x + y) s).symm), fun hx hxy => ?_⟩
    rw [phaseNeg_form L.SetK X x s hx ((phaseNeg_mem L.SetK X x s).mp hx),
      phaseNeg_form L.SetK X (x + y) s hxy ((phaseNeg_mem L.SetK X (x + y) s).mp hxy)]
    exact e.2 _ _

omit [CharZero (VF M)] in
/-- Negating the phase of a representative preserves its boxes and cutoffs. -/
theorem worksB_phaseNeg {m : ℕ} (R : Bounded.Rep (M := M) (L.S.base : Set M) (1 + m))
    (B : Box (1 + m)) (l N : ℤ) (h : L.WorksB R B l N) :
    L.WorksB (Bounded.Rep.push (phaseNegTransport L.SetK m) R) B l N := by
  intro Y hY
  rw [Bounded.Rep.push, ← List.map_append] at hY
  obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
  exact L.isCutoffB_phaseNeg X.2 B l N (h X hX)

end LaurentSetting
private theorem phasePush_push_star {k : Type} [Field k] {D D' : ConsSet k}
    (σ : ConsSet.Hom D D) (π : ConsSet.Hom D D')
    (p : MvPolynomial (Fin D.dim) k)
    (hπ : σ.hom ≫ π.hom = π.hom)
    (hp : (σ.hom.appTop).hom (polyPhase p) = -polyPhase p)
    (x : K0Var D) :
    K0.phasePush π p (K0.push σ x) = K0.star D' (K0.phasePush π p x) := by
  induction x using K0.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | neg x hx => simp [hx]
  | cls Y =>
    rw [K0.push_cls, K0.phasePush_cls, K0.phasePush_cls, K0.star_cls]
    have hY : Y.1.phase = 0 := Y.2.resolve_left (by decide)
    have hmap : ((Y.1.push σ).push π).map = (Y.1.push π).map := by
      change (Y.1.map ≫ σ.hom) ≫ π.hom = Y.1.map ≫ π.hom
      rw [Category.assoc, hπ]
    apply K0.cls_iso
    refine ⟨Iso.refl _, ?_, ?_⟩
    · change 𝟙 _ ≫ (Y.1.push π).map = ((Y.1.push σ).push π).map
      rw [Category.id_comp, hmap]
    · simp only [Iso.refl_hom, Scheme.Hom.id_appTop]
      change -(Y.1.phase + (Y.1.map.appTop).hom (polyPhase p)) =
        Y.1.phase + ((Y.1.map ≫ σ.hom).appTop).hom (polyPhase p)
      rw [appTop_comp_apply, hp, map_neg, hY, zero_add, zero_add]

private theorem phasePush_mul_L {k : Type} [Field k] {D D' : ConsSet k}
    (π : ConsSet.Hom D D') (p : MvPolynomial (Fin D.dim) k) (x : K0Var D) (q : ℚ) :
    KR.phasePush π p (Kι D false x * KL D false q) =
      Kι D' true (K0.phasePush π p x) * KL D' true q := by
  rw [KR.ι_mul_L, KR.ι_mul_L, KR.phasePush, KRm.map_of]
  rfl


namespace LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] [CharZero (VF M)] (L : LaurentSetting k M)

private def negateJet {F : Type*} [Neg F] {m : ℕ} (B : Box (1 + m))
    (z : (i : Fin (1 + m)) → Fin (B.hi i - B.lo i).toNat → F) :
    (i : Fin (1 + m)) → Fin (B.hi i - B.lo i).toNat → F :=
  fun i j => if i.val = 0 then -z i j else z i j

omit [CharZero (VF M)] in
private theorem jetTuple_negateJet {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) {m : ℕ} (B : Box (1 + m))
    (z : (i : Fin (1 + m)) → Fin (B.hi i - B.lo i).toNat → F) :
    jetTuple E B (negateJet B z) = flip (jetTuple E B z) := by
  funext i
  by_cases hi : i.val = 0
  · simp [jetTuple, negateJet, flip, hi, HahnSeries.single_neg, Finset.sum_neg_distrib]
  · simp [jetTuple, negateJet, flip, hi]

private def ambientPhaseSign {m : ℕ} (B : Box (1 + m)) (n r : ℕ) :
    Fin (B.dim + n + r) → Prop :=
  Fin.addCases (Fin.addCases (phaseCoeffSign B) (fun _ : Fin n => False)) (fun _ : Fin r => False)

private instance {m : ℕ} (B : Box (1 + m)) (n r : ℕ) :
    DecidablePred (ambientPhaseSign B n r) :=
  Classical.decPred _

omit [CharZero k] in
private theorem signedMap_jetCoords {F : Type} [Field F] [Algebra k F] {m n r : ℕ}
    (B : Box (1 + m)) (l N : ℤ)
    (z : (i : Fin (1 + m)) → Fin (B.hi i - B.lo i).toNat → F)
    (z' : Fin n → Fin (N - l).toNat → F) (ξ : Fin r → F) :
    signedMap k (ambientPhaseSign B (n * (N - l).toNat) r)
        (tuplePoint (k := k) (jetCoordsB B l N z z' ξ)) =
      tuplePoint (k := k) (jetCoordsB B l N (negateJet B z) z' ξ) := by
  rw [signedMap_tuplePoint]
  congr 1
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · simp [ambientPhaseSign, phaseCoeffSign, jetCoordsB, negateJet]
    · simp [ambientPhaseSign, jetCoordsB]
  · simp [ambientPhaseSign, jetCoordsB]

private theorem jetCoordsB_surjective {F : Type} {m n r : ℕ} (B : Box m) (l N : ℤ)
    (v : Fin (B.dim + n * (N - l).toNat + r) → F) :
    ∃ (z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F)
      (z' : Fin n → Fin (N - l).toNat → F) (ξ : Fin r → F),
      jetCoordsB B l N z z' ξ = v := by
  refine ⟨fun i j => v (Fin.castAdd r (Fin.castAdd (n * (N - l).toNat) (B.idx i j))),
    fun i j => v (Fin.castAdd r (Fin.natAdd B.dim (finProdFinEquiv (i, j)))),
    fun i => v (Fin.natAdd _ i), ?_⟩
  funext u
  refine Fin.addCases (fun u₁ => ?_) (fun u₂ => ?_) u
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) u₁
    · simp only [jetCoordsB, Fin.append_left, Box.idx, Sigma.eta, Equiv.apply_symm_apply]
    · simp only [jetCoordsB, Fin.append_left, Fin.append_right, Prod.mk.eta, Equiv.apply_symm_apply]
  · simp only [jetCoordsB, Fin.append_right]

private theorem coeffSetB_phaseNeg {m n : ℕ} (B : Box (1 + m)) (l N : ℤ)
    (X : DiamondCategory.VFObject (L.S.base : Set M) (1 + m + n))
    (γ : Fin X.labels → WithTop ℤ) (r : ℚ) :
    L.coeffSetB ((phaseNegTransport L.SetK m).push n X) B l N γ r =
      signedMap k (ambientPhaseSign B (n * (N - l).toNat) X.labels) '' L.coeffSetB X B l N γ r := by
  let neg := ambientPhaseSign B (n * (N - l).toNat) X.labels
  let g := signedMap k neg
  have hg : Function.Involutive g := fun x =>
    congrArg (fun f : Aff k _ ⟶ Aff k _ => f x) (signedMap_involutive (k := k) neg)
  have himg : g '' L.coeffSetB X B l N γ r = g ⁻¹' L.coeffSetB X B l N γ r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [Set.mem_preimage, hg]
    · intro hx
      exact ⟨g x, hx, hg x⟩
  rw [himg]
  refine constructible_eq_of_tuplePoints (k := k) (𝕂 := AlgebraicClosure k) _ _
    (L.coeffSetB_spec ((phaseNegTransport L.SetK m).push n X) B l N γ r).1
    (isConstructible_preimage_specMap (signedAlg k neg).toRingHom
      (L.coeffSetB_spec X B l N γ r).1) ?_
  intro v
  obtain ⟨z, z', ξ, rfl⟩ := jetCoordsB_surjective (r := X.labels) B l N v
  obtain ⟨E⟩ := L.exists_ext_algebraicClosure
  rw [(L.coeffSetB_spec ((phaseNegTransport L.SetK m).push n X) B l N γ r).2 _ E z z' ξ,
    Set.mem_preimage]
  change _ ↔ signedMap k neg (tuplePoint (k := k) (jetCoordsB B l N z z' ξ)) ∈ _
  have hflip := signedMap_jetCoords (k := k) (r := X.labels) B l N z z' ξ
  dsimp only [neg]
  erw [hflip, (L.coeffSetB_spec X B l N γ r).2 _ E (negateJet B z) z' ξ]
  have hj :
      jetPointB E B l N γ (negateJet B z) z' ξ =
        (flip (jetPointB E B l N γ z z' ξ).1, (jetPointB E B l N γ z z' ξ).2) := by
    unfold jetPointB
    rw [L.jetTuple_negateJet E, flip_append]
  rw [hj]
  refine and_congr_right' (and_congr_right' ?_)
  constructor
  · rintro ⟨h, hval⟩
    let y := jetPointB E B l N γ z z' ξ
    have hneg := (phaseNeg_mem L.SetK X y.1 y.2).mp h
    exact ⟨hneg, (phaseNeg_form L.SetK X y.1 y.2 h hneg).symm.trans hval⟩
  · rintro ⟨h, hval⟩
    let y := jetPointB E B l N γ z z' ξ
    have hneg := (phaseNeg_mem L.SetK X y.1 y.2).mpr h
    exact ⟨hneg, (phaseNeg_form L.SetK X y.1 y.2 hneg h).trans hval⟩

private theorem consClass_phaseNeg {m n : ℕ} (B : Box (1 + m)) (l N : ℤ)
    (X : DiamondCategory.VFObject (L.S.base : Set M) (1 + m + n))
    (γ : Fin X.labels → WithTop ℤ) (r : ℚ) :
    K0.consClass (e := false) (L.coeffProjB ((phaseNegTransport L.SetK m).push n X) B l N γ r) =
      K0.push (flipCoeff B) (K0.consClass (L.coeffProjB X B l N γ r)) := by
  let ρ := L.coeffProjB X B l N γ r
  let ρ' := L.coeffProjB ((phaseNegTransport L.SetK m).push n X) B l N γ r
  have hcomp : K0.consClass (e := false) (ρ.comp (flipCoeff B)) =
      K0.push (flipCoeff B) (K0.consClass ρ) := by
    unfold K0.consClass
    rw [K0.push_comp]
  rw [← hcomp]
  symm
  refine K0.consClass_closedImmersion_image (ρ.comp (flipCoeff B)) ρ'
    (signedMap k (ambientPhaseSign B (n * (N - l).toNat) X.labels)) ?_ (L.coeffSetB_phaseNeg B l N X γ r)
  change signedMap k _ ≫ renameMap (fun i : Fin B.dim =>
    Fin.castAdd X.labels (Fin.castAdd (n * (N - l).toNat) i)) =
      renameMap _ ≫ (flipCoeff B).hom
  exact signedMap_renameMap (ambientPhaseSign B (n * (N - l).toNat) X.labels) (phaseCoeffSign B)
    (fun i : Fin B.dim => Fin.castAdd X.labels (Fin.castAdd (n * (N - l).toNat) i))
    (by intro i; simp [ambientPhaseSign])

private theorem relativeTerms_finite {m n : ℕ} (B : Box m) (l N : ℤ)
    (X : DiamondCategory.VFObject (L.S.base : Set M) (m + n)) :
    (Function.support fun q : (Fin X.labels → WithTop ℤ) × ℚ =>
      Kι _ false (K0.consClass (L.coeffProjB X B l N q.1 q.2)) *
        KL _ false ((n : ℚ) / 2 - (n : ℚ) * N - q.2)).Finite := by
  refine (L.coeffSetB_finite X B l N).subset ?_
  intro q hq
  by_contra h
  apply hq
  have hempty : L.coeffSetB X B l N q.1 q.2 = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  dsimp only
  rw [K0.consClass_empty (L.coeffProjB X B l N q.1 q.2) hempty, map_zero, zero_mul]

private theorem phasePush_relClassObj_phaseNeg {m n : ℕ} (B : Box m) (l H : ℤ)
    (h : l < H) (hl : l ≤ 0) (hH : 0 < H) (l' N : ℤ)
    (X : DiamondCategory.VFObject (L.S.base : Set M) (1 + m + n)) :
    KR.phasePush (dropPhase l H h B) (degZeroPhase l H h hl hH B)
        (L.relClassObj ((phaseNegTransport L.SetK m).push n X) (phaseBox l H h B) l' N) =
      KR.star _ (KR.phasePush (dropPhase l H h B) (degZeroPhase l H h hl hH B)
        (L.relClassObj X (phaseBox l H h B) l' N)) := by
  let PB := phaseBox l H h B
  let π := dropPhase (k := k) l H h B
  let p := degZeroPhase (k := k) l H h hl hH B
  let starPhase := (KR.star (coeffSpace B)).toAddMonoidHom.comp (KR.phasePush (e := false) π p).toAddMonoidHom
  change KR.phasePush π p (L.relClassObj _ PB l' N) = starPhase (L.relClassObj X PB l' N)
  rw [relClassObj, relClassObj, map_finsum (KR.phasePush π p)
      (L.relativeTerms_finite PB l' N ((phaseNegTransport L.SetK m).push n X)),
    map_finsum starPhase (L.relativeTerms_finite PB l' N X)]
  apply finsum_congr
  intro q
  let w : ℚ := (n : ℚ) / 2 - (n : ℚ) * N - q.2
  let a : K0Var (coeffSpace PB) := K0.consClass (L.coeffProjB X PB l' N q.1 q.2)
  have ha := L.consClass_phaseNeg PB l' N X q.1 q.2
  change KR.phasePush π p
      (Kι _ false (K0.consClass (L.coeffProjB ((phaseNegTransport L.SetK m).push n X) PB l' N q.1 q.2)) *
        KL _ false w) = KR.star _ (KR.phasePush π p (Kι _ false a * KL _ false w))
  rw [ha, phasePush_mul_L, phasePush_mul_L, map_mul]
  have hstar := phasePush_push_star (flipCoeff PB) π p
    (flipCoeff_dropPhase l H h B) (flipCoeff_degZeroPhase l H h hl hH B) a
  rw [hstar]
  simp only [KR.star, KR.map_ι, KR.map_L]
  rfl

/-- Negating the phase in a representative negates the exponential phase of its relative realization. -/
theorem muExpRelOf_phaseNeg {m : ℕ} (R : Bounded.Rep (M := M) (L.S.base : Set M) (1 + m))
    (B : Box m) (l H : ℤ) (h : l < H) (hl : l ≤ 0) (hH : 0 < H) (l' N : ℤ) :
    L.muExpRelOf (Bounded.Rep.push (phaseNegTransport L.SetK m) R) B l H h hl hH l' N =
      KR.star _ (L.muExpRelOf R B l H h hl hH l' N) := by
  unfold muExpRelOf
  rw [map_mul]
  congr 1
  · exact (KR.map_L (K0.starAlg (coeffSpace B)) _).symm
  · simp only [relClass, Bounded.Rep.push, map_sub, map_list_sum, List.map_map]
    congr 1 <;> apply congrArg List.sum <;>
      apply List.map_congr_left <;> intro X _ <;>
      exact L.phasePush_relClassObj_phaseNeg B l H h hl hH l' N X.2

end LaurentSetting

end SpecializingHK.PaperIII.Section4
