import SpecializingHK.PaperIII.Section4.Exp
import FourierSection3.BoundedFubiniIFn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] {e : Bool} {D D' D'' : ConsSet k}

private theorem phasePush_postcomp₀ (π : ConsSet.Hom D D') (ρ : ConsSet.Hom D' D'')
    (φ : MvPolynomial (Fin D.dim) k) (x : K0 D e) :
    K0.push ρ (K0.phasePush π φ x) = K0.phasePush (π.comp ρ) φ x := by
  induction x using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]
  | cls Y =>
    rw [K0.phasePush_cls, K0.push_cls, K0.phasePush_cls]
    apply K0.cls_iso
    exact
      { iso := CategoryTheory.Iso.refl _
        «over» := by
          change 𝟙 _ ≫ (Y.1.map ≫ (π.hom ≫ ρ.hom)) = (Y.1.map ≫ π.hom) ≫ ρ.hom
          rw [Category.id_comp, Category.assoc]
        phase := appTop_id_apply _ }

private theorem phasePush_precomp₀ (π : ConsSet.Hom D D') (ρ : ConsSet.Hom D'' D)
    (φ : MvPolynomial (Fin D.dim) k) (ψ : MvPolynomial (Fin D''.dim) k)
    (hφ : ρ.hom.appTop.hom (polyPhase φ) = polyPhase ψ) (x : K0 D'' e) :
    K0.phasePush π φ (K0.push ρ x) = K0.phasePush (ρ.comp π) ψ x := by
  induction x using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]
  | cls Y =>
    rw [K0.push_cls, K0.phasePush_cls, K0.phasePush_cls]
    apply K0.cls_iso
    exact
      { iso := CategoryTheory.Iso.refl _
        «over» := by
          change 𝟙 _ ≫ (Y.1.map ≫ (ρ.hom ≫ π.hom)) = (Y.1.map ≫ ρ.hom) ≫ π.hom
          rw [Category.id_comp, Category.assoc]
        phase := by
          change (𝟙 _ : Y.1.Y.X ⟶ Y.1.Y.X).appTop.hom
            (Y.1.phase + Y.1.map.appTop.hom (polyPhase ψ)) =
            Y.1.phase + (Y.1.map ≫ ρ.hom).appTop.hom (polyPhase φ)
          rw [appTop_id_apply, appTop_comp_apply, hφ] }

/-- Pushing forward a class after adding a phase composes the two maps on the base. -/
theorem KR.push_phasePush (π : ConsSet.Hom D D') (ρ : ConsSet.Hom D' D'')
    (φ : MvPolynomial (Fin D.dim) k) (x : KR (K0 D e)) :
    KR.push ρ (KR.phasePush π φ x) = KR.phasePush (π.comp ρ) φ x := by
  obtain ⟨n, s, a, _, rfl⟩ := KRm.exists_decomp x
  simp only [KR.push, KR.phasePush, map_sum, KRm.map_of]
  refine Finset.sum_congr rfl fun q _ => congrArg (KRm.of ((q : ℚ) - n)) ?_
  exact phasePush_postcomp₀ π ρ φ (a q)

/-- Adding a phase after push-forward pulls the polynomial phase back to the source of that push-forward. -/
theorem KR.phasePush_push (π : ConsSet.Hom D D') (ρ : ConsSet.Hom D'' D)
    (φ : MvPolynomial (Fin D.dim) k) (ψ : MvPolynomial (Fin D''.dim) k)
    (hφ : ρ.hom.appTop.hom (polyPhase φ) = polyPhase ψ) (x : KR (K0 D'' e)) :
    KR.phasePush π φ (KR.push ρ x) = KR.phasePush (ρ.comp π) ψ x := by
  obtain ⟨n, s, a, _, rfl⟩ := KRm.exists_decomp x
  simp only [KR.push, KR.phasePush, map_sum, KRm.map_of]
  refine Finset.sum_congr rfl fun q _ => congrArg (KRm.of ((q : ℚ) - n)) ?_
  exact phasePush_precomp₀ π ρ φ ψ hφ (a q)

namespace LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable [CharZero k] [CharZero (DiamondIntegral.Section2.VF M)] (L : LaurentSetting k M)

/-- A box and cutoffs valid for two representatives are valid for their sum. -/
theorem WorksB.add {m : ℕ} {R R' : Bounded.Rep (M := M) (L.S.base : Set M) m}
    {B : Box m} {l N : ℤ} (h : L.WorksB R B l N) (h' : L.WorksB R' B l N) :
    L.WorksB (R.add R') B l N := by
  intro X hX
  simp only [Bounded.Rep.add, List.mem_append] at hX
  rcases hX with (hp | hp) | (hn | hn)
  · exact h X (List.mem_append_left _ hp)
  · exact h' X (List.mem_append_left _ hp)
  · exact h X (List.mem_append_right _ hn)
  · exact h' X (List.mem_append_right _ hn)

open DiamondIntegral.Section2 DiamondIntegral.Section6.DiamondCategory in
/-- A cutoff on a box implies that the fibres agree under translations by the associated product
of balls. -/
theorem IsCutoffB.fibresCo {m n : ℕ}
    {X : VFObject (M := M) (L.S.base : Set M) (m + n)} {B : Box m} {l N : ℤ}
    (h : L.IsCutoffB X B l N) (a a' : Fin m → VF M)
    (ha : ∀ i, (L.vt ^ B.hi i).val ≤ vfValue (a' i - a i)) :
    FourierSection3.Bdd.FibresCo X a a' := by
  have hh (z : Fin n → VF M) (s : Fin X.labels → RVInfinity M) :=
    h.2.2 (Fin.append a z) (Fin.append (a' - a) 0) s
      (fun i => by simpa only [Fin.append_left, Pi.sub_apply] using ha i)
      (fun i => by simpa only [Fin.append_right, Pi.zero_apply] using L.vt_zpow_le_vfValue_zero N)
  have hadd (z : Fin n → VF M) : Fin.append a z + Fin.append (a' - a) 0 = Fin.append a' z := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [add_sub_cancel]
    · simp
  refine ⟨fun p => ?_, fun p hp hp' => ?_⟩
  · have hp := hh p.1 p.2
    rw [hadd] at hp
    exact hp.1
  · have hv := hh p.1 p.2
    rw [hadd] at hv
    exact hv.2 hp hp'

open DiamondIntegral.Section2 DiamondIntegral.Section6.DiamondCategory in
/-- A uniform cutoff in the integrated variables combines with support and agreement of fibres in
the base variables to give the cutoff condition for a box. -/
theorem IsCutoffB.of_fibresCo {m n : ℕ}
    {X : VFObject (M := M) (L.S.base : Set M) (m + n)} {B : Box m} {l N : ℤ}
    (h : L.IsCutoff X l N)
    (hs : ∀ p ∈ X.carrier.carrier, ∀ i, (L.vt ^ B.lo i).val ≤ vfValue (p.1 (Fin.castAdd n i)))
    (hc : ∀ a a' : Fin m → VF M, (∀ i, (L.vt ^ B.hi i).val ≤ vfValue (a' i - a i)) →
      FourierSection3.Bdd.FibresCo X a a') : L.IsCutoffB X B l N := by
  refine ⟨h.1, fun p hp => ⟨hs p hp, fun i => h.2.1 p hp _⟩, ?_⟩
  intro x y s hbase hfib
  obtain ⟨a, z, rfl⟩ := FourierSection3.Bdd.exists_append x
  obtain ⟨b, w, rfl⟩ := FourierSection3.Bdd.exists_append y
  have h1 : ∀ i, (L.vt ^ N).val ≤ vfValue (Fin.append (0 : Fin m → VF M) w i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left, Pi.zero_apply] using L.vt_zpow_le_vfValue_zero N
    · simpa only [Fin.append_right] using hfib j
  have h2 : ∀ i, (L.vt ^ B.hi i).val ≤ vfValue ((a + b) i - a i) := by
    intro i
    simpa only [Pi.add_apply, add_sub_cancel_left, Fin.append_left] using hbase i
  have ha : Fin.append a z + Fin.append (0 : Fin m → VF M) w = Fin.append a (z + w) := by
    funext i
    refine Fin.addCases (fun j => by simp) (fun j => by simp) i
  have hb : Fin.append a z + Fin.append b w = Fin.append (a + b) (z + w) := by
    funext i
    refine Fin.addCases (fun j => by simp) (fun j => by simp) i
  have hf := h.2.2 (Fin.append a z) (Fin.append 0 w) s h1
  rw [ha] at hf
  rw [hb]
  have hco := hc a (a + b) h2
  refine ⟨hf.1.trans (hco.1 (z + w, s)), ?_⟩
  intro hx hx'
  exact (hf.2 hx (hf.1.mp hx)).trans (hco.2 (z + w, s) (hf.1.mp hx) hx')

open DiamondIntegral.Section2 DiamondIntegral.Section6.DiamondCategory in
/-- Reindexing the base coordinates of an object reindexes its box and preserves the other cutoffs. -/
theorem IsCutoffB.reindex {p q n : ℕ}
    {X : VFObject (M := M) (L.S.base : Set M) (p + n)} {B : Box p} {B' : Box q} {l N : ℤ}
    (h : L.IsCutoffB X B l N) (e : Fin p ≃ Fin q)
    (hlo : ∀ i, B'.lo (e i) = B.lo i) (hhi : ∀ i, B'.hi (e i) = B.hi i) :
    L.IsCutoffB (Bounded.permObj (FourierSection3.Bdd.liftEquiv e n) X) B' l N := by
  let σ := FourierSection3.Bdd.liftEquiv e n
  have hb (i : Fin p) : σ (Fin.castAdd n i) = Fin.castAdd n (e i) := by
    simp [σ, FourierSection3.Bdd.liftEquiv]
  have hf (i : Fin n) : σ (Fin.natAdd p i) = Fin.natAdd q i := by
    simp [σ, FourierSection3.Bdd.liftEquiv]
  refine ⟨h.1, ?_, ?_⟩
  · rintro ⟨x, s⟩ hx
    have hmem := (Bounded.mem_permObj σ X (x, s)).mp hx
    have hbound := h.2.1 _ hmem
    dsimp only [Prod.fst] at hbound
    constructor
    · intro i
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [hlo j]
      simpa only [Function.comp_apply, hb] using hbound.1 j
    · intro i
      simpa only [Function.comp_apply, hf] using hbound.2 i
  · intro x y s hbase hfibre
    have hc := h.2.2 (x ∘ σ) (y ∘ σ) s
      (fun i => by simpa only [Function.comp_apply, hb, hhi] using hbase (e i))
      (fun i => by simpa only [Function.comp_apply, hf] using hfibre i)
    exact hc

open DiamondIntegral.Section2 DiamondIntegral.Section6.DiamondCategory in
/-- Moving a constant block to the integrated coordinates keeps the original bounds on the first
block and uses common bounds and cutoffs on the remaining coordinates. -/
theorem IsCutoffB.permObj_append {p m n : ℕ}
    {X : VFObject (M := M) (L.S.base : Set M) ((p + m) + n)}
    {B : Box p} {lA HA l N : ℤ} {hA : lA < HA}
    (h : L.IsCutoffB X (B.append (Box.const m lA HA hA)) l N)
    (σ : Fin ((p + m) + n) ≃ Fin (p + (m + n))) (hσ : ∀ i, (σ i).val = i.val) :
    L.IsCutoffB (Bounded.permObj σ X) B (min lA l) (max HA N) := by
  have hleft (i : Fin p) : σ (Fin.castAdd n (Fin.castAdd m i)) = Fin.castAdd (m + n) i :=
    Fin.ext (hσ _)
  have hmiddle (i : Fin m) : σ (Fin.castAdd n (Fin.natAdd p i)) = Fin.natAdd p (Fin.castAdd n i) :=
    Fin.ext (hσ _)
  have hright (i : Fin n) : σ (Fin.natAdd (p + m) i) = Fin.natAdd p (Fin.natAdd m i) := by
    apply Fin.ext
    rw [hσ]
    simp only [Fin.val_natAdd, Nat.add_assoc]
  have hloA : (L.vt ^ min lA l).val ≤ (L.vt ^ lA).val := (L.vt_zpow_le_iff _ _).2 (min_le_left _ _)
  have hlo : (L.vt ^ min lA l).val ≤ (L.vt ^ l).val := (L.vt_zpow_le_iff _ _).2 (min_le_right _ _)
  have hhiA : (L.vt ^ HA).val ≤ (L.vt ^ max HA N).val := (L.vt_zpow_le_iff _ _).2 (le_max_left _ _)
  have hhi : (L.vt ^ N).val ≤ (L.vt ^ max HA N).val := (L.vt_zpow_le_iff _ _).2 (le_max_right _ _)
  refine ⟨(min_le_left lA l).trans_lt (hA.trans_le (le_max_left HA N)), ?_, ?_⟩
  · rintro ⟨x, s⟩ hx
    have hmem := (Bounded.mem_permObj σ X (x, s)).mp hx
    have hb := h.2.1 _ hmem
    dsimp only [Prod.fst] at hb
    constructor
    · intro i
      simpa only [Box.append, Fin.append_left, Function.comp_apply, hleft] using
        hb.1 (Fin.castAdd m i)
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact hloA.trans (by
          simpa only [Box.append, Box.const, Fin.append_right, Function.comp_apply, hmiddle] using
            hb.1 (Fin.natAdd p j))
      · exact hlo.trans (by simpa only [Function.comp_apply, hright] using hb.2 j)
  · intro x y s hx hy
    have hbase (i : Fin (p + m)) :
        (L.vt ^ (B.append (Box.const m lA HA hA)).hi i).val ≤
          vfValue ((y ∘ σ) (Fin.castAdd n i)) := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Box.append, Fin.append_left, Function.comp_apply, hleft] using hx j
      · simpa only [Box.append, Box.const, Fin.append_right, Function.comp_apply, hmiddle] using
          hhiA.trans (hy (Fin.castAdd n j))
    have hfibre (i : Fin n) : (L.vt ^ N).val ≤ vfValue ((y ∘ σ) (Fin.natAdd (p + m) i)) := by
      simpa only [Function.comp_apply, hright] using hhi.trans (hy (Fin.natAdd m i))
    have hh := h.2.2 (x ∘ σ) (y ∘ σ) s hbase hfibre
    have hadd : x ∘ σ + y ∘ σ = (x + y) ∘ σ := rfl
    rw [hadd] at hh
    exact hh

end LaurentSetting

end SpecializingHK.PaperIII.Section4
