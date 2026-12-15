import SpecializingHK.PaperIII.Section4.RelAux13
import SpecializingHK.PaperIII.Section4.RelAux2
import FourierSection2.BoundedNotationFacts

/-! # Relative coefficient classes under transports -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

private theorem exists_jetCoordsB {F : Type} {m n r : ℕ} (B : Box m) (l N : ℤ)
    (v : Fin (B.dim + n * (N - l).toNat + r) → F) :
    ∃ (z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F)
      (w : Fin n → Fin (N - l).toNat → F) (s : Fin r → F),
      jetCoordsB B l N z w s = v := by
  refine ⟨fun i j => v (Fin.castAdd r (Fin.castAdd (n * (N - l).toNat) (B.idx i j))),
    fun i j => v (Fin.castAdd r (Fin.natAdd B.dim (finProdFinEquiv (i, j)))),
    fun i => v (Fin.natAdd (B.dim + n * (N - l).toNat) i), ?_⟩
  funext u
  refine Fin.addCases (fun u₁ => ?_) (fun u₂ => ?_) u
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) u₁
    · simp only [jetCoordsB, Fin.append_left, Box.idx, Sigma.eta, Equiv.apply_symm_apply]
    · simp only [jetCoordsB, Fin.append_left, Fin.append_right, Prod.mk.eta, Equiv.apply_symm_apply]
  · simp only [jetCoordsB, Fin.append_right]

private theorem coeffSetB_transport_membership {m n : ℕ} {B B' : Box m} {l N : ℤ}
    (τ : Bounded.Transport (M := M) (L.S.base : Set M) m)
    (X Y : VFObject (L.S.base : Set M) (m + n)) (hY : τ.push n X = Y)
    {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F)
    (z' : (i : Fin m) → Fin (B'.hi i - B'.lo i).toNat → F)
    (w : Fin n → Fin (N - l).toNat → F)
    (hco : FibresCo X (τ.pt (jetTuple E B' z')) (jetTuple E B z))
    (e : Y.labels = X.labels) (γ : Fin X.labels → WithTop ℤ) (r : ℚ)
    (ξ : Fin X.labels → F) :
    tuplePoint (k := k) (jetCoordsB B' l N z' w (ξ ∘ Fin.cast e)) ∈
        L.coeffSetB Y B' l N (γ ∘ Fin.cast e) r ↔
      tuplePoint (k := k) (jetCoordsB B l N z w ξ) ∈ L.coeffSetB X B l N γ r := by
  have hF (x : Fin m → VF M) :
      Bounded.extObj (Bounded.subset_pairBase_left (L.S.base : Set M) x (τ.pt x))
        (Bounded.fibreObject Y x) =
      Bounded.extObj (Bounded.subset_pairBase_right (L.S.base : Set M) x (τ.pt x))
        (Bounded.fibreObject X (τ.pt x)) := by
    rw [← hY]
    exact τ.fibre n X x
  clear hY
  cases X with
  | mk rx CX ωX pX cX fX =>
    cases Y with
    | mk ry CY ωY pY cY fY =>
      change ry = rx at e
      subst ry
      rw [(L.coeffSetB_spec _ B' l N _ r).2 F E, (L.coeffSetB_spec _ B l N γ r).2 F E]
      simp only [Fin.cast_refl, Function.comp_id]
      refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      let a := jetTuple E B' z'
      let b := jetTuple E B z
      let v : Mixed M n rx :=
        (fun i => E.LF.ι (∑ j : Fin (N - l).toNat, HahnSeries.single (l + j) (w i j)),
          (jetPoint E 0 1 γ (fun i : Fin 0 => i.elim0) ξ).2)
      let X : VFObject (L.S.base : Set M) (m + n) := ⟨rx, CX, ωX, pX, cX, fX⟩
      let Y : VFObject (L.S.base : Set M) (m + n) := ⟨rx, CY, ωY, pY, cY, fY⟩
      have hyx : (Fin.append a v.1, v.2) ∈ Y.carrier.carrier ↔
          (Fin.append (τ.pt a) v.1, v.2) ∈ X.carrier.carrier :=
        obj_eq_mem (hF a) v
      have hxy : (Fin.append (τ.pt a) v.1, v.2) ∈ X.carrier.carrier ↔
          (Fin.append b v.1, v.2) ∈ X.carrier.carrier := hco.1 v
      have hform (hy : (Fin.append a v.1, v.2) ∈ Y.carrier.carrier)
          (hx : (Fin.append b v.1, v.2) ∈ X.carrier.carrier) :
          gammaMapValue Y.form ⟨_, hy⟩ = gammaMapValue X.form ⟨_, hx⟩ :=
        (obj_eq_form (hF a) v hy (hyx.mp hy)).trans (hco.2 v (hyx.mp hy) hx)
      change (∃ h : (Fin.append a v.1, v.2) ∈ Y.carrier.carrier,
          gammaMapValue Y.form ⟨_, h⟩ = _) ↔
        (∃ h : (Fin.append b v.1, v.2) ∈ X.carrier.carrier,
          gammaMapValue X.form ⟨_, h⟩ = _)
      exact ⟨fun ⟨h, hf⟩ => ⟨hxy.mp (hyx.mp h), (hform h _).symm.trans hf⟩,
        fun ⟨h, hf⟩ => ⟨hyx.mpr (hxy.mpr h), (hform _ h).trans hf⟩⟩

/-- The coefficients obtained by applying a polynomial map to the coefficients of a jet. -/
def polynomialJetCoeffs {m : ℕ} {B B' : Box m} {F : Type} [Field F] [Algebra k F]
    (g : MvPolynomial (Fin B.dim) k →ₐ[k] MvPolynomial (Fin B'.dim) k)
    (z : (i : Fin m) → Fin (B'.hi i - B'.lo i).toNat → F)
    (i : Fin m) (j : Fin (B.hi i - B.lo i).toNat) : F :=
  MvPolynomial.aeval (fun u => z (finSigmaFinEquiv.symm u).1 (finSigmaFinEquiv.symm u).2)
    (g (MvPolynomial.X (B.idx i j)))

set_option maxHeartbeats 1000000 in
private theorem coeffClass_transport {m n : ℕ} {B B' : Box m} {l N : ℤ}
    (τ : Bounded.Transport (M := M) (L.S.base : Set M) m)
    (g : MvPolynomial (Fin B.dim) k →ₐ[k] MvPolynomial (Fin B'.dim) k)
    (F : Type) [Field F] [IsAlgClosed F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (X Y : VFObject (L.S.base : Set M) (m + n)) (hY : τ.push n X = Y)
    (hco : ∀ z, FibresCo X (τ.pt (jetTuple E B' z))
      (jetTuple E B (polynomialJetCoeffs g z)))
    (e : Y.labels = X.labels) (γ : Fin X.labels → WithTop ℤ) (r : ℚ) :
    let ρ : ConsSet.Hom (coeffSpace (k := k) B') (coeffSpace B) :=
      ⟨Spec.map (CommRingCat.ofHom g.toRingHom), specMap_algHom_over g, fun _ _ => Set.mem_univ _⟩
    K0.consClass (e := false) (L.coeffProjB Y B' l N (γ ∘ Fin.cast e) r) =
      K0.pull ρ (K0.consClass (L.coeffProjB X B l N γ r)) := by
  intro ρ
  have hmem := fun (z : (i : Fin m) → Fin (B'.hi i - B'.lo i).toNat → F) w ξ =>
    L.coeffSetB_transport_membership (l := l) (N := N) τ X Y hY E (polynomialJetCoeffs g z) z w (hco z) e γ r ξ
  clear hY hco
  cases X with
  | mk rx CX ωX pX cX fX =>
    cases Y with
    | mk ry CY ωY pY cY fY =>
      change ry = rx at e
      subst ry
      simp only [Fin.cast_refl, Function.comp_id] at hmem ⊢
      let X : VFObject (L.S.base : Set M) (m + n) := ⟨rx, CX, ωX, pX, cX, fX⟩
      let Y : VFObject (L.S.base : Set M) (m + n) := ⟨rx, CY, ωY, pY, cY, fY⟩
      let d := n * (N - l).toNat
      let u := liftPolyAlg g d
      let v := liftPolyAlg u rx
      let f := Spec.map (CommRingCat.ofHom v.toRingHom)
      have hproj (B₀ : Box m) (Z : VFObject (L.S.base : Set M) (m + n))
          (γ₀ : Fin Z.labels → WithTop ℤ) :
          (L.coeffProjB Z B₀ l N γ₀ r).hom =
            renameMap (Fin.castAdd Z.labels) ≫ renameMap (Fin.castAdd d) := by
        rw [renameMap_comp]
        rfl
      have hs : IsPullback f (L.coeffProjB Y B' l N γ r).hom
          (L.coeffProjB X B l N γ r).hom ρ.hom := by
        rw [hproj B' Y, hproj B X]
        exact (liftPoly_isPullback u rx).paste_vert (liftPoly_isPullback g d)
      have heq : L.coeffSetB Y B' l N γ r = f ⁻¹' L.coeffSetB X B l N γ r := by
        apply constructible_eq_of_tuplePoints (𝕂 := F) _ _ (L.coeffSetB_spec Y B' l N γ r).1
          (isConstructible_preimage_specMap _ (L.coeffSetB_spec X B l N γ r).1)
        intro w
        obtain ⟨z, w, ξ, rfl⟩ := exists_jetCoordsB B' l N w
        have hf : f (tuplePoint (k := k) (jetCoordsB B' l N z w ξ)) =
            tuplePoint (k := k) (jetCoordsB B l N (polynomialJetCoeffs g z) w ξ) := by
          unfold f v jetCoordsB
          rw [liftPoly_tuplePoint]
          congr 1
          congr 1
          funext i
          refine Fin.addCases (fun i => ?_) (fun j => ?_) i
          · let z₁ : Fin B'.dim → F := fun j =>
              z (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2
            let z₀ : Fin B.dim → F := fun j =>
              polynomialJetCoeffs g z (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2
            let w₀ : Fin d → F := fun j => w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
            change MvPolynomial.aeval (Fin.append z₁ w₀) (u (MvPolynomial.X (Fin.castAdd d i))) =
              Fin.append z₀ w₀ (Fin.castAdd d i)
            have huv : u (MvPolynomial.X (Fin.castAdd d i)) =
                MvPolynomial.rename (Fin.castAdd d) (g (MvPolynomial.X i)) := by
              simp only [u, liftPolyAlg, MvPolynomial.aeval_X, Fin.append_left]
            have hv : Fin.append z₁ w₀ ∘ Fin.castAdd d = z₁ :=
              funext fun _ => Fin.append_left _ _ _
            rw [Fin.append_left, huv, MvPolynomial.aeval_rename, hv]
            dsimp [z₀, polynomialJetCoeffs, Box.idx]
            rw [Equiv.apply_symm_apply]
            rfl
          · simp [u, liftPolyAlg]
        exact (hmem z w ξ).trans (by rw [Set.mem_preimage, hf])
      exact (K0.pull_consClass_of_isPullback ρ _ _ f hs heq).symm

private theorem relClassObj_support_transport {m n : ℕ}
    (X : VFObject (L.S.base : Set M) (m + n)) (B : Box m) (l N : ℤ) :
    (Function.support fun t : (Fin X.labels → WithTop ℤ) × ℚ =>
      Kι _ false (K0.consClass (L.coeffProjB X B l N t.1 t.2)) *
        KL _ false ((n : ℚ) / 2 - (n : ℚ) * N - t.2)).Finite := by
  refine (L.coeffSetB_finite X B l N).subset fun t ht => ?_
  by_contra hn
  apply ht
  have hz : L.coeffSetB X B l N t.1 t.2 = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
  dsimp only
  rw [K0.consClass_empty _ hz, map_zero, zero_mul]

set_option maxHeartbeats 1000000 in
private theorem relClassObj_transport {m n : ℕ} {B B' : Box m} {l N : ℤ}
    (τ : Bounded.Transport (M := M) (L.S.base : Set M) m)
    (g : MvPolynomial (Fin B.dim) k →ₐ[k] MvPolynomial (Fin B'.dim) k)
    (F : Type) [Field F] [IsAlgClosed F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (X Y : VFObject (L.S.base : Set M) (m + n)) (hY : τ.push n X = Y)
    (hco : ∀ z, FibresCo X (τ.pt (jetTuple E B' z))
      (jetTuple E B (polynomialJetCoeffs g z))) :
    let ρ : ConsSet.Hom (coeffSpace (k := k) B') (coeffSpace B) :=
      ⟨Spec.map (CommRingCat.ofHom g.toRingHom), specMap_algHom_over g, fun _ _ => Set.mem_univ _⟩
    L.relClassObj Y B' l N = KR.pull ρ (L.relClassObj X B l N) := by
  intro ρ
  have e : Y.labels = X.labels := by
    rw [← hY]
    have he := congrArg VFObject.labels (τ.fibre n X 0)
    exact he
  have hcls := fun γ r => L.coeffClass_transport (l := l) (N := N) τ g F E X Y hY hco e γ r
  clear hY hco
  cases X with
  | mk rx CX ωX pX cX fX =>
    cases Y with
    | mk ry CY ωY pY cY fY =>
      change ry = rx at e
      subst ry
      let X : VFObject (L.S.base : Set M) (m + n) := ⟨rx, CX, ωX, pX, cX, fX⟩
      let Y : VFObject (L.S.base : Set M) (m + n) := ⟨rx, CY, ωY, pY, cY, fY⟩
      change L.relClassObj Y B' l N = KR.pull ρ (L.relClassObj X B l N)
      rw [relClassObj, relClassObj, map_finsum (KR.pull ρ) (L.relClassObj_support_transport X B l N)]
      refine finsum_congr fun q => ?_
      rw [map_mul, KR.pull, KR.map_ι, KR.map_L]
      exact congrArg (fun x => Kι _ false x * _) (hcls q.1 q.2)

/-- Transporting a representative pulls back its relative class when the transported input
jet and the jet of the transformed coefficients agree to the output cutoff. -/
theorem relClass_transport {m : ℕ} {B B' : Box m} {l N : ℤ}
    (τ : Bounded.Transport (M := M) (L.S.base : Set M) m)
    (g : MvPolynomial (Fin B.dim) k →ₐ[k] MvPolynomial (Fin B'.dim) k)
    (F : Type) [Field F] [IsAlgClosed F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (R : Bounded.Rep (M := M) (L.S.base : Set M) m) (hR : L.WorksB R B l N)
    (hcut : ∀ z i, (L.vt ^ B.hi i).val ≤
      vfValue (τ.pt (jetTuple E B' z) i - jetTuple E B (polynomialJetCoeffs g z) i)) :
    let ρ : ConsSet.Hom (coeffSpace (k := k) B') (coeffSpace B) :=
      ⟨Spec.map (CommRingCat.ofHom g.toRingHom), specMap_algHom_over g, fun _ _ => Set.mem_univ _⟩
    L.relClass (R.push τ) B' l N = KR.pull ρ (L.relClass R B l N) := by
  intro ρ
  have hobj (X : Bounded.HomRep (M := M) (L.S.base : Set M) m) (hX : X ∈ R.pos ++ R.neg) :
      L.relClassObj (τ.push X.1 X.2) B' l N = KR.pull ρ (L.relClassObj X.2 B l N) :=
    L.relClassObj_transport τ g F E X.2 _ rfl fun z =>
      let h := IsCutoffB.fibresCo L (hR X hX) _ _ (hcut z)
      ⟨fun p => (h.1 p).symm, fun p h₁ h₂ => (h.2 p h₂ h₁).symm⟩
  simp only [relClass, Bounded.Rep.push, List.map_map, map_sub, map_list_sum]
  congr 1
  · congr 1
    exact List.map_congr_left fun X hX => hobj X (List.mem_append_left _ hX)
  · congr 1
    exact List.map_congr_left fun X hX => hobj X (List.mem_append_right _ hX)

end SpecializingHK.PaperIII.Section4.LaurentSetting
