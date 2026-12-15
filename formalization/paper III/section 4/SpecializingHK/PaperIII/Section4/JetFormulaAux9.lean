import SpecializingHK.PaperIII.Section4.JetFormulaAux5
import SpecializingHK.PaperIII.Section4.JetFormulaAux6

/-! Jet comparison for the zero-centered preparation. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.Section9
open SpecializingHK.PaperI.Section2
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondTransport

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)
variable {n r : ℕ} {A : DefSet (rawMixedSpace (M := M) n r) (L.S.base : Set M)}

omit [CharZero (VF M)] in
private theorem branchTag_residue {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (b : Bool) : residueRV (E.LF.residueHom (if b then -1 else 1)) = branchTag (M := M) b := by
  let c : F := if b then -1 else 1
  have hc : c ≠ 0 := by cases b <;> simp [c]
  have hs := CoefficientLoci.encodedRv_laurentSingle E.LF.ι 0 c (E.LF.ambientValuation_const hc)
  rw [zpow_zero, one_mul] at hs
  change CanonicalRV.encodedRv (E.LF.ι (HahnSeries.single 0 c)) = residueRV (E.LF.residueHom c) at hs
  change residueRV (E.LF.residueHom c) = _
  rw [← hs]
  change CanonicalRV.encodedRv (E.LF.ι (HahnSeries.C c)) = _
  cases b
  · change CanonicalRV.encodedRv (E.LF.ι (HahnSeries.C 1)) = rv M 1
    rw [map_one, map_one]
    rfl
  · change CanonicalRV.encodedRv (E.LF.ι (HahnSeries.C (-1))) = rv M (-1)
    rw [map_neg, map_neg, map_one, map_one]
    rfl

omit [CharZero (VF M)] in
private theorem branchTag_order {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (γ : WithTop ℤ) (c : F) (h : γ ≠ ⊤ → c ≠ 0) (b : Bool)
    (he : E.LF.rvtPow γ * residueRV (E.LF.residueHom c) = branchTag (M := M) b) : γ = 0 := by
  cases γ using WithTop.recTopCoe with
  | top =>
    change (0 : CanonicalRV.RVSort M) * _ = _ at he
    rw [zero_mul] at he
    exact (branchTag_nonzero b (he.symm.trans (Subtype.ext RVOperations.zero_val))).elim
  | coe j =>
    let q : F := if b then -1 else 1
    have hq : q ≠ 0 := by cases b <;> simp [q]
    let u := (j, Units.mk0 c (h WithTop.coe_ne_top))
    let v := ((0 : ℤ), Units.mk0 q hq)
    have hm : E.LF.monomialRV u = E.LF.monomialRV v := by
      rw [E.LF.monomialRV_eq, E.LF.monomialRV_eq]
      change E.LF.rvtPow (j : WithTop ℤ) * residueRV (E.LF.residueHom c) =
        CanonicalRV.encodedRv E.LF.t ^ (0 : ℤ) * residueRV (E.LF.residueHom q)
      rw [he, zpow_zero, one_mul, ← L.branchTag_residue E b]
    have hj : j = 0 := congrArg Prod.fst (E.LF.monomialRV_injective hm)
    rw [hj]
    rfl

private def prependZeroOrders (n r : ℕ) : (Fin r → WithTop ℤ) ↪ (Fin (n + r) → WithTop ℤ) where
  toFun γ := Fin.append (fun _ => 0) γ
  inj' γ δ h := funext (fun i => by simpa only [Fin.append_right] using congrFun h (Fin.natAdd n i))

private theorem targetOrders_mem_range (D : ZeroCenteredData A) (Y : ObjOn D.map.image)
    (l N : ℤ) (γ : Fin (n + r) → WithTop ℤ) (w : ℚ)
    (h : (L.coeffLocus Y.obj l N γ w).carrier.Nonempty) :
    γ ∈ Set.range (prependZeroOrders n r) := by
  let E := Ext.algebraicClosure (L := L)
  obtain ⟨z, ξ, hξ, _, hq, _⟩ := (L.coeffLocus_nonempty_iff Y.obj l N γ w).mp h
  change jetPoint E l N γ z ξ ∈ D.map.image.carrier at hq
  rw [D.image_carrier] at hq
  obtain ⟨p, _, hp⟩ := hq
  refine ⟨γ ∘ Fin.natAdd n, funext (fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i)⟩
  · change Fin.append (fun _ : Fin n => (0 : WithTop ℤ)) (γ ∘ Fin.natAdd n) (Fin.castAdd r j) = _
    rw [Fin.append_left]
    have he := congrFun (congrArg Prod.snd hp) (Fin.castAdd r j)
    simp only [ZeroCenteredData.point, ZeroCenteredData.tags, Fin.append_left] at he
    exact (L.branchTag_order E (γ (Fin.castAdd r j)) (ξ (Fin.castAdd r j))
      (hξ (Fin.castAdd r j)) (D.core p j) he.symm).symm
  · exact Fin.append_right (fun _ : Fin n => (0 : WithTop ℤ)) (γ ∘ Fin.natAdd n) j

private theorem zeroCentered_coeffClass (D : ZeroCenteredData A) (X : ObjOn A) (Y : ObjOn D.map.image)
    (l N : ℤ) (w : ℚ)
    (h : ∀ γ : Fin r → WithTop ℤ,
      (K0.consClass (L.coeffLocus X.obj l N γ w).toPt : K0Var (ConsSet.pt k)) =
        K0.consClass (L.coeffLocus Y.obj l N (prependZeroOrders n r γ) w).toPt) :
    L.coeffClass X.obj l N w = L.coeffClass Y.obj l N w := by
  classical
  unfold coeffClass
  let f (γ : Fin (n + r) → WithTop ℤ) : K0Var (ConsSet.pt k) :=
    K0.consClass (L.coeffLocus Y.obj l N γ w).toPt
  refine (finsum_congr h).trans ((finsum_mem_range (f := f) (prependZeroOrders n r).injective).symm.trans ?_)
  change (∑ᶠ γ ∈ Set.range (prependZeroOrders n r), f γ) = ∑ᶠ γ, f γ
  refine (finsum_mem_inter_support_eq' f (Set.range (prependZeroOrders n r)) Set.univ ?_).trans
    (finsum_mem_univ f)
  intro γ hγ
  refine ⟨fun _ => Set.mem_univ _, fun _ => L.targetOrders_mem_range D Y l N γ w ?_⟩
  by_contra hn
  exact hγ (L.coeffLocus_class_zero Y.obj l N γ w hn)

private theorem jetSeries_add' {F : Type} [Field F] {d : ℕ} (l : ℤ) (z z' : Fin d → F) :
    jetSeries l (z + z') = jetSeries l z + jetSeries l z' := by
  classical
  unfold jetSeries
  simp only [Pi.add_apply, HahnSeries.single_add, Finset.sum_add_distrib]

omit [CharZero (VF M)] in
private theorem shiftedJet_close {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (l N : ℤ) (a : LaurentSeries k) (ha : (l : WithTop ℤ) ≤ a.orderTop)
    (z : Fin (N - l).toNat → F) :
    (L.vt ^ N).val ≤ vfValue (E.LF.ι (jetSeries l (fun j => z j +
      algebraMap k F (a.coeff (l + j)))) - (E.LF.ι (jetSeries l z) + L.ι a)) := by
  let aF : LaurentSeries F := a.map (algebraMap k F)
  have hcoeff (j : ℤ) : aF.coeff j = algebraMap k F (a.coeff j) := rfl
  have haF : (l : WithTop ℤ) ≤ aF.orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall] at ha ⊢
    intro j hj
    rw [hcoeff, ha j hj, map_zero]
  have hv := (E.LF.valuation_le_ι_iff_orderTop N _).mpr (jetSeries_truncation l N aF haF)
  change _ ≤ Values.vfValueHom _ at hv
  rw [E.vt_eq', map_sub, vfValue_sub_comm] at hv
  have he : E.LF.ι aF = L.ι a := E.comp a
  rw [he] at hv
  simp only [hcoeff] at hv
  rw [show (fun j : Fin (N - l).toNat => z j + algebraMap k F (a.coeff (l + j))) =
    z + (fun j : Fin (N - l).toNat => algebraMap k F (a.coeff (l + (j : ℕ)))) by rfl,
    jetSeries_add', map_add]
  rw [add_sub_add_left_eq_sub]
  exact hv

omit [CharZero (VF M)] in
private theorem zeroCentered_level (D : ZeroCenteredData A) (X : ObjOn A) (Y : ObjOn D.map.image)
    (hform : ∀ p, gammaMapValue Y.form (D.bijection p) = gammaMapValue X.form p)
    {l N : ℤ} (hY : L.IsCutoff Y.obj l N) (b : Fin n → Bool) (x y : Fin n → VF M)
    (u : Fin r → RVInfinity M) (w : Γ M)
    (hclose : ∀ i, (L.vt ^ N).val ≤ vfValue (y i - (x i + D.shift b i))) :
    (∃ h : (y, D.tags u b) ∈ D.map.image.carrier, gammaMapValue Y.form ⟨_, h⟩ = w) ↔
      (D.core (x, u) = b ∧ ∃ h : (x, u) ∈ A.carrier, gammaMapValue X.form ⟨_, h⟩ = w) := by
  have hcmp := hY.compare L (x + D.shift b) y (D.tags u b) hclose
  change (((x + D.shift b, D.tags u b) ∈ D.map.image.carrier ↔
    (y, D.tags u b) ∈ D.map.image.carrier) ∧ _) at hcmp
  constructor
  · rintro ⟨hq, hw⟩
    have hq' := hcmp.1.mpr hq
    have hq'' := hq'
    rw [D.image_carrier] at hq''
    obtain ⟨p, hp, he⟩ := hq''
    have hp₂ : p.2 = u := by
      funext i
      simpa only [ZeroCenteredData.point, ZeroCenteredData.tags, Fin.append_right] using
        congrFun (congrArg Prod.snd he) (Fin.natAdd n i)
    have hb : D.core p = b := by
      apply D.tags_injective L.S.model00 u
      simpa only [ZeroCenteredData.point, hp₂] using congrArg Prod.snd he
    have hp₁ : p.1 = x := by
      apply add_right_cancel (b := D.shift b)
      simpa only [ZeroCenteredData.point, hb] using congrArg Prod.fst he
    have hep : p = (x, u) := Prod.ext hp₁ hp₂
    subst p
    refine ⟨hb, hp, ?_⟩
    have hf := hform ⟨(x, u), hp⟩
    have hpout : D.bijection ⟨(x, u), hp⟩ = ⟨(x + D.shift b, D.tags u b), hq'⟩ := Subtype.ext he
    rw [hpout] at hf
    exact hf.symm.trans ((hcmp.2 hq' hq).trans hw)
  · rintro ⟨hb, hp, hw⟩
    have hpout : D.point (x, u) = (x + D.shift b, D.tags u b) := by simp only [ZeroCenteredData.point, hb]
    have hq' : (x + D.shift b, D.tags u b) ∈ D.map.image.carrier := by
      rw [D.image_carrier]
      exact ⟨_, hp, hpout⟩
    have hq := hcmp.1.mp hq'
    have hf := hform ⟨(x, u), hp⟩
    have hqout : D.bijection ⟨(x, u), hp⟩ = ⟨(x + D.shift b, D.tags u b), hq'⟩ := Subtype.ext hpout
    rw [hqout] at hf
    exact ⟨hq, (hcmp.2 hq' hq).symm.trans (hf.trans hw)⟩

private theorem jetCoords_surjective {F : Type} {n m : ℕ} (l N : ℤ)
    (v : Fin (n * (N - l).toNat + m) → F) :
    ∃ (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin m → F), jetCoords l N z ξ = v := by
  refine ⟨fun i j => v (Fin.castAdd m (finProdFinEquiv (i, j))),
    fun i => v (Fin.natAdd (n * (N - l).toNat) i), ?_⟩
  simpa only [jetCoords, Prod.eta, Equiv.apply_symm_apply] using (Fin.append_castAdd_natAdd (f := v))

private theorem zeroCentered_coeffLocus (D : ZeroCenteredData A) (X : ObjOn A) (Y : ObjOn D.map.image)
    (hform : ∀ p, gammaMapValue Y.form (D.bijection p) = gammaMapValue X.form p)
    {l N : ℤ} (hY : L.IsCutoff Y.obj l N) (a : LaurentSeries k) (ha : L.ι a = D.center)
    (hla : (l : WithTop ℤ) ≤ a.orderTop) (γ : Fin r → WithTop ℤ) (w : ℚ) :
    (K0.consClass (L.coeffLocus X.obj l N γ w).toPt : K0Var (ConsSet.pt k)) =
      K0.consClass (L.coeffLocus Y.obj l N (prependZeroOrders n r γ) w).toPt := by
  classical
  let F := AlgebraicClosure k
  let E := Ext.algebraicClosure (L := L)
  let γ' := prependZeroOrders n r γ
  let C := L.coeffLocus X.obj l N γ w
  let T := L.coeffLocus Y.obj l N γ' w
  let d := n * (N - l).toNat
  let tag (b : Fin n → Bool) (i : Fin n) : F := if b i then -1 else 1
  let shift (b : Fin n → Bool) (i : Fin n) (j : Fin (N - l).toNat) : F :=
    if b i then algebraMap k F (a.coeff (l + (j : ℕ))) else 0
  have htag (b : Fin n → Bool) (i : Fin n) : tag b i ≠ 0 := by cases h : b i <;> simp [tag, h]
  have hγ₁ (i : Fin n) : γ' (Fin.castAdd r i) = 0 := Fin.append_left (fun _ : Fin n => 0) γ i
  have hγ₂ (i : Fin r) : γ' (Fin.natAdd n i) = γ i := Fin.append_right (fun _ : Fin n => 0) γ i
  have hsrc := (L.coeffSet_spec X.obj l N γ w).2 F E
  have htgt := (L.coeffSet_spec Y.obj l N γ' w).2 F E
  have hlevels (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin r → F) (b : Fin n → Bool) :
      tuplePoint (k := k) (jetCoords l N (z + shift b) (Fin.append (tag b) ξ)) ∈ T.carrier ↔
        D.core (jetPoint E l N γ z ξ) = b ∧ tuplePoint (k := k) (jetCoords l N z ξ) ∈ C.carrier := by
    let p := jetPoint E l N γ z ξ
    let q := jetPoint E l N γ' (z + shift b) (Fin.append (tag b) ξ)
    have hlabel : q.2 = D.tags p.2 b := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · apply Subtype.ext
        change (E.LF.rvtPow (γ' (Fin.castAdd r j)) *
          residueRV (E.LF.residueHom (Fin.append (tag b) ξ (Fin.castAdd r j)))).val = _
        rw [hγ₁, Fin.append_left, show E.LF.rvtPow 0 = 1 by
          change E.LF.rvt ^ (0 : ℤ) = 1; exact zpow_zero _, one_mul]
        rw [show residueRV (E.LF.residueHom (tag b j)) = branchTag (b j) from L.branchTag_residue E (b j)]
        simp only [ZeroCenteredData.tags, Fin.append_left]
      · apply Subtype.ext
        simp only [q, jetPoint, hγ₂, ZeroCenteredData.tags, Fin.append_right, p]
    have hc (i : Fin n) : (L.vt ^ N).val ≤ vfValue (q.1 i - (p.1 i + D.shift b i)) := by
      let a' := if b i then a else 0
      have ha' : (l : WithTop ℤ) ≤ a'.orderTop := by
        cases h : b i <;> simp [a', h, hla]
      have hcoef (j : Fin (N - l).toNat) : algebraMap k F (a'.coeff (l + j)) = shift b i j := by
        cases h : b i <;> simp [a', h, shift]
      have hshift : L.ι a' = D.shift b i := by cases h : b i <;> simp [a', h, ha, ZeroCenteredData.shift]
      change (L.vt ^ N).val ≤ vfValue (E.LF.ι (jetSeries l (fun j => z i j + shift b i j)) -
        (E.LF.ι (jetSeries l (z i)) + D.shift b i))
      have hfun : (fun j : Fin (N - l).toNat => z i j + algebraMap k F (a'.coeff (l + j))) =
          fun j => z i j + shift b i j := funext (fun j => congrArg (z i j + ·) (hcoef j))
      have h := L.shiftedJet_close E l N a' ha' (z i)
      rw [hfun, hshift] at h
      exact h
    have hl := L.zeroCentered_level D X Y hform hY b p.1 q.1 p.2 (E.LF.ratValue w) hc
    rw [← hlabel] at hl
    change (tuplePoint (k := k) (jetCoords l N (z + shift b) (Fin.append (tag b) ξ)) ∈
      L.coeffSet Y.obj l N γ' w) ↔ D.core p = b ∧
        tuplePoint (k := k) (jetCoords l N z ξ) ∈ L.coeffSet X.obj l N γ w
    rw [htgt, hsrc]
    change ((∀ i : Fin (n + r), γ' i ≠ ⊤ → Fin.append (tag b) ξ i ≠ 0) ∧
      (∀ i : Fin (n + r), γ' i = ⊤ → Fin.append (tag b) ξ i = 0) ∧
      ∃ h : (q.1, q.2) ∈ D.map.image.carrier,
        gammaMapValue Y.form ⟨(q.1, q.2), h⟩ = E.LF.ratValue w) ↔
      (D.core p = b ∧ (∀ i : Fin r, γ i ≠ ⊤ → ξ i ≠ 0) ∧ (∀ i : Fin r, γ i = ⊤ → ξ i = 0) ∧
        ∃ h : (p.1, p.2) ∈ A.carrier, gammaMapValue X.form ⟨(p.1, p.2), h⟩ = E.LF.ratValue w)
    rw [hl]
    constructor
    · rintro ⟨hξ, hξ', hb, hp⟩
      refine ⟨hb, fun i hi => ?_, fun i hi => ?_, hp⟩
      · simpa only [Fin.append_right] using hξ (Fin.natAdd n i) (by rwa [hγ₂])
      · simpa only [Fin.append_right] using hξ' (Fin.natAdd n i) (by rwa [hγ₂])
    · rintro ⟨hb, hξ, hξ', hp⟩
      refine ⟨fun i => Fin.addCases (fun j _ => ?_) (fun j hj => ?_) i,
        fun i => Fin.addCases (fun j hj => ?_) (fun j hj => ?_) i, hb, hp⟩
      · simpa only [Fin.append_left] using htag b j
      · simpa only [Fin.append_right] using hξ j (by rwa [hγ₂] at hj)
      · rw [hγ₁] at hj
        exact ((show (0 : WithTop ℤ) ≠ ⊤ from WithTop.coe_ne_top) hj).elim
      · simpa only [Fin.append_right] using hξ' j (by rwa [hγ₂] at hj)
  let P : Fin (d + r) → MvPolynomial (Fin (d + (n + r))) k := fun i =>
    Fin.addCases (fun j : Fin d =>
      let ij := finProdFinEquiv.symm j
      MvPolynomial.X (Fin.castAdd (n + r) j) -
        MvPolynomial.C (a.coeff (l + (ij.2 : ℕ)) / 2) *
          (1 - MvPolynomial.X (Fin.natAdd d (Fin.castAdd r ij.1))))
      (fun j => MvPolynomial.X (Fin.natAdd d (Fin.natAdd n j))) i
  let back (v : Fin (d + (n + r)) → F) (i : Fin (d + r)) := MvPolynomial.aeval v (P i)
  have hback (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin r → F) (b : Fin n → Bool) :
      back (jetCoords l N (z + shift b) (Fin.append (tag b) ξ)) = jetCoords l N z ξ := by
    funext i
    refine Fin.addCases (fun j : Fin d => ?_) (fun j : Fin r => ?_) i
    · let ij := finProdFinEquiv.symm j
      simp only [back, P, d, Fin.addCases_left, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        map_mul, map_one, jetCoords, Fin.append_left, Fin.append_right, Pi.add_apply]
      change z ij.1 ij.2 + shift b ij.1 ij.2 -
        algebraMap k F (a.coeff (l + (ij.2 : ℕ)) / 2) * (1 - tag b ij.1) = z ij.1 ij.2
      cases h : b ij.1 <;> simp [shift, tag, h]
      rw [map_ofNat, one_add_one_eq_two, div_mul_cancel₀ _ (two_ne_zero : (2 : F) ≠ 0), add_sub_cancel_right]
    · simp only [back, P, d, Fin.addCases_right, MvPolynomial.aeval_X, jetCoords, Fin.append_right]
  let Cpts := {v : Fin C.dim → F // tuplePoint (k := k) v ∈ C.carrier}
  let Tpts := {v : Fin T.dim → F // tuplePoint (k := k) v ∈ T.carrier}
  have hfun (v : Cpts) : ∃ u : Tpts, back u.val = v.val := by
    obtain ⟨z, ξ, hv⟩ := jetCoords_surjective (n := n) (m := r) l N v.val
    let b := D.core (jetPoint E l N γ z ξ)
    refine ⟨⟨_, (hlevels z ξ b).mpr ⟨rfl, hv ▸ v.property⟩⟩, (hback z ξ b).trans hv⟩
  have hout (v : Tpts) : ∃ (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin r → F) (b : Fin n → Bool),
      jetCoords l N (z + shift b) (Fin.append (tag b) ξ) = v.val ∧
        D.core (jetPoint E l N γ z ξ) = b := by
    obtain ⟨z', η, hv⟩ := jetCoords_surjective (n := n) (m := n + r) l N v.val
    have hmem := (htgt z' η).mp (hv ▸ v.property)
    obtain ⟨_, _, hq, _⟩ := hmem
    change jetPoint E l N γ' z' η ∈ D.map.image.carrier at hq
    rw [D.image_carrier] at hq
    obtain ⟨p, _, hp⟩ := hq
    let b := D.core p
    let ξ := η ∘ Fin.natAdd n
    have hη : Fin.append (tag b) ξ = η := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        have he := congrFun (congrArg Prod.snd hp) (Fin.castAdd r j)
        simp only [ZeroCenteredData.point, ZeroCenteredData.tags, Fin.append_left] at he
        have he' : residueRV (E.LF.residueHom (η (Fin.castAdd r j))) = branchTag (b j) := by
          apply Subtype.ext
          have hv' := congrArg Subtype.val he
          change _ = (E.LF.rvtPow (γ' (Fin.castAdd r j)) * residueRV (E.LF.residueHom (η (Fin.castAdd r j)))).val at hv'
          rw [hγ₁, show E.LF.rvtPow 0 = 1 by change E.LF.rvt ^ (0 : ℤ) = 1; exact zpow_zero _, one_mul] at hv'
          exact hv'.symm
        exact E.LF.residueHom.injective (residueRV_injective ((L.branchTag_residue E _).trans he'.symm))
      · exact Fin.append_right _ _ j
    let z := z' - shift b
    have hz : z + shift b = z' := sub_add_cancel _ _
    refine ⟨z, ξ, b, ?_, ?_⟩
    · rwa [hz, hη]
    · exact ((hlevels z ξ b).mp (by rw [hz, hη, hv]; exact v.property)).1
  let f (v : Tpts) : Cpts := ⟨back v.val, by
    obtain ⟨z, ξ, b, hv, hb⟩ := hout v
    rw [← hv, hback]
    exact ((hlevels z ξ b).mp (hv ▸ v.property)).2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro v u huv
      obtain ⟨z, ξ, b, hv, hb⟩ := hout v
      obtain ⟨z', ξ', b', hu, hb'⟩ := hout u
      have he := congrArg Subtype.val huv
      change back v.val = back u.val at he
      rw [← hv, ← hu, hback, hback] at he
      have hξ : ξ = ξ' := funext (fun i => by
        simpa only [jetCoords, d, Fin.append_right] using congrFun he (Fin.natAdd d i))
      have hz : z = z' := by
        funext i j
        simpa only [jetCoords, Fin.append_left, Equiv.symm_apply_apply] using
          congrFun he (Fin.castAdd r (finProdFinEquiv (i, j)))
      subst ξ'
      subst z'
      rw [← hb', hb] at hu
      exact Subtype.ext (hv.symm.trans hu)
    · intro v
      obtain ⟨u, hu⟩ := hfun v
      exact ⟨u, Subtype.ext hu⟩
  exact (consClass_eq_of_polynomial_bijection T C P (Equiv.ofBijective f hf) (fun _ _ => rfl)).symm

/-- Zero-centered preparation preserves the jet sum when its forms are transported. -/
theorem preservesJetSum_zeroCentered (D : ZeroCenteredData A) : L.PreservesJetSum D.bijection := by
  intro X Y hform l N l' N' hX hY
  have hcenter := L.henselian.definableClosure_subset L.hc L.S.model00
    ((mem_definableClosure_iff_raw L.hc _ _).mpr D.center_definable)
  obtain ⟨a, ha⟩ := (L.base_vf D.center).mp hcenter
  let l₀ := min (min l l') a.order
  let N₀ := max N N'
  have ha₀ : (l₀ : WithTop ℤ) ≤ a.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (show a ≠ 0 from fun h =>
      D.center_nonzero (by rw [← ha, h, map_zero]))]
    exact WithTop.coe_le_coe.mpr (min_le_right _ _)
  have hX₀ : L.IsCutoff X.obj l₀ N₀ := hX.mono L
    ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _)
  have hY₀ : L.IsCutoff Y.obj l₀ N₀ := hY.mono L
    ((min_le_left _ _).trans (min_le_right _ _)) (le_max_right _ _)
  have he (w : ℚ) : L.coeffClass X.obj l₀ N₀ w = L.coeffClass Y.obj l₀ N₀ w :=
    L.zeroCentered_coeffClass D X Y l₀ N₀ w (fun γ =>
      L.zeroCentered_coeffLocus D X Y hform hY₀ a ha ha₀ γ w)
  have hsum : L.jetSumCore X.obj l₀ N₀ = L.jetSumCore Y.obj l₀ N₀ := by simp only [jetSumCore, he]
  exact (L.jetSum_cutoff_indep_aux X.obj hX hX₀).trans (hsum.trans (L.jetSum_cutoff_indep_aux Y.obj hY₀ hY))

end SpecializingHK.PaperIII.Section4.LaurentSetting
