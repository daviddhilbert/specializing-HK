import SpecializingHK.PaperIII.Section4.RelAux1
import SpecializingHK.PaperIII.Section4.RelAux2
import FourierSection4.BoundedProduct
import FourierSection3.BoundedCodes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondProduct DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] [CharZero (VF M)] (L : LaurentSetting k M)

private abbrev mulShear (m : ℕ) : Bounded.Transport (M := M) (L.S.base : Set M) ((1 + m) + 1) :=
  L.SetK.unaryTransport (dM m) (yM m) yM_ne_dM 1 1 one_ne_zero L.SetK.one_mem_base L.SetK.one_mem_base

private abbrev mulIntegrand {m : ℕ}
    (R T : Bounded.Rep (M := M) (L.S.base : Set M) (1 + m)) :
    Bounded.Rep (M := M) (L.S.base : Set M) ((1 + m) + 1) :=
  (pullRep (cM m) cM_surjective L.SetK (prodRep L.SetK R T)).push (mulShear L m)

/-- A representative for the phase convolution is the partial integral of the sheared product,
multiplied by the class of the valuation ring. -/
def phaseProductRep {m : ℕ} (R T : Bounded.Rep (M := M) (L.S.base : Set M) (1 + m)) :
    Bounded.Rep (M := M) (L.S.base : Set M) (1 + m) :=
  smulRep L.SetK (Bounded.intObj L.hc (L.S.base : Set M)) ((mulIntegrand L R T).pint (m := 1))

set_option maxHeartbeats 800000 in
/-- The representative obtained by convolving the phases represents the product of functions. -/
theorem phaseProductRep_mk {m : ℕ} (R T : Bounded.Rep (M := M) (L.S.base : Set M) (1 + m)) :
    (Quotient.mk _ (L.phaseProductRep R T) : L.SetK.Fun (1 + m)) =
      mulFun L.SetK (Quotient.mk _ R) (Quotient.mk _ T) := by
  change smulObjFun L.SetK _ (Setting.Fun.pint L.SetK (n := 1 + m) (m := 1)
      (mulInt L.SetK (Quotient.mk _ R) (Quotient.mk _ T))) = _
  exact smulObjFun_eq' (Bounded.intObj L.hc (L.S.base : Set M)) (qS L.SetK) rfl _

private abbrev HasFibre {T : Set M} {m n : ℕ}
    (X : VFObject (M := M) T (m + n)) (a : Fin m → VF M) : Prop :=
  (Bounded.fibreObject X a).carrier.carrier.Nonempty

private theorem hasFibre_smul {m n d : ℕ} {T : Set M}
    (X : VFObject (M := M) T (m + n)) (U : VFObject (M := M) T d) (a : Fin m → VF M)
    (h : HasFibre (Bounded.permObj (finCongr (Nat.add_assoc m n d)) (VFObject.product L.hc X U)) a) :
    HasFibre X a := by
  unfold HasFibre at h
  rw [Bounded.fibreObject_product L.hc X U (Nat.add_assoc m n d) rfl a] at h
  obtain ⟨p, hp⟩ := h
  have hm := (Bounded.mem_permObj _ _ p).1 hp
  exact ⟨_, (mem_mixedProductDomain _ _ _).1 hm |>.1⟩

private theorem hasFibre_pint {m n d : ℕ} {T : Set M}
    (X : VFObject (M := M) T ((m + n) + d)) (a : Fin m → VF M)
    (h : HasFibre (Bounded.permObj (finCongr (Nat.add_assoc m n d)) X) a) :
    ∃ z : Fin n → VF M, HasFibre X (Fin.append a z) := by
  obtain ⟨⟨u,s⟩, hu⟩ := h
  obtain ⟨z,w,rfl⟩ := exists_append u
  refine ⟨z, (w,s), ?_⟩
  change (Fin.append (Fin.append a z) w, s) ∈ X.carrier.carrier
  rw [← append_assoc']
  exact hu

private theorem hasFibre_push {m n : ℕ} {T : Set M}
    (τ : Bounded.Transport (M := M) T m) (X : VFObject (M := M) T (m + n)) (a : Fin m → VF M)
    (h : HasFibre (τ.push n X) a) : HasFibre X (τ.pt a) := by
  change (Bounded.extObj (Bounded.subset_pairBase_left T a (τ.pt a))
    (Bounded.fibreObject (τ.push n X) a)).carrier.carrier.Nonempty at h
  rw [τ.fibre] at h
  exact h

private theorem hasFibre_pull {m n : ℕ} (c : Fin m → Fin n) (hsurj : Function.Surjective c)
    (X : Bounded.HomRep (M := M) (L.S.base : Set M) m) (a : Fin n → VF M)
    (h : HasFibre (pullHom c hsurj L.SetK X).2 a) : HasFibre X.2 (a ∘ c) := by
  change (Bounded.extObj (Set.subset_union_left : Bounded.adjoinPt (L.S.base : Set M) a ⊆
      _ ∪ Bounded.adjoinPt (L.S.base : Set M) (a ∘ c))
    (Bounded.fibreObject (pullHom c hsurj L.SetK X).2 a)).carrier.carrier.Nonempty at h
  rw [pullHom_fibre] at h
  exact h

private theorem hasFibre_prod {m n i j : ℕ} {T : Set M}
    (X : VFObject (M := M) T (m + i)) (Y : VFObject (M := M) T (n + j))
    (a : Fin m → VF M) (b : Fin n → VF M) (h : HasFibre (prodObj L.hc X Y) (Fin.append a b)) :
    HasFibre X a ∧ HasFibre Y b := by
  unfold HasFibre at h
  rw [fibreObject_prodObj] at h
  obtain ⟨p, hp⟩ := h
  obtain ⟨hx, hy⟩ := (mem_mixedProductDomain _ _ _).1 hp
  exact ⟨⟨_, hx⟩, ⟨_, hy⟩⟩

private theorem fibresCo_pull {m n : ℕ} (c : Fin m → Fin n) (hsurj : Function.Surjective c)
    (X : Bounded.HomRep (M := M) (L.S.base : Set M) m) (a b : Fin n → VF M)
    (h : FibresCo X.2 (a ∘ c) (b ∘ c)) : FibresCo (pullHom c hsurj L.SetK X).2 a b := by
  have E := pullHom_fibre (S := L.SetK) c hsurj X a
  have E' := pullHom_fibre (S := L.SetK) c hsurj X b
  refine ⟨fun p => ?_, fun p hp hp' => ?_⟩
  · exact (obj_eq_mem E p).trans ((h.1 _).trans (obj_eq_mem E' p).symm)
  · have hq := (obj_eq_mem E p).mp hp
    have hq' := (obj_eq_mem E' p).mp hp'
    exact (obj_eq_form E p hp hq).trans ((h.2 _ hq hq').trans (obj_eq_form E' p hp' hq').symm)

private theorem fibresCo_trans {m n : ℕ} {T : Set M}
    {X : VFObject (M := M) T (m + n)} {a b c : Fin m → VF M}
    (h : FibresCo X a b) (h' : FibresCo X b c) : FibresCo X a c :=
  ⟨fun p => (h.1 p).trans (h'.1 p), fun p ha hc =>
    (h.2 p ha ((h.1 p).mp ha)).trans (h'.2 p ((h.1 p).mp ha) hc)⟩

private theorem bounds_of_hasFibre {m n : ℕ} {B : Box m} {l N : ℤ}
    {X : VFObject (M := M) (L.S.base : Set M) (m + n)} (h : L.IsCutoffB X B l N)
    {a : Fin m → VF M} (ha : HasFibre X a) (i : Fin m) : (L.vt ^ B.lo i).val ≤ vfValue (a i) := by
  obtain ⟨⟨z,s⟩, hp⟩ := ha
  have hm : (Fin.append a z, s) ∈ X.carrier.carrier := hp
  simpa only [Prod.fst, Fin.append_left] using (h.2.1 _ hm).1 i

private theorem mem_prodRep {m n : ℕ} {R : Bounded.Rep (M := M) (L.S.base : Set M) m}
    {T : Bounded.Rep (M := M) (L.S.base : Set M) n} {Z : Bounded.HomRep (M := M) (L.S.base : Set M) (m + n)}
    (h : Z ∈ (prodRep L.SetK R T).pos ++ (prodRep L.SetK R T).neg) :
    ∃ X ∈ R.pos ++ R.neg, ∃ Y ∈ T.pos ++ T.neg, Z = prodHom L.SetK X Y := by
  simp only [prodRep, prodList, List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with (⟨X, hX, Y, hY, rfl⟩ | ⟨X, hX, Y, hY, rfl⟩) |
    (⟨X, hX, Y, hY, rfl⟩ | ⟨X, hX, Y, hY, rfl⟩)
  · exact ⟨X, List.mem_append_left _ hX, Y, List.mem_append_left _ hY, rfl⟩
  · exact ⟨X, List.mem_append_right _ hX, Y, List.mem_append_right _ hY, rfl⟩
  · exact ⟨X, List.mem_append_left _ hX, Y, List.mem_append_right _ hY, rfl⟩
  · exact ⟨X, List.mem_append_right _ hX, Y, List.mem_append_left _ hY, rfl⟩

set_option maxHeartbeats 1600000 in
/-- A box that works for both factors also works for the convolution in the phase coordinate. -/
theorem exists_worksB_phaseProductRep {m : ℕ} (R T : Bounded.Rep (M := M) (L.S.base : Set M) (1 + m))
    (B : Box m) (lo hi : ℤ) (hlt : lo < hi) {l N : ℤ}
    (hR : L.WorksB R ((Box.const 1 lo hi hlt).append B) l N)
    (hT : L.WorksB T ((Box.const 1 lo hi hlt).append B) l N) :
    ∃ l' N' : ℤ, L.WorksB (L.phaseProductRep R T) ((Box.const 1 lo hi hlt).append B) l' N' := by
  let P := (Box.const 1 lo hi hlt).append B
  let U := Bounded.intObj L.hc (L.S.base : Set M)
  obtain ⟨l', N', _, _, hcut⟩ := L.exists_list_cutoff
    ((L.phaseProductRep R T).pos ++ (L.phaseProductRep R T).neg)
  refine ⟨l', N', ?_⟩
  intro W hW
  refine IsCutoffB.of_fibresCo L (hcut W hW) ?_ ?_
  all_goals
    obtain ⟨V, hV, rfl⟩ := mem_map_pair (φ := smulHom L.SetK U) hW
    obtain ⟨Q, hQ, rfl⟩ := mem_map_pair (φ := Bounded.HomRep.pint (n := 1 + m) (m := 1)) hV
    obtain ⟨J, hJ, rfl⟩ := mem_map_pair (φ := Bounded.HomRep.push (mulShear L m)) hQ
    obtain ⟨Z, hZ, rfl⟩ := mem_map_pair (φ := pullHom (cM m) cM_surjective L.SetK) hJ
    obtain ⟨X, hX, Y, hY, rfl⟩ := mem_prodRep L hZ
    let J := pullHom (cM m) cM_surjective L.SetK (prodHom L.SetK X Y)
    let Q := J.push (mulShear L m)
    let V := Bounded.HomRep.pint (n := 1 + m) (m := 1) Q
    have hRX : L.IsCutoffB X.2 P l N := hR X hX
    have hTY : L.IsCutoffB Y.2 P l N := hT Y hY
  · intro p hp i
    let a := p.1 ∘ Fin.castAdd (V.1 + 1)
    let z := p.1 ∘ Fin.natAdd (1 + m)
    have hs : HasFibre (smulHom L.SetK U V).2 a := by
      refine ⟨(z, p.2), ?_⟩
      change (Fin.append a z, p.2) ∈ (smulHom L.SetK U V).2.carrier.carrier
      rw [show Fin.append a z = p.1 from Fin.append_castAdd_natAdd]
      exact hp
    have hV' := hasFibre_smul L V.2 U a hs
    obtain ⟨u, hu⟩ := hasFibre_pint Q.2 a hV'
    have hu' := hasFibre_push (mulShear L m) J.2 (Fin.append a u) hu
    obtain ⟨d, x, hd⟩ := exists_append a
    have hx := hasFibre_pull L (cM m) cM_surjective (prodHom L.SetK X Y) _ hu'
    change HasFibre (prodObj L.hc X.2 Y.2) (Bounded.unaryPt (dM m) (yM m) 1 1 (Fin.append a u) ∘ cM m) at hx
    rw [hd, unaryPt_dM, comp_cM] at hx
    obtain ⟨hF, hG⟩ := hasFibre_prod L X.2 Y.2 (Fin.append (d - u) x) (Fin.append u x) hx
    change (L.vt ^ P.lo i).val ≤ vfValue (a i)
    rw [hd]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hdu : (L.vt ^ lo).val ≤ vfValue (d j - u j) := by
        simpa only [P, Box.append, Box.const, Fin.append_left, Pi.sub_apply] using
          bounds_of_hasFibre L hRX hF (Fin.castAdd m j)
      have hu0 : (L.vt ^ lo).val ≤ vfValue (u j) := by
        simpa only [P, Box.append, Box.const, Fin.append_left] using
          bounds_of_hasFibre L hTY hG (Fin.castAdd m j)
      simpa only [P, Box.append, Box.const, Fin.append_left, sub_add_cancel] using
        (le_min hdu hu0).trans (Bounded.min_le_value_add (d j - u j) (u j))
    · simpa only [Fin.append_right] using bounds_of_hasFibre L hRX hF (Fin.natAdd 1 j)
  · intro a a' ha
    refine fibresCo_product L.hc V.2 U ?_
    refine fibresCo_pint Q.2 (fun u => ?_)
    refine fibresCo_push (mulShear L m) J.2 ?_
    refine fibresCo_pull L (cM m) cM_surjective (prodHom L.SetK X Y) _ _ ?_
    obtain ⟨d, x, rfl⟩ := exists_append a
    obtain ⟨d', x', rfl⟩ := exists_append a'
    change FibresCo (prodObj L.hc X.2 Y.2)
      (Bounded.unaryPt (dM m) (yM m) 1 1 (Fin.append (Fin.append d x) u) ∘ cM m)
      (Bounded.unaryPt (dM m) (yM m) 1 1 (Fin.append (Fin.append d' x') u) ∘ cM m)
    rw [unaryPt_dM, unaryPt_dM, comp_cM, comp_cM]
    have hxf := IsCutoffB.fibresCo L hRX (Fin.append (d - u) x) (Fin.append (d' - u) x') (by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left, Pi.sub_apply, sub_sub_sub_cancel_right] using ha (Fin.castAdd m j)
      · simpa only [Fin.append_right] using ha (Fin.natAdd 1 j))
    have hyf := IsCutoffB.fibresCo L hTY (Fin.append u x) (Fin.append u x') (by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [P, Box.append, Box.const, Fin.append_left, sub_self] using
          L.vt_zpow_le_vfValue_zero hi
      · simpa only [Fin.append_right] using ha (Fin.natAdd 1 j))
    exact fibresCo_trans (fibresCo_prodObj L.hc _ _ _ hxf) (fibresCo_prodObj_right L.hc _ _ _ hyf)

end SpecializingHK.PaperIII.Section4.LaurentSetting
