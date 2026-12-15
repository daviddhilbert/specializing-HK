import «section 6».SpecialCovariant
import «section 6».FiniteFocusImages

/-! Translation identities for the special covariant maps used in the jet formula. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section6

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S : Set M} {n r : ℕ} {A : DefSet (rawMixedSpace (M := M) n r) S}

omit [M ⊨ Axioms.ACVF] in
private theorem definable_coordinate_of_unique_tuple {ι κ : Type} [Finite ι] [Finite κ]
    {T : Set M} {R : Set (ι ⊕ κ → M)} (hR : T.Definable LRV R)
    {a : ι → M} {b : κ → M} (ha : ∀ j, a j ∈ T) (hb : Sum.elim a b ∈ R)
    (hu : ∀ y : κ → M, Sum.elim a y ∈ R → y = b) (i : κ) :
    T.Definable₁ LRV {b i} := by
  let f (y : κ → M) : ι ⊕ κ → M := Sum.elim a y
  have hf : T.DefinableMap LRV f := by
    rintro (j | j)
    · exact LRV.definableFun_const κ (ha j)
    · exact Set.DefinableFun.proj LRV
  have hsingleton : f ⁻¹' R = {b} := by
    ext y
    exact ⟨hu y, fun hy => (Set.mem_singleton_iff.mp hy).symm ▸ hb⟩
  have hdef : T.Definable LRV ({b} : Set (κ → M)) :=
    hsingleton ▸ hR.preimage_map hf
  change T.Definable LRV {x : Fin 1 → M | x 0 ∈ {b i}}
  have hprojection := hdef.image_comp (fun _ : Fin 1 => i)
  convert hprojection using 1
  ext x
  constructor
  · intro hx
    refine ⟨b, Set.mem_singleton b, ?_⟩
    funext j
    rw [Fin.eq_zero j]
    exact (Set.mem_singleton_iff.mp hx).symm
  · rintro ⟨y, hy, rfl⟩
    change y i ∈ ({b i} : Set M)
    rw [Set.mem_singleton_iff.mp hy]
    exact Set.mem_singleton (b i)

omit [M ⊨ Axioms.ACVF] in
/-- The coordinates of the image of a point under a mixed definable map are definable over
any parameter set that contains the original parameters and the coordinates of the point. -/
theorem mixed_map_named_coordinates {s : ℕ} {B : DefSet (rawMixedSpace (M := M) n s) S}
    (f : Map A B) {T : Set M} (hST : S ⊆ T) (p : A)
    (hp : ∀ i, mixedValues p.val i ∈ T) (i : Fin n ⊕ Fin s) :
    T.Definable₁ LRV {mixedValues (f p).val i} := by
  let P := rawMixedSpace (M := M) n r
  let Q := rawMixedSpace (M := M) n s
  have hGraph := f.graph_definable.mono P Q hST
  apply definable_coordinate_of_unique_tuple hGraph hp
  · exact (P.relation_decode Q f.graph ⟨mixedValues p.val, mixedValues_mem_domain _⟩
      ⟨mixedValues (f p).val, mixedValues_mem_domain _⟩).mpr (by
        rw [decode_mixedValues, decode_mixedValues]
        exact (f.graph_apply p _).mpr rfl)
  · intro y hy
    obtain ⟨hx, hy', hxy⟩ := hy
    have hyQ : y ∈ Q.domain := by simpa only [Sum.elim_comp_inr] using hy'
    have hpP : P.decode ⟨Sum.elim (mixedValues p.val) y ∘ Sum.inl, hx⟩ = p.val :=
      decode_mixedValues p.val
    have heval : Q.decode ⟨y, hyQ⟩ = (f p).val :=
      ((f.graph_apply p _).mp (hpP ▸ hxy)).symm
    exact (mixedValues_decode ⟨y, hyQ⟩).symm.trans (congrArg mixedValues heval)

/-- On the active locus, the focus of a centripetal translation is definable over its
complementary valued-field coordinates, its RV labels, and the original parameters. -/
theorem centripetal_focus_named {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (D : CentripetalData (G := G) A) {T : Set M} (hST : S ⊆ T) (p : focusActive A D.activeTags)
    (hp : ∀ i : Fin n ⊕ Fin r, i ≠ Sum.inl D.coordinate → mixedValues p.val i ∈ T) :
    T.Definable₁ LRV {(D.extendedFocus p.val).val} := by
  let P := rawMixedSpace (M := M) n r
  let Q := rawVFSpace (M := M) 1
  let I := {i : Fin n ⊕ Fin r // i ≠ Sum.inl D.coordinate}
  let e : I ⊕ Fin 1 → P.Index ⊕ Q.Index := Sum.map Subtype.val id
  let R := P.relation Q D.focusMap.graph
  let R' := (fun x : P.Index ⊕ Q.Index → M => x ∘ e) '' R
  let a : I → M := fun i => mixedValues p.val i.val
  let b : Fin 1 → M := vfValues (D.focusMap p).val
  have hR : T.Definable LRV R := D.focusMap.graph_definable.mono P Q hST
  have hR' : T.Definable LRV R' := hR.image_comp e
  have hb : Sum.elim a b ∈ R' := by
    refine ⟨Sum.elim (mixedValues p.val) b, (scalarMapGraph_iff D.focusMap _).mpr ⟨p, rfl⟩, ?_⟩
    funext j
    cases j <;> rfl
  have hu (y : Fin 1 → M) (hy : Sum.elim a y ∈ R') : y = b := by
    obtain ⟨w, hwR, hw⟩ := hy
    obtain ⟨q', rfl⟩ := (scalarMapGraph_iff D.focusMap w).mp hwR
    have hraw (i : I) : mixedValues q'.val i.val = mixedValues p.val i.val := by
      exact congrFun hw (Sum.inl i)
    have hrv : q'.val.2 = p.val.2 := by
      funext j
      exact Subtype.ext (hraw ⟨Sum.inr j, Sum.inr_ne_inl⟩)
    have hfixed (i : Fin n) (hi : i ≠ D.coordinate) : q'.val.1 i = p.val.1 i :=
      Subtype.ext (hraw ⟨Sum.inl i, fun he => hi (Sum.inl.inj he)⟩)
    have hfocus := D.extendedFocus_same_other q'.property.1 p.property.1 hrv hfixed
    rw [D.extendedFocus_active q'.property.1 q'.property.2,
      D.extendedFocus_active p.property.1 p.property.2, ← D.focusMap_eq q', ← D.focusMap_eq p] at hfocus
    funext i
    have hval : y i = vfValues (D.focusMap q').val i := (congrFun hw (Sum.inr i)).symm
    rw [hval, Fin.eq_zero i]
    exact congrArg Subtype.val hfocus
  have hn := definable_coordinate_of_unique_tuple hR' (fun i => hp i.val i.property) hb hu 0
  rw [D.extendedFocus_active p.property.1 p.property.2, ← D.focusMap_eq p]
  exact hn

/-- A centripetal map preserves all valued-field coordinates other than the one it translates. -/
theorem centripetal_other_coordinate {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (D : CentripetalData (G := G) A) (p : Mixed M n r) {i : Fin n} (hi : i ≠ D.coordinate) :
    (D.point p).1 i = p.1 i :=
  Function.update_of_ne hi _ _

/-- For two points in the same branch of a centripetal map with the same complementary
coordinates, the difference of their valued-field coordinates equals the difference of their
images. The image labels determine both the source labels and the branch. -/
theorem centripetal_difference {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (h00 : M ⊨ Axioms.ACVF00) (D : CentripetalData (G := G) A)
    {p q : Mixed M n r} (hp : p ∈ A.carrier) (hq : q ∈ A.carrier)
    (htag : (D.point p).2 = (D.point q).2)
    (hother : ∀ i ≠ D.coordinate, (D.point p).1 i = (D.point q).1 i) :
    p.2 = q.2 ∧ p.1 - q.1 = (D.point p).1 - (D.point q).1 := by
  have hlabels : p.2 = q.2 := by
    funext i
    simpa only [CentripetalData.point, Fin.append_right] using
      congrFun htag (Fin.natAdd 1 i)
  have hbranch : D.core p = D.core q := by
    apply branchTag_injective h00
    simpa only [CentripetalData.point, Fin.append_left] using
      congrFun htag (Fin.castAdd r (0 : Fin 1))
  have hfixed (i : Fin n) (hi : i ≠ D.coordinate) : p.1 i = q.1 i := by
    simpa only [centripetal_other_coordinate D _ hi] using hother i hi
  have hfocus := D.extendedFocus_same_other hp hq hlabels hfixed
  refine ⟨hlabels, ?_⟩
  funext i
  by_cases hi : i = D.coordinate
  · subst i
    simp only [Pi.sub_apply, CentripetalData.point, Function.update_self, hbranch, hfocus]
    abel
  · simp only [Pi.sub_apply, centripetal_other_coordinate D _ hi]

/-- For two points of a zero-centered map whose images have the same labels, the source labels
are the same and the valued-field difference is preserved. -/
theorem zeroCentered_difference (h00 : M ⊨ Axioms.ACVF00) (D : ZeroCenteredData A)
    {p q : Mixed M n r} (htag : (D.point p).2 = (D.point q).2) :
    p.2 = q.2 ∧ p.1 - q.1 = (D.point p).1 - (D.point q).1 := by
  have hlabels : p.2 = q.2 := by
    funext i
    simpa only [ZeroCenteredData.point, ZeroCenteredData.tags, Fin.append_right] using
      congrFun htag (Fin.natAdd n i)
  have hbranch : D.core p = D.core q := by
    apply D.tags_injective h00 p.2
    simpa only [ZeroCenteredData.point, ← hlabels] using htag
  refine ⟨hlabels, ?_⟩
  simp only [ZeroCenteredData.point, hbranch]
  abel

/-- A perturbation in the translated centripetal coordinate lifts uniquely whenever the target
contains the perturbed point with its original labels. Its preimage is the same perturbation of
the original point. -/
theorem centripetal_perturbation {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (h00 : M ⊨ Axioms.ACVF00) (D : CentripetalData (G := G) A)
    {p : Mixed M n r} (hp : p ∈ A.carrier) (e : Fin n → VF M)
    (he : ∀ i ≠ D.coordinate, e i = 0)
    (hout : ((D.point p).1 + e, (D.point p).2) ∈ D.map.image.carrier) :
    (p.1 + e, p.2) ∈ A.carrier ∧
      D.point (p.1 + e, p.2) = ((D.point p).1 + e, (D.point p).2) := by
  rw [D.image_carrier] at hout
  obtain ⟨q, hq, hqout⟩ := hout
  have htag := congrArg Prod.snd hqout
  have hother (i : Fin n) (hi : i ≠ D.coordinate) : (D.point q).1 i = (D.point p).1 i := by
    simpa only [Pi.add_apply, he i hi, add_zero] using congrFun (congrArg Prod.fst hqout) i
  obtain ⟨hlabel, hdiff⟩ := centripetal_difference h00 D hq hp htag hother
  have heq : q.1 = p.1 + e := by
    rw [congrArg Prod.fst hqout] at hdiff
    rw [show (D.point p).1 + e - (D.point p).1 = e by abel] at hdiff
    exact sub_eq_iff_eq_add'.mp hdiff
  have hqeq : q = (p.1 + e, p.2) := Prod.ext heq hlabel
  exact ⟨hqeq ▸ hq, hqeq ▸ hqout⟩

/-- A valued-field perturbation of the output of a zero-centered map lifts to the same
perturbation of the input whenever the target contains the perturbed point with its labels. -/
theorem zeroCentered_perturbation (h00 : M ⊨ Axioms.ACVF00) (D : ZeroCenteredData A)
    (p : Mixed M n r) (e : Fin n → VF M)
    (hout : ((D.point p).1 + e, (D.point p).2) ∈ D.map.image.carrier) :
    (p.1 + e, p.2) ∈ A.carrier ∧
      D.point (p.1 + e, p.2) = ((D.point p).1 + e, (D.point p).2) := by
  rw [D.image_carrier] at hout
  obtain ⟨q, hq, hqout⟩ := hout
  have htag := congrArg Prod.snd hqout
  obtain ⟨hlabel, hdiff⟩ := zeroCentered_difference h00 D htag
  have heq : q.1 = p.1 + e := by
    rw [congrArg Prod.fst hqout] at hdiff
    rw [show (D.point p).1 + e - (D.point p).1 = e by abel] at hdiff
    exact sub_eq_iff_eq_add'.mp hdiff
  have hqeq : q = (p.1 + e, p.2) := Prod.ext heq hlabel
  exact ⟨hqeq ▸ hq, hqeq ▸ hqout⟩

/-- A valued-field perturbation of a regularized point lifts to the same perturbation of the
source whenever the recorded RV labels still belong to the target. -/
theorem regularization_perturbation (A : DefSet (rawMixedSpace (M := M) n r) S)
    (p : Mixed M n r) (e : Fin n → VF M)
    (hout : (p.1 + e, (regularize p).2) ∈ (regularizeMap A).image.carrier) :
    (p.1 + e, p.2) ∈ A.carrier ∧ regularize (p.1 + e, p.2) = (p.1 + e, (regularize p).2) := by
  rw [regularization_carrier] at hout
  obtain ⟨q, hq, hqout⟩ := hout
  have hfield : q.1 = p.1 + e := congrArg Prod.fst hqout
  have hlabel : q.2 = p.2 := by
    funext i
    simpa only [regularize, Fin.append_right] using
      congrArg (fun s : Mixed M n (n + r) => s.2 (Fin.natAdd n i)) hqout
  have hqeq : q = (p.1 + e, p.2) := Prod.ext hfield hlabel
  exact ⟨hqeq ▸ hq, hqeq ▸ hqout⟩

end SpecializingHK.PaperIII.Section4
