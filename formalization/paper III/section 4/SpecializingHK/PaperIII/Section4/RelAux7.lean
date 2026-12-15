import SpecializingHK.PaperIII.Section4.Exp
import SpecializingHK.PaperIII.Section4.RelAux4
import Mathlib.Algebra.MvPolynomial.Funext

/-! # The phase on the points of a residue-field fibre -/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] [CharZero k] {D : ConsSet k} {e : Bool}

private theorem mem_cast_tuple {F : Type} {n d : ℕ} (h : n = d) (S : Set (Fin n → F))
    (w : Fin d → F) : w ∈ (h ▸ S : Set (Fin d → F)) ↔ (fun i => w (Fin.cast h i)) ∈ S := by
  cases h
  rfl

private theorem apply_cast_tuple {F : Type} {n d : ℕ} (h : n = d) (f : (Fin n → F) → F)
    (w : Fin d → F) : (h ▸ f : (Fin d → F) → F) w = f (fun i => w (Fin.cast h i)) := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem fibreAt_tuple_of_eq (P : ConsPres D e)
    {F : Type} [Field F] [IsAlgClosed F] [CharZero F] [Algebra k F]
    (a : Fin D.dim → F) (p : Aff k D.dim) (hp : tuplePoint (k := k) a = p)
    (inst : Algebra (ResField D.dim p) F)
    (hinst : ∀ x : ResField D.dim (tuplePoint (k := k) a),
      @algebraMap (ResField D.dim (tuplePoint (k := k) a)) F _ _
        (ConsPres.tupleResidueAlgebra (k := k) (D := D) a) x =
      @algebraMap (ResField D.dim p) F _ _ inst (hp ▸ x))
    (w : Fin (0 + P.N) → F) :
    letI := inst
    let u : Fin P.N → F := w ∘ (finCongr (Nat.zero_add P.N)).symm
    (tuplePoint (k := ResField D.dim p) w ∈ (P.fibreAt p).Z ↔
      tuplePoint (k := k) (Fin.append a u) ∈ P.Z) ∧
    (MvPolynomial.aeval w (P.fibreAt p).phase = MvPolynomial.aeval (Fin.append a u) P.phase) := by
  subst p
  have hinst_eq : ConsPres.tupleResidueAlgebra (k := k) (D := D) a = inst := by
    apply Algebra.algebra_ext
    exact hinst
  subst inst
  let _ := ConsPres.tupleResidueAlgebra (k := k) (D := D) a
  let Q := P.fibreAt (tuplePoint (k := k) a)
  let u : Fin P.N → F := w ∘ (finCongr (Nat.zero_add P.N)).symm
  have hu : (fun i : Fin (0 + P.N) => u (Fin.cast (Nat.zero_add P.N) i)) = w := by
    funext i
    simp [u]
  constructor
  · have hm := P.fibrePoints_mem a u
    change u ∈ (P.fibrePoints a).carrier ↔ _ at hm
    have hr : u ∈ (P.fibrePoints a).carrier ↔ tuplePoint (k := ResField D.dim (tuplePoint a)) w ∈ Q.Z := by
      have h := mem_cast_tuple (Nat.zero_add P.N)
        {v : Fin (0 + P.N) → F | tuplePoint (k := ResField D.dim (tuplePoint a)) v ∈ Q.Z} u
      rw [hu] at h
      exact h
    exact hr.symm.trans hm
  · have hp := P.fibrePoints_phase a u
    change (P.fibrePoints a).phase u = _ at hp
    have ht := apply_cast_tuple (Nat.zero_add P.N)
      (fun v : Fin (0 + P.N) → F => MvPolynomial.aeval v Q.phase) u
    rw [hu] at ht
    exact ht.symm.trans hp

set_option backward.isDefEq.respectTransparency false in
/-- A residue-field fibre is evaluated by adjoining the residue coordinates of the base point. -/
theorem ConsPres.fibreAt_residueCoords (P : ConsPres D e) (p : Aff k D.dim)
    {F : Type} [Field F] [IsAlgClosed F] [CharZero F] [Algebra k F] [Algebra (ResField D.dim p) F]
    [IsScalarTower k (ResField D.dim p) F] (w : Fin (0 + P.N) → F) :
    let a : Fin D.dim → F := fun i => algebraMap (ResField D.dim p) F (residueCoordinate p (MvPolynomial.X i))
    let u : Fin P.N → F := w ∘ (finCongr (Nat.zero_add P.N)).symm
    (tuplePoint (k := ResField D.dim p) w ∈ (P.fibreAt p).Z ↔
      tuplePoint (k := k) (Fin.append a u) ∈ P.Z) ∧
    (MvPolynomial.aeval w (P.fibreAt p).phase = MvPolynomial.aeval (Fin.append a u) P.phase) := by
  let a : Fin D.dim → F := fun i => algebraMap (ResField D.dim p) F (residueCoordinate p (MvPolynomial.X i))
  have hp : tuplePoint (k := k) a = p := tuplePoint_residueCoords p
  have hi (x : ResField D.dim (tuplePoint (k := k) a)) :
      @algebraMap (ResField D.dim (tuplePoint (k := k) a)) F _ _
        (ConsPres.tupleResidueAlgebra (k := k) (D := D) a) x =
      algebraMap (ResField D.dim p) F (hp ▸ x) := by
    have hx := tupleResidueHom_residueCoords (m := D.dim) p (N := F) (hp ▸ x)
    dsimp only at hx
    have hcast (p₀ : Aff k D.dim) (h₀ : tuplePoint (k := k) a = p₀)
        (y : ResField D.dim (tuplePoint (k := k) a)) :
        (h₀ ▸ (h₀ ▸ y : ResField D.dim p₀) : ResField D.dim (tuplePoint (k := k) a)) = y := by
      cases h₀
      rfl
    rw [hcast p hp x] at hx
    exact hx
  exact fibreAt_tuple_of_eq P a p hp _ hi w

omit [CharZero k] in
private theorem consPres_eq {P Q : ConsPres D e} (hN : P.N = Q.N)
    (hZ : HEq P.Z Q.Z) (hφ : HEq P.phase Q.phase) : P = Q := by
  cases P
  cases Q
  cases hN
  cases hZ
  cases hφ
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Taking the fibre of a presentation gives any presentation with the same tuples and phases over the residue field. -/
theorem K0.fibre_pres_of_points (P : ConsPres D e) (p : D.carrier)
    (Q : ConsPres (ConsSet.pt (ResField D.dim p.1)) e) (hN : Q.N = P.N)
    {F : Type} [Field F] [IsAlgClosed F] [CharZero F] [Algebra k F] [Algebra (ResField D.dim p.1) F]
    [IsScalarTower k (ResField D.dim p.1) F]
    (hpts : ∀ w : Fin (0 + Q.N) → F,
      let a : Fin D.dim → F := fun i => algebraMap (ResField D.dim p.1) F (residueCoordinate p.1 (MvPolynomial.X i))
      let u : Fin P.N → F := fun i => w (Fin.cast (congrArg (0 + ·) hN).symm
        ((finCongr (Nat.zero_add P.N)).symm i))
      (tuplePoint (k := ResField D.dim p.1) w ∈ Q.Z ↔ tuplePoint (k := k) (Fin.append a u) ∈ P.Z) ∧
      (MvPolynomial.aeval w Q.phase = MvPolynomial.aeval (Fin.append a u) P.phase)) :
    K0.fibre p P.cls = Q.cls := by
  rw [P.fibreAt_cls p]
  congr 1
  rcases Q with ⟨n, Z, hZ, hZD, φ, hφ⟩
  dsimp only at hN
  subst n
  let R := P.fibreAt p.1
  have hp (w : Fin (0 + P.N) → F) :
      (tuplePoint (k := ResField D.dim p.1) w ∈ R.Z ↔ tuplePoint (k := ResField D.dim p.1) w ∈ Z) ∧
      (MvPolynomial.aeval w R.phase = MvPolynomial.aeval w φ) := by
    have h := P.fibreAt_residueCoords p.1 w
    have h' := hpts w
    exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩
  have hZ_eq : R.Z = Z := constructible_eq_of_tuplePoints (𝕂 := F) _ _ R.isConstructible hZ (fun w => (hp w).1)
  have hφ_eq : R.phase = φ := by
    apply MvPolynomial.map_injective (algebraMap (ResField D.dim p.1) F) (RingHom.injective _)
    apply MvPolynomial.funext
    intro w
    rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
    exact (hp w).2
  exact consPres_eq rfl (heq_of_eq hZ_eq) (heq_of_eq hφ_eq)

omit [CharZero k] in
set_option backward.isDefEq.respectTransparency false in
/-- Adding a polynomial phase to a constructible class inserts its pull-back on the source before push-forward. -/
theorem K0.phasePush_consClass {C D D' : ConsSet k} (π : ConsSet.Hom D D') (ρ : ConsSet.Hom C D)
    (φ : MvPolynomial (Fin D.dim) k) (ψ : MvPolynomial (Fin C.dim) k)
    (hψ : ρ.hom.appTop.hom (polyPhase φ) = polyPhase ψ) :
    K0.phasePush π φ (K0.consClass (e := e) ρ) =
      K0.push (ρ.comp π) (K0.phased (e := true) C ψ (fun h => Bool.noConfusion h)) := by
  change K0.phasePush π φ (K0.push ρ (∑ i : C.partition.index, K0.cls (C.pieceAdm e i))) = _
  simp only [K0.phased, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K0.push_cls, K0.phasePush_cls, K0.push_cls]
  apply K0.cls_iso
  let j := (C.pieceAdm e i).1.map
  refine { iso := Iso.refl _, «over» := ?_, phase := ?_ }
  · change 𝟙 _ ≫ (j ≫ (ρ.hom ≫ π.hom)) = (j ≫ ρ.hom) ≫ π.hom
    rw [Category.id_comp, Category.assoc]
  · change (𝟙 _ : (C.pieceAdm e i).1.Y.X ⟶ _).appTop.hom (j.appTop.hom (polyPhase ψ)) =
      0 + (j ≫ ρ.hom).appTop.hom (polyPhase φ)
    rw [Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply, zero_add, appTop_comp_apply, hψ]

omit [CharZero k] in
set_option backward.isDefEq.respectTransparency false in
/-- A closed immersion that identifies two constructible sets over a base identifies their classes when it preserves the phase. -/
theorem K0.phased_closedImmersion_image {C C' D : ConsSet k}
    (ρ : ConsSet.Hom C D) (ρ' : ConsSet.Hom C' D) (f : Aff k C.dim ⟶ Aff k C'.dim) [IsClosedImmersion f]
    (hf : f ≫ ρ'.hom = ρ.hom) (him : C'.carrier = f '' C.carrier)
    (φ : MvPolynomial (Fin C.dim) k) (φ' : MvPolynomial (Fin C'.dim) k)
    (hφ : f.appTop.hom (polyPhase φ') = polyPhase φ) :
    K0.push ρ (K0.phased (e := true) C φ (fun h => Bool.noConfusion h)) =
      K0.push ρ' (K0.phased (e := true) C' φ' (fun h => Bool.noConfusion h)) := by
  let I := C.partition.index
  let P : I → Variety k := fun i => (C.pieceAdm true i).1.Y
  let ι : ∀ i, (P i).X ⟶ Aff k C.dim := fun i => (C.pieceAdm true i).1.map
  have hι_imm (i : I) : IsImmersion (ι i) :=
    reducedLocallyClosedInclusion_isImmersion (C.partition.piece i) (C.partition.locallyClosed i)
  let g : ∀ i, (P i).X ⟶ Aff k C'.dim := fun i => ι i ≫ f
  have hg_imm (i : I) : IsImmersion (g i) := by
    dsimp only [g]
    have := hι_imm i
    infer_instance
  have hg_over (i : I) : g i ≫ affStr k C'.dim = (P i).str := by
    dsimp only [g]
    rw [← ρ'.over, ← Category.assoc, Category.assoc (ι i), hf, Category.assoc, ρ.over]
    exact (C.pieceAdm true i).1.over
  have hrange (i : I) : Set.range (g i) = f '' C.partition.piece i := by
    change Set.range (f ∘ ι i) = _
    rw [Set.range_comp]
    exact congrArg (f '' ·)
      (reducedLocallyClosedInclusion_range (C.partition.piece i) (C.partition.locallyClosed i))
  have hsub (i : I) : Set.range (g i) ⊆ C'.carrier := by
    rw [hrange i, him]
    exact Set.image_mono (C.partition_subset i)
  have hinj : Function.Injective f := (inferInstance : IsClosedImmersion f).isClosedEmbedding.injective
  have hpart (x : Aff k C'.dim) : x ∈ C'.carrier ↔ ∃! i : I, x ∈ Set.range (g i) := by
    simp_rw [hrange]
    rw [him]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi, hu⟩ := (C.partition.partition y).mp hy
      refine ⟨i, ⟨y, hi, rfl⟩, ?_⟩
      rintro j ⟨z, hz, heq⟩
      exact hu j (hinj heq ▸ hz)
    · rintro ⟨i, ⟨y, hy, rfl⟩, _⟩
      exact ⟨y, C.partition_subset i hy, rfl⟩
  rw [K0.phased_immersed_partition C' φ' _ P g hg_over hsub hpart]
  simp only [K0.phased, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K0.push_cls, K0.push_cls]
  apply K0.cls_iso
  refine { iso := Iso.refl _, «over» := ?_, phase := ?_ }
  · change 𝟙 _ ≫ ((ι i ≫ f) ≫ ρ'.hom) = ι i ≫ ρ.hom
    rw [Category.id_comp, Category.assoc, hf]
  · change (𝟙 _ : (P i).X ⟶ _).appTop.hom ((ι i ≫ f).appTop.hom (polyPhase φ')) =
      (ι i).appTop.hom (polyPhase φ)
    rw [Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply, appTop_comp_apply, hφ]

omit [CharZero k] in
private theorem renameMap_surjective {m n : ℕ} (u : Fin m ≃ Fin n) :
    Function.Surjective (renameMap (k := k) u) := by
  intro x
  let i := renameMapIso (k := k) u
  refine ⟨i.inv x, ?_⟩
  change i.hom (i.inv x) = x
  rw [← Scheme.Hom.comp_apply, i.inv_hom_id]
  rfl

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The fibre of a phased constructible class can be computed by splitting its coordinates into base and fibre coordinates. -/
theorem K0.fibre_phased_renamed {m : ℕ} {C : ConsSet k} (p : (ConsSet.univ k m).carrier)
    (C' : ConsSet (ResField m p.1)) (ρ : ConsSet.Hom C (ConsSet.univ k m))
    (u : Fin (m + C'.dim) ≃ Fin C.dim) (hρ : ρ.hom = renameMap (u ∘ Fin.castAdd C'.dim))
    (φ : MvPolynomial (Fin C.dim) k) (φ' : MvPolynomial (Fin C'.dim) (ResField m p.1))
    {F : Type} [Field F] [IsAlgClosed F] [CharZero F] [Algebra k F] [Algebra (ResField m p.1) F]
    [IsScalarTower k (ResField m p.1) F]
    (hpts : ∀ y : Fin C'.dim → F,
      let a : Fin m → F := fun i => algebraMap (ResField m p.1) F (residueCoordinate p.1 (MvPolynomial.X i))
      (tuplePoint (k := ResField m p.1) y ∈ C'.carrier ↔
        tuplePoint (k := k) (Fin.append a y ∘ u.symm) ∈ C.carrier) ∧
      (MvPolynomial.aeval y φ' = MvPolynomial.aeval (Fin.append a y ∘ u.symm) φ)) :
    K0.fibre p (K0.push ρ (K0.phased (e := true) C φ (fun h => Bool.noConfusion h))) =
      K0.push C'.toPt (K0.phased (e := true) C' φ' (fun h => Bool.noConfusion h)) := by
  let F₀ := ResField m p.1
  let d := C'.dim
  let v : Fin (0 + d) ≃ Fin d := finCongr (Nat.zero_add d)
  let P : ConsPres (ConsSet.univ k m) true :=
    ⟨d, renameMap u.symm ⁻¹' C.carrier, isConstructible_preimage_specMap _ C.isConstructible,
      fun _ _ => Set.mem_univ _, MvPolynomial.rename u.symm φ, fun h => Bool.noConfusion h⟩
  let Q : ConsPres (ConsSet.pt F₀) true :=
    ⟨d, renameMap v.symm ⁻¹' C'.carrier, isConstructible_preimage_specMap _ C'.isConstructible,
      fun _ _ => Set.mem_univ _, MvPolynomial.rename v.symm φ', fun h => Bool.noConfusion h⟩
  have hp : renameMap (k := k) u.symm ≫ ρ.hom = P.proj.hom := by
    rw [hρ, renameMap_comp]
    change renameMap (u.symm ∘ (u ∘ Fin.castAdd d)) = renameMap (Fin.castAdd d)
    congr 1
    funext i
    exact u.symm_apply_apply _
  have hq : renameMap (k := F₀) v.symm ≫ C'.toPt.hom = Q.proj.hom := by
    apply (cancel_mono (affStr F₀ 0)).mp
    have hC : C'.toPt.hom ≫ affStr F₀ 0 = affStr F₀ C'.dim := C'.toPt.over
    have hQ : Q.proj.hom ≫ affStr F₀ 0 = affStr F₀ Q.set.dim := Q.proj.over
    rw [Category.assoc, hC, hQ]
    exact renameMap_over v.symm
  have hP : P.cls = K0.push ρ (K0.phased (e := true) C φ (fun h => Bool.noConfusion h)) := by
    let : IsClosedImmersion (renameMap (k := k) u.symm) :=
      IsClosedImmersion.spec_of_surjective _ (MvPolynomial.rename_surjective _ u.symm.surjective)
    exact K0.phased_closedImmersion_image P.proj ρ _ hp
      (Set.image_preimage_eq _ (renameMap_surjective u.symm)).symm _ _
      (renameMap_appTop_polyGlobal u.symm φ)
  have hQ : Q.cls = K0.push C'.toPt (K0.phased (e := true) C' φ' (fun h => Bool.noConfusion h)) := by
    let : IsClosedImmersion (renameMap (k := F₀) v.symm) :=
      IsClosedImmersion.spec_of_surjective _ (MvPolynomial.rename_surjective _ v.symm.surjective)
    exact K0.phased_closedImmersion_image Q.proj C'.toPt _ hq
      (Set.image_preimage_eq _ (renameMap_surjective v.symm)).symm _ _
      (renameMap_appTop_polyGlobal v.symm φ')
  rw [← hP, ← hQ]
  let _ : Algebra (ResField (ConsSet.univ k m).dim p.1) F :=
    inferInstanceAs (Algebra (ResField m p.1) F)
  let _ : IsScalarTower k (ResField (ConsSet.univ k m).dim p.1) F :=
    inferInstanceAs (IsScalarTower k (ResField m p.1) F)
  apply K0.fibre_pres_of_points P p Q rfl (F := F)
  intro w
  let a : Fin m → F := fun i => algebraMap (ResField m p.1) F (residueCoordinate p.1 (MvPolynomial.X i))
  let y := w ∘ v.symm
  change ((renameMap v.symm (tuplePoint w) ∈ C'.carrier) ↔
      renameMap u.symm (tuplePoint (Fin.append a y)) ∈ C.carrier) ∧
    (MvPolynomial.aeval w (MvPolynomial.rename v.symm φ') =
      MvPolynomial.aeval (Fin.append a y) (MvPolynomial.rename u.symm φ))
  simp only [renameMap_tuplePoint]
  exact ⟨(hpts y).1, (MvPolynomial.aeval_rename v.symm w φ').trans
    ((hpts y).2.trans (MvPolynomial.aeval_rename u.symm (Fin.append a y) φ).symm)⟩

end SpecializingHK.PaperIII.Section4
