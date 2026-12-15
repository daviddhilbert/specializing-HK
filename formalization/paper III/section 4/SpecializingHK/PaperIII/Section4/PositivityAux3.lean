import SpecializingHK.PaperIII.Section4.Rel
import SpecializingHK.PaperIII.Section4.FiniteField

/-!
# Finite-field realization of coordinate push-forwards

The graph of a coordinate projection gives a presentation over the target affine space.
Its finite-field realization sums over the corresponding coordinate fibre.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory DiamondIntegral.Section5
open scoped BigOperators

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] [CharZero k] {R : Subring k} {d b : ℕ}

namespace PresModel

private def graphIdx {n : ℕ} (i : Fin b → Fin n) : Fin (b + n) → Fin n :=
  Fin.append i id

private def graphMap {n : ℕ} (i : Fin b → Fin n) : Aff k n ⟶ Aff k (b + n) :=
  renameMap (graphIdx i)

omit [CharZero k] in
private theorem graphMap_closed {n : ℕ} (i : Fin b → Fin n) :
    IsClosedImmersion (graphMap (k := k) i) :=
  IsClosedImmersion.spec_of_surjective _ (MvPolynomial.rename_surjective _ <| by
    intro j
    exact ⟨Fin.natAdd b j, Fin.append_right _ _ _⟩)

private def graphEq {n : ℕ} (i : Fin b → Fin n) (j : Fin b) :
    MvPolynomial (Fin (b + n)) R :=
  .X (Fin.castAdd n j) - .X (Fin.natAdd b (i j))

private theorem graphIdx_natural {n : ℕ} (i : Fin b → Fin n) :
    graphIdx i ∘ Fin.natAdd b = id := by
  funext j
  simp [graphIdx]

omit [CharZero k] in
private theorem graphMap_preimage_mem {n : ℕ} (i : Fin b → Fin n) (x : Aff k n)
    (p : MvPolynomial (Fin n) R) :
    MvPolynomial.map R.subtype (MvPolynomial.rename (Fin.natAdd b) p) ∈
        (graphMap i x).asIdeal ↔ MvPolynomial.map R.subtype p ∈ x.asIdeal := by
  rw [MvPolynomial.map_rename]
  change MvPolynomial.rename (graphIdx i)
    (MvPolynomial.rename (Fin.natAdd b) (MvPolynomial.map R.subtype p)) ∈ x.asIdeal ↔ _
  rw [MvPolynomial.rename_rename, graphIdx_natural, MvPolynomial.rename_id_apply]

omit [CharZero k] in
private theorem graphMap_eq_mem {n : ℕ} (i : Fin b → Fin n) (x : Aff k n) (j : Fin b) :
    MvPolynomial.map R.subtype (graphEq i j) ∈ (graphMap i x).asIdeal := by
  change MvPolynomial.rename (graphIdx i) (MvPolynomial.map R.subtype (graphEq i j)) ∈ x.asIdeal
  rw [graphEq, (MvPolynomial.map R.subtype).map_sub]
  have he := (MvPolynomial.rename (R := k) (graphIdx i)).map_sub
    (MvPolynomial.map R.subtype (MvPolynomial.X (Fin.castAdd n j)))
    (MvPolynomial.map R.subtype (MvPolynomial.X (Fin.natAdd b (i j))))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at he
  rw [he]
  simp only [MvPolynomial.map_X, MvPolynomial.rename_X, graphIdx,
    Fin.append_left, Fin.append_right, id_eq, sub_self, Ideal.zero_mem]

omit [CharZero k] in
private theorem graphMap_range_of_eqs {n : ℕ} (i : Fin b → Fin n)
    (x : Aff k (b + n)) (hx : ∀ j, MvPolynomial.map R.subtype (graphEq i j) ∈ x.asIdeal) :
    graphMap i (renameMap (Fin.natAdd b) x) = x := by
  let q := Ideal.Quotient.mkₐ k x.asIdeal
  have hq : q.comp ((MvPolynomial.rename (Fin.natAdd b)).comp
      (MvPolynomial.rename (graphIdx i))) = q := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [AlgHom.comp_apply, MvPolynomial.rename_X, graphIdx, Fin.append_left]
      apply sub_eq_zero.mp
      rw [← map_sub]
      change Ideal.Quotient.mk x.asIdeal _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have he := x.asIdeal.neg_mem (hx j)
      rw [graphEq, (MvPolynomial.map R.subtype).map_sub, MvPolynomial.map_X, MvPolynomial.map_X,
        neg_sub] at he
      exact he
    · simp [graphIdx]
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro p
  change MvPolynomial.rename (Fin.natAdd b) (MvPolynomial.rename (graphIdx i) p) ∈ x.asIdeal ↔
    p ∈ x.asIdeal
  have he : q (MvPolynomial.rename (Fin.natAdd b) (MvPolynomial.rename (graphIdx i) p)) = q p :=
    DFunLike.congr_fun hq p
  have hmem (a : MvPolynomial (Fin (b + n)) k) : q a = 0 ↔ a ∈ x.asIdeal :=
    Ideal.Quotient.eq_zero_iff_mem
  rw [← hmem, ← hmem p, he]

private def coordPush (P : PresModel R d) (i : Fin b → Fin d) : PresModel R b where
  N := d + P.N
  pieces := P.pieces.map fun c =>
    ⟨List.ofFn (graphEq (Fin.castAdd P.N ∘ i)) ++ c.eqs.map (MvPolynomial.rename (Fin.natAdd b)),
      MvPolynomial.rename (Fin.natAdd b) c.neq⟩
  phase := MvPolynomial.rename (Fin.natAdd b) P.phase

omit [CharZero k] in
private theorem coordPush_carrier (P : PresModel R d) (i : Fin b → Fin d) :
    (P.coordPush i).carrier = graphMap (Fin.castAdd P.N ∘ i) '' P.carrier := by
  let j := Fin.castAdd P.N ∘ i
  ext z
  constructor
  · rintro ⟨c, hc, he, hn⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    have hgraph (c : Fin b) : MvPolynomial.map R.subtype (graphEq j c) ∈ z.asIdeal :=
      he _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨c, rfl⟩))
    let x := renameMap (k := k) (Fin.natAdd b) z
    have hx : graphMap j x = z := graphMap_range_of_eqs j z hgraph
    refine ⟨x, ⟨a, ha, fun f hf => ?_, fun h => hn ?_⟩, hx⟩
    · exact (graphMap_preimage_mem j x f).mp (hx ▸ he _
        (List.mem_append_right _ (List.mem_map_of_mem hf)))
    · exact hx ▸ (graphMap_preimage_mem j x a.neq).mpr h
  · rintro ⟨x, ⟨a, ha, he, hn⟩, rfl⟩
    refine ⟨_, List.mem_map_of_mem ha, fun f hf => ?_, hn ∘ (graphMap_preimage_mem j x _).mp⟩
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hf
      exact graphMap_eq_mem j x c
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact (graphMap_preimage_mem j x g).mpr (he _ hg)

omit [CharZero k] in
private theorem renameMap_comp' {m n p : ℕ} (a : Fin m → Fin n) (c : Fin n → Fin p) :
    renameMap (k := k) c ≫ renameMap a = renameMap (c ∘ a) := by
  rw [renameMap, renameMap, renameMap, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro f
  exact MvPolynomial.rename_rename a c f

private theorem coordPush_cls (P : PresModel R d) (i : Fin b → Fin d) :
    (P.coordPush i).cls = K0.push (LaurentSetting.ConsSet.homOfRename i) P.cls := by
  classical
  let A := P.toConsPres
  let Q := (P.coordPush i).toConsPres
  let j := Fin.castAdd P.N ∘ i
  let ρ := LaurentSetting.ConsSet.homOfRename (k := k) i
  let I := A.set.partition.index
  let g (t : I) := A.set.pieceAdm true t
  let f (t : I) := (g t).1.map
  let B (t : I) : Adm A.set true :=
    ⟨{ (g t).1 with phase := (f t).appTop.hom (polyPhase A.phase) }, Or.inl rfl⟩
  have fimm (t : I) : IsImmersion (f t) := reducedLocallyClosedInclusion_isImmersion _ _
  have fpart (x : Aff k (d + P.N)) : x ∈ A.Z ↔ ∃! t : I, x ∈ Set.range (f t) := by
    refine (A.set.partition.partition x).trans ?_
    simp only [f, g, ConsSet.pieceAdm, ConsSet.pieceVar, reducedLocallyClosedInclusion_range]
    rfl
  have hA : A.cls = ∑ t : I, K0.cls ((B t).push A.proj) := by
    exact A.cls_eq_sum (fun t => (B t).push A.proj) f
      (fun _ => rfl) (fun _ => rfl) (fun t => (g t).1.mem) fpart
  have graphClosed : IsClosedImmersion (graphMap (k := k) j) := graphMap_closed j
  let H (t : I) := f t ≫ graphMap j
  have himm (t : I) : IsImmersion (H t) := by
    dsimp only [H]
    infer_instance
  have hproj : graphMap (k := k) j ≫ Q.proj.hom = A.proj.hom ≫ ρ.hom := by
    change renameMap (graphIdx j) ≫ renameMap (Fin.castAdd (d + P.N)) =
      renameMap (Fin.castAdd P.N) ≫ renameMap i
    rw [renameMap_comp', renameMap_comp']
    congr 1
    funext c
    exact Fin.append_left _ _ _
  have hphase : (graphMap (k := k) j).appTop.hom (polyPhase Q.phase) = polyPhase A.phase := by
    change (renameMap (graphIdx j)).appTop.hom
      (polyGlobal (MvPolynomial.map R.subtype (MvPolynomial.rename (Fin.natAdd b) P.phase))) =
      polyGlobal (MvPolynomial.map R.subtype P.phase)
    rw [renameMap_appTop_polyGlobal, MvPolynomial.map_rename, MvPolynomial.rename_rename,
      graphIdx_natural, MvPolynomial.rename_id_apply]
  have hQ : Q.cls = ∑ t : I, K0.cls (((B t).push A.proj).push ρ) := by
    apply Q.cls_eq_sum _ H
    · intro t
      change (f t ≫ graphMap j) ≫ Q.proj.hom = (f t ≫ A.proj.hom) ≫ ρ.hom
      simp only [Category.assoc, hproj]
    · intro t
      change (f t ≫ graphMap j).appTop.hom (polyPhase Q.phase) =
        (f t).appTop.hom (polyPhase A.phase)
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      exact congrArg (f t).appTop.hom hphase
    · intro t x
      change graphMap j (f t x) ∈ (P.coordPush i).carrier
      rw [coordPush_carrier]
      exact ⟨f t x, (g t).1.mem x, rfl⟩
    · intro x
      change x ∈ (P.coordPush i).carrier ↔ ∃! t : I, x ∈ Set.range (H t)
      rw [coordPush_carrier]
      have hinj := graphClosed.isClosedEmbedding.injective
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨t, ⟨z, hz⟩, hu⟩ := (fpart y).mp hy
        exact ⟨t, ⟨z, congrArg (graphMap j) hz⟩, fun u ⟨w, hw⟩ => hu u ⟨w, hinj hw⟩⟩
      · rintro ⟨t, ⟨z, rfl⟩, _⟩
        exact ⟨f t z, (g t).1.mem z, rfl⟩
  change Q.cls = K0.push ρ A.cls
  rw [hQ, hA, map_sum]
  simp only [K0.push_cls]

variable {F : Type} [Field F] [Fintype F]

omit [CharZero k] [Fintype F] in
private theorem coordPush_points (P : PresModel R d) (i : Fin b → Fin d)
    (φ : R →+* F) (y : Fin b → F) (z : Fin (d + P.N) → F) :
    Fin.append y z ∈ (P.coordPush i).points φ ↔
      (∀ c, z (Fin.castAdd P.N (i c)) = y c) ∧ z ∈ P.points φ := by
  have hh : Fin.append y z ∘ Fin.natAdd b = z := funext (Fin.append_right _ _)
  simp only [points, Set.mem_ofPred_eq, coordPush, List.mem_map]
  simp only [exists_exists_and_eq_and, List.forall_mem_append, List.forall_mem_ofFn_iff,
    List.forall_mem_map, graphEq, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_rename,
    Fin.append_left, Fin.append_right, Function.comp_apply, sub_eq_zero, hh]
  constructor
  · rintro ⟨p, hp, ⟨he, hz⟩, hn⟩
    exact ⟨fun c => (he c).symm, p, hp, hz, hn⟩
  · rintro ⟨he, p, hp, hz, hn⟩
    exact ⟨p, hp, ⟨fun c => (he c).symm, hz⟩, hn⟩

open Classical in
omit [CharZero k] in
private theorem T_coordPush (P : PresModel R d) (i : Fin b → Fin d)
    (φ : R →+* F) (ψ : AddChar F ℂ) (y : Fin b → F) :
    (P.coordPush i).T φ ψ y = ∑ z : {z : Fin d → F // ∀ c, z (i c) = y c}, P.T φ ψ z.1 := by
  classical
  let h (z : Fin d → F) := ∀ c, z (i c) = y c
  change (∑ z : Fin (d + P.N) → F, if Fin.append y z ∈ (P.coordPush i).points φ then
    ψ (MvPolynomial.eval₂ φ (Fin.append y z) (P.coordPush i).phase) else 0) =
      ∑ z : {z : Fin d → F // h z}, P.T φ ψ z.1
  calc
    _ = ∑ p : (Fin d → F) × (Fin P.N → F), if h p.1 then
          (if Fin.append p.1 p.2 ∈ P.points φ then
            ψ (MvPolynomial.eval₂ φ (Fin.append p.1 p.2) P.phase) else 0) else 0 := by
      apply Fintype.sum_equiv (Fin.appendEquiv d P.N).symm
      intro z
      simp only [Fin.appendEquiv_symm_apply, Fin.append_castAdd_natAdd]
      rw [coordPush_points]
      simp only [coordPush, MvPolynomial.eval₂_rename]
      rw [show Fin.append y z ∘ Fin.natAdd b = z from funext (Fin.append_right _ _)]
      change (if h (fun c => z (Fin.castAdd P.N c)) ∧ z ∈ P.points φ then _ else 0) =
        if h (fun c => z (Fin.castAdd P.N c)) then _ else 0
      split <;> simp_all
    _ = _ := by
      have hu : (Finset.univ : Finset {z : Fin d → F // h z}) = Finset.univ.subtype h := by
        ext z
        simp
      rw [Fintype.sum_prod_type, hu, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : h z <;> simp [hz, T]

end PresModel

namespace ExpModel

/-- A model for push-forward along a coordinate projection, given by adjoining the graph
equations to each piece and using the target coordinates as the new base. -/
def coordPush (X : ExpModel R d) (i : Fin b → Fin d) : ExpModel R b :=
  ⟨X.terms.map fun t => (t.1, t.2.1, t.2.2.coordPush i)⟩

/-- The graph presentation represents the push-forward of the original exponential class. -/
theorem cls_coordPush (X : ExpModel R d) (i : Fin b → Fin d) :
    (X.coordPush i).cls = KR.push (LaurentSetting.ConsSet.homOfRename i) X.cls := by
  let ρ := LaurentSetting.ConsSet.homOfRename (k := k) i
  simp only [coordPush, cls, map_list_sum, List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun t _ => ?_
  change (t.1 : KExp (ConsSet.univ k b)) * KL _ true t.2.1 * Kι _ true (t.2.2.coordPush i).cls =
    KR.push ρ ((t.1 : KExp (ConsSet.univ k d)) * KL _ true t.2.1 * Kι _ true t.2.2.cls)
  rw [PresModel.coordPush_cls]
  have he := map_zsmul (KR.push (e := true) ρ) t.1
    (Kι _ true t.2.2.cls * KL _ true t.2.1)
  rw [KR.push_mul_L] at he
  rw [mul_assoc, mul_assoc]
  simpa only [zsmul_eq_mul, mul_comm (Kι _ true t.2.2.cls) (KL _ true t.2.1),
    mul_comm (Kι _ true (K0.push ρ t.2.2.cls)) (KL _ true t.2.1)] using he.symm

open Classical in
omit [CharZero k] in
/-- The finite-field realization of a coordinate push-forward is the sum on the coordinate
fibre. -/
theorem T_coordPush {F : Type} [Field F] [Fintype F] (X : ExpModel R d) (i : Fin b → Fin d)
    (φ : R →+* F) (ψ : AddChar F ℂ) (y : Fin b → F) :
    (X.coordPush i).T φ ψ y = ∑ z : {z : Fin d → F // ∀ c, z (i c) = y c}, X.T φ ψ z.1 := by
  classical
  cases X with
  | mk ts =>
    induction ts with
    | nil => simp [coordPush, T]
    | cons t ts ih =>
      simp only [coordPush, T, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih ⊢
      rw [ih, PresModel.T_coordPush, Finset.mul_sum]

end ExpModel

end SpecializingHK.PaperIII.Section4
