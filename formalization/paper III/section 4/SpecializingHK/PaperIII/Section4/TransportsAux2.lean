import SpecializingHK.PaperIII.Section4.TransportsAux1

/-!
# Auxiliary definitions and lemmas for §4.5 (Part 2): transport of objects, `KRC`, and `FnOmega`

Using the automorphism actions of `TransportsAux1`, this file constructs:
* `transportObj`, `transportMorphism`, `isomorphic_transport`: transport of `VFObject`s and
  morphisms of `μ_Γ VF^⋄[n]` along `τ : M ≃[LRV] M`;
* `transportKD`, `transportKRCEquiv`: the induced ring isomorphisms on `K^⋄` and `KRC`, with
  `transportKRCEquiv_cls`, `transportKRCEquiv_congr`, and compatibility with `baseChangeKRC`
  and `Agr`;
* `transportFnRaw`, `transportFnEquiv`: transport of functions `Bounded.Fn` and `FnOmega`
  along `τ`, preserving values, integrals, invariance, normalized convolution, `𝟙_𝔐`, `e_c`,
  and `fnVOIdeal`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section4.TransportsAux

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "MVG" => ModelValueGroup M

/-! ### Helper lemmas for sets under `τ` -/

omit [M ⊨ Axioms.ACVF] in
/-- If `τ '' S = T`, then the inverse automorphism carries `T` back to `S`. -/
theorem image_symm_eq (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) :
    τ.symm '' T = S := by
  rw [← hST, Set.image_image]
  have hid : (fun x => τ.symm (τ x)) = id := funext fun x => τ.symm_apply_apply x
  rw [hid, Set.image_id]

omit [M ⊨ Axioms.ACVF] in
/-- The image under `τ` of the coordinates of an `RV`-tuple `t` is the set of coordinates of
its transported tuple `fun j => autRV' τ (t j)`. -/
theorem image_rvValues_range (τ : M ≃[LRV] M) {r : ℕ} (t : Fin r → RVInfinity M) :
    τ '' Set.range (rvValues t) = Set.range (rvValues (fun j => autRV' τ (t j))) := by
  ext x
  simp only [Set.mem_image, Set.mem_range, rvValues]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(t j).val, ⟨j, rfl⟩, rfl⟩

/-- Transport preserves `S`-named `Γ`-tuples. -/
theorem namedGammaTuple_transport (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T)
    {k : ℕ} {α : Fin k → Gamma M} (hα : NamedGammaTuple S α) :
    NamedGammaTuple T (fun i => autGamma' τ (α i)) := by
  intro i
  have h := definable_image_comp τ hST (hα i)
  convert h using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hw
    have hw' : τ.symm (w 0) ∈ Values.gammaPullback {α i} := by
      have := (mem_gammaPullback_singleton_iff τ (α i) (τ.symm (w 0))).mp
        (by rwa [τ.apply_symm_apply])
      exact this
    exact ⟨τ.symm ∘ w, hw', by funext j; exact τ.apply_symm_apply (w j)⟩
  · rintro ⟨v, hv, rfl⟩
    exact (mem_gammaPullback_singleton_iff τ (α i) (v 0)).mpr hv

/-- Transport preserves `S`-named radii over an `RV`-parameter tuple `t`. -/
theorem namedRadii_transport (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T)
    {n r : ℕ} {t : Fin r → RVInfinity M} {α : Fin n → Gamma M}
    (hα : NamedRadii S t α) :
    NamedRadii T (fun j => autRV' τ (t j)) (fun i => autGamma' τ (α i)) := by
  have hU : τ '' (S ∪ Set.range (rvValues t)) = T ∪ Set.range (rvValues (fun j => autRV' τ (t j))) := by
    rw [Set.image_union, hST, image_rvValues_range]
  exact namedGammaTuple_transport τ hU hα

/-- Two `VF`-tuples are `α`-congruent if and only if their transports under `τ` are
`(autGamma' τ ∘ α)`-congruent. -/
theorem congruent_transport_iff (τ : M ≃[LRV] M) {n : ℕ} (α : Fin n → Gamma M)
    (x y : Fin n → VF M) :
    Congruent (fun i => autGamma' τ (α i)) (fun i => autVF' τ (x i)) (fun i => autVF' τ (y i)) ↔
      Congruent α x y := by
  refine forall_congr' fun i => ?_
  change autGammaTop' τ (α i).val < Values.vfValueHom (autVF' τ (x i) - autVF' τ (y i)) ↔
    (α i).val < Values.vfValueHom (x i - y i)
  rw [← autVF'_sub, ← autGammaTop'_vfValue, autGammaTop'_lt_iff]

omit [M ⊨ Axioms.ACVF] in
/-- The `VF`-fibre of a transported mixed set over `autRV' τ ∘ t` is the transported `VF`-fibre
over `t`. -/
theorem vfFibre_transport (τ : M ≃[LRV] M) {n r : ℕ} (A : Set (Mixed M n r))
    (t : Fin r → RVInfinity M) :
    DiamondIntegral.Section2.vfFibre (autMixed' τ rfl '' A) (fun j => autRV' τ (t j)) =
      (fun x : Fin n → VF M => fun i => autVF' τ (x i)) '' DiamondIntegral.Section2.vfFibre A t := by
  ext y
  simp only [DiamondIntegral.Section2.vfFibre, Set.mem_image]
  constructor
  · rintro ⟨⟨x, u⟩, hxu, hpair⟩
    have hx : (fun i => autVF' τ (x i)) = y := congrArg Prod.fst hpair
    have hu : (fun j => autRV' τ (u j)) = (fun j => autRV' τ (t j)) := congrArg Prod.snd hpair
    have hut : u = t := funext fun j => Subtype.ext (τ.injective (congrArg Subtype.val (congrFun hu j)))
    subst hut
    exact ⟨x, hxu, hx⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, t), hx, rfl⟩

/-! ### Transport of `ProperInvariant` and `VFObject` -/

/-- Transport along `τ` preserves the `ProperInvariant` condition on mixed sets. -/
theorem properInvariant_transport (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T)
    {n r : ℕ} {A : Set (Mixed M n r)} (hA : ProperInvariant S A) :
    ProperInvariant T (autMixed' τ rfl '' A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((rawMixedSpaceAut τ n r).transportDefSet hST ⟨A, hA.definable⟩).definable
  · obtain ⟨γ, hγ⟩ := hA.vfBounded
    refine ⟨autGamma' τ γ, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ i
    change autGammaTop' τ γ.val ≤ Values.vfValueHom (autVF' τ (p.1 i))
    rw [← autGammaTop'_vfValue, autGammaTop'_le_iff]
    exact hγ p hp i
  · obtain ⟨δ, hδ⟩ := hA.rvBounded
    refine ⟨autGamma' τ δ, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ j
    have hj := hδ p hp j
    constructor
    · change ((autGamma' τ δ)⁻¹).val ≤ Values.vrv (autRV' τ (p.2 j))
      rw [← autGamma'_inv, autGamma'_val, ← autGammaTop'_vrv, autGammaTop'_le_iff]
      exact hj.1
    · change Values.vrv (autRV' τ (p.2 j)) ≤ (autGamma' τ δ).val
      rw [autGamma'_val, ← autGammaTop'_vrv, autGammaTop'_le_iff]
      exact hj.2
  · intro t'
    let t : Fin r → RVInfinity M := fun j => autRV' τ.symm (t' j)
    have ht' : (fun j => autRV' τ (t j)) = t' := funext fun j => autRV'_symm_apply τ (t' j)
    obtain ⟨α, hαn, hαinv⟩ := hA.radii t
    refine ⟨fun i => autGamma' τ (α i), ?_, ?_⟩
    · rw [← ht']
      exact namedRadii_transport τ hST hαn
    · rw [← ht', vfFibre_transport]
      intro x' y' hxy'
      let x : Fin n → VF M := fun i => autVF' τ.symm (x' i)
      let y : Fin n → VF M := fun i => autVF' τ.symm (y' i)
      have hx' : (fun i => autVF' τ (x i)) = x' := funext fun i => autVF'_symm_apply τ (x' i)
      have hy' : (fun i => autVF' τ (y i)) = y' := funext fun i => autVF'_symm_apply τ (y' i)
      rw [← hx', ← hy'] at hxy' ⊢
      have hxy : Congruent α x y := (congruent_transport_iff τ α x y).mp hxy'
      have hinj : Function.Injective (fun z : Fin n → VF M => fun i => autVF' τ (z i)) :=
        fun z₁ z₂ h => funext fun i => autVF'_injective τ (congrFun h i)
      rw [hinj.mem_set_image, hinj.mem_set_image]
      exact hαinv x y hxy

/-- Transport of a `VFObject` along `τ : M ≃[LRV] M`. -/
def transportObj (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (A : VFObject (M := M) S n) : VFObject (M := M) T n where
  labels := A.labels
  carrier := (rawMixedSpaceAut τ n A.labels).transportDefSet hST A.carrier
  form := ((rawMixedSpaceAut τ n A.labels).transportMap (rawGammaPresentationAut τ) hST A.form).toUniv
  proper := properInvariant_transport τ hST A.proper
  formCovariant t' := by
    let t : Fin A.labels → RVInfinity M := fun j => autRV' τ.symm (t' j)
    have ht' : (fun j => autRV' τ (t j)) = t' := funext fun j => autRV'_symm_apply τ (t' j)
    obtain ⟨α, hαn, hαcov⟩ := A.formCovariant t
    refine ⟨fun i => autGamma' τ (α i), ?_, ?_⟩
    · rw [← ht']
      exact namedRadii_transport τ hST hαn
    · intro x' y' hx' hy' hxy'
      let x : Fin n → VF M := fun i => autVF' τ.symm (x' i)
      let y : Fin n → VF M := fun i => autVF' τ.symm (y' i)
      have hx_eq : (fun i => autVF' τ (x i)) = x' := funext fun i => autVF'_symm_apply τ (x' i)
      have hy_eq : (fun i => autVF' τ (y i)) = y' := funext fun i => autVF'_symm_apply τ (y' i)
      have hxy : Congruent α x y := by
        rw [← hx_eq, ← hy_eq] at hxy'
        exact (congruent_transport_iff τ α x y).mp hxy'
      have hxA : (x, t) ∈ A.carrier.carrier := by
        obtain ⟨p, hp, hpx⟩ := hx'
        have hp_eq : p = (x, t) := by
          apply (autMixed'_bijective τ (rfl : A.labels = A.labels)).1
          exact hpx.trans (Prod.ext hx_eq.symm ht'.symm)
        rwa [← hp_eq]
      have hyA : (y, t) ∈ A.carrier.carrier := by
        obtain ⟨p, hp, hpy⟩ := hy'
        have hp_eq : p = (y, t) := by
          apply (autMixed'_bijective τ (rfl : A.labels = A.labels)).1
          exact hpy.trans (Prod.ext hy_eq.symm ht'.symm)
        rwa [← hp_eq]
      have h1 : gammaMapValue
          (((rawMixedSpaceAut τ n A.labels).transportMap (rawGammaPresentationAut τ) hST A.form).toUniv)
          ⟨(x', t'), hx'⟩ = autGamma' τ (gammaMapValue A.form ⟨(x, t), hxA⟩) := by
        change autGamma' τ (A.form ⟨autMixed' τ.symm rfl (x', t'), _⟩).val = _
        congr 2
      have h2 : gammaMapValue
          (((rawMixedSpaceAut τ n A.labels).transportMap (rawGammaPresentationAut τ) hST A.form).toUniv)
          ⟨(y', t'), hy'⟩ = autGamma' τ (gammaMapValue A.form ⟨(y, t), hyA⟩) := by
        change autGamma' τ (A.form ⟨autMixed' τ.symm rfl (y', t'), _⟩).val = _
        congr 2
      rw [h1, h2, hαcov x y hxA hyA hxy]
  finiteRV x' := by
    let x : Fin n → VF M := fun i => autVF' τ.symm (x' i)
    have hx_eq : (fun i => autVF' τ (x i)) = x' := funext fun i => autVF'_symm_apply τ (x' i)
    apply ((A.finiteRV x).image (fun t : Fin A.labels → RVInfinity M => fun j => autRV' τ (t j))).subset
    intro t' ht'
    obtain ⟨⟨a, u⟩, hau, heq⟩ := ht'
    have hax : a = x := funext fun i => autVF'_injective τ
      ((congrFun (congrArg Prod.fst heq) i).trans (congrFun hx_eq i).symm)
    subst hax
    exact ⟨u, hau, congrArg Prod.snd heq⟩

/-- Transporting a `VFObject` does not change its number of `RV` labels. -/
@[simp] theorem transportObj_labels (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (A : VFObject (M := M) S n) : (transportObj τ hST A).labels = A.labels := rfl

/-- The carrier of `transportObj τ hST A` is the image of `A`'s carrier under `autMixed' τ`. -/
@[simp] theorem transportObj_carrier (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (A : VFObject (M := M) S n) :
    (transportObj τ hST A).carrier.carrier = autMixed' τ rfl '' A.carrier.carrier := rfl

/-- The volume form of `transportObj τ hST A` at `autMixed' τ p` is `autGamma' τ` applied to
the volume form of `A` at `p`. -/
theorem transportObj_form_value (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (A : VFObject (M := M) S n) (p : Mixed M n A.labels) (hp : p ∈ A.carrier.carrier)
    (hq : autMixed' τ rfl p ∈ (transportObj τ hST A).carrier.carrier) :
    gammaMapValue (transportObj τ hST A).form ⟨autMixed' τ rfl p, hq⟩ =
      autGamma' τ (gammaMapValue A.form ⟨p, hp⟩) := by
  change autGamma' τ (A.form ⟨autMixed' τ.symm rfl (autMixed' τ rfl p), _⟩).val =
    autGamma' τ (A.form ⟨p, hp⟩).val
  exact congrArg (autGamma' τ) (congrArg Subtype.val
    (congrArg A.form (Subtype.ext (autMixed'_apply_symm τ rfl p))))

/-- Uniqueness of transported objects: any object satisfying the transport condition equals
`transportObj τ hST A`. -/
theorem eq_transportObj_of_isTransport (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (A : VFObject (M := M) S n) (B : VFObject (M := M) T n)
    (h : A.labels = B.labels)
    (hcar : B.carrier.carrier = autMixed' τ h '' A.carrier.carrier)
    (hform : ∀ (p : Mixed M n A.labels) (hp : p ∈ A.carrier.carrier)
      (hq : autMixed' τ h p ∈ B.carrier.carrier),
      gammaMapValue B.form ⟨autMixed' τ h p, hq⟩ = autGamma' τ (gammaMapValue A.form ⟨p, hp⟩)) :
    B = transportObj τ hST A := by
  refine Bounded.obj_ext h.symm ?_ ?_
  · intro q
    let p : Mixed M n A.labels := autMixed' τ.symm h.symm q
    have hqp : autMixed' τ h p = q := autMixed'_symm_apply τ h q
    have hqcast : (q.1, q.2 ∘ Fin.cast h.symm.symm) = autMixed' τ rfl p := by
      refine Prod.ext ?_ ?_
      · funext i; exact (congrFun (congrArg Prod.fst hqp) i).symm
      · funext j
        have := congrFun (congrArg Prod.snd hqp) (Fin.cast h j)
        simpa [autMixed'] using this.symm
    rw [hcar, hqcast, transportObj_carrier, ← hqp]
    rw [(autMixed'_bijective τ h).1.mem_set_image,
      (autMixed'_bijective τ rfl).1.mem_set_image]
  · intro q hqB hqT
    let p : Mixed M n A.labels := autMixed' τ.symm h.symm q
    have hqp : autMixed' τ h p = q := autMixed'_symm_apply τ h q
    have hpA : p ∈ A.carrier.carrier := by
      rw [hcar, ← hqp, (autMixed'_bijective τ h).1.mem_set_image] at hqB
      exact hqB
    have hqcast : (q.1, q.2 ∘ Fin.cast h.symm.symm) = autMixed' τ rfl p := by
      refine Prod.ext ?_ ?_
      · funext i; exact (congrFun (congrArg Prod.fst hqp) i).symm
      · funext j
        have := congrFun (congrArg Prod.snd hqp) (Fin.cast h j)
        simpa [autMixed'] using this.symm
    have hB_eq : gammaMapValue B.form ⟨q, hqB⟩ = autGamma' τ (gammaMapValue A.form ⟨p, hpA⟩) := by
      have hsub : (⟨q, hqB⟩ : B.carrier) = ⟨autMixed' τ h p, hqp.symm ▸ hqB⟩ := Subtype.ext hqp.symm
      rw [hsub]
      exact hform p hpA _
    have hT_eq : gammaMapValue (transportObj τ hST A).form ⟨(q.1, q.2 ∘ Fin.cast h.symm.symm), hqT⟩ =
        autGamma' τ (gammaMapValue A.form ⟨p, hpA⟩) := by
      have hsub : (⟨(q.1, q.2 ∘ Fin.cast h.symm.symm), hqT⟩ : (transportObj τ hST A).carrier) =
          ⟨autMixed' τ rfl p, hqcast ▸ hqT⟩ := Subtype.ext hqcast
      rw [hsub]
      exact transportObj_form_value τ hST A p hpA _
    exact hB_eq.trans hT_eq.symm

/-- Transport along `τ.symm` is a left inverse to transport along `τ` on `VFObject`s. -/
theorem transportObj_symm (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (A : VFObject (M := M) S n) :
    transportObj τ.symm (image_symm_eq τ hST) (transportObj τ hST A) = A := by
  refine Bounded.obj_ext rfl ?_ ?_
  · intro p
    simp only [transportObj_carrier, Set.image_image]
    have hid : (fun x : Mixed M n A.labels => autMixed' τ.symm rfl (autMixed' τ rfl x)) = id :=
      funext fun x => autMixed'_apply_symm τ rfl x
    rw [hid, Set.image_id]
    rfl
  · intro p hp₁ hp₂
    have hq : autMixed' τ rfl p ∈ (transportObj τ hST A).carrier.carrier :=
      Set.mem_image_of_mem _ hp₂
    have hp_eq : autMixed' τ.symm rfl (autMixed' τ rfl p) = p := autMixed'_apply_symm τ rfl p
    have hsub : (⟨p, hp₁⟩ : (transportObj τ.symm (image_symm_eq τ hST) (transportObj τ hST A)).carrier) =
        ⟨autMixed' τ.symm rfl (autMixed' τ rfl p), hp_eq.symm ▸ hp₁⟩ := Subtype.ext hp_eq.symm
    rw [hsub, transportObj_form_value τ.symm _ (transportObj τ hST A) _ hq,
      transportObj_form_value τ hST A p hp₂ hq, autGamma'_apply_symm]
    rfl

/-- If `τ` and `τ'` agree pointwise on `S`, they produce the exact same transported object. -/
theorem transportObj_eq_of_eqOn (τ τ' : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T)
    (hST' : τ' '' S = T) (h : ∀ s ∈ S, τ s = τ' s) {n : ℕ} (A : VFObject (M := M) S n) :
    transportObj τ hST A = transportObj τ' hST' A := by
  let σ : M ≃[LRV] M := τ'.symm.comp τ
  have hfix : ∀ s ∈ S, σ s = s := fun s hs => by
    show τ'.symm (τ s) = s
    rw [h s hs, τ'.symm_apply_apply]
  have hcomp_mixed : ∀ p : Mixed M n A.labels,
      autMixed' τ rfl p = autMixed' τ' rfl (autMixed' σ rfl p) := fun p => by
    refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun j => Subtype.ext ?_)
    · exact (τ'.apply_symm_apply (τ (p.1 i).val)).symm
    · exact (τ'.apply_symm_apply (τ (p.2 j).val)).symm
  have hcomp_gamma : ∀ γ : Gamma M, autGamma' τ γ = autGamma' τ' (autGamma' σ γ) := fun γ => by
    obtain ⟨t, ht⟩ := Quotient.exists_rep γ.val
    apply Subtype.ext
    change autGammaTop' τ γ.val = autGammaTop' τ' (autGammaTop' σ γ.val)
    rw [← ht]
    exact congrArg Values.vrv (Subtype.ext (τ'.apply_symm_apply (τ t.val)).symm)
  refine (eq_transportObj_of_isTransport τ' hST' A (transportObj τ hST A) rfl ?_ ?_)
  · ext q
    simp only [transportObj_carrier, Set.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨autMixed' σ rfl p, ?_, (hcomp_mixed p).symm⟩
      exact ((rawMixedSpaceAut σ n A.labels).fixed_mem_iff hfix A.carrier p).mpr hp
    · rintro ⟨p, hp, rfl⟩
      refine ⟨autMixed' σ.symm rfl p, ?_, ?_⟩
      · have hfix' : ∀ s ∈ S, σ.symm s = s := fun s hs => by
          have := hfix s hs
          exact (σ.toEquiv.symm_apply_eq.mpr this.symm)
        exact ((rawMixedSpaceAut σ.symm n A.labels).fixed_mem_iff hfix' A.carrier p).mpr hp
      · rw [hcomp_mixed, autMixed'_symm_apply]
  · intro p hp hq
    let p' : Mixed M n A.labels := autMixed' σ.symm rfl p
    have hfix' : ∀ s ∈ S, σ.symm s = s := fun s hs =>
      σ.toEquiv.symm_apply_eq.mpr (hfix s hs).symm
    have hp' : p' ∈ A.carrier.carrier :=
      ((rawMixedSpaceAut σ.symm n A.labels).fixed_mem_iff hfix' A.carrier p).mpr hp
    have hτp' : autMixed' τ rfl p' = autMixed' τ' rfl p := by
      rw [hcomp_mixed p', autMixed'_symm_apply]
    have hsub : (⟨autMixed' τ' rfl p, hq⟩ : (transportObj τ hST A).carrier) =
        ⟨autMixed' τ rfl p', hτp'.symm ▸ hq⟩ := Subtype.ext hτp'.symm
    rw [hsub, transportObj_form_value τ hST A p' hp']
    have hform_fix := (rawMixedSpaceAut σ n A.labels).fixed_map (rawGammaPresentationAut σ) hfix
      A.form ⟨p', hp'⟩
    have hp'_back : (⟨autMixed' σ rfl p', ((rawMixedSpaceAut σ n A.labels).fixed_mem_iff hfix A.carrier p').mpr hp'⟩ :
        A.carrier) = ⟨p, hp⟩ := Subtype.ext (autMixed'_symm_apply σ rfl p)
    rw [hcomp_gamma]
    change autGamma' τ' (autGamma' σ (A.form ⟨p', hp'⟩).val) = autGamma' τ' (A.form ⟨p, hp⟩).val
    congr 1
    exact hform_fix.trans (congrArg Subtype.val (congrArg A.form hp'_back))

/-! ### Compatibility of `transportObj` with object operations -/

/-- Transport carries the point object over `S` to the point object over `T`. -/
theorem transportObj_point (hc : CanonicalStructure.IsCanonical (M := M))
    (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) :
    transportObj τ hST (Bounded.pointObject hc S) = Bounded.pointObject hc T := by
  refine Bounded.obj_ext rfl ?_ ?_
  · intro p
    simp [transportObj_carrier, Bounded.pointObject, DefSet.univ,
      (autMixed'_bijective τ rfl).2.range_eq]
  · intro p hp₁ hp₂
    have hq : autMixed' τ rfl (autMixed' τ.symm rfl p) = p := autMixed'_symm_apply τ rfl p
    have hsub : (⟨p, hp₁⟩ : (transportObj τ hST (Bounded.pointObject hc S)).carrier) =
        ⟨autMixed' τ rfl (autMixed' τ.symm rfl p), hq.symm ▸ hp₁⟩ := Subtype.ext hq.symm
    rw [hsub, transportObj_form_value τ hST (Bounded.pointObject hc S) _ (Set.mem_univ _)]
    change autGamma' τ 1 = 1
    exact autGamma'_one τ

/-- Transport carries the empty object over `S` to the empty object over `T`. -/
theorem transportObj_empty (hc : CanonicalStructure.IsCanonical (M := M))
    (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) (n : ℕ) :
    transportObj τ hST (emptyObject (S := S) hc n) = emptyObject (S := T) hc n := by
  refine Bounded.obj_ext rfl ?_ ?_
  · intro p; simp [transportObj_carrier, emptyObject, DefSet.empty]
  · intro p hp _; simp [emptyObject, DefSet.empty] at hp

/-- Transport commutes with the product of `VFObject`s. -/
theorem transportObj_product (hc : CanonicalStructure.IsCanonical (M := M))
    (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n m : ℕ}
    (A : VFObject (M := M) S n) (B : VFObject (M := M) S m) :
    transportObj τ hST (VFObject.product hc A B) =
      VFObject.product hc (transportObj τ hST A) (transportObj τ hST B) := by
  refine Bounded.obj_ext rfl ?_ ?_
  · intro q
    let p : Mixed M (n + m) (A.labels + B.labels) := autMixed' τ.symm rfl q
    have hqp : autMixed' τ rfl p = q := autMixed'_symm_apply τ rfl q
    change q ∈ autMixed' τ rfl '' (mixedProductDomain A.carrier B.carrier).carrier ↔
      q ∈ (mixedProductDomain (transportObj τ hST A).carrier (transportObj τ hST B).carrier).carrier
    rw [← hqp, (autMixed'_bijective τ rfl).1.mem_set_image,
      mem_mixedProductDomain, mem_mixedProductDomain]
    have hL : ((autMixed' τ rfl p).1 ∘ Fin.castAdd m, (autMixed' τ rfl p).2 ∘ Fin.castAdd B.labels) =
        autMixed' τ rfl (p.1 ∘ Fin.castAdd m, p.2 ∘ Fin.castAdd B.labels) := rfl
    have hR : ((autMixed' τ rfl p).1 ∘ Fin.natAdd n, (autMixed' τ rfl p).2 ∘ Fin.natAdd A.labels) =
        autMixed' τ rfl (p.1 ∘ Fin.natAdd n, p.2 ∘ Fin.natAdd A.labels) := rfl
    simp only [transportObj_labels]
    rw [hL, hR, transportObj_carrier, transportObj_carrier,
      (autMixed'_bijective τ rfl).1.mem_set_image,
      (autMixed'_bijective τ rfl).1.mem_set_image]
  · intro q hq₁ hq₂
    let p : Mixed M (n + m) (A.labels + B.labels) := autMixed' τ.symm rfl q
    have hqp : autMixed' τ rfl p = q := autMixed'_symm_apply τ rfl q
    have hpAB : p ∈ (mixedProductDomain A.carrier B.carrier).carrier := by
      rw [transportObj_carrier, ← hqp,
        (autMixed'_bijective τ rfl).1.mem_set_image] at hq₁
      exact hq₁
    have hpA := ((mem_mixedProductDomain A.carrier B.carrier p).mp hpAB).1
    have hpB := ((mem_mixedProductDomain A.carrier B.carrier p).mp hpAB).2
    have hsub1 : (⟨q, hq₁⟩ : (transportObj τ hST (VFObject.product hc A B)).carrier) =
        ⟨autMixed' τ rfl p, hqp.symm ▸ hq₁⟩ := Subtype.ext hqp.symm
    have hsub2 : (⟨(q.1, q.2 ∘ Fin.cast rfl), hq₂⟩ :
        (VFObject.product hc (transportObj τ hST A) (transportObj τ hST B)).carrier) =
        ⟨autMixed' τ rfl p, hqp.symm ▸ hq₂⟩ := Subtype.ext hqp.symm
    have hpf1 : gammaMapValue (VFObject.product hc A B).form ⟨p, hpAB⟩ =
        gammaMapValue A.form ⟨(p.1 ∘ Fin.castAdd m, p.2 ∘ Fin.castAdd B.labels), hpA⟩ *
        gammaMapValue B.form ⟨(p.1 ∘ Fin.natAdd n, p.2 ∘ Fin.natAdd A.labels), hpB⟩ :=
      productForm_value hc A B p.1 p.2 hpAB
    have hpf2 : gammaMapValue (VFObject.product hc (transportObj τ hST A) (transportObj τ hST B)).form
          ⟨autMixed' τ rfl p, hqp.symm ▸ hq₂⟩ =
        gammaMapValue (transportObj τ hST A).form
          ⟨((autMixed' τ rfl p).1 ∘ Fin.castAdd m, (autMixed' τ rfl p).2 ∘ Fin.castAdd B.labels),
            Set.mem_image_of_mem _ hpA⟩ *
        gammaMapValue (transportObj τ hST B).form
          ⟨((autMixed' τ rfl p).1 ∘ Fin.natAdd n, (autMixed' τ rfl p).2 ∘ Fin.natAdd A.labels),
            Set.mem_image_of_mem _ hpB⟩ :=
      productForm_value hc (transportObj τ hST A) (transportObj τ hST B)
        (autMixed' τ rfl p).1 (autMixed' τ rfl p).2 (hqp.symm ▸ hq₂)
    rw [hsub1, hsub2, transportObj_form_value τ hST (VFObject.product hc A B) p hpAB,
      hpf1, hpf2, autGamma'_mul]
    have hL := transportObj_form_value τ hST A (p.1 ∘ Fin.castAdd m, p.2 ∘ Fin.castAdd B.labels) hpA
      (Set.mem_image_of_mem _ hpA)
    have hR := transportObj_form_value τ hST B (p.1 ∘ Fin.natAdd n, p.2 ∘ Fin.natAdd A.labels) hpB
      (Set.mem_image_of_mem _ hpB)
    exact congrArg₂ (· * ·) hL.symm hR.symm

/-- Transport commutes with restricting a `VFObject` to a definable subset. -/
theorem transportObj_restrict (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (U : VFObject (M := M) S n) (X : DefSet (rawMixedSpace (M := M) n U.labels) S)
    (hX : X.carrier ⊆ U.carrier.carrier) (hP : ProperInvariant S X.carrier) :
    transportObj τ hST (restrictObject U X hX hP) =
      restrictObject (transportObj τ hST U) ((rawMixedSpaceAut τ n U.labels).transportDefSet hST X)
        (Set.image_mono hX) (properInvariant_transport τ hST hP) := by
  refine Bounded.obj_ext rfl (fun _ => Iff.rfl) ?_
  intro q hq₁ hq₂
  let p : Mixed M n U.labels := autMixed' τ.symm rfl q
  have hqp : autMixed' τ rfl p = q := autMixed'_symm_apply τ rfl q
  have hpX : p ∈ X.carrier := by
    rw [transportObj_carrier, ← hqp, (autMixed'_bijective τ rfl).1.mem_set_image] at hq₁
    exact hq₁
  have hsub1 : (⟨q, hq₁⟩ : (transportObj τ hST (restrictObject U X hX hP)).carrier) =
      ⟨autMixed' τ rfl p, hqp.symm ▸ hq₁⟩ := Subtype.ext hqp.symm
  have hsub2 : (⟨(q.1, q.2 ∘ Fin.cast rfl), hq₂⟩ :
      (restrictObject (transportObj τ hST U) _ _ _).carrier) =
      ⟨autMixed' τ rfl p, hqp.symm ▸ hq₂⟩ := Subtype.ext hqp.symm
  rw [hsub1, hsub2, transportObj_form_value τ hST (restrictObject U X hX hP) p hpX]
  change autGamma' τ (gammaMapValue U.form ⟨p, hX hpX⟩) =
    gammaMapValue (transportObj τ hST U).form ⟨autMixed' τ rfl p, Set.mem_image_of_mem _ (hX hpX)⟩
  exact (transportObj_form_value τ hST U p (hX hpX) _).symm

/-- Transport commutes with taking the complement of a definable subset inside a `VFObject`. -/
theorem transportObj_compl (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (U : VFObject (M := M) S n) (X : DefSet (rawMixedSpace (M := M) n U.labels) S)
    (hP : ProperInvariant S X.carrier) :
    transportObj τ hST (complObject U X hP) =
      complObject (transportObj τ hST U) ((rawMixedSpaceAut τ n U.labels).transportDefSet hST X)
        (properInvariant_transport τ hST hP) := by
  refine Bounded.obj_ext rfl ?_ ?_
  · intro q
    change q ∈ autMixed' τ rfl '' (U.carrier.carrier \ X.carrier) ↔
      q ∈ (autMixed' τ rfl '' U.carrier.carrier) \ (autMixed' τ rfl '' X.carrier)
    rw [Set.image_sdiff (autMixed'_bijective τ rfl).1]
  · intro q hq₁ hq₂
    let p : Mixed M n U.labels := autMixed' τ.symm rfl q
    have hqp : autMixed' τ rfl p = q := autMixed'_symm_apply τ rfl q
    have hpD : p ∈ U.carrier.carrier \ X.carrier := by
      rw [transportObj_carrier, ← hqp, (autMixed'_bijective τ rfl).1.mem_set_image] at hq₁
      exact hq₁
    have hsub1 : (⟨q, hq₁⟩ : (transportObj τ hST (complObject U X hP)).carrier) =
        ⟨autMixed' τ rfl p, hqp.symm ▸ hq₁⟩ := Subtype.ext hqp.symm
    have hsub2 : (⟨(q.1, q.2 ∘ Fin.cast rfl), hq₂⟩ :
        (complObject (transportObj τ hST U) _ _).carrier) =
        ⟨autMixed' τ rfl p, hqp.symm ▸ hq₂⟩ := Subtype.ext hqp.symm
    rw [hsub1, hsub2, transportObj_form_value τ hST (complObject U X hP) p hpD]
    change autGamma' τ (gammaMapValue U.form ⟨p, hpD.1⟩) =
      gammaMapValue (transportObj τ hST U).form ⟨autMixed' τ rfl p, Set.mem_image_of_mem _ hpD.1⟩
    exact (transportObj_form_value τ hST U p hpD.1 _).symm

/-- Transport carries the unit open disc object over `S` to that over `T`. -/
theorem transportObj_openDisc_one (hc : CanonicalStructure.IsCanonical (M := M))
    (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) :
    transportObj τ hST (Bounded.openDiscObject hc (Bounded.gammaNamed_one hc S)) =
      Bounded.openDiscObject hc (Bounded.gammaNamed_one hc T) := by
  let D := Bounded.openDiscObject hc (Bounded.gammaNamed_one hc S)
  refine Bounded.obj_ext rfl ?_ ?_
  · intro q
    let p : Mixed M 1 0 := autMixed' τ.symm rfl q
    have hqp : autMixed' τ rfl p = q := autMixed'_symm_apply τ rfl q
    rw [transportObj_carrier, ← hqp, (autMixed'_bijective τ rfl).1.mem_set_image]
    change (1 : Gamma M).val < Values.vfValueHom (p.1 0) ↔
      (1 : Gamma M).val < Values.vfValueHom (autVF' τ (p.1 0))
    have h1 : autGammaTop' τ (1 : Gamma M).val = (1 : Gamma M).val := congrArg Subtype.val (autGamma'_one τ)
    conv_rhs => rw [← autGammaTop'_vfValue, ← h1]
    exact (autGammaTop'_lt_iff τ _ _).symm
  · intro q hq₁ hq₂
    let p : Mixed M 1 0 := autMixed' τ.symm rfl q
    have hqp : autMixed' τ rfl p = q := autMixed'_symm_apply τ rfl q
    have hp : p ∈ D.carrier.carrier := by
      rw [transportObj_carrier, ← hqp, (autMixed'_bijective τ rfl).1.mem_set_image] at hq₁
      exact hq₁
    have hsub : (⟨q, hq₁⟩ : (transportObj τ hST D).carrier) = ⟨autMixed' τ rfl p, hqp.symm ▸ hq₁⟩ :=
      Subtype.ext hqp.symm
    change gammaMapValue (transportObj τ hST D).form ⟨q, hq₁⟩ = _
    rw [hsub, transportObj_form_value τ hST D p hp]
    change autGamma' τ 1 = 1
    exact autGamma'_one τ

/-- Transport carries the unit closed disc object over `S` to that over `T`. -/
theorem transportObj_closedDisc_one (hc : CanonicalStructure.IsCanonical (M := M))
    (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) :
    transportObj τ hST (Bounded.closedDiscObject hc (Bounded.gammaNamed_one hc S)) =
      Bounded.closedDiscObject hc (Bounded.gammaNamed_one hc T) := by
  let D := Bounded.closedDiscObject hc (Bounded.gammaNamed_one hc S)
  refine Bounded.obj_ext rfl ?_ ?_
  · intro q
    let p : Mixed M 1 0 := autMixed' τ.symm rfl q
    have hqp : autMixed' τ rfl p = q := autMixed'_symm_apply τ rfl q
    rw [transportObj_carrier, ← hqp, (autMixed'_bijective τ rfl).1.mem_set_image]
    change (1 : Gamma M).val ≤ Values.vfValueHom (p.1 0) ↔
      (1 : Gamma M).val ≤ Values.vfValueHom (autVF' τ (p.1 0))
    have h1 : autGammaTop' τ (1 : Gamma M).val = (1 : Gamma M).val := congrArg Subtype.val (autGamma'_one τ)
    conv_rhs => rw [← autGammaTop'_vfValue, ← h1]
    exact (autGammaTop'_le_iff τ _ _).symm
  · intro q hq₁ hq₂
    let p : Mixed M 1 0 := autMixed' τ.symm rfl q
    have hqp : autMixed' τ rfl p = q := autMixed'_symm_apply τ rfl q
    have hp : p ∈ D.carrier.carrier := by
      rw [transportObj_carrier, ← hqp, (autMixed'_bijective τ rfl).1.mem_set_image] at hq₁
      exact hq₁
    have hsub : (⟨q, hq₁⟩ : (transportObj τ hST D).carrier) = ⟨autMixed' τ rfl p, hqp.symm ▸ hq₁⟩ :=
      Subtype.ext hqp.symm
    change gammaMapValue (transportObj τ hST D).form ⟨q, hq₁⟩ = _
    rw [hsub, transportObj_form_value τ hST D p hp]
    change autGamma' τ 1 = 1
    exact autGamma'_one τ

/-- Transport commutes with base-change extension of `VFObject`s along parameter inclusions. -/
theorem transportObj_extObj (τ : M ≃[LRV] M) {S₁ S₂ T₁ T₂ : Set M}
    (h₁ : τ '' S₁ = T₁) (h₂ : τ '' S₂ = T₂) (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) {n : ℕ}
    (A : VFObject (M := M) S₁ n) :
    transportObj τ h₂ (Bounded.extObj hS A) = Bounded.extObj hT (transportObj τ h₁ A) := by
  refine Bounded.obj_ext rfl (fun _ => Iff.rfl) ?_
  intro q hq₁ hq₂
  let p : Mixed M n A.labels := autMixed' τ.symm rfl q
  have hqp : autMixed' τ rfl p = q := autMixed'_symm_apply τ rfl q
  have hp : p ∈ A.carrier.carrier := by
    rw [transportObj_carrier, Bounded.extObj_carrier, ← hqp,
      (autMixed'_bijective τ rfl).1.mem_set_image] at hq₁
    exact hq₁
  have hsub1 : (⟨q, hq₁⟩ : (transportObj τ h₂ (Bounded.extObj hS A)).carrier) =
      ⟨autMixed' τ rfl p, hqp.symm ▸ hq₁⟩ := Subtype.ext hqp.symm
  have hsub2 : (⟨(q.1, q.2 ∘ Fin.cast rfl), hq₂⟩ : (Bounded.extObj hT (transportObj τ h₁ A)).carrier) =
      ⟨autMixed' τ rfl p, hqp.symm ▸ hq₂⟩ := Subtype.ext hqp.symm
  rw [hsub1, hsub2, transportObj_form_value τ h₂ (Bounded.extObj hS A) p hp]
  exact (transportObj_form_value τ h₁ A p hp _).symm

/-- Transport commutes with taking `VF`-fibres of a `VFObject`. -/
theorem transportObj_fibreObject (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T)
    {n k : ℕ} (X : VFObject (M := M) S (n + k)) (a : Fin n → VF M) :
    transportObj τ (image_adjoinPt' τ hST a) (Bounded.fibreObject X a) =
      Bounded.fibreObject (transportObj τ hST X) (fun i => autVF' τ (a i)) := by
  have happend : ∀ y : Fin k → VF M,
      Fin.append (fun i => autVF' τ (a i)) (fun i => autVF' τ (y i)) =
        fun i => autVF' τ (Fin.append a y i) := fun y => by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  refine Bounded.obj_ext rfl ?_ ?_
  · intro q
    let p : Mixed M k X.labels := autMixed' τ.symm rfl q
    have hqp : autMixed' τ rfl p = q := autMixed'_symm_apply τ rfl q
    rw [transportObj_carrier, ← hqp, (autMixed'_bijective τ rfl).1.mem_set_image]
    change (Fin.append a p.1, p.2) ∈ X.carrier.carrier ↔
      (Fin.append (fun i => autVF' τ (a i)) (fun i => autVF' τ (p.1 i)),
        fun j => autRV' τ (p.2 j)) ∈ autMixed' τ rfl '' X.carrier.carrier
    rw [happend p.1]
    exact (autMixed'_bijective τ rfl).1.mem_set_image.symm
  · intro q hq₁ hq₂
    let p : Mixed M k X.labels := autMixed' τ.symm rfl q
    have hqp : autMixed' τ rfl p = q := autMixed'_symm_apply τ rfl q
    have hp : (Fin.append a p.1, p.2) ∈ X.carrier.carrier := by
      rw [transportObj_carrier, ← hqp, (autMixed'_bijective τ rfl).1.mem_set_image] at hq₁
      exact hq₁
    have hsub1 : (⟨q, hq₁⟩ : (transportObj τ (image_adjoinPt' τ hST a) (Bounded.fibreObject X a)).carrier) =
        ⟨autMixed' τ rfl p, hqp.symm ▸ hq₁⟩ := Subtype.ext hqp.symm
    rw [hsub1, transportObj_form_value τ (image_adjoinPt' τ hST a) (Bounded.fibreObject X a) p hp]
    have hq_lift : (Fin.append (fun i => autVF' τ (a i)) (q.1), q.2 ∘ Fin.cast rfl) =
        autMixed' τ rfl (Fin.append a p.1, p.2) := by
      refine Prod.ext ?_ ?_
      · rw [← congrArg Prod.fst hqp]
        exact happend p.1
      · funext j; exact (congrFun (congrArg Prod.snd hqp) j).symm
    change autGamma' τ (gammaMapValue X.form ⟨(Fin.append a p.1, p.2), hp⟩) =
      gammaMapValue (transportObj τ hST X).form
        ⟨(Fin.append (fun i => autVF' τ (a i)) q.1, q.2 ∘ Fin.cast rfl), hq₂⟩
    have hsub2 : (⟨(Fin.append (fun i => autVF' τ (a i)) q.1, q.2 ∘ Fin.cast rfl), hq₂⟩ :
        (transportObj τ hST X).carrier) =
        ⟨autMixed' τ rfl (Fin.append a p.1, p.2), hq_lift ▸ hq₂⟩ := Subtype.ext hq_lift
    rw [hsub2, transportObj_form_value τ hST X (Fin.append a p.1, p.2) hp]

/-- Transport commutes with permuting `VF` coordinates of a `VFObject`. -/
theorem transportObj_permObj (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T)
    {n k : ℕ} (σ : Fin k ≃ Fin n) (X : VFObject (M := M) S k) :
    transportObj τ hST (Bounded.permObj σ X) = Bounded.permObj σ (transportObj τ hST X) := by
  refine Bounded.obj_ext rfl ?_ ?_
  · intro q
    let p : Mixed M n X.labels := autMixed' τ.symm rfl q
    have hqp : autMixed' τ rfl p = q := autMixed'_symm_apply τ rfl q
    rw [transportObj_carrier, ← hqp, (autMixed'_bijective τ rfl).1.mem_set_image]
    change (p.1 ∘ σ, p.2) ∈ X.carrier.carrier ↔
      ((autMixed' τ rfl p).1 ∘ σ, (autMixed' τ rfl p).2) ∈ autMixed' τ rfl '' X.carrier.carrier
    exact (autMixed'_bijective τ rfl).1.mem_set_image.symm
  · intro q hq₁ hq₂
    let p : Mixed M n X.labels := autMixed' τ.symm rfl q
    have hqp : autMixed' τ rfl p = q := autMixed'_symm_apply τ rfl q
    have hp : (p.1 ∘ σ, p.2) ∈ X.carrier.carrier := by
      rw [transportObj_carrier, ← hqp, (autMixed'_bijective τ rfl).1.mem_set_image] at hq₁
      exact hq₁
    have hsub1 : (⟨q, hq₁⟩ : (transportObj τ hST (Bounded.permObj σ X)).carrier) =
        ⟨autMixed' τ rfl p, hqp.symm ▸ hq₁⟩ := Subtype.ext hqp.symm
    rw [hsub1, transportObj_form_value τ hST (Bounded.permObj σ X) p hp]
    have hq_lift : (q.1 ∘ σ, q.2 ∘ Fin.cast rfl) = autMixed' τ rfl (p.1 ∘ σ, p.2) := by
      refine Prod.ext (funext fun i => (congrFun (congrArg Prod.fst hqp) (σ i)).symm)
        (funext fun j => (congrFun (congrArg Prod.snd hqp) j).symm)
    change autGamma' τ (gammaMapValue X.form ⟨(p.1 ∘ σ, p.2), hp⟩) =
      gammaMapValue (transportObj τ hST X).form ⟨(q.1 ∘ σ, q.2 ∘ Fin.cast rfl), hq₂⟩
    have hsub2 : (⟨(q.1 ∘ σ, q.2 ∘ Fin.cast rfl), hq₂⟩ : (transportObj τ hST X).carrier) =
        ⟨autMixed' τ rfl (p.1 ∘ σ, p.2), hq_lift ▸ hq₂⟩ := Subtype.ext hq_lift
    rw [hsub2, transportObj_form_value τ hST X (p.1 ∘ σ, p.2) hp]

/-! ### Transport of `Morphism` and `Isomorphic` -/

section MorphismTransport

variable (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T)

private theorem rawMixedSpaceAut_transportMap_apply {n m r s : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) S} {B : DefSet (rawMixedSpace (M := M) m s) S}
    (f : Map A B) (p : Mixed M n r) (hp : p ∈ A.carrier)
    (hq : autMixed' τ rfl p ∈ ((rawMixedSpaceAut τ n r).transportDefSet hST A).carrier) :
    (((rawMixedSpaceAut τ n r).transportMap (rawMixedSpaceAut τ m s) hST f)
      ⟨autMixed' τ rfl p, hq⟩).val = autMixed' τ rfl (f ⟨p, hp⟩).val :=
  (rawMixedSpaceAut τ n r).transportMap_apply (rawMixedSpaceAut τ m s) hST f ⟨p, hp⟩

private theorem mixedMapRange_transport {n m r s : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) S} {B : DefSet (rawMixedSpace (M := M) m s) S}
    (f : Map A B) :
    mixedMapRange ((rawMixedSpaceAut τ n r).transportMap (rawMixedSpaceAut τ m s) hST f) =
      autMixed' τ rfl '' mixedMapRange f := by
  ext y
  simp only [mixedMapRange, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨p, hp, hpq⟩ := q.property
    have hq_eq : q = ⟨autMixed' τ rfl p, Set.mem_image_of_mem _ hp⟩ := Subtype.ext hpq.symm
    rw [hq_eq, rawMixedSpaceAut_transportMap_apply τ hST f p hp]
    exact ⟨(f ⟨p, hp⟩).val, ⟨⟨p, hp⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    refine ⟨⟨autMixed' τ rfl p.val, Set.mem_image_of_mem _ p.property⟩, ?_⟩
    exact rawMixedSpaceAut_transportMap_apply τ hST f p.val p.property _

private theorem graphFibre_transport_iff {n m r s : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) S} {B : DefSet (rawMixedSpace (M := M) m s) S}
    (f : Map A B) (u : Fin r → RVInfinity M) (v : Fin s → RVInfinity M)
    (a : Fin n → VF M) (b : Fin m → VF M) :
    graphFibre ((rawMixedSpaceAut τ n r).transportMap (rawMixedSpaceAut τ m s) hST f)
      (fun j => autRV' τ (u j)) (fun j => autRV' τ (v j))
      (fun i => autVF' τ (a i)) (fun i => autVF' τ (b i)) ↔ graphFibre f u v a b := by
  constructor
  · rintro ⟨q, hqa, hqb⟩
    have hqA : (a, u) ∈ A.carrier := by
      obtain ⟨p, hp, hpq⟩ := q.property
      have heq : p = (a, u) := (autMixed'_bijective τ rfl).1 (hpq.trans hqa)
      rwa [← heq]
    refine ⟨⟨(a, u), hqA⟩, rfl, ?_⟩
    have hq_eq : q = ⟨autMixed' τ rfl (a, u), Set.mem_image_of_mem _ hqA⟩ := Subtype.ext hqa
    rw [hq_eq, rawMixedSpaceAut_transportMap_apply τ hST f (a, u) hqA] at hqb
    exact (autMixed'_bijective τ rfl).1 hqb
  · rintro ⟨p, hpa, hpb⟩
    refine ⟨⟨autMixed' τ rfl p.val, Set.mem_image_of_mem _ p.property⟩, ?_, ?_⟩
    · exact congrArg (autMixed' τ rfl) hpa
    · rw [rawMixedSpaceAut_transportMap_apply τ hST f p.val p.property]
      exact congrArg (autMixed' τ rfl) hpb

private theorem graphFibreSource_transport {n m r s : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) S} {B : DefSet (rawMixedSpace (M := M) m s) S}
    (f : Map A B) (u : Fin r → RVInfinity M) (v : Fin s → RVInfinity M) :
    graphFibreSource ((rawMixedSpaceAut τ n r).transportMap (rawMixedSpaceAut τ m s) hST f)
      (fun j => autRV' τ (u j)) (fun j => autRV' τ (v j)) =
      (fun a : Fin n → VF M => fun i => autVF' τ (a i)) '' graphFibreSource f u v := by
  ext a'
  let a : Fin n → VF M := fun i => autVF' τ.symm (a' i)
  have ha' : (fun i => autVF' τ (a i)) = a' := funext fun i => autVF'_symm_apply τ (a' i)
  rw [← ha']
  have hinj : Function.Injective (fun x : Fin n → VF M => fun i => autVF' τ (x i)) :=
    fun x₁ x₂ h => funext fun i => autVF'_injective τ (congrFun h i)
  rw [hinj.mem_set_image]
  constructor
  · rintro ⟨b', hb'⟩
    let b : Fin m → VF M := fun i => autVF' τ.symm (b' i)
    have hb_eq : (fun i => autVF' τ (b i)) = b' := funext fun i => autVF'_symm_apply τ (b' i)
    rw [← hb_eq] at hb'
    exact ⟨b, (graphFibre_transport_iff τ hST f u v a b).mp hb'⟩
  · rintro ⟨b, hb⟩
    exact ⟨fun i => autVF' τ (b i), (graphFibre_transport_iff τ hST f u v a b).mpr hb⟩

private theorem graphFibreRange_transport {n m r s : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) S} {B : DefSet (rawMixedSpace (M := M) m s) S}
    (f : Map A B) (u : Fin r → RVInfinity M) (v : Fin s → RVInfinity M) :
    graphFibreRange ((rawMixedSpaceAut τ n r).transportMap (rawMixedSpaceAut τ m s) hST f)
      (fun j => autRV' τ (u j)) (fun j => autRV' τ (v j)) =
      (fun b : Fin m → VF M => fun i => autVF' τ (b i)) '' graphFibreRange f u v := by
  ext b'
  let b : Fin m → VF M := fun i => autVF' τ.symm (b' i)
  have hb' : (fun i => autVF' τ (b i)) = b' := funext fun i => autVF'_symm_apply τ (b' i)
  rw [← hb']
  have hinj : Function.Injective (fun y : Fin m → VF M => fun i => autVF' τ (y i)) :=
    fun y₁ y₂ h => funext fun i => autVF'_injective τ (congrFun h i)
  rw [hinj.mem_set_image]
  constructor
  · rintro ⟨a', ha'⟩
    let a : Fin n → VF M := fun i => autVF' τ.symm (a' i)
    have ha_eq : (fun i => autVF' τ (a i)) = a' := funext fun i => autVF'_symm_apply τ (a' i)
    rw [← ha_eq] at ha'
    exact ⟨a, (graphFibre_transport_iff τ hST f u v a b).mp ha'⟩
  · rintro ⟨a, ha⟩
    exact ⟨fun i => autVF' τ (a i), (graphFibre_transport_iff τ hST f u v a b).mpr ha⟩

private theorem graphFibreMap_transport {n m r s : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) S} {B : DefSet (rawMixedSpace (M := M) m s) S}
    (f : Map A B) (u : Fin r → RVInfinity M) (v : Fin s → RVInfinity M)
    (a : Fin n → VF M) (ha : a ∈ graphFibreSource f u v) :
    graphFibreMap ((rawMixedSpaceAut τ n r).transportMap (rawMixedSpaceAut τ m s) hST f)
      (fun j => autRV' τ (u j)) (fun j => autRV' τ (v j)) (fun i => autVF' τ (a i)) =
      fun i => autVF' τ (graphFibreMap f u v a i) := by
  have ha' : (fun i => autVF' τ (a i)) ∈ graphFibreSource
      ((rawMixedSpaceAut τ n r).transportMap (rawMixedSpaceAut τ m s) hST f)
      (fun j => autRV' τ (u j)) (fun j => autRV' τ (v j)) := by
    rw [graphFibreSource_transport]
    exact Set.mem_image_of_mem _ ha
  have hg1 := graphFibreMap_graph
    ((rawMixedSpaceAut τ n r).transportMap (rawMixedSpaceAut τ m s) hST f)
    (fun j => autRV' τ (u j)) (fun j => autRV' τ (v j)) ha'
  have hg2 := (graphFibre_transport_iff τ hST f u v a (graphFibreMap f u v a)).mpr
    (graphFibreMap_graph f u v ha)
  exact graphFibre_functional _ _ _ hg1 hg2

/-- Transport along `τ` preserves the `ProperCovariant` property of definable maps. -/
theorem properCovariant_transport {n m r s : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) S} {B : DefSet (rawMixedSpace (M := M) m s) S}
    {f : Map A B} (hf : ProperCovariant f) :
    ProperCovariant ((rawMixedSpaceAut τ n r).transportMap (rawMixedSpaceAut τ m s) hST f) := by
  have vfBdd : ∀ {k l : ℕ} {X : Set (Mixed M k l)}, VFBounded X → VFBounded (autMixed' τ rfl '' X) := by
    rintro k l X ⟨γ, hγ⟩
    refine ⟨autGamma' τ γ, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ i
    change autGammaTop' τ γ.val ≤ Values.vfValueHom (autVF' τ (p.1 i))
    rw [← autGammaTop'_vfValue, autGammaTop'_le_iff]
    exact hγ p hp i
  have rvBdd : ∀ {k l : ℕ} {X : Set (Mixed M k l)},
      RVSupportDoublyBounded X → RVSupportDoublyBounded (autMixed' τ rfl '' X) := by
    rintro k l X ⟨δ, hδ⟩
    refine ⟨autGamma' τ δ, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ j
    have hj := hδ p hp j
    constructor
    · change ((autGamma' τ δ)⁻¹).val ≤ Values.vrv (autRV' τ (p.2 j))
      rw [← autGamma'_inv, autGamma'_val, ← autGammaTop'_vrv, autGammaTop'_le_iff]
      exact hj.1
    · change Values.vrv (autRV' τ (p.2 j)) ≤ (autGamma' τ δ).val
      rw [autGamma'_val, ← autGammaTop'_vrv, autGammaTop'_le_iff]
      exact hj.2
  refine ⟨vfBdd hf.sourceVFBounded, ?_, rvBdd hf.sourceRVBounded, ?_, ?_⟩
  · rw [mixedMapRange_transport]; exact vfBdd hf.imageVFBounded
  · rw [mixedMapRange_transport]; exact rvBdd hf.imageRVBounded
  · intro u' v'
    let u : Fin r → RVInfinity M := fun j => autRV' τ.symm (u' j)
    let v : Fin s → RVInfinity M := fun j => autRV' τ.symm (v' j)
    have hu' : (fun j => autRV' τ (u j)) = u' := funext fun j => autRV'_symm_apply τ (u' j)
    have hv' : (fun j => autRV' τ (v j)) = v' := funext fun j => autRV'_symm_apply τ (v' j)
    rw [← hu', ← hv']
    obtain ⟨α, β, hαn, hβn, hαinv, hβinv, hcov⟩ := hf.radii u v
    have hBase : τ '' graphFibreBase S u v =
        graphFibreBase T (fun j => autRV' τ (u j)) (fun j => autRV' τ (v j)) := by
      unfold graphFibreBase
      rw [Set.image_union, Set.image_union, hST, image_rvValues_range, image_rvValues_range]
    refine ⟨fun i => autGamma' τ (α i), fun i => autGamma' τ (β i),
      namedGammaTuple_transport τ hBase hαn, namedGammaTuple_transport τ hBase hβn, ?_, ?_, ?_⟩
    · rw [graphFibreSource_transport]
      intro x' y' hxy'
      let x : Fin n → VF M := fun i => autVF' τ.symm (x' i)
      let y : Fin n → VF M := fun i => autVF' τ.symm (y' i)
      have hx' : (fun i => autVF' τ (x i)) = x' := funext fun i => autVF'_symm_apply τ (x' i)
      have hy' : (fun i => autVF' τ (y i)) = y' := funext fun i => autVF'_symm_apply τ (y' i)
      rw [← hx', ← hy'] at hxy' ⊢
      have hinj : Function.Injective (fun z : Fin n → VF M => fun i => autVF' τ (z i)) :=
        fun z₁ z₂ h => funext fun i => autVF'_injective τ (congrFun h i)
      rw [hinj.mem_set_image, hinj.mem_set_image]
      exact hαinv x y ((congruent_transport_iff τ α x y).mp hxy')
    · rw [graphFibreRange_transport]
      intro x' y' hxy'
      let x : Fin m → VF M := fun i => autVF' τ.symm (x' i)
      let y : Fin m → VF M := fun i => autVF' τ.symm (y' i)
      have hx' : (fun i => autVF' τ (x i)) = x' := funext fun i => autVF'_symm_apply τ (x' i)
      have hy' : (fun i => autVF' τ (y i)) = y' := funext fun i => autVF'_symm_apply τ (y' i)
      rw [← hx', ← hy'] at hxy' ⊢
      have hinj : Function.Injective (fun z : Fin m → VF M => fun i => autVF' τ (z i)) :=
        fun z₁ z₂ h => funext fun i => autVF'_injective τ (congrFun h i)
      rw [hinj.mem_set_image, hinj.mem_set_image]
      exact hβinv x y ((congruent_transport_iff τ β x y).mp hxy')
    · intro x' hx' y' hy' hxy'
      rw [graphFibreSource_transport] at hx' hy'
      obtain ⟨x, hx, rfl⟩ := hx'
      obtain ⟨y, hy, rfl⟩ := hy'
      rw [graphFibreMap_transport τ hST f u v x hx, graphFibreMap_transport τ hST f u v y hy]
      exact (congruent_transport_iff τ β _ _).mpr
        (hcov x hx y hy ((congruent_transport_iff τ α x y).mp hxy'))

/-- Transport along `τ` preserves continuity on graph fibres. -/
theorem continuousOnGraphFibres_transport {n m r s : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) S} {B : DefSet (rawMixedSpace (M := M) m s) S}
    {f : Map A B} (hf : ContinuousOnGraphFibres (G := MVG) f) :
    ContinuousOnGraphFibres (G := MVG)
      ((rawMixedSpaceAut τ n r).transportMap (rawMixedSpaceAut τ m s) hST f) := by
  intro u' v'
  let u : Fin r → RVInfinity M := fun j => autRV' τ.symm (u' j)
  let v : Fin s → RVInfinity M := fun j => autRV' τ.symm (v' j)
  have hu' : (fun j => autRV' τ (u j)) = u' := funext fun j => autRV'_symm_apply τ (u' j)
  have hv' : (fun j => autRV' τ (v j)) = v' := funext fun j => autRV'_symm_apply τ (v' j)
  rw [← hu', ← hv']
  let eIn := autVFTupleHomeomorph τ n
  let eOut := autVFTupleHomeomorph τ m
  have hcomp : ContinuousOn (fun x' => eOut (graphFibreMap f u v (eIn.symm x')))
      (eIn '' graphFibreSource f u v) := by
    have h1 : ContinuousOn (graphFibreMap f u v ∘ eIn.symm) (eIn '' graphFibreSource f u v) :=
      (hf u v).comp eIn.symm.continuous.continuousOn (by
        rintro _ ⟨x, hx, rfl⟩; simpa using hx)
    exact eOut.continuous.continuousOn.comp h1 (Set.mapsTo_univ _ _)
  rw [graphFibreSource_transport]
  refine hcomp.congr ?_
  rintro _ ⟨x, hx, rfl⟩
  have hsymm : eIn.symm (fun i => autVF' τ (x i)) = x := funext fun i => autVF'_apply_symm τ (x i)
  show graphFibreMap _ _ _ (fun i => autVF' τ (x i)) = eOut (graphFibreMap f u v (eIn.symm (fun i => autVF' τ (x i))))
  rw [hsymm]
  exact graphFibreMap_transport τ hST f u v x hx

/-- Transport along `τ` preserves proper covariant homeomorphisms. -/
theorem properCovariantHomeomorphism_transport {n m r s : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) S} {B : DefSet (rawMixedSpace (M := M) m s) S}
    {f : Map A B} (hf : ProperCovariantHomeomorphism (G := MVG) f) :
    ProperCovariantHomeomorphism (G := MVG)
      ((rawMixedSpaceAut τ n r).transportMap (rawMixedSpaceAut τ m s) hST f) where
  bijective := (rawMixedSpaceAut τ n r).transportMap_bijective (rawMixedSpaceAut τ m s) hST hf.bijective
  covariant := properCovariant_transport τ hST hf.covariant
  continuous := continuousOnGraphFibres_transport τ hST hf.continuous
  inverseCovariant := by
    rw [(rawMixedSpaceAut τ n r).transportMap_inverse (rawMixedSpaceAut τ m s) hST f hf.bijective]
    exact properCovariant_transport τ hST hf.inverseCovariant
  inverseContinuous := by
    rw [(rawMixedSpaceAut τ n r).transportMap_inverse (rawMixedSpaceAut τ m s) hST f hf.bijective]
    exact continuousOnGraphFibres_transport τ hST hf.inverseContinuous

/-- Transport along `τ` preserves the property of being `VF`-unary relative to a coordinate. -/
theorem vfUnaryRelativeAt_transport {n r s : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) S} {B : DefSet (rawMixedSpace (M := M) n s) S}
    {f : Map A B} {i : Fin n} (h : VFUnaryRelativeAt f i) :
    VFUnaryRelativeAt ((rawMixedSpaceAut τ n r).transportMap (rawMixedSpaceAut τ n s) hST f) i := by
  intro q k hk
  obtain ⟨p, hp, hpq⟩ := q.property
  have hq_eq : q = ⟨autMixed' τ rfl p, Set.mem_image_of_mem _ hp⟩ := Subtype.ext hpq.symm
  rw [hq_eq]
  have hf_val := rawMixedSpaceAut_transportMap_apply τ hST f p hp (Set.mem_image_of_mem _ hp)
  have hfk := congrFun (congrArg Prod.fst hf_val) k
  rw [hfk]
  change autVF' τ ((f ⟨p, hp⟩).val.1 k) = autVF' τ (p.1 k)
  exact congrArg (autVF' τ) (h ⟨p, hp⟩ k hk)

/-- Conjugate a `VF`-linear map by `autVF τ`. -/
def conjugateLin {n : ℕ} (L : (Fin n → VF M) →ₗ[VF M] (Fin n → VF M)) :
    (Fin n → VF M) →ₗ[VF M] (Fin n → VF M) :=
  Matrix.toLin' ((LinearMap.toMatrix' L).map (autVFRingEquiv τ).toRingHom)

/-- Applying the conjugated linear map `conjugateLin τ L` to `autVF' τ ∘ b` gives `autVF' τ ∘ (L b)`. -/
theorem conjugateLin_apply {n : ℕ} (L : (Fin n → VF M) →ₗ[VF M] (Fin n → VF M))
    (b : Fin n → VF M) :
    conjugateLin τ L (fun i => autVF' τ (b i)) = fun i => autVF' τ (L b i) := by
  funext i
  have hL : L = Matrix.toLin' (LinearMap.toMatrix' L) := (Matrix.toLin'_toMatrix' L).symm
  conv_rhs => rw [hL]
  simp only [conjugateLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, autVFRingEquiv_apply]
  rw [show autVF' τ (∑ j : Fin n, LinearMap.toMatrix' L i j * b j) =
      (autVFRingEquiv τ) (∑ j : Fin n, LinearMap.toMatrix' L i j * b j) from rfl, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact ((autVFRingEquiv τ).map_mul _ _).symm

/-- The determinant of `conjugateLin τ L` is `autVF' τ` applied to the determinant of `L`. -/
theorem conjugateLin_det {n : ℕ} (L : (Fin n → VF M) →ₗ[VF M] (Fin n → VF M)) :
    (LinearMap.toMatrix' (conjugateLin τ L)).det = autVF' τ (LinearMap.toMatrix' L).det := by
  rw [conjugateLin, LinearMap.toMatrix'_toLin']
  exact ((autVFRingEquiv τ).toRingHom.map_det (LinearMap.toMatrix' L)).symm

private theorem vfTupleValue_transport {n : ℕ} (b : Fin n → VF M) :
    SpecialTransformations.Section8.vfTupleValue (fun i => autVF' τ (b i)) =
      autGammaTop' τ (SpecialTransformations.Section8.vfTupleValue b) := by
  by_cases hn : 0 < n
  · apply le_antisymm
    · obtain ⟨i, hi⟩ := SpecialTransformations.Section8.vfTupleValue_eq_component b hn
      rw [hi, autGammaTop'_vfValue]
      exact SpecialTransformations.Section8.vfTupleValue_le_component (fun k => autVF' τ (b k)) i
    · obtain ⟨i, hi⟩ := SpecialTransformations.Section8.vfTupleValue_eq_component (fun k => autVF' τ (b k)) hn
      rw [hi, ← autGammaTop'_vfValue, autGammaTop'_le_iff]
      exact SpecialTransformations.Section8.vfTupleValue_le_component b i
  · simp only [SpecialTransformations.Section8.vfTupleValue, hn, ↓reduceDIte]
    exact (autGammaTop'_infinity τ).symm

/-- Transport carries a mixed `VF`-derivative `L` at `p` to the conjugated derivative `conjugateLin τ L` at `autMixed' τ p`. -/
theorem hasMixedVFDerivativeAt_transport {n r s : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) S} {B : DefSet (rawMixedSpace (M := M) n s) S}
    {f : Map A B} {p : A} {L : (Fin n → VF M) →ₗ[VF M] (Fin n → VF M)}
    (h : HasMixedVFDerivativeAt f p L) :
    HasMixedVFDerivativeAt
      ((rawMixedSpaceAut τ n r).transportMap (rawMixedSpaceAut τ n s) hST f)
      ⟨autMixed' τ rfl p.val, Set.mem_image_of_mem _ p.property⟩
      (conjugateLin τ L) := by
  obtain ⟨F, ⟨ρ, hρ⟩, hF⟩ := h
  let px : Fin n → VF M := p.val.1
  let F' : (Fin n → VF M) → Fin n → VF M :=
    fun x' => fun i => autVF' τ (F (fun j => autVF' τ.symm (x' j)) i)
  refine ⟨F', ⟨autGamma' τ ρ, fun x' hx' => ?_⟩, ?_⟩
  · let x : Fin n → VF M := fun i => autVF' τ.symm (x' i)
    have hx_eq : (fun i => autVF' τ (x i)) = x' := funext fun i => autVF'_symm_apply τ (x' i)
    have hxball : x ∈ vfBall px ρ := by
      intro i
      have hi := hx' i
      change autGammaTop' τ ρ.val < Values.vfValueHom (x' i - autVF' τ (px i)) at hi
      rw [← hx_eq, ← autVF'_sub, ← autGammaTop'_vfValue, autGammaTop'_lt_iff] at hi
      exact hi
    obtain ⟨hxA, hfx⟩ := hρ x hxball
    have hxA' : (x', (autMixed' τ rfl p.val).2) ∈
        ((rawMixedSpaceAut τ n r).transportDefSet hST A).carrier := by
      rw [← hx_eq]
      exact Set.mem_image_of_mem _ hxA
    refine ⟨hxA', ?_⟩
    have hsub : (⟨(x', (autMixed' τ rfl p.val).2), hxA'⟩ :
        (rawMixedSpaceAut τ n r).transportDefSet hST A) =
        ⟨autMixed' τ rfl (x, p.val.2), Set.mem_image_of_mem _ hxA⟩ :=
      Subtype.ext (Prod.ext hx_eq.symm rfl)
    rw [hsub, rawMixedSpaceAut_transportMap_apply τ hST f (x, p.val.2) hxA,
      hfx, rawMixedSpaceAut_transportMap_apply τ hST f p.val p.property]
    rfl
  · intro ε'
    obtain ⟨δ, hδ⟩ := hF (autGamma' τ.symm ε')
    refine ⟨autGamma' τ δ, fun b' hb' hclose' => ?_⟩
    let b : Fin n → VF M := fun i => autVF' τ.symm (b' i)
    have hb_eq : (fun i => autVF' τ (b i)) = b' := funext fun i => autVF'_symm_apply τ (b' i)
    have hb0 : b ≠ 0 := fun h0 => hb' (by
      rw [← hb_eq, h0]; funext i; exact autVF'_zero τ)
    have hclose : δ.val < SpecialTransformations.Section8.vfTupleValue b := by
      rw [← hb_eq, vfTupleValue_transport] at hclose'
      exact (autGammaTop'_lt_iff τ δ.val (SpecialTransformations.Section8.vfTupleValue b)).mp hclose'
    have hres := hδ b hb0 hclose
    have hsum_eq : F' ((autMixed' τ rfl p.val).1 + b') - F' (autMixed' τ rfl p.val).1 - conjugateLin τ L b' =
        fun i => autVF' τ ((F (px + b) - F px - L b) i) := by
      have harg1 : (fun j => autVF' τ.symm (((autMixed' τ rfl p.val).1 + b') j)) = px + b := by
        funext j
        change autVF' τ.symm (autVF' τ (px j) + b' j) = px j + autVF' τ.symm (b' j)
        rw [autVF'_add, autVF'_apply_symm]
      have harg2 : (fun j => autVF' τ.symm ((autMixed' τ rfl p.val).1 j)) = px := by
        funext j; exact autVF'_apply_symm τ (px j)
      have hL : conjugateLin τ L b' = fun i => autVF' τ (L b i) := by
        rw [← hb_eq]; exact conjugateLin_apply τ L b
      funext i
      change F' ((autMixed' τ rfl p.val).1 + b') i - F' (autMixed' τ rfl p.val).1 i -
          conjugateLin τ L b' i = autVF' τ (F (px + b) i - F px i - L b i)
      simp only [F', harg1, harg2, hL, autVF'_sub]
    rw [hsum_eq, vfTupleValue_transport τ (F (px + b) - F px - L b), ← hb_eq,
      vfTupleValue_transport τ b]
    have hε : ε'.val = autGammaTop' τ (autGamma' τ.symm ε').val := (autGammaTop'_symm_apply τ ε'.val).symm
    rw [hε, ← autGammaTop'_mul, autGammaTop'_lt_iff]
    exact hres

/-- Transport along `τ` preserves elementary step morphisms in `μ_Γ VF^⋄[n]`. -/
theorem isStep_transport {n : ℕ} {A B : VFObject (M := M) S n} {f : Map A.carrier B.carrier}
    (h : IsStep MVG A B f) :
    IsStep MVG (transportObj τ hST A) (transportObj τ hST B)
      ((rawMixedSpaceAut τ n A.labels).transportMap (rawMixedSpaceAut τ n B.labels) hST f) where
  homeo := properCovariantHomeomorphism_transport τ hST h.homeo
  unary := h.unary.imp id (fun ⟨i, hi⟩ => ⟨i, vfUnaryRelativeAt_transport τ hST hi⟩)
  measure := by
    obtain ⟨bad, hsub, hsmall, hmeas⟩ := h.measure
    refine ⟨(rawMixedSpaceAut τ n A.labels).transportDefSet hST bad, Set.image_mono hsub, ?_, ?_⟩
    · rcases hsmall with hdim | hemp
      · exact Or.inl ((vfDim_transport_le τ hST bad).trans_lt hdim)
      · exact Or.inr (by simp [hemp])
    · intro q hq
      obtain ⟨p, hp, hpq⟩ := q.property
      have hq_eq : q = ⟨autMixed' τ rfl p, Set.mem_image_of_mem _ hp⟩ := Subtype.ext hpq.symm
      have hp_bad : p ∉ bad.carrier := fun hb => hq (hpq ▸ Set.mem_image_of_mem _ hb)
      obtain ⟨L, hL, hdet⟩ := hmeas ⟨p, hp⟩ hp_bad
      refine ⟨conjugateLin τ L, ?_, ?_⟩
      · rw [hq_eq]
        exact hasMixedVFDerivativeAt_transport τ hST
          (A := A.carrier) (B := B.carrier) (f := f) (p := ⟨p, hp⟩) (L := L) hL
      · rw [conjugateLin_det, hq_eq]
        change Values.vfValueHom (autVF' τ (LinearMap.toMatrix' L).det) = _
        rw [← autGammaTop'_vfValue]
        change autGammaTop' τ (vfValue (LinearMap.toMatrix' L).det) = _
        rw [hdet]
        rw [transportObj_form_value τ hST A p hp]
        have hf_eq : ((rawMixedSpaceAut τ n A.labels).transportMap (rawMixedSpaceAut τ n B.labels) hST f)
            ⟨autMixed' τ rfl p, Set.mem_image_of_mem _ hp⟩ =
            ⟨autMixed' τ rfl (f ⟨p, hp⟩).val, Set.mem_image_of_mem _ (f ⟨p, hp⟩).property⟩ :=
          Subtype.ext (rawMixedSpaceAut_transportMap_apply τ hST f p hp _)
        rw [hf_eq, transportObj_form_value τ hST B (f ⟨p, hp⟩).val (f ⟨p, hp⟩).property]
        change autGammaTop' τ (gammaMapValue A.form ⟨p, hp⟩ / gammaMapValue B.form (f ⟨p, hp⟩)).val =
          (autGamma' τ (gammaMapValue A.form ⟨p, hp⟩) / autGamma' τ (gammaMapValue B.form (f ⟨p, hp⟩))).val
        rw [← autGamma'_div]
        rfl

/-- Transport along `τ` preserves factorizations into elementary steps. -/
theorem objectFactorization_transport {n : ℕ} {A B : VFObject (M := M) S n}
    {f : Map A.carrier B.carrier} (h : ObjectFactorization MVG A B f) :
    ObjectFactorization MVG (transportObj τ hST A) (transportObj τ hST B)
      ((rawMixedSpaceAut τ n A.labels).transportMap (rawMixedSpaceAut τ n B.labels) hST f) := by
  induction h with
  | id A =>
    rw [(rawMixedSpaceAut τ n A.labels).transportMap_id hST A.carrier]
    exact ObjectFactorization.id _
  | step hs => exact ObjectFactorization.step (isStep_transport τ hST hs)
  | comp _ _ ihf ihg =>
    rw [(rawMixedSpaceAut τ n _).transportMap_comp (rawMixedSpaceAut τ n _) (rawMixedSpaceAut τ n _) hST]
    exact ObjectFactorization.comp ihf ihg

/-- Transport of a morphism of `μ_Γ VF^⋄[n]` along `τ`. -/
def transportMorphism {n : ℕ} {A B : VFObject (M := M) S n} (F : Morphism MVG A B) :
    Morphism MVG (transportObj τ hST A) (transportObj τ hST B) where
  map := (rawMixedSpaceAut τ n A.labels).transportMap (rawMixedSpaceAut τ n B.labels) hST F.map
  bijective := (rawMixedSpaceAut τ n A.labels).transportMap_bijective (rawMixedSpaceAut τ n B.labels) hST F.bijective
  chain := objectFactorization_transport τ hST F.chain
  bad := (rawMixedSpaceAut τ n A.labels).transportDefSet hST F.bad
  bad_subset := Set.image_mono F.bad_subset
  bad_small := F.bad_small.imp (fun h => (vfDim_transport_le τ hST F.bad).trans_lt h) (fun h => by simp [h])
  measure q hq := by
    obtain ⟨p, hp, hpq⟩ := q.property
    have hq_eq : q = ⟨autMixed' τ rfl p, Set.mem_image_of_mem _ hp⟩ := Subtype.ext hpq.symm
    have hp_bad : p ∉ F.bad.carrier := fun hb => hq (hpq ▸ Set.mem_image_of_mem _ hb)
    obtain ⟨L, hL, hdet⟩ := F.measure ⟨p, hp⟩ hp_bad
    refine ⟨conjugateLin τ L, ?_, ?_⟩
    · rw [hq_eq]
      exact hasMixedVFDerivativeAt_transport τ hST
        (A := A.carrier) (B := B.carrier) (f := F.map) (p := ⟨p, hp⟩) (L := L) hL
    · rw [conjugateLin_det, hq_eq]
      change Values.vfValueHom (autVF' τ (LinearMap.toMatrix' L).det) = _
      rw [← autGammaTop'_vfValue]
      change autGammaTop' τ (vfValue (LinearMap.toMatrix' L).det) = _
      rw [hdet]
      rw [transportObj_form_value τ hST A p hp]
      have hf_eq : ((rawMixedSpaceAut τ n A.labels).transportMap (rawMixedSpaceAut τ n B.labels) hST F.map)
          ⟨autMixed' τ rfl p, Set.mem_image_of_mem _ hp⟩ =
          ⟨autMixed' τ rfl (F.map ⟨p, hp⟩).val, Set.mem_image_of_mem _ (F.map ⟨p, hp⟩).property⟩ :=
        Subtype.ext (rawMixedSpaceAut_transportMap_apply τ hST F.map p hp _)
      rw [hf_eq, transportObj_form_value τ hST B (F.map ⟨p, hp⟩).val (F.map ⟨p, hp⟩).property]
      change autGammaTop' τ (gammaMapValue A.form ⟨p, hp⟩ / gammaMapValue B.form (F.map ⟨p, hp⟩)).val =
        (autGamma' τ (gammaMapValue A.form ⟨p, hp⟩) / autGamma' τ (gammaMapValue B.form (F.map ⟨p, hp⟩))).val
      rw [← autGamma'_div]
      rfl

/-- Transport along `τ` preserves isomorphism of `VFObject`s in `μ_Γ VF^⋄[n]`. -/
theorem isomorphic_transport {n : ℕ} {A B : VFObject (M := M) S n} (h : Isomorphic MVG A B) :
    Isomorphic MVG (transportObj τ hST A) (transportObj τ hST B) :=
  h.elim fun F => ⟨transportMorphism τ hST F⟩

end MorphismTransport

/-! ### Transport of `K^⋄` and `KRC` -/

section RingTransport

variable (hc : CanonicalStructure.IsCanonical (M := M))

/-- The `RingInvariant` on `K^⋄_S` sending each object to the class of its transport. -/
def transportKDInvariant (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) :
    RingInvariant MVG hc (Bounded.pointObject hc S) (Bounded.KD hc MVG T) where
  value _ A := Bounded.cls hc (transportObj τ hST A)
  unit := by
    show Bounded.cls hc (transportObj τ hST (Bounded.pointObject hc S)) = 1
    rw [transportObj_point hc τ hST]
    exact ringClass_one MVG hc _
  product _ _ A B := by
    show Bounded.cls hc (transportObj τ hST (VFObject.product hc A B)) = _
    rw [transportObj_product hc τ hST]
    exact ringClass_product MVG hc _ _ _
  iso _ A B h := ringClass_iso MVG hc _ (isomorphic_transport τ hST h)
  empty k := by
    show Bounded.cls hc (transportObj τ hST (emptyObject (S := S) hc k)) = 0
    rw [transportObj_empty hc τ hST]
    exact ringClass_empty MVG hc _ k
  scissor k U X hX hP := by
    show Bounded.cls hc (transportObj τ hST (restrictObject U X hX hP)) +
        Bounded.cls hc (transportObj τ hST (complObject U X hP)) = _
    rw [transportObj_restrict τ hST, transportObj_compl τ hST]
    exact ringClass_scissor MVG hc _ _ _ _ _

/-- Transport ring homomorphism `K^⋄_S →+* K^⋄_T`. -/
def transportKD (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) :
    Bounded.KD hc MVG S →+* Bounded.KD hc MVG T :=
  DiamondIntegral.Section7.DiamondRing.lift (transportKDInvariant hc τ hST)

/-- `transportKD` sends the class of a `VFObject` to the class of its transport. -/
theorem transportKD_cls (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (A : VFObject (M := M) S n) :
    transportKD hc τ hST (Bounded.cls hc A) = Bounded.cls hc (transportObj τ hST A) :=
  lift_ringClass _ A

/-- `transportKD` preserves the class `o0` of the open unit disc. -/
theorem transportKD_o0 (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) :
    transportKD hc τ hST (Bounded.o0 hc MVG S) = Bounded.o0 hc MVG T := by
  rw [Bounded.o0, Bounded.oD, transportKD_cls, transportObj_openDisc_one]; rfl

/-- `transportKD` preserves the class `c0` of the closed unit disc. -/
theorem transportKD_c0 (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) :
    transportKD hc τ hST (Bounded.c0 hc MVG S) = Bounded.c0 hc MVG T := by
  rw [Bounded.c0, Bounded.cD, transportKD_cls, transportObj_closedDisc_one]; rfl

/-- `transportKD` preserves the normalizing element `uD = c0 * o0`. -/
theorem transportKD_uD (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) :
    transportKD hc τ hST (Bounded.uD hc MVG S) = Bounded.uD hc MVG T := by
  rw [Bounded.uD, map_mul, transportKD_c0, transportKD_o0]; rfl

/-- `transportKD` along `τ.symm` is a left inverse to `transportKD` along `τ`. -/
theorem transportKD_symm (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) (x : Bounded.KD hc MVG S) :
    transportKD hc τ.symm (image_symm_eq τ hST) (transportKD hc τ hST x) = x := by
  have h : (transportKD hc τ.symm (image_symm_eq τ hST)).comp (transportKD hc τ hST) = RingHom.id _ := by
    apply hom_ext
    intro k A
    show transportKD hc τ.symm _ (transportKD hc τ hST (Bounded.cls hc A)) = Bounded.cls hc A
    rw [transportKD_cls, transportKD_cls, transportObj_symm]
  exact RingHom.congr_fun h x

/-- Transport ring homomorphism `KRC_S →+* KRC_T`. -/
def transportKRCHom (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) :
    SpecializingHK.PaperIII.Section3.KRC hc S →+* SpecializingHK.PaperIII.Section3.KRC hc T :=
  Bounded.Dehom.lift _ ((Bounded.toKRC hc MVG T).comp (transportKD hc τ hST)) (by
    rw [RingHom.comp_apply, transportKD_uD]; exact Bounded.dehom_u _)

/-- `transportKRCHom` commutes with the localization map `Bounded.toKRC`. -/
theorem transportKRCHom_toKRC (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T)
    (x : Bounded.KD hc MVG S) :
    transportKRCHom hc τ hST (Bounded.toKRC hc MVG S x) =
      Bounded.toKRC hc MVG T (transportKD hc τ hST x) := rfl

/-- `transportKRCHom` along `τ.symm` is a left inverse to `transportKRCHom` along `τ`. -/
theorem transportKRCHom_symm (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T)
    (x : SpecializingHK.PaperIII.Section3.KRC hc S) :
    transportKRCHom hc τ.symm (image_symm_eq τ hST) (transportKRCHom hc τ hST x) = x := by
  obtain ⟨y, hy⟩ := Bounded.dehom_surjective _ x
  have hy' : Bounded.toKRC hc MVG S y = x := hy
  rw [← hy', transportKRCHom_toKRC, transportKRCHom_toKRC, transportKD_symm]

/-- Transport ring isomorphism `KRC_S ≃+* KRC_T`. -/
def transportKRCEquiv (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) :
    SpecializingHK.PaperIII.Section3.KRC hc S ≃+* SpecializingHK.PaperIII.Section3.KRC hc T where
  toFun := transportKRCHom hc τ hST
  invFun := transportKRCHom hc τ.symm (image_symm_eq τ hST)
  left_inv := transportKRCHom_symm hc τ hST
  right_inv := transportKRCHom_symm hc τ.symm (image_symm_eq τ hST)
  map_mul' := map_mul (transportKRCHom hc τ hST)
  map_add' := map_add (transportKRCHom hc τ hST)

/-- `transportKRCEquiv` commutes with the localization map `Bounded.toKRC`. -/
theorem transportKRCEquiv_toKRC (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T)
    (x : Bounded.KD hc MVG S) :
    transportKRCEquiv hc τ hST (Bounded.toKRC hc MVG S x) =
      Bounded.toKRC hc MVG T (transportKD hc τ hST x) := rfl

/-- `transportKRCEquiv` sends the `KRC`-class of a `VFObject` to that of its transport. -/
theorem transportKRCEquiv_cls_obj (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (A : VFObject (M := M) S n) :
    transportKRCEquiv hc τ hST (Bounded.toKRC hc MVG S (Bounded.cls hc A)) =
      Bounded.toKRC hc MVG T (Bounded.cls hc (transportObj τ hST A)) := by
  rw [transportKRCEquiv_toKRC, transportKD_cls]

/-- Two automorphisms agreeing pointwise on `S` induce the same isomorphism `KRC_S ≃+* KRC_T`. -/
theorem transportKRCEquiv_congr (τ τ' : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T)
    (hST' : τ' '' S = T) (h : ∀ s ∈ S, τ s = τ' s) :
    transportKRCEquiv hc τ hST = transportKRCEquiv hc τ' hST' := by
  have hKD : transportKD hc τ hST = transportKD hc τ' hST' := by
    apply hom_ext
    intro k A
    show transportKD hc τ hST (Bounded.cls hc A) = transportKD hc τ' hST' (Bounded.cls hc A)
    rw [transportKD_cls, transportKD_cls, transportObj_eq_of_eqOn τ τ' hST hST' h A]
  apply RingEquiv.ext
  intro x
  obtain ⟨y, hy⟩ := Bounded.dehom_surjective _ x
  have hy' : Bounded.toKRC hc MVG S y = x := hy
  rw [← hy', transportKRCEquiv_toKRC, transportKRCEquiv_toKRC, hKD]

/-- `transportKRCEquiv` commutes with base-change maps `Bounded.baseChangeKRC`. -/
theorem transportKRCEquiv_baseChangeKRC (τ : M ≃[LRV] M) {S₁ S₂ T₁ T₂ : Set M}
    (h₁ : τ '' S₁ = T₁) (h₂ : τ '' S₂ = T₂) (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂)
    (x : SpecializingHK.PaperIII.Section3.KRC hc S₁) :
    transportKRCEquiv hc τ h₂ (Bounded.baseChangeKRC hc MVG hS x) =
      Bounded.baseChangeKRC hc MVG hT (transportKRCEquiv hc τ h₁ x) := by
  have hKD : (transportKD hc τ h₂).comp (Bounded.baseChange hc MVG hS) =
      (Bounded.baseChange hc MVG hT).comp (transportKD hc τ h₁) := by
    apply hom_ext
    intro k A
    show transportKD hc τ h₂ (Bounded.baseChange hc MVG hS (Bounded.cls hc A)) =
      Bounded.baseChange hc MVG hT (transportKD hc τ h₁ (Bounded.cls hc A))
    rw [Bounded.baseChange_cls, transportKD_cls, transportKD_cls, Bounded.baseChange_cls,
      transportObj_extObj τ h₁ h₂ hS hT A]
  obtain ⟨y, hy⟩ := Bounded.dehom_surjective _ x
  have hy' : Bounded.toKRC hc MVG S₁ y = x := hy
  rw [← hy', Bounded.baseChangeKRC_toKRC, transportKRCEquiv_toKRC, transportKRCEquiv_toKRC,
    Bounded.baseChangeKRC_toKRC]
  exact congrArg (Bounded.toKRC hc MVG T₂) (RingHom.congr_fun hKD y)

/-- `transportKRCEquiv` preserves the distinguished element `qD`. -/
theorem transportKRCEquiv_qD (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) :
    transportKRCEquiv hc τ hST (Bounded.qD hc MVG S) = Bounded.qD hc MVG T := by
  rw [Bounded.qD, Bounded.qD, transportKRCEquiv_toKRC, transportKD_c0]

/-- `transportKRCEquiv` preserves and reflects the agreement relation `Agr` across parameter sets. -/
theorem transportKRCEquiv_agr_iff (τ : M ≃[LRV] M) {A B A' B' : Set M}
    (hA : τ '' A = A') (hB : τ '' B = B')
    (x : SpecializingHK.PaperIII.Section3.KRC hc A)
    (y : SpecializingHK.PaperIII.Section3.KRC hc B) :
    Agr hc (transportKRCEquiv hc τ hA x) (transportKRCEquiv hc τ hB y) ↔ Agr hc x y := by
  have hU : τ '' (A ∪ B) = A' ∪ B' := by rw [Set.image_union, hA, hB]
  unfold Agr
  rw [← transportKRCEquiv_baseChangeKRC hc τ hA hU Set.subset_union_left Set.subset_union_left x,
    ← transportKRCEquiv_baseChangeKRC hc τ hB hU Set.subset_union_right Set.subset_union_right y]
  exact (transportKRCEquiv hc τ hU).injective.eq_iff

end RingTransport

/-! ### Transport of representatives, functions, and `FnOmega` -/

section FnTransport

/-- Transport of a homogeneous representative along `τ`. -/
def transportHomRep (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (X : Bounded.HomRep (M := M) S n) : Bounded.HomRep (M := M) T n :=
  ⟨X.1, transportObj τ hST X.2⟩

/-- Transport of a representative along `τ`. -/
def transportRep (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (R : Bounded.Rep (M := M) S n) : Bounded.Rep (M := M) T n :=
  ⟨R.pos.map (transportHomRep τ hST), R.neg.map (transportHomRep τ hST)⟩

/-- Evaluating a transported representative at `autVF' τ ∘ a` equals transporting the value at `a`. -/
theorem transportRep_value (hc : CanonicalStructure.IsCanonical (M := M))
    (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (R : Bounded.Rep (M := M) S n) (a : Fin n → VF M) :
    (transportRep τ hST R).value hc MVG (fun i => autVF' τ (a i)) =
      transportKRCEquiv hc τ (image_adjoinPt' τ hST a) (R.value hc MVG a) := by
  have hterm : ∀ X : Bounded.HomRep (M := M) S n,
      Bounded.valueAt hc MVG (transportHomRep τ hST X).2 (fun i => autVF' τ (a i)) =
        transportKRCEquiv hc τ (image_adjoinPt' τ hST a) (Bounded.valueAt hc MVG X.2 a) := by
    intro X
    show Bounded.toKRC hc MVG _ (Bounded.cls hc (Bounded.fibreObject (transportObj τ hST X.2) _)) =
      transportKRCEquiv hc τ (image_adjoinPt' τ hST a)
        (Bounded.toKRC hc MVG _ (Bounded.cls hc (Bounded.fibreObject X.2 a)))
    rw [transportKRCEquiv_cls_obj, transportObj_fibreObject]
  have hlist : ∀ L : List (Bounded.HomRep (M := M) S n),
      ((L.map (transportHomRep τ hST)).map fun X => Bounded.valueAt hc MVG X.2 (fun i => autVF' τ (a i))).sum =
        transportKRCEquiv hc τ (image_adjoinPt' τ hST a) (L.map fun X => Bounded.valueAt hc MVG X.2 a).sum := by
    intro L
    rw [map_list_sum, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun X _ => hterm X)
  show ((R.pos.map (transportHomRep τ hST)).map _).sum - ((R.neg.map (transportHomRep τ hST)).map _).sum = _
  rw [hlist, hlist, ← map_sub]
  rfl

/-- Transport of a function in `Bounded.Fn` along `τ`. -/
def transportFnRaw (hc : CanonicalStructure.IsCanonical (M := M))
    (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (f : Bounded.Fn hc MVG S n) : Bounded.Fn hc MVG T n :=
  Quotient.map (transportRep τ hST) (fun R₁ R₂ h b => by
    let a : Fin n → VF M := fun i => autVF' τ.symm (b i)
    have hb : (fun i => autVF' τ (a i)) = b := funext fun i => autVF'_symm_apply τ (b i)
    rw [← hb]
    show (transportRep τ hST R₁).value hc MVG _ = (transportRep τ hST R₂).value hc MVG _
    rw [transportRep_value, transportRep_value, h a]) f

/-- Evaluating a transported function in `Bounded.Fn` at `autVF' τ ∘ a` equals transporting its value at `a`. -/
theorem transportFnRaw_value (hc : CanonicalStructure.IsCanonical (M := M))
    (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (f : Bounded.Fn hc MVG S n) (a : Fin n → VF M) :
    Bounded.Fn.value hc MVG (transportFnRaw hc τ hST f) (fun i => autVF' τ (a i)) =
      transportKRCEquiv hc τ (image_adjoinPt' τ hST a) (Bounded.Fn.value hc MVG f a) := by
  induction f using Quotient.inductionOn with | _ R =>
    exact transportRep_value hc τ hST R a

/-- `transportFnRaw` is additive. -/
theorem transportFnRaw_add (hc : CanonicalStructure.IsCanonical (M := M))
    (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (f g : Bounded.Fn hc MVG S n) :
    transportFnRaw hc τ hST (f + g) = transportFnRaw hc τ hST f + transportFnRaw hc τ hST g := by
  refine Bounded.Fn.ext hc MVG fun b => ?_
  let a : Fin n → VF M := fun i => autVF' τ.symm (b i)
  have hb : (fun i => autVF' τ (a i)) = b := funext fun i => autVF'_symm_apply τ (b i)
  rw [← hb, transportFnRaw_value, Bounded.Fn.value_add, Bounded.Fn.value_add,
    transportFnRaw_value, transportFnRaw_value, map_add]

/-- `transportFnRaw` sends the zero function to zero. -/
theorem transportFnRaw_zero (hc : CanonicalStructure.IsCanonical (M := M))
    (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ} :
    transportFnRaw hc τ hST (0 : Bounded.Fn hc MVG S n) = 0 := by
  refine Bounded.Fn.ext hc MVG fun b => ?_
  let a : Fin n → VF M := fun i => autVF' τ.symm (b i)
  have hb : (fun i => autVF' τ (a i)) = b := funext fun i => autVF'_symm_apply τ (b i)
  rw [← hb, transportFnRaw_value, Bounded.Fn.value_zero, Bounded.Fn.value_zero, map_zero]

/-- `transportFnRaw` along `τ.symm` is a left inverse to `transportFnRaw` along `τ`. -/
theorem transportFnRaw_symm (hc : CanonicalStructure.IsCanonical (M := M))
    (τ : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) {n : ℕ}
    (f : Bounded.Fn hc MVG S n) :
    transportFnRaw hc τ.symm (image_symm_eq τ hST) (transportFnRaw hc τ hST f) = f := by
  induction f using Quotient.inductionOn with | _ R =>
    refine congrArg (Quotient.mk _) ?_
    cases R with | mk pos neg =>
      simp only [transportRep, List.map_map]
      have hH : transportHomRep τ.symm (image_symm_eq τ hST) (n := n) ∘
          transportHomRep τ hST (n := n) = id := by
        funext X
        cases X with | mk k A =>
          simp only [Function.comp_apply, id_eq, transportHomRep, transportObj_symm]
      rw [hH, List.map_id, List.map_id]

/-- Two automorphisms agreeing pointwise on `S` induce the same transport map on `Bounded.Fn`. -/
theorem transportFnRaw_congr (hc : CanonicalStructure.IsCanonical (M := M))
    (τ τ' : M ≃[LRV] M) {S T : Set M} (hST : τ '' S = T) (hST' : τ' '' S = T)
    (h : ∀ s ∈ S, τ s = τ' s) {n : ℕ} (f : Bounded.Fn hc MVG S n) :
    transportFnRaw hc τ hST f = transportFnRaw hc τ' hST' f := by
  induction f using Quotient.inductionOn with | _ R =>
    refine congrArg (Quotient.mk _) ?_
    cases R with | mk pos neg =>
      have hH : transportHomRep τ hST (n := n) = transportHomRep τ' hST' := by
        funext X
        cases X with | mk k A =>
          simp only [transportHomRep, transportObj_eq_of_eqOn τ τ' hST hST' h A]
      simp only [transportRep, hH]

/-! ### Compatibility of `transportFnRaw` with `Setting.Fun` operations and `FnOmega` -/

section SettingFn

variable {S S' : FourierSection2.Setting M}

/-- Typed wrapper transporting a function in `S.Fun n` to `S'.Fun n`. -/
def transportSettingFun (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) {n : ℕ}
    (f : S.Fun n) : S'.Fun n :=
  transportFnRaw S.hc τ hS f

/-- Evaluating `transportSettingFun τ hS f` at `autVF' τ ∘ a` equals transporting the value of `f` at `a`. -/
theorem transportSettingFun_value (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) {n : ℕ}
    (f : S.Fun n) (a : Fin n → VF M) :
    Setting.Fun.value S' (transportSettingFun τ hS f) (fun i => autVF' τ (a i)) =
      transportKRCEquiv S.hc τ (image_adjoinPt' τ hS a) (Setting.Fun.value S f a) :=
  transportFnRaw_value S.hc τ hS f a

/-- Variant of `transportSettingFun_value` allowing an explicit equality `(fun i => autVF' τ (a i)) = b`. -/
theorem transportSettingFun_value_eq (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) {n : ℕ}
    (f : S.Fun n) (a b : Fin n → VF M) (hab : (fun i => autVF' τ (a i)) = b)
    (hImg : τ '' Bounded.adjoinPt (S.C.base : Set M) a = Bounded.adjoinPt (S'.C.base : Set M) b) :
    Setting.Fun.value S' (transportSettingFun τ hS f) b =
      transportKRCEquiv S.hc τ hImg (Setting.Fun.value S f a) := by
  subst hab
  exact transportSettingFun_value τ hS f a

/-- `autVF' τ` preserves membership in the maximal ideal `mmSet`. -/
theorem autVF'_mem_mmSet_iff (τ : M ≃[LRV] M) (x : VF M) : autVF' τ x ∈ mmSet ↔ x ∈ mmSet := by
  change (1 : Gamma M).val < Values.vfValueHom (autVF' τ x) ↔ (1 : Gamma M).val < Values.vfValueHom x
  have h1 : autGammaTop' τ (1 : Gamma M).val = (1 : Gamma M).val := congrArg Subtype.val (autGamma'_one τ)
  conv_lhs => rw [← autGammaTop'_vfValue, ← h1]
  exact autGammaTop'_lt_iff τ _ _

/-- `autVF' τ` preserves membership in the valuation ring `ooSet`. -/
theorem autVF'_mem_ooSet_iff (τ : M ≃[LRV] M) (x : VF M) : autVF' τ x ∈ ooSet ↔ x ∈ ooSet := by
  change (1 : Gamma M).val ≤ Values.vfValueHom (autVF' τ x) ↔ (1 : Gamma M).val ≤ Values.vfValueHom x
  have h1 : autGammaTop' τ (1 : Gamma M).val = (1 : Gamma M).val := congrArg Subtype.val (autGamma'_one τ)
  conv_lhs => rw [← autGammaTop'_vfValue, ← h1]
  exact autGammaTop'_le_iff τ _ _

/-- `transportSettingFun` is semilinear with respect to scalar multiplication by `KR`. -/
theorem transportSettingFun_smul (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) {n : ℕ}
    (c : KR S) (f : S.Fun n) :
    transportSettingFun τ hS (c • f) =
      (transportKRCEquiv S.hc τ hS c : KR S') • transportSettingFun τ hS f := by
  refine Setting.Fun.ext fun b => ?_
  let a : Fin n → VF M := fun i => autVF' τ.symm (b i)
  have hb : (fun i => autVF' τ (a i)) = b := funext fun i => autVF'_symm_apply τ (b i)
  rw [← hb, transportSettingFun_value, smul_value, smul_value, map_mul, transportSettingFun_value]
  congr 1
  exact transportKRCEquiv_baseChangeKRC S.hc τ hS (image_adjoinPt' τ hS a)
    (Bounded.subset_adjoinPt _ a) (Bounded.subset_adjoinPt _ _) c

/-- `transportSettingFun` commutes with the external product `prodFun` of functions. -/
theorem transportSettingFun_prodFun (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) {n m : ℕ}
    (f : S.Fun n) (g : S.Fun m) :
    transportSettingFun τ hS (prodFun S f g) =
      prodFun S' (transportSettingFun τ hS f) (transportSettingFun τ hS g) := by
  refine Setting.Fun.ext fun p' => ?_
  let p : Fin (n + m) → VF M := fun i => autVF' τ.symm (p' i)
  have hp' : (fun i => autVF' τ (p i)) = p' := funext fun i => autVF'_symm_apply τ (p' i)
  obtain ⟨a, b, hp_ab⟩ := exists_append p
  let a' : Fin n → VF M := fun i => autVF' τ (a i)
  let b' : Fin m → VF M := fun i => autVF' τ (b i)
  have happ : (fun i => autVF' τ (Fin.append a b i)) = Fin.append a' b' := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  have hImg : τ '' Bounded.adjoinPt (S.C.base : Set M) (Fin.append a b) =
      Bounded.adjoinPt (S'.C.base : Set M) (Fin.append a' b') := by
    rw [← happ]; exact image_adjoinPt' τ hS (Fin.append a b)
  rw [← hp', hp_ab, happ, transportSettingFun_value_eq τ hS (prodFun S f g) (Fin.append a b) (Fin.append a' b') happ hImg,
    prodFun_value, prodFun_value, map_mul]
  congr 1
  · have := transportKRCEquiv_baseChangeKRC S.hc τ (image_adjoinPt' τ hS a) hImg
      (adjoinPt_append_left a b) (adjoinPt_append_left a' b') (Setting.Fun.value S f a)
    rw [← transportSettingFun_value τ hS f a] at this
    exact this
  · have := transportKRCEquiv_baseChangeKRC S.hc τ (image_adjoinPt' τ hS b) hImg
      (adjoinPt_append_right a b) (adjoinPt_append_right a' b') (Setting.Fun.value S g b)
    rw [← transportSettingFun_value τ hS g b] at this
    exact this

/-- `transportSettingFun` commutes with fibrewise integration `Setting.Fun.pint`. -/
theorem transportSettingFun_pint (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) {n m : ℕ}
    (F : S.Fun (n + m)) :
    transportSettingFun τ hS (Setting.Fun.pint S F) =
      Setting.Fun.pint S' (transportSettingFun τ hS F) := by
  induction F using Quotient.inductionOn with | _ R =>
    refine congrArg (Quotient.mk _) ?_
    cases R with | mk pos neg =>
      simp only [transportRep, Bounded.Rep.pint, List.map_map]
      have hH : transportHomRep τ hS (n := n) ∘ Bounded.HomRep.pint (m := m) =
          Bounded.HomRep.pint (m := m) ∘ transportHomRep τ hS (n := n + m) := by
        funext X
        cases X with | mk k A =>
          simp only [Function.comp_apply, transportHomRep, Bounded.HomRep.pint,
            transportObj_permObj]
      rw [hH]

/-- `transportSettingFun` commutes with the shear operator `shearFun`. -/
theorem transportSettingFun_shearFun (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) (F : S.Fun (1 + 1)) :
    transportSettingFun τ hS (shearFun S F) =
      shearFun S' (transportSettingFun τ hS F) := by
  refine Setting.Fun.ext fun p' => ?_
  let p : Fin (1 + 1) → VF M := fun i => autVF' τ.symm (p' i)
  have hp' : (fun i => autVF' τ (p i)) = p' := funext fun i => autVF'_symm_apply τ (p' i)
  obtain ⟨a, x, hp_ax⟩ := exists_append p
  let a' : Fin 1 → VF M := fun i => autVF' τ (a i)
  let x' : Fin 1 → VF M := fun i => autVF' τ (x i)
  have hpt : (fun i => autVF' τ (pt2 a x i)) = pt2 a' x' := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [pt2, pt2, Fin.append_left, Fin.append_left]
    · rw [pt2, pt2, Fin.append_right, Fin.append_right]
  have hpt_sub : (fun i => autVF' τ (pt2 (a - x) x i)) = pt2 (a' - x') x' := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [pt2, pt2, Fin.append_left, Fin.append_left]
      exact autVF'_sub τ (a j) (x j)
    · rw [pt2, pt2, Fin.append_right, Fin.append_right]
  rw [← hp', hp_ax]
  change Setting.Fun.value S' (transportSettingFun τ hS (shearFun S F)) (fun i => autVF' τ (pt2 a x i)) =
    Setting.Fun.value S' (shearFun S' (transportSettingFun τ hS F)) (fun i => autVF' τ (pt2 a x i))
  rw [hpt]
  have e1 : Agr S.hc (Setting.Fun.value S (shearFun S F) (pt2 a x))
      (Setting.Fun.value S F (pt2 (a - x) x)) := shearFun_value F a x
  have hImg1 : τ '' Bounded.adjoinPt (S.C.base : Set M) (pt2 a x) =
      Bounded.adjoinPt (S'.C.base : Set M) (pt2 a' x') := by
    rw [← hpt]; exact image_adjoinPt' τ hS (pt2 a x)
  have hImg2 : τ '' Bounded.adjoinPt (S.C.base : Set M) (pt2 (a - x) x) =
      Bounded.adjoinPt (S'.C.base : Set M) (pt2 (a' - x') x') := by
    rw [← hpt_sub]; exact image_adjoinPt' τ hS (pt2 (a - x) x)
  have e1' : Agr S'.hc
      (Setting.Fun.value S' (transportSettingFun τ hS (shearFun S F)) (pt2 a' x'))
      (Setting.Fun.value S' (transportSettingFun τ hS F) (pt2 (a' - x') x')) := by
    have h := (transportKRCEquiv_agr_iff S.hc τ hImg1 hImg2 _ _).mpr e1
    rw [transportSettingFun_value_eq τ hS (shearFun S F) (pt2 a x) (pt2 a' x') hpt hImg1,
      transportSettingFun_value_eq τ hS F (pt2 (a - x) x) (pt2 (a' - x') x') hpt_sub hImg2]
    exact h
  have e2 : Agr S'.hc
      (Setting.Fun.value S' (shearFun S' (transportSettingFun τ hS F)) (pt2 a' x'))
      (Setting.Fun.value S' (transportSettingFun τ hS F) (pt2 (a' - x') x')) :=
    shearFun_value (transportSettingFun τ hS F) a' x'
  exact Agr.eq (e1'.trans e2.symm (shear_params a' x' Set.subset_union_left))

/-- `transportSettingFun` commutes with unnormalized convolution `convFun`. -/
theorem transportSettingFun_convFun (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) (f g : S.Fun 1) :
    transportSettingFun τ hS (convFun S f g) =
      convFun S' (transportSettingFun τ hS f) (transportSettingFun τ hS g) := by
  unfold convFun
  rw [transportSettingFun_pint, transportSettingFun_shearFun, transportSettingFun_prodFun]

/-- `transportSettingFun` commutes with normalized convolution `starFun`. -/
theorem transportSettingFun_starFun (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) (f g : S.Fun 1) :
    transportSettingFun τ hS (starFun S f g) =
      starFun S' (transportSettingFun τ hS f) (transportSettingFun τ hS g) := by
  unfold starFun
  rw [transportSettingFun_smul, transportKRCEquiv_qD, transportSettingFun_convFun]

/-- `transportSettingFun` carries the indicator function `mmFun` of the maximal ideal to itself. -/
theorem transportSettingFun_mmFun (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) :
    transportSettingFun τ hS (mmFun S) = mmFun S' := by
  refine Setting.Fun.ext fun b => ?_
  let a : Fin 1 → VF M := fun i => autVF' τ.symm (b i)
  have hb : (fun i => autVF' τ (a i)) = b := funext fun i => autVF'_symm_apply τ (b i)
  rw [← hb, transportSettingFun_value]
  by_cases ha : a 0 ∈ mmSet
  · have ha' : autVF' τ (a 0) ∈ mmSet := (autVF'_mem_mmSet_iff τ (a 0)).mpr ha
    rw [mmFun_value_mem a ha, mmFun_value_mem _ ha', map_one]
  · have ha' : autVF' τ (a 0) ∉ mmSet := fun h => ha ((autVF'_mem_mmSet_iff τ (a 0)).mp h)
    rw [mmFun_value_not_mem a ha, mmFun_value_not_mem _ ha', map_zero]

/-- `transportSettingFun` carries the translated maximal-ideal indicator `ecFun S c hc` to `ecFun S' (autVF' τ c) _`. -/
theorem transportSettingFun_ecFun (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M))
    (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) :
    transportSettingFun τ hS (ecFun S c hc) =
      ecFun S' (autVF' τ c) (hS ▸ Set.mem_image_of_mem τ hc) := by
  refine Setting.Fun.ext fun b => ?_
  let a : Fin 1 → VF M := fun i => autVF' τ.symm (b i)
  have hb : (fun i => autVF' τ (a i)) = b := funext fun i => autVF'_symm_apply τ (b i)
  rw [← hb, transportSettingFun_value]
  have hsub : autVF' τ (a 0) - autVF' τ c = autVF' τ (a 0 - c) := (autVF'_sub τ (a 0) c).symm
  have hc' : (autVF' τ c).val ∈ (S'.C.base : Set M) := hS ▸ Set.mem_image_of_mem τ hc
  by_cases ha : a 0 - c ∈ mmSet
  · have ha' : autVF' τ (a 0) - autVF' τ c ∈ mmSet := by
      rw [hsub]; exact (autVF'_mem_mmSet_iff τ _).mpr ha
    rw [ecFun_value_mem c hc a ha, ecFun_value_mem (S := S') (autVF' τ c) hc' (fun i => autVF' τ (a i)) ha', map_one]
  · have ha' : autVF' τ (a 0) - autVF' τ c ∉ mmSet := fun h =>
      ha ((autVF'_mem_mmSet_iff τ _).mp (hsub ▸ h))
    rw [ecFun_value_not_mem c hc a ha, ecFun_value_not_mem (S := S') (autVF' τ c) hc' (fun i => autVF' τ (a i)) ha', map_zero]

/-- If `W` is invariant under `autVF' τ`, then `transportSettingFun` preserves and reflects `W`-invariance. -/
theorem transportSettingFun_inv_iff (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M))
    (W : Set (VF M)) (hW : ∀ x : VF M, autVF' τ x ∈ W ↔ x ∈ W) (f : S.Fun 1) :
    Inv S' W (transportSettingFun τ hS f) ↔ Inv S W f := by
  constructor
  · intro h a b hab
    have hab' : autVF' τ (a 0) - autVF' τ (b 0) ∈ W := by
      rw [← autVF'_sub]; exact (hW _).mpr hab
    have h' := h (fun i => autVF' τ (a i)) (fun i => autVF' τ (b i)) hab'
    rw [transportSettingFun_value, transportSettingFun_value] at h'
    exact (transportKRCEquiv_agr_iff S.hc τ (image_adjoinPt' τ hS a) (image_adjoinPt' τ hS b) _ _).mp h'
  · intro h a' b' hab'
    let a : Fin 1 → VF M := fun i => autVF' τ.symm (a' i)
    let b : Fin 1 → VF M := fun i => autVF' τ.symm (b' i)
    have ha' : (fun i => autVF' τ (a i)) = a' := funext fun i => autVF'_symm_apply τ (a' i)
    have hb' : (fun i => autVF' τ (b i)) = b' := funext fun i => autVF'_symm_apply τ (b' i)
    have hab : a 0 - b 0 ∈ W := by
      apply (hW (a 0 - b 0)).mp
      rw [autVF'_sub]
      simpa only [a, b, autVF'_symm_apply] using hab'
    rw [← ha', ← hb', transportSettingFun_value, transportSettingFun_value]
    exact (transportKRCEquiv_agr_iff S.hc τ (image_adjoinPt' τ hS a) (image_adjoinPt' τ hS b) _ _).mpr
      (h a b hab)

/-- Transport ring isomorphism `FnOmega S ≃+* FnOmega S'`. -/
def transportFnEquiv (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) :
    FnOmega S ≃+* FnOmega S' where
  toFun f := ⟨transportSettingFun τ hS f.1,
    (transportSettingFun_inv_iff τ hS mmSet (autVF'_mem_mmSet_iff τ) f.1).mpr f.2⟩
  invFun g := ⟨transportSettingFun τ.symm (image_symm_eq τ hS) g.1,
    (transportSettingFun_inv_iff τ.symm (image_symm_eq τ hS) mmSet (autVF'_mem_mmSet_iff τ.symm) g.1).mpr g.2⟩
  left_inv f := Subtype.ext (transportFnRaw_symm S.hc τ hS f.1)
  right_inv g := Subtype.ext (transportFnRaw_symm S'.hc τ.symm (image_symm_eq τ hS) g.1)
  map_mul' f g := Subtype.ext (transportSettingFun_starFun τ hS f.1 g.1)
  map_add' f g := Subtype.ext (transportFnRaw_add S.hc τ hS f.1 g.1)

/-- Evaluating `transportFnEquiv τ hS f` at `autVF' τ ∘ a` equals transporting the value of `f` at `a`. -/
theorem transportFnEquiv_value (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M))
    (f : FnOmega S) (a : Fin 1 → VF M) :
    Setting.Fun.value S' (transportFnEquiv τ hS f).1 (fun i => autVF' τ (a i)) =
      transportKRCEquiv S.hc τ (image_adjoinPt' τ hS a) (Setting.Fun.value S f.1 a) :=
  transportSettingFun_value τ hS f.1 a

/-- `transportFnEquiv` preserves and reflects membership in the ideal `fnVOIdeal`. -/
theorem transportFnEquiv_mem_fnVOIdeal (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) (f : FnOmega S) :
    transportFnEquiv τ hS f ∈ fnVOIdeal S' ↔ f ∈ fnVOIdeal S :=
  transportSettingFun_inv_iff τ hS ooSet (autVF'_mem_ooSet_iff τ) f.1

/-- `transportFnEquiv` maps the ideal `fnVOIdeal S` onto `fnVOIdeal S'`. -/
theorem transportFnEquiv_map_fnVOIdeal (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) :
    Ideal.map (transportFnEquiv τ hS).toRingHom (fnVOIdeal S) = fnVOIdeal S' := by
  ext g
  constructor
  · intro hg
    rw [Ideal.mem_map_iff_of_surjective (transportFnEquiv τ hS).toRingHom
      (transportFnEquiv τ hS).surjective] at hg
    obtain ⟨f, hf, rfl⟩ := hg
    exact (transportFnEquiv_mem_fnVOIdeal τ hS f).mpr hf
  · intro hg
    rw [Ideal.mem_map_iff_of_surjective (transportFnEquiv τ hS).toRingHom
      (transportFnEquiv τ hS).surjective]
    refine ⟨(transportFnEquiv τ hS).symm g, ?_, (transportFnEquiv τ hS).apply_symm_apply g⟩
    exact (transportFnEquiv_mem_fnVOIdeal τ hS _).mp (by simpa using hg)

/-- `transportFnEquiv` intertwines the canonical algebra maps `KR → FnOmega` via `transportKRCEquiv`. -/
theorem transportFnEquiv_algebraMap (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M)) (x : KR S) :
    transportFnEquiv τ hS (algebraMap (KR S) (FnOmega S) x) =
      algebraMap (KR S') (FnOmega S') (transportKRCEquiv S.hc τ hS x) := by
  apply Subtype.ext
  change transportSettingFun τ hS (x • mmFun S) =
    (transportKRCEquiv S.hc τ hS x : KR S') • mmFun S'
  rw [transportSettingFun_smul, transportSettingFun_mmFun]

/-- `transportFnEquiv` sends the generator `ecFun S a ha` to `ecFun S' (autVF' τ a) _`. -/
theorem transportFnEquiv_ecFun (τ : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M))
    (a : VF M) (ha : a.val ∈ (S.C.base : Set M)) :
    transportFnEquiv τ hS ⟨ecFun S a ha, ecFun_inv a ha⟩ =
      ⟨ecFun S' (autVF' τ a) (hS ▸ Set.mem_image_of_mem τ ha), ecFun_inv _ _⟩ :=
  Subtype.ext (transportSettingFun_ecFun τ hS a ha)

/-- Two automorphisms agreeing pointwise on `S.C.base` induce the same isomorphism `FnOmega S ≃+* FnOmega S'`. -/
theorem transportFnEquiv_congr (τ τ' : M ≃[LRV] M)
    (hS : τ '' (S.C.base : Set M) = (S'.C.base : Set M))
    (hS' : τ' '' (S.C.base : Set M) = (S'.C.base : Set M))
    (h : ∀ s ∈ (S.C.base : Set M), τ s = τ' s) :
    transportFnEquiv τ hS = transportFnEquiv τ' hS' := by
  apply RingEquiv.ext
  intro f
  exact Subtype.ext (transportFnRaw_congr S.hc τ τ' hS hS' h f.1)

end SettingFn

end FnTransport

end SpecializingHK.PaperIII.Section4.TransportsAux
