import SpecializingHK.PaperIII.Section4.RelAux2
import SpecializingHK.PaperIII.Section4.RelAux4
import SpecializingHK.PaperIII.Section4.RelAux5

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section2 DiamondIntegral.Section6
open FourierSection2

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] [CharZero (VF M)] (L : LaurentSetting k M)

private def fixedBlockIdx {p m n r : ℕ} (B : Box p) (l N : ℤ) (h : l < N) :
    Fin (B.dim + (m + n) * (N - l).toNat + r) →
      Fin ((B.append (Box.const m l N h)).dim + n * (N - l).toNat + r) :=
  let A := Box.const m l N h
  let d := (N - l).toNat
  Fin.addCases
    (Fin.addCases
      (fun i => Fin.castAdd r (Fin.castAdd (n * d) (B.appendIdxEquiv A (Fin.natAdd A.dim i))))
      (fun i =>
        let z := finProdFinEquiv.symm i
        Fin.addCases
          (fun j : Fin m => Fin.castAdd r (Fin.castAdd (n * d)
            (B.appendIdxEquiv A (Fin.castAdd B.dim (A.idx j z.2)))))
          (fun j : Fin n => Fin.castAdd r (Fin.natAdd (B.append A).dim (finProdFinEquiv (j, z.2)))) z.1))
    (fun i => Fin.natAdd ((B.append A).dim + n * d) i)

private theorem fixedBlockIdx_surjective {p m n r : ℕ} (B : Box p) (l N : ℤ) (h : l < N) :
    Function.Surjective (fixedBlockIdx (m := m) (n := n) (r := r) B l N h) := by
  let A := Box.const m l N h
  let d := (N - l).toNat
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun v => ?_) (fun v => ?_) j
    · obtain ⟨v, rfl⟩ := (B.appendIdxEquiv A).surjective v
      refine Fin.addCases (fun z => ?_) (fun z => ?_) v
      · obtain ⟨⟨a, b⟩, rfl⟩ := finSigmaFinEquiv.surjective z
        exact ⟨Fin.castAdd r (Fin.natAdd B.dim (finProdFinEquiv (Fin.castAdd n a, b))), by
          simp only [fixedBlockIdx, Fin.addCases_left, Fin.addCases_right, Equiv.symm_apply_apply, Box.idx] <;> rfl⟩
      · exact ⟨Fin.castAdd r (Fin.castAdd ((m + n) * d) z), by
          simp only [fixedBlockIdx, d, Fin.addCases_left] <;> rfl⟩
    · obtain ⟨⟨a,b⟩, rfl⟩ := finProdFinEquiv.surjective v
      exact ⟨Fin.castAdd r (Fin.natAdd B.dim (finProdFinEquiv (Fin.natAdd m a, b))), by
        simp only [fixedBlockIdx, Fin.addCases_left, Fin.addCases_right, Equiv.symm_apply_apply] <;> rfl⟩
  · exact ⟨Fin.natAdd (B.dim + (m + n) * d) j, by
      simp only [fixedBlockIdx, d, Fin.addCases_right] <;> rfl⟩

private theorem fixedBlockIdx_bijective {p m n r : ℕ} (B : Box p) (l N : ℤ) (h : l < N) :
    Function.Bijective (fixedBlockIdx (m := m) (n := n) (r := r) B l N h) := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  refine ⟨fixedBlockIdx_surjective B l N h, ?_⟩
  have hdim := Fintype.card_congr (B.appendIdxEquiv (Box.const m l N h))
  simp only [Fintype.card_fin] at hdim ⊢
  rw [← hdim, Nat.add_mul]
  have hconst : (Box.const m l N h).dim = m * (N - l).toNat := by
    simp [Box.dim, Box.const]
  rw [hconst]
  omega

private def padUniformBase {p m : ℕ} {F : Type} (B : Box p) {l N : ℤ} (h : l < N)
    (b : ∀ i : Fin p, Fin (B.hi i - B.lo i).toNat → F)
    (a : Fin m → Fin (N - l).toNat → F) :
    ∀ i : Fin (p + m), Fin ((B.append (Box.const m l N h)).hi i -
      (B.append (Box.const m l N h)).lo i).toNat → F :=
  Fin.addCases (fun i j => b i (Fin.cast (by simp [Box.append]) j))
    (fun i j => a i (Fin.cast (by simp [Box.append, Box.const]) j))

private theorem jetTuple_padUniformBase {p m : ℕ} {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) (B : Box p) {l N : ℤ} (h : l < N)
    (b : ∀ i : Fin p, Fin (B.hi i - B.lo i).toNat → F)
    (a : Fin m → Fin (N - l).toNat → F) :
    jetTuple E (B.append (Box.const m l N h)) (padUniformBase B h b a) =
      Fin.append (jetTuple E B b) (fun i => E.LF.ι (∑ j : Fin (N - l).toNat, HahnSeries.single (l + j) (a i j))) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [jetTuple, Box.append, Fin.append_left, padUniformBase, Fin.addCases_left]
    apply congrArg E.LF.ι
    exact Fintype.sum_equiv (finCongr (by simp [Box.append, Fin.append_left])) _ _ (fun i => rfl)
  · simp only [jetTuple, Box.append, Box.const, Fin.append_right, padUniformBase, Fin.addCases_right]
    apply congrArg E.LF.ι
    exact Fintype.sum_equiv (finCongr (by simp [Box.append, Box.const, Fin.append_right])) _ _ (fun i => rfl)

private theorem jetCoordsB_uniform_moved {p m n r : ℕ} {F : Type} (B : Box p) {l N : ℤ} (h : l < N)
    (b : ∀ i : Fin p, Fin (B.hi i - B.lo i).toNat → F)
    (a : Fin m → Fin (N - l).toNat → F) (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin r → F) :
    jetCoordsB (B.append (Box.const m l N h)) l N (padUniformBase B h b a) z ξ ∘
      fixedBlockIdx (m := m) (n := n) (r := r) B l N h =
    jetCoordsB B l N b (Fin.append a z) ξ := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, fixedBlockIdx, Fin.addCases_left, jetCoordsB, Fin.append_left,
        Box.appendIdxEquiv_natAdd, Box.idx, padUniformBase]
      rw [Equiv.symm_apply_apply finSigmaFinEquiv, Fin.addCases_left]
      congr 1
    · set w := finProdFinEquiv.symm j with hw
      simp only [Function.comp_apply, fixedBlockIdx, Fin.addCases_left, Fin.addCases_right]
      simp only [jetCoordsB, Fin.append_left, Fin.append_right]
      rw [← hw]
      generalize w.1 = u
      refine Fin.addCases (fun v => ?_) (fun v => ?_) u
      · simp only [Fin.addCases_left, jetCoordsB, Fin.append_left, Box.appendIdxEquiv_castAdd, Box.idx,
          Equiv.symm_apply_apply, padUniformBase]
        rw [Equiv.symm_apply_apply finSigmaFinEquiv, Equiv.symm_apply_apply finSigmaFinEquiv,
          Fin.addCases_right]
        congr 1
      · simp only [Fin.addCases_right, jetCoordsB, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply]
  · simp only [Function.comp_apply, fixedBlockIdx, Fin.addCases_right, jetCoordsB, Fin.append_right]


/-- The projection on the coefficients of the first block of an appended box. -/
def appendCoeffProj {p m : ℕ} (B : Box p) (A : Box m) :
    ConsSet.Hom (coeffSpace (k := k) (B.append A)) (coeffSpace B) :=
  ⟨renameMap ((B.appendIdxEquiv A) ∘ Fin.natAdd A.dim), renameMap_over _, fun _ _ => Set.mem_univ _⟩

private theorem jetCoordsB_surj_aux {p n r : ℕ} {F : Type} (B : Box p) (l N : ℤ)
    (w : Fin (B.dim + n * (N - l).toNat + r) → F) :
    ∃ (b : ∀ i : Fin p, Fin (B.hi i - B.lo i).toNat → F)
      (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin r → F), jetCoordsB B l N b z ξ = w := by
  refine ⟨fun i j => w (Fin.castAdd r (Fin.castAdd (n * (N - l).toNat) (B.idx i j))),
    fun i j => w (Fin.castAdd r (Fin.natAdd B.dim (finProdFinEquiv (i, j)))),
    fun i => w (Fin.natAdd (B.dim + n * (N - l).toNat) i), ?_⟩
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [jetCoordsB, Fin.append_left, Box.idx, Sigma.eta, Equiv.apply_symm_apply]
    · simp only [jetCoordsB, Fin.append_left, Fin.append_right, Prod.mk.eta, Equiv.apply_symm_apply]
  · simp only [jetCoordsB, Fin.append_right]

private theorem padUniformBase_surj {p m : ℕ} {F : Type} (B : Box p) {l N : ℤ} (h : l < N)
    (z : ∀ i : Fin (p + m), Fin ((B.append (Box.const m l N h)).hi i -
      (B.append (Box.const m l N h)).lo i).toNat → F) : ∃ b a, padUniformBase B h b a = z := by
  refine ⟨fun i j => z (Fin.castAdd m i) (Fin.cast (by simp [Box.append]) j),
    fun i j => z (Fin.natAdd p i) (Fin.cast (by simp [Box.append, Box.const]) j), ?_⟩
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · funext u
    simp only [padUniformBase, Fin.addCases_left, Fin.cast_cast, Fin.cast_eq_self]
  · funext u
    simp only [padUniformBase, Fin.addCases_right, Fin.cast_cast, Fin.cast_eq_self]

set_option maxHeartbeats 1000000 in
private theorem coeffProjB_pint_same {p m n : ℕ}
    (X : DiamondCategory.VFObject (M := M) (L.S.base : Set M) ((p + m) + n))
    (B : Box p) (l N : ℤ) (h : l < N) (γ : Fin X.labels → WithTop ℤ) (r : ℚ) :
    K0.consClass (e := false) (L.coeffProjB (Bounded.permObj (finCongr (Nat.add_assoc p m n)) X) B l N γ r) =
      K0.push (appendCoeffProj B (Box.const m l N h))
        (K0.consClass (L.coeffProjB X (B.append (Box.const m l N h)) l N γ r)) := by
  let A := Box.const m l N h
  let t := finCongr (Nat.add_assoc p m n)
  let Y := Bounded.permObj t X
  let ρ := L.coeffProjB X (B.append A) l N γ r
  let ρ' := L.coeffProjB Y B l N γ r
  let π := appendCoeffProj (k := k) B A
  let i := fixedBlockIdx (p := p) (m := m) (n := n) (r := X.labels) B l N h
  let idxEquiv := Equiv.ofBijective i (fixedBlockIdx_bijective B l N h)
  let g := renameMap (k := k) i
  haveI : IsClosedImmersion g :=
    IsClosedImmersion.spec_of_surjective _ (MvPolynomial.rename_surjective _ idxEquiv.surjective)
  have hg_over : g ≫ ρ'.hom = (ρ.comp π).hom := by
    change renameMap i ≫ renameMap (fun j : Fin B.dim =>
        Fin.castAdd X.labels (Fin.castAdd ((m + n) * (N - l).toNat) j)) =
      renameMap (fun j : Fin (B.append A).dim =>
        Fin.castAdd X.labels (Fin.castAdd (n * (N - l).toNat) j)) ≫
          renameMap ((B.appendIdxEquiv A) ∘ Fin.natAdd A.dim)
    rw [renameMap_comp, renameMap_comp]
    congr 1
    funext j
    simp only [Function.comp_apply, i, fixedBlockIdx, Fin.addCases_left]
    rfl
  obtain ⟨E⟩ := L.exists_ext_algebraicClosure
  have hg_pre : g ⁻¹' L.coeffSetB Y B l N γ r = L.coeffSetB X (B.append A) l N γ r := by
    apply constructible_eq_of_tuplePoints (𝕂 := AlgebraicClosure k) _ _
      (isConstructible_preimage_specMap _ (L.coeffSetB_spec Y B l N γ r).1)
      (L.coeffSetB_spec X (B.append A) l N γ r).1
    intro w
    obtain ⟨b₀, z, ξ, rfl⟩ := jetCoordsB_surj_aux (B.append A) l N w
    obtain ⟨b, a, rfl⟩ := padUniformBase_surj B h b₀
    change g (tuplePoint (k := k) (jetCoordsB (B.append A) l N (padUniformBase B h b a) z ξ)) ∈
      L.coeffSetB Y B l N γ r ↔ _
    dsimp only [g]
    rw [renameMap_tuplePoint, jetCoordsB_uniform_moved B h b a z ξ]
    rw [(L.coeffSetB_spec Y B l N γ r).2 _ E b (Fin.append a z) ξ,
      (L.coeffSetB_spec X (B.append A) l N γ r).2 _ E (padUniformBase B h b a) z ξ]
    have hs : (fun i : Fin (m + n) => E.LF.ι (∑ j : Fin (N - l).toNat,
        HahnSeries.single (l + j) (Fin.append a z i j))) =
        Fin.append (fun i => E.LF.ι (∑ j : Fin (N - l).toNat, HahnSeries.single (l + j) (a i j)))
          (fun i => E.LF.ι (∑ j : Fin (N - l).toNat, HahnSeries.single (l + j) (z i j))) := by
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Fin.append_left]
      · simp only [Fin.append_right]
    let q₁ := jetPointB E B l N γ b (Fin.append a z) ξ
    let q₂ := jetPointB E (B.append A) l N γ (padUniformBase B h b a) z ξ
    have hq : (q₁.1 ∘ t, q₁.2) = q₂ := by
      refine Prod.ext ?_ rfl
      dsimp only [q₁, q₂, jetPointB, t, Prod.fst]
      rw [hs, jetTuple_padUniformBase]
      exact FourierSection3.Bdd.append_assoc' _ _ _
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    have hmem : q₁ ∈ Y.carrier.carrier ↔ q₂ ∈ X.carrier.carrier := by
      rw [← hq]
      exact Bounded.mem_permObj t X q₁
    have hform (h₁ : q₁ ∈ Y.carrier.carrier) (h₂ : q₂ ∈ X.carrier.carrier) :
        gammaMapValue Y.form ⟨q₁, h₁⟩ = gammaMapValue X.form ⟨q₂, h₂⟩ :=
      (Bounded.permObj_form t X q₁ h₁).trans (FourierSection3.Bdd.gmv_congr X _ _ hq)
    constructor
    · rintro ⟨hm, hv⟩
      exact ⟨hmem.mp hm, (hform hm (hmem.mp hm)).symm.trans hv⟩
    · rintro ⟨hm, hv⟩
      exact ⟨hmem.mpr hm, (hform (hmem.mpr hm) hm).trans hv⟩
  have hg_surj : Function.Surjective g := by
    intro y
    let e := renameMapIso (k := k) idxEquiv
    refine ⟨e.inv y, ?_⟩
    exact congrArg (fun u : Aff k _ ⟶ Aff k _ => u y) e.inv_hom_id
  have hg_img : L.coeffSetB Y B l N γ r = g '' L.coeffSetB X (B.append A) l N γ r := by
    rw [← hg_pre, Set.image_preimage_eq _ hg_surj]
  change K0.consClass ρ' = K0.push π (K0.push ρ 1)
  rw [← K0.push_comp]
  exact (K0.consClass_closedImmersion_image (ρ.comp π) ρ' g hg_over hg_img).symm


private theorem relClassObj_support_aux {p n : ℕ}
    (X : DiamondCategory.VFObject (M := M) (L.S.base : Set M) (p + n)) (B : Box p) (l N : ℤ) :
    (Function.support fun u : (Fin X.labels → WithTop ℤ) × ℚ =>
      Kι _ false (K0.consClass (L.coeffProjB X B l N u.1 u.2)) *
        KL _ false ((n : ℚ) / 2 - (n : ℚ) * N - u.2)).Finite := by
  refine (L.coeffSetB_finite X B l N).subset fun q hq => ?_
  by_contra he
  apply hq
  dsimp only
  rw [K0.consClass_empty (L.coeffProjB X B l N q.1 q.2) (Set.not_nonempty_iff_eq_empty.mp he), map_zero, zero_mul]

set_option maxHeartbeats 800000 in
private theorem relClassObj_pint_same {p m n : ℕ}
    (X : DiamondCategory.VFObject (M := M) (L.S.base : Set M) ((p + m) + n))
    (B : Box p) (l N : ℤ) (h : l < N) :
    L.relClassObj (Bounded.permObj (finCongr (Nat.add_assoc p m n)) X) B l N =
      KL _ false ((m : ℚ) * (1 / 2 - N)) *
        KR.push (appendCoeffProj B (Box.const m l N h)) (L.relClassObj X (B.append (Box.const m l N h)) l N) := by
  let A := Box.const m l N h
  let Y := Bounded.permObj (finCongr (Nat.add_assoc p m n)) X
  let π := appendCoeffProj (k := k) B A
  let w : ℚ := (m : ℚ) * (1 / 2 - N)
  let P : KVar (coeffSpace (k := k) (B.append A)) →+ KVar (coeffSpace (k := k) B) :=
    (AddMonoidHom.mulLeft (KL _ false w)).comp (KR.push π).toAddMonoidHom
  change L.relClassObj Y B l N = P (L.relClassObj X (B.append A) l N)
  rw [relClassObj, relClassObj, map_finsum P (L.relClassObj_support_aux X (B.append A) l N)]
  refine finsum_congr fun q => ?_
  change _ = KL _ false w * KR.push π _
  rw [KR.push_mul_L, ← L.coeffProjB_pint_same X B l N h q.1 q.2]
  let a : KVar (coeffSpace (k := k) B) := Kι _ false (K0.consClass (L.coeffProjB Y B l N q.1 q.2))
  change a * KL _ false (((m + n : ℕ) : ℚ) / 2 - ((m + n : ℕ) : ℚ) * N - q.2) =
    KL _ false w * (a * KL _ false ((n : ℚ) / 2 - (n : ℚ) * N - q.2))
  rw [mul_left_comm, ← KR.L_add]
  congr 2
  dsimp only [w]
  push_cast
  ring

/-- Moving a block of variables with the same bounds and cutoff as the other integrated variables
pushes the relative class forward and contributes its volume normalization. -/
theorem relClass_pint_same {p m : ℕ} (R : Bounded.Rep (M := M) (L.S.base : Set M) (p + m))
    (B : Box p) (l N : ℤ) (h : l < N) :
    L.relClass R.pint B l N = KL _ false ((m : ℚ) * (1 / 2 - N)) *
      KR.push (appendCoeffProj B (Box.const m l N h)) (L.relClass R (B.append (Box.const m l N h)) l N) := by
  let A := Box.const m l N h
  let P : KVar (coeffSpace (k := k) (B.append A)) →+ KVar (coeffSpace (k := k) B) :=
    (AddMonoidHom.mulLeft (KL _ false ((m : ℚ) * (1 / 2 - N)))).comp
      (KR.push (appendCoeffProj B A)).toAddMonoidHom
  change L.relClass R.pint B l N = P (L.relClass R (B.append A) l N)
  simp only [relClass, Bounded.Rep.pint, List.map_map, map_sub, map_list_sum]
  congr 1
  · congr 1
    exact List.map_congr_left fun X _ => L.relClassObj_pint_same X.2 B l N h
  · congr 1
    exact List.map_congr_left fun X _ => L.relClassObj_pint_same X.2 B l N h


private theorem hom_eq_of_hom {D D' : ConsSet k} {f g : ConsSet.Hom D D'} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem truncationIdx_injective_aux {m : ℕ} (A A' : Box m) (hl : A'.lo = A.lo)
    (hh : ∀ i, A.hi i ≤ A'.hi i) : Function.Injective (Box.truncationIdx A A' hl hh) := by
  intro a b heq
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective a
  obtain ⟨⟨i', j'⟩, rfl⟩ := finSigmaFinEquiv.surjective b
  change A.truncationIdx A' hl hh (A.idx i j) = A.truncationIdx A' hl hh (A.idx i' j') at heq
  rw [Box.truncationIdx_idx, Box.truncationIdx_idx] at heq
  have hs := finSigmaFinEquiv.injective heq
  have hi := congrArg Sigma.fst hs
  change i = i' at hi
  subst i'
  have hj := congrArg (fun x : Σ i, Fin (A'.hi i - A'.lo i).toNat => x.2.val) hs
  change j.val = j'.val at hj
  have hje : j = j' := Fin.ext hj
  subst j'
  rfl

private theorem truncation_appendCoeffProj {p m : ℕ} (B : Box p) (A A' : Box m)
    (hl : A'.lo = A.lo) (hh : ∀ i, A.hi i ≤ A'.hi i)
    (hlo : (B.append A').lo = (B.append A).lo)
    (hhi : ∀ i, (B.append A).hi i ≤ (B.append A').hi i) :
    (truncation (k := k) (B.append A) (B.append A') hlo hhi).comp (appendCoeffProj B A) =
      appendCoeffProj B A' := by
  apply hom_eq_of_hom
  change (truncation (k := k) (B.append A) (B.append A') hlo hhi).hom ≫
    renameMap (B.appendIdxEquiv A ∘ Fin.natAdd A.dim) = renameMap (B.appendIdxEquiv A' ∘ Fin.natAdd A'.dim)
  rw [Box.truncation_hom, renameMap_comp]
  congr 1
  funext j
  have hs := congrFun (Box.truncationIdx_append B A A' hl hh hlo hhi) (Fin.natAdd A.dim j)
  simpa only [Function.comp_apply, liftRenameIdx, Fin.addCases_right] using hs

private theorem zeroPadding_appendCoeffProj {p m : ℕ} (B : Box p) (A A' : Box m)
    (hhi : (B.append A').hi = (B.append A).hi)
    (hlo : ∀ i, (B.append A').lo i ≤ (B.append A).lo i) :
    (zeroPadding (k := k) (B.append A) (B.append A') hhi hlo).comp (appendCoeffProj B A') =
      appendCoeffProj B A := by
  apply hom_eq_of_hom
  change (zeroPadding (k := k) (B.append A) (B.append A') hhi hlo).hom ≫
    renameMap (B.appendIdxEquiv A' ∘ Fin.natAdd A'.dim) = renameMap (B.appendIdxEquiv A ∘ Fin.natAdd A.dim)
  rw [zeroPadding_hom_eq_specMap, renameMap, renameMap, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    change paddingAlg (k := k) (B.append A) (B.append A') hhi hlo
      (MvPolynomial.rename (B.appendIdxEquiv A' ∘ Fin.natAdd A'.dim) (MvPolynomial.C c)) =
        MvPolynomial.rename (B.appendIdxEquiv A ∘ Fin.natAdd A.dim) (MvPolynomial.C c)
    rw [MvPolynomial.rename_C, MvPolynomial.rename_C]
    exact (paddingAlg (k := k) (B.append A) (B.append A') hhi hlo).commutes c
  · intro j
    let u := finSigmaFinEquiv.symm j
    let a := Fin.castAdd m u.1
    let b : Fin ((B.append A').hi a - (B.append A').lo a).toNat :=
      Fin.cast (by simp [Box.append, a]) u.2
    change paddingAlg (k := k) (B.append A) (B.append A') hhi hlo
      (MvPolynomial.rename (B.appendIdxEquiv A' ∘ Fin.natAdd A'.dim) (MvPolynomial.X j)) =
        MvPolynomial.rename (B.appendIdxEquiv A ∘ Fin.natAdd A.dim) (MvPolynomial.X j)
    rw [MvPolynomial.rename_X, MvPolynomial.rename_X]
    simp only [Function.comp_apply, Box.appendIdxEquiv_natAdd]
    change paddingAlg (k := k) (B.append A) (B.append A') hhi hlo
      (MvPolynomial.X ((B.append A').idx a b)) = MvPolynomial.X ((B.append A).idx a (Fin.cast _ u.2))
    have hb : (B.append A).lo a ≤ (B.append A').lo a + (b : ℤ) := by
      simp only [Box.append, a, Fin.append_left]
      omega
    rw [paddingAlg_X_idx, dite_eq_left hb]
    congr 1
    apply congrArg ((B.append A).idx a)
    apply Fin.ext
    simp only [Box.append, a, Fin.append_left, b, Fin.val_cast]
    omega

set_option maxHeartbeats 1600000 in
/-- Integrating a constant block of variables multiplies the relative push-forward by the
volume normalization for that block's original cutoff. -/
theorem relClass_pint_append {p m : ℕ} (R : Bounded.Rep (M := M) (L.S.base : Set M) (p + m))
    (B : Box p) (lA HA : ℤ) (hA : lA < HA) (l N : ℤ)
    (hR : L.WorksB R (B.append (Box.const m lA HA hA)) l N) :
    L.relClass R.pint B (min lA l) (max HA N) =
      KL _ false ((m : ℚ) * (1 / 2 - HA)) * KR.push (appendCoeffProj B (Box.const m lA HA hA))
        (L.relClass R (B.append (Box.const m lA HA hA)) l N) := by
  let l' := min lA l
  let N' := max HA N
  have hl' : l' ≤ lA := min_le_left _ _
  have hN' : HA ≤ N' := le_max_left _ _
  have hh₁ : l' < HA := hl'.trans_lt hA
  have hh₂ : l' < N' := hh₁.trans_le hN'
  let A := Box.const m lA HA hA
  let A₁ := Box.const m l' HA hh₁
  let A₂ := Box.const m l' N' hh₂
  let P := B.append A
  let P₁ := B.append A₁
  let P₂ := B.append A₂
  have hl₁ : ∀ i, P₁.lo i ≤ P.lo i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [P₁, P, Box.append, Fin.append_left, le_refl]
    · simpa only [P₁, P, A₁, A, Box.append, Box.const, Fin.append_right] using hl'
  have hh₁eq : P₁.hi = P.hi := rfl
  have hlo₂ : P₂.lo = P₁.lo := rfl
  have hhi₂ : ∀ i, P₁.hi i ≤ P₂.hi i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [P₁, P₂, Box.append, Fin.append_left, le_refl]
    · simpa only [P₁, P₂, A₁, A₂, Box.append, Box.const, Fin.append_right] using hN'
  let ρ := zeroPadding (k := k) P P₁ hh₁eq hl₁
  let τ := truncation (k := k) P₁ P₂ hlo₂ hhi₂
  have hρ : ρ.comp (appendCoeffProj B A₁) = appendCoeffProj B A :=
    zeroPadding_appendCoeffProj B A A₁ hh₁eq hl₁
  have hτ : τ.comp (appendCoeffProj B A₁) = appendCoeffProj B A₂ :=
    truncation_appendCoeffProj B A₁ A₂ rfl (fun _ => hN') hlo₂ hhi₂
  have hworks : L.WorksB R P l' N' := WorksB.mono L hR (fun _ => le_rfl) (fun _ => le_rfl)
    (min_le_right _ _) (le_max_right _ _)
  have hworks₁ : L.WorksB R P₁ l' N' := WorksB.mono L hworks hl₁ (fun _ => le_rfl) le_rfl le_rfl
  have hlow : L.relClass R P₁ l' N' = KR.push ρ (L.relClass R P l' N') :=
    L.relClass_change_l R P P₁ hh₁eq hl₁ l' N' hworks
  have hhigh : L.relClass R P₂ l' N' = KR.pull τ (L.relClass R P₁ l' N') :=
    L.relClass_change_H R P₁ P₂ hlo₂ hhi₂ l' N' hworks₁
  have h₁ := Fintype.card_congr (B.appendIdxEquiv A₁)
  have h₂ := Fintype.card_congr (B.appendIdxEquiv A₂)
  simp only [Fintype.card_fin] at h₁ h₂
  have hA₁ : A₁.dim = m * (HA - l').toNat := by simp [A₁, Box.dim, Box.const]
  have hA₂ : A₂.dim = m * (N' - l').toNat := by simp [A₂, Box.dim, Box.const]
  have hd : P₂.dim - P₁.dim = m * (N' - HA).toNat := by
    change (B.append A₂).dim - (B.append A₁).dim = _
    rw [← h₁, ← h₂, hA₁, hA₂, Nat.add_sub_add_right, ← Nat.mul_sub]
    congr 1
    omega
  rw [L.relClass_pint_same R B l' N' hh₂]
  change _ * KR.push (appendCoeffProj B A₂) (L.relClass R P₂ l' N') = _
  rw [hhigh, ← hτ, KR.push_comp, KR.push_pull_renameInj τ (Box.truncationIdx P₁ P₂ hlo₂ hhi₂)
    (Box.truncation_hom _ _ _ _) (truncationIdx_injective_aux _ _ _ _), KR.push_KL_mul, hlow,
    ← KR.push_comp, hρ, ← mul_assoc, ← KR.L_add, hd]
  rw [L.relClass_eq_of_equivalent R R (fun _ => rfl) P l' N' l N hworks hR]
  congr 3
  have hN'Z : ((N' - HA).toNat : ℤ) = N' - HA := Int.toNat_of_nonneg (sub_nonneg.mpr hN')
  have hN'Q : ((N' - HA).toNat : ℚ) = (N' : ℚ) - HA := by exact_mod_cast hN'Z
  push_cast
  rw [hN'Q]
  ring

end SpecializingHK.PaperIII.Section4.LaurentSetting
