import SpecializingHK.PaperIII.Section4.Values
import SpecializingHK.PaperIII.Section4.CoefficientLociAux1
import SpecializingHK.PaperIII.Section4.CoefficientLociAux2
import SpecializingHK.PaperIII.Section4.CoefficientLociAux3
import SpecializingHK.PaperIII.Section4.CoefficientLociAux4
import SpecializingHK.PaperIII.Section4.ComparisonAux1
import FourierSection2.BoundedFunOn
import «section 6».GammaConstantMaps
import «section 6».GammaFormUniformFibres

/-!
# Paper III, Section 4: coefficient loci (Lemma 4.8 (2)) and cutoffs

For a field `F ⊇ k`, `E_F = F((t))` is embedded in `M` over `K` (`LaurentSetting.Ext`: a setting
for `F` whose embedding restricts to the one of `K`). Statements over `F` are statements over the
base `E_F`.

* `jetPoint`: substituting `x_i = ∑_{l ≤ j < N} z_{ij} t^j` (VF-coordinates) and
  `r_i = ξ_i rv(t)^{γ_i}` (RV-coordinates, `ξ_i ∈ F^×`) gives a point of `VF^n × RV_∞^m` in `E_F`.
* **Lemma 4.8 (2)** (`lemma_4_8_2`): for a set `A ⊆ VF^n × RV_∞^m` definable over `K` (equivalently,
  by quantifier elimination in `ACVF`, defined by a quantifier-free formula over `K`), the set of
  `(z, ξ)` with `jetPoint (z, ξ) ∈ A` is the set of `F`-points of one constructible set over `k`,
  the same for every field `F ⊇ k` and every embedding of `E_F`.
* Cutoffs (`IsCutoff`), their existence (`exists_cutoff`), and the classes `[D_{N,r}(𝐀)]` of the
  coefficient loci of an object `𝐀` of `μVF^⋄[n]` (`coeffClass`), summed over the finitely many
  valuation tuples of its `RV`-coordinates (`∞` allowed, as residue `0`, as for `ev^ℤ`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language AlgebraicGeometry
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section4.ResiduePurity
open SpecializingHK.PaperI.Section2
open DiamondIntegral.Section6
open SpecialTransformations.DefinableGeometry Topology

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

private def nonzeroRVCoordinates (q m : ℕ) : Set (Aff k (q + m)) :=
  ⋂ i : Fin m, (PrimeSpectrum.zeroLocus
    ({MvPolynomial.X (Fin.natAdd q i)} : Set (MvPolynomial (Fin (q + m)) k)))ᶜ

omit [CharZero k] in
private theorem nonzeroRVCoordinates_constructible (q m : ℕ) :
    IsConstructible (nonzeroRVCoordinates (k := k) q m) := by
  unfold nonzeroRVCoordinates
  apply IsConstructible.iInter
  intro i
  have : TopologicalSpace.NoetherianSpace (Aff k (q + m)) := (Variety.aff (k := k) _).noetherianSpace
  exact isConstructible_of_isOpen_noetherian ((PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl)

omit [CharZero k] in
private theorem tuplePoint_nonzeroRVCoordinates {F : Type} [Field F] [Algebra k F] {q m : ℕ}
    (v : Fin q → F) (ξ : Fin m → F) :
    tuplePoint (k := k) (Fin.append v ξ) ∈ nonzeroRVCoordinates q m ↔ ∀ i, ξ i ≠ 0 := by
  simp [nonzeroRVCoordinates, tuplePoint, PrimeSpectrum.mem_zeroLocus, RingHom.mem_ker]

private def zeroJetCoeffMap (q p m : ℕ) :
    MvPolynomial (Fin (p + m)) k →ₐ[k] MvPolynomial (Fin (q + m)) k :=
  MvPolynomial.aeval (Fin.append (fun _ : Fin p => 0) (fun i : Fin m =>
    MvPolynomial.X (Fin.natAdd q i)))

omit [CharZero k] in
private theorem zeroJetCoeffMap_tuplePoint {F : Type} [Field F] [Algebra k F] {q p m : ℕ}
    (v : Fin q → F) (ξ : Fin m → F) :
    (Spec.map (CommRingCat.ofHom (zeroJetCoeffMap (k := k) q p m).toRingHom))
        (tuplePoint (k := k) (Fin.append v ξ)) =
      tuplePoint (k := k) (Fin.append (fun _ : Fin p => 0) ξ) := by
  rw [specMap_algHom_tuplePoint]
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [zeroJetCoeffMap, Fin.append_left]
  · simp [zeroJetCoeffMap, Fin.append_right]

namespace LaurentSetting

/-- **`E_F = F((t))` embedded in `M` over `K`**, for a field extension `F ⊇ k`: a setting for `F`
whose embedding restricts to the embedding of `K = k((t))`, with `K ⊆ E_F` as bases. -/
structure Ext (F : Type) [Field F] [CharZero F] [Algebra k F] where
  /-- the setting over `F` -/
  LF : LaurentSetting F M
  comp : ∀ a : LaurentSeries k, LF.ι (a.map (algebraMap k F)) = L.ι a
  base_le : L.S.base ≤ LF.S.base

variable {L}

/-- The setting of `K` itself, as an extension along `k = k`. -/
def Ext.self : L.Ext k := ⟨L, fun a => by congr 1, le_rfl⟩

/-- The Laurent setting over the algebraic closure extends the original setting. -/
def Ext.algebraicClosure : L.Ext (AlgebraicClosure k) :=
  ⟨L.algebraicClosureSetting, L.algebraicClosureSetting_comp, L.algebraicClosureSetting_base_le⟩

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- A Laurent field extension over the base identifies their uniformizers in the ambient field. -/
theorem Ext.t_eq {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F) : E.LF.t = L.t := by
  have hm : (laurentT k).map (algebraMap k F) = laurentT F := by
    change (HahnSeries.single (1 : ℤ) (1 : k)).map (algebraMap k F).toZeroHom = HahnSeries.single 1 1
    rw [HahnSeries.map_single]
    simp
  simpa only [LaurentSetting.t, hm] using E.comp (laurentT k)

/-- `F → 𝕂` through the residues of the constants of `E_F`. It extends `k → 𝕂`. -/
abbrev Ext.residueAlgebra {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F) :
    Algebra F (Res M) := E.LF.residueAlgebra

/-- The point of `VF^n × RV_∞^m` in `E_F` obtained by substituting
`x_i = ∑_{l ≤ j < N} z_{ij} t^j` and `r_i = ξ_i rv(t)^{γ_i}` (`γ_i = ∞` gives `r_i = ∞`). -/
def jetPoint {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F) {n m : ℕ} (l N : ℤ)
    (γ : Fin m → WithTop ℤ) (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin m → F) :
    DiamondIntegral.Section2.Mixed M n m :=
  (fun i => E.LF.ι (∑ j : Fin (N - l).toNat, HahnSeries.single (l + j) (z i j)),
   fun i => letI := E.residueAlgebra
     ⟨(E.LF.rvtPow (γ i) * residueRV (algebraMap F (Res M) (ξ i))).val,
       (E.LF.rvtPow (γ i) * residueRV (algebraMap F (Res M) (ξ i))).property⟩)

/-- The coordinates `(z, ξ)` as one tuple in `F^{n(N-l) + m}`. -/
def jetCoords {F : Type} {n m : ℕ} (l N : ℤ) (z : Fin n → Fin (N - l).toNat → F)
    (ξ : Fin m → F) : Fin (n * (N - l).toNat + m) → F :=
  Fin.append (fun i => z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) ξ

/-- Substitution of the valued-field jets in a polynomial over `k((t))` gives a Laurent series
whose coefficients are polynomials in the jet coordinates. -/
def jetPolynomial {n m : ℕ} (l N : ℤ) (P : MvPolynomial (Fin n) (LaurentSeries k)) :
    LaurentSeries (MvPolynomial (Fin (n * (N - l).toNat + m)) k) :=
  CoefficientLoci.laurentSubst l
    (fun i j => MvPolynomial.X (Fin.castAdd m (finProdFinEquiv (i, j)))) P

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- Specializing the coefficients of the substituted Laurent series and embedding it into the
ambient field gives the value of the original polynomial at the valued-field jets. -/
theorem eval_jetPolynomial {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    {n m : ℕ} (l N : ℤ) (γ : Fin m → WithTop ℤ) (z : Fin n → Fin (N - l).toNat → F)
    (ξ : Fin m → F) (P : MvPolynomial (Fin n) (LaurentSeries k)) :
    E.LF.ι (CoefficientLoci.mapLaurentCoeffs
      (MvPolynomial.aeval (jetCoords l N z ξ)).toRingHom (jetPolynomial l N P)) =
      MvPolynomial.eval₂ L.ι (jetPoint E l N γ z ξ).1 P := by
  rw [jetPolynomial, CoefficientLoci.mapLaurentCoeffs_laurentSubst, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext E.comp
  · funext i
    simp only [Function.comp_apply, jetPoint, MvPolynomial.aeval_X, jetCoords, Fin.append_left,
      Equiv.symm_apply_apply]

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- A polynomial over `k((t))` vanishes at the valued-field jets precisely on the order-infinity
locus of its Laurent series with polynomial coefficients. -/
theorem jetPolynomial_zero_iff {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    {n m : ℕ} (l N : ℤ) (γ : Fin m → WithTop ℤ) (z : Fin n → Fin (N - l).toNat → F)
    (ξ : Fin m → F) (P : MvPolynomial (Fin n) (LaurentSeries k)) :
    MvPolynomial.eval₂ L.ι (jetPoint E l N γ z ξ).1 P = 0 ↔
      tuplePoint (jetCoords l N z ξ) ∈ CoefficientLoci.laurentOrderLocus (jetPolynomial l N P) ⊤ := by
  rw [← eval_jetPolynomial, CoefficientLoci.tuplePoint_mem_laurentOrderLocus,
    HahnSeries.orderTop_eq_top, map_eq_zero]

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- Residues of constants along a Laurent field extension restrict to residues of constants
from the base field. -/
theorem Ext.residueHom_comp {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (c : k) : E.LF.residueHom (algebraMap k F c) = L.residueHom c := by
  let O := (Values.presentationValuation (M := M)).valuationSubring
  change IsLocalRing.residue O
      ⟨E.LF.ι (HahnSeries.C (algebraMap k F c)), E.LF.const_mem_valuationSubring _⟩ =
    IsLocalRing.residue O ⟨L.ι (HahnSeries.C c), L.const_mem_valuationSubring c⟩
  congr 1
  apply Subtype.ext
  change E.LF.ι (HahnSeries.C (algebraMap k F c)) = L.ι (HahnSeries.C c)
  rw [← HahnSeries.map_C c (algebraMap k F)]
  exact E.comp (HahnSeries.C c)

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- The residue field is a scalar tower over the base field and the field defining the
extension of Laurent series. -/
theorem Ext.residueAlgebra_isScalarTower {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) :
    letI := L.residueAlgebra
    letI := E.residueAlgebra
    IsScalarTower k F (Res M) := by
  let := L.residueAlgebra
  let := E.residueAlgebra
  exact IsScalarTower.of_algebraMap_eq (fun c => (E.residueHom_comp c).symm)

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- On a finite order stratum of the substituted polynomial, its RV value is determined by
that order and by the corresponding polynomial coefficient. -/
theorem jetPolynomial_rv {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    {n m : ℕ} (l N : ℤ) (γ : Fin m → WithTop ℤ) (z : Fin n → Fin (N - l).toNat → F)
    (ξ : Fin m → F) (P : MvPolynomial (Fin n) (LaurentSeries k)) (j : ℤ)
    (hj : tuplePoint (jetCoords l N z ξ) ∈ CoefficientLoci.laurentOrderLocus (jetPolynomial l N P) j) :
    CanonicalRV.encodedRv (MvPolynomial.eval₂ L.ι (jetPoint E l N γ z ξ).1 P) =
      CanonicalRV.encodedRv E.LF.t ^ j *
        residueRV (E.LF.residueHom (MvPolynomial.aeval (jetCoords l N z ξ) ((jetPolynomial l N P).coeff j))) := by
  let a := CoefficientLoci.mapLaurentCoeffs
    (MvPolynomial.aeval (jetCoords l N z ξ)).toRingHom (jetPolynomial l N P)
  have ho : a.orderTop = j := (CoefficientLoci.tuplePoint_mem_laurentOrderLocus _ _ _).mp hj
  have hc : a.coeff j ≠ 0 := HahnSeries.coeff_orderTop_ne ho
  have ha : a ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hc
  have hord : a.order = j := WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero ha).trans ho)
  have hl : a.leadingCoeff =
      MvPolynomial.aeval (jetCoords l N z ξ) ((jetPolynomial l N P).coeff j) :=
    CoefficientLoci.leadingCoeff_of_mem_laurentOrderLocus _ _ _ hj
  rw [← eval_jetPolynomial]
  change CanonicalRV.encodedRv (E.LF.ι a) = _
  rw [CoefficientLoci.encodedRv_laurentLeadingMonomial E.LF.ι
    E.LF.ambientValuation_t_lt_one E.LF.val_ι a ha, hord, hl]
  exact CoefficientLoci.encodedRv_laurentSingle E.LF.ι j _
    (E.LF.ambientValuation_const hc)

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- Substituting polynomial residues into an RV-definable set at fixed scales from the base
produces a constructible set over the coefficient field. -/
theorem exists_scaledPolynomial_locus {q m : ℕ}
    (A : DefSet (rawRVSpace (M := M) m) (L.S.base : Set M))
    (s : Fin m → CanonicalRV.RVSort M) (hs : ∀ i, (s i).val ∈ L.S.base)
    (p : Fin m → MvPolynomial (Fin q) k) :
    ∃ Z : Set (Aff k q), IsConstructible Z ∧
      ∀ (F : Type) [Field F] [CharZero F] [Algebra k F] (E : L.Ext F) (x : Fin q → F),
        tuplePoint x ∈ Z ↔ (fun i => s i * residueRV (E.LF.residueHom (MvPolynomial.aeval x (p i)))) ∈ A.carrier := by
  let B := L.S.base
  let C := residueParameterField B
  let := L.residueAlgebra
  let Y : Set (Fin m → Res M) := {x | (fun i => s i * residueRV (x i)) ∈ A.carrier}
  have hy := Scoped.residue_pullback_definable L.hc B C le_rfl
    (A.extend Set.subset_union_left) s (fun i => extendedCoefficients_base B C (hs i))
  have hk : KDef k Y := by
    unfold KDef
    rw [← L.setup_residueField]
    exact hy
  obtain ⟨W, hW, hpt⟩ := kdef_constructible (k := k) Y hk
  let g : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin q) k := MvPolynomial.aeval p
  refine ⟨Spec.map (CommRingCat.ofHom g.toRingHom) ⁻¹' W, isConstructible_preimage_specMap _ hW, ?_⟩
  intro F _ _ _ E x
  let := E.residueAlgebra
  let := E.residueAlgebra_isScalarTower
  let f : F →ₐ[k] Res M := IsScalarTower.toAlgHom k F (Res M)
  have htuple (v : Fin m → F) : tuplePoint (k := k) (fun i => f (v i)) = tuplePoint (k := k) v := by
    apply PrimeSpectrum.ext
    ext a
    change MvPolynomial.aeval (fun i => f (v i)) a = 0 ↔ MvPolynomial.aeval v a = 0
    rw [← MvPolynomial.comp_aeval_apply (f := v) f a, map_eq_zero]
  change (Spec.map (CommRingCat.ofHom g.toRingHom)) (tuplePoint x) ∈ W ↔ _
  rw [specMap_algHom_tuplePoint]
  simp only [g, MvPolynomial.aeval_X]
  rw [← htuple (fun i => MvPolynomial.aeval x (p i)), ← hpt]
  rfl

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem scaledUniformizer_mem (j : ℤ) : ((CanonicalRV.encodedRv L.t) ^ j).val ∈ L.S.base := by
  change (RVOperations.rvHom L.t ^ j).val ∈ L.S.base
  rw [← map_zpow₀]
  change iRv (L.t ^ j).val ∈ L.S.base
  apply L.S.base.fun_mem Fn.rvMap ![(L.t ^ j).val]
  intro i
  rw [Fin.eq_zero i]
  exact (L.base_vf _).mpr ⟨(laurentT k) ^ j, map_zpow₀ L.ι _ _⟩

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- A definable condition on RV classes of jet polynomials and on residue coordinates at named
scales has one constructible coefficient locus over the base field. -/
theorem exists_jetPolynomialRV_locus {d n m : ℕ}
    (A : DefSet (rawRVSpace (M := M) (d + m)) (L.S.base : Set M))
    (P : Fin d → MvPolynomial (Fin n) (LaurentSeries k)) (l N : ℤ)
    (s : Fin m → CanonicalRV.RVSort M) (hs : ∀ i, (s i).val ∈ L.S.base) :
    ∃ Z : Set (Aff k (n * (N - l).toNat + m)), IsConstructible Z ∧
      ∀ (F : Type) [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
        (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin m → F),
        Fin.append
            (fun i => CanonicalRV.encodedRv (MvPolynomial.eval₂ L.ι (jetPoint E l N (fun _ => ⊤) z ξ).1 (P i)))
            (fun i => s i * residueRV (E.LF.residueHom (ξ i))) ∈ A.carrier ↔
          tuplePoint (jetCoords l N z ξ) ∈ Z := by
  classical
  let a (i : Fin d) := jetPolynomial (m := m) l N (P i)
  choose S hS hfiniteOrder using fun i => CoefficientLoci.exists_finite_laurentOrders (a i)
  let Orders := Set.pi Set.univ S
  have hOrders : Orders.Finite := Set.Finite.pi hS
  let _ : Fintype Orders := hOrders.fintype
  let scales (e : Orders) : Fin (d + m) → CanonicalRV.RVSort M := Fin.append
    (fun i => (e.val i).recTopCoe 0 (fun j => (CanonicalRV.encodedRv L.t) ^ j)) s
  let coeffs (e : Orders) : Fin (d + m) → MvPolynomial (Fin (n * (N - l).toNat + m)) k := Fin.append
    (fun i => (e.val i).recTopCoe 0 (a i).coeff)
    (fun i => MvPolynomial.X (Fin.natAdd (n * (N - l).toNat) i))
  have hscale (e : Orders) (i : Fin (d + m)) : (scales e i).val ∈ L.S.base := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [scales, Fin.append_left]
      cases e.val j using WithTop.recTopCoe with
      | top =>
        change (0 : CanonicalRV.RVSort M).val ∈ L.S.base
        rw [RVOperations.zero_val]
        exact SubstructureRVGroup.rvZero_mem L.S.base
      | coe j => exact scaledUniformizer_mem (L := L) j
    · simpa only [scales, Fin.append_right] using hs j
  choose T hT hTspec using fun e : Orders => exists_scaledPolynomial_locus A (scales e) (hscale e) (coeffs e)
  let Z (e : Orders) := T e ∩ ⋂ i : Fin d, CoefficientLoci.laurentOrderLocus (a i) (e.val i)
  have hZ (e : Orders) : IsConstructible (Z e) :=
    (hT e).inter (IsConstructible.iInter (fun i => CoefficientLoci.isConstructible_laurentOrderLocus _ _))
  refine ⟨⋃ e, Z e, IsConstructible.iUnion hZ, ?_⟩
  intro F _ _ _ E z ξ
  let v := jetCoords l N z ξ
  let rv := Fin.append
    (fun i => CanonicalRV.encodedRv (MvPolynomial.eval₂ L.ι (jetPoint E l N (fun _ => ⊤) z ξ).1 (P i)))
    (fun i => s i * residueRV (E.LF.residueHom (ξ i)))
  have heval (e : Orders)
      (he : ∀ i, tuplePoint v ∈ CoefficientLoci.laurentOrderLocus (a i) (e.val i)) :
      (fun i => scales e i * residueRV (E.LF.residueHom (MvPolynomial.aeval v (coeffs e i)))) = rv := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [scales, coeffs, rv, Fin.append_left]
      have hj := he j
      cases horder : e.val j using WithTop.recTopCoe with
      | top =>
        rw [horder] at hj
        have hz := (jetPolynomial_zero_iff E l N (fun _ => ⊤) z ξ (P j)).mpr hj
        rw [hz]
        change (0 : CanonicalRV.RVSort M) * _ = RVOperations.rvHom 0
        rw [zero_mul, map_zero]
      | coe j' =>
        rw [horder] at hj
        rw [jetPolynomial_rv E l N (fun _ => ⊤) z ξ (P j) j' hj, E.t_eq]
        rfl
    · simp only [scales, coeffs, rv, Fin.append_right, MvPolynomial.aeval_X, v, jetCoords]
  change rv ∈ A.carrier ↔ tuplePoint v ∈ ⋃ e, Z e
  constructor
  · intro h
    let ord (i : Fin d) := (CoefficientLoci.mapLaurentCoeffs (MvPolynomial.aeval v).toRingHom (a i)).orderTop
    let e : Orders := ⟨ord, fun i _ => hfiniteOrder i F v⟩
    have he (i) : tuplePoint v ∈ CoefficientLoci.laurentOrderLocus (a i) (e.val i) :=
      (CoefficientLoci.tuplePoint_mem_laurentOrderLocus _ _ _).mpr rfl
    refine Set.mem_iUnion.mpr ⟨e, (hTspec e F E v).mpr ?_, Set.mem_iInter.mpr he⟩
    rw [heval e he]
    exact h
  · rintro h
    obtain ⟨e, hT', horder⟩ := Set.mem_iUnion.mp h
    have h := (hTspec e F E v).mp hT'
    rwa [heval e (Set.mem_iInter.mp horder)] at h

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- A mixed definable set has a uniform constructible jet locus when its RV scales are named
in the Laurent base and agree with the scales used in every extension. -/
theorem exists_jetLocus_of_rvScales {n m : ℕ}
    (A : DefSet (rawMixedSpace (M := M) n m) (L.S.base : Set M)) (l N : ℤ)
    (γ : Fin m → WithTop ℤ) (s : Fin m → CanonicalRV.RVSort M)
    (hs : ∀ i, (s i).val ∈ L.S.base)
    (hscale : ∀ (F : Type) [Field F] [CharZero F] [Algebra k F] (E : L.Ext F) (i : Fin m),
      E.LF.rvtPow (γ i) = s i) :
    ∃ Z : Set (Aff k (n * (N - l).toNat + m)), IsConstructible Z ∧
      ∀ (F : Type) [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
        (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin m → F),
        jetPoint E l N γ z ξ ∈ A.carrier ↔ tuplePoint (jetCoords l N z ξ) ∈ Z := by
  obtain ⟨d, P, V, hV, hA⟩ := exists_polynomial_rv_pullback L A
  let R := rawRVSpace (M := M) (d + m)
  let e : Fin d ⊕ Fin m ≃ Fin (d + m) := finSumFinEquiv
  let U : Set R.Carrier := {r | rvValues r ∘ e ∈ V}
  have hr : (L.S.base : Set M).Definable LRV (R.preimage U) := by
    have hd := R.domain_definable.mono (Set.empty_subset (L.S.base : Set M))
    have hV' := hV.preimage_comp (e : Fin d ⊕ Fin m → Fin (d + m))
    convert hd.inter hV' using 1
    ext x
    constructor
    · rintro ⟨hx, h⟩
      have he : rvValues (R.decode ⟨x, hx⟩) = x := Classical.choose_spec hx
      change rvValues (R.decode ⟨x, hx⟩) ∘ e ∈ V at h
      refine ⟨hx, ?_⟩
      change x ∘ e ∈ V
      rwa [he] at h
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      have he : rvValues (R.decode ⟨x, hx⟩) = x := Classical.choose_spec hx
      change rvValues (R.decode ⟨x, hx⟩) ∘ e ∈ V
      rw [he]
      exact h
  let B : DefSet R (L.S.base : Set M) := ⟨U, hr⟩
  obtain ⟨Z, hZ, hspec⟩ := exists_jetPolynomialRV_locus B P l N s hs
  refine ⟨Z, hZ, fun F _ _ _ E z ξ => ?_⟩
  rw [← hspec F E z ξ, hA]
  change _ ∈ V ↔ _ ∈ V
  apply iff_of_eq
  apply congrArg (fun w => w ∈ V)
  funext i
  cases i with
  | inl j =>
    simp only [Sum.elim_inl, Function.comp_apply, e, finSumFinEquiv_apply_left, rvValues,
      Fin.append_left]
    rfl
  | inr j =>
    simp only [Sum.elim_inr, Function.comp_apply, e, finSumFinEquiv_apply_right, rvValues,
      Fin.append_right]
    change (E.LF.rvtPow (γ j) * residueRV (E.LF.residueHom (ξ j))).val =
      (s j * residueRV (E.LF.residueHom (ξ j))).val
    rw [hscale F E j]


omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- The coefficient-locus theorem for finite RV valuations follows from the normalization of
integer powers of the uniformizer in the RV sort. -/
theorem lemma_4_8_2_of_rvtPow_eq {n m : ℕ}
    (A : DefSet (rawMixedSpace (M := M) n m) (L.S.base : Set M)) (l N : ℤ) (γ : Fin m → ℤ)
    (hpow : ∀ (F : Type) [Field F] [CharZero F] [Algebra k F] (E : L.Ext F) (j : ℤ),
      E.LF.rvtPow (j : WithTop ℤ) = CanonicalRV.encodedRv E.LF.t ^ j) :
    ∃ Z : Set (Aff k (n * (N - l).toNat + m)), IsConstructible Z ∧
      ∀ (F : Type) [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
        (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin m → F),
        jetPoint E l N (fun i => (γ i : WithTop ℤ)) z ξ ∈ A.carrier ↔
          tuplePoint (jetCoords l N z ξ) ∈ Z := by
  let s (i : Fin m) := CanonicalRV.encodedRv L.t ^ γ i
  refine exists_jetLocus_of_rvScales A l N (fun i => (γ i : WithTop ℤ)) s
    (fun i => scaledUniformizer_mem (L := L) (γ i)) ?_
  intro F _ _ _ E i
  simpa only [s, E.t_eq] using hpow F E (γ i)

/-- **Lemma 4.8 (2) (coefficient loci).** Let `A ⊆ VF^n × RV_∞^m` be definable over `K`, `l < N` and
`γ ∈ ℤ^m`. The set of `(z, ξ)`, `ξ_i ≠ 0`, at which the substituted point lies in `A` is the set of
points of a constructible set `Z` over `k`, and the same `Z` describes these points in `E_F` for every
field `F ⊇ k` and every embedding of `E_F` over `K`. -/
theorem lemma_4_8_2 {n m : ℕ} (A : DefSet (rawMixedSpace (M := M) n m) (L.S.base : Set M))
    (l N : ℤ) (hlN : l < N) (γ : Fin m → ℤ) :
    ∃ Z : Set (Aff k (n * (N - l).toNat + m)), IsConstructible Z ∧
      ∀ (F : Type) [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
        (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin m → F), (∀ i, ξ i ≠ 0) →
        (jetPoint E l N (fun i => (γ i : WithTop ℤ)) z ξ ∈ A.carrier ↔
          tuplePoint (k := k) (jetCoords l N z ξ) ∈ Z) := by
  obtain ⟨Z, hZ, hspec⟩ := lemma_4_8_2_of_rvtPow_eq A l N γ
    (fun F _ _ _ E j => by rfl)
  exact ⟨Z, hZ, fun F _ _ _ E z ξ _ => hspec F E z ξ⟩

variable (L)

section Cutoffs

open DiamondIntegral.Section2 FourierSection2 SpecializingHK.PaperI.Section3

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem one_lt_vt_cl : (1 : Γ M) < L.vt := by
  apply lt_of_not_ge
  intro h
  have h' : Values.vfValueHom L.t ≤ Values.vfValueHom (1 : VF M) :=
    (show L.vt.val ≤ (1 : Γ M).val from h).trans_eq
      (Values.gamma_val_one.trans Values.vf_value_one.symm)
  have hp := (Values.vf_pred_iff_gamma_le (1 : VF M) L.t).mpr h'
  have hval := (Values.presentation_compatible (1 : VF M) L.t).mp hp
  change ambientValuation (1 : VF M) ≤ ambientValuation L.t at hval
  rw [map_one] at hval
  exact L.ambientValuation_t_lt_one.not_ge hval

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem powers_bound_named_value {γ : Γ M}
    (hγ : (L.S.base : Set M).Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {γ}}) :
    ∃ l N : ℤ, L.vt ^ l < γ ∧ γ < L.vt ^ N := by
  have hcode : DiamondIntegral.Section2.GammaStable.codeSet ({fun _ => γ} : Set (Fin 1 → Γ M)) =
      {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {γ}} := by
    ext z
    constructor
    · rintro ⟨hz, hval⟩
      refine ⟨(hz 0).1, (hz 0).2, ?_⟩
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      exact (DiamondIntegral.Section2.GammaStable.decode_val hz 0).symm.trans
        (congrArg Subtype.val (congrFun (Set.mem_singleton_iff.mp hval) 0))
    · rintro ⟨hz, hz0, hval⟩
      have hp : GammaSyntax.Proper z := fun i => by
        rw [Fin.eq_zero i]
        exact ⟨hz, hz0⟩
      refine ⟨hp, Set.mem_singleton_iff.mpr (funext fun i => ?_)⟩
      rw [Fin.eq_zero i]
      apply Subtype.ext
      exact (DiamondIntegral.Section2.GammaStable.decode_val hp 0).trans
        (congrArg Subtype.val (Set.mem_singleton_iff.mp hval))
  have hγmem := mem_divisibleHull_of_definable L.hc L.S L.S.base γ (by rwa [hcode])
  rw [L.setup_divisibleHull] at hγmem
  obtain ⟨r, s, hs, hγpow⟩ := hγmem
  let l : ℤ := min r 0 - 1
  let N : ℤ := max r 0 + 1
  have hs' : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hl0 : l ≤ 0 := by dsimp [l]; omega
  have hN0 : 0 ≤ N := by dsimp [N]; omega
  have hlr : l < r := by dsimp [l]; omega
  have hrN : r < N := by dsimp [N]; omega
  have hl : l * (s : ℤ) < r := by
    apply lt_of_le_of_lt _ hlr
    simpa only [mul_one] using mul_le_mul_of_nonpos_left hs' hl0
  have hN : r < N * (s : ℤ) := by
    apply hrN.trans_le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs' hN0
  refine ⟨l, N, (pow_left_strictMono hs.ne').lt_iff_lt.mp ?_,
    (pow_left_strictMono hs.ne').lt_iff_lt.mp ?_⟩
  · rw [hγpow, ← zpow_natCast, ← zpow_mul]
    exact zpow_lt_zpow_right (one_lt_vt_cl L) hl
  · rw [hγpow, ← zpow_natCast, ← zpow_mul]
    exact zpow_lt_zpow_right (one_lt_vt_cl L) hN

/-- `N` is a **cutoff** (with lower bound `l`) for an object `𝐀` of `μVF^⋄[n]` over `K`: the
`VF`-coordinates of the points of `A` have valuation at least `l`, and for fixed `RV`-coordinates
membership in `A` and the value of the form are unchanged by adding elements of `t^N 𝒪^n`. -/
def IsCutoff {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (l N : ℤ) : Prop :=
  l < N ∧
  (∀ p ∈ A.carrier.carrier, ∀ i, (L.vt ^ l).val ≤ DiamondIntegral.Section2.vfValue (p.1 i)) ∧
  ∀ (x y : Fin n → DiamondIntegral.Section2.VF M) (s : Fin A.labels → DiamondIntegral.Section2.RVInfinity M),
    (∀ i, (L.vt ^ N).val ≤ DiamondIntegral.Section2.vfValue (y i)) →
    (((x, s) ∈ A.carrier.carrier ↔ (x + y, s) ∈ A.carrier.carrier) ∧
      ∀ (hx : (x, s) ∈ A.carrier.carrier) (hxy : (x + y, s) ∈ A.carrier.carrier),
        gammaMapValue A.form ⟨(x, s), hx⟩ = gammaMapValue A.form ⟨(x + y, s), hxy⟩)

/-- **Cutoffs exist** (the paper, before Proposition 4.9; Forey–Yin, Definition 6.2 and Lemma 2.41,
and the proof of Corollary 6.23 for the levels of the form). If `N` is a cutoff, so is every
`N' ≥ N`, and with every `l' ≤ l`. -/
theorem exists_cutoff {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) :
    ∃ l N : ℤ, L.IsCutoff A l N := by
  let f := gammaFormExtension A.form
  have hlevel (s : Fin A.labels → RVInfinity M) (γ : Γ M) :
      IsOpen {x : Fin n → VF M | (x, s) ∈ A.carrier.carrier ∧ f (x, s) = γ} := by
    have he : {x : Fin n → VF M | (x, s) ∈ A.carrier.carrier ∧ f (x, s) = γ} =
        vfFibre (A.levelSet γ) s := by
      ext x
      constructor
      · rintro ⟨hx, hγ⟩
        refine ⟨hx, ?_⟩
        exact (gammaFormExtension_at A.form ⟨(x, s), hx⟩).symm.trans hγ
      · rintro ⟨hx, hγ⟩
        exact ⟨hx, (gammaFormExtension_at A.form ⟨(x, s), hx⟩).trans hγ⟩
    rw [he]
    exact ((A.levelSet_geometry γ).clopen_fibres modelValued_compatible s).isOpen
  obtain ⟨δ, hδ, _, hA, hform⟩ := gamma_form_all_levels_uniform_invariant
    L.S.model00 L.hc DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
    L.S.uncountable L.S.saturated modelValued_compatible L.S.small L.S.nontrivialDefinableGamma
    A.proper f (gammaFormExtension_graph_definable A.form) hlevel
  obtain ⟨b, hb, hbA⟩ := FourierSection2.Bounded.exists_named_lower_bound
    L.hc L.S.model00 A (FourierSection2.Bounded.gammaNamed_one L.hc _)
  obtain ⟨l, _, hl, _⟩ := powers_bound_named_value L hb
  obtain ⟨_, N, _, hN⟩ := powers_bound_named_value L hδ
  let N' := max N (l + 1)
  have hN' : δ < L.vt ^ N' :=
    hN.trans_le (zpow_le_zpow_right (one_lt_vt_cl L).le (le_max_left _ _))
  refine ⟨l, N', ?_, fun p hp i => ?_, fun x y s hy => ?_⟩
  · exact (Int.lt_add_one_iff.mpr le_rfl).trans_le (le_max_right _ _)
  · exact (show (L.vt ^ l).val ≤ b.val from hl.le).trans (hbA p hp i)
  · have hclose : DiamondIntegral.Section6.Congruent (fun _ => δ) x (x + y) := by
      apply DiamondIntegral.Section6.Congruent.symm
      intro i
      change δ.val < vfValue ((x i + y i) - x i)
      rw [add_sub_cancel_left]
      exact (show δ.val < (L.vt ^ N').val from hN').trans_le (hy i)
    refine ⟨hA s x (x + y) hclose, fun hx hxy => ?_⟩
    have hs : x ∈ vfFibre {p | p ∈ A.carrier.carrier ∧ f p = f (x, s)} s := ⟨hx, rfl⟩
    have hs' := (hform (f (x, s)) s x (x + y) hclose).mp hs
    have hEq : f (x + y, s) = f (x, s) := hs'.2
    exact (gammaFormExtension_at A.form ⟨(x, s), hx⟩).symm.trans
      (hEq.symm.trans (gammaFormExtension_at A.form ⟨(x + y, s), hxy⟩))

theorem IsCutoff.mono {n : ℕ} {A : DiamondCategory.VFObject (L.S.base : Set M) n} {l N l' N' : ℤ}
    (h : L.IsCutoff A l N) (hl : l' ≤ l) (hN : N ≤ N') : L.IsCutoff A l' N' := by
  refine ⟨hl.trans_lt (h.1.trans_le hN), fun p hp i => ?_, fun x y s hy => ?_⟩
  · exact (show (L.vt ^ l').val ≤ (L.vt ^ l).val from
      zpow_le_zpow_right (one_lt_vt_cl L).le hl).trans (h.2.1 p hp i)
  · exact h.2.2 x y s (fun i =>
      (show (L.vt ^ N).val ≤ (L.vt ^ N').val from
        zpow_le_zpow_right (one_lt_vt_cl L).le hN).trans (hy i))

end Cutoffs

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem Ext.vt_eq {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) : E.LF.vt = L.vt := by
  have ht := E.t_eq
  unfold LaurentSetting.vt
  generalize E.LF.t_ne_zero = hF
  generalize L.t_ne_zero = hk
  congr

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem Ext.ratValue_eq {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) (r : ℚ) : E.LF.ratValue r = L.ratValue r := by
  apply (pow_left_strictMono (Nat.ne_of_gt r.den_pos)).injective
  change E.LF.ratValue r ^ r.den = L.ratValue r ^ r.den
  rw [E.LF.ratValue_spec, L.ratValue_spec, E.vt_eq]

private def coeffLevel {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    (r : ℚ) : DefSet (rawMixedSpace (M := M) n A.labels) (L.S.base : Set M) := by
  refine ⟨A.levelSet (L.ratValue r), ?_⟩
  have h := A.form.definable_preimage (gamma_named_singleton _ (L.gammaNamed_ratValue r))
  convert h using 1
  ext p
  constructor
  · rintro ⟨hp, hv⟩
    exact ⟨⟨p, hp⟩, rfl, hv⟩
  · rintro ⟨u, rfl, hu⟩
    exact ⟨u.property, hu⟩

/-- The coefficient locus of `𝐀` at the valuation tuple `γ` and the value `r` exists: a constructible
set over `k` whose points over every field `F ⊇ k` are the `(z, ξ)` with `jetPoint (z, ξ) ∈ A` and
`ω = r` there (`ξ_i ≠ 0` where `γ_i ≠ ∞`, `ξ_i = 0` where `γ_i = ∞`) (Lemma 4.8 (2)). -/
theorem exists_coeffSet {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (l N : ℤ)
    (γ : Fin A.labels → WithTop ℤ) (r : ℚ) :
    ∃ Z : Set (Aff k (n * (N - l).toNat + A.labels)), IsConstructible Z ∧
      ∀ (F : Type) [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
        (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin A.labels → F),
        (tuplePoint (k := k) (jetCoords l N z ξ) ∈ Z ↔
          (∀ i, γ i ≠ ⊤ → ξ i ≠ 0) ∧ (∀ i, γ i = ⊤ → ξ i = 0) ∧
            ∃ h : jetPoint E l N γ z ξ ∈ A.carrier.carrier,
              gammaMapValue A.form ⟨_, h⟩ = E.LF.ratValue r) := by
  classical
  by_cases htop : ∃ i, γ i = ⊤
  · refine ⟨∅, IsConstructible.empty, ?_⟩
    intro F _ _ _ E z ξ
    simp only [Set.mem_empty_iff_false, false_iff]
    rintro ⟨_, hξ, h, _⟩
    obtain ⟨i, hi⟩ := htop
    obtain ⟨δ, hδ⟩ := A.proper.rvBounded
    have hz : (jetPoint E l N γ z ξ).2 i = (0 : CanonicalRV.RVSort M) := by
      apply Subtype.ext
      simp only [jetPoint, hξ i hi, map_zero, residueRV_zero, mul_zero]
    have hbound := (hδ _ h i).2
    rw [hz, RVOperations.vrv_zero, ← Values.infinity_eq_zero] at hbound
    exact δ.property (le_antisymm (Values.le_infinity _) hbound)
  have hγ (i : Fin A.labels) : γ i ≠ ⊤ := fun hi => htop ⟨i, hi⟩
  let d (i : Fin A.labels) : ℤ := (γ i).untop (hγ i)
  have hd : (fun i => (d i : WithTop ℤ)) = γ := by
    funext i
    exact WithTop.coe_untop (γ i) (hγ i)
  let D := coeffLevel L A r
  have hD {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
      (p : DiamondIntegral.Section2.Mixed M n A.labels) :
      p ∈ D.carrier ↔ ∃ h : p ∈ A.carrier.carrier,
        gammaMapValue A.form ⟨p, h⟩ = E.LF.ratValue r := by
    rw [E.ratValue_eq]
    rfl
  by_cases hlN : l < N
  · obtain ⟨Z, hZ, hspec⟩ := lemma_4_8_2 D l N hlN d
    refine ⟨Z ∩ nonzeroRVCoordinates _ _, hZ.inter (nonzeroRVCoordinates_constructible _ _), ?_⟩
    intro F _ _ _ E z ξ
    have hcondition : tuplePoint (k := k) (jetCoords l N z ξ) ∈
        nonzeroRVCoordinates (n * (N - l).toNat) A.labels ↔ ∀ i, ξ i ≠ 0 :=
      tuplePoint_nonzeroRVCoordinates _ _
    simp only [Set.mem_inter_iff, hcondition, hγ,
      false_implies, implies_true, true_and]
    constructor
    · rintro ⟨hZ', hξ⟩
      have hp := (hspec F E z ξ hξ).mpr hZ'
      rw [hd] at hp
      exact ⟨fun i _ => hξ i, (hD E _).mp hp⟩
    · rintro ⟨hξ, hp⟩
      refine ⟨(hspec F E z ξ (fun i => hξ i (hγ i))).mp ?_, fun i => hξ i (hγ i)⟩
      rw [hd]
      exact (hD E _).mpr hp
  · obtain ⟨Z, hZ, hspec⟩ := lemma_4_8_2 D l (l + 1) (by omega) d
    let g := zeroJetCoeffMap (k := k) (n * (N - l).toNat) (n * (l + 1 - l).toNat) A.labels
    refine ⟨(Spec.map (CommRingCat.ofHom g.toRingHom)) ⁻¹' Z ∩ nonzeroRVCoordinates _ _,
      (isConstructible_preimage_specMap g.toRingHom hZ).inter (nonzeroRVCoordinates_constructible _ _), ?_⟩
    intro F _ _ _ E z ξ
    have hcondition : tuplePoint (k := k) (jetCoords l N z ξ) ∈
        nonzeroRVCoordinates (n * (N - l).toNat) A.labels ↔ ∀ i, ξ i ≠ 0 :=
      tuplePoint_nonzeroRVCoordinates _ _
    let z₀ : Fin n → Fin (l + 1 - l).toNat → F := fun _ _ => 0
    have hpoint : jetPoint E l N γ z ξ = jetPoint E l (l + 1) γ z₀ ξ := by
      refine Prod.ext ?_ ?_
      · funext i
        have hlen : (N - l).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
        have : IsEmpty (Fin (N - l).toNat) := ⟨fun j => by have hj := j.isLt; omega⟩
        simp [jetPoint, z₀]
      · rfl
    have hpull : (Spec.map (CommRingCat.ofHom g.toRingHom)) (tuplePoint (k := k) (jetCoords l N z ξ)) =
        tuplePoint (k := k) (jetCoords l (l + 1) z₀ ξ) :=
      zeroJetCoeffMap_tuplePoint _ _
    simp only [Set.mem_inter_iff, Set.mem_preimage, hpull, hcondition, hpoint, hγ,
       false_implies, implies_true, true_and]
    constructor
    · rintro ⟨hZ', hξ⟩
      have hp := (hspec F E z₀ ξ hξ).mpr hZ'
      rw [hd] at hp
      exact ⟨fun i _ => hξ i, (hD E _).mp hp⟩
    · rintro ⟨hξ, hp⟩
      refine ⟨(hspec F E z₀ ξ (fun i => hξ i (hγ i))).mp ?_, fun i => hξ i (hγ i)⟩
      rw [hd]
      exact (hD E _).mpr hp

/-- **The coefficient locus `D_{N,r}(𝐀)` at the valuation tuple `γ`** of the `RV`-coordinates. -/
def coeffSet {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (l N : ℤ)
    (γ : Fin A.labels → WithTop ℤ) (r : ℚ) : Set (Aff k (n * (N - l).toNat + A.labels)) :=
  Classical.choose (L.exists_coeffSet A l N γ r)

theorem coeffSet_spec {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (l N : ℤ)
    (γ : Fin A.labels → WithTop ℤ) (r : ℚ) :
    IsConstructible (L.coeffSet A l N γ r) ∧
      ∀ (F : Type) [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
        (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin A.labels → F),
        (tuplePoint (k := k) (jetCoords l N z ξ) ∈ L.coeffSet A l N γ r ↔
          (∀ i, γ i ≠ ⊤ → ξ i ≠ 0) ∧ (∀ i, γ i = ⊤ → ξ i = 0) ∧
            ∃ h : jetPoint E l N γ z ξ ∈ A.carrier.carrier,
              gammaMapValue A.form ⟨_, h⟩ = E.LF.ratValue r) :=
  Classical.choose_spec (L.exists_coeffSet A l N γ r)

/-- The coefficient locus as a constructible set over `k`. -/
def coeffLocus {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (l N : ℤ)
    (γ : Fin A.labels → WithTop ℤ) (r : ℚ) : ConsSet k :=
  ⟨_, L.coeffSet A l N γ r, (L.coeffSet_spec A l N γ r).1⟩

/-- A coefficient locus is nonempty precisely when it has a jet representative over Laurent
series with coefficients in the algebraic closure of `k`. -/
theorem coeffLocus_nonempty_iff {n : ℕ}
    (A : DiamondCategory.VFObject (L.S.base : Set M) n) (l N : ℤ)
    (γ : Fin A.labels → WithTop ℤ) (r : ℚ) :
    let E := Ext.algebraicClosure (L := L)
    (L.coeffLocus A l N γ r).carrier.Nonempty ↔
      ∃ (z : Fin n → Fin (N - l).toNat → AlgebraicClosure k) (ξ : Fin A.labels → AlgebraicClosure k),
        (∀ i, γ i ≠ ⊤ → ξ i ≠ 0) ∧ (∀ i, γ i = ⊤ → ξ i = 0) ∧
          ∃ h : jetPoint E l N γ z ξ ∈ A.carrier.carrier,
            gammaMapValue A.form ⟨_, h⟩ = E.LF.ratValue r := by
  intro E
  change (L.coeffSet A l N γ r).Nonempty ↔ _
  constructor
  · intro hZ
    obtain ⟨f, hf⟩ := constructible_point (k := k) (𝕂 := AlgebraicClosure k)
      (L.coeffSet A l N γ r) (L.coeffSet_spec A l N γ r).1 hZ
    let v (i : Fin (n * (N - l).toNat + A.labels)) := f (MvPolynomial.X i)
    let z (i : Fin n) (j : Fin (N - l).toNat) :=
      v (Fin.castAdd A.labels (finProdFinEquiv (i, j)))
    let ξ (i : Fin A.labels) := v (Fin.natAdd (n * (N - l).toNat) i)
    have hv : jetCoords l N z ξ = v := by
      simpa only [jetCoords, z, ξ, Prod.eta, Equiv.apply_symm_apply] using
        (Fin.append_castAdd_natAdd (f := v))
    exact ⟨z, ξ, ((L.coeffSet_spec A l N γ r).2 (AlgebraicClosure k) E z ξ).mp
      (by simpa only [hv, v, tuplePoint_algHom] using hf)⟩
  · rintro ⟨z, ξ, h⟩
    exact ⟨_, ((L.coeffSet_spec A l N γ r).2 (AlgebraicClosure k) E z ξ).mpr h⟩

section FiniteRVProjection

open DiamondIntegral.Section2 DiamondIntegral.Section4
open RVBoundedCharts RVMeasuredCharts
open SpecialTransformations.Section3.GammaParameters

variable {L}

private def rvProjectionDomain {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) :
    Set (Fin A.labels → M) :=
  (fun a : Fin n ⊕ Fin A.labels → M => a ∘ Sum.inr) '' (rawMixedSpace n A.labels).preimage A.carrier.carrier

omit [CharZero (VF M)] in
private theorem rvProjectionDomain_mem {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    {u : Fin A.labels → M} :
    u ∈ rvProjectionDomain A ↔ ∃ p ∈ A.carrier.carrier, rvValues p.2 = u := by
  constructor
  · rintro ⟨a, ⟨ha, hA⟩, rfl⟩
    refine ⟨(rawMixedSpace n A.labels).decode ⟨a, ha⟩, hA, ?_⟩
    exact congrArg (fun x => x ∘ Sum.inr) (mixedValues_decode ⟨a, ha⟩)
  · rintro ⟨p, hp, rfl⟩
    refine ⟨mixedValues p, ⟨mixedValues_mem_domain p, ?_⟩, rfl⟩
    simpa only [decode_mixedValues] using hp

omit [CharZero (VF M)] in
private theorem rvProjectionDomain_definable {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) :
    DefinableOverBase E.LF.baseRV (fun _ => .rv) (rvProjectionDomain A) := by
  apply real_definableOverBase E.LF.baseRV _ _
  apply raw_definableOver_sorted E.LF.hc
  · exact (A.carrier.definable.image_comp Sum.inr).mono E.base_le
  · intro w hw i
    obtain ⟨p, hp, rfl⟩ := (rvProjectionDomain_mem A).mp hw
    exact (p.2 i).property

omit [CharZero (VF M)] in
private theorem rvProjectionDomain_nonzero {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    {u : Fin A.labels → M} (hu : u ∈ rvProjectionDomain A) : Proper u := by
  obtain ⟨p, hp, rfl⟩ := (rvProjectionDomain_mem A).mp hu
  obtain ⟨β, hβ⟩ := A.proper.rvBounded
  intro i
  refine ⟨(p.2 i).property, ?_⟩
  intro hz
  have hval := (hβ p hp i).2
  rw [(Values.vrv_eq_infinity_iff _).mpr hz] at hval
  exact β.property (le_antisymm (Values.le_infinity _) hval)

private def rvProjectionChart {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) :
    BoundedChart E.LF.baseRV A.labels where
  arity := A.labels
  domain := rvProjectionDomain A
  domain_definable := rvProjectionDomain_definable E A
  coordinate := id
  coordinate_definable :=
    RVSharpCharts.identity_graph_definable _ _ (rvProjectionDomain_definable E A)
  coordinate_proper := fun _ hu => rvProjectionDomain_nonzero A hu
  finite_fibres := fun t => (Set.finite_singleton t).subset (fun _ h => h.2)
  volume := fun u => (∏ i, codeValue (u i))⁻¹
  volume_definable := by
    let B := E.LF.baseRV
    let μ (x : Fin A.labels → Γ M) := (∏ i, x i)⁻¹
    have hμ : GammaDefinableMaps.MapDefinable B μ :=
      GammaDefinableMaps.inverse_definable B _
        (GammaWeightProfiles.finset_prod_definable B Finset.univ (fun i x => x i)
          (fun i _ => GammaDefinableMaps.projection_definable B i))
    have hΓ : DefinableOverBase B (fun _ : Fin (A.labels + 1) => .rv)
        {w | Proper w ∧ codeValue (w 0) = μ (fun i => codeValue (w i.succ))} := hμ
    have hD := (rvProjectionDomain_definable E A).preimage_real
      (fun _ : Fin (A.labels + 1) => .rv) Fin.succ
    convert hD.inter hΓ using 1
    ext w
    change (Fin.tail w ∈ rvProjectionDomain A ∧ NonzeroRV (w 0) ∧
      codeValue (w 0) = μ (fun i => codeValue (w i.succ))) ↔
      ((w ∘ Fin.succ ∈ rvProjectionDomain A ∧ w ∈ sortedUniverse (fun _ => .rv)) ∧
        Proper w ∧ codeValue (w 0) = μ (fun i => codeValue (w i.succ)))
    constructor
    · rintro ⟨hw, h0, hμ⟩
      have hp : Proper w := Fin.cases h0 (rvProjectionDomain_nonzero A hw)
      exact ⟨⟨hw, fun i => (hp i).1⟩, hp, hμ⟩
    · rintro ⟨⟨hw, _⟩, hp, hμ⟩
      exact ⟨hw, hp 0, hμ⟩
  domain_bounded := by
    obtain ⟨β, hβ⟩ := A.proper.rvBounded
    refine ⟨β, ?_⟩
    intro u hu i hi
    obtain ⟨p, hp, rfl⟩ := (rvProjectionDomain_mem A).mp hu
    let t : Code (M := M) := ⟨p.2 i, hi.2⟩
    change β⁻¹ ≤ codeValue (p.2 i).val ∧ codeValue (p.2 i).val ≤ β
    rw [show codeValue (p.2 i).val = value t from codeValue_raw t]
    exact hβ p hp i

omit [CharZero (VF M)] in
private theorem finite_jetRVTuples {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (l N : ℤ) :
    ∃ G : Set (Fin A.labels → WithTop ℤ), G.Finite ∧
      ∀ (γ : Fin A.labels → WithTop ℤ) (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin A.labels → F),
        (∀ i, γ i ≠ ⊤ → ξ i ≠ 0) → (∀ i, γ i = ⊤ → ξ i = 0) →
          jetPoint E l N γ z ξ ∈ A.carrier.carrier → γ ∈ G := by
  let a := rvProjectionChart E A
  refine ⟨Prod.fst '' _, (E.LF.evZ_finite a).image Prod.fst, ?_⟩
  intro γ z ξ hξ hξ' hp
  let := E.residueAlgebra
  let x : Fin A.labels → Res M := fun i => algebraMap F (Res M) (ξ i)
  have hzero : E.LF.ratValue 0 = 1 := by
    simpa only [Rat.den_zero, Rat.num_zero, pow_one, zpow_zero] using E.LF.ratValue_spec 0
  refine ⟨(γ, 0), ⟨x, ?_, ?_, ?_⟩, rfl⟩
  · exact fun i hi => (map_ne_zero (algebraMap F (Res M))).mpr (hξ i hi)
  · exact fun i hi => by simp [x, hξ' i hi]
  · refine ⟨?_, ?_⟩
    · exact (rvProjectionDomain_mem A).mpr ⟨jetPoint E l N γ z ξ, hp, rfl⟩
    · rw [hzero]
      exact inv_mul_cancel _

end FiniteRVProjection

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- The rational values in an interval of integral bounds with a fixed denominator are finite. -/
theorem finite_ratValue_interval (l N : ℤ) {d : ℕ} (hd : d ≠ 0) :
    {q : ℚ | L.vt ^ l ≤ L.ratValue q ∧ L.ratValue q ≤ L.vt ^ N ∧
      ∃ j : ℤ, L.ratValue q ^ d = L.vt ^ j}.Finite := by
  refine ((Set.finite_Icc (l * (d : ℤ)) (N * (d : ℤ))).image
    (fun j : ℤ => (j : ℚ) / (d : ℚ))).subset ?_
  rintro q ⟨hl, hN, j, hj⟩
  have hleft : (L.vt ^ l) ^ d ≤ L.ratValue q ^ d := pow_left_mono d hl
  have hright : L.ratValue q ^ d ≤ (L.vt ^ N) ^ d := pow_left_mono d hN
  rw [hj, ← zpow_natCast, ← zpow_mul] at hleft hright
  have hjl : l * (d : ℤ) ≤ j := (zpow_right_strictMono (one_lt_vt_cl L)).le_iff_le.mp hleft
  have hjN : j ≤ N * (d : ℤ) := (zpow_right_strictMono (one_lt_vt_cl L)).le_iff_le.mp hright
  refine ⟨j, ⟨hjl, hjN⟩, ?_⟩
  have he : L.vt ^ (q.num * (d : ℤ)) = L.vt ^ (j * (q.den : ℤ)) := calc
    _ = (L.ratValue q ^ q.den) ^ d := by rw [L.ratValue_spec, ← zpow_natCast, ← zpow_mul]
    _ = (L.ratValue q ^ d) ^ q.den := by rw [← pow_mul, ← pow_mul, Nat.mul_comm q.den d]
    _ = _ := by rw [hj, ← zpow_natCast, ← zpow_mul]
  have hn := (zpow_right_strictMono (one_lt_vt_cl L)).injective he
  symm
  calc
    q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
    _ = (j : ℚ) / (d : ℚ) := by
      apply (div_eq_div_iff (by exact_mod_cast q.den_nz) (by exact_mod_cast hd)).mpr
      exact_mod_cast hn

open DiamondIntegral.Section2 in
/-- Only finitely many valuation tuples `γ` and values `r` have a nonempty coefficient locus. -/
theorem coeffLocus_finite {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (l N : ℤ) :
    {p : (Fin A.labels → WithTop ℤ) × ℚ | (L.coeffLocus A l N p.1 p.2).carrier.Nonempty}.Finite := by
  classical
  let E := Ext.algebraicClosure (L := L)
  obtain ⟨G, hG, hγ⟩ := finite_jetRVTuples E A l N
  obtain ⟨P, hP, hfinite, hvalues⟩ := CoefficientLoci.vf_object_gamma_rows A
  obtain ⟨J, D, f, hgraphs, hcover⟩ := CoefficientLoci.finite_vf_gamma_family_graphs
    L.S.saturated L.S.small P hP hfinite
  choose U hU ω hω using fun j : J => CoefficientLoci.vf_gamma_form_of_graph (D j) (f j) (hgraphs j)
  choose d hd hdP using fun j : J => coefficientFormPowers_in_valueGroup L E.LF E.base_le (U j) (ω j)
  obtain ⟨δ, hδ, hδA⟩ := coefficientNamedFormBounds L A
  obtain ⟨_, B, _, hB⟩ := powers_bound_named_value L hδ
  have hneg : L.vt ^ (-B) ≤ δ⁻¹ := by
    simpa only [zpow_neg] using (inv_lt_inv' hB).le
  let R (j : J) := {q : ℚ | L.vt ^ (-B) ≤ L.ratValue q ∧ L.ratValue q ≤ L.vt ^ B ∧
    ∃ e : ℤ, L.ratValue q ^ d j = L.vt ^ e}
  have hR (j : J) : (R j).Finite := L.finite_ratValue_interval (-B) B (hd j).ne'
  refine (hG.prod (Set.finite_iUnion hR)).subset ?_
  rintro ⟨γ, r⟩ hp
  obtain ⟨z, ξ, hξ, hξ', hmem, hform⟩ := (L.coeffLocus_nonempty_iff A l N γ r).mp hp
  refine ⟨hγ γ z ξ hξ hξ' hmem, ?_⟩
  let p : A.carrier := ⟨jetPoint E l N γ z ξ, hmem⟩
  have hr : gammaMapValue A.form p = L.ratValue r := hform.trans (Ext.ratValue_eq L E r)
  obtain ⟨i, hi, hD, hf⟩ := (hcover _ _).mp (hvalues p)
  let j : J := ⟨i, hi⟩
  let q : U j := ⟨(p.val.1, Fin.elim0), (hU j _).mpr hD⟩
  have hq (i : Fin n ⊕ Fin 0) : mixedValues q.val i ∈ E.LF.S.base := by
    cases i with
    | inl i =>
      change ((jetPoint E l N γ z ξ).1 i).val ∈ E.LF.S.base
      exact (E.LF.base_vf _).mpr ⟨_, rfl⟩
    | inr i => exact i.elim0
  have hqr : gammaMapValue (ω j) q = L.ratValue r := (hω j q).trans (hf.trans hr)
  have he := hdP j q hq
  rw [hqr, E.LF.setup_valueGroup, E.vt_eq] at he
  obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.mp he
  refine Set.mem_iUnion.mpr ⟨j, hneg.trans ?_, ?_, e, he.symm⟩
  · exact hr ▸ (hδA p).1
  · exact hr ▸ (hδA p).2.trans hB.le

/-- **The class `[D_{N,r}(𝐀)] ∈ K_0(Var_k)`**: the sum over the valuation tuples `γ` of the classes of
the coefficient loci. -/
def coeffClass {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (l N : ℤ) (r : ℚ) :
    K0Var (ConsSet.pt k) :=
  ∑ᶠ γ : Fin A.labels → WithTop ℤ, K0.consClass (L.coeffLocus A l N γ r).toPt

end LaurentSetting

end SpecializingHK.PaperIII.Section4
