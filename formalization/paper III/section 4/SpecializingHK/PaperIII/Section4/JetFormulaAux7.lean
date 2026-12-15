import SpecializingHK.PaperIII.Section4.JetFormulaAux2
import SpecializingHK.PaperIII.Section4.JetFormulaAux5
import SpecializingHK.PaperIII.Section4.JetFormulaAux6
import «section 4».RVCoordinateMaps

/-! The jet formula for the lift of a doubly bounded measured RV object. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language AlgebraicGeometry Topology
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open SpecializingHK.PaperI.Section2
open DiamondIntegral.Section2 DiamondIntegral.Section4 DiamondIntegral.Section4.RVMeasuredCharts
open DiamondIntegral.Section4.RVBoundedCharts DiamondIntegral.Section4.FiniteTupleBlocks
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondLift DiamondIntegral.Section6.DiamondSurjectivity
open DiamondIntegral.Section6.DiamondTransport DiamondIntegral.Section7
open FourierSection2

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

private def liftChartDomain {n : ℕ} (a : Chart L.baseRV n) : Set (Fin (n + a.arity) → M) :=
  {u | u ∘ Fin.natAdd n ∈ a.domain ∧ a.coordinate (u ∘ Fin.natAdd n) = u ∘ Fin.castAdd a.arity}

private theorem liftChartDomain_definable {n : ℕ} (a : Chart L.baseRV n) :
    DefinableOverBase L.baseRV (fun _ : Fin (n + a.arity) => .rv) (L.liftChartDomain a) := by
  let σ := join n a.arity (Fin.natAdd n) (Fin.castAdd a.arity)
  have h := a.coordinate_definable.preimage_real (fun _ : Fin (n + a.arity) => .rv) σ
  convert h using 1
  ext u
  have h₁ : (u ∘ σ) ∘ headIndex n a.arity = u ∘ Fin.natAdd n := by
    funext i
    simp [σ, Function.comp_def]
  have h₂ : (u ∘ σ) ∘ tailIndex n a.arity = u ∘ Fin.castAdd a.arity := by
    funext i
    simp [σ, Function.comp_def]
  change _ ↔ (u ∘ σ ∈ graphOn a.domain a.coordinate ∧ u ∈ sortedUniverse _)
  rw [show (u ∘ σ ∈ graphOn a.domain a.coordinate) ↔ u ∈ L.liftChartDomain a by
    change (((u ∘ σ) ∘ headIndex n a.arity) ∈ a.domain ∧
      a.coordinate ((u ∘ σ) ∘ headIndex n a.arity) = (u ∘ σ) ∘ tailIndex n a.arity) ↔ _
    rw [h₁, h₂]
    rfl]
  refine ⟨fun hu => ⟨hu, ?_⟩, And.left⟩
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => a.domain_definable.proper _ hu.1 i) i
  have he := congrFun hu.2 i
  change sortEval SortTag.rv (u (Fin.castAdd a.arity i))
  change a.coordinate (u ∘ Fin.natAdd n) i = u (Fin.castAdd a.arity i) at he
  rw [← he]
  exact (a.coordinate_proper _ hu.1 i).1

private def liftChart {n : ℕ} (a : Chart L.baseRV n) : Chart L.baseRV n where
  arity := n + a.arity
  domain := L.liftChartDomain a
  domain_definable := L.liftChartDomain_definable a
  coordinate := fun u => u ∘ Fin.castAdd a.arity
  coordinate_definable := RVCoordinateMaps.coordinate_graph_definable L.baseRV _
    (L.liftChartDomain_definable a) (Fin.castAdd a.arity)
  coordinate_proper := fun u hu => hu.2 ▸ a.coordinate_proper _ hu.1
  finite_fibres := by
    intro t
    refine ((a.finite_fibres t).image (Fin.append t)).subset ?_
    rintro u ⟨hu, ht⟩
    exact ⟨u ∘ Fin.natAdd n, ⟨hu.1, hu.2.trans ht⟩,
      by rw [← ht]; exact Fin.append_castAdd_natAdd⟩
  volume := fun u => a.volume (u ∘ Fin.natAdd n)
  volume_definable := RVVolumeMaps.reindex_restrict_definable L.baseRV a.domain _
    (L.liftChartDomain_definable a) a.volume a.volume_definable (Fin.natAdd n) (fun _ hu => hu.1)

private def liftChartIso {n : ℕ} (a : Chart L.baseRV n) : Iso (L.liftChart a) a := by
  apply RVCoordinateMaps.coordinateIso _ _ (Fin.natAdd n)
  · refine ⟨fun _ hu => hu.1, ?_, ?_⟩
    · intro u hu v hv he
      have hu' : a.coordinate (u ∘ Fin.natAdd n) = u ∘ Fin.castAdd a.arity := hu.2
      have hv' : a.coordinate (v ∘ Fin.natAdd n) = v ∘ Fin.castAdd a.arity := hv.2
      change u ∘ Fin.natAdd n = v ∘ Fin.natAdd n at he
      rw [he, hv'] at hu'
      calc
        u = Fin.append (u ∘ Fin.castAdd a.arity) (u ∘ Fin.natAdd n) := Fin.append_castAdd_natAdd.symm
        _ = Fin.append (v ∘ Fin.castAdd a.arity) (v ∘ Fin.natAdd n) := by rw [he, hu']
        _ = v := Fin.append_castAdd_natAdd
    · intro x hx
      have h₁ : Fin.append (a.coordinate x) x ∘ Fin.natAdd n = x := by funext i; simp
      have h₂ : Fin.append (a.coordinate x) x ∘ Fin.castAdd a.arity = a.coordinate x := by funext i; simp
      exact ⟨Fin.append (a.coordinate x) x, ⟨h₁.symm ▸ hx, by rw [h₁, h₂]⟩, h₁⟩
  · intro u hu
    change a.volume _ * (∏ i, codeValue (u (Fin.castAdd a.arity i))) = _
    simp only [Chart.correctedWeight, hu.2, Function.comp_apply]

private theorem measuredLiftChart_bounded {n : ℕ} (U : MeasuredRVObject (M := M) (L.S.base : Set M) n)
    (hU : U.doublyBounded) : RVMeasuredBounds.DomainBounded (L.liftChart (ChartOfMeasured.chartOf L.hc U)) := by
  obtain ⟨β, hβ⟩ := hU.1
  obtain ⟨δ, hδ⟩ := hU.2
  let a := ChartOfMeasured.chartOf L.hc U
  refine ⟨max β δ, ?_⟩
  intro u hu i hi
  have hu₁ : u ∘ Fin.natAdd n ∈ a.domain := hu.1
  obtain ⟨x, hx, hxe⟩ := hu₁
  let p : U.object.domain := ⟨x, hx⟩
  have hu₂ : rvValues (U.object.value p) = u ∘ Fin.castAdd a.arity :=
    (ChartOfMeasured.rawCoord_of U p).symm.trans ((congrArg a.coordinate hxe).trans hu.2)
  refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) i hi
  · have he : (U.object.value p j).val = u (Fin.castAdd a.arity j) := congrFun hu₂ j
    have hne : U.object.value p j ≠ rvZero M := fun e => U.nonzero p j (congrArg Subtype.val e)
    rw [← he]
    have hb := hδ (U.object.value p) ⟨p, rfl⟩ j
    rw [← nonzero_rv_codeValue_val _ hne] at hb
    exact ⟨(inv_le_inv_iff.mpr (le_max_right β δ)).trans hb.1, hb.2.trans (le_max_right β δ)⟩
  · have he : (x j).val = u (Fin.natAdd n j) := congrFun hxe j
    rw [← he]
    have hb := hβ x hx j
    rw [← nonzero_rv_codeValue_val _ (hU.1.nonzero x hx j)] at hb
    exact ⟨(inv_le_inv_iff.mpr (le_max_left β δ)).trans hb.1, hb.2.trans (le_max_left β δ)⟩

private def measuredLiftChart {n : ℕ} (U : MeasuredRVObject (M := M) (L.S.base : Set M) n)
    (hU : U.doublyBounded) : BoundedChart L.baseRV n :=
  ⟨L.liftChart (ChartOfMeasured.chartOf L.hc U), L.measuredLiftChart_bounded U hU⟩

private theorem liftChart_mem {n : ℕ} (U : MeasuredRVObject (M := M) (L.S.base : Set M) n)
    (hU : U.doublyBounded) (x : Fin n → VF M) (s : Fin (n + U.object.arity) → RVInfinity M) :
    (x, s) ∈ (regularization (rvLift U.object)).image.carrier ↔
      rvValues s ∈ (L.measuredLiftChart U hU).domain ∧
        SpecialTransformations.Section4.tupleRV x = s ∘ Fin.castAdd U.object.arity := by
  change (x, s) ∈ (regularizeMap (rvLift U.object)).image.carrier ↔ _
  rw [regularization_carrier]
  have he : (x, s) ∈ regularize '' (rvLift U.object).carrier ↔
      (x, s ∘ Fin.natAdd n) ∈ (rvLift U.object).carrier ∧
        SpecialTransformations.Section4.tupleRV x = s ∘ Fin.castAdd U.object.arity :=
    Iff.of_eq (congrArg (fun T => x ∈ T) (regularized_fibre (rvLift U.object).carrier s))
  rw [he, L.literalLift_mem_chart]
  constructor
  · rintro ⟨⟨hs, hc⟩, hv⟩
    exact ⟨⟨hs, hc.trans (congrArg rvValues hv)⟩, hv⟩
  · rintro ⟨⟨hs, hc⟩, hv⟩
    exact ⟨⟨hs, hc.trans (congrArg rvValues hv.symm)⟩, hv⟩

private theorem liftChart_form {n : ℕ} [CharZero (VF M)]
    (U : MeasuredRVObject (M := M) (L.S.base : Set M) n) (hU : U.doublyBounded)
    (hP : ProperInvariant (L.S.base : Set M) (rvLift U.object).carrier)
    (Y : ObjOn (regularization (rvLift U.object)).image)
    (hform : ∀ p, gammaMapValue Y.form (regularization (rvLift U.object) p) =
      gammaMapValue (liftObject U hP).form p) (q : (regularization (rvLift U.object)).image) :
    gammaMapValue Y.form q = (L.measuredLiftChart U hU).volume (rvValues q.val.2) := by
  obtain ⟨p, rfl⟩ := (regularization_bijective (rvLift U.object)).surjective q
  rw [hform, L.literalLift_form_chart U hP p]
  congr 1
  funext i
  simp only [regularization_apply, regularize, rvValues, Function.comp_apply, Fin.append_right]

private theorem liftChart_noInfinity {n : ℕ} (U : MeasuredRVObject (M := M) (L.S.base : Set M) n)
    (hU : U.doublyBounded) {u : Fin (n + U.object.arity) → M}
    (hu : u ∈ (L.measuredLiftChart U hU).domain) (i : Fin (n + U.object.arity)) : NonzeroRV (u i) := by
  let a := ChartOfMeasured.chartOf L.hc U
  have h₁ : u ∘ Fin.natAdd n ∈ a.domain := hu.1
  have h₂ : a.coordinate (u ∘ Fin.natAdd n) = u ∘ Fin.castAdd a.arity := hu.2
  refine Fin.addCases (fun j => ?_) (fun j => ChartOfMeasured.chartOf_noInfinity L.hc U hU _ h₁ j) i
  have h := a.coordinate_proper _ h₁ j
  change NonzeroRV ((a.coordinate (u ∘ Fin.natAdd n)) j) at h
  rwa [h₂] at h

private theorem lift_rvtPow_ext {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (γ : WithTop ℤ) : E.LF.rvtPow γ = L.rvtPow γ := by
  cases γ using WithTop.recTopCoe with
  | top => rfl
  | coe j =>
    exact congrArg (fun t : VF M => CanonicalRV.encodedRv t ^ j) E.t_eq

private theorem lift_ratValue_ext {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (r : ℚ) : E.LF.ratValue r = L.ratValue r := by
  apply (pow_left_strictMono r.den_nz).injective
  change E.LF.ratValue r ^ r.den = L.ratValue r ^ r.den
  rw [E.LF.ratValue_spec, L.ratValue_spec, E.vt_eq']

private theorem lift_ratValue_sum {n : ℕ} (α : Fin n → ℤ) :
    L.ratValue (∑ i, (α i : ℚ)) = ∏ i, L.vt ^ α i := by
  classical
  suffices ∀ s : Finset (Fin n), L.ratValue (∑ i ∈ s, (α i : ℚ)) = ∏ i ∈ s, L.vt ^ α i from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using L.ratValue_intCast 0
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, L.ratValue_add,
      L.ratValue_intCast, ih]

private theorem liftJet_leading {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    {l N : ℤ} {α : ℤ} (hlo : l ≤ α) (hhi : α < N) (z : Fin (N - l).toNat → F)
    {c : F} (hc : c ≠ 0) :
    CanonicalRV.encodedRv (E.LF.ι (jetSeries l z)) =
      E.LF.rvtPow (α : WithTop ℤ) * residueRV (E.LF.residueHom c) ↔
      z ⟨(α - l).toNat, by omega⟩ = c ∧ ∀ j : Fin (N - l).toNat, l + (j : ℕ) < α → z j = 0 := by
  let i : Fin (N - l).toNat := ⟨(α - l).toNat, by omega⟩
  have hi : l + (i : ℕ) = α := by dsimp [i]; omega
  change CanonicalRV.encodedRv (E.LF.ι (jetSeries l z)) =
      CanonicalRV.encodedRv E.LF.t ^ α * residueRV (E.LF.residueHom c) ↔ _
  have hcoeff : (jetSeries l z).coeff α = z i := hi ▸ jetSeries_coeff l z i
  rw [E.LF.encodedRv_ι_eq_monomial_iff _ _ hc, hcoeff]
  constructor
  · rintro ⟨ha, hci⟩
    refine ⟨hci, fun j hj => ?_⟩
    rw [← jetSeries_coeff l z j]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (ha.symm ▸ (WithTop.coe_lt_coe.mpr hj))
  · rintro ⟨hci, hz⟩
    refine ⟨HahnSeries.orderTop_eq_of_le ?_ ?_, hci⟩
    · rw [HahnSeries.mem_support, ← hi, jetSeries_coeff, hci]
      exact hc
    · intro j hj
      by_contra! hj'
      have hn := (HahnSeries.mem_support _ _).mp hj
      apply hn
      by_cases hlj : l ≤ j
      · let p : Fin (N - l).toNat := ⟨(j - l).toNat, by omega⟩
        have hp : j = l + (p : ℕ) := by dsimp [p]; omega
        rw [hp, jetSeries_coeff]
        exact hz p (hp ▸ hj')
      · exact jetSeries_coeff_of_outside _ _ _ (Or.inl (not_le.mp hlj))

private def liftLabel {m : ℕ} (γ : Fin m → WithTop ℤ) (ξ : Fin m → Res M) : Fin m → RVInfinity M :=
  fun i => L.rvtPow (γ i) * residueRV (ξ i)

private def liftOrders {n m : ℕ} (γ : Fin (n + m) → WithTop ℤ) : Fin n → ℤ :=
  fun i => (γ (Fin.castAdd m i)).untopD 0

private theorem lift_label_value {m : ℕ} (γ : Fin m → WithTop ℤ) (ξ : Fin m → Res M)
    (hγ : ∀ i, γ i ≠ ⊤) (hξ : ∀ i, ξ i ≠ 0) (i : Fin m) :
    Values.vrv (L.liftLabel γ ξ i) = (L.vt ^ (γ i).untopD 0).val := by
  change Values.vrv (L.rvtPow (γ i) * residueRV (ξ i)) = _
  rw [show L.rvtPow (γ i) = L.rvtPowAux (γ i) by cases γ i <;> rfl,
    L.vrv_rvtPowAux_mul_residueRV _ _ (fun _ => hξ i)]
  generalize hi : γ i = g at *
  cases g using WithTop.recTopCoe with
  | top => exact (hγ i hi).elim
  | coe j => exact L.vrv_rvtPowAux_coe j

private theorem lift_label_codeValue {m : ℕ} (γ : Fin m → WithTop ℤ) (ξ : Fin m → Res M)
    (hγ : ∀ i, γ i ≠ ⊤) (hξ : ∀ i, ξ i ≠ 0) (i : Fin m) :
    codeValue (L.liftLabel γ ξ i).val = L.vt ^ (γ i).untopD 0 := by
  rw [← RVMeasuredBounds.finiteValue_vrv (L.liftLabel γ ξ i), L.lift_label_value γ ξ hγ hξ i]
  exact dite_eq_left (L.vt ^ (γ i).untopD 0).property

private theorem lift_mem_evSet {n : ℕ} (U : MeasuredRVObject (M := M) (L.S.base : Set M) n)
    (hU : U.doublyBounded) (γ : Fin (n + U.object.arity) → WithTop ℤ) (r : ℚ)
    (ξ : Fin (n + U.object.arity) → Res M) :
    ξ ∈ L.evSet (L.measuredLiftChart U hU) γ (r + ∑ i, (liftOrders γ i : ℚ)) ↔
      (∀ i, γ i ≠ ⊤) ∧ (∀ i, ξ i ≠ 0) ∧
      rvValues (L.liftLabel γ ξ) ∈ (L.measuredLiftChart U hU).domain ∧
      (L.measuredLiftChart U hU).volume (rvValues (L.liftLabel γ ξ)) = L.ratValue r := by
  have hw (hγ : ∀ i, γ i ≠ ⊤) (hξ : ∀ i, ξ i ≠ 0) :
      (L.measuredLiftChart U hU).correctedWeight (rvValues (L.liftLabel γ ξ)) =
          L.ratValue (r + ∑ i, (liftOrders γ i : ℚ)) ↔
      (L.measuredLiftChart U hU).volume (rvValues (L.liftLabel γ ξ)) = L.ratValue r := by
    rw [L.ratValue_add, L.lift_ratValue_sum, Chart.correctedWeight]
    have hprod : (∏ i, codeValue ((L.measuredLiftChart U hU).coordinate (rvValues (L.liftLabel γ ξ)) i)) =
        ∏ i, L.vt ^ liftOrders γ i := by
      apply Finset.prod_congr rfl
      intro i _
      exact L.lift_label_codeValue γ ξ hγ hξ (Fin.castAdd U.object.arity i)
    rw [hprod]
    exact mul_left_inj _
  constructor
  · rintro ⟨hξ, _, hd, hw'⟩
    have hγ : ∀ i, γ i ≠ ⊤ := by
      intro i hi
      exact (L.liftChart_noInfinity U hU hd i).2 (by
        change (L.liftLabel γ ξ i).val = iRVZero
        simp [liftLabel, hi, rvtPow, RVOperations.zero_val])
    exact ⟨hγ, fun i => hξ i (hγ i), hd, (hw hγ (fun i => hξ i (hγ i))).mp hw'⟩
  · rintro ⟨hγ, hξ, hd, hw'⟩
    exact ⟨fun i _ => hξ i, fun i hi => (hγ i hi).elim, hd, (hw hγ hξ).mpr hw'⟩

private theorem lift_evSet_bounds {n : ℕ} [CharZero (VF M)]
    (U : MeasuredRVObject (M := M) (L.S.base : Set M) n) (hU : U.doublyBounded)
    (Y : ObjOn (regularization (rvLift U.object)).image) {l N : ℤ} (hY : L.IsCutoff Y.obj l N)
    {γ : Fin (n + U.object.arity) → WithTop ℤ} {r : ℚ} {ξ : Fin (n + U.object.arity) → Res M}
    (hξ : ξ ∈ L.evSet (L.measuredLiftChart U hU) γ (r + ∑ i, (liftOrders γ i : ℚ))) :
    (∀ i, γ i ≠ ⊤) ∧ ∀ i, l ≤ liftOrders γ i ∧ liftOrders γ i < N := by
  classical
  obtain ⟨hγ, hc, hd, _⟩ := (L.lift_mem_evSet U hU γ r ξ).mp hξ
  let s := L.liftLabel γ ξ
  obtain ⟨x, hx⟩ := DiamondIntegral.Section2.tupleRV_surjective (s ∘ Fin.castAdd U.object.arity)
  have hp : (x, s) ∈ Y.obj.carrier.carrier := (L.liftChart_mem U hU x s).mpr ⟨hd, hx⟩
  refine ⟨hγ, fun i => ?_⟩
  have hv : vfValue (x i) = (L.vt ^ liftOrders γ i).val := by
    change Values.vrv (SpecialTransformations.Section4.tupleRV x i) = _
    exact (congrArg Values.vrv (congrFun hx i)).trans
      (L.lift_label_value γ ξ hγ hc (Fin.castAdd U.object.arity i))
  refine ⟨L.vt_zpow_strictMono.le_iff_le.mp (show L.vt ^ l ≤ L.vt ^ liftOrders γ i from ?_), ?_⟩
  · change (L.vt ^ l).val ≤ (L.vt ^ liftOrders γ i).val
    rw [← hv]
    exact hY.2.1 _ hp i
  · by_contra! hi
    let y := Function.update x i 0
    have hclose (j : Fin n) : (L.vt ^ N).val ≤ vfValue (y j - x j) := by
      by_cases hj : j = i
      · subst j
        rw [show y i = 0 from Function.update_self .., zero_sub, DiamondIntegral.Section7.BalancedMatching.vfValue_neg_eq, hv]
        exact L.vt_zpow_strictMono.monotone hi
      · rw [show y j = x j from Function.update_of_ne hj .., sub_self, value_zero]
        exact Values.le_infinity _
    have hy := ((hY.compare L x y s hclose).1).mp hp
    have he := congrFun ((L.liftChart_mem U hU y s).mp hy).2 i
    have hn := (L.liftChart_noInfinity U hU hd (Fin.castAdd U.object.arity i)).2
    apply hn
    change (s (Fin.castAdd U.object.arity i)).val = iRVZero
    rw [← show SpecialTransformations.Section4.tupleRV y i = s (Fin.castAdd U.object.arity i) from he]
    change (CanonicalRV.encodedRv (y i)).val = iRVZero
    rw [show y i = 0 from Function.update_self .., RVOperations.rv_zero, RVOperations.zero_val]

private def liftResidueLocus {n : ℕ} (a : BoundedChart L.baseRV n)
    (γ : Fin a.arity → WithTop ℤ) (w : ℚ) : ConsSet k :=
  letI := L.residueAlgebra
  resSet L.hc L.S.model00 L.S.base L.setup_residueField (L.evSet a γ w) (L.evSet_resDef a γ w)

private theorem lift_residueLocus_spec {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    {n : ℕ} (a : BoundedChart L.baseRV n) (γ : Fin a.arity → WithTop ℤ) (w : ℚ)
    (ξ : Fin a.arity → F) : tuplePoint (k := k) ξ ∈ (L.liftResidueLocus a γ w).carrier ↔
      (fun i => E.LF.residueHom (ξ i)) ∈ L.evSet a γ w := by
  let := L.residueAlgebra
  let := E.residueAlgebra
  let := E.residueAlgebra_isScalarTower
  have h := (Classical.choose_spec (lemma_4_1_1 L.hc L.S.model00 L.S.base L.setup_residueField
    (L.evSet a γ w) (L.evSet_resDef a γ w)).2).1.2 (fun i => E.LF.residueHom (ξ i))
  have he : tuplePoint (k := k) (fun i => E.LF.residueHom (ξ i)) = tuplePoint (k := k) ξ := by
    let f := IsScalarTower.toAlgHom k F (Res M)
    have hcomp : MvPolynomial.aeval (R := k) (fun i => E.LF.residueHom (ξ i)) =
        f.comp (MvPolynomial.aeval ξ) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [f]
      rfl
    apply PrimeSpectrum.ext
    change RingHom.ker (MvPolynomial.aeval _).toRingHom = RingHom.ker (MvPolynomial.aeval _).toRingHom
    rw [hcomp]
    ext p
    change f (MvPolynomial.aeval ξ p) = 0 ↔ MvPolynomial.aeval ξ p = 0
    exact map_eq_zero f
  rw [he] at h
  exact h.symm

private theorem lift_residueLocus_empty {n : ℕ} (a : BoundedChart L.baseRV n)
    (γ : Fin a.arity → WithTop ℤ) (w : ℚ) (h : ¬ (L.evSet a γ w).Nonempty) :
    L.evClass a γ w = 0 := by
  let := L.residueAlgebra
  unfold evClass
  rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField
    (Set.not_nonempty_iff_eq_empty.mp h) _ (resDef_empty _ _), resClass_empty]

private theorem liftCoeff_to_evSet {n : ℕ} [CharZero (VF M)]
    (U : MeasuredRVObject (M := M) (L.S.base : Set M) n) (hU : U.doublyBounded)
    (hP : ProperInvariant (L.S.base : Set M) (rvLift U.object).carrier)
    (Y : ObjOn (regularization (rvLift U.object)).image)
    (hform : ∀ p, gammaMapValue Y.form (regularization (rvLift U.object) p) =
      gammaMapValue (liftObject U hP).form p) {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) {l N : ℤ} (γ : Fin (n + U.object.arity) → WithTop ℤ) (r : ℚ)
    (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin (n + U.object.arity) → F)
    (hz : tuplePoint (k := k) (jetCoords l N z ξ) ∈ L.coeffSet Y.obj l N γ r) :
    (fun i => E.LF.residueHom (ξ i)) ∈ L.evSet (L.measuredLiftChart U hU) γ
      (r + ∑ i, (liftOrders γ i : ℚ)) := by
  let p := jetPoint E l N γ z ξ
  let s := L.liftLabel γ (fun i => E.LF.residueHom (ξ i))
  have hs : p.2 = s := by
    funext i
    change E.LF.rvtPow (γ i) * residueRV (E.LF.residueHom (ξ i)) = _
    rw [L.lift_rvtPow_ext E]
    rfl
  obtain ⟨hc, _, hp, hw⟩ := (L.coeffSet_spec Y.obj l N γ r).2 F E z ξ |>.mp hz
  have hd := ((L.liftChart_mem U hU p.1 p.2).mp hp).1
  have hg : ∀ i, γ i ≠ ⊤ := by
    intro i hi
    exact (L.liftChart_noInfinity U hU hd i).2 (by
      change (p.2 i).val = iRVZero
      rw [hs]
      simp [s, liftLabel, hi, rvtPow, RVOperations.zero_val])
  apply (L.lift_mem_evSet U hU γ r _).mpr
  refine ⟨hg, fun i => (map_ne_zero E.LF.residueHom).mpr (hc i (hg i)), ?_, ?_⟩
  · change rvValues s ∈ _
    exact hs ▸ hd
  · change (L.measuredLiftChart U hU).volume (rvValues s) = _
    rw [← hs, ← L.liftChart_form U hU hP Y hform ⟨p, hp⟩]
    exact hw.trans (L.lift_ratValue_ext E r)

private theorem liftCoeff_shape {n : ℕ} [CharZero (VF M)]
    (U : MeasuredRVObject (M := M) (L.S.base : Set M) n) (hU : U.doublyBounded)
    (hP : ProperInvariant (L.S.base : Set M) (rvLift U.object).carrier)
    (Y : ObjOn (regularization (rvLift U.object)).image)
    (hform : ∀ p, gammaMapValue Y.form (regularization (rvLift U.object) p) =
      gammaMapValue (liftObject U hP).form p) {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) {l N : ℤ} (γ : Fin (n + U.object.arity) → WithTop ℤ) (r : ℚ)
    (hγ : ∀ i, γ i ≠ ⊤) (ha : ∀ i, l ≤ liftOrders γ i ∧ liftOrders γ i < N)
    (z : Fin n → Fin (N - l).toNat → F) (ξ : Fin (n + U.object.arity) → F) :
    tuplePoint (k := k) (jetCoords l N z ξ) ∈ L.coeffSet Y.obj l N γ r ↔
      tuplePoint (k := k) ξ ∈ (L.liftResidueLocus (L.measuredLiftChart U hU) γ
        (r + ∑ i, (liftOrders γ i : ℚ))).carrier ∧
      ∀ i, z i ⟨(liftOrders γ i - l).toNat, by have := ha i; omega⟩ = ξ (Fin.castAdd U.object.arity i) ∧
        ∀ j : Fin (N - l).toNat, l + (j : ℕ) < liftOrders γ i → z i j = 0 := by
  let p := jetPoint E l N γ z ξ
  let s := L.liftLabel γ (fun i => E.LF.residueHom (ξ i))
  have hs : p.2 = s := by
    funext i
    change E.LF.rvtPow (γ i) * residueRV (E.LF.residueHom (ξ i)) = _
    rw [L.lift_rvtPow_ext E]
    rfl
  have he (i : Fin n) : (liftOrders γ i : WithTop ℤ) = γ (Fin.castAdd U.object.arity i) := by
    unfold liftOrders
    cases hj : γ (Fin.castAdd U.object.arity i) using WithTop.recTopCoe with
    | top => exact (hγ _ hj).elim
    | coe j => rfl
  have hlead (hc : ∀ i, ξ i ≠ 0) :
      SpecialTransformations.Section4.tupleRV p.1 = p.2 ∘ Fin.castAdd U.object.arity ↔
        ∀ i, z i ⟨(liftOrders γ i - l).toNat, by have := ha i; omega⟩ = ξ (Fin.castAdd U.object.arity i) ∧
          ∀ j : Fin (N - l).toNat, l + (j : ℕ) < liftOrders γ i → z i j = 0 := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    change CanonicalRV.encodedRv (E.LF.ι (jetSeries l (z i))) =
      E.LF.rvtPow (γ (Fin.castAdd U.object.arity i)) *
        residueRV (E.LF.residueHom (ξ (Fin.castAdd U.object.arity i))) ↔ _
    rw [← he i]
    exact L.liftJet_leading E (ha i).1 (ha i).2 (z i) (hc _)
  rw [L.lift_residueLocus_spec E]
  constructor
  · intro hz
    have hev := L.liftCoeff_to_evSet U hU hP Y hform E γ r z ξ hz
    obtain ⟨hc, _, hp, _⟩ := (L.coeffSet_spec Y.obj l N γ r).2 F E z ξ |>.mp hz
    exact ⟨hev, (hlead (fun i => hc i (hγ i))).mp ((L.liftChart_mem U hU p.1 p.2).mp hp).2⟩
  · rintro ⟨hev, hz⟩
    obtain ⟨_, hc, hd, hv⟩ := (L.lift_mem_evSet U hU γ r _).mp hev
    have hc' : ∀ i, ξ i ≠ 0 := fun i => (map_ne_zero E.LF.residueHom).mp (hc i)
    have hp : p ∈ Y.obj.carrier.carrier :=
      (L.liftChart_mem U hU p.1 p.2).mpr ⟨hs.symm ▸ hd, (hlead hc').mpr hz⟩
    apply (L.coeffSet_spec Y.obj l N γ r).2 F E z ξ |>.mpr
    refine ⟨fun i _ => hc' i, fun i hi => (hγ i hi).elim, hp, ?_⟩
    change gammaMapValue Y.form ⟨p, hp⟩ = _
    exact (L.liftChart_form U hU hP Y hform ⟨p, hp⟩).trans
      ((congrArg (fun s => (L.measuredLiftChart U hU).volume (rvValues s)) hs).trans
        (hv.trans (L.lift_ratValue_ext E r).symm))

private theorem liftGraph_class {n m : ℕ} {l N : ℤ} (α : Fin n → ℤ)
    (hα : ∀ i, l ≤ α i ∧ α i < N) (ν : Fin n → Fin m)
    (S : Set (Aff k m)) (hS : IsConstructible S)
    (T : Set (Aff k (n * (N - l).toNat + m))) (hT : IsConstructible T)
    (hshape : ∀ (z : Fin n → Fin (N - l).toNat → AlgebraicClosure k)
      (ξ : Fin m → AlgebraicClosure k), tuplePoint (k := k) (jetCoords l N z ξ) ∈ T ↔
      tuplePoint (k := k) ξ ∈ S ∧
      ∀ i, z i ⟨(α i - l).toNat, by have := hα i; omega⟩ = ξ (ν i) ∧
        ∀ j : Fin (N - l).toNat, l + (j : ℕ) < α i → z i j = 0) :
    (K0.consClass (⟨_, T, hT⟩ : ConsSet k).toPt : K0Var (ConsSet.pt k)) =
      K0.L (ConsSet.pt k) false ^ (∑ i, (N - α i - 1).toNat) *
        K0.consClass (⟨_, S, hS⟩ : ConsSet k).toPt := by
  classical
  let d := (N - l).toNat
  let f (i : Fin n) := (N - α i - 1).toNat
  let s := ∑ i, f i
  let P : Fin m ⊕ (Σ i : Fin n, Fin (f i)) ≃ Fin (m + s) :=
    (Equiv.sumCongr (Equiv.refl _) ((Fintype.equivFin _).trans
      (finCongr (by simp [Fintype.card_sigma, s])))).trans finSumFinEquiv
  let jFree (i : Fin n) (j : Fin (f i)) : Fin d :=
    ⟨(α i - l + 1).toNat + j, by have := hα i; have := j.isLt; dsimp [d, f] at *; omega⟩
  have hjFree (i : Fin n) (j : Fin d) : (∃ q, jFree i q = j) ↔ α i < l + (j : ℕ) := by
    constructor
    · rintro ⟨q, rfl⟩
      have := hα i
      dsimp [jFree]
      omega
    · intro h
      have := hα i
      let q : Fin (f i) := ⟨((j : ℤ) + l - α i - 1).toNat, by have := j.isLt; dsimp [d, f] at *; omega⟩
      refine ⟨q, Fin.ext ?_⟩
      dsimp [jFree, q]
      omega
  let J : (Fin n × Fin d) ⊕ Fin m ≃ Fin (n * d + m) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let inj : Fin m ⊕ (Σ i : Fin n, Fin (f i)) → (Fin n × Fin d) ⊕ Fin m :=
    Sum.elim Sum.inr (fun p => Sum.inl (p.1, jFree p.1 p.2))
  have hinj : Function.Injective inj := by
    rintro (i | ⟨i, j⟩) (i' | ⟨i', j'⟩) h
    · exact congrArg Sum.inl (Sum.inr.inj h)
    · change Sum.inr i = Sum.inl (i', jFree i' j') at h
      cases h
    · change Sum.inl (i, jFree i j) = Sum.inr i' at h
      cases h
    · have he : (i, jFree i j) = (i', jFree i' j') := Sum.inl.inj h
      have hi : i = i' := congrArg Prod.fst he
      subst i'
      have hj := congrArg Fin.val (congrArg Prod.snd he)
      have hj' : j = j' := Fin.ext (Nat.add_left_cancel hj)
      subst j'
      rfl
  let e : Fin (m + s) ↪ Fin (n * d + m) :=
    ⟨J ∘ inj ∘ P.symm, J.injective.comp (hinj.comp P.symm.injective)⟩
  have hlabel (i : Fin m) : e (Fin.castAdd s i) = Fin.natAdd (n * d) i := by
    have hp : P (Sum.inl i) = Fin.castAdd s i := rfl
    change J (inj (P.symm (Fin.castAdd s i))) = _
    rw [← hp, P.symm_apply_apply]
    rfl
  have hfree (i : Fin n) (j : Fin d) : J (Sum.inl (i, j)) ∈ Set.range e ↔ α i < l + (j : ℕ) := by
    rw [← hjFree]
    constructor
    · rintro ⟨w, hw⟩
      have he := J.injective hw
      change inj (P.symm w) = _ at he
      cases hp : P.symm w with
      | inl p => rw [show inj (P.symm w) = Sum.inr p by rw [hp]; rfl] at he; cases he
      | inr p =>
        obtain ⟨i', q⟩ := p
        change inj (P.symm w) = _ at he
        rw [hp] at he
        have h := Sum.inl.inj he
        have hi : i' = i := congrArg Prod.fst h
        subst i'
        exact ⟨q, congrArg Prod.snd h⟩
    · rintro ⟨q, rfl⟩
      refine ⟨P (Sum.inr ⟨i, q⟩), ?_⟩
      change J (inj (P.symm (P _))) = _
      rw [P.symm_apply_apply]
      rfl
  let C : ConsSet k := ⟨_, S, hS⟩
  let D : ConsSet k := ⟨_, T, hT⟩
  let p (i : Fin (n * d + m)) : MvPolynomial (Fin (m + s)) k :=
    match J.symm i with
    | .inl (x, j) => if l + (j : ℕ) < α x then 0 else MvPolynomial.X (Fin.castAdd s (ν x))
    | .inr _ => 0
  rw [← consClass_addFree C s]
  apply consClass_eq_of_graph (C.addFree s) D e p
  intro w
  let z (i : Fin n) (j : Fin d) := w (J (Sum.inl (i, j)))
  let ξ (i : Fin m) := w (Fin.natAdd (n * d) i)
  have hw : jetCoords l N z ξ = w := by
    change Fin.append (fun i => w (Fin.castAdd m (finProdFinEquiv (finProdFinEquiv.symm i)))) ξ = w
    simp only [Equiv.apply_symm_apply]
    exact Fin.append_castAdd_natAdd
  have hξ : (w ∘ e) ∘ Fin.castAdd s = ξ := by
    funext i
    exact congrArg w (hlabel i)
  change tuplePoint w ∈ T ↔ _
  rw [← hw, hshape, hw, ConsSet.mem_addFree]
  change _ ↔ tuplePoint (k := k) ((w ∘ e) ∘ Fin.castAdd s) ∈ S ∧ _
  rw [hξ]
  apply and_congr_right
  intro _
  constructor
  · intro hz v hv
    obtain ⟨q, rfl⟩ := J.surjective v
    cases q with
    | inr i => exact (hv ⟨Fin.castAdd s i, hlabel i⟩).elim
    | inl ij =>
      obtain ⟨i, j⟩ := ij
      have hj := not_lt.mp (fun h => hv ((hfree i j).mpr h))
      simp only [p, J.symm_apply_apply]
      by_cases hj' : l + (j : ℕ) < α i
      · simpa only [ite_eq_left hj', map_zero] using (hz i).2 j hj'
      · simp only [ite_eq_right hj', MvPolynomial.aeval_X]
        have h : j = ⟨(α i - l).toNat, by have := hα i; omega⟩ := by
          apply Fin.ext
          have := hα i
          simp only
          omega
        rw [show w (J (Sum.inl (i, j))) = z i j from rfl, h]
        exact (hz i).1.trans (congrFun hξ (ν i)).symm
  · intro hz i
    have hd (j : Fin d) (hj : l + (j : ℕ) ≤ α i) := hz (J (Sum.inl (i, j)))
      (fun h => (not_lt_of_ge hj) ((hfree i j).mp h))
    refine ⟨?_, ?_⟩
    · let j : Fin d := ⟨(α i - l).toNat, by have := hα i; omega⟩
      have hj : l + (j : ℕ) = α i := by have := hα i; dsimp [j]; omega
      have he := hd j hj.le
      simp only [p, J.symm_apply_apply, hj, ite_eq_right (lt_irrefl (α i)), MvPolynomial.aeval_X] at he
      exact he.trans (congrFun hξ (ν i))
    · intro j hj
      simpa only [p, J.symm_apply_apply, ite_eq_left hj, map_zero] using hd j hj.le

omit [CharZero k] in
private theorem lift_KL_pow (d : ℕ) : KL (ConsSet.pt k) false 1 ^ d = KL _ false (d : ℚ) := by
  induction d with
  | zero => simp [KL_zero]
  | succ d ih => rw [pow_succ, ih, Nat.cast_succ, KL_add]

private theorem lift_jets_stratum {n : ℕ} [CharZero (VF M)]
    (U : MeasuredRVObject (M := M) (L.S.base : Set M) n) (hU : U.doublyBounded)
    (hP : ProperInvariant (L.S.base : Set M) (rvLift U.object).carrier)
    (Y : ObjOn (regularization (rvLift U.object)).image)
    (hform : ∀ p, gammaMapValue Y.form (regularization (rvLift U.object) p) =
      gammaMapValue (liftObject U hP).form p) {l N : ℤ} (hY : L.IsCutoff Y.obj l N)
    (γ : Fin (n + U.object.arity) → WithTop ℤ) (r : ℚ) :
    KL _ false ((n : ℚ) / 2) * (Kι _ false (K0.consClass (L.coeffLocus Y.obj l N γ r).toPt) *
      KL _ false (-((n : ℚ) * N) - r)) =
    KL _ false (-(n : ℚ) / 2) * (Kι _ false (L.evClass (L.measuredLiftChart U hU) γ
      (r + ∑ i, (liftOrders γ i : ℚ))) * KL _ false (-(r + ∑ i, (liftOrders γ i : ℚ)))) := by
  classical
  let E := Ext.algebraicClosure (L := L)
  by_cases hg : (∀ i, γ i ≠ ⊤) ∧ ∀ i, l ≤ liftOrders γ i ∧ liftOrders γ i < N
  · let C := L.liftResidueLocus (L.measuredLiftChart U hU) γ (r + ∑ i, (liftOrders γ i : ℚ))
    have hc : K0.consClass (L.coeffLocus Y.obj l N γ r).toPt =
        K0.L (ConsSet.pt k) false ^ (∑ i, (N - liftOrders γ i - 1).toNat) *
          K0.consClass C.toPt :=
      liftGraph_class (liftOrders γ) hg.2 (Fin.castAdd U.object.arity) C.carrier C.isConstructible
        _ (L.coeffSet_spec Y.obj l N γ r).1
        (L.liftCoeff_shape U hU hP Y hform E γ r hg.1 hg.2)
    rw [hc, map_mul, map_pow, Kι_K0_L, lift_KL_pow, mul_comm (KL _ false (↑(∑ i,
      (N - liftOrders γ i - 1).toNat : ℕ) : ℚ))]
    exact jetLift_stratum_weight (liftOrders γ) (fun i => (hg.2 i).2) r (K0.consClass C.toPt)
  · have hv : ¬ (L.evSet (L.measuredLiftChart U hU) γ (r + ∑ i, (liftOrders γ i : ℚ))).Nonempty :=
      fun ⟨_, hξ⟩ => hg (L.lift_evSet_bounds U hU Y hY hξ)
    have hc : ¬ (L.coeffLocus Y.obj l N γ r).carrier.Nonempty := by
      intro h
      obtain ⟨z, ξ, hξ⟩ := (L.coeffLocus_nonempty_iff Y.obj l N γ r).mp h
      exact hv ⟨_, L.liftCoeff_to_evSet U hU hP Y hform E γ r z ξ
        ((L.coeffSet_spec Y.obj l N γ r).2 _ E z ξ |>.mpr hξ)⟩
    rw [L.coeffLocus_class_zero _ _ _ _ _ hc, L.lift_residueLocus_empty _ _ _ hv,
      map_zero, zero_mul, mul_zero, zero_mul, mul_zero]

private theorem lift_jetSumCore_eq {n : ℕ} [CharZero (VF M)]
    (U : MeasuredRVObject (M := M) (L.S.base : Set M) n) (hU : U.doublyBounded)
    (hP : ProperInvariant (L.S.base : Set M) (rvLift U.object).carrier)
    (Y : ObjOn (regularization (rvLift U.object)).image)
    (hform : ∀ p, gammaMapValue Y.form (regularization (rvLift U.object) p) =
      gammaMapValue (liftObject U hP).form p) {l N : ℤ} (hY : L.IsCutoff Y.obj l N) :
    L.jetSumCore Y.obj l N = KL _ false (-(n : ℚ) / 2) * L.evZ (L.measuredLiftChart U hU) := by
  let X := Fin (n + U.object.arity) → WithTop ℤ
  let f (p : ℚ × X) : KVarPt k :=
    Kι _ false (K0.consClass (L.coeffLocus Y.obj l N p.2 p.1).toPt) * KL _ false (-((n : ℚ) * N) - p.1)
  let g (p : X × ℚ) : KVarPt k :=
    Kι _ false (L.evClass (L.measuredLiftChart U hU) p.1 p.2) * KL _ false (-p.2)
  have hf : Function.HasFiniteSupport f := by
    refine (((L.coeffLocus_finite Y.obj l N).preimage (Equiv.prodComm ℚ X).injective.injOn).subset ?_)
    intro p hp
    by_contra hn
    have hz : ¬ (L.coeffLocus Y.obj l N p.2 p.1).carrier.Nonempty := hn
    exact hp (by simp [f, L.coeffLocus_class_zero _ _ _ _ _ hz])
  have hg : Function.HasFiniteSupport g := by
    refine (L.evZ_finite (L.measuredLiftChart U hU)).subset ?_
    intro p hp
    by_contra hn
    exact hp (by simp [g, L.lift_residueLocus_empty _ _ _ hn])
  let e : ℚ × X ≃ X × ℚ :=
    { toFun := fun p => (p.2, p.1 + ∑ i, (liftOrders p.2 i : ℚ))
      invFun := fun p => (p.2 - ∑ i, (liftOrders p.1 i : ℚ), p.1)
      left_inv := by rintro ⟨r, γ⟩; simp
      right_inv := by rintro ⟨γ, r⟩; simp }
  have hinner (r : ℚ) : Kι _ false (L.coeffClass Y.obj l N r) * KL _ false (-((n : ℚ) * N) - r) =
      ∑ᶠ γ, f (r, γ) := by
    unfold coeffClass
    have hs := L.coeffLocus_class_finiteSupport Y.obj l N r
    have hs' : Function.HasFiniteSupport (fun γ : X =>
        Kι _ false (K0.consClass (L.coeffLocus Y.obj l N γ r).toPt)) :=
      hs.subset (fun γ hγ hz => hγ (by simp [hz]))
    rw [map_finsum _ hs]
    exact finsum_mul' _ (KL _ false (-((n : ℚ) * N) - r)) hs'
  rw [jetSumCore]
  change _ = KL _ false (-(n : ℚ) / 2) * ∑ᶠ p, g p
  simp_rw [hinner]
  rw [← finsum_curry f hf, mul_finsum' _ _ hf, mul_finsum' _ _ hg, ← finsum_comp_equiv e]
  exact finsum_congr (fun p => L.lift_jets_stratum U hU hP Y hform hY p.2 p.1)

/-- The jet sum of a measured lift equals its realization, using the invariance of the jet sum under
regularization to retain the valued-field leading terms as labels. -/
theorem jetSum_lift {n : ℕ} [CharZero (VF M)]
    (hReg : ∀ {a : ℕ} (C : DefSet (rawMixedSpace (M := M) n a) (L.S.base : Set M))
      (_ : ProperInvariant (L.S.base : Set M) C.carrier) (_ : VFDoublyBounded C.carrier),
        L.PreservesJetSum (regularization C))
    (U : MeasuredRVObject (M := M) (L.S.base : Set M) n) (hU : U.doublyBounded)
    (hP : ProperInvariant (L.S.base : Set M) (rvLift U.object).carrier) {l N : ℤ}
    (hX : L.IsCutoff (liftObject U hP) l N) :
    L.muK (Bounded.cls L.hc (liftObject U hP)) = L.jetSumCore (liftObject U hP) l N := by
  let C := rvLift U.object
  have hVF := measuredRVLift_vfDoublyBounded U hU
  have H : SpecialCovariantChain (G := ModelValueGroup M) C (regularization C).image (regularization C) :=
    SpecialCovariantChain.regularize C hP hVF
  obtain ⟨Y, _, hform⟩ := special_objects L.S.model00 L.hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine L.S.uncountable L.S.saturated
    modelValued_compatible L.S.small L.S.nontrivialDefinableGamma H (ofObject (liftObject U hP))
  obtain ⟨l', N', hY⟩ := L.exists_cutoff Y.obj
  have hjet := hReg C hP hVF (ofObject (liftObject U hP)) Y hform hX hY
  have hev := L.evZInvariant.iso n (L.measuredLiftChart U hU)
    (ChartOfMeasured.objOf L.hc L.S.base U hU) (L.liftChartIso (ChartOfMeasured.chartOf L.hc U))
  change L.evZ (L.measuredLiftChart U hU) = L.evZ (ChartOfMeasured.objOf L.hc L.S.base U hU) at hev
  change L.jetSumCore (liftObject U hP) l N = L.jetSumCore Y.obj l' N' at hjet
  rw [L.muK_literalLift U hU hP, hjet, L.lift_jetSumCore_eq U hU hP Y hform hY, hev]

end SpecializingHK.PaperIII.Section4.LaurentSetting
