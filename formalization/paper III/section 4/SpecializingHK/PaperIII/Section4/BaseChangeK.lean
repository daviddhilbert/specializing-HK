import SpecializingHK.PaperIII.Section4.Values
import SpecializingHK.PaperIII.Section4.CoefficientLoci
import SpecializingHK.PaperIII.Section4.BaseChangeKAux1
import SpecializingHK.PaperIII.Section4.BaseChangeKAux2

/-!
# Paper III, Section 4: base change (Proposition 4.7)

* `K0.baseChange k'`: the base change `K_0^{(exp)}(Var_k) → K_0^{(exp)}(Var_{k'})` along a field
  extension, `[Y, g] ↦ [(Y ×_k k')_red, g]`, a ring homomorphism preserving `𝕃`; `KR.baseChangePt`
  on `𝐊_k → 𝐊_{k'}`.
* **Proposition 4.7 (1)**: for a base `𝕊 ⊆ K`, `μ_K` composed with the base change
  `K^⋄_𝕊 → K^⋄_K` (and `KRC_𝕊 → KRC_K`) of paper III §3.1 is a ring homomorphism (`muKBase`,
  `muKRCBase`).
* **Proposition 4.7 (2)**: for `k ⊆ k'` and `K_{k'} = k'((t))` embedded over `K`,
  `μ_{K_{k'}}(x) = (μ_K(x))_{k'}`.
* **Proposition 4.7 (3)**: for `K_2 = k((s))`, `s^2 = t`, `μ_{K_2}` differs from `μ_K` on
  `K^⋄_K`: for `δ = -v(t)/2`, `μ_K(𝐜_δ) = μ_K(𝐨_δ)` while `μ_{K_2}(𝐜_δ) = 𝕃 μ_{K_2}(𝐨_δ)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language Polynomial
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecializingHK.PaperI.Section2
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

/-! ### Base change of Grothendieck rings along a field extension -/

section VarBaseChange

variable {k : Type} [Field k] (k' : Type) [Field k'] [Algebra k k'] {e : Bool}

/-- **Base change** `K_0^{(exp)}(Var_k) → K_0^{(exp)}(Var_{k'})`, `[Y, g] ↦ [(Y ×_k k')_red, g]`. -/
def K0.baseChange : K0 (ConsSet.pt k) e →+* K0 (ConsSet.pt k') e :=
  { K0.baseChangeAdd k' with
    map_one' := K0.baseChangeAdd_one k'
    map_mul' := K0.baseChangeAdd_mul k' }

theorem K0.baseChange_cls (Y : Adm (ConsSet.pt k) e) :
    K0.baseChange k' (K0.cls Y) =
      K0.cls (⟨Y.1.baseChange k', RelVar.baseChange_admissible k' Y.1 Y.2⟩ :
        Adm (ConsSet.pt k') e) :=
  K0.baseChangeAdd_cls k' Y

theorem K0.baseChange_L : K0.baseChange (e := e) k' (K0.L (ConsSet.pt k) e) = K0.L (ConsSet.pt k') e :=
  K0.baseChangeAdd_L k'

/-- Base change as a `ℤ[X]`-algebra homomorphism. -/
def K0.baseChangeAlg : K0 (ConsSet.pt k) e →ₐ[ℤ[X]] K0 (ConsSet.pt k') e :=
  { K0.baseChange k' with
    commutes' := fun p => by
      have h : ((K0.baseChange (e := e) k').comp
          (algebraMap ℤ[X] (K0 (ConsSet.pt k) e))).toIntAlgHom =
          (algebraMap ℤ[X] (K0 (ConsSet.pt k') e)).toIntAlgHom :=
        Polynomial.algHom_ext (by
          change K0.baseChange (e := e) k' (algebraMap ℤ[X] (K0 (ConsSet.pt k) e) X) =
            algebraMap ℤ[X] (K0 (ConsSet.pt k') e) X
          rw [K0.algebraMap_X, K0.algebraMap_X]
          exact K0.baseChange_L (k := k) (e := e) k')
      exact DFunLike.congr_fun h p }

/-- **Base change `𝐊_k → 𝐊_{k'}`** (and `𝐊^exp_k → 𝐊^exp_{k'}`). -/
def KR.baseChangePt : KR (K0 (ConsSet.pt k) e) →+* KR (K0 (ConsSet.pt k') e) :=
  KR.map (K0.baseChangeAlg k')

end VarBaseChange

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- **Proposition 4.7 (1).** For a base `𝕊 ⊆ K` (a set of parameters contained in `K`), `μ_K`
composed with the base change `K^⋄_𝕊 → K^⋄_K` is a ring homomorphism. -/
def muKBase (T : Set M) (hT : T ⊆ (L.S.base : Set M)) :
    SpecializingHK.PaperIII.Section3.KD L.hc T →+* KVarPt k :=
  L.muK.comp (Bounded.baseChange L.hc (ModelValueGroup M) hT)

/-- **Proposition 4.7 (1)**, on `KRC`. -/
def muKRCBase (T : Set M) (hT : T ⊆ (L.S.base : Set M)) :
    SpecializingHK.PaperIII.Section3.KRC L.hc T →+* KVarPt k :=
  L.muKRC.comp (Bounded.baseChangeKRC L.hc (ModelValueGroup M) hT)

/-- **Proposition 4.7 (2).** For a field extension `k ⊆ k'` and `K_{k'} = k'((t))` embedded over `K`,
`μ_{K_{k'}}(x) = (μ_K(x))_{k'}` for `x ∈ K^⋄_K` (regarded over `K_{k'}` by base change). -/
theorem proposition_4_7_2 (k' : Type) [Field k'] [CharZero k'] [Algebra k k'] (E : L.Ext k')
    (x : L.KDK) :
    E.LF.muK (Bounded.baseChange L.hc (ModelValueGroup M) E.base_le x) =
      KR.baseChangePt k' (L.muK x) := by
  have heq :
      E.LF.muK.comp (Bounded.baseChange L.hc (ModelValueGroup M) E.base_le) =
        (KR.baseChangePt k').comp L.muK := by
    apply DiamondIntegral.Section7.DiamondRing.hom_ext
    intro n A
    obtain ⟨a, hA⟩ := SpecializingHK.PaperI.Section5.exists_diamond_chart_lift L.hc
      modelValued_compatible L.S A
    have hcls : Bounded.cls L.hc A =
        Bounded.cls L.hc (SpecializingHK.PaperI.Section5.diamondLiftObject L.hc
          modelValued_compatible L.S a) :=
      DiamondIntegral.Section7.DiamondRing.ringClass_iso (ModelValueGroup M) L.hc _ hA
    change E.LF.muK (Bounded.baseChange L.hc (ModelValueGroup M) E.base_le (Bounded.cls L.hc A)) =
      KR.baseChangePt k' (L.muK (Bounded.cls L.hc A))
    rw [hcls, Bounded.baseChange_cls, E.extObj_diamondLiftObject a,
      E.LF.muK_diamondLiftObject (extBoundedChart E.base_le a), L.muK_diamondLiftObject a,
      map_mul, KR.baseChangePt, KR.map_L]
    congr 1
    unfold evZ
    have hfin : (Function.support (fun p : (Fin a.arity → WithTop ℤ) × ℚ =>
        Kι _ false (L.evClass a p.1 p.2) * KL _ false (-p.2))).Finite := by
      refine (L.evZ_finite a).subset fun p hp => ?_
      by_contra hne
      apply hp
      have hempty : L.evSet a p.1 p.2 = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have h0 : L.evClass a p.1 p.2 = 0 := by
        unfold evClass
        let _ := L.residueAlgebra
        rw [resClass_congr L.hc L.S.model00 L.S.base L.setup_residueField hempty
            (L.evSet_resDef a p.1 p.2) (by rw [← hempty]; exact L.evSet_resDef a p.1 p.2),
          L.resClass_empty]
      dsimp only
      rw [h0, map_zero, zero_mul]
    rw [map_finsum _ hfin]
    refine finsum_congr fun p => ?_
    rw [map_mul, KR.map_ι, KR.map_L]
    change Kι _ false (E.LF.evClass (extBoundedChart E.base_le a) p.1 p.2) * KL _ false (-p.2) =
      Kι _ false (K0.baseChangeAdd k' (L.evClass a p.1 p.2)) * KL _ false (-p.2)
    rw [E.evClass_extBoundedChart a p.1 p.2]
  exact RingHom.congr_fun heq x

/-- **Proposition 4.7 (3).** Let `K_2 = k((s))` with `s^2 = t`, embedded over `K` (a setting for the
same field `k` whose uniformizer squares to the one of `K`), with `μ_{K_2}` normalized by
`v(s) = 1`. For `δ = -v(t)/2`, `μ_K(𝐜_δ) = μ_K(𝐨_δ)`, whereas `μ_{K_2}(𝐜_δ) = 𝕃 μ_{K_2}(𝐨_δ)`. -/
theorem proposition_4_7_3 (L2 : LaurentSetting k M) (hL2 : L2.t ^ 2 = L.t)
    (hle : L.S.base ≤ L2.S.base) :
    L.muK (L.cK (-1 / 2)) = L.muK (L.oK (-1 / 2)) ∧
    L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (L.cK (-1 / 2))) =
      KL _ false 1 * L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (L.oK (-1 / 2))) := by
  refine ⟨L.proposition_4_6_3_half.2.trans L.proposition_4_6_3_half.1.symm, ?_⟩
  have hγ : L.ratValue (-1 / 2) = L2.ratValue ((-1 : ℤ) : ℚ) :=
    ratValue_neg_half_eq_neg_one L L2 hL2
  have hc_congr : ∀ {γ₁ γ₂ : SpecializingHK.PaperI.Section2.Γ M} (_ : γ₁ = γ₂)
      (h₁ : Bounded.GammaNamed (L2.S.base : Set M) γ₁)
      (h₂ : Bounded.GammaNamed (L2.S.base : Set M) γ₂),
      Bounded.cD L2.hc (ModelValueGroup M) h₁ = Bounded.cD L2.hc (ModelValueGroup M) h₂ := by
    rintro _ _ rfl _ _; rfl
  have ho_congr : ∀ {γ₁ γ₂ : SpecializingHK.PaperI.Section2.Γ M} (_ : γ₁ = γ₂)
      (h₁ : Bounded.GammaNamed (L2.S.base : Set M) γ₁)
      (h₂ : Bounded.GammaNamed (L2.S.base : Set M) γ₂),
      Bounded.oD L2.hc (ModelValueGroup M) h₁ = Bounded.oD L2.hc (ModelValueGroup M) h₂ := by
    rintro _ _ rfl _ _; rfl
  have hc : Bounded.baseChange L.hc (ModelValueGroup M) hle (L.cK (-1 / 2)) =
      L2.cK ((-1 : ℤ) : ℚ) :=
    (Bounded.baseChange_cD L.hc (ModelValueGroup M) hle _).trans
      (hc_congr hγ _ (L2.gammaNamed_ratValue _))
  have ho : Bounded.baseChange L.hc (ModelValueGroup M) hle (L.oK (-1 / 2)) =
      L2.oK ((-1 : ℤ) : ℚ) :=
    (Bounded.baseChange_oD L.hc (ModelValueGroup M) hle _).trans
      (ho_congr hγ _ (L2.gammaNamed_ratValue _))
  rw [hc, ho, (L2.proposition_4_6_2 (-1)).2.2, (L2.proposition_4_6_2 (-1)).2.1,
    KL, KL, KL, ← KR.L_add]
  congr 1
  norm_num

end LaurentSetting

end SpecializingHK.PaperIII.Section4
