import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundContext
import Section3.RVOperations
import Section3.SortedInverseClosure

/-!
# The setting of paper I, §2.1: the ambient model and bases

Paper I works in a sufficiently saturated model `𝕌` of `ACVF` (equicharacteristic zero) in the
two-sorted language `L_RV`, over a *base* `𝕊`: a substructure that is VF-generated
(`RV_∞(𝕊) = rv(VF(𝕊))`), definably closed, and whose value group `Γ(𝕊)` is nontrivial.

## Encoding

* `𝕌` is a tagged one-sorted `L_RV`-structure `M` with `M ⊨ Axioms.ACVF` (special-transformations
  and ACVF-QE). "Sufficiently saturated" is made precise as in the providers: `κ`-saturated and
  strongly `κ`-homogeneous for an uncountable `κ`, with the base of size `< κ`.
* The sorts are those of Fubini-theorems / diamond-integral (`DiamondIntegral.Section2`):
  `VF M`, `RVInfinity M = RV_∞ = RV ∪ {∞}`, `RV M = RV = RV_∞ \ {∞}`, the value group `Gamma M` (written
  multiplicatively; its order is the paper's: `Values.GammaTop` is the order dual of the range of
  Mathlib's multiplicative valuation, so `∞ = val 0` is the top element), and `Mixed M n m = VF^n × RV_∞^m`.
* `valueGroup S = Γ(S) = vrv(RV(S))` is the actual value group of `S`;
  `divisibleHull S = ℚ ⊗ Γ(S)` is its divisible hull inside `Γ`. The two are kept apart.
* `PaperBase M` packages the ambient and a base. `PaperBase.toGammaGroundContext` is the
  diamond-integral/Fubini context whose real part is `S` and whose Γ-names are exactly `Γ(S)`;
  since every element of `Γ(S)` is the value of a point of `S`, definability over this context is
  `S`-definability. `PaperBase.toBaseContext` is the special-transformations / integration-in-ACVF
  context with the same model and base.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open SpecialTransformations.Milestone0.Transfer

namespace SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- The value group `Γ = Γ(𝕌)` (multiplicative notation). -/
abbrev Γ (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] : Type := Values.Gamma (M := M)

/-- `Γ(S) = vrv(RV(S))`, the actual value group of a set `S` of parameters. -/
def valueGroup (S : Set M) : Set (Γ M) :=
  {γ | ∃ t : DiamondIntegral.Section2.RV M, t.val.val ∈ S ∧
    DiamondIntegral.Section2.rvFiniteValue t = γ}

/-- `ℚ ⊗ Γ(S)`, the divisible hull of `Γ(S)` inside the divisible group `Γ`. -/
def divisibleHull (S : Set M) : Set (Γ M) :=
  {γ | ∃ n : ℕ, 0 < n ∧ γ ^ n ∈ valueGroup S}

theorem valueGroup_subset_divisibleHull (S : Set M) : valueGroup S ⊆ divisibleHull S :=
  fun γ hγ => ⟨1, Nat.one_pos, by simpa using hγ⟩

/-- `S` is VF-generated in the sense of paper I: `RV_∞(S) = rv(VF(S))` (every RV point of `S`,
including `∞ = rv 0`, is the leading term of a field point of `S`). -/
def IsVFGenerated (S : Set M) : Prop :=
  ∀ t ∈ S, iRV t → ∃ a ∈ S, iVF a ∧ iRv a = t

/-- A base (paper I, §2.1): a substructure that is VF-generated, definably closed, and has
nontrivial value group `Γ(S)`. -/
structure IsBase (S : LRV.Substructure M) : Prop where
  vfGenerated : IsVFGenerated (S : Set M)
  dclClosed : definableClosure (S : Set M) ⊆ (S : Set M)
  nontrivial : ∃ γ ∈ valueGroup (S : Set M), γ ≠ 1

/-- The standing setting of paper I: a sufficiently saturated (here `κ`-saturated and strongly
`κ`-homogeneous, `κ` uncountable) model of `ACVF(0,0)` and a small base `S`. -/
structure PaperBase (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] where
  model00 : M ⊨ Axioms.ACVF00
  κ : Cardinal
  uncountable : Cardinal.aleph0 < κ
  saturated : Saturated M κ
  homogeneous : StronglyHomogeneous M κ
  /-- the base `𝕊` -/
  base : LRV.Substructure M
  small : Cardinal.mk base < κ
  isBase : IsBase base

namespace PaperBase

open DiamondIntegral.Section2 (RV rvZero rvFiniteValue rvFiniteValue_val)

variable (S : PaperBase M)

private theorem rvZero_eq_zero : rvZero M = (0 : CanonicalRV.RVSort M) :=
  Subtype.ext RVOperations.zero_val.symm

private theorem rv_one_mem : (1 : CanonicalRV.RVSort M).val ∈ S.base := by
  rw [RVOperations.one_val]
  exact S.base.fun_mem Fn.rvOne Fin.elim0 (fun i => i.elim0)

/-- `Γ(S)` is a subgroup of `Γ`: `RV(S) = RV_∞(S) \ {∞}` is closed under the (named) RV operations. -/
def valueSubgroup : Subgroup (Γ M) where
  carrier := valueGroup (S.base : Set M)
  mul_mem' := by
    rintro _ _ ⟨t, ht, rfl⟩ ⟨u, hu, rfl⟩
    have ht₀ : t.val ≠ 0 := by simpa only [rvZero_eq_zero] using t.property
    have hu₀ : u.val ≠ 0 := by simpa only [rvZero_eq_zero] using u.property
    let tu : RV M := ⟨t.val * u.val, fun h => mul_ne_zero ht₀ hu₀ (h.trans rvZero_eq_zero)⟩
    refine ⟨tu, ?_, ?_⟩
    · change (t.val * u.val).val ∈ S.base
      rw [RVOperations.mul_val]
      exact S.base.fun_mem Fn.rvMul ![t.val.val, u.val.val] (by
        intro i
        fin_cases i
        · exact ht
        · exact hu)
    · apply Subtype.ext
      rw [rvFiniteValue_val, Values.gamma_val_mul, rvFiniteValue_val, rvFiniteValue_val]
      exact RVOperations.vrv_mul t.val u.val
  one_mem' := by
    let one : RV M := ⟨1, by rw [rvZero_eq_zero]; exact one_ne_zero⟩
    refine ⟨one, S.rv_one_mem, Subtype.ext ?_⟩
    rw [rvFiniteValue_val, Values.gamma_val_one]
    exact RVOperations.vrv_one
  inv_mem' := by
    rintro _ ⟨t, ht, rfl⟩
    have ht₀ : t.val ≠ 0 := by simpa only [rvZero_eq_zero] using t.property
    let u : RV M := ⟨t.val⁻¹, fun h => inv_ne_zero ht₀ (h.trans rvZero_eq_zero)⟩
    refine ⟨u, ?_, ?_⟩
    · change (t.val⁻¹).val ∈ S.base
      rw [RVOperations.inv_val]
      exact S.base.fun_mem Fn.rvInv ![t.val.val] (by intro i; fin_cases i; exact ht)
    · apply Subtype.ext
      rw [rvFiniteValue_val, Values.gamma_val_inv, rvFiniteValue_val]
      exact map_inv₀ RVOperations.vrvHom t.val

theorem coe_valueSubgroup : (S.valueSubgroup : Set (Γ M)) = valueGroup (S.base : Set M) := rfl

/-- The VF part of a base is a field: it is closed under inverses because it is definably
closed. -/
theorem vf_inv_mem (x : VFType (M := M)) (hx : x.val ∈ S.base) : (x⁻¹).val ∈ S.base := by
  apply S.isBase.dclClosed
  exact ⟨.vf, definableClosureAt_vf_inv (S.base : Set M) x
    (definableClosureAt_of_mem hx x.property)⟩

/-- The VF-generated field base of the providers. -/
noncomputable def fieldBase : DiamondIntegral.Section2.VFGeneratedFieldBase S.base where
  toVFFieldBase := VFFieldBase.ofSubstructure S.base S.vf_inv_mem
  rv_lift := by
    intro t ht htRV
    obtain ⟨a, ha, haVF, hrv⟩ := S.isBase.vfGenerated t ht htRV
    exact ⟨⟨⟨a, haVF⟩, ha⟩, hrv⟩

/-- The diamond-integral / Fubini context of the base: real part `S`, Γ-names `Γ(S)`. -/
noncomputable def toGammaGroundContext : DiamondIntegral.Section3.GammaGroundContext M where
  model00 := S.model00
  κ := S.κ
  uncountable := S.uncountable
  saturated := S.saturated
  homogeneous := S.homogeneous
  real := S.base
  fieldBase := S.fieldBase
  gamma := S.valueSubgroup
  values_mem := fun t ht => ⟨t, ht, rfl⟩
  small_real := S.small
  small_gamma := by
    let points := {t : RV M // t.val.val ∈ S.base}
    let value (t : points) : S.valueSubgroup := ⟨rvFiniteValue t.val, t.val, t.property, rfl⟩
    have hvalue : Function.Surjective value := by
      intro γ
      obtain ⟨t, ht, hγ⟩ := γ.property
      exact ⟨⟨t, ht⟩, Subtype.ext hγ⟩
    let toBase (t : points) : S.base := ⟨t.val.val.val, t.property⟩
    have hbase : Function.Injective toBase := by
      intro t u h
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : S.base => (x : M)) h
    exact (Cardinal.mk_le_of_surjective hvalue).trans_lt
      ((Cardinal.mk_le_of_injective hbase).trans_lt S.small)
  nontrivial_gamma := by
    obtain ⟨γ, hγ, hne⟩ := S.isBase.nontrivial
    exact ⟨⟨γ, hγ⟩, hne⟩

@[simp] theorem toGammaGroundContext_real : S.toGammaGroundContext.real = S.base := rfl

@[simp] theorem toGammaGroundContext_gamma :
    (S.toGammaGroundContext.gamma : Set (Γ M)) = valueGroup (S.base : Set M) := rfl

/-- The special-transformations / integration-in-ACVF context of the base. -/
noncomputable def toBaseContext : BaseContext M where
  model00 := S.model00
  κ := S.κ
  uncountable := S.uncountable
  saturated := S.saturated
  homogeneous := S.homogeneous
  base := S.base
  small := S.small
  nontrivial_values := by
    obtain ⟨_, ⟨t, ht, rfl⟩, hne⟩ := S.isBase.nontrivial
    let one : CanonicalRV.RVSort M := 1
    refine ⟨⟨t.val.val, ht⟩, ⟨one.val, S.rv_one_mem⟩, t.val.property, one.property, ?_, ?_, ?_⟩
    · exact fun h => t.property (Subtype.ext h)
    · rw [RVOperations.one_val]
      exact RVCalc.rv_one_ne_zero hM
    · intro h
      apply hne
      apply Subtype.ext
      rw [rvFiniteValue_val, Values.gamma_val_one, ← RVOperations.vrv_one (M := M)]
      exact (Values.vrv_eq_iff t.val one).mpr h

@[simp] theorem toBaseContext_base : S.toBaseContext.base = S.base := rfl

end PaperBase

/-! ## Notation 2.1 -/

open DiamondIntegral.Section2 (VF RVInfinity Mixed tupleRV rvZero vfValue)

/-- `𝕊⟨a⟩ = dcl(𝕊, a)`. -/
def dclWith (S : Set M) {n : ℕ} (a : Fin n → M) : Set M :=
  definableClosure (S ∪ Set.range a)

/-- The trace `X(𝕄) = X ∩ (VF(𝕄)^n × RV_∞(𝕄)^m)` of a set `X ⊆ VF^n × RV_∞^m` in a set `N`. -/
def trace {n m : ℕ} (X : Set (Mixed M n m)) (N : Set M) : Set (Mixed M n m) :=
  {p | p ∈ X ∧ (∀ i, (p.1 i).val ∈ N) ∧ ∀ j, (p.2 j).val ∈ N}

/-- `γ^♯ = vrv⁻¹(γ) ⊆ RV`. -/
def gammaSharp (γ : Γ M) : Set (RVInfinity M) := {t | Values.vrv t = γ.val}

/-- `I^♯ = vrv⁻¹(I) ⊆ RV^m` for `I ⊆ Γ^m`. -/
def gammaSetSharp {m : ℕ} (I : Set (Fin m → Γ M)) : Set (Fin m → RVInfinity M) :=
  {t | ∃ γ ∈ I, ∀ i, Values.vrv (t i) = (γ i).val}

/-- `U^♯ = rv⁻¹(U) ⊆ VF^n` for `U ⊆ RV_∞^n`. -/
def rvSharp {n : ℕ} (U : Set (Fin n → RVInfinity M)) : Set (Fin n → VF M) :=
  {a | tupleRV M a ∈ U}

/-- The RV-polydisc `t^♯ × {s}` for `t ∈ RV_∞^n` and `s ∈ RV_∞^m`. -/
def rvPolydisc {n m : ℕ} (t : Fin n → RVInfinity M) (s : Fin m → RVInfinity M) :
    Set (Mixed M n m) :=
  {p | tupleRV M p.1 = t ∧ p.2 = s}

/-- An RV-polydisc `t^♯ × {s}` is degenerate if some coordinate of `t` is `∞`. -/
def IsDegenerate {n : ℕ} (t : Fin n → RVInfinity M) : Prop := ∃ i, t i = rvZero M

/-- The RV-hull `RVH(A)`: the union of the RV-polydiscs that meet `A`. -/
def rvHull {n m : ℕ} (A : Set (Mixed M n m)) : Set (Mixed M n m) :=
  ⋃ (t : Fin n → RVInfinity M) (s : Fin m → RVInfinity M)
    (_ : (rvPolydisc t s ∩ A).Nonempty), rvPolydisc t s

/-- `A` is an RV-pullback if `A = RVH(A)`. -/
def IsRVPullback {n m : ℕ} (A : Set (Mixed M n m)) : Prop := rvHull A = A

/-- The open cube `𝔬(a, γ) = {x | val(x_i - a_i) > γ for all i}`. The order of
`Values.GammaTop` is the paper's (the order dual of Mathlib's valuation order, with `∞ = val 0`
on top), so this is `γ < vfValue (x_i - a_i)`. -/
def openCube {n : ℕ} (a : Fin n → VF M) (γ : Γ M) : Set (Fin n → VF M) :=
  {x | ∀ i, γ.val < vfValue (x i - a i)}

/-- The closed cube `𝔠(a, γ) = {x | val(x_i - a_i) ≥ γ for all i}`. -/
def closedCube {n : ℕ} (a : Fin n → VF M) (γ : Γ M) : Set (Fin n → VF M) :=
  {x | ∀ i, γ.val ≤ vfValue (x i - a i)}

/-- The centre lies in the open cube (a check of the orientation of the order). -/
theorem mem_openCube_self {n : ℕ} (a : Fin n → VF M) (γ : Γ M) : a ∈ openCube a γ := by
  intro i
  rw [(DiamondIntegral.Section2.vfValue_eq_infinity_iff _).mpr (sub_self _)]
  exact lt_of_le_of_ne (Values.le_infinity _) γ.property

/-- The open cube is contained in the closed cube. -/
theorem openCube_subset_closedCube {n : ℕ} (a : Fin n → VF M) (γ : Γ M) :
    openCube a γ ⊆ closedCube a γ :=
  fun _ hx i => (hx i).le

/-- The projection `A_VF`. -/
def projVF {n m : ℕ} (A : Set (Mixed M n m)) : Set (Fin n → VF M) := Prod.fst '' A

/-- The projection `A_RV`. -/
def projRV {n m : ℕ} (A : Set (Mixed M n m)) : Set (Fin m → RVInfinity M) := Prod.snd '' A

/-- The fibre `A_a` over a VF tuple. -/
def fibreVF {n m : ℕ} (A : Set (Mixed M n m)) (a : Fin n → VF M) : Set (Fin m → RVInfinity M) :=
  {t | (a, t) ∈ A}

/-- The fibre `A_t` over an RV tuple. -/
def fibreRV {n m : ℕ} (A : Set (Mixed M n m)) (t : Fin m → RVInfinity M) : Set (Fin n → VF M) :=
  {a | (a, t) ∈ A}

/-- The RV-hull of a polydisc is the polydisc itself; RV-polydiscs are RV-pullbacks. -/
theorem isRVPullback_rvPolydisc {n m : ℕ} (t : Fin n → RVInfinity M) (s : Fin m → RVInfinity M) :
    IsRVPullback (rvPolydisc t s) := by
  change rvHull (rvPolydisc t s) = rvPolydisc t s
  ext p
  simp only [rvHull, Set.mem_iUnion]
  constructor
  · rintro ⟨u, v, ⟨q, hquv, hqts⟩, hp⟩
    exact ⟨hp.1.trans (hquv.1.symm.trans hqts.1), hp.2.trans (hquv.2.symm.trans hqts.2)⟩
  · intro hp
    exact ⟨t, s, ⟨p, hp, hp⟩, hp⟩

/-- `A ⊆ RVH(A)`. -/
theorem subset_rvHull {n m : ℕ} (A : Set (Mixed M n m)) : A ⊆ rvHull A := by
  intro p hp
  have hdisc : p ∈ rvPolydisc (tupleRV M p.1) p.2 := ⟨rfl, rfl⟩
  simp only [rvHull, Set.mem_iUnion]
  exact ⟨tupleRV M p.1, p.2, ⟨p, hdisc, hp⟩, hdisc⟩

end SpecializingHK.PaperI.Section2
