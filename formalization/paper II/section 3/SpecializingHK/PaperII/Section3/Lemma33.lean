import SpecializingHK.PaperII.Section3.Statements
import Section6.ConcreteHenselian
import Section6.ConcreteExtension
import Section6.NativePresentation
import Section3.MeanInBalls
import Section3.PolynomialLocal
import Section3.ValuedNeighbourhood
import Section3.FiniteCoding

/-!
# Paper II, Section 3: Lemma 3.3 from Proposition 3.2

This module proves `lemma33_of_prop32 : Prop32 → Lemma33` (Lemma 3.3 of
`paper/uniform-integration.tex`, `dcl:plus`):
1. `isHenselian_models_named`: a henselian substructure `𝕄` of a canonical model `𝕌 ⊨ ACVF(0,0)`
   is isomorphic as an `L_RV`-structure to the concrete leading-term model of `(VF(𝕄), v|_𝕄)`,
   hence satisfies `HenselianTheory.canonicalHen00`, and its `RV`-only expansion `𝕄⁺` with
   constants from `𝕊 ≤ 𝕄` satisfies `HenselianTheory.named E 𝕊'`.
2. `one_coord_finite_definable`: for each `VF` coordinate `b₀` of `b`, applying `Prop32` to a
   formula defining `{b₀}` in `𝕄⁺` over `(𝕊, a)` yields polynomials `P_1, …, P_r` over `VF(𝕊)` such
   that `y = b₀` in `VF(𝕄)` is determined by `(rv(P_l(a_VF, y)))_l`. At least one `P_l(a_VF, Y)` is
   nonzero as a polynomial over `VF(𝕊, a)` and vanishes at `b₀` (otherwise, by continuity of
   polynomials and infinitude of valued neighbourhoods in the nontrivially valued field `VF(𝕄)`,
   every `rv(P_l(a_VF, ·))` would be constant on an infinite subset of `VF(𝕄)`), placing `b₀` in a
   finite subset of `VF(𝕌)` definable in `L_RV` over `(𝕊, a)`.
3. `FiniteCoding.finite_coding_canonical` embeds the finite product of these sets injectively into
   a power of `RV_∞(𝕌)` via a map `g` definable over `(𝕊, a)`. By Fact I.3.2 (`𝕄` is definably
   closed in `𝕌`), `g(b_VF)` lies in `RV_∞(𝕄)`; by quantifier elimination in `ACVF` (`fullQE`),
   `{g(b_VF)}` is quantifier-free definable over `(𝕊, a, b)` and therefore definable in `𝕄⁺` over
   `(𝕊, a)`. Combining `g(b_VF)` with the `RV_∞` coordinates of `b` and dropping coordinates equal
   to `∞ = rv(0)` (`drop_rvZero`) produces the required tuple `e` in `RV(𝕄)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language Filter Topology
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecialTransformations.Section6

namespace SpecializingHK.PaperII.Section3

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3 SpecializingHK.PaperI.Section4

/-! ## General helpers -/

private theorem definable₁_singleton_of_mem {L : _root_.FirstOrder.Language} {M : Type}
    [L.Structure M] {A : Set M} {x : M} (hx : x ∈ A) :
    A.Definable₁ L {x} := by
  change A.Definable L {z : Fin 1 → M | z 0 = x}
  exact (Set.DefinableFun.proj (L := L) (A := A) (i := (0 : Fin 1))).ofPred_eq
    (L.definableFun_const (Fin 1) hx)

private theorem definable_singleton_tuple_of_coords {L : _root_.FirstOrder.Language} {M : Type}
    [L.Structure M] {A : Set M} {m : ℕ} {x : Fin m → M}
    (hx : ∀ j, A.Definable₁ L {x j}) :
    A.Definable L {x} := by
  have hj (j : Fin m) : A.Definable L {z : Fin m → M | z j ∈ ({x j} : Set M)} :=
    (hx j).preimage_comp (fun _ : Fin 1 => j)
  convert Set.definable_iInter_of_finite hj using 1
  ext z
  simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq, funext_iff]

private theorem definable_onExpansion {L₁ L₂ : _root_.FirstOrder.Language} {M : Type}
    [L₁.Structure M] [L₂.Structure M] (ϕ : L₁ →ᴸ L₂) [ϕ.IsExpansionOn M]
    {A : Set M} {m : ℕ} {s : Set (Fin m → M)} (hs : A.Definable L₁ s) :
    A.Definable L₂ s := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hs
  refine Set.definable_iff_exists_formula_sum.mpr ⟨ϕ.onFormula φ, ?_⟩
  ext x
  simp only [← hφ, LHom.realize_onFormula]

private theorem multiset_setOf_mem_finite {α : Type} (m : Multiset α) :
    {z : α | z ∈ m}.Finite := by
  refine Quotient.inductionOn m (fun l => ?_)
  induction l with
  | nil => exact Set.finite_empty.subset (fun _ hz => by cases hz)
  | cons a l ih =>
    refine ((Set.finite_singleton a).union ih).subset ?_
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzl
    · exact Or.inl rfl
    · exact Or.inr hzl

private theorem snoc_of_lt {α : Type} {n : ℕ} (p : Fin n → α) (y : α)
    (idx : Fin (n + 1)) (h : idx.val < n) :
    Fin.snoc (α := fun _ => α) p y idx = p ⟨idx.val, h⟩ :=
  (congrArg (Fin.snoc (α := fun _ => α) p y)
    (show idx = (⟨idx.val, h⟩ : Fin n).castSucc from Fin.ext rfl)).trans
    (Fin.snoc_castSucc (α := fun _ => α) y p ⟨idx.val, h⟩)

private theorem snoc_of_not_lt {α : Type} {n : ℕ} (p : Fin n → α) (y : α)
    (idx : Fin (n + 1)) (h : ¬ idx.val < n) :
    Fin.snoc (α := fun _ => α) p y idx = y := by
  have he : idx = Fin.last n :=
    Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ idx.isLt) (Nat.not_lt.mp h))
  rw [he]
  exact Fin.snoc_last (α := fun _ => α) y p

/-! ## Part 1: `𝕄⁺` with constants from `𝕊` models `T^+_𝕊` -/

private theorem isHenselian_models_canonicalHen00
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) (h00 : U ⊨ Axioms.ACVF00)
    (Mb : LRV.Substructure U) (hMb : Section3.IsHenselian Mb) :
    Mb ⊨ HenselianTheory.canonicalHen00 := by
  have : U ⊨ HenselianTheory.valuedField := Section4.valuedField_of_acvf
  let K := Section3.vfSubfield Mb hMb.isField
  let v := Section3.ambientValuation (M := U)
  let vK := v.comap K.subtype
  have : CharZero (VFType (M := U)) := charZero_of_inj_zero fun n hn => by
    by_contra hne
    exact Barycentre.natCast_ne_zero h00 n hne hn
  have : CharZero K := inferInstance
  have : CharZero (ConcreteRV.Residue vK) := by
    apply (CharZero.charZero_iff_forall_prime_ne_zero _).mpr
    intro p hp hz
    have hpw : vK (p : K) = 1 := by
      change v (K.subtype (p : K)) = 1
      rw [map_natCast]
      exact Barycentre.natCast_value_one v Values.presentation_compatible h00 p hp.ne_zero
    let z : vK.valuationSubring := p
    have hz' : IsLocalRing.residue vK.valuationSubring z = 0 := by
      simpa only [z, map_natCast] using hz
    have hsmall := (Valuation.mem_maximalIdeal_iff K vK).mp
      ((IsLocalRing.residue_eq_zero_iff z).mp hz')
    change vK (vK.valuationSubring.subtype z) < 1 at hsmall
    rw [show vK.valuationSubring.subtype z = (p : K) from
      map_natCast vK.valuationSubring.subtype p, hpw] at hsmall
    exact lt_irrefl _ hsmall
  have : HenselianLocalRing vK.valuationSubring := hMb.henselian
  have hnt : ∃ a : K, a ≠ 0 ∧ vK a < 1 := by
    obtain ⟨x, hx, hx0, hx1⟩ := hMb.nontrivial
    let a : K := ⟨x, (Section3.mem_vfSubfield hMb.isField x).mpr hx⟩
    have ha0 : a ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · exact ⟨a, ha0, hlt⟩
    · refine ⟨a⁻¹, inv_ne_zero ha0, ?_⟩
      change Section3.ambientValuation x⁻¹ < 1
      rw [Section3.ambientValuation.map_inv x]
      exact inv_lt_one_of_one_lt₀ hgt
  let sK : LRV.Structure (ConcreteValued.Carrier vK) := ConcreteValued.nativeStructure vK
  have hModelK : @Theory.Model LRV (ConcreteValued.Carrier vK) sK
      HenselianTheory.canonicalHen00 := by
    let _ := sK
    exact ConcreteValued.model_canonicalHen00 vK hnt
  let Φ := Section4.nativeVFMap (Embedding.refl LRV U)
  let w := v.comap Φ
  have hw (x y : NativeField.VF U) : NativeValuation.predV x y ↔ w x ≤ w y :=
    Values.presentation_compatible (Φ x) (Φ y)
  let ι : K →+* NativeField.VF U := (Section4.nativeVFEquiv U).symm.toRingHom.comp K.subtype
  let : Algebra K (NativeField.VF U) := ι.toAlgebra
  have hΦι (x : K) : Φ (ι x) = x.val := by
    apply Subtype.ext
    exact Section4.nativeVFEquiv_symm_val x.val
  have : vK.HasExtension w :=
    ⟨fun x y => by
      change vK x ≤ vK y ↔ v (Φ (ι x)) ≤ v (Φ (ι y))
      rw [hΦι, hΦι]
      rfl⟩
  let sw : LRV.Structure (ConcreteValued.Carrier w) := ConcreteValued.nativeStructure w
  let extEmb : @Language.Embedding LRV (ConcreteValued.Carrier vK) (ConcreteValued.Carrier w)
      sK sw := ConcreteValued.extension vK w
  let pres : @Language.Equiv LRV (ConcreteValued.Carrier w) U sw _ := by
    let _ := sw
    exact NativePresentation.presentation w hw (Section4.native_of_canonical hc)
  let g : @Language.Embedding LRV (ConcreteValued.Carrier vK) U sK _ := by
    let _ := sK
    let _ := sw
    exact pres.toEmbedding.comp extEmb
  have hg_vf (x : K) : g (Sum.inl x) = x.val.val := by
    change NativePresentation.pack w hw (Sum.inl (ι x)) = x.val.val
    exact Section4.nativeVFEquiv_symm_val x.val
  have hg_rv (x : K) : g (Sum.inr (RVCalc.rv vK x)) = iRv x.val.val := by
    let _ := sK
    have hm := g.map_fun Fn.rvMap (![Sum.inl x] : Fin 1 → ConcreteValued.Carrier vK)
    have harg : g ∘ (![Sum.inl x] : Fin 1 → ConcreteValued.Carrier vK) = ![x.val.val] := by
      funext i
      fin_cases i
      exact hg_vf x
    have hfun : @Structure.funMap LRV (ConcreteValued.Carrier vK) sK 1 Fn.rvMap ![Sum.inl x] =
        Sum.inr (RVCalc.rv vK x) := by
      change (if ∀ i : Fin 1, ConcreteValued.hasSort vK (Fn.argSort Fn.rvMap i) (![Sum.inl x] i)
        then ConcreteValued.functionValue vK Fn.rvMap ![Sum.inl x]
        else ConcreteValued.zeroOf vK (Fn.resSort Fn.rvMap)) = _
      have hs : ∀ i : Fin 1, ConcreteValued.hasSort vK (Fn.argSort Fn.rvMap i) (![Sum.inl x] i) := by
        intro i; fin_cases i; trivial
      split_ifs
      rfl
    rw [hfun, harg] at hm
    exact hm
  have hg_mem (z : ConcreteValued.Carrier vK) : g z ∈ Mb := by
    cases z with
    | inl x =>
      rw [hg_vf]
      exact x.property
    | inr q =>
      obtain ⟨x, rfl⟩ := ConcreteValued.rv_surjective vK q
      rw [hg_rv]
      exact Mb.fun_mem Fn.rvMap ![x.val.val] (fun i => by fin_cases i; exact x.property)
  have hg_surj : ∀ y : Mb, ∃ z : ConcreteValued.Carrier vK, g z = y.val := by
    intro y
    rcases TypedModelMap.sort_cover y.val with hy | hy
    · let x : K := ⟨⟨y.val, hy⟩, y.property⟩
      exact ⟨Sum.inl x, hg_vf x⟩
    · obtain ⟨a, ha_mem, ha_vf, ha_rv⟩ := hMb.vfGenerated y.val y.property hy
      let x : K := ⟨⟨a, ha_vf⟩, ha_mem⟩
      exact ⟨Sum.inr (RVCalc.rv vK x), (hg_rv x).trans ha_rv⟩
  let _ := sK
  let toMb : ConcreteValued.Carrier vK → Mb := fun z => ⟨g z, hg_mem z⟩
  have hbij : Function.Bijective toMb := by
    refine ⟨fun z₁ z₂ h => g.injective (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨z, hz⟩ := hg_surj y
    exact ⟨z, Subtype.ext hz⟩
  let eMb : ConcreteValued.Carrier vK ≃[LRV] Mb :=
    { toEquiv := _root_.Equiv.ofBijective toMb hbij
      map_fun' := fun {_} f z => Subtype.ext (g.map_fun f z)
      map_rel' := fun {_} r z => (Mb.subtype.map_rel r (toMb ∘ z)).symm.trans (g.map_rel r z) }
  exact (eMb.toElementaryEmbedding.theory_model_iff HenselianTheory.canonicalHen00).mp hModelK

private def subSubstructure {U : Type} [LRV.Structure U]
    (Mb S : LRV.Substructure U) : LRV.Substructure Mb :=
  S.comap Mb.subtype.toHom

private theorem isHenselian_models_named
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) (h00 : U ⊨ Axioms.ACVF00)
    (Mb : LRV.Substructure U) (hMb : Section3.IsHenselian Mb)
    (E : _root_.FirstOrder.Language.{0, 0}) [(Expanded E).Structure Mb]
    [(LHom.sumInl : LRV →ᴸ Expanded E).IsExpansionOn Mb]
    (hextra : Mb ⊨ HenselianTheory.extraSortAxioms E)
    (S : LRV.Substructure U) :
    Mb ⊨ HenselianTheory.named E (subSubstructure Mb S) := by
  let S' := subSubstructure Mb S
  have hHen : Mb ⊨ HenselianTheory.canonicalHen00 :=
    isHenselian_models_canonicalHen00 hc h00 Mb hMb
  have hExp : Mb ⊨ HenselianTheory.expanded E :=
    Theory.model_union_iff.mpr
      ⟨(LHom.onTheory_model (LHom.sumInl : LRV →ᴸ Expanded E)
        HenselianTheory.canonicalHen00).mpr hHen, hextra⟩
  have hLeft : Mb ⊨ ((Expanded E).lhomWithConstants (S' : Set Mb)).onTheory
      (HenselianTheory.expanded E) :=
    (LHom.onTheory_model ((Expanded E).lhomWithConstants (S' : Set Mb))
      (HenselianTheory.expanded E)).mpr hExp
  have : (HenselianTheory.namedNativeInclusion E S').IsExpansionOn Mb := by
    constructor
    · intro n f x
      rcases f with f | f
      · exact ((LHom.sumInl : LRV →ᴸ Expanded E).map_onFunction f x)
      · cases n with
        | zero => rfl
        | succ n => exact isEmptyElim f
    · intro n r x
      rcases r with r | r
      · exact ((LHom.sumInl : LRV →ᴸ Expanded E).map_onRelation r x)
      · exact isEmptyElim r
  have hDiag : Mb ⊨ SubstructureTheory.atomicDiagram S' := by
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with ⟨_, h⟩ | ⟨_, _, rfl, h⟩ <;> exact h
  have hRight : Mb ⊨ (HenselianTheory.namedNativeInclusion E S').onTheory
      (SubstructureTheory.atomicDiagram S') :=
    (LHom.onTheory_model (HenselianTheory.namedNativeInclusion E S')
      (SubstructureTheory.atomicDiagram S')).mpr hDiag
  exact Theory.model_union_iff.mpr ⟨hLeft, hRight⟩

/-! ## Part 2: The one-coordinate claim -/

private theorem sub_iRV_iff {U : Type} [LRV.Structure U] (Mb : LRV.Substructure U) (z : Mb) :
    iRV z ↔ iRV (z : U) := by
  have h : Mb.subtype ∘ (![z] : Fin 1 → Mb) = ![(z : U)] := by
    funext i; fin_cases i; rfl
  simpa only [iRV, h] using (Mb.subtype.map_rel Rel.memRV ![z]).symm

private theorem tagEval_vf_of_iVF {U : Type} [LRV.Structure U] (Mb : LRV.Substructure U)
    (E : _root_.FirstOrder.Language.{0, 0}) [(Expanded E).Structure Mb]
    [(LHom.sumInl : LRV →ᴸ Expanded E).IsExpansionOn Mb] {z : Mb} (hz : iVF (z : U)) :
    ExpandedLogic.tagEval (E := E) .vf z :=
  ((LHom.sumInl : LRV →ᴸ Expanded E).map_onRelation Rel.memVF ![z]).mpr
    ((Section4.map_iVF Mb.subtype z).mp hz)

private theorem tagEval_rv_of_iRV {U : Type} [LRV.Structure U] (Mb : LRV.Substructure U)
    (E : _root_.FirstOrder.Language.{0, 0}) [(Expanded E).Structure Mb]
    [(LHom.sumInl : LRV →ᴸ Expanded E).IsExpansionOn Mb] {z : Mb} (hz : iRV (z : U)) :
    ExpandedLogic.tagEval (E := E) .rv z :=
  ((LHom.sumInl : LRV →ᴸ Expanded E).map_onRelation Rel.memRV ![z]).mpr
    ((sub_iRV_iff Mb z).mpr hz)

private def zeroMb {U : Type} [LRV.Structure U] (Mb : LRV.Substructure U) : Mb :=
  ⟨iVFZero, by
    have he : (iVFZero : U) = Structure.funMap (L := LRV) Fn.vfZero Fin.elim0 :=
      congrArg (Structure.funMap (L := LRV) Fn.vfZero) (Subsingleton.elim _ _)
    rw [he]
    exact Mb.fun_mem Fn.vfZero Fin.elim0 (fun i => i.elim0)⟩

private def inftyMb {U : Type} [LRV.Structure U] (Mb : LRV.Substructure U) : Mb :=
  ⟨iRVZero, by
    have he : (iRVZero : U) = Structure.funMap (L := LRV) Fn.rvZero Fin.elim0 :=
      congrArg (Structure.funMap (L := LRV) Fn.rvZero) (Subsingleton.elim _ _)
    rw [he]
    exact Mb.fun_mem Fn.rvZero Fin.elim0 (fun i => i.elim0)⟩

private def vfProj {U : Type} [LRV.Structure U] {n : ℕ}
    (Mb : LRV.Substructure U) (a : Fin n → Mb) : Fin n → Mb :=
  fun i => if iVF (a i : U) then a i else zeroMb Mb

private def rvProj {U : Type} [LRV.Structure U] {n : ℕ}
    (Mb : LRV.Substructure U) (a : Fin n → Mb) : Fin n → Mb :=
  fun i => if iRV (a i : U) then a i else inftyMb Mb

private def polyToLRVTerm {U : Type} [LRV.Structure U]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    {n : ℕ} (a : Fin n → Mb) :
    (Expanded E)[[(subSubstructure Mb S : Set Mb)]].Term (Fin (n + 1)) →
      LRV.Term (↥((S : Set U) ∪ Set.range (fun i => (a i : U))) ⊕ Fin 1)
  | .var idx =>
    if h : idx.val < n then
      let i : Fin n := ⟨idx.val, h⟩
      if iVF (a i : U) then
        Term.var (Sum.inl ⟨(a i : U), Or.inr ⟨i, rfl⟩⟩)
      else
        Term.func Fn.vfZero Fin.elim0
    else
      Term.var (Sum.inr 0)
  | .func (l := l) fn ts =>
    match l, fn, ts with
    | 0, Sum.inr b, _ =>
      Term.var (Sum.inl ⟨((b : Mb) : U), Or.inl b.property⟩)
    | _ + 1, Sum.inr b, _ => isEmptyElim b
    | _, Sum.inl (Sum.inr _), _ => Term.func Fn.vfZero Fin.elim0
    | _, Sum.inl (Sum.inl .vfZero), _ => Term.func Fn.vfZero Fin.elim0
    | _, Sum.inl (Sum.inl .vfOne), _ => Term.func Fn.vfOne Fin.elim0
    | _, Sum.inl (Sum.inl .vfAdd), ts =>
      Term.func Fn.vfAdd ![polyToLRVTerm a (ts 0), polyToLRVTerm a (ts 1)]
    | _, Sum.inl (Sum.inl .vfNeg), ts =>
      Term.func Fn.vfNeg ![polyToLRVTerm a (ts 0)]
    | _, Sum.inl (Sum.inl .vfMul), ts =>
      Term.func Fn.vfMul ![polyToLRVTerm a (ts 0), polyToLRVTerm a (ts 1)]
    | _, Sum.inl (Sum.inl .rvMap), _ => Term.func Fn.vfZero Fin.elim0
    | _, Sum.inl (Sum.inl .rvZero), _ => Term.func Fn.vfZero Fin.elim0
    | _, Sum.inl (Sum.inl .rvOne), _ => Term.func Fn.vfZero Fin.elim0
    | _, Sum.inl (Sum.inl .rvMul), _ => Term.func Fn.vfZero Fin.elim0
    | _, Sum.inl (Sum.inl .rvInv), _ => Term.func Fn.vfZero Fin.elim0
    | _, Sum.inl (Sum.inl .kAdd), _ => Term.func Fn.vfZero Fin.elim0
    | _, Sum.inl (Sum.inl .kNeg), _ => Term.func Fn.vfZero Fin.elim0

private theorem polyToLRVTerm_con {U : Type} [LRV.Structure U]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    {n : ℕ} (a : Fin n → Mb) (b : ↥(subSubstructure Mb S : Set Mb)) :
    polyToLRVTerm (E := E) a (((Expanded E).con b).term) =
      Term.var (Sum.inl ⟨((b : Mb) : U), Or.inl b.property⟩) := rfl

private theorem polyToLRVTerm_vfZero {U : Type} [LRV.Structure U]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    {n : ℕ} (a : Fin n → Mb)
    (ts : Fin 0 → (Expanded E)[[(subSubstructure Mb S : Set Mb)]].Term (Fin (n + 1))) :
    polyToLRVTerm a (Term.func (Sum.inl (Sum.inl Fn.vfZero)) ts) =
      Term.func Fn.vfZero Fin.elim0 := rfl

private theorem polyToLRVTerm_vfOne {U : Type} [LRV.Structure U]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    {n : ℕ} (a : Fin n → Mb)
    (ts : Fin 0 → (Expanded E)[[(subSubstructure Mb S : Set Mb)]].Term (Fin (n + 1))) :
    polyToLRVTerm a (Term.func (Sum.inl (Sum.inl Fn.vfOne)) ts) =
      Term.func Fn.vfOne Fin.elim0 := rfl

private theorem polyToLRVTerm_vfAdd {U : Type} [LRV.Structure U]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    {n : ℕ} (a : Fin n → Mb)
    (ts : Fin 2 → (Expanded E)[[(subSubstructure Mb S : Set Mb)]].Term (Fin (n + 1))) :
    polyToLRVTerm a (Term.func (Sum.inl (Sum.inl Fn.vfAdd)) ts) =
      Term.func Fn.vfAdd ![polyToLRVTerm a (ts 0), polyToLRVTerm a (ts 1)] := rfl

private theorem polyToLRVTerm_vfNeg {U : Type} [LRV.Structure U]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    {n : ℕ} (a : Fin n → Mb)
    (ts : Fin 1 → (Expanded E)[[(subSubstructure Mb S : Set Mb)]].Term (Fin (n + 1))) :
    polyToLRVTerm a (Term.func (Sum.inl (Sum.inl Fn.vfNeg)) ts) =
      Term.func Fn.vfNeg ![polyToLRVTerm a (ts 0)] := rfl

private theorem polyToLRVTerm_vfMul {U : Type} [LRV.Structure U]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    {n : ℕ} (a : Fin n → Mb)
    (ts : Fin 2 → (Expanded E)[[(subSubstructure Mb S : Set Mb)]].Term (Fin (n + 1))) :
    polyToLRVTerm a (Term.func (Sum.inl (Sum.inl Fn.vfMul)) ts) =
      Term.func Fn.vfMul ![polyToLRVTerm a (ts 0), polyToLRVTerm a (ts 1)] := rfl

private def polyToUnivariate {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    {n : ℕ} (a : Fin n → Mb) :
    (Expanded E)[[(subSubstructure Mb S : Set Mb)]].Term (Fin (n + 1)) →
      Polynomial (vfParameterField ((S : Set U) ∪ Set.range (fun i => (a i : U))))
  | .var idx =>
    if h : idx.val < n then
      let i : Fin n := ⟨idx.val, h⟩
      if hvf : iVF (a i : U) then
        Polynomial.C ⟨⟨(a i : U), hvf⟩, Subfield.subset_closure (Or.inr ⟨i, rfl⟩)⟩
      else
        0
    else
      Polynomial.X
  | .func (l := l) fn ts =>
    match l, fn, ts with
    | 0, Sum.inr b, _ =>
      if hvf : iVF ((b : Mb) : U) then
        Polynomial.C ⟨⟨((b : Mb) : U), hvf⟩, Subfield.subset_closure (Or.inl b.property)⟩
      else
        0
    | _ + 1, Sum.inr b, _ => isEmptyElim b
    | _, Sum.inl (Sum.inr _), _ => 0
    | _, Sum.inl (Sum.inl .vfZero), _ => 0
    | _, Sum.inl (Sum.inl .vfOne), _ => 1
    | _, Sum.inl (Sum.inl .vfAdd), ts =>
      polyToUnivariate a (ts 0) + polyToUnivariate a (ts 1)
    | _, Sum.inl (Sum.inl .vfNeg), ts =>
      -polyToUnivariate a (ts 0)
    | _, Sum.inl (Sum.inl .vfMul), ts =>
      polyToUnivariate a (ts 0) * polyToUnivariate a (ts 1)
    | _, Sum.inl (Sum.inl .rvMap), _ => 0
    | _, Sum.inl (Sum.inl .rvZero), _ => 0
    | _, Sum.inl (Sum.inl .rvOne), _ => 0
    | _, Sum.inl (Sum.inl .rvMul), _ => 0
    | _, Sum.inl (Sum.inl .rvInv), _ => 0
    | _, Sum.inl (Sum.inl .kAdd), _ => 0
    | _, Sum.inl (Sum.inl .kNeg), _ => 0

private theorem polyToUnivariate_con {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    {n : ℕ} (a : Fin n → Mb) (b : ↥(subSubstructure Mb S : Set Mb)) :
    polyToUnivariate (E := E) a (((Expanded E).con b).term) =
      if hvf : iVF ((b : Mb) : U) then
        Polynomial.C ⟨⟨((b : Mb) : U), hvf⟩, Subfield.subset_closure (Or.inl b.property)⟩
      else 0 := rfl

private theorem polyToUnivariate_vfZero {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    {n : ℕ} (a : Fin n → Mb)
    (ts : Fin 0 → (Expanded E)[[(subSubstructure Mb S : Set Mb)]].Term (Fin (n + 1))) :
    polyToUnivariate a (Term.func (Sum.inl (Sum.inl Fn.vfZero)) ts) = 0 := rfl

private theorem polyToUnivariate_vfOne {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    {n : ℕ} (a : Fin n → Mb)
    (ts : Fin 0 → (Expanded E)[[(subSubstructure Mb S : Set Mb)]].Term (Fin (n + 1))) :
    polyToUnivariate a (Term.func (Sum.inl (Sum.inl Fn.vfOne)) ts) = 1 := rfl

private theorem polyToUnivariate_vfAdd {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    {n : ℕ} (a : Fin n → Mb)
    (ts : Fin 2 → (Expanded E)[[(subSubstructure Mb S : Set Mb)]].Term (Fin (n + 1))) :
    polyToUnivariate a (Term.func (Sum.inl (Sum.inl Fn.vfAdd)) ts) =
      polyToUnivariate a (ts 0) + polyToUnivariate a (ts 1) := rfl

private theorem polyToUnivariate_vfNeg {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    {n : ℕ} (a : Fin n → Mb)
    (ts : Fin 1 → (Expanded E)[[(subSubstructure Mb S : Set Mb)]].Term (Fin (n + 1))) :
    polyToUnivariate a (Term.func (Sum.inl (Sum.inl Fn.vfNeg)) ts) =
      -polyToUnivariate a (ts 0) := rfl

private theorem polyToUnivariate_vfMul {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    {n : ℕ} (a : Fin n → Mb)
    (ts : Fin 2 → (Expanded E)[[(subSubstructure Mb S : Set Mb)]].Term (Fin (n + 1))) :
    polyToUnivariate a (Term.func (Sum.inl (Sum.inl Fn.vfMul)) ts) =
      polyToUnivariate a (ts 0) * polyToUnivariate a (ts 1) := rfl

private theorem lrv_eval_fn0 {U β : Type} [LRV.Structure U]
    (f : Fn 0) (ts : Fin 0 → LRV.Term β) (v : β → U) :
    (Term.func f ts).realize v = Structure.funMap (L := LRV) f Fin.elim0 := by
  change Structure.funMap (L := LRV) f (fun i => (ts i).realize v) = _
  congr 1; funext i; exact i.elim0

private theorem lrv_eval_unary {U β : Type} [LRV.Structure U]
    (f : Fn 1) (t₀ : LRV.Term β) (v : β → U) :
    (Term.func f ![t₀]).realize v = Structure.funMap (L := LRV) f ![t₀.realize v] := by
  change Structure.funMap (L := LRV) f (fun i => (![t₀] i).realize v) = _
  congr 1; funext i; fin_cases i; rfl

private theorem lrv_eval_binary {U β : Type} [LRV.Structure U]
    (f : Fn 2) (t₀ t₁ : LRV.Term β) (v : β → U) :
    (Term.func f ![t₀, t₁]).realize v =
      Structure.funMap (L := LRV) f ![t₀.realize v, t₁.realize v] := by
  change Structure.funMap (L := LRV) f (fun i => (![t₀, t₁] i).realize v) = _
  congr 1; funext i; fin_cases i <;> rfl

private theorem polyToLRVTerm_realize_eq_eval₂ {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    {n : ℕ} (a : Fin n → Mb)
    (t : (Expanded E)[[(subSubstructure Mb S : Set Mb)]].Term (Fin (n + 1)))
    (ht : IsVFPoly (fun s : ↥(subSubstructure Mb S : Set Mb) =>
      if iVF ((s : Mb) : U) then SortTag.vf else SortTag.rv) t)
    (y : VFType (M := U)) :
    (polyToLRVTerm a t).realize (Sum.elim Subtype.val ![y.val]) =
      ((polyToUnivariate a t).eval₂
        (vfParameterField ((S : Set U) ∪ Set.range (fun i => (a i : U)))).subtype y).val := by
  induction ht with
  | var idx =>
    dsimp only [polyToLRVTerm, polyToUnivariate]
    split_ifs with h hvf
    · simp only [Term.realize, Sum.elim_inl, Polynomial.eval₂_C]
      rfl
    · rw [lrv_eval_fn0]
      simp only [Polynomial.eval₂_zero]
      rfl
    · simp only [Term.realize, Sum.elim_inr, Matrix.cons_val_zero, Polynomial.eval₂_X]
  | const b hb =>
    have hvf : iVF ((b : Mb) : U) := by
      by_contra hnvf
      simp [hnvf] at hb
    rw [polyToLRVTerm_con, polyToUnivariate_con]
    split_ifs
    simp only [Term.realize, Sum.elim_inl, Polynomial.eval₂_C]
    rfl
  | func f hf ts _ ih =>
    cases f <;> try cases hf
    · rw [polyToLRVTerm_vfZero, polyToUnivariate_vfZero, lrv_eval_fn0, Polynomial.eval₂_zero]
      rfl
    · rw [polyToLRVTerm_vfOne, polyToUnivariate_vfOne, lrv_eval_fn0, Polynomial.eval₂_one]
      rfl
    · rw [polyToLRVTerm_vfAdd, polyToUnivariate_vfAdd, lrv_eval_binary, ih 0, ih 1,
        Polynomial.eval₂_add]
      rfl
    · rw [polyToLRVTerm_vfNeg, polyToUnivariate_vfNeg, lrv_eval_unary, ih 0, Polynomial.eval₂_neg]
      rfl
    · rw [polyToLRVTerm_vfMul, polyToUnivariate_vfMul, lrv_eval_binary, ih 0, ih 1,
        Polynomial.eval₂_mul]
      rfl

private theorem named_lrv_funMap_val {U : Type} [LRV.Structure U]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    [(Expanded E).Structure Mb] [(LHom.sumInl : LRV →ᴸ Expanded E).IsExpansionOn Mb]
    {l : ℕ} (f : Fn l) (vals : Fin l → Mb) :
    ((Structure.funMap (L := (Expanded E)[[(subSubstructure Mb S : Set Mb)]])
      (Sum.inl (Sum.inl f)) vals : Mb) : U) =
      Structure.funMap (L := LRV) f (fun j => (vals j : U)) := by
  let S' := subSubstructure Mb S
  have h1 : Structure.funMap (L := (Expanded E)[[(S' : Set Mb)]]) (Sum.inl (Sum.inl f)) vals =
      Structure.funMap (L := Expanded E) (Sum.inl f) vals :=
    ((Expanded E).lhomWithConstants (S' : Set Mb)).map_onFunction (Sum.inl f) vals
  have h2 : Structure.funMap (L := Expanded E) (Sum.inl f) vals =
      Structure.funMap (L := LRV) f vals :=
    (LHom.sumInl : LRV →ᴸ Expanded E).map_onFunction f vals
  rw [h1, h2]
  exact Mb.subtype.map_fun f vals

private theorem poly_realize_Mb_eq_toLRVTerm {U : Type} [LRV.Structure U]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    [(Expanded E).Structure Mb] [(LHom.sumInl : LRV →ᴸ Expanded E).IsExpansionOn Mb]
    {n : ℕ} (a : Fin n → Mb)
    (t : (Expanded E)[[(subSubstructure Mb S : Set Mb)]].Term (Fin (n + 1)))
    (ht : IsVFPoly (fun s : ↥(subSubstructure Mb S : Set Mb) =>
      if iVF ((s : Mb) : U) then SortTag.vf else SortTag.rv) t)
    (y : Mb) :
    ((t.realize (Fin.snoc (α := fun _ => Mb) (vfProj Mb a) y) : Mb) : U) =
      (polyToLRVTerm a t).realize (Sum.elim Subtype.val ![(y : U)]) := by
  induction ht with
  | var idx =>
    dsimp only [Term.realize, polyToLRVTerm]
    split_ifs with h hvf
    · rw [snoc_of_lt (vfProj Mb a) y idx h]
      dsimp only [vfProj]
      split_ifs
      rfl
    · rw [snoc_of_lt (vfProj Mb a) y idx h, lrv_eval_fn0]
      dsimp only [vfProj]
      split_ifs
      exact congrArg (Structure.funMap (L := LRV) Fn.vfZero) (Subsingleton.elim _ _)
    · rw [snoc_of_not_lt (vfProj Mb a) y idx h]
      rfl
  | const b _ =>
    rw [polyToLRVTerm_con]
    simp only [Term.realize_constants]
    rfl
  | func f hf ts _ ih =>
    change ((Structure.funMap (L := (Expanded E)[[(subSubstructure Mb S : Set Mb)]])
      (Sum.inl (Sum.inl f))
      (fun j => (ts j).realize (Fin.snoc (α := fun _ => Mb) (vfProj Mb a) y)) : Mb) : U) = _
    rw [named_lrv_funMap_val]
    cases f <;> try cases hf
    · rw [polyToLRVTerm_vfZero, lrv_eval_fn0]
      congr 1; funext j; exact j.elim0
    · rw [polyToLRVTerm_vfOne, lrv_eval_fn0]
      congr 1; funext j; exact j.elim0
    · rw [polyToLRVTerm_vfAdd, lrv_eval_binary, ← ih 0, ← ih 1]
      congr 1; funext j; fin_cases j <;> rfl
    · rw [polyToLRVTerm_vfNeg, lrv_eval_unary, ← ih 0]
      congr 1; funext j; fin_cases j; rfl
    · rw [polyToLRVTerm_vfMul, lrv_eval_binary, ← ih 0, ← ih 1]
      congr 1; funext j; fin_cases j <;> rfl

private theorem rvTerm_realize_Mb_val {U : Type} [LRV.Structure U]
    {Mb S : LRV.Substructure U} {E : _root_.FirstOrder.Language.{0, 0}}
    [(Expanded E).Structure Mb] [(LHom.sumInl : LRV →ᴸ Expanded E).IsExpansionOn Mb]
    {α : Type} (t : (Expanded E)[[(subSubstructure Mb S : Set Mb)]].Term α) (v : α → Mb) :
    (((rvTerm t).realize v : Mb) : U) = iRv ((t.realize v : Mb) : U) := by
  change ((Structure.funMap (L := (Expanded E)[[(subSubstructure Mb S : Set Mb)]])
    (Sum.inl (Sum.inl Fn.rvMap)) (fun j => (![t] j).realize v) : Mb) : U) = _
  rw [named_lrv_funMap_val]
  change Structure.funMap (L := LRV) Fn.rvMap (fun j => (((![t] j).realize v : Mb) : U)) =
    Structure.funMap (L := LRV) Fn.rvMap ![((t.realize v : Mb) : U)]
  congr 1; funext j; fin_cases j; rfl

private theorem one_coord_finite_definable
    (hProp32 : Prop32)
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) (h00 : U ⊨ Axioms.ACVF00)
    (Mb : LRV.Substructure U) (hMb : Section3.IsHenselian Mb)
    (E : _root_.FirstOrder.Language.{0, 0}) [(Expanded E).Structure Mb]
    [(LHom.sumInl : LRV →ᴸ Expanded E).IsExpansionOn Mb]
    (hextra : Mb ⊨ HenselianTheory.extraSortAxioms E)
    (S : LRV.Substructure U) (hSMb : S ≤ Mb)
    {n : ℕ} (a : Fin n → Mb) (b₀ : Mb) (hb₀_vf : iVF (b₀ : U))
    (hb₀_def : (Subtype.val ⁻¹' (S : Set U) ∪ Set.range a : Set Mb).Definable₁ (Expanded E) {b₀}) :
    ∃ D : Set U, D ⊆ {y : U | iVF y} ∧ D.Finite ∧ (b₀ : U) ∈ D ∧
      ((S : Set U) ∪ Set.range (fun i => (a i : U))).Definable₁ LRV D := by
  let S' := subSubstructure Mb S
  let A_Mb : Set Mb := Subtype.val ⁻¹' (S : Set U) ∪ Set.range a
  let A_U : Set U := (S : Set U) ∪ Set.range (fun i => (a i : U))
  let sS' : ↥(S' : Set Mb) → SortTag := fun s =>
    if iVF ((s : Mb) : U) then .vf else .rv
  have hsS' (s : ↥(S' : Set Mb)) : sortEval (sS' s) (s : Mb) := by
    dsimp only [sS']
    split_ifs with h
    · exact (Section4.map_iVF Mb.subtype (s : Mb)).mp h
    · exact (sub_iRV_iff Mb (s : Mb)).mpr
        ((TypedModelMap.sort_cover ((s : Mb) : U)).resolve_left h)
  have hzero_vf : iVF ((zeroMb Mb : Mb) : U) := (0 : VFType (M := U)).property
  have hinfty_rv : iRV ((inftyMb Mb : Mb) : U) := by
    have he : iRv (0 : VFType (M := U)).val = iRVZero :=
      (CanonicalRV.encodedRv_zero_iff (0 : VFType (M := U))).mpr rfl
    change iRV (iRVZero : U)
    rw [← he]
    exact (CanonicalRV.encodedRv (0 : VFType (M := U))).property
  let a_vf : Fin n → Mb := vfProj Mb a
  let a_rv : Fin n → Mb := rvProj Mb a
  have ha_vf_sort (i : Fin n) : iVF (a_vf i : U) := by
    dsimp only [a_vf, vfProj]; split_ifs with h <;> [exact h; exact hzero_vf]
  have ha_rv_sort (i : Fin n) : iRV (a_rv i : U) := by
    dsimp only [a_rv, rvProj]; split_ifs with h <;> [exact h; exact hinfty_rv]
  obtain ⟨φ₀, hφ₀⟩ := Set.definable_iff_exists_formula_sum.mp
    (hb₀_def : A_Mb.Definable₁ (Expanded E) {b₀})
  have hφ₀_iff (y : Mb) : φ₀.Realize (Sum.elim Subtype.val ![y]) ↔ y = b₀ := by
    have hmem := Set.ext_iff.mp hφ₀ ![y]
    simpa only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Matrix.cons_val_zero] using hmem.symm
  let substFn : ↥A_Mb ⊕ Fin 1 → (Expanded E)[[(S' : Set Mb)]].Term (Fin (n + 1) ⊕ Fin n)
    | .inr _ => Term.var (Sum.inl (Fin.last n))
    | .inl p =>
      if hp : p.val ∈ (S' : Set Mb) then
        ((Expanded E).con ⟨p.val, hp⟩).term
      else
        let i : Fin n := (p.property.resolve_left hp).choose
        if iVF (a i : U) then
          Term.var (Sum.inl i.castSucc)
        else
          Term.var (Sum.inr i)
  have hsubst (y : Mb) :
      (fun w => (substFn w).realize
        (Sum.elim (Fin.snoc (α := fun _ => Mb) a_vf y) a_rv)) =
        Sum.elim Subtype.val ![y] := by
    funext w
    cases w with
    | inr idx =>
      fin_cases idx
      simp [substFn]
    | inl p =>
      dsimp only [substFn]
      split_ifs with hp hvf
      · exact Term.realize_constants
      · change Fin.snoc (α := fun _ => Mb) a_vf y
          (p.property.resolve_left hp).choose.castSucc = p.val
        rw [Fin.snoc_castSucc (α := fun _ => Mb)]
        dsimp only [a_vf, vfProj]
        split_ifs
        exact (p.property.resolve_left hp).choose_spec
      · change a_rv (p.property.resolve_left hp).choose = p.val
        have hrv : iRV (a (p.property.resolve_left hp).choose : U) :=
          (TypedModelMap.sort_cover _).resolve_left hvf
        dsimp only [a_rv, rvProj]
        split_ifs
        exact (p.property.resolve_left hp).choose_spec
  let χ : (Expanded E)[[(S' : Set Mb)]].Formula (Fin (n + 1) ⊕ Fin n) :=
    (((Expanded E).lhomWithConstants (S' : Set Mb)).onBoundedFormula φ₀).subst substFn
  have hχ_iff (y : Mb) :
      χ.Realize (Sum.elim (Fin.snoc (α := fun _ => Mb) a_vf y) a_rv) ↔ y = b₀ := by
    change BoundedFormula.Realize
      ((((Expanded E).lhomWithConstants (S' : Set Mb)).onBoundedFormula φ₀).subst substFn)
      (Sum.elim (Fin.snoc (α := fun _ => Mb) a_vf y) a_rv) default ↔ y = b₀
    rw [BoundedFormula.realize_subst, hsubst y, LHom.realize_onBoundedFormula]
    exact hφ₀_iff y
  obtain ⟨r, P, ψ, hP, _, _, hEquiv⟩ := hProp32 E S' sS' hsS' χ
  have hModelNamed : Mb ⊨ HenselianTheory.named E S' :=
    isHenselian_models_named hc h00 Mb hMb E hextra S
  have hψ_iff (y : Mb) (hy : iVF (y : U)) :
      y = b₀ ↔ ψ.Realize (Sum.elim
        (fun l => (rvTerm (P l)).realize (Fin.snoc (α := fun _ => Mb) a_vf y)) a_rv) := by
    have hsnoc_vf : ∀ idx : Fin (n + 1),
        ExpandedLogic.tagEval (E := E) .vf (Fin.snoc (α := fun _ => Mb) a_vf y idx) := by
      intro idx
      refine Fin.lastCases ?_ ?_ idx
      · simpa only [Fin.snoc_last] using tagEval_vf_of_iVF Mb E hy
      · intro i
        simpa only [Fin.snoc_castSucc] using tagEval_vf_of_iVF Mb E (ha_vf_sort i)
    have harv_tag (j : Fin n) : ExpandedLogic.tagEval (E := E) .rv (a_rv j) :=
      tagEval_rv_of_iRV Mb E (ha_rv_sort j)
    exact (hχ_iff y).symm.trans
      (hEquiv Mb hModelNamed (Fin.snoc (α := fun _ => Mb) a_vf y) a_rv hsnoc_vf harv_tag)
  let F := vfParameterField A_U
  let K := Section3.vfSubfield Mb hMb.isField
  have hFK : F ≤ K := by
    apply Subfield.closure_le.mpr
    intro x hx
    change x.val ∈ Mb
    rcases hx with hxS | ⟨i, hxi⟩
    · exact hSMb hxS
    · rw [← hxi]
      exact (a i).property
  let b₀_VF : VFType (M := U) := ⟨(b₀ : U), hb₀_vf⟩
  let b₀_K : K := ⟨b₀_VF, b₀.property⟩
  have hExistsRoot : ∃ l : Fin r,
      polyToUnivariate a (P l) ≠ 0 ∧ (polyToUnivariate a (P l)).eval₂ F.subtype b₀_VF = 0 := by
    by_contra! hNoRoot
    let v := Section3.ambientValuation (M := U)
    let vK := v.comap K.subtype
    let : Valued K _ := Valued.mk' vK
    have hnt : ∃ ε : K, ε ≠ 0 ∧ Valued.v ε < 1 := by
      obtain ⟨x, hx, hx0, hx1⟩ := hMb.nontrivial
      let c : K := ⟨x, (Section3.mem_vfSubfield hMb.isField x).mpr hx⟩
      have hc0 : c ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
      rcases lt_or_gt_of_ne hx1 with hlt | hgt
      · exact ⟨c, hc0, hlt⟩
      · refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
        change Section3.ambientValuation x⁻¹ < 1
        rw [Section3.ambientValuation.map_inv x]
        exact inv_lt_one_of_one_lt₀ hgt
    let R (l : Fin r) : Polynomial K := (polyToUnivariate a (P l)).map (Subfield.inclusion hFK)
    have hR_eval (l : Fin r) (x : K) :
        ((R l).eval x).val = (polyToUnivariate a (P l)).eval₂ F.subtype x.val := by
      change K.subtype ((R l).eval₂ (RingHom.id K) x) = _
      rw [Polynomial.hom_eval₂ (R l) (RingHom.id K) K.subtype x]
      change ((polyToUnivariate a (P l)).map (Subfield.inclusion hFK)).eval₂ K.subtype x.val = _
      rw [Polynomial.eval₂_map]
      rfl
    have hNhds (l : Fin r) :
        {x : K | iRv ((R l).eval x).val.val = iRv ((R l).eval b₀_K).val.val} ∈ 𝓝 b₀_K := by
      by_cases h0 : polyToUnivariate a (P l) = 0
      · have hR0 : R l = 0 := by simp [R, h0]
        filter_upwards [] with x
        simp [hR0]
      · have hne_VF : ((R l).eval b₀_K).val ≠ 0 := by
          rw [hR_eval]
          exact hNoRoot l h0
        have hne_K : (R l).eval b₀_K ≠ 0 := fun h => hne_VF (congrArg Subtype.val h)
        filter_upwards [polynomial_close_nhds (R l) b₀_K hne_K] with x hx
        apply (CanonicalRV.encoded_eq_iff_close ((R l).eval x).val.property
          ((R l).eval b₀_K).val.property (fun hz => hne_VF (Subtype.ext hz))).mpr
        change ¬ VFValued.predV ((R l).eval b₀_K).val (((R l).eval x).val - ((R l).eval b₀_K).val)
        rw [Values.presentation_compatible, not_le]
        exact hx
    let N : Set K := ⋂ l : Fin r,
      {x : K | iRv ((R l).eval x).val.val = iRv ((R l).eval b₀_K).val.val}
    have hN_mem : N ∈ 𝓝 b₀_K := Filter.iInter_mem.mpr hNhds
    have hN_inf : N.Infinite := infinite_valued_neighbourhood hnt b₀_K hN_mem
    have hN_sub : N ⊆ {b₀_K} := by
      intro x hx
      let y : Mb := ⟨x.val.val, x.property⟩
      have hrv_eq :
          (fun l => (rvTerm (P l)).realize (Fin.snoc (α := fun _ => Mb) a_vf y)) =
          (fun l => (rvTerm (P l)).realize (Fin.snoc (α := fun _ => Mb) a_vf b₀)) := by
        funext l
        apply Subtype.ext
        dsimp only [a_vf]
        rw [rvTerm_realize_Mb_val, rvTerm_realize_Mb_val,
          poly_realize_Mb_eq_toLRVTerm a (P l) (hP l) y,
          poly_realize_Mb_eq_toLRVTerm a (P l) (hP l) b₀,
          polyToLRVTerm_realize_eq_eval₂ a (P l) (hP l) x.val,
          polyToLRVTerm_realize_eq_eval₂ a (P l) (hP l) b₀_VF,
          ← hR_eval l x, ← hR_eval l b₀_K]
        exact Set.mem_iInter.mp hx l
      have hψ_b₀ : ψ.Realize (Sum.elim
          (fun l => (rvTerm (P l)).realize (Fin.snoc (α := fun _ => Mb) a_vf b₀)) a_rv) :=
        (hψ_iff b₀ hb₀_vf).mp rfl
      have hψ_y : ψ.Realize (Sum.elim
          (fun l => (rvTerm (P l)).realize (Fin.snoc (α := fun _ => Mb) a_vf y)) a_rv) := by
        rwa [hrv_eq]
      have hy_eq : y = b₀ := (hψ_iff y x.val.property).mpr hψ_y
      have h1 : x.val.val = b₀_VF.val := congrArg (Subtype.val : Mb → U) hy_eq
      have h2 : x.val = b₀_VF := Subtype.ext h1
      exact Set.mem_singleton_iff.mpr (Subtype.ext h2)
    exact hN_inf ((Set.finite_singleton b₀_K).subset hN_sub)
  obtain ⟨l, hQl_ne, hQl_root⟩ := hExistsRoot
  let D : Set U :=
    {y : U | iVF y ∧ (polyToLRVTerm a (P l)).realize (Sum.elim Subtype.val ![y]) = iVFZero}
  refine ⟨D, fun _ hy => hy.1, ?_, ?_, ?_⟩
  · let Q_U : Polynomial (VFType (M := U)) := (polyToUnivariate a (P l)).map F.subtype
    have hQU_ne : Q_U ≠ 0 := Polynomial.map_ne_zero hQl_ne
    have hsub : D ⊆ Subtype.val '' {z : VFType (M := U) | z ∈ Q_U.roots} := by
      rintro y ⟨hy_vf, hy_zero⟩
      let y_VF : VFType (M := U) := ⟨y, hy_vf⟩
      have heval : Q_U.eval y_VF = 0 := by
        rw [Polynomial.eval_map]
        apply Subtype.ext
        rw [← polyToLRVTerm_realize_eq_eval₂ a (P l) (hP l) y_VF]
        exact hy_zero
      exact ⟨y_VF, (Polynomial.mem_roots hQU_ne).mpr heval, rfl⟩
    exact ((multiset_setOf_mem_finite Q_U.roots).image Subtype.val).subset hsub
  · refine ⟨hb₀_vf, ?_⟩
    rw [polyToLRVTerm_realize_eq_eval₂ a (P l) (hP l) b₀_VF, hQl_root]
    rfl
  · let φ_D : LRV.Formula (↥A_U ⊕ Fin 1) :=
      Relations.formula₁ (L := LRV) Rel.memVF (Term.var (.inr 0)) ⊓
        (polyToLRVTerm a (P l)).equal (Term.func Fn.vfZero Fin.elim0)
    refine Set.definable_iff_exists_formula_sum.mpr ⟨φ_D, ?_⟩
    ext z
    have hz : (![z 0] : Fin 1 → U) = z := by funext idx; fin_cases idx; rfl
    change (iVF (z 0) ∧
        (polyToLRVTerm a (P l)).realize (Sum.elim Subtype.val ![z 0]) = iVFZero) ↔
      (Relations.formula₁ (L := LRV) Rel.memVF (Term.var (.inr 0)) ⊓
        (polyToLRVTerm a (P l)).equal (Term.func Fn.vfZero Fin.elim0)).Realize
        (Sum.elim Subtype.val z)
    rw [hz, Formula.realize_inf, Formula.realize_rel₁, Formula.realize_equal]
    change (iVF (z 0) ∧ (polyToLRVTerm a (P l)).realize (Sum.elim Subtype.val z) = iVFZero) ↔
      (iVF (z 0) ∧ (polyToLRVTerm a (P l)).realize (Sum.elim Subtype.val z) =
        (Term.func (L := LRV) Fn.vfZero Fin.elim0).realize (Sum.elim Subtype.val z))
    rw [lrv_eval_fn0]
    have hvf0 : (iVFZero : U) = Structure.funMap (L := LRV) Fn.vfZero Fin.elim0 :=
      congrArg (Structure.funMap (L := LRV) Fn.vfZero) (Subsingleton.elim _ _)
    rw [hvf0]

/-! ## Part 3 & 4: Finite coding in `RV`, dropping `∞`, and assembly -/

private theorem drop_rvZero
    {U : Type} [LRV.Structure U]
    (Mb : LRV.Substructure U)
    (E : _root_.FirstOrder.Language.{0, 0}) [(Expanded E).Structure Mb]
    (S : LRV.Substructure U)
    {n k l_raw : ℕ} (a : Fin n → Mb) (b : Fin k → Mb) (e_raw : Fin l_raw → Mb)
    (he_rv : ∀ j, iRV (e_raw j : U))
    (he_def : (Subtype.val ⁻¹' (S : Set U) ∪ Set.range a : Set Mb).Definable
      (Expanded E) {e_raw})
    (hb_def : ((S : Set U) ∪ Set.range (fun i => (a i : U)) ∪
      Set.range (fun j => (e_raw j : U))).Definable LRV {fun i => (b i : U)}) :
    ∃ (l : ℕ) (e : Fin l → Mb), (∀ j, IsRVUnit (e j : U)) ∧
      (Subtype.val ⁻¹' (S : Set U) ∪ Set.range a : Set Mb).Definable (Expanded E) {e} ∧
      ((S : Set U) ∪ Set.range (fun i => (a i : U)) ∪ Set.range (fun j => (e j : U))).Definable
        LRV {fun i => (b i : U)} := by
  let rv0 : U := Structure.funMap (L := LRV) Fn.rvZero Fin.elim0
  let J := {j : Fin l_raw // (e_raw j : U) ≠ rv0}
  let l := Fintype.card J
  let eqJ : Fin l ≃ J := (Fintype.equivFin J).symm
  let e : Fin l → Mb := fun r => e_raw (eqJ r).val
  refine ⟨l, e, ?_, ?_, ?_⟩
  · intro r
    exact ⟨he_rv (eqJ r).val, (eqJ r).property⟩
  · apply definable_singleton_tuple_of_coords
    intro r
    exact singleton_tuple_coordinates he_def (eqJ r).val
  · let B_unit : Set U :=
      (S : Set U) ∪ Set.range (fun i => (a i : U)) ∪ Set.range (fun r => (e r : U))
    apply SpecialTransformations.DefinableConstants.eliminate_parameters (A := B_unit) _ ?_ hb_def
    rintro p (hp_sa | ⟨j, rfl⟩)
    · exact definable₁_singleton_of_mem (Or.inl hp_sa)
    · dsimp only
      by_cases hne : (e_raw j : U) ≠ rv0
      · let r := eqJ.symm ⟨j, hne⟩
        have her : (e r : U) = (e_raw j : U) := by
          dsimp only [e, r]
          rw [Equiv.apply_symm_apply]
        rw [← her]
        exact definable₁_singleton_of_mem (Or.inr ⟨r, rfl⟩)
      · rw [not_ne_iff.mp hne]
        exact SpecialTransformations.DefinableConstants.function_symbol
          (L := LRV) (A := B_unit) Fn.rvZero Fin.elim0 (fun i => i.elim0)

/-- **Lemma 3.3** deduced from **Proposition 3.2**. -/
theorem lemma33_of_prop32 (h : Prop32) : Lemma33 := by
  intro U _ _ hc h00 Mb hMb E _ _ hextra S hSMb n k a b hb_def
  let A_Mb : Set Mb := Subtype.val ⁻¹' (S : Set U) ∪ Set.range a
  let A_U : Set U := (S : Set U) ∪ Set.range (fun i => (a i : U))
  let I_vf := {i : Fin k // iVF (b i : U)}
  let k_vf := Fintype.card I_vf
  let eq_vf : Fin k_vf ≃ I_vf := (Fintype.equivFin I_vf).symm
  let b_vf : Fin k_vf → VFType (M := U) := fun r =>
    ⟨(b (eq_vf r).val : U), (eq_vf r).property⟩
  let I_rv := {i : Fin k // iRV (b i : U)}
  let k_rv := Fintype.card I_rv
  let eq_rv : Fin k_rv ≃ I_rv := (Fintype.equivFin I_rv).symm
  let e_rv : Fin k_rv → Mb := fun r => b (eq_rv r).val
  have hb_coord (i : Fin k) : A_Mb.Definable₁ (Expanded E) {b i} :=
    singleton_tuple_coordinates hb_def i
  have hOneCoord (r : Fin k_vf) :
      ∃ D : Set U, D ⊆ {y : U | iVF y} ∧ D.Finite ∧ (b_vf r).val ∈ D ∧ A_U.Definable₁ LRV D :=
    one_coord_finite_definable h hc h00 Mb hMb E hextra S hSMb a (b (eq_vf r).val)
      (eq_vf r).property (hb_coord (eq_vf r).val)
  choose D hD_vf hD_fin hb_in_D hD_def using hOneCoord
  let A_tuples : Set (Fin k_vf → VFType (M := U)) := {x | ∀ r : Fin k_vf, (x r).val ∈ D r}
  have hb_vf_mem : b_vf ∈ A_tuples := fun r => hb_in_D r
  have hAtuples_fin : A_tuples.Finite := by
    have hpre (r : Fin k_vf) : (Subtype.val ⁻¹' D r : Set (VFType (M := U))).Finite :=
      (hD_fin r).preimage Subtype.val_injective.injOn
    have heq : A_tuples = Set.univ.pi (fun r => Subtype.val ⁻¹' D r) := by
      ext x
      simp [A_tuples, Set.mem_pi]
    rw [heq]
    exact Set.Finite.pi hpre
  have hValues_eq : FiniteCoding.values '' A_tuples =
      {z : Fin k_vf → U | ∀ r : Fin k_vf, z r ∈ D r} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      refine ⟨fun r => ⟨z r, hD_vf r (hz r)⟩, hz, rfl⟩
  have hValues_raw : A_U.Definable LRV (FiniteCoding.values '' A_tuples) := by
    rw [hValues_eq]
    have hr (r : Fin k_vf) : A_U.Definable LRV {z : Fin k_vf → U | z r ∈ D r} :=
      (hD_def r).preimage_comp (fun _ : Fin 1 => r)
    convert Set.definable_iInter_of_finite hr using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  have hValues_sorted : DefinableOver A_U (fun _ => .vf) (FiniteCoding.values '' A_tuples) := by
    apply raw_definableOver_sorted hc A_U (fun _ => .vf) _ hValues_raw
    rw [hValues_eq]
    intro z hz r
    exact hD_vf r (hz r)
  obtain ⟨m, g, hg_inj, hg_rv, hg_def⟩ :=
    FiniteCoding.finite_coding_canonical hc h00 A_U A_tuples hAtuples_fin hValues_sorted
  let c : Fin m → U := g ⟨b_vf, hb_vf_mem⟩
  let B_U : Set U := A_U ∪ Set.range (fun i => (b i : U))
  have hb_vf_in_BU (r : Fin k_vf) : FiniteCoding.values b_vf r ∈ B_U :=
    Or.inr ⟨(eq_vf r).val, rfl⟩
  have hc_def_BU : B_U.Definable LRV {c} := by
    let F_in : (Fin m → U) → (Fin (k_vf + m) → U) := fun w =>
      Sum.elim (FiniteCoding.values b_vf) w ∘ finSumFinEquiv.symm
    have hF_in : B_U.DefinableMap LRV F_in := by
      intro idx
      change B_U.DefinableFun LRV (fun w => Sum.elim (FiniteCoding.values b_vf) w
        (finSumFinEquiv.symm idx))
      cases hidx : finSumFinEquiv.symm idx with
      | inl r =>
        simp only [Sum.elim_inl]
        exact LRV.definableFun_const (Fin m) (hb_vf_in_BU r)
      | inr j =>
        simp only [Sum.elim_inr]
        exact Set.DefinableFun.proj LRV
    have hgraph_BU : B_U.Definable LRV (FiniteCoding.graph A_tuples g) :=
      hg_def.raw_definable.mono Set.subset_union_left
    convert hgraph_BU.preimage_map hF_in using 1
    ext w
    simp only [Set.mem_singleton_iff, Set.mem_preimage, FiniteCoding.graph, Set.mem_ofPred_eq]
    have hinl : F_in w ∘ finSumFinEquiv ∘ Sum.inl = FiniteCoding.values b_vf := by
      funext r
      simp [F_in]
    have hinr : F_in w ∘ finSumFinEquiv ∘ Sum.inr = w := by
      funext j
      simp [F_in]
    rw [hinl, hinr]
    constructor
    · intro h
      exact h.symm ▸ ⟨⟨b_vf, hb_vf_mem⟩, rfl, rfl⟩
    · rintro ⟨x, hx_val, hx_g⟩
      have hx_eq : x = ⟨b_vf, hb_vf_mem⟩ :=
        Subtype.ext (FiniteCoding.values_injective hx_val)
      rw [← hx_g, hx_eq]
  have hBU_sub_Mb : B_U ⊆ (Mb : Set U) := by
    rintro u ((huS | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hSMb huS
    · exact (a i).property
    · exact (b i).property
  have hc_mem_Mb (j : Fin m) : c j ∈ Mb := by
    have hcj_def : (Mb : Set U).Definable₁ LRV {c j} :=
      singleton_tuple_coordinates (hc_def_BU.mono hBU_sub_Mb) j
    exact hMb.definableClosure_subset hc h00
      ((mem_definableClosure_iff_raw hc (Mb : Set U) (c j)).mpr hcj_def)
  let e_code : Fin m → Mb := fun j => ⟨c j, hc_mem_Mb j⟩
  have he_code_def : A_Mb.Definable (Expanded E) {e_code} := by
    let B_Mb : Set Mb := A_Mb ∪ Set.range b
    have hlift_ex (u : ↥B_U) : ∃ x : Mb, x ∈ B_Mb ∧ (x : U) = u.val := by
      rcases u.property with (huS | ⟨i, hu⟩) | ⟨i, hu⟩
      · exact ⟨⟨u.val, hSMb huS⟩, Or.inl (Or.inl huS), rfl⟩
      · exact ⟨a i, Or.inl (Or.inr ⟨i, rfl⟩), hu⟩
      · exact ⟨b i, Or.inr ⟨i, rfl⟩, hu⟩
    let liftB (u : ↥B_U) : ↥B_Mb := ⟨(hlift_ex u).choose, (hlift_ex u).choose_spec.1⟩
    have hliftB_val (u : ↥B_U) : ((liftB u : Mb) : U) = u.val :=
      (hlift_ex u).choose_spec.2
    obtain ⟨φ_c, hφ_c⟩ := Set.definable_iff_exists_formula_sum.mp hc_def_BU
    obtain ⟨ψ_c, hψ_qf, hψ_eq⟩ := LocalAssembly.fullQE (↥B_U ⊕ Fin m) 0 φ_c
    have hUC : U ⊨ CanonicalTheory.CanonicalACVF :=
      CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨inferInstance, hc⟩
    let ψ_Mb : LRV.Formula (↥B_Mb ⊕ Fin m) :=
      ψ_c.subst (fun x => Term.var (Sum.map liftB id x))
    have he_code_BMb_LRV : B_Mb.Definable LRV {e_code} := by
      refine Set.definable_iff_exists_formula_sum.mpr ⟨ψ_Mb, ?_⟩
      ext w
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, ψ_Mb, Formula.Realize,
        BoundedFormula.realize_subst]
      have hterm : (fun x : ↥B_U ⊕ Fin m =>
          (Term.var (L := LRV) (Sum.map liftB id x)).realize (Sum.elim Subtype.val w)) =
          Sum.elim (Subtype.val ∘ liftB) w := by
        funext x; cases x <;> rfl
      rw [hterm]
      have hemb := hψ_qf.realize_embedding Mb.subtype
        (v := Sum.elim (Subtype.val ∘ liftB) w) (xs := (default : Fin 0 → Mb))
      rw [Subsingleton.elim (Mb.subtype ∘ (default : Fin 0 → Mb)) (default : Fin 0 → U)] at hemb
      have hcomp : Mb.subtype ∘ Sum.elim (Subtype.val ∘ liftB) w =
          Sum.elim (Subtype.val : ↥B_U → U) (Subtype.val ∘ w) := by
        funext x
        cases x with
        | inl u => exact hliftB_val u
        | inr j => rfl
      rw [hcomp] at hemb
      have hφ_iff : φ_c.Realize (Sum.elim Subtype.val (Subtype.val ∘ w)) ↔
          Subtype.val ∘ w = c := by
        have hmem := Set.ext_iff.mp hφ_c (Subtype.val ∘ w)
        simpa only [Set.mem_ofPred_eq, Set.mem_singleton_iff] using hmem.symm
      have hw_iff : w = e_code ↔ Subtype.val ∘ w = c := by
        constructor
        · rintro rfl; rfl
        · intro hw; funext j; exact Subtype.ext (congrFun hw j)
      exact hw_iff.trans (hφ_iff.symm.trans ((hψ_eq U hUC _ default).trans hemb))
    have he_code_BMb_Exp : B_Mb.Definable (Expanded E) {e_code} :=
      definable_onExpansion (LHom.sumInl : LRV →ᴸ Expanded E) he_code_BMb_LRV
    apply SpecialTransformations.DefinableConstants.eliminate_parameters (A := A_Mb) _ ?_
      he_code_BMb_Exp
    rintro p (hpA | ⟨i, rfl⟩)
    · exact definable₁_singleton_of_mem hpA
    · exact hb_coord i
  let e_raw : Fin (m + k_rv) → Mb := Fin.append e_code e_rv
  have he_raw_rv (idx : Fin (m + k_rv)) : iRV (e_raw idx : U) := by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
    cases s with
    | inl j =>
      simp only [e_raw, finSumFinEquiv_apply_left, Fin.append_left]
      exact hg_rv ⟨b_vf, hb_vf_mem⟩ j
    | inr r =>
      simp only [e_raw, finSumFinEquiv_apply_right, Fin.append_right]
      exact (eq_rv r).property
  have he_raw_def : A_Mb.Definable (Expanded E) {e_raw} := by
    apply definable_singleton_tuple_of_coords
    intro idx
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
    cases s with
    | inl j =>
      simp only [e_raw, finSumFinEquiv_apply_left, Fin.append_left]
      exact singleton_tuple_coordinates he_code_def j
    | inr r =>
      simp only [e_raw, finSumFinEquiv_apply_right, Fin.append_right]
      exact hb_coord (eq_rv r).val
  let E_U : Set U := A_U ∪ Set.range (fun idx => (e_raw idx : U))
  have hc_in_EU (j : Fin m) : c j ∈ E_U := by
    refine Or.inr ⟨finSumFinEquiv (Sum.inl j), ?_⟩
    simp only [e_raw, finSumFinEquiv_apply_left, Fin.append_left]
    rfl
  have hb_vf_def_EU : E_U.Definable LRV {FiniteCoding.values b_vf} := by
    let G_out : (Fin k_vf → U) → (Fin (k_vf + m) → U) := fun v =>
      Sum.elim v c ∘ finSumFinEquiv.symm
    have hG_out : E_U.DefinableMap LRV G_out := by
      intro idx
      change E_U.DefinableFun LRV (fun v => Sum.elim v c (finSumFinEquiv.symm idx))
      cases hidx : finSumFinEquiv.symm idx with
      | inl r =>
        simp only [Sum.elim_inl]
        exact Set.DefinableFun.proj LRV
      | inr j =>
        simp only [Sum.elim_inr]
        exact LRV.definableFun_const (Fin k_vf) (hc_in_EU j)
    have hgraph_EU : E_U.Definable LRV (FiniteCoding.graph A_tuples g) :=
      hg_def.raw_definable.mono Set.subset_union_left
    convert hgraph_EU.preimage_map hG_out using 1
    ext v
    simp only [Set.mem_singleton_iff, Set.mem_preimage, FiniteCoding.graph, Set.mem_ofPred_eq]
    have hinl : G_out v ∘ finSumFinEquiv ∘ Sum.inl = v := by
      funext r; simp [G_out]
    have hinr : G_out v ∘ finSumFinEquiv ∘ Sum.inr = c := by
      funext j; simp [G_out]
    rw [hinl, hinr]
    constructor
    · rintro rfl
      exact ⟨⟨b_vf, hb_vf_mem⟩, rfl, rfl⟩
    · rintro ⟨x, hx_val, hx_g⟩
      have hx_eq : x = ⟨b_vf, hb_vf_mem⟩ := hg_inj hx_g
      rw [← hx_val, hx_eq]
  have hb_def_EU : E_U.Definable LRV {fun i => (b i : U)} := by
    apply definable_singleton_tuple_of_coords
    intro i
    rcases TypedModelMap.sort_cover (b i : U) with hvf | hrv
    · let r := eq_vf.symm ⟨i, hvf⟩
      have hbi : (b i : U) = FiniteCoding.values b_vf r := by
        dsimp only [FiniteCoding.values, b_vf, r]
        rw [Equiv.apply_symm_apply]
      rw [hbi]
      exact singleton_tuple_coordinates hb_vf_def_EU r
    · let r := eq_rv.symm ⟨i, hrv⟩
      have hbi : (b i : U) = (e_raw (finSumFinEquiv (Sum.inr r)) : U) := by
        simp only [e_raw, finSumFinEquiv_apply_right, Fin.append_right, e_rv, r]
        rw [Equiv.apply_symm_apply]
      rw [hbi]
      exact definable₁_singleton_of_mem (Or.inr ⟨finSumFinEquiv (Sum.inr r), rfl⟩)
  exact drop_rvZero Mb E S a b e_raw he_raw_rv he_raw_def hb_def_EU

end SpecializingHK.PaperII.Section3
