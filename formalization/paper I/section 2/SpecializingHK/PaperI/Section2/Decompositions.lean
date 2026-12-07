import SpecializingHK.PaperI.Section2.GammaStructure
import FubiniTheorems.Decomposition.MonomialMatrixForm
import FubiniTheorems.Decomposition.MonomialSourcePartitions
import FubiniTheorems.Decomposition.MonomialCoordinateBijections
import FubiniTheorems.Decomposition.MonomialGammaGraphSupports
import FubiniTheorems.Prerequisites.Grothendieck.FullGammaFunctionMaps
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundCompactness
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundFunctionalRelations
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMapPreimages
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMapTuples
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMonotoneBases
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVFiniteValueFibres
import FubiniTheorems.Prerequisites.Grothendieck.GammaProducts
import HilbertMathlib.Foundation.Euler.EulerFiniteSets
import HilbertMathlib.Foundation.Euler.FiniteOrderRanks
import Mathlib.Order.PiLex
import Section3.GammaCounting

/-!
# Lemma 2.15: monomial decomposition adapted to a `Γ`-valued map

Let `U ⊆ RV^m` be definable and `h : U → Γ^l` definable. Then there are a finite definable
partition `(U_i)_i` of `U` and, for each `i`, monomial data as in Fact 2.13 for `U_i` (a matrix
`M_i ∈ GL_m(ℤ)`, a set `V_i ⊆ RV^{m_i}` with a single value, a definable `I_i ⊆ Γ^{m - m_i}` with
`h_{M_i}(U_i) = V_i × I_i^♯`) and a definable `h_i : I_i → Γ^l` with `h(u) = h_i(γ)` whenever
`h_{M_i}(u) ∈ V_i × γ^♯`.

Encoding: sets of nonzero RV tuples are `GammaGroundDefSet hc B (rawRVUnitSpace m)` over the base
`B = S.toGammaGroundContext.base`; the monomial data of Fact 2.13 for a set `W` are Fubini's
`GroundMonomialPiece W` (`residue` is `V_i`, `gamma` is `I_i`, `bijection` is the monomial change
of coordinates `h_{M_i}` restricted to the piece `source`, onto `residue × gamma^♯`).
The theorem first partitions `U` into sets `W i`, then partitions each `W i` by the sources of
its monomial pieces. For a point `u` of one such source, `h` is evaluated at the corresponding
subtype point of `U`. The argument of the piece's map `g` is the tuple of values of the second
component of the monomial image of `u`. This tuple belongs to `gamma.carrier` by membership of
the image in `residue × gamma^♯`.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3
open DiamondIntegral.Section5 (GroundMonomialPiece ground_monomial_source_partition)

namespace SpecializingHK.PaperI.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem gamma_tuple_fibre_finite (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m l : ℕ}
    (U : GammaGroundDefSet hc S.toGammaGroundContext.base (rawRVUnitSpace (M := M) m))
    (h : GammaGroundMap U (GammaGroundDefSet.univ hc S.toGammaGroundContext.base
      ((volumeGammaSpace hc).power (Fin l)))) (γ : Fin m → Γ M) :
    ({y | ∃ u : U, rvUnitTupleValues u.val = γ ∧ (h u).val = y} : Set (Fin l → Γ M)).Finite := by
  let B := S.toGammaGroundContext.base
  let D := adjoinGammaTuple B γ
  have hr : B.real ⊆ D.real := Set.Subset.rfl
  have hg : B.gamma ⊆ D.gamma := Set.subset_union_left
  let A := gammaGroundRVUnitValueFibre (U.monoBase hr hg) γ
    (fun i => GammaParameters.gamma_name_definable D (γ i) (Or.inr (Set.mem_range_self i)))
  let w := (h.monoBase hr hg).restrict (A' := A) (fun _ hx => hx.1)
  let T : GammaGroundDefSet hc D
      ((rawRVUnitSpace (M := M) m).prod ((volumeGammaSpace hc).power (Fin l))) :=
    ⟨{z | ∃ a : A, a.val = z.1 ∧ (w a).val = z.2}, w.graph_definable⟩
  have hA : (rvUnitTupleValues '' A.carrier).Finite := by
    apply (Set.finite_singleton γ).subset
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hsmall : Cardinal.mk D.gamma < S.κ :=
    GammaParameters.small_union_range_carrier S.uncountable.le B.gamma
      S.toGammaGroundContext.small_gamma γ
  have hcols := residue_gamma_tuple_finite_columns S.uncountable.le S.saturated S.model00
    D S.small hsmall (S.toGammaGroundContext.nontrivial_definable_gamma.mono hr hg)
    (gammaGroundRVUnitMixedRelation T) (gammaGroundRVUnitMixedRelation_definable hc T)
    (gammaGroundRVUnitMixedRelation_proper T) _
    ((gammaGroundRVUnit_definable_iff A.carrier).mp A.definable) _
    (gammaGroundRVUnitCoordinate_definable A) (rvUnitRawCoordinateImage_finite_values A.carrier hA)
    (fun a ha i => ⟨a, ha, rfl⟩)
  refine Set.Finite.of_injOn (f := fun y => ({y} : Set (Fin l → Γ M)))
    ?_ Set.singleton_injective.injOn hcols
  rintro _ ⟨u, hu, rfl⟩
  let a : A := ⟨u.val, u.property, hu⟩
  refine ⟨rvUnitValues a.val, ⟨a.val, a.property, rfl⟩, ?_⟩
  ext y
  change gammaGroundRVUnitMixedRelation T (rvUnitValues a.val) y ↔ y ∈ {(h u).val}
  refine (gammaGroundRVUnitMixedRelation_unit T a.val y).trans ?_
  change (∃ b : A, b.val = a.val ∧ (w b).val = y) ↔ y = (h u).val
  constructor
  · rintro ⟨b, hb, he⟩
    have hba : b = a := Subtype.ext hb
    subst b
    exact he.symm
  · intro he
    exact ⟨a, rfl, he.symm⟩

private theorem gamma_ground_at_least {hc : CanonicalStructure.IsCanonical (M := M)}
    {B : GammaParameters.Base (M := M)} {Q R : Space LRV M}
    (T : GammaGroundDefSet hc B (Q.prod R)) (k : ℕ) :
    GammaGroundDefinable hc B Q
      {x | ∃ w : Fin k → R.Carrier, Function.Injective w ∧ ∀ i, (x, w i) ∈ T.carrier} := by
  let Rk := R.power (Fin k)
  let first := universalProductFst Q Rk B.real
  let coordinate (i : Fin k) :=
    (universalPowerCoordinate R B.real i).comp (universalProductSnd Q Rk B.real)
  have hmem (i : Fin k) : GammaGroundDefinable hc B (Q.prod Rk)
      {z | (z.1, z.2 i) ∈ T.carrier} :=
    T.definable.preimage ((first.pair (coordinate i)).toUniv)
  have heq : GammaGroundDefinable hc B (R.prod R) {z | z.1 = z.2} :=
    GammaGroundDefinable.of_real ((relationDefinable_iff_product Eq).mp
      (R.relation_eq_definable B.real))
  have hne (p : Fin k × Fin k) : GammaGroundDefinable hc B (Q.prod Rk)
      {z | p.1 = p.2 ∨ z.2 p.1 ≠ z.2 p.2} := by
    by_cases hp : p.1 = p.2
    · apply (GammaGroundDefSet.univ hc B (Q.prod Rk)).definable.congr
      intro z
      exact iff_of_true (Set.mem_univ z) (Or.inl hp)
    · apply (heq.compl.preimage (((coordinate p.1).pair (coordinate p.2)).toUniv)).congr
      intro z
      change (z.2 p.1 ≠ z.2 p.2) ↔ (p.1 = p.2 ∨ z.2 p.1 ≠ z.2 p.2)
      simp only [hp, false_or]
  have h := (GammaGroundDefinable.iInter hmem).inter (GammaGroundDefinable.iInter hne)
  apply (h.image first).congr
  intro x
  constructor
  · rintro ⟨⟨y, w⟩, ⟨hm, hn⟩, hey⟩
    change y = x at hey
    subst y
    refine ⟨w, ?_, Set.mem_iInter.mp hm⟩
    intro i j hij
    exact (Set.mem_iInter.mp hn (i, j)).resolve_right (fun h' => h' hij)
  · rintro ⟨w, hw, hm⟩
    refine ⟨(x, w), ⟨Set.mem_iInter.mpr hm, Set.mem_iInter.mpr ?_⟩, rfl⟩
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr (fun h' => hij (hw h'))

open IntegrationInACVF.Section3ACVF in
private theorem gamma_tuple_lex_definable (hc : CanonicalStructure.IsCanonical (M := M))
    (B : GammaParameters.Base (M := M)) (l : ℕ) :
    GammaGroundDefinable hc B
      (((volumeGammaSpace hc).power (Fin l)).prod ((volumeGammaSpace hc).power (Fin l)))
      {z | @toLex (Fin l → Values.Gamma (M := M)) z.1 < toLex z.2} := by
  classical
  let G := (volumeGammaSpace hc).power (Fin l)
  let f := gammaAppendMap (DefSet.univ G B.real) (DefSet.univ G B.real)
  let append := f.comp ((universalProductFst G G B.real).pair (universalProductSnd G G B.real))
  let A := integrationGammaBase B
  have hi (i : Fin l) : FullGammaSyntax.Definable A
      (fun z : Fin (l + l) → Values.Gamma (M := M) =>
        (∀ j : Fin l, j < i → z (Fin.castAdd l j) = z (Fin.natAdd l j)) ∧
        z (Fin.castAdd l i) < z (Fin.natAdd l i)) := by
    apply (FullGammaSyntax.Definable.forall_finite (fun j => ?_)).and
      (FullGammaSyntax.lt_definable A (Fin.castAdd l i) (Fin.natAdd l i))
    by_cases hj : j < i
    · simpa [hj] using FullGammaSyntax.eq_definable A (Fin.castAdd l j) (Fin.natAdd l j)
    · simpa [hj] using FullGammaSyntax.Definable.true_ (ι := Fin (l + l)) A
  have hlex : FullGammaSyntax.Definable A
      (fun z : Fin (l + l) → Values.Gamma (M := M) =>
        toLex (fun i : Fin l => z (Fin.castAdd l i)) < toLex (fun i : Fin l => z (Fin.natAdd l i))) := by
    change FullGammaSyntax.Definable A (fun z => ∃ i : Fin l,
      (∀ j : Fin l, j < i → z (Fin.castAdd l j) = z (Fin.natAdd l j)) ∧
      z (Fin.castAdd l i) < z (Fin.natAdd l i))
    simpa only [not_forall, not_not] using
      (FullGammaSyntax.Definable.forall_finite (fun i => (hi i).not)).not
  apply ((gammaGroundGammaPower_predicate_definable _ hlex).preimage append).congr
  intro z
  change (Fin l → Values.Gamma (M := M)) × (Fin l → Values.Gamma (M := M)) at z
  change toLex (fun i : Fin l =>
      (Fin.append z.1 z.2 (Fin.castAdd l i) : Values.Gamma (M := M))) <
    toLex (fun i : Fin l => Fin.append z.1 z.2 (Fin.natAdd l i)) ↔ toLex z.1 < toLex z.2
  simp only [Fin.append_left, Fin.append_right]

private theorem monomial_source_subset {hc : CanonicalStructure.IsCanonical (M := M)}
    {B : GammaParameters.Base (M := M)} {m : ℕ}
    {W : GammaGroundDefSet hc B (rawRVUnitSpace (M := M) m)} (P : GroundMonomialPiece W) :
    P.source.carrier ⊆ W.carrier := by
  rw [P.source_cut]
  exact Set.inter_subset_left

private theorem gamma_ground_uniform_fibre_bound {hc : CanonicalStructure.IsCanonical (M := M)}
    (S : PaperBase M) {Q R : Space LRV M}
    (T : GammaGroundDefSet hc S.toGammaGroundContext.base (Q.prod R))
    (hf : ∀ x : Q.Carrier, {y : R.Carrier | (x, y) ∈ T.carrier}.Finite) :
    ∃ K : ℕ, ∀ x : Q.Carrier, {y : R.Carrier | (x, y) ∈ T.carrier}.ncard ≤ K := by
  classical
  let B := S.toGammaGroundContext.base
  let E (d : ℕ) : GammaGroundDefSet hc B Q :=
    ⟨_, (gamma_ground_at_least T (d + 1)).compl⟩
  have hE (d : ℕ) (x : Q.Carrier) :
      x ∈ (E d).carrier ↔ {y : R.Carrier | (x, y) ∈ T.carrier}.ncard ≤ d :=
    GammaParameters.no_injection_iff_finite_ncard_le.trans (and_iff_right (hf x))
  obtain ⟨D, hD, hsub, hcov⟩ := gammaGround_definable_finite_subcover
    S.uncountable.le S.saturated S.small S.toGammaGroundContext.small_gamma
    (GammaGroundDefSet.univ hc B Q) (Set.range (fun d => (E d).carrier))
    (by rintro _ ⟨d, rfl⟩; exact (E d).definable)
    (fun x _ => ⟨_, Set.mem_range_self _, (hE _ x).mpr le_rfl⟩)
  choose index hindex using fun V : D => hsub V.property
  let : Fintype D := hD.fintype
  refine ⟨Finset.univ.sup index, fun x => ?_⟩
  obtain ⟨V, hV, hx⟩ := hcov x (Set.mem_univ _)
  let v : D := ⟨V, hV⟩
  have hv : x ∈ (E (index v)).carrier := by
    have he : (E (index v)).carrier = V := hindex v
    rwa [he]
  exact ((hE _ x).mp hv).trans (Finset.le_sup (Finset.mem_univ v))

private theorem ncard_eq_iff_of_finite {α : Type} {A : Set α} (hA : A.Finite) (k : ℕ) :
    ((∃ u : Fin k → α, Function.Injective u ∧ ∀ i, u i ∈ A) ∧
      ¬ ∃ u : Fin (k + 1) → α, Function.Injective u ∧ ∀ i, u i ∈ A) ↔ A.ncard = k := by
  rw [GammaParameters.no_injection_iff_finite_ncard_le, and_iff_right hA]
  constructor
  · rintro ⟨⟨u, hu, hmem⟩, hbound⟩
    have hlo : (Set.univ : Set (Fin k)).ncard ≤ A.ncard :=
      Set.ncard_le_ncard_of_injOn u (fun i _ => hmem i)
        (fun _ _ _ _ he => hu he) hA
    rw [Set.ncard_univ, Nat.card_fin] at hlo
    exact Nat.le_antisymm hbound hlo
  · intro he
    exact ⟨DiamondIntegral.Section4.EulerFunction.exists_fin_inj_of_finite_ncard A hA he, he.le⟩

private theorem gamma_tuple_rank_partition (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m l : ℕ}
    (U : GammaGroundDefSet hc S.toGammaGroundContext.base (rawRVUnitSpace (M := M) m))
    (h : GammaGroundMap U (GammaGroundDefSet.univ hc S.toGammaGroundContext.base
      ((volumeGammaSpace hc).power (Fin l)))) :
    let B := S.toGammaGroundContext.base
    ∃ K : ℕ, ∃ W : Fin K → GammaGroundDefSet hc B (rawRVUnitSpace (M := M) m),
      ∃ D : Fin K → GammaGroundDefSet hc B ((volumeGammaSpace hc).power (Fin m)),
      ∃ c : ∀ i, GammaGroundMap (D i)
        (GammaGroundDefSet.univ hc B ((volumeGammaSpace hc).power (Fin l))),
      (∀ i, (W i).carrier ⊆ U.carrier) ∧
      (∀ i j, i ≠ j → Disjoint (W i).carrier (W j).carrier) ∧
      (∀ x, x ∈ U.carrier ↔ ∃ i, x ∈ (W i).carrier) ∧
      ∃ hv : ∀ i (u : U), u.val ∈ (W i).carrier → rvUnitTupleValues u.val ∈ (D i).carrier,
        ∀ i (u : U) (hu : u.val ∈ (W i).carrier),
          h u = c i ⟨rvUnitTupleValues u.val, hv i u hu⟩ := by
  classical
  let B := S.toGammaGroundContext.base
  let X := (volumeGammaSpace hc).power (Fin m)
  let Y := (volumeGammaSpace hc).power (Fin l)
  let v : GammaGroundMap U (GammaGroundDefSet.univ hc B X) :=
    GammaGroundMap.ofGlobal U _ (rvUnitGammaMap hc B.real m) (fun _ => Set.mem_univ _)
  let T := (v.pair h).image
  let F (γ : X.Carrier) : Set (Lex (Fin l → Γ M)) := {y | (γ, ofLex y) ∈ T.carrier}
  have hF (γ : X.Carrier) : (F γ).Finite := by
    apply (gamma_tuple_fibre_finite hc S U h γ).subset
    rintro _ ⟨u, hu⟩
    exact ⟨u, congrArg Prod.fst hu, congrArg Prod.snd hu⟩
  obtain ⟨K, hK⟩ := gamma_ground_uniform_fibre_bound S T hF

  -- Count precisely the outputs in the same fibre that precede the given output.
  let f := universalProductFst (X.prod Y) Y B.real
  let g := universalProductSnd (X.prod Y) Y B.real
  let x := (universalProductFst X Y B.real).comp f
  let y := (universalProductSnd X Y B.real).comp f
  let L : GammaGroundDefSet hc B ((X.prod Y).prod Y) :=
    ⟨{z | (z.1.1, z.2) ∈ T.carrier ∧ @toLex (Fin l → Γ M) z.2 < toLex z.1.2},
      (T.definable.preimage ((x.pair g).toUniv)).inter
        ((gamma_tuple_lex_definable hc B l).preimage ((g.pair y).toUniv))⟩
  let R (i : ℕ) : GammaGroundDefSet hc B (X.prod Y) :=
    ⟨_, T.definable.inter ((gamma_ground_at_least L i).inter
      (gamma_ground_at_least L (i + 1)).compl)⟩
  let rank := @DiamondIntegral.Section4.FiniteOrderRanks.setRank (Lex (Fin l → Γ M)) _
  have hR (i : ℕ) (z : (X.prod Y).Carrier) :
      z ∈ (R i).carrier ↔ z ∈ T.carrier ∧ rank (F z.1) (toLex z.2) = i := by
    have hf : {w | w ∈ F z.1 ∧ w < toLex z.2}.Finite := (hF z.1).subset (fun _ hw => hw.1)
    exact and_congr_right (fun _ => (ncard_eq_iff_of_finite hf i))
  have hRank_lt (z : (X.prod Y).Carrier) (hz : z ∈ T.carrier) :
      rank (F z.1) (toLex z.2) < (F z.1).ncard :=
    DiamondIntegral.Section4.FiniteOrderRanks.setRank_lt_ncard _ (hF z.1) _ hz
  let W (i : Fin K) := (v.pair h).preimage (R i.val)
  have hW (i : Fin K) (u : U) :
      u.val ∈ (W i).carrier ↔ ((v u).val, (h u).val) ∈ (R i.val).carrier := by
    constructor
    · rintro ⟨a, ha, hRa⟩
      have he : a = u := Subtype.ext ha
      exact he ▸ hRa
    · intro hu
      exact ⟨u, rfl, hu⟩
  let D (i : Fin K) : GammaGroundDefSet hc B X :=
    ⟨{γ | ∃! δ, (γ, δ) ∈ (R i.val).carrier}, gammaGroundDefinable_unique_fibre (R i.val).definable⟩
  let c (i : Fin K) : GammaGroundMap (D i) (GammaGroundDefSet.univ hc B Y) :=
    gammaGroundUniqueFibreFunction (R i.val)
  have hD (i : Fin K) (u : U) (hu : u.val ∈ (W i).carrier) :
      rvUnitTupleValues u.val ∈ (D i).carrier := by
    let z : (X.prod Y).Carrier := ((v u).val, (h u).val)
    have hz := (hR i.val z).mp ((hW i u).mp hu)
    have hi : i.val < (F z.1).ncard := hz.2 ▸ hRank_lt z hz.1
    obtain ⟨δ, hδ, huniq⟩ :=
      DiamondIntegral.Section4.FiniteOrderRanks.exists_unique_setRank _ (hF z.1) i.val hi
    refine ⟨ofLex δ, (hR i.val (z.1, ofLex δ)).mpr hδ, fun δ' hδ' => ?_⟩
    exact congrArg ofLex (huniq (toLex δ') ((hR i.val (z.1, δ')).mp hδ'))
  refine ⟨K, W, D, c, fun i => (v.pair h).preimage_subset (R i.val), ?_, ?_, hD, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    let u : U := ⟨x, (v.pair h).preimage_subset (R i.val) hx⟩
    have hi := ((hR _ _).mp ((hW i u).mp hx)).2
    have hj := ((hR _ _).mp ((hW j u).mp hy)).2
    exact hij (Fin.ext (hi.symm.trans hj))
  · intro x
    constructor
    · intro hx
      let u : U := ⟨x, hx⟩
      let z : (X.prod Y).Carrier := ((v u).val, (h u).val)
      have hz : z ∈ T.carrier := ⟨u, rfl⟩
      let i : Fin K := ⟨rank (F z.1) (toLex z.2), (hRank_lt z hz).trans_le (hK z.1)⟩
      exact ⟨i, (hW i u).mpr ((hR i.val z).mpr ⟨hz, rfl⟩)⟩
    · rintro ⟨i, hi⟩
      exact (v.pair h).preimage_subset (R i.val) hi
  · intro i u hu
    exact Subtype.ext ((Classical.choose_spec (hD i u hu)).2 _ ((hW i u).mp hu))

private theorem monomial_piece_factor {hc : CanonicalStructure.IsCanonical (M := M)}
    {B : GammaParameters.Base (M := M)} {m l : ℕ}
    {W : GammaGroundDefSet hc B (rawRVUnitSpace (M := M) m)}
    {D : GammaGroundDefSet hc B ((volumeGammaSpace hc).power (Fin m))}
    (P : GroundMonomialPiece W)
    (c : GammaGroundMap D (GammaGroundDefSet.univ hc B ((volumeGammaSpace hc).power (Fin l))))
    (hD : ∀ u : P.source, rvUnitTupleValues u.val ∈ D.carrier) :
    ∃ g : GammaGroundMap P.gamma
        (GammaGroundDefSet.univ hc B ((volumeGammaSpace hc).power (Fin l))),
      ∀ u : P.source, c ⟨rvUnitTupleValues u.val, hD u⟩ =
        g ⟨rvUnitTupleValues (P.coordinateBijection.map u).val.2,
          (P.coordinateBijection.map u).property.2⟩ := by
  let r : GammaGroundMap P.gamma
      (GammaGroundDefSet.univ hc B ((volumeGammaSpace hc).power (Fin m))) :=
    GammaGroundMap.tuple (fun i =>
      (fullGammaFunctionMap _ (P.freeValueReconstruction_definable i)).restrict
        (Set.subset_univ P.gamma.carrier))
  have hr (η : P.gamma) : (r η).val ∈ D.carrier := by
    obtain ⟨s, hs⟩ := P.residue_nonempty
    obtain ⟨t, ht⟩ := rvUnitTupleValues_surjective P.split.freeArity η.val
    let A := P.residue.prod (gammaGroundRVUnitGammaPreimage P.gamma)
    have ht' : rvUnitTupleValues t ∈ P.gamma.carrier := ht.symm ▸ η.property
    let z : A := ⟨(s, t), hs, ht'⟩
    obtain ⟨u, hu⟩ := P.coordinateBijection.bijective.2 z
    have he : rvUnitTupleValues (P.cell.coordinateEquiv P.split u.val).2 = η.val :=
      (congrArg (fun a : A => rvUnitTupleValues a.val.2) hu).trans ht
    change P.freeValueReconstruction η.val ∈ D.carrier
    rw [← he, P.freeValueReconstruction_coordinate u.val u.property]
    exact hD u
  refine ⟨c.comp (r.corestrict hr), fun u => ?_⟩
  apply congrArg c.toFun
  apply Subtype.ext
  exact (P.freeValueReconstruction_coordinate u.val u.property).symm

/-- **Lemma 2.15.** A definable map to `Γ^l` factors through the free value coordinates on
each monomial piece of a finite definable partition. The bijection of each piece is the monomial
change of coordinates `cell.coordinateEquiv`, which `GroundMonomialPiece.matrix_blockSplit`
identifies with `h_{M}` for the piece's matrix `M ∈ GL_m(ℤ)`, followed by the block split into
the residue (`V_i`) and value (`I_i`) coordinates. In the equation, the first subtype point
is the inclusion of `u` into `U`, and the second is the value tuple of the second component of
the monomial image of `u`, equipped with its membership in the piece's `gamma`. -/
theorem monomial_decomposition_adapted (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {m l : ℕ}
    (U : GammaGroundDefSet hc S.toGammaGroundContext.base (rawRVUnitSpace (M := M) m))
    (h : GammaGroundMap U (GammaGroundDefSet.univ hc S.toGammaGroundContext.base
      ((volumeGammaSpace hc).power (Fin l)))) :
    let B := S.toGammaGroundContext.base
    ∃ K : ℕ, ∃ W : Fin K → GammaGroundDefSet hc B (rawRVUnitSpace (M := M) m),
      (∀ i j, i ≠ j → Disjoint (W i).carrier (W j).carrier) ∧
      ∃ hcover : (⋃ i, (W i).carrier) = U.carrier,
      ∀ i, ∃ N : ℕ, ∃ C : Fin N → GroundMonomialPiece (W i),
        (∀ a b, a ≠ b → Disjoint (C a).source.carrier (C b).source.carrier) ∧
        (⋃ a, (C a).source.carrier) = (W i).carrier ∧
        (∀ a (u : (C a).source),
          ((C a).bijection.map u).val = (C a).cell.coordinateEquiv (C a).split u.val) ∧
        ∀ a, ∃ g : GammaGroundMap (C a).gamma
          (GammaGroundDefSet.univ hc B ((volumeGammaSpace hc).power (Fin l))),
          ∀ u : (C a).source,
            h ⟨u.val, by
              have ha := monomial_source_subset (C a) u.property
              exact hcover ▸ Set.mem_iUnion.mpr ⟨i, ha⟩⟩ =
            g ⟨rvUnitTupleValues ((C a).bijection.map u).val.2,
              ((C a).bijection.map u).property.2⟩ := by
  classical
  obtain ⟨K, W, D, c, hsub, hd, hcov, hD, hh⟩ := gamma_tuple_rank_partition hc S U h
  refine ⟨K, W, hd, Set.ext (fun x => Set.mem_iUnion.trans (hcov x).symm), ?_⟩
  intro i
  obtain ⟨N, P, hPd, hPc⟩ := ground_monomial_source_partition
    S.toGammaGroundContext.uncountable.le S.saturated S.model00 S.small
    S.toGammaGroundContext.small_gamma S.toGammaGroundContext.nontrivial_definable_gamma (W i)
  -- Store the coordinate bijection used by the value reconstruction.
  let C : Fin N → GroundMonomialPiece (W i) := fun a =>
    { P a with bijection := (P a).coordinateBijection }
  refine ⟨N, C, hPd, Set.ext (fun x => Set.mem_iUnion.trans (hPc x).symm),
    fun a u => (P a).coordinateMap_value u, ?_⟩
  intro a
  obtain ⟨g, hg⟩ := monomial_piece_factor (P a) (c i) (fun u =>
    let hu := monomial_source_subset (P a) u.property
    hD i ⟨u.val, hsub i hu⟩ hu)
  refine ⟨g, fun u => ?_⟩
  have hu := monomial_source_subset (C a) u.property
  exact (hh i ⟨u.val, hsub i hu⟩ hu).trans (hg u)

end SpecializingHK.PaperI.Section2
